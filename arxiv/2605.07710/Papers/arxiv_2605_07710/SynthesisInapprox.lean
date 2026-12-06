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

public import Papers.arxiv_2605_07710.UnarySync
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Inapproximability of Shortest Consistent Unary Rewrite Rules (Section 7)

This module formalizes **Lemma (`main.tex:1078-1082`)**: via a direct polynomial-time
gap-preserving construction `unaryDFTAOfSetSystem` from unweighted Set Cover
(`Cslib.Complexity.GapSetCover_notMem_PromiseP`, proved unconditionally from the PCP theorem in
`CslibFrontier`), if `P ≠ NP`, then no polynomial-time algorithm approximates the size `|l| + |r|`
of the shortest consistent non-ground-to-ground rewrite rule over `SigUnary` within any constant
factor `ρ ≥ 1`.

## Main definitions

- `Papers.arxiv_2605_07710.ceilPow2Triple`
- `Papers.arxiv_2605_07710.unarySetCoverDelta`
- `Papers.arxiv_2605_07710.unaryDFTAOfSetSystem`

## Main results

- `Papers.arxiv_2605_07710.unaryDFTAOfSetSystem_wellFormed`
- `Papers.arxiv_2605_07710.unaryDFTAOfSetSystem_complete`
- `Papers.arxiv_2605_07710.unaryDFTAOfSetSystem_sound`
- `Papers.arxiv_2605_07710.no_polyTime_const_approx_unary_rule_synthesis` (`main.tex:1078-1082`)
- `Papers.arxiv_2605_07710.no_polyTime_const_approx_unary_rule_synthesizer`
-/

namespace Papers.arxiv_2605_07710

open Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (fst snd prod)

public section

/-! ### Gap-preserving reduction from `GapSetCover` to `SigUnary` DFTAs -/

/-- One doubling step on `(d, half, P)` until `m ≤ P`. -/
@[expose] def ceilPow2Step (m : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if decide (st.2.2 < m) then (st.1 + 1, st.2.2, 2 * st.2.2) else st

/-- Compute `(d, half, P)` with `1 ≤ d`, `half = 2^(d-1)`, `P = 2^d`, `m ≤ P ≤ 2 * max 1 m` in
`m` unary iterations. -/
@[expose] def ceilPow2Triple (m : ℕ) : ℕ × ℕ × ℕ :=
  (ceilPow2Step m)^[m] (1, 1, 2)

private theorem ceilPow2Triple_iter_inv (m k : ℕ) :
    let st := (ceilPow2Step m)^[k] (1, 1, 2)
    1 ≤ st.1 ∧ st.2.1 = 2 ^ (st.1 - 1) ∧ st.2.2 = 2 * st.2.1 ∧
    st.2.2 ≤ 2 * max 1 m ∧ st.1 ≤ st.2.2 ∧ (st.2.2 < m → k + 2 ≤ st.2.2) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply]
    dsimp only
    exact ⟨le_rfl, rfl, rfl, by omega, by omega, fun _ ↦ le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hd, hhalf, hP, hPm, hdP, hgrow⟩
    dsimp only [ceilPow2Step]
    split_ifs with hlt
    · simp only [decide_eq_true_eq] at hlt
      have hhalf' : ((ceilPow2Step m)^[k] (1, 1, 2)).2.2 =
          2 ^ (((ceilPow2Step m)^[k] (1, 1, 2)).1 + 1 - 1) := by
        rw [Nat.add_sub_cancel, hP, hhalf, mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hd]
      refine ⟨by dsimp only; omega, hhalf', rfl, by dsimp only; omega, by dsimp only; omega,
        fun _ ↦ ?_⟩
      have hg := hgrow hlt
      dsimp only; omega
    · simp only [decide_eq_true_eq, not_lt] at hlt
      exact ⟨hd, hhalf, hP, hPm, hdP, fun h ↦ absurd h (not_lt.2 hlt)⟩

private theorem ceilPow2Triple_spec (m : ℕ) :
    let st := ceilPow2Triple m
    1 ≤ st.1 ∧ st.2.1 = 2 ^ (st.1 - 1) ∧ st.2.2 = 2 * st.2.1 ∧
    m ≤ st.2.2 ∧ st.2.2 ≤ 2 * max 1 m := by
  have h := ceilPow2Triple_iter_inv m m
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.1⟩
  by_contra hlt
  push Not at hlt
  have hg := h.2.2.2.2.2 hlt
  dsimp only [ceilPow2Triple] at hlt
  omega

/-- Next state for symbol `s ∈ {1, 2, 3}` from non-sink state `1 + u * P + v` (`u < n`, `v < P`)
in `unaryDFTAOfSetSystem S`. -/
@[expose] def unarySetCoverDelta (S : SetSystem) (n half P s u v : ℕ) : ℕ :=
  if decide (v = 0) then
    if decide (s = 1) then
      if decide (u + 1 < n) then 1 + (u + 1) * P else 0
    else if decide (s = 2) then
      1 + u * P + 1
    else
      0
  else if decide (s = 3) then
    1 + u * P + 1
  else if decide (v < half) then
    if decide (s = 1) then 1 + u * P + 2 * v else 1 + u * P + (2 * v + 1)
  else
    let j := if decide (s = 1) then 2 * (v - half) else 2 * (v - half) + 1
    if decide (u < S.ground.length) && decide (j < S.sets.length) &&
        (S.sets.getD j []).contains (S.ground.getD u 0) then
      0
    else
      1 + u * P + 1

/-- Gap-preserving polynomial-time reduction from unweighted Set Cover (`SetSystem`) to a unary
DFTA over `SigUnary = {#/0, a/1, b/1, c/1}`. -/
@[expose] def unaryDFTAOfSetSystem (S : SetSystem) : EncDFTA :=
  let n := if decide (S.ground.length = 0) then 1 else S.ground.length
  let st := ceilPow2Triple S.sets.length
  let half := st.2.1
  let P := st.2.2
  { arities := [0, 1, 1, 1]
    accept := true :: List.replicate (n * P) false
    transitions :=
      [(0, [], 1), (1, [0], 0), (2, [0], 0), (3, [0], 0)] ++
      (List.range n).flatMap fun u ↦
        (List.range P).flatMap fun v ↦
          let q := 1 + u * P + v
          [(1, [q], unarySetCoverDelta S n half P 1 u v),
           (2, [q], unarySetCoverDelta S n half P 2 u v),
           (3, [q], unarySetCoverDelta S n half P 3 u v)] }

theorem unaryDFTAOfSetSystem_isUnary (S : SetSystem) :
    (unaryDFTAOfSetSystem S).IsUnary := by
  rw [EncDFTA.isUnary_iff]; rfl

private theorem unarySetCoverDelta_lt {S : SetSystem} {n half P s u v : ℕ}
    (hhalf : 1 ≤ half) (hP : P = 2 * half) (hu : u < n) (hv : v < P) :
    unarySetCoverDelta S n half P s u v < 1 + n * P := by
  have hle : u * P + P ≤ n * P := by
    have := Nat.mul_le_mul_right P hu
    rwa [Nat.succ_mul] at this
  dsimp only [unarySetCoverDelta]
  simp only [decide_eq_true_eq]
  split_ifs with h0 hs1 hun
  · have : (u + 1) * P < n * P := Nat.mul_lt_mul_of_pos_right hun (by omega)
    omega
  all_goals omega

private theorem unary_coord_inj {P u₁ u₂ v₁ v₂ : ℕ} (hv₁ : v₁ < P) (hv₂ : v₂ < P)
    (heq : 1 + u₁ * P + v₁ = 1 + u₂ * P + v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 : P * u₁ + v₁ = P * u₂ + v₂ := by rw [mul_comm P u₁, mul_comm P u₂]; omega
  have hP : 0 < P := by omega
  have hdiv := congrArg (· / P) h1
  have hmod := congrArg (· % P) h1
  rw [Nat.mul_add_div hP, Nat.mul_add_div hP, Nat.div_eq_of_lt hv₁, Nat.div_eq_of_lt hv₂,
      add_zero, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hv₁, Nat.mod_eq_of_lt hv₂] at hmod
  exact ⟨hdiv, hmod⟩

theorem unaryDFTAOfSetSystem_wellFormed (S : SetSystem) :
    (unaryDFTAOfSetSystem S).WellFormed := by
  let n := if decide (S.ground.length = 0) then 1 else S.ground.length
  let st := ceilPow2Triple S.sets.length
  let half := st.2.1
  let P := st.2.2
  have hn_pos : 1 ≤ n := by
    dsimp only [n]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  have hst := ceilPow2Triple_spec S.sets.length
  have hhalf_pos : 1 ≤ half := by
    have h2 : half = 2 ^ (st.1 - 1) := hst.2.1
    rw [h2]; exact Nat.one_le_two_pow
  have hP_eq : P = 2 * half := hst.2.2.1
  have hP_ge2 : 2 ≤ P := by omega
  have hacc_len : (unaryDFTAOfSetSystem S).accept.length = 1 + n * P := by
    simp [unaryDFTAOfSetSystem, n, st, P, Nat.add_comm]
  rw [EncDFTA.wellFormed_iff]
  refine ⟨by simp [unaryDFTAOfSetSystem], by rw [hacc_len]; omega, ?_, ?_, ?_⟩
  · intro e he
    rw [hacc_len]
    simp only [unaryDFTAOfSetSystem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at he
    have h1lt : 1 < 1 + n * P := by
      have : 1 ≤ n * P := Nat.mul_pos hn_pos (by omega)
      omega
    rcases he with (rfl | rfl | rfl | rfl) | ⟨u, hu, v, hv, hmem⟩
    · exact ⟨by simp [unaryDFTAOfSetSystem], rfl, by simp, h1lt⟩
    · exact ⟨by simp [unaryDFTAOfSetSystem], rfl,
        by intro s hs; rw [List.mem_singleton.1 hs]; omega, Nat.zero_lt_of_lt h1lt⟩
    · exact ⟨by simp [unaryDFTAOfSetSystem], rfl,
        by intro s hs; rw [List.mem_singleton.1 hs]; omega, Nat.zero_lt_of_lt h1lt⟩
    · exact ⟨by simp [unaryDFTAOfSetSystem], rfl,
        by intro s hs; rw [List.mem_singleton.1 hs]; omega, Nat.zero_lt_of_lt h1lt⟩
    · have hqlt : 1 + u * P + v < 1 + n * P := by
        have hv' : v < P := hv
        have hle : (u + 1) * P ≤ n * P := Nat.mul_le_mul_right P hu
        rw [Nat.add_mul, one_mul] at hle; omega
      rcases hmem with rfl | rfl | rfl <;>
      · refine ⟨by simp [unaryDFTAOfSetSystem], rfl, fun s hs ↦ ?_,
          unarySetCoverDelta_lt hhalf_pos hP_eq hu hv⟩
        rw [List.mem_singleton.1 hs]; exact hqlt
  · have hkeys : (unaryDFTAOfSetSystem S).transitions.map (fun e ↦ (e.1, e.2.1)) =
        [(0, []), (1, [0]), (2, [0]), (3, [0])] ++
        ((List.range n).flatMap fun u ↦
          (List.range P).flatMap fun v ↦
            [(1, [1 + u * P + v]), (2, [1 + u * P + v]), (3, [1 + u * P + v])]) := by
      simp [unaryDFTAOfSetSystem, n, st, P, List.map_flatMap]
    rw [hkeys, List.nodup_append]
    refine ⟨by decide, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun u _ ↦ ?_, List.nodup_range.imp fun {u₁ u₂} hne p hp1 hp2 ↦ ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun v _ ↦ by simp, List.nodup_range.imp fun {v₁ v₂} hne p hp1 hp2 ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        have hq : 1 + u * P + v₁ = 1 + u * P + v₂ := by
          rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h <;> simp_all
        exact hne (by omega)
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hp1 hp2
        rcases hp1 with ⟨v₁, hv₁, h1⟩
        rcases hp2 with ⟨v₂, hv₂, h2⟩
        have hq : 1 + u₁ * P + v₁ = 1 + u₂ * P + v₂ := by
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> simp_all
        exact hne (unary_coord_inj hv₁ hv₂ hq).1
    · intro p hp1 q hq heq; subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨u, _, v, _, h2⟩
      rcases h2 with rfl | rfl | rfl <;> rcases hp1 with h | h | h | h <;> simp_all
  · intro f hf u hlen hvals
    rw [hacc_len] at hvals
    have hf4 : f < 4 := by simp [unaryDFTAOfSetSystem] at hf; omega
    by_cases hf0 : f = 0
    · subst hf0
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by simpa [unaryDFTAOfSetSystem] using hlen)
      subst hu
      exact ⟨1, by simp [unaryDFTAOfSetSystem]⟩
    · have hf123 : f = 1 ∨ f = 2 ∨ f = 3 := by omega
      have hlen1 : u.length = 1 := by
        rcases hf123 with rfl | rfl | rfl <;> simpa [unaryDFTAOfSetSystem] using hlen
      rcases u with _ | ⟨q, _ | _⟩
      · cases hlen1
      · have hq : q < 1 + n * P := hvals q (by simp)
        by_cases hq0 : q = 0
        · subst hq0
          exact ⟨0, by rcases hf123 with rfl | rfl | rfl <;> simp [unaryDFTAOfSetSystem]⟩
        · let u₀ := (q - 1) / P
          let v₀ := (q - 1) % P
          have hu₀ : u₀ < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
          have hv₀ : v₀ < P := Nat.mod_lt _ (by omega)
          have hqeq : 1 + u₀ * P + v₀ = q := by
            dsimp only [u₀, v₀]; have := Nat.div_add_mod (q - 1) P; rw [mul_comm] at this; omega
          refine ⟨unarySetCoverDelta S n half P f u₀ v₀, ?_⟩
          simp only [unaryDFTAOfSetSystem, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false]
          refine Or.inr ⟨u₀, hu₀, v₀, hv₀, ?_⟩
          rcases hf123 with rfl | rfl | rfl
          · exact Or.inl (by rw [hqeq])
          · exact Or.inr (Or.inl (by rw [hqeq]))
          · exact Or.inr (Or.inr (by rw [hqeq]))
      · simp at hlen1

private theorem unaryDFTAOfSetSystem_lookup_const (S : SetSystem) :
    (unaryDFTAOfSetSystem S).lookupDelta 0 [] = 1 :=
  EncDFTA.lookupDelta_eq_of_mem (unaryDFTAOfSetSystem_wellFormed S)
    (by simp [unaryDFTAOfSetSystem])

private theorem unaryDFTAOfSetSystem_lookup_zero (S : SetSystem) (x : Fin 3) :
    (unaryDFTAOfSetSystem S).lookupDelta (x.val + 1) [0] = 0 :=
  EncDFTA.lookupDelta_eq_of_mem (unaryDFTAOfSetSystem_wellFormed S)
    (by fin_cases x <;> simp [unaryDFTAOfSetSystem])

private theorem unaryDFTAOfSetSystem_lookup_uv (S : SetSystem) (x : Fin 3)
    {u v : ℕ} (hu : u < if decide (S.ground.length = 0) then 1 else S.ground.length)
    (hv : v < (ceilPow2Triple S.sets.length).2.2) :
    (unaryDFTAOfSetSystem S).lookupDelta (x.val + 1)
      [1 + u * (ceilPow2Triple S.sets.length).2.2 + v] =
      unarySetCoverDelta S (if decide (S.ground.length = 0) then 1 else S.ground.length)
        (ceilPow2Triple S.sets.length).2.1 (ceilPow2Triple S.sets.length).2.2 (x.val + 1) u v := by
  apply EncDFTA.lookupDelta_eq_of_mem (unaryDFTAOfSetSystem_wellFormed S)
  simp only [unaryDFTAOfSetSystem, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  refine Or.inr ⟨u, hu, v, hv, ?_⟩
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem unaryDFTAOfSetSystem_evalWord_zero (S : SetSystem) (w : List (Fin 3)) :
    ((unaryDFTAOfSetSystem S).evalUnaryWord (unaryDFTAOfSetSystem_wellFormed S)
      (unaryDFTAOfSetSystem_isUnary S) w
      ⟨0, (unaryDFTAOfSetSystem_wellFormed S).accept_pos⟩).val = 0 := by
  induction w with
  | nil => rw [EncDFTA.evalUnaryWord_nil]
  | cons x w ih =>
    rw [EncDFTA.evalUnaryWord_cons]
    have hstep : (unaryDFTAOfSetSystem S).unaryStep (unaryDFTAOfSetSystem_wellFormed S)
        (unaryDFTAOfSetSystem_isUnary S) x
        ⟨0, (unaryDFTAOfSetSystem_wellFormed S).accept_pos⟩ =
        ⟨0, (unaryDFTAOfSetSystem_wellFormed S).accept_pos⟩ := by
      apply Fin.ext
      rw [EncDFTA.unaryStep_val]
      exact unaryDFTAOfSetSystem_lookup_zero S x
    rw [hstep]; exact ih

private theorem unaryDFTAOfSetSystem_evalConst (S : SetSystem)
    (hconst_wf : (EncTerm.app 0 []).WellFormed (unaryDFTAOfSetSystem S))
    (ρ : ℕ → Fin (unaryDFTAOfSetSystem S).accept.length) :
    (((unaryDFTAOfSetSystem S).toDFTA (unaryDFTAOfSetSystem_wellFormed S).accept_pos).evalTerm
      ((EncTerm.app 0 []).toTerm (unaryDFTAOfSetSystem S) hconst_wf) ρ).val = 1 := by
  rw [EncTerm.toTerm_app, DFTA.evalTerm_app,
    EncDFTA.toDFTA_delta_val (unaryDFTAOfSetSystem_wellFormed S)]
  rw [show (List.ofFn _) = ([] : List ℕ) from
    List.eq_nil_of_length_eq_zero (by simp [unaryDFTAOfSetSystem])]
  exact unaryDFTAOfSetSystem_lookup_const S

private theorem unaryDFTAOfSetSystem_reachable_zero (S : SetSystem) :
    ((unaryDFTAOfSetSystem S).toDFTA (unaryDFTAOfSetSystem_wellFormed S).accept_pos).Reachable
      ⟨0, (unaryDFTAOfSetSystem_wellFormed S).accept_pos⟩ := by
  let A := unaryDFTAOfSetSystem S
  have hA := unaryDFTAOfSetSystem_wellFormed S
  have hU := unaryDFTAOfSetSystem_isUnary S
  have hconst_wf : (EncTerm.app 0 []).WellFormed A := by
    rw [EncTerm.wellFormed_app_iff]; exact ⟨by simp [A, unaryDFTAOfSetSystem], rfl, by simp⟩
  have hterm_wf : (wordToEncTerm [⟨2, by decide⟩] (.app 0 [])).WellFormed A :=
    wordToEncTerm_wellFormed hU _ hconst_wf
  have hgnd : ((wordToEncTerm [⟨2, by decide⟩] (.app 0 [])).toTerm A hterm_wf).IsGround := by
    rw [EncTerm.isGround_toTerm_iff, encTerm_isGround_iff_varList_eq_nil A _ hterm_wf,
      wordToEncTerm_varList, EncTerm.varList_app]; rfl
  obtain ⟨t, ht⟩ := (Term.isGround_iff_exists_tree _).1 hgnd
  rw [DFTA.reachable_iff]
  refine ⟨t, Fin.ext ?_⟩
  have hev : (A.toDFTA hA.accept_pos).evalTree t =
      (A.toDFTA hA.accept_pos).evalTerm ((wordToEncTerm [⟨2, by decide⟩] (.app 0 [])).toTerm A
        hterm_wf) (fun _ ↦ ⟨0, hA.accept_pos⟩) := by
    rw [← ht, DFTA.evalTerm_ofTree]
  rw [hev, A.evalTerm_wordToEncTerm hA hU _ _ hconst_wf,
    EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil, EncDFTA.unaryStep_val,
    unaryDFTAOfSetSystem_evalConst S hconst_wf]
  have hst := ceilPow2Triple_spec S.sets.length
  have hP_pos : 0 < (ceilPow2Triple S.sets.length).2.2 := by
    have h1 := hst.2.1; have h2 := hst.2.2.1
    have : 1 ≤ 2 ^ ((ceilPow2Triple S.sets.length).1 - 1) := Nat.one_le_two_pow
    omega
  have hn_pos : 0 < if decide (S.ground.length = 0) then 1 else S.ground.length := by
    split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  rw [show [1] = [1 + 0 * (ceilPow2Triple S.sets.length).2.2 + 0] by simp,
    unaryDFTAOfSetSystem_lookup_uv S ⟨2, by decide⟩ hn_pos hP_pos]
  simp [unarySetCoverDelta]

private theorem unaryDFTAOfSetSystem_reachable_u1 (S : SetSystem) {u : ℕ}
    (hu : u < if decide (S.ground.length = 0) then 1 else S.ground.length) :
    let P := (ceilPow2Triple S.sets.length).2.2
    let hA := unaryDFTAOfSetSystem_wellFormed S
    ∃ hlt : 1 + u * P + 1 < (unaryDFTAOfSetSystem S).accept.length,
      ((unaryDFTAOfSetSystem S).toDFTA hA.accept_pos).Reachable ⟨1 + u * P + 1, hlt⟩ := by
  let A := unaryDFTAOfSetSystem S
  let n := if decide (S.ground.length = 0) then 1 else S.ground.length
  let P := (ceilPow2Triple S.sets.length).2.2
  have hA := unaryDFTAOfSetSystem_wellFormed S
  have hU := unaryDFTAOfSetSystem_isUnary S
  have hst := ceilPow2Triple_spec S.sets.length
  have hP2 : 2 ≤ P := by
    have h1 := hst.2.1; have h2 := hst.2.2.1
    have : 1 ≤ 2 ^ ((ceilPow2Triple S.sets.length).1 - 1) := Nat.one_le_two_pow
    dsimp only [P]; omega
  have hlt : 1 + u * P + 1 < A.accept.length := by
    have hacc : A.accept.length = 1 + n * P := by simp [A, unaryDFTAOfSetSystem, n, P, Nat.add_comm]
    have hle : (u + 1) * P ≤ n * P := Nat.mul_le_mul_right P hu
    rw [Nat.add_mul, one_mul] at hle
    omega
  refine ⟨hlt, ?_⟩
  let w : List (Fin 3) := List.replicate u ⟨0, by decide⟩ ++ [⟨1, by decide⟩]
  have hconst_wf : (EncTerm.app 0 []).WellFormed A := by
    rw [EncTerm.wellFormed_app_iff]; exact ⟨by simp [A, unaryDFTAOfSetSystem], rfl, by simp⟩
  have hterm_wf : (wordToEncTerm w (.app 0 [])).WellFormed A :=
    wordToEncTerm_wellFormed hU w hconst_wf
  have hgnd : ((wordToEncTerm w (.app 0 [])).toTerm A hterm_wf).IsGround := by
    rw [EncTerm.isGround_toTerm_iff, encTerm_isGround_iff_varList_eq_nil A _ hterm_wf,
      wordToEncTerm_varList, EncTerm.varList_app]; rfl
  obtain ⟨t, ht⟩ := (Term.isGround_iff_exists_tree _).1 hgnd
  rw [DFTA.reachable_iff]
  refine ⟨t, Fin.ext ?_⟩
  have hev : (A.toDFTA hA.accept_pos).evalTree t =
      (A.toDFTA hA.accept_pos).evalTerm ((wordToEncTerm w (.app 0 [])).toTerm A hterm_wf)
        (fun _ ↦ ⟨0, hA.accept_pos⟩) := by
    rw [← ht, DFTA.evalTerm_ofTree]
  rw [hev, A.evalTerm_wordToEncTerm hA hU w _ hconst_wf]
  have h0 := unaryDFTAOfSetSystem_evalConst S hconst_wf (fun _ ↦ ⟨0, hA.accept_pos⟩)
  have hrep : ∀ k ≤ u, (A.evalUnaryWord hA hU (List.replicate k ⟨0, by decide⟩)
      ((A.toDFTA hA.accept_pos).evalTerm ((EncTerm.app 0 []).toTerm A hconst_wf)
        (fun _ ↦ ⟨0, hA.accept_pos⟩))).val = 1 + k * P := by
    intro k
    induction k with
    | zero => intro _; simpa [EncDFTA.evalUnaryWord_nil] using h0
    | succ k ih =>
      intro hk
      rw [List.replicate_succ', A.evalUnaryWord_append hA hU, EncDFTA.evalUnaryWord_cons,
        EncDFTA.evalUnaryWord_nil, EncDFTA.unaryStep_val, ih (by omega)]
      rw [show [1 + k * P] = [1 + k * (ceilPow2Triple S.sets.length).2.2 + 0] by simp [P],
        unaryDFTAOfSetSystem_lookup_uv S ⟨0, by decide⟩ (by omega) (by omega)]
      have hkn : k + 1 < if S.ground.length = 0 then 1 else S.ground.length := by
        simpa only [decide_eq_true_eq] using
          (by omega : k + 1 < if decide (S.ground.length = 0) then 1 else S.ground.length)
      dsimp only [unarySetCoverDelta]
      simp only [decide_eq_true_eq, ↓reduceIte, hkn]
      rfl
  dsimp only [w]
  rw [A.evalUnaryWord_append hA hU, EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil,
    EncDFTA.unaryStep_val, hrep u le_rfl]
  rw [show [1 + u * P] = [1 + u * (ceilPow2Triple S.sets.length).2.2 + 0] by simp [P],
    unaryDFTAOfSetSystem_lookup_uv S ⟨1, by decide⟩ hu (by omega)]
  simp [unarySetCoverDelta]

/-! #### Completeness: `minRuleSize ≤ d * optCoverSize + 4` -/

/-- `k`-bit big-endian binary word over `{0 (a), 1 (b)}` encoding `j < 2^k`. -/
private def bitsWord : ℕ → ℕ → List (Fin 3)
  | 0, _ => []
  | k + 1, j => bitsWord k (j / 2) ++ [if j % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩]

private theorem bitsWord_length (k j : ℕ) : (bitsWord k j).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [bitsWord, ih]

private theorem bitsWord_eval_internal {S : SetSystem} {u : ℕ}
    (hu : u < if decide (S.ground.length = 0) then 1 else S.ground.length) :
    let st := ceilPow2Triple S.sets.length
    let d := st.1; let P := st.2.2
    ∀ (k : ℕ), k ≤ d - 1 → ∀ (j : ℕ), j < 2 ^ k →
      ∀ (h1lt : 1 + u * P + 1 < (unaryDFTAOfSetSystem S).accept.length),
      ((unaryDFTAOfSetSystem S).evalUnaryWord (unaryDFTAOfSetSystem_wellFormed S)
        (unaryDFTAOfSetSystem_isUnary S) (bitsWord k j) ⟨1 + u * P + 1, h1lt⟩).val =
        1 + u * P + (2 ^ k + j) := by
  intro st d P k
  let half := st.2.1
  have hst := ceilPow2Triple_spec S.sets.length
  have hhalf_eq : half = 2 ^ (d - 1) := hst.2.1
  have hP_eq : P = 2 * half := hst.2.2.1
  induction k with
  | zero =>
    intro _ j hj _
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [bitsWord, EncDFTA.evalUnaryWord_nil]
  | succ k ih =>
    intro hk j hj h1lt
    have hk_lt : k < d - 1 := by omega
    have hdiv : j / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [Nat.pow_succ] using hj
    have hv_lt_half : 2 ^ k + j / 2 < half := by
      have : 2 ^ k + j / 2 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have hle : 2 ^ (k + 1) ≤ half := by
        rw [hhalf_eq]; exact Nat.pow_le_pow_right (by decide) hk
      omega
    have hv_lt_P : 2 ^ k + j / 2 < P := by omega
    simp only [bitsWord]
    rw [EncDFTA.evalUnaryWord_append, EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil,
      EncDFTA.unaryStep_val, ih (by omega) (j / 2) hdiv h1lt]
    split_ifs with hmod
    · rw [unaryDFTAOfSetSystem_lookup_uv S ⟨0, by decide⟩ hu hv_lt_P]
      have hne0 : 2 ^ k + j / 2 ≠ 0 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      have hpow : 2 * (2 ^ k + j / 2) = 2 ^ (k + 1) + j := by
        rw [Nat.pow_succ]; omega
      dsimp only [unarySetCoverDelta, half, P, d, st] at hv_lt_half ⊢
      simp only [decide_eq_true_eq, hne0, ↓reduceIte, hv_lt_half, hpow]
      simp
    · rw [unaryDFTAOfSetSystem_lookup_uv S ⟨1, by decide⟩ hu hv_lt_P]
      have hne0 : 2 ^ k + j / 2 ≠ 0 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      have hpow : 2 * (2 ^ k + j / 2) + 1 = 2 ^ (k + 1) + j := by
        rw [Nat.pow_succ]; omega
      dsimp only [unarySetCoverDelta, half, P, d, st] at hv_lt_half ⊢
      simp only [decide_eq_true_eq, hne0, ↓reduceIte, hv_lt_half, hpow]
      simp

private theorem bitsWord_eval_full {S : SetSystem}
    {u j : ℕ} (hu : u < S.ground.length) (hj : j < S.sets.length) :
    let st := ceilPow2Triple S.sets.length
    let d := st.1; let P := st.2.2
    ∀ (h1lt : 1 + u * P + 1 < (unaryDFTAOfSetSystem S).accept.length),
      ((unaryDFTAOfSetSystem S).evalUnaryWord (unaryDFTAOfSetSystem_wellFormed S)
        (unaryDFTAOfSetSystem_isUnary S) (bitsWord d j) ⟨1 + u * P + 1, h1lt⟩).val =
        if S.ground[u] ∈ S.sets[j] then 0 else 1 + u * P + 1 := by
  intro st d P h1lt
  have hst := ceilPow2Triple_spec S.sets.length
  have hd : 1 ≤ d := hst.1
  have hhalf_eq : st.2.1 = 2 ^ (d - 1) := hst.2.1
  have hP_eq : P = 2 * st.2.1 := hst.2.2.1
  have hu' : u < if decide (S.ground.length = 0) then 1 else S.ground.length := by
    have hne : S.ground.length ≠ 0 := by omega
    simpa [hne] using hu
  have hjP : j < P := lt_of_lt_of_le hj hst.2.2.2.1
  have h2d : 2 ^ d = P := by
    calc 2 ^ d = 2 ^ (d - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (d - 1) := by rw [Nat.pow_succ, mul_comm]
      _ = P := by rw [hP_eq, hhalf_eq]
  have hdiv : j / 2 < 2 ^ (d - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    have : 2 ^ (d - 1) * 2 = P := by rw [← h2d, ← Nat.pow_succ]; congr 1; omega
    omega
  have hd_eq : d = (d - 1) + 1 := by omega
  conv_lhs => rw [hd_eq]
  simp only [bitsWord]
  rw [EncDFTA.evalUnaryWord_append, EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil,
    EncDFTA.unaryStep_val, bitsWord_eval_internal hu' (d - 1) le_rfl (j / 2) hdiv h1lt]
  have hv_lt_P : 2 ^ (d - 1) + j / 2 < P := by omega
  have hv_ge : ¬ (2 ^ (d - 1) + j / 2 < st.2.1) := by omega
  have hv_ne0 : 2 ^ (d - 1) + j / 2 ≠ 0 := by
    have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow; omega
  have hsub : 2 ^ (d - 1) + j / 2 - st.2.1 = j / 2 := by omega
  have hgetG : S.ground.getD u 0 = S.ground[u] := List.getD_eq_getElem _ _ hu
  have hgetS : S.sets.getD j [] = S.sets[j] := List.getD_eq_getElem _ _ hj
  by_cases hmod : j % 2 = 0
  · simp only [hmod, ↓reduceIte]
    rw [unaryDFTAOfSetSystem_lookup_uv S ⟨0, by decide⟩ hu' hv_lt_P]
    have hj_eq : 2 * (2 ^ (d - 1) + j / 2 - st.2.1) = j := by rw [hsub]; omega
    change unarySetCoverDelta S _ st.2.1 P 1 u (2 ^ (d - 1) + j / 2) = _
    dsimp only [unarySetCoverDelta]
    simp only [List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq, hv_ne0, ↓reduceIte,
      hv_ge, Nat.reduceEqDiff, hj_eq, hu, hj, true_and, hgetG, hgetS]
  · simp only [hmod, ↓reduceIte]
    rw [unaryDFTAOfSetSystem_lookup_uv S ⟨1, by decide⟩ hu' hv_lt_P]
    have hj_eq : 2 * (2 ^ (d - 1) + j / 2 - st.2.1) + 1 = j := by rw [hsub]; omega
    change unarySetCoverDelta S _ st.2.1 P 2 u (2 ^ (d - 1) + j / 2) = _
    dsimp only [unarySetCoverDelta]
    simp only [List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq, hv_ne0, ↓reduceIte,
      hv_ge, Nat.reduceEqDiff, hj_eq, hu, hj, true_and, hgetG, hgetS]

theorem unaryDFTAOfSetSystem_complete {S : SetSystem} (hg : 0 < S.ground.length)
    (hcov : S.Coverable) :
    let A := unaryDFTAOfSetSystem S
    let hA := unaryDFTAOfSetSystem_wellFormed S
    A.HasConsistentNonGroundGroundRule hA ∧
    A.minNonGroundGroundRuleSize hA ≤ (ceilPow2Triple S.sets.length).1 * S.optCoverSize + 4 := by
  let A := unaryDFTAOfSetSystem S
  have hA := unaryDFTAOfSetSystem_wellFormed S
  have hU := unaryDFTAOfSetSystem_isUnary S
  let st := ceilPow2Triple S.sets.length
  let d := st.1; let half := st.2.1; let P := st.2.2
  have hst := ceilPow2Triple_spec S.sets.length
  have hhalf_eq : half = 2 ^ (d - 1) := hst.2.1
  have hP_eq : P = 2 * half := hst.2.2.1
  have hn_eq : (if decide (S.ground.length = 0) then 1 else S.ground.length) = S.ground.length := by
    have : S.ground.length ≠ 0 := by omega
    simp [this]
  have hP_ge2 : 2 ≤ P := by
    have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow; omega
  obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
  let L : List (Fin S.sets.length) := C.toList
  have hLlen : L.length = S.optCoverSize := by rw [Finset.length_toList, hcard]
  let w : List (Fin 3) := ⟨2, by decide⟩ :: L.flatMap fun j ↦ bitsWord d j.val
  have hw_len : w.length = 1 + d * S.optCoverSize := by
    simp only [w, List.length_cons, List.length_flatMap]
    have hmap : (L.map fun j ↦ (bitsWord d j.val).length) = List.replicate L.length d := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp [bitsWord_length]
    rw [hmap, List.sum_replicate, smul_eq_mul, hLlen, mul_comm]
    omega
  have hsync_all : ∀ q : Fin A.accept.length, (A.evalUnaryWord hA hU w q).val = 0 := by
    intro q
    rw [EncDFTA.evalUnaryWord_cons]
    by_cases hq0 : q.val = 0
    · have hqeq : q = ⟨0, hA.accept_pos⟩ := Fin.ext hq0
      subst hqeq
      have hstep : A.unaryStep hA hU ⟨2, by decide⟩ ⟨0, hA.accept_pos⟩ = ⟨0, hA.accept_pos⟩ := by
        apply Fin.ext; rw [EncDFTA.unaryStep_val]; exact unaryDFTAOfSetSystem_lookup_zero S _
      rw [hstep]
      exact unaryDFTAOfSetSystem_evalWord_zero S _
    · have hacc : A.accept.length = 1 + S.ground.length * P := by
        simp only [A, unaryDFTAOfSetSystem, List.length_cons, List.length_replicate, hn_eq, P, st]
        omega
      have hqlt : q.val < 1 + S.ground.length * P := hacc ▸ q.isLt
      let u := (q.val - 1) / P
      let v := (q.val - 1) % P
      have hu : u < S.ground.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hv : v < P := Nat.mod_lt _ (by omega)
      have hqeq : q.val = 1 + u * P + v := by
        dsimp only [u, v]; have := Nat.div_add_mod (q.val - 1) P; rw [mul_comm] at this; omega
      have hstep_val : (A.unaryStep hA hU ⟨2, by decide⟩ q).val =
          if v = 0 then 0 else 1 + u * P + 1 := by
        rw [EncDFTA.unaryStep_val, hqeq,
          unaryDFTAOfSetSystem_lookup_uv S ⟨2, by decide⟩ (by rwa [hn_eq]) hv]
        dsimp only [unarySetCoverDelta, P, st]
        simp only [decide_eq_true_eq, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hv0 : v = 0
      · have hzero : A.unaryStep hA hU ⟨2, by decide⟩ q = ⟨0, hA.accept_pos⟩ :=
          Fin.ext (by rw [hstep_val]; simp [hv0])
        rw [hzero]; exact unaryDFTAOfSetSystem_evalWord_zero S _
      · have h1lt : 1 + u * P + 1 < A.accept.length := by
          have hle : (u + 1) * P ≤ S.ground.length * P := Nat.mul_le_mul_right P hu
          rw [Nat.add_mul, one_mul] at hle; omega
        have hstart : A.unaryStep hA hU ⟨2, by decide⟩ q = ⟨1 + u * P + 1, h1lt⟩ :=
          Fin.ext (by rw [hstep_val]; simp [hv0])
        rw [hstart]
        have hrun : ∀ (js : List (Fin S.sets.length)),
            (∃ j ∈ js, S.ground[u] ∈ S.sets[j]) →
            (A.evalUnaryWord hA hU (js.flatMap fun j ↦ bitsWord d j.val)
              ⟨1 + u * P + 1, h1lt⟩).val = 0 := by
          intro js
          induction js with
          | nil => rintro ⟨_, h, _⟩; cases h
          | cons j js ih =>
            rintro ⟨j', hj', hmem⟩
            rw [List.flatMap_cons, A.evalUnaryWord_append hA hU]
            have hstepj := bitsWord_eval_full hu j.isLt h1lt
            by_cases hhit : S.ground[u] ∈ S.sets[j.val]
            · have hz : A.evalUnaryWord hA hU (bitsWord d j.val) ⟨1 + u * P + 1, h1lt⟩ =
                  ⟨0, hA.accept_pos⟩ := by
                apply Fin.ext
                dsimp only [A, d, P, st] at hstepj ⊢
                rw [hstepj]; simp [hhit]
              rw [hz]; exact unaryDFTAOfSetSystem_evalWord_zero S _
            · have hstay : A.evalUnaryWord hA hU (bitsWord d j.val) ⟨1 + u * P + 1, h1lt⟩ =
                  ⟨1 + u * P + 1, h1lt⟩ := by
                apply Fin.ext
                dsimp only [A, d, P, st] at hstepj ⊢
                rw [hstepj]; simp [hhit]
              rw [hstay]
              rcases List.mem_cons.1 hj' with rfl | hj''
              · exact absurd hmem hhit
              · exact ih ⟨j', hj'', hmem⟩
        apply hrun
        obtain ⟨j, hjC, hmem⟩ := hC S.ground[u] (List.getElem_mem hu)
        exact ⟨j, Finset.mem_toList.2 hjC, hmem⟩
  have hconst_wf : (EncTerm.app 0 []).WellFormed A := by
    rw [EncTerm.wellFormed_app_iff]; exact ⟨by simp [A, unaryDFTAOfSetSystem], rfl, by simp⟩
  have hvar_wf : (EncTerm.var 0).WellFormed A := EncTerm.wellFormed_var A 0
  let lhsE := wordToEncTerm w (.var 0)
  let rhsE := wordToEncTerm [⟨2, by decide⟩] (.app 0 [])
  have hl : lhsE.WellFormed A := wordToEncTerm_wellFormed hU w hvar_wf
  have hr : rhsE.WellFormed A := wordToEncTerm_wellFormed hU _ hconst_wf
  have hrule : A.IsConsistentNonGroundGroundRule hA ⟨lhsE, rhsE⟩ := by
    rw [EncDFTA.isConsistentNonGroundGroundRule_iff]
    refine ⟨hl, hr, ?_, ?_, ?_⟩
    · intro hg
      have hnil := (encTerm_isGround_iff_varList_eq_nil A lhsE hl).1 hg
      rw [wordToEncTerm_varList, EncTerm.varList_var] at hnil
      cases hnil
    · rw [encTerm_isGround_iff_varList_eq_nil A rhsE hr, wordToEncTerm_varList, EncTerm.varList_app]
      rfl
    · rw [consistent_iff_evalTerm_stateEquiv]
      intro rwRule hmem ρ _
      rw [Set.mem_singleton_iff] at hmem; subst hmem
      have hL0 : ((A.toDFTA hA.accept_pos).evalTerm (lhsE.toTerm A hl) ρ).val = 0 := by
        rw [A.evalTerm_wordToEncTerm hA hU w (.var 0) hvar_wf ρ]
        exact hsync_all _
      have hR0 : ((A.toDFTA hA.accept_pos).evalTerm (rhsE.toTerm A hr) ρ).val = 0 := by
        rw [A.evalTerm_wordToEncTerm hA hU _ (.app 0 []) hconst_wf ρ,
          EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil, EncDFTA.unaryStep_val,
          unaryDFTAOfSetSystem_evalConst S hconst_wf ρ]
        have hP_pos : 0 < (ceilPow2Triple S.sets.length).2.2 := hP_ge2.trans_lt' (by decide)
        rw [show [1] = [1 + 0 * (ceilPow2Triple S.sets.length).2.2 + 0] by simp,
          unaryDFTAOfSetSystem_lookup_uv S ⟨2, by decide⟩ (by rw [hn_eq]; exact hg) hP_pos]
        simp [unarySetCoverDelta]
      have heq : (A.toDFTA hA.accept_pos).evalTerm (lhsE.toTerm A hl) ρ =
          (A.toDFTA hA.accept_pos).evalTerm (rhsE.toTerm A hr) ρ := Fin.ext (hL0.trans hR0.symm)
      rw [heq, DFTA.stateEquiv_iff]; intro _; exact Iff.rfl
  refine ⟨(A.hasConsistentNonGroundGroundRule_iff hA).2 ⟨⟨lhsE, rhsE⟩, hrule⟩, ?_⟩
  have hle := A.minNonGroundGroundRuleSize_le hA hrule
  have hszL : lhsE.size = 2 + d * S.optCoverSize := by
    rw [wordToEncTerm_size, EncTerm.size_var, hw_len]; omega
  have hszR : rhsE.size = 2 := by
    rw [wordToEncTerm_size]
    have h0 : (EncTerm.app 0 []).size = 1 := by simp [EncTerm.size_app]
    rw [h0]; rfl
  dsimp only [A, d, st] at hle hszL hszR ⊢
  omega

/-! #### Soundness: `d * optCoverSize ≤ minRuleSize` via potential function -/

/-- State-independent tracker `(v, C_used)` along a unary word `w` starting from tree root `v = 1`
and `C_used = ∅`. -/
private def trackWord (S : SetSystem) : List (Fin 3) → ℕ × Finset (Fin S.sets.length)
  | [] => (1, ∅)
  | w =>
    w.foldl (fun (acc : ℕ × Finset (Fin S.sets.length)) (x : Fin 3) ↦
      let half := (ceilPow2Triple S.sets.length).2.1
      if x.val = 2 then (1, acc.2)
      else if acc.1 < half then (2 * acc.1 + x.val, acc.2)
      else
        let j := 2 * (acc.1 - half) + x.val
        if hj : j < S.sets.length then (1, insert ⟨j, hj⟩ acc.2) else (1, acc.2)) (1, ∅)

private theorem trackWord_step (S : SetSystem) (w : List (Fin 3)) (x : Fin 3) :
    let half := (ceilPow2Triple S.sets.length).2.1
    let acc := trackWord S w
    trackWord S (w ++ [x]) =
      if x.val = 2 then (1, acc.2)
      else if acc.1 < half then (2 * acc.1 + x.val, acc.2)
      else
        let j := 2 * (acc.1 - half) + x.val
        if hj : j < S.sets.length then (1, insert ⟨j, hj⟩ acc.2) else (1, acc.2) := by
  cases w with
  | nil => rfl
  | cons a l =>
    simp only [trackWord, List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem trackWord_invariant {S : SetSystem} (hg : 0 < S.ground.length) (w : List (Fin 3)) :
    let st := ceilPow2Triple S.sets.length
    let d := st.1; let P := st.2.2
    let tr := trackWord S w
    1 ≤ tr.1 ∧ tr.1 < P ∧
    d * tr.2.card + Nat.log 2 tr.1 ≤ w.length ∧
    ∀ (u : ℕ) (hu : u < S.ground.length)
      (h1lt : 1 + u * P + 1 < (unaryDFTAOfSetSystem S).accept.length),
      let q := (unaryDFTAOfSetSystem S).evalUnaryWord (unaryDFTAOfSetSystem_wellFormed S)
        (unaryDFTAOfSetSystem_isUnary S) w ⟨1 + u * P + 1, h1lt⟩
      (q.val = 0 ∧ ∃ j ∈ tr.2, S.ground[u] ∈ S.sets[j]) ∨ q.val = 1 + u * P + tr.1 := by
  let st := ceilPow2Triple S.sets.length
  let d := st.1; let half := st.2.1; let P := st.2.2
  have hst := ceilPow2Triple_spec S.sets.length
  have hd : 1 ≤ d := hst.1
  have hhalf_eq : half = 2 ^ (d - 1) := hst.2.1
  have hP_eq : P = 2 * half := hst.2.2.1
  have hhalf_pos : 1 ≤ half := hhalf_eq ▸ Nat.one_le_two_pow
  have hP_ge2 : 2 ≤ (ceilPow2Triple S.sets.length).2.2 := by
    dsimp only [P, half, st] at hP_eq hhalf_pos; omega
  have hn_eq : (if decide (S.ground.length = 0) then 1 else S.ground.length) = S.ground.length := by
    have : S.ground.length ≠ 0 := by omega
    simp [this]
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨le_rfl, by simp only [trackWord]; omega, by simp [trackWord],
      fun u _ _ ↦ Or.inr (by simp [EncDFTA.evalUnaryWord_nil, trackWord])⟩
  | append_singleton w x ih =>
    rcases ih with ⟨hv1, hvP, hpot, htrack⟩
    rw [trackWord_step]
    have hxlt : x.val < 3 := x.isLt
    by_cases hx2 : x.val = 2
    · simp only [hx2, ↓reduceIte, List.length_append, List.length_singleton, Nat.log_one_right,
        add_zero]
      refine ⟨le_rfl, by omega, by omega, fun u hu h1lt ↦ ?_⟩
      rw [EncDFTA.evalUnaryWord_append, EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil]
      rcases htrack u hu h1lt with ⟨hz, hcov⟩ | hpos
      · left
        have hq0 : (unaryDFTAOfSetSystem S).evalUnaryWord (unaryDFTAOfSetSystem_wellFormed S)
            (unaryDFTAOfSetSystem_isUnary S) w ⟨1 + u * P + 1, h1lt⟩ =
            ⟨0, (unaryDFTAOfSetSystem_wellFormed S).accept_pos⟩ := Fin.ext hz
        rw [hq0, EncDFTA.unaryStep_val]
        exact ⟨unaryDFTAOfSetSystem_lookup_zero S x, hcov⟩
      · right
        rw [EncDFTA.unaryStep_val, hpos,
          unaryDFTAOfSetSystem_lookup_uv S x (by rwa [hn_eq]) hvP]
        have hvne0 : (trackWord S w).1 ≠ 0 := by omega
        have hx2' : x.val + 1 = 3 := by omega
        simp [unarySetCoverDelta, hvne0, hx2']
    · simp only [hx2, ↓reduceIte, List.length_append, List.length_singleton]
      by_cases hvh : (trackWord S w).1 < half
      · have hvh' : (trackWord S w).1 < (ceilPow2Triple S.sets.length).2.1 := hvh
        simp only [hvh', ↓reduceIte]
        have hlog :
            Nat.log 2 (2 * (trackWord S w).1 + x.val) = Nat.log 2 (trackWord S w).1 + 1 := by
          rw [Nat.log_eq_iff (by omega)]
          have hlo := Nat.pow_log_le_self 2 (by omega : (trackWord S w).1 ≠ 0)
          have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (trackWord S w).1
          constructor
          · rw [Nat.pow_succ]; omega
          · rw [Nat.pow_succ]; omega
        refine ⟨by omega, by dsimp only [P, half, st] at hP_eq hvh ⊢; omega,
          by rw [hlog]; omega, fun u hu h1lt ↦ ?_⟩
        rw [EncDFTA.evalUnaryWord_append, EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil]
        rcases htrack u hu h1lt with ⟨hz, hcov⟩ | hpos
        · left
          have hq0 : (unaryDFTAOfSetSystem S).evalUnaryWord (unaryDFTAOfSetSystem_wellFormed S)
              (unaryDFTAOfSetSystem_isUnary S) w ⟨1 + u * P + 1, h1lt⟩ =
              ⟨0, (unaryDFTAOfSetSystem_wellFormed S).accept_pos⟩ := Fin.ext hz
          rw [hq0, EncDFTA.unaryStep_val]
          exact ⟨unaryDFTAOfSetSystem_lookup_zero S x, hcov⟩
        · right
          rw [EncDFTA.unaryStep_val, hpos,
            unaryDFTAOfSetSystem_lookup_uv S x (by rwa [hn_eq]) hvP]
          have hvne0 : (trackWord S w).1 ≠ 0 := by omega
          have hx01 : x.val = 0 ∨ x.val = 1 := by omega
          rcases hx01 with hx0 | hx1
          · simp [unarySetCoverDelta, hvne0, hx0, hvh']
          · simp [unarySetCoverDelta, hvne0, hx1, hvh']
      · have hvh' : ¬ ((trackWord S w).1 < (ceilPow2Triple S.sets.length).2.1) := hvh
        simp only [hvh', ↓reduceIte]
        have hlog_ge : d - 1 ≤ Nat.log 2 (trackWord S w).1 := by
          rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
          rw [← hhalf_eq]; omega
        let j := 2 * ((trackWord S w).1 - half) + x.val
        have hpot_ins : ∀ C' : Finset (Fin S.sets.length),
            C'.card ≤ (trackWord S w).2.card + 1 →
            d * C'.card + Nat.log 2 1 ≤ w.length + 1 := by
          intro C' hcle
          simp only [Nat.log_one_right, add_zero]
          have h1 : d * C'.card ≤ d * ((trackWord S w).2.card + 1) :=
            Nat.mul_le_mul_left d hcle
          rw [Nat.mul_add, mul_one] at h1
          dsimp only [d, st] at h1 hd hlog_ge ⊢
          omega
        split_ifs with hj
        · refine ⟨le_rfl, by omega,
            hpot_ins _ (Finset.card_insert_le _ _), fun u hu h1lt ↦ ?_⟩
          rw [EncDFTA.evalUnaryWord_append, EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil]
          rcases htrack u hu h1lt with ⟨hz, ⟨j', hj', hmem⟩⟩ | hpos
          · left
            have hq0 : (unaryDFTAOfSetSystem S).evalUnaryWord (unaryDFTAOfSetSystem_wellFormed S)
                (unaryDFTAOfSetSystem_isUnary S) w ⟨1 + u * P + 1, h1lt⟩ =
                ⟨0, (unaryDFTAOfSetSystem_wellFormed S).accept_pos⟩ := Fin.ext hz
            rw [hq0, EncDFTA.unaryStep_val]
            exact ⟨unaryDFTAOfSetSystem_lookup_zero S x, j', Finset.mem_insert_of_mem hj', hmem⟩
          · rw [EncDFTA.unaryStep_val, hpos,
              unaryDFTAOfSetSystem_lookup_uv S x (by rwa [hn_eq]) hvP]
            have hvne0 : (trackWord S w).1 ≠ 0 := by omega
            have hgetG : S.ground.getD u 0 = S.ground[u] := List.getD_eq_getElem _ _ hu
            have hgetS : S.sets.getD j [] = S.sets[j] := List.getD_eq_getElem _ _ hj
            have hx01 : x.val = 0 ∨ x.val = 1 := by omega
            have hj' : j < S.sets.length := hj
            have hstep : unarySetCoverDelta S
                (if decide (S.ground.length = 0) then 1 else S.ground.length)
                (ceilPow2Triple S.sets.length).2.1 (ceilPow2Triple S.sets.length).2.2
                (x.val + 1) u (trackWord S w).1 =
                if S.ground[u] ∈ S.sets[j] then 0
                else 1 + u * (ceilPow2Triple S.sets.length).2.2 + 1 := by
              rcases hx01 with hx0 | hx1
              · have hxs : x.val + 1 = 1 := by omega
                have hj_eq : 2 * ((trackWord S w).1 - (ceilPow2Triple S.sets.length).2.1) = j := by
                  simp [j, half, st, hx0]
                rw [hxs]
                dsimp only [unarySetCoverDelta]
                simp only [List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq, hvne0,
                  ↓reduceIte, Nat.reduceEqDiff, hvh', hj_eq, hu, hj', true_and, hgetG, hgetS]
              · have hxs : x.val + 1 = 2 := by omega
                have hj_eq :
                    2 * ((trackWord S w).1 - (ceilPow2Triple S.sets.length).2.1) + 1 = j := by
                  simp [j, half, st, hx1]
                rw [hxs]
                dsimp only [unarySetCoverDelta]
                simp only [List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq, hvne0,
                  ↓reduceIte, Nat.reduceEqDiff, hvh', hj_eq, hu, hj', true_and, hgetG, hgetS]
            rw [hstep]
            split_ifs with hmem
            · exact Or.inl ⟨rfl, ⟨j, hj⟩, Finset.mem_insert_self _ _, hmem⟩
            · exact Or.inr rfl
        · refine ⟨le_rfl, by omega,
            hpot_ins _ (Nat.le_succ _), fun u hu h1lt ↦ ?_⟩
          rw [EncDFTA.evalUnaryWord_append, EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil]
          rcases htrack u hu h1lt with ⟨hz, hcov⟩ | hpos
          · left
            have hq0 : (unaryDFTAOfSetSystem S).evalUnaryWord (unaryDFTAOfSetSystem_wellFormed S)
                (unaryDFTAOfSetSystem_isUnary S) w ⟨1 + u * P + 1, h1lt⟩ =
                ⟨0, (unaryDFTAOfSetSystem_wellFormed S).accept_pos⟩ := Fin.ext hz
            rw [hq0, EncDFTA.unaryStep_val]
            exact ⟨unaryDFTAOfSetSystem_lookup_zero S x, hcov⟩
          · right
            rw [EncDFTA.unaryStep_val, hpos,
              unaryDFTAOfSetSystem_lookup_uv S x (by rwa [hn_eq]) hvP]
            have hvne0 : (trackWord S w).1 ≠ 0 := by omega
            have hx01 : x.val = 0 ∨ x.val = 1 := by omega
            have hnotj : ¬ (j < S.sets.length) := hj
            rcases hx01 with hx0 | hx1
            · have hxs : x.val + 1 = 1 := by omega
              have hj_eq : 2 * ((trackWord S w).1 - (ceilPow2Triple S.sets.length).2.1) = j := by
                simp [j, half, st, hx0]
              rw [hxs]
              dsimp only [unarySetCoverDelta]
              simp only [Bool.and_eq_true, decide_eq_true_eq, hvne0, ↓reduceIte, Nat.reduceEqDiff,
                hvh', hj_eq, hnotj, and_false, false_and]
            · have hxs : x.val + 1 = 2 := by omega
              have hj_eq :
                  2 * ((trackWord S w).1 - (ceilPow2Triple S.sets.length).2.1) + 1 = j := by
                simp [j, half, st, hx1]
              rw [hxs]
              dsimp only [unarySetCoverDelta]
              simp only [Bool.and_eq_true, decide_eq_true_eq, hvne0, ↓reduceIte, Nat.reduceEqDiff,
                hvh', hj_eq, hnotj, and_false, false_and]

theorem unaryDFTAOfSetSystem_sound {S : SetSystem} (hg : 0 < S.ground.length)
    (hcov : S.Coverable) :
    let A := unaryDFTAOfSetSystem S
    let hA := unaryDFTAOfSetSystem_wellFormed S
    (ceilPow2Triple S.sets.length).1 * S.optCoverSize ≤ A.minNonGroundGroundRuleSize hA := by
  let A := unaryDFTAOfSetSystem S
  have hA := unaryDFTAOfSetSystem_wellFormed S
  have hU := unaryDFTAOfSetSystem_isUnary S
  have hex := (unaryDFTAOfSetSystem_complete hg hcov).1
  apply A.le_minNonGroundGroundRuleSize hA hex
  rintro ⟨l, r⟩ hrule
  rcases (A.isConsistentNonGroundGroundRule_iff hA _).1 hrule with ⟨hl, hr, hng, hgnd, hcons⟩
  obtain ⟨w, x, rfl⟩ := unary_nonGround_eq_wordToEncTerm hU hl hng
  have hvarx_wf : (EncTerm.var x).WellFormed A := EncTerm.wellFormed_var A x
  have hse := (consistent_iff_evalTerm_stateEquiv (A.toDFTA hA.accept_pos) _).1 hcons
    ⟨(wordToEncTerm w (.var x)).toTerm A hl, r.toTerm A hr⟩ (Set.mem_singleton _)
  have hr_const : ∀ ρ₁ ρ₂ : ℕ → Fin A.accept.length,
      (A.toDFTA hA.accept_pos).evalTerm (r.toTerm A hr) ρ₁ =
      (A.toDFTA hA.accept_pos).evalTerm (r.toTerm A hr) ρ₂ := by
    intro ρ₁ ρ₂
    obtain ⟨t, ht⟩ := (Term.isGround_iff_exists_tree _).1
      ((EncTerm.isGround_toTerm_iff A r hr).2 hgnd)
    rw [← ht, DFTA.evalTerm_ofTree, DFTA.evalTerm_ofTree]
  have hacc_eq_zero : ∀ q : Fin A.accept.length,
      q ∈ (A.toDFTA hA.accept_pos).accept ↔ q.val = 0 := by
    rintro ⟨qv, hqv⟩
    change A.accept[qv] = true ↔ qv = 0
    cases qv with
    | zero => simp [A, unaryDFTAOfSetSystem]
    | succ k => simp [A, unaryDFTAOfSetSystem]
  have hr_acc : (A.toDFTA hA.accept_pos).evalTerm (r.toTerm A hr) (fun _ ↦ ⟨0, hA.accept_pos⟩) ∈
      (A.toDFTA hA.accept_pos).accept := by
    have h0 := hse (fun _ ↦ ⟨0, hA.accept_pos⟩) (fun _ ↦ unaryDFTAOfSetSystem_reachable_zero S)
    have hhole := (DFTA.stateEquiv_iff _ _ _).1 h0 .hole
    rw [DFTA.evalContext_hole, DFTA.evalContext_hole,
      A.evalTerm_wordToEncTerm hA hU w (.var x) hvarx_wf, EncTerm.toTerm_var,
      DFTA.evalTerm_var] at hhole
    exact hhole.1 ((hacc_eq_zero _).2 (unaryDFTAOfSetSystem_evalWord_zero S w))
  have htr := trackWord_invariant hg w
  have hC : S.IsCover (trackWord S w).2 := by
    intro elem helem
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 helem
    have hn_eq :
        (if decide (S.ground.length = 0) then 1 else S.ground.length) = S.ground.length := by
      have : S.ground.length ≠ 0 := by omega
      simp [this]
    obtain ⟨h1lt, hreach_u⟩ := unaryDFTAOfSetSystem_reachable_u1 S (by rwa [hn_eq])
    have hu_se := hse (fun _ ↦ ⟨1 + u * (ceilPow2Triple S.sets.length).2.2 + 1, h1lt⟩)
      (fun _ ↦ hreach_u)
    have hhole := (DFTA.stateEquiv_iff _ _ _).1 hu_se .hole
    rw [DFTA.evalContext_hole, DFTA.evalContext_hole,
      A.evalTerm_wordToEncTerm hA hU w (.var x) hvarx_wf, EncTerm.toTerm_var,
      DFTA.evalTerm_var, hr_const _ (fun _ ↦ ⟨0, hA.accept_pos⟩)] at hhole
    have hq_zero : (A.evalUnaryWord hA hU w
        ⟨1 + u * (ceilPow2Triple S.sets.length).2.2 + 1, h1lt⟩).val = 0 :=
      (hacc_eq_zero _).1 (hhole.2 hr_acc)
    rcases htr.2.2.2 u hu h1lt with ⟨_, hcov_u⟩ | hpos
    · exact hcov_u
    · dsimp only [A] at hq_zero; omega
  have hopt_le : S.optCoverSize ≤ (trackWord S w).2.card := SetSystem.optCoverSize_le hC
  have hmul : (ceilPow2Triple S.sets.length).1 * S.optCoverSize ≤
      (ceilPow2Triple S.sets.length).1 * (trackWord S w).2.card :=
    Nat.mul_le_mul_left _ hopt_le
  have hlsz : (wordToEncTerm w (.var x)).size = w.length + 1 := by
    rw [wordToEncTerm_size, EncTerm.size_var]
  have hrsz : 1 ≤ r.size := encTerm_size_pos r
  dsimp only; omega

/-! #### Polynomial-time computability of `unaryDFTAOfSetSystem` -/

private theorem length_encUnary_eq_syn (n : ℕ) : (encUnary n).length = n := by
  change (List.replicate n true).length = n
  exact List.length_replicate

private theorem length_encTriple_unary_le (st : ℕ × ℕ × ℕ) :
    (encPair encUnary (encPair encUnary encUnary) st).length ≤
      2 * (st.1 + st.2.1 + st.2.2) + 12 := by
  simp [encPair, length_frame]
  omega

private theorem computableInPolyTime_ceilPow2Triple :
    ComputableInPolyTime ceilPow2Triple encUnary
      (encPair encUnary (encPair encUnary encUnary)) := by
  unfold ceilPow2Triple
  let encSt := encPair encUnary (encPair encUnary encUnary)
  have hstep : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ ceilPow2Step p.1 p.2)
      (encPair encUnary encSt) encSt := by
    unfold ceilPow2Step
    let encP := encPair encUnary encSt
    have hm : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ p.1) encP encUnary := fst _ _
    have hd : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ p.2.1) encP encUnary :=
      (fst encUnary _).comp (snd _ _)
    have hP : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ p.2.2.2) encP encUnary :=
      (snd encUnary encUnary).comp ((snd encUnary _).comp (snd _ _))
    have hcond : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ decide (p.2.2.2 < p.1))
        encP encBool :=
      ComputableInPolyTime.unary_lt.comp (hP.prod hm)
    have hnext : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ × ℕ) ↦ (p.2.1 + 1, p.2.2.2, 2 * p.2.2.2)) encP encSt :=
      (ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1)).prod
        (hP.prod (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hP))
    exact ComputableInPolyTime.ite' hcond hnext (snd _ _)
  refine ComputableInPolyTime.iterateWith (encPar := encUnary)
    (par := id) (count := id) (init := fun _ ↦ (1, 1, 2))
    (step := ceilPow2Step)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (1, 1, 2)) hstep
    (bound := fun m : ℕ ↦ 12 * (m + 1) + 12) ?_ ?_
  · refine PolyBounded.of_forall_le 24 1 fun m ↦ ?_
    have hlen : (encUnary m).length = m := length_encUnary_eq_syn m
    simp only [pow_one]
    omega
  · intro m i _
    have hinv := ceilPow2Triple_iter_inv m i
    dsimp only [encSt, id] at hinv ⊢
    have hle := length_encTriple_unary_le ((ceilPow2Step m)^[i] (1, 1, 2))
    omega

private abbrev encUnarySt : ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

private abbrev encUnaryPack : SetSystem × ℕ × (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encSetSystem (encPair encUnary encUnarySt)

private abbrev encUnaryU : (SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ ↪ List Bool :=
  encPair encUnaryPack encUnary

private abbrev encUnaryV : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↪ List Bool :=
  encPair encUnaryU encUnary

private theorem computableInPolyTime_unarySetCoverDelta (s : ℕ) :
    ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        unarySetCoverDelta y.1.1.1 y.1.1.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2 s y.1.2 y.2)
      encUnaryV encNat := by
  unfold unarySetCoverDelta
  have hS : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.1.1.1) encUnaryV encSetSystem :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hnV : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.1.1.2.1) encUnaryV encUnary :=
    ((fst _ _).comp (snd _ _)).comp ((fst _ _).comp (fst _ _))
  have hhalfV : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.1.1.2.2.2.1) encUnaryV encUnary :=
    ((fst encUnary encUnary).comp ((snd encUnary _).comp ((snd _ _).comp (snd _ _)))).comp
      ((fst _ _).comp (fst _ _))
  have hPV : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.1.1.2.2.2.2) encUnaryV encUnary :=
    ((snd encUnary encUnary).comp ((snd encUnary _).comp ((snd _ _).comp (snd _ _)))).comp
      ((fst _ _).comp (fst _ _))
  have huV : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.1.2) encUnaryV encUnary :=
    (snd _ _).comp (fst _ _)
  have hvV : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.2) encUnaryV encUnary :=
    snd _ _
  have hground : ComputableInPolyTime (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
      y.1.1.1.ground) encUnaryV (encList encNat) := computableInPolyTime_setSystemGround.comp hS
  have hsets : ComputableInPolyTime (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
      y.1.1.1.sets) encUnaryV (encList (encList encNat)) :=
    computableInPolyTime_setSystemSets.comp hS
  have hgl : ComputableInPolyTime (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
      y.1.1.1.ground.length) encUnaryV encUnary :=
    (ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)).comp hground
  have hsl : ComputableInPolyTime (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
      y.1.1.1.sets.length) encUnaryV encUnary :=
    (ComputableInPolyTime.length (enc := encList encNat)
      (encL := encList (encList encNat))).comp hsets
  have huP : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ 1 + y.1.2 * y.1.1.2.2.2.2)
      encUnaryV encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mul' huV hPV)
  have hreset : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ 1 + y.1.2 * y.1.1.2.2.2.2 + 1)
      encUnaryV encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' huP (ComputableInPolyTime.const 1))
  have hnextu : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        1 + (y.1.2 + 1) * y.1.1.2.2.2.2) encUnaryV encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' huV (ComputableInPolyTime.const 1)) hPV))
  have hc_v0 := ComputableInPolyTime.decide_eq' hvV (ComputableInPolyTime.const 0)
  have hc_un : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ decide (y.1.2 + 1 < y.1.1.2.1))
      encUnaryV encBool :=
    ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.unary_add' huV (ComputableInPolyTime.const 1)).prod hnV)
  have hc_vh : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ decide (y.2 < y.1.1.2.2.2.1))
      encUnaryV encBool :=
    ComputableInPolyTime.unary_lt.comp (hvV.prod hhalfV)
  have h2v : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        1 + y.1.2 * y.1.1.2.2.2.2 + 2 * y.2) encUnaryV encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' huP
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hvV))
  have h2v1 : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        1 + y.1.2 * y.1.1.2.2.2.2 + (2 * y.2 + 1)) encUnaryV encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' huP
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hvV)
          (ComputableInPolyTime.const 1)))
  have hvsub := ComputableInPolyTime.unary_sub' hvV hhalfV
  have hcs1 : ComputableInPolyTime
      (fun _ : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ decide (s = 1)) encUnaryV encBool :=
    ComputableInPolyTime.const (decide (s = 1))
  have hcs2 : ComputableInPolyTime
      (fun _ : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ decide (s = 2)) encUnaryV encBool :=
    ComputableInPolyTime.const (decide (s = 2))
  have hcs3 : ComputableInPolyTime
      (fun _ : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ decide (s = 3)) encUnaryV encBool :=
    ComputableInPolyTime.const (decide (s = 3))
  have hjU : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        if decide (s = 1) then 2 * (y.2 - y.1.1.2.2.2.1)
        else 2 * (y.2 - y.1.1.2.2.2.1) + 1) encUnaryV encUnary :=
    ComputableInPolyTime.ite' hcs1
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hvsub)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hvsub)
        (ComputableInPolyTime.const 1))
  have hc_ug : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        decide (y.1.2 < y.1.1.1.ground.length)) encUnaryV encBool :=
    ComputableInPolyTime.unary_lt.comp (huV.prod hgl)
  have hc_js : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        decide ((if decide (s = 1) then 2 * (y.2 - y.1.1.2.2.2.1)
          else 2 * (y.2 - y.1.1.2.2.2.1) + 1) < y.1.1.1.sets.length)) encUnaryV encBool :=
    ComputableInPolyTime.unary_lt.comp (hjU.prod hsl)
  have hsetJ : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        y.1.1.1.sets.getD (if decide (s = 1) then 2 * (y.2 - y.1.1.2.2.2.1)
          else 2 * (y.2 - y.1.1.2.2.2.1) + 1) []) encUnaryV (encList encNat) :=
    (ComputableInPolyTime.listGetD []).comp (hsets.prod hjU)
  have hElemU : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        y.1.1.1.ground.getD y.1.2 0) encUnaryV encNat :=
    (ComputableInPolyTime.listGetD 0).comp (hground.prod huV)
  have hcont : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        (y.1.1.1.sets.getD (if decide (s = 1) then 2 * (y.2 - y.1.1.2.2.2.1)
          else 2 * (y.2 - y.1.1.2.2.2.1) + 1) []).contains (y.1.1.1.ground.getD y.1.2 0))
      encUnaryV encBool :=
    ComputableInPolyTime.contains hsetJ hElemU
  have hleaf := ComputableInPolyTime.ite'
    (pt_boolAnd (pt_boolAnd hc_ug hc_js) hcont)
    (ComputableInPolyTime.const 0) hreset
  have hbr0 := ComputableInPolyTime.ite' hcs1
    (ComputableInPolyTime.ite' hc_un hnextu (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.ite' hcs2 hreset (ComputableInPolyTime.const 0))
  have hbr_int := ComputableInPolyTime.ite' hcs1 h2v h2v1
  exact ComputableInPolyTime.ite' hc_v0 hbr0
    (ComputableInPolyTime.ite' hcs3 hreset
      (ComputableInPolyTime.ite' hc_vh hbr_int hleaf))

private abbrev unaryTransTriple (y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ) :
    List EncTransition :=
  let q := 1 + y.1.2 * y.1.1.2.2.2.2 + y.2
  [(1, [q], unarySetCoverDelta y.1.1.1 y.1.1.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2 1 y.1.2 y.2),
   (2, [q], unarySetCoverDelta y.1.1.1 y.1.1.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2 2 y.1.2 y.2),
   (3, [q], unarySetCoverDelta y.1.1.1 y.1.1.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2 3 y.1.2 y.2)]

private theorem computableInPolyTime_unaryTransTriple :
    ComputableInPolyTime unaryTransTriple encUnaryV (encList encTransition) := by
  have hPV : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.1.1.2.2.2.2) encUnaryV encUnary :=
    ((snd encUnary encUnary).comp ((snd encUnary _).comp ((snd _ _).comp (snd _ _)))).comp
      ((fst _ _).comp (fst _ _))
  have huV : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.1.2) encUnaryV encUnary :=
    (snd _ _).comp (fst _ _)
  have hvV : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ y.2) encUnaryV encUnary :=
    snd _ _
  have hqU : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ 1 + y.1.2 * y.1.1.2.2.2.2 + y.2)
      encUnaryV encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_mul' huV hPV)) hvV
  have hqB : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ 1 + y.1.2 * y.1.1.2.2.2.2 + y.2)
      encUnaryV encNat :=
    ComputableInPolyTime.unary_to_binary.comp hqU
  have hqList : ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ [1 + y.1.2 * y.1.1.2.2.2.2 + y.2])
      encUnaryV (encList encNat) :=
    ComputableInPolyTime.cons' hqB (ComputableInPolyTime.const [])
  have htr : ∀ s : ℕ, ComputableInPolyTime
      (fun y : ((SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
        (s, [1 + y.1.2 * y.1.1.2.2.2.2 + y.2],
          unarySetCoverDelta y.1.1.1 y.1.1.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2 s y.1.2 y.2))
      encUnaryV encTransition := fun s ↦
    (ComputableInPolyTime.const s).prod (hqList.prod (computableInPolyTime_unarySetCoverDelta s))
  exact ComputableInPolyTime.cons' (htr 1)
    (ComputableInPolyTime.cons' (htr 2)
      (ComputableInPolyTime.cons' (htr 3) (ComputableInPolyTime.const [])))

private abbrev unaryDFTAOfPack (p : SetSystem × ℕ × (ℕ × ℕ × ℕ)) : EncDFTA :=
  EncDFTA.mk [0, 1, 1, 1]
    (true :: List.replicate (p.2.1 * p.2.2.2.2) false)
    ([(0, [], 1), (1, [0], 0), (2, [0], 0), (3, [0], 0)] ++
      (List.range p.2.1).flatMap fun u ↦
        (List.range p.2.2.2.2).flatMap fun v ↦ unaryTransTriple ((p, u), v))

private theorem computableInPolyTime_unaryDFTAOfPack :
    ComputableInPolyTime unaryDFTAOfPack encUnaryPack encEncDFTA := by
  have hnP : ComputableInPolyTime (fun p : SetSystem × ℕ × (ℕ × ℕ × ℕ) ↦ p.2.1)
      encUnaryPack encUnary := (fst _ _).comp (snd _ _)
  have hPP : ComputableInPolyTime (fun p : SetSystem × ℕ × (ℕ × ℕ × ℕ) ↦ p.2.2.2.2)
      encUnaryPack encUnary :=
    (snd encUnary encUnary).comp ((snd encUnary _).comp ((snd _ _).comp (snd _ _)))
  have hacc : ComputableInPolyTime
      (fun p : SetSystem × ℕ × (ℕ × ℕ × ℕ) ↦ true :: List.replicate (p.2.1 * p.2.2.2.2) false)
      encUnaryPack encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const true)
        (ComputableInPolyTime.replicate (ComputableInPolyTime.unary_mul' hnP hPP)
          (ComputableInPolyTime.const false)))
  have hrn : ComputableInPolyTime
      (fun p : SetSystem × ℕ × (ℕ × ℕ × ℕ) ↦ List.range p.2.1)
      encUnaryPack (encList encUnary) :=
    ComputableInPolyTime.unary_range' hnP
  have hrP : ComputableInPolyTime
      (fun x : (SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ ↦ List.range x.1.2.2.2.2)
      encUnaryU (encList encUnary) :=
    ComputableInPolyTime.unary_range' (hPP.comp (fst _ _))
  have hinner : ComputableInPolyTime
      (fun x : (SetSystem × ℕ × (ℕ × ℕ × ℕ)) × ℕ ↦
        (List.range x.1.2.2.2.2).flatMap fun v ↦ unaryTransTriple (x, v))
      encUnaryU (encList encTransition) :=
    ComputableInPolyTime.flatMapWithInput (f := fun x v ↦ unaryTransTriple (x, v))
      hrP computableInPolyTime_unaryTransTriple
  have htrans_body : ComputableInPolyTime
      (fun p : SetSystem × ℕ × (ℕ × ℕ × ℕ) ↦
        (List.range p.2.1).flatMap fun u ↦
          (List.range p.2.2.2.2).flatMap fun v ↦ unaryTransTriple ((p, u), v))
      encUnaryPack (encList encTransition) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun p u ↦ (List.range p.2.2.2.2).flatMap fun v ↦ unaryTransTriple ((p, u), v))
      hrn hinner
  have htrans := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.const [(0, [], 1), (1, [0], 0), (2, [0], 0), (3, [0], 0)])
    htrans_body
  exact encEncDFTA_mk_deg.computableInPolyTime.comp
    ((ComputableInPolyTime.const [0, 1, 1, 1]).prod (hacc.prod htrans))

private theorem unaryDFTAOfSetSystem_eq_pack (S : SetSystem) :
    unaryDFTAOfSetSystem S =
      unaryDFTAOfPack
        (S, (if decide (S.ground.length = 0) then 1 else S.ground.length,
          ceilPow2Triple S.sets.length)) := rfl

private theorem computableInPolyTime_unaryDFTAOfSetSystem :
    ComputableInPolyTime unaryDFTAOfSetSystem encSetSystem encEncDFTA := by
  have hground : ComputableInPolyTime SetSystem.ground encSetSystem (encList encNat) :=
    computableInPolyTime_setSystemGround
  have hsets : ComputableInPolyTime SetSystem.sets encSetSystem (encList (encList encNat)) :=
    computableInPolyTime_setSystemSets
  have hgl : ComputableInPolyTime (fun S : SetSystem ↦ S.ground.length) encSetSystem encUnary :=
    (ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)).comp hground
  have hsl : ComputableInPolyTime (fun S : SetSystem ↦ S.sets.length) encSetSystem encUnary :=
    (ComputableInPolyTime.length (enc := encList encNat)
      (encL := encList (encList encNat))).comp hsets
  have hn : ComputableInPolyTime
      (fun S : SetSystem ↦ if decide (S.ground.length = 0) then 1 else S.ground.length)
      encSetSystem encUnary :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hgl (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 1) hgl
  have hst : ComputableInPolyTime (fun S : SetSystem ↦ ceilPow2Triple S.sets.length)
      encSetSystem encUnarySt :=
    computableInPolyTime_ceilPow2Triple.comp hsl
  have hpack : ComputableInPolyTime
      (fun S : SetSystem ↦
        (S, (if decide (S.ground.length = 0) then 1 else S.ground.length,
          ceilPow2Triple S.sets.length)))
      encSetSystem encUnaryPack :=
    ComputableInPolyTime.id'.prod (hn.prod hst)
  have heq : unaryDFTAOfSetSystem =
      unaryDFTAOfPack ∘ fun S : SetSystem ↦
        (S, (if decide (S.ground.length = 0) then 1 else S.ground.length,
          ceilPow2Triple S.sets.length)) :=
    funext unaryDFTAOfSetSystem_eq_pack
  rw [heq]
  exact computableInPolyTime_unaryDFTAOfPack.comp hpack

/-! ### Part 3: Main inapproximability theorem (`main.tex:1078-1082`) -/

/-- **Lemma (`main.tex:1078-1082`)**: Assuming `P ≠ NP`, for every constant ratio `ρ`, there is
no polynomial-time algorithm approximating within ratio `ρ` the size `|l| + |r|` of the shortest
consistent non-ground-to-ground rewrite rule `l → r` for DFTAs over `SigUnary`. -/
theorem no_polyTime_const_approx_unary_rule_synthesis
    {α : Type} {enc : α ↪ List Bool} (hpne : P enc ≠ NP enc)
    (ρ : ℝ) :
    ¬ ∃ alg : EncDFTA → ℕ,
        ComputableInPolyTime alg encEncDFTA encNat ∧
        ∀ (A : EncDFTA) (hA : A.WellFormed), A.IsUnary → A.HasConsistentNonGroundGroundRule hA →
          (A.minNonGroundGroundRuleSize hA : ℝ) ≤ (alg A : ℝ) ∧
          (alg A : ℝ) ≤ ρ * (A.minNonGroundGroundRuleSize hA : ℝ) := by
  rintro ⟨alg, halg, happrox⟩
  let R : ℕ := Nat.ceil ρ + 1
  have hR_ge_ρ : ρ ≤ R := (Nat.le_ceil ρ).trans (by exact_mod_cast Nat.le_add_right _ 1)
  have hR_pos : 1 ≤ R := by dsimp only [R]; omega
  let r : ℝ := ((6 * R : ℕ) : ℝ)
  have hr_gt1 : 1 < r := by
    have : 1 < 6 * R := by omega
    dsimp only [r]; exact_mod_cast this
  let dec : SetSystem × ℕ → Bool := fun p ↦
    if decide (p.1.ground.length = 0) then true
    else if decide (p.2 = 0) || decide (p.1.sets.length = 0) then false
    else decide (alg (unaryDFTAOfSetSystem p.1) ≤
      5 * R * (ceilPow2Triple p.1.sets.length).1 * p.2)
  have hdec_pt : ComputableInPolyTime dec encSetCover encBool := by
    unfold dec
    have hgl : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.length)
        encSetCover encUnary :=
      ((ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)).comp
        computableInPolyTime_setSystemGround).comp (fst _ _)
    have hsl : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length)
        encSetCover encUnary :=
      ((ComputableInPolyTime.length (enc := encList encNat)
        (encL := encList (encList encNat))).comp
        computableInPolyTime_setSystemSets).comp (fst _ _)
    have hk : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2) encSetCover encNat := snd _ _
    have hdB : ComputableInPolyTime
        (fun p : SetSystem × ℕ ↦ (ceilPow2Triple p.1.sets.length).1) encSetCover encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((fst encUnary _).comp (computableInPolyTime_ceilPow2Triple.comp hsl))
    have hthresh : ComputableInPolyTime
        (fun p : SetSystem × ℕ ↦ 5 * R * (ceilPow2Triple p.1.sets.length).1 * p.2)
        encSetCover encNat :=
      ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (5 * R)) hdB) hk
    have halg_out : ComputableInPolyTime
        (fun p : SetSystem × ℕ ↦ alg (unaryDFTAOfSetSystem p.1)) encSetCover encNat :=
      halg.comp (computableInPolyTime_unaryDFTAOfSetSystem.comp (fst _ _))
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hgl (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite'
        (pt_boolOr (ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const 0))
          (ComputableInPolyTime.decide_eq' hsl (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.const false)
        (ComputableInPolyTime.binary_le' halg_out hthresh))
  have hmem : GapSetCover r ∈ PromiseP encSetCover := by
    rw [mem_PromiseP_iff]
    refine ⟨dec, hdec_pt, fun ⟨S, k⟩ hyes ↦ ?_, fun ⟨S, k⟩ hno ↦ ?_⟩
    · rw [GapSetCover, mem_yes_GapSetCoverFn] at hyes
      rcases hyes with ⟨hcov, hopt_le⟩
      dsimp only [dec]
      by_cases hg0 : S.ground.length = 0
      · simp [hg0]
      · have hg_pos : 0 < S.ground.length := Nat.pos_of_ne_zero hg0
        have hopt_pos : 1 ≤ S.optCoverSize := by
          obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
          obtain ⟨u₀, hu₀⟩ : ∃ u, u ∈ S.ground := List.exists_mem_of_length_pos hg_pos
          obtain ⟨i, hiC, _⟩ := hC u₀ hu₀
          have hpos : 0 < C.card := Finset.card_pos.2 ⟨i, hiC⟩
          omega
        have hk_pos : 1 ≤ k := le_trans hopt_pos hopt_le
        have hs_pos : 0 < S.sets.length := by
          obtain ⟨C, hC⟩ := hcov
          obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_length_pos hg_pos
          obtain ⟨i, _, _⟩ := hC u₀ hu₀
          exact Nat.pos_of_ne_zero (by intro h0; have := i.isLt; omega)
        have hkne : k ≠ 0 := by omega
        have hsne : S.sets.length ≠ 0 := by omega
        simp only [hg0, decide_false, Bool.false_eq_true, ↓reduceIte, hkne, hsne, Bool.or_self,
          decide_eq_true_eq]
        have hcomp := unaryDFTAOfSetSystem_complete hg_pos hcov
        have ha := happrox (unaryDFTAOfSetSystem S) (unaryDFTAOfSetSystem_wellFormed S)
          (unaryDFTAOfSetSystem_isUnary S) hcomp.1
        have hd_pos : 1 ≤ (ceilPow2Triple S.sets.length).1 := (ceilPow2Triple_spec _).1
        have hmin_le : (unaryDFTAOfSetSystem S).minNonGroundGroundRuleSize
            (unaryDFTAOfSetSystem_wellFormed S) ≤ 5 * (ceilPow2Triple S.sets.length).1 * k := by
          have hdk : 1 ≤ (ceilPow2Triple S.sets.length).1 * k := Nat.mul_pos hd_pos hk_pos
          have hmul : (ceilPow2Triple S.sets.length).1 * S.optCoverSize ≤
              (ceilPow2Triple S.sets.length).1 * k := Nat.mul_le_mul_left _ hopt_le
          linarith [hcomp.2]
        have hreal : (alg (unaryDFTAOfSetSystem S) : ℝ) ≤
            ((5 * R * (ceilPow2Triple S.sets.length).1 * k : ℕ) : ℝ) := by
          calc (alg (unaryDFTAOfSetSystem S) : ℝ)
              ≤ ρ * ((unaryDFTAOfSetSystem S).minNonGroundGroundRuleSize
                  (unaryDFTAOfSetSystem_wellFormed S) : ℝ) := ha.2
            _ ≤ (R : ℝ) * ((5 * (ceilPow2Triple S.sets.length).1 * k : ℕ) : ℝ) :=
                mul_le_mul hR_ge_ρ (by exact_mod_cast hmin_le) (Nat.cast_nonneg _)
                  (Nat.cast_nonneg _)
            _ = ((5 * R * (ceilPow2Triple S.sets.length).1 * k : ℕ) : ℝ) := by push_cast; ring
        exact_mod_cast hreal
    · rw [GapSetCover, mem_no_GapSetCoverFn] at hno
      rcases hno with ⟨hcov, hopt_ge, hk_lt⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        subst hk0; simp at hk_lt
      have hopt_ge_nat : 6 * R * k ≤ S.optCoverSize := by
        have : ((6 * R * k : ℕ) : ℝ) ≤ (S.optCoverSize : ℝ) := by
          simpa [r, Nat.cast_mul, mul_assoc] using hopt_ge
        exact_mod_cast this
      have hg_pos : 0 < S.ground.length := by
        by_contra hg0; push Not at hg0
        have hnil : S.ground = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hcov0 : S.IsCover (∅ : Finset (Fin S.sets.length)) := by
          intro u hu; rw [hnil] at hu; cases hu
        have hle0 : S.optCoverSize ≤ 0 := SetSystem.optCoverSize_le hcov0
        have : 1 ≤ 6 * R * k := by nlinarith
        omega
      have hs_pos : 0 < S.sets.length := by
        obtain ⟨C, hC⟩ := hcov
        obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_length_pos hg_pos
        obtain ⟨i, _, _⟩ := hC u₀ hu₀
        exact Nat.pos_of_ne_zero (by intro h0; have := i.isLt; omega)
      have hgne : S.ground.length ≠ 0 := by omega
      have hkne : k ≠ 0 := by omega
      have hsne : S.sets.length ≠ 0 := by omega
      dsimp only [dec]
      simp only [hgne, decide_false, Bool.false_eq_true, ↓reduceIte, hkne, hsne, Bool.or_self,
        decide_eq_false_iff_not, not_le]
      have hcomp := unaryDFTAOfSetSystem_complete hg_pos hcov
      have hsound := unaryDFTAOfSetSystem_sound hg_pos hcov
      have ha := happrox (unaryDFTAOfSetSystem S) (unaryDFTAOfSetSystem_wellFormed S)
        (unaryDFTAOfSetSystem_isUnary S) hcomp.1
      have halg_ge : (unaryDFTAOfSetSystem S).minNonGroundGroundRuleSize
          (unaryDFTAOfSetSystem_wellFormed S) ≤ alg (unaryDFTAOfSetSystem S) := by
        exact_mod_cast ha.1
      have hd_pos : 1 ≤ (ceilPow2Triple S.sets.length).1 := (ceilPow2Triple_spec _).1
      have h6 : 6 * R * (ceilPow2Triple S.sets.length).1 * k ≤
          (ceilPow2Triple S.sets.length).1 * S.optCoverSize := by
        have h1 := Nat.mul_le_mul_left (ceilPow2Triple S.sets.length).1 hopt_ge_nat
        linarith
      have hstrict : 5 * R * (ceilPow2Triple S.sets.length).1 * k <
          6 * R * (ceilPow2Triple S.sets.length).1 * k := by
        have : 0 < R * (ceilPow2Triple S.sets.length).1 * k :=
          Nat.mul_pos (Nat.mul_pos hR_pos hd_pos) hk_pos
        linarith
      omega
  exact GapSetCover_notMem_PromiseP hr_gt1 hpne hmem

/-- **Corollary (rule-synthesizing form of Lemma `main.tex:1078-1082`)**: Assuming `P ≠ NP`, for
every constant `ρ`, there is no polynomial-time algorithm that, given a unary DFTA `A`
admitting a consistent non-ground-to-ground rule, outputs such a rule whose size `|l| + |r|` is
within ratio `ρ` of the minimum. -/
theorem no_polyTime_const_approx_unary_rule_synthesizer
    {α : Type} {enc : α ↪ List Bool} (hpne : P enc ≠ NP enc)
    (ρ : ℝ) :
    ¬ ∃ synth : EncDFTA → EncRule,
        ComputableInPolyTime synth encEncDFTA encEncRule ∧
        ∀ (A : EncDFTA) (hA : A.WellFormed), A.IsUnary → A.HasConsistentNonGroundGroundRule hA →
          A.IsConsistentNonGroundGroundRule hA (synth A) ∧
          (((synth A).lhs.size + (synth A).rhs.size : ℕ) : ℝ) ≤
            ρ * (A.minNonGroundGroundRuleSize hA : ℝ) := by
  rintro ⟨synth, hsynth, hok⟩
  apply no_polyTime_const_approx_unary_rule_synthesis hpne ρ
  refine ⟨fun A ↦ (synth A).lhs.size + (synth A).rhs.size, ?_, fun A hA hU hex ↦ ?_⟩
  · have hsize : ComputableInPolyTime EncTerm.size EncTerm.enc encNat :=
      (ComputableInPolyTime.length_list_binary encToken).comp
        EncTerm.computableInPolyTime_toTokens
    have hl := hsize.comp (encEncRule_lhs_deg.computableInPolyTime.comp hsynth)
    have hr := hsize.comp (encEncRule_rhs_deg.computableInPolyTime.comp hsynth)
    exact ComputableInPolyTime.binary_add' hl hr
  · rcases hok A hA hU hex with ⟨hrule, hub⟩
    exact ⟨by exact_mod_cast A.minNonGroundGroundRuleSize_le hA hrule, hub⟩

end

end Papers.arxiv_2605_07710
