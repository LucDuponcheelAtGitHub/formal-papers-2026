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

public import Papers.arxiv_2605_07710.Complexity
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.List.GetD

/-!
# `coNP`-Hardness of Linear Positive Consistency

This module proves **Lemma (`main.tex:674-677`)**: checking positive consistency of a single
*linear* rewrite rule against a fixed minimal 4-state monotone DFTA `monEvalDFTA` is `coNP`-hard
(by polynomial-time reduction from `ThreeSATThreeᶜ`), establishing `coNP`-completeness of
`PosConsistencyProblem`.

## Main definitions

- `Papers.arxiv_2605_07710.monDelta`
- `Papers.arxiv_2605_07710.monEvalDFTA`
- `Papers.arxiv_2605_07710.threeSATThreeToLinearPosRule`

## Main results

- `Papers.arxiv_2605_07710.monEvalDFTA_isMinimal`
- `Papers.arxiv_2605_07710.monEvalDFTA_contextSubsumed_2_3`
- `Papers.arxiv_2605_07710.singleLinearPosConsistencyProblem_coNPHard` (`main.tex:674-677`)
- `Papers.arxiv_2605_07710.posConsistencyProblem_coNPComplete`
-/

namespace Papers.arxiv_2605_07710

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (fst snd prod)

public section

private theorem wellFormed_var_mon (A : EncDFTA) (x : ℕ) : (EncTerm.var x).WellFormed A :=
  EncTerm.wellFormed_var A x

private theorem wellFormed_singleton_mon (A : EncDFTA) {r : EncRule}
    (hl : r.lhs.WellFormed A) (hr : r.rhs.WellFormed A) : EncTRS.WellFormed A [r] := by
  rw [EncTRS.wellFormed_iff]
  intro r' hr'
  rw [List.mem_singleton.1 hr']
  exact ⟨hl, hr⟩

private theorem computableInPolyTime_id_encCNF_mon :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ φ) encCNF
      (encList (encList (encPair encNat encBool))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-! ### Part 2: `coNP`-hardness of single linear-rule positive consistency (`main.tex:674-677`) -/

/-- Transition function of the 4-state minimal monotone DFTA `monEvalDFTA`.
States: `0 = v0`, `1 = v1`, `2 = f0`, `3 = f1` (accepting `{3}`).
Symbols (`arities = [0, 0, 1, 1, 2, 2, 1, 2, 3]`):
`0: ff/0`, `1: tt/0`, `2: pos/1`, `3: neg/1`, `4: and/2`, `5: or/2`,
`6: eq1/1`, `7: eq2/2`, `8: eq3/3`. -/
@[expose] def monDelta : ℕ → List ℕ → ℕ
  | 0, [] => 0
  | 1, [] => 1
  | 2, [a] => if a == 1 || a == 3 then 3 else 2
  | 3, [a] => if a == 0 || a == 3 then 3 else 2
  | 4, [a, b] => if a == 3 && b == 3 then 3 else 2
  | 5, [a, b] => if a == 3 || b == 3 then 3 else 2
  | 6, [a] => if a == 0 || a == 1 then 3 else 2
  | 7, [a, b] => if (a == 0 && b == 0) || (a == 1 && b == 1) then 3 else 2
  | 8, [a, b, c] => if (a == 0 && b == 0 && c == 0) || (a == 1 && b == 1 && c == 1) then 3 else 2
  | _, _ => 2

/-- Fixed 4-state minimal monotone DFTA witnessing `coNP`-hardness of linear positive consistency
(`main.tex:674-677`). Every symbol of arity `≥ 1` maps into `{2, 3}` and is monotone in `2 ≤ 3`,
so `2 ≤_A 3` while `3 ≰_A 2`. -/
@[expose] def monEvalDFTA : EncDFTA where
  arities := [0, 0, 1, 1, 2, 2, 1, 2, 3]
  accept := [false, false, false, true]
  transitions :=
    [(0, [], monDelta 0 []), (1, [], monDelta 1 [])] ++
    ((List.range 4).map fun a ↦ (2, [a], monDelta 2 [a])) ++
    ((List.range 4).map fun a ↦ (3, [a], monDelta 3 [a])) ++
    ((List.range 4).flatMap fun a ↦ (List.range 4).map fun b ↦ (4, [a, b], monDelta 4 [a, b])) ++
    ((List.range 4).flatMap fun a ↦ (List.range 4).map fun b ↦ (5, [a, b], monDelta 5 [a, b])) ++
    ((List.range 4).map fun a ↦ (6, [a], monDelta 6 [a])) ++
    ((List.range 4).flatMap fun a ↦ (List.range 4).map fun b ↦ (7, [a, b], monDelta 7 [a, b])) ++
    ((List.range 4).flatMap fun a ↦ (List.range 4).flatMap fun b ↦ (List.range 4).map fun c ↦
      (8, [a, b, c], monDelta 8 [a, b, c]))

private theorem monDelta_lt_four (f : ℕ) (u : List ℕ) : monDelta f u < 4 := by
  unfold monDelta
  split <;> first | decide | (split_ifs <;> decide)

theorem monEvalDFTA_arities : monEvalDFTA.arities = [0, 0, 1, 1, 2, 2, 1, 2, 3] := rfl
theorem monEvalDFTA_accept : monEvalDFTA.accept = [false, false, false, true] := rfl
theorem monDelta_4 (a b : ℕ) : monDelta 4 [a, b] = if a == 3 && b == 3 then 3 else 2 := rfl
theorem monDelta_5 (a b : ℕ) : monDelta 5 [a, b] = if a == 3 || b == 3 then 3 else 2 := rfl
private theorem monDelta_4_eq_three (a b : ℕ) : monDelta 4 [a, b] = 3 ↔ a = 3 ∧ b = 3 := by
  rw [monDelta_4]; split_ifs with h <;> simp_all
private theorem monDelta_5_eq_three (a b : ℕ) : monDelta 5 [a, b] = 3 ↔ a = 3 ∨ b = 3 := by
  rw [monDelta_5]; split_ifs with h <;> simp_all
private theorem monDelta_7 (a b : ℕ) :
    monDelta 7 [a, b] = if (a == 0 && b == 0) || (a == 1 && b == 1) then 3 else 2 := rfl
private theorem monDelta_8 (a b c : ℕ) :
    monDelta 8 [a, b, c] =
      if (a == 0 && b == 0 && c == 0) || (a == 1 && b == 1 && c == 1) then 3 else 2 := rfl

private theorem isLinear_of_nodup (t : EncTerm) (h : t.varList.Nodup) : t.IsLinear :=
  (EncTerm.isLinear_iff t).2 h

private theorem mem_monEvalDFTA_transitions_iff (e : EncTransition) :
    e ∈ monEvalDFTA.transitions ↔
      e.1 < 9 ∧ e.2.1.length = monEvalDFTA.arities.getD e.1 0 ∧
      (∀ s ∈ e.2.1, s < 4) ∧ e.2.2 = monDelta e.1 e.2.1 := by
  rcases e with ⟨f, u, q⟩
  simp only [monEvalDFTA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range, Prod.mk.injEq]
  constructor
  · intro h
    rcases h with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · rcases h0 with ⟨rfl, rfl, rfl⟩; exact ⟨by decide, by rfl, by simp, rfl⟩
    · rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨by decide, by rfl, by simp, rfl⟩
    · rcases h2 with ⟨a, ha, rfl, rfl, rfl⟩; exact ⟨by decide, by rfl, by simpa using ha, rfl⟩
    · rcases h3 with ⟨a, ha, rfl, rfl, rfl⟩; exact ⟨by decide, by rfl, by simpa using ha, rfl⟩
    · rcases h4 with ⟨a, ha, b, hb, rfl, rfl, rfl⟩
      refine ⟨by decide, by rfl, fun s hs ↦ ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> assumption
    · rcases h5 with ⟨a, ha, b, hb, rfl, rfl, rfl⟩
      refine ⟨by decide, by rfl, fun s hs ↦ ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> assumption
    · rcases h6 with ⟨a, ha, rfl, rfl, rfl⟩; exact ⟨by decide, by rfl, by simpa using ha, rfl⟩
    · rcases h7 with ⟨a, ha, b, hb, rfl, rfl, rfl⟩
      refine ⟨by decide, by rfl, fun s hs ↦ ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> assumption
    · rcases h8 with ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩
      refine ⟨by decide, by rfl, fun s hs ↦ ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
  · rintro ⟨hf, hlen, hvals, rfl⟩
    interval_cases f
    · have hu : u = [] := List.eq_nil_of_length_eq_zero hlen; subst hu; simp
    · have hu : u = [] := List.eq_nil_of_length_eq_zero hlen; subst hu; simp
    · rcases u with _ | ⟨a, _ | _⟩ <;> simp at hlen
      simp [hvals a (by simp)]
    · rcases u with _ | ⟨a, _ | _⟩ <;> simp at hlen
      simp [hvals a (by simp)]
    · rcases u with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      simp [hvals a (by simp), hvals b (by simp)]
    · rcases u with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      simp [hvals a (by simp), hvals b (by simp)]
    · rcases u with _ | ⟨a, _ | _⟩ <;> simp at hlen
      simp [hvals a (by simp)]
    · rcases u with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      simp [hvals a (by simp), hvals b (by simp)]
    · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
      simp [hvals a (by simp), hvals b (by simp), hvals c (by simp)]

theorem monEvalDFTA_wellFormed : monEvalDFTA.WellFormed := by
  rw [EncDFTA.wellFormed_iff]
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro e he
    rcases (mem_monEvalDFTA_transitions_iff e).1 he with ⟨hf, hlen, hvals, hq⟩
    exact ⟨hf, hlen, hvals, hq ▸ monDelta_lt_four _ _⟩
  · have hnd1 : ∀ f : ℕ, ((List.range 4).map fun a ↦ (f, [a])).Nodup := fun f ↦
      List.nodup_range.map fun a b h ↦ by injection h with _ h'; injection h'
    have hnd2 : ∀ f : ℕ, ((List.range 4).flatMap fun a ↦
        (List.range 4).map fun b ↦ (f, [a, b])).Nodup := fun f ↦ by
      rw [List.nodup_flatMap]
      refine ⟨fun a _ ↦ List.nodup_range.map fun b₁ b₂ h ↦ by
          injection h with _ h'; injection h' with _ h''; injection h'',
        List.nodup_range.imp fun {a b} hab p hp1 hp2 ↦ ?_⟩
      simp only [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨b₁, _, rfl⟩
      rcases hp2 with ⟨b₂, _, heq⟩
      injection heq with _ hlist
      injection hlist with ha
      exact hab ha.symm
    have hnd3 : ∀ f : ℕ, ((List.range 4).flatMap fun a ↦ (List.range 4).flatMap fun b ↦
        (List.range 4).map fun c ↦ (f, [a, b, c])).Nodup := fun f ↦ by
      rw [List.nodup_flatMap]
      refine ⟨fun a _ ↦ by
        rw [List.nodup_flatMap]
        refine ⟨fun b _ ↦ List.nodup_range.map fun c₁ c₂ h ↦ by
            injection h with _ h'; injection h' with _ h''; injection h'' with _ h''';
            injection h''',
          List.nodup_range.imp fun {b₁ b₂} hb p hp1 hp2 ↦ ?_⟩
        simp only [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨c₁, _, rfl⟩
        rcases hp2 with ⟨c₂, _, heq⟩
        injection heq with _ hlist
        injection hlist with _ htail; injection htail with hb'
        exact hb hb'.symm,
        List.nodup_range.imp fun {a₁ a₂} ha p hp1 hp2 ↦ ?_⟩
      simp only [List.mem_flatMap, List.mem_map] at hp1 hp2
      rcases hp1 with ⟨b₁, _, c₁, _, rfl⟩
      rcases hp2 with ⟨b₂, _, c₂, _, heq⟩
      injection heq with _ hlist
      injection hlist with ha'
      exact ha ha'.symm
    have hblocks : ∀ (k : ℕ) (L : List (List (ℕ × List ℕ))),
        (∀ i (hi : i < L.length), L[i].Nodup ∧ ∀ p ∈ L[i], p.1 = k + i) →
        L.flatten.Nodup := by
      intro k L
      induction L generalizing k with
      | nil => intro _; simp
      | cons b bs ih =>
        intro h
        rw [List.flatten_cons, List.nodup_append]
        have hb := h 0 (by simp)
        refine ⟨hb.1, ih (k + 1) fun i hi ↦ ?_, fun p hp1 q hq heq ↦ ?_⟩
        · have hsucc := h (i + 1) (by simpa using hi)
          exact ⟨hsucc.1, fun p hp ↦ by rw [hsucc.2 p hp]; omega⟩
        · subst heq
          rw [List.mem_flatten] at hq
          rcases hq with ⟨b', hb', hpb'⟩
          rcases List.getElem_of_mem hb' with ⟨i, hi, rfl⟩
          have h1 := hb.2 p hp1
          have h2 := (h (i + 1) (by simpa using hi)).2 p hpb'
          omega
    let blocks : List (List (ℕ × List ℕ)) :=
      [ [(0, [])], [(1, [])],
        (List.range 4).map fun a ↦ (2, [a]),
        (List.range 4).map fun a ↦ (3, [a]),
        (List.range 4).flatMap fun a ↦ (List.range 4).map fun b ↦ (4, [a, b]),
        (List.range 4).flatMap fun a ↦ (List.range 4).map fun b ↦ (5, [a, b]),
        (List.range 4).map fun a ↦ (6, [a]),
        (List.range 4).flatMap fun a ↦ (List.range 4).map fun b ↦ (7, [a, b]),
        (List.range 4).flatMap fun a ↦ (List.range 4).flatMap fun b ↦
          (List.range 4).map fun c ↦ (8, [a, b, c]) ]
    have hkeys : monEvalDFTA.transitions.map (fun e ↦ (e.1, e.2.1)) = blocks.flatten := by
      simp [blocks, monEvalDFTA, List.map_flatMap, List.map_map, Function.comp_def,
        List.append_assoc]
    rw [hkeys]
    refine hblocks 0 blocks fun i hi ↦ ?_
    have hi9 : i < 9 := hi
    interval_cases i <;> simp only [blocks, List.getElem_cons_succ, List.getElem_cons_zero]
    · exact ⟨List.nodup_singleton _, fun p hp ↦ by rw [List.mem_singleton.1 hp]⟩
    · exact ⟨List.nodup_singleton _, fun p hp ↦ by rw [List.mem_singleton.1 hp]⟩
    · exact ⟨hnd1 2, fun p hp ↦ by simp only [List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl⟩
    · exact ⟨hnd1 3, fun p hp ↦ by simp only [List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl⟩
    · exact ⟨hnd2 4, fun p hp ↦ by
        simp only [List.mem_flatMap, List.mem_map] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩; rfl⟩
    · exact ⟨hnd2 5, fun p hp ↦ by
        simp only [List.mem_flatMap, List.mem_map] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩; rfl⟩
    · exact ⟨hnd1 6, fun p hp ↦ by simp only [List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl⟩
    · exact ⟨hnd2 7, fun p hp ↦ by
        simp only [List.mem_flatMap, List.mem_map] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩; rfl⟩
    · exact ⟨hnd3 8, fun p hp ↦ by
        simp only [List.mem_flatMap, List.mem_map] at hp
        rcases hp with ⟨_, _, _, _, _, _, rfl⟩; rfl⟩
  · intro f hf u hlen hvals
    exact ⟨monDelta f u, (mem_monEvalDFTA_transitions_iff (f, u, monDelta f u)).2
      ⟨hf, hlen, hvals, rfl⟩⟩

theorem monEvalDFTA_delta_val (f : monEvalDFTA.toSignature.Symbol)
    (u : Fin (monEvalDFTA.toSignature.arity f) → Fin monEvalDFTA.accept.length) :
    ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).delta f u).val =
      monDelta f.val (List.ofFn fun i ↦ (u i).val) := by
  rw [EncDFTA.toDFTA_delta_val monEvalDFTA_wellFormed]
  apply EncDFTA.lookupDelta_eq_of_mem monEvalDFTA_wellFormed
  rw [mem_monEvalDFTA_transitions_iff]
  refine ⟨f.isLt, ?_, ?_, rfl⟩
  · simp [List.getD_eq_getElem?_getD, f.isLt]
  · intro s hs; simp only [List.mem_ofFn] at hs; rcases hs with ⟨i, rfl⟩; exact (u i).isLt

theorem monEvalDFTA_isMinimal :
    (monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).IsMinimal
      (monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).lang := by
  let A := monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos
  rw [DFTA.isMinimal_iff_allReachable_distinguishable]
  refine ⟨?_, ?_⟩
  · rw [DFTA.allReachable_iff]
    have hc0 : ∀ (c : ℕ) (hc : c < 9) (har : monEvalDFTA.toSignature.arity ⟨c, hc⟩ = 0),
        ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTree
          (Term.constTree ⟨c, hc⟩ har)).val = monDelta c [] := by
      intro c hc har
      rw [DFTA.evalTree_constTree, monEvalDFTA_delta_val]
      congr 1; apply List.ext_getElem
      · simpa using har
      · intro i _ hi; simp at hi
    have h2 : ∀ (c : ℕ) (hc : c < 9) (har : monEvalDFTA.toSignature.arity ⟨c, hc⟩ = 0),
        ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTree
          (Term.app ⟨2, by decide⟩ (fun _ ↦ Term.constTree ⟨c, hc⟩ har))).val =
          monDelta 2 [monDelta c []] := by
      intro c hc har
      rw [DFTA.evalTree_app, monEvalDFTA_delta_val]
      congr 1; apply List.ext_getElem
      · rfl
      · intro i _ hi₂; have hi0 : i = 0 := by simp at hi₂; omega
        subst hi0; simpa using hc0 c hc har
    intro q
    rw [DFTA.reachable_iff]
    fin_cases q
    · exact ⟨Term.constTree ⟨0, by decide⟩ rfl, Fin.ext (hc0 0 (by decide) rfl)⟩
    · exact ⟨Term.constTree ⟨1, by decide⟩ rfl, Fin.ext (hc0 1 (by decide) rfl)⟩
    · exact ⟨Term.app ⟨2, by decide⟩ (fun _ ↦ Term.constTree ⟨0, by decide⟩ rfl),
        Fin.ext (h2 0 (by decide) rfl)⟩
    · exact ⟨Term.app ⟨2, by decide⟩ (fun _ ↦ Term.constTree ⟨1, by decide⟩ rfl),
        Fin.ext (h2 1 (by decide) rfl)⟩
  · rw [DFTA.distinguishable_iff]
    intro q₁ q₂ hse
    have hhole := (DFTA.stateEquiv_iff _ _ _).1 hse .hole
    rw [DFTA.evalContext_hole, DFTA.evalContext_hole] at hhole
    change monEvalDFTA.accept[q₁.val] = true ↔ monEvalDFTA.accept[q₂.val] = true at hhole
    let mkCtx : (f : ℕ) → (hf : f < 9) → monEvalDFTA.toSignature.arity ⟨f, hf⟩ = 1 →
        Context monEvalDFTA.toSignature := fun f hf har ↦
      Context.node ⟨f, hf⟩ ⟨0, har ▸ by decide⟩
        (fun j hj ↦ absurd (Fin.ext (by have : j.val < 1 := har ▸ j.isLt; omega)) hj) .hole
    have hctx_v : ∀ (f : ℕ) (hf : f < 9) (har : monEvalDFTA.toSignature.arity ⟨f, hf⟩ = 1)
        (q : Fin monEvalDFTA.accept.length),
        (A.evalContext (mkCtx f hf har) q).val = monDelta f [q.val] := by
      intro f hf har q
      dsimp only [A, mkCtx]
      rw [DFTA.evalContext_node, DFTA.evalContext_hole, monEvalDFTA_delta_val]
      congr 1
      apply List.ext_getElem
      · simpa using har
      · intro i _ hi₂; have hi0 : i = 0 := by simp at hi₂; omega
        subst hi0; simp
    have hpos := (DFTA.stateEquiv_iff _ _ _).1 hse (mkCtx 2 (by decide) rfl)
    have hneg := (DFTA.stateEquiv_iff _ _ _).1 hse (mkCtx 3 (by decide) rfl)
    have hacc_getD : ∀ q : Fin monEvalDFTA.accept.length,
        q ∈ A.accept ↔ monEvalDFTA.accept.getD q.val false = true := fun q ↦ by
      change monEvalDFTA.accept[q.val] = true ↔ _
      rw [List.getD_eq_getElem _ _ q.isLt]
    rw [hacc_getD, hacc_getD, hctx_v 2 (by decide) rfl q₁, hctx_v 2 (by decide) rfl q₂] at hpos
    rw [hacc_getD, hacc_getD, hctx_v 3 (by decide) rfl q₁, hctx_v 3 (by decide) rfl q₂] at hneg
    fin_cases q₁ <;> fin_cases q₂ <;> simp [monEvalDFTA, monDelta] at hhole hpos hneg ⊢

private theorem monDelta_mono_step (f : monEvalDFTA.toSignature.Symbol)
    (idx : Fin (monEvalDFTA.toSignature.arity f))
    (u₁ u₂ : Fin (monEvalDFTA.toSignature.arity f) → Fin monEvalDFTA.accept.length)
    (hagree : ∀ j, j ≠ idx → u₁ j = u₂ j)
    (hge : 2 ≤ (u₁ idx).val) (hle : (u₁ idx).val ≤ (u₂ idx).val) :
    2 ≤ monDelta f.val (List.ofFn fun i ↦ (u₁ i).val) ∧
    monDelta f.val (List.ofFn fun i ↦ (u₁ i).val) ≤
      monDelta f.val (List.ofFn fun i ↦ (u₂ i).val) := by
  have h1_eq : ∀ (k : ℕ) (hk : k < 9) (har : monEvalDFTA.toSignature.arity ⟨k, hk⟩ = 1)
      (u : Fin (monEvalDFTA.toSignature.arity ⟨k, hk⟩) → Fin monEvalDFTA.accept.length),
      (List.ofFn fun i ↦ (u i).val) = [(u ⟨0, har ▸ by decide⟩).val] := by
    intro k hk har u
    apply List.ext_getElem
    · simpa using har
    · intro i _ hi₂; have hi0 : i = 0 := by simp at hi₂; omega
      subst hi0; simp
  have h2_eq : ∀ (k : ℕ) (hk : k < 9) (har : monEvalDFTA.toSignature.arity ⟨k, hk⟩ = 2)
      (u : Fin (monEvalDFTA.toSignature.arity ⟨k, hk⟩) → Fin monEvalDFTA.accept.length),
      (List.ofFn fun i ↦ (u i).val) =
        [(u ⟨0, har ▸ by decide⟩).val, (u ⟨1, har ▸ by decide⟩).val] := by
    intro k hk har u
    apply List.ext_getElem
    · simpa using har
    · intro i _ hi₂; have hi : i < 2 := by simpa using hi₂
      interval_cases i <;> simp
  have h3_eq : ∀ (k : ℕ) (hk : k < 9) (har : monEvalDFTA.toSignature.arity ⟨k, hk⟩ = 3)
      (u : Fin (monEvalDFTA.toSignature.arity ⟨k, hk⟩) → Fin monEvalDFTA.accept.length),
      (List.ofFn fun i ↦ (u i).val) =
        [(u ⟨0, har ▸ by decide⟩).val, (u ⟨1, har ▸ by decide⟩).val,
         (u ⟨2, har ▸ by decide⟩).val] := by
    intro k hk har u
    apply List.ext_getElem
    · simpa using har
    · intro i _ hi₂; have hi : i < 3 := by simpa using hi₂
      interval_cases i <;> simp
  have h1_mono : ∀ (fv a₁ a₂ : ℕ), (fv = 2 ∨ fv = 3 ∨ fv = 6) →
      2 ≤ a₁ → a₁ ≤ a₂ → a₂ < 4 →
      2 ≤ monDelta fv [a₁] ∧ monDelta fv [a₁] ≤ monDelta fv [a₂] := by
    intro fv a₁ a₂ hfv h1 h2 h3
    have h1u : a₁ < 4 := by omega
    rcases hfv with rfl | rfl | rfl <;> interval_cases a₁ <;> interval_cases a₂ <;>
      first | omega | decide
  have h2_mono : ∀ (fv a₁ a₂ b : ℕ), (fv = 4 ∨ fv = 5 ∨ fv = 7) →
      2 ≤ a₁ → a₁ ≤ a₂ → a₂ < 4 → b < 4 →
      (2 ≤ monDelta fv [a₁, b] ∧ monDelta fv [a₁, b] ≤ monDelta fv [a₂, b]) ∧
      (2 ≤ monDelta fv [b, a₁] ∧ monDelta fv [b, a₁] ≤ monDelta fv [b, a₂]) := by
    intro fv a₁ a₂ b hfv h1 h2 h3 hb
    have h1u : a₁ < 4 := by omega
    rcases hfv with rfl | rfl | rfl <;> interval_cases a₁ <;> interval_cases a₂ <;>
      interval_cases b <;> first | omega | decide
  rcases f with ⟨fv, hfv⟩
  have hfv9 : fv < 9 := hfv
  have hlt1 : (u₁ idx).val < 4 := (u₁ idx).isLt
  have hlt2 : (u₂ idx).val < 4 := (u₂ idx).isLt
  interval_cases fv
  · exact Fin.elim0 idx
  · exact Fin.elim0 idx
  · rw [h1_eq 2 hfv rfl u₁, h1_eq 2 hfv rfl u₂]
    have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 idx.isLt)
    subst hidx; exact h1_mono 2 _ _ (Or.inl rfl) hge hle hlt2
  · rw [h1_eq 3 hfv rfl u₁, h1_eq 3 hfv rfl u₂]
    have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 idx.isLt)
    subst hidx; exact h1_mono 3 _ _ (Or.inr (Or.inl rfl)) hge hle hlt2
  · rw [h2_eq 4 hfv rfl u₁, h2_eq 4 hfv rfl u₂]
    have hidx2 : idx.val < 2 := idx.isLt
    rcases idx with ⟨iv, hiv⟩; dsimp only at hidx2 hge hle hlt1 hlt2
    interval_cases iv
    · rw [congrArg Fin.val (hagree ⟨1, Nat.one_lt_two⟩ (fun h ↦ by cases h))]
      exact (h2_mono 4 _ _ _ (Or.inl rfl) hge hle hlt2 (u₂ _).isLt).1
    · rw [congrArg Fin.val (hagree ⟨0, Nat.zero_lt_two⟩ (fun h ↦ by cases h))]
      exact (h2_mono 4 _ _ _ (Or.inl rfl) hge hle hlt2 (u₂ _).isLt).2
  · rw [h2_eq 5 hfv rfl u₁, h2_eq 5 hfv rfl u₂]
    have hidx2 : idx.val < 2 := idx.isLt
    rcases idx with ⟨iv, hiv⟩; dsimp only at hidx2 hge hle hlt1 hlt2
    interval_cases iv
    · rw [congrArg Fin.val (hagree ⟨1, Nat.one_lt_two⟩ (fun h ↦ by cases h))]
      exact (h2_mono 5 _ _ _ (Or.inr (Or.inl rfl)) hge hle hlt2 (u₂ _).isLt).1
    · rw [congrArg Fin.val (hagree ⟨0, Nat.zero_lt_two⟩ (fun h ↦ by cases h))]
      exact (h2_mono 5 _ _ _ (Or.inr (Or.inl rfl)) hge hle hlt2 (u₂ _).isLt).2
  · rw [h1_eq 6 hfv rfl u₁, h1_eq 6 hfv rfl u₂]
    have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 idx.isLt)
    subst hidx; exact h1_mono 6 _ _ (Or.inr (Or.inr rfl)) hge hle hlt2
  · rw [h2_eq 7 hfv rfl u₁, h2_eq 7 hfv rfl u₂]
    have hidx2 : idx.val < 2 := idx.isLt
    rcases idx with ⟨iv, hiv⟩; dsimp only at hidx2 hge hle hlt1 hlt2
    interval_cases iv
    · rw [congrArg Fin.val (hagree ⟨1, Nat.one_lt_two⟩ (fun h ↦ by cases h))]
      exact (h2_mono 7 _ _ _ (Or.inr (Or.inr rfl)) hge hle hlt2 (u₂ _).isLt).1
    · rw [congrArg Fin.val (hagree ⟨0, Nat.zero_lt_two⟩ (fun h ↦ by cases h))]
      exact (h2_mono 7 _ _ _ (Or.inr (Or.inr rfl)) hge hle hlt2 (u₂ _).isLt).2
  · rw [h3_eq 8 hfv rfl u₁, h3_eq 8 hfv rfl u₂]
    have hidx3 : idx.val < 3 := idx.isLt
    rcases idx with ⟨iv, hiv⟩; dsimp only at hidx3 hge hle hlt1 hlt2
    rw [monDelta_8, monDelta_8]
    interval_cases iv <;>
    · have ha1 : (u₁ ⟨_, hiv⟩).val ≠ 0 ∧ (u₁ ⟨_, hiv⟩).val ≠ 1 := by omega
      have ha2 : (u₂ ⟨_, hiv⟩).val ≠ 0 ∧ (u₂ ⟨_, hiv⟩).val ≠ 1 := by omega
      simp [ha1.1, ha1.2, ha2.1, ha2.2]

theorem monEvalDFTA_contextSubsumed_2_3 :
    (monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).ContextSubsumed
      ⟨2, by decide⟩ ⟨3, by decide⟩ := by
  let A := monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos
  have hmono : ∀ c : Context monEvalDFTA.toSignature,
      2 ≤ (A.evalContext c ⟨2, by decide⟩).val ∧
      (A.evalContext c ⟨2, by decide⟩).val ≤ (A.evalContext c ⟨3, by decide⟩).val := by
    intro c
    induction c with
    | hole => simp [DFTA.evalContext_hole]
    | node f idx sibs inner ih =>
      simp only [DFTA.evalContext_node]
      rw [monEvalDFTA_delta_val, monEvalDFTA_delta_val]
      refine monDelta_mono_step f idx _ _ (fun j hj ↦ by simp [hj]) ?_ ?_
      · simpa using ih.1
      · simpa using ih.2
  rw [DFTA.contextSubsumed_iff]
  intro c hc
  have hlt : (A.evalContext c ⟨3, by decide⟩).val < 4 := (A.evalContext c ⟨3, by decide⟩).isLt
  have hlt2 : (A.evalContext c ⟨2, by decide⟩).val < 4 := (A.evalContext c ⟨2, by decide⟩).isLt
  have hle := (hmono c).2
  have hacc : ∀ q : Fin monEvalDFTA.accept.length,
      q ∈ A.accept ↔ monEvalDFTA.accept.getD q.val false = true := fun q ↦ by
    change monEvalDFTA.accept[q.val] = true ↔ _
    rw [List.getD_eq_getElem _ _ q.isLt]
  rw [hacc] at hc ⊢
  have hval : (A.evalContext c ⟨2, by decide⟩).val = 3 := by
    interval_cases (A.evalContext c ⟨2, by decide⟩).val
    · simp [monEvalDFTA] at hc
    · simp [monEvalDFTA] at hc
    · simp [monEvalDFTA] at hc
    · rfl
  have h3 : (A.evalContext c ⟨3, by decide⟩).val = 3 := by omega
  rw [h3]; rfl

theorem monEvalDFTA_not_contextSubsumed_3_2 :
    ¬ (monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).ContextSubsumed
      ⟨3, by decide⟩ ⟨2, by decide⟩ := by
  rw [DFTA.contextSubsumed_iff]
  intro h
  have h0 := h .hole (by
    rw [DFTA.evalContext_hole]; change monEvalDFTA.accept[3] = true; rfl)
  rw [DFTA.evalContext_hole] at h0
  exact Bool.false_ne_true h0

/-! ### Reduction from `ThreeSATThreeᶜ` to `SingleLinearPosConsistencyProblem` -/

/-- Boolean check for the syntactic 3SAT-3 restrictions (clause width `≤ 3` and variable
occurrence count `≤ 3`). -/
def valid33Bool (φ : CNF ℕ) : Bool :=
  (φ.all fun c ↦ decide (c.length ≤ 3)) &&
  (φ.vars.all fun v ↦ decide ((φ.vars.filter fun w ↦ w == v).length ≤ 3))

private theorem valid33Bool_eq_true_iff (φ : CNF ℕ) :
    valid33Bool φ = true ↔ (∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) := by
  simp only [valid33Bool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    ← List.count_eq_length_filter]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h v _ ↦ h v⟩
  by_cases hv : v ∈ φ.vars
  · exact h v hv
  · simp [List.count_eq_zero.2 hv]

/-- Negated literal term over `monEvalDFTA` using `ThreeSATThree.numberCopy`. -/
def negLitMonTerm (lit : Literal (ℕ × ℕ × ℕ)) : EncTerm :=
  if lit.2 then .app 3 [.var (ThreeSATThree.numberCopy lit.1)]
  else .app 2 [.var (ThreeSATThree.numberCopy lit.1)]

/-- Negated clause (conjunction of negated literals) over `monEvalDFTA`. -/
def negClauseMonTerm (c : Clause (ℕ × ℕ × ℕ)) : EncTerm :=
  c.foldl (fun acc lit ↦ .app 4 [acc, negLitMonTerm lit]) (.app 2 [.app 1 []])

/-- De Morgan negation DNF term on the split formula `φ.occurrenceClauses`. -/
def monDNF (φ : CNF ℕ) : EncTerm :=
  φ.occurrenceClauses.foldl (fun acc c ↦ .app 5 [acc, negClauseMonTerm c]) (.app 2 [.app 0 []])

/-- Agreement term for the copies of one variable (arities 1, 2, or 3). -/
def copiesEqTerm (cs : List (ℕ × ℕ × ℕ)) : EncTerm :=
  match cs with
  | [c₁] => .app 6 [.var (ThreeSATThree.numberCopy c₁)]
  | [c₁, c₂] => .app 7 [.var (ThreeSATThree.numberCopy c₁), .var (ThreeSATThree.numberCopy c₂)]
  | [c₁, c₂, c₃] =>
    .app 8 [.var (ThreeSATThree.numberCopy c₁), .var (ThreeSATThree.numberCopy c₂),
      .var (ThreeSATThree.numberCopy c₃)]
  | _ => .app 2 [.app 0 []]

/-- Conjunction of variable-copy agreement terms over all distinct variables of `φ`. -/
def monAgree (φ : CNF ℕ) : EncTerm :=
  φ.distinctVars.foldl (fun acc v ↦ .app 4 [acc, copiesEqTerm (φ.occurrenceCopies v)])
    (.app 2 [.app 1 []])

/-- Polynomial-time many-one reduction from `ThreeSATThreeᶜ` to
`SingleLinearPosConsistencyProblem`. -/
def threeSATThreeToLinearPosRule (φ : CNF ℕ) : EncDFTA × EncRule :=
  (monEvalDFTA, if valid33Bool φ then ⟨monAgree φ, monDNF φ⟩
    else ⟨.app 2 [.app 0 []], .app 2 [.app 1 []]⟩)

private theorem monPosFF_wellFormed : (EncTerm.app 2 [.app 0 []]).WellFormed monEvalDFTA := by
  rw [EncTerm.wellFormed_app_iff]
  refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
  simp only [List.mem_singleton] at ha; subst ha
  exact (EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩

private theorem monPosTT_wellFormed : (EncTerm.app 2 [.app 1 []]).WellFormed monEvalDFTA := by
  rw [EncTerm.wellFormed_app_iff]
  refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
  simp only [List.mem_singleton] at ha; subst ha
  exact (EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩

private theorem negLitMonTerm_wellFormed (lit : Literal (ℕ × ℕ × ℕ)) :
    (negLitMonTerm lit).WellFormed monEvalDFTA := by
  unfold negLitMonTerm
  split_ifs <;>
  · rw [EncTerm.wellFormed_app_iff]
    refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
    simp only [List.mem_singleton] at ha; subst ha
    exact wellFormed_var_mon monEvalDFTA _

private theorem foldl_binOp_wellFormed {α : Type*} (f : ℕ) (hf : f < monEvalDFTA.arities.length)
    (har : monEvalDFTA.arities.getD f 0 = 2) (g : α → EncTerm)
    (hg : ∀ x, (g x).WellFormed monEvalDFTA) (l : List α) (acc : EncTerm)
    (hacc : acc.WellFormed monEvalDFTA) :
    (l.foldl (fun a x ↦ .app f [a, g x]) acc).WellFormed monEvalDFTA := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x l ih =>
    apply ih
    rw [EncTerm.wellFormed_app_iff]
    refine ⟨hf, by simpa using har.symm, fun a ha ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hacc
    · exact hg x

private theorem negClauseMonTerm_wellFormed (c : Clause (ℕ × ℕ × ℕ)) :
    (negClauseMonTerm c).WellFormed monEvalDFTA :=
  foldl_binOp_wellFormed 4 (by decide) rfl negLitMonTerm negLitMonTerm_wellFormed c _
    monPosTT_wellFormed

private theorem monDNF_wellFormed (φ : CNF ℕ) : (monDNF φ).WellFormed monEvalDFTA :=
  foldl_binOp_wellFormed 5 (by decide) rfl negClauseMonTerm negClauseMonTerm_wellFormed _ _
    monPosFF_wellFormed

private theorem copiesEqTerm_wellFormed (cs : List (ℕ × ℕ × ℕ)) :
    (copiesEqTerm cs).WellFormed monEvalDFTA := by
  unfold copiesEqTerm
  match cs with
  | [c₁] =>
    rw [EncTerm.wellFormed_app_iff]
    refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
    simp only [List.mem_singleton] at ha; subst ha
    exact wellFormed_var_mon monEvalDFTA _
  | [c₁, c₂] =>
    rw [EncTerm.wellFormed_app_iff]
    refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact wellFormed_var_mon monEvalDFTA _
  | [c₁, c₂, c₃] =>
    rw [EncTerm.wellFormed_app_iff]
    refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact wellFormed_var_mon monEvalDFTA _
  | [] | _ :: _ :: _ :: _ :: _ => exact monPosFF_wellFormed

private theorem monAgree_wellFormed (φ : CNF ℕ) : (monAgree φ).WellFormed monEvalDFTA :=
  foldl_binOp_wellFormed 4 (by decide) rfl (fun v ↦ copiesEqTerm (φ.occurrenceCopies v))
    (fun v ↦ copiesEqTerm_wellFormed _) _ _ monPosTT_wellFormed

private theorem monDNF_varList (φ : CNF ℕ) :
    (monDNF φ).varList = φ.occurrenceClauses.vars.map ThreeSATThree.numberCopy := by
  have hlit : ∀ lit : Literal (ℕ × ℕ × ℕ),
      (negLitMonTerm lit).varList = [ThreeSATThree.numberCopy lit.1] := by
    intro lit; unfold negLitMonTerm; split_ifs <;>
      simp [EncTerm.varList_app, EncTerm.varList_var]
  have hcl : ∀ (c : Clause (ℕ × ℕ × ℕ)) (acc : EncTerm),
      (c.foldl (fun a lit ↦ .app 4 [a, negLitMonTerm lit]) acc).varList =
        acc.varList ++ c.map fun l ↦ ThreeSATThree.numberCopy l.1 := by
    intro c
    induction c with
    | nil => intro acc; simp
    | cons lit c ih =>
      intro acc
      rw [List.foldl_cons, ih, EncTerm.varList_app]
      simp [hlit, List.append_assoc]
  have hcl0 : ∀ c : Clause (ℕ × ℕ × ℕ),
      (negClauseMonTerm c).varList = c.map fun l ↦ ThreeSATThree.numberCopy l.1 := by
    intro c
    simpa [negClauseMonTerm, EncTerm.varList_app] using hcl c (.app 2 [.app 1 []])
  have hphi : ∀ (ψ : CNF (ℕ × ℕ × ℕ)) (acc : EncTerm),
      (ψ.foldl (fun a c ↦ .app 5 [a, negClauseMonTerm c]) acc).varList =
        acc.varList ++ ψ.vars.map ThreeSATThree.numberCopy := by
    intro ψ
    induction ψ with
    | nil => intro acc; simp [CNF.vars]
    | cons c ψ ih =>
      intro acc
      rw [List.foldl_cons, ih, EncTerm.varList_app]
      simp [hcl0, CNF.vars, List.append_assoc]
  simpa [monDNF, EncTerm.varList_app] using hphi φ.occurrenceClauses (.app 2 [.app 0 []])

private theorem monDNF_isLinear (φ : CNF ℕ) : (monDNF φ).IsLinear := by
  apply isLinear_of_nodup
  rw [monDNF_varList]
  exact (CNF.nodup_vars_occurrenceClauses φ).map ThreeSATThree.numberCopy_injective

private theorem copiesEqTerm_varList {cs : List (ℕ × ℕ × ℕ)}
    (h1 : 1 ≤ cs.length) (h3 : cs.length ≤ 3) :
    (copiesEqTerm cs).varList = cs.map ThreeSATThree.numberCopy := by
  match cs with
  | [c₁] => simp [copiesEqTerm, EncTerm.varList_app, EncTerm.varList_var]
  | [c₁, c₂] => simp [copiesEqTerm, EncTerm.varList_app, EncTerm.varList_var]
  | [c₁, c₂, c₃] => simp [copiesEqTerm, EncTerm.varList_app, EncTerm.varList_var]
  | [] => simp at h1
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at h3; omega

private theorem monAgree_isLinear {φ : CNF ℕ} (hcnt : ∀ v, φ.vars.count v ≤ 3) :
    (monAgree φ).IsLinear := by
  have hgen : ∀ (vs : List ℕ) (acc : EncTerm),
      (∀ v ∈ vs, v ∈ φ.vars) →
      (vs.foldl (fun a v ↦ .app 4 [a, copiesEqTerm (φ.occurrenceCopies v)]) acc).varList =
        acc.varList ++ vs.flatMap fun v ↦ (φ.occurrenceCopies v).map ThreeSATThree.numberCopy := by
    intro vs
    induction vs with
    | nil => intro acc _; simp
    | cons v vs ih =>
      intro acc hvs
      rw [List.foldl_cons, ih _ (fun w hw ↦ hvs w (List.mem_cons_of_mem v hw)),
        EncTerm.varList_app]
      have hlen_pos : 1 ≤ (φ.occurrenceCopies v).length := by
        rw [CNF.length_occurrenceCopies]
        exact List.count_pos_iff.2 (hvs v (by simp))
      have hlen_le : (φ.occurrenceCopies v).length ≤ 3 := by
        rw [CNF.length_occurrenceCopies]
        exact hcnt v
      simp [copiesEqTerm_varList hlen_pos hlen_le, List.append_assoc]
  have hvl : (monAgree φ).varList =
      (φ.distinctVars.flatMap fun v ↦ φ.occurrenceCopies v).map ThreeSATThree.numberCopy := by
    have h := hgen φ.distinctVars (.app 2 [.app 1 []]) (fun v hv ↦ (CNF.mem_distinctVars.1 hv))
    simpa [monAgree, EncTerm.varList_app, List.map_flatMap] using h
  apply isLinear_of_nodup
  rw [hvl]
  apply List.Nodup.map ThreeSATThree.numberCopy_injective
  rw [List.nodup_flatMap]
  refine ⟨fun v _ ↦ (CNF.nodup_vars_occurrenceClauses φ).filter _, ?_⟩
  exact (CNF.nodup_distinctVars φ).imp fun {v₁ v₂} hne x hx1 hx2 ↦ by
    simp only [CNF.occurrenceCopies, List.mem_filter, beq_iff_eq] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)

private theorem eval_mon_app1 (f : ℕ) (hf : f < 9)
    (har : monEvalDFTA.toSignature.arity ⟨f, hf⟩ = 1)
    (t : EncTerm) (ht : t.WellFormed monEvalDFTA) (hw : (EncTerm.app f [t]).WellFormed monEvalDFTA)
    (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((EncTerm.app f [t]).toTerm monEvalDFTA hw) ρ).val =
      monDelta f [((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
        (t.toTerm monEvalDFTA ht) ρ).val] := by
  rw [EncTerm.toTerm_app, DFTA.evalTerm_app, monEvalDFTA_delta_val]
  congr 1
  apply List.ext_getElem
  · simpa using har
  · intro i hi₁ hi₂
    have hi0 : i = 0 := by simp at hi₂; omega
    subst hi0
    simp

private theorem eval_mon_app2 (f : ℕ) (hf : f < 9)
    (har : monEvalDFTA.toSignature.arity ⟨f, hf⟩ = 2)
    (t₁ t₂ : EncTerm) (ht₁ : t₁.WellFormed monEvalDFTA) (ht₂ : t₂.WellFormed monEvalDFTA)
    (hw : (EncTerm.app f [t₁, t₂]).WellFormed monEvalDFTA)
    (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((EncTerm.app f [t₁, t₂]).toTerm monEvalDFTA hw) ρ).val =
      monDelta f [((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
        (t₁.toTerm monEvalDFTA ht₁) ρ).val,
        ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
        (t₂.toTerm monEvalDFTA ht₂) ρ).val] := by
  rw [EncTerm.toTerm_app, DFTA.evalTerm_app, monEvalDFTA_delta_val]
  congr 1
  apply List.ext_getElem
  · simpa using har
  · intro i hi₁ hi₂
    have hi : i < 2 := by simpa using hi₂
    interval_cases i <;> simp

private theorem eval_mon_app3 (f : ℕ) (hf : f < 9)
    (har : monEvalDFTA.toSignature.arity ⟨f, hf⟩ = 3)
    (t₁ t₂ t₃ : EncTerm) (ht₁ : t₁.WellFormed monEvalDFTA)
    (ht₂ : t₂.WellFormed monEvalDFTA) (ht₃ : t₃.WellFormed monEvalDFTA)
    (hw : (EncTerm.app f [t₁, t₂, t₃]).WellFormed monEvalDFTA)
    (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((EncTerm.app f [t₁, t₂, t₃]).toTerm monEvalDFTA hw) ρ).val =
      monDelta f [((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
        (t₁.toTerm monEvalDFTA ht₁) ρ).val,
        ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
        (t₂.toTerm monEvalDFTA ht₂) ρ).val,
        ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
        (t₃.toTerm monEvalDFTA ht₃) ρ).val] := by
  rw [EncTerm.toTerm_app, DFTA.evalTerm_app, monEvalDFTA_delta_val]
  congr 1
  apply List.ext_getElem
  · simpa using har
  · intro i hi₁ hi₂
    have hi : i < 3 := by simpa using hi₂
    interval_cases i <;> simp

private theorem eval_mon_app0 (f : ℕ) (hf : f < 9)
    (har : monEvalDFTA.toSignature.arity ⟨f, hf⟩ = 0)
    (hw : (EncTerm.app f []).WellFormed monEvalDFTA) (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((EncTerm.app f []).toTerm monEvalDFTA hw) ρ).val = monDelta f [] := by
  rw [EncTerm.toTerm_app, DFTA.evalTerm_app, monEvalDFTA_delta_val]
  congr 1; apply List.ext_getElem
  · simpa using har
  · intro i _ hi; simp at hi

private theorem eval_monPosFF (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((EncTerm.app 2 [.app 0 []]).toTerm monEvalDFTA monPosFF_wellFormed) ρ).val = 2 := by
  have h0 : (EncTerm.app 0 []).WellFormed monEvalDFTA :=
    (EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩
  rw [eval_mon_app1 2 (by decide) rfl (.app 0 []) h0 monPosFF_wellFormed ρ,
    eval_mon_app0 0 (by decide) rfl h0 ρ]; rfl

private theorem eval_monPosTT (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((EncTerm.app 2 [.app 1 []]).toTerm monEvalDFTA monPosTT_wellFormed) ρ).val = 3 := by
  have h1 : (EncTerm.app 1 []).WellFormed monEvalDFTA :=
    (EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩
  rw [eval_mon_app1 2 (by decide) rfl (.app 1 []) h1 monPosTT_wellFormed ρ,
    eval_mon_app0 1 (by decide) rfl h1 ρ]; rfl

private theorem eval_monAgree (φ : CNF ℕ) (hcnt : ∀ v, φ.vars.count v ≤ 3)
    (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    2 ≤ ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((monAgree φ).toTerm monEvalDFTA (monAgree_wellFormed φ)) ρ).val ∧
    (((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((monAgree φ).toTerm monEvalDFTA (monAgree_wellFormed φ)) ρ).val = 3 ↔
      ∃ σ : ℕ → Bool, ∀ x ∈ φ.occurrenceClauses.vars,
        (ρ (ThreeSATThree.numberCopy x)).val = if σ x.1 then 1 else 0) := by
  let A := monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos
  have hcopies : ∀ (cs : List (ℕ × ℕ × ℕ)), 1 ≤ cs.length → cs.length ≤ 3 →
      2 ≤ (A.evalTerm ((copiesEqTerm cs).toTerm monEvalDFTA (copiesEqTerm_wellFormed cs)) ρ).val ∧
      ((A.evalTerm ((copiesEqTerm cs).toTerm monEvalDFTA (copiesEqTerm_wellFormed cs)) ρ).val = 3 ↔
        ∃ b : Bool, ∀ x ∈ cs, (ρ (ThreeSATThree.numberCopy x)).val = if b then 1 else 0) := by
    intro cs h1 h3
    match cs with
    | [c₁] =>
      simp only [copiesEqTerm]
      rw [eval_mon_app1 6 (by decide) rfl _ (wellFormed_var_mon _ _) _ ρ]
      simp only [EncTerm.toTerm_var, DFTA.evalTerm_var, List.mem_singleton, forall_eq]
      have hv1 : (ρ (ThreeSATThree.numberCopy c₁)).val < 4 := (ρ _).isLt
      interval_cases h : (ρ (ThreeSATThree.numberCopy c₁)).val
      · exact ⟨by decide, ⟨fun _ ↦ ⟨false, rfl⟩, fun _ ↦ by decide⟩⟩
      · exact ⟨by decide, ⟨fun _ ↦ ⟨true, rfl⟩, fun _ ↦ by decide⟩⟩
      · exact ⟨by decide, ⟨by decide, fun ⟨b, hb⟩ ↦ by cases b <;> simp at hb⟩⟩
      · exact ⟨by decide, ⟨by decide, fun ⟨b, hb⟩ ↦ by cases b <;> simp at hb⟩⟩
    | [c₁, c₂] =>
      simp only [copiesEqTerm]
      rw [eval_mon_app2 7 (by decide) rfl _ _ (wellFormed_var_mon _ _) (wellFormed_var_mon _ _)
        _ ρ]
      simp only [EncTerm.toTerm_var, DFTA.evalTerm_var, List.mem_cons, List.not_mem_nil, or_false]
      rw [monDelta_7]
      refine ⟨by split_ifs <;> decide, ?_⟩
      constructor
      · intro heq
        split_ifs at heq with hcond
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨h01, h02⟩ | ⟨h11, h12⟩
          · exact ⟨false, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
          · exact ⟨true, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
        · cases heq
      · rintro ⟨b, hb⟩
        have hb1 := hb c₁ (Or.inl rfl); have hb2 := hb c₂ (Or.inr rfl)
        cases b <;> simp [hb1, hb2]
    | [c₁, c₂, c₃] =>
      simp only [copiesEqTerm]
      rw [eval_mon_app3 8 (by decide) rfl _ _ _ (wellFormed_var_mon _ _) (wellFormed_var_mon _ _)
        (wellFormed_var_mon _ _) _ ρ]
      simp only [EncTerm.toTerm_var, DFTA.evalTerm_var, List.mem_cons, List.not_mem_nil, or_false]
      rw [monDelta_8]
      refine ⟨by split_ifs <;> decide, ?_⟩
      constructor
      · intro heq
        split_ifs at heq with hcond
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨h01, h02⟩, h03⟩ | ⟨⟨h11, h12⟩, h13⟩
          · exact ⟨false, fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption⟩
          · exact ⟨true, fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption⟩
        · cases heq
      · rintro ⟨b, hb⟩
        have hb1 := hb c₁ (Or.inl rfl)
        have hb2 := hb c₂ (Or.inr (Or.inl rfl))
        have hb3 := hb c₃ (Or.inr (Or.inr rfl))
        cases b <;> simp [hb1, hb2, hb3]
    | [] => simp at h1
    | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at h3; omega
  have hgen : ∀ (vs : List ℕ) (acc : EncTerm) (hacc : acc.WellFormed monEvalDFTA) (P : Prop),
      (∀ v ∈ vs, v ∈ φ.vars) →
      2 ≤ (A.evalTerm (acc.toTerm monEvalDFTA hacc) ρ).val →
      ((A.evalTerm (acc.toTerm monEvalDFTA hacc) ρ).val = 3 ↔ P) →
      ∀ (hfold : (vs.foldl (fun a v ↦ .app 4 [a, copiesEqTerm (φ.occurrenceCopies v)])
          acc).WellFormed monEvalDFTA),
      2 ≤ (A.evalTerm ((vs.foldl (fun a v ↦ .app 4 [a, copiesEqTerm (φ.occurrenceCopies v)])
          acc).toTerm monEvalDFTA hfold) ρ).val ∧
      ((A.evalTerm ((vs.foldl (fun a v ↦ .app 4 [a, copiesEqTerm (φ.occurrenceCopies v)])
          acc).toTerm monEvalDFTA hfold) ρ).val = 3 ↔
        P ∧ ∀ v ∈ vs, ∃ b : Bool, ∀ x ∈ φ.occurrenceCopies v,
          (ρ (ThreeSATThree.numberCopy x)).val = if b then 1 else 0) := by
    intro vs
    induction vs with
    | nil =>
      intro acc hacc P _ hge hiff hfold
      exact ⟨hge, by simpa using hiff⟩
    | cons v vs ih =>
      intro acc hacc P hvs hge hiff hfold
      have hv_pos : 1 ≤ (φ.occurrenceCopies v).length := by
        rw [CNF.length_occurrenceCopies]; exact List.count_pos_iff.2 (hvs v (by simp))
      have hv_le : (φ.occurrenceCopies v).length ≤ 3 := by
        rw [CNF.length_occurrenceCopies]; exact hcnt v
      have hstep_wf : (EncTerm.app 4 [acc, copiesEqTerm (φ.occurrenceCopies v)]).WellFormed
          monEvalDFTA := by
        rw [EncTerm.wellFormed_app_iff]
        refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hacc
        · exact copiesEqTerm_wellFormed _
      have hstep_eval :
          2 ≤ (A.evalTerm ((EncTerm.app 4 [acc, copiesEqTerm (φ.occurrenceCopies v)]).toTerm
              monEvalDFTA hstep_wf) ρ).val ∧
          ((A.evalTerm ((EncTerm.app 4 [acc, copiesEqTerm (φ.occurrenceCopies v)]).toTerm
              monEvalDFTA hstep_wf) ρ).val = 3 ↔
            P ∧ ∃ b : Bool, ∀ x ∈ φ.occurrenceCopies v,
              (ρ (ThreeSATThree.numberCopy x)).val = if b then 1 else 0) := by
        rw [eval_mon_app2 4 (by decide) rfl acc (copiesEqTerm (φ.occurrenceCopies v)) hacc
          (copiesEqTerm_wellFormed _) hstep_wf ρ]
        have h2 := (hcopies (φ.occurrenceCopies v) hv_pos hv_le).2
        refine ⟨by rw [monDelta_4]; split_ifs <;> decide, ?_⟩
        rw [monDelta_4_eq_three]
        exact and_congr hiff h2
      have hrec := ih _ hstep_wf _ (fun w hw ↦ hvs w (List.mem_cons_of_mem v hw))
        hstep_eval.1 hstep_eval.2 hfold
      refine ⟨hrec.1, hrec.2.trans ?_⟩
      constructor
      · rintro ⟨⟨hP, hv⟩, hrest⟩
        refine ⟨hP, fun w hw ↦ ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hv
        · exact hrest w hw'
      · rintro ⟨hP, hall⟩
        exact ⟨⟨hP, hall v (by simp)⟩, fun w hw ↦ hall w (List.mem_cons_of_mem v hw)⟩
  have hmain := hgen φ.distinctVars (.app 2 [.app 1 []]) monPosTT_wellFormed True
    (fun v hv ↦ CNF.mem_distinctVars.1 hv) (by rw [eval_monPosTT]; decide)
    (by rw [eval_monPosTT]; simp) (monAgree_wellFormed φ)
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  simp only [true_and]
  constructor
  · intro hall
    classical
    let σ : ℕ → Bool := fun v ↦
      if h : v ∈ φ.distinctVars then Classical.choose (hall v h) else false
    refine ⟨σ, fun x hx ↦ ?_⟩
    have hv : x.1 ∈ φ.distinctVars := by
      rw [CNF.mem_distinctVars, ← CNF.map_fst_vars_occurrenceClauses]
      exact List.mem_map.2 ⟨x, hx, rfl⟩
    have hch := Classical.choose_spec (hall x.1 hv) x (by simp [CNF.occurrenceCopies, hx])
    simpa [σ, hv] using hch
  · rintro ⟨σ, hσ⟩ v _
    refine ⟨σ v, fun x hx ↦ ?_⟩
    simp only [CNF.occurrenceCopies, List.mem_filter, beq_iff_eq] at hx
    simpa [hx.2] using hσ x hx.1

private theorem eval_monDNF (φ : CNF ℕ) (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    2 ≤ ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ).val ∧
    (∀ σ : ℕ → Bool,
      (∀ x ∈ φ.occurrenceClauses.vars,
        (ρ (ThreeSATThree.numberCopy x)).val = if σ x.1 then 1 else 0) →
      (((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
        ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ).val = 3 ↔
        φ.eval σ = false)) := by
  let A := monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos
  have hlit : ∀ (lit : Literal (ℕ × ℕ × ℕ)) (σ : ℕ → Bool),
      (ρ (ThreeSATThree.numberCopy lit.1)).val = (if σ lit.1.1 then 1 else 0) →
      ((A.evalTerm ((negLitMonTerm lit).toTerm monEvalDFTA (negLitMonTerm_wellFormed lit)) ρ).val =
        3 ↔ lit.eval (σ ∘ Prod.fst) = false) := by
    intro ⟨x, b⟩ σ hx
    cases b
    · simp only [negLitMonTerm, Bool.false_eq_true, ↓reduceIte]
      rw [eval_mon_app1 2 (by decide) rfl _ (wellFormed_var_mon _ _) _ ρ]
      simp only [EncTerm.toTerm_var, DFTA.evalTerm_var, Literal.eval_mk, Function.comp_apply]
      rw [hx]; cases σ x.1 <;> decide
    · simp only [negLitMonTerm, ↓reduceIte]
      rw [eval_mon_app1 3 (by decide) rfl _ (wellFormed_var_mon _ _) _ ρ]
      simp only [EncTerm.toTerm_var, DFTA.evalTerm_var, Literal.eval_mk, Function.comp_apply]
      rw [hx]; cases σ x.1 <;> decide
  have hcl : ∀ (c : Clause (ℕ × ℕ × ℕ)) (σ : ℕ → Bool),
      (∀ l ∈ c, (ρ (ThreeSATThree.numberCopy l.1)).val = if σ l.1.1 then 1 else 0) →
      ((A.evalTerm ((negClauseMonTerm c).toTerm monEvalDFTA (negClauseMonTerm_wellFormed c))
        ρ).val = 3 ↔ c.eval (σ ∘ Prod.fst) = false) := by
    intro c σ hc
    have hgen : ∀ (c' : Clause (ℕ × ℕ × ℕ)) (acc : EncTerm) (hacc : acc.WellFormed monEvalDFTA)
        (b : Bool),
        (∀ l ∈ c', (ρ (ThreeSATThree.numberCopy l.1)).val = if σ l.1.1 then 1 else 0) →
        ((A.evalTerm (acc.toTerm monEvalDFTA hacc) ρ).val = 3 ↔ b = true) →
        ∀ (hf : (c'.foldl (fun a lit ↦ .app 4 [a, negLitMonTerm lit]) acc).WellFormed monEvalDFTA),
        ((A.evalTerm ((c'.foldl (fun a lit ↦ .app 4 [a, negLitMonTerm lit]) acc).toTerm
            monEvalDFTA hf) ρ).val = 3 ↔
          (b && !c'.eval (σ ∘ Prod.fst)) = true) := by
      intro c'
      induction c' with
      | nil => intro acc hacc b _ hb hf; simpa [Clause.eval] using hb
      | cons lit c' ih =>
        intro acc hacc b hc' hb hf
        have hstep_wf : (EncTerm.app 4 [acc, negLitMonTerm lit]).WellFormed monEvalDFTA := by
          rw [EncTerm.wellFormed_app_iff]
          refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> [exact hacc; exact negLitMonTerm_wellFormed lit]
        have hstep_eval :
            (A.evalTerm ((EncTerm.app 4 [acc, negLitMonTerm lit]).toTerm monEvalDFTA
              hstep_wf) ρ).val = 3 ↔
            (b && !lit.eval (σ ∘ Prod.fst)) = true := by
          rw [eval_mon_app2 4 (by decide) rfl acc (negLitMonTerm lit) hacc
            (negLitMonTerm_wellFormed lit) hstep_wf ρ]
          have h2 := hlit lit σ (hc' lit (by simp))
          rw [Bool.and_eq_true, Bool.not_eq_true', monDelta_4_eq_three]
          exact and_congr hb h2
        have hrec := ih _ hstep_wf (b && !lit.eval (σ ∘ Prod.fst))
          (fun l hl ↦ hc' l (List.mem_cons_of_mem lit hl)) hstep_eval hf
        simpa [Clause.eval, Bool.not_or, Bool.and_assoc] using hrec
    simpa [negClauseMonTerm, Bool.not_eq_true'] using
      hgen c (.app 2 [.app 1 []]) monPosTT_wellFormed true hc (by rw [eval_monPosTT]; simp)
        (negClauseMonTerm_wellFormed c)
  have hge_gen : ∀ (ψ : CNF (ℕ × ℕ × ℕ)) (acc : EncTerm) (hacc : acc.WellFormed monEvalDFTA),
      2 ≤ (A.evalTerm (acc.toTerm monEvalDFTA hacc) ρ).val →
      ∀ (hf : (ψ.foldl (fun a c ↦ .app 5 [a, negClauseMonTerm c]) acc).WellFormed monEvalDFTA),
      2 ≤ (A.evalTerm ((ψ.foldl (fun a c ↦ .app 5 [a, negClauseMonTerm c]) acc).toTerm
          monEvalDFTA hf) ρ).val := by
    intro ψ
    induction ψ with
    | nil => intro acc hacc hge hf; exact hge
    | cons c ψ ih =>
      intro acc hacc _ hf
      have hstep_wf : (EncTerm.app 5 [acc, negClauseMonTerm c]).WellFormed monEvalDFTA := by
        rw [EncTerm.wellFormed_app_iff]
        refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> [exact hacc; exact negClauseMonTerm_wellFormed c]
      apply ih _ hstep_wf _ hf
      rw [eval_mon_app2 5 (by decide) rfl acc (negClauseMonTerm c) hacc
        (negClauseMonTerm_wellFormed c) hstep_wf ρ, monDelta_5]
      split_ifs <;> decide
  refine ⟨hge_gen _ _ monPosFF_wellFormed (by rw [eval_monPosFF]) (monDNF_wellFormed φ),
    fun σ hσ ↦ ?_⟩
  have hgen : ∀ (ψ : CNF (ℕ × ℕ × ℕ)) (acc : EncTerm) (hacc : acc.WellFormed monEvalDFTA)
      (b : Bool),
      (∀ c ∈ ψ, ∀ l ∈ c, (ρ (ThreeSATThree.numberCopy l.1)).val = if σ l.1.1 then 1 else 0) →
      ((A.evalTerm (acc.toTerm monEvalDFTA hacc) ρ).val = 3 ↔ b = true) →
      ∀ (hf : (ψ.foldl (fun a c ↦ .app 5 [a, negClauseMonTerm c]) acc).WellFormed monEvalDFTA),
      ((A.evalTerm ((ψ.foldl (fun a c ↦ .app 5 [a, negClauseMonTerm c]) acc).toTerm
          monEvalDFTA hf) ρ).val = 3 ↔
        (b || !ψ.eval (σ ∘ Prod.fst)) = true) := by
    intro ψ
    induction ψ with
    | nil => intro acc hacc b _ hb hf; simpa [CNF.eval] using hb
    | cons c ψ ih =>
      intro acc hacc b hψ hb hf
      have hstep_wf : (EncTerm.app 5 [acc, negClauseMonTerm c]).WellFormed monEvalDFTA := by
        rw [EncTerm.wellFormed_app_iff]
        refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> [exact hacc; exact negClauseMonTerm_wellFormed c]
      have hstep_eval :
          (A.evalTerm ((EncTerm.app 5 [acc, negClauseMonTerm c]).toTerm monEvalDFTA
            hstep_wf) ρ).val = 3 ↔
          (b || !c.eval (σ ∘ Prod.fst)) = true := by
        rw [eval_mon_app2 5 (by decide) rfl acc (negClauseMonTerm c) hacc
          (negClauseMonTerm_wellFormed c) hstep_wf ρ]
        have h2 := hcl c σ (hψ c (by simp))
        rw [Bool.or_eq_true, Bool.not_eq_true', monDelta_5_eq_three]
        exact or_congr hb h2
      have hrec := ih _ hstep_wf (b || !c.eval (σ ∘ Prod.fst))
        (fun c' hc' ↦ hψ c' (List.mem_cons_of_mem c hc')) hstep_eval hf
      simpa [CNF.eval, Bool.not_and, Bool.or_assoc] using hrec
  have hmain := hgen φ.occurrenceClauses (.app 2 [.app 0 []]) monPosFF_wellFormed false
    (fun c hc l hl ↦ hσ l.1 (by
      rw [CNF.mem_vars]
      exact ⟨c, hc, l.2, hl⟩))
    (by rw [eval_monPosFF]; simp) (monDNF_wellFormed φ)
  simpa [monDNF, Bool.not_eq_true', CNF.eval_occurrenceClauses] using hmain

private theorem monDNF_toTokens (φ : CNF ℕ) :
    (monDNF φ).toTokens =
      [(true, 0, 0), (true, 2, 1)] ++
      φ.occurrenceClauses.flatMap fun c ↦
        ([(true, 1, 0), (true, 2, 1)] ++
          c.flatMap fun lit ↦
            (if lit.2 then [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 3, 1)]
             else [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 2, 1)]) ++
              [(true, 4, 2)]) ++ [(true, 5, 2)] := by
  have hlit : ∀ lit : Literal (ℕ × ℕ × ℕ),
      (negLitMonTerm lit).toTokens =
        if lit.2 then [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 3, 1)]
        else [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 2, 1)] := by
    intro lit; unfold negLitMonTerm; split_ifs <;>
      simp [EncTerm.toTokens_app, EncTerm.toTokens_var]
  have hcl : ∀ (c : Clause (ℕ × ℕ × ℕ)) (acc : EncTerm),
      (c.foldl (fun a lit ↦ .app 4 [a, negLitMonTerm lit]) acc).toTokens =
        acc.toTokens ++ c.flatMap fun lit ↦
          (if lit.2 then [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 3, 1)]
           else [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 2, 1)]) ++ [(true, 4, 2)] := by
    intro c; induction c with
    | nil => intro acc; simp
    | cons lit c ih =>
      intro acc
      rw [List.foldl_cons, ih, EncTerm.toTokens_app]
      simp [hlit, List.append_assoc]
  have hcl0 : ∀ c : Clause (ℕ × ℕ × ℕ),
      (negClauseMonTerm c).toTokens =
        [(true, 1, 0), (true, 2, 1)] ++ c.flatMap fun lit ↦
          (if lit.2 then [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 3, 1)]
           else [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 2, 1)]) ++ [(true, 4, 2)] := by
    intro c
    have hbase : (EncTerm.app 2 [.app 1 []]).toTokens = [(true, 1, 0), (true, 2, 1)] := by
      simp [EncTerm.toTokens_app]
    simpa [negClauseMonTerm, hbase] using hcl c (.app 2 [.app 1 []])
  have hphi : ∀ (ψ : CNF (ℕ × ℕ × ℕ)) (acc : EncTerm),
      (ψ.foldl (fun a c ↦ .app 5 [a, negClauseMonTerm c]) acc).toTokens =
        acc.toTokens ++ ψ.flatMap fun c ↦ (negClauseMonTerm c).toTokens ++ [(true, 5, 2)] := by
    intro ψ; induction ψ with
    | nil => intro acc; simp
    | cons c ψ ih =>
      intro acc; rw [List.foldl_cons, ih, EncTerm.toTokens_app]; simp [List.append_assoc]
  have hbase0 : (EncTerm.app 2 [.app 0 []]).toTokens = [(true, 0, 0), (true, 2, 1)] := by
    simp [EncTerm.toTokens_app]
  simpa [monDNF, hbase0, hcl0] using hphi φ.occurrenceClauses (.app 2 [.app 0 []])

private def copiesEqTokens (cs : List (ℕ × ℕ × ℕ)) : List TermToken :=
  let n0 := ThreeSATThree.numberCopy (cs.getD 0 (0, 0, 0))
  let n1 := ThreeSATThree.numberCopy (cs.getD 1 (0, 0, 0))
  let n2 := ThreeSATThree.numberCopy (cs.getD 2 (0, 0, 0))
  if decide (cs.length = 1) then
    [(false, n0, 0), (true, 6, 1)]
  else if decide (cs.length = 2) then
    [(false, n0, 0), (false, n1, 0), (true, 7, 2)]
  else if decide (cs.length = 3) then
    [(false, n0, 0), (false, n1, 0), (false, n2, 0), (true, 8, 3)]
  else
    [(true, 0, 0), (true, 2, 1)]

private theorem copiesEqTerm_toTokens (cs : List (ℕ × ℕ × ℕ)) :
    (copiesEqTerm cs).toTokens = copiesEqTokens cs := by
  match cs with
  | [c₁] => simp [copiesEqTerm, copiesEqTokens, EncTerm.toTokens_app, EncTerm.toTokens_var]
  | [c₁, c₂] => simp [copiesEqTerm, copiesEqTokens, EncTerm.toTokens_app, EncTerm.toTokens_var]
  | [c₁, c₂, c₃] => simp [copiesEqTerm, copiesEqTokens, EncTerm.toTokens_app, EncTerm.toTokens_var]
  | [] => simp [copiesEqTerm, copiesEqTokens, EncTerm.toTokens_app]
  | _ :: _ :: _ :: _ :: _ => simp [copiesEqTerm, copiesEqTokens, EncTerm.toTokens_app]

private theorem monAgree_toTokens (φ : CNF ℕ) :
    (monAgree φ).toTokens =
      [(true, 1, 0), (true, 2, 1)] ++
      φ.distinctVars.flatMap fun v ↦
        copiesEqTokens (φ.occurrenceCopies v) ++ [(true, 4, 2)] := by
  have hgen : ∀ (vs : List ℕ) (acc : EncTerm),
      (vs.foldl (fun a v ↦ .app 4 [a, copiesEqTerm (φ.occurrenceCopies v)]) acc).toTokens =
        acc.toTokens ++ vs.flatMap fun v ↦
          copiesEqTokens (φ.occurrenceCopies v) ++ [(true, 4, 2)] := by
    intro vs; induction vs with
    | nil => intro acc; simp
    | cons v vs ih =>
      intro acc
      rw [List.foldl_cons, ih, EncTerm.toTokens_app]
      simp [copiesEqTerm_toTokens, List.append_assoc]
  have hbase : (EncTerm.app 2 [.app 1 []]).toTokens = [(true, 1, 0), (true, 2, 1)] := by
    simp [EncTerm.toTokens_app]
  simpa [monAgree, hbase] using hgen φ.distinctVars (.app 2 [.app 1 []])

private theorem computableInPolyTime_threeSATThreeToLinearPosRule :
    ComputableInPolyTime threeSATThreeToLinearPosRule encCNF (encPair encEncDFTA encEncRule) := by
  let encCopy := encPair encNat (encPair encUnary encUnary)
  let encOccCl := encList (encPair encCopy encBool)
  have hvalid : ComputableInPolyTime valid33Bool encCNF encBool := by
    unfold valid33Bool
    have hvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars) encCNF (encList encNat) :=
      (CNF.computableInPolyTime_vars encNat).comp computableInPolyTime_id_encCNF_mon
    have h1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ 3))
        encCNF encBool := by
      refine ComputableInPolyTime.allWithInput computableInPolyTime_id_encCNF_mon ?_
      let encC := encPair encCNF (encList (encPair encNat encBool))
      exact ComputableInPolyTime.binary_le'
        ((ComputableInPolyTime.length_list_binary (encPair encNat encBool)).comp (snd _ _))
        (ComputableInPolyTime.const 3)
    have h2 : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ φ.vars.all fun v ↦ decide ((φ.vars.filter fun w ↦ w == v).length ≤ 3))
        encCNF encBool := by
      refine ComputableInPolyTime.allWithInput hvars ?_
      let encV := encPair encCNF encNat
      have hfilt : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ ↦ p.1.vars.filter fun w ↦ w == p.2) encV (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput (hvars.comp (fst encCNF encNat)) ?_
        exact ComputableInPolyTime.beq (snd encV encNat)
          ((snd encCNF encNat).comp (fst encV encNat))
      exact ComputableInPolyTime.binary_le'
        ((ComputableInPolyTime.length_list_binary encNat).comp hfilt)
        (ComputableInPolyTime.const 3)
    exact pt_boolAnd h1 h2
  have hocc : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.occurrenceClauses)
      encCNF (encList encOccCl) :=
    (CNF.computableInPolyTime_occurrenceClauses encNat).comp computableInPolyTime_id_encCNF_mon
  have hdnf_toks : ComputableInPolyTime (fun φ : CNF ℕ ↦ (monDNF φ).toTokens)
      encCNF (encList encToken) := by
    have hcl : ComputableInPolyTime
        (fun p : CNF ℕ × Clause (ℕ × ℕ × ℕ) ↦
          ([(true, 1, 0), (true, 2, 1)] ++
            p.2.flatMap fun lit ↦
              (if lit.2 then [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 3, 1)]
               else [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 2, 1)]) ++
                [(true, 4, 2)]) ++ [(true, 5, 2)])
        (encPair encCNF encOccCl) (encList encToken) := by
      let encC := encPair encCNF encOccCl
      have hflat : ComputableInPolyTime
          (fun p : CNF ℕ × Clause (ℕ × ℕ × ℕ) ↦ p.2.flatMap fun lit ↦
            (if lit.2 then [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 3, 1)]
             else [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 2, 1)]) ++ [(true, 4, 2)])
          encC (encList encToken) := by
        refine ComputableInPolyTime.flatMapWithInput (snd encCNF encOccCl) ?_
        let encL := encPair encC (encPair encCopy encBool)
        have hnc : ComputableInPolyTime
            (fun q : (CNF ℕ × Clause (ℕ × ℕ × ℕ)) × Literal (ℕ × ℕ × ℕ) ↦
              ThreeSATThree.numberCopy q.2.1) encL encNat :=
          ThreeSATThree.computableInPolyTime_numberCopy.comp
            ((fst encCopy encBool).comp (snd encC (encPair encCopy encBool)))
        have hb : ComputableInPolyTime
            (fun q : (CNF ℕ × Clause (ℕ × ℕ × ℕ)) × Literal (ℕ × ℕ × ℕ) ↦ q.2.2) encL encBool :=
          (snd encCopy encBool).comp (snd encC (encPair encCopy encBool))
        have htv : ComputableInPolyTime
            (fun q : (CNF ℕ × Clause (ℕ × ℕ × ℕ)) × Literal (ℕ × ℕ × ℕ) ↦
              (false, ThreeSATThree.numberCopy q.2.1, 0)) encL encToken :=
          (ComputableInPolyTime.const false).prod (hnc.prod (ComputableInPolyTime.const 0))
        have ht1 := ComputableInPolyTime.cons' htv (ComputableInPolyTime.const [(true, 3, 1)])
        have ht2 := ComputableInPolyTime.cons' htv (ComputableInPolyTime.const [(true, 2, 1)])
        exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.ite' hb ht1 ht2)
          (ComputableInPolyTime.const [(true, 4, 2)])
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [(true, 1, 0), (true, 2, 1)])
          hflat)
        (ComputableInPolyTime.const [(true, 5, 2)])
    have hmain := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.const [(true, 0, 0), (true, 2, 1)])
      (ComputableInPolyTime.flatMapWithInput
        (f := fun _ c ↦
          ([(true, 1, 0), (true, 2, 1)] ++
            c.flatMap fun lit ↦
              (if lit.2 then [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 3, 1)]
               else [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 2, 1)]) ++
                [(true, 4, 2)]) ++ [(true, 5, 2)])
        hocc hcl)
    have heq : (fun φ : CNF ℕ ↦
          [(true, 0, 0), (true, 2, 1)] ++
          φ.occurrenceClauses.flatMap fun c ↦
            ([(true, 1, 0), (true, 2, 1)] ++
              c.flatMap fun lit ↦
                (if lit.2 then [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 3, 1)]
                 else [(false, ThreeSATThree.numberCopy lit.1, 0), (true, 2, 1)]) ++
                  [(true, 4, 2)]) ++ [(true, 5, 2)]) =
        fun φ ↦ (monDNF φ).toTokens := by
      funext φ; rw [monDNF_toTokens]
    rwa [heq] at hmain
  have hagree_toks : ComputableInPolyTime (fun φ : CNF ℕ ↦ (monAgree φ).toTokens)
      encCNF (encList encToken) := by
    have hdvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars)
        encCNF (encList encNat) :=
      (CNF.computableInPolyTime_distinctVars encNat).comp computableInPolyTime_id_encCNF_mon
    have hoccvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.occurrenceClauses.vars)
        encCNF (encList encCopy) :=
      (CNF.computableInPolyTime_vars encCopy).comp hocc
    have hperVar : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ copiesEqTokens (p.1.occurrenceCopies p.2) ++ [(true, 4, 2)])
        (encPair encCNF encNat) (encList encToken) := by
      let encV := encPair encCNF encNat
      have hcs : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.occurrenceCopies p.2)
          encV (encList encCopy) := by
        unfold CNF.occurrenceCopies
        refine ComputableInPolyTime.filterWithInput (hoccvars.comp (fst encCNF encNat)) ?_
        exact ComputableInPolyTime.beq
          ((fst encNat (encPair encUnary encUnary)).comp (snd encV encCopy))
          ((snd encCNF encNat).comp (fst encV encCopy))
      have hctok : ComputableInPolyTime
          (fun cs : List (ℕ × ℕ × ℕ) ↦ copiesEqTokens cs) (encList encCopy) (encList encToken) := by
        unfold copiesEqTokens
        let encCs := encList encCopy
        have hlen : ComputableInPolyTime (fun cs : List (ℕ × ℕ × ℕ) ↦ cs.length) encCs encNat :=
          ComputableInPolyTime.length_list_binary encCopy
        have hn : ∀ k : ℕ, ComputableInPolyTime
            (fun cs : List (ℕ × ℕ × ℕ) ↦ ThreeSATThree.numberCopy (cs.getD k (0, 0, 0)))
            encCs encNat := fun k ↦
          ThreeSATThree.computableInPolyTime_numberCopy.comp
            (ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'
              (ComputableInPolyTime.const k) (0, 0, 0))
        have ht : ∀ k : ℕ, ComputableInPolyTime
            (fun cs : List (ℕ × ℕ × ℕ) ↦
              (false, ThreeSATThree.numberCopy (cs.getD k (0, 0, 0)), 0))
            encCs encToken := fun k ↦
          (ComputableInPolyTime.const false).prod ((hn k).prod (ComputableInPolyTime.const 0))
        have hb1 := ComputableInPolyTime.cons' (ht 0) (ComputableInPolyTime.const [(true, 6, 1)])
        have hb2 := ComputableInPolyTime.cons' (ht 0)
          (ComputableInPolyTime.cons' (ht 1) (ComputableInPolyTime.const [(true, 7, 2)]))
        have hb3 := ComputableInPolyTime.cons' (ht 0)
          (ComputableInPolyTime.cons' (ht 1)
            (ComputableInPolyTime.cons' (ht 2) (ComputableInPolyTime.const [(true, 8, 3)])))
        exact ComputableInPolyTime.ite'
          (ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 1)) hb1
          (ComputableInPolyTime.ite'
            (ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 2)) hb2
            (ComputableInPolyTime.ite'
              (ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 3)) hb3
              (ComputableInPolyTime.const [(true, 0, 0), (true, 2, 1)])))
      exact ComputableInPolyTime.listAppend' (hctok.comp hcs)
        (ComputableInPolyTime.const [(true, 4, 2)])
    have hmain := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.const [(true, 1, 0), (true, 2, 1)])
      (ComputableInPolyTime.flatMapWithInput
        (f := fun φ v ↦ copiesEqTokens (φ.occurrenceCopies v) ++ [(true, 4, 2)])
        hdvars hperVar)
    have heq : (fun φ : CNF ℕ ↦
          [(true, 1, 0), (true, 2, 1)] ++
          φ.distinctVars.flatMap fun v ↦
            copiesEqTokens (φ.occurrenceCopies v) ++ [(true, 4, 2)]) =
        fun φ ↦ (monAgree φ).toTokens := by
      funext φ; rw [monAgree_toTokens]
    rwa [heq] at hmain
  have hdnf : ComputableInPolyTime monDNF encCNF EncTerm.enc := hdnf_toks
  have hagree : ComputableInPolyTime monAgree encCNF EncTerm.enc := hagree_toks
  have hruleYes : ComputableInPolyTime (fun φ : CNF ℕ ↦ EncRule.mk (monAgree φ) (monDNF φ))
      encCNF encEncRule := by
    have h := encEncRule_mk_deg.computableInPolyTime.comp (hagree.prod hdnf)
    exact h
  have hrule : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ if valid33Bool φ then EncRule.mk (monAgree φ) (monDNF φ)
        else EncRule.mk (.app 2 [.app 0 []]) (.app 2 [.app 1 []]))
      encCNF encEncRule :=
    ComputableInPolyTime.ite' hvalid hruleYes (ComputableInPolyTime.const _)
  exact (ComputableInPolyTime.const monEvalDFTA).prod hrule

theorem threeSATThreeToLinearPosRule_iff (φ : CNF ℕ) :
    φ ∈ ThreeSATThreeᶜ ↔
      threeSATThreeToLinearPosRule φ ∈ SingleLinearPosConsistencyProblem := by
  let A := monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos
  rw [Set.mem_compl_iff, mem_singleLinearPosConsistencyProblem_iff]
  dsimp only [threeSATThreeToLinearPosRule]
  change ¬ ((∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) ∧ φ.Satisfiable) ↔ _
  by_cases hval : valid33Bool φ = true
  · simp only [hval, ↓reduceIte]
    rcases (valid33Bool_eq_true_iff φ).1 hval with ⟨hw, hcnt⟩
    have hR : EncTRS.WellFormed monEvalDFTA [⟨monAgree φ, monDNF φ⟩] :=
      wellFormed_singleton_mon monEvalDFTA (monAgree_wellFormed φ) (monDNF_wellFormed φ)
    constructor
    · intro hnot
      have hunsat : ¬ φ.Satisfiable := fun hsat ↦ hnot ⟨hw, hcnt, hsat⟩
      refine ⟨monEvalDFTA_wellFormed, hR, monEvalDFTA_isMinimal,
        monAgree_isLinear hcnt, monDNF_isLinear φ, ?_⟩
      rw [DFTA.posConsistent_iff_contextSubsumed_reachable]
      intro rwRule hmemR ρ _
      rcases (EncTRS.mem_toTRS_iff _ _ hR rwRule).1 hmemR with ⟨r, hr, rfl⟩
      simp only [List.mem_singleton] at hr; subst hr
      have hL := eval_monAgree φ hcnt ρ
      have hRv := eval_monDNF φ ρ
      have hL_lt : (A.evalTerm ((monAgree φ).toTerm monEvalDFTA
          (monAgree_wellFormed φ)) ρ).val < 4 :=
        (A.evalTerm ((monAgree φ).toTerm monEvalDFTA (monAgree_wellFormed φ)) ρ).isLt
      have hR_lt : (A.evalTerm ((monDNF φ).toTerm monEvalDFTA
          (monDNF_wellFormed φ)) ρ).val < 4 :=
        (A.evalTerm ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ).isLt
      by_cases h3 :
          (A.evalTerm ((monAgree φ).toTerm monEvalDFTA (monAgree_wellFormed φ)) ρ).val = 3
      · rcases hL.2.1 h3 with ⟨σ, hσ⟩
        have hfalse : φ.eval σ = false := by
          cases h : φ.eval σ
          · rfl
          · exact absurd ⟨σ, h⟩ hunsat
        have hR3 : (A.evalTerm ((monDNF φ).toTerm monEvalDFTA
            (monDNF_wellFormed φ)) ρ).val = 3 :=
          (hRv.2 σ hσ).2 hfalse
        have heq : A.evalTerm ((monAgree φ).toTerm monEvalDFTA (monAgree_wellFormed φ)) ρ =
            A.evalTerm ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ :=
          Fin.ext (h3.trans hR3.symm)
        dsimp only; rw [heq, DFTA.contextSubsumed_iff]; intro c hc; exact hc
      · have hL2 : (A.evalTerm ((monAgree φ).toTerm monEvalDFTA
            (monAgree_wellFormed φ)) ρ).val = 2 := by
          have : 2 ≤ (A.evalTerm ((monAgree φ).toTerm monEvalDFTA
              (monAgree_wellFormed φ)) ρ).val := hL.1
          omega
        by_cases hR3 :
            (A.evalTerm ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ).val = 3
        · have he1 : A.evalTerm ((monAgree φ).toTerm monEvalDFTA (monAgree_wellFormed φ)) ρ =
              ⟨2, by decide⟩ := Fin.ext hL2
          have he2 : A.evalTerm ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ =
              ⟨3, by decide⟩ := Fin.ext hR3
          dsimp only; rw [he1, he2]
          exact monEvalDFTA_contextSubsumed_2_3
        · have hR2 : (A.evalTerm ((monDNF φ).toTerm monEvalDFTA
              (monDNF_wellFormed φ)) ρ).val = 2 := by
            have : 2 ≤ (A.evalTerm ((monDNF φ).toTerm monEvalDFTA
                (monDNF_wellFormed φ)) ρ).val := hRv.1
            omega
          have heq : A.evalTerm ((monAgree φ).toTerm monEvalDFTA (monAgree_wellFormed φ)) ρ =
              A.evalTerm ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ :=
            Fin.ext (hL2.trans hR2.symm)
          dsimp only; rw [heq, DFTA.contextSubsumed_iff]; intro c hc; exact hc
    · rintro ⟨_, _, _, _, _, hpos⟩ ⟨_, _, ⟨σ, hσ⟩⟩
      classical
      let ρ : ℕ → Fin monEvalDFTA.accept.length := fun y ↦
        if h : ∃ x : ℕ × ℕ × ℕ, ThreeSATThree.numberCopy x = y then
          if σ (Classical.choose h).1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
        else ⟨0, by decide⟩
      have hρ_copy : ∀ x : ℕ × ℕ × ℕ,
          (ρ (ThreeSATThree.numberCopy x)).val = if σ x.1 then 1 else 0 := by
        intro x
        have hex : ∃ z : ℕ × ℕ × ℕ, ThreeSATThree.numberCopy z = ThreeSATThree.numberCopy x :=
          ⟨x, rfl⟩
        have hch : Classical.choose hex = x :=
          ThreeSATThree.numberCopy_injective (Classical.choose_spec hex)
        dsimp only [ρ]
        rw [dite_eq_left_of_eq_true (eq_true hex), hch]
        cases σ x.1 <;> rfl
      have hL3 : (A.evalTerm ((monAgree φ).toTerm monEvalDFTA
          (monAgree_wellFormed φ)) ρ).val = 3 :=
        (eval_monAgree φ hcnt ρ).2.2 ⟨σ, fun x _ ↦ hρ_copy x⟩
      have hRne3 : (A.evalTerm ((monDNF φ).toTerm monEvalDFTA
          (monDNF_wellFormed φ)) ρ).val ≠ 3 := by
        intro h3
        have hfalse := ((eval_monDNF φ ρ).2 σ (fun x _ ↦ hρ_copy x)).1 h3
        rw [hσ] at hfalse; cases hfalse
      have hR2 : (A.evalTerm ((monDNF φ).toTerm monEvalDFTA
          (monDNF_wellFormed φ)) ρ).val = 2 := by
        have hge : 2 ≤ (A.evalTerm ((monDNF φ).toTerm monEvalDFTA
            (monDNF_wellFormed φ)) ρ).val := (eval_monDNF φ ρ).1
        have hlt : (A.evalTerm ((monDNF φ).toTerm monEvalDFTA
            (monDNF_wellFormed φ)) ρ).val < 4 :=
          (A.evalTerm ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ).isLt
        omega
      have hsub := (DFTA.posConsistent_iff_contextSubsumed_reachable A _).1 hpos _
        ((EncTRS.mem_toTRS_iff _ _ hR _).2 ⟨⟨monAgree φ, monDNF φ⟩, by simp, rfl⟩)
        ρ (fun v ↦ (DFTA.allReachable_iff _).1 monEvalDFTA_isMinimal.allReachable (ρ v))
      have he1 : A.evalTerm ((monAgree φ).toTerm monEvalDFTA (monAgree_wellFormed φ)) ρ =
          ⟨3, by decide⟩ := Fin.ext hL3
      have he2 : A.evalTerm ((monDNF φ).toTerm monEvalDFTA (monDNF_wellFormed φ)) ρ =
          ⟨2, by decide⟩ := Fin.ext hR2
      dsimp only at hsub; rw [he1, he2] at hsub
      exact monEvalDFTA_not_contextSubsumed_3_2 hsub
  · have hvalF : valid33Bool φ = false := Bool.eq_false_iff.2 hval
    simp only [hvalF, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ ((∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) ∧ φ.Satisfiable) := by
      rintro ⟨hw, hcnt, _⟩
      exact hval ((valid33Bool_eq_true_iff φ).2 ⟨hw, hcnt⟩)
    refine ⟨fun _ ↦ ?_, fun _ ↦ hnot⟩
    have hR : EncTRS.WellFormed monEvalDFTA [⟨.app 2 [.app 0 []], .app 2 [.app 1 []]⟩] :=
      wellFormed_singleton_mon monEvalDFTA monPosFF_wellFormed monPosTT_wellFormed
    have hlinL : (EncTerm.app 2 [.app 0 []]).IsLinear :=
      isLinear_of_nodup _ (by simp [EncTerm.varList_app])
    have hlinR : (EncTerm.app 2 [.app 1 []]).IsLinear :=
      isLinear_of_nodup _ (by simp [EncTerm.varList_app])
    refine ⟨monEvalDFTA_wellFormed, hR, monEvalDFTA_isMinimal, hlinL, hlinR, ?_⟩
    rw [DFTA.posConsistent_iff_contextSubsumed_reachable]
    intro rwRule hmemR ρ _
    rcases (EncTRS.mem_toTRS_iff _ _ hR rwRule).1 hmemR with ⟨r, hr, rfl⟩
    simp only [List.mem_singleton] at hr; subst hr
    have he1 : A.evalTerm ((EncTerm.app 2 [.app 0 []]).toTerm monEvalDFTA
        monPosFF_wellFormed) ρ = ⟨2, by decide⟩ := Fin.ext (eval_monPosFF ρ)
    have he2 : A.evalTerm ((EncTerm.app 2 [.app 1 []]).toTerm monEvalDFTA
        monPosTT_wellFormed) ρ = ⟨3, by decide⟩ := Fin.ext (eval_monPosTT ρ)
    dsimp only; rw [he1, he2]
    exact monEvalDFTA_contextSubsumed_2_3

/-- **Lemma (`main.tex:674-677`)**: checking positive consistency of a single linear rewrite rule
against a minimal DFTA is `coNP`-hard. -/
theorem singleLinearPosConsistencyProblem_coNPHard :
    Cslib.Complexity.coNPHard (encPair encEncDFTA encEncRule)
      SingleLinearPosConsistencyProblem :=
  ThreeSATThree_npHard.compl.trans
    ⟨threeSATThreeToLinearPosRule, computableInPolyTime_threeSATThreeToLinearPosRule,
      threeSATThreeToLinearPosRule_iff⟩

/-- **Corollary**: `PosConsistencyProblem` is `coNP`-complete. -/
theorem posConsistencyProblem_coNPComplete :
    Cslib.Complexity.coNPComplete (encPair encEncDFTA encEncTRS) PosConsistencyProblem := by
  refine ⟨posConsistencyProblem_mem_coNP, ThreeSATThree_npHard.compl.trans
    ⟨fun φ ↦ ((threeSATThreeToLinearPosRule φ).1, [(threeSATThreeToLinearPosRule φ).2]), ?_,
      fun φ ↦ ?_⟩⟩
  · have h1 := (fst encEncDFTA encEncRule).comp computableInPolyTime_threeSATThreeToLinearPosRule
    have h2 := (snd encEncDFTA encEncRule).comp computableInPolyTime_threeSATThreeToLinearPosRule
    exact h1.prod (ComputableInPolyTime.cons' h2 (ComputableInPolyTime.const []))
  · rw [threeSATThreeToLinearPosRule_iff φ, mem_singleLinearPosConsistencyProblem_iff,
      mem_posConsistencyProblem_iff]
    constructor
    · rintro ⟨hA, hR, _, _, _, hpos⟩; exact ⟨hA, hR, hpos⟩
    · rintro ⟨hA, hR, hpos⟩
      dsimp only [threeSATThreeToLinearPosRule] at hA hR hpos ⊢
      split_ifs at hA hR hpos ⊢ with hval
      · rcases (valid33Bool_eq_true_iff φ).1 hval with ⟨_, hcnt⟩
        exact ⟨hA, hR, monEvalDFTA_isMinimal, monAgree_isLinear hcnt, monDNF_isLinear φ, hpos⟩
      · refine ⟨hA, hR, monEvalDFTA_isMinimal, ?_, ?_, hpos⟩
        · exact isLinear_of_nodup _ (by simp [EncTerm.varList_app])
        · exact isLinear_of_nodup _ (by simp [EncTerm.varList_app])

end

end Papers.arxiv_2605_07710
