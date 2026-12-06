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

public import Papers.arxiv_2605_07710.Defs
public import Papers.arxiv_2605_07710.MyhillNerode
public import Papers.arxiv_2605_07710.Consistency
public import Papers.arxiv_2605_07710.Associativity
public import Papers.arxiv_2605_07710.Encoding
public import Papers.arxiv_2605_07710.PolyAlgorithms
public import Papers.arxiv_2605_07710.Complexity
public import Papers.arxiv_2605_07710.Hardness
public import Papers.arxiv_2605_07710.LinearPosHardness
public import Papers.arxiv_2605_07710.Synthesis
public import Papers.arxiv_2605_07710.UnarySync
public import Papers.arxiv_2605_07710.SynthesisInapprox
import Mathlib.Tactic.FinCases

/-!
# Learning Tree Automata with Term Rewriting (`arXiv:2605.07710`)

Complete Lean 4 formalization of Jakub Kopystiański and Jan Otop,
*"Learning Tree Automata with Term Rewriting"* (`arXiv:2605.07710`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

## Module overview

- `Defs`: Ranked signatures, terms, trees, contexts, DFTAs, term rewriting systems (reusing
  `Cslib.Foundations.Relation`), full/positive/negative consistency (`def:consistent`), active
  learning with advice, counterexample soundness, and convergent membership-query caching.
- `MyhillNerode`: Tree language congruence, Myhill–Nerode theorem for regular tree languages,
  existence and uniqueness of minimal DFTAs.
- `Consistency`: State-transformation characterization of full and positive consistency
  (`l:compute-inconsistency-witnesses`, `l:compute-inconsistency-witnesses-positive`), linear-term
  state-counting DP (`#_A[t]`), cumulative state counts (`Σ#_A[t]`), and the counterexample +
  sharp repair for the informal ground-RHS remark (`main.tex:665-667`).
- `Associativity`: Regularity characterization of associativity-consistent tree languages
  (`l:associativity`) and non-regularity of associativity-consistent odd-palindrome trees.
- `Encoding` & `PolyAlgorithms`: Explicit polynomial-time encodings (`EncTerm`, `EncRule`,
  `EncTRS`, `EncDFTA`) and polytime reachability, state-subsumption, and state-equivalence
  algorithms.
- `Complexity`, `Hardness`, `LinearPosHardness`: `coNP`-completeness of consistency and positive
  consistency, `P`-time decidability for bounded variable count, `coNP`-hardness of single
  ground-RHS consistency (`l:consistency-np-hard`), and `coNP`-hardness of single linear-rule
  positive consistency (`main.tex:674-677`).
- `Synthesis`, `UnarySync`, `SynthesisInapprox`: Ground characterizing TRS (`main.tex:1037-1039`),
  Černý pair-mergeability and `P`-time context-rule existence (`main.tex:1102-1127`), the unary
  synchronization bridge (`main.tex:1084-1095`), and constant-factor inapproximability of shortest
  consistent unary rules assuming `P ≠ NP` (`main.tex:1078-1082`).

## Non-vacuity witnesses

This umbrella module also provides unconditional non-degenerate intended-domain witnesses
confirming that the main definitions, decision problems, and headline theorem hypotheses are
jointly satisfiable on concrete non-trivial DFTAs, TRSs, and set systems.
-/

namespace Papers.arxiv_2605_07710

open Cslib.Complexity

public section

/-- Non-trivial 2-state permutation DFTA over `{c/0, neg/1}` swapping states `0 ↔ 1` with
accepting state `{1}`; admits no synchronizing context. -/
@[expose] def notPermDFTA : EncDFTA where
  arities := [0, 1]
  accept := [false, true]
  transitions := [(0, [], 0), (1, [0], 1), (1, [1], 0)]

/-- Concrete minimal 2-state unary DFTA over `SigUnary = {#/0, a/1, b/1, c/1}` (`a` swaps `0 ↔ 1`,
`b` synchronizes all states to `0`, `c` is identity; `accept = [true, false]`). -/
@[expose] def sampleUnarySyncDFTA : EncDFTA where
  arities := [0, 1, 1, 1]
  accept := [true, false]
  transitions := [
    (0, [], 0),
    (1, [0], 1), (1, [1], 0),
    (2, [0], 0), (2, [1], 0),
    (3, [0], 0), (3, [1], 1)
  ]

/-- Concrete non-degenerate 3-element, 3-set `SetSystem` with `optCoverSize = 2`. -/
@[expose] def sampleSetSystem : SetSystem where
  ground := [0, 1, 2]
  sets := [[0, 1], [1, 2], [0]]

private theorem monEvalDFTA_bin_val (f : Fin monEvalDFTA.arities.length)
    (hf : monEvalDFTA.toSignature.arity f = 2) (x y : ℕ)
    (ρ : ℕ → Fin monEvalDFTA.accept.length) :
    ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTerm
      (.app f fun i ↦ if i.val = 0 then .var x else .var y) ρ).val =
      monDelta f.val [(ρ x).val, (ρ y).val] := by
  rw [DFTA.evalTerm_app, monEvalDFTA_delta_val]
  congr 1; apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_cons, List.length_nil]; exact hf
  · intro i _ hi₂
    simp only [List.length_cons, List.length_nil] at hi₂
    interval_cases i <;> simp [DFTA.evalTerm_var]

private theorem evalTree_constTree_val {A : EncDFTA} (hA : A.WellFormed)
    (c : A.toSignature.Symbol) (hc : A.toSignature.arity c = 0) :
    ((A.toDFTA hA.accept_pos).evalTree (Term.constTree c hc)).val = A.lookupDelta c.val [] := by
  rw [DFTA.evalTree_constTree, EncDFTA.toDFTA_delta_val hA]
  congr 1
  exact List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; exact hc)

/-- Unconditional non-degenerate witness for `AdviceLearningInstance`: the 4-state minimal monotone
DFTA `monEvalDFTA` has a non-empty, non-universal regular language together with non-empty distinct
sound full-, positive-, and negative-consistency advice TRSs (`and(x, y) → and(y, x)`,
`and(x, y) → or(x, y)`, and `or(x, y) → and(x, y)`). -/
theorem witness_adviceLearningInstance :
    ∃ (inst : AdviceLearningInstance monEvalDFTA.toSignature ℕ),
      inst.target.Nonempty ∧ inst.targetᶜ.Nonempty ∧
      inst.adviceEq.Nonempty ∧ inst.advicePos.Nonempty ∧ inst.adviceNeg.Nonempty := by
  let A := monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos
  let tAnd : Term monEvalDFTA.toSignature ℕ :=
    .app ⟨4, by decide⟩ fun i ↦ if i.val = 0 then .var 0 else .var 1
  let tAndSwap : Term monEvalDFTA.toSignature ℕ :=
    .app ⟨4, by decide⟩ fun i ↦ if i.val = 0 then .var 1 else .var 0
  let tOr : Term monEvalDFTA.toSignature ℕ :=
    .app ⟨5, by decide⟩ fun i ↦ if i.val = 0 then .var 0 else .var 1
  let rEq : RewriteRule monEvalDFTA.toSignature ℕ := ⟨tAnd, tAndSwap⟩
  let rPos : RewriteRule monEvalDFTA.toSignature ℕ := ⟨tAnd, tOr⟩
  let rNeg : RewriteRule monEvalDFTA.toSignature ℕ := ⟨tOr, tAnd⟩
  have hAnd_val : ∀ ρ : ℕ → Fin monEvalDFTA.accept.length,
      (A.evalTerm tAnd ρ).val = monDelta 4 [(ρ 0).val, (ρ 1).val] :=
    monEvalDFTA_bin_val ⟨4, by decide⟩ rfl 0 1
  have hAndSwap_val : ∀ ρ : ℕ → Fin monEvalDFTA.accept.length,
      (A.evalTerm tAndSwap ρ).val = monDelta 4 [(ρ 1).val, (ρ 0).val] :=
    monEvalDFTA_bin_val ⟨4, by decide⟩ rfl 1 0
  have hOr_val : ∀ ρ : ℕ → Fin monEvalDFTA.accept.length,
      (A.evalTerm tOr ρ).val = monDelta 5 [(ρ 0).val, (ρ 1).val] :=
    monEvalDFTA_bin_val ⟨5, by decide⟩ rfl 0 1
  have hreach := (DFTA.allReachable_iff _).1 monEvalDFTA_isMinimal.allReachable
  have hsub23 : A.StateSubsumed ⟨2, by decide⟩ ⟨3, by decide⟩ :=
    (A.stateSubsumed_iff_contextSubsumed (hreach ⟨2, by decide⟩) (hreach ⟨3, by decide⟩)).2
      monEvalDFTA_contextSubsumed_2_3
  have hsub_and_or : ∀ ρ : ℕ → Fin monEvalDFTA.accept.length,
      A.StateSubsumed (A.evalTerm tAnd ρ) (A.evalTerm tOr ρ) := by
    intro ρ
    have hL := hAnd_val ρ
    have hR := hOr_val ρ
    rcases h0 : ρ 0 with ⟨q0, hq0⟩
    rcases h1 : ρ 1 with ⟨q1, hq1⟩
    rw [h0, h1] at hL hR
    have hq0' : q0 < 4 := hq0; have hq1' : q1 < 4 := hq1
    have hcases : (A.evalTerm tAnd ρ = A.evalTerm tOr ρ) ∨
        (A.evalTerm tAnd ρ = ⟨2, by decide⟩ ∧ A.evalTerm tOr ρ = ⟨3, by decide⟩) := by
      interval_cases q0 <;> interval_cases q1
      all_goals
        rw [monDelta_4] at hL
        rw [monDelta_5] at hR
        dsimp only at hL hR
        first
        | exact Or.inl (Fin.ext (hL.trans hR.symm))
        | exact Or.inr ⟨Fin.ext hL, Fin.ext hR⟩
    rcases hcases with heq | ⟨h2, h3⟩
    · rw [heq]; exact A.stateSubsumed_refl _
    · rw [h2, h3]; exact hsub23
  have hEq : Consistent ({rEq} : TRS monEvalDFTA.toSignature ℕ) A.lang := by
    rw [consistent_iff_evalTerm_eq monEvalDFTA_isMinimal]
    intro r hr; rw [Set.mem_singleton_iff] at hr; subst hr
    funext ρ
    apply Fin.ext
    rw [hAnd_val, hAndSwap_val]
    rcases h0 : ρ 0 with ⟨q0, hq0⟩; rcases h1 : ρ 1 with ⟨q1, hq1⟩
    have hq0' : q0 < 4 := hq0; have hq1' : q1 < 4 := hq1
    dsimp only
    interval_cases q0 <;> interval_cases q1 <;> decide
  have hPos : PosConsistent ({rPos} : TRS monEvalDFTA.toSignature ℕ) A.lang := by
    rw [DFTA.posConsistent_iff_transformSubsumed monEvalDFTA_isMinimal]
    intro r hr; rw [Set.mem_singleton_iff] at hr; subst hr
    rw [DFTA.transformSubsumed_iff]
    exact hsub_and_or
  have hNeg : NegConsistent ({rNeg} : TRS monEvalDFTA.toSignature ℕ) A.lang := by
    rw [DFTA.negConsistent_iff_transformSubsumed_rev monEvalDFTA_isMinimal]
    intro r hr; rw [Set.mem_singleton_iff] at hr; subst hr
    rw [DFTA.transformSubsumed_iff]
    exact hsub_and_or
  refine ⟨⟨A.lang, isRegularTreeLang_of_dfta A, {rEq}, {rPos}, {rNeg}, hEq, hPos, hNeg⟩,
    ?_, ?_, Set.singleton_nonempty _, Set.singleton_nonempty _, Set.singleton_nonempty _⟩
  · refine ⟨Term.app ⟨2, by decide⟩ (fun _ ↦ Term.constTree ⟨1, by decide⟩ rfl), ?_⟩
    rw [DFTA.mem_lang_iff]
    have hv : A.evalTree (Term.app ⟨2, by decide⟩
        (fun _ ↦ Term.constTree ⟨1, by decide⟩ rfl)) = ⟨3, by decide⟩ := by
      apply Fin.ext
      dsimp only [A]
      rw [DFTA.evalTree_app, monEvalDFTA_delta_val]
      have harg : (List.ofFn fun _ : Fin (monEvalDFTA.toSignature.arity ⟨2, by decide⟩) ↦
          ((monEvalDFTA.toDFTA monEvalDFTA_wellFormed.accept_pos).evalTree
            (Term.constTree ⟨1, by decide⟩ rfl)).val) = [1] := by
        apply List.ext_getElem
        · simp [monEvalDFTA_arities]
        · intro i _ hi₂
          have hi0 : i = 0 := by simp at hi₂; omega
          subst hi0
          simp only [List.getElem_ofFn, List.getElem_cons_zero]
          exact (evalTree_constTree_val monEvalDFTA_wellFormed ⟨1, by decide⟩ rfl).trans
            (by decide)
      rw [harg]; decide
    rw [hv]
    change monEvalDFTA.accept[3] = true
    decide
  · refine ⟨Term.constTree ⟨0, by decide⟩ rfl, ?_⟩
    rw [Set.mem_compl_iff, DFTA.mem_lang_iff]
    have hv : A.evalTree (Term.constTree ⟨0, by decide⟩ rfl) = ⟨0, by decide⟩ :=
      Fin.ext ((evalTree_constTree_val monEvalDFTA_wellFormed ⟨0, by decide⟩ rfl).trans
        (by decide))
    rw [hv]
    change monEvalDFTA.accept[0] ≠ true
    simp [monEvalDFTA_accept]

/-- Unconditional non-triviality witness for `SingleGroundConsistencyProblem` (both a non-trivial
member and a non-member over minimal 2-state `boolEvalDFTA`). -/
theorem witness_singleGroundConsistency_nontrivial :
    (boolEvalDFTA, ⟨.app 3 [.var 0, .app 0 []], .app 0 []⟩) ∈ SingleGroundConsistencyProblem ∧
    (boolEvalDFTA, ⟨.app 3 [.var 0, .app 1 []], .app 0 []⟩) ∉ SingleGroundConsistencyProblem := by
  have hwf_ff : (EncTerm.app 0 []).WellFormed boolEvalDFTA :=
    (EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, rfl, by simp⟩
  have hwf_andF : (EncTerm.app 3 [.var 0, .app 0 []]).WellFormed boolEvalDFTA := by
    rw [EncTerm.wellFormed_app_iff]
    refine ⟨by decide, rfl, fun a ha ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact EncTerm.wellFormed_var boolEvalDFTA 0
    · exact hwf_ff
  constructor
  · rw [mem_singleGroundConsistencyProblem_iff]
    have hR : EncTRS.WellFormed boolEvalDFTA [⟨.app 3 [.var 0, .app 0 []], .app 0 []⟩] := by
      rw [EncTRS.wellFormed_iff]
      intro r hr
      rw [List.mem_singleton.1 hr]
      exact ⟨hwf_andF, hwf_ff⟩
    have hgnd : (EncTerm.app 0 []).IsGround := by
      rw [EncTerm.isGround_iff, EncTerm.varList_app]; rfl
    refine ⟨boolEvalDFTA_wellFormed, hR, boolEvalDFTA_isMinimal, hgnd, ?_⟩
    rw [consistent_iff_evalTerm_eq boolEvalDFTA_isMinimal]
    intro r hr
    rcases (EncTRS.mem_toTRS_iff _ _ hR r).1 hr with ⟨er, her, rfl⟩
    rcases List.mem_singleton.1 her with rfl
    funext ρ
    apply Fin.ext
    simp only [EncTerm.toTerm_app, DFTA.evalTerm_app,
      EncDFTA.toDFTA_delta_val boolEvalDFTA_wellFormed]
    rw [show (List.ofFn _) = [(ρ 0).val, 0] from by
      apply List.ext_getElem
      · simp [boolEvalDFTA_arities]
      · intro i _ hi₂
        simp only [List.length_cons, List.length_nil] at hi₂
        interval_cases i
        · simp [EncTerm.toTerm_var, DFTA.evalTerm_var]
        · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero,
            EncTerm.toTerm_app, DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val boolEvalDFTA_wellFormed]
          rw [show (List.ofFn _) = ([] : List ℕ) from
            List.eq_nil_of_length_eq_zero (by simp [boolEvalDFTA_arities])]
          decide]
    rw [show (List.ofFn _) = ([] : List ℕ) from
      List.eq_nil_of_length_eq_zero (by simp [boolEvalDFTA_arities])]
    rcases hρ : ρ 0 with ⟨q0, hq0⟩
    have hq0' : q0 < 2 := hq0
    dsimp only
    interval_cases q0 <;> decide
  · rw [mem_singleGroundConsistencyProblem_iff]
    dsimp only
    rintro ⟨hA, hR, hMin, _, hcons⟩
    let erBad : EncRule := ⟨.app 3 [.var 0, .app 1 []], .app 0 []⟩
    have heq := (consistent_iff_evalTerm_eq hMin _).1 hcons
      ⟨erBad.lhs.toTerm boolEvalDFTA (hR.mem_lhs (r := erBad) (by simp [erBad])),
       erBad.rhs.toTerm boolEvalDFTA (hR.mem_rhs (r := erBad) (by simp [erBad]))⟩
      ((EncTRS.mem_toTRS_iff _ _ hR _).2 ⟨erBad, by simp [erBad], rfl⟩)
    have h1 := congrArg Fin.val (congr_fun heq (fun _ ↦ ⟨1, by decide⟩))
    simp only [erBad, EncTerm.toTerm_app, DFTA.evalTerm_app,
      EncDFTA.toDFTA_delta_val hA] at h1
    rw [show (List.ofFn _) = [1, 1] from by
      apply List.ext_getElem
      · simp [boolEvalDFTA_arities]
      · intro i _ hi₂
        simp only [List.length_cons, List.length_nil] at hi₂
        interval_cases i
        · simp [EncTerm.toTerm_var, DFTA.evalTerm_var]
        · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero,
            EncTerm.toTerm_app, DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val hA]
          rw [show (List.ofFn _) = ([] : List ℕ) from
            List.eq_nil_of_length_eq_zero (by simp [boolEvalDFTA_arities])]
          decide] at h1
    rw [show (List.ofFn _) = ([] : List ℕ) from
      List.eq_nil_of_length_eq_zero (by simp [boolEvalDFTA_arities])] at h1
    have h1' : (1 : ℕ) = 0 := h1
    omega

/-- Unconditional non-triviality witness for `ExistsConsistentContextGroundRule` (`main.tex:1102`):
`boolEvalDFTA` admits a consistent context-to-ground rule (`and(□, ff) → ff`), while the 2-state
permutation automaton `notPermDFTA` does not. -/
theorem witness_existsConsistentContextGroundRule_nontrivial :
    boolEvalDFTA ∈ ExistsConsistentContextGroundRule ∧
    notPermDFTA ∉ ExistsConsistentContextGroundRule := by
  constructor
  · rw [← EncDFTA.hasConsistentContextGroundRuleDec_eq_true_iff]; decide
  · rw [← EncDFTA.hasConsistentContextGroundRuleDec_eq_true_iff]; decide

/-- Unconditional non-degenerate witness for the unary synchronization bridge
(`unary_optSyncLen_le_minRuleSize_le`, `main.tex:1084-1095`) on minimal 2-state
`sampleUnarySyncDFTA`. -/
theorem witness_unarySyncBridge :
    ∃ (hA : sampleUnarySyncDFTA.WellFormed) (hU : sampleUnarySyncDFTA.IsUnary),
      (sampleUnarySyncDFTA.toDFTA hA.accept_pos).IsMinimal
        (sampleUnarySyncDFTA.toDFTA hA.accept_pos).lang ∧
      sampleUnarySyncDFTA.HasSyncWord hA hU ∧
      sampleUnarySyncDFTA.optSyncLen hA hU ≤
        sampleUnarySyncDFTA.minNonGroundGroundRuleSize hA ∧
      sampleUnarySyncDFTA.minNonGroundGroundRuleSize hA ≤
        2 * sampleUnarySyncDFTA.optSyncLen hA hU + 2 := by
  have hA : sampleUnarySyncDFTA.WellFormed :=
    (EncDFTA.wellFormedBool_eq_true_iff sampleUnarySyncDFTA).1 (by decide)
  have hU : sampleUnarySyncDFTA.IsUnary := (EncDFTA.isUnary_iff _).2 rfl
  have hMin : (sampleUnarySyncDFTA.toDFTA hA.accept_pos).IsMinimal
      (sampleUnarySyncDFTA.toDFTA hA.accept_pos).lang := by
    rw [DFTA.isMinimal_iff_allReachable_distinguishable]
    refine ⟨?_, ?_⟩
    · rw [DFTA.allReachable_iff]
      intro q
      have h0_eval : ((sampleUnarySyncDFTA.toDFTA hA.accept_pos).evalTree
          (Term.constTree ⟨0, by decide⟩ rfl)).val = 0 :=
        (evalTree_constTree_val hA ⟨0, by decide⟩ rfl).trans (by decide)
      fin_cases q
      · rw [DFTA.reachable_iff]
        exact ⟨Term.constTree ⟨0, by decide⟩ rfl, Fin.ext h0_eval⟩
      · rw [DFTA.reachable_iff]
        refine ⟨Term.app ⟨1, by decide⟩ (fun _ ↦ Term.constTree ⟨0, by decide⟩ rfl), Fin.ext ?_⟩
        rw [DFTA.evalTree_app, EncDFTA.toDFTA_delta_val hA]
        have harg : (List.ofFn fun _ : Fin (sampleUnarySyncDFTA.toSignature.arity ⟨1, by decide⟩) ↦
            ((sampleUnarySyncDFTA.toDFTA hA.accept_pos).evalTree
              (Term.constTree ⟨0, by decide⟩ rfl)).val) = [0] := by
          apply List.ext_getElem
          · simp [sampleUnarySyncDFTA]
          · intro i _ hi₂
            have hi0 : i = 0 := by simp at hi₂; omega
            subst hi0; simpa using h0_eval
        rw [harg]; decide
    · rw [DFTA.distinguishable_iff]
      intro q₁ q₂ hse
      have h0 := (DFTA.stateEquiv_iff _ _ _).1 hse .hole
      rw [DFTA.evalContext_hole, DFTA.evalContext_hole] at h0
      change sampleUnarySyncDFTA.accept[q₁.val] = true ↔
        sampleUnarySyncDFTA.accept[q₂.val] = true at h0
      fin_cases q₁ <;> fin_cases q₂ <;> simp [sampleUnarySyncDFTA] at h0 ⊢
  have hsync : sampleUnarySyncDFTA.HasSyncWord hA hU := by
    rw [EncDFTA.hasSyncWord_iff]
    refine ⟨[⟨1, by decide⟩], (EncDFTA.isSyncWord_iff _ _ _ _).2 ⟨⟨0, hA.accept_pos⟩, fun q ↦ ?_⟩⟩
    apply Fin.ext
    rw [EncDFTA.evalUnaryWord_cons, EncDFTA.evalUnaryWord_nil, EncDFTA.unaryStep_val]
    rcases q with ⟨qv, hqv⟩
    have hqv2 : qv < 2 := hqv
    dsimp only
    interval_cases qv <;> decide
  have hbr := unary_optSyncLen_le_minRuleSize_le hA hU hMin hsync
  exact ⟨hA, hU, hMin, hsync, hbr.2.1, hbr.2.2⟩

/-- Unconditional non-degenerate intended-domain witness for `unaryDFTAOfSetSystem`: on the
3-element, 3-set `sampleSetSystem` (`optCoverSize = 2`), `unaryDFTAOfSetSystem sampleSetSystem`
has `13` states, is well-formed and unary, and satisfies both completeness and soundness bounds
(`4 ≤ minNonGroundGroundRuleSize ≤ 8`). -/
theorem witness_unaryDFTAOfSetSystem_nondegenerate :
    let A := unaryDFTAOfSetSystem sampleSetSystem
    let hA := unaryDFTAOfSetSystem_wellFormed sampleSetSystem
    A.accept.length = 13 ∧ A.IsUnary ∧ A.HasConsistentNonGroundGroundRule hA ∧
    4 ≤ A.minNonGroundGroundRuleSize hA ∧ A.minNonGroundGroundRuleSize hA ≤ 8 := by
  have hg : 0 < sampleSetSystem.ground.length := by decide
  have hC : sampleSetSystem.IsCover ({⟨0, by decide⟩, ⟨1, by decide⟩} :
      Finset (Fin sampleSetSystem.sets.length)) := by
    intro u hu
    simp only [sampleSetSystem, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide, by decide⟩
  have hcov : sampleSetSystem.Coverable := ⟨_, hC⟩
  have hopt_le : sampleSetSystem.optCoverSize ≤ 2 := SetSystem.optCoverSize_le hC
  have hopt_ge : 2 ≤ sampleSetSystem.optCoverSize := by
    rw [SetSystem.le_optCoverSize_iff hcov]
    intro C hIC
    obtain ⟨i0, hi0, h0⟩ := hIC 0 (by decide)
    obtain ⟨i2, hi2, h2⟩ := hIC 2 (by decide)
    have hne : i0 ≠ i2 := by
      intro heq; subst heq
      fin_cases i0 <;> simp [sampleSetSystem] at h0 h2
    have hsub : ({i0, i2} : Finset _) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2le : 2 ≤ ({i0, i2} : Finset _).card := by rw [Finset.card_pair hne]
    exact h2le.trans (Finset.card_le_card hsub)
  have hopt : sampleSetSystem.optCoverSize = 2 := le_antisymm hopt_le hopt_ge
  have hcomp := unaryDFTAOfSetSystem_complete hg hcov
  have hsound := unaryDFTAOfSetSystem_sound hg hcov
  have hd : (ceilPow2Triple sampleSetSystem.sets.length).1 = 2 := by decide
  refine ⟨by decide, unaryDFTAOfSetSystem_isUnary _, hcomp.1, ?_, ?_⟩
  · dsimp only at hsound; rw [hd, hopt] at hsound; exact hsound
  · dsimp only at hcomp; rw [hd, hopt] at hcomp; exact hcomp.2

end

end Papers.arxiv_2605_07710
