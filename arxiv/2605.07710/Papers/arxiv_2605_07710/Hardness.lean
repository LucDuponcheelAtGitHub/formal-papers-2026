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
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

/-!
# `coNP`-Hardness of Single-Rule Consistency

This module proves **Lemma `l:consistency-np-hard`** (`main.tex:528-532`): checking consistency of
a single (non-linear) rewrite rule with a ground right-hand side against a fixed minimal 2-state
DFTA `boolEvalDFTA` is `coNP`-hard (by polynomial-time reduction from `UNSAT`), establishing
`coNP`-completeness of `ConsistencyProblem`.

## Main definitions

- `Papers.arxiv_2605_07710.boolEvalDFTA`
- `Papers.arxiv_2605_07710.unsatToConsistencyRule`

## Main results

- `Papers.arxiv_2605_07710.singleGroundConsistencyProblem_coNPHard` (`main.tex:528-532`)
- `Papers.arxiv_2605_07710.consistencyProblem_coNPComplete`
-/

namespace Papers.arxiv_2605_07710

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (fst snd prod)

public section

/-! ### Shared helpers -/

private theorem wellFormed_var (A : EncDFTA) (x : ℕ) : (EncTerm.var x).WellFormed A :=
  EncTerm.wellFormed_var A x

private theorem wellFormed_singleton (A : EncDFTA) {r : EncRule}
    (hl : r.lhs.WellFormed A) (hr : r.rhs.WellFormed A) : EncTRS.WellFormed A [r] := by
  rw [EncTRS.wellFormed_iff]
  intro r' hr'
  rw [List.mem_singleton.1 hr']
  exact ⟨hl, hr⟩

private theorem computableInPolyTime_id_encCNF :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ φ) encCNF
      (encList (encList (encPair encNat encBool))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-! ### Part 1: `coNP`-hardness of single-rule consistency (`main.tex:528-532`) -/

/-- Fixed 2-state minimal Boolean-evaluation DFTA over `{ff/0, tt/0, not/1, and/2, or/2}`
(`main.tex:535-547`). State `0` is `false` (rejecting) and state `1` is `true` (accepting). -/
@[expose] def boolEvalDFTA : EncDFTA where
  arities := [0, 0, 1, 2, 2]
  accept := [false, true]
  transitions := [
    (0, [], 0),
    (1, [], 1),
    (2, [0], 1), (2, [1], 0),
    (3, [0, 0], 0), (3, [0, 1], 0), (3, [1, 0], 0), (3, [1, 1], 1),
    (4, [0, 0], 0), (4, [0, 1], 1), (4, [1, 0], 1), (4, [1, 1], 1)
  ]

theorem boolEvalDFTA_arities : boolEvalDFTA.arities = [0, 0, 1, 2, 2] := rfl

theorem boolEvalDFTA_wellFormed : boolEvalDFTA.WellFormed :=
  (EncDFTA.wellFormedBool_eq_true_iff boolEvalDFTA).1 (by decide)

theorem boolEvalDFTA_isMinimal :
    (boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).IsMinimal
      (boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).lang := by
  rw [DFTA.isMinimal_iff_allReachable_distinguishable]
  refine ⟨?_, ?_⟩
  · rw [DFTA.allReachable_iff]
    intro q
    fin_cases q
    · rw [DFTA.reachable_iff]
      exact ⟨Term.constTree ⟨0, by decide⟩ rfl, Fin.ext (by decide)⟩
    · rw [DFTA.reachable_iff]
      exact ⟨Term.constTree ⟨1, by decide⟩ rfl, Fin.ext (by decide)⟩
  · rw [DFTA.distinguishable_iff]
    intro q₁ q₂ hse
    have h0 := (DFTA.stateEquiv_iff _ _ _).1 hse .hole
    rw [DFTA.evalContext_hole, DFTA.evalContext_hole] at h0
    change boolEvalDFTA.accept[q₁.val] = true ↔ boolEvalDFTA.accept[q₂.val] = true at h0
    fin_cases q₁ <;> fin_cases q₂ <;> simp [boolEvalDFTA] at h0 ⊢

/-- Encode a literal `(v, b)` as an `EncTerm` over `boolEvalDFTA`. -/
@[expose] def litToBoolTerm (lit : Literal ℕ) : EncTerm :=
  if lit.2 then .var lit.1 else .app 2 [.var lit.1]

/-- Encode a clause as an `or`-fold `EncTerm` over `boolEvalDFTA`. -/
@[expose] def clauseToBoolTerm (c : Clause ℕ) : EncTerm :=
  c.foldl (fun acc lit ↦ .app 4 [acc, litToBoolTerm lit]) (.app 0 [])

/-- Encode a CNF formula as an `and`-fold `EncTerm` over `boolEvalDFTA`. -/
@[expose] def cnfToBoolTerm (φ : CNF ℕ) : EncTerm :=
  φ.foldl (fun acc c ↦ .app 3 [acc, clauseToBoolTerm c]) (.app 1 [])

/-- Polynomial-time many-one reduction from `UNSAT` to `SingleGroundConsistencyProblem`:
maps `φ` to `(boolEvalDFTA, cnfToBoolTerm φ → ff)`. -/
@[expose] def unsatToConsistencyRule (φ : CNF ℕ) : EncDFTA × EncRule :=
  (boolEvalDFTA, ⟨cnfToBoolTerm φ, .app 0 []⟩)

private theorem litToBoolTerm_wellFormed (lit : Literal ℕ) :
    (litToBoolTerm lit).WellFormed boolEvalDFTA := by
  unfold litToBoolTerm
  split_ifs
  · exact wellFormed_var boolEvalDFTA lit.1
  · rw [EncTerm.wellFormed_app_iff]
    refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
    simp only [List.mem_singleton] at ha; subst ha
    exact wellFormed_var boolEvalDFTA lit.1

private theorem clauseToBoolTerm_wellFormed (c : Clause ℕ) :
    (clauseToBoolTerm c).WellFormed boolEvalDFTA := by
  unfold clauseToBoolTerm
  have hgen : ∀ (acc : EncTerm), acc.WellFormed boolEvalDFTA →
      (c.foldl (fun acc lit ↦ .app 4 [acc, litToBoolTerm lit]) acc).WellFormed boolEvalDFTA := by
    induction c with
    | nil => intro acc h; exact h
    | cons lit c ih =>
      intro acc hacc
      apply ih
      rw [EncTerm.wellFormed_app_iff]
      refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hacc
      · exact litToBoolTerm_wellFormed lit
  exact hgen (.app 0 []) ((EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩)

private theorem cnfToBoolTerm_wellFormed (φ : CNF ℕ) :
    (cnfToBoolTerm φ).WellFormed boolEvalDFTA := by
  unfold cnfToBoolTerm
  have hgen : ∀ (acc : EncTerm), acc.WellFormed boolEvalDFTA →
      (φ.foldl (fun acc c ↦ .app 3 [acc, clauseToBoolTerm c]) acc).WellFormed boolEvalDFTA := by
    induction φ with
    | nil => intro acc h; exact h
    | cons c φ ih =>
      intro acc hacc
      apply ih
      rw [EncTerm.wellFormed_app_iff]
      refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hacc
      · exact clauseToBoolTerm_wellFormed c
  exact hgen (.app 1 []) ((EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩)

private theorem eval_litToBoolTerm (lit : Literal ℕ) (ρ : ℕ → Fin boolEvalDFTA.accept.length) :
    ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
      ((litToBoolTerm lit).toTerm boolEvalDFTA (litToBoolTerm_wellFormed lit)) ρ).val = 1 ↔
      lit.eval (fun v ↦ decide ((ρ v).val = 1)) = true := by
  rcases lit with ⟨v, b⟩
  cases b
  · simp only [litToBoolTerm, Bool.false_eq_true, ↓reduceIte, EncTerm.toTerm_app,
      DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val boolEvalDFTA_wellFormed,
      Literal.eval_eq_true_iff]
    have hlist : (List.ofFn fun i : Fin (boolEvalDFTA.toSignature.arity ⟨2, by decide⟩) ↦
        ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
          (([EncTerm.var v])[i.val]'(by simpa [boolEvalDFTA] using i.isLt)
            |>.toTerm boolEvalDFTA (by
              have hi : i.val < 1 := i.isLt
              have h0 : i.val = 0 := by omega
              simp [h0, wellFormed_var])) ρ).val) = [(ρ v).val] := by
      apply List.ext_getElem
      · rfl
      · intro i hi₁ hi₂
        have hi0 : i = 0 := by simp at hi₂; omega
        subst hi0
        simp [EncTerm.toTerm_var, DFTA.evalTerm_var]
    rw [hlist]
    have hv : (ρ v).val < 2 := (ρ v).isLt
    interval_cases h : (ρ v).val <;> decide
  · simp only [litToBoolTerm, ↓reduceIte, EncTerm.toTerm_var, DFTA.evalTerm_var,
      Literal.eval_eq_true_iff, decide_eq_true_eq]

private theorem eval_clauseToBoolTerm (c : Clause ℕ) (ρ : ℕ → Fin boolEvalDFTA.accept.length) :
    ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
      ((clauseToBoolTerm c).toTerm boolEvalDFTA (clauseToBoolTerm_wellFormed c)) ρ).val = 1 ↔
      c.eval (fun v ↦ decide ((ρ v).val = 1)) = true := by
  have hgen : ∀ (acc : EncTerm) (hacc : acc.WellFormed boolEvalDFTA) (b : Bool),
      (((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        (acc.toTerm boolEvalDFTA hacc) ρ).val = 1 ↔ b = true) →
      ∀ (hfold : (c.foldl (fun a lit ↦ .app 4 [a, litToBoolTerm lit]) acc).WellFormed boolEvalDFTA),
      (((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        ((c.foldl (fun a lit ↦ .app 4 [a, litToBoolTerm lit]) acc).toTerm boolEvalDFTA hfold)
        ρ).val = 1 ↔ (b || c.eval (fun v ↦ decide ((ρ v).val = 1))) = true) := by
    induction c with
    | nil =>
      intro acc hacc b hb hfold
      simpa [Clause.eval] using hb
    | cons lit c ih =>
      intro acc hacc b hb hfold
      have hstep_wf : (EncTerm.app 4 [acc, litToBoolTerm lit]).WellFormed boolEvalDFTA := by
        rw [EncTerm.wellFormed_app_iff]
        refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hacc
        · exact litToBoolTerm_wellFormed lit
      have hstep_eval :
          (((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
            ((EncTerm.app 4 [acc, litToBoolTerm lit]).toTerm boolEvalDFTA hstep_wf) ρ).val = 1 ↔
            (b || lit.eval (fun v ↦ decide ((ρ v).val = 1))) = true) := by
        rw [EncTerm.toTerm_app, DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val boolEvalDFTA_wellFormed]
        let q₁ := (boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
          (acc.toTerm boolEvalDFTA hacc) ρ
        let q₂ := (boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
          ((litToBoolTerm lit).toTerm boolEvalDFTA (litToBoolTerm_wellFormed lit)) ρ
        have hlist : (List.ofFn fun i : Fin (boolEvalDFTA.toSignature.arity ⟨4, by decide⟩) ↦
            ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
              (([acc, litToBoolTerm lit])[i.val]'(by simpa [boolEvalDFTA] using i.isLt)
                |>.toTerm boolEvalDFTA
                  (((EncTerm.wellFormed_app_iff _ _ _).1 hstep_wf).2.2 _ (List.getElem_mem _)))
              ρ).val) = [q₁.val, q₂.val] := by
          apply List.ext_getElem
          · rfl
          · intro i hi₁ hi₂
            have hi : i < 2 := by simpa using hi₂
            interval_cases i <;> simp [List.getElem_ofFn, q₁, q₂]
        rw [hlist]
        dsimp only
        have h2 := eval_litToBoolTerm lit ρ
        have hq1 : q₁.val < 2 := q₁.isLt
        have hq2 : q₂.val < 2 := q₂.isLt
        rw [Bool.or_eq_true, ← hb, ← h2]
        interval_cases h1v : q₁.val <;> interval_cases h2v : q₂.val <;> decide
      have hrec := ih (.app 4 [acc, litToBoolTerm lit]) hstep_wf
        (b || lit.eval (fun v ↦ decide ((ρ v).val = 1))) hstep_eval hfold
      simpa [Clause.eval, Bool.or_assoc] using hrec
  have hbase_wf : (EncTerm.app 0 []).WellFormed boolEvalDFTA :=
    (EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩
  have hbase : (((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
      ((EncTerm.app 0 []).toTerm boolEvalDFTA hbase_wf) ρ).val = 1 ↔ false = true) := by
    rw [EncTerm.toTerm_app, DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val boolEvalDFTA_wellFormed]
    have hnil : (List.ofFn fun i : Fin (boolEvalDFTA.toSignature.arity ⟨0, by decide⟩) ↦
        ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
          (([] : List EncTerm)[i.val]'(by have := i.isLt; simp [boolEvalDFTA] at this)
            |>.toTerm boolEvalDFTA
              (((EncTerm.wellFormed_app_iff _ _ _).1 hbase_wf).2.2 _ (List.getElem_mem _)))
          ρ).val) = [] := rfl
    rw [hnil]; dsimp only; decide
  simpa [clauseToBoolTerm] using
    hgen (.app 0 []) hbase_wf false hbase (clauseToBoolTerm_wellFormed c)

private theorem eval_cnfToBoolTerm (φ : CNF ℕ) (ρ : ℕ → Fin boolEvalDFTA.accept.length) :
    ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
      ((cnfToBoolTerm φ).toTerm boolEvalDFTA (cnfToBoolTerm_wellFormed φ)) ρ).val = 1 ↔
      φ.eval (fun v ↦ decide ((ρ v).val = 1)) = true := by
  have hgen : ∀ (acc : EncTerm) (hacc : acc.WellFormed boolEvalDFTA) (b : Bool),
      (((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        (acc.toTerm boolEvalDFTA hacc) ρ).val = 1 ↔ b = true) →
      ∀ (hfold : (φ.foldl (fun a c ↦ .app 3 [a, clauseToBoolTerm c]) acc).WellFormed boolEvalDFTA),
      (((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        ((φ.foldl (fun a c ↦ .app 3 [a, clauseToBoolTerm c]) acc).toTerm boolEvalDFTA hfold)
        ρ).val = 1 ↔ (b && φ.eval (fun v ↦ decide ((ρ v).val = 1))) = true) := by
    induction φ with
    | nil =>
      intro acc hacc b hb hfold
      simpa [CNF.eval] using hb
    | cons c φ ih =>
      intro acc hacc b hb hfold
      have hstep_wf : (EncTerm.app 3 [acc, clauseToBoolTerm c]).WellFormed boolEvalDFTA := by
        rw [EncTerm.wellFormed_app_iff]
        refine ⟨by decide, by rfl, fun a ha ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hacc
        · exact clauseToBoolTerm_wellFormed c
      have hstep_eval :
          (((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
            ((EncTerm.app 3 [acc, clauseToBoolTerm c]).toTerm boolEvalDFTA hstep_wf) ρ).val = 1 ↔
            (b && c.eval (fun v ↦ decide ((ρ v).val = 1))) = true) := by
        rw [EncTerm.toTerm_app, DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val boolEvalDFTA_wellFormed]
        let q₁ := (boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
          (acc.toTerm boolEvalDFTA hacc) ρ
        let q₂ := (boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
          ((clauseToBoolTerm c).toTerm boolEvalDFTA (clauseToBoolTerm_wellFormed c)) ρ
        have hlist : (List.ofFn fun i : Fin (boolEvalDFTA.toSignature.arity ⟨3, by decide⟩) ↦
            ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
              (([acc, clauseToBoolTerm c])[i.val]'(by simpa [boolEvalDFTA] using i.isLt)
                |>.toTerm boolEvalDFTA
                  (((EncTerm.wellFormed_app_iff _ _ _).1 hstep_wf).2.2 _ (List.getElem_mem _)))
              ρ).val) = [q₁.val, q₂.val] := by
          apply List.ext_getElem
          · rfl
          · intro i hi₁ hi₂
            have hi : i < 2 := by simpa using hi₂
            interval_cases i <;> simp [List.getElem_ofFn, q₁, q₂]
        rw [hlist]
        dsimp only
        have h2 := eval_clauseToBoolTerm c ρ
        have hq1 : q₁.val < 2 := q₁.isLt
        have hq2 : q₂.val < 2 := q₂.isLt
        rw [Bool.and_eq_true, ← hb, ← h2]
        interval_cases h1v : q₁.val <;> interval_cases h2v : q₂.val <;> decide
      have hrec := ih (.app 3 [acc, clauseToBoolTerm c]) hstep_wf
        (b && c.eval (fun v ↦ decide ((ρ v).val = 1))) hstep_eval hfold
      simpa [CNF.eval, Bool.and_assoc] using hrec
  have hbase_wf : (EncTerm.app 1 []).WellFormed boolEvalDFTA :=
    (EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩
  have hbase : (((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
      ((EncTerm.app 1 []).toTerm boolEvalDFTA hbase_wf) ρ).val = 1 ↔ true = true) := by
    rw [EncTerm.toTerm_app, DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val boolEvalDFTA_wellFormed]
    have hnil : (List.ofFn fun i : Fin (boolEvalDFTA.toSignature.arity ⟨1, by decide⟩) ↦
        ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
          (([] : List EncTerm)[i.val]'(by have := i.isLt; simp [boolEvalDFTA] at this)
            |>.toTerm boolEvalDFTA
              (((EncTerm.wellFormed_app_iff _ _ _).1 hbase_wf).2.2 _ (List.getElem_mem _)))
          ρ).val) = [] := rfl
    rw [hnil]; dsimp only; decide
  simpa [cnfToBoolTerm] using hgen (.app 1 []) hbase_wf true hbase (cnfToBoolTerm_wellFormed φ)

private theorem clauseToBoolTerm_toTokens (c : Clause ℕ) :
    (clauseToBoolTerm c).toTokens =
      (true, 0, 0) :: c.flatMap fun lit ↦
        (if lit.2 then [(false, lit.1, 0)] else [(false, lit.1, 0), (true, 2, 1)]) ++
          [(true, 4, 2)] := by
  have hgen : ∀ (acc : EncTerm),
      (c.foldl (fun a lit ↦ .app 4 [a, litToBoolTerm lit]) acc).toTokens =
        acc.toTokens ++ c.flatMap fun lit ↦
          (if lit.2 then [(false, lit.1, 0)] else [(false, lit.1, 0), (true, 2, 1)]) ++
            [(true, 4, 2)] := by
    induction c with
    | nil => intro acc; simp
    | cons lit c ih =>
      intro acc
      rw [List.foldl_cons, ih, EncTerm.toTokens_app]
      have hlit : (litToBoolTerm lit).toTokens =
          if lit.2 then [(false, lit.1, 0)] else [(false, lit.1, 0), (true, 2, 1)] := by
        unfold litToBoolTerm
        split_ifs
        · exact EncTerm.toTokens_var _
        · rw [EncTerm.toTokens_app]; simp [EncTerm.toTokens_var]
      simp [hlit, List.append_assoc]
  have h0 : (EncTerm.app 0 []).toTokens = [(true, 0, 0)] := by
    rw [EncTerm.toTokens_app]; rfl
  simpa [clauseToBoolTerm, h0] using hgen (.app 0 [])

private theorem cnfToBoolTerm_toTokens (φ : CNF ℕ) :
    (cnfToBoolTerm φ).toTokens =
      (true, 1, 0) :: φ.flatMap fun c ↦ (clauseToBoolTerm c).toTokens ++ [(true, 3, 2)] := by
  have hgen : ∀ (acc : EncTerm),
      (φ.foldl (fun a c ↦ .app 3 [a, clauseToBoolTerm c]) acc).toTokens =
        acc.toTokens ++ φ.flatMap fun c ↦ (clauseToBoolTerm c).toTokens ++ [(true, 3, 2)] := by
    induction φ with
    | nil => intro acc; simp
    | cons c φ ih =>
      intro acc
      rw [List.foldl_cons, ih, EncTerm.toTokens_app]
      simp [List.append_assoc]
  have h1 : (EncTerm.app 1 []).toTokens = [(true, 1, 0)] := by
    rw [EncTerm.toTokens_app]; rfl
  simpa [cnfToBoolTerm, h1] using hgen (.app 1 [])

private theorem computableInPolyTime_unsatToConsistencyRule :
    ComputableInPolyTime unsatToConsistencyRule encCNF (encPair encEncDFTA encEncRule) := by
  have htoks : ComputableInPolyTime (fun φ : CNF ℕ ↦ (cnfToBoolTerm φ).toTokens)
      encCNF (encList encToken) := by
    let encCl := encList (encPair encNat encBool)
    have hclause : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ ↦ (clauseToBoolTerm p.2).toTokens ++ [(true, 3, 2)])
        (encPair encCNF encCl) (encList encToken) := by
      let encC := encPair encCNF encCl
      have hflat : ComputableInPolyTime
          (fun p : CNF ℕ × Clause ℕ ↦ p.2.flatMap fun lit ↦
            (if lit.2 then [(false, lit.1, 0)] else [(false, lit.1, 0), (true, 2, 1)]) ++
              [(true, 4, 2)]) encC (encList encToken) := by
        refine ComputableInPolyTime.flatMapWithInput (snd encCNF encCl) ?_
        let encL := encPair encC (encPair encNat encBool)
        have hv : ComputableInPolyTime (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ ↦ q.2.1)
            encL encNat := (fst encNat encBool).comp (snd encC (encPair encNat encBool))
        have hb : ComputableInPolyTime (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ ↦ q.2.2)
            encL encBool := (snd encNat encBool).comp (snd encC (encPair encNat encBool))
        have htokVar : ComputableInPolyTime
            (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ ↦ (false, q.2.1, 0)) encL encToken :=
          (ComputableInPolyTime.const false).prod (hv.prod (ComputableInPolyTime.const 0))
        have ht1 := ComputableInPolyTime.cons' htokVar (ComputableInPolyTime.const [])
        have ht2 := ComputableInPolyTime.cons' htokVar
          (ComputableInPolyTime.const [(true, 2, 1)])
        exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.ite' hb ht1 ht2)
          (ComputableInPolyTime.const [(true, 4, 2)])
      have hct := ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.cons' (ComputableInPolyTime.const (true, 0, 0)) hflat)
        (ComputableInPolyTime.const [(true, 3, 2)])
      have heq : (fun p : CNF ℕ × Clause ℕ ↦
            ((true, 0, 0) :: p.2.flatMap fun lit ↦
              (if lit.2 then [(false, lit.1, 0)] else [(false, lit.1, 0), (true, 2, 1)]) ++
                [(true, 4, 2)]) ++ [(true, 3, 2)]) =
          fun p ↦ (clauseToBoolTerm p.2).toTokens ++ [(true, 3, 2)] := by
        funext p; rw [clauseToBoolTerm_toTokens]
      rwa [heq] at hct
    have hphi := ComputableInPolyTime.cons' (ComputableInPolyTime.const (true, 1, 0))
      (ComputableInPolyTime.flatMapWithInput
        (f := fun _ c ↦ (clauseToBoolTerm c).toTokens ++ [(true, 3, 2)])
        computableInPolyTime_id_encCNF hclause)
    have heq : (fun φ : CNF ℕ ↦
          (true, 1, 0) :: φ.flatMap fun c ↦ (clauseToBoolTerm c).toTokens ++ [(true, 3, 2)]) =
        fun φ ↦ (cnfToBoolTerm φ).toTokens := by
      funext φ; rw [cnfToBoolTerm_toTokens]
    rwa [heq] at hphi
  have hterm : ComputableInPolyTime cnfToBoolTerm encCNF EncTerm.enc := htoks
  have hrule : ComputableInPolyTime (fun φ : CNF ℕ ↦ EncRule.mk (cnfToBoolTerm φ) (.app 0 []))
      encCNF encEncRule := by
    have h := encEncRule_mk_deg.computableInPolyTime.comp
      (hterm.prod (ComputableInPolyTime.const (.app 0 [])))
    have heq : ((fun p : EncTerm × EncTerm ↦ EncRule.mk p.1 p.2) ∘
        fun φ : CNF ℕ ↦ (cnfToBoolTerm φ, EncTerm.app 0 [])) =
        fun φ ↦ EncRule.mk (cnfToBoolTerm φ) (.app 0 []) := rfl
    rwa [heq] at h
  exact (ComputableInPolyTime.const boolEvalDFTA).prod hrule

theorem unsatToConsistencyRule_iff (φ : CNF ℕ) :
    φ ∈ UNSAT ↔ unsatToConsistencyRule φ ∈ SingleGroundConsistencyProblem := by
  have hff_wf : (EncTerm.app 0 []).WellFormed boolEvalDFTA :=
    (EncTerm.wellFormed_app_iff _ _ _).2 ⟨by decide, by rfl, by simp⟩
  have hR : EncTRS.WellFormed boolEvalDFTA [⟨cnfToBoolTerm φ, .app 0 []⟩] :=
    wellFormed_singleton boolEvalDFTA (cnfToBoolTerm_wellFormed φ) hff_wf
  have hground : (EncTerm.app 0 []).IsGround := by
    rw [EncTerm.isGround_iff, EncTerm.varList_app]; rfl
  have hff_eval : ∀ ρ : ℕ → Fin boolEvalDFTA.accept.length,
      ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        ((EncTerm.app 0 []).toTerm boolEvalDFTA hff_wf) ρ).val = 0 := by
    intro ρ
    rw [EncTerm.toTerm_app, DFTA.evalTerm_app, EncDFTA.toDFTA_delta_val boolEvalDFTA_wellFormed]
    have hnil : (List.ofFn fun i : Fin (boolEvalDFTA.toSignature.arity ⟨0, by decide⟩) ↦
        ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
          (([] : List EncTerm)[i.val]'(by have := i.isLt; simp [boolEvalDFTA] at this)
            |>.toTerm boolEvalDFTA
              (((EncTerm.wellFormed_app_iff _ _ _).1 hff_wf).2.2 _ (List.getElem_mem _)))
          ρ).val) = [] := rfl
    rw [hnil]; dsimp only; decide
  rw [mem_UNSAT, mem_singleGroundConsistencyProblem_iff]
  dsimp only [unsatToConsistencyRule]
  constructor
  · intro hunsat
    refine ⟨boolEvalDFTA_wellFormed, hR, boolEvalDFTA_isMinimal, hground, ?_⟩
    rw [consistent_iff_evalTerm_eq boolEvalDFTA_isMinimal]
    intro rwRule hmemR
    rcases (EncTRS.mem_toTRS_iff _ _ hR rwRule).1 hmemR with ⟨r, hr, rfl⟩
    simp only [List.mem_singleton] at hr; subst hr
    funext ρ
    apply Fin.ext
    rw [hff_eval ρ]
    have hne1 : ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        ((cnfToBoolTerm φ).toTerm boolEvalDFTA (cnfToBoolTerm_wellFormed φ)) ρ).val ≠ 1 := by
      intro h1
      exact hunsat ⟨fun v ↦ decide ((ρ v).val = 1), (eval_cnfToBoolTerm φ ρ).1 h1⟩
    have hlt : ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
      ((cnfToBoolTerm φ).toTerm boolEvalDFTA (cnfToBoolTerm_wellFormed φ)) ρ).val < 2 :=
      ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        ((cnfToBoolTerm φ).toTerm boolEvalDFTA (cnfToBoolTerm_wellFormed φ)) ρ).isLt
    dsimp only
    omega
  · rintro ⟨_, _, _, _, hcons⟩ ⟨τ, hτ⟩
    have hr0 : (⟨cnfToBoolTerm φ, .app 0 []⟩ : EncRule) ∈ [⟨cnfToBoolTerm φ, .app 0 []⟩] :=
      List.mem_singleton_self _
    have heq := (consistent_iff_evalTerm_eq boolEvalDFTA_isMinimal _).1 hcons
      ⟨(cnfToBoolTerm φ).toTerm boolEvalDFTA (hR.mem_lhs hr0),
       (EncTerm.app 0 []).toTerm boolEvalDFTA (hR.mem_rhs hr0)⟩
      ((EncTRS.mem_toTRS_iff _ _ hR _).2 ⟨⟨cnfToBoolTerm φ, .app 0 []⟩, hr0, rfl⟩)
    let ρ : ℕ → Fin boolEvalDFTA.accept.length :=
      fun v ↦ if τ v then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have hρ_eq : (fun v ↦ decide ((ρ v).val = 1)) = τ := by
      funext v; cases h : τ v <;> simp [ρ, h]
    have h1 : ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        ((cnfToBoolTerm φ).toTerm boolEvalDFTA (cnfToBoolTerm_wellFormed φ)) ρ).val = 1 := by
      rw [eval_cnfToBoolTerm φ ρ, hρ_eq]
      exact hτ
    have h0 : ((boolEvalDFTA.toDFTA boolEvalDFTA_wellFormed.accept_pos).evalTerm
        ((cnfToBoolTerm φ).toTerm boolEvalDFTA (hR.mem_lhs hr0)) ρ).val = 0 := by
      rw [congrFun heq ρ]
      exact hff_eval ρ
    omega

/-- **Lemma `l:consistency-np-hard`** (`main.tex:528-532`): checking consistency of a single
rewrite rule with a ground right-hand side against a minimal DFTA is `coNP`-hard. -/
theorem singleGroundConsistencyProblem_coNPHard :
    Cslib.Complexity.coNPHard (encPair encEncDFTA encEncRule) SingleGroundConsistencyProblem :=
  CookLevin.UNSAT_coNPComplete.2.trans
    ⟨unsatToConsistencyRule, computableInPolyTime_unsatToConsistencyRule,
      unsatToConsistencyRule_iff⟩

/-- **Corollary**: `ConsistencyProblem` is `coNP`-complete. -/
theorem consistencyProblem_coNPComplete :
    Cslib.Complexity.coNPComplete (encPair encEncDFTA encEncTRS) ConsistencyProblem := by
  refine ⟨consistencyProblem_mem_coNP, CookLevin.UNSAT_coNPComplete.2.trans
    ⟨fun φ ↦ ((unsatToConsistencyRule φ).1, [(unsatToConsistencyRule φ).2]), ?_, fun φ ↦ ?_⟩⟩
  · have h1 := (fst encEncDFTA encEncRule).comp computableInPolyTime_unsatToConsistencyRule
    have h2 := (snd encEncDFTA encEncRule).comp computableInPolyTime_unsatToConsistencyRule
    exact h1.prod (ComputableInPolyTime.cons' h2 (ComputableInPolyTime.const []))
  · rw [unsatToConsistencyRule_iff φ, mem_singleGroundConsistencyProblem_iff,
      mem_consistencyProblem_iff]
    simp only [unsatToConsistencyRule]
    have hground : (EncTerm.app 0 []).IsGround := by
      rw [EncTerm.isGround_iff, EncTerm.varList_app]; rfl
    constructor
    · rintro ⟨hA, hR, _, _, hcons⟩; exact ⟨hA, hR, hcons⟩
    · rintro ⟨hA, hR, hcons⟩
      exact ⟨hA, hR, boolEvalDFTA_isMinimal, hground, hcons⟩


end

end Papers.arxiv_2605_07710
