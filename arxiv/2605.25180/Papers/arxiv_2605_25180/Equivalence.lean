module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyi Cui, Shrey Tiwari, Rohan Padhye,
   "DateSAT: A Framework for Solving Date and Period Constraints", arXiv:2605.25180v1,
   https://arxiv.org/abs/2605.25180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25180.Encodings
public import Papers.arxiv_2605_25180.Desugar
import Mathlib.Tactic.Linarith

/-!
# Encoding Equivalence, Equisatisfiability, Decidability, and Concrete Witnesses

This module proves the main soundness, equisatisfiability, and decidability theorems of
*DateSAT: A Framework for Solving Date and Period Constraints* (`arXiv:2605.25180v1`):

* **Theorem 3** (`eq_epoch`, `thm:eq-epoch`, `main.tex:670-673`): equivalence of the Epoch-based
  and Naive encodings on every well-formed closed `DateSAT#` constraint.
* **Theorem 4** (`eq_hybrid`, `eq_hybridInitEpoch`, `thm:eq-hybrid`, `main.tex:676-679`):
  equivalence of the Hybrid (`Hybrid_init_ymd` and `Hybrid_init_epoch`) and Naive encodings.
* **Theorem 5** (`eq_alphaBeta`, `thm:eq-ab`, `main.tex:682-685`): equivalence of the Alpha-Beta
  and Naive encodings.
* **Corollaries 1–3** (`equisat_epoch`, `equisat_hybrid`, `equisat_hybridInitEpoch`,
  `equisat_alphaBeta`, `main.tex:687-699`) and their `𝒯_LIA` formula-level companions
  (`lia_equisat_epoch`, `lia_equisat_hybrid`, `lia_equisat_hybridInitEpoch`,
  `lia_equisat_alphaBeta`).
* **Theorem 2 (Decidability)** (`decidableDateSAT`, `decideDateSAT_eq_true_iff`,
  `main.tex:544-546`): computable decidability of full `DateSAT` satisfiability via desugaring to
  `DateSAT#`, Epoch-based translation to `𝒯_LIA`, and `decidableLIASatisfiable`.
* Concrete non-vacuity witnesses for the paper's motivating examples (birthday puzzle, Python
  18-month refactoring bug, U.S. Code Title 26 §338(g) legal constraint, and running example) and
  compiling counterexamples for the prose formulas noted in `README.md` `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2605_25180

/-! ## Sorted Semantic Evaluation and `𝒯_LIA` Soundness of All Encodings -/

private def evalSharpDate3 {α : Type*} (dEnv : α → Date) : SharpDateExpr α → Date
  | .var z => dEnv z
  | .lit y m d => if h : ValidDate ⟨y, m, d⟩ then ⟨⟨y, m, d⟩, h⟩ else epochDate
  | .addPeriod d p => addPeriod (evalSharpDate3 dEnv d) (evalPeriodExpr p)
  | .subPeriod d p => addPeriod (evalSharpDate3 dEnv d) (-(evalPeriodExpr p))

private def evalSharpInt3 {α : Type*} (iEnv : α → ℤ) (dEnv : α → Date) : SharpIntExpr α → ℤ
  | .lit n => n
  | .var x => iEnv x
  | .add e₁ e₂ => evalSharpInt3 iEnv dEnv e₁ + evalSharpInt3 iEnv dEnv e₂
  | .sub e₁ e₂ => evalSharpInt3 iEnv dEnv e₁ - evalSharpInt3 iEnv dEnv e₂
  | .neg e => -evalSharpInt3 iEnv dEnv e
  | .mulLeft k e => k * evalSharpInt3 iEnv dEnv e
  | .mulRight e k => evalSharpInt3 iEnv dEnv e * k
  | .field d f => f.ofDate (evalSharpDate3 dEnv d)

private def evalSharpConstr3 {α : Type*} (iEnv : α → ℤ) (bEnv : α → Bool) (dEnv : α → Date) :
    SharpConstraint α → Bool
  | .tt => true
  | .ff => false
  | .var y => bEnv y
  | .not c => !(evalSharpConstr3 iEnv bEnv dEnv c)
  | .and c₁ c₂ => evalSharpConstr3 iEnv bEnv dEnv c₁ && evalSharpConstr3 iEnv bEnv dEnv c₂
  | .or c₁ c₂ => evalSharpConstr3 iEnv bEnv dEnv c₁ || evalSharpConstr3 iEnv bEnv dEnv c₂
  | .imp c₁ c₂ => !(evalSharpConstr3 iEnv bEnv dEnv c₁) || evalSharpConstr3 iEnv bEnv dEnv c₂
  | .beq c₁ c₂ => evalSharpConstr3 iEnv bEnv dEnv c₁ == evalSharpConstr3 iEnv bEnv dEnv c₂
  | .bne c₁ c₂ => evalSharpConstr3 iEnv bEnv dEnv c₁ != evalSharpConstr3 iEnv bEnv dEnv c₂
  | .cmpInt op e₁ e₂ => op.eval (evalSharpInt3 iEnv dEnv e₁) (evalSharpInt3 iEnv dEnv e₂)
  | .cmpDate op d₁ d₂ => op.eval (evalSharpDate3 dEnv d₁) (evalSharpDate3 dEnv d₂)

private lemma evalSharpDate_eq_3 {α : Type*} (E : Env α) (d : SharpDateExpr α) :
    evalSharpDate E d = evalSharpDate3 E.getDate d := by
  induction d with
  | var _ | lit _ _ _ => rfl
  | addPeriod _ _ ih => simp [evalSharpDate3, ih]
  | subPeriod _ _ ih => simp [evalSharpDate3, ih]

private lemma evalSharpInt_eq_3 {α : Type*} (E : Env α) (e : SharpIntExpr α) :
    evalSharpInt E e = evalSharpInt3 E.getInt E.getDate e := by
  induction e with
  | lit _ | var _ => rfl
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ => simp [evalSharpInt3, ih₁, ih₂]
  | neg _ ih | mulLeft _ _ ih | mulRight _ _ ih => simp [evalSharpInt3, ih]
  | field d f => simp [evalSharpInt3, evalSharpDate_eq_3]

private lemma evalSharpConstraint_eq_3 {α : Type*} (E : Env α) (C : SharpConstraint α) :
    evalSharpConstraint E C = evalSharpConstr3 E.getInt E.getBool E.getDate C := by
  induction C with
  | tt | ff | var _ => rfl
  | not _ ih => simp [evalSharpConstr3, ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | beq _ _ ih₁ ih₂ | bne _ _ ih₁ ih₂ => simp [evalSharpConstr3, ih₁, ih₂]
  | cmpInt _ _ _ => simp [evalSharpConstr3, evalSharpInt_eq_3]
  | cmpDate _ _ _ => simp [evalSharpConstr3, evalSharpDate_eq_3]

/-! ### Naive Soundness -/

private def naiveDateEnv {α : Type*} (σ : LIAEnv (EncVar α) α) (z : α) : Date :=
  let r : RawDate := ⟨σ.intVal (.dateY z), σ.intVal (.dateM z), σ.intVal (.dateD z)⟩
  if h : ValidDate r then ⟨r, h⟩ else epochDate

private lemma eval_naiveDateVarConstraints_iff {α : Type*} (σ : LIAEnv (EncVar α) α) (zs : List α) :
    evalFormula σ (naiveDateVarConstraints zs) = true ↔
      ∀ z ∈ zs, ValidDate ⟨σ.intVal (.dateY z), σ.intVal (.dateM z), σ.intVal (.dateD z)⟩ := by
  induction zs with
  | nil => simp
  | cons z t ih =>
    simp only [naiveDateVarConstraints_cons, evalFormula_and, Bool.and_eq_true,
      evalFormula_validYMDFormula, decide_eq_true_eq, List.mem_cons]
    simp only [evalTerm_var]
    rw [ih]
    constructor
    · rintro ⟨hz, ht⟩ w hw
      rcases hw with rfl | hw
      · exact hz
      · exact ht w hw
    · intro h
      exact ⟨h z (Or.inl rfl), fun w hw ↦ h w (Or.inr hw)⟩

private lemma eval_encodeDateNaive {α : Type*} (σ : LIAEnv (EncVar α) α) (d : SharpDateExpr α)
    (hwf : d.WellFormed)
    (hvalid : ∀ z ∈ d.dateVars,
      ValidDate ⟨σ.intVal (.dateY z), σ.intVal (.dateM z), σ.intVal (.dateD z)⟩) :
    evalRawDateTerm σ (encodeDateNaive d) = (evalSharpDate3 (naiveDateEnv σ) d).toRaw := by
  induction d with
  | var z =>
    have hz := hvalid z (List.mem_singleton_self z)
    simp only [encodeDateNaive_var, evalRawDateTerm_mk, evalTerm_var, evalSharpDate3,
      naiveDateEnv, dite_eq_left hz]
  | lit y m d =>
    rw [SharpDateExpr.wellFormed_lit_iff] at hwf
    simp only [encodeDateNaive_lit, evalRawDateTerm_mk, evalTerm_const, evalSharpDate3,
      dite_eq_left hwf]
  | addPeriod d p ih =>
    have hd := ih hwf hvalid
    simp only [encodeDateNaive_addPeriod, evalSharpDate3]
    rw [evalRawDateTerm_naiveAddDaysTerm, evalRawDateTerm_addMonthsTerm, hd,
      addPeriod_eq_addDaysDate]
    exact naiveAddDaysRaw_eq_addDaysDate
      (addMonthsDate (evalSharpDate3 (naiveDateEnv σ) d)
        (12 * (evalPeriodExpr p).years + (evalPeriodExpr p).months))
      (evalPeriodExpr p).days
  | subPeriod d p ih =>
    have hd := ih hwf hvalid
    simp only [encodeDateNaive_subPeriod, evalSharpDate3]
    rw [evalRawDateTerm_naiveAddDaysTerm, evalRawDateTerm_addMonthsTerm, hd,
      addPeriod_eq_addDaysDate]
    exact naiveAddDaysRaw_eq_addDaysDate
      (addMonthsDate (evalSharpDate3 (naiveDateEnv σ) d)
        (12 * (-(evalPeriodExpr p)).years + (-(evalPeriodExpr p)).months))
      (-(evalPeriodExpr p)).days

private lemma eval_encodeIntNaive {α : Type*} (σ : LIAEnv (EncVar α) α) (e : SharpIntExpr α)
    (hwf : e.WellFormed)
    (hvalid : ∀ z ∈ e.dateVars,
      ValidDate ⟨σ.intVal (.dateY z), σ.intVal (.dateM z), σ.intVal (.dateD z)⟩) :
    evalTerm σ (encodeIntNaive e) =
      evalSharpInt3 (fun x ↦ σ.intVal (.intVar x)) (naiveDateEnv σ) e := by
  induction e with
  | lit _ | var _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [SharpIntExpr.dateVars_add, List.mem_append] at hvalid
    simp only [encodeIntNaive_add, evalTerm_add, evalSharpInt3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [SharpIntExpr.dateVars_sub, List.mem_append] at hvalid
    simp only [encodeIntNaive_sub, evalTerm_sub, evalSharpInt3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | neg e ih => simp only [encodeIntNaive_neg, evalTerm_neg, evalSharpInt3, ih hwf hvalid]
  | mulLeft k e ih =>
    simp only [encodeIntNaive_mulLeft, evalTerm_smul, evalSharpInt3, ih hwf hvalid]
  | mulRight e k ih =>
    simp only [encodeIntNaive_mulRight, evalTerm_smul, evalSharpInt3, ih hwf hvalid]
    exact Int.mul_comm _ _
  | field d f =>
    have hd := eval_encodeDateNaive σ d hwf hvalid
    cases f
    · simp only [encodeIntNaive_field_year, evalSharpInt3, DateField.ofDate_year, Date.year_eq,
        ← evalRawDateTerm_year, hd]
    · simp only [encodeIntNaive_field_month, evalSharpInt3, DateField.ofDate_month, Date.month_eq,
        ← evalRawDateTerm_month, hd]
    · simp only [encodeIntNaive_field_day, evalSharpInt3, DateField.ofDate_day, Date.day_eq,
        ← evalRawDateTerm_day, hd]

private lemma eval_encodeBodyNaive {α : Type*} (σ : LIAEnv (EncVar α) α) (C : SharpConstraint α)
    (hwf : C.WellFormed)
    (hvalid : ∀ z ∈ C.dateVars,
      ValidDate ⟨σ.intVal (.dateY z), σ.intVal (.dateM z), σ.intVal (.dateD z)⟩) :
    evalFormula σ (encodeBodyNaive C) =
      evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (naiveDateEnv σ) C := by
  induction C with
  | tt | ff | var _ => rfl
  | not c ih => simp only [encodeBodyNaive_not, evalFormula_not, evalSharpConstr3, ih hwf hvalid]
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_and, List.mem_append] at hvalid
    simp only [encodeBodyNaive_and, evalFormula_and, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | or c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_or, List.mem_append] at hvalid
    simp only [encodeBodyNaive_or, evalFormula_or, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | imp c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_imp, List.mem_append] at hvalid
    simp only [encodeBodyNaive_imp, evalFormula_imp, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | beq c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_beq, List.mem_append] at hvalid
    simp only [encodeBodyNaive_beq, evalFormula_biff, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | bne c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_bne, List.mem_append] at hvalid
    simp only [encodeBodyNaive_bne, evalFormula_not, evalFormula_biff, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
    cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (naiveDateEnv σ) c₁ <;>
      cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (naiveDateEnv σ) c₂ <;> rfl
  | cmpInt op e₁ e₂ =>
    simp only [SharpConstraint.dateVars_cmpInt, List.mem_append] at hvalid
    have h1 := eval_encodeIntNaive σ e₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h))
    have h2 := eval_encodeIntNaive σ e₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))
    cases op
    · simp only [encodeBodyNaive_cmpInt_lt, evalFormula_lt, evalSharpConstr3, SharpCmpOp.eval_lt,
        h1, h2]
    · simp only [encodeBodyNaive_cmpInt_eq, evalFormula_eq, evalSharpConstr3, SharpCmpOp.eval_eq,
        h1, h2]
  | cmpDate op d₁ d₂ =>
    simp only [SharpConstraint.dateVars_cmpDate, List.mem_append] at hvalid
    have h1 := eval_encodeDateNaive σ d₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h))
    have h2 := eval_encodeDateNaive σ d₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))
    rw [encodeBodyNaive_cmpDate]
    exact evalFormula_cmpRawDateTerm σ op _ _ _ _ h1 h2

/-! ### Epoch-Based Soundness -/

private def epochDateEnv {α : Type*} (σ : LIAEnv (EncVar α) α) (z : α) : Date :=
  epochToDate (σ.intVal (.dateDelta z))

private lemma eval_encodeDateEpoch {α : Type*} (σ : LIAEnv (EncVar α) α) (d : SharpDateExpr α)
    (hwf : d.WellFormed) :
    evalTerm σ (encodeDateEpoch d) = dateToEpoch (evalSharpDate3 (epochDateEnv σ) d) := by
  induction d with
  | var z =>
    simp only [encodeDateEpoch_var, evalTerm_var, evalSharpDate3, epochDateEnv,
      dateToEpoch_epochToDate]
  | lit y m d =>
    rw [SharpDateExpr.wellFormed_lit_iff] at hwf
    simp only [encodeDateEpoch_lit, evalTerm_const, evalSharpDate3, dite_eq_left hwf,
      dateToEpoch_eq_rawDateToEpoch]
  | addPeriod d p ih =>
    have hd := ih hwf
    simp only [encodeDateEpoch_addPeriod, evalSharpDate3, dateToEpoch_addPeriod]
    set pv := evalPeriodExpr p
    split_ifs with h0
    · obtain ⟨hy0, hm0⟩ := h0
      simp only [evalTerm_add, evalTerm_const, hd, hy0, hm0, mul_zero, add_zero, addMonthsDate_zero]
    · simp only [evalTerm_add, evalTerm_const, evalTerm_dateToEpochTerm,
        evalRawDateTerm_addMonthsTerm, evalRawDateTerm_epochToDateTerm, hd]
      have hback : epochToRawDate (dateToEpoch (evalSharpDate3 (epochDateEnv σ) d)) =
          (evalSharpDate3 (epochDateEnv σ) d).toRaw := by
        rw [← epochToDate_toRaw, epochToDate_dateToEpoch]
      rw [hback, ← addMonthsDate_toRaw, ← dateToEpoch_eq_rawDateToEpoch]
  | subPeriod d p ih =>
    have hd := ih hwf
    simp only [encodeDateEpoch_subPeriod, evalSharpDate3, dateToEpoch_addPeriod]
    set pv := -(evalPeriodExpr p)
    split_ifs with h0
    · obtain ⟨hy0, hm0⟩ := h0
      simp only [evalTerm_add, evalTerm_const, hd, hy0, hm0, mul_zero, add_zero, addMonthsDate_zero]
    · simp only [evalTerm_add, evalTerm_const, evalTerm_dateToEpochTerm,
        evalRawDateTerm_addMonthsTerm, evalRawDateTerm_epochToDateTerm, hd]
      have hback : epochToRawDate (dateToEpoch (evalSharpDate3 (epochDateEnv σ) d)) =
          (evalSharpDate3 (epochDateEnv σ) d).toRaw := by
        rw [← epochToDate_toRaw, epochToDate_dateToEpoch]
      rw [hback, ← addMonthsDate_toRaw, ← dateToEpoch_eq_rawDateToEpoch]

private lemma eval_encodeIntEpoch {α : Type*} (σ : LIAEnv (EncVar α) α) (e : SharpIntExpr α)
    (hwf : e.WellFormed) :
    evalTerm σ (encodeIntEpoch e) =
      evalSharpInt3 (fun x ↦ σ.intVal (.intVar x)) (epochDateEnv σ) e := by
  induction e with
  | lit _ | var _ => rfl
  | add _ _ ih₁ ih₂ =>
    simp only [encodeIntEpoch_add, evalTerm_add, evalSharpInt3, ih₁ hwf.1, ih₂ hwf.2]
  | sub _ _ ih₁ ih₂ =>
    simp only [encodeIntEpoch_sub, evalTerm_sub, evalSharpInt3, ih₁ hwf.1, ih₂ hwf.2]
  | neg _ ih => simp only [encodeIntEpoch_neg, evalTerm_neg, evalSharpInt3, ih hwf]
  | mulLeft _ _ ih => simp only [encodeIntEpoch_mulLeft, evalTerm_smul, evalSharpInt3, ih hwf]
  | mulRight _ _ ih =>
    simp only [encodeIntEpoch_mulRight, evalTerm_smul, evalSharpInt3, ih hwf]
    exact Int.mul_comm _ _
  | field d f =>
    have hd := eval_encodeDateEpoch σ d hwf
    have hraw : evalRawDateTerm σ (epochToDateTerm (encodeDateEpoch d)) =
        (evalSharpDate3 (epochDateEnv σ) d).toRaw := by
      rw [evalRawDateTerm_epochToDateTerm, hd, ← epochToDate_toRaw, epochToDate_dateToEpoch]
    cases f
    · simp only [encodeIntEpoch_field_year, evalSharpInt3, DateField.ofDate_year, Date.year_eq,
        ← evalRawDateTerm_year, hraw]
    · simp only [encodeIntEpoch_field_month, evalSharpInt3, DateField.ofDate_month, Date.month_eq,
        ← evalRawDateTerm_month, hraw]
    · simp only [encodeIntEpoch_field_day, evalSharpInt3, DateField.ofDate_day, Date.day_eq,
        ← evalRawDateTerm_day, hraw]

private lemma eval_encodeEpoch {α : Type*} (σ : LIAEnv (EncVar α) α) (C : SharpConstraint α)
    (hwf : C.WellFormed) :
    evalFormula σ (encodeEpoch C) =
      evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (epochDateEnv σ) C := by
  induction C with
  | tt | ff | var _ => rfl
  | not _ ih => simp only [encodeEpoch_not, evalFormula_not, evalSharpConstr3, ih hwf]
  | and _ _ ih₁ ih₂ =>
    simp only [encodeEpoch_and, evalFormula_and, evalSharpConstr3, ih₁ hwf.1, ih₂ hwf.2]
  | or _ _ ih₁ ih₂ =>
    simp only [encodeEpoch_or, evalFormula_or, evalSharpConstr3, ih₁ hwf.1, ih₂ hwf.2]
  | imp _ _ ih₁ ih₂ =>
    simp only [encodeEpoch_imp, evalFormula_imp, evalSharpConstr3, ih₁ hwf.1, ih₂ hwf.2]
  | beq _ _ ih₁ ih₂ =>
    simp only [encodeEpoch_beq, evalFormula_biff, evalSharpConstr3, ih₁ hwf.1, ih₂ hwf.2]
  | bne c₁ c₂ ih₁ ih₂ =>
    simp only [encodeEpoch_bne, evalFormula_not, evalFormula_biff, evalSharpConstr3,
      ih₁ hwf.1, ih₂ hwf.2]
    cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (epochDateEnv σ) c₁ <;>
      cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (epochDateEnv σ) c₂ <;> rfl
  | cmpInt op e₁ e₂ =>
    have h1 := eval_encodeIntEpoch σ e₁ hwf.1
    have h2 := eval_encodeIntEpoch σ e₂ hwf.2
    cases op
    · simp only [encodeEpoch_cmpInt_lt, evalFormula_lt, evalSharpConstr3, SharpCmpOp.eval_lt,
        h1, h2]
    · simp only [encodeEpoch_cmpInt_eq, evalFormula_eq, evalSharpConstr3, SharpCmpOp.eval_eq,
        h1, h2]
  | cmpDate op d₁ d₂ =>
    have h1 := eval_encodeDateEpoch σ d₁ hwf.1
    have h2 := eval_encodeDateEpoch σ d₂ hwf.2
    cases op
    · simp only [encodeEpoch_cmpDate_lt, evalFormula_lt, evalSharpConstr3, SharpCmpOp.eval_lt,
        h1, h2]
      exact Bool.eq_iff_iff.mpr (by simp [dateToEpoch_lt_iff])
    · simp only [encodeEpoch_cmpDate_eq, evalFormula_eq, evalSharpConstr3, SharpCmpOp.eval_eq,
        h1, h2]
      exact Bool.eq_iff_iff.mpr (by simp [dateToEpoch_eq_iff])

/-! ### Hybrid Soundness -/

/-- The Hybrid representation invariant (`main.tex:613`): at least one flag is true, and each true
flag guarantees its corresponding component evaluates to `d`. -/
private def HybridConsistent {α : Type*} (σ : LIAEnv (EncVar α) α)
    (h : HybridDateTerm (EncVar α) α) (d : Date) : Prop :=
  (h.ymdValid = true ∨ h.deltaValid = true) ∧
  (h.ymdValid = true → evalRawDateTerm σ h.ymd = d.toRaw) ∧
  (h.deltaValid = true → evalTerm σ h.delta = dateToEpoch d)

private lemma HybridConsistent.fixYmd {α : Type*} {σ : LIAEnv (EncVar α) α}
    {h : HybridDateTerm (EncVar α) α} {d : Date} (hc : HybridConsistent σ h d) :
    h.fixYmd.ymdValid = true ∧ HybridConsistent σ h.fixYmd d := by
  rw [HybridDateTerm.fixYmd_eq]
  cases hy : h.ymdValid
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hd : h.deltaValid = true := by
      rcases hc.1 with h1 | h2
      · rw [hy] at h1; cases h1
      · exact h2
    refine ⟨trivial, Or.inl rfl, fun _ ↦ ?_, fun _ ↦ hc.2.2 hd⟩
    rw [evalRawDateTerm_epochToDateTerm, hc.2.2 hd, ← epochToDate_toRaw, epochToDate_dateToEpoch]
  · simp only [↓reduceIte]
    exact ⟨hy, hc⟩

private lemma HybridConsistent.fixDelta {α : Type*} {σ : LIAEnv (EncVar α) α}
    {h : HybridDateTerm (EncVar α) α} {d : Date} (hc : HybridConsistent σ h d) :
    h.fixDelta.deltaValid = true ∧ HybridConsistent σ h.fixDelta d := by
  rw [HybridDateTerm.fixDelta_eq]
  cases hd : h.deltaValid
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hy : h.ymdValid = true := by
      rcases hc.1 with h1 | h2
      · exact h1
      · rw [hd] at h2; cases h2
    refine ⟨trivial, Or.inr rfl, fun _ ↦ hc.2.1 hy, fun _ ↦ ?_⟩
    rw [evalTerm_dateToEpochTerm, hc.2.1 hy, ← dateToEpoch_eq_rawDateToEpoch]
  · simp only [↓reduceIte]
    exact ⟨hd, hc⟩

private lemma HybridConsistent.eval_addPeriod {α : Type*} {σ : LIAEnv (EncVar α) α}
    {h : HybridDateTerm (EncVar α) α} {d : Date} (hc : HybridConsistent σ h d) (pv : Period) :
    HybridConsistent σ (hybridAddPeriodTerm h pv) (addPeriod d pv) := by
  rw [hybridAddPeriodTerm_eq]
  split_ifs with h0 hd0
  · obtain ⟨hy0, hm0⟩ := h0
    obtain ⟨h1d, h1c⟩ := hc.fixDelta
    refine ⟨Or.inr rfl, (fun hf ↦ nomatch hf), fun _ ↦ ?_⟩
    simp only [evalTerm_add, evalTerm_const, h1c.2.2 h1d, dateToEpoch_addPeriod,
      hy0, hm0, mul_zero, add_zero, addMonthsDate_zero]
  · obtain ⟨h1y, h1c⟩ := hc.fixYmd
    refine ⟨Or.inl rfl, fun _ ↦ ?_, (fun hf ↦ nomatch hf)⟩
    rw [evalRawDateTerm_addMonthsTerm, h1c.2.1 h1y, addPeriod_days_zero _ hd0,
      addMonthsDate_toRaw]
  · obtain ⟨h1y, h1c⟩ := hc.fixYmd
    refine ⟨Or.inr rfl, (fun hf ↦ nomatch hf), fun _ ↦ ?_⟩
    simp only [evalTerm_add, evalTerm_const, evalTerm_dateToEpochTerm,
      evalRawDateTerm_addMonthsTerm, h1c.2.1 h1y, dateToEpoch_addPeriod,
      ← addMonthsDate_toRaw, ← dateToEpoch_eq_rawDateToEpoch]

private lemma HybridConsistent.cmp {α : Type*} {σ : LIAEnv (EncVar α) α}
    {ha hb : HybridDateTerm (EncVar α) α} {da db : Date}
    (hca : HybridConsistent σ ha da) (hcb : HybridConsistent σ hb db) (op : SharpCmpOp) :
    evalFormula σ (hybridCmpTerm op ha hb) = op.eval da db := by
  rw [hybridCmpTerm_eq]
  split_ifs with hd hy
  · simp only [Bool.and_eq_true] at hd
    cases op
    · simp only [evalFormula_lt, hca.2.2 hd.1, hcb.2.2 hd.2, SharpCmpOp.eval_lt]
      exact Bool.eq_iff_iff.mpr (by simp [dateToEpoch_lt_iff])
    · simp only [evalFormula_eq, hca.2.2 hd.1, hcb.2.2 hd.2, SharpCmpOp.eval_eq]
      exact Bool.eq_iff_iff.mpr (by simp [dateToEpoch_eq_iff])
  · simp only [Bool.and_eq_true] at hy
    exact evalFormula_cmpRawDateTerm σ op ha.ymd hb.ymd da db (hca.2.1 hy.1) (hcb.2.1 hy.2)
  · obtain ⟨ha_d, ha_c⟩ := hca.fixDelta
    obtain ⟨hb_d, hb_c⟩ := hcb.fixDelta
    cases op
    · simp only [evalFormula_lt, ha_c.2.2 ha_d, hb_c.2.2 hb_d, SharpCmpOp.eval_lt]
      exact Bool.eq_iff_iff.mpr (by simp [dateToEpoch_lt_iff])
    · simp only [evalFormula_eq, ha_c.2.2 ha_d, hb_c.2.2 hb_d, SharpCmpOp.eval_eq]
      exact Bool.eq_iff_iff.mpr (by simp [dateToEpoch_eq_iff])

private lemma eval_encodeDateHybrid {α : Type*} (σ : LIAEnv (EncVar α) α) (d : SharpDateExpr α)
    (hwf : d.WellFormed)
    (hvalid : ∀ z ∈ d.dateVars,
      ValidDate ⟨σ.intVal (.dateY z), σ.intVal (.dateM z), σ.intVal (.dateD z)⟩) :
    HybridConsistent σ (encodeDateHybrid d) (evalSharpDate3 (naiveDateEnv σ) d) := by
  induction d with
  | var z =>
    have hz := hvalid z (List.mem_singleton_self z)
    refine ⟨Or.inl rfl, fun _ ↦ ?_, fun hf ↦ by cases hf⟩
    simp only [encodeDateHybrid_var, evalRawDateTerm_mk, evalTerm_var, evalSharpDate3,
      naiveDateEnv, dite_eq_left hz]
  | lit y m d =>
    rw [SharpDateExpr.wellFormed_lit_iff] at hwf
    refine ⟨Or.inl rfl, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [encodeDateHybrid_lit, evalRawDateTerm_mk, evalTerm_const, evalSharpDate3,
        dite_eq_left hwf]
    · simp only [encodeDateHybrid_lit, evalTerm_const, evalSharpDate3, dite_eq_left hwf,
        dateToEpoch_eq_rawDateToEpoch]
  | addPeriod d p ih =>
    rw [encodeDateHybrid_addPeriod]
    exact (ih hwf hvalid).eval_addPeriod (evalPeriodExpr p)
  | subPeriod d p ih =>
    rw [encodeDateHybrid_subPeriod]
    exact (ih hwf hvalid).eval_addPeriod (-(evalPeriodExpr p))

private lemma eval_encodeIntHybrid {α : Type*} (σ : LIAEnv (EncVar α) α) (e : SharpIntExpr α)
    (hwf : e.WellFormed)
    (hvalid : ∀ z ∈ e.dateVars,
      ValidDate ⟨σ.intVal (.dateY z), σ.intVal (.dateM z), σ.intVal (.dateD z)⟩) :
    evalTerm σ (encodeIntHybrid e) =
      evalSharpInt3 (fun x ↦ σ.intVal (.intVar x)) (naiveDateEnv σ) e := by
  induction e with
  | lit _ | var _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [SharpIntExpr.dateVars_add, List.mem_append] at hvalid
    simp only [encodeIntHybrid_add, evalTerm_add, evalSharpInt3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [SharpIntExpr.dateVars_sub, List.mem_append] at hvalid
    simp only [encodeIntHybrid_sub, evalTerm_sub, evalSharpInt3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | neg e ih => simp only [encodeIntHybrid_neg, evalTerm_neg, evalSharpInt3, ih hwf hvalid]
  | mulLeft k e ih =>
    simp only [encodeIntHybrid_mulLeft, evalTerm_smul, evalSharpInt3, ih hwf hvalid]
  | mulRight e k ih =>
    simp only [encodeIntHybrid_mulRight, evalTerm_smul, evalSharpInt3, ih hwf hvalid]
    exact Int.mul_comm _ _
  | field d f =>
    obtain ⟨hy, hc⟩ := (eval_encodeDateHybrid σ d hwf hvalid).fixYmd
    have hraw := hc.2.1 hy
    cases f
    · simp only [encodeIntHybrid_field_year, evalSharpInt3, DateField.ofDate_year, Date.year_eq,
        ← evalRawDateTerm_year, hraw]
    · simp only [encodeIntHybrid_field_month, evalSharpInt3, DateField.ofDate_month, Date.month_eq,
        ← evalRawDateTerm_month, hraw]
    · simp only [encodeIntHybrid_field_day, evalSharpInt3, DateField.ofDate_day, Date.day_eq,
        ← evalRawDateTerm_day, hraw]

private lemma eval_encodeBodyHybrid {α : Type*} (σ : LIAEnv (EncVar α) α) (C : SharpConstraint α)
    (hwf : C.WellFormed)
    (hvalid : ∀ z ∈ C.dateVars,
      ValidDate ⟨σ.intVal (.dateY z), σ.intVal (.dateM z), σ.intVal (.dateD z)⟩) :
    evalFormula σ (encodeBodyHybrid C) =
      evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (naiveDateEnv σ) C := by
  induction C with
  | tt | ff | var _ => rfl
  | not c ih => simp only [encodeBodyHybrid_not, evalFormula_not, evalSharpConstr3, ih hwf hvalid]
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_and, List.mem_append] at hvalid
    simp only [encodeBodyHybrid_and, evalFormula_and, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | or c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_or, List.mem_append] at hvalid
    simp only [encodeBodyHybrid_or, evalFormula_or, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | imp c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_imp, List.mem_append] at hvalid
    simp only [encodeBodyHybrid_imp, evalFormula_imp, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | beq c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_beq, List.mem_append] at hvalid
    simp only [encodeBodyHybrid_beq, evalFormula_biff, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | bne c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_bne, List.mem_append] at hvalid
    simp only [encodeBodyHybrid_bne, evalFormula_not, evalFormula_biff, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
    cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (naiveDateEnv σ) c₁ <;>
      cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (naiveDateEnv σ) c₂ <;> rfl
  | cmpInt op e₁ e₂ =>
    simp only [SharpConstraint.dateVars_cmpInt, List.mem_append] at hvalid
    have h1 := eval_encodeIntHybrid σ e₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h))
    have h2 := eval_encodeIntHybrid σ e₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))
    cases op
    · simp only [encodeBodyHybrid_cmpInt_lt, evalFormula_lt, evalSharpConstr3, SharpCmpOp.eval_lt,
        h1, h2]
    · simp only [encodeBodyHybrid_cmpInt_eq, evalFormula_eq, evalSharpConstr3, SharpCmpOp.eval_eq,
        h1, h2]
  | cmpDate op d₁ d₂ =>
    simp only [SharpConstraint.dateVars_cmpDate, List.mem_append] at hvalid
    have h1 := eval_encodeDateHybrid σ d₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h))
    have h2 := eval_encodeDateHybrid σ d₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))
    rw [encodeBodyHybrid_cmpDate]
    exact h1.cmp h2 op

private lemma eval_encodeDateHybridInitEpoch {α : Type*} (σ : LIAEnv (EncVar α) α)
    (d : SharpDateExpr α) (hwf : d.WellFormed) :
    HybridConsistent σ (encodeDateHybridInitEpoch d) (evalSharpDate3 (epochDateEnv σ) d) := by
  induction d with
  | var z =>
    refine ⟨Or.inr rfl, (fun hf ↦ by cases hf), fun _ ↦ ?_⟩
    simp only [encodeDateHybridInitEpoch_var, evalTerm_var, evalSharpDate3, epochDateEnv,
      dateToEpoch_epochToDate]
  | lit y m d =>
    rw [SharpDateExpr.wellFormed_lit_iff] at hwf
    refine ⟨Or.inl rfl, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [encodeDateHybridInitEpoch_lit, evalRawDateTerm_mk, evalTerm_const,
        evalSharpDate3, dite_eq_left hwf]
    · simp only [encodeDateHybridInitEpoch_lit, evalTerm_const, evalSharpDate3,
        dite_eq_left hwf, dateToEpoch_eq_rawDateToEpoch]
  | addPeriod d p ih => exact (ih hwf).eval_addPeriod (evalPeriodExpr p)
  | subPeriod d p ih => exact (ih hwf).eval_addPeriod (-(evalPeriodExpr p))

private lemma eval_encodeIntHybridInitEpoch {α : Type*} (σ : LIAEnv (EncVar α) α)
    (e : SharpIntExpr α) (hwf : e.WellFormed) :
    evalTerm σ (encodeIntHybridInitEpoch e) =
      evalSharpInt3 (fun x ↦ σ.intVal (.intVar x)) (epochDateEnv σ) e := by
  induction e with
  | lit _ | var _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [encodeIntHybridInitEpoch_add, evalTerm_add, evalSharpInt3, ih₁ hwf.1, ih₂ hwf.2]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [encodeIntHybridInitEpoch_sub, evalTerm_sub, evalSharpInt3, ih₁ hwf.1, ih₂ hwf.2]
  | neg e ih => simp only [encodeIntHybridInitEpoch_neg, evalTerm_neg, evalSharpInt3, ih hwf]
  | mulLeft k e ih =>
    simp only [encodeIntHybridInitEpoch_mulLeft, evalTerm_smul, evalSharpInt3, ih hwf]
  | mulRight e k ih =>
    simp only [encodeIntHybridInitEpoch_mulRight, evalTerm_smul, evalSharpInt3, ih hwf]
    exact Int.mul_comm _ _
  | field d f =>
    obtain ⟨hy, hc⟩ := (eval_encodeDateHybridInitEpoch σ d hwf).fixYmd
    have hraw := hc.2.1 hy
    cases f
    · simp only [encodeIntHybridInitEpoch_field_year, evalSharpInt3, DateField.ofDate_year,
        Date.year_eq, ← evalRawDateTerm_year, hraw]
    · simp only [encodeIntHybridInitEpoch_field_month, evalSharpInt3, DateField.ofDate_month,
        Date.month_eq, ← evalRawDateTerm_month, hraw]
    · simp only [encodeIntHybridInitEpoch_field_day, evalSharpInt3, DateField.ofDate_day,
        Date.day_eq, ← evalRawDateTerm_day, hraw]

private lemma eval_encodeHybridInitEpoch {α : Type*} (σ : LIAEnv (EncVar α) α)
    (C : SharpConstraint α) (hwf : C.WellFormed) :
    evalFormula σ (encodeHybridInitEpoch C) =
      evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (epochDateEnv σ) C := by
  induction C with
  | tt | ff | var _ => rfl
  | not c ih =>
    simp only [encodeHybridInitEpoch_not, evalFormula_not, evalSharpConstr3, ih hwf]
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [encodeHybridInitEpoch_and, evalFormula_and, evalSharpConstr3, ih₁ hwf.1, ih₂ hwf.2]
  | or c₁ c₂ ih₁ ih₂ =>
    simp only [encodeHybridInitEpoch_or, evalFormula_or, evalSharpConstr3, ih₁ hwf.1, ih₂ hwf.2]
  | imp c₁ c₂ ih₁ ih₂ =>
    simp only [encodeHybridInitEpoch_imp, evalFormula_imp, evalSharpConstr3, ih₁ hwf.1, ih₂ hwf.2]
  | beq c₁ c₂ ih₁ ih₂ =>
    simp only [encodeHybridInitEpoch_beq, evalFormula_biff, evalSharpConstr3, ih₁ hwf.1, ih₂ hwf.2]
  | bne c₁ c₂ ih₁ ih₂ =>
    simp only [encodeHybridInitEpoch_bne, evalFormula_not, evalFormula_biff, evalSharpConstr3,
      ih₁ hwf.1, ih₂ hwf.2]
    cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (epochDateEnv σ) c₁ <;>
      cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (epochDateEnv σ) c₂ <;> rfl
  | cmpInt op e₁ e₂ =>
    have h1 := eval_encodeIntHybridInitEpoch σ e₁ hwf.1
    have h2 := eval_encodeIntHybridInitEpoch σ e₂ hwf.2
    cases op
    · simp only [encodeHybridInitEpoch_cmpInt_lt, evalFormula_lt, evalSharpConstr3,
        SharpCmpOp.eval_lt, h1, h2]
    · simp only [encodeHybridInitEpoch_cmpInt_eq, evalFormula_eq, evalSharpConstr3,
        SharpCmpOp.eval_eq, h1, h2]
  | cmpDate op d₁ d₂ =>
    have h1 := eval_encodeDateHybridInitEpoch σ d₁ hwf.1
    have h2 := eval_encodeDateHybridInitEpoch σ d₂ hwf.2
    rw [encodeHybridInitEpoch_cmpDate]
    exact h1.cmp h2 op

/-! ### Alpha-Beta Soundness -/

private def alphaBetaDateEnv {α : Type*} (σ : LIAEnv (EncVar α) α) (z : α) : Date :=
  let a := σ.intVal (.dateAlpha z)
  let b := σ.intVal (.dateBeta z)
  if h : ValidAlphaBeta a b then
    ⟨alphaBetaToRawDate a b, (validDate_alphaBetaToRawDate_iff a b).mpr h⟩
  else epochDate

private lemma eval_alphaBetaDateVarConstraints_iff {α : Type*} (σ : LIAEnv (EncVar α) α)
    (zs : List α) :
    evalFormula σ (alphaBetaDateVarConstraints zs) = true ↔
      ∀ z ∈ zs, ValidAlphaBeta (σ.intVal (.dateAlpha z)) (σ.intVal (.dateBeta z)) := by
  induction zs with
  | nil => simp
  | cons z t ih =>
    simp only [alphaBetaDateVarConstraints_cons, evalFormula_and, Bool.and_eq_true,
      evalFormula_validAlphaBetaFormula, decide_eq_true_eq, List.mem_cons]
    simp only [evalTerm_var]
    rw [ih]
    constructor
    · rintro ⟨hz, ht⟩ w hw
      rcases hw with rfl | hw
      · exact hz
      · exact ht w hw
    · intro h
      exact ⟨h z (Or.inl rfl), fun w hw ↦ h w (Or.inr hw)⟩

private lemma eval_encodeDateAlphaBeta {α : Type*} (σ : LIAEnv (EncVar α) α) (d : SharpDateExpr α)
    (hwf : d.WellFormed)
    (hvalid : ∀ z ∈ d.dateVars,
      ValidAlphaBeta (σ.intVal (.dateAlpha z)) (σ.intVal (.dateBeta z))) :
    (evalTerm σ (encodeDateAlphaBeta d).alpha, evalTerm σ (encodeDateAlphaBeta d).beta) =
      dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d) := by
  induction d with
  | var z =>
    have hz := hvalid z (List.mem_singleton_self z)
    simp only [encodeDateAlphaBeta_var, evalTerm_var, evalSharpDate3, alphaBetaDateEnv,
      dite_eq_left hz, dateToAlphaBeta_eq]
    exact (rawDateToAlphaBeta_alphaBetaToRawDate _ _).symm
  | lit y m d =>
    rw [SharpDateExpr.wellFormed_lit_iff] at hwf
    simp only [encodeDateAlphaBeta_lit, evalTerm_const, evalSharpDate3, dite_eq_left hwf,
      dateToAlphaBeta_eq]
  | addPeriod d p ih =>
    have hd := ih hwf hvalid
    have hα : evalTerm σ (encodeDateAlphaBeta d).alpha =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 := congrArg Prod.fst hd
    have hβ : evalTerm σ (encodeDateAlphaBeta d).beta =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2 := congrArg Prod.snd hd
    rw [encodeDateAlphaBeta_addPeriod, alphaBetaAddPeriodTerm_eq]
    simp only [evalSharpDate3, evalTerm_ite, evalFormula_validAlphaBetaFormula, evalTerm_add,
      evalTerm_const, evalTerm_minTerm, evalTerm_sub, evalTerm_dimAlphaTerm, hα, hβ]
    rw [← alphaBetaAddPeriod_eq_dateToAlphaBeta, alphaBetaAddPeriod_eq]
    dsimp only
    have hfb := evalTerm_epochToAlphaBetaTerm σ
      (alphaBetaToEpochTerm
        (.add (encodeDateAlphaBeta d).alpha
          (.const (12 * (evalPeriodExpr p).years + (evalPeriodExpr p).months)))
        (.add (minTerm (encodeDateAlphaBeta d).beta
            (.sub (dimAlphaTerm (.add (encodeDateAlphaBeta d).alpha
              (.const (12 * (evalPeriodExpr p).years + (evalPeriodExpr p).months)))) (.const 1)))
          (.const (evalPeriodExpr p).days)))
    simp only [evalTerm_alphaBetaToEpochTerm, evalTerm_add, evalTerm_const, evalTerm_minTerm,
      evalTerm_sub, evalTerm_dimAlphaTerm, hα, hβ] at hfb
    by_cases hcond : ValidAlphaBeta
        ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
          (12 * (evalPeriodExpr p).years + (evalPeriodExpr p).months))
        (min (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2
          (dimAlpha ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
            (12 * (evalPeriodExpr p).years + (evalPeriodExpr p).months)) - 1) +
          (evalPeriodExpr p).days)
    · have hcond' := (validAlphaBeta_iff _ _).mp hcond
      simp only [hcond, hcond', and_self, decide_true, ↓reduceIte]
    · have hcond' : ¬ (0 ≤ min (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2
            (dimAlpha ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
              (12 * (evalPeriodExpr p).years + (evalPeriodExpr p).months)) - 1) +
            (evalPeriodExpr p).days ∧
          min (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2
            (dimAlpha ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
              (12 * (evalPeriodExpr p).years + (evalPeriodExpr p).months)) - 1) +
            (evalPeriodExpr p).days <
            dimAlpha ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
              (12 * (evalPeriodExpr p).years + (evalPeriodExpr p).months))) :=
        fun h ↦ hcond ((validAlphaBeta_iff _ _).mpr h)
      simp only [hcond, hcond', decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hfb
  | subPeriod d p ih =>
    have hd := ih hwf hvalid
    have hα : evalTerm σ (encodeDateAlphaBeta d).alpha =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 := congrArg Prod.fst hd
    have hβ : evalTerm σ (encodeDateAlphaBeta d).beta =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2 := congrArg Prod.snd hd
    rw [encodeDateAlphaBeta_subPeriod, alphaBetaAddPeriodTerm_eq]
    simp only [evalSharpDate3, evalTerm_ite, evalFormula_validAlphaBetaFormula, evalTerm_add,
      evalTerm_const, evalTerm_minTerm, evalTerm_sub, evalTerm_dimAlphaTerm, hα, hβ]
    rw [← alphaBetaAddPeriod_eq_dateToAlphaBeta, alphaBetaAddPeriod_eq]
    dsimp only
    have hfb := evalTerm_epochToAlphaBetaTerm σ
      (alphaBetaToEpochTerm
        (.add (encodeDateAlphaBeta d).alpha
          (.const (12 * (-(evalPeriodExpr p)).years + (-(evalPeriodExpr p)).months)))
        (.add (minTerm (encodeDateAlphaBeta d).beta
            (.sub (dimAlphaTerm (.add (encodeDateAlphaBeta d).alpha
              (.const (12 * (-(evalPeriodExpr p)).years + (-(evalPeriodExpr p)).months))))
              (.const 1)))
          (.const (-(evalPeriodExpr p)).days)))
    simp only [evalTerm_alphaBetaToEpochTerm, evalTerm_add, evalTerm_const, evalTerm_minTerm,
      evalTerm_sub, evalTerm_dimAlphaTerm, hα, hβ] at hfb
    by_cases hcond : ValidAlphaBeta
        ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
          (12 * (-(evalPeriodExpr p)).years + (-(evalPeriodExpr p)).months))
        (min (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2
          (dimAlpha ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
            (12 * (-(evalPeriodExpr p)).years + (-(evalPeriodExpr p)).months)) - 1) +
          (-(evalPeriodExpr p)).days)
    · have hcond' := (validAlphaBeta_iff _ _).mp hcond
      simp only [hcond, hcond', and_self, decide_true, ↓reduceIte]
    · have hcond' : ¬ (0 ≤ min (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2
            (dimAlpha ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
              (12 * (-(evalPeriodExpr p)).years + (-(evalPeriodExpr p)).months)) - 1) +
            (-(evalPeriodExpr p)).days ∧
          min (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2
            (dimAlpha ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
              (12 * (-(evalPeriodExpr p)).years + (-(evalPeriodExpr p)).months)) - 1) +
            (-(evalPeriodExpr p)).days <
            dimAlpha ((dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 +
              (12 * (-(evalPeriodExpr p)).years + (-(evalPeriodExpr p)).months))) :=
        fun h ↦ hcond ((validAlphaBeta_iff _ _).mpr h)
      simp only [hcond, hcond', decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hfb

private lemma eval_encodeIntAlphaBeta {α : Type*} (σ : LIAEnv (EncVar α) α) (e : SharpIntExpr α)
    (hwf : e.WellFormed)
    (hvalid : ∀ z ∈ e.dateVars,
      ValidAlphaBeta (σ.intVal (.dateAlpha z)) (σ.intVal (.dateBeta z))) :
    evalTerm σ (encodeIntAlphaBeta e) =
      evalSharpInt3 (fun x ↦ σ.intVal (.intVar x)) (alphaBetaDateEnv σ) e := by
  induction e with
  | lit _ | var _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [SharpIntExpr.dateVars_add, List.mem_append] at hvalid
    simp only [encodeIntAlphaBeta_add, evalTerm_add, evalSharpInt3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [SharpIntExpr.dateVars_sub, List.mem_append] at hvalid
    simp only [encodeIntAlphaBeta_sub, evalTerm_sub, evalSharpInt3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | neg e ih => simp only [encodeIntAlphaBeta_neg, evalTerm_neg, evalSharpInt3, ih hwf hvalid]
  | mulLeft k e ih =>
    simp only [encodeIntAlphaBeta_mulLeft, evalTerm_smul, evalSharpInt3, ih hwf hvalid]
  | mulRight e k ih =>
    simp only [encodeIntAlphaBeta_mulRight, evalTerm_smul, evalSharpInt3, ih hwf hvalid]
    exact Int.mul_comm _ _
  | field d f =>
    have hd := eval_encodeDateAlphaBeta σ d hwf hvalid
    have hα : evalTerm σ (encodeDateAlphaBeta d).alpha =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).1 := congrArg Prod.fst hd
    have hβ : evalTerm σ (encodeDateAlphaBeta d).beta =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d)).2 := congrArg Prod.snd hd
    have hback :=
      alphaBetaToRawDate_rawDateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d).valid
    rw [alphaBetaToRawDate_eq] at hback
    cases f
    · simp only [encodeIntAlphaBeta_field_year, evalTerm_add, evalTerm_const, evalTerm_ediv,
        PNat.val_ofNat, Nat.cast_ofNat, hα, evalSharpInt3, DateField.ofDate_year, Date.year_eq,
        dateToAlphaBeta_eq]
      exact congrArg RawDate.year hback
    · simp only [encodeIntAlphaBeta_field_month, evalTerm_add, evalTerm_const, evalTerm_emod,
        PNat.val_ofNat, Nat.cast_ofNat, hα, evalSharpInt3, DateField.ofDate_month, Date.month_eq,
        dateToAlphaBeta_eq]
      exact congrArg RawDate.month hback
    · simp only [encodeIntAlphaBeta_field_day, evalTerm_add, evalTerm_const, hβ, evalSharpInt3,
        DateField.ofDate_day, Date.day_eq, dateToAlphaBeta_eq]
      exact congrArg RawDate.day hback

private lemma eval_encodeBodyAlphaBeta {α : Type*} (σ : LIAEnv (EncVar α) α)
    (C : SharpConstraint α) (hwf : C.WellFormed)
    (hvalid : ∀ z ∈ C.dateVars,
      ValidAlphaBeta (σ.intVal (.dateAlpha z)) (σ.intVal (.dateBeta z))) :
    evalFormula σ (encodeBodyAlphaBeta C) =
      evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (alphaBetaDateEnv σ) C := by
  induction C with
  | tt | ff | var _ => rfl
  | not c ih =>
    simp only [encodeBodyAlphaBeta_not, evalFormula_not, evalSharpConstr3, ih hwf hvalid]
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_and, List.mem_append] at hvalid
    simp only [encodeBodyAlphaBeta_and, evalFormula_and, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | or c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_or, List.mem_append] at hvalid
    simp only [encodeBodyAlphaBeta_or, evalFormula_or, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | imp c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_imp, List.mem_append] at hvalid
    simp only [encodeBodyAlphaBeta_imp, evalFormula_imp, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | beq c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_beq, List.mem_append] at hvalid
    simp only [encodeBodyAlphaBeta_beq, evalFormula_biff, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
  | bne c₁ c₂ ih₁ ih₂ =>
    simp only [SharpConstraint.dateVars_bne, List.mem_append] at hvalid
    simp only [encodeBodyAlphaBeta_bne, evalFormula_not, evalFormula_biff, evalSharpConstr3,
      ih₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h)),
      ih₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))]
    cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (alphaBetaDateEnv σ) c₁ <;>
      cases evalSharpConstr3 (fun x ↦ σ.intVal (.intVar x)) σ.boolVal (alphaBetaDateEnv σ) c₂ <;>
      rfl
  | cmpInt op e₁ e₂ =>
    simp only [SharpConstraint.dateVars_cmpInt, List.mem_append] at hvalid
    have h1 := eval_encodeIntAlphaBeta σ e₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h))
    have h2 := eval_encodeIntAlphaBeta σ e₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))
    cases op
    · simp only [encodeBodyAlphaBeta_cmpInt_lt, evalFormula_lt, evalSharpConstr3,
        SharpCmpOp.eval_lt, h1, h2]
    · simp only [encodeBodyAlphaBeta_cmpInt_eq, evalFormula_eq, evalSharpConstr3,
        SharpCmpOp.eval_eq, h1, h2]
  | cmpDate op d₁ d₂ =>
    simp only [SharpConstraint.dateVars_cmpDate, List.mem_append] at hvalid
    have h1 := eval_encodeDateAlphaBeta σ d₁ hwf.1 (fun z h ↦ hvalid z (Or.inl h))
    have h2 := eval_encodeDateAlphaBeta σ d₂ hwf.2 (fun z h ↦ hvalid z (Or.inr h))
    have hα1 : evalTerm σ (encodeDateAlphaBeta d₁).alpha =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d₁)).1 := congrArg Prod.fst h1
    have hβ1 : evalTerm σ (encodeDateAlphaBeta d₁).beta =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d₁)).2 := congrArg Prod.snd h1
    have hα2 : evalTerm σ (encodeDateAlphaBeta d₂).alpha =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d₂)).1 := congrArg Prod.fst h2
    have hβ2 : evalTerm σ (encodeDateAlphaBeta d₂).beta =
        (dateToAlphaBeta (evalSharpDate3 (alphaBetaDateEnv σ) d₂)).2 := congrArg Prod.snd h2
    cases op
    · simp only [encodeBodyAlphaBeta_cmpDate_lt, evalFormula_or, evalFormula_and, evalFormula_lt,
        evalFormula_eq, evalSharpConstr3, SharpCmpOp.eval_lt]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hα1, hβ1, hα2, hβ2]
      exact dateToAlphaBeta_lt_iff _ _
    · simp only [encodeBodyAlphaBeta_cmpDate_eq, evalFormula_and, evalFormula_eq,
        evalSharpConstr3, SharpCmpOp.eval_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [hα1, hβ1, hα2, hβ2]
      exact dateToAlphaBeta_eq_iff _ _

/-! ## Unified Evaluation Agreement with Figure 3 Semantics -/

private lemma evalSharpDate3_congr {α : Type*} {d₁ d₂ : α → Date} (e : SharpDateExpr α)
    (hd : ∀ z ∈ e.dateVars, d₁ z = d₂ z) : evalSharpDate3 d₁ e = evalSharpDate3 d₂ e := by
  induction e with
  | var z => exact hd z (List.mem_singleton_self z)
  | lit _ _ _ => rfl
  | addPeriod _ _ ih => simp [evalSharpDate3, ih hd]
  | subPeriod _ _ ih => simp [evalSharpDate3, ih hd]

private lemma evalSharpInt3_congr {α : Type*} {i₁ i₂ : α → ℤ} {d₁ d₂ : α → Date}
    (e : SharpIntExpr α)
    (hi : ∀ x ∈ e.intVars, i₁ x = i₂ x) (hd : ∀ z ∈ e.dateVars, d₁ z = d₂ z) :
    evalSharpInt3 i₁ d₁ e = evalSharpInt3 i₂ d₂ e := by
  induction e with
  | lit _ => rfl
  | var x => exact hi x (List.mem_singleton_self x)
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [SharpIntExpr.intVars_add, SharpIntExpr.dateVars_add, List.mem_append] at hi hd
    simp only [evalSharpInt3,
      ih₁ (fun x h ↦ hi x (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [SharpIntExpr.intVars_sub, SharpIntExpr.dateVars_sub, List.mem_append] at hi hd
    simp only [evalSharpInt3,
      ih₁ (fun x h ↦ hi x (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | neg _ ih | mulLeft _ _ ih | mulRight _ _ ih => simp only [evalSharpInt3, ih hi hd]
  | field d _ => simp only [evalSharpInt3, evalSharpDate3_congr d hd]

private lemma evalSharpConstr3_congr {α : Type*} {i₁ i₂ : α → ℤ} {b₁ b₂ : α → Bool}
    {d₁ d₂ : α → Date} (C : SharpConstraint α)
    (hi : ∀ x ∈ C.intVars, i₁ x = i₂ x)
    (hb : ∀ y ∈ C.boolVars, b₁ y = b₂ y)
    (hd : ∀ z ∈ C.dateVars, d₁ z = d₂ z) :
    evalSharpConstr3 i₁ b₁ d₁ C = evalSharpConstr3 i₂ b₂ d₂ C := by
  induction C with
  | tt | ff => rfl
  | var y => exact hb y (List.mem_singleton_self y)
  | not _ ih => simp only [evalSharpConstr3, ih hi hb hd]
  | and _ _ ih₁ ih₂ =>
    simp only [SharpConstraint.intVars_and, SharpConstraint.boolVars_and,
      SharpConstraint.dateVars_and, List.mem_append] at hi hb hd
    simp only [evalSharpConstr3,
      ih₁ (fun x h ↦ hi x (Or.inl h)) (fun y h ↦ hb y (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun y h ↦ hb y (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | or _ _ ih₁ ih₂ =>
    simp only [SharpConstraint.intVars_or, SharpConstraint.boolVars_or,
      SharpConstraint.dateVars_or, List.mem_append] at hi hb hd
    simp only [evalSharpConstr3,
      ih₁ (fun x h ↦ hi x (Or.inl h)) (fun y h ↦ hb y (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun y h ↦ hb y (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | imp _ _ ih₁ ih₂ =>
    simp only [SharpConstraint.intVars_imp, SharpConstraint.boolVars_imp,
      SharpConstraint.dateVars_imp, List.mem_append] at hi hb hd
    simp only [evalSharpConstr3,
      ih₁ (fun x h ↦ hi x (Or.inl h)) (fun y h ↦ hb y (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun y h ↦ hb y (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | beq _ _ ih₁ ih₂ =>
    simp only [SharpConstraint.intVars_beq, SharpConstraint.boolVars_beq,
      SharpConstraint.dateVars_beq, List.mem_append] at hi hb hd
    simp only [evalSharpConstr3,
      ih₁ (fun x h ↦ hi x (Or.inl h)) (fun y h ↦ hb y (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun y h ↦ hb y (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | bne _ _ ih₁ ih₂ =>
    simp only [SharpConstraint.intVars_bne, SharpConstraint.boolVars_bne,
      SharpConstraint.dateVars_bne, List.mem_append] at hi hb hd
    simp only [evalSharpConstr3,
      ih₁ (fun x h ↦ hi x (Or.inl h)) (fun y h ↦ hb y (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun y h ↦ hb y (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | cmpInt _ e₁ e₂ =>
    simp only [SharpConstraint.intVars_cmpInt, SharpConstraint.dateVars_cmpInt,
      List.mem_append] at hi hd
    simp only [evalSharpConstr3,
      evalSharpInt3_congr e₁ (fun x h ↦ hi x (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      evalSharpInt3_congr e₂ (fun x h ↦ hi x (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | cmpDate _ d₁ d₂ =>
    simp only [SharpConstraint.dateVars_cmpDate, List.mem_append] at hd
    simp only [evalSharpConstr3,
      evalSharpDate3_congr d₁ (fun z h ↦ hd z (Or.inl h)),
      evalSharpDate3_congr d₂ (fun z h ↦ hd z (Or.inr h))]

private lemma getRawDate_valid_of_mem {α : Type*} {E : Env α} {z : α}
    (hz : ∃ r, E z = some (.date r) ∧ ValidDate r) :
    ValidDate (E.getRawDate z) ∧ E.getRawDate z = (E.getDate z).toRaw := by
  obtain ⟨r, hr, hvr⟩ := hz
  rw [Env.getRawDate_of_eq hr, Env.getDate_of_eq hr hvr]
  exact ⟨hvr, rfl⟩

private lemma naiveDateEnv_envToLIA_of_mem {α : Type*} {E : Env α} {z : α}
    (hz : ∃ r, E z = some (.date r) ∧ ValidDate r) :
    naiveDateEnv (envToLIA E) z = E.getDate z := by
  obtain ⟨hvr, hraw⟩ := getRawDate_valid_of_mem hz
  unfold naiveDateEnv
  dsimp only
  have hv : ValidDate ⟨(envToLIA E).intVal (.dateY z), (envToLIA E).intVal (.dateM z),
      (envToLIA E).intVal (.dateD z)⟩ := by
    simp only [envToLIA_intVal_dateY, envToLIA_intVal_dateM, envToLIA_intVal_dateD]
    cases h : E.getRawDate z
    rw [h] at hvr
    exact hvr
  rw [dite_eq_left hv]
  apply Date.ext
  simp only [envToLIA_intVal_dateY, envToLIA_intVal_dateM, envToLIA_intVal_dateD]
  rw [← hraw]

private lemma epochDateEnv_envToLIA_of_mem {α : Type*} {E : Env α} {z : α}
    (hz : ∃ r, E z = some (.date r) ∧ ValidDate r) :
    epochDateEnv (envToLIA E) z = E.getDate z := by
  obtain ⟨_, hraw⟩ := getRawDate_valid_of_mem hz
  unfold epochDateEnv
  simp only [envToLIA_intVal_dateDelta, hraw, ← dateToEpoch_eq_rawDateToEpoch]
  exact epochToDate_dateToEpoch (E.getDate z)

private lemma alphaBetaDateEnv_envToLIA_of_mem {α : Type*} {E : Env α} {z : α}
    (hz : ∃ r, E z = some (.date r) ∧ ValidDate r) :
    alphaBetaDateEnv (envToLIA E) z = E.getDate z := by
  obtain ⟨_, hraw⟩ := getRawDate_valid_of_mem hz
  unfold alphaBetaDateEnv
  dsimp only
  have hv : ValidAlphaBeta ((envToLIA E).intVal (.dateAlpha z))
      ((envToLIA E).intVal (.dateBeta z)) := by
    simp only [envToLIA_intVal_dateAlpha, envToLIA_intVal_dateBeta, hraw]
    exact validAlphaBeta_dateToAlphaBeta (E.getDate z)
  rw [dite_eq_left hv]
  apply Date.ext
  simp only [envToLIA_intVal_dateAlpha, envToLIA_intVal_dateBeta, hraw]
  exact alphaBetaToRawDate_rawDateToAlphaBeta (E.getDate z).valid

/-- Every encoding strategy evaluates a closed well-formed `DateSAT#` constraint identically to the
direct Figure 3 semantics `evalSharpConstraint`. -/
theorem eval_eq_sem {α : Type*} (C : SharpConstraint α) (E : Env α) (ε : EncodingStrategy)
    (hE : C.Closed E) :
    eval C E ε = evalSharpConstraint E C := by
  have hC : C.WellFormed := hE.1
  have hdv : ∀ z ∈ C.dateVars, ∃ r, E z = some (.date r) ∧ ValidDate r := hE.2.2.2
  rw [evalSharpConstraint_eq_3, eval_eq_evalFormula]
  cases ε
  · rw [encode_naive, encodeNaive_eq, evalFormula_and]
    have hvalid : ∀ z ∈ C.dateVars, ValidDate ⟨(envToLIA E).intVal (.dateY z),
        (envToLIA E).intVal (.dateM z), (envToLIA E).intVal (.dateD z)⟩ := by
      intro z hz; obtain ⟨hvr, _⟩ := getRawDate_valid_of_mem (hdv z hz)
      simpa only [envToLIA_intVal_dateY, envToLIA_intVal_dateM, envToLIA_intVal_dateD] using hvr
    rw [(eval_naiveDateVarConstraints_iff _ _).mpr hvalid, Bool.true_and,
      eval_encodeBodyNaive _ C hC hvalid]
    exact evalSharpConstr3_congr C (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz ↦ naiveDateEnv_envToLIA_of_mem (hdv z hz))
  · rw [encode_epoch, eval_encodeEpoch _ C hC]
    exact evalSharpConstr3_congr C (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz ↦ epochDateEnv_envToLIA_of_mem (hdv z hz))
  · rw [encode_hybrid, encodeHybrid_eq, evalFormula_and]
    have hvalid : ∀ z ∈ C.dateVars, ValidDate ⟨(envToLIA E).intVal (.dateY z),
        (envToLIA E).intVal (.dateM z), (envToLIA E).intVal (.dateD z)⟩ := by
      intro z hz; obtain ⟨hvr, _⟩ := getRawDate_valid_of_mem (hdv z hz)
      simpa only [envToLIA_intVal_dateY, envToLIA_intVal_dateM, envToLIA_intVal_dateD] using hvr
    rw [(eval_naiveDateVarConstraints_iff _ _).mpr hvalid, Bool.true_and,
      eval_encodeBodyHybrid _ C hC hvalid]
    exact evalSharpConstr3_congr C (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz ↦ naiveDateEnv_envToLIA_of_mem (hdv z hz))
  · rw [encode_hybridInitEpoch, eval_encodeHybridInitEpoch _ C hC]
    exact evalSharpConstr3_congr C (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz ↦ epochDateEnv_envToLIA_of_mem (hdv z hz))
  · rw [encode_alphaBeta, encodeAlphaBeta_eq, evalFormula_and]
    have hvalid : ∀ z ∈ C.dateVars, ValidAlphaBeta ((envToLIA E).intVal (.dateAlpha z))
        ((envToLIA E).intVal (.dateBeta z)) := by
      intro z hz; obtain ⟨_, hraw⟩ := getRawDate_valid_of_mem (hdv z hz)
      simp only [envToLIA_intVal_dateAlpha, envToLIA_intVal_dateBeta, hraw]
      exact validAlphaBeta_dateToAlphaBeta (E.getDate z)
    rw [(eval_alphaBetaDateVarConstraints_iff _ _).mpr hvalid, Bool.true_and,
      eval_encodeBodyAlphaBeta _ C hC hvalid]
    exact evalSharpConstr3_congr C (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz ↦ alphaBetaDateEnv_envToLIA_of_mem (hdv z hz))

/-! ## Theorems 3, 4, 5 and Corollaries 1, 2, 3 (Section 4.6, `main.tex:670-699`) -/

/-- **Theorem 3 (Equivalence of Epoch-based encoding)** (`thm:eq-epoch`, `main.tex:670-673`):
For any well-formed `DateSAT#` constraint `C` and environment `E` closing `C` (Definition 6),
`eval(C, E, epoch) = eval(C, E, naive)`. -/
theorem eq_epoch {α : Type*} (C : SharpConstraint α) (E : Env α) (hE : C.Closed E) :
    eval C E .epoch = eval C E .naive := by
  rw [eval_eq_sem C E .epoch hE, eval_eq_sem C E .naive hE]

/-- **Theorem 4 (Equivalence of Hybrid `Hybrid_init_ymd` encoding)** (`thm:eq-hybrid`,
`main.tex:676-679`): for any well-formed `DateSAT#` constraint `C` and environment `E` closing `C`,
`eval(C, E, hybrid) = eval(C, E, naive)`. -/
theorem eq_hybrid {α : Type*} (C : SharpConstraint α) (E : Env α) (hE : C.Closed E) :
    eval C E .hybrid = eval C E .naive := by
  rw [eval_eq_sem C E .hybrid hE, eval_eq_sem C E .naive hE]

/-- **Theorem 4b (Equivalence of Hybrid `Hybrid_init_epoch` encoding)** (PLDI 2026 / v2 revision):
for any well-formed `DateSAT#` constraint `C` and environment `E` closing `C`,
`eval(C, E, hybridInitEpoch) = eval(C, E, naive)`. -/
theorem eq_hybridInitEpoch {α : Type*} (C : SharpConstraint α) (E : Env α) (hE : C.Closed E) :
    eval C E .hybridInitEpoch = eval C E .naive := by
  rw [eval_eq_sem C E .hybridInitEpoch hE, eval_eq_sem C E .naive hE]

/-- **Theorem 5 (Equivalence of Alpha-Beta encoding)** (`thm:eq-ab`, `main.tex:682-685`):
For any well-formed `DateSAT#` constraint `C` and environment `E` closing `C` (Definition 6),
`eval(C, E, alphaBeta) = eval(C, E, naive)`. -/
theorem eq_alphaBeta {α : Type*} (C : SharpConstraint α) (E : Env α) (hE : C.Closed E) :
    eval C E .alphaBeta = eval C E .naive := by
  rw [eval_eq_sem C E .alphaBeta hE, eval_eq_sem C E .naive hE]

/-- **Corollary 1 (Equisatisfiability of Epoch-based encoding)** (`main.tex:687-689`):
Any well-formed `DateSAT#` constraint `C` is SAT by the Naive encoding iff it is SAT by the
Epoch-based encoding. -/
theorem equisat_epoch {α : Type*} (C : SharpConstraint α) :
    SatBy .naive C ↔ SatBy .epoch C :=
  ⟨fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, (eq_epoch C E hE).trans hv⟩,
   fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, (eq_epoch C E hE).symm.trans hv⟩⟩

/-- **Corollary 2 (Equisatisfiability of Hybrid `Hybrid_init_ymd` encoding)** (`main.tex:692-694`):
Any well-formed `DateSAT#` constraint `C` is SAT by the Naive encoding iff it is SAT by the
Hybrid encoding. -/
theorem equisat_hybrid {α : Type*} (C : SharpConstraint α) :
    SatBy .naive C ↔ SatBy .hybrid C :=
  ⟨fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, (eq_hybrid C E hE).trans hv⟩,
   fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, (eq_hybrid C E hE).symm.trans hv⟩⟩

/-- **Equisatisfiability of Hybrid `Hybrid_init_epoch` encoding** (PLDI 2026 / v2 revision):
any well-formed `DateSAT#` constraint `C` is SAT by the Naive encoding iff it is SAT by the
`Hybrid_init_epoch` encoding. -/
theorem equisat_hybridInitEpoch {α : Type*} (C : SharpConstraint α) :
    SatBy .naive C ↔ SatBy .hybridInitEpoch C :=
  ⟨fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, (eq_hybridInitEpoch C E hE).trans hv⟩,
   fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, (eq_hybridInitEpoch C E hE).symm.trans hv⟩⟩

/-- **Corollary 3 (Equisatisfiability of Alpha-Beta encoding)** (`main.tex:697-699`):
Any well-formed `DateSAT#` constraint `C` is SAT by the Naive encoding iff it is SAT by the
Alpha-Beta encoding. -/
theorem equisat_alphaBeta {α : Type*} (C : SharpConstraint α) :
    SatBy .naive C ↔ SatBy .alphaBeta C :=
  ⟨fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, (eq_alphaBeta C E hE).trans hv⟩,
   fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, (eq_alphaBeta C E hE).symm.trans hv⟩⟩

/-! ### `𝒯_LIA` Formula-Level Equisatisfiability Across All Encodings -/

private def sortedToLIA {α : Type*} (iEnv : α → ℤ) (bEnv : α → Bool) (dEnv : α → Date) :
    LIAEnv (EncVar α) α where
  intVal
    | .intVar x => iEnv x
    | .dateY z => (dEnv z).year
    | .dateM z => (dEnv z).month
    | .dateD z => (dEnv z).day
    | .dateDelta z => dateToEpoch (dEnv z)
    | .dateAlpha z => (dateToAlphaBeta (dEnv z)).1
    | .dateBeta z => (dateToAlphaBeta (dEnv z)).2
  boolVal := bEnv

private theorem liaSatisfiable_encode_iff {α : Type*} (ε : EncodingStrategy)
    (C : SharpConstraint α) (hC : C.WellFormed) :
    LIASatisfiable (encode ε C) ↔
      ∃ (iEnv : α → ℤ) (bEnv : α → Bool) (dEnv : α → Date),
        evalSharpConstr3 iEnv bEnv dEnv C = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    cases ε
    · rw [encode_naive, encodeNaive_eq, evalFormula_and, Bool.and_eq_true] at hσ
      have hval := (eval_naiveDateVarConstraints_iff σ C.dateVars).mp hσ.1
      rw [eval_encodeBodyNaive σ C hC hval] at hσ
      exact ⟨fun x ↦ σ.intVal (.intVar x), σ.boolVal, naiveDateEnv σ, hσ.2⟩
    · rw [encode_epoch, eval_encodeEpoch σ C hC] at hσ
      exact ⟨fun x ↦ σ.intVal (.intVar x), σ.boolVal, epochDateEnv σ, hσ⟩
    · rw [encode_hybrid, encodeHybrid_eq, evalFormula_and, Bool.and_eq_true] at hσ
      have hval := (eval_naiveDateVarConstraints_iff σ C.dateVars).mp hσ.1
      rw [eval_encodeBodyHybrid σ C hC hval] at hσ
      exact ⟨fun x ↦ σ.intVal (.intVar x), σ.boolVal, naiveDateEnv σ, hσ.2⟩
    · rw [encode_hybridInitEpoch, eval_encodeHybridInitEpoch σ C hC] at hσ
      exact ⟨fun x ↦ σ.intVal (.intVar x), σ.boolVal, epochDateEnv σ, hσ⟩
    · rw [encode_alphaBeta, encodeAlphaBeta_eq, evalFormula_and, Bool.and_eq_true] at hσ
      have hval := (eval_alphaBetaDateVarConstraints_iff σ C.dateVars).mp hσ.1
      rw [eval_encodeBodyAlphaBeta σ C hC hval] at hσ
      exact ⟨fun x ↦ σ.intVal (.intVar x), σ.boolVal, alphaBetaDateEnv σ, hσ.2⟩
  · rintro ⟨iEnv, bEnv, dEnv, hsat⟩
    refine ⟨sortedToLIA iEnv bEnv dEnv, ?_⟩
    have hsideN : ∀ z ∈ C.dateVars, ValidDate ⟨(dEnv z).year, (dEnv z).month, (dEnv z).day⟩ :=
      fun z _ ↦ (dEnv z).valid
    have hdeN : naiveDateEnv (sortedToLIA iEnv bEnv dEnv) = dEnv := by
      funext z; unfold naiveDateEnv sortedToLIA; dsimp only
      have hv : ValidDate ⟨(dEnv z).year, (dEnv z).month, (dEnv z).day⟩ := (dEnv z).valid
      rw [dite_eq_left hv]; rfl
    have hdeE : epochDateEnv (sortedToLIA iEnv bEnv dEnv) = dEnv := by
      funext z; unfold epochDateEnv sortedToLIA; dsimp only; exact epochToDate_dateToEpoch (dEnv z)
    cases ε
    · rw [encode_naive, encodeNaive_eq, evalFormula_and, Bool.and_eq_true]
      exact ⟨(eval_naiveDateVarConstraints_iff _ _).mpr hsideN,
        by rw [eval_encodeBodyNaive _ C hC hsideN, hdeN]; exact hsat⟩
    · rw [encode_epoch, eval_encodeEpoch _ C hC, hdeE]; exact hsat
    · rw [encode_hybrid, encodeHybrid_eq, evalFormula_and, Bool.and_eq_true]
      exact ⟨(eval_naiveDateVarConstraints_iff _ _).mpr hsideN,
        by rw [eval_encodeBodyHybrid _ C hC hsideN, hdeN]; exact hsat⟩
    · rw [encode_hybridInitEpoch, eval_encodeHybridInitEpoch _ C hC, hdeE]; exact hsat
    · rw [encode_alphaBeta, encodeAlphaBeta_eq, evalFormula_and, Bool.and_eq_true]
      have hside : ∀ z ∈ C.dateVars,
          ValidAlphaBeta (dateToAlphaBeta (dEnv z)).1 (dateToAlphaBeta (dEnv z)).2 :=
        fun z _ ↦ validAlphaBeta_dateToAlphaBeta (dEnv z)
      refine ⟨(eval_alphaBetaDateVarConstraints_iff _ _).mpr hside, ?_⟩
      rw [eval_encodeBodyAlphaBeta _ C hC hside]
      have hde : alphaBetaDateEnv (sortedToLIA iEnv bEnv dEnv) = dEnv := by
        funext z; unfold alphaBetaDateEnv sortedToLIA; dsimp only
        rw [dite_eq_left (validAlphaBeta_dateToAlphaBeta (dEnv z))]
        exact Date.ext (alphaBetaToRawDate_rawDateToAlphaBeta (dEnv z).valid)
      rw [hde]; exact hsat

/-- SMT-formula-level equisatisfiability of `encodeNaive` and `encodeEpoch`. -/
theorem lia_equisat_epoch {α : Type*} (C : SharpConstraint α) (hC : C.WellFormed) :
    LIASatisfiable (encodeNaive C) ↔ LIASatisfiable (encodeEpoch C) :=
  (liaSatisfiable_encode_iff .naive C hC).trans (liaSatisfiable_encode_iff .epoch C hC).symm

/-- SMT-formula-level equisatisfiability of `encodeNaive` and `encodeHybrid`. -/
theorem lia_equisat_hybrid {α : Type*} (C : SharpConstraint α) (hC : C.WellFormed) :
    LIASatisfiable (encodeNaive C) ↔ LIASatisfiable (encodeHybrid C) :=
  (liaSatisfiable_encode_iff .naive C hC).trans (liaSatisfiable_encode_iff .hybrid C hC).symm

/-- SMT-formula-level equisatisfiability of `encodeNaive` and `encodeHybridInitEpoch`. -/
theorem lia_equisat_hybridInitEpoch {α : Type*} (C : SharpConstraint α) (hC : C.WellFormed) :
    LIASatisfiable (encodeNaive C) ↔ LIASatisfiable (encodeHybridInitEpoch C) :=
  (liaSatisfiable_encode_iff .naive C hC).trans
    (liaSatisfiable_encode_iff .hybridInitEpoch C hC).symm

/-- SMT-formula-level equisatisfiability of `encodeNaive` and `encodeAlphaBeta`. -/
theorem lia_equisat_alphaBeta {α : Type*} (C : SharpConstraint α) (hC : C.WellFormed) :
    LIASatisfiable (encodeNaive C) ↔ LIASatisfiable (encodeAlphaBeta C) :=
  (liaSatisfiable_encode_iff .naive C hC).trans (liaSatisfiable_encode_iff .alphaBeta C hC).symm

/-! ## Theorem 2: Computable Decidability of `DateSAT` (`main.tex:544-546`) -/

/-- Exact satisfiability-preserving reduction from `SatBy ε C` to `𝒯_LIA` satisfiability
(`main.tex:548, 559-560`). -/
theorem satBy_iff_sortConsistent_and_lia {α : Type*} (ε : EncodingStrategy)
    (C : SharpConstraint α) (hC : C.WellFormed) :
    SatBy ε C ↔ C.SortConsistent ∧ LIASatisfiable (encode ε C) := by
  classical
  constructor
  · rintro ⟨E, hE, hval⟩
    exact ⟨hE.sortConsistent, envToLIA E, hval⟩
  · rintro ⟨hsort, hlia⟩
    obtain ⟨iEnv, bEnv, dEnv, hsat⟩ := (liaSatisfiable_encode_iff ε C hC).mp hlia
    let E : Env α := fun x ↦
      if x ∈ C.intVars then some (.int (iEnv x))
      else if x ∈ C.boolVars then some (.bool (bEnv x))
      else if x ∈ C.dateVars then some (.date (dEnv x).toRaw)
      else none
    have hE_cl : C.Closed E := by
      refine ⟨hC, fun x hx ↦ ⟨iEnv x, by simp [E, hx]⟩, fun y hy ↦ ?_, fun z hz ↦ ?_⟩
      · have hni : y ∉ C.intVars := fun hi ↦ (hsort.1 y hi).1 hy
        exact ⟨bEnv y, by simp [E, hni, hy]⟩
      · have hni : z ∉ C.intVars := fun hi ↦ (hsort.1 z hi).2 hz
        have hnb : z ∉ C.boolVars := fun hb ↦ hsort.2 z hb hz
        exact ⟨(dEnv z).toRaw, by simp [E, hni, hnb, hz], (dEnv z).valid⟩
    refine ⟨E, hE_cl, ?_⟩
    rw [eval_eq_sem C E ε hE_cl, evalSharpConstraint_eq_3]
    rw [evalSharpConstr3_congr C (i₂ := iEnv) (b₂ := bEnv) (d₂ := dEnv)]
    · exact hsat
    · intro x hx; exact Env.getInt_of_eq (by simp [E, hx])
    · intro y hy
      have hni : y ∉ C.intVars := fun hi ↦ (hsort.1 y hi).1 hy
      exact Env.getBool_of_eq (by simp [E, hni, hy])
    · intro z hz
      have hni : z ∉ C.intVars := fun hi ↦ (hsort.1 z hi).2 hz
      have hnb : z ∉ C.boolVars := fun hb ↦ hsort.2 z hb hz
      exact Env.getDate_of_eq (by simp [E, hni, hnb, hz]) (dEnv z).valid

/-- Computable decision procedure for `DateSAT#` satisfiability under any encoding strategy `ε`. -/
def decidableSharpSatBy {α : Type*} [DecidableEq α] (ε : EncodingStrategy)
    (C : SharpConstraint α) (hC : C.WellFormed) : Decidable (SatBy ε C) :=
  decidable_of_iff (C.SortConsistent ∧ LIASatisfiable (encode ε C))
    (satBy_iff_sortConsistent_and_lia ε C hC).symm

/-- **Theorem 2 (Decidability)** (`main.tex:544-546`):
The full `DateSAT` logic (including general `Date(e₁, e₂, e₃)` constructors, all six comparison
operators, linear integer arithmetic, boolean connectives, and unbounded dates) is computably
decidable via equisatisfiable reduction to `𝒯_LIA`. -/
def decidableDateSAT {α : Type*} [DecidableEq α] (C : Constraint α) :
    Decidable (DateSAT.Satisfiable C) :=
  let C' := desugarConstraint C
  let hwf : C'.WellFormed := desugarConstraint_wellFormed C
  let _ : Decidable (SatBy .epoch C') := decidableSharpSatBy .epoch C' hwf
  decidable_of_iff (SatBy .epoch C') (by
    rw [desugarConstraint_equisat]
    exact ⟨fun ⟨E, hE, h⟩ ↦ ⟨E, hE, (eval_eq_sem C' E .epoch hE).symm.trans h⟩,
      fun ⟨E, hE, h⟩ ↦ ⟨E, hE, (eval_eq_sem C' E .epoch hE).trans h⟩⟩)

instance instDecidableDateSAT {α : Type*} [DecidableEq α] (C : Constraint α) :
    Decidable (DateSAT.Satisfiable C) :=
  decidableDateSAT C

/-- Computable boolean decision function for full `DateSAT` constraints. -/
def decideDateSAT {α : Type*} [DecidableEq α] (C : Constraint α) : Bool :=
  @decide (DateSAT.Satisfiable C) (decidableDateSAT C)

theorem decideDateSAT_eq_true_iff {α : Type*} [DecidableEq α] (C : Constraint α) :
    decideDateSAT C = true ↔ DateSAT.Satisfiable C :=
  decide_eq_true_iff

/-- Bounded instances `DateSAT^[lb, ub]` are likewise computably decidable. -/
def decidableDateSATBounded {α : Type*} [DecidableEq α] (lb ub : Date) (C : Constraint α) :
    Decidable (DateSAT.Satisfiable (boundConstraint lb ub C)) :=
  decidableDateSAT (boundConstraint lb ub C)

/-! ## Joint Non-Vacuity Witnesses (Paper Motivating Examples & Running Example) -/

/-- The birthday puzzle from Section 1 (`main.tex:236-249`) is satisfiable, witnessed by
`today = |2026, 1, 1|` and `birthdate = |1999, 12, 31|`. -/
theorem birthday_puzzle_sat :
    let puzzle : Constraint String :=
      .and
        (.cmpDate .gt (.addPeriod (.var "birthdate") (.lit 26 0 0))
          (.subPeriod (.var "today") (.lit 0 0 2)))
        (.cmpInt .eq (.field (.addPeriod (.var "birthdate") (.lit 28 0 0)) .year)
          (.add (.field (.var "today") .year) (.lit 1)))
    DateSAT.Satisfiable puzzle := by
  dsimp only
  let E : Env String := fun s ↦
    if s = "today" then some (.date ⟨2026, 1, 1⟩)
    else if s = "birthdate" then some (.date ⟨1999, 12, 31⟩)
    else none
  refine ⟨E, ?_⟩
  have h1 : addPeriod ⟨⟨1999, 12, 31⟩, by decide⟩ ⟨26, 0, 0⟩ = ⟨⟨2025, 12, 31⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have h2 : addPeriod ⟨⟨2026, 1, 1⟩, by decide⟩ (-⟨0, 0, 2⟩) = ⟨⟨2025, 12, 30⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have h3 : addPeriod ⟨⟨1999, 12, 31⟩, by decide⟩ ⟨28, 0, 0⟩ = ⟨⟨2027, 12, 31⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have hEt : E "today" = some (.date ⟨2026, 1, 1⟩) := rfl
  have hEb : E "birthdate" = some (.date ⟨1999, 12, 31⟩) := rfl
  simp only [evalConstraintOpt_and, evalConstraintOpt_cmpDate, evalConstraintOpt_cmpInt,
    evalDateExprOpt_addPeriod, evalDateExprOpt_subPeriod, evalDateExprOpt_var,
    evalIntExprOpt_field, evalIntExprOpt_add, evalIntExprOpt_lit, evalPeriodExpr_lit,
    hEt, hEb, bind, Option.bind, Option.map,
    dite_eq_left (by decide : ValidDate ⟨2026, 1, 1⟩),
    dite_eq_left (by decide : ValidDate ⟨1999, 12, 31⟩), h1, h2, h3]
  decide

/-- The Python 18-month refactoring counterexample constraint from Figure 4a
(`main.tex:316, 470-486`) is satisfiable, witnessed by `base = |2025, 3, 31|` and
`event = |2026, 9, 30|`. -/
theorem refactoring_counterexample_sat :
    let refac : Constraint String :=
      .and (.cmpDate .le (.var "base") (.var "event"))
        (.and
          (.cmpInt .eq (.var "elapsed_m")
            (.add (.mulRight (.sub (.field (.var "event") .year) (.field (.var "base") .year)) 12)
              (.sub (.field (.var "event") .month) (.field (.var "base") .month))))
          (.and
            (.imp (.cmpInt .lt (.field (.var "event") .day) (.field (.var "base") .day))
              (.cmpInt .eq (.var "elapsed_m_adj") (.sub (.var "elapsed_m") (.lit 1))))
            (.and
              (.imp (.cmpInt .ge (.field (.var "event") .day) (.field (.var "base") .day))
                (.cmpInt .eq (.var "elapsed_m_adj") (.var "elapsed_m")))
              (.and
                (.beq (.var "result_1") (.cmpInt .lt (.var "elapsed_m_adj") (.lit 18)))
                (.and
                  (.cmpDate .eq (.var "window_end") (.addPeriod (.var "base") (.lit 0 18 0)))
                  (.and
                    (.beq (.var "result_2") (.cmpDate .lt (.var "event") (.var "window_end")))
                    (.bne (.var "result_1") (.var "result_2"))))))))
    DateSAT.Satisfiable refac := by
  dsimp only
  let E : Env String := fun s ↦
    if s = "base" then some (.date ⟨2025, 3, 31⟩)
    else if s = "event" then some (.date ⟨2026, 9, 30⟩)
    else if s = "window_end" then some (.date ⟨2026, 9, 30⟩)
    else if s = "elapsed_m" then some (.int 18)
    else if s = "elapsed_m_adj" then some (.int 17)
    else if s = "result_1" then some (.bool true)
    else if s = "result_2" then some (.bool false)
    else none
  refine ⟨E, ?_⟩
  have h18 : addPeriod ⟨⟨2025, 3, 31⟩, by decide⟩ ⟨0, 18, 0⟩ = ⟨⟨2026, 9, 30⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have hE1 : E "base" = some (.date ⟨2025, 3, 31⟩) := rfl
  have hE2 : E "event" = some (.date ⟨2026, 9, 30⟩) := rfl
  have hE3 : E "window_end" = some (.date ⟨2026, 9, 30⟩) := rfl
  have hE4 : E "elapsed_m" = some (.int 18) := rfl
  have hE5 : E "elapsed_m_adj" = some (.int 17) := rfl
  have hE6 : E "result_1" = some (.bool true) := rfl
  have hE7 : E "result_2" = some (.bool false) := rfl
  simp only [evalConstraintOpt_and, evalConstraintOpt_imp, evalConstraintOpt_beq,
    evalConstraintOpt_bne, evalConstraintOpt_var, evalConstraintOpt_cmpInt,
    evalConstraintOpt_cmpDate, evalDateExprOpt_addPeriod, evalDateExprOpt_var,
    evalIntExprOpt_add, evalIntExprOpt_sub, evalIntExprOpt_mulRight, evalIntExprOpt_field,
    evalIntExprOpt_var, evalIntExprOpt_lit, evalPeriodExpr_lit,
    hE1, hE2, hE3, hE4, hE5, hE6, hE7, bind, Option.bind, Option.map,
    dite_eq_left (by decide : ValidDate ⟨2025, 3, 31⟩),
    dite_eq_left (by decide : ValidDate ⟨2026, 9, 30⟩), h18,
    CmpOp.eval_lt, CmpOp.eval_le, CmpOp.eval_ge, CmpOp.eval_eq]
  decide

/-- The U.S. Code Title 26 §338(g) legal constraint from Figure 4b (`main.tex:342, 502-519`) is
satisfiable, witnessed by `first_buy = |2024, 1, 12|`, `acq_date = |2024, 12, 21|`,
`elec_ddl = |2025, 8, 15|`, and `elec_date = |2025, 5, 26|`. -/
theorem legal_irc338g_sat :
    let statute : Constraint String :=
      .and (.cmpDate .ge (.var "acq_date") (.var "first_buy"))
        (.and (.cmpDate .lt (.var "acq_date") (.addPeriod (.var "first_buy") (.lit 0 12 0)))
          (.and (.cmpInt .eq (.field (.var "elec_ddl") .day) (.lit 15))
            (.and (.cmpInt .eq (.field (.var "elec_ddl") .year)
                (.field (.addPeriod (.var "acq_date") (.lit 0 8 0)) .year))
              (.and (.cmpInt .eq (.field (.var "elec_ddl") .month)
                  (.field (.addPeriod (.var "acq_date") (.lit 0 8 0)) .month))
                (.and (.cmpDate .le (.var "elec_date") (.var "elec_ddl"))
                  (.cmpDate .eq (.var "elec_date")
                    (.addPeriod (.var "first_buy") (.lit 0 0 500))))))))
    DateSAT.Satisfiable statute := by
  dsimp only
  let E : Env String := fun s ↦
    if s = "first_buy" then some (.date ⟨2024, 1, 12⟩)
    else if s = "acq_date" then some (.date ⟨2024, 12, 21⟩)
    else if s = "elec_ddl" then some (.date ⟨2025, 8, 15⟩)
    else if s = "elec_date" then some (.date ⟨2025, 5, 26⟩)
    else none
  refine ⟨E, ?_⟩
  have h12 : addPeriod ⟨⟨2024, 1, 12⟩, by decide⟩ ⟨0, 12, 0⟩ = ⟨⟨2025, 1, 12⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have h8 : addPeriod ⟨⟨2024, 12, 21⟩, by decide⟩ ⟨0, 8, 0⟩ = ⟨⟨2025, 8, 21⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have h500 : addPeriod ⟨⟨2024, 1, 12⟩, by decide⟩ ⟨0, 0, 500⟩ = ⟨⟨2025, 5, 26⟩, by decide⟩ :=
    addPeriod_eq_of_epoch _ _ _ (by decide)
  have hE1 : E "first_buy" = some (.date ⟨2024, 1, 12⟩) := rfl
  have hE2 : E "acq_date" = some (.date ⟨2024, 12, 21⟩) := rfl
  have hE3 : E "elec_ddl" = some (.date ⟨2025, 8, 15⟩) := rfl
  have hE4 : E "elec_date" = some (.date ⟨2025, 5, 26⟩) := rfl
  simp only [evalConstraintOpt_and, evalConstraintOpt_cmpDate, evalConstraintOpt_cmpInt,
    evalDateExprOpt_addPeriod, evalDateExprOpt_var, evalIntExprOpt_field, evalIntExprOpt_lit,
    evalPeriodExpr_lit, hE1, hE2, hE3, hE4, bind, Option.bind, Option.map,
    dite_eq_left (by decide : ValidDate ⟨2024, 1, 12⟩),
    dite_eq_left (by decide : ValidDate ⟨2024, 12, 21⟩),
    dite_eq_left (by decide : ValidDate ⟨2025, 8, 15⟩),
    dite_eq_left (by decide : ValidDate ⟨2025, 5, 26⟩), h12, h8, h500,
    CmpOp.eval_lt, CmpOp.eval_le, CmpOp.eval_ge, CmpOp.eval_eq]; decide

/-- Joint non-vacuity witness for Theorems 3–5 and Corollaries 1–3 on the paper's running example
`a + Period(1, 2, 15) < b` (`main.tex:565`): well-formed, closed under a concrete non-trivial
assignment, and evaluating to `true` under all four encodings. -/
theorem running_example_all_encodings_witness :
    let C : SharpConstraint String :=
      .cmpDate .lt (.addPeriod (.var "a") (.lit 1 2 15)) (.var "b")
    let E : Env String := fun s ↦
      if s = "a" then some (.date ⟨2020, 1, 31⟩)
      else if s = "b" then some (.date ⟨2021, 5, 1⟩)
      else none
    C.WellFormed ∧ C.Closed E ∧
      eval C E .naive = true ∧ eval C E .epoch = true ∧
      eval C E .hybrid = true ∧ eval C E .alphaBeta = true := by
  dsimp only
  set C : SharpConstraint String := .cmpDate .lt (.addPeriod (.var "a") (.lit 1 2 15)) (.var "b")
  set E : Env String := fun s ↦
    if s = "a" then some (.date ⟨2020, 1, 31⟩)
    else if s = "b" then some (.date ⟨2021, 5, 1⟩)
    else none
  have hwf : C.WellFormed := ⟨trivial, trivial⟩
  have hcl : C.Closed E := by
    refine ⟨hwf, (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), fun z hz ↦ ?_⟩
    simp only [C, SharpConstraint.dateVars_cmpDate, SharpDateExpr.dateVars_addPeriod,
      SharpDateExpr.dateVars_var, List.mem_append, List.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨⟨2020, 1, 31⟩, by simp [E], by decide⟩
    · exact ⟨⟨2021, 5, 1⟩, by simp [E], by decide⟩
  have hsem : evalSharpConstraint E C = true := by
    have hadd : addPeriod ⟨⟨2020, 1, 31⟩, by decide⟩ ⟨1, 2, 15⟩ = ⟨⟨2021, 4, 15⟩, by decide⟩ :=
      addPeriod_eq_of_epoch _ _ _ (by decide)
    have hEa : E.getDate "a" = ⟨⟨2020, 1, 31⟩, by decide⟩ := Env.getDate_of_eq rfl (by decide)
    have hEb : E.getDate "b" = ⟨⟨2021, 5, 1⟩, by decide⟩ := Env.getDate_of_eq rfl (by decide)
    simp only [C, evalSharpConstraint_cmpDate, evalSharpDate_addPeriod, evalSharpDate_var,
      evalPeriodExpr_lit, hEa, hEb, SharpCmpOp.eval_lt, hadd]; decide
  exact ⟨hwf, hcl, (eval_eq_sem C E .naive hcl).trans hsem,
    (eval_eq_sem C E .epoch hcl).trans hsem, (eval_eq_sem C E .hybrid hcl).trans hsem,
    (eval_eq_sem C E .alphaBeta hcl).trans hsem⟩

/-! ## Compiling Counterexamples for `README.md` `## Formalization Notes` -/

/-- Counterexample to the literal prose clamping formula `a''_{βΔ} = min(a_{βΔ}, dim(a''_{αΔ}))`
at `main.tex:633` (Section 4.4): because `a_{βΔ}` is 0-indexed (`main.tex:629`), clamping to
`dim(a''_{αΔ})` instead of `dim(a''_{αΔ}) - 1` maps `|2020, 1, 31| + ⟨0, 1, 0⟩` to
`(240, 0) = |2020, 3, 1|` instead of `(239, 28) = |2020, 2, 29|`. -/
theorem alphaBeta_literal_clamp_counterexample :
    let d : Date := ⟨⟨2020, 1, 31⟩, by decide⟩
    let p : Period := ⟨0, 1, 0⟩
    alphaBetaAddPeriodLiteralProse (dateToAlphaBeta d).1 (dateToAlphaBeta d).2 p ≠
      dateToAlphaBeta (addPeriod d p) := by
  dsimp only
  let d : Date := ⟨⟨2020, 1, 31⟩, by decide⟩
  let dFeb29 : Date := ⟨⟨2020, 2, 29⟩, by decide⟩; let dMar1 : Date := ⟨⟨2020, 3, 1⟩, by decide⟩
  let p : Period := ⟨0, 1, 0⟩
  have htrue : addPeriod d p = dFeb29 := addPeriod_eq_of_epoch d dFeb29 p (by decide)
  have hlit : alphaBetaAddPeriodLiteralProse (dateToAlphaBeta d).1 (dateToAlphaBeta d).2 p =
      dateToAlphaBeta dMar1 := by
    rw [alphaBetaAddPeriodLiteralProse_eq]; dsimp only
    have hα : (dateToAlphaBeta d).1 + (12 * p.years + p.months) = 239 := by decide
    have hβ : min (dateToAlphaBeta d).2 (dimAlpha 239) + p.days = 29 := by decide
    have hnot : ¬ (0 ≤ (29 : ℤ) ∧ (29 : ℤ) < dimAlpha 239) := by decide
    have hep : alphaBetaToEpoch 239 29 = dateToEpoch dMar1 := by decide
    simp only [hα, hβ, hnot, ↓reduceIte, hep, epochToAlphaBeta_eq_dateToAlphaBeta,
      epochToDate_dateToEpoch]
  rw [htrue, hlit]; decide

/-- Counterexample to the literal prose epoch formula `a_Δ = DBM_48[a_{αΔ} mod 48] + a_{βΔ}` at
`main.tex:646` (Section 4.5): omitting the `1461 * (a_{αΔ} div 48)` term yields `0` instead of
`1461` on `|2004, 3, 1|` (`α = 48, β = 0`), which lies strictly inside
`[|1900, 3, 1|, |2100, 2, 28|]`. -/
theorem alphaBetaTable_literal_epoch_counterexample :
    let d : Date := ⟨⟨2004, 3, 1⟩, by decide⟩
    defaultLB ≤ d ∧ d ≤ defaultUB ∧
      alphaBetaTableToEpochLiteralProse (dateToAlphaBeta d).1 (dateToAlphaBeta d).2 ≠
        dateToEpoch d := by decide

/-- Counterexample to the `DIM_48` table replacement at the February 2100 boundary of the default
range `[|1900, 3, 1|, |2100, 2, 28|]` (`main.tex:641, 645`): both `|2100, 1, 29|` and its true
1-month successor `|2100, 2, 28|` lie within `[defaultLB, defaultUB]`, yet `α = 1199` (Feb 2100)
has `dim48 (1199 % 48) = 29 ≠ 28 = dimAlpha 1199` because 2100 is a non-leap century year. -/
theorem alphaBetaTable_feb2100_counterexample :
    let d : Date := ⟨⟨2100, 2, 28⟩, by decide⟩
    let α := (dateToAlphaBeta d).1
    defaultLB ≤ d ∧ d ≤ defaultUB ∧
      dim48 ⟨(α % 48).toNat, by decide⟩ ≠ dimAlpha α := by decide

end Papers.arxiv_2605_25180
