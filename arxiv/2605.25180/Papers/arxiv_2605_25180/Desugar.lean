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

public import Papers.arxiv_2605_25180.Syntax
import Mathlib.Tactic.Tauto

/-!
# Equisatisfiable Desugaring from Full `DateSAT` to `DateSAT#`

This module formalizes the syntactic desugaring described in Section 4.6 (`main.tex:651`) from
the full `DateSAT` input language (`Constraint α`) to the restricted core language `DateSAT#`
(`SharpConstraint (α ⊕ ℕ)`):

* General date constructors `Date(e₁, e₂, e₃)` are lifted to fresh `Date` variables `Sum.inr k`
  constrained by `x.year() == e₁ ∧ x.month() == e₂ ∧ x.day() == e₃`.
* The six relational operators `<`, `≤`, `>`, `≥`, `=`, `≠` are rewritten into `<`, `=`, and
  boolean connectives.
* `desugarConstraint_wellFormed` and `desugarConstraint_equisat` prove that every desugared
  constraint is well-formed (Definition 5) and equisatisfiable with the original `DateSAT`
  constraint.
-/

public section

namespace Papers.arxiv_2605_25180

/-! ## Equisatisfiable Desugaring from Full `DateSAT` to `DateSAT#` (`main.tex:651`) -/

private structure DesugarState (α : Type*) where
  nextFresh : ℕ
  side : SharpConstraint (α ⊕ ℕ)

private def desugarCmpInt {α : Type*} (op : CmpOp) (e₁ e₂ : SharpIntExpr (α ⊕ ℕ)) :
    SharpConstraint (α ⊕ ℕ) :=
  match op with
  | .lt => .cmpInt .lt e₁ e₂
  | .le => .or (.cmpInt .lt e₁ e₂) (.cmpInt .eq e₁ e₂)
  | .gt => .cmpInt .lt e₂ e₁
  | .ge => .or (.cmpInt .lt e₂ e₁) (.cmpInt .eq e₁ e₂)
  | .eq => .cmpInt .eq e₁ e₂
  | .ne => .not (.cmpInt .eq e₁ e₂)

private def desugarCmpDate {α : Type*} (op : CmpOp) (d₁ d₂ : SharpDateExpr (α ⊕ ℕ)) :
    SharpConstraint (α ⊕ ℕ) :=
  match op with
  | .lt => .cmpDate .lt d₁ d₂
  | .le => .or (.cmpDate .lt d₁ d₂) (.cmpDate .eq d₁ d₂)
  | .gt => .cmpDate .lt d₂ d₁
  | .ge => .or (.cmpDate .lt d₂ d₁) (.cmpDate .eq d₁ d₂)
  | .eq => .cmpDate .eq d₁ d₂
  | .ne => .not (.cmpDate .eq d₁ d₂)

private lemma eval_desugarCmpInt {α : Type*} (E : Env (α ⊕ ℕ)) (op : CmpOp)
    (e₁ e₂ : SharpIntExpr (α ⊕ ℕ)) :
    evalSharpConstraint E (desugarCmpInt op e₁ e₂) =
      op.eval (evalSharpInt E e₁) (evalSharpInt E e₂) := by
  cases op with
  | lt | gt | eq =>
    simp [desugarCmpInt]
  | le =>
    simp only [desugarCmpInt, evalSharpConstraint_or, evalSharpConstraint_cmpInt,
      SharpCmpOp.eval_lt, SharpCmpOp.eval_eq, CmpOp.eval_le]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  | ge =>
    simp only [desugarCmpInt, evalSharpConstraint_or, evalSharpConstraint_cmpInt,
      SharpCmpOp.eval_lt, SharpCmpOp.eval_eq, CmpOp.eval_ge]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  | ne =>
    simp [desugarCmpInt]

private lemma eval_desugarCmpDate {α : Type*} (E : Env (α ⊕ ℕ)) (op : CmpOp)
    (d₁ d₂ : SharpDateExpr (α ⊕ ℕ)) :
    evalSharpConstraint E (desugarCmpDate op d₁ d₂) =
      op.eval (evalSharpDate E d₁) (evalSharpDate E d₂) := by
  cases op with
  | lt | gt | eq =>
    simp [desugarCmpDate]
  | le =>
    simp only [desugarCmpDate, evalSharpConstraint_or, evalSharpConstraint_cmpDate,
      SharpCmpOp.eval_lt, SharpCmpOp.eval_eq, CmpOp.eval_le]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_iff_lt_or_eq.symm
  | ge =>
    simp only [desugarCmpDate, evalSharpConstraint_or, evalSharpConstraint_cmpDate,
      SharpCmpOp.eval_lt, SharpCmpOp.eval_eq, CmpOp.eval_ge]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [eq_comm (a := evalSharpDate E d₁)]
    exact le_iff_lt_or_eq.symm
  | ne =>
    simp [desugarCmpDate]

mutual

private def desugarDate {α : Type*} (st : DesugarState α) :
    DateExpr α → SharpDateExpr (α ⊕ ℕ) × DesugarState α
  | .var x => (.var (.inl x), st)
  | .mkDate y m d =>
      let (sy, st1) := desugarInt st y
      let (sm, st2) := desugarInt st1 m
      let (sd, st3) := desugarInt st2 d
      let k := st3.nextFresh
      let v : SharpDateExpr (α ⊕ ℕ) := .var (.inr k)
      let eqY : SharpConstraint (α ⊕ ℕ) := .cmpInt .eq (.field v .year) sy
      let eqM : SharpConstraint (α ⊕ ℕ) := .cmpInt .eq (.field v .month) sm
      let eqD : SharpConstraint (α ⊕ ℕ) := .cmpInt .eq (.field v .day) sd
      (v, ⟨k + 1, .and st3.side (.and eqY (.and eqM eqD))⟩)
  | .addPeriod d p =>
      let (sd, st1) := desugarDate st d
      (.addPeriod sd p, st1)
  | .subPeriod d p =>
      let (sd, st1) := desugarDate st d
      (.subPeriod sd p, st1)

private def desugarInt {α : Type*} (st : DesugarState α) :
    IntExpr α → SharpIntExpr (α ⊕ ℕ) × DesugarState α
  | .lit n => (.lit n, st)
  | .var x => (.var (.inl x), st)
  | .add e₁ e₂ =>
      let (s₁, st1) := desugarInt st e₁
      let (s₂, st2) := desugarInt st1 e₂
      (.add s₁ s₂, st2)
  | .sub e₁ e₂ =>
      let (s₁, st1) := desugarInt st e₁
      let (s₂, st2) := desugarInt st1 e₂
      (.sub s₁ s₂, st2)
  | .neg e =>
      let (s, st1) := desugarInt st e
      (.neg s, st1)
  | .mulLeft k e =>
      let (s, st1) := desugarInt st e
      (.mulLeft k s, st1)
  | .mulRight e k =>
      let (s, st1) := desugarInt st e
      (.mulRight s k, st1)
  | .field d f =>
      let (sd, st1) := desugarDate st d
      (.field sd f, st1)

end

private def desugarConstrAux {α : Type*} (st : DesugarState α) :
    Constraint α → SharpConstraint (α ⊕ ℕ) × DesugarState α
  | .tt => (.tt, st)
  | .ff => (.ff, st)
  | .var x => (.var (.inl x), st)
  | .not c =>
      let (sc, st1) := desugarConstrAux st c
      (.not sc, st1)
  | .and c₁ c₂ =>
      let (s₁, st1) := desugarConstrAux st c₁
      let (s₂, st2) := desugarConstrAux st1 c₂
      (.and s₁ s₂, st2)
  | .or c₁ c₂ =>
      let (s₁, st1) := desugarConstrAux st c₁
      let (s₂, st2) := desugarConstrAux st1 c₂
      (.or s₁ s₂, st2)
  | .imp c₁ c₂ =>
      let (s₁, st1) := desugarConstrAux st c₁
      let (s₂, st2) := desugarConstrAux st1 c₂
      (.imp s₁ s₂, st2)
  | .beq c₁ c₂ =>
      let (s₁, st1) := desugarConstrAux st c₁
      let (s₂, st2) := desugarConstrAux st1 c₂
      (.beq s₁ s₂, st2)
  | .bne c₁ c₂ =>
      let (s₁, st1) := desugarConstrAux st c₁
      let (s₂, st2) := desugarConstrAux st1 c₂
      (.bne s₁ s₂, st2)
  | .cmpInt op e₁ e₂ =>
      let (s₁, st1) := desugarInt st e₁
      let (s₂, st2) := desugarInt st1 e₂
      (desugarCmpInt op s₁ s₂, st2)
  | .cmpDate op d₁ d₂ =>
      let (s₁, st1) := desugarDate st d₁
      let (s₂, st2) := desugarDate st1 d₂
      (desugarCmpDate op s₁ s₂, st2)

/-- Desugar a full `DateSAT` constraint into a well-formed `DateSAT#` constraint by introducing
fresh `Date` variables for `Date(e₁, e₂, e₃)` constructors and rewriting comparisons to `<` and `=`
(`main.tex:651`). -/
def desugarConstraint {α : Type*} (C : Constraint α) : SharpConstraint (α ⊕ ℕ) :=
  let (body, st) := desugarConstrAux ⟨0, .tt⟩ C
  .and st.side body

/-! ### Correctness of Desugaring -/

private def NoLitDate {α : Type*} : SharpDateExpr α → Prop
  | .var _ => True
  | .lit _ _ _ => False
  | .addPeriod d _ => NoLitDate d
  | .subPeriod d _ => NoLitDate d

private def NoLitInt {α : Type*} : SharpIntExpr α → Prop
  | .lit _ => True
  | .var _ => True
  | .add e₁ e₂ => NoLitInt e₁ ∧ NoLitInt e₂
  | .sub e₁ e₂ => NoLitInt e₁ ∧ NoLitInt e₂
  | .neg e => NoLitInt e
  | .mulLeft _ e => NoLitInt e
  | .mulRight e _ => NoLitInt e
  | .field d _ => NoLitDate d

private def NoLitConstraint {α : Type*} : SharpConstraint α → Prop
  | .tt => True
  | .ff => True
  | .var _ => True
  | .not c => NoLitConstraint c
  | .and c₁ c₂ => NoLitConstraint c₁ ∧ NoLitConstraint c₂
  | .or c₁ c₂ => NoLitConstraint c₁ ∧ NoLitConstraint c₂
  | .imp c₁ c₂ => NoLitConstraint c₁ ∧ NoLitConstraint c₂
  | .beq c₁ c₂ => NoLitConstraint c₁ ∧ NoLitConstraint c₂
  | .bne c₁ c₂ => NoLitConstraint c₁ ∧ NoLitConstraint c₂
  | .cmpInt _ e₁ e₂ => NoLitInt e₁ ∧ NoLitInt e₂
  | .cmpDate _ d₁ d₂ => NoLitDate d₁ ∧ NoLitDate d₂

private lemma wellFormed_of_noLitDate {α : Type*} {d : SharpDateExpr α} (h : NoLitDate d) :
    d.WellFormed := by
  induction d with
  | var _ => trivial
  | lit _ _ _ => exact h.elim
  | addPeriod _ _ ih => exact ih h
  | subPeriod _ _ ih => exact ih h

private lemma wellFormed_of_noLitInt {α : Type*} {e : SharpIntExpr α} (h : NoLitInt e) :
    e.WellFormed := by
  induction e with
  | lit _ => trivial
  | var _ => trivial
  | add _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sub _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | neg _ ih => exact ih h
  | mulLeft _ _ ih => exact ih h
  | mulRight _ _ ih => exact ih h
  | field _ _ => exact wellFormed_of_noLitDate h

private lemma wellFormed_of_noLitConstraint {α : Type*} {c : SharpConstraint α}
    (h : NoLitConstraint c) : c.WellFormed := by
  induction c with
  | tt | ff | var _ => trivial
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | beq _ _ ih₁ ih₂ | bne _ _ ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | cmpInt _ _ _ => exact ⟨wellFormed_of_noLitInt h.1, wellFormed_of_noLitInt h.2⟩
  | cmpDate _ _ _ => exact ⟨wellFormed_of_noLitDate h.1, wellFormed_of_noLitDate h.2⟩

private lemma noLit_desugarCmpInt {α : Type*} {op : CmpOp} {e₁ e₂ : SharpIntExpr (α ⊕ ℕ)}
    (h₁ : NoLitInt e₁) (h₂ : NoLitInt e₂) : NoLitConstraint (desugarCmpInt op e₁ e₂) := by
  cases op <;> simp [desugarCmpInt, NoLitConstraint, h₁, h₂]

private lemma noLit_desugarCmpDate {α : Type*} {op : CmpOp} {d₁ d₂ : SharpDateExpr (α ⊕ ℕ)}
    (h₁ : NoLitDate d₁) (h₂ : NoLitDate d₂) : NoLitConstraint (desugarCmpDate op d₁ d₂) := by
  cases op <;> simp [desugarCmpDate, NoLitConstraint, h₁, h₂]

private def FreshBoundDate {α : Type*} (N : ℕ) (d : SharpDateExpr (α ⊕ ℕ)) : Prop :=
  ∀ k : ℕ, Sum.inr k ∈ d.dateVars → k < N

private def FreshBoundInt {α : Type*} (N : ℕ) (e : SharpIntExpr (α ⊕ ℕ)) : Prop :=
  (∀ k : ℕ, Sum.inr k ∉ e.intVars) ∧ (∀ k : ℕ, Sum.inr k ∈ e.dateVars → k < N)

private def FreshBoundConstr {α : Type*} (N : ℕ) (c : SharpConstraint (α ⊕ ℕ)) : Prop :=
  (∀ k : ℕ, Sum.inr k ∉ c.intVars) ∧
  (∀ k : ℕ, Sum.inr k ∉ c.boolVars) ∧
  (∀ k : ℕ, Sum.inr k ∈ c.dateVars → k < N)

private lemma FreshBoundDate.mono {α : Type*} {N M : ℕ} (hNM : N ≤ M)
    {d : SharpDateExpr (α ⊕ ℕ)} (h : FreshBoundDate N d) : FreshBoundDate M d :=
  fun k hk ↦ lt_of_lt_of_le (h k hk) hNM

private lemma FreshBoundInt.mono {α : Type*} {N M : ℕ} (hNM : N ≤ M)
    {e : SharpIntExpr (α ⊕ ℕ)} (h : FreshBoundInt N e) : FreshBoundInt M e :=
  ⟨h.1, fun k hk ↦ lt_of_lt_of_le (h.2 k hk) hNM⟩

private lemma FreshBoundConstr.mono {α : Type*} {N M : ℕ} (hNM : N ≤ M)
    {c : SharpConstraint (α ⊕ ℕ)} (h : FreshBoundConstr N c) : FreshBoundConstr M c :=
  ⟨h.1, h.2.1, fun k hk ↦ lt_of_lt_of_le (h.2.2 k hk) hNM⟩

private lemma evalSharpDate_congr_env {α : Type*} {E₁ E₂ : Env α} (d : SharpDateExpr α)
    (hd : ∀ z ∈ d.dateVars, E₁ z = E₂ z) :
    evalSharpDate E₁ d = evalSharpDate E₂ d := by
  induction d with
  | var x =>
    simp only [evalSharpDate_var]
    exact Env.getDate_congr (hd x (List.mem_singleton_self x))
  | lit _ _ _ => rfl
  | addPeriod _ _ ih => simp [ih hd]
  | subPeriod _ _ ih => simp [ih hd]

private lemma evalSharpInt_congr_env {α : Type*} {E₁ E₂ : Env α} (e : SharpIntExpr α)
    (hi : ∀ x ∈ e.intVars, E₁ x = E₂ x) (hd : ∀ z ∈ e.dateVars, E₁ z = E₂ z) :
    evalSharpInt E₁ e = evalSharpInt E₂ e := by
  induction e with
  | lit _ => rfl
  | var x =>
    simp only [evalSharpInt_var]
    exact Env.getInt_congr (hi x (List.mem_singleton_self x))
  | add e₁ e₂ ih₁ ih₂ =>
    simp at hi hd
    simp [ih₁ (fun x h ↦ hi x (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp at hi hd
    simp [ih₁ (fun x h ↦ hi x (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | neg e ih => simp [ih hi hd]
  | mulLeft k e ih => simp [ih hi hd]
  | mulRight e k ih => simp [ih hi hd]
  | field d f => simp [evalSharpDate_congr_env d hd]

private lemma evalSharpConstraint_congr_env {α : Type*} {E₁ E₂ : Env α} (c : SharpConstraint α)
    (hi : ∀ x ∈ c.intVars, E₁ x = E₂ x)
    (hb : ∀ y ∈ c.boolVars, E₁ y = E₂ y)
    (hd : ∀ z ∈ c.dateVars, E₁ z = E₂ z) :
    evalSharpConstraint E₁ c = evalSharpConstraint E₂ c := by
  induction c with
  | tt | ff => rfl
  | var y =>
    simp only [evalSharpConstraint_var]
    exact Env.getBool_congr (hb y (List.mem_singleton_self y))
  | not c ih => simp [ih hi hb hd]
  | and c₁ c₂ ih₁ ih₂ | or c₁ c₂ ih₁ ih₂ | imp c₁ c₂ ih₁ ih₂
  | beq c₁ c₂ ih₁ ih₂ | bne c₁ c₂ ih₁ ih₂ =>
    simp at hi hb hd
    simp [ih₁ (fun x h ↦ hi x (Or.inl h)) (fun y h ↦ hb y (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      ih₂ (fun x h ↦ hi x (Or.inr h)) (fun y h ↦ hb y (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | cmpInt op e₁ e₂ =>
    simp at hi hd
    simp [evalSharpInt_congr_env e₁ (fun x h ↦ hi x (Or.inl h)) (fun z h ↦ hd z (Or.inl h)),
      evalSharpInt_congr_env e₂ (fun x h ↦ hi x (Or.inr h)) (fun z h ↦ hd z (Or.inr h))]
  | cmpDate op d₁ d₂ =>
    simp at hd
    simp [evalSharpDate_congr_env d₁ (fun z h ↦ hd z (Or.inl h)),
      evalSharpDate_congr_env d₂ (fun z h ↦ hd z (Or.inr h))]

private def DesugarDateSound {α : Type*} (st : DesugarState α) (d : DateExpr α)
    (res : SharpDateExpr (α ⊕ ℕ) × DesugarState α) : Prop :=
  let (sd, st') := res
  st.nextFresh ≤ st'.nextFresh ∧
  NoLitDate sd ∧
  (NoLitConstraint st.side → NoLitConstraint st'.side) ∧
  FreshBoundDate st'.nextFresh sd ∧
  (FreshBoundConstr st.nextFresh st.side → FreshBoundConstr st'.nextFresh st'.side) ∧
  (∀ E' : Env (α ⊕ ℕ),
      st'.side.Closed E' → evalSharpConstraint E' st'.side = true →
      (∀ z ∈ sd.dateVars, ∃ r, E' z = some (.date r) ∧ ValidDate r) →
      st.side.Closed E' ∧ evalSharpConstraint E' st.side = true ∧
      evalDateExprOpt (E' ∘ Sum.inl) d = some (evalSharpDate E' sd)) ∧
  (∀ (E' : Env (α ⊕ ℕ)) (dv : Date),
      FreshBoundConstr st.nextFresh st.side →
      st.side.Closed E' → evalSharpConstraint E' st.side = true →
      evalDateExprOpt (E' ∘ Sum.inl) d = some dv →
      ∃ E'' : Env (α ⊕ ℕ),
        (∀ x : α, E'' (.inl x) = E' (.inl x)) ∧
        (∀ k : ℕ, k < st.nextFresh → E'' (.inr k) = E' (.inr k)) ∧
        st'.side.Closed E'' ∧ evalSharpConstraint E'' st'.side = true ∧
        (∀ z ∈ sd.dateVars, ∃ r, E'' z = some (.date r) ∧ ValidDate r) ∧
        evalSharpDate E'' sd = dv)

private def DesugarIntSound {α : Type*} (st : DesugarState α) (e : IntExpr α)
    (res : SharpIntExpr (α ⊕ ℕ) × DesugarState α) : Prop :=
  let (se, st') := res
  st.nextFresh ≤ st'.nextFresh ∧
  NoLitInt se ∧
  (NoLitConstraint st.side → NoLitConstraint st'.side) ∧
  FreshBoundInt st'.nextFresh se ∧
  (FreshBoundConstr st.nextFresh st.side → FreshBoundConstr st'.nextFresh st'.side) ∧
  (∀ E' : Env (α ⊕ ℕ),
      st'.side.Closed E' → evalSharpConstraint E' st'.side = true →
      (∀ x ∈ se.intVars, ∃ n, E' x = some (.int n)) →
      (∀ z ∈ se.dateVars, ∃ r, E' z = some (.date r) ∧ ValidDate r) →
      st.side.Closed E' ∧ evalSharpConstraint E' st.side = true ∧
      evalIntExprOpt (E' ∘ Sum.inl) e = some (evalSharpInt E' se)) ∧
  (∀ (E' : Env (α ⊕ ℕ)) (nv : ℤ),
      FreshBoundConstr st.nextFresh st.side →
      st.side.Closed E' → evalSharpConstraint E' st.side = true →
      evalIntExprOpt (E' ∘ Sum.inl) e = some nv →
      ∃ E'' : Env (α ⊕ ℕ),
        (∀ x : α, E'' (.inl x) = E' (.inl x)) ∧
        (∀ k : ℕ, k < st.nextFresh → E'' (.inr k) = E' (.inr k)) ∧
        st'.side.Closed E'' ∧ evalSharpConstraint E'' st'.side = true ∧
        (∀ x ∈ se.intVars, ∃ n, E'' x = some (.int n)) ∧
        (∀ z ∈ se.dateVars, ∃ r, E'' z = some (.date r) ∧ ValidDate r) ∧
        evalSharpInt E'' se = nv)

private lemma closed_and_iff {α : Type*} {E : Env α} {c₁ c₂ : SharpConstraint α} :
    (SharpConstraint.and c₁ c₂).Closed E ↔ c₁.Closed E ∧ c₂.Closed E := by
  rw [SharpConstraint.closed_iff, SharpConstraint.closed_iff, SharpConstraint.closed_iff,
    SharpConstraint.wellFormed_and_iff]
  simp only [SharpConstraint.intVars_and, SharpConstraint.boolVars_and,
    SharpConstraint.dateVars_and, List.mem_append]
  constructor
  · rintro ⟨⟨w₁, w₂⟩, hi, hb, hd⟩
    exact ⟨⟨w₁, fun x h ↦ hi x (Or.inl h), fun y h ↦ hb y (Or.inl h), fun z h ↦ hd z (Or.inl h)⟩,
      ⟨w₂, fun x h ↦ hi x (Or.inr h), fun y h ↦ hb y (Or.inr h), fun z h ↦ hd z (Or.inr h)⟩⟩
  · rintro ⟨⟨w₁, hi₁, hb₁, hd₁⟩, ⟨w₂, hi₂, hb₂, hd₂⟩⟩
    exact ⟨⟨w₁, w₂⟩, fun x h ↦ h.elim (hi₁ x) (hi₂ x),
      fun y h ↦ h.elim (hb₁ y) (hb₂ y), fun z h ↦ h.elim (hd₁ z) (hd₂ z)⟩

private lemma closed_congr_fresh {α : Type*} {N : ℕ} {E₁ E₂ : Env (α ⊕ ℕ)}
    {c : SharpConstraint (α ⊕ ℕ)} (hfb : FreshBoundConstr N c)
    (hinl : ∀ x : α, E₂ (.inl x) = E₁ (.inl x))
    (hinr : ∀ k : ℕ, k < N → E₂ (.inr k) = E₁ (.inr k)) :
    (c.Closed E₁ → c.Closed E₂) ∧ (evalSharpConstraint E₂ c = evalSharpConstraint E₁ c) := by
  have heqI : ∀ x ∈ c.intVars, E₂ x = E₁ x := by
    intro x hx
    cases x with
    | inl a => exact hinl a
    | inr k => exact (hfb.1 k hx).elim
  have heqB : ∀ y ∈ c.boolVars, E₂ y = E₁ y := by
    intro y hy
    cases y with
    | inl a => exact hinl a
    | inr k => exact (hfb.2.1 k hy).elim
  have heqD : ∀ z ∈ c.dateVars, E₂ z = E₁ z := by
    intro z hz
    cases z with
    | inl a => exact hinl a
    | inr k => exact hinr k (hfb.2.2 k hz)
  constructor
  · intro hc
    refine ⟨hc.1, ?_, ?_, ?_⟩
    · intro x hx; rw [heqI x hx]; exact hc.2.1 x hx
    · intro y hy; rw [heqB y hy]; exact hc.2.2.1 y hy
    · intro z hz; rw [heqD z hz]; exact hc.2.2.2 z hz
  · exact evalSharpConstraint_congr_env c heqI heqB heqD

private lemma env_agree_dateVars {α : Type*} {N : ℕ} {E₁ E₂ : Env (α ⊕ ℕ)}
    {d : SharpDateExpr (α ⊕ ℕ)} (hfb : FreshBoundDate N d)
    (hinl : ∀ x : α, E₂ (.inl x) = E₁ (.inl x))
    (hinr : ∀ k : ℕ, k < N → E₂ (.inr k) = E₁ (.inr k)) :
    ∀ z ∈ d.dateVars, E₂ z = E₁ z := by
  intro z hz
  cases z with
  | inl a => exact hinl a
  | inr k => exact hinr k (hfb k hz)

private lemma env_agree_intVars {α : Type*} {N : ℕ} {E₁ E₂ : Env (α ⊕ ℕ)}
    {e : SharpIntExpr (α ⊕ ℕ)} (hfb : FreshBoundInt N e)
    (hinl : ∀ x : α, E₂ (.inl x) = E₁ (.inl x))
    (hinr : ∀ k : ℕ, k < N → E₂ (.inr k) = E₁ (.inr k)) :
    (∀ x ∈ e.intVars, E₂ x = E₁ x) ∧ (∀ z ∈ e.dateVars, E₂ z = E₁ z) := by
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · cases x with
    | inl a => exact hinl a
    | inr k => exact (hfb.1 k hx).elim
  · cases z with
    | inl a => exact hinl a
    | inr k => exact hinr k (hfb.2 k hz)

mutual

private lemma desugarDate_sound {α : Type*} (st : DesugarState α) (d : DateExpr α) :
    DesugarDateSound st d (desugarDate st d) := by
  cases d with
  | var x =>
    refine ⟨le_rfl, trivial, id, fun k hk ↦ by simp at hk, id, ?_, ?_⟩
    · intro E' hcl hval hdv
      refine ⟨hcl, hval, ?_⟩
      obtain ⟨r, hr, hvr⟩ := hdv (.inl x) (List.mem_singleton_self _)
      simp [hr, hvr, Env.getDate_of_eq hr hvr]
    · intro E' dv _ hcl hval hev
      refine ⟨E', fun _ ↦ rfl, fun _ _ ↦ rfl, hcl, hval, ?_, ?_⟩
      · simp only [evalDateExprOpt_var, Function.comp_apply] at hev
        cases hEx : E' (.inl x) with
        | none => simp [hEx] at hev
        | some v =>
          cases v with
          | int _ => simp [hEx] at hev
          | bool _ => simp [hEx] at hev
          | date r =>
            simp only [hEx] at hev
            by_cases hvr : ValidDate r
            · intro z hz
              simp only [SharpDateExpr.dateVars_var, List.mem_singleton] at hz
              subst hz
              exact ⟨r, hEx, hvr⟩
            · simp [hvr] at hev
      · simp only [evalDateExprOpt_var, Function.comp_apply] at hev
        cases hEx : E' (.inl x) with
        | none => simp [hEx] at hev
        | some v =>
          cases v with
          | int _ => simp [hEx] at hev
          | bool _ => simp [hEx] at hev
          | date r =>
            simp only [hEx] at hev
            by_cases hvr : ValidDate r
            · simp only [dite_eq_left hvr, Option.some.injEq] at hev
              subst hev
              simp [Env.getDate_of_eq hEx hvr]
            · simp [hvr] at hev
  | mkDate y m d =>
    have ihy := desugarInt_sound st y
    rcases hy_eq : desugarInt st y with ⟨sy, st1⟩
    rw [hy_eq] at ihy
    have ihm := desugarInt_sound st1 m
    rcases hm_eq : desugarInt st1 m with ⟨sm, st2⟩
    rw [hm_eq] at ihm
    have ihd := desugarInt_sound st2 d
    rcases hd_eq : desugarInt st2 d with ⟨sd, st3⟩
    rw [hd_eq] at ihd
    obtain ⟨h1_le, h1_nl, h1_snl, h1_fb, h1_sfb, h1_fwd, h1_bwd⟩ := ihy
    obtain ⟨h2_le, h2_nl, h2_snl, h2_fb, h2_sfb, h2_fwd, h2_bwd⟩ := ihm
    obtain ⟨h3_le, h3_nl, h3_snl, h3_fb, h3_sfb, h3_fwd, h3_bwd⟩ := ihd
    simp only [desugarDate, hy_eq, hm_eq, hd_eq, DesugarDateSound]
    refine ⟨by omega, trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro hst
      exact ⟨h3_snl (h2_snl (h1_snl hst)), ⟨trivial, h1_nl⟩, ⟨trivial, h2_nl⟩, ⟨trivial, h3_nl⟩⟩
    · intro k hk
      simp at hk
      omega
    · intro hfb
      have h3s := h3_sfb (h2_sfb (h1_sfb hfb))
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        simp only [SharpConstraint.intVars_and, SharpConstraint.intVars_cmpInt,
          SharpIntExpr.intVars_field, List.nil_append, List.mem_append] at hk
        rcases hk with hk | hk | hk | hk
        · exact h3s.1 k hk
        · exact h1_fb.1 k hk
        · exact h2_fb.1 k hk
        · exact h3_fb.1 k hk
      · intro k hk
        simp only [SharpConstraint.boolVars_and, SharpConstraint.boolVars_cmpInt,
          List.append_nil] at hk
        exact h3s.2.1 k hk
      · intro k hk
        simp only [SharpConstraint.dateVars_and, SharpConstraint.dateVars_cmpInt,
          SharpIntExpr.dateVars_field, SharpDateExpr.dateVars_var, List.singleton_append,
          List.mem_append, List.mem_cons, Sum.inr.injEq, or_assoc] at hk
        rcases hk with hk | rfl | hk | rfl | hk | rfl | hk
        · exact lt_of_lt_of_le (h3s.2.2 k hk) (Nat.le_succ _)
        · omega
        · exact lt_of_lt_of_le (h1_fb.2 k hk) (by omega)
        · omega
        · exact lt_of_lt_of_le (h2_fb.2 k hk) (by omega)
        · omega
        · exact lt_of_lt_of_le (h3_fb.2 k hk) (by omega)
    · intro E' hcl hval _
      rw [closed_and_iff, closed_and_iff, closed_and_iff] at hcl
      simp only [evalSharpConstraint_and, evalSharpConstraint_cmpInt, SharpCmpOp.eval_eq,
        Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hcl3, hclY, hclM, hclD⟩ := hcl
      obtain ⟨hval3, hvalY, hvalM, hvalD⟩ := hval
      have hd_res := h3_fwd E' hcl3 hval3
        (fun x hx ↦ hclD.2.1 x (by simp [hx]))
        (fun z hz ↦ hclD.2.2.2 z (by simp [hz]))
      have hm_res := h2_fwd E' hd_res.1 hd_res.2.1
        (fun x hx ↦ hclM.2.1 x (by simp [hx]))
        (fun z hz ↦ hclM.2.2.2 z (by simp [hz]))
      have hy_res := h1_fwd E' hm_res.1 hm_res.2.1
        (fun x hx ↦ hclY.2.1 x (by simp [hx]))
        (fun z hz ↦ hclY.2.2.2 z (by simp [hz]))
      refine ⟨hy_res.1, hy_res.2.1, ?_⟩
      simp only [evalDateExprOpt_mkDate, bind, Option.bind, hy_res.2.2, hm_res.2.2, hd_res.2.2]
      let dv := E'.getDate (.inr st3.nextFresh)
      have hye : evalSharpInt E' sy = dv.year := by
        simpa [dv]
          using hvalY.symm
      have hme : evalSharpInt E' sm = dv.month := by
        simpa [dv]
          using hvalM.symm
      have hde : evalSharpInt E' sd = dv.day := by
        simpa [dv]
          using hvalD.symm
      rw [hye, hme, hde]
      have hraw : (⟨dv.year, dv.month, dv.day⟩ : RawDate) = dv.toRaw := by
        cases dv with | mk r _ => cases r; rfl
      rw [hraw, dite_eq_left dv.valid]
      rfl
    · intro E' dv hfb hcl hval hev
      simp only [evalDateExprOpt_mkDate, bind, Option.bind] at hev
      cases hyo : evalIntExprOpt (E' ∘ Sum.inl) y with
      | none => simp [hyo] at hev
      | some yv =>
        simp only [hyo] at hev
        cases hmo : evalIntExprOpt (E' ∘ Sum.inl) m with
        | none => simp [hmo] at hev
        | some mv =>
          simp only [hmo] at hev
          cases hdo : evalIntExprOpt (E' ∘ Sum.inl) d with
          | none => simp [hdo] at hev
          | some dvInt =>
            simp only [hdo] at hev
            by_cases hvd : ValidDate ⟨yv, mv, dvInt⟩
            · simp only [dite_eq_left hvd, Option.some.injEq] at hev
              subst hev
              obtain ⟨E1, hE1_l, hE1_r, hE1_cl, hE1_v, hE1_iv, hE1_dv, hE1_ev⟩ :=
                h1_bwd E' yv hfb hcl hval hyo
              have hE1_comp : E1 ∘ Sum.inl = E' ∘ Sum.inl := funext hE1_l
              rw [← hE1_comp] at hmo hdo
              obtain ⟨E2, hE2_l, hE2_r, hE2_cl, hE2_v, hE2_iv, hE2_dv, hE2_ev⟩ :=
                h2_bwd E1 mv (h1_sfb hfb) hE1_cl hE1_v hmo
              have hE2_comp : E2 ∘ Sum.inl = E1 ∘ Sum.inl := funext hE2_l
              rw [← hE2_comp] at hdo
              obtain ⟨E3, hE3_l, hE3_r, hE3_cl, hE3_v, hE3_iv, hE3_dv, hE3_ev⟩ :=
                h3_bwd E2 dvInt (h2_sfb (h1_sfb hfb)) hE2_cl hE2_v hdo
              let E4 : Env (α ⊕ ℕ) := fun w ↦
                match w with
                | .inl a => E3 (.inl a)
                | .inr k => if k = st3.nextFresh then some (.date ⟨yv, mv, dvInt⟩) else E3 (.inr k)
              have hE4_l : ∀ a : α, E4 (.inl a) = E3 (.inl a) := fun _ ↦ rfl
              have hE4_r : ∀ k : ℕ, k < st3.nextFresh → E4 (.inr k) = E3 (.inr k) := by
                intro k hk; simp [E4, show k ≠ st3.nextFresh by omega]
              have hfb3 := h3_sfb (h2_sfb (h1_sfb hfb))
              have hE4_3 := closed_congr_fresh hfb3 hE4_l hE4_r
              have hE4_y_ag := env_agree_intVars (h1_fb.mono (by omega))
                (fun a ↦ (hE4_l a).trans ((hE3_l a).trans (hE2_l a)))
                (fun k hk ↦ (hE4_r k (by omega)).trans
                  ((hE3_r k (by omega)).trans (hE2_r k hk)))
              have hE4_m_ag := env_agree_intVars (h2_fb.mono (by omega))
                (fun a ↦ (hE4_l a).trans (hE3_l a))
                (fun k hk ↦ (hE4_r k (by omega)).trans (hE3_r k hk))
              have hE4_d_ag := env_agree_intVars h3_fb hE4_l hE4_r
              have hE4_k : E4 (.inr st3.nextFresh) = some (.date ⟨yv, mv, dvInt⟩) := by
                simp [E4]
              have hE4_getk : E4.getDate (.inr st3.nextFresh) = ⟨⟨yv, mv, dvInt⟩, hvd⟩ := by
                exact Env.getDate_of_eq hE4_k hvd
              refine ⟨E4, fun a ↦ by rw [hE4_l, hE3_l, hE2_l, hE1_l],
                fun k hk ↦ by rw [hE4_r k (by omega), hE3_r k (by omega), hE2_r k (by omega),
                  hE1_r k hk],
                ?_, ?_, ?_, ?_⟩
              · rw [closed_and_iff, closed_and_iff, closed_and_iff]
                refine ⟨hE4_3.1 hE3_cl, ?_, ?_, ?_⟩
                · refine ⟨⟨trivial, wellFormed_of_noLitInt h1_nl⟩, ?_, ?_, ?_⟩
                  · intro x hx
                    simp only [SharpConstraint.intVars_cmpInt, SharpIntExpr.intVars_field,
                      List.nil_append] at hx
                    rw [hE4_y_ag.1 x hx]; exact hE1_iv x hx
                  · intro y hy; simp at hy
                  · intro z hz
                    simp only [SharpConstraint.dateVars_cmpInt, SharpIntExpr.dateVars_field,
                      SharpDateExpr.dateVars_var, List.singleton_append, List.mem_cons] at hz
                    rcases hz with rfl | hz
                    · exact ⟨⟨yv, mv, dvInt⟩, hE4_k, hvd⟩
                    · rw [hE4_y_ag.2 z hz]; exact hE1_dv z hz
                · refine ⟨⟨trivial, wellFormed_of_noLitInt h2_nl⟩, ?_, ?_, ?_⟩
                  · intro x hx
                    simp only [SharpConstraint.intVars_cmpInt, SharpIntExpr.intVars_field,
                      List.nil_append] at hx
                    rw [hE4_m_ag.1 x hx]; exact hE2_iv x hx
                  · intro y hy; simp at hy
                  · intro z hz
                    simp only [SharpConstraint.dateVars_cmpInt, SharpIntExpr.dateVars_field,
                      SharpDateExpr.dateVars_var, List.singleton_append, List.mem_cons] at hz
                    rcases hz with rfl | hz
                    · exact ⟨⟨yv, mv, dvInt⟩, hE4_k, hvd⟩
                    · rw [hE4_m_ag.2 z hz]; exact hE2_dv z hz
                · refine ⟨⟨trivial, wellFormed_of_noLitInt h3_nl⟩, ?_, ?_, ?_⟩
                  · intro x hx
                    simp only [SharpConstraint.intVars_cmpInt, SharpIntExpr.intVars_field,
                      List.nil_append] at hx
                    rw [hE4_d_ag.1 x hx]; exact hE3_iv x hx
                  · intro y hy; simp at hy
                  · intro z hz
                    simp only [SharpConstraint.dateVars_cmpInt, SharpIntExpr.dateVars_field,
                      SharpDateExpr.dateVars_var, List.singleton_append, List.mem_cons] at hz
                    rcases hz with rfl | hz
                    · exact ⟨⟨yv, mv, dvInt⟩, hE4_k, hvd⟩
                    · rw [hE4_d_ag.2 z hz]; exact hE3_dv z hz
              · simp only [evalSharpConstraint_and, evalSharpConstraint_cmpInt, SharpCmpOp.eval_eq,
                  Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨by rw [hE4_3.2]; exact hE3_v, ?_, ?_, ?_⟩
                · simp only [evalSharpInt_field, evalSharpDate_var, hE4_getk,
                    DateField.ofDate_year, Date.year_eq]
                  rw [evalSharpInt_congr_env sy hE4_y_ag.1 hE4_y_ag.2, hE1_ev]
                · simp only [evalSharpInt_field, evalSharpDate_var, hE4_getk,
                    DateField.ofDate_month, Date.month_eq]
                  rw [evalSharpInt_congr_env sm hE4_m_ag.1 hE4_m_ag.2, hE2_ev]
                · simp only [evalSharpInt_field, evalSharpDate_var, hE4_getk,
                    DateField.ofDate_day, Date.day_eq]
                  rw [evalSharpInt_congr_env sd hE4_d_ag.1 hE4_d_ag.2, hE3_ev]
              · intro z hz
                simp only [SharpDateExpr.dateVars_var, List.mem_singleton] at hz
                subst hz
                exact ⟨⟨yv, mv, dvInt⟩, hE4_k, hvd⟩
              · simpa using hE4_getk
            · simp [hvd] at hev
  | addPeriod d p =>
    have ih := desugarDate_sound st d
    rcases heq : desugarDate st d with ⟨sd, st1⟩
    rw [heq] at ih
    obtain ⟨hle, hnl, hsnl, hfb, hsfb, hfwd, hbwd⟩ := ih
    simp only [desugarDate, heq, DesugarDateSound]
    refine ⟨hle, hnl, hsnl, hfb, hsfb, ?_, ?_⟩
    · intro E' hcl hval hdv
      obtain ⟨h1, h2, h3⟩ := hfwd E' hcl hval hdv
      refine ⟨h1, h2, ?_⟩
      simp [h3]
    · intro E' dv hstfb hcl hval hev
      simp only [evalDateExprOpt_addPeriod, Option.map_eq_some_iff] at hev
      obtain ⟨dv0, hdv0, rfl⟩ := hev
      obtain ⟨E'', hl, hr, hcl', hval', hdv', hev'⟩ := hbwd E' dv0 hstfb hcl hval hdv0
      exact ⟨E'', hl, hr, hcl', hval', hdv', by simp [hev']⟩
  | subPeriod d p =>
    have ih := desugarDate_sound st d
    rcases heq : desugarDate st d with ⟨sd, st1⟩
    rw [heq] at ih
    obtain ⟨hle, hnl, hsnl, hfb, hsfb, hfwd, hbwd⟩ := ih
    simp only [desugarDate, heq, DesugarDateSound]
    refine ⟨hle, hnl, hsnl, hfb, hsfb, ?_, ?_⟩
    · intro E' hcl hval hdv
      obtain ⟨h1, h2, h3⟩ := hfwd E' hcl hval hdv
      refine ⟨h1, h2, ?_⟩
      simp [h3]
    · intro E' dv hstfb hcl hval hev
      simp only [evalDateExprOpt_subPeriod, Option.map_eq_some_iff] at hev
      obtain ⟨dv0, hdv0, rfl⟩ := hev
      obtain ⟨E'', hl, hr, hcl', hval', hdv', hev'⟩ := hbwd E' dv0 hstfb hcl hval hdv0
      exact ⟨E'', hl, hr, hcl', hval', hdv', by simp [hev']⟩

private lemma desugarInt_sound {α : Type*} (st : DesugarState α) (e : IntExpr α) :
    DesugarIntSound st e (desugarInt st e) := by
  cases e with
  | lit n =>
    refine ⟨le_rfl, trivial, id, ⟨fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h⟩, id, ?_, ?_⟩
    · intro E' hcl hval _ _
      exact ⟨hcl, hval, rfl⟩
    · intro E' nv _ hcl hval hev
      simp only [evalIntExprOpt_lit, Option.some.injEq] at hev
      subst hev
      exact ⟨E', fun _ ↦ rfl, fun _ _ ↦ rfl, hcl, hval,
        fun _ h ↦ by simp at h,
        fun _ h ↦ by simp at h, rfl⟩
  | var x =>
    refine ⟨le_rfl, trivial, id, ⟨fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h⟩, id, ?_, ?_⟩
    · intro E' hcl hval hiv _
      obtain ⟨n, hn⟩ := hiv (.inl x) (List.mem_singleton_self _)
      exact ⟨hcl, hval, by simp [hn, Env.getInt_of_eq hn]⟩
    · intro E' nv _ hcl hval hev
      simp only [evalIntExprOpt_var, Function.comp_apply] at hev
      cases hEx : E' (.inl x) with
      | none => simp [hEx] at hev
      | some v =>
        cases v with
        | int n =>
          simp only [hEx, Option.some.injEq] at hev
          subst hev
          refine ⟨E', fun _ ↦ rfl, fun _ _ ↦ rfl, hcl, hval, ?_,
            fun _ h ↦ by simp at h,
            by simp [Env.getInt_of_eq hEx]⟩
          intro y hy
          simp only [SharpIntExpr.intVars_var, List.mem_singleton] at hy
          subst hy
          exact ⟨n, hEx⟩
        | bool _ => simp [hEx] at hev
        | date _ => simp [hEx] at hev
  | add e₁ e₂ =>
    have ih₁ := desugarInt_sound st e₁
    rcases h₁ : desugarInt st e₁ with ⟨s₁, st1⟩
    rw [h₁] at ih₁
    have ih₂ := desugarInt_sound st1 e₂
    rcases h₂ : desugarInt st1 e₂ with ⟨s₂, st2⟩
    rw [h₂] at ih₂
    obtain ⟨l1, nl1, snl1, fb1, sfb1, fwd1, bwd1⟩ := ih₁
    obtain ⟨l2, nl2, snl2, fb2, sfb2, fwd2, bwd2⟩ := ih₂
    simp only [desugarInt, h₁, h₂, DesugarIntSound]
    refine ⟨l1.trans l2, ⟨nl1, nl2⟩, fun h ↦ snl2 (snl1 h), ?_, fun h ↦ sfb2 (sfb1 h), ?_, ?_⟩
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · simp only [SharpIntExpr.intVars_add, List.mem_append] at hk
        exact hk.elim (fb1.1 k) (fb2.1 k)
      · simp only [SharpIntExpr.dateVars_add, List.mem_append] at hk
        rcases hk with hk | hk
        · exact lt_of_lt_of_le (fb1.2 k hk) l2
        · exact fb2.2 k hk
    · intro E' hcl hval hiv hdv
      simp only [SharpIntExpr.intVars_add, SharpIntExpr.dateVars_add, List.mem_append] at hiv hdv
      have r2 := fwd2 E' hcl hval (fun x h ↦ hiv x (Or.inr h)) (fun z h ↦ hdv z (Or.inr h))
      have r1 := fwd1 E' r2.1 r2.2.1 (fun x h ↦ hiv x (Or.inl h)) (fun z h ↦ hdv z (Or.inl h))
      exact ⟨r1.1, r1.2.1, by simp [r1.2.2, r2.2.2]⟩
    · intro E' nv hfb hcl hval hev
      simp only [evalIntExprOpt_add, bind, Option.bind] at hev
      cases h1o : evalIntExprOpt (E' ∘ Sum.inl) e₁ with
      | none => simp [h1o] at hev
      | some v₁ =>
        simp only [h1o] at hev
        cases h2o : evalIntExprOpt (E' ∘ Sum.inl) e₂ with
        | none => simp [h2o] at hev
        | some v₂ =>
          simp only [h2o, Option.some.injEq] at hev
          subst hev
          obtain ⟨E1, h1l, h1r, h1cl, h1v, h1i, h1d, h1e⟩ := bwd1 E' v₁ hfb hcl hval h1o
          have h1c : E1 ∘ Sum.inl = E' ∘ Sum.inl := funext h1l
          rw [← h1c] at h2o
          obtain ⟨E2, h2l, h2r, h2cl, h2v, h2i, h2d, h2e⟩ := bwd2 E1 v₂ (sfb1 hfb) h1cl h1v h2o
          have hag := env_agree_intVars fb1 h2l h2r
          refine ⟨E2, fun a ↦ (h2l a).trans (h1l a), fun k hk ↦ (h2r k (by omega)).trans (h1r k hk),
            h2cl, h2v, ?_, ?_, ?_⟩
          · intro x hx
            simp only [SharpIntExpr.intVars_add, List.mem_append] at hx
            rcases hx with hx | hx
            · rw [hag.1 x hx]; exact h1i x hx
            · exact h2i x hx
          · intro z hz
            simp only [SharpIntExpr.dateVars_add, List.mem_append] at hz
            rcases hz with hz | hz
            · rw [hag.2 z hz]; exact h1d z hz
            · exact h2d z hz
          · simp [evalSharpInt_congr_env s₁ hag.1 hag.2, h1e, h2e]
  | sub e₁ e₂ =>
    have ih₁ := desugarInt_sound st e₁
    rcases h₁ : desugarInt st e₁ with ⟨s₁, st1⟩
    rw [h₁] at ih₁
    have ih₂ := desugarInt_sound st1 e₂
    rcases h₂ : desugarInt st1 e₂ with ⟨s₂, st2⟩
    rw [h₂] at ih₂
    obtain ⟨l1, nl1, snl1, fb1, sfb1, fwd1, bwd1⟩ := ih₁
    obtain ⟨l2, nl2, snl2, fb2, sfb2, fwd2, bwd2⟩ := ih₂
    simp only [desugarInt, h₁, h₂, DesugarIntSound]
    refine ⟨l1.trans l2, ⟨nl1, nl2⟩, fun h ↦ snl2 (snl1 h), ?_, fun h ↦ sfb2 (sfb1 h), ?_, ?_⟩
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · simp only [SharpIntExpr.intVars_sub, List.mem_append] at hk
        exact hk.elim (fb1.1 k) (fb2.1 k)
      · simp only [SharpIntExpr.dateVars_sub, List.mem_append] at hk
        rcases hk with hk | hk
        · exact lt_of_lt_of_le (fb1.2 k hk) l2
        · exact fb2.2 k hk
    · intro E' hcl hval hiv hdv
      simp only [SharpIntExpr.intVars_sub, SharpIntExpr.dateVars_sub, List.mem_append] at hiv hdv
      have r2 := fwd2 E' hcl hval (fun x h ↦ hiv x (Or.inr h)) (fun z h ↦ hdv z (Or.inr h))
      have r1 := fwd1 E' r2.1 r2.2.1 (fun x h ↦ hiv x (Or.inl h)) (fun z h ↦ hdv z (Or.inl h))
      exact ⟨r1.1, r1.2.1, by simp [r1.2.2, r2.2.2]⟩
    · intro E' nv hfb hcl hval hev
      simp only [evalIntExprOpt_sub, bind, Option.bind] at hev
      cases h1o : evalIntExprOpt (E' ∘ Sum.inl) e₁ with
      | none => simp [h1o] at hev
      | some v₁ =>
        simp only [h1o] at hev
        cases h2o : evalIntExprOpt (E' ∘ Sum.inl) e₂ with
        | none => simp [h2o] at hev
        | some v₂ =>
          simp only [h2o, Option.some.injEq] at hev
          subst hev
          obtain ⟨E1, h1l, h1r, h1cl, h1v, h1i, h1d, h1e⟩ := bwd1 E' v₁ hfb hcl hval h1o
          have h1c : E1 ∘ Sum.inl = E' ∘ Sum.inl := funext h1l
          rw [← h1c] at h2o
          obtain ⟨E2, h2l, h2r, h2cl, h2v, h2i, h2d, h2e⟩ := bwd2 E1 v₂ (sfb1 hfb) h1cl h1v h2o
          have hag := env_agree_intVars fb1 h2l h2r
          refine ⟨E2, fun a ↦ (h2l a).trans (h1l a), fun k hk ↦ (h2r k (by omega)).trans (h1r k hk),
            h2cl, h2v, ?_, ?_, ?_⟩
          · intro x hx
            simp only [SharpIntExpr.intVars_sub, List.mem_append] at hx
            rcases hx with hx | hx
            · rw [hag.1 x hx]; exact h1i x hx
            · exact h2i x hx
          · intro z hz
            simp only [SharpIntExpr.dateVars_sub, List.mem_append] at hz
            rcases hz with hz | hz
            · rw [hag.2 z hz]; exact h1d z hz
            · exact h2d z hz
          · simp [evalSharpInt_congr_env s₁ hag.1 hag.2, h1e, h2e]
  | neg e =>
    have ih := desugarInt_sound st e
    rcases heq : desugarInt st e with ⟨se, st1⟩
    rw [heq] at ih
    obtain ⟨hle, hnl, hsnl, hfb, hsfb, hfwd, hbwd⟩ := ih
    simp only [desugarInt, heq, DesugarIntSound]
    refine ⟨hle, hnl, hsnl, hfb, hsfb, ?_, ?_⟩
    · intro E' hcl hval hiv hdv
      obtain ⟨h1, h2, h3⟩ := hfwd E' hcl hval hiv hdv
      exact ⟨h1, h2, by simp [h3]⟩
    · intro E' nv hstfb hcl hval hev
      simp only [evalIntExprOpt_neg, Option.map_eq_some_iff] at hev
      obtain ⟨v0, hv0, rfl⟩ := hev
      obtain ⟨E'', hl, hr, hcl', hval', hiv', hdv', hev'⟩ := hbwd E' v0 hstfb hcl hval hv0
      exact ⟨E'', hl, hr, hcl', hval', hiv', hdv', by simp [hev']⟩
  | mulLeft k e =>
    have ih := desugarInt_sound st e
    rcases heq : desugarInt st e with ⟨se, st1⟩
    rw [heq] at ih
    obtain ⟨hle, hnl, hsnl, hfb, hsfb, hfwd, hbwd⟩ := ih
    simp only [desugarInt, heq, DesugarIntSound]
    refine ⟨hle, hnl, hsnl, hfb, hsfb, ?_, ?_⟩
    · intro E' hcl hval hiv hdv
      obtain ⟨h1, h2, h3⟩ := hfwd E' hcl hval hiv hdv
      exact ⟨h1, h2, by simp [h3]⟩
    · intro E' nv hstfb hcl hval hev
      simp only [evalIntExprOpt_mulLeft, Option.map_eq_some_iff] at hev
      obtain ⟨v0, hv0, rfl⟩ := hev
      obtain ⟨E'', hl, hr, hcl', hval', hiv', hdv', hev'⟩ := hbwd E' v0 hstfb hcl hval hv0
      exact ⟨E'', hl, hr, hcl', hval', hiv', hdv', by simp [hev']⟩
  | mulRight e k =>
    have ih := desugarInt_sound st e
    rcases heq : desugarInt st e with ⟨se, st1⟩
    rw [heq] at ih
    obtain ⟨hle, hnl, hsnl, hfb, hsfb, hfwd, hbwd⟩ := ih
    simp only [desugarInt, heq, DesugarIntSound]
    refine ⟨hle, hnl, hsnl, hfb, hsfb, ?_, ?_⟩
    · intro E' hcl hval hiv hdv
      obtain ⟨h1, h2, h3⟩ := hfwd E' hcl hval hiv hdv
      exact ⟨h1, h2, by simp [h3]⟩
    · intro E' nv hstfb hcl hval hev
      simp only [evalIntExprOpt_mulRight, Option.map_eq_some_iff] at hev
      obtain ⟨v0, hv0, rfl⟩ := hev
      obtain ⟨E'', hl, hr, hcl', hval', hiv', hdv', hev'⟩ := hbwd E' v0 hstfb hcl hval hv0
      exact ⟨E'', hl, hr, hcl', hval', hiv', hdv', by simp [hev']⟩
  | field d f =>
    have ih := desugarDate_sound st d
    rcases heq : desugarDate st d with ⟨sd, st1⟩
    rw [heq] at ih
    obtain ⟨hle, hnl, hsnl, hfb, hsfb, hfwd, hbwd⟩ := ih
    simp only [desugarInt, heq, DesugarIntSound]
    refine ⟨hle, hnl, hsnl, ⟨fun _ h ↦ by simp at h, hfb⟩, hsfb, ?_, ?_⟩
    · intro E' hcl hval _ hdv
      obtain ⟨h1, h2, h3⟩ := hfwd E' hcl hval hdv
      exact ⟨h1, h2, by simp [h3]⟩
    · intro E' nv hstfb hcl hval hev
      simp only [evalIntExprOpt_field, Option.map_eq_some_iff] at hev
      obtain ⟨dv, hdv, rfl⟩ := hev
      obtain ⟨E'', hl, hr, hcl', hval', hdv', hev'⟩ := hbwd E' dv hstfb hcl hval hdv
      exact ⟨E'', hl, hr, hcl', hval',
        fun _ h ↦ by simp at h, hdv', by simp [hev']⟩

end

private def DesugarConstrSound {α : Type*} (st : DesugarState α) (c : Constraint α)
    (res : SharpConstraint (α ⊕ ℕ) × DesugarState α) : Prop :=
  let (sc, st') := res
  st.nextFresh ≤ st'.nextFresh ∧
  NoLitConstraint sc ∧
  (NoLitConstraint st.side → NoLitConstraint st'.side) ∧
  FreshBoundConstr st'.nextFresh sc ∧
  (FreshBoundConstr st.nextFresh st.side → FreshBoundConstr st'.nextFresh st'.side) ∧
  (∀ E' : Env (α ⊕ ℕ),
      st'.side.Closed E' → evalSharpConstraint E' st'.side = true →
      sc.Closed E' →
      st.side.Closed E' ∧ evalSharpConstraint E' st.side = true ∧
      evalConstraintOpt (E' ∘ Sum.inl) c = some (evalSharpConstraint E' sc)) ∧
  (∀ (E' : Env (α ⊕ ℕ)) (bv : Bool),
      FreshBoundConstr st.nextFresh st.side →
      st.side.Closed E' → evalSharpConstraint E' st.side = true →
      evalConstraintOpt (E' ∘ Sum.inl) c = some bv →
      ∃ E'' : Env (α ⊕ ℕ),
        (∀ x : α, E'' (.inl x) = E' (.inl x)) ∧
        (∀ k : ℕ, k < st.nextFresh → E'' (.inr k) = E' (.inr k)) ∧
        st'.side.Closed E'' ∧ evalSharpConstraint E'' st'.side = true ∧
        sc.Closed E'' ∧ evalSharpConstraint E'' sc = bv)

private lemma desugarBinOp_sound {α : Type*} {st : DesugarState α}
    {c₁ c₂ : Constraint α} (ih₁ : DesugarConstrSound st c₁ (desugarConstrAux st c₁))
    (ih₂ : DesugarConstrSound (desugarConstrAux st c₁).2 c₂
      (desugarConstrAux (desugarConstrAux st c₁).2 c₂))
    (mkC : Constraint α → Constraint α → Constraint α)
    (mkS : SharpConstraint (α ⊕ ℕ) → SharpConstraint (α ⊕ ℕ) → SharpConstraint (α ⊕ ℕ))
    (op : Bool → Bool → Bool)
    (hmkC : ∀ E, evalConstraintOpt E (mkC c₁ c₂) =
      do let b₁ ← evalConstraintOpt E c₁; let b₂ ← evalConstraintOpt E c₂; some (op b₁ b₂))
    (hmkS_ev : ∀ E s₁ s₂, evalSharpConstraint E (mkS s₁ s₂) =
      op (evalSharpConstraint E s₁) (evalSharpConstraint E s₂))
    (hmkS_nl : ∀ s₁ s₂, NoLitConstraint (mkS s₁ s₂) ↔ NoLitConstraint s₁ ∧ NoLitConstraint s₂)
    (hmkS_iv : ∀ s₁ s₂, (mkS s₁ s₂).intVars = s₁.intVars ++ s₂.intVars)
    (hmkS_bv : ∀ s₁ s₂, (mkS s₁ s₂).boolVars = s₁.boolVars ++ s₂.boolVars)
    (hmkS_dv : ∀ s₁ s₂, (mkS s₁ s₂).dateVars = s₁.dateVars ++ s₂.dateVars)
    (hmkS_wf : ∀ s₁ s₂, (mkS s₁ s₂).WellFormed ↔ s₁.WellFormed ∧ s₂.WellFormed) :
    DesugarConstrSound st (mkC c₁ c₂)
      (mkS (desugarConstrAux st c₁).1 (desugarConstrAux (desugarConstrAux st c₁).2 c₂).1,
       (desugarConstrAux (desugarConstrAux st c₁).2 c₂).2) := by
  rcases h₁ : desugarConstrAux st c₁ with ⟨s₁, st1⟩
  rw [h₁] at ih₁ ih₂
  dsimp only at ih₂
  rcases h₂ : desugarConstrAux st1 c₂ with ⟨s₂, st2⟩
  rw [h₂] at ih₂
  obtain ⟨l1, nl1, snl1, fb1, sfb1, fwd1, bwd1⟩ := ih₁
  obtain ⟨l2, nl2, snl2, fb2, sfb2, fwd2, bwd2⟩ := ih₂
  dsimp only [DesugarConstrSound]
  have hcl_iff : ∀ E, (mkS s₁ s₂).Closed E ↔ s₁.Closed E ∧ s₂.Closed E := by
    intro E
    rw [SharpConstraint.closed_iff, SharpConstraint.closed_iff, SharpConstraint.closed_iff]
    rw [hmkS_wf, hmkS_iv, hmkS_bv, hmkS_dv]
    simp only [List.mem_append]
    constructor
    · rintro ⟨⟨w₁, w₂⟩, hi, hb, hd⟩
      exact ⟨⟨w₁, fun x h ↦ hi x (Or.inl h), fun y h ↦ hb y (Or.inl h), fun z h ↦ hd z (Or.inl h)⟩,
        ⟨w₂, fun x h ↦ hi x (Or.inr h), fun y h ↦ hb y (Or.inr h), fun z h ↦ hd z (Or.inr h)⟩⟩
    · rintro ⟨⟨w₁, hi₁, hb₁, hd₁⟩, ⟨w₂, hi₂, hb₂, hd₂⟩⟩
      exact ⟨⟨w₁, w₂⟩, fun x h ↦ h.elim (hi₁ x) (hi₂ x),
        fun y h ↦ h.elim (hb₁ y) (hb₂ y), fun z h ↦ h.elim (hd₁ z) (hd₂ z)⟩
  refine ⟨l1.trans l2, (hmkS_nl s₁ s₂).mpr ⟨nl1, nl2⟩, fun h ↦ snl2 (snl1 h), ?_,
    fun h ↦ sfb2 (sfb1 h), ?_, ?_⟩
  · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hmkS_iv, List.mem_append] at hk; exact hk.elim (fb1.1 k) (fb2.1 k)
    · rw [hmkS_bv, List.mem_append] at hk; exact hk.elim (fb1.2.1 k) (fb2.2.1 k)
    · rw [hmkS_dv, List.mem_append] at hk
      exact hk.elim (fun h ↦ lt_of_lt_of_le (fb1.2.2 k h) l2) (fb2.2.2 k)
  · intro E' hcl hval hsc
    obtain ⟨hcl1, hcl2⟩ := (hcl_iff E').mp hsc
    have r2 := fwd2 E' hcl hval hcl2
    have r1 := fwd1 E' r2.1 r2.2.1 hcl1
    refine ⟨r1.1, r1.2.1, ?_⟩
    rw [hmkC, r1.2.2, r2.2.2, hmkS_ev]
    rfl
  · intro E' bv hfb hcl hval hev
    rw [hmkC] at hev
    simp only [bind, Option.bind] at hev
    cases h1o : evalConstraintOpt (E' ∘ Sum.inl) c₁ with
    | none => simp [h1o] at hev
    | some b₁ =>
      simp only [h1o] at hev
      cases h2o : evalConstraintOpt (E' ∘ Sum.inl) c₂ with
      | none => simp [h2o] at hev
      | some b₂ =>
        simp only [h2o, Option.some.injEq] at hev
        subst hev
        obtain ⟨E1, h1l, h1r, h1cl, h1v, h1sc, h1ev⟩ := bwd1 E' b₁ hfb hcl hval h1o
        have h1c : E1 ∘ Sum.inl = E' ∘ Sum.inl := funext h1l
        rw [← h1c] at h2o
        obtain ⟨E2, h2l, h2r, h2cl, h2v, h2sc, h2ev⟩ := bwd2 E1 b₂ (sfb1 hfb) h1cl h1v h2o
        have h1ag := closed_congr_fresh fb1 h2l h2r
        refine ⟨E2, fun a ↦ (h2l a).trans (h1l a), fun k hk ↦ (h2r k (by omega)).trans (h1r k hk),
          h2cl, h2v, (hcl_iff E2).mpr ⟨h1ag.1 h1sc, h2sc⟩, ?_⟩
        rw [hmkS_ev, h1ag.2, h1ev, h2ev]

private lemma desugarConstrAux_sound {α : Type*} (st : DesugarState α) (c : Constraint α) :
    DesugarConstrSound st c (desugarConstrAux st c) := by
  induction c generalizing st with
  | tt =>
    refine ⟨le_rfl, trivial, id, ⟨fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h⟩, id, ?_, ?_⟩
    · intro E' hcl hval _; exact ⟨hcl, hval, rfl⟩
    · intro E' bv _ hcl hval hev
      simp only [evalConstraintOpt_tt, Option.some.injEq] at hev
      subst hev
      exact ⟨E', fun _ ↦ rfl, fun _ _ ↦ rfl, hcl, hval,
        ⟨trivial, fun _ h ↦ by simp at h,
          fun _ h ↦ by simp at h,
          fun _ h ↦ by simp at h⟩, rfl⟩
  | ff =>
    refine ⟨le_rfl, trivial, id, ⟨fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h⟩, id, ?_, ?_⟩
    · intro E' hcl hval _; exact ⟨hcl, hval, rfl⟩
    · intro E' bv _ hcl hval hev
      simp only [evalConstraintOpt_ff, Option.some.injEq] at hev
      subst hev
      exact ⟨E', fun _ ↦ rfl, fun _ _ ↦ rfl, hcl, hval,
        ⟨trivial, fun _ h ↦ by simp at h,
          fun _ h ↦ by simp at h,
          fun _ h ↦ by simp at h⟩, rfl⟩
  | var x =>
    refine ⟨le_rfl, trivial, id, ⟨fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h⟩, id, ?_, ?_⟩
    · intro E' hcl hval hsc
      obtain ⟨b, hb⟩ := hsc.2.2.1 (.inl x) (List.mem_singleton_self _)
      exact ⟨hcl, hval, by simp [hb, Env.getBool_of_eq hb]⟩
    · intro E' bv _ hcl hval hev
      simp only [evalConstraintOpt_var, Function.comp_apply] at hev
      cases hEx : E' (.inl x) with
      | none => simp [hEx] at hev
      | some v =>
        cases v with
        | bool b =>
          simp only [hEx, Option.some.injEq] at hev
          subst hev
          refine ⟨E', fun _ ↦ rfl, fun _ _ ↦ rfl, hcl, hval,
            ⟨trivial, fun _ h ↦ by simp at h, ?_,
              fun _ h ↦ by simp at h⟩,
            by simp [Env.getBool_of_eq hEx]⟩
          intro y hy
          simp only [SharpConstraint.boolVars_var, List.mem_singleton] at hy
          subst hy
          exact ⟨b, hEx⟩
        | int _ => simp [hEx] at hev
        | date _ => simp [hEx] at hev
  | not c ih =>
    have ih' := ih st
    rcases heq : desugarConstrAux st c with ⟨sc, st1⟩
    rw [heq] at ih'
    obtain ⟨hle, hnl, hsnl, hfb, hsfb, hfwd, hbwd⟩ := ih'
    simp only [desugarConstrAux, heq, DesugarConstrSound]
    refine ⟨hle, hnl, hsnl, hfb, hsfb, ?_, ?_⟩
    · intro E' hcl hval hsc
      obtain ⟨h1, h2, h3⟩ := hfwd E' hcl hval hsc
      exact ⟨h1, h2, by simp [h3]⟩
    · intro E' bv hstfb hcl hval hev
      simp only [evalConstraintOpt_not, Option.map_eq_some_iff] at hev
      obtain ⟨b0, hb0, rfl⟩ := hev
      obtain ⟨E'', hl, hr, hcl', hval', hsc', hev'⟩ := hbwd E' b0 hstfb hcl hval hb0
      exact ⟨E'', hl, hr, hcl', hval', hsc', by simp [hev']⟩
  | and c₁ c₂ ih₁ ih₂ =>
    exact desugarBinOp_sound (ih₁ st) (ih₂ _) Constraint.and SharpConstraint.and (· && ·)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
  | or c₁ c₂ ih₁ ih₂ =>
    exact desugarBinOp_sound (ih₁ st) (ih₂ _) Constraint.or SharpConstraint.or (· || ·)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
  | imp c₁ c₂ ih₁ ih₂ =>
    exact desugarBinOp_sound (ih₁ st) (ih₂ _) Constraint.imp SharpConstraint.imp (fun a b ↦ !a || b)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
  | beq c₁ c₂ ih₁ ih₂ =>
    exact desugarBinOp_sound (ih₁ st) (ih₂ _) Constraint.beq SharpConstraint.beq (· == ·)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
  | bne c₁ c₂ ih₁ ih₂ =>
    exact desugarBinOp_sound (ih₁ st) (ih₂ _) Constraint.bne SharpConstraint.bne (· != ·)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
  | cmpInt op e₁ e₂ =>
    have ih₁ := desugarInt_sound st e₁
    rcases h₁ : desugarInt st e₁ with ⟨s₁, st1⟩
    rw [h₁] at ih₁
    have ih₂ := desugarInt_sound st1 e₂
    rcases h₂ : desugarInt st1 e₂ with ⟨s₂, st2⟩
    rw [h₂] at ih₂
    obtain ⟨l1, nl1, snl1, fb1, sfb1, fwd1, bwd1⟩ := ih₁
    obtain ⟨l2, nl2, snl2, fb2, sfb2, fwd2, bwd2⟩ := ih₂
    simp only [desugarConstrAux, h₁, h₂, DesugarConstrSound]
    have hvars : (∀ x, x ∈ (desugarCmpInt op s₁ s₂).intVars ↔ x ∈ s₁.intVars ∨ x ∈ s₂.intVars) ∧
        (desugarCmpInt op s₁ s₂).boolVars = [] ∧
        (∀ z, z ∈ (desugarCmpInt op s₁ s₂).dateVars ↔ z ∈ s₁.dateVars ∨ z ∈ s₂.dateVars) := by
      refine ⟨fun x ↦ ?_, ?_, fun z ↦ ?_⟩
      · cases op <;> simp [desugarCmpInt] <;> tauto
      · cases op <;> rfl
      · cases op <;> simp [desugarCmpInt] <;> tauto
    refine ⟨l1.trans l2, noLit_desugarCmpInt nl1 nl2, fun h ↦ snl2 (snl1 h), ?_,
      fun h ↦ sfb2 (sfb1 h), ?_, ?_⟩
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · exact ((hvars.1 _).mp hk).elim (fb1.1 k) (fb2.1 k)
      · rw [hvars.2.1] at hk; cases hk
      · rcases (hvars.2.2 _).mp hk with hk | hk
        · exact lt_of_lt_of_le (fb1.2 k hk) l2
        · exact fb2.2 k hk
    · intro E' hcl hval hsc
      have r2 := fwd2 E' hcl hval
        (fun x h ↦ hsc.2.1 x ((hvars.1 x).mpr (Or.inr h)))
        (fun z h ↦ hsc.2.2.2 z ((hvars.2.2 z).mpr (Or.inr h)))
      have r1 := fwd1 E' r2.1 r2.2.1
        (fun x h ↦ hsc.2.1 x ((hvars.1 x).mpr (Or.inl h)))
        (fun z h ↦ hsc.2.2.2 z ((hvars.2.2 z).mpr (Or.inl h)))
      refine ⟨r1.1, r1.2.1, ?_⟩
      simp only [evalConstraintOpt_cmpInt, bind, Option.bind, r1.2.2, r2.2.2, eval_desugarCmpInt]
    · intro E' bv hfb hcl hval hev
      simp only [evalConstraintOpt_cmpInt, bind, Option.bind] at hev
      cases h1o : evalIntExprOpt (E' ∘ Sum.inl) e₁ with
      | none => simp [h1o] at hev
      | some v₁ =>
        simp only [h1o] at hev
        cases h2o : evalIntExprOpt (E' ∘ Sum.inl) e₂ with
        | none => simp [h2o] at hev
        | some v₂ =>
          simp only [h2o, Option.some.injEq] at hev
          subst hev
          obtain ⟨E1, h1l, h1r, h1cl, h1v, h1i, h1d, h1e⟩ := bwd1 E' v₁ hfb hcl hval h1o
          have h1c : E1 ∘ Sum.inl = E' ∘ Sum.inl := funext h1l
          rw [← h1c] at h2o
          obtain ⟨E2, h2l, h2r, h2cl, h2v, h2i, h2d, h2e⟩ := bwd2 E1 v₂ (sfb1 hfb) h1cl h1v h2o
          have hag := env_agree_intVars fb1 h2l h2r
          refine ⟨E2, fun a ↦ (h2l a).trans (h1l a), fun k hk ↦ (h2r k (by omega)).trans (h1r k hk),
            h2cl, h2v, ?_, ?_⟩
          · refine ⟨wellFormed_of_noLitConstraint (noLit_desugarCmpInt nl1 nl2), ?_, ?_, ?_⟩
            · intro x hx
              rcases (hvars.1 x).mp hx with hx | hx
              · rw [hag.1 x hx]; exact h1i x hx
              · exact h2i x hx
            · intro y hy; rw [hvars.2.1] at hy; cases hy
            · intro z hz
              rcases (hvars.2.2 z).mp hz with hz | hz
              · rw [hag.2 z hz]; exact h1d z hz
              · exact h2d z hz
          · rw [eval_desugarCmpInt, evalSharpInt_congr_env s₁ hag.1 hag.2, h1e, h2e]
  | cmpDate op d₁ d₂ =>
    have ih₁ := desugarDate_sound st d₁
    rcases h₁ : desugarDate st d₁ with ⟨s₁, st1⟩
    rw [h₁] at ih₁
    have ih₂ := desugarDate_sound st1 d₂
    rcases h₂ : desugarDate st1 d₂ with ⟨s₂, st2⟩
    rw [h₂] at ih₂
    obtain ⟨l1, nl1, snl1, fb1, sfb1, fwd1, bwd1⟩ := ih₁
    obtain ⟨l2, nl2, snl2, fb2, sfb2, fwd2, bwd2⟩ := ih₂
    simp only [desugarConstrAux, h₁, h₂, DesugarConstrSound]
    have hvars : (desugarCmpDate op s₁ s₂).intVars = [] ∧
        (desugarCmpDate op s₁ s₂).boolVars = [] ∧
        (∀ z, z ∈ (desugarCmpDate op s₁ s₂).dateVars ↔ z ∈ s₁.dateVars ∨ z ∈ s₂.dateVars) := by
      refine ⟨?_, ?_, fun z ↦ ?_⟩
      · cases op <;> rfl
      · cases op <;> rfl
      · cases op <;> simp [desugarCmpDate] <;> tauto
    refine ⟨l1.trans l2, noLit_desugarCmpDate nl1 nl2, fun h ↦ snl2 (snl1 h), ?_,
      fun h ↦ sfb2 (sfb1 h), ?_, ?_⟩
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [hvars.1] at hk; cases hk
      · rw [hvars.2.1] at hk; cases hk
      · rcases (hvars.2.2 _).mp hk with hk | hk
        · exact lt_of_lt_of_le (fb1 k hk) l2
        · exact fb2 k hk
    · intro E' hcl hval hsc
      have r2 := fwd2 E' hcl hval (fun z h ↦ hsc.2.2.2 z ((hvars.2.2 z).mpr (Or.inr h)))
      have r1 := fwd1 E' r2.1 r2.2.1 (fun z h ↦ hsc.2.2.2 z ((hvars.2.2 z).mpr (Or.inl h)))
      refine ⟨r1.1, r1.2.1, ?_⟩
      simp only [evalConstraintOpt_cmpDate, bind, Option.bind, r1.2.2, r2.2.2, eval_desugarCmpDate]
    · intro E' bv hfb hcl hval hev
      simp only [evalConstraintOpt_cmpDate, bind, Option.bind] at hev
      cases h1o : evalDateExprOpt (E' ∘ Sum.inl) d₁ with
      | none => simp [h1o] at hev
      | some v₁ =>
        simp only [h1o] at hev
        cases h2o : evalDateExprOpt (E' ∘ Sum.inl) d₂ with
        | none => simp [h2o] at hev
        | some v₂ =>
          simp only [h2o, Option.some.injEq] at hev
          subst hev
          obtain ⟨E1, h1l, h1r, h1cl, h1v, h1d, h1e⟩ := bwd1 E' v₁ hfb hcl hval h1o
          have h1c : E1 ∘ Sum.inl = E' ∘ Sum.inl := funext h1l
          rw [← h1c] at h2o
          obtain ⟨E2, h2l, h2r, h2cl, h2v, h2d, h2e⟩ := bwd2 E1 v₂ (sfb1 hfb) h1cl h1v h2o
          have hag := env_agree_dateVars fb1 h2l h2r
          refine ⟨E2, fun a ↦ (h2l a).trans (h1l a), fun k hk ↦ (h2r k (by omega)).trans (h1r k hk),
            h2cl, h2v, ?_, ?_⟩
          · refine ⟨wellFormed_of_noLitConstraint (noLit_desugarCmpDate nl1 nl2),
              fun x hx ↦ ?_, fun y hy ↦ ?_, fun z hz ↦ ?_⟩
            · rw [hvars.1] at hx; cases hx
            · rw [hvars.2.1] at hy; cases hy
            · rcases (hvars.2.2 z).mp hz with hz | hz
              · rw [hag z hz]; exact h1d z hz
              · exact h2d z hz
          · rw [eval_desugarCmpDate, evalSharpDate_congr_env s₁ hag, h1e, h2e]

/-- Every desugared `DateSAT` constraint is well-formed (contains no invalid date literals). -/
theorem desugarConstraint_wellFormed {α : Type*} (C : Constraint α) :
    (desugarConstraint C).WellFormed := by
  unfold desugarConstraint
  have h := desugarConstrAux_sound ⟨0, .tt⟩ C
  rcases heq : desugarConstrAux ⟨0, .tt⟩ C with ⟨body, st⟩
  rw [heq] at h
  exact ⟨wellFormed_of_noLitConstraint (h.2.2.1 trivial), wellFormed_of_noLitConstraint h.2.1⟩

/-- **Desugaring equisatisfiability** (`main.tex:651`):
A full `DateSAT` constraint `C` is satisfiable iff its desugared `DateSAT#` constraint
`desugarConstraint C` has a closing environment making `evalSharpConstraint` true. -/
theorem desugarConstraint_equisat {α : Type*} (C : Constraint α) :
    DateSAT.Satisfiable C ↔
      ∃ E' : Env (α ⊕ ℕ), (desugarConstraint C).Closed E' ∧
        evalSharpConstraint E' (desugarConstraint C) = true := by
  rw [DateSAT.satisfiable_iff]; unfold desugarConstraint
  have h := desugarConstrAux_sound ⟨0, .tt⟩ C
  rcases heq : desugarConstrAux ⟨0, .tt⟩ C with ⟨body, st⟩
  rw [heq] at h
  dsimp only
  obtain ⟨_, _, _, _, _, hfwd, hbwd⟩ := h
  constructor
  · rintro ⟨E, hE⟩
    let E0 : Env (α ⊕ ℕ) := fun w ↦ match w with | .inl a => E a | .inr _ => none
    have hfb0 : FreshBoundConstr 0 (SharpConstraint.tt : SharpConstraint (α ⊕ ℕ)) :=
      ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
    have hcl0 : (SharpConstraint.tt : SharpConstraint (α ⊕ ℕ)).Closed E0 :=
      ⟨trivial, (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
    obtain ⟨E', _, _, hclS, hvalS, hclB, hvalB⟩ := hbwd E0 true hfb0 hcl0 rfl hE
    exact ⟨E', closed_and_iff.mpr ⟨hclS, hclB⟩, by simp [hvalS, hvalB]⟩
  · rintro ⟨E', hcl, hval⟩
    rw [closed_and_iff] at hcl
    simp only [evalSharpConstraint_and, Bool.and_eq_true] at hval
    obtain ⟨_, _, hev⟩ := hfwd E' hcl.1 hval.1 hcl.2
    exact ⟨E' ∘ Sum.inl, by rw [hev, hval.2]⟩

private def VarsIn {α : Type*} (I B D : List α) (sc : SharpConstraint (α ⊕ ℕ)) : Prop :=
  (∀ x, Sum.inl x ∈ sc.intVars → x ∈ I) ∧
  (∀ k, Sum.inr k ∉ sc.intVars) ∧
  (∀ y, Sum.inl y ∈ sc.boolVars → y ∈ B) ∧
  (∀ k, Sum.inr k ∉ sc.boolVars) ∧
  (∀ z, Sum.inl z ∈ sc.dateVars → z ∈ D)

private lemma varsIn_and {α : Type*} {I B D : List α} {s₁ s₂ : SharpConstraint (α ⊕ ℕ)}
    (h₁ : VarsIn I B D s₁) (h₂ : VarsIn I B D s₂) : VarsIn I B D (.and s₁ s₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [SharpConstraint.intVars_and, List.mem_append] at hx
    exact hx.elim (h₁.1 x) (h₂.1 x)
  · intro k hk
    simp only [SharpConstraint.intVars_and, List.mem_append] at hk
    exact hk.elim (h₁.2.1 k) (h₂.2.1 k)
  · intro y hy
    simp only [SharpConstraint.boolVars_and, List.mem_append] at hy
    exact hy.elim (h₁.2.2.1 y) (h₂.2.2.1 y)
  · intro k hk
    simp only [SharpConstraint.boolVars_and, List.mem_append] at hk
    exact hk.elim (h₁.2.2.2.1 k) (h₂.2.2.2.1 k)
  · intro z hz
    simp only [SharpConstraint.dateVars_and, List.mem_append] at hz
    exact hz.elim (h₁.2.2.2.2 z) (h₂.2.2.2.2 z)

private lemma varsIn_desugarCmpInt {α : Type*} {I B D : List α} (op : CmpOp)
    {e₁ e₂ : SharpIntExpr (α ⊕ ℕ)}
    (h₁ : (∀ x, Sum.inl x ∈ e₁.intVars → x ∈ I) ∧ (∀ k, Sum.inr k ∉ e₁.intVars) ∧
      (∀ z, Sum.inl z ∈ e₁.dateVars → z ∈ D))
    (h₂ : (∀ x, Sum.inl x ∈ e₂.intVars → x ∈ I) ∧ (∀ k, Sum.inr k ∉ e₂.intVars) ∧
      (∀ z, Sum.inl z ∈ e₂.dateVars → z ∈ D)) :
    VarsIn I B D (desugarCmpInt op e₁ e₂) := by
  cases op with
  | lt | gt | eq | ne =>
    simp only [desugarCmpInt, VarsIn, SharpConstraint.intVars_cmpInt,
      SharpConstraint.boolVars_cmpInt, SharpConstraint.dateVars_cmpInt,
      SharpConstraint.intVars_not, SharpConstraint.boolVars_not, SharpConstraint.dateVars_not,
      List.mem_append, List.not_mem_nil, not_false_eq_true, false_implies, implies_true, true_and]
    refine ⟨fun x hx ↦ by first | exact hx.elim (h₁.1 x) (h₂.1 x) | exact hx.elim (h₂.1 x) (h₁.1 x),
      fun k hk ↦ by
        first | exact hk.elim (h₁.2.1 k) (h₂.2.1 k) | exact hk.elim (h₂.2.1 k) (h₁.2.1 k),
      fun z hz ↦ by
        first | exact hz.elim (h₁.2.2 z) (h₂.2.2 z) | exact hz.elim (h₂.2.2 z) (h₁.2.2 z)⟩
  | le =>
    simp only [desugarCmpInt, VarsIn, SharpConstraint.intVars_cmpInt,
      SharpConstraint.boolVars_cmpInt, SharpConstraint.dateVars_cmpInt, SharpConstraint.intVars_or,
      SharpConstraint.boolVars_or, SharpConstraint.dateVars_or, List.mem_append, List.not_mem_nil,
      or_self, not_false_eq_true, false_implies, implies_true, true_and]
    exact ⟨fun x hx ↦ hx.elim (h₁.1 x) (h₂.1 x), fun k hk ↦ hk.elim (h₁.2.1 k) (h₂.2.1 k),
      fun z hz ↦ hz.elim (h₁.2.2 z) (h₂.2.2 z)⟩
  | ge =>
    simp only [desugarCmpInt, VarsIn, SharpConstraint.intVars_cmpInt,
      SharpConstraint.boolVars_cmpInt, SharpConstraint.dateVars_cmpInt, SharpConstraint.intVars_or,
      SharpConstraint.boolVars_or, SharpConstraint.dateVars_or, List.mem_append, List.not_mem_nil,
      or_self, not_false_eq_true, false_implies, implies_true, true_and]
    exact ⟨fun x hx ↦ hx.elim (fun h ↦ h.elim (h₂.1 x) (h₁.1 x)) (fun h ↦ h.elim (h₁.1 x) (h₂.1 x)),
      fun k hk ↦ hk.elim (fun h ↦ h.elim (h₂.2.1 k) (h₁.2.1 k))
        (fun h ↦ h.elim (h₁.2.1 k) (h₂.2.1 k)),
      fun z hz ↦ hz.elim (fun h ↦ h.elim (h₂.2.2 z) (h₁.2.2 z))
        (fun h ↦ h.elim (h₁.2.2 z) (h₂.2.2 z))⟩

private lemma varsIn_desugarCmpDate {α : Type*} {I B D : List α} (op : CmpOp)
    {d₁ d₂ : SharpDateExpr (α ⊕ ℕ)}
    (h₁ : ∀ z, Sum.inl z ∈ d₁.dateVars → z ∈ D) (h₂ : ∀ z, Sum.inl z ∈ d₂.dateVars → z ∈ D) :
    VarsIn I B D (desugarCmpDate op d₁ d₂) := by
  cases op with
  | lt | gt | eq | ne =>
    simp only [desugarCmpDate, VarsIn, SharpConstraint.intVars_cmpDate,
      SharpConstraint.boolVars_cmpDate, SharpConstraint.dateVars_cmpDate,
      SharpConstraint.intVars_not, SharpConstraint.boolVars_not, SharpConstraint.dateVars_not,
      List.mem_append, List.not_mem_nil, not_false_eq_true, false_implies, implies_true, true_and]
    exact fun z hz ↦ by first | exact hz.elim (h₁ z) (h₂ z) | exact hz.elim (h₂ z) (h₁ z)
  | le | ge =>
    simp only [desugarCmpDate, VarsIn, SharpConstraint.intVars_cmpDate,
      SharpConstraint.boolVars_cmpDate, SharpConstraint.dateVars_cmpDate,
      SharpConstraint.intVars_or, SharpConstraint.boolVars_or, SharpConstraint.dateVars_or,
      List.mem_append, List.not_mem_nil, or_self, not_false_eq_true, false_implies, implies_true,
      true_and]
    exact fun z hz ↦ by
      first | exact hz.elim (h₁ z) (h₂ z)
            | exact hz.elim (fun h ↦ h.elim (h₂ z) (h₁ z)) (fun h ↦ h.elim (h₁ z) (h₂ z))

mutual

private lemma varsIn_desugarDate {α : Type*} {I B D : List α} (st : DesugarState α)
    (d : DateExpr α) (hst : VarsIn I B D st.side)
    (hi : ∀ x ∈ d.intVars, x ∈ I) (hd : ∀ z ∈ d.dateVars, z ∈ D) :
    VarsIn I B D (desugarDate st d).2.side ∧
      (∀ z, Sum.inl z ∈ (desugarDate st d).1.dateVars → z ∈ D) := by
  cases d with
  | var x =>
    refine ⟨hst, fun z hz ↦ ?_⟩
    simp only [desugarDate, SharpDateExpr.dateVars_var, List.mem_singleton, Sum.inl.injEq] at hz
    rw [hz]; exact hd x (List.mem_singleton_self x)
  | mkDate y m d =>
    simp only [DateExpr.intVars_mkDate, List.mem_append] at hi
    simp only [DateExpr.dateVars_mkDate, List.mem_append] at hd
    have hy := varsIn_desugarInt st y hst
      (fun x hx ↦ hi x (Or.inl (Or.inl hx))) (fun z hz ↦ hd z (Or.inl (Or.inl hz)))
    have hm := varsIn_desugarInt (desugarInt st y).2 m hy.1
      (fun x hx ↦ hi x (Or.inl (Or.inr hx))) (fun z hz ↦ hd z (Or.inl (Or.inr hz)))
    have hdd := varsIn_desugarInt (desugarInt (desugarInt st y).2 m).2 d hm.1
      (fun x hx ↦ hi x (Or.inr hx)) (fun z hz ↦ hd z (Or.inr hz))
    dsimp only [desugarDate]
    refine ⟨varsIn_and hdd.1 (varsIn_and ?_ (varsIn_and ?_ ?_)), fun _ h ↦ by simp at h⟩
    · exact varsIn_desugarCmpInt .eq ⟨by simp, by simp, by simp⟩ hy.2
    · exact varsIn_desugarCmpInt .eq ⟨by simp, by simp, by simp⟩ hm.2
    · exact varsIn_desugarCmpInt .eq ⟨by simp, by simp, by simp⟩ hdd.2
  | addPeriod d p | subPeriod d p =>
    exact varsIn_desugarDate st d hst hi hd

private lemma varsIn_desugarInt {α : Type*} {I B D : List α} (st : DesugarState α)
    (e : IntExpr α) (hst : VarsIn I B D st.side)
    (hi : ∀ x ∈ e.intVars, x ∈ I) (hd : ∀ z ∈ e.dateVars, z ∈ D) :
    VarsIn I B D (desugarInt st e).2.side ∧
      (∀ x, Sum.inl x ∈ (desugarInt st e).1.intVars → x ∈ I) ∧
      (∀ k, Sum.inr k ∉ (desugarInt st e).1.intVars) ∧
      (∀ z, Sum.inl z ∈ (desugarInt st e).1.dateVars → z ∈ D) := by
  cases e with
  | lit _ =>
    exact ⟨hst, fun _ h ↦ by simp [desugarInt] at h, fun _ h ↦ by simp [desugarInt] at h,
      fun _ h ↦ by simp [desugarInt] at h⟩
  | var x =>
    refine ⟨hst, fun y hy ↦ ?_, by simp [desugarInt], by simp [desugarInt]⟩
    simp only [desugarInt, SharpIntExpr.intVars_var, List.mem_singleton, Sum.inl.injEq] at hy
    rw [hy]; exact hi x (List.mem_singleton_self x)
  | add e₁ e₂ | sub e₁ e₂ =>
    simp only [IntExpr.intVars_add, IntExpr.intVars_sub, List.mem_append] at hi
    simp only [IntExpr.dateVars_add, IntExpr.dateVars_sub, List.mem_append] at hd
    have h₁ := varsIn_desugarInt st e₁ hst (fun x hx ↦ hi x (Or.inl hx))
      (fun z hz ↦ hd z (Or.inl hz))
    have h₂ := varsIn_desugarInt (desugarInt st e₁).2 e₂ h₁.1 (fun x hx ↦ hi x (Or.inr hx))
      (fun z hz ↦ hd z (Or.inr hz))
    refine ⟨h₂.1, fun x hx ↦ ?_, fun k hk ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [desugarInt, SharpIntExpr.intVars_add, SharpIntExpr.intVars_sub,
        List.mem_append] at hx
      exact hx.elim (h₁.2.1 x) (h₂.2.1 x)
    · simp only [desugarInt, SharpIntExpr.intVars_add, SharpIntExpr.intVars_sub,
        List.mem_append] at hk
      exact hk.elim (h₁.2.2.1 k) (h₂.2.2.1 k)
    · simp only [desugarInt, SharpIntExpr.dateVars_add, SharpIntExpr.dateVars_sub,
        List.mem_append] at hz
      exact hz.elim (h₁.2.2.2 z) (h₂.2.2.2 z)
  | neg e | mulLeft _ e | mulRight e _ =>
    exact varsIn_desugarInt st e hst hi hd
  | field d f =>
    have h₁ := varsIn_desugarDate st d hst hi hd
    exact ⟨h₁.1, by simp [desugarInt], by simp [desugarInt],
      fun z hz ↦ h₁.2 z (by simpa [desugarInt] using hz)⟩

end

private lemma varsIn_desugarConstrAux {α : Type*} {I B D : List α} (st : DesugarState α)
    (c : Constraint α) (hst : VarsIn I B D st.side)
    (hi : ∀ x ∈ c.intVars, x ∈ I) (hb : ∀ y ∈ c.boolVars, y ∈ B)
    (hd : ∀ z ∈ c.dateVars, z ∈ D) :
    VarsIn I B D (desugarConstrAux st c).2.side ∧
      VarsIn I B D (desugarConstrAux st c).1 := by
  induction c generalizing st with
  | tt | ff => exact ⟨hst, by simp [desugarConstrAux, VarsIn]⟩
  | var x =>
    refine ⟨hst, by simp [desugarConstrAux], by simp [desugarConstrAux], fun y hy ↦ ?_,
      by simp [desugarConstrAux], by simp [desugarConstrAux]⟩
    simp only [desugarConstrAux, SharpConstraint.boolVars_var, List.mem_singleton,
      Sum.inl.injEq] at hy
    rw [hy]; exact hb x (List.mem_singleton_self x)
  | not c ih =>
    have hc := ih st hst hi hb hd
    exact ⟨hc.1, hc.2⟩
  | and c₁ c₂ ih₁ ih₂ | or c₁ c₂ ih₁ ih₂ | imp c₁ c₂ ih₁ ih₂
  | beq c₁ c₂ ih₁ ih₂ | bne c₁ c₂ ih₁ ih₂ =>
    simp only [Constraint.intVars_and, Constraint.intVars_or, Constraint.intVars_imp,
      Constraint.intVars_beq, Constraint.intVars_bne, List.mem_append] at hi
    simp only [Constraint.boolVars_and, Constraint.boolVars_or, Constraint.boolVars_imp,
      Constraint.boolVars_beq, Constraint.boolVars_bne, List.mem_append] at hb
    simp only [Constraint.dateVars_and, Constraint.dateVars_or, Constraint.dateVars_imp,
      Constraint.dateVars_beq, Constraint.dateVars_bne, List.mem_append] at hd
    have h₁ := ih₁ st hst (fun x h ↦ hi x (Or.inl h)) (fun y h ↦ hb y (Or.inl h))
      (fun z h ↦ hd z (Or.inl h))
    have h₂ := ih₂ (desugarConstrAux st c₁).2 h₁.1 (fun x h ↦ hi x (Or.inr h))
      (fun y h ↦ hb y (Or.inr h)) (fun z h ↦ hd z (Or.inr h))
    refine ⟨h₂.1, ?_⟩
    exact ⟨fun x hx ↦ (List.mem_append.mp hx).elim (h₁.2.1 x) (h₂.2.1 x),
      fun k hk ↦ (List.mem_append.mp hk).elim (h₁.2.2.1 k) (h₂.2.2.1 k),
      fun y hy ↦ (List.mem_append.mp hy).elim (h₁.2.2.2.1 y) (h₂.2.2.2.1 y),
      fun k hk ↦ (List.mem_append.mp hk).elim (h₁.2.2.2.2.1 k) (h₂.2.2.2.2.1 k),
      fun z hz ↦ (List.mem_append.mp hz).elim (h₁.2.2.2.2.2 z) (h₂.2.2.2.2.2 z)⟩
  | cmpInt op e₁ e₂ =>
    simp only [Constraint.intVars_cmpInt, List.mem_append] at hi
    simp only [Constraint.dateVars_cmpInt, List.mem_append] at hd
    have h₁ := varsIn_desugarInt st e₁ hst (fun x h ↦ hi x (Or.inl h))
      (fun z h ↦ hd z (Or.inl h))
    have h₂ := varsIn_desugarInt (desugarInt st e₁).2 e₂ h₁.1 (fun x h ↦ hi x (Or.inr h))
      (fun z h ↦ hd z (Or.inr h))
    exact ⟨h₂.1, varsIn_desugarCmpInt op h₁.2 h₂.2⟩
  | cmpDate op d₁ d₂ =>
    simp only [Constraint.intVars_cmpDate, List.mem_append] at hi
    simp only [Constraint.dateVars_cmpDate, List.mem_append] at hd
    have h₁ := varsIn_desugarDate st d₁ hst (fun x h ↦ hi x (Or.inl h))
      (fun z h ↦ hd z (Or.inl h))
    have h₂ := varsIn_desugarDate (desugarDate st d₁).2 d₂ h₁.1 (fun x h ↦ hi x (Or.inr h))
      (fun z h ↦ hd z (Or.inr h))
    exact ⟨h₂.1, varsIn_desugarCmpDate op h₁.2 h₂.2⟩

/-- Desugaring preserves sort-consistency of variable identifiers. -/
theorem desugarConstraint_sortConsistent {α : Type*} (C : Constraint α)
    (hsort : C.SortConsistent) : (desugarConstraint C).SortConsistent := by
  have h0 : VarsIn C.intVars C.boolVars C.dateVars (SharpConstraint.tt : SharpConstraint (α ⊕ ℕ)) :=
    by simp [VarsIn]
  have h := varsIn_desugarConstrAux ⟨0, .tt⟩ C h0 (fun _ hx ↦ hx) (fun _ hy ↦ hy) (fun _ hz ↦ hz)
  have hall := varsIn_and h.1 h.2
  change VarsIn C.intVars C.boolVars C.dateVars (desugarConstraint C) at hall
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun y hy hz ↦ ?_⟩
  · cases x with
    | inl a => intro hb; exact (hsort.1 a (hall.1 a hx)).1 (hall.2.2.1 a hb)
    | inr k => exact (hall.2.1 k hx).elim
  · cases x with
    | inl a => intro hd; exact (hsort.1 a (hall.1 a hx)).2 (hall.2.2.2.2 a hd)
    | inr k => exact (hall.2.1 k hx).elim
  · cases y with
    | inl a => exact hsort.2 a (hall.2.2.1 a hy) (hall.2.2.2.2 a hz)
    | inr k => exact (hall.2.2.2.1 k hy).elim

end Papers.arxiv_2605_25180
