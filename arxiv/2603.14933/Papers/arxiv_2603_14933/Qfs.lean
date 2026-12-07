module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.Reduction

/-!
# The Quantifier-Free Calculus `QF` and Semantics

This module formalizes the quantifier-free calculus `QF` of Section 2 of Sebastian Enqvist-Pyk,
*From Herbrand schemes to functional interpretation* (`arXiv:2603.14933`, `main.tex:503-525`):

- Derived propositional connectives (`imp`, `and`, `iff`, `bot`, `top`, `disj`, `conj`) and
  truth-table tautologies (`IsTautology`).
- Standard set-theoretic semantics `Term.eval` / `QfProp.eval` in arbitrary
  `FirstOrder.Language.Structure M` models, and invariance of denotations under `Step` and `Conv`.
- `QfsLiteral`: the literal presentation of `QF` (`main.tex:504-521`) with an unconditional
  substitution inference rule, together with `qfs_literal_contraction_counterexample` proving that
  conditional equality replacement `P(c) → (P(c) ↔ P([c if P(c) else x]))` is unprovable under
  the unconditional rule alone.
- `Qfs`: the repaired calculus replacing the unconditional substitution rule with the Leibniz
  equality axiom `(u ≡ v) → (A[u/x] → A[v/x])`, from which `Qfs.substRule`, congruence,
  conditional case-elimination (`Qfs.ite_elim`), and soundness (`Qfs.sound`) follow cleanly.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v w

variable {L : FirstOrder.Language.{u, v}}

/-! ### Derived Propositional Connectives and Tautologies -/

/-- Implication `A → B := ¬A ∨ B` (`main.tex:503`). -/
@[expose]
def QfProp.imp {Γ : List Ty} (A B : QfProp L Γ) : QfProp L Γ :=
  .or (.not A) B

/-- Conjunction `A ∧ B := ¬(¬A ∨ ¬B)` (`main.tex:503`). -/
@[expose]
def QfProp.and {Γ : List Ty} (A B : QfProp L Γ) : QfProp L Γ :=
  .not (.or (.not A) (.not B))

/-- Bi-implication `A ↔ B := (A → B) ∧ (B → A)` (`main.tex:503`). -/
@[expose]
def QfProp.iff {Γ : List Ty} (A B : QfProp L Γ) : QfProp L Γ :=
  QfProp.and (QfProp.imp A B) (QfProp.imp B A)

/-- Canonical propositional contradiction `(ε ≡ ε) ∧ ¬(ε ≡ ε)`. -/
@[expose]
def QfProp.bot {Γ : List Ty} : QfProp L Γ :=
  QfProp.and (.eq .eps .eps) (.not (.eq .eps .eps))

/-- Canonical propositional tautology `(ε ≡ ε) ∨ ¬(ε ≡ ε)`. -/
@[expose]
def QfProp.top {Γ : List Ty} : QfProp L Γ :=
  .or (.eq .eps .eps) (.not (.eq .eps .eps))

/-- Finite disjunction of a list of propositions (empty list maps to `QfProp.bot`). -/
@[expose]
def QfProp.disj {Γ : List Ty} : List (QfProp L Γ) → QfProp L Γ
  | [] => .bot
  | [A] => A
  | A :: B :: rest => .or A (QfProp.disj (B :: rest))

/-- Disjunction of the empty list is `QfProp.bot`. -/
@[simp]
theorem QfProp.disj_nil {Γ : List Ty} :
    QfProp.disj (L := L) (Γ := Γ) [] = .bot := rfl

/-- Disjunction of a singleton list is its unique element. -/
@[simp]
theorem QfProp.disj_singleton {Γ : List Ty} (A : QfProp L Γ) :
    QfProp.disj [A] = A := rfl

/-- Disjunction of a list of length at least two splits at its head. -/
@[simp]
theorem QfProp.disj_cons_cons {Γ : List Ty} (A B : QfProp L Γ) (rest : List (QfProp L Γ)) :
    QfProp.disj (A :: B :: rest) = .or A (QfProp.disj (B :: rest)) := rfl

/-- Finite conjunction of a list of propositions (empty list maps to `QfProp.top`). -/
@[expose]
def QfProp.conj {Γ : List Ty} : List (QfProp L Γ) → QfProp L Γ
  | [] => .top
  | [A] => A
  | A :: B :: rest => QfProp.and A (QfProp.conj (B :: rest))

/-- Boolean truth-table evaluation of a `QfProp` given truth values for atomic propositions. -/
@[expose]
def propEval {Γ : List Ty} (val : QfProp L Γ → Bool) : QfProp L Γ → Bool
  | .rel r ts => val (.rel r ts)
  | .eq u v => val (.eq u v)
  | .or A B => propEval val A || propEval val B
  | .not A => !(propEval val A)

/-- Truth-table evaluation of an atomic relational proposition. -/
@[simp]
theorem propEval_rel {Γ : List Ty} (val : QfProp L Γ → Bool) {n : ℕ}
    (r : L.Relations n) (ts : Fin n → Term L Γ .iota) :
    propEval val (.rel r ts) = val (.rel r ts) := rfl

/-- Truth-table evaluation of an atomic equality proposition. -/
@[simp]
theorem propEval_eq {Γ : List Ty} (val : QfProp L Γ → Bool) {U : Ty} (u v : Term L Γ U) :
    propEval val (.eq u v) = val (.eq u v) := rfl

/-- Truth-table evaluation of a disjunction. -/
@[simp]
theorem propEval_or {Γ : List Ty} (val : QfProp L Γ → Bool) (A B : QfProp L Γ) :
    propEval val (.or A B) = (propEval val A || propEval val B) := rfl

/-- Truth-table evaluation of a negation. -/
@[simp]
theorem propEval_not {Γ : List Ty} (val : QfProp L Γ → Bool) (A : QfProp L Γ) :
    propEval val (.not A) = !(propEval val A) := rfl

/-- A proposition is a propositional tautology if it evaluates to `true` under every atomic
Boolean valuation. -/
@[expose]
def IsTautology {Γ : List Ty} (A : QfProp L Γ) : Prop :=
  ∀ val : QfProp L Γ → Bool, propEval val A = true

@[simp]
theorem propEval_imp {Γ : List Ty} (val : QfProp L Γ → Bool) (A B : QfProp L Γ) :
    propEval val (A.imp B) = (!(propEval val A) || propEval val B) := rfl

@[simp]
theorem propEval_and {Γ : List Ty} (val : QfProp L Γ → Bool) (A B : QfProp L Γ) :
    propEval val (A.and B) = (propEval val A && propEval val B) := by
  simp [QfProp.and, propEval]

@[simp]
theorem propEval_iff {Γ : List Ty} (val : QfProp L Γ → Bool) (A B : QfProp L Γ) :
    propEval val (A.iff B) = (propEval val A == propEval val B) := by
  simp only [QfProp.iff, propEval_and, propEval_imp]
  cases propEval val A <;> cases propEval val B <;> rfl

@[simp]
theorem propEval_bot {Γ : List Ty} (val : QfProp L Γ → Bool) :
    propEval val (QfProp.bot (L := L) (Γ := Γ)) = false := by
  simp [QfProp.bot, propEval]

@[simp]
theorem propEval_top {Γ : List Ty} (val : QfProp L Γ → Bool) :
    propEval val (QfProp.top (L := L) (Γ := Γ)) = true := by
  simp [QfProp.top, propEval]

/-- Truth-table characterization of `QfProp.disj`. -/
theorem propEval_disj_eq_true {Γ : List Ty} (val : QfProp L Γ → Bool) (l : List (QfProp L Γ)) :
    propEval val (QfProp.disj l) = true ↔ ∃ A ∈ l, propEval val A = true := by
  induction l with
  | nil => simp [QfProp.disj]
  | cons A rest ih =>
    cases rest with
    | nil => simp [QfProp.disj]
    | cons B tail =>
      simp only [QfProp.disj, propEval, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · rintro (hA | ⟨C, hC, hCv⟩)
        · exact ⟨A, Or.inl rfl, hA⟩
        · exact ⟨C, Or.inr hC, hCv⟩
      · rintro ⟨C, rfl | hC, hCv⟩
        · exact Or.inl hCv
        · exact Or.inr ⟨C, hC, hCv⟩

/-- Truth-table characterization of `QfProp.conj`. -/
theorem propEval_conj_eq_true {Γ : List Ty} (val : QfProp L Γ → Bool) (l : List (QfProp L Γ)) :
    propEval val (QfProp.conj l) = true ↔ ∀ A ∈ l, propEval val A = true := by
  induction l with
  | nil => simp [QfProp.conj]
  | cons A rest ih =>
    cases rest with
    | nil => simp [QfProp.conj]
    | cons B tail =>
      simp only [QfProp.conj, propEval_and, Bool.and_eq_true, ih, List.mem_cons]
      constructor
      · rintro ⟨hA, hrest⟩ C (rfl | hC)
        · exact hA
        · exact hrest C hC
      · intro h
        exact ⟨h A (Or.inl rfl), fun C hC ↦ h C (Or.inr hC)⟩

/-! ### Standard Set-Theoretic Semantics in Arbitrary `L.Structure M` -/

/-- Set-theoretic interpretation of simple types over a domain `M`. -/
abbrev Ty.denote (M : Type w) : Ty → Type w
  | .iota => M
  | .box => PUnit
  | .prod U V => U.denote M × V.denote M
  | .arrow U V => U.denote M → V.denote M

/-- Valuation of `λ`-bound variables in context `Γ` inside `Ty.denote M`. -/
abbrev TyEnv (M : Type w) (Γ : List Ty) : Type w :=
  ∀ {U : Ty}, Var Γ U → U.denote M

/-- Extend a `λ`-variable environment with a value for the newly bound variable `.vz`. -/
@[expose]
def TyEnv.cons {M : Type w} {Γ : List Ty} {W : Ty} (a : W.denote M) (env : TyEnv M Γ) :
    TyEnv M (W :: Γ) :=
  fun {_} x ↦
    match x with
    | .vz => a
    | .vs y => env y

mutual
  /-- Standard set-theoretic denotation of an `L⁺`-term in an `L`-structure `M`. -/
  noncomputable def Term.eval {M : Type w} [S : L.Structure M] (indEnv : ℕ → M) :
      ∀ {Γ : List Ty} {U : Ty}, TyEnv M Γ → Term L Γ U → U.denote M
    | _, _, env, .bvar x => env x
    | _, _, _, .fvar α => indEnv α
    | _, _, env, .func f ts => S.funMap f (fun i ↦ (ts i).eval indEnv env)
    | _, _, _, .eps => PUnit.unit
    | _, _, env, .pair s t => (s.eval indEnv env, t.eval indEnv env)
    | _, _, env, .fst s => (s.eval indEnv env).1
    | _, _, env, .snd s => (s.eval indEnv env).2
    | _, _, env, .lam s => fun a ↦ s.eval indEnv (TyEnv.cons a env)
    | _, _, env, .app f u => (f.eval indEnv env) (u.eval indEnv env)
    | _, _, env, .ite A u v =>
      if (A.evalBool indEnv env).down then u.eval indEnv env else v.eval indEnv env

  /-- Boolean-valued truth assignment of a quantifier-free proposition in an `L`-structure `M`,
  lifted to `Type w` for mutual recursion with `Term.eval`. -/
  noncomputable def QfProp.evalBool {M : Type w} [S : L.Structure M] (indEnv : ℕ → M) :
      ∀ {Γ : List Ty}, TyEnv M Γ → QfProp L Γ → ULift.{w} Bool
    | _, env, .rel r ts =>
      ULift.up (@decide (S.RelMap r (fun i ↦ (ts i).eval indEnv env)) (Classical.propDecidable _))
    | _, env, .eq u v =>
      ULift.up (@decide (u.eval indEnv env = v.eval indEnv env) (Classical.propDecidable _))
    | _, env, .or A B =>
      ULift.up ((A.evalBool indEnv env).down || (B.evalBool indEnv env).down)
    | _, env, .not A =>
      ULift.up (!(A.evalBool indEnv env).down)
end

/-- Standard `Prop`-valued truth of a quantifier-free proposition in an `L`-structure `M`. -/
noncomputable def QfProp.eval {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) (A : QfProp L Γ) : Prop :=
  (A.evalBool indEnv env).down = true

theorem QfProp.eval_rel {M : Type w} [S : L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) {n : ℕ} (r : L.Relations n) (ts : Fin n → Term L Γ .iota) :
    (QfProp.rel r ts).eval indEnv env ↔ S.RelMap r (fun i ↦ (ts i).eval indEnv env) := by
  simp [QfProp.eval, QfProp.evalBool]

theorem QfProp.eval_eq {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} {U : Ty} (env : TyEnv M Γ) (u v : Term L Γ U) :
    (QfProp.eq u v).eval indEnv env ↔ u.eval indEnv env = v.eval indEnv env := by
  simp [QfProp.eval, QfProp.evalBool]

theorem QfProp.eval_or {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) (A B : QfProp L Γ) :
    (QfProp.or A B).eval indEnv env ↔ A.eval indEnv env ∨ B.eval indEnv env := by
  simp [QfProp.eval, QfProp.evalBool]

/-- Standard evaluation of a function application term. -/
theorem Term.eval_func {M : Type w} [S : L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) {n : ℕ} (f : L.Functions n) (ts : Fin n → Term L Γ .iota) :
    (Term.func f ts).eval indEnv env = S.funMap f (fun i ↦ (ts i).eval indEnv env) := by
  simp [Term.eval]

theorem QfProp.eval_not {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) (A : QfProp L Γ) :
    (QfProp.not A).eval indEnv env ↔ ¬ A.eval indEnv env := by
  simp [QfProp.eval, QfProp.evalBool]

/-- Standard evaluation of `QfProp.bot` is always `False`. -/
theorem QfProp.eval_bot {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) :
    (QfProp.bot (L := L)).eval indEnv env ↔ False := by
  simp [QfProp.bot, QfProp.and, QfProp.eval_not, QfProp.eval_or, QfProp.eval_eq]

/-- Standard evaluation of a finite disjunction `QfProp.disj l`. -/
theorem QfProp.eval_disj {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) (l : List (QfProp L Γ)) :
    (QfProp.disj l).eval indEnv env ↔ ∃ A ∈ l, A.eval indEnv env := by
  match l with
  | [] => simp [QfProp.disj, QfProp.eval_bot]
  | [A] => simp [QfProp.disj]
  | A :: B :: rest =>
    rw [QfProp.disj, QfProp.eval_or, QfProp.eval_disj indEnv env (B :: rest)]
    simp only [List.mem_cons, exists_eq_or_imp]

private theorem tyEnv_cons_comp_liftRen {M : Type w} {Γ Δ : List Ty} {W : Ty}
    (ρ : ∀ {U}, Var Γ U → Var Δ U) (env : TyEnv M Δ) (a : W.denote M) :
    (fun {U} (x : Var (W :: Γ) U) ↦ TyEnv.cons a env (liftRen ρ x)) =
      (fun {U} (x : Var (W :: Γ) U) ↦ TyEnv.cons a (fun x ↦ env (ρ x)) x) := by
  funext U x
  cases x <;> rfl

mutual
  /-- Semantics of context renaming on terms. -/
  theorem Term.eval_ren {M : Type w} [L.Structure M] (indEnv : ℕ → M)
      {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) (env : TyEnv M Δ)
      {U : Ty} (t : Term L Γ U) :
      (t.ren ρ).eval indEnv env = t.eval indEnv (fun x ↦ env (ρ x)) := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.ren, Term.eval]
      congr 1; funext i; exact Term.eval_ren indEnv ρ env (ts i)
    | .eps => rfl
    | .pair s t =>
      simp only [Term.ren, Term.eval, Term.eval_ren indEnv ρ env s, Term.eval_ren indEnv ρ env t]
    | .fst s => simp only [Term.ren, Term.eval, Term.eval_ren indEnv ρ env s]
    | .snd s => simp only [Term.ren, Term.eval, Term.eval_ren indEnv ρ env s]
    | .lam s =>
      simp only [Term.ren, Term.eval]
      funext a
      rw [Term.eval_ren indEnv (liftRen ρ) (TyEnv.cons a env) s]
      rw [tyEnv_cons_comp_liftRen]
    | .app s t =>
      simp only [Term.ren, Term.eval, Term.eval_ren indEnv ρ env s, Term.eval_ren indEnv ρ env t]
    | .ite A u v =>
      simp only [Term.ren, Term.eval, QfProp.evalBool_ren indEnv ρ env A,
        Term.eval_ren indEnv ρ env u, Term.eval_ren indEnv ρ env v]

  /-- Semantics of context renaming on Boolean-valued proposition denotations. -/
  theorem QfProp.evalBool_ren {M : Type w} [L.Structure M] (indEnv : ℕ → M)
      {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) (env : TyEnv M Δ)
      (A : QfProp L Γ) :
      (A.ren ρ).evalBool indEnv env = A.evalBool indEnv (fun x ↦ env (ρ x)) := by
    match A with
    | .rel r ts =>
      simp only [QfProp.ren, QfProp.evalBool]
      have h : (fun i ↦ ((ts i).ren ρ).eval indEnv env) =
          (fun i ↦ (ts i).eval indEnv (fun x ↦ env (ρ x))) := by
        funext i; exact Term.eval_ren indEnv ρ env (ts i)
      congr 1
      simp only [decide_eq_decide]
      rw [h]
    | .eq u v =>
      simp only [QfProp.ren, QfProp.evalBool]
      rw [Term.eval_ren indEnv ρ env u, Term.eval_ren indEnv ρ env v]
    | .or A B =>
      simp only [QfProp.ren, QfProp.evalBool, QfProp.evalBool_ren indEnv ρ env A,
        QfProp.evalBool_ren indEnv ρ env B]
    | .not A =>
      simp only [QfProp.ren, QfProp.evalBool, QfProp.evalBool_ren indEnv ρ env A]
end

/-- Semantics of context renaming on propositions. -/
theorem QfProp.eval_ren {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U) (env : TyEnv M Δ)
    (A : QfProp L Γ) :
    (A.ren ρ).eval indEnv env ↔ A.eval indEnv (fun x ↦ env (ρ x)) := by
  simp [QfProp.eval, QfProp.evalBool_ren]

mutual
  /-- Semantics of simultaneous `λ`-substitution on terms. -/
  theorem Term.eval_subst {M : Type w} [L.Structure M] (indEnv : ℕ → M)
      {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) (env : TyEnv M Δ)
      {U : Ty} (t : Term L Γ U) :
      (t.subst σ).eval indEnv env = t.eval indEnv (fun x ↦ (σ x).eval indEnv env) := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .func f ts =>
      simp only [Term.subst, Term.eval]
      congr 1; funext i; exact Term.eval_subst indEnv σ env (ts i)
    | .eps => rfl
    | .pair s t =>
      simp only [Term.subst, Term.eval, Term.eval_subst indEnv σ env s,
        Term.eval_subst indEnv σ env t]
    | .fst s => simp only [Term.subst, Term.eval, Term.eval_subst indEnv σ env s]
    | .snd s => simp only [Term.subst, Term.eval, Term.eval_subst indEnv σ env s]
    | @Term.lam _ _ W _ s =>
      simp only [Term.subst, Term.eval]
      funext a
      rw [Term.eval_subst indEnv (liftSubst σ) (TyEnv.cons a env) s]
      have hlift :
          (fun {U} (x : Var (W :: Γ) U) ↦ (liftSubst σ x).eval indEnv (TyEnv.cons a env)) =
          (fun {U} (x : Var (W :: Γ) U) ↦ TyEnv.cons a (fun y ↦ (σ y).eval indEnv env) x) := by
        funext U x
        cases x with
        | vz => rfl
        | vs y =>
          simp only [liftSubst, Term.weaken, Term.eval_ren]
          rfl
      rw [hlift]
    | .app s t =>
      simp only [Term.subst, Term.eval, Term.eval_subst indEnv σ env s,
        Term.eval_subst indEnv σ env t]
    | .ite A u v =>
      simp only [Term.subst, Term.eval, QfProp.evalBool_subst indEnv σ env A,
        Term.eval_subst indEnv σ env u, Term.eval_subst indEnv σ env v]

  /-- Semantics of simultaneous `λ`-substitution on Boolean-valued proposition denotations. -/
  theorem QfProp.evalBool_subst {M : Type w} [L.Structure M] (indEnv : ℕ → M)
      {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) (env : TyEnv M Δ)
      (A : QfProp L Γ) :
      (A.subst σ).evalBool indEnv env = A.evalBool indEnv (fun x ↦ (σ x).eval indEnv env) := by
    match A with
    | .rel r ts =>
      simp only [QfProp.subst, QfProp.evalBool]
      have h : (fun i ↦ ((ts i).subst σ).eval indEnv env) =
          (fun i ↦ (ts i).eval indEnv (fun x ↦ (σ x).eval indEnv env)) := by
        funext i; exact Term.eval_subst indEnv σ env (ts i)
      congr 1
      simp only [decide_eq_decide]
      rw [h]
    | .eq u v =>
      simp only [QfProp.subst, QfProp.evalBool]
      rw [Term.eval_subst indEnv σ env u, Term.eval_subst indEnv σ env v]
    | .or A B =>
      simp only [QfProp.subst, QfProp.evalBool, QfProp.evalBool_subst indEnv σ env A,
        QfProp.evalBool_subst indEnv σ env B]
    | .not A =>
      simp only [QfProp.subst, QfProp.evalBool, QfProp.evalBool_subst indEnv σ env A]
end

/-- Semantics of simultaneous `λ`-substitution on propositions. -/
theorem QfProp.eval_subst {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ Δ : List Ty} (σ : ∀ {U}, Var Γ U → Term L Δ U) (env : TyEnv M Δ)
    (A : QfProp L Γ) :
    (A.subst σ).eval indEnv env ↔ A.eval indEnv (fun x ↦ (σ x).eval indEnv env) := by
  simp [QfProp.eval, QfProp.evalBool_subst]

/-- Semantics of single-variable `subst0` on terms. -/
theorem Term.eval_subst0 {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} {W U : Ty} (env : TyEnv M Γ) (t : Term L (W :: Γ) U) (v : Term L Γ W) :
    (t.subst0 v).eval indEnv env = t.eval indEnv (TyEnv.cons (v.eval indEnv env) env) := by
  rw [← Term.subst_subst0Env, Term.eval_subst]
  have h : (fun {T} (x : Var (W :: Γ) T) ↦ (subst0Env v x).eval indEnv env) =
      (fun {T} (x : Var (W :: Γ) T) ↦ TyEnv.cons (v.eval indEnv env) env x) := by
    funext T x; cases x <;> rfl
  rw [h]

/-- Semantics of single-variable `subst0` on propositions. -/
theorem QfProp.eval_subst0 {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} {W : Ty} (env : TyEnv M Γ) (A : QfProp L (W :: Γ)) (v : Term L Γ W) :
    (A.subst0 v).eval indEnv env ↔ A.eval indEnv (TyEnv.cons (v.eval indEnv env) env) := by
  rw [← QfProp.subst_subst0Env, QfProp.eval_subst]
  have h : (fun {T} (x : Var (W :: Γ) T) ↦ (subst0Env v x).eval indEnv env) =
      (fun {T} (x : Var (W :: Γ) T) ↦ TyEnv.cons (v.eval indEnv env) env x) := by
    funext T x; cases x <;> rfl
  rw [h]

mutual
  /-- One-step term reduction preserves standard set-theoretic denotation. -/
  theorem Step.eval_eq {M : Type w} [L.Structure M] (indEnv : ℕ → M)
      {Γ : List Ty} {U : Ty} (env : TyEnv M Γ) {s s' : Term L Γ U} (h : Step s s') :
      s.eval indEnv env = s'.eval indEnv env := by
    match h with
    | .beta u v =>
      simp only [Term.eval]
      exact (Term.eval_subst0 indEnv env u v).symm
    | .fstPair _ _ => rfl
    | .sndPair _ _ => rfl
    | .appIteR f A u v =>
      simp only [Term.eval]
      cases (A.evalBool indEnv env).down <;> rfl
    | .appIteL A f g u =>
      simp only [Term.eval]
      cases (A.evalBool indEnv env).down <;> rfl
    | .fstIte A u v =>
      simp only [Term.eval]
      cases (A.evalBool indEnv env).down <;> rfl
    | .sndIte A u v =>
      simp only [Term.eval]
      cases (A.evalBool indEnv env).down <;> rfl
    | .funcIte f ts i A u v hi =>
      simp only [Term.eval]
      cases hb : (A.evalBool indEnv env).down
      · simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp [hi, Term.eval, hb]
        · simp [hj]
      · simp only [↓reduceIte]
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp [hi, Term.eval, hb]
        · simp [hj]
    | .funcArg f ts i harg =>
      simp only [Term.eval]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [Step.eval_eq indEnv env harg]
      · simp [hj]
    | .pairL _ h => simp only [Term.eval, Step.eval_eq indEnv env h]
    | .pairR _ h => simp only [Term.eval, Step.eval_eq indEnv env h]
    | .fstCong h => simp only [Term.eval, Step.eval_eq indEnv env h]
    | .sndCong h => simp only [Term.eval, Step.eval_eq indEnv env h]
    | .lamCong h =>
      simp only [Term.eval]
      funext a
      exact Step.eval_eq indEnv (TyEnv.cons a env) h
    | .appL _ h => simp only [Term.eval, Step.eval_eq indEnv env h]
    | .appR _ h => simp only [Term.eval, Step.eval_eq indEnv env h]
    | .iteCond _ _ h =>
      simp only [Term.eval, PropStep.evalBool_eq indEnv env h]
    | .iteThen _ _ h => simp only [Term.eval, Step.eval_eq indEnv env h]
    | .iteElse _ _ h => simp only [Term.eval, Step.eval_eq indEnv env h]

  /-- One-step proposition reduction preserves Boolean-valued truth assignment. -/
  theorem PropStep.evalBool_eq {M : Type w} [L.Structure M] (indEnv : ℕ → M)
      {Γ : List Ty} (env : TyEnv M Γ) {A A' : QfProp L Γ} (h : PropStep A A') :
      A.evalBool indEnv env = A'.evalBool indEnv env := by
    match h with
    | @PropStep.relArg _ _ _ r ts i t' harg =>
      simp only [QfProp.evalBool]
      have heq : (fun j ↦ (ts j).eval indEnv env) =
          (fun j ↦ (Function.update ts i t' j).eval indEnv env) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [Step.eval_eq indEnv env harg]
        · simp [hj]
      congr 1
      simp only [decide_eq_decide]
      rw [heq]
    | .eqL _ h => simp only [QfProp.evalBool]; rw [Step.eval_eq indEnv env h]
    | .eqR _ h => simp only [QfProp.evalBool]; rw [Step.eval_eq indEnv env h]
    | .orL _ h => simp only [QfProp.evalBool, PropStep.evalBool_eq indEnv env h]
    | .orR _ h => simp only [QfProp.evalBool, PropStep.evalBool_eq indEnv env h]
    | .notCong h => simp only [QfProp.evalBool, PropStep.evalBool_eq indEnv env h]
end

/-- One-step proposition reduction preserves standard set-theoretic truth value. -/
theorem PropStep.eval_iff {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) {A A' : QfProp L Γ} (h : PropStep A A') :
    A.eval indEnv env ↔ A'.eval indEnv env := by
  simp [QfProp.eval, PropStep.evalBool_eq indEnv env h]

/-- Convertible terms have identical set-theoretic denotations in every `L`-structure. -/
theorem Conv.eval_eq {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} {U : Ty} (env : TyEnv M Γ) {s s' : Term L Γ U} (h : Conv s s') :
    s.eval indEnv env = s'.eval indEnv env := by
  induction h with
  | rel _ _ hr => exact Step.eval_eq indEnv env hr
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Standard validity of a proposition across all `L`-structures at universe `max u v`. -/
@[expose]
def StandardValid (A : QfProp L []) : Prop :=
  ∀ (M : Type max u v) [L.Structure M] (indEnv : ℕ → M),
    A.eval indEnv (fun x ↦ x.elim0)

private theorem propEval_eval_iff {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) (B : QfProp L Γ) :
    propEval (fun C ↦ @decide (C.eval indEnv env) (Classical.propDecidable _)) B = true ↔
      B.eval indEnv env := by
  match B with
  | .rel r ts => simp [propEval]
  | .eq u v => simp [propEval]
  | .or A B =>
    simp only [propEval, Bool.or_eq_true, QfProp.eval_or]
    exact or_congr (propEval_eval_iff indEnv env A) (propEval_eval_iff indEnv env B)
  | .not A =>
    simp only [propEval, Bool.not_eq_true', Bool.eq_false_iff, QfProp.eval_not]
    exact not_congr (propEval_eval_iff indEnv env A)

/-- Every propositional tautology holds in every `L`-structure. -/
theorem IsTautology.eval {M : Type w} [L.Structure M] (indEnv : ℕ → M)
    {Γ : List Ty} (env : TyEnv M Γ) {A : QfProp L Γ} (h : IsTautology A) :
    A.eval indEnv env :=
  (propEval_eval_iff indEnv env A).mp
    (h (fun B ↦ @decide (B.eval indEnv env) (Classical.propDecidable _)))

/-- Every propositional tautology is `StandardValid`. -/
theorem IsTautology.standardValid {A : QfProp L []} (h : IsTautology A) :
    StandardValid A :=
  fun _ _ indEnv ↦ h.eval indEnv (fun x ↦ x.elim0)

/-! ### Literal `QF` (`main.tex:504-521`) and Unconditional-Rule Counterexample -/

/-- The literal quantifier-free calculus of `main.tex:504-521`, where equality substitution is
formulated as an unconditional inference rule rather than a Leibniz implication axiom. -/
inductive QfsLiteral {Γ : List Ty} : QfProp L Γ → Prop where
  /-- Every instance of a propositional tautology. -/
  | taut {A : QfProp L Γ} : IsTautology A → QfsLiteral A
  /-- Every equation `u ≡ v` for convertible terms `u, v`. -/
  | conv {U : Ty} {u v : Term L Γ U} : Conv u v → QfsLiteral (.eq u v)
  /-- Positive case axiom `A → [u if A else v] ≡ u`. -/
  | iteTrue {U : Ty} (A : QfProp L Γ) (u v : Term L Γ U) :
      QfsLiteral (A.imp (.eq (.ite A u v) u))
  /-- Negative case axiom `¬A → [u if A else v] ≡ v`. -/
  | iteFalse {U : Ty} (A : QfProp L Γ) (u v : Term L Γ U) :
      QfsLiteral (A.not.imp (.eq (.ite A u v) v))
  /-- Unconditional substitution rule: from `A[u/x]` and `u ≡ v`, infer `A[v/x]`. -/
  | subst {U : Ty} (A : QfProp L (U :: Γ)) (u v : Term L Γ U) :
      QfsLiteral (A.subst0 u) → QfsLiteral (.eq u v) → QfsLiteral (A.subst0 v)
  /-- Modus ponens. -/
  | mp {A B : QfProp L Γ} : QfsLiteral A → QfsLiteral (A.imp B) → QfsLiteral B

/-- Every theorem of `QfsLiteral` in context `Γ` holds in every `L`-structure and `λ`-valuation. -/
theorem QfsLiteral.standardValid_env {Γ : List Ty} {A : QfProp L Γ} (h : QfsLiteral A) :
    ∀ (M : Type max u v) [L.Structure M] (indEnv : ℕ → M) (env : TyEnv M Γ),
      A.eval indEnv env := by
  induction h with
  | taut ht => exact fun M _ indEnv env ↦ ht.eval indEnv env
  | conv hc =>
    intro M _ indEnv env
    rw [QfProp.eval_eq]
    exact Conv.eval_eq indEnv env hc
  | iteTrue A u v =>
    intro M _ indEnv env
    simp only [QfProp.imp, QfProp.eval_or, QfProp.eval_not, QfProp.eval_eq, Term.eval]
    rw [QfProp.eval]
    cases (A.evalBool indEnv env).down <;> simp
  | iteFalse A u v =>
    intro M _ indEnv env
    simp only [QfProp.imp, QfProp.eval_or, QfProp.eval_not, QfProp.eval_eq, Term.eval]
    rw [QfProp.eval]
    cases (A.evalBool indEnv env).down <;> simp
  | subst A u v _ _ ihA iheq =>
    intro M _ indEnv env
    have h1 := ihA M indEnv env
    have h2 : u.eval indEnv env = v.eval indEnv env :=
      (QfProp.eval_eq indEnv env u v).mp (iheq M indEnv env)
    rw [QfProp.eval_subst0] at h1 ⊢
    rwa [← h2]
  | mp _ _ ihA ihAB =>
    intro M _ indEnv env
    have h12 := (QfProp.eval_or indEnv env _ _).mp (ihAB M indEnv env)
    rcases h12 with hnA | hB
    · exact False.elim (((QfProp.eval_not indEnv env _).mp hnA) (ihA M indEnv env))
    · exact hB

/-- Every theorem of `QfsLiteral` at the empty `λ`-context is `StandardValid`. -/
theorem QfsLiteral.standardValid {A : QfProp L []} (h : QfsLiteral A) : StandardValid A :=
  fun M _ indEnv ↦ h.standardValid_env M indEnv (fun x ↦ x.elim0)

/-- Non-standard atomic Boolean valuation making every `u ≡ v` atom true and interpreting atomic
relation formulas via any predicate `relVal` invariant under `StandardValid` term equality. -/
noncomputable def nonstandardVal
    (relVal : ∀ {n : ℕ}, L.Relations n → (Fin n → Term L [] .iota) → Bool) :
    QfProp L [] → Bool
  | .rel r ts => relVal r ts
  | .eq _ _ => true
  | _ => false

/-- Evaluation of `nonstandardVal` on a relation atom. -/
theorem nonstandardVal_rel
    (relVal : ∀ {n : ℕ}, L.Relations n → (Fin n → Term L [] .iota) → Bool)
    {n : ℕ} (r : L.Relations n) (ts : Fin n → Term L [] .iota) :
    nonstandardVal relVal (.rel r ts) = relVal r ts := by
  simp [nonstandardVal]

private theorem propEval_nonstandardVal_subst0
    (relVal : ∀ {n : ℕ}, L.Relations n → (Fin n → Term L [] .iota) → Bool)
    (hinv : ∀ {n : ℕ} (r : L.Relations n) (ts₁ ts₂ : Fin n → Term L [] .iota),
      (∀ i, StandardValid (.eq (ts₁ i) (ts₂ i))) → relVal r ts₁ = relVal r ts₂)
    {U : Ty} (B : QfProp L [U]) (u v : Term L [] U) (huv : StandardValid (.eq u v)) :
    propEval (nonstandardVal relVal) (B.subst0 u) =
      propEval (nonstandardVal relVal) (B.subst0 v) := by
  match B with
  | .rel r ts =>
    simp only [QfProp.subst0_rel, propEval, nonstandardVal]
    refine hinv r _ _ (fun i M _ indEnv ↦ ?_)
    have heq : u.eval indEnv (fun x ↦ x.elim0) = v.eval indEnv (fun x ↦ x.elim0) :=
      (QfProp.eval_eq indEnv (fun x ↦ x.elim0) u v).mp (huv M indEnv)
    rw [QfProp.eval_eq]
    rw [Term.eval_subst0, Term.eval_subst0, heq]
  | .eq _ _ => rfl
  | .or B₁ B₂ =>
    change (propEval (nonstandardVal relVal) (B₁.subst0 u) ||
        propEval (nonstandardVal relVal) (B₂.subst0 u)) =
      (propEval (nonstandardVal relVal) (B₁.subst0 v) ||
        propEval (nonstandardVal relVal) (B₂.subst0 v))
    rw [propEval_nonstandardVal_subst0 relVal hinv B₁ u v huv,
      propEval_nonstandardVal_subst0 relVal hinv B₂ u v huv]
  | .not B =>
    change (!(propEval (nonstandardVal relVal) (B.subst0 u))) =
      (!(propEval (nonstandardVal relVal) (B.subst0 v)))
    rw [propEval_nonstandardVal_subst0 relVal hinv B u v huv]

/-- General soundness barrier for `QfsLiteral`: if `relVal` is invariant under universally valid
term equality, then every `QfsLiteral`-provable formula evaluates to `true` under
`propEval (nonstandardVal relVal)`. -/
theorem QfsLiteral.eval_nonstandardVal
    (relVal : ∀ {n : ℕ}, L.Relations n → (Fin n → Term L [] .iota) → Bool)
    (hinv : ∀ {n : ℕ} (r : L.Relations n) (ts₁ ts₂ : Fin n → Term L [] .iota),
      (∀ i, StandardValid (.eq (ts₁ i) (ts₂ i))) → relVal r ts₁ = relVal r ts₂)
    {A : QfProp L []} (h : QfsLiteral A) :
    propEval (nonstandardVal relVal) A = true := by
  induction h with
  | taut ht => exact ht (nonstandardVal relVal)
  | conv _ => rfl
  | iteTrue A u v =>
    simp [QfProp.imp, propEval, nonstandardVal]
  | iteFalse A u v =>
    simp [QfProp.imp, propEval, nonstandardVal]
  | subst B u v _ huv ihA _ =>
    rw [← propEval_nonstandardVal_subst0 relVal hinv B u v huv.standardValid]
    exact ihA
  | mp _ _ ihA ihAB =>
    simp only [propEval_imp, ihA, Bool.not_true, Bool.false_or] at ihAB
    exact ihAB

/-- **Counterexample to conditional replacement in literal `QF`** (`main.tex:504-521`,
`main.tex:1393`): for any language `L` with a constant `c` and a unary predicate `P` (the standing
assumption of `main.tex:353`), letting `t := [c if P(c) else x₀]`, the conditional equivalence
`P(c) → (P(c) ↔ P(t))` is not provable in `QfsLiteral`. -/
theorem qfs_literal_contraction_counterexample (c : L.Constants) (P : L.Relations 1) :
    let Pc : QfProp L [] := .rel P ![.const c]
    let t : Term L [] .iota := .ite Pc (.const c) (.fvar 0)
    ¬ QfsLiteral (Pc.imp (Pc.iff (.rel P ![t]))) := by
  classical
  intro Pc t hprov
  let relVal : ∀ {n : ℕ}, L.Relations n → (Fin n → Term L [] .iota) → Bool :=
    fun {n} r ts ↦
      match n, r, ts with
      | 1, r, ts => decide (r = P ∧ StandardValid (.eq (ts 0) (.const c)))
      | _, _, _ => false
  have hinv : ∀ {n : ℕ} (r : L.Relations n) (ts₁ ts₂ : Fin n → Term L [] .iota),
      (∀ i, StandardValid (.eq (ts₁ i) (ts₂ i))) → relVal r ts₁ = relVal r ts₂ := by
    intro n r ts₁ ts₂ heq
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        simp only [relVal, decide_eq_decide]
        refine and_congr_right fun _ ↦ ?_
        constructor <;> intro hv M _ indEnv
        · rw [QfProp.eval_eq]
          exact ((QfProp.eval_eq _ _ _ _).mp (heq 0 M indEnv)).symm.trans
            ((QfProp.eval_eq _ _ _ _).mp (hv M indEnv))
        · rw [QfProp.eval_eq]
          exact ((QfProp.eval_eq _ _ _ _).mp (heq 0 M indEnv)).trans
            ((QfProp.eval_eq _ _ _ _).mp (hv M indEnv))
      | succ _ => rfl
  have heval := QfsLiteral.eval_nonstandardVal relVal hinv hprov
  have hPc : propEval (nonstandardVal relVal) Pc = true := by
    simp only [Pc, propEval, nonstandardVal, relVal, Matrix.cons_val_zero, decide_eq_true_eq,
      true_and]
    exact fun _ _ _ ↦ (QfProp.eval_eq _ _ _ _).mpr rfl
  have hnot_eq : ¬ StandardValid (.eq t (.const c)) := by
    intro hvalid
    let inst : L.Structure (ULift.{max u v} Bool) :=
      { funMap := fun _ _ ↦ ULift.up false
        RelMap := fun _ _ ↦ False }
    have hinst := (@QfProp.eval_eq L (ULift.{max u v} Bool) inst _ _ _ _ _ _).mp
      (@hvalid (ULift.{max u v} Bool) inst (fun _ ↦ ULift.up true))
    have hfalse : (@QfProp.evalBool L (ULift.{max u v} Bool) inst
        (fun _ ↦ ULift.up true) [] (fun x ↦ x.elim0) Pc).down = false := by
      simp only [Pc, QfProp.evalBool, decide_eq_false_iff_not]
      exact id
    have hteq : @Term.eval L (ULift.{max u v} Bool) inst (fun _ ↦ ULift.up true) [] .iota
        (fun x ↦ x.elim0) t = ULift.up true := by
      simp only [t, Term.eval, hfalse]
      rfl
    have hceq : @Term.eval L (ULift.{max u v} Bool) inst (fun _ ↦ ULift.up true) [] .iota
        (fun x ↦ x.elim0) (.const c) = ULift.up false := rfl
    rw [hteq, hceq] at hinst
    cases hinst
  have hPt : propEval (nonstandardVal relVal) (.rel P ![t]) = false := by
    simp only [propEval, nonstandardVal, relVal, Matrix.cons_val_zero, decide_eq_false_iff_not]
    exact fun ⟨_, hv⟩ ↦ hnot_eq hv
  simp [propEval_imp, propEval_iff, hPc, hPt] at heval

/-! ### Repaired Quantifier-Free Calculus `Qfs` -/

/-- Repaired quantifier-free calculus `QF` (`main.tex:504-521`), over arbitrary `λ`-contexts `Γ`,
where equality substitution is axiomatized via the Leibniz implication axiom
`(u ≡ v) → (A[u/x] → A[v/x])`. -/
inductive Qfs {Γ : List Ty} : QfProp L Γ → Prop where
  /-- Every instance of a propositional tautology. -/
  | taut {A : QfProp L Γ} : IsTautology A → Qfs A
  /-- Every equation `u ≡ v` for convertible terms `u, v`. -/
  | conv {U : Ty} {u v : Term L Γ U} : Conv u v → Qfs (.eq u v)
  /-- Positive case axiom `A → [u if A else v] ≡ u`. -/
  | iteTrue {U : Ty} (A : QfProp L Γ) (u v : Term L Γ U) :
      Qfs (A.imp (.eq (.ite A u v) u))
  /-- Negative case axiom `¬A → [u if A else v] ≡ v`. -/
  | iteFalse {U : Ty} (A : QfProp L Γ) (u v : Term L Γ U) :
      Qfs (A.not.imp (.eq (.ite A u v) v))
  /-- Leibniz equality axiom `(u ≡ v) → (A[u/x] → A[v/x])`. -/
  | leibniz {U : Ty} (A : QfProp L (U :: Γ)) (u v : Term L Γ U) :
      Qfs ((QfProp.eq u v).imp ((A.subst0 u).imp (A.subst0 v)))
  /-- Modus ponens. -/
  | mp {A B : QfProp L Γ} : Qfs A → Qfs (A.imp B) → Qfs B

/-- Equivalence in `QF`: `A ≡ B` (`⊢_QF A ↔ B`, `main.tex:524`). -/
abbrev Qfs.Equiv {Γ : List Ty} (A B : QfProp L Γ) : Prop :=
  Qfs (A.iff B)

/-- Sequent-style entailment in `QF`: `A₁, ..., Aₙ ⊢_QF B` (`main.tex:524`). -/
abbrev Qfs.Entails {Γ : List Ty} (Δ : List (QfProp L Γ)) (B : QfProp L Γ) : Prop :=
  Qfs ((QfProp.conj Δ).imp B)

/-- Every theorem of `Qfs` in context `Γ` is sound in every `L`-structure and `λ`-valuation. -/
theorem Qfs.sound_env {Γ : List Ty} {A : QfProp L Γ} (h : Qfs A) :
    ∀ (M : Type max u v) [L.Structure M] (indEnv : ℕ → M) (env : TyEnv M Γ),
      A.eval indEnv env := by
  induction h with
  | taut ht => exact fun M _ indEnv env ↦ ht.eval indEnv env
  | conv hc =>
    intro M _ indEnv env
    rw [QfProp.eval_eq]
    exact Conv.eval_eq indEnv env hc
  | iteTrue A u v =>
    intro M _ indEnv env
    simp only [QfProp.imp, QfProp.eval_or, QfProp.eval_not, QfProp.eval_eq, Term.eval]
    rw [QfProp.eval]
    cases (A.evalBool indEnv env).down <;> simp
  | iteFalse A u v =>
    intro M _ indEnv env
    simp only [QfProp.imp, QfProp.eval_or, QfProp.eval_not, QfProp.eval_eq, Term.eval]
    rw [QfProp.eval]
    cases (A.evalBool indEnv env).down <;> simp
  | leibniz A u v =>
    intro M _ indEnv env
    classical
    simp only [QfProp.imp, QfProp.eval_or, QfProp.eval_not, QfProp.eval_eq]
    by_cases heq : u.eval indEnv env = v.eval indEnv env
    · right
      by_cases hA : (A.subst0 u).eval indEnv env
      · right
        rw [QfProp.eval_subst0] at hA ⊢
        rwa [← heq]
      · exact Or.inl hA
    · exact Or.inl heq
  | mp _ _ ihA ihAB =>
    intro M _ indEnv env
    have h12 := (QfProp.eval_or indEnv env _ _).mp (ihAB M indEnv env)
    rcases h12 with hnA | hB
    · exact False.elim (((QfProp.eval_not indEnv env _).mp hnA) (ihA M indEnv env))
    · exact hB

/-- Every theorem of `Qfs` at the empty `λ`-context is `StandardValid` (sound in every
`L`-structure). -/
theorem Qfs.sound {A : QfProp L []} (h : Qfs A) : StandardValid A :=
  fun M _ indEnv ↦ h.sound_env M indEnv (fun x ↦ x.elim0)

/-! ### Derived Propositional and Equational Rules in `Qfs` -/

/-- The unconditional substitution inference rule of `main.tex:510-514` is derived in `Qfs`. -/
theorem Qfs.substRule {Γ : List Ty} {U : Ty} (A : QfProp L (U :: Γ)) (u v : Term L Γ U)
    (hA : Qfs (A.subst0 u)) (heq : Qfs (.eq u v)) :
    Qfs (A.subst0 v) :=
  .mp hA (.mp heq (.leibniz A u v))

/-- Every `QfsLiteral` derivation embeds into `Qfs`. -/
theorem QfsLiteral.toQfs {Γ : List Ty} {A : QfProp L Γ} (h : QfsLiteral A) : Qfs A := by
  induction h with
  | taut ht => exact .taut ht
  | conv hc => exact .conv hc
  | iteTrue A u v => exact .iteTrue A u v
  | iteFalse A u v => exact .iteFalse A u v
  | subst A u v _ _ ihA iheq => exact Qfs.substRule A u v ihA iheq
  | mp _ _ ihA ihAB => exact .mp ihA ihAB

/-- Propositional syllogism in `Qfs`: from `A → B` and `B → C`, infer `A → C`. -/
theorem Qfs.imp_trans {Γ : List Ty} {A B C : QfProp L Γ}
    (h₁ : Qfs (A.imp B)) (h₂ : Qfs (B.imp C)) :
    Qfs (A.imp C) := by
  have ht : IsTautology ((A.imp B).imp ((B.imp C).imp (A.imp C))) := by
    intro val
    simp only [propEval_imp]
    cases propEval val A <;> cases propEval val B <;> cases propEval val C <;> rfl
  exact .mp h₂ (.mp h₁ (.taut ht))

/-- Symmetry of equality inside `Qfs`: `(u ≡ v) → (v ≡ u)`. -/
theorem Qfs.eq_symm_imp {Γ : List Ty} {U : Ty} (u v : Term L Γ U) :
    Qfs ((QfProp.eq u v).imp (QfProp.eq v u)) := by
  let A : QfProp L (U :: Γ) := .eq (.bvar .vz) (u.weaken (W := U))
  have hleib := Qfs.leibniz A u v
  have hu : A.subst0 u = .eq u u := by simp [A, Term.subst0_weaken]
  have hv : A.subst0 v = .eq v u := by simp [A, Term.subst0_weaken]
  rw [hu, hv] at hleib
  have hflip : IsTautology
      (((QfProp.eq u v).imp ((QfProp.eq u u).imp (QfProp.eq v u))).imp
        ((QfProp.eq u u).imp ((QfProp.eq u v).imp (QfProp.eq v u)))) := by
    intro val
    simp only [propEval_imp]
    cases propEval val (QfProp.eq u v) <;> cases propEval val (QfProp.eq u u) <;>
      cases propEval val (QfProp.eq v u) <;> rfl
  exact .mp (.conv (.refl u)) (.mp hleib (.taut hflip))

/-- Bidirectional Leibniz equivalence: `(u ≡ v) → (A[u/x] ↔ A[v/x])`. -/
theorem Qfs.leibniz_iff {Γ : List Ty} {U : Ty} (A : QfProp L (U :: Γ)) (u v : Term L Γ U) :
    Qfs ((QfProp.eq u v).imp ((A.subst0 u).iff (A.subst0 v))) := by
  have h1 := Qfs.leibniz A u v
  have h2 := Qfs.imp_trans (Qfs.eq_symm_imp u v) (Qfs.leibniz A v u)
  have ht : IsTautology
      (((QfProp.eq u v).imp ((A.subst0 u).imp (A.subst0 v))).imp
        (((QfProp.eq u v).imp ((A.subst0 v).imp (A.subst0 u))).imp
          ((QfProp.eq u v).imp ((A.subst0 u).iff (A.subst0 v))))) := by
    intro val
    simp only [propEval_imp, propEval_iff]
    cases propEval val (QfProp.eq u v) <;> cases propEval val (A.subst0 u) <;>
      cases propEval val (A.subst0 v) <;> rfl
  exact .mp h2 (.mp h1 (.taut ht))

/-- Equivalence of `A[u/x]` and `A[v/x]` from `Qfs (u ≡ v)`. -/
theorem Qfs.equiv_subst0 {Γ : List Ty} {U : Ty} (A : QfProp L (U :: Γ)) {u v : Term L Γ U}
    (heq : Qfs (.eq u v)) : Qfs.Equiv (A.subst0 u) (A.subst0 v) :=
  .mp heq (Qfs.leibniz_iff A u v)

/-- Congruence of `Qfs` equality through any term context `t : Term L (U :: Γ) V`. -/
theorem Qfs.eq_congr_imp {Γ : List Ty} {U V : Ty} (t : Term L (U :: Γ) V) (u v : Term L Γ U) :
    Qfs ((QfProp.eq u v).imp (QfProp.eq (t.subst0 u) (t.subst0 v))) := by
  let B : QfProp L (U :: Γ) := .eq ((t.subst0 u).weaken (W := U)) t
  have hleib := Qfs.leibniz B u v
  have hBu : B.subst0 u = .eq (t.subst0 u) (t.subst0 u) := by simp [B, Term.subst0_weaken]
  have hBv : B.subst0 v = .eq (t.subst0 u) (t.subst0 v) := by simp [B, Term.subst0_weaken]
  rw [hBu, hBv] at hleib
  have hflip : IsTautology
      (((QfProp.eq u v).imp
          ((QfProp.eq (t.subst0 u) (t.subst0 u)).imp (QfProp.eq (t.subst0 u) (t.subst0 v)))).imp
        ((QfProp.eq (t.subst0 u) (t.subst0 u)).imp
          ((QfProp.eq u v).imp (QfProp.eq (t.subst0 u) (t.subst0 v))))) := by
    intro val
    simp only [propEval_imp]
    cases propEval val (QfProp.eq u v) <;>
      cases propEval val (QfProp.eq (t.subst0 u) (t.subst0 u)) <;>
      cases propEval val (QfProp.eq (t.subst0 u) (t.subst0 v)) <;> rfl
  exact .mp (.conv (.refl _)) (.mp hleib (.taut hflip))

/-- Conditional case-branch equivalence (positive branch): `A → (B[[u if A else v]/x] ↔ B[u/x])`.
-/
theorem Qfs.ite_true_iff {Γ : List Ty} {U : Ty} (A : QfProp L Γ) (B : QfProp L (U :: Γ))
    (u v : Term L Γ U) :
    Qfs (A.imp ((B.subst0 (.ite A u v)).iff (B.subst0 u))) :=
  Qfs.imp_trans (.iteTrue A u v) (Qfs.leibniz_iff B (.ite A u v) u)

/-- Conditional case-branch equivalence (negative branch): `¬A → (B[[u if A else v]/x] ↔ B[v/x])`.
-/
theorem Qfs.ite_false_iff {Γ : List Ty} {U : Ty} (A : QfProp L Γ) (B : QfProp L (U :: Γ))
    (u v : Term L Γ U) :
    Qfs (A.not.imp ((B.subst0 (.ite A u v)).iff (B.subst0 v))) :=
  Qfs.imp_trans (.iteFalse A u v) (Qfs.leibniz_iff B (.ite A u v) v)

/-- Case-split elimination for any proposition context `B`:
`B[[u if A else v]/x] → B[u/x] ∨ B[v/x]` (`main.tex:1636, 1638`). -/
theorem Qfs.ite_elim {Γ : List Ty} {U : Ty} (A : QfProp L Γ) (B : QfProp L (U :: Γ))
    (u v : Term L Γ U) :
    Qfs ((B.subst0 (.ite A u v)).imp ((B.subst0 u).or (B.subst0 v))) := by
  have h1 := Qfs.ite_true_iff A B u v
  have h2 := Qfs.ite_false_iff A B u v
  have ht : IsTautology
      ((A.imp ((B.subst0 (.ite A u v)).iff (B.subst0 u))).imp
        ((A.not.imp ((B.subst0 (.ite A u v)).iff (B.subst0 v))).imp
          ((B.subst0 (.ite A u v)).imp ((B.subst0 u).or (B.subst0 v))))) := by
    intro val
    simp only [propEval_imp, propEval_iff, propEval]
    cases propEval val A <;> cases propEval val (B.subst0 (.ite A u v)) <;>
      cases propEval val (B.subst0 u) <;> cases propEval val (B.subst0 v) <;> rfl
  exact .mp h2 (.mp h1 (.taut ht))

/-- Reflexivity of `Qfs.Equiv`. -/
theorem Qfs.equiv_refl {Γ : List Ty} (A : QfProp L Γ) : Qfs.Equiv A A :=
  .taut fun val ↦ by simp

/-- Symmetry of `Qfs.Equiv`. -/
theorem Qfs.equiv_symm {Γ : List Ty} {A B : QfProp L Γ} (h : Qfs.Equiv A B) : Qfs.Equiv B A := by
  have ht : IsTautology ((A.iff B).imp (B.iff A)) := by
    intro val; simp only [propEval_imp, propEval_iff]
    cases propEval val A <;> cases propEval val B <;> rfl
  exact .mp h (.taut ht)

/-- Transitivity of `Qfs.Equiv`. -/
theorem Qfs.equiv_trans {Γ : List Ty} {A B C : QfProp L Γ}
    (h₁ : Qfs.Equiv A B) (h₂ : Qfs.Equiv B C) :
    Qfs.Equiv A C := by
  have ht : IsTautology ((A.iff B).imp ((B.iff C).imp (A.iff C))) := by
    intro val; simp only [propEval_imp, propEval_iff]
    cases propEval val A <;> cases propEval val B <;> cases propEval val C <;> rfl
  exact .mp h₂ (.mp h₁ (.taut ht))

/-- Transport provability left-to-right across `Qfs.Equiv`. -/
theorem Qfs.of_equiv_left {Γ : List Ty} {A B : QfProp L Γ}
    (heq : Qfs.Equiv A B) (hA : Qfs A) : Qfs B := by
  have ht : IsTautology ((A.iff B).imp (A.imp B)) := by
    intro val; simp only [propEval_imp, propEval_iff]
    cases propEval val A <;> cases propEval val B <;> rfl
  exact .mp hA (.mp heq (.taut ht))

/-- Transport provability right-to-left across `Qfs.Equiv`. -/
theorem Qfs.of_equiv_right {Γ : List Ty} {A B : QfProp L Γ}
    (heq : Qfs.Equiv A B) (hB : Qfs B) : Qfs A :=
  Qfs.of_equiv_left (Qfs.equiv_symm heq) hB

/-- Congruence of `Qfs.Equiv` for disjunction. -/
theorem Qfs.equiv_or {Γ : List Ty} {A₁ A₂ B₁ B₂ : QfProp L Γ}
    (hA : Qfs.Equiv A₁ A₂) (hB : Qfs.Equiv B₁ B₂) :
    Qfs.Equiv (A₁.or B₁) (A₂.or B₂) := by
  have ht : IsTautology ((A₁.iff A₂).imp ((B₁.iff B₂).imp ((A₁.or B₁).iff (A₂.or B₂)))) := by
    intro val; simp only [propEval_imp, propEval_iff, propEval]
    cases propEval val A₁ <;> cases propEval val A₂ <;>
      cases propEval val B₁ <;> cases propEval val B₂ <;> rfl
  exact .mp hB (.mp hA (.taut ht))

/-- Congruence of `Qfs.Equiv` for conjunction. -/
theorem Qfs.equiv_and {Γ : List Ty} {A₁ A₂ B₁ B₂ : QfProp L Γ}
    (hA : Qfs.Equiv A₁ A₂) (hB : Qfs.Equiv B₁ B₂) :
    Qfs.Equiv (A₁.and B₁) (A₂.and B₂) := by
  have ht : IsTautology ((A₁.iff A₂).imp ((B₁.iff B₂).imp ((A₁.and B₁).iff (A₂.and B₂)))) := by
    intro val; simp only [propEval_imp, propEval_iff, propEval_and]
    cases propEval val A₁ <;> cases propEval val A₂ <;>
      cases propEval val B₁ <;> cases propEval val B₂ <;> rfl
  exact .mp hB (.mp hA (.taut ht))

/-- Congruence of `Qfs.Equiv` for negation. -/
theorem Qfs.equiv_not {Γ : List Ty} {A₁ A₂ : QfProp L Γ} (hA : Qfs.Equiv A₁ A₂) :
    Qfs.Equiv A₁.not A₂.not := by
  have ht : IsTautology ((A₁.iff A₂).imp (A₁.not.iff A₂.not)) := by
    intro val; simp only [propEval_imp, propEval_iff, propEval]
    cases propEval val A₁ <;> cases propEval val A₂ <;> rfl
  exact .mp hA (.taut ht)

/-- Propositional cut in `Qfs`: from `D₁ ∨ C` and `D₂ ∨ ¬C`, infer `D₁ ∨ D₂`. -/
theorem Qfs.propositional_cut {Γ : List Ty} {D₁ D₂ C : QfProp L Γ}
    (h₁ : Qfs (D₁.or C)) (h₂ : Qfs (D₂.or C.not)) : Qfs (D₁.or D₂) := by
  have ht : IsTautology ((D₁.or C).imp ((D₂.or C.not).imp (D₁.or D₂))) := by
    intro val; simp only [propEval_imp, propEval]
    cases propEval val D₁ <;> cases propEval val D₂ <;> cases propEval val C <;> rfl
  exact .mp h₂ (.mp h₁ (.taut ht))

/-- Propositional disjunction-of-list equivalence under list permutation. -/
theorem Qfs.disj_perm {Γ : List Ty} {l₁ l₂ : List (QfProp L Γ)} (h : l₁.Perm l₂) :
    Qfs.Equiv (QfProp.disj l₁) (QfProp.disj l₂) := by
  refine .taut (fun val ↦ ?_)
  rw [propEval_iff, beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  rw [propEval_disj_eq_true, propEval_disj_eq_true]
  exact ⟨fun ⟨A, hA, hv⟩ ↦ ⟨A, h.subset hA, hv⟩, fun ⟨A, hA, hv⟩ ↦ ⟨A, h.symm.subset hA, hv⟩⟩

/-- Disjunction of an appended list is equivalent to the disjunction of the two parts. -/
theorem Qfs.disj_append {Γ : List Ty} (l₁ l₂ : List (QfProp L Γ)) :
    Qfs.Equiv (QfProp.disj (l₁ ++ l₂)) ((QfProp.disj l₁).or (QfProp.disj l₂)) := by
  refine .taut (fun val ↦ ?_)
  rw [propEval_iff, beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [propEval_disj_eq_true, propEval, Bool.or_eq_true, List.mem_append]
  constructor
  · rintro ⟨A, hA | hA, hv⟩
    · exact Or.inl ⟨A, hA, hv⟩
    · exact Or.inr ⟨A, hA, hv⟩
  · rintro (⟨A, hA, hv⟩ | ⟨A, hA, hv⟩)
    · exact ⟨A, Or.inl hA, hv⟩
    · exact ⟨A, Or.inr hA, hv⟩

/-- Pointwise equivalence of two lists yields `Qfs.Equiv` of their disjunctions. -/
theorem Qfs.disj_equiv_of_forall₂ {Γ : List Ty} {l₁ l₂ : List (QfProp L Γ)}
    (h : List.Forall₂ Qfs.Equiv l₁ l₂) :
    Qfs.Equiv (QfProp.disj l₁) (QfProp.disj l₂) := by
  induction h with
  | nil => exact Qfs.equiv_refl _
  | @cons a b l₁' l₂' hhead _ ih =>
    have heq₁ : Qfs.Equiv (QfProp.disj (a :: l₁')) ((QfProp.disj [a]).or (QfProp.disj l₁')) :=
      Qfs.disj_append [a] l₁'
    have heq₂ : Qfs.Equiv (QfProp.disj (b :: l₂')) ((QfProp.disj [b]).or (QfProp.disj l₂')) :=
      Qfs.disj_append [b] l₂'
    exact Qfs.equiv_trans heq₁ (Qfs.equiv_trans (Qfs.equiv_or hhead ih) (Qfs.equiv_symm heq₂))

/-- Disjunction of a sublist implies disjunction of the superlist. -/
theorem Qfs.disj_imp_of_subset {Γ : List Ty} {l₁ l₂ : List (QfProp L Γ)}
    (h : ∀ A ∈ l₁, A ∈ l₂) :
    Qfs ((QfProp.disj l₁).imp (QfProp.disj l₂)) := by
  refine .taut (fun val ↦ ?_)
  rw [propEval_imp]
  cases hv : propEval val (QfProp.disj l₁) with
  | false => simp
  | true =>
    obtain ⟨A, hA, hAv⟩ := (propEval_disj_eq_true val l₁).mp hv
    have h2 : propEval val (QfProp.disj l₂) = true :=
      (propEval_disj_eq_true val l₂).mpr ⟨A, h A hA, hAv⟩
    simp [h2]

/-- Single-element implication into a disjunction of a list. -/
theorem Qfs.imp_disj_of_mem {Γ : List Ty} {A : QfProp L Γ} {l : List (QfProp L Γ)}
    (h : A ∈ l) :
    Qfs (A.imp (QfProp.disj l)) :=
  Qfs.disj_imp_of_subset (l₁ := [A]) (fun _ hB ↦ by simp only [List.mem_singleton] at hB; rwa [hB])

/-- Combining two implications into a disjunction of concatenated lists. -/
theorem Qfs.imp_disj_or {Γ : List Ty} {A B C D : QfProp L Γ}
    (h₁ : Qfs (A.imp C)) (h₂ : Qfs (B.imp D)) :
    Qfs ((A.or B).imp (C.or D)) := by
  have ht : IsTautology ((A.imp C).imp ((B.imp D).imp ((A.or B).imp (C.or D)))) := by
    intro val; simp only [propEval_imp, propEval]
    cases propEval val A <;> cases propEval val B <;>
      cases propEval val C <;> cases propEval val D <;> rfl
  exact .mp h₂ (.mp h₁ (.taut ht))

end Papers.arxiv_2603_14933
