module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Closure Semantics for Weak
   Modal Logics: Completeness and Representations", arXiv:2610.01433,
   https://arxiv.org/abs/2610.01433v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs

/-!
# Modal Syntax, Closure Frames, Closure Models, and Satisfaction

This module formalizes the modal formula syntax and core possible-world semantics of Section 2
(`main.tex:118-166`) of Yuki Nishimura, *Closure Semantics for Weak Modal Logics: Completeness and
Representations* (`arXiv:2610.01433v2`), under standard Lean axioms.

Because closure semantics interprets $\Box \varphi$ syntactically via membership
$\varphi \in \mathrm{cl}(G(w))$ without assuming replacement of equivalents, the exact primitive
syntax $\varphi ::= p \mid \top \mid \neg \varphi \mid \varphi \to \varphi \mid \Box \varphi$
is formalized directly (`Formula`), with $\bot, \land, \lor, \leftrightarrow, \Diamond$ defined as
syntactic abbreviations and bridged to `ModalFormula` via `Formula.toModalFormula`.

## Main declarations

- `Formula`, `Formula.bot`, `Formula.and`, `Formula.or`, `Formula.iff`, `Formula.dia`,
  `Formula.conjList`, `Formula.subst`, `Formula.propEval`, `Formula.IsTautology`,
  `Formula.toModalFormula`, `Formula.axM`, `Formula.axC`, `Formula.axN`, `Formula.axK`: modal
  syntax, abbreviations, uniform substitution, classical propositional tautologies, canonical
  `ModalFormula` translation, and modal axiom schemata instances.
- `idClosure`, `ClosureFrame`, `ClosureModel`, `ClosureFrame.IsFinite`, `ClosureModel.IsFinite`,
  `ClosureModel.Satisfies`, `ClosureModel.SatisfiesSet`, `ClosureModel.truthSet`,
  `ClosureModel.Valid`, `ClosureFrame.Valid`, `IsValid`, `Entails`, `EntailsOnClass`,
  `ClosureFrame.logic`, `ClosureModel.logic`: closure frames and models, satisfaction, truth sets,
  validity, and semantic consequence.

## Source correspondence

- Section 2, Definitions at `main.tex:118-166`: `Formula`,
  `ClosureFrame`, `ClosureModel`, `ClosureFrame.IsFinite`, `ClosureModel.IsFinite`,
  `ClosureModel.Satisfies`, `ClosureModel.SatisfiesSet`, `ClosureModel.Valid`,
  `ClosureFrame.Valid`, `IsValid`, `Entails`, `EntailsOnClass`, `ClosureFrame.logic`,
  `ClosureModel.logic`.
- Figure 2 (`\label{fig:axiom-and-rules}`, `main.tex:234-250`): `Formula.axM`, `Formula.axC`,
  `Formula.axN`, `Formula.axK`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01433

universe u w

/-! ### Modal Syntax, Abbreviations, Substitution, and Classical Tautologies -/

/-- Modal formulas $\mathbf{MF}$ over a type `K` of propositional variables, generated inductively
by propositional variables, verum $\top$, negation $\neg$, implication $\to$, and necessity
$\Box$. -/
inductive Formula (K : Type u) : Type u
  /-- Propositional variable $p \in \mathbf{Prop}$. -/
  | var (p : K) : Formula K
  /-- Propositional constant $\top$. -/
  | top : Formula K
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : Formula K) : Formula K
  /-- Material implication $\varphi \to \psi$. -/
  | imp (φ ψ : Formula K) : Formula K
  /-- Modal necessity $\Box \varphi$. -/
  | box (φ : Formula K) : Formula K
  deriving DecidableEq

namespace Formula

/-- `Formula K` is inhabited by $\top$. -/
instance instInhabited (K : Type u) : Inhabited (Formula K) := ⟨.top⟩

/-- `Formula K` is nontrivial ($\top \ne \neg \top$). -/
instance instNontrivial (K : Type u) : Nontrivial (Formula K) :=
  ⟨⟨.top, .neg .top, by rintro ⟨⟩⟩⟩

variable {K : Type u}

/-- Syntactic abbreviation $\bot := \neg \top$. -/
def bot : Formula K := .neg .top

lemma bot_def : (bot : Formula K) = .neg .top := by rfl

/-- Syntactic abbreviation $\varphi \land \psi := \neg (\varphi \to \neg \psi)$. -/
def and (φ ψ : Formula K) : Formula K := .neg (.imp φ (.neg ψ))

lemma and_def (φ ψ : Formula K) : φ.and ψ = .neg (.imp φ (.neg ψ)) := by rfl

@[simp, grind =]
theorem and_inj {φ₁ ψ₁ φ₂ ψ₂ : Formula K} :
    φ₁.and ψ₁ = φ₂.and ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  simp [and_def]

@[simp] theorem and_ne_imp (φ ψ χ θ : Formula K) : φ.and ψ ≠ χ.imp θ := by
  rw [and_def]; rintro ⟨⟩
@[simp] theorem imp_ne_and (φ ψ χ θ : Formula K) : φ.imp ψ ≠ χ.and θ := by
  rw [and_def]; rintro ⟨⟩
@[simp] theorem and_ne_top (φ ψ : Formula K) : φ.and ψ ≠ .top := by
  rw [and_def]; rintro ⟨⟩
@[simp] theorem and_ne_var (φ ψ : Formula K) (p : K) : φ.and ψ ≠ .var p := by
  rw [and_def]; rintro ⟨⟩
@[simp] theorem and_ne_box (φ ψ χ : Formula K) : φ.and ψ ≠ .box χ := by
  rw [and_def]; rintro ⟨⟩

/-- Syntactic abbreviation $\varphi \lor \psi := \neg \varphi \to \psi$. -/
def or (φ ψ : Formula K) : Formula K := .imp (.neg φ) ψ

lemma or_def (φ ψ : Formula K) : φ.or ψ = .imp (.neg φ) ψ := by rfl

/-- Syntactic abbreviation $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : Formula K) : Formula K := (φ.imp ψ).and (ψ.imp φ)

lemma iff_def (φ ψ : Formula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Dual modal abbreviation $\Diamond \varphi := \neg \Box \neg \varphi$. -/
def dia (φ : Formula K) : Formula K := .neg (.box (.neg φ))

lemma dia_def (φ : Formula K) : φ.dia = .neg (.box (.neg φ)) := by rfl

/-- Finite conjunction $\gamma_1 \land \cdots \land \gamma_n$ of a list of formulas, equal to
$\top$ on the empty list. -/
def conjList : List (Formula K) → Formula K
  | [] => .top
  | γ :: l => γ.and (conjList l)

lemma conjList_def (l : List (Formula K)) :
    conjList l = match l with | [] => .top | γ :: tl => γ.and (conjList tl) := by
  cases l <;> rfl

@[simp, grind =]
theorem conjList_nil : conjList ([] : List (Formula K)) = .top := by rfl

@[simp, grind =]
theorem conjList_cons (γ : Formula K) (l : List (Formula K)) :
    conjList (γ :: l) = γ.and (conjList l) := by rfl

/-- Uniform simultaneous substitution extending `σ : K → Formula K` to all modal formulas. -/
def subst (σ : K → Formula K) : Formula K → Formula K
  | .var p => σ p
  | .top => .top
  | .neg φ => .neg (subst σ φ)
  | .imp φ ψ => .imp (subst σ φ) (subst σ ψ)
  | .box φ => .box (subst σ φ)

lemma subst_def (σ : K → Formula K) (φ : Formula K) :
    φ.subst σ = match φ with
      | .var p => σ p | .top => .top | .neg ψ => .neg (ψ.subst σ)
      | .imp ψ χ => .imp (ψ.subst σ) (χ.subst σ) | .box ψ => .box (ψ.subst σ) := by
  cases φ <;> rfl

@[simp, grind =] theorem subst_var (σ : K → Formula K) (p : K) : (var p).subst σ = σ p := by rfl
@[simp, grind =] theorem subst_top (σ : K → Formula K) : (top : Formula K).subst σ = .top := by rfl
@[simp, grind =] theorem subst_neg (σ : K → Formula K) (φ : Formula K) :
    φ.neg.subst σ = (φ.subst σ).neg := by rfl
@[simp, grind =] theorem subst_imp (σ : K → Formula K) (φ ψ : Formula K) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := by rfl
@[simp, grind =] theorem subst_box (σ : K → Formula K) (φ : Formula K) :
    φ.box.subst σ = (φ.subst σ).box := by rfl
@[simp, grind =] theorem subst_bot (σ : K → Formula K) : (bot : Formula K).subst σ = .bot := by rfl
@[simp, grind =] theorem subst_and (σ : K → Formula K) (φ ψ : Formula K) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := by rfl
@[simp, grind =] theorem subst_or (σ : K → Formula K) (φ ψ : Formula K) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := by rfl
@[simp, grind =] theorem subst_iff (σ : K → Formula K) (φ ψ : Formula K) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := by rfl
@[simp, grind =] theorem subst_dia (σ : K → Formula K) (φ : Formula K) :
    φ.dia.subst σ = (φ.subst σ).dia := by rfl

@[simp]
theorem subst_id (φ : Formula K) : φ.subst var = φ := by
  induction φ <;> simp [*]

theorem subst_comp (τ σ : K → Formula K) (φ : Formula K) :
    (φ.subst σ).subst τ = φ.subst (fun p ↦ (σ p).subst τ) := by
  induction φ <;> simp [*]

/-- Truth-table evaluation of a modal formula treating variables via `v : K → Bool` and boxed
formulas $\Box \psi$ as propositional atoms via `bBox : Formula K → Bool`. -/
def propEval (v : K → Bool) (bBox : Formula K → Bool) : Formula K → Bool
  | .var p => v p
  | .top => true
  | .neg φ => !(propEval v bBox φ)
  | .imp φ ψ => !(propEval v bBox φ) || propEval v bBox ψ
  | .box φ => bBox φ

lemma propEval_def (v : K → Bool) (bBox : Formula K → Bool) (φ : Formula K) :
    φ.propEval v bBox = match φ with
      | .var p => v p | .top => true | .neg ψ => !(ψ.propEval v bBox)
      | .imp ψ χ => !(ψ.propEval v bBox) || χ.propEval v bBox | .box ψ => bBox ψ := by
  cases φ <;> rfl

@[simp, grind =] theorem propEval_var (v : K → Bool) (bBox : Formula K → Bool) (p : K) :
    (var p).propEval v bBox = v p := by rfl
@[simp, grind =] theorem propEval_top (v : K → Bool) (bBox : Formula K → Bool) :
    (top : Formula K).propEval v bBox = true := by rfl
@[simp, grind =] theorem propEval_neg (v : K → Bool) (bBox : Formula K → Bool) (φ : Formula K) :
    φ.neg.propEval v bBox = !(φ.propEval v bBox) := by rfl
@[simp, grind =] theorem propEval_imp (v : K → Bool) (bBox : Formula K → Bool) (φ ψ : Formula K) :
    (φ.imp ψ).propEval v bBox = (!(φ.propEval v bBox) || ψ.propEval v bBox) := by rfl
@[simp, grind =] theorem propEval_box (v : K → Bool) (bBox : Formula K → Bool) (φ : Formula K) :
    φ.box.propEval v bBox = bBox φ := by rfl
@[simp, grind =] theorem propEval_bot (v : K → Bool) (bBox : Formula K → Bool) :
    (bot : Formula K).propEval v bBox = false := by rfl

@[simp, grind =]
theorem propEval_and (v : K → Bool) (bBox : Formula K → Bool) (φ ψ : Formula K) :
    (φ.and ψ).propEval v bBox = (φ.propEval v bBox && ψ.propEval v bBox) := by
  rw [and_def, propEval_neg, propEval_imp, propEval_neg]
  cases φ.propEval v bBox <;> cases ψ.propEval v bBox <;> rfl

@[simp, grind =]
theorem propEval_or (v : K → Bool) (bBox : Formula K → Bool) (φ ψ : Formula K) :
    (φ.or ψ).propEval v bBox = (φ.propEval v bBox || ψ.propEval v bBox) := by
  rw [or_def, propEval_imp, propEval_neg]
  cases φ.propEval v bBox <;> cases ψ.propEval v bBox <;> rfl

@[simp, grind =]
theorem propEval_iff (v : K → Bool) (bBox : Formula K → Bool) (φ ψ : Formula K) :
    (φ.iff ψ).propEval v bBox = (φ.propEval v bBox == ψ.propEval v bBox) := by
  rw [iff_def, propEval_and, propEval_imp, propEval_imp]
  cases φ.propEval v bBox <;> cases ψ.propEval v bBox <;> rfl

@[simp, grind =]
theorem propEval_dia (v : K → Bool) (bBox : Formula K → Bool) (φ : Formula K) :
    φ.dia.propEval v bBox = !(bBox φ.neg) := by rfl

theorem propEval_conjList (v : K → Bool) (bBox : Formula K → Bool) (l : List (Formula K)) :
    (conjList l).propEval v bBox = true ↔ ∀ γ ∈ l, γ.propEval v bBox = true := by
  induction l with
  | nil => simp
  | cons γ tl ih => simp [ih]

/-- A modal formula is a classical tautology if it evaluates to `true` under every truth-value
assignment to propositional variables and boxed subformulas. -/
def IsTautology (φ : Formula K) : Prop :=
  ∀ (v : K → Bool) (bBox : Formula K → Bool), φ.propEval v bBox = true

lemma isTautology_def (φ : Formula K) :
    φ.IsTautology =
      ∀ (v : K → Bool) (bBox : Formula K → Bool), φ.propEval v bBox = true := by rfl

@[simp, grind =]
theorem isTautology_iff {φ : Formula K} :
    φ.IsTautology ↔ ∀ (v : K → Bool) (bBox : Formula K → Bool), φ.propEval v bBox = true := by
  rfl

/-- Uniform substitution preserves classical tautologies. -/
theorem IsTautology.subst {φ : Formula K} (h : φ.IsTautology) (σ : K → Formula K) :
    (φ.subst σ).IsTautology := by
  intro v bBox
  have heval : ∀ ψ : Formula K,
      (ψ.subst σ).propEval v bBox =
        ψ.propEval (fun p ↦ (σ p).propEval v bBox) (fun χ ↦ bBox (χ.subst σ)) := by
    intro ψ
    induction ψ with
    | var _ | top | box _ => rfl
    | neg _ ih => simp [ih]
    | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  rw [heval φ]
  exact h _ _

/-- Modus ponens preserves classical tautologies. -/
theorem IsTautology.mp {φ ψ : Formula K} (h1 : (φ.imp ψ).IsTautology) (h2 : φ.IsTautology) :
    ψ.IsTautology := by
  intro v bBox
  have := h1 v bBox
  rw [propEval_imp, h2 v bBox] at this
  simpa using this

/-- Translation of `Formula K` into the shared `ModalFormula K` syntax (for interoperability with
relational Kripke and Scott–Montague neighborhood semantics). -/
def toModalFormula : Formula K → ModalFormula K
  | .var p => .var p
  | .top => .top
  | .neg φ => .neg φ.toModalFormula
  | .imp φ ψ => .or (.neg φ.toModalFormula) ψ.toModalFormula
  | .box φ => .box φ.toModalFormula

lemma toModalFormula_def (φ : Formula K) :
    φ.toModalFormula = match φ with
      | .var p => .var p | .top => .top | .neg ψ => .neg ψ.toModalFormula
      | .imp ψ χ => .or (.neg ψ.toModalFormula) χ.toModalFormula
      | .box ψ => .box ψ.toModalFormula := by
  cases φ <;> rfl

@[simp, grind =] theorem toModalFormula_var (p : K) : (var p).toModalFormula = .var p := by rfl
@[simp, grind =] theorem toModalFormula_top : (top : Formula K).toModalFormula = .top := by rfl
@[simp, grind =] theorem toModalFormula_neg (φ : Formula K) :
    φ.neg.toModalFormula = .neg φ.toModalFormula := by rfl
@[simp, grind =] theorem toModalFormula_imp (φ ψ : Formula K) :
    (φ.imp ψ).toModalFormula = .or (.neg φ.toModalFormula) ψ.toModalFormula := by rfl
@[simp, grind =] theorem toModalFormula_box (φ : Formula K) :
    φ.box.toModalFormula = .box φ.toModalFormula := by rfl

/-- Instance $\Box(\varphi \land \psi) \to (\Box \varphi \land \Box \psi)$ of schema $\mathsf{M}$.
-/
def axM (φ ψ : Formula K) : Formula K := ((φ.and ψ).box).imp (φ.box.and ψ.box)
lemma axM_def (φ ψ : Formula K) : φ.axM ψ = ((φ.and ψ).box).imp (φ.box.and ψ.box) := by rfl
@[simp] theorem subst_axM (σ : K → Formula K) (φ ψ : Formula K) :
    (φ.axM ψ).subst σ = (φ.subst σ).axM (ψ.subst σ) := by
  simp [axM_def]

/-- Instance $(\Box \varphi \land \Box \psi) \to \Box(\varphi \land \psi)$ of schema $\mathsf{C}$.
-/
def axC (φ ψ : Formula K) : Formula K := (φ.box.and ψ.box).imp ((φ.and ψ).box)
lemma axC_def (φ ψ : Formula K) : φ.axC ψ = (φ.box.and ψ.box).imp ((φ.and ψ).box) := by rfl
@[simp] theorem subst_axC (σ : K → Formula K) (φ ψ : Formula K) :
    (φ.axC ψ).subst σ = (φ.subst σ).axC (ψ.subst σ) := by
  simp [axC_def]

/-- Axiom $\mathsf{N} : \Box \top$. -/
def axN : Formula K := Formula.top.box
lemma axN_def : (axN : Formula K) = Formula.top.box := by rfl
@[simp] theorem subst_axN (σ : K → Formula K) : (axN : Formula K).subst σ = axN := by
  simp [axN_def]

/-- Instance $\Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$ of schema $\mathsf{K}$. -/
def axK (φ ψ : Formula K) : Formula K := ((φ.imp ψ).box).imp (φ.box.imp ψ.box)
lemma axK_def (φ ψ : Formula K) : φ.axK ψ = ((φ.imp ψ).box).imp (φ.box.imp ψ.box) := by rfl
@[simp] theorem subst_axK (σ : K → Formula K) (φ ψ : Formula K) :
    (φ.axK ψ).subst σ = (φ.subst σ).axK (ψ.subst σ) := by
  simp [axK_def]

end Formula

/-! ### Closure Frames, Closure Models, Satisfaction, and Semantic Consequence -/

/-- The identity closure operator $\mathrm{id}(\Gamma) = \Gamma$ on sets of modal formulas. -/
def idClosure {K : Type u} (Γ : Set (Formula K)) : Set (Formula K) := Γ

lemma idClosure_def {K : Type u} (Γ : Set (Formula K)) : idClosure Γ = Γ := by rfl

@[simp, grind =]
theorem idClosure_apply {K : Type u} (Γ : Set (Formula K)) : idClosure Γ = Γ := by rfl

/-- A closure frame $\mathcal{F} = (W, G, \mathrm{cl})$ on a nonempty world type `W`, consisting of
a generator `gen : W → Set (Formula K)` and a closure operation
`cl : Set (Formula K) → Set (Formula K)`. -/
@[ext]
structure ClosureFrame (K : Type u) (W : Type w) where
  /-- The set of possible worlds $W$ is nonempty. -/
  [nonempty : Nonempty W]
  /-- Generator $G : W \to \mathcal{P}(\mathbf{MF})$ assigning a set of formulas to each world. -/
  gen : W → Set (Formula K)
  /-- Closure map $\mathrm{cl} : \mathcal{P}(\mathbf{MF}) \to \mathcal{P}(\mathbf{MF})$. -/
  cl : Set (Formula K) → Set (Formula K)

/-- A closure model $\mathcal{M} = (\mathcal{F}, V)$ consisting of a closure frame `F` and an atomic
valuation `val : K → Set W`. -/
@[ext]
structure ClosureModel (K : Type u) (W : Type w) extends ClosureFrame K W where
  /-- Valuation $V : \mathbf{Prop} \to \mathcal{P}(W)$. -/
  val : K → Set W

namespace ClosureFrame

variable {K : Type u} {W : Type w}

/-- A closure frame is finite if its world type `W` is finite and every generator set `F.gen x` is
finite. -/
def IsFinite (F : ClosureFrame K W) : Prop :=
  Finite W ∧ ∀ x : W, (F.gen x).Finite

lemma isFinite_def (F : ClosureFrame K W) :
    F.IsFinite = (Finite W ∧ ∀ x : W, (F.gen x).Finite) := by rfl

@[simp, grind =]
theorem isFinite_iff {F : ClosureFrame K W} :
    F.IsFinite ↔ Finite W ∧ ∀ x : W, (F.gen x).Finite := by rfl

end ClosureFrame

namespace ClosureModel

variable {K : Type u} {W : Type w}

/-- A closure model is finite if its underlying closure frame is finite. -/
def IsFinite (M : ClosureModel K W) : Prop :=
  M.toClosureFrame.IsFinite

lemma isFinite_def (M : ClosureModel K W) : M.IsFinite = M.toClosureFrame.IsFinite := by rfl

@[simp, grind =]
theorem isFinite_iff {M : ClosureModel K W} :
    M.IsFinite ↔ Finite W ∧ ∀ x : W, (M.gen x).Finite := by rfl

/-- Satisfaction relation $\mathcal{M}, w \models \varphi$ in a closure model. -/
def Satisfies (M : ClosureModel K W) (w : W) : Formula K → Prop
  | .var p => w ∈ M.val p
  | .top => True
  | .neg φ => ¬ Satisfies M w φ
  | .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | .box φ => φ ∈ M.cl (M.gen w)

lemma satisfies_def (M : ClosureModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ = match φ with
      | .var p => w ∈ M.val p | .top => True | .neg ψ => ¬ M.Satisfies w ψ
      | .imp ψ χ => M.Satisfies w ψ → M.Satisfies w χ | .box ψ => ψ ∈ M.cl (M.gen w) := by
  cases φ <;> rfl

@[simp, grind =] theorem satisfies_var (M : ClosureModel K W) (w : W) (p : K) :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := by rfl
@[simp] theorem satisfies_top (M : ClosureModel K W) (w : W) : M.Satisfies w .top := trivial
@[simp, grind =] theorem satisfies_neg (M : ClosureModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := by rfl
@[simp, grind =] theorem satisfies_imp (M : ClosureModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by rfl
@[simp, grind =] theorem satisfies_box (M : ClosureModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.box ↔ φ ∈ M.cl (M.gen w) := by rfl

@[simp]
theorem satisfies_bot (M : ClosureModel K W) (w : W) : ¬ M.Satisfies w .bot := by
  simp [Formula.bot_def]

@[simp, grind =]
theorem satisfies_and (M : ClosureModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by
  classical simp only [Formula.and_def, satisfies_neg, satisfies_imp]; tauto

@[simp, grind =]
theorem satisfies_or (M : ClosureModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  classical simp only [Formula.or_def, satisfies_imp, satisfies_neg]; tauto

@[simp, grind =]
theorem satisfies_iff (M : ClosureModel K W) (w : W) (φ ψ : Formula K) :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]; tauto

@[simp, grind =]
theorem satisfies_dia (M : ClosureModel K W) (w : W) (φ : Formula K) :
    M.Satisfies w φ.dia ↔ φ.neg ∉ M.cl (M.gen w) := by
  simp [Formula.dia_def]

@[simp, grind =]
theorem satisfies_conjList (M : ClosureModel K W) (w : W) (l : List (Formula K)) :
    M.Satisfies w (Formula.conjList l) ↔ ∀ γ ∈ l, M.Satisfies w γ := by
  induction l with
  | nil => simp
  | cons γ tl ih => simp [ih]

/-- Set satisfaction $\mathcal{M}, w \models \Gamma$: every formula $\gamma \in \Gamma$ holds at
$w$. -/
def SatisfiesSet (M : ClosureModel K W) (w : W) (Γ : Set (Formula K)) : Prop :=
  ∀ γ ∈ Γ, M.Satisfies w γ

lemma satisfiesSet_def (M : ClosureModel K W) (w : W) (Γ : Set (Formula K)) :
    M.SatisfiesSet w Γ = ∀ γ ∈ Γ, M.Satisfies w γ := by rfl

@[simp, grind =]
theorem satisfiesSet_iff {M : ClosureModel K W} {w : W} {Γ : Set (Formula K)} :
    M.SatisfiesSet w Γ ↔ ∀ γ ∈ Γ, M.Satisfies w γ := by rfl

/-- Truth set $\llbracket \varphi \rrbracket_{\mathcal{M}} = \{w \in W \mid \mathcal{M}, w \models
\varphi\}$ of a formula $\varphi$ in a closure model. -/
def truthSet (M : ClosureModel K W) (φ : Formula K) : Set W :=
  {w : W | M.Satisfies w φ}

lemma truthSet_def (M : ClosureModel K W) (φ : Formula K) :
    M.truthSet φ = {w : W | M.Satisfies w φ} := by rfl

@[simp, grind =]
theorem mem_truthSet_iff {M : ClosureModel K W} {φ : Formula K} {w : W} :
    w ∈ M.truthSet φ ↔ M.Satisfies w φ := by rfl

@[simp, grind =] theorem truthSet_var (M : ClosureModel K W) (p : K) :
    M.truthSet (.var p) = M.val p := by rfl
@[simp, grind =] theorem truthSet_top (M : ClosureModel K W) :
    M.truthSet .top = Set.univ := by rfl
@[simp, grind =] theorem truthSet_neg (M : ClosureModel K W) (φ : Formula K) :
    M.truthSet φ.neg = (M.truthSet φ)ᶜ := by rfl

@[simp, grind =]
theorem truthSet_imp (M : ClosureModel K W) (φ ψ : Formula K) :
    M.truthSet (φ.imp ψ) = (M.truthSet φ)ᶜ ∪ M.truthSet ψ := by
  classical ext w; simp [imp_iff_not_or]

@[simp, grind =]
theorem truthSet_and (M : ClosureModel K W) (φ ψ : Formula K) :
    M.truthSet (φ.and ψ) = M.truthSet φ ∩ M.truthSet ψ := by
  ext w; simp

/-- Model validity $\mathcal{M} \models \varphi$: $\mathcal{M}, w \models \varphi$ for all
$w \in W$. -/
def Valid (M : ClosureModel K W) (φ : Formula K) : Prop :=
  ∀ w : W, M.Satisfies w φ

lemma valid_def (M : ClosureModel K W) (φ : Formula K) :
    M.Valid φ = ∀ w : W, M.Satisfies w φ := by rfl

@[simp, grind =]
theorem valid_iff {M : ClosureModel K W} {φ : Formula K} :
    M.Valid φ ↔ ∀ w : W, M.Satisfies w φ := by rfl

theorem valid_iff_truthSet_eq_univ {M : ClosureModel K W} {φ : Formula K} :
    M.Valid φ ↔ M.truthSet φ = Set.univ := by
  simp [Set.eq_univ_iff_forall]

/-- The logic $\mathsf{Log}(\mathcal{M}) = \{\varphi \in \mathbf{MF} \mid \mathcal{M} \models
\varphi\}$ of a closure model. -/
def logic (M : ClosureModel K W) : Set (Formula K) :=
  {φ : Formula K | M.Valid φ}

lemma logic_def (M : ClosureModel K W) : M.logic = {φ : Formula K | M.Valid φ} := by rfl

@[simp, grind =]
theorem mem_logic_iff {M : ClosureModel K W} {φ : Formula K} :
    φ ∈ M.logic ↔ M.Valid φ := by rfl

/-- Every classical propositional tautology holds at every world of every closure model. -/
theorem satisfies_of_isTautology (M : ClosureModel K W) (w : W) {φ : Formula K}
    (hφ : φ.IsTautology) : M.Satisfies w φ := by
  classical
  let v : K → Bool := fun p ↦ decide (w ∈ M.val p)
  let bBox : Formula K → Bool := fun ψ ↦ decide (ψ ∈ M.cl (M.gen w))
  have hagree : ∀ ψ : Formula K, ψ.propEval v bBox = true ↔ M.Satisfies w ψ := by
    intro ψ
    induction ψ with
    | var p => simp [v]
    | top => simp
    | neg χ ih =>
      simp only [Formula.propEval_neg, Bool.not_eq_true', satisfies_neg]
      rw [← ih, Bool.eq_false_iff]
    | imp χ₁ χ₂ ih₁ ih₂ =>
      simp only [Formula.propEval_imp, Bool.or_eq_true, Bool.not_eq_true', satisfies_imp]
      rw [← ih₁, ← ih₂, Bool.eq_false_iff]
      tauto
    | box χ => simp [bBox]
  exact (hagree φ).mp (hφ v bBox)

end ClosureModel

namespace ClosureFrame

variable {K : Type u} {W : Type w}

/-- Bundle a closure frame `F` and a valuation `V : K → Set W` into a closure model `(F, V)`. -/
def withVal (F : ClosureFrame K W) (V : K → Set W) : ClosureModel K W :=
  { toClosureFrame := F, val := V }

lemma withVal_def (F : ClosureFrame K W) (V : K → Set W) :
    F.withVal V = { toClosureFrame := F, val := V } := by rfl

@[simp] theorem withVal_toClosureFrame (F : ClosureFrame K W) (V : K → Set W) :
    (F.withVal V).toClosureFrame = F := by rfl
theorem withVal_gen (F : ClosureFrame K W) (V : K → Set W) :
    (F.withVal V).gen = F.gen := by rfl
theorem withVal_cl (F : ClosureFrame K W) (V : K → Set W) :
    (F.withVal V).cl = F.cl := by rfl
@[simp] theorem withVal_val (F : ClosureFrame K W) (V : K → Set W) :
    (F.withVal V).val = V := by rfl
@[simp] theorem withVal_self (M : ClosureModel K W) :
    M.toClosureFrame.withVal M.val = M := by rfl

/-- Frame validity $\mathcal{F} \models \varphi$: $(\mathcal{F}, V), w \models \varphi$ for every
valuation `V` and world `w`. -/
def Valid (F : ClosureFrame K W) (φ : Formula K) : Prop :=
  ∀ (V : K → Set W) (w : W), (F.withVal V).Satisfies w φ

lemma valid_def (F : ClosureFrame K W) (φ : Formula K) :
    F.Valid φ = ∀ (V : K → Set W) (w : W), (F.withVal V).Satisfies w φ := by rfl

@[simp, grind =]
theorem valid_iff {F : ClosureFrame K W} {φ : Formula K} :
    F.Valid φ ↔ ∀ (V : K → Set W) (w : W), (F.withVal V).Satisfies w φ := by rfl

/-- The logic $\mathsf{Log}(\mathcal{F}) = \{\varphi \in \mathbf{MF} \mid \mathcal{F} \models
\varphi\}$ of a closure frame. -/
def logic (F : ClosureFrame K W) : Set (Formula K) :=
  {φ : Formula K | F.Valid φ}

lemma logic_def (F : ClosureFrame K W) : F.logic = {φ : Formula K | F.Valid φ} := by rfl

@[simp, grind =]
theorem mem_logic_iff {F : ClosureFrame K W} {φ : Formula K} :
    φ ∈ F.logic ↔ F.Valid φ := by rfl

theorem valid_of_isTautology (F : ClosureFrame K W) {φ : Formula K} (hφ : φ.IsTautology) :
    F.Valid φ :=
  fun V w ↦ (F.withVal V).satisfies_of_isTautology w hφ

theorem Valid.mp {F : ClosureFrame K W} {φ ψ : Formula K} (himp : F.Valid (φ.imp ψ))
    (hφ : F.Valid φ) : F.Valid ψ :=
  fun V w ↦ himp V w (hφ V w)

end ClosureFrame

/-- Universal closure-model validity $\models \varphi$ across all closure models (over worlds in
`Type w`). -/
def IsValidUniv {K : Type u} (φ : Formula K) : Prop :=
  ∀ (W : Type w) (M : ClosureModel K W) (w : W), M.Satisfies w φ

lemma isValidUniv_def {K : Type u} (φ : Formula K) :
    IsValidUniv.{u, w} φ = ∀ (W : Type w) (M : ClosureModel K W) (w : W), M.Satisfies w φ := by
  rfl

/-- Universal closure-model validity $\models \varphi$ in the formula universe `Type u`. -/
abbrev IsValid {K : Type u} (φ : Formula K) : Prop := IsValidUniv.{u, u} φ

/-- Semantic consequence $\Gamma \models_{\mathbb{C}} \varphi$ over a class `C` of closure frames
(with worlds in `Type w`). -/
def EntailsOnClass {K : Type u} (C : ∀ (W : Type w), ClosureFrame K W → Prop)
    (Γ : Set (Formula K)) (φ : Formula K) : Prop :=
  ∀ (W : Type w) (F : ClosureFrame K W), C W F →
    ∀ (V : K → Set W) (w : W), (F.withVal V).SatisfiesSet w Γ → (F.withVal V).Satisfies w φ

lemma entailsOnClass_def {K : Type u} (C : ∀ (W : Type w), ClosureFrame K W → Prop)
    (Γ : Set (Formula K)) (φ : Formula K) :
    EntailsOnClass C Γ φ =
      ∀ (W : Type w) (F : ClosureFrame K W), C W F →
        ∀ (V : K → Set W) (w : W), (F.withVal V).SatisfiesSet w Γ →
          (F.withVal V).Satisfies w φ := by rfl

@[simp, grind =]
theorem entailsOnClass_iff {K : Type u} {C : ∀ (W : Type w), ClosureFrame K W → Prop}
    {Γ : Set (Formula K)} {φ : Formula K} :
    EntailsOnClass C Γ φ ↔
      ∀ (W : Type w) (F : ClosureFrame K W), C W F →
        ∀ (V : K → Set W) (w : W), (F.withVal V).SatisfiesSet w Γ →
          (F.withVal V).Satisfies w φ := by rfl

/-- Unconditional semantic consequence $\Gamma \models \varphi$ over all closure models in
`Type u`. -/
def Entails {K : Type u} (Γ : Set (Formula K)) (φ : Formula K) : Prop :=
  ∀ (W : Type u) (M : ClosureModel K W) (w : W), M.SatisfiesSet w Γ → M.Satisfies w φ

lemma entails_def {K : Type u} (Γ : Set (Formula K)) (φ : Formula K) :
    Entails Γ φ =
      ∀ (W : Type u) (M : ClosureModel K W) (w : W), M.SatisfiesSet w Γ → M.Satisfies w φ := by
  rfl

@[simp, grind =]
theorem entails_iff {K : Type u} {Γ : Set (Formula K)} {φ : Formula K} :
    Entails Γ φ ↔
      ∀ (W : Type u) (M : ClosureModel K W) (w : W), M.SatisfiesSet w Γ → M.Satisfies w φ := by
  rfl

end Papers.arxiv_2610_01433
