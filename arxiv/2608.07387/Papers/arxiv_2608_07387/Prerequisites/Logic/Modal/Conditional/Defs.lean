module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Stalnaker's logical problem of conditionals is unsolvable", arXiv:2608.07387,
   https://arxiv.org/abs/2608.07387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Push

/-!
# First-Order Conditional Logic: Syntax and Set Selection Semantics

This module develops the foundational syntax and variable-domain set selection function semantics
of first-order quantified conditional logic under standard Lean axioms:
- Syntax (`CondFormula`) with countable individual variables `ℕ`, countably many `n`-ary
  predicates indexed by `(n, idx) : ℕ × ℕ`, primitive connectives `¬`, `→`, `>`, and `∀`,
  standard derived extensional and modal connectives (`⊤`, `⊥`, `∨`, `∧`, `↔`, `∃`, `□`, `◇`),
  predicate-vocabulary restriction (`UsesOnlyPreds`), free variables (`occursFree`),
  capture-avoidance (`isFreeFor`), and variable substitution (`substVar`).
- Variable-domain set selection function frames (`SelectionFrame`), Stalnakerian and weakly
  Stalnakerian frame conditions (`IsStalnakerian`, `IsWeaklyStalnakerian`, `stalnakerFrames`,
  `weaklyStalnakerFrames`), selection models (`SelectionStructure`), Tarskian satisfaction
  (`CondFormula.Satisfies`), truth sets (`CondFormula.truthSet`), frame and frame-class validity
  (`SelectionFrame.Valid`, `ClassValid`, `logicOf`), frame completeness (`IsFrameComplete`,
  `IsFrameIncomplete`), semantic substitution theorems, universe lifting (`ulift`), and concrete
  non-vacuity witnesses (`twoWorldFrame`).

## Main declarations

- `ConditionalLogic.CondFormula`, `ConditionalLogic.CondFormula.closedAtom`,
  `ConditionalLogic.CondFormula.top`, `ConditionalLogic.CondFormula.bot`,
  `ConditionalLogic.CondFormula.or`, `ConditionalLogic.CondFormula.and`,
  `ConditionalLogic.CondFormula.iff`, `ConditionalLogic.CondFormula.ex`,
  `ConditionalLogic.CondFormula.box`, `ConditionalLogic.CondFormula.dia`:
  first-order conditional formulas and derived extensional/modal connectives.
- `ConditionalLogic.CondFormula.UsesOnlyPreds`, `ConditionalLogic.CondFormula.occursFree`,
  `ConditionalLogic.CondFormula.isFreeFor`, `ConditionalLogic.CondFormula.substVar`:
  vocabulary restriction, free-variable occurrence, freeness for substitution, and
  variable substitution.
- `ConditionalLogic.SelectionFrame`, `ConditionalLogic.SelectionFrame.IsStalnakerian`,
  `ConditionalLogic.SelectionFrame.IsWeaklyStalnakerian`, `ConditionalLogic.stalnakerFrames`,
  `ConditionalLogic.weaklyStalnakerFrames`, `ConditionalLogic.SelectionStructure`,
  `ConditionalLogic.CondFormula.Satisfies`, `ConditionalLogic.CondFormula.truthSet`,
  `ConditionalLogic.SelectionFrame.Valid`, `ConditionalLogic.ClassValid`,
  `ConditionalLogic.logicOf`, `ConditionalLogic.IsFrameComplete`,
  `ConditionalLogic.IsFrameIncomplete`:
  variable-domain set selection semantics, Stalnakerian frame classes, satisfaction, validity,
  and frame completeness.
- `ConditionalLogic.CondFormula.satisfies_congr_freeVars`,
  `ConditionalLogic.CondFormula.satisfies_substVar_iff_of_isFreeFor`,
  `ConditionalLogic.SelectionFrame.ulift`, `ConditionalLogic.SelectionStructure.ulift`,
  `ConditionalLogic.satisfies_ulift_iff`, `ConditionalLogic.frameValid_ulift_iff`,
  `ConditionalLogic.isWeaklyStalnakerian_ulift_iff`,
  `ConditionalLogic.isStalnakerian_ulift_iff`:
  coincidence, semantic substitution, and universe-lifting invariance.
-/

public section

namespace ConditionalLogic

/-! ### 1. Syntax, Derived Connectives, and Variable Substitution -/

/-- Formulas of first-order quantified conditional logic with countable individual variables `ℕ`,
countably many `n`-ary predicates indexed by `(n, idx) : ℕ × ℕ`, classical negation and material
implication, binary conditional `>`, and universal quantification `∀`. -/
inductive CondFormula : Type
  /-- Atomic formula $P^n_{\mathrm{idx}}(x_1, \dots, x_n)$ with `args : Fin n → ℕ`. -/
  | atom (n idx : ℕ) (args : Fin n → ℕ)
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : CondFormula)
  /-- Material implication $\varphi \to \psi$. -/
  | imp (φ ψ : CondFormula)
  /-- Conditional $\varphi > \psi$. -/
  | cond (φ ψ : CondFormula)
  /-- Universal quantification $\forall x\, \varphi$. -/
  | all (x : ℕ) (φ : CondFormula)

namespace CondFormula

/-- Recursive decidable equality procedure on `CondFormula`. -/
def decEq : (φ ψ : CondFormula) → Decidable (φ = ψ)
  | .atom n₁ idx₁ args₁, .atom n₂ idx₂ args₂ =>
    if hn : n₁ = n₂ then by
      subst hn
      exact if hi : idx₁ = idx₂ then
        let : Decidable (args₁ = args₂) :=
          decidable_of_iff (∀ i, args₁ i = args₂ i) funext_iff.symm
        if ha : args₁ = args₂ then isTrue (by rw [hi, ha])
        else isFalse fun h ↦ ha (by cases h; rfl)
      else isFalse fun h ↦ hi (by cases h; rfl)
    else isFalse fun h ↦ hn (by cases h; rfl)
  | .neg φ₁, .neg φ₂ => match decEq φ₁ φ₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse fun heq ↦ h (by cases heq; rfl)
  | .imp φ₁ ψ₁, .imp φ₂ ψ₂ => match decEq φ₁ φ₂, decEq ψ₁ ψ₂ with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h₁, _ => isFalse fun heq ↦ h₁ (by cases heq; rfl)
    | _, isFalse h₂ => isFalse fun heq ↦ h₂ (by cases heq; rfl)
  | .cond φ₁ ψ₁, .cond φ₂ ψ₂ => match decEq φ₁ φ₂, decEq ψ₁ ψ₂ with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h₁, _ => isFalse fun heq ↦ h₁ (by cases heq; rfl)
    | _, isFalse h₂ => isFalse fun heq ↦ h₂ (by cases heq; rfl)
  | .all x₁ φ₁, .all x₂ φ₂ =>
    if hx : x₁ = x₂ then match decEq φ₁ φ₂ with
      | isTrue hφ => isTrue (by rw [hx, hφ])
      | isFalse hφ => isFalse fun heq ↦ hφ (by cases heq; rfl)
    else isFalse fun heq ↦ hx (by cases heq; rfl)
  | .atom _ _ _, .neg _ | .atom _ _ _, .imp _ _ | .atom _ _ _, .cond _ _ | .atom _ _ _, .all _ _
  | .neg _, .atom _ _ _ | .neg _, .imp _ _ | .neg _, .cond _ _ | .neg _, .all _ _
  | .imp _ _, .atom _ _ _ | .imp _ _, .neg _ | .imp _ _, .cond _ _ | .imp _ _, .all _ _
  | .cond _ _, .atom _ _ _ | .cond _ _, .neg _ | .cond _ _, .imp _ _ | .cond _ _, .all _ _
  | .all _ _, .atom _ _ _ | .all _ _, .neg _ | .all _ _, .imp _ _ | .all _ _, .cond _ _ =>
    isFalse fun h ↦ by cases h

/-- Decidable equality on `CondFormula`. -/
instance instDecidableEqCondFormula : DecidableEq CondFormula := decEq

/-- Closed formula $\forall x_0\, P^1_0(x_0)$ using only the unary predicate `(1, 0)`. -/
def closedAtom : CondFormula := .all 0 (.atom 1 0 (fun _ ↦ 0))

theorem closedAtom_def : closedAtom = .all 0 (.atom 1 0 (fun _ ↦ 0)) := by rfl

/-- Derived truth constant $\top \coloneqq (\mathrm{closedAtom} \to \mathrm{closedAtom})$. -/
def top : CondFormula := .imp closedAtom closedAtom

theorem top_def : top = .imp closedAtom closedAtom := by rfl

/-- Derived falsum constant $\bot \coloneqq \neg \top$. -/
def bot : CondFormula := .neg top

theorem bot_def : bot = .neg top := by rfl

/-- Derived disjunction $\varphi \lor \psi \coloneqq (\neg \varphi \to \psi)$. -/
def or (φ ψ : CondFormula) : CondFormula := .imp (.neg φ) ψ

theorem or_def (φ ψ : CondFormula) : or φ ψ = .imp (.neg φ) ψ := by rfl

/-- Derived conjunction $\varphi \land \psi \coloneqq \neg (\varphi \to \neg \psi)$. -/
def and (φ ψ : CondFormula) : CondFormula := .neg (.imp φ (.neg ψ))

theorem and_def (φ ψ : CondFormula) : and φ ψ = .neg (.imp φ (.neg ψ)) := by rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi \coloneqq
(\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : CondFormula) : CondFormula := .and (.imp φ ψ) (.imp ψ φ)

theorem iff_def (φ ψ : CondFormula) : iff φ ψ = .and (.imp φ ψ) (.imp ψ φ) := by rfl

/-- Derived existential quantifier $\exists x\, \varphi \coloneqq \neg \forall x\, \neg \varphi$. -/
def ex (x : ℕ) (φ : CondFormula) : CondFormula := .neg (.all x (.neg φ))

theorem ex_def (x : ℕ) (φ : CondFormula) : ex x φ = .neg (.all x (.neg φ)) := by rfl

/-- Derived necessity modality $\Box \varphi \coloneqq (\neg \varphi > \bot)$. -/
def box (φ : CondFormula) : CondFormula := .cond (.neg φ) .bot

theorem box_def (φ : CondFormula) : box φ = .cond (.neg φ) .bot := by rfl

/-- Derived possibility modality $\Diamond \varphi \coloneqq \neg (\varphi > \bot)$. -/
def dia (φ : CondFormula) : CondFormula := .neg (.cond φ .bot)

theorem dia_def (φ : CondFormula) : dia φ = .neg (.cond φ .bot) := by rfl

/-- Predicate asserting that every atomic predicate symbol `(n, idx)` occurring in `φ` belongs
to `S : Set (ℕ × ℕ)`. -/
def UsesOnlyPreds (S : Set (ℕ × ℕ)) : CondFormula → Prop
  | .atom n idx _ => (n, idx) ∈ S
  | .neg φ => φ.UsesOnlyPreds S
  | .imp φ ψ => φ.UsesOnlyPreds S ∧ ψ.UsesOnlyPreds S
  | .cond φ ψ => φ.UsesOnlyPreds S ∧ ψ.UsesOnlyPreds S
  | .all _ φ => φ.UsesOnlyPreds S

section SyntaxAPI

variable (S : Set (ℕ × ℕ)) (x y z n idx : ℕ) (args : Fin n → ℕ) (φ ψ : CondFormula)

@[simp, grind =] theorem usesOnlyPreds_atom :
    (CondFormula.atom n idx args).UsesOnlyPreds S ↔ (n, idx) ∈ S := by rfl

@[simp, grind =] theorem usesOnlyPreds_neg : φ.neg.UsesOnlyPreds S ↔ φ.UsesOnlyPreds S := by rfl

@[simp, grind =] theorem usesOnlyPreds_imp :
    (φ.imp ψ).UsesOnlyPreds S ↔ φ.UsesOnlyPreds S ∧ ψ.UsesOnlyPreds S := by rfl

@[simp, grind =] theorem usesOnlyPreds_cond :
    (φ.cond ψ).UsesOnlyPreds S ↔ φ.UsesOnlyPreds S ∧ ψ.UsesOnlyPreds S := by rfl

@[simp, grind =] theorem usesOnlyPreds_all :
    (CondFormula.all x φ).UsesOnlyPreds S ↔ φ.UsesOnlyPreds S := by rfl

@[simp, grind =] theorem usesOnlyPreds_closedAtom :
    closedAtom.UsesOnlyPreds S ↔ (1, 0) ∈ S := by rfl

@[simp, grind =] theorem usesOnlyPreds_top : top.UsesOnlyPreds S ↔ (1, 0) ∈ S := by
  simp [top, closedAtom]

@[simp, grind =] theorem usesOnlyPreds_bot : bot.UsesOnlyPreds S ↔ (1, 0) ∈ S := by simp [bot]

@[simp, grind =] theorem usesOnlyPreds_or :
    (φ.or ψ).UsesOnlyPreds S ↔ φ.UsesOnlyPreds S ∧ ψ.UsesOnlyPreds S := by simp [or]

@[simp, grind =] theorem usesOnlyPreds_and :
    (φ.and ψ).UsesOnlyPreds S ↔ φ.UsesOnlyPreds S ∧ ψ.UsesOnlyPreds S := by simp [and]

@[simp, grind =] theorem usesOnlyPreds_iff :
    (φ.iff ψ).UsesOnlyPreds S ↔ φ.UsesOnlyPreds S ∧ ψ.UsesOnlyPreds S := by
  simp only [iff, usesOnlyPreds_and, usesOnlyPreds_imp]; tauto

@[simp, grind =] theorem usesOnlyPreds_ex :
    (CondFormula.ex x φ).UsesOnlyPreds S ↔ φ.UsesOnlyPreds S := by simp [ex]

@[simp, grind =] theorem usesOnlyPreds_box :
    φ.box.UsesOnlyPreds S ↔ φ.UsesOnlyPreds S ∧ (1, 0) ∈ S := by simp [box]

@[simp, grind =] theorem usesOnlyPreds_dia :
    φ.dia.UsesOnlyPreds S ↔ φ.UsesOnlyPreds S ∧ (1, 0) ∈ S := by simp [dia]

/-- Monotonicity of `UsesOnlyPreds` with respect to set inclusion on predicate vocabularies. -/
theorem UsesOnlyPreds.mono {S T : Set (ℕ × ℕ)} (hST : S ⊆ T) {φ : CondFormula}
    (h : φ.UsesOnlyPreds S) : φ.UsesOnlyPreds T := by
  induction φ with
  | atom _ _ _ => exact hST h
  | neg _ ih => exact ih h
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | cond _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ _ ih => exact ih h

/-- Boolean test checking whether individual variable `x` occurs free in `φ`. -/
def occursFree (x : ℕ) : CondFormula → Bool
  | .atom _ _ args => (List.ofFn args).any (· == x)
  | .neg φ => φ.occursFree x
  | .imp φ ψ => φ.occursFree x || ψ.occursFree x
  | .cond φ ψ => φ.occursFree x || ψ.occursFree x
  | .all z φ => if z = x then false else φ.occursFree x

@[simp, grind =] theorem occursFree_atom :
    (CondFormula.atom n idx args).occursFree x = (List.ofFn args).any (· == x) := by rfl

@[simp, grind =] theorem occursFree_neg : φ.neg.occursFree x = φ.occursFree x := by rfl

@[simp, grind =] theorem occursFree_imp :
    (φ.imp ψ).occursFree x = (φ.occursFree x || ψ.occursFree x) := by rfl

@[simp, grind =] theorem occursFree_cond :
    (φ.cond ψ).occursFree x = (φ.occursFree x || ψ.occursFree x) := by rfl

@[simp, grind =] theorem occursFree_all :
    (CondFormula.all z φ).occursFree x = (if z = x then false else φ.occursFree x) := by rfl

/-- Equivalence between `occursFree x (atom n idx args) = true` and `∃ i, args i = x`. -/
theorem occursFree_atom_eq_true_iff :
    (CondFormula.atom n idx args).occursFree x = true ↔ ∃ i : Fin n, args i = x := by
  simp [occursFree, List.any_eq_true, List.mem_ofFn]

@[simp, grind =] theorem occursFree_closedAtom : closedAtom.occursFree x = false := by
  by_cases hx : x = 0
  · subst hx; rfl
  · simp [closedAtom, occursFree, List.ofFn_succ, show (0 : ℕ) ≠ x from Ne.symm hx]

@[simp, grind =] theorem occursFree_top : top.occursFree x = false := by simp [top]

@[simp, grind =] theorem occursFree_bot : bot.occursFree x = false := by simp [bot]

@[simp, grind =] theorem occursFree_or :
    (φ.or ψ).occursFree x = (φ.occursFree x || ψ.occursFree x) := by simp [or]

@[simp, grind =] theorem occursFree_and :
    (φ.and ψ).occursFree x = (φ.occursFree x || ψ.occursFree x) := by simp [and]

@[simp, grind =] theorem occursFree_iff :
    (φ.iff ψ).occursFree x = (φ.occursFree x || ψ.occursFree x) := by
  simp only [iff, occursFree_and, occursFree_imp]
  cases φ.occursFree x <;> cases ψ.occursFree x <;> rfl

@[simp, grind =] theorem occursFree_ex :
    (CondFormula.ex z φ).occursFree x = (if z = x then false else φ.occursFree x) := by simp [ex]

@[simp, grind =] theorem occursFree_box : φ.box.occursFree x = φ.occursFree x := by simp [box]

@[simp, grind =] theorem occursFree_dia : φ.dia.occursFree x = φ.occursFree x := by simp [dia]

/-- Boolean test checking whether variable `y` is free for `x` in `φ`, i.e., no free occurrence
of `x` in `φ` lies within the scope of a quantifier `∀ y`. -/
def isFreeFor (y x : ℕ) : CondFormula → Bool
  | .atom _ _ _ => true
  | .neg φ => φ.isFreeFor y x
  | .imp φ ψ => φ.isFreeFor y x && ψ.isFreeFor y x
  | .cond φ ψ => φ.isFreeFor y x && ψ.isFreeFor y x
  | .all z φ => if z = x then true else if z = y then !(φ.occursFree x) else φ.isFreeFor y x

@[simp, grind =] theorem isFreeFor_atom :
    (CondFormula.atom n idx args).isFreeFor y x = true := by rfl

@[simp, grind =] theorem isFreeFor_neg : φ.neg.isFreeFor y x = φ.isFreeFor y x := by rfl

@[simp, grind =] theorem isFreeFor_imp :
    (φ.imp ψ).isFreeFor y x = (φ.isFreeFor y x && ψ.isFreeFor y x) := by rfl

@[simp, grind =] theorem isFreeFor_cond :
    (φ.cond ψ).isFreeFor y x = (φ.isFreeFor y x && ψ.isFreeFor y x) := by rfl

@[simp, grind =] theorem isFreeFor_all :
    (CondFormula.all z φ).isFreeFor y x =
      if z = x then true else if z = y then !(φ.occursFree x) else φ.isFreeFor y x := by rfl

@[simp] theorem isFreeFor_self : φ.isFreeFor x x = true := by
  induction φ with
  | atom _ _ _ => rfl
  | neg _ ih => exact ih
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | cond _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all z _ ih => simp only [isFreeFor_all]; by_cases hzx : z = x <;> simp [hzx, ih]

/-- If `x` does not occur free in `φ`, then every variable `y` is free for `x` in `φ`. -/
theorem isFreeFor_of_not_occursFree {y x : ℕ} {φ : CondFormula}
    (h : φ.occursFree x = false) : φ.isFreeFor y x = true := by
  induction φ with
  | atom _ _ _ => rfl
  | neg _ ih => exact ih h
  | imp _ _ ih₁ ih₂ =>
    simp only [occursFree_imp, Bool.or_eq_false_iff] at h; simp [ih₁ h.1, ih₂ h.2]
  | cond _ _ ih₁ ih₂ =>
    simp only [occursFree_cond, Bool.or_eq_false_iff] at h; simp [ih₁ h.1, ih₂ h.2]
  | all z _ ih =>
    simp only [occursFree_all] at h; simp only [isFreeFor_all]
    split_ifs with hzx hzy
    · rfl
    · simp only [hzx, ↓reduceIte] at h; simp [h]
    · simp only [hzx, ↓reduceIte] at h; exact ih h

/-- Simultaneous substitution of all free occurrences of variable `x` by variable `y` in `φ`. -/
def substVar (x y : ℕ) : CondFormula → CondFormula
  | .atom n idx args => .atom n idx (fun i ↦ if args i = x then y else args i)
  | .neg φ => .neg (φ.substVar x y)
  | .imp φ ψ => .imp (φ.substVar x y) (ψ.substVar x y)
  | .cond φ ψ => .cond (φ.substVar x y) (ψ.substVar x y)
  | .all z φ => if z = x then .all z φ else .all z (φ.substVar x y)

@[simp, grind =] theorem substVar_atom :
    (CondFormula.atom n idx args).substVar x y =
      .atom n idx (fun i ↦ if args i = x then y else args i) := by rfl

@[simp, grind =] theorem substVar_neg : φ.neg.substVar x y = (φ.substVar x y).neg := by rfl

@[simp, grind =] theorem substVar_imp :
    (φ.imp ψ).substVar x y = (φ.substVar x y).imp (ψ.substVar x y) := by rfl

@[simp, grind =] theorem substVar_cond :
    (φ.cond ψ).substVar x y = (φ.substVar x y).cond (ψ.substVar x y) := by rfl

@[simp, grind =] theorem substVar_all :
    (CondFormula.all z φ).substVar x y =
      if z = x then .all z φ else .all z (φ.substVar x y) := by rfl

/-- Substituting for a variable that does not occur free in `φ` leaves `φ` unchanged. -/
theorem substVar_eq_self_of_not_occursFree {x y : ℕ} {φ : CondFormula}
    (h : φ.occursFree x = false) : φ.substVar x y = φ := by
  induction φ with
  | atom n idx args =>
    simp only [substVar_atom]; congr 1; funext i
    have hne : args i ≠ x := fun heq ↦ by
      have ht := (occursFree_atom_eq_true_iff x n idx args).2 ⟨i, heq⟩
      rw [h] at ht; cases ht
    simp [hne]
  | neg _ ih => simp [ih h]
  | imp _ _ ih₁ ih₂ =>
    simp only [occursFree_imp, Bool.or_eq_false_iff] at h; simp [ih₁ h.1, ih₂ h.2]
  | cond _ _ ih₁ ih₂ =>
    simp only [occursFree_cond, Bool.or_eq_false_iff] at h; simp [ih₁ h.1, ih₂ h.2]
  | all z _ ih =>
    simp only [occursFree_all] at h; simp only [substVar_all]
    split_ifs with hzx
    · rfl
    · simp only [hzx, ↓reduceIte] at h; rw [ih h]

@[simp] theorem substVar_self : φ.substVar x x = φ := by
  induction φ with
  | atom _ _ _ =>
    simp only [substVar_atom]; congr 1; funext i; split_ifs with h <;> [exact h.symm; rfl]
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | cond _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp only [substVar_all]; split_ifs <;> [rfl; rw [ih]]

@[simp, grind =] theorem usesOnlyPreds_substVar :
    (φ.substVar x y).UsesOnlyPreds S ↔ φ.UsesOnlyPreds S := by
  induction φ with
  | atom _ _ _ => rfl
  | neg _ ih => exact ih
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | cond _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp only [substVar_all]; split_ifs <;> [rfl; exact ih]

end SyntaxAPI
end CondFormula

/-! ### 2. Selection Frames, Stalnakerian Conditions, Models, and Satisfaction -/

universe u v u' v'

/-- A variable-domain set selection function frame $\mathcal{F} = \langle W, R, f, D, d \rangle$
for quantified conditional logic, consisting of nonempty world and global domain carriers, an
accessibility relation `acc`, a proposition-taking set selection function `sel` constrained by
`sel P w ⊆ {v | acc w v}`, and a local domain assignment `localDomain : World → Set Domain`
(allowing empty local domains). -/
structure SelectionFrame.{w, d} where
  /-- Carrier type of possible worlds $W$. -/
  World : Type w
  /-- Carrier type of the global individual domain $D$. -/
  Domain : Type d
  /-- Nonemptiness witness $W \neq \varnothing$. -/
  nonemptyWorld : Nonempty World
  /-- Nonemptiness witness $D \neq \varnothing$. -/
  nonemptyDomain : Nonempty Domain
  /-- Accessibility relation $R \subseteq W \times W$. -/
  acc : World → World → Prop
  /-- Set selection function $f : \mathcal{P}(W) \times W \to \mathcal{P}(W)$. -/
  sel : Set World → World → Set World
  /-- Local domain assignment $d : W \to \mathcal{P}(D)$. -/
  localDomain : World → Set Domain
  /-- Accessibility bound $f(P, w) \subseteq R(w)$ for all $P \subseteq W$ and $w \in W$. -/
  sel_subset_acc : ∀ P w, sel P w ⊆ {v | acc w v}

namespace SelectionFrame

variable (F : SelectionFrame.{u, v})

/-- The accessible-world set $R(w) = \{v \in W \mid w R v\}$ of a world $w$ in `F`. -/
def accSet (w : F.World) : Set F.World := {v | F.acc w v}

theorem accSet_def (w : F.World) : F.accSet w = {v | F.acc w v} := by rfl

@[simp, grind =] theorem mem_accSet_iff (w v : F.World) : v ∈ F.accSet w ↔ F.acc w v := by rfl

/-- Every selected world lies in `F.accSet w`. -/
theorem sel_subset_accSet (P : Set F.World) (w : F.World) : F.sel P w ⊆ F.accSet w :=
  F.sel_subset_acc P w

/-- Predicate asserting that `F` has constant domains (`F.localDomain w = Set.univ` for all `w`). -/
def IsConstantDomain : Prop := ∀ w, F.localDomain w = Set.univ

theorem isConstantDomain_def : F.IsConstantDomain = ∀ w, F.localDomain w = Set.univ := by rfl

@[simp, grind =] theorem isConstantDomain_iff :
    F.IsConstantDomain ↔ ∀ w, F.localDomain w = Set.univ := by rfl

/-- Predicate asserting that `F` has universal accessibility (`F.acc w v` for all `w, v`). -/
def IsUniversalAcc : Prop := ∀ w v, F.acc w v

theorem isUniversalAcc_def : F.IsUniversalAcc = ∀ w v, F.acc w v := by rfl

@[simp, grind =] theorem isUniversalAcc_iff : F.IsUniversalAcc ↔ ∀ w v, F.acc w v := by rfl

/-- In a frame with universal accessibility, `F.accSet w = Set.univ` for every world `w`. -/
theorem accSet_eq_univ_of_isUniversalAcc {F : SelectionFrame.{u, v}} (hU : F.IsUniversalAcc)
    (w : F.World) : F.accSet w = Set.univ := Set.eq_univ_iff_forall.2 (hU w)

/-- Success condition: $f(P, w) \subseteq P$ for all $P \subseteq W$ and $w \in W$. -/
def HasSuccess : Prop := ∀ P w, F.sel P w ⊆ P

theorem hasSuccess_def : F.HasSuccess = ∀ P w, F.sel P w ⊆ P := by rfl

@[simp, grind =] theorem hasSuccess_iff : F.HasSuccess ↔ ∀ P w, F.sel P w ⊆ P := by rfl

/-- Weak Centering condition: $w \in P \implies w \in f(P, w)$ for all $P, w$. -/
def HasWeakCentering : Prop := ∀ P w, w ∈ P → w ∈ F.sel P w

theorem hasWeakCentering_def : F.HasWeakCentering = ∀ P w, w ∈ P → w ∈ F.sel P w := by rfl

@[simp, grind =] theorem hasWeakCentering_iff :
    F.HasWeakCentering ↔ ∀ P w, w ∈ P → w ∈ F.sel P w := by rfl

/-- Strong Centering condition: $w \in P \implies f(P, w) = \{w\}$ for all $P, w$. -/
def HasStrongCentering : Prop := ∀ P w, w ∈ P → F.sel P w = {w}

theorem hasStrongCentering_def : F.HasStrongCentering = ∀ P w, w ∈ P → F.sel P w = {w} := by rfl

@[simp, grind =] theorem hasStrongCentering_iff :
    F.HasStrongCentering ↔ ∀ P w, w ∈ P → F.sel P w = {w} := by rfl

/-- Limit Assumption (`LA`): $f(P, w) = \varnothing \implies P \cap R(w) = \varnothing$. -/
def HasLimitAssumption : Prop := ∀ P w, F.sel P w = ∅ → P ∩ F.accSet w = ∅

theorem hasLimitAssumption_def :
    F.HasLimitAssumption = ∀ P w, F.sel P w = ∅ → P ∩ F.accSet w = ∅ := by rfl

@[simp, grind =] theorem hasLimitAssumption_iff :
    F.HasLimitAssumption ↔ ∀ P w, F.sel P w = ∅ → P ∩ F.accSet w = ∅ := by rfl

/-- Weak Limit Assumption (`WLA`): $f(P, w) = \varnothing \implies P \cap f(Q, w) = \varnothing$. -/
def HasWeakLimitAssumption : Prop := ∀ P Q w, F.sel P w = ∅ → P ∩ F.sel Q w = ∅

theorem hasWeakLimitAssumption_def :
    F.HasWeakLimitAssumption = ∀ P Q w, F.sel P w = ∅ → P ∩ F.sel Q w = ∅ := by rfl

@[simp, grind =] theorem hasWeakLimitAssumption_iff :
    F.HasWeakLimitAssumption ↔ ∀ P Q w, F.sel P w = ∅ → P ∩ F.sel Q w = ∅ := by rfl

/-- Uniformity (`CSO`): $f(P, w) \subseteq Q \land f(Q, w) \subseteq P \implies
f(P, w) = f(Q, w)$. -/
def HasUniformity : Prop := ∀ P Q w, F.sel P w ⊆ Q → F.sel Q w ⊆ P → F.sel P w = F.sel Q w

theorem hasUniformity_def :
    F.HasUniformity = ∀ P Q w, F.sel P w ⊆ Q → F.sel Q w ⊆ P → F.sel P w = F.sel Q w := by rfl

@[simp, grind =] theorem hasUniformity_iff :
    F.HasUniformity ↔ ∀ P Q w, F.sel P w ⊆ Q → F.sel Q w ⊆ P → F.sel P w = F.sel Q w := by rfl

/-- Uniqueness: $|f(P, w)| \le 1$ (`∀ u v, u ∈ f(P, w) → v ∈ f(P, w) → u = v`). -/
def HasUniqueness : Prop := ∀ P w {u v}, u ∈ F.sel P w → v ∈ F.sel P w → u = v

theorem hasUniqueness_def :
    F.HasUniqueness = ∀ P w {u v}, u ∈ F.sel P w → v ∈ F.sel P w → u = v := by rfl

@[simp, grind =] theorem hasUniqueness_iff :
    F.HasUniqueness ↔ ∀ P w {u v}, u ∈ F.sel P w → v ∈ F.sel P w → u = v := by rfl

/-- A selection frame is *Stalnakerian* if it satisfies Success, Weak Centering, the Limit
Assumption, Uniformity, and Uniqueness. -/
def IsStalnakerian : Prop :=
  F.HasSuccess ∧ F.HasWeakCentering ∧ F.HasLimitAssumption ∧ F.HasUniformity ∧ F.HasUniqueness

theorem isStalnakerian_def :
    F.IsStalnakerian = (F.HasSuccess ∧ F.HasWeakCentering ∧ F.HasLimitAssumption ∧
      F.HasUniformity ∧ F.HasUniqueness) := by rfl

@[simp, grind =] theorem isStalnakerian_iff :
    F.IsStalnakerian ↔ F.HasSuccess ∧ F.HasWeakCentering ∧ F.HasLimitAssumption ∧
      F.HasUniformity ∧ F.HasUniqueness := by rfl

/-- A selection frame is *weakly Stalnakerian* if it satisfies Success, Weak Centering,
Uniformity, and Uniqueness. -/
def IsWeaklyStalnakerian : Prop :=
  F.HasSuccess ∧ F.HasWeakCentering ∧ F.HasUniformity ∧ F.HasUniqueness

theorem isWeaklyStalnakerian_def :
    F.IsWeaklyStalnakerian =
      (F.HasSuccess ∧ F.HasWeakCentering ∧ F.HasUniformity ∧ F.HasUniqueness) := by rfl

@[simp, grind =] theorem isWeaklyStalnakerian_iff :
    F.IsWeaklyStalnakerian ↔
      F.HasSuccess ∧ F.HasWeakCentering ∧ F.HasUniformity ∧ F.HasUniqueness := by rfl

end SelectionFrame

/-- The class $\mathcal{S}$ of all Stalnakerian selection frames at universe levels `u, v`. -/
def stalnakerFrames : Set SelectionFrame.{u, v} := {F | F.IsStalnakerian}

theorem stalnakerFrames_def :
    stalnakerFrames.{u, v} = {F : SelectionFrame.{u, v} | F.IsStalnakerian} := by rfl

@[simp, grind =] theorem mem_stalnakerFrames_iff (F : SelectionFrame.{u, v}) :
    F ∈ stalnakerFrames.{u, v} ↔ F.IsStalnakerian := by rfl

/-- The class $\mathcal{WS}$ of all weakly Stalnakerian selection frames at universe levels
`u, v`. -/
def weaklyStalnakerFrames : Set SelectionFrame.{u, v} := {F | F.IsWeaklyStalnakerian}

theorem weaklyStalnakerFrames_def :
    weaklyStalnakerFrames.{u, v} = {F : SelectionFrame.{u, v} | F.IsWeaklyStalnakerian} := by rfl

@[simp, grind =] theorem mem_weaklyStalnakerFrames_iff (F : SelectionFrame.{u, v}) :
    F ∈ weaklyStalnakerFrames.{u, v} ↔ F.IsWeaklyStalnakerian := by rfl

/-- A selection structure (selection model) $\mathcal{M} = \langle \mathcal{F}, I \rangle$ based
on a selection frame `frame`, equipping each predicate symbol $P^n_{\mathrm{idx}}$ at each world
$w$ with an extension $I(P^n_{\mathrm{idx}}, w) \subseteq D^n$. -/
structure SelectionStructure.{w, d} where
  /-- Underlying selection frame $\mathcal{F}$. -/
  frame : SelectionFrame.{w, d}
  /-- World-relative predicate interpretation $I(n, \mathrm{idx}, w) \subseteq D^n$. -/
  interp : (n : ℕ) → ℕ → frame.World → Set (Fin n → frame.Domain)

namespace CondFormula

/-- Tarskian satisfaction relation $\mathcal{M}, w, g \Vdash \varphi$ for a selection structure
`M`, world `w : M.frame.World`, and variable assignment `g : ℕ → M.frame.Domain`. -/
def Satisfies (M : SelectionStructure.{u, v}) (w : M.frame.World) (g : ℕ → M.frame.Domain) :
    CondFormula → Prop
  | .atom n idx args => (fun i ↦ g (args i)) ∈ M.interp n idx w
  | .neg φ => ¬ φ.Satisfies M w g
  | .imp φ ψ => φ.Satisfies M w g → ψ.Satisfies M w g
  | .cond φ ψ => M.frame.sel {v | φ.Satisfies M v g} w ⊆ {v | ψ.Satisfies M v g}
  | .all x φ => ∀ a ∈ M.frame.localDomain w, φ.Satisfies M w (Function.update g x a)

/-- The proposition (truth set) $[\varphi]^g_{\mathcal{M}} = \{w \in W \mid
\mathcal{M}, w, g \Vdash \varphi\}$ expressed by `φ` under assignment `g` in `M`. -/
def truthSet (M : SelectionStructure.{u, v}) (g : ℕ → M.frame.Domain) (φ : CondFormula) :
    Set M.frame.World := {w | φ.Satisfies M w g}

section SemanticsAPI

variable (M : SelectionStructure.{u, v}) (w : M.frame.World) (g : ℕ → M.frame.Domain)
variable (x n idx : ℕ) (args : Fin n → ℕ) (φ ψ : CondFormula) (Γ : Set CondFormula)

theorem truthSet_def : φ.truthSet M g = {w | φ.Satisfies M w g} := by rfl

@[simp, grind =] theorem mem_truthSet_iff : w ∈ φ.truthSet M g ↔ φ.Satisfies M w g := by rfl

@[simp, grind =] theorem satisfies_atom :
    (CondFormula.atom n idx args).Satisfies M w g ↔
      (fun i ↦ g (args i)) ∈ M.interp n idx w := by rfl

@[simp, grind =] theorem satisfies_neg : φ.neg.Satisfies M w g ↔ ¬ φ.Satisfies M w g := by rfl

@[simp, grind =] theorem satisfies_imp :
    (φ.imp ψ).Satisfies M w g ↔ (φ.Satisfies M w g → ψ.Satisfies M w g) := by rfl

@[simp, grind =] theorem satisfies_cond :
    (φ.cond ψ).Satisfies M w g ↔ M.frame.sel (φ.truthSet M g) w ⊆ ψ.truthSet M g := by rfl

@[simp, grind =] theorem satisfies_all :
    (CondFormula.all x φ).Satisfies M w g ↔
      ∀ a ∈ M.frame.localDomain w, φ.Satisfies M w (Function.update g x a) := by rfl

@[simp, grind =] theorem satisfies_top : top.Satisfies M w g ↔ True := by simp [top]

@[simp, grind =] theorem satisfies_bot : bot.Satisfies M w g ↔ False := by simp [bot]

@[simp, grind =] theorem satisfies_or :
    (φ.or ψ).Satisfies M w g ↔ φ.Satisfies M w g ∨ ψ.Satisfies M w g := by
  simp only [or, satisfies_imp, satisfies_neg]; tauto

@[simp, grind =] theorem satisfies_and :
    (φ.and ψ).Satisfies M w g ↔ φ.Satisfies M w g ∧ ψ.Satisfies M w g := by
  simp only [and, satisfies_neg, satisfies_imp]; tauto

@[simp, grind =] theorem satisfies_iff :
    (φ.iff ψ).Satisfies M w g ↔ (φ.Satisfies M w g ↔ ψ.Satisfies M w g) := by
  simp only [iff, satisfies_and, satisfies_imp, iff_iff_implies_and_implies]

@[simp, grind =] theorem satisfies_ex :
    (CondFormula.ex x φ).Satisfies M w g ↔
      ∃ a ∈ M.frame.localDomain w, φ.Satisfies M w (Function.update g x a) := by simp [ex]

@[simp, grind =] theorem satisfies_box :
    φ.box.Satisfies M w g ↔ M.frame.sel (φ.truthSet M g)ᶜ w = ∅ := by
  simp only [box, satisfies_cond]
  have hneg : φ.neg.truthSet M g = (φ.truthSet M g)ᶜ := rfl
  have hbot : bot.truthSet M g = ∅ := by ext v; simp
  rw [hneg, hbot, Set.subset_empty_iff]

@[simp, grind =] theorem satisfies_dia :
    φ.dia.Satisfies M w g ↔ (M.frame.sel (φ.truthSet M g) w).Nonempty := by
  simp only [dia, satisfies_neg, satisfies_cond]
  have hbot : bot.truthSet M g = ∅ := by ext v; simp
  rw [hbot, Set.subset_empty_iff, Set.nonempty_iff_ne_empty]

@[simp, grind =] theorem truthSet_atom :
    (CondFormula.atom n idx args).truthSet M g =
      {w | (fun i ↦ g (args i)) ∈ M.interp n idx w} := by rfl

@[simp, grind =] theorem truthSet_neg : φ.neg.truthSet M g = (φ.truthSet M g)ᶜ := by rfl

@[simp, grind =] theorem truthSet_imp :
    (φ.imp ψ).truthSet M g = (φ.truthSet M g)ᶜ ∪ ψ.truthSet M g := by ext v; simp [imp_iff_not_or]

@[simp, grind =] theorem truthSet_cond :
    (φ.cond ψ).truthSet M g = {w | M.frame.sel (φ.truthSet M g) w ⊆ ψ.truthSet M g} := by rfl

@[simp, grind =] theorem truthSet_all :
    (CondFormula.all x φ).truthSet M g =
      {w | ∀ a ∈ M.frame.localDomain w, w ∈ φ.truthSet M (Function.update g x a)} := by rfl

@[simp, grind =] theorem truthSet_top : top.truthSet M g = Set.univ := by ext v; simp

@[simp, grind =] theorem truthSet_bot : bot.truthSet M g = ∅ := by ext v; simp

@[simp, grind =] theorem truthSet_or :
    (φ.or ψ).truthSet M g = φ.truthSet M g ∪ ψ.truthSet M g := by ext v; simp

@[simp, grind =] theorem truthSet_and :
    (φ.and ψ).truthSet M g = φ.truthSet M g ∩ ψ.truthSet M g := by ext v; simp

@[simp, grind =] theorem truthSet_iff :
    (φ.iff ψ).truthSet M g = {w | w ∈ φ.truthSet M g ↔ w ∈ ψ.truthSet M g} := by ext v; simp

@[simp, grind =] theorem truthSet_ex :
    (CondFormula.ex x φ).truthSet M g =
      {w | ∃ a ∈ M.frame.localDomain w, w ∈ φ.truthSet M (Function.update g x a)} := by ext v; simp

@[simp, grind =] theorem truthSet_box :
    φ.box.truthSet M g = {w | M.frame.sel (φ.truthSet M g)ᶜ w = ∅} := by ext v; simp

@[simp, grind =] theorem truthSet_dia :
    φ.dia.truthSet M g = {w | (M.frame.sel (φ.truthSet M g) w).Nonempty} := by ext v; simp

/-- Satisfaction of a set of formulas `Γ` at a world `w` under assignment `g`:
$\mathcal{M}, w, g \Vdash \Gamma$. -/
def SatisfiesSet : Prop := ∀ φ ∈ Γ, φ.Satisfies M w g

theorem satisfiesSet_def : SatisfiesSet M w g Γ = ∀ φ ∈ Γ, φ.Satisfies M w g := by rfl

@[simp, grind =] theorem satisfiesSet_iff :
    SatisfiesSet M w g Γ ↔ ∀ φ ∈ Γ, φ.Satisfies M w g := by rfl

/-- World-level satisfaction $\mathcal{M}, w \Vdash \varphi$: `φ` holds at `w` under every
variable assignment `g : ℕ → M.frame.Domain`. -/
def WorldSatisfies : Prop := ∀ g : ℕ → M.frame.Domain, φ.Satisfies M w g

theorem worldSatisfies_def :
    φ.WorldSatisfies M w = ∀ g : ℕ → M.frame.Domain, φ.Satisfies M w g := by rfl

@[simp, grind =] theorem worldSatisfies_iff :
    φ.WorldSatisfies M w ↔ ∀ g : ℕ → M.frame.Domain, φ.Satisfies M w g := by rfl

end SemanticsAPI

/-- Coincidence lemma: if variable assignments `g₁` and `g₂` agree on all variables occurring
free in `φ`, then `φ` has the same truth value under `g₁` and `g₂` at every world of `M`. -/
theorem satisfies_congr_freeVars {M : SelectionStructure.{u, v}} {φ : CondFormula}
    {g₁ g₂ : ℕ → M.frame.Domain} (h : ∀ x, φ.occursFree x = true → g₁ x = g₂ x)
    (w : M.frame.World) : φ.Satisfies M w g₁ ↔ φ.Satisfies M w g₂ := by
  induction φ generalizing g₁ g₂ w with
  | atom n idx args =>
    have hfun : (fun i ↦ g₁ (args i)) = (fun i ↦ g₂ (args i)) := funext fun i ↦
      h (args i) ((occursFree_atom_eq_true_iff (args i) n idx args).2 ⟨i, rfl⟩)
    simp [hfun]
  | neg _ ih => simp [ih h w]
  | imp _ _ ih₁ ih₂ =>
    simp [ih₁ (fun x hx ↦ h x (by simp [hx])) w, ih₂ (fun x hx ↦ h x (by simp [hx])) w]
  | cond φ ψ ih₁ ih₂ =>
    have ht₁ : φ.truthSet M g₁ = φ.truthSet M g₂ := by
      ext v; exact ih₁ (fun x hx ↦ h x (by simp [hx])) v
    have ht₂ : ψ.truthSet M g₁ = ψ.truthSet M g₂ := by
      ext v; exact ih₂ (fun x hx ↦ h x (by simp [hx])) v
    simp only [satisfies_cond, ht₁, ht₂]
  | all z _ ih =>
    simp only [satisfies_all]
    refine forall₂_congr fun a _ ↦ ih (fun x hx ↦ ?_) w
    by_cases hxz : x = z
    · subst hxz; simp
    · simp only [Function.update_of_ne hxz]
      exact h x (by simp [occursFree_all, Ne.symm hxz, hx])

/-- Semantic substitution lemma: if variable `y` is free for `x` in `φ`, then
$\mathcal{M}, w, g \Vdash \varphi[y/x]$ iff $\mathcal{M}, w, g^x_{g(y)} \Vdash \varphi$. -/
theorem satisfies_substVar_iff_of_isFreeFor {M : SelectionStructure.{u, v}} {φ : CondFormula}
    {x y : ℕ} (hf : φ.isFreeFor y x = true) (g : ℕ → M.frame.Domain) (w : M.frame.World) :
    (φ.substVar x y).Satisfies M w g ↔ φ.Satisfies M w (Function.update g x (g y)) := by
  induction φ generalizing g w with
  | atom _ _ args =>
    have hfun : (fun i ↦ g (if args i = x then y else args i)) =
        (fun i ↦ Function.update g x (g y) (args i)) := funext fun i ↦ by
      by_cases hix : args i = x
      · subst hix; simp
      · simp [hix]
    simp [hfun]
  | neg _ ih => simp [ih hf g w]
  | imp _ _ ih₁ ih₂ =>
    simp only [isFreeFor_imp, Bool.and_eq_true] at hf; simp [ih₁ hf.1 g w, ih₂ hf.2 g w]
  | cond φ ψ ih₁ ih₂ =>
    simp only [isFreeFor_cond, Bool.and_eq_true] at hf
    have ht₁ : (φ.substVar x y).truthSet M g = φ.truthSet M (Function.update g x (g y)) := by
      ext v; exact ih₁ hf.1 g v
    have ht₂ : (ψ.substVar x y).truthSet M g = ψ.truthSet M (Function.update g x (g y)) := by
      ext v; exact ih₂ hf.2 g v
    simp only [substVar_cond, satisfies_cond, ht₁, ht₂]
  | all z φ ih =>
    simp only [isFreeFor_all] at hf; simp only [substVar_all]
    by_cases hzx : z = x
    · subst hzx; simp only [↓reduceIte, satisfies_all, Function.update_idem]
    · simp only [hzx, ↓reduceIte] at hf ⊢
      by_cases hzy : z = y
      · subst hzy; simp only [↓reduceIte, Bool.not_eq_true'] at hf
        rw [substVar_eq_self_of_not_occursFree hf]
        refine satisfies_congr_freeVars (fun v hv ↦ ?_) w
        have hvx : v ≠ x := fun h ↦ by
          subst h; simp only [occursFree_all, hzx, ↓reduceIte, hf] at hv; cases hv
        simp [hvx]
      · simp only [hzy, ↓reduceIte] at hf; simp only [satisfies_all]
        refine forall₂_congr fun a _ ↦ ?_
        rw [ih hf (Function.update g z a) w, Function.update_of_ne (Ne.symm hzy),
          Function.update_comm (Ne.symm hzx)]

end CondFormula

namespace SelectionFrame

variable (F : SelectionFrame.{u, v}) (φ : CondFormula) (Γ : Set CondFormula)

/-- Frame validity $\mathcal{F} \Vdash \varphi$: `φ` is satisfied in every selection structure
based on `F`, at every world, under every variable assignment. -/
def Valid : Prop :=
  ∀ (I : (n : ℕ) → ℕ → F.World → Set (Fin n → F.Domain))
    (w : F.World) (g : ℕ → F.Domain), φ.Satisfies ⟨F, I⟩ w g

theorem valid_def :
    F.Valid φ =
      ∀ (I : (n : ℕ) → ℕ → F.World → Set (Fin n → F.Domain))
        (w : F.World) (g : ℕ → F.Domain), φ.Satisfies ⟨F, I⟩ w g := by rfl

@[simp, grind =] theorem valid_iff :
    F.Valid φ ↔
      ∀ (I : (n : ℕ) → ℕ → F.World → Set (Fin n → F.Domain))
        (w : F.World) (g : ℕ → F.Domain), φ.Satisfies ⟨F, I⟩ w g := by rfl

/-- Frame validity for a set of formulas $\mathcal{F} \Vdash \Gamma$. -/
def ValidSet : Prop := ∀ φ ∈ Γ, F.Valid φ

theorem validSet_def : F.ValidSet Γ = ∀ φ ∈ Γ, F.Valid φ := by rfl

@[simp, grind =] theorem validSet_iff : F.ValidSet Γ ↔ ∀ φ ∈ Γ, F.Valid φ := by rfl

end SelectionFrame

/-- Frame-class validity $\mathcal{C} \Vdash \Gamma$: every formula in `Γ` is valid in every
selection frame `F ∈ C`. -/
def ClassValid (C : Set SelectionFrame.{u, v}) (Γ : Set CondFormula) : Prop :=
  ∀ F ∈ C, F.ValidSet Γ

theorem classValid_def (C : Set SelectionFrame.{u, v}) (Γ : Set CondFormula) :
    ClassValid C Γ = ∀ F ∈ C, F.ValidSet Γ := by rfl

@[simp, grind =] theorem classValid_iff (C : Set SelectionFrame.{u, v}) (Γ : Set CondFormula) :
    ClassValid C Γ ↔ ∀ F ∈ C, F.ValidSet Γ := by rfl

/-- The logic $\mathsf{L}(\mathcal{C})$ of a class of selection frames `C`: the set of all
formulas valid in every frame `F ∈ C`. -/
def logicOf (C : Set SelectionFrame.{u, v}) : Set CondFormula := {φ | ∀ F ∈ C, F.Valid φ}

theorem logicOf_def (C : Set SelectionFrame.{u, v}) :
    logicOf C = {φ | ∀ F ∈ C, F.Valid φ} := by rfl

@[simp, grind =] theorem mem_logicOf_iff (C : Set SelectionFrame.{u, v}) (φ : CondFormula) :
    φ ∈ logicOf C ↔ ∀ F ∈ C, F.Valid φ := by rfl

/-- A set of formulas `L` is *frame complete* (at universe levels `u, v`) if `L = logicOf C`
for some class `C` of selection frames. -/
def IsFrameComplete (L : Set CondFormula) : Prop := ∃ C : Set SelectionFrame.{u, v}, L = logicOf C

theorem isFrameComplete_def (L : Set CondFormula) :
    IsFrameComplete.{u, v} L = ∃ C : Set SelectionFrame.{u, v}, L = logicOf C := by rfl

@[simp, grind =] theorem isFrameComplete_iff (L : Set CondFormula) :
    IsFrameComplete.{u, v} L ↔ ∃ C : Set SelectionFrame.{u, v}, L = logicOf C := by rfl

/-- A set of formulas `L` is *frame incomplete* (at universe levels `u, v`) if it is not frame
complete. -/
def IsFrameIncomplete (L : Set CondFormula) : Prop := ¬ IsFrameComplete.{u, v} L

theorem isFrameIncomplete_def (L : Set CondFormula) :
    IsFrameIncomplete.{u, v} L = ¬ IsFrameComplete.{u, v} L := by rfl

@[simp, grind =] theorem isFrameIncomplete_iff (L : Set CondFormula) :
    IsFrameIncomplete.{u, v} L ↔ ¬ IsFrameComplete.{u, v} L := by rfl

/-! ### 3. Universe Lifting and Non-Vacuity Witnesses -/

/-- Universe lift of a selection frame from `SelectionFrame.{a, b}` to
`SelectionFrame.{max a a', max b b'}` via `ULift`. -/
@[expose] def SelectionFrame.ulift.{a', b', a, b} (F : SelectionFrame.{a, b}) :
    SelectionFrame.{max a a', max b b'} where
  World := ULift.{a'} F.World
  Domain := ULift.{b'} F.Domain
  nonemptyWorld := ⟨ULift.up F.nonemptyWorld.some⟩
  nonemptyDomain := ⟨ULift.up F.nonemptyDomain.some⟩
  acc w v := F.acc w.down v.down
  sel P w := ULift.down ⁻¹' F.sel (ULift.up ⁻¹' P) w.down
  localDomain w := ULift.down ⁻¹' F.localDomain w.down
  sel_subset_acc P w _ hv := F.sel_subset_acc (ULift.up ⁻¹' P) w.down hv

/-- Universe lift of a selection structure from `SelectionStructure.{a, b}` to
`SelectionStructure.{max a a', max b b'}` via `ULift`. -/
@[expose] def SelectionStructure.ulift.{a', b', a, b} (M : SelectionStructure.{a, b}) :
    SelectionStructure.{max a a', max b b'} where
  frame := M.frame.ulift.{a', b'}
  interp n idx w := {tup | (fun i ↦ (tup i).down) ∈ M.interp n idx w.down}

/-- Satisfaction is invariant under universe lifting of selection structures. -/
theorem satisfies_ulift_iff.{a', b', a, b} (M : SelectionStructure.{a, b}) (w : M.frame.World)
    (g : ℕ → M.frame.Domain) (φ : CondFormula) :
    φ.Satisfies (M.ulift.{a', b'}) (ULift.up w) (fun x ↦ ULift.up (g x)) ↔
      φ.Satisfies M w g := by
  induction φ generalizing w g with
  | atom _ _ _ => rfl
  | neg _ ih => exact not_congr (ih w g)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ w g) (ih₂ w g)
  | cond φ ψ ih₁ ih₂ =>
    have hpre : ULift.up ⁻¹' φ.truthSet (M.ulift.{a', b'}) (fun x ↦ ULift.up (g x)) =
        φ.truthSet M g := by ext v; exact ih₁ v g
    constructor
    · intro h v hv
      have hv' : ULift.up.{a'} v ∈ (M.ulift.{a', b'}).frame.sel
          (φ.truthSet (M.ulift.{a', b'}) (fun x ↦ ULift.up (g x))) (ULift.up w) := by
        change v ∈ M.frame.sel
          (ULift.up ⁻¹' φ.truthSet (M.ulift.{a', b'}) (fun x ↦ ULift.up (g x))) w
        rwa [hpre]
      exact (ih₂ v g).1 (h hv')
    · intro h v hv
      rcases v with ⟨v⟩
      have hv' : v ∈ M.frame.sel (φ.truthSet M g) w := by
        change v ∈ M.frame.sel
          (ULift.up ⁻¹' φ.truthSet (M.ulift.{a', b'}) (fun x ↦ ULift.up (g x))) w at hv
        rwa [hpre] at hv
      exact (ih₂ v g).2 (h hv')
  | all x φ ih =>
    simp only [CondFormula.satisfies_all]
    have hupd : ∀ a : M.frame.Domain,
        Function.update (fun y ↦ ULift.up.{b'} (g y)) x (ULift.up a) =
          fun y ↦ ULift.up (Function.update g x a y) := fun a ↦ funext fun y ↦ by
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    constructor
    · intro h a ha
      have h' : φ.Satisfies (M.ulift.{a', b'}) (ULift.up w)
          (Function.update (fun y ↦ ULift.up (g y)) x (ULift.up a)) := h (ULift.up a) ha
      exact (ih w (Function.update g x a)).1 (hupd a ▸ h')
    · intro h a ha
      rcases a with ⟨a⟩
      exact hupd a ▸ (ih w (Function.update g x a)).2 (h a ha)

/-- Frame validity is invariant under universe lifting of selection frames. -/
theorem frameValid_ulift_iff.{a', b', a, b} (F : SelectionFrame.{a, b}) (φ : CondFormula) :
    (F.ulift.{a', b'}).Valid φ ↔ F.Valid φ := by
  constructor
  · intro h I w g
    let M : SelectionStructure.{a, b} := ⟨F, I⟩
    exact (satisfies_ulift_iff.{a', b'} M w g φ).1 (h (M.ulift.{a', b'}).interp (ULift.up w)
      (fun x ↦ ULift.up (g x)))
  · intro h I' w' g'
    rcases w' with ⟨w⟩
    let I : (n : ℕ) → ℕ → F.World → Set (Fin n → F.Domain) :=
      fun n idx v ↦ {tup | (fun i ↦ ULift.up (tup i)) ∈ I' n idx (ULift.up v)}
    let M : SelectionStructure.{a, b} := ⟨F, I⟩
    exact (satisfies_ulift_iff.{a', b'} M w (fun x ↦ (g' x).down) φ).2
      (h I w (fun x ↦ (g' x).down))

/-- `IsWeaklyStalnakerian` is preserved and reflected by `SelectionFrame.ulift`. -/
theorem isWeaklyStalnakerian_ulift_iff.{a', b', a, b} (F : SelectionFrame.{a, b}) :
    (F.ulift.{a', b'}).IsWeaklyStalnakerian ↔ F.IsWeaklyStalnakerian := by
  constructor
  · rintro ⟨hsuc, hwc, hunif, huniq⟩
    refine ⟨fun P w v hv ↦ hsuc (ULift.down ⁻¹' P) (ULift.up w) hv,
      fun P w hw ↦ hwc (ULift.down ⁻¹' P) (ULift.up w) hw,
      fun P Q w hPQ hQP ↦ ?_,
      fun P w {u v} hu hv ↦ congrArg ULift.down (huniq (ULift.down ⁻¹' P) (ULift.up w) hu hv)⟩
    ext v
    have heq := hunif (ULift.down ⁻¹' P) (ULift.down ⁻¹' Q) (ULift.up w)
      (fun x hx ↦ hPQ hx) (fun x hx ↦ hQP hx)
    exact Set.ext_iff.1 heq (ULift.up v)
  · rintro ⟨hsuc, hwc, hunif, huniq⟩
    refine ⟨fun P ⟨w⟩ ⟨v⟩ hv ↦ hsuc _ w hv, fun P ⟨w⟩ hw ↦ hwc _ w hw,
      fun P Q ⟨w⟩ hPQ hQP ↦ ?_,
      fun P ⟨w⟩ {u v} hu hv ↦ by
        rcases u with ⟨u⟩; rcases v with ⟨v⟩; exact congrArg ULift.up (huniq _ w hu hv)⟩
    ext ⟨v⟩
    have heq := hunif (ULift.up ⁻¹' P) (ULift.up ⁻¹' Q) w
      (fun x hx ↦ hPQ hx) (fun x hx ↦ hQP hx)
    exact Set.ext_iff.1 heq v

/-- `IsStalnakerian` is preserved and reflected by `SelectionFrame.ulift`. -/
theorem isStalnakerian_ulift_iff.{a', b', a, b} (F : SelectionFrame.{a, b}) :
    (F.ulift.{a', b'}).IsStalnakerian ↔ F.IsStalnakerian := by
  constructor
  · rintro ⟨hsuc, hwc, hla, hunif, huniq⟩
    have hws := (isWeaklyStalnakerian_ulift_iff.{a', b'} F).1 ⟨hsuc, hwc, hunif, huniq⟩
    refine ⟨hws.1, hws.2.1, fun P w hemp ↦ ?_, hws.2.2.1, hws.2.2.2⟩
    have hemp' : (F.ulift.{a', b'}).sel (ULift.down ⁻¹' P) (ULift.up w) = ∅ := by
      ext ⟨v⟩; exact Set.ext_iff.1 hemp v
    have h := hla (ULift.down ⁻¹' P) (ULift.up w) hemp'
    ext v; exact Set.ext_iff.1 h (ULift.up v)
  · rintro ⟨hsuc, hwc, hla, hunif, huniq⟩
    have hws := (isWeaklyStalnakerian_ulift_iff.{a', b'} F).2 ⟨hsuc, hwc, hunif, huniq⟩
    refine ⟨hws.1, hws.2.1, fun P ⟨w⟩ hemp ↦ ?_, hws.2.2.1, hws.2.2.2⟩
    have hemp' : F.sel (ULift.up ⁻¹' P) w = ∅ := by
      ext v; exact Set.ext_iff.1 hemp (ULift.up v)
    have h := hla (ULift.up ⁻¹' P) w hemp'
    ext ⟨v⟩; exact Set.ext_iff.1 h v

/-- Concrete nontrivial 2-world variable-domain selection frame on `Bool` worlds and `ℕ` domain:
world `false` has local domain `{0}`, world `true` has local domain `{0, 1}`, accessibility is
universal, and `sel P w` picks `{w}` if `w ∈ P` and `P` otherwise. -/
noncomputable def twoWorldFrame : SelectionFrame.{0, 0} where
  World := Bool
  Domain := ℕ
  nonemptyWorld := ⟨false⟩
  nonemptyDomain := ⟨0⟩
  acc _ _ := True
  sel P w := @ite _ (w ∈ P) (Classical.propDecidable _) {w} P
  localDomain w := if w then {0, 1} else {0}
  sel_subset_acc _ _ _ _ := trivial

/-- Non-vacuity positive witness: `CondFormula.top` is valid in `twoWorldFrame`. -/
theorem valid_twoWorldFrame_top : twoWorldFrame.Valid .top := fun _ _ _ ↦ by simp

/-- Non-vacuity negative witness: the atomic formula `P^1_0(x_0)` is not valid in
`twoWorldFrame`, since interpreting `P^1_0` as empty refutes it. -/
theorem not_valid_twoWorldFrame_atom : ¬ twoWorldFrame.Valid (.atom 1 0 (fun _ ↦ 0)) :=
  fun h ↦ h (fun _ _ _ ↦ ∅) (false : twoWorldFrame.World) (fun _ ↦ (0 : ℕ))

end ConditionalLogic
