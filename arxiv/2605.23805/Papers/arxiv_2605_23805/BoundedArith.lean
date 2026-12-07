module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23805.Defs
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Languages and Sequent Calculus for Bounded Arithmetic (`arXiv:2605.23805`, Sec. 4)

This module formalizes the first-order languages `L_TAC0` and `L_TACn`, the standard `ℕ`
interpretations, the classical sequent calculus `LK` augmented with `BASIC` axioms, Bit
Extensionality `(BE)`, Bit Comprehension `(BC)`, `esb-LIND`, optional modulo-counting axioms
`N1`/`N2` (for `TACn⁰`), and optional `n-PIND` rule (for `TAC⁰[n]`), together with the mutually
inductive class of essentially sharply bounded (`esb`) formulas and `esb`-definability from
Section 4 of `arXiv:2605.23805` (`ArXiv_ICALP.tex:2056-3067`).

## Main definitions

* `TacFunc`, `TacRel`, `tacLang`, `L_TAC0`, `L_TACn`: languages of `TAC⁰` and `TACn⁰`.
* `tac0NatStruct`, `tacNNatStruct`: standard `ℕ`-structures on `L_TAC0` and `L_TACn`.
* `allVar`, `exVar`, `subst1`, `bdEx`, `bdAll`, `sbdEx`, `sbdAll`, `bdExUnique`: locally-nameless
  quantifiers and bounded quantifiers on `FirstOrder.Language.Formula ℕ`.
* `basicAxiomList`, `bitExtAxiom`, `bitCompAxiom`, `cmodAxioms`, `TheorySpec`, `tac0Spec`,
  `tacNSpec`, `tac0RuleSpec`.
* `Derives`, `IsEsb`: mutually inductive sequent derivability and `esb` formulas.
* `IsSbf`, `IsEpSigma1b`, `IsEsbDefinable`: sharply bounded formulas, `epΣ^b_1` formulas, and
  `esb`-definability of functions on `ℕ`.

## Main results

* `basicAxiom_realize_nat`, `cmodAxiom_realize_nat`: standard `ℕ`-validity of `BASIC`, `N1`, `N2`.
* `realize_allVar`, `realize_exVar`, `realize_subst1`, `realize_bdEx`, `realize_bdAll`,
  `realize_bdExUnique`: semantic realization lemmas for locally-nameless quantifiers.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

/-! ### Languages `L_TAC0` and `L_TACn` -/

/-- Function symbols of `L_TAC0` (`hasCmod = false`) and `L_TACn` (`hasCmod = true`). -/
inductive TacFunc (hasCmod : Bool) : ℕ → Type where
  | zero : TacFunc hasCmod 0
  | one : TacFunc hasCmod 0
  | len : TacFunc hasCmod 1
  | div2 : TacFunc hasCmod 1
  | cmod : hasCmod = true → TacFunc hasCmod 1
  | add : TacFunc hasCmod 2
  | sub : TacFunc hasCmod 2
  | smash : TacFunc hasCmod 2
  | pad : TacFunc hasCmod 2
  | msp : TacFunc hasCmod 2
  deriving DecidableEq

/-- Relation symbols of `L_TAC0` and `L_TACn`: binary `≤` (equality is built into FOL). -/
inductive TacRel : ℕ → Type where
  | le : TacRel 2
  deriving DecidableEq

/-- First-order language parameterized by whether the unary `cmod-n` symbol is present. -/
abbrev tacLang (hasCmod : Bool) : FirstOrder.Language.{0, 0} where
  Functions := TacFunc hasCmod
  Relations := TacRel

/-- The language of `TAC⁰` and `TAC⁰[n]` (`ArXiv_ICALP.tex:2080`). -/
abbrev L_TAC0 : FirstOrder.Language.{0, 0} := tacLang false

/-- The language of `TACn⁰` (`ArXiv_ICALP.tex:2546`). -/
abbrev L_TACn : FirstOrder.Language.{0, 0} := tacLang true

/-- Standard `ℕ`-interpretation of `tacLang hasCmod` (with `cmod` interpreted as `cmodn n x x`
when `hasCmod = true`). Not registered as a global instance to preserve environment hygiene. -/
@[instance_reducible, expose] def tacNatStruct (hasCmod : Bool) (n : ℕ) :
    (tacLang hasCmod).Structure ℕ where
  funMap {_} f x :=
    match f with
    | .zero => 0
    | .one => 1
    | .len => len (x 0)
    | .div2 => x 0 / 2
    | .cmod _ => cmodn n (x 0) (x 0)
    | .add => x 0 + x 1
    | .sub => x 0 - x 1
    | .smash => smash (x 0) (x 1)
    | .pad => pad (x 0) (x 1)
    | .msp => msp (x 0) (x 1)
  RelMap {_} r x :=
    match r with
    | .le => x 0 ≤ x 1

/-- Standard `ℕ`-structure on `L_TAC0`. -/
abbrev tac0NatStruct : L_TAC0.Structure ℕ := tacNatStruct false 0

/-- Standard `ℕ`-structure on `L_TACn` for modulus `n`. -/
abbrev tacNNatStruct (n : ℕ) : L_TACn.Structure ℕ := tacNatStruct true n

/-! ### Term and Formula Builders -/

section SyntaxHelpers

variable {b : Bool}

/-- Free variable term. -/
abbrev varT (x : ℕ) : (tacLang b).Term ℕ := Term.var x

/-- Constant `0`. -/
abbrev zeroT : (tacLang b).Term ℕ := Term.func .zero Fin.elim0

/-- Constant `1`. -/
abbrev oneT : (tacLang b).Term ℕ := Term.func .one Fin.elim0

/-- Unary length `|t|`. -/
abbrev lenT (t : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := Term.func .len ![t]

/-- Unary `⌊t / 2⌋`. -/
abbrev div2T (t : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := Term.func .div2 ![t]

/-- Unary `cmod-n(t)` in `L_TACn`. -/
abbrev cmodT (t : L_TACn.Term ℕ) : L_TACn.Term ℕ := Term.func (.cmod rfl) ![t]

/-- Binary addition `t₁ + t₂`. -/
abbrev addT (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := Term.func .add ![t₁, t₂]

/-- Binary truncated subtraction `t₁ - t₂`. -/
abbrev subT (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := Term.func .sub ![t₁, t₂]

/-- Binary smash `t₁ # t₂`. -/
abbrev smashT (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := Term.func .smash ![t₁, t₂]

/-- Binary padding `pad(t₁, t₂) = 2^{|t₂|} · t₁`. -/
abbrev padT (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := Term.func .pad ![t₁, t₂]

/-- Binary right shift `msp(t₁, t₂) = ⌊t₁ / 2^{t₂}⌋`. -/
abbrev mspT (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := Term.func .msp ![t₁, t₂]

/-- Numeral term for a natural number `k` built from `0`, `1`, and `+`. -/
@[expose] def numeral : ℕ → (tacLang b).Term ℕ
  | 0 => zeroT
  | 1 => oneT
  | k + 2 => addT (numeral (k + 1)) oneT

/-- Abbreviation `2 × t := t + t` (`ArXiv_ICALP.tex:2085`). -/
abbrev twoMulT (t : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := addT t t

/-- Abbreviation `mod2(t) := t - 2 × (t ÷ 2)` (`ArXiv_ICALP.tex:2086`). -/
abbrev mod2T (t : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := subT t (twoMulT (div2T t))

/-- Abbreviation `bit(i, a) := mod2(msp(a, i))` (`ArXiv_ICALP.tex:2086`). -/
abbrev bitT (i a : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := mod2T (mspT a i)

/-- Abbreviation `sg(t) := 1 - (1 - t)`. -/
abbrev sgT (t : (tacLang b).Term ℕ) : (tacLang b).Term ℕ := subT oneT (subT oneT t)

/-- Atomic equality `t₁ = t₂`. -/
abbrev eqF (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Formula ℕ := t₁.equal t₂

/-- Atomic inequality `t₁ ≤ t₂`. -/
abbrev leF (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Formula ℕ :=
  Relations.formula TacRel.le ![t₁, t₂]

/-- Disequality `t₁ ≠ t₂`. -/
abbrev neF (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Formula ℕ := (eqF t₁ t₂).not

/-- Strict inequality `t₁ < t₂`, defined as `t₁ ≤ t₂ ∧ t₁ ≠ t₂`. -/
abbrev ltF (t₁ t₂ : (tacLang b).Term ℕ) : (tacLang b).Formula ℕ :=
  leF t₁ t₂ ⊓ neF t₁ t₂

/-- Bind free variable `x : ℕ` into bound variable `0 : Fin 1`. -/
@[expose] def bindVar {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) :
    L.BoundedFormula ℕ 1 :=
  BoundedFormula.relabel (fun y => if y = x then Sum.inr 0 else Sum.inl y) φ

/-- Universal quantification `∀ x, φ`. -/
@[expose] def allVar {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) : L.Formula ℕ :=
  (bindVar x φ).all

/-- Existential quantification `∃ x, φ`. -/
@[expose] def exVar {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) : L.Formula ℕ :=
  (bindVar x φ).ex

/-- Single-variable term substitution `t[x ↦ s]`. -/
@[expose] def substTerm1 {L : FirstOrder.Language} (x : ℕ) (s t : L.Term ℕ) : L.Term ℕ :=
  t.subst (fun y => if y = x then s else Term.var y)

/-- Single-variable formula substitution `φ[x ↦ s]`. -/
@[expose] def subst1 {L : FirstOrder.Language} (x : ℕ) (s : L.Term ℕ) (φ : L.Formula ℕ) :
    L.Formula ℕ :=
  φ.subst (fun y => if y = x then s else Term.var y)

/-- Bounded existential quantifier `∃ x ≤ t, φ`. -/
@[expose] def bdEx (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    (tacLang b).Formula ℕ :=
  exVar x (leF (varT x) t ⊓ φ)

/-- Bounded universal quantifier `∀ x ≤ t, φ`. -/
@[expose] def bdAll (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    (tacLang b).Formula ℕ :=
  allVar x ((leF (varT x) t).imp φ)

/-- Strictly bounded existential quantifier `∃ x < t, φ`, defined as
`∃ x ≤ t, x ≠ t ∧ φ` so `bdExLt x (lenT t) φ` is definitionally `sbdEx x t (neF x |t| ⊓ φ)`. -/
@[expose] def bdExLt (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    (tacLang b).Formula ℕ :=
  bdEx x t (neF (varT x) t ⊓ φ)

/-- Strictly bounded universal quantifier `∀ x < t, φ`, defined as
`∀ x ≤ t, x ≠ t → φ` so `bdAllLt x (lenT t) φ` is definitionally `sbdAll x t (neF x |t| → φ)`. -/
@[expose] def bdAllLt (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    (tacLang b).Formula ℕ :=
  bdAll x t ((neF (varT x) t).imp φ)

/-- Sharply bounded existential quantifier `∃ x ≤ |t|, φ`. -/
abbrev sbdEx (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    (tacLang b).Formula ℕ :=
  bdEx x (lenT t) φ

/-- Sharply bounded universal quantifier `∀ x ≤ |t|, φ`. -/
abbrev sbdAll (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    (tacLang b).Formula ℕ :=
  bdAll x (lenT t) φ

/-- Deterministic fresh variable strictly above `x` and all variables in `t` and `φ`. -/
@[expose] def freshVar {L : FirstOrder.Language} (x : ℕ) (t : L.Term ℕ) (φ : L.Formula ℕ) : ℕ :=
  max (x + 1) (max (t.varFinset.sup id + 1) (φ.freeVarFinset.sup id + 1))

/-- Bounded unique existence `∃! x ≤ t, φ`. -/
@[expose] def bdExUnique (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    (tacLang b).Formula ℕ :=
  let z := freshVar x t φ
  bdEx x t φ ⊓
    allVar x (allVar z (((leF (varT x) t ⊓ φ) ⊓
      (leF (varT z) t ⊓ subst1 x (varT z) φ)).imp (eqF (varT x) (varT z))))

/-- Finite disjunction `⋁_{i < k} f i`. -/
@[expose] def finOr {L : FirstOrder.Language} : (k : ℕ) → (Fin k → L.Formula ℕ) → L.Formula ℕ
  | 0, _ => ⊥
  | k + 1, f => finOr k (fun i => f i.castSucc) ⊔ f (Fin.last k)

/-- Finite conjunction `⋀_{i < k} f i`. -/
@[expose] def finAnd {L : FirstOrder.Language} : (k : ℕ) → (Fin k → L.Formula ℕ) → L.Formula ℕ
  | 0, _ => ⊤
  | k + 1, f => finAnd k (fun i => f i.castSucc) ⊓ f (Fin.last k)

/-- Close the first `p` variables `0, ..., p - 1` universally. -/
@[expose] def allVars {L : FirstOrder.Language} : ℕ → L.Formula ℕ → L.Formula ℕ
  | 0, φ => φ
  | p + 1, φ => allVar p (allVars p φ)

/-- Step relation `z = (y + z') mod n` expressed in `L_TAC0` for `y < n` and `z' < 2`
(`ArXiv_ICALP.tex:3000`). -/
@[expose] def modStepEq (n : ℕ) (y z' z : (tacLang b).Term ℕ) : (tacLang b).Formula ℕ :=
  (eqF z' zeroT ⊓ eqF z y) ⊔
    (eqF z' oneT ⊓
      ((ltF y (numeral (n - 1)) ⊓ eqF z (addT y oneT)) ⊔
        (leF (numeral (n - 1)) y ⊓ eqF z zeroT)))

/-- The step formula `A(a, b, z)` in `n-PIND` (`ArXiv_ICALP.tex:3000`):
`∃ z' < 2, modStepEq n b z' z ∧ B_k(a, z')`. -/
@[expose] def pindStepA (n : ℕ) (Bk : L_TAC0.Formula ℕ) (z'Var yVar zVar : ℕ) :
    L_TAC0.Formula ℕ :=
  bdExLt z'Var (numeral 2) (modStepEq n (varT yVar) (varT z'Var) (varT zVar) ⊓ Bk)

end SyntaxHelpers

/-! ### Semantic Realization and Substitution Lemmas -/

section SemanticsHelpers

variable {L : FirstOrder.Language} {M : Type*} [L.Structure M]

theorem term_realize_congr {t : L.Term ℕ} {ρ₁ ρ₂ : ℕ → M}
    (h : ∀ x ∈ t.varFinset, ρ₁ x = ρ₂ x) : t.realize ρ₁ = t.realize ρ₂ := by
  induction t with
  | var x => exact h x (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [Term.realize_func]
    congr 1; funext i
    exact ih i fun x hx => h x (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩)

private theorem term_realize_sum_congr {k : ℕ} (t : L.Term (ℕ ⊕ Fin k))
    {ρ₁ ρ₂ : ℕ → M} {xs : Fin k → M} (h : ∀ x ∈ t.varFinsetLeft, ρ₁ x = ρ₂ x) :
    t.realize (Sum.elim ρ₁ xs) = t.realize (Sum.elim ρ₂ xs) := by
  induction t with
  | var v =>
    cases v with
    | inl x => exact h x (by simp [Term.varFinsetLeft])
    | inr i => rfl
  | func f ts ih =>
    simp only [Term.realize_func]; congr 1; funext i
    exact ih i fun x hx => h x (by
      simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩)

private theorem bform_realize_congr :
    ∀ {k : ℕ} {φ : L.BoundedFormula ℕ k} {ρ₁ ρ₂ : ℕ → M} {xs : Fin k → M},
      (∀ x ∈ φ.freeVarFinset, ρ₁ x = ρ₂ x) → (φ.Realize ρ₁ xs ↔ φ.Realize ρ₂ xs)
  | _, .falsum, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, _, _, _, h => by
    simp only [BoundedFormula.Realize]
    rw [term_realize_sum_congr t₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
      term_realize_sum_congr t₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | _, .rel R ts, ρ₁, ρ₂, xs, h => by
    simp only [BoundedFormula.Realize]
    have ht : ∀ i, (ts i).realize (Sum.elim ρ₁ xs) = (ts i).realize (Sum.elim ρ₂ xs) := fun i =>
      term_realize_sum_congr (ts i) fun x hx => h x (by
        simp only [BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hx⟩)
    simp only [ht]
  | _, .imp φ₁ φ₂, _, _, _, h => by
    simp only [BoundedFormula.realize_imp]
    rw [bform_realize_congr (fun x hx => h x (Finset.mem_union_left _ hx)),
      bform_realize_congr (fun x hx => h x (Finset.mem_union_right _ hx))]
  | _, .all φ, _, _, _, h => by
    simp only [BoundedFormula.realize_all]
    exact forall_congr' fun a => bform_realize_congr h

theorem formula_realize_congr {φ : L.Formula ℕ} {ρ₁ ρ₂ : ℕ → M}
    (h : ∀ x ∈ φ.freeVarFinset, ρ₁ x = ρ₂ x) : φ.Realize ρ₁ ↔ φ.Realize ρ₂ :=
  bform_realize_congr h


theorem realize_bindVar (x : ℕ) (φ : L.Formula ℕ) (ρ : ℕ → M) (a : M) :
    (bindVar x φ).Realize ρ ![a] ↔ φ.Realize (Function.update ρ x a) := by
  simp only [bindVar, BoundedFormula.realize_relabel]
  have hfun : (Sum.elim ρ ((![a] : Fin 1 → M) ∘ Fin.castAdd 0) ∘
      fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) = Function.update ρ x a := by
    funext y
    by_cases hy : y = x
    · subst hy; simp [Function.update]
    · simp [Function.update, hy]
  have helim : ((![a] : Fin 1 → M) ∘ Fin.natAdd 1) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [hfun, helim]; rfl

theorem realize_allVar (x : ℕ) (φ : L.Formula ℕ) (ρ : ℕ → M) :
    (allVar x φ).Realize ρ ↔ ∀ a : M, φ.Realize (Function.update ρ x a) := by
  simp only [allVar, Formula.Realize, BoundedFormula.realize_all]
  refine forall_congr' fun a => ?_
  have hsnoc : Fin.snoc (default : Fin 0 → M) a = ![a] := by
    funext i; fin_cases i; rfl
  rw [hsnoc, realize_bindVar]; rfl

theorem realize_exVar (x : ℕ) (φ : L.Formula ℕ) (ρ : ℕ → M) :
    (exVar x φ).Realize ρ ↔ ∃ a : M, φ.Realize (Function.update ρ x a) := by
  simp only [exVar, Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun a => ?_
  have hsnoc : Fin.snoc (default : Fin 0 → M) a = ![a] := by
    funext i; fin_cases i; rfl
  rw [hsnoc, realize_bindVar]; rfl

theorem realize_substTerm1 (x : ℕ) (s t : L.Term ℕ) (ρ : ℕ → M) :
    (substTerm1 x s t).realize ρ = t.realize (Function.update ρ x (s.realize ρ)) := by
  simp only [substTerm1, Term.realize_subst]
  congr 1; funext y
  by_cases hy : y = x
  · subst hy; simp [Function.update]
  · simp [Function.update, hy]

theorem realize_subst1 (x : ℕ) (s : L.Term ℕ) (φ : L.Formula ℕ) (ρ : ℕ → M) :
    (subst1 x s φ).Realize ρ ↔ φ.Realize (Function.update ρ x (s.realize ρ)) := by
  simp only [subst1, Formula.Realize, BoundedFormula.realize_subst]
  have hfun : (fun a => (if a = x then s else Term.var a).realize ρ) =
      Function.update ρ x (s.realize ρ) := by
    funext y
    by_cases hy : y = x
    · subst hy; simp [Function.update]
    · simp [Function.update, hy]
  rw [hfun]


theorem freshVar_gt_var (x : ℕ) (t : L.Term ℕ) (φ : L.Formula ℕ) :
    x < freshVar x t φ := by
  simp only [freshVar]; omega

theorem freshVar_not_mem_term (x : ℕ) (t : L.Term ℕ) (φ : L.Formula ℕ) :
    freshVar x t φ ∉ t.varFinset := fun h => by
  have hle : freshVar x t φ ≤ t.varFinset.sup id := Finset.le_sup (f := id) h
  have hgt : t.varFinset.sup id < freshVar x t φ := by simp only [freshVar]; omega
  omega

theorem freshVar_not_mem_formula (x : ℕ) (t : L.Term ℕ) (φ : L.Formula ℕ) :
    freshVar x t φ ∉ φ.freeVarFinset := fun h => by
  have hle : freshVar x t φ ≤ φ.freeVarFinset.sup id := Finset.le_sup (f := id) h
  have hgt : φ.freeVarFinset.sup id < freshVar x t φ := by simp only [freshVar]; omega
  omega

theorem realize_finOr (k : ℕ) (f : Fin k → L.Formula ℕ) (ρ : ℕ → M) :
    (finOr k f).Realize ρ ↔ ∃ i : Fin k, (f i).Realize ρ := by
  induction k with
  | zero => simp [finOr]
  | succ k ih =>
    simp only [finOr, Formula.realize_sup, ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, hlast⟩
    · rintro ⟨i, hi⟩
      exact Fin.lastCases (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi

theorem realize_finAnd (k : ℕ) (f : Fin k → L.Formula ℕ) (ρ : ℕ → M) :
    (finAnd k f).Realize ρ ↔ ∀ i : Fin k, (f i).Realize ρ := by
  induction k with
  | zero => simp [finAnd]
  | succ k ih =>
    simp only [finAnd, Formula.realize_inf, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Fin.lastCases h2 h1 i
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last k)⟩

theorem realize_allVars (p : ℕ) (φ : L.Formula ℕ) (ρ : ℕ → M) :
    (allVars p φ).Realize ρ ↔
      ∀ xs : Fin p → M, φ.Realize (fun y => if h : y < p then xs ⟨y, h⟩ else ρ y) := by
  induction p generalizing ρ with
  | zero =>
    simp only [allVars]
    constructor
    · intro h _; refine (formula_realize_congr ?_).mp h; intro y _; simp
    · intro h; refine (formula_realize_congr ?_).mp (h Fin.elim0); intro y _; simp
  | succ p ih =>
    simp only [allVars, realize_allVar, ih]
    constructor
    · intro h xs
      have h' := h (xs (Fin.last p)) (fun i => xs i.castSucc)
      refine (formula_realize_congr ?_).mp h'
      intro y _
      by_cases hyp : y < p
      · have hys : y < p + 1 := Nat.lt_succ_of_lt hyp
        simp [hyp, hys]
      · by_cases hy : y = p
        · subst hy; simp [Function.update]; rfl
        · have hns : ¬ y < p + 1 := by omega
          simp [hyp, hns, Function.update, hy]
    · intro h a xs
      have h' := h (Fin.snoc xs a)
      refine (formula_realize_congr ?_).mp h'
      intro y _
      by_cases hyp : y < p
      · have hys : y < p + 1 := Nat.lt_succ_of_lt hyp
        simp [hyp, hys, Fin.snoc]
      · by_cases hy : y = p
        · subst hy; simp [Function.update, Fin.snoc]
        · have hns : ¬ y < p + 1 := by omega
          simp [hyp, hns, Function.update, hy]

theorem numeral_varFinset {b : Bool} (k : ℕ) :
    (numeral k : (tacLang b).Term ℕ).varFinset = ∅ := by
  induction k with
  | zero => simp [numeral, Term.varFinset]
  | succ k ih =>
    cases k with
    | zero => simp [numeral, Term.varFinset]
    | succ k =>
      simp only [numeral, Term.varFinset]
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]
      intro i; fin_cases i
      · simp [ih]
      · simp [Term.varFinset]

theorem numeral_subst {b : Bool} (k : ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (numeral k : (tacLang b).Term ℕ).subst σ = numeral k := by
  induction k with
  | zero =>
    simp only [numeral, Term.subst]; congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    cases k with
    | zero =>
      simp only [numeral, Term.subst]; congr 1; funext i; exact Fin.elim0 i
    | succ k =>
      simp only [numeral, Term.subst]; congr 1; funext i; fin_cases i
      · exact ih
      · change (oneT : (tacLang b).Term ℕ).subst σ = oneT
        simp only [oneT, Term.subst]; congr 1; funext j; exact Fin.elim0 j

theorem numeral_realize_nat {b : Bool} {n : ℕ} (k : ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (numeral k : (tacLang b).Term ℕ).realize ρ = k := by
  let _ := tacNatStruct b n
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (numeral (k + 1)).realize ρ + 1 = k + 2
      rw [ih]

theorem realize_bdEx {b : Bool} {N : Type*} [(tacLang b).Structure N]
    {x : ℕ} {t : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hx : x ∉ t.varFinset) (ρ : ℕ → N) :
    (bdEx x t φ).Realize ρ ↔
      ∃ a : N, @Structure.RelMap (tacLang b) N _ 2 TacRel.le ![a, t.realize ρ] ∧
        φ.Realize (Function.update ρ x a) := by
  simp only [bdEx, leF, realize_exVar, Formula.realize_inf, Formula.realize_rel]
  refine exists_congr fun a => ?_
  have ht : t.realize (Function.update ρ x a) = t.realize ρ :=
    term_realize_congr fun y hy => by
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simp [Function.update, hyx]
  have hvec : (fun i : Fin 2 => (![varT x, t] i).realize (Function.update ρ x a)) =
      ![a, t.realize ρ] := by
    funext i; fin_cases i
    · simp [Function.update]
    · simp [ht]
  rw [hvec]

theorem realize_bdAll {b : Bool} {N : Type*} [(tacLang b).Structure N]
    {x : ℕ} {t : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hx : x ∉ t.varFinset) (ρ : ℕ → N) :
    (bdAll x t φ).Realize ρ ↔
      ∀ a : N, @Structure.RelMap (tacLang b) N _ 2 TacRel.le ![a, t.realize ρ] →
        φ.Realize (Function.update ρ x a) := by
  simp only [bdAll, leF, realize_allVar, Formula.realize_imp, Formula.realize_rel]
  refine forall_congr' fun a => ?_
  have ht : t.realize (Function.update ρ x a) = t.realize ρ :=
    term_realize_congr fun y hy => by
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simp [Function.update, hyx]
  have hvec : (fun i : Fin 2 => (![varT x, t] i).realize (Function.update ρ x a)) =
      ![a, t.realize ρ] := by
    funext i; fin_cases i
    · simp [Function.update]
    · simp [ht]
  rw [hvec]

theorem realize_bdExLt {b : Bool} {N : Type*} [(tacLang b).Structure N]
    {x : ℕ} {t : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hx : x ∉ t.varFinset) (ρ : ℕ → N) :
    (bdExLt x t φ).Realize ρ ↔
      ∃ a : N, (@Structure.RelMap (tacLang b) N _ 2 TacRel.le ![a, t.realize ρ] ∧
        a ≠ t.realize ρ) ∧ φ.Realize (Function.update ρ x a) := by
  simp only [bdExLt, realize_bdEx hx, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, Function.update_self]
  refine exists_congr fun a => ?_
  have ht : t.realize (Function.update ρ x a) = t.realize ρ :=
    term_realize_congr fun y hy => by
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simp [Function.update, hyx]
  rw [ht, and_assoc]

theorem realize_bdAllLt {b : Bool} {N : Type*} [(tacLang b).Structure N]
    {x : ℕ} {t : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hx : x ∉ t.varFinset) (ρ : ℕ → N) :
    (bdAllLt x t φ).Realize ρ ↔
      ∀ a : N, (@Structure.RelMap (tacLang b) N _ 2 TacRel.le ![a, t.realize ρ] ∧
        a ≠ t.realize ρ) → φ.Realize (Function.update ρ x a) := by
  simp only [bdAllLt, realize_bdAll hx, Formula.realize_imp, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, Function.update_self]
  refine forall_congr' fun a => ?_
  have ht : t.realize (Function.update ρ x a) = t.realize ρ :=
    term_realize_congr fun y hy => by
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simp [Function.update, hyx]
  rw [ht, and_imp]

theorem realize_bdExUnique {b : Bool} {N : Type*} [(tacLang b).Structure N]
    {x : ℕ} {t : (tacLang b).Term ℕ} {φ : (tacLang b).Formula ℕ}
    (hx : x ∉ t.varFinset) (ρ : ℕ → N) :
    (bdExUnique x t φ).Realize ρ ↔
      ∃! a : N, @Structure.RelMap (tacLang b) N _ 2 TacRel.le ![a, t.realize ρ] ∧
        φ.Realize (Function.update ρ x a) := by
  set z := freshVar x t φ
  have hzx : z ≠ x := (freshVar_gt_var x t φ).ne'
  have hzt : z ∉ t.varFinset := freshVar_not_mem_term x t φ
  have hzφ : z ∉ φ.freeVarFinset := freshVar_not_mem_formula x t φ
  have hsub : ∀ (a c : N),
      ((leF (varT x) t ⊓ φ) ⊓ (leF (varT z) t ⊓ subst1 x (varT z) φ)).Realize
        (Function.update (Function.update ρ x a) z c) ↔
      (@Structure.RelMap (tacLang b) N _ 2 TacRel.le ![a, t.realize ρ] ∧
        φ.Realize (Function.update ρ x a)) ∧
      (@Structure.RelMap (tacLang b) N _ 2 TacRel.le ![c, t.realize ρ] ∧
        φ.Realize (Function.update ρ x c)) := by
    intro a c
    have ht1 : t.realize (Function.update (Function.update ρ x a) z c) = t.realize ρ :=
      term_realize_congr fun y hy => by
        have hyz : y ≠ z := fun h => hzt (h ▸ hy)
        have hyx : y ≠ x := fun h => hx (h ▸ hy)
        simp [Function.update, hyz, hyx]
    have hφ1 : φ.Realize (Function.update (Function.update ρ x a) z c) ↔
        φ.Realize (Function.update ρ x a) :=
      formula_realize_congr fun y hy => by
        have hyz : y ≠ z := fun h => hzφ (h ▸ hy)
        simp [Function.update, hyz]
    have hφ2 : φ.Realize (Function.update (Function.update (Function.update ρ x a) z c) x c) ↔
        φ.Realize (Function.update ρ x c) :=
      formula_realize_congr fun y hy => by
        have hyz : y ≠ z := fun h => hzφ (h ▸ hy)
        by_cases hyx : y = x
        · subst hyx; simp [Function.update]
        · simp [Function.update, hyx, hyz]
    simp only [Formula.realize_inf, leF, Formula.realize_rel, realize_subst1,
      Term.realize_var, Function.update_self]
    have hv1 : (fun i : Fin 2 =>
        (![varT x, t] i).realize (Function.update (Function.update ρ x a) z c)) =
        ![a, t.realize ρ] := by
      funext i; fin_cases i
      · simp [Function.update, hzx.symm]
      · simp [ht1]
    have hv2 : (fun i : Fin 2 =>
        (![varT z, t] i).realize (Function.update (Function.update ρ x a) z c)) =
        ![c, t.realize ρ] := by
      funext i; fin_cases i
      · simp [Function.update]
      · simp [ht1]
    rw [hv1, hv2, hφ1, hφ2]
  have heq_xz : ∀ (c d : N),
      (eqF (b := b) (varT x) (varT z)).Realize (Function.update (Function.update ρ x c) z d) ↔
        c = d := by
    intro c d
    simp only [eqF, Formula.realize_equal, Term.realize_var]
    rw [Function.update_of_ne hzx.symm, Function.update_self, Function.update_self]
  rw [bdExUnique, Formula.realize_inf, realize_bdEx hx, realize_allVar]
  simp only [realize_allVar, Formula.realize_imp]
  change (∃ a, @Structure.RelMap (tacLang b) N _ 2 TacRel.le ![a, t.realize ρ] ∧
      φ.Realize (Function.update ρ x a)) ∧
    (∀ c d, ((leF (varT x) t ⊓ φ) ⊓ (leF (varT z) t ⊓ subst1 x (varT z) φ)).Realize
        (Function.update (Function.update ρ x c) z d) →
      (eqF (varT x) (varT z)).Realize (Function.update (Function.update ρ x c) z d)) ↔ _
  constructor
  · rintro ⟨⟨a, ha⟩, huniq⟩
    refine ⟨a, ha, fun c hc => ?_⟩
    exact (heq_xz c a).mp (huniq c a ((hsub c a).mpr ⟨hc, ha⟩))
  · rintro ⟨a, ha, huniq⟩
    refine ⟨⟨a, ha⟩, fun c d hcd => ?_⟩
    obtain ⟨hc, hd⟩ := (hsub c d).mp hcd
    exact (heq_xz c d).mpr ((huniq c hc).trans (huniq d hd).symm)

end SemanticsHelpers

/-! ### `BASIC` Axioms, `(BE)`, `(BC)`, and `TheorySpec` -/

/-- The quantifier-free universal `BASIC` axioms of `TAC⁰` (`ArXiv_ICALP.tex:2163-2214`), with
`ax17` repaired to `|a| = |b| → a # c = b # c`, `ax13`/`ax18` expressed in `×`-free `L_TAC0`,
and standard universal laws for `-`, `pad`, `msp`, and `bit`. -/
@[expose] def basicAxiomList (b : Bool) : List ((tacLang b).Formula ℕ) :=
  let a : (tacLang b).Term ℕ := varT 0
  let bv : (tacLang b).Term ℕ := varT 1
  let c : (tacLang b).Term ℕ := varT 2
  let d : (tacLang b).Term ℕ := varT 3
  [ -- ax1..ax8: order and successor
    (leF a bv).imp (leF a (addT bv oneT)),
    neF a (addT a oneT),
    leF a a,
    (leF a bv ⊓ neF a bv).iff (leF (addT a oneT) bv),
    (neF a zeroT).imp (neF (twoMulT a) zeroT),
    leF a bv ⊔ leF bv a,
    (leF a bv ⊓ leF bv a).imp (eqF a bv),
    (leF a bv ⊓ leF bv c).imp (leF a c),
    -- ax9..ax12: length
    eqF (lenT zeroT) zeroT,
    eqF (lenT oneT) oneT,
    (neF a zeroT).imp
      (eqF (lenT (twoMulT a)) (addT (lenT a) oneT) ⊓
        eqF (lenT (addT (twoMulT a) oneT)) (addT (lenT a) oneT)),
    (leF a bv).imp (leF (lenT a) (lenT bv)),
    -- ax13..ax18: smash (×-free L_TAC0 forms; ax17 repaired)
    eqF (lenT (smashT oneT bv)) (addT (lenT bv) oneT),
    (neF a zeroT).imp (eqF (lenT (smashT (twoMulT a) bv)) (addT (lenT (smashT a bv)) (lenT bv))),
    eqF (smashT zeroT a) oneT,
    (neF a zeroT).imp
      (eqF (smashT oneT (twoMulT a)) (twoMulT (smashT oneT a)) ⊓
        eqF (smashT oneT (addT (twoMulT a) oneT)) (twoMulT (smashT oneT a))),
    eqF (smashT a bv) (smashT bv a),
    (eqF (lenT a) (lenT bv)).imp (eqF (smashT a c) (smashT bv c)),
    (eqF (lenT a) (addT (lenT bv) (lenT c))).imp
      (eqF (smashT a d) (div2T (padT (smashT bv d) (smashT c d)))),
    -- ax19..ax25: addition
    leF a (addT a bv),
    (leF a bv ⊓ neF a bv).imp
      (leF (addT (twoMulT a) oneT) (twoMulT bv) ⊓ neF (addT (twoMulT a) oneT) (twoMulT bv)),
    eqF (addT a bv) (addT bv a),
    eqF (addT a zeroT) a,
    eqF (addT a (addT bv oneT)) (addT (addT a bv) oneT),
    eqF (addT (addT a bv) c) (addT a (addT bv c)),
    (leF (addT a bv) (addT a c)).iff (leF bv c),
    -- ax26..ax31: div2, pad, msp
    (neF a zeroT).imp (eqF (lenT a) (addT (lenT (div2T a)) oneT)),
    (eqF a (div2T bv)).iff (eqF (twoMulT a) bv ⊔ eqF (addT (twoMulT a) oneT) bv),
    eqF (padT a zeroT) a,
    (neF bv zeroT).imp (eqF (padT a bv) (addT (padT a (div2T bv)) (padT a (div2T bv)))),
    eqF (mspT a zeroT) a,
    eqF (mspT a (addT bv oneT)) (div2T (mspT a bv)),
    -- Standard universal laws for 0, -, pad, msp, bit
    leF zeroT a,
    eqF (subT a zeroT) a,
    eqF (subT zeroT a) zeroT,
    (leF bv a).imp (eqF (addT (subT a bv) bv) a),
    eqF (subT (addT a bv) bv) a,
    (leF a bv).imp (eqF (subT a bv) zeroT),
    eqF (subT (addT a oneT) (addT bv oneT)) (subT a bv),
    (leF (addT bv oneT) a).imp (eqF (addT (subT a (addT bv oneT)) oneT) (subT a bv)),
    eqF (mspT a (lenT a)) zeroT,
    (ltF a (padT oneT bv)).iff (leF (lenT a) (lenT bv)),
    eqF (lenT (padT oneT bv)) (addT (lenT bv) oneT),
    eqF (padT zeroT bv) zeroT,
    eqF (padT (addT a bv) c) (addT (padT a c) (padT bv c)),
    (eqF (lenT bv) (lenT c)).imp (eqF (padT a bv) (padT a c)),
    eqF (bitT bv a) zeroT ⊔ eqF (bitT bv a) oneT,
    (leF (lenT a) bv).imp (eqF (bitT bv a) zeroT),
    (ltF a (padT oneT bv)).imp
      (((ltF c (lenT bv)).imp (eqF (bitT c (addT (padT d bv) a)) (bitT c a))) ⊓
        ((leF (lenT bv) c).imp (eqF (bitT c (addT (padT d bv) a)) (bitT (subT c (lenT bv)) d)))),
    (ltF a (padT oneT bv) ⊓ neF c zeroT).imp
      (eqF (lenT (addT (padT c bv) a)) (addT (lenT c) (lenT bv))),
    (ltF c (lenT bv)).imp
      (eqF (lenT (subT (mspT (padT oneT bv) (addT c oneT)) oneT))
        (subT (lenT bv) (addT c oneT))),
    ltF a (padT oneT a),
    leF (lenT a) a,
    (leF a bv ⊓ leF (lenT c) (lenT d)).imp (leF (padT a c) (padT bv d)),
    leF (div2T a) a,
    leF (mspT a bv) a,
    leF (subT a bv) a,
    (leF (lenT a) (lenT c) ⊓ leF (lenT bv) (lenT d)).imp (leF (smashT a bv) (smashT c d)),
    eqF (padT oneT a) (smashT oneT a),
    (neF a zeroT).imp (eqF (bitT (subT (lenT a) oneT) a) oneT) ]

theorem realize_zeroT_nat {b : Bool} {n : ℕ} (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (zeroT : (tacLang b).Term ℕ).realize ρ = 0 := rfl

theorem realize_oneT_nat {b : Bool} {n : ℕ} (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (oneT : (tacLang b).Term ℕ).realize ρ = 1 := rfl

theorem realize_lenT_nat {b : Bool} {n : ℕ} (t : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (lenT t).realize ρ = len (t.realize ρ) := rfl

theorem realize_div2T_nat {b : Bool} {n : ℕ} (t : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (div2T t).realize ρ = t.realize ρ / 2 := rfl

theorem realize_cmodT_nat {n : ℕ} (t : L_TACn.Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNNatStruct n
    (cmodT t).realize ρ = cmodn n (t.realize ρ) (t.realize ρ) := rfl

theorem realize_addT_nat {b : Bool} {n : ℕ} (t₁ t₂ : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (addT t₁ t₂).realize ρ = t₁.realize ρ + t₂.realize ρ := rfl

theorem realize_subT_nat {b : Bool} {n : ℕ} (t₁ t₂ : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (subT t₁ t₂).realize ρ = t₁.realize ρ - t₂.realize ρ := rfl

theorem realize_smashT_nat {b : Bool} {n : ℕ} (t₁ t₂ : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (smashT t₁ t₂).realize ρ = smash (t₁.realize ρ) (t₂.realize ρ) := rfl

theorem realize_padT_nat {b : Bool} {n : ℕ} (t₁ t₂ : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (padT t₁ t₂).realize ρ = pad (t₁.realize ρ) (t₂.realize ρ) := rfl

theorem realize_mspT_nat {b : Bool} {n : ℕ} (t₁ t₂ : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (mspT t₁ t₂).realize ρ = msp (t₁.realize ρ) (t₂.realize ρ) := rfl

theorem realize_leF_nat {b : Bool} {n : ℕ} (t₁ t₂ : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    (leF t₁ t₂).Realize ρ ↔ t₁.realize ρ ≤ t₂.realize ρ := by
  simp only [leF, Formula.realize_rel]; rfl

/-- Every formula in `basicAxiomList` holds under every valuation in the standard `ℕ`-structure. -/
theorem basicAxiom_realize_nat {b : Bool} {n : ℕ} {φ : (tacLang b).Formula ℕ}
    (hφ : φ ∈ basicAxiomList b) (ρ : ℕ → ℕ) :
    let _ := tacNatStruct b n
    φ.Realize ρ := by
  have hmod2 : ∀ x : ℕ, x - (x / 2 + x / 2) = x % 2 := fun x => by omega
  have hbit : ∀ i x : ℕ, msp x i - (msp x i / 2 + msp x i / 2) = bit i x := fun i x => by
    rw [hmod2, bit_eq_div_mod, msp_eq_div]
  simp only [basicAxiomList, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [twoMulT, mod2T, bitT, ltF, neF, eqF, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_sup, Formula.realize_iff, Formula.realize_not, Formula.realize_equal,
      realize_leF_nat, realize_zeroT_nat, realize_oneT_nat, realize_lenT_nat, realize_div2T_nat,
      realize_addT_nat, realize_subT_nat, realize_smashT_nat, realize_padT_nat, realize_mspT_nat,
      Term.realize_var]
  · intro h; omega
  · omega
  · exact le_rfl
  · omega
  · intro h; omega
  · exact le_total _ _
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · rintro ⟨h1, h2⟩; exact le_trans h1 h2
  · exact len_zero
  · exact len_one
  · intro ha
    have h2 : ρ 0 + ρ 0 = 2 * ρ 0 := by omega
    rw [h2, len_two_mul ha, len_two_mul_add_one ha]; exact ⟨rfl, rfl⟩
  · exact len_mono
  · simp [smash_eq_pow, len_one, len_two_pow]
  · intro ha
    have h2 : ρ 0 + ρ 0 = 2 * ρ 0 := by omega
    rw [h2, smash_eq_pow, smash_eq_pow, len_two_mul ha, len_two_pow, len_two_pow]; ring
  · simp [smash_eq_pow, len_zero]
  · intro ha
    have h2 : ρ 0 + ρ 0 = 2 * ρ 0 := by omega
    rw [h2, smash_eq_pow, smash_eq_pow, smash_eq_pow, len_one, one_mul, one_mul, one_mul,
      len_two_mul ha, len_two_mul_add_one ha, pow_succ]
    constructor <;> ring
  · exact smash_comm _ _
  · intro h; simp [smash_eq_pow, h]
  · intro h
    simp only [smash_eq_pow, pad_eq_mul, h, add_mul, pow_add, len_two_pow, pow_succ]
    have hpos : (0 : ℕ) < 2 := by omega
    have hmul : 2 ^ (len (ρ 2) * len (ρ 3)) * 2 * 2 ^ (len (ρ 1) * len (ρ 3)) =
        2 ^ (len (ρ 1) * len (ρ 3)) * 2 ^ (len (ρ 2) * len (ρ 3)) * 2 := by ring
    rw [hmul, Nat.mul_div_cancel _ hpos]
  · exact Nat.le_add_right _ _
  · intro h; omega
  · exact Nat.add_comm _ _
  · exact Nat.add_zero _
  · exact (Nat.add_assoc _ _ 1).symm
  · exact Nat.add_assoc _ _ _
  · constructor <;> intro h <;> omega
  · exact len_eq_len_div_two_add_one
  · constructor <;> intro h <;> omega
  · simp [pad_eq_mul, len_zero]
  · intro hb
    simp only [pad_eq_mul, len_eq_len_div_two_add_one hb, pow_succ]; ring
  · simp [msp_eq_div]
  · exact msp_succ _ _
  · exact Nat.zero_le _
  · exact Nat.sub_zero _
  · exact Nat.zero_sub _
  · exact Nat.sub_add_cancel
  · exact Nat.add_sub_cancel _ _
  · exact Nat.sub_eq_zero_of_le
  · omega
  · intro h; omega
  · simp only [msp_eq_div]
    exact Nat.div_eq_of_lt (lt_two_pow_len _)
  · simp only [pad_eq_mul, mul_one, ← lt_iff_le_and_ne]
    exact len_le_iff_lt_two_pow.symm
  · simp [pad_eq_mul, len_two_pow]
  · simp [pad_eq_mul]
  · simp [pad_eq_mul, mul_add]
  · intro h; simp [pad_eq_mul, h]
  · rw [hbit]; exact bit_eq_zero_or_one _ _
  · intro h; rw [hbit]; exact bit_eq_zero_of_len_le h
  · intro hlt
    have ha : ρ 0 < 2 ^ len (ρ 1) := by simp only [pad_eq_mul, mul_one] at hlt; omega
    constructor
    · intro hc
      have hcl : ρ 2 < len (ρ 1) := by omega
      rw [hbit, hbit, bit_eq_div_mod, bit_eq_div_mod]
      simp only [pad_eq_mul]
      have hpow : 2 ^ len (ρ 1) = 2 ^ ρ 2 * 2 ^ (len (ρ 1) - ρ 2) := by
        rw [← pow_add, Nat.add_sub_of_le hcl.le]
      have hdiv : (2 ^ len (ρ 1) * ρ 3 + ρ 0) / 2 ^ ρ 2 =
          2 ^ (len (ρ 1) - ρ 2) * ρ 3 + ρ 0 / 2 ^ ρ 2 := by
        rw [hpow, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _)]
      obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (len (ρ 1) - ρ 2) := dvd_pow_self 2 (by omega)
      rw [hdiv, hq]
      have hmul2 : 2 * q * ρ 3 = 2 * (q * ρ 3) := by ring
      rw [hmul2]; omega
    · intro hc
      rw [hbit, hbit, bit_eq_div_mod, bit_eq_div_mod]
      simp only [pad_eq_mul]
      have hpow : 2 ^ ρ 2 = 2 ^ len (ρ 1) * 2 ^ (ρ 2 - len (ρ 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hc]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt ha, add_zero]
  · rintro ⟨hlt, hc⟩
    have ha : ρ 0 < 2 ^ len (ρ 1) := by simp only [pad_eq_mul, mul_one] at hlt; omega
    simp only [pad_eq_mul]
    have hlow : 2 ^ (len (ρ 2) + len (ρ 1) - 1) ≤ 2 ^ len (ρ 1) * ρ 2 + ρ 0 := by
      have h1 : 2 ^ (len (ρ 2) - 1) ≤ ρ 2 := two_pow_len_sub_one_le (Nat.pos_of_ne_zero hc)
      have h2 : 1 ≤ len (ρ 2) := len_pos_of_ne_zero hc
      calc 2 ^ (len (ρ 2) + len (ρ 1) - 1)
          = 2 ^ len (ρ 1) * 2 ^ (len (ρ 2) - 1) := by
            rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ len (ρ 1) * ρ 2 := Nat.mul_le_mul_left _ h1
        _ ≤ 2 ^ len (ρ 1) * ρ 2 + ρ 0 := Nat.le_add_right _ _
    have hhigh : 2 ^ len (ρ 1) * ρ 2 + ρ 0 < 2 ^ (len (ρ 2) + len (ρ 1)) := by
      have h1 : ρ 2 + 1 ≤ 2 ^ len (ρ 2) := lt_two_pow_len (ρ 2)
      calc 2 ^ len (ρ 1) * ρ 2 + ρ 0
          < 2 ^ len (ρ 1) * ρ 2 + 2 ^ len (ρ 1) := Nat.add_lt_add_left ha _
        _ = 2 ^ len (ρ 1) * (ρ 2 + 1) := by ring
        _ ≤ 2 ^ len (ρ 1) * 2 ^ len (ρ 2) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (len (ρ 2) + len (ρ 1)) := by rw [← pow_add, add_comm]
    have hle := len_le_iff_lt_two_pow.mpr hhigh
    have hge := lt_len_iff_two_pow_le.mpr hlow
    have hpos := len_pos_of_ne_zero hc
    omega
  · intro hc
    have hcl : ρ 2 < len (ρ 1) := by omega
    simp only [pad_eq_mul, mul_one, msp_eq_div]
    have hdiv : 2 ^ len (ρ 1) / 2 ^ (ρ 2 + 1) = 2 ^ (len (ρ 1) - (ρ 2 + 1)) := by
      rw [Nat.pow_div (by omega) (by omega)]
    rw [hdiv]
    exact len_alpha _
  · simp only [pad_eq_mul, mul_one, ← lt_iff_le_and_ne]
    exact lt_two_pow_len _
  · exact len_le_iff_lt_two_pow.mpr Nat.lt_two_pow_self
  · rintro ⟨h1, h2⟩
    simp only [pad_eq_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h2) h1
  · exact Nat.div_le_self _ _
  · exact Nat.div_le_self _ _
  · exact Nat.sub_le _ _
  · rintro ⟨h1, h2⟩
    simp only [smash_eq_pow]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul h1 h2)
  · simp [pad_eq_mul, smash_eq_pow, len_one]
  · intro ha
    rw [hbit, bit_eq_one_iff]
    exact testBit_len_sub_one ha

/-- Bit Extensionality `(BE)` (`ArXiv_ICALP.tex:2097`):
`|a| = |b| ∧ (∀ i < |a|, bit(i, a) = bit(i, b)) → a = b`. -/
@[expose] def bitExtAxiom (b : Bool) : (tacLang b).Formula ℕ :=
  (eqF (lenT (varT 0)) (lenT (varT 1)) ⊓
    bdAllLt 2 (lenT (varT 0)) (eqF (bitT (varT 2) (varT 0)) (bitT (varT 2) (varT 1)))).imp
      (eqF (varT 0) (varT 1))

/-- Bit Comprehension `(BC)` instance for bound term `s`, formula `A`, and fresh `y, i`
(`ArXiv_ICALP.tex:2100`):
`∃ y < pad(1, s), ∀ i < |s|, bit(i, y) = 1 ↔ A(i)`. -/
@[expose] def bitCompAxiom {b : Bool} (y i : ℕ) (s : (tacLang b).Term ℕ)
    (A : (tacLang b).Formula ℕ) : (tacLang b).Formula ℕ :=
  bdExLt y (padT oneT s) (bdAllLt i (lenT s) ((eqF (bitT (varT i) (varT y)) oneT).iff A))

/-- Axioms `N1` (`cmod-n(0) = 0`, `cmod-n(1) = 1`) and `N2` (`ArXiv_ICALP.tex:2551-2554`)
for `TACn⁰` (`n > 1`). -/
@[expose] def cmodAxioms (n : ℕ) : List (L_TACn.Formula ℕ) :=
  let x : L_TACn.Term ℕ := varT 0
  let q : L_TACn.Term ℕ := cmodT (div2T x)
  let bit0 : L_TACn.Term ℕ := mod2T x
  [ eqF (cmodT zeroT) zeroT,
    eqF (cmodT oneT) oneT,
    ((eqF bit0 zeroT).imp (eqF (cmodT x) q)) ⊓
      ((eqF bit0 oneT).imp
        (((ltF q (numeral (n - 1))).imp (eqF (cmodT x) (addT q oneT))) ⊓
          ((leF (numeral (n - 1)) q).imp (eqF (cmodT x) zeroT)))) ]

/-- `cmodn n x x` satisfies `N1` and `N2` in `ℕ` for every `n > 1`. -/
theorem cmodAxiom_realize_nat {n : ℕ} (hn : 1 < n) {φ : L_TACn.Formula ℕ}
    (hφ : φ ∈ cmodAxioms n) (ρ : ℕ → ℕ) :
    let _ := tacNNatStruct n
    φ.Realize ρ := by
  have hcmod_eq : ∀ x : ℕ, cmodn n x x = bcount x x % n := fun x => rfl
  have hbcount_div2 : ∀ x : ℕ, bcount x x = bcount (x / 2) (x / 2) + x % 2 := fun x => by
    by_cases hx : x = 0
    · subst hx; simp [bcount_eq_sum, len_zero]
    · simp only [bcount_eq_sum, len_eq_len_div_two_add_one hx, Finset.sum_range_succ']
      have h0 : bit 0 x = x % 2 := by rw [bit_eq_div_mod]; simp
      have hsucc : ∀ u : ℕ, bit (u + 1) x = bit u (x / 2) := fun u => by
        simp only [bit_eq_testBit, Nat.testBit_succ]
      simp only [hsucc, h0]
  simp only [cmodAxioms, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · simp only [eqF, Formula.realize_equal, realize_cmodT_nat, realize_zeroT_nat, hcmod_eq,
    bcount_eq_sum,
      len_zero, Finset.sum_range_zero, Nat.zero_mod]
  · simp only [eqF, Formula.realize_equal, realize_cmodT_nat, realize_oneT_nat, hcmod_eq,
    bcount_eq_sum,
      len_one, Finset.sum_range_one, bit_eq_testBit]
    have h1 : (1 : ℕ).testBit 0 = true := by decide
    rw [h1]; simp [Nat.mod_eq_of_lt hn]
  · simp only [mod2T, twoMulT, ltF, neF, eqF, Formula.realize_inf, Formula.realize_imp,
      Formula.realize_equal, Formula.realize_not, realize_leF_nat, realize_cmodT_nat,
      realize_div2T_nat, realize_subT_nat, realize_addT_nat, realize_zeroT_nat, realize_oneT_nat,
      Term.realize_var, numeral_realize_nat]
    have hm : ρ 0 - (ρ 0 / 2 + ρ 0 / 2) = ρ 0 % 2 := by omega
    rw [hm, hcmod_eq (ρ 0), hcmod_eq (ρ 0 / 2), hbcount_div2 (ρ 0)]
    have hlt : bcount (ρ 0 / 2) (ρ 0 / 2) % n < n := Nat.mod_lt _ (by omega)
    constructor
    · intro h0; rw [h0, add_zero]
    · intro h1
      rw [h1, Nat.add_mod, Nat.mod_eq_of_lt hn]
      constructor
      · rintro ⟨hle, hne⟩
        have hlt' : bcount (ρ 0 / 2) (ρ 0 / 2) % n + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt']
      · intro hge
        have heq : bcount (ρ 0 / 2) (ρ 0 / 2) % n + 1 = n := by omega
        rw [heq, Nat.mod_self]

/-- Specification of a `TAC⁰`-family bounded arithmetic theory. -/
structure TheorySpec where
  /-- Whether `cmod-n` is in the language (`false` for `TAC⁰` / `TAC⁰[n]`, `true` for `TACn⁰`). -/
  hasCmod : Bool
  /-- If `some n` (with `hasCmod = true`), includes axioms `N1` and `N2` for modulus `n`. -/
  cmodMod : Option ℕ
  /-- If `some n` (with `hasCmod = false`), includes the inference rule `n-PIND`. -/
  pindMod : Option ℕ
  /-- Optional extra axioms (e.g. defining axioms for conservative extensions). -/
  extraAxioms : Set ((tacLang hasCmod).Formula ℕ)

/-- Specification of `TAC⁰` (`ArXiv_ICALP.tex:2092`). -/
@[expose] def tac0Spec : TheorySpec where
  hasCmod := false
  cmodMod := none
  pindMod := none
  extraAxioms := ∅

/-- Specification of `TACn⁰` (`ArXiv_ICALP.tex:2548`). -/
@[expose] def tacNSpec (n : ℕ) : TheorySpec where
  hasCmod := true
  cmodMod := some n
  pindMod := none
  extraAxioms := ∅

/-- Specification of `TAC⁰[n]` (`ArXiv_ICALP.tex:3009`). -/
@[expose] def tac0RuleSpec (n : ℕ) : TheorySpec where
  hasCmod := false
  cmodMod := none
  pindMod := some n
  extraAxioms := ∅

/-- Check whether `a : ℕ` does not occur free in any formula of a list `Γ`. -/
@[expose] def FreshForList {L : FirstOrder.Language} (a : ℕ) (Γ : List (L.Formula ℕ)) : Prop :=
  ∀ φ ∈ Γ, a ∉ φ.freeVarFinset

/-! ### Mutually Inductive Sequent Derivability (`LK` + `esb-LIND` + `n-PIND`) and `IsEsb` -/

mutual

/-- Sequent derivability `T ⊢ Γ ⇒ Δ` in classical `LK` augmented with `BASIC`, `(BE)`, `(BC)`,
`esb-LIND`, optional `N1`/`N2`, optional `n-PIND`, and `T.extraAxioms`. -/
inductive Derives (T : TheorySpec) :
    List ((tacLang T.hasCmod).Formula ℕ) → List ((tacLang T.hasCmod).Formula ℕ) → Prop where
  | id (φ : (tacLang T.hasCmod).Formula ℕ) : Derives T [φ] [φ]
  | weakL {Γ Δ} (φ) : Derives T Γ Δ → Derives T (φ :: Γ) Δ
  | weakR {Γ Δ} (φ) : Derives T Γ Δ → Derives T Γ (φ :: Δ)
  | contrL {Γ Δ} (φ) : Derives T (φ :: φ :: Γ) Δ → Derives T (φ :: Γ) Δ
  | contrR {Γ Δ} (φ) : Derives T Γ (φ :: φ :: Δ) → Derives T Γ (φ :: Δ)
  | permL {Γ₁ Γ₂ Δ} : Γ₁.Perm Γ₂ → Derives T Γ₁ Δ → Derives T Γ₂ Δ
  | permR {Γ Δ₁ Δ₂} : Δ₁.Perm Δ₂ → Derives T Γ Δ₁ → Derives T Γ Δ₂
  | cut {Γ Δ} (φ) : Derives T Γ (φ :: Δ) → Derives T (φ :: Γ) Δ → Derives T Γ Δ
  | botL : Derives T [⊥] []
  | impL {Γ Δ} (φ ψ) :
      Derives T Γ (φ :: Δ) → Derives T (ψ :: Γ) Δ → Derives T (φ.imp ψ :: Γ) Δ
  | impR {Γ Δ} (φ ψ) :
      Derives T (φ :: Γ) (ψ :: Δ) → Derives T Γ (φ.imp ψ :: Δ)
  | allL {Γ Δ} (x : ℕ) (t : (tacLang T.hasCmod).Term ℕ) (φ : (tacLang T.hasCmod).Formula ℕ) :
      Derives T (subst1 x t φ :: Γ) Δ → Derives T (allVar x φ :: Γ) Δ
  | allR {Γ Δ} (x a : ℕ) (φ : (tacLang T.hasCmod).Formula ℕ) :
      FreshForList a Γ → FreshForList a Δ → a ∉ (allVar x φ).freeVarFinset →
      Derives T Γ (subst1 x (varT a) φ :: Δ) → Derives T Γ (allVar x φ :: Δ)
  | eqRefl (t : (tacLang T.hasCmod).Term ℕ) : Derives T [] [eqF t t]
  | eqSubst (x : ℕ) (t₁ t₂ : (tacLang T.hasCmod).Term ℕ) (φ : (tacLang T.hasCmod).Formula ℕ) :
      Derives T [eqF t₁ t₂, subst1 x t₁ φ] [subst1 x t₂ φ]
  | basicAx (φ : (tacLang T.hasCmod).Formula ℕ) (hφ : φ ∈ basicAxiomList T.hasCmod)
      (σ : ℕ → (tacLang T.hasCmod).Term ℕ) :
      Derives T [] [φ.subst σ]
  | bitExt (σ : ℕ → (tacLang T.hasCmod).Term ℕ) :
      Derives T [] [(bitExtAxiom T.hasCmod).subst σ]
  | bitComp (y i : ℕ) (s : (tacLang T.hasCmod).Term ℕ) (A : (tacLang T.hasCmod).Formula ℕ) :
      y ≠ i → y ∉ s.varFinset → i ∉ s.varFinset → y ∉ A.freeVarFinset →
      IsEsb T A → Derives T [] [bitCompAxiom y i s A]
  | cmodAx (hT : T.hasCmod = true) (n : ℕ) (hn : T.cmodMod = some n)
      (φ : L_TACn.Formula ℕ) (hφ : φ ∈ cmodAxioms n) (σ : ℕ → L_TACn.Term ℕ) :
      Derives T [] [hT ▸ (φ.subst σ)]
  | extraAx (φ : (tacLang T.hasCmod).Formula ℕ) (hφ : φ ∈ T.extraAxioms)
      (σ : ℕ → (tacLang T.hasCmod).Term ℕ) :
      Derives T [] [φ.subst σ]
  | esbLIND {Γ Δ} (a : ℕ) (t : (tacLang T.hasCmod).Term ℕ) (A : (tacLang T.hasCmod).Formula ℕ) :
      IsEsb T A → FreshForList a Γ → FreshForList a Δ →
      Derives T (A :: Γ) (subst1 a (addT (varT a) oneT) A :: Δ) →
      Derives T (subst1 a zeroT A :: Γ) (subst1 a (lenT t) A :: Δ)
  | nPIND {Γ Δ} (hT : T.hasCmod = false) (n : ℕ) (hn : T.pindMod = some n)
      (a b y z z' : ℕ) (t : L_TAC0.Term ℕ) (B Bk : L_TAC0.Formula ℕ) :
      a ≠ b → y ≠ a → y ∉ t.varFinset → (y = b ∨ y ∉ B.freeVarFinset) →
      z ≠ a → z ≠ b → z' ≠ a → z' ≠ b → z' ≠ z →
      b ∉ Bk.freeVarFinset → z ∉ Bk.freeVarFinset → z ∉ B.freeVarFinset →
      IsEsb T (hT ▸ B) → IsEsb T (hT ▸ Bk) →
      FreshForList a Γ → FreshForList a Δ → FreshForList b Γ → FreshForList b Δ →
      Derives T (hT ▸ ltF (varT b) (numeral n) :: hT ▸ subst1 a (div2T (varT a)) B :: Γ)
        (hT ▸ bdExLt z (numeral n) (subst1 b (varT z) B ⊓ pindStepA n Bk z' b z) :: Δ) →
      Derives T Γ (hT ▸ bdExLt z' (numeral 2) Bk :: Δ) →
      Derives T (hT ▸ ltF (varT b) (numeral n) :: hT ▸ subst1 a zeroT B :: Γ)
        (hT ▸ exVar y (subst1 a t (subst1 b (varT y) B)) :: Δ)

/-- Essentially sharply bounded (`esb`) formulas in `T` (`ArXiv_ICALP.tex:2056`). -/
inductive IsEsb (T : TheorySpec) : (tacLang T.hasCmod).Formula ℕ → Prop where
  | falsum : IsEsb T ⊥
  | equal (t₁ t₂ : (tacLang T.hasCmod).Term ℕ) : IsEsb T (eqF t₁ t₂)
  | le (t₁ t₂ : (tacLang T.hasCmod).Term ℕ) : IsEsb T (leF t₁ t₂)
  | imp {φ ψ} : IsEsb T φ → IsEsb T ψ → IsEsb T (φ.imp ψ)
  | sbdEx {x : ℕ} {t : (tacLang T.hasCmod).Term ℕ} {φ : (tacLang T.hasCmod).Formula ℕ} :
      x ∉ t.varFinset → IsEsb T φ → IsEsb T (sbdEx x t φ)
  | sbdAll {x : ℕ} {t : (tacLang T.hasCmod).Term ℕ} {φ : (tacLang T.hasCmod).Formula ℕ} :
      x ∉ t.varFinset → IsEsb T φ → IsEsb T (sbdAll x t φ)
  | exUniqueEx {x : ℕ} {s : (tacLang T.hasCmod).Term ℕ} {A B : (tacLang T.hasCmod).Formula ℕ} :
      x ∉ s.varFinset → IsEsb T A → IsEsb T B →
      Derives T [] [bdExUnique x s A] →
      IsEsb T (bdEx x s (A ⊓ B))
  | exUniqueAll {x : ℕ} {s : (tacLang T.hasCmod).Term ℕ} {A B : (tacLang T.hasCmod).Formula ℕ} :
      x ∉ s.varFinset → IsEsb T A → IsEsb T B →
      Derives T [] [bdExUnique x s A] →
      IsEsb T (bdAll x s (A.imp B))

end

/-! ### Sharply Bounded Formulas (`sbf`), `epΣ^b_1`, and `esb`-Definability -/

/-- Sharply bounded formulas (`sbf`, `ArXiv_ICALP.tex:2268`). -/
inductive IsSbf (b : Bool) : (tacLang b).Formula ℕ → Prop where
  | falsum : IsSbf b ⊥
  | equal (t₁ t₂) : IsSbf b (eqF t₁ t₂)
  | le (t₁ t₂) : IsSbf b (leF t₁ t₂)
  | imp {φ ψ} : IsSbf b φ → IsSbf b ψ → IsSbf b (φ.imp ψ)
  | sbdEx {x t φ} : x ∉ t.varFinset → IsSbf b φ → IsSbf b (sbdEx x t φ)
  | sbdAll {x t φ} : x ∉ t.varFinset → IsSbf b φ → IsSbf b (sbdAll x t φ)

/-- Every sharply bounded formula is `esb` in every theory `T`. -/
theorem IsSbf.isEsb {T : TheorySpec} {φ : (tacLang T.hasCmod).Formula ℕ}
    (h : IsSbf T.hasCmod φ) : IsEsb T φ := by
  induction h with
  | falsum => exact .falsum
  | equal t₁ t₂ => exact .equal t₁ t₂
  | le t₁ t₂ => exact .le t₁ t₂
  | imp _ _ ih1 ih2 => exact .imp ih1 ih2
  | sbdEx hx _ ih => exact .sbdEx hx ih
  | sbdAll hx _ ih => exact .sbdAll hx ih

/-- Essentially pure `Σ^b_1` (`epΣ^b_1`) formula (`ArXiv_ICALP.tex:2436-2440`). -/
inductive IsEpSigma1b (T : TheorySpec) : (tacLang T.hasCmod).Formula ℕ → Prop where
  | of_esb {φ} : IsEsb T φ → IsEpSigma1b T φ
  | bdEx {x s φ} : x ∉ s.varFinset → IsEpSigma1b T φ → IsEpSigma1b T (bdEx x s φ)

/-- `esb`-definability of a `p`-ary function `f : (Fin p → ℕ) → ℕ` in theory `T`
(`ArXiv_ICALP.tex:2060-2071`, exact conditions (i), (ii), (iii)). -/
@[expose] def IsEsbDefinable (T : TheorySpec) (nMod : ℕ) {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ (A : (tacLang T.hasCmod).Formula ℕ) (t : (tacLang T.hasCmod).Term ℕ),
    IsEsb T A ∧
    (∀ v ∈ A.freeVarFinset, v ≤ p) ∧
    (∀ v ∈ t.varFinset, v < p) ∧
    Derives T [] [allVars p (bdEx p t A)] ∧
    Derives T []
      [allVars p (allVar p (allVar (p + 1)
        ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1))))))] ∧
    (∀ x : Fin p → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      A.Realize (fun v => if h : v < p then x ⟨v, h⟩ else if v = p then f x else 0))

/-! ### Boolean Closures of `IsEsb` and Derived `LK` Rules -/

namespace IsEsb

variable {T : TheorySpec}

theorem top : IsEsb T ⊤ := .imp .falsum .falsum

theorem not {φ} (h : IsEsb T φ) : IsEsb T φ.not := .imp h .falsum

theorem and {φ ψ} (hφ : IsEsb T φ) (hψ : IsEsb T ψ) : IsEsb T (φ ⊓ ψ) :=
  (hφ.imp hψ.not).not

theorem or {φ ψ} (hφ : IsEsb T φ) (hψ : IsEsb T ψ) : IsEsb T (φ ⊔ ψ) :=
  hφ.not.imp hψ

theorem iff {φ ψ} (hφ : IsEsb T φ) (hψ : IsEsb T ψ) : IsEsb T (φ.iff ψ) :=
  (hφ.imp hψ).and (hψ.imp hφ)

theorem lt (t₁ t₂) : IsEsb T (ltF t₁ t₂) := (IsEsb.le t₁ t₂).and (IsEsb.equal t₁ t₂).not

theorem sbdExLt {x : ℕ} {t : (tacLang T.hasCmod).Term ℕ} {φ : (tacLang T.hasCmod).Formula ℕ}
    (hx : x ∉ t.varFinset) (hφ : IsEsb T φ) : IsEsb T (bdExLt x (lenT t) φ) :=
  IsEsb.sbdEx hx ((IsEsb.equal (varT x) (lenT t)).not.and hφ)

theorem sbdAllLt {x : ℕ} {t : (tacLang T.hasCmod).Term ℕ} {φ : (tacLang T.hasCmod).Formula ℕ}
    (hx : x ∉ t.varFinset) (hφ : IsEsb T φ) : IsEsb T (bdAllLt x (lenT t) φ) :=
  IsEsb.sbdAll hx ((IsEsb.equal (varT x) (lenT t)).not.imp hφ)

theorem finOr {k : ℕ} {f : Fin k → (tacLang T.hasCmod).Formula ℕ}
    (hf : ∀ i, IsEsb T (f i)) : IsEsb T (Papers.arxiv_2605_23805.finOr k f) := by
  induction k with
  | zero => exact .falsum
  | succ k ih => exact (ih fun i => hf i.castSucc).or (hf (Fin.last k))

theorem finAnd {k : ℕ} {f : Fin k → (tacLang T.hasCmod).Formula ℕ}
    (hf : ∀ i, IsEsb T (f i)) : IsEsb T (Papers.arxiv_2605_23805.finAnd k f) := by
  induction k with
  | zero => exact .top
  | succ k ih => exact (ih fun i => hf i.castSucc).and (hf (Fin.last k))

end IsEsb

/-! ### Semantic Characterization Equations for Syntax and Axioms -/

/-- Membership in `basicAxiomList b` via index lookup. -/
theorem mem_basicAxiomList_of_getElem {b : Bool} (i : ℕ) (hi : i < (basicAxiomList b).length)
    {φ : (tacLang b).Formula ℕ} (h : (basicAxiomList b)[i] = φ) :
    φ ∈ basicAxiomList b := h ▸ List.getElem_mem hi

/-- Explicit axiom-list characterization of `basicAxiomList b`. -/
theorem basicAxiomList_eq_axioms (b : Bool) :
    basicAxiomList b =
      (let a : (tacLang b).Term ℕ := varT 0
       let bv : (tacLang b).Term ℕ := varT 1
       let c : (tacLang b).Term ℕ := varT 2
       let d : (tacLang b).Term ℕ := varT 3
       [ (leF a bv).imp (leF a (addT bv oneT)),
         neF a (addT a oneT),
         leF a a,
         (leF a bv ⊓ neF a bv).iff (leF (addT a oneT) bv),
         (neF a zeroT).imp (neF (twoMulT a) zeroT),
         leF a bv ⊔ leF bv a,
         (leF a bv ⊓ leF bv a).imp (eqF a bv),
         (leF a bv ⊓ leF bv c).imp (leF a c),
         eqF (lenT zeroT) zeroT,
         eqF (lenT oneT) oneT,
         (neF a zeroT).imp
           (eqF (lenT (twoMulT a)) (addT (lenT a) oneT) ⊓
             eqF (lenT (addT (twoMulT a) oneT)) (addT (lenT a) oneT)),
         (leF a bv).imp (leF (lenT a) (lenT bv)),
         eqF (lenT (smashT oneT bv)) (addT (lenT bv) oneT),
         (neF a zeroT).imp
           (eqF (lenT (smashT (twoMulT a) bv)) (addT (lenT (smashT a bv)) (lenT bv))),
         eqF (smashT zeroT a) oneT,
         (neF a zeroT).imp
           (eqF (smashT oneT (twoMulT a)) (twoMulT (smashT oneT a)) ⊓
             eqF (smashT oneT (addT (twoMulT a) oneT)) (twoMulT (smashT oneT a))),
         eqF (smashT a bv) (smashT bv a),
         (eqF (lenT a) (lenT bv)).imp (eqF (smashT a c) (smashT bv c)),
         (eqF (lenT a) (addT (lenT bv) (lenT c))).imp
           (eqF (smashT a d) (div2T (padT (smashT bv d) (smashT c d)))),
         leF a (addT a bv),
         (leF a bv ⊓ neF a bv).imp
           (leF (addT (twoMulT a) oneT) (twoMulT bv) ⊓ neF (addT (twoMulT a) oneT) (twoMulT bv)),
         eqF (addT a bv) (addT bv a),
         eqF (addT a zeroT) a,
         eqF (addT a (addT bv oneT)) (addT (addT a bv) oneT),
         eqF (addT (addT a bv) c) (addT a (addT bv c)),
         (leF (addT a bv) (addT a c)).iff (leF bv c),
         (neF a zeroT).imp (eqF (lenT a) (addT (lenT (div2T a)) oneT)),
         (eqF a (div2T bv)).iff (eqF (twoMulT a) bv ⊔ eqF (addT (twoMulT a) oneT) bv),
         eqF (padT a zeroT) a,
         (neF bv zeroT).imp (eqF (padT a bv) (addT (padT a (div2T bv)) (padT a (div2T bv)))),
         eqF (mspT a zeroT) a,
         eqF (mspT a (addT bv oneT)) (div2T (mspT a bv)),
         leF zeroT a,
         eqF (subT a zeroT) a,
         eqF (subT zeroT a) zeroT,
         (leF bv a).imp (eqF (addT (subT a bv) bv) a),
         eqF (subT (addT a bv) bv) a,
         (leF a bv).imp (eqF (subT a bv) zeroT),
         eqF (subT (addT a oneT) (addT bv oneT)) (subT a bv),
         (leF (addT bv oneT) a).imp (eqF (addT (subT a (addT bv oneT)) oneT) (subT a bv)),
         eqF (mspT a (lenT a)) zeroT,
         (ltF a (padT oneT bv)).iff (leF (lenT a) (lenT bv)),
         eqF (lenT (padT oneT bv)) (addT (lenT bv) oneT),
         eqF (padT zeroT bv) zeroT,
         eqF (padT (addT a bv) c) (addT (padT a c) (padT bv c)),
         (eqF (lenT bv) (lenT c)).imp (eqF (padT a bv) (padT a c)),
         eqF (bitT bv a) zeroT ⊔ eqF (bitT bv a) oneT,
         (leF (lenT a) bv).imp (eqF (bitT bv a) zeroT),
         (ltF a (padT oneT bv)).imp
           (((ltF c (lenT bv)).imp (eqF (bitT c (addT (padT d bv) a)) (bitT c a))) ⊓
             ((leF (lenT bv) c).imp
               (eqF (bitT c (addT (padT d bv) a)) (bitT (subT c (lenT bv)) d)))),
         (ltF a (padT oneT bv) ⊓ neF c zeroT).imp
           (eqF (lenT (addT (padT c bv) a)) (addT (lenT c) (lenT bv))),
         (ltF c (lenT bv)).imp
           (eqF (lenT (subT (mspT (padT oneT bv) (addT c oneT)) oneT))
             (subT (lenT bv) (addT c oneT))),
         ltF a (padT oneT a),
         leF (lenT a) a,
         (leF a bv ⊓ leF (lenT c) (lenT d)).imp (leF (padT a c) (padT bv d)),
         leF (div2T a) a,
         leF (mspT a bv) a,
         leF (subT a bv) a,
         (leF (lenT a) (lenT c) ⊓ leF (lenT bv) (lenT d)).imp (leF (smashT a bv) (smashT c d)),
         eqF (padT oneT a) (smashT oneT a),
         (neF a zeroT).imp (eqF (bitT (subT (lenT a) oneT) a) oneT) ]) := rfl

/-- Membership in `cmodAxioms n` via index lookup. -/
theorem mem_cmodAxioms_of_getElem {n : ℕ} (i : ℕ) (hi : i < (cmodAxioms n).length)
    {φ : L_TACn.Formula ℕ} (h : (cmodAxioms n)[i] = φ) :
    φ ∈ cmodAxioms n := h ▸ List.getElem_mem hi

/-- Characterization of `cmodAxioms n` as its three-element axiom list. -/
theorem cmodAxioms_eq_list (n : ℕ) :
    cmodAxioms n =
      [ eqF (cmodT zeroT) zeroT,
        eqF (cmodT oneT) oneT,
        ((eqF (mod2T (varT 0)) zeroT).imp (eqF (cmodT (varT 0)) (cmodT (div2T (varT 0))))) ⊓
          ((eqF (mod2T (varT 0)) oneT).imp
            (((ltF (cmodT (div2T (varT 0))) (numeral (n - 1))).imp
                (eqF (cmodT (varT 0)) (addT (cmodT (div2T (varT 0))) oneT))) ⊓
              ((leF (numeral (n - 1)) (cmodT (div2T (varT 0)))).imp
                (eqF (cmodT (varT 0)) zeroT)))) ] := rfl

theorem varT_eq_var {b : Bool} (x : ℕ) : (varT x : (tacLang b).Term ℕ) = Term.var x := rfl
theorem zeroT_eq_func {b : Bool} :
    (zeroT : (tacLang b).Term ℕ) = Term.func TacFunc.zero Fin.elim0 := rfl
theorem oneT_eq_func {b : Bool} :
    (oneT : (tacLang b).Term ℕ) = Term.func TacFunc.one Fin.elim0 := rfl
theorem addT_eq_func {b : Bool} (s t : (tacLang b).Term ℕ) :
    addT s t = Term.func TacFunc.add ![s, t] := rfl
theorem div2T_eq_func {b : Bool} (t : (tacLang b).Term ℕ) :
    div2T t = Term.func TacFunc.div2 ![t] := rfl
theorem lenT_eq_func {b : Bool} (t : (tacLang b).Term ℕ) :
    lenT t = Term.func TacFunc.len ![t] := rfl
theorem subT_eq_func {b : Bool} (s t : (tacLang b).Term ℕ) :
    subT s t = Term.func TacFunc.sub ![s, t] := rfl
theorem padT_eq_func {b : Bool} (s t : (tacLang b).Term ℕ) :
    padT s t = Term.func TacFunc.pad ![s, t] := rfl
theorem mspT_eq_func {b : Bool} (s t : (tacLang b).Term ℕ) :
    mspT s t = Term.func TacFunc.msp ![s, t] := rfl
theorem smashT_eq_func {b : Bool} (s t : (tacLang b).Term ℕ) :
    smashT s t = Term.func TacFunc.smash ![s, t] := rfl
theorem cmodT_eq_func (t : L_TACn.Term ℕ) :
    cmodT t = Term.func (TacFunc.cmod rfl) ![t] := rfl
theorem twoMulT_eq_add {b : Bool} (t : (tacLang b).Term ℕ) : twoMulT t = addT t t := rfl
theorem mod2T_eq_sub {b : Bool} (t : (tacLang b).Term ℕ) :
    mod2T t = subT t (twoMulT (div2T t)) := rfl
theorem bitT_eq_mod2 {b : Bool} (i a : (tacLang b).Term ℕ) : bitT i a = mod2T (mspT a i) := rfl
theorem sgT_eq_sub {b : Bool} (t : (tacLang b).Term ℕ) :
    sgT t = subT oneT (subT oneT t) := rfl
theorem eqF_eq_equal {b : Bool} (s t : (tacLang b).Term ℕ) : eqF s t = s.equal t := rfl
theorem leF_eq_rel {b : Bool} (s t : (tacLang b).Term ℕ) :
    leF s t = Relations.formula TacRel.le ![s, t] := rfl
theorem neF_eq_not {b : Bool} (s t : (tacLang b).Term ℕ) : neF s t = (eqF s t).not := rfl
theorem ltF_eq_inf {b : Bool} (s t : (tacLang b).Term ℕ) :
    ltF s t = (leF s t ⊓ neF s t) := rfl
theorem bindVar_eq_relabel {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) :
    bindVar x φ = BoundedFormula.relabel (fun y => if y = x then Sum.inr 0 else Sum.inl y) φ := rfl
theorem allVar_eq_all {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) :
    allVar x φ = (bindVar x φ).all := rfl
theorem exVar_eq_ex {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) :
    exVar x φ = (bindVar x φ).ex := rfl
theorem substTerm1_eq_subst {L : FirstOrder.Language} (x : ℕ) (s t : L.Term ℕ) :
    substTerm1 x s t = t.subst (fun y => if y = x then s else Term.var y) := rfl
theorem subst1_eq_subst {L : FirstOrder.Language} (x : ℕ) (s : L.Term ℕ) (φ : L.Formula ℕ) :
    subst1 x s φ = φ.subst (fun y => if y = x then s else Term.var y) := rfl
theorem bdEx_eq_exVar {b : Bool} (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    bdEx x t φ = exVar x (leF (varT x) t ⊓ φ) := rfl
theorem bdAll_eq_allVar {b : Bool} (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    bdAll x t φ = allVar x ((leF (varT x) t).imp φ) := rfl
theorem bdExLt_eq_bdEx {b : Bool} (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    bdExLt x t φ = bdEx x t (neF (varT x) t ⊓ φ) := rfl
theorem bdAllLt_eq_bdAll {b : Bool} (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    bdAllLt x t φ = bdAll x t ((neF (varT x) t).imp φ) := rfl
theorem sbdEx_eq_bdEx {b : Bool} (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    sbdEx x t φ = bdEx x (lenT t) φ := rfl
theorem sbdAll_eq_bdAll {b : Bool} (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    sbdAll x t φ = bdAll x (lenT t) φ := rfl
theorem freshVar_eq_max {L : FirstOrder.Language} (x : ℕ) (t : L.Term ℕ) (φ : L.Formula ℕ) :
    freshVar x t φ = max (x + 1) (max (t.varFinset.sup id + 1) (φ.freeVarFinset.sup id + 1)) := rfl
theorem bdExUnique_eq_inf {b : Bool} (x : ℕ) (t : (tacLang b).Term ℕ) (φ : (tacLang b).Formula ℕ) :
    bdExUnique x t φ =
      let z := freshVar x t φ
      bdEx x t φ ⊓ allVar x (allVar z (((leF (varT x) t ⊓ φ) ⊓
        (leF (varT z) t ⊓ subst1 x (varT z) φ)).imp (eqF (varT x) (varT z)))) := rfl
theorem numeral_zero {b : Bool} : (numeral 0 : (tacLang b).Term ℕ) = zeroT := rfl
theorem numeral_one {b : Bool} : (numeral 1 : (tacLang b).Term ℕ) = oneT := rfl
theorem numeral_add_two {b : Bool} (k : ℕ) :
    (numeral (k + 2) : (tacLang b).Term ℕ) = addT (numeral (k + 1)) oneT := rfl
theorem allVars_zero {L : FirstOrder.Language} (φ : L.Formula ℕ) : allVars 0 φ = φ := rfl
theorem allVars_succ {L : FirstOrder.Language} (p : ℕ) (φ : L.Formula ℕ) :
    allVars (p + 1) φ = allVar p (allVars p φ) := rfl
theorem modStepEq_eq_sup {b : Bool} (n : ℕ) (y z' z : (tacLang b).Term ℕ) :
    modStepEq n y z' z =
      (eqF z' zeroT ⊓ eqF z y) ⊔
        (eqF z' oneT ⊓
          ((ltF y (numeral (n - 1)) ⊓ eqF z (addT y oneT)) ⊔
            (leF (numeral (n - 1)) y ⊓ eqF z zeroT))) := rfl
theorem bitCompAxiom_eq_bdEx {b : Bool} (y i : ℕ) (s : (tacLang b).Term ℕ)
    (A : (tacLang b).Formula ℕ) :
    bitCompAxiom y i s A =
      bdExLt y (padT oneT s) (bdAllLt i (lenT s) ((eqF (bitT (varT i) (varT y)) oneT).iff A)) :=
  rfl
theorem bitExtAxiom_eq_imp (b : Bool) :
    bitExtAxiom b =
      (eqF (lenT (varT 0)) (lenT (varT 1)) ⊓
        bdAllLt 2 (lenT (varT 0)) (eqF (bitT (varT 2) (varT 0)) (bitT (varT 2) (varT 1)))).imp
          (eqF (varT 0) (varT 1)) := rfl
theorem tacNSpec_hasCmod (n : ℕ) : (tacNSpec n).hasCmod = true := rfl
theorem tacNSpec_cmodMod (n : ℕ) : (tacNSpec n).cmodMod = some n := rfl

end

end Papers.arxiv_2605_23805
