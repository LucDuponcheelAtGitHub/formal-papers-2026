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

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution
public import Mathlib.Data.PNat.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantifier-Free Linear Integer Arithmetic with Constant Division/Modulo and ITE

This module formalizes the target SMT theory `𝒯_LIA` used throughout Section 4 of
*DateSAT: A Framework for Solving Date and Period Constraints* (`arXiv:2605.25180v1`,
`main.tex:559-560`): quantifier-free linear integer arithmetic extended with Euclidean division
and non-negative modulo by positive integer constants, conditional (`ITE`) terms, and boolean
variables/connectives.

## Main definitions

* `LIATerm`, `LIAFormula`: mutually inductive syntax for `𝒯_LIA` terms and formulas.
* `LIAEnv`, `evalTerm`, `evalFormula`, `LIASatisfiable`: concrete interpretation and
  satisfiability in `ℤ` and `Bool`.
* `decidableLIASatisfiable`: computable decision procedure for `LIASatisfiable`, obtained by
  variable reindexing, boolean-variable elimination, fresh-variable elimination of `ediv`, `emod`,
  and `ite`, disjunctive normal form conversion, and bounded finite search via
  `Matrix.exists_int_mulVec_le_abs_le` from `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2605_25180

/-! ## Syntax and Semantics of `𝒯_LIA` -/

universe u v

mutual

/-- Integer terms of `𝒯_LIA` over integer variables `V` and boolean variables `B`, supporting
linear arithmetic, Euclidean division/modulo by positive constants (`ℕ+`), and `ITE`. -/
inductive LIATerm (V : Type u) (B : Type v) where
  | var (v : V)
  | const (c : ℤ)
  | add (t₁ t₂ : LIATerm V B)
  | sub (t₁ t₂ : LIATerm V B)
  | neg (t : LIATerm V B)
  | smul (c : ℤ) (t : LIATerm V B)
  | ediv (t : LIATerm V B) (d : ℕ+)
  | emod (t : LIATerm V B) (d : ℕ+)
  | ite (f : LIAFormula V B) (t₁ t₂ : LIATerm V B)

/-- Quantifier-free boolean formulas of `𝒯_LIA` over integer variables `V` and boolean
variables `B`. -/
inductive LIAFormula (V : Type u) (B : Type v) where
  | tt
  | ff
  | bvar (b : B)
  | not (f : LIAFormula V B)
  | and (f₁ f₂ : LIAFormula V B)
  | or (f₁ f₂ : LIAFormula V B)
  | imp (f₁ f₂ : LIAFormula V B)
  | biff (f₁ f₂ : LIAFormula V B)
  | le (t₁ t₂ : LIATerm V B)
  | lt (t₁ t₂ : LIATerm V B)
  | eq (t₁ t₂ : LIATerm V B)

end

/-- Concrete assignment to integer variables `V` and boolean variables `B`. -/
@[ext] structure LIAEnv (V B : Type*) where
  /-- Integer variable assignment. -/
  intVal : V → ℤ
  /-- Boolean variable assignment. -/
  boolVal : B → Bool

mutual

/-- Evaluate a `𝒯_LIA` term under an environment `σ`. -/
@[expose] def evalTerm {V B : Type*} (σ : LIAEnv V B) : LIATerm V B → ℤ
  | .var v => σ.intVal v
  | .const c => c
  | .add t₁ t₂ => evalTerm σ t₁ + evalTerm σ t₂
  | .sub t₁ t₂ => evalTerm σ t₁ - evalTerm σ t₂
  | .neg t => -evalTerm σ t
  | .smul c t => c * evalTerm σ t
  | .ediv t d => evalTerm σ t / (d : ℤ)
  | .emod t d => evalTerm σ t % (d : ℤ)
  | .ite f t₁ t₂ => if evalFormula σ f then evalTerm σ t₁ else evalTerm σ t₂

/-- Evaluate a `𝒯_LIA` formula under an environment `σ`. -/
@[expose] def evalFormula {V B : Type*} (σ : LIAEnv V B) : LIAFormula V B → Bool
  | .tt => true
  | .ff => false
  | .bvar b => σ.boolVal b
  | .not f => !(evalFormula σ f)
  | .and f₁ f₂ => evalFormula σ f₁ && evalFormula σ f₂
  | .or f₁ f₂ => evalFormula σ f₁ || evalFormula σ f₂
  | .imp f₁ f₂ => !(evalFormula σ f₁) || evalFormula σ f₂
  | .biff f₁ f₂ => evalFormula σ f₁ == evalFormula σ f₂
  | .le t₁ t₂ => decide (evalTerm σ t₁ ≤ evalTerm σ t₂)
  | .lt t₁ t₂ => decide (evalTerm σ t₁ < evalTerm σ t₂)
  | .eq t₁ t₂ => decide (evalTerm σ t₁ = evalTerm σ t₂)

end

@[simp] theorem evalTerm_var {V B : Type*} (σ : LIAEnv V B) (v : V) :
    evalTerm σ (.var v) = σ.intVal v := rfl

@[simp] theorem evalTerm_const {V B : Type*} (σ : LIAEnv V B) (c : ℤ) :
    evalTerm σ (.const c) = c := rfl

@[simp] theorem evalTerm_add {V B : Type*} (σ : LIAEnv V B) (t₁ t₂ : LIATerm V B) :
    evalTerm σ (.add t₁ t₂) = evalTerm σ t₁ + evalTerm σ t₂ := rfl

@[simp] theorem evalTerm_sub {V B : Type*} (σ : LIAEnv V B) (t₁ t₂ : LIATerm V B) :
    evalTerm σ (.sub t₁ t₂) = evalTerm σ t₁ - evalTerm σ t₂ := rfl

@[simp] theorem evalTerm_neg {V B : Type*} (σ : LIAEnv V B) (t : LIATerm V B) :
    evalTerm σ (.neg t) = -evalTerm σ t := rfl

@[simp] theorem evalTerm_smul {V B : Type*} (σ : LIAEnv V B) (c : ℤ) (t : LIATerm V B) :
    evalTerm σ (.smul c t) = c * evalTerm σ t := rfl

@[simp] theorem evalTerm_ediv {V B : Type*} (σ : LIAEnv V B) (t : LIATerm V B) (d : ℕ+) :
    evalTerm σ (.ediv t d) = evalTerm σ t / (d : ℤ) := rfl

@[simp] theorem evalTerm_emod {V B : Type*} (σ : LIAEnv V B) (t : LIATerm V B) (d : ℕ+) :
    evalTerm σ (.emod t d) = evalTerm σ t % (d : ℤ) := rfl

@[simp] theorem evalTerm_ite {V B : Type*} (σ : LIAEnv V B) (f : LIAFormula V B)
    (t₁ t₂ : LIATerm V B) :
    evalTerm σ (.ite f t₁ t₂) =
      if evalFormula σ f = true then evalTerm σ t₁ else evalTerm σ t₂ := rfl

@[simp] theorem evalFormula_tt {V B : Type*} (σ : LIAEnv V B) :
    evalFormula σ .tt = true := rfl

@[simp] theorem evalFormula_ff {V B : Type*} (σ : LIAEnv V B) :
    evalFormula σ .ff = false := rfl

@[simp] theorem evalFormula_bvar {V B : Type*} (σ : LIAEnv V B) (b : B) :
    evalFormula σ (.bvar b) = σ.boolVal b := rfl

@[simp] theorem evalFormula_not {V B : Type*} (σ : LIAEnv V B) (f : LIAFormula V B) :
    evalFormula σ (.not f) = !(evalFormula σ f) := rfl

@[simp] theorem evalFormula_and {V B : Type*} (σ : LIAEnv V B) (f₁ f₂ : LIAFormula V B) :
    evalFormula σ (.and f₁ f₂) = (evalFormula σ f₁ && evalFormula σ f₂) := rfl

@[simp] theorem evalFormula_or {V B : Type*} (σ : LIAEnv V B) (f₁ f₂ : LIAFormula V B) :
    evalFormula σ (.or f₁ f₂) = (evalFormula σ f₁ || evalFormula σ f₂) := rfl

@[simp] theorem evalFormula_imp {V B : Type*} (σ : LIAEnv V B) (f₁ f₂ : LIAFormula V B) :
    evalFormula σ (.imp f₁ f₂) = (!(evalFormula σ f₁) || evalFormula σ f₂) := rfl

@[simp] theorem evalFormula_biff {V B : Type*} (σ : LIAEnv V B) (f₁ f₂ : LIAFormula V B) :
    evalFormula σ (.biff f₁ f₂) = (evalFormula σ f₁ == evalFormula σ f₂) := rfl

@[simp] theorem evalFormula_le {V B : Type*} (σ : LIAEnv V B) (t₁ t₂ : LIATerm V B) :
    evalFormula σ (.le t₁ t₂) = decide (evalTerm σ t₁ ≤ evalTerm σ t₂) := rfl

@[simp] theorem evalFormula_lt {V B : Type*} (σ : LIAEnv V B) (t₁ t₂ : LIATerm V B) :
    evalFormula σ (.lt t₁ t₂) = decide (evalTerm σ t₁ < evalTerm σ t₂) := rfl

@[simp] theorem evalFormula_eq {V B : Type*} (σ : LIAEnv V B) (t₁ t₂ : LIATerm V B) :
    evalFormula σ (.eq t₁ t₂) = decide (evalTerm σ t₁ = evalTerm σ t₂) := rfl

/-- Satisfiability of a `𝒯_LIA` formula (`main.tex:559-560`). -/
@[expose] def LIASatisfiable {V B : Type*} (φ : LIAFormula V B) : Prop :=
  ∃ σ : LIAEnv V B, evalFormula σ φ = true

/-! ## Pure Affine Inequalities, DNF, and Matrix Small-Solution Decidability -/

private structure AffineExpr (n : ℕ) where
  coeffs : Fin n → ℤ
  const : ℤ

private def AffineExpr.eval {n : ℕ} (x : Fin n → ℤ) (a : AffineExpr n) : ℤ :=
  (∑ j : Fin n, a.coeffs j * x j) + a.const

private def AffineExpr.var {n : ℕ} (i : Fin n) : AffineExpr n :=
  ⟨fun j ↦ if j = i then 1 else 0, 0⟩

private def AffineExpr.ofConst {n : ℕ} (c : ℤ) : AffineExpr n :=
  ⟨fun _ ↦ 0, c⟩

private def AffineExpr.add {n : ℕ} (a b : AffineExpr n) : AffineExpr n :=
  ⟨fun j ↦ a.coeffs j + b.coeffs j, a.const + b.const⟩

private def AffineExpr.sub {n : ℕ} (a b : AffineExpr n) : AffineExpr n :=
  ⟨fun j ↦ a.coeffs j - b.coeffs j, a.const - b.const⟩

private def AffineExpr.neg {n : ℕ} (a : AffineExpr n) : AffineExpr n :=
  ⟨fun j ↦ -a.coeffs j, -a.const⟩

private def AffineExpr.smul {n : ℕ} (c : ℤ) (a : AffineExpr n) : AffineExpr n :=
  ⟨fun j ↦ c * a.coeffs j, c * a.const⟩

private def AffineExpr.reindex {n m : ℕ} (f : Fin n → Fin m) (a : AffineExpr n) : AffineExpr m :=
  ⟨fun k ↦ ∑ j : Fin n, if f j = k then a.coeffs j else 0, a.const⟩

private lemma AffineExpr.eval_var {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (AffineExpr.var i).eval x = x i := by
  simp [AffineExpr.eval, AffineExpr.var]

private lemma AffineExpr.eval_ofConst {n : ℕ} (x : Fin n → ℤ) (c : ℤ) :
    (AffineExpr.ofConst c).eval x = c := by
  simp [AffineExpr.eval, AffineExpr.ofConst]

private lemma AffineExpr.eval_add {n : ℕ} (x : Fin n → ℤ) (a b : AffineExpr n) :
    (a.add b).eval x = a.eval x + b.eval x := by
  simp only [AffineExpr.eval, AffineExpr.add, add_mul, Finset.sum_add_distrib]
  ring

private lemma AffineExpr.eval_sub {n : ℕ} (x : Fin n → ℤ) (a b : AffineExpr n) :
    (a.sub b).eval x = a.eval x - b.eval x := by
  simp only [AffineExpr.eval, AffineExpr.sub, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma AffineExpr.eval_neg {n : ℕ} (x : Fin n → ℤ) (a : AffineExpr n) :
    a.neg.eval x = -a.eval x := by
  simp only [AffineExpr.eval, AffineExpr.neg, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma AffineExpr.eval_smul {n : ℕ} (x : Fin n → ℤ) (c : ℤ) (a : AffineExpr n) :
    (a.smul c).eval x = c * a.eval x := by
  simp only [AffineExpr.eval, AffineExpr.smul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma AffineExpr.eval_reindex {n m : ℕ} (f : Fin n → Fin m) (y : Fin m → ℤ)
    (a : AffineExpr n) :
    (a.reindex f).eval y = a.eval (y ∘ f) := by
  unfold AffineExpr.eval AffineExpr.reindex
  congr 1
  calc
    ∑ k : Fin m, (∑ j : Fin n, if f j = k then a.coeffs j else 0) * y k
        = ∑ k : Fin m, ∑ j : Fin n, (if f j = k then a.coeffs j else 0) * y k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ j : Fin n, ∑ k : Fin m, (if f j = k then a.coeffs j else 0) * y k := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin n, a.coeffs j * y (f j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [ite_mul]

private structure LinIneq (n : ℕ) where
  coeffs : Fin n → ℤ
  rhs : ℤ

private def LinIneq.eval {n : ℕ} (x : Fin n → ℤ) (q : LinIneq n) : Bool :=
  decide ((∑ j : Fin n, q.coeffs j * x j) ≤ q.rhs)

private def LinIneq.ofLe {n : ℕ} (a b : AffineExpr n) : LinIneq n :=
  ⟨fun j ↦ a.coeffs j - b.coeffs j, b.const - a.const⟩

private def LinIneq.neg {n : ℕ} (q : LinIneq n) : LinIneq n :=
  ⟨fun j ↦ -q.coeffs j, -q.rhs - 1⟩

private def LinIneq.reindex {n m : ℕ} (f : Fin n → Fin m) (q : LinIneq n) : LinIneq m :=
  ⟨fun k ↦ ∑ j : Fin n, if f j = k then q.coeffs j else 0, q.rhs⟩

private lemma LinIneq.eval_ofLe {n : ℕ} (x : Fin n → ℤ) (a b : AffineExpr n) :
    (LinIneq.ofLe a b).eval x = decide (a.eval x ≤ b.eval x) := by
  unfold LinIneq.eval LinIneq.ofLe AffineExpr.eval
  simp only [sub_mul, Finset.sum_sub_distrib, decide_eq_decide]
  omega

private lemma LinIneq.eval_neg {n : ℕ} (x : Fin n → ℤ) (q : LinIneq n) :
    q.neg.eval x = !(q.eval x) := by
  unfold LinIneq.eval LinIneq.neg
  simp only [neg_mul, Finset.sum_neg_distrib]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private lemma LinIneq.eval_reindex {n m : ℕ} (f : Fin n → Fin m) (y : Fin m → ℤ)
    (q : LinIneq n) :
    (q.reindex f).eval y = q.eval (y ∘ f) := by
  unfold LinIneq.eval LinIneq.reindex
  congr 1
  have h : (AffineExpr.reindex f ⟨q.coeffs, 0⟩).eval y =
      (⟨q.coeffs, 0⟩ : AffineExpr n).eval (y ∘ f) :=
    AffineExpr.eval_reindex f y ⟨q.coeffs, 0⟩
  simp only [AffineExpr.eval, AffineExpr.reindex, add_zero] at h
  rw [h]

private inductive LinFormula (n : ℕ) where
  | tt
  | ff
  | ineq (q : LinIneq n)
  | not (f : LinFormula n)
  | and (f₁ f₂ : LinFormula n)
  | or (f₁ f₂ : LinFormula n)

private def LinFormula.eval {n : ℕ} (x : Fin n → ℤ) : LinFormula n → Bool
  | .tt => true
  | .ff => false
  | .ineq q => q.eval x
  | .not f => !(f.eval x)
  | .and f₁ f₂ => f₁.eval x && f₂.eval x
  | .or f₁ f₂ => f₁.eval x || f₂.eval x

private def LinFormula.reindex {n m : ℕ} (f : Fin n → Fin m) : LinFormula n → LinFormula m
  | .tt => .tt
  | .ff => .ff
  | .ineq q => .ineq (q.reindex f)
  | .not φ => .not (φ.reindex f)
  | .and φ₁ φ₂ => .and (φ₁.reindex f) (φ₂.reindex f)
  | .or φ₁ φ₂ => .or (φ₁.reindex f) (φ₂.reindex f)

private lemma LinFormula.eval_reindex {n m : ℕ} (f : Fin n → Fin m) (y : Fin m → ℤ)
    (φ : LinFormula n) :
    (φ.reindex f).eval y = φ.eval (y ∘ f) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | ineq q => exact LinIneq.eval_reindex f y q
  | not φ ih => simp [LinFormula.reindex, LinFormula.eval, ih]
  | and φ₁ φ₂ ih₁ ih₂ => simp [LinFormula.reindex, LinFormula.eval, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => simp [LinFormula.reindex, LinFormula.eval, ih₁, ih₂]

private def dnfAnd {n : ℕ} (d₁ d₂ : List (List (LinIneq n))) : List (List (LinIneq n)) :=
  d₁.flatMap fun c₁ ↦ d₂.map fun c₂ ↦ c₁ ++ c₂

private def LinFormula.toDNF {n : ℕ} (pol : Bool) : LinFormula n → List (List (LinIneq n))
  | .tt => if pol then [[]] else []
  | .ff => if pol then [] else [[]]
  | .ineq q => if pol then [[q]] else [[q.neg]]
  | .not φ => φ.toDNF (!pol)
  | .and φ₁ φ₂ =>
      if pol then dnfAnd (φ₁.toDNF true) (φ₂.toDNF true)
      else φ₁.toDNF false ++ φ₂.toDNF false
  | .or φ₁ φ₂ =>
      if pol then φ₁.toDNF true ++ φ₂.toDNF true
      else dnfAnd (φ₁.toDNF false) (φ₂.toDNF false)

private def evalConj {n : ℕ} (x : Fin n → ℤ) (c : List (LinIneq n)) : Prop :=
  ∀ q ∈ c, q.eval x = true

private lemma eval_toDNF_iff {n : ℕ} (x : Fin n → ℤ) (φ : LinFormula n) :
    ∀ pol : Bool,
      (φ.eval x = pol) ↔ ∃ c ∈ φ.toDNF pol, evalConj x c := by
  induction φ with
  | tt =>
    intro pol; cases pol <;> simp [LinFormula.eval, LinFormula.toDNF, evalConj]
  | ff =>
    intro pol; cases pol <;> simp [LinFormula.eval, LinFormula.toDNF, evalConj]
  | ineq q =>
    intro pol; cases pol
    · simp [LinFormula.eval, LinFormula.toDNF, evalConj, LinIneq.eval_neg]
    · simp [LinFormula.eval, LinFormula.toDNF, evalConj]
  | not φ ih =>
    intro pol
    simpa [LinFormula.eval, LinFormula.toDNF, Bool.not_eq_eq_eq_not] using ih (!pol)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro pol; cases pol
    · simp only [LinFormula.eval, LinFormula.toDNF, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_false_iff, List.mem_append]
      rw [ih₁ false, ih₂ false]
      constructor
      · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
        · exact ⟨c, Or.inl hc, h⟩
        · exact ⟨c, Or.inr hc, h⟩
      · rintro ⟨c, hc | hc, h⟩
        · exact Or.inl ⟨c, hc, h⟩
        · exact Or.inr ⟨c, hc, h⟩
    · simp only [LinFormula.eval, LinFormula.toDNF, ↓reduceIte, Bool.and_eq_true, dnfAnd,
        List.mem_flatMap, List.mem_map]
      rw [ih₁ true, ih₂ true]
      constructor
      · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun q hq ↦ ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact h₁ q hq
        · exact h₂ q hq
      · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, h⟩
        exact ⟨⟨c₁, hc₁, fun q hq ↦ h q (List.mem_append_left c₂ hq)⟩,
          ⟨c₂, hc₂, fun q hq ↦ h q (List.mem_append_right c₁ hq)⟩⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro pol; cases pol
    · simp only [LinFormula.eval, LinFormula.toDNF, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_false_iff, dnfAnd, List.mem_flatMap, List.mem_map]
      rw [ih₁ false, ih₂ false]
      constructor
      · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun q hq ↦ ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact h₁ q hq
        · exact h₂ q hq
      · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, h⟩
        exact ⟨⟨c₁, hc₁, fun q hq ↦ h q (List.mem_append_left c₂ hq)⟩,
          ⟨c₂, hc₂, fun q hq ↦ h q (List.mem_append_right c₁ hq)⟩⟩
    · simp only [LinFormula.eval, LinFormula.toDNF, ↓reduceIte, Bool.or_eq_true, List.mem_append]
      rw [ih₁ true, ih₂ true]
      constructor
      · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
        · exact ⟨c, Or.inl hc, h⟩
        · exact ⟨c, Or.inr hc, h⟩
      · rintro ⟨c, hc | hc, h⟩
        · exact Or.inl ⟨c, hc, h⟩
        · exact Or.inr ⟨c, hc, h⟩

private def maxAbsFin {k : ℕ} (f : Fin k → ℤ) : ℕ :=
  (List.finRange k).foldl (fun acc j ↦ max acc (f j).natAbs) 0

private lemma le_maxAbsFin {k : ℕ} (f : Fin k → ℤ) (j : Fin k) :
    |f j| ≤ (maxAbsFin f : ℤ) := by
  unfold maxAbsFin
  have hfold : ∀ (l : List (Fin k)) (init : ℕ),
      init ≤ l.foldl (fun acc i ↦ max acc (f i).natAbs) init ∧
      ∀ i ∈ l, (f i).natAbs ≤ l.foldl (fun acc i ↦ max acc (f i).natAbs) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (f a).natAbs)
      refine ⟨(le_max_left _ _).trans h1, fun i hi ↦ ?_⟩
      rcases List.mem_cons.mp hi with rfl | ht
      · exact (le_max_right _ _).trans h1
      · exact h2 i ht
  have hmem : j ∈ List.finRange k := List.mem_finRange j
  have hnat := (hfold (List.finRange k) 0).2 j hmem
  have habs : |f j| = ((f j).natAbs : ℤ) := Int.abs_eq_natAbs (f j)
  omega

private def conjBound {n : ℕ} (c : List (LinIneq n)) : ℕ :=
  c.foldl (fun acc q ↦ max acc (max (maxAbsFin q.coeffs) q.rhs.natAbs)) 0

private lemma le_conjBound {n : ℕ} (c : List (LinIneq n)) :
    ∀ q ∈ c, (∀ j : Fin n, |q.coeffs j| ≤ (conjBound c : ℤ)) ∧ |q.rhs| ≤ (conjBound c : ℤ) := by
  unfold conjBound
  have hfold : ∀ (l : List (LinIneq n)) (init : ℕ),
      init ≤ l.foldl (fun acc q ↦ max acc (max (maxAbsFin q.coeffs) q.rhs.natAbs)) init ∧
      ∀ q ∈ l,
        max (maxAbsFin q.coeffs) q.rhs.natAbs ≤
          l.foldl (fun acc q ↦ max acc (max (maxAbsFin q.coeffs) q.rhs.natAbs)) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (max (maxAbsFin a.coeffs) a.rhs.natAbs))
      refine ⟨(le_max_left _ _).trans h1, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | ht
      · exact (le_max_right _ _).trans h1
      · exact h2 q ht
  intro q hq
  have hle := (hfold c 0).2 q hq
  have h1 : maxAbsFin q.coeffs ≤ _ := (le_max_left _ _).trans hle
  have h2 : q.rhs.natAbs ≤ _ := (le_max_right _ _).trans hle
  constructor
  · intro j
    have hj := le_maxAbsFin q.coeffs j
    omega
  · have habs : |q.rhs| = (q.rhs.natAbs : ℤ) := Int.abs_eq_natAbs q.rhs
    omega

private lemma exists_conj_iff_bounded {n : ℕ} (c : List (LinIneq n)) :
    let B := conjBound c
    let M := Matrix.nonnegIntSolutionBound c.length (2 * n + c.length) (B + 1)
    (∃ x : Fin n → ℤ, evalConj x c) ↔
      ∃ u : Fin n → Fin (2 * M + 1), evalConj (fun j ↦ (u j : ℤ) - (M : ℤ)) c := by
  dsimp only
  set B := conjBound c
  set M := Matrix.nonnegIntSolutionBound c.length (2 * n + c.length) (B + 1)
  constructor
  · rintro ⟨x₀, hx₀⟩
    let A : Matrix (Fin c.length) (Fin n) ℤ := fun i j ↦ (c.get i).coeffs j
    let b : Fin c.length → ℤ := fun i ↦ (c.get i).rhs
    have hA : ∀ i j, |A i j| ≤ (B : ℤ) := fun i j ↦
      (le_conjBound c (c.get i) (List.get_mem c i)).1 j
    have hb : ∀ i, |b i| ≤ (B : ℤ) := fun i ↦
      (le_conjBound c (c.get i) (List.get_mem c i)).2
    have hAx₀ : Matrix.mulVec A x₀ ≤ b := by
      intro i
      have hi := hx₀ (c.get i) (List.get_mem c i)
      unfold LinIneq.eval at hi
      exact of_decide_eq_true hi
    obtain ⟨x, hAx, hxb⟩ := Matrix.exists_int_mulVec_le_abs_le hA hb hAx₀
    have hcard_m : Fintype.card (Fin c.length) = c.length := Fintype.card_fin _
    have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin _
    rw [hcard_m, hcard_n] at hxb
    let u : Fin n → Fin (2 * M + 1) := fun j ↦
      ⟨(x j + (M : ℤ)).toNat, by have := abs_le.mp (hxb j); omega⟩
    have hfun : (fun j : Fin n ↦ ((u j : ℤ) - (M : ℤ))) = x := by
      funext j
      have := abs_le.mp (hxb j)
      dsimp only [u]
      omega
    refine ⟨u, ?_⟩
    rw [hfun]
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    exact decide_eq_true (hAx i)
  · rintro ⟨u, hu⟩
    exact ⟨fun j ↦ (u j : ℤ) - (M : ℤ), hu⟩

private def decidableEvalConj {n : ℕ} (x : Fin n → ℤ) (c : List (LinIneq n)) :
    Decidable (evalConj x c) := by
  unfold evalConj
  exact List.decidableBAll (fun q ↦ q.eval x = true) c

private def decidableExistsConj {n : ℕ} (c : List (LinIneq n)) :
    Decidable (∃ x : Fin n → ℤ, evalConj x c) :=
  let B := conjBound c
  let M := Matrix.nonnegIntSolutionBound c.length (2 * n + c.length) (B + 1)
  let _ : DecidablePred (fun u : Fin n → Fin (2 * M + 1) ↦
      evalConj (fun j ↦ (u j : ℤ) - (M : ℤ)) c) :=
    fun u ↦ decidableEvalConj (fun j ↦ (u j : ℤ) - (M : ℤ)) c
  decidable_of_iff (∃ u : Fin n → Fin (2 * M + 1), evalConj (fun j ↦ (u j : ℤ) - (M : ℤ)) c)
    (exists_conj_iff_bounded c).symm

private def decidableLinSat {n : ℕ} (φ : LinFormula n) :
    Decidable (∃ x : Fin n → ℤ, φ.eval x = true) :=
  let _ : DecidablePred (fun c : List (LinIneq n) ↦ ∃ x : Fin n → ℤ, evalConj x c) :=
    fun c ↦ decidableExistsConj c
  decidable_of_iff (∃ c ∈ φ.toDNF true, ∃ x : Fin n → ℤ, evalConj x c) (by
    constructor
    · rintro ⟨c, hc, x, hx⟩
      exact ⟨x, (eval_toDNF_iff x φ true).mpr ⟨c, hc, hx⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨c, hc, hcx⟩ := (eval_toDNF_iff x φ true).mp hx
      exact ⟨c, hc, x, hcx⟩)

/-! ## Elimination of `ediv`, `emod`, and `ite` into Pure Linear Formulas -/

private structure ElimTermRes (n : ℕ) where
  numVars : ℕ
  le_numVars : n ≤ numVars
  expr : AffineExpr numVars
  side : LinFormula numVars

private structure ElimFormRes (n : ℕ) where
  numVars : ℕ
  le_numVars : n ≤ numVars
  form : LinFormula numVars
  side : LinFormula numVars

private def embedRight (n m₁ m₂ : ℕ) (h₁ : n ≤ m₁) (i : Fin m₂) : Fin (m₁ + (m₂ - n)) :=
  if hi : i.val < n then
    ⟨i.val, Nat.lt_of_lt_of_le hi (h₁.trans (Nat.le_add_right m₁ (m₂ - n)))⟩
  else
    ⟨m₁ + (i.val - n), by omega⟩

private def combineAssign {n m₁ m₂ : ℕ} (y₁ : Fin m₁ → ℤ) (y₂ : Fin m₂ → ℤ) :
    Fin (m₁ + (m₂ - n)) → ℤ :=
  fun j ↦
    if hj : j.val < m₁ then y₁ ⟨j.val, hj⟩
    else y₂ ⟨n + (j.val - m₁), by omega⟩

private lemma combineAssign_castLE {n m₁ m₂ : ℕ} (y₁ : Fin m₁ → ℤ) (y₂ : Fin m₂ → ℤ)
    (i : Fin m₁) :
    combineAssign (n := n) y₁ y₂ (i.castLE (Nat.le_add_right m₁ (m₂ - n))) = y₁ i := by
  unfold combineAssign
  simp [i.isLt]

private lemma combineAssign_embedRight {n m₁ m₂ : ℕ} (h₁ : n ≤ m₁) (h₂ : n ≤ m₂)
    (x : Fin n → ℤ) (y₁ : Fin m₁ → ℤ) (y₂ : Fin m₂ → ℤ)
    (hy₁ : ∀ i : Fin n, y₁ (i.castLE h₁) = x i)
    (hy₂ : ∀ i : Fin n, y₂ (i.castLE h₂) = x i) (i : Fin m₂) :
    combineAssign (n := n) y₁ y₂ (embedRight n m₁ m₂ h₁ i) = y₂ i := by
  unfold combineAssign embedRight
  split_ifs with hi hj hk
  · have h1 := hy₁ ⟨i.val, hi⟩
    have h2 := hy₂ ⟨i.val, hi⟩
    simpa [Fin.castLE] using h1.trans h2.symm
  · dsimp only at hj; omega
  · dsimp only at hk; omega
  · congr 1
    ext
    dsimp only
    omega

private def extendOne {m : ℕ} (y : Fin m → ℤ) (v : ℤ) : Fin (m + 1) → ℤ :=
  fun j ↦ if hj : j.val < m then y ⟨j.val, hj⟩ else v

private def extendTwo {m : ℕ} (y : Fin m → ℤ) (q r : ℤ) : Fin (m + 2) → ℤ :=
  fun j ↦
    if hj : j.val < m then y ⟨j.val, hj⟩
    else if j.val = m then q
    else r

private def linEq {n : ℕ} (a b : AffineExpr n) : LinFormula n :=
  .and (.ineq (LinIneq.ofLe a b)) (.ineq (LinIneq.ofLe b a))

private lemma eval_linEq {n : ℕ} (x : Fin n → ℤ) (a b : AffineExpr n) :
    (linEq a b).eval x = decide (a.eval x = b.eval x) := by
  simp only [linEq, LinFormula.eval, LinIneq.eval_ofLe]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private def linLt {n : ℕ} (a b : AffineExpr n) : LinFormula n :=
  .ineq (LinIneq.ofLe (a.add (AffineExpr.ofConst 1)) b)

private lemma eval_linLt {n : ℕ} (x : Fin n → ℤ) (a b : AffineExpr n) :
    (linLt a b).eval x = decide (a.eval x < b.eval x) := by
  unfold linLt LinFormula.eval
  rw [LinIneq.eval_ofLe, AffineExpr.eval_add, AffineExpr.eval_ofConst]
  simp only [decide_eq_decide]
  omega

private def mergeTerm2 {n : ℕ} (r₁ r₂ : ElimTermRes n)
    (comb : ∀ m, AffineExpr m → AffineExpr m → AffineExpr m) : ElimTermRes n :=
  let m := r₁.numVars + (r₂.numVars - n)
  let f₁ : Fin r₁.numVars → Fin m := Fin.castLE (Nat.le_add_right _ _)
  let f₂ : Fin r₂.numVars → Fin m := embedRight n r₁.numVars r₂.numVars r₁.le_numVars
  ⟨m, r₁.le_numVars.trans (Nat.le_add_right _ _),
    comb m (r₁.expr.reindex f₁) (r₂.expr.reindex f₂),
    .and (r₁.side.reindex f₁) (r₂.side.reindex f₂)⟩

private def mergeForm2 {n : ℕ} (r₁ r₂ : ElimFormRes n)
    (comb : ∀ m, LinFormula m → LinFormula m → LinFormula m) : ElimFormRes n :=
  let m := r₁.numVars + (r₂.numVars - n)
  let f₁ : Fin r₁.numVars → Fin m := Fin.castLE (Nat.le_add_right _ _)
  let f₂ : Fin r₂.numVars → Fin m := embedRight n r₁.numVars r₂.numVars r₁.le_numVars
  ⟨m, r₁.le_numVars.trans (Nat.le_add_right _ _),
    comb m (r₁.form.reindex f₁) (r₂.form.reindex f₂),
    .and (r₁.side.reindex f₁) (r₂.side.reindex f₂)⟩

private def mergeTermCmp {n : ℕ} (r₁ r₂ : ElimTermRes n)
    (comb : ∀ m, AffineExpr m → AffineExpr m → LinFormula m) : ElimFormRes n :=
  let m := r₁.numVars + (r₂.numVars - n)
  let f₁ : Fin r₁.numVars → Fin m := Fin.castLE (Nat.le_add_right _ _)
  let f₂ : Fin r₂.numVars → Fin m := embedRight n r₁.numVars r₂.numVars r₁.le_numVars
  ⟨m, r₁.le_numVars.trans (Nat.le_add_right _ _),
    comb m (r₁.expr.reindex f₁) (r₂.expr.reindex f₂),
    .and (r₁.side.reindex f₁) (r₂.side.reindex f₂)⟩

private def elimDivMod {n : ℕ} (r : ElimTermRes n) (d : ℕ+) (isMod : Bool) : ElimTermRes n :=
  let m := r.numVars
  let f : Fin m → Fin (m + 2) := Fin.castLE (by omega)
  let q : AffineExpr (m + 2) := AffineExpr.var ⟨m, by omega⟩
  let rem : AffineExpr (m + 2) := AffineExpr.var ⟨m + 1, by omega⟩
  let a' := r.expr.reindex f
  let cEq := linEq a' ((q.smul (d : ℤ)).add rem)
  let cLo := LinFormula.ineq (LinIneq.ofLe (AffineExpr.ofConst 0) rem)
  let cHi := linLt rem (AffineExpr.ofConst (d : ℤ))
  ⟨m + 2, by have := r.le_numVars; omega, if isMod then rem else q,
    .and (r.side.reindex f) (.and cEq (.and cLo cHi))⟩

private def elimIte {n : ℕ} (rf : ElimFormRes n) (r₁ r₂ : ElimTermRes n) : ElimTermRes n :=
  let m12 := r₁.numVars + (r₂.numVars - n)
  let f₁₂ : Fin r₁.numVars → Fin m12 := Fin.castLE (Nat.le_add_right _ _)
  let f₂₂ : Fin r₂.numVars → Fin m12 := embedRight n r₁.numVars r₂.numVars r₁.le_numVars
  let mAll := rf.numVars + (m12 - n)
  let gf : Fin rf.numVars → Fin mAll := Fin.castLE (Nat.le_add_right _ _)
  let g12 : Fin m12 → Fin mAll := embedRight n rf.numVars m12 rf.le_numVars
  let lift1 : Fin mAll → Fin (mAll + 1) := Fin.castLE (Nat.le_succ _)
  let v : AffineExpr (mAll + 1) := AffineExpr.var ⟨mAll, Nat.lt_succ_self _⟩
  let lf := (rf.form.reindex gf).reindex lift1
  let a₁ := ((r₁.expr.reindex f₁₂).reindex g12).reindex lift1
  let a₂ := ((r₂.expr.reindex f₂₂).reindex g12).reindex lift1
  let sideBase :=
    LinFormula.and ((rf.side.reindex gf).reindex lift1)
      (.and (((r₁.side.reindex f₁₂).reindex g12).reindex lift1)
        (((r₂.side.reindex f₂₂).reindex g12).reindex lift1))
  let sideIte := LinFormula.or (.and lf (linEq v a₁)) (.and (.not lf) (linEq v a₂))
  ⟨mAll + 1, by have := rf.le_numVars; omega, v, .and sideBase sideIte⟩

mutual

private def elimTerm {n : ℕ} : LIATerm (Fin n) Empty → ElimTermRes n
  | .var i => ⟨n, le_rfl, AffineExpr.var i, .tt⟩
  | .const c => ⟨n, le_rfl, AffineExpr.ofConst c, .tt⟩
  | .add t₁ t₂ => mergeTerm2 (elimTerm t₁) (elimTerm t₂) (fun _ ↦ AffineExpr.add)
  | .sub t₁ t₂ => mergeTerm2 (elimTerm t₁) (elimTerm t₂) (fun _ ↦ AffineExpr.sub)
  | .neg t =>
      let r := elimTerm t
      ⟨r.numVars, r.le_numVars, r.expr.neg, r.side⟩
  | .smul c t =>
      let r := elimTerm t
      ⟨r.numVars, r.le_numVars, r.expr.smul c, r.side⟩
  | .ediv t d => elimDivMod (elimTerm t) d false
  | .emod t d => elimDivMod (elimTerm t) d true
  | .ite φ t₁ t₂ => elimIte (elimFormula φ) (elimTerm t₁) (elimTerm t₂)

private def elimFormula {n : ℕ} : LIAFormula (Fin n) Empty → ElimFormRes n
  | .tt => ⟨n, le_rfl, .tt, .tt⟩
  | .ff => ⟨n, le_rfl, .ff, .tt⟩
  | .bvar b => nomatch b
  | .not φ =>
      let r := elimFormula φ
      ⟨r.numVars, r.le_numVars, .not r.form, r.side⟩
  | .and φ₁ φ₂ => mergeForm2 (elimFormula φ₁) (elimFormula φ₂) (fun _ ↦ LinFormula.and)
  | .or φ₁ φ₂ => mergeForm2 (elimFormula φ₁) (elimFormula φ₂) (fun _ ↦ LinFormula.or)
  | .imp φ₁ φ₂ => mergeForm2 (elimFormula φ₁) (elimFormula φ₂) (fun _ a b ↦ .or (.not a) b)
  | .biff φ₁ φ₂ =>
      mergeForm2 (elimFormula φ₁) (elimFormula φ₂)
        (fun _ a b ↦ .or (.and a b) (.and (.not a) (.not b)))
  | .le t₁ t₂ => mergeTermCmp (elimTerm t₁) (elimTerm t₂) (fun _ a b ↦ .ineq (LinIneq.ofLe a b))
  | .lt t₁ t₂ => mergeTermCmp (elimTerm t₁) (elimTerm t₂) (fun _ a b ↦ linLt a b)
  | .eq t₁ t₂ => mergeTermCmp (elimTerm t₁) (elimTerm t₂) (fun _ a b ↦ linEq a b)

end

private def emptyBoolEnv : Empty → Bool := fun e ↦ nomatch e

private def TermElimSpec {n : ℕ} (t : LIATerm (Fin n) Empty) (r : ElimTermRes n) : Prop :=
  (∀ y : Fin r.numVars → ℤ, r.side.eval y = true →
      r.expr.eval y = evalTerm ⟨y ∘ Fin.castLE r.le_numVars, emptyBoolEnv⟩ t) ∧
  (∀ x : Fin n → ℤ, ∃ y : Fin r.numVars → ℤ,
      (∀ i : Fin n, y (i.castLE r.le_numVars) = x i) ∧ r.side.eval y = true)

private def FormElimSpec {n : ℕ} (φ : LIAFormula (Fin n) Empty) (r : ElimFormRes n) : Prop :=
  (∀ y : Fin r.numVars → ℤ, r.side.eval y = true →
      r.form.eval y = evalFormula ⟨y ∘ Fin.castLE r.le_numVars, emptyBoolEnv⟩ φ) ∧
  (∀ x : Fin n → ℤ, ∃ y : Fin r.numVars → ℤ,
      (∀ i : Fin n, y (i.castLE r.le_numVars) = x i) ∧ r.side.eval y = true)

private lemma embedRight_comp_castLE {n m₁ m₂ : ℕ} (h₁ : n ≤ m₁) (h₂ : n ≤ m₂) (i : Fin n) :
    embedRight n m₁ m₂ h₁ (i.castLE h₂) = i.castLE (h₁.trans (Nat.le_add_right m₁ (m₂ - n))) := by
  ext
  simp [embedRight, i.isLt]

private lemma castLE_comp_castLE {n m₁ m₂ : ℕ} (h₁ : n ≤ m₁) (h₂ : m₁ ≤ m₂) (i : Fin n) :
    (i.castLE h₁).castLE h₂ = i.castLE (h₁.trans h₂) := rfl

private lemma merge_comp_right {n m₁ m₂ : ℕ} (h₁ : n ≤ m₁) (h₂ : n ≤ m₂)
    (y : Fin (m₁ + (m₂ - n)) → ℤ) :
    (y ∘ embedRight n m₁ m₂ h₁) ∘ Fin.castLE h₂ =
      y ∘ Fin.castLE (h₁.trans (Nat.le_add_right m₁ (m₂ - n))) := by
  funext i
  exact congrArg y (embedRight_comp_castLE h₁ h₂ i)

private lemma merge_side_exists {n m₁ m₂ : ℕ} (h₁ : n ≤ m₁) (h₂ : n ≤ m₂)
    {s₁ : LinFormula m₁} {s₂ : LinFormula m₂} {x : Fin n → ℤ}
    (hex₁ : ∃ y₁ : Fin m₁ → ℤ, (∀ i : Fin n, y₁ (i.castLE h₁) = x i) ∧ s₁.eval y₁ = true)
    (hex₂ : ∃ y₂ : Fin m₂ → ℤ, (∀ i : Fin n, y₂ (i.castLE h₂) = x i) ∧ s₂.eval y₂ = true) :
    ∃ y : Fin (m₁ + (m₂ - n)) → ℤ,
      (∀ i : Fin n, y (i.castLE (h₁.trans (Nat.le_add_right m₁ (m₂ - n)))) = x i) ∧
      (LinFormula.and (s₁.reindex (Fin.castLE (Nat.le_add_right m₁ (m₂ - n))))
        (s₂.reindex (embedRight n m₁ m₂ h₁))).eval y = true := by
  obtain ⟨y₁, hy₁, hs₁⟩ := hex₁
  obtain ⟨y₂, hy₂, hs₂⟩ := hex₂
  refine ⟨combineAssign (n := n) y₁ y₂, ?_, ?_⟩
  · intro i
    simpa [castLE_comp_castLE, hy₁ i] using combineAssign_castLE (n := n) y₁ y₂ (i.castLE h₁)
  · simp only [LinFormula.eval, Bool.and_eq_true, LinFormula.eval_reindex]
    exact ⟨by rw [show combineAssign (n := n) y₁ y₂ ∘
        Fin.castLE (Nat.le_add_right m₁ (m₂ - n)) = y₁ from
        funext (combineAssign_castLE (n := n) y₁ y₂)]; exact hs₁,
      by rw [show combineAssign (n := n) y₁ y₂ ∘ embedRight n m₁ m₂ h₁ = y₂ from
        funext (combineAssign_embedRight h₁ h₂ x y₁ y₂ hy₁ hy₂)]; exact hs₂⟩

private lemma merge_eval_pair {α β γ : Type*} {n m₁ m₂ : ℕ} (h₁ : n ≤ m₁) (h₂ : n ≤ m₂)
    {s₁ : LinFormula m₁} {s₂ : LinFormula m₂}
    {f₁ : (Fin m₁ → ℤ) → α} {f₂ : (Fin m₂ → ℤ) → β}
    {g₁ : (Fin n → ℤ) → α} {g₂ : (Fin n → ℤ) → β} (op : α → β → γ)
    (he₁ : ∀ y, s₁.eval y = true → f₁ y = g₁ (y ∘ Fin.castLE h₁))
    (he₂ : ∀ y, s₂.eval y = true → f₂ y = g₂ (y ∘ Fin.castLE h₂))
    {y : Fin (m₁ + (m₂ - n)) → ℤ}
    (hside : (LinFormula.and (s₁.reindex (Fin.castLE (Nat.le_add_right m₁ (m₂ - n))))
      (s₂.reindex (embedRight n m₁ m₂ h₁))).eval y = true) :
    op (f₁ (y ∘ Fin.castLE (Nat.le_add_right m₁ (m₂ - n))))
      (f₂ (y ∘ embedRight n m₁ m₂ h₁)) =
    op (g₁ (y ∘ Fin.castLE (h₁.trans (Nat.le_add_right m₁ (m₂ - n)))))
      (g₂ (y ∘ Fin.castLE (h₁.trans (Nat.le_add_right m₁ (m₂ - n))))) := by
  simp only [LinFormula.eval, Bool.and_eq_true, LinFormula.eval_reindex] at hside
  rw [he₁ _ hside.1, he₂ _ hside.2, merge_comp_right h₁ h₂ y]
  rfl

private lemma mergeTerm2_spec {n : ℕ} {t₁ t₂ : LIATerm (Fin n) Empty}
    {r₁ r₂ : ElimTermRes n} (h₁ : TermElimSpec t₁ r₁) (h₂ : TermElimSpec t₂ r₂)
    (comb : ∀ m, AffineExpr m → AffineExpr m → AffineExpr m)
    (op : ℤ → ℤ → ℤ)
    (hcomb : ∀ m (y : Fin m → ℤ) a b, (comb m a b).eval y = op (a.eval y) (b.eval y))
    (t : LIATerm (Fin n) Empty)
    (heval : ∀ σ, evalTerm σ t = op (evalTerm σ t₁) (evalTerm σ t₂)) :
    TermElimSpec t (mergeTerm2 r₁ r₂ comb) := by
  unfold mergeTerm2 TermElimSpec
  refine ⟨fun y hside ↦ ?_, fun x ↦ merge_side_exists r₁.le_numVars r₂.le_numVars (h₁.2 x) (h₂.2 x)⟩
  rw [hcomb, AffineExpr.eval_reindex, AffineExpr.eval_reindex, heval]
  exact merge_eval_pair r₁.le_numVars r₂.le_numVars
    (g₁ := fun x ↦ evalTerm ⟨x, emptyBoolEnv⟩ t₁)
    (g₂ := fun x ↦ evalTerm ⟨x, emptyBoolEnv⟩ t₂) op h₁.1 h₂.1 hside

private lemma mergeForm2_spec {n : ℕ} {φ₁ φ₂ : LIAFormula (Fin n) Empty}
    {r₁ r₂ : ElimFormRes n} (h₁ : FormElimSpec φ₁ r₁) (h₂ : FormElimSpec φ₂ r₂)
    (comb : ∀ m, LinFormula m → LinFormula m → LinFormula m)
    (op : Bool → Bool → Bool)
    (hcomb : ∀ m (y : Fin m → ℤ) a b, (comb m a b).eval y = op (a.eval y) (b.eval y))
    (φ : LIAFormula (Fin n) Empty)
    (heval : ∀ σ, evalFormula σ φ = op (evalFormula σ φ₁) (evalFormula σ φ₂)) :
    FormElimSpec φ (mergeForm2 r₁ r₂ comb) := by
  unfold mergeForm2 FormElimSpec
  refine ⟨fun y hside ↦ ?_, fun x ↦ merge_side_exists r₁.le_numVars r₂.le_numVars (h₁.2 x) (h₂.2 x)⟩
  rw [hcomb, LinFormula.eval_reindex, LinFormula.eval_reindex, heval]
  exact merge_eval_pair r₁.le_numVars r₂.le_numVars
    (g₁ := fun x ↦ evalFormula ⟨x, emptyBoolEnv⟩ φ₁)
    (g₂ := fun x ↦ evalFormula ⟨x, emptyBoolEnv⟩ φ₂) op h₁.1 h₂.1 hside

private lemma mergeTermCmp_spec {n : ℕ} {t₁ t₂ : LIATerm (Fin n) Empty}
    {r₁ r₂ : ElimTermRes n} (h₁ : TermElimSpec t₁ r₁) (h₂ : TermElimSpec t₂ r₂)
    (comb : ∀ m, AffineExpr m → AffineExpr m → LinFormula m)
    (op : ℤ → ℤ → Bool)
    (hcomb : ∀ m (y : Fin m → ℤ) a b, (comb m a b).eval y = op (a.eval y) (b.eval y))
    (φ : LIAFormula (Fin n) Empty)
    (heval : ∀ σ, evalFormula σ φ = op (evalTerm σ t₁) (evalTerm σ t₂)) :
    FormElimSpec φ (mergeTermCmp r₁ r₂ comb) := by
  unfold mergeTermCmp FormElimSpec
  refine ⟨fun y hside ↦ ?_, fun x ↦ merge_side_exists r₁.le_numVars r₂.le_numVars (h₁.2 x) (h₂.2 x)⟩
  rw [hcomb, AffineExpr.eval_reindex, AffineExpr.eval_reindex, heval]
  exact merge_eval_pair r₁.le_numVars r₂.le_numVars
    (g₁ := fun x ↦ evalTerm ⟨x, emptyBoolEnv⟩ t₁)
    (g₂ := fun x ↦ evalTerm ⟨x, emptyBoolEnv⟩ t₂) op h₁.1 h₂.1 hside

private lemma ediv_emod_spec {n : ℕ} (t : LIATerm (Fin n) Empty) (d : ℕ+)
    {r : ElimTermRes n} (ih : TermElimSpec t r) :
    TermElimSpec (.ediv t d) (elimDivMod r d false) ∧
    TermElimSpec (.emod t d) (elimDivMod r d true) := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr d.pos
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hside_ext : ∀ (isMod : Bool) (x : Fin n → ℤ),
      ∃ y : Fin (r.numVars + 2) → ℤ,
        (∀ i : Fin n, y (i.castLE (by have := r.le_numVars; omega)) = x i) ∧
        (elimDivMod r d isMod).side.eval y = true := by
    intro isMod x
    obtain ⟨y₀, hy₀, hs₀⟩ := ih.2 x
    set v := r.expr.eval y₀
    refine ⟨extendTwo y₀ (v / (d : ℤ)) (v % (d : ℤ)), ?_, ?_⟩
    · intro i
      unfold extendTwo
      have hi : i.val < r.numVars := lt_of_lt_of_le i.isLt r.le_numVars
      simpa [hi, Fin.castLE] using hy₀ i
    · unfold elimDivMod
      dsimp only
      simp only [LinFormula.eval, Bool.and_eq_true, LinFormula.eval_reindex, eval_linEq,
        LinIneq.eval_ofLe, eval_linLt, AffineExpr.eval_reindex, AffineExpr.eval_add,
        AffineExpr.eval_smul, AffineExpr.eval_var, AffineExpr.eval_ofConst, decide_eq_true_eq]
      have hcomp : extendTwo y₀ (v / (d : ℤ)) (v % (d : ℤ)) ∘
          Fin.castLE (show r.numVars ≤ r.numVars + 2 by omega) = y₀ := by
        funext j
        unfold extendTwo
        dsimp only [Function.comp_apply, Fin.castLE]
        exact dite_eq_left j.isLt
      rw [hcomp]
      have hq : extendTwo y₀ (v / (d : ℤ)) (v % (d : ℤ)) ⟨r.numVars, by omega⟩ = v / (d : ℤ) := by
        unfold extendTwo; simp
      have hrem : extendTwo y₀ (v / (d : ℤ)) (v % (d : ℤ)) ⟨r.numVars + 1, by omega⟩ =
          v % (d : ℤ) := by
        unfold extendTwo; simp
      rw [hq, hrem]
      refine ⟨hs₀, ?_, Int.emod_nonneg v hd_ne, Int.emod_lt_of_pos v hd_pos⟩
      exact (Int.mul_ediv_add_emod v (d : ℤ)).symm
  have hside_sound : ∀ (isMod : Bool) (y : Fin (r.numVars + 2) → ℤ),
      (elimDivMod r d isMod).side.eval y = true →
      y ⟨r.numVars, by omega⟩ =
        evalTerm ⟨y ∘ Fin.castLE (by have := r.le_numVars; omega), emptyBoolEnv⟩ t / (d : ℤ) ∧
      y ⟨r.numVars + 1, by omega⟩ =
        evalTerm ⟨y ∘ Fin.castLE (by have := r.le_numVars; omega), emptyBoolEnv⟩ t % (d : ℤ) := by
    intro isMod y hside
    unfold elimDivMod at hside
    dsimp only at hside
    simp only [LinFormula.eval, Bool.and_eq_true, LinFormula.eval_reindex, eval_linEq,
      LinIneq.eval_ofLe, eval_linLt, AffineExpr.eval_reindex, AffineExpr.eval_add,
      AffineExpr.eval_smul, AffineExpr.eval_var, AffineExpr.eval_ofConst,
      decide_eq_true_eq] at hside
    obtain ⟨hs, heq, hlo, hhi⟩ := hside
    have heval := ih.1 (y ∘ Fin.castLE (show r.numVars ≤ r.numVars + 2 by omega)) hs
    have hcomp : (y ∘ Fin.castLE (show r.numVars ≤ r.numVars + 2 by omega)) ∘
        Fin.castLE r.le_numVars =
        y ∘ Fin.castLE (by have := r.le_numVars; omega) := rfl
    rw [hcomp] at heval
    rw [heval] at heq
    have hq_eq : y ⟨r.numVars, by omega⟩ =
        evalTerm ⟨y ∘ Fin.castLE (by have := r.le_numVars; omega), emptyBoolEnv⟩ t / (d : ℤ) := by
      rw [heq, Int.mul_add_ediv_left _ _ hd_ne, Int.ediv_eq_zero_of_lt hlo hhi, add_zero]
    have hr_eq : y ⟨r.numVars + 1, by omega⟩ =
        evalTerm ⟨y ∘ Fin.castLE (by have := r.le_numVars; omega), emptyBoolEnv⟩ t % (d : ℤ) := by
      rw [heq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hlo hhi]
    exact ⟨hq_eq, hr_eq⟩
  constructor
  · unfold TermElimSpec elimDivMod
    dsimp only
    refine ⟨fun y hside ↦ ?_, hside_ext false⟩
    simp only [Bool.false_eq_true, ↓reduceIte, AffineExpr.eval_var, evalTerm]
    exact (hside_sound false y hside).1
  · unfold TermElimSpec elimDivMod
    dsimp only
    refine ⟨fun y hside ↦ ?_, hside_ext true⟩
    simp only [↓reduceIte, AffineExpr.eval_var, evalTerm]
    exact (hside_sound true y hside).2

private lemma ite_spec {n : ℕ} (φ : LIAFormula (Fin n) Empty) (t₁ t₂ : LIATerm (Fin n) Empty)
    {rf : ElimFormRes n} {r₁ r₂ : ElimTermRes n}
    (ihf : FormElimSpec φ rf) (ih₁ : TermElimSpec t₁ r₁) (ih₂ : TermElimSpec t₂ r₂) :
    TermElimSpec (.ite φ t₁ t₂) (elimIte rf r₁ r₂) := by
  unfold TermElimSpec elimIte
  dsimp only
  set m12 := r₁.numVars + (r₂.numVars - n)
  set f₁₂ : Fin r₁.numVars → Fin m12 := Fin.castLE (Nat.le_add_right _ _)
  set f₂₂ : Fin r₂.numVars → Fin m12 := embedRight n r₁.numVars r₂.numVars r₁.le_numVars
  set h12 : n ≤ m12 := r₁.le_numVars.trans (Nat.le_add_right _ _)
  set mAll := rf.numVars + (m12 - n)
  set gf : Fin rf.numVars → Fin mAll := Fin.castLE (Nat.le_add_right _ _)
  set g12 : Fin m12 → Fin mAll := embedRight n rf.numVars m12 rf.le_numVars
  set lift1 : Fin mAll → Fin (mAll + 1) := Fin.castLE (Nat.le_succ _)
  set hAll : n ≤ mAll + 1 := by have := rf.le_numVars; omega
  constructor
  · intro y hside
    simp only [LinFormula.eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      LinFormula.eval_reindex, eval_linEq, AffineExpr.eval_reindex, AffineExpr.eval_var,
      decide_eq_true_eq] at hside
    obtain ⟨⟨hsf, hs₁, hs₂⟩, hbranch⟩ := hside
    have hf_ev := ihf.1 (y ∘ lift1 ∘ gf) hsf
    have h1_ev := ih₁.1 (y ∘ lift1 ∘ g12 ∘ f₁₂) hs₁
    have h2_ev := ih₂.1 (y ∘ lift1 ∘ g12 ∘ f₂₂) hs₂
    have hc_f : (y ∘ lift1 ∘ gf) ∘ Fin.castLE rf.le_numVars = y ∘ Fin.castLE hAll := rfl
    have hc_1 : (y ∘ lift1 ∘ g12 ∘ f₁₂) ∘ Fin.castLE r₁.le_numVars = y ∘ Fin.castLE hAll := by
      funext i
      change y (lift1 (embedRight n rf.numVars m12 rf.le_numVars
        (Fin.castLE (Nat.le_add_right _ _) (i.castLE r₁.le_numVars)))) = y (i.castLE hAll)
      have hstep : Fin.castLE (Nat.le_add_right r₁.numVars (r₂.numVars - n))
          (i.castLE r₁.le_numVars) = i.castLE h12 := rfl
      rw [hstep, embedRight_comp_castLE rf.le_numVars h12 i]
      rfl
    have hc_2 : (y ∘ lift1 ∘ g12 ∘ f₂₂) ∘ Fin.castLE r₂.le_numVars = y ∘ Fin.castLE hAll := by
      funext i
      change y (lift1 (embedRight n rf.numVars m12 rf.le_numVars
        (embedRight n r₁.numVars r₂.numVars r₁.le_numVars (i.castLE r₂.le_numVars)))) =
        y (i.castLE hAll)
      rw [embedRight_comp_castLE r₁.le_numVars r₂.le_numVars i,
        embedRight_comp_castLE rf.le_numVars h12 i]
      rfl
    rw [hc_f] at hf_ev
    rw [hc_1] at h1_ev
    rw [hc_2] at h2_ev
    rw [AffineExpr.eval_var]
    simp only [evalTerm]
    rw [← hf_ev, ← h1_ev, ← h2_ev]
    rcases hbranch with ⟨ht, heq⟩ | ⟨hff, heq⟩
    · simp only [Function.comp_def] at ht heq ⊢
      rw [ht]
      exact heq
    · simp only [Function.comp_def] at hff heq ⊢
      rw [hff]
      exact heq
  · intro x
    obtain ⟨yf, hyf, hsf⟩ := ihf.2 x
    obtain ⟨y₁, hy₁, hs₁⟩ := ih₁.2 x
    obtain ⟨y₂, hy₂, hs₂⟩ := ih₂.2 x
    set y12 : Fin m12 → ℤ := combineAssign (n := n) y₁ y₂
    have hy12 : ∀ i : Fin n, y12 (i.castLE h12) = x i := by
      intro i
      have := combineAssign_castLE (n := n) y₁ y₂ (i.castLE r₁.le_numVars)
      simpa [y12, castLE_comp_castLE, hy₁ i] using this
    set yAll : Fin mAll → ℤ := combineAssign (n := n) yf y12
    have hyAll : ∀ i : Fin n, yAll (i.castLE (rf.le_numVars.trans (Nat.le_add_right _ _))) =
      x i := by
      intro i
      have := combineAssign_castLE (n := n) yf y12 (i.castLE rf.le_numVars)
      simpa [yAll, castLE_comp_castLE, hyf i] using this
    set v := if rf.form.eval yf then r₁.expr.eval y₁ else r₂.expr.eval y₂
    refine ⟨extendOne yAll v, ?_, ?_⟩
    · intro i
      unfold extendOne
      have hi : i.val < mAll :=
        lt_of_lt_of_le i.isLt (rf.le_numVars.trans (Nat.le_add_right _ _))
      dsimp only [Fin.castLE]
      rw [dite_eq_left hi]
      exact hyAll i
    · simp only [LinFormula.eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        LinFormula.eval_reindex, eval_linEq, AffineExpr.eval_reindex, AffineExpr.eval_var,
        decide_eq_true_eq]
      have hlift : extendOne yAll v ∘ lift1 = yAll := by
        funext j; unfold extendOne lift1; dsimp only [Function.comp_apply, Fin.castLE]
        exact dite_eq_left j.isLt
      have hgf : yAll ∘ gf = yf := funext (combineAssign_castLE (n := n) yf y12)
      have hg12 : yAll ∘ g12 = y12 :=
        funext (combineAssign_embedRight rf.le_numVars h12 x yf y12 hyf hy12)
      have hf1 : y12 ∘ f₁₂ = y₁ := funext (combineAssign_castLE (n := n) y₁ y₂)
      have hf2 : y12 ∘ f₂₂ = y₂ :=
        funext (combineAssign_embedRight r₁.le_numVars r₂.le_numVars x y₁ y₂ hy₁ hy₂)
      have hv_at : extendOne yAll v ⟨mAll, Nat.lt_succ_self _⟩ = v := by
        unfold extendOne; simp
      have hcomp_f : (extendOne yAll v ∘ lift1) ∘ gf = yf := by rw [hlift, hgf]
      have hcomp_1 : ((extendOne yAll v ∘ lift1) ∘ g12) ∘ f₁₂ = y₁ := by
        rw [hlift, hg12, hf1]
      have hcomp_2 : ((extendOne yAll v ∘ lift1) ∘ g12) ∘ f₂₂ = y₂ := by
        rw [hlift, hg12, hf2]
      rw [hcomp_f, hcomp_1, hcomp_2, hv_at]
      refine ⟨⟨hsf, hs₁, hs₂⟩, ?_⟩
      cases hval : rf.form.eval yf
      · exact Or.inr ⟨rfl, by simp [v, hval]⟩
      · exact Or.inl ⟨rfl, by simp [v, hval]⟩

mutual

private lemma elimTerm_spec {n : ℕ} (t : LIATerm (Fin n) Empty) :
    TermElimSpec t (elimTerm t) := by
  cases t with
  | var i =>
    exact ⟨fun y _ ↦ AffineExpr.eval_var y i, fun x ↦ ⟨x, fun _ ↦ rfl, rfl⟩⟩
  | const c =>
    exact ⟨fun y _ ↦ AffineExpr.eval_ofConst y c, fun x ↦ ⟨x, fun _ ↦ rfl, rfl⟩⟩
  | add t₁ t₂ =>
    exact mergeTerm2_spec (elimTerm_spec t₁) (elimTerm_spec t₂)
      (fun _ ↦ AffineExpr.add) (· + ·) (fun _ ↦ AffineExpr.eval_add) _ (fun _ ↦ rfl)
  | sub t₁ t₂ =>
    exact mergeTerm2_spec (elimTerm_spec t₁) (elimTerm_spec t₂)
      (fun _ ↦ AffineExpr.sub) (· - ·) (fun _ ↦ AffineExpr.eval_sub) _ (fun _ ↦ rfl)
  | neg t =>
    have ih := elimTerm_spec t
    unfold TermElimSpec
    simp only [elimTerm, evalTerm]
    exact ⟨fun y hs ↦ by
      rw [AffineExpr.eval_neg]
      exact congrArg (-·) (ih.1 y hs), ih.2⟩
  | smul c t =>
    have ih := elimTerm_spec t
    unfold TermElimSpec
    simp only [elimTerm, evalTerm]
    exact ⟨fun y hs ↦ by
      rw [AffineExpr.eval_smul]
      exact congrArg (c * ·) (ih.1 y hs), ih.2⟩
  | ediv t d =>
    exact (ediv_emod_spec t d (elimTerm_spec t)).1
  | emod t d =>
    exact (ediv_emod_spec t d (elimTerm_spec t)).2
  | ite φ t₁ t₂ =>
    exact ite_spec φ t₁ t₂ (elimFormula_spec φ) (elimTerm_spec t₁) (elimTerm_spec t₂)

private lemma elimFormula_spec {n : ℕ} (φ : LIAFormula (Fin n) Empty) :
    FormElimSpec φ (elimFormula φ) := by
  cases φ with
  | tt => exact ⟨fun _ _ ↦ rfl, fun x ↦ ⟨x, fun _ ↦ rfl, rfl⟩⟩
  | ff => exact ⟨fun _ _ ↦ rfl, fun x ↦ ⟨x, fun _ ↦ rfl, rfl⟩⟩
  | bvar b => exact nomatch b
  | not φ =>
    have ih := elimFormula_spec φ
    exact ⟨fun y hs ↦ by
      simp only [elimFormula, LinFormula.eval, evalFormula]
      exact congrArg (!·) (ih.1 y hs), ih.2⟩
  | and φ₁ φ₂ =>
    exact mergeForm2_spec (elimFormula_spec φ₁) (elimFormula_spec φ₂)
      (fun _ ↦ LinFormula.and) (· && ·) (fun _ _ _ _ ↦ rfl) _ (fun _ ↦ rfl)
  | or φ₁ φ₂ =>
    exact mergeForm2_spec (elimFormula_spec φ₁) (elimFormula_spec φ₂)
      (fun _ ↦ LinFormula.or) (· || ·) (fun _ _ _ _ ↦ rfl) _ (fun _ ↦ rfl)
  | imp φ₁ φ₂ =>
    exact mergeForm2_spec (elimFormula_spec φ₁) (elimFormula_spec φ₂)
      (fun _ a b ↦ .or (.not a) b) (fun a b ↦ !a || b) (fun _ _ _ _ ↦ rfl) _ (fun _ ↦ rfl)
  | biff φ₁ φ₂ =>
    exact mergeForm2_spec (elimFormula_spec φ₁) (elimFormula_spec φ₂)
      (fun _ a b ↦ .or (.and a b) (.and (.not a) (.not b)))
      (fun a b ↦ a == b)
      (fun _ y a b ↦ by
        simp only [LinFormula.eval]
        cases a.eval y <;> cases b.eval y <;> rfl) _ (fun _ ↦ rfl)
  | le t₁ t₂ =>
    exact mergeTermCmp_spec (elimTerm_spec t₁) (elimTerm_spec t₂)
      (fun _ a b ↦ .ineq (LinIneq.ofLe a b)) (fun a b ↦ decide (a ≤ b))
      (fun _ y a b ↦ LinIneq.eval_ofLe y a b) _ (fun _ ↦ rfl)
  | lt t₁ t₂ =>
    exact mergeTermCmp_spec (elimTerm_spec t₁) (elimTerm_spec t₂)
      (fun _ a b ↦ linLt a b) (fun a b ↦ decide (a < b))
      (fun _ y a b ↦ eval_linLt y a b) _ (fun _ ↦ rfl)
  | eq t₁ t₂ =>
    exact mergeTermCmp_spec (elimTerm_spec t₁) (elimTerm_spec t₂)
      (fun _ a b ↦ linEq a b) (fun a b ↦ decide (a = b))
      (fun _ y a b ↦ eval_linEq y a b) _ (fun _ ↦ rfl)

end

private lemma sat_finEmpty_iff {n : ℕ} (φ : LIAFormula (Fin n) Empty) :
    LIASatisfiable φ ↔
      ∃ y : Fin (elimFormula φ).numVars → ℤ,
        (LinFormula.and (elimFormula φ).side (elimFormula φ).form).eval y = true := by
  have hspec := elimFormula_spec φ
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨y, hy, hs⟩ := hspec.2 σ.intVal
    refine ⟨y, ?_⟩
    simp only [LinFormula.eval, Bool.and_eq_true]
    refine ⟨hs, ?_⟩
    rw [hspec.1 y hs]
    have henv : (⟨y ∘ Fin.castLE (elimFormula φ).le_numVars, emptyBoolEnv⟩ : LIAEnv (Fin n) Empty) =
        σ := by
      ext i
      · exact hy i
      · exact nomatch i
    rw [henv]
    exact hσ
  · rintro ⟨y, hy⟩
    simp only [LinFormula.eval, Bool.and_eq_true] at hy
    refine ⟨⟨y ∘ Fin.castLE (elimFormula φ).le_numVars, emptyBoolEnv⟩, ?_⟩
    rw [← hspec.1 y hy.1]
    exact hy.2

/-! ## Boolean Substitution and Variable Collection for Arbitrary `V, B` -/

mutual

private def substBoolTerm {V B : Type*} (β : B → Bool) : LIATerm V B → LIATerm V Empty
  | .var v => .var v
  | .const c => .const c
  | .add t₁ t₂ => .add (substBoolTerm β t₁) (substBoolTerm β t₂)
  | .sub t₁ t₂ => .sub (substBoolTerm β t₁) (substBoolTerm β t₂)
  | .neg t => .neg (substBoolTerm β t)
  | .smul c t => .smul c (substBoolTerm β t)
  | .ediv t d => .ediv (substBoolTerm β t) d
  | .emod t d => .emod (substBoolTerm β t) d
  | .ite f t₁ t₂ => .ite (substBoolFormula β f) (substBoolTerm β t₁) (substBoolTerm β t₂)

private def substBoolFormula {V B : Type*} (β : B → Bool) : LIAFormula V B → LIAFormula V Empty
  | .tt => .tt
  | .ff => .ff
  | .bvar b => if β b then .tt else .ff
  | .not f => .not (substBoolFormula β f)
  | .and f₁ f₂ => .and (substBoolFormula β f₁) (substBoolFormula β f₂)
  | .or f₁ f₂ => .or (substBoolFormula β f₁) (substBoolFormula β f₂)
  | .imp f₁ f₂ => .imp (substBoolFormula β f₁) (substBoolFormula β f₂)
  | .biff f₁ f₂ => .biff (substBoolFormula β f₁) (substBoolFormula β f₂)
  | .le t₁ t₂ => .le (substBoolTerm β t₁) (substBoolTerm β t₂)
  | .lt t₁ t₂ => .lt (substBoolTerm β t₁) (substBoolTerm β t₂)
  | .eq t₁ t₂ => .eq (substBoolTerm β t₁) (substBoolTerm β t₂)

end

mutual

private lemma evalTerm_substBool {V B : Type*} (σ : LIAEnv V B) (t : LIATerm V B) :
    evalTerm ⟨σ.intVal, emptyBoolEnv⟩ (substBoolTerm σ.boolVal t) = evalTerm σ t := by
  cases t with
  | var _ => rfl
  | const _ => rfl
  | add t₁ t₂ => simp [substBoolTerm, evalTerm, evalTerm_substBool]
  | sub t₁ t₂ => simp [substBoolTerm, evalTerm, evalTerm_substBool]
  | neg t => simp [substBoolTerm, evalTerm, evalTerm_substBool]
  | smul c t => simp [substBoolTerm, evalTerm, evalTerm_substBool]
  | ediv t d => simp [substBoolTerm, evalTerm, evalTerm_substBool]
  | emod t d => simp [substBoolTerm, evalTerm, evalTerm_substBool]
  | ite f t₁ t₂ =>
    simp [substBoolTerm, evalTerm, evalFormula_substBool, evalTerm_substBool]

private lemma evalFormula_substBool {V B : Type*} (σ : LIAEnv V B) (f : LIAFormula V B) :
    evalFormula ⟨σ.intVal, emptyBoolEnv⟩ (substBoolFormula σ.boolVal f) = evalFormula σ f := by
  cases f with
  | tt => rfl
  | ff => rfl
  | bvar b => cases h : σ.boolVal b <;> simp [substBoolFormula, evalFormula, h]
  | not f => simp [substBoolFormula, evalFormula, evalFormula_substBool]
  | and f₁ f₂ => simp [substBoolFormula, evalFormula, evalFormula_substBool]
  | or f₁ f₂ => simp [substBoolFormula, evalFormula, evalFormula_substBool]
  | imp f₁ f₂ => simp [substBoolFormula, evalFormula, evalFormula_substBool]
  | biff f₁ f₂ => simp [substBoolFormula, evalFormula, evalFormula_substBool]
  | le t₁ t₂ => simp [substBoolFormula, evalFormula, evalTerm_substBool]
  | lt t₁ t₂ => simp [substBoolFormula, evalFormula, evalTerm_substBool]
  | eq t₁ t₂ => simp [substBoolFormula, evalFormula, evalTerm_substBool]

end

private lemma sat_fin_iff {n k : ℕ} (φ : LIAFormula (Fin n) (Fin k)) :
    LIASatisfiable φ ↔ ∃ β : Fin k → Bool, LIASatisfiable (substBoolFormula β φ) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.boolVal, ⟨σ.intVal, emptyBoolEnv⟩, ?_⟩
    rw [evalFormula_substBool]
    exact hσ
  · rintro ⟨β, ⟨α, bf⟩, hα⟩
    refine ⟨⟨α, β⟩, ?_⟩
    rw [← evalFormula_substBool ⟨α, β⟩ φ]
    have hbf : (⟨α, emptyBoolEnv⟩ : LIAEnv (Fin n) Empty) = ⟨α, bf⟩ := by
      ext i
      · rfl
      · exact nomatch i
    rw [hbf]
    exact hα

private def decidableSatFin {n k : ℕ} (φ : LIAFormula (Fin n) (Fin k)) :
    Decidable (LIASatisfiable φ) :=
  let _ : DecidablePred (fun β : Fin k → Bool ↦ LIASatisfiable (substBoolFormula β φ)) :=
    fun β ↦
      let _ : Decidable (∃ y : Fin (elimFormula (substBoolFormula β φ)).numVars → ℤ,
          (LinFormula.and (elimFormula (substBoolFormula β φ)).side
            (elimFormula (substBoolFormula β φ)).form).eval y = true) :=
        decidableLinSat _
      decidable_of_iff _ (sat_finEmpty_iff (substBoolFormula β φ)).symm
  decidable_of_iff (∃ β : Fin k → Bool, LIASatisfiable (substBoolFormula β φ))
    (sat_fin_iff φ).symm

mutual

private def intVarsTerm {V B : Type*} : LIATerm V B → List V
  | .var v => [v]
  | .const _ => []
  | .add t₁ t₂ => intVarsTerm t₁ ++ intVarsTerm t₂
  | .sub t₁ t₂ => intVarsTerm t₁ ++ intVarsTerm t₂
  | .neg t => intVarsTerm t
  | .smul _ t => intVarsTerm t
  | .ediv t _ => intVarsTerm t
  | .emod t _ => intVarsTerm t
  | .ite f t₁ t₂ => intVarsFormula f ++ intVarsTerm t₁ ++ intVarsTerm t₂

private def intVarsFormula {V B : Type*} : LIAFormula V B → List V
  | .tt => []
  | .ff => []
  | .bvar _ => []
  | .not f => intVarsFormula f
  | .and f₁ f₂ => intVarsFormula f₁ ++ intVarsFormula f₂
  | .or f₁ f₂ => intVarsFormula f₁ ++ intVarsFormula f₂
  | .imp f₁ f₂ => intVarsFormula f₁ ++ intVarsFormula f₂
  | .biff f₁ f₂ => intVarsFormula f₁ ++ intVarsFormula f₂
  | .le t₁ t₂ => intVarsTerm t₁ ++ intVarsTerm t₂
  | .lt t₁ t₂ => intVarsTerm t₁ ++ intVarsTerm t₂
  | .eq t₁ t₂ => intVarsTerm t₁ ++ intVarsTerm t₂

end

mutual

private def boolVarsTerm {V B : Type*} : LIATerm V B → List B
  | .var _ => []
  | .const _ => []
  | .add t₁ t₂ => boolVarsTerm t₁ ++ boolVarsTerm t₂
  | .sub t₁ t₂ => boolVarsTerm t₁ ++ boolVarsTerm t₂
  | .neg t => boolVarsTerm t
  | .smul _ t => boolVarsTerm t
  | .ediv t _ => boolVarsTerm t
  | .emod t _ => boolVarsTerm t
  | .ite f t₁ t₂ => boolVarsFormula f ++ boolVarsTerm t₁ ++ boolVarsTerm t₂

private def boolVarsFormula {V B : Type*} : LIAFormula V B → List B
  | .tt => []
  | .ff => []
  | .bvar b => [b]
  | .not f => boolVarsFormula f
  | .and f₁ f₂ => boolVarsFormula f₁ ++ boolVarsFormula f₂
  | .or f₁ f₂ => boolVarsFormula f₁ ++ boolVarsFormula f₂
  | .imp f₁ f₂ => boolVarsFormula f₁ ++ boolVarsFormula f₂
  | .biff f₁ f₂ => boolVarsFormula f₁ ++ boolVarsFormula f₂
  | .le t₁ t₂ => boolVarsTerm t₁ ++ boolVarsTerm t₂
  | .lt t₁ t₂ => boolVarsTerm t₁ ++ boolVarsTerm t₂
  | .eq t₁ t₂ => boolVarsTerm t₁ ++ boolVarsTerm t₂

end

mutual

private def mapVarsTerm {V₁ B₁ V₂ B₂ : Type*} (fv : V₁ → V₂) (fb : B₁ → B₂) :
    LIATerm V₁ B₁ → LIATerm V₂ B₂
  | .var v => .var (fv v)
  | .const c => .const c
  | .add t₁ t₂ => .add (mapVarsTerm fv fb t₁) (mapVarsTerm fv fb t₂)
  | .sub t₁ t₂ => .sub (mapVarsTerm fv fb t₁) (mapVarsTerm fv fb t₂)
  | .neg t => .neg (mapVarsTerm fv fb t)
  | .smul c t => .smul c (mapVarsTerm fv fb t)
  | .ediv t d => .ediv (mapVarsTerm fv fb t) d
  | .emod t d => .emod (mapVarsTerm fv fb t) d
  | .ite f t₁ t₂ => .ite (mapVarsFormula fv fb f) (mapVarsTerm fv fb t₁) (mapVarsTerm fv fb t₂)

private def mapVarsFormula {V₁ B₁ V₂ B₂ : Type*} (fv : V₁ → V₂) (fb : B₁ → B₂) :
    LIAFormula V₁ B₁ → LIAFormula V₂ B₂
  | .tt => .tt
  | .ff => .ff
  | .bvar b => .bvar (fb b)
  | .not f => .not (mapVarsFormula fv fb f)
  | .and f₁ f₂ => .and (mapVarsFormula fv fb f₁) (mapVarsFormula fv fb f₂)
  | .or f₁ f₂ => .or (mapVarsFormula fv fb f₁) (mapVarsFormula fv fb f₂)
  | .imp f₁ f₂ => .imp (mapVarsFormula fv fb f₁) (mapVarsFormula fv fb f₂)
  | .biff f₁ f₂ => .biff (mapVarsFormula fv fb f₁) (mapVarsFormula fv fb f₂)
  | .le t₁ t₂ => .le (mapVarsTerm fv fb t₁) (mapVarsTerm fv fb t₂)
  | .lt t₁ t₂ => .lt (mapVarsTerm fv fb t₁) (mapVarsTerm fv fb t₂)
  | .eq t₁ t₂ => .eq (mapVarsTerm fv fb t₁) (mapVarsTerm fv fb t₂)

end

mutual

private lemma evalTerm_mapVars {V₁ B₁ V₂ B₂ : Type*} (fv : V₁ → V₂) (fb : B₁ → B₂)
    (σ : LIAEnv V₂ B₂) (t : LIATerm V₁ B₁) :
    evalTerm σ (mapVarsTerm fv fb t) = evalTerm ⟨σ.intVal ∘ fv, σ.boolVal ∘ fb⟩ t := by
  cases t with
  | var _ => rfl
  | const _ => rfl
  | add t₁ t₂ => simp [mapVarsTerm, evalTerm, evalTerm_mapVars]
  | sub t₁ t₂ => simp [mapVarsTerm, evalTerm, evalTerm_mapVars]
  | neg t => simp [mapVarsTerm, evalTerm, evalTerm_mapVars]
  | smul c t => simp [mapVarsTerm, evalTerm, evalTerm_mapVars]
  | ediv t d => simp [mapVarsTerm, evalTerm, evalTerm_mapVars]
  | emod t d => simp [mapVarsTerm, evalTerm, evalTerm_mapVars]
  | ite f t₁ t₂ => simp [mapVarsTerm, evalTerm, evalFormula_mapVars, evalTerm_mapVars]

private lemma evalFormula_mapVars {V₁ B₁ V₂ B₂ : Type*} (fv : V₁ → V₂) (fb : B₁ → B₂)
    (σ : LIAEnv V₂ B₂) (f : LIAFormula V₁ B₁) :
    evalFormula σ (mapVarsFormula fv fb f) = evalFormula ⟨σ.intVal ∘ fv, σ.boolVal ∘ fb⟩ f := by
  cases f with
  | tt => rfl
  | ff => rfl
  | bvar _ => rfl
  | not f => simp [mapVarsFormula, evalFormula, evalFormula_mapVars]
  | and f₁ f₂ => simp [mapVarsFormula, evalFormula, evalFormula_mapVars]
  | or f₁ f₂ => simp [mapVarsFormula, evalFormula, evalFormula_mapVars]
  | imp f₁ f₂ => simp [mapVarsFormula, evalFormula, evalFormula_mapVars]
  | biff f₁ f₂ => simp [mapVarsFormula, evalFormula, evalFormula_mapVars]
  | le t₁ t₂ => simp [mapVarsFormula, evalFormula, evalTerm_mapVars]
  | lt t₁ t₂ => simp [mapVarsFormula, evalFormula, evalTerm_mapVars]
  | eq t₁ t₂ => simp [mapVarsFormula, evalFormula, evalTerm_mapVars]

end

mutual

private lemma evalTerm_congr {V B : Type*} {σ₁ σ₂ : LIAEnv V B} (t : LIATerm V B)
    (hv : ∀ v ∈ intVarsTerm t, σ₁.intVal v = σ₂.intVal v)
    (hb : ∀ b ∈ boolVarsTerm t, σ₁.boolVal b = σ₂.boolVal b) :
    evalTerm σ₁ t = evalTerm σ₂ t := by
  cases t with
  | var v => exact hv v (List.mem_singleton_self v)
  | const _ => rfl
  | add t₁ t₂ =>
    simp only [evalTerm, intVarsTerm, boolVarsTerm, List.mem_append] at hv hb ⊢
    rw [evalTerm_congr t₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalTerm_congr t₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]
  | sub t₁ t₂ =>
    simp only [evalTerm, intVarsTerm, boolVarsTerm, List.mem_append] at hv hb ⊢
    rw [evalTerm_congr t₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalTerm_congr t₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]
  | neg t =>
    simp only [evalTerm]
    rw [evalTerm_congr t hv hb]
  | smul c t =>
    simp only [evalTerm]
    rw [evalTerm_congr t hv hb]
  | ediv t d =>
    simp only [evalTerm]
    rw [evalTerm_congr t hv hb]
  | emod t d =>
    simp only [evalTerm]
    rw [evalTerm_congr t hv hb]
  | ite f t₁ t₂ =>
    simp only [evalTerm, intVarsTerm, boolVarsTerm, List.mem_append] at hv hb ⊢
    rw [evalFormula_congr f (fun v h ↦ hv v (Or.inl (Or.inl h)))
        (fun b h ↦ hb b (Or.inl (Or.inl h))),
      evalTerm_congr t₁ (fun v h ↦ hv v (Or.inl (Or.inr h)))
        (fun b h ↦ hb b (Or.inl (Or.inr h))),
      evalTerm_congr t₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]

private lemma evalFormula_congr {V B : Type*} {σ₁ σ₂ : LIAEnv V B} (f : LIAFormula V B)
    (hv : ∀ v ∈ intVarsFormula f, σ₁.intVal v = σ₂.intVal v)
    (hb : ∀ b ∈ boolVarsFormula f, σ₁.boolVal b = σ₂.boolVal b) :
    evalFormula σ₁ f = evalFormula σ₂ f := by
  cases f with
  | tt => rfl
  | ff => rfl
  | bvar b => exact hb b (List.mem_singleton_self b)
  | not f =>
    simp only [evalFormula]
    rw [evalFormula_congr f hv hb]
  | and f₁ f₂ =>
    simp only [evalFormula, intVarsFormula, boolVarsFormula, List.mem_append] at hv hb ⊢
    rw [evalFormula_congr f₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalFormula_congr f₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]
  | or f₁ f₂ =>
    simp only [evalFormula, intVarsFormula, boolVarsFormula, List.mem_append] at hv hb ⊢
    rw [evalFormula_congr f₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalFormula_congr f₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]
  | imp f₁ f₂ =>
    simp only [evalFormula, intVarsFormula, boolVarsFormula, List.mem_append] at hv hb ⊢
    rw [evalFormula_congr f₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalFormula_congr f₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]
  | biff f₁ f₂ =>
    simp only [evalFormula, intVarsFormula, boolVarsFormula, List.mem_append] at hv hb ⊢
    rw [evalFormula_congr f₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalFormula_congr f₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]
  | le t₁ t₂ =>
    simp only [evalFormula, intVarsFormula, boolVarsFormula, List.mem_append] at hv hb ⊢
    rw [evalTerm_congr t₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalTerm_congr t₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]
  | lt t₁ t₂ =>
    simp only [evalFormula, intVarsFormula, boolVarsFormula, List.mem_append] at hv hb ⊢
    rw [evalTerm_congr t₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalTerm_congr t₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]
  | eq t₁ t₂ =>
    simp only [evalFormula, intVarsFormula, boolVarsFormula, List.mem_append] at hv hb ⊢
    rw [evalTerm_congr t₁ (fun v h ↦ hv v (Or.inl h)) (fun b h ↦ hb b (Or.inl h)),
      evalTerm_congr t₂ (fun v h ↦ hv v (Or.inr h)) (fun b h ↦ hb b (Or.inr h))]

end

private def idxOfFin {α : Type*} [DecidableEq α] (l : List α) (x : α) : Fin (l.length + 1) :=
  ⟨l.idxOf x, Nat.lt_succ_of_le (List.idxOf_le_length)⟩

private lemma sat_reindex_iff {V B : Type*} [DecidableEq V] [DecidableEq B] (φ : LIAFormula V B) :
    let vs := (intVarsFormula φ).dedup
    let bs := (boolVarsFormula φ).dedup
    LIASatisfiable φ ↔ LIASatisfiable (mapVarsFormula (idxOfFin vs) (idxOfFin bs) φ) := by
  dsimp only
  set vs := (intVarsFormula φ).dedup
  set bs := (boolVarsFormula φ).dedup
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨fun i ↦ if hi : i.val < vs.length then σ.intVal vs[i.val] else 0,
      fun i ↦ if hi : i.val < bs.length then σ.boolVal bs[i.val] else false⟩, ?_⟩
    rw [evalFormula_mapVars]
    rw [evalFormula_congr (σ₂ := σ) φ]
    · exact hσ
    · intro v hv
      have hmem : v ∈ vs := List.mem_dedup.mpr hv
      have hlt : vs.idxOf v < vs.length := List.idxOf_lt_length_iff.mpr hmem
      simp [idxOfFin, hlt]
    · intro b hb
      have hmem : b ∈ bs := List.mem_dedup.mpr hb
      have hlt : bs.idxOf b < bs.length := List.idxOf_lt_length_iff.mpr hmem
      simp [idxOfFin, hlt]
  · rintro ⟨σ, hσ⟩
    rw [evalFormula_mapVars] at hσ
    exact ⟨⟨σ.intVal ∘ idxOfFin vs, σ.boolVal ∘ idxOfFin bs⟩, hσ⟩

/-- **Computable decidability of `𝒯_LIA`**: satisfiability of any quantifier-free linear integer
arithmetic formula extended with constant Euclidean division/modulo and `ITE` is computably
decidable via DNF reduction and `Matrix.exists_int_mulVec_le_abs_le`. -/
def decidableLIASatisfiable {V B : Type*} [DecidableEq V] [DecidableEq B]
    (φ : LIAFormula V B) : Decidable (LIASatisfiable φ) :=
  let vs := (intVarsFormula φ).dedup
  let bs := (boolVarsFormula φ).dedup
  let _ : Decidable (LIASatisfiable (mapVarsFormula (idxOfFin vs) (idxOfFin bs) φ)) :=
    decidableSatFin _
  decidable_of_iff (LIASatisfiable (mapVarsFormula (idxOfFin vs) (idxOfFin bs) φ))
    (sat_reindex_iff φ).symm

instance instDecidableLIASatisfiable {V B : Type*} [DecidableEq V] [DecidableEq B]
    (φ : LIAFormula V B) : Decidable (LIASatisfiable φ) :=
  decidableLIASatisfiable φ

end Papers.arxiv_2605_25180
