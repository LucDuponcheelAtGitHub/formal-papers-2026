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

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
public import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple
public import CslibFrontier.Logics.FirstOrder.Ordered.Tuple
public import Papers.arxiv_2605_23805.Defs
import CslibFrontier.Computability.Circuit.Boolean.Majority
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Logics.FirstOrder.Ordered.Addition
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
import CslibFrontier.Logics.FirstOrder.Ordered.TupleBit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `FO(≤, BIT)`-Uniform Constant-Depth Circuit Classes (`arXiv:2605.23805`)

This module defines `FO(≤, BIT)`-uniform (= `DLOGTIME`-uniform, by Barrington–Immerman–Straubing)
constant-depth polynomial-size circuit families over the bases `AC⁰`, `AC⁰[n]` (with `MOD_n`
gates), and `TC⁰` (with `MAJ` gates), compiles them explicitly to `Cslib.Circuits.Circuit`
families, proves correspondence with layered uniform DAGs, and establishes composition closure.

## Main definitions

* `emptyOrderedLang`, `IsFODefinable`: first-order definability over `(Fin N, 0, 1, max, ≤, BIT)`.
* `GateBasis`, `UniformGateExpr`, `UniformGateExpr.eval`, `UniformGateExpr.toCircuit`: uniform
  constant-depth circuit expressions and their compilation to `Cslib.Circuits.Circuit`.
* `UniformLayeredCircuit`: layered uniform DAG circuit families (`ArXiv_ICALP.tex:433-467`).
* `InUniformClass`, `InFAC0`, `InFAC0Mod`, `InFACC0`, `InFTC0`: uniform circuit function classes.

## Main results

* `UniformGateExpr.eval_toCircuit`, `UniformGateExpr.depth_toCircuit_le`,
  `UniformGateExpr.size_toCircuit_le`: exact semantics, constant depth, and polynomial size of
  compiled `Cslib.Circuits.Circuit`s.
* `UniformGateExpr.eval_subst`, `UniformGateExpr.eval_widen`, `InUniformClass.comp`: closure of
  `FAC⁰`, `FAC⁰[n]`, and `FTC⁰` under composition.
-/

public section

namespace Papers.arxiv_2605_23805

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open Cslib.Logic.FO.Ordered FirstOrder FirstOrder.Language

/-! ### First-order definability over `(Fin N, 0, 1, max, ≤, BIT)` -/

/-- The canonical ordered numeric language with empty input vocabulary (`0, 1, max, ≤, BIT`). -/
abbrev emptyOrderedLang : FirstOrder.Language :=
  Cslib.Logic.FO.Ordered.language FirstOrder.Language.empty

/-- The unique structure of `FirstOrder.Language.empty` on any type `M`. -/
@[instance_reducible, expose] def emptyLangStruct (M : Type*) :
    FirstOrder.Language.empty.Structure M where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

/-- Realization of a formula `φ : emptyOrderedLang.Formula α` on the canonical structure `Fin N`.
-/
@[expose] def foRealize {α : Type*} (N : ℕ) [Fact (2 ≤ N)] (φ : emptyOrderedLang.Formula α)
    (v : α → Fin N) : Prop :=
  let _ := emptyLangStruct (Fin N)
  φ.Realize v

/-- A family of `r`-ary relations on `Fin N` (`N ≥ 2`) is `FO(≤, BIT)`-definable if a single
`emptyOrderedLang.Formula (Fin r)` defines it uniformly for all `N ≥ 2`. -/
@[expose] def IsFODefinable {r : ℕ} (R : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin r → Fin N) → Prop) :
    Prop :=
  ∃ φ : emptyOrderedLang.Formula (Fin r),
    ∀ (N : ℕ) [Fact (2 ≤ N)] (v : Fin r → Fin N), foRealize N φ v ↔ R N v

/-- The full-tuple interpretation of `emptyOrderedLang` on `Fin (N ^ k)` inside `Fin N`. -/
@[expose] def emptyTupleInterp (k : ℕ) :
    FullTupleInterpretation FirstOrder.Language.empty FirstOrder.Language.empty k where
  rel r := Empty.elim r

/-- Pull back a formula from `Fin (N ^ k)` to `k`-tuples over `Fin N` (`0 < k`). -/
theorem foRealize_pullback {α : Type*} {k : ℕ} (hk : 0 < k)
    (φ : emptyOrderedLang.Formula α) (N : ℕ) [Fact (2 ≤ N)] (v : α → Fin k → Fin N) :
    foRealize N ((emptyTupleInterp k).onFormula φ) (fun p => v p.1 p.2) ↔
      let _ : Fact (2 ≤ N ^ k) := ⟨FullTupleInterpretation.two_le_pow (n := N) hk⟩
      foRealize (N ^ k) φ (fun a => lexEquiv (v a)) := by
  let _ := emptyLangStruct (Fin N)
  have h := (emptyTupleInterp k).realize_onFormula (n := N) hk φ v
  have hstr : (emptyTupleInterp k).inputStructure (n := N) = emptyLangStruct (Fin (N ^ k)) := by
    cases (emptyTupleInterp k).inputStructure (n := N)
    congr <;> funext _ x <;> exact Empty.elim x
  dsimp only [foRealize]
  rw [← hstr]
  exact h

/-- `IsFODefinable` is closed under logical equivalence. -/
theorem IsFODefinable.of_iff {r : ℕ} {R₁ R₂ : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin r → Fin N) → Prop}
    (h : IsFODefinable R₁) (heq : ∀ (N : ℕ) [Fact (2 ≤ N)] (v : Fin r → Fin N), R₁ N v ↔ R₂ N v) :
    IsFODefinable R₂ :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, fun N _ v => (hφ N v).trans (heq N v)⟩

/-- `True` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.top (r : ℕ) : IsFODefinable (r := r) (fun _ _ _ => True) :=
  ⟨⊤, fun N _ _ => by let _ := emptyLangStruct (Fin N); simp [foRealize]⟩

/-- `False` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.bot (r : ℕ) : IsFODefinable (r := r) (fun _ _ _ => False) :=
  ⟨⊥, fun N _ _ => by let _ := emptyLangStruct (Fin N); simp [foRealize]⟩

/-- `IsFODefinable` is closed under negation. -/
theorem IsFODefinable.not {r : ℕ} {R : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin r → Fin N) → Prop}
    (h : IsFODefinable R) : IsFODefinable (fun N _ v => ¬ R N v) :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.not, fun N _ v => by
    let _ := emptyLangStruct (Fin N); simpa [foRealize] using not_congr (hφ N v)⟩

/-- `IsFODefinable` is closed under conjunction. -/
theorem IsFODefinable.and {r : ℕ} {R₁ R₂ : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin r → Fin N) → Prop}
    (h₁ : IsFODefinable R₁) (h₂ : IsFODefinable R₂) :
    IsFODefinable (fun N _ v => R₁ N v ∧ R₂ N v) :=
  let ⟨φ₁, hφ₁⟩ := h₁; let ⟨φ₂, hφ₂⟩ := h₂
  ⟨φ₁ ⊓ φ₂, fun N _ v => by
    let _ := emptyLangStruct (Fin N); simpa [foRealize] using and_congr (hφ₁ N v) (hφ₂ N v)⟩

/-- `IsFODefinable` is closed under disjunction. -/
theorem IsFODefinable.or {r : ℕ} {R₁ R₂ : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin r → Fin N) → Prop}
    (h₁ : IsFODefinable R₁) (h₂ : IsFODefinable R₂) :
    IsFODefinable (fun N _ v => R₁ N v ∨ R₂ N v) :=
  let ⟨φ₁, hφ₁⟩ := h₁; let ⟨φ₂, hφ₂⟩ := h₂
  ⟨φ₁ ⊔ φ₂, fun N _ v => by
    let _ := emptyLangStruct (Fin N); simpa [foRealize] using or_congr (hφ₁ N v) (hφ₂ N v)⟩

/-- `IsFODefinable` is closed under implication. -/
theorem IsFODefinable.imp {r : ℕ} {R₁ R₂ : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin r → Fin N) → Prop}
    (h₁ : IsFODefinable R₁) (h₂ : IsFODefinable R₂) :
    IsFODefinable (fun N _ v => R₁ N v → R₂ N v) :=
  let ⟨φ₁, hφ₁⟩ := h₁; let ⟨φ₂, hφ₂⟩ := h₂
  ⟨φ₁.imp φ₂, fun N _ v => by
    let _ := emptyLangStruct (Fin N); simpa [foRealize] using imp_congr (hφ₁ N v) (hφ₂ N v)⟩

/-- `IsFODefinable` is closed under variable relabeling. -/
theorem IsFODefinable.relabel {r s : ℕ} (f : Fin r → Fin s)
    {R : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin r → Fin N) → Prop} (h : IsFODefinable R) :
    IsFODefinable (fun N _ (v : Fin s → Fin N) => R N (v ∘ f)) :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.relabel f, fun N _ v => by
    let _ := emptyLangStruct (Fin N); rw [foRealize, Formula.realize_relabel]; exact hφ N (v ∘ f)⟩

/-- `IsFODefinable` is closed under universal quantification over `Fin N`. -/
theorem IsFODefinable.forall_fin {r : ℕ}
    {R : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin (r + 1) → Fin N) → Prop} (h : IsFODefinable R) :
    IsFODefinable (fun N _ (v : Fin r → Fin N) => ∀ a : Fin N, R N (Fin.snoc v a)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨(BoundedFormula.relabel (fun i : Fin (r + 1) =>
      Fin.lastCases (Sum.inr (0 : Fin 1)) (fun j => Sum.inl j) i) φ).all, fun N _ v => ?_⟩
  let _ := emptyLangStruct (Fin N)
  simp only [foRealize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_relabel]
  refine forall_congr' fun a => ?_
  have hv : (Sum.elim v (Fin.snoc (default : Fin 0 → Fin N) a ∘ Fin.castAdd 0) ∘
      fun i : Fin (r + 1) => Fin.lastCases (Sum.inr (0 : Fin 1)) (fun j => Sum.inl j) i) =
      Fin.snoc v a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc]
    · simp
  have hnil : (Fin.snoc (default : Fin 0 → Fin N) a ∘ Fin.natAdd (0 + 1)) =
      (default : Fin 0 → Fin N) := Subsingleton.elim _ _
  rw [hv, hnil]
  exact hφ N (Fin.snoc v a)

/-- `IsFODefinable` is closed under existential quantification over `Fin N`. -/
theorem IsFODefinable.exists_fin {r : ℕ}
    {R : ∀ (N : ℕ) [Fact (2 ≤ N)], (Fin (r + 1) → Fin N) → Prop} (h : IsFODefinable R) :
    IsFODefinable (fun N _ (v : Fin r → Fin N) => ∃ a : Fin N, R N (Fin.snoc v a)) :=
  (h.not.forall_fin.not).of_iff (fun _ _ _ => not_forall_not)

/-- Equality `v i = v j` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.eq {r : ℕ} (i j : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => v i = v j) :=
  ⟨(Term.var i : emptyOrderedLang.Term (Fin r)).equal (Term.var j), fun N _ v => by
    let _ := emptyLangStruct (Fin N)
    simp [foRealize]⟩

/-- Weak order `v i ≤ v j` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.le {r : ℕ} (i j : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => v i ≤ v j) :=
  ⟨Cslib.Logic.FO.Ordered.le FirstOrder.Language.empty (Term.var i) (Term.var j), fun N _ v => by
    let _ := emptyLangStruct (Fin N)
    simp [foRealize, realize_le]⟩

/-- Strict order `v i < v j` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.lt {r : ℕ} (i j : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => v i < v j) :=
  ((IsFODefinable.le i j).and (IsFODefinable.eq i j).not).of_iff
    (fun _ _ _ => lt_iff_le_and_ne.symm)

/-- Binary digit `testBit` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.bit {r : ℕ} (i j : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => (v i).val.testBit (v j).val = true) :=
  ⟨Cslib.Logic.FO.Ordered.bit FirstOrder.Language.empty (Term.var i) (Term.var j), fun N _ v => by
    let _ := emptyLangStruct (Fin N); simp [foRealize, realize_bit]⟩

/-- Exact addition `(v i).val + (v j).val = (v k).val` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.add {r : ℕ} (i j k : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => (v i).val + (v j).val = (v k).val) :=
  ⟨(addition FirstOrder.Language.empty).relabel ![i, j, k], fun N _ v => by
    let _ := emptyLangStruct (Fin N); rw [foRealize, Formula.realize_relabel, realize_addition]
    simp⟩

/-- Exact multiplication `(v i).val * (v j).val = (v k).val` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.mul {r : ℕ} (i j k : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => (v i).val * (v j).val = (v k).val) :=
  ⟨(multiplication FirstOrder.Language.empty).relabel ![i, j, k], fun N _ v => by
    let _ := emptyLangStruct (Fin N)
    rw [foRealize, Formula.realize_relabel, realize_multiplication]; simp⟩

/-- Fixed numeral `(v i).val = c` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.natEq {r : ℕ} (c : ℕ) (i : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => (v i).val = c) :=
  ⟨Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty c (Term.var i), fun N _ v => by
    let _ := emptyLangStruct (Fin N); simp [foRealize, realize_natEq]⟩

/-- Fixed upper bound `(v i).val < c` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.ltNat {r : ℕ} (c : ℕ) (i : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => (v i).val < c) :=
  ⟨Cslib.Logic.FO.Ordered.ltNat FirstOrder.Language.empty c (Term.var i), fun N _ v => by
    let _ := emptyLangStruct (Fin N); simp [foRealize, realize_ltNat]⟩

/-- Constant-divisor quotient `(v j).val = (v i).val / d` (`0 < d`) is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.divNat {r d : ℕ} (hd : 0 < d) (i j : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => (v j).val = (v i).val / d) :=
  ⟨divNatEq FirstOrder.Language.empty d (Term.var i) (Term.var j), fun N _ v => by
    let _ := emptyLangStruct (Fin N); simp [foRealize, realize_divNatEq hd]⟩

/-- Constant-divisor remainder `(v j).val = (v i).val % d` (`0 < d`) is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.modNat {r d : ℕ} (hd : 0 < d) (i j : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => (v j).val = (v i).val % d) :=
  ⟨modNatEq FirstOrder.Language.empty d (Term.var i) (Term.var j), fun N _ v => by
    let _ := emptyLangStruct (Fin N); simp [foRealize, realize_modNatEq hd]⟩

/-- Power of two `(v i).val = 2 ^ (v j).val` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.powerOfTwo {r : ℕ} (i j : Fin r) :
    IsFODefinable (fun _ _ (v : Fin r → Fin _) => (v i).val = 2 ^ (v j).val) :=
  ⟨Cslib.Logic.FO.Ordered.powerOfTwo FirstOrder.Language.empty (Term.var i) (Term.var j),
    fun N _ v => by let _ := emptyLangStruct (Fin N); simp [foRealize, realize_powerOfTwo]⟩

/-- Maximum element `(v i).val = N - 1` is `FO(≤, BIT)`-definable. -/
theorem IsFODefinable.isMax {r : ℕ} (i : Fin r) :
    IsFODefinable (fun N _ (v : Fin r → Fin N) => (v i).val = N - 1) :=
  ⟨Term.var (Sum.inl i) =' Cslib.Logic.FO.Ordered.max FirstOrder.Language.empty, fun N _ v => by
    let _ := emptyLangStruct (Fin N)
    simp [foRealize, Formula.Realize, BoundedFormula.realize_bdEqual, ← Fin.val_inj,
      realize_max_val]⟩

/-- Pulling back an `FO(≤, BIT)`-definable relation from `Fin (N ^ k)` to `k`-tuples on `Fin N`
(`0 < k`). -/
theorem IsFODefinable.pullbackPow {r k : ℕ} (hk : 0 < k)
    {R : ∀ (M : ℕ) [Fact (2 ≤ M)], (Fin r → Fin M) → Prop} (h : IsFODefinable R) :
    IsFODefinable (r := r * k) (fun N _ v =>
      let _ : Fact (2 ≤ N ^ k) := ⟨FullTupleInterpretation.two_le_pow (n := N) hk⟩
      R (N ^ k) (fun i => lexEquiv (fun j => v (finProdFinEquiv (i, j))))) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨((emptyTupleInterp k).onFormula φ).relabel finProdFinEquiv, fun N _ v => ?_⟩
  let _ := emptyLangStruct (Fin N)
  let _ : Fact (2 ≤ N ^ k) := ⟨FullTupleInterpretation.two_le_pow (n := N) hk⟩
  rw [foRealize, Formula.realize_relabel]
  have hp := foRealize_pullback hk φ N (fun i j => v (finProdFinEquiv (i, j)))
  exact hp.trans (hφ (N ^ k) _)

/-! ### Gate bases and uniform constant-depth circuit expressions -/

/-- The three Boolean unbounded fan-in circuit bases studied in `arXiv:2605.23805`. -/
inductive GateBasis where
  /-- Unbounded fan-in `¬, ∧, ∨` (`AC⁰`). -/
  | ac0
  /-- Unbounded fan-in `¬, ∧, ∨, MOD_n` (`AC⁰[n]`). -/
  | ac0Mod (n : ℕ)
  /-- Unbounded fan-in `¬, ∧, ∨, MAJ` (`TC⁰`). -/
  | tc0
  deriving DecidableEq

/-- The `Cslib.Circuits.Signature` of a `GateBasis`. -/
abbrev GateBasis.sig : GateBasis → Cslib.Circuits.Signature
  | .ac0 => Unbounded.signature
  | .ac0Mod _ => Unbounded.extSignature
  | .tc0 => Unbounded.extSignature

/-- The `Cslib.Circuits.Interpretation` of a `GateBasis` over `Bool`. -/
@[expose] def GateBasis.interp : (B : GateBasis) → Cslib.Circuits.Interpretation B.sig Bool
  | .ac0 => Unbounded.interpretation
  | .ac0Mod n => Unbounded.extInterpretation (modGate n)
  | .tc0 => Unbounded.extInterpretation majority

/-- Canonical embedding of the `AC⁰` unbounded fan-in signature into any `GateBasis.sig`. -/
@[expose] def GateBasis.toSigHom : (B : GateBasis) → Unbounded.signature.Hom B.sig
  | .ac0 => Signature.Hom.id _
  | .ac0Mod _ => Unbounded.toExt
  | .tc0 => Unbounded.toExt

/-- The embedding `B.toSigHom` preserves Boolean semantics. -/
instance GateBasis.instPreservesToSigHom (B : GateBasis) :
    B.toSigHom.Preserves Unbounded.interpretation B.interp := by
  cases B with
  | ac0 => exact ⟨fun _ _ => rfl⟩
  | ac0Mod n => exact Unbounded.preserves_toExt (modGate n)
  | tc0 => exact Unbounded.preserves_toExt majority

/-- An `FO(≤, BIT)`-uniform constant-depth Boolean circuit expression over basis `B` taking `p`
input bit-vectors of length `N` and producing `N ^ r` output bits indexed by `Fin r → Fin N`. -/
inductive UniformGateExpr (B : GateBasis) (p : ℕ) : ℕ → Type where
  /-- Read input bit `u 0` of the `j`-th input word. -/
  | input (j : Fin p) : UniformGateExpr B p 1
  /-- Position-dependent `FO(≤, BIT)` constant gate (wiring/structure predicate). -/
  | foConst {r : ℕ} (φ : emptyOrderedLang.Formula (Fin r)) : UniformGateExpr B p r
  /-- Pointwise negation layer. -/
  | not {r : ℕ} (e : UniformGateExpr B p r) : UniformGateExpr B p r
  /-- Pointwise binary disjunction of two subcircuits on the same output grid. -/
  | or2 {r : ℕ} (e₁ e₂ : UniformGateExpr B p r) : UniformGateExpr B p r
  /-- Unbounded fan-in conjunction over one `Fin N` coordinate. -/
  | and {r : ℕ} (e : UniformGateExpr B p (r + 1)) : UniformGateExpr B p r
  /-- Unbounded fan-in disjunction over one `Fin N` coordinate. -/
  | or {r : ℕ} (e : UniformGateExpr B p (r + 1)) : UniformGateExpr B p r
  /-- Unbounded fan-in `MOD_n` gate over `k` coordinates (`N ^ k` fan-in). -/
  | modN {n r k : ℕ} (hB : B = .ac0Mod n) (e : UniformGateExpr B p (r + k)) :
      UniformGateExpr B p r
  /-- Unbounded fan-in `MAJ` gate over `k` coordinates (`N ^ k` fan-in). -/
  | maj {r k : ℕ} (hB : B = .tc0) (e : UniformGateExpr B p (r + k)) :
      UniformGateExpr B p r
  /-- Free wire relabeling/duplication/projection of output coordinates. -/
  | relabel {r s : ℕ} (f : Fin r → Fin s) (e : UniformGateExpr B p r) :
      UniformGateExpr B p s

/-- Boolean evaluation of a `UniformGateExpr` on `p` input words of length `N ≥ 2`. -/
@[expose] noncomputable def UniformGateExpr.eval {B : GateBasis} {p : ℕ} :
    {r : ℕ} → UniformGateExpr B p r → (N : ℕ) → [Fact (2 ≤ N)] →
      (Fin p → Fin N → Bool) → (Fin r → Fin N) → Bool
  | _, .input j, _, _, x, u => x j (u 0)
  | _, .foConst φ, N, _, _, u => by
    classical
    exact decide (foRealize N φ u)
  | _, .not e, N, _, x, u => !e.eval N x u
  | _, .or2 e₁ e₂, N, _, x, u => e₁.eval N x u || e₂.eval N x u
  | _, .and e, N, _, x, u => decide (∀ a : Fin N, e.eval N x (Fin.snoc u a) = true)
  | _, .or e, N, _, x, u => decide (∃ a : Fin N, e.eval N x (Fin.snoc u a) = true)
  | _, .modN (n := n) (k := k) _ e, N, _, x, u =>
    modGate n (N ^ k) (fun idx => e.eval N x (Fin.append u (lexEquiv.symm idx)))
  | _, .maj (k := k) _ e, N, _, x, u =>
    majority (N ^ k) (fun idx => e.eval N x (Fin.append u (lexEquiv.symm idx)))
  | _, .relabel f e, N, _, x, u => e.eval N x (u ∘ f)

/-- Constant depth bound of a `UniformGateExpr`. -/
@[expose] def UniformGateExpr.exprDepth {B : GateBasis} {p : ℕ} :
    {r : ℕ} → UniformGateExpr B p r → ℕ
  | _, .input _ => 0
  | _, .foConst _ => 1
  | _, .not e => e.exprDepth + 1
  | _, .or2 e₁ e₂ => max e₁.exprDepth e₂.exprDepth + 1
  | _, .and e => e.exprDepth + 1
  | _, .or e => e.exprDepth + 1
  | _, .modN _ e => e.exprDepth + 1
  | _, .maj _ e => e.exprDepth + 1
  | _, .relabel _ e => e.exprDepth

/-- Constant size coefficient of a `UniformGateExpr`. -/
@[expose] def UniformGateExpr.gateConst {B : GateBasis} {p : ℕ} :
    {r : ℕ} → UniformGateExpr B p r → ℕ
  | _, .input _ => 0
  | _, .foConst _ => 1
  | _, .not e => e.gateConst + 1
  | _, .or2 e₁ e₂ => e₁.gateConst + e₂.gateConst + 1
  | _, .and e => e.gateConst + 1
  | _, .or e => e.gateConst + 1
  | _, .modN _ e => e.gateConst + 1
  | _, .maj _ e => e.gateConst + 1
  | _, .relabel _ e => e.gateConst

/-- Maximum tuple width (polynomial size degree) of a `UniformGateExpr`. -/
@[expose] def UniformGateExpr.maxWidth {B : GateBasis} {p : ℕ} :
    {r : ℕ} → UniformGateExpr B p r → ℕ
  | _, .input _ => 1
  | r, .foConst _ => r
  | r, .not e => max r e.maxWidth
  | r, .or2 e₁ e₂ => max r (max e₁.maxWidth e₂.maxWidth)
  | r, .and e => max r e.maxWidth
  | r, .or e => max r e.maxWidth
  | r, .modN _ e => max r e.maxWidth
  | r, .maj _ e => max r e.maxWidth
  | _, .relabel _ e => e.maxWidth

/-- Compile a `UniformGateExpr B p r` at input width `N ≥ 2` into an explicit
`Cslib.Circuits.Circuit B.sig (p * N) (N ^ r)`. -/
@[expose] noncomputable def UniformGateExpr.toCircuit {B : GateBasis} {p : ℕ} :
    {r : ℕ} → UniformGateExpr B p r → (N : ℕ) → [Fact (2 ≤ N)] →
      Circuit B.sig (p * N) (N ^ r)
  | _, .input j, N, _ =>
    Circuit.wiring B.sig (fun idx : Fin (N ^ 1) => finProdFinEquiv (j, lexEquiv.symm idx 0))
  | r, .foConst φ, N, _ =>
    Circuit.pi fun idx : Fin (N ^ r) => by
      classical
      exact constCircuit B.toSigHom (decide (foRealize N φ (lexEquiv.symm idx)))
  | r, .not e, N, _ =>
    (Circuit.pi fun idx : Fin (N ^ r) =>
      notCircuit B.toSigHom (Circuit.wiring B.sig fun _ => idx)).comp (e.toCircuit N)
  | r, .or2 e₁ e₂, N, _ =>
    (Circuit.pi fun idx : Fin (N ^ r) =>
      (Circuit.oneGate (σ := Unbounded.signature) (.or 2)
        ![Fin.castAdd (N ^ r) idx, Fin.natAdd (N ^ r) idx]).mapOp B.toSigHom).comp
      ((e₁.toCircuit N).append (e₂.toCircuit N))
  | r, .and e, N, _ =>
    (Circuit.pi fun idx : Fin (N ^ r) =>
      (Circuit.oneGate (σ := Unbounded.signature) (.and N)
        (fun a : Fin N => lexEquiv (Fin.snoc (lexEquiv.symm idx) a))).mapOp B.toSigHom).comp
      (e.toCircuit N)
  | r, .or e, N, _ =>
    (Circuit.pi fun idx : Fin (N ^ r) =>
      (Circuit.oneGate (σ := Unbounded.signature) (.or N)
        (fun a : Fin N => lexEquiv (Fin.snoc (lexEquiv.symm idx) a))).mapOp B.toSigHom).comp
      (e.toCircuit N)
  | r, .modN (k := k) hB e, N, _ =>
    let layer : Circuit Unbounded.extSignature (N ^ (r + k)) (N ^ r) :=
      Circuit.pi fun idx : Fin (N ^ r) =>
        Circuit.oneGate (σ := Unbounded.extSignature) (.gate (N ^ k))
          (fun a : Fin (N ^ k) => lexEquiv (Fin.append (lexEquiv.symm idx) (lexEquiv.symm a)))
    (hB ▸ layer : Circuit B.sig (N ^ (r + k)) (N ^ r)).comp (e.toCircuit N)
  | r, .maj (k := k) hB e, N, _ =>
    let layer : Circuit Unbounded.extSignature (N ^ (r + k)) (N ^ r) :=
      Circuit.pi fun idx : Fin (N ^ r) =>
        Circuit.oneGate (σ := Unbounded.extSignature) (.gate (N ^ k))
          (fun a : Fin (N ^ k) => lexEquiv (Fin.append (lexEquiv.symm idx) (lexEquiv.symm a)))
    (hB ▸ layer : Circuit B.sig (N ^ (r + k)) (N ^ r)).comp (e.toCircuit N)
  | _, .relabel f e, N, _ =>
    (e.toCircuit N).comapOutputs (fun idx => lexEquiv (lexEquiv.symm idx ∘ f))

/-- Compiled `Cslib.Circuits.Circuit` evaluation agrees exactly with `UniformGateExpr.eval`. -/
theorem UniformGateExpr.eval_toCircuit {p : ℕ} :
    ∀ {B : GateBasis} {r : ℕ} (e : UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)]
      (x : Fin (p * N) → Bool) (idx : Fin (N ^ r)),
      (e.toCircuit N).eval B.interp x idx =
        e.eval N (fun j b => x (finProdFinEquiv (j, b))) (lexEquiv.symm idx)
  | _, _, .input j, N, _, x, idx => by simp [toCircuit, eval]
  | _, _, .foConst φ, N, _, x, idx => by simp [toCircuit, eval]
  | _, _, .not e, N, _, x, idx => by
    simp [toCircuit, eval, e.eval_toCircuit N x]
  | _, _, .or2 e₁ e₂, N, _, x, idx => by
    simp only [toCircuit, eval, Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_append,
      Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_oneGate,
      interpretation_or]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.or_eq_true, Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_left, Fin.append_right,
      e₁.eval_toCircuit N x, e₂.eval_toCircuit N x]
  | _, _, .and e, N, _, x, idx => by
    simp only [toCircuit, eval, Circuit.eval_comp, Circuit.eval_pi,
      Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_oneGate,
      interpretation_and]
    congr 1
    exact propext (forall_congr' fun a => by rw [e.eval_toCircuit N x, Equiv.symm_apply_apply])
  | _, _, .or e, N, _, x, idx => by
    simp only [toCircuit, eval, Circuit.eval_comp, Circuit.eval_pi,
      Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_oneGate,
      interpretation_or]
    congr 1
    exact propext (exists_congr fun a => by rw [e.eval_toCircuit N x, Equiv.symm_apply_apply])
  | _, _, .modN rfl e, N, _, x, idx => by
    simp only [toCircuit, eval, Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_oneGate,
      GateBasis.interp, extInterpretation_gate]
    congr 1
    funext a
    have ih := e.eval_toCircuit N x (lexEquiv (Fin.append (lexEquiv.symm idx) (lexEquiv.symm a)))
    simp only [GateBasis.interp, Equiv.symm_apply_apply] at ih
    exact ih
  | _, _, .maj rfl e, N, _, x, idx => by
    simp only [toCircuit, eval, Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_oneGate,
      GateBasis.interp, extInterpretation_gate]
    congr 1
    funext a
    have ih := e.eval_toCircuit N x (lexEquiv (Fin.append (lexEquiv.symm idx) (lexEquiv.symm a)))
    simp only [GateBasis.interp, Equiv.symm_apply_apply] at ih
    exact ih
  | _, _, .relabel f e, N, _, x, idx => by
    simp only [toCircuit, eval, Circuit.eval_comapOutputs, Function.comp_apply,
      e.eval_toCircuit N x, Equiv.symm_apply_apply]

/-- Compiled circuit depth is bounded by the constant `e.exprDepth`, independent of `N`. -/
theorem UniformGateExpr.depth_toCircuit_le {p : ℕ} :
    ∀ {B : GateBasis} {r : ℕ} (e : UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)],
      (e.toCircuit N).depth ≤ e.exprDepth
  | _, _, .input _, N, _ => by simp [toCircuit, exprDepth]
  | _, _, .foConst _, N, _ => Circuit.depth_pi_le _ fun _ => depth_constCircuit_le _
  | B, r', .not e, N, _ => by
    have ih := e.depth_toCircuit_le N
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlayer : (Circuit.pi fun idx : Fin (N ^ r') =>
        notCircuit B.toSigHom (Circuit.wiring B.sig fun _ => idx)).depth ≤ 1 :=
      Circuit.depth_pi_le _ fun _ => (depth_notCircuit_le _).trans (by simp)
    simp only [exprDepth]; omega
  | B, r', .or2 e₁ e₂, N, _ => by
    have ih₁ := e₁.depth_toCircuit_le N
    have ih₂ := e₂.depth_toCircuit_le N
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlayer : (Circuit.pi fun idx : Fin (N ^ r') =>
        (Circuit.oneGate (σ := Unbounded.signature) (.or 2)
          ![Fin.castAdd (N ^ r') idx, Fin.natAdd (N ^ r') idx]).mapOp B.toSigHom).depth ≤ 1 :=
      Circuit.depth_pi_le _ fun _ => by simp
    have happ := Circuit.depth_append_le (e₁.toCircuit N) (e₂.toCircuit N)
    simp only [exprDepth]; omega
  | B, r', .and e, N, _ => by
    have ih := e.depth_toCircuit_le N
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlayer : (Circuit.pi fun idx : Fin (N ^ r') =>
        (Circuit.oneGate (σ := Unbounded.signature) (.and N)
          (fun a : Fin N => lexEquiv (Fin.snoc (lexEquiv.symm idx) a))).mapOp B.toSigHom).depth
        ≤ 1 := Circuit.depth_pi_le _ fun _ => by simp
    simp only [exprDepth]; omega
  | B, r', .or e, N, _ => by
    have ih := e.depth_toCircuit_le N
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlayer : (Circuit.pi fun idx : Fin (N ^ r') =>
        (Circuit.oneGate (σ := Unbounded.signature) (.or N)
          (fun a : Fin N => lexEquiv (Fin.snoc (lexEquiv.symm idx) a))).mapOp B.toSigHom).depth
        ≤ 1 := Circuit.depth_pi_le _ fun _ => by simp
    simp only [exprDepth]; omega
  | _, r', .modN (k := k) rfl e, N, _ => by
    have ih := e.depth_toCircuit_le N
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlayer : (Circuit.pi fun idx : Fin (N ^ r') =>
        Circuit.oneGate (σ := Unbounded.extSignature) (.gate (N ^ k))
          (fun a => lexEquiv (Fin.append (lexEquiv.symm idx) (lexEquiv.symm a)))).depth ≤ 1 :=
      Circuit.depth_pi_le _ fun _ => by simp
    exact (Nat.add_le_add hlayer ih).trans (by simp [exprDepth]; omega)
  | _, r', .maj (k := k) rfl e, N, _ => by
    have ih := e.depth_toCircuit_le N
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlayer : (Circuit.pi fun idx : Fin (N ^ r') =>
        Circuit.oneGate (σ := Unbounded.extSignature) (.gate (N ^ k))
          (fun a => lexEquiv (Fin.append (lexEquiv.symm idx) (lexEquiv.symm a)))).depth ≤ 1 :=
      Circuit.depth_pi_le _ fun _ => by simp
    exact (Nat.add_le_add hlayer ih).trans (by simp [exprDepth]; omega)
  | _, _, .relabel f e, N, _ => by
    have ih := e.depth_toCircuit_le N
    have hcomap : ((e.toCircuit N).comapOutputs
        (fun idx => lexEquiv (lexEquiv.symm idx ∘ f))).depth ≤ (e.toCircuit N).depth := by
      rw [Circuit.depth_le_iff]
      intro j
      exact (e.toCircuit N).outputDepths_le_depth _
    exact hcomap.trans ih

private theorem size_layer_bound {N r c w s : ℕ} (hN : 1 ≤ N) (hs : s ≤ c * N ^ w) :
    s + N ^ r ≤ (c + 1) * N ^ max r w := by
  have h1 : N ^ r ≤ N ^ max r w := Nat.pow_le_pow_right hN (le_max_left _ _)
  have h2 : c * N ^ w ≤ c * N ^ max r w :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (le_max_right _ _))
  calc s + N ^ r ≤ c * N ^ w + N ^ r := Nat.add_le_add_right hs _
    _ ≤ c * N ^ max r w + N ^ max r w := Nat.add_le_add h2 h1
    _ = (c + 1) * N ^ max r w := by ring

/-- Compiled circuit size is bounded by the polynomial `e.gateConst * N ^ e.maxWidth`. -/
theorem UniformGateExpr.size_toCircuit_le {p : ℕ} :
    ∀ {B : GateBasis} {r : ℕ} (e : UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)],
      (e.toCircuit N).size ≤ e.gateConst * N ^ e.maxWidth
  | _, _, .input _, N, _ => by simp [toCircuit, gateConst]
  | _, _, .foConst _, N, _ => by simp [toCircuit, gateConst, maxWidth]
  | _, _, .not e, N, _ => by
    have hN : 1 ≤ N := le_trans (by omega) (Fact.out : 2 ≤ N)
    simp only [toCircuit, Circuit.size_comp, Circuit.size_pi, size_notCircuit, Circuit.size_wiring,
      zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      gateConst, maxWidth]
    exact size_layer_bound hN (e.size_toCircuit_le N)
  | _, r', .or2 e₁ e₂, N, _ => by
    have hN : 1 ≤ N := le_trans (by omega) (Fact.out : 2 ≤ N)
    have ih₁ := e₁.size_toCircuit_le N
    have ih₂ := e₂.size_toCircuit_le N
    simp only [toCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_pi,
      Circuit.size_mapOp, Circuit.size_oneGate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, gateConst, maxWidth]
    set W := max r' (max e₁.maxWidth e₂.maxWidth)
    have h0 : N ^ r' ≤ N ^ W := Nat.pow_le_pow_right hN (le_max_left _ _)
    have h1 : e₁.gateConst * N ^ e₁.maxWidth ≤ e₁.gateConst * N ^ W :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN ((le_max_left _ _).trans (le_max_right _ _)))
    have h2 : e₂.gateConst * N ^ e₂.maxWidth ≤ e₂.gateConst * N ^ W :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN ((le_max_right _ _).trans (le_max_right _ _)))
    calc (e₁.toCircuit N).size + (e₂.toCircuit N).size + N ^ r'
        ≤ e₁.gateConst * N ^ e₁.maxWidth + e₂.gateConst * N ^ e₂.maxWidth + N ^ r' :=
          Nat.add_le_add_right (Nat.add_le_add ih₁ ih₂) _
      _ ≤ e₁.gateConst * N ^ W + e₂.gateConst * N ^ W + N ^ W :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h0
      _ = (e₁.gateConst + e₂.gateConst + 1) * N ^ W := by ring
  | _, _, .and e, N, _ => by
    have hN : 1 ≤ N := le_trans (by omega) (Fact.out : 2 ≤ N)
    simp only [toCircuit, Circuit.size_comp, Circuit.size_pi, Circuit.size_mapOp,
      Circuit.size_oneGate, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, gateConst, maxWidth]
    exact size_layer_bound hN (e.size_toCircuit_le N)
  | _, _, .or e, N, _ => by
    have hN : 1 ≤ N := le_trans (by omega) (Fact.out : 2 ≤ N)
    simp only [toCircuit, Circuit.size_comp, Circuit.size_pi, Circuit.size_mapOp,
      Circuit.size_oneGate, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, gateConst, maxWidth]
    exact size_layer_bound hN (e.size_toCircuit_le N)
  | _, _, .modN rfl e, N, _ => by
    have hN : 1 ≤ N := le_trans (by omega) (Fact.out : 2 ≤ N)
    simp only [toCircuit, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, gateConst,
      maxWidth]
    exact size_layer_bound hN (e.size_toCircuit_le N)
  | _, _, .maj rfl e, N, _ => by
    have hN : 1 ≤ N := le_trans (by omega) (Fact.out : 2 ≤ N)
    simp only [toCircuit, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, gateConst,
      maxWidth]
    exact size_layer_bound hN (e.size_toCircuit_le N)
  | _, _, .relabel _ e, N, _ => e.size_toCircuit_le N

/-! ### Derived combinators on `UniformGateExpr` -/

/-- Lift an `AC⁰` expression into any `GateBasis`. -/
@[expose] def UniformGateExpr.liftAC0 {B : GateBasis} {p : ℕ} :
    {r : ℕ} → UniformGateExpr .ac0 p r → UniformGateExpr B p r
  | _, .input j => .input j
  | _, .foConst φ => .foConst φ
  | _, .not e => .not e.liftAC0
  | _, .or2 e₁ e₂ => .or2 e₁.liftAC0 e₂.liftAC0
  | _, .and e => .and e.liftAC0
  | _, .or e => .or e.liftAC0
  | _, .modN hB _ => by cases hB
  | _, .maj hB _ => by cases hB
  | _, .relabel f e => .relabel f e.liftAC0

/-- Lifting an `AC⁰` expression preserves evaluation. -/
@[simp] theorem UniformGateExpr.eval_liftAC0 {B : GateBasis} {p r : ℕ}
    (e : UniformGateExpr .ac0 p r) (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool)
    (u : Fin r → Fin N) : e.liftAC0 (B := B).eval N x u = e.eval N x u := by
  induction e with
  | input j => rfl
  | foConst φ => rfl
  | not e ih => simp [liftAC0, eval, ih]
  | or2 e₁ e₂ ih₁ ih₂ => simp [liftAC0, eval, ih₁, ih₂]
  | and e ih =>
    simp only [liftAC0, eval]
    congr 1; exact propext (forall_congr' fun a => by rw [ih])
  | or e ih =>
    simp only [liftAC0, eval]
    congr 1; exact propext (exists_congr fun a => by rw [ih])
  | modN hB => cases hB
  | maj hB => cases hB
  | relabel f e ih => exact ih (u ∘ f)

/-- Binary conjunction `e₁ ∧ e₂`. -/
@[expose] def UniformGateExpr.and2 {B : GateBasis} {p r : ℕ}
    (e₁ e₂ : UniformGateExpr B p r) : UniformGateExpr B p r :=
  .not (.or2 (.not e₁) (.not e₂))

/-- Evaluation of binary conjunction. -/
@[simp] theorem UniformGateExpr.eval_and2 {B : GateBasis} {p r : ℕ}
    (e₁ e₂ : UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool)
    (u : Fin r → Fin N) : (e₁.and2 e₂).eval N x u = (e₁.eval N x u && e₂.eval N x u) := by
  simp [and2, eval]

/-- Binary implication `e₁ → e₂`. -/
@[expose] def UniformGateExpr.imp2 {B : GateBasis} {p r : ℕ}
    (e₁ e₂ : UniformGateExpr B p r) : UniformGateExpr B p r :=
  .or2 (.not e₁) e₂

/-- Evaluation of binary implication. -/
@[simp] theorem UniformGateExpr.eval_imp2 {B : GateBasis} {p r : ℕ}
    (e₁ e₂ : UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool)
    (u : Fin r → Fin N) : (e₁.imp2 e₂).eval N x u = (!e₁.eval N x u || e₂.eval N x u) := by
  simp [imp2, eval]

/-- Binary `xor` of two uniform gate expressions. -/
@[expose] def UniformGateExpr.xor2 {B : GateBasis} {p r : ℕ}
    (e₁ e₂ : UniformGateExpr B p r) : UniformGateExpr B p r :=
  .or2 (.and2 e₁ (.not e₂)) (.and2 (.not e₁) e₂)

/-- Evaluation of binary `xor`. -/
@[simp] theorem UniformGateExpr.eval_xor2 {B : GateBasis} {p r : ℕ}
    (e₁ e₂ : UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool)
    (u : Fin r → Fin N) : (e₁.xor2 e₂).eval N x u = xor (e₁.eval N x u) (e₂.eval N x u) := by
  simp only [xor2, eval, eval_and2]
  cases e₁.eval N x u <;> cases e₂.eval N x u <;> rfl

/-- Constant `false` expression. -/
@[expose] def UniformGateExpr.constFalse (B : GateBasis) (p r : ℕ) : UniformGateExpr B p r :=
  .foConst ⊥

/-- Evaluation of `constFalse`. -/
@[simp] theorem UniformGateExpr.eval_constFalse (B : GateBasis) (p r : ℕ) (N : ℕ) [Fact (2 ≤ N)]
    (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (UniformGateExpr.constFalse B p r).eval N x u = false := by
  classical
  simp [constFalse, eval, foRealize]

/-- Constant `true` expression. -/
@[expose] def UniformGateExpr.constTrue (B : GateBasis) (p r : ℕ) : UniformGateExpr B p r :=
  .foConst ⊤

/-- Evaluation of `constTrue`. -/
@[simp] theorem UniformGateExpr.eval_constTrue (B : GateBasis) (p r : ℕ) (N : ℕ) [Fact (2 ≤ N)]
    (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (UniformGateExpr.constTrue B p r).eval N x u = true := by
  classical
  simp [constTrue, eval, foRealize]

/-- Finite disjunction over `Fin k` of uniform gate expressions. -/
@[expose] def UniformGateExpr.bigOr {B : GateBasis} {p r : ℕ} :
    {k : ℕ} → (Fin k → UniformGateExpr B p r) → UniformGateExpr B p r
  | 0, _ => .constFalse B p r
  | _ + 1, es => .or2 (es 0) (bigOr (fun i => es i.succ))

/-- Evaluation of `bigOr`. -/
theorem UniformGateExpr.eval_bigOr {B : GateBasis} {p r k : ℕ}
    (es : Fin k → UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)]
    (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (bigOr es).eval N x u = decide (∃ i : Fin k, (es i).eval N x u = true) := by
  induction k with
  | zero => simp [bigOr]
  | succ k ih =>
    simp only [bigOr, eval, ih]
    rw [Bool.eq_iff_iff]
    simp [Fin.exists_fin_succ]

/-- Iterated universal quantification `∀ a : Fin k → Fin N` over `k` trailing coordinates. -/
@[expose] def UniformGateExpr.andMany {B : GateBasis} {p r : ℕ} :
    (k : ℕ) → UniformGateExpr B p (r + k) → UniformGateExpr B p r
  | 0, e => e
  | k + 1, e => andMany k (.and e)

private theorem fin_snoc_append {α : Type*} {r k : ℕ} (u : Fin r → α) (a : Fin k → α) (b : α) :
    Fin.snoc (Fin.append u a) b = Fin.append u (Fin.snoc a b) := by
  funext i
  by_cases hi : i.val < r
  · have hlt : i.val < r + k := by omega
    have h1 : i = Fin.castAdd (k + 1) ⟨i.val, hi⟩ := by ext; simp
    have h2 : i = (Fin.castAdd k ⟨i.val, hi⟩).castSucc := by ext; simp
    conv_lhs => rw [h2, Fin.snoc_castSucc, Fin.append_left]
    conv_rhs => rw [h1, Fin.append_left]
  · by_cases hi2 : i.val < r + k
    · have hk : i.val - r < k := by omega
      have h1 : i = Fin.natAdd r (Fin.castSucc ⟨i.val - r, hk⟩) := by ext; simp; omega
      have h2 : i = (Fin.natAdd r ⟨i.val - r, hk⟩).castSucc := by ext; simp; omega
      conv_lhs => rw [h2, Fin.snoc_castSucc, Fin.append_right]
      conv_rhs => rw [h1, Fin.append_right, Fin.snoc_castSucc]
    · have hlti : i.val < r + k + 1 := i.isLt
      have hlast : i = Fin.last (r + k) := by ext; change i.val = r + k; omega
      have hnat : i = Fin.natAdd r (Fin.last k) := by ext; simp; omega
      have h1 : Fin.snoc (α := fun _ => α) (Fin.append u a) b i = b := by rw [hlast]; simp
      have h2 : Fin.append u (Fin.snoc (α := fun _ => α) a b) i = b := by
        rw [hnat, Fin.append_right]; simp
      exact h1.trans h2.symm

/-- Evaluation of `andMany`. -/
theorem UniformGateExpr.eval_andMany {B : GateBasis} {p r : ℕ} (k : ℕ)
    (e : UniformGateExpr B p (r + k)) (N : ℕ) [Fact (2 ≤ N)]
    (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (andMany k e).eval N x u =
      decide (∀ a : Fin k → Fin N, e.eval N x (Fin.append u a) = true) := by
  induction k with
  | zero =>
    simp only [andMany]
    have h0 : Fin.append u (Fin.elim0 : Fin 0 → Fin N) = u := by
      funext i; exact Fin.append_left u _ i
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h a
      have ha : a = Fin.elim0 := Subsingleton.elim _ _
      rw [ha, h0]; exact h
    · intro h
      have := h Fin.elim0
      rwa [h0] at this
  | succ k ih =>
    rw [andMany, ih]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h a
      have h1 := h (Fin.init a)
      simp only [eval, decide_eq_true_iff] at h1
      have hsnoc : Fin.snoc (Fin.append u (Fin.init a)) (a (Fin.last k)) = Fin.append u a := by
        rw [fin_snoc_append, Fin.snoc_init_self]
      rw [← hsnoc]
      exact h1 (a (Fin.last k))
    · intro h a
      simp only [eval, decide_eq_true_iff]
      intro b
      rw [fin_snoc_append]
      exact h (Fin.snoc a b)

/-- Iterated existential quantification `∃ a : Fin k → Fin N` over `k` trailing coordinates. -/
@[expose] def UniformGateExpr.orMany {B : GateBasis} {p r : ℕ} :
    (k : ℕ) → UniformGateExpr B p (r + k) → UniformGateExpr B p r
  | 0, e => e
  | k + 1, e => orMany k (.or e)

/-- Evaluation of `orMany`. -/
theorem UniformGateExpr.eval_orMany {B : GateBasis} {p r : ℕ} (k : ℕ)
    (e : UniformGateExpr B p (r + k)) (N : ℕ) [Fact (2 ≤ N)]
    (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (orMany k e).eval N x u =
      decide (∃ a : Fin k → Fin N, e.eval N x (Fin.append u a) = true) := by
  induction k with
  | zero =>
    simp only [orMany]
    have h0 : Fin.append u (Fin.elim0 : Fin 0 → Fin N) = u := by
      funext i; exact Fin.append_left u _ i
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h; exact ⟨Fin.elim0, by rwa [h0]⟩
    · rintro ⟨a, ha⟩
      have h1 : a = Fin.elim0 := Subsingleton.elim _ _
      rwa [h1, h0] at ha
  | succ k ih =>
    rw [orMany, ih]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨a, ha⟩
      simp only [eval, decide_eq_true_iff] at ha
      obtain ⟨b, hb⟩ := ha
      refine ⟨Fin.snoc a b, ?_⟩
      rwa [← fin_snoc_append]
    · rintro ⟨a, ha⟩
      refine ⟨Fin.init a, ?_⟩
      simp only [eval, decide_eq_true_iff]
      refine ⟨a (Fin.last k), ?_⟩
      rwa [fin_snoc_append, Fin.snoc_init_self]

/-! ### Layered uniform circuit model (Appendix A.2, `ArXiv_ICALP.tex:433-467`) -/

/-- An explicit layered `FO(≤, BIT)`-uniform constant-depth circuit family of depth `d` and width
`N ^ k` per layer over `GateBasis B` (`ArXiv_ICALP.tex:433-467`). -/
structure UniformLayeredCircuit (B : GateBasis) (p : ℕ) where
  /-- Constant depth `d`. -/
  depth : ℕ
  /-- Width exponent `k` (`N ^ k` gates per layer). -/
  widthExp : ℕ
  /-- Output exponent `m ≤ widthExp` (`N ^ m` output bits read from layer `depth`). -/
  outExp : ℕ
  /-- `0 < outExp`. -/
  outExp_pos : 0 < outExp
  /-- `outExp ≤ widthExp`. -/
  outExp_le : outExp ≤ widthExp
  /-- Layer-0 selector: gate `u` reads bit `b` of input `j`. -/
  inEdge : Fin p → emptyOrderedLang.Formula (Fin (widthExp + 1))
  /-- Layer-0 constant-true gate indicator. -/
  constTrue : emptyOrderedLang.Formula (Fin widthExp)
  /-- Edge predicate between layer `l` gate `u` and layer `l + 1` gate `v`. -/
  edge : Fin depth → emptyOrderedLang.Formula (Fin (widthExp + widthExp))
  /-- AND-gate indicator. -/ isAnd : Fin depth → emptyOrderedLang.Formula (Fin widthExp)
  /-- OR-gate indicator. -/ isOr : Fin depth → emptyOrderedLang.Formula (Fin widthExp)
  /-- NOT-gate indicator. -/ isNot : Fin depth → emptyOrderedLang.Formula (Fin widthExp)
  /-- Extra-gate indicator. -/ isExtra : Fin depth → emptyOrderedLang.Formula (Fin widthExp)

/-- Compile any `UniformLayeredCircuit B p` into an equivalent `UniformGateExpr B p outExp`,
confirming exact correspondence between layered DAGs and `UniformGateExpr`. -/
@[expose] def UniformLayeredCircuit.layerExpr {B : GateBasis} {p : ℕ}
    (C : UniformLayeredCircuit B p) : (l : ℕ) → l ≤ C.depth → UniformGateExpr B p C.widthExp
  | 0, _ =>
    let readIn : Fin p → UniformGateExpr B p C.widthExp := fun j =>
      .or (.and2 (.foConst (C.inEdge j))
        (.relabel (fun _ : Fin 1 => Fin.last C.widthExp) (.input j)))
    .or2 (.foConst C.constTrue) (.bigOr readIn)
  | l + 1, hl =>
    let prev := C.layerExpr l (Nat.le_of_succ_le hl)
    let fl : Fin C.depth := ⟨l, hl⟩
    let edgeE : UniformGateExpr B p (C.widthExp + C.widthExp) := .foConst (C.edge fl)
    let prevOnSrc : UniformGateExpr B p (C.widthExp + C.widthExp) :=
      .relabel (Fin.natAdd C.widthExp) prev
    let andVal : UniformGateExpr B p C.widthExp :=
      UniformGateExpr.andMany C.widthExp (UniformGateExpr.imp2 edgeE prevOnSrc)
    let orVal : UniformGateExpr B p C.widthExp :=
      UniformGateExpr.orMany C.widthExp (UniformGateExpr.and2 edgeE prevOnSrc)
    let notVal : UniformGateExpr B p C.widthExp := UniformGateExpr.not orVal
    let basePart : UniformGateExpr B p C.widthExp :=
      UniformGateExpr.or2 (UniformGateExpr.and2 (.foConst (C.isAnd fl)) andVal)
        (UniformGateExpr.or2 (UniformGateExpr.and2 (.foConst (C.isOr fl)) orVal)
          (UniformGateExpr.and2 (.foConst (C.isNot fl)) notVal))
    let addExtra : (B' : GateBasis) → B = B' → UniformGateExpr B p C.widthExp := fun B' hB =>
      match B', hB with
      | .ac0, _ => basePart
      | .ac0Mod _, hB =>
        let modVal := UniformGateExpr.modN hB (UniformGateExpr.and2 edgeE prevOnSrc)
        UniformGateExpr.or2 basePart (UniformGateExpr.and2 (.foConst (C.isExtra fl)) modVal)
      | .tc0, hB =>
        let majVal := UniformGateExpr.maj hB (UniformGateExpr.and2 edgeE prevOnSrc)
        UniformGateExpr.or2 basePart (UniformGateExpr.and2 (.foConst (C.isExtra fl)) majVal)
    addExtra B rfl

/-- Output `UniformGateExpr` of a `UniformLayeredCircuit`. -/
@[expose] def UniformLayeredCircuit.toExpr {B : GateBasis} {p : ℕ}
    (C : UniformLayeredCircuit B p) : UniformGateExpr B p C.outExp :=
  let top := C.layerExpr C.depth le_rfl
  let zeroPad : UniformGateExpr B p (C.outExp + (C.widthExp - C.outExp)) :=
    .and2
      (.relabel (fun i : Fin C.widthExp =>
        if hi : i.val < C.outExp then Fin.castAdd (C.widthExp - C.outExp) ⟨i.val, hi⟩
        else Fin.natAdd C.outExp ⟨i.val - C.outExp, by have := C.outExp_le; omega⟩) top)
      (.foConst (Fin.foldl (C.widthExp - C.outExp) (fun acc k =>
        acc ⊓ (Term.var (Sum.inl (Fin.natAdd C.outExp k)) =' zero FirstOrder.Language.empty)) ⊤))
  .orMany (C.widthExp - C.outExp) zeroPad

/-! ### Uniform function classes `FAC⁰`, `FAC⁰[n]`, `FACC⁰`, `FTC⁰` -/

/-- A function `f : (Fin p → ℕ) → ℕ` belongs to the `FO(≤, BIT)`-uniform constant-depth circuit
class over basis `B` (`FAC⁰`, `FAC⁰[n]`, or `FTC⁰`). -/
@[expose] def InUniformClass (B : GateBasis) {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ (m : ℕ) (e : UniformGateExpr B p m),
    0 < m ∧
    ∀ (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → ℕ),
      (∀ j, x j < 2 ^ N) →
      f x < 2 ^ (N ^ m) ∧
      ∀ (u : Fin m → Fin N),
        (f x).testBit (lexRank u) = e.eval N (fun j b => (x j).testBit b.val) u

/-- `FAC⁰`: `FO(≤, BIT)`-uniform (= `DLOGTIME`-uniform) constant-depth polynomial-size Boolean
circuit functions (`ArXiv_ICALP.tex:446-449`). -/
abbrev InFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InUniformClass .ac0 f

/-- `FAC⁰[n]`: `FO(≤, BIT)`-uniform constant-depth polynomial-size circuit functions with `MOD_n`
gates (`ArXiv_ICALP.tex:459-467`). -/
abbrev InFAC0Mod (n : ℕ) {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InUniformClass (.ac0Mod n) f

/-- `FACC⁰ = ⋃_{n ≥ 2} FAC⁰[n]` (`ArXiv_ICALP.tex:465`). -/
@[expose] def InFACC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ n, 1 < n ∧ InFAC0Mod n f

/-- `FTC⁰`: `FO(≤, BIT)`-uniform constant-depth polynomial-size circuit functions with `MAJ` gates
(`ArXiv_ICALP.tex:459-467`). -/
abbrev InFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InUniformClass .tc0 f

/-- Every `FAC⁰` function belongs to `InUniformClass B` for any basis `B`. -/
theorem InUniformClass.of_inFAC0 {B : GateBasis} {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InFAC0 f) : InUniformClass B f := by
  obtain ⟨m, e, hm, he⟩ := hf
  refine ⟨m, e.liftAC0, hm, fun N _ x hx => ?_⟩
  obtain ⟨hb, hev⟩ := he N x hx
  exact ⟨hb, fun u => (hev u).trans (e.eval_liftAC0 N _ u).symm⟩

/-! ### Composition closure of `InUniformClass` via `FullTupleInterpretation` -/

private theorem modGate_comp_equiv (n m : ℕ) (σ : Fin m ≃ Fin m) (f : Fin m → Bool) :
    modGate n m (f ∘ σ) = modGate n m f := by
  simp only [modGate]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin m => f (σ i) = true).card =
      (Finset.univ.filter fun i : Fin m => f i = true).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro _ _ _ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  change ((Finset.univ.filter fun i : Fin m => f (σ i) = true).card % n ≠ 0) = _
  rw [hcard]

private theorem majority_comp_equiv (m : ℕ) (σ : Fin m ≃ Fin m) (f : Fin m → Bool) :
    majority m (f ∘ σ) = majority m f := by
  simp only [majority, threshold_apply, BitString.weight]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin m => f (σ i) = true).card =
      (Finset.univ.filter fun i : Fin m => f i = true).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro _ _ _ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  change ((m + 1) / 2 ≤ (Finset.univ.filter fun i : Fin m => f (σ i) = true).card) = _
  rw [hcard]

/-- Substitute `q` uniform circuit expressions `hs : Fin q → UniformGateExpr B p M` (`0 < M`)
into `e : UniformGateExpr B q r`, pulling back `FO(≤, BIT)` constants from `Fin (N ^ M)` to
`M`-tuples on `Fin N`. -/
@[expose] noncomputable def UniformGateExpr.subst {B : GateBasis} {p q M : ℕ}
    (hs : Fin q → UniformGateExpr B p M) :
    {r : ℕ} → UniformGateExpr B q r → UniformGateExpr B p (r * M)
  | _, .input j =>
    .relabel (fun i : Fin M => finProdFinEquiv ((0 : Fin 1), i)) (hs j)
  | _, .foConst φ =>
    .foConst (((emptyTupleInterp M).onFormula φ).relabel finProdFinEquiv)
  | _, .not e => .not (e.subst hs)
  | _, .or2 e₁ e₂ => .or2 (e₁.subst hs) (e₂.subst hs)
  | r, .and e =>
    let eq : Fin ((r + 1) * M) ≃ Fin (r * M + M) := finCongr (Nat.succ_mul r M)
    .andMany M (.relabel eq (e.subst hs))
  | r, .or e =>
    let eq : Fin ((r + 1) * M) ≃ Fin (r * M + M) := finCongr (Nat.succ_mul r M)
    .orMany M (.relabel eq (e.subst hs))
  | r, .modN (k := k) hB e =>
    let eq : Fin ((r + k) * M) ≃ Fin (r * M + k * M) := finCongr (Nat.add_mul r k M)
    .modN hB (.relabel eq (e.subst hs))
  | r, .maj (k := k) hB e =>
    let eq : Fin ((r + k) * M) ≃ Fin (r * M + k * M) := finCongr (Nat.add_mul r k M)
    .maj hB (.relabel eq (e.subst hs))
  | _, .relabel f e =>
    .relabel (fun idx =>
      let ab := finProdFinEquiv.symm idx
      finProdFinEquiv (f ab.1, ab.2)) (e.subst hs)

/-- Exact evaluation semantics of `UniformGateExpr.subst`. -/
theorem UniformGateExpr.eval_subst {B : GateBasis} {p q M r : ℕ} (hM : 0 < M)
    (hs : Fin q → UniformGateExpr B p M) (e : UniformGateExpr B q r)
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (u : Fin (r * M) → Fin N) :
    let _ : Fact (2 ≤ N ^ M) := ⟨FullTupleInterpretation.two_le_pow (n := N) hM⟩
    (e.subst hs).eval N x u =
      e.eval (N ^ M)
        (fun j b => (hs j).eval N x (lexEquiv.symm b))
        (fun i => lexEquiv (fun t => u (finProdFinEquiv (i, t)))) := by
  let _ : Fact (2 ≤ N ^ M) := ⟨FullTupleInterpretation.two_le_pow (n := N) hM⟩
  induction e with
  | input j =>
    simp only [subst, eval, Equiv.symm_apply_apply]
    rfl
  | foConst φ =>
    classical
    simp only [subst, eval]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hp := foRealize_pullback hM φ N (fun i t => u (finProdFinEquiv (i, t)))
    have hrel : foRealize N (((emptyTupleInterp M).onFormula φ).relabel finProdFinEquiv) u ↔
        foRealize N ((emptyTupleInterp M).onFormula φ) (fun pt => u (finProdFinEquiv pt)) := by
      let _ := emptyLangStruct (Fin N)
      rw [foRealize, Formula.realize_relabel, foRealize]
      rfl
    exact hrel.trans hp
  | not e ih =>
    simp [subst, eval, ih]
  | or2 e₁ e₂ ih₁ ih₂ =>
    simp [subst, eval, ih₁, ih₂]
  | @and r e ih =>
    simp only [subst, eval_andMany]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [eval, decide_eq_true_iff]
    constructor
    · intro h a
      have ha := h (lexEquiv.symm a)
      rw [ih] at ha
      convert ha using 2
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp only [Fin.snoc_last]
        apply lexEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        funext t
        have hidx : finCongr (Nat.succ_mul r M) (finProdFinEquiv (Fin.last r, t)) =
            Fin.natAdd (r * M) t := by ext; simp [finProdFinEquiv]; ring
        simp [Function.comp_apply, hidx, Fin.append_right]
      · simp only [Fin.snoc_castSucc]
        congr 1; funext t
        have hidx : finCongr (Nat.succ_mul r M) (finProdFinEquiv (l.castSucc, t)) =
            Fin.castAdd M (finProdFinEquiv (l, t)) := by ext; simp [finProdFinEquiv]
        simp [Function.comp_apply, hidx, Fin.append_left]
    · intro h a
      have ha := h (lexEquiv a)
      rw [ih]
      convert ha using 2
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp only [Fin.snoc_last]
        congr 1; funext t
        have hidx : finCongr (Nat.succ_mul r M) (finProdFinEquiv (Fin.last r, t)) =
            Fin.natAdd (r * M) t := by ext; simp [finProdFinEquiv]; ring
        simp [Function.comp_apply, hidx, Fin.append_right]
      · simp only [Fin.snoc_castSucc]
        congr 1; funext t
        have hidx : finCongr (Nat.succ_mul r M) (finProdFinEquiv (l.castSucc, t)) =
            Fin.castAdd M (finProdFinEquiv (l, t)) := by ext; simp [finProdFinEquiv]
        simp [Function.comp_apply, hidx, Fin.append_left]
  | @or r e ih =>
    simp only [subst, eval_orMany]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [eval, decide_eq_true_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨lexEquiv a, ?_⟩
      rw [ih] at ha
      convert ha using 2
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp only [Fin.snoc_last]
        congr 1; funext t
        have hidx : finCongr (Nat.succ_mul r M) (finProdFinEquiv (Fin.last r, t)) =
            Fin.natAdd (r * M) t := by ext; simp [finProdFinEquiv]; ring
        simp [Function.comp_apply, hidx, Fin.append_right]
      · simp only [Fin.snoc_castSucc]
        congr 1; funext t
        have hidx : finCongr (Nat.succ_mul r M) (finProdFinEquiv (l.castSucc, t)) =
            Fin.castAdd M (finProdFinEquiv (l, t)) := by ext; simp [finProdFinEquiv]
        simp [Function.comp_apply, hidx, Fin.append_left]
    · rintro ⟨a, ha⟩
      refine ⟨lexEquiv.symm a, ?_⟩
      rw [ih]
      convert ha using 2
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp only [Fin.snoc_last]
        apply lexEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        funext t
        have hidx : finCongr (Nat.succ_mul r M) (finProdFinEquiv (Fin.last r, t)) =
            Fin.natAdd (r * M) t := by ext; simp [finProdFinEquiv]; ring
        simp [Function.comp_apply, hidx, Fin.append_right]
      · simp only [Fin.snoc_castSucc]
        congr 1; funext t
        have hidx : finCongr (Nat.succ_mul r M) (finProdFinEquiv (l.castSucc, t)) =
            Fin.castAdd M (finProdFinEquiv (l, t)) := by ext; simp [finProdFinEquiv]
        simp [Function.comp_apply, hidx, Fin.append_left]
  | @modN n r k hB e ih =>
    simp only [subst, eval]
    have hpow : N ^ (k * M) = (N ^ M) ^ k := by rw [mul_comm, pow_mul]
    -- Bijection between `Fin (N ^ (k * M))` and `Fin ((N ^ M) ^ k)` preserving tuple coordinates.
    let eIdx : Fin (N ^ (k * M)) ≃ Fin ((N ^ M) ^ k) :=
      lexEquiv.symm.trans
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin N))).trans
          ((Equiv.curry (Fin k) (Fin M) (Fin N)).trans
            ((Equiv.arrowCongr (Equiv.refl (Fin k)) lexEquiv).trans lexEquiv)))
    have hcast : modGate n (N ^ (k * M))
        (fun idx => (e.subst hs).eval N x
          (Fin.append u (lexEquiv.symm idx) ∘ finCongr (Nat.add_mul r k M))) =
        modGate n ((N ^ M) ^ k)
          (fun idx => e.eval (N ^ M) (fun j b => (hs j).eval N x (lexEquiv.symm b))
            (Fin.append (fun i => lexEquiv (fun t => u (finProdFinEquiv (i, t))))
              (lexEquiv.symm idx))) := by
      -- Compare cardinalities of true indices via `eIdx`!
      simp only [modGate]
      congr 1
      have hcard : (Finset.univ.filter fun idx : Fin (N ^ (k * M)) =>
          (e.subst hs).eval N x
            (Fin.append u (lexEquiv.symm idx) ∘ finCongr (Nat.add_mul r k M)) = true).card =
          (Finset.univ.filter fun idx : Fin ((N ^ M) ^ k) =>
            e.eval (N ^ M) (fun j b => (hs j).eval N x (lexEquiv.symm b))
              (Fin.append (fun i => lexEquiv (fun t => u (finProdFinEquiv (i, t))))
                (lexEquiv.symm idx)) = true).card := by
        refine Finset.card_bij (fun idx _ => eIdx idx) ?_ ?_ ?_
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
          rw [ih] at hidx
          convert hidx using 2
          funext i
          refine Fin.addCases (fun l => ?_) (fun l => ?_) i
          · simp only [Fin.append_left]
            congr 1; funext t
            have h1 : finCongr (Nat.add_mul r k M) (finProdFinEquiv (Fin.castAdd k l, t)) =
                Fin.castAdd (k * M) (finProdFinEquiv (l, t)) := by ext; simp [finProdFinEquiv]
            simp [Function.comp_apply, h1, Fin.append_left]
          · simp only [Fin.append_right]
            have heval : lexEquiv.symm (eIdx idx) l =
                lexEquiv (fun t => lexEquiv.symm idx (finProdFinEquiv (l, t))) := by
              simp only [eIdx, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
                Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, Equiv.curry_apply]
              congr 1
            rw [heval]
            congr 1; funext t
            have h1 : finCongr (Nat.add_mul r k M) (finProdFinEquiv (Fin.natAdd r l, t)) =
                Fin.natAdd (r * M) (finProdFinEquiv (l, t)) := by
              ext; simp [finProdFinEquiv]; ring
            simp [Function.comp_apply, h1, Fin.append_right]
        · intro _ _ _ _ h; exact eIdx.injective h
        · intro j hj
          refine ⟨eIdx.symm j, ?_, eIdx.apply_symm_apply j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [ih]
          convert hj using 2
          funext i
          refine Fin.addCases (fun l => ?_) (fun l => ?_) i
          · simp only [Fin.append_left]
            congr 1; funext t
            have h1 : finCongr (Nat.add_mul r k M) (finProdFinEquiv (Fin.castAdd k l, t)) =
                Fin.castAdd (k * M) (finProdFinEquiv (l, t)) := by ext; simp [finProdFinEquiv]
            simp [Function.comp_apply, h1, Fin.append_left]
          · simp only [Fin.append_right]
            have heval : lexEquiv.symm j l =
                lexEquiv (fun t => lexEquiv.symm (eIdx.symm j) (finProdFinEquiv (l, t))) := by
              have h0 : lexEquiv.symm (eIdx (eIdx.symm j)) l =
                  lexEquiv (fun t => lexEquiv.symm (eIdx.symm j) (finProdFinEquiv (l, t))) := by
                simp only [eIdx, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
                  Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, Equiv.curry_apply]
                congr 1
              rwa [eIdx.apply_symm_apply] at h0
            rw [heval]
            congr 1; funext t
            have h1 : finCongr (Nat.add_mul r k M) (finProdFinEquiv (Fin.natAdd r l, t)) =
                Fin.natAdd (r * M) (finProdFinEquiv (l, t)) := by
              ext; simp [finProdFinEquiv]; ring
            simp [Function.comp_apply, h1, Fin.append_right]
      rw [hcard]
    exact hcast
  | @maj r k hB e ih =>
    simp only [subst, eval]
    let eIdx : Fin (N ^ (k * M)) ≃ Fin ((N ^ M) ^ k) :=
      lexEquiv.symm.trans
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin N))).trans
          ((Equiv.curry (Fin k) (Fin M) (Fin N)).trans
            ((Equiv.arrowCongr (Equiv.refl (Fin k)) lexEquiv).trans lexEquiv)))
    have hpow : N ^ (k * M) = (N ^ M) ^ k := by rw [mul_comm, pow_mul]
    simp only [majority, threshold_apply, BitString.weight, hpow]
    congr 1
    have hcard : (Finset.univ.filter fun idx : Fin (N ^ (k * M)) =>
        (e.subst hs).eval N x
          (Fin.append u (lexEquiv.symm idx) ∘ finCongr (Nat.add_mul r k M)) = true).card =
        (Finset.univ.filter fun idx : Fin ((N ^ M) ^ k) =>
          e.eval (N ^ M) (fun j b => (hs j).eval N x (lexEquiv.symm b))
            (Fin.append (fun i => lexEquiv (fun t => u (finProdFinEquiv (i, t))))
              (lexEquiv.symm idx)) = true).card := by
      refine Finset.card_bij (fun idx _ => eIdx idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        rw [ih] at hidx
        convert hidx using 2
        funext i
        refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · simp only [Fin.append_left]
          congr 1; funext t
          have h1 : finCongr (Nat.add_mul r k M) (finProdFinEquiv (Fin.castAdd k l, t)) =
              Fin.castAdd (k * M) (finProdFinEquiv (l, t)) := by ext; simp [finProdFinEquiv]
          simp [Function.comp_apply, h1, Fin.append_left]
        · simp only [Fin.append_right]
          have heval : lexEquiv.symm (eIdx idx) l =
              lexEquiv (fun t => lexEquiv.symm idx (finProdFinEquiv (l, t))) := by
            simp only [eIdx, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
              Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, Equiv.curry_apply]
            congr 1
          rw [heval]
          congr 1; funext t
          have h1 : finCongr (Nat.add_mul r k M) (finProdFinEquiv (Fin.natAdd r l, t)) =
              Fin.natAdd (r * M) (finProdFinEquiv (l, t)) := by
            ext; simp [finProdFinEquiv]; ring
          simp [Function.comp_apply, h1, Fin.append_right]
      · intro _ _ _ _ h; exact eIdx.injective h
      · intro j hj
        refine ⟨eIdx.symm j, ?_, eIdx.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [ih]
        convert hj using 2
        funext i
        refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · simp only [Fin.append_left]
          congr 1; funext t
          have h1 : finCongr (Nat.add_mul r k M) (finProdFinEquiv (Fin.castAdd k l, t)) =
              Fin.castAdd (k * M) (finProdFinEquiv (l, t)) := by ext; simp [finProdFinEquiv]
          simp [Function.comp_apply, h1, Fin.append_left]
        · simp only [Fin.append_right]
          have heval : lexEquiv.symm j l =
              lexEquiv (fun t => lexEquiv.symm (eIdx.symm j) (finProdFinEquiv (l, t))) := by
            have h0 : lexEquiv.symm (eIdx (eIdx.symm j)) l =
                lexEquiv (fun t => lexEquiv.symm (eIdx.symm j) (finProdFinEquiv (l, t))) := by
              simp only [eIdx, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
                Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, Equiv.curry_apply]
              congr 1
            rwa [eIdx.apply_symm_apply] at h0
          rw [heval]
          congr 1; funext t
          have h1 : finCongr (Nat.add_mul r k M) (finProdFinEquiv (Fin.natAdd r l, t)) =
              Fin.natAdd (r * M) (finProdFinEquiv (l, t)) := by
            ext; simp [finProdFinEquiv]; ring
          simp [Function.comp_apply, h1, Fin.append_right]
    rw [hcard]
  | relabel f e ih =>
    simp only [subst, eval]
    rw [ih]
    congr 1
    funext i
    congr 1
    funext t
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Zero-pad the output width of a `UniformGateExpr` from `m` to `M ≥ m`, returning `false`
whenever the leading `M - m` coordinates are nonzero. -/
@[expose] def UniformGateExpr.widen {B : GateBasis} {p m M : ℕ} (hm : m ≤ M)
    (e : UniformGateExpr B p m) : UniformGateExpr B p M :=
  let low : UniformGateExpr B p M :=
    .relabel (fun i : Fin m => ⟨(M - m) + i.val, by omega⟩) e
  let hiZero : emptyOrderedLang.Formula (Fin M) :=
    Fin.foldl (M - m) (fun acc k =>
      acc ⊓ (Term.var (Sum.inl ⟨k.val, by omega⟩) =' zero FirstOrder.Language.empty)) ⊤
  .and2 (.foConst hiZero) low

/-- Evaluation of `UniformGateExpr.widen`: returns `e` when `lexRank u < N ^ m`, else `false`. -/
theorem UniformGateExpr.eval_widen {B : GateBasis} {p m M : ℕ} (hm : m ≤ M)
    (e : UniformGateExpr B p m) (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool)
    (u : Fin M → Fin N) :
    (e.widen hm).eval N x u =
      if ∀ k : Fin (M - m), (u ⟨k.val, by omega⟩).val = 0 then
        e.eval N x (fun i : Fin m => u ⟨(M - m) + i.val, by omega⟩)
      else false := by
  have hhi : foRealize N (Fin.foldl (M - m) (fun acc k =>
      acc ⊓ (Term.var (Sum.inl ⟨k.val, by omega⟩) =' zero FirstOrder.Language.empty)) ⊤) u ↔
      ∀ k : Fin (M - m), (u ⟨k.val, by omega⟩).val = 0 := by
    let _ := emptyLangStruct (Fin N)
    have hgen : ∀ (t : ℕ) (ht : t ≤ M - m),
        foRealize N (Fin.foldl t (fun acc (k : Fin t) =>
          acc ⊓ (Term.var (Sum.inl ⟨k.val, by omega⟩) =' zero FirstOrder.Language.empty)) ⊤) u ↔
        ∀ k : Fin t, (u ⟨k.val, by omega⟩).val = 0 := by
      intro t ht
      induction t with
      | zero => simp [foRealize]
      | succ t ih =>
        rw [Fin.foldl_succ_last]
        have hih := ih (Nat.le_of_succ_le ht)
        simp only [foRealize] at hih ⊢
        have hfold : Fin.foldl t (fun (x1 : emptyOrderedLang.Formula (Fin M)) (x2 : Fin t) =>
            x1 ⊓ (Term.var (Sum.inl (⟨x2.castSucc.val, by omega⟩ : Fin M)) ='
              zero FirstOrder.Language.empty)) ⊤ =
          Fin.foldl t (fun (acc : emptyOrderedLang.Formula (Fin M)) (k : Fin t) =>
            acc ⊓ (Term.var (Sum.inl (⟨k.val, by omega⟩ : Fin M)) ='
              zero FirstOrder.Language.empty)) ⊤ := rfl
        rw [Formula.realize_inf, hfold, hih]
        have hlast : Formula.Realize ((Term.var (Sum.inl (⟨t, by omega⟩ : Fin M)) ='
            zero FirstOrder.Language.empty) : emptyOrderedLang.Formula (Fin M)) u ↔
            (u ⟨t, by omega⟩).val = 0 := by
          simp [Formula.Realize, BoundedFormula.realize_bdEqual, ← Fin.val_inj, realize_zero_val]
        simp only [Fin.val_last]
        rw [hlast]
        exact ⟨fun ⟨h1, h2⟩ k => Fin.lastCases h2 h1 k,
          fun h => ⟨fun k => h k.castSucc, h (Fin.last t)⟩⟩
    exact hgen (M - m) le_rfl
  classical
  simp only [widen, eval_and2, eval]
  split_ifs with h
  · rw [decide_eq_true (hhi.mpr h), Bool.true_and]; rfl
  · rw [decide_eq_false (mt hhi.mp h), Bool.false_and]

private theorem lexRank_lt_pow_iff {N m M : ℕ} (hN : 0 < N) (hm : m ≤ M) (u : Fin M → Fin N) :
    lexRank u < N ^ m ↔ ∀ k : Fin (M - m), (u ⟨k.val, by omega⟩).val = 0 := by
  constructor
  · intro hlt k
    have hterm : (u ⟨k.val, by omega⟩).val * N ^ (⟨k.val, by omega⟩ : Fin M).rev.val ≤
        lexRank u := by
      rw [lexRank_apply]
      exact Finset.single_le_sum (f := fun i : Fin M => (u i).val * N ^ i.rev.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hexp : m ≤ (⟨k.val, by omega⟩ : Fin M).rev.val := by
      simp only [Fin.val_rev]; omega
    have hpow : N ^ m ≤ N ^ (⟨k.val, by omega⟩ : Fin M).rev.val :=
      Nat.pow_le_pow_right hN hexp
    by_contra hne
    have hpos : 1 ≤ (u ⟨k.val, by omega⟩).val := Nat.pos_of_ne_zero hne
    have hge : N ^ m ≤ (u ⟨k.val, by omega⟩).val * N ^ (⟨k.val, by omega⟩ : Fin M).rev.val :=
      hpow.trans (by
        simpa using Nat.mul_le_mul_right (N ^ (⟨k.val, by omega⟩ : Fin M).rev.val) hpos)
    omega
  · intro hzero
    have hsub : lexRank u = lexRank (fun i : Fin m => u ⟨(M - m) + i.val, by omega⟩) := by
      rw [lexRank_apply, lexRank_apply]
      have hsplit : ∑ i : Fin M, (u i).val * N ^ i.rev.val =
          ∑ i : Fin ((M - m) + m), (u ⟨i.val, by omega⟩).val *
            N ^ ((⟨i.val, by omega⟩ : Fin M).rev.val) :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => by simp)
      rw [hsplit, Fin.sum_univ_add]
      have hfst : ∑ i : Fin (M - m), (u ⟨(Fin.castAdd m i).val, by omega⟩).val *
          N ^ (⟨(Fin.castAdd m i).val, by omega⟩ : Fin M).rev.val = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hzero i]
      rw [hfst, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; simp only [Fin.val_rev, Fin.val_natAdd]; omega
    rw [hsub]; exact lexRank_lt _

/-- `lexRank` of a flattened `r`-tuple of `M`-tuples equals the `lexRank` in base `N ^ M`. -/
private theorem lexRank_prod {N r M : ℕ} (u : Fin (r * M) → Fin N) :
    lexRank (n := N ^ M) (k := r) (fun i => lexEquiv (fun t => u (finProdFinEquiv (i, t)))) =
      lexRank u := by
  rw [lexRank_apply, lexRank_apply]
  have h1 : ∑ i : Fin r, (lexEquiv (fun t => u (finProdFinEquiv (i, t))) : ℕ) *
      (N ^ M) ^ i.rev.val =
      ∑ i : Fin r, ∑ t : Fin M,
        (u (finProdFinEquiv (i, t))).val * N ^ t.rev.val * N ^ (M * i.rev.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change lexRank (fun t => u (finProdFinEquiv (i, t))) * (N ^ M) ^ i.rev.val = _
    rw [lexRank_apply, Finset.sum_mul, ← pow_mul]
  rw [h1, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨i, t⟩ => ?_
  rw [mul_assoc, ← pow_add]; congr 2
  simp only [Fin.val_rev, finProdFinEquiv, Equiv.coe_fn_mk]
  have hi : i.val < r := i.isLt; have ht : t.val < M := t.isLt
  have hmul : (r - 1 - i.val) * M + (M - 1 - t.val) = r * M - 1 - (i.val * M + t.val) := by
    have h1 : i.val * M + t.val < r * M := by
      have : (i.val + 1) * M ≤ r * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hi); linarith
    have h2 : (r - 1 - i.val) * M + i.val * M = (r - 1) * M := by rw [← Nat.add_mul]; congr 1; omega
    have h3 : (r - 1) * M + M = r * M := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  change M - (t.val + 1) + M * (r - (i.val + 1)) = r * M - (t.val + M * i.val + 1)
  have hcomm : M * i.val = i.val * M := mul_comm M i.val
  have hcomm2 : M * (r - (i.val + 1)) = (r - 1 - i.val) * M := by rw [mul_comm]; congr 1; omega
  rw [hcomm, hcomm2]; omega

/-- Closure of `InUniformClass B` (`FAC⁰`, `FAC⁰[n]`, `FTC⁰`) under composition. -/
theorem InUniformClass.comp {B : GateBasis} {p q : ℕ} {g : (Fin q → ℕ) → ℕ}
    {hs : Fin q → (Fin p → ℕ) → ℕ} (hg : InUniformClass B g)
    (hhs : ∀ j, InUniformClass B (hs j)) :
    InUniformClass B (fun x => g (fun j => hs j x)) := by
  classical
  obtain ⟨mg, eg, hmg, heg⟩ := hg
  choose mh eh hmh heh using hhs
  let M : ℕ := max 1 (Finset.univ.sup mh)
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmh_le : ∀ j, mh j ≤ M := fun j =>
    (Finset.le_sup (f := mh) (Finset.mem_univ j)).trans (le_max_right _ _)
  let ehW : Fin q → UniformGateExpr B p M := fun j => (eh j).widen (hmh_le j)
  refine ⟨mg * M, eg.subst ehW, Nat.mul_pos hmg hMpos, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have : Fact (2 ≤ N ^ M) := ⟨FullTupleInterpretation.two_le_pow (n := N) hMpos⟩
  have hbound_h : ∀ j, hs j x < 2 ^ (N ^ M) := fun j => by
    have hb := (heh j N x hx).1
    have hpow : N ^ mh j ≤ N ^ M := Nat.pow_le_pow_right (by omega) (hmh_le j)
    exact hb.trans_le (Nat.pow_le_pow_right (by omega) hpow)
  have hgN := heg (N ^ M) (fun j => hs j x) hbound_h
  have hpow_eq : (N ^ M) ^ mg = N ^ (mg * M) := by rw [mul_comm, pow_mul]
  refine ⟨hpow_eq ▸ hgN.1, fun u => ?_⟩
  rw [eg.eval_subst hMpos ehW N (fun j b => (x j).testBit b.val) u]
  have hbit_h : (fun j b => (ehW j).eval N (fun j0 b0 => (x j0).testBit b0.val)
      (lexEquiv.symm b)) = (fun j (b : Fin (N ^ M)) => (hs j x).testBit b.val) := by
    funext j b
    have hle := hmh_le j
    simp only [ehW, UniformGateExpr.eval_widen]
    have hlt_iff := lexRank_lt_pow_iff (by omega : 0 < N) hle (lexEquiv.symm b)
    have hrank_b : lexRank (lexEquiv.symm b) = b.val := by simp [lexRank]
    rw [hrank_b] at hlt_iff
    split_ifs with hzero
    · have hsub : lexRank (fun i : Fin (mh j) => lexEquiv.symm b ⟨M - mh j + i.val, by omega⟩) =
          b.val := by
        rw [← hrank_b, lexRank_apply, lexRank_apply]
        have hsplit : ∑ i : Fin M, (lexEquiv.symm b i).val * N ^ i.rev.val =
            ∑ i : Fin ((M - mh j) + mh j), (lexEquiv.symm b ⟨i.val, by omega⟩).val *
              N ^ ((⟨i.val, by omega⟩ : Fin M).rev.val) :=
          Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => by simp)
        rw [hsplit, Fin.sum_univ_add]
        have hfst : ∑ i : Fin (M - mh j),
            (lexEquiv.symm b ⟨(Fin.castAdd (mh j) i).val, by omega⟩).val *
            N ^ (⟨(Fin.castAdd (mh j) i).val, by omega⟩ : Fin M).rev.val = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hzero i]
        rw [hfst, zero_add]
        refine (Finset.sum_congr rfl fun i _ => ?_).symm
        congr 2; simp only [Fin.val_rev, Fin.val_natAdd]; omega
      rw [← (heh j N x hx).2 _, hsub]
    · have hge : N ^ mh j ≤ b.val := not_lt.mp (mt hlt_iff.mp hzero)
      have hlt : hs j x < 2 ^ b.val :=
        (heh j N x hx).1.trans_le (Nat.pow_le_pow_right (by omega) hge)
      exact (Nat.testBit_lt_two_pow hlt).symm
  rw [hbit_h, ← hgN.2 _, lexRank_prod]

/-! ### Semantic Evaluation Equations for `foRealize` and `UniformGateExpr.eval` -/

theorem foRealize_iff_realize {α : Type*} (N : ℕ) [Fact (2 ≤ N)] (φ : emptyOrderedLang.Formula α)
    (v : α → Fin N) : foRealize N φ v ↔ (let _ := emptyLangStruct (Fin N); φ.Realize v) := Iff.rfl

section EvalSimp
variable {B : GateBasis} {p r s n k : ℕ} (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool)

@[simp] theorem UniformGateExpr.eval_input (j : Fin p) (u : Fin 1 → Fin N) :
    (UniformGateExpr.input (B := B) j).eval N x u = x j (u 0) := rfl
@[simp] theorem UniformGateExpr.eval_foConst (φ : emptyOrderedLang.Formula (Fin r))
    (u : Fin r → Fin N) : (UniformGateExpr.foConst (B := B) (p := p) φ).eval N x u =
      @decide (foRealize N φ u) (Classical.propDecidable _) := rfl
@[simp] theorem UniformGateExpr.eval_not (e : UniformGateExpr B p r) (u : Fin r → Fin N) :
    (UniformGateExpr.not e).eval N x u = !e.eval N x u := rfl
@[simp] theorem UniformGateExpr.eval_or2 (e₁ e₂ : UniformGateExpr B p r) (u : Fin r → Fin N) :
    (UniformGateExpr.or2 e₁ e₂).eval N x u = (e₁.eval N x u || e₂.eval N x u) := rfl
@[simp] theorem UniformGateExpr.eval_and (e : UniformGateExpr B p (r + 1)) (u : Fin r → Fin N) :
    (UniformGateExpr.and e).eval N x u = decide (∀ a : Fin N, e.eval N x (Fin.snoc u a) = true) :=
  rfl
@[simp] theorem UniformGateExpr.eval_or (e : UniformGateExpr B p (r + 1)) (u : Fin r → Fin N) :
    (UniformGateExpr.or e).eval N x u = decide (∃ a : Fin N, e.eval N x (Fin.snoc u a) = true) :=
  rfl
@[simp] theorem UniformGateExpr.eval_modN (hB : B = .ac0Mod n) (e : UniformGateExpr B p (r + k))
    (u : Fin r → Fin N) : (UniformGateExpr.modN hB e).eval N x u =
      modGate n (N ^ k) (fun idx => e.eval N x (Fin.append u (lexEquiv.symm idx))) := rfl
@[simp] theorem UniformGateExpr.eval_maj (hB : B = .tc0) (e : UniformGateExpr B p (r + k))
    (u : Fin r → Fin N) : (UniformGateExpr.maj hB e).eval N x u =
      majority (N ^ k) (fun idx => e.eval N x (Fin.append u (lexEquiv.symm idx))) := rfl
@[simp] theorem UniformGateExpr.eval_relabel (f : Fin r → Fin s) (e : UniformGateExpr B p r)
    (u : Fin s → Fin N) : (UniformGateExpr.relabel f e).eval N x u = e.eval N x (u ∘ f) := rfl

end EvalSimp

end Papers.arxiv_2605_23805
