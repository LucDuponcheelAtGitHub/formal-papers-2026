module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki,
   "Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free
   Optimization Problems in High Dimensions", arXiv:2606.20304,
   https://arxiv.org/abs/2606.20304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Operational Arithmetic and Storage Cost Semantics

Compositional operational execution and cost semantics (`ScalarTerm`, `BaseOp`, `LoopProg`,
`OpProg`) for finite-dimensional real-vector DFO updates (`arXiv:2606.20304`, Section 2.3 Remark 2
and Section 3).

Every program built from `ScalarTerm` and `OpProg` simultaneously computes its exact mathematical
value on `EuclideanSpace ℝ (Fin n)` and tracks:
* scalar arithmetic and comparison operations (`arithOps`, counting `x ^ e` as `e` repeated
  multiplications rather than unit cost),
* allocated scalar memory entries (`storage`, reusing working registers across `repeatLoop`), and
* noisy objective oracle calls (`oracleCalls`).

## Main declarations

* `Papers.arxiv_2606_20304.natPowMul`, `Papers.arxiv_2606_20304.natPowMul_eq_pow`:
  repeated-multiplication evaluation of natural-number powers.
* `Papers.arxiv_2606_20304.ScalarTerm`, `Papers.arxiv_2606_20304.ScalarTerm.eval`,
  `Papers.arxiv_2606_20304.ScalarTerm.ops`:
  first-order scalar arithmetic expression AST and its exact value and operation count.
* `Papers.arxiv_2606_20304.BaseOp`, `Papers.arxiv_2606_20304.LoopProg`,
  `Papers.arxiv_2606_20304.OpProg`, `Papers.arxiv_2606_20304.OpProg.run`,
  `Papers.arxiv_2606_20304.OpProg.eval`, `Papers.arxiv_2606_20304.OpProg.arithOps`,
  `Papers.arxiv_2606_20304.OpProg.storage`, `Papers.arxiv_2606_20304.OpProg.oracleCalls`:
  freer-monad operational cost semantics for vector arithmetic, dot products, weighted sums,
  oracle batches, rank sorting, bounded loops, and `Fin`-indexed vector loops.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_20304

/-! ### Repeated-multiplication scalar exponentiation -/

/-- Evaluates `x ^ e` via `e` explicit scalar multiplications. -/
@[expose] def natPowMul (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | e + 1 => natPowMul x e * x

/-- `natPowMul x e` agrees identically with `x ^ e`. -/
@[simp]
theorem natPowMul_eq_pow (x : ℝ) (e : ℕ) : natPowMul x e = x ^ e := by
  induction e with
  | zero => simp [natPowMul]
  | succ e ih => simp [natPowMul, ih, pow_succ]

/-! ### Scalar arithmetic expression AST -/

/-- Elementary scalar arithmetic expressions of arity `arity`, charging explicit multiplications
for `pow` rather than unit-cost exponentiation. -/
inductive ScalarTerm (arity : ℕ) : Type
  /-- Input coordinate `i : Fin arity`. -/
  | arg (i : Fin arity)
  /-- Scalar literal `c : ℝ`. -/
  | lit (c : ℝ)
  /-- Unary negation `-a`. -/
  | neg (a : ScalarTerm arity)
  /-- Addition `a + b`. -/
  | add (a b : ScalarTerm arity)
  /-- Subtraction `a - b`. -/
  | sub (a b : ScalarTerm arity)
  /-- Multiplication `a * b`. -/
  | mul (a b : ScalarTerm arity)
  /-- Division `a / b`. -/
  | div (a b : ScalarTerm arity)
  /-- Absolute value `|a|`. -/
  | abs (a : ScalarTerm arity)
  /-- Square root `√a`. -/
  | sqrt (a : ScalarTerm arity)
  /-- Exponential `exp a`. -/
  | exp (a : ScalarTerm arity)
  /-- Sign `Real.sign a`. -/
  | sign (a : ScalarTerm arity)
  /-- Binary minimum `min a b`. -/
  | min (a b : ScalarTerm arity)
  /-- Binary maximum `max a b`. -/
  | max (a b : ScalarTerm arity)
  /-- Natural power `a ^ e` evaluated by `e` multiplications. -/
  | pow (a : ScalarTerm arity) (e : ℕ)

/-- Exact real-number evaluation of a `ScalarTerm arity` on input environment `env`. -/
@[expose] noncomputable def ScalarTerm.eval {arity : ℕ} (env : Fin arity → ℝ) :
    ScalarTerm arity → ℝ
  | .arg i => env i
  | .lit c => c
  | .neg a => -(a.eval env)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .div a b => a.eval env / b.eval env
  | .abs a => |a.eval env|
  | .sqrt a => Real.sqrt (a.eval env)
  | .exp a => Real.exp (a.eval env)
  | .sign a => Real.sign (a.eval env)
  | .min a b => Min.min (a.eval env) (b.eval env)
  | .max a b => Max.max (a.eval env) (b.eval env)
  | .pow a e => natPowMul (a.eval env) e

/-- Exact scalar arithmetic operation count of a `ScalarTerm arity`. -/
@[expose] def ScalarTerm.ops {arity : ℕ} : ScalarTerm arity → ℕ
  | .arg _ => 0
  | .lit _ => 0
  | .neg a => a.ops + 1
  | .add a b => a.ops + b.ops + 1
  | .sub a b => a.ops + b.ops + 1
  | .mul a b => a.ops + b.ops + 1
  | .div a b => a.ops + b.ops + 1
  | .abs a => a.ops + 1
  | .sqrt a => a.ops + 1
  | .exp a => a.ops + 1
  | .sign a => a.ops + 1
  | .min a b => a.ops + b.ops + 1
  | .max a b => a.ops + b.ops + 1
  | .pow a e => a.ops + e

/-- Evaluates a variable `ScalarTerm.arg`. -/
@[simp]
theorem ScalarTerm.eval_arg {arity : ℕ} (env : Fin arity → ℝ) (i : Fin arity) :
    (ScalarTerm.arg i).eval env = env i := rfl

/-- Evaluates a literal `ScalarTerm.lit`. -/
@[simp]
theorem ScalarTerm.eval_lit {arity : ℕ} (env : Fin arity → ℝ) (c : ℝ) :
    (ScalarTerm.lit c).eval env = c := rfl

/-- Evaluates negation `ScalarTerm.neg`. -/
@[simp]
theorem ScalarTerm.eval_neg {arity : ℕ} (env : Fin arity → ℝ) (a : ScalarTerm arity) :
    (ScalarTerm.neg a).eval env = -(a.eval env) := rfl

/-- Evaluates addition `ScalarTerm.add`. -/
@[simp]
theorem ScalarTerm.eval_add {arity : ℕ} (env : Fin arity → ℝ) (a b : ScalarTerm arity) :
    (ScalarTerm.add a b).eval env = a.eval env + b.eval env := rfl

/-- Evaluates subtraction `ScalarTerm.sub`. -/
@[simp]
theorem ScalarTerm.eval_sub {arity : ℕ} (env : Fin arity → ℝ) (a b : ScalarTerm arity) :
    (ScalarTerm.sub a b).eval env = a.eval env - b.eval env := rfl

/-- Evaluates multiplication `ScalarTerm.mul`. -/
@[simp]
theorem ScalarTerm.eval_mul {arity : ℕ} (env : Fin arity → ℝ) (a b : ScalarTerm arity) :
    (ScalarTerm.mul a b).eval env = a.eval env * b.eval env := rfl

/-- Evaluates division `ScalarTerm.div`. -/
@[simp]
theorem ScalarTerm.eval_div {arity : ℕ} (env : Fin arity → ℝ) (a b : ScalarTerm arity) :
    (ScalarTerm.div a b).eval env = a.eval env / b.eval env := rfl

/-- Evaluates absolute value `ScalarTerm.abs`. -/
@[simp]
theorem ScalarTerm.eval_abs {arity : ℕ} (env : Fin arity → ℝ) (a : ScalarTerm arity) :
    (ScalarTerm.abs a).eval env = |a.eval env| := rfl

/-- Evaluates square root `ScalarTerm.sqrt`. -/
@[simp]
theorem ScalarTerm.eval_sqrt {arity : ℕ} (env : Fin arity → ℝ) (a : ScalarTerm arity) :
    (ScalarTerm.sqrt a).eval env = Real.sqrt (a.eval env) := rfl

/-- Evaluates exponential `ScalarTerm.exp`. -/
@[simp]
theorem ScalarTerm.eval_exp {arity : ℕ} (env : Fin arity → ℝ) (a : ScalarTerm arity) :
    (ScalarTerm.exp a).eval env = Real.exp (a.eval env) := rfl

/-- Evaluates sign `ScalarTerm.sign`. -/
@[simp]
theorem ScalarTerm.eval_sign {arity : ℕ} (env : Fin arity → ℝ) (a : ScalarTerm arity) :
    (ScalarTerm.sign a).eval env = Real.sign (a.eval env) := rfl

/-- Evaluates minimum `ScalarTerm.min`. -/
@[simp]
theorem ScalarTerm.eval_min {arity : ℕ} (env : Fin arity → ℝ) (a b : ScalarTerm arity) :
    (ScalarTerm.min a b).eval env = Min.min (a.eval env) (b.eval env) := rfl

/-- Evaluates maximum `ScalarTerm.max`. -/
@[simp]
theorem ScalarTerm.eval_max {arity : ℕ} (env : Fin arity → ℝ) (a b : ScalarTerm arity) :
    (ScalarTerm.max a b).eval env = Max.max (a.eval env) (b.eval env) := rfl

/-- Evaluates repeated-multiplication power `ScalarTerm.pow`. -/
@[simp]
theorem ScalarTerm.eval_pow {arity : ℕ} (env : Fin arity → ℝ) (a : ScalarTerm arity) (e : ℕ) :
    (ScalarTerm.pow a e).eval env = (a.eval env) ^ e := by
  simp [ScalarTerm.eval]

/-- Operation count of `ScalarTerm.arg`. -/
@[simp] theorem ScalarTerm.ops_arg {arity : ℕ} (i : Fin arity) :
    (ScalarTerm.arg i).ops = 0 := rfl

/-- Operation count of `ScalarTerm.lit`. -/
@[simp] theorem ScalarTerm.ops_lit {arity : ℕ} (c : ℝ) :
    (ScalarTerm.lit (arity := arity) c).ops = 0 := rfl

/-- Operation count of `ScalarTerm.neg`. -/
@[simp] theorem ScalarTerm.ops_neg {arity : ℕ} (a : ScalarTerm arity) :
    (ScalarTerm.neg a).ops = a.ops + 1 := rfl

/-- Operation count of `ScalarTerm.add`. -/
@[simp] theorem ScalarTerm.ops_add {arity : ℕ} (a b : ScalarTerm arity) :
    (ScalarTerm.add a b).ops = a.ops + b.ops + 1 := rfl

/-- Operation count of `ScalarTerm.sub`. -/
@[simp] theorem ScalarTerm.ops_sub {arity : ℕ} (a b : ScalarTerm arity) :
    (ScalarTerm.sub a b).ops = a.ops + b.ops + 1 := rfl

/-- Operation count of `ScalarTerm.mul`. -/
@[simp] theorem ScalarTerm.ops_mul {arity : ℕ} (a b : ScalarTerm arity) :
    (ScalarTerm.mul a b).ops = a.ops + b.ops + 1 := rfl

/-- Operation count of `ScalarTerm.div`. -/
@[simp] theorem ScalarTerm.ops_div {arity : ℕ} (a b : ScalarTerm arity) :
    (ScalarTerm.div a b).ops = a.ops + b.ops + 1 := rfl

/-- Operation count of `ScalarTerm.abs`. -/
@[simp] theorem ScalarTerm.ops_abs {arity : ℕ} (a : ScalarTerm arity) :
    (ScalarTerm.abs a).ops = a.ops + 1 := rfl

/-- Operation count of `ScalarTerm.sqrt`. -/
@[simp] theorem ScalarTerm.ops_sqrt {arity : ℕ} (a : ScalarTerm arity) :
    (ScalarTerm.sqrt a).ops = a.ops + 1 := rfl

/-- Operation count of `ScalarTerm.exp`. -/
@[simp] theorem ScalarTerm.ops_exp {arity : ℕ} (a : ScalarTerm arity) :
    (ScalarTerm.exp a).ops = a.ops + 1 := rfl

/-- Operation count of `ScalarTerm.sign`. -/
@[simp] theorem ScalarTerm.ops_sign {arity : ℕ} (a : ScalarTerm arity) :
    (ScalarTerm.sign a).ops = a.ops + 1 := rfl

/-- Operation count of `ScalarTerm.min`. -/
@[simp] theorem ScalarTerm.ops_min {arity : ℕ} (a b : ScalarTerm arity) :
    (ScalarTerm.min a b).ops = a.ops + b.ops + 1 := rfl

/-- Operation count of `ScalarTerm.max`. -/
@[simp] theorem ScalarTerm.ops_max {arity : ℕ} (a b : ScalarTerm arity) :
    (ScalarTerm.max a b).ops = a.ops + b.ops + 1 := rfl

/-- Operation count of `ScalarTerm.pow`. -/
@[simp] theorem ScalarTerm.ops_pow {arity : ℕ} (a : ScalarTerm arity) (e : ℕ) :
    (ScalarTerm.pow a e).ops = a.ops + e := rfl

/-! ### Operational vector/scalar instruction set and programs -/

/-- Primitive real-vector, scalar, oracle, and ranking operations. -/
inductive BaseOp : Type → Type
  /-- Read/store an input vector in `EuclideanSpace ℝ (Fin n)` (`n` scalar entries). -/
  | readVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : BaseOp (EuclideanSpace ℝ (Fin n))
  /-- Read/store an input scalar (`1` scalar entry). -/
  | readScalar (x : ℝ) : BaseOp ℝ
  /-- Evaluate a `ScalarTerm arity` (`t.ops` arithmetic ops, `1` scalar entry). -/
  | scalarEval {arity : ℕ} (t : ScalarTerm arity) (env : Fin arity → ℝ) : BaseOp ℝ
  /-- Scalar strict inequality comparison (`1` comparison op, `0` new storage). -/
  | scalarLt (x y : ℝ) : BaseOp Bool
  /-- Coordinatewise unary vector map via `ScalarTerm 1` (`n * t.ops` ops, `n` entries). -/
  | vecMap1 {n : ℕ} (t : ScalarTerm 1) (v : EuclideanSpace ℝ (Fin n)) :
      BaseOp (EuclideanSpace ℝ (Fin n))
  /-- Coordinatewise binary vector map via `ScalarTerm 2` (`n * t.ops` ops, `n` entries). -/
  | vecMap2 {n : ℕ} (t : ScalarTerm 2) (u v : EuclideanSpace ℝ (Fin n)) :
      BaseOp (EuclideanSpace ℝ (Fin n))
  /-- Euclidean inner product `⟪u, v⟫_ℝ` (`2 * n` ops: `n` multiplications + `n` additions,
  `1` scalar entry). -/
  | vecDot {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : BaseOp ℝ
  /-- Weighted linear combination `∑ r, w r • xs r` (`2 * m * n` ops, `n` entries). -/
  | vecWeightedSum {m n : ℕ} (w : Fin m → ℝ) (xs : Fin m → EuclideanSpace ℝ (Fin n)) :
      BaseOp (EuclideanSpace ℝ (Fin n))
  /-- Batch evaluation of a noisy objective oracle on `lam` points (`lam` oracle calls, `lam`
  scalar entries). -/
  | oracleBatch {lam n : ℕ} (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
      (xs : Fin lam → EuclideanSpace ℝ (Fin n)) : BaseOp (Fin lam → ℝ)
  /-- Rank-sorting permutation `Tuple.sort vals` (`lam ^ 2` pairwise comparisons, `lam`
  entries). -/
  | sortPerm {lam : ℕ} (vals : Fin lam → ℝ) : BaseOp (Equiv.Perm (Fin lam))

/-- Evaluates a primitive `BaseOp`, returning `(value, arithOps, storage, oracleCalls)`. -/
@[expose] noncomputable def BaseOp.run : {α : Type} → BaseOp α → α × ℕ × ℕ × ℕ
  | _, .readVec (n := n) v => (v, 0, n, 0)
  | _, .readScalar x => (x, 0, 1, 0)
  | _, .scalarEval t env => (t.eval env, t.ops, 1, 0)
  | _, .scalarLt x y => (decide (x < y), 1, 0, 0)
  | _, .vecMap1 (n := n) t v => (WithLp.toLp 2 (fun i ↦ t.eval ![v i]), n * t.ops, n, 0)
  | _, .vecMap2 (n := n) t u v =>
      (WithLp.toLp 2 (fun i ↦ t.eval ![u i, v i]), n * t.ops, n, 0)
  | _, .vecDot (n := n) u v => (⟪u, v⟫_ℝ, 2 * n, 1, 0)
  | _, .vecWeightedSum (m := m) (n := n) w xs =>
      (∑ r : Fin m, w r • xs r, 2 * m * n, n, 0)
  | _, .oracleBatch (lam := lam) fNoisy xs => (fun r ↦ fNoisy (xs r), 0, lam, lam)
  | _, .sortPerm (lam := lam) vals => (Tuple.sort vals, lam ^ 2, lam, 0)

/-- Execution semantics of `BaseOp.readVec`. -/
@[simp] theorem BaseOp.run_readVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (BaseOp.readVec v).run = (v, 0, n, 0) := rfl

/-- Execution semantics of `BaseOp.readScalar`. -/
@[simp] theorem BaseOp.run_readScalar (x : ℝ) :
    (BaseOp.readScalar x).run = (x, 0, 1, 0) := rfl

/-- Execution semantics of `BaseOp.scalarEval`. -/
@[simp] theorem BaseOp.run_scalarEval {arity : ℕ} (t : ScalarTerm arity) (env : Fin arity → ℝ) :
    (BaseOp.scalarEval t env).run = (t.eval env, t.ops, 1, 0) := rfl

/-- Execution semantics of `BaseOp.scalarLt`. -/
@[simp] theorem BaseOp.run_scalarLt (x y : ℝ) :
    (BaseOp.scalarLt x y).run = (decide (x < y), 1, 0, 0) := rfl

/-- Execution semantics of `BaseOp.vecMap1`. -/
@[simp] theorem BaseOp.run_vecMap1 {n : ℕ} (t : ScalarTerm 1) (v : EuclideanSpace ℝ (Fin n)) :
    (BaseOp.vecMap1 t v).run = (WithLp.toLp 2 (fun i ↦ t.eval ![v i]), n * t.ops, n, 0) := rfl

/-- Execution semantics of `BaseOp.vecMap2`. -/
@[simp] theorem BaseOp.run_vecMap2 {n : ℕ} (t : ScalarTerm 2)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (BaseOp.vecMap2 t u v).run =
      (WithLp.toLp 2 (fun i ↦ t.eval ![u i, v i]), n * t.ops, n, 0) := rfl

/-- Execution semantics of `BaseOp.vecDot`. -/
@[simp] theorem BaseOp.run_vecDot {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    (BaseOp.vecDot u v).run = (⟪u, v⟫_ℝ, 2 * n, 1, 0) := rfl

/-- Execution semantics of `BaseOp.vecWeightedSum`. -/
@[simp] theorem BaseOp.run_vecWeightedSum {m n : ℕ} (w : Fin m → ℝ)
    (xs : Fin m → EuclideanSpace ℝ (Fin n)) :
    (BaseOp.vecWeightedSum w xs).run = (∑ r : Fin m, w r • xs r, 2 * m * n, n, 0) := rfl

/-- Execution semantics of `BaseOp.oracleBatch`. -/
@[simp] theorem BaseOp.run_oracleBatch {lam n : ℕ} (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (xs : Fin lam → EuclideanSpace ℝ (Fin n)) :
    (BaseOp.oracleBatch fNoisy xs).run = (fun r ↦ fNoisy (xs r), 0, lam, lam) := rfl

/-- Execution semantics of `BaseOp.sortPerm`. -/
@[simp] theorem BaseOp.run_sortPerm {lam : ℕ} (vals : Fin lam → ℝ) :
    (BaseOp.sortPerm vals).run = (Tuple.sort vals, lam ^ 2, lam, 0) := rfl

/-- Loop-body / straight-line operational program built from `BaseOp` primitives. -/
inductive LoopProg : Type → Type 1
  /-- Return a pure value with zero operational cost. -/
  | pure {α : Type} (x : α) : LoopProg α
  /-- Execute primitive `op` and pass its result to continuation `cont`. -/
  | step {α β : Type} (op : BaseOp α) (cont : α → LoopProg β) : LoopProg β

/-- Sequential composition of `LoopProg`. -/
@[expose] def LoopProg.bind : {α β : Type} → LoopProg α → (α → LoopProg β) → LoopProg β
  | _, _, .pure x, f => f x
  | _, _, .step op cont, f => .step op (fun a ↦ (cont a).bind f)

/-- Operational execution of `LoopProg`, returning `(value, arithOps, storage, oracleCalls)`. -/
@[expose] noncomputable def LoopProg.run : {α : Type} → LoopProg α → α × ℕ × ℕ × ℕ
  | _, .pure x => (x, 0, 0, 0)
  | _, .step op cont =>
      let r₁ := op.run
      let r₂ := (cont r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2)

/-- Execution semantics of `LoopProg.pure`. -/
@[simp] theorem LoopProg.run_pure {α : Type} (x : α) :
    (LoopProg.pure x).run = (x, 0, 0, 0) := rfl

/-- Execution semantics of `LoopProg.step`. -/
@[simp] theorem LoopProg.run_step {α β : Type} (op : BaseOp α) (cont : α → LoopProg β) :
    (LoopProg.step op cont).run =
      let r₁ := op.run
      let r₂ := (cont r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2) := rfl

/-- Repeated loop execution of `k` iterations of `body`, accumulating `arithOps` and `oracleCalls`
while reusing working storage (`max` across iterations). -/
noncomputable def LoopProg.repeatRun {α : Type} :
    ℕ → (α → LoopProg α) → α → α × ℕ × ℕ × ℕ
  | 0, _, init => (init, 0, 0, 0)
  | k + 1, body, init =>
      let r₁ := (body init).run
      let r₂ := LoopProg.repeatRun k body r₁.1
      (r₂.1, r₁.2.1 + r₂.2.1, max r₁.2.2.1 r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2)

/-- Operational `Fin m`-indexed batch execution of `body`, storing all `m` outputs. -/
noncomputable def LoopProg.forFinRun {m : ℕ} {α : Type}
    (body : Fin m → LoopProg α) : (Fin m → α) × ℕ × ℕ × ℕ :=
  let res : Fin m → α × ℕ × ℕ × ℕ := fun r ↦ (body r).run
  (fun r ↦ (res r).1,
   ∑ r : Fin m, (res r).2.1,
   ∑ r : Fin m, (res r).2.2.1,
   ∑ r : Fin m, (res r).2.2.2)

/-- Full operational program AST supporting `BaseOp` steps, bounded `repeatLoop`s (with register
reuse), and `forFin` batch loops. -/
inductive OpProg : Type → Type 1
  /-- Return a pure value with zero operational cost. -/
  | pure {α : Type} (x : α) : OpProg α
  /-- Execute primitive `op` and pass its result to continuation `cont`. -/
  | step {α β : Type} (op : BaseOp α) (cont : α → OpProg β) : OpProg β
  /-- Execute `k` iterations of `body` starting at `init`, reusing loop scratch storage. -/
  | repeatLoop {α β : Type} (k : ℕ) (body : α → LoopProg α) (init : α)
      (cont : α → OpProg β) : OpProg β
  /-- Execute `Fin m`-indexed batch `body`, storing all `m` outputs. -/
  | forFin {m : ℕ} {α β : Type} (body : Fin m → LoopProg α)
      (cont : (Fin m → α) → OpProg β) : OpProg β

/-- Sequential composition of `OpProg`. -/
@[expose] def OpProg.bind : {α β : Type} → OpProg α → (α → OpProg β) → OpProg β
  | _, _, .pure x, f => f x
  | _, _, .step op cont, f => .step op (fun a ↦ (cont a).bind f)
  | _, _, .repeatLoop k body init cont, f =>
      .repeatLoop k body init (fun a ↦ (cont a).bind f)
  | _, _, .forFin body cont, f =>
      .forFin body (fun a ↦ (cont a).bind f)

/-- Lifts a `LoopProg α` into `OpProg α`. -/
@[expose] def LoopProg.toOpProg : {α : Type} → LoopProg α → OpProg α
  | _, .pure x => .pure x
  | _, .step op cont => .step op (fun a ↦ (cont a).toOpProg)

/-- Operational execution of `OpProg`, returning `(value, arithOps, storage, oracleCalls)`. -/
@[expose] noncomputable def OpProg.run : {α : Type} → OpProg α → α × ℕ × ℕ × ℕ
  | _, .pure x => (x, 0, 0, 0)
  | _, .step op cont =>
      let r₁ := op.run
      let r₂ := (cont r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2)
  | _, .repeatLoop k body init cont =>
      let r₁ := LoopProg.repeatRun k body init
      let r₂ := (cont r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2)
  | _, .forFin body cont =>
      let r₁ := LoopProg.forFinRun body
      let r₂ := (cont r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2)

/-- Execution semantics of `OpProg.pure`. -/
@[simp] theorem OpProg.run_pure {α : Type} (x : α) :
    (OpProg.pure x).run = (x, 0, 0, 0) := rfl

/-- Execution semantics of `OpProg.step`. -/
@[simp] theorem OpProg.run_step {α β : Type} (op : BaseOp α) (cont : α → OpProg β) :
    (OpProg.step op cont).run =
      let r₁ := op.run
      let r₂ := (cont r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2) := rfl

/-- Execution semantics of `OpProg.repeatLoop`. -/
@[simp] theorem OpProg.run_repeatLoop {α β : Type} (k : ℕ) (body : α → LoopProg α)
    (init : α) (cont : α → OpProg β) :
    (OpProg.repeatLoop k body init cont).run =
      let r₁ := LoopProg.repeatRun k body init
      let r₂ := (cont r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2) := rfl

/-- Execution semantics of `OpProg.forFin`. -/
@[simp] theorem OpProg.run_forFin {m : ℕ} {α β : Type} (body : Fin m → LoopProg α)
    (cont : (Fin m → α) → OpProg β) :
    (OpProg.forFin body cont).run =
      let r₁ := LoopProg.forFinRun body
      let r₂ := (cont r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2) := rfl

/-- Mathematical value computed by an `OpProg`. -/
@[expose] noncomputable def OpProg.eval {α : Type} (p : OpProg α) : α := p.run.1

/-- Total scalar arithmetic and comparison operation count of an `OpProg`. -/
@[expose] noncomputable def OpProg.arithOps {α : Type} (p : OpProg α) : ℕ := p.run.2.1

/-- Total scalar storage count of an `OpProg`. -/
@[expose] noncomputable def OpProg.storage {α : Type} (p : OpProg α) : ℕ := p.run.2.2.1

/-- Total noisy objective oracle evaluations of an `OpProg`. -/
@[expose] noncomputable def OpProg.oracleCalls {α : Type} (p : OpProg α) : ℕ := p.run.2.2.2

/-- Definitional unfolding of `OpProg.eval`. -/
theorem OpProg.eval_def {α : Type} (p : OpProg α) : p.eval = p.run.1 := rfl

/-- Definitional unfolding of `OpProg.arithOps`. -/
theorem OpProg.arithOps_def {α : Type} (p : OpProg α) : p.arithOps = p.run.2.1 := rfl

/-- Definitional unfolding of `OpProg.storage`. -/
theorem OpProg.storage_def {α : Type} (p : OpProg α) : p.storage = p.run.2.2.1 := rfl

/-- Definitional unfolding of `OpProg.oracleCalls`. -/
theorem OpProg.oracleCalls_def {α : Type} (p : OpProg α) :
    p.oracleCalls = p.run.2.2.2 := rfl

/-- Evaluates `OpProg.run` on `LoopProg.toOpProg p`. -/
@[simp]
theorem LoopProg.toOpProg_run {α : Type} (p : LoopProg α) :
    p.toOpProg.run = p.run := by
  induction p with
  | pure x => rfl
  | step op cont ih =>
      simp [LoopProg.toOpProg, ih]

/-- Evaluates `OpProg.run` on `OpProg.bind p f`. -/
theorem OpProg.run_bind {α β : Type} (p : OpProg α) (f : α → OpProg β) :
    (p.bind f).run =
      let r₁ := p.run
      let r₂ := (f r₁.1).run
      (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, r₁.2.2.2 + r₂.2.2.2) := by
  induction p with
  | pure x => simp [OpProg.bind, OpProg.run]
  | step op cont ih =>
      simp only [OpProg.bind, OpProg.run, ih]
      ext <;> simp [Nat.add_assoc]
  | repeatLoop k body init cont ih =>
      simp only [OpProg.bind, OpProg.run, ih]
      ext <;> simp [Nat.add_assoc]
  | forFin body cont ih =>
      simp only [OpProg.bind, OpProg.run, ih]
      ext <;> simp [Nat.add_assoc]

/-- Evaluates `OpProg.eval` on `OpProg.bind p f`. -/
@[simp]
theorem OpProg.eval_bind {α β : Type} (p : OpProg α) (f : α → OpProg β) :
    (p.bind f).eval = (f p.eval).eval := by
  simp [OpProg.eval, OpProg.run_bind]

/-- Evaluates `OpProg.arithOps` on `OpProg.bind p f`. -/
@[simp]
theorem OpProg.arithOps_bind {α β : Type} (p : OpProg α) (f : α → OpProg β) :
    (p.bind f).arithOps = p.arithOps + (f p.eval).arithOps := by
  simp [OpProg.arithOps, OpProg.eval, OpProg.run_bind]

/-- Evaluates `OpProg.storage` on `OpProg.bind p f`. -/
@[simp]
theorem OpProg.storage_bind {α β : Type} (p : OpProg α) (f : α → OpProg β) :
    (p.bind f).storage = p.storage + (f p.eval).storage := by
  simp [OpProg.storage, OpProg.eval, OpProg.run_bind]

/-- Evaluates `OpProg.oracleCalls` on `OpProg.bind p f`. -/
@[simp]
theorem OpProg.oracleCalls_bind {α β : Type} (p : OpProg α) (f : α → OpProg β) :
    (p.bind f).oracleCalls = p.oracleCalls + (f p.eval).oracleCalls := by
  simp [OpProg.oracleCalls, OpProg.eval, OpProg.run_bind]

/-- Characterizes `LoopProg.repeatRun` when each iteration has constant operation and storage
counts `(aStep, sStep)` and zero oracle calls. -/
theorem LoopProg.repeatRun_spec {α : Type} (k : ℕ) (body : α → LoopProg α)
    (stepFn : α → α) (aStep sStep : ℕ)
    (hbody : ∀ x, (body x).run = (stepFn x, aStep, sStep, 0)) (init : α) :
    (LoopProg.repeatRun k body init).1 = stepFn^[k] init ∧
      (LoopProg.repeatRun k body init).2.1 = k * aStep ∧
      (LoopProg.repeatRun k body init).2.2.1 ≤ sStep ∧
      (0 < k → (LoopProg.repeatRun k body init).2.2.1 = sStep) ∧
      (LoopProg.repeatRun k body init).2.2.2 = 0 := by
  induction k generalizing init with
  | zero => simp [LoopProg.repeatRun]
  | succ k ih =>
      obtain ⟨ih₁, ih₂, ih₃, _, ih₅⟩ := ih (stepFn init)
      have hb := hbody init
      simp only [LoopProg.repeatRun, hb, ih₁, ih₂, ih₅, Function.iterate_succ_apply,
        Nat.succ_mul, Nat.add_comm aStep (k * aStep)]
      refine ⟨trivial, trivial, max_le le_rfl ih₃, ?_, trivial⟩
      intro _
      exact max_eq_left ih₃

/-- Characterizes `LoopProg.forFinRun` when every branch `body r` has uniform operation,
storage, and oracle counts `(aStep, sStep, oStep)`. -/
theorem LoopProg.forFinRun_spec {m : ℕ} {α : Type} (body : Fin m → LoopProg α)
    (valFn : Fin m → α) (aStep sStep oStep : ℕ)
    (hbody : ∀ r, (body r).run = (valFn r, aStep, sStep, oStep)) :
    (LoopProg.forFinRun body).1 = valFn ∧
      (LoopProg.forFinRun body).2.1 = m * aStep ∧
      (LoopProg.forFinRun body).2.2.1 = m * sStep ∧
      (LoopProg.forFinRun body).2.2.2 = m * oStep := by
  refine ⟨funext fun r ↦ ?_, ?_, ?_, ?_⟩
  · simp [LoopProg.forFinRun, hbody r]
  · simp [LoopProg.forFinRun, hbody, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · simp [LoopProg.forFinRun, hbody, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · simp [LoopProg.forFinRun, hbody, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]

end Papers.arxiv_2606_20304
