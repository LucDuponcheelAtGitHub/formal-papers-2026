module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.lipics_ccc_2026_22.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Syntactically Multilinear Formulas and Algebraic Branching Programs

This module defines the algebraic computation models used in
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`):

## Main definitions

* `ArithFormula`, `ArithFormula.IsSyntacticMultilinear`: syntactically multilinear binary
  arithmetic formulas (Section 1).
* `AffineLinear`, `IsDagPath`, `MlABP`, `MlABP.eval`: syntactically multilinear algebraic
  branching programs (Section 1).
* `IntervalMlABP`, `SumIntervalMlABP`: `π`-interval mlABPs and `Σ_π mlABP` programs (Section 5.4).
* `smCoeffMatrix`, `IsSetMultilinear`, `IsSMFullRank`, `IsSMAlmostFullRank`, `SetMultilinearABP`:
  set-multilinear polynomials and set-multilinear ABPs (Section 5.5).

## Main results

* `MlABP.evalFromTo_eq_sum_first_bad_edge`, `MlABP.evalFromTo_eq_sum_first_bad_vertex`: first
  bad-edge and first bad-vertex cut decompositions for mlABPs.
* `MlABP.disjoint_varsTo_varsFrom`, `MlABP.evalFromToRestrict_mem_supported_varsTo`,
  `MlABP.evalFromTo_mem_supported_varsFrom`: syntactic multilinearity implies prefix/suffix
  variable disjointness and support containment.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset MvPolynomial

private theorem X_mem_supported_of_mem {X F : Type*} [CommSemiring F] {S : Set X} {x : X}
    (hx : x ∈ S) : (MvPolynomial.X x : MvPolynomial X F) ∈ MvPolynomial.supported F S := by
  rw [MvPolynomial.supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨x, hx, rfl⟩

/-- Binary arithmetic formula over variables `X` and constants `F`. -/
inductive ArithFormula (X F : Type*) : Type _
  /-- A field constant leaf. -/
  | const (c : F) : ArithFormula X F
  /-- A variable leaf. -/
  | var (x : X) : ArithFormula X F
  /-- Sum gate. -/
  | add (f g : ArithFormula X F) : ArithFormula X F
  /-- Product gate. -/
  | mul (f g : ArithFormula X F) : ArithFormula X F

namespace ArithFormula

/-- Formal polynomial computed by an arithmetic formula. -/
@[expose] noncomputable def eval {X F : Type*} [CommSemiring F] :
    ArithFormula X F → MvPolynomial X F
  | const c => MvPolynomial.C c
  | var x => MvPolynomial.X x
  | add f g => f.eval + g.eval
  | mul f g => f.eval * g.eval

@[simp] theorem eval_const {X F : Type*} [CommSemiring F] (c : F) :
    (ArithFormula.const c : ArithFormula X F).eval = MvPolynomial.C c := rfl

@[simp] theorem eval_var {X F : Type*} [CommSemiring F] (x : X) :
    (ArithFormula.var x : ArithFormula X F).eval = MvPolynomial.X x := rfl

@[simp] theorem eval_add {X F : Type*} [CommSemiring F] (f g : ArithFormula X F) :
    (ArithFormula.add f g).eval = f.eval + g.eval := rfl

@[simp] theorem eval_mul {X F : Type*} [CommSemiring F] (f g : ArithFormula X F) :
    (ArithFormula.mul f g).eval = f.eval * g.eval := rfl

/-- Set of variables occurring syntactically in an arithmetic formula. -/
@[expose] def vars {X F : Type*} [DecidableEq X] : ArithFormula X F → Finset X
  | const _ => ∅
  | var x => {x}
  | add f g => f.vars ∪ g.vars
  | mul f g => f.vars ∪ g.vars

@[simp] theorem vars_const {X F : Type*} [DecidableEq X] (c : F) :
    (ArithFormula.const c : ArithFormula X F).vars = ∅ := rfl

@[simp] theorem vars_var {X F : Type*} [DecidableEq X] (x : X) :
    (ArithFormula.var x : ArithFormula X F).vars = {x} := rfl

@[simp] theorem vars_add {X F : Type*} [DecidableEq X] (f g : ArithFormula X F) :
    (ArithFormula.add f g).vars = f.vars ∪ g.vars := rfl

@[simp] theorem vars_mul {X F : Type*} [DecidableEq X] (f g : ArithFormula X F) :
    (ArithFormula.mul f g).vars = f.vars ∪ g.vars := rfl

/-- Number of nodes (size) of an arithmetic formula. -/
@[expose] def size {X F : Type*} : ArithFormula X F → ℕ
  | const _ => 1
  | var _ => 1
  | add f g => f.size + g.size + 1
  | mul f g => f.size + g.size + 1

/-- Number of leaves of an arithmetic formula. -/
@[expose] def leaves {X F : Type*} : ArithFormula X F → ℕ
  | const _ => 1
  | var _ => 1
  | add f g => f.leaves + g.leaves
  | mul f g => f.leaves + g.leaves

@[simp] theorem leaves_const {X F : Type*} (c : F) :
    (ArithFormula.const c : ArithFormula X F).leaves = 1 := rfl

@[simp] theorem leaves_var {X F : Type*} (x : X) :
    (ArithFormula.var x : ArithFormula X F).leaves = 1 := rfl

@[simp] theorem leaves_add {X F : Type*} (f g : ArithFormula X F) :
    (ArithFormula.add f g).leaves = f.leaves + g.leaves := rfl

@[simp] theorem leaves_mul {X F : Type*} (f g : ArithFormula X F) :
    (ArithFormula.mul f g).leaves = f.leaves + g.leaves := rfl

theorem leaves_pos {X F : Type*} (Φ : ArithFormula X F) : 1 ≤ Φ.leaves := by
  induction Φ <;> simp [leaves] <;> omega

theorem leaves_le_size {X F : Type*} (Φ : ArithFormula X F) : Φ.leaves ≤ Φ.size := by
  induction Φ <;> simp [leaves, size] <;> omega

/-- Syntactic multilinearity: at every multiplication gate, the two children have disjoint
variable sets (Section 1). -/
@[expose] def IsSyntacticMultilinear {X F : Type*} [DecidableEq X] : ArithFormula X F → Prop
  | const _ => True
  | var _ => True
  | add f g => f.IsSyntacticMultilinear ∧ g.IsSyntacticMultilinear
  | mul f g => f.IsSyntacticMultilinear ∧ g.IsSyntacticMultilinear ∧ Disjoint f.vars g.vars

@[simp] theorem isSyntacticMultilinear_const {X F : Type*} [DecidableEq X] (c : F) :
    (ArithFormula.const c : ArithFormula X F).IsSyntacticMultilinear := trivial

@[simp] theorem isSyntacticMultilinear_var {X F : Type*} [DecidableEq X] (x : X) :
    (ArithFormula.var x : ArithFormula X F).IsSyntacticMultilinear := trivial

theorem isSyntacticMultilinear_add_iff {X F : Type*} [DecidableEq X] (f g : ArithFormula X F) :
    (ArithFormula.add f g).IsSyntacticMultilinear ↔
      f.IsSyntacticMultilinear ∧ g.IsSyntacticMultilinear := Iff.rfl

theorem isSyntacticMultilinear_mul_iff {X F : Type*} [DecidableEq X] (f g : ArithFormula X F) :
    (ArithFormula.mul f g).IsSyntacticMultilinear ↔
      f.IsSyntacticMultilinear ∧ g.IsSyntacticMultilinear ∧ Disjoint f.vars g.vars := Iff.rfl

theorem eval_mem_supported {X F : Type*} [DecidableEq X] [CommSemiring F]
    (Φ : ArithFormula X F) : Φ.eval ∈ MvPolynomial.supported F (Φ.vars : Set X) := by
  induction Φ with
  | const c => exact Subalgebra.algebraMap_mem _ c
  | var x => exact X_mem_supported_of_mem (by simp [vars])
  | add f g ihf ihg =>
    refine Subalgebra.add_mem _ ?_ ?_
    · exact MvPolynomial.supported_mono (by simp [vars]) ihf
    · exact MvPolynomial.supported_mono (by simp [vars]) ihg
  | mul f g ihf ihg =>
    refine Subalgebra.mul_mem _ ?_ ?_
    · exact MvPolynomial.supported_mono (by simp [vars]) ihf
    · exact MvPolynomial.supported_mono (by simp [vars]) ihg

end ArithFormula

/-- An affine linear polynomial `const + ∑ x, coeff x * X x` over `F` in variables `X`. -/
@[ext]
structure AffineLinear (X F : Type*) where
  /-- Constant term. -/
  const : F
  /-- Linear coefficients. -/
  coeff : X → F

/-- Formal polynomial represented by an `AffineLinear`. -/
@[expose] noncomputable def AffineLinear.toMvPolynomial {X F : Type*} [Fintype X] [CommSemiring F]
    (ℓ : AffineLinear X F) : MvPolynomial X F :=
  MvPolynomial.C ℓ.const + ∑ x : X, MvPolynomial.C (ℓ.coeff x) * MvPolynomial.X x

theorem AffineLinear.toMvPolynomial_eq {X F : Type*} [Fintype X] [CommSemiring F]
    (ℓ : AffineLinear X F) :
    ℓ.toMvPolynomial =
      MvPolynomial.C ℓ.const + ∑ x : X, MvPolynomial.C (ℓ.coeff x) * MvPolynomial.X x := rfl

/-- Variables appearing with nonzero coefficient in an `AffineLinear`. -/
@[expose] def AffineLinear.varSet {X F : Type*} [Zero F] (ℓ : AffineLinear X F) : Set X :=
  {x | ℓ.coeff x ≠ 0}

theorem AffineLinear.toMvPolynomial_mem_supported {X F : Type*} [Fintype X] [CommSemiring F]
    (ℓ : AffineLinear X F) {S : Set X} (hS : ℓ.varSet ⊆ S) :
    ℓ.toMvPolynomial ∈ MvPolynomial.supported F S := by
  refine Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ ℓ.const) ?_
  refine Subalgebra.sum_mem _ fun x _ => ?_
  by_cases hx : ℓ.coeff x = 0
  · simp [hx]
  · refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    exact X_mem_supported_of_mem (hS hx)

/-- Split an affine linear polynomial across a subset `S : Finset X`: constant and `S`-variables
on the left, `Sᶜ`-variables on the right. -/
theorem AffineLinear.split_supported {X F : Type*} [Fintype X] [DecidableEq X] [CommSemiring F]
    (ℓ : AffineLinear X F) (S : Finset X) :
    ∃ p q : MvPolynomial X F,
      p ∈ MvPolynomial.supported F (S : Set X) ∧
      q ∈ MvPolynomial.supported F ((Sᶜ : Finset X) : Set X) ∧
      ℓ.toMvPolynomial = p + q := by
  refine ⟨MvPolynomial.C ℓ.const + ∑ x ∈ S, MvPolynomial.C (ℓ.coeff x) * MvPolynomial.X x,
    ∑ x ∈ Sᶜ, MvPolynomial.C (ℓ.coeff x) * MvPolynomial.X x, ?_, ?_, ?_⟩
  · refine Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sum_mem _ fun x hx =>
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (X_mem_supported_of_mem hx))
  · refine Subalgebra.sum_mem _ fun x hx =>
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (X_mem_supported_of_mem hx)
  · rw [AffineLinear.toMvPolynomial, add_assoc, Finset.sum_add_sum_compl]

/-- A directed walk `p` in a graph `(V, edge)` is a nonempty list of vertices with consecutive
edges. -/
@[expose] def IsDagPath {V : Type*} (edge : V → V → Bool) (p : List V) : Prop :=
  p ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < p.length), edge p[i] p[i + 1] = true

/-- A syntactically multilinear algebraic branching program (mlABP) over variables `X` and ring `F`
(Section 1). Size is the number of vertices. -/
structure MlABP (X F : Type*) [Fintype X] [CommSemiring F] where
  /-- Number of vertices (`size`). -/
  size : ℕ
  /-- Designated source vertex `a`. -/
  src : Fin size
  /-- Designated sink vertex `b`. -/
  snk : Fin size
  /-- Directed edge adjacency indicator of the DAG. -/
  edge : Fin size → Fin size → Bool
  /-- The underlying directed graph is acyclic. -/
  acyclic : ∀ v, ¬ Relation.TransGen (fun a b => edge a b = true) v v
  /-- Affine linear edge labels. -/
  label : Fin size → Fin size → AffineLinear X F
  /-- Syntactic multilinearity: no variable appears in more than one edge along any path. -/
  syntactic_multilinear : ∀ (p : List (Fin size)), IsDagPath edge p →
    ∀ (i j : ℕ) (hi : i + 1 < p.length) (hj : j + 1 < p.length),
      i ≠ j → ∀ x : X,
        (label p[i] p[i + 1]).coeff x ≠ 0 →
        (label p[j] p[j + 1]).coeff x = 0

namespace MlABP

variable {X F : Type*} [Fintype X] [CommSemiring F]

/-- Every finite acyclic directed graph gives a well-founded edge relation. -/
theorem wf_edge (A : MlABP X F) : WellFounded (fun a b => A.edge a b = true) := by
  let R : Fin A.size → Fin A.size → Prop := Relation.TransGen (fun a b => A.edge a b = true)
  have _ : Std.Irrefl R := ⟨A.acyclic⟩
  have _ : IsTrans (Fin A.size) R := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have hsub : Subrelation (fun a b => A.edge a b = true) R :=
    fun h => Relation.TransGen.single h
  exact hsub.wf (Finite.wellFounded_of_trans_of_irrefl R)

/-- Reverse edge relation is also well-founded. -/
theorem wf_edge_rev (A : MlABP X F) : WellFounded (fun v u => A.edge u v = true) := by
  let R : Fin A.size → Fin A.size → Prop := Relation.TransGen (fun v u => A.edge u v = true)
  have _ : Std.Irrefl R := ⟨fun v hv => A.acyclic v (Relation.transGen_swap.mp hv)⟩
  have _ : IsTrans (Fin A.size) R := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have hsub : Subrelation (fun v u => A.edge u v = true) R :=
    fun h => Relation.TransGen.single h
  exact hsub.wf (Finite.wellFounded_of_trans_of_irrefl R)

/-- Sum of products of edge labels over all directed paths from `u` to `v` in `A`, restricted to
edges satisfying `keep`. -/
noncomputable def evalFromToRestrict (A : MlABP X F)
    (keep : Fin A.size → Fin A.size → Bool) (u : Fin A.size) :
    Fin A.size → MvPolynomial X F :=
  A.wf_edge.fix fun v rec =>
    (if u = v then 1 else 0) +
      ∑ w : Fin A.size, if h : A.edge w v = true ∧ keep w v = true then
        rec w h.1 * (A.label w v).toMvPolynomial else 0

theorem evalFromToRestrict_eq (A : MlABP X F)
    (keep : Fin A.size → Fin A.size → Bool) (u v : Fin A.size) :
    A.evalFromToRestrict keep u v =
      (if u = v then 1 else 0) +
        ∑ w : Fin A.size, if A.edge w v = true ∧ keep w v = true then
          A.evalFromToRestrict keep u w * (A.label w v).toMvPolynomial else 0 := by
  conv_lhs => unfold evalFromToRestrict
  rw [WellFounded.fix_eq A.wf_edge]
  rfl

/-- Sum of products of edge labels over all directed paths from `u` to `v` in `A`. -/
noncomputable def evalFromTo (A : MlABP X F) (u v : Fin A.size) : MvPolynomial X F :=
  A.evalFromToRestrict (fun _ _ => true) u v

theorem evalFromTo_eq (A : MlABP X F) (u v : Fin A.size) :
    A.evalFromTo u v =
      (if u = v then 1 else 0) +
        ∑ w : Fin A.size, if A.edge w v = true then
          A.evalFromTo u w * (A.label w v).toMvPolynomial else 0 := by
  simpa [evalFromTo] using A.evalFromToRestrict_eq (fun _ _ => true) u v

/-- Forward DP recurrence: decomposing paths from `u` to `v` by their first outgoing edge. -/
theorem evalFromTo_eq_first (A : MlABP X F) (u v : Fin A.size) :
    A.evalFromTo u v =
      (if u = v then 1 else 0) +
        ∑ w : Fin A.size, if A.edge u w = true then
          (A.label u w).toMvPolynomial * A.evalFromTo w v else 0 := by
  induction v using A.wf_edge.induction with
  | h v ih =>
    rw [A.evalFromTo_eq u v]
    have hstep : ∀ x : Fin A.size, A.edge x v = true →
        A.evalFromTo u x * (A.label x v).toMvPolynomial =
          (if u = x then (A.label x v).toMvPolynomial else 0) +
          ∑ w : Fin A.size, if A.edge u w = true then
            (A.label u w).toMvPolynomial *
              (A.evalFromTo w x * (A.label x v).toMvPolynomial) else 0 := by
      intro x hxv
      rw [ih x hxv, add_mul, Finset.sum_mul]
      congr 1
      · split_ifs <;> simp
      · refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
    have hsum1 : (∑ x : Fin A.size, if A.edge x v = true then
          A.evalFromTo u x * (A.label x v).toMvPolynomial else 0) =
        (∑ x : Fin A.size, if A.edge x v = true then
          (if u = x then (A.label x v).toMvPolynomial else 0) else 0) +
        ∑ x : Fin A.size, ∑ w : Fin A.size,
          if A.edge x v = true then
            (if A.edge u w = true then
              (A.label u w).toMvPolynomial *
                (A.evalFromTo w x * (A.label x v).toMvPolynomial) else 0)
          else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxv : A.edge x v = true
      · simp only [hxv, ↓reduceIte]
        exact hstep x hxv
      · simp [hxv]
    rw [hsum1, Finset.sum_comm]
    have hdiag : (∑ x : Fin A.size, if A.edge x v = true then
        if u = x then (A.label x v).toMvPolynomial else 0 else 0) =
        ∑ w : Fin A.size, if A.edge u w = true then
          (A.label u w).toMvPolynomial * (if w = v then 1 else 0) else 0 := by
      rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [hwv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro x _ hxu; simp [Ne.symm hxu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hswap : (∑ w : Fin A.size, ∑ x : Fin A.size,
        if A.edge x v = true then
          if A.edge u w = true then
            (A.label u w).toMvPolynomial *
              (A.evalFromTo w x * (A.label x v).toMvPolynomial) else 0
        else 0) =
        ∑ w : Fin A.size, if A.edge u w = true then
          (A.label u w).toMvPolynomial *
            (∑ x : Fin A.size, if A.edge x v = true then
              A.evalFromTo w x * (A.label x v).toMvPolynomial else 0) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases huw : A.edge u w = true
      · simp only [huw, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      · simp [huw]
    rw [hdiag, hswap, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases huw : A.edge u w = true
    · simp only [huw, ↓reduceIte, ← mul_add, ← A.evalFromTo_eq w v]
    · simp [huw]

/-- The polynomial computed by the mlABP `A` (sum over all `src`-to-`snk` paths). -/
@[expose] noncomputable def eval (A : MlABP X F) : MvPolynomial X F :=
  A.evalFromTo A.src A.snk

theorem eval_eq_evalFromTo (A : MlABP X F) : A.eval = A.evalFromTo A.src A.snk := rfl

/-- **First-bad-edge cut decomposition**: for any Boolean predicate `bad` on edges, `evalFromTo u v`
decomposes into `bad`-free paths plus a sum over `bad` edges `(a, b)` of
`(good paths u → a) * label(a, b) * (all paths b → v)`. -/
theorem evalFromTo_eq_sum_first_bad_edge (A : MlABP X F)
    (bad : Fin A.size → Fin A.size → Bool) (u v : Fin A.size) :
    A.evalFromTo u v =
      A.evalFromToRestrict (fun a b => !bad a b) u v +
        ∑ a : Fin A.size, ∑ b : Fin A.size,
          if A.edge a b = true ∧ bad a b = true then
            A.evalFromToRestrict (fun x y => !bad x y) u a *
              (A.label a b).toMvPolynomial * A.evalFromTo b v
          else 0 := by
  induction v using A.wf_edge.induction with
  | h v ih =>
    rw [A.evalFromTo_eq u v, A.evalFromToRestrict_eq (fun a b => !bad a b) u v]
    have hpart : ∀ w : Fin A.size,
        (if A.edge w v = true then A.evalFromTo u w * (A.label w v).toMvPolynomial else 0) =
        (if A.edge w v = true ∧ (!bad w v) = true then
            A.evalFromToRestrict (fun a b => !bad a b) u w * (A.label w v).toMvPolynomial
          else 0) +
        (if A.edge w v = true ∧ bad w v = true then
            A.evalFromToRestrict (fun a b => !bad a b) u w * (A.label w v).toMvPolynomial
          else 0) +
        (if A.edge w v = true then
          (∑ a : Fin A.size, ∑ b : Fin A.size,
            if A.edge a b = true ∧ bad a b = true then
              A.evalFromToRestrict (fun x y => !bad x y) u a *
                (A.label a b).toMvPolynomial * A.evalFromTo b w
            else 0) * (A.label w v).toMvPolynomial else 0) := by
      intro w
      by_cases hwv : A.edge w v = true
      · rw [ih w hwv, add_mul]
        cases hbad : bad w v <;> simp [hwv]
      · simp [hwv]
    rw [Finset.sum_congr rfl fun w _ => hpart w, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [add_assoc, add_assoc]
    congr 1; congr 1
    have hdiag : (∑ w : Fin A.size, if A.edge w v = true ∧ bad w v = true then
          A.evalFromToRestrict (fun a b => !bad a b) u w * (A.label w v).toMvPolynomial
          else 0) =
        ∑ a : Fin A.size, ∑ b : Fin A.size,
          if A.edge a b = true ∧ bad a b = true then
            A.evalFromToRestrict (fun x y => !bad x y) u a *
              (A.label a b).toMvPolynomial * (if b = v then 1 else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; simp [hbv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have htail : (∑ w : Fin A.size, if A.edge w v = true then
          (∑ a : Fin A.size, ∑ b : Fin A.size,
            if A.edge a b = true ∧ bad a b = true then
              A.evalFromToRestrict (fun x y => !bad x y) u a *
                (A.label a b).toMvPolynomial * A.evalFromTo b w
            else 0) * (A.label w v).toMvPolynomial else 0) =
        ∑ a : Fin A.size, ∑ b : Fin A.size,
          if A.edge a b = true ∧ bad a b = true then
            A.evalFromToRestrict (fun x y => !bad x y) u a *
              (A.label a b).toMvPolynomial *
                (∑ w : Fin A.size, if A.edge w v = true then
                  A.evalFromTo b w * (A.label w v).toMvPolynomial else 0)
          else 0 := by
      have h1 : ∀ w : Fin A.size,
          (if A.edge w v = true then
            (∑ a : Fin A.size, ∑ b : Fin A.size,
              if A.edge a b = true ∧ bad a b = true then
                A.evalFromToRestrict (fun x y => !bad x y) u a *
                  (A.label a b).toMvPolynomial * A.evalFromTo b w
              else 0) * (A.label w v).toMvPolynomial else 0) =
          ∑ a : Fin A.size, ∑ b : Fin A.size,
            if A.edge a b = true ∧ bad a b = true then
              A.evalFromToRestrict (fun x y => !bad x y) u a *
                (A.label a b).toMvPolynomial *
                  (if A.edge w v = true then
                    A.evalFromTo b w * (A.label w v).toMvPolynomial else 0)
            else 0 := by
        intro w
        by_cases hwv : A.edge w v = true
        · simp only [hwv, ↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
        · simp [hwv]
      rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : A.edge a b = true ∧ bad a b = true
      · simp [hab, Finset.mul_sum]
      · simp [hab]
    rw [hdiag, htail, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : A.edge a b = true ∧ bad a b = true
    · simp only [hab, and_self, ↓reduceIte, ← mul_add, ← A.evalFromTo_eq b v]
    · simp [hab]

/-- **First-bad-vertex cut decomposition**: decomposing `evalFromTo u v` by the first vertex
satisfying `bad`. -/
theorem evalFromTo_eq_sum_first_bad_vertex (A : MlABP X F)
    (bad : Fin A.size → Bool) {u : Fin A.size} (hsrc : bad u = false) (v : Fin A.size) :
    A.evalFromTo u v =
      (if bad v = true then 0 else A.evalFromToRestrict (fun _ y => !bad y) u v) +
        ∑ w : Fin A.size, if bad w = true then
          (∑ x : Fin A.size, if A.edge x w = true then
            A.evalFromToRestrict (fun _ y => !bad y) u x * (A.label x w).toMvPolynomial else 0) *
            A.evalFromTo w v
        else 0 := by
  have h := A.evalFromTo_eq_sum_first_bad_edge (fun _ y => bad y) u v
  rw [h]
  have hbadv : bad v = true → A.evalFromToRestrict (fun _ y => !bad y) u v = 0 := by
    intro hbv
    rw [A.evalFromToRestrict_eq]
    have huv : u ≠ v := fun heq => by rw [heq, hbv] at hsrc; exact Bool.noConfusion hsrc
    simp [huv, hbv]
  have hfst : A.evalFromToRestrict (fun _ y => !bad y) u v =
      (if bad v = true then 0 else A.evalFromToRestrict (fun _ y => !bad y) u v) := by
    split_ifs with hbv
    · exact hbadv hbv
    · rfl
  rw [← hfst]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hbw : bad w = true
  · simp only [hbw, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxw : A.edge x w = true <;> simp [hxw]
  · simp [hbw]

/-- If there is no directed path from `u` to `v` using only `keep` edges, then
`evalFromToRestrict keep u v = 0`. -/
theorem evalFromToRestrict_eq_zero_of_no_path (A : MlABP X F)
    (keep : Fin A.size → Fin A.size → Bool) {u v : Fin A.size}
    (hno : ¬ Relation.ReflTransGen (fun a b => A.edge a b = true ∧ keep a b = true) u v) :
    A.evalFromToRestrict keep u v = 0 := by
  induction v using A.wf_edge.induction with
  | h v ih =>
    rw [A.evalFromToRestrict_eq]
    have huv : u ≠ v := fun heq => hno (heq ▸ Relation.ReflTransGen.refl)
    simp only [huv, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · have hnow : ¬ Relation.ReflTransGen (fun a b => A.edge a b = true ∧ keep a b = true) u w :=
        fun hr => hno (hr.tail hw)
      rw [ih w hw.1 hnow, zero_mul]
    · rfl

/-- Variables appearing on some path from `src` to `v`. -/
@[expose] def varsTo (A : MlABP X F) (v : Fin A.size) : Set X :=
  {x | ∃ (p : List (Fin A.size)), IsDagPath A.edge p ∧
    p.head? = some A.src ∧ p.getLast? = some v ∧
    ∃ (i : ℕ) (hi : i + 1 < p.length), (A.label p[i] p[i + 1]).coeff x ≠ 0}

/-- Variables appearing on some path from `v` to `snk`. -/
@[expose] def varsFrom (A : MlABP X F) (v : Fin A.size) : Set X :=
  {x | ∃ (p : List (Fin A.size)), IsDagPath A.edge p ∧
    p.head? = some v ∧ p.getLast? = some A.snk ∧
    ∃ (i : ℕ) (hi : i + 1 < p.length), (A.label p[i] p[i + 1]).coeff x ≠ 0}

private theorem getElem_last_of_getLast?_eq_some {α : Type*} {p : List α} {v : α}
    (h : p.getLast? = some v) (hlen : 0 < p.length) : p[p.length - 1] = v := by
  obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

private theorem exists_dagPath_of_reflTransGen (A : MlABP X F) {u v : Fin A.size}
    (hreach : Relation.ReflTransGen (fun a b => A.edge a b = true) u v) :
    ∃ p : List (Fin A.size), IsDagPath A.edge p ∧
      p.head? = some u ∧ p.getLast? = some v := by
  induction hreach with
  | refl => exact ⟨[u], ⟨by simp, fun i hi => by simp at hi⟩, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp, hph, hpl⟩ := ih
    have hplen : 0 < p.length := List.length_pos_of_ne_nil hp.1
    have hpl' : p[p.length - 1] = b := getElem_last_of_getLast?_eq_some hpl hplen
    refine ⟨p ++ [c], ⟨by simp, fun k hk => ?_⟩, ?_, by simp⟩
    · by_cases hk1 : k + 1 < p.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
        exact hp.2 k hk1
      · have hk_eq : k = p.length - 1 := by simp at hk; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : k + 1 - p.length = 0 := by omega
        simp only [h0, List.getElem_singleton]
        have hpk : p[k] = p[p.length - 1] := by congr 1
        rwa [hpk, hpl']
    · cases p with
      | nil => exact absurd rfl hp.1
      | cons a t => simpa using hph

/-- In any syntactically multilinear ABP, `varsTo v` and `varsFrom v` are disjoint. -/
theorem disjoint_varsTo_varsFrom (A : MlABP X F) (v : Fin A.size) :
    Disjoint (A.varsTo v) (A.varsFrom v) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, hphead, hplast, i, hi, hix⟩ ⟨q, hq, hqhead, hqlast, j, hj, hjx⟩
  have hpne : p ≠ [] := hp.1
  have hqne : q ≠ [] := hq.1
  let r := p ++ q.tail
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hqlen : 0 < q.length := List.length_pos_of_ne_nil hqne
  have hq0 : q[0] = v := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hqhead; rfl
  have hplast' : p[p.length - 1] = v := getElem_last_of_getLast?_eq_some hplast hplen
  have hrpath : IsDagPath A.edge r := by
    refine ⟨by simp [r, hpne], fun k hk => ?_⟩
    have hrlen : r.length = p.length + (q.length - 1) := by simp [r]
    by_cases hk1 : k + 1 < p.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
      exact hp.2 k hk1
    · by_cases hk2 : k + 1 = p.length
      · have hk_eq : k = p.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx : k + 1 - p.length = 0 := by omega
        simp only [hidx, List.getElem_tail, Nat.zero_add]
        have hpk : p[k] = p[p.length - 1] := by congr 1
        rw [hpk, hplast', ← hq0]
        exact hq.2 0 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have h1 : k - p.length + 1 + 1 = k + 1 - p.length + 1 := by omega
        have hqedge := hq.2 (k - p.length + 1) (by omega)
        simpa [h1] using hqedge
  have hj_idx : p.length - 1 + j + 1 < r.length := by simp [r]; omega
  have hne : i ≠ p.length - 1 + j := by omega
  have hri : r[i] = p[i] := List.getElem_append_left (by omega)
  have hri1 : r[i + 1] = p[i + 1] := List.getElem_append_left hi
  have hrj : r[p.length - 1 + j] = q[j] := by
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.add_zero]
      rw [List.getElem_append_left (by omega), hplast', hq0]
    · rw [List.getElem_append_right (by omega), List.getElem_tail]
      congr 1; omega
  have hrj1 : r[p.length - 1 + j + 1] = q[j + 1] := by
    rw [List.getElem_append_right (by omega), List.getElem_tail]
    congr 1; omega
  have hzero := A.syntactic_multilinear r hrpath i (p.length - 1 + j) (by simp [r]; omega)
    hj_idx hne x (by rwa [hri, hri1])
  rw [hrj, hrj1] at hzero
  exact hjx hzero

/-- Every edge `(u, v)` on a `src`-to-`v` path satisfies
`varsTo u ∪ varSet(label u v) ⊆ varsTo v`. -/
theorem varsTo_edge_mono (A : MlABP X F) {u v : Fin A.size} (huv : A.edge u v = true)
    (hreach : Relation.ReflTransGen (fun a b => A.edge a b = true) A.src u) :
    A.varsTo u ⊆ A.varsTo v ∧ (A.label u v).varSet ⊆ A.varsTo v := by
  constructor
  · rintro x ⟨p, hp, hphead, hplast, i, hi, hix⟩
    have hplen : 0 < p.length := List.length_pos_of_ne_nil hp.1
    have hplast' : p[p.length - 1] = u := getElem_last_of_getLast?_eq_some hplast hplen
    refine ⟨p ++ [v], ⟨by simp, fun k hk => ?_⟩, ?_, by simp, i, by simp; omega, ?_⟩
    · by_cases hk1 : k + 1 < p.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
        exact hp.2 k hk1
      · have hk_eq : k = p.length - 1 := by simp at hk; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : k + 1 - p.length = 0 := by omega
        simp only [h0, List.getElem_singleton]
        have hpk : p[k] = p[p.length - 1] := by congr 1
        rwa [hpk, hplast']
    · cases p with
      | nil => exact absurd rfl hp.1
      | cons a t => simpa using hphead
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
      exact hix
  · intro x hx
    obtain ⟨p, hp, hph, hpl⟩ := A.exists_dagPath_of_reflTransGen hreach
    have hplen : 0 < p.length := List.length_pos_of_ne_nil hp.1
    have hpl' : p[p.length - 1] = u := getElem_last_of_getLast?_eq_some hpl hplen
    refine ⟨p ++ [v], ⟨by simp, fun k hk => ?_⟩, ?_, by simp, p.length - 1,
      by simp; omega, ?_⟩
    · by_cases hk1 : k + 1 < p.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
        exact hp.2 k hk1
      · have hk_eq : k = p.length - 1 := by simp at hk; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : k + 1 - p.length = 0 := by omega
        simp only [h0, List.getElem_singleton]
        have hpk : p[k] = p[p.length - 1] := by congr 1
        rwa [hpk, hpl']
    · cases p with
      | nil => exact absurd rfl hp.1
      | cons a t => simpa using hph
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : p.length - 1 + 1 - p.length = 0 := by omega
      simp only [h0, List.getElem_singleton, hpl']
      exact hx

/-- `evalFromToRestrict keep src v` is supported on `varsTo v`. -/
theorem evalFromToRestrict_mem_supported_varsTo (A : MlABP X F)
    (keep : Fin A.size → Fin A.size → Bool) (v : Fin A.size) :
    A.evalFromToRestrict keep A.src v ∈ MvPolynomial.supported F (A.varsTo v) := by
  induction v using A.wf_edge.induction with
  | h v ih =>
    rw [A.evalFromToRestrict_eq]
    refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun w _ => ?_)
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · split_ifs with hw
      · by_cases hreach : Relation.ReflTransGen (fun a b => A.edge a b = true) A.src w
        · have ⟨hsub1, hsub2⟩ := A.varsTo_edge_mono hw.1 hreach
          exact Subalgebra.mul_mem _
            (MvPolynomial.supported_mono hsub1 (ih w hw.1))
            ((A.label w v).toMvPolynomial_mem_supported hsub2)
        · have hno : ¬ Relation.ReflTransGen (fun a b => A.edge a b = true ∧ keep a b = true)
              A.src w :=
            fun hr => hreach (hr.lift id fun _ _ h => h.1)
          rw [A.evalFromToRestrict_eq_zero_of_no_path keep hno, zero_mul]
          exact Subalgebra.zero_mem _
      · exact Subalgebra.zero_mem _

/-- `evalFromTo v snk` is supported on `varsFrom v`. -/
theorem evalFromTo_mem_supported_varsFrom (A : MlABP X F) (v : Fin A.size) :
    A.evalFromTo v A.snk ∈ MvPolynomial.supported F (A.varsFrom v) := by
  induction v using A.wf_edge_rev.induction with
  | h v ih =>
    rw [A.evalFromTo_eq_first]
    refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun w _ => ?_)
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · split_ifs with hvw
      · by_cases hreach : Relation.ReflTransGen (fun a b => A.edge a b = true) w A.snk
        · have hsub1 : (A.label v w).varSet ⊆ A.varsFrom v := by
            intro x hx
            obtain ⟨p, hp, hph, hpl⟩ := A.exists_dagPath_of_reflTransGen hreach
            have hplen : 0 < p.length := List.length_pos_of_ne_nil hp.1
            have hp0 : p[0] = w := by
              obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hph; rfl
            refine ⟨v :: p, ⟨by simp, fun k hk => ?_⟩, rfl, ?_, 0, by simp [hplen], ?_⟩
            · cases k with
              | zero => simpa [hp0] using hvw
              | succ k => exact hp.2 k (by simpa using hk)
            · cases p with
              | nil => exact absurd rfl hp.1
              | cons a t => simpa using hpl
            · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hp0]
              exact hx
          have hsub2 : A.varsFrom w ⊆ A.varsFrom v := by
            rintro x ⟨p, hp, hph, hpl, i, hi, hix⟩
            have hplen : 0 < p.length := List.length_pos_of_ne_nil hp.1
            have hp0 : p[0] = w := by
              obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hph; rfl
            refine ⟨v :: p, ⟨by simp, fun k hk => ?_⟩, rfl, ?_, i + 1, by simpa using hi, by
              simpa using hix⟩
            · cases k with
              | zero => simpa [hp0] using hvw
              | succ k => exact hp.2 k (by simpa using hk)
            · cases p with
              | nil => exact absurd rfl hp.1
              | cons a t => simpa using hpl
          exact Subalgebra.mul_mem _
            ((A.label v w).toMvPolynomial_mem_supported hsub1)
            (MvPolynomial.supported_mono hsub2 (ih w hvw))
        · have hno : ¬ Relation.ReflTransGen (fun a b => A.edge a b = true ∧ true = true)
              w A.snk :=
            fun hr => hreach (hr.lift id fun _ _ h => h.1)
          rw [show A.evalFromTo w A.snk = 0 from
            A.evalFromToRestrict_eq_zero_of_no_path (fun _ _ => true) hno, mul_zero]
          exact Subalgebra.zero_mem _
      · exact Subalgebra.zero_mem _

end MlABP

/-- A `π`-interval mlABP (Section 5.4): a layered mlABP with `n + 1` layers whose vertices are
labelled by `π`-intervals of size equal to their layer index and whose edges from `u` to `v` carry
affine linear labels in the unique variable of `Y_v \ Y_u`. -/
structure IntervalMlABP (X F : Type*) [Fintype X] [DecidableEq X] [CommSemiring F] where
  /-- Variable ordering bijection `π : Fin |X| ≃ X`. -/
  π : Fin (Fintype.card X) ≃ X
  /-- Underlying syntactically multilinear ABP. -/
  abp : MlABP X F
  /-- Layer assignment `0, …, |X|`. -/
  layer : Fin abp.size → Fin (Fintype.card X + 1)
  /-- Interval label `Y_v ∈ ℐ_{X, π}` attached to each vertex `v`. -/
  vset : Fin abp.size → Finset X
  /-- Source lies in layer `0`. -/
  src_layer : layer abp.src = 0
  /-- Sink lies in layer `|X|`. -/
  snk_layer : layer abp.snk = Fin.last (Fintype.card X)
  /-- Every vertex label is a `π`-interval. -/
  vset_mem : ∀ v, vset v ∈ permIntervalSetSystem π
  /-- Layer-`i` vertices have interval labels of cardinality `i`. -/
  vset_card : ∀ v, (vset v).card = (layer v).val
  /-- Every edge goes from layer `i` to layer `i + 1`. -/
  edge_layer : ∀ u v, abp.edge u v = true → (layer v).val = (layer u).val + 1
  /-- Vertex interval labels grow monotonically along edges. -/
  edge_subset : ∀ u v, abp.edge u v = true → vset u ⊆ vset v
  /-- Each edge label uses only variables in `Y_v \ Y_u`. -/
  edge_label_vars : ∀ u v x, abp.edge u v = true →
    (abp.label u v).coeff x ≠ 0 → x ∈ vset v \ vset u

/-- A `Σ_π mlABP` program: a finite sum of interval mlABPs (possibly with different orderings `π`),
with total size equal to the sum of the sizes of its summands (Section 5.4). -/
structure SumIntervalMlABP (X F : Type*) [Fintype X] [DecidableEq X] [CommSemiring F] where
  /-- Summand interval mlABPs. -/
  terms : List (IntervalMlABP X F)

/-- Total size of a `Σ_π mlABP` program (sum of summand sizes). -/
@[expose] def SumIntervalMlABP.size {X F : Type*} [Fintype X] [DecidableEq X] [CommSemiring F]
    (S : SumIntervalMlABP X F) : ℕ :=
  (S.terms.map fun A => A.abp.size).sum

theorem SumIntervalMlABP.size_eq_sum {X F : Type*} [Fintype X] [DecidableEq X] [CommSemiring F]
    (S : SumIntervalMlABP X F) :
    S.size = (S.terms.map fun A => A.abp.size).sum := rfl

/-- Polynomial computed by a `Σ_π mlABP` program. -/
@[expose] noncomputable def SumIntervalMlABP.eval {X F : Type*} [Fintype X] [DecidableEq X]
    [CommSemiring F] (S : SumIntervalMlABP X F) : MvPolynomial X F :=
  (S.terms.map fun A => A.abp.eval).sum

theorem SumIntervalMlABP.eval_eq_sum {X F : Type*} [Fintype X] [DecidableEq X] [CommSemiring F]
    (S : SumIntervalMlABP X F) :
    S.eval = (S.terms.map fun A => A.abp.eval).sum := rfl

/-- Coefficient matrix for set-multilinear polynomials over `X × Fin N` (Section 5.5): rows are
functions `Y → Fin N`, columns are functions `Z → Fin N`, and entry `(r, c)` is the coefficient
of the set-multilinear monomial choosing variable `(x, r x)` for `x ∈ Y` and `(x, c x)` for
`x ∈ Z`. -/
@[expose] noncomputable def smCoeffMatrix {X F : Type*} [Fintype X]
    [CommSemiring F] (N : ℕ) (f : X → Bool) (P : MvPolynomial (X × Fin N) F) :
    Matrix ({x : X // f x = true} → Fin N) ({x : X // f x = false} → Fin N) F :=
  Matrix.of fun r c =>
    P.coeff (∑ x : {x : X // f x = true}, Finsupp.single (x.1, r x) 1 +
      ∑ x : {x : X // f x = false}, Finsupp.single (x.1, c x) 1)

theorem smCoeffMatrix_apply {X F : Type*} [Fintype X] [CommSemiring F]
    (N : ℕ) (f : X → Bool) (P : MvPolynomial (X × Fin N) F)
    (r : {x : X // f x = true} → Fin N) (c : {x : X // f x = false} → Fin N) :
    smCoeffMatrix N f P r c =
      P.coeff (∑ x : {x : X // f x = true}, Finsupp.single (x.1, r x) 1 +
        ∑ x : {x : X // f x = false}, Finsupp.single (x.1, c x) 1) := rfl

/-- A polynomial in `F[X × Fin N]` is set-multilinear if every monomial in its support picks
exactly one variable from each block `{x} × Fin N` (Section 5.5). -/
@[expose] def IsSetMultilinear {X F : Type*} [CommSemiring F] (N : ℕ)
    (P : MvPolynomial (X × Fin N) F) : Prop :=
  ∀ m ∈ P.support, ∀ x : X, ∑ a : Fin N, m (x, a) = 1

/-- A set-multilinear polynomial `P ∈ F[X × Fin N]` is full-rank if `smCoeffMatrix N f P` has rank
`N ^ (|X| / 2)` for every balanced partition `f` of the blocks `X` (Section 5.5). -/
@[expose] def IsSMFullRank {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    (N : ℕ) (P : MvPolynomial (X × Fin N) F) : Prop :=
  IsSetMultilinear N P ∧
    ∀ f : X → Bool, IsBalanced f → (smCoeffMatrix N f P).rank = N ^ (Fintype.card X / 2)

/-- A set-multilinear polynomial `P ∈ F[X × Fin N]` is `(p, ε)`-almost full-rank if a uniformly
random balanced partition `f` satisfies `rank(smCoeffMatrix N f P) ≥ ε · N ^ (|X| / 2)` with
probability at least `p` (Section 5.5). -/
@[expose] def IsSMAlmostFullRank {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    (N : ℕ) (p ε : ℝ) (P : MvPolynomial (X × Fin N) F) : Prop :=
  IsSetMultilinear N P ∧
    p ≤ balancedProb X (fun f =>
      ε * (N : ℝ) ^ (Fintype.card X / 2) ≤ ((smCoeffMatrix N f P).rank : ℝ))

/-- A syntactically set-multilinear ABP over `X × Fin N`: an mlABP whose edges never reuse any
variable block `x ∈ X` along a directed path (Section 5.5). -/
structure SetMultilinearABP (X F : Type*) (N : ℕ) [Fintype X] [CommSemiring F] extends
    MlABP (X × Fin N) F where
  /-- No block `x ∈ X` appears on more than one edge along any directed path. -/
  block_disjoint : ∀ (p : List (Fin size)), IsDagPath edge p →
    ∀ (i j : ℕ) (hi : i + 1 < p.length) (hj : j + 1 < p.length),
      i ≠ j → ∀ (x : X) (a b : Fin N),
        (label p[i] p[i + 1]).coeff (x, a) ≠ 0 →
        (label p[j] p[j + 1]).coeff (x, b) = 0

attribute [nolint defsWithUnderscore]
  ArithFormula.eval ArithFormula.vars ArithFormula.size ArithFormula.leaves
  ArithFormula.IsSyntacticMultilinear AffineLinear.const AffineLinear.coeff
  AffineLinear.toMvPolynomial AffineLinear.varSet IsDagPath MlABP.size MlABP.src MlABP.snk
  MlABP.edge MlABP.label MlABP.evalFromToRestrict MlABP.evalFromTo MlABP.eval MlABP.varsTo
  MlABP.varsFrom IntervalMlABP.π IntervalMlABP.abp IntervalMlABP.layer IntervalMlABP.vset
  SumIntervalMlABP.size SumIntervalMlABP.eval smCoeffMatrix IsSetMultilinear IsSMFullRank
  IsSMAlmostFullRank

end Papers.lipics_ccc_2026_22
