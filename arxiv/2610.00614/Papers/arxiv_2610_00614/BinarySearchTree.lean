module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Gałązka and Hanna Wdowicka, "Total Path
   Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations",
   arXiv:2610.00614 (v1), https://arxiv.org/abs/2610.00614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Random Binary Search Trees: Internal Path Length Moments and Insertion Depth

This module formalizes the sequential binary search tree carrier `BinarySearchTree α`, the uniform
random binary search tree on `Equiv.Perm (Fin n)` with probability measure `bstPermMeasure n`, the
exact expectation and exact variance of the internal path length `bstInternalPathLength n`, its
quadratic asymptotic variance `(7 - 2 * Real.pi ^ 2 / 3) * n ^ 2`, and the probability generating
function of the last insertion depth `bstLastInsertionDepth n`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.00614».BinarySearchTree`: inductive binary search tree carrier with
  `insertKey`, `ofList`, `size`, `internalPathLength`, `keyDepth`, and `mapOrderIso`.
* `Papers.«arxiv-2610.00614».BinarySearchTree.size_ofList`,
  `Papers.«arxiv-2610.00614».BinarySearchTree.internalPathLength_ofList_eq_sum_keyDepth`,
  `Papers.«arxiv-2610.00614».BinarySearchTree.ofList_cons`,
  `Papers.«arxiv-2610.00614».BinarySearchTree.mapOrderIso_ofList`: structural and order-isomorphism
  invariance properties of sequentially constructed binary search trees.
* `Papers.«arxiv-2610.00614».bstPermMeasure`, `Papers.«arxiv-2610.00614».bstOfPerm`,
  `Papers.«arxiv-2610.00614».bstInternalPathLength`,
  `Papers.«arxiv-2610.00614».bstLastInsertionDepth`: uniform permutation probability space and
  random binary search tree observables.
* `Papers.«arxiv-2610.00614».integral_bstInternalPathLength`: exact expected internal path length
  `2 * (n + 1) * H_n - 4 * n`.
* `Papers.«arxiv-2610.00614».variance_bstInternalPathLength`: exact internal path length variance
  `7 * n ^ 2 - 4 * (n + 1) ^ 2 * H_n^{(2)} - 2 * (n + 1) * H_n + 13 * n`.
* `Papers.«arxiv-2610.00614».tendsto_variance_bstInternalPathLength_div_sq`,
  `Papers.«arxiv-2610.00614».variance_bstInternalPathLength_isEquivalent`: asymptotic variance
  `(7 - 2 * π ^ 2 / 3) * n ^ 2`.
* `Papers.«arxiv-2610.00614».integral_zpow_bstLastInsertionDepth`: probability generating function
  of the last insertion depth in a uniform random binary search tree.

## Source correspondence

* Section 8 (`Section 8.1`, "Same mean as a random BST, different fluctuations"):
  * Eq. (48): `Papers.arxiv_2610_00614.integral_bstInternalPathLength`.
  * Eq. (49): `Papers.arxiv_2610_00614.variance_bstInternalPathLength`,
    `Papers.arxiv_2610_00614.tendsto_variance_bstInternalPathLength_div_sq`,
    `Papers.arxiv_2610_00614.variance_bstInternalPathLength_isEquivalent`.
  * Corollary 8.3 (random BST benchmark inputs and insertion-depth marginal law):
    `Papers.arxiv_2610_00614.integral_zpow_bstLastInsertionDepth`.
-/

public section

namespace Papers.arxiv_2610_00614

open scoped Asymptotics

/-! ### 1. Inductive Binary Search Tree Carrier and Root-Split Structure -/

/-- Rooted binary search tree storing keys of type `α` at internal nodes. -/
inductive BinarySearchTree (α : Type*) where
  /-- The empty binary search tree with zero stored keys. -/
  | empty : BinarySearchTree α
  /-- An internal node with left subtree `left`, stored `key`, and right subtree `right`. -/
  | node (left : BinarySearchTree α) (key : α) (right : BinarySearchTree α) : BinarySearchTree α
  deriving DecidableEq, Repr

namespace BinarySearchTree

section Structural

variable {α β : Type*}

/-- Number of internal nodes stored in a binary search tree. -/
def size : BinarySearchTree α → ℕ
  | empty => 0
  | node l _ r => 1 + l.size + r.size

/-- Definitional unfolding of `BinarySearchTree.size`. -/
theorem size_def (t : BinarySearchTree α) :
    t.size = match t with | empty => 0 | node l _ r => 1 + l.size + r.size := by cases t <;> rfl

@[simp, grind =] theorem size_empty : (empty : BinarySearchTree α).size = 0 := by rfl
@[simp, grind =] theorem size_node (l : BinarySearchTree α) (k : α) (r : BinarySearchTree α) :
    (node l k r).size = 1 + l.size + r.size := by rfl

/-- Internal path length of a binary search tree, where the root has depth `0`. -/
def internalPathLength : BinarySearchTree α → ℕ
  | empty => 0
  | node l _ r => l.internalPathLength + r.internalPathLength + l.size + r.size

/-- Definitional unfolding of `BinarySearchTree.internalPathLength`. -/
theorem internalPathLength_def (t : BinarySearchTree α) :
    t.internalPathLength = match t with
      | empty => 0
      | node l _ r => l.internalPathLength + r.internalPathLength + l.size + r.size := by
  cases t <;> rfl

@[simp, grind =] theorem internalPathLength_empty :
    (empty : BinarySearchTree α).internalPathLength = 0 := by rfl
@[simp, grind =] theorem internalPathLength_node
    (l : BinarySearchTree α) (k : α) (r : BinarySearchTree α) :
    (node l k r).internalPathLength =
      l.internalPathLength + r.internalPathLength + l.size + r.size := by rfl

private def map (f : α → β) : BinarySearchTree α → BinarySearchTree β
  | empty => empty
  | node l k r => node (l.map f) (f k) (r.map f)

@[simp] private lemma map_empty (f : α → β) : (empty : BinarySearchTree α).map f = empty := rfl
@[simp] private lemma map_node (f : α → β) (l : BinarySearchTree α) (k : α)
    (r : BinarySearchTree α) : (node l k r).map f = node (l.map f) (f k) (r.map f) := rfl

@[simp] private lemma size_map (f : α → β) (t : BinarySearchTree α) : (t.map f).size = t.size := by
  induction t with | empty => rfl | node l _ r ihl ihr => simp [ihl, ihr]

@[simp] private lemma internalPathLength_map (f : α → β) (t : BinarySearchTree α) :
    (t.map f).internalPathLength = t.internalPathLength := by
  induction t with | empty => rfl | node l _ r ihl ihr => simp [ihl, ihr]

/-- Relabeling of a binary search tree along an order isomorphism `α ≃o β`. -/
def mapOrderIso [Preorder α] [Preorder β] (e : α ≃o β) (t : BinarySearchTree α) :
    BinarySearchTree β := t.map e

/-- Definitional unfolding of `BinarySearchTree.mapOrderIso`. -/
theorem mapOrderIso_def [Preorder α] [Preorder β] (e : α ≃o β) (t : BinarySearchTree α) :
    t.mapOrderIso e = match t with
      | empty => empty
      | node l k r => node (l.mapOrderIso e) (e k) (r.mapOrderIso e) := by cases t <;> rfl

@[simp, grind =] theorem mapOrderIso_empty [Preorder α] [Preorder β] (e : α ≃o β) :
    (empty : BinarySearchTree α).mapOrderIso e = empty := by rfl
@[simp, grind =] theorem mapOrderIso_node [Preorder α] [Preorder β] (e : α ≃o β)
    (l : BinarySearchTree α) (k : α) (r : BinarySearchTree α) :
    (node l k r).mapOrderIso e = node (l.mapOrderIso e) (e k) (r.mapOrderIso e) := by rfl
@[simp, grind =] theorem size_mapOrderIso [Preorder α] [Preorder β] (e : α ≃o β)
    (t : BinarySearchTree α) : (t.mapOrderIso e).size = t.size := size_map e t
@[simp, grind =] theorem internalPathLength_mapOrderIso [Preorder α] [Preorder β] (e : α ≃o β)
    (t : BinarySearchTree α) : (t.mapOrderIso e).internalPathLength = t.internalPathLength :=
  internalPathLength_map e t

end Structural

section LinearOrder

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Sequential binary search tree insertion of a key `x` into `t` (ignoring duplicate keys). -/
def insertKey (t : BinarySearchTree α) (x : α) : BinarySearchTree α :=
  match t with
  | empty => node empty x empty
  | node l k r =>
    if x < k then node (l.insertKey x) k r
    else if k < x then node l k (r.insertKey x)
    else node l k r

/-- Definitional unfolding of `BinarySearchTree.insertKey`. -/
theorem insertKey_def (t : BinarySearchTree α) (x : α) :
    t.insertKey x = match t with
      | empty => node empty x empty
      | node l k r =>
        if x < k then node (l.insertKey x) k r
        else if k < x then node l k (r.insertKey x)
        else node l k r := by cases t <;> rfl

@[simp, grind =] theorem insertKey_empty (x : α) :
    (empty : BinarySearchTree α).insertKey x = node empty x empty := by rfl
@[simp, grind =] theorem insertKey_node (l : BinarySearchTree α) (k : α) (r : BinarySearchTree α)
    (x : α) : (node l k r).insertKey x =
      if x < k then node (l.insertKey x) k r
      else if k < x then node l k (r.insertKey x)
      else node l k r := by rfl

/-- Binary search tree constructed by sequentially inserting the keys of `xs` from left to right. -/
def ofList (xs : List α) : BinarySearchTree α := xs.foldl insertKey empty

/-- Definitional unfolding of `BinarySearchTree.ofList`. -/
theorem ofList_def (xs : List α) : ofList xs = xs.foldl insertKey empty := by rfl

@[simp, grind =] theorem ofList_nil : (ofList ([] : List α)) = empty := by rfl
@[simp, grind =] theorem ofList_singleton (x : α) : ofList [x] = node empty x empty := by rfl

/-- Search depth of a key `x` in `t`, with root depth `0`. -/
def keyDepth : BinarySearchTree α → α → ℕ
  | empty, _ => 0
  | node l k r, x =>
    if x < k then 1 + l.keyDepth x
    else if k < x then 1 + r.keyDepth x
    else 0

/-- Definitional unfolding of `BinarySearchTree.keyDepth`. -/
theorem keyDepth_def (t : BinarySearchTree α) (x : α) :
    t.keyDepth x = match t with
      | empty => 0
      | node l k r =>
        if x < k then 1 + l.keyDepth x
        else if k < x then 1 + r.keyDepth x
        else 0 := by cases t <;> rfl

@[simp, grind =] theorem keyDepth_empty (x : α) : (empty : BinarySearchTree α).keyDepth x = 0 := by
  rfl
@[simp, grind =] theorem keyDepth_node (l : BinarySearchTree α) (k : α) (r : BinarySearchTree α)
    (x : α) : (node l k r).keyDepth x =
      if x < k then 1 + l.keyDepth x
      else if k < x then 1 + r.keyDepth x
      else 0 := by rfl

private lemma foldl_insertKey_node (r : α) (rest : List α) (l right : BinarySearchTree α) :
    rest.foldl insertKey (node l r right) =
      node ((rest.filter (· < r)).foldl insertKey l) r
        ((rest.filter (r < ·)).foldl insertKey right) := by
  induction rest generalizing l right with
  | nil => rfl
  | cons x xs ih =>
    rcases lt_trichotomy x r with hlt | rfl | hgt
    · simp [hlt, asymm hlt, ih]
    · simp [ih]
    · simp [asymm hgt, hgt, ih]

/-- **Root-split decomposition** of a sequentially constructed binary search tree: the first key `r`
becomes the root, and the left and right subtrees are sequentially constructed from the subsequences
of `rest` strictly less than `r` and strictly greater than `r`. -/
theorem ofList_cons (r : α) (rest : List α) :
    ofList (r :: rest) =
      node (ofList (rest.filter (· < r))) r (ofList (rest.filter (r < ·))) := by
  simpa [ofList] using foldl_insertKey_node r rest empty empty

private lemma map_insertKey_of_orderEmbedding (e : α ↪o β) (t : BinarySearchTree α) (x : α) :
    (t.insertKey x).map e = (t.map e).insertKey (e x) := by
  induction t with
  | empty => rfl
  | node l k r ihl ihr =>
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · simp [hlt, e.lt_iff_lt.mpr hlt, ihl]
    · simp
    · have he : e k < e x := e.lt_iff_lt.mpr hgt
      simp [hgt, asymm hgt, he, asymm he, ihr]

private lemma map_ofList_of_orderEmbedding (e : α ↪o β) (xs : List α) :
    (ofList xs).map e = ofList (xs.map e) := by
  have hfold : ∀ (ys : List α) (acc : BinarySearchTree α),
      (ys.foldl insertKey acc).map e = (ys.map e).foldl insertKey (acc.map e) := by
    intro ys; induction ys with
    | nil => intro _; rfl
    | cons y ys ih => intro acc; simp [List.foldl_cons, ih, map_insertKey_of_orderEmbedding]
  simpa [ofList] using hfold xs empty

@[simp] private lemma keyDepth_map_of_orderEmbedding (e : α ↪o β) (t : BinarySearchTree α)
    (x : α) : (t.map e).keyDepth (e x) = t.keyDepth x := by
  induction t with
  | empty => rfl
  | node l k r ihl ihr =>
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · simp [hlt, e.lt_iff_lt.mpr hlt, ihl]
    · simp
    · have he : e k < e x := e.lt_iff_lt.mpr hgt
      simp [hgt, asymm hgt, he, asymm he, ihr]

/-- `BinarySearchTree.mapOrderIso` commutes with `BinarySearchTree.insertKey`. -/
@[simp, grind =] theorem mapOrderIso_insertKey (e : α ≃o β) (t : BinarySearchTree α) (x : α) :
    (t.insertKey x).mapOrderIso e = (t.mapOrderIso e).insertKey (e x) :=
  map_insertKey_of_orderEmbedding e.toOrderEmbedding t x

/-- `BinarySearchTree.mapOrderIso` commutes with `BinarySearchTree.ofList`. -/
@[simp, grind =] theorem mapOrderIso_ofList (e : α ≃o β) (xs : List α) :
    (ofList xs).mapOrderIso e = ofList (xs.map e) :=
  map_ofList_of_orderEmbedding e.toOrderEmbedding xs

/-- `BinarySearchTree.mapOrderIso` preserves `BinarySearchTree.keyDepth`. -/
@[simp, grind =] theorem keyDepth_mapOrderIso (e : α ≃o β) (t : BinarySearchTree α) (x : α) :
    (t.mapOrderIso e).keyDepth (e x) = t.keyDepth x :=
  keyDepth_map_of_orderEmbedding e.toOrderEmbedding t x

private lemma length_filter_lt_add_length_filter_gt {r : α} {rest : List α} (hr : r ∉ rest) :
    (rest.filter (· < r)).length + (rest.filter (r < ·)).length = rest.length := by
  induction rest with
  | nil => rfl
  | cons x xs ih =>
    have hxr : x ≠ r := fun h ↦ hr (by simp [h])
    have hrec := ih (fun h ↦ hr (by simp [h]))
    rcases lt_or_gt_of_ne hxr with hlt | hgt
    · have hnotgt : ¬ r < x := asymm hlt
      simp only [List.filter_cons, decide_eq_true_eq, hlt, ↓reduceIte, hnotgt, List.length_cons]
      omega
    · have hnotlt : ¬ x < r := asymm hgt
      simp only [List.filter_cons, decide_eq_true_eq, hnotlt, ↓reduceIte, hgt, List.length_cons]
      omega

/-- The size of a binary search tree built from a duplicate-free list `xs` equals `xs.length`. -/
theorem size_ofList {xs : List α} (hxs : xs.Nodup) : (ofList xs).size = xs.length := by
  have hstrong : ∀ m : ℕ, ∀ ys : List α, ys.length ≤ m → ys.Nodup →
      (ofList ys).size = ys.length := by
    intro m; induction m with
    | zero => intro ys hlen _; cases ys with | nil => rfl | cons _ _ => simp at hlen
    | succ m ih =>
      intro ys hlen hnodup; cases ys with
      | nil => rfl
      | cons r rest =>
        rw [List.nodup_cons] at hnodup
        have hlen_rest : rest.length ≤ m := by simpa using hlen
        rw [ofList_cons, size_node,
          ih _ ((List.length_filter_le _ rest).trans hlen_rest) (hnodup.2.filter _),
          ih _ ((List.length_filter_le _ rest).trans hlen_rest) (hnodup.2.filter _)]
        have hsum := length_filter_lt_add_length_filter_gt hnodup.1
        simp only [List.length_cons]; omega
  exact hstrong xs.length xs le_rfl hxs

/-- For any duplicate-free list `xs`, the recursively defined `internalPathLength` of `ofList xs`
equals the sum of `keyDepth` over all stored keys `xs.toFinset`. -/
theorem internalPathLength_ofList_eq_sum_keyDepth {xs : List α} (hxs : xs.Nodup) :
    (ofList xs).internalPathLength = ∑ x ∈ xs.toFinset, (ofList xs).keyDepth x := by
  have hstrong : ∀ m : ℕ, ∀ ys : List α, ys.length ≤ m → ys.Nodup →
      (ofList ys).internalPathLength = ∑ x ∈ ys.toFinset, (ofList ys).keyDepth x := by
    intro m; induction m with
    | zero => intro ys hlen _; cases ys with | nil => simp | cons _ _ => simp at hlen
    | succ m ih =>
      intro ys hlen hnodup; cases ys with
      | nil => simp
      | cons r rest =>
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨hr_not_mem, hnodup_rest⟩
        have hlen_rest : rest.length ≤ m := by simpa using hlen
        let xsL := rest.filter (· < r)
        let xsR := rest.filter (r < ·)
        have hnodupL : xsL.Nodup := hnodup_rest.filter _
        have hnodupR : xsR.Nodup := hnodup_rest.filter _
        have hr_not_fin : r ∉ rest.toFinset := by simpa using hr_not_mem
        have hdisj : Disjoint xsL.toFinset xsR.toFinset := by
          rw [Finset.disjoint_left]; intro x hxL hxR
          simp only [xsL, xsR, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hxL hxR
          exact asymm hxL.2 hxR.2
        have hunion : xsL.toFinset ∪ xsR.toFinset = rest.toFinset := by
          ext x
          simp only [Finset.mem_union, List.mem_toFinset, xsL, xsR, List.mem_filter,
            decide_eq_true_eq]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
          have hxr : x ≠ r := by rintro rfl; exact hr_not_mem hx
          exact (lt_or_gt_of_ne hxr).imp (fun hlt ↦ ⟨hx, hlt⟩) (fun hgt ↦ ⟨hx, hgt⟩)
        rw [List.toFinset_cons, Finset.sum_insert hr_not_fin, ofList_cons]
        change (node (ofList xsL) r (ofList xsR)).internalPathLength =
          (node (ofList xsL) r (ofList xsR)).keyDepth r +
            ∑ x ∈ rest.toFinset, (node (ofList xsL) r (ofList xsR)).keyDepth x
        rw [show (node (ofList xsL) r (ofList xsR)).keyDepth r = 0 by simp,
          zero_add, ← hunion, Finset.sum_union hdisj]
        have hsumL : ∑ x ∈ xsL.toFinset, (node (ofList xsL) r (ofList xsR)).keyDepth x =
            (ofList xsL).size + (ofList xsL).internalPathLength := by
          have hcongr : ∑ x ∈ xsL.toFinset, (node (ofList xsL) r (ofList xsR)).keyDepth x =
              ∑ x ∈ xsL.toFinset, (1 + (ofList xsL).keyDepth x) :=
            Finset.sum_congr rfl fun x hx ↦ by
              simp only [xsL, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
              simp [hx.2]
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            List.card_toFinset, hnodupL.dedup, ← size_ofList hnodupL,
            ih xsL ((List.length_filter_le _ rest).trans hlen_rest) hnodupL]
        have hsumR : ∑ x ∈ xsR.toFinset, (node (ofList xsL) r (ofList xsR)).keyDepth x =
            (ofList xsR).size + (ofList xsR).internalPathLength := by
          have hcongr : ∑ x ∈ xsR.toFinset, (node (ofList xsL) r (ofList xsR)).keyDepth x =
              ∑ x ∈ xsR.toFinset, (1 + (ofList xsR).keyDepth x) :=
            Finset.sum_congr rfl fun x hx ↦ by
              simp only [xsR, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
              simp [asymm hx.2, hx.2]
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            List.card_toFinset, hnodupR.dedup, ← size_ofList hnodupR,
            ih xsR ((List.length_filter_le _ rest).trans hlen_rest) hnodupR]
        rw [hsumL, hsumR, internalPathLength_node]; omega
  exact hstrong xs.length xs le_rfl hxs

end LinearOrder

end BinarySearchTree

/-! ### 2. Uniform Random BST Probability Space on `Equiv.Perm (Fin n)` -/

/-- Discrete sigma-algebra on permutations `Equiv.Perm (Fin n)`, scoped to this paper's namespace.
-/
scoped instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Singleton sets are measurable in `Equiv.Perm (Fin n)`, scoped to this paper's namespace. -/
scoped instance instMeasurableSingletonClassPermFin (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

private noncomputable def uniformPermPMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card (Equiv.Perm (Fin n)) : ENNReal))⁻¹) (by
    simp [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel, Fintype.card_ne_zero])

/-- Uniform probability measure on `Equiv.Perm (Fin n)`. -/
noncomputable def bstPermMeasure (n : ℕ) : MeasureTheory.Measure (Equiv.Perm (Fin n)) :=
  (uniformPermPMF n).toMeasure

/-- The uniform measure `bstPermMeasure n` on `Equiv.Perm (Fin n)` is a probability measure. -/
instance instIsProbabilityMeasureBstPermMeasure (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (bstPermMeasure n) := by
  unfold bstPermMeasure; infer_instance

/-- Singleton mass of any permutation `σ : Equiv.Perm (Fin n)` under `bstPermMeasure n`. -/
@[simp, grind =] theorem bstPermMeasure_singleton (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    bstPermMeasure n {σ} = ((n.factorial : ENNReal))⁻¹ := by
  rw [bstPermMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ)]
  simp [uniformPermPMF, Fintype.card_perm]

/-- Integration against `bstPermMeasure n` is the uniform average over `Equiv.Perm (Fin n)`. -/
theorem integral_bstPermMeasure (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    ∫ σ, f σ ∂(bstPermMeasure n) = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f σ := by
  rw [bstPermMeasure, PMF.integral_eq_sum]
  simp [uniformPermPMF, Fintype.card_perm, Finset.mul_sum]

/-- Variance under `bstPermMeasure n` is the uniform average of squared deviations over
`Equiv.Perm (Fin n)`. -/
theorem variance_bstPermMeasure (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    ProbabilityTheory.variance f (bstPermMeasure n) =
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), (f σ - ∫ τ, f τ ∂(bstPermMeasure n)) ^ 2 := by
  rw [ProbabilityTheory.variance_eq_integral (Measurable.of_discrete (f := f)).aemeasurable,
    integral_bstPermMeasure]

/-- Binary search tree generated by sequentially inserting `(σ 0, σ 1, …, σ (n - 1))`. -/
def bstOfPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : BinarySearchTree (Fin n) :=
  BinarySearchTree.ofList (List.ofFn σ)

/-- Definitional unfolding of `bstOfPerm`. -/
theorem bstOfPerm_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    bstOfPerm n σ = BinarySearchTree.ofList (List.ofFn σ) := by rfl

@[simp, grind =] theorem size_bstOfPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (bstOfPerm n σ).size = n := by
  simpa [bstOfPerm] using BinarySearchTree.size_ofList (List.nodup_ofFn.mpr σ.injective)

/-- Real-valued internal path length of the binary search tree generated by `σ`. -/
def bstInternalPathLength (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((bstOfPerm n σ).internalPathLength : ℝ)

/-- Definitional unfolding of `bstInternalPathLength`. -/
theorem bstInternalPathLength_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    bstInternalPathLength n σ = ((bstOfPerm n σ).internalPathLength : ℝ) := by rfl

@[simp, grind =] theorem bstInternalPathLength_zero (σ : Equiv.Perm (Fin 0)) :
    bstInternalPathLength 0 σ = 0 := by simp [bstInternalPathLength, bstOfPerm]
@[simp, grind =] theorem bstInternalPathLength_one (σ : Equiv.Perm (Fin 1)) :
    bstInternalPathLength 1 σ = 0 := by simp [bstInternalPathLength, bstOfPerm]

/-- Insertion depth of the last inserted key `σ ⟨n - 1, _⟩` (with value `0` for `n = 0`). -/
def bstLastInsertionDepth (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  if h : 0 < n then (bstOfPerm n σ).keyDepth (σ ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩) else 0

/-- Definitional unfolding of `bstLastInsertionDepth`. -/
theorem bstLastInsertionDepth_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    bstLastInsertionDepth n σ =
      if h : 0 < n then (bstOfPerm n σ).keyDepth (σ ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩) else 0 := by
  rfl

@[simp, grind =] theorem bstLastInsertionDepth_zero (σ : Equiv.Perm (Fin 0)) :
    bstLastInsertionDepth 0 σ = 0 := by rfl
@[simp, grind =] theorem bstLastInsertionDepth_one (σ : Equiv.Perm (Fin 1)) :
    bstLastInsertionDepth 1 σ = 0 := by simp [bstLastInsertionDepth, bstOfPerm]

/-! ### 3. Root-Split Permutation Bijection -/

private def keyLEmb {n : ℕ} (r : Fin (n + 1)) : Fin r.val ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨j.val, Nat.lt_trans j.isLt r.isLt⟩) (fun _ _ h ↦ h)

private def keyREmb {n : ℕ} (r : Fin (n + 1)) : Fin (n - r.val) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨r.val + 1 + j.val, by omega⟩) (fun a b h ↦ by
    change r.val + 1 + a.val < r.val + 1 + b.val; exact Nat.add_lt_add_left h (r.val + 1))

private def leftPosFinset (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ σ i.succ < σ 0)

private lemma card_leftPosFinset (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (leftPosFinset n σ).card = (σ 0).val := by
  have hbij : (leftPosFinset n σ).card =
      (Finset.univ.filter (fun y : Fin (n + 1) ↦ y < σ 0)).card := by
    refine Finset.card_bij (fun i _ ↦ σ i.succ) (fun i hi ↦ by simpa [leftPosFinset] using hi)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ (σ.injective h)) ?_
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hx0 : σ.symm y ≠ 0 := fun h0 ↦
      (ne_of_lt hy) (by simpa [h0] using (σ.apply_symm_apply y).symm)
    rcases Fin.exists_succ_eq.mpr hx0 with ⟨i, hi⟩
    have hσi : σ i.succ = y := by simpa [← hi] using σ.apply_symm_apply y
    exact ⟨i, by simp [leftPosFinset, hσi, hy], hσi⟩
  have htarget : Finset.univ.filter (fun y : Fin (n + 1) ↦ y < σ 0) =
      Finset.univ.map (keyLEmb (σ 0)).toEmbedding := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hy ↦ ⟨⟨y.val, hy⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, htarget, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_compl_leftPosFinset (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (leftPosFinset n σ)ᶜ.card = n - (σ 0).val := by
  rw [Finset.card_compl, Fintype.card_fin, card_leftPosFinset]

private lemma root_lt_of_mem_compl_leftPosFinset {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    {i : Fin n} (hi : i ∈ (leftPosFinset n σ)ᶜ) : σ 0 < σ i.succ := by
  simp only [Finset.mem_compl, leftPosFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    not_lt] at hi
  exact lt_of_le_of_ne hi (fun h ↦ Fin.succ_ne_zero i (σ.injective h.symm))

private noncomputable def leftSubPerm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (σ 0).val) :=
  let S := leftPosFinset n σ
  let hS := card_leftPosFinset n σ
  Equiv.ofBijective
    (fun j : Fin (σ 0).val ↦
      ⟨(σ (S.orderIsoOfFin hS j).1.succ).val, by
        have hmem := (S.orderIsoOfFin hS j).2
        dsimp only [S, leftPosFinset] at hmem
        exact (Finset.mem_filter.mp hmem).2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun j₁ j₂ h ↦ by
        have hval : (σ (S.orderIsoOfFin hS j₁).1.succ).val =
            (σ (S.orderIsoOfFin hS j₂).1.succ).val :=
          congrArg (Fin.val : Fin (σ 0).val → ℕ) h
        exact (S.orderIsoOfFin hS).injective
          (Subtype.ext (Fin.succ_injective _ (σ.injective (Fin.ext hval)))), rfl⟩)

private lemma keyLEmb_leftSubPerm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (σ 0).val) :
    keyLEmb (σ 0) (leftSubPerm n σ j) =
      σ ((leftPosFinset n σ).orderIsoOfFin (card_leftPosFinset n σ) j).1.succ := Fin.ext rfl

private noncomputable def rightSubPerm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n - (σ 0).val)) :=
  let Sc := (leftPosFinset n σ)ᶜ
  let hSc := card_compl_leftPosFinset n σ
  Equiv.ofBijective
    (fun j : Fin (n - (σ 0).val) ↦
      ⟨(σ (Sc.orderIsoOfFin hSc j).1.succ).val - ((σ 0).val + 1), by
        have hgt : (σ 0).val < (σ (Sc.orderIsoOfFin hSc j).1.succ).val :=
          root_lt_of_mem_compl_leftPosFinset (Sc.orderIsoOfFin hSc j).2
        have hlt := (σ (Sc.orderIsoOfFin hSc j).1.succ).isLt
        omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun j₁ j₂ h ↦ by
        have hgt₁ : (σ 0).val < (σ (Sc.orderIsoOfFin hSc j₁).1.succ).val :=
          root_lt_of_mem_compl_leftPosFinset (Sc.orderIsoOfFin hSc j₁).2
        have hgt₂ : (σ 0).val < (σ (Sc.orderIsoOfFin hSc j₂).1.succ).val :=
          root_lt_of_mem_compl_leftPosFinset (Sc.orderIsoOfFin hSc j₂).2
        have hval : (σ (Sc.orderIsoOfFin hSc j₁).1.succ).val - ((σ 0).val + 1) =
            (σ (Sc.orderIsoOfFin hSc j₂).1.succ).val - ((σ 0).val + 1) := congrArg Fin.val h
        have hfin : σ (Sc.orderIsoOfFin hSc j₁).1.succ = σ (Sc.orderIsoOfFin hSc j₂).1.succ :=
          Fin.ext (by omega)
        exact (Sc.orderIsoOfFin hSc).injective
          (Subtype.ext (Fin.succ_injective _ (σ.injective hfin))), rfl⟩)

private lemma keyREmb_rightSubPerm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (j : Fin (n - (σ 0).val)) :
    keyREmb (σ 0) (rightSubPerm n σ j) =
      σ ((leftPosFinset n σ)ᶜ.orderIsoOfFin (card_compl_leftPosFinset n σ) j).1.succ := by
  have hgt : (σ 0).val <
      (σ ((leftPosFinset n σ)ᶜ.orderIsoOfFin (card_compl_leftPosFinset n σ) j).1.succ).val :=
    root_lt_of_mem_compl_leftPosFinset
      ((leftPosFinset n σ)ᶜ.orderIsoOfFin (card_compl_leftPosFinset n σ) j).2
  apply Fin.ext
  change (σ 0).val + 1 +
      ((σ ((leftPosFinset n σ)ᶜ.orderIsoOfFin (card_compl_leftPosFinset n σ) j).1.succ).val -
        ((σ 0).val + 1)) =
    (σ ((leftPosFinset n σ)ᶜ.orderIsoOfFin (card_compl_leftPosFinset n σ) j).1.succ).val
  omega

private lemma filter_ofFn_eq_ofFn_orderIsoOfFin {α : Type*} {n k : ℕ} (g : Fin n → α)
    (p : α → Bool) (S : Finset (Fin n)) (hS_eq : S = Finset.univ.filter (fun i ↦ p (g i)))
    (hS : S.card = k) :
    (List.ofFn g).filter p = List.ofFn (fun j : Fin k ↦ g (S.orderIsoOfFin hS j).1) := by
  have hidx : (List.finRange n).filter (p ∘ g) =
      List.ofFn (fun j : Fin k ↦ (S.orderIsoOfFin hS j).1) := by
    have hp₁ : ((List.finRange n).filter (p ∘ g)).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n).filter _
    have hp₂ : (List.ofFn (fun j : Fin k ↦ (S.orderIsoOfFin hS j).1)).Pairwise (· < ·) :=
      List.pairwise_ofFn.mpr fun _ _ hab ↦ (S.orderIsoOfFin hS).strictMono hab
    have hperm : ((List.finRange n).filter (p ∘ g)).Perm
        (List.ofFn (fun j : Fin k ↦ (S.orderIsoOfFin hS j).1)) := by
      rw [List.perm_ext_iff_of_nodup (hp₁.imp ne_of_lt) (hp₂.imp ne_of_lt)]
      intro i
      simp only [List.mem_filter, List.mem_finRange, true_and, Function.comp_apply, List.mem_ofFn]
      refine ⟨fun hi ↦ ?_, ?_⟩
      · have hiS : i ∈ S := by simp [hS_eq, hi]
        exact ⟨(S.orderIsoOfFin hS).symm ⟨i, hiS⟩,
          congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨i, hiS⟩)⟩
      · rintro ⟨j, rfl⟩
        have hjS : (S.orderIsoOfFin hS j).1 ∈ Finset.univ.filter (fun i ↦ p (g i)) :=
          hS_eq ▸ (S.orderIsoOfFin hS j).2
        exact (Finset.mem_filter.mp hjS).2
    exact hperm.eq_of_pairwise' (hp₁.imp le_of_lt) (hp₂.imp le_of_lt)
  rw [List.ofFn_eq_map, List.filter_map, hidx, List.map_ofFn]; rfl

private lemma bstOfPerm_succ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    bstOfPerm (n + 1) σ =
      BinarySearchTree.node
        ((bstOfPerm (σ 0).val (leftSubPerm n σ)).map (keyLEmb (σ 0)))
        (σ 0)
        ((bstOfPerm (n - (σ 0).val) (rightSubPerm n σ)).map (keyREmb (σ 0))) := by
  rw [bstOfPerm, List.ofFn_succ, BinarySearchTree.ofList_cons]
  have hL : (List.ofFn (fun i : Fin n ↦ σ i.succ)).filter (· < σ 0) =
      (List.ofFn (leftSubPerm n σ)).map (keyLEmb (σ 0)) := by
    rw [filter_ofFn_eq_ofFn_orderIsoOfFin (fun i : Fin n ↦ σ i.succ) (fun y ↦ decide (y < σ 0))
      (leftPosFinset n σ) (by ext i; simp [leftPosFinset]) (card_leftPosFinset n σ), List.map_ofFn]
    exact congrArg List.ofFn (funext fun j ↦ (keyLEmb_leftSubPerm n σ j).symm)
  have hR_set : (leftPosFinset n σ)ᶜ = Finset.univ.filter (fun i : Fin n ↦ σ 0 < σ i.succ) := by
    ext i; simp only [Finset.mem_compl, leftPosFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ root_lt_of_mem_compl_leftPosFinset (by simpa [leftPosFinset] using hi),
      fun hi ↦ asymm hi⟩
  have hR : (List.ofFn (fun i : Fin n ↦ σ i.succ)).filter (σ 0 < ·) =
      (List.ofFn (rightSubPerm n σ)).map (keyREmb (σ 0)) := by
    rw [filter_ofFn_eq_ofFn_orderIsoOfFin (fun i : Fin n ↦ σ i.succ) (fun y ↦ decide (σ 0 < y))
      (leftPosFinset n σ)ᶜ (by simpa using hR_set) (card_compl_leftPosFinset n σ), List.map_ofFn]
    exact congrArg List.ofFn (funext fun j ↦ (keyREmb_rightSubPerm n σ j).symm)
  rw [hL, hR, ← BinarySearchTree.map_ofList_of_orderEmbedding,
    ← BinarySearchTree.map_ofList_of_orderEmbedding]; rfl

private lemma bstInternalPathLength_succ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    bstInternalPathLength (n + 1) σ =
      (n : ℝ) + bstInternalPathLength (σ 0).val (leftSubPerm n σ) +
        bstInternalPathLength (n - (σ 0).val) (rightSubPerm n σ) := by
  have hle : (σ 0).val ≤ n := Nat.le_of_lt_succ (σ 0).isLt
  have hnat : (bstOfPerm (n + 1) σ).internalPathLength =
      n + (bstOfPerm (σ 0).val (leftSubPerm n σ)).internalPathLength +
        (bstOfPerm (n - (σ 0).val) (rightSubPerm n σ)).internalPathLength := by
    rw [bstOfPerm_succ]
    simp only [BinarySearchTree.internalPathLength_node, BinarySearchTree.internalPathLength_map,
      BinarySearchTree.size_map, size_bstOfPerm]; omega
  simp only [bstInternalPathLength, hnat, Nat.cast_add]

private abbrev RootSplitCode (n : ℕ) : Type :=
  Σ r : Fin (n + 1),
    ↥(Finset.powersetCard r.val (Finset.univ : Finset (Fin n))) ×
      Equiv.Perm (Fin r.val) × Equiv.Perm (Fin (n - r.val))

private noncomputable def splitPerm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : RootSplitCode n :=
  ⟨σ 0, ⟨leftPosFinset n σ, Finset.mem_powersetCard_univ.mpr (card_leftPosFinset n σ)⟩,
    leftSubPerm n σ, rightSubPerm n σ⟩

private noncomputable def evalRootSplitCode (n : ℕ) (c : RootSplitCode n) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.cases c.1 fun i ↦
    if hi : i ∈ c.2.1.1 then
      keyLEmb c.1 (c.2.2.1 ((c.2.1.1.orderIsoOfFin
        (Finset.mem_powersetCard_univ.mp c.2.1.2)).symm ⟨i, hi⟩))
    else
      keyREmb c.1 (c.2.2.2 ((c.2.1.1ᶜ.orderIsoOfFin (by
        rw [Finset.card_compl, Fintype.card_fin,
          Finset.mem_powersetCard_univ.mp c.2.1.2])).symm ⟨i, Finset.mem_compl.mpr hi⟩))

private lemma evalRootSplitCode_splitPerm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (x : Fin (n + 1)) : evalRootSplitCode n (splitPerm n σ) x = σ x := by
  refine Fin.cases rfl (fun i ↦ ?_) x
  dsimp only [evalRootSplitCode, Fin.cases_succ, splitPerm]
  split_ifs with hi
  · rw [keyLEmb_leftSubPerm]
    exact congrArg (fun u : ↥(leftPosFinset n σ) ↦ σ u.1.succ)
      (((leftPosFinset n σ).orderIsoOfFin (card_leftPosFinset n σ)).apply_symm_apply ⟨i, hi⟩)
  · rw [keyREmb_rightSubPerm]
    exact congrArg (fun u : ↥(leftPosFinset n σ)ᶜ ↦ σ u.1.succ)
      (((leftPosFinset n σ)ᶜ.orderIsoOfFin
        (card_compl_leftPosFinset n σ)).apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)

private noncomputable def rootSplitEquiv (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃ RootSplitCode n := by
  have hinj : Function.Injective (splitPerm n) := fun σ₁ σ₂ h ↦ Equiv.ext fun x ↦ by
    have hx := congrFun (congrArg (evalRootSplitCode n) h) x
    rwa [evalRootSplitCode_splitPerm, evalRootSplitCode_splitPerm] at hx
  have hcard : Fintype.card (Equiv.Perm (Fin (n + 1))) = Fintype.card (RootSplitCode n) := by
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_sigma]
    have hterm : ∀ r : Fin (n + 1),
        Fintype.card (↥(Finset.powersetCard r.val (Finset.univ : Finset (Fin n))) ×
          Equiv.Perm (Fin r.val) × Equiv.Perm (Fin (n - r.val))) = n.factorial := fun r ↦ by
      simp only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, ← Nat.mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ r.isLt)
    simp_rw [hterm]; simp [Nat.factorial_succ]
  exact Equiv.ofBijective (splitPerm n)
    ((Fintype.bijective_iff_injective_and_card (splitPerm n)).mpr ⟨hinj, hcard⟩)

private lemma sum_perm_succ_eq_sum_rootSplit (n : ℕ) (g : RootSplitCode n → ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), g (splitPerm n σ) =
      ∑ r : Fin (n + 1),
        ∑ S : ↥(Finset.powersetCard r.val (Finset.univ : Finset (Fin n))),
          ∑ σL : Equiv.Perm (Fin r.val),
            ∑ σR : Equiv.Perm (Fin (n - r.val)), g ⟨r, S, σL, σR⟩ := by
  rw [Fintype.sum_equiv (rootSplitEquiv n) (fun σ ↦ g (splitPerm n σ)) g (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma sum_perm_succ_of_subtrees (n : ℕ)
    (F : ∀ k : ℕ, Equiv.Perm (Fin k) → Equiv.Perm (Fin (n - k)) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), F (σ 0).val (leftSubPerm n σ) (rightSubPerm n σ) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        ∑ σL : Equiv.Perm (Fin k), ∑ σR : Equiv.Perm (Fin (n - k)), F k σL σR := by
  let Φ : ℕ → ℝ := fun k ↦
    (n.choose k : ℝ) * ∑ σL : Equiv.Perm (Fin k), ∑ σR : Equiv.Perm (Fin (n - k)), F k σL σR
  have hsplit := sum_perm_succ_eq_sum_rootSplit n (fun c ↦ F c.1.val c.2.2.1 c.2.2.2)
  dsimp only [splitPerm] at hsplit; rw [hsplit]
  have hfin : ∀ r : Fin (n + 1),
      (∑ _S : ↥(Finset.powersetCard r.val (Finset.univ : Finset (Fin n))),
        ∑ σL : Equiv.Perm (Fin r.val),
          ∑ σR : Equiv.Perm (Fin (n - r.val)), F r.val σL σR) = Φ r.val := fun r ↦ by
    simp [Φ, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp_rw [hfin]; exact Fin.sum_univ_eq_sum_range Φ (n + 1)

private lemma card_univ_perm_fin (m : ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
private lemma sum_range_succ_sub {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f (n - k) = ∑ k ∈ Finset.range (n + 1), f k := by
  simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (n + 1)
private lemma choose_mul_fact_mul_fact_real {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
private lemma sum_bstPermMeasure_eq_fact_mul_integral (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), f σ = (n.factorial : ℝ) * ∫ σ, f σ ∂(bstPermMeasure n) := by
  rw [integral_bstPermMeasure, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
private lemma sum_sq_sub_eq_fact_mul_variance (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), (f σ - ∫ τ, f τ ∂(bstPermMeasure n)) ^ 2 =
      (n.factorial : ℝ) * ProbabilityTheory.variance f (bstPermMeasure n) := by
  rw [variance_bstPermMeasure, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-! ### 4. Harmonic Summation Identities and Exact Internal Path Length Moments -/

private lemma sum_range_eq_of_succ {f : ℕ → ℝ} (F : ℕ → ℝ) (h0 : F 0 = 0)
    (hs : ∀ m, F (m + 1) - F m = f m) (n : ℕ) : ∑ k ∈ Finset.range n, f k = F n := by
  induction n with
  | zero => exact h0.symm
  | succ n ih => rw [Finset.sum_range_succ, ih, ← hs n]; ring
private lemma sum_cast_range (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  rw [sum_range_eq_of_succ (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) / 2) (by simp)
    (fun k ↦ by push_cast; ring) (m + 1)]; push_cast; ring

private lemma sum_harmonic_range (n : ℕ) :
    ∑ k ∈ Finset.range n, (harmonic k : ℝ) = (n : ℝ) * (harmonic n : ℝ) - (n : ℝ) :=
  sum_range_eq_of_succ (fun k ↦ (k : ℝ) * (harmonic k : ℝ) - (k : ℝ)) (by simp) (fun m ↦ by
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [harmonic_succ]; push_cast; field_simp; ring) n

private lemma sum_mul_harmonic_range (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (harmonic k : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) / 2 * (harmonic n : ℝ) - (n : ℝ) * ((n : ℝ) + 3) / 4 :=
  sum_range_eq_of_succ
    (fun k ↦ (k : ℝ) * ((k : ℝ) + 1) / 2 * (harmonic k : ℝ) - (k : ℝ) * ((k : ℝ) + 3) / 4)
    (by simp) (fun m ↦ by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [harmonic_succ]; push_cast; field_simp; ring) n

private lemma sum_sq_mul_harmonic_range (n : ℕ) :
    ∑ k ∈ Finset.range n, (((k : ℝ) + 1) * (harmonic k : ℝ)) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 * (harmonic n : ℝ) ^ 2 -
        (4 * (n : ℝ) ^ 3 + 15 * (n : ℝ) ^ 2 + 17 * (n : ℝ) + 3) / 18 * (harmonic n : ℝ) +
        (8 * (n : ℝ) ^ 3 + 39 * (n : ℝ) ^ 2 + 79 * (n : ℝ)) / 108 :=
  sum_range_eq_of_succ
    (fun k ↦ (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 * (harmonic k : ℝ) ^ 2 -
      (4 * (k : ℝ) ^ 3 + 15 * (k : ℝ) ^ 2 + 17 * (k : ℝ) + 3) / 18 * (harmonic k : ℝ) +
      (8 * (k : ℝ) ^ 3 + 39 * (k : ℝ) ^ 2 + 79 * (k : ℝ)) / 108)
    (by simp) (fun m ↦ by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [harmonic_succ]; push_cast; field_simp; ring) n

private noncomputable def secondHarmonic (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2

private lemma secondHarmonic_zero : secondHarmonic 0 = 0 := by simp [secondHarmonic]
private lemma secondHarmonic_succ (n : ℕ) :
    secondHarmonic (n + 1) = secondHarmonic n + 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [secondHarmonic, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), secondHarmonic]; push_cast; rfl

private lemma sum_harmonic_div_sub (m : ℕ) :
    ∑ k ∈ Finset.range m, (harmonic k : ℝ) / ((m : ℝ) - (k : ℝ)) =
      (harmonic m : ℝ) ^ 2 - secondHarmonic m := by
  induction m with
  | zero => simp [secondHarmonic_zero]
  | succ m ih =>
    have hsplit : ∑ k ∈ Finset.range (m + 1), (harmonic k : ℝ) / ((m + 1 : ℕ) - (k : ℝ)) =
        ∑ k ∈ Finset.range m, (harmonic (k + 1) : ℝ) / ((m + 1 : ℕ) - ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ']; simp
    rw [hsplit]
    have hterm : ∀ k ∈ Finset.range m,
        (harmonic (k + 1) : ℝ) / ((m + 1 : ℕ) - ((k + 1 : ℕ) : ℝ)) =
          (harmonic k : ℝ) / ((m : ℝ) - (k : ℝ)) +
            1 / (((k : ℝ) + 1) * ((m : ℝ) - (k : ℝ))) := by
      intro k hk
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hmk : (m : ℝ) - (k : ℝ) ≠ 0 := by
        have hlt_real : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hk); linarith
      rw [harmonic_succ]; push_cast
      rw [show (m : ℝ) + 1 - ((k : ℝ) + 1) = (m : ℝ) - (k : ℝ) by ring]
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih]
    have hpf : ∑ k ∈ Finset.range m, 1 / (((k : ℝ) + 1) * ((m : ℝ) - (k : ℝ))) =
        2 * (harmonic m : ℝ) / ((m : ℝ) + 1) := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmul : ((m : ℝ) + 1) *
          ∑ k ∈ Finset.range m, 1 / (((k : ℝ) + 1) * ((m : ℝ) - (k : ℝ))) =
          ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) + 1 / ((m : ℝ) - (k : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hmk : (m : ℝ) - (k : ℝ) ≠ 0 := by
          have hlt_real : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hk); linarith
        field_simp; ring
      have hrefl : ∑ k ∈ Finset.range m, 1 / ((m : ℝ) - (k : ℝ)) = (harmonic m : ℝ) := by
        have hcongr : ∑ k ∈ Finset.range m, 1 / ((m : ℝ) - (k : ℝ)) =
            ∑ j ∈ Finset.range m, 1 / (((m - 1 - j : ℕ) : ℝ) + 1) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjlt : j < m := Finset.mem_range.mp hj
            have hcast : (((m - 1 - j) + 1 : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) := by
              exact_mod_cast (show (m - 1 - j) + 1 = m - j by omega)
            rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hjlt)] at hcast
            rw [hcast]
        rw [hcongr, Finset.sum_range_reflect (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) m, harmonic]
        simp [one_div]
      have hfirst : ∑ k ∈ Finset.range m, 1 / ((k : ℝ) + 1) = (harmonic m : ℝ) := by
        rw [harmonic]; simp [one_div]
      rw [Finset.sum_add_distrib, hfirst, hrefl] at hmul
      exact (eq_div_iff hm1).mpr (by linarith)
    rw [hpf, harmonic_succ, secondHarmonic_succ]; push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring

private noncomputable def harmonicConv (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    ((k : ℝ) + 1) * (harmonic k : ℝ) * ((n : ℝ) - (k : ℝ)) * (harmonic (n - 1 - k) : ℝ)

private noncomputable def harmonicConvClosed (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 * ((harmonic n : ℝ) ^ 2 - secondHarmonic n) -
    (n : ℝ) * (5 * (n : ℝ) ^ 2 + 21 * (n : ℝ) + 10) / 18 * (harmonic n : ℝ) +
    (n : ℝ) * (37 * (n : ℝ) ^ 2 + 105 * (n : ℝ) + 74) / 108

private lemma harmonicConv_diff (n : ℕ) :
    harmonicConv (n + 1) - harmonicConv n =
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (harmonic k : ℝ) * ((harmonic (n - k) : ℝ) + 1) := by
  rw [harmonicConv, Finset.sum_range_succ,
    show ((n : ℝ) + 1) * (harmonic n : ℝ) * ((n + 1 : ℕ) - (n : ℝ)) *
      (harmonic (n + 1 - 1 - n) : ℝ) = 0 by simp,
    add_zero, harmonicConv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < n := Finset.mem_range.mp hk
  have hm : n - k = (n - 1 - k) + 1 := by omega
  have hm_real : ((n + 1 : ℕ) : ℝ) - (k : ℝ) = ((n - 1 - k : ℕ) : ℝ) + 2 := by
    have hcast : (((n + 1) - k : ℕ) : ℝ) = (((n - 1 - k) + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show (n + 1) - k = (n - 1 - k) + 2 by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add] at hcast; simpa using hcast
  have hm_real' : (n : ℝ) - (k : ℝ) = ((n - 1 - k : ℕ) : ℝ) + 1 := by
    have hcast : ((n - k : ℕ) : ℝ) = (((n - 1 - k) + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    rw [Nat.cast_sub (le_of_lt hklt), Nat.cast_add, Nat.cast_one] at hcast; exact hcast
  rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, hm, harmonic_succ, hm_real, hm_real']
  push_cast
  have hden : ((n - 1 - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma harmonicConv_second_diff (n : ℕ) :
    harmonicConv (n + 2) - 2 * harmonicConv (n + 1) + harmonicConv n =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) +
        ((n : ℝ) + 2) * ((harmonic (n + 1) : ℝ) ^ 2 - secondHarmonic (n + 1) - (harmonic n : ℝ)) -
        ((n : ℝ) * (harmonic n : ℝ) - (n : ℝ)) := by
  have hd1 := harmonicConv_diff (n + 1)
  have hd0 := harmonicConv_diff n
  rw [show harmonicConv (n + 2) - 2 * harmonicConv (n + 1) + harmonicConv n =
      (harmonicConv (n + 2) - harmonicConv (n + 1)) -
        (harmonicConv (n + 1) - harmonicConv n) by ring, hd1, hd0, Finset.sum_range_succ]
  have htop : ((n : ℝ) + 1) * (harmonic n : ℝ) * ((harmonic (n + 1 - n) : ℝ) + 1) =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) := by
    rw [show n + 1 - n = 1 by omega]; simp [harmonic_succ]; ring
  have hdiff : (∑ k ∈ Finset.range n,
      ((k : ℝ) + 1) * (harmonic k : ℝ) * ((harmonic (n + 1 - k) : ℝ) + 1)) -
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (harmonic k : ℝ) * ((harmonic (n - k) : ℝ) + 1) =
      ∑ k ∈ Finset.range n,
        (((n : ℝ) + 2) * ((harmonic k : ℝ) / (((n + 1 : ℕ) : ℝ) - (k : ℝ))) -
          (harmonic k : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    rw [show n + 1 - k = (n - k) + 1 by omega, harmonic_succ]
    have hsub : ((n - k : ℕ) : ℝ) + 1 = (n : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hklt)]; ring
    push_cast; rw [hsub]
    have hden : (n : ℝ) + 1 - (k : ℝ) ≠ 0 := by
      have hlt_real : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hklt; linarith
    field_simp; ring
  have hconv_n1 : ∑ k ∈ Finset.range n, (harmonic k : ℝ) / (((n + 1 : ℕ) : ℝ) - (k : ℝ)) =
      (harmonic (n + 1) : ℝ) ^ 2 - secondHarmonic (n + 1) - (harmonic n : ℝ) := by
    have hfull := sum_harmonic_div_sub (n + 1)
    rw [Finset.sum_range_succ] at hfull
    have hlast : (harmonic n : ℝ) / (((n + 1 : ℕ) : ℝ) - (n : ℝ)) = (harmonic n : ℝ) := by
      push_cast; ring
    linarith
  rw [htop, add_sub_right_comm, hdiff, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hconv_n1, sum_harmonic_range]; ring

private lemma harmonicConvClosed_second_diff (n : ℕ) :
    harmonicConvClosed (n + 2) - 2 * harmonicConvClosed (n + 1) + harmonicConvClosed n =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) +
        ((n : ℝ) + 2) * ((harmonic (n + 1) : ℝ) ^ 2 - secondHarmonic (n + 1) - (harmonic n : ℝ)) -
        ((n : ℝ) * (harmonic n : ℝ) - (n : ℝ)) := by
  simp only [harmonicConvClosed, show n + 2 = (n + 1) + 1 from rfl,
    harmonic_succ, secondHarmonic_succ]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma harmonicConv_eq_closed (n : ℕ) : harmonicConv n = harmonicConvClosed n := by
  have hpair : ∀ m : ℕ, harmonicConv m = harmonicConvClosed m ∧
      harmonicConv (m + 1) = harmonicConvClosed (m + 1) := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨by simp [harmonicConv, harmonicConvClosed, secondHarmonic_zero], ?_⟩
      simp [harmonicConv, harmonicConvClosed, secondHarmonic_succ, secondHarmonic_zero,
        harmonic_succ]; ring
    | succ m ih =>
      exact ⟨ih.2, by linarith [ih.1, ih.2, harmonicConv_second_diff m,
        harmonicConvClosed_second_diff m]⟩
  exact (hpair n).1

private lemma expect_recurrence_bstInternalPathLength (n : ℕ) :
    ((n : ℝ) + 1) * ∫ σ, bstInternalPathLength (n + 1) σ ∂(bstPermMeasure (n + 1)) =
      ((n : ℝ) + 1) * (n : ℝ) +
        2 * ∑ k ∈ Finset.range (n + 1),
          ∫ τ, bstInternalPathLength k τ ∂(bstPermMeasure k) := by
  let μ : ℕ → ℝ := fun k ↦ ∫ τ, bstInternalPathLength k τ ∂(bstPermMeasure k)
  have hsum := sum_bstPermMeasure_eq_fact_mul_integral (n + 1) (bstInternalPathLength (n + 1))
  change ((n : ℝ) + 1) * μ (n + 1) = ((n : ℝ) + 1) * (n : ℝ) + 2 * ∑ k ∈ Finset.range (n + 1), μ k
  have hstep : ∑ σ : Equiv.Perm (Fin (n + 1)), bstInternalPathLength (n + 1) σ =
      (n.factorial : ℝ) *
        (((n : ℝ) + 1) * (n : ℝ) + 2 * ∑ k ∈ Finset.range (n + 1), μ k) := by
    simp_rw [bstInternalPathLength_succ]
    rw [sum_perm_succ_of_subtrees n
      (fun k σL σR ↦ (n : ℝ) + bstInternalPathLength k σL + bstInternalPathLength (n - k) σR)]
    have hinner : ∀ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (∑ σL : Equiv.Perm (Fin k), ∑ σR : Equiv.Perm (Fin (n - k)),
          ((n : ℝ) + bstInternalPathLength k σL + bstInternalPathLength (n - k) σR)) =
          (n.factorial : ℝ) * ((n : ℝ) + μ k + μ (n - k)) := by
      intro k hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hR_sum : ∀ σL : Equiv.Perm (Fin k),
          ∑ σR : Equiv.Perm (Fin (n - k)),
            ((n : ℝ) + bstInternalPathLength k σL + bstInternalPathLength (n - k) σR) =
            ((n - k).factorial : ℝ) * ((n : ℝ) + bstInternalPathLength k σL + μ (n - k)) :=
        fun σL ↦ by
          rw [Finset.sum_add_distrib, Finset.sum_const, card_univ_perm_fin,
            sum_bstPermMeasure_eq_fact_mul_integral]; simp only [nsmul_eq_mul]; ring
      simp_rw [hR_sum]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.sum_const, card_univ_perm_fin, sum_bstPermMeasure_eq_fact_mul_integral]
      simp only [nsmul_eq_mul]
      rw [show (n.choose k : ℝ) * (((n - k).factorial : ℝ) *
            ((k.factorial : ℝ) * (n : ℝ) + (k.factorial : ℝ) * μ k +
              (k.factorial : ℝ) * μ (n - k))) =
          ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
            ((n : ℝ) + μ k + μ (n - k)) by ring, choose_mul_fact_mul_fact_real hkle]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, sum_range_succ_sub μ n]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [hstep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hsum
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by linarith)

/-- **Exact expected internal path length of a random binary search tree**: for every `n : ℕ`,
`𝔼[P_n^{\mathrm{BST}}] = 2 (n + 1) H_n - 4 n`. -/
theorem integral_bstInternalPathLength (n : ℕ) :
    ∫ σ, bstInternalPathLength n σ ∂(bstPermMeasure n) =
      2 * (n + 1 : ℝ) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  have hstrong : ∀ m : ℕ, ∀ k ≤ m,
      ∫ σ, bstInternalPathLength k σ ∂(bstPermMeasure k) =
        2 * (k + 1 : ℝ) * (harmonic k : ℝ) - 4 * (k : ℝ) := by
    intro m; induction m with
    | zero => intro k hk; rcases Nat.le_zero.mp hk with rfl; simp
    | succ m ih =>
      intro k hk; rcases Nat.of_le_succ hk with hle | rfl
      · exact ih k hle
      · have hrec := expect_recurrence_bstInternalPathLength m
        have hsum : ∑ j ∈ Finset.range (m + 1),
            ∫ τ, bstInternalPathLength j τ ∂(bstPermMeasure j) =
            2 * ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) * (harmonic j : ℝ) -
              4 * ∑ j ∈ Finset.range (m + 1), (j : ℝ) := by
          rw [Finset.sum_congr rfl (fun j hj ↦ ih j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))),
            Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [Finset.mul_sum, mul_assoc]
        rw [hsum, sum_mul_harmonic_range (m + 1), sum_cast_range m] at hrec
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        apply mul_left_cancel₀ hm1; rw [hrec]; push_cast; ring
  exact hstrong n n le_rfl

private lemma variance_recurrence_bstInternalPathLength (n : ℕ) :
    ((n : ℝ) + 1) *
        ProbabilityTheory.variance (bstInternalPathLength (n + 1)) (bstPermMeasure (n + 1)) =
      2 * ∑ k ∈ Finset.range (n + 1),
          ProbabilityTheory.variance (bstInternalPathLength k) (bstPermMeasure k) +
        ∑ k ∈ Finset.range (n + 1),
          ((∫ τ, bstInternalPathLength k τ ∂(bstPermMeasure k)) +
            (∫ τ, bstInternalPathLength (n - k) τ ∂(bstPermMeasure (n - k))) + (n : ℝ) -
            (∫ τ, bstInternalPathLength (n + 1) τ ∂(bstPermMeasure (n + 1)))) ^ 2 := by
  let μ : ℕ → ℝ := fun k ↦ ∫ τ, bstInternalPathLength k τ ∂(bstPermMeasure k)
  let V : ℕ → ℝ := fun k ↦
    ProbabilityTheory.variance (bstInternalPathLength k) (bstPermMeasure k)
  change ((n : ℝ) + 1) * V (n + 1) =
    2 * ∑ k ∈ Finset.range (n + 1), V k +
      ∑ k ∈ Finset.range (n + 1), (μ k + μ (n - k) + (n : ℝ) - μ (n + 1)) ^ 2
  have hvar := sum_sq_sub_eq_fact_mul_variance (n + 1) (bstInternalPathLength (n + 1))
  have hmean_zero : ∀ m : ℕ, ∑ τ : Equiv.Perm (Fin m), (bstInternalPathLength m τ - μ m) = 0 :=
    fun m ↦ by
      rw [Finset.sum_sub_distrib, sum_bstPermMeasure_eq_fact_mul_integral, Finset.sum_const,
        card_univ_perm_fin]; simp [μ, nsmul_eq_mul]
  have hstep : ∑ σ : Equiv.Perm (Fin (n + 1)), (bstInternalPathLength (n + 1) σ - μ (n + 1)) ^ 2 =
      (n.factorial : ℝ) *
        (2 * ∑ k ∈ Finset.range (n + 1), V k +
          ∑ k ∈ Finset.range (n + 1), (μ k + μ (n - k) + (n : ℝ) - μ (n + 1)) ^ 2) := by
    simp_rw [bstInternalPathLength_succ]
    rw [sum_perm_succ_of_subtrees n (fun k σL σR ↦
      ((n : ℝ) + bstInternalPathLength k σL + bstInternalPathLength (n - k) σR - μ (n + 1)) ^ 2)]
    have hinner : ∀ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (∑ σL : Equiv.Perm (Fin k), ∑ σR : Equiv.Perm (Fin (n - k)),
          ((n : ℝ) + bstInternalPathLength k σL +
            bstInternalPathLength (n - k) σR - μ (n + 1)) ^ 2) =
          (n.factorial : ℝ) *
            (V k + V (n - k) + (μ k + μ (n - k) + (n : ℝ) - μ (n + 1)) ^ 2) := by
      intro k hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let δ := μ k + μ (n - k) + (n : ℝ) - μ (n + 1)
      have hR_sum : ∀ σL : Equiv.Perm (Fin k),
          ∑ σR : Equiv.Perm (Fin (n - k)),
            ((n : ℝ) + bstInternalPathLength k σL +
              bstInternalPathLength (n - k) σR - μ (n + 1)) ^ 2 =
            ((n - k).factorial : ℝ) *
              ((bstInternalPathLength k σL - μ k + δ) ^ 2 + V (n - k)) := fun σL ↦ by
        let a := bstInternalPathLength k σL - μ k + δ
        have hexp : ∀ σR : Equiv.Perm (Fin (n - k)),
            ((n : ℝ) + bstInternalPathLength k σL +
              bstInternalPathLength (n - k) σR - μ (n + 1)) ^ 2 =
              (a ^ 2 + (bstInternalPathLength (n - k) σR - μ (n - k)) ^ 2) +
                2 * a * (bstInternalPathLength (n - k) σR - μ (n - k)) := fun _ ↦ by
          dsimp only [a, δ]; ring
        simp_rw [hexp]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hmean_zero (n - k), mul_zero, add_zero, Finset.sum_const, card_univ_perm_fin,
          sum_sq_sub_eq_fact_mul_variance]; simp only [nsmul_eq_mul, V]; ring
      simp_rw [hR_sum]; rw [← Finset.mul_sum]
      have hL_sum : ∑ σL : Equiv.Perm (Fin k),
            ((bstInternalPathLength k σL - μ k + δ) ^ 2 + V (n - k)) =
          (k.factorial : ℝ) * (V k + V (n - k) + δ ^ 2) := by
        have hexpL : ∀ σL : Equiv.Perm (Fin k),
            (bstInternalPathLength k σL - μ k + δ) ^ 2 + V (n - k) =
              ((bstInternalPathLength k σL - μ k) ^ 2 + (δ ^ 2 + V (n - k))) +
                2 * δ * (bstInternalPathLength k σL - μ k) := fun _ ↦ by ring
        simp_rw [hexpL]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hmean_zero k, mul_zero, add_zero, sum_sq_sub_eq_fact_mul_variance, Finset.sum_const,
          card_univ_perm_fin]; simp only [nsmul_eq_mul, V]; ring
      rw [hL_sum, show (n.choose k : ℝ) *
            (((n - k).factorial : ℝ) * ((k.factorial : ℝ) * (V k + V (n - k) + δ ^ 2))) =
          ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
            (V k + V (n - k) + δ ^ 2) by ring, choose_mul_fact_mul_fact_real hkle]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_range_succ_sub V n]; ring
  rw [hstep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hvar
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by linarith)

private noncomputable def bstVarianceClosed (n : ℕ) : ℝ :=
  7 * (n : ℝ) ^ 2 - 4 * ((n : ℝ) + 1) ^ 2 * secondHarmonic n -
    2 * ((n : ℝ) + 1) * (harmonic n : ℝ) + 13 * (n : ℝ)

private lemma sum_bstVarianceClosed_range (n : ℕ) :
    ∑ k ∈ Finset.range n, bstVarianceClosed k =
      -2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 3 * secondHarmonic n -
        ((n : ℝ) ^ 2 + (n : ℝ) - 2 / 3) * (harmonic n : ℝ) +
        (14 * (n : ℝ) ^ 3 + 25 * (n : ℝ) ^ 2 - 7 * (n : ℝ)) / 6 := by
  induction n with
  | zero => simp [secondHarmonic_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, bstVarianceClosed, harmonic_succ, secondHarmonic_succ]
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring

/-- **Exact variance of the internal path length of a random binary search tree**: for every
`n : ℕ`, `Var(P_n^{\mathrm{BST}}) = 7 n^2 - 4 (n + 1)^2 H_n^{(2)} - 2 (n + 1) H_n + 13 n`. -/
theorem variance_bstInternalPathLength (n : ℕ) :
    ProbabilityTheory.variance (bstInternalPathLength n) (bstPermMeasure n) =
      7 * (n : ℝ) ^ 2 - 4 * (n + 1 : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2) -
        2 * (n + 1 : ℝ) * (harmonic n : ℝ) + 13 * (n : ℝ) := by
  suffices hclosed : ∀ m : ℕ, ∀ k ≤ m,
      ProbabilityTheory.variance (bstInternalPathLength k) (bstPermMeasure k) =
        bstVarianceClosed k from hclosed n n le_rfl
  intro m; induction m with
  | zero =>
    intro k hk; rcases Nat.le_zero.mp hk with rfl
    simp [variance_bstPermMeasure, bstVarianceClosed, secondHarmonic_zero]
  | succ m ih =>
    intro k hk; rcases Nat.of_le_succ hk with hle | rfl
    · exact ih k hle
    · have hrec := variance_recurrence_bstInternalPathLength m
      have hsumV : ∑ j ∈ Finset.range (m + 1),
          ProbabilityTheory.variance (bstInternalPathLength j) (bstPermMeasure j) =
          ∑ j ∈ Finset.range (m + 1), bstVarianceClosed j :=
        Finset.sum_congr rfl fun j hj ↦ ih j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      let A : ℕ → ℝ := fun j ↦ 2 * (((j : ℝ) + 1) * (harmonic j : ℝ))
      let B : ℝ := ((m : ℝ) + 1) + 3 - 2 * (((m : ℝ) + 1) + 1) * (harmonic (m + 1) : ℝ)
      have hsumSq : ∑ j ∈ Finset.range (m + 1),
          ((∫ τ, bstInternalPathLength j τ ∂(bstPermMeasure j)) +
            (∫ τ, bstInternalPathLength (m - j) τ ∂(bstPermMeasure (m - j))) + (m : ℝ) -
            (∫ τ, bstInternalPathLength (m + 1) τ ∂(bstPermMeasure (m + 1)))) ^ 2 =
          8 * (∑ j ∈ Finset.range (m + 1), (((j : ℝ) + 1) * (harmonic j : ℝ)) ^ 2) +
            8 * harmonicConv (m + 1) +
            8 * B * (∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) * (harmonic j : ℝ)) +
            ((m : ℝ) + 1) * B ^ 2 := by
        have hterm : ∀ j ∈ Finset.range (m + 1),
            ((∫ τ, bstInternalPathLength j τ ∂(bstPermMeasure j)) +
              (∫ τ, bstInternalPathLength (m - j) τ ∂(bstPermMeasure (m - j))) + (m : ℝ) -
              (∫ τ, bstInternalPathLength (m + 1) τ ∂(bstPermMeasure (m + 1)))) ^ 2 =
              (A j ^ 2 + A (m - j) ^ 2) + 2 * (A j * A (m - j)) +
                2 * B * (A j + A (m - j)) + B ^ 2 := fun j hj ↦ by
          have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [integral_bstInternalPathLength j, integral_bstInternalPathLength (m - j),
            integral_bstInternalPathLength (m + 1)]
          dsimp only [A, B]; rw [Nat.cast_sub hjle]; push_cast; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib,
          sum_range_succ_sub (fun j ↦ A j ^ 2) m, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_add_distrib, sum_range_succ_sub A m, Finset.sum_const, Finset.card_range]
        have hA2 : ∑ j ∈ Finset.range (m + 1), A j ^ 2 =
            4 * ∑ j ∈ Finset.range (m + 1), (((j : ℝ) + 1) * (harmonic j : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [A]; ring
        have hAC : ∑ j ∈ Finset.range (m + 1), A j * A (m - j) = 4 * harmonicConv (m + 1) := by
          rw [harmonicConv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : ((m + 1 : ℕ) : ℝ) - (j : ℝ) = ((m - j : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_sub hjle]; push_cast; ring
          rw [show m + 1 - 1 - j = m - j by omega, hsub]; dsimp only [A]; ring
        rw [hA2, hAC, show ∑ j ∈ Finset.range (m + 1), A j =
            2 * ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) * (harmonic j : ℝ) from
          (Finset.mul_sum ..).symm]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
      rw [hsumV, sum_bstVarianceClosed_range (m + 1), hsumSq, sum_sq_mul_harmonic_range (m + 1),
        harmonicConv_eq_closed (m + 1), sum_mul_harmonic_range (m + 1)] at hrec
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hm1
      rw [hrec, bstVarianceClosed, harmonicConvClosed]; dsimp only [B]; push_cast; ring

/-! ### 5. Quadratic Asymptotic Variance (`7 - 2 π² / 3`) -/

private lemma tendsto_secondHarmonic :
    Filter.Tendsto secondHarmonic Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
  have hzeta := (hasSum_zeta_two.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  refine hzeta.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, secondHarmonic]
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]; simp

private lemma tendsto_harmonic_div_nat :
    Filter.Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) / (n : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun n : ℕ ↦ secondHarmonic n / (n : ℝ))
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_secondHarmonic.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n)
      (fun _ : ℕ ↦ (1 : ℝ)) (fun k : ℕ ↦ (k : ℝ)⁻¹)
    rw [show (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) * (k : ℝ)⁻¹) = (harmonic n : ℝ) by
        simp [harmonic_eq_sum_Icc],
      show (∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) ^ 2) = (n : ℝ) by simp [Nat.card_Icc],
      show (∑ k ∈ Finset.Icc 1 n, ((k : ℝ)⁻¹) ^ 2) = secondHarmonic n by
        simp [secondHarmonic, one_div, inv_pow]] at hcs
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hn_pos)]
    exact hcs.trans_eq (by field_simp)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  refine Real.sqrt_sq (div_nonneg ?_ (Nat.cast_nonneg n))
  rw [harmonic]; push_cast; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- **Normalized variance limit for a random binary search tree**:
`Var(P_n^{\mathrm{BST}}) / n^2 → 7 - 2 π^2 / 3` as `n → ∞`. -/
theorem tendsto_variance_bstInternalPathLength_div_sq :
    Filter.Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.variance (bstInternalPathLength n) (bstPermMeasure n) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (7 - 2 * Real.pi ^ 2 / 3)) := by
  have hratio : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦
        7 - 4 * (((n : ℝ) + 1) / (n : ℝ)) ^ 2 * secondHarmonic n -
          2 * (((n : ℝ) + 1) / (n : ℝ)) * ((harmonic n : ℝ) / (n : ℝ)) + 13 * (n : ℝ)⁻¹)
      Filter.atTop (nhds (7 - 4 * 1 ^ 2 * (Real.pi ^ 2 / 6) - 2 * 1 * 0 + 13 * 0)) :=
    ((tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul (hratio.pow 2)).mul tendsto_secondHarmonic)).sub
        ((tendsto_const_nhds.mul hratio).mul tendsto_harmonic_div_nat)).add
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  rw [show 7 - 4 * (1 : ℝ) ^ 2 * (Real.pi ^ 2 / 6) - 2 * 1 * 0 + 13 * 0 =
      7 - 2 * Real.pi ^ 2 / 3 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [variance_bstInternalPathLength]
  change 7 - 4 * (((n : ℝ) + 1) / (n : ℝ)) ^ 2 * secondHarmonic n -
      2 * (((n : ℝ) + 1) / (n : ℝ)) * ((harmonic n : ℝ) / (n : ℝ)) + 13 * (n : ℝ)⁻¹ =
    (7 * (n : ℝ) ^ 2 - 4 * ((n : ℝ) + 1) ^ 2 * secondHarmonic n -
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) + 13 * (n : ℝ)) / (n : ℝ) ^ 2
  field_simp

/-- **Asymptotic variance of the internal path length of a random binary search tree**:
`Var(P_n^{\mathrm{BST}}) ~ (7 - 2 π^2 / 3) n^2` as `n → ∞`. -/
theorem variance_bstInternalPathLength_isEquivalent :
    (fun n : ℕ ↦ ProbabilityTheory.variance (bstInternalPathLength n) (bstPermMeasure n))
      ~[Filter.atTop] (fun n : ℕ ↦ (7 - 2 * Real.pi ^ 2 / 3) * (n : ℝ) ^ 2) := by
  set c : ℝ := 7 - 2 * Real.pi ^ 2 / 3
  have hc_pos : 0 < c := by
    have hpi_pos := Real.pi_pos; have hpi_lt := Real.pi_lt_d2; dsimp only [c]; nlinarith
  have hdiv := tendsto_variance_bstInternalPathLength_div_sq.div_const c
  rw [div_self (ne_of_gt hc_pos)] at hdiv
  exact Asymptotics.isEquivalent_of_tendsto_one
    (hdiv.congr fun n ↦ by rw [div_div, mul_comm _ c]; rfl)

/-! ### 6. Insertion-Depth Marginal Probability Generating Function -/

private lemma bstLastInsertionDepth_succ_succ (p : ℕ) (σ : Equiv.Perm (Fin (p + 2))) :
    bstLastInsertionDepth (p + 2) σ =
      if Fin.last p ∈ leftPosFinset (p + 1) σ then
        1 + bstLastInsertionDepth (σ 0).val (leftSubPerm (p + 1) σ)
      else
        1 + bstLastInsertionDepth (p + 1 - (σ 0).val) (rightSubPerm (p + 1) σ) := by
  have hlast_eq : (⟨p + 2 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ : Fin (p + 2)) =
      (Fin.last p).succ := Fin.ext rfl
  have hp2 : 0 < p + 2 := Nat.succ_pos _
  conv_lhs =>
    rw [bstLastInsertionDepth_def]; simp only [hp2, ↓reduceDIte]
    rw [hlast_eq, bstOfPerm_succ (p + 1) σ]
  split_ifs with hmem
  · have hlt : σ (Fin.last p).succ < σ 0 := by simpa [leftPosFinset] using hmem
    have hpos : 0 < (σ 0).val := by
      rw [← card_leftPosFinset (p + 1) σ]; exact Finset.card_pos.mpr ⟨Fin.last p, hmem⟩
    let S := leftPosFinset (p + 1) σ; let hS := card_leftPosFinset (p + 1) σ
    have hmax : (S.orderIsoOfFin hS).symm ⟨Fin.last p, hmem⟩ =
        ⟨(σ 0).val - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
      le_antisymm
        (by have hu := ((S.orderIsoOfFin hS).symm ⟨Fin.last p, hmem⟩).isLt
            exact Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        (by rw [← (S.orderIsoOfFin hS).le_iff_le, OrderIso.apply_symm_apply]
            exact Subtype.mk_le_mk.mpr (Fin.le_last _))
    have hkey : σ (Fin.last p).succ =
        keyLEmb (σ 0) (leftSubPerm (p + 1) σ ⟨(σ 0).val - 1, Nat.sub_lt hpos Nat.one_pos⟩) := by
      rw [keyLEmb_leftSubPerm, ← hmax, OrderIso.apply_symm_apply]
    rw [BinarySearchTree.keyDepth_node]; simp only [hlt, ↓reduceIte]
    rw [hkey]; simp only [BinarySearchTree.keyDepth_map_of_orderEmbedding,
      bstLastInsertionDepth, hpos, ↓reduceDIte]
  · have hmemc : Fin.last p ∈ (leftPosFinset (p + 1) σ)ᶜ := Finset.mem_compl.mpr hmem
    have hgt : σ 0 < σ (Fin.last p).succ := root_lt_of_mem_compl_leftPosFinset hmemc
    have hpos : 0 < p + 1 - (σ 0).val := by
      rw [← card_compl_leftPosFinset (p + 1) σ]; exact Finset.card_pos.mpr ⟨Fin.last p, hmemc⟩
    let Sc := (leftPosFinset (p + 1) σ)ᶜ; let hSc := card_compl_leftPosFinset (p + 1) σ
    have hmax : (Sc.orderIsoOfFin hSc).symm ⟨Fin.last p, hmemc⟩ =
        ⟨p + 1 - (σ 0).val - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
      le_antisymm
        (by have hu := ((Sc.orderIsoOfFin hSc).symm ⟨Fin.last p, hmemc⟩).isLt
            exact Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        (by rw [← (Sc.orderIsoOfFin hSc).le_iff_le, OrderIso.apply_symm_apply]
            exact Subtype.mk_le_mk.mpr (Fin.le_last _))
    have hkey : σ (Fin.last p).succ = keyREmb (σ 0)
        (rightSubPerm (p + 1) σ ⟨p + 1 - (σ 0).val - 1, Nat.sub_lt hpos Nat.one_pos⟩) := by
      rw [keyREmb_rightSubPerm, ← hmax, OrderIso.apply_symm_apply]
    rw [BinarySearchTree.keyDepth_node]; simp only [asymm hgt, hgt, ↓reduceIte]
    rw [hkey]; simp only [BinarySearchTree.keyDepth_map_of_orderEmbedding,
      bstLastInsertionDepth, hpos, ↓reduceDIte]

private lemma card_powersetCard_notMem_last (p k : ℕ) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin (p + 1)))).filter
      (fun S ↦ Fin.last p ∉ S)).card = p.choose k := by
  rw [show p.choose k = (Finset.powersetCard k (Finset.univ : Finset (Fin p))).card by simp]
  symm; refine Finset.card_bij (fun A _ ↦ A.map Fin.castSuccEmb) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective Fin.castSuccEmb h) ?_
  · intro A hA
    simp only [Finset.mem_powersetCard_univ] at hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ, Finset.card_map, hA, true_and,
      Finset.mem_map, not_exists, not_and]
    exact fun i _ hlast ↦ (Fin.castSucc_ne_last i) hlast
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ] at hS
    let A : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ i.castSucc ∈ S)
    have hmap : A.map Fin.castSuccEmb = S := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, A,
        Fin.castSuccEmb_apply]
      refine ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hxS ↦ ?_⟩
      rcases Fin.exists_castSucc_eq.mpr (fun h ↦ hS.2 (h ▸ hxS)) with ⟨i, rfl⟩
      exact ⟨i, hxS, rfl⟩
    exact ⟨A, by rw [Finset.mem_powersetCard_univ, ← Finset.card_map Fin.castSuccEmb, hmap, hS.1],
      hmap⟩

private lemma card_powersetCard_mem_last_zero (p : ℕ) :
    ((Finset.powersetCard 0 (Finset.univ : Finset (Fin (p + 1)))).filter
      (fun S ↦ Fin.last p ∈ S)).card = 0 := by simp

private lemma card_powersetCard_mem_last_succ (p j : ℕ) :
    ((Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin (p + 1)))).filter
      (fun S ↦ Fin.last p ∈ S)).card = p.choose j := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin (p + 1))))
    (fun S ↦ Fin.last p ∈ S)
  rw [card_powersetCard_notMem_last p (j + 1), Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, show (p + 1).choose (j + 1) = p.choose j + p.choose (j + 1) from
      Nat.choose_succ_succ p j] at htot
  omega

private lemma sum_zpow_bstLastInsertionDepth_recurrence (p : ℕ) (z : ℝ) :
    ((p : ℝ) + 1) * ((p : ℝ) + 2) *
        (∫ σ, z ^ bstLastInsertionDepth (p + 2) σ ∂(bstPermMeasure (p + 2))) =
      2 * z * ∑ j ∈ Finset.range (p + 1),
        ((j : ℝ) + 1) * (∫ τ, z ^ bstLastInsertionDepth (j + 1) τ ∂(bstPermMeasure (j + 1))) := by
  let F : ℕ → ℝ := fun m ↦ ∫ τ, z ^ bstLastInsertionDepth m τ ∂(bstPermMeasure m)
  change ((p : ℝ) + 1) * ((p : ℝ) + 2) * F (p + 2) =
    2 * z * ∑ j ∈ Finset.range (p + 1), ((j : ℝ) + 1) * F (j + 1)
  have hsum := sum_bstPermMeasure_eq_fact_mul_integral (p + 2)
    (fun σ ↦ z ^ bstLastInsertionDepth (p + 2) σ)
  have hstep : ∑ σ : Equiv.Perm (Fin (p + 2)), z ^ bstLastInsertionDepth (p + 2) σ =
      2 * z * (p.factorial : ℝ) * ∑ j ∈ Finset.range (p + 1), ((j : ℝ) + 1) * F (j + 1) := by
    simp_rw [bstLastInsertionDepth_succ_succ p]
    let g : RootSplitCode (p + 1) → ℝ := fun c ↦
      z ^ (if Fin.last p ∈ c.2.1.1 then 1 + bstLastInsertionDepth c.1.val c.2.2.1
        else 1 + bstLastInsertionDepth (p + 1 - c.1.val) c.2.2.2)
    rw [show (∑ σ : Equiv.Perm (Fin (p + 2)),
          z ^ (if Fin.last p ∈ leftPosFinset (p + 1) σ then
            1 + bstLastInsertionDepth (σ 0).val (leftSubPerm (p + 1) σ)
          else 1 + bstLastInsertionDepth (p + 1 - (σ 0).val) (rightSubPerm (p + 1) σ))) =
        ∑ σ : Equiv.Perm (Fin (p + 2)), g (splitPerm (p + 1) σ) from rfl,
      sum_perm_succ_eq_sum_rootSplit (p + 1) g]
    let cIn : ℕ → ℕ := fun k ↦
      ((Finset.powersetCard k (Finset.univ : Finset (Fin (p + 1)))).filter
        (fun S ↦ Fin.last p ∈ S)).card
    let cOut : ℕ → ℕ := fun k ↦
      ((Finset.powersetCard k (Finset.univ : Finset (Fin (p + 1)))).filter
        (fun S ↦ Fin.last p ∉ S)).card
    let Φ : ℕ → ℝ := fun k ↦
      (cIn k : ℝ) * (z * (k.factorial : ℝ) * F k * ((p + 1 - k).factorial : ℝ)) +
        (cOut k : ℝ) * ((k.factorial : ℝ) * (z * ((p + 1 - k).factorial : ℝ) * F (p + 1 - k)))
    have hfin : ∀ r : Fin (p + 2),
        (∑ S : ↥(Finset.powersetCard r.val (Finset.univ : Finset (Fin (p + 1)))),
          ∑ σL : Equiv.Perm (Fin r.val),
            ∑ σR : Equiv.Perm (Fin (p + 1 - r.val)), g ⟨r, S, σL, σR⟩) = Φ r.val := fun r ↦ by
      have hS_eval : ∀ S : ↥(Finset.powersetCard r.val (Finset.univ : Finset (Fin (p + 1)))),
          (∑ σL : Equiv.Perm (Fin r.val),
            ∑ σR : Equiv.Perm (Fin (p + 1 - r.val)), g ⟨r, S, σL, σR⟩) =
          if Fin.last p ∈ S.1 then
            z * (r.val.factorial : ℝ) * F r.val * ((p + 1 - r.val).factorial : ℝ)
          else
            (r.val.factorial : ℝ) *
              (z * ((p + 1 - r.val).factorial : ℝ) * F (p + 1 - r.val)) := fun S ↦ by
        dsimp only [g]; split_ifs with hmem
        · have hR : ∀ σL : Equiv.Perm (Fin r.val),
              (∑ _σR : Equiv.Perm (Fin (p + 1 - r.val)),
                z ^ (1 + bstLastInsertionDepth r.val σL)) =
              ((p + 1 - r.val).factorial : ℝ) * (z * z ^ bstLastInsertionDepth r.val σL) :=
            fun _ ↦ by rw [Finset.sum_const, card_univ_perm_fin, pow_add, pow_one, nsmul_eq_mul]
          simp_rw [hR]; rw [← Finset.mul_sum, ← Finset.mul_sum,
            sum_bstPermMeasure_eq_fact_mul_integral]; dsimp only [F]; ring
        · have hR : ∑ σR : Equiv.Perm (Fin (p + 1 - r.val)),
              z ^ (1 + bstLastInsertionDepth (p + 1 - r.val) σR) =
              z * ((p + 1 - r.val).factorial : ℝ) * F (p + 1 - r.val) := by
            simp_rw [pow_add, pow_one]; rw [← Finset.mul_sum,
              sum_bstPermMeasure_eq_fact_mul_integral]; dsimp only [F]; ring
          simp_rw [hR]; rw [Finset.sum_const, card_univ_perm_fin, nsmul_eq_mul]
      simp_rw [hS_eval]
      rw [Finset.sum_coe_sort (Finset.powersetCard r.val (Finset.univ : Finset (Fin (p + 1))))
        (fun S ↦ if Fin.last p ∈ S then
          z * (r.val.factorial : ℝ) * F r.val * ((p + 1 - r.val).factorial : ℝ)
        else (r.val.factorial : ℝ) * (z * ((p + 1 - r.val).factorial : ℝ) * F (p + 1 - r.val))),
        Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      simp [Φ, cIn, cOut, nsmul_eq_mul]
    simp_rw [hfin]; rw [Fin.sum_univ_eq_sum_range Φ (p + 2), Finset.sum_add_distrib]
    have hIn : ∑ k ∈ Finset.range (p + 2),
          (cIn k : ℝ) * (z * (k.factorial : ℝ) * F k * ((p + 1 - k).factorial : ℝ)) =
        z * (p.factorial : ℝ) * ∑ j ∈ Finset.range (p + 1), ((j : ℝ) + 1) * F (j + 1) := by
      rw [Finset.sum_range_succ']
      have hc0 : (cIn 0 : ℝ) = 0 := by exact_mod_cast card_powersetCard_mem_last_zero p
      rw [hc0, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcj : (cIn (j + 1) : ℝ) = (p.choose j : ℝ) := by
        exact_mod_cast card_powersetCard_mem_last_succ p j
      rw [hcj, show p + 1 - (j + 1) = p - j by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, show (p.choose j : ℝ) *
            (z * (((j : ℝ) + 1) * (j.factorial : ℝ)) * F (j + 1) * ((p - j).factorial : ℝ)) =
          z * ((p.choose j : ℝ) * (j.factorial : ℝ) * ((p - j).factorial : ℝ)) *
            (((j : ℝ) + 1) * F (j + 1)) by ring, choose_mul_fact_mul_fact_real hjle]
    have hOut : ∑ k ∈ Finset.range (p + 2),
          (cOut k : ℝ) * ((k.factorial : ℝ) * (z * ((p + 1 - k).factorial : ℝ) * F (p + 1 - k))) =
        z * (p.factorial : ℝ) * ∑ j ∈ Finset.range (p + 1), ((j : ℝ) + 1) * F (j + 1) := by
      rw [Finset.sum_range_succ]
      have hcp1 : (cOut (p + 1) : ℝ) = 0 := by
        have hnat : cOut (p + 1) = p.choose (p + 1) := card_powersetCard_notMem_last p (p + 1)
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p)] at hnat; exact_mod_cast hnat
      rw [hcp1, zero_mul, add_zero,
        ← sum_range_succ_sub (fun k ↦ (cOut k : ℝ) *
          ((k.factorial : ℝ) * (z * ((p + 1 - k).factorial : ℝ) * F (p + 1 - k)))) p,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcj : (cOut (p - j) : ℝ) = (p.choose (p - j) : ℝ) := by
        exact_mod_cast card_powersetCard_notMem_last p (p - j)
      have hchoose := choose_mul_fact_mul_fact_real (Nat.sub_le p j)
      rw [show p - (p - j) = j by omega] at hchoose
      rw [hcj, show p + 1 - (p - j) = j + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, show (p.choose (p - j) : ℝ) *
            (((p - j).factorial : ℝ) * (z * (((j : ℝ) + 1) * (j.factorial : ℝ)) * F (j + 1))) =
          z * ((p.choose (p - j) : ℝ) * ((p - j).factorial : ℝ) * (j.factorial : ℝ)) *
            (((j : ℝ) + 1) * F (j + 1)) by ring, hchoose]
    rw [hIn, hOut]; ring
  rw [hstep, show p + 2 = (p + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ] at hsum
  push_cast at hsum
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)) (by linarith)

/-- **Probability generating function of the last insertion depth in a random binary search tree**:
for every `1 ≤ n` and `z : ℝ`,
`𝔼[z^{D_n^{\mathrm{BST}}}] = ∏_{j=1}^{n-1} (1 - 2 / (j + 1) + (2 / (j + 1)) z)`. -/
theorem integral_zpow_bstLastInsertionDepth {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    ∫ σ, z ^ bstLastInsertionDepth n σ ∂(bstPermMeasure n) =
      ∏ j ∈ Finset.Icc 1 (n - 1), (1 - (2 : ℝ) / (j + 1 : ℝ) + ((2 : ℝ) / (j + 1 : ℝ)) * z) := by
  let F : ℕ → ℝ := fun m ↦ ∫ σ, z ^ bstLastInsertionDepth m σ ∂(bstPermMeasure m)
  have hF1 : F 1 = 1 := by simp [F]
  have hstep : ∀ d : ℕ,
      F (d + 2) = (1 - (2 : ℝ) / ((d : ℝ) + 2) + ((2 : ℝ) / ((d : ℝ) + 2)) * z) * F (d + 1) := by
    intro d; cases d with
    | zero =>
      have h0 := sum_zpow_bstLastInsertionDepth_recurrence 0 z
      change (((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2) * F 2 =
        2 * z * ∑ j ∈ Finset.range 1, ((j : ℝ) + 1) * F (j + 1) at h0
      rw [Finset.sum_range_one] at h0; simp only [Nat.cast_zero, zero_add, hF1] at h0 ⊢; linarith
    | succ p =>
      have hp1 := sum_zpow_bstLastInsertionDepth_recurrence (p + 1) z
      have hp0 := sum_zpow_bstLastInsertionDepth_recurrence p z
      change (((p + 1 : ℕ) : ℝ) + 1) * (((p + 1 : ℕ) : ℝ) + 2) * F (p + 3) =
        2 * z * ∑ j ∈ Finset.range (p + 2), ((j : ℝ) + 1) * F (j + 1) at hp1
      change ((p : ℝ) + 1) * ((p : ℝ) + 2) * F (p + 2) =
        2 * z * ∑ j ∈ Finset.range (p + 1), ((j : ℝ) + 1) * F (j + 1) at hp0
      rw [Finset.sum_range_succ] at hp1
      have hp2 : (p : ℝ) + 2 ≠ 0 := by positivity
      have hp3 : (p : ℝ) + 3 ≠ 0 := by positivity
      have hdiff : ((p : ℝ) + 2) * (((p : ℝ) + 3) * F (p + 3)) =
          ((p : ℝ) + 2) * (((p : ℝ) + 1 + 2 * z) * F (p + 2)) := by push_cast at hp1; linarith
      have hcanc : ((p : ℝ) + 3) * F (p + 3) = ((p : ℝ) + 1 + 2 * z) * F (p + 2) :=
        mul_left_cancel₀ hp2 hdiff
      change F (p + 3) =
        (1 - (2 : ℝ) / (((p + 1 : ℕ) : ℝ) + 2) + ((2 : ℝ) / (((p + 1 : ℕ) : ℝ) + 2)) * z) *
          F (p + 2)
      rw [show ((p + 1 : ℕ) : ℝ) + 2 = (p : ℝ) + 3 by push_cast; ring]
      apply mul_left_cancel₀ hp3; rw [hcanc]; field_simp; ring
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  induction k with
  | zero => simp
  | succ k ih =>
    change F (k + 2) = _; rw [hstep k]; dsimp only [F]; rw [ih (Nat.succ_pos k)]
    simp only [Nat.add_sub_cancel]; rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]
    push_cast; ring

end Papers.arxiv_2610_00614
