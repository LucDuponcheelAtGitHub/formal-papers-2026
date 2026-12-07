module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Directed
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Combinatorics.Hypergraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# Tensors, Directed Hypergraphs, Markov Chains, and KL Divergence Primitives

This module defines the multi-mode tensor, directed-hypergraph, probability-simplex, finite
Markov-chain ergodicity, and Kullback-Leibler divergence primitives from Section II of
`arXiv:2603.12098v2` under standard Lean axioms, reusing canonical `Hypermatrix`,
`DirectedHyperedge`, `DirectedHypergraph`, `Hypergraph`, `TauCeti.UniformHypergraph`, and
`Convexity.StdSimplex` carriers.

## Main declarations

* `Papers.arxiv_2603_12098.Tensor`, `Papers.arxiv_2603_12098.CubicalTensor`,
  `Papers.arxiv_2603_12098.modeContract`, `Papers.arxiv_2603_12098.fullContract`,
  `Papers.arxiv_2603_12098.homogPoly`: real multi-mode tensors and contractions built on
  `Hypermatrix`.
* `Papers.arxiv_2603_12098.directedToHypergraph`, `Papers.arxiv_2603_12098.IsOneTailUniform`,
  `Papers.arxiv_2603_12098.IsOneHeadUniform`,
  `Papers.arxiv_2603_12098.toUniformHypergraphOfOneTail`,
  `Papers.arxiv_2603_12098.finite_directedHyperedge`,
  `Papers.arxiv_2603_12098.directedOutDegree`, `Papers.arxiv_2603_12098.directedTailSetDegree`,
  `Papers.arxiv_2603_12098.broadcastAdjTensor`, `Papers.arxiv_2603_12098.mergeAdjTensor`:
  directed hypergraph predicates on `DirectedHypergraph`, bridges to `Hypergraph` and
  `TauCeti.UniformHypergraph`, finiteness, and degree-normalized adjacency tensors.
* `Papers.arxiv_2603_12098.ProbSimplex`, `Papers.arxiv_2603_12098.PosProbSimplex`,
  `Papers.arxiv_2603_12098.IsErgodicMarkovMatrix`, `Papers.arxiv_2603_12098.klDivEntry`,
  `Papers.arxiv_2603_12098.tensorKL`: simplex, graph Markov ergodicity, and relative entropy.

## Source correspondence

* `main.tex:120-135` (Tensors and mode contractions)
* `main.tex:136-168` (Directed hypergraphs and degree-normalized adjacency tensors)
* `main.tex:170-192` (Graph MERWs and Definition of Ergodicity)

## Formalization notes

None in Section II; see `README.md` (`## Formalization Notes`) for Section III.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix Convexity

/-! ### Tensors and Multi-Mode Contractions -/

/-- A real order-`k` tensor with mode dimensions `dims`. -/
abbrev Tensor (k : ℕ) (dims : Fin k → ℕ) : Type :=
  ((p : Fin k) → Fin (dims p)) → ℝ

/-- A cubical real order-`k` tensor of dimension `n` along every mode, using `Hypermatrix`. -/
abbrev CubicalTensor (k n : ℕ) : Type :=
  Hypermatrix k (Fin n) ℝ

/-- Nonnegativity of all entries of a cubical tensor (`Hypermatrix.IsNonneg`). -/
abbrev IsNonnegTensor {k n : ℕ} (T : CubicalTensor k n) : Prop :=
  Hypermatrix.IsNonneg T

theorem isNonnegTensor_def {k n : ℕ} (T : CubicalTensor k n) :
    IsNonnegTensor T = ∀ j, 0 ≤ T j := Hypermatrix.isNonneg_def T

theorem isNonnegTensor_iff {k n : ℕ} {T : CubicalTensor k n} :
    IsNonnegTensor T ↔ ∀ j, 0 ≤ T j := Hypermatrix.isNonneg_iff T

/-- Strict positivity of all entries of a cubical tensor. -/
def IsPosTensor {k n : ℕ} (T : CubicalTensor k n) : Prop :=
  ∀ j, 0 < T j

theorem isPosTensor_def {k n : ℕ} (T : CubicalTensor k n) :
    IsPosTensor T = ∀ j, 0 < T j := by rfl

@[simp]
theorem isPosTensor_iff {k n : ℕ} {T : CubicalTensor k n} :
    IsPosTensor T ↔ ∀ j, 0 < T j := by rfl

/-- Support inclusion `Supp(B) ⊆ Supp(A)` for nonnegative tensors, written equivalently as
`A j = 0 → B j = 0` for all multi-indices `j`. -/
def SupportSubset {k n : ℕ} (B A : CubicalTensor k n) : Prop :=
  ∀ j, A j = 0 → B j = 0

theorem supportSubset_def {k n : ℕ} (B A : CubicalTensor k n) :
    SupportSubset B A = ∀ j, A j = 0 → B j = 0 := by rfl

@[simp]
theorem supportSubset_iff {k n : ℕ} {B A : CubicalTensor k n} :
    SupportSubset B A ↔ ∀ j, A j = 0 → B j = 0 := by rfl

/-- Exact support equality `Supp(B) = Supp(A)` (Slater relative-interior condition). -/
def HasSameSupport {k n : ℕ} (B A : CubicalTensor k n) : Prop :=
  ∀ j, (B j = 0 ↔ A j = 0)

theorem hasSameSupport_def {k n : ℕ} (B A : CubicalTensor k n) :
    HasSameSupport B A = ∀ j, (B j = 0 ↔ A j = 0) := by rfl

@[simp]
theorem hasSameSupport_iff {k n : ℕ} {B A : CubicalTensor k n} :
    HasSameSupport B A ↔ ∀ j, (B j = 0 ↔ A j = 0) := by rfl

/-- Full permutation symmetry of a cubical tensor across all `k` modes (`Hypermatrix.IsSymmetric`).
-/
abbrev IsSymmetricTensor {k n : ℕ} (T : CubicalTensor k n) : Prop :=
  Hypermatrix.IsSymmetric T

theorem isSymmetricTensor_def {k n : ℕ} (T : CubicalTensor k n) :
    IsSymmetricTensor T = ∀ (σ : Equiv.Perm (Fin k)) (j : Fin k → Fin n), T (j ∘ σ) = T j :=
  Hypermatrix.isSymmetric_def T

theorem isSymmetricTensor_iff {k n : ℕ} {T : CubicalTensor k n} :
    IsSymmetricTensor T ↔ ∀ (σ : Equiv.Perm (Fin k)) (j : Fin k → Fin n), T (j ∘ σ) = T j :=
  Hypermatrix.isSymmetric_iff T

/-- Receiver-mode symmetry for broadcasting tensors ("front-symmetric" in the source paper's
convention, fixing the single front pivot mode `0` and permuting the remaining `k - 1` receiver
modes). -/
def IsFrontSymmetric {k n : ℕ} (T : CubicalTensor k n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)), (∀ i : Fin k, i.val = 0 → σ i = i) →
    ∀ j : Fin k → Fin n, T (j ∘ σ) = T j

theorem isFrontSymmetric_def {k n : ℕ} (T : CubicalTensor k n) :
    IsFrontSymmetric T = ∀ (σ : Equiv.Perm (Fin k)), (∀ i : Fin k, i.val = 0 → σ i = i) →
      ∀ j : Fin k → Fin n, T (j ∘ σ) = T j := by rfl

@[simp]
theorem isFrontSymmetric_iff {k n : ℕ} {T : CubicalTensor k n} :
    IsFrontSymmetric T ↔ ∀ (σ : Equiv.Perm (Fin k)), (∀ i : Fin k, i.val = 0 → σ i = i) →
      ∀ j : Fin k → Fin n, T (j ∘ σ) = T j := by rfl

/-- Tail-mode symmetry for merging tensors ("back-symmetric" in the source paper's convention,
fixing the single back receiver mode `k - 1` and permuting the first `k - 1` tail modes). -/
def IsBackSymmetric {k n : ℕ} (T : CubicalTensor k n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)), (∀ i : Fin k, i.val + 1 = k → σ i = i) →
    ∀ j : Fin k → Fin n, T (j ∘ σ) = T j

theorem isBackSymmetric_def {k n : ℕ} (T : CubicalTensor k n) :
    IsBackSymmetric T = ∀ (σ : Equiv.Perm (Fin k)), (∀ i : Fin k, i.val + 1 = k → σ i = i) →
      ∀ j : Fin k → Fin n, T (j ∘ σ) = T j := by rfl

@[simp]
theorem isBackSymmetric_iff {k n : ℕ} {T : CubicalTensor k n} :
    IsBackSymmetric T ↔ ∀ (σ : Equiv.Perm (Fin k)), (∀ i : Fin k, i.val + 1 = k → σ i = i) →
      ∀ j : Fin k → Fin n, T (j ∘ σ) = T j := by rfl

/-- Group-wise bi-symmetry for `(r, s)` many-to-many transition tensors, invariant separately
under permutations of the first `r` tail modes and of the last `s` head modes. -/
def IsBiSymmetric {r s n : ℕ} (E : CubicalTensor (r + s) n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (r + s))), (∀ i : Fin (r + s), (σ i).val < r ↔ i.val < r) →
    ∀ j : Fin (r + s) → Fin n, E (j ∘ σ) = E j

theorem isBiSymmetric_def {r s n : ℕ} (E : CubicalTensor (r + s) n) :
    IsBiSymmetric E = ∀ (σ : Equiv.Perm (Fin (r + s))),
      (∀ i : Fin (r + s), (σ i).val < r ↔ i.val < r) →
      ∀ j : Fin (r + s) → Fin n, E (j ∘ σ) = E j := by rfl

@[simp]
theorem isBiSymmetric_iff {r s n : ℕ} {E : CubicalTensor (r + s) n} :
    IsBiSymmetric E ↔ ∀ (σ : Equiv.Perm (Fin (r + s))),
      (∀ i : Fin (r + s), (σ i).val < r ↔ i.val < r) →
      ∀ j : Fin (r + s) → Fin n, E (j ∘ σ) = E j := by rfl

/-- Mode-`p` tensor-vector multiplication `T ×_p v` contracting mode `p` against `v`. -/
def modeContract {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (T : Tensor (k + 1) dims) (p : Fin (k + 1)) (v : Fin (dims p) → ℝ) :
    Tensor k (dims ∘ p.succAbove) :=
  fun j ↦ ∑ x : Fin (dims p), T (p.insertNth x j) * v x

theorem modeContract_def {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (T : Tensor (k + 1) dims) (p : Fin (k + 1)) (v : Fin (dims p) → ℝ) :
    modeContract T p v = fun j ↦ ∑ x : Fin (dims p), T (p.insertNth x j) * v x := by rfl

@[simp]
theorem modeContract_apply {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (T : Tensor (k + 1) dims) (p : Fin (k + 1)) (v : Fin (dims p) → ℝ)
    (j : (q : Fin k) → Fin (dims (p.succAbove q))) :
    modeContract T p v j = ∑ x : Fin (dims p), T (p.insertNth x j) * v x := by rfl

/-- Multi-mode scalar contraction `T ×_{1,...,k} {v_1, ..., v_k}`. -/
def fullContract {k : ℕ} {dims : Fin k → ℕ}
    (T : Tensor k dims) (v : (p : Fin k) → Fin (dims p) → ℝ) : ℝ :=
  ∑ j : (p : Fin k) → Fin (dims p), T j * ∏ p : Fin k, v p (j p)

@[simp]
theorem fullContract_apply {k : ℕ} {dims : Fin k → ℕ}
    (T : Tensor k dims) (v : (p : Fin k) → Fin (dims p) → ℝ) :
    fullContract T v = ∑ j : (p : Fin k) → Fin (dims p), T j * ∏ p : Fin k, v p (j p) := by rfl

/-- Homogeneous degree-`k` polynomial `T ×_{1,...,k} {v, ..., v}` associated with a cubical
tensor `T` (`Hypermatrix.eval`). -/
abbrev homogPoly {k n : ℕ} (T : CubicalTensor k n) (v : Fin n → ℝ) : ℝ :=
  Hypermatrix.eval T v

theorem homogPoly_def {k n : ℕ} (T : CubicalTensor k n) (v : Fin n → ℝ) :
    homogPoly T v = fullContract T (fun _ ↦ v) := by
  dsimp only [homogPoly]; rw [Hypermatrix.eval_def, fullContract_apply]

theorem homogPoly_apply {k n : ℕ} (T : CubicalTensor k n) (v : Fin n → ℝ) :
    homogPoly T v = ∑ j : Fin k → Fin n, T j * ∏ p : Fin k, v (j p) :=
  Hypermatrix.eval_def T v

/-- Appends a single receiver index `r` to a `(k - 1)`-tuple of tail indices `a`. -/
def snocTuple {k n : ℕ} (a : Fin (k - 1) → Fin n) (r : Fin n) : Fin k → Fin n :=
  fun i ↦ if h : i.val < k - 1 then a ⟨i.val, h⟩ else r

theorem snocTuple_def {k n : ℕ} (a : Fin (k - 1) → Fin n) (r : Fin n) :
    snocTuple a r = fun i ↦ if h : i.val < k - 1 then a ⟨i.val, h⟩ else r := by rfl

@[simp]
theorem snocTuple_apply_lt {k n : ℕ} (a : Fin (k - 1) → Fin n) (r : Fin n)
    (i : Fin k) (h : i.val < k - 1) :
    snocTuple a r i = a ⟨i.val, h⟩ := by simp [snocTuple, h]

@[simp]
theorem snocTuple_apply_last {k n : ℕ} (a : Fin (k - 1) → Fin n) (r : Fin n)
    (i : Fin k) (h : ¬ i.val < k - 1) :
    snocTuple a r i = r := by simp [snocTuple, h]

/-- Extracts the first `k - 1` indices of a `k`-tuple when `1 ≤ k`. -/
def initTuple {k n : ℕ} (hk : 1 ≤ k) (j : Fin k → Fin n) : Fin (k - 1) → Fin n :=
  fun q ↦ j ⟨q.val, by omega⟩

@[simp]
theorem initTuple_apply {k n : ℕ} (hk : 1 ≤ k) (j : Fin k → Fin n) (q : Fin (k - 1)) :
    initTuple hk j q = j ⟨q.val, by omega⟩ := by rfl

/-! ### Directed Hypergraphs and Degree-Normalized Adjacency Tensors -/

/-- Underlying undirected `Mathlib` `Hypergraph` of a `DirectedHypergraph`, forgetting edge
orientation via `e⁻ ∪ e⁺`. -/
def directedToHypergraph {V : Type*} [DecidableEq V]
    (H : DirectedHypergraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s | ∃ e ∈ H.edges, ((e.tail ∪ e.head : Finset V) : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp]
theorem directedToHypergraph_vertexSet {V : Type*} [DecidableEq V]
    (H : DirectedHypergraph V) :
    (directedToHypergraph H).vertexSet = Set.univ := by rfl

/-- Predicate that a directed hypergraph represents an ordinary directed graph (`|e⁻| = |e⁺| = 1`
for every hyperedge). -/
def IsDigraph {V : Type*} (H : DirectedHypergraph V) : Prop :=
  ∀ e ∈ H.edges, #e.tail = 1 ∧ #e.head = 1

theorem isDigraph_def {V : Type*} (H : DirectedHypergraph V) :
    IsDigraph H = ∀ e ∈ H.edges, #e.tail = 1 ∧ #e.head = 1 := by rfl

@[simp]
theorem isDigraph_iff {V : Type*} {H : DirectedHypergraph V} :
    IsDigraph H ↔ ∀ e ∈ H.edges, #e.tail = 1 ∧ #e.head = 1 := by rfl

/-- Predicate that a directed hypergraph is `k`-uniform with a single tail vertex and `k - 1`
head vertices per hyperedge (broadcasting topology). -/
def IsOneTailUniform {V : Type*} (k : ℕ) (H : DirectedHypergraph V) : Prop :=
  2 ≤ k ∧ ∀ e ∈ H.edges, #e.tail = 1 ∧ #e.head = k - 1

theorem isOneTailUniform_def {V : Type*} (k : ℕ) (H : DirectedHypergraph V) :
    IsOneTailUniform k H = (2 ≤ k ∧ ∀ e ∈ H.edges, #e.tail = 1 ∧ #e.head = k - 1) := by rfl

@[simp]
theorem isOneTailUniform_iff {V : Type*} {k : ℕ} {H : DirectedHypergraph V} :
    IsOneTailUniform k H ↔ 2 ≤ k ∧ ∀ e ∈ H.edges, #e.tail = 1 ∧ #e.head = k - 1 := by rfl

/-- Predicate that a directed hypergraph is `k`-uniform with `k - 1` tail vertices and a single
head vertex per hyperedge (merging topology). -/
def IsOneHeadUniform {V : Type*} (k : ℕ) (H : DirectedHypergraph V) : Prop :=
  2 ≤ k ∧ ∀ e ∈ H.edges, #e.tail = k - 1 ∧ #e.head = 1

theorem isOneHeadUniform_def {V : Type*} (k : ℕ) (H : DirectedHypergraph V) :
    IsOneHeadUniform k H = (2 ≤ k ∧ ∀ e ∈ H.edges, #e.tail = k - 1 ∧ #e.head = 1) := by rfl

@[simp]
theorem isOneHeadUniform_iff {V : Type*} {k : ℕ} {H : DirectedHypergraph V} :
    IsOneHeadUniform k H ↔ 2 ≤ k ∧ ∀ e ∈ H.edges, #e.tail = k - 1 ∧ #e.head = 1 := by rfl

/-- Underlying `TauCeti.UniformHypergraph k V` of a `k`-uniform one-tail directed hypergraph. -/
noncomputable def toUniformHypergraphOfOneTail {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (H : DirectedHypergraph V) (hH : IsOneTailUniform k H) :
    TauCeti.UniformHypergraph k V where
  edges := (Set.toFinite {s : Finset V | ∃ e ∈ H.edges, e.tail ∪ e.head = s}).toFinset
  edge_card := by
    intro s hs
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨e, he, rfl⟩
    have hcard := hH.2 e he
    have h2 : 2 ≤ k := hH.1
    rw [Finset.card_union_of_disjoint e.disjoint, hcard.1, hcard.2]
    omega

/-- Finiteness of `DirectedHyperedge V` when `V` is finite. -/
theorem finite_directedHyperedge {V : Type*} [Finite V] : Finite (DirectedHyperedge V) :=
  Finite.of_injective (fun e : DirectedHyperedge V ↦ (e.tail, e.head))
    (fun _ _ h ↦ DirectedHyperedge.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Rewrites `Set.ncard` of a filtered finite edge set as a `Finset.filter` cardinality. -/
theorem ncard_filter_coe_finset {V : Type*} (E : Finset (DirectedHyperedge V))
    (P : DirectedHyperedge V → Prop) [DecidablePred P] :
    Set.ncard {e ∈ (E : Set (DirectedHyperedge V)) | P e} = #(E.filter P) := by
  rw [show {e ∈ (E : Set (DirectedHyperedge V)) | P e} = ↑(E.filter P) by
      ext e; simp,
    Set.ncard_coe_finset]

/-- Outgoing degree `d_v = |{e ∈ E | e⁻ = {v}}|` of vertex `v` in a one-tail directed
hypergraph. -/
noncomputable def directedOutDegree {V : Type*} (H : DirectedHypergraph V) (v : V) : ℕ :=
  Set.ncard {e ∈ H.edges | e.tail = {v}}

theorem directedOutDegree_def {V : Type*} (H : DirectedHypergraph V) (v : V) :
    directedOutDegree H v = Set.ncard {e ∈ H.edges | e.tail = {v}} := by rfl

@[simp]
theorem directedOutDegree_apply {V : Type*} (H : DirectedHypergraph V) (v : V) :
    directedOutDegree H v = Set.ncard {e ∈ H.edges | e.tail = {v}} := by rfl

/-- Receiver vertex set `{j_1, ..., j_{k-1}}` of a `k`-tuple `j : Fin k → Fin n` (indices `i`
with `0 < i.val`). -/
def receiverFinset {k n : ℕ} (j : Fin k → Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin k ↦ 0 < i.val).image j

@[simp]
theorem receiverFinset_apply {k n : ℕ} (j : Fin k → Fin n) :
    receiverFinset j = (Finset.univ.filter fun i : Fin k ↦ 0 < i.val).image j := by rfl

/-- Tail vertex set `{j_0, ..., j_{k-2}}` of a `k`-tuple `j : Fin k → Fin n` (indices `i` with
`i.val + 1 < k`). -/
def tailFinset {k n : ℕ} (j : Fin k → Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin k ↦ i.val + 1 < k).image j

@[simp]
theorem tailFinset_apply {k n : ℕ} (j : Fin k → Fin n) :
    tailFinset j = (Finset.univ.filter fun i : Fin k ↦ i.val + 1 < k).image j := by rfl

/-- Degree-normalized adjacency tensor `A` of a `k`-uniform one-tail directed hypergraph on
`Fin n`: `A j = 1 / (d_{j_0} * (k - 1)!)` when `({j_0}, {j_1, ..., j_{k-1}}) ∈ E` with `k - 1`
distinct receivers, and `0` otherwise. -/
noncomputable def broadcastAdjTensor (k n : ℕ) (H : DirectedHypergraph (Fin n)) :
    CubicalTensor k n :=
  fun j ↦
    if h0 : 0 < k then
      let v0 := j ⟨0, h0⟩
      let headSet := receiverFinset j
      by
        classical
        exact if #headSet = k - 1 ∧ ∃ e ∈ H.edges, e.tail = {v0} ∧ e.head = headSet then
          (1 : ℝ) / ((directedOutDegree H v0 : ℝ) * ((k - 1).factorial : ℝ))
        else 0
    else 0

theorem broadcastAdjTensor_def (k n : ℕ) (H : DirectedHypergraph (Fin n)) :
    broadcastAdjTensor k n H = fun j ↦
      if h0 : 0 < k then
        let v0 := j ⟨0, h0⟩
        let headSet := receiverFinset j
        by
          classical
          exact if #headSet = k - 1 ∧ ∃ e ∈ H.edges, e.tail = {v0} ∧ e.head = headSet then
            (1 : ℝ) / ((directedOutDegree H v0 : ℝ) * ((k - 1).factorial : ℝ))
          else 0
      else 0 := by rfl

/-- Outgoing degree of a tail subset `S ⊆ V` in a one-head directed hypergraph:
`d_S = |{e ∈ E | e⁻ = S}|`. -/
noncomputable def directedTailSetDegree {V : Type*} (H : DirectedHypergraph V)
    (S : Finset V) : ℕ :=
  Set.ncard {e ∈ H.edges | e.tail = S}

theorem directedTailSetDegree_def {V : Type*} (H : DirectedHypergraph V) (S : Finset V) :
    directedTailSetDegree H S = Set.ncard {e ∈ H.edges | e.tail = S} := by rfl

@[simp]
theorem directedTailSetDegree_apply {V : Type*} (H : DirectedHypergraph V) (S : Finset V) :
    directedTailSetDegree H S = Set.ncard {e ∈ H.edges | e.tail = S} := by rfl

/-- Back-symmetric degree-normalized adjacency tensor `A` of a `k`-uniform one-head directed
hypergraph on `Fin n`: for each ordered `(k - 1)`-tuple of distinct tail vertices forming
`S = {j_0, ..., j_{k-2}}` and head `w = j_{k-1}`, `A j = 1 / d_S` if `(S, {w}) ∈ E` and `0`
otherwise. -/
noncomputable def mergeAdjTensor (k n : ℕ) (H : DirectedHypergraph (Fin n)) :
    CubicalTensor k n :=
  fun j ↦
    if hk : 0 < k then
      let tailSet := tailFinset j
      let w := j ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      by
        classical
        exact if #tailSet = k - 1 ∧ ∃ e ∈ H.edges, e.tail = tailSet ∧ e.head = {w} then
          (1 : ℝ) / (directedTailSetDegree H tailSet : ℝ)
        else 0
    else 0

theorem mergeAdjTensor_def (k n : ℕ) (H : DirectedHypergraph (Fin n)) :
    mergeAdjTensor k n H = fun j ↦
      if hk : 0 < k then
        let tailSet := tailFinset j
        let w := j ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
        by
          classical
          exact if #tailSet = k - 1 ∧ ∃ e ∈ H.edges, e.tail = tailSet ∧ e.head = {w} then
            (1 : ℝ) / (directedTailSetDegree H tailSet : ℝ)
          else 0
      else 0 := by rfl

/-! ### Simplex, Graph Markov Chains, and Entrywise KL Divergence -/

/-- The canonical probability simplex `{p : Fin n → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`
expressed via `Convexity.StdSimplex ℝ (Fin n)`. -/
def ProbSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range fun s : StdSimplex ℝ (Fin n) ↦ ⇑s.weights

theorem probSimplex_def (n : ℕ) :
    ProbSimplex n = Set.range fun s : StdSimplex ℝ (Fin n) ↦ ⇑s.weights := by rfl

@[simp]
theorem mem_probSimplex_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ ProbSimplex n ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  StdSimplex.mem_range_toFun_comp_weights_iff

/-- The strictly positive probability simplex `{p ∈ ℝ_{++}^n | 1ᵀ p = 1}`. -/
def PosProbSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | p ∈ ProbSimplex n ∧ ∀ i, 0 < p i}

theorem posProbSimplex_def (n : ℕ) :
    PosProbSimplex n = {p | p ∈ ProbSimplex n ∧ ∀ i, 0 < p i} := by rfl

@[simp]
theorem mem_posProbSimplex_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ PosProbSimplex n ↔ ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) ∧ ∀ i, 0 < p i := by
  simp [PosProbSimplex]

/-- Row-stochasticity of a nonnegative `n × n` transition matrix `T`: `T_{ij} ≥ 0` and
`∑_j T_{ij} = 1` for all `i`. -/
def IsRowStochasticMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j = 1

theorem isRowStochasticMatrix_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    IsRowStochasticMatrix T = ((∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j = 1) := by rfl

@[simp]
theorem isRowStochasticMatrix_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} :
    IsRowStochasticMatrix T ↔ (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j = 1 := by rfl

/-- One-step finite Markov chain distribution update `p_{t+1} = Tᵀ p_t`. -/
def markovStep {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  Tᵀ *ᵥ p

theorem markovStep_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    markovStep T p = Tᵀ *ᵥ p := by rfl

@[simp]
theorem markovStep_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (j : Fin n) :
    markovStep T p j = ∑ i, T i j * p i := by
  simp [markovStep, mulVec, dotProduct, transpose_apply]

/-- Ergodicity of a finite-state Markov chain with row-stochastic transition matrix `T`: `T`
admits a unique strictly positive stationary distribution `p ∈ PosProbSimplex n` (`Tᵀ p = p`),
and for every initial distribution `p_0 ∈ ProbSimplex n` the iterates `p_{t+1} = Tᵀ p_t`
converge to `p`. -/
def IsErgodicMarkovMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃! p : Fin n → ℝ, p ∈ PosProbSimplex n ∧ markovStep T p = p ∧
    ∀ p₀ ∈ ProbSimplex n,
      Filter.Tendsto (fun t : ℕ ↦ (markovStep T)^[t] p₀) Filter.atTop (nhds p)

theorem isErgodicMarkovMatrix_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    IsErgodicMarkovMatrix T =
      (∃! p : Fin n → ℝ, p ∈ PosProbSimplex n ∧ markovStep T p = p ∧
        ∀ p₀ ∈ ProbSimplex n,
          Filter.Tendsto (fun t : ℕ ↦ (markovStep T)^[t] p₀) Filter.atTop (nhds p)) := by rfl

/-- Extended-real entrywise Kullback-Leibler divergence `D(x, a)` for `x, a ≥ 0`: `0` when
`x ≤ 0`, `((x * log(x / a)) : EReal)` when `a > 0` and `x > 0`, and `⊤` when `a ≤ 0` and
`x > 0`. -/
noncomputable def klDivEntry (x a : ℝ) : EReal :=
  if x ≤ 0 then 0
  else if 0 < a then ((x * Real.log (x / a) : ℝ) : EReal)
  else ⊤

theorem klDivEntry_def (x a : ℝ) :
    klDivEntry x a =
      if x ≤ 0 then 0
      else if 0 < a then ((x * Real.log (x / a) : ℝ) : EReal)
      else ⊤ := by rfl

@[simp]
theorem klDivEntry_of_nonpos {x : ℝ} (hx : x ≤ 0) (a : ℝ) :
    klDivEntry x a = 0 := by simp [klDivEntry, hx]

@[simp]
theorem klDivEntry_of_pos_of_pos {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    klDivEntry x a = ((x * Real.log (x / a) : ℝ) : EReal) := by
  simp [klDivEntry, not_le.mpr hx, ha]

@[simp]
theorem klDivEntry_of_pos_of_nonpos {x a : ℝ} (hx : 0 < x) (ha : a ≤ 0) :
    klDivEntry x a = ⊤ := by
  simp [klDivEntry, not_le.mpr hx, not_lt.mpr ha]

/-- Finite real-valued Kullback-Leibler sum `∑_j B_j log(B_j / A_j)` on tensors satisfying
`SupportSubset B A` (with `0 * log(0 / 0) = 0` and `0 * log(0 / a) = 0`). -/
noncomputable def tensorKL {k n : ℕ} (B A : CubicalTensor k n) : ℝ :=
  ∑ j : Fin k → Fin n, B j * Real.log (B j / A j)

@[simp]
theorem tensorKL_apply {k n : ℕ} (B A : CubicalTensor k n) :
    tensorKL B A = ∑ j : Fin k → Fin n, B j * Real.log (B j / A j) := by rfl

/-- Pivot-weighted broadcasting Kullback-Leibler divergence
`∑_j p_{j_0} B_j log(B_j / A_j)`, equal to the relative entropy of the joint hyperedge-step law
`P_j = p_{j_0} B_j` with respect to `K_j = p_{j_0} A_j`. -/
noncomputable def pivotWeightedBroadcastKL {k n : ℕ}
    (p : Fin n → ℝ) (B A : CubicalTensor k n) : ℝ :=
  if hk : 0 < k then
    ∑ j : Fin k → Fin n, p (j ⟨0, hk⟩) * (B j * Real.log (B j / A j))
  else 0

theorem pivotWeightedBroadcastKL_def {k n : ℕ}
    (p : Fin n → ℝ) (B A : CubicalTensor k n) :
    pivotWeightedBroadcastKL p B A =
      if hk : 0 < k then
        ∑ j : Fin k → Fin n, p (j ⟨0, hk⟩) * (B j * Real.log (B j / A j))
      else 0 := by rfl

@[simp]
theorem pivotWeightedBroadcastKL_of_pos {k n : ℕ} (hk : 0 < k)
    (p : Fin n → ℝ) (B A : CubicalTensor k n) :
    pivotWeightedBroadcastKL p B A =
      ∑ j : Fin k → Fin n, p (j ⟨0, hk⟩) * (B j * Real.log (B j / A j)) := by
  simp [pivotWeightedBroadcastKL, hk]

end Papers.arxiv_2603_12098
