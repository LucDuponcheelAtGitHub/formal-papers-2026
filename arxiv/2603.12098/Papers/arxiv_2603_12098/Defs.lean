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

public import Papers.arxiv_2603_12098.TensorHypergraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Broadcasting, Merging, and Many-to-Many MERW Definitions

This module defines the uniform and non-uniform broadcasting, merging, and many-to-many
maximum-entropy random walk (MERW) dynamics, constraint polytopes, Dobrushin row-variation
coefficients, and Sinkhorn-Schrodinger scaling maps from Sections III, IV, and VI of
`arXiv:2603.12098v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12098.broadcastStep`, `Papers.arxiv_2603_12098.BroadcastAdmissible`,
  `Papers.arxiv_2603_12098.NonuniformBroadcastAdmissible`,
  `Papers.arxiv_2603_12098.projectedBroadcastKernel`,
  `Papers.arxiv_2603_12098.sinkhornBroadcastStep`,
  `Papers.arxiv_2603_12098.dampedSinkhornBroadcastStep`: uniform and non-uniform broadcasting
  dynamics, constraint polytopes, projected node kernels, and Sinkhorn-Schrodinger iterations.
* `Papers.arxiv_2603_12098.mergeStep`, `Papers.arxiv_2603_12098.MergeAdmissible`,
  `Papers.arxiv_2603_12098.NonuniformMergeAdmissible`,
  `Papers.arxiv_2603_12098.IsStronglyErgodicMerge`, `Papers.arxiv_2603_12098.mergeRowVar`,
  `Papers.arxiv_2603_12098.mergePhi`, `Papers.arxiv_2603_12098.mergePhiInv`,
  `Papers.arxiv_2603_12098.sinkhornMergeStep`: uniform and non-uniform merging dynamics,
  constraint polytopes, Dobrushin row-variation coefficients, receiver scaling equation `Φ_j`, and
  power-weighted Sinkhorn-Schrodinger iterations.
* `Papers.arxiv_2603_12098.manyToManyStep`, `Papers.arxiv_2603_12098.ManyToManyAdmissible`:
  many-to-many hypergraph MERW dynamics and constraints.

## Source correspondence

* `main.tex:206-477` (Broadcasting MERWs: `prob:1`, `prop:1`, `prob:nonuniform-prime`,
  `prop:pro2`, projected kernel, `alg:sinkhorn-broadcast-nonuniform`)
* `main.tex:489-1208` (Merging MERWs: `eq:uniform-merge-dynamics`, `prob:3`, `prop:4`,
  `prob:nonuniform-merge`, `prop:5`, `def:merge-strong-ergodic`, `eq:merge-rowvar`,
  `eq:Phi-merge`, `lem:Phi-merge`, `alg:sinkhorn-merge-nonuniform`)
* `main.tex:1442-1466` (Many-to-many directed hypergraph MERWs)

## Formalization notes

See `README.md` (`## Formalization Notes`) for statement discrepancies and
repaired formulations on `arXiv:2603.12098v2`. Both the literal source definitions and their
repaired counterparts are provided in Section III so that counterexamples and repaired theorems
share identical canonical carriers.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix Convexity

/-! ### Broadcasting MERWs: Dynamics, Constraints, Projected Kernel, and Scaling -/

/-- Row-sum contraction `(B ×_{2,...,k} {1, ..., 1})_a = ∑_{j : j_0 = a} B_j`. -/
def broadcastRowSum {k n : ℕ} (B : CubicalTensor k n) (a : Fin n) : ℝ :=
  if hk : 0 < k then
    ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨0, hk⟩ = a), B j
  else 0

theorem broadcastRowSum_def {k n : ℕ} (B : CubicalTensor k n) :
    broadcastRowSum B = fun a ↦
      if hk : 0 < k then
        ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨0, hk⟩ = a), B j
      else 0 := by rfl

@[simp]
theorem broadcastRowSum_of_pos {k n : ℕ} (hk : 0 < k) (B : CubicalTensor k n) (a : Fin n) :
    broadcastRowSum B a =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨0, hk⟩ = a), B j := by
  simp [broadcastRowSum, hk]

/-- Uniform broadcasting node-marginal update
`p_{t+1} = B ×_1 p_t ×_{3,...,k} {1, ..., 1}`. -/
def broadcastStep {k n : ℕ} (B : CubicalTensor k n) (p : Fin n → ℝ) (r : Fin n) : ℝ :=
  if hk : 2 ≤ k then
    ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨1, by omega⟩ = r),
      p (j ⟨0, by omega⟩) * B j
  else 0

theorem broadcastStep_def {k n : ℕ} (B : CubicalTensor k n) (p : Fin n → ℝ) :
    broadcastStep B p = fun r ↦
      if hk : 2 ≤ k then
        ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨1, by omega⟩ = r),
          p (j ⟨0, by omega⟩) * B j
      else 0 := by rfl

@[simp]
theorem broadcastStep_of_two_le {k n : ℕ} (hk : 2 ≤ k)
    (B : CubicalTensor k n) (p : Fin n → ℝ) (r : Fin n) :
    broadcastStep B p r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨1, by omega⟩ = r),
        p (j ⟨0, by omega⟩) * B j := by
  simp [broadcastStep, hk]

/-- Admissible class `B(p)` of uniform broadcasting kernels (`eq:constraint`). -/
def BroadcastAdmissible (k n : ℕ) (p : Fin n → ℝ) : Set (CubicalTensor k n) :=
  {B | IsNonnegTensor B ∧ IsFrontSymmetric B ∧
    (∀ a, broadcastRowSum B a = 1) ∧ broadcastStep B p = p}

theorem broadcastAdmissible_def (k n : ℕ) (p : Fin n → ℝ) :
    BroadcastAdmissible k n p =
      {B | IsNonnegTensor B ∧ IsFrontSymmetric B ∧
        (∀ a, broadcastRowSum B a = 1) ∧ broadcastStep B p = p} := by rfl

@[simp]
theorem mem_broadcastAdmissible_iff {k n : ℕ} {p : Fin n → ℝ} {B : CubicalTensor k n} :
    B ∈ BroadcastAdmissible k n p ↔
      IsNonnegTensor B ∧ IsFrontSymmetric B ∧
        (∀ a, broadcastRowSum B a = 1) ∧ broadcastStep B p = p := by rfl

/-- Support-restricted feasible set `{B ∈ B(p) | Supp(B) ⊆ Supp(A)}` of Problem 1. -/
def BroadcastFeasible (k n : ℕ) (p : Fin n → ℝ) (A : CubicalTensor k n) :
    Set (CubicalTensor k n) :=
  {B | B ∈ BroadcastAdmissible k n p ∧ SupportSubset B A}

theorem broadcastFeasible_def (k n : ℕ) (p : Fin n → ℝ) (A : CubicalTensor k n) :
    BroadcastFeasible k n p A =
      {B | B ∈ BroadcastAdmissible k n p ∧ SupportSubset B A} := by rfl

@[simp]
theorem mem_broadcastFeasible_iff {k n : ℕ} {p : Fin n → ℝ}
    {A B : CubicalTensor k n} :
    B ∈ BroadcastFeasible k n p A ↔ B ∈ BroadcastAdmissible k n p ∧ SupportSubset B A := by
  rfl

/-- Pivot-weighted reference tensor `K_{j_1,...,j_k} = p_{j_1} A_{j_1,...,j_k}` for uniform
broadcasting. -/
def broadcastPrior {k n : ℕ} (p : Fin n → ℝ) (A : CubicalTensor k n) : CubicalTensor k n :=
  if hk : 0 < k then fun j ↦ p (j ⟨0, hk⟩) * A j else 0

theorem broadcastPrior_def {k n : ℕ} (p : Fin n → ℝ) (A : CubicalTensor k n) :
    broadcastPrior p A = if hk : 0 < k then fun j ↦ p (j ⟨0, hk⟩) * A j else 0 := by rfl

@[simp]
theorem broadcastPrior_apply_of_pos {k n : ℕ} (hk : 0 < k)
    (p : Fin n → ℝ) (A : CubicalTensor k n) (j : Fin k → Fin n) :
    broadcastPrior p A j = p (j ⟨0, hk⟩) * A j := by
  simp [broadcastPrior, hk]

/-- Multiplicative outer-product scaling `K ⊙ (u ∘ v ∘ ... ∘ v)` for broadcasting
(`eq:close-form1`): `(broadcastScale K u v)_j = K_j * u_{j_0} * ∏_{m > 0} v_{j_m}`. -/
def broadcastScale {k n : ℕ} (K : CubicalTensor k n) (u v : Fin n → ℝ) : CubicalTensor k n :=
  if hk : 0 < k then
    fun j ↦ K j * u (j ⟨0, hk⟩) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val), v (j i)
  else 0

theorem broadcastScale_def {k n : ℕ} (K : CubicalTensor k n) (u v : Fin n → ℝ) :
    broadcastScale K u v =
      if hk : 0 < k then
        fun j ↦ K j * u (j ⟨0, hk⟩) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val), v (j i)
      else 0 := by rfl

@[simp]
theorem broadcastScale_apply_of_pos {k n : ℕ} (hk : 0 < k)
    (K : CubicalTensor k n) (u v : Fin n → ℝ) (j : Fin k → Fin n) :
    broadcastScale K u v j = K j * u (j ⟨0, hk⟩) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val), v (j i) := by
  simp [broadcastScale, hk]

/-- Pivot-exponentiated scaling `(K_j * u_{j_0} * ∏_{m > 0} (v_{j_m})^{p_{j_0}})` characterizing
the unweighted Problem 1 optimizer for general non-uniform `p`. -/
noncomputable def broadcastPowScale {k n : ℕ}
    (K : CubicalTensor k n) (p u v : Fin n → ℝ) : CubicalTensor k n :=
  if hk : 0 < k then
    fun j ↦ K j * u (j ⟨0, hk⟩) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val), (v (j i)) ^ (p (j ⟨0, hk⟩))
  else 0

theorem broadcastPowScale_def {k n : ℕ} (K : CubicalTensor k n) (p u v : Fin n → ℝ) :
    broadcastPowScale K p u v =
      if hk : 0 < k then
        fun j ↦ K j * u (j ⟨0, hk⟩) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val), (v (j i)) ^ (p (j ⟨0, hk⟩))
      else 0 := by rfl

@[simp]
theorem broadcastPowScale_apply_of_pos {k n : ℕ} (hk : 0 < k)
    (K : CubicalTensor k n) (p u v : Fin n → ℝ) (j : Fin k → Fin n) :
    broadcastPowScale K p u v j = K j * u (j ⟨0, hk⟩) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val), (v (j i)) ^ (p (j ⟨0, hk⟩)) := by
  simp [broadcastPowScale, hk]

/-- Layered family of cubical tensors indexed by arities `k : ℕ` (used over `k ∈ Icc 2 K`). -/
abbrev LayeredTensor (n : ℕ) : Type := (k : ℕ) → CubicalTensor k n

/-- Non-uniform broadcasting node-marginal update
`p_{t+1} = ∑_{k=2}^K λ_k (B^{(k)} ×_1 p_t ×_{3,...,k} {1, ..., 1})` (`eq:nonuniform-dynamics`). -/
def nonuniformBroadcastStep (K n : ℕ) (lam : ℕ → ℝ) (B : LayeredTensor n)
    (p : Fin n → ℝ) (r : Fin n) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, lam k * broadcastStep (B k) p r

theorem nonuniformBroadcastStep_def (K n : ℕ) (lam : ℕ → ℝ) (B : LayeredTensor n)
    (p : Fin n → ℝ) :
    nonuniformBroadcastStep K n lam B p =
      fun r ↦ ∑ k ∈ Finset.Icc 2 K, lam k * broadcastStep (B k) p r := by rfl

@[simp]
theorem nonuniformBroadcastStep_apply (K n : ℕ) (lam : ℕ → ℝ) (B : LayeredTensor n)
    (p : Fin n → ℝ) (r : Fin n) :
    nonuniformBroadcastStep K n lam B p r =
      ∑ k ∈ Finset.Icc 2 K, lam k * broadcastStep (B k) p r := by rfl

/-- Admissible class `B_{≤ K}(p)` of non-uniform broadcasting tensor families
(`eq:constraint2`). -/
def NonuniformBroadcastAdmissible (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) :
    Set (LayeredTensor n) :=
  {B | (∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (B k) ∧ IsFrontSymmetric (B k)) ∧
    (∀ a, ∑ k ∈ Finset.Icc 2 K, lam k * broadcastRowSum (B k) a = 1) ∧
    nonuniformBroadcastStep K n lam B p = p}

@[simp]
theorem mem_nonuniformBroadcastAdmissible_iff {K n : ℕ} {lam : ℕ → ℝ}
    {p : Fin n → ℝ} {B : LayeredTensor n} :
    B ∈ NonuniformBroadcastAdmissible K n lam p ↔
      (∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (B k) ∧ IsFrontSymmetric (B k)) ∧
      (∀ a, ∑ k ∈ Finset.Icc 2 K, lam k * broadcastRowSum (B k) a = 1) ∧
      nonuniformBroadcastStep K n lam B p = p := by rfl

/-- Support-restricted feasible set of Problem 2 (`prob:nonuniform-prime`), identifying tensor
families on active layers `k ∈ Icc 2 K` by canonical zero-extension outside `Icc 2 K`. -/
def NonuniformBroadcastFeasible (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) : Set (LayeredTensor n) :=
  {B | B ∈ NonuniformBroadcastAdmissible K n lam p ∧
    (∀ k ∈ Finset.Icc 2 K, SupportSubset (B k) (A k)) ∧
    ∀ k ∉ Finset.Icc 2 K, B k = 0}

@[simp]
theorem mem_nonuniformBroadcastFeasible_iff {K n : ℕ} {lam : ℕ → ℝ}
    {p : Fin n → ℝ} {A B : LayeredTensor n} :
    B ∈ NonuniformBroadcastFeasible K n lam p A ↔
      B ∈ NonuniformBroadcastAdmissible K n lam p ∧
      (∀ k ∈ Finset.Icc 2 K, SupportSubset (B k) (A k)) ∧
      ∀ k ∉ Finset.Icc 2 K, B k = 0 := by rfl

/-- Layer-weighted KL objective of Problem 2 (`eq:obj2`). -/
noncomputable def nonuniformBroadcastKL (K n : ℕ) (lam : ℕ → ℝ)
    (B A : LayeredTensor n) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, lam k * tensorKL (B k) (A k)

@[simp]
theorem nonuniformBroadcastKL_apply (K n : ℕ) (lam : ℕ → ℝ) (B A : LayeredTensor n) :
    nonuniformBroadcastKL K n lam B A =
      ∑ k ∈ Finset.Icc 2 K, lam k * tensorKL (B k) (A k) := by rfl

/-- Layer- and pivot-weighted broadcasting KL objective
`∑_{k=2}^K λ_k ∑_j p_{j_0} B^{(k)}_j log(B^{(k)}_j / A^{(k)}_j)`. -/
noncomputable def nonuniformPivotBroadcastKL (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (B A : LayeredTensor n) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, lam k * pivotWeightedBroadcastKL p (B k) (A k)

@[simp]
theorem nonuniformPivotBroadcastKL_apply (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (B A : LayeredTensor n) :
    nonuniformPivotBroadcastKL K n lam p B A =
      ∑ k ∈ Finset.Icc 2 K, lam k * pivotWeightedBroadcastKL p (B k) (A k) := by rfl

/-- Projected node-level transition matrix
`P = ∑_{k=2}^K λ_k (B^{(k)} ×_{3,...,k} {1, ..., 1})` (`main.tex:378-380`). -/
def projectedBroadcastKernel (K n : ℕ) (lam : ℕ → ℝ) (B : LayeredTensor n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a r ↦
    ∑ k ∈ Finset.Icc 2 K, lam k *
      if hk : 2 ≤ k then
        ∑ j ∈ Finset.univ.filter
          (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧ j ⟨1, by omega⟩ = r), B k j
      else 0

theorem projectedBroadcastKernel_def (K n : ℕ) (lam : ℕ → ℝ) (B : LayeredTensor n) :
    projectedBroadcastKernel K n lam B = Matrix.of fun a r ↦
      ∑ k ∈ Finset.Icc 2 K, lam k *
        if hk : 2 ≤ k then
          ∑ j ∈ Finset.univ.filter
            (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧ j ⟨1, by omega⟩ = r), B k j
        else 0 := by rfl

@[simp]
theorem projectedBroadcastKernel_apply (K n : ℕ) (lam : ℕ → ℝ) (B : LayeredTensor n)
    (a r : Fin n) :
    projectedBroadcastKernel K n lam B a r =
      ∑ k ∈ Finset.Icc 2 K, lam k *
        if hk : 2 ≤ k then
          ∑ j ∈ Finset.univ.filter
            (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧ j ⟨1, by omega⟩ = r), B k j
        else 0 := by rfl

/-- Mixture row-marginal `φ(u, v)` for scaled broadcasting tensors (`eq:marginals`, summed with
layer weights `λ_k` to match `eq:constraint2`). -/
def broadcastPhi (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (u v : Fin n → ℝ) (a : Fin n) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K,
    lam k * broadcastRowSum (broadcastScale (broadcastPrior p (A k)) u v) a

@[simp]
theorem broadcastPhi_apply (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (u v : Fin n → ℝ) (a : Fin n) :
    broadcastPhi K n lam p A u v a =
      ∑ k ∈ Finset.Icc 2 K,
        lam k * broadcastRowSum (broadcastScale (broadcastPrior p (A k)) u v) a := by rfl

/-- Mixture receiver-marginal `η(u, v)` for scaled broadcasting tensors (`eq:marginals`). -/
def broadcastEta (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (u v : Fin n → ℝ) (r : Fin n) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K,
    lam k * broadcastStep (broadcastScale (broadcastPrior p (A k)) u v) p r

@[simp]
theorem broadcastEta_apply (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (u v : Fin n → ℝ) (r : Fin n) :
    broadcastEta K n lam p A u v r =
      ∑ k ∈ Finset.Icc 2 K,
        lam k * broadcastStep (broadcastScale (broadcastPrior p (A k)) u v) p r := by rfl

/-- One alternating step `(u, v) ↦ (u⁺, v⁺)` of Algorithm 1 (`alg:sinkhorn-broadcast-nonuniform`)
with literal exponent `1` on `p ⊘ η`. -/
noncomputable def sinkhornBroadcastStep (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  let u' : Fin n → ℝ := fun a ↦ uv.1 a / broadcastPhi K n lam p A uv.1 uv.2 a
  let v' : Fin n → ℝ := fun r ↦ uv.2 r * (p r / broadcastEta K n lam p A u' uv.2 r)
  (u', v')

theorem sinkhornBroadcastStep_def (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    sinkhornBroadcastStep K n lam p A uv =
      let u' : Fin n → ℝ := fun a ↦ uv.1 a / broadcastPhi K n lam p A uv.1 uv.2 a
      let v' : Fin n → ℝ := fun r ↦ uv.2 r * (p r / broadcastEta K n lam p A u' uv.2 r)
      (u', v') := by rfl

/-- Per-arity receiver scaling `broadcastArityScale k n K u v = broadcastScale K u (v^{1/(k-1)})`,
matching the repaired KKT factorization of Proposition 2 across mixed arities `k ∈ Icc 2 K`. -/
noncomputable def broadcastArityScale (k n : ℕ) (K : CubicalTensor k n)
    (u v : Fin n → ℝ) : CubicalTensor k n :=
  broadcastScale K u (fun r ↦ (v r) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)))

theorem broadcastArityScale_def (k n : ℕ) (K : CubicalTensor k n) (u v : Fin n → ℝ) :
    broadcastArityScale k n K u v =
      broadcastScale K u (fun r ↦ (v r) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))) := by rfl

@[simp]
theorem broadcastArityScale_apply (k n : ℕ) (K : CubicalTensor k n)
    (u v : Fin n → ℝ) (j : Fin k → Fin n) :
    broadcastArityScale k n K u v j =
      broadcastScale K u (fun r ↦ (v r) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))) j := by rfl

/-- Repaired Sinkhorn-Schrodinger step for uniform and non-uniform broadcasting using the
per-arity dual-ascent parameterization `v^{(k)} = v^{1/(k-1)}` (which reduces in the `k`-uniform
case on `w = v^{1/(k-1)}` to `w⁺ = w ⊙ (p ⊘ η)^{1/(k-1)}`, and for `K = 2` coincides verbatim
with `sinkhornBroadcastStep`). -/
noncomputable def dampedSinkhornBroadcastStep (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  let phi : Fin n → ℝ := fun a ↦
    ∑ k ∈ Finset.Icc 2 K,
      lam k * broadcastRowSum (broadcastArityScale k n (broadcastPrior p (A k)) uv.1 uv.2) a
  let u' : Fin n → ℝ := fun a ↦ uv.1 a / phi a
  let eta : Fin n → ℝ := fun r ↦
    ∑ k ∈ Finset.Icc 2 K,
      lam k * broadcastStep (broadcastArityScale k n (broadcastPrior p (A k)) u' uv.2) p r
  let v' : Fin n → ℝ := fun r ↦ uv.2 r * (p r / eta r)
  (u', v')

theorem dampedSinkhornBroadcastStep_def (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) (uv : (Fin n → ℝ) × (Fin n → ℝ)) :
    dampedSinkhornBroadcastStep K n lam p A uv =
      let phi : Fin n → ℝ := fun a ↦
        ∑ k ∈ Finset.Icc 2 K,
          lam k * broadcastRowSum (broadcastArityScale k n (broadcastPrior p (A k)) uv.1 uv.2) a
      let u' : Fin n → ℝ := fun a ↦ uv.1 a / phi a
      let eta : Fin n → ℝ := fun r ↦
        ∑ k ∈ Finset.Icc 2 K,
          lam k * broadcastStep (broadcastArityScale k n (broadcastPrior p (A k)) u' uv.2) p r
      let v' : Fin n → ℝ := fun r ↦ uv.2 r * (p r / eta r)
      (u', v') := by rfl

/-! ### Merging MERWs: Dynamics, Constraints, Dobrushin Contraction, and Scaling -/

/-- Output-sum contraction `(M ×_k 1)_a = ∑_{r=1}^n M_{a, r}` (`main.tex:507`). -/
def mergeOutSum {k n : ℕ} (M : CubicalTensor k n) : CubicalTensor (k - 1) n :=
  fun a ↦ ∑ r : Fin n, M (snocTuple a r)

theorem mergeOutSum_def {k n : ℕ} (M : CubicalTensor k n) :
    mergeOutSum M = fun a ↦ ∑ r : Fin n, M (snocTuple a r) := by rfl

@[simp]
theorem mergeOutSum_apply {k n : ℕ} (M : CubicalTensor k n) (a : Fin (k - 1) → Fin n) :
    mergeOutSum M a = ∑ r : Fin n, M (snocTuple a r) := by rfl

/-- Uniform merging homogeneous polynomial transition map
`f(p) = M ×_{1,...,k-1} {p, ..., p}` (`eq:uniform-merge-dynamics`, `eq:homogeneous-kernel`). -/
def mergeStep {k n : ℕ} (M : CubicalTensor k n) (p : Fin n → ℝ) (r : Fin n) : ℝ :=
  ∑ a : Fin (k - 1) → Fin n, (∏ q : Fin (k - 1), p (a q)) * M (snocTuple a r)

theorem mergeStep_def {k n : ℕ} (M : CubicalTensor k n) (p : Fin n → ℝ) :
    mergeStep M p =
      fun r ↦ ∑ a : Fin (k - 1) → Fin n, (∏ q : Fin (k - 1), p (a q)) * M (snocTuple a r) := by
  rfl

@[simp]
theorem mergeStep_apply {k n : ℕ} (M : CubicalTensor k n) (p : Fin n → ℝ) (r : Fin n) :
    mergeStep M p r =
      ∑ a : Fin (k - 1) → Fin n, (∏ q : Fin (k - 1), p (a q)) * M (snocTuple a r) := by rfl

/-- Predicate that `M` is a nonnegative output-stochastic merging transition tensor:
`M ≥ 0`, back-symmetric in its `k - 1` tail modes, and `M ×_k 1 = I` (all-ones tensor). -/
def IsOutputStochasticMerge {k n : ℕ} (M : CubicalTensor k n) : Prop :=
  IsNonnegTensor M ∧ IsBackSymmetric M ∧ ∀ a : Fin (k - 1) → Fin n, mergeOutSum M a = 1

@[simp]
theorem isOutputStochasticMerge_iff {k n : ℕ} {M : CubicalTensor k n} :
    IsOutputStochasticMerge M ↔
      IsNonnegTensor M ∧ IsBackSymmetric M ∧ ∀ a : Fin (k - 1) → Fin n, mergeOutSum M a = 1 := by
  rfl

/-- Admissible class `M_k(p)` of uniform merging transition tensors (`eq:merge-constraint`). -/
def MergeAdmissible (k n : ℕ) (p : Fin n → ℝ) : Set (CubicalTensor k n) :=
  {M | IsOutputStochasticMerge M ∧ mergeStep M p = p}

@[simp]
theorem mem_mergeAdmissible_iff {k n : ℕ} {p : Fin n → ℝ} {M : CubicalTensor k n} :
    M ∈ MergeAdmissible k n p ↔ IsOutputStochasticMerge M ∧ mergeStep M p = p := by rfl

/-- Support-restricted feasible set `{M ∈ M_k(p) | Supp(M) ⊆ Supp(A)}` of Problem 3. -/
def MergeFeasible (k n : ℕ) (p : Fin n → ℝ) (A : CubicalTensor k n) :
    Set (CubicalTensor k n) :=
  {M | M ∈ MergeAdmissible k n p ∧ SupportSubset M A}

@[simp]
theorem mem_mergeFeasible_iff {k n : ℕ} {p : Fin n → ℝ} {A M : CubicalTensor k n} :
    M ∈ MergeFeasible k n p A ↔ M ∈ MergeAdmissible k n p ∧ SupportSubset M A := by rfl

/-- Pivot weight `ω^{(k)}_{j_1,...,j_{k-1}} = ∏_{q=1}^{k-1} p_{j_q}` (`main.tex:553, 717`). -/
def mergePivotWeight {k n : ℕ} (p : Fin n → ℝ) (a : Fin (k - 1) → Fin n) : ℝ :=
  ∏ q : Fin (k - 1), p (a q)

theorem mergePivotWeight_def {k n : ℕ} (p : Fin n → ℝ) :
    mergePivotWeight (k := k) p = fun a ↦ ∏ q : Fin (k - 1), p (a q) := by rfl

@[simp]
theorem mergePivotWeight_apply {k n : ℕ} (p : Fin n → ℝ) (a : Fin (k - 1) → Fin n) :
    mergePivotWeight p a = ∏ q : Fin (k - 1), p (a q) := by rfl

/-- Pivot-weighted reference tensor `K_{j_1,...,j_k} = (∏_{q=1}^{k-1} p_{j_q}) A_{j_1,...,j_k}`
for uniform merging (`main.tex:528`). -/
def mergePrior {k n : ℕ} (p : Fin n → ℝ) (A : CubicalTensor k n) : CubicalTensor k n :=
  if hk : 1 ≤ k then
    fun j ↦ mergePivotWeight p (initTuple hk j) * A j
  else 0

theorem mergePrior_def {k n : ℕ} (p : Fin n → ℝ) (A : CubicalTensor k n) :
    mergePrior p A =
      if hk : 1 ≤ k then
        fun j ↦ mergePivotWeight p (initTuple hk j) * A j
      else 0 := by rfl

@[simp]
theorem mergePrior_apply_of_le {k n : ℕ} (hk : 1 ≤ k)
    (p : Fin n → ℝ) (A : CubicalTensor k n) (j : Fin k → Fin n) :
    mergePrior p A j = (∏ q : Fin (k - 1), p (initTuple hk j q)) * A j := by
  simp [mergePrior, hk, mergePivotWeight]

/-- Multiplicative scaling `K_{j_1,...,j_k} U_{j_1,...,j_{k-1}} v_{j_k}^{ω_{j_1,...,j_{k-1}}}`
for merging (`eq:merging_factorization`, `eq:close-form2-merge`, `main.tex:546-553, 709-714`). -/
noncomputable def mergePowScale {k n : ℕ} (K : CubicalTensor k n) (p : Fin n → ℝ)
    (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ) : CubicalTensor k n :=
  if hk : 1 ≤ k then
    fun j ↦ K j * U (initTuple hk j) *
      (v (j ⟨k - 1, by omega⟩)) ^ (mergePivotWeight p (initTuple hk j))
  else 0

theorem mergePowScale_def {k n : ℕ} (K : CubicalTensor k n) (p : Fin n → ℝ)
    (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ) :
    mergePowScale K p U v =
      if hk : 1 ≤ k then
        fun j ↦ K j * U (initTuple hk j) *
          (v (j ⟨k - 1, by omega⟩)) ^ (mergePivotWeight p (initTuple hk j))
      else 0 := by rfl

@[simp]
theorem mergePowScale_apply_of_le {k n : ℕ} (hk : 1 ≤ k)
    (K : CubicalTensor k n) (p : Fin n → ℝ) (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ)
    (j : Fin k → Fin n) :
    mergePowScale K p U v j = K j * U (initTuple hk j) *
      (v (j ⟨k - 1, by omega⟩)) ^ (∏ q : Fin (k - 1), p (initTuple hk j q)) := by
  simp [mergePowScale, hk, mergePivotWeight]

/-- Non-uniform merging polynomial transition map
`F(p) = ∑_{k=2}^K λ_k (M^{(k)} ×_{1,...,k-1} {p, ..., p})` (`eq:nonuniform-merge-dynamics`). -/
def nonuniformMergeStep (K n : ℕ) (lam : ℕ → ℝ) (M : LayeredTensor n)
    (p : Fin n → ℝ) (r : Fin n) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, lam k * mergeStep (M k) p r

theorem nonuniformMergeStep_def (K n : ℕ) (lam : ℕ → ℝ) (M : LayeredTensor n)
    (p : Fin n → ℝ) :
    nonuniformMergeStep K n lam M p =
      fun r ↦ ∑ k ∈ Finset.Icc 2 K, lam k * mergeStep (M k) p r := by rfl

@[simp]
theorem nonuniformMergeStep_apply (K n : ℕ) (lam : ℕ → ℝ) (M : LayeredTensor n)
    (p : Fin n → ℝ) (r : Fin n) :
    nonuniformMergeStep K n lam M p r =
      ∑ k ∈ Finset.Icc 2 K, lam k * mergeStep (M k) p r := by rfl

/-- Admissible class `M_{≤ K}(p)` of non-uniform merging tensor families
(`eq:constraint2-merge`). -/
def NonuniformMergeAdmissible (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) :
    Set (LayeredTensor n) :=
  {M | (∀ k ∈ Finset.Icc 2 K, IsOutputStochasticMerge (M k)) ∧
    nonuniformMergeStep K n lam M p = p}

@[simp]
theorem mem_nonuniformMergeAdmissible_iff {K n : ℕ} {lam : ℕ → ℝ}
    {p : Fin n → ℝ} {M : LayeredTensor n} :
    M ∈ NonuniformMergeAdmissible K n lam p ↔
      (∀ k ∈ Finset.Icc 2 K, IsOutputStochasticMerge (M k)) ∧
      nonuniformMergeStep K n lam M p = p := by rfl

/-- Support-restricted feasible set of Problem 4 (`prob:nonuniform-merge`). -/
def NonuniformMergeFeasible (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) : Set (LayeredTensor n) :=
  {M | M ∈ NonuniformMergeAdmissible K n lam p ∧
    (∀ k ∈ Finset.Icc 2 K, SupportSubset (M k) (A k)) ∧
    ∀ k ∉ Finset.Icc 2 K, M k = 0}

@[simp]
theorem mem_nonuniformMergeFeasible_iff {K n : ℕ} {lam : ℕ → ℝ}
    {p : Fin n → ℝ} {A M : LayeredTensor n} :
    M ∈ NonuniformMergeFeasible K n lam p A ↔
      M ∈ NonuniformMergeAdmissible K n lam p ∧
      (∀ k ∈ Finset.Icc 2 K, SupportSubset (M k) (A k)) ∧
      ∀ k ∉ Finset.Icc 2 K, M k = 0 := by rfl

/-- Layer-weighted KL objective `∑_{k=2}^K λ_k ∑ M^{(k)} log(M^{(k)} / A^{(k)})` of Problem 4
(`eq:obj2-merge`, `main.tex:697-700`). -/
noncomputable def nonuniformMergeKL (K n : ℕ) (lam : ℕ → ℝ)
    (M A : LayeredTensor n) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, lam k * tensorKL (M k) (A k)

@[simp]
theorem nonuniformMergeKL_apply (K n : ℕ) (lam : ℕ → ℝ) (M A : LayeredTensor n) :
    nonuniformMergeKL K n lam M A =
      ∑ k ∈ Finset.Icc 2 K, lam k * tensorKL (M k) (A k) := by rfl

/-- Vector `ℓ_1` norm `‖x‖_1 = ∑_{i=1}^n |x_i|` on `Fin n → ℝ`. -/
def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i|

@[simp]
theorem l1Norm_apply {n : ℕ} (x : Fin n → ℝ) :
    l1Norm x = ∑ i : Fin n, |x i| := by rfl

/-- Strong ergodicity of a state-distribution recursion `p_{t+1} = F(p_t)` on the probability
simplex `ProbSimplex n` (`def:merge-strong-ergodic`, `main.tex:781-785`): unique fixed point
`p⋆ ∈ ProbSimplex n` and global convergence `p_t → p⋆` for every initialization
`p_0 ∈ ProbSimplex n`. -/
def IsStronglyErgodicMerge {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃! pStar : Fin n → ℝ, pStar ∈ ProbSimplex n ∧ F pStar = pStar ∧
    ∀ p₀ ∈ ProbSimplex n,
      Filter.Tendsto (fun t : ℕ ↦ F^[t] p₀) Filter.atTop (nhds pStar)

theorem isStronglyErgodicMerge_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsStronglyErgodicMerge F =
      (∃! pStar : Fin n → ℝ, pStar ∈ ProbSimplex n ∧ F pStar = pStar ∧
        ∀ p₀ ∈ ProbSimplex n,
          Filter.Tendsto (fun t : ℕ ↦ F^[t] p₀) Filter.atTop (nhds pStar)) := by rfl

/-- Row-variation (Dobrushin) ergodicity coefficient
`δ(M) = max_{a, b} (1 / 2) ‖M_{a,:} - M_{b,:}‖_1` of an order-`k` merging tensor
(`eq:merge-rowvar`), guarded when `n = 0` or `k = 0`. -/
noncomputable def mergeRowVar {k n : ℕ} (M : CubicalTensor k n) : ℝ :=
  if h : 0 < n ∧ 1 ≤ k then
    have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    Finset.univ.sup' Finset.univ_nonempty
      fun ab : (Fin (k - 1) → Fin n) × (Fin (k - 1) → Fin n) ↦
        (1 / 2 : ℝ) * ∑ r : Fin n, |M (snocTuple ab.1 r) - M (snocTuple ab.2 r)|
  else 0

theorem mergeRowVar_def {k n : ℕ} (M : CubicalTensor k n) :
    mergeRowVar M =
      if h : 0 < n ∧ 1 ≤ k then
        have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
        Finset.univ.sup' Finset.univ_nonempty
          fun ab : (Fin (k - 1) → Fin n) × (Fin (k - 1) → Fin n) ↦
            (1 / 2 : ℝ) * ∑ r : Fin n, |M (snocTuple ab.1 r) - M (snocTuple ab.2 r)|
      else 0 := by rfl

/-- Pivot-marginal tensor `ζ^{(k)}(U^{(k)}, v) = M^{(k)}(U^{(k)}, v) ×_k 1` under power-weighted
scaling (`eq:marginals-merge`, `main.tex:915-918`). -/
noncomputable def mergeZeta (k n : ℕ) (p : Fin n → ℝ) (A : CubicalTensor k n)
    (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ) : CubicalTensor (k - 1) n :=
  mergeOutSum (mergePowScale (mergePrior p A) p U v)

theorem mergeZeta_def (k n : ℕ) (p : Fin n → ℝ) (A : CubicalTensor k n)
    (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ) :
    mergeZeta k n p A U v = mergeOutSum (mergePowScale (mergePrior p A) p U v) := by rfl

@[simp]
theorem mergeZeta_apply (k n : ℕ) (p : Fin n → ℝ) (A : CubicalTensor k n)
    (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ) (a : Fin (k - 1) → Fin n) :
    mergeZeta k n p A U v a = mergeOutSum (mergePowScale (mergePrior p A) p U v) a := by rfl

/-- Receiver-marginal vector `ξ({U^{(k)}}_{k=2}^K, v)` for power-weighted non-uniform merging
tensors (`eq:marginals-merge`, `main.tex:920-927`). -/
noncomputable def mergeXi (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ) (r : Fin n) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K,
    lam k * mergeStep (mergePowScale (mergePrior p (A k)) p (U k) v) p r

theorem mergeXi_def (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ) :
    mergeXi K n lam p A U v = fun r ↦
      ∑ k ∈ Finset.Icc 2 K,
        lam k * mergeStep (mergePowScale (mergePrior p (A k)) p (U k) v) p r := by rfl

@[simp]
theorem mergeXi_apply (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ) (r : Fin n) :
    mergeXi K n lam p A U v r =
      ∑ k ∈ Finset.Icc 2 K,
        lam k * mergeStep (mergePowScale (mergePrior p (A k)) p (U k) v) p r := by rfl

/-- Scalar receiver-scaling function
`Φ_j(s) = ∑_{k=2}^K λ_k ∑_a ω^{(k)}_a K^{(k)}_{a, j} U^{(k)}_a s^{ω^{(k)}_a}`
(`eq:Phi-merge`, `main.tex:958-968`). -/
noncomputable def mergePhi (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K, lam k * ∑ a : Fin (k - 1) → Fin n,
    mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) *
      U k a * s ^ (mergePivotWeight p a)

theorem mergePhi_def (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) :
    mergePhi K n lam p A U j = fun s ↦
      ∑ k ∈ Finset.Icc 2 K, lam k * ∑ a : Fin (k - 1) → Fin n,
        mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) *
          U k a * s ^ (mergePivotWeight p a) := by rfl

@[simp]
theorem mergePhi_apply (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) (s : ℝ) :
    mergePhi K n lam p A U j s =
      ∑ k ∈ Finset.Icc 2 K, lam k * ∑ a : Fin (k - 1) → Fin n,
        mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) *
          U k a * s ^ (mergePivotWeight p a) := by rfl

/-- Unique positive inverse `Φ_j⁻¹(y)` of the receiver scaling function (`lem:Phi-merge`,
`eq:merge-v-update-nonuniform`, `main.tex:975-1025`), totalized to `1` outside the image. -/
noncomputable def mergePhiInv (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) (y : ℝ) : ℝ :=
  @dite ℝ (∃ s : ℝ, 0 < s ∧ mergePhi K n lam p A U j s = y) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 1)

theorem mergePhiInv_def (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) (y : ℝ) :
    mergePhiInv K n lam p A U j y =
      @dite ℝ (∃ s : ℝ, 0 < s ∧ mergePhi K n lam p A U j s = y) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 1) := by
  rfl

/-- One cycle `(U, v) ↦ (U⁺, v⁺)` of Algorithm 2 (`alg:sinkhorn-merge-nonuniform`,
`main.tex:1137-1190`): layerwise output-stochasticity scaling
`U^{(k)} ← U^{(k)} ⊙ (I ⊘ ζ^{(k)}(U^{(k)}, v))` (`k ∈ Icc 2 K`) followed by the exact scalar
receiver solves `v_j ← Φ_j⁻¹(p_j)`. -/
noncomputable def sinkhornMergeStep (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n)
    (Uv : ((k : ℕ) → CubicalTensor (k - 1) n) × (Fin n → ℝ)) :
    ((k : ℕ) → CubicalTensor (k - 1) n) × (Fin n → ℝ) :=
  let U' : (k : ℕ) → CubicalTensor (k - 1) n := fun k a ↦
    if k ∈ Finset.Icc 2 K then
      Uv.1 k a / mergeZeta k n p (A k) (Uv.1 k) Uv.2 a
    else Uv.1 k a
  let v' : Fin n → ℝ := fun j ↦ mergePhiInv K n lam p A U' j (p j)
  (U', v')

theorem sinkhornMergeStep_def (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n)
    (Uv : ((k : ℕ) → CubicalTensor (k - 1) n) × (Fin n → ℝ)) :
    sinkhornMergeStep K n lam p A Uv =
      let U' : (k : ℕ) → CubicalTensor (k - 1) n := fun k a ↦
        if k ∈ Finset.Icc 2 K then
          Uv.1 k a / mergeZeta k n p (A k) (Uv.1 k) Uv.2 a
        else Uv.1 k a
      let v' : Fin n → ℝ := fun j ↦ mergePhiInv K n lam p A U' j (p j)
      (U', v') := by rfl

/-! ### Section VI Discussion: Many-to-Many `(r, s)` MERWs -/

/-- Fiberwise head-sum `(E^{(r,s)} ×_{r+1,...,r+s} {1, ..., 1})_a` of an `(r, s)` many-to-many
transition tensor for a fixed tail tuple `a : Fin r → Fin n` (`main.tex:1449-1454`). -/
def manyToManyOutSum {r s n : ℕ} (E : CubicalTensor (r + s) n) (a : Fin r → Fin n) : ℝ :=
  ∑ b : Fin s → Fin n, E (Fin.append a b)

@[simp]
theorem manyToManyOutSum_apply {r s n : ℕ} (E : CubicalTensor (r + s) n)
    (a : Fin r → Fin n) :
    manyToManyOutSum E a = ∑ b : Fin s → Fin n, E (Fin.append a b) := by rfl

/-- Node-marginal recursion
`p_{t+1} = E^{(r,s)} ×_{1,...,r} {p_t, ..., p_t} ×_{r+2,...,r+s} {1, ..., 1}`
for an `(r, s)` many-to-many directed hypergraph random walk (`main.tex:1456-1464`). -/
def manyToManyStep {r s n : ℕ} (E : CubicalTensor (r + s) n)
    (p : Fin n → ℝ) (w : Fin n) : ℝ :=
  if hs : 0 < s then
    ∑ a : Fin r → Fin n, (∏ q : Fin r, p (a q)) *
      ∑ b ∈ Finset.univ.filter (fun b : Fin s → Fin n ↦ b ⟨0, hs⟩ = w),
        E (Fin.append a b)
  else 0

theorem manyToManyStep_def {r s n : ℕ} (E : CubicalTensor (r + s) n) (p : Fin n → ℝ) :
    manyToManyStep E p = fun w ↦
      if hs : 0 < s then
        ∑ a : Fin r → Fin n, (∏ q : Fin r, p (a q)) *
          ∑ b ∈ Finset.univ.filter (fun b : Fin s → Fin n ↦ b ⟨0, hs⟩ = w),
            E (Fin.append a b)
      else 0 := by rfl

@[simp]
theorem manyToManyStep_of_pos {r s n : ℕ} (hs : 0 < s)
    (E : CubicalTensor (r + s) n) (p : Fin n → ℝ) (w : Fin n) :
    manyToManyStep E p w =
      ∑ a : Fin r → Fin n, (∏ q : Fin r, p (a q)) *
        ∑ b ∈ Finset.univ.filter (fun b : Fin s → Fin n ↦ b ⟨0, hs⟩ = w),
          E (Fin.append a b) := by
  simp [manyToManyStep, hs]

/-- Admissible class of `(r, s)` many-to-many transition tensors (`main.tex:1444-1465`). -/
def ManyToManyAdmissible (r s n : ℕ) (p : Fin n → ℝ) :
    Set (CubicalTensor (r + s) n) :=
  {E | IsNonnegTensor E ∧ IsBiSymmetric E ∧
    (∀ a : Fin r → Fin n, manyToManyOutSum E a = 1) ∧
    manyToManyStep E p = p}

@[simp]
theorem mem_manyToManyAdmissible_iff {r s n : ℕ} {p : Fin n → ℝ}
    {E : CubicalTensor (r + s) n} :
    E ∈ ManyToManyAdmissible r s n p ↔
      IsNonnegTensor E ∧ IsBiSymmetric E ∧
      (∀ a : Fin r → Fin n, manyToManyOutSum E a = 1) ∧
      manyToManyStep E p = p := by rfl

/-- Support-restricted feasible set for `(r, s)` many-to-many KL projection. -/
def ManyToManyFeasible (r s n : ℕ) (p : Fin n → ℝ)
    (A : CubicalTensor (r + s) n) : Set (CubicalTensor (r + s) n) :=
  {E | E ∈ ManyToManyAdmissible r s n p ∧ SupportSubset E A}

@[simp]
theorem mem_manyToManyFeasible_iff {r s n : ℕ} {p : Fin n → ℝ}
    {A E : CubicalTensor (r + s) n} :
    E ∈ ManyToManyFeasible r s n p A ↔
      E ∈ ManyToManyAdmissible r s n p ∧ SupportSubset E A := by rfl

end Papers.arxiv_2603_12098
