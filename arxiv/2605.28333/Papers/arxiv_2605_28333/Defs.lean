module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Maas, "High-Quality
   Multi-Constraint Hypergraph Partitioning via Greedy Rebalancing", arXiv:2605.28333,
   https://arxiv.org/abs/2605.28333. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.LoadBalancing.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Multi-Constraint Hypergraph Partitioning and $L_1^u$ Imbalance Definitions

Core definitions for the formalization of Nikolai Maas,
*High-Quality Multi-Constraint Hypergraph Partitioning via Greedy Rebalancing* (`arXiv:2605.28333`),
covering Section 2 (`sec:preliminaries`), Section 4.1 (`definition:l1_imbalance`),
Section 4.2 (`sec:l1_rebalancing`), Section 4.3 (`sec:fallback`), and Appendix D
(`sec:app_fallback_variants`).

## Main definitions

- `WeightedHypergraph`: a weighted hypergraph `H = (V, E, c, ω)` built on Mathlib's
  `Hypergraph V`, with `d`-dimensional nonnegative vertex weights `c : V → Fin d → ℝ` and
  strictly positive hyperedge weights `ω : Set V → ℝ` on `E(H)`.
- `block`, `moveVertex`: blocks `V_i` of a `k`-way partition `π : V → Fin k` and single-vertex
  reassignment `moveVertex π v target`.
- `WeightedHypergraph.vertexSetWeight`, `WeightedHypergraph.totalWeight`,
  `WeightedHypergraph.blockWeight`, `WeightedHypergraph.IsNormalized`,
  `WeightedHypergraph.IsBalanced`, `WeightedHypergraph.maxVertexWeight`: vertex-set weights,
  normalized average block weight `1` per dimension, `ε`-balance, and maximum vertex weight `δ`.
- `edgeConnectivity`, `WeightedHypergraph.connectivity`: hyperedge connectivity `λ(e)` and
  partition connectivity objective `(λ - 1)(Π)`.
- `WeightedHypergraph.blockL1Imbalance`, `WeightedHypergraph.l1Imbalance`,
  `WeightedHypergraph.blockVecL1Imbalance`, `WeightedHypergraph.vecL1Imbalance`:
  scalar and per-dimension vector `L_1^u` imbalance metrics (Definition 1 and Section 4.2).
- `WeightedHypergraph.connectivityGain`, `WeightedHypergraph.balanceGain`,
  `WeightedHypergraph.moveRating`, `WeightedHypergraph.cappedMaxVertexWeight`,
  `WeightedHypergraph.perDimUpperLimit`: greedy rebalancing gains, move rating `r(v, V_i)`, and
  per-dimension upper weight limits.
- `WeightedHypergraph.vertexL1Norm`, `WeightedHypergraph.fallbackRating`,
  `WeightedHypergraph.fallbackBeta2`, `WeightedHypergraph.postprocessingFitScore`:
  fallback heuristic ratings from Section 4.3 and Appendix D, and the Section 5 postprocessing
  fit score.
- `WeightedHypergraph.toLoadBalancingGame`: single-dimension correspondence with
  `Cslib.GameTheory.LoadBalancingGame.identical`.
-/

public section

namespace Papers.arxiv_2605_28333

open Finset

/-- A weighted hypergraph `H = (V, E, c, ω)` with `d`-dimensional nonnegative vertex weights and
strictly positive hyperedge weights, extending Mathlib's `Hypergraph V` with vertex set `V`.

This generalizes the `[0, 1]^d` vertex-weight codomain stated in Section 2 (`main.tex:279`) to
arbitrary nonnegative vertex weights; unit-boundedness is captured separately by
`WeightedHypergraph.HasUnitBoundedWeights`. -/
@[ext]
structure WeightedHypergraph (V : Type*) (d : ℕ) where
  /-- The underlying Mathlib hypergraph on vertex type `V`. -/
  toHypergraph : Hypergraph V
  /-- Every element of `V` is a vertex of the underlying hypergraph. -/
  vertexSet_eq_univ : toHypergraph.vertexSet = Set.univ
  /-- Multi-dimensional vertex weights `c : V → Fin d → ℝ`. -/
  vertexWeight : V → Fin d → ℝ
  /-- All vertex weights are nonnegative. -/
  vertexWeight_nonneg : ∀ v j, 0 ≤ vertexWeight v j
  /-- Hyperedge weight function `ω : Set V → ℝ`. -/
  edgeWeight : Set V → ℝ
  /-- Every hyperedge in `E(H)` has strictly positive weight. -/
  edgeWeight_pos : ∀ e ∈ toHypergraph.edgeSet, 0 < edgeWeight e

section Partitions

variable {V : Type*} {k : ℕ}

/-- The `i`-th block `V_i = {v ∈ V | π v = i}` of a `k`-way partition `π : V → Fin k`. -/
def block [Fintype V] (π : V → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter fun v ↦ π v = i

/-- Membership in block `i` holds iff `π v = i`. -/
@[simp]
theorem mem_block [Fintype V] {π : V → Fin k} {i : Fin k} {v : V} :
    v ∈ block π i ↔ π v = i := by
  simp [block]

/-- Distinct blocks of a `k`-way partition are disjoint. -/
theorem disjoint_block [Fintype V] (π : V → Fin k) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (block π i) (block π j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_block] at hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- The blocks of a `k`-way partition cover the entire vertex set `V`. -/
theorem biUnion_block [Fintype V] [DecidableEq V] (π : V → Fin k) :
    Finset.univ.biUnion (block π) = Finset.univ := by
  ext v
  simp

/-- Move a single vertex `v` to block `target`, leaving all other vertices in their current
blocks. -/
noncomputable def moveVertex (π : V → Fin k) (v : V) (target : Fin k) : V → Fin k := by
  classical exact Function.update π v target

/-- After moving `v` to `target`, vertex `v` belongs to block `target`. -/
@[simp]
theorem moveVertex_self (π : V → Fin k) (v : V) (target : Fin k) :
    moveVertex π v target v = target := by
  classical
  simp [moveVertex]

/-- Moving `v` leaves the block of every vertex `w ≠ v` unchanged. -/
@[simp]
theorem moveVertex_of_ne (π : V → Fin k) {v w : V} (target : Fin k) (hw : w ≠ v) :
    moveVertex π v target w = π w := by
  classical
  simp [moveVertex, hw]

/-- Moving a vertex to its current block does not change the partition. -/
@[simp]
theorem moveVertex_same (π : V → Fin k) (v : V) :
    moveVertex π v (π v) = π := by
  ext w
  by_cases hw : w = v
  · subst hw; simp
  · simp [hw]

/-- Moving `v` to `target` agrees with `Function.update` whenever `V` has `DecidableEq`. -/
theorem moveVertex_eq_update [DecidableEq V] (π : V → Fin k) (v : V) (target : Fin k) :
    moveVertex π v target = Function.update π v target := by
  ext w
  by_cases hw : w = v
  · subst hw; simp
  · simp [hw]

/-- Removing `v` from its source block `π v` when moving `v` to `target ≠ π v`. -/
theorem block_moveVertex_source [Fintype V] [DecidableEq V] (π : V → Fin k) (v : V)
    {target : Fin k} (ht : target ≠ π v) :
    block (moveVertex π v target) (π v) = (block π (π v)).erase v := by
  ext w
  by_cases hw : w = v
  · subst hw
    simp [ht]
  · simp [hw]

/-- Adding `v` to the target block when moving `v` to `target ≠ π v`. -/
theorem block_moveVertex_target [Fintype V] [DecidableEq V] (π : V → Fin k) (v : V)
    {target : Fin k} (ht : target ≠ π v) :
    block (moveVertex π v target) target = insert v (block π target) := by
  ext w
  by_cases hw : w = v
  · subst hw
    simp
  · simp [hw]

/-- Blocks other than `π v` and `target` are unchanged by moving `v` to `target`. -/
theorem block_moveVertex_other [Fintype V] (π : V → Fin k) (v : V) {target i : Fin k}
    (hi₁ : i ≠ π v) (hi₂ : i ≠ target) :
    block (moveVertex π v target) i = block π i := by
  ext w
  by_cases hw : w = v
  · subst hw
    simp [hi₁.symm, hi₂.symm]
  · simp [hw]

/-- The connectivity `λ(e) = |{V_i ∈ Π | V_i ∩ e ≠ ∅}|` of a hyperedge `e` under partition `π`
(`main.tex:287`). -/
noncomputable def edgeConnectivity (π : V → Fin k) (e : Set V) : ℕ :=
  ({i : Fin k | ∃ v ∈ e, π v = i} : Set (Fin k)).ncard

/-- `edgeConnectivity π e` equals the cardinality of the image `π '' e`. -/
theorem edgeConnectivity_eq_ncard_image (π : V → Fin k) (e : Set V) :
    edgeConnectivity π e = (π '' e).ncard := by
  rfl

/-- `edgeConnectivity π e` equals the number of blocks intersecting `e`. -/
theorem edgeConnectivity_eq_card_filter [Fintype V] (π : V → Fin k) (e : Set V) :
    edgeConnectivity π e =
      (by classical exact (Finset.univ.filter fun i : Fin k ↦ ∃ v ∈ block π i, v ∈ e).card) := by
  classical
  unfold edgeConnectivity
  have hset : ({i : Fin k | ∃ v ∈ e, π v = i} : Set (Fin k)) =
      ↑(Finset.univ.filter fun i : Fin k ↦ ∃ v ∈ block π i, v ∈ e) := by
    ext i
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

/-- A nonempty hyperedge has connectivity at least `1`. -/
theorem one_le_edgeConnectivity {π : V → Fin k} {e : Set V} (he : e.Nonempty) :
    1 ≤ edgeConnectivity π e := by
  rw [edgeConnectivity_eq_ncard_image]
  exact Set.ncard_pos (Set.toFinite _) |>.mpr (he.image π)

end Partitions

namespace WeightedHypergraph

section Weights

variable {V : Type*} {d k : ℕ}

/-- Every vertex weight coordinate lies in `[0, 1]` (`main.tex:279`). -/
def HasUnitBoundedWeights (H : WeightedHypergraph V d) : Prop :=
  ∀ v j, H.vertexWeight v j ≤ 1

/-- Characterization of `HasUnitBoundedWeights`. -/
theorem hasUnitBoundedWeights_iff (H : WeightedHypergraph V d) :
    H.HasUnitBoundedWeights ↔ ∀ v j, H.vertexWeight v j ≤ 1 := by rfl

/-- The `d`-dimensional weight vector `c(S)` of a finite vertex subset `S` (`main.tex:280`). -/
def vertexSetWeight (H : WeightedHypergraph V d) (S : Finset V) : Fin d → ℝ :=
  fun j ↦ ∑ v ∈ S, H.vertexWeight v j

/-- Coordinate evaluation of `vertexSetWeight`. -/
theorem vertexSetWeight_apply (H : WeightedHypergraph V d) (S : Finset V) (j : Fin d) :
    H.vertexSetWeight S j = ∑ v ∈ S, H.vertexWeight v j := by rfl

/-- Vertex-set weights are nonnegative in every dimension. -/
theorem vertexSetWeight_nonneg (H : WeightedHypergraph V d) (S : Finset V) (j : Fin d) :
    0 ≤ H.vertexSetWeight S j :=
  Finset.sum_nonneg fun v _ ↦ H.vertexWeight_nonneg v j

/-- Total hyperedge weight `ω(E') = ∑_{e ∈ E'} ω(e)` of a finite set of hyperedges
(`main.tex:280`). -/
def edgeSetWeight (H : WeightedHypergraph V d) (F : Finset (Set V)) : ℝ :=
  ∑ e ∈ F, H.edgeWeight e

/-- Total vertex weight vector `c(V)` of `H`. -/
def totalWeight [Fintype V] (H : WeightedHypergraph V d) : Fin d → ℝ :=
  H.vertexSetWeight Finset.univ

/-- Coordinate evaluation of `totalWeight`. -/
theorem totalWeight_apply [Fintype V] (H : WeightedHypergraph V d) (j : Fin d) :
    H.totalWeight j = ∑ v : V, H.vertexWeight v j := by rfl

/-- Weight vector `c(V_i)` of block `i` under partition `π`. -/
def blockWeight [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k) (i : Fin k) :
    Fin d → ℝ :=
  H.vertexSetWeight (block π i)

/-- Coordinate evaluation of `blockWeight`. -/
theorem blockWeight_apply [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k) (i : Fin k)
    (j : Fin d) :
    H.blockWeight π i j = ∑ v ∈ block π i, H.vertexWeight v j := by rfl

/-- Indicator-sum formula for `blockWeight`: `c(V_i)_j = ∑ v, if π v = i then c(v)_j else 0`. -/
theorem blockWeight_eq_sum_ite [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (i : Fin k) (j : Fin d) :
    H.blockWeight π i j = ∑ v : V, if π v = i then H.vertexWeight v j else 0 := by
  rw [H.blockWeight_apply, block, Finset.sum_filter]

/-- Block weights are nonnegative in every dimension. -/
theorem blockWeight_nonneg [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k) (i : Fin k)
    (j : Fin d) :
    0 ≤ H.blockWeight π i j :=
  H.vertexSetWeight_nonneg (block π i) j

/-- Every vertex's weight is at most the weight of its block. -/
theorem vertexWeight_le_blockWeight [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (v : V) (j : Fin d) :
    H.vertexWeight v j ≤ H.blockWeight π (π v) j := by
  rw [blockWeight_apply]
  exact Finset.single_le_sum (fun w _ ↦ H.vertexWeight_nonneg w j) (mem_block.mpr rfl)

/-- Summing block weights over all `k` blocks recovers the total vertex weight `c(V)_j`. -/
theorem sum_blockWeight [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k) (j : Fin d) :
    ∑ i : Fin k, H.blockWeight π i j = H.totalWeight j := by
  simp only [blockWeight_apply, totalWeight_apply, block]
  exact Finset.sum_fiberwise Finset.univ π (fun v ↦ H.vertexWeight v j)

/-- Moving `v` to `target ≠ π v` decreases the source block's weight by `c(v)`. -/
theorem blockWeight_moveVertex_source [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (v : V) {target : Fin k} (ht : target ≠ π v) (j : Fin d) :
    H.blockWeight (moveVertex π v target) (π v) j =
      H.blockWeight π (π v) j - H.vertexWeight v j := by
  classical
  rw [H.blockWeight_apply, block_moveVertex_source π v ht,
    Finset.sum_erase_eq_sub (mem_block.mpr rfl), H.blockWeight_apply]

/-- Moving `v` to `target ≠ π v` increases the target block's weight by `c(v)`. -/
theorem blockWeight_moveVertex_target [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (v : V) {target : Fin k} (ht : target ≠ π v) (j : Fin d) :
    H.blockWeight (moveVertex π v target) target j =
      H.blockWeight π target j + H.vertexWeight v j := by
  classical
  have hnotmem : v ∉ block π target := by
    simp [ht.symm]
  rw [H.blockWeight_apply, block_moveVertex_target π v ht, Finset.sum_insert hnotmem,
    H.blockWeight_apply, add_comm]

/-- Moving `v` to `target` leaves the weight of every block `i ∉ {π v, target}` unchanged. -/
theorem blockWeight_moveVertex_other [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (v : V) {target i : Fin k} (hi₁ : i ≠ π v) (hi₂ : i ≠ target) (j : Fin d) :
    H.blockWeight (moveVertex π v target) i j = H.blockWeight π i j := by
  rw [H.blockWeight_apply, block_moveVertex_other π v hi₁ hi₂, H.blockWeight_apply]

/-- Single-dimension identical-machine load-balancing game associated with dimension `j` of `H`,
connecting Section 2 (`main.tex:294`) to `Cslib.GameTheory.LoadBalancingGame.identical`. -/
def toLoadBalancingGame (H : WeightedHypergraph V d) (k : ℕ) (j : Fin d) :
    Cslib.GameTheory.LoadBalancingGame V (Fin k) :=
  Cslib.GameTheory.LoadBalancingGame.identical
    (fun v ↦ H.vertexWeight v j)
    (fun v ↦ H.vertexWeight_nonneg v j)

/-- Block weight in dimension `j` equals the machine load in the corresponding identical-machine
load-balancing game. -/
theorem blockWeight_eq_load [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k) (i : Fin k)
    (j : Fin d) :
    H.blockWeight π i j = (H.toLoadBalancingGame k j).load π i := by
  rw [Cslib.GameTheory.LoadBalancingGame.load_eq_sum_div]
  simp [toLoadBalancingGame, Cslib.GameTheory.LoadBalancingGame.identical,
    H.blockWeight_apply, block]

/-- Standing weight normalization (`main.tex:285`): `k > 0` and the average block weight
`(1 / k) * c(V)_j` equals `1` in every dimension `j ∈ Fin d`. -/
def IsNormalized [Fintype V] (H : WeightedHypergraph V d) (k : ℕ) : Prop :=
  0 < k ∧ ∀ j : Fin d, (1 / (k : ℝ)) * H.totalWeight j = 1

/-- Normalized hypergraphs have a positive number of blocks. -/
theorem IsNormalized.pos [Fintype V] {H : WeightedHypergraph V d} (h : H.IsNormalized k) :
    0 < k :=
  h.1

/-- Normalized hypergraphs satisfy `c(V)_j = k` in every dimension `j`. -/
theorem IsNormalized.totalWeight_eq [Fintype V] {H : WeightedHypergraph V d}
    (h : H.IsNormalized k) (j : Fin d) :
    H.totalWeight j = (k : ℝ) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have hj := h.2 j
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hk] at hj
  simpa using hj

/-- Characterization of `IsNormalized` in terms of `0 < k` and `c(V)_j = k`. -/
theorem isNormalized_iff_totalWeight_eq [Fintype V] (H : WeightedHypergraph V d) (k : ℕ) :
    H.IsNormalized k ↔ 0 < k ∧ ∀ j : Fin d, H.totalWeight j = (k : ℝ) := by
  constructor
  · intro h
    exact ⟨h.1, h.totalWeight_eq⟩
  · rintro ⟨hk, htot⟩
    refine ⟨hk, fun j ↦ ?_⟩
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [htot j, one_div, inv_mul_cancel₀ hk']

/-- In a normalized hypergraph, block weights in each dimension sum to `k`. -/
theorem IsNormalized.sum_blockWeight [Fintype V] {H : WeightedHypergraph V d}
    (h : H.IsNormalized k) (π : V → Fin k) (j : Fin d) :
    ∑ i : Fin k, H.blockWeight π i j = (k : ℝ) := by
  rw [H.sum_blockWeight, h.totalWeight_eq]

/-- A normalized hypergraph with `d > 0` has a nonempty vertex set. -/
theorem IsNormalized.nonempty_of_pos_dim [Fintype V] {H : WeightedHypergraph V d}
    (h : H.IsNormalized k) (hd : 0 < d) : Nonempty V := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : H.totalWeight ⟨0, hd⟩ = 0 := by
    simp [totalWeight_apply]
  have hk : H.totalWeight ⟨0, hd⟩ = (k : ℝ) := h.totalWeight_eq ⟨0, hd⟩
  have hpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr h.1
  linarith

/-- Averaging lemma: in a normalized hypergraph, if some block `i₁` has weight strictly exceeding
`1` in dimension `j`, then some other block `i₂ ≠ i₁` has weight strictly below `1` in dimension
`j`. -/
theorem IsNormalized.exists_blockWeight_lt_one [Fintype V] {H : WeightedHypergraph V d}
    (h : H.IsNormalized k) (π : V → Fin k) {i₁ : Fin k} {j : Fin d}
    (hi₁ : 1 < H.blockWeight π i₁ j) :
    ∃ i₂ : Fin k, i₂ ≠ i₁ ∧ H.blockWeight π i₂ j < 1 := by
  by_contra hno
  push Not at hno
  have hsum : ∑ _ : Fin k, (1 : ℝ) < ∑ i : Fin k, H.blockWeight π i j := by
    refine Finset.sum_lt_sum ?_ ⟨i₁, Finset.mem_univ i₁, hi₁⟩
    intro i _
    by_cases hi : i = i₁
    · subst hi; exact hi₁.le
    · exact hno i hi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    h.sum_blockWeight π j] at hsum
  exact lt_irrefl _ hsum

/-- A `k`-way partition `π` is `ε`-balanced if `c(V_i)_j ≤ 1 + ε` for every block `i` and
dimension `j` (`main.tex:286`). -/
def IsBalanced [Fintype V] (H : WeightedHypergraph V d) (ε : ℝ) (π : V → Fin k) : Prop :=
  ∀ i : Fin k, ∀ j : Fin d, H.blockWeight π i j ≤ 1 + ε

/-- Characterization of `IsBalanced`. -/
theorem isBalanced_iff [Fintype V] (H : WeightedHypergraph V d) (ε : ℝ) (π : V → Fin k) :
    H.IsBalanced ε π ↔ ∀ i : Fin k, ∀ j : Fin d, H.blockWeight π i j ≤ 1 + ε := by rfl

/-- Monotonicity of `IsBalanced` in the imbalance tolerance `ε`. -/
@[gcongr]
theorem IsBalanced.mono [Fintype V] {H : WeightedHypergraph V d} {ε₁ ε₂ : ℝ} {π : V → Fin k}
    (hε : ε₁ ≤ ε₂) (hbal : H.IsBalanced ε₁ π) : H.IsBalanced ε₂ π :=
  fun i j ↦ (hbal i j).trans (by linarith)

/-- For `d > 0`, `ε`-balance is equivalent to `‖c(V_i)‖_∞ ≤ 1 + ε` for every block `i`. -/
theorem isBalanced_iff_norm_le [Fintype V] (H : WeightedHypergraph V d) (hd : 0 < d)
    (ε : ℝ) (π : V → Fin k) :
    H.IsBalanced ε π ↔ ∀ i : Fin k, ‖H.blockWeight π i‖ ≤ 1 + ε := by
  constructor
  · intro hbal i
    have hnn : 0 ≤ 1 + ε := (H.blockWeight_nonneg π i ⟨0, hd⟩).trans (hbal i ⟨0, hd⟩)
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro j
    rw [Real.norm_of_nonneg (H.blockWeight_nonneg π i j)]
    exact hbal i j
  · intro hnorm i j
    have hj : ‖H.blockWeight π i j‖ ≤ ‖H.blockWeight π i‖ := norm_le_pi_norm (H.blockWeight π i) j
    rw [Real.norm_of_nonneg (H.blockWeight_nonneg π i j)] at hj
    exact hj.trans (hnorm i)

/-- For `d > 0`, failure of `ε`-balance is equivalent to the existence of a block with
`‖c(V_i)‖_∞ > 1 + ε`. -/
theorem not_isBalanced_iff_exists_norm_gt [Fintype V] (H : WeightedHypergraph V d) (hd : 0 < d)
    (ε : ℝ) (π : V → Fin k) :
    ¬ H.IsBalanced ε π ↔ ∃ i : Fin k, 1 + ε < ‖H.blockWeight π i‖ := by
  rw [H.isBalanced_iff_norm_le hd ε π]
  push Not
  rfl

/-- For `d = 1` and `k > 0`, `ε`-balance is equivalent to makespan at most `1 + ε` in the
corresponding identical-machine load-balancing game (`main.tex:294`). -/
theorem isBalanced_oneDim_iff_makespan_le [Fintype V] (H : WeightedHypergraph V 1)
    [NeZero k] (ε : ℝ) (π : V → Fin k) :
    H.IsBalanced ε π ↔ (H.toLoadBalancingGame k 0).makespan π ≤ 1 + ε := by
  rw [Cslib.GameTheory.LoadBalancingGame.makespan_le_iff]
  constructor
  · intro h i
    rw [← H.blockWeight_eq_load π i 0]
    exact h i 0
  · intro h i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [H.blockWeight_eq_load π i 0]
    exact h i

/-- Maximum vertex weight `δ = max_{v ∈ V, j ∈ [d]} c(v)_j` (`main.tex:393`), expressed via
Mathlib's canonical sup-norm on `V → Fin d → ℝ`. -/
noncomputable def maxVertexWeight [Fintype V] (H : WeightedHypergraph V d) : ℝ :=
  ‖H.vertexWeight‖

/-- The maximum vertex weight `δ` is always nonnegative. -/
theorem maxVertexWeight_nonneg [Fintype V] (H : WeightedHypergraph V d) :
    0 ≤ H.maxVertexWeight :=
  norm_nonneg H.vertexWeight

/-- Every vertex weight coordinate is bounded above by `δ = H.maxVertexWeight`. -/
theorem vertexWeight_le_maxVertexWeight [Fintype V] (H : WeightedHypergraph V d)
    (v : V) (j : Fin d) :
    H.vertexWeight v j ≤ H.maxVertexWeight := by
  have h1 : ‖H.vertexWeight v j‖ ≤ ‖H.vertexWeight v‖ := norm_le_pi_norm (H.vertexWeight v) j
  have h2 : ‖H.vertexWeight v‖ ≤ ‖H.vertexWeight‖ := norm_le_pi_norm H.vertexWeight v
  rw [Real.norm_of_nonneg (H.vertexWeight_nonneg v j)] at h1
  exact h1.trans h2

/-- Characterization of `H.maxVertexWeight ≤ r` for `0 ≤ r`. -/
theorem maxVertexWeight_le_iff [Fintype V] (H : WeightedHypergraph V d) {r : ℝ} (hr : 0 ≤ r) :
    H.maxVertexWeight ≤ r ↔ ∀ v j, H.vertexWeight v j ≤ r := by
  constructor
  · intro h v j
    exact (H.vertexWeight_le_maxVertexWeight v j).trans h
  · intro h
    rw [maxVertexWeight, pi_norm_le_iff_of_nonneg hr]
    intro v
    rw [pi_norm_le_iff_of_nonneg hr]
    intro j
    rw [Real.norm_of_nonneg (H.vertexWeight_nonneg v j)]
    exact h v j

/-- When `V` and `Fin d` are nonempty, `maxVertexWeight` is attained by some vertex and
dimension. -/
theorem exists_vertexWeight_eq_maxVertexWeight [Fintype V] [Nonempty V]
    (H : WeightedHypergraph V d) (hd : 0 < d) :
    ∃ v : V, ∃ j : Fin d, H.vertexWeight v j = H.maxVertexWeight := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨v, hv⟩ := (IsGreatest.pi_norm H.vertexWeight).1
  obtain ⟨j, hj⟩ := (IsGreatest.pi_norm (H.vertexWeight v)).1
  dsimp only at hv hj
  refine ⟨v, j, ?_⟩
  rw [maxVertexWeight, ← hv, ← hj, Real.norm_of_nonneg (H.vertexWeight_nonneg v j)]

/-- The `(λ - 1)` connectivity objective `(λ - 1)(Π) = ∑_{e ∈ E} (λ(e) - 1) ω(e)`
(`main.tex:292`). -/
noncomputable def connectivity [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k) : ℝ :=
  ∑ e ∈ (Set.toFinite H.toHypergraph.edgeSet).toFinset,
    ((edgeConnectivity π e : ℝ) - 1) * H.edgeWeight e

/-- If every hyperedge of `H` is nonempty, the connectivity objective is nonnegative. -/
theorem connectivity_nonneg [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (hne : ∀ e ∈ H.toHypergraph.edgeSet, e.Nonempty) :
    0 ≤ H.connectivity π := by
  unfold connectivity
  refine Finset.sum_nonneg fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset] at he
  have h1 : (1 : ℝ) ≤ (edgeConnectivity π e : ℝ) := by
    exact_mod_cast one_le_edgeConnectivity (hne e he)
  exact mul_nonneg (sub_nonneg.mpr h1) (H.edgeWeight_pos e he).le

end Weights

section L1Imbalance

variable {V : Type*} {d k : ℕ}

/-- The `L_1^u` imbalance of block `V_i` for scalar upper weight limit `u ∈ ℝ`:
`L_1^u(V_i) = ∑_{j ∈ [d]} max(c(V_i)_j - u, 0)` (Definition 1, `main.tex:408`). -/
def blockL1Imbalance [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) (i : Fin k) : ℝ :=
  ∑ j : Fin d, max (H.blockWeight π i j - u) 0

/-- The total `L_1^u` imbalance of partition `Π` for scalar upper weight limit `u ∈ ℝ`:
`L_1^u(Π) = ∑_i L_1^u(V_i)` (Definition 1, `main.tex:408`). -/
def l1Imbalance [Fintype V] (H : WeightedHypergraph V d) (u : ℝ) (π : V → Fin k) : ℝ :=
  ∑ i : Fin k, H.blockL1Imbalance u π i

/-- Per-dimension extension of block `L_1^u` imbalance to vector upper limits `u : Fin d → ℝ`
(`main.tex:492-493`). -/
def blockVecL1Imbalance [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (i : Fin k) : ℝ :=
  ∑ j : Fin d, max (H.blockWeight π i j - u j) 0

/-- Per-dimension extension of total `L_1^u` imbalance to vector upper limits `u : Fin d → ℝ`
(`main.tex:492-493`). -/
def vecL1Imbalance [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) : ℝ :=
  ∑ i : Fin k, H.blockVecL1Imbalance u π i

/-- Sum formula for `blockL1Imbalance`. -/
theorem blockL1Imbalance_eq_sum [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) (i : Fin k) :
    H.blockL1Imbalance u π i = ∑ j : Fin d, max (H.blockWeight π i j - u) 0 := by rfl

/-- Sum formula for `l1Imbalance`. -/
theorem l1Imbalance_eq_sum [Fintype V] (H : WeightedHypergraph V d) (u : ℝ) (π : V → Fin k) :
    H.l1Imbalance u π = ∑ i : Fin k, H.blockL1Imbalance u π i := by rfl

/-- Sum formula for `blockVecL1Imbalance`. -/
theorem blockVecL1Imbalance_eq_sum [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (i : Fin k) :
    H.blockVecL1Imbalance u π i = ∑ j : Fin d, max (H.blockWeight π i j - u j) 0 := by rfl

/-- Sum formula for `vecL1Imbalance`. -/
theorem vecL1Imbalance_eq_sum [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) :
    H.vecL1Imbalance u π = ∑ i : Fin k, H.blockVecL1Imbalance u π i := by rfl

/-- Moving `v` to `target` leaves the vector `L_1^u` imbalance of every block `i ∉ {π v, target}`
unchanged. -/
theorem blockVecL1Imbalance_moveVertex_other [Fintype V] (H : WeightedHypergraph V d)
    (u : Fin d → ℝ) (π : V → Fin k) (v : V) {target i : Fin k}
    (hi₁ : i ≠ π v) (hi₂ : i ≠ target) :
    H.blockVecL1Imbalance u (moveVertex π v target) i = H.blockVecL1Imbalance u π i := by
  simp only [blockVecL1Imbalance_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [H.blockWeight_moveVertex_other π v hi₁ hi₂ j]

/-- Moving `v` to `target` leaves the scalar `L_1^u` imbalance of every block `i ∉ {π v, target}`
unchanged. -/
theorem blockL1Imbalance_moveVertex_other [Fintype V] (H : WeightedHypergraph V d)
    (u : ℝ) (π : V → Fin k) (v : V) {target i : Fin k} (hi₁ : i ≠ π v) (hi₂ : i ≠ target) :
    H.blockL1Imbalance u (moveVertex π v target) i = H.blockL1Imbalance u π i :=
  H.blockVecL1Imbalance_moveVertex_other (fun _ ↦ u) π v hi₁ hi₂

/-- Scalar `blockL1Imbalance` is the constant-vector specialization of `blockVecL1Imbalance`. -/
@[simp]
theorem blockVecL1Imbalance_const [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) (i : Fin k) :
    H.blockVecL1Imbalance (fun _ ↦ u) π i = H.blockL1Imbalance u π i := by rfl

/-- Scalar `l1Imbalance` is the constant-vector specialization of `vecL1Imbalance`. -/
@[simp]
theorem vecL1Imbalance_const [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) :
    H.vecL1Imbalance (fun _ ↦ u) π = H.l1Imbalance u π := by rfl

/-- Block vector `L_1^u` imbalance is nonnegative. -/
theorem blockVecL1Imbalance_nonneg [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (i : Fin k) :
    0 ≤ H.blockVecL1Imbalance u π i :=
  Finset.sum_nonneg fun j _ ↦ le_max_right (H.blockWeight π i j - u j) 0

/-- Total vector `L_1^u` imbalance is nonnegative. -/
theorem vecL1Imbalance_nonneg [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) :
    0 ≤ H.vecL1Imbalance u π :=
  Finset.sum_nonneg fun i _ ↦ H.blockVecL1Imbalance_nonneg u π i

/-- Block `L_1^u` imbalance is nonnegative. -/
theorem blockL1Imbalance_nonneg [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) (i : Fin k) :
    0 ≤ H.blockL1Imbalance u π i :=
  H.blockVecL1Imbalance_nonneg (fun _ ↦ u) π i

/-- Total `L_1^u` imbalance is nonnegative. -/
theorem l1Imbalance_nonneg [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) :
    0 ≤ H.l1Imbalance u π :=
  H.vecL1Imbalance_nonneg (fun _ ↦ u) π

/-- Single-vertex move relation decreasing total `L_1^u` imbalance (`main.tex:419, 439`). -/
def IsImbalanceReducingMove [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π π' : V → Fin k) : Prop :=
  ∃ (v : V) (target : Fin k),
    π' = moveVertex π v target ∧ H.l1Imbalance u π' < H.l1Imbalance u π

/-- Characterization of `IsImbalanceReducingMove`. -/
theorem isImbalanceReducingMove_iff [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π π' : V → Fin k) :
    H.IsImbalanceReducingMove u π π' ↔
      ∃ (v : V) (target : Fin k),
        π' = moveVertex π v target ∧ H.l1Imbalance u π' < H.l1Imbalance u π := by rfl

/-- Any `IsImbalanceReducingMove` strictly decreases `l1Imbalance`. -/
theorem IsImbalanceReducingMove.l1Imbalance_lt [Fintype V] {H : WeightedHypergraph V d}
    {u : ℝ} {π π' : V → Fin k} (h : H.IsImbalanceReducingMove u π π') :
    H.l1Imbalance u π' < H.l1Imbalance u π :=
  let ⟨_, _, _, hlt⟩ := h
  hlt

/-- Any `IsImbalanceReducingMove` moves a vertex to a strictly different block. -/
theorem IsImbalanceReducingMove.exists_ne_target [Fintype V] {H : WeightedHypergraph V d}
    {u : ℝ} {π π' : V → Fin k} (h : H.IsImbalanceReducingMove u π π') :
    ∃ (v : V) (target : Fin k),
      target ≠ π v ∧ π' = moveVertex π v target ∧ H.l1Imbalance u π' < H.l1Imbalance u π := by
  obtain ⟨v, target, rfl, hlt⟩ := h
  refine ⟨v, target, ?_, rfl, hlt⟩
  intro heq
  rw [heq, moveVertex_same] at hlt
  exact lt_irrefl _ hlt

end L1Imbalance

section GreedyAndFallback

variable {V : Type*} {d k : ℕ}

/-- Connectivity gain `Δ(λ - 1)(v, V_i) = (λ - 1)(Π) - (λ - 1)(Π')` of moving `v` to block
`target` (`main.tex:465`). -/
noncomputable def connectivityGain [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (v : V) (target : Fin k) : ℝ :=
  H.connectivity π - H.connectivity (moveVertex π v target)

/-- Scalar balance gain `Δ L_1^u(v, V_i) = L_1^u(Π) - L_1^u(Π')` of moving `v` to block `target`
(`main.tex:466`). -/
noncomputable def balanceGain [Fintype V] (H : WeightedHypergraph V d) (u : ℝ) (π : V → Fin k)
    (v : V) (target : Fin k) : ℝ :=
  H.l1Imbalance u π - H.l1Imbalance u (moveVertex π v target)

/-- Vector balance gain `Δ L_1^u(v, V_i) = L_1^u(Π) - L_1^u(Π')` for per-dimension upper limits
`u : Fin d → ℝ` (`main.tex:466, 492-493`). -/
noncomputable def vecBalanceGain [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (v : V) (target : Fin k) : ℝ :=
  H.vecL1Imbalance u π - H.vecL1Imbalance u (moveVertex π v target)

/-- Difference formula for `balanceGain`. -/
theorem balanceGain_eq_sub [Fintype V] (H : WeightedHypergraph V d) (u : ℝ) (π : V → Fin k)
    (v : V) (target : Fin k) :
    H.balanceGain u π v target = H.l1Imbalance u π - H.l1Imbalance u (moveVertex π v target) :=
  by rfl

/-- Difference formula for `vecBalanceGain`. -/
theorem vecBalanceGain_eq_sub [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (v : V) (target : Fin k) :
    H.vecBalanceGain u π v target =
      H.vecL1Imbalance u π - H.vecL1Imbalance u (moveVertex π v target) := by rfl

/-- Constant-vector specialization of `vecBalanceGain`. -/
@[simp]
theorem vecBalanceGain_const [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) (v : V) (target : Fin k) :
    H.vecBalanceGain (fun _ ↦ u) π v target = H.balanceGain u π v target := by rfl

/-- Greedy rebalancing move rating `r(v, V_i)` (`main.tex:470-474`). -/
noncomputable def moveRating [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) (v : V) (target : Fin k) : ℝ :=
  let cg := H.connectivityGain π v target
  let bg := H.balanceGain u π v target
  if cg < 0 then cg / bg else cg * bg

/-- Formula for `moveRating` when connectivity gain is strictly negative (`main.tex:471`). -/
theorem moveRating_of_neg [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) {v : V} {target : Fin k} (hcg : H.connectivityGain π v target < 0) :
    H.moveRating u π v target =
      H.connectivityGain π v target / H.balanceGain u π v target := by
  calc H.moveRating u π v target
      = if H.connectivityGain π v target < 0 then
          H.connectivityGain π v target / H.balanceGain u π v target
        else H.connectivityGain π v target * H.balanceGain u π v target := by rfl
    _ = H.connectivityGain π v target / H.balanceGain u π v target := by
        simp only [hcg, ↓reduceIte]

/-- Formula for `moveRating` when connectivity gain is nonnegative (`main.tex:472`). -/
theorem moveRating_of_nonneg [Fintype V] (H : WeightedHypergraph V d) (u : ℝ)
    (π : V → Fin k) {v : V} {target : Fin k} (hcg : 0 ≤ H.connectivityGain π v target) :
    H.moveRating u π v target =
      H.connectivityGain π v target * H.balanceGain u π v target := by
  calc H.moveRating u π v target
      = if H.connectivityGain π v target < 0 then
          H.connectivityGain π v target / H.balanceGain u π v target
        else H.connectivityGain π v target * H.balanceGain u π v target := by rfl
    _ = H.connectivityGain π v target * H.balanceGain u π v target := by
        simp only [not_lt.mpr hcg, ↓reduceIte]

/-- Per-dimension thresholded maximum vertex weight `δ'_j = min{t, max_v c(v)_j}`
(`main.tex:490`). -/
noncomputable def cappedMaxVertexWeight [Fintype V] (H : WeightedHypergraph V d)
    (t : ℝ) (j : Fin d) : ℝ :=
  min t ‖fun v ↦ H.vertexWeight v j‖

/-- Per-dimension upper weight limit `u_j = 1 + ε - δ'_j` (`main.tex:492`). -/
noncomputable def perDimUpperLimit [Fintype V] (H : WeightedHypergraph V d)
    (ε t : ℝ) (j : Fin d) : ℝ :=
  1 + ε - H.cappedMaxVertexWeight t j

/-- Vertex `L_1` weight norm `‖c(v)‖_1 = ∑_{j ∈ [d]} c(v)_j` (`main.tex:515, 577`). -/
def vertexL1Norm (H : WeightedHypergraph V d) (v : V) : ℝ :=
  ∑ j : Fin d, H.vertexWeight v j

/-- Sum formula for `vertexL1Norm`. -/
theorem vertexL1Norm_eq_sum (H : WeightedHypergraph V d) (v : V) :
    H.vertexL1Norm v = ∑ j : Fin d, H.vertexWeight v j := by rfl

/-- `vertexL1Norm` is nonnegative. -/
theorem vertexL1Norm_nonneg (H : WeightedHypergraph V d) (v : V) :
    0 ≤ H.vertexL1Norm v :=
  Finset.sum_nonneg fun j _ ↦ H.vertexWeight_nonneg v j

/-- `vertexL1Norm` equals the sum of absolute values `∑ j, |c(v)_j|`. -/
theorem vertexL1Norm_eq_sum_abs (H : WeightedHypergraph V d) (v : V) :
    H.vertexL1Norm v = ∑ j : Fin d, |H.vertexWeight v j| := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_of_nonneg (H.vertexWeight_nonneg v j)]

/-- Fallback weight-penalty factor `ρ_1(v) = 1 / ‖c(v)‖_1` (`main.tex:515, 1150`). -/
noncomputable def fallbackRho1 (H : WeightedHypergraph V d) (v : V) : ℝ :=
  1 / H.vertexL1Norm v

/-- Fallback source-alignment factor `α_1(v) = c(v)_ℓ / ∑_{j ≠ ℓ} c(v)_j`
(`main.tex:515, 1153`). -/
noncomputable def fallbackAlpha1 (H : WeightedHypergraph V d) (ℓ : Fin d) (v : V) : ℝ :=
  H.vertexWeight v ℓ / ∑ j ∈ Finset.univ.erase ℓ, H.vertexWeight v j

/-- Fallback balance-penalty factor `β_3(v, V_t) = 1 + Δ L_1^u(v, V_t) / ‖c(v)‖_1`
(`main.tex:515, 1158`). -/
noncomputable def fallbackBeta3 [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (v : V) (target : Fin k) : ℝ :=
  1 + H.vecBalanceGain u π v target / H.vertexL1Norm v

/-- Formula for `fallbackBeta3`. -/
theorem fallbackBeta3_eq [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (v : V) (target : Fin k) :
    H.fallbackBeta3 u π v target = 1 + H.vecBalanceGain u π v target / H.vertexL1Norm v := by rfl

/-- Primary fallback heuristic rating `s(v) = ρ_1(v) * α_1(v) * β_3(v, t(v))`
(`main.tex:515, 1167`). -/
noncomputable def fallbackRating [Fintype V] (H : WeightedHypergraph V d) (u : Fin d → ℝ)
    (π : V → Fin k) (ℓ : Fin d) (v : V) (target : Fin k) : ℝ :=
  H.fallbackRho1 v * H.fallbackAlpha1 ℓ v * H.fallbackBeta3 u π v target

/-- Fallback target-alignment factor `β_2(v, V_t) = c(v)ᵀ (1_d - c(V_t))` from Appendix D
(`main.tex:1157`, matching the `ε = 0` expression in `main.tex:578`). -/
def fallbackBeta2 [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (v : V) (target : Fin k) : ℝ :=
  ∑ j : Fin d, H.vertexWeight v j * (1 - H.blockWeight π target j)

/-- Postprocessing fit score `c(u)ᵀ (1_d + ε_d - c(V_i)) = ∑ j, c(u)_j * (1 + ε - c(V_i)_j)`
from Section 5 (generalizing `main.tex:578` with the per-dimension balance allowance `+ ε_d`). -/
def postprocessingFitScore [Fintype V] (H : WeightedHypergraph V d) (ε : ℝ) (π : V → Fin k)
    (v : V) (target : Fin k) : ℝ :=
  ∑ j : Fin d, H.vertexWeight v j * (1 + ε - H.blockWeight π target j)

/-- When `ε = 0`, `postprocessingFitScore` reduces to `fallbackBeta2`
(`main.tex:578, 1157`). -/
theorem postprocessingFitScore_zero [Fintype V] (H : WeightedHypergraph V d) (π : V → Fin k)
    (v : V) (target : Fin k) :
    H.postprocessingFitScore 0 π v target = H.fallbackBeta2 π v target := by
  calc H.postprocessingFitScore 0 π v target
      = ∑ j : Fin d, H.vertexWeight v j * (1 + 0 - H.blockWeight π target j) := by rfl
    _ = H.fallbackBeta2 π v target := by simp [fallbackBeta2]

end GreedyAndFallback

end WeightedHypergraph

end Papers.arxiv_2605_28333
