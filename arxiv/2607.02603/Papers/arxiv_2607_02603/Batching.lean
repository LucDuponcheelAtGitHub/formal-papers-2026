module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Biondi, Mirco Tribastone, Max
   Tschaikowski, "Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs",
   arXiv:2607.02603, https://arxiv.org/abs/2607.02603. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2607_02603.Background
public import Papers.arxiv_2607_02603.RSC

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_02603.Counterexample
import Papers.arxiv_2607_02603.ModularRoots

/-!
# Batched Stable Coloring and RBSC (Section 4.2, Theorems 2 and 3)

This module formalizes Section 4.2 (Batched Stable Coloring, Definition 5 `def:inner-boundary`,
Theorem 2 `thm:batch-correct`, Algorithm 2 `alg:rbsc`, and Theorem 3 `thm:rbsc-complexity`) of
Biondi, Tribastone, and Tschaikowski,
*Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs*
(`arXiv:2607.02603`, `main.tex:305-472, 966-984`).

## Main definitions

- `Papers.arxiv_2607_02603.edgeSet` and `Papers.arxiv_2607_02603.EdgePartition`: directed edge
  set `E = {(i, j) | A i j ≠ 0}` and partitions `E_1, ..., E_{N_b}` of `E`.
- `Papers.arxiv_2607_02603.innerNodes` and `Papers.arxiv_2607_02603.boundaryNodes`: inner
  nodes `V_k` and boundary nodes `B` (Definition 5, `def:inner-boundary`, `main.tex:325-338`).
- `Papers.arxiv_2607_02603.restrictMatrix`, `batchInitPartition`, `mergePartitions`: batch
  restriction `A|_{E_k}`, controlled initialization `H_k^0` (`eq:batch-init`), and merged global
  partition `H` (`eq:merge`).
- `Papers.arxiv_2607_02603.batchedRoundPMF`: exact output distribution of one randomized batched
  refinement round executing Algorithm 1 independently across batches.
- `Papers.arxiv_2607_02603.rbscExact`, `rbscPMF`, `rbscExpectedTime`, `rbscSpace`: exact
  deterministic reference, probabilistic distribution, expected worst-case time complexity, and
  space complexity of Algorithm 2 (RBSC, `alg:rbsc`, `main.tex:432-465`).

## Main results

- `Papers.arxiv_2607_02603.pairwiseDisjoint_innerNodes`: inner-node sets `V_1, ..., V_{N_b}` are
  pairwise disjoint under Footnote 1 (`main.tex:340-343`).
- `Papers.arxiv_2607_02603.mergePartitions_eq_iSup`: merged partition equals `⨆ k, H_k` and is
  independent of batch processing order (`main.tex:424-426`).
- `Papers.arxiv_2607_02603.thm_batch_correct_deterministic`: exact deterministic correctness of
  batched refinement (`thm:batch-correct`, `main.tex:386-392, 966-981`).
- `Papers.arxiv_2607_02603.thm_batch_correct_prob_le_sharp` and
  `Papers.arxiv_2607_02603.thm_batch_correct_prob_le_ten_neg_nine_of_precision`: sharp repaired
  probabilistic bounds for Theorem 2 (`thm:batch-correct`).
- `Papers.arxiv_2607_02603.thm_batch_correct_literal_counterexample`: disproof of the literal
  overall `≤ 10⁻⁹` bound in Theorem 2 on `counterexampleGraph` with a single batch.
- `Papers.arxiv_2607_02603.isStableColoring_rbscExact` and
  `Papers.arxiv_2607_02603.isCoarsestStableColoring_rbscExact_of_singleBatch`: exact RBSC
  returns a stable coloring, and the coarsest stable coloring upon case-(i) termination
  (`main.tex:418-420`).
- `Papers.arxiv_2607_02603.thm_rbsc_expected_time_le`,
  `Papers.arxiv_2607_02603.thm_rbsc_expected_time_le_n2m`, and
  `Papers.arxiv_2607_02603.thm_rbsc_space_le`: `O(n^2 m)` expected worst-case time and `O(m)`
  space complexity of Algorithm 2 (`thm:rbsc-complexity`, `main.tex:468-472, 983-984`).
-/

public section

namespace Papers.arxiv_2607_02603

open Cslib.SetPartition Cslib.Probability.PMF

section EdgePartitions

variable {V : Type*} [Fintype V]

/-- Directed edge set `E = {(i, j) | A i j ≠ 0}` of `(V, A)` (`main.tex:319-320`). -/
noncomputable def edgeSet (A : Matrix V V ℕ) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V ↦ A e.1 e.2 ≠ 0

/-- Membership characterization for `edgeSet A`. -/
@[simp]
theorem mem_edgeSet (A : Matrix V V ℕ) (e : V × V) : e ∈ edgeSet A ↔ A e.1 e.2 ≠ 0 := by
  classical
  simp [edgeSet]

/-- Cardinality of `edgeSet A` equals `nonzeroCount A`. -/
theorem card_edgeSet (A : Matrix V V ℕ) : (edgeSet A).card = nonzeroCount A := by
  classical
  rw [nonzeroCount_eq_card_filter]
  unfold edgeSet
  congr 1

/-- A partition of `edgeSet A` into `numBatches` pairwise disjoint edge batches
`E_1, ..., E_{N_b}` (`main.tex:320-322`). -/
@[ext]
structure EdgePartition (A : Matrix V V ℕ) where
  /-- Number of edge batches `N_b`. -/
  numBatches : ℕ
  /-- The `k`-th edge batch `E_k`. -/
  batch : Fin numBatches → Finset (V × V)
  /-- Batches are pairwise disjoint. -/
  disjoint : Pairwise fun k₁ k₂ ↦ Disjoint (batch k₁) (batch k₂)
  /-- The batches cover the entire edge set `edgeSet A`. -/
  cover : ∀ e : V × V, e ∈ edgeSet A ↔ ∃ k : Fin numBatches, e ∈ batch k

/-- Every batch is a subset of `edgeSet A`. -/
theorem EdgePartition.batch_subset {A : Matrix V V ℕ} (E : EdgePartition A)
    (k : Fin E.numBatches) :
    E.batch k ⊆ edgeSet A := fun e he ↦ (E.cover e).mpr ⟨k, he⟩

/-- The `Finset.biUnion` of all batches equals `edgeSet A`. -/
theorem EdgePartition.biUnion_eq {A : Matrix V V ℕ} [DecidableEq V] (E : EdgePartition A) :
    Finset.univ.biUnion E.batch = edgeSet A := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E.cover]

/-- Batch cardinalities sum to `m = nonzeroCount A`. -/
theorem EdgePartition.sum_card_batch {A : Matrix V V ℕ} (E : EdgePartition A) :
    ∑ k : Fin E.numBatches, (E.batch k).card = nonzeroCount A := by
  classical
  rw [← card_edgeSet, ← E.biUnion_eq, Finset.card_biUnion]
  intro k₁ _ k₂ _ hne
  exact E.disjoint hne

/-- Every edge `(i, j)` with `A i j ≠ 0` belongs to a unique batch. -/
theorem EdgePartition.existsUnique_batch {A : Matrix V V ℕ} (E : EdgePartition A)
    {i j : V} (hij : A i j ≠ 0) :
    ∃! k : Fin E.numBatches, (i, j) ∈ E.batch k := by
  have hmem : (i, j) ∈ edgeSet A := (mem_edgeSet A (i, j)).mpr hij
  obtain ⟨k, hk⟩ := (E.cover (i, j)).mp hmem
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (E.disjoint hne) hk' hk

/-- Trivial single-batch edge partition `N_b = 1` containing all edges of `A`. -/
noncomputable def singleBatchPartition (A : Matrix V V ℕ) : EdgePartition A where
  numBatches := 1
  batch := fun _ ↦ edgeSet A
  disjoint := fun k₁ k₂ hne ↦ absurd (Subsingleton.elim k₁ k₂) hne
  cover := fun _ ↦ ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Canonical chunked edge partition into `N_b = ⌈m / M_b⌉` batches each of size at most `M_b`
(Algorithm 2, lines 4-5, `main.tex:444-446`). -/
noncomputable def chunkEdgePartition (A : Matrix V V ℕ) {M_b : ℕ} (hMb : 1 ≤ M_b) :
    EdgePartition A := by
  classical
  let m := (edgeSet A).card
  let Nb := (m + M_b - 1) / M_b
  let e : edgeSet A ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe (edgeSet A))
  refine
    { numBatches := Nb
      batch := fun k ↦
        (edgeSet A).attach.filter (fun x ↦ (e x).val / M_b = k.val) |>.map
          ⟨Subtype.val, Subtype.val_injective⟩
      disjoint := fun k₁ k₂ hne ↦ by
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk] at hx₁ hx₂
        rcases hx₁ with ⟨a₁, ha₁, rfl⟩
        rcases hx₂ with ⟨a₂, ha₂, heq⟩
        have ha : a₁ = a₂ := Subtype.ext heq.symm
        subst ha
        exact Fin.ext (ha₁.symm.trans ha₂)
      cover := fun x ↦ by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          have hlt : (e ⟨x, hx⟩).val / M_b < Nb := by
            have h1 : (e ⟨x, hx⟩).val < m := (e ⟨x, hx⟩).isLt
            have h2 : (e ⟨x, hx⟩).val / M_b * M_b ≤ (e ⟨x, hx⟩).val :=
              Nat.div_mul_le_self _ _
            have h3 : ((e ⟨x, hx⟩).val / M_b + 1) * M_b ≤ m + M_b - 1 := by
              rw [add_mul, one_mul]
              omega
            have h4 : (e ⟨x, hx⟩).val / M_b + 1 ≤ (m + M_b - 1) / M_b :=
              (Nat.le_div_iff_mul_le hMb).mpr h3
            omega
          exact ⟨⟨(e ⟨x, hx⟩).val / M_b, hlt⟩, ⟨x, hx⟩, rfl, rfl⟩
        · rintro ⟨_, a, _, rfl⟩
          exact a.2 }

/-- `chunkEdgePartition` has `N_b = ⌈m / M_b⌉` batches. -/
theorem chunkEdgePartition_numBatches (A : Matrix V V ℕ) {M_b : ℕ} (hMb : 1 ≤ M_b) :
    (chunkEdgePartition A hMb).numBatches = (nonzeroCount A + M_b - 1) / M_b := by
  simp only [chunkEdgePartition, card_edgeSet]

/-- Every batch of `chunkEdgePartition` has at most `M_b` edges. -/
theorem chunkEdgePartition_card_le (A : Matrix V V ℕ) {M_b : ℕ} (hMb : 1 ≤ M_b)
    (k : Fin (chunkEdgePartition A hMb).numBatches) :
    ((chunkEdgePartition A hMb).batch k).card ≤ M_b := by
  classical
  simp only [chunkEdgePartition, Finset.card_map]
  let e : edgeSet A ≃ Fin (edgeSet A).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (edgeSet A))
  have hle : ((edgeSet A).attach.filter fun x ↦ (e x).val / M_b = k.val).card ≤
      (Finset.univ : Finset (Fin M_b)).card := by
    refine Finset.card_le_card_of_injOn
      (fun x ↦ ⟨(e x).val % M_b, Nat.mod_lt _ hMb⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro x₁ hx₁ x₂ hx₂ heq
    have hdiv₁ : (e x₁).val / M_b = k.val := (Finset.mem_filter.mp hx₁).2
    have hdiv₂ : (e x₂).val / M_b = k.val := (Finset.mem_filter.mp hx₂).2
    have hmod : (e x₁).val % M_b = (e x₂).val % M_b := congrArg Fin.val heq
    have hval : (e x₁).val = (e x₂).val := by
      have h1 := Nat.div_add_mod (e x₁).val M_b
      have h2 := Nat.div_add_mod (e x₂).val M_b
      rw [← h1, ← h2, hdiv₁, hdiv₂, hmod]
    exact e.injective (Fin.ext hval)
  simpa only [Finset.card_univ, Fintype.card_fin] using hle

/-- Definition 5 (Inner nodes, `def:inner-boundary`, `main.tex:325-332`): inner nodes `V_k` of
batch `E_k` are those vertices whose outgoing edges all belong to `E_k`. -/
noncomputable def innerNodes {A : Matrix V V ℕ} (E : EdgePartition A)
    (k : Fin E.numBatches) : Finset V := by
  classical
  exact Finset.univ.filter fun i : V ↦ ∀ j : V, A i j ≠ 0 → (i, j) ∈ E.batch k

/-- Membership characterization for `innerNodes`. -/
theorem mem_innerNodes {A : Matrix V V ℕ} (E : EdgePartition A) (k : Fin E.numBatches) (i : V) :
    i ∈ innerNodes E k ↔ ∀ j : V, A i j ≠ 0 → (i, j) ∈ E.batch k := by
  classical
  calc
    i ∈ innerNodes E k ↔
        i ∈ Finset.univ.filter (fun x : V ↦ ∀ j : V, A x j ≠ 0 → (x, j) ∈ E.batch k) := by
      rw [innerNodes]
    _ ↔ ∀ j : V, A i j ≠ 0 → (i, j) ∈ E.batch k := by simp

/-- Definition 5 (Boundary nodes, `def:inner-boundary`, `main.tex:336-338`): boundary nodes are
`B = V \ ⋃_k V_k`. -/
noncomputable def boundaryNodes {A : Matrix V V ℕ} (E : EdgePartition A) : Finset V := by
  classical
  exact Finset.univ \ Finset.univ.biUnion (innerNodes E)

/-- Membership characterization for `boundaryNodes`. -/
theorem mem_boundaryNodes {A : Matrix V V ℕ} (E : EdgePartition A) (i : V) :
    i ∈ boundaryNodes E ↔ ∀ k : Fin E.numBatches, i ∉ innerNodes E k := by
  classical
  calc
    i ∈ boundaryNodes E ↔ i ∈ Finset.univ \ Finset.univ.biUnion (innerNodes E) := by
      rw [boundaryNodes]
    _ ↔ ∀ k : Fin E.numBatches, i ∉ innerNodes E k := by simp

/-- Structural property (`main.tex:340-343`): under Footnote 1 (every node has at least one outgoing
edge), the inner-node sets `V_1, ..., V_{N_b}` are pairwise disjoint. -/
theorem pairwiseDisjoint_innerNodes {A : Matrix V V ℕ} (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) :
    Pairwise fun k₁ k₂ : Fin E.numBatches ↦ Disjoint (innerNodes E k₁) (innerNodes E k₂) := by
  intro k₁ k₂ hne
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  obtain ⟨j, hj⟩ := hout i
  have h1 : (i, j) ∈ E.batch k₁ := (mem_innerNodes E k₁ i).mp hi₁ j hj
  have h2 : (i, j) ∈ E.batch k₂ := (mem_innerNodes E k₂ i).mp hi₂ j hj
  exact Finset.disjoint_left.mp (E.disjoint hne) h1 h2

/-- Sum of inner-node counts plus boundary-node count equals `|V|`. -/
theorem sum_card_innerNodes_add_boundary {A : Matrix V V ℕ} (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) :
    (∑ k : Fin E.numBatches, (innerNodes E k).card) + (boundaryNodes E).card = Fintype.card V := by
  classical
  have hbi : (Finset.univ.biUnion (innerNodes E)).card =
      ∑ k : Fin E.numBatches, (innerNodes E k).card :=
    Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ pairwiseDisjoint_innerNodes E hout hne
  rw [← hbi, boundaryNodes, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hle : (Finset.univ.biUnion (innerNodes E)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Sum of inner-node counts is at most `|V|`. -/
theorem sum_card_innerNodes_le {A : Matrix V V ℕ} (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) :
    ∑ k : Fin E.numBatches, (innerNodes E k).card ≤ Fintype.card V := by
  have h := sum_card_innerNodes_add_boundary E hout
  omega

omit [Fintype V] in
/-- Restricted adjacency matrix `A|_{S}` retaining only entries `(i, j) ∈ S`
(`main.tex:346-348`). -/
noncomputable def restrictMatrix (A : Matrix V V ℕ) (S : Finset (V × V)) : Matrix V V ℕ := by
  classical
  exact Matrix.of fun i j ↦ if (i, j) ∈ S then A i j else 0

omit [Fintype V] in
/-- Evaluating `restrictMatrix A S` at `(i, j)`. -/
theorem restrictMatrix_apply (A : Matrix V V ℕ) (S : Finset (V × V)) [DecidablePred (· ∈ S)]
    (i j : V) :
    restrictMatrix A S i j = if (i, j) ∈ S then A i j else 0 := by
  classical
  unfold restrictMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

/-- On an inner node `i ∈ V_k`, the restricted matrix `A|_{E_k}` agrees with `A` on the entire
row `i` (`main.tex:978-980`). -/
theorem restrictMatrix_eq_of_mem_innerNodes {A : Matrix V V ℕ} (E : EdgePartition A)
    (k : Fin E.numBatches) {i : V} (hi : i ∈ innerNodes E k) (j : V) :
    restrictMatrix A (E.batch k) i j = A i j := by
  classical
  rw [restrictMatrix_apply]
  by_cases h0 : A i j = 0
  · simp [h0]
  · simp [(mem_innerNodes E k i).mp hi j h0]

/-- Row sums of `restrictMatrix A S` are bounded by row sums of `A`. -/
theorem rowSum_restrictMatrix_le (A : Matrix V V ℕ) (S : Finset (V × V)) (i : V) :
    ∑ l : V, restrictMatrix A S i l ≤ ∑ l : V, A i l := by
  classical
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [restrictMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- Number of nonzero entries of `A|_{E_k}` equals `|E_k|`. -/
theorem nonzeroCount_restrictMatrix_batch {A : Matrix V V ℕ} (E : EdgePartition A)
    (k : Fin E.numBatches) :
    nonzeroCount (restrictMatrix A (E.batch k)) = (E.batch k).card := by
  classical
  rw [nonzeroCount_eq_card_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictMatrix_apply]
  constructor
  · intro h
    by_contra hnot
    simp [hnot] at h
  · intro he
    have hmem : e ∈ edgeSet A := E.batch_subset k he
    rw [mem_edgeSet] at hmem
    simp [he, hmem]

/-- Controlled batch initial partition `H_k^0 = {V_k} ∪ {{i} | i ∈ V \ V_k}` (`eq:batch-init`,
`main.tex:356-359`). -/
def batchInitPartition {A : Matrix V V ℕ} (E : EdgePartition A) (k : Fin E.numBatches) :
    Setoid V where
  r i j := i = j ∨ (i ∈ innerNodes E k ∧ j ∈ innerNodes E k)
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ⟨hi, hj⟩ ↦ Or.inr ⟨hj, hi⟩),
    fun h₁ h₂ ↦ by
      rcases h₁ with rfl | ⟨hi, hj⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, hl⟩
        · exact Or.inr ⟨hi, hj⟩
        · exact Or.inr ⟨hi, hl⟩⟩

/-- Exact formula `|V| - blocks (batchInitPartition E k) = |V_k| - 1` (valid for both empty and
nonempty `V_k`). -/
theorem card_sub_blocks_batchInitPartition {A : Matrix V V ℕ} (E : EdgePartition A)
    (k : Fin E.numBatches) :
    Fintype.card V - blocks (batchInitPartition E k) = (innerNodes E k).card - 1 := by
  classical
  by_cases hne : (innerNodes E k).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    let Outside := { i : V // i ∉ innerNodes E k }
    let e : Quotient (batchInitPartition E k) ≃ Option Outside :=
      { toFun := Quotient.lift
          (fun i ↦ if h : i ∈ innerNodes E k then none else some ⟨i, h⟩)
          (fun i j hij ↦ by
            rcases hij with rfl | ⟨hi, hj⟩
            · rfl
            · simp [hi, hj])
        invFun := fun o ↦ match o with
          | none => Quotient.mk _ v₀
          | some i => Quotient.mk _ i.1
        left_inv := fun q ↦ Quotient.inductionOn q fun i ↦ by
          rw [Quotient.lift_mk]
          by_cases hi : i ∈ innerNodes E k
          · simp only [hi, ↓reduceDIte]
            exact Quotient.sound (show batchInitPartition E k v₀ i from Or.inr ⟨hv₀, hi⟩)
          · simp only [hi, ↓reduceDIte]
        right_inv := fun o ↦ by
          cases o with
          | none => simp [hv₀]
          | some i => simp [i.2] }
    have hblk : blocks (batchInitPartition E k) = Fintype.card V - (innerNodes E k).card + 1 := by
      rw [blocks, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_option]
      have hout_card : Fintype.card Outside = Fintype.card V - (innerNodes E k).card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [hout_card]
    have hpos : 1 ≤ (innerNodes E k).card := Finset.Nonempty.card_pos ⟨v₀, hv₀⟩
    have hle : (innerNodes E k).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hbot : batchInitPartition E k = ⊥ := by
      ext i j
      change (i = j ∨ (i ∈ innerNodes E k ∧ j ∈ innerNodes E k)) ↔ i = j
      simp [hne]
    rw [hbot, blocks_bot, Nat.card_eq_fintype_card, hne, Finset.card_empty]
    omega

/-- When batch `k` has at most one inner node (`|V_k| ≤ 1`), its initial partition `H_k^0` is
already the discrete partition `⊥`. -/
theorem batchInitPartition_eq_bot_of_card_le_one {A : Matrix V V ℕ} (E : EdgePartition A)
    (k : Fin E.numBatches) (hk : (innerNodes E k).card ≤ 1) :
    batchInitPartition E k = ⊥ := by
  ext i j
  change (i = j ∨ (i ∈ innerNodes E k ∧ j ∈ innerNodes E k)) ↔ i = j
  constructor
  · rintro (rfl | ⟨hi, hj⟩)
    · rfl
    · exact Finset.card_le_one.mp hk i hi j hj
  · exact Or.inl

/-- Merged global partition (`eq:merge`, `main.tex:379-384`): collects blocks `B ∈ H_k` contained
in `V_k` for each batch `k`, and places every boundary node in its own singleton block. -/
def mergePartitions {A : Matrix V V ℕ} (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) (H : Fin E.numBatches → Setoid V) : Setoid V where
  r i j := i = j ∨ ∃ k : Fin E.numBatches, i ∈ innerNodes E k ∧ j ∈ innerNodes E k ∧ H k i j
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm)
      (fun ⟨k, hi, hj, hij⟩ ↦ Or.inr ⟨k, hj, hi, (H k).symm hij⟩),
    fun h₁ h₂ ↦ by
      rcases h₁ with rfl | ⟨k₁, hi, hj₁, hij⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨k₂, hj₂, hl, hjl⟩
        · exact Or.inr ⟨k₁, hi, hj₁, hij⟩
        · have hk : k₁ = k₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (pairwiseDisjoint_innerNodes E hout hne) hj₁ hj₂
          subst hk
          exact Or.inr ⟨k₁, hi, hl, (H k₁).trans hij hjl⟩⟩

/-- If each batch partition `H k` refines `batchInitPartition E k`, then `H k` refines
`mergePartitions E hout H`. -/
theorem le_mergePartitions {A : Matrix V V ℕ} (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {H : Fin E.numBatches → Setoid V}
    (href : ∀ k, H k ≤ batchInitPartition E k) (k : Fin E.numBatches) :
    H k ≤ mergePartitions E hout H := by
  intro i j hij
  rcases href k hij with rfl | ⟨hi, hj⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, hi, hj, hij⟩

/-- Lattice characterization (`main.tex:424-426`): whenever each `H k ≤ batchInitPartition E k`,
the merged partition equals `⨆ k, H k` on the partition lattice, and is therefore independent of
batch processing order. -/
theorem mergePartitions_eq_iSup {A : Matrix V V ℕ} (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {H : Fin E.numBatches → Setoid V}
    (href : ∀ k, H k ≤ batchInitPartition E k) :
    mergePartitions E hout H = ⨆ k, H k := by
  refine le_antisymm ?_ (iSup_le fun k ↦ le_mergePartitions E hout href k)
  intro i j hij
  rcases hij with rfl | ⟨k, _, _, hkij⟩
  · exact (⨆ k, H k).refl i
  · exact (le_iSup H k) hkij

end EdgePartitions

section BatchedCorrectness

variable {V : Type*} [Fintype V]

/-- Theorem 2 (Deterministic correctness of batched refinement, `thm:batch-correct`,
`main.tex:386-392, 966-981`): if every node has an outgoing edge and each batch partition `H k` is
a stable coloring of `(V, A|_{E_k})` refining `H_k^0`, then the merged partition `H` (`eq:merge`)
is a stable coloring of `(V, A)`. -/
theorem thm_batch_correct_deterministic (A : Matrix V V ℕ) (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {H : Fin E.numBatches → Setoid V}
    (href : ∀ k, H k ≤ batchInitPartition E k)
    (hstable : ∀ k, IsStableColoring (restrictMatrix A (E.batch k)) (H k)) :
    IsStableColoring A (mergePartitions E hout H) := by
  classical
  rw [isStableColoring_iff]
  set M := mergePartitions E hout H
  intro i j hij b'
  rcases hij with rfl | ⟨k, hi, hj, hkij⟩
  · rfl
  · have hA_eq : ∀ u : V, u ∈ innerNodes E k →
        blockWeight A M u b' = blockWeight (restrictMatrix A (E.batch k)) M u b' := by
      intro u hu
      rw [blockWeight_eq_sum_filter, blockWeight_eq_sum_filter]
      exact Finset.sum_congr rfl fun l _ ↦ (restrictMatrix_eq_of_mem_innerNodes E k hu l).symm
    rw [hA_eq i hi, hA_eq j hj]
    have hle : H k ≤ M := le_mergePartitions E hout href k
    rw [blockWeight_of_le (restrictMatrix A (E.batch k)) hle i b',
      blockWeight_of_le (restrictMatrix A (E.batch k)) hle j b']
    exact Finset.sum_congr rfl fun b₁ _ ↦ (isStableColoring_iff _ _).mp (hstable k) hkij b₁

/-- Exact output distribution of one randomized batched refinement round (`eq:merge`,
`main.tex:373-384`), running `rscPMF` independently on each batch `E_k` with initialization `H_k^0`
and merging the results. -/
noncomputable def batchedRoundPMF (A : Matrix V V ℕ) (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q) :
    PMF (Setoid V) :=
  (Cslib.Probability.PMF.pi fun k : Fin E.numBatches ↦
    rscPMF (restrictMatrix A (E.batch k)) q hcard (batchInitPartition E k)).map
    (mergePartitions E hout)

/-- On a trivial batch with `|V_k| ≤ 1`, `rscPMF` returns `⊥` deterministically with no further
refinement needed. -/
theorem rscPMF_batchInitPartition_of_card_le_one {A : Matrix V V ℕ} (E : EdgePartition A)
    (k : Fin E.numBatches) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    (hk : (innerNodes E k).card ≤ 1) :
    rscPMF (restrictMatrix A (E.batch k)) q hcard (batchInitPartition E k) = PMF.pure ⊥ := by
  rw [batchInitPartition_eq_bot_of_card_le_one E k hk]
  exact rscPMF_of_isStableColoring _ _ _ (isStableColoring_bot _)

/-- Union bound for a finite family of bad events under a product `PMF`. -/
private theorem toOuterMeasure_pi_exists_le_sum {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ k, Finite (α k)]
    (p : ∀ k : ι, PMF (α k)) (bad : ∀ k : ι, Set (α k)) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure { f | ∃ k, f k ∈ bad k }).toReal ≤
      ∑ k : ι, ((p k).toOuterMeasure (bad k)).toReal := by
  classical
  let : ∀ k, Fintype (α k) := fun k ↦ Fintype.ofFinite (α k)
  have h1 : ((Cslib.Probability.PMF.pi p).toOuterMeasure { f | ∃ k, f k ∈ bad k }).toReal =
      ∑ f : ∀ k, α k, (Cslib.Probability.PMF.pi p f).toReal *
        (if ∃ k, f k ∈ bad k then (1 : ℝ) else 0) :=
    toOuterMeasure_toReal_eq_sum_ite _ _
  rw [h1]
  have hpt : ∀ f : ∀ k, α k,
      (if ∃ k, f k ∈ bad k then (1 : ℝ) else 0) ≤
        ∑ k : ι, if f k ∈ bad k then (1 : ℝ) else 0 := by
    intro f
    split_ifs with hex
    · rcases hex with ⟨k₀, hk₀⟩
      calc
        (1 : ℝ) = if f k₀ ∈ bad k₀ then (1 : ℝ) else 0 := by simp [hk₀]
        _ ≤ ∑ k : ι, if f k ∈ bad k then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun k ↦ if f k ∈ bad k then (1 : ℝ) else 0)
            (fun k _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k₀)
    · exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
  have hle :
      ∑ f : ∀ k, α k, (Cslib.Probability.PMF.pi p f).toReal *
          (if ∃ k, f k ∈ bad k then (1 : ℝ) else 0) ≤
      ∑ f : ∀ k, α k, (Cslib.Probability.PMF.pi p f).toReal *
          ∑ k : ι, if f k ∈ bad k then (1 : ℝ) else 0 :=
    Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hpt f) ENNReal.toReal_nonneg
  have hpi := sum_pi_mul_sum p (fun k a ↦ if a ∈ bad k then (1 : ℝ) else 0)
  rw [hpi] at hle
  refine hle.trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
  exact (toOuterMeasure_toReal_eq_sum_ite (p k) (bad k)).symm

/-- Theorem 2 (Correctness of batched refinement — sharp repaired probabilistic bound,
`thm:batch-correct`, `main.tex:386-392`): under the assumptions of Theorem 1 and Footnote 1, the
merged partition `H` fails to be a stable coloring of `(V, A)` with probability at most
`(∑_k (|V_k| - 1)) * (5 / 3) * 2^(-q/2) ≤ (n - 1) * 10⁻⁹`. -/
theorem thm_batch_correct_prob_le_sharp (A : Matrix V V ℕ) (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hrow : ∀ i : V, ((∑ l : V, A i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) :
    let ε := (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2))
    ((batchedRoundPMF A E hout q hcard).toOuterMeasure { H | ¬ IsStableColoring A H }).toReal ≤
      ((∑ k : Fin E.numBatches, ((innerNodes E k).card - 1) : ℕ) : ℝ) * ε ∧
    ((batchedRoundPMF A E hout q hcard).toOuterMeasure { H | ¬ IsStableColoring A H }).toReal ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
  classical
  let : Fintype (Setoid V) := Fintype.ofFinite _
  set ε := (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2))
  let p : Fin E.numBatches → PMF (Setoid V) := fun k ↦
    rscPMF (restrictMatrix A (E.batch k)) q hcard (batchInitPartition E k)
  let bad : Fin E.numBatches → Set (Setoid V) := fun k ↦
    { H | H ≠ coarsestStableColoringRefining (restrictMatrix A (E.batch k))
      (batchInitPartition E k) }
  have hmap_eq :
      ((batchedRoundPMF A E hout q hcard).toOuterMeasure { H | ¬ IsStableColoring A H }).toReal =
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        { fam | ¬ IsStableColoring A (mergePartitions E hout fam) }).toReal := by
    rw [batchedRoundPMF, toOuterMeasure_toReal_eq_sum_ite, sum_map_mul,
      toOuterMeasure_toReal_eq_sum_ite]
    rfl
  rw [hmap_eq]
  -- On the support of `pi p`, every `fam k` refines `batchInitPartition E k`, so failure of
  -- global stability implies at least one batch failed to return its coarsest stable coloring.
  have hsub_le :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        { fam | ¬ IsStableColoring A (mergePartitions E hout fam) }).toReal ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure { fam | ∃ k, fam k ∈ bad k }).toReal := by
    rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_le_sum fun fam _ ↦ ?_
    by_cases hsupp : fam ∈ (Cslib.Probability.PMF.pi p).support
    · have href : ∀ k, fam k ≤ batchInitPartition E k := fun k ↦
        (mem_support_rscPMF_bounds _ q hcard _ _ ((mem_support_pi_iff p fam).mp hsupp k)).2
      by_cases hnot : ¬ IsStableColoring A (mergePartitions E hout fam)
      · have hex : ∃ k, fam k ∈ bad k := by
          by_contra hall
          push Not at hall
          apply hnot
          refine thm_batch_correct_deterministic A E hout href fun k ↦ ?_
          have heq : fam k = coarsestStableColoringRefining (restrictMatrix A (E.batch k))
              (batchInitPartition E k) := by
            simpa [bad] using hall k
          rw [heq]
          exact isStableColoring_coarsestStableColoringRefining _ _
        simp only [Set.mem_ofPred_eq, hnot, hex, not_false_eq_true, ↓reduceIte]
        exact le_rfl
      · simp only [Set.mem_ofPred_eq, hnot, ↓reduceIte, mul_zero]
        positivity
    · have hp0 : Cslib.Probability.PMF.pi p fam = 0 := by
        rwa [PMF.mem_support_iff, not_not] at hsupp
      simp [hp0]
  have hunion := toOuterMeasure_pi_exists_le_sum p bad
  have hbatch_bound : ∀ k : Fin E.numBatches,
      ((p k).toOuterMeasure (bad k)).toReal ≤ (((innerNodes E k).card - 1 : ℕ) : ℝ) * ε := by
    intro k
    have hrow_k : ∀ i : V,
        ((∑ l : V, restrictMatrix A (E.batch k) i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) :=
      fun i ↦ (Nat.cast_le.mpr (rowSum_restrictMatrix_le A (E.batch k) i)).trans (hrow i)
    have hsharp := (thm_rsc_error_prob_le_sharp (restrictMatrix A (E.batch k)) hq hn hrow_k
      hcard (batchInitPartition E k)).2.1
    have hd_le :
        blocks (coarsestStableColoringRefining (restrictMatrix A (E.batch k))
          (batchInitPartition E k)) - blocks (batchInitPartition E k) ≤
          (innerNodes E k).card - 1 := by
      have hb_le :
          blocks (coarsestStableColoringRefining (restrictMatrix A (E.batch k))
            (batchInitPartition E k)) ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using
          blocks_le_card (coarsestStableColoringRefining (restrictMatrix A (E.batch k))
            (batchInitPartition E k))
      have hsub := card_sub_blocks_batchInitPartition E k
      omega
    have hε0 : 0 ≤ ε := by positivity
    exact hsharp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_le) hε0)
  have hsum_bound :
      ∑ k : Fin E.numBatches, ((p k).toOuterMeasure (bad k)).toReal ≤
        ((∑ k : Fin E.numBatches, ((innerNodes E k).card - 1) : ℕ) : ℝ) * ε := by
    rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ hbatch_bound k
  have h1 := hsub_le.trans (hunion.trans hsum_bound)
  have hsum_le_n : ∑ k : Fin E.numBatches, ((innerNodes E k).card - 1) ≤ Fintype.card V - 1 := by
    have htot := sum_card_innerNodes_le E hout
    by_cases hex : ∃ k : Fin E.numBatches, 1 ≤ (innerNodes E k).card
    · rcases hex with ⟨k₀, hk₀⟩
      have hlt_sum : ∑ k : Fin E.numBatches, ((innerNodes E k).card - 1) + 1 ≤
          ∑ k : Fin E.numBatches, (innerNodes E k).card := by
        have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset (Fin E.numBatches))
          (fun k ↦ (innerNodes E k).card - 1) (Finset.mem_univ k₀)
        have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin E.numBatches))
          (fun k ↦ (innerNodes E k).card) (Finset.mem_univ k₀)
        have herase : ∑ k ∈ Finset.univ.erase k₀, ((innerNodes E k).card - 1) ≤
            ∑ k ∈ Finset.univ.erase k₀, (innerNodes E k).card :=
          Finset.sum_le_sum fun k _ ↦ Nat.sub_le _ 1
        omega
      omega
    · push Not at hex
      have hzero : ∑ k : Fin E.numBatches, ((innerNodes E k).card - 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by have := hex k; omega
      omega
  have hε0 : 0 ≤ ε := by positivity
  have hε_ten : ε ≤ (10 : ℝ) ^ (-9 : ℤ) := five_thirds_two_pow_neg_half_le hq
  have h2 : ((Cslib.Probability.PMF.pi p).toOuterMeasure
      { fam | ¬ IsStableColoring A (mergePartitions E hout fam) }).toReal ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
    refine h1.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum_le_n) hε0).trans ?_)
    exact mul_le_mul_of_nonneg_left hε_ten (Nat.cast_nonneg _)
  exact ⟨h1, h2⟩

/-- Precision threshold under which Theorem 2 achieves overall error probability `≤ 10⁻⁹`. -/
theorem thm_batch_correct_prob_le_ten_neg_nine_of_precision (A : Matrix V V ℕ)
    (E : EdgePartition A) (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hrow : ∀ i : V, ((∑ l : V, A i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q)
    (hprec : ((Fintype.card V - 1 : ℕ) : ℝ) * ((5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2))) ≤
      (10 : ℝ) ^ (-9 : ℤ)) :
    ((batchedRoundPMF A E hout q hcard).toOuterMeasure { H | ¬ IsStableColoring A H }).toReal ≤
      (10 : ℝ) ^ (-9 : ℤ) := by
  have h1 := (thm_batch_correct_prob_le_sharp A E hout hq hn hrow hcard).1
  have hsum_le_n : ∑ k : Fin E.numBatches, ((innerNodes E k).card - 1) ≤ Fintype.card V - 1 := by
    have htot := sum_card_innerNodes_le E hout
    by_cases hex : ∃ k : Fin E.numBatches, 1 ≤ (innerNodes E k).card
    · rcases hex with ⟨k₀, hk₀⟩
      have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset (Fin E.numBatches))
        (fun k ↦ (innerNodes E k).card - 1) (Finset.mem_univ k₀)
      have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin E.numBatches))
        (fun k ↦ (innerNodes E k).card) (Finset.mem_univ k₀)
      have herase : ∑ k ∈ Finset.univ.erase k₀, ((innerNodes E k).card - 1) ≤
          ∑ k ∈ Finset.univ.erase k₀, (innerNodes E k).card :=
        Finset.sum_le_sum fun k _ ↦ Nat.sub_le _ 1
      omega
    · push Not at hex
      have hzero : ∑ k : Fin E.numBatches, ((innerNodes E k).card - 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by have := hex k; omega
      omega
  have hε0 : (0 : ℝ) ≤ (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2)) := by positivity
  exact h1.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum_le_n) hε0).trans hprec)

/-- Counterexample to the literal `≤ 10⁻⁹` overall error probability bound in Theorem 2
(`thm:batch-correct`, `main.tex:386-392`): on `counterexampleGraph` with the single-batch edge
partition `singleBatchPartition`, `batchedRoundPMF` coincides with `rscPMF` and fails to return
a stable coloring with probability strictly greater than `10⁻⁹`. -/
theorem thm_batch_correct_literal_counterexample :
    ∃ (n q : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (E : EdgePartition A)
      (hout : ∀ i : Fin n, ∃ j : Fin n, A i j ≠ 0)
      (hcard : Fintype.card (Fin n) ≤ 2 ^ q),
      64 ≤ q ∧
      (Fintype.card (Fin n) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) ∧
      (∀ i : Fin n, ((∑ l : Fin n, A i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2)) ∧
      (10 : ℝ) ^ (-9 : ℤ) <
        ((batchedRoundPMF A E hout q hcard).toOuterMeasure
          { H | ¬ IsStableColoring A H }).toReal := by
  classical
  obtain ⟨n, q, A, hcard, hq, hn, hrow, hout, _, herr, _⟩ := thm_rsc_literal_counterexample
  let E := singleBatchPartition A
  have hnb : E.numBatches = 1 := rfl
  let k0 : Fin E.numBatches := ⟨0, by omega⟩
  have hk_eq : ∀ k : Fin E.numBatches, k = k0 := fun k ↦ Fin.ext (by have := k.isLt; omega)
  have hinner : innerNodes E k0 = Finset.univ := by
    ext i
    rw [mem_innerNodes]
    simp [E, singleBatchPartition]
  have hinit : batchInitPartition E k0 = ⊤ := by
    ext i j
    change (i = j ∨ (i ∈ innerNodes E k0 ∧ j ∈ innerNodes E k0)) ↔ True
    simp [hinner]
  have hrest : restrictMatrix A (E.batch k0) = A := by
    ext i j
    rw [restrictMatrix_apply]
    simp only [E, singleBatchPartition, mem_edgeSet]
    split_ifs with h
    · rfl
    · push Not at h; exact h.symm
  have hmerge : ∀ fam : Fin E.numBatches → Setoid (Fin n),
      mergePartitions E hout fam = fam k0 := by
    intro fam
    ext i j
    change (i = j ∨ ∃ k : Fin E.numBatches, i ∈ innerNodes E k ∧
      j ∈ innerNodes E k ∧ fam k i j) ↔ fam k0 i j
    constructor
    · rintro (rfl | ⟨k, _, _, hkij⟩)
      · exact (fam k0).refl i
      · rwa [hk_eq k] at hkij
    · intro h
      refine Or.inr ⟨k0, ?_, ?_, h⟩
      · simp [hinner]
      · simp [hinner]
  have hpmf : batchedRoundPMF A E hout q hcard = rscPMF A q hcard ⊤ := by
    unfold batchedRoundPMF
    have hcongr : mergePartitions E hout =
        fun fam : Fin E.numBatches → Setoid (Fin n) ↦ fam k0 := funext hmerge
    rw [hcongr, pi_map_eval]
    simp only [hrest, hinit]
  refine ⟨n, q, A, E, hout, hcard, hq, hn, hrow, ?_⟩
  rw [hpmf]
  exact herr

end BatchedCorrectness

section RBSCAlgorithm

/-- Exact deterministic reference for Algorithm 2 (RBSC, `alg:rbsc`, `main.tex:432-465`), returning
`(H, singleBatchTerm)` where `singleBatchTerm = true` indicates termination under condition (i)
(`N_b ≤ 1`, `main.tex:412-414`). -/
noncomputable def rbscExactAux.{u} :
    (n : ℕ) → ∀ {V : Type u} [Fintype V], Fintype.card V = n →
      (A : Matrix V V ℕ) → (∀ i : V, ∃ j : V, A i j ≠ 0) →
      (M_b : ℕ) → 1 ≤ M_b → Setoid V × Bool :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec {V} _ hn A hout M_b hMb ↦
    let E := chunkEdgePartition A hMb
    let H := mergePartitions E hout fun k ↦
      coarsestStableColoringRefining (restrictMatrix A (E.batch k)) (batchInitPartition E k)
    if _h1 : E.numBatches ≤ 1 then (H, true)
    else if h2 : blocks H = Fintype.card V then (H, false)
    else
      have hlt : blocks H < n := by
        have hle : blocks H ≤ Fintype.card V := by
          simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
        omega
      let : Fintype (Quotient H) := by classical exact inferInstance
      have hqcard : Fintype.card (Quotient H) = blocks H := by
        rw [← Nat.card_eq_fintype_card]; rfl
      let res := rec (blocks H) hlt hqcard (quotientMatrixRep A H)
        (hasOutEdge_quotientMatrixRep A H hout) M_b hMb
      (pullbackSetoid H res.1, res.2)

/-- Unfolding equation for `rbscExactAux`. -/
private theorem rbscExactAux_eq.{u} (n : ℕ) {V : Type u} [Fintype V] (hn : Fintype.card V = n)
    (A : Matrix V V ℕ) (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) (M_b : ℕ) (hMb : 1 ≤ M_b) :
    rbscExactAux n hn A hout M_b hMb =
      let E := chunkEdgePartition A hMb
      let H := mergePartitions E hout fun k ↦
        coarsestStableColoringRefining (restrictMatrix A (E.batch k)) (batchInitPartition E k)
      if _h1 : E.numBatches ≤ 1 then (H, true)
      else if _h2 : blocks H = Fintype.card V then (H, false)
      else
        let : Fintype (Quotient H) := by classical exact inferInstance
        have hqcard : Fintype.card (Quotient H) = blocks H := by
          rw [← Nat.card_eq_fintype_card]; rfl
        let res := rbscExactAux (blocks H) hqcard (quotientMatrixRep A H)
          (hasOutEdge_quotientMatrixRep A H hout) M_b hMb
        (pullbackSetoid H res.1, res.2) := by
  rw [rbscExactAux, WellFounded.fix_eq]

/-- Exact deterministic reference for Algorithm 2 (RBSC, `alg:rbsc`, `main.tex:432-465`). -/
noncomputable def rbscExact {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {M_b : ℕ} (hMb : 1 ≤ M_b) : Setoid V × Bool :=
  rbscExactAux (Fintype.card V) rfl A hout M_b hMb

/-- Exact RBSC always returns a valid stable coloring of `(V, A)`, and whenever it terminates
under condition (i) (`snd = true`, i.e., the reduced graph fits in a single batch), it returns
the coarsest stable coloring of `(V, A)` (`main.tex:418-420`). -/
theorem isStableColoring_and_coarsest_rbscExact {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {M_b : ℕ} (hMb : 1 ≤ M_b) :
    IsStableColoring A (rbscExact A hout hMb).1 ∧
      ((rbscExact A hout hMb).2 = true → IsCoarsestStableColoring A (rbscExact A hout hMb).1) := by
  suffices h : ∀ (n : ℕ) {W : Type _} [Fintype W] (hn : Fintype.card W = n)
      (B : Matrix W W ℕ) (hbout : ∀ i : W, ∃ j : W, B i j ≠ 0),
      IsStableColoring B (rbscExactAux n hn B hbout M_b hMb).1 ∧
        ((rbscExactAux n hn B hbout M_b hMb).2 = true →
          IsCoarsestStableColoring B (rbscExactAux n hn B hbout M_b hMb).1) from
    h (Fintype.card V) rfl A hout
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hn B hbout
    rw [rbscExactAux_eq]
    dsimp only
    set E := chunkEdgePartition B hMb
    set H := mergePartitions E hbout fun k ↦
      coarsestStableColoringRefining (restrictMatrix B (E.batch k)) (batchInitPartition E k)
    have hH_stable : IsStableColoring B H :=
      thm_batch_correct_deterministic B E hbout
        (fun k ↦ coarsestStableColoringRefining_le _ _)
        (fun k ↦ isStableColoring_coarsestStableColoringRefining _ _)
    by_cases h1 : E.numBatches ≤ 1
    · simp only [h1, ↓reduceDIte]
      refine ⟨hH_stable, fun _ ↦ ?_⟩
      -- Since `E.numBatches ≤ 1` and `B` has positive outdegree on any vertex, `H` equals
      -- `coarsestStableColoring B`.
      by_cases hW : Nonempty W
      · obtain ⟨w₀⟩ := hW
        obtain ⟨w₁, hw₁⟩ := hbout w₀
        obtain ⟨k₀, _, _⟩ := E.existsUnique_batch hw₁
        have hnb1 : E.numBatches = 1 := by
          have : 0 < E.numBatches := Nat.lt_of_le_of_lt (Nat.zero_le _) k₀.isLt
          omega
        have hk_uniq : ∀ k : Fin E.numBatches, k = k₀ := fun k ↦
          Fin.ext (by have := k.isLt; have := k₀.isLt; omega)
        have hinner : innerNodes E k₀ = Finset.univ := by
          ext i
          simp only [mem_innerNodes, Finset.mem_univ, iff_true]
          intro j hij
          obtain ⟨k, hk, _⟩ := E.existsUnique_batch hij
          rwa [hk_uniq k] at hk
        have hinit : batchInitPartition E k₀ = ⊤ := by
          ext i j
          change (i = j ∨ (i ∈ innerNodes E k₀ ∧ j ∈ innerNodes E k₀)) ↔ True
          simp [hinner]
        have hrest : restrictMatrix B (E.batch k₀) = B := by
          classical
          ext i j
          rw [restrictMatrix_apply]
          by_cases hij : B i j = 0
          · simp [hij]
          · obtain ⟨k, hk, _⟩ := E.existsUnique_batch hij
            rw [hk_uniq k] at hk
            simp [hk]
        have hH_eq : H = coarsestStableColoring B := by
          ext i j
          change (i = j ∨ ∃ k : Fin E.numBatches, i ∈ innerNodes E k ∧ j ∈ innerNodes E k ∧
            coarsestStableColoringRefining (restrictMatrix B (E.batch k))
              (batchInitPartition E k) i j) ↔ coarsestStableColoring B i j
          constructor
          · rintro (rfl | ⟨k, _, _, hkij⟩)
            · exact (coarsestStableColoring B).refl i
            · rw [hk_uniq k, hrest, hinit, ← coarsestStableColoring_eq] at hkij
              exact hkij
          · intro hij
            refine Or.inr ⟨k₀, ?_, ?_, ?_⟩
            · simp [hinner]
            · simp [hinner]
            · rwa [hrest, hinit, ← coarsestStableColoring_eq]
        rw [hH_eq]
        exact isCoarsestStableColoring_coarsestStableColoring B
      · have : IsEmpty W := not_nonempty_iff.mp hW
        have hH_eq : H = coarsestStableColoring B := by
          ext i
          exact isEmptyElim i
        rw [hH_eq]
        exact isCoarsestStableColoring_coarsestStableColoring B
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : blocks H = Fintype.card W
      · simp only [h2, ↓reduceDIte]
        exact ⟨hH_stable, fun hfalse ↦ absurd hfalse (by decide)⟩
      · simp only [h2, ↓reduceDIte]
        have hlt : blocks H < n := by
          have hle : blocks H ≤ Fintype.card W := by
            simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
          omega
        let : Fintype (Quotient H) := by classical exact inferInstance
        have hqcard : Fintype.card (Quotient H) = blocks H := by
          rw [← Nat.card_eq_fintype_card]; rfl
        set res := rbscExactAux (blocks H) hqcard (quotientMatrixRep B H)
          (hasOutEdge_quotientMatrixRep B H hbout) M_b hMb
        have hrec : IsStableColoring (quotientMatrixRep B H) res.1 ∧
            (res.2 = true → IsCoarsestStableColoring (quotientMatrixRep B H) res.1) :=
          ih (blocks H) hlt hqcard (quotientMatrixRep B H)
            (hasOutEdge_quotientMatrixRep B H hbout)
        rw [quotientMatrixRep_eq_quotientMatrix B H hH_stable] at hrec
        refine ⟨(isStableColoring_quotientMatrix_iff B H hH_stable _).mp hrec.1, fun ht ↦ ?_⟩
        exact (isCoarsestStableColoring_quotientMatrix_iff B H hH_stable _).mp (hrec.2 ht)

/-- Corollary: exact RBSC always produces a stable coloring. -/
theorem isStableColoring_rbscExact {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {M_b : ℕ} (hMb : 1 ≤ M_b) :
    IsStableColoring A (rbscExact A hout hMb).1 :=
  (isStableColoring_and_coarsest_rbscExact A hout hMb).1

/-- Corollary (`main.tex:418`): if exact RBSC terminates via condition (i) (`N_b = 1`), it
returns the coarsest stable coloring of `(V, A)`. -/
theorem isCoarsestStableColoring_rbscExact_of_singleBatch {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {M_b : ℕ} (hMb : 1 ≤ M_b)
    (hterm : (rbscExact A hout hMb).2 = true) :
    IsCoarsestStableColoring A (rbscExact A hout hMb).1 :=
  (isStableColoring_and_coarsest_rbscExact A hout hMb).2 hterm

/-- Exact output distribution of Algorithm 2 (Randomized Batched Stable Coloring, `alg:rbsc`,
`main.tex:432-465`), defined by well-founded recursion on `|V|`. -/
noncomputable def rbscPMFAux.{u} :
    (n : ℕ) → ∀ {V : Type u} [Fintype V], Fintype.card V = n →
      (A : Matrix V V ℕ) → (∀ i : V, ∃ j : V, A i j ≠ 0) →
      (q : ℕ) → Fintype.card V ≤ 2 ^ q → (M_b : ℕ) → 1 ≤ M_b → PMF (Setoid V) :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec {V} _ hn A hout q hcard M_b hMb ↦
    let E := chunkEdgePartition A hMb
    (batchedRoundPMF A E hout q hcard).bind fun H ↦
      if _h1 : E.numBatches ≤ 1 then PMF.pure H
      else if h2 : blocks H = Fintype.card V then PMF.pure H
      else
        have hlt : blocks H < n := by
          have hle : blocks H ≤ Fintype.card V := by
            simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
          omega
        let : Fintype (Quotient H) := by classical exact inferInstance
        have hqcard : Fintype.card (Quotient H) = blocks H := by
          rw [← Nat.card_eq_fintype_card]; rfl
        have hcard' : Fintype.card (Quotient H) ≤ 2 ^ q := by omega
        (rec (blocks H) hlt hqcard (quotientMatrixRep A H)
          (hasOutEdge_quotientMatrixRep A H hout) q hcard' M_b hMb).map (pullbackSetoid H)

/-- Exact output distribution of Algorithm 2 (RBSC, `alg:rbsc`, `main.tex:432-465`). -/
noncomputable def rbscPMF {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q)
    {M_b : ℕ} (hMb : 1 ≤ M_b) : PMF (Setoid V) :=
  rbscPMFAux (Fintype.card V) rfl A hout q hcard M_b hMb

end RBSCAlgorithm

section RBSCComplexity

variable {V : Type*} [Fintype V]

/-- Incremental active-node single-iteration operation count of RSC executed on batch `k` with
`n_k = |V_k|` active inner nodes and `m_k` edges (`main.tex:983`). -/
noncomputable def rscBatchIterWork (n_k m_k q k_blocks : ℕ) : ℝ :=
  expectedRejectionDraws k_blocks q * ((n_k : ℝ) + (n_k : ℝ) * (log2Ceil n_k : ℝ)) +
    ((m_k : ℝ) + (n_k : ℝ) + (n_k : ℝ) * (log2Ceil n_k : ℝ))

/-- Incremental active-node expected operation count of RSC invoked on batch `(V, A|_{E_k})`
with `n_k = |V_k|` active inner nodes starting from partition `H` (`main.tex:983`). -/
noncomputable def rscBatchExpectedTime (A_k : Matrix V V ℕ) (n_k q : ℕ)
    (hcard : Fintype.card V ≤ 2 ^ q) (H : Setoid V) : ℝ :=
  rscBatchIterWork n_k (nonzeroCount A_k) q (blocks H) +
    ∑' v : Quotient H ↪ ZMod (2 ^ q),
      (uniformBlockEmb H q hcard v).toReal *
        @dite _ (refineStep A_k q H v = H) (Classical.propDecidable _)
          (fun _ ↦ (0 : ℝ))
          (fun h ↦
            have : Fintype.card V - blocks (refineStep A_k q H v) < Fintype.card V - blocks H := by
              have hlt : refineStep A_k q H v < H := lt_of_le_of_ne (refineStep_le A_k q H v) h
              have hblt : blocks H < blocks (refineStep A_k q H v) := blocks_lt_of_lt hlt
              have hble : blocks (refineStep A_k q H v) ≤ Fintype.card V := by
                simpa only [Nat.card_eq_fintype_card] using blocks_le_card (refineStep A_k q H v)
              omega
            rscBatchExpectedTime A_k n_k q hcard (refineStep A_k q H v))
termination_by Fintype.card V - blocks H

/-- Bound on `rscBatchExpectedTime` for batch `k` starting from `batchInitPartition E k`:
at most `max n_k 1 * (m_k + 6 * n_k * log2Ceil n_k)` operations. -/
theorem rscBatchExpectedTime_le (A : Matrix V V ℕ) [Nonempty V] (E : EdgePartition A)
    (k : Fin E.numBatches) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) :
    let n_k := (innerNodes E k).card
    let m_k := (E.batch k).card
    rscBatchExpectedTime (restrictMatrix A (E.batch k)) n_k q hcard (batchInitPartition E k) ≤
      ((max n_k 1 : ℕ) : ℝ) * ((m_k : ℝ) + 6 * (n_k : ℝ) * (log2Ceil n_k : ℝ)) := by
  classical
  set n_k := (innerNodes E k).card
  set m_k := (E.batch k).card
  set A_k := restrictMatrix A (E.batch k)
  have hm_eq : nonzeroCount A_k = m_k := nonzeroCount_restrictMatrix_batch E k
  have hsqrt_eq : Real.sqrt ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ ((q : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  set W : ℝ := (m_k : ℝ) + 6 * (n_k : ℝ) * (log2Ceil n_k : ℝ)
  have hW_nonneg : 0 ≤ W := by positivity
  have hmain : ∀ d : ℕ, ∀ K : Setoid V, Fintype.card V - blocks K = d →
      rscBatchExpectedTime A_k n_k q hcard K ≤ ((d + 1 : ℕ) : ℝ) * W := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro K hd
      rw [rscBatchExpectedTime]
      have : NeZero (2 ^ q) := ⟨by positivity⟩
      have : Nonempty (Quotient K ↪ ZMod (2 ^ q)) := nonempty_embedding_zmod K q hcard
      have hk1 : 1 ≤ blocks K := blocks_pos K
      have hk_le_n : blocks K ≤ Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using blocks_le_card K
      have hk2 : (blocks K : ℝ) ≤ Real.sqrt ((2 ^ q : ℕ) : ℝ) := by
        rw [hsqrt_eq]
        exact (Nat.cast_le.mpr hk_le_n).trans hn
      have hdraw : expectedRejectionDraws (blocks K) q ≤ 5 / 3 :=
        expectedRejectionDraws_le_five_thirds hq hk1 hk2
      have hlog1 : (1 : ℝ) ≤ (log2Ceil n_k : ℝ) := Nat.one_le_cast.mpr (one_le_log2Ceil n_k)
      have hn_le : (n_k : ℝ) ≤ (n_k : ℝ) * (log2Ceil n_k : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1
      have hiter : rscBatchIterWork n_k (nonzeroCount A_k) q (blocks K) ≤ W := by
        unfold rscBatchIterWork
        rw [hm_eq]
        have hmul : expectedRejectionDraws (blocks K) q *
            ((n_k : ℝ) + (n_k : ℝ) * (log2Ceil n_k : ℝ)) ≤
            (5 / 3 : ℝ) * ((n_k : ℝ) + (n_k : ℝ) * (log2Ceil n_k : ℝ)) :=
          mul_le_mul_of_nonneg_right hdraw (by positivity)
        linarith
      rw [tsum_fintype]
      have hsum :
          ∑ v : Quotient K ↪ ZMod (2 ^ q),
            (uniformBlockEmb K q hcard v).toReal *
              @dite _ (refineStep A_k q K v = K) (Classical.propDecidable _)
                (fun _ ↦ (0 : ℝ))
                (fun _ ↦ rscBatchExpectedTime A_k n_k q hcard (refineStep A_k q K v)) ≤
            (d : ℝ) * W := by
        refine sum_mul_le _ _ ((d : ℝ) * W) fun v ↦ ?_
        by_cases hv : refineStep A_k q K v = K
        · simp only [hv, ↓reduceDIte]
          positivity
        · simp only [hv, ↓reduceDIte]
          set K' := refineStep A_k q K v
          have hlt : K' < K := lt_of_le_of_ne (refineStep_le A_k q K v) hv
          have hblt : blocks K < blocks K' := blocks_lt_of_lt hlt
          have hble : blocks K' ≤ Fintype.card V := by
            simpa only [Nat.card_eq_fintype_card] using blocks_le_card K'
          have hd' : Fintype.card V - blocks K' < d := by omega
          have hle' : Fintype.card V - blocks K' + 1 ≤ d := by omega
          exact (ih _ hd' K' rfl).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle') hW_nonneg)
      push_cast
      linarith
  have hsub := card_sub_blocks_batchInitPartition E k
  have hmax : (Fintype.card V - blocks (batchInitPartition E k) + 1) = max n_k 1 := by omega
  have h := hmain (Fintype.card V - blocks (batchInitPartition E k)) (batchInitPartition E k) rfl
  rwa [hmax] at h

/-- Expected operation count of a single outer iteration of Algorithm 2 (RBSC, `main.tex:453, 983`):
edge partitioning (`m`), inner-node discovery (`m + n`), batch invocations of `RSC` on nontrivial
batches (`|V_k| ≥ 2`, skipping trivial `|V_k| ≤ 1` batches where `H_k^0 = ⊥` is already discrete),
`O(n)` partition updates, and quotient graph construction (`n * m`). -/
noncomputable def rbscOuterRoundCost (A : Matrix V V ℕ) (E : EdgePartition A) (q : ℕ)
    (hcard : Fintype.card V ≤ 2 ^ q) : ℝ :=
  (nonzeroCount A : ℝ) + ((nonzeroCount A : ℝ) + (Fintype.card V : ℝ)) +
    (∑ k : Fin E.numBatches,
      if (innerNodes E k).card ≤ 1 then (0 : ℝ)
      else rscExpectedTime (restrictMatrix A (E.batch k)) q hcard (batchInitPartition E k)) +
    (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * (nonzeroCount A : ℝ)

/-- Bound on a single outer iteration of Algorithm 2 (`main.tex:983`):
`rbscOuterRoundCost ≤ (2 * n + 3) * m + 2 * n + 6 * n^2 * ⌈log₂ n⌉`. -/
theorem rbscOuterRoundCost_le (A : Matrix V V ℕ) [Nonempty V] (E : EdgePartition A)
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) :
    rbscOuterRoundCost A E q hcard ≤
      (2 * (Fintype.card V : ℝ) + 3) * (nonzeroCount A : ℝ) +
        2 * (Fintype.card V : ℝ) +
        6 * (Fintype.card V : ℝ) ^ 2 * (log2Ceil (Fintype.card V) : ℝ) := by
  unfold rbscOuterRoundCost
  set n := Fintype.card V
  set m := nonzeroCount A
  have hfor :
      ∑ k : Fin E.numBatches,
        (if (innerNodes E k).card ≤ 1 then (0 : ℝ)
         else rscExpectedTime (restrictMatrix A (E.batch k)) q hcard (batchInitPartition E k)) ≤
        ((n : ℝ) + 1) * (m : ℝ) + 6 * (n : ℝ) ^ 2 * (log2Ceil n : ℝ) := by
    have hpt : ∀ k : Fin E.numBatches,
        (if (innerNodes E k).card ≤ 1 then (0 : ℝ)
         else rscExpectedTime (restrictMatrix A (E.batch k)) q hcard (batchInitPartition E k)) ≤
          ((n : ℝ) + 1) * ((E.batch k).card : ℝ) +
            6 * ((innerNodes E k).card : ℝ) * ((n : ℝ) * (log2Ceil n : ℝ)) := by
      intro k
      set n_k := (innerNodes E k).card
      set m_k := (E.batch k).card
      by_cases hk : n_k ≤ 1
      · simp only [n_k, hk, ↓reduceIte]
        positivity
      · simp only [n_k, hk, ↓reduceIte]
        have hb := rscExpectedTime_le_gap (restrictMatrix A (E.batch k)) hq hn hcard
          (batchInitPartition E k)
        rw [nonzeroCount_restrictMatrix_batch E k] at hb
        have hsub := card_sub_blocks_batchInitPartition E k
        have hgap : Fintype.card V - blocks (batchInitPartition E k) + 1 = n_k := by omega
        rw [hgap] at hb
        have hnk_le : n_k ≤ n := Finset.card_le_univ _
        have hnk_real : (n_k : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast (show n_k ≤ n + 1 by omega)
        have hterm1 : (n_k : ℝ) * (m_k : ℝ) ≤ ((n : ℝ) + 1) * (m_k : ℝ) :=
          mul_le_mul_of_nonneg_right hnk_real (Nat.cast_nonneg _)
        linarith
    calc
      ∑ k : Fin E.numBatches,
          (if (innerNodes E k).card ≤ 1 then (0 : ℝ)
           else rscExpectedTime (restrictMatrix A (E.batch k)) q hcard (batchInitPartition E k))
          ≤ ∑ k : Fin E.numBatches,
              (((n : ℝ) + 1) * ((E.batch k).card : ℝ) +
                6 * ((innerNodes E k).card : ℝ) * ((n : ℝ) * (log2Ceil n : ℝ))) :=
            Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ((n : ℝ) + 1) * (∑ k : Fin E.numBatches, ((E.batch k).card : ℝ)) +
            6 * (∑ k : Fin E.numBatches, ((innerNodes E k).card : ℝ)) *
              ((n : ℝ) * (log2Ceil n : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ((n : ℝ) + 1) * (m : ℝ) + 6 * (n : ℝ) * ((n : ℝ) * (log2Ceil n : ℝ)) := by
            have hsum_m : ∑ k : Fin E.numBatches, ((E.batch k).card : ℝ) = (m : ℝ) := by
              rw [← Nat.cast_sum, E.sum_card_batch]
            have hsum_n : ∑ k : Fin E.numBatches, ((innerNodes E k).card : ℝ) ≤ (n : ℝ) := by
              rw [← Nat.cast_sum]
              exact Nat.cast_le.mpr (sum_card_innerNodes_le E hout)
            rw [hsum_m]
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_n (by norm_num : (0 : ℝ) ≤ 6))
              (show 0 ≤ (n : ℝ) * (log2Ceil n : ℝ) by positivity)
            linarith
      _ = ((n : ℝ) + 1) * (m : ℝ) + 6 * (n : ℝ) ^ 2 * (log2Ceil n : ℝ) := by ring
  linarith

/-- Exact expected total operation count of Algorithm 2 (RBSC, `alg:rbsc`, `main.tex:432-465`)
defined by well-founded recursion on `|V|`. -/
noncomputable def rbscExpectedTimeAux.{u} :
    (n : ℕ) → ∀ {V : Type u} [Fintype V], Fintype.card V = n →
      (A : Matrix V V ℕ) → (∀ i : V, ∃ j : V, A i j ≠ 0) →
      (q : ℕ) → Fintype.card V ≤ 2 ^ q → (M_b : ℕ) → 1 ≤ M_b → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec {V} _ hn A hout q hcard M_b hMb ↦
    let E := chunkEdgePartition A hMb
    rbscOuterRoundCost A E q hcard +
      if _h1 : E.numBatches ≤ 1 then 0
      else
        ∑' H : Setoid V, (batchedRoundPMF A E hout q hcard H).toReal *
          if h2 : blocks H = Fintype.card V then 0
          else
            have hlt : blocks H < n := by
              have hle : blocks H ≤ Fintype.card V := by
                simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
              omega
            let : Fintype (Quotient H) := by classical exact inferInstance
            have hqcard : Fintype.card (Quotient H) = blocks H := by
              rw [← Nat.card_eq_fintype_card]; rfl
            have hcard' : Fintype.card (Quotient H) ≤ 2 ^ q := by omega
            rec (blocks H) hlt hqcard (quotientMatrixRep A H)
              (hasOutEdge_quotientMatrixRep A H hout) q hcard' M_b hMb

/-- Unfolding equation for `rbscExpectedTimeAux`. -/
private theorem rbscExpectedTimeAux_eq.{u} (n : ℕ) {W : Type u} [Fintype W]
    (hn : Fintype.card W = n) (A : Matrix W W ℕ) (hout : ∀ i : W, ∃ j : W, A i j ≠ 0)
    (q : ℕ) (hcard : Fintype.card W ≤ 2 ^ q) (M_b : ℕ) (hMb : 1 ≤ M_b) :
    rbscExpectedTimeAux n hn A hout q hcard M_b hMb =
      let E := chunkEdgePartition A hMb
      rbscOuterRoundCost A E q hcard +
        if _h1 : E.numBatches ≤ 1 then 0
        else
          ∑' H : Setoid W, (batchedRoundPMF A E hout q hcard H).toReal *
            if _h2 : blocks H = Fintype.card W then 0
            else
              let : Fintype (Quotient H) := by classical exact inferInstance
              have hqcard : Fintype.card (Quotient H) = blocks H := by
                rw [← Nat.card_eq_fintype_card]; rfl
              have hle : blocks H ≤ Fintype.card W := by
                simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
              have hcard' : Fintype.card (Quotient H) ≤ 2 ^ q := by omega
              rbscExpectedTimeAux (blocks H) hqcard (quotientMatrixRep A H)
                (hasOutEdge_quotientMatrixRep A H hout) q hcard' M_b hMb := by
  rw [rbscExpectedTimeAux, WellFounded.fix_eq]

/-- Exact expected total operation count of Algorithm 2 (RBSC, `alg:rbsc`). -/
noncomputable def rbscExpectedTime (A : Matrix V V ℕ) (hout : ∀ i : V, ∃ j : V, A i j ≠ 0)
    (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q) {M_b : ℕ} (hMb : 1 ≤ M_b) : ℝ :=
  rbscExpectedTimeAux (Fintype.card V) rfl A hout q hcard M_b hMb

/-- Space complexity of Algorithm 2 (RBSC, `main.tex:983`): sparse edge representation (`m`) plus
batch/inner-node/partition vectors of length `n`. -/
noncomputable def rbscSpace (A : Matrix V V ℕ) : ℕ :=
  nonzeroCount A + 5 * Fintype.card V

/-- Theorem 3 (Expected worst-case time complexity of RBSC, `thm:rbsc-complexity`,
`main.tex:468-472, 983-984`): unconditionally bounded by
`n * ((2 * n + 3) * m + 2 * n + 6 * n^2 * ⌈log₂ n⌉)`. -/
theorem thm_rbsc_expected_time_le (A : Matrix V V ℕ) [Nonempty V]
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q) {M_b : ℕ} (hMb : 1 ≤ M_b) :
    rbscExpectedTime A hout q hcard hMb ≤
      (Fintype.card V : ℝ) *
        ((2 * (Fintype.card V : ℝ) + 3) * (nonzeroCount A : ℝ) +
          2 * (Fintype.card V : ℝ) +
          6 * (Fintype.card V : ℝ) ^ 2 * (log2Ceil (Fintype.card V) : ℝ)) := by
  suffices h : ∀ (n : ℕ) {W : Type _} [Fintype W] [Nonempty W] (hnW : Fintype.card W = n)
      (B : Matrix W W ℕ) (hbout : ∀ i : W, ∃ j : W, B i j ≠ 0)
      (hnB : (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
      (hcardB : Fintype.card W ≤ 2 ^ q),
      rbscExpectedTimeAux n hnW B hbout q hcardB M_b hMb ≤
        (n : ℝ) *
          ((2 * (n : ℝ) + 3) * (nonzeroCount B : ℝ) +
            2 * (n : ℝ) + 6 * (n : ℝ) ^ 2 * (log2Ceil n : ℝ)) from
    h (Fintype.card V) rfl A hout hn hcard
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ hnW B hbout hnB hcardB
    rw [rbscExpectedTimeAux_eq]
    dsimp only
    set E := chunkEdgePartition B hMb
    set W_outer : ℝ :=
      (2 * (n : ℝ) + 3) * (nonzeroCount B : ℝ) +
        2 * (n : ℝ) + 6 * (n : ℝ) ^ 2 * (log2Ceil n : ℝ)
    have hW_nonneg : 0 ≤ W_outer := by positivity
    have hround : rbscOuterRoundCost B E q hcardB ≤ W_outer := by
      have := rbscOuterRoundCost_le B E hbout hq hnB hcardB
      simpa only [hnW] using this
    have hn1 : 1 ≤ n := hnW ▸ Fintype.card_pos (α := W)
    by_cases h1 : E.numBatches ≤ 1
    · simp only [h1, ↓reduceDIte, add_zero]
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      nlinarith
    · simp only [h1, ↓reduceDIte]
      let : Fintype (Setoid W) := Fintype.ofFinite _
      rw [tsum_fintype]
      have hsum :
          ∑ H : Setoid W, (batchedRoundPMF B E hbout q hcardB H).toReal *
            (if h2 : blocks H = Fintype.card W then (0 : ℝ)
             else
               let : Fintype (Quotient H) := by classical exact inferInstance
               have hqcard : Fintype.card (Quotient H) = blocks H := by
                 rw [← Nat.card_eq_fintype_card]; rfl
               have hle_b : blocks H ≤ Fintype.card W := by
                 simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
               have hcard' : Fintype.card (Quotient H) ≤ 2 ^ q := by omega
               rbscExpectedTimeAux (blocks H) hqcard (quotientMatrixRep B H)
                 (hasOutEdge_quotientMatrixRep B H hbout) q hcard' M_b hMb) ≤
            ((n - 1 : ℕ) : ℝ) * W_outer := by
        refine sum_mul_le _ _ (((n - 1 : ℕ) : ℝ) * W_outer) fun H ↦ ?_
        split_ifs with h2
        · positivity
        · let : Fintype (Quotient H) := by classical exact inferInstance
          have : Nonempty (Quotient H) := ⟨Quotient.mk H (Classical.arbitrary W)⟩
          have hqcard : Fintype.card (Quotient H) = blocks H := by
            rw [← Nat.card_eq_fintype_card]; rfl
          have hle_b : blocks H ≤ Fintype.card W := by
            simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
          have hlt : blocks H < n := by omega
          have hle_pred : blocks H ≤ n - 1 := by omega
          have hnB' : (Fintype.card (Quotient H) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) := by
            rw [hqcard]
            exact (Nat.cast_le.mpr hle_b).trans hnB
          have hcard' : Fintype.card (Quotient H) ≤ 2 ^ q := by omega
          have hrec := ih (blocks H) hlt hqcard (quotientMatrixRep B H)
            (hasOutEdge_quotientMatrixRep B H hbout) hnB' hcard'
          have hm' : nonzeroCount (quotientMatrixRep B H) ≤ nonzeroCount B :=
            nonzeroCount_quotientMatrixRep_le B H
          have hlog' : log2Ceil (blocks H) ≤ log2Ceil n := log2Ceil_mono hlt.le
          have hW' :
              (2 * (blocks H : ℝ) + 3) * (nonzeroCount (quotientMatrixRep B H) : ℝ) +
                2 * (blocks H : ℝ) + 6 * (blocks H : ℝ) ^ 2 * (log2Ceil (blocks H) : ℝ) ≤
                W_outer := by
            have hb_real : (blocks H : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlt.le
            have hm_real : (nonzeroCount (quotientMatrixRep B H) : ℝ) ≤ (nonzeroCount B : ℝ) :=
              Nat.cast_le.mpr hm'
            have hl_real : (log2Ceil (blocks H) : ℝ) ≤ (log2Ceil n : ℝ) :=
              Nat.cast_le.mpr hlog'
            have hsq : (blocks H : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
            have ht1 : (2 * (blocks H : ℝ) + 3) * (nonzeroCount (quotientMatrixRep B H) : ℝ) ≤
                (2 * (n : ℝ) + 3) * (nonzeroCount B : ℝ) :=
              mul_le_mul (by linarith) hm_real (Nat.cast_nonneg _) (by positivity)
            have ht2 : 6 * (blocks H : ℝ) ^ 2 * (log2Ceil (blocks H) : ℝ) ≤
                6 * (n : ℝ) ^ 2 * (log2Ceil n : ℝ) :=
              mul_le_mul (by linarith) hl_real (Nat.cast_nonneg _) (by positivity)
            linarith
          have hstep :=
            mul_le_mul (Nat.cast_le.mpr hle_pred) hW' (by positivity) (Nat.cast_nonneg _)
          exact hrec.trans hstep
      have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      rw [hsub_cast] at hsum
      nlinarith

/-- Theorem 3 (`thm:rbsc-complexity`, `main.tex:468-472, 983`): under the paper's presentation
assumption `n * ⌈log₂ n⌉ ≤ m`, the expected worst-case time complexity of Algorithm 2 (RBSC) is at
most `13 * n^2 * m = O(n^2 m)`. -/
theorem thm_rbsc_expected_time_le_n2m (A : Matrix V V ℕ) [Nonempty V]
    (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) {q : ℕ} (hq : 64 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2))
    (hcard : Fintype.card V ≤ 2 ^ q)
    (hsparse : Fintype.card V * log2Ceil (Fintype.card V) ≤ nonzeroCount A)
    {M_b : ℕ} (hMb : 1 ≤ M_b) :
    rbscExpectedTime A hout q hcard hMb ≤
      13 * (Fintype.card V : ℝ) ^ 2 * (nonzeroCount A : ℝ) := by
  have h := thm_rbsc_expected_time_le A hout hq hn hcard hMb
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog1 : (1 : ℝ) ≤ (log2Ceil (Fintype.card V) : ℝ) :=
    Nat.one_le_cast.mpr (one_le_log2Ceil _)
  have hsp : (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ) ≤ (nonzeroCount A : ℝ) := by
    exact_mod_cast hsparse
  have hn_le_m : (Fintype.card V : ℝ) ≤ (nonzeroCount A : ℝ) := by
    have : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hlog1
    linarith
  have hcub : (Fintype.card V : ℝ) ^ 3 * (log2Ceil (Fintype.card V) : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 * (nonzeroCount A : ℝ) := by
    have hmul :=
      mul_le_mul_of_nonneg_left hsp (show (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 by positivity)
    linarith [show (Fintype.card V : ℝ) ^ 3 * (log2Ceil (Fintype.card V) : ℝ) =
      (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * (log2Ceil (Fintype.card V) : ℝ)) by ring]
  have h1 : (Fintype.card V : ℝ) * (nonzeroCount A : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 * (nonzeroCount A : ℝ) := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hn1) (Nat.cast_nonneg _)
  have h2 : (Fintype.card V : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * (nonzeroCount A : ℝ) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hexp :
      (Fintype.card V : ℝ) *
        ((2 * (Fintype.card V : ℝ) + 3) * (nonzeroCount A : ℝ) +
          2 * (Fintype.card V : ℝ) +
          6 * (Fintype.card V : ℝ) ^ 2 * (log2Ceil (Fintype.card V) : ℝ)) =
      2 * (Fintype.card V : ℝ) ^ 2 * (nonzeroCount A : ℝ) +
        3 * ((Fintype.card V : ℝ) * (nonzeroCount A : ℝ)) +
        2 * (Fintype.card V : ℝ) ^ 2 +
        6 * ((Fintype.card V : ℝ) ^ 3 * (log2Ceil (Fintype.card V) : ℝ)) := by ring
  linarith [h, hexp, h1, h2, hcub]

/-- Theorem 3 (Space complexity of RBSC, `thm:rbsc-complexity`, `main.tex:471, 983`):
`rbscSpace A ≤ 6 * m = O(m)` under Footnote 1 (every node has at least one outgoing edge). -/
theorem thm_rbsc_space_le (A : Matrix V V ℕ) (hout : ∀ i : V, ∃ j : V, A i j ≠ 0) :
    rbscSpace A ≤ 6 * nonzeroCount A := by
  have hle := card_le_nonzeroCount_of_hasOutEdge A hout
  unfold rbscSpace
  omega

/-- Nonnegativity of `rbscExpectedTime`. -/
theorem rbscExpectedTime_nonneg (A : Matrix V V ℕ) (hout : ∀ i : V, ∃ j : V, A i j ≠ 0)
    (q : ℕ) (hcard : Fintype.card V ≤ 2 ^ q) {M_b : ℕ} (hMb : 1 ≤ M_b) :
    0 ≤ rbscExpectedTime A hout q hcard hMb := by
  suffices h : ∀ (n : ℕ) {W : Type _} [Fintype W] (hnW : Fintype.card W = n)
      (B : Matrix W W ℕ) (hbout : ∀ i : W, ∃ j : W, B i j ≠ 0)
      (hc : Fintype.card W ≤ 2 ^ q),
      0 ≤ rbscExpectedTimeAux n hnW B hbout q hc M_b hMb from
    h (Fintype.card V) rfl A hout hcard
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hnW B hbout hc
    rw [rbscExpectedTimeAux_eq]
    dsimp only
    set E := chunkEdgePartition B hMb
    have hround : 0 ≤ rbscOuterRoundCost B E q hc := by
      unfold rbscOuterRoundCost
      have hs : 0 ≤ ∑ k : Fin E.numBatches,
          (if (innerNodes E k).card ≤ 1 then (0 : ℝ)
           else rscExpectedTime (restrictMatrix B (E.batch k)) q hc (batchInitPartition E k)) := by
        refine Finset.sum_nonneg fun k _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact rscExpectedTime_nonneg _ q hc _
      positivity
    split_ifs with h1
    · linarith
    · let : Fintype (Setoid W) := Fintype.ofFinite _
      rw [tsum_fintype]
      have hsum : 0 ≤ ∑ H : Setoid W, (batchedRoundPMF B E hbout q hc H).toReal *
          if h2 : blocks H = Fintype.card W then (0 : ℝ)
          else
            let : Fintype (Quotient H) := by classical exact inferInstance
            have hqcard : Fintype.card (Quotient H) = blocks H := by
              rw [← Nat.card_eq_fintype_card]; rfl
            have hle_b : blocks H ≤ Fintype.card W := by
              simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
            have hc' : Fintype.card (Quotient H) ≤ 2 ^ q := by omega
            rbscExpectedTimeAux (blocks H) hqcard (quotientMatrixRep B H)
              (hasOutEdge_quotientMatrixRep B H hbout) q hc' M_b hMb := by
        refine Finset.sum_nonneg fun H _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
        split_ifs with h2
        · exact le_rfl
        · let : Fintype (Quotient H) := by classical exact inferInstance
          have hle_b : blocks H ≤ Fintype.card W := by
            simpa only [Nat.card_eq_fintype_card] using blocks_le_card H
          exact ih (blocks H) (by omega) _ _ _ _
      exact add_nonneg hround hsum

/-- Asymptotic `O(nm)` and `O(n^2 m)` formulation using Mathlib's `Asymptotics.IsBigO` over
families of graph instances satisfying the assumptions of Theorems 1 and 3 (`main.tex:295, 470`). -/
theorem thm_rsc_and_rbsc_isBigO {ι : Type*} {l : Filter ι}
    (n : ι → ℕ) (q : ι → ℕ) (M_b : ι → ℕ)
    (A : ∀ i : ι, Matrix (Fin (n i)) (Fin (n i)) ℕ)
    (H₀ : ∀ i : ι, Setoid (Fin (n i)))
    (hnpos : ∀ i, 1 ≤ n i)
    (hq : ∀ i, 64 ≤ q i)
    (hn_le : ∀ i, (n i : ℝ) ≤ (2 : ℝ) ^ ((q i : ℝ) / 2))
    (hcard : ∀ i, Fintype.card (Fin (n i)) ≤ 2 ^ q i)
    (hout : ∀ i (u : Fin (n i)), ∃ v : Fin (n i), A i u v ≠ 0)
    (hsparse : ∀ i, n i * log2Ceil (n i) ≤ nonzeroCount (A i))
    (hMb : ∀ i, 1 ≤ M_b i) :
    Asymptotics.IsBigO l
      (fun i ↦ rscExpectedTime (A i) (q i) (hcard i) (H₀ i))
      (fun i ↦ (n i : ℝ) * (nonzeroCount (A i) : ℝ)) ∧
    Asymptotics.IsBigO l
      (fun i ↦ rbscExpectedTime (A i) (hout i) (q i) (hcard i) (hMb i))
      (fun i ↦ (n i : ℝ) ^ 2 * (nonzeroCount (A i) : ℝ)) ∧
    Asymptotics.IsBigO l
      (fun i ↦ (rbscSpace (A i) : ℝ))
      (fun i ↦ (nonzeroCount (A i) : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 7 (Filter.Eventually.of_forall fun i ↦ ?_)
    have : Nonempty (Fin (n i)) := ⟨⟨0, hnpos i⟩⟩
    have hnn := rscExpectedTime_nonneg (A i) (q i) (hcard i) (H₀ i)
    have hub := thm_rsc_expected_time_le_nm (A i) (hq i) (by simpa using hn_le i)
      (hcard i) (by simpa using hsparse i) (H₀ i)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    simpa [mul_assoc] using hub
  · refine Asymptotics.IsBigO.of_bound 13 (Filter.Eventually.of_forall fun i ↦ ?_)
    have : Nonempty (Fin (n i)) := ⟨⟨0, hnpos i⟩⟩
    have hnn := rbscExpectedTime_nonneg (A i) (hout i) (q i) (hcard i) (hMb i)
    have hub := thm_rbsc_expected_time_le_n2m (A i) (hout i) (hq i) (by simpa using hn_le i)
      (hcard i) (by simpa using hsparse i) (hMb i)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    simpa [mul_assoc] using hub
  · refine Asymptotics.IsBigO.of_bound 6 (Filter.Eventually.of_forall fun i ↦ ?_)
    have hub : (rbscSpace (A i) : ℝ) ≤ 6 * (nonzeroCount (A i) : ℝ) := by
      exact_mod_cast thm_rbsc_space_le (A i) (hout i)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hub

end RBSCComplexity

end Papers.arxiv_2607_02603
