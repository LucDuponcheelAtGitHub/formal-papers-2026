module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Koshkarov, Nadia Tahiri,
   "Polynomial-time completion of phylogenetic tree sets", arXiv:2604.23984,
   https://arxiv.org/abs/2604.23984. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23984.Defs
public import Papers.arxiv_2604_23984.Consensus
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-Case Time Complexity Analysis (Lemmas 1–2 and Theorem 2)

Formalizes the polynomial-time worst-case complexity bounds from Section 4
(`submission.tex:329-380`) of Koshkarov and Tahiri, *Polynomial-time completion of phylogenetic
tree sets* (`arXiv:2604.23984`), on standard Lean axioms.

Let `n = 𝒯.size` be the number of input rooted binary phylogenetic trees and `m = 𝒯.taxa.card` be
the total number of distinct taxa. Every tree `T ∈ 𝒯.trees` has at most `m` leaves, `2m - 1` nodes,
`2m - 2` edges, and `m - 1` non-trivial internal clades.

## Main definitions

* `Papers.arxiv_2604_23984.mcsExtractCost`, `mcsFilterGroupCost`, `mcsSelectionCost`,
  `mcsSelectionWorstCase`: step-cost model and worst-case function for MCS selection (Lemma 1).
* `Papers.arxiv_2604_23984.consensusWeightCost`, `consensusSplitCount`, `consensusFreqCost`,
  `consensusBranchLenCost`, `consensusCost`, `consensusWorstCase`: step-cost model and worst-case
  function for weighted majority-rule consensus construction (Lemma 2).
* `Papers.arxiv_2604_23984.insertionEvalCost`, `targetCompletionCost`, `overallCompletionCost`,
  `overallWorstCase`: step-cost model and worst-case function for subtree insertion evaluation and
  full tree-set completion (Theorem 2).

## Main results

* `Papers.arxiv_2604_23984.mcsExtractCost_le`, `mcsSelectionCost_le`,
  `lemma_mcs_selection_complexity`, `mcsSelectionWorstCase_isBigO`: Lemma 1 (`lemma:alg2_comp`),
  establishing `O(n * m^2)` worst-case time complexity for MCS selection.
* `Papers.arxiv_2604_23984.consensusSplitCount_le`, `consensusCost_le`,
  `lemma_consensus_complexity`, `consensusWorstCase_isBigO`: Lemma 2 (`lemma:const_cons`),
  establishing `O(n^2 * m)` worst-case time complexity for weighted consensus construction.
* `Papers.arxiv_2604_23984.insertionEvalCost_le`, `targetCompletionCost_le`,
  `overallCompletionCost_le`, `theorem_overall_complexity`, `overallWorstCase_isBigO`: Theorem 2
  (`theorem:alg_comp`), establishing `O(n^3 * m^2 + n * m^3)` overall worst-case time complexity.
-/

public section

namespace Papers.arxiv_2604_23984

/-! ### Auxiliary Structural and Summation Bounds -/

section AuxBounds

variable {α : Type*}

private theorem list_map_sum_le_length_mul {β : Type*} :
    ∀ {l : List β} {f : β → ℕ} {B : ℕ}, (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _, _, _ => by simp
  | x :: rest, f, B, hf => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx : f x ≤ B := hf x List.mem_cons_self
    have hrest := list_map_sum_le_length_mul (l := rest)
      fun y hy => hf y (List.mem_cons_of_mem x hy)
    have hmul : (rest.length + 1) * B = B + rest.length * B := by ring
    omega

private theorem nat_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ k => nlinarith

private theorem leaves_subset_taxa [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (j : Fin 𝒯.trees.length) : (𝒯.trees[j]).leaves ⊆ 𝒯.taxa := fun _ ha =>
  mem_leafUnion_iff.mpr ⟨𝒯.trees[j], List.getElem_mem j.isLt, ha⟩

private theorem card_leaves_le_taxa [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (j : Fin 𝒯.trees.length) : (𝒯.trees[j]).leaves.card ≤ 𝒯.taxa.card :=
  Finset.card_le_card (leaves_subset_taxa 𝒯 j)

private theorem nodeCount_le_taxa [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (j : Fin 𝒯.trees.length) : (𝒯.trees[j]).nodeCount ≤ 2 * 𝒯.taxa.card - 1 := by
  have hb : (𝒯.trees[j]).IsBinary := 𝒯.all_binary _ (List.getElem_mem j.isLt)
  have hu : (𝒯.trees[j]).UniqueLeaves := 𝒯.all_unique _ (List.getElem_mem j.isLt)
  have hcard := card_leaves_le_taxa 𝒯 j
  rw [hb.nodeCount_eq hu]
  omega

private theorem edgeCount_le_taxa [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (j : Fin 𝒯.trees.length) : (𝒯.trees[j]).edgeCount ≤ 2 * 𝒯.taxa.card - 2 := by
  have hb : (𝒯.trees[j]).IsBinary := 𝒯.all_binary _ (List.getElem_mem j.isLt)
  have hu : (𝒯.trees[j]).UniqueLeaves := 𝒯.all_unique _ (List.getElem_mem j.isLt)
  have hcard := card_leaves_le_taxa 𝒯 j
  rw [hb.edgeCount_eq hu]
  omega

private theorem card_internalClades_le_taxa [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (j : Fin 𝒯.trees.length) : (𝒯.trees[j]).internalClades.card ≤ 𝒯.taxa.card - 1 := by
  have hb : (𝒯.trees[j]).IsBinary := 𝒯.all_binary _ (List.getElem_mem j.isLt)
  have hu : (𝒯.trees[j]).UniqueLeaves := 𝒯.all_unique _ (List.getElem_mem j.isLt)
  have hcl := PhyloTree.card_internalClades_le hb hu
  have hcard := card_leaves_le_taxa 𝒯 j
  omega

private theorem length_sourceIndices_eq [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : (𝒯.sourceIndices i).length = 𝒯.size - 1 := by
  have hperm := (target_cons_sources_perm 𝒯 i).length_eq
  change ((𝒯.sourceIndices i).map fun j => 𝒯.trees[j]).length + 1 = 𝒯.trees.length at hperm
  rw [List.length_map] at hperm
  change (𝒯.sourceIndices i).length = 𝒯.trees.length - 1
  omega

private theorem length_contributingIndices_le [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) (A : Finset α) :
    (contributingIndices 𝒯 i A).length ≤ 𝒯.size - 1 := by
  calc
    (contributingIndices 𝒯 i A).length ≤ (𝒯.sourceIndices i).length := List.length_filter_le _ _
    _ = 𝒯.size - 1 := length_sourceIndices_eq 𝒯 i

private theorem card_missingTaxa_le_taxa [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : (𝒯.missingTaxa i).card ≤ 𝒯.taxa.card :=
  Finset.card_le_card Finset.sdiff_subset

private theorem length_selectMCSSequence_le_taxa [LinearOrder α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : (selectMCSSequence 𝒯 i).length ≤ 𝒯.taxa.card :=
  le_trans (selectMCSSequence_length_le 𝒯 i) (card_missingTaxa_le_taxa 𝒯 i)

private theorem nat_sSup_le_of_forall {S : Set ℕ} {B : ℕ} (hB : ∀ c ∈ S, c ≤ B) : sSup S ≤ B := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne hB
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le B

private theorem isBigO_nat_of_bound {f g : ℕ × ℕ → ℕ} (C : ℕ)
    (h : ∀ n m : ℕ, f (n, m) ≤ C * g (n, m)) :
    (fun p : ℕ × ℕ => (f p : ℝ)) =O[Filter.atTop] (fun p : ℕ × ℕ => (g p : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast h p.1 p.2

end AuxBounds

/-! ### Lemma 1: MCS Selection Complexity (`lemma:alg2_comp`) -/

section Lemma1

variable {α : Type*}

/-- Postorder candidate-subtree extraction cost across all source trees in one iteration of MCS
selection (`submission.tex:338-340`). -/
@[expose] def mcsExtractCost [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : ℕ :=
  ((𝒯.sourceIndices i).map fun j => (𝒯.trees[j]).nodeCount).sum

/-- Filtering, fallback threshold checking (at most 11 thresholds `0.5, 0.45, ..., 0.0`), frequency
counting, and grouping/argmax selection cost per MCS iteration (`submission.tex:342-344`). -/
@[expose] def mcsFilterGroupCost [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : ℕ :=
  13 * mcsExtractCost 𝒯 i

/-- Total step cost of MCS selection for target tree `T_i` (`submission.tex:336-346`). -/
@[expose] noncomputable def mcsSelectionCost [LinearOrder α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : ℕ :=
  (selectMCSSequence 𝒯 i).length * (mcsExtractCost 𝒯 i + mcsFilterGroupCost 𝒯 i)

/-- Worst-case MCS selection step cost over all overlapping tree sets on `m` taxa with `n` trees. -/
@[expose] noncomputable def mcsSelectionWorstCase (n m : ℕ) : ℕ :=
  sSup { c : ℕ | ∃ (𝒯 : OverlappingTreeSet (Fin m)) (i : Fin 𝒯.trees.length),
    𝒯.size = n ∧ 𝒯.taxa.card = m ∧ c = mcsSelectionCost 𝒯 i }

/-- Extraction cost per iteration is at most `(n - 1) * (2m - 1)` (`submission.tex:338`). -/
theorem mcsExtractCost_le [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) :
    mcsExtractCost 𝒯 i ≤ (𝒯.size - 1) * (2 * 𝒯.taxa.card - 1) := by
  unfold mcsExtractCost
  rw [← length_sourceIndices_eq 𝒯 i]
  exact list_map_sum_le_length_mul fun j _ => nodeCount_le_taxa 𝒯 j

/-- Explicit polynomial bound for MCS selection: at most `28 * n * m^2` steps. -/
theorem mcsSelectionCost_le [LinearOrder α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) :
    mcsSelectionCost 𝒯 i ≤ 28 * 𝒯.size * 𝒯.taxa.card ^ 2 := by
  have hex : mcsExtractCost 𝒯 i ≤ 2 * 𝒯.size * 𝒯.taxa.card := by
    have h1 := mcsExtractCost_le 𝒯 i
    have h2 : (𝒯.size - 1) * (2 * 𝒯.taxa.card - 1) ≤ 𝒯.size * (2 * 𝒯.taxa.card) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    calc
      mcsExtractCost 𝒯 i ≤ 𝒯.size * (2 * 𝒯.taxa.card) := le_trans h1 h2
      _ = 2 * 𝒯.size * 𝒯.taxa.card := by ring
  have hlen : (selectMCSSequence 𝒯 i).length ≤ 𝒯.taxa.card := length_selectMCSSequence_le_taxa 𝒯 i
  have hiter : mcsExtractCost 𝒯 i + mcsFilterGroupCost 𝒯 i ≤ 28 * 𝒯.size * 𝒯.taxa.card := by
    unfold mcsFilterGroupCost
    calc
      mcsExtractCost 𝒯 i + 13 * mcsExtractCost 𝒯 i = 14 * mcsExtractCost 𝒯 i := by ring
      _ ≤ 14 * (2 * 𝒯.size * 𝒯.taxa.card) := Nat.mul_le_mul_left 14 hex
      _ = 28 * 𝒯.size * 𝒯.taxa.card := by ring
  unfold mcsSelectionCost
  calc
    (selectMCSSequence 𝒯 i).length * (mcsExtractCost 𝒯 i + mcsFilterGroupCost 𝒯 i)
      ≤ 𝒯.taxa.card * (28 * 𝒯.size * 𝒯.taxa.card) := Nat.mul_le_mul hlen hiter
    _ = 28 * 𝒯.size * 𝒯.taxa.card ^ 2 := by ring

/-- **Lemma 1** (`lemma:alg2_comp`, `submission.tex:331-347`): universal explicit `O(n * m^2)`
bound for MCS selection. -/
theorem lemma_mcs_selection_complexity :
    ∃ C : ℕ, ∀ (α : Type*) [LinearOrder α] (𝒯 : OverlappingTreeSet α)
      (i : Fin 𝒯.trees.length),
      mcsSelectionCost 𝒯 i ≤ C * (𝒯.size * 𝒯.taxa.card ^ 2) := by
  refine ⟨28, fun α _ 𝒯 i => ?_⟩
  simpa [mul_assoc] using mcsSelectionCost_le 𝒯 i

/-- Worst-case MCS selection cost on `(n, m)` is bounded by `28 * n * m^2`. -/
theorem mcsSelectionWorstCase_le (n m : ℕ) :
    mcsSelectionWorstCase n m ≤ 28 * (n * m ^ 2) := by
  refine nat_sSup_le_of_forall fun c hc => ?_
  rcases hc with ⟨𝒯, i, hn, hm, rfl⟩
  have h := mcsSelectionCost_le 𝒯 i
  rw [hn, hm] at h
  simpa [mul_assoc] using h

/-- Every concrete instance on `Fin m` is bounded above by `mcsSelectionWorstCase`. -/
theorem mcsSelectionCost_le_worstCase {n m : ℕ} (𝒯 : OverlappingTreeSet (Fin m))
    (i : Fin 𝒯.trees.length) (hn : 𝒯.size = n) (hm : 𝒯.taxa.card = m) :
    mcsSelectionCost 𝒯 i ≤ mcsSelectionWorstCase n m := by
  refine le_csSup ⟨28 * (n * m ^ 2), ?_⟩ ⟨𝒯, i, hn, hm, rfl⟩
  intro c hc
  rcases hc with ⟨𝒯', i', hn', hm', rfl⟩
  have h := mcsSelectionCost_le 𝒯' i'
  rw [hn', hm'] at h
  simpa [mul_assoc] using h

/-- Asymptotic `IsBigO` form of **Lemma 1** (`lemma:alg2_comp`):
`mcsSelectionWorstCase (n, m) = O(n * m^2)` along `Filter.atTop` on `ℕ × ℕ`. -/
theorem mcsSelectionWorstCase_isBigO :
    (fun p : ℕ × ℕ => (mcsSelectionWorstCase p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
  have h := isBigO_nat_of_bound (f := fun p : ℕ × ℕ => mcsSelectionWorstCase p.1 p.2)
    (g := fun p : ℕ × ℕ => p.1 * p.2 ^ 2) 28 mcsSelectionWorstCase_le
  simpa [Nat.cast_mul, Nat.cast_pow] using h

end Lemma1

/-! ### Lemma 2: Weighted Majority-Rule Consensus Complexity (`lemma:const_cons`) -/

section Lemma2

variable {α : Type*}

/-- Cost of computing overlap weights `w_j = |L(T_j) ∩ L(T_i)| / |L(T_i)|` across all source trees
(`submission.tex:355`). -/
@[expose] def consensusWeightCost [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : ℕ :=
  ((𝒯.sourceIndices i).map fun j => (𝒯.trees[j]).leaves.card + (𝒯.target i).leaves.card).sum

/-- Total number of non-trivial internal clades (splits) gathered across contributing source trees
(`submission.tex:357`). -/
@[expose] def consensusSplitCount [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) (A : Finset α) : ℕ :=
  ((contributingIndices 𝒯 i A).map fun j => (𝒯.trees[j]).internalClades.card).sum

/-- Cost of computing weighted split frequencies `f(sp)` over all collected splits
(`submission.tex:359`). -/
@[expose] def consensusFreqCost [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) (A : Finset α) : ℕ :=
  consensusSplitCount 𝒯 i A * (contributingIndices 𝒯 i A).length

/-- Cost of computing weighted consensus branch lengths for majority-rule splits on `A`
(`submission.tex:361`). -/
@[expose] def consensusBranchLenCost [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) (A : Finset α) : ℕ :=
  (A.card - 1) * (contributingIndices 𝒯 i A).length

/-- Total step cost of weighted majority-rule consensus construction for MCS leaf set `A`
(`submission.tex:353-363`). -/
@[expose] def consensusCost [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) (A : Finset α) : ℕ :=
  consensusWeightCost 𝒯 i + consensusSplitCount 𝒯 i A +
    consensusFreqCost 𝒯 i A + consensusBranchLenCost 𝒯 i A

/-- Worst-case weighted consensus construction step cost over all overlapping tree sets on `m` taxa
with `n` trees and candidate leaf sets `A ⊆ L(𝒯)`. -/
@[expose] noncomputable def consensusWorstCase (n m : ℕ) : ℕ :=
  sSup { c : ℕ | ∃ (𝒯 : OverlappingTreeSet (Fin m)) (i : Fin 𝒯.trees.length) (A : Finset (Fin m)),
    𝒯.size = n ∧ 𝒯.taxa.card = m ∧ A ⊆ 𝒯.taxa ∧ c = consensusCost 𝒯 i A }

/-- Total collected splits across contributing source trees is at most `(n - 1) * (m - 1)`
(`submission.tex:357`). -/
theorem consensusSplitCount_le [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) (A : Finset α) :
    consensusSplitCount 𝒯 i A ≤ (𝒯.size - 1) * (𝒯.taxa.card - 1) := by
  unfold consensusSplitCount
  have h1 := list_map_sum_le_length_mul (l := contributingIndices 𝒯 i A)
    (f := fun j => (𝒯.trees[j]).internalClades.card) (B := 𝒯.taxa.card - 1)
    fun j _ => card_internalClades_le_taxa 𝒯 j
  exact le_trans h1 (Nat.mul_le_mul_right _ (length_contributingIndices_le 𝒯 i A))

/-- Explicit polynomial bound for weighted majority-rule consensus: at most `5 * n^2 * m` steps. -/
theorem consensusCost_le [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) {A : Finset α} (hA : A ⊆ 𝒯.taxa) :
    consensusCost 𝒯 i A ≤ 5 * 𝒯.size ^ 2 * 𝒯.taxa.card := by
  set n := 𝒯.size
  set m := 𝒯.taxa.card
  have hnsq : n ≤ n ^ 2 := nat_le_sq n
  have hnm : n * m ≤ n ^ 2 * m := Nat.mul_le_mul_right m hnsq
  have hwt : consensusWeightCost 𝒯 i ≤ 2 * (n ^ 2 * m) := by
    unfold consensusWeightCost
    have h1 := list_map_sum_le_length_mul (l := 𝒯.sourceIndices i)
      (f := fun j => (𝒯.trees[j]).leaves.card + (𝒯.target i).leaves.card) (B := 2 * m)
      fun j _ => by
        have hj := card_leaves_le_taxa 𝒯 j
        have hi := card_leaves_le_taxa 𝒯 i
        change (𝒯.trees[j]).leaves.card + (𝒯.trees[i]).leaves.card ≤ 2 * m
        omega
    rw [length_sourceIndices_eq 𝒯 i] at h1
    calc
      ((𝒯.sourceIndices i).map fun j =>
          (𝒯.trees[j]).leaves.card + (𝒯.target i).leaves.card).sum
        ≤ (n - 1) * (2 * m) := h1
      _ ≤ n * (2 * m) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2 * (n * m) := by ring
      _ ≤ 2 * (n ^ 2 * m) := Nat.mul_le_mul_left 2 hnm
  have hsp : consensusSplitCount 𝒯 i A ≤ n * m := by
    have h1 := consensusSplitCount_le 𝒯 i A
    have h2 : (n - 1) * (m - 1) ≤ n * m := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    exact le_trans h1 h2
  have hfreq : consensusFreqCost 𝒯 i A ≤ n ^ 2 * m := by
    unfold consensusFreqCost
    have hlen : (contributingIndices 𝒯 i A).length ≤ n :=
      le_trans (length_contributingIndices_le 𝒯 i A) (Nat.sub_le _ _)
    calc
      consensusSplitCount 𝒯 i A * (contributingIndices 𝒯 i A).length
        ≤ (n * m) * n := Nat.mul_le_mul hsp hlen
      _ = n ^ 2 * m := by ring
  have hbl : consensusBranchLenCost 𝒯 i A ≤ n ^ 2 * m := by
    unfold consensusBranchLenCost
    have hAcard : A.card - 1 ≤ m := le_trans (Nat.sub_le _ _) (Finset.card_le_card hA)
    have hlen : (contributingIndices 𝒯 i A).length ≤ n :=
      le_trans (length_contributingIndices_le 𝒯 i A) (Nat.sub_le _ _)
    calc
      (A.card - 1) * (contributingIndices 𝒯 i A).length ≤ m * n := Nat.mul_le_mul hAcard hlen
      _ = n * m := by ring
      _ ≤ n ^ 2 * m := hnm
  unfold consensusCost
  have hgoal : 5 * n ^ 2 * m = 5 * (n ^ 2 * m) := by ring
  omega

/-- **Lemma 2** (`lemma:const_cons`, `submission.tex:349-364`): universal explicit `O(n^2 * m)`
bound for weighted majority-rule consensus construction. -/
theorem lemma_consensus_complexity :
    ∃ C : ℕ, ∀ (α : Type*) [LinearOrder α] (𝒯 : OverlappingTreeSet α)
      (i : Fin 𝒯.trees.length) (A : Finset α),
      A ⊆ 𝒯.taxa → consensusCost 𝒯 i A ≤ C * (𝒯.size ^ 2 * 𝒯.taxa.card) := by
  refine ⟨5, fun α _ 𝒯 i A hA => ?_⟩
  simpa [mul_assoc] using consensusCost_le 𝒯 i hA

/-- Worst-case consensus construction cost on `(n, m)` is bounded by `5 * n^2 * m`. -/
theorem consensusWorstCase_le (n m : ℕ) :
    consensusWorstCase n m ≤ 5 * (n ^ 2 * m) := by
  refine nat_sSup_le_of_forall fun c hc => ?_
  rcases hc with ⟨𝒯, i, A, hn, hm, hA, rfl⟩
  have h := consensusCost_le 𝒯 i hA
  rw [hn, hm] at h
  simpa [mul_assoc] using h

/-- Every concrete instance on `Fin m` is bounded above by `consensusWorstCase`. -/
theorem consensusCost_le_worstCase {n m : ℕ} (𝒯 : OverlappingTreeSet (Fin m))
    (i : Fin 𝒯.trees.length) {A : Finset (Fin m)} (hn : 𝒯.size = n) (hm : 𝒯.taxa.card = m)
    (hA : A ⊆ 𝒯.taxa) : consensusCost 𝒯 i A ≤ consensusWorstCase n m := by
  refine le_csSup ⟨5 * (n ^ 2 * m), ?_⟩ ⟨𝒯, i, A, hn, hm, hA, rfl⟩
  intro c hc
  rcases hc with ⟨𝒯', i', A', hn', hm', hA', rfl⟩
  have h := consensusCost_le 𝒯' i' hA'
  rw [hn', hm'] at h
  simpa [mul_assoc] using h

/-- Asymptotic `IsBigO` form of **Lemma 2** (`lemma:const_cons`):
`consensusWorstCase (n, m) = O(n^2 * m)` along `Filter.atTop` on `ℕ × ℕ`. -/
theorem consensusWorstCase_isBigO :
    (fun p : ℕ × ℕ => (consensusWorstCase p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) ^ 2 * (p.2 : ℝ)) := by
  have h := isBigO_nat_of_bound (f := fun p : ℕ × ℕ => consensusWorstCase p.1 p.2)
    (g := fun p : ℕ × ℕ => p.1 ^ 2 * p.2) 5 consensusWorstCase_le
  simpa [Nat.cast_mul, Nat.cast_pow] using h

end Lemma2

/-! ### Theorem 2: Overall Polynomial Complexity (`theorem:alg_comp`) -/

section Theorem2

variable {α : Type*}

/-- Cost of evaluating the quadratic insertion objective across all original edges of `T_i` and all
common leaves `CL(T_i, 𝒯^{S*})` for one consensus subtree (`submission.tex:374-376`). -/
@[expose] def insertionEvalCost [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) (A : Finset α) : ℕ :=
  (𝒯.target i).edgeCount *
    (commonLeavesWith (𝒯.target i) ((contributingIndices 𝒯 i A).map fun j => 𝒯.trees[j])).card

/-- Total step cost to complete a single target tree `T_i`: MCS selection plus consensus
construction and insertion evaluation for each extracted MCS (`submission.tex:370-376`). -/
@[expose] noncomputable def targetCompletionCost [LinearOrder α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) : ℕ :=
  mcsSelectionCost 𝒯 i +
    ((selectMCSSequence 𝒯 i).map fun A => consensusCost 𝒯 i A + insertionEvalCost 𝒯 i A).sum

/-- Total step cost to complete all `n` target trees in `𝒯` (`submission.tex:367-379`). -/
@[expose] noncomputable def overallCompletionCost [LinearOrder α] (𝒯 : OverlappingTreeSet α) : ℕ :=
  ((List.finRange 𝒯.trees.length).map fun i => targetCompletionCost 𝒯 i).sum

/-- Worst-case overall completion step cost over all overlapping tree sets on `m` taxa with `n`
trees. -/
@[expose] noncomputable def overallWorstCase (n m : ℕ) : ℕ :=
  sSup { c : ℕ | ∃ (𝒯 : OverlappingTreeSet (Fin m)),
    𝒯.size = n ∧ 𝒯.taxa.card = m ∧ c = overallCompletionCost 𝒯 }

/-- Evaluating all candidate insertion positions for one consensus subtree takes at most `2 * m^2`
steps (`submission.tex:374`). -/
theorem insertionEvalCost_le [DecidableEq α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) (A : Finset α) :
    insertionEvalCost 𝒯 i A ≤ 2 * 𝒯.taxa.card ^ 2 := by
  unfold insertionEvalCost
  have hedges : (𝒯.target i).edgeCount ≤ 2 * 𝒯.taxa.card :=
    le_trans (edgeCount_le_taxa 𝒯 i) (Nat.sub_le _ _)
  have hcl_sub : commonLeavesWith (𝒯.target i)
      ((contributingIndices 𝒯 i A).map fun j => 𝒯.trees[j]) ⊆ 𝒯.taxa := by
    intro a ha
    exact leaves_subset_taxa 𝒯 i (mem_commonLeavesWith_iff.mp ha).1
  have hcl : (commonLeavesWith (𝒯.target i)
      ((contributingIndices 𝒯 i A).map fun j => 𝒯.trees[j])).card ≤ 𝒯.taxa.card :=
    Finset.card_le_card hcl_sub
  calc
    (𝒯.target i).edgeCount *
        (commonLeavesWith (𝒯.target i)
          ((contributingIndices 𝒯 i A).map fun j => 𝒯.trees[j])).card
      ≤ (2 * 𝒯.taxa.card) * 𝒯.taxa.card := Nat.mul_le_mul hedges hcl
    _ = 2 * 𝒯.taxa.card ^ 2 := by ring

/-- Total step cost for completing a single target tree `T_i` is at most
`33 * n^2 * m^2 + 2 * m^3`. -/
theorem targetCompletionCost_le [LinearOrder α] (𝒯 : OverlappingTreeSet α)
    (i : Fin 𝒯.trees.length) :
    targetCompletionCost 𝒯 i ≤ 33 * 𝒯.size ^ 2 * 𝒯.taxa.card ^ 2 + 2 * 𝒯.taxa.card ^ 3 := by
  set n := 𝒯.size
  set m := 𝒯.taxa.card
  have hmcs : mcsSelectionCost 𝒯 i ≤ 28 * n ^ 2 * m ^ 2 := by
    have h1 := mcsSelectionCost_le 𝒯 i
    have h2 : n * m ^ 2 ≤ n ^ 2 * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) (nat_le_sq n)
    calc
      mcsSelectionCost 𝒯 i ≤ 28 * n * m ^ 2 := h1
      _ = 28 * (n * m ^ 2) := by ring
      _ ≤ 28 * (n ^ 2 * m ^ 2) := Nat.mul_le_mul_left 28 h2
      _ = 28 * n ^ 2 * m ^ 2 := by ring
  have hloop :
      ((selectMCSSequence 𝒯 i).map fun A => consensusCost 𝒯 i A + insertionEvalCost 𝒯 i A).sum ≤
        5 * n ^ 2 * m ^ 2 + 2 * m ^ 3 := by
    have h1 := list_map_sum_le_length_mul (l := selectMCSSequence 𝒯 i)
      (f := fun A => consensusCost 𝒯 i A + insertionEvalCost 𝒯 i A)
      (B := 5 * n ^ 2 * m + 2 * m ^ 2) fun A hA => by
        have hAsub : A ⊆ 𝒯.taxa :=
          Finset.Subset.trans (selectMCSSequence_nonempty_mem 𝒯 i hA).2.1 Finset.sdiff_subset
        exact Nat.add_le_add (consensusCost_le 𝒯 i hAsub) (insertionEvalCost_le 𝒯 i A)
    have hlen : (selectMCSSequence 𝒯 i).length ≤ m := length_selectMCSSequence_le_taxa 𝒯 i
    calc
      ((selectMCSSequence 𝒯 i).map fun A => consensusCost 𝒯 i A + insertionEvalCost 𝒯 i A).sum
        ≤ (selectMCSSequence 𝒯 i).length * (5 * n ^ 2 * m + 2 * m ^ 2) := h1
      _ ≤ m * (5 * n ^ 2 * m + 2 * m ^ 2) := Nat.mul_le_mul_right _ hlen
      _ = 5 * n ^ 2 * m ^ 2 + 2 * m ^ 3 := by ring
  unfold targetCompletionCost
  have hsum : 28 * n ^ 2 * m ^ 2 + (5 * n ^ 2 * m ^ 2 + 2 * m ^ 3) =
      33 * n ^ 2 * m ^ 2 + 2 * m ^ 3 := by ring
  omega

/-- Overall step cost to complete all `n` target trees in `𝒯` is at most
`33 * (n^3 * m^2 + n * m^3)`. -/
theorem overallCompletionCost_le [LinearOrder α] (𝒯 : OverlappingTreeSet α) :
    overallCompletionCost 𝒯 ≤
      33 * (𝒯.size ^ 3 * 𝒯.taxa.card ^ 2 + 𝒯.size * 𝒯.taxa.card ^ 3) := by
  set n := 𝒯.size
  set m := 𝒯.taxa.card
  unfold overallCompletionCost
  have h1 := list_map_sum_le_length_mul (l := List.finRange 𝒯.trees.length)
    (f := fun i => targetCompletionCost 𝒯 i) (B := 33 * n ^ 2 * m ^ 2 + 2 * m ^ 3)
    fun i _ => targetCompletionCost_le 𝒯 i
  rw [List.length_finRange] at h1
  change ((List.finRange 𝒯.trees.length).map fun i => targetCompletionCost 𝒯 i).sum ≤
    33 * (n ^ 3 * m ^ 2 + n * m ^ 3)
  have h2 : n * (33 * n ^ 2 * m ^ 2 + 2 * m ^ 3) ≤ 33 * (n ^ 3 * m ^ 2 + n * m ^ 3) := by
    have hmul : n * (33 * n ^ 2 * m ^ 2 + 2 * m ^ 3) =
        33 * n ^ 3 * m ^ 2 + 2 * (n * m ^ 3) := by ring
    have hrhs : 33 * (n ^ 3 * m ^ 2 + n * m ^ 3) =
        33 * n ^ 3 * m ^ 2 + 33 * (n * m ^ 3) := by ring
    omega
  exact le_trans h1 h2

/-- **Theorem 2** (`theorem:alg_comp`, `submission.tex:366-379`): universal explicit
`O(n^3 * m^2 + n * m^3)` worst-case polynomial bound to complete all `n` target trees. -/
theorem theorem_overall_complexity :
    ∃ C : ℕ, ∀ (α : Type*) [LinearOrder α] (𝒯 : OverlappingTreeSet α),
      overallCompletionCost 𝒯 ≤
        C * (𝒯.size ^ 3 * 𝒯.taxa.card ^ 2 + 𝒯.size * 𝒯.taxa.card ^ 3) :=
  ⟨33, fun _ _ 𝒯 => overallCompletionCost_le 𝒯⟩

/-- Worst-case overall completion cost on `(n, m)` is bounded by `33 * (n^3 * m^2 + n * m^3)`. -/
theorem overallWorstCase_le (n m : ℕ) :
    overallWorstCase n m ≤ 33 * (n ^ 3 * m ^ 2 + n * m ^ 3) := by
  refine nat_sSup_le_of_forall fun c hc => ?_
  rcases hc with ⟨𝒯, hn, hm, rfl⟩
  have h := overallCompletionCost_le 𝒯
  rw [hn, hm] at h
  exact h

/-- Every concrete instance on `Fin m` is bounded above by `overallWorstCase`. -/
theorem overallCompletionCost_le_worstCase {n m : ℕ} (𝒯 : OverlappingTreeSet (Fin m))
    (hn : 𝒯.size = n) (hm : 𝒯.taxa.card = m) :
    overallCompletionCost 𝒯 ≤ overallWorstCase n m := by
  refine le_csSup ⟨33 * (n ^ 3 * m ^ 2 + n * m ^ 3), ?_⟩ ⟨𝒯, hn, hm, rfl⟩
  intro c hc
  rcases hc with ⟨𝒯', hn', hm', rfl⟩
  have h := overallCompletionCost_le 𝒯'
  rw [hn', hm'] at h
  exact h

/-- Asymptotic `IsBigO` form of **Theorem 2** (`theorem:alg_comp`):
`overallWorstCase (n, m) = O(n^3 * m^2 + n * m^3)` along `Filter.atTop` on `ℕ × ℕ`. -/
theorem overallWorstCase_isBigO :
    (fun p : ℕ × ℕ => (overallWorstCase p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) ^ 3 * (p.2 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) ^ 3) := by
  have h := isBigO_nat_of_bound (f := fun p : ℕ × ℕ => overallWorstCase p.1 p.2)
    (g := fun p : ℕ × ℕ => p.1 ^ 3 * p.2 ^ 2 + p.1 * p.2 ^ 3) 33 overallWorstCase_le
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h

end Theorem2

/-! ### Non-Vacuity Witness -/

section NonVacuity

private def witnessTree1 : PhyloTree (Fin 3) :=
  .node [(1, .leaf 0), (1, .leaf 1)]

private def witnessTree2 : PhyloTree (Fin 3) :=
  .node [(1, .leaf 0), (1, .node [(1, .leaf 1), (1, .leaf 2)])]

private def witnessTreeSet : OverlappingTreeSet (Fin 3) where
  trees := [witnessTree1, witnessTree2]
  nonempty := by simp
  all_binary := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · rw [witnessTree1, PhyloTree.isBinary_node_iff]
      refine ⟨rfl, fun p hp => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact PhyloTree.isBinary_leaf _
    · rw [witnessTree2, PhyloTree.isBinary_node_iff]
      refine ⟨rfl, fun p hp => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact PhyloTree.isBinary_leaf _
      · rw [PhyloTree.isBinary_node_iff]
        refine ⟨rfl, fun q hq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact PhyloTree.isBinary_leaf _
  all_unique := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · change ([0, 1] : List (Fin 3)).Nodup; decide
    · change ([0, 1, 2] : List (Fin 3)).Nodup; decide
  all_pos := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · rw [witnessTree1, PhyloTree.hasPosBranches_node_iff]
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by norm_num, PhyloTree.hasPosBranches_leaf _⟩
    · rw [witnessTree2, PhyloTree.hasPosBranches_node_iff]
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by norm_num, PhyloTree.hasPosBranches_leaf _⟩
      · refine ⟨by norm_num, ?_⟩
        rw [PhyloTree.hasPosBranches_node_iff]
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact ⟨by norm_num, PhyloTree.hasPosBranches_leaf _⟩
  commonLeaves_ge_two := by
    have h : commonLeaves [witnessTree1, witnessTree2] = ({0, 1} : Finset (Fin 3)) := by decide
    rw [h]
    decide

/-- Non-vacuity of the complexity model and worst-case functions: a concrete non-degenerate
overlapping tree set of `2` rooted binary trees on `3` taxa yields strictly positive MCS selection,
consensus construction, and overall completion costs. -/
theorem complexity_nonvacuous :
    0 < mcsSelectionWorstCase 2 3 ∧
    0 < consensusWorstCase 2 3 ∧
    0 < overallWorstCase 2 3 := by
  let i₀ : Fin witnessTreeSet.trees.length := ⟨0, by decide⟩
  let i₁ : Fin witnessTreeSet.trees.length := ⟨1, by decide⟩
  have hn : witnessTreeSet.size = 2 := rfl
  have hm : witnessTreeSet.taxa.card = 3 := by decide
  have hmem_src : i₁ ∈ witnessTreeSet.sourceIndices i₀ :=
    mem_sourceIndices_iff.mpr (by decide)
  have hnode : 0 < (witnessTreeSet.trees[i₁]).nodeCount := PhyloTree.one_le_nodeCount _
  have hex_pos : 0 < mcsExtractCost witnessTreeSet i₀ := by
    unfold mcsExtractCost
    have hle : (witnessTreeSet.trees[i₁]).nodeCount ≤
        ((witnessTreeSet.sourceIndices i₀).map fun j => (witnessTreeSet.trees[j]).nodeCount).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨i₁, hmem_src, rfl⟩)
    omega
  have hseq_ne : selectMCSSequence witnessTreeSet i₀ ≠ [] := by
    intro hnil
    have hcov := selectMCSSequence_biUnion witnessTreeSet i₀
    rw [hnil] at hcov
    have h2 : (2 : Fin 3) ∈ witnessTreeSet.missingTaxa i₀ := by decide
    rw [← hcov] at h2
    simp at h2
  have hseq_pos : 0 < (selectMCSSequence witnessTreeSet i₀).length :=
    List.length_pos_iff_ne_nil.mpr hseq_ne
  have hmcs_pos : 0 < mcsSelectionCost witnessTreeSet i₀ := by
    unfold mcsSelectionCost mcsFilterGroupCost
    have : 1 ≤ (selectMCSSequence witnessTreeSet i₀).length := hseq_pos
    have : 1 ≤ mcsExtractCost witnessTreeSet i₀ := hex_pos
    nlinarith
  have hcons_pos : 0 < consensusCost witnessTreeSet i₀ ({2} : Finset (Fin 3)) := by
    have hwt : 0 < consensusWeightCost witnessTreeSet i₀ := by
      unfold consensusWeightCost
      have hle : (witnessTreeSet.trees[i₁]).leaves.card + (witnessTreeSet.target i₀).leaves.card ≤
          ((witnessTreeSet.sourceIndices i₀).map fun j =>
            (witnessTreeSet.trees[j]).leaves.card + (witnessTreeSet.target i₀).leaves.card).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨i₁, hmem_src, rfl⟩)
      have hcard : 0 < (witnessTreeSet.target i₀).leaves.card := by decide
      omega
    unfold consensusCost
    omega
  have hov_pos : 0 < overallCompletionCost witnessTreeSet := by
    unfold overallCompletionCost
    have hle : targetCompletionCost witnessTreeSet i₀ ≤
        ((List.finRange witnessTreeSet.trees.length).map fun i =>
          targetCompletionCost witnessTreeSet i).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩)
    have htgt : mcsSelectionCost witnessTreeSet i₀ ≤ targetCompletionCost witnessTreeSet i₀ :=
      Nat.le_add_right _ _
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hmcs_pos (mcsSelectionCost_le_worstCase witnessTreeSet i₀ hn hm)
  · exact lt_of_lt_of_le hcons_pos
      (consensusCost_le_worstCase witnessTreeSet i₀ hn hm (by decide))
  · exact lt_of_lt_of_le hov_pos (overallCompletionCost_le_worstCase witnessTreeSet hn hm)

end NonVacuity

end Papers.arxiv_2604_23984
