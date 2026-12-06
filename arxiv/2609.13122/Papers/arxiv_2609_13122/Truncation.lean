module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Hisatsuga, Griffin Johnston, Rafael
   Miyazaki, "A base-$8$ upper bound for planar peeling sequences", arXiv:2609.13122,
   https://arxiv.org/abs/2609.13122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13122.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# One-Sided Truncation Structure and Block Peeling Decompositions

Proves the base-case truncation peeling bounds for $n \le 3$, the left-to-right block
concatenation of `flatOrderedList n` for $n \ge 4$, the three-block structure of small one-sided
truncations ($a < n_1$ and $a < n_3$), Property `(P2)` and the two-block Dumitrescu–Tóth
partition bounds for large one-sided truncations ($a \ge n_1$ and $a \ge n_3$), and the
simplified peeling sequence word $\tilde{\pi}$ over `Fin 3`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_13122.peelingNumber_leftTrunc_le_six_of_le_three`,
  `Papers.arxiv_2609_13122.peelingNumber_rightTrunc_le_six_of_le_three`,
  `Papers.arxiv_2609_13122.truncPeelingMax_le_six_of_le_three`.
* `Papers.arxiv_2609_13122.sortByCoord0_blockSet_zero`,
  `Papers.arxiv_2609_13122.sortByCoord0_blockSet_one`,
  `Papers.arxiv_2609_13122.sortByCoord0_blockSet_two`,
  `Papers.arxiv_2609_13122.flatOrderedList_of_four_le`.
* `Papers.arxiv_2609_13122.leftTrunc_eq_biUnion_of_lt`,
  `Papers.arxiv_2609_13122.leftTrunc_eq_biUnion_rightTrunc_of_lt`,
  `Papers.arxiv_2609_13122.rightTrunc_eq_biUnion_of_lt`,
  `Papers.arxiv_2609_13122.rightTrunc_eq_biUnion_rightTrunc_of_lt`.
* `Papers.arxiv_2609_13122.leftTrunc_large_decomposition`,
  `Papers.arxiv_2609_13122.peelingNumber_leftTrunc_le_of_ge`,
  `Papers.arxiv_2609_13122.rightTrunc_large_decomposition`,
  `Papers.arxiv_2609_13122.peelingNumber_rightTrunc_le_of_ge`.
* `Papers.arxiv_2609_13122.blockIndexOf`, `Papers.arxiv_2609_13122.simplifiedWord`.

## Source correspondence

Corresponds to `PeelingBase8UpperBound.tex`
(`\label{sec:construction}`, `arXiv:2609.13122`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13122

local notation "Pt" => EuclideanSpace ℝ (Fin 2)

open PaperLib

/-! ### 1. Base-case peeling bounds (`n ≤ 3`) -/

private lemma factorial_le_six_of_le_three {k : ℕ} (hk : k ≤ 3) : Nat.factorial k ≤ 6 := by
  interval_cases k <;> decide

/-- For `n ≤ 3`, every left truncation `leftTrunc n a` has peeling number at most `6`. -/
theorem peelingNumber_leftTrunc_le_six_of_le_three {n : ℕ} (hn : n ≤ 3) (a : ℕ) :
    Convex.peelingNumber (leftTrunc n a) ≤ 6 :=
  (Convex.peelingNumber_le_factorial (leftTrunc n a)).trans
    (by rw [card_leftTrunc]; exact factorial_le_six_of_le_three (by omega))

/-- For `n ≤ 3`, every right truncation `rightTrunc n a` has peeling number at most `6`. -/
theorem peelingNumber_rightTrunc_le_six_of_le_three {n : ℕ} (hn : n ≤ 3) (a : ℕ) :
    Convex.peelingNumber (rightTrunc n a) ≤ 6 :=
  (Convex.peelingNumber_le_factorial (rightTrunc n a)).trans
    (by rw [card_rightTrunc]; exact factorial_le_six_of_le_three (by omega))

/-- For `n ≤ 3`, the maximum one-sided truncation peeling number `truncPeelingMax n a` is at
most `6`. -/
theorem truncPeelingMax_le_six_of_le_three {n : ℕ} (hn : n ≤ 3) (a : ℕ) :
    truncPeelingMax n a ≤ 6 := by
  rw [truncPeelingMax_def]
  exact max_le (peelingNumber_leftTrunc_le_six_of_le_three hn a)
    (peelingNumber_rightTrunc_le_six_of_le_three hn a)

/-! ### 2. Left-to-right block concatenation of `flatOrderedList n` (`4 ≤ n`) -/

private lemma pairwise_and_mem {α : Type*} {R : α → α → Prop} {P : α → Prop} {l : List α}
    (hl : l.Pairwise R) (hP : ∀ x ∈ l, P x) :
    l.Pairwise (fun a b ↦ P a ∧ P b ∧ R a b) := by
  induction hl with
  | nil => exact List.Pairwise.nil
  | @cons a l ha _ ih =>
    exact List.Pairwise.cons
      (fun b hb ↦ ⟨hP a (by simp), hP b (by simp [hb]), ha b hb⟩)
      (ih fun x hx ↦ hP x (by simp [hx]))

private lemma pairwise_mem_coord0_lt_flatOrderedList (m : ℕ) :
    (flatOrderedList m).Pairwise (fun p q ↦ p ∈ flatSet m ∧ q ∈ flatSet m ∧ p 0 < q 0) :=
  pairwise_and_mem (pairwise_coord0_lt_flatOrderedList m) fun _ hp ↦
    mem_flatOrderedList_iff.mp hp

/-- Left-to-right ordering of `blockSet n 0` reverses `flatOrderedList (blockSize n 0)` under
`blockAffineEquiv n 0`. -/
theorem sortByCoord0_blockSet_zero (n : ℕ) :
    sortByCoord0 (blockSet n 0) =
      ((flatOrderedList (blockSize n 0)).reverse).map (blockAffineEquiv n 0) := by
  symm
  refine eq_sortByCoord0_of_pairwise_coord0_lt ?_ ?_ ?_
  · exact (List.nodup_reverse.mpr (flatOrderedList_nodup _)).map (blockAffineEquiv n 0).injective
  · intro x
    simp [mem_blockSet_iff]
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (pairwise_mem_coord0_lt_flatOrderedList (blockSize n 0)).imp fun ⟨hp, hq, hlt⟩ ↦
      blockAffineEquiv_coord0_lt_zero hp hq hlt

/-- Left-to-right ordering of `blockSet n 1` reverses `flatOrderedList (blockSize n 1)` under
`blockAffineEquiv n 1`. -/
theorem sortByCoord0_blockSet_one (n : ℕ) :
    sortByCoord0 (blockSet n 1) =
      ((flatOrderedList (blockSize n 1)).reverse).map (blockAffineEquiv n 1) := by
  symm
  refine eq_sortByCoord0_of_pairwise_coord0_lt ?_ ?_ ?_
  · exact (List.nodup_reverse.mpr (flatOrderedList_nodup _)).map (blockAffineEquiv n 1).injective
  · intro x
    simp [mem_blockSet_iff]
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (pairwise_mem_coord0_lt_flatOrderedList (blockSize n 1)).imp fun ⟨hp, hq, hlt⟩ ↦
      blockAffineEquiv_coord0_lt_one hp hq hlt

/-- Left-to-right ordering of `blockSet n 2` preserves `flatOrderedList (blockSize n 2)` under
`blockAffineEquiv n 2`. -/
theorem sortByCoord0_blockSet_two (n : ℕ) :
    sortByCoord0 (blockSet n 2) =
      (flatOrderedList (blockSize n 2)).map (blockAffineEquiv n 2) := by
  symm
  refine eq_sortByCoord0_of_pairwise_coord0_lt ?_ ?_ ?_
  · exact (flatOrderedList_nodup _).map (blockAffineEquiv n 2).injective
  · intro x
    simp [mem_blockSet_iff]
  · rw [List.pairwise_map]
    exact (pairwise_mem_coord0_lt_flatOrderedList (blockSize n 2)).imp fun ⟨hp, hq, hlt⟩ ↦
      blockAffineEquiv_coord0_lt_two hp hq hlt

private lemma biUnion_fin_three (f : Fin 3 → Finset Pt) :
    Finset.univ.biUnion f = f 0 ∪ f 1 ∪ f 2 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all,
    fun h ↦ h.elim (fun h01 ↦ h01.elim (⟨0, ·⟩) (⟨1, ·⟩)) (⟨2, ·⟩)⟩

/-- For `4 ≤ n`, `flatOrderedList n` is the left-to-right concatenation of the ordered lists of
`blockSet n 0`, `blockSet n 1`, and `blockSet n 2`. -/
theorem flatOrderedList_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    flatOrderedList n = sortByCoord0 (blockSet n 0) ++ sortByCoord0 (blockSet n 1) ++
      sortByCoord0 (blockSet n 2) := by
  symm
  have hpw : ∀ i : Fin 3, (sortByCoord0 (blockSet n i)).Pairwise (fun p q ↦ p 0 < q 0) :=
    fun i ↦ pairwise_coord0_lt_sortByCoord0 (injOn_coord0_blockSet n i)
  have hlt : ∀ {i j : Fin 3}, i < j →
      ∀ p ∈ sortByCoord0 (blockSet n i), ∀ q ∈ sortByCoord0 (blockSet n j), p 0 < q 0 :=
    fun hij _ hp _ hq ↦
      x_lt_of_mem_blockSet hij (mem_sortByCoord0_iff.mp hp) (mem_sortByCoord0_iff.mp hq)
  have hne : ∀ {i j : Fin 3}, i < j →
      ∀ p ∈ sortByCoord0 (blockSet n i), ∀ q ∈ sortByCoord0 (blockSet n j), p ≠ q :=
    fun hij p hp q hq heq ↦ (lt_irrefl (p 0)) (heq ▸ hlt hij p hp q hq)
  refine eq_flatOrderedList_of_pairwise_coord0_lt ?_ ?_ ?_
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨sortByCoord0_nodup _, sortByCoord0_nodup _, hne (by decide)⟩, sortByCoord0_nodup _,
      ?_⟩
    intro p hp q hq
    rcases List.mem_append.mp hp with hp0 | hp1
    · exact hne (by decide) p hp0 q hq
    · exact hne (by decide) p hp1 q hq
  · intro x
    rw [flatSet_of_four_le hn, biUnion_fin_three]
    simp only [List.mem_append, mem_sortByCoord0_iff, Finset.mem_union]
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hpw 0, hpw 1, fun p hp q hq ↦ hlt (by decide) p hp q hq⟩, hpw 2, ?_⟩
    intro p hp q hq
    rcases List.mem_append.mp hp with hp0 | hp1
    · exact hlt (by decide) p hp0 q hq
    · exact hlt (by decide) p hp1 q hq

private lemma flatOrderedList_reverse_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (flatOrderedList n).reverse =
      ((flatOrderedList (blockSize n 2)).reverse).map (blockAffineEquiv n 2) ++
        (flatOrderedList (blockSize n 1)).map (blockAffineEquiv n 1) ++
        (flatOrderedList (blockSize n 0)).map (blockAffineEquiv n 0) := by
  rw [flatOrderedList_of_four_le hn, sortByCoord0_blockSet_zero, sortByCoord0_blockSet_one,
    sortByCoord0_blockSet_two]
  simp only [List.reverse_append, List.map_reverse, List.reverse_reverse, List.append_assoc]

/-! ### 3. Small-truncation block identities (`a < n_1` and `a < n_3`) -/

private lemma drop_three_append_of_lt {α : Type*} (A₀ A₁ A₂ : List α) {a : ℕ}
    (ha : a < A₀.length) : (A₀ ++ A₁ ++ A₂).drop a = A₀.drop a ++ A₁ ++ A₂ := by
  have h0 : a ≤ A₀.length := ha.le
  have h01 : a ≤ (A₀ ++ A₁).length := by rw [List.length_append]; omega
  rw [List.drop_append_of_le_length h01, List.drop_append_of_le_length h0]

private lemma drop_three_append_of_le {α : Type*} (A₀ A₁ A₂ : List α) {a : ℕ}
    (ha : A₀.length ≤ a) :
    let x := min A₁.length (a - A₀.length)
    let y := a - A₀.length - x
    (A₀ ++ A₁ ++ A₂).drop a = A₁.drop x ++ A₂.drop y := by
  dsimp only
  rcases le_or_gt (a - A₀.length) A₁.length with hle | hgt
  · have h01 : a ≤ (A₀ ++ A₁).length := by rw [List.length_append]; omega
    rw [min_eq_right hle, Nat.sub_self, List.drop_zero, List.drop_append_of_le_length h01,
      List.drop_append, List.drop_eq_nil_of_le ha, List.nil_append]
  · have h01 : (A₀ ++ A₁).length ≤ a := by rw [List.length_append]; omega
    have hx : min A₁.length (a - A₀.length) = A₁.length := min_eq_left hgt.le
    have hy : a - A₀.length - A₁.length = a - (A₀ ++ A₁).length := by
      rw [List.length_append]; omega
    rw [hx, hy, List.drop_eq_nil_of_le (le_refl A₁.length), List.nil_append, List.drop_append,
      List.drop_eq_nil_of_le h01, List.nil_append]

private lemma toFinset_map_affineEquiv [DecidableEq Pt] (T : Pt ≃ᵃ[ℝ] Pt) (l : List Pt) :
    (l.map T).toFinset = l.toFinset.map T.toEquiv.toEmbedding := by
  ext q
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
  rfl

private lemma toFinset_drop_reverse_map_blockAffineEquiv [DecidableEq Pt]
    (n : ℕ) (i : Fin 3) (k : ℕ) :
    ((((flatOrderedList (blockSize n i)).reverse).map (blockAffineEquiv n i)).drop k).toFinset =
      (rightTrunc (blockSize n i) k).map (blockAffineEquiv n i).toEquiv.toEmbedding := by
  rw [← List.map_drop, toFinset_map_affineEquiv]
  congr 1
  ext p
  rw [rightTrunc_def]
  simp only [List.mem_toFinset]

private lemma toFinset_drop_map_blockAffineEquiv [DecidableEq Pt] (n : ℕ) (i : Fin 3) (k : ℕ) :
    (((flatOrderedList (blockSize n i)).map (blockAffineEquiv n i)).drop k).toFinset =
      (leftTrunc (blockSize n i) k).map (blockAffineEquiv n i).toEquiv.toEmbedding := by
  rw [← List.map_drop, toFinset_map_affineEquiv]
  congr 1
  ext p
  rw [leftTrunc_def]
  simp only [List.mem_toFinset]

/-- When `4 ≤ n` and `a < blockSize n 0`, `leftTrunc n a` consists of the affine image of
`rightTrunc (blockSize n 0) a` in block `0` together with untouched blocks `1` and `2`. -/
theorem leftTrunc_eq_biUnion_of_lt {n a : ℕ} (hn : 4 ≤ n) (ha : a < blockSize n 0) :
    leftTrunc n a =
      (rightTrunc (blockSize n 0) a).map (blockAffineEquiv n 0).toEquiv.toEmbedding ∪
        blockSet n 1 ∪ blockSet n 2 := by
  classical
  have hlen : a < (sortByCoord0 (blockSet n 0)).length := by
    rwa [length_sortByCoord0, card_blockSet]
  rw [leftTrunc_def, flatOrderedList_of_four_le hn, drop_three_append_of_lt _ _ _ hlen,
    List.toFinset_append, List.toFinset_append, toFinset_sortByCoord0, toFinset_sortByCoord0,
    sortByCoord0_blockSet_zero, toFinset_drop_reverse_map_blockAffineEquiv]

/-- Indexed `biUnion` form of `leftTrunc n a` for `4 ≤ n` and `a < blockSize n 0`, expressing
each block `i` as the image of `rightTrunc (blockSize n i) (![a, 0, 0] i)`. -/
theorem leftTrunc_eq_biUnion_rightTrunc_of_lt {n a : ℕ} (hn : 4 ≤ n) (ha : a < blockSize n 0) :
    leftTrunc n a = Finset.univ.biUnion fun i : Fin 3 ↦
      (rightTrunc (blockSize n i) (![a, 0, 0] i)).map
        (blockAffineEquiv n i).toEquiv.toEmbedding := by
  rw [leftTrunc_eq_biUnion_of_lt hn ha, biUnion_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, rightTrunc_zero, ← blockSet_def]

/-- When `4 ≤ n` and `a < blockSize n 2`, `rightTrunc n a` consists of untouched blocks `0` and
`1` together with the affine image of `rightTrunc (blockSize n 2) a` in block `2`. -/
theorem rightTrunc_eq_biUnion_of_lt {n a : ℕ} (hn : 4 ≤ n) (ha : a < blockSize n 2) :
    rightTrunc n a =
      blockSet n 0 ∪ blockSet n 1 ∪
        (rightTrunc (blockSize n 2) a).map (blockAffineEquiv n 2).toEquiv.toEmbedding := by
  classical
  have hlen :
      a < (((flatOrderedList (blockSize n 2)).reverse).map (blockAffineEquiv n 2)).length :=
    by simpa using ha
  rw [rightTrunc_def, flatOrderedList_reverse_of_four_le hn, drop_three_append_of_lt _ _ _ hlen,
    List.toFinset_append, List.toFinset_append, toFinset_drop_reverse_map_blockAffineEquiv,
    toFinset_map_affineEquiv, toFinset_map_affineEquiv, toFinset_flatOrderedList,
    toFinset_flatOrderedList, ← blockSet_def, ← blockSet_def]
  ext p
  simp only [Finset.mem_union]
  tauto

/-- Indexed `biUnion` form of `rightTrunc n a` for `4 ≤ n` and `a < blockSize n 2`, expressing
each block `i` as the image of `rightTrunc (blockSize n i) (![0, 0, a] i)`. -/
theorem rightTrunc_eq_biUnion_rightTrunc_of_lt {n a : ℕ} (hn : 4 ≤ n) (ha : a < blockSize n 2) :
    rightTrunc n a = Finset.univ.biUnion fun i : Fin 3 ↦
      (rightTrunc (blockSize n i) (![0, 0, a] i)).map
        (blockAffineEquiv n i).toEquiv.toEmbedding := by
  rw [rightTrunc_eq_biUnion_of_lt hn ha, biUnion_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, rightTrunc_zero, ← blockSet_def]

/-! ### 4. Large-truncation block decompositions and partition peeling bounds -/

private lemma map_subset_blockSet_of_subset {n : ℕ} {i : Fin 3} {S : Finset Pt}
    (hS : S ⊆ flatSet (blockSize n i)) :
    S.map (blockAffineEquiv n i).toEquiv.toEmbedding ⊆ blockSet n i := by
  rw [blockSet_def]
  exact Finset.map_subset_map.mpr hS

private lemma inter_blockSet_eq_empty_of_subset {n : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {S : Finset Pt} (hS : S ⊆ blockSet n i) : S ∩ blockSet n j = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp ((pairwise_disjoint_blockSet n hij).mono_left hS)

private lemma union_inter_blockSet_left {n : ℕ} {i j : Fin 3} (hij : i ≠ j) {S T : Finset Pt}
    (hS : S ⊆ blockSet n i) (hT : T ⊆ blockSet n j) : (S ∪ T) ∩ blockSet n i = S := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS,
    inter_blockSet_eq_empty_of_subset hij.symm hT, Finset.union_empty]

private lemma union_inter_blockSet_right {n : ℕ} {i j : Fin 3} (hij : i ≠ j) {S T : Finset Pt}
    (hS : S ⊆ blockSet n i) (hT : T ⊆ blockSet n j) : (S ∪ T) ∩ blockSet n j = T := by
  rw [Finset.union_comm]
  exact union_inter_blockSet_left hij.symm hT hS

/-- Decomposition of `leftTrunc n a` for `4 ≤ n` and `blockSize n 0 ≤ a`: block `0` is completely
exhausted, blocks `1` and `2` intersect `leftTrunc n a` in affine copies of one-sided truncations
of sizes `x₂ = min (blockSize n 1) (a - blockSize n 0)` and `x₃ = a - blockSize n 0 - x₂`, and at
most one block is partially truncated. -/
theorem leftTrunc_large_decomposition {n a : ℕ} (hn : 4 ≤ n) (ha : blockSize n 0 ≤ a) :
    let x₂ := min (blockSize n 1) (a - blockSize n 0)
    let x₃ := a - blockSize n 0 - x₂
    leftTrunc n a ∩ blockSet n 0 = ∅ ∧
      leftTrunc n a ∩ blockSet n 1 =
        (rightTrunc (blockSize n 1) x₂).map (blockAffineEquiv n 1).toEquiv.toEmbedding ∧
      leftTrunc n a ∩ blockSet n 2 =
        (leftTrunc (blockSize n 2) x₃).map (blockAffineEquiv n 2).toEquiv.toEmbedding ∧
      (x₂ = 0 ∨ x₂ = blockSize n 1 ∨ x₃ = 0) ∧
      leftTrunc n a = (leftTrunc n a ∩ blockSet n 1) ∪ (leftTrunc n a ∩ blockSet n 2) := by
  classical
  dsimp only
  set x₂ := min (blockSize n 1) (a - blockSize n 0)
  set x₃ := a - blockSize n 0 - x₂
  set S₁ := (rightTrunc (blockSize n 1) x₂).map (blockAffineEquiv n 1).toEquiv.toEmbedding
  set S₂ := (leftTrunc (blockSize n 2) x₃).map (blockAffineEquiv n 2).toEquiv.toEmbedding
  have hlen0 : (((flatOrderedList (blockSize n 0)).reverse).map (blockAffineEquiv n 0)).length =
      blockSize n 0 := by simp
  have hlen1 : (((flatOrderedList (blockSize n 1)).reverse).map (blockAffineEquiv n 1)).length =
      blockSize n 1 := by simp
  have hunion : leftTrunc n a = S₁ ∪ S₂ := by
    rw [leftTrunc_def, flatOrderedList_of_four_le hn, sortByCoord0_blockSet_zero,
      sortByCoord0_blockSet_one, sortByCoord0_blockSet_two]
    have hdrop := drop_three_append_of_le
      (((flatOrderedList (blockSize n 0)).reverse).map (blockAffineEquiv n 0))
      (((flatOrderedList (blockSize n 1)).reverse).map (blockAffineEquiv n 1))
      ((flatOrderedList (blockSize n 2)).map (blockAffineEquiv n 2))
      (hlen0.symm ▸ ha)
    dsimp only at hdrop
    rw [hlen0, hlen1] at hdrop
    rw [hdrop, List.toFinset_append, toFinset_drop_reverse_map_blockAffineEquiv,
      toFinset_drop_map_blockAffineEquiv]
  have hS₁ : S₁ ⊆ blockSet n 1 := map_subset_blockSet_of_subset (rightTrunc_subset _ _)
  have hS₂ : S₂ ⊆ blockSet n 2 := map_subset_blockSet_of_subset (leftTrunc_subset _ _)
  have hi0 : leftTrunc n a ∩ blockSet n 0 = ∅ := by
    rw [hunion, Finset.union_inter_distrib_right,
      inter_blockSet_eq_empty_of_subset (by decide) hS₁,
      inter_blockSet_eq_empty_of_subset (by decide) hS₂, Finset.union_empty]
  have hi1 : leftTrunc n a ∩ blockSet n 1 = S₁ := by
    rw [hunion]; exact union_inter_blockSet_left (by decide) hS₁ hS₂
  have hi2 : leftTrunc n a ∩ blockSet n 2 = S₂ := by
    rw [hunion]; exact union_inter_blockSet_right (by decide) hS₁ hS₂
  refine ⟨hi0, hi1, hi2, by omega, ?_⟩
  rw [hi1, hi2, hunion]

private lemma pairwise_disjoint_fin_two {S T : Finset Pt} (h : Disjoint S T) :
    Pairwise (Function.onFun Disjoint ![S, T]) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h
  · exact h.symm
  · exact absurd rfl hij

/-- Two-block partition peeling bound for `leftTrunc n a` when `4 ≤ n` and `blockSize n 0 ≤ a`. -/
theorem peelingNumber_leftTrunc_le_of_ge {n a : ℕ} (hn : 4 ≤ n) (ha : blockSize n 0 ≤ a) :
    let x₂ := min (blockSize n 1) (a - blockSize n 0)
    let x₃ := a - blockSize n 0 - x₂
    x₂ + x₃ = a - blockSize n 0 ∧
      Convex.peelingNumber (leftTrunc n a) ≤
        2 ^ (n - a) * truncPeelingMax (blockSize n 1) x₂ *
          truncPeelingMax (blockSize n 2) x₃ := by
  classical
  dsimp only
  set x₂ := min (blockSize n 1) (a - blockSize n 0)
  set x₃ := a - blockSize n 0 - x₂
  obtain ⟨-, hi1, hi2, -, hcov0⟩ := leftTrunc_large_decomposition hn ha
  refine ⟨by omega, ?_⟩
  let B : Fin 2 → Finset Pt := ![leftTrunc n a ∩ blockSet n 1, leftTrunc n a ∩ blockSet n 2]
  have hdisj : Pairwise (Function.onFun Disjoint B) :=
    pairwise_disjoint_fin_two ((pairwise_disjoint_blockSet n (by decide : (1 : Fin 3) ≠ 2)).mono
      Finset.inter_subset_right Finset.inter_subset_right)
  have hcov : Finset.univ.biUnion B = leftTrunc n a := by
    have hB : Finset.univ.biUnion B = B 0 ∪ B 1 := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Finset.mem_union]
    rw [hB]
    exact hcov0.symm
  have hpart := Convex.peelingNumber_partition_le_pow hdisj hcov
  rw [Fintype.card_fin, card_leftTrunc, Fin.prod_univ_two] at hpart
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one] at hpart
  rw [hi1, hi2, Convex.peelingNumber_map_affineEquiv, Convex.peelingNumber_map_affineEquiv,
    ← mul_assoc] at hpart
  exact hpart.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (peelingNumber_rightTrunc_le_truncPeelingMax _ _))
    (peelingNumber_leftTrunc_le_truncPeelingMax _ _))

/-- Decomposition of `rightTrunc n a` for `4 ≤ n` and `blockSize n 2 ≤ a`: block `2` is completely
exhausted, blocks `1` and `0` intersect `rightTrunc n a` in affine copies of one-sided truncations
of sizes `y₂ = min (blockSize n 1) (a - blockSize n 2)` and `y₁ = a - blockSize n 2 - y₂`, and at
most one block is partially truncated. -/
theorem rightTrunc_large_decomposition {n a : ℕ} (hn : 4 ≤ n) (ha : blockSize n 2 ≤ a) :
    let y₂ := min (blockSize n 1) (a - blockSize n 2)
    let y₁ := a - blockSize n 2 - y₂
    rightTrunc n a ∩ blockSet n 2 = ∅ ∧
      rightTrunc n a ∩ blockSet n 1 =
        (leftTrunc (blockSize n 1) y₂).map (blockAffineEquiv n 1).toEquiv.toEmbedding ∧
      rightTrunc n a ∩ blockSet n 0 =
        (leftTrunc (blockSize n 0) y₁).map (blockAffineEquiv n 0).toEquiv.toEmbedding ∧
      (y₂ = 0 ∨ y₂ = blockSize n 1 ∨ y₁ = 0) ∧
      rightTrunc n a = (rightTrunc n a ∩ blockSet n 0) ∪ (rightTrunc n a ∩ blockSet n 1) := by
  classical
  dsimp only
  set y₂ := min (blockSize n 1) (a - blockSize n 2)
  set y₁ := a - blockSize n 2 - y₂
  set T₁ := (leftTrunc (blockSize n 1) y₂).map (blockAffineEquiv n 1).toEquiv.toEmbedding
  set T₀ := (leftTrunc (blockSize n 0) y₁).map (blockAffineEquiv n 0).toEquiv.toEmbedding
  have hlen2 : (((flatOrderedList (blockSize n 2)).reverse).map (blockAffineEquiv n 2)).length =
      blockSize n 2 := by simp
  have hlen1 : ((flatOrderedList (blockSize n 1)).map (blockAffineEquiv n 1)).length =
      blockSize n 1 := by simp
  have hunion : rightTrunc n a = T₀ ∪ T₁ := by
    rw [rightTrunc_def, flatOrderedList_reverse_of_four_le hn]
    have hdrop := drop_three_append_of_le
      (((flatOrderedList (blockSize n 2)).reverse).map (blockAffineEquiv n 2))
      ((flatOrderedList (blockSize n 1)).map (blockAffineEquiv n 1))
      ((flatOrderedList (blockSize n 0)).map (blockAffineEquiv n 0))
      (hlen2.symm ▸ ha)
    dsimp only at hdrop
    rw [hlen2, hlen1] at hdrop
    rw [hdrop, List.toFinset_append, toFinset_drop_map_blockAffineEquiv,
      toFinset_drop_map_blockAffineEquiv, Finset.union_comm]
  have hT₀ : T₀ ⊆ blockSet n 0 := map_subset_blockSet_of_subset (leftTrunc_subset _ _)
  have hT₁ : T₁ ⊆ blockSet n 1 := map_subset_blockSet_of_subset (leftTrunc_subset _ _)
  have hi2 : rightTrunc n a ∩ blockSet n 2 = ∅ := by
    rw [hunion, Finset.union_inter_distrib_right,
      inter_blockSet_eq_empty_of_subset (by decide) hT₀,
      inter_blockSet_eq_empty_of_subset (by decide) hT₁, Finset.union_empty]
  have hi0 : rightTrunc n a ∩ blockSet n 0 = T₀ := by
    rw [hunion]; exact union_inter_blockSet_left (by decide) hT₀ hT₁
  have hi1 : rightTrunc n a ∩ blockSet n 1 = T₁ := by
    rw [hunion]; exact union_inter_blockSet_right (by decide) hT₀ hT₁
  refine ⟨hi2, hi1, hi0, by omega, ?_⟩
  rw [hi0, hi1, hunion]

/-- Two-block partition peeling bound for `rightTrunc n a` when `4 ≤ n` and
`blockSize n 2 ≤ a`. -/
theorem peelingNumber_rightTrunc_le_of_ge {n a : ℕ} (hn : 4 ≤ n) (ha : blockSize n 2 ≤ a) :
    let y₂ := min (blockSize n 1) (a - blockSize n 2)
    let y₁ := a - blockSize n 2 - y₂
    y₁ + y₂ = a - blockSize n 2 ∧
      Convex.peelingNumber (rightTrunc n a) ≤
        2 ^ (n - a) * truncPeelingMax (blockSize n 0) y₁ *
          truncPeelingMax (blockSize n 1) y₂ := by
  classical
  dsimp only
  set y₂ := min (blockSize n 1) (a - blockSize n 2)
  set y₁ := a - blockSize n 2 - y₂
  obtain ⟨-, hi1, hi0, -, hcov0⟩ := rightTrunc_large_decomposition hn ha
  refine ⟨by omega, ?_⟩
  let B : Fin 2 → Finset Pt := ![rightTrunc n a ∩ blockSet n 0, rightTrunc n a ∩ blockSet n 1]
  have hdisj : Pairwise (Function.onFun Disjoint B) :=
    pairwise_disjoint_fin_two ((pairwise_disjoint_blockSet n (by decide : (0 : Fin 3) ≠ 1)).mono
      Finset.inter_subset_right Finset.inter_subset_right)
  have hcov : Finset.univ.biUnion B = rightTrunc n a := by
    have hB : Finset.univ.biUnion B = B 0 ∪ B 1 := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Finset.mem_union]
    rw [hB]
    exact hcov0.symm
  have hpart := Convex.peelingNumber_partition_le_pow hdisj hcov
  rw [Fintype.card_fin, card_rightTrunc, Fin.prod_univ_two] at hpart
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one] at hpart
  rw [hi0, hi1, Convex.peelingNumber_map_affineEquiv, Convex.peelingNumber_map_affineEquiv,
    ← mul_assoc] at hpart
  exact hpart.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (peelingNumber_leftTrunc_le_truncPeelingMax _ _))
    (peelingNumber_leftTrunc_le_truncPeelingMax _ _))

/-! ### 5. Top-level block assignment and simplified peeling words -/

/-- Top-level block index in `Fin 3` assigned to a planar point `p` (sending points of
`blockSet n 0` to `0`, points of `blockSet n 1` to `1`, and all other points to `2`). -/
noncomputable def blockIndexOf (n : ℕ) (p : Pt) : Fin 3 := by
  classical exact if p ∈ blockSet n 0 then 0 else if p ∈ blockSet n 1 then 1 else 2

theorem blockIndexOf_def (n : ℕ) (p : Pt) :
    blockIndexOf n p = by
      classical exact if p ∈ blockSet n 0 then 0 else if p ∈ blockSet n 1 then 1 else 2 := by
  rfl

/-- Every point `p ∈ blockSet n i` is assigned top-level block index `i`. -/
theorem blockIndexOf_of_mem_blockSet {n : ℕ} {i : Fin 3} {p : Pt}
    (hp : p ∈ blockSet n i) : blockIndexOf n p = i := by
  classical
  rw [blockIndexOf_def]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hp
  · simp [hp]
  · have h0 : p ∉ blockSet n 0 :=
      Finset.disjoint_left.mp (pairwise_disjoint_blockSet n (by decide : (1 : Fin 3) ≠ 0)) hp
    simp [h0, hp]
  · have h0 : p ∉ blockSet n 0 :=
      Finset.disjoint_left.mp (pairwise_disjoint_blockSet n (by decide : (2 : Fin 3) ≠ 0)) hp
    have h1 : p ∉ blockSet n 1 :=
      Finset.disjoint_left.mp (pairwise_disjoint_blockSet n (by decide : (2 : Fin 3) ≠ 1)) hp
    simp [h0, h1]

@[simp] theorem blockIndexOf_of_mem_blockSet_zero {n : ℕ} {p : Pt}
    (hp : p ∈ blockSet n 0) : blockIndexOf n p = 0 :=
  blockIndexOf_of_mem_blockSet hp

@[simp] theorem blockIndexOf_of_mem_blockSet_one {n : ℕ} {p : Pt}
    (hp : p ∈ blockSet n 1) : blockIndexOf n p = 1 :=
  blockIndexOf_of_mem_blockSet hp

@[simp] theorem blockIndexOf_of_mem_blockSet_two {n : ℕ} {p : Pt}
    (hp : p ∈ blockSet n 2) : blockIndexOf n p = 2 :=
  blockIndexOf_of_mem_blockSet hp

@[simp] theorem blockIndexOf_blockAffineEquiv {n : ℕ} {i : Fin 3} {p : Pt}
    (hp : p ∈ flatSet (blockSize n i)) :
    blockIndexOf n (blockAffineEquiv n i p) = i :=
  blockIndexOf_of_mem_blockSet (mem_blockSet_iff.mpr ⟨p, hp, rfl⟩)

/-- Every point of `flatSet n` (`4 ≤ n`) belongs to `blockSet n (blockIndexOf n p)`. -/
theorem mem_blockSet_blockIndexOf {n : ℕ} (hn : 4 ≤ n) {p : Pt} (hp : p ∈ flatSet n) :
    p ∈ blockSet n (blockIndexOf n p) := by
  rw [flatSet_of_four_le hn, Finset.mem_biUnion] at hp
  obtain ⟨i, -, hpi⟩ := hp
  rwa [blockIndexOf_of_mem_blockSet hpi]

/-- For `4 ≤ n` and `p ∈ flatSet n`, membership in `blockSet n i` is equivalent to
`blockIndexOf n p = i`. -/
theorem mem_blockSet_iff_blockIndexOf_eq {n : ℕ} (hn : 4 ≤ n) {p : Pt} (hp : p ∈ flatSet n)
    {i : Fin 3} : p ∈ blockSet n i ↔ blockIndexOf n p = i := by
  refine ⟨blockIndexOf_of_mem_blockSet, ?_⟩
  rintro rfl
  exact mem_blockSet_blockIndexOf hn hp

/-- Simplified peeling sequence word $\tilde{\pi}$ over `Fin 3` obtained by replacing each point
of `π` with its top-level block index `blockIndexOf n`. -/
noncomputable def simplifiedWord (n : ℕ) (π : List Pt) : List (Fin 3) :=
  π.map (blockIndexOf n)

theorem simplifiedWord_def (n : ℕ) (π : List Pt) :
    simplifiedWord n π = π.map (blockIndexOf n) := by rfl

@[simp] theorem simplifiedWord_nil (n : ℕ) : simplifiedWord n [] = [] := by rfl

@[simp] theorem simplifiedWord_cons (n : ℕ) (p : Pt) (π : List Pt) :
    simplifiedWord n (p :: π) = blockIndexOf n p :: simplifiedWord n π := by rfl

@[simp] theorem simplifiedWord_append (n : ℕ) (π₁ π₂ : List Pt) :
    simplifiedWord n (π₁ ++ π₂) = simplifiedWord n π₁ ++ simplifiedWord n π₂ :=
  List.map_append

@[simp] theorem simplifiedWord_replicate (n k : ℕ) (p : Pt) :
    simplifiedWord n (List.replicate k p) = List.replicate k (blockIndexOf n p) :=
  List.map_replicate

@[simp] theorem length_simplifiedWord (n : ℕ) (π : List Pt) :
    (simplifiedWord n π).length = π.length :=
  List.length_map _

end Papers.arxiv_2609_13122
