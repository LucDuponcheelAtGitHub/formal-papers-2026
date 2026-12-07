module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, Ferruh
   Özbudak, "Some structural properties of mixed orthogonal arrays and their irredundancy",
   arXiv:2603.18568 (v1), https://arxiv.org/abs/2603.18568. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Preliminaries on Linear Error-Block Codes

This module formalizes Section 2 of Maryam Bajalan, Peter Boyvalenkov, and Ferruh Özbudak,
*Some structural properties of mixed orthogonal arrays and their irredundancy*
(`arXiv:2603.18568v1`), introducing linear error-block codes over finite (and arbitrary) fields,
the block weight (`\pi`-weight), the minimum `\pi`-distance, block parity-check matrices, the
Singleton-type bound for linear error-block codes, and its dual-distance corollary.

## Main declarations

* `BlockCoord`, `blockLength`, `blockEquiv`: block-indexed coordinate spaces
  `(i : Fin s) × Fin (n i)` and the canonical linear decomposition of `BlockCoord n → F` into
  `∀ i : Fin s, Fin (n i) → F`.
* `piWeight`, `piMinDist`: the `\pi`-weight of a vector (number of nonzero blocks) and the minimum
  `\pi`-distance of an `F`-linear error-block code `C : TauCeti.LinearCode F (BlockCoord n)`.
* `piWeight_eq_hammingNorm_of_blockSize_one`, `piMinDist_eq_hammingMinDist_of_blockSize_one`:
  reduction of `\pi`-weight and minimum `\pi`-distance to classical Hamming weight and Hamming
  minimum distance when all block sizes equal `1`.
* `blockMatrix`, `mem_iff_sum_blockMatrix_mulVec`: decomposition of a parity-check matrix into
  block submatrices.
* `le_piMinDist_of_parityCheck_linearIndependent`,
  `piMinDist_le_of_parityCheck_not_linearIndependent`: characterization of minimum `\pi`-distance
  via linear independence of block columns of a parity-check matrix.
* `finrank_le_sum_blockSize`, `errorBlock_singleton_bound`, `IsErrorBlockMDS`: the Singleton-type
  bound for linear error-block codes and the definition of error-block MDS codes.
* `piMinDist_add_piMinDist_euclideanDual_le`: the dual-distance inequality
  `d_π(C) + d_π(C⊥) ≤ n + 2` when all block sizes are at least `1`.
* `exampleBlockSizes`, `exampleVecU`, `exampleVecV`, `exampleVecW`: the Section 2 worked example
  for `n = 9` and `\pi = [3][3][1][1][1]`.

## Source correspondence

* Definition 2.1 and following remark (`piWeight`, `piMinDist`,
  `piWeight_eq_hammingNorm_of_blockSize_one`, `piMinDist_eq_hammingMinDist_of_blockSize_one`).
* Equation (3) (`blockMatrix`, `mem_iff_sum_blockMatrix_mulVec`).
* Lemma 2.4 (`le_piMinDist_of_parityCheck_linearIndependent`,
  `piMinDist_le_of_parityCheck_not_linearIndependent`).
* Lemma 2.5 (`errorBlock_singleton_bound`, `finrank_le_sum_blockSize`,
  `IsErrorBlockMDS`).
* Corollary 2.6 (`piMinDist_add_piMinDist_euclideanDual_le`).
* Section 2 worked example (`exampleBlockSizes`, `exampleVecU`, `exampleVecV`, `exampleVecW`).
-/

public section

namespace Papers.arxiv_2603_18568

open Finset Matrix Submodule TauCeti

/-! ### Block coordinates and block decomposition -/

/-- Block-indexed coordinate type `(i : Fin s) × Fin (n i)` for a block-size tuple
`n : Fin s → ℕ`. -/
abbrev BlockCoord {s : ℕ} (n : Fin s → ℕ) := (i : Fin s) × Fin (n i)

/-- Total coordinate length `n₁ + n₂ + ⋯ + nₛ` associated with block sizes `n : Fin s → ℕ`. -/
@[expose] def blockLength {s : ℕ} (n : Fin s → ℕ) : ℕ := ∑ i, n i

/-- Unfolding lemma for `blockLength`. -/
theorem blockLength_def {s : ℕ} (n : Fin s → ℕ) : blockLength n = ∑ i, n i := rfl

/-- The cardinality of `BlockCoord n` equals `blockLength n`. -/
theorem card_blockCoord {s : ℕ} (n : Fin s → ℕ) :
    Fintype.card (BlockCoord n) = blockLength n := by
  simp [blockLength, Fintype.card_sigma]

/-- The canonical `F`-linear isomorphism decomposing `BlockCoord n → F` into the product of block
subspaces `∀ i : Fin s, Fin (n i) → F`. -/
@[expose] def blockEquiv (F : Type*) [Semiring F] {s : ℕ} (n : Fin s → ℕ) :
    (BlockCoord n → F) ≃ₗ[F] (∀ i : Fin s, Fin (n i) → F) where
  toFun u i j := u ⟨i, j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v p := v p.1 p.2
  left_inv _ := funext fun ⟨_, _⟩ ↦ rfl
  right_inv _ := rfl

/-- Forward evaluation of `blockEquiv`. -/
@[simp]
theorem blockEquiv_apply (F : Type*) [Semiring F] {s : ℕ} (n : Fin s → ℕ)
    (u : BlockCoord n → F) (i : Fin s) (j : Fin (n i)) :
    blockEquiv F n u i j = u ⟨i, j⟩ := rfl

/-- Inverse evaluation of `blockEquiv`. -/
@[simp]
theorem blockEquiv_symm_apply (F : Type*) [Semiring F] {s : ℕ} (n : Fin s → ℕ)
    (v : ∀ i : Fin s, Fin (n i) → F) (p : BlockCoord n) :
    (blockEquiv F n).symm v p = v p.1 p.2 := rfl

/-! ### The `\pi`-weight of a block-partitioned vector -/

/-- The `\pi`-weight of a vector `u : BlockCoord n → F`, defined as the number of block indices
`i : Fin s` for which the `i`-th block `fun j : Fin (n i) ↦ u ⟨i, j⟩` is nonzero. -/
@[expose] def piWeight {F : Type*} [Zero F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (u : BlockCoord n → F) : ℕ :=
  hammingNorm (fun i : Fin s ↦ fun j : Fin (n i) ↦ u ⟨i, j⟩)

/-- Unfolding lemma for `piWeight`. -/
theorem piWeight_def {F : Type*} [Zero F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (u : BlockCoord n → F) :
    piWeight n u = hammingNorm (fun i : Fin s ↦ fun j : Fin (n i) ↦ u ⟨i, j⟩) := rfl

/-- The `\pi`-weight counts the number of nonzero blocks in `Finset.univ`. -/
theorem piWeight_eq_card {F : Type*} [Zero F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (u : BlockCoord n → F) :
    piWeight n u = #{i : Fin s | (fun j : Fin (n i) ↦ u ⟨i, j⟩) ≠ 0} := rfl

/-- A vector has `\pi`-weight zero if and only if it is the zero vector. -/
@[simp]
theorem piWeight_eq_zero_iff {F : Type*} [Zero F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (u : BlockCoord n → F) :
    piWeight n u = 0 ↔ u = 0 := by
  rw [piWeight_def, hammingNorm_eq_zero, funext_iff]
  constructor
  · intro h
    ext ⟨i, j⟩
    exact congrFun (h i) j
  · intro h
    subst h
    intro i
    rfl

/-- The zero vector has `\pi`-weight zero. -/
@[simp]
theorem piWeight_zero {F : Type*} [Zero F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ) :
    piWeight n (0 : BlockCoord n → F) = 0 := by
  simp

/-- A vector has strictly positive `\pi`-weight if and only if it is nonzero. -/
@[simp]
theorem piWeight_pos_iff {F : Type*} [Zero F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (u : BlockCoord n → F) :
    0 < piWeight n u ↔ u ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, piWeight_eq_zero_iff]

/-- Negation preserves `\pi`-weight. -/
@[simp]
theorem piWeight_neg {F : Type*} [AddGroup F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (u : BlockCoord n → F) :
    piWeight n (-u) = piWeight n u := by
  rw [piWeight_def, piWeight_def]
  have hneg : (fun i : Fin s ↦ fun j : Fin (n i) ↦ (-u) ⟨i, j⟩) =
      -(fun i : Fin s ↦ fun j : Fin (n i) ↦ u ⟨i, j⟩) := rfl
  rw [hneg, ← add_zero (-(fun i : Fin s ↦ fun j : Fin (n i) ↦ u ⟨i, j⟩)),
    ← hammingDist_eq_hammingNorm, hammingDist_zero_right]

/-- Triangle inequality for `\pi`-weight. -/
theorem piWeight_add_le {F : Type*} [AddGroup F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (u v : BlockCoord n → F) :
    piWeight n (u + v) ≤ piWeight n u + piWeight n v := by
  rw [piWeight_def, piWeight_def, piWeight_def]
  have h1 : hammingNorm (fun i : Fin s ↦ fun j : Fin (n i) ↦ (u + v) ⟨i, j⟩) =
      hammingDist (fun i : Fin s ↦ fun j : Fin (n i) ↦ (-u) ⟨i, j⟩)
        (fun i : Fin s ↦ fun j : Fin (n i) ↦ v ⟨i, j⟩) := by
    rw [hammingDist_eq_hammingNorm]
    congr 1
    funext i j
    simp
  rw [h1]
  calc hammingDist (fun i : Fin s ↦ fun j : Fin (n i) ↦ (-u) ⟨i, j⟩)
        (fun i : Fin s ↦ fun j : Fin (n i) ↦ v ⟨i, j⟩)
      ≤ hammingDist (fun i : Fin s ↦ fun j : Fin (n i) ↦ (-u) ⟨i, j⟩) 0 +
          hammingDist 0 (fun i : Fin s ↦ fun j : Fin (n i) ↦ v ⟨i, j⟩) :=
        hammingDist_triangle _ 0 _
    _ = piWeight n (-u) + piWeight n v := by
        rw [hammingDist_zero_right, hammingDist_zero_left]
        rfl
    _ = piWeight n u + piWeight n v := by rw [piWeight_neg]

/-- The `\pi`-weight never exceeds the number of blocks `s`. -/
theorem piWeight_le_card {F : Type*} [Zero F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (u : BlockCoord n → F) :
    piWeight n u ≤ s := by
  simpa only [piWeight_def, Fintype.card_fin] using
    hammingNorm_le_card_fintype (x := fun i : Fin s ↦ fun j : Fin (n i) ↦ u ⟨i, j⟩)

/-- Scaling by a nonzero scalar preserves `\pi`-weight over a division ring. -/
@[simp]
theorem piWeight_smul_of_ne_zero {F : Type*} [DivisionRing F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) {c : F} (hc : c ≠ 0) (u : BlockCoord n → F) :
    piWeight n (c • u) = piWeight n u := by
  rw [piWeight_def, piWeight_def]
  refine hammingNorm_smul (k := c) (x := fun i : Fin s ↦ fun j : Fin (n i) ↦ u ⟨i, j⟩)
    (fun i x y hxy ↦ funext fun j ↦ ?_)
  exact mul_left_cancel₀ hc (congrFun hxy j)

/-! ### Minimum `\pi`-distance of linear error-block codes -/

/-- The minimum `\pi`-distance of an `F`-linear error-block code
`C : TauCeti.LinearCode F (BlockCoord n)`, defined via `Set.hammingMinDist` on the block-decomposed
image of `C` (and equal to `0` when `C = ⊥`). -/
@[expose] noncomputable def piMinDist {F : Type*} [Semiring F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) (C : LinearCode F (BlockCoord n)) : ℕ :=
  Set.hammingMinDist
    ((fun u (i : Fin s) (j : Fin (n i)) ↦ u ⟨i, j⟩) '' (C : Set (BlockCoord n → F)))

/-- Unfolding lemma for `piMinDist`. -/
theorem piMinDist_def {F : Type*} [Semiring F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (C : LinearCode F (BlockCoord n)) :
    piMinDist n C =
      Set.hammingMinDist
        ((fun u (i : Fin s) (j : Fin (n i)) ↦ u ⟨i, j⟩) '' (C : Set (BlockCoord n → F))) :=
  rfl

private theorem coe_map_blockEquiv {F : Type*} [Semiring F] {s : ℕ} (n : Fin s → ℕ)
    (C : LinearCode F (BlockCoord n)) :
    ((C.map (blockEquiv F n).toLinearMap : Submodule F (∀ i : Fin s, Fin (n i) → F)) :
        Set (∀ i : Fin s, Fin (n i) → F)) =
      (fun u (i : Fin s) (j : Fin (n i)) ↦ u ⟨i, j⟩) '' (C : Set (BlockCoord n → F)) := by
  ext v
  simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe, Set.mem_image]
  rfl

/-- The zero code has minimum `\pi`-distance zero. -/
theorem piMinDist_eq_zero_of_eq_bot {F : Type*} [Semiring F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) {C : LinearCode F (BlockCoord n)} (hC : C = ⊥) :
    piMinDist n C = 0 := by
  subst hC
  simp [piMinDist_def]

/-- For a linear code over a ring, `piMinDist n C` is the infimum of `\pi`-weights of nonzero
codewords. -/
theorem piMinDist_eq_sInf_piWeight {F : Type*} [Ring F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) (C : LinearCode F (BlockCoord n)) :
    piMinDist n C = sInf {d | ∃ u ∈ C, u ≠ 0 ∧ piWeight n u = d} := by
  rw [piMinDist_def, ← coe_map_blockEquiv]
  change Set.hammingMinDist
      (((C.map (blockEquiv F n).toLinearMap).toAddSubgroup :
        AddSubgroup (∀ i : Fin s, Fin (n i) → F)) : Set (∀ i : Fin s, Fin (n i) → F)) = _
  rw [Set.hammingMinDist_eq_sInf_hammingNorm]
  congr 1
  ext d
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_map, LinearEquiv.coe_coe,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hne, rfl⟩
    refine ⟨u, hu, fun h0 ↦ hne (by simp [h0]), rfl⟩
  · rintro ⟨u, hu, hu0, rfl⟩
    refine ⟨blockEquiv F n u, ⟨u, hu, rfl⟩,
      fun h0 ↦ hu0 ((blockEquiv F n).injective (by simp [h0])), rfl⟩

/-- The minimum `\pi`-distance of a linear code is strictly positive if and only if the code is
nonzero. -/
@[simp]
theorem piMinDist_pos_iff {F : Type*} [Semiring F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (C : LinearCode F (BlockCoord n)) :
    0 < piMinDist n C ↔ C ≠ ⊥ := by
  rw [piMinDist_def, ← coe_map_blockEquiv, Set.hammingMinDist_pos_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩ hC
    subst hC
    simp only [Submodule.map_bot, Submodule.bot_coe, Set.mem_singleton_iff] at hx hy
    exact hxy (hx.trans hy.symm)
  · intro hC
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff C).mp hC
    refine ⟨0, Submodule.zero_mem _, blockEquiv F n u, Submodule.mem_map_of_mem hu, ?_⟩
    intro h0
    apply hu0
    exact (blockEquiv F n).injective (by simpa using h0.symm)

/-- Every nonzero codeword has `\pi`-weight at least `piMinDist n C`. -/
theorem piMinDist_le {F : Type*} [Semiring F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    {C : LinearCode F (BlockCoord n)} {u : BlockCoord n → F} (hu : u ∈ C) (hu0 : u ≠ 0) :
    piMinDist n C ≤ piWeight n u := by
  rw [piMinDist_def, ← coe_map_blockEquiv]
  have hu' : blockEquiv F n u ∈ C.map (blockEquiv F n).toLinearMap :=
    Submodule.mem_map_of_mem hu
  have hu0' : blockEquiv F n u ≠ 0 :=
    fun h ↦ hu0 ((blockEquiv F n).injective (by simp [h]))
  exact Set.hammingMinDist_le_hammingNorm (C.map (blockEquiv F n).toLinearMap).zero_mem hu' hu0'

/-- Every nonzero linear error-block code contains a nonzero codeword attaining its minimum
`\pi`-distance. -/
theorem exists_piWeight_eq_piMinDist {F : Type*} [Ring F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) {C : LinearCode F (BlockCoord n)} (hC : C ≠ ⊥) :
    ∃ u ∈ C, u ≠ 0 ∧ piWeight n u = piMinDist n C := by
  rw [piMinDist_eq_sInf_piWeight]
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff C).mp hC
  exact Nat.sInf_mem (s := {d | ∃ u ∈ C, u ≠ 0 ∧ piWeight n u = d}) ⟨piWeight n u, u, hu, hu0, rfl⟩

/-- A lower bound on `piMinDist n C` for a nonzero linear code is equivalent to a lower bound on
the `\pi`-weight of every nonzero codeword. -/
theorem le_piMinDist_iff {F : Type*} [Ring F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    {C : LinearCode F (BlockCoord n)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ piMinDist n C ↔ ∀ u ∈ C, u ≠ 0 → d ≤ piWeight n u := by
  refine ⟨fun hd u hu hu0 ↦ hd.trans (piMinDist_le n hu hu0), fun hd ↦ ?_⟩
  obtain ⟨u, hu, hu0, hw⟩ := exists_piWeight_eq_piMinDist n hC
  exact hw ▸ hd u hu hu0

/-- The minimum `\pi`-distance never exceeds the number of blocks `s`. -/
theorem piMinDist_le_card {F : Type*} [Semiring F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (C : LinearCode F (BlockCoord n)) :
    piMinDist n C ≤ s := by
  simpa only [piMinDist_def, Fintype.card_fin] using Set.hammingMinDist_le_card (ι := Fin s)

private lemma hammingDist_block_eq_of_blockSize_one {F : Type*} [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} (hn : ∀ i, n i = 1) (u v : BlockCoord n → F) :
    hammingDist (fun i : Fin s ↦ fun j : Fin (n i) ↦ u ⟨i, j⟩)
      (fun i : Fin s ↦ fun j : Fin (n i) ↦ v ⟨i, j⟩) = hammingDist u v := by
  let _ : ∀ i : Fin s, Unique (Fin (n i)) := fun i ↦
    { default := ⟨0, by simp [hn i]⟩
      uniq := fun j ↦ Fin.ext (by have := j.2; have := hn i; omega) }
  let e : BlockCoord n ≃ Fin s := Equiv.sigmaUnique (Fin s) (fun i ↦ Fin (n i))
  simp only [hammingDist]
  refine Finset.card_bij (fun i _ ↦ e.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
    intro heq
    apply hi
    funext j
    have hj : j = default := Subsingleton.elim j default
    subst hj
    simpa [e, Equiv.sigmaUnique_symm_apply] using heq
  · intro i₁ _ i₂ _ h
    exact e.symm.injective h
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hp
    refine ⟨e ⟨i, j⟩, ?_, e.symm_apply_apply ⟨i, j⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    intro heq
    apply hp
    have heq' := congrFun heq j
    simpa [e, Equiv.sigmaUnique_apply] using heq'

/-- When all block sizes equal `1`, the `\pi`-weight of a vector equals its classical Hamming
weight `hammingNorm u`. -/
theorem piWeight_eq_hammingNorm_of_blockSize_one {F : Type*} [Zero F] [DecidableEq F] {s : ℕ}
    {n : Fin s → ℕ} (hn : ∀ i, n i = 1) (u : BlockCoord n → F) :
    piWeight n u = hammingNorm u := by
  rw [piWeight_def, ← hammingDist_zero_right, ← hammingDist_zero_right]
  exact hammingDist_block_eq_of_blockSize_one hn u 0

/-- When all block sizes equal `1`, the minimum `\pi`-distance of an `F`-linear error-block code
`C` equals its classical Hamming minimum distance `Set.hammingMinDist (C : Set (BlockCoord n → F))`.
-/
theorem piMinDist_eq_hammingMinDist_of_blockSize_one {F : Type*} [Semiring F] [DecidableEq F]
    {s : ℕ} {n : Fin s → ℕ} (hn : ∀ i, n i = 1) (C : LinearCode F (BlockCoord n)) :
    piMinDist n C = Set.hammingMinDist (C : Set (BlockCoord n → F)) := by
  rw [piMinDist_def]
  exact Set.hammingMinDist_image _ fun x _ y _ _ ↦ hammingDist_block_eq_of_blockSize_one hn x y

/-! ### Block parity-check matrices and minimum `\pi`-distance -/

/-- The `i`-th block submatrix `Hᵢ` of a matrix `H` indexed by `BlockCoord n`. -/
@[expose] def blockMatrix {F : Type*} {r s : ℕ} {n : Fin s → ℕ}
    (H : Matrix (Fin r) (BlockCoord n) F) (i : Fin s) : Matrix (Fin r) (Fin (n i)) F :=
  fun row j ↦ H row ⟨i, j⟩

/-- Unfolding lemma for `blockMatrix`. -/
@[simp]
theorem blockMatrix_apply {F : Type*} {r s : ℕ} {n : Fin s → ℕ}
    (H : Matrix (Fin r) (BlockCoord n) F) (i : Fin s) (row : Fin r) (j : Fin (n i)) :
    blockMatrix H i row j = H row ⟨i, j⟩ := rfl

private theorem mulVec_eq_sum_blockMatrix_mulVec {F : Type*} [NonUnitalNonAssocSemiring F]
    {r s : ℕ} {n : Fin s → ℕ} (H : Matrix (Fin r) (BlockCoord n) F) (c : BlockCoord n → F) :
    H *ᵥ c = ∑ i : Fin s, blockMatrix H i *ᵥ (fun j : Fin (n i) ↦ c ⟨i, j⟩) := by
  ext row
  simp only [Matrix.mulVec_apply, Finset.sum_apply]
  exact Fintype.sum_sigma (fun p : BlockCoord n ↦ H row p * c p)

/-- If `H` is a parity-check matrix for `C`, then a vector `c` belongs to `C` if and only if
`∑ i, blockMatrix H i *ᵥ (fun j ↦ c ⟨i, j⟩) = 0`. -/
theorem mem_iff_sum_blockMatrix_mulVec {F : Type*} [Field F] {r s : ℕ} {n : Fin s → ℕ}
    {C : LinearCode F (BlockCoord n)} {H : Matrix (Fin r) (BlockCoord n) F}
    (hH : C.IsParityCheckMatrix H) (c : BlockCoord n → F) :
    c ∈ C ↔ ∑ i : Fin s, blockMatrix H i *ᵥ (fun j : Fin (n i) ↦ c ⟨i, j⟩) = 0 := by
  rw [← (LinearCode.isParityCheckMatrix_def C H).mp hH, Matrix.mem_checkedBy_iff,
    mulVec_eq_sum_blockMatrix_mulVec]

private theorem sum_blockMatrix_mulVec_eq_sum_col {F : Type*} [CommRing F]
    {r s : ℕ} {n : Fin s → ℕ} (H : Matrix (Fin r) (BlockCoord n) F) (S : Finset (Fin s))
    (c : BlockCoord n → F) (hc : ∀ i ∉ S, ∀ j : Fin (n i), c ⟨i, j⟩ = 0) :
    (∑ i : Fin s, blockMatrix H i *ᵥ (fun j : Fin (n i) ↦ c ⟨i, j⟩)) =
      ∑ p : (i : S) × Fin (n i.1), c ⟨p.1.1, p.2⟩ • H.col ⟨p.1.1, p.2⟩ := by
  have hS : (∑ i : Fin s, blockMatrix H i *ᵥ (fun j : Fin (n i) ↦ c ⟨i, j⟩)) =
      ∑ i ∈ S, blockMatrix H i *ᵥ (fun j : Fin (n i) ↦ c ⟨i, j⟩) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    ext row
    simp [hc i hiS, Matrix.mulVec_apply]
  rw [hS]
  ext row
  simp only [Finset.sum_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
    blockMatrix_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, mul_comm]
  rw [← Finset.sum_coe_sort S (fun i ↦ ∑ j : Fin (n i), H row ⟨i, j⟩ * c ⟨i, j⟩)]
  exact (Fintype.sum_sigma
    (fun p : (i : S) × Fin (n i.1) ↦ H row ⟨p.1.1, p.2⟩ * c ⟨p.1.1, p.2⟩)).symm

/-- If every choice of `t` blocks of a parity-check matrix `H` has `F`-linearly independent
columns, then any nonzero code `C` checked by `H` has minimum `\pi`-distance at least `t + 1`. -/
theorem le_piMinDist_of_parityCheck_linearIndependent {F : Type*} [Field F] [DecidableEq F]
    {r s : ℕ} {n : Fin s → ℕ} {C : LinearCode F (BlockCoord n)} (hC : C ≠ ⊥)
    {H : Matrix (Fin r) (BlockCoord n) F} (hH : C.IsParityCheckMatrix H)
    {t : ℕ} (ht : t ≤ s)
    (hind : ∀ S : Finset (Fin s), S.card = t →
      LinearIndependent F (fun p : (i : S) × Fin (n i.1) ↦ H.col ⟨p.1.1, p.2⟩)) :
    t + 1 ≤ piMinDist n C := by
  rw [le_piMinDist_iff n hC]
  intro c hc hc0
  by_contra! hlt
  have hle : piWeight n c ≤ t := Nat.lt_succ_iff.mp hlt
  let S₀ : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s ↦ (fun j : Fin (n i) ↦ c ⟨i, j⟩) ≠ 0)
  have hS₀card : S₀.card ≤ t := by
    simpa only [S₀, piWeight_eq_card] using hle
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀card (by simpa using ht)
  have hzero_out : ∀ i ∉ S, ∀ j : Fin (n i), c ⟨i, j⟩ = 0 := by
    intro i hiS j
    have hiS₀ : i ∉ S₀ := fun h ↦ hiS (hS₀S h)
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS₀
    exact congrFun hiS₀ j
  have hsum : ∑ p : (i : S) × Fin (n i.1), c ⟨p.1.1, p.2⟩ • H.col ⟨p.1.1, p.2⟩ = 0 := by
    rw [← sum_blockMatrix_mulVec_eq_sum_col H S c hzero_out,
      ← (mem_iff_sum_blockMatrix_mulVec hH c).mp hc]
  have hcoeff := Fintype.linearIndependent_iff.mp (hind S hScard)
    (fun p : (i : S) × Fin (n i.1) ↦ c ⟨p.1.1, p.2⟩) hsum
  apply hc0
  ext ⟨i, j⟩
  by_cases hiS : i ∈ S
  · exact hcoeff ⟨⟨i, hiS⟩, j⟩
  · exact hzero_out i hiS j

/-- If there exists a set of `t + 1` blocks of a parity-check matrix `H` whose columns are
`F`-linearly dependent, then the code `C` checked by `H` has minimum `\pi`-distance at most
`t + 1`. -/
theorem piMinDist_le_of_parityCheck_not_linearIndependent {F : Type*} [Field F] [DecidableEq F]
    {r s : ℕ} {n : Fin s → ℕ} {C : LinearCode F (BlockCoord n)}
    {H : Matrix (Fin r) (BlockCoord n) F} (hH : C.IsParityCheckMatrix H)
    {t : ℕ}
    (hdep : ∃ S : Finset (Fin s), S.card = t + 1 ∧
      ¬ LinearIndependent F (fun p : (i : S) × Fin (n i.1) ↦ H.col ⟨p.1.1, p.2⟩)) :
    piMinDist n C ≤ t + 1 := by
  obtain ⟨S, hScard, hnotind⟩ := hdep
  rw [Fintype.linearIndependent_iff] at hnotind
  push Not at hnotind
  obtain ⟨g, hsum, p₀, hp₀⟩ := hnotind
  let c : BlockCoord n → F := fun q ↦ if hq : q.1 ∈ S then g ⟨⟨q.1, hq⟩, q.2⟩ else 0
  have hc0 : c ≠ 0 := by
    intro h0
    apply hp₀
    have hcval : c ⟨p₀.1.1, p₀.2⟩ = 0 := by simp [h0]
    simpa [c, p₀.1.2] using hcval
  have hzero_out : ∀ i ∉ S, ∀ j : Fin (n i), c ⟨i, j⟩ = 0 := by
    intro i hiS j
    simp [c, hiS]
  have hc : c ∈ C := by
    rw [mem_iff_sum_blockMatrix_mulVec hH, sum_blockMatrix_mulVec_eq_sum_col H S c hzero_out]
    have hcongr : (∑ p : (i : S) × Fin (n i.1), c ⟨p.1.1, p.2⟩ • H.col ⟨p.1.1, p.2⟩) =
        ∑ p : (i : S) × Fin (n i.1), g p • H.col ⟨p.1.1, p.2⟩ :=
      Finset.sum_congr rfl fun p _ ↦ by simp [c, p.1.2]
    rw [hcongr, hsum]
  have hwt : piWeight n c ≤ t + 1 := by
    rw [piWeight_eq_card, ← hScard]
    refine Finset.card_le_card fun i hi ↦ ?_
    by_contra hiS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (funext fun j ↦ hzero_out i hiS j)
  exact (piMinDist_le n hc hc0).trans hwt

/-! ### Singleton-type bound and error-block MDS codes -/

private theorem blockLength_eq_sum_lt_add_sum_ge {s : ℕ} (n : Fin s → ℕ) (d : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 < d), n i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1), n i) = blockLength n := by
  have hfilt : Finset.univ.filter (fun i : Fin s ↦ ¬ i.1 + 1 < d) =
      Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1) :=
    Finset.filter_congr fun _ _ ↦ not_lt
  rw [← hfilt, blockLength_def]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ i.1 + 1 < d) n

/-- Upper bound on the dimension of an `F`-linear error-block code in terms of its minimum
`\pi`-distance and block sizes: `dim C ≤ ∑_{i : d_π ≤ i + 1} n_i`. -/
theorem finrank_le_sum_blockSize {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) (C : LinearCode F (BlockCoord n)) :
    Module.finrank F C ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ piMinDist n C ≤ i.1 + 1), n i := by
  by_cases hC : C = ⊥
  · subst hC
    simp
  let d := piMinDist n C
  have hd_pos : 0 < d := (piMinDist_pos_iff n C).mpr hC
  let S : Finset (Fin s) := Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1)
  let proj : (BlockCoord n → F) →ₗ[F] ((p : (i : S) × Fin (n i.1)) → F) :=
    { toFun := fun u p ↦ u ⟨p.1.1, p.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective (proj.domRestrict C) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, hu⟩ hker
    rw [LinearMap.mem_ker] at hker
    ext ⟨i, j⟩
    have hu0 : u = 0 := by
      by_contra hu_ne
      have hsub : Finset.univ.filter (fun k : Fin s ↦ (fun l : Fin (n k) ↦ u ⟨k, l⟩) ≠ 0) ⊆
          Finset.univ.filter (fun k : Fin s ↦ k.1 < d - 1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hk_ge
        have hkS : k ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        apply hk
        funext l
        exact congrFun hker ⟨⟨k, hkS⟩, l⟩
      have hcard_lt : (Finset.univ.filter (fun k : Fin s ↦ k.1 < d - 1)).card ≤ d - 1 := by
        have hmap : (Finset.univ.filter (fun k : Fin s ↦ k.1 < d - 1)).image Fin.val ⊆
            Finset.range (d - 1) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr hk
        calc (Finset.univ.filter (fun k : Fin s ↦ k.1 < d - 1)).card
            = ((Finset.univ.filter (fun k : Fin s ↦ k.1 < d - 1)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range (d - 1)).card := Finset.card_le_card hmap
          _ = d - 1 := Finset.card_range (d - 1)
      have hwt_lt : piWeight n u < d := by
        rw [piWeight_eq_card]
        calc #{k : Fin s | (fun l : Fin (n k) ↦ u ⟨k, l⟩) ≠ 0}
            ≤ (Finset.univ.filter (fun k : Fin s ↦ k.1 < d - 1)).card := Finset.card_le_card hsub
          _ ≤ d - 1 := hcard_lt
          _ < d := Nat.sub_lt hd_pos Nat.one_pos
      exact not_le_of_gt hwt_lt (piMinDist_le n hu hu_ne)
    exact congrFun hu0 ⟨i, j⟩
  calc Module.finrank F C
      ≤ Module.finrank F ((p : (i : S) × Fin (n i.1)) → F) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card ((i : S) × Fin (n i.1)) := Module.finrank_fintype_fun_eq_card F
    _ = ∑ i : S, n i.1 := by simp [Fintype.card_sigma]
    _ = ∑ i ∈ S, n i := Finset.sum_coe_sort S n

/-- The Singleton-type bound for `F`-linear error-block codes: the redundancy
`blockLength n - Module.finrank F C` is at least the sum of the first `piMinDist n C - 1` block
sizes. -/
theorem errorBlock_singleton_bound {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) (C : LinearCode F (BlockCoord n)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 < piMinDist n C), n i ≤
      blockLength n - Module.finrank F C := by
  have hpart := blockLength_eq_sum_lt_add_sum_ge n (piMinDist n C)
  have hfin := finrank_le_sum_blockSize n C
  omega

/-- An `F`-linear error-block code `C` of block sizes `n` is maximum distance separable (MDS) when
it attains equality in the error-block Singleton bound. -/
def IsErrorBlockMDS {F : Type*} [Field F] [DecidableEq F] {s : ℕ} (n : Fin s → ℕ)
    (C : LinearCode F (BlockCoord n)) : Prop :=
  blockLength n - Module.finrank F C =
    ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 < piMinDist n C), n i

/-- An `F`-linear error-block code is MDS if and only if its dimension equals the sum of the
block sizes from index `piMinDist n C` onward. -/
theorem isErrorBlockMDS_iff_finrank_eq {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) (C : LinearCode F (BlockCoord n)) :
    IsErrorBlockMDS n C ↔
      Module.finrank F C =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ piMinDist n C ≤ i.1 + 1), n i := by
  have hpart := blockLength_eq_sum_lt_add_sum_ge n (piMinDist n C)
  have hle : Module.finrank F C ≤ blockLength n := by
    rw [← card_blockCoord, ← Module.finrank_fintype_fun_eq_card (R := F)]
    exact Submodule.finrank_le C
  rw [IsErrorBlockMDS]
  omega

/-! ### Dual-distance corollary -/

private theorem sub_one_le_sum_lt {s : ℕ} (n : Fin s → ℕ) (hn : ∀ i, 1 ≤ n i)
    {d : ℕ} (hds : d ≤ s) :
    d - 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 < d), n i := by
  have hcard : (Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 < d)).card = d - 1 := by
    have himg : (Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 < d)).image Fin.val =
        Finset.range (d - 1) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        omega
      · intro hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        dsimp only
        omega
    rw [← Finset.card_range (d - 1), ← himg,
      Finset.card_image_of_injective _ Fin.val_injective]
  calc d - 1
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 < d), 1 := by simp [hcard]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 < d), n i :=
        Finset.sum_le_sum fun i _ ↦ hn i

/-- For any `F`-linear error-block code `C` with positive block sizes (`1 ≤ n i` for all `i`),
the sum of the minimum `\pi`-distances of `C` and its Euclidean dual `C.euclideanDual` is at most
`blockLength n + 2`. -/
theorem piMinDist_add_piMinDist_euclideanDual_le {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    (n : Fin s → ℕ) (hn : ∀ i, 1 ≤ n i) (C : LinearCode F (BlockCoord n)) :
    piMinDist n C + piMinDist n C.euclideanDual ≤ blockLength n + 2 := by
  have h1 := (sub_one_le_sum_lt n hn (piMinDist_le_card n C)).trans
    (errorBlock_singleton_bound n C)
  have h2 := (sub_one_le_sum_lt n hn (piMinDist_le_card n C.euclideanDual)).trans
    (errorBlock_singleton_bound n C.euclideanDual)
  have hdim : Module.finrank F C + Module.finrank F C.euclideanDual = blockLength n := by
    rw [Submodule.finrank_add_finrank_euclideanDual C, card_blockCoord]
  omega

/-! ### Section 2 worked example -/

/-- Block-size sequence `[3, 3, 1, 1, 1]` corresponding to the partition `\pi = [3]^2[1]^3` of
`9` into `s = 5` blocks. -/
def exampleBlockSizes : Fin 5 → ℕ := ![3, 3, 1, 1, 1]

/-- The total block length of `exampleBlockSizes` is `9`. -/
theorem blockLength_exampleBlockSizes : blockLength exampleBlockSizes = 9 := by
  decide

/-- First sample vector `u = ((1, 0, 0), (0, 0, 0), 0, 0, 0)` of `\pi`-weight `1`. -/
def exampleVecU (F : Type*) [Zero F] [One F] : BlockCoord exampleBlockSizes → F :=
  fun p ↦ if p.1.1 = 0 ∧ p.2.1 = 0 then 1 else 0

/-- Second sample vector `v = ((1, 0, 0), (0, 1, 0), 0, 0, 0)` of `\pi`-weight `2`. -/
def exampleVecV (F : Type*) [Zero F] [One F] : BlockCoord exampleBlockSizes → F :=
  fun p ↦ if (p.1.1 = 0 ∧ p.2.1 = 0) ∨ (p.1.1 = 1 ∧ p.2.1 = 1) then 1 else 0

/-- Third sample vector `w = ((1, 1, 1), (0, 1, 0), 1, 1, 1)` of `\pi`-weight `5`. -/
def exampleVecW (F : Type*) [Zero F] [One F] : BlockCoord exampleBlockSizes → F :=
  fun p ↦ if p.1.1 ≠ 1 ∨ p.2.1 = 1 then 1 else 0

private lemma block_ne_zero_of_entry {F : Type*} [Zero F] {s : ℕ} {n : Fin s → ℕ}
    {u : BlockCoord n → F} (i : Fin s) (j : Fin (n i)) (h : u ⟨i, j⟩ ≠ 0) :
    (fun k : Fin (n i) ↦ u ⟨i, k⟩) ≠ 0 :=
  fun h0 ↦ h (congrFun h0 j)

/-- The sample vector `exampleVecU F` has `\pi`-weight `1`. -/
theorem piWeight_exampleVecU (F : Type*) [Field F] [DecidableEq F] :
    piWeight exampleBlockSizes (exampleVecU F) = 1 := by
  rw [piWeight_eq_card]
  have hset : Finset.univ.filter
      (fun i : Fin 5 ↦ (fun j : Fin (exampleBlockSizes i) ↦ exampleVecU F ⟨i, j⟩) ≠ 0) =
      {0} := by
    ext i
    fin_cases i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ rfl,
        fun _ ↦ block_ne_zero_of_entry _ ⟨(0 : ℕ), by decide⟩ (by simp [exampleVecU])⟩
    · simp [exampleVecU, funext_iff]
    · simp [exampleVecU, funext_iff]
    · simp [exampleVecU, funext_iff]
    · simp [exampleVecU, funext_iff]
  rw [hset, Finset.card_singleton]

/-- The sample vector `exampleVecV F` has `\pi`-weight `2`. -/
theorem piWeight_exampleVecV (F : Type*) [Field F] [DecidableEq F] :
    piWeight exampleBlockSizes (exampleVecV F) = 2 := by
  rw [piWeight_eq_card]
  have hset : Finset.univ.filter
      (fun i : Fin 5 ↦ (fun j : Fin (exampleBlockSizes i) ↦ exampleVecV F ⟨i, j⟩) ≠ 0) =
      {0, 1} := by
    ext i
    fin_cases i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inl rfl,
        fun _ ↦ block_ne_zero_of_entry _ ⟨(0 : ℕ), by decide⟩ (by simp [exampleVecV])⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inr rfl,
        fun _ ↦ block_ne_zero_of_entry _ ⟨(1 : ℕ), by decide⟩ (by simp [exampleVecV])⟩
    · simp [exampleVecV, funext_iff]
    · simp [exampleVecV, funext_iff]
    · simp [exampleVecV, funext_iff]
  rw [hset, Finset.card_pair (by decide)]

/-- The sample vector `exampleVecW F` has `\pi`-weight `5`. -/
theorem piWeight_exampleVecW (F : Type*) [Field F] [DecidableEq F] :
    piWeight exampleBlockSizes (exampleVecW F) = 5 := by
  rw [piWeight_eq_card]
  have hset : Finset.univ.filter
      (fun i : Fin 5 ↦ (fun j : Fin (exampleBlockSizes i) ↦ exampleVecW F ⟨i, j⟩) ≠ 0) =
      Finset.univ := by
    ext i
    fin_cases i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact block_ne_zero_of_entry _ ⟨(0 : ℕ), by decide⟩ (by simp [exampleVecW])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact block_ne_zero_of_entry _ ⟨(1 : ℕ), by decide⟩ (by simp [exampleVecW])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact block_ne_zero_of_entry _ ⟨(0 : ℕ), by decide⟩ (by simp [exampleVecW])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact block_ne_zero_of_entry _ ⟨(0 : ℕ), by decide⟩ (by simp [exampleVecW])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact block_ne_zero_of_entry _ ⟨(0 : ℕ), by decide⟩ (by simp [exampleVecW])
  rw [hset, Finset.card_fin]

end Papers.arxiv_2603_18568
