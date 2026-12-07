module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Bergermann, Francesco Gravili, Valeria
   Simoncini, Martin Stoll, "Edge-based Katz centralities for spatio-temporal multiplex
   networks", arXiv:2609.24638 (v2), https://arxiv.org/abs/2609.24638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24638.BlockInverse
public import Papers.arxiv_2609_24638.Defs

/-!
# Block Resolvent Truncation and Partitioned Incremental Updates

This module formalizes Section 5.1, Example 5.1, and the exact partitioned layer-addition framework
of Section 5.2 (Remark 5.2 and Algorithm 1) from Bergermann, Gravili, Simoncini, and Stoll
(*Edge-based Katz centralities for spatio-temporal multiplex networks*, `arXiv:2609.24638v2`),
verified under standard Lean axioms.

## Main declarations

* **Section 5.1 & Example 5.1**: `truncatedResolvent`, `truncatedResolvent_mulVec_one`,
  `fourBlockSystem_truncatedResolvent_mulVec_one`,
  `multiplexKatzVec_sub_truncatedResolvent_mulVec_one`.
* **Block partition helpers**: `initBlockVec`, `lastBlockVec`, `appendBlockVec`,
  `lastUnitBlockCol`, `prefixSupraMatrix`.
* **Section 5.2 (exact partitioned update & Algorithm 1)**: `partitionedSystem_iff`,
  `multiplexKatzVec_succ_last_eq`, `multiplexKatzVec_succ_init_eq`, `exactUpdateVec`,
  `blockVecEntry_exactUpdateVec_last`, `blockVecEntry_exactUpdateVec_prev`,
  `blockVecEntry_exactUpdateVec_succ_left`, `multiplexKatzVec_succ_eq_append_add_exactUpdateVec`,
  `algWithoutTruncation`, `algWithoutTruncation_eq_multiplexKatzVec`.

## Source correspondence

* **Section 5.1 & Example 5.1** (`sec:truncation`): `truncatedResolvent`,
  `truncatedResolvent_mulVec_one`, `fourBlockSystem_truncatedResolvent_mulVec_one`,
  `multiplexKatzVec_sub_truncatedResolvent_mulVec_one`.
* **Section 5.2** (`sec:truncation_strategy`, `matrix1`, `adj`, `rem:c_update`, `eqn:u`,
  `alg:WO_trunc`): `initBlockVec`, `lastBlockVec`, `appendBlockVec`, `lastUnitBlockCol`,
  `prefixSupraMatrix`, `partitionedSystem_iff`, `multiplexKatzVec_succ_last_eq`,
  `multiplexKatzVec_succ_init_eq`, `exactUpdateVec`, `blockVecEntry_exactUpdateVec_last`,
  `blockVecEntry_exactUpdateVec_prev`, `blockVecEntry_exactUpdateVec_succ_left`,
  `multiplexKatzVec_succ_eq_append_add_exactUpdateVec`, `algWithoutTruncation`,
  `algWithoutTruncation_eq_multiplexKatzVec`.

## Formalization Notes

* None in the formalized statements of Sections 5.1 and 5.2.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section BlockTruncation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Truncated resolvent retaining `K(A_k)` on the block diagonal and `K(A_{k+1}) - K(A_k)` on
the first block superdiagonal, with zeros elsewhere. -/
noncomputable def truncatedResolvent {L : ℕ} (A : Fin L → Matrix ι ι ℝ) :
    Matrix (Fin L × ι) (Fin L × ι) ℝ :=
  ofBlocks fun k ℓ ↦
    if k = ℓ then resolvent (A k)
    else if k.1 + 1 = ℓ.1 then resolvent (A ℓ) - resolvent (A k)
    else 0

lemma truncatedResolvent_def {L : ℕ} (A : Fin L → Matrix ι ι ℝ) :
    truncatedResolvent A =
      ofBlocks fun k ℓ ↦
        if k = ℓ then resolvent (A k)
        else if k.1 + 1 = ℓ.1 then resolvent (A ℓ) - resolvent (A k)
        else 0 := by unfold truncatedResolvent; rfl

@[simp]
lemma blockEntry_truncatedResolvent {L : ℕ} (A : Fin L → Matrix ι ι ℝ) (k ℓ : Fin L) :
    blockEntry (truncatedResolvent A) k ℓ =
      if k = ℓ then resolvent (A k)
      else if k.1 + 1 = ℓ.1 then resolvent (A ℓ) - resolvent (A k)
      else 0 := by simp [truncatedResolvent_def]

@[simp]
lemma truncatedResolvent_apply {L : ℕ} (A : Fin L → Matrix ι ι ℝ) (k ℓ : Fin L) (i j : ι) :
    truncatedResolvent A (k, i) (ℓ, j) =
      (if k = ℓ then resolvent (A k)
       else if k.1 + 1 = ℓ.1 then resolvent (A ℓ) - resolvent (A k)
       else 0) i j := by rw [truncatedResolvent_def, ofBlocks_apply]

/-- Multiplying the first-superdiagonal truncated resolvent by `1` collapses each block `k` to
the single-layer Katz centrality of layer `k + 1` (repeating the final layer on the last
block). -/
theorem truncatedResolvent_mulVec_one {L : ℕ} (A : Fin L → Matrix ι ι ℝ) (k : Fin L) :
    blockVecEntry (truncatedResolvent A *ᵥ 1) k =
      katzCentrality (A (if h : k.1 + 1 < L then ⟨k.1 + 1, h⟩ else k)) := by
  rw [blockVecEntry_mulVec]
  by_cases hk : k.1 + 1 < L
  · let k' : Fin L := ⟨k.1 + 1, hk⟩
    have hne : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; dsimp [k'] at this; omega
    rw [Finset.sum_eq_add k k' hne]
    · simp only [blockEntry_truncatedResolvent, ↓reduceIte, hne, k', blockVecEntry_one,
        Matrix.sub_mulVec, katzCentrality_def]
      split_ifs; abel
    · rintro m _ ⟨hmk, hmk'⟩
      have hval : ¬ k.1 + 1 = m.1 := fun h ↦ hmk' (Fin.ext (by dsimp [k']; omega))
      simp [hmk.symm, hval]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
    · exact fun h ↦ absurd (Finset.mem_univ k') h
  · rw [Finset.sum_eq_single k]
    · simp [katzCentrality_def, hk]
    · intro m _ hmk
      have hval : ¬ k.1 + 1 = m.1 := by omega
      simp [hmk.symm, hval]
    · exact fun h ↦ absurd (Finset.mem_univ k) h

/-- Four-layer specialization of `truncatedResolvent_mulVec_one`. -/
theorem fourBlockSystem_truncatedResolvent_mulVec_one
    (A : Fin 4 → Matrix ι ι ℝ) (k : Fin 4) :
    blockVecEntry (truncatedResolvent A *ᵥ 1) k =
      match k.1 with
      | 0 => katzCentrality (A 1)
      | 1 => katzCentrality (A 2)
      | 2 => katzCentrality (A 3)
      | _ => katzCentrality (A 3) := by
  rw [truncatedResolvent_mulVec_one]; fin_cases k <;> rfl

/-- Exact block residual between the full failure-aware multiplex Katz centrality vector and the
first-superdiagonal truncated approximation. -/
theorem multiplexKatzVec_sub_truncatedResolvent_mulVec_one {L : ℕ}
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    (hdiff : ∀ (m : ℕ) (hm : m + 1 < L), A ⟨m, by omega⟩ + W ⟨m, by omega⟩ = A ⟨m + 1, hm⟩)
    (k : Fin L) :
    blockVecEntry (multiplexKatzVec (failureAwareSupraMatrix A W) -
      truncatedResolvent A *ᵥ 1) k =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ k.1 + 2 ≤ ℓ.1),
        blockEntry (resolvent (failureAwareSupraMatrix A W)) k ℓ *ᵥ 1 := by
  rw [blockVecEntry_sub, multiplexKatzVec_def, blockVecEntry_mulVec, blockVecEntry_mulVec,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [blockVecEntry_one]
  by_cases hge : k.1 + 2 ≤ ℓ.1
  · have hne1 : k ≠ ℓ := fun h ↦ by subst h; omega
    have hne2 : ¬ k.1 + 1 = ℓ.1 := by omega
    simp [hge, hne1, hne2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hge), sub_eq_zero]
    rcases lt_trichotomy ℓ k with hlt | rfl | hgt
    · have hne1 : k ≠ ℓ := ne_of_gt hlt
      have hne2 : ¬ k.1 + 1 = ℓ.1 := by omega
      rw [blockEntry_resolvent_failureAwareSupraMatrix_of_lt hunit hlt,
        blockEntry_truncatedResolvent, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
    · rw [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit le_rfl,
        blockChainProd_self, one_mul, blockEntry_truncatedResolvent,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · have hsucc : k.1 + 1 = ℓ.1 := by omega
      have hne : k ≠ ℓ := ne_of_lt hgt
      rw [blockEntry_resolvent_failureAwareSupraMatrix_of_odd_sub hunit hdiff hgt ⟨0, by omega⟩,
        show (ℓ.1 - k.1 - 1) / 2 = 0 by omega, oddChainProd_zero, mul_one,
        show (⟨k.1 + 1, by omega⟩ : Fin L) = ℓ from Fin.ext hsucc,
        blockEntry_truncatedResolvent, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h)]

end BlockTruncation

section BlockPartitionHelpers

/-- Extract the leading `L` blocks of a vector on `Fin (L + 1) × ι`. -/
def initBlockVec {L : ℕ} {ι : Type*} (v : (Fin (L + 1) × ι) → ℝ) : (Fin L × ι) → ℝ :=
  fun p ↦ v (p.1.castSucc, p.2)

lemma initBlockVec_def {L : ℕ} {ι : Type*} (v : (Fin (L + 1) × ι) → ℝ) :
    initBlockVec v = fun p ↦ v (p.1.castSucc, p.2) := by unfold initBlockVec; rfl

@[simp]
lemma blockVecEntry_initBlockVec {L : ℕ} {ι : Type*} (v : (Fin (L + 1) × ι) → ℝ) (k : Fin L) :
    blockVecEntry (initBlockVec v) k = blockVecEntry v k.castSucc := by
  ext i; simp [initBlockVec_def]

/-- Extract the final block `Fin.last L` of a vector on `Fin (L + 1) × ι`. -/
def lastBlockVec {L : ℕ} {ι : Type*} (v : (Fin (L + 1) × ι) → ℝ) : ι → ℝ :=
  blockVecEntry v (Fin.last L)

lemma lastBlockVec_def {L : ℕ} {ι : Type*} (v : (Fin (L + 1) × ι) → ℝ) :
    lastBlockVec v = blockVecEntry v (Fin.last L) := by unfold lastBlockVec; rfl

/-- Append a final block `w : ι → ℝ` to a block vector `u` on `Fin L × ι`. -/
def appendBlockVec {L : ℕ} {ι : Type*} (u : (Fin L × ι) → ℝ) (w : ι → ℝ) :
    (Fin (L + 1) × ι) → ℝ :=
  fun p ↦ Fin.lastCases (w p.2) (fun k ↦ u (k, p.2)) p.1

lemma appendBlockVec_def {L : ℕ} {ι : Type*} (u : (Fin L × ι) → ℝ) (w : ι → ℝ) :
    appendBlockVec u w = fun p ↦ Fin.lastCases (w p.2) (fun k ↦ u (k, p.2)) p.1 := by
  unfold appendBlockVec; rfl

@[simp]
lemma initBlockVec_appendBlockVec {L : ℕ} {ι : Type*} (u : (Fin L × ι) → ℝ) (w : ι → ℝ) :
    initBlockVec (appendBlockVec u w) = u := by
  ext ⟨k, i⟩; simp [initBlockVec_def, appendBlockVec_def]

@[simp]
lemma lastBlockVec_appendBlockVec {L : ℕ} {ι : Type*} (u : (Fin L × ι) → ℝ) (w : ι → ℝ) :
    lastBlockVec (appendBlockVec u w) = w := by
  ext i; simp [lastBlockVec_def, appendBlockVec_def]

@[simp]
lemma appendBlockVec_initBlockVec_lastBlockVec {L : ℕ} {ι : Type*}
    (v : (Fin (L + 1) × ι) → ℝ) :
    appendBlockVec (initBlockVec v) (lastBlockVec v) = v := by
  ext ⟨k, i⟩
  refine Fin.lastCases ?_ ?_ k <;> simp [initBlockVec_def, lastBlockVec_def, appendBlockVec_def]

@[simp]
lemma blockVecEntry_appendBlockVec_castSucc {L : ℕ} {ι : Type*}
    (u : (Fin L × ι) → ℝ) (w : ι → ℝ) (k : Fin L) :
    blockVecEntry (appendBlockVec u w) k.castSucc = blockVecEntry u k := by
  ext i; simp [appendBlockVec_def]

@[simp]
lemma blockVecEntry_appendBlockVec_last {L : ℕ} {ι : Type*} (u : (Fin L × ι) → ℝ) (w : ι → ℝ) :
    blockVecEntry (appendBlockVec u w) (Fin.last L) = w := by
  ext i; simp [appendBlockVec_def]

lemma appendBlockVec_add {L : ℕ} {ι : Type*} (u₁ u₂ : (Fin L × ι) → ℝ) (w₁ w₂ : ι → ℝ) :
    appendBlockVec (u₁ + u₂) (w₁ + w₂) = appendBlockVec u₁ w₁ + appendBlockVec u₂ w₂ := by
  ext ⟨k, i⟩; refine Fin.lastCases ?_ ?_ k <;> simp [appendBlockVec_def]

lemma appendBlockVec_sub {L : ℕ} {ι : Type*} (u₁ u₂ : (Fin L × ι) → ℝ) (w₁ w₂ : ι → ℝ) :
    appendBlockVec (u₁ - u₂) (w₁ - w₂) = appendBlockVec u₁ w₁ - appendBlockVec u₂ w₂ := by
  ext ⟨k, i⟩; refine Fin.lastCases ?_ ?_ k <;> simp [appendBlockVec_def]

/-- Block column selector `E_{L+1} = [0, …, 0, I_N]ᵀ ∈ ℝ^{N(L+1) × N}`. -/
def lastUnitBlockCol {L : ℕ} {ι : Type*} [DecidableEq ι] : Matrix (Fin (L + 1) × ι) ι ℝ :=
  Matrix.of fun p j ↦ if p.1 = Fin.last L ∧ p.2 = j then 1 else 0

lemma lastUnitBlockCol_def {L : ℕ} {ι : Type*} [DecidableEq ι] :
    (lastUnitBlockCol : Matrix (Fin (L + 1) × ι) ι ℝ) =
      Matrix.of fun p j ↦ if p.1 = Fin.last L ∧ p.2 = j then 1 else 0 := by
  unfold lastUnitBlockCol; rfl

@[simp]
lemma lastUnitBlockCol_mulVec {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    lastUnitBlockCol *ᵥ w = appendBlockVec (0 : (Fin L × ι) → ℝ) w := by
  ext ⟨k, i⟩; refine Fin.lastCases ?_ ?_ k <;>
    simp [lastUnitBlockCol_def, appendBlockVec_def, Matrix.mulVec, dotProduct]

/-- Failure-aware temporal supra-adjacency matrix `M_L` on the first `L` layers of
`A, W : ℕ → Matrix ι ι ℝ`. -/
def prefixSupraMatrix {ι : Type*} (A W : ℕ → Matrix ι ι ℝ) (L : ℕ) :
    Matrix (Fin L × ι) (Fin L × ι) ℝ :=
  failureAwareSupraMatrix (fun k : Fin L ↦ A k.1) (fun k : Fin L ↦ W k.1)

lemma prefixSupraMatrix_def {ι : Type*} (A W : ℕ → Matrix ι ι ℝ) (L : ℕ) :
    prefixSupraMatrix A W L =
      failureAwareSupraMatrix (fun k : Fin L ↦ A k.1) (fun k : Fin L ↦ W k.1) := by
  unfold prefixSupraMatrix; rfl

@[simp]
lemma blockEntry_prefixSupraMatrix {ι : Type*} (A W : ℕ → Matrix ι ι ℝ)
    {L : ℕ} (k ℓ : Fin L) :
    blockEntry (prefixSupraMatrix A W L) k ℓ =
      if k = ℓ then A k.1 else if k.1 + 1 = ℓ.1 then W k.1 else 0 := by
  simp [prefixSupraMatrix_def]

end BlockPartitionHelpers

section ExactPartitionedUpdates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma isUnit_one_sub_prefixSupraMatrix {A W : ℕ → Matrix ι ι ℝ} {L : ℕ}
    (hunit : ∀ m < L, IsUnit (1 - A m)) : IsUnit (1 - prefixSupraMatrix A W L) := by
  rw [prefixSupraMatrix_def]; exact isUnit_one_sub_failureAwareSupraMatrix fun m ↦ hunit m.1 m.2

private lemma nonsing_inv_mul_one_sub_mat {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hunit : IsUnit (1 - M)) : resolvent M * (1 - M) = 1 := by
  rw [resolvent_def]; exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

lemma blockEntry_resolvent_prefixSupraMatrix_of_le {A W : ℕ → Matrix ι ι ℝ} {L : ℕ}
    (hunit : ∀ m < L, IsUnit (1 - A m)) {k ℓ : Fin L} (h : k ≤ ℓ) :
    blockEntry (resolvent (prefixSupraMatrix A W L)) k ℓ =
      blockChainProd (fun m : Fin L ↦ A m.1) (fun m : Fin L ↦ W m.1) k ℓ *
        resolvent (A ℓ.1) := by
  rw [prefixSupraMatrix_def]
  exact blockEntry_resolvent_failureAwareSupraMatrix_of_le (fun m ↦ hunit m.1 m.2) h

lemma blockEntry_resolvent_prefixSupraMatrix_succ_left {A W : ℕ → Matrix ι ι ℝ}
    {L : ℕ} (hunit : ∀ m < L, IsUnit (1 - A m)) {k ℓ : Fin L} (hk : k.1 + 1 < L) (hkl : k < ℓ) :
    blockEntry (resolvent (prefixSupraMatrix A W L)) k ℓ =
      (resolvent (A k.1) * W k.1) *
        blockEntry (resolvent (prefixSupraMatrix A W L)) ⟨k.1 + 1, hk⟩ ℓ := by
  rw [prefixSupraMatrix_def]
  exact blockEntry_resolvent_failureAwareSupraMatrix_succ_left (fun m ↦ hunit m.1 m.2) hk hkl

lemma blockEntry_resolvent_prefixSupraMatrix_of_odd_sub {A W : ℕ → Matrix ι ι ℝ}
    {L : ℕ} (hunit : ∀ m < L, IsUnit (1 - A m))
    (hdiff : ∀ (m : ℕ) (_hm : m + 1 < L), A m + W m = A (m + 1))
    {k ℓ : Fin L} (hkl : k < ℓ) (hodd : Odd (ℓ.1 - k.1)) :
    blockEntry (resolvent (prefixSupraMatrix A W L)) k ℓ =
      (resolvent (A (k.1 + 1)) - resolvent (A k.1)) *
        oddChainProd (fun m : Fin L ↦ A m.1) (fun m : Fin L ↦ W m.1) k
          ((ℓ.1 - k.1 - 1) / 2) := by
  rw [prefixSupraMatrix_def]
  exact blockEntry_resolvent_failureAwareSupraMatrix_of_odd_sub
    (fun m ↦ hunit m.1 m.2) hdiff hkl hodd

/-- Partitioned linear system equivalence for `(I - M_{L+1}) v = 1`, separating the leading `L`
blocks from the final layer `L`. -/
theorem partitionedSystem_iff (A W : ℕ → Matrix ι ι ℝ) (L : ℕ) (v : (Fin (L + 1) × ι) → ℝ) :
    (1 - prefixSupraMatrix A W (L + 1)) *ᵥ v = 1 ↔
      (1 - prefixSupraMatrix A W L) *ᵥ initBlockVec v -
          ofBlockVec (fun k : Fin L ↦
            if k.1 + 1 = L then W (L - 1) *ᵥ lastBlockVec v else 0) = 1 ∧
        (1 - A L) *ᵥ lastBlockVec v = 1 := by
  have hlastEq : ∀ v' : (Fin (L + 1) × ι) → ℝ,
      blockVecEntry ((1 - prefixSupraMatrix A W (L + 1)) *ᵥ v') (Fin.last L) =
        (1 - A L) *ᵥ lastBlockVec v' := by
    intro v'
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, blockVecEntry_sub, blockVecEntry_mulVec,
      Fin.sum_univ_castSucc, blockEntry_prefixSupraMatrix, Fin.val_last, Fin.val_castSucc,
      lastBlockVec_def]
    rw [Finset.sum_eq_zero (fun i _ ↦ by
      have hne1 : Fin.last L ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      have hne2 : ¬ L + 1 = i.1 := by omega
      simp [hne1, hne2]), zero_add]; simp
  have hinitEq : ∀ (v' : (Fin (L + 1) × ι) → ℝ) (k : Fin L),
      blockVecEntry ((1 - prefixSupraMatrix A W (L + 1)) *ᵥ v') k.castSucc =
        blockVecEntry ((1 - prefixSupraMatrix A W L) *ᵥ initBlockVec v' -
          ofBlockVec (fun j : Fin L ↦
            if j.1 + 1 = L then W (L - 1) *ᵥ lastBlockVec v' else 0)) k := by
    intro v' k
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, blockVecEntry_sub, blockVecEntry_mulVec,
      Fin.sum_univ_castSucc, blockEntry_prefixSupraMatrix, Fin.castSucc_inj, Fin.val_castSucc,
      Fin.val_last, blockVecEntry_initBlockVec, blockVecEntry_ofBlockVec, lastBlockVec_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_ne_last k))]
    by_cases hlast : k.1 + 1 = L
    · have hkval : k.1 = L - 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlast h), hkval]; abel
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), Matrix.zero_mulVec, add_zero, sub_zero]
  refine ⟨fun h ↦ ⟨ext_blockVec fun k ↦ ?_, ?_⟩, fun ⟨hinit, hlast⟩ ↦ ext_blockVec fun k ↦ ?_⟩
  · rw [← hinitEq]; simpa using congrArg (fun u ↦ blockVecEntry u k.castSucc) h
  · rw [← hlastEq]; simpa using congrArg (fun u ↦ blockVecEntry u (Fin.last L)) h
  · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rw [hlastEq, hlast, blockVecEntry_one]
    · rw [hinitEq, hinit, blockVecEntry_one, blockVecEntry_one]

/-- Final block of the `(L + 1)`-layer multiplex Katz centrality vector equals `K(A_L) 1`. -/
theorem multiplexKatzVec_succ_last_eq {A W : ℕ → Matrix ι ι ℝ} (L : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) :
    lastBlockVec (multiplexKatzVec (prefixSupraMatrix A W (L + 1))) = katzCentrality (A L) := by
  have hspec := multiplexKatzVec_spec
    (isUnit_one_sub_prefixSupraMatrix (L := L + 1) (W := W) fun m hm ↦ hunit m (by omega))
  have hlast := ((partitionedSystem_iff A W L _).mp hspec).2
  rw [katzCentrality_def, ← hlast, Matrix.mulVec_mulVec,
    nonsing_inv_mul_one_sub_mat (hunit L le_rfl), Matrix.one_mulVec]

/-- Exact incremental update identity for the leading `L` blocks of the `(L + 1)`-layer
multiplex Katz centrality vector. -/
theorem multiplexKatzVec_succ_init_eq {A W : ℕ → Matrix ι ι ℝ} (L : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) :
    initBlockVec (multiplexKatzVec (prefixSupraMatrix A W (L + 1))) =
      multiplexKatzVec (prefixSupraMatrix A W L) +
        resolvent (prefixSupraMatrix A W L) *ᵥ
          ofBlockVec (fun k : Fin L ↦
            if k.1 + 1 = L then W (L - 1) *ᵥ katzCentrality (A L) else 0) := by
  have hspec := multiplexKatzVec_spec
    (isUnit_one_sub_prefixSupraMatrix (L := L + 1) (W := W) fun m hm ↦ hunit m (by omega))
  have hinit := ((partitionedSystem_iff A W L _).mp hspec).1
  rw [multiplexKatzVec_succ_last_eq L hunit] at hinit
  have hunitL : IsUnit (1 - prefixSupraMatrix A W L) :=
    isUnit_one_sub_prefixSupraMatrix (L := L) fun m hm ↦ hunit m (by omega)
  have heq : (1 - prefixSupraMatrix A W L) *ᵥ
      initBlockVec (multiplexKatzVec (prefixSupraMatrix A W (L + 1))) =
      1 + ofBlockVec (fun k : Fin L ↦
        if k.1 + 1 = L then W (L - 1) *ᵥ katzCentrality (A L) else 0) :=
    sub_eq_iff_eq_add.mp hinit
  calc initBlockVec (multiplexKatzVec (prefixSupraMatrix A W (L + 1)))
      = (resolvent (prefixSupraMatrix A W L) * (1 - prefixSupraMatrix A W L)) *ᵥ
          initBlockVec (multiplexKatzVec (prefixSupraMatrix A W (L + 1))) := by
          rw [nonsing_inv_mul_one_sub_mat hunitL, Matrix.one_mulVec]
    _ = resolvent (prefixSupraMatrix A W L) *ᵥ
          (1 + ofBlockVec (fun k : Fin L ↦
            if k.1 + 1 = L then W (L - 1) *ᵥ katzCentrality (A L) else 0)) := by
          rw [← Matrix.mulVec_mulVec, heq]
    _ = multiplexKatzVec (prefixSupraMatrix A W L) +
          resolvent (prefixSupraMatrix A W L) *ᵥ
            ofBlockVec (fun k : Fin L ↦
              if k.1 + 1 = L then W (L - 1) *ᵥ katzCentrality (A L) else 0) := by
          rw [Matrix.mulVec_add, multiplexKatzVec_def]

/-- Exact update vector `u = K(M_{L+1}) E_{L+1} 1_N` on `L + 1` layers. -/
noncomputable def exactUpdateVec (A W : ℕ → Matrix ι ι ℝ) (L : ℕ) : (Fin (L + 1) × ι) → ℝ :=
  resolvent (prefixSupraMatrix A W (L + 1)) *ᵥ (lastUnitBlockCol *ᵥ 1)

lemma exactUpdateVec_def (A W : ℕ → Matrix ι ι ℝ) (L : ℕ) :
    exactUpdateVec A W L =
      resolvent (prefixSupraMatrix A W (L + 1)) *ᵥ (lastUnitBlockCol *ᵥ 1) := by
  unfold exactUpdateVec; rfl

/-- Block `k` of `exactUpdateVec A W L` equals `X_{k, L} 1`. -/
@[simp]
lemma blockVecEntry_exactUpdateVec (A W : ℕ → Matrix ι ι ℝ) (L : ℕ) (k : Fin (L + 1)) :
    blockVecEntry (exactUpdateVec A W L) k =
      blockEntry (resolvent (prefixSupraMatrix A W (L + 1))) k (Fin.last L) *ᵥ 1 := by
  rw [exactUpdateVec_def, lastUnitBlockCol_mulVec, blockVecEntry_mulVec,
    Finset.sum_eq_single (Fin.last L)]
  · simp
  · intro m _ hm; refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_) m hm; simp
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Last block `Fin.last L` of `exactUpdateVec A W L` equals `K(A_L) 1`. -/
theorem blockVecEntry_exactUpdateVec_last {A W : ℕ → Matrix ι ι ℝ} (L : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) :
    blockVecEntry (exactUpdateVec A W L) (Fin.last L) = katzCentrality (A L) := by
  rw [blockVecEntry_exactUpdateVec,
    blockEntry_resolvent_prefixSupraMatrix_of_le (fun m hm ↦ hunit m (by omega)) le_rfl,
    blockChainProd_self, one_mul, Fin.val_last, katzCentrality_def]

/-- Penultimate block of `exactUpdateVec A W L` equals `K(A_L) 1 - K(A_{L-1}) 1` when
`A_{L-1} + W_{L-1} = A_L`. -/
theorem blockVecEntry_exactUpdateVec_prev {A W : ℕ → Matrix ι ι ℝ} {L : ℕ} (hL : 0 < L)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) (hdiff : ∀ m < L, A m + W m = A (m + 1)) :
    blockVecEntry (exactUpdateVec A W L) ⟨L - 1, by omega⟩ =
      katzCentrality (A L) - katzCentrality (A (L - 1)) := by
  have hlt : (⟨L - 1, by omega⟩ : Fin (L + 1)) < Fin.last L := by change L - 1 < L; omega
  rw [blockVecEntry_exactUpdateVec,
    blockEntry_resolvent_prefixSupraMatrix_of_odd_sub
      (fun m hm ↦ hunit m (by omega)) (fun m _ ↦ hdiff m (by omega)) hlt
      ⟨0, by simp; omega⟩]
  simp only [Fin.val_last]
  have hsub : L - 1 + 1 = L := by omega
  have hzero : (L - (L - 1) - 1) / 2 = 0 := by omega
  rw [hzero, oddChainProd_zero, mul_one, hsub,
    Matrix.sub_mulVec, katzCentrality_def, katzCentrality_def]

/-- Backward recursion `u_k = K(A_k) W_k u_{k+1}` along the exact update vector. -/
theorem blockVecEntry_exactUpdateVec_succ_left {A W : ℕ → Matrix ι ι ℝ} {L k : ℕ}
    (hk : k + 1 ≤ L) (hunit : ∀ m ≤ L, IsUnit (1 - A m)) :
    blockVecEntry (exactUpdateVec A W L) ⟨k, by omega⟩ =
      (resolvent (A k) * W k) *ᵥ blockVecEntry (exactUpdateVec A W L) ⟨k + 1, by omega⟩ := by
  let kf : Fin (L + 1) := ⟨k, by omega⟩
  rw [blockVecEntry_exactUpdateVec, blockVecEntry_exactUpdateVec,
    blockEntry_resolvent_prefixSupraMatrix_succ_left (L := L + 1)
      (fun m hm ↦ hunit m (by omega)) (k := kf) (by dsimp [kf]; omega)
      (show kf < Fin.last L by change k < L; omega), Matrix.mulVec_mulVec]

private lemma blockChainProd_prefix_last (A W : ℕ → Matrix ι ι ℝ) (L' : ℕ) (k' : Fin (L' + 1)) :
    blockChainProd (fun m : Fin (L' + 2) ↦ A m.1) (fun m : Fin (L' + 2) ↦ W m.1)
        k'.castSucc (Fin.last (L' + 1)) =
      blockChainProd (fun m : Fin (L' + 1) ↦ A m.1) (fun m : Fin (L' + 1) ↦ W m.1)
        k' (Fin.last L') * (resolvent (A L') * W L') := by
  have hsub : (Fin.last (L' + 1)).1 - k'.castSucc.1 = (L' - k'.1) + 1 := by simp; omega
  rw [blockChainProd_def, blockChainProd_def, hsub, List.range_succ, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton]
  congr 1
  · congr 1; refine List.map_congr_left fun d hd ↦ ?_; rw [List.mem_range] at hd
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl
  · split_ifs with h3
    · have hidx : (⟨k'.castSucc.1 + (L' - k'.1), h3⟩ : Fin (L' + 2)).1 = L' := by
        simp only [Fin.val_castSucc]; omega
      rw [hidx]
    · simp at h3; omega

/-- Additive decomposition `c_{L+1} = appendBlockVec c_L 0 + u` of the exact multiplex Katz
centrality vector. -/
theorem multiplexKatzVec_succ_eq_append_add_exactUpdateVec {A W : ℕ → Matrix ι ι ℝ} (L : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) :
    multiplexKatzVec (prefixSupraMatrix A W (L + 1)) =
      appendBlockVec (multiplexKatzVec (prefixSupraMatrix A W L)) 0 + exactUpdateVec A W L := by
  refine ext_blockVec fun k ↦ Fin.lastCases ?_ (fun k' ↦ ?_) k
  · rw [blockVecEntry_add, blockVecEntry_appendBlockVec_last, zero_add,
      blockVecEntry_exactUpdateVec_last L hunit, ← lastBlockVec_def,
      multiplexKatzVec_succ_last_eq L hunit]
  · rw [blockVecEntry_add, blockVecEntry_appendBlockVec_castSucc, ← blockVecEntry_initBlockVec,
      multiplexKatzVec_succ_init_eq L hunit, blockVecEntry_add]; congr 1
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact Fin.elim0 k'
    · obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
      rw [blockVecEntry_mulVec, Finset.sum_eq_single (Fin.last L'), blockVecEntry_exactUpdateVec,
        blockEntry_resolvent_prefixSupraMatrix_of_le
          (fun m hm ↦ hunit m (by omega)) (Fin.le_last k'),
        blockEntry_resolvent_prefixSupraMatrix_of_le
          (fun m hm ↦ hunit m (by omega)) (Fin.le_last k'.castSucc)]
      · simp only [blockVecEntry_ofBlockVec, Fin.val_last, ↓reduceIte,
          Nat.succ_sub_succ_eq_sub, Nat.sub_zero, katzCentrality_def, ← Matrix.mulVec_mulVec]
        rw [blockChainProd_prefix_last, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      · intro m _ hm
        have hne : ¬ m.1 + 1 = L' + 1 := fun h ↦ hm (Fin.ext (by simp; omega))
        rw [blockVecEntry_ofBlockVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          Matrix.mulVec_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Incremental layer update without truncation, solving the `(L + 1)`-st diagonal block and the
`L`-layer correction system. -/
noncomputable def algWithoutTruncation (A W : ℕ → Matrix ι ι ℝ) (L : ℕ)
    (cL : (Fin L × ι) → ℝ) : (Fin (L + 1) × ι) → ℝ :=
  let cNext := katzCentrality (A L)
  let x := resolvent (prefixSupraMatrix A W L) *ᵥ
    ofBlockVec (fun k : Fin L ↦ if k.1 + 1 = L then W (L - 1) *ᵥ cNext else 0)
  appendBlockVec cL 0 + appendBlockVec x cNext

lemma algWithoutTruncation_def (A W : ℕ → Matrix ι ι ℝ) (L : ℕ) (cL : (Fin L × ι) → ℝ) :
    algWithoutTruncation A W L cL =
      appendBlockVec cL 0 + appendBlockVec
        (resolvent (prefixSupraMatrix A W L) *ᵥ
          ofBlockVec (fun k : Fin L ↦
            if k.1 + 1 = L then W (L - 1) *ᵥ katzCentrality (A L) else 0))
        (katzCentrality (A L)) := by unfold algWithoutTruncation; rfl

/-- Exactness of the untruncated incremental update on the exact `L`-layer centrality vector. -/
theorem algWithoutTruncation_eq_multiplexKatzVec {A W : ℕ → Matrix ι ι ℝ} (L : ℕ)
    (hunit : ∀ m ≤ L, IsUnit (1 - A m)) :
    algWithoutTruncation A W L (multiplexKatzVec (prefixSupraMatrix A W L)) =
      multiplexKatzVec (prefixSupraMatrix A W (L + 1)) := by
  rw [algWithoutTruncation_def, ← appendBlockVec_add, zero_add,
    ← multiplexKatzVec_succ_init_eq L hunit, ← multiplexKatzVec_succ_last_eq L hunit,
    appendBlockVec_initBlockVec_lastBlockVec]

end ExactPartitionedUpdates

end Papers.arxiv_2609_24638
