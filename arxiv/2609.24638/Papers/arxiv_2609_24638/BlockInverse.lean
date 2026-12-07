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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2609_24638.Defs

import PaperLib.LinearAlgebra.Matrix.Metzler

/-!
# Neumann Series, Inactive-Edge Invariance, and Exact Block Inverse

This module formalizes the Neumann-series resolvent expansion, the unit centrality of an
inactive edge, and the exact block-upper-triangular inverse of `I - M_L` from Sections 2.3,
3.1, 4, and Appendix A of Bergermann, Gravili, Simoncini, and Stoll (*Edge-based Katz
centralities for spatio-temporal multiplex networks*, `arXiv:2609.24638v2`).

## Main declarations

* `isUnit_one_sub_of_opNorm_lt_one`, `resolvent_eq_tsum_pow`, `katzCentrality_eq_tsum_mulVec`:
  Neumann series `(I - A)⁻¹ = ∑' p, A ^ p` and walk-sum expansion `x = ∑' p, A ^ p *ᵥ 1` for
  `‖A‖ < 1` in the `L∞` operator norm.
* `blockVecEntry_multiplexKatzVec_eq_one_of_row_zero`: unit multiplex Katz centrality `c_ℓ(j) = 1`
  for an edge `j` whose row vanishes in `A_ℓ` and (when `ℓ.1 + 1 < L`) `W_ℓ`.
* `blockChainProd`, `blockInverseFormula`, `isUnit_one_sub_failureAwareSupraMatrix`,
  `resolvent_failureAwareSupraMatrix_eq`, `blockEntry_resolvent_failureAwareSupraMatrix_of_lt`,
  `blockEntry_resolvent_failureAwareSupraMatrix_of_le`,
  `blockEntry_resolvent_failureAwareSupraMatrix_succ_left`, and
  `blockEntry_resolvent_failureAwareSupraMatrix_lastCol_succ_left`: explicit upper-triangular
  block inverse of `I - M_L` and its back-substitution recurrence.
* `resolvent_mul_sub_mul_resolvent`, `resolvent_mul_layerDiff_mul_resolvent`,
  `oddChainProd`, `blockEntry_resolvent_failureAwareSupraMatrix_of_odd_sub`,
  `blockEntry_resolvent_failureAwareSupraMatrix_of_even_sub`, and
  `blockEntry_resolvent_failureAwareSupraMatrix_eq_zero_of_update_eq_zero`: resolvent product
  identities, alternating odd/even telescoping blocks, and zero-`W_m` decoupling.
* `fourBlockSystem_resolvent_blockEntry` and `fourBlockSystem_resolvent_eq`: exact closed-form
  block inverse for a four-layer temporal network.
* `isUnit_one_sub_standardSupraMatrix`, `blockEntry_resolvent_standardSupraMatrix_of_lt`, and
  `blockEntry_resolvent_standardSupraMatrix_of_le`: specialization of the upper-triangular block
  inverse to the standard multiplex matrix `M̃_L`.

## Source correspondence

* **Section 2.2** (`sec:standard_model`, `eq:block_matrix_standard`):
  `isUnit_one_sub_standardSupraMatrix`, `blockEntry_resolvent_standardSupraMatrix_of_lt`,
  `blockEntry_resolvent_standardSupraMatrix_of_le`.
* **Section 3.1** (Neumann series): `isUnit_one_sub_of_opNorm_lt_one`, `resolvent_eq_tsum_pow`,
  `katzCentrality_eq_tsum_mulVec`.
* **Section 2.3** (inactive-edge centrality): `blockVecEntry_multiplexKatzVec_eq_one_of_row_zero`.
* **Proposition 4.1 & Appendix A** (`prop:block_inverse`, `eq:form_upper_triangular_blocks`,
  `proof:block_inverse`): `blockChainProd`, `blockInverseFormula`,
  `isUnit_one_sub_failureAwareSupraMatrix`, `resolvent_failureAwareSupraMatrix_eq`,
  `blockEntry_resolvent_failureAwareSupraMatrix_of_lt`,
  `blockEntry_resolvent_failureAwareSupraMatrix_of_le`,
  `blockEntry_resolvent_failureAwareSupraMatrix_succ_left`,
  `blockEntry_resolvent_failureAwareSupraMatrix_lastCol_succ_left`.
* **Lemma 4.2 & Equation (4.3)** (`lem:inv_prod`, `eq:resolvent_product`):
  `resolvent_mul_sub_mul_resolvent`, `resolvent_mul_layerDiff_mul_resolvent`,
  `blockEntry_resolvent_failureAwareSupraMatrix_of_odd_sub`,
  `blockEntry_resolvent_failureAwareSupraMatrix_of_even_sub`,
  `blockEntry_resolvent_failureAwareSupraMatrix_eq_zero_of_update_eq_zero`.
* **Example 4.3** (`ex:four_block_system`, `eq:4x4_example`):
  `fourBlockSystem_resolvent_blockEntry`, `fourBlockSystem_resolvent_eq`.

## Formalization Notes

* In Lemma 4.2 (`lem:inv_prod`), the prose hypothesis writes `I - (A - W)` while both the
  displayed identity `K(A) W K(A + W) = K(A + W) - K(A)` and its proof use `I - (A + W)`.
  `resolvent_mul_sub_mul_resolvent` assumes `IsUnit (1 - (A + W))` matching the identity.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix Matrix.Norms.Operator

section NeumannSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma nonsing_inv_mul_one_sub {A : Matrix ι ι ℝ} (hunit : IsUnit (1 - A)) :
    resolvent A * (1 - A) = 1 := by
  rw [resolvent_def]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

private lemma mul_one_sub_nonsing_inv {A : Matrix ι ι ℝ} (hunit : IsUnit (1 - A)) :
    (1 - A) * resolvent A = 1 := by
  rw [resolvent_def]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- Invertibility of `I - A` whenever `‖A‖ < 1` in the `L∞` operator norm. -/
theorem isUnit_one_sub_of_opNorm_lt_one {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) :
    IsUnit (1 - A) :=
  Matrix.isUnit_one_sub_of_norm_lt_one hA

/-- Neumann-series expansion `K(A) = (I - A)⁻¹ = ∑' p : ℕ, A ^ p` for `‖A‖ < 1`. -/
theorem resolvent_eq_tsum_pow {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) :
    resolvent A = ∑' p : ℕ, A ^ p := by
  rw [resolvent_def]
  exact Matrix.inv_one_sub_eq_tsum_pow_of_norm_lt_one hA

/-- Walk-sum expansion `x = ∑' p : ℕ, A ^ p *ᵥ 1` of single-layer Katz centrality for `‖A‖ < 1`. -/
theorem katzCentrality_eq_tsum_mulVec {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) :
    katzCentrality A = ∑' p : ℕ, (A ^ p) *ᵥ 1 := by
  have hsum : HasSum (fun p : ℕ ↦ A ^ p) (resolvent A) := by
    rw [resolvent_eq_tsum_pow hA]
    exact (summable_geometric_of_norm_lt_one hA).hasSum
  let f : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun B ↦ B *ᵥ 1
      map_add' := fun B₁ B₂ ↦ Matrix.add_mulVec B₁ B₂ 1
      map_smul' := fun c B ↦ Matrix.smul_mulVec c B 1 }
  have hvec : HasSum (fun p : ℕ ↦ (A ^ p) *ᵥ 1) (resolvent A *ᵥ 1) :=
    hsum.map f.toAddMonoidHom f.continuous_of_finiteDimensional
  rw [katzCentrality_def, hvec.tsum_eq]

end NeumannSeries

section InactiveEdge

/-- If row `j` vanishes in `A_ℓ` and (when `ℓ.1 + 1 < L`) in `W_ℓ`, then the multiplex Katz
centrality entry `c_ℓ(j)` equals `1`. -/
theorem blockVecEntry_multiplexKatzVec_eq_one_of_row_zero
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} {j : ι} {ℓ : Fin L}
    (hzero : ∀ u : ι, A ℓ j u = 0 ∧ (ℓ.1 + 1 < L → W ℓ j u = 0))
    (hunit : IsUnit (1 - failureAwareSupraMatrix A W)) :
    blockVecEntry (multiplexKatzVec (failureAwareSupraMatrix A W)) ℓ j = 1 := by
  set M := failureAwareSupraMatrix A W
  have hspec := congrFun (multiplexKatzVec_spec hunit) (ℓ, j)
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.one_apply] at hspec
  have hmul : (M *ᵥ multiplexKatzVec M) (ℓ, j) = 0 := by
    have hblock := congrFun (blockVecEntry_mulVec M (multiplexKatzVec M) ℓ) j
    simp only [blockVecEntry_apply, Matrix.mulVec, dotProduct, Finset.sum_apply] at hblock
    change ∑ x : Fin L × ι, M (ℓ, j) x * multiplexKatzVec M x = 0
    rw [hblock]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    have hm : blockEntry M ℓ m j u = 0 := by
      simp only [M, blockEntry_failureAwareSupraMatrix]
      split_ifs with h1 h2
      · exact (hzero u).1
      · exact (hzero u).2 (by omega)
      · simp
    rw [hm, zero_mul]
  rw [hmul, sub_zero] at hspec
  rw [blockVecEntry_apply]
  exact hspec

end InactiveEdge

section BlockInverse

/-- Ordered product `∏_{i=k}^{ℓ-1} K(A_i) W_i` for `k ≤ ℓ`, and `1` for `ℓ ≤ k`. -/
noncomputable def blockChainProd {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) (k ℓ : Fin L) : Matrix ι ι ℝ :=
  ((List.range (ℓ.1 - k.1)).map fun d ↦
    if h : k.1 + d < L then resolvent (A ⟨k.1 + d, h⟩) * W ⟨k.1 + d, h⟩ else 1).prod

lemma blockChainProd_def {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) (k ℓ : Fin L) :
    blockChainProd A W k ℓ =
      ((List.range (ℓ.1 - k.1)).map fun d ↦
        if h : k.1 + d < L then resolvent (A ⟨k.1 + d, h⟩) * W ⟨k.1 + d, h⟩ else 1).prod := by
  unfold blockChainProd
  rfl

lemma blockChainProd_of_le {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) {k ℓ : Fin L} (h : ℓ ≤ k) :
    blockChainProd A W k ℓ = 1 := by
  have hsub : ℓ.1 - k.1 = 0 := Nat.sub_eq_zero_of_le h
  simp [blockChainProd_def, hsub]

@[simp]
lemma blockChainProd_self {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) (k : Fin L) :
    blockChainProd A W k k = 1 :=
  blockChainProd_of_le A W le_rfl

private lemma blockChainProd_succ_left {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) {k ℓ : Fin L} (hk : k.1 + 1 < L) (hkl : k < ℓ) :
    blockChainProd A W k ℓ =
      (resolvent (A k) * W k) * blockChainProd A W ⟨k.1 + 1, hk⟩ ℓ := by
  have hsub : ℓ.1 - k.1 = (ℓ.1 - (k.1 + 1)) + 1 := by omega
  rw [blockChainProd_def, hsub, List.range_succ_eq_map, List.map_cons, List.prod_cons,
    blockChainProd_def]
  congr 1
  · simp
  · congr 1
    rw [List.map_map]
    refine List.map_congr_left fun d _ ↦ ?_
    simp only [Function.comp_apply]
    split_ifs with hd hd' hd'
    · rw [show (⟨k.1 + (d + 1), hd⟩ : Fin L) = ⟨k.1 + 1 + d, hd'⟩ from
        Fin.ext (by dsimp only; omega)]
    · omega
    · omega
    · rfl

private lemma blockChainProd_succ_right {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) {k m : Fin L} (hkm : k ≤ m) (hm : m.1 + 1 < L) :
    blockChainProd A W k ⟨m.1 + 1, hm⟩ =
      blockChainProd A W k m * (resolvent (A m) * W m) := by
  have hsub : m.1 + 1 - k.1 = (m.1 - k.1) + 1 := by omega
  rw [blockChainProd_def, hsub, List.range_succ, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, ← blockChainProd_def]
  congr 1
  split_ifs with hlt
  · rw [show (⟨k.1 + (m.1 - k.1), hlt⟩ : Fin L) = m from Fin.ext (by dsimp only; omega)]
  · omega

private lemma blockChainProd_split {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) {k m ℓ : Fin L} (hkm : k ≤ m) (hmℓ : m ≤ ℓ) :
    blockChainProd A W k ℓ = blockChainProd A W k m * blockChainProd A W m ℓ := by
  have hsub : ℓ.1 - k.1 = (m.1 - k.1) + (ℓ.1 - m.1) := by omega
  rw [blockChainProd_def, hsub, List.range_add, List.map_append, List.prod_append,
    ← blockChainProd_def, blockChainProd_def]
  congr 2
  rw [List.map_map]
  refine List.map_congr_left fun d _ ↦ ?_
  simp only [Function.comp_apply]
  split_ifs with hd hd' hd'
  · rw [show (⟨k.1 + ((m.1 - k.1) + d), hd⟩ : Fin L) = ⟨m.1 + d, hd'⟩ from
      Fin.ext (by dsimp only; omega)]
  · omega
  · omega
  · rfl

/-- Candidate upper-triangular block inverse of `I - M_L`, with `(k, ℓ)` block equal to
`(∏_{i=k}^{ℓ-1} K(A_i) W_i) K(A_ℓ)` for `k ≤ ℓ` and `0` otherwise. -/
noncomputable def blockInverseFormula {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) : Matrix (Fin L × ι) (Fin L × ι) ℝ :=
  ofBlocks fun k ℓ ↦ if k ≤ ℓ then blockChainProd A W k ℓ * resolvent (A ℓ) else 0

lemma blockInverseFormula_def {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) :
    blockInverseFormula A W =
      ofBlocks fun k ℓ ↦ if k ≤ ℓ then blockChainProd A W k ℓ * resolvent (A ℓ) else 0 := by
  unfold blockInverseFormula
  rfl

@[simp]
lemma blockEntry_blockInverseFormula {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) (k ℓ : Fin L) :
    blockEntry (blockInverseFormula A W) k ℓ =
      if k ≤ ℓ then blockChainProd A W k ℓ * resolvent (A ℓ) else 0 := by
  simp [blockInverseFormula_def]

@[simp]
lemma blockInverseFormula_apply {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Fin L → Matrix ι ι ℝ) (k ℓ : Fin L) (i j : ι) :
    blockInverseFormula A W (k, i) (ℓ, j) =
      if k ≤ ℓ then (blockChainProd A W k ℓ * resolvent (A ℓ)) i j else 0 := by
  rw [blockInverseFormula_def, ofBlocks_apply]
  split_ifs <;> rfl

/-- Left inverse identity `(I - M_L) X = I` for the explicit block-upper-triangular formula. -/
theorem one_sub_failureAwareSupraMatrix_mul_blockInverseFormula
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m)) :
    (1 - failureAwareSupraMatrix A W) * blockInverseFormula A W = 1 := by
  refine ext_block fun k ℓ ↦ ?_
  rw [blockEntry_mul, blockEntry_one]
  by_cases hk : k.1 + 1 < L
  · let k' : Fin L := ⟨k.1 + 1, hk⟩
    have hne : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; dsimp [k'] at this; omega
    have hsum :
        (∑ m : Fin L,
            blockEntry (1 - failureAwareSupraMatrix A W) k m *
              blockEntry (blockInverseFormula A W) m ℓ) =
          (1 - A k) * blockEntry (blockInverseFormula A W) k ℓ -
            W k * blockEntry (blockInverseFormula A W) k' ℓ := by
      rw [Finset.sum_eq_add k k' hne]
      · simp only [blockEntry_sub, blockEntry_one, ↓reduceIte,
          blockEntry_failureAwareSupraMatrix, hne, k', zero_sub, neg_mul]
        abel
      · rintro m _ ⟨hmk, hmk'⟩
        have hval2 : ¬ k.1 + 1 = m.1 := fun h ↦ hmk' (Fin.ext (by dsimp [k']; omega))
        simp [hmk.symm, hval2]
      · exact fun h ↦ absurd (Finset.mem_univ k) h
      · exact fun h ↦ absurd (Finset.mem_univ k') h
    rw [hsum]
    rcases lt_trichotomy k ℓ with hlt | rfl | hgt
    · have hk'ℓ : k' ≤ ℓ := Nat.succ_le_of_lt hlt
      simp only [blockEntry_blockInverseFormula, le_of_lt hlt, hk'ℓ, ↓reduceIte, ne_of_lt hlt]
      rw [blockChainProd_succ_left A W hk hlt]
      have hL : (1 - A k) * resolvent (A k) = 1 := mul_one_sub_nonsing_inv (hunit k)
      calc (1 - A k) * ((resolvent (A k) * W k) * blockChainProd A W k' ℓ * resolvent (A ℓ)) -
              W k * (blockChainProd A W k' ℓ * resolvent (A ℓ))
          = ((1 - A k) * resolvent (A k)) *
              (W k * (blockChainProd A W k' ℓ * resolvent (A ℓ))) -
              W k * (blockChainProd A W k' ℓ * resolvent (A ℓ)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hL, one_mul, sub_self]
    · have hnot : ¬ k' ≤ k := by change ¬ (k.1 + 1 ≤ k.1); omega
      simp only [blockEntry_blockInverseFormula, le_rfl, hnot, ↓reduceIte,
        blockChainProd_self, one_mul, mul_zero, sub_zero]
      exact mul_one_sub_nonsing_inv (hunit k)
    · have hnot1 : ¬ k ≤ ℓ := not_le.mpr hgt
      have hnot2 : ¬ k' ≤ ℓ := by change ¬ (k.1 + 1 ≤ ℓ.1); omega
      simp [hnot1, hnot2, ne_of_gt hgt]
  · have hsum :
        (∑ m : Fin L,
            blockEntry (1 - failureAwareSupraMatrix A W) k m *
              blockEntry (blockInverseFormula A W) m ℓ) =
          (1 - A k) * blockEntry (blockInverseFormula A W) k ℓ := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        have hval2 : ¬ k.1 + 1 = m.1 := by omega
        simp [hmk.symm, hval2]
      · exact fun h ↦ absurd (Finset.mem_univ k) h
    rw [hsum]
    rcases eq_or_lt_of_le (by omega : ℓ ≤ k) with rfl | hlt
    · simp only [blockEntry_blockInverseFormula, le_rfl, ↓reduceIte,
        blockChainProd_self, one_mul]
      exact mul_one_sub_nonsing_inv (hunit ℓ)
    · simp [not_le.mpr hlt, ne_of_gt hlt]

/-- Right inverse identity `X (I - M_L) = I` for the explicit block-upper-triangular formula. -/
theorem blockInverseFormula_mul_one_sub_failureAwareSupraMatrix
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m)) :
    blockInverseFormula A W * (1 - failureAwareSupraMatrix A W) = 1 := by
  refine ext_block fun k ℓ ↦ ?_
  rw [blockEntry_mul, blockEntry_one]
  by_cases hℓ : 0 < ℓ.1
  · let ℓ' : Fin L := ⟨ℓ.1 - 1, by omega⟩
    have hℓ'_succ : ℓ'.1 + 1 = ℓ.1 := by dsimp [ℓ']; omega
    have hne : ℓ' ≠ ℓ := fun h ↦ by have := congrArg Fin.val h; omega
    have hsum :
        (∑ m : Fin L,
            blockEntry (blockInverseFormula A W) k m *
              blockEntry (1 - failureAwareSupraMatrix A W) m ℓ) =
          blockEntry (blockInverseFormula A W) k ℓ * (1 - A ℓ) -
            blockEntry (blockInverseFormula A W) k ℓ' * W ℓ' := by
      rw [Finset.sum_eq_add ℓ' ℓ hne]
      · simp only [blockEntry_sub, blockEntry_one, ↓reduceIte,
          blockEntry_failureAwareSupraMatrix, hne, hℓ'_succ, zero_sub, mul_neg]
        abel
      · rintro m _ ⟨hmℓ', hmℓ⟩
        have hval2 : ¬ m.1 + 1 = ℓ.1 := fun h ↦ hmℓ' (Fin.ext (by dsimp [ℓ']; omega))
        simp [hmℓ, hval2]
      · exact fun h ↦ absurd (Finset.mem_univ ℓ') h
      · exact fun h ↦ absurd (Finset.mem_univ ℓ) h
    rw [hsum]
    rcases lt_trichotomy k ℓ with hlt | rfl | hgt
    · have hkℓ' : k ≤ ℓ' := by change k.1 ≤ ℓ.1 - 1; omega
      have hℓ_eq : (⟨ℓ'.1 + 1, by omega⟩ : Fin L) = ℓ := Fin.ext hℓ'_succ
      simp only [blockEntry_blockInverseFormula, le_of_lt hlt, hkℓ', ↓reduceIte, ne_of_lt hlt]
      have hsplit :
          blockChainProd A W k ℓ = blockChainProd A W k ℓ' * (resolvent (A ℓ') * W ℓ') := by
        conv_lhs => rw [← hℓ_eq]
        exact blockChainProd_succ_right A W hkℓ' (by omega)
      rw [hsplit]
      have hR : resolvent (A ℓ) * (1 - A ℓ) = 1 := nonsing_inv_mul_one_sub (hunit ℓ)
      calc (blockChainProd A W k ℓ' * (resolvent (A ℓ') * W ℓ') * resolvent (A ℓ)) * (1 - A ℓ) -
              (blockChainProd A W k ℓ' * resolvent (A ℓ')) * W ℓ'
          = (blockChainProd A W k ℓ' * resolvent (A ℓ') * W ℓ') *
              (resolvent (A ℓ) * (1 - A ℓ)) -
              blockChainProd A W k ℓ' * resolvent (A ℓ') * W ℓ' := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hR, mul_one, sub_self]
    · have hnot : ¬ k ≤ ℓ' := by change ¬ (k.1 ≤ k.1 - 1); omega
      simp only [blockEntry_blockInverseFormula, le_rfl, hnot, ↓reduceIte,
        blockChainProd_self, one_mul, zero_mul, sub_zero]
      exact nonsing_inv_mul_one_sub (hunit k)
    · have hnot1 : ¬ k ≤ ℓ := not_le.mpr hgt
      have hnot2 : ¬ k ≤ ℓ' := by change ¬ (k.1 ≤ ℓ.1 - 1); omega
      simp [hnot1, hnot2, ne_of_gt hgt]
  · have hℓ0 : ℓ.1 = 0 := by omega
    have hsum :
        (∑ m : Fin L,
            blockEntry (blockInverseFormula A W) k m *
              blockEntry (1 - failureAwareSupraMatrix A W) m ℓ) =
          blockEntry (blockInverseFormula A W) k ℓ * (1 - A ℓ) := by
      rw [Finset.sum_eq_single ℓ]
      · simp
      · intro m _ hmℓ
        have hval2 : ¬ m.1 + 1 = ℓ.1 := by omega
        simp [hmℓ, hval2]
      · exact fun h ↦ absurd (Finset.mem_univ ℓ) h
    rw [hsum]
    have hkℓ : k ≤ ℓ ↔ k = ℓ := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
    by_cases hkeq : k = ℓ
    · subst hkeq
      simp only [blockEntry_blockInverseFormula, le_rfl, ↓reduceIte,
        blockChainProd_self, one_mul]
      exact nonsing_inv_mul_one_sub (hunit k)
    · have hnot : ¬ k ≤ ℓ := fun h ↦ hkeq (hkℓ.mp h)
      simp [hnot, hkeq]

/-- Nonsingularity of `I - M_L` whenever `I - A_m` is nonsingular in every layer `m`. -/
theorem isUnit_one_sub_failureAwareSupraMatrix
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m)) :
    IsUnit (1 - failureAwareSupraMatrix A W) :=
  ⟨⟨1 - failureAwareSupraMatrix A W, blockInverseFormula A W,
    one_sub_failureAwareSupraMatrix_mul_blockInverseFormula hunit,
    blockInverseFormula_mul_one_sub_failureAwareSupraMatrix hunit⟩, rfl⟩

/-- Closed-form resolvent `K(M_L) = (I - M_L)⁻¹` as the upper-triangular block matrix
`blockInverseFormula A W`. -/
theorem resolvent_failureAwareSupraMatrix_eq
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m)) :
    resolvent (failureAwareSupraMatrix A W) = blockInverseFormula A W := by
  have hL := nonsing_inv_mul_one_sub (isUnit_one_sub_failureAwareSupraMatrix (W := W) hunit)
  have hR := one_sub_failureAwareSupraMatrix_mul_blockInverseFormula (W := W) hunit
  rw [← mul_one (resolvent (failureAwareSupraMatrix A W)), ← hR, ← Matrix.mul_assoc, hL, one_mul]

/-- Strictly lower-triangular blocks `X_{k, ℓ}` (`ℓ < k`) of `K(M_L)` vanish. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_of_lt
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    {k ℓ : Fin L} (h : ℓ < k) :
    blockEntry (resolvent (failureAwareSupraMatrix A W)) k ℓ = 0 := by
  rw [resolvent_failureAwareSupraMatrix_eq hunit, blockEntry_blockInverseFormula,
    ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)]

/-- Upper-triangular blocks `X_{k, ℓ}` (`k ≤ ℓ`) of `K(M_L)` equal
`(∏_{i=k}^{ℓ-1} K(A_i) W_i) K(A_ℓ)`. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_of_le
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    {k ℓ : Fin L} (h : k ≤ ℓ) :
    blockEntry (resolvent (failureAwareSupraMatrix A W)) k ℓ =
      blockChainProd A W k ℓ * resolvent (A ℓ) := by
  rw [resolvent_failureAwareSupraMatrix_eq hunit, blockEntry_blockInverseFormula,
    ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Back-substitution recurrence `X_{k, ℓ} = K(A_k) W_k X_{k+1, ℓ}` for `k < ℓ`. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_succ_left
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    {k ℓ : Fin L} (hk : k.1 + 1 < L) (hkl : k < ℓ) :
    blockEntry (resolvent (failureAwareSupraMatrix A W)) k ℓ =
      (resolvent (A k) * W k) *
        blockEntry (resolvent (failureAwareSupraMatrix A W)) ⟨k.1 + 1, hk⟩ ℓ := by
  rw [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (le_of_lt hkl),
    blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (Nat.succ_le_of_lt hkl),
    blockChainProd_succ_left A W hk hkl, Matrix.mul_assoc]

/-- Last-column back-substitution recurrence `X_{k, L-1} = K(A_k) W_k X_{k+1, L-1}` for
`k + 1 < L`. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_lastCol_succ_left
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    {k : ℕ} (hk : k + 1 < L) :
    blockEntry (resolvent (failureAwareSupraMatrix A W)) ⟨k, by omega⟩ ⟨L - 1, by omega⟩ =
      (resolvent (A ⟨k, by omega⟩) * W ⟨k, by omega⟩) *
        blockEntry (resolvent (failureAwareSupraMatrix A W)) ⟨k + 1, hk⟩ ⟨L - 1, by omega⟩ :=
  blockEntry_resolvent_failureAwareSupraMatrix_succ_left hunit hk
    (show (⟨k, by omega⟩ : Fin L) < ⟨L - 1, by omega⟩ by change k < L - 1; omega)

end BlockInverse

section ResolventProductAndAlternating

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Resolvent identity `K(A) W K(A + W) = K(A + W) - K(A)`. -/
theorem resolvent_mul_sub_mul_resolvent {A W : Matrix ι ι ℝ}
    (hA : IsUnit (1 - A)) (hAW : IsUnit (1 - (A + W))) :
    resolvent A * W * resolvent (A + W) = resolvent (A + W) - resolvent A := by
  calc resolvent A * W * resolvent (A + W)
      = resolvent A * ((1 - A) - (1 - (A + W))) * resolvent (A + W) := by
          congr 2
          abel
    _ = (resolvent A * (1 - A)) * resolvent (A + W) -
          resolvent A * ((1 - (A + W)) * resolvent (A + W)) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
    _ = resolvent (A + W) - resolvent A := by
          rw [nonsing_inv_mul_one_sub hA, mul_one_sub_nonsing_inv hAW, one_mul, mul_one]

/-- Adjacent-layer resolvent identity `K(A_m) W_m K(A_{m+1}) = K(A_{m+1}) - K(A_m)` when
`A_m + W_m = A_{m+1}`. -/
theorem resolvent_mul_layerDiff_mul_resolvent {L : ℕ}
    {A W : Fin L → Matrix ι ι ℝ} {m : ℕ} (hm : m + 1 < L)
    (hAW : A ⟨m, by omega⟩ + W ⟨m, by omega⟩ = A ⟨m + 1, hm⟩)
    (h1 : IsUnit (1 - A ⟨m, by omega⟩)) (h2 : IsUnit (1 - A ⟨m + 1, hm⟩)) :
    resolvent (A ⟨m, by omega⟩) * W ⟨m, by omega⟩ * resolvent (A ⟨m + 1, hm⟩) =
      resolvent (A ⟨m + 1, hm⟩) - resolvent (A ⟨m, by omega⟩) := by
  rw [← hAW] at h2 ⊢
  exact resolvent_mul_sub_mul_resolvent h1 h2

/-- Ordered product `∏_{i=1}^r W_{k+2i-1} (K(A_{k+2i+1}) - K(A_{k+2i}))` appearing in the
odd-distance off-diagonal blocks of `K(M_L)`. -/
noncomputable def oddChainProd {L : ℕ} (A W : Fin L → Matrix ι ι ℝ) (k : Fin L) (r : ℕ) :
    Matrix ι ι ℝ :=
  ((List.range r).map fun j ↦
    if h : k.1 + 2 * j + 3 < L then
      W ⟨k.1 + 2 * j + 1, by omega⟩ *
        (resolvent (A ⟨k.1 + 2 * j + 3, h⟩) - resolvent (A ⟨k.1 + 2 * j + 2, by omega⟩))
    else 1).prod

lemma oddChainProd_def {L : ℕ} (A W : Fin L → Matrix ι ι ℝ) (k : Fin L) (r : ℕ) :
    oddChainProd A W k r =
      ((List.range r).map fun j ↦
        if h : k.1 + 2 * j + 3 < L then
          W ⟨k.1 + 2 * j + 1, by omega⟩ *
            (resolvent (A ⟨k.1 + 2 * j + 3, h⟩) - resolvent (A ⟨k.1 + 2 * j + 2, by omega⟩))
        else 1).prod := by
  unfold oddChainProd
  rfl

@[simp]
lemma oddChainProd_zero {L : ℕ} (A W : Fin L → Matrix ι ι ℝ) (k : Fin L) :
    oddChainProd A W k 0 = 1 := by
  simp [oddChainProd_def]

private lemma oddChainProd_succ_left {L : ℕ} (A W : Fin L → Matrix ι ι ℝ)
    {k : Fin L} {r : ℕ} (hk : k.1 + 3 < L) :
    oddChainProd A W k (r + 1) =
      W ⟨k.1 + 1, by omega⟩ *
        (resolvent (A ⟨k.1 + 3, hk⟩) - resolvent (A ⟨k.1 + 2, by omega⟩)) *
        oddChainProd A W ⟨k.1 + 2, by omega⟩ r := by
  rw [oddChainProd_def, List.range_succ_eq_map, List.map_cons, List.prod_cons, oddChainProd_def]
  congr 1
  · split_ifs with hlt
    · simp only [Nat.mul_zero, Nat.add_zero]
    · omega
  · congr 1
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply]
    split_ifs with hj hj' hj'
    · rw [show (⟨k.1 + 2 * (j + 1) + 1, by omega⟩ : Fin L) =
            ⟨(⟨k.1 + 2, by omega⟩ : Fin L).1 + 2 * j + 1, by dsimp only; omega⟩ from
          Fin.ext (by dsimp only; omega),
        show (⟨k.1 + 2 * (j + 1) + 3, hj⟩ : Fin L) =
            ⟨(⟨k.1 + 2, by omega⟩ : Fin L).1 + 2 * j + 3, hj'⟩ from
          Fin.ext (by dsimp only; omega),
        show (⟨k.1 + 2 * (j + 1) + 2, by omega⟩ : Fin L) =
            ⟨(⟨k.1 + 2, by omega⟩ : Fin L).1 + 2 * j + 2, by dsimp only; omega⟩ from
          Fin.ext (by dsimp only; omega)]
    · omega
    · omega
    · rfl

/-- Alternating telescoping formula for blocks `X_{k, ℓ}` of `K(M_L)` when `ℓ - k` is odd. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_of_odd_sub {L : ℕ}
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    (hdiff : ∀ (m : ℕ) (hm : m + 1 < L), A ⟨m, by omega⟩ + W ⟨m, by omega⟩ = A ⟨m + 1, hm⟩)
    {k ℓ : Fin L} (hkl : k < ℓ) (hodd : Odd (ℓ.1 - k.1)) :
    blockEntry (resolvent (failureAwareSupraMatrix A W)) k ℓ =
      (resolvent (A ⟨k.1 + 1, by omega⟩) - resolvent (A k)) *
        oddChainProd A W k ((ℓ.1 - k.1 - 1) / 2) := by
  obtain ⟨r, hr⟩ := hodd
  induction r generalizing k with
  | zero =>
    have hk1_lt : k.1 + 1 < L := by omega
    have hℓ_eq : ℓ = ⟨k.1 + 1, hk1_lt⟩ := Fin.ext (by dsimp only; omega)
    rw [show (ℓ.1 - k.1 - 1) / 2 = 0 by omega, oddChainProd_zero, mul_one,
      blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (le_of_lt hkl),
      blockChainProd_succ_left A W hk1_lt hkl,
      blockChainProd_of_le A W (by rw [hℓ_eq]), mul_one, ← hℓ_eq]
    have hstep := resolvent_mul_layerDiff_mul_resolvent hk1_lt
      (hdiff k.1 hk1_lt) (hunit k) (hunit ⟨k.1 + 1, hk1_lt⟩)
    rw [show (⟨k.1, by omega⟩ : Fin L) = k from Fin.ext rfl, ← hℓ_eq] at hstep
    exact hstep
  | succ r ih =>
    have hk1_lt : k.1 + 1 < L := by omega
    have hk2 : k.1 + 2 < L := by omega
    have hk3 : k.1 + 3 < L := by omega
    let k1 : Fin L := ⟨k.1 + 1, hk1_lt⟩
    let k2 : Fin L := ⟨k.1 + 2, hk2⟩
    have hk1_ℓ : k1 < ℓ := by change k.1 + 1 < ℓ.1; omega
    have hk2_ℓ : k2 < ℓ := by change k.1 + 2 < ℓ.1; omega
    have hr_div : (ℓ.1 - k.1 - 1) / 2 = r + 1 := by omega
    have hsub2 : ℓ.1 - k2.1 = 2 * r + 1 := by change ℓ.1 - (k.1 + 2) = 2 * r + 1; omega
    have hr_div2 : (ℓ.1 - k2.1 - 1) / 2 = r := by change (ℓ.1 - (k.1 + 2) - 1) / 2 = r; omega
    have hrec1 := blockEntry_resolvent_failureAwareSupraMatrix_succ_left
      (A := A) (W := W) hunit hk1_lt hkl
    have hrec2 := blockEntry_resolvent_failureAwareSupraMatrix_succ_left
      (A := A) (W := W) hunit hk2 hk1_ℓ
    have hih := ih hk2_ℓ hsub2
    rw [hr_div, oddChainProd_succ_left A W hk3, hrec1]
    change (resolvent (A k) * W k) *
        blockEntry (resolvent (failureAwareSupraMatrix A W)) k1 ℓ =
      (resolvent (A k1) - resolvent (A k)) *
        (W k1 * (resolvent (A ⟨k2.1 + 1, by omega⟩) - resolvent (A k2)) * oddChainProd A W k2 r)
    rw [hrec2, hih, hr_div2]
    have hstep := resolvent_mul_layerDiff_mul_resolvent hk1_lt
      (hdiff k.1 hk1_lt) (hunit k) (hunit k1)
    rw [show (⟨k.1, by omega⟩ : Fin L) = k from Fin.ext rfl] at hstep
    calc (resolvent (A k) * W k) *
            ((resolvent (A k1) * W k1) *
              ((resolvent (A ⟨k2.1 + 1, by omega⟩) - resolvent (A k2)) *
                oddChainProd A W k2 r))
        = ((resolvent (A k) * W k * resolvent (A k1)) * W k1) *
            ((resolvent (A ⟨k2.1 + 1, by omega⟩) - resolvent (A k2)) *
              oddChainProd A W k2 r) := by simp only [Matrix.mul_assoc]
      _ = (resolvent (A k1) - resolvent (A k)) *
            (W k1 * (resolvent (A ⟨k2.1 + 1, by omega⟩) - resolvent (A k2)) *
              oddChainProd A W k2 r) := by
            dsimp only [k1]
            rw [hstep]
            simp only [Matrix.mul_assoc]

/-- Alternating telescoping formula for blocks `X_{k, ℓ}` of `K(M_L)` when `ℓ - k` is even and
positive, combining the recurrence `X_{k, ℓ} = K(A_k) W_k X_{k+1, ℓ}` with the odd-distance
telescoping formula for `X_{k+1, ℓ}`. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_of_even_sub {L : ℕ}
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    (hdiff : ∀ (m : ℕ) (hm : m + 1 < L), A ⟨m, by omega⟩ + W ⟨m, by omega⟩ = A ⟨m + 1, hm⟩)
    {k ℓ : Fin L} (hkl : k < ℓ) (heven : Even (ℓ.1 - k.1)) :
    blockEntry (resolvent (failureAwareSupraMatrix A W)) k ℓ =
      (resolvent (A k) * W k) *
        ((resolvent (A ⟨k.1 + 2, by obtain ⟨m, hm⟩ := heven; omega⟩) -
            resolvent (A ⟨k.1 + 1, by omega⟩)) *
          oddChainProd A W ⟨k.1 + 1, by omega⟩ ((ℓ.1 - k.1 - 2) / 2)) := by
  obtain ⟨m, hm⟩ := heven
  have hm_pos : 0 < m := by omega
  have hk1_lt : k.1 + 1 < L := by omega
  let k1 : Fin L := ⟨k.1 + 1, hk1_lt⟩
  have hk1_ℓ : k1 < ℓ := by change k.1 + 1 < ℓ.1; omega
  have hodd : Odd (ℓ.1 - k1.1) := ⟨m - 1, by dsimp [k1]; omega⟩
  rw [blockEntry_resolvent_failureAwareSupraMatrix_succ_left hunit hk1_lt hkl,
    blockEntry_resolvent_failureAwareSupraMatrix_of_odd_sub hunit hdiff hk1_ℓ hodd]
  have hdiv : (ℓ.1 - k1.1 - 1) / 2 = (ℓ.1 - k.1 - 2) / 2 := by dsimp [k1]; omega
  rw [hdiv]

/-- Zero-update decoupling: if `W_m = 0` for some layer `m` with `k ≤ m < ℓ`, then the `(k, ℓ)`
block of `K(M_L)` vanishes. -/
theorem blockEntry_resolvent_failureAwareSupraMatrix_eq_zero_of_update_eq_zero {L : ℕ}
    {A W : Fin L → Matrix ι ι ℝ} (hunit : ∀ j : Fin L, IsUnit (1 - A j))
    {k m ℓ : Fin L} (hkm : k ≤ m) (hmℓ : m < ℓ) (hWm : W m = 0) :
    blockEntry (resolvent (failureAwareSupraMatrix A W)) k ℓ = 0 := by
  rw [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (le_trans hkm (le_of_lt hmℓ)),
    blockChainProd_split A W hkm (le_of_lt hmℓ),
    blockChainProd_succ_left A W (by omega) hmℓ, hWm]
  simp

end ResolventProductAndAlternating

section StandardModelInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonsingularity of `I - M̃_L` whenever `I - A_m` is nonsingular in every layer `m`. -/
theorem isUnit_one_sub_standardSupraMatrix {L : ℕ}
    {A : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m)) :
    IsUnit (1 - standardSupraMatrix A) := by
  rw [standardSupraMatrix_def]
  exact isUnit_one_sub_failureAwareSupraMatrix hunit

/-- Strictly lower-triangular blocks `ℓ < k` of `K(M̃_L)` vanish. -/
theorem blockEntry_resolvent_standardSupraMatrix_of_lt {L : ℕ}
    {A : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    {k ℓ : Fin L} (h : ℓ < k) :
    blockEntry (resolvent (standardSupraMatrix A)) k ℓ = 0 := by
  rw [standardSupraMatrix_def]
  exact blockEntry_resolvent_failureAwareSupraMatrix_of_lt hunit h

/-- Upper-triangular blocks `(k, ℓ)` (`k ≤ ℓ`) of `K(M̃_L)` equal the contiguous resolvent
product `∏_{i=k}^{ℓ} K(A_i)` when all inter-layer coupling blocks equal the identity. -/
theorem blockEntry_resolvent_standardSupraMatrix_of_le {L : ℕ}
    {A : Fin L → Matrix ι ι ℝ} (hunit : ∀ m : Fin L, IsUnit (1 - A m))
    {k ℓ : Fin L} (h : k ≤ ℓ) :
    blockEntry (resolvent (standardSupraMatrix A)) k ℓ =
      ((List.range (ℓ.1 - k.1 + 1)).map fun d ↦
        if hd : k.1 + d < L then resolvent (A ⟨k.1 + d, hd⟩) else 1).prod := by
  rw [standardSupraMatrix_def,
    blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit h, blockChainProd_def,
    List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  have hlt : k.1 + (ℓ.1 - k.1) < L := by have := ℓ.isLt; omega
  have hidx : (⟨k.1 + (ℓ.1 - k.1), hlt⟩ : Fin L) = ℓ := Fin.ext (by dsimp only; omega)
  congr 1
  · congr 1
    refine List.map_congr_left fun d _ ↦ ?_
    split_ifs <;> simp
  · simp [hlt, hidx]

end StandardModelInverse

section FourBlockExample

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form `(k, ℓ)` block of `K(M_4)` for a four-layer temporal network with
`A_m + W_m = A_{m+1}`. -/
theorem fourBlockSystem_resolvent_blockEntry
    {A W : Fin 4 → Matrix ι ι ℝ} (hunit : ∀ m : Fin 4, IsUnit (1 - A m))
    (hdiff : ∀ (m : ℕ) (hm : m < 3), A ⟨m, by omega⟩ + W ⟨m, by omega⟩ = A ⟨m + 1, by omega⟩)
    (k ℓ : Fin 4) :
    blockEntry (resolvent (failureAwareSupraMatrix A W)) k ℓ =
      match k.1, ℓ.1 with
      | 0, 0 => resolvent (A 0)
      | 0, 1 => resolvent (A 1) - resolvent (A 0)
      | 0, 2 => resolvent (A 0) * W 0 * (resolvent (A 2) - resolvent (A 1))
      | 0, 3 => (resolvent (A 1) - resolvent (A 0)) * W 1 * (resolvent (A 3) - resolvent (A 2))
      | 1, 1 => resolvent (A 1)
      | 1, 2 => resolvent (A 2) - resolvent (A 1)
      | 1, 3 => resolvent (A 1) * W 1 * (resolvent (A 3) - resolvent (A 2))
      | 2, 2 => resolvent (A 2)
      | 2, 3 => resolvent (A 3) - resolvent (A 2)
      | 3, 3 => resolvent (A 3)
      | _, _ => 0 := by
  have h01 : resolvent (A 0) * W 0 * resolvent (A 1) = resolvent (A 1) - resolvent (A 0) :=
    resolvent_mul_layerDiff_mul_resolvent (by omega : 0 + 1 < 4)
      (hdiff 0 (by omega)) (hunit 0) (hunit 1)
  have h12 : resolvent (A 1) * W 1 * resolvent (A 2) = resolvent (A 2) - resolvent (A 1) :=
    resolvent_mul_layerDiff_mul_resolvent (by omega : 1 + 1 < 4)
      (hdiff 1 (by omega)) (hunit 1) (hunit 2)
  have h23 : resolvent (A 2) * W 2 * resolvent (A 3) = resolvent (A 3) - resolvent (A 2) :=
    resolvent_mul_layerDiff_mul_resolvent (by omega : 2 + 1 < 4)
      (hdiff 2 (by omega)) (hunit 2) (hunit 3)
  fin_cases k <;> fin_cases ℓ <;> dsimp only
  · simp [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (le_rfl)]
  · simpa [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (by decide : (0 : Fin 4) ≤ 1),
      blockChainProd_def, List.range_succ, Matrix.mul_assoc] using h01
  · change blockEntry (resolvent (failureAwareSupraMatrix A W)) 0 2 = _
    rw [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (by decide : (0 : Fin 4) ≤ 2),
      show blockChainProd A W 0 2 * resolvent (A 2) =
          resolvent (A 0) * W 0 * (resolvent (A 1) * W 1 * resolvent (A 2)) by
        simp [blockChainProd_def, List.range_succ, Matrix.mul_assoc], h12]
    rfl
  · change blockEntry (resolvent (failureAwareSupraMatrix A W)) 0 3 = _
    rw [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (by decide : (0 : Fin 4) ≤ 3),
      show blockChainProd A W 0 3 * resolvent (A 3) =
          (resolvent (A 0) * W 0 * resolvent (A 1)) * W 1 *
            (resolvent (A 2) * W 2 * resolvent (A 3)) by
        simp [blockChainProd_def, List.range_succ, Matrix.mul_assoc], h01, h23]
    rfl
  · exact blockEntry_resolvent_failureAwareSupraMatrix_of_lt hunit (by decide)
  · simp [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (le_rfl)]
  · simpa [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (by decide : (1 : Fin 4) ≤ 2),
      blockChainProd_def, List.range_succ, Matrix.mul_assoc] using h12
  · change blockEntry (resolvent (failureAwareSupraMatrix A W)) 1 3 = _
    rw [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (by decide : (1 : Fin 4) ≤ 3),
      show blockChainProd A W 1 3 * resolvent (A 3) =
          resolvent (A 1) * W 1 * (resolvent (A 2) * W 2 * resolvent (A 3)) by
        simp [blockChainProd_def, List.range_succ, Matrix.mul_assoc], h23]
    rfl
  · exact blockEntry_resolvent_failureAwareSupraMatrix_of_lt hunit (by decide)
  · exact blockEntry_resolvent_failureAwareSupraMatrix_of_lt hunit (by decide)
  · simp [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (le_rfl)]
  · simpa [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (by decide : (2 : Fin 4) ≤ 3),
      blockChainProd_def, List.range_succ, Matrix.mul_assoc] using h23
  · exact blockEntry_resolvent_failureAwareSupraMatrix_of_lt hunit (by decide)
  · exact blockEntry_resolvent_failureAwareSupraMatrix_of_lt hunit (by decide)
  · exact blockEntry_resolvent_failureAwareSupraMatrix_of_lt hunit (by decide)
  · simp [blockEntry_resolvent_failureAwareSupraMatrix_of_le hunit (le_rfl)]

/-- Full `4 × 4` block-matrix identity for `K(M_4)`. -/
theorem fourBlockSystem_resolvent_eq
    {A W : Fin 4 → Matrix ι ι ℝ} (hunit : ∀ m : Fin 4, IsUnit (1 - A m))
    (hdiff : ∀ (m : ℕ) (hm : m < 3), A ⟨m, by omega⟩ + W ⟨m, by omega⟩ = A ⟨m + 1, by omega⟩) :
    resolvent (failureAwareSupraMatrix A W) =
      ofBlocks fun k ℓ ↦
        match k.1, ℓ.1 with
        | 0, 0 => resolvent (A 0)
        | 0, 1 => resolvent (A 1) - resolvent (A 0)
        | 0, 2 => resolvent (A 0) * W 0 * (resolvent (A 2) - resolvent (A 1))
        | 0, 3 => (resolvent (A 1) - resolvent (A 0)) * W 1 * (resolvent (A 3) - resolvent (A 2))
        | 1, 1 => resolvent (A 1)
        | 1, 2 => resolvent (A 2) - resolvent (A 1)
        | 1, 3 => resolvent (A 1) * W 1 * (resolvent (A 3) - resolvent (A 2))
        | 2, 2 => resolvent (A 2)
        | 2, 3 => resolvent (A 3) - resolvent (A 2)
        | 3, 3 => resolvent (A 3)
        | _, _ => 0 := by
  refine ext_block fun k ℓ ↦ ?_
  rw [blockEntry_ofBlocks]
  exact fourBlockSystem_resolvent_blockEntry hunit hdiff k ℓ

end FourBlockExample

end Papers.arxiv_2609_24638
