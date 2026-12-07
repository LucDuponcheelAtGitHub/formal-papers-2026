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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2609_24638.BlockChainDecay
public import Papers.arxiv_2609_24638.BlockInverse
public import Papers.arxiv_2609_24638.EntryDecay
public import Papers.arxiv_2609_24638.ResolventDecay
public import Papers.arxiv_2609_24638.TelescopedFactors

/-!
# Telescoped Exponential Block Decay for Failure-Aware Multiplex Katz Centrality

This module formalizes the telescoped resolvent block decay bound of Proposition 4.7
(`prop:block_decay`, Equation `(4.8)`) from Section 4 of Bergermann, Gravili, Simoncini, and Stoll
(*Edge-based Katz centralities for spatio-temporal multiplex networks*, `arXiv:2609.24638v2`),
verified under standard Lean axioms.

Under the paper's standing inter-layer assumption `W_m = A_{m+1} - A_m`, repeated application of
Equation `(4.3)` (`K(A_m) W_m K(A_{m+1}) = K(A_{m+1}) - K(A_m)`) telescopes alternating pairs of
factors in `X_{k,ℓ}`. Combining the Chebyshev `H^{-1/2}` and rank-1 Schur operator bounds from
`TelescopedFactors` reduces the growth exponent of `(2 (1 + α g_max) C)` from `ℓ - k - 1`
(Appendix B) to `(ℓ + 1) / 2` (1-based `ℓ_1 / 2`).

## Main declarations

* `propBlockDecayPrefactor`: prefactor
  `(1 / (1 - c_α)) * (2 * (1 + α * g_max) * C) ^ ((ℓ + 1) / 2) * c_max` in Proposition 4.7.
* `blockProductChain_eq_telescoped_odd` and `blockProductChain_eq_telescoped_even`: algebraic
  telescoping identities for `X_{k,ℓ}` when `W_m = A_{m+1} - A_m`.
* `blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff` and
  `blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff_odd`: Proposition 4.7 decay bound
  with exponent `(ℓ + 1) / 2` (and integer `(ℓ + 1) / 2` when `ℓ % 2 = 1`) for general
  chains with `W_m = A_{m+1} - A_m`.
* `maskedBlockProductChain_mulVec_one_euclidNorm_le_prop47`,
  `maskedSupraMatrix_resolvent_blockEntry_mulVec_one_euclidNorm_le_prop47`, and `prop_block_decay`:
  Proposition 4.7 directly on the `(k, ℓ)` block of `K(M_L)` and its masked-network
  specialization `A_n = α D_n Ã D_n`.
* `nonvacuity_prop_block_decay`: unconditional 6-layer (`k = 0, ℓ = 5`) alternating downdate/update
  witness on `P_3` where `ℓ - k - 1 = 4 > 3 = (ℓ + 1) / 2` and `α g_max > c_α`.

## Source correspondence

* **Section 4, Equation (4.3)** (`eq:resolvent_product`, `main.tex:395-410`):
  `blockProductChain_eq_telescoped_odd`, `blockProductChain_eq_telescoped_even`.
* **Section 4, Proposition 4.7** (`prop:block_decay`, Equation `(4.8)`, `main.tex:528-535`):
  `propBlockDecayPrefactor`, `blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff`,
  `blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff_odd`,
  `maskedBlockProductChain_mulVec_one_euclidNorm_le_prop47`,
  `maskedSupraMatrix_resolvent_blockEntry_mulVec_one_euclidNorm_le_prop47`, `prop_block_decay`,
  and `nonvacuity_prop_block_decay`.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section TelescopingIdentities

/-- Proposition 4.7 telescoped block decay prefactor
`(1 / (1 - c_α)) * (2 * (1 + α * g_max) * decayConst c_α) ^ (((ℓ : ℝ) + 1) / 2) * c_max`. -/
noncomputable def propBlockDecayPrefactor (cα α : ℝ) (gmax ℓ : ℕ) (cmax : ℝ) : ℝ :=
  (1 / (1 - cα)) * (2 * (1 + α * (gmax : ℝ)) * decayConst cα) ^ (((ℓ : ℝ) + 1) / 2) * cmax

lemma propBlockDecayPrefactor_def (cα α : ℝ) (gmax ℓ : ℕ) (cmax : ℝ) :
    propBlockDecayPrefactor cα α gmax ℓ cmax =
      (1 / (1 - cα)) * (2 * (1 + α * (gmax : ℝ)) * decayConst cα) ^ (((ℓ : ℝ) + 1) / 2) *
        cmax := by
  rfl

private lemma resolvent_mul_layerDiff_mul_resolvent_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) (m : ℕ) (h1 : IsUnit (1 - A m)) (h2 : IsUnit (1 - A (m + 1))) :
    resolvent (A m) * layerDiffMatrix A m * resolvent (A (m + 1)) =
      resolvent (A (m + 1)) - resolvent (A m) := by
  have hstep : A m + layerDiffMatrix A m = A (m + 1) := by
    rw [layerDiffMatrix_def]; abel
  rw [← hstep] at h2 ⊢
  exact resolvent_mul_sub_mul_resolvent h1 h2

private lemma blockProductChain_split_right_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : ℕ → Matrix ι ι ℝ) {k ℓ : ℕ} (hkl : k ≤ ℓ) :
    blockProductChain A W k ℓ * W ℓ * resolvent (A (ℓ + 1)) * W (ℓ + 1) * resolvent (A (ℓ + 2)) =
      blockProductChain A W k (ℓ + 2) := by
  have h1 : blockProductChain A W k (ℓ + 1) =
      blockProductChain A W k ℓ * W ℓ * resolvent (A (ℓ + 1)) := by
    rw [blockProductChain_def, blockProductChain_def, show ℓ + 1 - k = (ℓ - k) + 1 by omega,
      List.range'_concat, Nat.one_mul, show k + (ℓ - k) = ℓ by omega, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]
    simp only [Matrix.mul_assoc]
  have h2 : blockProductChain A W k (ℓ + 2) =
      blockProductChain A W k (ℓ + 1) * W (ℓ + 1) * resolvent (A (ℓ + 2)) := by
    rw [blockProductChain_def, blockProductChain_def, show ℓ + 2 - k = (ℓ + 1 - k) + 1 by omega,
      List.range'_concat, Nat.one_mul, show k + (ℓ + 1 - k) = ℓ + 1 by omega, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]
    simp only [Matrix.mul_assoc]
  rw [h2, h1]

private lemma telescoped_step_collapse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (hunit : ∀ n, IsUnit (1 - A n))
    (p : ℕ)
    (hWp1_diff : W (p + 1) = layerDiffMatrix A (p + 1))
    (hWp1_rank2 : W (p + 1) = singleEdgeRankTwoUpdate (s (p + 1)) (B (p + 1)) (idx (p + 1)))
    (hWp2_rank2 : W (p + 2) = singleEdgeRankTwoUpdate (s (p + 2)) (B (p + 2)) (idx (p + 2)))
    (hWp3_rank2 : W (p + 3) = singleEdgeRankTwoUpdate (s (p + 3)) (B (p + 3)) (idx (p + 3))) :
    coreInteractionMatrix A B s idx p * (rankTwoRightFactor (B (p + 1)) (idx (p + 1)))ᵀ *
        resolvent (A (p + 2)) * W (p + 2) * resolvent (A (p + 3)) * W (p + 3) *
        resolvent (A (p + 4)) =
      telescopedCoreMatrix A B s idx p * coreInteractionMatrix A B s idx (p + 2) *
        (rankTwoRightFactor (B (p + 3)) (idx (p + 3)))ᵀ * resolvent (A (p + 4)) := by
  have hWp1_fac :
      rankTwoLeftFactor (s (p + 1)) (B (p + 1)) (idx (p + 1)) *
        (rankTwoRightFactor (B (p + 1)) (idx (p + 1)))ᵀ = layerDiffMatrix A (p + 1) := by
    rw [← singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose, ← hWp1_rank2, hWp1_diff]
  have htel :
      resolvent (A (p + 1)) * layerDiffMatrix A (p + 1) * resolvent (A (p + 2)) =
        resolvent (A (p + 2)) - resolvent (A (p + 1)) :=
    resolvent_mul_layerDiff_mul_resolvent_nat A (p + 1) (hunit (p + 1)) (hunit (p + 2))
  rw [coreInteractionMatrix_def, telescopedCoreMatrix_def, coreInteractionMatrix_def,
    hWp2_rank2, hWp3_rank2, singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose,
    singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose]
  calc
    (rankTwoRightFactor (B p) (idx p))ᵀ * resolvent (A (p + 1)) *
          rankTwoLeftFactor (s (p + 1)) (B (p + 1)) (idx (p + 1)) *
        (rankTwoRightFactor (B (p + 1)) (idx (p + 1)))ᵀ * resolvent (A (p + 2)) *
        (rankTwoLeftFactor (s (p + 2)) (B (p + 2)) (idx (p + 2)) *
          (rankTwoRightFactor (B (p + 2)) (idx (p + 2)))ᵀ) *
        resolvent (A (p + 3)) *
        (rankTwoLeftFactor (s (p + 3)) (B (p + 3)) (idx (p + 3)) *
          (rankTwoRightFactor (B (p + 3)) (idx (p + 3)))ᵀ) *
        resolvent (A (p + 4))
        = (rankTwoRightFactor (B p) (idx p))ᵀ *
            (resolvent (A (p + 1)) *
              (rankTwoLeftFactor (s (p + 1)) (B (p + 1)) (idx (p + 1)) *
                (rankTwoRightFactor (B (p + 1)) (idx (p + 1)))ᵀ) *
              resolvent (A (p + 2))) *
            rankTwoLeftFactor (s (p + 2)) (B (p + 2)) (idx (p + 2)) *
            ((rankTwoRightFactor (B (p + 2)) (idx (p + 2)))ᵀ * resolvent (A (p + 3)) *
              rankTwoLeftFactor (s (p + 3)) (B (p + 3)) (idx (p + 3))) *
            (rankTwoRightFactor (B (p + 3)) (idx (p + 3)))ᵀ * resolvent (A (p + 4)) := by
          simp only [Matrix.mul_assoc]
    _ = (rankTwoRightFactor (B p) (idx p))ᵀ * (resolvent (A (p + 2)) - resolvent (A (p + 1))) *
            rankTwoLeftFactor (s (p + 2)) (B (p + 2)) (idx (p + 2)) *
          ((rankTwoRightFactor (B (p + 2)) (idx (p + 2)))ᵀ * resolvent (A (p + 3)) *
            rankTwoLeftFactor (s (p + 3)) (B (p + 3)) (idx (p + 3))) *
          (rankTwoRightFactor (B (p + 3)) (idx (p + 3)))ᵀ * resolvent (A (p + 4)) := by
          rw [hWp1_fac, htel]
    _ = (rankTwoRightFactor (B p) (idx p))ᵀ * (resolvent (A (p + 2)) - resolvent (A (p + 1))) *
            rankTwoLeftFactor (s (p + 2)) (B (p + 2)) (idx (p + 2)) *
          ((rankTwoRightFactor (B (p + 2)) (idx (p + 2)))ᵀ * resolvent (A (p + 2 + 1)) *
            rankTwoLeftFactor (s (p + 2 + 1)) (B (p + 2 + 1)) (idx (p + 2 + 1))) *
          (rankTwoRightFactor (B (p + 3)) (idx (p + 3)))ᵀ * resolvent (A (p + 4)) := by
          simp only [Matrix.mul_assoc]

/-- Odd-length (`ℓ - k = 2 * t + 3`) algebraic telescoping factorization of `X_{k,ℓ}` when
`W_m = A_{m+1} - A_m` and `W_m = U_m Û_mᵀ`. -/
lemma blockProductChain_eq_telescoped_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (hunit : ∀ n, IsUnit (1 - A n))
    (k t : ℕ)
    (hW_diff : ∀ m ∈ Finset.Ico k (k + 2 * t + 3), W m = layerDiffMatrix A m)
    (hW_rank2 : ∀ m ∈ Finset.Ico k (k + 2 * t + 3),
      W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m)) :
    blockProductChain A W k (k + 2 * t + 3) =
      telescopedLeftBoundary A B s idx k *
        ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 1 + 2 * j)).prod *
        coreInteractionMatrix A B s idx (k + 2 * t + 1) *
        (rankTwoRightFactor (B (k + 2 * t + 2)) (idx (k + 2 * t + 2)))ᵀ *
        resolvent (A (k + 2 * t + 3)) := by
  induction t with
  | zero =>
    have hWk : W k = layerDiffMatrix A k := hW_diff k (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hWk1 : W (k + 1) = singleEdgeRankTwoUpdate (s (k + 1)) (B (k + 1)) (idx (k + 1)) :=
      hW_rank2 (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hWk2 : W (k + 2) = singleEdgeRankTwoUpdate (s (k + 2)) (B (k + 2)) (idx (k + 2)) :=
      hW_rank2 (k + 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have h3 : k + 2 * 0 + 3 - k = 3 := by omega
    rw [blockProductChain_def, h3, List.range'_succ, List.range'_succ, List.range'_succ,
      List.range'_zero, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
      hWk, hWk1, hWk2, singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose,
      singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose]
    have htel := resolvent_mul_layerDiff_mul_resolvent_nat A k (hunit k) (hunit (k + 1))
    calc
      resolvent (A k) * layerDiffMatrix A k *
          (resolvent (A (k + 1)) * (rankTwoLeftFactor (s (k + 1)) (B (k + 1)) (idx (k + 1)) *
            (rankTwoRightFactor (B (k + 1)) (idx (k + 1)))ᵀ) *
          (resolvent (A (k + 2)) * (rankTwoLeftFactor (s (k + 2)) (B (k + 2)) (idx (k + 2)) *
            (rankTwoRightFactor (B (k + 2)) (idx (k + 2)))ᵀ))) *
          resolvent (A (k + 2 * 0 + 3))
          = (resolvent (A k) * layerDiffMatrix A k * resolvent (A (k + 1))) *
              rankTwoLeftFactor (s (k + 1)) (B (k + 1)) (idx (k + 1)) *
              ((rankTwoRightFactor (B (k + 1)) (idx (k + 1)))ᵀ * resolvent (A (k + 2)) *
                rankTwoLeftFactor (s (k + 2)) (B (k + 2)) (idx (k + 2))) *
              (rankTwoRightFactor (B (k + 2)) (idx (k + 2)))ᵀ * resolvent (A (k + 2 * 0 + 3)) := by
            simp only [Matrix.mul_assoc]
      _ = telescopedLeftBoundary A B s idx k *
            ((List.range 0).map fun j ↦ telescopedCoreMatrix A B s idx (k + 1 + 2 * j)).prod *
            coreInteractionMatrix A B s idx (k + 2 * 0 + 1) *
            (rankTwoRightFactor (B (k + 2 * 0 + 2)) (idx (k + 2 * 0 + 2)))ᵀ *
            resolvent (A (k + 2 * 0 + 3)) := by
          rw [htel, telescopedLeftBoundary_def, coreInteractionMatrix_def]
          simp [Matrix.mul_assoc]
  | succ t ih =>
    have hW_sub_diff : ∀ m ∈ Finset.Ico k (k + 2 * t + 3), W m = layerDiffMatrix A m :=
      fun m hm ↦ hW_diff m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩)
    have hW_sub_rank : ∀ m ∈ Finset.Ico k (k + 2 * t + 3),
        W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m) :=
      fun m hm ↦ hW_rank2 m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩)
    have ih' := ih hW_sub_diff hW_sub_rank
    let p := k + 2 * t + 1
    have hsplit : blockProductChain A W k (k + 2 * (t + 1) + 3) =
        blockProductChain A W k (p + 2) * W (p + 2) * resolvent (A (p + 3)) *
          W (p + 3) * resolvent (A (p + 4)) := by
      rw [show k + 2 * (t + 1) + 3 = (p + 2) + 2 by dsimp [p]; omega]
      exact (blockProductChain_split_right_two A W (by dsimp [p]; omega)).symm
    have hcol := telescoped_step_collapse A W B s idx hunit p
      (hW_diff (p + 1) (Finset.mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩))
      (hW_rank2 (p + 1) (Finset.mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩))
      (hW_rank2 (p + 2) (Finset.mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩))
      (hW_rank2 (p + 3) (Finset.mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩))
    rw [show k + 2 * t + 3 = p + 2 by dsimp [p],
      show k + 2 * t + 1 = p by dsimp [p],
      show k + 2 * t + 2 = p + 1 by dsimp [p]] at ih'
    rw [hsplit, ih',
      show k + 2 * (t + 1) + 1 = p + 2 by dsimp [p]; omega,
      show k + 2 * (t + 1) + 2 = p + 3 by dsimp [p]; omega,
      show k + 2 * (t + 1) + 3 = p + 4 by dsimp [p]; omega,
      List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      show k + 1 + 2 * t = p by dsimp [p]; omega]
    calc
      telescopedLeftBoundary A B s idx k *
          ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 1 + 2 * j)).prod *
          coreInteractionMatrix A B s idx p *
          (rankTwoRightFactor (B (p + 1)) (idx (p + 1)))ᵀ *
          resolvent (A (p + 2)) *
          W (p + 2) * resolvent (A (p + 3)) * W (p + 3) * resolvent (A (p + 4))
          = telescopedLeftBoundary A B s idx k *
              ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 1 + 2 * j)).prod *
              (coreInteractionMatrix A B s idx p *
                (rankTwoRightFactor (B (p + 1)) (idx (p + 1)))ᵀ * resolvent (A (p + 2)) *
                W (p + 2) * resolvent (A (p + 3)) * W (p + 3) * resolvent (A (p + 4))) := by
            simp only [Matrix.mul_assoc]
      _ = telescopedLeftBoundary A B s idx k *
            ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 1 + 2 * j)).prod *
            (telescopedCoreMatrix A B s idx p * coreInteractionMatrix A B s idx (p + 2) *
              (rankTwoRightFactor (B (p + 3)) (idx (p + 3)))ᵀ * resolvent (A (p + 4))) := by
          rw [hcol]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Even-length (`ℓ - k = 2 * t + 2`) algebraic telescoping factorization of `X_{k,ℓ}` when
`W_m = A_{m+1} - A_m` and `W_m = U_m Û_mᵀ`. -/
lemma blockProductChain_eq_telescoped_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (hunit : ∀ n, IsUnit (1 - A n))
    (k t : ℕ)
    (hW_diff : ∀ m ∈ Finset.Ico k (k + 2 * t + 2), W m = layerDiffMatrix A m)
    (hW_rank2 : ∀ m ∈ Finset.Ico k (k + 2 * t + 2),
      W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m)) :
    blockProductChain A W k (k + 2 * t + 2) =
      resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k) *
        ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 2 * j)).prod *
        coreInteractionMatrix A B s idx (k + 2 * t) *
        (rankTwoRightFactor (B (k + 2 * t + 1)) (idx (k + 2 * t + 1)))ᵀ *
        resolvent (A (k + 2 * t + 2)) := by
  induction t with
  | zero =>
    have hcore := blockProductChain_eq_rankTwo_core_prod A W B s idx (k := k) (ℓ := k + 2)
      (by omega) (fun m hm ↦ hW_rank2 m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩))
    simpa [show k + 2 - 1 - k = 1 by omega, Matrix.mul_assoc] using hcore
  | succ t ih =>
    have hW_sub_diff : ∀ m ∈ Finset.Ico k (k + 2 * t + 2), W m = layerDiffMatrix A m :=
      fun m hm ↦ hW_diff m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩)
    have hW_sub_rank : ∀ m ∈ Finset.Ico k (k + 2 * t + 2),
        W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m) :=
      fun m hm ↦ hW_rank2 m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩)
    have ih' := ih hW_sub_diff hW_sub_rank
    let p := k + 2 * t
    have hsplit : blockProductChain A W k (k + 2 * (t + 1) + 2) =
        blockProductChain A W k (p + 2) * W (p + 2) * resolvent (A (p + 3)) *
          W (p + 3) * resolvent (A (p + 4)) := by
      rw [show k + 2 * (t + 1) + 2 = (p + 2) + 2 by dsimp [p]; omega]
      exact (blockProductChain_split_right_two A W (by dsimp [p]; omega)).symm
    have hcol := telescoped_step_collapse A W B s idx hunit p
      (hW_diff (p + 1) (Finset.mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩))
      (hW_rank2 (p + 1) (Finset.mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩))
      (hW_rank2 (p + 2) (Finset.mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩))
      (hW_rank2 (p + 3) (Finset.mem_Ico.mpr ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩))
    rw [show k + 2 * t + 2 = p + 2 by dsimp [p],
      show k + 2 * t + 1 = p + 1 by dsimp [p]] at ih'
    rw [hsplit, ih',
      show k + 2 * (t + 1) = p + 2 by dsimp [p]; omega,
      show p + 2 + 1 = p + 3 by omega,
      show p + 2 + 2 = p + 4 by omega,
      List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    calc
      resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k) *
          ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 2 * j)).prod *
          coreInteractionMatrix A B s idx p *
          (rankTwoRightFactor (B (p + 1)) (idx (p + 1)))ᵀ *
          resolvent (A (p + 2)) *
          W (p + 2) * resolvent (A (p + 3)) * W (p + 3) * resolvent (A (p + 4))
          = resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k) *
              ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 2 * j)).prod *
              (coreInteractionMatrix A B s idx p *
                (rankTwoRightFactor (B (p + 1)) (idx (p + 1)))ᵀ * resolvent (A (p + 2)) *
                W (p + 2) * resolvent (A (p + 3)) * W (p + 3) * resolvent (A (p + 4))) := by
            simp only [Matrix.mul_assoc]
      _ = resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k) *
            ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 2 * j)).prod *
            (telescopedCoreMatrix A B s idx p * coreInteractionMatrix A B s idx (p + 2) *
              (rankTwoRightFactor (B (p + 3)) (idx (p + 3)))ᵀ * resolvent (A (p + 4))) := by
          rw [hcol]
      _ = _ := by dsimp [p]; simp only [Matrix.mul_assoc]

end TelescopingIdentities

section Proposition47Bounds

private lemma abs_entry_le_one_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1)
    (hspec : ∀ k : ι, hB.eigenvalues k ∈ Set.Icc (-cα) cα) (u j : ι) :
    |B u j| ≤ 1 := by
  have hpow := pow_mulVec_euclidNorm_le hB hc0 hspec 1 (basisVec j)
  rw [pow_one, pow_one] at hpow
  have hb : euclidNorm (basisVec j) = 1 := by rw [euclidNorm_def]; simp [basisVec_apply]
  have hadj : B *ᵥ basisVec j = adjCol B j := by rw [adjCol_def]
  rw [hadj, hb, mul_one] at hpow
  have hu : |B u j| ≤ euclidNorm (adjCol B j) := by
    simpa [adjCol_apply] using abs_apply_le_euclidNorm (adjCol B j) u
  linarith

private lemma telescopedCoreProd_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι}
    {cα α : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hB_le1 : ∀ n (u v : ι), |B n u v| ≤ 1)
    (hB_nonneg : ∀ n (u w : ι), 0 ≤ B n u w)
    (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    (a t : ℕ)
    (hdiff_eq : ∀ m ∈ Finset.Ico a (a + 2 * t),
      layerDiffMatrix A (m + 1) = singleEdgeRankTwoUpdate (s (m + 1)) (B (m + 1)) (idx (m + 1)))
    (hdir : ∀ m ∈ Finset.Ico a (a + 2 * t),
      (s (m + 1) = -1 ∧ B (m + 1) = A (m + 1)) ∨ (s (m + 1) = 1 ∧ B (m + 1) = A (m + 2)))
    (hreach : ∀ m ∈ Finset.Ico a (a + 2 * t), G.Reachable (idx m) (idx (m + 1)))
    (w : Fin 2 → ℝ) :
    euclidNorm (((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (a + 2 * j)).prod *ᵥ w) ≤
      (2 * (1 + α * (gmax : ℝ)) * decayConst cα) ^ t *
        (decayRate cα) ^
          (∑ m ∈ Finset.Ico a (a + 2 * t), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) *
        euclidNorm w := by
  have hlam_pos := decayRate_pos hc0 hc1
  have hC_pos := decayConst_pos hc1
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← Matrix.mulVec_mulVec]
    have hdiff_sub : ∀ m ∈ Finset.Ico a (a + 2 * t),
        layerDiffMatrix A (m + 1) = singleEdgeRankTwoUpdate (s (m + 1)) (B (m + 1)) (idx (m + 1)) :=
      fun m hm ↦ hdiff_eq m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩)
    have hdir_sub : ∀ m ∈ Finset.Ico a (a + 2 * t),
        (s (m + 1) = -1 ∧ B (m + 1) = A (m + 1)) ∨ (s (m + 1) = 1 ∧ B (m + 1) = A (m + 2)) :=
      fun m hm ↦ hdir m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩)
    have hreach_sub : ∀ m ∈ Finset.Ico a (a + 2 * t), G.Reachable (idx m) (idx (m + 1)) :=
      fun m hm ↦ hreach m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩)
    have hih := ih hdiff_sub hdir_sub hreach_sub (telescopedCoreMatrix A B s idx (a + 2 * t) *ᵥ w)
    have hstep := telescopedCoreMatrix_mulVec_euclidNorm_le hc0 hc1 hα hA_herm hA_spec
      hA_diag hA_supp hA_nonneg hB_diag hB_supp hB_entry hB_le1 hB_nonneg hs_bound hdeg (a + 2 * t)
      (hdiff_eq (a + 2 * t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (hdir (a + 2 * t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (hreach (a + 2 * t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (hreach (a + 2 * t + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) w
    have hsum_split :
        ∑ m ∈ Finset.Ico a (a + 2 * (t + 1)), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) =
          (∑ m ∈ Finset.Ico a (a + 2 * t), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) +
            (((G.dist (idx (a + 2 * t)) (idx (a + 2 * t + 1)) : ℤ) - 1) +
              ((G.dist (idx (a + 2 * t + 1)) (idx (a + 2 * t + 2)) : ℤ) - 1)) := by
      rw [show a + 2 * (t + 1) = (a + 2 * t + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : a ≤ a + 2 * t + 1),
        Finset.sum_Ico_succ_top (by omega : a ≤ a + 2 * t), add_assoc]
    set base := 2 * (1 + α * (gmax : ℝ)) * decayConst cα
    have hbase_nn : 0 ≤ base := by positivity
    calc
      euclidNorm (((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (a + 2 * j)).prod *ᵥ
          (telescopedCoreMatrix A B s idx (a + 2 * t) *ᵥ w))
          ≤ base ^ t * (decayRate cα) ^
              (∑ m ∈ Finset.Ico a (a + 2 * t), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) *
              euclidNorm (telescopedCoreMatrix A B s idx (a + 2 * t) *ᵥ w) := hih
      _ ≤ base ^ t * (decayRate cα) ^
              (∑ m ∈ Finset.Ico a (a + 2 * t), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) *
              (base * (decayRate cα) ^
                (((G.dist (idx (a + 2 * t)) (idx (a + 2 * t + 1)) : ℤ) - 1) +
                  ((G.dist (idx (a + 2 * t + 1)) (idx (a + 2 * t + 2)) : ℤ) - 1)) *
                euclidNorm w) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = base ^ (t + 1) * (decayRate cα) ^
              (∑ m ∈ Finset.Ico a (a + 2 * (t + 1)), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) *
              euclidNorm w := by
          rw [hsum_split, pow_succ]
          conv_rhs => rw [zpow_add₀ (ne_of_gt hlam_pos)]
          ring

private lemma sqrt_mul_self_eq_rpow {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * x = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  conv_lhs => rhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  norm_num

/-- **Proposition 4.7 (`prop:block_decay`)** for general upper-triangular resolvent product chains
`X_{k,ℓ} 1` (`k < ℓ`) satisfying `W_m = A_{m+1} - A_m = s_m (e_{i_m} a_{i_m}ᵀ + a_{i_m} e_{i_m}ᵀ)`
with `s_m ∈ {-1, 1}` and `(s_m = -1 ∧ B_m = A_m) ∨ (s_m = 1 ∧ B_m = A_{m+1})`,
cutting the Appendix B exponent `ℓ - k - 1` down to `(ℓ + 1) / 2`. -/
theorem blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ}
    {idx : ℕ → ι} {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (i : ι), (hA_herm n).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w)
    (hB_herm : ∀ n, (B n).IsHermitian)
    (hB_spec : ∀ n (i : ι), (hB_herm n).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α)
    (hB_nonneg : ∀ n (u w : ι), 0 ≤ B n u w)
    (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : ℕ} (hkl : k < ℓ)
    (hW_diff : ∀ m ∈ Finset.Ico k ℓ, W m = layerDiffMatrix A m)
    (hW_rank2 : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hdir : ∀ m ∈ Finset.Ico k ℓ,
      (s m = -1 ∧ B m = A m) ∨ (s m = 1 ∧ B m = A (m + 1)))
    (hreach : ∀ m ∈ Finset.Ico k (ℓ - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (A ℓ) i| ≤ cmax) :
    euclidNorm (blockProductChain A W k ℓ *ᵥ 1) ≤
      propBlockDecayPrefactor cα α gmax ℓ cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  have hunit : ∀ n, IsUnit (1 - A n) := fun n ↦
    resolvent_isUnit_of_eigenvalues_Icc (hA_herm n) hc1 (hA_spec n)
  have hB_le1 : ∀ n (u v : ι), |B n u v| ≤ 1 := fun n u v ↦
    abs_entry_le_one_of_hermitian (hB_herm n) (le_of_lt hc0) hc1 (hB_spec n) u v
  have ha : 0 < 1 - cα := sub_pos.mpr hc1
  have h1c_gt1 : 1 < 1 / (1 - cα) := by rw [one_div]; exact (one_lt_inv₀ ha).mpr (by linarith)
  have hC_gt1 : 1 < decayConst cα :=
    lt_of_lt_of_le h1c_gt1 (by rw [decayConst_def]; exact le_max_left _ _)
  have hC_pos : 0 < decayConst cα := lt_trans zero_lt_one hC_gt1
  have hlam_pos := decayRate_pos hc0 hc1
  have hg_ge1 : 1 ≤ 1 + α * (gmax : ℝ) := by linarith [mul_nonneg hα (Nat.cast_nonneg gmax)]
  set base := 2 * (1 + α * (gmax : ℝ)) * decayConst cα
  have hbase_ge2 : 2 ≤ base := by
    dsimp [base]
    nlinarith [hC_gt1, hg_ge1]
  have hbase_ge1 : 1 ≤ base := by linarith
  have hbase_pos : 0 < base := by linarith
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hR_bound : euclidNorm ((rankTwoRightFactor (B (ℓ - 1)) (idx (ℓ - 1)))ᵀ *ᵥ
      katzCentrality (A ℓ)) ≤ (1 + α * (gmax : ℝ)) * cmax :=
    rightBoundary_mulVec_euclidNorm_le (j := idx (ℓ - 1)) hα hcmax (hB_diag (ℓ - 1))
      (hB_supp (ℓ - 1)) (hB_entry (ℓ - 1)) hdeg hkatz
  have hIco_diff_eq : ∀ m ∈ Finset.Ico k ℓ,
      layerDiffMatrix A m = singleEdgeRankTwoUpdate (s m) (B m) (idx m) := fun m hm ↦ by
    rw [← hW_diff m hm, hW_rank2 m hm]
  by_cases hlen1 : ℓ = k + 1
  · subst hlen1
    have hcore := blockProductChain_eq_rankTwo_core_prod A W B s idx (k := k) (ℓ := k + 1)
      (by omega) hW_rank2
    simp only [Nat.add_sub_cancel, Nat.sub_self, List.range'_zero, List.map_nil,
      List.prod_nil] at hcore
    have hL := leftBoundary_mulVec_euclidNorm_le_of_hermitian (j := idx k) (le_of_lt hc0) hc1
      (hA_herm k) (hA_spec k) (hB_herm k) (hB_spec k) (hs_bound k)
      ((rankTwoRightFactor (B k) (idx k))ᵀ *ᵥ katzCentrality (A (k + 1)))
    have hassoc : blockProductChain A W k (k + 1) *ᵥ 1 =
        (resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k)) *ᵥ
          ((rankTwoRightFactor (B k) (idx k))ᵀ *ᵥ katzCentrality (A (k + 1))) := by
      rw [hcore, Matrix.mul_one, katzCentrality_def]; simp only [← Matrix.mulVec_mulVec]
    have hexp_ge1 : (1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) / 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; linarith
    have hpow_le : base ≤ base ^ ((((k + 1 : ℕ) : ℝ) + 1) / 2) := by
      calc base = base ^ (1 : ℝ) := (Real.rpow_one base).symm
        _ ≤ base ^ ((((k + 1 : ℕ) : ℝ) + 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_ge1
    have hpref_step : Real.sqrt 2 * (1 + α * (gmax : ℝ)) ≤ base := by
      dsimp [base]
      calc Real.sqrt 2 * (1 + α * (gmax : ℝ))
          ≤ 2 * (1 + α * (gmax : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt2_le2 (by positivity)
        _ ≤ 2 * (1 + α * (gmax : ℝ)) * decayConst cα :=
            le_mul_of_one_le_right (by positivity) (le_of_lt hC_gt1)
    simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty, zpow_zero, mul_one]
    rw [hassoc]
    calc
      euclidNorm ((resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k)) *ᵥ
          ((rankTwoRightFactor (B k) (idx k))ᵀ *ᵥ katzCentrality (A (k + 1))))
          ≤ (Real.sqrt 2 / (1 - cα)) * ((1 + α * (gmax : ℝ)) * cmax) :=
            le_trans hL (mul_le_mul_of_nonneg_left (by simpa using hR_bound) (by positivity))
      _ = (1 / (1 - cα)) * (Real.sqrt 2 * (1 + α * (gmax : ℝ))) * cmax := by ring
      _ ≤ (1 / (1 - cα)) * base * cmax := by
          refine mul_le_mul_of_nonneg_right ?_ hcmax
          exact mul_le_mul_of_nonneg_left hpref_step (by positivity)
      _ ≤ propBlockDecayPrefactor cα α gmax (k + 1) cmax := by
          rw [propBlockDecayPrefactor_def]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hcmax
  · have hge2 : k + 2 ≤ ℓ := by omega
    rcases Nat.even_or_odd (ℓ - k - 2) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hℓ_eq : ℓ = k + 2 * t + 2 := by omega
      subst hℓ_eq
      rw [blockProductChain_eq_telescoped_even A W B s idx hunit k t hW_diff hW_rank2]
      set rvec := (rankTwoRightFactor (B (k + 2 * t + 1)) (idx (k + 2 * t + 1)))ᵀ *ᵥ
        katzCentrality (A (k + 2 * t + 2))
      set core := coreInteractionMatrix A B s idx (k + 2 * t) *ᵥ rvec
      set tprod := ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 2 * j)).prod *ᵥ
        core
      have hassoc :
          (resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k) *
            ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 2 * j)).prod *
            coreInteractionMatrix A B s idx (k + 2 * t) *
            (rankTwoRightFactor (B (k + 2 * t + 1)) (idx (k + 2 * t + 1)))ᵀ *
            resolvent (A (k + 2 * t + 2))) *ᵥ 1 =
            (resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k)) *ᵥ tprod := by
        dsimp [tprod, core, rvec]
        rw [katzCentrality_def]
        simp only [← Matrix.mulVec_mulVec]
      rw [hassoc]
      have hL := leftBoundary_mulVec_euclidNorm_le_of_hermitian (j := idx k) (le_of_lt hc0) hc1
        (hA_herm k) (hA_spec k) (hB_herm k) (hB_spec k) (hs_bound k) tprod
      have hT := telescopedCoreProd_mulVec_euclidNorm_le hc0 hc1 hα hA_herm hA_spec
        hA_diag hA_supp hA_nonneg hB_diag hB_supp hB_entry hB_le1 hB_nonneg hs_bound hdeg k t
        (fun m hm ↦ hIco_diff_eq (m + 1) (Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
           by have := (Finset.mem_Ico.mp hm).2; omega⟩))
        (fun m hm ↦ hdir (m + 1) (Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
           by have := (Finset.mem_Ico.mp hm).2; omega⟩))
        (fun m hm ↦ hreach m (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hm).1, by have := (Finset.mem_Ico.mp hm).2; omega⟩))
        core
      have hPen := coreInteractionMatrix_mulVec_euclidNorm_le_sqrt_of_step hc0 hc1 hα hA_herm
        hA_spec hA_supp hA_nonneg hB_herm hB_spec hB_diag hB_supp hB_entry hB_nonneg hs_bound
        hdeg (k + 2 * t)
        (hIco_diff_eq (k + 2 * t + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        (hdir (k + 2 * t + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        (hreach (k + 2 * t) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) rvec
      have hsum_split :
          ∑ m ∈ Finset.Ico k (k + 2 * t + 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) =
            (∑ m ∈ Finset.Ico k (k + 2 * t), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) +
              ((G.dist (idx (k + 2 * t)) (idx (k + 2 * t + 1)) : ℤ) - 1) :=
        Finset.sum_Ico_succ_top (by omega : k ≤ k + 2 * t) _
      set τ1 := (decayRate cα) ^
        (∑ m ∈ Finset.Ico k (k + 2 * t), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1))
      set τ2 := (decayRate cα) ^ ((G.dist (idx (k + 2 * t)) (idx (k + 2 * t + 1)) : ℤ) - 1)
      have hτ_eq : τ1 * τ2 = (decayRate cα) ^
          (∑ m ∈ Finset.Ico k (k + 2 * t + 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
        dsimp [τ1, τ2]
        rw [← zpow_add₀ (ne_of_gt hlam_pos), hsum_split]
      have hR_le : euclidNorm rvec ≤ (1 + α * (gmax : ℝ)) * cmax := by
        simpa [rvec] using hR_bound
      have hcore_le : euclidNorm core ≤
          (2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα * τ2) *
            ((1 + α * (gmax : ℝ)) * cmax) :=
        le_trans hPen (mul_le_mul_of_nonneg_left hR_le (by positivity))
      have htprod_le : euclidNorm tprod ≤
          (base ^ t * τ1) *
            ((2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα * τ2) *
              ((1 + α * (gmax : ℝ)) * cmax)) :=
        le_trans hT (mul_le_mul_of_nonneg_left hcore_le (by positivity))
      have h32_bound :
          Real.sqrt 2 * (2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα) *
              (1 + α * (gmax : ℝ)) ≤
            base ^ (3 / 2 : ℝ) := by
        have h2_32 : Real.sqrt 2 * 2 = (2 : ℝ) ^ (3 / 2 : ℝ) :=
          sqrt_mul_self_eq_rpow (by norm_num)
        have hg_32 : Real.sqrt (1 + α * (gmax : ℝ)) * (1 + α * (gmax : ℝ)) =
            (1 + α * (gmax : ℝ)) ^ (3 / 2 : ℝ) :=
          sqrt_mul_self_eq_rpow (by linarith)
        have hC_32 : decayConst cα ≤ (decayConst cα) ^ (3 / 2 : ℝ) := by
          calc decayConst cα = (decayConst cα) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (decayConst cα) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (le_of_lt hC_gt1) (by norm_num)
        calc
          Real.sqrt 2 * (2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα) *
              (1 + α * (gmax : ℝ))
              = (Real.sqrt 2 * 2) * (Real.sqrt (1 + α * (gmax : ℝ)) * (1 + α * (gmax : ℝ))) *
                  decayConst cα := by ring
          _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + α * (gmax : ℝ)) ^ (3 / 2 : ℝ) * decayConst cα := by
              rw [h2_32, hg_32]
          _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + α * (gmax : ℝ)) ^ (3 / 2 : ℝ) *
                (decayConst cα) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hC_32 (by positivity)
          _ = base ^ (3 / 2 : ℝ) := by
              dsimp [base]
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by norm_num) (by positivity)]
      have hexp_le : (t : ℝ) + 3 / 2 ≤ (((k + 2 * t + 2 : ℕ) : ℝ) + 1) / 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; linarith
      calc
        euclidNorm ((resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k)) *ᵥ tprod)
            ≤ (Real.sqrt 2 / (1 - cα)) *
                ((base ^ t * τ1) *
                  ((2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα * τ2) *
                    ((1 + α * (gmax : ℝ)) * cmax))) :=
              le_trans hL (mul_le_mul_of_nonneg_left htprod_le (by positivity))
        _ = (1 / (1 - cα)) *
              (base ^ t * (Real.sqrt 2 * (2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα) *
                (1 + α * (gmax : ℝ)))) * cmax * (τ1 * τ2) := by ring
        _ ≤ (1 / (1 - cα)) * (base ^ t * base ^ (3 / 2 : ℝ)) * cmax * (τ1 * τ2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hcmax
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left h32_bound (by positivity)
        _ ≤ propBlockDecayPrefactor cα α gmax (k + 2 * t + 2) cmax * (τ1 * τ2) := by
            rw [propBlockDecayPrefactor_def]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hcmax
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_natCast base t, ← Real.rpow_add hbase_pos]
            exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
        _ = _ := by rw [show k + 2 * t + 2 - 1 = k + 2 * t + 1 by omega, hτ_eq]
    · have hℓ_eq : ℓ = k + 2 * t + 3 := by omega
      subst hℓ_eq
      rw [blockProductChain_eq_telescoped_odd A W B s idx hunit k t hW_diff hW_rank2]
      set rvec := (rankTwoRightFactor (B (k + 2 * t + 2)) (idx (k + 2 * t + 2)))ᵀ *ᵥ
        katzCentrality (A (k + 2 * t + 3))
      set core := coreInteractionMatrix A B s idx (k + 2 * t + 1) *ᵥ rvec
      set tprod := ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 1 +
        2 * j)).prod *ᵥ
        core
      have hassoc :
          (telescopedLeftBoundary A B s idx k *
            ((List.range t).map fun j ↦ telescopedCoreMatrix A B s idx (k + 1 + 2 * j)).prod *
            coreInteractionMatrix A B s idx (k + 2 * t + 1) *
            (rankTwoRightFactor (B (k + 2 * t + 2)) (idx (k + 2 * t + 2)))ᵀ *
            resolvent (A (k + 2 * t + 3))) *ᵥ 1 =
            telescopedLeftBoundary A B s idx k *ᵥ tprod := by
        dsimp [tprod, core, rvec]
        rw [katzCentrality_def]
        simp only [← Matrix.mulVec_mulVec]
      rw [hassoc]
      have hL := telescopedLeftBoundary_mulVec_euclidNorm_le hc0 hc1 hA_herm hA_spec hA_diag
        hA_supp hA_nonneg hB_herm hB_spec hB_diag hB_supp hB_nonneg hs_bound k
        (hIco_diff_eq k (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
        (hdir k (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
        (hreach k (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)) tprod
      have hT := telescopedCoreProd_mulVec_euclidNorm_le hc0 hc1 hα hA_herm hA_spec
        hA_diag hA_supp hA_nonneg hB_diag hB_supp hB_entry hB_le1 hB_nonneg hs_bound hdeg
        (k + 1) t
        (fun m hm ↦ hIco_diff_eq (m + 1) (Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
           by have := (Finset.mem_Ico.mp hm).2; omega⟩))
        (fun m hm ↦ hdir (m + 1) (Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
           by have := (Finset.mem_Ico.mp hm).2; omega⟩))
        (fun m hm ↦ hreach m (Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
           by have := (Finset.mem_Ico.mp hm).2; omega⟩))
        core
      have hPen := coreInteractionMatrix_mulVec_euclidNorm_le_sqrt_of_step hc0 hc1 hα hA_herm
        hA_spec hA_supp hA_nonneg hB_herm hB_spec hB_diag hB_supp hB_entry hB_nonneg hs_bound
        hdeg (k + 2 * t + 1)
        (hIco_diff_eq (k + 2 * t + 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        (hdir (k + 2 * t + 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        (hreach (k + 2 * t + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) rvec
      have hsum_split :
          ∑ m ∈ Finset.Ico k (k + 2 * t + 2), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) =
            ((G.dist (idx k) (idx (k + 1)) : ℤ) - 1) +
              (∑ m ∈ Finset.Ico (k + 1) (k + 1 + 2 * t), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) +
              ((G.dist (idx (k + 2 * t + 1)) (idx (k + 2 * t + 2)) : ℤ) - 1) := by
        rw [show k + 2 * t + 2 = (k + 1 + 2 * t) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : k ≤ k + 1 + 2 * t) _,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + 1 + 2 * t) _,
          show k + 1 + 2 * t = k + 2 * t + 1 by omega]
      set τ0 := (decayRate cα) ^ ((G.dist (idx k) (idx (k + 1)) : ℤ) - 1)
      set τ1 := (decayRate cα) ^
        (∑ m ∈ Finset.Ico (k + 1) (k + 1 + 2 * t), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1))
      set τ2 := (decayRate cα) ^ ((G.dist (idx (k + 2 * t + 1)) (idx (k + 2 * t + 2)) : ℤ) - 1)
      have hτ_eq : τ0 * τ1 * τ2 = (decayRate cα) ^
          (∑ m ∈ Finset.Ico k (k + 2 * t + 2), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
        dsimp [τ0, τ1, τ2]
        rw [← zpow_add₀ (ne_of_gt hlam_pos), ← zpow_add₀ (ne_of_gt hlam_pos), hsum_split]
      have hR_le : euclidNorm rvec ≤ (1 + α * (gmax : ℝ)) * cmax := by
        simpa [rvec] using hR_bound
      have hcore_le : euclidNorm core ≤
          (2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα * τ2) *
            ((1 + α * (gmax : ℝ)) * cmax) :=
        le_trans hPen (mul_le_mul_of_nonneg_left hR_le (by positivity))
      have htprod_le : euclidNorm tprod ≤
          (base ^ t * τ1) *
            ((2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα * τ2) *
              ((1 + α * (gmax : ℝ)) * cmax)) :=
        le_trans hT (mul_le_mul_of_nonneg_left hcore_le (by positivity))
      have hsqrt_g : Real.sqrt (1 + α * (gmax : ℝ)) ≤ 1 + α * (gmax : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [hg_ge1]
      have h2_bound :
          (2 * decayConst cα) * (2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα) *
              (1 + α * (gmax : ℝ)) ≤
            base ^ 2 := by
        calc
          (2 * decayConst cα) * (2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα) *
              (1 + α * (gmax : ℝ))
              ≤ (2 * decayConst cα) * (2 * (1 + α * (gmax : ℝ)) * decayConst cα) *
                  (1 + α * (gmax : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsqrt_g (by norm_num)) (by positivity)
          _ = base ^ 2 := by dsimp [base]; ring
      have hexp_le : ((t + 2 : ℕ) : ℝ) ≤ (((k + 2 * t + 3 : ℕ) : ℝ) + 1) / 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; linarith
      calc
        euclidNorm (telescopedLeftBoundary A B s idx k *ᵥ tprod)
            ≤ (2 * decayConst cα * τ0) *
                ((base ^ t * τ1) *
                  ((2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα * τ2) *
                    ((1 + α * (gmax : ℝ)) * cmax))) :=
              le_trans hL (mul_le_mul_of_nonneg_left htprod_le (by positivity))
        _ = 1 * (base ^ t * ((2 * decayConst cα) *
                (2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα) * (1 + α * (gmax : ℝ)))) *
              cmax * (τ0 * τ1 * τ2) := by ring
        _ ≤ (1 / (1 - cα)) * (base ^ t * base ^ 2) * cmax * (τ0 * τ1 * τ2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hcmax
            refine mul_le_mul (le_of_lt h1c_gt1) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left h2_bound (by positivity)
        _ ≤ propBlockDecayPrefactor cα α gmax (k + 2 * t + 3) cmax * (τ0 * τ1 * τ2) := by
            rw [propBlockDecayPrefactor_def]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hcmax
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← pow_add, ← Real.rpow_natCast base (t + 2)]
            exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
        _ = _ := by rw [show k + 2 * t + 3 - 1 = k + 2 * t + 2 by omega, hτ_eq]

/-- **Proposition 4.7** with integer exponent `(ℓ + 1) / 2` when `ℓ % 2 = 1` (i.e., when the
1-based target layer `ℓ₁ = ℓ + 1` is even). -/
theorem blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff_odd
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ}
    {idx : ℕ → ι} {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (i : ι), (hA_herm n).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w)
    (hB_herm : ∀ n, (B n).IsHermitian)
    (hB_spec : ∀ n (i : ι), (hB_herm n).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α)
    (hB_nonneg : ∀ n (u w : ι), 0 ≤ B n u w)
    (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : ℕ} (hkl : k < ℓ) (hodd : ℓ % 2 = 1)
    (hW_diff : ∀ m ∈ Finset.Ico k ℓ, W m = layerDiffMatrix A m)
    (hW_rank2 : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hdir : ∀ m ∈ Finset.Ico k ℓ,
      (s m = -1 ∧ B m = A m) ∨ (s m = 1 ∧ B m = A (m + 1)))
    (hreach : ∀ m ∈ Finset.Ico k (ℓ - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (A ℓ) i| ≤ cmax) :
    euclidNorm (blockProductChain A W k ℓ *ᵥ 1) ≤
      (1 / (1 - cα)) * (2 * (1 + α * (gmax : ℝ)) * decayConst cα) ^ ((ℓ + 1) / 2) * cmax *
        (decayRate cα) ^
          (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  have hbound := blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff hc0 hc1 hα hcmax
    hA_herm hA_spec hA_diag hA_supp hA_nonneg hB_herm hB_spec hB_diag hB_supp hB_entry
    hB_nonneg hs_bound hdeg hkl hW_diff hW_rank2 hdir hreach hkatz
  have hcast : (((ℓ : ℝ) + 1) / 2) = (((ℓ + 1) / 2 : ℕ) : ℝ) := by
    have h2 : 2 * ((ℓ + 1) / 2) = ℓ + 1 := by omega
    have h2r : (2 : ℝ) * (((ℓ + 1) / 2 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by exact_mod_cast h2
    linarith
  rwa [propBlockDecayPrefactor_def, hcast, Real.rpow_natCast] at hbound

/-- **Proposition 4.7 (`prop:block_decay`)** directly on the `(k, ℓ)` block (`k < ℓ`) of the
failure-aware supra-adjacency resolvent `K(M_L)`. -/
theorem prop_block_decay
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ}
    {idx : ℕ → ι} {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (i : ι), (hA_herm n).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w)
    (hB_herm : ∀ n, (B n).IsHermitian)
    (hB_spec : ∀ n (i : ι), (hB_herm n).eigenvalues i ∈ Set.Icc (-cα) cα)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α)
    (hB_nonneg : ∀ n (u w : ι), 0 ≤ B n u w)
    (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : Fin L} (hkl : k < ℓ)
    (hW_diff : ∀ m ∈ Finset.Ico k.1 ℓ.1, W m = layerDiffMatrix A m)
    (hW_rank2 : ∀ m ∈ Finset.Ico k.1 ℓ.1, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hdir : ∀ m ∈ Finset.Ico k.1 ℓ.1,
      (s m = -1 ∧ B m = A m) ∨ (s m = 1 ∧ B m = A (m + 1)))
    (hreach : ∀ m ∈ Finset.Ico k.1 (ℓ.1 - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (A ℓ.1) i| ≤ cmax) :
    euclidNorm
        (blockEntry
          (resolvent (failureAwareSupraMatrix (fun m : Fin L ↦ A m.1) (fun m : Fin L ↦ W m.1)))
          k ℓ *ᵥ 1) ≤
      propBlockDecayPrefactor cα α gmax ℓ.1 cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k.1 (ℓ.1 - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  have hunit : ∀ m : Fin L, IsUnit (1 - A m.1) := fun m ↦
    resolvent_isUnit_of_eigenvalues_Icc (hA_herm m.1) hc1 (hA_spec m.1)
  rw [blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain W hunit (le_of_lt hkl)]
  exact blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff hc0 hc1 hα hcmax hA_herm hA_spec
    hA_diag hA_supp hA_nonneg hB_herm hB_spec hB_diag hB_supp hB_entry hB_nonneg hs_bound hdeg
    hkl hW_diff hW_rank2 hdir hreach hkatz

/-- **Proposition 4.7 (`prop:block_decay`)** for masked temporal multiplex networks
`A_n = α D_n Ã D_n` with `W_m = A_{m+1} - A_m` undergoing arbitrary mixed single-edge downdates
(`1 ↦ 0`) and updates (`0 ↦ 1`), yielding the telescoped exponent `(ℓ + 1) / 2`. -/
theorem maskedBlockProductChain_mulVec_one_euclidNorm_le_prop47
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj]
    {Atilde : Matrix ι ι ℝ} {d : ℕ → ι → ℝ} {idx : ℕ → ι}
    {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hsym : Atilde.IsSymm)
    (hdiag : ∀ u : ι, Atilde u u = 0)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → Atilde u v = 0)
    (hnonneg : ∀ u v : ι, 0 ≤ Atilde u v)
    (hle1 : ∀ u v : ι, Atilde u v ≤ 1)
    (hd : ∀ n (u : ι), d n u = 0 ∨ d n u = 1)
    (hA_spec : ∀ n (k : ι),
      (maskedLayerMatrix_isHermitian α (d n) hsym).eigenvalues k ∈ Set.Icc (-cα) cα)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : ℕ} (hkl : k < ℓ)
    (htrans : ∀ m ∈ Finset.Ico k ℓ,
      ((d m (idx m) = 1 ∧ d (m + 1) (idx m) = 0) ∨
        (d m (idx m) = 0 ∧ d (m + 1) (idx m) = 1)) ∧
      ∀ u : ι, u ≠ idx m → d (m + 1) u = d m u)
    (hreach : ∀ m ∈ Finset.Ico k (ℓ - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (maskedLayerMatrix α (d ℓ) Atilde) i| ≤ cmax) :
    euclidNorm (blockProductChain
        (fun n ↦ maskedLayerMatrix α (d n) Atilde)
        (fun m ↦ layerDiffMatrix (fun n ↦ maskedLayerMatrix α (d n) Atilde) m) k ℓ *ᵥ 1) ≤
      propBlockDecayPrefactor cα α gmax ℓ cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  let A : ℕ → Matrix ι ι ℝ := fun n ↦ maskedLayerMatrix α (d n) Atilde
  let W : ℕ → Matrix ι ι ℝ := fun m ↦ layerDiffMatrix A m
  let p : ℕ → ℕ := fun m ↦ if d m (idx m) = 1 then m else m + 1
  let B : ℕ → Matrix ι ι ℝ := fun m ↦ A (p m)
  let s : ℕ → ℝ := fun m ↦ if d m (idx m) = 1 then (-1 : ℝ) else 1
  have hA_herm : ∀ n, (A n).IsHermitian := fun n ↦ maskedLayerMatrix_isHermitian α (d n) hsym
  have hd_bounds : ∀ n (u : ι), 0 ≤ d n u ∧ d n u ≤ 1 := fun n u ↦ by
    rcases hd n u with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hA_diag : ∀ n (u : ι), A n u u = 0 := fun n u ↦ by
    simp [A, maskedLayerMatrix_apply, hdiag u]
  have hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0 := fun n u v huv hnadj ↦ by
    simp [A, maskedLayerMatrix_apply, hsupp u v huv hnadj]
  have hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w := fun n u w ↦ by
    have hdu := (hd_bounds n u).1; have hdw := (hd_bounds n w).1
    have hat := hnonneg u w
    simp only [A, maskedLayerMatrix_apply]; positivity
  have hA_entry : ∀ n (u v : ι), |A n u v| ≤ α := fun n u v ↦ by
    have hdu := hd_bounds n u; have hdv := hd_bounds n v
    have hat := hnonneg u v
    rw [abs_of_nonneg (hA_nonneg n u v)]
    simp only [A, maskedLayerMatrix_apply]
    have h1 : d n u * Atilde u v ≤ 1 := by
      simpa only [mul_one] using mul_le_mul hdu.2 (hle1 u v) hat zero_le_one
    have h2 : d n u * Atilde u v * d n v ≤ 1 := by
      simpa only [mul_one] using mul_le_mul h1 hdv.2 (hd_bounds n v).1 zero_le_one
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hα
  have hB_herm : ∀ n, (B n).IsHermitian := fun n ↦ hA_herm (p n)
  have hB_spec : ∀ n (i : ι), (hB_herm n).eigenvalues i ∈ Set.Icc (-cα) cα :=
    fun n i ↦ hA_spec (p n) i
  have hs_bound : ∀ n, |s n| ≤ 1 := fun n ↦ by dsimp [s]; split_ifs <;> norm_num
  have hW_rank2 : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m) := by
    intro m hm
    rcases htrans m hm with ⟨hstep, hother⟩
    dsimp [W, A, B, p, s]; rw [layerDiffMatrix_def]
    rcases hstep with ⟨hm1, hm0⟩ | ⟨hm0, hm1⟩
    · simp only [hm1, ↓reduceIte]
      exact maskedLayerMatrix_downdate_eq α hsym hdiag (idx m) hm1 hm0 hother
    · have hne : d m (idx m) ≠ 1 := by rw [hm0]; norm_num
      simp only [hne, ↓reduceIte]
      exact maskedLayerMatrix_update_eq α hsym hdiag (idx m) hm0 hm1 hother
  have hdir : ∀ m ∈ Finset.Ico k ℓ,
      (s m = -1 ∧ B m = A m) ∨ (s m = 1 ∧ B m = A (m + 1)) := fun m _ ↦ by
    by_cases h : d m (idx m) = 1
    · exact .inl ⟨by simp [s, h], by simp [B, p, h]⟩
    · exact .inr ⟨by simp [s, h], by simp [B, p, h]⟩
  exact blockProductChain_mulVec_one_euclidNorm_le_of_layerDiff hc0 hc1 hα hcmax hA_herm
    hA_spec hA_diag hA_supp hA_nonneg hB_herm hB_spec (fun n u ↦ hA_diag (p n) u)
    (fun n u v huv hnadj ↦ hA_supp (p n) u v huv hnadj) (fun n u v ↦ hA_entry (p n) u v)
    (fun n u w ↦ hA_nonneg (p n) u w) hs_bound hdeg hkl (fun _ _ ↦ rfl) hW_rank2 hdir hreach
    hkatz

/-- **Proposition 4.7 (`prop:block_decay`)** directly on the `(k, ℓ)` block (`k < ℓ`) of `K(M_L)`
for a masked temporal multiplex network `A_n = α D_n Ã D_n` with `W_m = A_{m+1} - A_m`. -/
theorem maskedSupraMatrix_resolvent_blockEntry_mulVec_one_euclidNorm_le_prop47
    {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj]
    {Atilde : Matrix ι ι ℝ} {d : ℕ → ι → ℝ} {idx : ℕ → ι}
    {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hsym : Atilde.IsSymm)
    (hdiag : ∀ u : ι, Atilde u u = 0)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → Atilde u v = 0)
    (hnonneg : ∀ u v : ι, 0 ≤ Atilde u v)
    (hle1 : ∀ u v : ι, Atilde u v ≤ 1)
    (hd : ∀ n (u : ι), d n u = 0 ∨ d n u = 1)
    (hA_spec : ∀ n (i : ι),
      (maskedLayerMatrix_isHermitian α (d n) hsym).eigenvalues i ∈ Set.Icc (-cα) cα)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    {k ℓ : Fin L} (hkl : k < ℓ)
    (htrans : ∀ m ∈ Finset.Ico k.1 ℓ.1,
      ((d m (idx m) = 1 ∧ d (m + 1) (idx m) = 0) ∨
        (d m (idx m) = 0 ∧ d (m + 1) (idx m) = 1)) ∧
      ∀ u : ι, u ≠ idx m → d (m + 1) u = d m u)
    (hreach : ∀ m ∈ Finset.Ico k.1 (ℓ.1 - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (maskedLayerMatrix α (d ℓ.1) Atilde) i| ≤ cmax) :
    euclidNorm
        (blockEntry
          (resolvent
            (failureAwareSupraMatrix
              (fun m : Fin L ↦ maskedLayerMatrix α (d m.1) Atilde)
              (fun m : Fin L ↦
                layerDiffMatrix (fun n ↦ maskedLayerMatrix α (d n) Atilde) m.1)))
          k ℓ *ᵥ 1) ≤
      propBlockDecayPrefactor cα α gmax ℓ.1 cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k.1 (ℓ.1 - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  have hunit : ∀ m : Fin L, IsUnit (1 - maskedLayerMatrix α (d m.1) Atilde) := fun m ↦
    resolvent_isUnit_of_eigenvalues_Icc (maskedLayerMatrix_isHermitian α (d m.1) hsym) hc1
      (hA_spec m.1)
  rw [blockEntry_resolvent_failureAwareSupraMatrix_eq_blockProductChain
    (A := fun n ↦ maskedLayerMatrix α (d n) Atilde)
    (layerDiffMatrix (fun n ↦ maskedLayerMatrix α (d n) Atilde)) hunit (le_of_lt hkl)]
  exact maskedBlockProductChain_mulVec_one_euclidNorm_le_prop47 hc0 hc1 hα hcmax hsym hdiag
    hsupp hnonneg hle1 hd hA_spec hdeg hkl htrans hreach hkatz

/-- Unconditional 6-layer (`L = 6`, `k = 0`, `ℓ = 5`) non-vacuity witness for Proposition 4.7
(`prop_block_decay`) on the 3-vertex path graph `P_3` with alternating downdate/update
transitions (`1 ↦ 0 ↦ 1` on vertex `0`, `1 ↦ 0 ↦ 1` on vertex `2`, `1 ↦ 0` on vertex `1`),
`c_α = 1 / 2`, `α = 1 / 3`, and `g_max = 2` (so `α g_max = 2 / 3 > c_α` and the telescoped
exponent `(ℓ + 1) / 2 = 3 < 4 = ℓ - k - 1`). -/
theorem nonvacuity_prop_block_decay :
    let P3 : SimpleGraph (Fin 3) := {
      Adj := fun i j ↦ (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
    let d : ℕ → Fin 3 → ℝ := fun
      | 0 => ![1, 1, 1]
      | 1 => ![0, 1, 1]
      | 2 => ![1, 1, 1]
      | 3 => ![1, 1, 0]
      | 4 => ![1, 1, 1]
      | _ => ![1, 0, 1]
    let A : ℕ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun n ↦ maskedLayerMatrix (1 / 3) (d n) (P3.adjMatrix ℝ)
    let W : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun m ↦ layerDiffMatrix A m
    let idx : ℕ → Fin 3 := fun
      | 0 => 0
      | 1 => 0
      | 2 => 2
      | 3 => 2
      | _ => 1
    ((1 / 2 : ℝ) < (1 / 3 : ℝ) * (2 : ℕ)) ∧
    ((5 + 1) / 2 < 5 - 0 - 1) ∧
    euclidNorm
        (blockEntry
          (resolvent (failureAwareSupraMatrix (fun m : Fin 6 ↦ A m.1) (fun m : Fin 6 ↦ W m.1)))
          (0 : Fin 6) (5 : Fin 6) *ᵥ 1) ≤
      propBlockDecayPrefactor (1 / 2) (1 / 3) 2 5 1 *
        (decayRate (1 / 2)) ^
          (∑ m ∈ Finset.Ico 0 4, ((P3.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  intro P3 d A W idx
  have hsym : (P3.adjMatrix ℝ).IsSymm := P3.isSymm_adjMatrix
  have hdiag : ∀ u : Fin 3, P3.adjMatrix ℝ u u = 0 := fun u ↦ by
    simp [SimpleGraph.adjMatrix_apply]
  have hsupp : ∀ u v : Fin 3, u ≠ v → ¬P3.Adj u v → P3.adjMatrix ℝ u v = 0 :=
    fun u v _ hnadj ↦ by simp [SimpleGraph.adjMatrix_apply, hnadj]
  have hnonneg : ∀ u v : Fin 3, 0 ≤ P3.adjMatrix ℝ u v := fun u v ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hle1 : ∀ u v : Fin 3, P3.adjMatrix ℝ u v ≤ 1 := fun u v ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hd_bin : ∀ n (i : Fin 3), d n i = 0 ∨ d n i = 1 := fun n i ↦ by
    rcases n with _ | _ | _ | _ | _ | _ <;> fin_cases i <;> simp [d]
  have hd_sq : ∀ n (i : Fin 3), d n i ^ 2 ≤ 1 := fun n i ↦ by
    rcases hd_bin n i with h | h <;> rw [h] <;> norm_num
  have hA_norm_sq : ∀ n (v : Fin 3 → ℝ),
      ∑ i : Fin 3, (A n *ᵥ v) i ^ 2 ≤ (1 / 4 : ℝ) * ∑ i : Fin 3, v i ^ 2 := by
    intro n v
    have h00 : ¬P3.Adj 0 0 := P3.loopless.irrefl 0
    have h11 : ¬P3.Adj 1 1 := P3.loopless.irrefl 1
    have h22 : ¬P3.Adj 2 2 := P3.loopless.irrefl 2
    have h01 : P3.Adj 0 1 := by simp [P3]
    have h10 : P3.Adj 1 0 := h01.symm
    have h12 : P3.Adj 1 2 := by simp [P3]
    have h21 : P3.Adj 2 1 := h12.symm
    have h02 : ¬P3.Adj 0 2 := by simp [P3]
    have h20 : ¬P3.Adj 2 0 := by simp [P3]
    have hrow0 : (A n *ᵥ v) 0 = (1 / 3 : ℝ) * (d n 0 * d n 1 * v 1) := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, maskedLayerMatrix_apply,
        SimpleGraph.adjMatrix_apply, h00, h01, h02, ↓reduceIte]
      ring
    have hrow1 : (A n *ᵥ v) 1 =
        (1 / 3 : ℝ) * (d n 1 * d n 0 * v 0 + d n 1 * d n 2 * v 2) := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, maskedLayerMatrix_apply,
        SimpleGraph.adjMatrix_apply, h10, h11, h12, ↓reduceIte]
      ring
    have hrow2 : (A n *ᵥ v) 2 = (1 / 3 : ℝ) * (d n 2 * d n 1 * v 1) := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, maskedLayerMatrix_apply,
        SimpleGraph.adjMatrix_apply, h20, h21, h22, ↓reduceIte]
      ring
    have hprod_sq : ∀ a b x : ℝ, a ^ 2 ≤ 1 → b ^ 2 ≤ 1 → (a * b * x) ^ 2 ≤ x ^ 2 := by
      intro a b x ha hb
      have hab : a ^ 2 * b ^ 2 ≤ 1 := by
        simpa only [one_mul] using mul_le_mul ha hb (sq_nonneg b) zero_le_one
      calc (a * b * x) ^ 2 = (a ^ 2 * b ^ 2) * x ^ 2 := by ring
        _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg x)
        _ = x ^ 2 := one_mul _
    have hd0 := hd_sq n 0; have hd1 := hd_sq n 1; have hd2 := hd_sq n 2
    have hsq0 : (A n *ᵥ v) 0 ^ 2 ≤ (1 / 9 : ℝ) * v 1 ^ 2 := by
      rw [hrow0, mul_pow, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      exact mul_le_mul_of_nonneg_left (hprod_sq _ _ _ hd0 hd1) (by norm_num)
    have hsq2 : (A n *ᵥ v) 2 ^ 2 ≤ (1 / 9 : ℝ) * v 1 ^ 2 := by
      rw [hrow2, mul_pow, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      exact mul_le_mul_of_nonneg_left (hprod_sq _ _ _ hd2 hd1) (by norm_num)
    have hsq1 : (A n *ᵥ v) 1 ^ 2 ≤ (2 / 9 : ℝ) * (v 0 ^ 2 + v 2 ^ 2) := by
      have hcs : (d n 1 * d n 0 * v 0 + d n 1 * d n 2 * v 2) ^ 2 ≤
          2 * ((d n 1 * d n 0 * v 0) ^ 2 + (d n 1 * d n 2 * v 2) ^ 2) := by
        nlinarith only [sq_nonneg (d n 1 * d n 0 * v 0 - d n 1 * d n 2 * v 2)]
      have hterm0 : (d n 1 * d n 0 * v 0) ^ 2 ≤ v 0 ^ 2 := hprod_sq _ _ _ hd1 hd0
      have hterm2 : (d n 1 * d n 2 * v 2) ^ 2 ≤ v 2 ^ 2 := hprod_sq _ _ _ hd1 hd2
      rw [hrow1, mul_pow, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      linarith only [hcs, hterm0, hterm2]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h29 : (1 / 9 : ℝ) * v 1 ^ 2 + (2 / 9) * (v 0 ^ 2 + v 2 ^ 2) + (1 / 9) * v 1 ^ 2 =
        (2 / 9) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
    have hv_sum : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
    linarith only [hsq0, hsq1, hsq2, h29, hv_sum]
  have hA_spec : ∀ n (k : Fin 3),
      (maskedLayerMatrix_isHermitian (1 / 3) (d n) hsym).eigenvalues k ∈
        Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro n k
    let hAh := maskedLayerMatrix_isHermitian (1 / 3) (d n) hsym
    set v : Fin 3 → ℝ := (hAh.eigenvectorBasis k).ofLp
    have hv_eq : A n *ᵥ v = hAh.eigenvalues k • v := hAh.mulVec_eigenvectorBasis k
    have hnorm : ‖hAh.eigenvectorBasis k‖ = 1 := hAh.eigenvectorBasis.orthonormal.1 k
    have hsum1 : ∑ i : Fin 3, v i ^ 2 = 1 := by
      have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [v, Real.norm_eq_abs, sq_abs] using hsq
    have hbound := hA_norm_sq n v
    rw [hv_eq, hsum1, mul_one] at hbound
    have hmul : ∑ i : Fin 3, (hAh.eigenvalues k • v) i ^ 2 =
        hAh.eigenvalues k ^ 2 * ∑ i : Fin 3, v i ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [hmul, hsum1, mul_one] at hbound
    rw [Set.mem_Icc]; constructor <;> nlinarith only [hbound]
  have hdeg : ∀ v : Fin 3, (P3.neighborFinset v).card ≤ 2 := fun v ↦ by
    have hsub : P3.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_erase.mpr ⟨(P3.ne_of_adj hu).symm, Finset.mem_univ u⟩
    calc (P3.neighborFinset v).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  have htrans : ∀ m ∈ Finset.Ico 0 5,
      ((d m (idx m) = 1 ∧ d (m + 1) (idx m) = 0) ∨
        (d m (idx m) = 0 ∧ d (m + 1) (idx m) = 1)) ∧
      ∀ u : Fin 3, u ≠ idx m → d (m + 1) u = d m u := by
    intro m hm
    have hm_lt : m < 5 := (Finset.mem_Ico.mp hm).2
    interval_cases m <;> refine ⟨?_, fun u hu ↦ ?_⟩
    · left; norm_num [d, idx]
    · fin_cases u <;> simp_all [d, idx]
    · right; norm_num [d, idx]
    · fin_cases u <;> simp_all [d, idx]
    · left; norm_num [d, idx]
    · fin_cases u <;> simp_all [d, idx]
    · right; norm_num [d, idx]
    · fin_cases u <;> simp_all [d, idx]
    · left; norm_num [d, idx]
    · fin_cases u <;> simp_all [d, idx]
  have hadj01 : P3.Adj 0 1 := by simp [P3]
  have hadj12 : P3.Adj 1 2 := by simp [P3]
  have hreach02 : P3.Reachable 0 2 := hadj01.reachable.trans hadj12.reachable
  have hreach : ∀ m ∈ Finset.Ico 0 4, P3.Reachable (idx m) (idx (m + 1)) := by
    intro m hm
    have hm_lt : m < 4 := (Finset.mem_Ico.mp hm).2
    interval_cases m
    · exact SimpleGraph.Reachable.refl 0
    · exact hreach02
    · exact SimpleGraph.Reachable.refl 2
    · exact hadj12.symm.reachable
  have hkatz5 : ∀ i : Fin 3, |katzCentrality (A 5) i| ≤ 1 := fun i ↦ by
    have hA5 : A 5 = 0 := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [A, maskedLayerMatrix_apply, SimpleGraph.adjMatrix_apply,
        P3, d]
    rw [hA5, katzCentrality_def, resolvent_def, sub_zero, inv_one, Matrix.one_mulVec]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact maskedSupraMatrix_resolvent_blockEntry_mulVec_one_euclidNorm_le_prop47
    (L := 6) (G := P3) (Atilde := P3.adjMatrix ℝ) (d := d) (idx := idx)
    (cα := 1 / 2) (α := 1 / 3) (cmax := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsym hdiag hsupp hnonneg hle1 hd_bin hA_spec hdeg (by decide : (0 : Fin 6) < 5)
    htrans hreach hkatz5

end Proposition47Bounds

end Papers.arxiv_2609_24638
