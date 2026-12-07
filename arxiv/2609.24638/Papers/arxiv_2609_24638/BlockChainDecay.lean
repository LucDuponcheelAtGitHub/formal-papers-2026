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
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2609_24638.ResolventDecay

/-!
# Single-Chain Block Factorization and Decay Bounds

This module formalizes the rank-2 factorization and Euclidean norm decay bounds for a single
upper-triangular resolvent product chain `X_{k,ℓ} 1` from Section 4 and Appendix B of Bergermann,
Gravili, Simoncini, and Stoll (*Edge-based Katz centralities for spatio-temporal multiplex
networks*, `arXiv:2609.24638v2`), covering both the `B m = A (m + 1) ∨ B (m + 1) = A (m + 1)`
single-edge update case and the entrywise-nonnegative domination variant `0 ≤ A, B ≤ A_full`.

## Main declarations

* `blockProductChain`, `rankTwoLeftFactor`, `rankTwoRightFactor`,
  `singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose`, `coreInteractionMatrix`,
  `blockProductChain_eq_rankTwo_core_prod`: rank-2 factorization `W_m = U_m Û_mᵀ` and `2 × 2`
  core interaction chain representation of `X_{k,ℓ}`.
* `coreInteractionMatrix_eq_zero_of_not_reachable`, `resolvent_mul_self_eq_sub_one`,
  `self_mul_resolvent_eq_sub_one`, `coreInteractionMatrix_mulVec_euclidNorm_le`,
  `coreInteractionMatrix_mulVec_euclidNorm_le_of_nonneg_le`: vanishing across disconnected
  components and Euclidean operator-norm decay bounds for `T_m`.
* `leftBoundary_mulVec_euclidNorm_le`, `rightBoundary_mulVec_euclidNorm_le`,
  `blockDecayPrefactor`, `blockProductChain_mulVec_one_eq_zero_of_not_reachable`,
  `blockProductChain_mulVec_one_euclidNorm_le`,
  `blockProductChain_mulVec_one_euclidNorm_le_of_nonneg_le`: boundary factor bounds and full
  chain exponential decay bounds on `‖X_{k,ℓ} 1‖₂`.

## Source correspondence

* **Proposition 4.7 & Appendix B** (`prop:block_decay`, `eq:bound_entries`, `app:proof_prop_4.4`):
  * Step 1 (factorization): `rankTwoLeftFactor`, `rankTwoRightFactor`,
    `singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose`, `coreInteractionMatrix`,
    `blockProductChain_eq_rankTwo_core_prod`.
  * Step 2 (`T_m` entry and norm bounds): `coreInteractionMatrix_eq_zero_of_not_reachable`,
    `coreInteractionMatrix_mulVec_euclidNorm_le`,
    `coreInteractionMatrix_mulVec_euclidNorm_le_of_nonneg_le`.
  * Step 3 (boundary bounds): `leftBoundary_mulVec_euclidNorm_le`,
    `rightBoundary_mulVec_euclidNorm_le`.
  * Step 4 (assembly): `blockDecayPrefactor`,
    `blockProductChain_mulVec_one_eq_zero_of_not_reachable`,
    `blockProductChain_mulVec_one_euclidNorm_le`,
    `blockProductChain_mulVec_one_euclidNorm_le_of_nonneg_le`.

## Formalization Notes

* In Proposition 4.7 (`prop:block_decay`, `main.tex:528-535`), the stated prefactor exponent is
  `ℓ / 2` whereas the Appendix B chain factorization (`app:proof_prop_4.4`, `main.tex:1691-1759`)
  multiplies `ℓ - k - 1` interior `2 × 2` factors `T_m` with boundary factor
  `√2 (1 + α g_max)² (1 - c_α)⁻¹ [c_ℓ]_max`; `blockDecayPrefactor` uses the Appendix B formula.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section RankTwoFactorization

/-- Upper-triangular resolvent product chain
`X_{k,ℓ} = (∏_{m=k}^{ℓ-1} K(A_m) W_m) K(A_ℓ)` for `k ≤ ℓ`. -/
noncomputable def blockProductChain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : ℕ → Matrix ι ι ℝ) (k ℓ : ℕ) : Matrix ι ι ℝ :=
  ((List.range' k (ℓ - k)).map fun m ↦ resolvent (A m) * W m).prod * resolvent (A ℓ)

lemma blockProductChain_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : ℕ → Matrix ι ι ℝ) (k ℓ : ℕ) :
    blockProductChain A W k ℓ =
      ((List.range' k (ℓ - k)).map fun m ↦ resolvent (A m) * W m).prod * resolvent (A ℓ) := by
  rfl

@[simp] lemma blockProductChain_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : ℕ → Matrix ι ι ℝ) (k : ℕ) : blockProductChain A W k k = resolvent (A k) := by
  simp [blockProductChain_def]

lemma blockProductChain_succ_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : ℕ → Matrix ι ι ℝ) {k ℓ : ℕ} (hkl : k < ℓ) :
    blockProductChain A W k ℓ = resolvent (A k) * W k * blockProductChain A W (k + 1) ℓ := by
  have hsub : ℓ - k = (ℓ - (k + 1)) + 1 := by omega
  rw [blockProductChain_def, blockProductChain_def, hsub, List.range'_succ, List.map_cons,
    List.prod_cons, mul_assoc]

/-- Left `N × 2` rank-2 factor `U_m = [s_m e_{i_m}, s_m a_{i_m}]`. -/
def rankTwoLeftFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) (B : Matrix ι ι ℝ) (j : ι) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i r ↦ if r = 0 then s * basisVec j i else s * adjCol B j i

lemma rankTwoLeftFactor_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) (B : Matrix ι ι ℝ) (j : ι) :
    rankTwoLeftFactor s B j =
      Matrix.of fun i r ↦ if r = 0 then s * basisVec j i else s * adjCol B j i := by rfl

@[simp] lemma rankTwoLeftFactor_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) (B : Matrix ι ι ℝ) (j i : ι) (r : Fin 2) :
    rankTwoLeftFactor s B j i r = if r = 0 then s * basisVec j i else s * adjCol B j i := by rfl

/-- Right `N × 2` rank-2 factor `Û_m = [a_{i_m}, e_{i_m}]`. -/
def rankTwoRightFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (j : ι) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i r ↦ if r = 0 then adjCol B j i else basisVec j i

lemma rankTwoRightFactor_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (j : ι) :
    rankTwoRightFactor B j =
      Matrix.of fun i r ↦ if r = 0 then adjCol B j i else basisVec j i := by rfl

@[simp] lemma rankTwoRightFactor_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (j i : ι) (r : Fin 2) :
    rankTwoRightFactor B j i r = if r = 0 then adjCol B j i else basisVec j i := by rfl

/-- Rank-2 outer-product factorization `W_m = U_m Û_mᵀ` of a single-edge update matrix. -/
theorem singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℝ) (B : Matrix ι ι ℝ) (j : ι) :
    singleEdgeRankTwoUpdate s B j = rankTwoLeftFactor s B j * (rankTwoRightFactor B j)ᵀ := by
  ext u v; simp only [singleEdgeRankTwoUpdate_apply, Matrix.mul_apply, Fin.sum_univ_two,
    rankTwoLeftFactor_apply, Matrix.transpose_apply, rankTwoRightFactor_apply,
    basisVec_apply, adjCol_apply]
  norm_num; split_ifs <;> ring

/-- Core `2 × 2` interaction matrix `T_m = Û_mᵀ K(A_{m+1}) U_{m+1}` between consecutive
single-edge updates. -/
noncomputable def coreInteractionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (rankTwoRightFactor (B m) (idx m))ᵀ * resolvent (A (m + 1)) *
    rankTwoLeftFactor (s (m + 1)) (B (m + 1)) (idx (m + 1))

lemma coreInteractionMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) :
    coreInteractionMatrix A B s idx m =
      (rankTwoRightFactor (B m) (idx m))ᵀ * resolvent (A (m + 1)) *
        rankTwoLeftFactor (s (m + 1)) (B (m + 1)) (idx (m + 1)) := by rfl

private lemma coreInteractionMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) (r c : Fin 2) :
    coreInteractionMatrix A B s idx m r c =
      ∑ u : ι, ∑ w : ι,
        (if r = 0 then B m u (idx m) else if u = idx m then 1 else 0) * resolvent (A (m + 1)) u w *
          (if c = 0 then (if w = idx (m + 1) then s (m + 1) else 0)
            else s (m + 1) * B (m + 1) w (idx (m + 1))) := by
  rw [coreInteractionMatrix_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankTwoRightFactor_apply,
    rankTwoLeftFactor_apply, adjCol_apply, basisVec_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hc hu <;> simp [Finset.sum_mul]

private lemma coreInteractionMatrix_00 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) :
    coreInteractionMatrix A B s idx m 0 0 =
      s (m + 1) * ∑ u : ι, B m u (idx m) * resolvent (A (m + 1)) u (idx (m + 1)) := by
  rw [coreInteractionMatrix_apply]
  simp only [↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma coreInteractionMatrix_01 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) :
    coreInteractionMatrix A B s idx m 0 1 =
      s (m + 1) * ∑ u : ι, ∑ w : ι,
        B m u (idx m) * resolvent (A (m + 1)) u w * B (m + 1) w (idx (m + 1)) := by
  rw [coreInteractionMatrix_apply]; simp only [↓reduceIte, one_ne_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring

private lemma coreInteractionMatrix_10 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) :
    coreInteractionMatrix A B s idx m 1 0 =
      s (m + 1) * resolvent (A (m + 1)) (idx m) (idx (m + 1)) := by
  rw [coreInteractionMatrix_apply]; simp only [one_ne_zero, ↓reduceIte, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, mul_ite, mul_zero]; ring

private lemma coreInteractionMatrix_11 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) :
    coreInteractionMatrix A B s idx m 1 1 =
      s (m + 1) * ∑ w : ι, B (m + 1) w (idx (m + 1)) * resolvent (A (m + 1)) (idx m) w := by
  rw [coreInteractionMatrix_apply, Finset.sum_eq_single (idx m)]
  · simp only [one_ne_zero, ↓reduceIte, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Factorization of the upper-triangular resolvent chain into `N × 2` rank-2 factors and `2 × 2`
core interaction matrices `T_m` for `k < ℓ`. -/
theorem blockProductChain_eq_rankTwo_core_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) {k ℓ : ℕ} (hkl : k < ℓ)
    (hW : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m)) :
    blockProductChain A W k ℓ =
      resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k) *
        ((List.range' k ((ℓ - 1) - k)).map (coreInteractionMatrix A B s idx)).prod *
        (rankTwoRightFactor (B (ℓ - 1)) (idx (ℓ - 1)))ᵀ * resolvent (A ℓ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkl
  induction d with
  | zero =>
    have hWk := hW k (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    simp [blockProductChain_def, hWk, singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose]
    simp only [Matrix.mul_assoc]
  | succ d ih =>
    let m' := k + d + 1
    have hW_step : ∀ m ∈ Finset.Ico k m', W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m) :=
      fun m hm ↦ hW m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1, by
        have := (Finset.mem_Ico.mp hm).2; dsimp [m'] at this; omega⟩)
    have hWm' := hW m' (Finset.mem_Ico.mpr ⟨by dsimp [m']; omega, by dsimp [m']; omega⟩)
    have ih' : blockProductChain A W k m' =
        resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k) *
          ((List.range' k ((m' - 1) - k)).map (coreInteractionMatrix A B s idx)).prod *
          (rankTwoRightFactor (B (m' - 1)) (idx (m' - 1)))ᵀ * resolvent (A m') :=
      ih (by omega) hW_step
    have hprod_split : blockProductChain A W k (m' + 1) =
        blockProductChain A W k m' * W m' * resolvent (A (m' + 1)) := by
      rw [blockProductChain_def, blockProductChain_def, show m' + 1 - k = (m' - k) + 1 by omega,
        List.range'_concat, Nat.one_mul, show k + (m' - k) = m' by omega, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton]; simp only [Matrix.mul_assoc]
    rw [show k + (d + 1) + 1 = m' + 1 by dsimp [m']; omega, hprod_split, ih', hWm',
      singleEdgeRankTwoUpdate_eq_rankTwoFactor_mul_transpose, show m' + 1 - 1 = m' by omega,
      show m' - k = (m' - 1 - k) + 1 by dsimp [m']; omega, List.range'_concat, Nat.one_mul,
      show k + (m' - 1 - k) = m' - 1 by dsimp [m']; omega, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, coreInteractionMatrix_def,
      show m' - 1 + 1 = m' by omega]
    simp only [Matrix.mul_assoc]

end RankTwoFactorization

section BlockDecayBounds

private lemma isHermitian_symm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u w : ι) :
    M u w = M w u := by
  have hh := congrFun (congrFun hM w) u
  simpa only [Matrix.conjTranspose_apply, star_trivial] using hh

private lemma sum_col_eq_neighbor_sum {ι : Type*} [Fintype ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {B : Matrix ι ι ℝ}
    (hdiag : ∀ u : ι, B u u = 0) (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0)
    (j : ι) (g : ι → ℝ) :
    ∑ u : ι, B u j * g u = ∑ u ∈ G.neighborFinset j, B u j * g u := by
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] at hu
  by_cases huj : u = j
  · subst huj; simp [hdiag u]
  · simp [hsupp u j huj hu]

private lemma row_abs_sum_le_alpha_mul_deg {ι : Type*} [Fintype ι] {G : SimpleGraph ι}
    [DecidableRel G.Adj] {B : Matrix ι ι ℝ} {α : ℝ} (hα : 0 ≤ α) (hdiag : ∀ u : ι, B u u = 0)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0) (hentry : ∀ u v : ι, |B u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (j : ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ u : ι, G.Adj u j → |f u| ≤ M) :
    |∑ u : ι, B u j * f u| ≤ α * (gmax : ℝ) * M := by
  rw [sum_col_eq_neighbor_sum hdiag hsupp j f]
  calc |∑ u ∈ G.neighborFinset j, B u j * f u|
      ≤ ∑ u ∈ G.neighborFinset j, |B u j * f u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ G.neighborFinset j, α * M := Finset.sum_le_sum fun u hu ↦ by
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] at hu; rw [abs_mul]
        exact mul_le_mul (hentry u j) (hf u hu) (abs_nonneg _) hα
    _ = ((G.neighborFinset j).card : ℝ) * (α * M) := by simp
    _ ≤ (gmax : ℝ) * (α * M) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg j)) (by positivity)
    _ = α * (gmax : ℝ) * M := by ring

private lemma sq_sum_col_le {ι : Type*} [Fintype ι] {G : SimpleGraph ι} [DecidableRel G.Adj]
    {B : Matrix ι ι ℝ} {α : ℝ} (hα : 0 ≤ α) (hdiag : ∀ u : ι, B u u = 0)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0) (hentry : ∀ u v : ι, |B u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (j : ι) :
    ∑ u : ι, (B u j) ^ 2 ≤ (α * (gmax : ℝ)) ^ 2 := by
  simp_rw [sq]; rw [sum_col_eq_neighbor_sum hdiag hsupp j (fun u ↦ B u j)]
  have hle_deg : ∑ u ∈ G.neighborFinset j, B u j * B u j ≤ (gmax : ℝ) * α ^ 2 := by
    calc ∑ u ∈ G.neighborFinset j, B u j * B u j
        ≤ ∑ _u ∈ G.neighborFinset j, α ^ 2 := Finset.sum_le_sum fun u _ ↦ by
          have hb := hentry u j; rw [← sq, ← sq_abs]; nlinarith [abs_nonneg (B u j)]
      _ = ((G.neighborFinset j).card : ℝ) * α ^ 2 := by simp
      _ ≤ (gmax : ℝ) * α ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg j)) (sq_nonneg α)
  have hg_le : (gmax : ℝ) ≤ (gmax : ℝ) ^ 2 := by
    cases gmax with
    | zero => simp
    | succ n => have : (1 : ℝ) ≤ (n.succ : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _); nlinarith
  nlinarith [sq_nonneg α]

private lemma fin2_mulVec_euclidNorm_le {T : Matrix (Fin 2) (Fin 2) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ r c : Fin 2, |T r c| ≤ M) (v : Fin 2 → ℝ) :
    euclidNorm (T *ᵥ v) ≤ 2 * M * euclidNorm v := by
  have hrow : ∀ r : Fin 2, ((T *ᵥ v) r) ^ 2 ≤ (2 * M ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    intro r; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have ht0 : (T r 0) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; nlinarith [hb r 0, abs_nonneg (T r 0)]
    have ht1 : (T r 1) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; nlinarith [hb r 1, abs_nonneg (T r 1)]
    have hcs : (T r 0 * v 0 + T r 1 * v 1) ^ 2 ≤
        ((T r 0) ^ 2 + (T r 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (T r 0 * v 1 - T r 1 * v 0)]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [euclidNorm_fin2, euclidNorm_fin2]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]; have h0 := hrow 0; have h1 := hrow 1; linarith

/-- Vanishing of the core interaction matrix `T_m` when consecutive modified edges are in
different connected components of `G`. -/
theorem coreInteractionMatrix_eq_zero_of_not_reachable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι} {cα : ℝ}
    (hc1 : cα < 1) (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (m : ℕ) (hreach : ¬G.Reachable (idx m) (idx (m + 1))) :
    coreInteractionMatrix A B s idx m = 0 := by
  ext r c; rw [coreInteractionMatrix_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  have hu_reach : (if r = 0 then B m u (idx m) else if u = idx m then 1 else 0) = 0 ∨
      G.Reachable (idx m) u := by
    split_ifs with hr hui
    · by_cases hui' : u = idx m
      · exact .inl (by rw [hui', hB_diag])
      · by_cases hadj : G.Adj u (idx m)
        · exact .inr (SimpleGraph.Adj.reachable hadj).symm
        · exact .inl (hB_supp m u (idx m) hui' hadj)
    · exact .inr (by rw [hui])
    · exact .inl rfl
  have hw_reach : (if c = 0 then (if w = idx (m + 1) then s (m + 1) else 0)
      else s (m + 1) * B (m + 1) w (idx (m + 1))) = 0 ∨ G.Reachable w (idx (m + 1)) := by
    split_ifs with hc hwj
    · exact .inr (by rw [hwj])
    · exact .inl rfl
    · by_cases hwj' : w = idx (m + 1)
      · exact .inl (by rw [hwj', hB_diag, mul_zero])
      · by_cases hadj : G.Adj w (idx (m + 1))
        · exact .inr (SimpleGraph.Adj.reachable hadj)
        · exact .inl (by rw [hB_supp (m + 1) w (idx (m + 1)) hwj' hadj, mul_zero])
  rcases hu_reach with hu0 | hur
  · rw [hu0, zero_mul, zero_mul]
  · rcases hw_reach with hw0 | hwr
    · rw [hw0, mul_zero]
    · rw [resolvent_entry_eq_zero_of_not_reachable (hA_herm (m + 1)) hc1 (hA_spec (m + 1))
        (hA_supp (m + 1)) (fun huw ↦ hreach (hur.trans (huw.trans hwr))), mul_zero, zero_mul]

/-- Resolvent identity `K(M) M = K(M) - I` whenever `I - M` is nonsingular. -/
lemma resolvent_mul_self_eq_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit (1 - M)) : resolvent M * M = resolvent M - 1 := by
  have hinv : resolvent M * (1 - M) = 1 := by
    rw [resolvent_def]; exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  calc resolvent M * M = resolvent M * (1 - (1 - M)) := by rw [sub_sub_cancel]
    _ = resolvent M * 1 - resolvent M * (1 - M) := Matrix.mul_sub _ _ _
    _ = resolvent M - 1 := by rw [Matrix.mul_one, hinv]

/-- Resolvent identity `M K(M) = K(M) - I` whenever `I - M` is nonsingular. -/
lemma self_mul_resolvent_eq_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit (1 - M)) : M * resolvent M = resolvent M - 1 := by
  have hinv : (1 - M) * resolvent M = 1 := by
    rw [resolvent_def]; exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  calc M * resolvent M = (1 - (1 - M)) * resolvent M := by rw [sub_sub_cancel]
    _ = 1 * resolvent M - (1 - M) * resolvent M := Matrix.sub_mul _ _ _
    _ = resolvent M - 1 := by rw [Matrix.one_mul, hinv]

private lemma coreInteractionMatrix_10_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A : Matrix ι ι ℝ} {cα α : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1)
    (hα : 0 ≤ α) (hA_herm : A.IsHermitian)
    (hA_spec : ∀ k : ι, hA_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0) (gmax : ℕ) {i j : ι}
    (hreach : G.Reachable i j) :
    |resolvent A i j| ≤
      (1 + α * (gmax : ℝ)) * decayConst cα * (decayRate cα) ^ ((G.dist i j : ℤ) - 1) := by
  have hlam_pos := decayRate_pos hc0 hc1; have hC_pos := decayConst_pos hc1
  have hpow : decayRate cα ^ (G.dist i j) ≤ decayRate cα ^ ((G.dist i j : ℤ) - 1) := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ hlam_pos (le_of_lt (decayRate_lt_one cα)) (by omega)
  calc |resolvent A i j|
      ≤ decayConst cα * decayRate cα ^ (G.dist i j) :=
        abs_resolvent_entry_le_decay hA_herm hc1 hA_spec hA_supp hreach
    _ ≤ 1 * (decayConst cα * decayRate cα ^ ((G.dist i j : ℤ) - 1)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow (le_of_lt hC_pos)
    _ ≤ (1 + α * (gmax : ℝ)) * decayConst cα * (decayRate cα) ^ ((G.dist i j : ℤ) - 1) := by
        rw [mul_assoc (1 + α * (gmax : ℝ))]
        exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hα (Nat.cast_nonneg gmax)])
          (by positivity)

private lemma coreInteractionMatrix_00_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : Matrix ι ι ℝ} {cα α : ℝ} (hc0 : 0 < cα)
    (hc1 : cα < 1) (hα : 0 ≤ α) (hA_herm : A.IsHermitian)
    (hA_spec : ∀ k : ι, hA_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0) (hB_diag : ∀ u : ι, B u u = 0)
    (hB_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0) (hB_entry : ∀ u v : ι, |B u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) {i j : ι}
    (hreach : G.Reachable i j) :
    |∑ u : ι, B u i * resolvent A u j| ≤
      (1 + α * (gmax : ℝ)) * decayConst cα * (decayRate cα) ^ ((G.dist i j : ℤ) - 1) := by
  have hlam_pos := decayRate_pos hc0 hc1; have hC_pos := decayConst_pos hc1
  have hrow := row_abs_sum_le_alpha_mul_deg hα hB_diag hB_supp hB_entry hdeg i (by positivity)
    (fun u hu ↦ neighbor_resolvent_entry_le hc0 hc1 hA_herm hA_spec hA_supp hu hreach)
  calc |∑ u : ι, B u i * resolvent A u j|
      ≤ (1 + α * (gmax : ℝ)) * (decayConst cα * (decayRate cα) ^ ((G.dist i j : ℤ) - 1)) :=
        hrow.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by ring

private lemma coreInteractionMatrix_11_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : Matrix ι ι ℝ} {cα α : ℝ} (hc0 : 0 < cα)
    (hc1 : cα < 1) (hα : 0 ≤ α) (hA_herm : A.IsHermitian)
    (hA_spec : ∀ k : ι, hA_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0) (hB_diag : ∀ u : ι, B u u = 0)
    (hB_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0) (hB_entry : ∀ u v : ι, |B u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) {i j : ι}
    (hreach : G.Reachable i j) :
    |∑ w : ι, B w j * resolvent A i w| ≤
      (1 + α * (gmax : ℝ)) * decayConst cα * (decayRate cα) ^ ((G.dist i j : ℤ) - 1) := by
  simp_rw [isHermitian_symm (resolvent_isHermitian_of_isHermitian hA_herm) i]
  simpa only [SimpleGraph.dist_comm] using coreInteractionMatrix_00_le hc0 hc1 hα hA_herm
    hA_spec hA_supp hB_diag hB_supp hB_entry hdeg hreach.symm

private lemma coreInteractionMatrix_mulVec_euclidNorm_le_of_01 {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ}
    {idx : ℕ → ι} {cα α : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    (m : ℕ) (hreach : G.Reachable (idx m) (idx (m + 1)))
    (h01 : |∑ u : ι, ∑ w : ι,
        B m u (idx m) * resolvent (A (m + 1)) u w * B (m + 1) w (idx (m + 1))| ≤
      α * (gmax : ℝ) * (decayConst cα *
        (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1))) (v : Fin 2 → ℝ) :
    euclidNorm (coreInteractionMatrix A B s idx m *ᵥ v) ≤
      2 * (1 + α * (gmax : ℝ)) * decayConst cα *
        (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) * euclidNorm v := by
  have hlam_pos := decayRate_pos hc0 hc1; have hC_pos := decayConst_pos hc1
  set M := (1 + α * (gmax : ℝ)) * decayConst cα *
    (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)
  have h00 := coreInteractionMatrix_00_le hc0 hc1 hα (hA_herm (m + 1)) (hA_spec (m + 1))
    (hA_supp (m + 1)) (hB_diag m) (hB_supp m) (hB_entry m) hdeg hreach
  have h10 := coreInteractionMatrix_10_le hc0 hc1 hα (hA_herm (m + 1)) (hA_spec (m + 1))
    (hA_supp (m + 1)) gmax hreach
  have h11 := coreInteractionMatrix_11_le hc0 hc1 hα (hA_herm (m + 1)) (hA_spec (m + 1))
    (hA_supp (m + 1)) (hB_diag (m + 1)) (hB_supp (m + 1)) (hB_entry (m + 1)) hdeg hreach
  have h01' : |∑ u : ι, ∑ w : ι,
      B m u (idx m) * resolvent (A (m + 1)) u w * B (m + 1) w (idx (m + 1))| ≤ M := by
    rw [show M = (1 + α * (gmax : ℝ)) * (decayConst cα *
        (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) by dsimp [M]; ring]
    exact h01.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hsb := hs_bound (m + 1)
  have hentry : ∀ r c : Fin 2, |coreInteractionMatrix A B s idx m r c| ≤ M := by
    intro r c; fin_cases r <;> fin_cases c <;> dsimp
    · rw [coreInteractionMatrix_00, abs_mul]
      simpa only [one_mul] using mul_le_mul hsb h00 (abs_nonneg _) zero_le_one
    · rw [coreInteractionMatrix_01, abs_mul]
      simpa only [one_mul] using mul_le_mul hsb h01' (abs_nonneg _) zero_le_one
    · rw [coreInteractionMatrix_10, abs_mul]
      simpa only [one_mul] using mul_le_mul hsb h10 (abs_nonneg _) zero_le_one
    · rw [coreInteractionMatrix_11, abs_mul]
      simpa only [one_mul] using mul_le_mul hsb h11 (abs_nonneg _) zero_le_one
  have hfin2 := fin2_mulVec_euclidNorm_le (by positivity : 0 ≤ M) hentry v
  rwa [show 2 * M = 2 * (1 + α * (gmax : ℝ)) * decayConst cα *
    (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) by dsimp [M]; ring] at hfin2

/-- Euclidean operator norm bound on the `2 × 2` core interaction matrix
`T_m = Û_mᵀ K(A_{m+1}) U_{m+1}` between consecutive reachable single-edge updates when either
`B m = A (m + 1)` or `B (m + 1) = A (m + 1)`. -/
theorem coreInteractionMatrix_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι}
    {cα α : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (m : ℕ)
    (hBA : B m = A (m + 1) ∨ B (m + 1) = A (m + 1))
    (hreach : G.Reachable (idx m) (idx (m + 1))) (v : Fin 2 → ℝ) :
    euclidNorm (coreInteractionMatrix A B s idx m *ᵥ v) ≤
      2 * (1 + α * (gmax : ℝ)) * decayConst cα *
        (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) * euclidNorm v := by
  set i := idx m; set j := idx (m + 1)
  have hlam_pos := decayRate_pos hc0 hc1; have hC_pos := decayConst_pos hc1
  have hunit := resolvent_isUnit_of_eigenvalues_Icc (hA_herm (m + 1)) hc1 (hA_spec (m + 1))
  refine coreInteractionMatrix_mulVec_euclidNorm_le_of_01 hc0 hc1 hα hA_herm hA_spec hA_supp
    hB_diag hB_supp hB_entry hs_bound hdeg m hreach ?_ v
  rcases hBA with hBm | hBm1
  · have hsum_swap : ∑ u : ι, ∑ w : ι, B m u i * resolvent (A (m + 1)) u w * B (m + 1) w j =
        ∑ w : ι, B (m + 1) w j * (resolvent (A (m + 1)) - 1) i w := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hmul :
          ∑ u : ι, B m u i * resolvent (A (m + 1)) u w = (resolvent (A (m + 1)) - 1) i w := by
        rw [← self_mul_resolvent_eq_sub_one hunit, Matrix.mul_apply, hBm]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [isHermitian_symm (hA_herm (m + 1)) u i]
      rw [← hmul, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsum_swap]
    refine row_abs_sum_le_alpha_mul_deg hα (hB_diag (m + 1)) (hB_supp (m + 1)) (hB_entry (m + 1))
      hdeg j (M := decayConst cα * decayRate cα ^ ((G.dist i j : ℤ) - 1)) (by positivity)
      fun w hw ↦ ?_
    have hnb := neighbor_resolvent_entry_le hc0 hc1 (hA_herm (m + 1)) (hA_spec (m + 1))
      (hA_supp (m + 1)) hw hreach.symm
    rw [isHermitian_symm (resolvent_isHermitian_of_isHermitian (hA_herm (m + 1))) w i,
      SimpleGraph.dist_comm] at hnb
    exact le_trans (abs_resolvent_sub_one_entry_le (hA_herm (m + 1)) hc1 (hA_spec (m + 1)) i w) hnb
  · have hsum_eq : ∑ u : ι, ∑ w : ι, B m u i * resolvent (A (m + 1)) u w * B (m + 1) w j =
        ∑ u : ι, B m u i * (resolvent (A (m + 1)) - 1) u j := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmul : ∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j =
          (resolvent (A (m + 1)) - 1) u j := by
        rw [← resolvent_mul_self_eq_sub_one hunit, Matrix.mul_apply, hBm1]
      rw [← hmul, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hsum_eq]
    exact row_abs_sum_le_alpha_mul_deg hα (hB_diag m) (hB_supp m) (hB_entry m) hdeg i
      (M := decayConst cα * decayRate cα ^ ((G.dist i j : ℤ) - 1)) (by positivity) fun u hu ↦
        le_trans (abs_resolvent_sub_one_entry_le (hA_herm (m + 1)) hc1 (hA_spec (m + 1)) u j)
          (neighbor_resolvent_entry_le hc0 hc1 (hA_herm (m + 1)) (hA_spec (m + 1))
            (hA_supp (m + 1)) hu hreach)

/-- Entrywise-nonnegative domination variant of `coreInteractionMatrix_mulVec_euclidNorm_le`
assuming `0 ≤ A (m + 1) ≤ Afull` and `0 ≤ B (m + 1) · (idx (m + 1)) ≤ Afull · (idx (m + 1))`. -/
theorem coreInteractionMatrix_mulVec_euclidNorm_le_of_nonneg_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ}
    {idx : ℕ → ι} {Afull : Matrix ι ι ℝ} {cα α : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hAf_herm : Afull.IsHermitian) (hAf_spec : ∀ k : ι, hAf_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hAf_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → Afull u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (m : ℕ)
    (hAm1_nonneg : ∀ u w : ι, 0 ≤ A (m + 1) u w) (hAm1_le : ∀ u w : ι, A (m + 1) u w ≤ Afull u w)
    (hBm1_nonneg : ∀ w : ι, 0 ≤ B (m + 1) w (idx (m + 1)))
    (hBm1_le : ∀ w : ι, B (m + 1) w (idx (m + 1)) ≤ Afull w (idx (m + 1)))
    (hreach : G.Reachable (idx m) (idx (m + 1))) (v : Fin 2 → ℝ) :
    euclidNorm (coreInteractionMatrix A B s idx m *ᵥ v) ≤
      2 * (1 + α * (gmax : ℝ)) * decayConst cα *
        (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) * euclidNorm v := by
  set i := idx m; set j := idx (m + 1)
  have hlam_pos := decayRate_pos hc0 hc1; have hC_pos := decayConst_pos hc1
  have hunitAf := resolvent_isUnit_of_eigenvalues_Icc hAf_herm hc1 hAf_spec
  refine coreInteractionMatrix_mulVec_euclidNorm_le_of_01 hc0 hc1 hα hA_herm hA_spec hA_supp
    hB_diag hB_supp hB_entry hs_bound hdeg m hreach ?_ v
  have hsum_eq : ∑ u : ι, ∑ w : ι, B m u i * resolvent (A (m + 1)) u w * B (m + 1) w j =
      ∑ u : ι, B m u i * (∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hsum_eq]
  refine row_abs_sum_le_alpha_mul_deg hα (hB_diag m) (hB_supp m) (hB_entry m) hdeg i
    (M := decayConst cα * decayRate cα ^ ((G.dist i j : ℤ) - 1)) (by positivity) fun u hu ↦ ?_
  have hf_nonneg : 0 ≤ ∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (resolvent_entrywise_nonneg (hA_herm (m + 1))
      (le_of_lt hc0) hc1 (hA_spec (m + 1)) hAm1_nonneg u w) (hBm1_nonneg w)
  have hf_le : ∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j ≤ (resolvent Afull - 1) u j := by
    rw [← resolvent_mul_self_eq_sub_one hunitAf, Matrix.mul_apply]
    exact Finset.sum_le_sum fun w _ ↦ mul_le_mul
      (resolvent_entrywise_nonneg_le (hA_herm (m + 1)) hAf_herm (le_of_lt hc0) hc1
        (hA_spec (m + 1)) hAf_spec hAm1_nonneg hAm1_le u w)
      (hBm1_le w) (hBm1_nonneg w) (resolvent_entrywise_nonneg hAf_herm (le_of_lt hc0) hc1 hAf_spec
        (fun x y ↦ le_trans (hAm1_nonneg x y) (hAm1_le x y)) u w)
  calc |∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j|
      = ∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j := abs_of_nonneg hf_nonneg
    _ ≤ (resolvent Afull - 1) u j := hf_le
    _ ≤ |(resolvent Afull - 1) u j| := le_abs_self _
    _ ≤ |resolvent Afull u j| := abs_resolvent_sub_one_entry_le hAf_herm hc1 hAf_spec u j
    _ ≤ decayConst cα * (decayRate cα) ^ ((G.dist i j : ℤ) - 1) :=
        neighbor_resolvent_entry_le hc0 hc1 hAf_herm hAf_spec hAf_supp hu hreach

/-- Left boundary Euclidean norm bound:
`‖K(A_k) U_k w‖₂ ≤ (√2 (1 + α g_max) / (1 - c_α)) ‖w‖₂`. -/
theorem leftBoundary_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : Matrix ι ι ℝ} {s : ℝ} {j : ι} {cα α : ℝ}
    (hc1 : cα < 1) (hα : 0 ≤ α) (hA_herm : A.IsHermitian)
    (hA_spec : ∀ k : ι, hA_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hB_diag : ∀ u : ι, B u u = 0) (hB_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0)
    (hB_entry : ∀ u v : ι, |B u v| ≤ α) (hs_bound : |s| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (w : Fin 2 → ℝ) :
    euclidNorm ((resolvent A * rankTwoLeftFactor s B j) *ᵥ w) ≤
      (Real.sqrt 2 * (1 + α * (gmax : ℝ)) / (1 - cα)) * euclidNorm w := by
  have ha : 0 < 1 - cα := sub_pos.mpr hc1; rw [← Matrix.mulVec_mulVec]
  have hres := resolvent_mulVec_euclidNorm_le hA_herm hc1 hA_spec (rankTwoLeftFactor s B j *ᵥ w)
  have hU_eq :
      rankTwoLeftFactor s B j *ᵥ w = (s * w 0) • basisVec j + (s * w 1) • adjCol B j := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankTwoLeftFactor_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hbasis_norm : euclidNorm (basisVec j) = 1 := by rw [euclidNorm_def]; simp [basisVec_apply]
  have hadj_norm : euclidNorm (adjCol B j) ≤ α * (gmax : ℝ) := by
    rw [euclidNorm_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simpa [adjCol_apply] using sq_sum_col_le hα hB_diag hB_supp hB_entry hdeg j
  have hU_norm : euclidNorm (rankTwoLeftFactor s B j *ᵥ w) ≤
      Real.sqrt 2 * (1 + α * (gmax : ℝ)) * euclidNorm w := by
    rw [hU_eq]
    have htri := euclidNorm_add_le ((s * w 0) • basisVec j) ((s * w 1) • adjCol B j)
    rw [euclidNorm_smul, euclidNorm_smul, hbasis_norm, mul_one, abs_mul, abs_mul] at htri
    have h1 : |s| * |w 0| ≤ 1 * |w 0| := mul_le_mul_of_nonneg_right hs_bound (abs_nonneg _)
    have h2 : |s| * |w 1| * euclidNorm (adjCol B j) ≤ 1 * |w 1| * (α * (gmax : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs_bound (abs_nonneg _)) hadj_norm
        (euclidNorm_nonneg _) (by positivity)
    have hsum_w : |w 0| + |w 1| ≤ Real.sqrt 2 * euclidNorm w := by
      rw [euclidNorm_fin2, ← Real.sqrt_mul (by norm_num)]; refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (|w 0| - |w 1|), sq_abs (w 0), sq_abs (w 1)]
    have hlin : |w 0| + |w 1| * (α * (gmax : ℝ)) ≤ (1 + α * (gmax : ℝ)) * (|w 0| + |w 1|) := by
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), show 0 ≤ α * (gmax : ℝ) by positivity]
    calc euclidNorm ((s * w 0) • basisVec j + (s * w 1) • adjCol B j)
        ≤ |w 0| + |w 1| * (α * (gmax : ℝ)) := by linarith
      _ ≤ (1 + α * (gmax : ℝ)) * (Real.sqrt 2 * euclidNorm w) :=
          hlin.trans (mul_le_mul_of_nonneg_left hsum_w (by positivity))
      _ = Real.sqrt 2 * (1 + α * (gmax : ℝ)) * euclidNorm w := by ring
  calc euclidNorm (resolvent A *ᵥ (rankTwoLeftFactor s B j *ᵥ w))
      ≤ (1 / (1 - cα)) * (Real.sqrt 2 * (1 + α * (gmax : ℝ)) * euclidNorm w) :=
        le_trans hres (mul_le_mul_of_nonneg_left hU_norm (by positivity))
    _ = (Real.sqrt 2 * (1 + α * (gmax : ℝ)) / (1 - cα)) * euclidNorm w := by ring

/-- Right boundary Euclidean norm bound:
`‖Û_{ℓ-1}ᵀ K(A_ℓ) 1‖₂ ≤ (1 + α g_max) [c_ℓ]_max`. -/
theorem rightBoundary_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : Matrix ι ι ℝ} {j : ι} {α cmax : ℝ}
    (hα : 0 ≤ α) (hcmax : 0 ≤ cmax) (hB_diag : ∀ u : ι, B u u = 0)
    (hB_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0) (hB_entry : ∀ u v : ι, |B u v| ≤ α)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax)
    (hkatz : ∀ i : ι, |katzCentrality A i| ≤ cmax) :
    euclidNorm ((rankTwoRightFactor B j)ᵀ *ᵥ katzCentrality A) ≤
      (1 + α * (gmax : ℝ)) * cmax := by
  set z := (rankTwoRightFactor B j)ᵀ *ᵥ katzCentrality A
  have hz0 : |z 0| ≤ α * (gmax : ℝ) * cmax := by
    rw [show z 0 = ∑ u : ι, B u j * katzCentrality A u by
      simp [z, Matrix.mulVec, dotProduct, rankTwoRightFactor_apply, adjCol_apply]]
    exact row_abs_sum_le_alpha_mul_deg hα hB_diag hB_supp hB_entry hdeg j hcmax fun u _ ↦ hkatz u
  have hz1 : |z 1| ≤ cmax := by
    simpa [z, Matrix.mulVec, dotProduct, rankTwoRightFactor_apply, basisVec_apply] using hkatz j
  rw [euclidNorm_fin2]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq0 : z 0 ^ 2 ≤ (α * (gmax : ℝ) * cmax) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
  have hsq1 : z 1 ^ 2 ≤ cmax ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
  nlinarith [show 0 ≤ α * (gmax : ℝ) * cmax by positivity]

/-- Aggregate constant `C̄ = (√2 (1 + α g_max)^2 / (1 - c_α)) (2(1 + α g_max) C)^{ℓ - k - 1} c_max`
in the upper-triangular block decay bound. -/
noncomputable def blockDecayPrefactor (cα α : ℝ) (gmax k ℓ : ℕ) (cmax : ℝ) : ℝ :=
  (Real.sqrt 2 * (1 + α * (gmax : ℝ)) ^ 2 / (1 - cα)) *
    (2 * (1 + α * (gmax : ℝ)) * decayConst cα) ^ (ℓ - k - 1) * cmax

lemma blockDecayPrefactor_def (cα α : ℝ) (gmax k ℓ : ℕ) (cmax : ℝ) :
    blockDecayPrefactor cα α gmax k ℓ cmax =
      (Real.sqrt 2 * (1 + α * (gmax : ℝ)) ^ 2 / (1 - cα)) *
        (2 * (1 + α * (gmax : ℝ)) * decayConst cα) ^ (ℓ - k - 1) * cmax := by
  rfl

/-- Vanishing of `X_{k,ℓ} 1` when any consecutive pair of modified edges in `k .. ℓ - 2` lies in
disconnected components of `G`. -/
theorem blockProductChain_mulVec_one_eq_zero_of_not_reachable {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph ι} {A W B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι}
    {cα : ℝ} (hc1 : cα < 1) (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0) {k ℓ : ℕ} (hkl : k < ℓ)
    (hW : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (m : ℕ) (hm : m ∈ Finset.Ico k (ℓ - 1)) (hreach : ¬G.Reachable (idx m) (idx (m + 1))) :
    blockProductChain A W k ℓ *ᵥ 1 = 0 := by
  rw [blockProductChain_eq_rankTwo_core_prod A W B s idx hkl hW]
  have hm_bounds := Finset.mem_Ico.mp hm
  have hprod0 :
      ((List.range' k ((ℓ - 1) - k)).map (coreInteractionMatrix A B s idx)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨m, List.mem_range'.mpr ⟨m - k, by omega, by omega⟩,
      coreInteractionMatrix_eq_zero_of_not_reachable hc1 hA_herm hA_spec hA_supp hB_diag hB_supp
        m hreach⟩)
  simp [hprod0]

private lemma coreInteractionProd_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι} {cα α : ℝ}
    (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (gmax k d : ℕ)
    (hstep_bound : ∀ m ∈ Finset.Ico k (k + d), ∀ v : Fin 2 → ℝ,
      euclidNorm (coreInteractionMatrix A B s idx m *ᵥ v) ≤
        2 * (1 + α * (gmax : ℝ)) * decayConst cα *
          (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) * euclidNorm v)
    (w : Fin 2 → ℝ) :
    euclidNorm (((List.range' k d).map (coreInteractionMatrix A B s idx)).prod *ᵥ w) ≤
      (∏ m ∈ Finset.Ico k (k + d), 2 * (1 + α * (gmax : ℝ)) * decayConst cα *
        (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) * euclidNorm w := by
  have hlam_pos := decayRate_pos hc0 hc1; have hC_pos := decayConst_pos hc1
  induction d generalizing w with
  | zero => simp
  | succ d ihd =>
    rw [List.range'_concat, Nat.one_mul, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← Matrix.mulVec_mulVec]
    have hstep := hstep_bound (k + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) w
    have hrec := ihd
      (fun m hm v ↦ hstep_bound m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
        by have := (Finset.mem_Ico.mp hm).2; omega⟩) v)
      (coreInteractionMatrix A B s idx (k + d) *ᵥ w)
    set P := ∏ m ∈ Finset.Ico k (k + d), 2 * (1 + α * (gmax : ℝ)) * decayConst cα *
      (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)
    have hstep_mul : P * euclidNorm (coreInteractionMatrix A B s idx (k + d) *ᵥ w) ≤
        P * (2 * (1 + α * (gmax : ℝ)) * decayConst cα *
          (decayRate cα) ^ ((G.dist (idx (k + d)) (idx (k + d + 1)) : ℤ) - 1) * euclidNorm w) :=
      mul_le_mul_of_nonneg_left hstep (Finset.prod_nonneg fun m _ ↦ by positivity)
    refine le_trans hrec (le_trans hstep_mul ?_); dsimp [P]
    rw [show k + (d + 1) = (k + d) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : k ≤ k + d), ← mul_assoc]

private lemma blockProductChain_mulVec_one_euclidNorm_le_of_step {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph ι} [DecidableRel G.Adj] {A W B : ℕ → Matrix ι ι ℝ}
    {s : ℕ → ℝ} {idx : ℕ → ι} {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α)
    (hcmax : 0 ≤ cmax) (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) {k ℓ : ℕ} (hkl : k < ℓ)
    (hW : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hstep : ∀ m ∈ Finset.Ico k (ℓ - 1), ∀ v : Fin 2 → ℝ,
      euclidNorm (coreInteractionMatrix A B s idx m *ᵥ v) ≤
        2 * (1 + α * (gmax : ℝ)) * decayConst cα *
          (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) * euclidNorm v)
    (hkatz : ∀ i : ι, |katzCentrality (A ℓ) i| ≤ cmax) :
    euclidNorm (blockProductChain A W k ℓ *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax k ℓ cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
  have ha : 0 < 1 - cα := sub_pos.mpr hc1
  have hlam_pos := decayRate_pos hc0 hc1; have hC_pos := decayConst_pos hc1
  rw [blockProductChain_eq_rankTwo_core_prod A W B s idx hkl hW]
  set rvec := (rankTwoRightFactor (B (ℓ - 1)) (idx (ℓ - 1)))ᵀ *ᵥ katzCentrality (A ℓ)
  set Cprod := ((List.range' k ((ℓ - 1) - k)).map (coreInteractionMatrix A B s idx)).prod
  set P := ∏ m ∈ Finset.Ico k (ℓ - 1), 2 * (1 + α * (gmax : ℝ)) * decayConst cα *
    (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)
  have hassoc : (resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k) * Cprod *
      (rankTwoRightFactor (B (ℓ - 1)) (idx (ℓ - 1)))ᵀ * resolvent (A ℓ)) *ᵥ 1 =
      (resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k)) *ᵥ (Cprod *ᵥ rvec) := by
    dsimp [Cprod, rvec]; rw [katzCentrality_def]; simp only [← Matrix.mulVec_mulVec]
  rw [hassoc]; have hadd_len : k + ((ℓ - 1) - k) = ℓ - 1 := by omega
  have hL := leftBoundary_mulVec_euclidNorm_le (j := idx k) hc1 hα (hA_herm k) (hA_spec k)
    (hB_diag k) (hB_supp k) (hB_entry k) (hs_bound k) hdeg (Cprod *ᵥ rvec)
  have hM := coreInteractionProd_mulVec_euclidNorm_le hc0 hc1 hα gmax k ((ℓ - 1) - k)
    (by rwa [hadd_len]) rvec
  rw [hadd_len] at hM
  have hR := rightBoundary_mulVec_euclidNorm_le (j := idx (ℓ - 1)) hα hcmax (hB_diag (ℓ - 1))
    (hB_supp (ℓ - 1)) (hB_entry (ℓ - 1)) hdeg hkatz
  have hzpow_prod :
      (∏ m ∈ Finset.Ico k (ℓ - 1), (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) =
      (decayRate cα) ^ (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
    induction (Finset.Ico k (ℓ - 1)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (ne_of_gt hlam_pos), ihs]
  have hprod_τ : P = (2 * (1 + α * (gmax : ℝ)) * decayConst cα) ^ (ℓ - k - 1) *
      (decayRate cα) ^
        (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
    dsimp [P]; rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, hzpow_prod,
      show ℓ - 1 - k = ℓ - k - 1 by omega]
  calc euclidNorm ((resolvent (A k) * rankTwoLeftFactor (s k) (B k) (idx k)) *ᵥ (Cprod *ᵥ rvec))
      ≤ (Real.sqrt 2 * (1 + α * (gmax : ℝ)) / (1 - cα)) * (P * ((1 + α * (gmax : ℝ)) * cmax)) :=
        le_trans hL (mul_le_mul_of_nonneg_left (le_trans hM (mul_le_mul_of_nonneg_left hR
          (Finset.prod_nonneg fun m _ ↦ by positivity))) (by positivity))
    _ = blockDecayPrefactor cα α gmax k ℓ cmax * (decayRate cα) ^
          (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) := by
        rw [hprod_τ, blockDecayPrefactor_def]; ring

/-- Upper-triangular resolvent block decay bound: exponential Euclidean norm decay of
`X_{k,ℓ} 1` (`k < ℓ`) along a chain of single-edge rank-2 modifications
`W_m = s_m (e_{i_m} a_{i_m}ᵀ + a_{i_m} e_{i_m}ᵀ)` satisfying
`B m = A (m + 1) ∨ B (m + 1) = A (m + 1)` on `k .. ℓ - 2`. -/
theorem blockProductChain_mulVec_one_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A W B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ}
    {idx : ℕ → ι} {cα α cmax : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) {k ℓ : ℕ} (hkl : k < ℓ)
    (hW : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hBA : ∀ m ∈ Finset.Ico k (ℓ - 1), B m = A (m + 1) ∨ B (m + 1) = A (m + 1))
    (hreach : ∀ m ∈ Finset.Ico k (ℓ - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (A ℓ) i| ≤ cmax) :
    euclidNorm (blockProductChain A W k ℓ *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax k ℓ cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) :=
  blockProductChain_mulVec_one_euclidNorm_le_of_step hc0 hc1 hα hcmax hA_herm hA_spec hB_diag
    hB_supp hB_entry hs_bound hdeg hkl hW
    (fun m hm v ↦ coreInteractionMatrix_mulVec_euclidNorm_le hc0 hc1 hα hA_herm hA_spec hA_supp
      hB_diag hB_supp hB_entry hs_bound hdeg m (hBA m hm) (hreach m hm) v)
    hkatz

/-- Entrywise-nonnegative domination variant of `blockProductChain_mulVec_one_euclidNorm_le`
assuming a dominating Hermitian matrix `Afull` with `0 ≤ A n ≤ Afull` and `0 ≤ B n ≤ Afull`. -/
theorem blockProductChain_mulVec_one_euclidNorm_le_of_nonneg_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph ι} [DecidableRel G.Adj] {A W B : ℕ → Matrix ι ι ℝ}
    {s : ℕ → ℝ} {idx : ℕ → ι} {Afull : Matrix ι ι ℝ} {cα α cmax : ℝ} (hc0 : 0 < cα)
    (hc1 : cα < 1) (hα : 0 ≤ α) (hcmax : 0 ≤ cmax) (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hAf_herm : Afull.IsHermitian) (hAf_spec : ∀ k : ι, hAf_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hAf_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → Afull u v = 0)
    (hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w) (hA_le : ∀ n (u w : ι), A n u w ≤ Afull u w)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hB_nonneg : ∀ n (u w : ι), 0 ≤ B n u w)
    (hB_le : ∀ n (u w : ι), B n u w ≤ Afull u w) (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) {k ℓ : ℕ} (hkl : k < ℓ)
    (hW : ∀ m ∈ Finset.Ico k ℓ, W m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hreach : ∀ m ∈ Finset.Ico k (ℓ - 1), G.Reachable (idx m) (idx (m + 1)))
    (hkatz : ∀ i : ι, |katzCentrality (A ℓ) i| ≤ cmax) :
    euclidNorm (blockProductChain A W k ℓ *ᵥ 1) ≤
      blockDecayPrefactor cα α gmax k ℓ cmax * (decayRate cα) ^
        (∑ m ∈ Finset.Ico k (ℓ - 1), ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) :=
  blockProductChain_mulVec_one_euclidNorm_le_of_step hc0 hc1 hα hcmax hA_herm hA_spec hB_diag
    hB_supp hB_entry hs_bound hdeg hkl hW
    (fun m hm v ↦ coreInteractionMatrix_mulVec_euclidNorm_le_of_nonneg_le hc0 hc1 hα hA_herm
      hA_spec hA_supp hAf_herm hAf_spec hAf_supp hB_diag hB_supp hB_entry hs_bound hdeg m
      (hA_nonneg (m + 1)) (hA_le (m + 1)) (fun w ↦ hB_nonneg (m + 1) w (idx (m + 1)))
      (fun w ↦ hB_le (m + 1) w (idx (m + 1))) (hreach m hm) v)
    hkatz

end BlockDecayBounds

end Papers.arxiv_2609_24638
