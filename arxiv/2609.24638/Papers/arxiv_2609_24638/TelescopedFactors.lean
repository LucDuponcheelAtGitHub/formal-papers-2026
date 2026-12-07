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
public import Papers.arxiv_2609_24638.ResolventDecay
public import Papers.arxiv_2609_24638.SpectralHalfInverse

/-!
# Telescoped Matrix Factors and Spectral Operator Bounds

This module formalizes the rank-1 Schur resolvent difference identity, the telescoped `2 × 2` core
and left boundary factors `telescopedCoreMatrix` and `telescopedLeftBoundary`, and their
spectral `H^{-1/2}` operator-norm decay bounds supporting Proposition 4.7 (`prop:block_decay`) of
Bergermann, Gravili, Simoncini, and Stoll (*Edge-based Katz centralities for spatio-temporal
multiplex networks*, `arXiv:2609.24638v2`), verified under standard Lean axioms.

## Main declarations

* `resolvent_sub_resolvent_of_zero_row`: rank-1 Schur identity
  `(K(A) - K(A_0))_{u,w} = K(A)_{u,j} K(A)_{j,w} / K(A)_{j,j} - δ_{u,j} δ_{w,j}`.
* `telescopedCoreMatrix`, `telescopedLeftBoundary`: `2 × 2` telescoped interior factors
  `Û_mᵀ (K(A_{m+2}) - K(A_{m+1})) U_{m+2}` and odd-chain left boundary factors
  `(K(A_{k+1}) - K(A_k)) U_{k+1}`.
* `telescopedCoreMatrix_mulVec_euclidNorm_le`, `telescopedLeftBoundary_mulVec_euclidNorm_le`,
  `leftBoundary_mulVec_euclidNorm_le_of_hermitian`,
  `coreInteractionMatrix_mulVec_euclidNorm_le_sqrt`, and
  `coreInteractionMatrix_mulVec_euclidNorm_le_sqrt_of_step`: spectral `H^{-1/2}` and Schur
  operator-norm bounds for the telescoped, boundary, and penultimate core factors.

## Source correspondence

* **Section 4, Equation (4.3) & Proposition 4.7** (`eq:resolvent_product`, `prop:block_decay`,
  `main.tex:395-410`, `main.tex:528-535`): `resolvent_sub_resolvent_of_zero_row`,
  `telescopedCoreMatrix`, `telescopedLeftBoundary`, `telescopedCoreMatrix_mulVec_euclidNorm_le`,
  `telescopedLeftBoundary_mulVec_euclidNorm_le`, `leftBoundary_mulVec_euclidNorm_le_of_hermitian`,
  `coreInteractionMatrix_mulVec_euclidNorm_le_sqrt`, and
  `coreInteractionMatrix_mulVec_euclidNorm_le_sqrt_of_step`.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section RankTwoSpectralFactors

private lemma euclidNorm_rankTwoRightFactor_transpose_mulVec_resUnitVec_le_of_colSq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A B : Matrix ι ι ℝ} {cα Mcol : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1)
    (hMcol : 0 ≤ Mcol)
    (hA : A.IsHermitian) (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0)
    (hB_diag : ∀ u : ι, B u u = 0) (hB_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0)
    {i j : ι} (hreach : G.Reachable i j) (hcolSq : euclidNorm (adjCol B i) ^ 2 ≤ Mcol) :
    euclidNorm ((rankTwoRightFactor B i)ᵀ *ᵥ resUnitVec A j) ≤
      Real.sqrt (1 + Mcol) * Real.sqrt (2 * decayConst cα) *
        (decayRate cα) ^ ((G.dist i j : ℤ) - 1) := by
  set v := resUnitVec A j
  set z := (rankTwoRightFactor B i)ᵀ *ᵥ v
  have hlam_pos := decayRate_pos hc0 hc1
  have hlam_lt1 := decayRate_lt_one cα
  have hC_pos := decayConst_pos hc1
  have hdiag_le : resolvent A j j ≤ decayConst cα :=
    le_trans (resolvent_diag_le hA hc1 hspec j) (by rw [decayConst_def]; exact le_max_left _ _)
  have hv_sq : euclidNorm v ^ 2 ≤ decayConst cα :=
    le_trans (euclidNorm_resUnitVec_sq_le hA hc1 hspec j)
      (by rw [decayConst_def]; exact le_max_left _ _)
  have hz0 : z 0 = adjCol B i ⬝ᵥ v := by
    simp [z, Matrix.mulVec, dotProduct, rankTwoRightFactor_apply]
  have hz1 : z 1 = v i := by
    simp [z, Matrix.mulVec, dotProduct, rankTwoRightFactor_apply, basisVec_apply]
  have hz_sq : euclidNorm z ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [euclidNorm_fin2, Real.sq_sqrt (by positivity)]
  have hcs0 : (adjCol B i ⬝ᵥ v) ^ 2 ≤ Mcol * decayConst cα := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (adjCol B i) v
    change (adjCol B i ⬝ᵥ v) ^ 2 ≤ _ at hcs
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (adjCol B i _)),
      ← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (v _)), ← euclidNorm_def,
      ← euclidNorm_def] at hcs
    exact le_trans hcs (mul_le_mul hcolSq hv_sq (sq_nonneg _) hMcol)
  have hz_bound_sq : euclidNorm z ^ 2 ≤
      (1 + Mcol) * (2 * decayConst cα) * ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 := by
    rw [hz_sq, hz0, hz1]
    by_cases hd0 : G.dist i j = 0
    · have hij : i = j := hreach.dist_eq_zero_iff.mp hd0
      subst hij
      have hvj_sq : v i ^ 2 ≤ decayConst cα := by
        have hdiag_pos : 0 < resolvent A i i := lt_of_lt_of_le (by norm_num)
          (one_half_le_resolvent_diag hA hc1 hspec i)
        simp only [v, resUnitVec_apply]
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hdiag_pos), inv_mul_eq_div,
          sq, mul_div_cancel_right₀ _ (ne_of_gt hdiag_pos)]
        exact hdiag_le
      have hlam_inv_ge : 1 ≤ ((decayRate cα) ^ ((G.dist i i : ℤ) - 1)) ^ 2 := by
        rw [SimpleGraph.dist_self]
        simp only [CharP.cast_eq_zero, zero_sub, zpow_neg_one]
        have h1 : 1 ≤ (decayRate cα)⁻¹ := (one_le_inv₀ hlam_pos).mpr (le_of_lt hlam_lt1)
        nlinarith
      calc (adjCol B i ⬝ᵥ v) ^ 2 + v i ^ 2
          ≤ Mcol * decayConst cα + decayConst cα := add_le_add hcs0 hvj_sq
        _ = (1 + Mcol) * decayConst cα := by ring
        _ ≤ (1 + Mcol) * (2 * decayConst cα) *
              ((decayRate cα) ^ ((G.dist i i : ℤ) - 1)) ^ 2 := by
            have hle1 : (1 + Mcol) * decayConst cα ≤ (1 + Mcol) * (2 * decayConst cα) := by
              nlinarith [hMcol, hC_pos]
            nlinarith [hle1, hlam_inv_ge, show 0 ≤ (1 + Mcol) * (2 * decayConst cα) by positivity]
    · have hd_ge1 : 1 ≤ G.dist i j := Nat.one_le_iff_ne_zero.mpr hd0
      have hv_dot :
          |basisVec i ⬝ᵥ v| ≤ Real.sqrt (2 * decayConst cα) * (decayRate cα) ^ G.dist i j := by
        simpa [euclidNorm_def, basisVec_apply] using abs_dotProduct_resUnitVec_le hc0 hc1 hA hspec
          hsupp j (basisVec i) (G.dist i j) hd_ge1 fun u hu ↦ by
            have hui : u = i := by
              by_contra hne; simp [basisVec_apply, hne] at hu
            subst hui; exact .inr le_rfl
      have hvi_eq : basisVec i ⬝ᵥ v = v i := by simp [dotProduct, basisVec_apply]
      rw [hvi_eq] at hv_dot
      have hv_sq_i :
          v i ^ 2 ≤ 2 * decayConst cα * ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 := by
        have hpow : (decayRate cα) ^ G.dist i j ≤ (decayRate cα) ^ ((G.dist i j : ℤ) - 1) := by
          rw [← zpow_natCast]
          exact zpow_le_zpow_right_of_le_one₀ hlam_pos (le_of_lt hlam_lt1) (by omega)
        have hv2 := le_trans hv_dot (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _))
        have hsq : v i ^ 2 ≤
            (Real.sqrt (2 * decayConst cα) * (decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 := by
          rw [← sq_abs (v i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hv2 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
        exact hsq
      by_cases hd1 : G.dist i j = 1
      · rw [hd1] at hv_sq_i ⊢
        simp only [Nat.cast_one, sub_self, zpow_zero, one_pow, mul_one] at hv_sq_i ⊢
        calc (adjCol B i ⬝ᵥ v) ^ 2 + v i ^ 2
            ≤ Mcol * decayConst cα + 2 * decayConst cα := add_le_add hcs0 hv_sq_i
          _ ≤ (1 + Mcol) * (2 * decayConst cα) := by nlinarith [hMcol, hC_pos]
      · have hd2 : 2 ≤ G.dist i j := by omega
        have hd_m1 : 1 ≤ G.dist i j - 1 := by omega
        have hcol_dot := abs_dotProduct_resUnitVec_le hc0 hc1 hA hspec hsupp j (adjCol B i)
          (G.dist i j - 1) hd_m1 fun u hu ↦ by
            by_cases hui : u = i
            · subst hui; simp [adjCol_apply, hB_diag u] at hu
            · by_cases hadj : G.Adj u i
              · have hle := (SimpleGraph.Adj.reachable hadj.symm).dist_triangle_left j
                have hd1' : G.dist i u ≤ 1 := by
                  simpa using G.dist_le (SimpleGraph.Adj.toWalk hadj.symm)
                exact .inr (by omega)
              · simp [adjCol_apply, hB_supp u i hui hadj] at hu
        have hcol_sq : (adjCol B i ⬝ᵥ v) ^ 2 ≤
            Mcol * (2 * decayConst cα) * ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 := by
          have hsq : (adjCol B i ⬝ᵥ v) ^ 2 ≤
              (Real.sqrt (2 * decayConst cα) * (decayRate cα) ^ (G.dist i j - 1) *
                euclidNorm (adjCol B i)) ^ 2 := by
            rw [← sq_abs (adjCol B i ⬝ᵥ v)]
            exact pow_le_pow_left₀ (abs_nonneg _) hcol_dot 2
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            ← zpow_natCast (decayRate cα) (G.dist i j - 1),
            show ((G.dist i j - 1 : ℕ) : ℤ) = (G.dist i j : ℤ) - 1 by omega] at hsq
          refine le_trans hsq ?_
          calc 2 * decayConst cα * ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 *
                euclidNorm (adjCol B i) ^ 2
              ≤ 2 * decayConst cα * ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 * Mcol :=
                mul_le_mul_of_nonneg_left hcolSq (by positivity)
            _ = Mcol * (2 * decayConst cα) *
                ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 := by ring
        calc (adjCol B i ⬝ᵥ v) ^ 2 + v i ^ 2
            ≤ Mcol * (2 * decayConst cα) * ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 +
                2 * decayConst cα * ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 :=
              add_le_add hcol_sq hv_sq_i
          _ = (1 + Mcol) * (2 * decayConst cα) *
                ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 := by ring
  have hsq : euclidNorm z ^ 2 ≤
      (Real.sqrt (1 + Mcol) * Real.sqrt (2 * decayConst cα) *
        (decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 := by
    calc euclidNorm z ^ 2
        ≤ (1 + Mcol) * (2 * decayConst cα) * ((decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 :=
          hz_bound_sq
      _ = (Real.sqrt (1 + Mcol) * Real.sqrt (2 * decayConst cα) *
            (decayRate cα) ^ ((G.dist i j : ℤ) - 1)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (zpow_nonneg (le_of_lt hlam_pos) _))] at hle

private lemma euclidNorm_rankTwoLeftFactor_transpose_mulVec_resUnitVec_le_of_colSq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A B : Matrix ι ι ℝ} {s cα Mcol : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1)
    (hMcol : 0 ≤ Mcol) (hs : |s| ≤ 1)
    (hA : A.IsHermitian) (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0)
    (hB_diag : ∀ u : ι, B u u = 0) (hB_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → B u v = 0)
    {i j : ι} (hreach : G.Reachable i j) (hcolSq : euclidNorm (adjCol B i) ^ 2 ≤ Mcol) :
    euclidNorm ((rankTwoLeftFactor s B i)ᵀ *ᵥ resUnitVec A j) ≤
      Real.sqrt (1 + Mcol) * Real.sqrt (2 * decayConst cα) *
        (decayRate cα) ^ ((G.dist i j : ℤ) - 1) := by
  have heq : euclidNorm ((rankTwoLeftFactor s B i)ᵀ *ᵥ resUnitVec A j) =
      |s| * euclidNorm ((rankTwoRightFactor B i)ᵀ *ᵥ resUnitVec A j) := by
    rw [euclidNorm_fin2, euclidNorm_fin2, ← Real.sqrt_sq_eq_abs s,
      ← Real.sqrt_mul (sq_nonneg s)]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rankTwoLeftFactor_apply,
      rankTwoRightFactor_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    have h0 : (∑ x : ι, s * basisVec i x * resUnitVec A j x) =
        s * ∑ x : ι, basisVec i x * resUnitVec A j x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have h1 : (∑ x : ι, s * adjCol B i x * resUnitVec A j x) =
        s * ∑ x : ι, adjCol B i x * resUnitVec A j x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h0, h1]; ring
  rw [heq]
  have hbase := euclidNorm_rankTwoRightFactor_transpose_mulVec_resUnitVec_le_of_colSq
    hc0 hc1 hMcol hA hspec hsupp hB_diag hB_supp hreach hcolSq
  calc |s| * euclidNorm ((rankTwoRightFactor B i)ᵀ *ᵥ resUnitVec A j)
      ≤ 1 * euclidNorm ((rankTwoRightFactor B i)ᵀ *ᵥ resUnitVec A j) :=
        mul_le_mul_of_nonneg_right hs (euclidNorm_nonneg _)
    _ = _ := one_mul _
    _ ≤ _ := hbase

end RankTwoSpectralFactors

section RankOneSchur

/-- **Rank-1 Schur resolvent difference identity**: when `A_0` vanishes along row and column `j`
and `A - A_0 = e_j a_jᵀ + a_j e_jᵀ`, the difference of resolvents satisfies
`(K(A) - K(A_0))_{u,w} = K(A)_{u,j} K(A)_{j,w} / K(A)_{j,j} - δ_{u,j} δ_{w,j}`. -/
theorem resolvent_sub_resolvent_of_zero_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A A0 : Matrix ι ι ℝ} (j : ι) (hA_unit : IsUnit (1 - A)) (hA0_unit : IsUnit (1 - A0))
    (hdiag_ne : resolvent A j j ≠ 0)
    (hA0_zero : ∀ u : ι, A0 j u = 0 ∧ A0 u j = 0)
    (h_diff : A - A0 = singleEdgeRankTwoUpdate 1 A j) (u w : ι) :
    (resolvent A - resolvent A0) u w =
      (resolvent A u j * resolvent A j w) / resolvent A j j -
        (if u = j ∧ w = j then 1 else 0) := by
  let K := resolvent A
  let R : Matrix ι ι ℝ := Matrix.of fun a b ↦
    K a b - K a j * K j b / K j j + (if a = j ∧ b = j then 1 else 0)
  have hKH : K * (1 - A) = 1 := by
    rw [show K = resolvent A from rfl, resolvent_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
  have hH0_R : R * (1 - A0) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hbj : b = j
    · subst hbj
      have hcol : ∀ v : ι, (1 - A0) v b = if v = b then 1 else 0 := fun v ↦ by
        simp [Matrix.sub_apply, Matrix.one_apply, (hA0_zero v).2]
      simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        R, Matrix.of_apply, and_true]
      rw [mul_div_cancel_right₀ _ hdiag_ne, sub_self, zero_add]
    · have hrowj : (1 - A0) j b = 0 := by
        simp [Matrix.sub_apply, Ne.symm hbj, (hA0_zero b).1]
      have hoff : ∀ v : ι, v ≠ j → (1 - A0) v b = (1 - A) v b := fun v hvj ↦ by
        have hd := congrFun (congrFun h_diff v) b
        simp only [Matrix.sub_apply, singleEdgeRankTwoUpdate_apply, hvj, hbj, ite_false, add_zero,
          mul_zero] at hd
        simp only [Matrix.sub_apply]; linarith
      have hsum_eq : ∑ v : ι, R a v * (1 - A0) v b =
          ∑ v : ι, (K a v - K a j * K j v / K j j) * (1 - A) v b := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvj : v = j
        · subst hvj
          have hRj : K a v - K a v * K v v / K v v = 0 := by
            rw [mul_div_cancel_right₀ _ hdiag_ne, sub_self]
          simp [hrowj, hRj]
        · simp [R, Matrix.of_apply, hvj, hoff v hvj]
      rw [hsum_eq]
      have hsplit : ∑ v : ι, (K a v - K a j * K j v / K j j) * (1 - A) v b =
          (∑ v : ι, K a v * (1 - A) v b) -
            (K a j / K j j) * ∑ v : ι, K j v * (1 - A) v b := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_; ring
      rw [hsplit]
      have hKH_ab : ∑ v : ι, K a v * (1 - A) v b = if a = b then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hKH a) b
      have hKH_jb : ∑ v : ι, K j v * (1 - A) v b = 0 := by
        have h := congrFun (congrFun hKH j) b
        simpa [Matrix.mul_apply, Matrix.one_apply, Ne.symm hbj] using h
      rw [hKH_ab, hKH_jb, mul_zero, sub_zero]
  have h0inv : (1 - A0) * resolvent A0 = 1 := by
    rw [resolvent_def]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA0_unit)
  have hK0 : resolvent A0 = R := by
    calc resolvent A0 = (R * (1 - A0)) * resolvent A0 := by rw [hH0_R, one_mul]
      _ = R * ((1 - A0) * resolvent A0) := Matrix.mul_assoc _ _ _
      _ = R := by rw [h0inv, mul_one]
  rw [Matrix.sub_apply, hK0]
  simp only [R, Matrix.of_apply, K]; ring

private lemma resolvent_sub_resolvent_nonneg_and_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A A0 : Matrix ι ι ℝ} (j : ι) {cα : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1)
    (hA_herm : A.IsHermitian) (hA_spec : ∀ k : ι, hA_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA0_herm : A0.IsHermitian) (hA0_spec : ∀ k : ι, hA0_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_nonneg : ∀ u w : ι, 0 ≤ A u w)
    (hA0_zero : ∀ u : ι, A0 j u = 0 ∧ A0 u j = 0)
    (h_diff : A - A0 = singleEdgeRankTwoUpdate 1 A j) (u w : ι) :
    0 ≤ (resolvent A - resolvent A0) u w ∧
      (resolvent A - resolvent A0) u w ≤ resUnitVec A j u * resUnitVec A j w := by
  have hA0_nonneg : ∀ a b : ι, 0 ≤ A0 a b := fun a b ↦ by
    by_cases haj : a = j
    · subst haj; rw [(hA0_zero b).1]
    · by_cases hbj : b = j
      · subst hbj; rw [(hA0_zero a).2]
      · have hd := congrFun (congrFun h_diff a) b
        simp only [Matrix.sub_apply, singleEdgeRankTwoUpdate_apply, haj, hbj, ite_false, add_zero,
          mul_zero] at hd
        linarith [hA_nonneg a b]
  have hA0_le : ∀ a b : ι, A0 a b ≤ A a b := fun a b ↦ by
    by_cases haj : a = j
    · subst haj; rw [(hA0_zero b).1]; exact hA_nonneg a b
    · by_cases hbj : b = j
      · subst hbj; rw [(hA0_zero a).2]; exact hA_nonneg a b
      · have hd := congrFun (congrFun h_diff a) b
        simp only [Matrix.sub_apply, singleEdgeRankTwoUpdate_apply, haj, hbj, ite_false, add_zero,
          mul_zero] at hd
        linarith
  have hle_res : resolvent A0 u w ≤ resolvent A u w :=
    resolvent_entrywise_nonneg_le hA0_herm hA_herm (le_of_lt hc0) hc1 hA0_spec hA_spec
      hA0_nonneg hA0_le u w
  have hA_unit := resolvent_isUnit_of_eigenvalues_Icc hA_herm hc1 hA_spec
  have hA0_unit := resolvent_isUnit_of_eigenvalues_Icc hA0_herm hc1 hA0_spec
  have hdiag_pos : 0 < resolvent A j j := lt_of_lt_of_le (by norm_num)
    (one_half_le_resolvent_diag hA_herm hc1 hA_spec j)
  have hid := resolvent_sub_resolvent_of_zero_row j hA_unit hA0_unit (ne_of_gt hdiag_pos)
    hA0_zero h_diff u w
  have hsym_res : resolvent A j w = resolvent A w j :=
    isHermitian_symm (resolvent_isHermitian_of_isHermitian hA_herm) j w
  have hprod_eq : resUnitVec A j u * resUnitVec A j w =
      (resolvent A u j * resolvent A j w) / resolvent A j j := by
    rw [hsym_res, resUnitVec_apply, resUnitVec_apply]
    have hsq : Real.sqrt (resolvent A j j) * Real.sqrt (resolvent A j j) = resolvent A j j :=
      Real.mul_self_sqrt (le_of_lt hdiag_pos)
    calc (1 / Real.sqrt (resolvent A j j) * resolvent A u j) *
          (1 / Real.sqrt (resolvent A j j) * resolvent A w j)
        = (resolvent A u j * resolvent A w j) /
            (Real.sqrt (resolvent A j j) * Real.sqrt (resolvent A j j)) := by ring
      _ = (resolvent A u j * resolvent A w j) / resolvent A j j := by rw [hsq]
  refine ⟨by rw [Matrix.sub_apply]; linarith, ?_⟩
  rw [hid, hprod_eq]
  have hite : (0 : ℝ) ≤ if u = j ∧ w = j then 1 else 0 := by split_ifs <;> norm_num
  linarith

end RankOneSchur

section TelescopedBounds

/-- Telescoped `2 × 2` core matrix `Û_mᵀ (K(A_{m+2}) - K(A_{m+1})) U_{m+2}` arising from
Equation `(4.3)`. -/
noncomputable def telescopedCoreMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (rankTwoRightFactor (B m) (idx m))ᵀ * (resolvent (A (m + 2)) - resolvent (A (m + 1))) *
    rankTwoLeftFactor (s (m + 2)) (B (m + 2)) (idx (m + 2))

lemma telescopedCoreMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (m : ℕ) :
    telescopedCoreMatrix A B s idx m =
      (rankTwoRightFactor (B m) (idx m))ᵀ * (resolvent (A (m + 2)) - resolvent (A (m + 1))) *
        rankTwoLeftFactor (s (m + 2)) (B (m + 2)) (idx (m + 2)) := by rfl

/-- Telescoped left boundary factor `(K(A_{k+1}) - K(A_k)) U_{k+1}` for odd-length chains. -/
noncomputable def telescopedLeftBoundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (k : ℕ) : Matrix ι (Fin 2) ℝ :=
  (resolvent (A (k + 1)) - resolvent (A k)) *
    rankTwoLeftFactor (s (k + 1)) (B (k + 1)) (idx (k + 1))

lemma telescopedLeftBoundary_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℝ) (s : ℕ → ℝ) (idx : ℕ → ι) (k : ℕ) :
    telescopedLeftBoundary A B s idx k =
      (resolvent (A (k + 1)) - resolvent (A k)) *
        rankTwoLeftFactor (s (k + 1)) (B (k + 1)) (idx (k + 1)) := by rfl

private lemma resolvent_diff_rankOne_bound_of_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι} {cα : ℝ}
    (hc0 : 0 < cα) (hc1 : cα < 1)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w)
    (m : ℕ)
    (hdiff_eq : layerDiffMatrix A m = singleEdgeRankTwoUpdate (s m) (B m) (idx m))
    (hdir : (s m = -1 ∧ B m = A m) ∨ (s m = 1 ∧ B m = A (m + 1))) :
    ∃ Aact : Matrix ι ι ℝ, ∃ hAct : Aact.IsHermitian,
      (∀ k : ι, hAct.eigenvalues k ∈ Set.Icc (-cα) cα) ∧
      (∀ u v : ι, u ≠ v → ¬G.Adj u v → Aact u v = 0) ∧
      (∀ a b : ι, 0 ≤ Aact a b) ∧
      (∀ u w : ι, |(resolvent (A (m + 1)) - resolvent (A m)) u w| ≤
        resUnitVec Aact (idx m) u * resUnitVec Aact (idx m) w) := by
  let j := idx m
  rcases hdir with ⟨hsm, hBm⟩ | ⟨hsm, hBm⟩
  · have h_sub : A m - A (m + 1) = singleEdgeRankTwoUpdate 1 (A m) j := by
      ext u v
      have hd := congrFun (congrFun hdiff_eq u) v
      simp only [Matrix.sub_apply, layerDiffMatrix_apply, hsm, hBm,
        singleEdgeRankTwoUpdate_apply, j] at hd ⊢
      linarith
    have hA0_zero : ∀ u : ι, A (m + 1) j u = 0 ∧ A (m + 1) u j = 0 := fun u ↦ by
      by_cases huj : u = j
      · subst huj; exact ⟨hA_diag (m + 1) j, hA_diag (m + 1) j⟩
      · have hd := congrFun (congrFun h_sub u) j
        simp only [Matrix.sub_apply, singleEdgeRankTwoUpdate_apply, huj, ↓reduceIte,
          one_mul, zero_add] at hd
        have hu0 : A (m + 1) u j = 0 := by linarith
        exact ⟨by rw [isHermitian_symm (hA_herm (m + 1)) j u, hu0], hu0⟩
    refine ⟨A m, hA_herm m, hA_spec m, hA_supp m, hA_nonneg m, fun u w ↦ ?_⟩
    have hnb := resolvent_sub_resolvent_nonneg_and_le j hc0 hc1 (hA_herm m) (hA_spec m)
      (hA_herm (m + 1)) (hA_spec (m + 1)) (hA_nonneg m) hA0_zero h_sub u w
    rw [show (resolvent (A (m + 1)) - resolvent (A m)) u w =
        -((resolvent (A m) - resolvent (A (m + 1))) u w) by simp, abs_neg,
      abs_of_nonneg hnb.1]
    exact hnb.2
  · have h_sub : A (m + 1) - A m = singleEdgeRankTwoUpdate 1 (A (m + 1)) j := by
      simpa [layerDiffMatrix_def, hsm, hBm] using hdiff_eq
    have hA0_zero : ∀ u : ι, A m j u = 0 ∧ A m u j = 0 := fun u ↦ by
      by_cases huj : u = j
      · subst huj; exact ⟨hA_diag m j, hA_diag m j⟩
      · have hd := congrFun (congrFun h_sub u) j
        simp only [Matrix.sub_apply, singleEdgeRankTwoUpdate_apply, huj, ↓reduceIte,
          one_mul, zero_add] at hd
        have hu0 : A m u j = 0 := by linarith
        exact ⟨by rw [isHermitian_symm (hA_herm m) j u, hu0], hu0⟩
    refine ⟨A (m + 1), hA_herm (m + 1), hA_spec (m + 1), hA_supp (m + 1), hA_nonneg (m + 1),
      fun u w ↦ ?_⟩
    have hnb := resolvent_sub_resolvent_nonneg_and_le j hc0 hc1 (hA_herm (m + 1))
      (hA_spec (m + 1)) (hA_herm m) (hA_spec m) (hA_nonneg (m + 1)) hA0_zero h_sub u w
    rw [abs_of_nonneg hnb.1]
    exact hnb.2

private lemma fin2_mulVec_euclidNorm_le_of_outer {M : Matrix (Fin 2) (Fin 2) ℝ}
    {p q : Fin 2 → ℝ} (hp : ∀ r, 0 ≤ p r)
    (hM : ∀ r c : Fin 2, |M r c| ≤ p r * q c) (w : Fin 2 → ℝ) :
    euclidNorm (M *ᵥ w) ≤ euclidNorm p * euclidNorm q * euclidNorm w := by
  have hcs_qw : (q 0 * |w 0| + q 1 * |w 1|) ^ 2 ≤ (euclidNorm q * euclidNorm w) ^ 2 := by
    rw [euclidNorm_fin2, euclidNorm_fin2, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (q 0 * |w 1| - q 1 * |w 0|), sq_abs (w 0), sq_abs (w 1)]
  have hqw : q 0 * |w 0| + q 1 * |w 1| ≤ euclidNorm q * euclidNorm w := by
    calc q 0 * |w 0| + q 1 * |w 1|
        ≤ Real.sqrt ((q 0 * |w 0| + q 1 * |w 1|) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((euclidNorm q * euclidNorm w) ^ 2) := Real.sqrt_le_sqrt hcs_qw
      _ = euclidNorm q * euclidNorm w :=
          Real.sqrt_sq (mul_nonneg (euclidNorm_nonneg q) (euclidNorm_nonneg w))
  have hrow : ∀ r : Fin 2, ((M *ᵥ w) r) ^ 2 ≤ (p r * (euclidNorm q * euclidNorm w)) ^ 2 := by
    intro r
    have h1 : |(M *ᵥ w) r| ≤ p r * (euclidNorm q * euclidNorm w) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc |M r 0 * w 0 + M r 1 * w 1|
          ≤ |M r 0| * |w 0| + |M r 1| * |w 1| :=
            le_trans (abs_add_le _ _) (by rw [abs_mul, abs_mul])
        _ ≤ (p r * q 0) * |w 0| + (p r * q 1) * |w 1| :=
            add_le_add (mul_le_mul_of_nonneg_right (hM r 0) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (hM r 1) (abs_nonneg _))
        _ = p r * (q 0 * |w 0| + q 1 * |w 1|) := by ring
        _ ≤ p r * (euclidNorm q * euclidNorm w) := mul_le_mul_of_nonneg_left hqw (hp r)
    rw [← sq_abs ((M *ᵥ w) r)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [euclidNorm_fin2]
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (mul_nonneg (euclidNorm_nonneg p) (euclidNorm_nonneg q)) (euclidNorm_nonneg w), ?_⟩
  have h0 := hrow 0; have h1 := hrow 1
  calc ((M *ᵥ w) 0) ^ 2 + ((M *ᵥ w) 1) ^ 2
      ≤ (p 0 * (euclidNorm q * euclidNorm w)) ^ 2 +
          (p 1 * (euclidNorm q * euclidNorm w)) ^ 2 := add_le_add h0 h1
    _ = (p 0 ^ 2 + p 1 ^ 2) * (euclidNorm q ^ 2 * euclidNorm w ^ 2) := by ring
    _ = _ := by
        rw [euclidNorm_fin2 p, euclidNorm_fin2 q, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring

/-- Middle telescoped `2 × 2` core matrix bound (`telescopedCoreMatrix`):
`‖Û_mᵀ (K(A_{m+2}) - K(A_{m+1})) U_{m+2} w‖₂` is bounded by
`2 (1 + α g_max) C λ^{(d_m - 1) + (d_{m+1} - 1)} ‖w‖₂`. -/
theorem telescopedCoreMatrix_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (m : ℕ)
    (hdiff_eq :
      layerDiffMatrix A (m + 1) = singleEdgeRankTwoUpdate (s (m + 1)) (B (m + 1)) (idx (m + 1)))
    (hdir : (s (m + 1) = -1 ∧ B (m + 1) = A (m + 1)) ∨
      (s (m + 1) = 1 ∧ B (m + 1) = A (m + 2)))
    (hreach1 : G.Reachable (idx m) (idx (m + 1)))
    (hreach2 : G.Reachable (idx (m + 1)) (idx (m + 2))) (w : Fin 2 → ℝ) :
    euclidNorm (telescopedCoreMatrix A B s idx m *ᵥ w) ≤
      2 * (1 + α * (gmax : ℝ)) * decayConst cα *
        (decayRate cα) ^
          (((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) +
            ((G.dist (idx (m + 1)) (idx (m + 2)) : ℤ) - 1)) * euclidNorm w := by
  obtain ⟨Aact, hAct, hAct_spec, hAct_supp, hAact_nonneg, hres_bound⟩ :=
    resolvent_diff_rankOne_bound_of_step hc0 hc1 hA_herm hA_spec hA_diag hA_supp hA_nonneg
      (m + 1) hdiff_eq hdir
  set v := resUnitVec Aact (idx (m + 1))
  set p := (rankTwoRightFactor (B m) (idx m))ᵀ *ᵥ v
  set q := (rankTwoLeftFactor 1 (B (m + 2)) (idx (m + 2)))ᵀ *ᵥ v
  have hcol_m : euclidNorm (adjCol (B m) (idx m)) ^ 2 ≤ α * (gmax : ℝ) :=
    sq_euclidNorm_adjCol_le (hB_diag m) (hB_supp m) (hB_entry m) (hB_le1 m) hdeg (idx m)
  have hcol_m2 : euclidNorm (adjCol (B (m + 2)) (idx (m + 2))) ^ 2 ≤ α * (gmax : ℝ) :=
    sq_euclidNorm_adjCol_le (hB_diag (m + 2)) (hB_supp (m + 2)) (hB_entry (m + 2))
      (hB_le1 (m + 2)) hdeg (idx (m + 2))
  have hp_norm := euclidNorm_rankTwoRightFactor_transpose_mulVec_resUnitVec_le_of_colSq hc0 hc1
    (by positivity) hAct hAct_spec hAct_supp (hB_diag m) (hB_supp m) hreach1 hcol_m
  have hq_norm := euclidNorm_rankTwoLeftFactor_transpose_mulVec_resUnitVec_le_of_colSq hc0 hc1
    (by positivity) (by norm_num : |(1 : ℝ)| ≤ 1) hAct hAct_spec hAct_supp (hB_diag (m + 2))
    (hB_supp (m + 2)) hreach2.symm hcol_m2
  rw [SimpleGraph.dist_comm] at hq_norm
  have hv_nonneg : ∀ u : ι, 0 ≤ v u := fun u ↦ by
    have hdiag_pos : 0 < resolvent Aact (idx (m + 1)) (idx (m + 1)) := lt_of_lt_of_le (by norm_num)
      (one_half_le_resolvent_diag hAct hc1 hAct_spec (idx (m + 1)))
    have hres_nn := resolvent_entrywise_nonneg hAct (le_of_lt hc0) hc1 hAct_spec hAact_nonneg
    dsimp [v]; rw [resUnitVec_apply]
    exact mul_nonneg (by positivity) (hres_nn u (idx (m + 1)))
  have hp_nn : ∀ r : Fin 2, 0 ≤ p r := fun r ↦ by
    fin_cases r <;> simp only [p, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      rankTwoRightFactor_apply, Fin.isValue]
    · exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (by rw [adjCol_apply]; exact hB_nonneg m u (idx m)) (hv_nonneg u)
    · exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (by simp [basisVec_apply]; split_ifs <;> norm_num) (hv_nonneg u)
  have hq_nn : ∀ c : Fin 2, 0 ≤ q c := fun c ↦ by
    fin_cases c <;> simp only [q, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      rankTwoLeftFactor_apply, Fin.isValue, one_mul]
    · exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (by simp [basisVec_apply]; split_ifs <;> norm_num) (hv_nonneg u)
    · exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (by rw [adjCol_apply]; exact hB_nonneg (m + 2) u (idx (m + 2))) (hv_nonneg u)
  have hU_nn : ∀ u (r : Fin 2), 0 ≤ rankTwoRightFactor (B m) (idx m) u r := fun u r ↦ by
    simp only [rankTwoRightFactor_apply, adjCol_apply, basisVec_apply]
    split_ifs <;> first | exact hB_nonneg m u _ | norm_num
  have hL_nn : ∀ u (c : Fin 2), 0 ≤ rankTwoLeftFactor 1 (B (m + 2)) (idx (m + 2)) u c :=
    fun u c ↦ by
      simp only [rankTwoLeftFactor_apply, adjCol_apply, basisVec_apply, one_mul]
      split_ifs <;> first | exact hB_nonneg (m + 2) u _ | norm_num
  have hM_entry : ∀ r c : Fin 2, |telescopedCoreMatrix A B s idx m r c| ≤ p r * q c := by
    intro r c
    rw [telescopedCoreMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
    have hsum_eq : (∑ u : ι, (rankTwoRightFactor (B m) (idx m))ᵀ r u *
        ((resolvent (A (m + 2)) - resolvent (A (m + 1))) *
          rankTwoLeftFactor (s (m + 2)) (B (m + 2)) (idx (m + 2))) u c) =
        ∑ u : ι, ∑ u' : ι, rankTwoRightFactor (B m) (idx m) u r *
          (resolvent (A (m + 2)) - resolvent (A (m + 1))) u u' *
          (s (m + 2) * rankTwoLeftFactor 1 (B (m + 2)) (idx (m + 2)) u' c) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      simp only [rankTwoLeftFactor_apply]; split_ifs <;> ring
    rw [hsum_eq]
    calc |∑ u : ι, ∑ u' : ι, rankTwoRightFactor (B m) (idx m) u r *
          (resolvent (A (m + 2)) - resolvent (A (m + 1))) u u' *
          (s (m + 2) * rankTwoLeftFactor 1 (B (m + 2)) (idx (m + 2)) u' c)|
        ≤ ∑ u : ι, ∑ u' : ι, |rankTwoRightFactor (B m) (idx m) u r *
            (resolvent (A (m + 2)) - resolvent (A (m + 1))) u u' *
            (s (m + 2) * rankTwoLeftFactor 1 (B (m + 2)) (idx (m + 2)) u' c)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ u : ι, ∑ u' : ι, rankTwoRightFactor (B m) (idx m) u r * (v u * v u') *
            (1 * rankTwoLeftFactor 1 (B (m + 2)) (idx (m + 2)) u' c) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun u' _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hU_nn u r), abs_of_nonneg (hL_nn u' c)]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hres_bound u u') (hU_nn u r))
            (mul_le_mul_of_nonneg_right (hs_bound (m + 2)) (hL_nn u' c))
            (mul_nonneg (abs_nonneg _) (hL_nn u' c))
            (mul_nonneg (hU_nn u r) (mul_nonneg (hv_nonneg u) (hv_nonneg u')))
      _ = p r * q c := by
          simp only [p, q, Matrix.mulVec, dotProduct, Matrix.transpose_apply, one_mul]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_; ring
  have houter := fin2_mulVec_euclidNorm_le_of_outer hp_nn hM_entry w
  have hlam_pos := decayRate_pos hc0 hc1
  have hC_pos := decayConst_pos hc1
  refine le_trans houter (mul_le_mul_of_nonneg_right ?_ (euclidNorm_nonneg w))
  calc euclidNorm p * euclidNorm q
      ≤ (Real.sqrt (1 + α * (gmax : ℝ)) * Real.sqrt (2 * decayConst cα) *
          (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1)) *
          (Real.sqrt (1 + α * (gmax : ℝ)) * Real.sqrt (2 * decayConst cα) *
          (decayRate cα) ^ ((G.dist (idx (m + 1)) (idx (m + 2)) : ℤ) - 1)) :=
        mul_le_mul hp_norm hq_norm (euclidNorm_nonneg q) (by positivity)
    _ = 2 * (1 + α * (gmax : ℝ)) * decayConst cα *
          (decayRate cα) ^
            (((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) +
              ((G.dist (idx (m + 1)) (idx (m + 2)) : ℤ) - 1)) := by
        rw [zpow_add₀ (ne_of_gt hlam_pos)]
        have hsq1 : Real.sqrt (1 + α * (gmax : ℝ)) * Real.sqrt (1 + α * (gmax : ℝ)) =
            1 + α * (gmax : ℝ) := Real.mul_self_sqrt (by positivity)
        have hsq2 : Real.sqrt (2 * decayConst cα) * Real.sqrt (2 * decayConst cα) =
            2 * decayConst cα := Real.mul_self_sqrt (by positivity)
        calc Real.sqrt (1 + α * (gmax : ℝ)) * Real.sqrt (2 * decayConst cα) *
              (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) *
              (Real.sqrt (1 + α * (gmax : ℝ)) * Real.sqrt (2 * decayConst cα) *
              (decayRate cα) ^ ((G.dist (idx (m + 1)) (idx (m + 2)) : ℤ) - 1))
            = (Real.sqrt (1 + α * (gmax : ℝ)) * Real.sqrt (1 + α * (gmax : ℝ))) *
                (Real.sqrt (2 * decayConst cα) * Real.sqrt (2 * decayConst cα)) *
                ((decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) *
                (decayRate cα) ^ ((G.dist (idx (m + 1)) (idx (m + 2)) : ℤ) - 1)) := by ring
          _ = _ := by rw [hsq1, hsq2]; ring

/-- Left boundary bound for odd-length telescoped chains (`ℓ - k ≥ 3`):
`‖(K(A_{k+1}) - K(A_k)) U_{k+1} w‖₂ ≤ 2 C λ^{d(i_k, i_{k+1}) - 1} ‖w‖₂`. -/
theorem telescopedLeftBoundary_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι} {cα : ℝ}
    (hc0 : 0 < cα) (hc1 : cα < 1)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_diag : ∀ n (u : ι), A n u u = 0)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w)
    (hB_herm : ∀ n, (B n).IsHermitian)
    (hB_spec : ∀ n (k : ι), (hB_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_nonneg : ∀ n (u w : ι), 0 ≤ B n u w)
    (hs_bound : ∀ n, |s n| ≤ 1) (k : ℕ)
    (hdiff_eq : layerDiffMatrix A k = singleEdgeRankTwoUpdate (s k) (B k) (idx k))
    (hdir : (s k = -1 ∧ B k = A k) ∨ (s k = 1 ∧ B k = A (k + 1)))
    (hreach : G.Reachable (idx k) (idx (k + 1))) (w : Fin 2 → ℝ) :
    euclidNorm (telescopedLeftBoundary A B s idx k *ᵥ w) ≤
      2 * decayConst cα * (decayRate cα) ^ ((G.dist (idx k) (idx (k + 1)) : ℤ) - 1) *
        euclidNorm w := by
  obtain ⟨Aact, hAct, hAct_spec, hAct_supp, hAact_nonneg, hres_bound⟩ :=
    resolvent_diff_rankOne_bound_of_step hc0 hc1 hA_herm hA_spec hA_diag hA_supp hA_nonneg
      k hdiff_eq hdir
  set v := resUnitVec Aact (idx k)
  set q := (rankTwoLeftFactor 1 (B (k + 1)) (idx (k + 1)))ᵀ *ᵥ v
  have hcol : euclidNorm (adjCol (B (k + 1)) (idx (k + 1))) ^ 2 ≤ 1 := by
    have hca := euclidNorm_adjCol_le_cα_of_hermitian (hB_herm (k + 1)) (le_of_lt hc0)
      (hB_spec (k + 1)) (idx (k + 1))
    nlinarith [euclidNorm_nonneg (adjCol (B (k + 1)) (idx (k + 1)))]
  have hq_norm := euclidNorm_rankTwoLeftFactor_transpose_mulVec_resUnitVec_le_of_colSq hc0 hc1
    zero_le_one (by norm_num : |(1 : ℝ)| ≤ 1) hAct hAct_spec hAct_supp (hB_diag (k + 1))
    (hB_supp (k + 1)) hreach.symm hcol
  rw [SimpleGraph.dist_comm] at hq_norm
  have hv_norm : euclidNorm v ≤ Real.sqrt (decayConst cα) := by
    have hsq : euclidNorm v ^ 2 ≤ decayConst cα :=
      le_trans (euclidNorm_resUnitVec_sq_le hAct hc1 hAct_spec (idx k))
        (by rw [decayConst_def]; exact le_max_left _ _)
    exact Real.le_sqrt_of_sq_le hsq
  have hv_nonneg : ∀ u : ι, 0 ≤ v u := fun u ↦ by
    have hdiag_pos : 0 < resolvent Aact (idx k) (idx k) := lt_of_lt_of_le (by norm_num)
      (one_half_le_resolvent_diag hAct hc1 hAct_spec (idx k))
    have hres_nn := resolvent_entrywise_nonneg hAct (le_of_lt hc0) hc1 hAct_spec hAact_nonneg
    dsimp [v]; rw [resUnitVec_apply]
    exact mul_nonneg (by positivity) (hres_nn u (idx k))
  have hq_nn : ∀ c : Fin 2, 0 ≤ q c := fun c ↦ by
    fin_cases c <;> simp only [q, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      rankTwoLeftFactor_apply, Fin.isValue, one_mul]
    · exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (by simp [basisVec_apply]; split_ifs <;> norm_num) (hv_nonneg u)
    · exact Finset.sum_nonneg fun u _ ↦
        mul_nonneg (by rw [adjCol_apply]; exact hB_nonneg (k + 1) u (idx (k + 1))) (hv_nonneg u)
  have hqw : q 0 * |w 0| + q 1 * |w 1| ≤ euclidNorm q * euclidNorm w := by
    have hcs : (q 0 * |w 0| + q 1 * |w 1|) ^ 2 ≤ (euclidNorm q * euclidNorm w) ^ 2 := by
      rw [euclidNorm_fin2, euclidNorm_fin2, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (q 0 * |w 1| - q 1 * |w 0|), sq_abs (w 0), sq_abs (w 1)]
    nlinarith [mul_nonneg (euclidNorm_nonneg q) (euclidNorm_nonneg w),
      add_nonneg (mul_nonneg (hq_nn 0) (abs_nonneg (w 0)))
        (mul_nonneg (hq_nn 1) (abs_nonneg (w 1)))]
  have hentry_u : ∀ u : ι, |(telescopedLeftBoundary A B s idx k *ᵥ w) u| ≤
      v u * (euclidNorm q * euclidNorm w) := fun u ↦ by
    rw [telescopedLeftBoundary_def, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    have hU_le : ∀ u' : ι,
        |(∑ c : Fin 2, rankTwoLeftFactor (s (k + 1)) (B (k + 1)) (idx (k + 1)) u' c * w c)| ≤
        ∑ c : Fin 2, rankTwoLeftFactor 1 (B (k + 1)) (idx (k + 1)) u' c * |w c| := fun u' ↦ by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul]
      have h1 : |rankTwoLeftFactor (s (k + 1)) (B (k + 1)) (idx (k + 1)) u' c| ≤
          rankTwoLeftFactor 1 (B (k + 1)) (idx (k + 1)) u' c := by
        simp only [rankTwoLeftFactor_apply]
        split_ifs
        · have hbas : 0 ≤ basisVec (idx (k + 1)) u' := by
            simp [basisVec_apply]; split_ifs <;> norm_num
          rw [abs_mul, abs_of_nonneg hbas, one_mul]
          exact mul_le_of_le_one_left hbas (hs_bound (k + 1))
        · have hadj : 0 ≤ adjCol (B (k + 1)) (idx (k + 1)) u' := by
            rw [adjCol_apply]; exact hB_nonneg (k + 1) u' (idx (k + 1))
          rw [abs_mul, abs_of_nonneg hadj, one_mul]
          exact mul_le_of_le_one_left hadj (hs_bound (k + 1))
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg (w c))
    calc |∑ u' : ι, (resolvent (A (k + 1)) - resolvent (A k)) u u' *
            ∑ c : Fin 2, rankTwoLeftFactor (s (k + 1)) (B (k + 1)) (idx (k + 1)) u' c * w c|
        ≤ ∑ u' : ι, |(resolvent (A (k + 1)) - resolvent (A k)) u u'| *
            |∑ c : Fin 2, rankTwoLeftFactor (s (k + 1)) (B (k + 1)) (idx (k + 1)) u' c * w c| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u' _ ↦ by rw [abs_mul])
      _ ≤ ∑ u' : ι, (v u * v u') *
            ∑ c : Fin 2, rankTwoLeftFactor 1 (B (k + 1)) (idx (k + 1)) u' c * |w c| :=
          Finset.sum_le_sum fun u' _ ↦ mul_le_mul (hres_bound u u') (hU_le u') (abs_nonneg _)
            (mul_nonneg (hv_nonneg u) (hv_nonneg u'))
      _ = v u * (q 0 * |w 0| + q 1 * |w 1|) := by
          simp only [q, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
          calc ∑ u' : ι, (v u * v u') *
                (rankTwoLeftFactor 1 (B (k + 1)) (idx (k + 1)) u' 0 * |w 0| +
                  rankTwoLeftFactor 1 (B (k + 1)) (idx (k + 1)) u' 1 * |w 1|)
              = (∑ u' : ι, v u * v u' *
                    rankTwoLeftFactor 1 (B (k + 1)) (idx (k + 1)) u' 0 * |w 0|) +
                  (∑ u' : ι, v u * v u' *
                    rankTwoLeftFactor 1 (B (k + 1)) (idx (k + 1)) u' 1 * |w 1|) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = _ := by
                rw [mul_add]
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
                  (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ ≤ v u * (euclidNorm q * euclidNorm w) := mul_le_mul_of_nonneg_left hqw (hv_nonneg u)
  have hnorm_le : euclidNorm (telescopedLeftBoundary A B s idx k *ᵥ w) ≤
      euclidNorm v * euclidNorm q * euclidNorm w := by
    rw [euclidNorm_def]
    refine Real.sqrt_le_iff.mpr
      ⟨mul_nonneg (mul_nonneg (euclidNorm_nonneg v) (euclidNorm_nonneg q)) (euclidNorm_nonneg w),
        ?_⟩
    have hsum : ∀ u ∈ Finset.univ, (telescopedLeftBoundary A B s idx k *ᵥ w) u ^ 2 ≤
        (v u * (euclidNorm q * euclidNorm w)) ^ 2 := fun u _ ↦ by
      rw [← sq_abs ((telescopedLeftBoundary A B s idx k *ᵥ w) u)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry_u u) 2
    refine le_trans (Finset.sum_le_sum hsum) (le_of_eq ?_)
    calc ∑ u : ι, (v u * (euclidNorm q * euclidNorm w)) ^ 2
        = (∑ u : ι, v u ^ 2) * (euclidNorm q * euclidNorm w) ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ = euclidNorm v ^ 2 * (euclidNorm q * euclidNorm w) ^ 2 := by
          rw [euclidNorm_def v, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      _ = (euclidNorm v * euclidNorm q * euclidNorm w) ^ 2 := by ring
  refine le_trans hnorm_le (mul_le_mul_of_nonneg_right ?_ (euclidNorm_nonneg w))
  have hC_pos := decayConst_pos hc1
  have hlam_pos := decayRate_pos hc0 hc1
  calc euclidNorm v * euclidNorm q
      ≤ Real.sqrt (decayConst cα) *
          (Real.sqrt (1 + 1) * Real.sqrt (2 * decayConst cα) *
            (decayRate cα) ^ ((G.dist (idx k) (idx (k + 1)) : ℤ) - 1)) :=
        mul_le_mul hv_norm hq_norm (euclidNorm_nonneg q) (Real.sqrt_nonneg _)
    _ = 2 * decayConst cα * (decayRate cα) ^ ((G.dist (idx k) (idx (k + 1)) : ℤ) - 1) := by
        have hsq : Real.sqrt (decayConst cα) * (Real.sqrt 2 * Real.sqrt (2 * decayConst cα)) =
            2 * decayConst cα := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          calc Real.sqrt (decayConst cα) * (Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (decayConst cα)))
              = (Real.sqrt 2 * Real.sqrt 2) *
                  (Real.sqrt (decayConst cα) * Real.sqrt (decayConst cα)) := by ring
            _ = 2 * decayConst cα := by
                rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (le_of_lt hC_pos)]
        rw [show (1 : ℝ) + 1 = 2 by norm_num]
        calc Real.sqrt (decayConst cα) * (Real.sqrt 2 * Real.sqrt (2 * decayConst cα) *
              (decayRate cα) ^ ((G.dist (idx k) (idx (k + 1)) : ℤ) - 1))
            = (Real.sqrt (decayConst cα) * (Real.sqrt 2 * Real.sqrt (2 * decayConst cα))) *
                (decayRate cα) ^ ((G.dist (idx k) (idx (k + 1)) : ℤ) - 1) := by ring
          _ = _ := by rw [hsq]

/-- Left boundary bound for even-length telescoped chains:
`‖K(A_k) U_k w‖₂ ≤ (√2 / (1 - c_α)) ‖w‖₂`. -/
theorem leftBoundary_mulVec_euclidNorm_le_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {s : ℝ} {j : ι} {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1)
    (hA_herm : A.IsHermitian) (hA_spec : ∀ k : ι, hA_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hB_herm : B.IsHermitian) (hB_spec : ∀ k : ι, hB_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hs_bound : |s| ≤ 1) (w : Fin 2 → ℝ) :
    euclidNorm ((resolvent A * rankTwoLeftFactor s B j) *ᵥ w) ≤
      (Real.sqrt 2 / (1 - cα)) * euclidNorm w := by
  have ha : 0 < 1 - cα := sub_pos.mpr hc1
  rw [← Matrix.mulVec_mulVec]
  have hres := resolvent_mulVec_euclidNorm_le hA_herm hc1 hA_spec (rankTwoLeftFactor s B j *ᵥ w)
  have hU_eq : rankTwoLeftFactor s B j *ᵥ w = (s * w 0) • basisVec j + (s * w 1) • adjCol B j := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankTwoLeftFactor_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hbasis_norm : euclidNorm (basisVec j) = 1 := by rw [euclidNorm_def]; simp [basisVec_apply]
  have hadj_norm : euclidNorm (adjCol B j) ≤ 1 :=
    le_trans (euclidNorm_adjCol_le_cα_of_hermitian hB_herm hc0 hB_spec j) (le_of_lt hc1)
  have hU_norm : euclidNorm (rankTwoLeftFactor s B j *ᵥ w) ≤ Real.sqrt 2 * euclidNorm w := by
    rw [hU_eq]
    have htri := euclidNorm_add_le ((s * w 0) • basisVec j) ((s * w 1) • adjCol B j)
    rw [euclidNorm_smul, euclidNorm_smul, hbasis_norm, mul_one, abs_mul, abs_mul] at htri
    have h1 : |s| * |w 0| ≤ 1 * |w 0| := mul_le_mul_of_nonneg_right hs_bound (abs_nonneg _)
    have h2 : |s| * |w 1| * euclidNorm (adjCol B j) ≤ 1 * |w 1| * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs_bound (abs_nonneg _)) hadj_norm
        (euclidNorm_nonneg _) (by positivity)
    have hsum_w : |w 0| + |w 1| ≤ Real.sqrt 2 * euclidNorm w := by
      rw [euclidNorm_fin2, ← Real.sqrt_mul (by norm_num)]; refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (|w 0| - |w 1|), sq_abs (w 0), sq_abs (w 1)]
    linarith
  calc euclidNorm (resolvent A *ᵥ (rankTwoLeftFactor s B j *ᵥ w))
      ≤ (1 / (1 - cα)) * (Real.sqrt 2 * euclidNorm w) :=
        le_trans hres (mul_le_mul_of_nonneg_left hU_norm (by positivity))
    _ = (Real.sqrt 2 / (1 - cα)) * euclidNorm w := by ring

/-- Sharpened penultimate coupling bound on `coreInteractionMatrix` with `√(1 + α g_max)`
instead of `(1 + α g_max)`:
`‖T_m w‖₂ ≤ 2 √(1 + α g_max) C λ^{d(i_m, i_{m+1}) - 1} ‖w‖₂`. -/
theorem coreInteractionMatrix_mulVec_euclidNorm_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι}
    {Afull : Matrix ι ι ℝ} {cα α : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hAf_herm : Afull.IsHermitian) (hAf_spec : ∀ k : ι, hAf_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hAf_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → Afull u v = 0)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α) (hB_le1 : ∀ n (u v : ι), |B n u v| ≤ 1)
    (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (m : ℕ)
    (hAm1_nonneg : ∀ u w : ι, 0 ≤ A (m + 1) u w) (hAm1_le : ∀ u w : ι, A (m + 1) u w ≤ Afull u w)
    (hBm_nonneg : ∀ u : ι, 0 ≤ B m u (idx m))
    (hBm1_nonneg : ∀ w : ι, 0 ≤ B (m + 1) w (idx (m + 1)))
    (hBm1_le : ∀ w : ι, B (m + 1) w (idx (m + 1)) ≤ Afull w (idx (m + 1)))
    (hreach : G.Reachable (idx m) (idx (m + 1))) (v : Fin 2 → ℝ) :
    euclidNorm (coreInteractionMatrix A B s idx m *ᵥ v) ≤
      2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα *
        (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) * euclidNorm v := by
  set i := idx m; set j := idx (m + 1)
  set T := coreInteractionMatrix A B s idx m
  have hlam_pos := decayRate_pos hc0 hc1; have hlam_lt1 := decayRate_lt_one cα
  have hC_pos := decayConst_pos hc1
  have hC_ge : 1 / (1 - cα) ≤ decayConst cα := by rw [decayConst_def]; exact le_max_left _ _
  have hcol_m : euclidNorm (adjCol (B m) i) ^ 2 ≤ α * (gmax : ℝ) :=
    sq_euclidNorm_adjCol_le (hB_diag m) (hB_supp m) (hB_entry m) (hB_le1 m) hdeg i
  have hres_euclid : ∀ {M : Matrix ι ι ℝ} (hM : M.IsHermitian),
      (∀ k : ι, hM.eigenvalues k ∈ Set.Icc (-cα) cα) →
      euclidNorm (resolvent M *ᵥ basisVec j) ≤ decayConst cα := fun hM hMs ↦ by
    have hb : euclidNorm (basisVec j) = 1 := by rw [euclidNorm_def]; simp [basisVec_apply]
    have hr := resolvent_mulVec_euclidNorm_le hM hc1 hMs (basisVec j)
    rw [hb, mul_one] at hr; exact le_trans hr hC_ge
  have hres_sub_euclid : euclidNorm ((resolvent Afull - 1) *ᵥ basisVec j) ≤ decayConst cα := by
    have hle_entry : ∀ u : ι, ((resolvent Afull - 1) *ᵥ basisVec j) u ^ 2 ≤
        (resolvent Afull *ᵥ basisVec j) u ^ 2 := fun u ↦ by
      simp only [Matrix.mulVec, dotProduct, basisVec_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have ha := abs_resolvent_sub_one_entry_le hAf_herm hc1 hAf_spec u j
      rw [← sq_abs ((resolvent Afull - 1) u j), ← sq_abs (resolvent Afull u j)]
      nlinarith [abs_nonneg ((resolvent Afull - 1) u j), abs_nonneg (resolvent Afull u j)]
    have hnorm_le : euclidNorm ((resolvent Afull - 1) *ᵥ basisVec j) ≤
        euclidNorm (resolvent Afull *ᵥ basisVec j) := by
      rw [euclidNorm_def, euclidNorm_def]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun u _ ↦ hle_entry u)
    exact le_trans hnorm_le (hres_euclid hAf_herm hAf_spec)
  set τ := (decayRate cα) ^ ((G.dist i j : ℤ) - 1)
  have hpow_ge : (decayRate cα) ^ (G.dist i j) ≤ τ := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right_of_le_one₀ hlam_pos (le_of_lt hlam_lt1) (by omega)
  have hT10 : |T 1 0| ≤ decayConst cα * τ := by
    have h10 : T 1 0 = s (m + 1) * resolvent (A (m + 1)) i j := by
      dsimp [T]
      rw [coreInteractionMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, rankTwoRightFactor_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte, Matrix.mul_apply, rankTwoLeftFactor_apply, basisVec_apply, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      dsimp [i, j]; ring
    rw [h10, abs_mul]
    calc |s (m + 1)| * |resolvent (A (m + 1)) i j|
        ≤ 1 * (decayConst cα * (decayRate cα) ^ (G.dist i j)) :=
          mul_le_mul (hs_bound (m + 1))
            (abs_resolvent_entry_le_decay (hA_herm (m + 1)) hc1 (hA_spec (m + 1))
              (hA_supp (m + 1)) hreach) (abs_nonneg _) zero_le_one
      _ ≤ decayConst cα * τ := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hC_pos)
  have hT11 : |T 1 1| ≤ decayConst cα * τ := by
    have h11 : T 1 1 = s (m + 1) * ∑ w : ι, resolvent (A (m + 1)) i w * B (m + 1) w j := by
      dsimp [T]
      rw [coreInteractionMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, rankTwoRightFactor_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte, Matrix.mul_apply, rankTwoLeftFactor_apply, adjCol_apply, basisVec_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp [i, j]; ring
    rw [h11, abs_mul]
    have hsum_nn : 0 ≤ ∑ w : ι, resolvent (A (m + 1)) i w * B (m + 1) w j :=
      Finset.sum_nonneg fun w _ ↦ mul_nonneg (resolvent_entrywise_nonneg (hA_herm (m + 1))
        (le_of_lt hc0) hc1 (hA_spec (m + 1)) hAm1_nonneg i w) (hBm1_nonneg w)
    have hunitAf := resolvent_isUnit_of_eigenvalues_Icc hAf_herm hc1 hAf_spec
    have hsum_le : ∑ w : ι, resolvent (A (m + 1)) i w * B (m + 1) w j ≤
      (resolvent Afull - 1) i j := by
      rw [← resolvent_mul_self_eq_sub_one hunitAf, Matrix.mul_apply]
      exact Finset.sum_le_sum fun w _ ↦ mul_le_mul
        (resolvent_entrywise_nonneg_le (hA_herm (m + 1)) hAf_herm (le_of_lt hc0) hc1
          (hA_spec (m + 1)) hAf_spec hAm1_nonneg hAm1_le i w)
        (hBm1_le w) (hBm1_nonneg w) (resolvent_entrywise_nonneg hAf_herm (le_of_lt hc0) hc1 hAf_spec
          (fun x y ↦ le_trans (hAm1_nonneg x y) (hAm1_le x y)) i w)
    calc |s (m + 1)| * |∑ w : ι, resolvent (A (m + 1)) i w * B (m + 1) w j|
        ≤ 1 * |(resolvent Afull - 1) i j| := by
          rw [abs_of_nonneg hsum_nn]
          exact mul_le_mul (hs_bound (m + 1)) (le_trans hsum_le (le_abs_self _))
            hsum_nn zero_le_one
      _ ≤ |resolvent Afull i j| := by
          rw [one_mul]; exact abs_resolvent_sub_one_entry_le hAf_herm hc1 hAf_spec i j
      _ ≤ decayConst cα * (decayRate cα) ^ (G.dist i j) :=
          abs_resolvent_entry_le_decay hAf_herm hc1 hAf_spec hAf_supp hreach
      _ ≤ decayConst cα * τ := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hC_pos)
  have hcol_res_dot : ∀ {M : Matrix ι ι ℝ} (hM : M.IsHermitian),
      (∀ k : ι, hM.eigenvalues k ∈ Set.Icc (-cα) cα) →
      (∀ u v : ι, u ≠ v → ¬G.Adj u v → M u v = 0) →
      |adjCol (B m) i ⬝ᵥ (resolvent M *ᵥ basisVec j)| ≤
        Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ := by
    intro M hM hMs hMsupp
    by_cases hd2 : 2 ≤ G.dist i j
    · have hdiag_le : Real.sqrt (resolvent M j j) ≤ Real.sqrt (decayConst cα) :=
        Real.sqrt_le_sqrt (le_trans (resolvent_diag_le hM hc1 hMs j) hC_ge)
      have hdot := abs_dotProduct_resolvent_mulVec_le_of_dist hc0 hc1 hM hMs hMsupp j
        (adjCol (B m) i) (G.dist i j - 1) (by omega) fun u hu ↦ by
          by_cases hui : u = i
          · subst hui; simp [adjCol_apply, hB_diag m i] at hu
          · by_cases hadj : G.Adj u i
            · have hle := (SimpleGraph.Adj.reachable hadj.symm).dist_triangle_left j
              have hd1 : G.dist i u ≤ 1 := by
                simpa using G.dist_le (SimpleGraph.Adj.toWalk hadj.symm)
              exact .inr (by omega)
            · simp [adjCol_apply, hB_supp m u i hui hadj] at hu
      have hcol_le : euclidNorm (adjCol (B m) i) ≤ Real.sqrt (α * (gmax : ℝ)) :=
        Real.le_sqrt_of_sq_le hcol_m
      have hsq2C : Real.sqrt (2 * decayConst cα) * Real.sqrt (decayConst cα) =
          Real.sqrt 2 * decayConst cα := by
        rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt (le_of_lt hC_pos)]
      calc |adjCol (B m) i ⬝ᵥ (resolvent M *ᵥ basisVec j)|
          ≤ Real.sqrt (2 * decayConst cα) * (decayRate cα) ^ (G.dist i j - 1) *
              Real.sqrt (α * (gmax : ℝ)) * Real.sqrt (decayConst cα) :=
            le_trans hdot (mul_le_mul (mul_le_mul_of_nonneg_left hcol_le (by positivity))
              hdiag_le (Real.sqrt_nonneg _) (by positivity))
        _ = Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ := by
            rw [← zpow_natCast (decayRate cα) (G.dist i j - 1),
              show ((G.dist i j - 1 : ℕ) : ℤ) = (G.dist i j : ℤ) - 1 by omega]
            calc Real.sqrt (2 * decayConst cα) * τ * Real.sqrt (α * (gmax : ℝ)) *
                  Real.sqrt (decayConst cα)
                = (Real.sqrt (2 * decayConst cα) * Real.sqrt (decayConst cα)) *
                    Real.sqrt (α * (gmax : ℝ)) * τ := by ring
              _ = _ := by rw [hsq2C]; ring
    · have hτ_ge : 1 ≤ τ := by
        dsimp [τ]
        by_cases hd0 : G.dist i j = 0
        · rw [hd0]
          simp only [CharP.cast_eq_zero, zero_sub, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one]
          exact (one_le_inv₀ hlam_pos).mpr (le_of_lt hlam_lt1)
        · have hd1 : G.dist i j = 1 := by omega
          rw [hd1]; simp
      have hcs : |adjCol (B m) i ⬝ᵥ (resolvent M *ᵥ basisVec j)| ≤
          euclidNorm (adjCol (B m) i) * euclidNorm (resolvent M *ᵥ basisVec j) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (adjCol (B m) i)
          (resolvent M *ᵥ basisVec j)
        change (adjCol (B m) i ⬝ᵥ (resolvent M *ᵥ basisVec j)) ^ 2 ≤ _ at h
        rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (adjCol (B m) i _)),
          ← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg ((resolvent M *ᵥ basisVec j) _)),
          ← euclidNorm_def, ← euclidNorm_def, ← mul_pow] at h
        exact abs_le_of_sq_le_sq h (mul_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _))
      have hcol_le : euclidNorm (adjCol (B m) i) ≤ Real.sqrt (α * (gmax : ℝ)) :=
        Real.le_sqrt_of_sq_le hcol_m
      have h1le2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      calc |adjCol (B m) i ⬝ᵥ (resolvent M *ᵥ basisVec j)|
          ≤ Real.sqrt (α * (gmax : ℝ)) * decayConst cα :=
            le_trans hcs (mul_le_mul hcol_le (hres_euclid hM hMs) (euclidNorm_nonneg _)
              (Real.sqrt_nonneg _))
        _ ≤ Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ := by
            have hstep : Real.sqrt (α * (gmax : ℝ)) * decayConst cα ≤
                Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα := by
              calc Real.sqrt (α * (gmax : ℝ)) * decayConst cα
                  = 1 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα := by ring
                _ ≤ Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h1le2 (Real.sqrt_nonneg _)) (le_of_lt hC_pos)
            exact le_trans hstep (le_mul_of_one_le_right
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (le_of_lt hC_pos))
              hτ_ge)
  have hT00 : |T 0 0| ≤ Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ := by
    have h00 :
        T 0 0 = s (m + 1) * (adjCol (B m) i ⬝ᵥ (resolvent (A (m + 1)) *ᵥ basisVec j)) := by
      dsimp [T]
      rw [coreInteractionMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, rankTwoRightFactor_apply, Fin.isValue, ↓reduceIte,
        Matrix.mul_apply, rankTwoLeftFactor_apply, basisVec_apply,
        dotProduct, Matrix.mulVec, adjCol_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [i, j]; ring
    rw [h00, abs_mul]
    calc |s (m + 1)| * |adjCol (B m) i ⬝ᵥ (resolvent (A (m + 1)) *ᵥ basisVec j)|
        ≤ 1 * (Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ) :=
          mul_le_mul (hs_bound (m + 1))
            (hcol_res_dot (hA_herm (m + 1)) (hA_spec (m + 1)) (hA_supp (m + 1)))
            (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hT01 : |T 0 1| ≤ Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ := by
    have h01 : T 0 1 = s (m + 1) *
        ∑ u : ι, B m u i * ∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j := by
      dsimp [T]
      rw [coreInteractionMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, rankTwoRightFactor_apply, ↓reduceIte,
        Matrix.mul_apply, rankTwoLeftFactor_apply, adjCol_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp [i, j]; ring
    rw [h01, abs_mul]
    have hsum_nn : 0 ≤ ∑ u : ι, B m u i * ∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j :=
      Finset.sum_nonneg fun u _ ↦ mul_nonneg (hBm_nonneg u) (Finset.sum_nonneg fun w _ ↦
        mul_nonneg (resolvent_entrywise_nonneg (hA_herm (m + 1)) (le_of_lt hc0) hc1
          (hA_spec (m + 1)) hAm1_nonneg u w) (hBm1_nonneg w))
    have hunitAf := resolvent_isUnit_of_eigenvalues_Icc hAf_herm hc1 hAf_spec
    have hsum_le : ∑ u : ι, B m u i * ∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j ≤
        adjCol (B m) i ⬝ᵥ ((resolvent Afull - 1) *ᵥ basisVec j) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      simp only [adjCol_apply, Matrix.mulVec, dotProduct, basisVec_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (hBm_nonneg u)
      rw [← resolvent_mul_self_eq_sub_one hunitAf, Matrix.mul_apply]
      exact Finset.sum_le_sum fun w _ ↦ mul_le_mul
        (resolvent_entrywise_nonneg_le (hA_herm (m + 1)) hAf_herm (le_of_lt hc0) hc1
          (hA_spec (m + 1)) hAf_spec hAm1_nonneg hAm1_le u w)
        (hBm1_le w) (hBm1_nonneg w) (resolvent_entrywise_nonneg hAf_herm (le_of_lt hc0) hc1 hAf_spec
          (fun x y ↦ le_trans (hAm1_nonneg x y) (hAm1_le x y)) u w)
    have hdot_le : adjCol (B m) i ⬝ᵥ ((resolvent Afull - 1) *ᵥ basisVec j) ≤
        Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ := by
      by_cases hd2 : 2 ≤ G.dist i j
      · have heq : adjCol (B m) i ⬝ᵥ ((resolvent Afull - 1) *ᵥ basisVec j) =
            adjCol (B m) i ⬝ᵥ (resolvent Afull *ᵥ basisVec j) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huj : u = j
          · subst huj
            have hnotadj : ¬G.Adj j i := fun hadj ↦ by
              have hd1 : G.dist i j ≤ 1 := by
                simpa using G.dist_le (SimpleGraph.Adj.toWalk hadj.symm)
              omega
            by_cases hji : j = i
            · simp [hji, adjCol_apply, hB_diag m i]
            · simp [adjCol_apply, hB_supp m j i hji hnotadj]
          · simp [Matrix.mulVec, dotProduct, basisVec_apply, Matrix.sub_apply,
              Matrix.one_apply, huj]
        rw [heq]
        exact le_trans (le_abs_self _) (hcol_res_dot hAf_herm hAf_spec hAf_supp)
      · have hτ_ge : 1 ≤ τ := by
          dsimp [τ]
          by_cases hd0 : G.dist i j = 0
          · rw [hd0]
            simp only [CharP.cast_eq_zero, zero_sub, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one]
            exact (one_le_inv₀ hlam_pos).mpr (le_of_lt hlam_lt1)
          · have hd1 : G.dist i j = 1 := by omega
            rw [hd1]; simp
        have hcs : |adjCol (B m) i ⬝ᵥ ((resolvent Afull - 1) *ᵥ basisVec j)| ≤
            euclidNorm (adjCol (B m) i) * euclidNorm ((resolvent Afull - 1) *ᵥ basisVec j) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (adjCol (B m) i)
            ((resolvent Afull - 1) *ᵥ basisVec j)
          change (adjCol (B m) i ⬝ᵥ ((resolvent Afull - 1) *ᵥ basisVec j)) ^ 2 ≤ _ at h
          rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (adjCol (B m) i _)),
            ← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
              sq_nonneg (((resolvent Afull - 1) *ᵥ basisVec j) _)),
            ← euclidNorm_def, ← euclidNorm_def, ← mul_pow] at h
          exact abs_le_of_sq_le_sq h (mul_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _))
        have hcol_le : euclidNorm (adjCol (B m) i) ≤ Real.sqrt (α * (gmax : ℝ)) :=
          Real.le_sqrt_of_sq_le hcol_m
        have h1le2 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        calc adjCol (B m) i ⬝ᵥ ((resolvent Afull - 1) *ᵥ basisVec j)
            ≤ |adjCol (B m) i ⬝ᵥ ((resolvent Afull - 1) *ᵥ basisVec j)| := le_abs_self _
          _ ≤ Real.sqrt (α * (gmax : ℝ)) * decayConst cα :=
              le_trans hcs (mul_le_mul hcol_le hres_sub_euclid (euclidNorm_nonneg _)
                (Real.sqrt_nonneg _))
          _ ≤ Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ := by
              have hstep : Real.sqrt (α * (gmax : ℝ)) * decayConst cα ≤
                  Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα := by
                calc Real.sqrt (α * (gmax : ℝ)) * decayConst cα
                    = 1 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα := by ring
                  _ ≤ Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right h1le2 (Real.sqrt_nonneg _)) (le_of_lt hC_pos)
              exact le_trans hstep (le_mul_of_one_le_right
                (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                  (le_of_lt hC_pos)) hτ_ge)
    calc |s (m + 1)| * |∑ u : ι, B m u i * ∑ w : ι, resolvent (A (m + 1)) u w * B (m + 1) w j|
        ≤ 1 * (Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ) := by
          rw [abs_of_nonneg hsum_nn]
          exact mul_le_mul (hs_bound (m + 1)) (le_trans hsum_le hdot_le) hsum_nn zero_le_one
      _ = _ := one_mul _
  have hrow0 : ((T *ᵥ v) 0) ^ 2 ≤
      (4 * α * (gmax : ℝ) * decayConst cα ^ 2 * τ ^ 2) * euclidNorm v ^ 2 := by
    have hT00_sq : T 0 0 ^ 2 ≤ 2 * α * (gmax : ℝ) * decayConst cα ^ 2 * τ ^ 2 := by
      have hsq : T 0 0 ^ 2 ≤
          (Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ) ^ 2 := by
        rw [← sq_abs (T 0 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hT00 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (mul_nonneg hα (Nat.cast_nonneg _))] at hsq
      linarith [hsq]
    have hT01_sq : T 0 1 ^ 2 ≤ 2 * α * (gmax : ℝ) * decayConst cα ^ 2 * τ ^ 2 := by
      have hsq : T 0 1 ^ 2 ≤
          (Real.sqrt 2 * Real.sqrt (α * (gmax : ℝ)) * decayConst cα * τ) ^ 2 := by
        rw [← sq_abs (T 0 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hT01 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (mul_nonneg hα (Nat.cast_nonneg _))] at hsq
      linarith [hsq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcs : (T 0 0 * v 0 + T 0 1 * v 1) ^ 2 ≤ (T 0 0 ^ 2 + T 0 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (T 0 0 * v 1 - T 0 1 * v 0)]
    rw [euclidNorm_fin2, Real.sq_sqrt (by positivity)]
    exact le_trans hcs (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hrow1 : ((T *ᵥ v) 1) ^ 2 ≤ (2 * decayConst cα ^ 2 * τ ^ 2) * euclidNorm v ^ 2 := by
    have hT10_sq : T 1 0 ^ 2 ≤ decayConst cα ^ 2 * τ ^ 2 := by
      have hsq : T 1 0 ^ 2 ≤ (decayConst cα * τ) ^ 2 := by
        rw [← sq_abs (T 1 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hT10 2
      rwa [mul_pow] at hsq
    have hT11_sq : T 1 1 ^ 2 ≤ decayConst cα ^ 2 * τ ^ 2 := by
      have hsq : T 1 1 ^ 2 ≤ (decayConst cα * τ) ^ 2 := by
        rw [← sq_abs (T 1 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hT11 2
      rwa [mul_pow] at hsq
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcs : (T 1 0 * v 0 + T 1 1 * v 1) ^ 2 ≤ (T 1 0 ^ 2 + T 1 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (T 1 0 * v 1 - T 1 1 * v 0)]
    rw [euclidNorm_fin2, Real.sq_sqrt (by positivity)]
    exact le_trans hcs (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [euclidNorm_fin2]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (euclidNorm_nonneg v), ?_⟩
  rw [mul_pow, mul_pow, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Real.sq_sqrt (by positivity)]
  have hsum_rows : ((T *ᵥ v) 0) ^ 2 + ((T *ᵥ v) 1) ^ 2 ≤
      (2 + 4 * α * (gmax : ℝ)) * decayConst cα ^ 2 * τ ^ 2 * euclidNorm v ^ 2 := by
    linarith [hrow0, hrow1]
  refine le_trans hsum_rows ?_
  have h24 : (2 + 4 * α * (gmax : ℝ)) ≤ 4 * (1 + α * (gmax : ℝ)) := by linarith
  have heu : 0 ≤ decayConst cα ^ 2 * τ ^ 2 * euclidNorm v ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  calc (2 + 4 * α * (gmax : ℝ)) * decayConst cα ^ 2 * τ ^ 2 * euclidNorm v ^ 2
      = (2 + 4 * α * (gmax : ℝ)) * (decayConst cα ^ 2 * τ ^ 2 * euclidNorm v ^ 2) := by ring
    _ ≤ 4 * (1 + α * (gmax : ℝ)) * (decayConst cα ^ 2 * τ ^ 2 * euclidNorm v ^ 2) :=
        mul_le_mul_of_nonneg_right h24 heu
    _ = 4 * (1 + α * (gmax : ℝ)) * decayConst cα ^ 2 * τ ^ 2 * euclidNorm v ^ 2 := by ring

/-- Sharpened penultimate coupling bound on `coreInteractionMatrix` derived from a single-edge
layer-difference step `(s (m + 1), B (m + 1))` without requiring a separate `Afull` matrix. -/
theorem coreInteractionMatrix_mulVec_euclidNorm_le_sqrt_of_step
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {A B : ℕ → Matrix ι ι ℝ} {s : ℕ → ℝ} {idx : ℕ → ι}
    {cα α : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) (hα : 0 ≤ α)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hA_spec : ∀ n (k : ι), (hA_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → A n u v = 0)
    (hA_nonneg : ∀ n (u w : ι), 0 ≤ A n u w)
    (hB_herm : ∀ n, (B n).IsHermitian)
    (hB_spec : ∀ n (k : ι), (hB_herm n).eigenvalues k ∈ Set.Icc (-cα) cα)
    (hB_diag : ∀ n (u : ι), B n u u = 0)
    (hB_supp : ∀ n (u v : ι), u ≠ v → ¬G.Adj u v → B n u v = 0)
    (hB_entry : ∀ n (u v : ι), |B n u v| ≤ α)
    (hB_nonneg : ∀ n (u w : ι), 0 ≤ B n u w)
    (hs_bound : ∀ n, |s n| ≤ 1)
    {gmax : ℕ} (hdeg : ∀ v : ι, (G.neighborFinset v).card ≤ gmax) (m : ℕ)
    (hdiff_eq :
      layerDiffMatrix A (m + 1) = singleEdgeRankTwoUpdate (s (m + 1)) (B (m + 1)) (idx (m + 1)))
    (hdir : (s (m + 1) = -1 ∧ B (m + 1) = A (m + 1)) ∨
      (s (m + 1) = 1 ∧ B (m + 1) = A (m + 2)))
    (hreach : G.Reachable (idx m) (idx (m + 1))) (v : Fin 2 → ℝ) :
    euclidNorm (coreInteractionMatrix A B s idx m *ᵥ v) ≤
      2 * Real.sqrt (1 + α * (gmax : ℝ)) * decayConst cα *
        (decayRate cα) ^ ((G.dist (idx m) (idx (m + 1)) : ℤ) - 1) * euclidNorm v := by
  have hB_le1 : ∀ n (u v : ι), |B n u v| ≤ 1 := fun n u v ↦
    le_trans (abs_entry_le_cα_of_hermitian (hB_herm n) (le_of_lt hc0) (hB_spec n) u v)
      (le_of_lt hc1)
  rcases hdir with ⟨_, hB1⟩ | ⟨hs1, hB1⟩
  · exact coreInteractionMatrix_mulVec_euclidNorm_le_sqrt (Afull := A (m + 1)) hc0 hc1 hα
      hA_herm hA_spec hA_supp (hA_herm (m + 1)) (hA_spec (m + 1)) (hA_supp (m + 1))
      hB_diag hB_supp hB_entry hB_le1 hs_bound hdeg m (hA_nonneg (m + 1))
      (fun _ _ ↦ le_rfl) (fun u ↦ hB_nonneg m u (idx m))
      (fun w ↦ hB_nonneg (m + 1) w (idx (m + 1))) (fun w ↦ by rw [hB1]) hreach v
  · have hAm1_le : ∀ u w : ι, A (m + 1) u w ≤ A (m + 2) u w := fun u w ↦ by
      have hd := congrFun (congrFun hdiff_eq u) w
      simp only [layerDiffMatrix_apply, hs1, hB1, singleEdgeRankTwoUpdate_apply, one_mul] at hd
      have h0 : 0 ≤ (if u = idx (m + 1) then A (m + 2) w (idx (m + 1)) else 0) +
          (if w = idx (m + 1) then A (m + 2) u (idx (m + 1)) else 0) := by
        split_ifs <;> linarith [hA_nonneg (m + 2) w (idx (m + 1)), hA_nonneg (m + 2) u (idx (m +
          1))]
      linarith
    exact coreInteractionMatrix_mulVec_euclidNorm_le_sqrt (Afull := A (m + 2)) hc0 hc1 hα
      hA_herm hA_spec hA_supp (hA_herm (m + 2)) (hA_spec (m + 2)) (hA_supp (m + 2))
      hB_diag hB_supp hB_entry hB_le1 hs_bound hdeg m (hA_nonneg (m + 1))
      hAm1_le (fun u ↦ hB_nonneg m u (idx m))
      (fun w ↦ hB_nonneg (m + 1) w (idx (m + 1))) (fun w ↦ by rw [hB1]) hreach v

end TelescopedBounds

end Papers.arxiv_2609_24638
