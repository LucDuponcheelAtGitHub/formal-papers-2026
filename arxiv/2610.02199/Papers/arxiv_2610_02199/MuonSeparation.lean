module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jichao Jiang, Cristian McGee, El Houcine
   Bergou, HanQin Cai, Aritra Dutta, "TACO: Ternary Absolute-max Column-wise One-sparse
   Optimizer for LLM Fine-Tuning", arXiv:2610.02199 (v2), https://arxiv.org/abs/2610.02199.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02199.Continuation
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor

/-!
# Muon Steepest Descent and Continuation Separation (`thm:muon-sep`)

This module formalizes Muon's local steepest-descent optimality (`Muonlocal_minimization_problem`),
the Muon optimizer proxy (`eq:muon-proxy`), and the continuation separation theorem (`thm:muon-sep`)
of `arXiv:2610.02199v2`.

## Main declarations

* `muon_local_minimizer_of_svd`, `muon_local_minimizer_polar`: exact local steepest-descent
  optimality of `-√(m/n) U Vᵀ` and `-√(m/n) G.polarFactor` for `min_D ⟨G, D⟩_F` subject to
  `‖D‖_{(2,n→2,m)} ≤ 1`.
* `polarFactor_vecMulVec_of_ne_zero`, `polarFactor_vecMulVec`, `muonProxyStep`, `muonProxyState`,
  `muonProxyWeight`: rank-1 SVD reduction of `Matrix.polarFactor` and the momentum-based Muon
  proxy iteration.
* `muon_continuation_limit`, `muon_continuation_separation`,
  `muon_ne_taco_endpoint_of_not_pos_smul`: Muon iterates lie in $\mathcal{C}(W_0, z)$ with limit
  `W₀ + (r zᵀ) / ‖z‖₂²`, closed-form separation from `W_TACO★`, null-space output agreement
  `(W_Muon★ - W_TACO★) z = 0`, and strict endpoint inequality whenever `r ≠ 0` and
  `z ∉ ℝ_{>0} • sign(z)`.

## Source correspondence

* `taco.tex` lines 274–281, lines 433–436.
* `Appendix.tex` lines 149–160, lines 201–218, lines 266–270.

## Formalization Notes

None.
-/

@[expose] public section

namespace Matrix
export PaperLib.Matrix (polarFactor)
end Matrix

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_02199

section MuonSeparation

private lemma mul_mulVec_eq {m k n : Type*} [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) (x : n → ℝ) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma sum_mulVec_sq_of_orthonormalCols {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (y : r → ℝ) :
    ∑ i : m, (U *ᵥ y) i ^ 2 = ∑ k : r, y k ^ 2 := by
  have h1 : ∀ i : m, (U *ᵥ y) i ^ 2 = ∑ k₁ : r, ∑ k₂ : r, (y k₁ * y k₂) * (U i k₁ * U i k₂) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans ∑ k₁ : r, ∑ k₂ : r, (y k₁ * y k₂) * (Uᵀ * U) k₁ k₂
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [← Finset.mul_sum]
    rfl
  · rw [hU]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    simp [Matrix.one_apply, sq]

private lemma l2_opNorm_mul_transpose_le_one {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (open scoped Matrix.Norms.L2Operator in ‖U * Vᵀ‖) ≤ 1 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let y : r → ℝ := Vᵀ *ᵥ x.ofLp
  have hmul : (U * Vᵀ) *ᵥ x.ofLp = U *ᵥ y := mul_mulVec_eq U Vᵀ x.ofLp
  have hUy : ∑ i : m, ((U * Vᵀ) *ᵥ x.ofLp) i ^ 2 = ∑ k : r, y k ^ 2 := by
    rw [hmul, sum_mulVec_sq_of_orthonormalCols hU y]
  have hVy : ∑ j : n, (V *ᵥ y) j ^ 2 = ∑ k : r, y k ^ 2 :=
    sum_mulVec_sq_of_orthonormalCols hV y
  have hcross : ∑ j : n, x.ofLp j * (V *ᵥ y) j = ∑ k : r, y k ^ 2 := by
    calc
      ∑ j : n, x.ofLp j * (V *ᵥ y) j
          = ∑ j : n, ∑ k : r, x.ofLp j * (V j k * y k) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ k : r, (∑ j : n, V j k * x.ofLp j) * y k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k : r, y k ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hyk : (∑ j : n, V j k * x.ofLp j) = y k := by
              simp [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            rw [hyk, sq]
  have hbessel : ∑ k : r, y k ^ 2 ≤ ∑ j : n, x.ofLp j ^ 2 := by
    have hnn : 0 ≤ ∑ j : n, (x.ofLp j - (V *ᵥ y) j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : ∑ j : n, (x.ofLp j - (V *ᵥ y) j) ^ 2 =
        (∑ j : n, x.ofLp j ^ 2) - 2 * (∑ j : n, x.ofLp j * (V *ᵥ y) j) +
          ∑ j : n, (V *ᵥ y) j ^ 2 := by
      calc
        ∑ j : n, (x.ofLp j - (V *ᵥ y) j) ^ 2
            = ∑ j : n, (x.ofLp j ^ 2 - 2 * (x.ofLp j * (V *ᵥ y) j) + (V *ᵥ y) j ^ 2) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : n, x.ofLp j ^ 2) - 2 * (∑ j : n, x.ofLp j * (V *ᵥ y) j) +
              ∑ j : n, (V *ᵥ y) j ^ 2 := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    linarith [hnn, hexp, hVy, hcross]
  change ‖(EuclideanSpace.equiv m ℝ).symm ((U * Vᵀ) *ᵥ x.ofLp)‖ ≤ ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  change √(∑ i : m, ((U * Vᵀ) *ᵥ x.ofLp) i ^ 2) ≤ √(∑ j : n, x.ofLp j ^ 2)
  rw [hUy]
  exact Real.sqrt_le_sqrt hbessel

private lemma frobInner_svd_decomp {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {G : Matrix m n ℝ}
    (hG : G = U * Matrix.diagonal σ * Vᵀ) (D : Matrix m n ℝ) :
    frobInner G D = ∑ k : r, σ k * dotProduct (fun i ↦ U i k) (D *ᵥ fun j ↦ V j k) := by
  have hG_entry : ∀ i j, G i j = ∑ k : r, σ k * U i k * V j k := by
    intro i j
    rw [hG, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  rw [frobInner_eq_sum]
  calc
    ∑ i : m, ∑ j : n, G i j * D i j
        = ∑ i : m, ∑ j : n, ∑ k : r, σ k * U i k * (D i j * V j k) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hG_entry i j, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : r, σ k * ∑ i : m, U i k * ∑ j : n, D i j * V j k := by
          trans ∑ i : m, ∑ k : r, ∑ j : n, σ k * U i k * (D i j * V j k)
          · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : r, σ k * dotProduct (fun i ↦ U i k) (D *ᵥ fun j ↦ V j k) := rfl

private lemma col_sq_sum_eq_one_of_orthonormalCols {m r : Type*} [Fintype m]
    [DecidableEq r] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (k : r) :
    ∑ i : m, U i k ^ 2 = 1 := by
  have hkk := congrFun (congrFun hU k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
  simpa only [sq] using hkk

private lemma neg_l2_opNorm_le_dotProduct_mulVec_of_orthonormal {m n r : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (D : Matrix m n ℝ) (k : r) :
    -(open scoped Matrix.Norms.L2Operator in ‖D‖) ≤
      dotProduct (fun i ↦ U i k) (D *ᵥ fun j ↦ V j k) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let uk : m → ℝ := fun i ↦ U i k
  let vk : n → ℝ := fun j ↦ V j k
  have huk : ∑ i : m, uk i ^ 2 = 1 := col_sq_sum_eq_one_of_orthonormalCols hU k
  have hvk : ∑ j : n, vk j ^ 2 = 1 := col_sq_sum_eq_one_of_orthonormalCols hV k
  have hcs : |dotProduct uk (D *ᵥ vk)| ≤ √(∑ i : m, (D *ᵥ vk) i ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ uk (D *ᵥ vk)
    rw [huk, one_mul] at hsq
    exact Real.le_sqrt_of_sq_le (by simpa [dotProduct, sq_abs] using hsq)
  have hmv := D.l2_opNorm_mulVec ((EuclideanSpace.equiv n ℝ).symm vk)
  have hnorm_lhs : ‖(EuclideanSpace.equiv m ℝ).symm (D *ᵥ vk)‖ = √(∑ i : m, (D *ᵥ vk) i ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm_vk : ‖(EuclideanSpace.equiv n ℝ).symm vk‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs, hvk]
  have heqv : ((EuclideanSpace.equiv n ℝ).symm vk).ofLp = vk := rfl
  rw [heqv, hnorm_lhs, hnorm_vk, mul_one] at hmv
  have habs : |dotProduct uk (D *ᵥ vk)| ≤ ‖D‖ := hcs.trans hmv
  exact (abs_le.mp habs).1

/-- Local steepest-descent optimality in the Muon `(2, n → 2, m)` geometry for a matrix with real
singular value decomposition `G = U diag(σ) Vᵀ` (`Uᵀ U = 1`, `Vᵀ V = 1`, `σ ≥ 0`):
`D★ = -√(m / n) • (U * Vᵀ)` satisfies `‖D★‖_{(2,n→2,m)} ≤ 1` and minimizes `⟨G, D⟩_F` over all
`D` with `‖D‖_{(2,n→2,m)} ≤ 1`. -/
theorem muon_local_minimizer_of_svd {m n r : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [Nonempty n] [Fintype r] [DecidableEq r]
    {G : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k : r, 0 ≤ σ k)
    (hG : G = U * Matrix.diagonal σ * Vᵀ) :
    let c : ℝ := √((Fintype.card m : ℝ) / (Fintype.card n : ℝ))
    let Dstar : Matrix m n ℝ := -(c • (U * Vᵀ))
    inducedOpNorm 2 2 Dstar ≤ 1 ∧
      frobInner G Dstar = -(c * ∑ k : r, σ k) ∧
      ∀ D : Matrix m n ℝ, inducedOpNorm 2 2 D ≤ 1 → frobInner G Dstar ≤ frobInner G D := by
  classical
  open scoped Matrix.Norms.L2Operator in
  intro c Dstar
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hm_pos hn_pos)
  have hcinv_pos : 0 < √((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hn_pos hm_pos)
  have hprod_one : √((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * c = 1 := by
    dsimp [c]
    rw [← Real.sqrt_mul (div_nonneg hn_pos.le hm_pos.le)]
    have hmul : ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
        ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) = 1 := by
      field_simp [hm_pos.ne', hn_pos.ne']
    rw [hmul, Real.sqrt_one]
  have hnorm_Dstar : inducedOpNorm 2 2 Dstar ≤ 1 := by
    rw [spectralNormalizedOpNorm_eq]
    have hDn : ‖Dstar‖ = c * ‖U * Vᵀ‖ := by
      dsimp [Dstar]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
    rw [hDn, ← mul_assoc, hprod_one, one_mul]
    exact l2_opNorm_mul_transpose_le_one hU hV
  have hval_UV : frobInner G (U * Vᵀ) = ∑ k : r, σ k := by
    rw [frobInner_svd_decomp hG]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hVt : Vᵀ *ᵥ (fun j ↦ V j k) = fun l : r ↦ if l = k then 1 else 0 := by
      ext l
      have hlk := congrFun (congrFun hV l) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply] using hlk
    have hUVv : (U * Vᵀ) *ᵥ (fun j ↦ V j k) = fun i ↦ U i k := by
      rw [mul_mulVec_eq, hVt]
      ext i
      simp [Matrix.mulVec, dotProduct]
    have hdot : dotProduct (fun i ↦ U i k) (fun i ↦ U i k) = 1 := by
      simpa [dotProduct, sq] using col_sq_sum_eq_one_of_orthonormalCols hU k
    rw [hUVv, hdot, mul_one]
  have hval : frobInner G Dstar = -(c * ∑ k : r, σ k) := by
    dsimp [Dstar]
    rw [frobInner_neg_right, frobInner_smul_right, hval_UV]
  refine ⟨hnorm_Dstar, hval, fun D hD ↦ ?_⟩
  rw [spectralNormalizedOpNorm_eq] at hD
  have hD_l2 : ‖D‖ ≤ c := by
    have hmul := mul_le_mul_of_nonneg_left hD hc_pos.le
    have hswap : c * (√((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * ‖D‖) = ‖D‖ := by
      rw [← mul_assoc, mul_comm c, hprod_one, one_mul]
    rwa [hswap, mul_one] at hmul
  rw [hval, frobInner_svd_decomp hG, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk := neg_l2_opNorm_le_dotProduct_mulVec_of_orthonormal hU hV D k
  have hk' : -c ≤ dotProduct (fun i ↦ U i k) (D *ᵥ fun j ↦ V j k) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hk' (hσ k)
  linarith

/-- Unconditional Muon local steepest-descent optimality via `Matrix.polarFactor`: for every
matrix `G : Matrix (Fin m) (Fin n) ℝ` (`m, n > 0`), `D★ = -√(m / n) • G.polarFactor` satisfies
`‖D★‖_{(2,n→2,m)} ≤ 1` and minimizes `⟨G, D⟩_F` over `{D | ‖D‖_{(2,n→2,m)} ≤ 1}`. -/
theorem muon_local_minimizer_polar {m n : ℕ} [NeZero m] [NeZero n]
    (G : Matrix (Fin m) (Fin n) ℝ) :
    let c : ℝ := √((m : ℝ) / (n : ℝ))
    let Dstar : Matrix (Fin m) (Fin n) ℝ := -(c • G.polarFactor)
    inducedOpNorm 2 2 Dstar ≤ 1 ∧
      ∀ D : Matrix (Fin m) (Fin n) ℝ, inducedOpNorm 2 2 D ≤ 1 →
        frobInner G Dstar ≤ frobInner G D := by
  open scoped Matrix.Norms.L2Operator in
  intro c Dstar
  let S := Matrix.canonicalThinSVD G
  have hS : S.IsCompactSVD G := (Matrix.isOrderedThinSVD_canonicalThinSVD G).1
  obtain ⟨hU, hV, hσ, hG_eval⟩ := (Matrix.CompactSVD.isCompactSVD_iff S G).mp hS
  rw [Matrix.CompactSVD.eval_def] at hG_eval
  have hsvd := muon_local_minimizer_of_svd hU hV hσ hG_eval
  simp only [Fintype.card_fin] at hsvd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hm_pos hn_pos)
  have hprod_one : √((n : ℝ) / (m : ℝ)) * c = 1 := by
    dsimp [c]
    rw [← Real.sqrt_mul (div_nonneg hn_pos.le hm_pos.le)]
    have hmul : ((n : ℝ) / (m : ℝ)) * ((m : ℝ) / (n : ℝ)) = 1 := by
      field_simp [hm_pos.ne', hn_pos.ne']
    rw [hmul, Real.sqrt_one]
  have hnorm_Dstar : inducedOpNorm 2 2 Dstar ≤ 1 := by
    rw [spectralNormalizedOpNorm_eq]
    simp only [Fintype.card_fin]
    have hDn : ‖Dstar‖ = c * ‖G.polarFactor‖ := by
      dsimp [Dstar]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
    rw [hDn, ← mul_assoc, hprod_one, one_mul]
    exact PaperLib.Matrix.l2_opNorm_polarFactor_le_one G
  have hpol_eq : G.polarFactor =
      S.U * Matrix.diagonal (fun k ↦ if 0 < S.s k then (1 : ℝ) else 0) * S.Vᵀ :=
    PaperLib.Matrix.CompactSVD.IsCompactSVD.polarFactor_eq hS
  have hval_pol : frobInner G G.polarFactor = ∑ k : Fin (min m n), S.s k := by
    rw [frobInner_svd_decomp hG_eval, hpol_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases (hσ k).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hVt : S.Vᵀ *ᵥ (fun j ↦ S.V j k) = fun l ↦ if l = k then (1 : ℝ) else 0 := by
        ext l
        have hlk := congrFun (congrFun hV l) k
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply] using hlk
      have hdiag : Matrix.diagonal (fun l : Fin (min m n) ↦ if 0 < S.s l then (1 : ℝ) else 0) *ᵥ
          (fun l ↦ if l = k then (1 : ℝ) else 0) = fun l ↦ if l = k then 1 else 0 := by
        ext l
        by_cases hlk : l = k
        · subst hlk; simp [Matrix.mulVec_diagonal, hpos]
        · simp [Matrix.mulVec_diagonal, hlk]
      have hmulv : (S.U * Matrix.diagonal (fun l ↦ if 0 < S.s l then (1 : ℝ) else 0) * S.Vᵀ) *ᵥ
          (fun j ↦ S.V j k) = fun i ↦ S.U i k := by
        rw [Matrix.mul_assoc, mul_mulVec_eq, mul_mulVec_eq, hVt, hdiag]
        ext i; simp [Matrix.mulVec, dotProduct]
      have hdot : dotProduct (fun i ↦ S.U i k) (fun i ↦ S.U i k) = 1 := by
        simpa [dotProduct, sq] using col_sq_sum_eq_one_of_orthonormalCols hU k
      rw [hmulv, hdot, mul_one]
  have hDstar_eq : frobInner G Dstar = frobInner G (-(c • (S.U * S.Vᵀ))) := by
    dsimp [Dstar]
    rw [frobInner_neg_right, frobInner_smul_right, hval_pol, hsvd.2.1]
  exact ⟨hnorm_Dstar, fun D hD ↦ hDstar_eq ▸ hsvd.2.2 D hD⟩

/-- Exact polar factor of a nonzero rank-1 outer product `b zᵀ`:
`polarFactor (b zᵀ) = (‖b‖₂ * ‖z‖₂)⁻¹ • (b zᵀ)`. -/
theorem polarFactor_vecMulVec_of_ne_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {b : m → ℝ} {z : n → ℝ} (hb : b ≠ 0) (hz : z ≠ 0) :
    (Matrix.vecMulVec b z).polarFactor =
      (√(∑ i : m, b i ^ 2) * √(∑ j : n, z j ^ 2))⁻¹ • Matrix.vecMulVec b z := by
  let nb : ℝ := √(∑ i : m, b i ^ 2)
  let nz : ℝ := √(∑ j : n, z j ^ 2)
  have hnb_sq : 0 < ∑ i : m, b i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb
    change b i₀ ≠ 0 at hi₀
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hnz_sq : 0 < ∑ j : n, z j ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    change z j₀ ≠ 0 at hj₀
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have hnb : 0 < nb := Real.sqrt_pos.mpr hnb_sq
  have hnz : 0 < nz := Real.sqrt_pos.mpr hnz_sq
  let U : Matrix m (Fin 1) ℝ := Matrix.of fun i _ ↦ b i / nb
  let V : Matrix n (Fin 1) ℝ := Matrix.of fun j _ ↦ z j / nz
  let σ : Fin 1 → ℝ := fun _ ↦ nb * nz
  have hnb_sq_eq : nb ^ 2 = ∑ i : m, b i ^ 2 := Real.sq_sqrt hnb_sq.le
  have hnz_sq_eq : nz ^ 2 = ∑ j : n, z j ^ 2 := Real.sq_sqrt hnz_sq.le
  have hU : Uᵀ * U = 1 := by
    ext r c
    fin_cases r; fin_cases c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U, Matrix.one_apply_eq]
    have hsum : ∑ i : m, (b i / nb) * (b i / nb) = (∑ i : m, b i ^ 2) / nb ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, ← hnb_sq_eq]
    exact div_self (pow_ne_zero 2 hnb.ne')
  have hV : Vᵀ * V = 1 := by
    ext r c
    fin_cases r; fin_cases c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, V, Matrix.one_apply_eq]
    have hsum : ∑ j : n, (z j / nz) * (z j / nz) = (∑ j : n, z j ^ 2) / nz ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, ← hnz_sq_eq]
    exact div_self (pow_ne_zero 2 hnz.ne')
  have hσ : ∀ k : Fin 1, 0 < σ k := fun _ ↦ mul_pos hnb hnz
  have hA : Matrix.vecMulVec b z = U * Matrix.diagonal σ * Vᵀ := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ite_true, U, V, σ]
    field_simp [hnb.ne', hnz.ne']
  rw [PaperLib.Matrix.polarFactor_eq_mul_transpose_of_real_svd_pos hU hV hσ hA]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, U, V]
  change (b i / nb) * (z j / nz) = (nb * nz)⁻¹ * (b i * z j)
  field_simp [hnb.ne', hnz.ne']

/-- Total polar-factor formula for `vecMulVec b z` including the zero cases `b = 0 ∨ z = 0`. -/
theorem polarFactor_vecMulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (b : m → ℝ) (z : n → ℝ) :
    (Matrix.vecMulVec b z).polarFactor =
      if b = 0 ∨ z = 0 then 0
      else (√(∑ i : m, b i ^ 2) * √(∑ j : n, z j ^ 2))⁻¹ • Matrix.vecMulVec b z := by
  by_cases hbz : b = 0 ∨ z = 0
  · rw [ite_eq_left hbz]
    rcases hbz with rfl | rfl
    · have hm : Matrix.vecMulVec (0 : m → ℝ) z = 0 := by ext i j; simp [Matrix.vecMulVec_apply]
      rw [hm, PaperLib.Matrix.polarFactor_zero]
    · have hz : Matrix.vecMulVec b (0 : n → ℝ) = 0 := by ext i j; simp [Matrix.vecMulVec_apply]
      rw [hz, PaperLib.Matrix.polarFactor_zero]
  · rw [ite_eq_right hbz]
    rw [not_or] at hbz
    exact polarFactor_vecMulVec_of_ne_zero hbz.1 hbz.2

/-- One step of the momentum-based Muon proxy on `(W_t, B_{t-1})` via `Matrix.polarFactor`. -/
noncomputable def muonProxyStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (β : ℝ) (F : Matrix m n ℝ → ℝ) (η_t : ℝ) (st : Matrix m n ℝ × Matrix m n ℝ) :
    Matrix m n ℝ × Matrix m n ℝ :=
  let B := β • st.2 + matGrad F st.1
  (st.1 - η_t • B.polarFactor, B)

/-- Trajectory `(W_t, B_{t-1})` of the Muon proxy starting from `(W₀, 0)`. -/
noncomputable def muonProxyState {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (β : ℝ) (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) :
    ℕ → Matrix m n ℝ × Matrix m n ℝ
  | 0 => (W₀, 0)
  | t + 1 => muonProxyStep β F (η t) (muonProxyState β F η W₀ t)

/-- Matrix weight iterate `W_t` of the Muon proxy. -/
noncomputable def muonProxyWeight {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (β : ℝ) (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) (t : ℕ) :
    Matrix m n ℝ :=
  (muonProxyState β F η W₀ t).1

@[simp]
theorem muonProxyWeight_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (β : ℝ) (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) :
    muonProxyWeight β F η W₀ 0 = W₀ :=
  rfl

theorem muonProxyWeight_succ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (β : ℝ) (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) (t : ℕ) :
    muonProxyWeight β F η W₀ (t + 1) =
      muonProxyWeight β F η W₀ t -
        η t • (β • (muonProxyState β F η W₀ t).2 +
          matGrad F (muonProxyWeight β F η W₀ t)).polarFactor :=
  rfl

private lemma muonProxy_rankOne_invariant {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (β : ℝ) {φ : (m → ℝ) → ℝ} (hφ : Differentiable ℝ φ) (z : n → ℝ) (η : ℕ → ℝ)
    (W₀ : Matrix m n ℝ) (t : ℕ) :
    muonProxyWeight β (fun W ↦ φ (W *ᵥ z)) η W₀ t ∈ continuationSet W₀ z ∧
      ∃ b : m → ℝ,
        (muonProxyState β (fun W ↦ φ (W *ᵥ z)) η W₀ t).2 = Matrix.vecMulVec b z := by
  let F := fun W : Matrix m n ℝ ↦ φ (W *ᵥ z)
  induction t with
  | zero => exact ⟨self_mem_continuationSet W₀ z, 0, by simp [muonProxyState]⟩
  | succ t ih =>
    rcases ih with ⟨hW, bPrev, hBprev⟩
    let st := muonProxyState β F η W₀ t
    obtain ⟨g, hg⟩ : ∃ g : m → ℝ, matGrad F st.1 = Matrix.vecMulVec g z := by
      classical
      exact ⟨_, coherent_matGrad (hφ (st.1 *ᵥ z))⟩
    let bNext : m → ℝ := β • bPrev + g
    have hBnext : β • st.2 + matGrad F st.1 = Matrix.vecMulVec bNext z := by
      rw [hBprev, hg]
      ext i j
      simp [bNext, Matrix.vecMulVec_apply]
      ring
    have hpol : ∃ a : m → ℝ, (β • st.2 + matGrad F st.1).polarFactor = Matrix.vecMulVec a z := by
      rw [hBnext, polarFactor_vecMulVec]
      split_ifs
      · exact ⟨0, by ext i j; simp [Matrix.vecMulVec_apply]⟩
      · refine ⟨(√(∑ i : m, bNext i ^ 2) * √(∑ j : n, z j ^ 2))⁻¹ • bNext, ?_⟩
        rw [Matrix.smul_vecMulVec]
    obtain ⟨a, ha⟩ := hpol
    refine ⟨?_, bNext, hBnext⟩
    change st.1 - η t • (β • st.2 + matGrad F st.1).polarFactor ∈ continuationSet W₀ z
    rw [ha, ← Matrix.smul_vecMulVec]
    exact sub_vecMulVec_mem_continuationSet hW (η t • a)

/-- Pure Muon continuation limit for a coherent objective `F(W) = φ(W *ᵥ z)` with `z ≠ 0`: all
Muon proxy iterates lie in `C(W₀, z)` and any limit solving `W_Muon★ *ᵥ z = ustar` equals
`W₀ + ((r zᵀ) / ‖z‖₂²)`. -/
theorem muon_continuation_limit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {φ : (m → ℝ) → ℝ} (hφ : Differentiable ℝ φ) {z : n → ℝ} (hz : z ≠ 0)
    (W₀ : Matrix m n ℝ) (ustar : m → ℝ) (β : ℝ) (η_muon : ℕ → ℝ) {W_Muonstar : Matrix m n ℝ}
    (hMuon_lim : Filter.Tendsto
      (muonProxyWeight β (fun W ↦ φ (W *ᵥ z)) η_muon W₀) Filter.atTop (𝓝 W_Muonstar))
    (hMuon_out : W_Muonstar *ᵥ z = ustar) :
    (∀ t : ℕ, muonProxyWeight β (fun W ↦ φ (W *ᵥ z)) η_muon W₀ t ∈ continuationSet W₀ z) ∧
      W_Muonstar =
        W₀ + Matrix.vecMulVec ((∑ j : n, z j ^ 2)⁻¹ • (ustar - W₀ *ᵥ z)) z := by
  have hmem : ∀ t : ℕ,
      muonProxyWeight β (fun W ↦ φ (W *ᵥ z)) η_muon W₀ t ∈ continuationSet W₀ z := fun t ↦
    (muonProxy_rankOne_invariant β hφ z η_muon W₀ t).1
  have hlim_mem : W_Muonstar ∈ continuationSet W₀ z :=
    (isClosed_continuationSet W₀ z).mem_of_tendsto hMuon_lim (Filter.Eventually.of_forall hmem)
  have hdot_eq : dotProduct z z = ∑ j : n, z j ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ (sq (z j)).symm
  have hdot_pos : 0 < ∑ j : n, z j ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    change z j₀ ≠ 0 at hj₀
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (z j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have hdot_ne : dotProduct z z ≠ 0 := by rw [hdot_eq]; exact hdot_pos.ne'
  refine ⟨hmem, ?_⟩
  simpa only [hdot_eq] using continuationSet_unique_target hlim_mem hdot_ne hMuon_out

/-- Muon continuation separation: for any differentiable outer loss `φ` and nonzero input `z ≠ 0`,
Muon proxy iterates lie in `C(W₀, z)`, converge to `W_Muon★ = W₀ + r zᵀ / ‖z‖₂²` where
`r = u★ - W₀ *ᵥ z`, satisfy `W_Muon★ - W_TACO★ = r (z / ‖z‖₂² - sign(z) / ‖z‖₁)ᵀ`, and agree
with `W_TACO★` on `z`. -/
theorem muon_continuation_separation {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [LinearOrder m] [DecidableEq n] {φ : (m → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    {z : n → ℝ} (hz : z ≠ 0) (W₀ : Matrix m n ℝ) (ustar : m → ℝ)
    (k : ℕ) (μ β : ℝ) (η_taco η_muon : ℕ → ℝ) {W_TACOstar W_Muonstar : Matrix m n ℝ}
    (hTACO_lim : Filter.Tendsto
      (practicalTacoWeight k μ (fun W ↦ φ (W *ᵥ z)) η_taco W₀) Filter.atTop (𝓝 W_TACOstar))
    (hTACO_out : W_TACOstar *ᵥ z = ustar)
    (hMuon_lim : Filter.Tendsto
      (muonProxyWeight β (fun W ↦ φ (W *ᵥ z)) η_muon W₀) Filter.atTop (𝓝 W_Muonstar))
    (hMuon_out : W_Muonstar *ᵥ z = ustar) :
    let r : m → ℝ := ustar - W₀ *ᵥ z
    (∀ t : ℕ, muonProxyWeight β (fun W ↦ φ (W *ᵥ z)) η_muon W₀ t ∈ continuationSet W₀ z) ∧
      W_Muonstar = W₀ + Matrix.vecMulVec ((∑ j : n, z j ^ 2)⁻¹ • r) z ∧
      W_Muonstar - W_TACOstar = Matrix.vecMulVec r
        (fun j : n ↦ z j / (∑ i : n, z i ^ 2) - Real.sign (z j) / (∑ i : n, |z i|)) ∧
      (W_Muonstar - W_TACOstar) *ᵥ z = 0 := by
  intro r
  obtain ⟨hMuon_mem, hMuon_eq⟩ :=
    muon_continuation_limit hφ hz W₀ ustar β η_muon hMuon_lim hMuon_out
  obtain ⟨_, hTACO_eq⟩ :=
    practicalTaco_continuation_limit hφ hz W₀ ustar k μ η_taco hTACO_lim hTACO_out
  have hdiff : W_Muonstar - W_TACOstar = Matrix.vecMulVec r
      (fun j : n ↦ z j / (∑ i : n, z i ^ 2) - Real.sign (z j) / (∑ i : n, |z i|)) := by
    rw [hMuon_eq, hTACO_eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, r]
    ring
  have hnull : (W_Muonstar - W_TACOstar) *ᵥ z = 0 := by
    rw [Matrix.sub_mulVec, hMuon_out, hTACO_out, sub_self]
  exact ⟨hMuon_mem, hMuon_eq, hdiff, hnull⟩

/-- Whenever the output correction `r = ustar - W₀ *ᵥ z` is nonzero and `z` is not a positive
scalar multiple of `sign(z)`, the Muon and TACO continuation endpoints are distinct. -/
theorem muon_ne_taco_endpoint_of_not_pos_smul {m n : Type*} [Fintype n]
    {W₀ : Matrix m n ℝ} {z : n → ℝ} {ustar : m → ℝ}
    (hr : ustar - W₀ *ᵥ z ≠ 0)
    (hnot : ¬ ∃ c : ℝ, 0 < c ∧ z = c • (Real.sign ∘ z)) :
    W₀ + Matrix.vecMulVec ((∑ j : n, z j ^ 2)⁻¹ • (ustar - W₀ *ᵥ z)) z ≠
      W₀ + Matrix.vecMulVec ((∑ j : n, |z j|)⁻¹ • (ustar - W₀ *ᵥ z)) (Real.sign ∘ z) := by
  intro heq
  let W := W₀ + Matrix.vecMulVec ((∑ j : n, z j ^ 2)⁻¹ • (ustar - W₀ *ᵥ z)) z
  have hmem : W ∈ continuationSet W₀ z ∩ continuationSet W₀ (Real.sign ∘ z) :=
    ⟨⟨_, rfl⟩, ⟨_, heq⟩⟩
  rw [continuationSet_inter_eq_singleton W₀ z hnot, Set.mem_singleton_iff] at hmem
  have hz0 : z ≠ 0 := fun hz ↦ hnot ⟨1, zero_lt_one, by ext j; simp [hz]⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz0
  change z j₀ ≠ 0 at hj₀
  have hsum_pos : 0 < ∑ j : n, z j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (z j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr
  have hzero : Matrix.vecMulVec ((∑ j : n, z j ^ 2)⁻¹ • (ustar - W₀ *ᵥ z)) z = 0 :=
    add_left_cancel (hmem.trans (add_zero W₀).symm)
  have hij := congrFun (congrFun hzero i₀) j₀
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply,
    mul_eq_zero, inv_eq_zero] at hij
  rcases hij with (h1 | h2) | h3
  · exact hsum_pos.ne' h1
  · exact hi₀ h2
  · exact hj₀ h3

end MuonSeparation

end Papers.arxiv_2610_02199
