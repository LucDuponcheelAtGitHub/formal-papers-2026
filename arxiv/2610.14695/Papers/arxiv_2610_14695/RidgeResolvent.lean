module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2610_14695.RepresenterFactorization

/-!
# Ridge Resolvent Expansion (Lemma 5.2, eq. (22))

This module formalizes Lemma 5.2 (eq. (22)) and Appendix C.4 of Michael Bücker's "The price of
a weak shadow variable: inference under nonignorable missingness as relevance vanishes"
(`arXiv:2610.14695v3`):

- **SVD alignment and rank-one direction**: `svdCosTheta`, `svdRankOne`, `|svdCosTheta| ≤ 1`,
  `‖svdRankOne‖ ≤ 1`, and sign-flip independence for a simple positive smallest singular value.
- **Block-orthogonal Schur-complement reduction (Appendix C.4)**: block partitioning
  into `{k₁} ⊕ {j ≠ k₁}`, invertibility and `O((s₂ - λ)⁻¹)` norm bound on the complementary block
  `svdComplBlock`, and exact `2 × 2` block formula for `(M + λ I)⁻¹ - (s + λ cosθ)⁻¹ v₁ u₁ᵀ`.
- **Quantitative & fixed-matrix resolvent bounds
  (Lemma 5.2, eq. (22))**: exact `cosθ = -1` case, uniform small-`s`
  quantitative Schur bound under `2 λ² ≤ s (s₂ - λ)` (in particular `s ≤ s₂ / 3`), and fixed-matrix
  `O((s₂ - λ)⁻¹)` bound for all `0 ≤ λ < s`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Topology ProbabilityTheory ENNReal

/-! ### 1. SVD Resolvent Expansion (Lemma 5.2, Appendix C.4) -/

section Resolvent

/-- Signed cosine `uₖ ⬝ᵥ vₖ` between the `k`-th left and right singular vectors of `D`. -/
@[expose] noncomputable def svdCosTheta {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) : ℝ :=
  (fun i ↦ D.U i k) ⬝ᵥ (fun j ↦ D.V j k)

/-- Definitional expansion of `svdCosTheta`. -/
theorem svdCosTheta_def {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    svdCosTheta D k = (fun i ↦ D.U i k) ⬝ᵥ (fun j ↦ D.V j k) := rfl

/-- Pointwise evaluation of `svdCosTheta`. -/
@[simp, grind =]
theorem svdCosTheta_apply {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    svdCosTheta D k = (fun i ↦ D.U i k) ⬝ᵥ (fun j ↦ D.V j k) := rfl

/-- Singular rank-one matrix `vₖ uₖᵀ` associated with the `k`-th singular pair of `D`. -/
@[expose] noncomputable def svdRankOne {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (fun j ↦ D.V j k) (fun i ↦ D.U i k)

/-- Definitional expansion of `svdRankOne`. -/
theorem svdRankOne_def {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    svdRankOne D k = Matrix.vecMulVec (fun j ↦ D.V j k) (fun i ↦ D.U i k) := rfl

/-- Entrywise evaluation of `svdRankOne`. -/
@[simp, grind =]
theorem svdRankOne_apply {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) (i j : Fin d) :
    svdRankOne D k i j = D.V i k * D.U j k := rfl

private lemma norm_toLp_col_U {d : ℕ} {D : Matrix.CompactSVD d d d} {M : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsCompactSVD M) (k : Fin d) : ‖WithLp.toLp 2 (fun i ↦ D.U i k)‖ = 1 := by
  have h1 : (fun i ↦ D.U i k) ⬝ᵥ (fun i ↦ D.U i k) = 1 := by simpa using hD.dotProduct_col_U k k
  have hsq : ‖WithLp.toLp 2 (fun i ↦ D.U i k)‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ D.U i k))]

private lemma norm_toLp_col_V {d : ℕ} {D : Matrix.CompactSVD d d d} {M : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsCompactSVD M) (k : Fin d) : ‖WithLp.toLp 2 (fun j ↦ D.V j k)‖ = 1 :=
  norm_toLp_col_U hD.transpose k

private lemma abs_dotProduct_le_toLp {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using h

/-- Cauchy–Schwarz bound `|svdCosTheta D k| ≤ 1` for any compact SVD. -/
theorem abs_svdCosTheta_le_one {d : ℕ} {D : Matrix.CompactSVD d d d} {M : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsCompactSVD M) (k : Fin d) : |svdCosTheta D k| ≤ 1 := by
  rw [svdCosTheta_apply]
  calc |(fun i ↦ D.U i k) ⬝ᵥ (fun j ↦ D.V j k)|
      ≤ ‖WithLp.toLp 2 (fun i ↦ D.U i k)‖ * ‖WithLp.toLp 2 (fun j ↦ D.V j k)‖ :=
        abs_dotProduct_le_toLp _ _
    _ = 1 := by rw [norm_toLp_col_U hD k, norm_toLp_col_V hD k, mul_one]

/-- Spectral norm bound `Matrix.spectralNorm (svdRankOne D k) ≤ 1` for any compact SVD. -/
theorem spectralNorm_svdRankOne_le_one {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (k : Fin d) :
    Matrix.spectralNorm (svdRankOne D k) ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  rw [one_mul]
  let u₁ : Fin d → ℝ := fun i ↦ D.U i k; let v₁ : Fin d → ℝ := fun j ↦ D.V j k
  have hact : (svdRankOne D k).toEuclideanLin x = (u₁ ⬝ᵥ x.ofLp) • WithLp.toLp 2 v₁ := by
    ext i; change ((svdRankOne D k) *ᵥ x.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, svdRankOne_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_smul, u₁, v₁]
    simp_rw [mul_assoc, ← Finset.mul_sum]; ring_nf
  rw [hact, norm_smul, Real.norm_eq_abs, norm_toLp_col_V hD k, mul_one]
  have hcs := abs_dotProduct_le_toLp u₁ x.ofLp
  rwa [norm_toLp_col_U hD k, one_mul] at hcs

/-- Sign-flip well-definedness of `svdCosTheta` for any simple positive singular value. -/
theorem svdCosTheta_eq_of_isCompactSVD {d : ℕ} {D₁ D₂ : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (h₁ : D₁.IsCompactSVD M) (h₂ : D₂.IsCompactSVD M)
    (k : Fin d) (hpos : 0 < D₁.s k) (hs : D₁.s = D₂.s) (hsimple : ∀ j ≠ k, D₁.s j ≠ D₁.s k) :
    svdCosTheta D₁ k = svdCosTheta D₂ k := by
  obtain ⟨ε, hε, hU, hV⟩ := h₁.exists_sign_col_eq_of_simple_pos h₂ k hpos hs hsimple
  rw [svdCosTheta_apply, svdCosTheta_apply, hU, hV, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  rcases hε with rfl | rfl <;> ring

/-- Sign-flip well-definedness of `svdRankOne` for any simple positive singular value. -/
theorem svdRankOne_eq_of_isCompactSVD {d : ℕ} {D₁ D₂ : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (h₁ : D₁.IsCompactSVD M) (h₂ : D₂.IsCompactSVD M)
    (k : Fin d) (hpos : 0 < D₁.s k) (hs : D₁.s = D₂.s) (hsimple : ∀ j ≠ k, D₁.s j ≠ D₁.s k) :
    svdRankOne D₁ k = svdRankOne D₂ k :=
  (h₁.transpose.vecMulVec_col_eq_of_simple_pos h₂.transpose k hpos hs hsimple).symm

private lemma simple_smin_of_isOrderedThinSVD {d : ℕ} (hd : 2 ≤ d)
    {D₁ D₂ : Matrix.CompactSVD d d (min d d)} {M : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : D₁.IsOrderedThinSVD M) (h₂ : D₂.IsOrderedThinSVD M)
    (hgap : D₁.s ⟨d - 1, by omega⟩ < D₁.s ⟨d - 2, by omega⟩) :
    (D₁.castRank (min_self d)).s = (D₂.castRank (min_self d)).s ∧
      ∀ j ≠ (⟨d - 1, by omega⟩ : Fin d),
        (D₁.castRank (min_self d)).s j ≠ (D₁.castRank (min_self d)).s ⟨d - 1, by omega⟩ := by
  refine ⟨funext fun j ↦ by simp [h₁.singularValues_unique h₂], fun j hj ↦ ?_⟩
  have hj_le : Fin.cast (min_self d).symm j ≤ ⟨d - 2, by omega⟩ := by
    rw [Fin.le_def]; dsimp
    have : j.1 ≠ d - 1 := fun h ↦ hj (Fin.ext h)
    have := j.2; omega
  simpa [Matrix.CompactSVD.castRank_s] using (lt_of_lt_of_le hgap (h₁.2 hj_le)).ne'

/-- In an ordered thin SVD, if `0 < s_{d-1} < s_{d-2}`, then `svdCosTheta` at the smallest
singular value is independent of the choice of ordered thin SVD. -/
theorem svdCosTheta_eq_of_isOrderedThinSVD {d : ℕ} (hd : 2 ≤ d)
    {D₁ D₂ : Matrix.CompactSVD d d (min d d)} {M : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : D₁.IsOrderedThinSVD M) (h₂ : D₂.IsOrderedThinSVD M)
    (hpos : 0 < D₁.s ⟨d - 1, by omega⟩)
    (hgap : D₁.s ⟨d - 1, by omega⟩ < D₁.s ⟨d - 2, by omega⟩) :
    svdCosTheta (D₁.castRank (min_self d)) ⟨d - 1, by omega⟩ =
      svdCosTheta (D₂.castRank (min_self d)) ⟨d - 1, by omega⟩ :=
  let ⟨hs, hsimp⟩ := simple_smin_of_isOrderedThinSVD hd h₁ h₂ hgap
  svdCosTheta_eq_of_isCompactSVD (h₁.1.castRank _) (h₂.1.castRank _) ⟨d - 1, by omega⟩
    (by simpa using hpos) hs hsimp

/-- In an ordered thin SVD, if `0 < s_{d-1} < s_{d-2}`, then `svdRankOne` at the smallest
singular value is independent of the choice of ordered thin SVD. -/
theorem svdRankOne_eq_of_isOrderedThinSVD {d : ℕ} (hd : 2 ≤ d)
    {D₁ D₂ : Matrix.CompactSVD d d (min d d)} {M : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : D₁.IsOrderedThinSVD M) (h₂ : D₂.IsOrderedThinSVD M)
    (hpos : 0 < D₁.s ⟨d - 1, by omega⟩)
    (hgap : D₁.s ⟨d - 1, by omega⟩ < D₁.s ⟨d - 2, by omega⟩) :
    svdRankOne (D₁.castRank (min_self d)) ⟨d - 1, by omega⟩ =
      svdRankOne (D₂.castRank (min_self d)) ⟨d - 1, by omega⟩ :=
  let ⟨hs, hsimp⟩ := simple_smin_of_isOrderedThinSVD hd h₁ h₂ hgap
  svdRankOne_eq_of_isCompactSVD (h₁.1.castRank _) (h₂.1.castRank _) ⟨d - 1, by omega⟩
    (by simpa using hpos) hs hsimp

/-- Index equivalence splitting `Fin d` into `{k}` and its complement `{j : Fin d // j ≠ k}`. -/
@[expose] def blockIndexEquiv (d : ℕ) (k : Fin d) : Unit ⊕ {j : Fin d // j ≠ k} ≃ Fin d where
  toFun := Sum.elim (fun _ ↦ k) Subtype.val
  invFun i := if h : i = k then Sum.inl () else Sum.inr ⟨i, h⟩
  left_inv x := by
    rcases x with u | j
    · cases u; simp
    · dsimp; simp [j.2]
  right_inv i := by by_cases h : i = k <;> simp [h]

@[simp]
theorem blockIndexEquiv_inl {d : ℕ} (k : Fin d) (u : Unit) :
    blockIndexEquiv d k (Sum.inl u) = k := rfl

@[simp]
theorem blockIndexEquiv_inr {d : ℕ} (k : Fin d) (j : {j : Fin d // j ≠ k}) :
    blockIndexEquiv d k (Sum.inr j) = j.1 := rfl

private lemma sum_fin_split_compl {d : ℕ} (k : Fin d) (f : Fin d → ℝ) :
    ∑ x : Fin d, f x = f k + ∑ j : {j : Fin d // j ≠ k}, f j.1 := by
  rw [← (blockIndexEquiv d k).sum_comp, Fintype.sum_sum_type, Fintype.sum_unique]; rfl

private lemma spectralNorm_submatrix_equiv_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix β β ℝ) (e : α ≃ β) :
    Matrix.spectralNorm (A.submatrix e e) ≤ Matrix.spectralNorm A := by
  refine (Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg A)).mpr fun x ↦ ?_
  let y : EuclideanSpace ℝ β := WithLp.toLp 2 (x.ofLp ∘ e.symm)
  have hyn : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, y, Function.comp_apply]
    exact (Fintype.sum_equiv e _ _ fun a ↦ by simp).symm
  have hact : ‖(A.submatrix e e).toEuclideanLin x‖ = ‖A.toEuclideanLin y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      refine Fintype.sum_equiv e _ _ fun a ↦ congrArg (· ^ 2) ?_
      change ((A.submatrix e e) *ᵥ x.ofLp) a = (A *ᵥ y.ofLp) (e a)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e _ _ fun a' ↦ by simp [y]
  rw [hact, ← hyn]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm A y

private lemma spectralNorm_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (A : Matrix β β ℝ) (e : α ≃ β) :
    Matrix.spectralNorm (A.submatrix e e) = Matrix.spectralNorm A :=
  le_antisymm (spectralNorm_submatrix_equiv_le A e) <| by
    simpa [Matrix.submatrix_submatrix] using
      spectralNorm_submatrix_equiv_le (A.submatrix e e) e.symm

private lemma sq_toEuclideanLin_le {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq δ]
    (A : Matrix γ δ ℝ) (y : EuclideanSpace ℝ δ) (M : ℝ)
    (hM : Matrix.spectralNorm A ≤ M) : ‖A.toEuclideanLin y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Matrix.norm_toEuclideanLin_le_spectralNorm A y).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) 2

private lemma spectralNorm_fromBlocks_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : Matrix α α ℝ) (Q : Matrix α β ℝ)
    (R : Matrix β α ℝ) (T : Matrix β β ℝ) :
    Matrix.spectralNorm (Matrix.fromBlocks P Q R T) ≤
      max (Matrix.spectralNorm P) (Matrix.spectralNorm T) +
        max (Matrix.spectralNorm Q) (Matrix.spectralNorm R) := by
  have hsplit : Matrix.fromBlocks P Q R T =
      Matrix.fromBlocks P 0 0 T + Matrix.fromBlocks 0 Q R 0 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  rw [hsplit]
  refine (Matrix.spectralNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · let M₁ := max (Matrix.spectralNorm P) (Matrix.spectralNorm T)
    refine (Matrix.spectralNorm_le_iff (le_max_of_le_left (Matrix.spectralNorm_nonneg P))).mpr
      fun x ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left
      (Matrix.spectralNorm_nonneg P)) (norm_nonneg _))).mp ?_
    let x₁ : EuclideanSpace ℝ α := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
    let x₂ : EuclideanSpace ℝ β := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
    have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂]
    have hact : ‖(Matrix.fromBlocks P 0 0 T).toEuclideanLin x‖ ^ 2 =
        ‖P.toEuclideanLin x₁‖ ^ 2 + ‖T.toEuclideanLin x₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
      · change (Matrix.fromBlocks P 0 0 T *ᵥ x.ofLp) (Sum.inl i) = (P *ᵥ x₁.ofLp) i
        rw [Matrix.fromBlocks_mulVec]; simp [x₁]
      · change (Matrix.fromBlocks P 0 0 T *ᵥ x.ofLp) (Sum.inr i) = (T *ᵥ x₂.ofLp) i
        rw [Matrix.fromBlocks_mulVec]; simp [x₂]
    rw [hact, mul_pow, hx, mul_add]
    exact add_le_add (sq_toEuclideanLin_le P x₁ M₁ (le_max_left _ _))
      (sq_toEuclideanLin_le T x₂ M₁ (le_max_right _ _))
  · let M₂ := max (Matrix.spectralNorm Q) (Matrix.spectralNorm R)
    refine (Matrix.spectralNorm_le_iff (le_max_of_le_left (Matrix.spectralNorm_nonneg Q))).mpr
      fun x ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left
      (Matrix.spectralNorm_nonneg Q)) (norm_nonneg _))).mp ?_
    let x₁ : EuclideanSpace ℝ α := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
    let x₂ : EuclideanSpace ℝ β := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
    have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂]
    have hact : ‖(Matrix.fromBlocks 0 Q R 0).toEuclideanLin x‖ ^ 2 =
        ‖Q.toEuclideanLin x₂‖ ^ 2 + ‖R.toEuclideanLin x₁‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
      · change (Matrix.fromBlocks 0 Q R 0 *ᵥ x.ofLp) (Sum.inl i) = (Q *ᵥ x₂.ofLp) i
        rw [Matrix.fromBlocks_mulVec]; simp [x₂]
      · change (Matrix.fromBlocks 0 Q R 0 *ᵥ x.ofLp) (Sum.inr i) = (R *ᵥ x₁.ofLp) i
        rw [Matrix.fromBlocks_mulVec]; simp [x₁]
    rw [hact, mul_pow, hx, mul_add, add_comm]
    exact add_le_add (sq_toEuclideanLin_le R x₁ M₂ (le_max_right _ _))
      (sq_toEuclideanLin_le Q x₂ M₂ (le_max_left _ _))

private lemma spectralNorm_unit_eq_abs (a : ℝ) :
    Matrix.spectralNorm (Matrix.of fun (_ _ : Unit) ↦ a) = |a| := by
  refine le_antisymm ((Matrix.spectralNorm_le_iff (abs_nonneg a)).mpr fun x ↦ ?_) ?_
  · have hn : ‖x‖ = |x.ofLp ()| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
      simp [EuclideanSpace.norm_sq_eq]
    have ha : ‖(Matrix.of fun (_ _ : Unit) ↦ a).toEuclideanLin x‖ = |a| * |x.ofLp ()| :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mp <| by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs, mul_pow]
        change ((Matrix.of (fun (_ _ : Unit) ↦ a) *ᵥ x.ofLp) default) ^ 2 = _
        simp [Matrix.mulVec, dotProduct, mul_pow]
    rw [ha, hn]
  · let x : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ 1)
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.of fun (_ _ : Unit) ↦ a) x
    have ha : ‖(Matrix.of fun (_ _ : Unit) ↦ a).toEuclideanLin x‖ = |a| :=
      (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs]
        change ((Matrix.of (fun (_ _ : Unit) ↦ a) *ᵥ x.ofLp) default) ^ 2 = _
        simp [Matrix.mulVec, dotProduct, x]
    simpa [ha, show ‖x‖ = 1 by simp [PiLp.norm_eq_of_L2, x]] using hle

private lemma spectralNorm_row_le {β : Type*} [Fintype β] [DecidableEq β] (u : β → ℝ) :
    Matrix.spectralNorm (Matrix.of fun (_ : Unit) j ↦ u j) ≤ ‖WithLp.toLp 2 u‖ := by
  refine (Matrix.spectralNorm_le_iff (norm_nonneg _)).mpr fun x ↦ ?_
  have ha : ‖(Matrix.of fun (_ : Unit) j ↦ u j).toEuclideanLin x‖ = |u ⬝ᵥ x.ofLp| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Real.norm_eq_abs, sq_abs]
      change ((Matrix.of (fun (_ : Unit) j ↦ u j) *ᵥ x.ofLp) default) ^ 2 = _
      simp [Matrix.mulVec, dotProduct]
  rw [ha]; exact abs_dotProduct_le_toLp u x.ofLp

private lemma spectralNorm_col_le {α : Type*} [Fintype α] (w : α → ℝ) :
    Matrix.spectralNorm (Matrix.of fun i (_ : Unit) ↦ w i) ≤ ‖WithLp.toLp 2 w‖ := by
  classical
  rw [← Matrix.spectralNorm_transpose]
  exact spectralNorm_row_le w

private lemma orthogonal_of_compactSVD {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) :
    D.Uᵀ * D.U = 1 ∧ D.U * D.Uᵀ = 1 ∧ D.Vᵀ * D.V = 1 ∧ D.V * D.Vᵀ = 1 := by
  have hUtU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hVtV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  exact ⟨hUtU, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp
    ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr hUtU), hVtV,
    (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr hVtV)⟩

private lemma dotProduct_orthogonal_left {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtU : Uᵀ * U = 1) (y : Fin d → ℝ) : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]

private lemma spectralNorm_mul_orth {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.spectralNorm (D.V * A * D.Uᵀ) = Matrix.spectralNorm A := by
  rw [Matrix.IsOrthonormalCols.spectralNorm_mul_transpose_right hD.1,
    Matrix.IsOrthonormalCols.spectralNorm_mul_left hD.2.1]

private lemma svdRankOne_eq_mul_single {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    svdRankOne D k = D.V * Matrix.single k k (1 : ℝ) * D.Uᵀ := by
  ext i j
  rw [svdRankOne_apply, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.single]
    · intro b _ hb; simp [Matrix.single, hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    have hz : (Matrix.single k k (1 : ℝ) * D.Uᵀ) a j = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, ha.symm]
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma inv_conj_block {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (lam : ℝ) :
    let W := D.Uᵀ * (M + lam • 1) * D.V
    W = Matrix.diagonal D.s + lam • (D.Uᵀ * D.V) ∧
      (IsUnit (M + lam • 1) ↔ IsUnit W) ∧
      (IsUnit W → (M + lam • 1)⁻¹ = D.V * W⁻¹ * D.Uᵀ) := by
  obtain ⟨hUtU, hUU, hVtV, hVV⟩ := orthogonal_of_compactSVD hD
  have hM : M = D.U * Matrix.diagonal D.s * D.Vᵀ := hD.2.2.2.trans D.eval_def
  let W := D.Uᵀ * (M + lam • 1) * D.V
  have hW : W = Matrix.diagonal D.s + lam • (D.Uᵀ * D.V) := by
    dsimp only [W]; rw [hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    have h1 : D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) * D.V = Matrix.diagonal D.s := by
      calc D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * Matrix.diagonal D.s * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal D.s := by rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
  have hconj : M + lam • 1 = D.U * W * D.Vᵀ := by
    calc M + lam • 1 = (D.U * D.Uᵀ) * (M + lam • 1) * (D.V * D.Vᵀ) := by
          rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      _ = D.U * W * D.Vᵀ := by simp only [W, Matrix.mul_assoc]
  have hU_u : IsUnit D.U :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hUU)
  have hV_u : IsUnit D.V :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hVV)
  have hUt_u : IsUnit D.Uᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hUtU)
  have hVt_u : IsUnit D.Vᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hVtV)
  refine ⟨hW, ⟨fun h ↦ (hUt_u.mul h).mul hV_u, fun h ↦ by rw [hconj]; exact (hU_u.mul h).mul hVt_u⟩,
    fun _ ↦ ?_⟩
  conv_lhs => rw [hconj]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hVtV,
    Matrix.inv_eq_right_inv hUU, Matrix.mul_assoc]

private lemma spectralNorm_submatrix_compl_le {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (k₁ : Fin d) :
    Matrix.spectralNorm (((D.Uᵀ * D.V).submatrix (Subtype.val : {i : Fin d // i ≠ k₁} → Fin d)
      Subtype.val : Matrix {i : Fin d // i ≠ k₁} {j : Fin d // j ≠ k₁} ℝ)) ≤ 1 := by
  let C := D.Uᵀ * D.V
  let C₂₂ : Matrix {i : Fin d // i ≠ k₁} {j : Fin d // j ≠ k₁} ℝ :=
    C.submatrix Subtype.val Subtype.val
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun y ↦ ?_
  rw [one_mul]
  let y_ext : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ if h : i = k₁ then 0 else y.ofLp ⟨i, h⟩)
  have hy_norm : ‖y_ext‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_split_compl k₁]
    have hk : y_ext.ofLp k₁ = 0 := by simp [y_ext]
    have hj (j : {i : Fin d // i ≠ k₁}) : y_ext.ofLp j.1 = y.ofLp j := by simp [y_ext, j.2]
    simp [hk, hj]
  have hCy_le : ‖C₂₂.toEuclideanLin y‖ ≤ ‖C.toEuclideanLin y_ext‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [sum_fin_split_compl k₁]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_add_of_nonneg_left (sq_nonneg _))
      have heq : (C₂₂.toEuclideanLin y).ofLp i = (C.toEuclideanLin y_ext).ofLp i.1 := by
        change (C₂₂ *ᵥ y.ofLp) i = (C *ᵥ y_ext.ofLp) i.1
        simp only [Matrix.mulVec, dotProduct, C₂₂, Matrix.submatrix_apply]
        rw [sum_fin_split_compl k₁]
        have hk : y_ext.ofLp k₁ = 0 := by simp [y_ext]
        have hj (j : {i : Fin d // i ≠ k₁}) : y_ext.ofLp j.1 = y.ofLp j := by simp [y_ext, j.2]
        simp [hk, hj]
      rw [heq]
  have hC_orth : Matrix.spectralNorm C ≤ 1 := by
    rw [show C = D.Uᵀ * D.V from rfl]
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _)
      (Matrix.IsOrthonormalCols.spectralNorm_le_one hD.1)).trans
      (Matrix.IsOrthonormalCols.spectralNorm_le_one hD.2.1)
  exact hCy_le.trans ((Matrix.norm_toEuclideanLin_le_spectralNorm C y_ext).trans
    (by rw [hy_norm]; exact mul_le_of_le_one_left (norm_nonneg _) hC_orth))

/-- Complementary `(d - 1) × (d - 1)` Schur block
`D₂₂ = diag(s_j)_{j ≠ k} + λ (Uᵀ V)_{≠k, ≠k}`. -/
noncomputable def svdComplBlock {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) (lam : ℝ) :
    Matrix {i : Fin d // i ≠ k} {j : Fin d // j ≠ k} ℝ :=
  Matrix.diagonal (fun j ↦ D.s j.1) +
    lam • (D.Uᵀ * D.V).submatrix (Subtype.val : {i : Fin d // i ≠ k} → Fin d) Subtype.val

/-- Definitional expansion of `svdComplBlock`. -/
theorem svdComplBlock_def {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) (lam : ℝ) :
    svdComplBlock D k lam = Matrix.diagonal (fun j ↦ D.s j.1) +
      lam • (D.Uᵀ * D.V).submatrix (Subtype.val : {i : Fin d // i ≠ k} → Fin d) Subtype.val := by
  rfl

/-- Off-diagonal coupling row vector `(Uᵀ V)_{k, j ≠ k}`. -/
noncomputable def svdCouplingRow {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    {j : Fin d // j ≠ k} → ℝ :=
  fun j ↦ (D.Uᵀ * D.V) k j.1

/-- Definitional expansion of `svdCouplingRow`. -/
theorem svdCouplingRow_def {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    svdCouplingRow D k = fun j ↦ (D.Uᵀ * D.V) k j.1 := by rfl

/-- Off-diagonal coupling column vector `(Uᵀ V)_{i ≠ k, k}`. -/
noncomputable def svdCouplingCol {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    {i : Fin d // i ≠ k} → ℝ :=
  fun i ↦ (D.Uᵀ * D.V) i.1 k

/-- Definitional expansion of `svdCouplingCol`. -/
theorem svdCouplingCol_def {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) :
    svdCouplingCol D k = fun i ↦ (D.Uᵀ * D.V) i.1 k := by rfl

/-- Scalar Schur complement `(s_k + λ cosθ_k) - λ² c₁₂ ⬝ᵥ D₂₂⁻¹ c₂₁`. -/
noncomputable def svdSchurVal {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) (lam : ℝ) : ℝ :=
  (D.s k + lam * svdCosTheta D k) -
    lam ^ 2 * (svdCouplingRow D k ⬝ᵥ ((svdComplBlock D k lam)⁻¹ *ᵥ svdCouplingCol D k))

/-- Definitional expansion of `svdSchurVal`. -/
theorem svdSchurVal_def {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) (lam : ℝ) :
    svdSchurVal D k lam = (D.s k + lam * svdCosTheta D k) -
      lam ^ 2 * (svdCouplingRow D k ⬝ᵥ ((svdComplBlock D k lam)⁻¹ *ᵥ svdCouplingCol D k)) := by
  rfl

/-- Schur-complement `2 × 2` block representation of the resolvent remainder. -/
noncomputable def svdResolventBlocks {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d)
    (lam : ℝ) : Matrix (Unit ⊕ {j : Fin d // j ≠ k}) (Unit ⊕ {j : Fin d // j ≠ k}) ℝ :=
  let s := D.s k
  let cosθ := svdCosTheta D k
  let schurVal := svdSchurVal D k lam
  let D₂₂ := svdComplBlock D k lam
  let row12 : Matrix Unit {j : Fin d // j ≠ k} ℝ := Matrix.of fun _ j ↦ svdCouplingRow D k j
  let col21 : Matrix {i : Fin d // i ≠ k} Unit ℝ := Matrix.of fun i _ ↦ svdCouplingCol D k i
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ schurVal⁻¹ - (s + lam * cosθ)⁻¹)
    (-((schurVal⁻¹ * lam) • (row12 * D₂₂⁻¹)))
    (-((schurVal⁻¹ * lam) • (D₂₂⁻¹ * col21)))
    (D₂₂⁻¹ + (schurVal⁻¹ * lam ^ 2) • ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹)))

/-- Definitional expansion of `svdResolventBlocks`. -/
theorem svdResolventBlocks_def {d : ℕ} (D : Matrix.CompactSVD d d d) (k : Fin d) (lam : ℝ) :
    svdResolventBlocks D k lam =
      let s := D.s k
      let cosθ := svdCosTheta D k
      let schurVal := svdSchurVal D k lam
      let D₂₂ := svdComplBlock D k lam
      let row12 : Matrix Unit {j : Fin d // j ≠ k} ℝ :=
        Matrix.of fun _ j ↦ svdCouplingRow D k j
      let col21 : Matrix {i : Fin d // i ≠ k} Unit ℝ :=
        Matrix.of fun i _ ↦ svdCouplingCol D k i
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ schurVal⁻¹ - (s + lam * cosθ)⁻¹)
        (-((schurVal⁻¹ * lam) • (row12 * D₂₂⁻¹)))
        (-((schurVal⁻¹ * lam) • (D₂₂⁻¹ * col21)))
        (D₂₂⁻¹ + (schurVal⁻¹ * lam ^ 2) • ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹))) := by
  rfl

/-- **Block-orthogonal Schur-complement reduction** (Appendix C.4): conjugating
`M + λ I` by the SVD orthogonal factors `(D.U, D.V)` and partitioning `{k₁} ⊕ {j ≠ k₁}`
gives a `2 × 2` block matrix whose `(2,2)` block `D₂₂` is invertible for `0 ≤ λ < s₂` with
`‖D₂₂⁻¹‖ ≤ (s₂ - λ)⁻¹`, and expresses the resolvent error blockwise via the Schur complement. -/
theorem schur_resolvent_block_eq {d : ℕ} (hd : 2 ≤ d) {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (hanti : Antitone D.s)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_s2 : lam < D.s ⟨d - 2, by omega⟩) :
    let k₁ : Fin d := ⟨d - 1, by omega⟩
    let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩; let cosθ := svdCosTheta D k₁
    let e := blockIndexEquiv d k₁
    let c₁₂ := svdCouplingRow D k₁; let c₂₁ := svdCouplingCol D k₁
    let D₂₂ := svdComplBlock D k₁ lam; let schurVal := svdSchurVal D k₁ lam
    let A₀ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ s + lam * cosθ
    let B₀ : Matrix Unit {j : Fin d // j ≠ k₁} ℝ := Matrix.of fun _ j ↦ lam * c₁₂ j
    let C₀ : Matrix {i : Fin d // i ≠ k₁} Unit ℝ := Matrix.of fun i _ ↦ lam * c₂₁ i
    (D.Uᵀ * (M + lam • 1) * D.V).submatrix e e = Matrix.fromBlocks A₀ B₀ C₀ D₂₂ ∧
      ‖WithLp.toLp 2 c₁₂‖ ^ 2 + cosθ ^ 2 = 1 ∧ ‖WithLp.toLp 2 c₂₁‖ ^ 2 + cosθ ^ 2 = 1 ∧
      IsUnit D₂₂ ∧ Matrix.spectralNorm D₂₂⁻¹ ≤ (s₂ - lam)⁻¹ ∧
      (IsUnit (M + lam • 1) ↔ schurVal ≠ 0) ∧
      (schurVal ≠ 0 → s + lam * cosθ ≠ 0 →
        ((D.Uᵀ * (M + lam • 1) * D.V)⁻¹ -
          (s + lam * cosθ)⁻¹ • Matrix.single k₁ k₁ (1 : ℝ)).submatrix e e =
            svdResolventBlocks D k₁ lam ∧
        Matrix.spectralNorm ((M + lam • 1)⁻¹ - (s + lam * cosθ)⁻¹ • svdRankOne D k₁) =
          Matrix.spectralNorm (svdResolventBlocks D k₁ lam)) := by
  dsimp only
  let k₁ : Fin d := ⟨d - 1, by omega⟩
  let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩; let cosθ := svdCosTheta D k₁
  let C := D.Uᵀ * D.V; let e := blockIndexEquiv d k₁
  let c₁₂ := svdCouplingRow D k₁
  let c₂₁ := svdCouplingCol D k₁
  let D₂₂ := svdComplBlock D k₁ lam
  let A₀ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ s + lam * cosθ
  let B₀ : Matrix Unit {j : Fin d // j ≠ k₁} ℝ := Matrix.of fun _ j ↦ lam * c₁₂ j
  let C₀ : Matrix {i : Fin d // i ≠ k₁} Unit ℝ := Matrix.of fun i _ ↦ lam * c₂₁ i
  let schurVal := svdSchurVal D k₁ lam
  obtain ⟨hW_eq, hunit_iff, hinv_eq⟩ := inv_conj_block hD lam
  let W := D.Uᵀ * (M + lam • 1) * D.V
  have hCk₁ : (D.Uᵀ * D.V) k₁ k₁ = cosθ := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, svdCosTheta_apply, dotProduct, cosθ]
  have hblock : W.submatrix e e = Matrix.fromBlocks A₀ B₀ C₀ D₂₂ := by
    ext i j; rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [W, hW_eq, e, A₀, hCk₁, s]
    · simp [W, hW_eq, e, B₀, c₁₂, svdCouplingRow_def, j.2.symm]
    · simp [W, hW_eq, e, C₀, c₂₁, svdCouplingCol_def, i.2]
    · simp [W, hW_eq, e, D₂₂, svdComplBlock_def, Matrix.diagonal_apply,
        Subtype.val_injective.eq_iff]
  obtain ⟨hUtU, hUU, hVtV, hVV⟩ := orthogonal_of_compactSVD hD
  have hCCt : C * Cᵀ = 1 := by
    calc C * Cᵀ = D.Uᵀ * (D.V * D.Vᵀ) * D.U := by
          simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.mul_one, hUtU]
  have hCtC : Cᵀ * C = 1 := by
    calc Cᵀ * C = D.Vᵀ * (D.U * D.Uᵀ) * D.V := by
          simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hVtV]
  have hc₁₂_sq : ‖WithLp.toLp 2 c₁₂‖ ^ 2 + cosθ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hCCt k₁) k₁
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h1
    have hsp := sum_fin_split_compl k₁ (fun x : Fin d ↦ C k₁ x ^ 2)
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, c₁₂, svdCouplingRow_def]
    change ∑ x : {x : Fin d // x ≠ k₁}, C k₁ x.1 ^ 2 + cosθ ^ 2 = 1
    rw [show C k₁ k₁ = cosθ from hCk₁] at hsp
    linarith [h1, hsp]
  have hc₂₁_sq : ‖WithLp.toLp 2 c₂₁‖ ^ 2 + cosθ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hCtC k₁) k₁
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h1
    have hsp := sum_fin_split_compl k₁ (fun x : Fin d ↦ C x k₁ ^ 2)
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, c₂₁, svdCouplingCol_def]
    change ∑ x : {x : Fin d // x ≠ k₁}, C x.1 k₁ ^ 2 + cosθ ^ 2 = 1
    rw [show C k₁ k₁ = cosθ from hCk₁] at hsp
    linarith [h1, hsp]
  have hs₂_pos : 0 < s₂ := lt_of_le_of_lt hlam_nn hlam_s2
  let S₂ := Matrix.diagonal (fun j : {j : Fin d // j ≠ k₁} ↦ D.s j.1)
  let C₂₂ : Matrix {i : Fin d // i ≠ k₁} {j : Fin d // j ≠ k₁} ℝ :=
    C.submatrix Subtype.val Subtype.val
  have hC₂₂_norm := spectralNorm_submatrix_compl_le hD k₁
  have hD₂₂_lb : ∀ y : EuclideanSpace ℝ {j : Fin d // j ≠ k₁},
      (s₂ - lam) * ‖y‖ ≤ ‖D₂₂.toEuclideanLin y‖ := by
    intro y
    have hS2_lb : s₂ * ‖y‖ ≤ ‖S₂.toEuclideanLin y‖ :=
      (sq_le_sq₀ (mul_nonneg hs₂_pos.le (norm_nonneg _)) (norm_nonneg _)).mp <| by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_le : j.1 ≤ ⟨d - 2, by omega⟩ := by
          rw [Fin.le_def]; dsimp
          have : j.1.1 ≠ d - 1 := fun h ↦ j.2 (Fin.ext h)
          have := j.1.2; omega
        have hent : (S₂.toEuclideanLin y).ofLp j = D.s j.1 * y.ofLp j := by
          change (S₂ *ᵥ y.ofLp) j = _; simp [S₂, Matrix.mulVec_diagonal]
        rw [hent, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₂_pos.le (hanti hj_le) 2) (sq_nonneg _)
    have hlamC : ‖(lam • C₂₂).toEuclideanLin y‖ ≤ lam * ‖y‖ := by
      have heq : (lam • C₂₂).toEuclideanLin y = lam • C₂₂.toEuclideanLin y := by
        ext i; change ((lam • C₂₂) *ᵥ y.ofLp) i = _; simp [Matrix.smul_mulVec]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_nn]
      exact (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm C₂₂ y)
        hlam_nn).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
        hC₂₂_norm) hlam_nn)
    have hadd : D₂₂.toEuclideanLin y = S₂.toEuclideanLin y + (lam • C₂₂).toEuclideanLin y := by
      ext i; change (D₂₂ *ᵥ y.ofLp) i = _
      simp [D₂₂, svdComplBlock_def, S₂, C₂₂, C, Matrix.add_mulVec, Matrix.smul_mulVec]
    have htri := norm_add_le (D₂₂.toEuclideanLin y) (-(lam • C₂₂).toEuclideanLin y)
    rw [hadd, add_neg_cancel_right, ← hadd, norm_neg] at htri; linarith
  have hD₂₂_unit : IsUnit D₂₂ := Matrix.mulVec_injective_iff_isUnit.mp <|
    (injective_iff_map_eq_zero (Matrix.mulVecLin D₂₂)).mpr fun y hy ↦ by
      have h0 := hD₂₂_lb (WithLp.toLp 2 y)
      have hy0 : D₂₂.toEuclideanLin (WithLp.toLp 2 y) = 0 := by
        ext i; change (D₂₂ *ᵥ y) i = 0; exact congrFun hy i
      rw [hy0, norm_zero] at h0
      have hlp : WithLp.toLp 2 y = 0 := norm_eq_zero.mp (by
        nlinarith [norm_nonneg (WithLp.toLp 2 y), sub_pos.mpr hlam_s2])
      ext i; exact congrFun (congrArg WithLp.ofLp hlp) i
  have hD₂₂_inv_norm : Matrix.spectralNorm D₂₂⁻¹ ≤ (s₂ - lam)⁻¹ := by
    have hs₂lam : 0 < s₂ - lam := sub_pos.mpr hlam_s2
    refine (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hs₂lam.le)).mpr fun z ↦ ?_
    have hDy : D₂₂.toEuclideanLin (D₂₂⁻¹.toEuclideanLin z) = z := by
      ext i; change (D₂₂ *ᵥ (D₂₂⁻¹ *ᵥ z.ofLp)) i = z.ofLp i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (D₂₂.isUnit_iff_isUnit_det.mp hD₂₂_unit),
        Matrix.one_mulVec]
    have hlb := hD₂₂_lb (D₂₂⁻¹.toEuclideanLin z)
    rw [hDy] at hlb; exact (le_inv_mul_iff₀ hs₂lam).mpr hlb
  have hschur_fact : A₀ - B₀ * D₂₂⁻¹ * C₀ = Matrix.of (fun _ _ : Unit ↦ schurVal) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.sub_apply, A₀, Matrix.of_apply, Matrix.mul_assoc, Matrix.mul_apply, B₀, C₀,
      dotProduct, Matrix.mulVec, Finset.mul_sum, schurVal, svdSchurVal_def, c₁₂, c₂₁, D₂₂, s,
      cosθ]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hD₂₂_mul := Matrix.mul_nonsing_inv D₂₂ (D₂₂.isUnit_iff_isUnit_det.mp hD₂₂_unit)
  have hD₂₂_mul' := Matrix.nonsing_inv_mul D₂₂ (D₂₂.isUnit_iff_isUnit_det.mp hD₂₂_unit)
  have hW_schur_unit : IsUnit (W.submatrix e e) ↔ schurVal ≠ 0 := by
    rw [hblock]
    have hfact : Matrix.fromBlocks A₀ B₀ C₀ D₂₂ = Matrix.fromBlocks 1 (B₀ * D₂₂⁻¹) 0 1 *
        Matrix.fromBlocks (A₀ - B₀ * D₂₂⁻¹ * C₀) 0 0 D₂₂ *
          Matrix.fromBlocks 1 0 (D₂₂⁻¹ * C₀) 1 := by
      simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, zero_add]
      have hB : B₀ * D₂₂⁻¹ * D₂₂ = B₀ := by rw [Matrix.mul_assoc, hD₂₂_mul', Matrix.mul_one]
      have hC : D₂₂ * (D₂₂⁻¹ * C₀) = C₀ := by rw [← Matrix.mul_assoc, hD₂₂_mul, Matrix.one_mul]
      rw [hB, hC, ← Matrix.mul_assoc B₀ D₂₂⁻¹ C₀, sub_add_cancel]
    have hdet : (Matrix.fromBlocks A₀ B₀ C₀ D₂₂).det = schurVal * D₂₂.det := by
      rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
        one_mul, one_mul, mul_one, hschur_fact, Matrix.det_unique]; rfl
    have hD₂₂_det : D₂₂.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hD₂₂_unit)
    rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hD₂₂_det⟩⟩
  have hM_iff : IsUnit (M + lam • 1) ↔ schurVal ≠ 0 :=
    hunit_iff.trans ((Matrix.isUnit_submatrix_equiv e e).symm.trans hW_schur_unit)
  refine ⟨hblock, hc₁₂_sq, hc₂₁_sq, hD₂₂_unit, hD₂₂_inv_norm, hM_iff, ?_⟩
  intro hsch _
  let row12 : Matrix Unit {j : Fin d // j ≠ k₁} ℝ := Matrix.of fun _ j ↦ c₁₂ j
  let col21 : Matrix {i : Fin d // i ≠ k₁} Unit ℝ := Matrix.of fun i _ ↦ c₂₁ i
  let P₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ schurVal⁻¹ - (s + lam * cosθ)⁻¹
  let P₁₂ : Matrix Unit {j : Fin d // j ≠ k₁} ℝ := -((schurVal⁻¹ * lam) • (row12 * D₂₂⁻¹))
  let P₂₁ : Matrix {i : Fin d // i ≠ k₁} Unit ℝ := -((schurVal⁻¹ * lam) • (D₂₂⁻¹ * col21))
  let P₂₂ : Matrix {i : Fin d // i ≠ k₁} {j : Fin d // j ≠ k₁} ℝ :=
    D₂₂⁻¹ + (schurVal⁻¹ * lam ^ 2) • ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹))
  let Sinv : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ schurVal⁻¹
  have hA_mul : (A₀ - B₀ * D₂₂⁻¹ * C₀) * Sinv = 1 := by
    rw [hschur_fact]; ext ⟨⟩ ⟨⟩; simp only [Sinv, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.of_apply, Matrix.one_apply_eq]; exact mul_inv_cancel₀ hsch
  let invBlk : Matrix (Unit ⊕ {j : Fin d // j ≠ k₁}) (Unit ⊕ {j : Fin d // j ≠ k₁}) ℝ :=
    Matrix.fromBlocks Sinv (-(Sinv * B₀ * D₂₂⁻¹)) (-(D₂₂⁻¹ * C₀ * Sinv))
      (D₂₂⁻¹ + D₂₂⁻¹ * C₀ * Sinv * B₀ * D₂₂⁻¹)
  have hW_inv_sub : (W.submatrix e e)⁻¹ = invBlk := by
    rw [hblock]; refine Matrix.inv_eq_right_inv ?_
    simp only [invBlk, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.mul_add,
      Matrix.mul_assoc, hD₂₂_mul]
    have h11 : A₀ * Sinv + -(B₀ * (D₂₂⁻¹ * (C₀ * Sinv))) = 1 := by
      rw [← Matrix.mul_assoc (D₂₂⁻¹), ← Matrix.mul_assoc B₀ (D₂₂⁻¹ * C₀) Sinv,
        ← Matrix.mul_assoc B₀ D₂₂⁻¹ C₀, ← sub_eq_add_neg, ← Matrix.sub_mul, hA_mul]
    have h12 : -(A₀ * (Sinv * (B₀ * D₂₂⁻¹))) +
        (B₀ * D₂₂⁻¹ + B₀ * (D₂₂⁻¹ * (C₀ * (Sinv * (B₀ * D₂₂⁻¹))))) = 0 := by
      have hr : -(A₀ * (Sinv * (B₀ * D₂₂⁻¹))) + B₀ * (D₂₂⁻¹ * (C₀ * (Sinv * (B₀ * D₂₂⁻¹)))) =
          -(A₀ - B₀ * D₂₂⁻¹ * C₀) * (Sinv * (B₀ * D₂₂⁻¹)) := by
        simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]; abel
      rw [add_left_comm, hr, Matrix.neg_mul, ← Matrix.mul_assoc _ Sinv, hA_mul, Matrix.one_mul,
        add_neg_cancel]
    have h21 : C₀ * Sinv + -(D₂₂ * (D₂₂⁻¹ * (C₀ * Sinv))) = 0 := by
      rw [← Matrix.mul_assoc D₂₂ D₂₂⁻¹, hD₂₂_mul, Matrix.one_mul, add_neg_cancel]
    have h22 : -(C₀ * (Sinv * (B₀ * D₂₂⁻¹))) +
        (1 + D₂₂ * (D₂₂⁻¹ * (C₀ * (Sinv * (B₀ * D₂₂⁻¹))))) = 1 := by
      rw [← Matrix.mul_assoc D₂₂ D₂₂⁻¹, hD₂₂_mul, Matrix.one_mul, add_left_comm, neg_add_cancel,
        add_zero]
    ext i j; rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simpa [Matrix.one_apply] using congrFun (congrFun h11 ()) ()
    · simpa using congrFun (congrFun h12 ()) j
    · simpa using congrFun (congrFun h21 i) ()
    · simpa [Matrix.one_apply] using congrFun (congrFun h22 i) j
  have hP11 : P₁₁ = Sinv - Matrix.of fun _ _ : Unit ↦ (s + lam * cosθ)⁻¹ := by
    ext ⟨⟩ ⟨⟩; simp [P₁₁, Sinv]
  have hP12 : P₁₂ = -(Sinv * B₀ * D₂₂⁻¹) := by
    ext ⟨⟩ j; simp only [P₁₂, row12, B₀, Sinv, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP21 : P₂₁ = -(D₂₂⁻¹ * C₀ * Sinv) := by
    ext i ⟨⟩; simp only [P₂₁, col21, C₀, Sinv, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP22 : P₂₂ = D₂₂⁻¹ + D₂₂⁻¹ * C₀ * Sinv * B₀ * D₂₂⁻¹ := by
    ext i j; simp only [P₂₂, row12, col21, B₀, C₀, Sinv, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply]
    congr 1; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hblk_def : svdResolventBlocks D k₁ lam = Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ :=
    svdResolventBlocks_def D k₁ lam
  have hE_blk : (W⁻¹ - (s + lam * cosθ)⁻¹ • Matrix.single k₁ k₁ (1 : ℝ)).submatrix e e =
      svdResolventBlocks D k₁ lam := by
    rw [hblk_def]
    simp only [Matrix.submatrix_sub, Pi.sub_apply]
    rw [← Matrix.inv_submatrix_equiv, hW_inv_sub, hP11, hP12, hP21, hP22]
    have hsymm : e.symm k₁ = Sum.inl () := e.symm_apply_eq.mpr rfl
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> simp [invBlk, hsymm]
  refine ⟨hE_blk, ?_⟩
  rw [hinv_eq (hunit_iff.mp (hM_iff.mpr hsch)), svdRankOne_eq_mul_single D k₁, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub, spectralNorm_mul_orth hD,
    ← spectralNorm_submatrix_equiv _ e, hE_blk]

private lemma resolvent_sub_zero_conj {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (k₁ : Fin d) {lam : ℝ}
    (hMlam : IsUnit (M + lam • 1)) (hM0 : IsUnit M) :
    let s := D.s k₁; let cosθ := svdCosTheta D k₁
    ((M + lam • 1)⁻¹ - (s + lam * cosθ)⁻¹ • svdRankOne D k₁) -
      (M⁻¹ - s⁻¹ • svdRankOne D k₁) =
      D.V * (((D.Uᵀ * (M + lam • 1) * D.V)⁻¹ - (s + lam * cosθ)⁻¹ • Matrix.single k₁ k₁ 1) -
        ((D.Uᵀ * M * D.V)⁻¹ - s⁻¹ • Matrix.single k₁ k₁ 1)) * D.Uᵀ := by
  obtain ⟨_, hUlam, hIlam⟩ := inv_conj_block hD lam
  obtain ⟨_, hU0, hI0⟩ := inv_conj_block hD 0
  have hI0' := hI0 (hU0.mp (by simpa using hM0))
  simp only [zero_smul, add_zero] at hI0'
  rw [hIlam (hUlam.mp hMlam), hI0', svdRankOne_eq_mul_single D k₁]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma spectralNorm_D22_inv_sub {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (k₁ : Fin d) {s₂ lam : ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_s2 : lam < s₂)
    (D₂₂ S₂ : Matrix {i : Fin d // i ≠ k₁} {j : Fin d // j ≠ k₁} ℝ)
    (hsub : D₂₂ - S₂ = lam • (D.Uᵀ * D.V).submatrix Subtype.val Subtype.val)
    (hD22_u : IsUnit D₂₂) (hS2_u : IsUnit S₂)
    (hD22_n : Matrix.spectralNorm D₂₂⁻¹ ≤ (s₂ - lam)⁻¹)
    (hS2_n : Matrix.spectralNorm S₂⁻¹ ≤ s₂⁻¹) :
    Matrix.spectralNorm (D₂₂⁻¹ - S₂⁻¹) ≤ lam / (s₂ * (s₂ - lam)) := by
  have hdiff : D₂₂⁻¹ - S₂⁻¹ =
      -lam • (D₂₂⁻¹ * (D.Uᵀ * D.V).submatrix Subtype.val Subtype.val * S₂⁻¹) := by
    rw [Matrix.inv_sub_inv ⟨fun _ ↦ hS2_u, fun _ ↦ hD22_u⟩, ← neg_sub D₂₂ S₂, hsub, ← neg_smul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hdiff, Matrix.spectralNorm_smul, abs_neg, abs_of_nonneg hlam_nn]
  have h1 := (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul
    ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul hD22_n
      (spectralNorm_submatrix_compl_le hD k₁) (Matrix.spectralNorm_nonneg _)
      (inv_nonneg.mpr (sub_pos.mpr hlam_s2).le)))
    hS2_n (Matrix.spectralNorm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hlam_s2).le) zero_le_one))
  refine (mul_le_mul_of_nonneg_left h1 hlam_nn).trans_eq ?_
  rw [mul_one, mul_comm (s₂ - lam)⁻¹, ← mul_inv, div_eq_mul_inv]

/-- Exact resolvent error bound when `cosθ = -1`: off-diagonal blocks vanish, giving
`‖E_λ‖ ≤ (s₂ - λ)⁻¹` and `‖E_λ - E_0‖ ≤ λ / (s₂ (s₂ - λ))`. -/
theorem resolvent_cosTheta_eq_neg_one {d : ℕ} (hd : 2 ≤ d) {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (hanti : Antitone D.s)
    (hcos : svdCosTheta D ⟨d - 1, by omega⟩ = -1)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_s : lam < D.s ⟨d - 1, by omega⟩) :
    let k₁ : Fin d := ⟨d - 1, by omega⟩
    let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩
    let E : ℝ → Matrix (Fin d) (Fin d) ℝ := fun l ↦
      (M + l • 1)⁻¹ - (s + l * svdCosTheta D k₁)⁻¹ • svdRankOne D k₁
    IsUnit (M + lam • 1) ∧ s + lam * svdCosTheta D k₁ ≠ 0 ∧
      Matrix.spectralNorm (E lam) ≤ (s₂ - lam)⁻¹ ∧
      Matrix.spectralNorm (E lam - E 0) ≤ lam / (s₂ * (s₂ - lam)) := by
  dsimp only
  let k₁ : Fin d := ⟨d - 1, by omega⟩
  let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩
  have hs_le : s ≤ s₂ := hanti (show (⟨d - 2, by omega⟩ : Fin d) ≤ k₁ by
    rw [Fin.le_def]; dsimp [k₁]; omega)
  have hs_pos : 0 < s := lt_of_le_of_lt hlam_nn hlam_s
  have hlam_s2 : lam < s₂ := lt_of_lt_of_le hlam_s hs_le
  obtain ⟨_, hc12, hc21, hD22_u, hD22_n, hiff, hnorm⟩ :=
    schur_resolvent_block_eq hd hD hanti hlam_nn hlam_s2
  have hc12_0 : svdCouplingRow D k₁ = 0 := by
    have hsq0 : ‖WithLp.toLp 2 (svdCouplingRow D k₁)‖ ^ 2 = 0 := by
      rw [hcos] at hc12; linarith
    exact funext fun j ↦
      congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))) j
  have hc21_0 : svdCouplingCol D k₁ = 0 := by
    have hsq0 : ‖WithLp.toLp 2 (svdCouplingCol D k₁)‖ ^ 2 = 0 := by
      rw [hcos] at hc21; linarith
    exact funext fun i ↦
      congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))) i
  have hS0_ne : s + lam * svdCosTheta D k₁ ≠ 0 := by
    rw [show svdCosTheta D k₁ = -1 from hcos]; linarith
  have hS_eq : svdSchurVal D k₁ lam = s + lam * svdCosTheta D k₁ := by
    simp [svdSchurVal_def, hc12_0, hc21_0, s]
  have hS_ne : svdSchurVal D k₁ lam ≠ 0 := by rw [hS_eq]; exact hS0_ne
  obtain ⟨hE_sub_lam, hE_norm_lam⟩ := hnorm hS_ne hS0_ne
  obtain ⟨_, _, _, hS2_u, hS2_n, hiff0, hnorm0⟩ :=
    schur_resolvent_block_eq hd hD hanti le_rfl (lt_of_lt_of_le hs_pos hs_le)
  have hS0_0 : s + 0 * svdCosTheta D k₁ ≠ 0 := by simpa using hs_pos.ne'
  have hS_0 : svdSchurVal D k₁ 0 ≠ 0 := by
    simpa [svdSchurVal_def] using hs_pos.ne'
  obtain ⟨hE_sub_0, _⟩ := hnorm0 hS_0 hS0_0
  let D₂₂ := svdComplBlock D k₁ lam
  let S₂ : Matrix {i : Fin d // i ≠ k₁} {j : Fin d // j ≠ k₁} ℝ :=
    Matrix.diagonal (fun j ↦ D.s j.1)
  have hS₂_eq : svdComplBlock D k₁ 0 = S₂ := by
    ext i j; simp [svdComplBlock_def, S₂]
  have hblk_eq : svdResolventBlocks D k₁ lam =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 D₂₂⁻¹ := by
    rw [svdResolventBlocks_def]
    ext i j; rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [hS_eq, s]
    · simp [hc12_0, Matrix.mul_apply]
    · simp [hc21_0, Matrix.mul_apply]
    · simp [D₂₂, hc21_0, Matrix.mul_apply]
  refine ⟨hiff.mpr hS_ne, hS0_ne, ?_, ?_⟩
  · rw [hE_norm_lam, hblk_eq]
    refine (spectralNorm_fromBlocks_le _ _ _ _).trans ?_
    simpa [Matrix.spectralNorm_zero, max_eq_right (Matrix.spectralNorm_nonneg _)] using hD22_n
  · have hdiff_norm : Matrix.spectralNorm (D₂₂⁻¹ - S₂⁻¹) ≤ lam / (s₂ * (s₂ - lam)) :=
      spectralNorm_D22_inv_sub hD k₁ hlam_nn hlam_s2 D₂₂ S₂
        (by simp [D₂₂, svdComplBlock_def, S₂]) hD22_u (hS₂_eq ▸ hS2_u) hD22_n
        (by rw [← hS₂_eq]; simpa [sub_zero] using hS2_n)
    have hblk0_eq : svdResolventBlocks D k₁ 0 =
        Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 S₂⁻¹ := by
      rw [svdResolventBlocks_def, hS₂_eq]
      have hS0_val : svdSchurVal D k₁ 0 = s := by simp [svdSchurVal_def, s]
      ext i j; rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> simp [hS0_val, s]
    simp only [zero_smul, add_zero, zero_mul] at hE_sub_0 ⊢
    rw [resolvent_sub_zero_conj hD k₁ (hiff.mpr hS_ne) (by simpa using hiff0.mpr hS_0),
      spectralNorm_mul_orth hD, ← spectralNorm_submatrix_equiv _ (blockIndexEquiv d k₁)]
    have hsplit_sub : ∀ (X Y : Matrix (Fin d) (Fin d) ℝ),
        (X - Y).submatrix (blockIndexEquiv d k₁) (blockIndexEquiv d k₁) =
          X.submatrix (blockIndexEquiv d k₁) (blockIndexEquiv d k₁) -
            Y.submatrix (blockIndexEquiv d k₁) (blockIndexEquiv d k₁) :=
      fun _ _ ↦ rfl
    rw [hsplit_sub, hE_sub_lam, hE_sub_0, hblk_eq, hblk0_eq]
    have hsub_blk : Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 D₂₂⁻¹ -
        Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 S₂⁻¹ =
        Matrix.fromBlocks 0 0 0 (D₂₂⁻¹ - S₂⁻¹) := by
      ext i j; rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> simp
    rw [hsub_blk]; refine (spectralNorm_fromBlocks_le _ _ _ _).trans ?_
    simpa [Matrix.spectralNorm_zero, max_eq_right (Matrix.spectralNorm_nonneg _)] using hdiff_norm

/-- **Uniform small-`s` Schur bound** (Lemma 5.2, Appendix C.4):
when `0 ≤ cosθ`, `0 ≤ λ < s`, and `2 λ² ≤ s (s₂ - λ)` (in particular whenever `s ≤ s₂ / 3`),
`‖E_λ‖ ≤ 8 / (s₂ - λ)` (hence `≤ 10 / (s₂ - λ)`) and `‖E_λ - E_0‖ ≤ 9 λ / (s (s₂ - λ))`. -/
theorem resolvent_schur_bound_uniform {d : ℕ} (hd : 2 ≤ d) {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (hanti : Antitone D.s)
    (hcos_nn : 0 ≤ svdCosTheta D ⟨d - 1, by omega⟩)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_s : lam < D.s ⟨d - 1, by omega⟩)
    (hquad : 2 * lam ^ 2 ≤ D.s ⟨d - 1, by omega⟩ * (D.s ⟨d - 2, by omega⟩ - lam)) :
    let k₁ : Fin d := ⟨d - 1, by omega⟩
    let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩; let cosθ := svdCosTheta D k₁
    let E : ℝ → Matrix (Fin d) (Fin d) ℝ := fun l ↦
      (M + l • 1)⁻¹ - (s + l * cosθ)⁻¹ • svdRankOne D k₁
    IsUnit (M + lam • 1) ∧ s + lam * cosθ ≠ 0 ∧
      Matrix.spectralNorm (E lam) ≤ 8 / (s₂ - lam) ∧
      Matrix.spectralNorm (E lam) ≤ 10 / (s₂ - lam) ∧
      Matrix.spectralNorm (E lam - E 0) ≤ 9 * lam / (s * (s₂ - lam)) := by
  dsimp only
  let k₁ : Fin d := ⟨d - 1, by omega⟩
  let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩; let cosθ := svdCosTheta D k₁
  have hs_le : s ≤ s₂ := hanti (show (⟨d - 2, by omega⟩ : Fin d) ≤ k₁ by
    rw [Fin.le_def]; dsimp [k₁]; omega)
  have hs_pos : 0 < s := lt_of_le_of_lt hlam_nn hlam_s
  have hlam_s2 : lam < s₂ := lt_of_lt_of_le hlam_s hs_le
  have hs2_lam_pos : 0 < s₂ - lam := sub_pos.mpr hlam_s2
  have hs2_pos : 0 < s₂ := lt_of_le_of_lt hlam_nn hlam_s2
  have hS0_ge : s ≤ s + lam * cosθ := le_add_of_nonneg_right (mul_nonneg hlam_nn hcos_nn)
  have hS0_pos : 0 < s + lam * cosθ := lt_of_lt_of_le hs_pos hS0_ge
  obtain ⟨_, hc12_sq, hc21_sq, hD22_u, hD22_n, hiff, hnorm⟩ :=
    schur_resolvent_block_eq hd hD hanti hlam_nn hlam_s2
  let c₁₂ := svdCouplingRow D k₁
  let c₂₁ := svdCouplingCol D k₁
  let row12 : Matrix Unit {j : Fin d // j ≠ k₁} ℝ := Matrix.of fun _ j ↦ c₁₂ j
  let col21 : Matrix {i : Fin d // i ≠ k₁} Unit ℝ := Matrix.of fun i _ ↦ c₂₁ i
  let D₂₂ := svdComplBlock D k₁ lam
  have hc12_n : ‖WithLp.toLp 2 c₁₂‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow]; linarith [sq_nonneg cosθ]
  have hc21_n : ‖WithLp.toLp 2 c₂₁‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow]; linarith [sq_nonneg cosθ]
  let δ := lam ^ 2 * (c₁₂ ⬝ᵥ (D₂₂⁻¹ *ᵥ c₂₁))
  have hδ_abs : |δ| ≤ lam ^ 2 / (s₂ - lam) := by
    have hmv : ‖WithLp.toLp 2 (D₂₂⁻¹ *ᵥ c₂₁)‖ ≤ (s₂ - lam)⁻¹ * 1 :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm D₂₂⁻¹ (WithLp.toLp 2 c₂₁)).trans
        (mul_le_mul hD22_n hc21_n (norm_nonneg _) (inv_nonneg.mpr hs2_lam_pos.le))
    have hdot : |c₁₂ ⬝ᵥ (D₂₂⁻¹ *ᵥ c₂₁)| ≤ (s₂ - lam)⁻¹ :=
      (abs_dotProduct_le_toLp c₁₂ _).trans ((mul_le_mul_of_nonneg_left hmv (norm_nonneg _)).trans
        (by rw [mul_one]; exact mul_le_of_le_one_left (inv_nonneg.mpr hs2_lam_pos.le) hc12_n))
    rw [show δ = lam ^ 2 * (c₁₂ ⬝ᵥ (D₂₂⁻¹ *ᵥ c₂₁)) from rfl, abs_mul, abs_of_nonneg (sq_nonneg lam)]
    exact (mul_le_mul_of_nonneg_left hdot (sq_nonneg lam)).trans_eq (div_eq_mul_inv _ _).symm
  have hδ_le_half : |δ| ≤ s / 2 := hδ_abs.trans ((div_le_iff₀ hs2_lam_pos).mpr (by nlinarith))
  let S := svdSchurVal D k₁ lam
  have hS_def : S = (s + lam * cosθ) - δ := svdSchurVal_def D k₁ lam
  have hS_ge : (s + lam * cosθ) / 2 ≤ S := by
    rw [hS_def]; have := (le_abs_self δ).trans hδ_le_half; linarith
  have hS_pos : 0 < S := lt_of_lt_of_le (half_pos hS0_pos) hS_ge
  have hS_ge_s2 : s / 2 ≤ S := (div_le_div_of_nonneg_right hS0_ge zero_le_two).trans hS_ge
  have hSinv_le : S⁻¹ ≤ 2 / s := by rw [inv_eq_one_div, div_le_div_iff₀ hS_pos hs_pos]; linarith
  have hB0_n : Matrix.spectralNorm row12 ≤ 1 := (spectralNorm_row_le c₁₂).trans hc12_n
  have hC0_n : Matrix.spectralNorm col21 ≤ 1 := (spectralNorm_col_le c₂₁).trans hc21_n
  have hlam_le_s2 : 2 * lam ≤ s₂ := by
    have h2 : (2 * lam - s₂) * (lam + s₂) ≤ 0 := by nlinarith [hquad, hs_le, hs2_lam_pos]
    nlinarith [add_pos_of_nonneg_of_pos hlam_nn hs2_pos]
  have hlam_div : lam / (s₂ - lam) ≤ 1 := (div_le_one hs2_lam_pos).mpr (by linarith)
  have hP11_diff : |S⁻¹ - (s + lam * cosθ)⁻¹| ≤ 2 * lam / (s * (s₂ - lam)) := by
    have heq : S⁻¹ - (s + lam * cosθ)⁻¹ = δ / (S * (s + lam * cosθ)) := by
      rw [hS_def]; field_simp [show (s + lam * cosθ) - δ ≠ 0 from hS_def ▸ hS_pos.ne', hS0_pos.ne']
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos hS_pos hS0_pos)]
    have hden : s ^ 2 / 2 ≤ S * (s + lam * cosθ) := by nlinarith [hS_ge_s2, hS0_ge, hs_pos]
    calc |δ| / (S * (s + lam * cosθ))
        ≤ (lam ^ 2 / (s₂ - lam)) / (s ^ 2 / 2) :=
          (div_le_div_of_nonneg_right hδ_abs (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (div_pos (sq_pos_of_pos hs_pos) zero_lt_two)
              hden)
      _ = (lam / s) * (2 * lam / (s * (s₂ - lam))) := by field_simp [hs_pos.ne', hs2_lam_pos.ne']
      _ ≤ 1 * (2 * lam / (s * (s₂ - lam))) :=
          mul_le_mul_of_nonneg_right ((div_le_one hs_pos).mpr hlam_s.le) (by positivity)
      _ = 2 * lam / (s * (s₂ - lam)) := one_mul _
  have hBD : Matrix.spectralNorm (row12 * D₂₂⁻¹) ≤ (s₂ - lam)⁻¹ :=
    (Matrix.spectralNorm_mul_le _ _).trans <| by
      simpa using mul_le_mul hB0_n hD22_n (Matrix.spectralNorm_nonneg _) zero_le_one
  have hDC : Matrix.spectralNorm (D₂₂⁻¹ * col21) ≤ (s₂ - lam)⁻¹ :=
    (Matrix.spectralNorm_mul_le _ _).trans <| by
      simpa using mul_le_mul hD22_n hC0_n (Matrix.spectralNorm_nonneg _)
        (inv_nonneg.mpr hs2_lam_pos.le)
  have hP12_diff : Matrix.spectralNorm (-((S⁻¹ * lam) • (row12 * D₂₂⁻¹))) ≤
      2 * lam / (s * (s₂ - lam)) := by
    rw [Matrix.spectralNorm_neg, Matrix.spectralNorm_smul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hS_pos.le) hlam_nn)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hSinv_le hlam_nn) hBD
      (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hs_pos.ne', hs2_lam_pos.ne'])
  have hP21_diff : Matrix.spectralNorm (-((S⁻¹ * lam) • (D₂₂⁻¹ * col21))) ≤
      2 * lam / (s * (s₂ - lam)) := by
    rw [Matrix.spectralNorm_neg, Matrix.spectralNorm_smul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hS_pos.le) hlam_nn)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hSinv_le hlam_nn) hDC
      (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hs_pos.ne', hs2_lam_pos.ne'])
  have h4 : Matrix.spectralNorm ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹)) ≤ (s₂ - lam)⁻¹ ^ 2 :=
    (Matrix.spectralNorm_mul_le _ _).trans <| by
      simpa [sq] using mul_le_mul hDC hBD (Matrix.spectralNorm_nonneg _)
        (inv_nonneg.mpr hs2_lam_pos.le)
  have hP22_extra : |S⁻¹ * lam ^ 2| * Matrix.spectralNorm ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹)) ≤
      (s₂ - lam)⁻¹ := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hS_pos.le) (sq_nonneg lam))]
    calc S⁻¹ * lam ^ 2 * _ ≤ (2 / s) * lam ^ 2 * (s₂ - lam)⁻¹ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hSinv_le (sq_nonneg lam)) h4
            (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = (2 * lam ^ 2 / (s * (s₂ - lam))) * (s₂ - lam)⁻¹ := by
          field_simp [hs_pos.ne', hs2_lam_pos.ne']
      _ ≤ 1 * (s₂ - lam)⁻¹ := mul_le_mul_of_nonneg_right
          ((div_le_one (mul_pos hs_pos hs2_lam_pos)).mpr hquad) (inv_nonneg.mpr hs2_lam_pos.le)
      _ = (s₂ - lam)⁻¹ := one_mul _
  have h_le2 : ∀ {x : ℝ}, x ≤ 2 * lam / (s * (s₂ - lam)) → x ≤ 2 / (s₂ - lam) := fun {x} hx ↦
    hx.trans <| by
      calc 2 * lam / (s * (s₂ - lam)) = (lam / s) * (2 / (s₂ - lam)) := by
            field_simp [hs_pos.ne', hs2_lam_pos.ne']
        _ ≤ 1 * (2 / (s₂ - lam)) :=
            mul_le_mul_of_nonneg_right ((div_le_one hs_pos).mpr hlam_s.le) (by positivity)
        _ = 2 / (s₂ - lam) := one_mul _
  obtain ⟨hE_sub_lam, hE_norm_lam⟩ := hnorm hS_pos.ne' hS0_pos.ne'
  have hE_le4 : Matrix.spectralNorm ((M + lam • 1)⁻¹ - (s + lam * cosθ)⁻¹ • svdRankOne D k₁) ≤
      4 / (s₂ - lam) := by
    rw [hE_norm_lam, svdResolventBlocks_def]
    refine (spectralNorm_fromBlocks_le _ _ _ _).trans ?_
    rw [spectralNorm_unit_eq_abs]
    have hP22_le : Matrix.spectralNorm (D₂₂⁻¹ + (S⁻¹ * lam ^ 2) •
        ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹))) ≤ 2 / (s₂ - lam) := by
      refine (Matrix.spectralNorm_add_le _ _).trans ?_
      rw [Matrix.spectralNorm_smul]
      linarith [hD22_n, hP22_extra, show 2 / (s₂ - lam) = (s₂ - lam)⁻¹ + (s₂ - lam)⁻¹ by ring]
    have hm1 := max_le (h_le2 hP11_diff) hP22_le
    have hm2 := max_le (h_le2 hP12_diff) (h_le2 hP21_diff)
    linarith [show 4 / (s₂ - lam) = 2 / (s₂ - lam) + 2 / (s₂ - lam) by ring]
  have hE_le8 : Matrix.spectralNorm ((M + lam • 1)⁻¹ - (s + lam * cosθ)⁻¹ • svdRankOne D k₁) ≤
      8 / (s₂ - lam) :=
    hE_le4.trans (div_le_div_of_nonneg_right (by norm_num) hs2_lam_pos.le)
  have hE_le10 : Matrix.spectralNorm ((M + lam • 1)⁻¹ - (s + lam * cosθ)⁻¹ • svdRankOne D k₁) ≤
      10 / (s₂ - lam) :=
    hE_le8.trans (div_le_div_of_nonneg_right (by norm_num) hs2_lam_pos.le)
  obtain ⟨_, _, _, hS2_u, hS2_n, hiff0, hnorm0⟩ :=
    schur_resolvent_block_eq hd hD hanti le_rfl (lt_of_lt_of_le hs_pos hs_le)
  have hS0_0 : s + 0 * cosθ ≠ 0 := by simpa using hs_pos.ne'
  have hS_0 : svdSchurVal D k₁ 0 ≠ 0 := by simpa [svdSchurVal_def] using hs_pos.ne'
  obtain ⟨hE_sub_0, _⟩ := hnorm0 hS_0 hS0_0
  let S₂ : Matrix {i : Fin d // i ≠ k₁} {j : Fin d // j ≠ k₁} ℝ := Matrix.diagonal fun j ↦ D.s j.1
  have hS₂_eq : svdComplBlock D k₁ 0 = S₂ := by
    ext i j; simp [svdComplBlock_def, S₂]
  have hblk0_eq : svdResolventBlocks D k₁ 0 =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 S₂⁻¹ := by
    rw [svdResolventBlocks_def, hS₂_eq]
    have hS0_val : svdSchurVal D k₁ 0 = s := by simp [svdSchurVal_def, s]
    ext i j; rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> simp [hS0_val, s]
  have hD22_diff : Matrix.spectralNorm (D₂₂⁻¹ - S₂⁻¹) ≤ lam / (s₂ * (s₂ - lam)) :=
    spectralNorm_D22_inv_sub hD k₁ hlam_nn hlam_s2 D₂₂ S₂
      (by simp [D₂₂, svdComplBlock_def, S₂]) hD22_u (hS₂_eq ▸ hS2_u) hD22_n
      (by rw [← hS₂_eq]; simpa [sub_zero] using hS2_n)
  have hP22_diff : Matrix.spectralNorm (D₂₂⁻¹ - S₂⁻¹ + (S⁻¹ * lam ^ 2) •
      ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹))) ≤ 3 * lam / (s * (s₂ - lam)) := by
    refine (Matrix.spectralNorm_add_le _ _).trans ?_
    rw [Matrix.spectralNorm_smul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hS_pos.le) (sq_nonneg lam))]
    have hterm1 : lam / (s₂ * (s₂ - lam)) ≤ lam / (s * (s₂ - lam)) :=
      div_le_div_of_nonneg_left hlam_nn (mul_pos hs_pos hs2_lam_pos)
        (mul_le_mul_of_nonneg_right hs_le hs2_lam_pos.le)
    have hterm2 : S⁻¹ * lam ^ 2 * Matrix.spectralNorm ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹)) ≤
        2 * lam / (s * (s₂ - lam)) := by
      calc S⁻¹ * lam ^ 2 * _ ≤ (2 / s) * lam ^ 2 * (s₂ - lam)⁻¹ ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hSinv_le (sq_nonneg lam)) h4
              (Matrix.spectralNorm_nonneg _) (by positivity)
        _ = (lam / (s₂ - lam)) * (2 * lam / (s * (s₂ - lam))) := by
            field_simp [hs_pos.ne', hs2_lam_pos.ne']
        _ ≤ 1 * (2 * lam / (s * (s₂ - lam))) := mul_le_mul_of_nonneg_right hlam_div (by positivity)
        _ = 2 * lam / (s * (s₂ - lam)) := one_mul _
    linarith [hD22_diff, show 3 * lam / (s * (s₂ - lam)) =
      lam / (s * (s₂ - lam)) + 2 * lam / (s * (s₂ - lam)) by ring]
  have hEdiff : Matrix.spectralNorm ((M + lam • 1)⁻¹ - (s + lam * cosθ)⁻¹ • svdRankOne D k₁ -
      ((M + (0 : ℝ) • 1)⁻¹ - (s + 0 * cosθ)⁻¹ • svdRankOne D k₁)) ≤ 9 * lam / (s * (s₂ - lam)) := by
    simp only [zero_smul, add_zero, zero_mul] at hE_sub_0 ⊢
    rw [resolvent_sub_zero_conj hD k₁ (hiff.mpr hS_pos.ne') (by simpa using hiff0.mpr hS_0),
      spectralNorm_mul_orth hD, ← spectralNorm_submatrix_equiv _ (blockIndexEquiv d k₁)]
    have hsplit_sub : ∀ (X Y : Matrix (Fin d) (Fin d) ℝ),
        (X - Y).submatrix (blockIndexEquiv d k₁) (blockIndexEquiv d k₁) =
          X.submatrix (blockIndexEquiv d k₁) (blockIndexEquiv d k₁) -
            Y.submatrix (blockIndexEquiv d k₁) (blockIndexEquiv d k₁) :=
      fun _ _ ↦ rfl
    rw [hsplit_sub, hE_sub_lam, hE_sub_0, hblk0_eq, svdResolventBlocks_def]
    have hsub_blk : Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ S⁻¹ - (s + lam * cosθ)⁻¹)
        (-((S⁻¹ * lam) • (row12 * D₂₂⁻¹))) (-((S⁻¹ * lam) • (D₂₂⁻¹ * col21)))
        (D₂₂⁻¹ + (S⁻¹ * lam ^ 2) • ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹))) -
        Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 S₂⁻¹ =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ S⁻¹ - (s + lam * cosθ)⁻¹)
          (-((S⁻¹ * lam) • (row12 * D₂₂⁻¹))) (-((S⁻¹ * lam) • (D₂₂⁻¹ * col21)))
          (D₂₂⁻¹ - S₂⁻¹ + (S⁻¹ * lam ^ 2) • ((D₂₂⁻¹ * col21) * (row12 * D₂₂⁻¹))) := by
      ext i j; rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;> simp [sub_eq_add_neg]; ring
    rw [hsub_blk]; refine (spectralNorm_fromBlocks_le _ _ _ _).trans ?_
    rw [spectralNorm_unit_eq_abs]
    have hm1 := max_le (hP11_diff.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hlam_nn) (mul_pos hs_pos hs2_lam_pos).le))
      hP22_diff
    have hm2 := max_le hP12_diff hP21_diff
    refine (add_le_add hm1 hm2).trans ?_
    rw [show 3 * lam / (s * (s₂ - lam)) + 2 * lam / (s * (s₂ - lam)) =
      5 * (lam / (s * (s₂ - lam))) by ring,
      show 9 * lam / (s * (s₂ - lam)) = 9 * (lam / (s * (s₂ - lam))) by ring]
    linarith [show 0 ≤ lam / (s * (s₂ - lam)) by positivity]
  exact ⟨hiff.mpr hS_pos.ne', hS0_pos.ne', hE_le8, hE_le10, hEdiff⟩

/-- Whenever `s ≤ s₂ / 3` and `0 ≤ λ < s`, `2 λ² ≤ s (s₂ - λ)` holds automatically. -/
theorem resolvent_schur_bound_of_le_third {d : ℕ} (hd : 2 ≤ d) {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (hanti : Antitone D.s)
    (hcos_nn : 0 ≤ svdCosTheta D ⟨d - 1, by omega⟩)
    (hthird : D.s ⟨d - 1, by omega⟩ ≤ D.s ⟨d - 2, by omega⟩ / 3)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_s : lam < D.s ⟨d - 1, by omega⟩) :
    let k₁ : Fin d := ⟨d - 1, by omega⟩
    let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩
    IsUnit (M + lam • 1) ∧ s + lam * svdCosTheta D k₁ ≠ 0 ∧
      Matrix.spectralNorm ((M + lam • 1)⁻¹ - (s + lam * svdCosTheta D k₁)⁻¹ • svdRankOne D k₁) ≤
        10 / (s₂ - lam) := by
  have h1 : lam ^ 2 ≤ D.s ⟨d - 1, by omega⟩ ^ 2 := by nlinarith
  have h2 : 2 * D.s ⟨d - 1, by omega⟩ ≤ D.s ⟨d - 2, by omega⟩ - lam := by linarith
  have hquad : 2 * lam ^ 2 ≤ D.s ⟨d - 1, by omega⟩ * (D.s ⟨d - 2, by omega⟩ - lam) := by
    nlinarith [lt_of_le_of_lt hlam_nn hlam_s]
  have h := resolvent_schur_bound_uniform hd hD hanti hcos_nn hlam_nn hlam_s hquad
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

private lemma compactSVD_mulVec_norm_sq {d : ℕ} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (x : Fin d → ℝ) :
    (D.Vᵀ *ᵥ x) ⬝ᵥ (D.Vᵀ *ᵥ x) = x ⬝ᵥ x ∧
      (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ∑ k : Fin d, D.s k ^ 2 * (D.Vᵀ *ᵥ x) k ^ 2 := by
  have hwn : (D.Vᵀ *ᵥ x) ⬝ᵥ (D.Vᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, (orthogonal_of_compactSVD hD).2.2.2, Matrix.one_mulVec]
  have hMv : M *ᵥ x = D.U *ᵥ (Matrix.diagonal D.s *ᵥ (D.Vᵀ *ᵥ x)) := by
    rw [hD.2.2.2.trans D.eval_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  refine ⟨hwn, ?_⟩
  rw [hMv, dotProduct_orthogonal_left (orthogonal_of_compactSVD hD).1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma isUnit_add_of_lt_smin {d : ℕ} (hd : 1 ≤ d) {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (hanti : Antitone D.s)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_s : lam < D.s ⟨d - 1, by omega⟩) :
    IsUnit (M + lam • 1) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (M + lam • 1))).mpr fun x hx ↦ ?_
  obtain ⟨hw_n, hMx_n⟩ := compactSVD_mulVec_norm_sq hD x
  have hs_le : D.s ⟨d - 1, by omega⟩ ^ 2 * (x ⬝ᵥ x) ≤ (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [← hw_n, hMx_n, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : k ≤ ⟨d - 1, by omega⟩ := by rw [Fin.le_def]; dsimp; have := k.2; omega
    simpa [sq] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hD.2.2.1 _) (hanti hk_le) 2) (mul_self_nonneg _)
  have hMx : M *ᵥ x = (-lam) • x := by
    have h1 : M *ᵥ x + lam • x = 0 := by simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hx
    rw [eq_neg_of_add_eq_zero_left h1, ← neg_smul]
  rw [hMx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hs_le
  have hxx0 : x ⬝ᵥ x = 0 := by
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hdiff : 0 < D.s ⟨d - 1, by omega⟩ ^ 2 - (-lam) * (-lam) := by nlinarith
    nlinarith
  ext i; exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j))).mp hxx0 i
    (Finset.mem_univ i) |> mul_self_eq_zero.mp

private lemma isUnit_add_smin_of_cosTheta_gt_neg_one {d : ℕ} (hd : 2 ≤ d)
    {D : Matrix.CompactSVD d d d} {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M)
    (hanti : Antitone D.s) (hs_pos : 0 < D.s ⟨d - 1, by omega⟩)
    (hgap : D.s ⟨d - 1, by omega⟩ < D.s ⟨d - 2, by omega⟩)
    (hcos : -1 < svdCosTheta D ⟨d - 1, by omega⟩) :
    IsUnit (M + D.s ⟨d - 1, by omega⟩ • 1) := by
  let k₁ : Fin d := ⟨d - 1, by omega⟩; let s := D.s k₁
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (M + s • 1))).mpr fun x hx ↦ ?_
  by_contra hx0
  have hMx : M *ᵥ x = (-s) • x := by
    have h1 : M *ᵥ x + s • x = 0 := by simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hx
    rw [eq_neg_of_add_eq_zero_left h1, ← neg_smul]
  obtain ⟨hw_norm, hMx_norm⟩ := compactSVD_mulVec_norm_sq hD x
  let w : Fin d → ℝ := D.Vᵀ *ᵥ x
  have hsx_norm : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ∑ k : Fin d, s ^ 2 * w k ^ 2 := by
    rw [hMx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hw_norm]
    simp only [dotProduct, ← sq, Finset.mul_sum, w]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_zero : ∑ k : Fin d, (D.s k ^ 2 - s ^ 2) * w k ^ 2 = 0 := by
    have h1 := hMx_norm.symm.trans hsx_norm
    have h2 : ∑ k : Fin d, D.s k ^ 2 * w k ^ 2 - ∑ k : Fin d, s ^ 2 * w k ^ 2 = 0 :=
      sub_eq_zero.mpr h1
    simpa only [Finset.sum_sub_distrib, sub_mul] using h2
  have hw_zero : ∀ k ≠ k₁, w k = 0 := fun k hk ↦ by
    have hk_le : k ≤ ⟨d - 2, by omega⟩ := by
      rw [Fin.le_def]; dsimp
      have : k.1 ≠ d - 1 := fun e ↦ hk (Fin.ext e); have := k.2; omega
    have hpos : 0 < D.s k ^ 2 - s ^ 2 := sub_pos.mpr
      (sq_lt_sq' (by linarith [hD.2.2.1 k, hs_pos]) (lt_of_lt_of_le hgap (hanti hk_le)))
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr
      (pow_le_pow_left₀ hs_pos.le (hanti (show j ≤ k₁ by
        rw [Fin.le_def]; dsimp [k₁]; have := j.2; omega)) 2))
      (sq_nonneg _)).mp hsum_zero k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hpos.ne')
  have hx_eq : x = D.V *ᵥ w := by
    rw [show w = D.Vᵀ *ᵥ x from rfl, Matrix.mulVec_mulVec,
      (orthogonal_of_compactSVD hD).2.2.2, Matrix.one_mulVec]
  have hx_v1 : x = w k₁ • (fun j ↦ D.V j k₁) := by
    rw [hx_eq]; ext j; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k₁ (fun k _ hk ↦ by simp [hw_zero k hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; ring
  have hwk1 : w k₁ ≠ 0 := fun h ↦ hx0 (by rw [hx_v1, h, zero_smul])
  have hMv1 : M *ᵥ x = (w k₁ * s) • (fun i ↦ D.U i k₁) := by
    rw [hx_v1, Matrix.mulVec_smul, hD.mulVec_col_V k₁, smul_smul]
  have h_uv : (fun i ↦ D.U i k₁) = -(fun j ↦ D.V j k₁) := by
    have h1 : (w k₁ * s) • (fun i ↦ D.U i k₁) = (w k₁ * s) • (-(fun j ↦ D.V j k₁)) := by
      rw [← hMv1, hMx, hx_v1]
      ext j; simp; ring
    exact smul_right_injective (Fin d → ℝ) (mul_ne_zero hwk1 hs_pos.ne') h1
  have hcos_neg1 : svdCosTheta D k₁ = -1 := by
    rw [svdCosTheta_apply, h_uv, neg_dotProduct]
    have h1 : (fun j ↦ D.V j k₁) ⬝ᵥ (fun j ↦ D.V j k₁) = 1 := by
      simpa using hD.dotProduct_col_V k₁ k₁
    linarith
  linarith

/-- **Resolvent lemma for a fixed matrix** (Lemma 5.2, eq. (22)):
for any `M : Matrix (Fin d) (Fin d) ℝ` with `2 ≤ d` and `0 < s < s₂` (for any `-1 ≤ cosθ ≤ 1`),
there exists `C_M > 0` such that for all `0 ≤ λ < s`, `M + λ I` is invertible, `s + λ cosθ ≠ 0`,
`‖E_λ‖ ≤ C_M / (s₂ - λ)`, and `‖E_λ - E_0‖ ≤ C_M * (λ / s₂)`. -/
theorem resolvent_fixed_matrix_bound {d : ℕ} (hd : 2 ≤ d) {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (hanti : Antitone D.s)
    (hs_pos : 0 < D.s ⟨d - 1, by omega⟩)
    (hgap : D.s ⟨d - 1, by omega⟩ < D.s ⟨d - 2, by omega⟩) :
    let k₁ : Fin d := ⟨d - 1, by omega⟩
    let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩; let cosθ := svdCosTheta D k₁
    let E : ℝ → Matrix (Fin d) (Fin d) ℝ := fun l ↦
      (M + l • 1)⁻¹ - (s + l * cosθ)⁻¹ • svdRankOne D k₁
    ∃ C_M > 0, ∀ lam : ℝ, 0 ≤ lam → lam < s →
      IsUnit (M + lam • 1) ∧ s + lam * cosθ ≠ 0 ∧
        Matrix.spectralNorm (E lam) ≤ C_M / (s₂ - lam) ∧
        Matrix.spectralNorm (E lam - E 0) ≤ C_M * (lam / s₂) := by
  dsimp only
  let k₁ : Fin d := ⟨d - 1, by omega⟩
  have : Nonempty (Fin d) := ⟨k₁⟩
  let s := D.s k₁; let s₂ := D.s ⟨d - 2, by omega⟩; let cosθ := svdCosTheta D k₁
  let E : ℝ → Matrix (Fin d) (Fin d) ℝ := fun l ↦
    (M + l • 1)⁻¹ - (s + l * cosθ)⁻¹ • svdRankOne D k₁
  have hs₂_pos : 0 < s₂ := lt_trans hs_pos hgap
  by_cases hcos : cosθ = -1
  · refine ⟨max 1 (s₂ - s)⁻¹, by positivity, fun lam hlam_nn hlam_s ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := resolvent_cosTheta_eq_neg_one hd hD hanti hcos hlam_nn hlam_s
    have hs2_lam_pos : 0 < s₂ - lam := sub_pos.mpr (lt_of_lt_of_le hlam_s hgap.le)
    refine ⟨h1, h2, (h3.trans_eq (inv_eq_one_div _)).trans
      (div_le_div_of_nonneg_right (le_max_left (1 : ℝ) (s₂ - s)⁻¹) hs2_lam_pos.le),
      h4.trans ?_⟩
    have heq : lam / (s₂ * (s₂ - lam)) = (s₂ - lam)⁻¹ * (lam / s₂) := by
      rw [div_eq_mul_inv, mul_inv, mul_comm (s₂ - lam)⁻¹, ← mul_assoc, div_eq_mul_inv,
        mul_comm lam]
    have hle : (s₂ - lam)⁻¹ ≤ (s₂ - s)⁻¹ := inv_anti₀ (sub_pos.mpr hgap) (by linarith [hlam_s.le])
    rw [heq]; exact mul_le_mul (hle.trans (le_max_right _ _)) le_rfl (div_nonneg hlam_nn hs₂_pos.le)
      (by positivity)
  · have hcos_gt : -1 < cosθ :=
      lt_of_le_of_ne (neg_le_of_abs_le (abs_svdCosTheta_le_one hD k₁)) (Ne.symm hcos)
    let η := min 1 (1 + cosθ)
    have hη_pos : 0 < η := lt_min one_pos (by linarith)
    have hS0_low : ∀ lam ∈ Set.Icc 0 s, s * η ≤ s + lam * cosθ := fun lam hlam ↦ by
      by_cases hc : 0 ≤ cosθ
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hs_pos.le).trans
          (by rw [mul_one]; exact le_add_of_nonneg_right (mul_nonneg hlam.1 hc))
      · have hlc : s * cosθ ≤ lam * cosθ := mul_le_mul_of_nonpos_right hlam.2 (not_le.mp hc).le
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hs_pos.le).trans (by linarith)
    have hS0_pos : ∀ lam ∈ Set.Icc 0 s, 0 < s + lam * cosθ := fun lam hl ↦
      lt_of_lt_of_le (mul_pos hs_pos hη_pos) (hS0_low lam hl)
    have hM_unit : ∀ lam ∈ Set.Icc 0 s, IsUnit (M + lam • 1) := fun lam hlam ↦ by
      rcases eq_or_lt_of_le hlam.2 with rfl | hlt
      · exact isUnit_add_smin_of_cosTheta_gt_neg_one hd hD hanti hs_pos hgap hcos_gt
      · exact isUnit_add_of_lt_smin (by omega) hD hanti hlam.1 hlt
    have hdet_cont : Continuous (fun lam : ℝ ↦ (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det) :=
      Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))
    have hadj_cont : ∀ i j : Fin d, Continuous
        (fun lam : ℝ ↦ (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).adjugate i j) := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp
        (Continuous.matrix_adjugate (continuous_const.add (continuous_id.smul continuous_const))))
    have hinv_contOn : ∀ i j : Fin d, ContinuousOn
        (fun lam : ℝ ↦ (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ i j) (Set.Icc 0 s) := by
      intro i j
      have h_eq : ∀ lam : ℝ, (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ i j =
          (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det⁻¹ *
            (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).adjugate i j := fun lam ↦ by
        rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]
      simp_rw [h_eq]
      exact (hdet_cont.continuousOn.inv₀ fun lam hl ↦
        (Matrix.isUnit_iff_isUnit_det _).mp (hM_unit lam hl) |>.ne_zero).mul
        (hadj_cont i j).continuousOn
    have hinv_norm_contOn : ContinuousOn (fun lam : ℝ ↦ Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
        ((M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ i j) ^ 2)) (Set.Icc 0 s) :=
      ContinuousOn.sqrt (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_finsetSum _ fun j _ ↦ (hinv_contOn i j).pow 2)
    obtain ⟨K₂, hK₂⟩ := isCompact_Icc.bddAbove_image hinv_norm_contOn
    let K := max K₂ 0 + 1
    let C₁ := (K + (s * η)⁻¹) * s₂
    let C₂ := (K * s⁻¹ + |cosθ| / (s ^ 2 * η)) * s₂
    refine ⟨max C₁ C₂, by positivity, fun lam hlam_nn hlam_s ↦ ?_⟩
    have hl_mem : lam ∈ Set.Icc 0 s := ⟨hlam_nn, hlam_s.le⟩
    have hinv_le_K : Matrix.spectralNorm (M + lam • 1)⁻¹ ≤ K := by
      have h1 := Matrix.l2_opNorm_le_sqrt_sum_sq_entries (M + lam • 1)⁻¹
      rw [← Matrix.spectralNorm_def] at h1
      exact h1.trans ((hK₂ ⟨lam, hl_mem, rfl⟩).trans (by linarith [le_max_left K₂ 0]))
    have hE_le : Matrix.spectralNorm (E lam) ≤ K + (s * η)⁻¹ := by
      refine (Matrix.spectralNorm_sub_le _ _).trans (add_le_add hinv_le_K ?_)
      rw [Matrix.spectralNorm_smul, abs_of_pos (inv_pos.mpr (hS0_pos lam hl_mem))]
      exact (mul_le_mul_of_nonneg_left (spectralNorm_svdRankOne_le_one hD k₁)
        (inv_pos.mpr (hS0_pos lam hl_mem)).le).trans
        (by rw [mul_one]; exact inv_anti₀ (mul_pos hs_pos hη_pos) (hS0_low lam hl_mem))
    have hM0_u : IsUnit M := by simpa using hM_unit 0 ⟨le_rfl, hs_pos.le⟩
    have hMinv_n : Matrix.spectralNorm M⁻¹ = s⁻¹ := by
      have hMinv_e := singularValue_min_eq_inv_spectralNorm_inv hM0_u
      have hd_eq : M.singularValue (Fintype.card (Fin d) - 1) = s := by
        let Dt := D.castRank (min_self d).symm
        have hDt : Dt.IsOrderedThinSVD M := ⟨hD.castRank _, fun _ _ hij ↦ hanti hij⟩
        have hs_val := hDt.singularValues_eq ⟨d - 1, by omega⟩
        rw [Matrix.CompactSVD.castRank_s] at hs_val
        simpa [s, k₁, Matrix.singularValue_def] using hs_val.symm
      rw [hd_eq] at hMinv_e; rw [← inv_inv (Matrix.spectralNorm M⁻¹), ← hMinv_e]
    have hinv_diff : (M + lam • 1)⁻¹ - M⁻¹ = -lam • ((M + lam • 1)⁻¹ * M⁻¹) := by
      rw [Matrix.inv_sub_inv ⟨fun _ ↦ hM0_u, fun _ ↦ hM_unit lam hl_mem⟩,
        show M - (M + lam • 1) = -lam • (1 : Matrix (Fin d) (Fin d) ℝ) by
          simp [sub_eq_add_neg, neg_smul], Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hsplit : E lam - E 0 =
        ((M + lam • 1)⁻¹ - M⁻¹) - (((s + lam * cosθ)⁻¹ - s⁻¹) • svdRankOne D k₁) := by
      simp only [E, zero_smul, add_zero, zero_mul]; ext i j; simp; ring
    have ht1 : Matrix.spectralNorm ((M + lam • 1)⁻¹ - M⁻¹) ≤ K * s⁻¹ * lam := by
      rw [hinv_diff, Matrix.spectralNorm_smul, abs_neg, abs_of_nonneg hlam_nn]
      exact (mul_le_mul_of_nonneg_left ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul
        hinv_le_K hMinv_n.le (Matrix.spectralNorm_nonneg _) (by positivity))) hlam_nn).trans_eq
        (by ring)
    have ht2 : Matrix.spectralNorm (((s + lam * cosθ)⁻¹ - s⁻¹) • svdRankOne D k₁) ≤
        (|cosθ| / (s ^ 2 * η)) * lam := by
      rw [Matrix.spectralNorm_smul]
      have heq : (s + lam * cosθ)⁻¹ - s⁻¹ = (-lam * cosθ) / ((s + lam * cosθ) * s) := by
        rw [inv_sub_inv (hS0_pos lam hl_mem).ne' hs_pos.ne']; ring
      have habs : |(s + lam * cosθ)⁻¹ - s⁻¹| ≤ (|cosθ| / (s ^ 2 * η)) * lam := by
        rw [heq, abs_div, abs_mul, abs_neg, abs_of_nonneg hlam_nn,
          abs_of_pos (mul_pos (hS0_pos lam hl_mem) hs_pos)]
        have hden : s ^ 2 * η ≤ (s + lam * cosθ) * s := by nlinarith [hS0_low lam hl_mem, hs_pos]
        exact (div_le_div_of_nonneg_left (mul_nonneg hlam_nn (abs_nonneg _)) (by positivity)
          hden).trans_eq (by ring)
      exact (mul_le_mul habs (spectralNorm_svdRankOne_le_one hD k₁)
        (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hEdiff : Matrix.spectralNorm (E lam - E 0) ≤ C₂ * (lam / s₂) := by
      have h1 : Matrix.spectralNorm (E lam - E 0) ≤ (K * s⁻¹ + |cosθ| / (s ^ 2 * η)) * lam := by
        rw [hsplit]; exact (Matrix.spectralNorm_sub_le _ _).trans (by linarith)
      exact h1.trans_eq (by dsimp only [C₂]; field_simp [hs₂_pos.ne'])
    have hs2_div : 1 ≤ s₂ / (s₂ - lam) := (one_le_div (by linarith [hgap])).mpr (by linarith)
    refine ⟨hM_unit lam hl_mem, (hS0_pos lam hl_mem).ne', ?_,
      hEdiff.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
    calc Matrix.spectralNorm (E lam) ≤ (K + (s * η)⁻¹) * 1 := by simpa using hE_le
      _ ≤ (K + (s * η)⁻¹) * (s₂ / (s₂ - lam)) := mul_le_mul_of_nonneg_left hs2_div (by positivity)
      _ = C₁ / (s₂ - lam) := by ring
      _ ≤ max C₁ C₂ / (s₂ - lam) :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by linarith [hgap])

end Resolvent

end Papers.arxiv_2610_14695
