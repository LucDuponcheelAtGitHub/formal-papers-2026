module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Thi Ngan Nguyen, "Solving
   the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous
   diagonalization via congruence", arXiv:2610.22880, https://arxiv.org/abs/2610.22880. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22880.Defs

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Format 2 (Eq. (22)) Bounds, Theorem 3, and Lemma 3

Formalizes the first half of the Section 3 analysis of Eq. (22) in *Solving the Tikhonov
Regularization of the Total Least Squares Problem by matrix simultaneous diagonalization via
congruence* (`arXiv:2610.22880`), covering the upper bound `\lambda^* \le \lambda_{\min}(W_3, M_3)`,
Lemma 2, bordered-pencil interlacing, Theorem 3, and
Lemma 3.

## Main declarations

- `Papers.arxiv_2610_22880.hbarMat_isSymm`, `Papers.arxiv_2610_22880.mbarMat_posDef`,
  `Papers.arxiv_2610_22880.hhatMat_isSymm`, `Papers.arxiv_2610_22880.mhatMat_posDef`:
  symmetry and positive definiteness of the bordered matrices `(\bar{H}, \bar{M})` and
  `(\hat{H}, \hat{M})`.
- `Papers.arxiv_2610_22880.tendsto_zero_slice_rayleigh`: asymptotic limit of the zero-`u`
  slice along a ray `t • z` as `t \to \infty`.
- `Papers.arxiv_2610_22880.format2_probOptVal_le_pencilMinEigenvalue`: upper bound
  `\lambda^* \le \lambda_{\min}(W_3, M_3)` via generalized eigenvector scaling.
- `Papers.arxiv_2610_22880.lemma2_attained_of_optVal_lt`: Lemma 2, attainment
  when `\lambda^* < \lambda_{\min}(W_3, M_3)`.
- `Papers.arxiv_2610_22880.hbar_pencilMinEigenvalue_le`: principal submatrix inequality
  `\lambda_{\min}(\bar{H}, \bar{M}) \le \lambda_{\min}(W_3, M_3)`.
- `Papers.arxiv_2610_22880.theorem3_attained_of_hbar_lt`: Theorem 3,
  attainment and `\lambda^* \le \lambda_{\min}(\bar{H}, \bar{M})` when
  `\lambda_{\min}(\bar{H}, \bar{M}) < \lambda_{\min}(W_3, M_3)`.
- `Papers.arxiv_2610_22880.lemma3_zero_slice_num_pos_of_hbar_eq`,
  `Papers.arxiv_2610_22880.lemma3_alpha_gt_sum_sq_div_of_hbar_eq`: Lemma 3 (line 554), strict
  positivity of `vᵀ W₃ v - 2 qᵀ v + α` and `\alpha > \sum_{i=1}^s q_i^2 / \gamma_i` when
  `\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)`.

## Source correspondence

Corresponds to `13-03-26.tex`, Section 3, lines 432–570.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 notes on Lemma 4, Theorem
4, and Corollary 1.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped Matrix

namespace Papers.arxiv_2610_22880

section Helpers

private lemma norm_sq_le_dotProduct {m : ℕ} (u : Fin m → ℝ) :
    ‖u‖ ^ 2 ≤ u ⬝ᵥ u := by
  have hdot_nonneg : 0 ≤ u ⬝ᵥ u :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u j)
  have hnorm_le : ‖u‖ ≤ Real.sqrt (u ⬝ᵥ u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq, dotProduct]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (u ⬝ᵥ u) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hnorm_le)
    _ = u ⬝ᵥ u := Real.sq_sqrt hdot_nonneg

private lemma quad_posDef_lower_bound {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Fin m → ℝ, c * ‖u‖ ^ 2 ≤ u ⬝ᵥ D *ᵥ u := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have hu : u = 0 := Subsingleton.elim _ _
    simp [hu]
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := Matrix.PosDef.one
    set c := Matrix.pencilMinEigenvalue D 1
    have hc : 0 < c := hD.pencilMinEigenvalue_pos h1
    refine ⟨c, hc, fun u ↦ ?_⟩
    have hray := h1.pencilMinEigenvalue_mul_le hD.isHermitian.isSymm u
    rw [Matrix.one_mulVec] at hray
    exact (mul_le_mul_of_nonneg_left (norm_sq_le_dotProduct u) hc.le).trans hray

private lemma abs_dotProduct_le_const_mul_norm {m : ℕ} (a v : Fin m → ℝ) :
    |a ⬝ᵥ v| ≤ (∑ i : Fin m, |a i|) * ‖v‖ := by
  rw [dotProduct]
  calc |∑ i : Fin m, a i * v i|
    _ ≤ ∑ i : Fin m, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |a i| * |v i| := by simp only [abs_mul]
    _ ≤ ∑ i : Fin m, |a i| * ‖v‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Real.norm_eq_abs (v i) ▸ norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i : Fin m, |a i|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

private lemma abs_bilinear_le_const_mul_norms {k s : ℕ} (B : Matrix (Fin k) (Fin s) ℝ)
    (u : Fin k → ℝ) (v : Fin s → ℝ) :
    |u ⬝ᵥ B *ᵥ v| ≤ (∑ i : Fin k, ∑ j : Fin s, |B i j|) * ‖u‖ * ‖v‖ := by
  rw [dotProduct]
  calc |∑ i : Fin k, u i * (B *ᵥ v) i|
    _ ≤ ∑ i : Fin k, |u i * (B *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin k, |u i| * |(B *ᵥ v) i| := by simp only [abs_mul]
    _ ≤ ∑ i : Fin k, ‖u‖ * ((∑ j : Fin s, |B i j|) * ‖v‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hui : |u i| ≤ ‖u‖ := Real.norm_eq_abs (u i) ▸ norm_le_pi_norm u i
        have hvi : |(B *ᵥ v) i| ≤ (∑ j : Fin s, |B i j|) * ‖v‖ := by
          simpa only [mulVec, dotProduct] using abs_dotProduct_le_const_mul_norm (fun j ↦ B i j) v
        exact mul_le_mul hui hvi (abs_nonneg _) (norm_nonneg u)
    _ = (∑ i : Fin k, ∑ j : Fin s, |B i j|) * ‖u‖ * ‖v‖ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private lemma quad_sum_elim_blocks {k s : ℕ} (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ)
    (u : Fin k → ℝ) (v : Fin s → ℝ) :
    (Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) =
      u ⬝ᵥ (M.submatrix Sum.inl Sum.inl) *ᵥ u +
        u ⬝ᵥ (M.submatrix Sum.inl Sum.inr) *ᵥ v +
        v ⬝ᵥ (M.submatrix Sum.inr Sum.inl) *ᵥ u +
        v ⬝ᵥ (M.submatrix Sum.inr Sum.inr) *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma format2Obj_continuous {k s : ℕ} (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ)
    (W₃ : Matrix (Fin s) (Fin s) ℝ) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    {M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ} (hM : M.PosDef) :
    Continuous (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) := by
  have hfn : (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦ format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) =
      fun uv ↦
        ((∑ i, uv.1 i * ∑ j, A₁ i j * uv.1 j) - 2 * (∑ i, p i * uv.1 i) +
          (∑ i, uv.2 i * ∑ j, W₃ i j * uv.2 j) - 2 * (∑ i, q i * uv.2 i) + α) /
        ((∑ a, Sum.elim uv.1 uv.2 a * ∑ b, M a b * Sum.elim uv.1 uv.2 b) + 1) +
        (∑ i, uv.1 i * ∑ j, D₁ i j * uv.1 j) := by
    funext uv; rw [format2Obj_def]; rfl
  rw [hfn]
  have h1 : Continuous (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦ uv.1) := continuous_fst
  have h2 : Continuous (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦ uv.2) := continuous_snd
  have hsum : Continuous (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦ Sum.elim uv.1 uv.2) := by
    rw [continuous_pi_iff]
    rintro (i | j)
    · exact (continuous_apply i).comp h1
    · exact (continuous_apply j).comp h2
  refine Continuous.add (Continuous.div ?_ ?_ fun uv ↦ ?_) ?_
  · fun_prop
  · fun_prop
  · exact (posSemidef_quad_add_one_pos hM.posSemidef (Sum.elim uv.1 uv.2)).ne'
  · fun_prop

/-- Symmetry of the bordered numerator matrix `\bar{H} = blockBorder W₃ (-q) α`. -/
theorem hbarMat_isSymm {s : ℕ} {W₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm)
    (q : Fin s → ℝ) (α : ℝ) : (hbarMat W₃ q α).IsSymm := by
  rw [hbarMat_def, Matrix.isSymm_blockBorder_iff]
  exact hW₃

/-- Positive definiteness of the bordered denominator matrix `\bar{M} = blockBorder M₃ 0 1`. -/
theorem mbarMat_posDef {s : ℕ} {M₃ : Matrix (Fin s) (Fin s) ℝ} (hM₃ : M₃.PosDef) :
    (mbarMat M₃).PosDef := by
  rw [mbarMat_def, Matrix.posDef_blockBorder_iff]
  refine ⟨hM₃, ?_⟩
  simp [Matrix.schurComplementScalar_def]

/-- Symmetry of the full bordered numerator matrix `\hat{H}`. -/
theorem hhatMat_isSymm {k s : ℕ} {A₁ : Matrix (Fin k) (Fin k) ℝ} (hA₁ : A₁.IsSymm)
    {W₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ) :
    (hhatMat A₁ W₃ p q α).IsSymm := by
  rw [hhatMat_def, Matrix.isSymm_blockBorder_iff]
  ext (i | j) (k' | l)
  · rw [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁]
    exact (congrFun (congrFun hA₁.eq k') i).symm
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · rw [Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂]
    exact (congrFun (congrFun hW₃.eq l) j).symm

/-- Positive definiteness of the full bordered denominator matrix `\hat{M}`. -/
theorem mhatMat_posDef {k s : ℕ} {M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ} (hM : M.PosDef) :
    (mhatMat M).PosDef := by
  rw [mhatMat_def, Matrix.posDef_blockBorder_iff]
  refine ⟨hM, ?_⟩
  simp [Matrix.schurComplementScalar_def]

/-- Scaling along `t • z` (`z ≠ 0`) sends `format2ZeroSlice W₃ q α M₃ (t • z)` to the generalized
Rayleigh quotient `(zᵀ W₃ z) / (zᵀ M₃ z)` as `t → ∞`. -/
theorem tendsto_zero_slice_rayleigh {s : ℕ} (W₃ : Matrix (Fin s) (Fin s) ℝ) (q : Fin s → ℝ)
    (α : ℝ) {M₃ : Matrix (Fin s) (Fin s) ℝ} (hM₃ : M₃.PosDef) {z : Fin s → ℝ} (hz : z ≠ 0) :
    Tendsto (fun t : ℝ ↦ format2ZeroSlice W₃ q α M₃ (t • z)) atTop
      (𝓝 ((z ⬝ᵥ W₃ *ᵥ z) / (z ⬝ᵥ M₃ *ᵥ z))) := by
  set aW := z ⬝ᵥ W₃ *ᵥ z
  set aM := z ⬝ᵥ M₃ *ᵥ z
  set bq := q ⬝ᵥ z
  have haM : 0 < aM := by
    simpa only [aM, star_trivial] using hM₃.dotProduct_mulVec_pos hz
  have heq : ∀ᶠ t : ℝ in atTop, format2ZeroSlice W₃ q α M₃ (t • z) =
      (aW - 2 * bq * t⁻¹ + α * (t⁻¹) ^ 2) / (aM + (t⁻¹) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [format2ZeroSlice_def]
    have hW_quad : (t • z) ⬝ᵥ W₃ *ᵥ (t • z) = t ^ 2 * aW := by
      simp only [aW, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have hM_quad : (t • z) ⬝ᵥ M₃ *ᵥ (t • z) = t ^ 2 * aM := by
      simp only [aM, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have hq_lin : q ⬝ᵥ (t • z) = t * bq := by
      simp only [bq, dotProduct_smul, smul_eq_mul]
    rw [hW_quad, hM_quad, hq_lin]
    field_simp [ht.ne']
  refine Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun t : ℝ ↦ aW - 2 * bq * t⁻¹ + α * (t⁻¹) ^ 2) atTop
      (𝓝 (aW - 2 * bq * 0 + α * 0 ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul (hinv.pow 2))
  have hden : Tendsto (fun t : ℝ ↦ aM + (t⁻¹) ^ 2) atTop (𝓝 (aM + 0 ^ 2)) :=
    tendsto_const_nhds.add (hinv.pow 2)
  have hquot : Tendsto (fun t : ℝ ↦ (aW - 2 * bq * t⁻¹ + α * (t⁻¹) ^ 2) / (aM + (t⁻¹) ^ 2)) atTop
      (𝓝 ((aW - 2 * bq * 0 + α * 0 ^ 2) / (aM + 0 ^ 2))) :=
    hnum.div hden (by simp [haM.ne'])
  simpa only [zero_pow two_ne_zero, mul_zero, sub_zero, add_zero] using hquot

end Helpers

section BoundsAndLemma2

/-- **Upper bound `\lambda^* \le \lambda_{\min}(W_3, M_3)`** (Section 3, line 456): scaling an
attaining generalized eigenvector `z` of `(W₃, M₃)` along `u = 0` sends `\mathcal{H}_2(0, t z)` to
`\lambda_{\min}(W_3, M_3)` as `t \to \infty`. -/
theorem format2_probOptVal_le_pencilMinEigenvalue {k s : ℕ} (hs : 0 < s)
    (A₁ : Matrix (Fin k) (Fin k) ℝ) {D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef)
    {W₃ : Matrix (Fin s) (Fin s) ℝ}
    (hW₃ : W₃.IsSymm) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    {M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ} (hM : M.PosDef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) :
    probOptVal (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) ≤
      Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  set M₃ : Matrix (Fin s) (Fin s) ℝ := M.submatrix Sum.inr Sum.inr
  have hM₃ : M₃.PosDef := hM.submatrix Sum.inr_injective
  obtain ⟨z, hz⟩ := hM₃.exists_isPencilEigenpair_pencilMinEigenvalue hW₃
  have hray := hz.eq_rayleigh_div_of_posDef hM₃
  have htend := tendsto_zero_slice_rayleigh W₃ q α hM₃ hz.ne_zero
  rw [← hray] at htend
  have hbdd : BddBelow (Set.range (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change 0 ≤ format2Obj A₁ D₁ W₃ p q α M u v
    rw [format2Obj_def]
    have hn := hnum u v
    have hd := posSemidef_quad_add_one_pos hM.posSemidef (Sum.elim u v)
    have huD : 0 ≤ u ⬝ᵥ D₁ *ᵥ u := by
      simpa only [star_trivial] using hD₁.posSemidef.dotProduct_mulVec_nonneg u
    linarith [div_nonneg hn hd.le]
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [← format2Obj_zero_left A₁ D₁ W₃ p q α M (t • z), probOptVal_def]
  exact csInf_le hbdd ⟨(0, t • z), rfl⟩

/-- **Lemma 2 (`13-03-26.tex:457`)**: if `\lambda^* < \lambda_{\min}(W_3, M_3)` in
Eq. (22), then `\lambda^*` is attained on `\mathbb{R}^k \times \mathbb{R}^s`. -/
theorem lemma2_attained_of_optVal_lt {k s : ℕ} (hs : 0 < s)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef)
    {W₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    {M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ} (hM : M.PosDef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α)
    (hlt : probOptVal (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) <
      Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr)) :
    IsProbAttained (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  set f : (Fin k → ℝ) × (Fin s → ℝ) → ℝ := fun uv ↦ format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2
  set M₃ : Matrix (Fin s) (Fin s) ℝ := M.submatrix Sum.inr Sum.inr
  have hM₃ : M₃.PosDef := hM.submatrix Sum.inr_injective
  set lamStar := probOptVal f
  set lam := Matrix.pencilMinEigenvalue W₃ M₃
  set c := (lamStar + lam) / 2
  have hlamStar_lt_c : lamStar < c := by dsimp only [c]; linarith
  have hc_lt_lam : c < lam := by dsimp only [c]; linarith
  have h0_le_lamStar : 0 ≤ lamStar := by
    refine zero_le_probOptVal fun ⟨u, v⟩ ↦ ?_
    change 0 ≤ format2Obj A₁ D₁ W₃ p q α M u v
    rw [format2Obj_def]
    have hn := hnum u v
    have hd := posSemidef_quad_add_one_pos hM.posSemidef (Sum.elim u v)
    have huD : 0 ≤ u ⬝ᵥ D₁ *ᵥ u := by
      simpa only [star_trivial] using hD₁.posSemidef.dotProduct_mulVec_nonneg u
    linarith [div_nonneg hn hd.le]
  have hc_pos : 0 < c := by linarith
  obtain ⟨cD, hcD, hD_low⟩ := quad_posDef_lower_bound hD₁
  obtain ⟨cM, hcM, hM_low⟩ := quad_posDef_lower_bound hM₃
  set Ru := Real.sqrt (c / cD) + 1
  have hRu_pos : 0 < Ru := by positivity
  set M₁ := M.submatrix Sum.inl Sum.inl
  set M₂ := M.submatrix Sum.inl Sum.inr
  set M₂' := M.submatrix Sum.inr Sum.inl
  set CA₁ := ∑ i : Fin k, ∑ j : Fin k, |A₁ i j|
  set Cp := ∑ i : Fin k, |p i|
  set Cq := ∑ j : Fin s, |q j|
  set CM₁ := ∑ i : Fin k, ∑ j : Fin k, |M₁ i j|
  set CM₂ := (∑ i : Fin k, ∑ j : Fin s, |M₂ i j|) + (∑ j : Fin s, ∑ i : Fin k, |M₂' j i|)
  set K_num := CA₁ * Ru ^ 2 + 2 * Cp * Ru + |α| + 2 * Cq
  set K_den := CM₁ * Ru ^ 2 + 1 + CM₂ * Ru
  set K_tot := K_num + c * K_den
  have hK_tot_nonneg : 0 ≤ K_tot := by
    dsimp only [K_tot, K_num, K_den, CA₁, Cp, Cq, CM₁, CM₂]; positivity
  set Rv := max 1 ((K_tot + 1) / ((lam - c) * cM)) + 1
  set R := max Ru Rv
  have hR_pos : 0 < R := lt_of_lt_of_le hRu_pos (le_max_left _ _)
  have houtside : ∀ uv : (Fin k → ℝ) × (Fin s → ℝ),
      uv ∉ Metric.closedBall (0 : (Fin k → ℝ) × (Fin s → ℝ)) R → c ≤ f uv := by
    intro ⟨u, v⟩ huv
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, not_le] at huv
    by_cases hu : Ru < ‖u‖
    · have h1 : c < cD * ‖u‖ ^ 2 := by
        have hsq : c / cD < ‖u‖ ^ 2 := by
          have : Real.sqrt (c / cD) < ‖u‖ := by dsimp only [Ru] at hu; linarith
          calc c / cD = Real.sqrt (c / cD) ^ 2 := (Real.sq_sqrt (div_nonneg hc_pos.le hcD.le)).symm
            _ < ‖u‖ ^ 2 := sq_lt_sq.mpr (by
                rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)]
                exact this)
        exact ((div_lt_iff₀ hcD).mp hsq).trans_eq (mul_comm _ _)
      have h2 : cD * ‖u‖ ^ 2 ≤ u ⬝ᵥ D₁ *ᵥ u := hD_low u
      have h3 : u ⬝ᵥ D₁ *ᵥ u ≤ f (u, v) := by
        dsimp only [f]; rw [format2Obj_def]
        have hn := hnum u v
        have hd := posSemidef_quad_add_one_pos hM.posSemidef (Sum.elim u v)
        linarith [div_nonneg hn hd.le]
      linarith
    · push Not at hu
      have hv : Rv < ‖v‖ := by
        rcases lt_max_iff.mp huv with h_u | h_v
        · linarith [le_max_left Ru Rv]
        · exact lt_of_le_of_lt (le_max_right Ru Rv) h_v
      have hv1 : 1 ≤ ‖v‖ := by
        have : 1 ≤ Rv := by
          dsimp only [Rv]; linarith [le_max_left (1 : ℝ) ((K_tot + 1) / ((lam - c) * cM))]
        linarith
      have hnum_err : v ⬝ᵥ W₃ *ᵥ v - K_num * ‖v‖ ≤
          u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := by
        have hA₁_b : |u ⬝ᵥ A₁ *ᵥ u| ≤ CA₁ * Ru ^ 2 := by
          calc |u ⬝ᵥ A₁ *ᵥ u| ≤ CA₁ * ‖u‖ * ‖u‖ := abs_bilinear_le_const_mul_norms A₁ u u
            _ = CA₁ * ‖u‖ ^ 2 := by ring
            _ ≤ CA₁ * Ru ^ 2 := mul_le_mul_of_nonneg_left
                (sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hRu_pos.le]; exact hu))
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        have hp_b : |p ⬝ᵥ u| ≤ Cp * Ru :=
          (abs_dotProduct_le_const_mul_norm p u).trans
            (mul_le_mul_of_nonneg_left hu (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        have hq_b : |q ⬝ᵥ v| ≤ Cq * ‖v‖ := abs_dotProduct_le_const_mul_norm q v
        have habs1 := abs_le.mp hA₁_b
        have habs2 := abs_le.mp hp_b
        have habs3 := abs_le.mp hq_b
        have hα_b := abs_le.mp (le_refl |α|)
        dsimp only [K_num]; nlinarith [sq_nonneg ‖v‖]
      have hden_err : (Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) + 1 ≤
          v ⬝ᵥ M₃ *ᵥ v + K_den * ‖v‖ := by
        rw [quad_sum_elim_blocks]
        have hM₁_b : |u ⬝ᵥ M₁ *ᵥ u| ≤ CM₁ * Ru ^ 2 := by
          calc |u ⬝ᵥ M₁ *ᵥ u| ≤ CM₁ * ‖u‖ * ‖u‖ := abs_bilinear_le_const_mul_norms M₁ u u
            _ = CM₁ * ‖u‖ ^ 2 := by ring
            _ ≤ CM₁ * Ru ^ 2 := mul_le_mul_of_nonneg_left
                (sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hRu_pos.le]; exact hu))
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        have hM₂_b : |u ⬝ᵥ M₂ *ᵥ v| + |v ⬝ᵥ M₂' *ᵥ u| ≤ CM₂ * Ru * ‖v‖ := by
          have b1 := abs_bilinear_le_const_mul_norms M₂ u v
          have b2 := abs_bilinear_le_const_mul_norms M₂' v u
          have c1 : (∑ i, ∑ j, |M₂ i j|) * ‖u‖ * ‖v‖ ≤ (∑ i, ∑ j, |M₂ i j|) * Ru * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hu
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              (norm_nonneg v)
          have c2 : (∑ j, ∑ i, |M₂' j i|) * ‖v‖ * ‖u‖ ≤ (∑ j, ∑ i, |M₂' j i|) * Ru * ‖v‖ := by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hu
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              (norm_nonneg v)
          dsimp only [CM₂]; linarith
        have h1 := (abs_le.mp hM₁_b).2
        have h2 := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hM₂_b
        have hCM₁_nonneg : 0 ≤ CM₁ * Ru ^ 2 := by dsimp only [CM₁]; positivity
        have hsub : 0 ≤ CM₁ * Ru ^ 2 * (‖v‖ - 1) := mul_nonneg hCM₁_nonneg (sub_nonneg.mpr hv1)
        have hsub_exp : CM₁ * Ru ^ 2 * (‖v‖ - 1) = CM₁ * Ru ^ 2 * ‖v‖ - CM₁ * Ru ^ 2 := by ring
        have hrhs_exp : (CM₁ * Ru ^ 2 + 1 + CM₂ * Ru) * ‖v‖ =
            CM₁ * Ru ^ 2 * ‖v‖ + ‖v‖ + CM₂ * Ru * ‖v‖ := by ring
        dsimp only [K_den, M₁, M₂, M₂', M₃] at h1 h2 ⊢
        rw [hrhs_exp] at *; rw [hsub_exp] at hsub; linarith
      have hW₃_low : lam * (v ⬝ᵥ M₃ *ᵥ v) ≤ v ⬝ᵥ W₃ *ᵥ v :=
        hM₃.pencilMinEigenvalue_mul_le hW₃ v
      have hM₃_low : cM * ‖v‖ ^ 2 ≤ v ⬝ᵥ M₃ *ᵥ v := hM_low v
      have hgap : K_tot < (lam - c) * cM * ‖v‖ := by
        have hlc : 0 < (lam - c) * cM := mul_pos (by linarith) hcM
        have hv_gt : (K_tot + 1) / ((lam - c) * cM) < ‖v‖ := by
          have : max 1 ((K_tot + 1) / ((lam - c) * cM)) < ‖v‖ := by dsimp only [Rv] at hv; linarith
          exact lt_of_le_of_lt (le_max_right _ _) this
        have := (div_lt_iff₀ hlc).mp hv_gt; linarith
      have hnum_ge_cden :
          c * ((Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) + 1) ≤
            u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := by
        have hquad_ge : K_tot * ‖v‖ ≤ (lam - c) * (v ⬝ᵥ M₃ *ᵥ v) := by
          calc K_tot * ‖v‖ ≤ ((lam - c) * cM * ‖v‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right hgap.le (norm_nonneg v)
            _ = (lam - c) * (cM * ‖v‖ ^ 2) := by ring
            _ ≤ (lam - c) * (v ⬝ᵥ M₃ *ᵥ v) := mul_le_mul_of_nonneg_left hM₃_low (by linarith)
        dsimp only [K_tot] at hquad_ge; nlinarith
      have hden_pos := posSemidef_quad_add_one_pos hM.posSemidef (Sum.elim u v)
      have hfrac : c ≤ (u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) /
          ((Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) + 1) := (le_div_iff₀ hden_pos).mpr hnum_ge_cden
      have huD_nonneg : 0 ≤ u ⬝ᵥ D₁ *ᵥ u := by
        simpa only [star_trivial] using hD₁.posSemidef.dotProduct_mulVec_nonneg u
      dsimp only [f]; rw [format2Obj_def]; linarith
  have hcomp : IsCompact (Metric.closedBall (0 : (Fin k → ℝ) × (Fin s → ℝ)) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : (Fin k → ℝ) × (Fin s → ℝ)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨x₀, _, hx₀_min⟩ :=
    hcomp.exists_isMinOn hne (format2Obj_continuous A₁ D₁ W₃ p q α hM).continuousOn
  dsimp only [f]; rw [isProbAttained_iff]
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : (Fin k → ℝ) × (Fin s → ℝ)) R
  · exact hx₀_min hy
  · have h_x₀_le_c : f x₀ ≤ c := by
      by_contra hgt; push Not at hgt
      have h_all_ge : ∀ z : (Fin k → ℝ) × (Fin s → ℝ), c ≤ f z := fun z ↦ by
        by_cases hz : z ∈ Metric.closedBall (0 : (Fin k → ℝ) × (Fin s → ℝ)) R
        · exact le_of_lt (lt_of_lt_of_le hgt (hx₀_min hz))
        · exact houtside z hz
      have hc_le_lamStar : c ≤ lamStar := by
        dsimp only [lamStar]; rw [probOptVal_def]
        refine le_csInf (Set.range_nonempty f) ?_
        rintro _ ⟨z, rfl⟩; exact h_all_ge z
      linarith
    exact le_trans h_x₀_le_c (houtside y hy)

end BoundsAndLemma2

section Theorem3AndLemma3

/-- **Bordered principal submatrix inequality (line 486)**:
`\lambda_{\min}(\bar{H}, \bar{M}) \le \lambda_{\min}(W_3, M_3)` whenever `W₃` is symmetric and
`M₃` is positive definite (`0 < s`). -/
theorem hbar_pencilMinEigenvalue_le {s : ℕ} (hs : 0 < s)
    {W₃ M₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm) (hM₃ : M₃.PosDef)
    (q : Fin s → ℝ) (α : ℝ) :
    Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) ≤
      Matrix.pencilMinEigenvalue W₃ M₃ := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  rw [hbarMat_def, mbarMat_def]
  exact hM₃.pencilMinEigenvalue_blockBorder_le hW₃ q α

/-- **Theorem 3 (`13-03-26.tex:488`)**: if
`\lambda_{\min}(\bar{H}, \bar{M}) < \lambda_{\min}(W_3, M_3)`, then
`\lambda^* \le \lambda_{\min}(\bar{H}, \bar{M})` and `\lambda^*` is attained. -/
theorem theorem3_attained_of_hbar_lt {k s : ℕ} (hs : 0 < s)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef)
    {W₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    {M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ} (hM : M.PosDef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α)
    (hlt : Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
        (mbarMat (M.submatrix Sum.inr Sum.inr)) <
      Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr)) :
    probOptVal (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) ≤
      Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
        (mbarMat (M.submatrix Sum.inr Sum.inr)) ∧
    IsProbAttained (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  set M₃ : Matrix (Fin s) (Fin s) ℝ := M.submatrix Sum.inr Sum.inr
  have hM₃ : M₃.PosDef := hM.submatrix Sum.inr_injective
  have hHbar_symm : (hbarMat W₃ q α).IsSymm := hbarMat_isSymm hW₃ q α
  have hMbar_pd : (mbarMat M₃).PosDef := mbarMat_posDef hM₃
  obtain ⟨vbar, hvbar⟩ := hMbar_pd.exists_isPencilEigenpair_pencilMinEigenvalue hHbar_symm
  let v : Fin s → ℝ := fun i ↦ vbar (Sum.inl i)
  let t : ℝ := vbar (Sum.inr ())
  have hvbar_eq : vbar = Sum.elim v (fun _ ↦ t) := by ext (i | ⟨⟩) <;> rfl
  have ht_ne : t ≠ 0 := by
    intro ht0
    have hv_ne : v ≠ 0 := by
      intro hv0; apply hvbar.ne_zero; rw [hvbar_eq, hv0, ht0]; ext (i | ⟨⟩) <;> rfl
    have hray := hvbar.eq_rayleigh_div_of_posDef hMbar_pd
    rw [hvbar_eq, hbarMat_def, mbarMat_def, Matrix.dotProduct_blockBorder_mulVec,
      Matrix.dotProduct_blockBorder_mulVec, ht0] at hray
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] at hray
    have hM₃_pos : 0 < v ⬝ᵥ M₃ *ᵥ v := by
      simpa only [star_trivial] using hM₃.dotProduct_mulVec_pos hv_ne
    have hge : Matrix.pencilMinEigenvalue W₃ M₃ ≤
        Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) := by
      rw [hbarMat_def, mbarMat_def, hray]
      exact (le_div_iff₀ hM₃_pos).mpr (hM₃.pencilMinEigenvalue_mul_le hW₃ v)
    linarith
  let vhat : Fin s → ℝ := t⁻¹ • v
  have hμ_eq : Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) =
      format2ZeroSlice W₃ q α M₃ vhat := by
    have hray := hvbar.eq_rayleigh_div_of_posDef hMbar_pd
    rw [hvbar_eq, hbarMat_def, mbarMat_def, Matrix.dotProduct_blockBorder_mulVec,
      Matrix.dotProduct_blockBorder_mulVec] at hray
    simp only [zero_dotProduct, mul_zero, add_zero, neg_dotProduct, mul_one] at hray
    rw [hbarMat_def, mbarMat_def, hray, format2ZeroSlice_def]
    have hW_quad : vhat ⬝ᵥ W₃ *ᵥ vhat = (t⁻¹) ^ 2 * (v ⬝ᵥ W₃ *ᵥ v) := by
      simp only [vhat, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have hM_quad : vhat ⬝ᵥ M₃ *ᵥ vhat = (t⁻¹) ^ 2 * (v ⬝ᵥ M₃ *ᵥ v) := by
      simp only [vhat, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have hq_lin : q ⬝ᵥ vhat = t⁻¹ * (q ⬝ᵥ v) := by
      simp only [vhat, dotProduct_smul, smul_eq_mul]
    rw [hW_quad, hM_quad, hq_lin]
    have hden_pos : 0 < v ⬝ᵥ M₃ *ᵥ v + t ^ 2 := by
      have : 0 ≤ v ⬝ᵥ M₃ *ᵥ v := by
        simpa only [star_trivial] using hM₃.posSemidef.dotProduct_mulVec_nonneg v
      nlinarith [sq_pos_of_ne_zero ht_ne]
    field_simp [ht_ne]; ring
  have hbdd : BddBelow (Set.range (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨u, w⟩, rfl⟩
    change 0 ≤ format2Obj A₁ D₁ W₃ p q α M u w
    rw [format2Obj_def]
    have hn := hnum u w
    have hd := posSemidef_quad_add_one_pos hM.posSemidef (Sum.elim u w)
    have huD : 0 ≤ u ⬝ᵥ D₁ *ᵥ u := by
      simpa only [star_trivial] using hD₁.posSemidef.dotProduct_mulVec_nonneg u
    linarith [div_nonneg hn hd.le]
  have hle : probOptVal (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) ≤
      Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) := by
    rw [hμ_eq, ← format2Obj_zero_left A₁ D₁ W₃ p q α M vhat, probOptVal_def]
    exact csInf_le hbdd ⟨(0, vhat), rfl⟩
  exact ⟨hle, lemma2_attained_of_optVal_lt hs hD₁ hW₃ p q α hM hnum (lt_of_le_of_lt hle hlt)⟩

/-- **Lemma 3 (line 554)**: when `\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)`
with `W₃, M₃ ≻ 0`, the quadratic numerator `vᵀ W₃ v - 2 qᵀ v + α` is strictly positive for all
`v ∈ ℝ^s`, and `0 < α - qᵀ (W₃⁻¹ q)`. -/
theorem lemma3_zero_slice_num_pos_of_hbar_eq {s : ℕ} (hs : 0 < s)
    {W₃ M₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.PosDef) (hM₃ : M₃.PosDef)
    (q : Fin s → ℝ) (α : ℝ)
    (heq : Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) =
      Matrix.pencilMinEigenvalue W₃ M₃) :
    (∀ v : Fin s → ℝ, 0 < v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
      0 < α - q ⬝ᵥ (W₃⁻¹ *ᵥ q) := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have hpos : 0 < Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) := by
    rw [heq]; exact hW₃.pencilMinEigenvalue_pos hM₃
  have hHbar_symm : (hbarMat W₃ q α).IsSymm := hbarMat_isSymm hW₃.isHermitian.isSymm q α
  have hMbar_pd : (mbarMat M₃).PosDef := mbarMat_posDef hM₃
  have hforall : ∀ v : Fin s → ℝ, 0 < v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := by
    intro v; by_contra hle; push Not at hle
    let vbar : Fin s ⊕ Unit → ℝ := Sum.elim v (fun _ ↦ 1)
    have hray := hMbar_pd.pencilMinEigenvalue_mul_le hHbar_symm vbar
    rw [hbarMat_def, mbarMat_def, Matrix.dotProduct_blockBorder_mulVec,
      Matrix.dotProduct_blockBorder_mulVec, ← hbarMat_def, ← mbarMat_def] at hray
    simp only [one_pow, mul_one, one_mul, zero_dotProduct, mul_zero, add_zero] at hray
    have hneg : 2 * -q ⬝ᵥ v = -2 * (q ⬝ᵥ v) := by rw [neg_dotProduct]; ring
    rw [hneg] at hray
    have hden_pos : 0 < v ⬝ᵥ M₃ *ᵥ v + 1 := posSemidef_quad_add_one_pos hM₃.posSemidef v
    have hmul_pos := mul_pos hpos hden_pos
    linarith
  refine ⟨hforall, ?_⟩
  have hW₃_det : IsUnit W₃.det := (Matrix.isUnit_iff_isUnit_det W₃).mp hW₃.isUnit
  have h1 := hforall (W₃⁻¹ *ᵥ q)
  have hW_inv : W₃ *ᵥ (W₃⁻¹ *ᵥ q) = q := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W₃ hW₃_det, Matrix.one_mulVec]
  rw [hW_inv, dotProduct_comm (W₃⁻¹ *ᵥ q) q] at h1
  linarith

/-- **Lemma 3 (diagonal form, line 556)**: when `W₃ = diagonal γ` (`γ_i > 0`), `M₃ ≻ 0`, and
`\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)`, the global minimum of
`h₂(v) = vᵀ W₃ v - 2 qᵀ v + α` is strictly positive and `\sum_{i=1}^s q_i^2 / \gamma_i < \alpha`. -/
theorem lemma3_alpha_gt_sum_sq_div_of_hbar_eq {s : ℕ} (hs : 0 < s)
    {γ : Fin s → ℝ} (hγ : ∀ i : Fin s, 0 < γ i)
    {M₃ : Matrix (Fin s) (Fin s) ℝ} (hM₃ : M₃.PosDef) (q : Fin s → ℝ) (α : ℝ)
    (heq : Matrix.pencilMinEigenvalue (hbarMat (Matrix.diagonal γ) q α) (mbarMat M₃) =
      Matrix.pencilMinEigenvalue (Matrix.diagonal γ) M₃) :
    0 < probOptVal (fun v : Fin s → ℝ ↦
        v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
      ∑ i : Fin s, (q i) ^ 2 / γ i < α := by
  have hW₃ : (Matrix.diagonal γ).PosDef := Matrix.posDef_diagonal_iff.mpr hγ
  have hforall := (lemma3_zero_slice_num_pos_of_hbar_eq hs hW₃ hM₃ q α heq).1
  let v₀ : Fin s → ℝ := fun i ↦ q i / γ i
  have hmin : IsMinOn (fun v : Fin s → ℝ ↦ v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (q ⬝ᵥ v) + α)
      Set.univ v₀ := by
    intro v _
    change v₀ ⬝ᵥ (Matrix.diagonal γ) *ᵥ v₀ - 2 * (q ⬝ᵥ v₀) + α ≤
      v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (q ⬝ᵥ v) + α
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hdiff :
        ((∑ i : Fin s, v i * (γ i * v i)) - 2 * (∑ i : Fin s, q i * v i) + α) -
          ((∑ i : Fin s, v₀ i * (γ i * v₀ i)) - 2 * (∑ i : Fin s, q i * v₀ i) + α) =
          ∑ i : Fin s, γ i * (v i - v₀ i) ^ 2 := by
      have h1 : (∑ i : Fin s, v i * (γ i * v i)) - (∑ i : Fin s, v₀ i * (γ i * v₀ i)) =
          ∑ i : Fin s, (v i * (γ i * v i) - v₀ i * (γ i * v₀ i)) :=
        (Finset.sum_sub_distrib _ _).symm
      have h2 : 2 * (∑ i : Fin s, q i * v i) - 2 * (∑ i : Fin s, q i * v₀ i) =
          ∑ i : Fin s, 2 * (q i * v i - q i * v₀ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hsub :
          ((∑ i : Fin s, v i * (γ i * v i)) - 2 * (∑ i : Fin s, q i * v i) + α) -
            ((∑ i : Fin s, v₀ i * (γ i * v₀ i)) - 2 * (∑ i : Fin s, q i * v₀ i) + α) =
            ((∑ i : Fin s, v i * (γ i * v i)) - (∑ i : Fin s, v₀ i * (γ i * v₀ i))) -
              (2 * (∑ i : Fin s, q i * v i) - 2 * (∑ i : Fin s, q i * v₀ i)) := by ring
      rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hγi : γ i ≠ 0 := (hγ i).ne'
      dsimp only [v₀]
      field_simp [hγi]
      ring
    have hnonneg : 0 ≤ ∑ i : Fin s, γ i * (v i - v₀ i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i).le (sq_nonneg _)
    rw [← sub_nonneg, hdiff]
    exact hnonneg
  have hv₀_pos : 0 < v₀ ⬝ᵥ (Matrix.diagonal γ) *ᵥ v₀ - 2 * (q ⬝ᵥ v₀) + α := hforall v₀
  have hval : v₀ ⬝ᵥ (Matrix.diagonal γ) *ᵥ v₀ - 2 * (q ⬝ᵥ v₀) + α =
      α - ∑ i : Fin s, (q i) ^ 2 / γ i := by
    simp only [v₀, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    have h1 : ∑ i : Fin s, (q i / γ i) * (γ i * (q i / γ i)) =
        ∑ i : Fin s, (q i) ^ 2 / γ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hγi : γ i ≠ 0 := (hγ i).ne'
      field_simp [hγi]
    have h2 : ∑ i : Fin s, 2 * (q i * (q i / γ i)) =
        2 * ∑ i : Fin s, (q i) ^ 2 / γ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, h2]
    ring
  rw [probOptVal_eq_of_isMinOn hmin]
  exact ⟨hv₀_pos, by linarith⟩

end Theorem3AndLemma3

end Papers.arxiv_2610_22880
