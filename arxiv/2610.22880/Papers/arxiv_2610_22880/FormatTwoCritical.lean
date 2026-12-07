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

public import Papers.arxiv_2610_22880.FormatTwoBounds

/-!
# Critical Format 2 (Eq. (22)) Analysis: Lemma 4, Theorem 4, and Corollary 1

Formalizes the critical boundary case `\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)`
of Eq. (22) in Section 3 of *Solving the Tikhonov Regularization of the Total Least Squares
Problem by matrix simultaneous diagonalization via congruence* (`arXiv:2610.22880`), together with
the spectral Schur-gap nondegeneracy predicate `IsZeroSliceStrictlyAboveMin` and the sharp
repaired statements of Lemma 4, Theorem 4, and Corollary 1.

## Main declarations

- `Papers.arxiv_2610_22880.IsZeroSliceStrictlyAboveMin`,
  `Papers.arxiv_2610_22880.isZeroSliceStrictlyAboveMin_def`,
  `Papers.arxiv_2610_22880.isZeroSliceStrictlyAboveMin_iff_schurGap_pos`: nondegeneracy
  condition ensuring the zero-`u` slice never attains `\lambda_{\min}(W_3, M_3)`, characterized
  equivalently by positivity of the spectral Schur gap.
- `Papers.arxiv_2610_22880.lemma4_zero_slice_optVal_and_not_attained`: repaired Lemma 4.
- `Papers.arxiv_2610_22880.theorem4_attained_properties`: repaired Theorem 4,
  establishing `u^* \ne 0`, `\lambda_{\min}(\hat{H}, \hat{M}) < \lambda^*`, and
  `\lambda^* \le \lambda_{\min}(\bar{H}, \bar{M})`.
- `Papers.arxiv_2610_22880.corollary1_not_attained_of_pencils_eq`: repaired Corollary 1
  (line 671).

## Source correspondence

Corresponds to `13-03-26.tex`, Section 3, lines 571–675.

## Formalization Notes

See `README.md#formalization-notes` for counterexamples and details on the omitted
`IsZeroSliceStrictlyAboveMin` hypothesis in Lemma 4, Theorem 4,
and Corollary 1, and the non-strict upper bound `\lambda^* \le \lambda_{\min}(\bar{H}, \bar{M})`
in Theorem 4.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2610_22880

section Lemma4AndTheorem4

/-- Nondegeneracy predicate ensuring the zero-`u` fractional slice never attains
`\lambda_{\min}(W_3, M_3)`: `format2ZeroSlice W₃ q α M₃ v > pencilMinEigenvalue W₃ M₃` for every
`v : Fin s → ℝ`. -/
def IsZeroSliceStrictlyAboveMin {s : ℕ} (W₃ : Matrix (Fin s) (Fin s) ℝ) (q : Fin s → ℝ)
    (α : ℝ) (M₃ : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ v : Fin s → ℝ, Matrix.pencilMinEigenvalue W₃ M₃ < format2ZeroSlice W₃ q α M₃ v

/-- Definitional expansion of `IsZeroSliceStrictlyAboveMin`. -/
theorem isZeroSliceStrictlyAboveMin_def {s : ℕ} (W₃ : Matrix (Fin s) (Fin s) ℝ) (q : Fin s → ℝ)
    (α : ℝ) (M₃ : Matrix (Fin s) (Fin s) ℝ) :
    IsZeroSliceStrictlyAboveMin W₃ q α M₃ =
      ∀ v : Fin s → ℝ, Matrix.pencilMinEigenvalue W₃ M₃ < format2ZeroSlice W₃ q α M₃ v := by
  unfold IsZeroSliceStrictlyAboveMin; rfl

/-- **Spectral Schur-gap characterization** of `IsZeroSliceStrictlyAboveMin`: when
`\lambda_{\min}(\bar{H}, \bar{M}) = \mu := \lambda_{\min}(W_3, M_3)` and `N` simultaneously
congruence-diagonalizes `(W₃, M₃)` as `Nᵀ * M₃ * N = 1` and `Nᵀ * W₃ * N = diagonal η` with
`\bar{q} = Nᵀ *ᵥ q`, `IsZeroSliceStrictlyAboveMin W₃ q α M₃` holds if and only if the spectral
Schur gap `\alpha - \mu - \sum_{\eta_i > \mu} \bar{q}_i^2 / (\eta_i - \mu)` is strictly
positive. -/
theorem isZeroSliceStrictlyAboveMin_iff_schurGap_pos {s : ℕ} (hs : 0 < s)
    {W₃ M₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm) (hM₃ : M₃.PosDef)
    (q : Fin s → ℝ) (α : ℝ)
    (heq : Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) =
      Matrix.pencilMinEigenvalue W₃ M₃)
    {N : Matrix (Fin s) (Fin s) ℝ} (hN : IsUnit N) {η : Fin s → ℝ}
    (hNM : Nᵀ * M₃ * N = 1) (hNW : Nᵀ * W₃ * N = Matrix.diagonal η) :
    IsZeroSliceStrictlyAboveMin W₃ q α M₃ ↔
      0 < α - Matrix.pencilMinEigenvalue W₃ M₃ -
        ∑ i ∈ Finset.univ.filter (fun i ↦ Matrix.pencilMinEigenvalue W₃ M₃ < η i),
          ((Nᵀ *ᵥ q) i) ^ 2 / (η i - Matrix.pencilMinEigenvalue W₃ M₃) := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  set μ := Matrix.pencilMinEigenvalue W₃ M₃
  set qbar : Fin s → ℝ := Nᵀ *ᵥ q
  have hμ_diag : μ = Finset.univ.inf' Finset.univ_nonempty η := by
    have h1 : (1 : Matrix (Fin s) (Fin s) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) :=
      Matrix.diagonal_one.symm
    have hcongr := hM₃.pencilMinEigenvalue_congr hW₃ hN
    rw [hNW, hNM, h1, Matrix.pencilMinEigenvalue_diagonal _ _ (fun _ ↦ zero_lt_one)] at hcongr
    simpa [μ] using hcongr.symm
  have hμ_le : ∀ i : Fin s, μ ≤ η i := fun i ↦ by
    rw [hμ_diag]; exact Finset.inf'_le _ (Finset.mem_univ i)
  have hHbar_symm : (hbarMat W₃ q α).IsSymm := hbarMat_isSymm hW₃ q α
  have hMbar_pd : (mbarMat M₃).PosDef := mbarMat_posDef hM₃
  have hslice_ge_μ : ∀ v : Fin s → ℝ, μ ≤ format2ZeroSlice W₃ q α M₃ v := by
    intro v
    let vbar : Fin s ⊕ Unit → ℝ := Sum.elim v (fun _ ↦ 1)
    have hray := hMbar_pd.pencilMinEigenvalue_mul_le hHbar_symm vbar
    rw [heq, hbarMat_def, mbarMat_def, Matrix.dotProduct_blockBorder_mulVec,
      Matrix.dotProduct_blockBorder_mulVec] at hray
    simp only [one_pow, mul_one, one_mul, zero_dotProduct, mul_zero, add_zero,
      neg_dotProduct] at hray
    have hden_pos := posSemidef_quad_add_one_pos hM₃.posSemidef v
    rw [format2ZeroSlice_def]
    exact (le_div_iff₀ hden_pos).mpr (by linarith)
  have hcongr_num : ∀ z : Fin s → ℝ,
      (N *ᵥ z) ⬝ᵥ W₃ *ᵥ (N *ᵥ z) - 2 * (q ⬝ᵥ (N *ᵥ z)) + α -
          μ * ((N *ᵥ z) ⬝ᵥ M₃ *ᵥ (N *ᵥ z) + 1) =
        (∑ i : Fin s, ((η i - μ) * (z i) ^ 2 - 2 * qbar i * z i)) + (α - μ) := by
    intro z
    have hW_z : (N *ᵥ z) ⬝ᵥ W₃ *ᵥ (N *ᵥ z) = z ⬝ᵥ Matrix.diagonal η *ᵥ z := by
      calc (N *ᵥ z) ⬝ᵥ W₃ *ᵥ (N *ᵥ z)
        _ = ((Nᵀ)ᵀ *ᵥ z) ⬝ᵥ W₃ *ᵥ (N *ᵥ z) := by rw [Matrix.transpose_transpose]
        _ = (z ᵥ* Nᵀ) ⬝ᵥ W₃ *ᵥ (N *ᵥ z) := by rw [Matrix.mulVec_transpose]
        _ = z ⬝ᵥ Nᵀ *ᵥ (W₃ *ᵥ (N *ᵥ z)) := (Matrix.dotProduct_mulVec z Nᵀ _).symm
        _ = z ⬝ᵥ ((Nᵀ * W₃ * N) *ᵥ z) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = z ⬝ᵥ Matrix.diagonal η *ᵥ z := by rw [hNW]
    have hM_z : (N *ᵥ z) ⬝ᵥ M₃ *ᵥ (N *ᵥ z) = z ⬝ᵥ z := by
      calc (N *ᵥ z) ⬝ᵥ M₃ *ᵥ (N *ᵥ z)
        _ = ((Nᵀ)ᵀ *ᵥ z) ⬝ᵥ M₃ *ᵥ (N *ᵥ z) := by rw [Matrix.transpose_transpose]
        _ = (z ᵥ* Nᵀ) ⬝ᵥ M₃ *ᵥ (N *ᵥ z) := by rw [Matrix.mulVec_transpose]
        _ = z ⬝ᵥ Nᵀ *ᵥ (M₃ *ᵥ (N *ᵥ z)) := (Matrix.dotProduct_mulVec z Nᵀ _).symm
        _ = z ⬝ᵥ ((Nᵀ * M₃ * N) *ᵥ z) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = z ⬝ᵥ z := by rw [hNM, Matrix.one_mulVec]
    have hq_z : q ⬝ᵥ (N *ᵥ z) = qbar ⬝ᵥ z := by
      calc q ⬝ᵥ (N *ᵥ z)
        _ = (q ᵥ* N) ⬝ᵥ z := Matrix.dotProduct_mulVec q N z
        _ = (Nᵀ *ᵥ q) ⬝ᵥ z := by rw [Matrix.mulVec_transpose]
        _ = qbar ⬝ᵥ z := rfl
    rw [hW_z, hM_z, hq_z]
    simp only [dotProduct, Matrix.mulVec_diagonal, mul_add, mul_one, Finset.mul_sum]
    have hsum_id : ∑ i : Fin s, (z i * (η i * z i) - 2 * (qbar i * z i) - μ * (z i * z i)) =
        ∑ i : Fin s, ((η i - μ) * (z i) ^ 2 - 2 * qbar i * z i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Finset.sum_sub_distrib] at hsum_id ⊢
    linarith
  have hqbar_zero : ∀ i : Fin s, η i = μ → qbar i = 0 := by
    intro i hi
    by_contra hqi
    let t : ℝ := (α - μ + 1) / (2 * qbar i)
    let z : Fin s → ℝ := fun j ↦ if j = i then t else 0
    have hge := hslice_ge_μ (N *ᵥ z)
    rw [format2ZeroSlice_def] at hge
    have hden_pos := posSemidef_quad_add_one_pos hM₃.posSemidef (N *ᵥ z)
    have hnum_ge : 0 ≤ (N *ᵥ z) ⬝ᵥ W₃ *ᵥ (N *ᵥ z) - 2 * (q ⬝ᵥ (N *ᵥ z)) + α -
        μ * ((N *ᵥ z) ⬝ᵥ M₃ *ᵥ (N *ᵥ z) + 1) := by
      have := (le_div_iff₀ hden_pos).mp hge; linarith
    rw [hcongr_num] at hnum_ge
    have hsum_eq : (∑ j : Fin s, ((η j - μ) * (z j) ^ 2 - 2 * qbar j * z j)) =
        -2 * qbar i * t := by simp [z, hi]
    rw [hsum_eq] at hnum_ge
    have h2q : 2 * qbar i ≠ 0 := mul_ne_zero two_ne_zero hqi
    have ht_cancel : 2 * qbar i * t = α - μ + 1 := mul_div_cancel₀ _ h2q
    linarith
  set Spos := Finset.univ.filter (fun i : Fin s ↦ μ < η i)
  have hcomplete : ∀ z : Fin s → ℝ,
      (∑ i : Fin s, ((η i - μ) * (z i) ^ 2 - 2 * qbar i * z i)) + (α - μ) =
        (∑ i ∈ Spos, (η i - μ) * (z i - qbar i / (η i - μ)) ^ 2) +
          (α - μ - ∑ i ∈ Spos, (qbar i) ^ 2 / (η i - μ)) := by
    intro z
    have hsplit : (∑ i : Fin s, ((η i - μ) * (z i) ^ 2 - 2 * qbar i * z i)) =
        ∑ i ∈ Spos, ((η i - μ) * (z i) ^ 2 - 2 * qbar i * z i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ μ < η i)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ ¬ μ < η i),
          ((η i - μ) * (z i) ^ 2 - 2 * qbar i * z i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : ¬ μ < η i := (Finset.mem_filter.mp hi).2
        have heq_i : η i = μ := le_antisymm (le_of_not_gt hnot) (hμ_le i)
        simp [heq_i, hqbar_zero i heq_i]
      rw [hzero, add_zero]
    rw [hsplit]
    have hterm : ∀ i ∈ Spos,
        (η i - μ) * (z i) ^ 2 - 2 * qbar i * z i =
          (η i - μ) * (z i - qbar i / (η i - μ)) ^ 2 - (qbar i) ^ 2 / (η i - μ) := by
      intro i hi
      have hpos_i : 0 < η i - μ := sub_pos.mpr (Finset.mem_filter.mp hi).2
      field_simp [hpos_i.ne']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    ring
  rw [isZeroSliceStrictlyAboveMin_def]
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN
  refine ⟨fun hstrict ↦ ?_, fun hgap v ↦ ?_⟩
  · let z₀ : Fin s → ℝ := fun i ↦ if μ < η i then qbar i / (η i - μ) else 0
    have h1 := hstrict (N *ᵥ z₀)
    rw [format2ZeroSlice_def] at h1
    have hden_pos := posSemidef_quad_add_one_pos hM₃.posSemidef (N *ᵥ z₀)
    have hnum_pos : 0 < (N *ᵥ z₀) ⬝ᵥ W₃ *ᵥ (N *ᵥ z₀) - 2 * (q ⬝ᵥ (N *ᵥ z₀)) + α -
        μ * ((N *ᵥ z₀) ⬝ᵥ M₃ *ᵥ (N *ᵥ z₀) + 1) := by
      have := (lt_div_iff₀ hden_pos).mp h1; linarith
    rw [hcongr_num, hcomplete] at hnum_pos
    have hsq0 : ∑ i ∈ Spos, (η i - μ) * (z₀ i - qbar i / (η i - μ)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hlt_i : μ < η i := (Finset.mem_filter.mp hi).2
      simp [z₀, hlt_i]
    rw [hsq0, zero_add] at hnum_pos
    exact hnum_pos
  · let z : Fin s → ℝ := N⁻¹ *ᵥ v
    have hv_eq : v = N *ᵥ z := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN_det, Matrix.one_mulVec]
    have hden_pos := posSemidef_quad_add_one_pos hM₃.posSemidef v
    rw [format2ZeroSlice_def, lt_div_iff₀ hden_pos]
    suffices hpos_diff : 0 < v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α - μ * (v ⬝ᵥ M₃ *ᵥ v + 1) by
      linarith
    rw [hv_eq, hcongr_num, hcomplete]
    have hsq_nonneg : 0 ≤ ∑ i ∈ Spos, (η i - μ) * (z i - qbar i / (η i - μ)) ^ 2 := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hpos_i : 0 < η i - μ := sub_pos.mpr (Finset.mem_filter.mp hi).2
      exact mul_nonneg hpos_i.le (sq_nonneg _)
    linarith

/-- **Repaired Lemma 4 (`13-03-26.tex:585`)**: when
`\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)`, the zero-`u` fractional slice has
infimum equal to `\lambda_{\min}(\bar{H}, \bar{M})`, and under `IsZeroSliceStrictlyAboveMin`
(equivalently positive spectral Schur gap) this infimum is not attained. -/
theorem lemma4_zero_slice_optVal_and_not_attained {s : ℕ} (hs : 0 < s)
    {W₃ M₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm) (hM₃ : M₃.PosDef)
    (q : Fin s → ℝ) (α : ℝ)
    (heq : Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) =
      Matrix.pencilMinEigenvalue W₃ M₃) :
    probOptVal (format2ZeroSlice W₃ q α M₃) =
        Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) ∧
      (IsZeroSliceStrictlyAboveMin W₃ q α M₃ →
        ¬ IsProbAttained (format2ZeroSlice W₃ q α M₃)) := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  set μ := Matrix.pencilMinEigenvalue W₃ M₃
  have hHbar_symm : (hbarMat W₃ q α).IsSymm := hbarMat_isSymm hW₃ q α
  have hMbar_pd : (mbarMat M₃).PosDef := mbarMat_posDef hM₃
  have hlow : ∀ v : Fin s → ℝ, μ ≤ format2ZeroSlice W₃ q α M₃ v := by
    intro v
    let vbar : Fin s ⊕ Unit → ℝ := Sum.elim v (fun _ ↦ 1)
    have hray := hMbar_pd.pencilMinEigenvalue_mul_le hHbar_symm vbar
    rw [heq, hbarMat_def, mbarMat_def, Matrix.dotProduct_blockBorder_mulVec,
      Matrix.dotProduct_blockBorder_mulVec] at hray
    simp only [one_pow, mul_one, one_mul, zero_dotProduct, mul_zero, add_zero,
      neg_dotProduct] at hray
    have hden_pos := posSemidef_quad_add_one_pos hM₃.posSemidef v
    rw [format2ZeroSlice_def]
    exact (le_div_iff₀ hden_pos).mpr (by linarith)
  have hbdd : BddBelow (Set.range (format2ZeroSlice W₃ q α M₃)) := by
    refine ⟨μ, ?_⟩
    rintro _ ⟨v, rfl⟩; exact hlow v
  obtain ⟨z, hz⟩ := hM₃.exists_isPencilEigenpair_pencilMinEigenvalue hW₃
  have hray_z := hz.eq_rayleigh_div_of_posDef hM₃
  have htend := tendsto_zero_slice_rayleigh W₃ q α hM₃ hz.ne_zero
  rw [← hray_z] at htend
  have hle_μ : probOptVal (format2ZeroSlice W₃ q α M₃) ≤ μ := by
    dsimp only [μ]
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [probOptVal_def]; exact csInf_le hbdd ⟨t • z, rfl⟩
  have hopt : probOptVal (format2ZeroSlice W₃ q α M₃) =
      Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) := by
    rw [heq]
    refine le_antisymm hle_μ ?_
    rw [probOptVal_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩; exact hlow v
  refine ⟨hopt, fun hstrict hatt ↦ ?_⟩
  rw [isProbAttained_iff] at hatt
  obtain ⟨v₀, hv₀⟩ := hatt
  have hmin_eq := probOptVal_eq_of_isMinOn hv₀
  have hlt := hstrict v₀
  linarith

/-- **Repaired Theorem 4 (`13-03-26.tex:619`)**: suppose
`\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)` and `IsZeroSliceStrictlyAboveMin`.
If Eq. (22) is attained at `(u^*, v^*)`, then `u^* \ne 0` and
`\lambda_{\min}(\hat{H}, \hat{M}) < \lambda^* \le \lambda_{\min}(\bar{H}, \bar{M})`. -/
theorem theorem4_attained_properties {k s : ℕ} (hs : 0 < s)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hA₁ : A₁.IsSymm) (hD₁ : D₁.PosDef)
    {W₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    {M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ} (hM : M.PosDef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α)
    (heq : Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
        (mbarMat (M.submatrix Sum.inr Sum.inr)) =
      Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr))
    (hstrict : IsZeroSliceStrictlyAboveMin W₃ q α (M.submatrix Sum.inr Sum.inr))
    {uStar : Fin k → ℝ} {vStar : Fin s → ℝ}
    (hmin : IsMinOn (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) Set.univ (uStar, vStar)) :
    uStar ≠ 0 ∧
      Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) <
        probOptVal (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
          format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) ∧
      probOptVal (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
          format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) ≤
        Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
          (mbarMat (M.submatrix Sum.inr Sum.inr)) := by
  set f : (Fin k → ℝ) × (Fin s → ℝ) → ℝ := fun uv ↦ format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2
  set M₃ : Matrix (Fin s) (Fin s) ℝ := M.submatrix Sum.inr Sum.inr
  have hlamStar_eq : probOptVal f = f (uStar, vStar) := probOptVal_eq_of_isMinOn hmin
  have hupper : probOptVal f ≤ Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat M₃) := by
    rw [heq]; exact format2_probOptVal_le_pencilMinEigenvalue hs A₁ hD₁ hW₃ p q α hM hnum
  have hu_ne : uStar ≠ 0 := by
    intro hu0
    have hval : probOptVal f = format2ZeroSlice W₃ q α M₃ vStar := by
      rw [hlamStar_eq]; dsimp only [f]; rw [hu0, format2Obj_zero_left]
    have hlt := hstrict vStar
    linarith
  have hD_pos : 0 < uStar ⬝ᵥ D₁ *ᵥ uStar := by
    simpa only [star_trivial] using hD₁.dotProduct_mulVec_pos hu_ne
  let ybar : (Fin k ⊕ Fin s) ⊕ Unit → ℝ := Sum.elim (Sum.elim uStar vStar) (fun _ ↦ 1)
  have hHhat_symm : (hhatMat A₁ W₃ p q α).IsSymm := hhatMat_isSymm hA₁ hW₃ p q α
  have hMhat_pd : (mhatMat M).PosDef := mhatMat_posDef hM
  have hray := hMhat_pd.pencilMinEigenvalue_mul_le hHhat_symm ybar
  rw [hhatMat_def, mhatMat_def, Matrix.dotProduct_blockBorder_mulVec,
    Matrix.dotProduct_blockBorder_mulVec, ← hhatMat_def, ← mhatMat_def] at hray
  simp only [one_pow, mul_one, one_mul, zero_dotProduct, mul_zero, add_zero, neg_dotProduct] at hray
  have hquad_H : (Sum.elim uStar vStar) ⬝ᵥ (Matrix.fromBlocks A₁ 0 0 W₃) *ᵥ (Sum.elim uStar vStar) +
      2 * -((Sum.elim p q) ⬝ᵥ (Sum.elim uStar vStar)) + α =
      uStar ⬝ᵥ A₁ *ᵥ uStar - 2 * (p ⬝ᵥ uStar) + vStar ⬝ᵥ W₃ *ᵥ vStar - 2 * (q ⬝ᵥ vStar) + α := by
    simp only [dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    ring
  rw [hquad_H] at hray
  have hden_pos := posSemidef_quad_add_one_pos hM.posSemidef (Sum.elim uStar vStar)
  have hhat_le_frac : Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) ≤
      (uStar ⬝ᵥ A₁ *ᵥ uStar - 2 * (p ⬝ᵥ uStar) + vStar ⬝ᵥ W₃ *ᵥ vStar - 2 * (q ⬝ᵥ vStar) + α) /
        ((Sum.elim uStar vStar) ⬝ᵥ M *ᵥ (Sum.elim uStar vStar) + 1) :=
    (le_div_iff₀ hden_pos).mpr hray
  have hlower : Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) < probOptVal f := by
    rw [hlamStar_eq]; dsimp only [f]; rw [format2Obj_def]; linarith
  exact ⟨hu_ne, hlower, hupper⟩

/-- **Repaired Corollary 1 (`13-03-26.tex:671`)**: under `IsZeroSliceStrictlyAboveMin`, if
`\lambda_{\min}(\hat{H}, \hat{M}) = \lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)`,
then Eq. (22) is not attained. -/
theorem corollary1_not_attained_of_pencils_eq {k s : ℕ} (hs : 0 < s)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hA₁ : A₁.IsSymm) (hD₁ : D₁.PosDef)
    {W₃ : Matrix (Fin s) (Fin s) ℝ} (hW₃ : W₃.IsSymm) (p : Fin k → ℝ) (q : Fin s → ℝ) (α : ℝ)
    {M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ} (hM : M.PosDef)
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α)
    (heq₁ : Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) =
      Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
        (mbarMat (M.submatrix Sum.inr Sum.inr)))
    (heq₂ : Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
        (mbarMat (M.submatrix Sum.inr Sum.inr)) =
      Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr))
    (hstrict : IsZeroSliceStrictlyAboveMin W₃ q α (M.submatrix Sum.inr Sum.inr)) :
    ¬ IsProbAttained (fun uv : (Fin k → ℝ) × (Fin s → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) := by
  intro hatt
  rw [isProbAttained_iff] at hatt
  obtain ⟨⟨uStar, vStar⟩, hmin⟩ := hatt
  obtain ⟨_, hlt, hle⟩ :=
    theorem4_attained_properties hs hA₁ hD₁ hW₃ p q α hM hnum heq₂ hstrict hmin
  linarith

end Lemma4AndTheorem4

end Papers.arxiv_2610_22880
