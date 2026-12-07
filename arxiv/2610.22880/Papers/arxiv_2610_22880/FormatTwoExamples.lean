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

public import Papers.arxiv_2610_22880.FormatTwoCritical

/-!
# Format 2 (Eq. (22)) Example, Counterexamples, and Non-Vacuity Witness

Formalizes Example 1 (`13-03-26.tex:677`) together with compiling counterexamples on genuine
matrix carriers (under all standing hypotheses) for the two Format 2 statement refinements in
`README.md#formalization-notes`, plus a non-diagonal joint non-vacuity witness for Theorem 3.

## Main declarations

- `Papers.arxiv_2610_22880.example1_format2_not_attained`: Example 1 (line 677), showing
  `\lambda^* = 1` is not attained while `IsZeroSliceStrictlyAboveMin` holds.
- `Papers.arxiv_2610_22880.counterexample_lemma4_and_theorem4_unrepaired`: counterexample under
  all standing hypotheses showing that omitting `IsZeroSliceStrictlyAboveMin` refutes Lemma 4,
  Theorem 4, and Corollary 1 (line 671).
- `Papers.arxiv_2610_22880.counterexample_theorem4_strict_upper_bound`: counterexample under
  all standing hypotheses and `IsZeroSliceStrictlyAboveMin` showing
  `\lambda^* = \lambda_{\min}(\bar{H}, \bar{M})` is attained with `u^* \ne 0`.
- `Papers.arxiv_2610_22880.witness_theorem3_joint_nonvacuity`: non-diagonal joint non-vacuity
  witness for Theorem 3.

## Source correspondence

Corresponds to `13-03-26.tex`, Section 3, lines 677–686, and
`README.md#formalization-notes` Sections 1 and 2.

## Formalization Notes

Documents the counterexamples for Sections 1 and 2 of `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2610_22880

section ExampleAndCounterexamples

/-- **Example 1 (line 677)**: for
`\inf_{(u, v) \in \mathbb{R}^2} \{(u^2 + v^2 + 2)/(u^2 + v^2 + 1) + u^2\}`,
`\lambda_{\min}(\hat{H}, \hat{M}) = \lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3)`
equals `1`, `IsZeroSliceStrictlyAboveMin` holds, `\lambda^* = 1`, and the infimum is not
attained. -/
theorem example1_format2_not_attained :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let p : Fin 1 → ℝ := 0
    let q : Fin 1 → ℝ := 0
    let α : ℝ := 2
    Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) = 1 ∧
      Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat (M.submatrix Sum.inr Sum.inr)) = 1 ∧
      Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) = 1 ∧
      IsZeroSliceStrictlyAboveMin W₃ q α (M.submatrix Sum.inr Sum.inr) ∧
      probOptVal (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) = 1 ∧
      ¬ IsProbAttained (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) := by
  dsimp only
  set A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set D₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set W₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  set p : Fin 1 → ℝ := 0
  set q : Fin 1 → ℝ := 0
  set α : ℝ := 2
  have hM₃_eq : M.submatrix Sum.inr Sum.inr = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [M, Matrix.one_apply]
  have hW₃_eig : Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) = 1 := by
    rw [hM₃_eq]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) :=
      Matrix.diagonal_one.symm
    change Matrix.pencilMinEigenvalue (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1
    rw [h1, Matrix.pencilMinEigenvalue_diagonal _ _ (fun _ ↦ zero_lt_one)]
    simp
  have hbar_eig : Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
      (mbarMat (M.submatrix Sum.inr Sum.inr)) = 1 := by
    rw [hM₃_eq]
    have hH : hbarMat W₃ q α =
        Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 2)) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i; fin_cases j; simp [hbarMat_def, W₃]
      · fin_cases i; simp [hbarMat_def, q]
      · fin_cases j; simp [hbarMat_def, q]
      · simp [hbarMat_def, α]
    have hM : mbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal (fun _ : Fin 1 ⊕ Unit ↦ (1 : ℝ)) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i; fin_cases j; simp [mbarMat_def]
      · fin_cases i; simp [mbarMat_def]
      · fin_cases j; simp [mbarMat_def]
      · simp [mbarMat_def]
    rw [hH, hM, Matrix.pencilMinEigenvalue_diagonal _ _ (fun _ ↦ zero_lt_one)]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (Sum.inl 0))).trans (by norm_num)
    · refine Finset.le_inf' _ _ fun x _ ↦ ?_
      rcases x with i | ⟨⟩ <;> norm_num
  have hhat_eig : Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) = 1 := by
    have hH : hhatMat A₁ W₃ p q α =
        Matrix.diagonal (Sum.elim (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 2)) := by
      ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩)
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks, A₁]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks]
      · fin_cases i; simp [hhatMat_def, p]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks, W₃]
      · fin_cases i; simp [hhatMat_def, q]
      · fin_cases j; simp [hhatMat_def, p]
      · fin_cases j; simp [hhatMat_def, q]
      · simp [hhatMat_def, α]
    have hM : mhatMat M = Matrix.diagonal (fun _ : (Fin 1 ⊕ Fin 1) ⊕ Unit ↦ (1 : ℝ)) := by
      ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩)
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; simp [mhatMat_def]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; simp [mhatMat_def]
      · fin_cases j; simp [mhatMat_def]
      · fin_cases j; simp [mhatMat_def]
      · simp [mhatMat_def]
    rw [hH, hM, Matrix.pencilMinEigenvalue_diagonal _ _ (fun _ ↦ zero_lt_one)]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (Sum.inl (Sum.inl 0)))).trans (by norm_num)
    · refine Finset.le_inf' _ _ fun x _ ↦ ?_
      rcases x with (i | i) | ⟨⟩ <;> norm_num
  have hstrict : IsZeroSliceStrictlyAboveMin W₃ q α (M.submatrix Sum.inr Sum.inr) := by
    rw [isZeroSliceStrictlyAboveMin_def, hW₃_eig]
    intro v
    rw [format2ZeroSlice_def, hM₃_eq]
    simp only [W₃, q, α, Matrix.one_mulVec, Fin.sum_univ_one, dotProduct, Pi.zero_apply, zero_mul,
      mul_zero, sub_zero]
    have hv0 : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hnum : ∀ (u v : Fin 1 → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := by
    intro u v
    simp only [A₁, W₃, p, q, α, Matrix.one_mulVec, Fin.sum_univ_one, dotProduct, Pi.zero_apply,
      zero_mul, mul_zero, sub_zero]
    nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (v 0)]
  have hnot_att := corollary1_not_attained_of_pencils_eq zero_lt_one Matrix.isSymm_one
    Matrix.PosDef.one Matrix.isSymm_one p q α Matrix.PosDef.one hnum (by rw [hhat_eig, hbar_eig])
    (by rw [hbar_eig, hW₃_eig]) hstrict
  have hval : probOptVal (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := format2_probOptVal_le_pencilMinEigenvalue zero_lt_one A₁ Matrix.PosDef.one
        Matrix.isSymm_one p q α Matrix.PosDef.one hnum
      rwa [hW₃_eig] at hle
    · rw [probOptVal_def]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨⟨u, v⟩, rfl⟩
      change 1 ≤ format2Obj A₁ D₁ W₃ p q α M u v
      rw [format2Obj_def]
      simp only [A₁, D₁, W₃, M, p, q, α, Matrix.one_mulVec, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Fin.sum_univ_one, dotProduct, Pi.zero_apply, zero_mul, mul_zero, sub_zero]
      have hu0 : 0 ≤ u 0 * u 0 := mul_self_nonneg (u 0)
      have hv0 : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
      have hden : 0 < u 0 * u 0 + v 0 * v 0 + 1 := by linarith
      have hfrac : 1 ≤ (u 0 * u 0 + v 0 * v 0 + 2) / (u 0 * u 0 + v 0 * v 0 + 1) :=
        (le_div_iff₀ hden).mpr (by linarith)
      linarith
  exact ⟨hhat_eig, hbar_eig, hW₃_eig, hstrict, hval, hnot_att⟩

/-- **Counterexample 1 (omitted nondegeneracy in Lemma 4, Theorem 4,
and Corollary 1)**: with `k = 1, s = 1`, `A₁ = D₁ = W₃ = M = 1`, `p = q = 0`, and `α = 1`, all
standing hypotheses hold and `\lambda_{\min}(\hat{H}, \hat{M}) = \lambda_{\min}(\bar{H}, \bar{M}) =
\lambda_{\min}(W_3, M_3) = 1`, yet:
1. `format2ZeroSlice W₃ q α M₃` is identically `1` and attains its minimum at `v = 0` (refuting
   the unqualified non-attainment claim of Lemma 4, `13-03-26.tex:585`); and
2. `format2Obj A₁ D₁ W₃ p q α M` is attained at `(u^*, v^*) = (0, 0)` with `u^* = 0` and
   `\lambda^* = 1 = \lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(\hat{H}, \hat{M})`
   (refuting the unqualified conclusions of Theorem 4, `13-03-26.tex:619`, and Corollary 1). -/
theorem counterexample_lemma4_and_theorem4_unrepaired :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let p : Fin 1 → ℝ := 0
    let q : Fin 1 → ℝ := 0
    let α : ℝ := 1
    A₁.PosSemidef ∧ D₁.PosDef ∧ W₃.PosDef ∧ M.PosDef ∧
      (∀ (u v : Fin 1 → ℝ),
        0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
      Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) = 1 ∧
      Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat (M.submatrix Sum.inr Sum.inr)) =
        Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) ∧
      IsMinOn (format2ZeroSlice W₃ q α (M.submatrix Sum.inr Sum.inr)) Set.univ 0 ∧
      IsMinOn (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) Set.univ (0, 0) ∧
      probOptVal (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) =
        Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
          (mbarMat (M.submatrix Sum.inr Sum.inr)) := by
  dsimp only
  set A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set D₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set W₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  set p : Fin 1 → ℝ := 0
  set q : Fin 1 → ℝ := 0
  set α : ℝ := 1
  have hnum : ∀ (u v : Fin 1 → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := fun u v ↦ by
    simp only [A₁, W₃, p, q, α, Matrix.one_mulVec, Fin.sum_univ_one, dotProduct, Pi.zero_apply,
      zero_mul, mul_zero, sub_zero]
    nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (v 0)]
  have hM₃_eq : M.submatrix Sum.inr Sum.inr = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [M, Matrix.one_apply]
  have hW₃_eig : Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) = 1 := by
    rw [hM₃_eq]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) :=
      Matrix.diagonal_one.symm
    change Matrix.pencilMinEigenvalue (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1
    rw [h1, Matrix.pencilMinEigenvalue_diagonal _ _ (fun _ ↦ zero_lt_one)]
    simp
  have hbar_eig : Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
      (mbarMat (M.submatrix Sum.inr Sum.inr)) = 1 := by
    rw [hM₃_eq]
    have hH : hbarMat W₃ q α = Matrix.diagonal (fun _ : Fin 1 ⊕ Unit ↦ (1 : ℝ)) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i; fin_cases j; simp [hbarMat_def, W₃]
      · fin_cases i; simp [hbarMat_def, q]
      · fin_cases j; simp [hbarMat_def, q]
      · simp [hbarMat_def, α]
    have hM : mbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal (fun _ : Fin 1 ⊕ Unit ↦ (1 : ℝ)) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i; fin_cases j; simp [mbarMat_def]
      · fin_cases i; simp [mbarMat_def]
      · fin_cases j; simp [mbarMat_def]
      · simp [mbarMat_def]
    rw [hH, hM, Matrix.pencilMinEigenvalue_diagonal _ _ (fun _ ↦ zero_lt_one)]
    simp
  have hhat_eig : Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) = 1 := by
    have hH : hhatMat A₁ W₃ p q α =
        Matrix.diagonal (fun _ : (Fin 1 ⊕ Fin 1) ⊕ Unit ↦ (1 : ℝ)) := by
      ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩)
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks, A₁]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks]
      · fin_cases i; simp [hhatMat_def, p]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks, W₃]
      · fin_cases i; simp [hhatMat_def, q]
      · fin_cases j; simp [hhatMat_def, p]
      · fin_cases j; simp [hhatMat_def, q]
      · simp [hhatMat_def, α]
    have hM : mhatMat M = Matrix.diagonal (fun _ : (Fin 1 ⊕ Fin 1) ⊕ Unit ↦ (1 : ℝ)) := by
      ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩)
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; simp [mhatMat_def]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; simp [mhatMat_def]
      · fin_cases j; simp [mhatMat_def]
      · fin_cases j; simp [mhatMat_def]
      · simp [mhatMat_def]
    rw [hH, hM, Matrix.pencilMinEigenvalue_diagonal _ _ (fun _ ↦ zero_lt_one)]
    simp
  have hslice_const : ∀ v : Fin 1 → ℝ,
      format2ZeroSlice W₃ q α (M.submatrix Sum.inr Sum.inr) v = 1 := by
    intro v
    rw [format2ZeroSlice_def, hM₃_eq]
    simp only [W₃, q, α, Matrix.one_mulVec, Fin.sum_univ_one, dotProduct, Pi.zero_apply, zero_mul,
      mul_zero, sub_zero]
    exact div_self (by nlinarith [mul_self_nonneg (v 0)])
  have hslice_min : IsMinOn (format2ZeroSlice W₃ q α (M.submatrix Sum.inr Sum.inr)) Set.univ 0 := by
    intro v _; simp [hslice_const]
  have hobj_min : IsMinOn (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) Set.univ (0, 0) := by
    rintro ⟨u, v⟩ _
    change format2Obj A₁ D₁ W₃ p q α M 0 0 ≤ format2Obj A₁ D₁ W₃ p q α M u v
    rw [format2Obj_def, format2Obj_def]
    simp only [A₁, D₁, W₃, M, p, q, α, Matrix.one_mulVec, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fin.sum_univ_one, dotProduct, Pi.zero_apply, zero_mul, mul_zero, sub_zero,
      add_zero, zero_add, div_one]
    have hu0 : 0 ≤ u 0 * u 0 := mul_self_nonneg (u 0)
    have hv0 : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
    have hden : 0 < u 0 * u 0 + v 0 * v 0 + 1 := by linarith
    have hfrac : 1 ≤ (u 0 * u 0 + v 0 * v 0 + 1) / (u 0 * u 0 + v 0 * v 0 + 1) :=
      (le_div_iff₀ hden).mpr (by linarith)
    linarith
  have hopt : probOptVal (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) = 1 := by
    rw [probOptVal_eq_of_isMinOn hobj_min, format2Obj_def]
    simp [A₁, D₁, W₃, M, p, q, α, dotProduct]
  exact ⟨Matrix.PosSemidef.one, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    hnum, hhat_eig, by rw [hbar_eig, hW₃_eig], hslice_min, hobj_min, by rw [hopt, hbar_eig]⟩

/-- **Counterexample 2 (non-strict upper bound in Theorem 4, `13-03-26.tex:619`)**: with
`k = 1, s = 1`, `A₁ = diag(7/4)`, `D₁ = diag(1/4)`, `W₃ = diag(1)`, `M = diag(4, 1)`, `p = q = 0`,
and `α = 2`,
all standing hypotheses hold, `\lambda_{\min}(\bar{H}, \bar{M}) = \lambda_{\min}(W_3, M_3) = 1`,
`IsZeroSliceStrictlyAboveMin` holds, and Eq. (22) is attained at `(u^*, v^*) = (1, 0)` with
`u^* \ne 0`, yet `\lambda^* = 1 = \lambda_{\min}(\bar{H}, \bar{M})` (while
`\lambda_{\min}(\hat{H}, \hat{M}) = 7/16`), refuting the strict upper inequality
`\lambda^* < \lambda_{\min}(\bar{H}, \bar{M})` in Theorem 4 (`13-03-26.tex:623`). -/
theorem counterexample_theorem4_strict_upper_bound :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![7 / 4]
    let D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 4]
    let W₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.diagonal (Sum.elim ![4] ![1])
    let p : Fin 1 → ℝ := 0
    let q : Fin 1 → ℝ := 0
    let α : ℝ := 2
    A₁.PosSemidef ∧ D₁.PosDef ∧ W₃.PosDef ∧ M.PosDef ∧
      (∀ (u v : Fin 1 → ℝ),
        0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
      Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) = 7 / 16 ∧
      Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat (M.submatrix Sum.inr Sum.inr)) =
        Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) ∧
      IsZeroSliceStrictlyAboveMin W₃ q α (M.submatrix Sum.inr Sum.inr) ∧
      IsMinOn (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) Set.univ (![1], ![0]) ∧
      probOptVal (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) =
        Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
          (mbarMat (M.submatrix Sum.inr Sum.inr)) := by
  dsimp only
  set A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![7 / 4]
  set D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 4]
  set W₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
  set M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.diagonal (Sum.elim ![4] ![1])
  set p : Fin 1 → ℝ := 0
  set q : Fin 1 → ℝ := 0
  set α : ℝ := 2
  have hA₁_psd : A₁.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num
  have hD₁_pd : D₁.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num
  have hW₃_pd : W₃.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num
  have hM_pd : M.PosDef := Matrix.posDef_diagonal_iff.mpr fun x ↦ by
    rcases x with i | j <;> [fin_cases i; fin_cases j] <;> norm_num
  have hnum : ∀ (u v : Fin 1 → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := fun u v ↦ by
    simp only [A₁, W₃, p, q, α, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one,
      Matrix.cons_val_zero, Pi.zero_apply, zero_mul, mul_zero, sub_zero]
    nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (v 0)]
  have hM₃_eq : M.submatrix Sum.inr Sum.inr = Matrix.diagonal ![1] := by
    ext i j; fin_cases i; fin_cases j; simp [M]
  have hW₃_eig : Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) = 1 := by
    rw [hM₃_eq, Matrix.pencilMinEigenvalue_diagonal _ _ (fun i ↦ by fin_cases i; norm_num)]
    simp
  have hbar_eig : Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
      (mbarMat (M.submatrix Sum.inr Sum.inr)) = 1 := by
    rw [hM₃_eq]
    have hH : hbarMat W₃ q α = Matrix.diagonal (Sum.elim ![1] (fun _ : Unit ↦ (2 : ℝ))) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i; fin_cases j; simp [hbarMat_def, W₃]
      · fin_cases i; simp [hbarMat_def, q]
      · fin_cases j; simp [hbarMat_def, q]
      · simp [hbarMat_def, α]
    have hM : mbarMat (Matrix.diagonal ![1]) =
        Matrix.diagonal (Sum.elim ![1] (fun _ : Unit ↦ (1 : ℝ))) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i; fin_cases j; simp [mbarMat_def]
      · fin_cases i; simp [mbarMat_def]
      · fin_cases j; simp [mbarMat_def]
      · simp [mbarMat_def]
    rw [hH, hM, Matrix.pencilMinEigenvalue_diagonal _ _ (fun x ↦ by
      rcases x with i | ⟨⟩ <;> [fin_cases i; skip] <;> norm_num)]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (Sum.inl 0))).trans (by norm_num)
    · refine Finset.le_inf' _ _ fun x _ ↦ ?_
      rcases x with i | ⟨⟩ <;> [fin_cases i; skip] <;> norm_num
  have hhat_eig : Matrix.pencilMinEigenvalue (hhatMat A₁ W₃ p q α) (mhatMat M) = 7 / 16 := by
    have hH : hhatMat A₁ W₃ p q α =
        Matrix.diagonal (Sum.elim (Sum.elim ![7 / 4] ![1]) (fun _ : Unit ↦ (2 : ℝ))) := by
      ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩)
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks, A₁]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks]
      · fin_cases i; simp [hhatMat_def, p]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks]
      · fin_cases i; fin_cases j; simp [hhatMat_def, Matrix.fromBlocks, W₃]
      · fin_cases i; simp [hhatMat_def, q]
      · fin_cases j; simp [hhatMat_def, p]
      · fin_cases j; simp [hhatMat_def, q]
      · simp [hhatMat_def, α]
    have hM : mhatMat M =
        Matrix.diagonal (Sum.elim (Sum.elim ![4] ![1]) (fun _ : Unit ↦ (1 : ℝ))) := by
      ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩)
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; simp [mhatMat_def]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; fin_cases j; simp [mhatMat_def, M]
      · fin_cases i; simp [mhatMat_def]
      · fin_cases j; simp [mhatMat_def]
      · fin_cases j; simp [mhatMat_def]
      · simp [mhatMat_def]
    rw [hH, hM, Matrix.pencilMinEigenvalue_diagonal _ _ (fun x ↦ by
      rcases x with (i | i) | ⟨⟩ <;> [fin_cases i; fin_cases i; skip] <;> norm_num)]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (Sum.inl (Sum.inl 0)))).trans (by norm_num)
    · refine Finset.le_inf' _ _ fun x _ ↦ ?_
      rcases x with (i | i) | ⟨⟩ <;> [fin_cases i; fin_cases i; skip] <;> norm_num
  have hstrict : IsZeroSliceStrictlyAboveMin W₃ q α (M.submatrix Sum.inr Sum.inr) := by
    rw [isZeroSliceStrictlyAboveMin_def, hW₃_eig]
    intro v
    rw [format2ZeroSlice_def, hM₃_eq]
    simp only [W₃, q, α, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one, Matrix.cons_val_zero,
      Pi.zero_apply, zero_mul, mul_zero, sub_zero, one_mul]
    have hv0 : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hval_at_10 : format2Obj A₁ D₁ W₃ p q α M ![1] ![0] = 1 := by
    rw [format2Obj_def]
    simp only [A₁, D₁, W₃, M, p, q, α, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, Matrix.cons_val_zero, Pi.zero_apply,
      zero_mul, mul_zero, sub_zero]
    norm_num
  have hobj_min : IsMinOn (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) Set.univ (![1], ![0]) := by
    rintro ⟨u, v⟩ _
    change format2Obj A₁ D₁ W₃ p q α M ![1] ![0] ≤ format2Obj A₁ D₁ W₃ p q α M u v
    rw [hval_at_10, format2Obj_def]
    simp only [A₁, D₁, W₃, M, p, q, α, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, Matrix.cons_val_zero, Pi.zero_apply,
      zero_mul, mul_zero, sub_zero]
    set x : ℝ := u 0
    set y : ℝ := v 0
    have hden : 0 < 4 * x * x + y * y + 1 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    have h_id : (x * (7 / 4 * x) + y * (1 * y) + 2) / (x * (4 * x) + y * (1 * y) + 1) +
        x * (1 / 4 * x) - 1 =
        ((x ^ 2 - 1) ^ 2 + 1 / 4 * x ^ 2 * y ^ 2) / (4 * x * x + y * y + 1) := by
      field_simp [hden.ne']; ring
    have hnonneg : 0 ≤ ((x ^ 2 - 1) ^ 2 + 1 / 4 * x ^ 2 * y ^ 2) / (4 * x * x + y * y + 1) :=
      div_nonneg (by positivity) hden.le
    linarith
  have hopt : probOptVal (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) = 1 := by
    rw [probOptVal_eq_of_isMinOn hobj_min, hval_at_10]
  exact ⟨hA₁_psd, hD₁_pd, hW₃_pd, hM_pd, hnum, hhat_eig, by rw [hbar_eig, hW₃_eig],
    hstrict, hobj_min, by rw [hopt, hbar_eig]⟩

/-- **Joint non-vacuity witness for Theorem 3**: for `k = 1, s = 1`,
`A₁ = diag(2)`, `D₁ = diag(1)`, `W₃ = diag(2)`, non-diagonal `M = [[2, 1], [1, 2]]`,
`p = ![1]`, `q = ![2]`, and `α = 3`, all standing hypotheses and
`\lambda_{\min}(\bar{H}, \bar{M}) < \lambda_{\min}(W_3, M_3)` hold jointly, and Eq. (22)
is attained with `\lambda^* \le \lambda_{\min}(\bar{H}, \bar{M})`. -/
theorem witness_theorem3_joint_nonvacuity :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
    let W₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.diagonal ![2]) (Matrix.diagonal ![1])
        (Matrix.diagonal ![1]) (Matrix.diagonal ![2])
    let p : Fin 1 → ℝ := ![1]
    let q : Fin 1 → ℝ := ![2]
    let α : ℝ := 3
    A₁.PosSemidef ∧ D₁.PosDef ∧ W₃.PosDef ∧ M.PosDef ∧
      (∀ (u v : Fin 1 → ℝ),
        0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
      Matrix.pencilMinEigenvalue (hbarMat W₃ q α) (mbarMat (M.submatrix Sum.inr Sum.inr)) <
        Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) ∧
      probOptVal (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) ≤
        Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
          (mbarMat (M.submatrix Sum.inr Sum.inr)) ∧
      IsProbAttained (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        format2Obj A₁ D₁ W₃ p q α M uv.1 uv.2) := by
  dsimp only
  set A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
  set D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
  set W₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
  set M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal ![2]) (Matrix.diagonal ![1])
      (Matrix.diagonal ![1]) (Matrix.diagonal ![2])
  set p : Fin 1 → ℝ := ![1]
  set q : Fin 1 → ℝ := ![2]
  set α : ℝ := 3
  have hA₁_psd : A₁.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num
  have hD₁_pd : D₁.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num
  have hW₃_pd : W₃.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num
  have hM_pd : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by
        ext r c
        rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [M, Matrix.fromBlocks]))
      fun x hx ↦ ?_
    have hq : star x ⬝ᵥ M *ᵥ x =
        (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 + x (Sum.inl 0) ^ 2 + x (Sum.inr 0) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      ring
    rw [hq]
    have hne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
      by_contra h; push Not at h
      exact hx (by
        ext r; rcases r with i | j <;> [fin_cases i; fin_cases j] <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x (Sum.inr 0)),
        sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0))]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x (Sum.inl 0)),
        sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0))]
  have hnum : ∀ (u v : Fin 1 → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := fun u v ↦ by
    simp only [A₁, W₃, p, q, α, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one,
      Matrix.cons_val_zero]
    nlinarith [sq_nonneg (u 0 - 1 / 2), sq_nonneg (v 0 - 1)]
  have hM₃_eq : M.submatrix Sum.inr Sum.inr = Matrix.diagonal ![2] := by
    ext i j; fin_cases i; fin_cases j; simp [M, Matrix.fromBlocks]
  have hW₃_eig : Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) = 1 := by
    rw [hM₃_eq, Matrix.pencilMinEigenvalue_diagonal _ _ (fun i ↦ by fin_cases i; norm_num)]
    simp
  have hbar_le : Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
      (mbarMat (M.submatrix Sum.inr Sum.inr)) ≤ 1 / 3 := by
    have hH_symm : (hbarMat W₃ q α).IsSymm := hbarMat_isSymm hW₃_pd.isHermitian.isSymm q α
    have hM_pd_bar : (mbarMat (M.submatrix Sum.inr Sum.inr)).PosDef :=
      mbarMat_posDef (hM_pd.submatrix Sum.inr_injective)
    have hray := hM_pd_bar.pencilMinEigenvalue_mul_le hH_symm (Sum.elim ![1] (fun _ ↦ 1))
    have hnum_vbar :
        Sum.elim ![1] (fun _ ↦ 1) ⬝ᵥ (hbarMat W₃ q α) *ᵥ Sum.elim ![1] (fun _ ↦ 1) = 1 := by
      rw [hbarMat_def, Matrix.dotProduct_blockBorder_mulVec]
      simp [W₃, q, α, dotProduct, Matrix.mulVec_diagonal]
      norm_num
    have hden_vbar :
        Sum.elim ![1] (fun _ ↦ 1) ⬝ᵥ
          (mbarMat (M.submatrix Sum.inr Sum.inr)) *ᵥ Sum.elim ![1] (fun _ ↦ 1) = 3 := by
      rw [mbarMat_def, Matrix.dotProduct_blockBorder_mulVec, hM₃_eq]
      simp [dotProduct, Matrix.mulVec_diagonal]
      norm_num
    rw [hnum_vbar, hden_vbar] at hray
    linarith
  have hlt : Matrix.pencilMinEigenvalue (hbarMat W₃ q α)
      (mbarMat (M.submatrix Sum.inr Sum.inr)) <
      Matrix.pencilMinEigenvalue W₃ (M.submatrix Sum.inr Sum.inr) := by linarith
  have hthm3 := theorem3_attained_of_hbar_lt zero_lt_one hD₁_pd hW₃_pd.isHermitian.isSymm
    p q α hM_pd hnum hlt
  exact ⟨hA₁_psd, hD₁_pd, hW₃_pd, hM_pd, hnum, hlt, hthm3.1, hthm3.2⟩

end ExampleAndCounterexamples

end Papers.arxiv_2610_22880
