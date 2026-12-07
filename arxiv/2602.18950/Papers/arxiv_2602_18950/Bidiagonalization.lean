module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Maly, Korbinian Neuner, Samarth
   Vadia, "Efficient computation of the singular value decomposition with linear photonic
   circuits", arXiv:2602.18950 (v2), https://arxiv.org/abs/2602.18950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18950.PhotonicQR

import Papers.arxiv_2602_18950.HouseholderQR

/-!
# Householder and Photonics-Optimized Golub–Reinsch–Kahan Bidiagonalization

Formalizes Householder GRK bidiagonalization (Algorithm 3) and photonics-optimized single-diagonal
MZI GRK bidiagonalization (Algorithm 6) of Maly, Neuner, and Vadia (`arXiv:2602.18950v2`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18950.singularValue_eq_of_orthogonal_mul`.
* `Papers.arxiv_2602_18950.algGRKBidiag`, `Papers.arxiv_2602_18950.algGRKBidiagLiteral`,
  `Papers.arxiv_2602_18950.algGRKBidiag_isUpperBidiagonal`,
  `Papers.arxiv_2602_18950.algGRKBidiag_diag_nonneg`,
  `Papers.arxiv_2602_18950.algGRKBidiag_superdiag_nonneg`,
  `Papers.arxiv_2602_18950.algGRKBidiag_singularValue_eq`,
  `Papers.arxiv_2602_18950.bidiagLine1150Counterexample`,
  `Papers.arxiv_2602_18950.not_isUpperBidiagonal_algGRKBidiagLiteral_counterexample`.
* `Papers.arxiv_2602_18950.algPhotonicBidiag`,
  `Papers.arxiv_2602_18950.algPhotonicBidiagLiteral`,
  `Papers.arxiv_2602_18950.PhotonicBidiagValidPivots`,
  `Papers.arxiv_2602_18950.algPhotonicBidiag_isUpperBidiagonal`,
  `Papers.arxiv_2602_18950.photonicBidiagLine1300Counterexample`,
  `Papers.arxiv_2602_18950.not_isUpperBidiagonal_algPhotonicBidiagLiteral_counterexample`,
  `Papers.arxiv_2602_18950.photonicBidiagStrictPivotExample`,
  `Papers.arxiv_2602_18950.photonicBidiagStrictPivotExample_spec`.

## Source correspondence

* `main.tex` (`arXiv:2602.18950v2`): Section 2.2 (lines 433–455), Algorithm 3 (lines 837–880),
  Algorithm 6 (lines 977–1018).
-/

public section
open scoped Matrix
namespace Papers.arxiv_2602_18950

/-! ### 1. Singular-Value Invariance Under Orthogonal Equivalence -/

/-- Two-sided orthogonal equivalence `P * B * Q = A` (`P ∈ O(m)`, `Q ∈ O(n)`) preserves singular
values. -/
theorem singularValue_eq_of_orthogonal_mul {m n : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    {B A : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hrec : P * B * Q = A) : B.singularValue = A.singularValue := by
  have hP_cols : P.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hP)
  have hQt_cols : Qᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ)
  ext k; rw [← hrec, Matrix.mul_assoc, show B * Q = B * (Qᵀ)ᵀ by rw [Matrix.transpose_transpose],
    hP_cols.singularValue_mul_left, hQt_cols.singularValue_mul_transpose_right]

/-! ### 2. Algorithm 3: Householder Golub–Reinsch–Kahan Bidiagonalization -/

private noncomputable def trailingHouseholder (d s : ℕ) (v : Fin (d - s) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if hs : 0 < d - s then embedTrailingBlock d s (householderPaperSub hs v) else 1
private lemma trailingHouseholder_mem_orthogonalGroup (d s : ℕ) (v : Fin (d - s) → ℝ) :
    trailingHouseholder d s v ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  simp only [trailingHouseholder]; split_ifs
  exacts [embedTrailingBlock_mem_orthogonalGroup (householderPaperSub_mem_orthogonalGroup _ _),
    Submonoid.one_mem _]
@[simp] private lemma trailingHouseholder_transpose (d s : ℕ) (v : Fin (d - s) → ℝ) :
    (trailingHouseholder d s v)ᵀ = trailingHouseholder d s v := by
  simp only [trailingHouseholder]; split_ifs <;> simp
@[simp] private lemma trailingHouseholder_mul_self (d s : ℕ) (v : Fin (d - s) → ℝ) :
    trailingHouseholder d s v * trailingHouseholder d s v = 1 := by
  simp only [trailingHouseholder]; split_ifs
  · rw [embedTrailingBlock_mul, householderPaperSub_mul_self, embedTrailingBlock_one]
  · exact Matrix.mul_one 1

private lemma embedHouseholder_mul_zero {d p s : ℕ} (hs : s < d) (M : Matrix (Fin d) (Fin p) ℝ)
    (c : Fin p) {i : Fin d} {j : Fin p}
    (hcase : (j = c ∧ s < (i : ℕ)) ∨
      (((i : ℕ) < s → M i j = 0) ∧ ∀ t : Fin (d - s), M ⟨s + t, by omega⟩ j = 0)) :
    (embedTrailingBlock d s
      (householderPaperSub (Nat.sub_pos_of_lt hs) fun t ↦ M ⟨s + t, by omega⟩ c) * M) i j = 0 := by
  rcases hcase with ⟨rfl, hsi⟩ | ⟨hlt, hge⟩
  · have hige : s ≤ (i : ℕ) := Nat.le_of_lt hsi
    rw [embedTrailingBlock_mul_apply_ge _ _ hige, householderPaperSub_mulVec_self]
    have hne : (⟨(i : ℕ) - s, Nat.sub_lt_left_of_lt_add hige (by omega)⟩ : Fin (d - s)) ≠
        ⟨0, Nat.sub_pos_of_lt hs⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp at hv; omega
    simp [hne]
  · by_cases hi : (i : ℕ) < s
    · rw [embedTrailingBlock_mul_apply_lt _ _ hi]; exact hlt hi
    · rw [embedTrailingBlock_mul_apply_ge _ _ (Nat.le_of_not_lt hi),
        show (fun t : Fin (d - s) ↦ M ⟨s + t, by omega⟩ j) = 0 from funext hge, Matrix.mulVec_zero]
      rfl

private lemma embedHouseholder_mul_pivot_nonneg {d p s : ℕ} (hs : s < d)
    (M : Matrix (Fin d) (Fin p) ℝ) (c : Fin p) {i : Fin d} (his : (i : ℕ) = s) :
    0 ≤ (embedTrailingBlock d s
      (householderPaperSub (Nat.sub_pos_of_lt hs) fun t ↦ M ⟨s + t, by omega⟩ c) * M) i c := by
  rw [embedTrailingBlock_mul_apply_ge _ _ (Nat.le_of_eq his.symm), householderPaperSub_mulVec_self]
  have heq : (⟨(i : ℕ) - s, Nat.sub_lt_left_of_lt_add (Nat.le_of_eq his.symm) (by omega)⟩ :
      Fin (d - s)) = ⟨0, Nat.sub_pos_of_lt hs⟩ := Fin.ext (by dsimp; omega)
  simp [heq, norm_nonneg]

private noncomputable def algGRKRowMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if hk : k < min m n then
    trailingHouseholder n (k + 1) fun t ↦ M ⟨k, by omega⟩ ⟨k + 1 + t, by omega⟩ else 1
/-- Iterate `(P^{(k)}, B^{(k)}, Q^{(k)})` after `k` steps of Householder GRK bidiagonalization,
forming row reflections from `B̃^{(k)} = U^{(k)} B^{(k-1)}`. -/
noncomputable def algGRKBidiagState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → BidiagResult m n
  | 0 => ⟨1, A, 1⟩
  | k + 1 =>
      let st := algGRKBidiagState A k
      let U := if hk : k < min m n then
        trailingHouseholder m k fun t ↦ st.B ⟨k + t, by omega⟩ ⟨k, by omega⟩ else 1
      let B_tilde := U * st.B; let V := algGRKRowMat B_tilde k
      ⟨st.P * U, B_tilde * V, V * st.Q⟩
/-- Householder Golub–Reinsch–Kahan bidiagonalization `(P, B, Q)` of `A`. -/
noncomputable def algGRKBidiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : BidiagResult m n :=
  algGRKBidiagState A n
/-- Definitional formula for `algGRKBidiag`. -/
theorem algGRKBidiag_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    algGRKBidiag A = algGRKBidiagState A n := by rfl
private lemma algGRKBidiagState_invariants {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    let st := algGRKBidiagState A k
    st.P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ st.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      st.P * st.B * st.Q = A ∧
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < min k (min m n) → (j : ℕ) < (i : ℕ) → st.B i j = 0) ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) < min k (min m n) →
        (i : ℕ) + 1 < (j : ℕ) → st.B i j = 0) ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) < min k (min m n) →
        (i : ℕ) = (j : ℕ) → 0 ≤ st.B i j) ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) < min k (min m n) →
        (i : ℕ) + 1 = (j : ℕ) → 0 ≤ st.B i j) := by
  induction k with
  | zero =>
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp [algGRKBidiagState],
      ?_, ?_, ?_, ?_⟩ <;> (intro i j h; omega)
  | succ k ih =>
    rcases ih with ⟨hP, hQ, hrec, hsub, hsup, hdiag, hsup_nonneg⟩
    by_cases hklt : k < min m n
    · have hkm : k < m := lt_of_lt_of_le hklt (min_le_left m n)
      have hkn : k < n := lt_of_lt_of_le hklt (min_le_right m n)
      set st := algGRKBidiagState A k
      set U := trailingHouseholder m k fun t ↦ st.B ⟨k + t, by omega⟩ ⟨k, hkn⟩
      set B_tilde := U * st.B
      set V := trailingHouseholder n (k + 1) fun t ↦ B_tilde ⟨k, hkm⟩ ⟨k + 1 + t, by omega⟩
      rw [show algGRKBidiagState A (k + 1) = ⟨st.P * U, B_tilde * V, V * st.Q⟩ by
        simp [algGRKBidiagState, algGRKRowMat, hklt, st, U, B_tilde, V], min_eq_left hklt]
      have hU_eq : U = embedTrailingBlock m k
          (householderPaperSub (by omega) fun t ↦ st.B ⟨k + t, by omega⟩ ⟨k, hkn⟩) := by
        simp [U, trailingHouseholder, show 0 < m - k by omega]
      have hBt_lt : ∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → B_tilde i j = st.B i j :=
        fun i j hi ↦ by
          rw [show B_tilde = U * st.B from rfl, hU_eq, embedTrailingBlock_mul_apply_lt _ _ hi]
      have hBt_sub : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < k + 1 → (j : ℕ) < (i : ℕ) →
          B_tilde i j = 0 := by
        intro i j hj hji; rw [show B_tilde = U * st.B from rfl, hU_eq]
        refine embedHouseholder_mul_zero hkm st.B ⟨k, hkn⟩ ?_
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
        · exact Or.inr ⟨fun _ ↦ hsub i j (by omega) hji,
            fun t ↦ hsub ⟨k + t, by omega⟩ j (by omega) (by dsimp; omega)⟩
        · exact Or.inl ⟨Fin.ext hjeq, by omega⟩
      have hBt_diag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) < k + 1 → (i : ℕ) = (j : ℕ) →
          0 ≤ B_tilde i j := by
        intro i j hi hij
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
        · rw [hBt_lt i j hilt]; exact hdiag i j (by omega) hij
        · rw [show j = ⟨k, hkn⟩ from Fin.ext (hij.symm.trans hieq),
            show B_tilde = U * st.B from rfl, hU_eq]
          exact embedHouseholder_mul_pivot_nonneg hkm st.B ⟨k, hkn⟩ hieq
      have hBt_sup_nonneg : ∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (i : ℕ) + 1 = (j : ℕ) →
          0 ≤ B_tilde i j := fun i j hi hij ↦ by
        rw [hBt_lt i j hi]; exact hsup_nonneg i j (by omega) hij
      refine ⟨Submonoid.mul_mem _ hP (trailingHouseholder_mem_orthogonalGroup _ _ _),
        Submonoid.mul_mem _ (trailingHouseholder_mem_orthogonalGroup _ _ _) hQ, ?_, ?_⟩
      · calc (st.P * U) * (B_tilde * V) * (V * st.Q)
            = st.P * (U * U) * st.B * (V * V) * st.Q := by simp only [B_tilde, Matrix.mul_assoc]
          _ = A := by rw [trailingHouseholder_mul_self, trailingHouseholder_mul_self,
              Matrix.mul_one, Matrix.mul_one, hrec]
      · dsimp only; by_cases hkn1 : k + 1 < n
        · have hV_eq : V = embedTrailingBlock n (k + 1)
              (householderPaperSub (by omega) fun t ↦ B_tildeᵀ ⟨k + 1 + t, by omega⟩ ⟨k, hkm⟩) := by
            simp [V, trailingHouseholder, show 0 < n - (k + 1) by omega]
          have htr : ∀ (i : Fin m) (j : Fin n), (B_tilde * V) i j = (V * B_tildeᵀ) j i := by
            intro i j
            calc (B_tilde * V) i j = (Vᵀ * B_tildeᵀ) j i := by rw [← Matrix.transpose_mul]; rfl
              _ = (V * B_tildeᵀ) j i := by dsimp [V]; rw [trailingHouseholder_transpose]
          refine ⟨fun i j hj hji ↦ ?_, fun i j hi hij ↦ ?_, fun i j hi hij ↦ ?_,
            fun i j hi hij ↦ ?_⟩
          · rw [hV_eq, mul_embedTrailingBlock_apply_lt _ _ i hj]; exact hBt_sub i j hj hji
          · rw [htr, hV_eq]; refine embedHouseholder_mul_zero hkn1 B_tildeᵀ ⟨k, hkm⟩ ?_
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
            · refine Or.inr ⟨fun _ ↦ ?_, fun t ↦ ?_⟩
              · change B_tilde i j = 0; rw [hBt_lt i j hilt]; exact hsup i j (by omega) hij
              · change B_tilde i ⟨k + 1 + t, by omega⟩ = 0
                rw [hBt_lt i _ hilt]; exact hsup i _ (by omega) (by dsimp; omega)
            · exact Or.inl ⟨Fin.ext hieq, by omega⟩
          · rw [hV_eq, mul_embedTrailingBlock_apply_lt _ _ i (by omega)]
            exact hBt_diag i j hi hij
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
            · rw [hV_eq, mul_embedTrailingBlock_apply_lt _ _ i (by omega)]
              exact hBt_sup_nonneg i j hilt hij
            · rw [htr, hV_eq, show i = ⟨k, hkm⟩ from Fin.ext hieq]
              exact embedHouseholder_mul_pivot_nonneg hkn1 B_tildeᵀ ⟨k, hkm⟩ (by omega)
        · have hV1 : V = 1 := by simp [V, trailingHouseholder, show ¬ 0 < n - (k + 1) by omega]
          refine ⟨fun i j hj hji ↦ by rw [hV1, Matrix.mul_one]; exact hBt_sub i j hj hji,
            fun i j hi hij ↦ ?_,
            fun i j hi hij ↦ by rw [hV1, Matrix.mul_one]; exact hBt_diag i j hi hij,
            fun i j hi hij ↦ ?_⟩
          · have hilt : (i : ℕ) < k := by have := j.2; omega
            rw [hV1, Matrix.mul_one, hBt_lt i j hilt]; exact hsup i j (by omega) hij
          · have hilt : (i : ℕ) < k := by have := j.2; omega
            rw [hV1, Matrix.mul_one]; exact hBt_sup_nonneg i j hilt hij
    · rw [show algGRKBidiagState A (k + 1) = algGRKBidiagState A k by
          simp [algGRKBidiagState, algGRKRowMat, hklt],
        show min (k + 1) (min m n) = min k (min m n) by omega]
      exact ⟨hP, hQ, hrec, hsub, hsup, hdiag, hsup_nonneg⟩

/-- Left orthogonal factor membership `(algGRKBidiag A).P ∈ O(m)`. -/
theorem algGRKBidiag_P_mem_orthogonalGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algGRKBidiag A).P ∈ Matrix.orthogonalGroup (Fin m) ℝ := (algGRKBidiagState_invariants A n).1
/-- Right orthogonal factor membership `(algGRKBidiag A).Q ∈ O(n)`. -/
theorem algGRKBidiag_Q_mem_orthogonalGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algGRKBidiag A).Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := (algGRKBidiagState_invariants A n).2.1
/-- Exact factorization `P * B * Q = A` for `algGRKBidiag`. -/
@[simp] theorem algGRKBidiag_reconstruct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algGRKBidiag A).P * (algGRKBidiag A).B * (algGRKBidiag A).Q = A :=
  (algGRKBidiagState_invariants A n).2.2.1
/-- Householder GRK bidiagonalization reduces every `m × n` real matrix `A` to upper-bidiagonal
form. -/
theorem algGRKBidiag_isUpperBidiagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algGRKBidiag A).B.IsUpperBidiagonal := by
  rw [algGRKBidiag_def, Matrix.isUpperBidiagonal_iff]
  rcases (algGRKBidiagState_invariants A n).2.2.2 with ⟨hsub, hsup, _, _⟩
  intro i j ⟨hne0, hne1⟩
  rcases show (j : ℕ) < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ) by omega with hji | hij
  · exact hsub i j (by omega) hji
  · exact hsup i j (by omega) hij
/-- Every main-diagonal entry `(i : ℕ) = (j : ℕ)` of `(algGRKBidiag A).B` is nonnegative. -/
theorem algGRKBidiag_diag_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (hij : (i : ℕ) = (j : ℕ)) :
    0 ≤ (algGRKBidiag A).B i j :=
  (algGRKBidiagState_invariants A n).2.2.2.2.2.1 i j (by omega) hij
/-- Every superdiagonal entry `(i : ℕ) + 1 = (j : ℕ)` of `(algGRKBidiag A).B` is nonnegative. -/
theorem algGRKBidiag_superdiag_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (hij : (i : ℕ) + 1 = (j : ℕ)) :
    0 ≤ (algGRKBidiag A).B i j :=
  (algGRKBidiagState_invariants A n).2.2.2.2.2.2 i j (by omega) hij
/-- Singular-value preservation `(algGRKBidiag A).B.singularValue = A.singularValue`. -/
theorem algGRKBidiag_singularValue_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algGRKBidiag A).B.singularValue = A.singularValue :=
  singularValue_eq_of_orthogonal_mul (algGRKBidiag_P_mem_orthogonalGroup A)
    (algGRKBidiag_Q_mem_orthogonalGroup A) (algGRKBidiag_reconstruct A)

/-! #### Counterexample to pre-update superdiagonal reflection in Householder bidiagonalization -/

private noncomputable def algGRKBidiagLiteralState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → BidiagResult m n
  | 0 => ⟨1, A, 1⟩
  | k + 1 =>
      let st := algGRKBidiagLiteralState A k
      let U := if hk : k < min m n then
        trailingHouseholder m k fun t ↦ st.B ⟨k + t, by omega⟩ ⟨k, by omega⟩ else 1
      let V := algGRKRowMat st.B k; ⟨st.P * U, (U * st.B) * V, V * st.Q⟩

/-- Unrepaired Householder bidiagonalization reading the row reflection vector from `B^{(k-1)}`
rather than `B̃^{(k)} = U^{(k)} B^{(k-1)}`. -/
noncomputable def algGRKBidiagLiteral {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    BidiagResult m n := algGRKBidiagLiteralState A n

/-- Invertible `3 × 3` matrix witnessing failure of pre-update row reflections in
`algGRKBidiagLiteral`. -/
def bidiagLine1150Counterexample : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 0, 1]

/-- On `bidiagLine1150Counterexample`, `algGRKBidiagLiteral` leaves entry `(0, 2)` equal to `1`. -/
theorem algGRKBidiagLiteral_counterexample_apply :
    (algGRKBidiagLiteral bidiagLine1150Counterexample).B 0 2 = 1 := by
  set A := bidiagLine1150Counterexample
  let b0 : Fin 2 → ℝ := fun t ↦ A ⟨0, by omega⟩ ⟨0 + 1 + t, by omega⟩
  have hb0_sub : householderSubVec (by omega : 0 < 3 - (0 + 1)) b0 = 0 := by
    have hb0_norm : ‖WithLp.toLp 2 b0‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [b0, A, bidiagLine1150Counterexample]
    ext i; rw [householderSubVec_def, hb0_norm]
    fin_cases i <;> simp [b0, A, bidiagLine1150Counterexample]
  have hV0 : algGRKRowMat A 0 = 1 := by
    simp only [algGRKRowMat, show 0 < min 3 3 by omega, ↓reduceDIte, trailingHouseholder,
      show 0 < 3 - (0 + 1) by omega]
    rw [householderPaperSub_def, hb0_sub, Matrix.householder_zero, embedTrailingBlock_one]
  let a0 : Fin 3 → ℝ := fun t ↦ A ⟨0 + t, by omega⟩ ⟨0, by omega⟩
  set H0 := householderPaperSub (by omega : 0 < 3 - 0) a0
  have hH0_e1 : H0 *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
    have ha0_norm : ‖WithLp.toLp 2 a0‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]; simp [a0, A, bidiagLine1150Counterexample]
    have hs := householderPaperSub_mulVec_self (by omega : 0 < 3 - 0) a0
    have ha0_eq : a0 = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [a0, A, bidiagLine1150Counterexample]
    rw [ha0_norm, one_smul] at hs; simpa [H0, ha0_eq] using hs
  have hH0_e2 : H0 *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 := (householderPaperSub_apply_of_zero_coord (by omega : 0 < 3 - 0)
      (i := (2 : Fin 3)) (by decide) (rfl : a0 2 = 0) i).2
    fin_cases i <;> simpa [H0] using h2
  set st1 := algGRKBidiagLiteralState A 1
  have hst1_col2 : ∀ i : Fin 3, st1.B i 2 = (Pi.single 0 1 + Pi.single 2 1 : Fin 3 → ℝ) i := by
    intro i; rw [show st1.B = embedTrailingBlock 3 0 H0 * A by
      simp [st1, algGRKBidiagLiteralState, trailingHouseholder, hV0, H0, a0],
      embedTrailingBlock_mul_apply_ge _ _ (Nat.zero_le _)]
    have hcol2 : (fun t : Fin 3 ↦ A ⟨0 + t, by omega⟩ 2) = Pi.single 1 1 + Pi.single 2 1 := by
      ext t; fin_cases t <;> simp [A, bidiagLine1150Counterexample]
    change (H0 *ᵥ fun t ↦ A ⟨0 + t, by omega⟩ 2) ⟨(i : ℕ) - 0, _⟩ = _
    rw [hcol2, Matrix.mulVec_add, hH0_e1, hH0_e2]; rfl
  have hrow0 : ∀ (k : ℕ), 0 < k → k < 3 →
      algGRKRowMat (algGRKBidiagLiteralState A k).B k = 1 →
      (algGRKBidiagLiteralState A (k + 1)).B 0 2 = (algGRKBidiagLiteralState A k).B 0 2 := by
    intro k hk0 hk3 hVk; have hlt : k < min 3 3 := by omega
    change ((if hk : k < min 3 3 then trailingHouseholder 3 k _ else 1) *
      (algGRKBidiagLiteralState A k).B * algGRKRowMat (algGRKBidiagLiteralState A k).B k) 0 2 = _
    simp only [hlt, ↓reduceDIte, hVk, Matrix.mul_one, trailingHouseholder, show 0 < 3 - k by omega]
    exact embedTrailingBlock_mul_apply_lt _ _ (show ((0 : Fin 3) : ℕ) < k from hk0) 2
  have hV1 : algGRKRowMat st1.B 1 = 1 := by
    have hb1 : (fun t : Fin 1 ↦ st1.B ⟨1, by omega⟩ ⟨1 + 1 + t, by omega⟩) = 0 := by
      ext t; fin_cases t; change st1.B 1 2 = 0; simpa using hst1_col2 1
    simp only [algGRKRowMat, show 1 < min 3 3 by omega, ↓reduceDIte, trailingHouseholder,
      show 0 < 3 - (1 + 1) by omega]
    rw [hb1, householderPaperSub_zero, embedTrailingBlock_one]
  change (algGRKBidiagLiteralState A 3).B 0 2 = 1
  rw [hrow0 2 (by omega) (by omega) (by simp [algGRKRowMat, trailingHouseholder]),
    hrow0 1 (by omega) (by omega) hV1]; simpa [st1] using hst1_col2 0

/-- Counterexample and repair verification comparing `algGRKBidiagLiteral` and `algGRKBidiag` on
`bidiagLine1150Counterexample`. -/
theorem not_isUpperBidiagonal_algGRKBidiagLiteral_counterexample :
    ¬ (algGRKBidiagLiteral bidiagLine1150Counterexample).B.IsUpperBidiagonal ∧
      (algGRKBidiag bidiagLine1150Counterexample).B.IsUpperBidiagonal :=
  ⟨fun h ↦ one_ne_zero (algGRKBidiagLiteral_counterexample_apply ▸ h 0 2 ⟨by decide, by decide⟩),
    algGRKBidiag_isUpperBidiagonal _⟩

/-! ### 3. Photonics-Optimized GRK Bidiagonalization -/

private lemma transpose_mem_and_mul_self {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Cᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ Cᵀ * C = 1 := by
  refine ⟨?_, by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC

private lemma ocCascade_mul_zero {d p s : ℕ} (hs : s < d) (M : Matrix (Fin d) (Fin p) ℝ)
    (c : Fin p) {i : Fin d} {j : Fin p}
    (hcase : (j = c ∧ s < (i : ℕ) ∧ PhotonicValidPivotsVec (fun q ↦ M q c) s) ∨
      (((i : ℕ) < s → M i j = 0) ∧ ∀ q : Fin d, s ≤ (q : ℕ) → M q j = 0)) :
    (ocDescendingDiag d s (fun t ↦ photonicRatio (fun q ↦ M q c) (s + t)) (d - 1 - s) * M) i j =
      0 := by
  rcases hcase with ⟨rfl, hsi, hpiv⟩ | ⟨hlt, hge⟩
  · exact (ocDescendingDiag_mulVec_photonicRatio (fun q ↦ M q j) hs hpiv).2.2 i hsi
  · by_cases hik : (i : ℕ) < s
    · rw [ocDescendingDiag_mul_apply_lt _ _ M hik j]; exact hlt hik
    · set r : ℕ → ℝ := fun t ↦ photonicRatio (fun q ↦ M q c) (s + t)
      set C := ocDescendingDiag d s r (d - 1 - s)
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hqs : s ≤ (q : ℕ)
      · rw [hge q hqs, mul_zero]
      · have hrow : C q = Pi.single q 1 := by
          ext l; simpa [C, Matrix.one_apply, Pi.single_apply, eq_comm] using
            ocDescendingDiag_mul_apply_lt r (d - 1 - s) (1 : Matrix (Fin d) (Fin d) ℝ)
              (Nat.lt_of_not_ge hqs) l
        have hCCt : C * Cᵀ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (ocDescendingDiag_mem_orthogonalGroup d s r (d - 1 - s))
        have h0 : (C * Cᵀ) i q = 0 := by simp [hCCt, show i ≠ q by intro h; subst h; omega]
        rw [Matrix.mul_apply] at h0
        rw [show C i q = 0 by simpa [hrow, Pi.single_apply] using h0, zero_mul]

private lemma photonicRatio_one_fin3 (x : Fin 3 → ℝ) (hx : x 1 ≠ 0) :
    photonicRatio x 1 = -x 2 / x 1 := by
  have hpiv : PhotonicValidPivotsVec x 1 := by
    rw [photonicValidPivotsVec_iff]; intro p hp1 hp2 _
    rcases show p = 1 by omega with rfl; exact hx
  have h := (ocDescendingDiag_mulVec_photonicRatio x (k := 1) (by omega) hpiv).2.2 2 (by omega)
  rw [show 3 - 1 - 1 = 1 by rfl, ocDescendingDiag_succ_of_lt (by omega),
    ocDescendingDiag_zero, Matrix.one_mul] at h
  change (givensHat 3 1 2 (photonicRatio x 1) *ᵥ x) 2 = 0 at h
  rw [givensHat_mulVec_apply (by decide : (1 : Fin 3) ≠ 2)] at h
  simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h; rw [eq_div_iff hx]
  linarith [(div_eq_zero_iff.mp h).resolve_right (Real.sqrt_ne_zero'.mpr (by positivity))]

private lemma photonicRatio_fin3_of_last_zero (x : Fin 3 → ℝ) (hx0 : x 0 ≠ 0) (hx2 : x 2 = 0) :
    PhotonicValidPivotsVec x 0 ∧ photonicRatio x 0 = -x 1 / x 0 ∧
      (x 1 ≠ 0 → photonicRatio x 1 = 0) := by
  have hpiv : PhotonicValidPivotsVec x 0 := by
    rw [photonicValidPivotsVec_iff]; intro p _ hp hd
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact hx0
    · exfalso; apply hd
      have hp2 : PhotonicValidPivotsVec x 2 := by
        rw [photonicValidPivotsVec_iff]; intro q hq1 hq2; omega
      have h0 := (ocDescendingDiag_mulVec_photonicRatio x (k := 2) (by omega) hp2).2.1
      rw [show 3 - 1 - 2 = 0 by rfl, ocDescendingDiag_zero, Matrix.one_mulVec] at h0
      exact h0.symm.trans hx2
  have hr1 : x 1 ≠ 0 → photonicRatio x 1 = 0 := fun hx1 ↦ by
    simp [photonicRatio_one_fin3 x hx1, hx2]
  have hG1 : givensHat 3 1 2 (photonicRatio x 1) *ᵥ x = x := by
    by_cases hx1 : x 1 = 0
    · ext i; rw [givensHat_mulVec_apply (by decide : (1 : Fin 3) ≠ 2)]
      fin_cases i <;> simp [hx1, hx2]
    · rw [hr1 hx1, givensHat_zero (by decide), Matrix.one_mulVec]
  have h := (ocDescendingDiag_mulVec_photonicRatio x (k := 0) (by omega) hpiv).2.2 1 (by omega)
  rw [show 3 - 1 - 0 = 2 by rfl, ocDescendingDiag_succ_of_lt (by omega),
    ocDescendingDiag_succ_of_lt (by omega), ocDescendingDiag_zero, Matrix.one_mul] at h
  change ((givensHat 3 0 1 (photonicRatio x 0) * givensHat 3 1 2 (photonicRatio x 1)) *ᵥ x) 1 = 0
    at h
  rw [← Matrix.mulVec_mulVec, hG1, givensHat_mulVec_apply (by decide : (0 : Fin 3) ≠ 1)] at h
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h; refine ⟨hpiv, ?_, hr1⟩
  rw [eq_div_iff hx0]
  linarith [(div_eq_zero_iff.mp h).resolve_right (Real.sqrt_ne_zero'.mpr (by positivity))]

/-- Single-diagonal optical-chip cascade eliminating entries below `(k, k)` in column `k` of `B`. -/
noncomputable def photonicColCascade {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if hk : k < min m n then
    let c : Fin n := ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩
    ocDescendingDiag m k (fun t ↦ photonicRatio (fun i ↦ B i c) (k + t)) (m - 1 - k) else 1
/-- Single-diagonal optical-chip cascade eliminating entries right of `(k, k + 1)` in row `k`. -/
noncomputable def photonicRowCascade {m n : ℕ} (B_tilde : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if hk : k < min m n then
    let r_idx : Fin m := ⟨k, lt_of_lt_of_le hk (min_le_left m n)⟩
    ocDescendingDiag n (k + 1)
      (fun t ↦ photonicRatio (fun j ↦ B_tilde r_idx j) (k + 1 + t)) (n - 1 - (k + 1)) else 1
/-- Iterate `(P^{(k)}, B^{(k)}, Q^{(k)})` after `k` steps of photonics-optimized GRK
bidiagonalization. -/
noncomputable def algPhotonicBidiagState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → BidiagResult m n
  | 0 => ⟨1, A, 1⟩
  | k + 1 =>
      let st := algPhotonicBidiagState A k; let C_col := photonicColCascade st.B k
      let B_tilde := C_col * st.B; let C_row := photonicRowCascade B_tilde k
      ⟨(C_col * st.Pᵀ)ᵀ, (C_row * B_tildeᵀ)ᵀ, C_row * st.Q⟩
/-- Photonics-optimized GRK bidiagonalization `(P, B, Q)` of `A`. -/
noncomputable def algPhotonicBidiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : BidiagResult m n :=
  algPhotonicBidiagState A n
/-- Definitional formula for `algPhotonicBidiag`. -/
theorem algPhotonicBidiag_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    algPhotonicBidiag A = algPhotonicBidiagState A n := by rfl
/-- Nonvanishing-pivot condition for `algPhotonicBidiag` across all active steps `k < min m n`. -/
def PhotonicBidiagValidPivots {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ k : ℕ, (hk : k < min m n) →
    let B := (algPhotonicBidiagState A k).B; let B_tilde := photonicColCascade B k * B
    PhotonicValidPivotsVec (fun i : Fin m ↦ B i ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩) k ∧
    (k + 1 < n → PhotonicValidPivotsVec
      (fun j : Fin n ↦ B_tilde ⟨k, lt_of_lt_of_le hk (min_le_left m n)⟩ j) (k + 1))
theorem photonicBidiagValidPivots_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    PhotonicBidiagValidPivots A ↔ ∀ k : ℕ, (hk : k < min m n) →
      let B := (algPhotonicBidiagState A k).B; let B_tilde := photonicColCascade B k * B
      PhotonicValidPivotsVec (fun i : Fin m ↦ B i ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩) k ∧
      (k + 1 < n → PhotonicValidPivotsVec
        (fun j : Fin n ↦ B_tilde ⟨k, lt_of_lt_of_le hk (min_le_left m n)⟩ j) (k + 1)) := by rfl
private lemma algPhotonicBidiagState_invariants {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    let st := algPhotonicBidiagState A k
    st.P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ st.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      st.P * st.B * st.Q = A ∧
      (PhotonicBidiagValidPivots A →
        (∀ (i : Fin m) (j : Fin n),
          (j : ℕ) < min k (min m n) → (j : ℕ) < (i : ℕ) → st.B i j = 0) ∧
        (∀ (i : Fin m) (j : Fin n),
          (i : ℕ) < min k (min m n) → (i : ℕ) + 1 < (j : ℕ) → st.B i j = 0)) := by
  induction k with
  | zero =>
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp [algPhotonicBidiagState],
      fun _ ↦ ⟨?_, ?_⟩⟩ <;> (intro i j h; omega)
  | succ k ih =>
    rcases ih with ⟨hP, hQ, hrec, hbid⟩
    set st := algPhotonicBidiagState A k; set C_col := photonicColCascade st.B k
    set B_tilde := C_col * st.B; set C_row := photonicRowCascade B_tilde k
    have hCc : C_col ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
      simp only [C_col, photonicColCascade]; split_ifs
      exacts [ocDescendingDiag_mem_orthogonalGroup m k _ _, Submonoid.one_mem _]
    have hCr : C_row ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      simp only [C_row, photonicRowCascade]; split_ifs
      exacts [ocDescendingDiag_mem_orthogonalGroup n (k + 1) _ _, Submonoid.one_mem _]
    rcases transpose_mem_and_mul_self hCc with ⟨hCc_tr, hCc_mul⟩
    have hCr_mul := (transpose_mem_and_mul_self hCr).2
    have horth : (C_col * st.Pᵀ)ᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
        C_row * st.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (C_col * st.Pᵀ)ᵀ * (C_row * B_tildeᵀ)ᵀ * (C_row * st.Q) = A := by
      rw [ocPassTranspose C_col st.P, ocPassTranspose C_row B_tilde]
      refine ⟨Submonoid.mul_mem _ hP hCc_tr, Submonoid.mul_mem _ hCr hQ, ?_⟩
      calc (st.P * C_colᵀ) * (B_tilde * C_rowᵀ) * (C_row * st.Q)
          = st.P * (C_colᵀ * C_col) * st.B * (C_rowᵀ * C_row) * st.Q := by
            simp only [B_tilde, Matrix.mul_assoc]
        _ = A := by rw [hCc_mul, hCr_mul, Matrix.mul_one, Matrix.mul_one, hrec]
    refine ⟨horth.1, horth.2.1, horth.2.2, fun hpiv ↦ ?_⟩
    rcases hbid hpiv with ⟨hsub, hsup⟩
    by_cases hklt : k < min m n
    · have hkm : k < m := lt_of_lt_of_le hklt (min_le_left m n)
      rcases hpiv k hklt with ⟨hpiv_col, hpiv_row⟩
      set c : Fin n := ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩; set r_idx : Fin m := ⟨k, hkm⟩
      have hCc_eq : C_col =
          ocDescendingDiag m k (fun t ↦ photonicRatio (fun i ↦ st.B i c) (k + t)) (m - 1 - k) := by
        simp [C_col, photonicColCascade, hklt, c]
      have hBt_sub : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < k + 1 → (j : ℕ) < (i : ℕ) →
          B_tilde i j = 0 := by
        intro i j hj hji; rw [show B_tilde = C_col * st.B from rfl, hCc_eq]
        refine ocCascade_mul_zero hkm st.B c ?_
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
        · exact Or.inr ⟨fun _ ↦ hsub i j (by omega) hji, fun q _ ↦ hsub q j (by omega) (by omega)⟩
        · exact Or.inl ⟨Fin.ext hjeq, by omega, hpiv_col⟩
      have hBt_sup : ∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (i : ℕ) + 1 < (j : ℕ) →
          B_tilde i j = 0 := fun i j hi hij ↦ by
        rw [show B_tilde = C_col * st.B from rfl, hCc_eq, ocDescendingDiag_mul_apply_lt _ _ _ hi j]
        exact hsup i j (by omega) hij
      have hCr_eq : C_row = ocDescendingDiag n (k + 1)
          (fun t ↦ photonicRatio (fun j ↦ B_tildeᵀ j r_idx) (k + 1 + t)) (n - 1 - (k + 1)) := by
        simp [C_row, photonicRowCascade, hklt, r_idx]
      rw [min_eq_left hklt]; refine ⟨fun i j hj hji ↦ ?_, fun i j hi hij ↦ ?_⟩
      · change (C_row * B_tildeᵀ) j i = 0
        rw [hCr_eq, ocDescendingDiag_mul_apply_lt _ _ B_tildeᵀ hj i]; exact hBt_sub i j hj hji
      · change (C_row * B_tildeᵀ) j i = 0
        rw [hCr_eq]; by_cases hkn1 : k + 1 < n
        · refine ocCascade_mul_zero hkn1 B_tildeᵀ r_idx ?_
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
          · exact Or.inr ⟨fun _ ↦ hBt_sup i j hilt hij, fun q _ ↦ hBt_sup i q hilt (by omega)⟩
          · exact Or.inl ⟨Fin.ext hieq, by omega, hpiv_row hkn1⟩
        · have hilt : (i : ℕ) < k := by have := j.2; omega
          rw [show n - 1 - (k + 1) = 0 by omega, ocDescendingDiag_zero, Matrix.one_mul]
          exact hBt_sup i j hilt hij
    · have hst : (algPhotonicBidiagState A (k + 1)).B = st.B := by
        simp [algPhotonicBidiagState, photonicColCascade, photonicRowCascade, hklt, st]
      change (∀ (i : Fin m) (j : Fin n), (j : ℕ) < min (k + 1) (min m n) → (j : ℕ) < (i : ℕ) →
          (algPhotonicBidiagState A (k + 1)).B i j = 0) ∧
        (∀ (i : Fin m) (j : Fin n), (i : ℕ) < min (k + 1) (min m n) → (i : ℕ) + 1 < (j : ℕ) →
          (algPhotonicBidiagState A (k + 1)).B i j = 0)
      rw [hst, show min (k + 1) (min m n) = min k (min m n) by omega]; exact ⟨hsub, hsup⟩

/-- Unconditional orthogonality `(algPhotonicBidiag A).P ∈ O(m)`. -/
theorem algPhotonicBidiag_P_mem_orthogonalGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algPhotonicBidiag A).P ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
  (algPhotonicBidiagState_invariants A n).1
/-- Unconditional orthogonality `(algPhotonicBidiag A).Q ∈ O(n)`. -/
theorem algPhotonicBidiag_Q_mem_orthogonalGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algPhotonicBidiag A).Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (algPhotonicBidiagState_invariants A n).2.1
/-- Unconditional exact factorization `P * B * Q = A` for `algPhotonicBidiag`. -/
@[simp] theorem algPhotonicBidiag_reconstruct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algPhotonicBidiag A).P * (algPhotonicBidiag A).B * (algPhotonicBidiag A).Q = A :=
  (algPhotonicBidiagState_invariants A n).2.2.1
/-- Unconditional singular-value preservation for `algPhotonicBidiag`. -/
theorem algPhotonicBidiag_singularValue_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algPhotonicBidiag A).B.singularValue = A.singularValue :=
  singularValue_eq_of_orthogonal_mul (algPhotonicBidiag_P_mem_orthogonalGroup A)
    (algPhotonicBidiag_Q_mem_orthogonalGroup A) (algPhotonicBidiag_reconstruct A)
/-- Under `PhotonicBidiagValidPivots A`, `algPhotonicBidiag` reduces `A` to upper-bidiagonal
form. -/
theorem algPhotonicBidiag_isUpperBidiagonal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hpiv : PhotonicBidiagValidPivots A) : (algPhotonicBidiag A).B.IsUpperBidiagonal := by
  rw [algPhotonicBidiag_def, Matrix.isUpperBidiagonal_iff]
  rcases (algPhotonicBidiagState_invariants A n).2.2.2 hpiv with ⟨hsub, hsup⟩
  intro i j ⟨hne0, hne1⟩
  rcases show (j : ℕ) < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ) by omega with hji | hij
  · exact hsub i j (by omega) hji
  · exact hsup i j (by omega) hij

/-! #### Counterexamples to literal row-loop formulas in photonic bidiagonalization -/

private noncomputable def photonicLiteralRowD {n : ℕ} (y : Fin n → ℝ) : ℕ → ℝ
  | 0 => if hn : 0 < n then y ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ else 0
  | t + 1 => if h : t + 1 < n then
      let d := photonicLiteralRowD y t; let piv := y ⟨n - 2 - t, by omega⟩; let s := d / piv
      (piv - s * d) / Real.sqrt (1 + s ^ 2) else photonicLiteralRowD y t
private noncomputable def photonicLiteralRowRatio {n : ℕ} (y : Fin n → ℝ) (p : ℕ) : ℝ :=
  if hp : p + 1 < n then photonicLiteralRowD y (n - 2 - p) / y ⟨p, Nat.lt_of_succ_lt hp⟩ else 0
private noncomputable def photonicLiteralRowCascade {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if hk : k < min m n then
    let r_idx : Fin m := ⟨k, lt_of_lt_of_le hk (min_le_left m n)⟩
    ocDescendingDiag n (k + 1)
      (fun t ↦ photonicLiteralRowRatio (fun j ↦ B r_idx j) (k + 1 + t)) (n - 1 - (k + 1)) else 1
private noncomputable def algPhotonicBidiagLiteralState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → BidiagResult m n
  | 0 => ⟨1, A, 1⟩
  | k + 1 =>
      let st := algPhotonicBidiagLiteralState A k
      let C_col := photonicColCascade st.B k; let C_row := photonicLiteralRowCascade st.B k
      ⟨(C_col * st.Pᵀ)ᵀ, (C_row * (C_col * st.B)ᵀ)ᵀ, C_row * st.Q⟩

/-- Unrepaired photonics-optimized bidiagonalization reading `B^{(k-1)}` in the row loop and
using positive ratio `+d / B^{(k-1)}_{k,l-1}`. -/
noncomputable def algPhotonicBidiagLiteral {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    BidiagResult m n := algPhotonicBidiagLiteralState A n

private lemma photonicColCascade_fin3_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    photonicColCascade A 0 = givensHat 3 0 1 (photonicRatio (fun i ↦ A i 0) 0) *
      givensHat 3 1 2 (photonicRatio (fun i ↦ A i 0) 1) := by
  simp only [photonicColCascade, show 0 < min 3 3 by omega, ↓reduceDIte]
  rw [ocDescendingDiag_succ_of_lt (by omega), ocDescendingDiag_succ_of_lt (by omega),
    ocDescendingDiag_zero, Matrix.one_mul]; rfl

private lemma algPhotonicBidiagLiteral_fin3_row0 (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    (algPhotonicBidiagLiteral A).B 0 j =
      (givensHat 3 1 2 (A 0 2 / A 0 1) *ᵥ fun q ↦ (photonicColCascade A 0 * A) 0 q) j := by
  set st1 := algPhotonicBidiagLiteralState A 1; set st2 := algPhotonicBidiagLiteralState A 2
  have hCr0 : photonicLiteralRowCascade A 0 = givensHat 3 1 2 (A 0 2 / A 0 1) := by
    simp only [photonicLiteralRowCascade, show 0 < min 3 3 by omega, ↓reduceDIte]
    rw [ocDescendingDiag_succ_of_lt (by omega), ocDescendingDiag_zero, Matrix.one_mul]
    simp [photonicLiteralRowRatio, photonicLiteralRowD]
  have hCr1 : photonicLiteralRowCascade st1.B 1 = 1 := by simp [photonicLiteralRowCascade]
  have hst2 : st2.B 0 j = st1.B 0 j := by
    change ((photonicLiteralRowCascade st1.B 1 * (photonicColCascade st1.B 1 * st1.B)ᵀ)ᵀ) 0 j = _
    rw [hCr1, Matrix.one_mul, Matrix.transpose_transpose]
    simp only [photonicColCascade, show 1 < min 3 3 by omega, ↓reduceDIte]
    exact ocDescendingDiag_mul_apply_lt _ _ st1.B (show (0 : ℕ) < 1 by omega) j
  have hCr2 : photonicLiteralRowCascade st2.B 2 = 1 := by simp [photonicLiteralRowCascade]
  have hCc2 : photonicColCascade st2.B 2 = 1 := by simp [photonicColCascade]
  change ((photonicLiteralRowCascade st2.B 2 * (photonicColCascade st2.B 2 * st2.B)ᵀ)ᵀ) 0 j = _
  rw [hCr2, hCc2, Matrix.one_mul, Matrix.one_mul, Matrix.transpose_transpose, hst2, ← hCr0]; rfl

/-- Concrete `3 × 3` upper-triangular matrix isolating the positive-sign discrepancy `+d / piv` in
`algPhotonicBidiagLiteral`. -/
def photonicBidiagLine1300Counterexample : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 0, 1, 0; 0, 0, 1]

private lemma line1300_Bt0_row0 :
    (fun q ↦ (photonicColCascade photonicBidiagLine1300Counterexample 0 *
      photonicBidiagLine1300Counterexample) 0 q) =
      fun q ↦ photonicBidiagLine1300Counterexample 0 q := by
  set A := photonicBidiagLine1300Counterexample; let x : Fin 3 → ℝ := fun i ↦ A i 0
  have hr0 : photonicRatio x 0 = 0 := by
    simpa [x, A, photonicBidiagLine1300Counterexample] using (photonicRatio_fin3_of_last_zero x
      (by simp [x, A, photonicBidiagLine1300Counterexample]) rfl).2.1
  ext q; rw [photonicColCascade_fin3_zero, hr0, givensHat_zero (by decide), Matrix.one_mul]
  change (givensHat 3 1 2 (photonicRatio x 1) *ᵥ fun p ↦ A p q) 0 = A 0 q
  rw [givensHat_mulVec_apply (by decide : (1 : Fin 3) ≠ 2)]; simp

/-- On `photonicBidiagLine1300Counterexample`, `algPhotonicBidiagLiteral` sets entry `(0, 2)` to
`√2`. -/
theorem algPhotonicBidiagLiteral_counterexample_apply :
    (algPhotonicBidiagLiteral photonicBidiagLine1300Counterexample).B 0 2 = Real.sqrt 2 := by
  rw [algPhotonicBidiagLiteral_fin3_row0, line1300_Bt0_row0,
    givensHat_mulVec_apply (by decide : (1 : Fin 3) ≠ 2)]
  simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, photonicBidiagLine1300Counterexample]
  rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by positivity))]
  norm_num [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 + 1 ^ 2)]

/-- `algPhotonicBidiagLiteral` fails `IsUpperBidiagonal` on `photonicBidiagLine1300Counterexample`,
whereas `algPhotonicBidiag` annihilates entry `(0, 2)` to `0`. -/
theorem not_isUpperBidiagonal_algPhotonicBidiagLiteral_counterexample :
    ¬ (algPhotonicBidiagLiteral photonicBidiagLine1300Counterexample).B.IsUpperBidiagonal ∧
      (algPhotonicBidiag photonicBidiagLine1300Counterexample).B 0 2 = 0 := by
  refine ⟨fun h ↦ (Real.sqrt_ne_zero'.mpr (by positivity))
    (algPhotonicBidiagLiteral_counterexample_apply ▸ h 0 2 ⟨by decide, by decide⟩), ?_⟩
  set A := photonicBidiagLine1300Counterexample
  set st1 := algPhotonicBidiagState A 1; set st2 := algPhotonicBidiagState A 2
  have hst2 : st2.B 0 2 = st1.B 0 2 := by
    change ((photonicRowCascade _ 1 * (photonicColCascade st1.B 1 * st1.B)ᵀ)ᵀ) 0 2 = _
    rw [show photonicRowCascade (photonicColCascade st1.B 1 * st1.B) 1 = 1 by
      simp [photonicRowCascade], Matrix.one_mul, Matrix.transpose_transpose]
    simp only [photonicColCascade, show 1 < min 3 3 by omega, ↓reduceDIte]
    exact ocDescendingDiag_mul_apply_lt _ _ st1.B (show (0 : ℕ) < 1 by omega) 2
  change ((photonicRowCascade _ 2 * (photonicColCascade st2.B 2 * st2.B)ᵀ)ᵀ) 0 2 = 0
  rw [show photonicRowCascade _ 2 = 1 by simp [photonicRowCascade],
    show photonicColCascade st2.B 2 = 1 by simp [photonicColCascade], Matrix.one_mul,
    Matrix.one_mul, Matrix.transpose_transpose, hst2]
  have hr_row : photonicRatio (fun q ↦ A 0 q) 1 = -1 := by
    have h := photonicRatio_one_fin3 (fun q ↦ A 0 q)
      (by simp [A, photonicBidiagLine1300Counterexample])
    simpa [A, photonicBidiagLine1300Counterexample] using h
  change (photonicRowCascade (photonicColCascade A 0 * A) 0 *ᵥ
    fun q ↦ (photonicColCascade A 0 * A) 0 q) 2 = 0
  simp only [photonicRowCascade, show 0 < min 3 3 by omega, ↓reduceDIte]
  rw [ocDescendingDiag_succ_of_lt (by omega), ocDescendingDiag_zero, Matrix.one_mul]
  change (givensHat 3 1 2 (photonicRatio (fun q ↦ (photonicColCascade A 0 * A) 0 q) 1) *ᵥ
    fun q ↦ (photonicColCascade A 0 * A) 0 q) 2 = 0
  rw [line1300_Bt0_row0, hr_row, givensHat_mulVec_apply (by decide : (1 : Fin 3) ≠ 2)]
  simp [photonicBidiagLine1300Counterexample]

/-- Non-triangular full-rank `3 × 3` matrix on which every pivot denominator across all inner-loop
steps of both `algPhotonicBidiagLiteral` and `algPhotonicBidiag` is strictly nonzero and
rational. -/
def photonicBidiagStrictPivotExample : Matrix (Fin 3) (Fin 3) ℝ := !![3, 3, 4; 4, 9, 3; 0, 0, 1]

/-- Joint non-vacuity and strict-pivot counterexample verification on
`photonicBidiagStrictPivotExample`: `algPhotonicBidiagLiteral` leaves `(0, 2)` equal to `252 / 25`
(`¬ IsUpperBidiagonal`), while `PhotonicBidiagValidPivots` holds and `algPhotonicBidiag` produces
an upper-bidiagonal matrix. -/
theorem photonicBidiagStrictPivotExample_spec :
    let A := photonicBidiagStrictPivotExample
    A 1 0 ≠ 0 ∧ A 0 0 ≠ 0 ∧ A 0 1 ≠ 0 ∧
      (algPhotonicBidiagLiteral A).B 0 2 = 252 / 25 ∧
      ¬ (algPhotonicBidiagLiteral A).B.IsUpperBidiagonal ∧
      PhotonicBidiagValidPivots A ∧
      (algPhotonicBidiag A).B.IsUpperBidiagonal := by
  intro A
  have hsq : Real.sqrt 25 = 5 ∧ Real.sqrt 9 = 3 ∧ Real.sqrt 289 = 17 ∧ Real.sqrt 225 = 15 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  let x0 : Fin 3 → ℝ := fun i ↦ A i 0
  rcases photonicRatio_fin3_of_last_zero x0
      (by simp [x0, A, photonicBidiagStrictPivotExample]) rfl with ⟨hpiv_x0, hr0_raw, hr1_fn⟩
  have hr0 : photonicRatio x0 0 = -4 / 3 := by
    simpa [x0, A, photonicBidiagStrictPivotExample] using hr0_raw
  have hr1 : photonicRatio x0 1 = 0 := hr1_fn (by simp [x0, A, photonicBidiagStrictPivotExample])
  have hCc0 : photonicColCascade A 0 = givensHat 3 0 1 (-4 / 3) := by
    rw [photonicColCascade_fin3_zero]; change givensHat 3 0 1 (photonicRatio x0 0) *
      givensHat 3 1 2 (photonicRatio x0 1) = _
    rw [hr0, hr1, givensHat_zero (by decide), Matrix.mul_one]
  set Bt0 := photonicColCascade A 0 * A
  have hBt0_eval : ∀ i j : Fin 3, Bt0 i j = (givensHat 3 0 1 (-4 / 3) *ᵥ fun p ↦ A p j) i :=
    fun i j ↦ by rw [← hCc0]; rfl
  have hBt0 : Bt0 0 1 = 9 ∧ Bt0 0 2 = 24 / 5 ∧ Bt0 1 1 = 3 ∧ Bt0 1 2 = -7 / 5 := by
    simp only [hBt0_eval, givensHat_mulVec_apply (by decide : (0 : Fin 3) ≠ 1),
      show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, A, photonicBidiagStrictPivotExample]
    norm_num [hsq.1, hsq.2.1]
  have hlit_02 : (algPhotonicBidiagLiteral A).B 0 2 = 252 / 25 := by
    rw [algPhotonicBidiagLiteral_fin3_row0]
    change (givensHat 3 1 2 (A 0 2 / A 0 1) *ᵥ fun q ↦ Bt0 0 q) 2 = _
    rw [givensHat_mulVec_apply (by decide)]
    simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, hBt0.1, hBt0.2.1]
    simp only [A, photonicBidiagStrictPivotExample]; norm_num [hsq.1, hsq.2.1]
  have hpiv : PhotonicBidiagValidPivots A := by
    rw [photonicBidiagValidPivots_iff]; intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
    · refine ⟨hpiv_x0, fun _ ↦ ?_⟩
      rw [photonicValidPivotsVec_iff]; intro p hp1 hp _
      rcases show p = 1 by omega with rfl; change Bt0 0 1 ≠ 0; rw [hBt0.1]; norm_num
    · refine ⟨?_, fun _ ↦ by rw [photonicValidPivotsVec_iff]; intro p hp2 hp; omega⟩
      rw [photonicValidPivotsVec_iff]; intro p hp1 hp _
      rcases show p = 1 by omega with rfl
      change (photonicRowCascade Bt0 0 *ᵥ fun j ↦ Bt0 1 j) 1 ≠ 0
      let y0 : Fin 3 → ℝ := fun j ↦ Bt0 0 j
      have hr_row : photonicRatio y0 1 = -8 / 15 := by
        have h := photonicRatio_one_fin3 y0 (by change Bt0 0 1 ≠ 0; rw [hBt0.1]; norm_num)
        change photonicRatio y0 1 = -Bt0 0 2 / Bt0 0 1 at h; rw [h, hBt0.1, hBt0.2.1]; norm_num
      have hCr0 : photonicRowCascade Bt0 0 = givensHat 3 1 2 (-8 / 15) := by
        simp only [photonicRowCascade, show 0 < min 3 3 by omega, ↓reduceDIte]
        rw [ocDescendingDiag_succ_of_lt (by omega), ocDescendingDiag_zero, Matrix.one_mul]
        exact congrArg (givensHat 3 1 2) hr_row
      rw [hCr0, givensHat_mulVec_apply (by decide)]
      simp only [↓reduceIte, hBt0.2.2.1, hBt0.2.2.2]; norm_num [hsq.2.2.1, hsq.2.2.2]
    · refine ⟨?_, fun h ↦ by exfalso; omega⟩
      rw [photonicValidPivotsVec_iff]; intro p hp2 hp; omega
  refine ⟨by norm_num [A, photonicBidiagStrictPivotExample],
    by norm_num [A, photonicBidiagStrictPivotExample],
    by norm_num [A, photonicBidiagStrictPivotExample], hlit_02,
    fun h ↦ by have h02 := h 0 2 ⟨by decide, by decide⟩; linarith [hlit_02],
    hpiv, algPhotonicBidiag_isUpperBidiagonal hpiv⟩

private lemma trailingHouseholder_eq_one_of_single {d s : ℕ} (v : Fin (d - s) → ℝ)
    (h0 : ∀ hs : 0 < d - s, 0 ≤ v ⟨0, hs⟩)
    (hz : ∀ (hs : 0 < d - s) (i : Fin (d - s)), i ≠ ⟨0, hs⟩ → v i = 0) :
    trailingHouseholder d s v = 1 := by
  simp only [trailingHouseholder]; split_ifs with hs; swap; · rfl
  have hn : ‖WithLp.toLp 2 v‖ = v ⟨0, hs⟩ := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hs⟩
        (fun i _ hi ↦ by simp [hz hs i hi]) (fun hc ↦ absurd (Finset.mem_univ _) hc)]
    simp [Real.sqrt_sq (h0 hs)]
  have hsub : householderSubVec hs v = 0 := by
    rw [householderSubVec_def]; ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, EuclideanSpace.single, WithLp.ofLp_zero,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hn]
    by_cases hi : i = ⟨0, hs⟩; · subst hi; simp
    · simp [hi, hz hs i hi]
  simp [householderPaperSub_def, hsub]

/-- On any upper-bidiagonal matrix `A` with nonnegative diagonal and superdiagonal entries,
`algGRKBidiag` acts as the identity `⟨1, A, 1⟩`. -/
theorem algGRKBidiag_eq_self_of_isUpperBidiagonal_nonneg {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsUpperBidiagonal)
    (hdiag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ A i j)
    (hsup : ∀ (i : Fin m) (j : Fin n), (i : ℕ) + 1 = (j : ℕ) → 0 ≤ A i j) :
    algGRKBidiag A = ⟨1, A, 1⟩ := by
  have hstate : ∀ k : ℕ, algGRKBidiagState A k = ⟨1, A, 1⟩ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [algGRKBidiagState.eq_2, ih]
      dsimp only
      by_cases hk : k < min m n
      · have hU : trailingHouseholder m k (fun t ↦ A ⟨k + t, by omega⟩ ⟨k, by omega⟩) = 1 :=
          trailingHouseholder_eq_one_of_single _
            (fun _ ↦ hdiag ⟨k, by omega⟩ ⟨k, by omega⟩ rfl)
            (fun _ i hi ↦ hA ⟨k + i, by omega⟩ ⟨k, by omega⟩
              ⟨fun h ↦ hi (Fin.ext (by dsimp at h ⊢; omega)),
               fun h ↦ absurd h (by dsimp; omega)⟩)
        have hV : algGRKRowMat ((1 : Matrix (Fin m) (Fin m) ℝ) * A) k = 1 := by
          rw [Matrix.one_mul, algGRKRowMat, dite_eq_left hk]
          exact trailingHouseholder_eq_one_of_single _
            (fun hs ↦ hsup ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl)
            (fun hs i hi ↦ hA ⟨k, by omega⟩ ⟨k + 1 + i, by omega⟩
              ⟨fun h ↦ absurd h (by dsimp; omega),
               fun h ↦ hi (Fin.ext (by dsimp at h ⊢; omega))⟩)
        rw [dite_eq_left hk, hU, hV]
        simp only [Matrix.one_mul, Matrix.mul_one]
      · rw [dite_eq_right hk]
        simp only [algGRKRowMat, hk, ↓reduceDIte, Matrix.one_mul, Matrix.mul_one]
  exact hstate n

/-- On an upper-triangular `2 × 2` matrix with nonnegative entries, `algGRKBidiag` acts as the
identity `(1, A, 1)`. -/
theorem algGRKBidiag_fin_two_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (h10 : A 1 0 = 0)
    (h00 : 0 ≤ A 0 0) (h01 : 0 ≤ A 0 1) (h11 : 0 ≤ A 1 1) :
    algGRKBidiag A = ⟨1, A, 1⟩ := by
  have hU0 : trailingHouseholder 2 0 (fun t ↦ A ⟨0 + t, by omega⟩ ⟨0, by omega⟩) = 1 :=
    trailingHouseholder_eq_one_of_single _ (fun _ ↦ h00) fun _ i ↦ by
      fin_cases i
      · exact fun hi ↦ absurd rfl hi
      · exact fun _ ↦ h10
  have hV0 : algGRKRowMat A 0 = 1 := by
    simp only [algGRKRowMat, show 0 < min 2 2 by decide, ↓reduceDIte]
    exact trailingHouseholder_eq_one_of_single _ (fun _ ↦ h01) fun _ i ↦ by
      fin_cases i; exact fun hi ↦ absurd rfl hi
  have h1 : algGRKBidiagState A 1 = ⟨1, A, 1⟩ := by
    rw [algGRKBidiagState.eq_2, algGRKBidiagState.eq_1]
    simp only [show 0 < min 2 2 by decide, ↓reduceDIte, hU0, Matrix.one_mul, Matrix.mul_one, hV0]
  have hU1 : trailingHouseholder 2 1 (fun t ↦ A ⟨1 + t, by omega⟩ ⟨1, by omega⟩) = 1 :=
    trailingHouseholder_eq_one_of_single _ (fun _ ↦ h11) fun _ i ↦ by
      fin_cases i; exact fun hi ↦ absurd rfl hi
  have hV1 : algGRKRowMat A 1 = 1 := by simp [algGRKRowMat, trailingHouseholder]
  rw [algGRKBidiag_def, algGRKBidiagState.eq_2, h1]
  simp only [show 1 < min 2 2 by decide, ↓reduceDIte, hU1, Matrix.one_mul, Matrix.mul_one, hV1]
/-- On an upper-triangular `2 × 2` matrix with `A 0 0 ≠ 0` and `A 1 0 = 0`,
`PhotonicBidiagValidPivots A` holds and `algPhotonicBidiag A = ⟨1, A, 1⟩`. -/
theorem algPhotonicBidiag_fin_two_of_subdiag_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 ≠ 0) (h10 : A 1 0 = 0) :
    PhotonicBidiagValidPivots A ∧ algPhotonicBidiag A = ⟨1, A, 1⟩ := by
  have hp0 : PhotonicValidPivotsVec (fun i : Fin 2 ↦ A i 0) 0 := by
    rw [photonicValidPivotsVec_iff]; intro p _ hp _; rcases show p = 0 by omega with rfl; exact h00
  have hr0 : photonicRatio (fun i : Fin 2 ↦ A i 0) 0 = 0 := by
    have h := (ocDescendingDiag_mulVec_photonicRatio (fun i ↦ A i 0) (k := 0) (by omega) hp0).2.2 1
      (by omega)
    rw [show 2 - 1 - 0 = 1 by rfl, ocDescendingDiag_succ_of_lt (by omega), ocDescendingDiag_zero,
      Matrix.one_mul] at h
    change (givensHat 2 0 1 (photonicRatio (fun i ↦ A i 0) 0) *ᵥ fun i ↦ A i 0) 1 = 0 at h
    rw [givensHat_mulVec_apply (by decide : (0 : Fin 2) ≠ 1)] at h
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, h10, add_zero] at h
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right
      (Real.sqrt_ne_zero'.mpr (by positivity)))).resolve_right h00
  have hCc0 : photonicColCascade A 0 = 1 := by
    simp only [photonicColCascade, show 0 < min 2 2 by decide, ↓reduceDIte]
    rw [show 2 - 1 - 0 = 1 by rfl, ocDescendingDiag_succ_of_lt (by omega), ocDescendingDiag_zero,
      Matrix.one_mul]; simp [hr0]
  have hst1 : algPhotonicBidiagState A 1 = ⟨1, A, 1⟩ := by
    rw [algPhotonicBidiagState.eq_2, algPhotonicBidiagState.eq_1, hCc0,
      show photonicRowCascade (1 * A) 0 = 1 by simp [photonicRowCascade]]; simp
  have hst2 : algPhotonicBidiag A = ⟨1, A, 1⟩ := by
    rw [algPhotonicBidiag_def, algPhotonicBidiagState.eq_2, hst1,
      show photonicColCascade A 1 = 1 by simp [photonicColCascade],
      show photonicRowCascade (1 * A) 1 = 1 by simp [photonicRowCascade]]; simp
  refine ⟨?_, hst2⟩; rw [photonicBidiagValidPivots_iff]; intro k hk
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
  · exact ⟨hp0, fun _ ↦ by rw [photonicValidPivotsVec_iff]; intro p hp1 hp; omega⟩
  · exact ⟨by rw [photonicValidPivotsVec_iff]; intro p hp1 hp; omega, fun h ↦ by omega⟩

end Papers.arxiv_2602_18950
