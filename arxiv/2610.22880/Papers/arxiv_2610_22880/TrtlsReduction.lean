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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2610_22880.FormatOneAndThree
public import Papers.arxiv_2610_22880.Reformulation
public import Papers.arxiv_2610_22880.TrtlsEquiv

/-!
# Section 3 Specialization to `(TRTLS)` and Corollary 2

Formalizes the Section 3 specialization of `(TRTLS)` (`13-03-26.tex`, lines 694–737) of *Solving
the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous
diagonalization via congruence* (`arXiv:2610.22880`), including:
- the repaired two-format reduction to Eq. (20) or Eq. (21) when `A` and `L` share
  a nontrivial null vector;
- Item 1 (`b = 0` criterion) for Eq. (20);
- Item 2 and Corollary 2 for Eq. (21);
- an overdetermined (`m = 3, n = 2, p = 1`) counterexample to the unqualified `rank(A) < n` claim
  on lines 699–703; and
- a joint non-vacuity witness for the `(TRTLS)` pipeline.

## Main declarations

- `Papers.arxiv_2610_22880.trls_common_nullspace_two_format_reduction`: repaired two-format
  reduction of `(TRTLS)` to Eq. (20) or Eq. (21) (`r > 0`) under common nullspace
  of `A` and `L`.
- `Papers.arxiv_2610_22880.trls_format1_isMinOn_iff`,
  `Papers.arxiv_2610_22880.trls_format1_isProbAttained_iff`,
  `Papers.arxiv_2610_22880.trls_format1_probOptVal_of_attained`: Section 3 Item 1
  characterization (`b = 0`) when `(TRTLS)` reduces to Eq. (20).
- `Papers.arxiv_2610_22880.corollary2_trls_format3_isMinOn_iff`,
  `Papers.arxiv_2610_22880.corollary2_trls_format3_isProbAttained_iff`,
  `Papers.arxiv_2610_22880.corollary2_trls_format3_probOptVal_of_attained`: Corollary 2
  (line 731) for `(TRTLS)` reduced to Eq. (21).
- `Papers.arxiv_2610_22880.counterexample_rankA_lt_n_format2`: overdetermined (`m = 3, n = 2,
  p = 1`) counterexample showing `rank(A) < n` with `L` full row rank does not rule out Format 2
  (Eq. (22)) or yield Eq. (9)/Eq. (10) without `ker(A) ∩ ker(L) ≠ {0}`.
- `Papers.arxiv_2610_22880.witness_trls_joint_nonvacuity`: joint non-vacuity witness for the
  `(TRTLS)` pipeline.

## Source correspondence

Corresponds to `13-03-26.tex`, Section 3, lines 694–737.

## Formalization Notes

See `README.md#formalization-notes` Section 3 for the common-kernel hypothesis on lines
699–703.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2610_22880

section PrivateHelpers

private lemma dotProduct_mulVec_left_trls {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix n m ℝ) (a : n → ℝ) (z : m → ℝ) :
    a ⬝ᵥ (P *ᵥ z) = (Pᵀ *ᵥ a) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma quad_mulVec_congr_trls {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix n m ℝ) (A : Matrix n n ℝ) (z : m → ℝ) :
    (P *ᵥ z) ⬝ᵥ A *ᵥ (P *ᵥ z) = z ⬝ᵥ (Pᵀ * A * P) *ᵥ z := by
  rw [dotProduct_comm, dotProduct_mulVec_left_trls, dotProduct_comm,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma quad_submatrix_equiv_trls {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M : Matrix n n ℝ) (y : m → ℝ) :
    (y ∘ e.symm) ⬝ᵥ M *ᵥ (y ∘ e.symm) = y ⬝ᵥ (M.submatrix e e) *ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e.symm_apply_apply, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [e.symm_apply_apply]

private lemma trls_quad_num_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (Aᵀ * A) *ᵥ x - 2 * ((Aᵀ *ᵥ b) ⬝ᵥ x) + (b ⬝ᵥ b) := by
  have h0 : 0 ≤ (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hW : x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  have ha : (Aᵀ *ᵥ b) ⬝ᵥ x = b ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hnum : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) =
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) - 2 * (b ⬝ᵥ (A *ᵥ x)) + (b ⬝ᵥ b) := by
    simp only [dotProduct, Pi.sub_apply]
    have hterm : ∀ i : m,
        ((A *ᵥ x) i - b i) * ((A *ᵥ x) i - b i) =
          (A *ᵥ x) i * (A *ᵥ x) i - 2 * (b i * (A *ᵥ x) i) + b i * b i := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

end PrivateHelpers

section TrlsReductionAndCorollaries

/-- **Repaired two-format reduction for `(TRTLS)`** (Section 3, lines 699–703): when `0 < ρ`,
`ρ • (Lᵀ * L)` is singular (`k < n`), and `A` and `L` share a nontrivial common null vector
`x₀ ≠ 0` (`A *ᵥ x₀ = 0` and `L *ᵥ x₀ = 0`, strengthening `rank(A) < n`), `(TRTLS)` transforms
exclusively into Format 1 (Eq. (20)) or Format 3 (Eq. (21)) with `r > 0`. -/
theorem trls_common_nullspace_two_format_reduction {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (L : Matrix (Fin p) (Fin n) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hB_sing : ¬ IsUnit (ρ • (Lᵀ * L)))
    (hcommon : ∃ x₀ : Fin n → ℝ, x₀ ≠ 0 ∧ A *ᵥ x₀ = 0 ∧ L *ᵥ x₀ = 0) :
    ∃ (k : ℕ) (δ β : Fin k → ℝ) (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ),
      k < n ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 ≤ β i) ∧
      A₁ = Matrix.diagonal β ∧ D₁ = Matrix.diagonal δ ∧ A₁.PosSemidef ∧ D₁.PosDef ∧
      ((∃ (r : ℕ) (pVec : Fin k → ℝ)
          (M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ)
          (Φ : (Fin k → ℝ) × (Fin r → ℝ) ≃ (Fin n → ℝ)),
          0 < r ∧ M.PosDef ∧
          (∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (pVec ⬝ᵥ u) + (b ⬝ᵥ b)) ∧
          (∀ u v, trlsFractionalObj A b L ρ (Φ (u, v)) =
            format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M u v) ∧
          probOptVal (trlsFractionalObj A b L ρ) =
            probOptVal (fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦
              format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M uv.1 uv.2) ∧
          (IsProbAttained (trlsFractionalObj A b L ρ) ↔
            IsProbAttained (fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦
              format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M uv.1 uv.2))) ∨
       (∃ (s r : ℕ) (γ : Fin s → ℝ) (W₃ : Matrix (Fin s) (Fin s) ℝ)
          (pVec : Fin k → ℝ) (qVec : Fin s → ℝ)
          (M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ)
          (Φ : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ≃ (Fin n → ℝ)),
          0 < s ∧ 0 < r ∧ (∀ j, 0 < γ j) ∧
          W₃ = Matrix.diagonal γ ∧ W₃.PosDef ∧ M.PosDef ∧
          (∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
            0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (pVec ⬝ᵥ u) +
              v ⬝ᵥ W₃ *ᵥ v - 2 * (qVec ⬝ᵥ v) + (b ⬝ᵥ b)) ∧
          (∀ u v ω, trlsFractionalObj A b L ρ (Φ (u, v, ω)) =
            format3Obj A₁ D₁ W₃ pVec qVec (b ⬝ᵥ b) M u v ω) ∧
          probOptVal (trlsFractionalObj A b L ρ) =
            probOptVal (fun uvw : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
              format3Obj A₁ D₁ W₃ pVec qVec (b ⬝ᵥ b) M uvw.1 uvw.2.1 uvw.2.2) ∧
          (IsProbAttained (trlsFractionalObj A b L ρ) ↔
            IsProbAttained (fun uvw : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
              format3Obj A₁ D₁ W₃ pVec qVec (b ⬝ᵥ b) M uvw.1 uvw.2.1 uvw.2.2)))) := by
  let W : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A
  let B : Matrix (Fin n) (Fin n) ℝ := ρ • (Lᵀ * L)
  let a : Fin n → ℝ := Aᵀ *ᵥ b
  let α : ℝ := b ⬝ᵥ b
  have hW_psd : W.PosSemidef := by
    simpa only [W, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hB_psd : B.PosSemidef := by
    simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self L).smul hρ.le
  have hg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α :=
    trls_quad_num_nonneg A b
  have hfun_eq : trlsFractionalObj A b L ρ = genTrlsObj W B a α :=
    funext (trlsFractionalObj_eq_genTrlsObj A b L ρ)
  obtain ⟨k, P, δ, β, hk, hP, hδ, hβ, hformats⟩ :=
    lemma1_simultaneous_congruence_formats hB_psd hW_psd hB_sing
  simp only [Fintype.card_fin] at hk
  refine ⟨k, δ, β, Matrix.diagonal β, Matrix.diagonal δ, hk, hδ, hβ, rfl, rfl,
    Matrix.posSemidef_diagonal_iff.mpr hβ, Matrix.posDef_diagonal_iff.mpr hδ, ?_⟩
  rcases hformats with ⟨r, e, hr, hB_diag, hW_diag⟩ |
    ⟨s, r, e, γ, hs, hr, hγ, hB_diag, hW_diag⟩ |
    ⟨s, e, γ, hs, hγ, hB_diag, hW_diag⟩
  · obtain ⟨pVec, M, Φ, hM, hnum, hobj, hopt, hatt⟩ :=
      genTrls_format1_congruence_bridge a α hg hP e hB_diag hW_diag
    refine Or.inl ⟨r, pVec, M, Φ, hr, hM, hnum, fun u v ↦ ?_, ?_, ?_⟩
    · rw [hfun_eq]; exact hobj u v
    · rw [hfun_eq]; exact hopt.symm
    · rw [hfun_eq]; exact hatt.symm
  · obtain ⟨pVec, qVec, M, Φ, hM, hnum, hobj, hopt, hatt⟩ :=
      genTrls_format3_congruence_bridge a α hg hP e hB_diag hW_diag
    refine Or.inr ⟨s, r, γ, Matrix.diagonal γ, pVec, qVec, M, Φ, hs, hr, hγ, rfl,
      Matrix.posDef_diagonal_iff.mpr hγ, hM, hnum, fun u v ω ↦ ?_, ?_, ?_⟩
    · rw [hfun_eq]; exact hobj u v ω
    · rw [hfun_eq]; exact hopt.symm
    · rw [hfun_eq]; exact hatt.symm
  · exfalso
    obtain ⟨x₀, hx₀_ne, hAx₀, hLx₀⟩ := hcommon
    have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    let y₀ : Fin k ⊕ Fin s → ℝ := (P⁻¹ *ᵥ x₀) ∘ e
    have hPy₀ : P *ᵥ (y₀ ∘ e.symm) = x₀ := by
      have hcomp : y₀ ∘ e.symm = P⁻¹ *ᵥ x₀ := by ext idx; simp [y₀]
      rw [hcomp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_det, Matrix.one_mulVec]
    have hBx₀ : x₀ ⬝ᵥ B *ᵥ x₀ = 0 := by
      dsimp only [B]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLx₀]
      simp [dotProduct]
    have hWx₀ : x₀ ⬝ᵥ W *ᵥ x₀ = 0 := by
      dsimp only [W]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAx₀]
      simp [dotProduct]
    rw [← hPy₀, quad_mulVec_congr_trls, quad_submatrix_equiv_trls, hB_diag] at hBx₀
    simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at hBx₀
    have hBx₀' : ∑ a₁ : Fin k, δ a₁ * (y₀ (Sum.inl a₁) * y₀ (Sum.inl a₁)) = 0 := by
      simpa only [mul_left_comm] using hBx₀
    have hy_left : ∀ i : Fin k, y₀ (Sum.inl i) = 0 := by
      intro i
      have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        mul_nonneg (hδ j).le (mul_self_nonneg _))).mp hBx₀' i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hsum0 with hδ0 | hy2
      · exact absurd hδ0 (hδ i).ne'
      · exact mul_self_eq_zero.mp hy2
    rw [← hPy₀, quad_mulVec_congr_trls, quad_submatrix_equiv_trls, hW_diag] at hWx₀
    simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, hy_left, mul_zero, Finset.sum_const_zero, zero_add] at hWx₀
    have hWx₀' : ∑ a₂ : Fin s, γ a₂ * (y₀ (Sum.inr a₂) * y₀ (Sum.inr a₂)) = 0 := by
      simpa only [mul_left_comm] using hWx₀
    have hy_right : ∀ j : Fin s, y₀ (Sum.inr j) = 0 := by
      intro j
      have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦
        mul_nonneg (hγ l).le (mul_self_nonneg _))).mp hWx₀' j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hsum0 with hγ0 | hy2
      · exact absurd hγ0 (hγ j).ne'
      · exact mul_self_eq_zero.mp hy2
    have hy₀_zero : y₀ = 0 := by
      ext (i | j)
      · exact hy_left i
      · exact hy_right j
    apply hx₀_ne
    rw [← hPy₀, hy₀_zero]
    simp

/-- **Section 3 Item 1 (solution characterization, lines 705–706)**: when `(TRTLS)` is
decomposed into Eq. (20) (`r > 0`), a point `Φ (uStar, vStar)` is a global minimizer if
and only if `b = 0` and `uStar = 0` (with `vStar ∈ ℝ^r` arbitrary). -/
theorem trls_format1_isMinOn_iff {m n p k r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (ρ : ℝ)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef)
    (pVec : Fin k → ℝ)
    {M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ} (hM : M.PosDef)
    (Φ : (Fin k → ℝ) × (Fin r → ℝ) ≃ (Fin n → ℝ))
    (hnum : ∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (pVec ⬝ᵥ u) + (b ⬝ᵥ b))
    (hobj : ∀ u v, trlsFractionalObj A b L ρ (Φ (u, v)) =
      format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M u v)
    (uStar : Fin k → ℝ) (vStar : Fin r → ℝ) :
    IsMinOn (trlsFractionalObj A b L ρ) Set.univ (Φ (uStar, vStar)) ↔
      b = 0 ∧ uStar = 0 := by
  have hcomp : trlsFractionalObj A b L ρ ∘ Φ =
      fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦ format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M uv.1 uv.2 := by
    ext ⟨u, v⟩; exact hobj u v
  rw [← isMinOn_univ_comp_equiv_iff (trlsFractionalObj A b L ρ) Φ (uStar, vStar), hcomp,
    format1_isMinOn_iff hr hD₁ hM hnum uStar vStar, dotProduct_self_eq_zero]

/-- **Section 3 Item 1 (attainment criterion, lines 705–706)**: when `(TRTLS)` is decomposed into
Eq. (20) (`r > 0`), `(TRTLS)` is attained if and only if `b = 0`. -/
theorem trls_format1_isProbAttained_iff {m n p k r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (ρ : ℝ)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef)
    (pVec : Fin k → ℝ)
    {M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ} (hM : M.PosDef)
    (Φ : (Fin k → ℝ) × (Fin r → ℝ) ≃ (Fin n → ℝ))
    (hnum : ∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (pVec ⬝ᵥ u) + (b ⬝ᵥ b))
    (hobj : ∀ u v, trlsFractionalObj A b L ρ (Φ (u, v)) =
      format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M u v) :
    IsProbAttained (trlsFractionalObj A b L ρ) ↔ b = 0 := by
  have hcomp : trlsFractionalObj A b L ρ ∘ Φ =
      fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦ format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M uv.1 uv.2 := by
    ext ⟨u, v⟩; exact hobj u v
  rw [← isProbAttained_comp_equiv (trlsFractionalObj A b L ρ) Φ, hcomp,
    format1_isProbAttained_iff hr hD₁ hM hnum, dotProduct_self_eq_zero]

/-- **Section 3 Item 1 (optimal value, lines 705–706)**: when `(TRTLS)` is decomposed into
Eq. (20) and `b = 0`, its global infimum is `0`. -/
theorem trls_format1_probOptVal_of_attained {m n p k r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (ρ : ℝ)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef)
    (pVec : Fin k → ℝ)
    {M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ} (hM : M.PosDef)
    (Φ : (Fin k → ℝ) × (Fin r → ℝ) ≃ (Fin n → ℝ))
    (hnum : ∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (pVec ⬝ᵥ u) + (b ⬝ᵥ b))
    (hobj : ∀ u v, trlsFractionalObj A b L ρ (Φ (u, v)) =
      format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M u v)
    (hb : b = 0) :
    probOptVal (trlsFractionalObj A b L ρ) = 0 := by
  have hcomp : trlsFractionalObj A b L ρ ∘ Φ =
      fun uv : (Fin k → ℝ) × (Fin r → ℝ) ↦ format1Obj A₁ D₁ pVec (b ⬝ᵥ b) M uv.1 uv.2 := by
    ext ⟨u, v⟩; exact hobj u v
  rw [← probOptVal_comp_equiv (trlsFractionalObj A b L ρ) Φ, hcomp]
  exact format1_probOptVal_of_attained hD₁ hM hnum (by simp [hb])

/-- **Corollary 2 (line 731, solution characterization)**: when `(TRTLS)` is
decomposed into Eq. (21) with diagonal `W₃ = Matrix.diagonal γ` (`γ_j > 0`), a point
`Φ (uStar, vStar, ωStar)` is a global minimizer if and only if `uStar = 0`,
`vStar j = qVec j / γ j` for all `j`, `ωStar ∈ ℝ^r` is arbitrary, and
`‖b‖² = ∑_{j=1}^s q_j² / γ_j`. -/
theorem corollary2_trls_format3_isMinOn_iff {m n p k s r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (ρ : ℝ)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef)
    {γ : Fin s → ℝ} (hγ : ∀ j : Fin s, 0 < γ j)
    (pVec : Fin k → ℝ) (qVec : Fin s → ℝ)
    {M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ} (hM : M.PosDef)
    (Φ : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ≃ (Fin n → ℝ))
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (pVec ⬝ᵥ u) +
        v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (qVec ⬝ᵥ v) + (b ⬝ᵥ b))
    (hobj : ∀ u v ω, trlsFractionalObj A b L ρ (Φ (u, v, ω)) =
      format3Obj A₁ D₁ (Matrix.diagonal γ) pVec qVec (b ⬝ᵥ b) M u v ω)
    (uStar : Fin k → ℝ) (vStar : Fin s → ℝ) (ωStar : Fin r → ℝ) :
    IsMinOn (trlsFractionalObj A b L ρ) Set.univ (Φ (uStar, vStar, ωStar)) ↔
      uStar = 0 ∧ (∀ j : Fin s, vStar j = qVec j / γ j) ∧
        b ⬝ᵥ b = ∑ j : Fin s, (qVec j) ^ 2 / γ j := by
  have hcomp : trlsFractionalObj A b L ρ ∘ Φ =
      fun z : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
        format3Obj A₁ D₁ (Matrix.diagonal γ) pVec qVec (b ⬝ᵥ b) M z.1 z.2.1 z.2.2 := by
    ext ⟨u, v, ω⟩; exact hobj u v ω
  rw [← isMinOn_univ_comp_equiv_iff (trlsFractionalObj A b L ρ) Φ (uStar, vStar, ωStar), hcomp,
    format3_isMinOn_iff hr hD₁ hM hnum uStar vStar ωStar]
  have hcomplete : ∀ v : Fin s → ℝ,
      v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (qVec ⬝ᵥ v) + (b ⬝ᵥ b) =
        (∑ j : Fin s, γ j * (v j - qVec j / γ j) ^ 2) +
          (b ⬝ᵥ b - ∑ j : Fin s, (qVec j) ^ 2 / γ j) := by
    intro v
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    have hterm : ∀ j : Fin s,
        v j * (γ j * v j) - 2 * (qVec j * v j) =
          γ j * (v j - qVec j / γ j) ^ 2 - (qVec j) ^ 2 / γ j := fun j ↦ by
      have hγj : γ j ≠ 0 := (hγ j).ne'
      field_simp [hγj]; ring
    have hsum : (∑ j : Fin s, v j * (γ j * v j)) - (∑ j : Fin s, 2 * (qVec j * v j)) =
        ∑ j : Fin s, (γ j * (v j - qVec j / γ j) ^ 2 - (qVec j) ^ 2 / γ j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsum, Finset.sum_sub_distrib]; ring
  have hgap_nonneg : 0 ≤ b ⬝ᵥ b - ∑ j : Fin s, (qVec j) ^ 2 / γ j := by
    let v₀ : Fin s → ℝ := fun j ↦ qVec j / γ j
    have h0 := hnum 0 v₀
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, zero_add] at h0
    rw [hcomplete] at h0
    have hsq0 : ∑ j : Fin s, γ j * (v₀ j - qVec j / γ j) ^ 2 = 0 := by simp [v₀]
    linarith
  constructor
  · rintro ⟨hu, hv_quad⟩
    rw [hcomplete] at hv_quad
    have hsq_nonneg : 0 ≤ ∑ j : Fin s, γ j * (vStar j - qVec j / γ j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ j).le (sq_nonneg _)
    have hsq_zero : ∑ j : Fin s, γ j * (vStar j - qVec j / γ j) ^ 2 = 0 := by linarith
    refine ⟨hu, fun j ↦ ?_, by linarith⟩
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦
      mul_nonneg (hγ l).le (sq_nonneg _))).mp hsq_zero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj0 with hγ0 | hdiff0
    · exact absurd hγ0 (hγ j).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
  · rintro ⟨hu, hv, hb⟩
    refine ⟨hu, ?_⟩
    rw [hcomplete]
    have hsq0 : ∑ j : Fin s, γ j * (vStar j - qVec j / γ j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hv j]
    linarith

/-- **Corollary 2 (line 731, attainment criterion)**: when `(TRTLS)` is
decomposed into Eq. (21) with diagonal `W₃ = Matrix.diagonal γ` (`γ_j > 0`), `(TRTLS)` is
attained if and only if `‖b‖² = ∑_{j=1}^s q_j² / γ_j`. -/
theorem corollary2_trls_format3_isProbAttained_iff {m n p k s r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (ρ : ℝ)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef)
    {γ : Fin s → ℝ} (hγ : ∀ j : Fin s, 0 < γ j)
    (pVec : Fin k → ℝ) (qVec : Fin s → ℝ)
    {M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ} (hM : M.PosDef)
    (Φ : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ≃ (Fin n → ℝ))
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (pVec ⬝ᵥ u) +
        v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (qVec ⬝ᵥ v) + (b ⬝ᵥ b))
    (hobj : ∀ u v ω, trlsFractionalObj A b L ρ (Φ (u, v, ω)) =
      format3Obj A₁ D₁ (Matrix.diagonal γ) pVec qVec (b ⬝ᵥ b) M u v ω) :
    IsProbAttained (trlsFractionalObj A b L ρ) ↔
      b ⬝ᵥ b = ∑ j : Fin s, (qVec j) ^ 2 / γ j := by
  rw [isProbAttained_iff]
  constructor
  · rintro ⟨xStar, hmin⟩
    obtain ⟨⟨uStar, vStar, ωStar⟩, rfl⟩ := Φ.surjective xStar
    exact ((corollary2_trls_format3_isMinOn_iff hr A b L ρ hD₁ hγ pVec qVec hM Φ hnum hobj
      uStar vStar ωStar).mp hmin).2.2
  · intro hb
    let vStar : Fin s → ℝ := fun j ↦ qVec j / γ j
    refine ⟨Φ (0, vStar, 0), ?_⟩
    exact (corollary2_trls_format3_isMinOn_iff hr A b L ρ hD₁ hγ pVec qVec hM Φ hnum hobj
      0 vStar 0).mpr ⟨rfl, fun _ ↦ rfl, hb⟩

/-- **Corollary 2 (optimal value)**: when `(TRTLS)` is decomposed into
Eq. (21) with diagonal `W₃ = Matrix.diagonal γ` and attained, its global infimum is
`0`. -/
theorem corollary2_trls_format3_probOptVal_of_attained {m n p k s r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (ρ : ℝ)
    {A₁ D₁ : Matrix (Fin k) (Fin k) ℝ} (hD₁ : D₁.PosDef) (γ : Fin s → ℝ)
    (pVec : Fin k → ℝ) (qVec : Fin s → ℝ)
    {M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ} (hM : M.PosDef)
    (Φ : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ≃ (Fin n → ℝ))
    (hnum : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (pVec ⬝ᵥ u) +
        v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (qVec ⬝ᵥ v) + (b ⬝ᵥ b))
    (hobj : ∀ u v ω, trlsFractionalObj A b L ρ (Φ (u, v, ω)) =
      format3Obj A₁ D₁ (Matrix.diagonal γ) pVec qVec (b ⬝ᵥ b) M u v ω)
    (hatt : IsProbAttained (trlsFractionalObj A b L ρ)) :
    probOptVal (trlsFractionalObj A b L ρ) = 0 := by
  have hcomp : trlsFractionalObj A b L ρ ∘ Φ =
      fun z : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
        format3Obj A₁ D₁ (Matrix.diagonal γ) pVec qVec (b ⬝ᵥ b) M z.1 z.2.1 z.2.2 := by
    ext ⟨u, v, ω⟩; exact hobj u v ω
  rw [← probOptVal_comp_equiv (trlsFractionalObj A b L ρ) Φ, hcomp]
  rw [← isProbAttained_comp_equiv (trlsFractionalObj A b L ρ) Φ, hcomp] at hatt
  exact format3_probOptVal_of_attained hr hD₁ hM hnum hatt

end TrlsReductionAndCorollaries

section CounterexampleAndWitness

/-- **Counterexample 3 (omitted common-kernel hypothesis on lines 699–703)**: on the genuine
overdetermined (`m = 3 > 2 = n`, `p = 1 ≤ 2`) system `A = ![![0, 1], ![0, 0], ![0, 0]]`
(`A.rank < 2` and `Aᵀ * A` singular), full row-rank `L = ![![1, 0]]` (`L.rank = 1`, `ρ • (Lᵀ * L)`
singular), `ρ = 1 > 0`, and `b = ![1, 0, 0]`, we have `ker(A) ∩ ker(L) = {0}` (`r = n - k - s = 0`),
so:
1. `(TRTLS)` is in Format 2 (Eq. (22)) with `k = 1, s = 1, r = 0` (`A₁ = 0, D₁ = 1, W₃ = 1,
   M = 1`) and attains its minimum `0` at `(0, 1)ᵀ`; and
2. no invertible `P` can put `(ρ • (Lᵀ * L), Aᵀ * A)` into Eq. (9) or Eq. (10),
   refuting the unqualified claim on lines 699–703 that `rank(A) < n` alone excludes Format 2. -/
theorem counterexample_rankA_lt_n_format2 :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0], ![0, 0]]
    let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let b : Fin 3 → ℝ := ![1, 0, 0]
    let ρ : ℝ := 1
    0 < ρ ∧
      A.rank < 2 ∧
      L.rank = 1 ∧
      ¬ IsUnit (Aᵀ * A) ∧
      ¬ IsUnit (ρ • (Lᵀ * L)) ∧
      (∀ x₀ : Fin 2 → ℝ, A *ᵥ x₀ = 0 → L *ᵥ x₀ = 0 → x₀ = 0) ∧
      (∀ u v : Fin 1 → ℝ,
        trlsFractionalObj A b L ρ
            (Sum.elim u v ∘ (finSumFinEquiv (m := 1) (n := 1)).symm) =
          format2Obj (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0 ![1] 1 1 u v) ∧
      IsMinOn (trlsFractionalObj A b L ρ) Set.univ ![0, 1] ∧
      probOptVal (trlsFractionalObj A b L ρ) = 0 ∧
      ¬ (∃ (k : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ) (δ β : Fin k → ℝ),
          k < 2 ∧ IsUnit P ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 ≤ β i) ∧
          ((∃ (r : ℕ) (e : Fin k ⊕ Fin r ≃ Fin 2), 0 < r ∧
              (Pᵀ * (ρ • (Lᵀ * L)) * P).submatrix e e =
                Matrix.diagonal (Sum.elim δ (fun _ ↦ 0)) ∧
              (Pᵀ * (Aᵀ * A) * P).submatrix e e =
                Matrix.diagonal (Sum.elim β (fun _ ↦ 0))) ∨
           (∃ (s r : ℕ) (e : Fin k ⊕ Fin s ⊕ Fin r ≃ Fin 2) (γ : Fin s → ℝ),
              0 < s ∧ 0 < r ∧ (∀ j, 0 < γ j) ∧
              (Pᵀ * (ρ • (Lᵀ * L)) * P).submatrix e e =
                Matrix.diagonal (Sum.elim δ (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))) ∧
              (Pᵀ * (Aᵀ * A) * P).submatrix e e =
                Matrix.diagonal (Sum.elim β (Sum.elim γ (fun _ ↦ 0)))))) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0], ![0, 0]]
  set L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  set b : Fin 3 → ℝ := ![1, 0, 0]
  set ρ : ℝ := 1
  have hA_rank : A.rank < 2 := by
    have hsupp : Function.support A.row ⊆ ({0} : Finset (Fin 3)) := by
      intro i hi
      fin_cases i
      · simp
      · exfalso; apply hi; ext j; fin_cases j <;> simp [A]
      · exfalso; apply hi; ext j; fin_cases j <;> simp [A]
    have hle := Matrix.rank_le_card_of_support_subset A {0} hsupp
    simp only [Finset.card_singleton] at hle
    omega
  have hL_rank : L.rank = 1 := by
    have hle : L.rank ≤ 1 := Matrix.rank_le_height L
    let R : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    have hLR : L * R = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [L, R, Matrix.mul_apply, Fin.sum_univ_two]
    have hge : 1 ≤ L.rank := by
      calc (1 : ℕ) = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp [Matrix.rank_one]
        _ = (L * R).rank := by rw [hLR]
        _ ≤ L.rank := Matrix.rank_mul_le_left L R
    omega
  have hATA : Aᵀ * A = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_sing : ¬ IsUnit (Aᵀ * A) := by
    intro hu
    have hdet := (Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp hu
    have h0 : (Aᵀ * A).det = 0 := by rw [hATA, Matrix.det_diagonal]; simp
    rw [h0] at hdet
    exact not_isUnit_zero hdet
  have hLTL : Lᵀ * L = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply]
  have hB_sing : ¬ IsUnit (ρ • (Lᵀ * L)) := by
    intro hu
    have hdet := (Matrix.isUnit_iff_isUnit_det (ρ • (Lᵀ * L))).mp hu
    have hdiag : ρ • (Lᵀ * L) = Matrix.diagonal ![1, 0] := by
      rw [hLTL]; ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
    have h0 : (ρ • (Lᵀ * L)).det = 0 := by rw [hdiag, Matrix.det_diagonal]; simp
    rw [h0] at hdet
    exact not_isUnit_zero hdet
  have hker : ∀ x₀ : Fin 2 → ℝ, A *ᵥ x₀ = 0 → L *ᵥ x₀ = 0 → x₀ = 0 := by
    intro x₀ hAx hLx
    have h0 : x₀ 0 = 0 := by
      have := congrFun hLx 0
      simpa [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h1 : x₀ 1 = 0 := by
      have := congrFun hAx 0
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    ext i; fin_cases i <;> simp [h0, h1]
  have hfmt2 : ∀ u v : Fin 1 → ℝ,
      trlsFractionalObj A b L ρ
          (Sum.elim u v ∘ (finSumFinEquiv (m := 1) (n := 1)).symm) =
        format2Obj (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0 ![1] 1 1 u v := by
    intro u v
    rw [trlsFractionalObj_def, format2Obj_def]
    have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
    have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
    simp [A, L, b, ρ, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_two, h0, h1]
    ring
  have hmin : IsMinOn (trlsFractionalObj A b L ρ) Set.univ ![0, 1] := by
    intro x _
    change trlsFractionalObj A b L ρ ![0, 1] ≤ trlsFractionalObj A b L ρ x
    have h0 : trlsFractionalObj A b L ρ ![0, 1] = 0 := by
      rw [trlsFractionalObj_def]
      simp [A, L, b, ρ, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two]
    have h_num : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) = (x 1 - 1) * (x 1 - 1) := by
      simp [A, b, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    have h_den : x ⬝ᵥ x + 1 = x 0 * x 0 + x 1 * x 1 + 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have h_reg : ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x)) = x 0 * x 0 := by
      simp [L, ρ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [h0, trlsFractionalObj_def, h_num, h_den, h_reg]
    have hx0 : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
    have hx1 : 0 ≤ (x 1 - 1) * (x 1 - 1) := mul_self_nonneg (x 1 - 1)
    have hden : 0 < x 0 * x 0 + x 1 * x 1 + 1 := by nlinarith [mul_self_nonneg (x 1)]
    have hfrac : 0 ≤ (x 1 - 1) * (x 1 - 1) / (x 0 * x 0 + x 1 * x 1 + 1) :=
      div_nonneg hx1 hden.le
    linarith
  have hopt : probOptVal (trlsFractionalObj A b L ρ) = 0 := by
    rw [probOptVal_eq_of_isMinOn hmin, trlsFractionalObj_def]
    simp [A, L, b, ρ, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two]
  have hno13 :
      ¬ (∃ (k : ℕ) (P : Matrix (Fin 2) (Fin 2) ℝ) (δ β : Fin k → ℝ),
          k < 2 ∧ IsUnit P ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 ≤ β i) ∧
          ((∃ (r : ℕ) (e : Fin k ⊕ Fin r ≃ Fin 2), 0 < r ∧
              (Pᵀ * (ρ • (Lᵀ * L)) * P).submatrix e e =
                Matrix.diagonal (Sum.elim δ (fun _ ↦ 0)) ∧
              (Pᵀ * (Aᵀ * A) * P).submatrix e e =
                Matrix.diagonal (Sum.elim β (fun _ ↦ 0))) ∨
           (∃ (s r : ℕ) (e : Fin k ⊕ Fin s ⊕ Fin r ≃ Fin 2) (γ : Fin s → ℝ),
              0 < s ∧ 0 < r ∧ (∀ j, 0 < γ j) ∧
              (Pᵀ * (ρ • (Lᵀ * L)) * P).submatrix e e =
                Matrix.diagonal (Sum.elim δ (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))) ∧
              (Pᵀ * (Aᵀ * A) * P).submatrix e e =
                Matrix.diagonal (Sum.elim β (Sum.elim γ (fun _ ↦ 0)))))) := by
    rintro ⟨k, P, δ, β, _, hP, _, _, hcases⟩
    have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hvanish : ∀ x₀ : Fin 2 → ℝ,
        x₀ ⬝ᵥ (ρ • (Lᵀ * L)) *ᵥ x₀ = 0 → x₀ ⬝ᵥ (Aᵀ * A) *ᵥ x₀ = 0 → x₀ = 0 := by
      intro x₀ hBx₀ hWx₀
      have hL_sq : (L *ᵥ x₀) ⬝ᵥ (L *ᵥ x₀) = 0 := by
        have hEq : x₀ ⬝ᵥ (ρ • (Lᵀ * L)) *ᵥ x₀ = ρ * ((L *ᵥ x₀) ⬝ᵥ (L *ᵥ x₀)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
            dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        rw [hEq] at hBx₀
        simpa [ρ] using hBx₀
      have hA_sq : (A *ᵥ x₀) ⬝ᵥ (A *ᵥ x₀) = 0 := by
        have hEq : x₀ ⬝ᵥ (Aᵀ * A) *ᵥ x₀ = (A *ᵥ x₀) ⬝ᵥ (A *ᵥ x₀) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, dotProduct_comm]
        rwa [← hEq]
      exact hker x₀ (dotProduct_self_eq_zero.mp hA_sq) (dotProduct_self_eq_zero.mp hL_sq)
    rcases hcases with ⟨r, e, hr, hB_diag, hW_diag⟩ | ⟨s, r, e, γ, hs, hr, _, hB_diag, hW_diag⟩
    · let y₀ : Fin k ⊕ Fin r → ℝ := Sum.elim 0 (Pi.single ⟨0, hr⟩ 1)
      let x₀ : Fin 2 → ℝ := P *ᵥ (y₀ ∘ e.symm)
      have hy₀_ne : y₀ ∘ e.symm ≠ 0 := by
        intro h0
        have := congrFun h0 (e (Sum.inr ⟨0, hr⟩))
        simp [y₀] at this
      have hBx₀ : x₀ ⬝ᵥ (ρ • (Lᵀ * L)) *ᵥ x₀ = 0 := by
        dsimp only [x₀]
        rw [quad_mulVec_congr_trls, quad_submatrix_equiv_trls, hB_diag]
        simp [y₀, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type]
      have hWx₀ : x₀ ⬝ᵥ (Aᵀ * A) *ᵥ x₀ = 0 := by
        dsimp only [x₀]
        rw [quad_mulVec_congr_trls, quad_submatrix_equiv_trls, hW_diag]
        simp [y₀, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type]
      have hx₀_zero : x₀ = 0 := hvanish x₀ hBx₀ hWx₀
      apply hy₀_ne
      calc y₀ ∘ e.symm = (P⁻¹ * P) *ᵥ (y₀ ∘ e.symm) := by
            rw [Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec]
        _ = P⁻¹ *ᵥ x₀ := (Matrix.mulVec_mulVec _ P⁻¹ P).symm
        _ = 0 := by rw [hx₀_zero, Matrix.mulVec_zero]
    · let y₀ : Fin k ⊕ Fin s ⊕ Fin r → ℝ :=
        Sum.elim 0 (Sum.elim 0 (Pi.single ⟨0, hr⟩ 1))
      let x₀ : Fin 2 → ℝ := P *ᵥ (y₀ ∘ e.symm)
      have hy₀_ne : y₀ ∘ e.symm ≠ 0 := by
        intro h0
        have := congrFun h0 (e (Sum.inr (Sum.inr ⟨0, hr⟩)))
        simp [y₀] at this
      have hBx₀ : x₀ ⬝ᵥ (ρ • (Lᵀ * L)) *ᵥ x₀ = 0 := by
        dsimp only [x₀]
        rw [quad_mulVec_congr_trls, quad_submatrix_equiv_trls, hB_diag]
        simp [y₀, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type]
      have hWx₀ : x₀ ⬝ᵥ (Aᵀ * A) *ᵥ x₀ = 0 := by
        dsimp only [x₀]
        rw [quad_mulVec_congr_trls, quad_submatrix_equiv_trls, hW_diag]
        simp [y₀, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type]
      have hx₀_zero : x₀ = 0 := hvanish x₀ hBx₀ hWx₀
      apply hy₀_ne
      calc y₀ ∘ e.symm = (P⁻¹ * P) *ᵥ (y₀ ∘ e.symm) := by
            rw [Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec]
        _ = P⁻¹ *ᵥ x₀ := (Matrix.mulVec_mulVec _ P⁻¹ P).symm
        _ = 0 := by rw [hx₀_zero, Matrix.mulVec_zero]
  exact ⟨zero_lt_one, hA_rank, hL_rank, hA_sing, hB_sing, hker, hfmt2, hmin, hopt, hno13⟩

/-- **Joint non-vacuity witness** for the `(TRTLS)` pipeline: for `m = 3, n = 3, p = 1`,
`A = diag(1, 2, 0)`, `L = (1  0  0)`, `ρ = 1`, and `b = (0, 2, 0)ᵀ`, all hypotheses of
`trls_common_nullspace_two_format_reduction` and `corollary2_trls_format3_isProbAttained_iff`
hold simultaneously, and `(TRTLS)` is attained at `(0, 1, 0)ᵀ` with optimal value `0`. -/
theorem witness_trls_joint_nonvacuity :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 0]
    let L : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
    let b : Fin 3 → ℝ := ![0, 2, 0]
    let ρ : ℝ := 1
    0 < ρ ∧
      ¬ IsUnit (ρ • (Lᵀ * L)) ∧
      (∃ x₀ : Fin 3 → ℝ, x₀ ≠ 0 ∧ A *ᵥ x₀ = 0 ∧ L *ᵥ x₀ = 0) ∧
      IsMinOn (trlsFractionalObj A b L ρ) Set.univ ![0, 1, 0] ∧
      IsProbAttained (trlsFractionalObj A b L ρ) ∧
      probOptVal (trlsFractionalObj A b L ρ) = 0 := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 0]
  set L : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
  set b : Fin 3 → ℝ := ![0, 2, 0]
  set ρ : ℝ := 1
  have hB_sing : ¬ IsUnit (ρ • (Lᵀ * L)) := by
    intro hu
    have hdet := (Matrix.isUnit_iff_isUnit_det (ρ • (Lᵀ * L))).mp hu
    have hrow : (ρ • (Lᵀ * L)) 1 = 0 := by
      ext j
      fin_cases j <;> simp [L, ρ, Matrix.mul_apply]
    have h0 : (ρ • (Lᵀ * L)).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero 1 (fun j ↦ congrFun hrow j)
    rw [h0] at hdet
    exact not_isUnit_zero hdet
  have hcommon : ∃ x₀ : Fin 3 → ℝ, x₀ ≠ 0 ∧ A *ᵥ x₀ = 0 ∧ L *ᵥ x₀ = 0 := by
    refine ⟨![0, 0, 1], ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 2
      simp at this
    · ext i
      fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
    · ext i
      fin_cases i
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmin : IsMinOn (trlsFractionalObj A b L ρ) Set.univ ![0, 1, 0] := by
    intro x _
    change trlsFractionalObj A b L ρ ![0, 1, 0] ≤ trlsFractionalObj A b L ρ x
    have h0 : trlsFractionalObj A b L ρ ![0, 1, 0] = 0 := by
      rw [trlsFractionalObj_def]
      simp [A, L, b, ρ, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have h_num : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) =
        x 0 * x 0 + (2 * x 1 - 2) * (2 * x 1 - 2) := by
      simp [A, b, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have h_den : x ⬝ᵥ x + 1 = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have h_reg : ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x)) = x 0 * x 0 := by
      simp [L, ρ, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [h0, trlsFractionalObj_def, h_num, h_den, h_reg]
    have hx0 : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
    have hx1 : 0 ≤ (2 * x 1 - 2) * (2 * x 1 - 2) := mul_self_nonneg (2 * x 1 - 2)
    have hden : 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 1 := by
      nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
    have hfrac : 0 ≤ (x 0 * x 0 + (2 * x 1 - 2) * (2 * x 1 - 2)) /
        (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 1) :=
      div_nonneg (by linarith) hden.le
    linarith
  have hatt : IsProbAttained (trlsFractionalObj A b L ρ) := by
    rw [isProbAttained_iff]
    exact ⟨![0, 1, 0], hmin⟩
  have hopt : probOptVal (trlsFractionalObj A b L ρ) = 0 := by
    rw [probOptVal_eq_of_isMinOn hmin, trlsFractionalObj_def]
    simp [A, L, b, ρ, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  exact ⟨zero_lt_one, hB_sing, hcommon, hmin, hatt, hopt⟩

end CounterexampleAndWitness

end Papers.arxiv_2610_22880
