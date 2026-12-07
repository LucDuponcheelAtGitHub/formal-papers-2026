module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26459.KernelValidation
public import Papers.arxiv_2609_26459.MaskedDomains

/-!
# Spectral Bound, Schur-Test, and Rank-One Transfer Certificates

General linear-algebraic spectral certification tools used to localize eigenvalues of large
symmetric matrices via finite-rank approximations and block-sector Gram certificates:

1. Symmetric row-sum (Schur) quadratic-form bound `abs_dotProduct_mulVec_le_of_isSymm`.
2. Gershgorin diagonal-dominance and congruence positive-semidefiniteness criteria
   (`posSemidef_of_diag_dom`, `posSemidef_of_congruence_diag_dom`, `posSemidef_two_by_two`,
   `posDef_two_by_two`).
3. Subspace Rayleigh-quotient bounds (`eigenvalues₀_ge_of_subspace`, `eigenvalues₀_le_of_codim`,
   `no_eigenvalue_in_open_interval_of_subspace_bounds`).
4. Scaled rank-one outer-product transfer bounds (`rankOneSum_lower_bound`,
   `rankOneSum_upper_bound`, `rankOneSum_trace_bound`).

## Main declarations

- `abs_dotProduct_mulVec_le_of_isSymm`, `posSemidef_of_diag_dom`,
  `posSemidef_of_congruence_diag_dom`, `posSemidef_two_by_two`, `posDef_two_by_two`,
  `eigenvalues₀_ge_of_subspace`, `eigenvalues₀_le_of_codim`,
  `no_eigenvalue_in_open_interval_of_subspace_bounds`, `rankOneSum_lower_bound`,
  `rankOneSum_upper_bound`, `rankOneSum_trace_bound`.

## Source correspondence

- Supporting exact-arithmetic spectral-localization infrastructure for Section 3 (`lines 431--440`)
  and Table 1 of `arXiv:2609.26459`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

section SpectralCertificates

theorem abs_dotProduct_mulVec_le_of_isSymm {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    (hM : M.IsSymm) {C : ℝ} (hC : ∀ i, ∑ j, |M i j| ≤ C) (v : EuclideanSpace ℝ I) :
    |v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ C * ‖v‖ ^ 2 := by
  have h1 : |v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ ∑ i, ∑ j, |M i j| * (|v.ofLp i| * |v.ofLp j|) := by
    simp only [dotProduct, mulVec]
    calc
      |∑ i, v.ofLp i * ∑ j, M i j * v.ofLp j|
          ≤ ∑ i, |v.ofLp i * ∑ j, M i j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |M i j| * (|v.ofLp i| * |v.ofLp j|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          calc
            |v.ofLp i| * |∑ j, M i j * v.ofLp j|
                ≤ |v.ofLp i| * ∑ j, |M i j * v.ofLp j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
            _ = ∑ j, |v.ofLp i| * |M i j * v.ofLp j| := Finset.mul_sum _ _ _
            _ = ∑ j, |M i j| * (|v.ofLp i| * |v.ofLp j|) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul]; ring
  have h2 : ∑ i, ∑ j, |M i j| * (|v.ofLp i| * |v.ofLp j|) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, |M i j| * (v.ofLp i ^ 2 + v.ofLp j ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : |v.ofLp i| * |v.ofLp j| ≤ (v.ofLp i ^ 2 + v.ofLp j ^ 2) / 2 := by
      have := two_mul_le_add_sq (|v.ofLp i|) (|v.ofLp j|)
      simp only [sq_abs] at this
      linarith
    have hm : 0 ≤ |M i j| := abs_nonneg _
    nlinarith
  have h3 : (1 / 2 : ℝ) * ∑ i, ∑ j, |M i j| * (v.ofLp i ^ 2 + v.ofLp j ^ 2) ≤ C * ‖v‖ ^ 2 := by
    have hsplit : ∑ i, ∑ j, |M i j| * (v.ofLp i ^ 2 + v.ofLp j ^ 2) =
        (∑ i, (∑ j, |M i j|) * v.ofLp i ^ 2) +
          (∑ j, (∑ i, |M i j|) * v.ofLp j ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    have hsym : ∀ j, ∑ i, |M i j| = ∑ i, |M j i| := fun j ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hM.apply j i]
    have ha : ∑ i, (∑ j, |M i j|) * v.ofLp i ^ 2 ≤ C * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _)
    have hb : ∑ j, (∑ i, |M i j|) * v.ofLp j ^ 2 ≤ C * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hsym j]
      exact mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)
    linarith
  exact h1.trans (h2.trans h3)

theorem posSemidef_of_diag_dom {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (hM : M.IsSymm) (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| ≤ M i i) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hM) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (M *ᵥ x)
  let E : Matrix I I ℝ := M - Matrix.diagonal M.diag
  have hE_symm : E.IsSymm := hM.sub (Matrix.isSymm_diagonal _)
  have hE_row : ∀ i, ∑ j, |E i j| = ∑ j ∈ Finset.univ.erase i, |M i j| := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : E i i = 0 := by simp [E]
    have hoff : ∑ j ∈ Finset.univ.erase i, |E i j| = ∑ j ∈ Finset.univ.erase i, |M i j| := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [E, Matrix.diagonal_apply_ne _ hne]
    rw [hdiag, abs_zero, zero_add, hoff]
  have hpos_sum : 0 ≤ ∑ i, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hdom i)) (sq_nonneg _)
  have hdecomp : x ⬝ᵥ (M *ᵥ x) =
      (∑ i, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2) +
        ((∑ i, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2) +
          x ⬝ᵥ (E *ᵥ x)) := by
    have hM_eq : M = Matrix.diagonal M.diag + E := by simp [E]
    conv_lhs => rw [hM_eq, Matrix.add_mulVec, dotProduct_add]
    simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
    have h1 : (∑ i, x i * (M i i * x i)) = ∑ i, M i i * x i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    have h2 : (∑ i, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2) +
        ∑ i, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 = ∑ i, M i i * x i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hbound : -(x ⬝ᵥ (E *ᵥ x)) ≤ ∑ i, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
    have h1 : -(x ⬝ᵥ (E *ᵥ x)) ≤ ∑ i, ∑ j, |E i j| * (|x i| * |x j|) := by
      refine (neg_le_abs _).trans ?_
      simp only [dotProduct, mulVec]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      calc
        |x i| * |∑ j, E i j * x j|
            ≤ |x i| * ∑ j, |E i j * x j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ = ∑ j, |x i| * |E i j * x j| := Finset.mul_sum _ _ _
        _ = ∑ j, |E i j| * (|x i| * |x j|) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul]; ring
    have h2 : ∑ i, ∑ j, |E i j| * (|x i| * |x j|) ≤
        (1 / 2 : ℝ) * ∑ i, ∑ j, |E i j| * (x i ^ 2 + x j ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        have := two_mul_le_add_sq (|x i|) (|x j|)
        simp only [sq_abs] at this
        linarith
      have hm : 0 ≤ |E i j| := abs_nonneg _
      nlinarith
    have h3 : (1 / 2 : ℝ) * ∑ i, ∑ j, |E i j| * (x i ^ 2 + x j ^ 2) =
        ∑ i, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
      have hsplit : ∑ i, ∑ j, |E i j| * (x i ^ 2 + x j ^ 2) =
          (∑ i, (∑ j, |E i j|) * x i ^ 2) + (∑ j, (∑ i, |E i j|) * x j ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      have hsym : ∀ j, ∑ i, |E i j| = ∑ i, |E j i| := fun j ↦
        Finset.sum_congr rfl fun i _ ↦ by rw [hE_symm.apply j i]
      rw [hsplit]
      have hA : ∑ i, (∑ j, |E i j|) * x i ^ 2 =
          ∑ i, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hE_row i]
      have hB : ∑ j, (∑ i, |E i j|) * x j ^ 2 =
          ∑ i, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hsym j, hE_row j]
      rw [hA, hB]
      ring
    exact h1.trans (h2.trans_eq h3)
  linarith

theorem posSemidef_of_congruence_diag_dom {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hPTP : ∀ i, ∑ j, |(Pᵀ * P - 1) i j| < 1)
    (hPAP : (Pᵀ * A * P).PosSemidef) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hA) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (A *ᵥ x)
  have hinj : LinearMap.ker P.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hzero : v ⬝ᵥ ((Pᵀ * P) *ᵥ v) = 0 := by
      have : (Pᵀ * P) *ᵥ v = Pᵀ *ᵥ (P *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      rw [this, hv, Matrix.mulVec_zero, dotProduct_zero]
    have hsub : v ⬝ᵥ ((Pᵀ * P - 1) *ᵥ v) = - (v ⬝ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hzero, zero_sub]
    by_cases hv0 : v = 0
    · exact hv0
    · have hnorm : 0 < ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [sq_pos_iff, norm_ne_zero_iff]
        intro h; apply hv0; exact congrArg WithLp.ofLp h
      have hsym : (Pᵀ * P - 1).IsSymm := by
        have h1 : (Pᵀ * P).IsSymm := by
          ext a b
          simp only [Matrix.transpose_apply, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
        exact h1.sub isSymm_one
      have hC : ∃ C < (1 : ℝ), ∀ i, ∑ j, |(Pᵀ * P - 1) i j| ≤ C := by
        by_cases hn : n = 0
        · subst hn; exact ⟨0, by norm_num, fun i ↦ Fin.elim0 i⟩
        · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
            (fun i ↦ ∑ j, |(Pᵀ * P - 1) i j|) Finset.univ_nonempty
          exact ⟨∑ j, |(Pᵀ * P - 1) i₀ j|, hPTP i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
      obtain ⟨C, hC1, hC⟩ := hC
      have hle := abs_dotProduct_mulVec_le_of_isSymm hsym hC (WithLp.toLp 2 v)
      have hvv : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      rw [hsub, abs_neg, abs_of_nonneg (hvv ▸ sq_nonneg _), hvv] at hle
      nlinarith
  have hsurj : Function.Surjective P.mulVecLin :=
    LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hinj)
  obtain ⟨y, hy⟩ := hsurj x
  rw [← hy, Matrix.mulVecLin_apply]
  have hquad : (P *ᵥ y) ⬝ᵥ (A *ᵥ (P *ᵥ y)) = y ⬝ᵥ ((Pᵀ * A * P) *ᵥ y) := by
    calc
      (P *ᵥ y) ⬝ᵥ (A *ᵥ (P *ᵥ y))
          = (Pᵀᵀ *ᵥ y) ⬝ᵥ (A *ᵥ (P *ᵥ y)) := by rw [Matrix.transpose_transpose]
      _ = (y ᵥ* Pᵀ) ⬝ᵥ (A *ᵥ (P *ᵥ y)) := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (Pᵀ *ᵥ (A *ᵥ (P *ᵥ y))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = y ⬝ᵥ ((Pᵀ * A * P) *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hquad]
  simpa using hPAP.dotProduct_mulVec_nonneg y

theorem posSemidef_two_by_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hM) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (M *ᵥ x)
  have h10 : M 1 0 = M 0 1 := (hM.apply 1 0).symm
  have hval : x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, h10]
    ring
  rw [hval]
  rcases eq_or_lt_of_le h00 with h0 | hpos
  · have hsq0 : M 0 1 ^ 2 ≤ 0 := by rw [← h0, zero_mul, zero_sub] at hdet; linarith
    have hm01 : M 0 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    rw [← h0, hm01]
    nlinarith [sq_nonneg (x 1), h11]
  · have hmul : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by ring
    have hnn : 0 ≤ M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
      rw [hmul]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hnn hpos

theorem posDef_two_by_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM) fun x hx ↦ ?_
  change 0 < x ⬝ᵥ (M *ᵥ x)
  have h10 : M 1 0 = M 0 1 := (hM.apply 1 0).symm
  have hval : x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, h10]
    ring
  rw [hval]
  have hmul : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by ring
  have hpos : 0 < M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
    rw [hmul]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact sq_pos_iff.mpr (mul_ne_zero h00.ne' hx0)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_iff.mpr hx1))
  exact pos_of_mul_pos_right hpos h00.le

theorem eigenvalues₀_ge_of_subspace {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hH : K.IsHermitian) {k : ℕ} (_hk : 0 < k)
    (hkN : k - 1 < Fintype.card I) {V : Submodule ℝ (EuclideanSpace ℝ I)}
    (hdim : k ≤ Module.finrank ℝ V) {L : ℝ}
    (hL : ∀ x ∈ V, L * ‖x‖ ^ 2 ≤ ⟪x, K.toEuclideanLin x⟫_ℝ) :
    L ≤ hH.eigenvalues₀ ⟨k - 1, hkN⟩ := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let b : Fin (Fintype.card I) → EuclideanSpace ℝ I := fun j ↦ hH.eigenvectorBasis (e j)
  let S : Submodule ℝ (EuclideanSpace ℝ I) :=
    Submodule.span ℝ (Set.range fun j : Fin (k - 1) ↦ b ⟨j.1, j.2.trans hkN⟩)
  have hS_dim : Module.finrank ℝ S ≤ k - 1 :=
    (finrank_span_le_card (R := ℝ) (Set.range fun j : Fin (k - 1) ↦ b ⟨j.1, j.2.trans hkN⟩)).trans
      (by
        rw [Set.toFinset_range]
        exact (Finset.card_image_le (s := Finset.univ)).trans (by simp))
  have hSorth_dim : Module.finrank ℝ Sᗮ = Fintype.card I - Module.finrank ℝ S := by
    have := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at this
    omega
  have hinf_ne : (V ⊓ Sᗮ) ≠ ⊥ := by
    intro hbot
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V Sᗮ
    rw [hbot, finrank_bot, add_zero] at hsup
    have hle := Submodule.finrank_le (V ⊔ Sᗮ)
    rw [finrank_euclideanSpace] at hle
    omega
  obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨hxV, hxS⟩ := Submodule.mem_inf.mp hx_mem
  have hLx : L * ‖x‖ ^ 2 ≤ ⟪x, K.toEuclideanLin x⟫_ℝ := hL x hxV
  have hb_orth : Orthonormal ℝ b := hH.eigenvectorBasis.orthonormal.comp e e.injective
  have hb_eig : ∀ j, K.toEuclideanLin (b j) = hH.eigenvalues₀ j • b j := fun j ↦
    WithLp.ofLp_injective 2 (by
      simpa [b, Matrix.IsHermitian.eigenvalues, e] using hH.mulVec_eigenvectorBasis (e j))
  have hx_repr : x = ∑ j, ⟪b j, x⟫_ℝ • b j := by
    have hs := (hH.eigenvectorBasis.sum_repr' x).symm
    exact hs.trans (Fintype.sum_equiv e (fun j ↦ ⟪b j, x⟫_ℝ • b j)
      (fun r ↦ ⟪hH.eigenvectorBasis r, x⟫_ℝ • hH.eigenvectorBasis r) fun _ ↦ rfl).symm
  have hKx_repr : K.toEuclideanLin x = ∑ j, (hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ) • b j := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    simp_rw [map_smul, hb_eig, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • b j) (mul_comm _ _)
  have hquad : ⟪x, K.toEuclideanLin x⟫_ℝ = ∑ j, hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ ^ 2 := by
    calc
      ⟪x, K.toEuclideanLin x⟫_ℝ
          = ⟪∑ j, ⟪b j, x⟫_ℝ • b j, ∑ j, (hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ) • b j⟫_ℝ := by
        rw [← hx_repr, ← hKx_repr]
      _ = ∑ j, hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ ^ 2 := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
        rw [Finset.sum_eq_single j]
        · simp [inner_smul_right, hb_orth.1]; ring
        · intro l _ hlj
          simp [inner_smul_right, orthonormal_iff_ite.mp hb_orth, hlj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j, ⟪b j, x⟫_ℝ ^ 2 := by
    have := (hH.eigenvectorBasis.sum_sq_norm_inner_right x).symm
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this.trans (Fintype.sum_equiv e (fun j ↦ ⟪b j, x⟫_ℝ ^ 2)
      (fun r ↦ ⟪hH.eigenvectorBasis r, x⟫_ℝ ^ 2) fun _ ↦ rfl).symm
  have hx_zero_lt : ∀ j : Fin (Fintype.card I), j.1 < k - 1 → ⟪b j, x⟫_ℝ = 0 := fun j hj ↦ by
    have hmem : b j ∈ S := Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩
    rw [Submodule.mem_orthogonal] at hxS
    exact hxS (b j) hmem
  have hupper : ⟪x, K.toEuclideanLin x⟫_ℝ ≤ hH.eigenvalues₀ ⟨k - 1, hkN⟩ * ‖x‖ ^ 2 := by
    rw [hquad, hnorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j.1 < k - 1
    · rw [hx_zero_lt j hj]; simp
    · have hle : ⟨k - 1, hkN⟩ ≤ j := Fin.mk_le_mk.mpr (by omega)
      exact mul_le_mul_of_nonneg_right (hH.eigenvalues₀_antitone hle) (sq_nonneg _)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hx0)
  nlinarith

theorem eigenvalues₀_le_of_codim {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hH : K.IsHermitian) {r : ℕ} (hr : r < Fintype.card I)
    {S : Submodule ℝ (EuclideanSpace ℝ I)} (hdim : Module.finrank ℝ S ≤ r) {U : ℝ}
    (hU : ∀ x ∈ Sᗮ, ⟪x, K.toEuclideanLin x⟫_ℝ ≤ U * ‖x‖ ^ 2) :
    hH.eigenvalues₀ ⟨r, hr⟩ ≤ U := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let b : Fin (Fintype.card I) → EuclideanSpace ℝ I := fun j ↦ hH.eigenvectorBasis (e j)
  have hb_orth : Orthonormal ℝ b := hH.eigenvectorBasis.orthonormal.comp e e.injective
  let V : Submodule ℝ (EuclideanSpace ℝ I) :=
    Submodule.span ℝ (Set.range fun j : Fin (r + 1) ↦ b ⟨j.1, by omega⟩)
  have hV_li : LinearIndependent ℝ (fun j : Fin (r + 1) ↦ b ⟨j.1, by omega⟩) :=
    (hb_orth.comp (fun j : Fin (r + 1) ↦ ⟨j.1, by omega⟩) fun a b' h ↦
      Fin.ext (by simpa using congrArg Fin.val h)).linearIndependent
  have hV_dim : Module.finrank ℝ V = r + 1 := by
    rw [finrank_span_eq_card hV_li, Fintype.card_fin]
  have hSorth_dim : Module.finrank ℝ Sᗮ = Fintype.card I - Module.finrank ℝ S := by
    have := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at this
    omega
  have hinf_ne : (V ⊓ Sᗮ) ≠ ⊥ := by
    intro hbot
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V Sᗮ
    rw [hbot, finrank_bot, add_zero] at hsup
    have hle := Submodule.finrank_le (V ⊔ Sᗮ)
    rw [finrank_euclideanSpace] at hle
    omega
  obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨hxV, hxS⟩ := Submodule.mem_inf.mp hx_mem
  have hUx : ⟪x, K.toEuclideanLin x⟫_ℝ ≤ U * ‖x‖ ^ 2 := hU x hxS
  have hb_eig : ∀ j, K.toEuclideanLin (b j) = hH.eigenvalues₀ j • b j := fun j ↦
    WithLp.ofLp_injective 2 (by
      simpa [b, Matrix.IsHermitian.eigenvalues, e] using hH.mulVec_eigenvectorBasis (e j))
  have hx_repr : x = ∑ j, ⟪b j, x⟫_ℝ • b j := by
    have hs := (hH.eigenvectorBasis.sum_repr' x).symm
    exact hs.trans (Fintype.sum_equiv e (fun j ↦ ⟪b j, x⟫_ℝ • b j)
      (fun r ↦ ⟪hH.eigenvectorBasis r, x⟫_ℝ • hH.eigenvectorBasis r) fun _ ↦ rfl).symm
  have hKx_repr : K.toEuclideanLin x = ∑ j, (hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ) • b j := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    simp_rw [map_smul, hb_eig, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • b j) (mul_comm _ _)
  have hquad : ⟪x, K.toEuclideanLin x⟫_ℝ = ∑ j, hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ ^ 2 := by
    calc
      ⟪x, K.toEuclideanLin x⟫_ℝ
          = ⟪∑ j, ⟪b j, x⟫_ℝ • b j, ∑ j, (hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ) • b j⟫_ℝ := by
        rw [← hx_repr, ← hKx_repr]
      _ = ∑ j, hH.eigenvalues₀ j * ⟪b j, x⟫_ℝ ^ 2 := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
        rw [Finset.sum_eq_single j]
        · simp [inner_smul_right, hb_orth.1]; ring
        · intro l _ hlj
          simp [inner_smul_right, orthonormal_iff_ite.mp hb_orth, hlj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j, ⟪b j, x⟫_ℝ ^ 2 := by
    have := (hH.eigenvectorBasis.sum_sq_norm_inner_right x).symm
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this.trans (Fintype.sum_equiv e (fun j ↦ ⟪b j, x⟫_ℝ ^ 2)
      (fun r ↦ ⟪hH.eigenvectorBasis r, x⟫_ℝ ^ 2) fun _ ↦ rfl).symm
  have hx_zero_gt : ∀ j : Fin (Fintype.card I), r < j.1 → ⟪b j, x⟫_ℝ = 0 := fun j hj ↦ by
    have hV_le : V ≤ (Submodule.span ℝ {b j})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      change ⟪c • b j, b ⟨i.1, by omega⟩⟫_ℝ = 0
      have hne : j ≠ ⟨i.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [inner_smul_left, orthonormal_iff_ite.mp hb_orth, hne]
    have hx_orth := hV_le hxV
    rw [Submodule.mem_orthogonal] at hx_orth
    exact hx_orth (b j) (Submodule.subset_span rfl)
  have hlower : hH.eigenvalues₀ ⟨r, hr⟩ * ‖x‖ ^ 2 ≤ ⟪x, K.toEuclideanLin x⟫_ℝ := by
    rw [hquad, hnorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : r < j.1
    · rw [hx_zero_gt j hj]; simp
    · have hle : j ≤ ⟨r, hr⟩ := Fin.mk_le_mk.mpr (by omega)
      exact mul_le_mul_of_nonneg_right (hH.eigenvalues₀_antitone hle) (sq_nonneg _)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hx0)
  nlinarith

theorem no_eigenvalue_in_open_interval_of_subspace_bounds {I : Type*} [Fintype I]
    [DecidableEq I] {K : Matrix I I ℝ} (hH : K.IsHermitian)
    {W : Submodule ℝ (EuclideanSpace ℝ I)} (hinv : ∀ v ∈ W, K.toEuclideanLin v ∈ W)
    {V : Submodule ℝ (EuclideanSpace ℝ I)} (hVW : V ≤ W) (hV_dim : 3 ≤ Module.finrank ℝ V)
    {L : ℝ} (hVL : ∀ x ∈ V, L * ‖x‖ ^ 2 ≤ ⟪x, K.toEuclideanLin x⟫_ℝ)
    {S : Submodule ℝ (EuclideanSpace ℝ I)} (_hSW : S ≤ W) (hS_dim : Module.finrank ℝ S ≤ 3)
    {U : ℝ} (hSU : ∀ x ∈ W, x ∈ Sᗮ → ⟪x, K.toEuclideanLin x⟫_ℝ ≤ U * ‖x‖ ^ 2)
    (hUL : U < L) {μ : ℝ} (hμ_lo : U < μ) (hμ_hi : μ < L)
    {w : EuclideanSpace ℝ I} (hwW : w ∈ W) (hw0 : w ≠ 0)
    (hKw : K.toEuclideanLin w = μ • w) : False := by
  let T : W →ₗ[ℝ] W := K.toEuclideanLin.restrict hinv
  have hT : T.IsSymmetric := (isSymmetric_toEuclideanLin_iff.mpr hH).restrict_invariant hinv
  let d := Module.finrank ℝ W
  let e := hT.eigenvectorBasis rfl
  let ν : Fin d → ℝ := hT.eigenvalues rfl
  let F_gt : Finset (Fin d) := Finset.univ.filter fun r ↦ U < ν r
  let F_ge : Finset (Fin d) := Finset.univ.filter fun r ↦ L ≤ ν r
  have hF_gt_le : F_gt.card ≤ 3 := by
    by_contra hlt
    have hge4 : 4 ≤ F_gt.card := by omega
    let E_gt : Submodule ℝ W := Submodule.span ℝ (Set.range fun r : F_gt ↦ e r.1)
    have horth_r : Orthonormal ℝ (fun r : F_gt ↦ e r.1) :=
      e.orthonormal.comp _ fun _ _ h ↦ Subtype.ext h
    have hE_dim : Module.finrank ℝ E_gt = F_gt.card := by
      rw [finrank_span_eq_card horth_r.linearIndependent, Fintype.card_coe]
    let E_gt_amb : Submodule ℝ (EuclideanSpace ℝ I) := E_gt.map W.subtype
    have hE_amb_dim : Module.finrank ℝ E_gt_amb = F_gt.card := by
      rw [Submodule.finrank_map_subtype_eq, hE_dim]
    have hSorth_dim : Module.finrank ℝ Sᗮ = Fintype.card I - Module.finrank ℝ S := by
      have := S.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace] at this
      omega
    have hinf_ne : (E_gt_amb ⊓ Sᗮ) ≠ ⊥ := by
      intro hbot
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq E_gt_amb Sᗮ
      rw [hbot, finrank_bot, add_zero] at hsup
      have hle := Submodule.finrank_le (E_gt_amb ⊔ Sᗮ)
      rw [finrank_euclideanSpace] at hle
      omega
    obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    obtain ⟨hxE, hxS⟩ := Submodule.mem_inf.mp hx_mem
    obtain ⟨xw, hxw, rfl⟩ := Submodule.mem_map.mp hxE
    have hxU : ⟪(xw : EuclideanSpace ℝ I), K.toEuclideanLin (xw : EuclideanSpace ℝ I)⟫_ℝ ≤
        U * ‖(xw : EuclideanSpace ℝ I)‖ ^ 2 := hSU xw xw.2 hxS
    have hTeig : ∀ r, T (e r) = ν r • e r := hT.apply_eigenvectorBasis rfl
    have hTx : ⟪xw, T xw⟫_ℝ = ∑ r, ν r * ⟪e r, xw⟫_ℝ ^ 2 := by
      have hrepr : xw = ∑ r, ⟪e r, xw⟫_ℝ • e r := (e.sum_repr' xw).symm
      have hT_repr : T xw = ∑ r, (ν r * ⟪e r, xw⟫_ℝ) • e r := by
        conv_lhs => rw [hrepr]
        rw [map_sum]
        simp_rw [map_smul, hTeig, smul_smul]
        exact Finset.sum_congr rfl fun r _ ↦ congrArg (· • e r) (mul_comm _ _)
      calc
        ⟪xw, T xw⟫_ℝ = ⟪∑ r, ⟪e r, xw⟫_ℝ • e r, ∑ r, (ν r * ⟪e r, xw⟫_ℝ) • e r⟫_ℝ := by
          rw [← hrepr, ← hT_repr]
        _ = ∑ r, ν r * ⟪e r, xw⟫_ℝ ^ 2 := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
          rw [Finset.sum_eq_single r]
          · simp [inner_smul_right, e.orthonormal.1]; ring
          · intro s _ hsr
            simp [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal, hsr.symm]
          · intro hr; exact absurd (Finset.mem_univ r) hr
    have hnorm : ‖xw‖ ^ 2 = ∑ r, ⟪e r, xw⟫_ℝ ^ 2 := by
      have := (e.sum_sq_norm_inner_right xw).symm
      simp only [Real.norm_eq_abs, sq_abs] at this
      exact this
    have hzero : ∀ r ∉ F_gt, ⟪e r, xw⟫_ℝ = 0 := fun r hr ↦ by
      have hE_orth : E_gt ≤ (Submodule.span ℝ {e r})ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal]
        intro y hy
        rw [Submodule.mem_span_singleton] at hy
        obtain ⟨c, rfl⟩ := hy
        have hne : r ≠ s.1 := fun h ↦ hr (h ▸ s.2)
        change ⟪c • e r, e s.1⟫_ℝ = 0
        simp [inner_smul_left, orthonormal_iff_ite.mp e.orthonormal, hne]
      have hx_orth := hE_orth hxw
      rw [Submodule.mem_orthogonal] at hx_orth
      exact hx_orth (e r) (Submodule.subset_span rfl)
    have hx_gt : U * ‖xw‖ ^ 2 < ⟪xw, T xw⟫_ℝ := by
      rw [hTx, hnorm, Finset.mul_sum]
      have hne0 : xw ≠ 0 := fun h ↦ hx0 (by simp [h])
      have hpos_norm : 0 < ‖xw‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne0)
      rw [hnorm] at hpos_norm
      obtain ⟨r₀, _, hr₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_norm.ne'
      have hr₀_mem : r₀ ∈ F_gt := by
        by_contra hnot
        exact hr₀ (by rw [hzero r₀ hnot, zero_pow two_ne_zero])
      have hlt_r₀ : U * ⟪e r₀, xw⟫_ℝ ^ 2 < ν r₀ * ⟪e r₀, xw⟫_ℝ ^ 2 :=
        mul_lt_mul_of_pos_right (Finset.mem_filter.mp hr₀_mem).2
          (lt_of_le_of_ne (sq_nonneg _) hr₀.symm)
      exact Finset.sum_lt_sum (fun r _ ↦ by
        by_cases hr : r ∈ F_gt
        · exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hr).2.le (sq_nonneg _)
        · rw [hzero r hr]; simp) ⟨r₀, Finset.mem_univ _, hlt_r₀⟩
    have hinner_eq : ⟪xw, T xw⟫_ℝ =
        ⟪(xw : EuclideanSpace ℝ I), K.toEuclideanLin (xw : EuclideanSpace ℝ I)⟫_ℝ := rfl
    have hnorm_eq : ‖xw‖ = ‖(xw : EuclideanSpace ℝ I)‖ := rfl
    rw [hinner_eq, hnorm_eq] at hx_gt
    linarith
  have hr₀_ex : ∃ r₀ : Fin d, ν r₀ = μ := by
    let ww : W := ⟨w, hwW⟩
    have hTww : T ww = μ • ww := Subtype.ext hKw
    have hww0 : ww ≠ 0 := fun h ↦ hw0 (congrArg Subtype.val h)
    have hpos : 0 < ‖ww‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hww0)
    have hnorm : ‖ww‖ ^ 2 = ∑ r, ⟪e r, ww⟫_ℝ ^ 2 := by
      have := (e.sum_sq_norm_inner_right ww).symm
      simp only [Real.norm_eq_abs, sq_abs] at this
      exact this
    rw [hnorm] at hpos
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hne : ⟪e r₀, ww⟫_ℝ ≠ 0 := fun h ↦ hr₀ (by rw [h, zero_pow two_ne_zero])
    have hsym := hT (e r₀) ww
    rw [hT.apply_eigenvectorBasis rfl r₀, hTww, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at hsym
    have hsym' : ν r₀ * ⟪e r₀, ww⟫_ℝ = μ * ⟪e r₀, ww⟫_ℝ := hsym
    have hmul : (ν r₀ - μ) * ⟪e r₀, ww⟫_ℝ = 0 := by linarith
    exact ⟨r₀, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)⟩
  obtain ⟨r₀, hr₀⟩ := hr₀_ex
  have hr₀_gt : r₀ ∈ F_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀ ▸ hμ_lo⟩
  have hr₀_not_ge : r₀ ∉ F_ge := fun h ↦
    not_le_of_gt hμ_hi (hr₀ ▸ (Finset.mem_filter.mp h).2)
  have hsub_ge : F_ge ⊆ F_gt.erase r₀ := fun r hr ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hr₀_not_ge (h ▸ hr),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUL.trans_le (Finset.mem_filter.mp hr).2⟩⟩
  have hF_ge_le : F_ge.card ≤ 2 := by
    have h1 := Finset.card_le_card hsub_ge
    have h2 := Finset.card_erase_of_mem hr₀_gt
    omega
  let E_ge : Submodule ℝ W := Submodule.span ℝ (Set.range fun r : F_ge ↦ e r.1)
  have hE_ge_dim : Module.finrank ℝ E_ge ≤ 2 :=
    (finrank_span_le_card (R := ℝ) (Set.range fun r : F_ge ↦ e r.1)).trans
      (by
        rw [Set.toFinset_range]
        exact (Finset.card_image_le (s := Finset.univ)).trans (by simpa using hF_ge_le))
  let E_ge_amb : Submodule ℝ (EuclideanSpace ℝ I) := E_ge.map W.subtype
  have hE_ge_amb_dim : Module.finrank ℝ E_ge_amb ≤ 2 := by
    rw [Submodule.finrank_map_subtype_eq]; exact hE_ge_dim
  have hinf_ne : (V ⊓ E_ge_ambᗮ) ≠ ⊥ := by
    intro hbot
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V E_ge_ambᗮ
    rw [hbot, finrank_bot, add_zero] at hsup
    have hEorth_dim : Module.finrank ℝ E_ge_ambᗮ = Fintype.card I - Module.finrank ℝ E_ge_amb := by
      have := E_ge_amb.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace] at this
      omega
    have hle := Submodule.finrank_le (V ⊔ E_ge_ambᗮ)
    rw [finrank_euclideanSpace] at hle
    omega
  obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨hxV, hxE⟩ := Submodule.mem_inf.mp hx_mem
  have hxL : L * ‖x‖ ^ 2 ≤ ⟪x, K.toEuclideanLin x⟫_ℝ := hVL x hxV
  let xw : W := ⟨x, hVW hxV⟩
  have hTeig : ∀ r, T (e r) = ν r • e r := hT.apply_eigenvectorBasis rfl
  have hTx : ⟪xw, T xw⟫_ℝ = ∑ r, ν r * ⟪e r, xw⟫_ℝ ^ 2 := by
    have hrepr : xw = ∑ r, ⟪e r, xw⟫_ℝ • e r := (e.sum_repr' xw).symm
    have hT_repr : T xw = ∑ r, (ν r * ⟪e r, xw⟫_ℝ) • e r := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      simp_rw [map_smul, hTeig, smul_smul]
      exact Finset.sum_congr rfl fun r _ ↦ congrArg (· • e r) (mul_comm _ _)
    calc
      ⟪xw, T xw⟫_ℝ = ⟪∑ r, ⟪e r, xw⟫_ℝ • e r, ∑ r, (ν r * ⟪e r, xw⟫_ℝ) • e r⟫_ℝ := by
        rw [← hrepr, ← hT_repr]
      _ = ∑ r, ν r * ⟪e r, xw⟫_ℝ ^ 2 := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
        rw [Finset.sum_eq_single r]
        · simp [inner_smul_right, e.orthonormal.1]; ring
        · intro s _ hsr
          simp [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal, hsr.symm]
        · intro hr; exact absurd (Finset.mem_univ r) hr
  have hnorm : ‖xw‖ ^ 2 = ∑ r, ⟪e r, xw⟫_ℝ ^ 2 := by
    have := (e.sum_sq_norm_inner_right xw).symm
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this
  have hzero_ge : ∀ r ∈ F_ge, ⟪e r, xw⟫_ℝ = 0 := fun r hr ↦ by
    have hmem : (e r : EuclideanSpace ℝ I) ∈ E_ge_amb :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
    rw [Submodule.mem_orthogonal] at hxE
    exact hxE (e r) hmem
  have hlt : ⟪xw, T xw⟫_ℝ < L * ‖xw‖ ^ 2 := by
    rw [hTx, hnorm, Finset.mul_sum]
    have hne0 : xw ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
    have hpos_norm : 0 < ‖xw‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne0)
    rw [hnorm] at hpos_norm
    obtain ⟨r₁, _, hr₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_norm.ne'
    have hr₁_not : r₁ ∉ F_ge := fun h ↦ hr₁ (by rw [hzero_ge r₁ h, zero_pow two_ne_zero])
    have hr₁_lt : ν r₁ < L := not_le.mp fun hle ↦
      hr₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hlt_r₁ : ν r₁ * ⟪e r₁, xw⟫_ℝ ^ 2 < L * ⟪e r₁, xw⟫_ℝ ^ 2 :=
      mul_lt_mul_of_pos_right hr₁_lt (lt_of_le_of_ne (sq_nonneg _) hr₁.symm)
    exact Finset.sum_lt_sum (fun r _ ↦ by
      by_cases hr : r ∈ F_ge
      · rw [hzero_ge r hr]; simp
      · have hle : ν r ≤ L := (not_le.mp fun h ↦
          hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).le
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)) ⟨r₁, Finset.mem_univ _, hlt_r₁⟩
  have hinner_eq : ⟪xw, T xw⟫_ℝ = ⟪x, K.toEuclideanLin x⟫_ℝ := rfl
  have hnorm_eq : ‖xw‖ = ‖x‖ := rfl
  rw [hinner_eq, hnorm_eq] at hlt
  linarith

theorem rankOneSum_lower_bound {I : Type*} [Fintype I]
    {m k : ℕ} (c_vec : Fin m → EuclideanSpace ℝ I) (s2inv : Fin m → ℝ)
    {G_rat : Matrix (Fin m) (Fin m) ℝ} (_hG_symm : G_rat.IsSymm)
    (hG : ∀ a b, ⟪c_vec a, c_vec b⟫_ℝ = G_rat a b)
    (z : Fin k → Fin m → ℝ) {L : ℝ}
    (hD : (Matrix.of fun i j ↦ z i ⬝ᵥ (G_rat *ᵥ z j)).PosDef)
    (hM : (Matrix.of fun i j ↦
      (G_rat *ᵥ z i) ⬝ᵥ ((Matrix.diagonal fun a ↦ (s2inv a)⁻¹) *ᵥ (G_rat *ᵥ z j)) -
        L * (z i ⬝ᵥ (G_rat *ᵥ z j))).PosSemidef) :
    let T_rank : EuclideanSpace ℝ I → EuclideanSpace ℝ I := fun x ↦
      ∑ a, ((s2inv a)⁻¹ * ⟪c_vec a, x⟫_ℝ) • c_vec a
    let v : Fin k → EuclideanSpace ℝ I := fun i ↦ ∑ a, z i a • c_vec a
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = k ∧
      ∀ x ∈ Submodule.span ℝ (Set.range v), L * ‖x‖ ^ 2 ≤ ⟪x, T_rank x⟫_ℝ := by
  classical
  intro T_rank v
  have hvv : ∀ i j, ⟪v i, v j⟫_ℝ = z i ⬝ᵥ (G_rat *ᵥ z j) := fun i j ↦ by
    rw [show ⟪v i, v j⟫_ℝ = ⟪∑ a, z i a • c_vec a, ∑ b, z j b • c_vec b⟫_ℝ from rfl, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real, inner_sum, inner_smul_right, hG]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    have hc_ne : c ≠ 0 := fun h ↦ hci (by simp [h])
    have hpos := hD.dotProduct_mulVec_pos hc_ne
    have hzero : c ⬝ᵥ ((Matrix.of fun i j ↦ z i ⬝ᵥ (G_rat *ᵥ z j)) *ᵥ c) =
        ⟪∑ i, c i • v i, ∑ j, c j • v j⟫_ℝ := by
      rw [sum_inner]
      simp_rw [inner_smul_left, RCLike.conj_to_real, inner_sum, inner_smul_right, hvv]
      simp only [dotProduct, mulVec, Matrix.of_apply]
      exact Finset.sum_congr rfl fun p _ ↦ congrArg (c p * ·)
        (Finset.sum_congr rfl fun q _ ↦ mul_comm _ _)
    rw [hc, inner_zero_left] at hzero
    change 0 < star c ⬝ᵥ _ at hpos
    simp only [star_trivial] at hpos
    linarith
  refine ⟨by rw [finrank_span_eq_card hv_li, Fintype.card_fin], fun x hx ↦ ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  have hvTv : ∀ i j, ⟪v i, T_rank (v j)⟫_ℝ =
      (G_rat *ᵥ z i) ⬝ᵥ ((Matrix.diagonal fun a ↦ (s2inv a)⁻¹) *ᵥ (G_rat *ᵥ z j)) := fun i j ↦ by
    have hcv : ∀ a l, ⟪c_vec a, v l⟫_ℝ = (G_rat *ᵥ z l) a := fun a l ↦ by
      simp only [v, inner_sum, inner_smul_right, hG, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp only [T_rank, inner_sum, inner_smul_right, hcv]
    have hsym : ∀ a, ⟪v i, c_vec a⟫_ℝ = (G_rat *ᵥ z i) a := fun a ↦ by
      rw [real_inner_comm]; exact hcv a i
    simp_rw [hsym, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hquad : ⟪∑ i, c i • v i, T_rank (∑ j, c j • v j)⟫_ℝ -
      L * ‖∑ i, c i • v i‖ ^ 2 =
      c ⬝ᵥ ((Matrix.of fun i j ↦
        (G_rat *ᵥ z i) ⬝ᵥ ((Matrix.diagonal fun a ↦ (s2inv a)⁻¹) *ᵥ (G_rat *ᵥ z j)) -
          L * (z i ⬝ᵥ (G_rat *ᵥ z j))) *ᵥ c) := by
    have hT_lin : T_rank (∑ j, c j • v j) = ∑ j, c j • T_rank (v j) := by
      simp only [T_rank, inner_sum, inner_smul_right]
      simp_rw [Finset.mul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul]
      congr 1; ring
    let A : Fin k → Fin k → ℝ := fun i j ↦
      (G_rat *ᵥ z i) ⬝ᵥ ((Matrix.diagonal fun a ↦ (s2inv a)⁻¹) *ᵥ (G_rat *ᵥ z j))
    let B : Fin k → Fin k → ℝ := fun i j ↦ z i ⬝ᵥ (G_rat *ᵥ z j)
    rw [hT_lin, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real, inner_sum, inner_smul_right, hvTv, hvv]
    change (∑ i, c i * ∑ j, c j * A i j) - L * (∑ i, c i * ∑ j, c j * B i j) =
      c ⬝ᵥ ((Matrix.of fun i j ↦ A i j - L * B i j) *ᵥ c)
    simp only [dotProduct, mulVec, Matrix.of_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hMnn := hM.dotProduct_mulVec_nonneg c
  change 0 ≤ star c ⬝ᵥ _ at hMnn
  simp only [star_trivial] at hMnn
  linarith

theorem rankOneSum_upper_bound {I : Type*} [Fintype I]
    {m r : ℕ} (c_vec : Fin m → EuclideanSpace ℝ I) (s2inv : Fin m → ℝ)
    (hs2 : ∀ a, 0 < s2inv a) {G_rat : Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ a b, ⟪c_vec a, c_vec b⟫_ℝ = G_rat a b)
    (u : Fin r → Fin m → ℝ) (c_coeff : Fin r → ℝ)
    {U : ℝ} (hU_nn : 0 ≤ U)
    (hA_psd : (U • Matrix.diagonal s2inv -
      (G_rat - ∑ j : Fin r, c_coeff j • Matrix.vecMulVec (u j) (u j))).PosSemidef) :
    let T_rank : EuclideanSpace ℝ I → EuclideanSpace ℝ I := fun x ↦
      ∑ a, ((s2inv a)⁻¹ * ⟪c_vec a, x⟫_ℝ) • c_vec a
    let w : Fin r → EuclideanSpace ℝ I := fun j ↦ ∑ a, (u j a * (s2inv a)⁻¹) • c_vec a
    let S : Submodule ℝ (EuclideanSpace ℝ I) := Submodule.span ℝ (Set.range w)
    Module.finrank ℝ S ≤ r ∧ ∀ x ∈ Sᗮ, ⟪x, T_rank x⟫_ℝ ≤ U * ‖x‖ ^ 2 := by
  classical
  intro T_rank w S
  have hS_dim : Module.finrank ℝ S ≤ r :=
    (finrank_span_le_card (R := ℝ) (Set.range w)).trans
      (by
        rw [Set.toFinset_range]
        exact (Finset.card_image_le (s := Finset.univ)).trans (by simp))
  refine ⟨hS_dim, fun x hxS ↦ ?_⟩
  let b : Fin m → EuclideanSpace ℝ I := fun a ↦ (Real.sqrt (s2inv a))⁻¹ • c_vec a
  have hT_eq : T_rank x = ∑ a, ⟪b a, x⟫_ℝ • b a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [b, inner_smul_left, RCLike.conj_to_real, smul_smul]
    congr 1
    calc
      (s2inv a)⁻¹ * ⟪c_vec a, x⟫_ℝ
          = ((Real.sqrt (s2inv a))⁻¹ * (Real.sqrt (s2inv a))⁻¹) * ⟪c_vec a, x⟫_ℝ := by
        rw [← mul_inv, ← sq, Real.sq_sqrt (hs2 a).le]
      _ = (Real.sqrt (s2inv a))⁻¹ * ⟪c_vec a, x⟫_ℝ * (Real.sqrt (s2inv a))⁻¹ := by ring
  let y : Fin m → ℝ := fun a ↦ ⟪b a, x⟫_ℝ
  let z : Fin m → ℝ := fun a ↦ (Real.sqrt (s2inv a))⁻¹ * y a
  have hy_norm : ∑ a, y a ^ 2 = ⟪x, T_rank x⟫_ℝ := by
    rw [hT_eq, inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_smul_right]
    change ⟪b a, x⟫_ℝ ^ 2 = ⟪b a, x⟫_ℝ * ⟪x, b a⟫_ℝ
    rw [real_inner_comm x (b a), sq]
  have hz_eq : ∀ a, z a = (s2inv a)⁻¹ * ⟪c_vec a, x⟫_ℝ := fun a ↦ by
    simp only [z, y, b, inner_smul_left, RCLike.conj_to_real]
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (hs2 a).le]
  have huz : ∀ j, u j ⬝ᵥ z = 0 := fun j ↦ by
    rw [Submodule.mem_orthogonal] at hxS
    have hwj := hxS (w j) (Submodule.subset_span ⟨j, rfl⟩)
    simp only [w, sum_inner, inner_smul_left, RCLike.conj_to_real] at hwj
    simp only [dotProduct]
    rw [← hwj]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hz_eq a]; ring
  have hzGz : z ⬝ᵥ (G_rat *ᵥ z) = ‖T_rank x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hTz : T_rank x = ∑ a, z a • c_vec a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hz_eq a]
    conv_rhs => rw [hTz]
    rw [sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real, inner_sum, inner_smul_right, hG]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hzDz : z ⬝ᵥ (Matrix.diagonal s2inv *ᵥ z) = ∑ a, y a ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [z]
    have : (Real.sqrt (s2inv a))⁻¹ * y a * (s2inv a * ((Real.sqrt (s2inv a))⁻¹ * y a)) =
        (s2inv a * ((Real.sqrt (s2inv a))⁻¹) ^ 2) * y a ^ 2 := by ring
    rw [this, inv_pow, Real.sq_sqrt (hs2 a).le, mul_inv_cancel₀ (hs2 a).ne', one_mul]
  have hA_quad := hA_psd.dotProduct_mulVec_nonneg z
  change 0 ≤ star z ⬝ᵥ _ at hA_quad
  simp only [star_trivial] at hA_quad
  have houter : ∀ j, z ⬝ᵥ ((Matrix.vecMulVec (u j) (u j)) *ᵥ z) = (u j ⬝ᵥ z) ^ 2 := fun j ↦ by
    simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hquad_eval : z ⬝ᵥ ((U • Matrix.diagonal s2inv -
      (G_rat - ∑ j : Fin r, c_coeff j • Matrix.vecMulVec (u j) (u j))) *ᵥ z) =
      U * ⟪x, T_rank x⟫_ℝ - ‖T_rank x‖ ^ 2 := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, hzDz, hy_norm, hzGz, houter, huz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, sub_zero]
  rw [hquad_eval] at hA_quad
  have hTx_le : ‖T_rank x‖ ^ 2 ≤ U * ⟪x, T_rank x⟫_ℝ := by linarith
  have hcs : ⟪x, T_rank x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖T_rank x‖ ^ 2 := by
    have := abs_real_inner_le_norm x (T_rank x)
    have hsq := mul_self_le_mul_self (abs_nonneg _) this
    nlinarith [sq_abs (⟪x, T_rank x⟫_ℝ)]
  have hnn : 0 ≤ ⟪x, T_rank x⟫_ℝ := by rw [← hy_norm]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0]; exact mul_nonneg hU_nn (sq_nonneg _)
  · have hmul : ⟪x, T_rank x⟫_ℝ ^ 2 ≤ (U * ‖x‖ ^ 2) * ⟪x, T_rank x⟫_ℝ :=
      hcs.trans (by
        have := mul_le_mul_of_nonneg_left hTx_le (sq_nonneg ‖x‖)
        linarith)
    rw [sq] at hmul
    exact le_of_mul_le_mul_right hmul hpos

theorem rankOneSum_trace_bound {I : Type*} [Fintype I]
    {m : ℕ} (c_vec : Fin m → EuclideanSpace ℝ I) (s2inv : Fin m → ℝ)
    (hs2 : ∀ a, 0 < s2inv a) {U : ℝ}
    (hTr : ∑ a, (s2inv a)⁻¹ * ‖c_vec a‖ ^ 2 ≤ U) (x : EuclideanSpace ℝ I) :
    ⟪x, ∑ a, ((s2inv a)⁻¹ * ⟪c_vec a, x⟫_ℝ) • c_vec a⟫_ℝ ≤ U * ‖x‖ ^ 2 := by
  rw [inner_sum]
  have h1 : ∑ a, ⟪x, ((s2inv a)⁻¹ * ⟪c_vec a, x⟫_ℝ) • c_vec a⟫_ℝ =
      ∑ a, (s2inv a)⁻¹ * ⟪c_vec a, x⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_smul_right, real_inner_comm x (c_vec a), sq]; ring
  have h2 : ∑ a, (s2inv a)⁻¹ * ⟪c_vec a, x⟫_ℝ ^ 2 ≤
      ∑ a, (s2inv a)⁻¹ * (‖c_vec a‖ ^ 2 * ‖x‖ ^ 2) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hs2 a).le)
    have := abs_real_inner_le_norm (c_vec a) x
    have hsq := mul_self_le_mul_self (abs_nonneg _) this
    nlinarith [sq_abs (⟪c_vec a, x⟫_ℝ)]
  have h3 : ∑ a, (s2inv a)⁻¹ * (‖c_vec a‖ ^ 2 * ‖x‖ ^ 2) =
      (∑ a, (s2inv a)⁻¹ * ‖c_vec a‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h1]
  exact h2.trans (h3.le.trans (mul_le_mul_of_nonneg_right hTr (sq_nonneg _)))

end SpectralCertificates

end Papers.arxiv_2609_26459
