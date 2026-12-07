module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.OS19Refutation

/-!
# Counterexample to the Unscaled O'Donnell–Schramm Spectral-Radius Threshold

This module constructs an explicit $4 \times 4$ zero-diagonal symmetric signed-$C_4$ matrix
(`signedCycleFourMatrix`) with $\pi_* = 1 / 4$ and $\rho(D^{-1} A) = 1 / \sqrt{2}$ showing that
the unscaled hypothesis $\eta > \min(\pi_*^{-1/2}, \rho(D^{-1} A))$ paired with the denominator
$\log(5 \rho / (2 \eta))$ in Fact A.3 / Lemma 3.9 of `arXiv:2608.18048v1` yields step count
$\ell \le 0$ and locality $R = 1$ at $\eta = 3 / 4$, where an explicit $1$-local Sherali–Adams
pseudo-distribution violates $|\tilde{\mathbb{E}}_D[x^\top A x]| \le \eta \|A\|_1$.

## Main declarations

- `signedCycleFourMatrix`, `realMatrixSpectralRadius_normWalkMatrix_signedCycleFourMatrix`.
- `exists_counterexample_os19_unscaled_threshold`,
  `exists_counterexample_os19_tuple_unscaled_threshold`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`), lines 462 and 723:
  documents why `OS19Refutation` uses the repaired threshold $\eta > \frac{5}{2} \rho(D^{-1} A)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset Cslib.BitString
open scoped BigOperators ENNReal NNReal Matrix

local notation "Ω[" ι "]" => (ι → Bool)

/-- The $4 \times 4$ zero-diagonal symmetric signed-$C_4$ matrix with rows
$(0, 0, 1, 1)$, $(0, 0, 1, -1)$, $(1, 1, 0, 0)$, and $(1, -1, 0, 0)$. -/
@[expose] def signedCycleFourMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun u v ↦
    match u.1, v.1 with
    | 0, 2 | 0, 3 | 1, 2 | 2, 0 | 2, 1 | 3, 0 => 1
    | 1, 3 | 3, 1 => -1
    | _, _ => 0

@[simp]
lemma signedCycleFourMatrix_isSymm : signedCycleFourMatrix.IsSymm := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [signedCycleFourMatrix]

@[simp]
lemma signedCycleFourMatrix_diag (u : Fin 4) : signedCycleFourMatrix u u = 0 := by
  fin_cases u <;> simp [signedCycleFourMatrix]

lemma exists_int_signedCycleFourMatrix_apply (u v : Fin 4) :
    ∃ z : ℤ, signedCycleFourMatrix u v = (z : ℝ) ∧ (z = 0 ∨ z = 1 ∨ z = -1) := by
  have h : signedCycleFourMatrix u v = 0 ∨ signedCycleFourMatrix u v = 1 ∨
      signedCycleFourMatrix u v = -1 := by
    fin_cases u <;> fin_cases v <;> simp [signedCycleFourMatrix]
  rcases h with h | h | h
  · exact ⟨0, by simp [h], Or.inl rfl⟩
  · exact ⟨1, by simp [h], Or.inr (Or.inl rfl)⟩
  · exact ⟨-1, by simp [h], Or.inr (Or.inr rfl)⟩

@[simp]
lemma rowL1Norm_signedCycleFourMatrix (u : Fin 4) :
    rowL1Norm signedCycleFourMatrix u = 2 := by
  fin_cases u <;>
    simp [rowL1Norm_def, Fin.sum_univ_four, signedCycleFourMatrix] <;> norm_num

@[simp]
lemma minRowL1Norm_signedCycleFourMatrix :
    minRowL1Norm signedCycleFourMatrix = 2 := by
  apply le_antisymm
  · simpa using minRowL1Norm_le signedCycleFourMatrix 0
  · exact le_minRowL1Norm_iff.mpr fun u ↦ by simp

@[simp]
lemma matrixL1Norm_signedCycleFourMatrix :
    matrixL1Norm signedCycleFourMatrix = 8 := by
  rw [matrixL1Norm_eq_sum_rowL1Norm, Fin.sum_univ_four]
  simp; norm_num

private lemma normWalkMatrix_signedCycleFourMatrix_sq :
    normWalkMatrix signedCycleFourMatrix ^ 2 = (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext u v
  rw [sq, Matrix.mul_apply, Fin.sum_univ_four]
  simp_rw [normWalkMatrix_apply, rowL1Norm_signedCycleFourMatrix]
  fin_cases u <;> fin_cases v <;>
    dsimp [signedCycleFourMatrix, Matrix.one_apply] <;> norm_num

/-- Exact walk-matrix spectral radius $\rho(D^{-1} A) = 1 / \sqrt{2}$ for
`signedCycleFourMatrix`. -/
theorem realMatrixSpectralRadius_normWalkMatrix_signedCycleFourMatrix :
    realMatrixSpectralRadius (normWalkMatrix signedCycleFourMatrix) = 1 / Real.sqrt 2 := by
  let K := normWalkMatrix signedCycleFourMatrix
  let KC : Matrix (Fin 4) (Fin 4) ℂ := K.map (Complex.ofRealHom : ℝ →+* ℂ)
  have hsqC : KC * KC = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hR := normWalkMatrix_signedCycleFourMatrix_sq
    rw [sq] at hR
    ext u v
    have huv := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ (M u v : ℂ)) hR
    by_cases h : u = v <;>
      simpa [KC, K, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, h] using huv
  have hle : spectralRadius ℂ KC ≤ ENNReal.ofReal (1 / Real.sqrt 2) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨v, hv, heig⟩ := (mem_spectrum_complex_matrix_iff KC μ).mp hμ
    have hv2 : (KC * KC) *ᵥ v = (μ ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq]
    rw [hsqC, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hμsq : μ ^ 2 = (1 / 2 : ℂ) := by
      have hi_eq : (1 / 2 : ℂ) * v i = μ ^ 2 * v i := by
        simpa using congrFun hv2 i
      exact (mul_left_inj' hi).mp hi_eq.symm
    have hnorm_sq : ‖μ‖ ^ 2 = 1 / 2 := by
      have h1 := congrArg norm hμsq
      simpa [norm_pow] using h1
    have hnorm : ‖μ‖ = 1 / Real.sqrt 2 := by
      have hnonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
      refine (sq_eq_sq₀ (norm_nonneg μ) hnonneg).mp ?_
      rw [hnorm_sq, one_div_pow, Real.sq_sqrt (by norm_num)]
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hnorm.le)
  have hmem : ((1 / Real.sqrt 2 : ℝ) : ℂ) ∈ spectrum ℂ KC := by
    rw [mem_spectrum_complex_matrix_iff]
    let r : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let v : Fin 4 → ℂ := fun i ↦
      match i.1 with
      | 0 => 1
      | 1 => 0
      | _ => r
    refine ⟨v, fun h0 ↦ by simpa [v] using congrFun h0 0, ?_⟩
    ext i
    simp only [KC, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul]
    simp_rw [K, normWalkMatrix_apply, rowL1Norm_signedCycleFourMatrix]
    fin_cases i <;> dsimp [v, r, signedCycleFourMatrix]
    · push_cast; ring
    · push_cast; ring
    · have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      push_cast; field_simp [hsne]; simp only [add_zero, one_mul, ← sq, hsq2]
    · have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      push_cast; field_simp [hsne]; simp only [add_zero, neg_zero, one_mul, ← sq, hsq2]
  have hge : ENNReal.ofReal (1 / Real.sqrt 2) ≤ spectralRadius ℂ KC := by
    rw [spectralRadius_eq_of_unital]
    refine le_trans ?_ (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ KC) ↦ (‖k‖₊ : ℝ≥0∞))
      ((1 / Real.sqrt 2 : ℝ) : ℂ) hmem)
    have hnonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
    rw [ENNReal.ofReal_eq_coe_nnreal hnonneg]
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg] :
        1 / Real.sqrt 2 ≤ ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖))
  rw [realMatrixSpectralRadius_def, le_antisymm hle hge,
    ENNReal.toReal_ofReal (by positivity)]

private def signedCycleFourMoments (S : Finset (Fin 4)) : ℝ :=
  if S = ∅ then 1
  else if S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} then 1
  else if S = {1, 3} then -1
  else 0

/-- Counterexample showing that under the unscaled threshold $\eta > \min(\pi_*^{-1/2},
\rho(D^{-1} A))$, `signedCycleFourMatrix` with $\eta = 3 / 4$ yields negative log-ratio, step count
$\ell \le 0$, and locality $R = 1$, while an explicit $1$-local Sherali–Adams pseudo-distribution
attains $\tilde{\mathbb{E}}_D[x^\top A x] = 8 > 6 = \eta \|A\|_1$. -/
theorem exists_counterexample_os19_unscaled_threshold :
    let A := signedCycleFourMatrix
    let π_star := minRowL1Norm A / matrixL1Norm A
    let ρ := realMatrixSpectralRadius (normWalkMatrix A)
    let η : ℝ := 3 / 4
    A.IsSymm ∧
    (∀ u, A u u = 0) ∧
    (∀ u v, ∃ z : ℤ, A u v = (z : ℝ) ∧ (z = 0 ∨ z = 1 ∨ z = -1)) ∧
    π_star = 1 / 4 ∧
    ρ = 1 / Real.sqrt 2 ∧
    min (π_star ^ (-(1 / 2 : ℝ))) ρ < η ∧
    (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η)) < 0 ∧
    ⌈(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η))⌉₊ = 0 ∧
    ⌈(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η))⌉ ≤ 0 ∧
    ∃ D : Ω[Fin 4] → ℝ,
      IsLocalPseudoDist 1 D ∧
      pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x)) = 8 ∧
      η * matrixL1Norm A < |pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x))| := by
  dsimp only
  have hpi : minRowL1Norm signedCycleFourMatrix / matrixL1Norm signedCycleFourMatrix = 1 / 4 := by
    rw [minRowL1Norm_signedCycleFourMatrix, matrixL1Norm_signedCycleFourMatrix]; norm_num
  have hrho : realMatrixSpectralRadius (normWalkMatrix signedCycleFourMatrix) =
      1 / Real.sqrt 2 :=
    realMatrixSpectralRadius_normWalkMatrix_signedCycleFourMatrix
  have hsqrt_lt : 1 / Real.sqrt 2 < (3 / 4 : ℝ) := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : ((4 / 3 : ℝ)) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    linarith [(sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2)).mp hsq]
  have hmin : min ((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) (1 / Real.sqrt 2) < 3 / 4 :=
    lt_of_le_of_lt (min_le_right _ _) hsqrt_lt
  have hlog_neg :
      (1 / 4 : ℝ) * Real.log (4 * (3 / 4 : ℝ) ^ 2 * (1 / 4) / 25) /
        Real.log (5 * (1 / Real.sqrt 2) / (2 * (3 / 4))) < 0 := by
    have hnum : Real.log (4 * (3 / 4 : ℝ) ^ 2 * (1 / 4) / 25) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hden_arg : 1 < 5 * (1 / Real.sqrt 2) / (2 * (3 / 4)) := by
      have hs2 : Real.sqrt 2 < 10 / 3 := by
        have hsq : (Real.sqrt 2) ^ 2 < ((10 / 3 : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp hsq
      have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [one_lt_div (by norm_num)]
      have : (2 * (3 / 4 : ℝ)) < 5 * (1 / Real.sqrt 2) := by
        rw [mul_one_div, lt_div_iff₀ hspos]; linarith
      exact this
    have hden : 0 < Real.log (5 * (1 / Real.sqrt 2) / (2 * (3 / 4))) := Real.log_pos hden_arg
    exact div_neg_of_neg_of_pos (by linarith) hden
  refine ⟨signedCycleFourMatrix_isSymm, signedCycleFourMatrix_diag,
    exists_int_signedCycleFourMatrix_apply, hpi, hrho, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpi, hrho]; exact hmin
  · rw [hpi, hrho]; exact hlog_neg
  · rw [hpi, hrho]; exact Nat.ceil_eq_zero.mpr hlog_neg.le
  · rw [hpi, hrho]; exact Int.ceil_le.mpr (by simpa using hlog_neg.le)
  · let D := pseudoDistOfMoments signedCycleFourMoments
    have hD : IsLocalPseudoDist 1 D := by
      rw [isLocalPseudoDist_pseudoDistOfMoments_iff]
      refine ⟨by simp [signedCycleFourMoments], fun J hJ y ↦ ?_⟩
      rw [marginalDist_pseudoDistOfMoments, pseudoDistOfMoments_def]
      refine div_nonneg ?_ (by positivity)
      have hterm : ∀ S : Finset J,
          signedCycleFourMoments (S.map ⟨Subtype.val, Subtype.val_injective⟩) *
            chi ℝ S y =
          if S = ∅ then 1 else 0 := fun S ↦ by
        by_cases hS : S = ∅
        · subst hS; simp [signedCycleFourMoments]
        · have hcard1 : (S.map ⟨Subtype.val, Subtype.val_injective⟩).card ≤ 1 := by
            rw [Finset.card_map]; exact (Finset.card_le_univ S).trans (by simpa using hJ)
          have hne2 : ∀ a b : Fin 4, a ≠ b →
              S.map ⟨Subtype.val, Subtype.val_injective⟩ ≠ {a, b} := fun a b hab heq ↦ by
            have hc := congrArg Finset.card heq
            rw [Finset.card_pair hab] at hc; omega
          have hm0 : signedCycleFourMoments (S.map ⟨Subtype.val, Subtype.val_injective⟩) = 0 := by
            simp only [signedCycleFourMoments, Finset.map_eq_empty, hS, ↓reduceIte]
            rw [ite_eq_right_iff.mpr fun h1 ↦ (h1.elim (hne2 0 2 (by decide))
                  fun h2 ↦ h2.elim (hne2 0 3 (by decide)) (hne2 1 2 (by decide))).elim,
                ite_eq_right_iff.mpr fun h3 ↦ (hne2 1 3 (by decide) h3).elim]
          simp [hS, hm0]
      simp_rw [hterm]
      simp
    have hqf : (fun x : Ω[Fin 4] ↦ matrixQuadForm signedCycleFourMatrix (boolSignVec x)) =
        fun x ↦ 2 * chi ℝ ({0, 2} : Finset (Fin 4)) x +
          2 * chi ℝ ({0, 3} : Finset (Fin 4)) x +
          2 * chi ℝ ({1, 2} : Finset (Fin 4)) x +
          (-2) * chi ℝ ({1, 3} : Finset (Fin 4)) x := by
      funext x
      rw [matrixQuadForm_def, Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, boolSignVec_apply, chi_eq_prod_signVal,
        Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
        Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
        Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]
      simp [signedCycleFourMatrix]
      ring
    have hexp : pseudoExpect D
        (fun x ↦ matrixQuadForm signedCycleFourMatrix (boolSignVec x)) = 8 := by
      rw [hqf, pseudoExpect_add, pseudoExpect_add, pseudoExpect_add,
        pseudoExpect_smul, pseudoExpect_smul, pseudoExpect_smul, pseudoExpect_smul]
      simp only [D, pseudoExpect_pseudoDistOfMoments_chi]
      have h02 : signedCycleFourMoments {0, 2} = 1 := by
        unfold signedCycleFourMoments
        rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
      have h03 : signedCycleFourMoments {0, 3} = 1 := by
        unfold signedCycleFourMoments
        rw [ite_eq_right_iff.mpr (by decide),
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl rfl)) h]
      have h12 : signedCycleFourMoments {1, 2} = 1 := by
        unfold signedCycleFourMoments
        rw [ite_eq_right_iff.mpr (by decide),
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr rfl)) h]
      have h13 : signedCycleFourMoments {1, 3} = -1 := by
        unfold signedCycleFourMoments
        rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      linarith [h02, h03, h12, h13]
    refine ⟨D, hD, hexp, ?_⟩
    rw [hexp, matrixL1Norm_signedCycleFourMatrix]
    norm_num

/-- Tuple-indexed ($t = 1$, $n = 4$) form of `exists_counterexample_os19_unscaled_threshold`
on `Matrix (Fin 1 → Fin 4) (Fin 1 → Fin 4) ℝ` and `tensorVec x`. -/
theorem exists_counterexample_os19_tuple_unscaled_threshold :
    ∃ A : Matrix (Fin 1 → Fin 4) (Fin 1 → Fin 4) ℝ,
      let π_star := minRowL1Norm A / matrixL1Norm A
      let ρ := realMatrixSpectralRadius (normWalkMatrix A)
      let η : ℝ := 3 / 4
      A.IsSymm ∧
      (∀ S, A S S = 0) ∧
      (∀ S T, ∃ z : ℤ, A S T = (z : ℝ)) ∧
      π_star = 1 / 4 ∧
      ρ = 1 / Real.sqrt 2 ∧
      min (π_star ^ (-(1 / 2 : ℝ))) ρ < η ∧
      ⌈(1 / 4 : ℝ) * Real.log (4 * η ^ 2 * π_star / 25) / Real.log (5 * ρ / (2 * η))⌉₊ = 0 ∧
      ∃ D : Ω[Fin 4] → ℝ,
        IsLocalPseudoDist 1 D ∧
        pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x)) = 8 ∧
        η * matrixL1Norm A < |pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x))| := by
  let e : Fin 4 ≃ (Fin 1 → Fin 4) := (Equiv.funUnique (Fin 1) (Fin 4)).symm
  let A : Matrix (Fin 1 → Fin 4) (Fin 1 → Fin 4) ℝ :=
    Matrix.reindex e e signedCycleFourMatrix
  obtain ⟨hsym, hdiag, hint, hpi, hrho, hmin, _, hceil, _, D, hD, hexp, hgt⟩ :=
    exists_counterexample_os19_unscaled_threshold
  have hpiA : minRowL1Norm A / matrixL1Norm A = 1 / 4 := by
    dsimp only [A]
    rw [minRowL1Norm_reindex, matrixL1Norm_reindex]
    exact hpi
  have hrhoA : realMatrixSpectralRadius (normWalkMatrix A) = 1 / Real.sqrt 2 := by
    dsimp only [A]
    rw [normWalkMatrix_reindex, realMatrixSpectralRadius_reindex]
    exact hrho
  have hqf : ∀ x : Ω[Fin 4],
      matrixQuadForm A (tensorVec x) = matrixQuadForm signedCycleFourMatrix (boolSignVec x) :=
    fun x ↦ by
      rw [matrixQuadForm_reindex]
      congr 1; ext u
      simp [e, tensorVec_def, tupleMonomial_def, boolSignVec_apply]
  refine ⟨A, isSymm_reindex e hsym,
    fun S ↦ by
      dsimp only [A]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]; exact hdiag (e.symm S),
    fun S T ↦ let ⟨z, hz, _⟩ := hint (e.symm S) (e.symm T); ⟨z, by simpa [A] using hz⟩,
    hpiA, hrhoA, ?_, ?_, D, hD, ?_, ?_⟩
  · rw [hpiA, hrhoA, ← hpi, ← hrho]; exact hmin
  · rw [hpiA, hrhoA]; rw [hpi, hrho] at hceil; exact hceil
  · simpa [hqf] using hexp
  · rw [show matrixL1Norm A = matrixL1Norm signedCycleFourMatrix from
      matrixL1Norm_reindex e signedCycleFourMatrix]
    simpa [hqf] using hgt

end Papers.arxiv_2608_18048
