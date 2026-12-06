module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00266.TemporalProjected
public import Papers.arxiv_2601_00266.TemporalProjectedVariance

import Papers.arxiv_2601_00266.ScroogeApprox

/-!
# Witness Parameter Bounds and Proxy-Variance Estimates for Temporal Projected Convergence

Supporting concrete parameter bounds, proxy-variance estimates, and diagonal-ensemble block
reductions for the joint non-vacuity witness `temporalProjected_witness` on
`(Fin 2 × Fin 1000000) × Fin (10 ^ 16)` at `k = 2` for `arXiv:2601.00266v3` (`main_v8.tex`,
Sec. III.B.2 Proposition 1 l.519–521 and App. D.2 l.2045–2119).

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. III.B.2
(Proposition 1, lines 519–521) and App. D.2 (lines 2045–2119).
-/

public section
noncomputable section

open MeasureTheory Metric
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### 1. Concrete witness parameters and reduced-block Hilbert–Schmidt bounds -/

section TemporalWitnessBounds

/-- Left subsystem dimension `2 × 10^6` for the concrete temporal projected-ensemble witness. -/
abbrev witnessDA := Fin 2 × Fin 1000000

/-- Right (bath) subsystem dimension `10^16` for the concrete temporal projected-ensemble
witness. -/
abbrev witnessDB := Fin (10 ^ 16)

/-- Non-uniform probability weights on `witnessDA` (`9 / 20000000` vs `11 / 20000000`). -/
abbrev witnessW : witnessDA → ℝ :=
  fun a ↦ if a.1 = 0 then (9 / 20000000 : ℝ) else (11 / 20000000 : ℝ)

/-- Pure product state vector on `witnessDA × witnessDB` with marginal weights `witnessW`. -/
abbrev witnessPsi0 : witnessDA × witnessDB → ℂ :=
  fun p ↦ (Real.sqrt (witnessW p.1 / (10 ^ 16 : ℝ)) : ℂ)

/-- Marginal left-subsystem pure state vector `√(witnessW a)`. -/
abbrev witnessPsiA : witnessDA → ℂ :=
  fun a ↦ (Real.sqrt (witnessW a) : ℂ)

/-- Reduced diagonal density matrix on `witnessDA` with eigenvalues `witnessW a`. -/
abbrev witnessSigmaA : Matrix witnessDA witnessDA ℂ :=
  Matrix.diagonal fun a ↦ (witnessW a : ℂ)

/-- Nonnegativity of the witness left-subsystem weights `witnessW`. -/
theorem witnessW_nonneg (a : witnessDA) : 0 ≤ witnessW a := by
  dsimp only [witnessW]; split_ifs <;> norm_num

private lemma witnessW_le (a : witnessDA) : witnessW a ≤ 11 / 20000000 := by
  dsimp only [witnessW]; split_ifs <;> norm_num

/-- Normalization `∑ a : witnessDA, witnessW a = 1` of the witness left-subsystem weights. -/
theorem witnessW_sum : ∑ a : witnessDA, witnessW a = 1 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [witnessW, ↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma witnessSigmaA_isDensityMatrix : witnessSigmaA.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.diagonal fun a ↦
    Complex.nonneg_iff.mpr ⟨witnessW_nonneg a, rfl⟩, ?_⟩
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, witnessW_sum, Complex.ofReal_one]

private lemma hsNorm_diagonal_sq {d : Type*} [Fintype d] [DecidableEq d] (f : d → ℝ) :
    hsNorm (Matrix.diagonal fun a ↦ (f a : ℂ)) ^ 2 = ∑ a : d, f a ^ 2 := by
  rw [hsNorm_sq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j
    (fun i _ hij ↦ by
      simp only [Matrix.diagonal_apply_ne _ hij, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma witnessSigmaA_hsNorm_sq : hsNorm witnessSigmaA ^ 2 = 101 / 200000000 := by
  rw [hsNorm_diagonal_sq witnessW, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [witnessW, ↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Strict Hilbert–Schmidt norm bound `hsNorm witnessSigmaA < 1 / 1000`. -/
theorem witnessSigmaA_hsNorm_lt : hsNorm witnessSigmaA < 1 / 1000 := by
  have hsq : hsNorm witnessSigmaA ^ 2 < (1 / 1000 : ℝ) ^ 2 := by
    rw [witnessSigmaA_hsNorm_sq]; norm_num
  nlinarith only [hsq, hsNorm_nonneg witnessSigmaA]

private lemma witness_card_dA : (Fintype.card witnessDA : ℝ) = 2000000 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

private lemma witness_symSubspaceDim_le :
    (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) ≤ (2000000 : ℝ) ^ 2 := by
  have hD_card_nat : Fintype.card witnessDA = 2000000 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have h2 := Matrix.factorial_mul_symSubspaceDim 2000000 2
  rw [Nat.factorial_two, Finset.prod_range_succ, Finset.prod_range_one] at h2
  rw [hD_card_nat]
  have hle : Matrix.symSubspaceDim 2000000 2 ≤ 2000000 ^ 2 := by omega
  exact_mod_cast hle

private lemma witness_diag_ent_le (I : Fin 2 → witnessDA) :
    ((2000000 : ℝ) * (Real.sqrt (witnessW (I 0)) * Real.sqrt (witnessW (I 1)))) ≤ 11 / 10 := by
  have h1 (a : witnessDA) : Real.sqrt (2000000 * witnessW a) ≤ Real.sqrt (11 / 10) :=
    Real.sqrt_le_sqrt (by have := witnessW_le a; linarith)
  calc (2000000 : ℝ) * (Real.sqrt (witnessW (I 0)) * Real.sqrt (witnessW (I 1)))
      = Real.sqrt (2000000 * witnessW (I 0)) * Real.sqrt (2000000 * witnessW (I 1)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show Real.sqrt 2000000 * Real.sqrt (witnessW (I 0)) *
            (Real.sqrt 2000000 * Real.sqrt (witnessW (I 1))) =
            (Real.sqrt 2000000 * Real.sqrt 2000000) *
              (Real.sqrt (witnessW (I 0)) * Real.sqrt (witnessW (I 1))) by ring,
          Real.mul_self_sqrt (by positivity)]
    _ ≤ Real.sqrt (11 / 10) * Real.sqrt (11 / 10) :=
        mul_le_mul (h1 _) (h1 _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 11 / 10 := Real.mul_self_sqrt (by norm_num)

private lemma sqrtDensity_diagonal {d : Type*} [Fintype d] [DecidableEq d]
    {w : d → ℝ} (hw : ∀ a, 0 ≤ w a) :
    sqrtDensity (Matrix.diagonal fun a ↦ (w a : ℂ)) =
      Matrix.diagonal fun a ↦ (Real.sqrt (w a) : ℂ) := by
  have hpsd : (Matrix.diagonal fun a ↦ (w a : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun a ↦ Complex.nonneg_iff.mpr ⟨hw a, rfl⟩
  have hsqrt_psd : (Matrix.diagonal fun a ↦ (Real.sqrt (w a) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun a ↦ Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
  rw [sqrtDensity_def, CFC.sqrt_eq_iff _ _ hpsd.nonneg hsqrt_psd.nonneg,
    Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw a)]
  · simp only [Matrix.diagonal_apply_ne _ hab]

private lemma tensorPower_two_diagonal {d : Type*} [DecidableEq d] (f : d → ℝ) :
    tensorPower 2 (Matrix.diagonal fun a ↦ (f a : ℂ)) = Matrix.diagonal fun I : Fin 2 → d ↦
      ((f (I 0) * f (I 1) : ℝ) : ℂ) := by
  ext I J
  rw [tensorPower_apply, Matrix.diagonal_apply, Fin.prod_univ_two]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte, Matrix.diagonal_apply_eq, Complex.ofReal_mul]
  · simp only [hIJ, ↓reduceIte]
    have h01 : I 0 ≠ J 0 ∨ I 1 ≠ J 1 := by
      by_contra h; push Not at h
      exact hIJ (funext fun r ↦ by fin_cases r <;> [exact h.1; exact h.2])
    rcases h01 with h0 | h1
    · simp only [Matrix.diagonal_apply_ne _ h0, zero_mul]
    · simp only [Matrix.diagonal_apply_ne _ h1, mul_zero]

private lemma witness_tensorPower_sqrtDensity :
    tensorPower 2 (sqrtDensity witnessSigmaA) = Matrix.diagonal fun I : Fin 2 → witnessDA ↦
      ((Real.sqrt (witnessW (I 0)) * Real.sqrt (witnessW (I 1)) : ℝ) : ℂ) := by
  rw [sqrtDensity_diagonal witnessW_nonneg, tensorPower_two_diagonal]

private lemma hsNorm_sq_diagonal_conj_le {d : Type*} [Fintype d] [DecidableEq d]
    {f : d → ℝ} {D M : ℝ} (hD : 0 ≤ D) (hf : ∀ a, 0 ≤ f a)
    (hbd : ∀ I : Fin 2 → d, D * (f (I 0) * f (I 1)) ≤ M)
    (A : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    hsNorm (((D : ℂ) ^ 2) • (Matrix.diagonal (fun I : Fin 2 → d ↦
        ((f (I 0) * f (I 1) : ℝ) : ℂ)) * A *
        Matrix.diagonal fun I : Fin 2 → d ↦ ((f (I 0) * f (I 1) : ℝ) : ℂ))) ^ 2 ≤
      M ^ 4 * hsNorm A ^ 2 := by
  rw [hsNorm_sq_eq_sum, hsNorm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hD,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hf _) (hf _)),
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hf _) (hf _)),
    show (D ^ 2 * ((f (I 0) * f (I 1)) * ‖A I J‖ * (f (J 0) * f (J 1)))) ^ 2 =
      (D * (f (I 0) * f (I 1))) ^ 2 * (D * (f (J 0) * f (J 1))) ^ 2 * ‖A I J‖ ^ 2 by ring]
  have hbd1 := pow_le_pow_left₀ (mul_nonneg hD (mul_nonneg (hf _) (hf _))) (hbd I) 2
  have hbd2 := pow_le_pow_left₀ (mul_nonneg hD (mul_nonneg (hf _) (hf _))) (hbd J) 2
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hbd1 hbd2 (sq_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq (by ring)

private lemma hsNorm_sq_witness_conj_le
    (A : Matrix (Fin 2 → witnessDA) (Fin 2 → witnessDA) ℂ) :
    hsNorm (((Fintype.card witnessDA : ℂ) ^ 2) • (tensorPower 2 (sqrtDensity witnessSigmaA) *
        A * tensorPower 2 (sqrtDensity witnessSigmaA))) ^ 2 ≤
      (11 / 10 : ℝ) ^ 4 * hsNorm A ^ 2 := by
  rw [witness_tensorPower_sqrtDensity, ← Complex.ofReal_natCast, witness_card_dA]
  exact hsNorm_sq_diagonal_conj_le (by norm_num) (fun a ↦ Real.sqrt_nonneg _)
    witness_diag_ent_le A

/-! ### 2. Factored proxy-variance bounds for the witness -/

private lemma witness_proxy_variance_part1
    (q : witnessDB → ℝ) (hq_eq : ∀ z : witnessDB, q z = (10 ^ 16 : ℝ)⁻¹) :
    (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      ∫ θ, hsNorm (unnormalizedProjectedMoment q
        ((1 : Matrix.unitaryGroup (witnessDA × witnessDB) ℂ).1.mulVec
          (randomPhaseVec witnessPsi0 θ)) 2 -
        randomPhaseMoment witnessPsiA 2) ^ 2 ∂phaseTorusMeasure (witnessDA × witnessDB) ≤
      4 / 10000 := by
  have : Nonempty witnessDB := ⟨⟨0, by norm_num⟩⟩
  have hψ_eq (θ : witnessDA × witnessDB → sphere (0 : ℂ) 1) :
      (1 : Matrix.unitaryGroup (witnessDA × witnessDB) ℂ).1.mulVec
        (randomPhaseVec witnessPsi0 θ) = randomPhaseVec witnessPsi0 θ :=
    Matrix.one_mulVec _
  have hq_fun : q = fun _ : witnessDB ↦ (Fintype.card witnessDB : ℝ)⁻¹ := by
    funext z; rw [hq_eq z, Fintype.card_fin]; norm_num
  have hvar := randomPhase_proxy_variance_le_product (dA := witnessDA) (dB := witnessDB)
    witnessW witnessW_nonneg witnessW_sum
  dsimp only at hvar
  have hvar' : ∫ θ, hsNorm (unnormalizedProjectedMoment q
      ((1 : Matrix.unitaryGroup (witnessDA × witnessDB) ℂ).1.mulVec
        (randomPhaseVec witnessPsi0 θ)) 2 -
      randomPhaseMoment witnessPsiA 2) ^ 2 ∂phaseTorusMeasure (witnessDA × witnessDB) ≤
      (10 ^ 16 : ℝ)⁻¹ := by
    simp only [hψ_eq, hq_fun]
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hvar
  calc (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
        ∫ θ, hsNorm (unnormalizedProjectedMoment q
          ((1 : Matrix.unitaryGroup (witnessDA × witnessDB) ℂ).1.mulVec
            (randomPhaseVec witnessPsi0 θ)) 2 -
          randomPhaseMoment witnessPsiA 2) ^ 2 ∂phaseTorusMeasure (witnessDA × witnessDB)
      ≤ (2000000 : ℝ) ^ 2 * (10 ^ 16 : ℝ)⁻¹ :=
        mul_le_mul witness_symSubspaceDim_le hvar' (integral_nonneg fun _ ↦ sq_nonneg _)
          (by positivity)
    _ = 4 / 10000 := by norm_num

private lemma witness_proxy_variance_part2 :
    (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      hsNorm (randomPhaseMoment witnessPsiA 2 - unnormalizedScroogeMoment witnessSigmaA 2) ^ 2 ≤
      1 / 10000 := by
  have : Nonempty witnessDA := ⟨(0, 0)⟩
  have hdiagA : diagonalEnsemble witnessPsiA = witnessSigmaA := by
    ext a b; by_cases hab : a = b
    · subst hab
      dsimp only [witnessSigmaA, witnessPsiA]
      rw [diagonalEnsemble_def, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow,
        Real.sq_sqrt (witnessW_nonneg a)]
    · simp only [diagonalEnsemble_def, witnessSigmaA, Matrix.diagonal_apply_ne _ hab]
  have hM_eq : randomPhaseMoment witnessPsiA 2 =
      ((Fintype.card witnessDA : ℂ) ^ 2) • (tensorPower 2 (sqrtDensity witnessSigmaA) *
        unifPhaseMoment witnessDA 2 * tensorPower 2 (sqrtDensity witnessSigmaA)) := by
    rw [randomPhaseMoment_eq_card_pow_smul_conj_unifPhaseMoment witnessPsiA 2, hdiagA]
  have hU_eq : unnormalizedScroogeMoment witnessSigmaA 2 =
      ((Fintype.card witnessDA : ℂ) ^ 2) • (tensorPower 2 (sqrtDensity witnessSigmaA) *
        Matrix.haarStateMoment witnessDA 2 * tensorPower 2 (sqrtDensity witnessSigmaA)) :=
    unnormalizedScroogeMoment_def witnessSigmaA 2
  have hdiff_eq : randomPhaseMoment witnessPsiA 2 - unnormalizedScroogeMoment witnessSigmaA 2 =
      ((Fintype.card witnessDA : ℂ) ^ 2) • (tensorPower 2 (sqrtDensity witnessSigmaA) *
        (unifPhaseMoment witnessDA 2 - Matrix.haarStateMoment witnessDA 2) *
        tensorPower 2 (sqrtDensity witnessSigmaA)) := by
    rw [hM_eq, hU_eq, ← smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hhs_le : hsNorm (randomPhaseMoment witnessPsiA 2 -
      unnormalizedScroogeMoment witnessSigmaA 2) ^ 2 ≤
      (11 / 10 : ℝ) ^ 4 *
        hsNorm (unifPhaseMoment witnessDA 2 - Matrix.haarStateMoment witnessDA 2) ^ 2 := by
    rw [hdiff_eq]
    exact hsNorm_sq_witness_conj_le _
  have hdiff_unif := hsNorm_unifPhaseMoment_two_sub_haarStateMoment_sq_le (d := witnessDA)
  rw [witness_card_dA] at hdiff_unif
  calc (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
        hsNorm (randomPhaseMoment witnessPsiA 2 - unnormalizedScroogeMoment witnessSigmaA 2) ^ 2
      ≤ (2000000 : ℝ) ^ 2 * ((11 / 10 : ℝ) ^ 4 * (3 / (2000000 : ℝ) ^ 3)) :=
        mul_le_mul witness_symSubspaceDim_le
          (hhs_le.trans (mul_le_mul_of_nonneg_left hdiff_unif (by positivity)))
          (sq_nonneg _) (by positivity)
    _ ≤ 1 / 10000 := by norm_num

private lemma witness_proxy_variance_part3 :
    (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      hsNorm (unnormalizedScroogeMoment witnessSigmaA 2 -
        scroogeMoment witnessSigmaA 2) ^ 2 ≤ 1 / 100 := by
  have : Nonempty witnessDA := ⟨(0, 0)⟩
  have h20 : 20 * ((2 - 1 : ℕ) : ℝ) ^ 2 * hsNorm witnessSigmaA ≤ 1 := by
    norm_num; linarith only [witnessSigmaA_hsNorm_lt]
  have hrel := isRelativeOperatorApprox_scroogeMoment_unnormalized
    witnessSigmaA_isDensityMatrix (by omega : 1 ≤ 2) h20
  have hhs_rel := hsNorm_sub_le_of_isRelativeOperatorApprox hrel
    (posSemidef_unnormalizedScroogeMoment witnessSigmaA 2)
    (mul_nonneg (by norm_num) (hsNorm_nonneg witnessSigmaA))
  have hU_hs : (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      hsNorm (unnormalizedScroogeMoment witnessSigmaA 2) ^ 2 ≤ (11 / 10 : ℝ) ^ 4 := by
    have hH_hs : hsNorm (Matrix.haarStateMoment witnessDA 2) ^ 2 =
        (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ)⁻¹ := by
      rw [hsNorm_sq_of_isHermitian (Matrix.isHermitian_haarStateMoment 2),
        Matrix.haarStateMoment_mul_self, Matrix.trace_smul, Matrix.trace_haarStateMoment,
        smul_eq_mul, mul_one]
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hU_le : hsNorm (unnormalizedScroogeMoment witnessSigmaA 2) ^ 2 ≤
        (11 / 10 : ℝ) ^ 4 * hsNorm (Matrix.haarStateMoment witnessDA 2) ^ 2 := by
      rw [unnormalizedScroogeMoment_def]
      exact hsNorm_sq_witness_conj_le _
    have hsym_ne : (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos 2)).ne'
    calc (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
          hsNorm (unnormalizedScroogeMoment witnessSigmaA 2) ^ 2
        ≤ (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
            ((11 / 10 : ℝ) ^ 4 *
              (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (hU_le.trans_eq (by rw [hH_hs])) (Nat.cast_nonneg _)
      _ = (11 / 10 : ℝ) ^ 4 := by field_simp [hsym_ne]
  have hUS_sq : hsNorm (unnormalizedScroogeMoment witnessSigmaA 2 -
      scroogeMoment witnessSigmaA 2) ^ 2 ≤
      (48 * hsNorm witnessSigmaA) ^ 2 *
        hsNorm (unnormalizedScroogeMoment witnessSigmaA 2) ^ 2 := by
    have h1 : hsNorm (unnormalizedScroogeMoment witnessSigmaA 2 -
        scroogeMoment witnessSigmaA 2) ≤
        48 * hsNorm witnessSigmaA * hsNorm (unnormalizedScroogeMoment witnessSigmaA 2) := by
      rw [← hsNorm_neg, neg_sub]
      simpa only [show (3 : ℝ) * (4 : ℝ) ^ 2 * ((2 - 1 : ℕ) : ℝ) = 48 by norm_num]
        using hhs_rel
    exact (pow_le_pow_left₀ (hsNorm_nonneg _) h1 2).trans_eq (by ring)
  calc (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
        hsNorm (unnormalizedScroogeMoment witnessSigmaA 2 -
          scroogeMoment witnessSigmaA 2) ^ 2
      ≤ (48 * hsNorm witnessSigmaA) ^ 2 *
          ((Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
            hsNorm (unnormalizedScroogeMoment witnessSigmaA 2) ^ 2) :=
        (mul_le_mul_of_nonneg_left hUS_sq (Nat.cast_nonneg _)).trans_eq (by ring)
    _ ≤ (48 * (1 / 1000 : ℝ)) ^ 2 * (11 / 10 : ℝ) ^ 4 := by
        refine mul_le_mul ?_ hU_hs (by positivity) (by positivity)
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (hsNorm_nonneg witnessSigmaA))
          (by linarith only [witnessSigmaA_hsNorm_lt]) 2
    _ ≤ 1 / 100 := by norm_num

/-- Total proxy-variance bound `< 1 / 25` for the concrete witness against
`scroogeMoment witnessSigmaA 2`. -/
theorem witness_proxy_variance_total
    (q : witnessDB → ℝ) (hq_eq : ∀ z : witnessDB, q z = (10 ^ 16 : ℝ)⁻¹)
    (S : Matrix (Fin 2 → witnessDA) (Fin 2 → witnessDA) ℂ)
    (hS : S = scroogeMoment witnessSigmaA 2) :
    (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      ∫ θ, hsNorm (unnormalizedProjectedMoment q
        ((1 : Matrix.unitaryGroup (witnessDA × witnessDB) ℂ).1.mulVec
          (randomPhaseVec witnessPsi0 θ)) 2 - S) ^ 2
        ∂phaseTorusMeasure (witnessDA × witnessDB) < 1 / 25 := by
  subst hS
  let U : Matrix.unitaryGroup (witnessDA × witnessDB) ℂ := 1
  let μRP := phaseTorusMeasure (witnessDA × witnessDB)
  let Ψθ := fun θ ↦ U.1.mulVec (randomPhaseVec witnessPsi0 θ)
  let M_RP := randomPhaseMoment witnessPsiA 2
  let U_S := unnormalizedScroogeMoment witnessSigmaA 2
  let S := scroogeMoment witnessSigmaA 2
  have hP1 : (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - M_RP) ^ 2 ∂μRP ≤ 4 / 10000 :=
    witness_proxy_variance_part1 q hq_eq
  have hP2 : (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      hsNorm (M_RP - U_S) ^ 2 ≤ 1 / 10000 :=
    witness_proxy_variance_part2
  have hP3 : (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      hsNorm (U_S - S) ^ 2 ≤ 1 / 100 :=
    witness_proxy_variance_part3
  have htri (θ : witnessDA × witnessDB → sphere (0 : ℂ) 1) :
      hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - S) ^ 2 ≤
        3 * hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - M_RP) ^ 2 +
          (3 * hsNorm (M_RP - U_S) ^ 2 + 3 * hsNorm (U_S - S) ^ 2) := by
    have h1 : hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - S) ≤
        hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - M_RP) +
          hsNorm (M_RP - U_S) + hsNorm (U_S - S) := by
      calc hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - S)
          ≤ hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - M_RP) + hsNorm (M_RP - S) :=
            hsNorm_sub_le _ _ _
        _ ≤ hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - M_RP) +
              (hsNorm (M_RP - U_S) + hsNorm (U_S - S)) :=
            add_le_add le_rfl (hsNorm_sub_le _ _ _)
        _ = _ := by ring
    have h2 := pow_le_pow_left₀ (hsNorm_nonneg _) h1 2
    set a := hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - M_RP)
    set b := hsNorm (M_RP - U_S)
    set c := hsNorm (U_S - S)
    nlinarith only [h2, sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have hint1 : Integrable (fun θ ↦
      hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - S) ^ 2) μRP :=
    integrable_hsNorm_sq_randomPhase_sub U.1 witnessPsi0 q 2 S
  have hint2 : Integrable (fun θ ↦
      hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - M_RP) ^ 2) μRP :=
    integrable_hsNorm_sq_randomPhase_sub U.1 witnessPsi0 q 2 M_RP
  have hint_rhs : Integrable (fun θ ↦
      3 * hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - M_RP) ^ 2 +
        (3 * hsNorm (M_RP - U_S) ^ 2 + 3 * hsNorm (U_S - S) ^ 2)) μRP :=
    (hint2.const_mul 3).add (integrable_const _)
  have him := integral_mono hint1 hint_rhs htri
  rw [integral_add (hint2.const_mul 3) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at him
  have hmul := mul_le_mul_of_nonneg_left him
    (Nat.cast_nonneg (Matrix.symSubspaceDim (Fintype.card witnessDA) 2))
  change (Matrix.symSubspaceDim (Fintype.card witnessDA) 2 : ℝ) *
      ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψθ θ) 2 - S) ^ 2 ∂μRP < 1 / 25
  linarith only [hmul, hP1, hP2, hP3]

/-! ### 3. Witness state normalization, partial trace, and Scrooge moment reductions -/

/-- Unit-norm property `∑ p, ‖witnessPsi0 p‖ ^ 2 = 1` for the witness bipartite state. -/
theorem witness_psi0_norm_sq : ∑ p : witnessDA × witnessDB, ‖witnessPsi0 p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  have h1 (a : witnessDA) : ∑ _z : witnessDB, ‖witnessPsi0 (a, _z)‖ ^ 2 = witnessW a := by
    have hpt (_z : witnessDB) : ‖witnessPsi0 (a, _z)‖ ^ 2 = witnessW a / (10 ^ 16 : ℝ) := by
      dsimp only [witnessPsi0]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (witnessW_nonneg a) (by norm_num))]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  simp_rw [h1]; exact witnessW_sum

/-- Uniform diagonal entries `((10 ^ 16 : ℝ)⁻¹ : ℂ)` for the partial trace of
`diagonalEnsemble witnessPsi0`. -/
theorem witness_partialTraceLeft_eq (z : witnessDB) :
    (diagonalEnsemble witnessPsi0).partialTraceLeft z z = ((10 ^ 16 : ℝ)⁻¹ : ℂ) := by
  rw [Matrix.partialTraceLeft_apply]
  have hterm (a : witnessDA) :
      diagonalEnsemble witnessPsi0 (a, z) (a, z) = ((witnessW a / (10 ^ 16 : ℝ) : ℝ) : ℂ) := by
    rw [diagonalEnsemble_def, Matrix.diagonal_apply_eq]
    dsimp only [witnessPsi0]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow,
      Real.sq_sqrt (div_nonneg (witnessW_nonneg a) (by norm_num))]
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_div, witnessW_sum]
  norm_num

/-- Each normalized conditional mixed block of `diagonalEnsemble witnessPsi0` equals
`witnessSigmaA`. -/
theorem witness_normalizedCondMixedBlock_eq (z : witnessDB) :
    normalizedCondMixedBlock (diagonalEnsemble witnessPsi0) z = witnessSigmaA := by
  ext a b
  rw [normalizedCondMixedBlock_def, witness_partialTraceLeft_eq z, inv_inv, Matrix.smul_apply,
    condMixedBlock_apply, diagonalEnsemble_def, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    dsimp only [witnessPsi0, witnessSigmaA]
    rw [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (witnessW_nonneg _) (by norm_num))]
    push_cast; ring
  · simp only [hab, ↓reduceIte, Prod.mk.injEq, false_and, mul_zero, witnessSigmaA,
      Matrix.diagonal_apply_ne _ hab]

/-- The generalized Scrooge second moment of `diagonalEnsemble witnessPsi0` reduces to
`scroogeMoment witnessSigmaA 2`. -/
theorem witness_generalizedScroogeMoment_eq :
    generalizedScroogeMoment (diagonalEnsemble witnessPsi0) 2 = scroogeMoment witnessSigmaA 2 := by
  rw [generalizedScroogeMoment_def]
  simp_rw [witness_partialTraceLeft_eq, witness_normalizedCondMixedBlock_eq, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hc16 : ((10 ^ 16 : ℕ) : ℂ) * (((10 ^ 16 : ℝ)⁻¹ : ℂ)) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_inv_cancel₀ (by norm_num),
      Complex.ofReal_one]
  rw [show (Fintype.card witnessDB : ℂ) = ((10 ^ 16 : ℕ) : ℂ) by simp only [Fintype.card_fin],
    hc16, one_smul]

end TemporalWitnessBounds

end Papers.arxiv_2601_00266
