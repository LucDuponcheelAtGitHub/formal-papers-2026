module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet M. Elbir, Abdulkadir Celik, Asmaa
   Abdallah, Ahmed M. Eltawil, "Boosting Spectral Efficiency via Spatial Path Index Modulation
   in RIS-Aided mMIMO", arXiv:2603.12619 (v1), https://arxiv.org/abs/2603.12619v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_12619.ChannelAndBeamforming
public import Papers.arxiv_2603_12619.MultiUserSPIM
public import Papers.arxiv_2603_12619.SingleUserSE
public import Papers.arxiv_2603_12619.SystemModel

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Concrete Counterexamples for Source Discrepancies (`arXiv:2603.12619v1`)

This module constructs genuine, non-degenerate finite-antenna wireless MIMO/RIS counterexamples
certifying each of the five compiled-source discrepancies documented in
`README.md#formalization-notes` for `arXiv:2603.12619v1`
(`p141_SPIM_IRS_v3_TWC_revision.tex`), satisfying all standing
and local constraints (`HasConstantModulus`, `HasHybridPower`, `HasCombinerConstantModulus`,
positive noise variance `σ_n² > 0`, unit-modulus RIS phases, and unitary SVD), together with the
cross-module bridge `seFD_le_risQuadForm_bound` for Eq. (31).

## Main declarations

- **Discrepancy 1 counterexamples**: `Papers.arxiv_2603_12619.erratum1_lemma1_counterexample`,
  `Papers.arxiv_2603_12619.erratum1_eq11_counterexample`.
- **Discrepancy 2 counterexamples**: `Papers.arxiv_2603_12619.theorem1RHSAsWritten`,
  `Papers.arxiv_2603_12619.erratum2_theorem1_ideal_beamformer_counterexample`,
  `Papers.arxiv_2603_12619.erratum2_theorem1_two_pattern_spim_counterexample`.
- **Discrepancy 3 counterexample**: `Papers.arxiv_2603_12619.optRIS3AsWritten`,
  `Papers.arxiv_2603_12619.erratum3_opt_RIS3_counterexample`.
- **Discrepancy 4 counterexamples**: `Papers.arxiv_2603_12619.OptRISMU2AsWritten`,
  `Papers.arxiv_2603_12619.erratum4_opt_RIS_MU_vector_counterexample`,
  `Papers.arxiv_2603_12619.erratum4_opt_RIS_MU_noise_counterexample`.
- **OMP step-5 residual witness & cross-module RIS upper bound**:
  `Papers.arxiv_2603_12619.ompResidualUpdate_not_orth_ne_R`,
  `Papers.arxiv_2603_12619.seFD_le_risQuadForm_bound`.

## Source correspondence

Corresponds to `p141_SPIM_IRS_v3_TWC_revision.tex`
(`arXiv:2603.12619v1`):
- Section III-A, Eq. (11) (L368–371), Section III-B, Eq. (14) (L390), Lemma 1 (L393–396), and
  Appendix A Eq. (47) (L1024): `erratum1_lemma1_counterexample`, `erratum1_eq11_counterexample`.
- Section III-B, Theorem 2 (Eq. (16), L414–421) and Appendix B (L1046–1132):
  `theorem1RHSAsWritten`, `erratum2_theorem1_ideal_beamformer_counterexample`,
  `erratum2_theorem1_two_pattern_spim_counterexample`.
- Section IV-A.1, Algorithm 1 Step 5 (L603): `ompResidualUpdate_not_orth_ne_R`.
- Section IV-B, Eq. (31) (L625–629) and Eq. (32) (L631–636): `seFD_le_risQuadForm_bound`.
- Section IV-B, Eq. (33) (L637–641) and L643: `optRIS3AsWritten`,
  `erratum3_opt_RIS3_counterexample`.
- Section V-B, L772, Eq. (45) (L773–778), and Eq. (46) (L782–790): `OptRISMU2AsWritten`,
  `erratum4_opt_RIS_MU_vector_counterexample`, `erratum4_opt_RIS_MU_noise_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical documentation of the compiled-source
discrepancies certified in Sections 1–5 below.
-/

public section

namespace Papers.arxiv_2603_12619

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### 1. Erratum 1: Missing `N̄` exponent in `se_mmWave` and Lemma 1 (`lemma1`) -/

/-- Genuine `N̄ = 2, N = 2, N_RF = 1, N_S = 1, M = 2, S = 1` RIS-mMIMO system satisfying
`HasConstantModulus`, `HasHybridPower`, and `σ_n² = 2 > 0` on a full-rank cascaded channel where
`seSPIM 1 2 2 M = seMIMORepaired 2 (M 0) = log₂ (3 / 2)`, whereas `seMIMOAsWritten 2 (M 0) =
log₂ 3` differs by `1` (`seSPIM ≠ seMIMOAsWritten`). -/
theorem erratum1_lemma1_counterexample :
    ∃ (H_RU : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℝ) (H_BR : Matrix (Fin 2) (Fin 2) ℂ)
      (A : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ) (B : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ),
      HasConstantModulus (A 0) ∧
      HasHybridPower (A 0 * B 0) ∧
      let H := cascadedChannel H_RU (risPhaseMatrix ψ) H_BR
      let M : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ receivedCov 2 H (A i * B i)
      seSPIM 1 2 2 M = seMIMORepaired 2 (M 0) ∧
      seSPIM 1 2 2 M = Real.logb 2 (3 / 2) ∧
      seMIMOAsWritten 2 (M 0) = Real.logb 2 3 ∧
      seSPIM 1 2 2 M ≠ seMIMOAsWritten 2 (M 0) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let H_RU : Matrix (Fin 2) (Fin 2) ℂ := 1
  let ψ : Fin 2 → ℝ := fun _ ↦ 0
  let H_BR : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ (r : ℂ)
  let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hr_sq : (r : ℂ) * star (r : ℂ) = (2 : ℂ)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hrr : r * r = 2⁻¹ := by dsimp [r]; rw [← mul_inv, h2]
    rw [hrr, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hA : HasConstantModulus (A 0) := fun n j ↦ by
    fin_cases n <;> fin_cases j <;> simp [A, r]
  have hAB : A 0 * B 0 = A 0 := Matrix.mul_one _
  have hP : HasHybridPower (A 0 * B 0) := by
    rw [hasHybridPower_iff, hAB]
    simpa using norm_sq_eq_card_cols_of_hasConstantModulus (by norm_num : 0 < 2) hA
  have hΨ : risPhaseMatrix ψ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [risPhaseMatrix_def, ψ]
  have hH : cascadedChannel H_RU (risPhaseMatrix ψ) H_BR = 1 := by
    simp [cascadedChannel_def, H_RU, H_BR, hΨ]
  let M : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i ↦ receivedCov 2 (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR) (A i * B i)
  have hM0_eq : M 0 = Matrix.of ![![5 / 2, 1 / 2], ![1 / 2, 5 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [M, receivedCov_def, hH, hAB, A, Matrix.one_mul, Matrix.mul_one,
        Matrix.conjTranspose_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.conjTranspose_apply,
        smul_eq_mul, hr_sq]
      norm_num
  have hM0_det : (M 0).det.re = 6 := by
    rw [hM0_eq, Matrix.det_fin_two]
    norm_num
  have hrep_eq : seSPIM 1 2 2 M = seMIMORepaired 2 (M 0) :=
    seSPIM_one_eq_seMIMORepaired (by norm_num : (0 : ℝ) < 2) (by linarith)
  have hscaled_det : (((2 : ℝ)⁻¹ : ℂ) • M 0).det.re = 3 / 2 := by
    have hmat : ((2 : ℝ)⁻¹ : ℂ) • M 0 = Matrix.of ![![5 / 4, 1 / 4], ![1 / 4, 5 / 4]] := by
      rw [hM0_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hmat, Matrix.det_fin_two]
    norm_num
  have hspim_val : seSPIM 1 2 2 M = Real.logb 2 (3 / 2) := by
    rw [hrep_eq, seMIMORepaired_def, hscaled_det]
  have hasw_val : seMIMOAsWritten 2 (M 0) = Real.logb 2 3 := by
    rw [seMIMOAsWritten_def, hM0_det]
    norm_num
  refine ⟨H_RU, ψ, H_BR, A, B, hA, hP, hrep_eq, hspim_val, hasw_val, ?_⟩
  rw [hspim_val, hasw_val]
  exact ne_of_lt (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num))

/-- Genuine `N̄ = 2, N = 2, N_RF = 1, N_S = 1, M = 2, S = 1, σ_n² = 2` witness certifying that
Eq. (11) (L368–371) fails as written when the numerator `|\mathbf{M}_i|` is retained after factoring
out `log₂ |\mathbf{M}_i|`: `|M 0| = 6`, `|M 0 + M 0| = 24`, and
`log₂(6 / 24) ≠ log₂ 6 + log₂(6 / 24)`. -/
theorem erratum1_eq11_counterexample :
    ∃ (H_RU : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℝ) (H_BR : Matrix (Fin 2) (Fin 2) ℂ)
      (A : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ) (B : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ),
      HasConstantModulus (A 0) ∧
      HasHybridPower (A 0 * B 0) ∧
      let H := cascadedChannel H_RU (risPhaseMatrix ψ) H_BR
      let M : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ receivedCov 2 H (A i * B i)
      (M 0).det.re = 6 ∧
      (M 0 + M 0).det.re = 24 ∧
      (1 : ℝ)⁻¹ * ∑ i : Fin 1,
          Real.logb 2 (∑ j : Fin 1, (M i).det.re / (M i + M j).det.re) ≠
        (1 : ℝ)⁻¹ * ∑ i : Fin 1, Real.logb 2 (M i).det.re +
          (1 : ℝ)⁻¹ * ∑ i : Fin 1,
            Real.logb 2 (∑ j : Fin 1, (M i).det.re / (M i + M j).det.re) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let H_RU : Matrix (Fin 2) (Fin 2) ℂ := 1
  let ψ : Fin 2 → ℝ := fun _ ↦ 0
  let H_BR : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ (r : ℂ)
  let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hr_sq : (r : ℂ) * star (r : ℂ) = (2 : ℂ)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hrr : r * r = 2⁻¹ := by dsimp [r]; rw [← mul_inv, h2]
    rw [hrr, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hA : HasConstantModulus (A 0) := fun n j ↦ by
    fin_cases n <;> fin_cases j <;> simp [A, r]
  have hAB : A 0 * B 0 = A 0 := Matrix.mul_one _
  have hP : HasHybridPower (A 0 * B 0) := by
    rw [hasHybridPower_iff, hAB]
    simpa using norm_sq_eq_card_cols_of_hasConstantModulus (by norm_num : 0 < 2) hA
  have hΨ : risPhaseMatrix ψ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [risPhaseMatrix_def, ψ]
  have hH : cascadedChannel H_RU (risPhaseMatrix ψ) H_BR = 1 := by
    simp [cascadedChannel_def, H_RU, H_BR, hΨ]
  let M : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i ↦ receivedCov 2 (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR) (A i * B i)
  have hM0_eq : M 0 = Matrix.of ![![5 / 2, 1 / 2], ![1 / 2, 5 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [M, receivedCov_def, hH, hAB, A, Matrix.one_mul, Matrix.mul_one,
        Matrix.conjTranspose_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.conjTranspose_apply,
        smul_eq_mul, hr_sq]
      norm_num
  have hM0_det : (M 0).det.re = 6 := by
    rw [hM0_eq, Matrix.det_fin_two]; norm_num
  have hM00_det : (M 0 + M 0).det.re = 24 := by
    have hsum : M 0 + M 0 = Matrix.of ![![5, 1], ![1, 5]] := by
      rw [hM0_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hsum, Matrix.det_fin_two]; norm_num
  refine ⟨H_RU, ψ, H_BR, A, B, hA, hP, hM0_det, hM00_det, ?_⟩
  intro heq
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, inv_one, one_mul]
    at heq
  have hdet : (receivedCov 2 (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR)
      (A 0 * B 0)).det.re = 6 := hM0_det
  rw [hdet] at heq
  have hlog6 : Real.logb 2 6 = 0 := by linarith
  have hgt : (0 : ℝ) < Real.logb 2 6 := by
    rw [← Real.logb_one (b := 2)]
    exact Real.logb_lt_logb one_lt_two zero_lt_one (by norm_num)
  linarith

/-! ### 2. Erratum 2: Theorem 2 (`thereom1` / `thereom1eq`) and Appendix B (`se_mmwave`, `xi2`) -/

/-- Unrepaired scalar Frobenius-norm lower bound formula
`log₂ (S / 4) - N_S - S⁻¹ log₂ (∏ i, ∑ j, 2 ^ (-(u i + u j)))` with `u z = ‖V₁ᴴ F_z‖_F²`. -/
@[expose]
noncomputable def theorem1RHSAsWritten {N N_S S : ℕ} (V₁ : Matrix (Fin N) (Fin N_S) ℂ)
    (F : Fin S → Matrix (Fin N) (Fin N_S) ℂ) : ℝ :=
  let u : Fin S → ℝ := fun z ↦ ‖V₁ᴴ * F z‖ ^ 2
  Real.logb 2 ((S : ℝ) / 4) - (N_S : ℝ) -
    (S : ℝ)⁻¹ * Real.logb 2 (∏ i : Fin S, ∑ j : Fin S, (2 : ℝ) ^ (-(u i + u j)))

/-- Ideal-alignment counterexample to `theorem1RHSAsWritten` (`N̄ = 4, N = 4, N_RF = 4, N_S = 4,
S = 1`, `σ_n² = 1`): with normalized `4 × 4` Hadamard analog beamformer `A 0` (`|A_{n,r}| = 1/2 =
1/√4`) and baseband `B 0 = A 0ᴴ` so `F 0 = A 0 * B 0 = I₄ = V₁` satisfies `HasConstantModulus`,
`HasHybridPower`, and exact subspace alignment `V₁ᴴ F 0 = I₄` (`u 0 = 4`), `seSPIM - seFD = 0`,
whereas `theorem1RHSAsWritten = 2 > 0` (`¬ (2 ≤ 0)`). -/
theorem erratum2_theorem1_ideal_beamformer_counterexample :
    ∃ (H : Matrix (Fin 4) (Fin 4) ℂ) (U V : Matrix.unitaryGroup (Fin 4) ℂ)
      (σ : Fin (min 4 4) → ℝ) (A : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ)
      (B : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ),
      Matrix.IsUnitaryFullSVD H U σ V ∧
      HasConstantModulus (A 0) ∧
      HasHybridPower (A 0 * B 0) ∧
      let hNS : 4 ≤ min 4 4 := by omega
      let V₁ := Matrix.rightSingularSubmatrix V hNS
      let F : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ := fun i ↦ A i * B i
      V₁ᴴ * F 0 = 1 ∧
      seSPIM 1 4 1 (fun i ↦ receivedCov 1 H (F i)) - seFD 1 hNS σ = 0 ∧
      theorem1RHSAsWritten V₁ F = 2 ∧
      ¬ (theorem1RHSAsWritten V₁ F ≤
        seSPIM 1 4 1 (fun i ↦ receivedCov 1 H (F i)) - seFD 1 hNS σ) := by
  let H : Matrix (Fin 4) (Fin 4) ℂ := 1
  let σ : Fin (min 4 4) → ℝ := fun _ ↦ 1
  let A₀ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of
    ![![(2 : ℂ)⁻¹, 2⁻¹, 2⁻¹, 2⁻¹],
      ![2⁻¹, -2⁻¹, 2⁻¹, -2⁻¹],
      ![2⁻¹, 2⁻¹, -2⁻¹, -2⁻¹],
      ![2⁻¹, -2⁻¹, -2⁻¹, 2⁻¹]]
  let B₀ : Matrix (Fin 4) (Fin 4) ℂ := A₀ᴴ
  have hAB : A₀ * B₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₀, B₀, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, map_ofNat] <;>
      norm_num
  have hsqrt4 : (Real.sqrt (4 : ℕ))⁻¹ = (2 : ℝ)⁻¹ := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa using congrArg Inv.inv h4
  have hA_cm : HasConstantModulus A₀ := by
    intro n j
    rw [hsqrt4]
    fin_cases n <;> fin_cases j <;> simp [A₀]
  have hnorm_I4 : ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ ^ 2 = 4 := by
    rw [← Matrix.re_trace_conjTranspose_mul_eq_norm_sq]
    simp [Matrix.trace_one]
  have hP : HasHybridPower (A₀ * B₀) := by
    rw [hasHybridPower_iff, hAB, hnorm_I4]
    norm_num
  have hSVD : Matrix.IsUnitaryFullSVD H 1 σ 1 := by
    refine (Matrix.isUnitaryFullSVD_iff).mpr ⟨fun _ ↦ by norm_num, fun _ _ _ ↦ le_rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, σ, Matrix.rectDiagMatrix_apply]
  let hNS : 4 ≤ min 4 4 := by omega
  have hV1 : Matrix.rightSingularSubmatrix (1 : Matrix.unitaryGroup (Fin 4) ℂ) hNS = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let A : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ := fun _ ↦ A₀
  let B : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ := fun _ ↦ B₀
  let F : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ := fun i ↦ A i * B i
  have hF0 : F 0 = 1 := hAB
  let V₁ := Matrix.rightSingularSubmatrix (1 : Matrix.unitaryGroup (Fin 4) ℂ) hNS
  have hVF : V₁ᴴ * F 0 = 1 := by
    dsimp [V₁]
    rw [hV1, hF0, Matrix.conjTranspose_one, Matrix.one_mul]
  have hM0_eq : receivedCov 1 H (F 0) = ((5 / 4 : ℝ) : ℂ) • 1 := by
    rw [receivedCov_def, hF0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H] <;> norm_num
  have hM0_det : (receivedCov 1 H (F 0)).det.re = (5 / 4 : ℝ) ^ 4 := by
    rw [hM0_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hSPIM : seSPIM 1 4 1 (fun i ↦ receivedCov 1 H (F i)) = Real.logb 2 ((5 / 4 : ℝ) ^ 4) := by
    rw [seSPIM_one_eq_seMIMORepaired zero_lt_one (by rw [hM0_det]; positivity),
      seMIMORepaired_def]
    have h1 : (((1 : ℝ)⁻¹ : ℂ) • receivedCov 1 H (F 0)) = receivedCov 1 H (F 0) := by simp
    rw [h1, hM0_det]
  have hFD : seFD 1 hNS σ = Real.logb 2 ((5 / 4 : ℝ) ^ 4) := by
    rw [seFD_def]
    have hdiag : (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        Matrix.diagonal (fun k : Fin 4 ↦
          ((((1 : ℝ) * (4 : ℕ))⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ)) =
        ((5 / 4 : ℝ) : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [σ] <;> norm_num
    rw [hdiag, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiff : seSPIM 1 4 1 (fun i ↦ receivedCov 1 H (F i)) - seFD 1 hNS σ = 0 := by
    rw [hSPIM, hFD, sub_self]
  have hu0 : ‖V₁ᴴ * F 0‖ ^ 2 = 4 := by
    rw [hVF, hnorm_I4]
  have hrhs : theorem1RHSAsWritten V₁ F = 2 := by
    dsimp [theorem1RHSAsWritten]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Finset.sum_singleton, hu0, Nat.cast_one, inv_one, one_mul]
    have h14 : Real.logb 2 ((1 : ℝ) / 4) = -2 := by
      rw [show (1 : ℝ) / 4 = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    have h28 : Real.logb 2 ((2 : ℝ) ^ (-((4 : ℝ) + 4))) = -8 := by
      rw [Real.logb_rpow two_pos one_lt_two.ne']
      norm_num
    rw [h14, h28]
    norm_num
  refine ⟨H, 1, 1, σ, A, B, hSVD, hA_cm, hP, hVF, hdiff, hrhs, ?_⟩
  rw [hrhs, hdiff]
  norm_num

/-- Multi-pattern SPIM counterexample to `theorem1RHSAsWritten` (`L = 2, L_S = 1, S = 2, N̄ = 1,
N = 2, N_RF = 1, N_S = 1, σ_n² = 1`): with orthogonal constant-modulus DFT steering vectors
`A 0 = (√2)⁻¹ !![1; 1]`, `A 1 = (√2)⁻¹ !![1; -1]`, `B i = 1`, and channel `H = !![8, 8]`
(`σ₀ = 8 √2`, unitary right singular matrix `V`), every standing constraint holds
(`HasConstantModulus`, `HasHybridPower`, `spimPatternCount 2 1 = 2`), yet
`seSPIM - seFD < -3` while `theorem1RHSAsWritten > -3`. -/
theorem erratum2_theorem1_two_pattern_spim_counterexample :
    spimPatternCount 2 1 = 2 ∧
    ∃ (H : Matrix (Fin 1) (Fin 2) ℂ) (U : Matrix.unitaryGroup (Fin 1) ℂ)
      (V : Matrix.unitaryGroup (Fin 2) ℂ) (σ : Fin (min 1 2) → ℝ)
      (A : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ) (B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ),
      Matrix.IsUnitaryFullSVD H U σ V ∧
      (∀ i, HasConstantModulus (A i)) ∧
      (∀ i, HasHybridPower (A i * B i)) ∧
      let hNS : 1 ≤ min 1 2 := by omega
      let V₁ := Matrix.rightSingularSubmatrix V hNS
      let F : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun i ↦ A i * B i
      seSPIM 2 1 1 (fun i ↦ receivedCov 1 H (F i)) - seFD 1 hNS σ < -3 ∧
      -3 < theorem1RHSAsWritten V₁ F ∧
      ¬ (theorem1RHSAsWritten V₁ F ≤
        seSPIM 2 1 1 (fun i ↦ receivedCov 1 H (F i)) - seFD 1 hNS σ) := by
  refine ⟨by rw [spimPatternCount_def, spimBits_eq_nat_log]; decide, ?_⟩
  let r : ℝ := (Real.sqrt 2)⁻¹
  let s2 : ℝ := Real.sqrt 2
  let H : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![8, 8]]
  let Vmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(r : ℂ), r], ![r, -r]]
  have hr_sq' : (r : ℂ) * (r : ℂ) = (2 : ℂ)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← Complex.ofReal_mul, show r * r = 2⁻¹ by dsimp [r]; rw [← mul_inv, h2]]
    norm_num
  have hV_unit : Vmat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Vmat, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq, Complex.conj_ofReal, hr_sq']
      norm_num
    · simp [Vmat, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Vmat, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Vmat, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.mk_one, Fin.isValue, Matrix.one_apply_eq, map_neg, Complex.conj_ofReal, neg_mul,
        mul_neg, neg_neg, hr_sq']
      norm_num
  let V : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Vmat, hV_unit⟩
  let σ : Fin (min 1 2) → ℝ := fun _ ↦ 8 * s2
  have hs2_r : 8 * (s2 : ℂ) * (r : ℂ) = 8 := by
    have hreal : (8 * s2 : ℝ) * r = 8 := by
      dsimp [s2, r]
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', mul_one]
    have h := congrArg (Complex.ofReal) hreal
    simpa using h
  have hSVD : Matrix.IsUnitaryFullSVD H 1 σ V := by
    refine (Matrix.isUnitaryFullSVD_iff).mpr
      ⟨fun _ ↦ by positivity, fun i j _ ↦ by fin_cases i; fin_cases j; rfl, ?_⟩
    ext i j
    fin_cases i; fin_cases j <;>
      simp [H, σ, V, Vmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.rectDiagMatrix_apply, hs2_r]
  let A : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ :=
    ![ Matrix.of ![![(r : ℂ)], ![r]], Matrix.of ![![(r : ℂ)], ![-r]] ]
  let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hA_cm : ∀ i : Fin 2, HasConstantModulus (A i) := by
    intro i n j
    fin_cases i <;> fin_cases n <;> fin_cases j <;> simp [A, r]
  have hP : ∀ i : Fin 2, HasHybridPower (A i * B i) := fun i ↦ by
    rw [hasHybridPower_iff, Matrix.mul_one]
    simpa using norm_sq_eq_card_cols_of_hasConstantModulus (by norm_num : 0 < 2) (hA_cm i)
  let hNS : 1 ≤ min 1 2 := by omega
  let F : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun i ↦ A i * B i
  have hF_eq : ∀ i, F i = A i := fun i ↦ Matrix.mul_one _
  have hHF0 : H * F 0 = Matrix.of ![![(8 * s2 : ℂ)]] := by
    rw [hF_eq]
    ext p q; fin_cases p; fin_cases q
    simp only [H, A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one]
    calc (8 : ℂ) * r + 8 * r = 2 * (8 * (s2 : ℂ) * r) * ((s2 : ℂ)⁻¹) := by
          have hs2_ne : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
          field_simp [hs2_ne]; ring
      _ = 16 * (s2 : ℂ)⁻¹ := by rw [hs2_r]; ring
      _ = 8 * (s2 : ℂ) := by
          have h2 : (s2 : ℂ) * s2 = 2 := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          have hs2_ne : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
          field_simp [hs2_ne]; linear_combination -8 * h2
  have hHF1 : H * F 1 = 0 := by
    rw [hF_eq]
    ext p q; fin_cases p; fin_cases q
    simp [H, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hs2_sq : (8 * s2) ^ 2 = 128 := by
    calc (8 * s2) ^ 2 = 64 * s2 ^ 2 := by ring
      _ = 64 * 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 128 := by norm_num
  have hM0 : receivedCov 1 H (F 0) = Matrix.diagonal ![129] := by
    have hprod : H * F 0 * (F 0)ᴴ * Hᴴ = (H * F 0) * (H * F 0)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [receivedCov_def, hprod, hHF0]
    ext p q; fin_cases p; fin_cases q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one, Nat.cast_one, inv_one, Complex.ofReal_one, one_mul, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.diagonal_apply]
    have h128 : (8 * (s2 : ℂ)) * (starRingEnd ℂ) (8 * (s2 : ℂ)) = 128 := by
      rw [map_mul, Complex.conj_ofReal, map_ofNat]
      have h : (((8 * s2) ^ 2 : ℝ) : ℂ) = 128 := by exact_mod_cast hs2_sq
      simpa [sq] using h
    rw [h128]; norm_num
  have hM1 : receivedCov 1 H (F 1) = Matrix.diagonal ![1] := by
    have hprod : H * F 1 * (F 1)ᴴ * Hᴴ = (H * F 1) * (H * F 1)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [receivedCov_def, hprod, hHF1]
    ext p q; fin_cases p; fin_cases q; simp
  have hdet_diag1 : ∀ a b : ℂ,
      (Matrix.diagonal ![a] + Matrix.diagonal ![b]).det.re = (a + b).re := by
    intro a b
    have h : Matrix.diagonal ![a] + Matrix.diagonal ![b] = Matrix.diagonal ![a + b] := by
      ext p q; fin_cases p; fin_cases q; simp
    rw [h, Matrix.det_diagonal]; simp
  have hdet00 : (receivedCov 1 H (F 0) + receivedCov 1 H (F 0)).det.re = 258 := by
    rw [hM0, hdet_diag1]; norm_num
  have hdet01 : (receivedCov 1 H (F 0) + receivedCov 1 H (F 1)).det.re = 130 := by
    rw [hM0, hM1, hdet_diag1]; norm_num
  have hdet10 : (receivedCov 1 H (F 1) + receivedCov 1 H (F 0)).det.re = 130 := by
    rw [hM1, hM0, hdet_diag1]; norm_num
  have hdet11 : (receivedCov 1 H (F 1) + receivedCov 1 H (F 1)).det.re = 2 := by
    rw [hM1, hdet_diag1]; norm_num
  have hSPIM_le : seSPIM 2 1 1 (fun i ↦ receivedCov 1 H (F i)) < 4 := by
    rw [seSPIM_def]
    simp only [Fin.sum_univ_two, pow_one, hdet00, hdet01, hdet10, hdet11, Nat.cast_ofNat]
    have h1 : (2 : ℝ) / (2 * 1) = 1 := by norm_num
    rw [h1, Real.logb_one]
    have hlog0 : -7 < Real.logb 2 ((258 : ℝ)⁻¹ + 130⁻¹) := by
      have hgt : ((2 : ℝ) ^ (7 : ℕ))⁻¹ < (258 : ℝ)⁻¹ + 130⁻¹ := by norm_num
      have h := Real.logb_lt_logb one_lt_two (by positivity) hgt
      rwa [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Nat.cast_ofNat] at h
    have hlog1 : -1 < Real.logb 2 ((130 : ℝ)⁻¹ + 2⁻¹) := by
      have hgt : (2 : ℝ)⁻¹ < (130 : ℝ)⁻¹ + 2⁻¹ := by norm_num
      have h := Real.logb_lt_logb one_lt_two (by positivity) hgt
      rwa [Real.logb_inv, Real.logb_self_eq_one one_lt_two] at h
    linarith
  have hFD_gt : 7 < seFD 1 hNS σ := by
    rw [seFD_def]
    have hmat : (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        Matrix.diagonal (fun k : Fin 1 ↦
          ((((1 : ℝ) * (1 : ℕ))⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal ![129] := by
      ext p q; fin_cases p; fin_cases q
      simp [σ, hs2_sq]; norm_num
    rw [hmat, Matrix.det_diagonal]
    simp only [Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero]
    have hre : (129 : ℂ).re = 129 := by norm_num
    rw [hre]
    have hgt : (2 : ℝ) ^ (7 : ℕ) < 129 := by norm_num
    have h := Real.logb_lt_logb one_lt_two (by positivity) hgt
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat] at h
  have hdiff_lt : seSPIM 2 1 1 (fun i ↦ receivedCov 1 H (F i)) - seFD 1 hNS σ < -3 := by
    linarith
  let V₁ := Matrix.rightSingularSubmatrix V hNS
  have hV1 : V₁ = A 0 := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [V₁, Matrix.rightSingularSubmatrix_apply, V, Vmat, A]
  have hu0 : ‖V₁ᴴ * F 0‖ ^ 2 = 1 := by
    rw [hV1, hF_eq]
    have hA0_gram : (A 0)ᴴ * A 0 = 1 := by
      ext p q; fin_cases p; fin_cases q
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        hr_sq']
      norm_num
    rw [hA0_gram, ← Matrix.re_trace_conjTranspose_mul_eq_norm_sq]
    simp
  have hu1 : ‖V₁ᴴ * F 1‖ ^ 2 = 0 := by
    rw [hV1, hF_eq]
    have hA01 : (A 0)ᴴ * A 1 = 0 := by
      ext p q; fin_cases p; fin_cases q
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hA01, norm_zero, zero_pow two_ne_zero]
  have hrhs_gt : -3 < theorem1RHSAsWritten V₁ F := by
    dsimp [theorem1RHSAsWritten]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, hu0, hu1, Nat.cast_one]
    norm_num [Nat.cast_ofNat]
    have hlog12 : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    rw [hlog12]
    have hlt2 : Real.logb 2 (9 / 8 : ℝ) < 1 := by
      have h := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 9 / 8)
        (by norm_num : (9 : ℝ) / 8 < 2)
      rwa [Real.logb_self_eq_one one_lt_two] at h
    linarith
  refine ⟨H, 1, V, σ, A, B, hSVD, hA_cm, hP, hdiff_lt, hrhs_gt, ?_⟩
  linarith

/-! ### 3. Erratum 3: Conjugated phase signs in `opt_RIS3` -/

/-- Unrepaired coordinate decomposition formula using `exp (i (ψ_{m₁} - ψ_{m₂}))` and
`2 Re{ exp (i ψ_m) ∑_{j ≠ m} Q_{m,j} exp (-i ψ_j) }`, conjugating the phase exponents relative to
`(risPhaseVector ψ)ᴴ Q (risPhaseVector ψ)`. -/
@[expose]
noncomputable def optRIS3AsWritten {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℂ)
    (ψ : Fin M → ℝ) (m : Fin M) : ℝ :=
  (∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ ∈ Finset.univ.erase m,
    Q m₁ m₂ * Complex.exp (Complex.I * ((ψ m₁ - ψ m₂ : ℝ) : ℂ))).re +
  (Q m m).re +
  2 * (Complex.exp (Complex.I * (ψ m : ℂ)) *
    ∑ j ∈ Finset.univ.erase m, Q m j * Complex.exp (-Complex.I * (ψ j : ℂ))).re

/-- Genuine `N̄ = 1, M = 2, N = 1` cascaded RIS channel (`H_RU = !![1, I]`, `H_BR = !![1; 1]`)
where `Q = risQuadraticMatrix H_RU H_BR = !![1, I; -I, 1]` is Hermitian and positive
semidefinite, and at `ψ = ![π / 2, 0]` (`m = 0`), the true objective
`(star (risPhaseVector ψ) ⬝ᵥ Q *ᵥ risPhaseVector ψ).re` attains its global maximum `4`, whereas
`optRIS3AsWritten Q ψ 0 = 0` (`4 ≠ 0`). -/
theorem erratum3_opt_RIS3_counterexample :
    ∃ (H_RU : Matrix (Fin 1) (Fin 2) ℂ) (H_BR : Matrix (Fin 2) (Fin 1) ℂ)
      (ψ : Fin 2 → ℝ),
      let Q := risQuadraticMatrix H_RU H_BR
      Q.IsHermitian ∧ Q.PosSemidef ∧
      ((cascadedChannel H_RU (risPhaseMatrix ψ) H_BR) *
        (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR)ᴴ).trace.re = 4 ∧
      (star (risPhaseVector ψ) ⬝ᵥ Q *ᵥ risPhaseVector ψ).re = 4 ∧
      optRIS3AsWritten Q ψ 0 = 0 ∧
      (star (risPhaseVector ψ) ⬝ᵥ Q *ᵥ risPhaseVector ψ).re ≠ optRIS3AsWritten Q ψ 0 := by
  let H_RU : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, Complex.I]]
  let H_BR : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  let ψ : Fin 2 → ℝ := ![Real.pi / 2, 0]
  let Q := risQuadraticMatrix H_RU H_BR
  have hQ_herm : Q.IsHermitian := isHermitian_risQuadraticMatrix H_RU H_BR
  have hQ_psd : Q.PosSemidef := posSemidef_risQuadraticMatrix H_RU H_BR
  have hQ_eq : Q = Matrix.of ![![1, Complex.I], ![-Complex.I, 1]] := by
    dsimp only [Q]
    rw [risQuadraticMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H_RU, H_BR, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  have hexp_pi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_add, one_mul]
  have hv : risPhaseVector ψ = ![Complex.I, 1] := by
    ext m
    fin_cases m
    · simpa [risPhaseVector_apply, ψ] using hexp_pi2
    · simp [risPhaseVector_apply, ψ]
  have hquad : (star (risPhaseVector ψ) ⬝ᵥ Q *ᵥ risPhaseVector ψ).re = 4 := by
    rw [hv, hQ_eq]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.I_mul_I]
    norm_num
  have htr : ((cascadedChannel H_RU (risPhaseMatrix ψ) H_BR) *
      (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR)ᴴ).trace.re = 4 := by
    rw [re_trace_cascaded_eq_quadForm, hquad]
  have hasw : optRIS3AsWritten Q ψ 0 = 0 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    dsimp [optRIS3AsWritten]
    rw [herase, hQ_eq]
    simp only [Finset.sum_singleton, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
    have hψ0 : ψ 0 = Real.pi / 2 := rfl
    have hψ1 : ψ 1 = 0 := rfl
    rw [hψ0, hψ1]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.one_re]
    rw [hexp_pi2, Complex.I_mul_I]
    norm_num
  refine ⟨H_RU, H_BR, ψ, hQ_herm, hQ_psd, htr, hquad, hasw, ?_⟩
  rw [hquad, hasw]
  norm_num

/-! ### 4. Erratum 4: Index/conjugation and noise-sum discrepancies in `opt_RIS_MU2`/`3` -/

/-- Unrepaired multi-user quadratic RIS constraint placing `σSq` inside
`∑_{u' ≠ u} ((vᴴ Z_{u,u',i} v).re + σSq)`, yielding `(U - 1) σSq` instead of `U σSq`. -/
@[expose]
def OptRISMU2AsWritten {NBar M N N_RF : ℕ} (U S : ℕ) (σSq : ℝ)
    (c : Fin S → Fin U → Fin NBar → ℂ) (H_RU : Fin U → Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ)
    (b : Fin S → Fin U → Fin N_RF → ℂ) (κ : Fin U → ℝ) (v : Fin M → ℂ) : Prop :=
  ∀ (i : Fin S) (u : Fin U),
    let Z : Fin U → Matrix (Fin M) (Fin M) ℂ := fun u' ↦
      muRISQuadMatrix (muRISVectorRepaired (c i u) (H_RU u) H_BR (A i) (b i u'))
    κ u * ∑ u' ∈ Finset.univ.erase u, ((star v ⬝ᵥ Z u' *ᵥ v).re + σSq) ≤
      (star v ⬝ᵥ Z u *ᵥ v).re

/-- Counterexample to `muRISVectorAsWritten`: for `U = 2, M = 2, N̄ = 2, N = 2, N_RF = 2` with
constant-modulus `A` and `c`, unit-modulus RIS phases `v = ![1, I]`, and distinct user channels
`H_RU 0 ≠ H_RU 1`, using `muRISVectorAsWritten (c 0) (H_RU 1)` gives squared inner product `1 / 2`,
whereas the actual interference power on user `0`'s cascaded channel
`cascadedChannel (H_RU 0) (risPhaseMatrixComplex v) H_BR` is `0` (`1 / 2 ≠ 0`). -/
theorem erratum4_opt_RIS_MU_vector_counterexample :
    ∃ (c : Fin 2 → Fin 2 → ℂ) (H_RU : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (H_BR : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ)
      (b : Fin 2 → Fin 2 → ℂ) (v : Fin 2 → ℂ),
      HasConstantModulus A ∧ HasCombinerConstantModulus c ∧ (∀ m, ‖v m‖ = 1) ∧
      Complex.normSq (star v ⬝ᵥ muRISVectorAsWritten (c 0) (H_RU 1) H_BR A (b 1)) = 1 / 2 ∧
      Complex.normSq (star (c 0) ⬝ᵥ
        (cascadedChannel (H_RU 0) (risPhaseMatrixComplex v) H_BR *ᵥ (A *ᵥ b 1))) = 0 ∧
      Complex.normSq (star v ⬝ᵥ muRISVectorAsWritten (c 0) (H_RU 1) H_BR A (b 1)) ≠
        Complex.normSq (star (c 0) ⬝ᵥ
          (cascadedChannel (H_RU 0) (risPhaseMatrixComplex v) H_BR *ᵥ (A *ᵥ b 1))) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let c : Fin 2 → Fin 2 → ℂ := ![(r : ℂ) • ![1, 1], (r : ℂ) • ![1, -1]]
  let H_RU : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.of ![![1, Complex.I], ![0, 0]], Matrix.of ![![1, 1], ![0, 0]]]
  let H_BR : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(r : ℂ), r], ![r, -r]]
  let b : Fin 2 → Fin 2 → ℂ := ![ ![0, 1], ![1, 0] ]
  let v : Fin 2 → ℂ := ![1, Complex.I]
  have hr_sq' : (r : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [sq, ← Complex.ofReal_mul, show r * r = 2⁻¹ by dsimp [r]; rw [← mul_inv, h2]]
    norm_num
  have hA : HasConstantModulus A := fun n j ↦ by fin_cases n <;> fin_cases j <;> simp [A, r]
  have hc : HasCombinerConstantModulus c := fun u n ↦ by
    fin_cases u <;> fin_cases n <;> simp [c, r]
  have hv : ∀ m : Fin 2, ‖v m‖ = 1 := fun m ↦ by fin_cases m <;> simp [v]
  have hAb1 : A *ᵥ b 1 = ![(r : ℂ), (r : ℂ)] := by
    ext i
    fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htrue :
      Complex.normSq (star (c 0) ⬝ᵥ
        (cascadedChannel (H_RU 0) (risPhaseMatrixComplex v) H_BR *ᵥ (A *ᵥ b 1))) = 0 := by
    rw [cascadedChannel_def, risPhaseMatrixComplex_def, hAb1]
    have hmat : H_RU 0 * Matrix.diagonal v * H_BR =
        Matrix.of ![![1, -1], ![0, 0]] := by
      rw [show H_BR = 1 from rfl, Matrix.mul_one]
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp [H_RU, v, Matrix.mul_diagonal]
    have hvec : (H_RU 0 * Matrix.diagonal v * H_BR) *ᵥ ![(r : ℂ), (r : ℂ)] = 0 := by
      rw [hmat]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec, dotProduct_zero, Complex.normSq_zero]
  have hasw :
      Complex.normSq (star v ⬝ᵥ muRISVectorAsWritten (c 0) (H_RU 1) H_BR A (b 1)) = 1 / 2 := by
    have hz : muRISVectorAsWritten (c 0) (H_RU 1) H_BR A (b 1) =
        ![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹] := by
      ext m
      suffices h : muRISVectorAsWritten (c 0) (H_RU 1) H_BR A (b 1) m = (r : ℂ) ^ 2 by
        rw [h, hr_sq']
        fin_cases m <;> rfl
      fin_cases m <;>
      · simp [muRISVectorAsWritten_apply, A, b, H_BR, H_RU, c, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, sq]
    rw [hz]
    have hdot : star v ⬝ᵥ ![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹] = (2 : ℂ)⁻¹ * (1 - Complex.I) := by
      simp [v, dotProduct, Fin.sum_univ_two]
      ring
    rw [hdot, Complex.normSq_mul, Complex.normSq_inv]
    have hnorm2 : Complex.normSq (2 : ℂ) = 4 := by
      rw [← Complex.ofReal_ofNat, Complex.normSq_ofReal]; norm_num
    have hnorm1I : Complex.normSq (1 - Complex.I) = 2 := by
      rw [show (1 : ℂ) - Complex.I = (1 : ℝ) + ((-1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.normSq_add_mul_I]
      norm_num
    rw [hnorm2, hnorm1I]
    norm_num
  refine ⟨c, H_RU, H_BR, A, b, v, hA, hc, hv, hasw, htrue, ?_⟩
  rw [hasw, htrue]
  norm_num

/-- Counterexample to `OptRISMU2AsWritten`: at `U = 2, S = 1, M = 2, N̄ = 2, N = 2, N_RF = 2`,
`σ_n² = 2`, `κ_u = 1`, with constant-modulus `A`, constant-modulus combiner `c`, unit-power
symbols `‖s u‖ = 1`, and unit-modulus RIS phases `v = ![1, 1]`, the unrepaired constraint
`OptRISMU2AsWritten` is satisfied (`3 ≥ 3`), whereas `MURSINRThreshold` fails (`3 / 5 < 1`). -/
theorem erratum4_opt_RIS_MU_noise_counterexample :
    ∃ (c : Fin 1 → Fin 2 → Fin 2 → ℂ) (H_RU : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (H_BR : Matrix (Fin 2) (Fin 2) ℂ) (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (b : Fin 1 → Fin 2 → Fin 2 → ℂ) (s : Fin 2 → ℂ) (κ : Fin 2 → ℝ)
      (v : Fin 2 → ℂ),
      HasConstantModulus (A 0) ∧ HasCombinerConstantModulus (c 0) ∧
      (∀ u, ‖s u‖ = 1) ∧ (∀ u, 0 < κ u) ∧ (∀ m, ‖v m‖ = 1) ∧
      OptRISMU2AsWritten 2 1 2 c H_RU H_BR A b κ v ∧
      ¬ MURSINRThreshold 2 1 2 c H_RU H_BR A b s κ v := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let s3 : ℝ := Real.sqrt 3
  let c₀ : Fin 2 → Fin 2 → ℂ := ![(r : ℂ) • ![1, 1], (r : ℂ) • ![1, -1]]
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(r : ℂ), r], ![r, -r]]
  let b₀ : Fin 2 → Fin 2 → ℂ := ![![(s3 : ℂ), 1], ![1, (s3 : ℂ)]]
  let v : Fin 2 → ℂ := ![1, 1]
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hr_sq' : (r : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [sq, ← Complex.ofReal_mul, show r * r = 2⁻¹ by dsimp [r]; rw [← mul_inv, h2]]
    norm_num
  have hs3_sq : Complex.normSq (s3 : ℂ) = 3 := by
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]
  have hA : HasConstantModulus A₀ := fun n j ↦ by fin_cases n <;> fin_cases j <;> simp [A₀, r]
  have hc : HasCombinerConstantModulus c₀ := fun u n ↦ by
    fin_cases u <;> fin_cases n <;> simp [c₀, r]
  have hv : ∀ m : Fin 2, ‖v m‖ = 1 := fun m ↦ by fin_cases m <;> simp [v]
  have hs : ∀ u : Fin 2, ‖(fun _ : Fin 2 ↦ (1 : ℂ)) u‖ = 1 := fun _ ↦ norm_one
  have hCasc : cascadedChannel I₂ (risPhaseMatrixComplex v) I₂ = I₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cascadedChannel_def, risPhaseMatrixComplex_def, v, I₂]
  have hpower : ∀ u₁ u₂ : Fin 2,
      Complex.normSq (star (c₀ u₁) ⬝ᵥ
        (cascadedChannel I₂ (risPhaseMatrixComplex v) I₂ *ᵥ (A₀ *ᵥ b₀ u₂))) =
        if u₁ = u₂ then 3 else 1 := by
    intro u₁ u₂
    rw [hCasc]
    have h1mul : I₂ *ᵥ (A₀ *ᵥ b₀ u₂) = A₀ *ᵥ b₀ u₂ := Matrix.one_mulVec _
    rw [h1mul]
    have hdot : star (c₀ u₁) ⬝ᵥ (A₀ *ᵥ b₀ u₂) = if u₁ = u₂ then (s3 : ℂ) else 1 := by
      fin_cases u₁ <;> fin_cases u₂ <;>
        simp [c₀, A₀, b₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        ring_nf <;> simp [hr_sq'] <;> ring
    rw [hdot]
    split_ifs <;> simp [hs3_sq]
  have hquad_val : ∀ u₁ u₂ : Fin 2,
      (star v ⬝ᵥ muRISQuadMatrix (muRISVectorRepaired (c₀ u₁) I₂ I₂ A₀ (b₀ u₂)) *ᵥ v).re =
        if u₁ = u₂ then 3 else 1 := fun u₁ u₂ ↦ by
    rw [muRIS_quadForm_eq_normSq, hpower]
  have hasw : OptRISMU2AsWritten 2 1 2 (fun _ ↦ c₀) (fun _ ↦ I₂) I₂ (fun _ ↦ A₀)
      (fun _ ↦ b₀) (fun _ ↦ 1) v := by
    intro i u
    fin_cases i
    fin_cases u
    · change (1 : ℝ) * ∑ u' ∈ (Finset.univ : Finset (Fin 2)).erase 0,
        ((star v ⬝ᵥ muRISQuadMatrix (muRISVectorRepaired (c₀ 0) I₂ I₂ A₀ (b₀ u')) *ᵥ v).re + 2) ≤
        (star v ⬝ᵥ muRISQuadMatrix (muRISVectorRepaired (c₀ 0) I₂ I₂ A₀ (b₀ 0)) *ᵥ v).re
      have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [herase, Finset.sum_singleton, hquad_val 0 1, hquad_val 0 0]
      norm_num
    · change (1 : ℝ) * ∑ u' ∈ (Finset.univ : Finset (Fin 2)).erase 1,
        ((star v ⬝ᵥ muRISQuadMatrix (muRISVectorRepaired (c₀ 1) I₂ I₂ A₀ (b₀ u')) *ᵥ v).re + 2) ≤
        (star v ⬝ᵥ muRISQuadMatrix (muRISVectorRepaired (c₀ 1) I₂ I₂ A₀ (b₀ 1)) *ᵥ v).re
      have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [herase, Finset.sum_singleton, hquad_val 1 0, hquad_val 1 1]
      norm_num
  have hnot_sinr : ¬ MURSINRThreshold 2 1 2 (fun _ ↦ c₀) (fun _ ↦ I₂) I₂ (fun _ ↦ A₀)
      (fun _ ↦ b₀) (fun _ ↦ 1) (fun _ ↦ 1) v := by
    intro hsinr
    have h00 : 1 ≤ muSINR 2 2 c₀
        (fun _ ↦ cascadedChannel I₂ (risPhaseMatrixComplex v) I₂) A₀ b₀ (fun _ ↦ 1) 0 :=
      (murSINRThreshold_iff 2 1 2 (fun _ ↦ c₀) (fun _ ↦ I₂) I₂
        (fun _ ↦ A₀) (fun _ ↦ b₀) (fun _ ↦ 1) (fun _ ↦ 1) v).mp hsinr 0 0
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hp00 : Complex.normSq (star (c₀ 0) ⬝ᵥ
        (cascadedChannel I₂ (risPhaseMatrixComplex v) I₂ *ᵥ (A₀ *ᵥ ((1 : ℂ) • b₀ 0)))) = 3 := by
      simpa [one_smul] using hpower 0 0
    have hp01 : Complex.normSq (star (c₀ 0) ⬝ᵥ
        (cascadedChannel I₂ (risPhaseMatrixComplex v) I₂ *ᵥ (A₀ *ᵥ ((1 : ℂ) • b₀ 1)))) = 1 := by
      simpa [one_smul] using hpower 0 1
    change 1 ≤ (((2 : ℕ) : ℝ)⁻¹ *
        Complex.normSq (star (c₀ 0) ⬝ᵥ
          (cascadedChannel I₂ (risPhaseMatrixComplex v) I₂ *ᵥ (A₀ *ᵥ ((1 : ℂ) • b₀ 0))))) /
        (((2 : ℕ) : ℝ)⁻¹ * ∑ u' ∈ (Finset.univ : Finset (Fin 2)).erase 0,
          Complex.normSq (star (c₀ 0) ⬝ᵥ
            (cascadedChannel I₂ (risPhaseMatrixComplex v) I₂ *ᵥ (A₀ *ᵥ ((1 : ℂ) • b₀ u')))) + 2)
      at h00
    rw [herase, Finset.sum_singleton, hp00, hp01] at h00
    norm_num at h00
  exact ⟨fun _ ↦ c₀, fun _ ↦ I₂, I₂, fun _ ↦ A₀, fun _ ↦ b₀, fun _ ↦ 1, fun _ ↦ 1, v,
    hA, hc, hs, fun _ ↦ one_pos, hv, hasw, hnot_sinr⟩

/-! ### 5. Algorithm 1 Step 5 (`R_res = R` requirement for OMP residual orthogonality) -/

/-- Witness certifying that literal Algorithm 1 Step 5 (`L603`) fails residual orthogonality when
`R_res ≠ R`: starting from `R = !![1; 0]` and two constant-modulus atoms `A₁ = (√2)⁻¹ !![1; 1]`
and `A₂ = (√2)⁻¹ !![1, 1; 1, I]`, the step-1 residual `R₁ = ompResidualUpdate R A₁ R` satisfies
`A₁ᴴ * R₁ = 0`, yet `A₂ᴴ * ompResidualUpdate R A₂ R₁ ≠ 0` (whereas `ompResidual_orth_of_eq_R`
gives `A₂ᴴ * ompResidualUpdate R A₂ R = 0`). -/
theorem ompResidualUpdate_not_orth_ne_R :
    ∃ (R : Matrix (Fin 2) (Fin 1) ℂ) (A₁ : Matrix (Fin 2) (Fin 1) ℂ)
      (A₂ : Matrix (Fin 2) (Fin 2) ℂ),
      HasConstantModulus A₁ ∧ HasConstantModulus A₂ ∧
      let R₁ := ompResidualUpdate R A₁ R
      A₁ᴴ * R₁ = 0 ∧
      A₂ᴴ * ompResidualUpdate R A₂ R = 0 ∧
      A₂ᴴ * ompResidualUpdate R A₂ R₁ ≠ 0 := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let R : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let A₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(r : ℂ)], ![r]]
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(r : ℂ), r], ![r, Complex.I * r]]
  have hr_ne : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne'
  have hr_sq : (r : ℂ) * (r : ℂ) = (2 : ℂ)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← Complex.ofReal_mul, show r * r = 2⁻¹ by dsimp [r]; rw [← mul_inv, h2]]; norm_num
  have hCM1 : HasConstantModulus A₁ := fun n j ↦ by
    fin_cases n <;> fin_cases j <;> simp [A₁, r]
  have hCM2 : HasConstantModulus A₂ := fun n j ↦ by
    fin_cases n <;> fin_cases j <;> simp [A₂, r]
  have hA1_gram : A₁ᴴ * A₁ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [A₁, Matrix.mul_apply, Fin.sum_univ_two, hr_sq]; norm_num
  have hA1R : A₁ᴴ * R = Matrix.of ![![(r : ℂ)]] := by
    ext i j; fin_cases i; fin_cases j
    simp [A₁, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hR1 : ompResidualUpdate R A₁ R = Matrix.of ![![(2 : ℂ)⁻¹], ![-(2 : ℂ)⁻¹]] := by
    rw [ompResidualUpdate_def, hA1_gram, Matrix.pinv_one, Matrix.one_mul, hA1R]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, A₁, hr_sq]; norm_num
  have hA2_det_ne : A₂.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [A₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have heq : (r : ℂ) * (Complex.I * r) - (r : ℂ) * r =
        ((r : ℂ) * (r : ℂ)) * (Complex.I - 1) := by ring
    rw [heq, hr_sq]
    intro h0
    have hI : Complex.I - 1 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exfalso; norm_num at h
      · exact h
    have him : (Complex.I - 1).im = 0 := congrArg Complex.im hI
    simp at him
  have hG_det_ne : (A₂ᴴ * A₂).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.mpr hA2_det_ne) hA2_det_ne
  have hG_unit : IsUnit (A₂ᴴ * A₂) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hG_det_ne)
  have hproj2 : A₂ * ((A₂ᴴ * A₂).pinv * A₂ᴴ) = 1 := by
    rw [Matrix.IsUnit.pinv_eq_inv hG_unit]
    have hinv_eq : (A₂ᴴ * A₂)⁻¹ * A₂ᴴ = A₂⁻¹ := by
      calc (A₂ᴴ * A₂)⁻¹ * A₂ᴴ
          = (A₂ᴴ * A₂)⁻¹ * ((A₂ᴴ * A₂) * A₂⁻¹) := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A₂ (Ne.isUnit hA2_det_ne),
                Matrix.mul_one]
        _ = ((A₂ᴴ * A₂)⁻¹ * (A₂ᴴ * A₂)) * A₂⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * A₂⁻¹ := by rw [Matrix.nonsing_inv_mul _ (Ne.isUnit hG_det_ne)]
        _ = A₂⁻¹ := Matrix.one_mul _
    rw [hinv_eq, Matrix.mul_nonsing_inv A₂ (Ne.isUnit hA2_det_ne)]
  have hne : A₂ᴴ * ompResidualUpdate R A₂ (ompResidualUpdate R A₁ R) ≠ 0 := by
    have hupd : ompResidualUpdate R A₂ (ompResidualUpdate R A₁ R) =
        Matrix.of ![![(2 : ℂ)⁻¹], ![(2 : ℂ)⁻¹]] := by
      rw [ompResidualUpdate_def, ← Matrix.mul_assoc, hproj2, Matrix.one_mul, hR1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [R]; norm_num
    rw [hupd]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ (M 0 0).re) h0
    simp [A₂, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact hr_ne (by linarith)
  exact ⟨R, A₁, A₂, hCM1, hCM2, ompResidual_orth_of_eq_R R A₁,
    ompResidual_orth_of_eq_R R A₂, hne⟩

/-! ### 6. Cross-module bridge connecting `seFD` (Section III-B) and Eq. (31) (Section IV-B) -/

/-- Quadratic-form trace upper bound on full-digital spectral efficiency:
for `0 < N_S ≤ min NBar N` and `0 < σSq`, `seFD σSq hNS σ` is bounded above by
`N_S log₂(1 + (σSq * N_S²)⁻¹ (vᴴ Q v).re)` where `Q = risQuadraticMatrix H_RU H_BR` and
`v = risPhaseVector ψ`. -/
theorem seFD_le_risQuadForm_bound {NBar M N N_S : ℕ} (hNS : N_S ≤ min NBar N)
    (hNS_pos : 0 < N_S) {σSq : ℝ} (hσ : 0 < σSq)
    (H_RU : Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ) (ψ : Fin M → ℝ)
    {U : Matrix.unitaryGroup (Fin NBar) ℂ} {σ : Fin (min NBar N) → ℝ}
    {V : Matrix.unitaryGroup (Fin N) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR) U σ V) :
    seFD σSq hNS σ ≤
      (N_S : ℝ) * Real.logb 2 (1 + (σSq * (N_S : ℝ) ^ 2)⁻¹ *
        (star (risPhaseVector ψ) ⬝ᵥ risQuadraticMatrix H_RU H_BR *ᵥ risPhaseVector ψ).re) := by
  rw [seFD_def, ← re_trace_cascaded_eq_quadForm]
  exact logb_det_fd_le_cascaded_trace_bound hNS hNS_pos hσ hSVD

end Papers.arxiv_2603_12619
