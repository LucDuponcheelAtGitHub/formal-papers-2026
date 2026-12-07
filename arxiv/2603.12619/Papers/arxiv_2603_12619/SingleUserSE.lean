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

public import PaperLib.Analysis.Matrix.HermitianLogDetExt
public import PaperLib.Analysis.Matrix.SubspaceLogDet
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Papers.arxiv_2603_12619.SystemModel

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Single-User SPIM Spectral Efficiency, Repaired Single-Pattern and FD Bounds, and Joint Design

Formalization of Section III (*SE Analysis & Problem Formulation*), Appendix A (Proof of Lemma 1),
and Appendix B (Proof of Theorem 2) of Ahmet M. Elbir, Abdulkadir Celik,
Asmaa Abdallah, and Ahmed M. Eltawil, *"Boosting Spectral Efficiency via Spatial Path Index
Modulation in RIS-Aided mMIMO"* (`arXiv:2603.12619v1`).

## Main declarations

- **SPIM spectral efficiency formulas and exact algebraic identities**:
  `Papers.arxiv_2603_12619.seAPM`, `Papers.arxiv_2603_12619.seSPIMLowerBound`,
  `Papers.arxiv_2603_12619.seSPIM`, `Papers.arxiv_2603_12619.seAPM_eq_add_logb_det`,
  `Papers.arxiv_2603_12619.sum_logb_sum_div_eq`,
  `Papers.arxiv_2603_12619.seSPIM_eq_seAPM_add_lowerBound_add_bias`,
  `Papers.arxiv_2603_12619.seSPIM_eq_normalized`.
- **Conventional mmWave MIMO SE and repaired single-pattern reduction**:
  `Papers.arxiv_2603_12619.seMIMORepaired`, `Papers.arxiv_2603_12619.seMIMOAsWritten`,
  `Papers.arxiv_2603_12619.seSPIM_one_eq_seMIMORepaired`,
  `Papers.arxiv_2603_12619.seMIMORepaired_eq_asWritten_iff`.
- **Fully digital beamforming and singular-subspace sketch bounds**:
  `Papers.arxiv_2603_12619.seFD`, `Papers.arxiv_2603_12619.seFD_eq_sum_logb`,
  `Papers.arxiv_2603_12619.det_two_one_add_ge_det_one_add`,
  `Papers.arxiv_2603_12619.seFD_le_logb_det_two_one_add`,
  `Papers.arxiv_2603_12619.seSPIM_sub_seFD_ge_of_det_gain`,
  `Papers.arxiv_2603_12619.seSPIM_sub_seFD_ge_of_subspace_sketch`,
  `Papers.arxiv_2603_12619.seSPIM_sub_seFD_ge_uniform`,
  `Papers.arxiv_2603_12619.seSPIM_sub_seFD_ge_zero`.
- **Single-user joint optimization problem and non-vacuity witnesses**:
  `Papers.arxiv_2603_12619.Opt1Feasible`, `Papers.arxiv_2603_12619.opt1Objective`,
  `Papers.arxiv_2603_12619.opt1Feasible_witness`,
  `Papers.arxiv_2603_12619.repairedTheorem1_nonvacuity_witness`,
  `Papers.arxiv_2603_12619.seSPIM_gt_seFD_witness`.

## Source correspondence

Corresponds to `p141_SPIM_IRS_v3_TWC_revision.tex`
(`arXiv:2603.12619v1`):
- Section III-A, Eq. (6), Eq. (8), Eq. (13): `seAPM`, `seSPIMLowerBound`, `seSPIM`.
- Section III-A, Eq. (9)–(12) (L360–380) and Appendix B Eq. (50):
  `seAPM_eq_add_logb_det`, `sum_logb_sum_div_eq`,
  `seSPIM_eq_seAPM_add_lowerBound_add_bias`, `seSPIM_eq_normalized`.
- Section III-B, Eq. (14), Lemma 1 (L393–396), and Appendix A Eq. (47):
  `seMIMORepaired`, `seMIMOAsWritten`,
  `seSPIM_one_eq_seMIMORepaired`, `seMIMORepaired_eq_asWritten_iff`.
- Section III-B, Eq. (15), Theorem 2 (Eq. (16), L414–421), and Appendix B Eq. (48)–(57):
  `seFD`, `seFD_eq_sum_logb`, `det_two_one_add_ge_det_one_add`, `seFD_le_logb_det_two_one_add`,
  `seSPIM_sub_seFD_ge_of_det_gain`, `seSPIM_sub_seFD_ge_of_subspace_sketch`,
  `seSPIM_sub_seFD_ge_uniform`, `seSPIM_sub_seFD_ge_zero`.
- Section III-C, Eq. (17a)–(17b) (L430–436): `Opt1Feasible`, `opt1Objective`,
  `opt1Feasible_witness`, `repairedTheorem1_nonvacuity_witness`, `seSPIM_gt_seFD_witness`.

## Formalization Notes

- **Eq. (11) (L368–371) and Eq. (12) (L373–376)**: the second term on the RHS retains
  `|\mathbf{M}_i|` in the numerator instead of `1` after factoring out `log₂ |\mathbf{M}_i|`.
  Formalized with the corrected unit numerator in `sum_logb_sum_div_eq`.
- **Eq. (14) (L390), Lemma 1 (L393–396), and Eq. (47) (L1024)**: pulling `σ_n²` out of the
  `N̄ × N̄` determinant omits the dimension exponent `N̄`, giving `log₂(σ_n⁻² |M₁|)` rather than
  `log₂(σ_n^{-2 N̄} |M₁|)`. Formalized via `seMIMORepaired` with exact equivalence
  characterization `seMIMORepaired_eq_asWritten_iff`.
- **Theorem 2 (Eq. (16), L414–421) and Appendix B Eq. (48)–(55) (L1045–1119)**: the scalar
  Frobenius substitution in Eq. (48) (L1049) and omitted `2^{N̄ - 1}` / `2^{N_S - 1}` determinant
  scaling factors in Eq. (51) (L1065), Eq. (54) (L1081–1082), and L1106 (inside Eq. (55)) yield
  an unsound lower bound. Replaced by the determinant-gain bound `seSPIM_sub_seFD_ge_of_det_gain`
  (allowing strictly positive `seSPIM - seFD` when off-diagonal pattern averages excite
  additional singular modes, witnessed by `seSPIM_gt_seFD_witness`) and the subspace-sketch
  lower bounds `seSPIM_sub_seFD_ge_of_subspace_sketch`, `seSPIM_sub_seFD_ge_uniform`, and
  `seSPIM_sub_seFD_ge_zero` via `Matrix.re_det_one_add_posSemidef_subspace_sketch`.
- **Eq. (56)–(57) (L1121–1131)**: `|2 I_{N_S} + D| ≥ 1 + |I_{N_S} + D|` holds for `N_S ≥ 1`
  (and fails at `N_S = 0`); formalized with explicit `1 ≤ N_S` in `det_two_one_add_ge_det_one_add`.
-/

public section

namespace Papers.arxiv_2603_12619

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius

private lemma posSemidef_real_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  rw [← Complex.coe_algebraMap, algebraMap_smul]; exact hA.smul hc

private lemma re_det_real_smul {NBar : ℕ} (r : ℝ) (A : Matrix (Fin NBar) (Fin NBar) ℂ) :
    ((r : ℂ) • A).det.re = r ^ NBar * A.det.re := by
  rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma re_det_add_diagonal {N_S : ℕ} (a : ℝ) (z : Fin N_S → ℝ) :
    ((a : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ) +
        Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re = ∏ k : Fin N_S, (a + z k) := by
  have hmat : (a : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ) +
      Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ)) =
      Matrix.diagonal (fun k : Fin N_S ↦ ((a + z k : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmat, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]

/-! ### 1. SPIM spectral efficiency expressions and exact algebraic derivation -/

/-- Conventional amplitude-phase modulation spectral efficiency
`I(y_i; x_i | F_i) = (1 / S) ∑_i log₂ |M_i / σ_n²|` with noise variance `σSq = σ_n²`. -/
@[expose]
noncomputable def seAPM {NBar S : ℕ} (σSq : ℝ)
    (M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ) : ℝ :=
  (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 ((σSq⁻¹ : ℂ) • M i).det.re

/-- Definitional expansion of `seAPM`. -/
theorem seAPM_def {NBar S : ℕ} (σSq : ℝ) (M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ) :
    seAPM σSq M = (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 ((σSq⁻¹ : ℂ) • M i).det.re :=
  rfl

/-- Lower bound `I_LB(y_i; F_i)` on the spatial-index mutual information:
`log₂ S - N̄ log₂ e - (1 / S) ∑_i log₂ (∑_j |M_i| / |M_i + M_j|)`. -/
@[expose]
noncomputable def seSPIMLowerBound {NBar S : ℕ}
    (M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ) : ℝ :=
  Real.logb 2 S - (NBar : ℝ) * Real.logb 2 (Real.exp 1) -
    (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (M i).det.re / (M i + M j).det.re)

/-- Definitional expansion of `seSPIMLowerBound`. -/
theorem seSPIMLowerBound_def {NBar S : ℕ} (M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ) :
    seSPIMLowerBound M =
      Real.logb 2 S - (NBar : ℝ) * Real.logb 2 (Real.exp 1) -
        (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (M i).det.re / (M i + M j).det.re) :=
  rfl

/-- Closed-form SPIM spectral efficiency expression
`log₂(S / (2 σ_n²)^{N̄}) - (1 / S) ∑_i log₂(∑_j |M_i + M_j|⁻¹)`, where `σSq = σ_n²`. -/
@[expose]
noncomputable def seSPIM (S NBar : ℕ) (σSq : ℝ)
    (M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ) : ℝ :=
  Real.logb 2 ((S : ℝ) / (2 * σSq) ^ NBar) -
    (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, ((M i + M j).det.re)⁻¹)

/-- Definitional expansion of `seSPIM`. -/
theorem seSPIM_def (S NBar : ℕ) (σSq : ℝ) (M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ) :
    seSPIM S NBar σSq M =
      Real.logb 2 ((S : ℝ) / (2 * σSq) ^ NBar) -
        (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, ((M i + M j).det.re)⁻¹) :=
  rfl

/-- Determinant scaling decomposition of `seAPM`:
`seAPM σSq M = log₂((σSq ^ NBar)⁻¹) + (1 / S) ∑_i log₂ |M_i|`. -/
theorem seAPM_eq_add_logb_det {NBar S : ℕ} (hS : 0 < S) {σSq : ℝ} (hσ : 0 < σSq)
    {M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ} (hM : ∀ i, 0 < (M i).det.re) :
    seAPM σSq M =
      Real.logb 2 ((σSq ^ NBar)⁻¹) +
        (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (M i).det.re := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hpow_pos : 0 < (σSq ^ NBar)⁻¹ := inv_pos.mpr (pow_pos hσ NBar)
  have hterm : ∀ i : Fin S, Real.logb 2 ((σSq⁻¹ : ℂ) • M i).det.re =
      Real.logb 2 ((σSq ^ NBar)⁻¹) + Real.logb 2 (M i).det.re := fun i ↦ by
    have hdet : ((σSq⁻¹ : ℂ) • M i).det.re = (σSq ^ NBar)⁻¹ * (M i).det.re := by
      simpa [Complex.ofReal_inv, inv_pow] using re_det_real_smul σSq⁻¹ (M i)
    rw [hdet, Real.logb_mul hpow_pos.ne' (hM i).ne']
  rw [seAPM_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul]

/-- Logarithm factorization identity: factoring `(M i).det.re` out of the inner sum gives
`(1 / S) ∑_i log₂(∑_j |M_i| / |M_i + M_j|) = (1 / S) ∑_i log₂ |M_i| +`
`(1 / S) ∑_i log₂(∑_j |M_i + M_j|⁻¹)`. -/
theorem sum_logb_sum_div_eq {NBar S : ℕ} (hS : 0 < S)
    {M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ}
    (hM : ∀ i, 0 < (M i).det.re) (hMadd : ∀ i j, 0 < (M i + M j).det.re) :
    (S : ℝ)⁻¹ * ∑ i : Fin S,
        Real.logb 2 (∑ j : Fin S, (M i).det.re / (M i + M j).det.re) =
      (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (M i).det.re +
        (S : ℝ)⁻¹ * ∑ i : Fin S,
          Real.logb 2 (∑ j : Fin S, ((M i + M j).det.re)⁻¹) := by
  have hne : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  have hterm : ∀ i : Fin S, Real.logb 2 (∑ j : Fin S, (M i).det.re / (M i + M j).det.re) =
      Real.logb 2 (M i).det.re + Real.logb 2 (∑ j : Fin S, ((M i + M j).det.re)⁻¹) := fun i ↦ by
    have hfac : (∑ j : Fin S, (M i).det.re / (M i + M j).det.re) =
        (M i).det.re * ∑ j : Fin S, ((M i + M j).det.re)⁻¹ := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    have hsum_pos : 0 < ∑ j : Fin S, ((M i + M j).det.re)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hMadd i j)) Finset.univ_nonempty
    rw [hfac, Real.logb_mul (hM i).ne' hsum_pos.ne']
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]

/-- Exact bias-decomposition identity relating `seSPIM` to `seAPM + seSPIMLowerBound` plus the
asymptotic compensation term `N̄ * (log₂ e - 1)`. -/
theorem seSPIM_eq_seAPM_add_lowerBound_add_bias {S NBar : ℕ} (hS : 0 < S) {σSq : ℝ}
    (hσ : 0 < σSq) {M : Fin S → Matrix (Fin NBar) (Fin NBar) ℂ} (hM : ∀ i, (M i).PosDef) :
    seSPIM S NBar σSq M =
      seAPM σSq M + seSPIMLowerBound M +
        (NBar : ℝ) * (Real.logb 2 (Real.exp 1) - 1) := by
  have hM_pos : ∀ i, 0 < (M i).det.re := fun i ↦ Matrix.re_det_pos_of_posDef (hM i)
  have hMadd_pos : ∀ i j, 0 < (M i + M j).det.re := fun i j ↦
    Matrix.re_det_pos_of_posDef ((hM i).add (hM j))
  have hlog_head : Real.logb 2 ((S : ℝ) / (2 * σSq) ^ NBar) =
      Real.logb 2 S + Real.logb 2 ((σSq ^ NBar)⁻¹) - (NBar : ℝ) := by
    rw [mul_pow, Real.logb_div (Nat.cast_pos.mpr hS).ne'
      (mul_pos (by positivity : (0 : ℝ) < 2 ^ NBar) (pow_pos hσ NBar)).ne',
      Real.logb_mul (by positivity : (0 : ℝ) < 2 ^ NBar).ne' (pow_pos hσ NBar).ne',
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_inv]
    ring
  rw [seSPIM_def, seSPIMLowerBound_def, seAPM_eq_add_logb_det hS hσ hM_pos,
    sum_logb_sum_div_eq hS hM_pos hMadd_pos, hlog_head]
  ring

/-- Normalized received-covariance form of `seSPIM` when `M i = receivedCov σSq H (F i)`:
factoring `(2 σSq)^{N̄}` out of `(M_i + M_j).det.re` cancels `(2 σSq)^{-N̄}` in the leading
logarithm and yields `log₂ S - (1 / S) ∑_i log₂(∑_j |I + (σSq N_S)⁻¹ H X_{ij} Hᴴ|⁻¹)` with
`X_{ij} = (1/2) (F_i F_iᴴ + F_j F_jᴴ)`. -/
theorem seSPIM_eq_normalized {S NBar N N_S : ℕ} (hS : 0 < S) {σSq : ℝ} (hσ : 0 < σSq)
    (H : Matrix (Fin NBar) (Fin N) ℂ) (F : Fin S → Matrix (Fin N) (Fin N_S) ℂ) :
    seSPIM S NBar σSq (fun i ↦ receivedCov σSq H (F i)) =
      Real.logb 2 S -
        (S : ℝ)⁻¹ * ∑ i : Fin S,
          Real.logb 2 (∑ j : Fin S,
            ((1 + (((σSq * N_S)⁻¹ : ℝ) : ℂ) •
              (H * (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) * Hᴴ)).det.re)⁻¹) := by
  have hne : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  let X : Fin S → Fin S → Matrix (Fin N) (Fin N) ℂ := fun i j ↦
    ((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)
  let c : ℝ := (σSq * N_S)⁻¹
  let D : Fin S → Fin S → ℝ := fun i j ↦ (1 + (c : ℂ) • (H * X i j * Hᴴ)).det.re
  let K : ℝ := (2 * σSq) ^ NBar
  have hK_pos : 0 < K := pow_pos (by positivity) NBar
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hS_ne : (S : ℝ) ≠ 0 := hS_pos.ne'
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (le_of_lt hσ) (Nat.cast_nonneg N_S))
  have hD_pos : ∀ i j, 0 < D i j := fun i j ↦ by
    have hX_psd : (X i j).PosSemidef := posSemidef_real_smul (by norm_num)
      ((Matrix.posSemidef_self_mul_conjTranspose (F i)).add
        (Matrix.posSemidef_self_mul_conjTranspose (F j)))
    exact Matrix.re_det_pos_of_posDef (Matrix.PosDef.one.add_posSemidef
      (posSemidef_real_smul hc_nn (hX_psd.mul_mul_conjTranspose_same H)))
  have hMadd_eq : ∀ i j,
      (receivedCov σSq H (F i) + receivedCov σSq H (F j)).det.re = K * D i j := by
    intro i j
    have hsum_mat : receivedCov σSq H (F i) + receivedCov σSq H (F j) =
        ((2 * σSq : ℝ) : ℂ) • (1 : Matrix (Fin NBar) (Fin NBar) ℂ) +
          (((2 * (N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * X i j * Hᴴ)) := by
      have h1 : (σSq : ℂ) • (1 : Matrix (Fin NBar) (Fin NBar) ℂ) + (σSq : ℂ) • 1 =
          ((2 * σSq : ℝ) : ℂ) • 1 := by push_cast; rw [← add_smul, two_mul]
      have h2 : (((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * F i * (F i)ᴴ * Hᴴ) +
          (((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * F j * (F j)ᴴ * Hᴴ) =
          ((2 * (N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * X i j * Hᴴ) := by
        have hhalf : ((2 * (N_S : ℝ)⁻¹ : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) =
            (((N_S : ℝ)⁻¹ : ℝ) : ℂ) := by
          push_cast; rw [mul_right_comm, mul_inv_cancel₀ two_ne_zero, one_mul]
        dsimp only [X]
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hhalf, Matrix.mul_add, Matrix.add_mul,
          smul_add]
        simp only [Matrix.mul_assoc]
      calc receivedCov σSq H (F i) + receivedCov σSq H (F j)
          = ((σSq : ℂ) • 1 + (σSq : ℂ) • 1) +
              ((((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * F i * (F i)ᴴ * Hᴴ) +
               (((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * F j * (F j)ᴴ * Hᴴ)) := by
            simp only [receivedCov_def]; abel
        _ = ((2 * σSq : ℝ) : ℂ) • 1 + ((2 * (N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * X i j * Hᴴ) := by
            rw [h1, h2]
    have hsmul : (((2 * σSq)⁻¹ : ℝ) : ℂ) •
        (((2 * (N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * X i j * Hᴴ)) =
        (c : ℂ) • (H * X i j * Hᴴ) := by
      rw [smul_smul]; congr 1; dsimp [c]; push_cast; field_simp
    have hre := Matrix.re_det_real_smul_add (𝕜 := ℂ) (m := Fin NBar)
      (by positivity : 2 * σSq ≠ 0) (((2 * (N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * X i j * Hᴴ))
    simp only [RCLike.re_eq_complex_re, RCLike.ofReal_eq_complex_ofReal, Fintype.card_fin] at hre
    rw [hsum_mat, hre, ← Complex.ofReal_inv, hsmul]
  have hlog_sum : ∀ i : Fin S,
      Real.logb 2 (∑ j : Fin S,
        ((receivedCov σSq H (F i) + receivedCov σSq H (F j)).det.re)⁻¹) =
        - Real.logb 2 K + Real.logb 2 (∑ j : Fin S, (D i j)⁻¹) := fun i ↦ by
    have hsum_eq : (∑ j : Fin S,
        ((receivedCov σSq H (F i) + receivedCov σSq H (F j)).det.re)⁻¹) =
        K⁻¹ * ∑ j : Fin S, (D i j)⁻¹ := by
      simp_rw [hMadd_eq, mul_inv, ← Finset.mul_sum]
    have hD_sum_pos : 0 < ∑ j : Fin S, (D i j)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hD_pos i j)) Finset.univ_nonempty
    rw [hsum_eq, Real.logb_mul (inv_pos.mpr hK_pos).ne' hD_sum_pos.ne', Real.logb_inv]
  rw [seSPIM_def, Real.logb_div hS_pos.ne' hK_pos.ne']
  simp_rw [hlog_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hcancel : (S : ℝ)⁻¹ * ((S : ℝ) * -Real.logb 2 K + ∑ i : Fin S,
      Real.logb 2 (∑ j : Fin S, (D i j)⁻¹)) =
      -Real.logb 2 K + (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (D i j)⁻¹) := by
    field_simp [hS_ne]
  rw [hcancel]
  change Real.logb 2 S - Real.logb 2 K - (-Real.logb 2 K +
      (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (D i j)⁻¹)) =
    Real.logb 2 S - (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (D i j)⁻¹)
  ring

/-! ### 2. Conventional mmWave MIMO SE and single-pattern reduction -/

/-- Conventional single-pattern mmWave MIMO spectral efficiency
`log₂ |σ_n⁻² M₁| = log₂(σ_n^{-2 N̄} |M₁|)`. -/
@[expose]
noncomputable def seMIMORepaired {NBar : ℕ} (σSq : ℝ)
    (M₁ : Matrix (Fin NBar) (Fin NBar) ℂ) : ℝ :=
  Real.logb 2 ((σSq⁻¹ : ℂ) • M₁).det.re

/-- Definitional expansion of `seMIMORepaired`. -/
theorem seMIMORepaired_def {NBar : ℕ} (σSq : ℝ) (M₁ : Matrix (Fin NBar) (Fin NBar) ℂ) :
    seMIMORepaired σSq M₁ = Real.logb 2 ((σSq⁻¹ : ℂ) • M₁).det.re :=
  rfl

/-- Unexponentiated single-pattern expression `log₂(σ_n⁻² |M₁|)` omitting the matrix dimension
exponent `N̄` on `σ_n⁻²`. -/
@[expose]
noncomputable def seMIMOAsWritten {NBar : ℕ} (σSq : ℝ)
    (M₁ : Matrix (Fin NBar) (Fin NBar) ℂ) : ℝ :=
  Real.logb 2 (σSq⁻¹ * M₁.det.re)

/-- Definitional expansion of `seMIMOAsWritten`. -/
theorem seMIMOAsWritten_def {NBar : ℕ} (σSq : ℝ) (M₁ : Matrix (Fin NBar) (Fin NBar) ℂ) :
    seMIMOAsWritten σSq M₁ = Real.logb 2 (σSq⁻¹ * M₁.det.re) :=
  rfl

/-- Single-pattern reduction: when `S = 1`, `seSPIM 1 NBar σSq M` equals
`seMIMORepaired σSq (M 0)`. -/
theorem seSPIM_one_eq_seMIMORepaired {NBar : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {M : Fin 1 → Matrix (Fin NBar) (Fin NBar) ℂ} (hM : 0 < (M 0).det.re) :
    seSPIM 1 NBar σSq M = seMIMORepaired σSq (M 0) := by
  have h2_pos : (0 : ℝ) < 2 ^ NBar := by positivity
  have hσ_pow_pos : 0 < σSq ^ NBar := pow_pos hσ NBar
  have hM0_double : (M 0 + M 0).det.re = 2 ^ NBar * (M 0).det.re := by
    have h2M : M 0 + M 0 = ((2 : ℝ) : ℂ) • M 0 := by rw [← two_smul ℂ (M 0)]; norm_num
    rw [h2M, re_det_real_smul]
  have hM_rep : ((σSq⁻¹ : ℂ) • M 0).det.re = (σSq ^ NBar)⁻¹ * (M 0).det.re := by
    simpa [Complex.ofReal_inv, inv_pow] using re_det_real_smul σSq⁻¹ (M 0)
  rw [seSPIM_def, seMIMORepaired_def, hM_rep]
  simp only [Nat.cast_one, one_div, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hM0_double, Real.logb_inv]
  rw [mul_pow, Real.logb_mul h2_pos.ne' hσ_pow_pos.ne', Real.logb_mul h2_pos.ne' hM.ne',
    Real.logb_mul (inv_pos.mpr hσ_pow_pos).ne' hM.ne', Real.logb_inv]
  ring

/-- Exact agreement characterization between `seMIMORepaired` and `seMIMOAsWritten`: for `0 < σSq`
and `0 < M₁.det.re`, the two expressions agree if and only if `NBar = 1 ∨ σSq = 1`. -/
theorem seMIMORepaired_eq_asWritten_iff {NBar : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {M₁ : Matrix (Fin NBar) (Fin NBar) ℂ} (hM : 0 < M₁.det.re) :
    seMIMORepaired σSq M₁ = seMIMOAsWritten σSq M₁ ↔ NBar = 1 ∨ σSq = 1 := by
  have hrep : ((σSq⁻¹ : ℂ) • M₁).det.re = σSq⁻¹ ^ NBar * M₁.det.re := by
    simpa [Complex.ofReal_inv] using re_det_real_smul σSq⁻¹ M₁
  rw [seMIMORepaired_def, seMIMOAsWritten_def, hrep]
  have hinv_pos : 0 < σSq⁻¹ := inv_pos.mpr hσ
  constructor
  · intro heq
    have hmul : σSq⁻¹ ^ NBar * M₁.det.re = σSq⁻¹ * M₁.det.re := Real.logb_injOn_pos one_lt_two
      (mul_pos (pow_pos hinv_pos NBar) hM) (mul_pos hinv_pos hM) heq
    have hpow : σSq⁻¹ ^ NBar = σSq⁻¹ := mul_right_cancel₀ hM.ne' hmul
    by_cases hσ1 : σSq = 1
    · exact Or.inr hσ1
    · left
      have hlog_ne : Real.log σSq⁻¹ ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one hinv_pos (fun h ↦ hσ1 (inv_eq_one.mp h))
      have hlog := congrArg Real.log hpow
      rw [Real.log_pow] at hlog
      have hnat_real : (NBar : ℝ) = ((1 : ℕ) : ℝ) := by
        simpa using mul_right_cancel₀ hlog_ne (hlog.trans (one_mul _).symm)
      exact Nat.cast_injective hnat_real
  · rintro (rfl | rfl) <;> simp

/-! ### 3. Fully digital beamforming and singular-subspace sketch bounds -/

/-- Spectral efficiency of fully digital (FD) beamforming along the top `N_S` singular modes
of `H`: `log₂ |I_{N_S} + (σSq * N_S)⁻¹ Σ₁²|`. -/
@[expose]
noncomputable def seFD (σSq : ℝ) {NBar N N_S : ℕ} (hNS : N_S ≤ min NBar N)
    (σ : Fin (min NBar N) → ℝ) : ℝ :=
  Real.logb 2 (1 + Matrix.diagonal (fun k : Fin N_S ↦
    (((σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re

/-- Definitional expansion of `seFD`. -/
theorem seFD_def (σSq : ℝ) {NBar N N_S : ℕ} (hNS : N_S ≤ min NBar N)
    (σ : Fin (min NBar N) → ℝ) :
    seFD σSq hNS σ =
      Real.logb 2 (1 + Matrix.diagonal (fun k : Fin N_S ↦
        (((σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re :=
  rfl

/-- Sum-of-logarithms expansion of `seFD` for `0 ≤ σSq`:
`seFD σSq hNS σ = ∑ k : Fin N_S, log₂(1 + (σSq * N_S)⁻¹ * σ_k²)`. -/
theorem seFD_eq_sum_logb {NBar N N_S : ℕ} (hNS : N_S ≤ min NBar N) {σSq : ℝ}
    (hσ : 0 ≤ σSq) (σ : Fin (min NBar N) → ℝ) :
    seFD σSq hNS σ =
      ∑ k : Fin N_S, Real.logb 2 (1 + (σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2) := by
  let z : Fin N_S → ℝ := fun k ↦ (σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2
  have hdet : (1 + Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re =
      ∏ k : Fin N_S, (1 + z k) := by
    simpa only [Complex.ofReal_one, one_smul] using re_det_add_diagonal 1 z
  have hpos : ∀ k : Fin N_S, 1 + z k ≠ 0 := fun k ↦ by
    have hz : 0 ≤ z k := mul_nonneg (inv_nonneg.mpr (mul_nonneg hσ (Nat.cast_nonneg N_S)))
      (sq_nonneg _)
    linarith
  rw [seFD_def]
  change Real.logb 2 (1 + Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re =
    ∑ k : Fin N_S, Real.logb 2 (1 + z k)
  rw [hdet, Real.logb_prod Finset.univ _ fun k _ ↦ hpos k]

/-- Diagonal determinant inequality: for `1 ≤ N_S` and any nonnegative diagonal spectrum
`z : Fin N_S → ℝ`, `1 + |I_{N_S} + diag(z)| ≤ |2 I_{N_S} + diag(z)|`. -/
theorem det_two_one_add_ge_det_one_add {N_S : ℕ} (hNS : 1 ≤ N_S) {z : Fin N_S → ℝ}
    (hz : ∀ k, 0 ≤ z k) :
    1 + (1 + Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re ≤
      ((2 : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ) +
        Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re := by
  have hne : Nonempty (Fin N_S) := Fin.pos_iff_nonempty.mp hNS
  have h1 : (1 + Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re =
      ∏ k : Fin N_S, (1 + z k) := by
    simpa only [Complex.ofReal_one, one_smul] using re_det_add_diagonal 1 z
  have h2 : ((2 : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ) +
      Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re = ∏ k : Fin N_S, (2 + z k) := by
    simpa using re_det_add_diagonal 2 z
  rw [h1, h2]
  have hprod : ∀ s : Finset (Fin N_S), s.Nonempty →
      1 + ∏ k ∈ s, (1 + z k) ≤ ∏ k ∈ s, (2 + z k) := by
    intro s hs
    induction s using Finset.induction with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      rcases s'.eq_empty_or_nonempty with rfl | hs'
      · simp; linarith
      · have ih' := ih hs'
        have hP1_nn : 0 ≤ ∏ k ∈ s', (1 + z k) :=
          Finset.prod_nonneg fun k _ ↦ by linarith [hz k]
        have hmul : (2 + z a) * (1 + ∏ k ∈ s', (1 + z k)) ≤
            (2 + z a) * ∏ k ∈ s', (2 + z k) :=
          mul_le_mul_of_nonneg_left ih' (by linarith [hz a])
        nlinarith [hz a, hP1_nn]
  exact hprod Finset.univ Finset.univ_nonempty

/-- Logarithmic determinant comparison: for any `0 ≤ σSq`,
`seFD σSq hNS σ ≤ log₂ |2 I_{N_S} + (σSq * N_S)⁻¹ Σ₁²|`. -/
theorem seFD_le_logb_det_two_one_add {NBar N N_S : ℕ} (hNS : N_S ≤ min NBar N)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (σ : Fin (min NBar N) → ℝ) :
    seFD σSq hNS σ ≤
      Real.logb 2
        (((2 : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ) +
          Matrix.diagonal (fun k : Fin N_S ↦
            (((σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re) := by
  by_cases hNS0 : N_S = 0
  · subst hNS0; simp [seFD_def]
  · let z : Fin N_S → ℝ := fun k ↦ (σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2
    have hz : ∀ k, 0 ≤ z k := fun k ↦
      mul_nonneg (inv_nonneg.mpr (mul_nonneg hσ (Nat.cast_nonneg N_S))) (sq_nonneg _)
    have hdet1_pos : 0 < (1 + Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re := by
      have h1 : (1 + Matrix.diagonal (fun k : Fin N_S ↦ (z k : ℂ))).det.re =
          ∏ k : Fin N_S, (1 + z k) := by
        simpa only [Complex.ofReal_one, one_smul] using re_det_add_diagonal 1 z
      rw [h1]
      exact Finset.prod_pos fun k _ ↦ by linarith [hz k]
    have hle := det_two_one_add_ge_det_one_add (Nat.pos_of_ne_zero hNS0) hz
    rw [seFD_def]
    exact Real.logb_le_logb_of_le one_lt_two hdet1_pos (by linarith)

/-- Pairwise determinant-gain lower bound on `seSPIM - seFD`: whenever each averaged pattern
determinant satisfies `|I_{N̄} + (σSq * N_S)⁻¹ H ((F_i F_iᴴ + F_j F_jᴴ)/2) Hᴴ| ≥ α i j * |I_{N_S}
+ (σSq * N_S)⁻¹ Σ₁²|` with `0 < α i j`,
`seSPIM - seFD ≥ log₂ S - (1 / S) ∑_i log₂(∑_j (α i j)⁻¹)`.
Unlike pure top-`N_S` subspace sketches (where `α i j ≤ 1`), off-diagonal pairs `(i, j)` exciting
additional singular modes can achieve `α i j > 1` and yield `0 < seSPIM - seFD`. -/
theorem seSPIM_sub_seFD_ge_of_det_gain {NBar N N_S S : ℕ} (hS : 0 < S)
    (hNS : N_S ≤ min NBar N) {σSq : ℝ} (hσ : 0 < σSq)
    (H : Matrix (Fin NBar) (Fin N) ℂ) (σ : Fin (min NBar N) → ℝ)
    (F : Fin S → Matrix (Fin N) (Fin N_S) ℂ)
    {α : Fin S → Fin S → ℝ} (hα : ∀ i j, 0 < α i j)
    (hDet : ∀ i j,
      α i j * (1 + Matrix.diagonal (fun k : Fin N_S ↦
        (((σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re ≤
      (1 + (((σSq * N_S)⁻¹ : ℝ) : ℂ) •
        (H * (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) * Hᴴ)).det.re) :
    Real.logb 2 S -
        (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (α i j)⁻¹) ≤
      seSPIM S NBar σSq (fun i ↦ receivedCov σSq H (F i)) - seFD σSq hNS σ := by
  have hne : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  let c : ℝ := (σSq * N_S)⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (le_of_lt hσ) (Nat.cast_nonneg N_S))
  let detFD : ℝ := (1 + Matrix.diagonal (fun k : Fin N_S ↦
    ((c * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re
  have hdetFD_pos : 0 < detFD := by
    have h1 : detFD = ∏ k : Fin N_S, (1 + c * σ (Fin.castLE hNS k) ^ 2) := by
      simpa only [detFD, Complex.ofReal_one, one_smul] using
        re_det_add_diagonal 1 (fun k : Fin N_S ↦ c * σ (Fin.castLE hNS k) ^ 2)
    rw [h1]
    exact Finset.prod_pos fun k _ ↦ by
      have hterm : 0 ≤ c * σ (Fin.castLE hNS k) ^ 2 :=
        mul_nonneg hc_nn (sq_nonneg (σ (Fin.castLE hNS k)))
      linarith
  have hseFD : seFD σSq hNS σ = Real.logb 2 detFD := rfl
  let X : Fin S → Fin S → Matrix (Fin N) (Fin N) ℂ := fun i j ↦
    ((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)
  let D : Fin S → Fin S → ℝ := fun i j ↦ (1 + (c : ℂ) • (H * X i j * Hᴴ)).det.re
  have hsum_le : ∀ i : Fin S, Real.logb 2 (∑ j : Fin S, (D i j)⁻¹) ≤
      - seFD σSq hNS σ + Real.logb 2 (∑ j : Fin S, (α i j)⁻¹) := fun i ↦ by
    have hD_pos : ∀ j, 0 < D i j := fun j ↦
      lt_of_lt_of_le (mul_pos (hα i j) hdetFD_pos) (hDet i j)
    have hsum_D_pos : 0 < ∑ j : Fin S, (D i j)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hD_pos j)) Finset.univ_nonempty
    have hsum_α_pos : 0 < ∑ j : Fin S, (α i j)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hα i j)) Finset.univ_nonempty
    have hsum_bnd : (∑ j : Fin S, (D i j)⁻¹) ≤ detFD⁻¹ * ∑ j : Fin S, (α i j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : (D i j)⁻¹ ≤ (α i j * detFD)⁻¹ :=
        inv_anti₀ (mul_pos (hα i j) hdetFD_pos) (hDet i j)
      simpa [mul_inv, mul_comm] using h1
    have hlog := Real.logb_le_logb_of_le one_lt_two hsum_D_pos hsum_bnd
    rw [Real.logb_mul (inv_pos.mpr hdetFD_pos).ne' hsum_α_pos.ne', Real.logb_inv, ← hseFD] at hlog
    exact hlog
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have havg_le : (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (D i j)⁻¹) ≤
      - seFD σSq hNS σ + (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (α i j)⁻¹) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hsum_le i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (S : ℝ)⁻¹)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul] at hmul
  have hnorm := seSPIM_eq_normalized hS hσ H F
  change seSPIM S NBar σSq (fun i ↦ receivedCov σSq H (F i)) =
    Real.logb 2 S - (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, (D i j)⁻¹) at hnorm
  linarith

/-- Pairwise singular-subspace sketch lower bound on `seSPIM - seFD`: given any full unitary SVD
`IsUnitaryFullSVD H U σ V` and pairwise subspace-sketch defect bounds `0 ≤ δ i j < 1` satisfying
`(V₁ᴴ * ((1/2) (F_i F_iᴴ + F_j F_jᴴ)) * V₁ - (1 - δ i j) I_{N_S}) ≽ 0` on the top `N_S` right
singular subspace `V₁ = Matrix.rightSingularSubmatrix V hNS`,
`seSPIM - seFD ≥ log₂ S - (1 / S) ∑_i log₂(∑_j ((1 - δ i j) ^ N_S)⁻¹)`. -/
theorem seSPIM_sub_seFD_ge_of_subspace_sketch {NBar N N_S S : ℕ} (hS : 0 < S)
    (hNS : N_S ≤ min NBar N) {σSq : ℝ} (hσ : 0 < σSq)
    {H : Matrix (Fin NBar) (Fin N) ℂ} {U : Matrix.unitaryGroup (Fin NBar) ℂ}
    {σ : Fin (min NBar N) → ℝ} {V : Matrix.unitaryGroup (Fin N) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD H U σ V)
    (F : Fin S → Matrix (Fin N) (Fin N_S) ℂ)
    {δ : Fin S → Fin S → ℝ} (hδ₀ : ∀ i j, 0 ≤ δ i j) (hδ₁ : ∀ i j, δ i j < 1)
    (hSketch : ∀ i j,
      ((Matrix.rightSingularSubmatrix V hNS)ᴴ *
          (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) *
          Matrix.rightSingularSubmatrix V hNS -
        ((1 - δ i j : ℝ) : ℂ) • 1).PosSemidef) :
    Real.logb 2 S -
        (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, ((1 - δ i j) ^ N_S)⁻¹) ≤
      seSPIM S NBar σSq (fun i ↦ receivedCov σSq H (F i)) - seFD σSq hNS σ := by
  let c : ℝ := (σSq * N_S)⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (le_of_lt hσ) (Nat.cast_nonneg N_S))
  let X : Fin S → Fin S → Matrix (Fin N) (Fin N) ℂ := fun i j ↦
    ((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)
  refine seSPIM_sub_seFD_ge_of_det_gain hS hNS hσ H σ F
    (α := fun i j ↦ (1 - δ i j) ^ N_S)
    (fun i j ↦ pow_pos (sub_pos.mpr (hδ₁ i j)) N_S)
    (fun i j ↦ ?_)
  have hX_psd : (X i j).PosSemidef := posSemidef_real_smul (by norm_num)
    ((Matrix.posSemidef_self_mul_conjTranspose (F i)).add
      (Matrix.posSemidef_self_mul_conjTranspose (F j)))
  simpa [X, c, RCLike.re_eq_complex_re] using
    Matrix.re_det_one_add_posSemidef_subspace_sketch (𝕜 := ℂ) hNS hSVD hX_psd
      (hδ₀ i j) (hδ₁ i j) hc_nn (hSketch i j)

/-- Uniform defect bound on `seSPIM - seFD`: when `0 ≤ δ i j ≤ δ₀ < 1` for all `i, j`,
`N_S * log₂(1 - δ₀) ≤ seSPIM - seFD`. -/
theorem seSPIM_sub_seFD_ge_uniform {NBar N N_S S : ℕ} (hS : 0 < S)
    (hNS : N_S ≤ min NBar N) {σSq : ℝ} (hσ : 0 < σSq)
    {H : Matrix (Fin NBar) (Fin N) ℂ} {U : Matrix.unitaryGroup (Fin NBar) ℂ}
    {σ : Fin (min NBar N) → ℝ} {V : Matrix.unitaryGroup (Fin N) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD H U σ V)
    (F : Fin S → Matrix (Fin N) (Fin N_S) ℂ)
    {δ : Fin S → Fin S → ℝ} {δ₀ : ℝ}
    (hδ₀ : ∀ i j, 0 ≤ δ i j) (hδle : ∀ i j, δ i j ≤ δ₀) (hδ₁ : δ₀ < 1)
    (hSketch : ∀ i j,
      ((Matrix.rightSingularSubmatrix V hNS)ᴴ *
          (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) *
          Matrix.rightSingularSubmatrix V hNS -
        ((1 - δ i j : ℝ) : ℂ) • 1).PosSemidef) :
    (N_S : ℝ) * Real.logb 2 (1 - δ₀) ≤
      seSPIM S NBar σSq (fun i ↦ receivedCov σSq H (F i)) - seFD σSq hNS σ := by
  have hne : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  have hδ_lt : ∀ i j, δ i j < 1 := fun i j ↦ (hδle i j).trans_lt hδ₁
  have hbase := seSPIM_sub_seFD_ge_of_subspace_sketch hS hNS hσ hSVD F hδ₀ hδ_lt hSketch
  have hα₀_pos : 0 < 1 - δ₀ := sub_pos.mpr hδ₁
  have hterm : ∀ i : Fin S, Real.logb 2 (∑ j : Fin S, ((1 - δ i j) ^ N_S)⁻¹) ≤
      Real.logb 2 S - (N_S : ℝ) * Real.logb 2 (1 - δ₀) := fun i ↦ by
    have hsum_pos : 0 < ∑ j : Fin S, ((1 - δ i j) ^ N_S)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (pow_pos (sub_pos.mpr (hδ_lt i j)) N_S))
        Finset.univ_nonempty
    have hsum_le : (∑ j : Fin S, ((1 - δ i j) ^ N_S)⁻¹) ≤ (S : ℝ) * ((1 - δ₀) ^ N_S)⁻¹ := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        inv_anti₀ (pow_pos hα₀_pos N_S) (pow_le_pow_left₀ hα₀_pos.le
          (sub_le_sub_left (hδle i j) 1) N_S)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    have hlog := Real.logb_le_logb_of_le one_lt_two hsum_pos hsum_le
    rw [Real.logb_mul (Nat.cast_pos.mpr hS).ne' (inv_pos.mpr (pow_pos hα₀_pos N_S)).ne',
      Real.logb_inv, Real.logb_pow] at hlog
    simpa [sub_eq_add_neg] using hlog
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have havg_le : (S : ℝ)⁻¹ * ∑ i : Fin S, Real.logb 2 (∑ j : Fin S, ((1 - δ i j) ^ N_S)⁻¹) ≤
      Real.logb 2 S - (N_S : ℝ) * Real.logb 2 (1 - δ₀) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (S : ℝ)⁻¹)
    rwa [← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul] at hmul
  linarith

/-- Zero-defect (`δ₀ = 0`) subspace-coverage bound: if every spatial pattern beamformer covers
the leading singular subspace with Gram matrix `V₁ᴴ F_i F_iᴴ V₁ ≽ I_{N_S}`, then
`0 ≤ seSPIM - seFD`. -/
theorem seSPIM_sub_seFD_ge_zero {NBar N N_S S : ℕ} (hS : 0 < S)
    (hNS : N_S ≤ min NBar N) {σSq : ℝ} (hσ : 0 < σSq)
    {H : Matrix (Fin NBar) (Fin N) ℂ} {U : Matrix.unitaryGroup (Fin NBar) ℂ}
    {σ : Fin (min NBar N) → ℝ} {V : Matrix.unitaryGroup (Fin N) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD H U σ V)
    (F : Fin S → Matrix (Fin N) (Fin N_S) ℂ)
    (hF : ∀ i,
      ((Matrix.rightSingularSubmatrix V hNS)ᴴ * (F i * (F i)ᴴ) *
          Matrix.rightSingularSubmatrix V hNS - 1).PosSemidef) :
    0 ≤ seSPIM S NBar σSq (fun i ↦ receivedCov σSq H (F i)) - seFD σSq hNS σ := by
  have hSketch : ∀ i j : Fin S,
      ((Matrix.rightSingularSubmatrix V hNS)ᴴ *
          (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) *
          Matrix.rightSingularSubmatrix V hNS -
        ((1 - (0 : ℝ) : ℝ) : ℂ) • 1).PosSemidef := fun i j ↦ by
    let V₁ := Matrix.rightSingularSubmatrix V hNS
    have heq : V₁ᴴ * (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) * V₁ -
        ((1 - (0 : ℝ) : ℝ) : ℂ) • 1 =
        ((2⁻¹ : ℝ) : ℂ) • ((V₁ᴴ * (F i * (F i)ᴴ) * V₁ - 1) +
          (V₁ᴴ * (F j * (F j)ᴴ) * V₁ - 1)) := by
      have hhalf : ((2⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 := by
        push_cast; exact inv_mul_cancel₀ two_ne_zero
      have h1 : (1 : Matrix (Fin N_S) (Fin N_S) ℂ) = ((2⁻¹ : ℝ) : ℂ) • (1 + 1) := by
        rw [← two_smul ℂ (1 : Matrix (Fin N_S) (Fin N_S) ℂ), smul_smul, hhalf, one_smul]
      rw [sub_zero, Complex.ofReal_one, one_smul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      nth_rw 1 [h1]; rw [← smul_sub]; congr 1; abel
    rw [heq]; exact posSemidef_real_smul (by norm_num) ((hF i).add (hF j))
  simpa using seSPIM_sub_seFD_ge_uniform hS hNS hσ hSVD F (δ := fun _ _ ↦ 0) (δ₀ := 0)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) zero_lt_one hSketch

/-! ### 4. Joint hybrid/RIS optimization problem and non-vacuity witnesses -/

/-- Feasible set for single-user joint hybrid beamforming and RIS phase optimization:
constant-modulus analog beamformers `A_i`, total hybrid transmit power `‖A_i B_i‖_F² = N_S`,
and unit-modulus RIS phase vector `ψ`. -/
@[expose]
def Opt1Feasible {N N_RF N_S M S : ℕ}
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ)
    (B : Fin S → Matrix (Fin N_RF) (Fin N_S) ℂ)
    (ψ : Fin M → ℂ) : Prop :=
  (∀ i : Fin S, HasConstantModulus (A i)) ∧
    (∀ i : Fin S, HasHybridPower (A i * B i)) ∧
    (∀ m : Fin M, ‖ψ m‖ = 1)

/-- Definitional expansion of `Opt1Feasible`. -/
theorem opt1Feasible_def {N N_RF N_S M S : ℕ}
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ)
    (B : Fin S → Matrix (Fin N_RF) (Fin N_S) ℂ)
    (ψ : Fin M → ℂ) :
    Opt1Feasible A B ψ ↔
      (∀ i : Fin S, HasConstantModulus (A i)) ∧
        (∀ i : Fin S, HasHybridPower (A i * B i)) ∧
        (∀ m : Fin M, ‖ψ m‖ = 1) :=
  Iff.rfl

/-- Characterization of `Opt1Feasible`. -/
@[grind =]
theorem opt1Feasible_iff {N N_RF N_S M S : ℕ}
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ)
    (B : Fin S → Matrix (Fin N_RF) (Fin N_S) ℂ)
    (ψ : Fin M → ℂ) :
    Opt1Feasible A B ψ ↔
      (∀ i : Fin S, HasConstantModulus (A i)) ∧
        (∀ i : Fin S, HasHybridPower (A i * B i)) ∧
        (∀ m : Fin M, ‖ψ m‖ = 1) :=
  Iff.rfl

/-- Joint hybrid/RIS spectral-efficiency objective `seSPIM` evaluated on the cascaded RIS channel
`H_RU * diag(ψ) * H_BR` and hybrid precoders `A_i * B_i`. -/
@[expose]
noncomputable def opt1Objective {NBar M N N_RF N_S S : ℕ} (σSq : ℝ)
    (H_RU : Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ)
    (B : Fin S → Matrix (Fin N_RF) (Fin N_S) ℂ)
    (ψ : Fin M → ℂ) : ℝ :=
  seSPIM S NBar σSq fun i ↦
    receivedCov σSq (cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR) (A i * B i)

/-- Definitional expansion of `opt1Objective`. -/
theorem opt1Objective_def {NBar M N N_RF N_S S : ℕ} (σSq : ℝ)
    (H_RU : Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (A : Fin S → Matrix (Fin N) (Fin N_RF) ℂ)
    (B : Fin S → Matrix (Fin N_RF) (Fin N_S) ℂ)
    (ψ : Fin M → ℂ) :
    opt1Objective σSq H_RU H_BR A B ψ =
      seSPIM S NBar σSq fun i ↦
        receivedCov σSq (cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR) (A i * B i) :=
  rfl

/-- Joint intended-domain non-vacuity witness (`S = 2, NBar = 2, M = 2, N = 2, N_RF = 1, N_S = 1,
σSq = 1`): exhibits `2 × 2` BS–RIS and RIS–UE channels `H_BR, H_RU`, nonreal unit-modulus RIS
phases `ψ` (`ψ 1 = I`), two distinct constant-modulus analog beamformers `A 0 ≠ A 1`, and baseband
precoders `B` jointly satisfying `Opt1Feasible A B ψ`, `IsUnitaryFullSVD`, the pairwise
subspace-sketch hypothesis of `seSPIM_sub_seFD_ge_of_subspace_sketch` (with `δ₀ = 1 / 2`), and
`3 < opt1Objective`. -/
theorem repairedTheorem1_nonvacuity_witness :
    ∃ (H_RU : Matrix (Fin 2) (Fin 2) ℂ) (H_BR : Matrix (Fin 2) (Fin 2) ℂ)
      (ψ : Fin 2 → ℂ) (U V : Matrix.unitaryGroup (Fin 2) ℂ)
      (σ : Fin (min 2 2) → ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ)
      (B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (δ : Fin 2 → Fin 2 → ℝ),
      Opt1Feasible A B ψ ∧ A 0 ≠ A 1 ∧ ψ 1 = Complex.I ∧
      risPhaseMatrixComplex ψ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      let H := cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR
      let F : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun i ↦ A i * B i
      Matrix.IsUnitaryFullSVD H U σ V ∧
      (∀ i j, 0 ≤ δ i j) ∧ (∀ i j, δ i j ≤ 1 / 2) ∧
      (∀ i j,
        ((Matrix.rightSingularSubmatrix V (by omega : 1 ≤ min 2 2))ᴴ *
            (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) *
            Matrix.rightSingularSubmatrix V (by omega : 1 ≤ min 2 2) -
          ((1 - δ i j : ℝ) : ℂ) • 1).PosSemidef) ∧
      (1 : ℝ) * Real.logb 2 (1 - 1 / 2) ≤
        seSPIM 2 2 1 (fun i ↦ receivedCov 1 H (F i)) -
          seFD 1 (by omega : 1 ≤ min 2 2) σ ∧
      3 < opt1Objective 1 H_RU H_BR A B ψ := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let H_RU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 1]
  let ψ : Fin 2 → ℂ := ![1, Complex.I]
  let H_BR : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -Complex.I]
  let σ : Fin (min 2 2) → ℝ := ![4, 1]
  let A₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (r : ℂ)
  let A₁ : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun n _ ↦ if n = 0 then (r : ℂ) else Complex.I * (r : ℂ)
  let A : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := ![A₀, A₁]
  let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let F : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun i ↦ A i * B i
  let δ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let hNS : 1 ≤ min 2 2 := by omega
  let V₁ := Matrix.rightSingularSubmatrix (1 : Matrix.unitaryGroup (Fin 2) ℂ) hNS
  have hCM : ∀ i : Fin 2, HasConstantModulus (A i) := fun i ↦ by
    rw [hasConstantModulus_iff]; intro n k
    fin_cases i <;> fin_cases n <;> fin_cases k <;> simp [A, A₀, A₁, r, Complex.norm_real]
  have hPow : ∀ i : Fin 2, HasHybridPower (A i * B i) := fun i ↦ by
    rw [hasHybridPower_iff, Matrix.mul_one]
    simpa using norm_sq_eq_card_cols_of_hasConstantModulus (by norm_num : 0 < 2) (hCM i)
  have hψ : ∀ m : Fin 2, ‖ψ m‖ = 1 := fun m ↦ by fin_cases m <;> simp [ψ]
  have hFeas : Opt1Feasible A B ψ := (opt1Feasible_iff A B ψ).mpr ⟨hCM, hPow, hψ⟩
  have hAne : A 0 ≠ A 1 := by
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ (M 1 0).im) h
    have hr_ne : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne'
    simp [A, A₀, A₁] at h10
    exact hr_ne h10.symm
  have hUnit : risPhaseMatrixComplex ψ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    risPhaseMatrixComplex_mem_unitaryGroup hψ
  have hH_eq : cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR = Matrix.diagonal ![4, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cascadedChannel_def, risPhaseMatrixComplex_def, H_RU, ψ, H_BR,
        Matrix.mul_diagonal, Complex.I_mul_I]
  have hSVD : Matrix.IsUnitaryFullSVD
      (cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR) 1 σ 1 := by
    rw [hH_eq]
    refine (Matrix.isUnitaryFullSVD_iff).mpr ⟨fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases i <;> simp [σ]
    · fin_cases a <;> fin_cases b <;> simp [σ] at hab ⊢
    · ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Matrix.rectDiagMatrix_apply]
  have hr_sq : (r : ℂ) * (r : ℂ) = (2⁻¹ : ℂ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← Complex.ofReal_mul, show r * r = 2⁻¹ by dsimp [r]; rw [← mul_inv, h2]]; norm_num
  have hSketch : ∀ i j,
      (V₁ᴴ * (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) * V₁ -
        ((1 - δ i j : ℝ) : ℂ) • 1).PosSemidef := fun i j ↦ by
    rw [show V₁ᴴ * (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) * V₁ -
        ((1 - δ i j : ℝ) : ℂ) • 1 = 0 by
      ext a b; fin_cases a; fin_cases b
      fin_cases i <;> fin_cases j <;>
        simp [V₁, F, A, B, A₀, A₁, δ, Matrix.rightSingularSubmatrix_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, hr_sq] <;> norm_num]
    exact Matrix.PosSemidef.zero
  have hδ₀ : ∀ i j, 0 ≤ δ i j := fun _ _ ↦ by dsimp [δ]; norm_num
  have hBound : (1 : ℝ) * Real.logb 2 (1 - 1 / 2) ≤
      seSPIM 2 2 1
        (fun i ↦ receivedCov 1 (cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR) (F i)) -
        seFD 1 hNS σ := by
    have hraw := seSPIM_sub_seFD_ge_uniform (by norm_num : 0 < 2) hNS zero_lt_one hSVD F
      (δ := δ) (δ₀ := 1 / 2) hδ₀ (fun _ _ ↦ le_rfl) (by norm_num : (1 / 2 : ℝ) < 1) hSketch
    simpa only [Nat.cast_one] using hraw
  have hFD_gt : 4 < seFD 1 hNS σ := by
    rw [seFD_eq_sum_logb hNS zero_le_one σ, Fin.sum_univ_one]
    simp only [Nat.cast_one, mul_one, inv_one, one_mul, Fin.castLE_zero, σ,
      Matrix.cons_val_zero]
    have h17 : (1 : ℝ) + 4 ^ 2 = 17 := by norm_num
    rw [h17]
    have hlt := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 2 ^ (4 : ℕ))
      (by norm_num : (2 : ℝ) ^ (4 : ℕ) < 17)
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat] at hlt
  have hlog_half : (1 : ℝ) * Real.logb 2 (1 - 1 / 2) = -1 := by
    rw [one_mul, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
      Real.logb_self_eq_one one_lt_two]
  have hObj_gt : 3 < opt1Objective 1 H_RU H_BR A B ψ := by
    rw [opt1Objective_def]
    change 3 < seSPIM 2 2 1
      (fun i ↦ receivedCov 1 (cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR) (F i))
    linarith
  exact ⟨H_RU, H_BR, ψ, 1, 1, σ, A, B, δ, hFeas, hAne, rfl, hUnit, hSVD,
    hδ₀, fun _ _ ↦ le_rfl, hSketch, hBound, hObj_gt⟩

/-- Multi-pattern `2 × 2` feasibility witness (`N = 2, N_RF = 1, N_S = 1, NBar = 2, M = 2, S = 2`):
exhibits two distinct constant-modulus spatial patterns `A 0 ≠ A 1` and nonreal unit-modulus RIS
phases satisfying `Opt1Feasible` with `0 < opt1Objective`. -/
theorem opt1Feasible_witness :
    ∃ (H_RU : Matrix (Fin 2) (Fin 2) ℂ) (H_BR : Matrix (Fin 2) (Fin 2) ℂ)
      (A : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ) (B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ)
      (ψ : Fin 2 → ℂ),
      Opt1Feasible A B ψ ∧ A 0 ≠ A 1 ∧
      risPhaseMatrixComplex ψ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      0 < opt1Objective 1 H_RU H_BR A B ψ := by
  obtain ⟨H_RU, H_BR, ψ, _, _, _, A, B, _, hFeas, hAne, _, hUnit, _, _, _, _, _, hObj⟩ :=
    repairedTheorem1_nonvacuity_witness
  exact ⟨H_RU, H_BR, A, B, ψ, hFeas, hAne, hUnit, by linarith⟩

/-- Strict SPIM-over-FD gain witness (`S = 2, NBar = 2, M = 2, N = 2, N_RF = 1, N_S = 1,
σSq = 1`): exhibits orthogonal constant-modulus DFT spatial patterns `A 0 ≠ A 1` over a rank-2
RIS-cascaded channel `H = 8 I₂` where `Opt1Feasible A B ψ` and `IsUnitaryFullSVD` hold,
`seSPIM_sub_seFD_ge_of_det_gain` yields a strictly positive lower bound (`1 - log₂(17/16) > 0`),
and `0 < seSPIM - seFD`. -/
theorem seSPIM_gt_seFD_witness :
    ∃ (H_RU : Matrix (Fin 2) (Fin 2) ℂ) (H_BR : Matrix (Fin 2) (Fin 2) ℂ)
      (ψ : Fin 2 → ℂ) (U V : Matrix.unitaryGroup (Fin 2) ℂ)
      (σ : Fin (min 2 2) → ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ)
      (B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ),
      Opt1Feasible A B ψ ∧ A 0 ≠ A 1 ∧ ψ 1 = Complex.I ∧
      risPhaseMatrixComplex ψ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      let H := cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR
      let F : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun i ↦ A i * B i
      Matrix.IsUnitaryFullSVD H U σ V ∧
      0 < seSPIM 2 2 1 (fun i ↦ receivedCov 1 H (F i)) -
        seFD 1 (by omega : 1 ≤ min 2 2) σ := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let H_RU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![8, 8]
  let ψ : Fin 2 → ℂ := ![1, Complex.I]
  let H_BR : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -Complex.I]
  let σ : Fin (min 2 2) → ℝ := ![8, 8]
  let A₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(r : ℂ)], ![r]]
  let A₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(r : ℂ)], ![-r]]
  let A : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := ![A₀, A₁]
  let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let F : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun i ↦ A i * B i
  let hNS : 1 ≤ min 2 2 := by omega
  have hCM : ∀ i : Fin 2, HasConstantModulus (A i) := fun i ↦ by
    rw [hasConstantModulus_iff]; intro n k
    fin_cases i <;> fin_cases n <;> fin_cases k <;> simp [A, A₀, A₁, r, Complex.norm_real]
  have hPow : ∀ i : Fin 2, HasHybridPower (A i * B i) := fun i ↦ by
    rw [hasHybridPower_iff, Matrix.mul_one]
    simpa using norm_sq_eq_card_cols_of_hasConstantModulus (by norm_num : 0 < 2) (hCM i)
  have hψ : ∀ m : Fin 2, ‖ψ m‖ = 1 := fun m ↦ by fin_cases m <;> simp [ψ]
  have hFeas : Opt1Feasible A B ψ := (opt1Feasible_iff A B ψ).mpr ⟨hCM, hPow, hψ⟩
  have hAne : A 0 ≠ A 1 := by
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ (M 1 0).re) h
    have hr_ne : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne'
    simp [A, A₀, A₁] at h10
    exact hr_ne (by linarith)
  have hUnit : risPhaseMatrixComplex ψ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    risPhaseMatrixComplex_mem_unitaryGroup hψ
  have hH_eq : cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR =
      Matrix.diagonal ![8, 8] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cascadedChannel_def, risPhaseMatrixComplex_def, H_RU, ψ, H_BR, Matrix.mul_diagonal]
    ring_nf
    simp
  have hSVD : Matrix.IsUnitaryFullSVD
      (cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR) 1 σ 1 := by
    rw [hH_eq]
    refine (Matrix.isUnitaryFullSVD_iff).mpr ⟨fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases i <;> simp [σ]
    · fin_cases a <;> fin_cases b <;> simp [σ] at hab ⊢
    · ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Matrix.rectDiagMatrix_apply]
  have hr_sq : (r : ℂ) * (r : ℂ) = (2⁻¹ : ℂ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← Complex.ofReal_mul, show r * r = 2⁻¹ by dsimp [r]; rw [← mul_inv, h2]]; norm_num
  have hF_entry : ∀ (c p q : Fin 2),
      (F c * (F c)ᴴ) p q =
        if c = 0 then (2⁻¹ : ℂ)
        else if p = q then (2⁻¹ : ℂ) else -(2⁻¹ : ℂ) := by
    intro c p q
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
    fin_cases c
    · fin_cases p <;> fin_cases q <;> simp [F, A, B, A₀, hr_sq]
    · fin_cases p <;> fin_cases q <;> simp [F, A, B, A₁, hr_sq]
  let α : Fin 2 → Fin 2 → ℝ := ![![1, 16], ![16, 1]]
  have hα : ∀ i j : Fin 2, 0 < α i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [α]
  have hdetFD : (1 + Matrix.diagonal (fun k : Fin 1 ↦
      ((((1 : ℝ) * (1 : ℕ))⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re = 65 := by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        Matrix.diagonal (fun k : Fin 1 ↦
          ((((1 : ℝ) * (1 : ℕ))⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal ![65] := by
      ext p q; fin_cases p; fin_cases q; simp [σ]; norm_num
    rw [h1, Matrix.det_diagonal]; simp
  have hDet : ∀ i j : Fin 2,
      α i j * (1 + Matrix.diagonal (fun k : Fin 1 ↦
        ((((1 : ℝ) * (1 : ℕ))⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re ≤
      (1 + (((((1 : ℝ) * (1 : ℕ))⁻¹ : ℝ) : ℂ) •
        ((cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR) *
          (((2⁻¹ : ℝ) : ℂ) • (F i * (F i)ᴴ + F j * (F j)ᴴ)) *
          (cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR)ᴴ))).det.re := by
    intro i j
    rw [hdetFD, hH_eq]
    have hmat_eq : ∀ a b : Fin 2,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) + (((((1 : ℝ) * (1 : ℕ))⁻¹ : ℝ) : ℂ) •
          (Matrix.diagonal ![8, 8] *
            (((2⁻¹ : ℝ) : ℂ) • (F a * (F a)ᴴ + F b * (F b)ᴴ)) *
            (Matrix.diagonal ![8, 8])ᴴ)) =
          if a = b then
            if a = 0 then Matrix.of ![![33, 32], ![32, 33]]
            else Matrix.of ![![33, -32], ![-32, 33]]
          else Matrix.of ![![33, 0], ![0, 33]] := by
      intro a b
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.diagonal_conjTranspose]
      ext p q
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hF_entry]
      fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;>
        simp <;> norm_num
    rw [hmat_eq i j]
    fin_cases i <;> fin_cases j <;>
      simp [α, Matrix.det_fin_two] <;> norm_num
  have hgain := seSPIM_sub_seFD_ge_of_det_gain (by norm_num : 0 < 2) hNS zero_lt_one
    (cascadedChannel H_RU (risPhaseMatrixComplex ψ) H_BR) σ F hα hDet
  have hpos_lb : 0 < Real.logb 2 (2 : ℕ) -
      ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, Real.logb 2 (∑ j : Fin 2, (α i j)⁻¹) := by
    simp only [Fin.sum_univ_two, α, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one,
      Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    have hlt : Real.logb 2 ((1 : ℝ) + 16⁻¹) < 1 := by
      have h := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 1 + 16⁻¹)
        (by norm_num : (1 : ℝ) + 16⁻¹ < 2)
      rwa [Real.logb_self_eq_one one_lt_two] at h
    have hcomm : (16⁻¹ + 1 : ℝ) = 1 + 16⁻¹ := by ring
    rw [hcomm]
    linarith
  exact ⟨H_RU, H_BR, ψ, 1, 1, σ, A, B, hFeas, hAne, rfl, hUnit, hSVD,
    lt_of_lt_of_le hpos_lb hgain⟩

end Papers.arxiv_2603_12619
