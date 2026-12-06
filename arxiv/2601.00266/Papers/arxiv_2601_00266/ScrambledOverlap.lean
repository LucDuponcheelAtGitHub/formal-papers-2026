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

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import PaperLib.InformationTheory.UnitaryDesign.Weingarten
public import Papers.arxiv_2601_00266.Defs

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2601_00266.MomentApprox
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Scrambled Measurement-Basis Bipartite States and Weingarten Overlap Bounds

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, App. E, lines 2121–2331): scrambled
bipartite states `(I_A ⊗ U_B)|ψ⟩_{AB}`, subsystem partial-trace and Schatten-norm identities,
effective-dimension inequalities, exact Haar moments of unnormalized scrambled projected blocks
(`lemma:unnormalized_projens`), Haar moments of Born outcome probabilities `p_z^l`, Cauchy–Schwarz
control of `E_U[(∑_z p_z^k)^2]` (`main_v8.tex:2245`), and the `2k`-copy Weingarten overlap bound
(`lemma:unnormalized_overlaps`) under standard Lean axioms.

## Formalization Notes
`integral_haar_scrambled_sq_sum_projOutcomeProb_pow_le` establishes the sharp `D_B^{2 - 2k}`
Cauchy–Schwarz upper bound `(∑_z p_z^k)^2 ≤ D_B ∑_z p_z^{2k}` from `main_v8.tex:2245`.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2601_00266

/-! ### 1. Scrambled measurement-basis bipartite states and subsystem Schatten identities -/

section ScrambledStateAndSubsystems

private lemma pureStateProjector_mulVec {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    pureStateProjector (A.mulVec v) = A * pureStateProjector v * Aᴴ := by
  ext i j
  simp only [pureStateProjector_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def coeffMatrix {dA dB : Type*} (ψ : dA × dB → ℂ) : Matrix dA dB ℂ :=
  Matrix.of fun a b ↦ ψ (a, b)

private lemma coeffMatrix_mul_conjTranspose {dA dB : Type*} [Fintype dB] (ψ : dA × dB → ℂ) :
    coeffMatrix ψ * (coeffMatrix ψ)ᴴ = (pureStateProjector ψ).partialTraceRight := by
  ext a₁ a₂; simp [coeffMatrix, Matrix.mul_apply, Matrix.partialTraceRight_apply]

private lemma conjTranspose_mul_coeffMatrix {dA dB : Type*} [Fintype dA] (ψ : dA × dB → ℂ) :
    (coeffMatrix ψ)ᴴ * coeffMatrix ψ = ((pureStateProjector ψ).partialTraceLeft)ᵀ := by
  ext b₁ b₂
  simp only [coeffMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.partialTraceLeft_apply, pureStateProjector_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Bipartite state `((I_A ⊗ U_B) |ψ⟩)` obtained by applying `U` on subsystem `B`. -/
def scrambledBipartiteState {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    (U : Matrix dB dB ℂ) (ψ : dA × dB → ℂ) : dA × dB → ℂ :=
  ((1 : Matrix dA dA ℂ) ⊗ₖ U).mulVec ψ

/-- Definitional expansion of `scrambledBipartiteState`. -/
theorem scrambledBipartiteState_def {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    (U : Matrix dB dB ℂ) (ψ : dA × dB → ℂ) :
    scrambledBipartiteState U ψ = ((1 : Matrix dA dA ℂ) ⊗ₖ U).mulVec ψ := by rfl

/-- Entrywise evaluation of `scrambledBipartiteState` on `(iA, zB)`. -/
@[simp, grind =] theorem scrambledBipartiteState_apply {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] (U : Matrix dB dB ℂ) (ψ : dA × dB → ℂ)
    (iA : dA) (zB : dB) :
    scrambledBipartiteState U ψ (iA, zB) = ∑ b : dB, U zB b * ψ (iA, b) := by
  simp only [scrambledBipartiteState_def, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single iA (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private lemma coeffMatrix_scrambledBipartiteState {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] (U : Matrix dB dB ℂ) (ψ : dA × dB → ℂ) :
    coeffMatrix (scrambledBipartiteState U ψ) = coeffMatrix ψ * Uᵀ := by
  ext a z
  simp only [coeffMatrix, Matrix.of_apply, scrambledBipartiteState_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Applying a unitary `U` on subsystem `B` leaves the reduced state on `A` invariant. -/
theorem partialTraceRight_scrambledBipartiteState {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (U : Matrix.unitaryGroup dB ℂ) (ψ : dA × dB → ℂ) :
    (pureStateProjector (scrambledBipartiteState U.1 ψ)).partialTraceRight =
      (pureStateProjector ψ).partialTraceRight := by
  have hUT : U.1ᵀ * (U.1ᵀ)ᴴ = 1 := by
    have hconj : (U.1ᵀ)ᴴ = (U.1ᴴ)ᵀ := by ext; simp
    have hU : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hconj, ← Matrix.transpose_mul, hU, Matrix.transpose_one]
  rw [← coeffMatrix_mul_conjTranspose, ← coeffMatrix_mul_conjTranspose ψ,
    coeffMatrix_scrambledBipartiteState, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U.1ᵀ, hUT, Matrix.one_mul]

/-- Applying a unitary `U` on subsystem `B` preserves the squared `ℓ²` norm of `ψ`. -/
theorem norm_sq_scrambledBipartiteState {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (U : Matrix.unitaryGroup dB ℂ) (ψ : dA × dB → ℂ) :
    ∑ p : dA × dB, ‖scrambledBipartiteState U.1 ψ p‖ ^ 2 = ∑ p : dA × dB, ‖ψ p‖ ^ 2 := by
  rw [← re_trace_pureStateProjector, ← Matrix.trace_partialTraceRight,
    partialTraceRight_scrambledBipartiteState, Matrix.trace_partialTraceRight,
    re_trace_pureStateProjector]

/-- Applying `U` on subsystem `B` conjugates the reduced state on `B` by `U`. -/
theorem partialTraceLeft_scrambledBipartiteState {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] (U : Matrix dB dB ℂ) (ψ : dA × dB → ℂ) :
    (pureStateProjector (scrambledBipartiteState U ψ)).partialTraceLeft =
      U * (pureStateProjector ψ).partialTraceLeft * Uᴴ := by
  rw [scrambledBipartiteState_def, pureStateProjector_mulVec]
  have hconj : ((1 : Matrix dA dA ℂ) ⊗ₖ U)ᴴ = (1 : Matrix dA dA ℂ) ⊗ₖ Uᴴ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
    split_ifs <;> simp
  rw [hconj, Matrix.partialTraceLeft_mul_one_kronecker, Matrix.partialTraceLeft_one_kronecker_mul]

/-- If `ψ` has unit `ℓ²` norm, its reduced state on `A` is a density matrix. -/
theorem isDensityMatrix_partialTraceRight_pureStateProjector {dA dB : Type*}
    [Fintype dA] [Fintype dB] {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) :
    (pureStateProjector ψ).partialTraceRight.IsDensityMatrix := by
  have hd := Matrix.isDensityMatrix_iff.mp (isDensityMatrix_pureStateProjector hψ)
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hd.1.partialTraceRight, by rw [Matrix.trace_partialTraceRight, hd.2]⟩

/-- If `ψ` has unit `ℓ²` norm, its reduced state on `B` is a density matrix. -/
theorem isDensityMatrix_partialTraceLeft_pureStateProjector {dA dB : Type*}
    [Fintype dA] [Fintype dB] {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) :
    (pureStateProjector ψ).partialTraceLeft.IsDensityMatrix := by
  have hd := Matrix.isDensityMatrix_iff.mp (isDensityMatrix_pureStateProjector hψ)
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hd.1.partialTraceLeft, by rw [Matrix.trace_partialTraceLeft, hd.2]⟩

private lemma mul_pow_conjTranspose_mul {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (M : Matrix dA dB ℂ) :
    ∀ m : ℕ, M * (Mᴴ * M) ^ m = (M * Mᴴ) ^ m * M
  | 0 => by simp
  | m + 1 => by
    calc M * (Mᴴ * M) ^ (m + 1)
        = (M * Mᴴ) * (M * (Mᴴ * M) ^ m) := by rw [pow_succ']; simp only [Matrix.mul_assoc]
      _ = (M * Mᴴ) * ((M * Mᴴ) ^ m * M) := by rw [mul_pow_conjTranspose_mul M m]
      _ = (M * Mᴴ) ^ (m + 1) * M := by rw [← Matrix.mul_assoc, ← pow_succ']

private lemma trace_pow_partialTraceLeft_eq_partialTraceRight {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] (ψ : dA × dB → ℂ) (m : ℕ) :
    (((pureStateProjector ψ).partialTraceLeft) ^ (m + 1)).trace =
      (((pureStateProjector ψ).partialTraceRight) ^ (m + 1)).trace := by
  set M := coeffMatrix ψ
  have htr_T (n : ℕ) (X : Matrix dB dB ℂ) : (Xᵀ ^ n).trace = (X ^ n).trace := by
    have hpow : ∀ k : ℕ, Xᵀ ^ k = (X ^ k)ᵀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, ← Matrix.transpose_mul, ← (Commute.pow_self X k).eq, ← pow_succ]
    rw [hpow n, Matrix.trace_transpose]
  calc (((pureStateProjector ψ).partialTraceLeft) ^ (m + 1)).trace
      = ((Mᴴ * M) ^ (m + 1)).trace := by
          rw [← htr_T (m + 1) (pureStateProjector ψ).partialTraceLeft,
            ← conjTranspose_mul_coeffMatrix ψ]
    _ = (Mᴴ * (M * (Mᴴ * M) ^ m)).trace := by rw [pow_succ']; simp only [Matrix.mul_assoc]
    _ = (Mᴴ * ((M * Mᴴ) ^ m * M)).trace := by rw [mul_pow_conjTranspose_mul M m]
    _ = (((M * Mᴴ) ^ m * M) * Mᴴ).trace := Matrix.trace_mul_comm Mᴴ _
    _ = (((pureStateProjector ψ).partialTraceRight) ^ (m + 1)).trace := by
          rw [Matrix.mul_assoc, ← pow_succ, coeffMatrix_mul_conjTranspose ψ]

private lemma re_trace_pow_eq_sum_eigenvalues {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (m : ℕ) :
    (σ ^ m).trace.re = ∑ i : d, hσ.eigenvalues i ^ m := by
  rw [show σ ^ m = cfc (fun x : ℝ ↦ x ^ m) σ from
      (cfc_pow_id (R := ℝ) σ m (Matrix.isHermitian_iff_isSelfAdjoint.mp hσ)).symm,
    hσ.trace_cfc, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _

/-- For a positive semidefinite matrix `σ`, `‖σ‖_4^4 = Re Tr(σ^4)`. -/
theorem schattenNorm_four_pow_four_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) :
    Matrix.schattenNorm 4 σ ^ 4 = (σ ^ 4).trace.re := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Matrix.schattenNorm_eq_re_trace_rpow,
    Matrix.abs_of_posSemidef hσ, CFC.rpow_natCast σ 4 hσ.nonneg]
  have hnn : 0 ≤ RCLike.re ((σ ^ 4).trace) := (Complex.nonneg_iff.mp (hσ.pow 4).trace_nonneg).1
  rw [← Real.rpow_natCast (RCLike.re ((σ ^ 4).trace) ^ _) 4, ← Real.rpow_mul hnn,
    show (1 / ((4 : ℕ) : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  rfl

/-- Reduced states `σ_B` and `σ_A` of any bipartite pure state `ψ` have equal `‖·‖_2` norm. -/
theorem hsNorm_partialTraceLeft_eq_partialTraceRight {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (ψ : dA × dB → ℂ) :
    hsNorm (pureStateProjector ψ).partialTraceLeft =
      hsNorm (pureStateProjector ψ).partialTraceRight := by
  have hB := (posSemidef_pureStateProjector ψ).partialTraceLeft.isHermitian
  have hA := (posSemidef_pureStateProjector ψ).partialTraceRight.isHermitian
  have hsq : hsNorm (pureStateProjector ψ).partialTraceLeft ^ 2 =
      hsNorm (pureStateProjector ψ).partialTraceRight ^ 2 := by
    rw [hsNorm_sq_of_isHermitian hB, hsNorm_sq_of_isHermitian hA, ← sq, ← sq,
      trace_pow_partialTraceLeft_eq_partialTraceRight ψ 1]
  nlinarith [hsNorm_nonneg (pureStateProjector ψ).partialTraceLeft,
    hsNorm_nonneg (pureStateProjector ψ).partialTraceRight]

/-- Reduced states `σ_B` and `σ_A` of any bipartite pure state `ψ` have equal Schatten `4`-norm. -/
theorem schattenNorm_four_partialTraceLeft_eq_partialTraceRight {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] (ψ : dA × dB → ℂ) :
    Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceLeft =
      Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceRight := by
  have hB := (posSemidef_pureStateProjector ψ).partialTraceLeft
  have hA := (posSemidef_pureStateProjector ψ).partialTraceRight
  have h4 : Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceLeft ^ 4 =
      Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceRight ^ 4 := by
    rw [schattenNorm_four_pow_four_of_posSemidef hB, schattenNorm_four_pow_four_of_posSemidef hA,
      trace_pow_partialTraceLeft_eq_partialTraceRight ψ 3]
  have hnnB := Matrix.schattenNorm_nonneg 4 (pureStateProjector ψ).partialTraceLeft
  have hnnA := Matrix.schattenNorm_nonneg 4 (pureStateProjector ψ).partialTraceRight
  have h2 : Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceLeft ^ 2 =
      Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceRight ^ 2 := by
    nlinarith [sq_nonneg (Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceLeft ^ 2 -
      Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceRight ^ 2),
      sq_nonneg (Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceLeft),
      sq_nonneg (Matrix.schattenNorm 4 (pureStateProjector ψ).partialTraceRight)]
  nlinarith

/-- Fourth-moment effective dimension bound `effDim4 σA ≤ |dA|` for a density matrix `σA`. -/
theorem effDim4_le_card {dA : Type*} [Fintype dA] [DecidableEq dA]
    {σA : Matrix dA dA ℂ} (hσ : σA.IsDensityMatrix) :
    effDim4 σA ≤ (Fintype.card dA : ℝ) := by
  have hpsd := (Matrix.isDensityMatrix_iff.mp hσ).1
  have hH := hpsd.isHermitian
  have hne : σA ≠ 0 := fun h0 ↦
    (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h0] using (Matrix.isDensityMatrix_iff.mp hσ).2)
  have hpos4 : 0 < Matrix.schattenNorm 4 σA ^ 4 :=
    pow_pos ((Matrix.schattenNorm_nonneg 4 σA).lt_of_ne'
      (mt (Matrix.schattenNorm_eq_zero_iff (by norm_num)).mp hne)) 4
  have hhs2 : hsNorm σA ^ 2 = ∑ i : dA, hH.eigenvalues i ^ 2 := by
    rw [hsNorm_sq_of_isHermitian hH, ← sq, re_trace_pow_eq_sum_eigenvalues hH 2]
  have hpow4 : hsNorm σA ^ 4 ≤ (Fintype.card dA : ℝ) * Matrix.schattenNorm 4 σA ^ 4 := by
    rw [show hsNorm σA ^ 4 = (hsNorm σA ^ 2) ^ 2 by ring, hhs2,
      schattenNorm_four_pow_four_of_posSemidef hpsd, re_trace_pow_eq_sum_eigenvalues hH 4]
    exact (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset dA))
      (f := fun i : dA ↦ hH.eigenvalues i ^ 2)).trans_eq
      (congrArg ((Fintype.card dA : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))
  rwa [effDim4_def, div_pow, div_le_iff₀ hpos4]

/-- Reciprocal dimension bound `|dA|⁻¹ ≤ ‖σA‖_4^4 / ‖σA‖_2^4` for a density matrix `σA`. -/
theorem inv_card_le_schattenNorm_four_pow_four_div_hsNorm_pow_four {dA : Type*}
    [Fintype dA] [DecidableEq dA] {σA : Matrix dA dA ℂ} (hσ : σA.IsDensityMatrix) :
    (Fintype.card dA : ℝ)⁻¹ ≤ Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4 := by
  have hne : σA ≠ 0 := fun h0 ↦
    (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h0] using (Matrix.isDensityMatrix_iff.mp hσ).2)
  have hcard : 0 < (Fintype.card dA : ℝ) := by
    by_contra hc
    have h0 : Fintype.card dA = 0 :=
      le_antisymm (by exact_mod_cast not_lt.mp hc) (Nat.zero_le _)
    let _ : IsEmpty dA := Fintype.card_eq_zero_iff.mp h0
    exact hne (Subsingleton.elim _ _)
  have hpos2 : 0 < hsNorm σA ^ 4 :=
    pow_pos ((hsNorm_nonneg σA).lt_of_ne' (mt hsNorm_eq_zero_iff.mp hne)) 4
  have hpos4 : 0 < Matrix.schattenNorm 4 σA ^ 4 :=
    pow_pos ((Matrix.schattenNorm_nonneg 4 σA).lt_of_ne'
      (mt (Matrix.schattenNorm_eq_zero_iff (by norm_num)).mp hne)) 4
  have heff := effDim4_le_card hσ
  rw [effDim4_def, div_pow] at heff
  rwa [inv_le_comm₀ hcard (div_pos hpos4 hpos2), inv_div]

/-- Schatten interpolation inequality `‖σA‖_2^6 ≤ ‖σA‖_4^4` for any density matrix `σA`. -/
theorem hsNorm_pow_six_le_schattenNorm_four_pow_four {dA : Type*} [Fintype dA] [DecidableEq dA]
    {σA : Matrix dA dA ℂ} (hσ : σA.IsDensityMatrix) :
    hsNorm σA ^ 6 ≤ Matrix.schattenNorm 4 σA ^ 4 := by
  have hpsd := (Matrix.isDensityMatrix_iff.mp hσ).1
  have hH := hpsd.isHermitian
  let ev := hH.eigenvalues
  have hev_nn (i : dA) : 0 ≤ ev i := hpsd.eigenvalues_nonneg i
  have hS1 : ∑ i : dA, ev i = 1 := by
    have h1 := re_trace_pow_eq_sum_eigenvalues hH 1
    rw [pow_one, (Matrix.isDensityMatrix_iff.mp hσ).2, Complex.one_re] at h1
    simpa [ev] using h1.symm
  let S2 : ℝ := ∑ i : dA, ev i ^ 2
  let S3 : ℝ := ∑ i : dA, ev i ^ 3
  let S4 : ℝ := ∑ i : dA, ev i ^ 4
  have h23 : S2 ^ 2 ≤ S3 := by
    have hdiff : 2 * ((∑ i : dA, ev i) * S3 - S2 ^ 2) =
        ∑ i : dA, ∑ j : dA, ev i * ev j * (ev i - ev j) ^ 2 := by
      have h1 : (∑ i : dA, ev i) * S3 = ∑ i : dA, ∑ j : dA, ev i * ev j ^ 3 := by
        dsimp only [S3]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have h2 : S2 ^ 2 = ∑ i : dA, ∑ j : dA, ev i ^ 2 * ev j ^ 2 := by
        dsimp only [S2]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hsym : (∑ i : dA, ∑ j : dA, ev i * ev j ^ 3) =
          ∑ i : dA, ∑ j : dA, ev j * ev i ^ 3 := Finset.sum_comm
      have hexpand : ∑ i : dA, ∑ j : dA, ev i * ev j * (ev i - ev j) ^ 2 =
          (∑ i : dA, ∑ j : dA, ev j * ev i ^ 3) -
            2 * (∑ i : dA, ∑ j : dA, ev i ^ 2 * ev j ^ 2) +
            ∑ i : dA, ∑ j : dA, ev i * ev j ^ 3 := by
        simp only [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hnn : 0 ≤ ∑ i : dA, ∑ j : dA, ev i * ev j * (ev i - ev j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hev_nn i) (hev_nn j)) (sq_nonneg _)
    rw [hS1, one_mul] at hdiff; linarith
  have h34 : S3 ^ 2 ≤ S2 * S4 := by
    have hdiff : 2 * (S2 * S4 - S3 ^ 2) =
        ∑ i : dA, ∑ j : dA, ev i ^ 2 * ev j ^ 2 * (ev i - ev j) ^ 2 := by
      have h1 : S2 * S4 = ∑ i : dA, ∑ j : dA, ev i ^ 2 * ev j ^ 4 := by
        dsimp only [S2, S4]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have h2 : S3 ^ 2 = ∑ i : dA, ∑ j : dA, ev i ^ 3 * ev j ^ 3 := by
        dsimp only [S3]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hsym : (∑ i : dA, ∑ j : dA, ev i ^ 2 * ev j ^ 4) =
          ∑ i : dA, ∑ j : dA, ev j ^ 2 * ev i ^ 4 := Finset.sum_comm
      have hexpand : ∑ i : dA, ∑ j : dA, ev i ^ 2 * ev j ^ 2 * (ev i - ev j) ^ 2 =
          (∑ i : dA, ∑ j : dA, ev j ^ 2 * ev i ^ 4) -
            2 * (∑ i : dA, ∑ j : dA, ev i ^ 3 * ev j ^ 3) +
            ∑ i : dA, ∑ j : dA, ev i ^ 2 * ev j ^ 4 := by
        simp only [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hnn : 0 ≤ ∑ i : dA, ∑ j : dA, ev i ^ 2 * ev j ^ 2 * (ev i - ev j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  have hS2_eq : hsNorm σA ^ 2 = S2 := by
    rw [hsNorm_sq_of_isHermitian hH, ← sq, re_trace_pow_eq_sum_eigenvalues hH 2]
  have hS4_eq : Matrix.schattenNorm 4 σA ^ 4 = S4 := by
    rw [schattenNorm_four_pow_four_of_posSemidef hpsd, re_trace_pow_eq_sum_eigenvalues hH 4]
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS2_pow4 : S2 ^ 4 ≤ S2 * S4 := by
    have : (S2 ^ 2) ^ 2 ≤ S3 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h23 2
    nlinarith
  rw [show hsNorm σA ^ 6 = (hsNorm σA ^ 2) ^ 3 by ring, hS2_eq, hS4_eq]
  rcases hS2_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hS4_nn
  · nlinarith

/-- Purity-to-fourth-moment bound `‖σA‖_2^2 ≤ ‖σA‖_4^4 / ‖σA‖_2^4` for a density matrix `σA`. -/
theorem hsNorm_sq_le_schattenNorm_four_pow_four_div_hsNorm_pow_four {dA : Type*}
    [Fintype dA] [DecidableEq dA] {σA : Matrix dA dA ℂ} (hσ : σA.IsDensityMatrix) :
    hsNorm σA ^ 2 ≤ Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4 := by
  have hne : σA ≠ 0 := fun h0 ↦
    (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h0] using (Matrix.isDensityMatrix_iff.mp hσ).2)
  have hpos : 0 < hsNorm σA ^ 4 :=
    pow_pos ((hsNorm_nonneg σA).lt_of_ne' (mt hsNorm_eq_zero_iff.mp hne)) 4
  rw [le_div_iff₀ hpos, show hsNorm σA ^ 2 * hsNorm σA ^ 4 = hsNorm σA ^ 6 by ring]
  exact hsNorm_pow_six_le_schattenNorm_four_pow_four hσ

end ScrambledStateAndSubsystems

/-! ### 2. Unnormalized scrambled projected moments (`lemma:unnormalized_projens`) -/

section UnnormalizedProjectedMoments

private lemma continuous_unitary_entry {dB : Type*} [Fintype dB] [DecidableEq dB] (z b : dB) :
    Continuous (fun U : Matrix.unitaryGroup dB ℂ ↦ U.1 z b) :=
  (continuous_apply_apply z b).comp continuous_subtype_val

private lemma kroneckerPower_mul_kroneckerPower {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (k : ℕ) :
    A.kroneckerPower (Fin k) * B.kroneckerPower (Fin k) = (A * B).kroneckerPower (Fin k) := by
  ext I J
  simp only [Matrix.mul_apply, Matrix.kroneckerPower_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_mul_distrib).symm

private lemma haarStateMoment_symm {d : Type*} [Fintype d] [DecidableEq d] {k : ℕ}
    (K L : Fin k → d) :
    Matrix.haarStateMoment d k L K = Matrix.haarStateMoment d k K L := by
  simp only [Matrix.haarStateMoment_apply]
  congr 2
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))]
  refine Finset.sum_congr rfl fun π _ ↦ if_congr ?_ rfl rfl
  exact ⟨fun h ↦ funext fun r ↦ by rw [← h]; simp, fun h ↦ funext fun r ↦ by rw [← h]; simp⟩

private lemma unitary_smul_single_apply {dB : Type*} [Fintype dB] [DecidableEq dB]
    (U : Matrix.unitaryGroup dB ℂ) (z b : dB) :
    (Matrix.UnitaryGroup.toLinearIsometryEquiv U •
      (⟨EuclideanSpace.single z 1, by simp⟩ : sphere (0 : EuclideanSpace ℂ dB) 1)).val b =
      U.1 b z := by
  have hval : (Matrix.UnitaryGroup.toLinearIsometryEquiv U •
      (⟨EuclideanSpace.single z 1, by simp⟩ : sphere (0 : EuclideanSpace ℂ dB) 1)).val =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U (EuclideanSpace.single z 1) := by simp
  rw [hval, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  simp [Matrix.mulVec, dotProduct]

private lemma unitary_inv_entry {dB : Type*} [Fintype dB] [DecidableEq dB]
    (U : Matrix.unitaryGroup dB ℂ) (z b : dB) :
    (U⁻¹ : Matrix.unitaryGroup dB ℂ).1 z b = star (U.1 b z) := by
  change (star U : Matrix.unitaryGroup dB ℂ).1 z b = star (U.1 b z)
  simp

private lemma integral_haar_row_pureState_tensorPower {dB : Type*} [Fintype dB] [DecidableEq dB]
    [Nonempty dB] (z : dB) (k : ℕ) (K L : Fin k → dB) :
    ∫ U : Matrix.unitaryGroup dB ℂ,
        (tensorPower k (pureStateProjector (fun b ↦ U.1 z b))) K L
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) =
      Matrix.haarStateMoment dB k K L ∧
    Integrable (fun U : Matrix.unitaryGroup dB ℂ ↦
        (tensorPower k (pureStateProjector (fun b ↦ U.1 z b))) K L)
        (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) := by
  let ez : sphere (0 : EuclideanSpace ℂ dB) 1 := ⟨EuclideanSpace.single z 1, by simp⟩
  let f : sphere (0 : EuclideanSpace ℂ dB) 1 → ℂ :=
    fun φ ↦ ∏ r : Fin k, φ.val (L r) * star (φ.val (K r))
  have hf : Continuous f :=
    continuous_finsetProd _ fun r _ ↦
      ((EuclideanSpace.proj (L r)).continuous.comp continuous_subtype_val).mul
        (continuous_star.comp ((EuclideanSpace.proj (K r)).continuous.comp continuous_subtype_val))
  have hcontU : Continuous (fun U : Matrix.unitaryGroup dB ℂ ↦
      (tensorPower k (pureStateProjector (fun b ↦ U.1 z b))) K L) := by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact continuous_finsetProd _ fun r _ ↦
      (continuous_unitary_entry z (K r)).mul
        (continuous_star.comp (continuous_unitary_entry z (L r)))
  refine ⟨?_, TauCeti.integrable_continuousMap (Matrix.unitaryGroup dB ℂ) ⟨_, hcontU⟩⟩
  rw [← Matrix.integral_unitaryGroup_inv]
  have hinv_eq (U : Matrix.unitaryGroup dB ℂ) :
      (tensorPower k (pureStateProjector (fun b ↦ (U⁻¹ : Matrix.unitaryGroup dB ℂ).1 z b))) K L =
        f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • ez) := by
    simp only [tensorPower_apply, pureStateProjector_apply, f, ez,
      unitary_smul_single_apply, unitary_inv_entry, star_star]
    exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [hinv_eq]
  rw [Matrix.integral_unitaryGroup_apply_eq_uniformSphereMeasure ez hf]
  have hsph := congrFun (congrFun (Matrix.integral_uniformSphereMeasure_tensorPower_pureState
    (d := dB) k) L) K
  simpa only [Matrix.of_apply, f, haarStateMoment_symm K L] using hsph

/-- Exact Haar average of `(|ψ̃_z⟩⟨ψ̃_z|)^{⊗ k}` for `ψ̃_z = (I_A ⊗ ⟨z| U_B)|ψ⟩`. -/
theorem integral_haar_scrambled_condBlockProjector_tensorPower {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    (ψ : dA × dB → ℂ) (z : dB) (k : ℕ) :
    Matrix.of (fun I J : Fin k → dA ↦
      ∫ U : Matrix.unitaryGroup dB ℂ,
        (tensorPower k (condBlockProjector (scrambledBipartiteState U.1 ψ) z)) I J
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) =
      ((Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) /
        (Matrix.symSubspaceDim (Fintype.card dB) k : ℂ)) •
        (tensorPower k ((pureStateProjector ψ).partialTraceRight) *
          Matrix.haarStateMoment dA k) := by
  set M := coeffMatrix ψ
  set MK := M.kroneckerPower (Fin k)
  set MKH := Mᴴ.kroneckerPower (Fin k)
  have hpt (U : Matrix.unitaryGroup dB ℂ) :
      tensorPower k (condBlockProjector (scrambledBipartiteState U.1 ψ) z) =
        MK * tensorPower k (pureStateProjector (fun b ↦ U.1 z b)) * MKH := by
    have hvec : condStateVec (scrambledBipartiteState U.1 ψ) z =
        M.mulVec (fun b ↦ U.1 z b) := by
      ext iA
      simp only [condStateVec_apply, scrambledBipartiteState_apply, M, coeffMatrix,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hblk : condBlockProjector (scrambledBipartiteState U.1 ψ) z =
        M * pureStateProjector (fun b ↦ U.1 z b) * Mᴴ := by
      rw [condBlockProjector_def, hvec, pureStateProjector_mulVec]
    have hkr (X : Matrix dB dB ℂ) : tensorPower k X = X.kroneckerPower (Fin k) := by
      ext; simp [tensorPower_apply]
    have hkrA (Y : Matrix dA dA ℂ) : tensorPower k Y = Y.kroneckerPower (Fin k) := by
      ext; simp [tensorPower_apply]
    rw [hblk, hkrA, hkr, kroneckerPower_mul_kroneckerPower, kroneckerPower_mul_kroneckerPower]
  have hint_mat : Matrix.of (fun I J : Fin k → dA ↦
      ∫ U : Matrix.unitaryGroup dB ℂ,
        (tensorPower k (condBlockProjector (scrambledBipartiteState U.1 ψ) z)) I J
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) =
      MK * Matrix.haarStateMoment dB k * MKH := by
    ext I J
    have hexp (X : Matrix (Fin k → dB) (Fin k → dB) ℂ) :
        (MK * X * MKH) I J = ∑ L : Fin k → dB, ∑ K : Fin k → dB,
          MK I K * X K L * MKH L J := by simp [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [Matrix.of_apply, hpt, hexp]
    rw [integral_finsetSum _ fun L _ ↦ integrable_finsetSum _ fun K _ ↦
      ((integral_haar_row_pureState_tensorPower z k K L).2.const_mul (MK I K)).mul_const (MKH L J)]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [integral_finsetSum _ fun K _ ↦
      ((integral_haar_row_pureState_tensorPower z k K L).2.const_mul (MK I K)).mul_const (MKH L J)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [integral_mul_const, integral_const_mul,
      (integral_haar_row_pureState_tensorPower z k K L).1]
  rw [hint_mat, Matrix.haarStateMoment_def, Matrix.mul_smul, Matrix.smul_mul]
  have hinter : MK * Matrix.symSubspaceProj dB k * MKH =
      tensorPower k ((pureStateProjector ψ).partialTraceRight) * Matrix.symSubspaceProj dA k := by
    rw [show MK * Matrix.symSubspaceProj dB k = Matrix.symSubspaceProj dA k * MK from
        Matrix.kroneckerPower_mul_symSubspaceProj M k,
      Matrix.mul_assoc, show MK * MKH = tensorPower k ((pureStateProjector ψ).partialTraceRight) by
        rw [← coeffMatrix_mul_conjTranspose ψ, kroneckerPower_mul_kroneckerPower]
        ext; simp [M, tensorPower_apply],
      tensorPower_def, Matrix.commute_symSubspaceProj_piKronecker]
  rw [hinter, Matrix.haarStateMoment_def, Matrix.mul_smul, smul_smul]
  congr 1
  have hDA_ne : (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k).ne'
  field_simp [hDA_ne]

private lemma integrable_scrambled_condBlockProjector {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (ψ : dA × dB → ℂ) (z : dB) (k : ℕ) (I J : Fin k → dA) :
    Integrable (fun U : Matrix.unitaryGroup dB ℂ ↦
        (tensorPower k (condBlockProjector (scrambledBipartiteState U.1 ψ) z)) I J)
      (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup dB ℂ ↦
      (tensorPower k (condBlockProjector (scrambledBipartiteState U.1 ψ) z)) I J) := by
    simp_rw [tensorPower_apply, condBlockProjector_apply, scrambledBipartiteState_apply]
    exact continuous_finsetProd _ fun r _ ↦
      (continuous_finsetSum _ fun b _ ↦ (continuous_unitary_entry z b).mul continuous_const).mul
        (continuous_star.comp (continuous_finsetSum _ fun b _ ↦
          (continuous_unitary_entry z b).mul continuous_const))
  exact TauCeti.integrable_continuousMap (Matrix.unitaryGroup dB ℂ) ⟨_, hcont⟩

/-- Haar average of `unnormalizedProjectedMoment (fun _ ↦ |dB|⁻¹)` on scrambled states. -/
theorem integral_haar_scrambled_unnormalizedProjectedMoment {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    (ψ : dA × dB → ℂ) (k : ℕ) :
    Matrix.of (fun I J : Fin k → dA ↦
      ∫ U : Matrix.unitaryGroup dB ℂ,
        unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          (scrambledBipartiteState U.1 ψ) k I J
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) =
      (((Fintype.card dB : ℂ) ^ k * (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ)) /
        (Matrix.symSubspaceDim (Fintype.card dB) k : ℂ)) •
        (tensorPower k ((pureStateProjector ψ).partialTraceRight) *
          Matrix.haarStateMoment dA k) := by
  let q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  have hDB_ne : (Fintype.card dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hc_sum (z : dB) :
      (Fintype.card dB : ℂ) * ((q z : ℂ) ^ (1 - (k : ℤ))) = (Fintype.card dB : ℂ) ^ k := by
    simp only [q, Complex.ofReal_inv, Complex.ofReal_natCast, inv_zpow', neg_sub]
    rw [← zpow_one_add₀ hDB_ne, show (1 : ℤ) + ((k : ℤ) - 1) = (k : ℤ) by omega, zpow_natCast]
  ext I J
  change (∫ U : Matrix.unitaryGroup dB ℂ,
      unnormalizedProjectedMoment q (scrambledBipartiteState U.1 ψ) k I J
      ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) = _
  simp_rw [unnormalizedProjectedMoment_apply]
  rw [integral_finsetSum _ fun z _ ↦
    (integrable_scrambled_condBlockProjector ψ z k I J).const_mul _]
  have hterm (z : dB) :
      ∫ U : Matrix.unitaryGroup dB ℂ,
        ((q z : ℂ) ^ (1 - (k : ℤ))) *
          (tensorPower k (condBlockProjector (scrambledBipartiteState U.1 ψ) z)) I J
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) =
      ((q (Classical.arbitrary dB) : ℂ) ^ (1 - (k : ℤ))) *
        (((Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) /
          (Matrix.symSubspaceDim (Fintype.card dB) k : ℂ)) •
          (tensorPower k ((pureStateProjector ψ).partialTraceRight) *
            Matrix.haarStateMoment dA k)) I J := by
    rw [integral_const_mul,
      ← congrFun (congrFun (integral_haar_scrambled_condBlockProjector_tensorPower ψ z k) I) J,
      Matrix.of_apply]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, ← mul_assoc, hc_sum (Classical.arbitrary dB),
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Self-overlap `‖⟨ψ̃_z | ψ̃_z⟩‖` equals `projOutcomeProb Φ z`. -/
theorem norm_dotProduct_condStateVec_self {dA dB : Type*} [Fintype dA]
    (Φ : dA × dB → ℂ) (z : dB) :
    ‖dotProduct (star (condStateVec Φ z)) (condStateVec Φ z)‖ = projOutcomeProb Φ z := by
  have heq : dotProduct (star (condStateVec Φ z)) (condStateVec Φ z) =
      (projOutcomeProb Φ z : ℂ) := by
    simp only [dotProduct, Pi.star_apply, condStateVec_apply, projOutcomeProb_def,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun iA _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (projOutcomeProb_nonneg Φ z)]

/-- Expansion of `‖unnormalizedProjectedMoment q Φ k‖_2^2` in pairwise state overlaps. -/
theorem hsNorm_unnormalizedProjectedMoment_sq {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] (q : dB → ℝ) (Φ : dA × dB → ℂ) (k : ℕ) :
    hsNorm (unnormalizedProjectedMoment q Φ k) ^ 2 =
      ∑ z : dB, ∑ z' : dB, q z ^ (1 - (k : ℤ)) * q z' ^ (1 - (k : ℤ)) *
        ‖dotProduct (star (condStateVec Φ z)) (condStateVec Φ z')‖ ^ (2 * k) := by
  have htr_pair (u v : dA → ℂ) :
      (tensorPower k (pureStateProjector u) * tensorPower k (pureStateProjector v)).trace =
        ((‖dotProduct (star u) v‖ ^ (2 * k) : ℝ) : ℂ) := by
    rw [tensorPower_mul, trace_tensorPower, pow_mul, Complex.ofReal_pow]
    congr 1
    have h1 : (pureStateProjector u * pureStateProjector v).trace =
        star (dotProduct (star u) v) * dotProduct (star u) v := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateProjector_apply,
        dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hsNorm_sq_of_isHermitian (isHermitian_unnormalizedProjectedMoment q Φ k),
    unnormalizedProjectedMoment_def, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, condBlockProjector_def,
    condBlockProjector_def, htr_pair, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow, smul_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact Hilbert–Schmidt norm squared of `unnormalizedScroogeMoment σA k`. -/
theorem hsNorm_unnormalizedScroogeMoment_sq {dA : Type*} [Fintype dA] [DecidableEq dA]
    {σA : Matrix dA dA ℂ} (hσ : σA.PosSemidef) (k : ℕ) :
    hsNorm (unnormalizedScroogeMoment σA k) ^ 2 =
      ((Fintype.card dA : ℝ) ^ (2 * k) / (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) *
        (tensorPower k (σA * σA) * Matrix.haarStateMoment dA k).trace.re := by
  have hcomm : Matrix.haarStateMoment dA k * tensorPower k σA =
      tensorPower k σA * Matrix.haarStateMoment dA k := by
    rw [Matrix.haarStateMoment_def, Matrix.smul_mul, Matrix.mul_smul, tensorPower_def,
      Matrix.commute_symSubspaceProj_piKronecker]
  rw [hsNorm_sq_of_isHermitian (isHermitian_unnormalizedScroogeMoment σA k),
    unnormalizedScroogeMoment_eq_mul_haarStateMoment hσ k,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc (tensorPower k σA), ← Matrix.mul_assoc (Matrix.haarStateMoment dA k),
    hcomm, Matrix.mul_assoc (tensorPower k σA), Matrix.haarStateMoment_mul_self,
    ← Matrix.mul_assoc, tensorPower_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    show ((Fintype.card dA : ℂ) ^ k * (Fintype.card dA : ℂ) ^ k *
        (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ)⁻¹) =
      ((((Fintype.card dA : ℝ) ^ (2 * k) /
        (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) : ℝ)) : ℂ) by
      rw [← pow_add, ← two_mul, div_eq_mul_inv]; push_cast; rfl,
    smul_eq_mul, Complex.re_ofReal_mul]

/-- Exact Haar expectation of `Re Tr(unnormalizedProjectedMoment ... * unnormalizedScroogeMoment)`.
-/
theorem integral_haar_trace_scrambled_unnormalizedProjectedMoment_mul_scrooge {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    (ψ : dA × dB → ℂ) (k : ℕ) :
    ∫ U : Matrix.unitaryGroup dB ℂ,
        (unnormalizedProjectedMoment (fun _ : dB ↦ (Fintype.card dB : ℝ)⁻¹)
          (scrambledBipartiteState U.1 ψ) k *
          unnormalizedScroogeMoment ((pureStateProjector ψ).partialTraceRight) k).trace.re
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) =
      ((Fintype.card dB : ℝ) ^ k * (Fintype.card dA : ℝ) ^ k /
        (Matrix.symSubspaceDim (Fintype.card dB) k : ℝ)) *
        (tensorPower k
          ((pureStateProjector ψ).partialTraceRight *
            (pureStateProjector ψ).partialTraceRight) *
          Matrix.haarStateMoment dA k).trace.re := by
  set σA := (pureStateProjector ψ).partialTraceRight
  set M := unnormalizedScroogeMoment σA k
  set q : dB → ℝ := fun _ ↦ (Fintype.card dB : ℝ)⁻¹
  have hσA : σA.PosSemidef := (posSemidef_pureStateProjector ψ).partialTraceRight
  have hint_ij (I J : Fin k → dA) : Integrable (fun U : Matrix.unitaryGroup dB ℂ ↦
      unnormalizedProjectedMoment q (scrambledBipartiteState U.1 ψ) k I J)
      (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) := by
    simp_rw [unnormalizedProjectedMoment_apply]
    exact integrable_finsetSum _ fun z _ ↦
      (integrable_scrambled_condBlockProjector ψ z k I J).const_mul _
  have hintC : Integrable (fun U : Matrix.unitaryGroup dB ℂ ↦
      (unnormalizedProjectedMoment q (scrambledBipartiteState U.1 ψ) k * M).trace)
      (TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun I _ ↦
      integrable_finsetSum _ fun J _ ↦ (hint_ij I J).mul_const (M J I)
  have hC : ∫ U : Matrix.unitaryGroup dB ℂ,
      (unnormalizedProjectedMoment q (scrambledBipartiteState U.1 ψ) k * M).trace
      ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) =
      ((Matrix.of fun I J : Fin k → dA ↦ ∫ U : Matrix.unitaryGroup dB ℂ,
        unnormalizedProjectedMoment q (scrambledBipartiteState U.1 ψ) k I J
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)) * M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [integral_finsetSum _ fun I _ ↦
      integrable_finsetSum _ fun J _ ↦ (hint_ij I J).mul_const (M J I)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum _ fun J _ ↦ (hint_ij I J).mul_const (M J I)]
    exact Finset.sum_congr rfl fun J _ ↦ integral_mul_const _ _
  have hre : ∫ U : Matrix.unitaryGroup dB ℂ,
      (unnormalizedProjectedMoment q (scrambledBipartiteState U.1 ψ) k * M).trace.re
      ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) =
      (∫ U : Matrix.unitaryGroup dB ℂ,
        (unnormalizedProjectedMoment q (scrambledBipartiteState U.1 ψ) k * M).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)).re :=
    Complex.reCLM.integral_comp_comm hintC
  have hcomm : Matrix.haarStateMoment dA k * tensorPower k σA =
      tensorPower k σA * Matrix.haarStateMoment dA k := by
    rw [Matrix.haarStateMoment_def, Matrix.smul_mul, Matrix.mul_smul, tensorPower_def,
      Matrix.commute_symSubspaceProj_piKronecker]
  have hDA_ne : (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k).ne'
  rw [hre, hC, integral_haar_scrambled_unnormalizedProjectedMoment ψ k,
    show M = ((Fintype.card dA : ℂ) ^ k) • (tensorPower k σA * Matrix.haarStateMoment dA k) from
      unnormalizedScroogeMoment_eq_mul_haarStateMoment hσA k,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc (tensorPower k σA), ← Matrix.mul_assoc (Matrix.haarStateMoment dA k),
    hcomm, Matrix.mul_assoc (tensorPower k σA), Matrix.haarStateMoment_mul_self,
    ← Matrix.mul_assoc, tensorPower_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    show ((((Fintype.card dB : ℂ) ^ k * (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ)) /
        (Matrix.symSubspaceDim (Fintype.card dB) k : ℂ)) * (Fintype.card dA : ℂ) ^ k *
        (Matrix.symSubspaceDim (Fintype.card dA) k : ℂ)⁻¹) =
      ((((Fintype.card dB : ℝ) ^ k * (Fintype.card dA : ℝ) ^ k /
        (Matrix.symSubspaceDim (Fintype.card dB) k : ℝ) : ℝ)) : ℂ) by
      push_cast; field_simp [hDA_ne],
    smul_eq_mul, Complex.re_ofReal_mul]

private lemma normalizedSquaredState_props {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (hne : σ ≠ 0) :
    let τ := (((hsNorm σ ^ 2)⁻¹ : ℝ) : ℂ) • (σ * σ)
    τ.IsDensityMatrix ∧ hsNorm τ = Matrix.schattenNorm 4 σ ^ 2 / hsNorm σ ^ 2 := by
  have hH := hσ.isHermitian
  have hpos : 0 < hsNorm σ := (hsNorm_nonneg σ).lt_of_ne' (mt hsNorm_eq_zero_iff.mp hne)
  have hsq_psd : (σ * σ).PosSemidef := by
    simpa [hH.eq] using Matrix.posSemidef_conjTranspose_mul_self σ
  set c : ℝ := (hsNorm σ ^ 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (pow_pos hpos 2)
  set τ : Matrix d d ℂ := (c : ℂ) • (σ * σ)
  have hτ_psd : τ.PosSemidef := hsq_psd.smul (Complex.nonneg_iff.mpr ⟨hc_pos.le, rfl⟩)
  have htr_sq : (σ * σ).trace = ((hsNorm σ ^ 2 : ℝ) : ℂ) := by
    rw [hsNorm_sq_of_isHermitian hH]
    exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp hsq_psd.trace_nonneg).2.symm])
  have hτ_dm : τ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hτ_psd, by
      rw [Matrix.trace_smul, htr_sq, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (pow_pos hpos 2).ne', Complex.ofReal_one]⟩
  have hτ_hs : hsNorm τ = Matrix.schattenNorm 4 σ ^ 2 / hsNorm σ ^ 2 := by
    rw [hsNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_eq_inv_mul]
    congr 1
    have h4 : hsNorm (σ * σ) ^ 2 = (Matrix.schattenNorm 4 σ ^ 2) ^ 2 := by
      rw [hsNorm_sq_of_isHermitian hsq_psd.isHermitian,
        show (σ * σ) * (σ * σ) = σ ^ 4 by simp [pow_succ, Matrix.mul_assoc],
        ← schattenNorm_four_pow_four_of_posSemidef hσ]; ring
    nlinarith [hsNorm_nonneg (σ * σ), sq_nonneg (Matrix.schattenNorm 4 σ)]
  exact ⟨hτ_dm, hτ_hs⟩

/-- Permutation-sum lower bound for `(σ * σ)^{⊗ k}` of a nonzero PSD matrix `σ`. -/
theorem sum_re_trace_replicaPerm_mul_tensorPower_sq_ge {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (hne : σ ≠ 0) (k : ℕ) :
    hsNorm σ ^ (2 * k) *
        (1 + (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σ ^ 4 / hsNorm σ ^ 4)) ≤
      ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k (σ * σ)).trace).re := by
  obtain ⟨hτ_dm, hτ_hs⟩ := normalizedSquaredState_props hσ hne
  set τ := (((hsNorm σ ^ 2)⁻¹ : ℝ) : ℂ) • (σ * σ)
  have hpos2 : 0 < hsNorm σ ^ 2 :=
    pow_pos ((hsNorm_nonneg σ).lt_of_ne' (mt hsNorm_eq_zero_iff.mp hne)) 2
  have hσ2 : σ * σ = ((hsNorm σ ^ 2 : ℝ) : ℂ) • τ := by
    simp only [τ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos2.ne',
      Complex.ofReal_one, one_smul]
  have hsum : (∑ π : Equiv.Perm (Fin k),
      ((Matrix.replicaPerm (d := d) π * tensorPower k (σ * σ)).trace).re) =
      hsNorm σ ^ (2 * k) * ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k τ).trace).re := by
    rw [hσ2, tensorPower_smul, ← Complex.ofReal_pow, ← pow_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hsNorm_nonneg σ) _)
  simpa only [hτ_hs, div_pow, ← pow_mul] using sum_re_trace_replicaPerm_mul_tensorPower_ge hτ_dm k

/-- Permutation-sum upper bound for `(σ * σ)^{⊗ k}` when `\binom{k}{2} ‖σ‖_4^2 / ‖σ‖_2^2 < 1`. -/
theorem sum_re_trace_replicaPerm_mul_tensorPower_sq_le {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (hne : σ ≠ 0) (k : ℕ)
    (hlow : (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σ ^ 2 / hsNorm σ ^ 2) < 1) :
    ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k (σ * σ)).trace).re ≤
      hsNorm σ ^ (2 * k) *
        (1 + (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σ ^ 4 / hsNorm σ ^ 4) /
          (1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σ ^ 2 / hsNorm σ ^ 2))) := by
  obtain ⟨hτ_dm, hτ_hs⟩ := normalizedSquaredState_props hσ hne
  set τ := (((hsNorm σ ^ 2)⁻¹ : ℝ) : ℂ) • (σ * σ)
  have hpos2 : 0 < hsNorm σ ^ 2 :=
    pow_pos ((hsNorm_nonneg σ).lt_of_ne' (mt hsNorm_eq_zero_iff.mp hne)) 2
  have hσ2 : σ * σ = ((hsNorm σ ^ 2 : ℝ) : ℂ) • τ := by
    simp only [τ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos2.ne',
      Complex.ofReal_one, one_smul]
  have hsum : (∑ π : Equiv.Perm (Fin k),
      ((Matrix.replicaPerm (d := d) π * tensorPower k (σ * σ)).trace).re) =
      hsNorm σ ^ (2 * k) * ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k τ).trace).re := by
    rw [hσ2, tensorPower_smul, ← Complex.ofReal_pow, ← pow_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hsNorm_nonneg σ) _)
  have hsmall : (Nat.choose k 2 : ℝ) * hsNorm τ < 1 := by rwa [hτ_hs]
  simpa only [hτ_hs, div_pow, ← pow_mul] using
    sum_re_trace_replicaPerm_mul_tensorPower_le hτ_dm k hsmall

private lemma factorial_mul_symSubspaceDim_mul_re_trace_haarStateMoment {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] (X : Matrix d d ℂ) (k : ℕ) :
    (k.factorial * Matrix.symSubspaceDim (Fintype.card d) k : ℝ) *
        (tensorPower k X * Matrix.haarStateMoment d k).trace.re =
      ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k X).trace).re := by
  rw [Matrix.haarStateMoment_def, Matrix.symSubspaceProj_def, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
    smul_eq_mul, show ((Matrix.symSubspaceDim (Fintype.card d) k : ℂ)⁻¹ *
      ((k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k),
        (tensorPower k X * Matrix.replicaPerm (d := d) π).trace)).re =
      (k.factorial * Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin k),
          ((Matrix.replicaPerm (d := d) π * tensorPower k X).trace).re by
    rw [← mul_assoc, ← mul_inv, mul_comm (Matrix.symSubspaceDim (Fintype.card d) k : ℂ),
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.trace_mul_comm]),
    mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k).ne'))]

/-- Lower bound on `k! D_{A,k} Re Tr((σA * σA)^{⊗ k} ρ_{Haar,A}^{(k)})` for nonzero PSD `σA`. -/
theorem re_trace_tensorPower_sq_mul_haarStateMoment_ge {dA : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] {σA : Matrix dA dA ℂ}
    (hσ : σA.PosSemidef) (hne : σA ≠ 0) (k : ℕ) :
    hsNorm σA ^ (2 * k) *
        (1 + (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4)) ≤
      (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
        (tensorPower k (σA * σA) * Matrix.haarStateMoment dA k).trace.re := by
  rw [factorial_mul_symSubspaceDim_mul_re_trace_haarStateMoment]
  exact sum_re_trace_replicaPerm_mul_tensorPower_sq_ge hσ hne k

/-- Upper bound on `k! D_{A,k} Re Tr((σA * σA)^{⊗ k} ρ_{Haar,A}^{(k)})` in the low-4-norm regime.
-/
theorem re_trace_tensorPower_sq_mul_haarStateMoment_le {dA : Type*}
    [Fintype dA] [DecidableEq dA] [Nonempty dA] {σA : Matrix dA dA ℂ}
    (hσ : σA.PosSemidef) (hne : σA ≠ 0) (k : ℕ)
    (hlow : (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2) < 1) :
    (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
        (tensorPower k (σA * σA) * Matrix.haarStateMoment dA k).trace.re ≤
      hsNorm σA ^ (2 * k) *
        (1 + (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) /
          (1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2))) := by
  rw [factorial_mul_symSubspaceDim_mul_re_trace_haarStateMoment]
  exact sum_re_trace_replicaPerm_mul_tensorPower_sq_le hσ hne k hlow

end UnnormalizedProjectedMoments

/-! ### 3. Haar moments of `projOutcomeProb` and Cauchy–Schwarz bound for `E_U[(∑_z p_z^k)^2]` -/

section OutcomeProbMoments

private lemma continuous_scrambled_projOutcomeProb {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] (ψ : dA × dB → ℂ) (z : dB) :
    Continuous (fun U : Matrix.unitaryGroup dB ℂ ↦
      projOutcomeProb (scrambledBipartiteState U.1 ψ) z) := by
  simp_rw [projOutcomeProb_def, scrambledBipartiteState_apply]
  exact continuous_finsetSum _ fun _ _ ↦
    ((continuous_norm.comp (continuous_finsetSum _ fun b _ ↦
      (continuous_unitary_entry z b).mul continuous_const)).pow 2)

/-- Exact `l`-th Haar moment of the Born outcome probability `p_z` on scrambled states. -/
theorem integral_haar_scrambled_projOutcomeProb_pow {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    (ψ : dA × dB → ℂ) (z : dB) (l : ℕ) :
    ∫ U : Matrix.unitaryGroup dB ℂ,
        projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ l
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) =
      (tensorPower l ((pureStateProjector ψ).partialTraceLeft) *
        Matrix.haarStateMoment dB l).trace.re := by
  set σB := (pureStateProjector ψ).partialTraceLeft
  have hσB : σB.IsHermitian := (posSemidef_pureStateProjector ψ).partialTraceLeft.isHermitian
  let ez : sphere (0 : EuclideanSpace ℂ dB) 1 := ⟨EuclideanSpace.single z 1, by simp⟩
  let f : sphere (0 : EuclideanSpace ℂ dB) 1 → ℝ := fun φ ↦ scroogeOverlap σB φ.val.ofLp ^ l
  have hf : Continuous f := by
    have hcont_ov : Continuous
        (fun φ : sphere (0 : EuclideanSpace ℂ dB) 1 ↦ scroogeOverlap σB φ.val.ofLp) := by
      rw [show (fun φ : sphere (0 : EuclideanSpace ℂ dB) 1 ↦ scroogeOverlap σB φ.val.ofLp) =
          fun φ ↦ (∑ i : dB, star (φ.val i) * ∑ j : dB, σB i j * φ.val j).re from
        funext fun φ ↦ by simp [scroogeOverlap_def, dotProduct, Matrix.mulVec]]
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
        (continuous_star.comp ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)).mul
          (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val))
    exact hcont_ov.pow l
  rw [← Matrix.integral_unitaryGroup_inv]
  have hinv_eq (U : Matrix.unitaryGroup dB ℂ) :
      projOutcomeProb (scrambledBipartiteState (U⁻¹ : Matrix.unitaryGroup dB ℂ).1 ψ) z ^ l =
        f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • ez) := by
    have hp : projOutcomeProb (scrambledBipartiteState (U⁻¹ : Matrix.unitaryGroup dB ℂ).1 ψ) z =
        scroogeOverlap σB (Matrix.UnitaryGroup.toLinearIsometryEquiv U • ez).val.ofLp := by
      have hdiag (Φ : dA × dB → ℂ) :
          ((pureStateProjector Φ).partialTraceLeft z z).re = projOutcomeProb Φ z := by
        simp only [Matrix.partialTraceLeft_apply, pureStateProjector_apply, projOutcomeProb_def,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun iA _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← hdiag, partialTraceLeft_scrambledBipartiteState, scroogeOverlap_def]
      refine congrArg Complex.re ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul, ez, unitary_smul_single_apply,
        unitary_inv_entry, star_star]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    simp only [f, hp]
  simp_rw [hinv_eq]
  rw [Matrix.integral_unitaryGroup_apply_eq_uniformSphereMeasure ez hf]
  exact integral_scroogeOverlap_pow hσB l

/-- Lower bound on the `l`-th Haar moment of `projOutcomeProb` for a normalized state `ψ`. -/
theorem integral_haar_scrambled_projOutcomeProb_pow_ge {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (z : dB) (l : ℕ) :
    1 + (Nat.choose l 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2 ≤
      (l.factorial * Matrix.symSubspaceDim (Fintype.card dB) l : ℝ) *
        ∫ U : Matrix.unitaryGroup dB ℂ,
          projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ l
          ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) := by
  have hσB := isDensityMatrix_partialTraceLeft_pureStateProjector hψ
  rw [integral_haar_scrambled_projOutcomeProb_pow,
    ← integral_scroogeOverlap_pow (Matrix.isDensityMatrix_iff.mp hσB).1.isHermitian l,
    ← hsNorm_partialTraceLeft_eq_partialTraceRight ψ]
  exact scroogeOverlap_moment_lower_bound hσB l

/-- Upper bound on the `l`-th Haar moment of `projOutcomeProb` when `\binom{l}{2} ‖σA‖_2 < 1`. -/
theorem integral_haar_scrambled_projOutcomeProb_pow_le {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) (z : dB) (l : ℕ)
    (hsmall : (Nat.choose l 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) < 1) :
    (l.factorial * Matrix.symSubspaceDim (Fintype.card dB) l : ℝ) *
        ∫ U : Matrix.unitaryGroup dB ℂ,
          projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ l
          ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) ≤
      1 + (Nat.choose l 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        (1 - (Nat.choose l 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight)) := by
  have hσB := isDensityMatrix_partialTraceLeft_pureStateProjector hψ
  rw [integral_haar_scrambled_projOutcomeProb_pow,
    ← integral_scroogeOverlap_pow (Matrix.isDensityMatrix_iff.mp hσB).1.isHermitian l,
    ← hsNorm_partialTraceLeft_eq_partialTraceRight ψ]
  exact scroogeOverlap_moment_upper_bound hσB l
    (by rwa [hsNorm_partialTraceLeft_eq_partialTraceRight ψ])

/-- Cauchy–Schwarz upper bound on `|dB|^{2k - 2} E_U[(∑_z p_z^k)^2]` for `k ≥ 1`. -/
theorem integral_haar_scrambled_sq_sum_projOutcomeProb_pow_le {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : (Nat.choose (2 * k) 2 : ℝ) *
      hsNorm ((pureStateProjector ψ).partialTraceRight) < 1) :
    (Fintype.card dB : ℝ) ^ (2 * k - 2) *
        ∫ U : Matrix.unitaryGroup dB ℂ,
          (∑ z : dB, projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ k) ^ 2
          ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) ≤
      1 + (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        (1 - (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight)) := by
  set μU := TauCeti.haarProb (Matrix.unitaryGroup dB ℂ)
  have hint_sq : Integrable (fun U : Matrix.unitaryGroup dB ℂ ↦
      (∑ z : dB, projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ k) ^ 2) μU :=
    TauCeti.integrable_continuousMap (Matrix.unitaryGroup dB ℂ)
      ⟨_, (continuous_finsetSum _ fun z _ ↦
        (continuous_scrambled_projOutcomeProb ψ z).pow k).pow 2⟩
  have hint_2k (z : dB) : Integrable (fun U : Matrix.unitaryGroup dB ℂ ↦
      projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ (2 * k)) μU :=
    TauCeti.integrable_continuousMap (Matrix.unitaryGroup dB ℂ)
      ⟨_, (continuous_scrambled_projOutcomeProb ψ z).pow (2 * k)⟩
  have hcs (U : Matrix.unitaryGroup dB ℂ) :
      (∑ z : dB, projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ k) ^ 2 ≤
        (Fintype.card dB : ℝ) *
          ∑ z : dB, projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ (2 * k) := by
    simpa only [Finset.card_univ, ← pow_mul, mul_comm k 2] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset dB))
        (f := fun z ↦ projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ k)
  have hint_rhs : Integrable (fun U : Matrix.unitaryGroup dB ℂ ↦
      (Fintype.card dB : ℝ) *
        ∑ z : dB, projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ (2 * k)) μU :=
    (integrable_finsetSum _ fun z _ ↦ hint_2k z).const_mul _
  have hstep1 : ∫ U : Matrix.unitaryGroup dB ℂ,
      (∑ z : dB, projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ k) ^ 2 ∂μU ≤
      (Fintype.card dB : ℝ) * ∑ z : dB,
        ∫ U : Matrix.unitaryGroup dB ℂ,
          projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ (2 * k) ∂μU :=
    (integral_mono hint_sq hint_rhs hcs).trans_eq <| by
      rw [integral_const_mul, integral_finsetSum _ fun z _ ↦ hint_2k z]
  have hpow_le : (Fintype.card dB : ℝ) ^ (2 * k) ≤
      ((2 * k).factorial * Matrix.symSubspaceDim (Fintype.card dB) (2 * k) : ℝ) := by
    exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card dB) (2 * k)
  have hz_bound (z : dB) :
      (Fintype.card dB : ℝ) ^ (2 * k) *
        ∫ U : Matrix.unitaryGroup dB ℂ,
          projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ (2 * k) ∂μU ≤
        1 + (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2 /
          (1 - (Nat.choose (2 * k) 2 : ℝ) *
            hsNorm ((pureStateProjector ψ).partialTraceRight)) :=
    (mul_le_mul_of_nonneg_right hpow_le
      (integral_nonneg fun U ↦ pow_nonneg (projOutcomeProb_nonneg _ z) _)).trans
      (integral_haar_scrambled_projOutcomeProb_pow_le hψ z (2 * k) hsmall)
  calc (Fintype.card dB : ℝ) ^ (2 * k - 2) *
        ∫ U : Matrix.unitaryGroup dB ℂ,
          (∑ z : dB, projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ k) ^ 2 ∂μU
      ≤ (Fintype.card dB : ℝ) ^ (2 * k - 2) *
          ((Fintype.card dB : ℝ) * ∑ z : dB,
            ∫ U : Matrix.unitaryGroup dB ℂ,
              projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ (2 * k) ∂μU) :=
        mul_le_mul_of_nonneg_left hstep1 (pow_nonneg (Nat.cast_nonneg _) _)
    _ = ((Fintype.card dB : ℝ))⁻¹ * ∑ z : dB,
          ((Fintype.card dB : ℝ) ^ (2 * k) *
            ∫ U : Matrix.unitaryGroup dB ℂ,
              projOutcomeProb (scrambledBipartiteState U.1 ψ) z ^ (2 * k) ∂μU) := by
        have hDB_ne : (Fintype.card dB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
        congr 1
        have hexp : (Fintype.card dB : ℝ) ^ (2 * k) =
            (Fintype.card dB : ℝ) ^ (2 * k - 2) * (Fintype.card dB : ℝ) *
              (Fintype.card dB : ℝ) := by
          conv_lhs => rw [show 2 * k = (2 * k - 2) + 2 by omega, pow_add, sq]
          ring
        rw [hexp]; field_simp [hDB_ne]
    _ ≤ ((Fintype.card dB : ℝ))⁻¹ * ∑ _ : dB,
          (1 + (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2 /
            (1 - (Nat.choose (2 * k) 2 : ℝ) *
              hsNorm ((pureStateProjector ψ).partialTraceRight))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hz_bound z)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 + (Nat.choose (2 * k) 2 : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2 /
          (1 - (Nat.choose (2 * k) 2 : ℝ) *
            hsNorm ((pureStateProjector ψ).partialTraceRight)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end OutcomeProbMoments

/-! ### 4. Weingarten `k`-copy overlap bound (`lemma:unnormalized_overlaps`) -/

section WeingartenOverlapBound

private def twoBlockEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  (finSumFinEquiv (m := k) (n := k)).trans (finCongr (two_mul k).symm)

private def blockSwap (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  (twoBlockEquiv k).symm.trans ((Equiv.sumComm (Fin k) (Fin k)).trans (twoBlockEquiv k))

private def blockDiagPerm {k : ℕ} (χ₁ χ₂ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) :=
  (twoBlockEquiv k).symm.trans ((Equiv.sumCongr χ₁ χ₂).trans (twoBlockEquiv k))

private lemma blockSwap_mul_self (k : ℕ) : blockSwap k * blockSwap k = 1 := by
  ext r; obtain ⟨x, rfl⟩ := (twoBlockEquiv k).surjective r; cases x <;> simp [blockSwap]

private lemma blockSwap_inv (k : ℕ) : (blockSwap k)⁻¹ = blockSwap k :=
  inv_eq_iff_mul_eq_one.mpr (blockSwap_mul_self k)

private lemma blockDiagPerm_inv {k : ℕ} (χ₁ χ₂ : Equiv.Perm (Fin k)) :
    (blockDiagPerm χ₁ χ₂)⁻¹ = blockDiagPerm χ₁⁻¹ χ₂⁻¹ := by
  refine inv_eq_iff_mul_eq_one.mpr ?_
  ext r; obtain ⟨x, rfl⟩ := (twoBlockEquiv k).surjective r; cases x <;> simp [blockDiagPerm]

private lemma blockDiagPerm_mul_blockSwap_injective (k : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) ↦
      blockDiagPerm p.1 p.2 * blockSwap k) := by
  rintro ⟨χ₁, χ₂⟩ ⟨η₁, η₂⟩ h
  have hd : blockDiagPerm χ₁ χ₂ = blockDiagPerm η₁ η₂ := by
    simpa [mul_assoc, blockSwap_mul_self] using congrArg (· * blockSwap k) h
  refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun i ↦ ?_)
  · simpa [blockDiagPerm] using
      congrArg (fun π ↦ (twoBlockEquiv k).symm (π (twoBlockEquiv k (Sum.inl i)))) hd
  · simpa [blockDiagPerm] using
      congrArg (fun π ↦ (twoBlockEquiv k).symm (π (twoBlockEquiv k (Sum.inr i)))) hd

private def twoBlockTuple {dB : Type*} (k : ℕ) (a b : dB) : Fin (2 * k) → dB :=
  fun r ↦ Sum.elim (fun _ ↦ a) (fun _ ↦ b) ((twoBlockEquiv k).symm r)

private lemma twoBlockTuple_comp_iff {dB : Type*} {z z' : dB} (hzz' : z ≠ z') (k : ℕ)
    (χ : Equiv.Perm (Fin (2 * k))) :
    ((fun r ↦ twoBlockTuple k z' z (χ r)) = twoBlockTuple k z z') ↔
      ∃ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        χ = blockDiagPerm p.1 p.2 * blockSwap k := by
  constructor
  · intro hχ
    let σ : Equiv.Perm (Fin (2 * k)) := χ * blockSwap k
    let g : Equiv.Perm (Fin k ⊕ Fin k) :=
      (twoBlockEquiv k).trans (σ.trans (twoBlockEquiv k).symm)
    have hg_apply (x : Fin k ⊕ Fin k) :
        twoBlockEquiv k (g x) = χ (blockSwap k (twoBlockEquiv k x)) := by simp [g, σ]
    have hL (i : Fin k) : ∃ j : Fin k, g (Sum.inl i) = Sum.inl j := by
      rcases hg_i : g (Sum.inl i) with j | j
      · exact ⟨j, rfl⟩
      · have hval := congrFun hχ (blockSwap k (twoBlockEquiv k (Sum.inl i)))
        rw [← hg_apply (Sum.inl i), hg_i] at hval
        exact (hzz' (by simpa [twoBlockTuple, blockSwap] using hval)).elim
    have hR (i : Fin k) : ∃ j : Fin k, g (Sum.inr i) = Sum.inr j := by
      rcases hg_i : g (Sum.inr i) with j | j
      · have hval := congrFun hχ (blockSwap k (twoBlockEquiv k (Sum.inr i)))
        rw [← hg_apply (Sum.inr i), hg_i] at hval
        exact (hzz' (by simpa [twoBlockTuple, blockSwap] using hval.symm)).elim
      · exact ⟨j, rfl⟩
    let proj : Fin k ⊕ Fin k → Fin k := fun x ↦ Sum.elim id id x
    let f₁ : Fin k → Fin k := fun i ↦ proj (g (Sum.inl i))
    let f₂ : Fin k → Fin k := fun i ↦ proj (g (Sum.inr i))
    have hf₁_eq (i : Fin k) : Sum.inl (f₁ i) = g (Sum.inl i) := by
      obtain ⟨j, hj⟩ := hL i; simp [f₁, proj, hj]
    have hf₂_eq (i : Fin k) : Sum.inr (f₂ i) = g (Sum.inr i) := by
      obtain ⟨j, hj⟩ := hR i; simp [f₂, proj, hj]
    have hf₁_inj : Function.Injective f₁ := fun i₁ i₂ h ↦
      Sum.inl_injective (g.injective (by rw [← hf₁_eq, ← hf₁_eq, h]))
    have hf₂_inj : Function.Injective f₂ := fun i₁ i₂ h ↦
      Sum.inr_injective (g.injective (by rw [← hf₂_eq, ← hf₂_eq, h]))
    let χ₁ : Equiv.Perm (Fin k) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
    let χ₂ : Equiv.Perm (Fin k) := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
    refine ⟨(χ₁, χ₂), ?_⟩
    have hσ_eq : σ = blockDiagPerm χ₁ χ₂ := Equiv.ext fun r ↦ by
      obtain ⟨x, rfl⟩ := (twoBlockEquiv k).surjective r
      have hg_eq : g x = Equiv.sumCongr χ₁ χ₂ x := by
        cases x with
        | inl i => simpa [χ₁] using (hf₁_eq i).symm
        | inr i => simpa [χ₂] using (hf₂_eq i).symm
      simpa [g, blockDiagPerm] using congrArg (twoBlockEquiv k) hg_eq
    calc χ = σ * blockSwap k := by simp [σ, mul_assoc, blockSwap_mul_self]
      _ = blockDiagPerm χ₁ χ₂ * blockSwap k := by rw [hσ_eq]
  · rintro ⟨⟨χ₁, χ₂⟩, rfl⟩
    funext r; obtain ⟨x, rfl⟩ := (twoBlockEquiv k).surjective r
    cases x <;> simp [twoBlockTuple, blockDiagPerm, blockSwap]

private lemma trace_tensorPower_mul_blockDiagPerm_swap {dB : Type*} [Fintype dB] [DecidableEq dB]
    (σB : Matrix dB dB ℂ) {k : ℕ} (χ₁ χ₂ : Equiv.Perm (Fin k)) :
    (tensorPower (2 * k) σB *
        (Matrix.replicaPerm (d := dB) (blockDiagPerm χ₁ χ₂ * blockSwap k))ᴴ).trace =
      (Matrix.replicaPerm (d := dB) (χ₂⁻¹ * χ₁⁻¹) * tensorPower k (σB * σB)).trace := by
  set α := χ₁⁻¹; set β := χ₂⁻¹
  set π₀ : Equiv.Perm (Fin (2 * k)) := blockSwap k * blockDiagPerm α β
  have hinv : (blockDiagPerm χ₁ χ₂ * blockSwap k)⁻¹ = π₀ := by
    rw [mul_inv_rev, blockSwap_inv, blockDiagPerm_inv]
  let eFun : (Fin k → dB) × (Fin k → dB) ≃ (Fin (2 * k) → dB) :=
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) dB).symm.trans
      (Equiv.arrowCongr (twoBlockEquiv k) (Equiv.refl dB))
  rw [Matrix.conjTranspose_replicaPerm, hinv, Matrix.trace_mul_comm, tensorPower_def,
    Matrix.trace_replicaPerm_mul_piKronecker, ← Equiv.sum_comp eFun, Fintype.sum_prod_type]
  have hinner (K₁ K₂ : Fin k → dB) :
      (∏ r : Fin (2 * k), σB (eFun (K₁, K₂) (π₀ r)) (eFun (K₁, K₂) r)) =
        (∏ j : Fin k, σB (K₁ (β j)) (K₂ j) * σB (K₂ j) (K₁ (α⁻¹ j))) := by
    rw [← Equiv.prod_comp (twoBlockEquiv k), Fintype.prod_sum_type]
    have h1 : (∏ i : Fin k,
        σB (eFun (K₁, K₂) (π₀ (twoBlockEquiv k (Sum.inl i))))
          (eFun (K₁, K₂) (twoBlockEquiv k (Sum.inl i)))) =
        ∏ j : Fin k, σB (K₂ j) (K₁ (α⁻¹ j)) := by
      have hs : (∏ i : Fin k,
          σB (eFun (K₁, K₂) (π₀ (twoBlockEquiv k (Sum.inl i))))
            (eFun (K₁, K₂) (twoBlockEquiv k (Sum.inl i)))) =
          ∏ i : Fin k, σB (K₂ (α i)) (K₁ i) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [eFun, π₀, blockDiagPerm, blockSwap]
      rw [hs, ← Equiv.prod_comp α⁻¹]; exact Finset.prod_congr rfl fun j _ ↦ by simp
    have h2 : (∏ j : Fin k,
        σB (eFun (K₁, K₂) (π₀ (twoBlockEquiv k (Sum.inr j))))
          (eFun (K₁, K₂) (twoBlockEquiv k (Sum.inr j)))) =
        ∏ j : Fin k, σB (K₁ (β j)) (K₂ j) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [eFun, π₀, blockDiagPerm, blockSwap]
    rw [h1, h2, mul_comm, ← Finset.prod_mul_distrib]
  simp_rw [hinner]
  have hsumK₂ (K₁ : Fin k → dB) :
      (∑ K₂ : Fin k → dB, ∏ j : Fin k, σB (K₁ (β j)) (K₂ j) * σB (K₂ j) (K₁ (α⁻¹ j))) =
        ∏ m : Fin k, (σB * σB) (K₁ ((β * α) m)) (K₁ m) := by
    rw [← Fintype.prod_sum (fun (j : Fin k) (b : dB) ↦ σB (K₁ (β j)) b * σB b (K₁ (α⁻¹ j)))]
    have hmul : (∏ j : Fin k, ∑ b : dB, σB (K₁ (β j)) b * σB b (K₁ (α⁻¹ j))) =
        ∏ j : Fin k, (σB * σB) (K₁ (β j)) (K₁ (α⁻¹ j)) := by simp [Matrix.mul_apply]
    rw [hmul, ← Equiv.prod_comp α]; exact Finset.prod_congr rfl fun m _ ↦ by simp
  simp_rw [hsumK₂, tensorPower_def, Matrix.trace_replicaPerm_mul_piKronecker]

private lemma sum_trace_tensorPower_mul_blockDiagPerm_swap {dB : Type*} [Fintype dB]
    [DecidableEq dB] (σB : Matrix dB dB ℂ) (k : ℕ) :
    (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      (tensorPower (2 * k) σB *
        (Matrix.replicaPerm (d := dB) (blockDiagPerm p.1 p.2 * blockSwap k))ᴴ).trace) =
      (k.factorial : ℂ) * ∑ η : Equiv.Perm (Fin k),
        (Matrix.replicaPerm (d := dB) η * tensorPower k (σB * σB)).trace := by
  rw [Fintype.sum_prod_type]; simp_rw [trace_tensorPower_mul_blockDiagPerm_swap]
  have hinner (χ₁ : Equiv.Perm (Fin k)) :
      (∑ χ₂ : Equiv.Perm (Fin k),
        (Matrix.replicaPerm (d := dB) (χ₂⁻¹ * χ₁⁻¹) * tensorPower k (σB * σB)).trace) =
        ∑ η : Equiv.Perm (Fin k),
          (Matrix.replicaPerm (d := dB) η * tensorPower k (σB * σB)).trace := by
    let e := (Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulLeft χ₁⁻¹)
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [e, mul_assoc]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]

private def matrixApplyCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun M ↦ by
    change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j

private lemma haarTensorTwirl_apply {d : Type*} [Fintype d] [DecidableEq d] (m : ℕ)
    (O : Matrix (Fin m → d) (Fin m → d) ℂ) (I₁ I₂ : Fin m → d) :
    Matrix.haarTensorTwirl m O I₁ I₂ =
      ∫ U : Matrix.unitaryGroup d ℂ,
        (Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix d d ℂ)) * O *
          (Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix d d ℂ)))ᴴ) I₁ I₂
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
  rw [Matrix.haarTensorTwirl_def]
  exact ((matrixApplyCLM I₁ I₂).integral_comp_comm
    (Matrix.integrable_unitaryGroup_piKronecker_conj m O)).symm

private lemma trace_single_mul {m : Type*} [Fintype m] [DecidableEq m] (i j : m)
    (A : Matrix m m ℂ) : (Matrix.single i j (1 : ℂ) * A).trace = A j i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- **Weingarten `k`-Copy Overlap Bound.** For any normalized bipartite state `ψ`, distinct
outcomes `z ≠ z'`, `4 \binom{2k}{2} ≤ |dB|`, and `\binom{k}{2} ‖σA‖_4^2 / ‖σA‖_2^2 < 1`,
the `2k`-th Haar moment of `|⟨ψ̃_z | ψ̃_{z'}⟩|` satisfies the explicit Weingarten bound. -/
theorem integral_haar_scrambled_overlap_pow_le {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    {z z' : dB} (hzz' : z ≠ z') (k : ℕ)
    (hDB : 4 * (Nat.choose (2 * k) 2 : ℝ) ≤ (Fintype.card dB : ℝ))
    (hlow : (Nat.choose k 2 : ℝ) *
      (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 2 /
        hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2) < 1) :
    ∫ U : Matrix.unitaryGroup dB ℂ,
        ‖dotProduct (star (condStateVec (scrambledBipartiteState U.1 ψ) z))
          (condStateVec (scrambledBipartiteState U.1 ψ) z')‖ ^ (2 * k)
        ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) ≤
      ((k.factorial : ℝ) * hsNorm ((pureStateProjector ψ).partialTraceRight) ^ (2 * k) /
          (Fintype.card dB : ℝ) ^ (2 * k)) *
        (1 + 8 * ((Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ)) ^ 2) *
        (1 + (Nat.choose k 2 : ℝ) *
          (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 4 /
            hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 4) /
          (1 - (Nat.choose k 2 : ℝ) *
            (Matrix.schattenNorm 4 ((pureStateProjector ψ).partialTraceRight) ^ 2 /
              hsNorm ((pureStateProjector ψ).partialTraceRight) ^ 2))) +
      (k.factorial : ℝ) ^ 2 * (4 * (Nat.choose (2 * k) 2 : ℝ)) /
        (Fintype.card dB : ℝ) ^ (2 * k + 1) := by
  set σA := (pureStateProjector ψ).partialTraceRight
  set σB := (pureStateProjector ψ).partialTraceLeft
  have hσB_dm : σB.IsDensityMatrix := isDensityMatrix_partialTraceLeft_pureStateProjector hψ
  have hσB_psd : σB.PosSemidef := (Matrix.isDensityMatrix_iff.mp hσB_dm).1
  have hσB_ne : σB ≠ 0 := fun h0 ↦
    (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h0] using (Matrix.isDensityMatrix_iff.mp hσB_dm).2)
  let I₁ : Fin (2 * k) → dB := twoBlockTuple k z' z
  let I₂ : Fin (2 * k) → dB := twoBlockTuple k z z'
  have hov_eq (U : Matrix.unitaryGroup dB ℂ) :
      dotProduct (star (condStateVec (scrambledBipartiteState U.1 ψ) z))
          (condStateVec (scrambledBipartiteState U.1 ψ) z') = (U.1 * σB * U.1ᴴ) z' z := by
    rw [← partialTraceLeft_scrambledBipartiteState U.1 ψ]
    simp only [dotProduct, Pi.star_apply, condStateVec_apply, Matrix.partialTraceLeft_apply,
      pureStateProjector_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hpt_twirl (U : Matrix.unitaryGroup dB ℂ) :
      ((‖dotProduct (star (condStateVec (scrambledBipartiteState U.1 ψ) z))
          (condStateVec (scrambledBipartiteState U.1 ψ) z')‖ ^ (2 * k) : ℝ) : ℂ) =
        (Matrix.piKronecker (fun _ : Fin (2 * k) ↦ U.1) * tensorPower (2 * k) σB *
          (Matrix.piKronecker (fun _ : Fin (2 * k) ↦ U.1))ᴴ) I₁ I₂ := by
    let X := U.1 * σB * U.1ᴴ
    have hXH : X.IsHermitian := (hσB_psd.mul_mul_conjTranspose_same U.1).isHermitian
    have hnorm2 : ((‖X z' z‖ ^ (2 * k) : ℝ) : ℂ) = (X z' z) ^ k * (X z z') ^ k := by
      have hsq : ((‖X z' z‖ ^ 2 : ℝ) : ℂ) = X z' z * X z z' := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj' (X z' z), ← Complex.star_def,
          show star (X z' z) = X z z' by rw [← Matrix.conjTranspose_apply, hXH.eq]]
      rw [pow_mul, Complex.ofReal_pow, hsq, mul_pow]
    have hprod : (tensorPower (2 * k) X) I₁ I₂ = (X z' z) ^ k * (X z z') ^ k := by
      rw [tensorPower_apply, ← Equiv.prod_comp (twoBlockEquiv k), Fintype.prod_sum_type]
      congr 1 <;> simp [I₁, I₂, twoBlockTuple]
    have hkr : Matrix.piKronecker (fun _ : Fin (2 * k) ↦ U.1) * tensorPower (2 * k) σB *
        (Matrix.piKronecker (fun _ : Fin (2 * k) ↦ U.1))ᴴ = tensorPower (2 * k) X := by
      rw [← tensorPower_def, tensorPower_conjTranspose, tensorPower_mul, tensorPower_mul]
    rw [hov_eq, hnorm2, ← hprod, hkr]
  have hint_eq : ((∫ U : Matrix.unitaryGroup dB ℂ,
      ‖dotProduct (star (condStateVec (scrambledBipartiteState U.1 ψ) z))
        (condStateVec (scrambledBipartiteState U.1 ψ) z')‖ ^ (2 * k)
      ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) : ℝ) : ℂ) =
      (Matrix.single I₂ I₁ (1 : ℂ) *
        Matrix.haarTensorTwirl (2 * k) (tensorPower (2 * k) σB)).trace := by
    rw [← integral_complex_ofReal]; simp_rw [hpt_twirl]
    rw [← haarTensorTwirl_apply, trace_single_mul]
  have hdet : IsUnit (Matrix.unitaryGramMatrix dB (2 * k)).det :=
    Matrix.isUnit_det_unitaryGramMatrix_of_lt_two
      ((Matrix.weingartenDefect_lt_one_iff Fintype.card_pos (2 * k)).mp
        ((Matrix.weingartenDefect_le_half Fintype.card_pos hDB).trans_lt (by norm_num)))
  let mapP : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → Equiv.Perm (Fin (2 * k)) :=
    fun p ↦ blockDiagPerm p.1 p.2 * blockSwap k
  let termWg (χ π : Equiv.Perm (Fin (2 * k))) : ℂ :=
    Matrix.weingartenFn dB (2 * k) (χ⁻¹ * π) *
      (tensorPower (2 * k) σB * (Matrix.replicaPerm (d := dB) π)ᴴ).trace
  have hwg_expand : (Matrix.single I₂ I₁ (1 : ℂ) *
      Matrix.haarTensorTwirl (2 * k) (tensorPower (2 * k) σB)).trace =
      ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ∑ π : Equiv.Perm (Fin (2 * k)), termWg (mapP p) π := by
    rw [Matrix.trace_mul_haarTensorTwirl_eq_sum_weingarten hdet]
    have hB_tr (χ : Equiv.Perm (Fin (2 * k))) :
        (Matrix.single I₂ I₁ (1 : ℂ) * Matrix.replicaPerm (d := dB) χ).trace =
          if (fun r ↦ I₁ (χ r)) = I₂ then 1 else 0 := by
      rw [trace_single_mul, Matrix.replicaPerm_apply]
    simp_rw [hB_tr, Matrix.weingartenMatrix_eq_weingartenFn hdet, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun p _ ↦ mapP p) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦
      blockDiagPerm_mul_blockSwap_injective k h) (fun χ hχ ↦ ?_) (fun _ _ ↦ rfl)).symm
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (twoBlockTuple_comp_iff hzz' k (mapP p)).mpr ⟨p, rfl⟩⟩
    · obtain ⟨p, rfl⟩ := (twoBlockTuple_comp_iff hzz' k χ).mp (Finset.mem_filter.mp hχ).2
      exact ⟨p, Finset.mem_univ _, rfl⟩
  have hsplit : (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      ∑ π : Equiv.Perm (Fin (2 * k)), termWg (mapP p) π) =
      Matrix.weingartenFn dB (2 * k) 1 *
        ((k.factorial : ℂ) * ∑ η : Equiv.Perm (Fin k),
          (Matrix.replicaPerm (d := dB) η * tensorPower k (σB * σB)).trace) +
      ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ∑ π ∈ Finset.univ.erase (mapP p), termWg (mapP p) π := by
    have hp_split (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
        (∑ π : Equiv.Perm (Fin (2 * k)), termWg (mapP p) π) =
          termWg (mapP p) (mapP p) + ∑ π ∈ Finset.univ.erase (mapP p), termWg (mapP p) π :=
      (Finset.add_sum_erase Finset.univ (fun π ↦ termWg (mapP p) π) (Finset.mem_univ _)).symm
    simp_rw [hp_split, Finset.sum_add_distrib]; congr 1
    have hdiag (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
        termWg (mapP p) (mapP p) = Matrix.weingartenFn dB (2 * k) 1 *
          (tensorPower (2 * k) σB *
            (Matrix.replicaPerm (d := dB) (blockDiagPerm p.1 p.2 * blockSwap k))ᴴ).trace := by
      dsimp only [termWg, mapP]; rw [inv_mul_cancel]
    rw [Finset.sum_congr rfl fun p _ ↦ hdiag p, ← Finset.mul_sum,
      sum_trace_tensorPower_mul_blockDiagPerm_swap]
  have htr_le_one (π : Equiv.Perm (Fin (2 * k))) :
      ‖(tensorPower (2 * k) σB * (Matrix.replicaPerm (d := dB) π)ᴴ).trace‖ ≤ 1 := by
    have hop : opNorm ((Matrix.replicaPerm (d := dB) π)ᴴ) ≤ 1 := by
      rw [Matrix.conjTranspose_replicaPerm, opNorm_def, Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa [one_mul] using le_of_eq (ContinuousLinearMap.norm_map_of_mem_unitary
          (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin (2 * k) → dB) (𝕜 := ℂ))
            (Matrix.replicaPerm_mem_unitaryGroup (d := dB) π⁻¹)) x)
    have htn : traceNorm (tensorPower (2 * k) σB) = 1 := by
      rw [traceNorm_of_posSemidef (posSemidef_tensorPower (2 * k) hσB_psd), trace_tensorPower,
        (Matrix.isDensityMatrix_iff.mp hσB_dm).2, one_pow, Complex.one_re]
    exact (norm_trace_mul_le_traceNorm_mul_opNorm _ _).trans (by rw [htn, one_mul]; exact hop)
  have hoff_bound : ‖∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      ∑ π ∈ Finset.univ.erase (mapP p), termWg (mapP p) π‖ ≤
      (k.factorial : ℝ) ^ 2 * (4 * (Nat.choose (2 * k) 2 : ℝ)) /
        (Fintype.card dB : ℝ) ^ (2 * k + 1) := by
    have hp_off (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
        ‖∑ π ∈ Finset.univ.erase (mapP p), termWg (mapP p) π‖ ≤
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (2 * k))),
            ‖Matrix.weingartenFn dB (2 * k) σ‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun π ↦ ‖Matrix.weingartenFn dB (2 * k) ((mapP p)⁻¹ * π)‖) fun π _ ↦ ?_).trans_eq ?_)
      · dsimp only [termWg]; rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (htr_le_one π)
      · refine Finset.sum_bij (fun π _ ↦ (mapP p)⁻¹ * π) (fun π hπ ↦ ?_)
          (fun _ _ _ _ h ↦ mul_left_cancel h) (fun σ hσ ↦ ⟨mapP p * σ, ?_, by simp⟩)
          (fun _ _ ↦ rfl)
        · rw [Finset.mem_erase] at hπ ⊢
          exact ⟨fun h1 ↦ hπ.1 (by simpa using congrArg (mapP p * ·) h1), Finset.mem_univ _⟩
        · rw [Finset.mem_erase] at hσ ⊢
          exact ⟨fun h ↦ hσ.1 (mul_eq_left.mp h), Finset.mem_univ _⟩
    calc ‖∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ∑ π ∈ Finset.univ.erase (mapP p), termWg (mapP p) π‖
        ≤ ∑ _ : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
            ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (2 * k))),
              ‖Matrix.weingartenFn dB (2 * k) σ‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ hp_off p)
      _ = (k.factorial : ℝ) ^ 2 *
            ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (2 * k))),
              ‖Matrix.weingartenFn dB (2 * k) σ‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, sq]
      _ ≤ (k.factorial : ℝ) ^ 2 * (((Fintype.card dB : ℝ) ^ (2 * k))⁻¹ *
            (4 * (Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Matrix.sum_norm_weingartenFn_ne_one_le_of_four_mul_choose_le hDB) (sq_nonneg _)
      _ = _ := by
          have hDB_ne : (Fintype.card dB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          field_simp [hDB_ne]; rw [pow_succ]; ring
  have hwg1_bound : ‖Matrix.weingartenFn dB (2 * k) 1‖ ≤
      ((Fintype.card dB : ℝ) ^ (2 * k))⁻¹ *
        (1 + 8 * ((Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ)) ^ 2) := by
    have htri : ‖Matrix.weingartenFn dB (2 * k) 1‖ ≤
        ‖((Fintype.card dB : ℂ) ^ (2 * k))⁻¹‖ +
          ‖Matrix.weingartenFn dB (2 * k) 1 - ((Fintype.card dB : ℂ) ^ (2 * k))⁻¹‖ := by
      simpa using norm_add_le (((Fintype.card dB : ℂ) ^ (2 * k))⁻¹)
        (Matrix.weingartenFn dB (2 * k) 1 - ((Fintype.card dB : ℂ) ^ (2 * k))⁻¹)
    have hinv_norm : ‖((Fintype.card dB : ℂ) ^ (2 * k))⁻¹‖ =
        ((Fintype.card dB : ℝ) ^ (2 * k))⁻¹ := by simp
    linarith [Matrix.norm_weingartenFn_one_sub_inv_pow_le_of_four_mul_choose_le hDB]
  have hsq_psd : (σB * σB).PosSemidef := by
    simpa [hσB_psd.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self σB
  have hS_diag_eq :
      (∑ η : Equiv.Perm (Fin k),
        (Matrix.replicaPerm (d := dB) η * tensorPower k (σB * σB)).trace) =
      ((∑ η : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := dB) η * tensorPower k (σB * σB)).trace).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun η _ ↦ Complex.ext (Complex.ofReal_re _).symm ?_
    rw [Complex.ofReal_im, tensorPower_def]
    exact (Matrix.trace_replicaPerm_mul_piKronecker_const_nonneg_of_posSemidef η hsq_psd).2
  set S_diag : ℝ := ∑ η : Equiv.Perm (Fin k),
    ((Matrix.replicaPerm (d := dB) η * tensorPower k (σB * σB)).trace).re
  have hS_diag_nn : 0 ≤ S_diag := Finset.sum_nonneg fun η _ ↦ by
    rw [tensorPower_def]
    exact (Matrix.trace_replicaPerm_mul_piKronecker_const_nonneg_of_posSemidef η hsq_psd).1
  have hS_diag_le : S_diag ≤
      hsNorm σA ^ (2 * k) *
        (1 + (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) /
          (1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2))) := by
    have hlowB : (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σB ^ 2 / hsNorm σB ^ 2) < 1 := by
      rwa [hsNorm_partialTraceLeft_eq_partialTraceRight ψ,
        schattenNorm_four_partialTraceLeft_eq_partialTraceRight ψ]
    simpa only [σB, σA, hsNorm_partialTraceLeft_eq_partialTraceRight ψ,
      schattenNorm_four_partialTraceLeft_eq_partialTraceRight ψ] using
      sum_re_trace_replicaPerm_mul_tensorPower_sq_le hσB_psd hσB_ne k hlowB
  have hdiag_bound :
      ‖Matrix.weingartenFn dB (2 * k) 1 *
        ((k.factorial : ℂ) * ∑ η : Equiv.Perm (Fin k),
          (Matrix.replicaPerm (d := dB) η * tensorPower k (σB * σB)).trace)‖ ≤
      ((k.factorial : ℝ) * hsNorm σA ^ (2 * k) / (Fintype.card dB : ℝ) ^ (2 * k)) *
        (1 + 8 * ((Nat.choose (2 * k) 2 : ℝ) / (Fintype.card dB : ℝ)) ^ 2) *
        (1 + (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 4 / hsNorm σA ^ 4) /
          (1 - (Nat.choose k 2 : ℝ) * (Matrix.schattenNorm 4 σA ^ 2 / hsNorm σA ^ 2))) := by
    rw [hS_diag_eq, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hS_diag_nn]
    refine (mul_le_mul hwg1_bound
      (mul_le_mul_of_nonneg_left hS_diag_le (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) hS_diag_nn) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv]; ring
  have hint_nn : 0 ≤ ∫ U : Matrix.unitaryGroup dB ℂ,
      ‖dotProduct (star (condStateVec (scrambledBipartiteState U.1 ψ) z))
        (condStateVec (scrambledBipartiteState U.1 ψ) z')‖ ^ (2 * k)
      ∂TauCeti.haarProb (Matrix.unitaryGroup dB ℂ) :=
    integral_nonneg fun _ ↦ by positivity
  rw [← Real.norm_of_nonneg hint_nn, ← Complex.norm_real, hint_eq, hwg_expand, hsplit]
  exact (norm_add_le _ _).trans (add_le_add hdiag_bound hoff_bound)

end WeingartenOverlapBound

end Papers.arxiv_2601_00266
