module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09545.ActiveCoordinates
public import Papers.arxiv_2605_09545.EDMDc

/-!
# Spectral Isotropy and Composite Data-Quality Certificates

This module formalizes the spectral isotropy certificates ($C_{\mathrm{state}}, C_{\mathrm{lift}},
C_{\mathrm{reg}}$) and the bottleneck-style composite certificate ($C_{\mathrm{GPE}}$) from Section
4 of `main.tex` (`arXiv:2605.09545`):

1. **Spectral isotropy certificates**: `spectralIsotropy`, `stateIsotropy`, `liftIsotropy`, and
   `regIsotropy`, bounds in `[0, 1]`, positive-definiteness and full-rank equivalences,
   principal-submatrix bounds `regIsotropy ≤ liftIsotropy` and `regIsotropy ≤ spectralIsotropy U θ`,
   and a `Fin 4` non-interchangeability witness where state, lifted, and input isotropy all equal
   `1` while `regIsotropy = 0`.
2. **Composite bottleneck certificate**: display thresholds `tauState`, `tauLift`, `tauReg` and
   `compositeGPE` with component bounds and threshold characterizations.

## Main declarations

* `Papers.arxiv_2605_09545.spectralIsotropy`, `Papers.arxiv_2605_09545.spectralIsotropy_def`,
  `Papers.arxiv_2605_09545.stateIsotropy`, `Papers.arxiv_2605_09545.stateIsotropy_def`,
  `Papers.arxiv_2605_09545.liftIsotropy`, `Papers.arxiv_2605_09545.liftIsotropy_def`,
  `Papers.arxiv_2605_09545.regIsotropy`, `Papers.arxiv_2605_09545.regIsotropy_def`,
  `Papers.arxiv_2605_09545.spectralIsotropy_nonneg`,
  `Papers.arxiv_2605_09545.spectralIsotropy_le_one`,
  `Papers.arxiv_2605_09545.spectralIsotropy_pos_iff_posDef`,
  `Papers.arxiv_2605_09545.spectralIsotropy_pos_iff_activeRank_eq`,
  `Papers.arxiv_2605_09545.regIsotropy_le_liftIsotropy`,
  `Papers.arxiv_2605_09545.regIsotropy_le_inputIsotropy`
* `Papers.arxiv_2605_09545.witnessStateMatrix`, `Papers.arxiv_2605_09545.witnessDict`,
  `Papers.arxiv_2605_09545.witnessControlMatrix`,
  `Papers.arxiv_2605_09545.noninterchangeability_witness_fin_four`
* `Papers.arxiv_2605_09545.tauState`, `Papers.arxiv_2605_09545.tauLift`,
  `Papers.arxiv_2605_09545.tauReg`, `Papers.arxiv_2605_09545.compositeGPE`,
  `Papers.arxiv_2605_09545.le_compositeGPE_iff`,
  `Papers.arxiv_2605_09545.compositeGPE_nonneg_iff`,
  `Papers.arxiv_2605_09545.compositeGPE_pos_iff`

## Source correspondence

* `main.tex`, Section 4 (lines 201–254): Equations (12)–(15).

## Formalization Notes

* Equation (15) in `main.tex` (line 247) includes $C_{\mathrm{rad}}$ inside the minimum defining
  $C_{\mathrm{GPE}}$ without providing an inline definition for $C_{\mathrm{rad}}$; `compositeGPE`
  takes `cRad : ℝ` as an explicit scalar input.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset
open scoped Matrix MatrixOrder

/-! ### 1. Spectral Isotropy Certificates -/

section SpectralIsotropy

/-- Minimum eigenvalue `(activeSampleCov M θ).lambdaMin` of the active standardized sample
covariance matrix of `M : Matrix (Fin N) κ ℝ` at variance threshold `θ`. -/
def spectralIsotropy {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin N) κ ℝ) (θ : ℝ) : ℝ :=
  (activeSampleCov M θ).lambdaMin

/-- Definitional unfolding of `spectralIsotropy`. -/
lemma spectralIsotropy_def {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    spectralIsotropy M θ = (activeSampleCov M θ).lambdaMin := by rfl

/-- State-space isotropy certificate `C_state = spectralIsotropy X θ`. -/
def stateIsotropy {N nx : ℕ} (X : Matrix (Fin N) (Fin nx) ℝ) (θ : ℝ) : ℝ :=
  spectralIsotropy X θ

/-- Definitional unfolding of `stateIsotropy`. -/
lemma stateIsotropy_def {N nx : ℕ} (X : Matrix (Fin N) (Fin nx) ℝ) (θ : ℝ) :
    stateIsotropy X θ = spectralIsotropy X θ := by rfl

/-- Lifted-feature isotropy certificate `C_lift = spectralIsotropy (liftedDesignMatrix ψ X) θ`. -/
def liftIsotropy {N nx dPsi : ℕ} (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (θ : ℝ) : ℝ :=
  spectralIsotropy (liftedDesignMatrix ψ X) θ

/-- Definitional unfolding of `liftIsotropy`. -/
lemma liftIsotropy_def {N nx dPsi : ℕ} (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (θ : ℝ) :
    liftIsotropy ψ X θ = spectralIsotropy (liftedDesignMatrix ψ X) θ := by rfl

/-- Regression isotropy certificate `C_reg = spectralIsotropy (edmdcDesignMatrix ψ X U) θ`. -/
def regIsotropy {N nx dPsi nu : ℕ} (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ) : ℝ :=
  spectralIsotropy (edmdcDesignMatrix ψ X U) θ

/-- Definitional unfolding of `regIsotropy`. -/
lemma regIsotropy_def {N nx dPsi nu : ℕ} (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ) :
    regIsotropy ψ X U θ = spectralIsotropy (edmdcDesignMatrix ψ X U) θ := by rfl

/-- Every `spectralIsotropy` certificate is nonnegative because `activeSampleCov M θ` is positive
semidefinite. -/
theorem spectralIsotropy_nonneg {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin N) κ ℝ) (θ : ℝ) : 0 ≤ spectralIsotropy M θ := by
  rw [spectralIsotropy_def]
  exact (activeSampleCov_posSemidef M θ).lambdaMin_nonneg

/-- For `0 ≤ θ` and nonempty active columns, `spectralIsotropy M θ ≤ 1` because every diagonal
entry of `activeSampleCov M θ` equals `1`. -/
theorem spectralIsotropy_le_one {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin N) κ ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hne : (activeCols M θ).Nonempty) :
    spectralIsotropy M θ ≤ 1 := by
  obtain ⟨j₀, hj₀⟩ := hne
  let j : {j : κ // j ∈ activeCols M θ} := ⟨j₀, hj₀⟩
  have hneSub : Nonempty {j : κ // j ∈ activeCols M θ} := ⟨j⟩
  have hsymm : (activeSampleCov M θ).IsSymm := activeSampleCov_isSymm M θ
  have hle : (activeSampleCov M θ).lambdaMin •
      (1 : Matrix {j : κ // j ∈ activeCols M θ} {j : κ // j ∈ activeCols M θ} ℝ) ≤
      activeSampleCov M θ :=
    (hsymm.le_lambdaMin_iff_smul_one_le _).mp le_rfl
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single j (1 : ℝ))
  have hdiag : activeSampleCov M θ j j = 1 := activeSampleCov_diag_eq_one M hθ j
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
  have h1 : (Pi.single j (1 : ℝ) : _ → ℝ) ⬝ᵥ (activeSampleCov M θ *ᵥ Pi.single j 1) = 1 := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul, hdiag]
  have h2 : (Pi.single j (1 : ℝ) : _ → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by
    simp only [dotProduct_single, Pi.single_eq_same, mul_one]
  rw [h1, h2, mul_one, sub_nonneg] at hq
  rwa [spectralIsotropy_def]

/-- For nonempty active columns, `0 < spectralIsotropy M θ` holds if and only if
`(activeSampleCov M θ).PosDef`. -/
theorem spectralIsotropy_pos_iff_posDef {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin N) κ ℝ) (θ : ℝ) (hne : (activeCols M θ).Nonempty) :
    0 < spectralIsotropy M θ ↔ (activeSampleCov M θ).PosDef := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hneSub : Nonempty {j : κ // j ∈ activeCols M θ} := ⟨⟨j₀, hj₀⟩⟩
  have hH : (activeSampleCov M θ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (activeSampleCov_isSymm M θ)
  rw [spectralIsotropy_def, hH.posDef_iff_eigenvalues_pos]
  constructor
  · intro hpos i
    exact lt_of_lt_of_le hpos (hH.lambdaMin_le_eigenvalues i)
  · intro heig
    obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq_lambdaMin
    rw [← hi]
    exact heig i

/-- For `0 < N` and nonempty active columns, `0 < spectralIsotropy M θ` holds if and only if
`activeRank M θ = activeDim M θ`. -/
theorem spectralIsotropy_pos_iff_activeRank_eq {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) (θ : ℝ) (hne : (activeCols M θ).Nonempty) :
    0 < spectralIsotropy M θ ↔ activeRank M θ = activeDim M θ :=
  (spectralIsotropy_pos_iff_posDef M θ hne).trans
    (activeSampleCov_posDef_iff_activeRank_eq hN M θ)

private lemma lambdaMin_le_lambdaMin_submatrix {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β] {A : Matrix α α ℝ} (hA : A.IsSymm)
    {ι : β → α} (hι : Function.Injective ι) :
    A.lambdaMin ≤ (A.submatrix ι ι).lambdaMin := by
  have hneA : Nonempty α := ⟨ι (Classical.arbitrary β)⟩
  have hle : A.lambdaMin • (1 : Matrix α α ℝ) ≤ A :=
    (hA.le_lambdaMin_iff_smul_one_le _).mp le_rfl
  have hpsd : (A - A.lambdaMin • (1 : Matrix α α ℝ)).PosSemidef := Matrix.le_iff.mp hle
  have hsubPsd : ((A - A.lambdaMin • (1 : Matrix α α ℝ)).submatrix ι ι).PosSemidef :=
    hpsd.submatrix ι
  have hsubEq : (A - A.lambdaMin • (1 : Matrix α α ℝ)).submatrix ι ι =
      A.submatrix ι ι - A.lambdaMin • (1 : Matrix β β ℝ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hι.eq_iff]
  rw [hsubEq] at hsubPsd
  have hB : (A.submatrix ι ι).IsSymm := hA.submatrix ι
  exact (hB.le_lambdaMin_iff_smul_one_le _).mpr (Matrix.le_iff.mpr hsubPsd)

private lemma spectralIsotropy_le_of_col_emb {N : ℕ} {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (M₁ : Matrix (Fin N) κ₁ ℝ) (M₂ : Matrix (Fin N) κ₂ ℝ) (θ : ℝ)
    (e : κ₁ → κ₂) (he : Function.Injective e) (hcol : ∀ k j, M₂ k (e j) = M₁ k j)
    (hne : (activeCols M₁ θ).Nonempty) :
    spectralIsotropy M₂ θ ≤ spectralIsotropy M₁ θ := by
  have hmean : ∀ j, colMean M₂ (e j) = colMean M₁ j := by
    intro j
    simp only [colMean_apply, hcol]
  have hcent : ∀ k j, colCentered M₂ k (e j) = colCentered M₁ k j := by
    intro k j
    simp only [colCentered_apply, hcol, hmean]
  have hvar : ∀ j, colVariance M₂ (e j) = colVariance M₁ j := by
    intro j
    simp only [colVariance_apply, hcent]
  have hmem : ∀ j, e j ∈ activeCols M₂ θ ↔ j ∈ activeCols M₁ θ := by
    intro j
    simp only [mem_activeCols_iff, hvar]
  let ι : {j : κ₁ // j ∈ activeCols M₁ θ} → {j : κ₂ // j ∈ activeCols M₂ θ} :=
    fun j ↦ ⟨e j.1, (hmem j.1).mpr j.2⟩
  have hι : Function.Injective ι := by
    intro a b hab
    exact Subtype.ext (he (congrArg Subtype.val hab))
  have hcov : activeSampleCov M₁ θ = (activeSampleCov M₂ θ).submatrix ι ι := by
    ext i j
    simp only [activeSampleCov_apply, Matrix.submatrix_apply, activeStdMatrix_apply,
      ι, hcent, hvar]
  obtain ⟨j₀, hj₀⟩ := hne
  have hneSub : Nonempty {j : κ₁ // j ∈ activeCols M₁ θ} := ⟨⟨j₀, hj₀⟩⟩
  rw [spectralIsotropy_def, spectralIsotropy_def, hcov]
  exact lambdaMin_le_lambdaMin_submatrix (activeSampleCov_isSymm M₂ θ) hι

/-- Regression isotropy never exceeds lifted-feature isotropy when `liftedDesignMatrix ψ X` has at
least one active column. -/
theorem regIsotropy_le_liftIsotropy {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)) (X : Matrix (Fin N) (Fin nx) ℝ)
    (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ)
    (hne : (activeCols (liftedDesignMatrix ψ X) θ).Nonempty) :
    regIsotropy ψ X U θ ≤ liftIsotropy ψ X θ := by
  rw [regIsotropy_def, liftIsotropy_def]
  exact spectralIsotropy_le_of_col_emb (liftedDesignMatrix ψ X) (edmdcDesignMatrix ψ X U) θ
    Sum.inl Sum.inl_injective (fun k j ↦ by simp) hne

/-- Regression isotropy never exceeds input isotropy when `U` has at least one active column. -/
theorem regIsotropy_le_inputIsotropy {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)) (X : Matrix (Fin N) (Fin nx) ℝ)
    (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ) (hne : (activeCols U θ).Nonempty) :
    regIsotropy ψ X U θ ≤ spectralIsotropy U θ := by
  rw [regIsotropy_def]
  exact spectralIsotropy_le_of_col_emb U (edmdcDesignMatrix ψ X U) θ
    Sum.inr Sum.inr_injective (fun k j ↦ by simp) hne

section NonInterchangeabilityWitness

/-- `4 × 2` state sample matrix forming the four corners `(±1, ±1)`. -/
def witnessStateMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun k j ↦
    match k, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -1
    | 2, 0 => -1
    | 2, 1 => 1
    | 3, 0 => -1
    | 3, 1 => -1

/-- Definitional unfolding of `witnessStateMatrix`. -/
lemma witnessStateMatrix_def :
    witnessStateMatrix = Matrix.of fun k j ↦
      match k, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => -1
      | 2, 0 => -1
      | 2, 1 => 1
      | 3, 0 => -1
      | 3, 1 => -1 := by rfl

@[simp, grind =]
lemma witnessStateMatrix_apply (k : Fin 4) (j : Fin 2) :
    witnessStateMatrix k j =
      (match k, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => -1
      | 2, 0 => -1
      | 2, 1 => 1
      | 3, 0 => -1
      | 3, 1 => -1) := by rfl

/-- Three-feature polynomial Koopman dictionary `ψ(x) = [x₀, x₁, x₀ x₁]`. -/
def witnessDict (x : Fin 2 → ℝ) (j : Fin 3) : ℝ :=
  match j with
  | 0 => x 0
  | 1 => x 1
  | 2 => x 0 * x 1

/-- Definitional unfolding of `witnessDict`. -/
lemma witnessDict_def (x : Fin 2 → ℝ) (j : Fin 3) :
    witnessDict x j = match j with | 0 => x 0 | 1 => x 1 | 2 => x 0 * x 1 := by rfl

@[simp, grind =]
lemma witnessDict_apply (x : Fin 2 → ℝ) (j : Fin 3) :
    witnessDict x j = match j with | 0 => x 0 | 1 => x 1 | 2 => x 0 * x 1 := by rfl

/-- `4 × 1` control matrix `U k 0 = X k 0 * X k 1`, collinear with the third feature of
`liftedDesignMatrix witnessDict witnessStateMatrix`. -/
def witnessControlMatrix : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun k _ ↦ witnessStateMatrix k 0 * witnessStateMatrix k 1

/-- Definitional unfolding of `witnessControlMatrix`. -/
lemma witnessControlMatrix_def :
    witnessControlMatrix =
      Matrix.of fun k _ ↦ witnessStateMatrix k 0 * witnessStateMatrix k 1 := by rfl

@[simp, grind =]
lemma witnessControlMatrix_apply (k : Fin 4) (j : Fin 1) :
    witnessControlMatrix k j = witnessStateMatrix k 0 * witnessStateMatrix k 1 := by rfl

private lemma witnessStateMatrix_colMean (j : Fin 2) : colMean witnessStateMatrix j = 0 := by
  fin_cases j <;>
    (simp only [colMean_apply, Fin.sum_univ_four, witnessStateMatrix_apply]; norm_num)

private lemma witnessStateMatrix_colVariance (j : Fin 2) :
    colVariance witnessStateMatrix j = 1 := by
  rw [colVariance_apply, Fin.sum_univ_four]
  simp_rw [colCentered_apply, witnessStateMatrix_colMean, witnessStateMatrix_apply]
  fin_cases j <;> norm_num

private lemma witnessDict_colMean (j : Fin 3) :
    colMean (liftedDesignMatrix witnessDict witnessStateMatrix) j = 0 := by
  fin_cases j <;>
    (simp only [colMean_apply, Fin.sum_univ_four, liftedDesignMatrix_apply,
      witnessDict_apply, witnessStateMatrix_apply]; norm_num)

private lemma witnessDict_colVariance (j : Fin 3) :
    colVariance (liftedDesignMatrix witnessDict witnessStateMatrix) j = 1 := by
  rw [colVariance_apply, Fin.sum_univ_four]
  simp_rw [colCentered_apply, witnessDict_colMean, liftedDesignMatrix_apply]
  fin_cases j <;> (simp only [witnessDict_apply, witnessStateMatrix_apply]; norm_num)

private lemma witnessControlMatrix_colMean (j : Fin 1) :
    colMean witnessControlMatrix j = 0 := by
  fin_cases j
  simp only [colMean_apply, Fin.sum_univ_four, witnessControlMatrix_apply, witnessStateMatrix_apply]
  norm_num

private lemma witnessControlMatrix_colVariance (j : Fin 1) :
    colVariance witnessControlMatrix j = 1 := by
  fin_cases j
  rw [colVariance_apply, Fin.sum_univ_four]
  simp_rw [colCentered_apply, witnessControlMatrix_colMean, witnessControlMatrix_apply,
    witnessStateMatrix_apply]
  norm_num

/-- `stateIsotropy witnessStateMatrix 0 = 1`. -/
theorem witnessStateMatrix_stateIsotropy : stateIsotropy witnessStateMatrix 0 = 1 := by
  have hcov : activeSampleCov witnessStateMatrix 0 = 1 := by
    ext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    fin_cases i <;> fin_cases j
    · rw [Matrix.one_apply_eq]
      exact activeSampleCov_diag_eq_one witnessStateMatrix (le_refl 0) ⟨_, hi⟩
    · rw [Matrix.one_apply_ne (by simp)]
      simp only [activeSampleCov_apply, activeStdMatrix_apply, colCentered_apply,
        witnessStateMatrix_colMean, witnessStateMatrix_colVariance, Fin.sum_univ_four,
        witnessStateMatrix_apply]
      norm_num
    · rw [Matrix.one_apply_ne (by simp)]
      simp only [activeSampleCov_apply, activeStdMatrix_apply, colCentered_apply,
        witnessStateMatrix_colMean, witnessStateMatrix_colVariance, Fin.sum_univ_four,
        witnessStateMatrix_apply]
      norm_num
    · rw [Matrix.one_apply_eq]
      exact activeSampleCov_diag_eq_one witnessStateMatrix (le_refl 0) ⟨_, hi⟩
  have hne : Nonempty {j : Fin 2 // j ∈ activeCols witnessStateMatrix 0} :=
    ⟨⟨0, (mem_activeCols_iff _ _ _).mpr (by rw [witnessStateMatrix_colVariance]; norm_num)⟩⟩
  rw [stateIsotropy_def, spectralIsotropy_def, hcov, Matrix.lambdaMin_one]

/-- `liftIsotropy witnessDict witnessStateMatrix 0 = 1`. -/
theorem witnessDict_liftIsotropy :
    liftIsotropy witnessDict witnessStateMatrix 0 = 1 := by
  have hcov : activeSampleCov (liftedDesignMatrix witnessDict witnessStateMatrix) 0 = 1 := by
    ext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact activeSampleCov_diag_eq_one (liftedDesignMatrix witnessDict witnessStateMatrix)
        (le_refl 0) ⟨_, hi⟩
    · have hne : (⟨i, hi⟩ : {k : Fin 3 // k ∈ _}) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
      rw [Matrix.one_apply_ne hne]
      simp only [activeSampleCov_apply, activeStdMatrix_apply, colCentered_apply,
        witnessDict_colMean, witnessDict_colVariance, Fin.sum_univ_four,
        liftedDesignMatrix_apply]
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | (simp only [witnessDict_apply, witnessStateMatrix_apply]; norm_num)
  have hne : Nonempty {j : Fin 3 //
      j ∈ activeCols (liftedDesignMatrix witnessDict witnessStateMatrix) 0} :=
    ⟨⟨0, (mem_activeCols_iff _ _ _).mpr (by rw [witnessDict_colVariance]; norm_num)⟩⟩
  rw [liftIsotropy_def, spectralIsotropy_def, hcov, Matrix.lambdaMin_one]

/-- `spectralIsotropy witnessControlMatrix 0 = 1`. -/
theorem witnessControlMatrix_spectralIsotropy :
    spectralIsotropy witnessControlMatrix 0 = 1 := by
  have hcov : activeSampleCov witnessControlMatrix 0 = 1 := by
    ext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    fin_cases i
    fin_cases j
    rw [Matrix.one_apply_eq]
    exact activeSampleCov_diag_eq_one witnessControlMatrix (le_refl 0) ⟨_, hi⟩
  have hne : Nonempty {j : Fin 1 // j ∈ activeCols witnessControlMatrix 0} :=
    ⟨⟨0, (mem_activeCols_iff _ _ _).mpr (by rw [witnessControlMatrix_colVariance]; norm_num)⟩⟩
  rw [spectralIsotropy_def, hcov, Matrix.lambdaMin_one]

/-- `regIsotropy witnessDict witnessStateMatrix witnessControlMatrix 0 = 0`, showing that
positive state, lifted, and input isotropy do not imply positive regression isotropy. -/
theorem witness_regIsotropy_eq_zero :
    regIsotropy witnessDict witnessStateMatrix witnessControlMatrix 0 = 0 := by
  refine le_antisymm ?_ (spectralIsotropy_nonneg _ _)
  let Φ := edmdcDesignMatrix witnessDict witnessStateMatrix witnessControlMatrix
  have hmeanL : colMean Φ (Sum.inl 2) = 0 := by
    simpa only [Φ, colMean_apply, edmdcDesignMatrix_apply_inl] using
      (by simpa only [colMean_apply, liftedDesignMatrix_apply] using witnessDict_colMean 2)
  have hmeanR : colMean Φ (Sum.inr 0) = 0 := by
    simpa only [Φ, colMean_apply, edmdcDesignMatrix_apply_inr] using
      (by simpa only [colMean_apply] using witnessControlMatrix_colMean 0)
  have hvarL : colVariance Φ (Sum.inl 2) = 1 := by
    simpa only [Φ, colVariance_apply, colCentered_apply, edmdcDesignMatrix_apply_inl,
      hmeanL] using (by
        simpa only [colVariance_apply, colCentered_apply, liftedDesignMatrix_apply,
          witnessDict_colMean] using witnessDict_colVariance 2)
  have hvarR : colVariance Φ (Sum.inr 0) = 1 := by
    simpa only [Φ, colVariance_apply, colCentered_apply, edmdcDesignMatrix_apply_inr,
      hmeanR] using (by
        simpa only [colVariance_apply, colCentered_apply, witnessControlMatrix_colMean] using
          witnessControlMatrix_colVariance 0)
  have hjL : Sum.inl (2 : Fin 3) ∈ activeCols Φ 0 :=
    (mem_activeCols_iff Φ 0 _).mpr (by rw [hvarL]; norm_num)
  have hjR : Sum.inr (0 : Fin 1) ∈ activeCols Φ 0 :=
    (mem_activeCols_iff Φ 0 _).mpr (by rw [hvarR]; norm_num)
  let jL : {j : Fin 3 ⊕ Fin 1 // j ∈ activeCols Φ 0} := ⟨Sum.inl 2, hjL⟩
  let jR : {j : Fin 3 ⊕ Fin 1 // j ∈ activeCols Φ 0} := ⟨Sum.inr 0, hjR⟩
  have hjne : jL ≠ jR := by
    intro h
    have hv := congrArg Subtype.val h
    simp [jL, jR] at hv
  let v : {j : Fin 3 ⊕ Fin 1 // j ∈ activeCols Φ 0} → ℝ :=
    Pi.single jL 1 - Pi.single jR 1
  have hstd_eq : ∀ k : Fin 4, activeStdMatrix Φ 0 k jL = activeStdMatrix Φ 0 k jR := by
    intro k
    simp only [activeStdMatrix_apply, colCentered_apply, jL, jR, hmeanL, hmeanR, hvarL, hvarR,
      Φ, edmdcDesignMatrix_apply_inl, edmdcDesignMatrix_apply_inr, witnessDict_apply,
      witnessControlMatrix_apply]
  have hmulStd : activeStdMatrix Φ 0 *ᵥ v = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, v, Pi.sub_apply, Pi.single_apply, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hstd_eq, sub_self, Pi.zero_apply]
  have hmulCov : activeSampleCov Φ 0 *ᵥ v = 0 := by
    rw [activeSampleCov_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hmulStd,
      Matrix.mulVec_zero, smul_zero]
  have hnorm : v ⬝ᵥ v = 2 := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
    simp [dotProduct_single, hjne, hjne.symm]
    norm_num
  have : Nonempty {j : Fin 3 ⊕ Fin 1 // j ∈ activeCols Φ 0} := ⟨jL⟩
  have hpsd : (activeSampleCov Φ 0).PosSemidef := activeSampleCov_posSemidef Φ 0
  have hle : (activeSampleCov Φ 0).lambdaMin • (1 : Matrix _ _ ℝ) ≤ activeSampleCov Φ 0 :=
    (hpsd.isHermitian.le_lambdaMin_iff_smul_one_le _).mp le_rfl
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hmulCov, zero_sub, dotProduct_neg, dotProduct_smul, hnorm, smul_eq_mul] at hq
  rw [regIsotropy_def, spectralIsotropy_def]
  linarith

/-- Bundled `Fin 4` non-interchangeability witness showing `stateIsotropy = 1`,
`liftIsotropy = 1`, and `spectralIsotropy U 0 = 1` while `regIsotropy = 0`. -/
theorem noninterchangeability_witness_fin_four :
    stateIsotropy witnessStateMatrix 0 = 1 ∧
      liftIsotropy witnessDict witnessStateMatrix 0 = 1 ∧
      spectralIsotropy witnessControlMatrix 0 = 1 ∧
      regIsotropy witnessDict witnessStateMatrix witnessControlMatrix 0 = 0 :=
  ⟨witnessStateMatrix_stateIsotropy, witnessDict_liftIsotropy,
    witnessControlMatrix_spectralIsotropy, witness_regIsotropy_eq_zero⟩

end NonInterchangeabilityWitness

end SpectralIsotropy

/-! ### 2. Composite Bottleneck Certificate -/

section CompositeCertificate

/-- Experimental display threshold `τ_state = 0.20 = 1 / 5` for state isotropy. -/
def tauState : ℝ := 1 / 5

/-- Experimental display threshold `τ_lift = 0.05 = 1 / 20` for lifted-feature isotropy. -/
def tauLift : ℝ := 1 / 20

/-- Experimental display threshold `τ_reg = 0.05 = 1 / 20` for regression isotropy. -/
def tauReg : ℝ := 1 / 20

/-- Definitional unfolding of `tauState`. -/
lemma tauState_def : tauState = 1 / 5 := by rfl

/-- Definitional unfolding of `tauLift`. -/
lemma tauLift_def : tauLift = 1 / 20 := by rfl

/-- Definitional unfolding of `tauReg`. -/
lemma tauReg_def : tauReg = 1 / 20 := by rfl

/-- Positivity of `tauState`. -/
lemma tauState_pos : 0 < tauState := by rw [tauState_def]; norm_num

/-- Positivity of `tauLift`. -/
lemma tauLift_pos : 0 < tauLift := by rw [tauLift_def]; norm_num

/-- Positivity of `tauReg`. -/
lemma tauReg_pos : 0 < tauReg := by rw [tauReg_def]; norm_num

/-- Bottleneck-style composite data-quality certificate
`C_GPE = min {C_dir, C_fr, C_rad, C_state / τ_state, C_lift / τ_lift, C_reg / τ_reg}`. -/
def compositeGPE (cDir cFr cRad cState cLift cReg : ℝ) : ℝ :=
  min cDir (min cFr (min cRad (min (cState / tauState) (min (cLift / tauLift) (cReg / tauReg)))))

/-- Definitional unfolding of `compositeGPE`. -/
lemma compositeGPE_def (cDir cFr cRad cState cLift cReg : ℝ) :
    compositeGPE cDir cFr cRad cState cLift cReg =
      min cDir
        (min cFr (min cRad (min (cState / tauState) (min (cLift / tauLift) (cReg / tauReg))))) :=
  by rfl

/-- `compositeGPE` is bounded above by the directional coverage component `cDir`. -/
theorem compositeGPE_le_dir (cDir cFr cRad cState cLift cReg : ℝ) :
    compositeGPE cDir cFr cRad cState cLift cReg ≤ cDir := by
  rw [compositeGPE_def]
  exact min_le_left _ _

/-- `compositeGPE` is bounded above by the Frostman non-clustering component `cFr`. -/
theorem compositeGPE_le_fr (cDir cFr cRad cState cLift cReg : ℝ) :
    compositeGPE cDir cFr cRad cState cLift cReg ≤ cFr := by
  rw [compositeGPE_def]
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- `compositeGPE` is bounded above by the radial coverage component `cRad`. -/
theorem compositeGPE_le_rad (cDir cFr cRad cState cLift cReg : ℝ) :
    compositeGPE cDir cFr cRad cState cLift cReg ≤ cRad := by
  rw [compositeGPE_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- `compositeGPE` is bounded above by `cState / tauState`. -/
theorem compositeGPE_le_state_div (cDir cFr cRad cState cLift cReg : ℝ) :
    compositeGPE cDir cFr cRad cState cLift cReg ≤ cState / tauState := by
  rw [compositeGPE_def]
  exact (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

/-- `compositeGPE` is bounded above by `cLift / tauLift`. -/
theorem compositeGPE_le_lift_div (cDir cFr cRad cState cLift cReg : ℝ) :
    compositeGPE cDir cFr cRad cState cLift cReg ≤ cLift / tauLift := by
  rw [compositeGPE_def]
  exact (min_le_right _ _).trans
    ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))

/-- `compositeGPE` is bounded above by `cReg / tauReg`. -/
theorem compositeGPE_le_reg_div (cDir cFr cRad cState cLift cReg : ℝ) :
    compositeGPE cDir cFr cRad cState cLift cReg ≤ cReg / tauReg := by
  rw [compositeGPE_def]
  exact (min_le_right _ _).trans
    ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

/-- A threshold `t` lower-bounds `compositeGPE` if and only if it lower-bounds each of the six
scaled certificate channels. -/
theorem le_compositeGPE_iff (t cDir cFr cRad cState cLift cReg : ℝ) :
    t ≤ compositeGPE cDir cFr cRad cState cLift cReg ↔
      t ≤ cDir ∧ t ≤ cFr ∧ t ≤ cRad ∧
        t ≤ cState / tauState ∧ t ≤ cLift / tauLift ∧ t ≤ cReg / tauReg := by
  rw [compositeGPE_def]
  simp only [le_min_iff]

/-- `compositeGPE` is nonnegative if and only if all six component certificates are nonnegative. -/
theorem compositeGPE_nonneg_iff (cDir cFr cRad cState cLift cReg : ℝ) :
    0 ≤ compositeGPE cDir cFr cRad cState cLift cReg ↔
      0 ≤ cDir ∧ 0 ≤ cFr ∧ 0 ≤ cRad ∧ 0 ≤ cState ∧ 0 ≤ cLift ∧ 0 ≤ cReg := by
  rw [le_compositeGPE_iff]
  simp only [le_div_iff₀ tauState_pos, le_div_iff₀ tauLift_pos, le_div_iff₀ tauReg_pos, zero_mul]

/-- `compositeGPE` is strictly positive if and only if all six component certificates are strictly
positive. -/
theorem compositeGPE_pos_iff (cDir cFr cRad cState cLift cReg : ℝ) :
    0 < compositeGPE cDir cFr cRad cState cLift cReg ↔
      0 < cDir ∧ 0 < cFr ∧ 0 < cRad ∧ 0 < cState ∧ 0 < cLift ∧ 0 < cReg := by
  rw [compositeGPE_def]
  simp only [lt_min_iff, div_pos_iff_of_pos_right tauState_pos,
    div_pos_iff_of_pos_right tauLift_pos, div_pos_iff_of_pos_right tauReg_pos]

end CompositeCertificate

end Papers.arxiv_2605_09545
