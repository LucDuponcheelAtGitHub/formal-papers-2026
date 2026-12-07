module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Xuekang Liu, Bruno Clerckx,
   "Analog Computing with Hybrid Couplers and Phase Shifters", arXiv:2603.24604 (v2),
   https://arxiv.org/abs/2603.24604. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius
public import Papers.arxiv_2603_24604.DFT
import Mathlib.Tactic

/-!
# Analog Computing with Hybrid Couplers and Phase Shifters: Experimental Calibration

This module formalizes the signal response models, accuracy metrics (NMSE and cosine distance),
Monte Carlo error statistics, global phase calibration, vector-based multiport calibration
objective, closed-form least-squares initialization, multi-start selection, and analog physical
realizability from Section IX of *"Analog Computing with Hybrid
Couplers and Phase Shifters"* by Matteo Nerini, Xuekang Liu, and Bruno Clerckx
(`arXiv:2603.24604v2`), in Lean with standard Lean axioms.

## Main declarations
- `idealDftOutput`, `rawMeasuredOutput`, `phaseCalibratedOutput`, `tableInputVec`: Ideal DFT
  response (Eq. `eq:ideal`), raw VNA transmission response (Eq. `eq:raw`), global phase
  compensation (`main.tex:1444–1446`), and the representative 4-port input vector (Table `tab`),
  together with norm preservation `norm_idealDftOutput` and `norm_tableInputVec`.
- `nmseError`, `cosineSimilarity`, `cosineDistance`: Normalized mean squared error, cosine
  similarity, and cosine distance, with Cauchy–Schwarz bounds (`cosineSimilarity_le_one`),
  equality characterizations (`nmseError_eq_zero_iff`, `cosineSimilarity_eq_one_iff`,
  `cosineDistance_eq_zero_iff`), global phase sensitivity (`nmseError_smul_exp`), and global
  phase rotation invariance (`cosineSimilarity_smul_exp`, `cosineDistance_phaseCalibratedOutput`).
- `monteCarloMean`, `monteCarloStd`: Empirical Monte Carlo mean and standard deviation, including
  variance identity `monteCarloStd_sq_eq` and global phase invariance
  `monteCarlo_cosineDistance_phaseCalibrated_invariant`.
- `calibratedMatrix`, `calibrationObjective`: Diagonal input-output calibration model and
  regularized Frobenius objective $J$ (Eq. `eq:J`), with nonnegativity, opposite-phase gauge
  invariance (`calibrationObjective_opposite_phase_gauge`), and physical realizability
  (`isImplementableNetwork_diagonal_phaseShift`, `diagonal_amp_phase_factorization`).
- `colLeastSquaresCoeff`, `rowLeastSquaresCoeff`, `algInputInit`, `algOutputInit`,
  `algStep1Init`, `algPerturbedStart`, `algMultiStartBest`, `algCalibratedMatrix`: Closed-form
  least-squares Step 1 optimality (`colLeastSquaresCoeff_sq_identity`,
  `colLeastSquaresCoeff_optimal`, `algInputInit_optimal`, `algOutputInit_optimal`),
  phase-perturbed starts, and multi-start selection optimality (`algMultiStartBest_le`) for
  Algorithm 1.

## Source correspondence
- Section IX, Eqs. `eq:ideal`, `eq:raw`, Table `tab`:
  `idealDftOutput`, `rawMeasuredOutput`, `tableInputVec`, `norm_idealDftOutput`,
  `norm_tableInputVec`.
- Section IX.A, NMSE and cosine distance (`main.tex:1413–1431`): `nmseError`, `cosineSimilarity`,
  `cosineDistance`, `monteCarloMean`, `monteCarloStd`, `monteCarloStd_sq_eq`.
- Section IX.B (`main.tex:1444–1446`): `phaseCalibratedOutput`, `norm_phaseCalibratedOutput`,
  `cosineDistance_phaseCalibratedOutput`, `monteCarlo_cosineDistance_phaseCalibrated_invariant`.
- Section IX.C, Algorithm 1, Eq. `eq:J`, physical realizability:
  `calibratedMatrix`, `calibrationObjective`, `colLeastSquaresCoeff`, `rowLeastSquaresCoeff`,
  `algInputInit`, `algOutputInit`, `algStep1Init`, `algPerturbedStart`, `algMultiStartBest`,
  `algCalibratedMatrix`, `diagonal_amp_phase_factorization`,
  `isImplementableNetwork_diagonal_phaseShift`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2603_24604

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Signal Response Models and Representative Input Vector -/

/-- Ideal DFT output vector obtained by multiplying an input vector by the normalized unitary
DFT matrix. -/
noncomputable def idealDftOutput {N : ℕ} (a : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 ((Matrix.dftMatrix N).mulVec a)

theorem idealDftOutput_def {N : ℕ} (a : EuclideanSpace ℂ (Fin N)) :
    idealDftOutput a = WithLp.toLp 2 ((Matrix.dftMatrix N).mulVec a) := rfl

@[simp] theorem idealDftOutput_apply {N : ℕ} (a : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    idealDftOutput a i = (Matrix.dftMatrix N).mulVec a i := rfl

/-- Unitarity of the normalized DFT matrix implies norm preservation for the ideal DFT
response. -/
theorem norm_idealDftOutput {N : ℕ} (a : EuclideanSpace ℂ (Fin N)) :
    ‖idealDftOutput a‖ = ‖a‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Subsingleton.elim (idealDftOutput a) a]
  · let U : Matrix.unitaryGroup (Fin N) ℂ :=
      ⟨Matrix.dftMatrix N, @Matrix.dftMatrix_mem_unitaryGroup N ⟨hN⟩⟩
    have hEq : idealDftOutput a = Matrix.UnitaryGroup.toLinearIsometryEquiv U a := by
      rw [idealDftOutput_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [hEq, LinearIsometryEquiv.norm_map]

theorem idealDftOutput_ne_zero_iff {N : ℕ} {a : EuclideanSpace ℂ (Fin N)} :
    idealDftOutput a ≠ 0 ↔ a ≠ 0 := by
  rw [ne_eq, ne_eq, ← norm_eq_zero (a := idealDftOutput a), ← norm_eq_zero (a := a),
    norm_idealDftOutput]

/-- Raw output vector computed from a measured transmission scattering matrix and an excitation
vector. -/
def rawMeasuredOutput {N : ℕ} (S₂₁ : Matrix (Fin N) (Fin N) ℂ)
    (a : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (S₂₁.mulVec a)

theorem rawMeasuredOutput_def {N : ℕ} (S₂₁ : Matrix (Fin N) (Fin N) ℂ)
    (a : EuclideanSpace ℂ (Fin N)) :
    rawMeasuredOutput S₂₁ a = WithLp.toLp 2 (S₂₁.mulVec a) := rfl

@[simp] theorem rawMeasuredOutput_apply {N : ℕ} (S₂₁ : Matrix (Fin N) (Fin N) ℂ)
    (a : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    rawMeasuredOutput S₂₁ a i = S₂₁.mulVec a i := rfl

theorem rawMeasuredOutput_dftMatrix {N : ℕ} (a : EuclideanSpace ℂ (Fin N)) :
    rawMeasuredOutput (Matrix.dftMatrix N) a = idealDftOutput a := rfl

/-- Bridge connecting the multiport MiLAC output voltage equation on a DFT network to
`idealDftOutput`. -/
theorem milac_dft_outputVoltage_eq_half_idealDftOutput (L : ℕ) {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {v₁ v₂ i₁ i₂ a₁ a₂ b₁ b₂ : Fin (2 ^ L) → ℂ} (u : EuclideanSpace ℂ (Fin (2 ^ L)))
    (hv₁ : v₁ = portVoltage a₁ b₁) (hi₁ : i₁ = portCurrent Z₀ a₁ b₁)
    (hOhm₁ : v₁ = u - Z₀ • i₁) (hv₂ : v₂ = portVoltage a₂ b₂) (hi₂ : i₂ = portCurrent Z₀ a₂ b₂)
    (hOhm₂ : v₂ = -(Z₀ • i₂))
    (hS : Sum.elim b₁ b₂ = (matchedReciprocalScattering (Matrix.dftMatrix (2 ^ L))).mulVec
      (Sum.elim a₁ a₂)) :
    WithLp.toLp 2 v₂ = (2 : ℂ)⁻¹ • idealDftOutput u := by
  have hv := dftNetwork_milac_computes_dft L hZ₀ hv₁ hi₁ hOhm₁ hv₂ hi₂ hOhm₂ hS
  ext k; simp [hv]

/-- Phase-calibrated output vector removing a uniform global phase offset `φ₀` from a raw
measured output. -/
noncomputable def phaseCalibratedOutput {N : ℕ} (φ₀ : ℝ) (bRaw : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  Complex.exp (Complex.I * (-φ₀ : ℝ)) • bRaw

theorem phaseCalibratedOutput_def {N : ℕ} (φ₀ : ℝ) (bRaw : EuclideanSpace ℂ (Fin N)) :
    phaseCalibratedOutput φ₀ bRaw = Complex.exp (Complex.I * (-φ₀ : ℝ)) • bRaw := rfl

@[simp] theorem phaseCalibratedOutput_apply {N : ℕ} (φ₀ : ℝ)
    (bRaw : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    phaseCalibratedOutput φ₀ bRaw i = Complex.exp (-(Complex.I * (φ₀ : ℂ))) * bRaw i := by
  simp [phaseCalibratedOutput_def]

private theorem norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

/-- Multiplying by a unit-modulus global phase factor preserves Euclidean norm. -/
theorem norm_phaseCalibratedOutput {N : ℕ} (φ₀ : ℝ) (bRaw : EuclideanSpace ℂ (Fin N)) :
    ‖phaseCalibratedOutput φ₀ bRaw‖ = ‖bRaw‖ := by
  rw [phaseCalibratedOutput_def, norm_smul, norm_exp_I_mul_real (-φ₀), one_mul]

@[simp] theorem phaseCalibratedOutput_zero {N : ℕ} (bRaw : EuclideanSpace ℂ (Fin N)) :
    phaseCalibratedOutput 0 bRaw = bRaw := by
  simp [phaseCalibratedOutput_def]

theorem phaseCalibratedOutput_rawMeasuredOutput {N : ℕ} (φ₀ : ℝ)
    (S₂₁ : Matrix (Fin N) (Fin N) ℂ) (a : EuclideanSpace ℂ (Fin N)) :
    phaseCalibratedOutput φ₀ (rawMeasuredOutput S₂₁ a) =
      rawMeasuredOutput (Complex.exp (Complex.I * (-φ₀ : ℝ)) • S₂₁) a := by
  ext i; simp [Matrix.smul_mulVec]

/-- Representative four-element unit-modulus excitation vector used for direct numerical
comparison of measured and theoretical DFT outputs. -/
noncomputable def tableInputVec : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 ↦
    Complex.exp (Complex.I * (((k.val + 1 : ℕ) : ℝ) * Real.pi / 8))

theorem tableInputVec_def :
    tableInputVec = WithLp.toLp 2 fun k : Fin 4 ↦
      Complex.exp (Complex.I * (((k.val + 1 : ℕ) : ℝ) * Real.pi / 8)) := rfl

@[simp] theorem tableInputVec_apply (k : Fin 4) :
    tableInputVec k = Complex.exp (Complex.I * (((k.val : ℂ) + 1) * Real.pi / 8)) := by
  simp [tableInputVec]

/-- The representative four-port unit-amplitude input vector has Euclidean norm two. -/
theorem norm_tableInputVec : ‖tableInputVec‖ = 2 := by
  rw [EuclideanSpace.norm_eq]
  have hterm (k : Fin 4) : ‖tableInputVec k‖ ^ 2 = 1 := by
    rw [tableInputVec_apply, Complex.norm_exp]; simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

/-- The ideal DFT response to the representative four-port input vector also has Euclidean norm
two. -/
theorem norm_idealDftOutput_tableInputVec : ‖idealDftOutput tableInputVec‖ = 2 := by
  rw [norm_idealDftOutput, norm_tableInputVec]

theorem tableInputVec_ne_zero : tableInputVec ≠ 0 := by
  intro h; have hnorm := norm_tableInputVec; rw [h, norm_zero] at hnorm; norm_num at hnorm

theorem idealDftOutput_tableInputVec_ne_zero : idealDftOutput tableInputVec ≠ 0 :=
  idealDftOutput_ne_zero_iff.mpr tableInputVec_ne_zero

/-! ### Normalized Mean Squared Error and Cosine Distance -/

/-- Normalized mean squared error between a candidate output vector `bHat` and reference vector
`b`. -/
noncomputable def nmseError {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖bHat - b‖ ^ 2 / ‖b‖ ^ 2

theorem nmseError_def {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) :
    nmseError bHat b = ‖bHat - b‖ ^ 2 / ‖b‖ ^ 2 := rfl

/-- Cosine similarity between complex output vectors `bHat` and `b`. -/
noncomputable def cosineSimilarity {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖⟪bHat, b⟫_ℂ‖ / (‖bHat‖ * ‖b‖)

theorem cosineSimilarity_def {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) :
    cosineSimilarity bHat b = ‖⟪bHat, b⟫_ℂ‖ / (‖bHat‖ * ‖b‖) := rfl

/-- Cosine distance `1 - cosineSimilarity bHat b` between complex output vectors `bHat` and `b`.
-/
noncomputable def cosineDistance {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) : ℝ :=
  1 - cosineSimilarity bHat b

theorem cosineDistance_def {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) :
    cosineDistance bHat b = 1 - cosineSimilarity bHat b := rfl

theorem nmseError_nonneg {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) : 0 ≤ nmseError bHat b := by
  rw [nmseError_def]; positivity

@[simp] theorem nmseError_self {N : ℕ} (b : EuclideanSpace ℂ (Fin N)) : nmseError b b = 0 := by
  simp [nmseError_def]

/-- Zero-NMSE characterization: for a nonzero target vector `b`, `nmseError bHat b = 0` if
and only if `bHat = b`. -/
theorem nmseError_eq_zero_iff {N : ℕ} {bHat b : EuclideanSpace ℂ (Fin N)} (hb : b ≠ 0) :
    nmseError bHat b = 0 ↔ bHat = b := by
  have hbn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  rw [nmseError_def, div_eq_zero_iff]
  simp only [hbn, or_false, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- A global phase rotation `e^{jθ}` on a nonzero vector `b` induces NMSE `‖e^{jθ} - 1‖²`. -/
theorem nmseError_smul_exp {N : ℕ} (θ : ℝ) {b : EuclideanSpace ℂ (Fin N)} (hb : b ≠ 0) :
    nmseError (Complex.exp (Complex.I * θ) • b) b =
      ‖Complex.exp (Complex.I * θ) - 1‖ ^ 2 := by
  have hbn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hsub : Complex.exp (Complex.I * θ) • b - b = (Complex.exp (Complex.I * θ) - 1) • b := by
    rw [sub_smul, one_smul]
  rw [nmseError_def, hsub, norm_smul, mul_pow, mul_div_cancel_right₀ _ hbn]

/-- Closed-form trigonometric expression `‖e^{jθ} - 1‖² = 2 - 2 cos θ`. -/
theorem norm_sq_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq]
  have hz : Complex.exp (Complex.I * θ) - 1 =
      (Real.cos θ - 1 : ℝ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; simp [sub_eq_add_neg]; ring
  rw [hz, Complex.normSq_add_mul_I]
  have hpyth := Real.sin_sq_add_cos_sq θ
  linarith

theorem cosineSimilarity_symm {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) :
    cosineSimilarity bHat b = cosineSimilarity b bHat := by
  rw [cosineSimilarity_def, cosineSimilarity_def, norm_inner_symm, mul_comm ‖bHat‖ ‖b‖]

theorem cosineSimilarity_nonneg {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) :
    0 ≤ cosineSimilarity bHat b := by
  rw [cosineSimilarity_def]; positivity

/-- Cauchy–Schwarz upper bound `cosineSimilarity bHat b ≤ 1`. -/
theorem cosineSimilarity_le_one {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) :
    cosineSimilarity bHat b ≤ 1 := by
  rw [cosineSimilarity_def]
  exact div_le_one_of_le₀ (norm_inner_le_norm bHat b) (by positivity)

theorem cosineDistance_nonneg {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) :
    0 ≤ cosineDistance bHat b := by
  rw [cosineDistance_def]; linarith [cosineSimilarity_le_one bHat b]

theorem cosineDistance_le_one {N : ℕ} (bHat b : EuclideanSpace ℂ (Fin N)) :
    cosineDistance bHat b ≤ 1 := by
  rw [cosineDistance_def]; linarith [cosineSimilarity_nonneg bHat b]

/-- For nonzero vectors, cosine similarity equals unity if and only if the vectors are complex
collinear. -/
theorem cosineSimilarity_eq_one_iff {N : ℕ} {bHat b : EuclideanSpace ℂ (Fin N)}
    (hbHat : bHat ≠ 0) (hb : b ≠ 0) :
    cosineSimilarity bHat b = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ bHat = c • b := by
  have hden : ‖b‖ * ‖bHat‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr hbHat)
  rw [cosineSimilarity_symm, cosineSimilarity_def, div_eq_one_iff_eq hden,
    norm_inner_eq_norm_iff hb hbHat]

/-- For nonzero vectors, cosine distance vanishes if and only if the vectors agree up to a
nonzero complex scalar multiple. -/
theorem cosineDistance_eq_zero_iff {N : ℕ} {bHat b : EuclideanSpace ℂ (Fin N)}
    (hbHat : bHat ≠ 0) (hb : b ≠ 0) :
    cosineDistance bHat b = 0 ↔ ∃ c : ℂ, c ≠ 0 ∧ bHat = c • b := by
  rw [cosineDistance_def, sub_eq_zero, eq_comm, cosineSimilarity_eq_one_iff hbHat hb]

/-- Global phase rotation invariance of cosine similarity. -/
theorem cosineSimilarity_smul_exp {N : ℕ} (θ : ℝ) (bHat b : EuclideanSpace ℂ (Fin N)) :
    cosineSimilarity (Complex.exp (Complex.I * θ) • bHat) b = cosineSimilarity bHat b := by
  rw [cosineSimilarity_def, cosineSimilarity_def, inner_smul_left, norm_mul, norm_smul,
    RCLike.norm_conj, norm_exp_I_mul_real, one_mul, one_mul]

/-- Cosine similarity is invariant under global phase calibration. -/
theorem cosineSimilarity_phaseCalibratedOutput {N : ℕ} (φ₀ : ℝ)
    (bRaw b : EuclideanSpace ℂ (Fin N)) :
    cosineSimilarity (phaseCalibratedOutput φ₀ bRaw) b = cosineSimilarity bRaw b :=
  cosineSimilarity_smul_exp (-φ₀) bRaw b

/-- Cosine distance is invariant under global phase calibration. -/
theorem cosineDistance_phaseCalibratedOutput {N : ℕ} (φ₀ : ℝ)
    (bRaw b : EuclideanSpace ℂ (Fin N)) :
    cosineDistance (phaseCalibratedOutput φ₀ bRaw) b = cosineDistance bRaw b := by
  rw [cosineDistance_def, cosineDistance_def, cosineSimilarity_phaseCalibratedOutput]

/-- Non-vacuity witness on the four-port DFT prototype: a global phase offset `φ₀` on the
measured matrix leaves cosine distance at zero while producing nonzero NMSE `2 - 2 cos φ₀`, which
global phase calibration completely eliminates. -/
theorem phaseOffset_tableInputVec_witness (φ₀ : ℝ) :
    let b := idealDftOutput tableInputVec;
    let bRaw :=
      rawMeasuredOutput (Complex.exp (Complex.I * φ₀) • Matrix.dftMatrix 4) tableInputVec;
    let bPhase := phaseCalibratedOutput φ₀ bRaw;
    nmseError bRaw b = 2 - 2 * Real.cos φ₀ ∧
      cosineDistance bRaw b = 0 ∧
      nmseError bPhase b = 0 ∧
      cosineDistance bPhase b = 0 := by
  intro b bRaw bPhase
  have hbRaw : bRaw = Complex.exp (Complex.I * φ₀) • b := by
    ext i; simp [bRaw, b, Matrix.smul_mulVec]
  have hbPhase : bPhase = b := by
    rw [show bPhase = phaseCalibratedOutput φ₀ bRaw from rfl, hbRaw, phaseCalibratedOutput_def,
      smul_smul, ← Complex.exp_add]
    have hzero : Complex.I * ((-φ₀ : ℝ) : ℂ) + Complex.I * (φ₀ : ℂ) = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbRaw, nmseError_smul_exp φ₀ idealDftOutput_tableInputVec_ne_zero,
      norm_sq_exp_I_mul_sub_one]
  · rw [hbRaw, cosineDistance_def, cosineSimilarity_smul_exp,
      (cosineSimilarity_eq_one_iff idealDftOutput_tableInputVec_ne_zero
        idealDftOutput_tableInputVec_ne_zero).mpr ⟨1, one_ne_zero, (one_smul _ _).symm⟩,
      sub_self]
  · rw [hbPhase, nmseError_self]
  · rw [hbPhase, cosineDistance_def,
      (cosineSimilarity_eq_one_iff idealDftOutput_tableInputVec_ne_zero
        idealDftOutput_tableInputVec_ne_zero).mpr ⟨1, one_ne_zero, (one_smul _ _).symm⟩,
      sub_self]

/-! ### Monte Carlo Error Statistics -/

/-- Empirical Monte Carlo mean over `K` samples. -/
noncomputable def monteCarloMean {K : ℕ} (e : Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, e k

theorem monteCarloMean_def {K : ℕ} (e : Fin K → ℝ) :
    monteCarloMean e = (K : ℝ)⁻¹ * ∑ k : Fin K, e k := rfl

/-- Empirical Monte Carlo standard deviation over `K` samples. -/
noncomputable def monteCarloStd {K : ℕ} (e : Fin K → ℝ) : ℝ :=
  Real.sqrt ((K : ℝ)⁻¹ * ∑ k : Fin K, (e k - monteCarloMean e) ^ 2)

theorem monteCarloStd_def {K : ℕ} (e : Fin K → ℝ) :
    monteCarloStd e = Real.sqrt ((K : ℝ)⁻¹ * ∑ k : Fin K, (e k - monteCarloMean e) ^ 2) := rfl

theorem monteCarloMean_nonneg {K : ℕ} {e : Fin K → ℝ} (he : ∀ k, 0 ≤ e k) :
    0 ≤ monteCarloMean e := by
  rw [monteCarloMean_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦ he k)

theorem monteCarloMean_const {K : ℕ} (hK : K ≠ 0) (c : ℝ) :
    monteCarloMean (fun _ : Fin K ↦ c) = c := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  simp [monteCarloMean_def, inv_mul_cancel_left₀ hKr]

theorem monteCarloMean_le_of_le {K : ℕ} (hK : K ≠ 0) {e : Fin K → ℝ} {M : ℝ}
    (hle : ∀ k, e k ≤ M) : monteCarloMean e ≤ M := by
  have hle_sum : ∑ k : Fin K, e k ≤ ∑ _k : Fin K, M := Finset.sum_le_sum fun k _ ↦ hle k
  have hmul : (K : ℝ)⁻¹ * ∑ k : Fin K, e k ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, M :=
    mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr (Nat.cast_nonneg K))
  have hconst : (K : ℝ)⁻¹ * ∑ _k : Fin K, M = M := monteCarloMean_const hK M
  rw [monteCarloMean_def]
  exact hmul.trans_eq hconst

theorem monteCarloStd_nonneg {K : ℕ} (e : Fin K → ℝ) : 0 ≤ monteCarloStd e :=
  Real.sqrt_nonneg _

theorem monteCarloStd_const {K : ℕ} (c : ℝ) :
    monteCarloStd (fun _ : Fin K ↦ c) = 0 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp [monteCarloStd_def]
  · simp [monteCarloStd_def, monteCarloMean_const hK c]

/-- Variance expansion identity for the Monte Carlo sample standard deviation. -/
theorem monteCarloStd_sq_eq {K : ℕ} (hK : K ≠ 0) (e : Fin K → ℝ) :
    (monteCarloStd e) ^ 2 = (K : ℝ)⁻¹ * ∑ k : Fin K, e k ^ 2 - (monteCarloMean e) ^ 2 := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hnonneg : 0 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, (e k - monteCarloMean e) ^ 2 := by positivity
  rw [monteCarloStd_def, Real.sq_sqrt hnonneg]
  set m := monteCarloMean e
  have hexp : ∑ k : Fin K, (e k - m) ^ 2 =
      (∑ k : Fin K, e k ^ 2) - 2 * m * (∑ k : Fin K, e k) + (K : ℝ) * m ^ 2 := by
    have hterm (k : Fin K) : (e k - m) ^ 2 = e k ^ 2 - 2 * m * e k + m ^ 2 := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, mul_add, mul_sub]
  have hm : (K : ℝ)⁻¹ * (2 * m * ∑ k : Fin K, e k) = 2 * m ^ 2 := by
    have hmdef : (K : ℝ)⁻¹ * ∑ k : Fin K, e k = m := rfl
    calc (K : ℝ)⁻¹ * (2 * m * ∑ k : Fin K, e k)
      _ = 2 * m * ((K : ℝ)⁻¹ * ∑ k : Fin K, e k) := by ring
      _ = 2 * m * m := by rw [hmdef]
      _ = 2 * m ^ 2 := by ring
  have hKm : (K : ℝ)⁻¹ * ((K : ℝ) * m ^ 2) = m ^ 2 := inv_mul_cancel_left₀ hKr (m ^ 2)
  rw [hm, hKm]; ring

/-- Both the Monte Carlo mean and standard deviation of the cosine distance are invariant under
global phase calibration across all excitation samples. -/
theorem monteCarlo_cosineDistance_phaseCalibrated_invariant {N K : ℕ} (φ₀ : ℝ)
    (S₂₁ : Matrix (Fin N) (Fin N) ℂ) (a b : Fin K → EuclideanSpace ℂ (Fin N)) :
    monteCarloMean
        (fun k ↦ cosineDistance (phaseCalibratedOutput φ₀ (rawMeasuredOutput S₂₁ (a k))) (b k)) =
      monteCarloMean (fun k ↦ cosineDistance (rawMeasuredOutput S₂₁ (a k)) (b k)) ∧
    monteCarloStd
        (fun k ↦ cosineDistance (phaseCalibratedOutput φ₀ (rawMeasuredOutput S₂₁ (a k))) (b k)) =
      monteCarloStd (fun k ↦ cosineDistance (rawMeasuredOutput S₂₁ (a k)) (b k)) := by
  have hfun : (fun k ↦
      cosineDistance (phaseCalibratedOutput φ₀ (rawMeasuredOutput S₂₁ (a k))) (b k)) =
      (fun k ↦ cosineDistance (rawMeasuredOutput S₂₁ (a k)) (b k)) := by
    funext k; exact cosineDistance_phaseCalibratedOutput φ₀ _ _
  rw [hfun]
  exact ⟨rfl, rfl⟩

/-! ### Vector-Based Diagonal Calibration Objective and Physical Realizability -/

/-- Calibrated transmission matrix `D_out * M_meas * D_in` obtained from diagonal input and
output calibration vectors. -/
def calibratedMatrix {N : ℕ} (Mmeas : Matrix (Fin N) (Fin N) ℂ) (dIn dOut : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal dOut * Mmeas * Matrix.diagonal dIn

theorem calibratedMatrix_def {N : ℕ} (Mmeas : Matrix (Fin N) (Fin N) ℂ)
    (dIn dOut : Fin N → ℂ) :
    calibratedMatrix Mmeas dIn dOut = Matrix.diagonal dOut * Mmeas * Matrix.diagonal dIn := rfl

@[simp] theorem calibratedMatrix_apply {N : ℕ} (Mmeas : Matrix (Fin N) (Fin N) ℂ)
    (dIn dOut : Fin N → ℂ) (i j : Fin N) :
    calibratedMatrix Mmeas dIn dOut i j = dOut i * Mmeas i j * dIn j := by
  simp [calibratedMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

@[simp] theorem calibratedMatrix_ones {N : ℕ} (Mmeas : Matrix (Fin N) (Fin N) ℂ) :
    calibratedMatrix Mmeas (fun _ ↦ 1) (fun _ ↦ 1) = Mmeas := by
  ext i j; simp

/-- Regularized nonlinear least-squares calibration objective
`‖D_out M_meas D_in - target‖_F² + λ (∑ (|d_in| - 1)² + ∑ (|d_out| - 1)²)`. -/
noncomputable def calibrationObjective {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    (lam : ℝ) (dIn dOut : Fin N → ℂ) : ℝ :=
  ‖calibratedMatrix Mmeas dIn dOut - target‖ ^ 2 +
    lam * (∑ n : Fin N, (‖dIn n‖ - 1) ^ 2 + ∑ n : Fin N, (‖dOut n‖ - 1) ^ 2)

theorem calibrationObjective_def {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    (lam : ℝ) (dIn dOut : Fin N → ℂ) :
    calibrationObjective Mmeas target lam dIn dOut =
      ‖calibratedMatrix Mmeas dIn dOut - target‖ ^ 2 +
        lam * (∑ n : Fin N, (‖dIn n‖ - 1) ^ 2 + ∑ n : Fin N, (‖dOut n‖ - 1) ^ 2) := rfl

/-- Explicit entrywise Frobenius sum expansion of the vector-based calibration objective. -/
theorem calibrationObjective_eq_sum {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    (lam : ℝ) (dIn dOut : Fin N → ℂ) :
    calibrationObjective Mmeas target lam dIn dOut =
      (∑ i : Fin N, ∑ j : Fin N, Complex.normSq (dOut i * Mmeas i j * dIn j - target i j)) +
        lam * (∑ n : Fin N, (‖dIn n‖ - 1) ^ 2 + ∑ n : Fin N, (‖dOut n‖ - 1) ^ 2) := by
  rw [calibrationObjective_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp [calibratedMatrix_apply]

theorem calibrationObjective_nonneg {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    {lam : ℝ} (hlam : 0 ≤ lam) (dIn dOut : Fin N → ℂ) :
    0 ≤ calibrationObjective Mmeas target lam dIn dOut := by
  rw [calibrationObjective_def]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg hlam (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

theorem calibrationObjective_eq_zero_of_exact {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    (lam : ℝ) {dIn dOut : Fin N → ℂ} (hM : calibratedMatrix Mmeas dIn dOut = target)
    (hIn : ∀ n, ‖dIn n‖ = 1) (hOut : ∀ n, ‖dOut n‖ = 1) :
    calibrationObjective Mmeas target lam dIn dOut = 0 := by
  simp [calibrationObjective_def, hM, hIn, hOut]

theorem calibrationObjective_eq_zero_iff {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    {lam : ℝ} (hlam : 0 < lam) (dIn dOut : Fin N → ℂ) :
    calibrationObjective Mmeas target lam dIn dOut = 0 ↔
      calibratedMatrix Mmeas dIn dOut = target ∧
        (∀ n, ‖dIn n‖ = 1) ∧ (∀ n, ‖dOut n‖ = 1) := by
  constructor
  · intro hzero
    rw [calibrationObjective_def] at hzero
    have h1 : 0 ≤ ‖calibratedMatrix Mmeas dIn dOut - target‖ ^ 2 := sq_nonneg _
    have hreg : 0 ≤ ∑ n : Fin N, (‖dIn n‖ - 1) ^ 2 + ∑ n : Fin N, (‖dOut n‖ - 1) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ lam * (∑ n : Fin N, (‖dIn n‖ - 1) ^ 2 + ∑ n : Fin N, (‖dOut n‖ - 1) ^ 2) :=
      mul_nonneg hlam.le hreg
    have hboth := (add_eq_zero_iff_of_nonneg h1 h2).mp hzero
    have hM : calibratedMatrix Mmeas dIn dOut = target := by
      have hn : ‖calibratedMatrix Mmeas dIn dOut - target‖ = 0 := sq_eq_zero_iff.mp hboth.1
      exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    have hsum : ∑ n : Fin N, (‖dIn n‖ - 1) ^ 2 + ∑ n : Fin N, (‖dOut n‖ - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hboth.2).resolve_left hlam.ne'
    have hsums := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum
    have hIn : ∀ n, ‖dIn n‖ = 1 := fun n ↦ by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsums.1 n
        (Finset.mem_univ n)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hOut : ∀ n, ‖dOut n‖ = 1 := fun n ↦ by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsums.2 n
        (Finset.mem_univ n)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact ⟨hM, hIn, hOut⟩
  · rintro ⟨hM, hIn, hOut⟩
    exact calibrationObjective_eq_zero_of_exact Mmeas target lam hM hIn hOut

/-- Gauge symmetry of the calibrated transmission matrix under opposite-phase scaling
`(e^{jφ} d_in, e^{-jφ} d_out)`. -/
theorem calibratedMatrix_opposite_phase_gauge {N : ℕ} (φ : ℝ)
    (Mmeas : Matrix (Fin N) (Fin N) ℂ) (dIn dOut : Fin N → ℂ) :
    calibratedMatrix Mmeas (Complex.exp (Complex.I * φ) • dIn)
        (Complex.exp (Complex.I * (-φ : ℝ)) • dOut) =
      calibratedMatrix Mmeas dIn dOut := by
  ext i j
  simp only [calibratedMatrix_apply, Pi.smul_apply, smul_eq_mul]
  calc Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) * dOut i * Mmeas i j *
        (Complex.exp (Complex.I * (φ : ℂ)) * dIn j)
    _ = (Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) *
          (dOut i * Mmeas i j * dIn j) := by ring
    _ = dOut i * Mmeas i j * dIn j := by
        rw [← Complex.exp_add]
        have hzero : Complex.I * ((-φ : ℝ) : ℂ) + Complex.I * (φ : ℂ) = 0 := by
          push_cast; ring
        rw [hzero, Complex.exp_zero, one_mul]

/-- Gauge invariance of the calibration objective under opposite-phase scaling
`(e^{jφ} d_in, e^{-jφ} d_out)`. -/
theorem calibrationObjective_opposite_phase_gauge {N : ℕ} (φ : ℝ)
    (Mmeas target : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ) (dIn dOut : Fin N → ℂ) :
    calibrationObjective Mmeas target lam (Complex.exp (Complex.I * φ) • dIn)
        (Complex.exp (Complex.I * (-φ : ℝ)) • dOut) =
      calibrationObjective Mmeas target lam dIn dOut := by
  rw [calibrationObjective_def, calibrationObjective_def, calibratedMatrix_opposite_phase_gauge]
  have h1 : ∀ n, ‖(Complex.exp (Complex.I * φ) • dIn) n‖ = ‖dIn n‖ := fun n ↦ by
    simp [Complex.norm_exp]
  have h2 : ∀ n, ‖(Complex.exp (Complex.I * (-φ : ℝ)) • dOut) n‖ = ‖dOut n‖ := fun n ↦ by
    simp [Complex.norm_exp]
  simp only [h1, h2]

/-- A diagonal matrix with unit-modulus complex entries belongs to the unitary group. -/
theorem diagonal_mem_unitaryGroup_of_norm_eq_one {N : ℕ} {d : Fin N → ℂ}
    (hd : ∀ n, ‖d n‖ = 1) : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hmul : d i * (starRingEnd ℂ) (d i) = (1 : ℂ) := by
      rw [Complex.mul_conj', hd i, Complex.ofReal_one, one_pow]
    simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, hmul]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Every diagonal calibration matrix with unit-modulus entries is implementable as a layer of
scalar phase shifters. -/
theorem isImplementableNetwork_diagonal_phaseShift {N : ℕ} (d : Fin N → ℂ)
    (hd : ∀ n, ‖d n‖ = 1) :
    IsImplementableNetwork (matchedReciprocalScattering (Matrix.diagonal d)) := by
  have hEq : Matrix.diagonal d = phaseShiftDiag N (fun n ↦ Complex.arg (d n)) := by
    rw [phaseShiftDiag_def]
    congr 1; funext n
    have h := Complex.norm_mul_exp_arg_mul_I (d n)
    rw [hd n, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  rw [hEq]
  exact IsImplementableNetwork.matchedReciprocal_phaseShiftDiag N (fun n ↦ Complex.arg (d n))

/-- Physical amplitude-phase factorization of any complex diagonal calibration matrix into a
nonnegative real diagonal amplitude stage (attenuators/amplifiers) and a unitary phase-shifter
stage. -/
theorem diagonal_amp_phase_factorization {N : ℕ} (d : Fin N → ℂ) :
    Matrix.diagonal d =
      Matrix.diagonal (fun n ↦ (‖d n‖ : ℂ)) * phaseShiftDiag N (fun n ↦ Complex.arg (d n)) := by
  rw [phaseShiftDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext n
  have h := Complex.norm_mul_exp_arg_mul_I (d n)
  rw [mul_comm (Complex.arg (d n) : ℂ) Complex.I] at h
  exact h.symm

/-- Full input-output amplitude-phase factorization of the calibrated transmission matrix. -/
theorem calibratedMatrix_amp_phase_factorization {N : ℕ}
    (Mmeas : Matrix (Fin N) (Fin N) ℂ) (dIn dOut : Fin N → ℂ) :
    calibratedMatrix Mmeas dIn dOut =
      Matrix.diagonal (fun n ↦ (‖dOut n‖ : ℂ)) *
        phaseShiftDiag N (fun n ↦ Complex.arg (dOut n)) * Mmeas *
        (Matrix.diagonal (fun n ↦ (‖dIn n‖ : ℂ)) *
          phaseShiftDiag N (fun n ↦ Complex.arg (dIn n))) := by
  rw [calibratedMatrix_def, diagonal_amp_phase_factorization dOut,
    diagonal_amp_phase_factorization dIn]

/-- When input and output calibration weights have unit modulus, calibrating any implementable
transmission matrix yields a network implementable with hybrid couplers and phase shifters. -/
theorem isImplementableNetwork_calibratedMatrix_of_unitary {N : ℕ}
    {Mmeas : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsImplementableNetwork (matchedReciprocalScattering Mmeas))
    {dIn dOut : Fin N → ℂ} (hIn : ∀ n, ‖dIn n‖ = 1) (hOut : ∀ n, ‖dOut n‖ = 1) :
    IsImplementableNetwork (matchedReciprocalScattering (calibratedMatrix Mmeas dIn dOut)) := by
  rw [calibratedMatrix_def]
  exact IsImplementableNetwork.matchedReciprocal_mul
    (IsImplementableNetwork.matchedReciprocal_mul
      (isImplementableNetwork_diagonal_phaseShift dOut hOut) hM)
    (isImplementableNetwork_diagonal_phaseShift dIn hIn)

/-! ### Algorithm 1: Closed-Form Least-Squares Initialization and Multi-Start Selection -/

/-- Closed-form column-wise least-squares coefficient projecting a measured column `m` onto a
target column `t`. -/
noncomputable def colLeastSquaresCoeff {N : ℕ} (m t : Fin N → ℂ) : ℂ :=
  (∑ i : Fin N, star (m i) * t i) / (∑ i : Fin N, Complex.normSq (m i))

theorem colLeastSquaresCoeff_def {N : ℕ} (m t : Fin N → ℂ) :
    colLeastSquaresCoeff m t =
      (∑ i : Fin N, star (m i) * t i) / (∑ i : Fin N, Complex.normSq (m i)) := rfl

/-- Closed-form row-wise least-squares coefficient projecting a measured row `r` onto a target
row `t`. -/
noncomputable def rowLeastSquaresCoeff {N : ℕ} (r t : Fin N → ℂ) : ℂ :=
  (∑ k : Fin N, star (r k) * t k) / (∑ k : Fin N, Complex.normSq (r k))

theorem rowLeastSquaresCoeff_def {N : ℕ} (r t : Fin N → ℂ) :
    rowLeastSquaresCoeff r t =
      (∑ k : Fin N, star (r k) * t k) / (∑ k : Fin N, Complex.normSq (r k)) := rfl

private theorem sum_normSq_eq_norm_sq {N : ℕ} (f : Fin N → ℂ) :
    ∑ i : Fin N, Complex.normSq (f i) = ‖WithLp.toLp 2 f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Complex.normSq_eq_norm_sq (f i)

private theorem sum_star_mul_eq_inner {N : ℕ} (m t : Fin N → ℂ) :
    ∑ i : Fin N, star (m i) * t i = ⟪WithLp.toLp 2 m, WithLp.toLp 2 t⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_comm (star (m i)) (t i)

/-- Exact orthogonal decomposition (Pythagorean identity) for the column-wise least-squares
coefficient. -/
theorem colLeastSquaresCoeff_sq_identity {N : ℕ} (m t : Fin N → ℂ) (c : ℂ) :
    ∑ i : Fin N, Complex.normSq (c * m i - t i) =
      Complex.normSq (c - colLeastSquaresCoeff m t) * (∑ i : Fin N, Complex.normSq (m i)) +
        ∑ i : Fin N, Complex.normSq (colLeastSquaresCoeff m t * m i - t i) := by
  let M : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 m
  let T : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 t
  let c₀ : ℂ := colLeastSquaresCoeff m t
  have hc0_eq : c₀ = ⟪M, T⟫_ℂ / (‖M‖ ^ 2 : ℂ) := by
    dsimp [c₀]; rw [colLeastSquaresCoeff_def, sum_star_mul_eq_inner, sum_normSq_eq_norm_sq]
    push_cast; rfl
  have hL : ∑ i : Fin N, Complex.normSq (c * m i - t i) = ‖c • M - T‖ ^ 2 :=
    sum_normSq_eq_norm_sq (fun i ↦ c * m i - t i)
  have hR2 : ∑ i : Fin N, Complex.normSq (c₀ * m i - t i) = ‖c₀ • M - T‖ ^ 2 :=
    sum_normSq_eq_norm_sq (fun i ↦ c₀ * m i - t i)
  have hMnorm : ∑ i : Fin N, Complex.normSq (m i) = ‖M‖ ^ 2 := sum_normSq_eq_norm_sq m
  rw [hL, hR2, hMnorm, Complex.normSq_eq_norm_sq]
  by_cases hM0 : M = 0
  · have hm0 : m = 0 := by ext i; exact congr_fun (congr_arg WithLp.ofLp hM0) i
    simp [hM0, hm0]
  · have hMn : (‖M‖ : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hM0)
    have hres_orth : ⟪M, c₀ • M - T⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hc0_eq]
      simp only [Complex.coe_algebraMap, div_mul_cancel₀ _ hMn, sub_self]
    have hsplit : c • M - T = (c - c₀) • M + (c₀ • M - T) := by
      rw [sub_smul]; abel
    have horth : ⟪(c - c₀) • M, c₀ • M - T⟫_ℂ = 0 := by
      rw [inner_smul_left (𝕜 := ℂ), hres_orth, mul_zero]
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, norm_smul, mul_pow]

/-- Exact orthogonal decomposition for the row-wise least-squares coefficient. -/
theorem rowLeastSquaresCoeff_sq_identity {N : ℕ} (r t : Fin N → ℂ) (c : ℂ) :
    ∑ k : Fin N, Complex.normSq (c * r k - t k) =
      Complex.normSq (c - rowLeastSquaresCoeff r t) * (∑ k : Fin N, Complex.normSq (r k)) +
        ∑ k : Fin N, Complex.normSq (rowLeastSquaresCoeff r t * r k - t k) :=
  colLeastSquaresCoeff_sq_identity r t c

/-- Global optimality of the closed-form column-wise least-squares coefficient. -/
theorem colLeastSquaresCoeff_optimal {N : ℕ} (m t : Fin N → ℂ) (c : ℂ) :
    ∑ i : Fin N, Complex.normSq (colLeastSquaresCoeff m t * m i - t i) ≤
      ∑ i : Fin N, Complex.normSq (c * m i - t i) := by
  rw [colLeastSquaresCoeff_sq_identity m t c]
  have hnonneg : 0 ≤ Complex.normSq (c - colLeastSquaresCoeff m t) *
      (∑ i : Fin N, Complex.normSq (m i)) :=
    mul_nonneg (Complex.normSq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  linarith

/-- Global optimality of the closed-form row-wise least-squares coefficient. -/
theorem rowLeastSquaresCoeff_optimal {N : ℕ} (r t : Fin N → ℂ) (c : ℂ) :
    ∑ k : Fin N, Complex.normSq (rowLeastSquaresCoeff r t * r k - t k) ≤
      ∑ k : Fin N, Complex.normSq (c * r k - t k) :=
  colLeastSquaresCoeff_optimal r t c

/-- Uniqueness of the column-wise least-squares minimizer when the measured column is nonzero. -/
theorem colLeastSquaresCoeff_eq_of_optimal {N : ℕ} {m t : Fin N → ℂ} (hm : m ≠ 0) {c : ℂ}
    (hc : ∑ i : Fin N, Complex.normSq (c * m i - t i) ≤
      ∑ i : Fin N, Complex.normSq (colLeastSquaresCoeff m t * m i - t i)) :
    c = colLeastSquaresCoeff m t := by
  rw [colLeastSquaresCoeff_sq_identity m t c] at hc
  have hsum_pos : 0 < ∑ i : Fin N, Complex.normSq (m i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hle0 : Complex.normSq (c - colLeastSquaresCoeff m t) *
      (∑ i : Fin N, Complex.normSq (m i)) ≤ 0 := by linarith
  have hns : Complex.normSq (c - colLeastSquaresCoeff m t) ≤ 0 :=
    nonpos_of_mul_nonpos_left hle0 hsum_pos
  have hns0 : Complex.normSq (c - colLeastSquaresCoeff m t) = 0 :=
    le_antisymm hns (Complex.normSq_nonneg _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hns0)

/-- Closed-form column-wise input calibration initialization vector `d_in` obtained by
projecting each column of `Mmeas` onto the corresponding column of `target`. -/
noncomputable def algInputInit {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℂ :=
  fun j ↦ colLeastSquaresCoeff (fun i ↦ Mmeas i j) (fun i ↦ target i j)

theorem algInputInit_def {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ) :
    algInputInit Mmeas target =
      fun j ↦ colLeastSquaresCoeff (fun i ↦ Mmeas i j) (fun i ↦ target i j) := rfl

/-- Closed-form row-wise output calibration initialization vector `d_out` given input
coefficients `dIn`. -/
noncomputable def algOutputInit {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    (dIn : Fin N → ℂ) : Fin N → ℂ :=
  fun i ↦ rowLeastSquaresCoeff (fun k ↦ Mmeas i k * dIn k) (fun k ↦ target i k)

theorem algOutputInit_def {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    (dIn : Fin N → ℂ) :
    algOutputInit Mmeas target dIn =
      fun i ↦ rowLeastSquaresCoeff (fun k ↦ Mmeas i k * dIn k) (fun k ↦ target i k) := rfl

/-- Closed-form two-stage least-squares initialization pair `(d_in, d_out)`. -/
noncomputable def algStep1Init {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → ℂ) × (Fin N → ℂ) :=
  let dIn := algInputInit Mmeas target
  (dIn, algOutputInit Mmeas target dIn)

theorem algStep1Init_def {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ) :
    algStep1Init Mmeas target =
      let dIn := algInputInit Mmeas target
      (dIn, algOutputInit Mmeas target dIn) := rfl

/-- Column-wise global optimality of `algInputInit` over all input calibration vectors when output
scaling is identity. -/
theorem algInputInit_optimal {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    (dIn : Fin N → ℂ) :
    ‖calibratedMatrix Mmeas (algInputInit Mmeas target) (fun _ ↦ 1) - target‖ ^ 2 ≤
      ‖calibratedMatrix Mmeas dIn (fun _ ↦ 1) - target‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Matrix.sub_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hopt := colLeastSquaresCoeff_optimal (fun i ↦ Mmeas i j) (fun i ↦ target i j) (dIn j)
  have hL : ∑ i : Fin N, Complex.normSq
        (calibratedMatrix Mmeas (algInputInit Mmeas target) (fun _ ↦ 1) i j - target i j) =
      ∑ i : Fin N, Complex.normSq
        (colLeastSquaresCoeff (fun i ↦ Mmeas i j) (fun i ↦ target i j) * Mmeas i j -
          target i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [calibratedMatrix_apply, one_mul, algInputInit_def, mul_comm]
  have hR : ∑ i : Fin N,
        Complex.normSq (calibratedMatrix Mmeas dIn (fun _ ↦ 1) i j - target i j) =
      ∑ i : Fin N, Complex.normSq (dIn j * Mmeas i j - target i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [calibratedMatrix_apply, one_mul, mul_comm]
  rw [hL, hR]
  exact hopt

/-- Row-wise global optimality of `algOutputInit` over all output calibration vectors for any
fixed input calibration vector `dIn`. -/
theorem algOutputInit_optimal {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ)
    (dIn dOut : Fin N → ℂ) :
    ‖calibratedMatrix Mmeas dIn (algOutputInit Mmeas target dIn) - target‖ ^ 2 ≤
      ‖calibratedMatrix Mmeas dIn dOut - target‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Matrix.sub_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hopt :=
    rowLeastSquaresCoeff_optimal (fun k ↦ Mmeas i k * dIn k) (fun k ↦ target i k) (dOut i)
  have hL : ∑ k : Fin N, Complex.normSq
        (calibratedMatrix Mmeas dIn (algOutputInit Mmeas target dIn) i k - target i k) =
      ∑ k : Fin N, Complex.normSq
        (rowLeastSquaresCoeff (fun k ↦ Mmeas i k * dIn k) (fun k ↦ target i k) *
          (Mmeas i k * dIn k) - target i k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [calibratedMatrix_apply, algOutputInit_def, mul_assoc]
  have hR : ∑ k : Fin N, Complex.normSq (calibratedMatrix Mmeas dIn dOut i k - target i k) =
      ∑ k : Fin N, Complex.normSq (dOut i * (Mmeas i k * dIn k) - target i k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [calibratedMatrix_apply, mul_assoc]
  rw [hL, hR]
  exact hopt

/-- Two-stage monotonicity: the closed-form initialization never increases the squared Frobenius
mismatch relative to the uncalibrated matrix `Mmeas`. -/
theorem algStep1Init_frobenius_le {N : ℕ} (Mmeas target : Matrix (Fin N) (Fin N) ℂ) :
    let init := algStep1Init Mmeas target;
    ‖calibratedMatrix Mmeas init.1 init.2 - target‖ ^ 2 ≤ ‖Mmeas - target‖ ^ 2 := by
  intro init
  have h1 := algOutputInit_optimal Mmeas target (algInputInit Mmeas target) (fun _ ↦ 1)
  have h2 := algInputInit_optimal Mmeas target (fun _ ↦ 1)
  rw [calibratedMatrix_ones] at h2
  exact h1.trans h2

/-- Exact recovery check: if a measured matrix differs from a unitary target (such as the DFT
matrix) by a uniform global phase `φ₀`, the closed-form initialization recovers exact
unit-modulus calibration weights with zero objective value. -/
theorem algStep1Init_exact_phase_unitary {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (φ₀ : ℝ) (lam : ℝ) :
    let Mmeas := Complex.exp (Complex.I * φ₀) • U;
    let init := algStep1Init Mmeas U;
    init.1 = (fun _ ↦ Complex.exp (Complex.I * (-φ₀ : ℝ))) ∧
      init.2 = (fun _ ↦ 1) ∧
      calibrationObjective Mmeas U lam init.1 init.2 = 0 := by
  intro Mmeas init
  have hconj_mul (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hcol_norm : ∀ j : Fin N, ∑ i : Fin N, Complex.normSq (U i j) = 1 := fun j ↦ by
    have hjj := congr_fun (congr_fun hUU j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
    have hnorm : (∑ i : Fin N, (Complex.normSq (U i j) : ℂ)) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hjj
      rw [Matrix.conjTranspose_apply]; exact (hconj_mul (U i j)).symm
    exact_mod_cast hnorm
  have hMnorm : ∀ j : Fin N, ∑ i : Fin N, Complex.normSq (Mmeas i j) = 1 := fun j ↦ by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hcol_norm j)
    simp [Mmeas, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hdIn : init.1 = fun _ ↦ Complex.exp (Complex.I * (-φ₀ : ℝ)) := by
    funext j
    simp only [init, algStep1Init_def, algInputInit_def, colLeastSquaresCoeff_def, hMnorm j,
      Complex.ofReal_one, div_one]
    have hsum : ∑ i : Fin N, star (Mmeas i j) * U i j =
        Complex.exp (Complex.I * (-φ₀ : ℝ)) * ∑ i : Fin N, (Complex.normSq (U i j) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hstar : star (Complex.exp (Complex.I * (φ₀ : ℂ))) =
          Complex.exp (Complex.I * (-φ₀ : ℝ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]
      simp only [Mmeas, Matrix.smul_apply, smul_eq_mul, star_mul, hstar]
      calc star (U i j) * Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) * U i j
        _ = Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) * (star (U i j) * U i j) := by ring
        _ = Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) * (Complex.normSq (U i j) : ℂ) := by
            rw [hconj_mul]
    rw [hsum, show (∑ i : Fin N, (Complex.normSq (U i j) : ℂ)) = 1 by exact_mod_cast hcol_norm j,
      mul_one]
  have hMprod : ∀ i k : Fin N, Mmeas i k * init.1 k = U i k := fun i k ↦ by
    rw [hdIn]; simp only [Mmeas, Matrix.smul_apply, smul_eq_mul]
    rw [mul_comm (Complex.exp _) (U i k), mul_assoc, ← Complex.exp_add]
    have hzero : Complex.I * (φ₀ : ℂ) + Complex.I * ((-φ₀ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [hzero, Complex.exp_zero, mul_one]
  have hrow_norm : ∀ i : Fin N, ∑ k : Fin N, Complex.normSq (U i k) = 1 := fun i ↦ by
    have hUU' : U * Uᴴ = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    have hii := congr_fun (congr_fun hUU' i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
    have hnorm : (∑ k : Fin N, (Complex.normSq (U i k) : ℂ)) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hii
      rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj',
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    exact_mod_cast hnorm
  have hdOut : init.2 = fun _ ↦ 1 := by
    funext i
    simp only [init, algStep1Init_def, algOutputInit_def, rowLeastSquaresCoeff_def]
    simp_rw [show ∀ k, Mmeas i k * algInputInit Mmeas U k = U i k from fun k ↦ hMprod i k]
    rw [hrow_norm i, Complex.ofReal_one, div_one]
    have hsum : ∑ k : Fin N, star (U i k) * U i k =
        ∑ k : Fin N, (Complex.normSq (U i k) : ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ hconj_mul (U i k)
    rw [hsum]; exact_mod_cast hrow_norm i
  refine ⟨hdIn, hdOut, calibrationObjective_eq_zero_of_exact Mmeas U lam ?_ ?_ ?_⟩
  · ext i j; rw [calibratedMatrix_apply, congr_fun hdOut i, one_mul, hMprod i j]
  · intro n; rw [hdIn]; simp [Complex.norm_exp]
  · intro n; rw [hdOut]; simp

/-- Exact recovery check specialized to a phase-shifted DFT matrix. -/
theorem algStep1Init_exact_phase_dft (N : ℕ) [NeZero N] (φ₀ : ℝ) (lam : ℝ) :
    let Mmeas := Complex.exp (Complex.I * φ₀) • Matrix.dftMatrix N;
    let init := algStep1Init Mmeas (Matrix.dftMatrix N);
    init.1 = (fun _ ↦ Complex.exp (Complex.I * (-φ₀ : ℝ))) ∧
      init.2 = (fun _ ↦ 1) ∧
      calibrationObjective Mmeas (Matrix.dftMatrix N) lam init.1 init.2 = 0 :=
  algStep1Init_exact_phase_unitary (Matrix.dftMatrix_mem_unitaryGroup N) φ₀ lam

/-- Phase-perturbed starting pair `(e^{jδ} d_in, e^{jδ} d_out)` generated for multi-start
calibration refinement. -/
noncomputable def algPerturbedStart {N : ℕ} (δ : ℝ) (dIn₀ dOut₀ : Fin N → ℂ) :
    (Fin N → ℂ) × (Fin N → ℂ) :=
  (Complex.exp (Complex.I * δ) • dIn₀, Complex.exp (Complex.I * δ) • dOut₀)

theorem algPerturbedStart_def {N : ℕ} (δ : ℝ) (dIn₀ dOut₀ : Fin N → ℂ) :
    algPerturbedStart δ dIn₀ dOut₀ =
      (Complex.exp (Complex.I * δ) • dIn₀, Complex.exp (Complex.I * δ) • dOut₀) := rfl

@[simp] theorem algPerturbedStart_zero {N : ℕ} (dIn₀ dOut₀ : Fin N → ℂ) :
    algPerturbedStart 0 dIn₀ dOut₀ = (dIn₀, dOut₀) := by
  simp [algPerturbedStart_def]

theorem algPerturbedStart_norm_eq {N : ℕ} (δ : ℝ) (dIn₀ dOut₀ : Fin N → ℂ) (n : Fin N) :
    ‖(algPerturbedStart δ dIn₀ dOut₀).1 n‖ = ‖dIn₀ n‖ ∧
      ‖(algPerturbedStart δ dIn₀ dOut₀).2 n‖ = ‖dOut₀ n‖ := by
  simp [algPerturbedStart_def, Complex.norm_exp]

/-- Uniform phase perturbation shifts the calibrated matrix by `e^{2jδ}`. -/
theorem calibratedMatrix_algPerturbedStart {N : ℕ} (δ : ℝ) (Mmeas : Matrix (Fin N) (Fin N) ℂ)
    (dIn₀ dOut₀ : Fin N → ℂ) :
    let p := algPerturbedStart δ dIn₀ dOut₀;
    calibratedMatrix Mmeas p.1 p.2 =
      Complex.exp (2 * Complex.I * δ) • calibratedMatrix Mmeas dIn₀ dOut₀ := by
  ext i j
  simp only [algPerturbedStart_def, calibratedMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply]
  calc Complex.exp (Complex.I * (δ : ℂ)) * dOut₀ i * Mmeas i j *
        (Complex.exp (Complex.I * (δ : ℂ)) * dIn₀ j)
    _ = (Complex.exp (Complex.I * (δ : ℂ)) * Complex.exp (Complex.I * (δ : ℂ))) *
          (dOut₀ i * Mmeas i j * dIn₀ j) := by ring
    _ = Complex.exp (2 * Complex.I * (δ : ℂ)) * (dOut₀ i * Mmeas i j * dIn₀ j) := by
        rw [← Complex.exp_add]; congr 2; ring

/-- Multi-start best candidate selection returning a pair among `S` starts achieving the minimum
value of the calibration objective `J`. -/
noncomputable def algMultiStartBest {N S : ℕ} (hS : 0 < S)
    (Mmeas target : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (candidates : Fin S → (Fin N → ℂ) × (Fin N → ℂ)) :
    (Fin N → ℂ) × (Fin N → ℂ) :=
  candidates (Finset.exists_min_image (Finset.univ : Finset (Fin S))
    (fun s ↦ calibrationObjective Mmeas target lam (candidates s).1 (candidates s).2)
    ⟨⟨0, hS⟩, Finset.mem_univ _⟩).choose

theorem algMultiStartBest_def {N S : ℕ} (hS : 0 < S)
    (Mmeas target : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (candidates : Fin S → (Fin N → ℂ) × (Fin N → ℂ)) :
    algMultiStartBest hS Mmeas target lam candidates =
      candidates (Finset.exists_min_image (Finset.univ : Finset (Fin S))
        (fun s ↦ calibrationObjective Mmeas target lam (candidates s).1 (candidates s).2)
        ⟨⟨0, hS⟩, Finset.mem_univ _⟩).choose := rfl

/-- Final calibrated transmission matrix returned by multi-start calibration selection. -/
noncomputable def algCalibratedMatrix {N S : ℕ} (hS : 0 < S)
    (Mmeas target : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (candidates : Fin S → (Fin N → ℂ) × (Fin N → ℂ)) :
    Matrix (Fin N) (Fin N) ℂ :=
  let best := algMultiStartBest hS Mmeas target lam candidates
  calibratedMatrix Mmeas best.1 best.2

theorem algCalibratedMatrix_def {N S : ℕ} (hS : 0 < S)
    (Mmeas target : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (candidates : Fin S → (Fin N → ℂ) × (Fin N → ℂ)) :
    algCalibratedMatrix hS Mmeas target lam candidates =
      let best := algMultiStartBest hS Mmeas target lam candidates
      calibratedMatrix Mmeas best.1 best.2 := rfl

theorem algMultiStartBest_mem_range {N S : ℕ} (hS : 0 < S)
    (Mmeas target : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (candidates : Fin S → (Fin N → ℂ) × (Fin N → ℂ)) :
    algMultiStartBest hS Mmeas target lam candidates ∈ Set.range candidates :=
  ⟨_, rfl⟩

/-- Optimality of the multi-start selection step: the selected calibration pair attains objective
value at most that of every candidate start. -/
theorem algMultiStartBest_le {N S : ℕ} (hS : 0 < S)
    (Mmeas target : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (candidates : Fin S → (Fin N → ℂ) × (Fin N → ℂ)) (s : Fin S) :
    let best := algMultiStartBest hS Mmeas target lam candidates;
    calibrationObjective Mmeas target lam best.1 best.2 ≤
      calibrationObjective Mmeas target lam (candidates s).1 (candidates s).2 :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin S))
    (fun s ↦ calibrationObjective Mmeas target lam (candidates s).1 (candidates s).2)
    ⟨⟨0, hS⟩, Finset.mem_univ _⟩).choose_spec.2 s (Finset.mem_univ s)

end Papers.arxiv_2603_24604
