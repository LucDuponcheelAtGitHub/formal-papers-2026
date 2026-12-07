module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Symplectic Constraints in
   Quantum Reaction Dynamics: Squeezed-State Suppression and Candidate Width Scales",
   arXiv:2604.10625 (v1), https://arxiv.org/abs/2604.10625. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import PaperLib.InformationTheory.QuantumChannel.GaussianState
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Squeezed-State Covariance Geometry, Wigner Distribution, and Bath-Action Diagnostics

This module formalizes Sections 3 and 4.2 (Wick--Isserlis Gaussian moments) of Stephen Wiggins,
"Symplectic Constraints in Quantum Reaction Dynamics: Squeezed-State Suppression and Candidate
Width Scales" (`arXiv:2604.10625v2`).

## Main declarations

* `Papers.arxiv_2604_10625.candidateWidthTwoDof`,
  `Papers.arxiv_2604_10625.candidateWidthMultiDof`: classical candidate bottleneck width scales.
* `Papers.arxiv_2604_10625.squeezingMatrix`, `Papers.arxiv_2604_10625.squeezedCovMatrix`,
  `Papers.arxiv_2604_10625.symplecticEigenvalues_squeezedCovMatrix`,
  `Papers.arxiv_2604_10625.squeezedGaussianState`: single-mode squeezed covariance matrix,
  linear symplectic congruence invariance (constant symplectic eigenvalue `ħ / 2`), and
  embedding into `QuantumInformation.GaussianState Unit`.
* `Papers.arxiv_2604_10625.squeezedWignerDensity`,
  `Papers.arxiv_2604_10625.squeezedWignerMeasure`,
  `Papers.arxiv_2604_10625.squeezedWigner_wick_moment`: squeezed-vacuum Wigner probability
  measure on `ℝ × ℝ`, verification of its covariance matrix via phase-space integrals, and
  all-orders Wick--Isserlis moments.
* `Papers.arxiv_2604_10625.bathAction`, `Papers.arxiv_2604_10625.expectedBathAction`,
  `Papers.arxiv_2604_10625.actionAreaScale`, `Papers.arxiv_2604_10625.expectedBathActionSq`,
  `Papers.arxiv_2604_10625.geomThreshold`, `Papers.arxiv_2604_10625.depletionThreshold`:
  harmonic bath action, phase-space expectations `⟨J₂⟩_s` and `⟨α J₂²⟩_s`, action-area scale
  `a_sq(s)`, and geometric/reactive-energy depletion thresholds.

## Source correspondence

Compiled source: `QM_symplectic_camel_Arxiv_resubmission.tex`
(`arXiv:2604.10625v2`):
* `\label{eq:ccand_two_dof}` (L254--L260): `candidateWidthTwoDof`, `candidateWidthMultiDof`.
* `\label{eq:covariance}` (L272--L283, L311--L315): `squeezedCovMatrix`, `squeezingMatrix`,
  `squeezingMatrix_mem_symplecticGroup`, `symplecticEigenvalues_squeezedCovMatrix`,
  `squeezedGaussianState`.
* `\label{eq:wigner_squeezed}` (L286--L291): `squeezedWignerDensity`, `squeezedWignerMeasure`,
  `squeezedWignerMeasure_eq_withDensity`, `integral_squeezedWignerDensity_eq_one`,
  `integral_q_sq_squeezedWigner`, `integral_p_sq_squeezedWigner`,
  `integral_q_mul_p_squeezedWigner`.
* `\label{eq:J_exp}`, `\label{eq:a_sq}` (L297--L324): `bathAction`, `expectedBathAction`,
  `expectedBathAction_eq`, `actionAreaScale`, `actionAreaScale_eq`.
* `\label{eq:sgeom_def}`, `\label{eq:sdep}` (L358--L383):
  `geomThreshold`, `actionAreaScale_geomThreshold`, `quadEffectiveReactiveEnergy`,
  `depletionThreshold`, `quadEffectiveReactiveEnergy_depletionThreshold`.
* `\label{eq:wick_moments}`, `\label{eq:J2_squared_expectation}` (L468--L485):
  `squeezedWigner_wick_moment`, `squeezedWigner_odd_moment_q`, `squeezedWigner_odd_moment_p`,
  `expectedBathActionSq`, `integral_alpha_bathAction_sq`, `expectedBathActionSq_eq_quadratic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped Nat NNReal

namespace Papers.arxiv_2604_10625

/-! ### 1. Classical Candidate Bottleneck Width Scales -/

section CandidateWidth

/-- Classical candidate bottleneck width scale `2 * π * J2Max` for a two-degree-of-freedom
saddle--center model. -/
def candidateWidthTwoDof (J2Max : ℝ) : ℝ := 2 * Real.pi * J2Max

theorem candidateWidthTwoDof_def (J2Max : ℝ) :
    candidateWidthTwoDof J2Max = 2 * Real.pi * J2Max := by
  rw [candidateWidthTwoDof]

/-- Classical candidate bottleneck width scale `2 * π * min_k JMax k` for a multi-dimensional
normal form with `d` nonzero bath modes (`[NeZero d]`). -/
def candidateWidthMultiDof {d : ℕ} [NeZero d] (JMax : Fin d → ℝ) : ℝ :=
  2 * Real.pi * Finset.univ.inf' Finset.univ_nonempty JMax

theorem candidateWidthMultiDof_def {d : ℕ} [NeZero d] (JMax : Fin d → ℝ) :
    candidateWidthMultiDof JMax =
      2 * Real.pi * Finset.univ.inf' Finset.univ_nonempty JMax := by
  rw [candidateWidthMultiDof]

/-- In one bath degree of freedom (`d = 1`), `candidateWidthMultiDof` reduces to
`candidateWidthTwoDof`. -/
@[simp]
theorem candidateWidthMultiDof_one (J2Max : ℝ) :
    candidateWidthMultiDof (fun _ : Fin 1 ↦ J2Max) = candidateWidthTwoDof J2Max := by
  simp [candidateWidthMultiDof_def, candidateWidthTwoDof_def]

end CandidateWidth

/-! ### 2. Squeezed Covariance Matrix and Symplectic Invariance -/

section SymplecticCovariance

/-- Linear symplectic squeezing matrix `diag(exp (-s), exp s)` on `Fin 1 ⊕ Fin 1`. -/
def squeezingMatrix (s : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun _ ↦ Real.exp (-s)) 0 0
    (Matrix.diagonal fun _ ↦ Real.exp s)

theorem squeezingMatrix_def (s : ℝ) :
    squeezingMatrix s =
      Matrix.fromBlocks (Matrix.diagonal fun _ ↦ Real.exp (-s)) 0 0
        (Matrix.diagonal fun _ ↦ Real.exp s) := by
  rw [squeezingMatrix]

/-- Single-mode squeezed covariance matrix `(ħ / 2) * diag(exp (-2s), exp (2s))` indexed by
`Fin 1 ⊕ Fin 1`. -/
def squeezedCovMatrix (ħ s : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun _ ↦ ħ / 2 * Real.exp (-2 * s)) 0 0
    (Matrix.diagonal fun _ ↦ ħ / 2 * Real.exp (2 * s))

theorem squeezedCovMatrix_def (ħ s : ℝ) :
    squeezedCovMatrix ħ s =
      Matrix.fromBlocks (Matrix.diagonal fun _ ↦ ħ / 2 * Real.exp (-2 * s)) 0 0
        (Matrix.diagonal fun _ ↦ ħ / 2 * Real.exp (2 * s)) := by
  rw [squeezedCovMatrix]

/-- The linear squeezing matrix `squeezingMatrix s` lies in `Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem squeezingMatrix_mem_symplecticGroup (s : ℝ) :
    squeezingMatrix s ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
  rw [squeezingMatrix_def, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [← Real.exp_add]

/-- At `s = 0`, the covariance matrix reduces to the isotropic vacuum covariance `(ħ / 2) • 1`. -/
theorem squeezedCovMatrix_zero (ħ : ℝ) :
    squeezedCovMatrix ħ 0 = (ħ / 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [squeezedCovMatrix_def]

/-- Congruence relation `Σ_s = S_s * Σ_0 * S_sᵀ` relating the squeezed covariance matrix to the
isotropic vacuum covariance via `squeezingMatrix s`. -/
theorem squeezedCovMatrix_eq_conj (ħ s : ℝ) :
    squeezedCovMatrix ħ s =
      squeezingMatrix s * squeezedCovMatrix ħ 0 * (squeezingMatrix s)ᵀ := by
  rw [squeezedCovMatrix_def, squeezingMatrix_def, squeezedCovMatrix_zero]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j
  · simp only [neg_mul, Fin.zero_eta, Fin.isValue, fromBlocks_apply₁₁, diagonal_apply_eq,
      fromBlocks_diagonal, Algebra.mul_smul_comm, mul_one, diagonal_transpose, mul_diagonal,
      Matrix.smul_apply, Sum.elim_inl, smul_eq_mul]
    rw [show -(2 * s) = (-s) + (-s) by ring, Real.exp_add]; ring
  · simp
  · simp
  · simp only [Fin.zero_eta, Fin.isValue, fromBlocks_apply₂₂, diagonal_apply_eq,
      fromBlocks_diagonal, Algebra.mul_smul_comm, mul_one, diagonal_transpose, mul_diagonal,
      Matrix.smul_apply, Sum.elim_inr, smul_eq_mul]
    rw [show (2 * s) = s + s by ring, Real.exp_add]; ring

/-- For `0 < ħ`, `squeezedCovMatrix ħ s` is positive definite for every squeeze parameter `s`. -/
theorem squeezedCovMatrix_posDef {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) :
    (squeezedCovMatrix ħ s).PosDef := by
  have h0 : (squeezedCovMatrix ħ 0).PosDef := by
    rw [squeezedCovMatrix_zero]
    exact PosDef.one.smul (by positivity)
  rw [squeezedCovMatrix_eq_conj]
  exact h0.mul_mul_transpose_of_mem_symplecticGroup (squeezingMatrix_mem_symplecticGroup s)

/-- Symplectic eigenvalue invariance: for every `s : ℝ` and `0 < ħ`, the unique symplectic
eigenvalue of `squeezedCovMatrix ħ s` remains fixed at `ħ / 2`. -/
@[simp]
theorem symplecticEigenvalues_squeezedCovMatrix {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) :
    (squeezedCovMatrix_posDef hħ s).symplecticEigenvalues = fun _ ↦ ħ / 2 := by
  have h1 : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).PosDef := PosDef.one
  have h0 : (squeezedCovMatrix ħ 0).PosDef := by
    rw [squeezedCovMatrix_zero]
    exact h1.smul (by positivity)
  have hconj :
      ((squeezingMatrix s * squeezedCovMatrix ħ 0 * (squeezingMatrix s)ᵀ).PosDef) := by
    rw [← squeezedCovMatrix_eq_conj]
    exact squeezedCovMatrix_posDef hħ s
  have hinv := PosDef.symplecticEigenvalues_mul_mul_transpose h0
    (squeezingMatrix_mem_symplecticGroup s) hconj
  have hsmul : ((ħ / 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).PosDef :=
    h1.smul (by positivity)
  have h0_eig : h0.symplecticEigenvalues = fun _ ↦ ħ / 2 := by
    calc
      h0.symplecticEigenvalues = hsmul.symplecticEigenvalues :=
        PosDef.symplecticEigenvalues_congr (squeezedCovMatrix_zero ħ) h0 hsmul
      _ = fun i ↦ ħ / 2 * h1.symplecticEigenvalues i :=
        PosDef.symplecticEigenvalues_smul h1 (by positivity) hsmul
      _ = fun _ ↦ ħ / 2 := by simp [PosDef.symplecticEigenvalues_one]
  exact (PosDef.symplecticEigenvalues_congr (squeezedCovMatrix_eq_conj ħ s)
    (squeezedCovMatrix_posDef hħ s) hconj).trans (hinv.trans h0_eig)

/-- Single-mode squeezed vacuum represented as a canonical `QuantumInformation.GaussianState Unit`
(normalized so the vacuum covariance equals the identity matrix). -/
def squeezedGaussianState (s : ℝ) : QuantumInformation.GaussianState Unit where
  cov := Matrix.of fun (_, a) (_, b) ↦
    if a = 0 ∧ b = 0 then Real.exp (-2 * s)
    else if a = 1 ∧ b = 1 then Real.exp (2 * s)
    else 0
  mean := 0
  isSymm := by
    ext ⟨_, a⟩ ⟨_, b⟩
    fin_cases a <;> fin_cases b <;> simp
  uncertainty := by
    let Γ : Matrix (Unit × Fin 2) (Unit × Fin 2) ℝ := Matrix.of fun (_, a) (_, b) ↦
      if a = 0 ∧ b = 0 then Real.exp (-2 * s)
      else if a = 1 ∧ b = 1 then Real.exp (2 * s)
      else 0
    have hSymm : Γ.IsSymm := by
      ext ⟨_, a⟩ ⟨_, b⟩
      fin_cases a <;> fin_cases b <;> simp [Γ]
    rw [QuantumInformation.posSemidef_ofReal_add_I_smul_iff hSymm
      (QuantumInformation.sympForm_transpose Unit)]
    intro w
    have hnorm : ‖star w ⬝ᵥ (QuantumInformation.sympForm Unit).map Complex.ofReal *ᵥ w‖ =
        2 * |(w ((), 0)).re * (w ((), 1)).im - (w ((), 1)).re * (w ((), 0)).im| := by
      rw [QuantumInformation.dotProduct_mulVec_skew_complex
        (QuantumInformation.sympForm_transpose Unit), norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
      congr 2
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        QuantumInformation.sympForm_apply, QuantumInformation.omegaBlock_apply]
      ring
    have hre : (star w ⬝ᵥ Γ.map Complex.ofReal *ᵥ w).re =
        Real.exp (-2 * s) * ((w ((), 0)).re ^ 2 + (w ((), 0)).im ^ 2) +
          Real.exp (2 * s) * ((w ((), 1)).re ^ 2 + (w ((), 1)).im ^ 2) := by
      rw [QuantumInformation.re_dotProduct_mulVec_ofReal]
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Γ]
      ring
    rw [hnorm, hre]
    set a := (w ((), 0)).re
    set b := (w ((), 0)).im
    set c := (w ((), 1)).re
    set d := (w ((), 1)).im
    have hsq1 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hsq2 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp1 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have hid_pos :
        Real.exp (-s) ^ 2 * (a ^ 2 + b ^ 2) + Real.exp s ^ 2 * (c ^ 2 + d ^ 2) -
          2 * (a * d - c * b) =
          (Real.exp (-s) * a - Real.exp s * d) ^ 2 + (Real.exp (-s) * b + Real.exp s * c) ^ 2 := by
      linear_combination 2 * (a * d - c * b) * hexp1
    have hid_neg :
        Real.exp (-s) ^ 2 * (a ^ 2 + b ^ 2) + Real.exp s ^ 2 * (c ^ 2 + d ^ 2) +
          2 * (a * d - c * b) =
          (Real.exp (-s) * a + Real.exp s * d) ^ 2 + (Real.exp (-s) * b - Real.exp s * c) ^ 2 := by
      linear_combination -2 * (a * d - c * b) * hexp1
    rw [hsq1, hsq2]
    rcases abs_choice (a * d - c * b) with h | h <;> rw [h]
    · linarith [sq_nonneg (Real.exp (-s) * a - Real.exp s * d),
        sq_nonneg (Real.exp (-s) * b + Real.exp s * c), hid_pos]
    · linarith [sq_nonneg (Real.exp (-s) * a + Real.exp s * d),
        sq_nonneg (Real.exp (-s) * b - Real.exp s * c), hid_neg]

/-- At `s = 0`, `squeezedGaussianState 0` coincides with
`QuantumInformation.GaussianState.vacuum`. -/
@[simp]
theorem squeezedGaussianState_zero :
    squeezedGaussianState 0 = QuantumInformation.GaussianState.vacuum Unit := by
  refine QuantumInformation.GaussianState.ext ?_ ?_
  · ext ⟨_, a⟩ ⟨_, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [squeezedGaussianState, QuantumInformation.GaussianState.vacuum_def,
        QuantumInformation.GaussianState.displacedVacuum_cov]
  · simp [squeezedGaussianState, QuantumInformation.GaussianState.vacuum_def,
      QuantumInformation.GaussianState.displacedVacuum_mean]

end SymplecticCovariance

/-! ### 3. Squeezed Wigner Measure and Wick--Isserlis Moments -/

section SqueezedWigner

/-- Position variance `ħ / 2 * exp (-2s)` in `ℝ≥0` (using `.toNNReal` for nonnegativity). -/
def squeezedVarQ (ħ s : ℝ) : ℝ≥0 := (ħ / 2 * Real.exp (-2 * s)).toNNReal

/-- Momentum variance `ħ / 2 * exp (2s)` in `ℝ≥0` (using `.toNNReal` for nonnegativity). -/
def squeezedVarP (ħ s : ℝ) : ℝ≥0 := (ħ / 2 * Real.exp (2 * s)).toNNReal

theorem squeezedVarQ_def (ħ s : ℝ) :
    squeezedVarQ ħ s = (ħ / 2 * Real.exp (-2 * s)).toNNReal := by
  rw [squeezedVarQ]

theorem squeezedVarP_def (ħ s : ℝ) :
    squeezedVarP ħ s = (ħ / 2 * Real.exp (2 * s)).toNNReal := by
  rw [squeezedVarP]

@[simp]
theorem coe_squeezedVarQ {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    (squeezedVarQ ħ s : ℝ) = ħ / 2 * Real.exp (-2 * s) :=
  Real.coe_toNNReal _ (by positivity)

@[simp]
theorem coe_squeezedVarP {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    (squeezedVarP ħ s : ℝ) = ħ / 2 * Real.exp (2 * s) :=
  Real.coe_toNNReal _ (by positivity)

theorem squeezedVarQ_ne_zero {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) : squeezedVarQ ħ s ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_squeezedVarQ hħ.le]
  positivity

theorem squeezedVarP_ne_zero {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) : squeezedVarP ħ s ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_squeezedVarP hħ.le]
  positivity

/-- Squeezed-vacuum Wigner probability measure on phase space `ℝ × ℝ`, defined as the product of
independent zero-mean Gaussians with variances `ħ / 2 * exp (-2s)` and `ħ / 2 * exp (2s)`. -/
def squeezedWignerMeasure (ħ s : ℝ) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal 0 (squeezedVarQ ħ s)).prod
    (ProbabilityTheory.gaussianReal 0 (squeezedVarP ħ s))

theorem squeezedWignerMeasure_def (ħ s : ℝ) :
    squeezedWignerMeasure ħ s =
      (ProbabilityTheory.gaussianReal 0 (squeezedVarQ ħ s)).prod
        (ProbabilityTheory.gaussianReal 0 (squeezedVarP ħ s)) := by
  rw [squeezedWignerMeasure]

instance instIsProbabilityMeasureSqueezedWignerMeasure (ħ s : ℝ) :
    IsProbabilityMeasure (squeezedWignerMeasure ħ s) := by
  rw [squeezedWignerMeasure_def]
  infer_instance

/-- Squeezed-vacuum Wigner density `(π * ħ)⁻¹ * exp (-((exp (2s) * q² + exp (-2s) * p²) / ħ))`. -/
def squeezedWignerDensity (ħ s q p : ℝ) : ℝ :=
  (Real.pi * ħ)⁻¹ * Real.exp (-((Real.exp (2 * s) * q ^ 2 + Real.exp (-2 * s) * p ^ 2) / ħ))

theorem squeezedWignerDensity_def (ħ s q p : ℝ) :
    squeezedWignerDensity ħ s q p =
      (Real.pi * ħ)⁻¹ *
        Real.exp (-((Real.exp (2 * s) * q ^ 2 + Real.exp (-2 * s) * p ^ 2) / ħ)) := by
  rw [squeezedWignerDensity]

theorem squeezedWignerDensity_nonneg {ħ : ℝ} (hħ : 0 ≤ ħ) (s q p : ℝ) :
    0 ≤ squeezedWignerDensity ħ s q p := by
  rw [squeezedWignerDensity_def]
  positivity

/-- Product factorization of the squeezed Wigner density into 1D `gaussianPDFReal` densities. -/
theorem squeezedWignerDensity_eq_gaussianPDFReal {ħ : ℝ} (hħ : 0 < ħ) (s q p : ℝ) :
    squeezedWignerDensity ħ s q p =
      ProbabilityTheory.gaussianPDFReal 0 (squeezedVarQ ħ s) q *
        ProbabilityTheory.gaussianPDFReal 0 (squeezedVarP ħ s) p := by
  rw [squeezedWignerDensity_def, ProbabilityTheory.gaussianPDFReal_def,
    ProbabilityTheory.gaussianPDFReal_def, coe_squeezedVarQ hħ.le, coe_squeezedVarP hħ.le]
  have h1 : 2 * Real.pi * (ħ / 2 * Real.exp (-2 * s)) = Real.pi * ħ * Real.exp (-2 * s) := by ring
  have h2 : 2 * Real.pi * (ħ / 2 * Real.exp (2 * s)) = Real.pi * ħ * Real.exp (2 * s) := by ring
  have hsqrt :
      Real.sqrt (Real.pi * ħ * Real.exp (-2 * s)) *
        Real.sqrt (Real.pi * ħ * Real.exp (2 * s)) = Real.pi * ħ := by
    rw [← Real.sqrt_mul (by positivity)]
    have hexp : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by
      rw [← Real.exp_add]; simp
    have hprod :
        Real.pi * ħ * Real.exp (-2 * s) * (Real.pi * ħ * Real.exp (2 * s)) = (Real.pi * ħ) ^ 2 := by
      calc
        Real.pi * ħ * Real.exp (-2 * s) * (Real.pi * ħ * Real.exp (2 * s)) =
            (Real.pi * ħ) ^ 2 * (Real.exp (-2 * s) * Real.exp (2 * s)) := by ring
        _ = (Real.pi * ħ) ^ 2 := by rw [hexp, mul_one]
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hexpq : -(q - 0) ^ 2 / (2 * (ħ / 2 * Real.exp (-2 * s))) =
      -(Real.exp (2 * s) * q ^ 2 / ħ) := by
    have hinv : (Real.exp (-2 * s))⁻¹ = Real.exp (2 * s) := by
      rw [← Real.exp_neg]; congr 1; ring
    calc
      -(q - 0) ^ 2 / (2 * (ħ / 2 * Real.exp (-2 * s))) =
          -(Real.exp (-2 * s))⁻¹ * q ^ 2 / ħ := by
        field_simp [hħ.ne', (Real.exp_pos (-2 * s)).ne']
        ring
      _ = -(Real.exp (2 * s) * q ^ 2 / ħ) := by rw [hinv]; ring
  have hexpp : -(p - 0) ^ 2 / (2 * (ħ / 2 * Real.exp (2 * s))) =
      -(Real.exp (-2 * s) * p ^ 2 / ħ) := by
    have hinv : (Real.exp (2 * s))⁻¹ = Real.exp (-2 * s) := by
      rw [← Real.exp_neg]; congr 1; ring
    calc
      -(p - 0) ^ 2 / (2 * (ħ / 2 * Real.exp (2 * s))) =
          -(Real.exp (2 * s))⁻¹ * p ^ 2 / ħ := by
        field_simp [hħ.ne', (Real.exp_pos (2 * s)).ne']
        ring
      _ = -(Real.exp (-2 * s) * p ^ 2 / ħ) := by rw [hinv]; ring
  rw [h1, h2]
  simp only [hexpq, hexpp]
  calc
    (Real.pi * ħ)⁻¹ * Real.exp (-((Real.exp (2 * s) * q ^ 2 + Real.exp (-2 * s) * p ^ 2) / ħ)) =
        (Real.pi * ħ)⁻¹ * (Real.exp (-(Real.exp (2 * s) * q ^ 2 / ħ)) *
          Real.exp (-(Real.exp (-2 * s) * p ^ 2 / ħ))) := by
      rw [← Real.exp_add]; congr 2; ring
    _ = (Real.sqrt (Real.pi * ħ * Real.exp (-2 * s)) *
          Real.sqrt (Real.pi * ħ * Real.exp (2 * s)))⁻¹ *
          (Real.exp (-(Real.exp (2 * s) * q ^ 2 / ħ)) *
          Real.exp (-(Real.exp (-2 * s) * p ^ 2 / ħ))) := by
      rw [hsqrt]
    _ = (Real.sqrt (Real.pi * ħ * Real.exp (-2 * s)))⁻¹ *
          Real.exp (-(Real.exp (2 * s) * q ^ 2 / ħ)) *
          ((Real.sqrt (Real.pi * ħ * Real.exp (2 * s)))⁻¹ *
            Real.exp (-(Real.exp (-2 * s) * p ^ 2 / ħ))) := by
      rw [mul_inv]; ring

/-- For `0 < ħ`, `squeezedWignerMeasure ħ s` is absolutely continuous with respect to Lebesgue
measure on `ℝ × ℝ` with density `squeezedWignerDensity ħ s`. -/
theorem squeezedWignerMeasure_eq_withDensity {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) :
    squeezedWignerMeasure ħ s =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun z ↦ ENNReal.ofReal (squeezedWignerDensity ħ s z.1 z.2)) := by
  rw [squeezedWignerMeasure_def,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (squeezedVarQ_ne_zero hħ s),
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (squeezedVarP_ne_zero hħ s),
    MeasureTheory.prod_withDensity (ProbabilityTheory.measurable_gaussianPDF _ _)
      (ProbabilityTheory.measurable_gaussianPDF _ _)]
  change Measure.withDensity ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
  rw [Measure.volume_eq_prod]
  congr 1
  ext z
  rw [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDF_def,
    ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    ← squeezedWignerDensity_eq_gaussianPDFReal hħ]

/-- Integration against `squeezedWignerMeasure ħ s` equals Lebesgue integration weighted by the
squeezed Wigner density `squeezedWignerDensity ħ s`. -/
theorem integral_squeezedWignerMeasure_eq_integral_density {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ)
    (f : ℝ × ℝ → ℝ) :
    ∫ z, f z ∂(squeezedWignerMeasure ħ s) =
      ∫ z : ℝ × ℝ, squeezedWignerDensity ħ s z.1 z.2 * f z := by
  rw [squeezedWignerMeasure_eq_withDensity hħ s,
    integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal (by
        unfold squeezedWignerDensity
        fun_prop))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  ext z
  rw [ENNReal.toReal_ofReal (squeezedWignerDensity_nonneg hħ.le s z.1 z.2), smul_eq_mul]

/-- The squeezed Wigner density has total phase-space integral `1`. -/
theorem integral_squeezedWignerDensity_eq_one {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) :
    ∫ z : ℝ × ℝ, squeezedWignerDensity ħ s z.1 z.2 = 1 := by
  have h := integral_squeezedWignerMeasure_eq_integral_density hħ s (fun _ ↦ 1)
  simpa using h.symm

/-- Integrability of any product monomial `q ^ a * p ^ b` under `squeezedWignerMeasure ħ s`. -/
theorem integrable_pow_mul_pow_squeezedWigner (ħ s : ℝ) (a b : ℕ) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ a * z.2 ^ b) (squeezedWignerMeasure ħ s) := by
  rw [squeezedWignerMeasure_def]
  have ha_lp :
      MemLp (id : ℝ → ℝ) a (ProbabilityTheory.gaussianReal 0 (squeezedVarQ ħ s)) := by
    simpa using ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := squeezedVarQ ħ s)
      a (by simp)
  have hb_lp :
      MemLp (id : ℝ → ℝ) b (ProbabilityTheory.gaussianReal 0 (squeezedVarP ħ s)) := by
    simpa using ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := squeezedVarP ħ s)
      b (by simp)
  have ha : Integrable (fun q : ℝ ↦ q ^ a) (ProbabilityTheory.gaussianReal 0 (squeezedVarQ ħ s)) :=
    ha_lp.integrable_norm_pow'.mono (by fun_prop) (ae_of_all _ fun x ↦ by simp [norm_pow])
  have hb : Integrable (fun p : ℝ ↦ p ^ b) (ProbabilityTheory.gaussianReal 0 (squeezedVarP ħ s)) :=
    hb_lp.integrable_norm_pow'.mono (by fun_prop) (ae_of_all _ fun x ↦ by simp [norm_pow])
  exact ha.mul_prod hb

private lemma integral_pow_even_gaussianReal_zero (v : ℝ≥0) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂ProbabilityTheory.gaussianReal 0 v =
      ((2 * m - 1 : ℕ)‼ : ℝ) * (v : ℝ) ^ m := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m
  simpa [mul_comm] using h

private lemma integral_pow_odd_gaussianReal_zero (v : ℝ≥0) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m + 1) ∂ProbabilityTheory.gaussianReal 0 v = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v m
  simpa [ProbabilityTheory.centralMoment, ProbabilityTheory.integral_id_gaussianReal] using h

/-- **Wick--Isserlis moment formula for the squeezed Wigner distribution**: for `m, l : ℕ`
and `0 ≤ ħ`, `∫ (q, p), q ^ (2m) * p ^ (2l) dW_s` equals
`(2m - 1)‼ * (2l - 1)‼ * (ħ / 2) ^ (m + l) * exp (2s * (l - m))`. -/
theorem squeezedWigner_wick_moment {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) (m l : ℕ) :
    ∫ z : ℝ × ℝ, z.1 ^ (2 * m) * z.2 ^ (2 * l) ∂(squeezedWignerMeasure ħ s) =
      ((2 * m - 1 : ℕ)‼ : ℝ) * ((2 * l - 1 : ℕ)‼ : ℝ) * (ħ / 2) ^ (m + l) *
        Real.exp (2 * s * ((l : ℝ) - (m : ℝ))) := by
  rw [squeezedWignerMeasure_def,
    MeasureTheory.integral_prod_mul (fun q ↦ q ^ (2 * m)) (fun p ↦ p ^ (2 * l)),
    integral_pow_even_gaussianReal_zero, integral_pow_even_gaussianReal_zero,
    coe_squeezedVarQ hħ, coe_squeezedVarP hħ, mul_pow, mul_pow,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hexp :
      Real.exp ((m : ℝ) * (-2 * s)) * Real.exp ((l : ℝ) * (2 * s)) =
        Real.exp (2 * s * ((l : ℝ) - (m : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    ((2 * m - 1 : ℕ)‼ : ℝ) * ((ħ / 2) ^ m * Real.exp ((m : ℝ) * (-2 * s))) *
        (((2 * l - 1 : ℕ)‼ : ℝ) * ((ħ / 2) ^ l * Real.exp ((l : ℝ) * (2 * s)))) =
        ((2 * m - 1 : ℕ)‼ : ℝ) * ((2 * l - 1 : ℕ)‼ : ℝ) * ((ħ / 2) ^ m * (ħ / 2) ^ l) *
          (Real.exp ((m : ℝ) * (-2 * s)) * Real.exp ((l : ℝ) * (2 * s))) := by ring
    _ = ((2 * m - 1 : ℕ)‼ : ℝ) * ((2 * l - 1 : ℕ)‼ : ℝ) * (ħ / 2) ^ (m + l) *
          Real.exp (2 * s * ((l : ℝ) - (m : ℝ))) := by
      rw [← pow_add, hexp]

/-- Every odd power in `q` has vanishing expectation under `squeezedWignerMeasure ħ s`. -/
theorem squeezedWigner_odd_moment_q (ħ s : ℝ) (m k : ℕ) :
    ∫ z : ℝ × ℝ, z.1 ^ (2 * m + 1) * z.2 ^ k ∂(squeezedWignerMeasure ħ s) = 0 := by
  rw [squeezedWignerMeasure_def,
    MeasureTheory.integral_prod_mul (fun q ↦ q ^ (2 * m + 1)) (fun p ↦ p ^ k),
    integral_pow_odd_gaussianReal_zero, zero_mul]

/-- Every odd power in `p` has vanishing expectation under `squeezedWignerMeasure ħ s`. -/
theorem squeezedWigner_odd_moment_p (ħ s : ℝ) (k l : ℕ) :
    ∫ z : ℝ × ℝ, z.1 ^ k * z.2 ^ (2 * l + 1) ∂(squeezedWignerMeasure ħ s) = 0 := by
  rw [squeezedWignerMeasure_def,
    MeasureTheory.integral_prod_mul (fun q ↦ q ^ k) (fun p ↦ p ^ (2 * l + 1)),
    integral_pow_odd_gaussianReal_zero, mul_zero]

/-- Position variance `∫ q² dW_s = ħ / 2 * exp (-2s)` matching the `(0, 0)` entry of `Σ_s`. -/
theorem integral_q_sq_squeezedWigner {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(squeezedWignerMeasure ħ s) = ħ / 2 * Real.exp (-2 * s) := by
  have h := squeezedWigner_wick_moment hħ s 1 0
  simpa [Nat.doubleFactorial, mul_comm, mul_left_comm, mul_assoc] using h

/-- Momentum variance `∫ p² dW_s = ħ / 2 * exp (2s)` matching the `(1, 1)` entry of `Σ_s`. -/
theorem integral_p_sq_squeezedWigner {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(squeezedWignerMeasure ħ s) = ħ / 2 * Real.exp (2 * s) := by
  have h := squeezedWigner_wick_moment hħ s 0 1
  simpa [Nat.doubleFactorial, mul_comm, mul_left_comm, mul_assoc] using h

/-- Position--momentum cross-covariance `∫ q * p dW_s = 0` matching the off-diagonal entries of
`Σ_s`. -/
theorem integral_q_mul_p_squeezedWigner (ħ s : ℝ) :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂(squeezedWignerMeasure ħ s) = 0 := by
  simpa using squeezedWigner_odd_moment_q ħ s 0 1

end SqueezedWigner

/-! ### 4. Bath Action Diagnostics and Thresholds -/

section BathActionAndThresholds

/-- Harmonic bath oscillator action `J₂(q, p) = (q² + p²) / 2`. -/
def bathAction (q p : ℝ) : ℝ := (q ^ 2 + p ^ 2) / 2

theorem bathAction_def (q p : ℝ) : bathAction q p = (q ^ 2 + p ^ 2) / 2 := by
  rw [bathAction]

/-- Polynomial expansion `J₂(q, p)² = (q⁴ + 2 q² p² + p⁴) / 4`. -/
theorem bathAction_sq_eq (q p : ℝ) :
    (bathAction q p) ^ 2 = (q ^ 4 + 2 * q ^ 2 * p ^ 2 + p ^ 4) / 4 := by
  rw [bathAction_def]; ring

/-- Phase-space expectation `⟨J₂⟩_s = ∫ J₂(q, p) dW_s(q, p)`. -/
def expectedBathAction (ħ s : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, bathAction z.1 z.2 ∂(squeezedWignerMeasure ħ s)

theorem expectedBathAction_def (ħ s : ℝ) :
    expectedBathAction ħ s = ∫ z : ℝ × ℝ, bathAction z.1 z.2 ∂(squeezedWignerMeasure ħ s) := by
  rw [expectedBathAction]

theorem integrable_bathAction_squeezedWigner (ħ s : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ bathAction z.1 z.2) (squeezedWignerMeasure ħ s) := by
  have hq : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (squeezedWignerMeasure ħ s) := by
    simpa using integrable_pow_mul_pow_squeezedWigner ħ s 2 0
  have hp : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (squeezedWignerMeasure ħ s) := by
    simpa using integrable_pow_mul_pow_squeezedWigner ħ s 0 2
  simpa [bathAction_def] using (hq.add hp).div_const 2

/-- Closed-form evaluation `⟨J₂⟩_s = (ħ / 2) * cosh (2s)` from the Wigner phase-space integral. -/
@[simp]
theorem expectedBathAction_eq {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    expectedBathAction ħ s = ħ / 2 * Real.cosh (2 * s) := by
  have hq : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (squeezedWignerMeasure ħ s) := by
    simpa using integrable_pow_mul_pow_squeezedWigner ħ s 2 0
  have hp : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (squeezedWignerMeasure ħ s) := by
    simpa using integrable_pow_mul_pow_squeezedWigner ħ s 0 2
  rw [expectedBathAction_def]
  simp_rw [bathAction_def, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
  rw [integral_const_mul, integral_add hq hp,
    integral_q_sq_squeezedWigner hħ s, integral_p_sq_squeezedWigner hħ s, Real.cosh_eq,
    show (-2 * s : ℝ) = -(2 * s) by ring]
  ring

/-- Covariance-based bath-action area diagnostic `a_sq(s) = 2 * π * ⟨J₂⟩_s`. -/
def actionAreaScale (ħ s : ℝ) : ℝ := 2 * Real.pi * expectedBathAction ħ s

theorem actionAreaScale_def (ħ s : ℝ) :
    actionAreaScale ħ s = 2 * Real.pi * expectedBathAction ħ s := by
  rw [actionAreaScale]

/-- Closed-form evaluation `a_sq(s) = π * ħ * cosh (2s)`. -/
@[simp]
theorem actionAreaScale_eq {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    actionAreaScale ħ s = Real.pi * ħ * Real.cosh (2 * s) := by
  rw [actionAreaScale_def, expectedBathAction_eq hħ s]
  ring

/-- Phase-space expectation `⟨J₂²⟩_s = ∫ J₂(q, p)² dW_s(q, p)`. -/
def expectedBathActionSq (ħ s : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, (bathAction z.1 z.2) ^ 2 ∂(squeezedWignerMeasure ħ s)

theorem expectedBathActionSq_def (ħ s : ℝ) :
    expectedBathActionSq ħ s =
      ∫ z : ℝ × ℝ, (bathAction z.1 z.2) ^ 2 ∂(squeezedWignerMeasure ħ s) := by
  rw [expectedBathActionSq]

theorem integrable_bathActionSq_squeezedWigner (ħ s : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ (bathAction z.1 z.2) ^ 2) (squeezedWignerMeasure ħ s) := by
  have h40 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 4) (squeezedWignerMeasure ħ s) := by
    simpa using integrable_pow_mul_pow_squeezedWigner ħ s 4 0
  have h22 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 * z.2 ^ 2) (squeezedWignerMeasure ħ s) :=
    integrable_pow_mul_pow_squeezedWigner ħ s 2 2
  have h04 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 4) (squeezedWignerMeasure ħ s) := by
    simpa using integrable_pow_mul_pow_squeezedWigner ħ s 0 4
  have heq : (fun z : ℝ × ℝ ↦ (bathAction z.1 z.2) ^ 2) =
      fun z : ℝ × ℝ ↦ (z.1 ^ 4 + 2 * (z.1 ^ 2 * z.2 ^ 2) + z.2 ^ 4) / 4 := by
    ext z; rw [bathAction_sq_eq]; ring
  rw [heq]
  exact ((h40.add (h22.const_mul 2)).add h04).div_const 4

/-- Exact Wick--Isserlis fourth-order bath-action moment:
`∫ α J₂² dW_s = (α * ħ² / 16) * (3 * exp (-4s) + 2 + 3 * exp (4s))`. -/
theorem integral_alpha_bathAction_sq {ħ : ℝ} (hħ : 0 ≤ ħ) (α s : ℝ) :
    ∫ z : ℝ × ℝ, α * (bathAction z.1 z.2) ^ 2 ∂(squeezedWignerMeasure ħ s) =
      α * ħ ^ 2 / 16 * (3 * Real.exp (-4 * s) + 2 + 3 * Real.exp (4 * s)) := by
  have h40 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 4) (squeezedWignerMeasure ħ s) := by
    simpa using integrable_pow_mul_pow_squeezedWigner ħ s 4 0
  have h22 : Integrable (fun z : ℝ × ℝ ↦ 2 * (z.1 ^ 2 * z.2 ^ 2)) (squeezedWignerMeasure ħ s) :=
    (integrable_pow_mul_pow_squeezedWigner ħ s 2 2).const_mul 2
  have h04 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 4) (squeezedWignerMeasure ħ s) := by
    simpa using integrable_pow_mul_pow_squeezedWigner ħ s 0 4
  have h422 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 4 + 2 * (z.1 ^ 2 * z.2 ^ 2))
      (squeezedWignerMeasure ħ s) := h40.add h22
  have i40 : ∫ z : ℝ × ℝ, z.1 ^ 4 ∂(squeezedWignerMeasure ħ s) =
      3 * (ħ / 2) ^ 2 * Real.exp (-4 * s) := by
    have h := squeezedWigner_wick_moment hħ s 2 0
    have hdf : ((2 * 2 - 1 : ℕ)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    have h0df : ((2 * 0 - 1 : ℕ)‼ : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
    have hexp4 : 2 * s * (((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) = -4 * s := by norm_num; ring
    rw [hexp4] at h
    simpa [hdf, h0df, mul_comm, mul_left_comm, mul_assoc] using h
  have i22 : ∫ z : ℝ × ℝ, z.1 ^ 2 * z.2 ^ 2 ∂(squeezedWignerMeasure ħ s) = (ħ / 2) ^ 2 := by
    have h := squeezedWigner_wick_moment hħ s 1 1
    have hdf : ((2 * 1 - 1 : ℕ)‼ : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
    simpa [hdf] using h
  have i04 : ∫ z : ℝ × ℝ, z.2 ^ 4 ∂(squeezedWignerMeasure ħ s) =
      3 * (ħ / 2) ^ 2 * Real.exp (4 * s) := by
    have h := squeezedWigner_wick_moment hħ s 0 2
    have hdf : ((2 * 2 - 1 : ℕ)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    have h0df : ((2 * 0 - 1 : ℕ)‼ : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
    have hexp4 : 2 * s * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = 4 * s := by norm_num; ring
    rw [hexp4] at h
    simpa [hdf, h0df, mul_comm, mul_left_comm, mul_assoc] using h
  calc
    ∫ z : ℝ × ℝ, α * (bathAction z.1 z.2) ^ 2 ∂(squeezedWignerMeasure ħ s) =
        (α / 4) * ∫ z : ℝ × ℝ, (z.1 ^ 4 + 2 * (z.1 ^ 2 * z.2 ^ 2) + z.2 ^ 4)
          ∂(squeezedWignerMeasure ħ s) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [bathAction_sq_eq]; ring)
    _ = (α / 4) * ((∫ z : ℝ × ℝ, z.1 ^ 4 ∂(squeezedWignerMeasure ħ s)) +
          (∫ z : ℝ × ℝ, 2 * (z.1 ^ 2 * z.2 ^ 2) ∂(squeezedWignerMeasure ħ s)) +
          (∫ z : ℝ × ℝ, z.2 ^ 4 ∂(squeezedWignerMeasure ħ s))) := by
      rw [integral_add h422 h04, integral_add h40 h22]
    _ = (α / 4) * ((∫ z : ℝ × ℝ, z.1 ^ 4 ∂(squeezedWignerMeasure ħ s)) +
          2 * (∫ z : ℝ × ℝ, z.1 ^ 2 * z.2 ^ 2 ∂(squeezedWignerMeasure ħ s)) +
          (∫ z : ℝ × ℝ, z.2 ^ 4 ∂(squeezedWignerMeasure ħ s))) := by
      rw [integral_const_mul]
    _ = (α / 4) * (3 * (ħ / 2) ^ 2 * Real.exp (-4 * s) + 2 * (ħ / 2) ^ 2 +
          3 * (ħ / 2) ^ 2 * Real.exp (4 * s)) := by
      rw [i40, i22, i04]
    _ = α * ħ ^ 2 / 16 * (3 * Real.exp (-4 * s) + 2 + 3 * Real.exp (4 * s)) := by
      ring

/-- Exact closed form for `⟨J₂²⟩_s`. -/
@[simp]
theorem expectedBathActionSq_eq {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    expectedBathActionSq ħ s =
      ħ ^ 2 / 16 * (3 * Real.exp (-4 * s) + 2 + 3 * Real.exp (4 * s)) := by
  simpa [expectedBathActionSq_def] using integral_alpha_bathAction_sq hħ 1 s

/-- Exact quadratic relation `⟨J₂²⟩_s = 3 ⟨J₂⟩_s² - ħ² / 4`. -/
theorem expectedBathActionSq_eq_quadratic {ħ : ℝ} (hħ : 0 ≤ ħ) (s : ℝ) :
    expectedBathActionSq ħ s = 3 * (expectedBathAction ħ s) ^ 2 - ħ ^ 2 / 4 := by
  rw [expectedBathActionSq_eq hħ s, expectedBathAction_eq hħ s, Real.cosh_eq]
  have hexp : Real.exp (2 * s) * Real.exp (-(2 * s)) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp4p : Real.exp (4 * s) = Real.exp (2 * s) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hexp4m : Real.exp (-4 * s) = Real.exp (-(2 * s)) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp4p, hexp4m]
  linear_combination -(3 * ħ ^ 2 / 8) * hexp

/-- Both `expectedBathAction ħ` and `actionAreaScale ħ` are even in `s`. -/
theorem expectedBathAction_neg (ħ s : ℝ) :
    expectedBathAction ħ (-s) = expectedBathAction ħ s := by
  rcases le_or_gt 0 ħ with hħ | hħ
  · simp [expectedBathAction_eq hħ]
  · have hvq : squeezedVarQ ħ (-s) = 0 := Real.toNNReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
    have hvp : squeezedVarP ħ (-s) = 0 := Real.toNNReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
    have hvq' : squeezedVarQ ħ s = 0 := Real.toNNReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
    have hvp' : squeezedVarP ħ s = 0 := Real.toNNReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
    simp [expectedBathAction_def, squeezedWignerMeasure_def, hvq, hvp, hvq', hvp']

theorem expectedBathAction_strictMonoOn {ħ : ℝ} (hħ : 0 < ħ) :
    StrictMonoOn (expectedBathAction ħ) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [expectedBathAction_eq hħ.le s₁, expectedBathAction_eq hħ.le s₂]
  gcongr
  exact Real.cosh_strictMonoOn
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hs₁]))
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hs₂])) (by linarith)

theorem actionAreaScale_strictMonoOn {ħ : ℝ} (hħ : 0 < ħ) :
    StrictMonoOn (actionAreaScale ħ) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [actionAreaScale_def, actionAreaScale_def]
  exact mul_lt_mul_of_pos_left (expectedBathAction_strictMonoOn hħ hs₁ hs₂ hlt)
    (by positivity)

/-- Geometric diagnostic threshold `s_geom = (1 / 2) * arcosh (c_cand / (π * ħ))` equating
`a_sq(s_geom)` with `c_cand`. -/
def geomThreshold (ħ cCand : ℝ) : ℝ := Real.arcosh (cCand / (Real.pi * ħ)) / 2

theorem geomThreshold_def (ħ cCand : ℝ) :
    geomThreshold ħ cCand = Real.arcosh (cCand / (Real.pi * ħ)) / 2 := by
  rw [geomThreshold]

theorem geomThreshold_nonneg {ħ cCand : ℝ} (hħ : 0 < ħ) (hc : Real.pi * ħ ≤ cCand) :
    0 ≤ geomThreshold ħ cCand := by
  rw [geomThreshold_def]
  have hge : 1 ≤ cCand / (Real.pi * ħ) := (one_le_div (by positivity)).mpr hc
  exact div_nonneg (Real.arcosh_nonneg hge) (by norm_num)

/-- At `s = geomThreshold ħ cCand`, `actionAreaScale ħ s = cCand` whenever `0 < ħ` and
`π * ħ ≤ cCand`. -/
theorem actionAreaScale_geomThreshold {ħ cCand : ℝ} (hħ : 0 < ħ) (hc : Real.pi * ħ ≤ cCand) :
    actionAreaScale ħ (geomThreshold ħ cCand) = cCand := by
  have hge : 1 ≤ cCand / (Real.pi * ħ) := (one_le_div (by positivity)).mpr hc
  rw [actionAreaScale_eq hħ.le, geomThreshold_def, mul_div_cancel₀ _ two_ne_zero,
    Real.cosh_arcosh hge, mul_div_cancel₀ _ (by positivity)]

/-- Uniqueness of the nonnegative geometric threshold: for `0 ≤ s`, `0 < ħ`, and `π * ħ ≤ cCand`,
`actionAreaScale ħ s = cCand ↔ s = geomThreshold ħ cCand`. -/
theorem actionAreaScale_eq_iff {ħ cCand s : ℝ} (hħ : 0 < ħ) (hc : Real.pi * ħ ≤ cCand)
    (hs : 0 ≤ s) :
    actionAreaScale ħ s = cCand ↔ s = geomThreshold ħ cCand := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ actionAreaScale_geomThreshold hħ hc⟩
  exact (actionAreaScale_strictMonoOn hħ).injOn hs (geomThreshold_nonneg hħ hc)
    (h.trans (actionAreaScale_geomThreshold hħ hc).symm)

/-- Linearized two-degree-of-freedom reactive-energy expectation `⟨H_react⟩_s = E - ω₂ * ⟨J₂⟩_s`. -/
def quadEffectiveReactiveEnergy (E ħ ω₂ s : ℝ) : ℝ := E - ω₂ * expectedBathAction ħ s

theorem quadEffectiveReactiveEnergy_def (E ħ ω₂ s : ℝ) :
    quadEffectiveReactiveEnergy E ħ ω₂ s = E - ω₂ * expectedBathAction ħ s := by
  rw [quadEffectiveReactiveEnergy]

@[simp]
theorem quadEffectiveReactiveEnergy_eq {ħ : ℝ} (hħ : 0 ≤ ħ) (E ω₂ s : ℝ) :
    quadEffectiveReactiveEnergy E ħ ω₂ s = E - ħ * ω₂ / 2 * Real.cosh (2 * s) := by
  rw [quadEffectiveReactiveEnergy_def, expectedBathAction_eq hħ s]
  ring

/-- Reactive-energy depletion threshold `s_dep = (1 / 2) * arcosh (2 * E / (ħ * ω₂))`. -/
def depletionThreshold (E ħ ω₂ : ℝ) : ℝ := Real.arcosh (2 * E / (ħ * ω₂)) / 2

theorem depletionThreshold_def (E ħ ω₂ : ℝ) :
    depletionThreshold E ħ ω₂ = Real.arcosh (2 * E / (ħ * ω₂)) / 2 := by
  rw [depletionThreshold]

theorem depletionThreshold_nonneg {E ħ ω₂ : ℝ} (hħ : 0 < ħ) (hω : 0 < ω₂)
    (hE : ħ * ω₂ ≤ 2 * E) :
    0 ≤ depletionThreshold E ħ ω₂ := by
  rw [depletionThreshold_def]
  have hge : 1 ≤ 2 * E / (ħ * ω₂) := (one_le_div (by positivity)).mpr hE
  exact div_nonneg (Real.arcosh_nonneg hge) (by norm_num)

/-- At `s = depletionThreshold E ħ ω₂`, the linearized reactive energy vanishes whenever
`0 < ħ`, `0 < ω₂`, and `ħ * ω₂ ≤ 2 * E`. -/
theorem quadEffectiveReactiveEnergy_depletionThreshold {E ħ ω₂ : ℝ} (hħ : 0 < ħ)
    (hω : 0 < ω₂) (hE : ħ * ω₂ ≤ 2 * E) :
    quadEffectiveReactiveEnergy E ħ ω₂ (depletionThreshold E ħ ω₂) = 0 := by
  have hge : 1 ≤ 2 * E / (ħ * ω₂) := (one_le_div (by positivity)).mpr hE
  rw [quadEffectiveReactiveEnergy_eq hħ.le, depletionThreshold_def,
    mul_div_cancel₀ _ two_ne_zero, Real.cosh_arcosh hge]
  field_simp [(by positivity : ħ * ω₂ ≠ 0)]
  ring

/-- Sign characterization across the depletion threshold: for `0 ≤ s`, `0 < ħ`, `0 < ω₂`, and
`ħ * ω₂ ≤ 2 * E`, `quadEffectiveReactiveEnergy` is positive below `s_dep` and negative above
`s_dep`. -/
theorem quadEffectiveReactiveEnergy_pos_iff {E ħ ω₂ s : ℝ} (hħ : 0 < ħ) (hω : 0 < ω₂)
    (hE : ħ * ω₂ ≤ 2 * E) (hs : 0 ≤ s) :
    0 < quadEffectiveReactiveEnergy E ħ ω₂ s ↔ s < depletionThreshold E ħ ω₂ := by
  rw [quadEffectiveReactiveEnergy_def]
  have h0 : quadEffectiveReactiveEnergy E ħ ω₂ (depletionThreshold E ħ ω₂) = 0 :=
    quadEffectiveReactiveEnergy_depletionThreshold hħ hω hE
  rw [quadEffectiveReactiveEnergy_def] at h0
  have hsub : E = ω₂ * expectedBathAction ħ (depletionThreshold E ħ ω₂) := by linarith
  conv_lhs => rw [hsub, sub_pos, mul_lt_mul_iff_right₀ hω]
  exact (expectedBathAction_strictMonoOn hħ).lt_iff_lt hs (depletionThreshold_nonneg hħ hω hE)

end BathActionAndThresholds

end Papers.arxiv_2604_10625
