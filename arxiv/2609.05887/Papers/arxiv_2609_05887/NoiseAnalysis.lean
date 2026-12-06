module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elad Parnes, Nir Barnea, "Improving the
   accuracy of the Lorentz Integral Transform method using complex kernels", arXiv:2609.05887
   (v1), https://arxiv.org/abs/2609.05887v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Noise Propagation, Inversion Basis, and Robustness Metrics

Formalizes the stochastic noise model, inversion basis functions, and integrated standard
deviation metric used to compare the four integral transforms (standard LIT, LIT-GS, complex
Stieltjes, and double-pole) in the complex-kernel Lorentz integral transform method. All proofs
rely solely on standard Lean axioms.

## Main declarations

- `noisyFactor`, `noisyWavefunction`: multiplicative complex Gaussian noise perturbation
  `1 + ε η + i ε η'` applied pointwise on a discrete spatial grid.
- `discreteLitNorm`, `discreteCsOverlap`, `discreteGsOverlap`, `discreteDoublePoleBracket` and
  their noisy counterparts `noisyLitNorm`, `noisyCsOverlap`, `noisyGsOverlap`,
  `noisyDoublePoleBracket`: discrete quadrature estimators on a finite grid with real weights.
- `integral_noisyFactor`, `integral_norm_sq_noisyFactor`, `integral_sq_noisyFactor`: exact first
  and second moments of the complex noise factor under independent standard normal variables.
- `integral_noisyCsOverlap`, `integral_noisyGsOverlap`, `integral_noisyDoublePoleBracket`: exact
  unbiasedness of all three overlap-based transforms under multiplicative complex Gaussian noise.
- `integral_noisyLitNorm`, `relativeBias_noisyLitNorm`: exact positive relative bias `2 ε ^ 2` of
  the quadratic standard LIT norm estimator.
- `stdNormalPair_witness`: concrete non-vacuity witness on `ℝ × ℝ` with product standard normal
  measure inhabiting the joint `HasLaw` and `IndepFun` hypotheses.
- `inversionBasisRate`, `inversionBasis`, `normalizedInversionBasis`, `memLp_inversionBasis`,
  `integrable_inversionBasis`, `integral_sq_inversionBasis_pos`,
  `integral_sq_normalizedInversionBasis`, `basisExpansion`, `memLp_basisExpansion`,
  `integral_kernel_mul_basisExpansion`: exponentially damped threshold-power basis functions,
  their `L¹`/`L²` integrability, positivity, unit-`L²` normalization, and finite basis-expansion
  transform linearity.
- `integratedStdDev`, `integratedStdDev_nonneg`, `integratedStdDev_const_mul`: integrated
  standard deviation across an energy grid and its linear scaling under affine noise perturbations.

## Source correspondence

Formalizes Section II.E,
Section III.B (`\label{sec:noise}`, lines 500–541), and Section III.C
(`\label{eq:sigmatot}`, lines 550–554) of `PRC_Fable_8.tex` (`arXiv:2609.05887v1`).
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Real ENNReal

namespace Papers.arxiv_2609_05887

/-! ### Multiplicative complex Gaussian noise model and discrete estimators -/

/-- Multiplicative complex Gaussian noise factor `1 + ε η(ω) + i ε η'(ω)`. -/
def noisyFactor {Ω : Type*} (ε : ℝ) (η η' : Ω → ℝ) (ω : Ω) : ℂ :=
  1 + (ε : ℂ) * (η ω : ℂ) + I * ((ε : ℂ) * (η' ω : ℂ))

/-- Defining formula for `noisyFactor`. -/
theorem noisyFactor_def {Ω : Type*} (ε : ℝ) (η η' : Ω → ℝ) (ω : Ω) :
    noisyFactor ε η η' ω = 1 + (ε : ℂ) * (η ω : ℂ) + I * ((ε : ℂ) * (η' ω : ℂ)) := by
  rfl

/-- Multiplicatively perturbed discrete wavefunction `ψ_j [1 + ε η_j(ω) + i ε η'_j(ω)]`. -/
def noisyWavefunction {Ω ι : Type*} (ε : ℝ) (ψ : ι → ℂ) (η η' : ι → Ω → ℝ) (ω : Ω) (j : ι) : ℂ :=
  ψ j * noisyFactor ε (η j) (η' j) ω

/-- Defining formula for `noisyWavefunction`. -/
theorem noisyWavefunction_def {Ω ι : Type*} (ε : ℝ) (ψ : ι → ℂ) (η η' : ι → Ω → ℝ) (ω : Ω)
    (j : ι) :
    noisyWavefunction ε ψ η η' ω j = ψ j * noisyFactor ε (η j) (η' j) ω := by
  rfl

/-- Discrete quadrature norm estimator `∑_j w_j ‖ψ_j‖ ^ 2` for the standard LIT. -/
def discreteLitNorm {ι : Type*} [Fintype ι] (w : ι → ℝ) (ψ : ι → ℂ) : ℝ :=
  ∑ j, w j * ‖ψ j‖ ^ 2

/-- Defining formula for `discreteLitNorm`. -/
theorem discreteLitNorm_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (ψ : ι → ℂ) :
    discreteLitNorm w ψ = ∑ j, w j * ‖ψ j‖ ^ 2 := by
  rfl

/-- Discrete quadrature complex Stieltjes overlap `-Γ⁻¹ ∑_j w_j conj(φ_j) ψ_j`. -/
def discreteCsOverlap {ι : Type*} [Fintype ι] (Γ : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ) : ℂ :=
  -((Γ : ℂ)⁻¹) * ∑ j, (w j : ℂ) * star (φ j) * ψ j

/-- Defining formula for `discreteCsOverlap`. -/
theorem discreteCsOverlap_def {ι : Type*} [Fintype ι] (Γ : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ) :
    discreteCsOverlap Γ w φ ψ = -((Γ : ℂ)⁻¹) * ∑ j, (w j : ℂ) * star (φ j) * ψ j := by
  rfl

/-- Discrete quadrature LIT-GS overlap, defined as the imaginary part of the complex Stieltjes
overlap. -/
def discreteGsOverlap {ι : Type*} [Fintype ι] (Γ : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ) : ℝ :=
  (discreteCsOverlap Γ w φ ψ).im

/-- Defining formula for `discreteGsOverlap`. -/
theorem discreteGsOverlap_def {ι : Type*} [Fintype ι] (Γ : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ) :
    discreteGsOverlap Γ w φ ψ = (discreteCsOverlap Γ w φ ψ).im := by
  rfl

/-- Discrete quadrature unconjugated double-pole bracket `-⟨ψ* | ψ⟩ = -∑_j w_j ψ_j ^ 2`. -/
def discreteDoublePoleBracket {ι : Type*} [Fintype ι] (w : ι → ℝ) (ψ : ι → ℂ) : ℂ :=
  -(∑ j, (w j : ℂ) * (ψ j) ^ 2)

/-- Defining formula for `discreteDoublePoleBracket`. -/
theorem discreteDoublePoleBracket_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (ψ : ι → ℂ) :
    discreteDoublePoleBracket w ψ = -(∑ j, (w j : ℂ) * (ψ j) ^ 2) := by
  rfl

/-- Noisy discrete quadrature standard LIT norm estimator. -/
def noisyLitNorm {Ω ι : Type*} [Fintype ι] (ε : ℝ) (w : ι → ℝ) (ψ : ι → ℂ) (η η' : ι → Ω → ℝ)
    (ω : Ω) : ℝ :=
  discreteLitNorm w (noisyWavefunction ε ψ η η' ω)

/-- Defining formula for `noisyLitNorm`. -/
theorem noisyLitNorm_def {Ω ι : Type*} [Fintype ι] (ε : ℝ) (w : ι → ℝ) (ψ : ι → ℂ)
    (η η' : ι → Ω → ℝ) (ω : Ω) :
    noisyLitNorm ε w ψ η η' ω = discreteLitNorm w (noisyWavefunction ε ψ η η' ω) := by
  rfl

/-- Noisy discrete quadrature complex Stieltjes overlap estimator. -/
def noisyCsOverlap {Ω ι : Type*} [Fintype ι] (Γ ε : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ)
    (η η' : ι → Ω → ℝ) (ω : Ω) : ℂ :=
  discreteCsOverlap Γ w φ (noisyWavefunction ε ψ η η' ω)

/-- Defining formula for `noisyCsOverlap`. -/
theorem noisyCsOverlap_def {Ω ι : Type*} [Fintype ι] (Γ ε : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ)
    (η η' : ι → Ω → ℝ) (ω : Ω) :
    noisyCsOverlap Γ ε w φ ψ η η' ω = discreteCsOverlap Γ w φ (noisyWavefunction ε ψ η η' ω) := by
  rfl

/-- Noisy discrete quadrature LIT-GS overlap estimator. -/
def noisyGsOverlap {Ω ι : Type*} [Fintype ι] (Γ ε : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ)
    (η η' : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  discreteGsOverlap Γ w φ (noisyWavefunction ε ψ η η' ω)

/-- Defining formula for `noisyGsOverlap`. -/
theorem noisyGsOverlap_def {Ω ι : Type*} [Fintype ι] (Γ ε : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ)
    (η η' : ι → Ω → ℝ) (ω : Ω) :
    noisyGsOverlap Γ ε w φ ψ η η' ω = discreteGsOverlap Γ w φ (noisyWavefunction ε ψ η η' ω) := by
  rfl

/-- Noisy discrete quadrature unconjugated double-pole bracket estimator. -/
def noisyDoublePoleBracket {Ω ι : Type*} [Fintype ι] (ε : ℝ) (w : ι → ℝ) (ψ : ι → ℂ)
    (η η' : ι → Ω → ℝ) (ω : Ω) : ℂ :=
  discreteDoublePoleBracket w (noisyWavefunction ε ψ η η' ω)

/-- Defining formula for `noisyDoublePoleBracket`. -/
theorem noisyDoublePoleBracket_def {Ω ι : Type*} [Fintype ι] (ε : ℝ) (w : ι → ℝ) (ψ : ι → ℂ)
    (η η' : ι → Ω → ℝ) (ω : Ω) :
    noisyDoublePoleBracket ε w ψ η η' ω =
      discreteDoublePoleBracket w (noisyWavefunction ε ψ η η' ω) := by
  rfl

/-! ### Standard normal moment helpers and single-factor expectations -/

private lemma memLp_two_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : MemLp X 2 P :=
  hX.memLp (memLp_id_gaussianReal' 2 (by norm_num))

private lemma integrable_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    Integrable X P :=
  (memLp_two_stdNormal hX).integrable one_le_two

private lemma integral_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : ∫ ω, X ω ∂P = 0 := by
  rw [hX.integral_eq]
  exact integral_id_gaussianReal

private lemma integrable_sq_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ (X ω) ^ 2) P :=
  (memLp_two_stdNormal hX).integrable_sq

private lemma integral_sq_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ ω, (X ω) ^ 2 ∂P = 1 := by
  have hvar : variance X P = 1 := by
    rw [hX.variance_eq, variance_id_gaussianReal]
    simp
  rw [variance_eq_integral hX.aemeasurable, integral_stdNormal hX] at hvar
  simpa using hvar

private lemma integrable_mul_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ X ω * Y ω) P :=
  (memLp_two_stdNormal hX).integrable_mul (memLp_two_stdNormal hY)

private lemma integral_mul_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hindep : IndepFun X Y P) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  have h := hindep.integral_mul_eq_mul_integral
    hX.aemeasurable.aestronglyMeasurable hY.aemeasurable.aestronglyMeasurable
  change ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) at h
  rw [h, integral_stdNormal hX, integral_stdNormal hY, mul_zero]

private lemma integrable_ofReal_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) : Integrable (fun ω ↦ (f ω : ℂ)) P :=
  Complex.ofRealCLM.integrable_comp hf

private lemma integral_ofReal_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} : ∫ ω, (f ω : ℂ) ∂P = ((∫ ω, f ω ∂P : ℝ) : ℂ) :=
  integral_ofReal

private lemma integrable_noisyFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ℝ) {η η' : Ω → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) P) (hη' : HasLaw η' (gaussianReal 0 1) P) :
    Integrable (noisyFactor ε η η') P := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℂ)) P := integrable_const 1
  have h2 : Integrable (fun ω ↦ (ε : ℂ) * (η ω : ℂ)) P :=
    (integrable_ofReal_comp (integrable_stdNormal hη)).const_mul (ε : ℂ)
  have h3 : Integrable (fun ω ↦ I * ((ε : ℂ) * (η' ω : ℂ))) P :=
    ((integrable_ofReal_comp (integrable_stdNormal hη')).const_mul (ε : ℂ)).const_mul I
  have h12 : Integrable (fun ω ↦ (1 : ℂ) + (ε : ℂ) * (η ω : ℂ)) P := h1.add h2
  have h123 : Integrable (fun ω ↦ (1 : ℂ) + (ε : ℂ) * (η ω : ℂ) + I * ((ε : ℂ) * (η' ω : ℂ))) P :=
    h12.add h3
  exact h123.congr (Eventually.of_forall fun ω ↦ (noisyFactor_def ε η η' ω).symm)

/-- The multiplicative complex Gaussian noise factor has unit expectation. -/
theorem integral_noisyFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ℝ) {η η' : Ω → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) P) (hη' : HasLaw η' (gaussianReal 0 1) P) :
    ∫ ω, noisyFactor ε η η' ω ∂P = 1 := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℂ)) P := integrable_const 1
  have h2 : Integrable (fun ω ↦ (ε : ℂ) * (η ω : ℂ)) P :=
    (integrable_ofReal_comp (integrable_stdNormal hη)).const_mul (ε : ℂ)
  have h3 : Integrable (fun ω ↦ I * ((ε : ℂ) * (η' ω : ℂ))) P :=
    ((integrable_ofReal_comp (integrable_stdNormal hη')).const_mul (ε : ℂ)).const_mul I
  have h12 : Integrable (fun ω ↦ (1 : ℂ) + (ε : ℂ) * (η ω : ℂ)) P := h1.add h2
  simp_rw [noisyFactor_def]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_ofReal_comp,
    integral_ofReal_comp, integral_stdNormal hη, integral_stdNormal hη']
  simp

private lemma norm_sq_noisyFactor_eq {Ω : Type*} (ε : ℝ) (η η' : Ω → ℝ) (ω : Ω) :
    ‖noisyFactor ε η η' ω‖ ^ 2 =
      1 + 2 * ε * η ω + ε ^ 2 * (η ω) ^ 2 + ε ^ 2 * (η' ω) ^ 2 := by
  rw [noisyFactor_def, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  ring

private lemma integrable_norm_sq_noisyFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ℝ) {η η' : Ω → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) P) (hη' : HasLaw η' (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ ‖noisyFactor ε η η' ω‖ ^ 2) P := by
  simp_rw [norm_sq_noisyFactor_eq]
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have h2 : Integrable (fun ω ↦ 2 * ε * η ω) P := (integrable_stdNormal hη).const_mul (2 * ε)
  have h3 : Integrable (fun ω ↦ ε ^ 2 * (η ω) ^ 2) P :=
    (integrable_sq_stdNormal hη).const_mul (ε ^ 2)
  have h4 : Integrable (fun ω ↦ ε ^ 2 * (η' ω) ^ 2) P :=
    (integrable_sq_stdNormal hη').const_mul (ε ^ 2)
  exact ((h1.add h2).add h3).add h4

/-- The squared modulus of the complex Gaussian noise factor has expectation `1 + 2 ε ^ 2`. -/
theorem integral_norm_sq_noisyFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ℝ) {η η' : Ω → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) P) (hη' : HasLaw η' (gaussianReal 0 1) P) :
    ∫ ω, ‖noisyFactor ε η η' ω‖ ^ 2 ∂P = 1 + 2 * ε ^ 2 := by
  simp_rw [norm_sq_noisyFactor_eq]
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have h2 : Integrable (fun ω ↦ 2 * ε * η ω) P := (integrable_stdNormal hη).const_mul (2 * ε)
  have h3 : Integrable (fun ω ↦ ε ^ 2 * (η ω) ^ 2) P :=
    (integrable_sq_stdNormal hη).const_mul (ε ^ 2)
  have h4 : Integrable (fun ω ↦ ε ^ 2 * (η' ω) ^ 2) P :=
    (integrable_sq_stdNormal hη').const_mul (ε ^ 2)
  have h12 : Integrable (fun ω ↦ 1 + 2 * ε * η ω) P := h1.add h2
  have h123 : Integrable (fun ω ↦ 1 + 2 * ε * η ω + ε ^ 2 * (η ω) ^ 2) P := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_stdNormal hη, integral_sq_stdNormal hη,
    integral_sq_stdNormal hη']
  ring

private lemma sq_noisyFactor_eq {Ω : Type*} (ε : ℝ) (η η' : Ω → ℝ) (ω : Ω) :
    (noisyFactor ε η η' ω) ^ 2 =
      1 + ((2 * ε : ℝ) : ℂ) * (η ω : ℂ) + I * (((2 * ε : ℝ) : ℂ) * (η' ω : ℂ)) +
        ((ε ^ 2 : ℝ) : ℂ) * (((η ω) ^ 2 : ℝ) : ℂ) +
        ((-(ε ^ 2) : ℝ) : ℂ) * (((η' ω) ^ 2 : ℝ) : ℂ) +
        I * (((2 * ε ^ 2 : ℝ) : ℂ) * ((η ω * η' ω : ℝ) : ℂ)) := by
  rw [noisyFactor_def]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma integrable_sq_noisyFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ℝ) {η η' : Ω → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) P) (hη' : HasLaw η' (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ (noisyFactor ε η η' ω) ^ 2) P := by
  simp_rw [sq_noisyFactor_eq]
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℂ)) P := integrable_const 1
  have h2 : Integrable (fun ω ↦ ((2 * ε : ℝ) : ℂ) * (η ω : ℂ)) P :=
    (integrable_ofReal_comp (integrable_stdNormal hη)).const_mul _
  have h3 : Integrable (fun ω ↦ I * (((2 * ε : ℝ) : ℂ) * (η' ω : ℂ))) P :=
    ((integrable_ofReal_comp (integrable_stdNormal hη')).const_mul _).const_mul I
  have h4 : Integrable (fun ω ↦ ((ε ^ 2 : ℝ) : ℂ) * (((η ω) ^ 2 : ℝ) : ℂ)) P :=
    (integrable_ofReal_comp (integrable_sq_stdNormal hη)).const_mul _
  have h5 : Integrable (fun ω ↦ ((-(ε ^ 2) : ℝ) : ℂ) * (((η' ω) ^ 2 : ℝ) : ℂ)) P :=
    (integrable_ofReal_comp (integrable_sq_stdNormal hη')).const_mul _
  have h6 : Integrable (fun ω ↦ I * (((2 * ε ^ 2 : ℝ) : ℂ) * ((η ω * η' ω : ℝ) : ℂ))) P :=
    ((integrable_ofReal_comp (integrable_mul_stdNormal hη hη')).const_mul _).const_mul I
  exact ((((h1.add h2).add h3).add h4).add h5).add h6

/-- The complex square of the noise factor has unit expectation when real and imaginary
components are independent standard normal variables. -/
theorem integral_sq_noisyFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ε : ℝ) {η η' : Ω → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) P) (hη' : HasLaw η' (gaussianReal 0 1) P)
    (hindep : IndepFun η η' P) :
    ∫ ω, (noisyFactor ε η η' ω) ^ 2 ∂P = 1 := by
  simp_rw [sq_noisyFactor_eq]
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℂ)) P := integrable_const 1
  have h2 : Integrable (fun ω ↦ ((2 * ε : ℝ) : ℂ) * (η ω : ℂ)) P :=
    (integrable_ofReal_comp (integrable_stdNormal hη)).const_mul _
  have h3 : Integrable (fun ω ↦ I * (((2 * ε : ℝ) : ℂ) * (η' ω : ℂ))) P :=
    ((integrable_ofReal_comp (integrable_stdNormal hη')).const_mul _).const_mul I
  have h4 : Integrable (fun ω ↦ ((ε ^ 2 : ℝ) : ℂ) * (((η ω) ^ 2 : ℝ) : ℂ)) P :=
    (integrable_ofReal_comp (integrable_sq_stdNormal hη)).const_mul _
  have h5 : Integrable (fun ω ↦ ((-(ε ^ 2) : ℝ) : ℂ) * (((η' ω) ^ 2 : ℝ) : ℂ)) P :=
    (integrable_ofReal_comp (integrable_sq_stdNormal hη')).const_mul _
  have h6 : Integrable (fun ω ↦ I * (((2 * ε ^ 2 : ℝ) : ℂ) * ((η ω * η' ω : ℝ) : ℂ))) P :=
    ((integrable_ofReal_comp (integrable_mul_stdNormal hη hη')).const_mul _).const_mul I
  have h12 : Integrable (fun ω ↦ (1 : ℂ) + ((2 * ε : ℝ) : ℂ) * (η ω : ℂ)) P := h1.add h2
  have h123 : Integrable (fun ω ↦ (1 : ℂ) + ((2 * ε : ℝ) : ℂ) * (η ω : ℂ) +
      I * (((2 * ε : ℝ) : ℂ) * (η' ω : ℂ))) P := h12.add h3
  have h1234 : Integrable (fun ω ↦ (1 : ℂ) + ((2 * ε : ℝ) : ℂ) * (η ω : ℂ) +
      I * (((2 * ε : ℝ) : ℂ) * (η' ω : ℂ)) +
      ((ε ^ 2 : ℝ) : ℂ) * (((η ω) ^ 2 : ℝ) : ℂ)) P := h123.add h4
  have h12345 : Integrable (fun ω ↦ (1 : ℂ) + ((2 * ε : ℝ) : ℂ) * (η ω : ℂ) +
      I * (((2 * ε : ℝ) : ℂ) * (η' ω : ℂ)) +
      ((ε ^ 2 : ℝ) : ℂ) * (((η ω) ^ 2 : ℝ) : ℂ) +
      ((-(ε ^ 2) : ℝ) : ℂ) * (((η' ω) ^ 2 : ℝ) : ℂ)) P := h1234.add h5
  rw [integral_add h12345 h6, integral_add h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2,
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_ofReal_comp, integral_ofReal_comp, integral_ofReal_comp,
    integral_ofReal_comp, integral_ofReal_comp,
    integral_stdNormal hη, integral_stdNormal hη',
    integral_sq_stdNormal hη, integral_sq_stdNormal hη',
    integral_mul_stdNormal hη hη' hindep]
  push_cast
  ring

/-! ### Unbiasedness of overlap estimators and quadratic bias of the LIT norm -/

private lemma integrable_noisyCsOverlap {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (Γ ε : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ)
    {η η' : ι → Ω → ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) P)
    (hη' : ∀ j, HasLaw (η' j) (gaussianReal 0 1) P) :
    Integrable (noisyCsOverlap Γ ε w φ ψ η η') P := by
  have heq : noisyCsOverlap Γ ε w φ ψ η η' =
      fun ω ↦ -((Γ : ℂ)⁻¹) * ∑ j : ι, ((w j : ℂ) * star (φ j) * ψ j) *
        noisyFactor ε (η j) (η' j) ω := by
    ext ω
    simp only [noisyCsOverlap_def, discreteCsOverlap_def, noisyWavefunction_def, mul_assoc]
  rw [heq]
  refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul _
  exact (integrable_noisyFactor ε (hη j) (hη' j)).const_mul _

/-- Strict unbiasedness of the complex Stieltjes overlap under multiplicative complex Gaussian
noise. -/
theorem integral_noisyCsOverlap {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (Γ ε : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ)
    {η η' : ι → Ω → ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) P)
    (hη' : ∀ j, HasLaw (η' j) (gaussianReal 0 1) P) :
    ∫ ω, noisyCsOverlap Γ ε w φ ψ η η' ω ∂P = discreteCsOverlap Γ w φ ψ := by
  have heq : (fun ω ↦ noisyCsOverlap Γ ε w φ ψ η η' ω) =
      fun ω ↦ -((Γ : ℂ)⁻¹) * ∑ j : ι, ((w j : ℂ) * star (φ j) * ψ j) *
        noisyFactor ε (η j) (η' j) ω := by
    ext ω
    simp only [noisyCsOverlap_def, discreteCsOverlap_def, noisyWavefunction_def, mul_assoc]
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_noisyFactor ε (hη j) (hη' j)).const_mul _, discreteCsOverlap_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_noisyFactor ε (hη j) (hη' j), mul_one]

/-- Strict unbiasedness of the LIT-GS overlap under multiplicative complex Gaussian noise. -/
theorem integral_noisyGsOverlap {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (Γ ε : ℝ) (w : ι → ℝ) (φ ψ : ι → ℂ)
    {η η' : ι → Ω → ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) P)
    (hη' : ∀ j, HasLaw (η' j) (gaussianReal 0 1) P) :
    ∫ ω, noisyGsOverlap Γ ε w φ ψ η η' ω ∂P = discreteGsOverlap Γ w φ ψ := by
  simp_rw [noisyGsOverlap_def, discreteGsOverlap_def, ← noisyCsOverlap_def]
  have him : ∫ ω, (noisyCsOverlap Γ ε w φ ψ η η' ω).im ∂P =
      (∫ ω, noisyCsOverlap Γ ε w φ ψ η η' ω ∂P).im :=
    integral_im (integrable_noisyCsOverlap Γ ε w φ ψ hη hη')
  rw [him, integral_noisyCsOverlap Γ ε w φ ψ hη hη']

/-- Strict unbiasedness of the unconjugated double-pole bracket under multiplicative complex
Gaussian noise with independent real and imaginary components at each grid point. -/
theorem integral_noisyDoublePoleBracket {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (ε : ℝ) (w : ι → ℝ) (ψ : ι → ℂ)
    {η η' : ι → Ω → ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) P)
    (hη' : ∀ j, HasLaw (η' j) (gaussianReal 0 1) P)
    (hindep : ∀ j, IndepFun (η j) (η' j) P) :
    ∫ ω, noisyDoublePoleBracket ε w ψ η η' ω ∂P = discreteDoublePoleBracket w ψ := by
  have heq : (fun ω ↦ noisyDoublePoleBracket ε w ψ η η' ω) =
      fun ω ↦ -(∑ j : ι, ((w j : ℂ) * (ψ j) ^ 2) * (noisyFactor ε (η j) (η' j) ω) ^ 2) := by
    ext ω
    simp only [noisyDoublePoleBracket_def, discreteDoublePoleBracket_def, noisyWavefunction_def,
      mul_pow, mul_assoc]
  rw [heq, integral_neg, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_sq_noisyFactor ε (hη j) (hη' j)).const_mul _, discreteDoublePoleBracket_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_sq_noisyFactor ε (hη j) (hη' j) (hindep j), mul_one]

/-- Expectation of the noisy discrete standard LIT norm: multiplicative complex Gaussian noise
multiplies the exact norm by `1 + 2 ε ^ 2`. -/
theorem integral_noisyLitNorm {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (ε : ℝ) (w : ι → ℝ) (ψ : ι → ℂ)
    {η η' : ι → Ω → ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) P)
    (hη' : ∀ j, HasLaw (η' j) (gaussianReal 0 1) P) :
    ∫ ω, noisyLitNorm ε w ψ η η' ω ∂P = (1 + 2 * ε ^ 2) * discreteLitNorm w ψ := by
  have heq : (fun ω ↦ noisyLitNorm ε w ψ η η' ω) =
      fun ω ↦ ∑ j : ι, (w j * ‖ψ j‖ ^ 2) * ‖noisyFactor ε (η j) (η' j) ω‖ ^ 2 := by
    ext ω
    simp only [noisyLitNorm_def, discreteLitNorm_def, noisyWavefunction_def, norm_mul, mul_pow,
      mul_assoc]
  rw [heq, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_norm_sq_noisyFactor ε (hη j) (hη' j)).const_mul _, discreteLitNorm_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_norm_sq_noisyFactor ε (hη j) (hη' j)]
  ring

/-- Relative bias of the noisy standard LIT norm estimator equals `2 ε ^ 2` whenever the exact
discrete norm is nonzero. -/
theorem relativeBias_noisyLitNorm {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (ε : ℝ) (w : ι → ℝ) (ψ : ι → ℂ)
    {η η' : ι → Ω → ℝ}
    (hη : ∀ j, HasLaw (η j) (gaussianReal 0 1) P)
    (hη' : ∀ j, HasLaw (η' j) (gaussianReal 0 1) P)
    (hnorm : discreteLitNorm w ψ ≠ 0) :
    (∫ ω, noisyLitNorm ε w ψ η η' ω ∂P - discreteLitNorm w ψ) / discreteLitNorm w ψ =
      2 * ε ^ 2 := by
  rw [integral_noisyLitNorm ε w ψ hη hη']
  field_simp [hnorm]
  ring

/-- Non-vacuity witness: on `ℝ × ℝ` equipped with the product standard normal measure
`(gaussianReal 0 1).prod (gaussianReal 0 1)`, the coordinate projections are independent standard
normal random variables. -/
theorem stdNormalPair_witness :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) P ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P := by
  intro P
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P :=
    measurePreserving_fst.hasLaw
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) P :=
    measurePreserving_snd.hasLaw
  refine ⟨hfst, hsnd, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hfst.aemeasurable hsnd.aemeasurable]
  rw [hfst.map_eq, hsnd.map_eq]
  change P.map id = P
  exact Measure.map_id

/-! ### Inversion basis functions and unit-`L²` normalization -/

/-- Exponential decay rate of the `n`-th inversion basis function: `α₂` for `n ≤ 1` and
`α₂ / (n β)` for `n ≥ 2`. -/
def inversionBasisRate (α₂ β : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then α₂ else α₂ / ((n : ℝ) * β)

/-- Defining formula for `inversionBasisRate`. -/
theorem inversionBasisRate_def (α₂ β : ℝ) (n : ℕ) :
    inversionBasisRate α₂ β n = if n ≤ 1 then α₂ else α₂ / ((n : ℝ) * β) := by
  rfl

/-- Positivity of the exponential decay rate for `α₂ > 0` and `β > 0`. -/
theorem inversionBasisRate_pos {α₂ β : ℝ} (hα₂ : 0 < α₂) (hβ : 0 < β) (n : ℕ) :
    0 < inversionBasisRate α₂ β n := by
  rw [inversionBasisRate_def]
  split_ifs with h
  · exact hα₂
  · have hn : 0 < (n : ℝ) := by
      have h1 : 1 < n := Nat.lt_of_not_ge h
      exact_mod_cast Nat.zero_lt_of_lt h1
    exact div_pos hα₂ (mul_pos hn hβ)

/-- Unnormalized threshold-power exponentially damped inversion basis function
`χ_n(ω) = (ω - ω_th) ^ α₁ * exp (-r_n (ω - ω_th))` for `ω > ω_th` and `0` otherwise. -/
def inversionBasis (ω_th α₁ α₂ β : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  if ω_th < ω then
    (ω - ω_th) ^ α₁ * Real.exp (-(inversionBasisRate α₂ β n) * (ω - ω_th))
  else 0

/-- Defining formula for `inversionBasis`. -/
theorem inversionBasis_def (ω_th α₁ α₂ β : ℝ) (n : ℕ) (ω : ℝ) :
    inversionBasis ω_th α₁ α₂ β n ω =
      if ω_th < ω then
        (ω - ω_th) ^ α₁ * Real.exp (-(inversionBasisRate α₂ β n) * (ω - ω_th))
      else 0 := by
  rfl

private lemma measurable_inversionBasis (ω_th α₁ α₂ β : ℝ) (n : ℕ) :
    Measurable (inversionBasis ω_th α₁ α₂ β n) := by
  have heq : inversionBasis ω_th α₁ α₂ β n =
      Set.indicator (Set.Ioi ω_th) (fun ω ↦
        (ω - ω_th) ^ α₁ * Real.exp (-(inversionBasisRate α₂ β n) * (ω - ω_th))) := by
    ext ω
    simp [inversionBasis_def, Set.indicator_apply]
  rw [heq]
  refine Measurable.indicator ?_ measurableSet_Ioi
  have hsub : Measurable (fun ω : ℝ ↦ ω - ω_th) := measurable_id.sub measurable_const
  exact (hsub.pow_const α₁).mul (Real.measurable_exp.comp (measurable_const.mul hsub))

private lemma integrable_sq_inversionBasis (ω_th : ℝ) {α₁ α₂ β : ℝ}
    (hα₁ : -1 / 2 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (n : ℕ) :
    Integrable (fun ω ↦ (inversionBasis ω_th α₁ α₂ β n ω) ^ 2) volume := by
  set r := inversionBasisRate α₂ β n
  have hr : 0 < r := inversionBasisRate_pos hα₂ hβ n
  have h2r : 0 < 2 * r := by positivity
  have hq : -1 < 2 * α₁ := by linarith
  have hbase : Integrable (fun x : ℝ ↦ |x| ^ (2 * α₁) * Real.exp (-|x| ^ (1 : ℝ))) volume :=
    (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (p := 1) (q := 2 * α₁)
      zero_lt_one).2 hq
  have hscaled : Integrable (fun u : ℝ ↦
      |2 * r * u| ^ (2 * α₁) * Real.exp (-|2 * r * u| ^ (1 : ℝ))) volume :=
    hbase.comp_mul_left' h2r.ne'
  have hshifted : Integrable (fun ω : ℝ ↦
      |2 * r * (ω - ω_th)| ^ (2 * α₁) * Real.exp (-|2 * r * (ω - ω_th)| ^ (1 : ℝ))) volume :=
    hscaled.comp_sub_right ω_th
  have hconst : Integrable (fun ω : ℝ ↦
      (2 * r) ^ (-(2 * α₁)) *
        (|2 * r * (ω - ω_th)| ^ (2 * α₁) * Real.exp (-|2 * r * (ω - ω_th)| ^ (1 : ℝ)))) volume :=
    hshifted.const_mul _
  refine hconst.mono' ((measurable_inversionBasis ω_th α₁ α₂ β n).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), inversionBasis_def]
  split_ifs with hω
  · have hu : 0 < ω - ω_th := sub_pos.2 hω
    have h2ru : 0 < 2 * r * (ω - ω_th) := mul_pos h2r hu
    have hpow :
        ((ω - ω_th) ^ α₁) ^ 2 = (2 * r) ^ (-(2 * α₁)) * (2 * r * (ω - ω_th)) ^ (2 * α₁) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, Real.mul_rpow h2r.le hu.le, ← mul_assoc,
        ← Real.rpow_add h2r, neg_add_cancel, Real.rpow_zero, one_mul]
      congr 1
      push_cast
      ring
    have hexp : Real.exp (-r * (ω - ω_th)) ^ 2 = Real.exp (-(2 * r * (ω - ω_th))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine le_of_eq ?_
    rw [abs_of_pos h2ru, Real.rpow_one, mul_pow, ← mul_assoc, hpow]
    exact congrArg (_ * ·) hexp
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- Square-integrability of every inversion basis function `χ_n` for `α₁ > -1 / 2`, `α₂ > 0`,
and `β > 0`. -/
theorem memLp_inversionBasis (ω_th : ℝ) {α₁ α₂ β : ℝ}
    (hα₁ : -1 / 2 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (n : ℕ) :
    MemLp (inversionBasis ω_th α₁ α₂ β n) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_inversionBasis ω_th α₁ α₂ β n).aestronglyMeasurable).2 ?_
  simpa [Real.norm_eq_abs, sq_abs] using integrable_sq_inversionBasis ω_th hα₁ hα₂ hβ n

/-- Strict positivity of the squared `L²` norm of every inversion basis function `χ_n` for
`α₁ > -1 / 2`, `α₂ > 0`, and `β > 0`. -/
theorem integral_sq_inversionBasis_pos (ω_th : ℝ) {α₁ α₂ β : ℝ}
    (hα₁ : -1 / 2 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (n : ℕ) :
    0 < ∫ ω, (inversionBasis ω_th α₁ α₂ β n ω) ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sq_nonneg _)
    (integrable_sq_inversionBasis ω_th hα₁ hα₂ hβ n)]
  have hsupp : Function.support (fun ω ↦ (inversionBasis ω_th α₁ α₂ β n ω) ^ 2) =
      Set.Ioi ω_th := by
    ext ω
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, Set.mem_Ioi, inversionBasis_def]
    split_ifs with hω
    · constructor
      · intro _; exact hω
      · intro _
        exact ne_of_gt (mul_pos (Real.rpow_pos_of_pos (sub_pos.2 hω) α₁) (Real.exp_pos _))
    · simp [hω]
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Unit-`L²` normalized inversion basis function `χ_n / ‖χ_n‖₂`. -/
def normalizedInversionBasis (ω_th α₁ α₂ β : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  inversionBasis ω_th α₁ α₂ β n ω / Real.sqrt (∫ x, (inversionBasis ω_th α₁ α₂ β n x) ^ 2)

/-- Defining formula for `normalizedInversionBasis`. -/
theorem normalizedInversionBasis_def (ω_th α₁ α₂ β : ℝ) (n : ℕ) (ω : ℝ) :
    normalizedInversionBasis ω_th α₁ α₂ β n ω =
      inversionBasis ω_th α₁ α₂ β n ω /
        Real.sqrt (∫ x, (inversionBasis ω_th α₁ α₂ β n x) ^ 2) := by
  rfl

/-- Every normalized inversion basis function has unit squared `L²` integral. -/
theorem integral_sq_normalizedInversionBasis (ω_th : ℝ) {α₁ α₂ β : ℝ}
    (hα₁ : -1 / 2 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (n : ℕ) :
    ∫ ω, (normalizedInversionBasis ω_th α₁ α₂ β n ω) ^ 2 = 1 := by
  have hpos : 0 < ∫ x, (inversionBasis ω_th α₁ α₂ β n x) ^ 2 :=
    integral_sq_inversionBasis_pos ω_th hα₁ hα₂ hβ n
  have heq : (fun ω ↦ (normalizedInversionBasis ω_th α₁ α₂ β n ω) ^ 2) =
      fun ω ↦ (∫ x, (inversionBasis ω_th α₁ α₂ β n x) ^ 2)⁻¹ *
        (inversionBasis ω_th α₁ α₂ β n ω) ^ 2 := by
    ext ω
    rw [normalizedInversionBasis_def, div_pow, Real.sq_sqrt hpos.le, div_eq_inv_mul]
  rw [heq, integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- Square-integrability of the normalized inversion basis function. -/
theorem memLp_normalizedInversionBasis (ω_th : ℝ) {α₁ α₂ β : ℝ}
    (hα₁ : -1 / 2 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (n : ℕ) :
    MemLp (normalizedInversionBasis ω_th α₁ α₂ β n) 2 volume := by
  have heq : normalizedInversionBasis ω_th α₁ α₂ β n =
      fun ω ↦ (Real.sqrt (∫ x, (inversionBasis ω_th α₁ α₂ β n x) ^ 2))⁻¹ *
        inversionBasis ω_th α₁ α₂ β n ω := by
    ext ω
    rw [normalizedInversionBasis_def, div_eq_inv_mul]
  rw [heq]
  exact (memLp_inversionBasis ω_th hα₁ hα₂ hβ n).const_mul _

/-- Integrability of each unnormalized inversion basis function `χ_n` for `α₁ > -1`, `α₂ > 0`,
and `β > 0`. -/
theorem integrable_inversionBasis (ω_th : ℝ) {α₁ α₂ β : ℝ}
    (hα₁ : -1 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (n : ℕ) :
    Integrable (inversionBasis ω_th α₁ α₂ β n) volume := by
  set r := inversionBasisRate α₂ β n
  have hr : 0 < r := inversionBasisRate_pos hα₂ hβ n
  have hbase : Integrable (fun x : ℝ ↦ |x| ^ α₁ * Real.exp (-|x| ^ (1 : ℝ))) volume :=
    (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (p := 1) (q := α₁) zero_lt_one).2 hα₁
  have hscaled : Integrable (fun u : ℝ ↦
      |r * u| ^ α₁ * Real.exp (-|r * u| ^ (1 : ℝ))) volume :=
    hbase.comp_mul_left' hr.ne'
  have hshifted : Integrable (fun ω : ℝ ↦
      |r * (ω - ω_th)| ^ α₁ * Real.exp (-|r * (ω - ω_th)| ^ (1 : ℝ))) volume :=
    hscaled.comp_sub_right ω_th
  have hconst : Integrable (fun ω : ℝ ↦
      r ^ (-α₁) * (|r * (ω - ω_th)| ^ α₁ * Real.exp (-|r * (ω - ω_th)| ^ (1 : ℝ)))) volume :=
    hshifted.const_mul _
  refine hconst.mono' (measurable_inversionBasis ω_th α₁ α₂ β n).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, inversionBasis_def]
  split_ifs with hω
  · have hu : 0 < ω - ω_th := sub_pos.2 hω
    have hru : 0 < r * (ω - ω_th) := mul_pos hr hu
    have hpos : 0 < (ω - ω_th) ^ α₁ * Real.exp (-r * (ω - ω_th)) :=
      mul_pos (Real.rpow_pos_of_pos hu α₁) (Real.exp_pos _)
    rw [abs_of_pos hpos, abs_of_pos hru, Real.rpow_one, Real.mul_rpow hr.le hu.le, ← mul_assoc,
      ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]
  · rw [abs_zero]
    positivity

/-- Basis-expansion ansatz `R_N(ω) = ∑_{n=1}^{N} c_n χ̃_n(ω)` using the unit-`L²` normalized
inversion basis functions. -/
def basisExpansion (ω_th α₁ α₂ β : ℝ) {N : ℕ} (c : Fin N → ℝ) (ω : ℝ) : ℝ :=
  ∑ n : Fin N, c n * normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1) ω

/-- Defining formula for `basisExpansion`. -/
theorem basisExpansion_def (ω_th α₁ α₂ β : ℝ) {N : ℕ} (c : Fin N → ℝ) (ω : ℝ) :
    basisExpansion ω_th α₁ α₂ β c ω =
      ∑ n : Fin N, c n * normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1) ω := by
  rfl

/-- Any finite basis expansion belongs to `L²(ℝ)` for `α₁ > -1 / 2`, `α₂ > 0`, and `β > 0`. -/
theorem memLp_basisExpansion (ω_th : ℝ) {α₁ α₂ β : ℝ}
    (hα₁ : -1 / 2 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) {N : ℕ} (c : Fin N → ℝ) :
    MemLp (basisExpansion ω_th α₁ α₂ β c) 2 volume := by
  suffices ∀ s : Finset (Fin N),
      MemLp (fun ω ↦ ∑ n ∈ s, c n * normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1) ω) 2 volume by
    exact this Finset.univ
  intro s
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a t hat ih
  simp only [Finset.sum_insert hat]
  exact ((memLp_normalizedInversionBasis ω_th hα₁ hα₂ hβ (a.val + 1)).const_mul (c a)).add ih

/-- Linearity of an integral transform with any continuous bounded kernel `K` on the basis
expansion: `∫ K(ω) (∑ c_n χ̃_n(ω)) dω = ∑ c_n ∫ K(ω) χ̃_n(ω) dω`. -/
theorem integral_kernel_mul_basisExpansion (ω_th : ℝ) {α₁ α₂ β : ℝ}
    (hα₁ : -1 / 2 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) {N : ℕ} (c : Fin N → ℝ)
    {K : ℝ → ℂ} (hK_cont : Continuous K) {M : ℝ} (hK_bdd : ∀ ω, ‖K ω‖ ≤ M) :
    ∫ ω : ℝ, K ω * (basisExpansion ω_th α₁ α₂ β c ω : ℂ) =
      ∑ n : Fin N,
        (c n : ℂ) * ∫ ω : ℝ, K ω * (normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1) ω : ℂ) := by
  have hα₁' : -1 < α₁ := by linarith
  have hterm_int : ∀ n : Fin N,
      Integrable
        (fun ω : ℝ ↦ (c n : ℂ) * (K ω * (normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1) ω : ℂ)))
        volume := by
    intro n
    have hnorm_int : Integrable (normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1)) volume := by
      have heq : normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1) =
          fun ω ↦ (Real.sqrt (∫ x, (inversionBasis ω_th α₁ α₂ β (n.val + 1) x) ^ 2))⁻¹ *
            inversionBasis ω_th α₁ α₂ β (n.val + 1) ω := by
        ext ω
        rw [normalizedInversionBasis_def, div_eq_inv_mul]
      rw [heq]
      exact (integrable_inversionBasis ω_th hα₁' hα₂ hβ (n.val + 1)).const_mul _
    have hK_mul : Integrable
        (fun ω : ℝ ↦ K ω * (normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1) ω : ℂ)) volume := by
      refine (hnorm_int.norm.const_mul (max M 0)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
      · exact hK_cont.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hnorm_int.aestronglyMeasurable)
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right ((hK_bdd ω).trans (le_max_left M 0)) (norm_nonneg _)
    exact hK_mul.const_mul (c n : ℂ)
  have hsplit : (fun ω : ℝ ↦ K ω * (basisExpansion ω_th α₁ α₂ β c ω : ℂ)) =
      fun ω : ℝ ↦ ∑ n : Fin N,
        (c n : ℂ) * (K ω * (normalizedInversionBasis ω_th α₁ α₂ β (n.val + 1) ω : ℂ)) := by
    ext ω
    rw [basisExpansion_def, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_mul]
    ring
  rw [hsplit, integral_finsetSum Finset.univ fun n _ ↦ hterm_int n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul]

/-! ### Integrated standard deviation metric -/

/-- Integrated standard deviation `σ_tot = (∑_i Var[R_inv(ω_i)]) ^ (1 / 2)` across a finite
energy grid. -/
def integratedStdDev {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (R_inv : ι → Ω → ℝ) (P : Measure Ω) : ℝ :=
  Real.sqrt (∑ i, ProbabilityTheory.variance (R_inv i) P)

/-- Defining formula for `integratedStdDev`. -/
theorem integratedStdDev_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (R_inv : ι → Ω → ℝ) (P : Measure Ω) :
    integratedStdDev R_inv P = Real.sqrt (∑ i, ProbabilityTheory.variance (R_inv i) P) := by
  rfl

/-- The integrated standard deviation is nonnegative. -/
theorem integratedStdDev_nonneg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (R_inv : ι → Ω → ℝ) (P : Measure Ω) :
    0 ≤ integratedStdDev R_inv P := by
  rw [integratedStdDev_def]
  exact Real.sqrt_nonneg _

/-- Linear scaling of the integrated standard deviation under an affine noise perturbation
`R_inv(ω_i) = R₀(ω_i) + c * δ_i`. -/
theorem integratedStdDev_const_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (R₀ : ι → ℝ) (c : ℝ) {δ : ι → Ω → ℝ}
    (hδ : ∀ i, AEStronglyMeasurable (δ i) P) :
    integratedStdDev (fun i ω ↦ R₀ i + c * δ i ω) P = |c| * integratedStdDev δ P := by
  rw [integratedStdDev_def, integratedStdDev_def]
  have hsum : ∑ i, ProbabilityTheory.variance (fun ω ↦ R₀ i + c * δ i ω) P =
      c ^ 2 * ∑ i, ProbabilityTheory.variance (δ i) P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ProbabilityTheory.variance_const_add ((hδ i).const_mul c) (R₀ i),
      ProbabilityTheory.variance_const_mul]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end Papers.arxiv_2609_05887
