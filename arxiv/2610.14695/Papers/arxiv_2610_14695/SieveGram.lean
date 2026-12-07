module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2610_14695.RepresenterFactorization
public import Papers.arxiv_2610_14695.RepresenterSetup

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Retained Sieve Gram Conditioning and Projection Coefficient Bounds

This module formalizes the Gram matrix conditioning and projection coefficient bounds from
Section 5.5 (Proposition 5.1) and Appendix C.11 (Appendix Proposition C.1) of Michael Bücker's
"The price of a weak shadow variable: inference under nonignorable missingness as relevance
vanishes" (`arXiv:2610.14695v3`):

- **Retained sieve objects**: `RetainedIdx`, `retainedSieve`, `retainedGramMatrix`,
  `retainedCrossVec`, `projCoeff`, `retainedSignalGram`, `noiseGram`, and `retainedNoiseGram`.
- **Uniform positive definiteness & `O(ρ)` non-`Z` block**: `retainedGramMatrix_posDef_uniform`,
  `projCoeff_bound_and_nonZ_order`, `projCoeff_nonZ_eq_zero_of_orthog`, and
  `projCoeff_nonZ_eq_zero_of_indep`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Topology ProbabilityTheory ENNReal

section SieveGram

/-- Index type for the retained sieve after omitting one `Z · k_{j₀}` coordinate. -/
abbrev RetainedIdx (d₁ d₂ : ℕ) (j₀ : Fin d₂) : Type := Fin d₁ ⊕ {j : Fin d₂ // j ≠ j₀}

/-- Retained sieve vector `(b₀, Z · k_{-j₀})` after omitting coordinate `j₀`. -/
noncomputable def retainedSieve {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S ν : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂) (ω : Ω) :
    RetainedIdx d₁ d₂ j₀ → ℝ :=
  Sum.elim (b₀ ω) (fun j ↦ relevanceParam ρ S ν ω * k ω j.1)

/-- Definitional expansion of `retainedSieve`. -/
theorem retainedSieve_def {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S ν : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂) :
    retainedSieve ρ S ν b₀ k j₀ =
      fun ω ↦ Sum.elim (b₀ ω) (fun j ↦ relevanceParam ρ S ν ω * k ω j.1) := by rfl

@[simp, grind =]
theorem retainedSieve_inl {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S ν : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂) (ω : Ω) (i : Fin d₁) :
    retainedSieve ρ S ν b₀ k j₀ ω (Sum.inl i) = b₀ ω i := by rfl

@[simp, grind =]
theorem retainedSieve_inr {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S ν : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂) (ω : Ω)
    (j : {j : Fin d₂ // j ≠ j₀}) :
    retainedSieve ρ S ν b₀ k j₀ ω (Sum.inr j) = relevanceParam ρ S ν ω * k ω j.1 := by rfl

/-- `L²` Gram matrix of the retained sieve `retainedSieve`. -/
noncomputable def retainedGramMatrix {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) : Matrix (RetainedIdx d₁ d₂ j₀) (RetainedIdx d₁ d₂ j₀) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, retainedSieve ρ S ν b₀ k j₀ ω i * retainedSieve ρ S ν b₀ k j₀ ω j ∂P

theorem retainedGramMatrix_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) :
    retainedGramMatrix P ρ S ν b₀ k j₀ = Matrix.of fun i j ↦
      ∫ ω, retainedSieve ρ S ν b₀ k j₀ ω i * retainedSieve ρ S ν b₀ k j₀ ω j ∂P := by rfl

@[simp, grind =]
theorem retainedGramMatrix_apply {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) (i j : RetainedIdx d₁ d₂ j₀) :
    retainedGramMatrix P ρ S ν b₀ k j₀ i j =
      ∫ ω, retainedSieve ρ S ν b₀ k j₀ ω i * retainedSieve ρ S ν b₀ k j₀ ω j ∂P := by rfl

/-- Normal-equation cross vector `E[b_ret * (Z · k_{j₀})]` for projecting `Z · k_{j₀}` onto the
retained sieve. -/
noncomputable def retainedCrossVec {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) : RetainedIdx d₁ d₂ j₀ → ℝ :=
  fun i ↦ ∫ ω, retainedSieve ρ S ν b₀ k j₀ ω i * (relevanceParam ρ S ν ω * k ω j₀) ∂P

theorem retainedCrossVec_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) :
    retainedCrossVec P ρ S ν b₀ k j₀ =
      fun i ↦ ∫ ω, retainedSieve ρ S ν b₀ k j₀ ω i * (relevanceParam ρ S ν ω * k ω j₀) ∂P := by
  rfl

@[simp, grind =]
theorem retainedCrossVec_apply {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) (i : RetainedIdx d₁ d₂ j₀) :
    retainedCrossVec P ρ S ν b₀ k j₀ i =
      ∫ ω, retainedSieve ρ S ν b₀ k j₀ ω i * (relevanceParam ρ S ν ω * k ω j₀) ∂P := by rfl

/-- `L²` projection coefficients `(α(ρ), β(ρ))` of `Z · k_{j₀}` onto `retainedSieve`. -/
noncomputable def projCoeff {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) : RetainedIdx d₁ d₂ j₀ → ℝ :=
  (retainedGramMatrix P ρ S ν b₀ k j₀)⁻¹ *ᵥ retainedCrossVec P ρ S ν b₀ k j₀

theorem projCoeff_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) :
    projCoeff P ρ S ν b₀ k j₀ =
      (retainedGramMatrix P ρ S ν b₀ k j₀)⁻¹ *ᵥ retainedCrossVec P ρ S ν b₀ k j₀ := by rfl

@[simp, grind =]
theorem projCoeff_apply {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) (i : RetainedIdx d₁ d₂ j₀) :
    projCoeff P ρ S ν b₀ k j₀ i =
      ((retainedGramMatrix P ρ S ν b₀ k j₀)⁻¹ *ᵥ retainedCrossVec P ρ S ν b₀ k j₀) i := by rfl

/-- Signal-component Gram matrix `E[(b₀, S · k_{-j₀})(b₀, S · k_{-j₀})ᵀ]` on `RetainedIdx`. -/
noncomputable def retainedSignalGram {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) : Matrix (RetainedIdx d₁ d₂ j₀) (RetainedIdx d₁ d₂ j₀) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r.1) i *
      Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r.1) j ∂P

theorem retainedSignalGram_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂) :
    retainedSignalGram P S b₀ k j₀ = Matrix.of fun i j ↦
      ∫ ω, Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r.1) i *
        Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r.1) j ∂P := by rfl

@[simp, grind =]
theorem retainedSignalGram_apply {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) (i j : RetainedIdx d₁ d₂ j₀) :
    retainedSignalGram P S b₀ k j₀ i j =
      ∫ ω, Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r.1) i *
        Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r.1) j ∂P := by rfl

/-- Full Gram matrix `E[k kᵀ]` of the interacting basis `k`. -/
noncomputable def noiseGram {Ω : Type*} {d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (k : Ω → Fin d₂ → ℝ) : Matrix (Fin d₂) (Fin d₂) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, k ω i * k ω j ∂P

theorem noiseGram_def {Ω : Type*} {d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (k : Ω → Fin d₂ → ℝ) :
    noiseGram P k = Matrix.of fun i j ↦ ∫ ω, k ω i * k ω j ∂P := by rfl

@[simp, grind =]
theorem noiseGram_apply {Ω : Type*} {d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (k : Ω → Fin d₂ → ℝ) (i j : Fin d₂) :
    noiseGram P k i j = ∫ ω, k ω i * k ω j ∂P := by rfl

/-- Retained-coordinate Gram matrix `E[k_{-j₀} k_{-j₀}ᵀ]`. -/
noncomputable def retainedNoiseGram {Ω : Type*} {d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂) :
    Matrix {j : Fin d₂ // j ≠ j₀} {j : Fin d₂ // j ≠ j₀} ℝ :=
  Matrix.of fun i j ↦ ∫ ω, k ω i.1 * k ω j.1 ∂P

theorem retainedNoiseGram_def {Ω : Type*} {d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂) :
    retainedNoiseGram P k j₀ = Matrix.of fun i j ↦ ∫ ω, k ω i.1 * k ω j.1 ∂P := by rfl

@[simp, grind =]
theorem retainedNoiseGram_apply {Ω : Type*} {d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂) (i j : {j : Fin d₂ // j ≠ j₀}) :
    retainedNoiseGram P k j₀ i j = ∫ ω, k ω i.1 * k ω j.1 ∂P := by rfl

private lemma memLp_comp_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (i : ι) : MemLp (fun ω ↦ f ω i) p P :=
  hf.mono ((measurable_pi_apply i).comp_aemeasurable hf.aemeasurable |>.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ norm_le_pi_norm (f ω) i)

private lemma memLp_two_mul_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    change (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  hf.mul hg

private lemma memLp_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp f 2 P :=
  hf.mono_exponent (by norm_num)

private lemma integral_sq_noise_mul_eq {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} {ν : Ω → ℝ} {g : Ω → γ} {h : γ → ℝ}
    (hν_indep : ν ⟂ᵢ[P] g) (hν_mem : MemLp ν 2 P) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hh_meas : Measurable h) (hhg_int : Integrable (fun ω ↦ h (g ω)) P) :
    Integrable (fun ω ↦ ν ω ^ 2 * h (g ω)) P ∧
      ∫ ω, ν ω ^ 2 * h (g ω) ∂P = ∫ ω, h (g ω) ∂P := by
  have hν_sq_int : Integrable (fun ω ↦ ν ω ^ 2) P :=
    (hν_mem.integrable_mul hν_mem).congr (Filter.Eventually.of_forall fun ω ↦ (pow_two (ν ω)).symm)
  have hind := hν_indep.comp (measurable_id.pow_const 2) hh_meas
  refine ⟨hind.integrable_mul hν_sq_int hhg_int, ?_⟩
  simpa [Function.comp_apply, hν_sq] using hind.integral_fun_mul_eq_mul_integral
    hν_sq_int.aestronglyMeasurable hhg_int.aestronglyMeasurable

private lemma integral_mul_relevanceParam_mul {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} (ρ : ℝ) {S ν f k : Ω → ℝ} {g : Ω → γ}
    {h : γ → ℝ} (hν_indep : ν ⟂ᵢ[P] g) (hν_int : Integrable ν P)
    (hν_mean : ∫ ω, ν ω ∂P = 0) (hh_meas : Measurable h)
    (h_eq : ∀ ω, h (g ω) = f ω * k ω) (hfk_int : Integrable (fun ω ↦ f ω * k ω) P)
    (hfSk_int : Integrable (fun ω ↦ f ω * (S ω * k ω)) P) :
    Integrable (fun ω ↦ f ω * (relevanceParam ρ S ν ω * k ω)) P ∧
      ∫ ω, f ω * (relevanceParam ρ S ν ω * k ω) ∂P = ρ * ∫ ω, f ω * (S ω * k ω) ∂P := by
  obtain ⟨hν_int', hν_zero'⟩ := integral_relevanceNoise_mul_eq_zero hν_indep hν_int hν_mean
    hh_meas (by simpa only [h_eq] using hfk_int)
  simp only [h_eq] at hν_int' hν_zero'
  have hsplit : (fun ω ↦ f ω * (relevanceParam ρ S ν ω * k ω)) = fun ω ↦
      ρ * (f ω * (S ω * k ω)) + Real.sqrt (1 - ρ ^ 2) * (ν ω * (f ω * k ω)) := by
    ext ω; simp only [relevanceParam_apply]; ring
  refine ⟨by rw [hsplit]; exact (hfSk_int.const_mul ρ).add (hν_int'.const_mul _), ?_⟩
  rw [hsplit, integral_add (hfSk_int.const_mul ρ) (hν_int'.const_mul _),
    integral_const_mul, integral_const_mul, hν_zero', mul_zero, add_zero]

private lemma integral_relevanceParam_mul_self {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsFiniteMeasure P] {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {S ν k₁ k₂ : Ω → ℝ} {g : Ω → γ} {hc hk : γ → ℝ}
    (hν_indep : ν ⟂ᵢ[P] g) (hν_mem : MemLp ν 2 P)
    (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hhc_meas : Measurable hc) (hhk_meas : Measurable hk)
    (hc_eq : ∀ ω, hc (g ω) = S ω * k₁ ω * k₂ ω) (hk_eq : ∀ ω, hk (g ω) = k₁ ω * k₂ ω)
    (hSk_int : Integrable (fun ω ↦ S ω * k₁ ω * k₂ ω) P)
    (hk_int : Integrable (fun ω ↦ k₁ ω * k₂ ω) P)
    (hSS_int : Integrable (fun ω ↦ (S ω * k₁ ω) * (S ω * k₂ ω)) P) :
    ∫ ω, (relevanceParam ρ S ν ω * k₁ ω) * (relevanceParam ρ S ν ω * k₂ ω) ∂P =
      ρ ^ 2 * ∫ ω, (S ω * k₁ ω) * (S ω * k₂ ω) ∂P + (1 - ρ ^ 2) * ∫ ω, k₁ ω * k₂ ω ∂P := by
  have hsq_r : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := by
    rw [Real.sq_sqrt]; nlinarith [hρ.1, hρ.2]
  obtain ⟨hν_c_int, hν_c_zero⟩ := integral_relevanceNoise_mul_eq_zero hν_indep
    (hν_mem.integrable one_le_two) hν_mean hhc_meas (by simpa only [hc_eq] using hSk_int)
  obtain ⟨hν_k_int, hν_k_eq⟩ := integral_sq_noise_mul_eq hν_indep hν_mem hν_sq hhk_meas
    (by simpa only [hk_eq] using hk_int)
  simp only [hc_eq] at hν_c_int hν_c_zero; simp only [hk_eq] at hν_k_int hν_k_eq
  have hsplit : (fun ω ↦ (relevanceParam ρ S ν ω * k₁ ω) * (relevanceParam ρ S ν ω * k₂ ω)) =
      fun ω ↦ (ρ ^ 2 * ((S ω * k₁ ω) * (S ω * k₂ ω)) +
        (1 - ρ ^ 2) * (ν ω ^ 2 * (k₁ ω * k₂ ω))) +
        (2 * ρ * Real.sqrt (1 - ρ ^ 2)) * (ν ω * (S ω * k₁ ω * k₂ ω)) := by
    ext ω; simp only [relevanceParam_apply]
    calc _ = ρ ^ 2 * ((S ω * k₁ ω) * (S ω * k₂ ω)) +
            Real.sqrt (1 - ρ ^ 2) ^ 2 * (ν ω ^ 2 * (k₁ ω * k₂ ω)) +
            2 * ρ * Real.sqrt (1 - ρ ^ 2) * (ν ω * (S ω * k₁ ω * k₂ ω)) := by ring
      _ = _ := by rw [hsq_r]
  have h12_int : Integrable (fun ω ↦ ρ ^ 2 * ((S ω * k₁ ω) * (S ω * k₂ ω)) +
      (1 - ρ ^ 2) * (ν ω ^ 2 * (k₁ ω * k₂ ω))) P :=
    (hSS_int.const_mul (ρ ^ 2)).add (hν_k_int.const_mul (1 - ρ ^ 2))
  rw [hsplit, integral_add h12_int (hν_c_int.const_mul _),
    integral_add (hSS_int.const_mul _) (hν_k_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hν_c_zero, hν_k_eq, mul_zero, add_zero]

private lemma retainedGramMatrix_entry_decomp {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {S ν : Ω → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P) :
    (∀ i₁ i₂ : Fin d₁, retainedGramMatrix P ρ S ν b₀ k j₀ (Sum.inl i₁) (Sum.inl i₂) =
      retainedSignalGram P S b₀ k j₀ (Sum.inl i₁) (Sum.inl i₂)) ∧
    (∀ (i : Fin d₁) (j : {j : Fin d₂ // j ≠ j₀}),
      retainedGramMatrix P ρ S ν b₀ k j₀ (Sum.inl i) (Sum.inr j) =
        ρ * retainedSignalGram P S b₀ k j₀ (Sum.inl i) (Sum.inr j)) ∧
    (∀ (j : {j : Fin d₂ // j ≠ j₀}) (i : Fin d₁),
      retainedGramMatrix P ρ S ν b₀ k j₀ (Sum.inr j) (Sum.inl i) =
        ρ * retainedSignalGram P S b₀ k j₀ (Sum.inr j) (Sum.inl i)) ∧
    (∀ j₁ j₂ : {j : Fin d₂ // j ≠ j₀},
      retainedGramMatrix P ρ S ν b₀ k j₀ (Sum.inr j₁) (Sum.inr j₂) =
        ρ ^ 2 * retainedSignalGram P S b₀ k j₀ (Sum.inr j₁) (Sum.inr j₂) +
          (1 - ρ ^ 2) * retainedNoiseGram P k j₀ j₁ j₂) := by
  let hSk := fun j ↦ memLp_two_mul_four hS_mem (memLp_comp_pi hk_mem j)
  let hb₀ := fun i ↦ memLp_comp_pi hb₀_mem i
  let hk₂ := fun j ↦ memLp_two_of_memLp_four (memLp_comp_pi hk_mem j)
  have h12 : ∀ i₁ j₂, retainedGramMatrix P ρ S ν b₀ k j₀ (Sum.inl i₁) (Sum.inr j₂) =
      ρ * retainedSignalGram P S b₀ k j₀ (Sum.inl i₁) (Sum.inr j₂) := fun i₁ j₂ ↦ by
    simp only [retainedGramMatrix_apply, retainedSignalGram_apply, retainedSieve_inl,
      retainedSieve_inr, Sum.elim_inl, Sum.elim_inr]
    exact (integral_mul_relevanceParam_mul ρ hν_indep (hν_mem.integrable one_le_two) hν_mean
      (h := fun t : (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) ↦ t.1 i₁ * t.2.2 j₂.1) (by fun_prop)
      (fun _ ↦ rfl) ((hb₀ i₁).integrable_mul (hk₂ j₂.1))
      ((hb₀ i₁).integrable_mul (hSk j₂.1))).2
  refine ⟨fun _ _ ↦ rfl, h12, fun j₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩
  · have hi := h12 i₂ j₁
    simp only [retainedGramMatrix_apply, retainedSignalGram_apply] at hi ⊢
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _), hi,
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)]
  · simp only [retainedGramMatrix_apply, retainedSignalGram_apply, retainedNoiseGram_apply,
      retainedSieve_inr, Sum.elim_inr]
    exact integral_relevanceParam_mul_self hρ hν_indep hν_mem hν_mean hν_sq
      (hc := fun t : (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) ↦ t.2.1 * t.2.2 j₁.1 * t.2.2 j₂.1)
      (hk := fun t : (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) ↦ t.2.2 j₁.1 * t.2.2 j₂.1)
      (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)
      ((hSk j₁.1).integrable_mul (hk₂ j₂.1)) ((hk₂ j₁.1).integrable_mul (hk₂ j₂.1))
      ((hSk j₁.1).integrable_mul (hSk j₂.1))

private lemma retainedCrossVec_decomp {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {S ν : Ω → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P) :
    (∀ i : Fin d₁, retainedCrossVec P ρ S ν b₀ k j₀ (Sum.inl i) =
      ρ * ∫ ω, b₀ ω i * (S ω * k ω j₀) ∂P) ∧
    (∀ j : {j : Fin d₂ // j ≠ j₀}, retainedCrossVec P ρ S ν b₀ k j₀ (Sum.inr j) =
      ρ ^ 2 * ∫ ω, (S ω * k ω j.1) * (S ω * k ω j₀) ∂P +
        (1 - ρ ^ 2) * ∫ ω, k ω j.1 * k ω j₀ ∂P) := by
  let hSk := fun j ↦ memLp_two_mul_four hS_mem (memLp_comp_pi hk_mem j)
  let hb₀ := fun i ↦ memLp_comp_pi hb₀_mem i
  let hk₂ := fun j ↦ memLp_two_of_memLp_four (memLp_comp_pi hk_mem j)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [retainedCrossVec_apply, retainedSieve_inl]
    exact (integral_mul_relevanceParam_mul ρ hν_indep (hν_mem.integrable one_le_two) hν_mean
      (h := fun t : (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) ↦ t.1 i * t.2.2 j₀) (by fun_prop)
      (fun _ ↦ rfl) ((hb₀ i).integrable_mul (hk₂ j₀)) ((hb₀ i).integrable_mul (hSk j₀))).2
  · simp only [retainedCrossVec_apply, retainedSieve_inr]
    exact integral_relevanceParam_mul_self hρ hν_indep hν_mem hν_mean hν_sq
      (hc := fun t : (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) ↦ t.2.1 * t.2.2 j.1 * t.2.2 j₀)
      (hk := fun t : (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) ↦ t.2.2 j.1 * t.2.2 j₀)
      (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)
      ((hSk j.1).integrable_mul (hk₂ j₀)) ((hk₂ j.1).integrable_mul (hk₂ j₀))
      ((hSk j.1).integrable_mul (hSk j₀))

private lemma quadForm_retainedGramMatrix_eq {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {S ν : Ω → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P)
    (v : RetainedIdx d₁ d₂ j₀ → ℝ) :
    let w : RetainedIdx d₁ d₂ j₀ → ℝ :=
      Sum.elim (fun i ↦ v (Sum.inl i)) (fun j ↦ ρ * v (Sum.inr j))
    let v₂ : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ v (Sum.inr j)
    v ⬝ᵥ retainedGramMatrix P ρ S ν b₀ k j₀ *ᵥ v =
      w ⬝ᵥ retainedSignalGram P S b₀ k j₀ *ᵥ w +
        (1 - ρ ^ 2) * (v₂ ⬝ᵥ retainedNoiseGram P k j₀ *ᵥ v₂) := by
  dsimp only
  obtain ⟨hde11, hde12, hde21, hde22⟩ := retainedGramMatrix_entry_decomp hρ j₀ hν_indep hν_mem
    hν_mean hν_sq hb₀_mem hS_mem hk_mem
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp_rw [hde11, hde12, hde21, hde22]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib]
  have t12 : (∑ i₁, ∑ j₂, v (Sum.inl i₁) *
      (ρ * retainedSignalGram P S b₀ k j₀ (Sum.inl i₁) (Sum.inr j₂) * v (Sum.inr j₂))) =
      ∑ i₁, ∑ j₂, v (Sum.inl i₁) *
        (retainedSignalGram P S b₀ k j₀ (Sum.inl i₁) (Sum.inr j₂) * (ρ * v (Sum.inr j₂))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have t21 : (∑ j₁, ∑ i₂, v (Sum.inr j₁) *
      (ρ * retainedSignalGram P S b₀ k j₀ (Sum.inr j₁) (Sum.inl i₂) * v (Sum.inl i₂))) =
      ∑ j₁, ∑ i₂, ρ * v (Sum.inr j₁) *
        (retainedSignalGram P S b₀ k j₀ (Sum.inr j₁) (Sum.inl i₂) * v (Sum.inl i₂)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have t22a : (∑ j₁, ∑ j₂, v (Sum.inr j₁) *
      (ρ ^ 2 * retainedSignalGram P S b₀ k j₀ (Sum.inr j₁) (Sum.inr j₂) * v (Sum.inr j₂))) =
      ∑ j₁, ∑ j₂, ρ * v (Sum.inr j₁) *
        (retainedSignalGram P S b₀ k j₀ (Sum.inr j₁) (Sum.inr j₂) * (ρ * v (Sum.inr j₂))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have t22b : (∑ j₁, ∑ j₂, v (Sum.inr j₁) *
      ((1 - ρ ^ 2) * retainedNoiseGram P k j₀ j₁ j₂ * v (Sum.inr j₂))) =
      ∑ j₁, ∑ j₂, (1 - ρ ^ 2) *
        (v (Sum.inr j₁) * (retainedNoiseGram P k j₀ j₁ j₂ * v (Sum.inr j₂))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [t12, t21, t22a, t22b]; ring

private lemma retainedGramMatrix_isSymm {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) : (retainedGramMatrix P ρ S ν b₀ k j₀).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, retainedGramMatrix_apply, mul_comm]

/-- **Uniform positive definiteness of the retained Gram matrix**: if `G_S = E[(b₀, S k_{-j₀})⊗²]`
and `G_ν = E[k_{-j₀}⊗²]` are positive definite, then `retainedGramMatrix` admits a uniform
quadratic lower bound `μ_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ G(ρ) *ᵥ v` across all `ρ ∈ [-1, 1]`. -/
theorem retainedGramMatrix_posDef_uniform {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hd₁ : 0 < d₁) {S ν : Ω → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P)
    (hGS : (retainedSignalGram P S b₀ k j₀).PosDef)
    (hGν : (retainedNoiseGram P k j₀).PosDef) :
    ∃ μ_lo : ℝ, 0 < μ_lo ∧ ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      (retainedGramMatrix P ρ S ν b₀ k j₀).PosDef ∧
      IsUnit (retainedGramMatrix P ρ S ν b₀ k j₀) ∧
      ∀ v : RetainedIdx d₁ d₂ j₀ → ℝ,
        μ_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ retainedGramMatrix P ρ S ν b₀ k j₀ *ᵥ v := by
  have : Nonempty (RetainedIdx d₁ d₂ j₀) := ⟨Sum.inl ⟨0, hd₁⟩⟩
  let μ_S : ℝ := hGS.isHermitian.minEigenvalue
  obtain ⟨μ_ν, hμ_ν_pos, hμ_ν_le⟩ : ∃ μ_ν > 0, ∀ v₂ : {j : Fin d₂ // j ≠ j₀} → ℝ,
      μ_ν * (v₂ ⬝ᵥ v₂) ≤ v₂ ⬝ᵥ retainedNoiseGram P k j₀ *ᵥ v₂ := by
    by_cases hne : Nonempty {j : Fin d₂ // j ≠ j₀}
    · exact ⟨hGν.isHermitian.minEigenvalue, hGν.minEigenvalue_pos,
        fun v₂ ↦ hGν.isHermitian.minEigenvalue_mul_dotProduct_le v₂⟩
    · exact ⟨1, one_pos, fun v₂ ↦ by
        simp [dotProduct, Finset.eq_empty_of_forall_notMem fun j _ ↦ hne ⟨j⟩]⟩
  let μ_lo := min μ_S μ_ν
  have hμ_lo_pos : 0 < μ_lo := lt_min hGS.minEigenvalue_pos hμ_ν_pos
  refine ⟨μ_lo, hμ_lo_pos, fun ρ hρ ↦ ?_⟩
  have hquad : ∀ v : RetainedIdx d₁ d₂ j₀ → ℝ,
      μ_lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ retainedGramMatrix P ρ S ν b₀ k j₀ *ᵥ v := fun v ↦ by
    let v₁ : Fin d₁ → ℝ := fun i ↦ v (Sum.inl i)
    let v₂ : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ v (Sum.inr j)
    let w : RetainedIdx d₁ d₂ j₀ → ℝ := Sum.elim v₁ (fun j ↦ ρ * v₂ j)
    have h1_sub_nn : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr (by nlinarith [hρ.1, hρ.2])
    have hvv : v ⬝ᵥ v = v₁ ⬝ᵥ v₁ + v₂ ⬝ᵥ v₂ := by
      simp only [dotProduct, Fintype.sum_sum_type]; rfl
    have hww : w ⬝ᵥ w = v₁ ⬝ᵥ v₁ + ρ ^ 2 * (v₂ ⬝ᵥ v₂) := by
      simp only [dotProduct, Fintype.sum_sum_type, Finset.mul_sum, w, Sum.elim_inl, Sum.elim_inr]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hv₁_nn : 0 ≤ v₁ ⬝ᵥ v₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hv₂_nn : 0 ≤ v₂ ⬝ᵥ v₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hconv : μ_lo ≤ ρ ^ 2 * μ_S + (1 - ρ ^ 2) * μ_ν := by
      rw [show μ_lo = ρ ^ 2 * μ_lo + (1 - ρ ^ 2) * μ_lo from by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg ρ))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) h1_sub_nn)
    rw [quadForm_retainedGramMatrix_eq hρ j₀ hν_indep hν_mem hν_mean hν_sq hb₀_mem hS_mem hk_mem]
    calc μ_lo * (v ⬝ᵥ v) = μ_lo * (v₁ ⬝ᵥ v₁) + μ_lo * (v₂ ⬝ᵥ v₂) := by rw [hvv, mul_add]
      _ ≤ μ_S * (v₁ ⬝ᵥ v₁) + (ρ ^ 2 * μ_S + (1 - ρ ^ 2) * μ_ν) * (v₂ ⬝ᵥ v₂) :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hv₁_nn)
          (mul_le_mul_of_nonneg_right hconv hv₂_nn)
      _ = μ_S * (w ⬝ᵥ w) + (1 - ρ ^ 2) * (μ_ν * (v₂ ⬝ᵥ v₂)) := by rw [hww]; ring
      _ ≤ w ⬝ᵥ retainedSignalGram P S b₀ k j₀ *ᵥ w +
            (1 - ρ ^ 2) * (v₂ ⬝ᵥ retainedNoiseGram P k j₀ *ᵥ v₂) :=
        add_le_add (hGS.isHermitian.minEigenvalue_mul_dotProduct_le w)
          (mul_le_mul_of_nonneg_left (hμ_ν_le v₂) h1_sub_nn)
  have hpos : (retainedGramMatrix P ρ S ν b₀ k j₀).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (retainedGramMatrix_isSymm P ρ S ν b₀ k j₀)) fun x hx ↦ by
      have hx_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
      simpa only [star_trivial] using (mul_pos hμ_lo_pos hx_pos).trans_le (hquad x)
  exact ⟨hpos, hpos.isUnit, hquad⟩

private lemma norm_toLp_le_of_quad_le {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 < μ)
    {x y : ι → ℝ} (hxy : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ y) :
    ‖WithLp.toLp 2 x‖ ≤ μ⁻¹ * ‖WithLp.toLp 2 y‖ := by
  have hdot_sq : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hcs : x ⬝ᵥ y ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
    simpa [dotProduct, PiLp.inner_apply, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  have hle : μ * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ :=
    (hdot_sq ▸ hxy).trans hcs
  by_cases hx0 : ‖WithLp.toLp 2 x‖ = 0
  · rw [hx0]; positivity
  · have hx_pos : 0 < ‖WithLp.toLp 2 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    exact (le_inv_mul_iff₀ hμ).mpr (by nlinarith)

private lemma projCoeff_nonZ_normal_eq {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {S ν : Ω → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P)
    (hG_unit : IsUnit (retainedGramMatrix P ρ S ν b₀ k j₀)) :
    let G₁₁ : Matrix (Fin d₁) (Fin d₁) ℝ :=
      (retainedSignalGram P S b₀ k j₀).submatrix Sum.inl Sum.inl
    let G₁₂ : Matrix (Fin d₁) {j : Fin d₂ // j ≠ j₀} ℝ :=
      Matrix.of fun i j ↦ retainedSignalGram P S b₀ k j₀ (Sum.inl i) (Sum.inr j)
    let u₁_S : Fin d₁ → ℝ := fun i ↦ ∫ ω, b₀ ω i * (S ω * k ω j₀) ∂P
    let α : Fin d₁ → ℝ := fun i ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inl i)
    let β : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inr j)
    G₁₁ *ᵥ α = ρ • (u₁_S - G₁₂ *ᵥ β) := by
  dsimp only
  have hmul : retainedGramMatrix P ρ S ν b₀ k j₀ *ᵥ projCoeff P ρ S ν b₀ k j₀ =
      retainedCrossVec P ρ S ν b₀ k j₀ := by
    rw [projCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((retainedGramMatrix P ρ S ν b₀ k j₀).isUnit_iff_isUnit_det.mp hG_unit), Matrix.one_mulVec]
  obtain ⟨hde11, hde12, -, -⟩ := retainedGramMatrix_entry_decomp hρ j₀ hν_indep hν_mem
    hν_mean hν_sq hb₀_mem hS_mem hk_mem
  have huc := (retainedCrossVec_decomp hρ j₀ hν_indep hν_mem hν_mean hν_sq
    hb₀_mem hS_mem hk_mem).1
  ext i
  have hi := congrFun hmul (Sum.inl i)
  rw [huc i, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hi
  simp_rw [hde11 i, hde12 i] at hi
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, Matrix.of_apply]
  have hsum : ∑ x : {j : Fin d₂ // j ≠ j₀}, ρ * retainedSignalGram P S b₀ k j₀ (Sum.inl i)
      (Sum.inr x) * projCoeff P ρ S ν b₀ k j₀ (Sum.inr x) =
      ρ * ∑ x : {j : Fin d₂ // j ≠ j₀}, retainedSignalGram P S b₀ k j₀ (Sum.inl i) (Sum.inr x) *
        projCoeff P ρ S ν b₀ k j₀ (Sum.inr x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma norm_toLp_sumElim_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim x₁ x₂)‖ ^ 2 = ‖WithLp.toLp 2 x₁‖ ^ 2 + ‖WithLp.toLp 2 x₂‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

/-- **Order `O(ρ)` of the non-`Z` projection block `α(ρ)` and uniform bound on `projCoeff`**:
under uniform positive definiteness of `retainedSignalGram` and `retainedNoiseGram`,
`‖projCoeff‖ ≤ C_proj` and `‖α(ρ)‖ ≤ C_α * |ρ|` uniformly for `ρ ∈ [-1, 1]`. -/
theorem projCoeff_bound_and_nonZ_order {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hd₁ : 0 < d₁) {S ν : Ω → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P)
    (hGS : (retainedSignalGram P S b₀ k j₀).PosDef)
    (hGν : (retainedNoiseGram P k j₀).PosDef) :
    ∃ C_proj C_α : ℝ, 0 < C_proj ∧ 0 < C_α ∧ ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ‖WithLp.toLp 2 (projCoeff P ρ S ν b₀ k j₀)‖ ≤ C_proj ∧
      ‖WithLp.toLp 2 (fun i ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inl i))‖ ≤ C_α * |ρ| := by
  obtain ⟨μ_lo, hμ_lo_pos, hG_unif⟩ := retainedGramMatrix_posDef_uniform hd₁ j₀
    hν_indep hν_mem hν_mean hν_sq hb₀_mem hS_mem hk_mem hGS hGν
  let u₁_S : Fin d₁ → ℝ := fun i ↦ ∫ ω, b₀ ω i * (S ω * k ω j₀) ∂P
  let u₂_S : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ ∫ ω, (S ω * k ω j.1) * (S ω * k ω j₀) ∂P
  let u₂_k : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ ∫ ω, k ω j.1 * k ω j₀ ∂P
  let U_max : ℝ := ‖WithLp.toLp 2 u₁_S‖ + ‖WithLp.toLp 2 u₂_S‖ + ‖WithLp.toLp 2 u₂_k‖ + 1
  let C_proj : ℝ := μ_lo⁻¹ * U_max
  let G₁₁ : Matrix (Fin d₁) (Fin d₁) ℝ :=
    (retainedSignalGram P S b₀ k j₀).submatrix Sum.inl Sum.inl
  have hG11_pd : G₁₁.PosDef := hGS.submatrix Sum.inl_injective
  have : Nonempty (Fin d₁) := ⟨⟨0, hd₁⟩⟩
  let μ₁ : ℝ := hG11_pd.isHermitian.minEigenvalue
  have hμ₁_pos : 0 < μ₁ := hG11_pd.minEigenvalue_pos
  let G₁₂ : Matrix (Fin d₁) {j : Fin d₂ // j ≠ j₀} ℝ :=
    Matrix.of fun i j ↦ retainedSignalGram P S b₀ k j₀ (Sum.inl i) (Sum.inr j)
  let C_α : ℝ := μ₁⁻¹ * (‖WithLp.toLp 2 u₁_S‖ + Matrix.spectralNorm G₁₂ * C_proj) + 1
  have hC_proj_pos : 0 < C_proj := by dsimp [C_proj, U_max]; positivity
  have hC_α_pos : 0 < C_α := by have := Matrix.spectralNorm_nonneg G₁₂; dsimp [C_α]; positivity
  refine ⟨C_proj, C_α, hC_proj_pos, hC_α_pos, fun ρ hρ ↦ ?_⟩
  obtain ⟨_, hG_unit, hG_quad⟩ := hG_unif ρ hρ
  have hu_bound : ‖WithLp.toLp 2 (retainedCrossVec P ρ S ν b₀ k j₀)‖ ≤ U_max := by
    obtain ⟨hu1, hu2⟩ := retainedCrossVec_decomp hρ j₀ hν_indep hν_mem hν_mean hν_sq
      hb₀_mem hS_mem hk_mem
    let w₁ : RetainedIdx d₁ d₂ j₀ → ℝ := Sum.elim (ρ • u₁_S) 0
    let w₂ : RetainedIdx d₁ d₂ j₀ → ℝ := Sum.elim 0 (ρ ^ 2 • u₂_S)
    let w₃ : RetainedIdx d₁ d₂ j₀ → ℝ := Sum.elim 0 ((1 - ρ ^ 2) • u₂_k)
    have hsplit : retainedCrossVec P ρ S ν b₀ k j₀ = w₁ + w₂ + w₃ := by
      ext p; rcases p with i | j
      · simpa [w₁, w₂, w₃, u₁_S] using hu1 i
      · simpa [w₁, w₂, w₃, u₂_S, u₂_k] using hu2 j
    have hle_sum : ∀ (u₁ : Fin d₁ → ℝ) (u₂ : {j : Fin d₂ // j ≠ j₀} → ℝ),
        ‖WithLp.toLp 2 (Sum.elim u₁ u₂)‖ ≤ ‖WithLp.toLp 2 u₁‖ + ‖WithLp.toLp 2 u₂‖ :=
      fun u₁ u₂ ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
        rw [norm_toLp_sumElim_sq, add_sq]; nlinarith [norm_nonneg (WithLp.toLp 2 u₁),
          norm_nonneg (WithLp.toLp 2 u₂)])
    have h1 : ‖WithLp.toLp 2 w₁‖ ≤ ‖WithLp.toLp 2 u₁_S‖ := (hle_sum _ _).trans (by
      rw [show WithLp.toLp 2 (0 : {j : Fin d₂ // j ≠ j₀} → ℝ) = 0 from rfl, norm_zero,
        add_zero, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hρ))
    have h2 : ‖WithLp.toLp 2 w₂‖ ≤ ‖WithLp.toLp 2 u₂_S‖ := (hle_sum _ _).trans (by
      rw [show WithLp.toLp 2 (0 : Fin d₁ → ℝ) = 0 from rfl, norm_zero, zero_add,
        WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [abs_nonneg ρ, abs_le.mpr hρ]))
    have h3 : ‖WithLp.toLp 2 w₃‖ ≤ ‖WithLp.toLp 2 u₂_k‖ := (hle_sum _ _).trans (by
      rw [show WithLp.toLp 2 (0 : Fin d₁ → ℝ) = 0 from rfl, norm_zero, zero_add,
        WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hρ.1, hρ.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [sq_nonneg ρ]))
    rw [hsplit, WithLp.toLp_add, WithLp.toLp_add]
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h3).trans (by linarith))
  have hθ_norm : ‖WithLp.toLp 2 (projCoeff P ρ S ν b₀ k j₀)‖ ≤ C_proj := by
    have hmul : retainedGramMatrix P ρ S ν b₀ k j₀ *ᵥ projCoeff P ρ S ν b₀ k j₀ =
        retainedCrossVec P ρ S ν b₀ k j₀ := by
      rw [projCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((retainedGramMatrix P ρ S ν b₀ k j₀).isUnit_iff_isUnit_det.mp hG_unit),
        Matrix.one_mulVec]
    exact (norm_toLp_le_of_quad_le hμ_lo_pos
      (hmul ▸ hG_quad (projCoeff P ρ S ν b₀ k j₀))).trans
      (mul_le_mul_of_nonneg_left hu_bound (inv_nonneg.mpr hμ_lo_pos.le))
  refine ⟨hθ_norm, ?_⟩
  let α : Fin d₁ → ℝ := fun i ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inl i)
  let β : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inr j)
  have hα_quad : μ₁ * (α ⬝ᵥ α) ≤ α ⬝ᵥ (ρ • (u₁_S - G₁₂ *ᵥ β)) :=
    (hG11_pd.isHermitian.minEigenvalue_mul_dotProduct_le α).trans_eq
      (by rw [projCoeff_nonZ_normal_eq hρ j₀ hν_indep hν_mem hν_mean hν_sq
        hb₀_mem hS_mem hk_mem hG_unit])
  have hβ_le : ‖WithLp.toLp 2 β‖ ≤ C_proj := by
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_) hθ_norm
    rw [show projCoeff P ρ S ν b₀ k j₀ = Sum.elim α β from by ext p; rcases p with i | j <;> rfl,
      norm_toLp_sumElim_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hα_le := norm_toLp_le_of_quad_le hμ₁_pos hα_quad
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, WithLp.toLp_sub] at hα_le
  have hdiff : ‖WithLp.toLp 2 u₁_S - WithLp.toLp 2 (G₁₂ *ᵥ β)‖ ≤
      ‖WithLp.toLp 2 u₁_S‖ + Matrix.spectralNorm G₁₂ * C_proj :=
    (norm_sub_le _ _).trans (add_le_add le_rfl
      ((Matrix.norm_toEuclideanLin_le_spectralNorm G₁₂ (WithLp.toLp 2 β)).trans
        (mul_le_mul_of_nonneg_left hβ_le (Matrix.spectralNorm_nonneg _))))
  calc ‖WithLp.toLp 2 α‖ ≤ μ₁⁻¹ * (|ρ| * ‖WithLp.toLp 2 u₁_S - WithLp.toLp 2 (G₁₂ *ᵥ β)‖) := hα_le
    _ ≤ μ₁⁻¹ * (|ρ| * (‖WithLp.toLp 2 u₁_S‖ + Matrix.spectralNorm G₁₂ * C_proj)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff (abs_nonneg ρ))
        (inv_nonneg.mpr hμ₁_pos.le)
    _ ≤ C_α * |ρ| := by have := abs_nonneg ρ; dsimp [C_α]; nlinarith

/-- When `b₀` is orthogonal to `S · k`, the non-`Z` projection block `α(ρ)` vanishes
identically for all `ρ ∈ [-1, 1]` (Appendix Proposition C.1). -/
theorem projCoeff_nonZ_eq_zero_of_orthog {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hd₁ : 0 < d₁) {S ν : Ω → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P)
    (hGS : (retainedSignalGram P S b₀ k j₀).PosDef)
    (hGν : (retainedNoiseGram P k j₀).PosDef)
    (horth : ∀ (i : Fin d₁) (j : Fin d₂), ∫ ω, b₀ ω i * (S ω * k ω j) ∂P = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ i : Fin d₁, projCoeff P ρ S ν b₀ k j₀ (Sum.inl i) = 0 := by
  obtain ⟨_, _, hG_unif⟩ := retainedGramMatrix_posDef_uniform hd₁ j₀
    hν_indep hν_mem hν_mean hν_sq hb₀_mem hS_mem hk_mem hGS hGν
  obtain ⟨_, hG_unit, _⟩ := hG_unif ρ hρ
  have hrow1 := projCoeff_nonZ_normal_eq hρ j₀ hν_indep hν_mem hν_mean hν_sq
    hb₀_mem hS_mem hk_mem hG_unit
  let G₁₁ : Matrix (Fin d₁) (Fin d₁) ℝ :=
    (retainedSignalGram P S b₀ k j₀).submatrix Sum.inl Sum.inl
  have hG11_pd : G₁₁.PosDef := hGS.submatrix Sum.inl_injective
  have : Nonempty (Fin d₁) := ⟨⟨0, hd₁⟩⟩
  have hμ₁_pos : 0 < hG11_pd.isHermitian.minEigenvalue := hG11_pd.minEigenvalue_pos
  let α : Fin d₁ → ℝ := fun i ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inl i)
  have hzero_rhs : G₁₁ *ᵥ α = 0 := by rw [hrow1]; ext i; simp [Matrix.mulVec, dotProduct, horth i]
  have hle : hG11_pd.isHermitian.minEigenvalue * (α ⬝ᵥ α) ≤ 0 :=
    (hG11_pd.isHermitian.minEigenvalue_mul_dotProduct_le α).trans_eq
      (by rw [hzero_rhs, dotProduct_zero])
  have hα_nn : 0 ≤ α ⬝ᵥ α := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact congrFun (dotProduct_self_eq_zero.mp (by nlinarith))

/-- When `S` is centered and independent of `(b₀, k)`, the non-`Z` projection block `α(ρ)`
vanishes identically for all `ρ ∈ [-1, 1]` (Proposition 5.1, Appendix Proposition C.1). -/
theorem projCoeff_nonZ_eq_zero_of_indep {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hd₁ : 0 < d₁) {S ν : Ω → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hS_indep : S ⟂ᵢ[P] (fun ω ↦ (b₀ ω, k ω))) (hS_mean : ∫ ω, S ω ∂P = 0)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P)
    (hGS : (retainedSignalGram P S b₀ k j₀).PosDef)
    (hGν : (retainedNoiseGram P k j₀).PosDef)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ i : Fin d₁, projCoeff P ρ S ν b₀ k j₀ (Sum.inl i) = 0 := by
  refine projCoeff_nonZ_eq_zero_of_orthog hd₁ j₀ hν_indep hν_mem hν_mean hν_sq
    hb₀_mem hS_mem hk_mem hGS hGν (fun i j ↦ ?_) hρ
  have hzero := (integral_relevanceNoise_mul_eq_zero hS_indep
    ((memLp_two_of_memLp_four hS_mem).integrable one_le_two) hS_mean
    (h := fun t : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ t.1 i * t.2 j) (by fun_prop)
    ((memLp_comp_pi hb₀_mem i).integrable_mul
      (memLp_two_of_memLp_four (memLp_comp_pi hk_mem j)))).2
  rw [← show ∫ ω, b₀ ω i * (S ω * k ω j) ∂P = ∫ ω, S ω * (b₀ ω i * k ω j) ∂P from
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)] at hzero
  exact hzero

end SieveGram

end Papers.arxiv_2610_14695
