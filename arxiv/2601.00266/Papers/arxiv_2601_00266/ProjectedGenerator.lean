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
public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.GlobalScrooge
public import Papers.arxiv_2601_00266.ScroogeMomentProperties
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScroogeApprox
import Papers.arxiv_2601_00266.UnnormScroogeApprox
import Papers.arxiv_2601_00266.UnnormScroogeMean
import Papers.arxiv_2601_00266.UnnormScroogeOutcomes
import Papers.arxiv_2601_00266.UnnormScroogeVariance
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Emergent Generalized Scrooge `k`-Designs from Approximate Scrooge `2k`-Designs and cTPQ States

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, Sec. III.B, Sec. III.B.3, App. D):
`scroogeSphereMeasure`, `scroogeStateUnit`, `projens_approxScrooge_repaired`,
`projens_2ktok_scrooge_repaired`, `projectedGenerator_2kdesign_*`, `ctpq_projectedGenerator_*`,
`ctpqGibbs_projectedGenerator_bound`, and `projectedGenerator_witness`.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`):
* Sec. III.B Theorem 2 (Eq. (17), lines 469–478,
  where v3 restored `D_A ‖σ‖₂²` in `O(√(D_A^k (ε + ‖σ‖₂ + D_A ‖σ‖₂²)))`).
* Sec. III.B.3 (canonical thermal pure quantum ensemble, lines 526–541).
* App. D Theorem 6 (lines 1802–1839, where v3 fixed the variance
  factor to `(k^{k+2} D_A^{k-1} / D_B)(1 + (4^k / k^2) D_A^2 D_B ‖σ‖₂²)` and restored `Real.sqrt`
  on `(D ‖σ‖₂² - 1) / (D + 1)`).
* App. D Theorem 7 (Eq. (157), lines
  1841–1944, where v3 fixed the variance factor to `(k^{k+2} D_A^{k-1} / D_B)(1 + (4^k / k^2)
  D_A^2 D_B ‖σ‖₂² + D ε / k^2 + (4^k / k) D ‖σ‖₂)`, giving `O(4^k k^k D_A^{k+1} ‖σ‖₂² + ...)`).
-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### 1. Exact Scrooge measure on the sphere and unit-norm realization -/

section ScroogeSphereMeasure
variable {d : Type*} [Fintype d]

/-- Canonical Scrooge probability measure on the unit sphere weighting `uniformSphereMeasure` by
`scroogeWeight σ`. -/
def scroogeSphereMeasure (σ : Matrix d d ℂ) : Measure (sphere (0 : EuclideanSpace ℂ d) 1) :=
  (uniformSphereMeasure (EuclideanSpace ℂ d)).withDensity
    (fun φ ↦ ENNReal.ofReal (scroogeWeight σ φ.val.ofLp))

/-- Definitional expansion of `scroogeSphereMeasure`. -/
theorem scroogeSphereMeasure_def (σ : Matrix d d ℂ) :
    scroogeSphereMeasure σ = (uniformSphereMeasure (EuclideanSpace ℂ d)).withDensity
      (fun φ ↦ ENNReal.ofReal (scroogeWeight σ φ.val.ofLp)) := by rfl

/-- Integration against `scroogeSphereMeasure σ` for positive semidefinite `σ`. -/
theorem integral_scroogeSphereMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (g : sphere (0 : EuclideanSpace ℂ d) 1 → E) :
    ∫ φ, g φ ∂scroogeSphereMeasure σ =
      ∫ φ, scroogeWeight σ φ.val.ofLp • g φ ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by
  rw [scroogeSphereMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (continuous_scroogeWeight σ).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (scroogeWeight_nonneg hσ _)])

/-- For any density matrix `σ`, `scroogeSphereMeasure σ` is a probability measure. -/
theorem isProbabilityMeasure_scroogeSphereMeasure {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) :
    IsProbabilityMeasure (scroogeSphereMeasure σ) := by
  classical have : Nonempty d := hσ.nonempty
  have hmean : ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, scroogeWeight σ φ.val.ofLp
      ∂uniformSphereMeasure (EuclideanSpace ℂ d) = 1 := by
    have hC := integral_scroogeWeight_eq_trace hσ.posSemidef
    rw [integral_complex_ofReal, hσ.trace] at hC; simpa using congrArg Complex.re hC
  rw [isProbabilityMeasure_iff, scroogeSphereMeasure_def, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_continuous_sphere (continuous_scroogeWeight σ))
      (Filter.Eventually.of_forall fun φ ↦ scroogeWeight_nonneg hσ.posSemidef _),
    hmean, ENNReal.ofReal_one]

/-- Everywhere-unit-norm modification of `scroogeState σ` on the unit sphere. -/
def scroogeStateUnit [DecidableEq d] [Nonempty d] (σ : Matrix d d ℂ)
    (φ : sphere (0 : EuclideanSpace ℂ d) 1) : d → ℂ :=
  if 0 < scroogeOverlap σ φ.val.ofLp then scroogeState σ φ.val.ofLp
  else fun i ↦ if i = Classical.arbitrary d then 1 else 0

/-- Definitional expansion of `scroogeStateUnit`. -/
theorem scroogeStateUnit_def [DecidableEq d] [Nonempty d] (σ : Matrix d d ℂ)
    (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
    scroogeStateUnit σ φ = if 0 < scroogeOverlap σ φ.val.ofLp then scroogeState σ φ.val.ofLp
      else fun i ↦ if i = Classical.arbitrary d then 1 else 0 := by rfl

/-- Pointwise unit-norm normalization of `scroogeStateUnit`. -/
theorem norm_sq_scroogeStateUnit [DecidableEq d] [Nonempty d] {σ : Matrix d d ℂ}
    (hσ : σ.PosSemidef) (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
    ∑ p : d, ‖scroogeStateUnit σ φ p‖ ^ 2 = 1 := by
  rw [scroogeStateUnit_def]; split_ifs with hpos
  · simp only [scroogeState_apply, norm_mul, mul_pow, ← Finset.mul_sum,
      ← scroogeOverlap_eq_norm_sq_scroogeDistortVec hσ φ.val.ofLp, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [Finset.sum_eq_single (Classical.arbitrary d)] <;> simp +contextual

/-- Coordinatewise measurability of `scroogeStateUnit σ` on the unit sphere. -/
theorem measurable_scroogeStateUnit [DecidableEq d] [Nonempty d] (σ : Matrix d d ℂ) (p : d) :
    Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeStateUnit σ φ p) := by
  have hdist : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeDistortVec σ φ.val.ofLp p) := by
    have hc : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        ∑ j : d, sqrtDensity σ p j * φ.val j) := continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)
    simpa only [scroogeDistortVec_apply, Matrix.mulVec, dotProduct] using hc.measurable
  have hsc := ((Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (continuous_scroogeOverlap σ).measurable)).inv).mul hdist
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeStateUnit σ φ p) = fun φ ↦
      if 0 < scroogeOverlap σ φ.val.ofLp then ((Real.sqrt (scroogeOverlap σ φ.val.ofLp))⁻¹ : ℂ) *
        scroogeDistortVec σ φ.val.ofLp p
      else (if p = Classical.arbitrary d then 1 else 0) from funext fun φ ↦ by
    simp only [scroogeStateUnit_def, apply_ite (fun v : d → ℂ ↦ v p), scroogeState_apply]]
  exact Measurable.ite (measurableSet_lt measurable_const (continuous_scroogeOverlap σ).measurable)
    hsc measurable_const

/-- Almost-everywhere agreement of `scroogeStateUnit σ` and `scroogeState σ`. -/
theorem ae_eq_scroogeState_scroogeStateUnit [DecidableEq d] [Nonempty d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) : ∀ᵐ φ ∂uniformSphereMeasure (EuclideanSpace ℂ d),
      scroogeStateUnit σ φ = scroogeState σ φ.val.ofLp := by
  filter_upwards [ae_scroogeWeight_pos hσ] with φ hW
  rw [scroogeWeight_def] at hW
  have hov : 0 < scroogeOverlap σ φ.val.ofLp :=
    (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr Fintype.card_pos)).mp hW
  simp [scroogeStateUnit_def, hov]

/-- The `m`-th ensemble moment of `(scroogeSphereMeasure σ, scroogeStateUnit σ)` equals
`scroogeMoment σ m` for every `m : ℕ`. -/
theorem ensembleMoment_scroogeSphereMeasure [DecidableEq d] [Nonempty d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) (m : ℕ) :
    ensembleMoment (scroogeSphereMeasure σ) (scroogeStateUnit σ) m = scroogeMoment σ m := by
  ext I J
  rw [ensembleMoment_apply, integral_scroogeSphereMeasure hσ.posSemidef, scroogeMoment_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_scroogeState_scroogeStateUnit hσ] with φ hφ; simp [Complex.real_smul, hφ]

end ScroogeSphereMeasure

/-! ### 2. `thm:projens_approxScrooge` for exact Scrooge generators -/

/-- Projected-ensemble approximation theorem for an exact Scrooge generator
(`arXiv:2601.00266v3`, App. D `thm:projens_approxScrooge`, `main_v8.tex:1802-1839`, where v3
fixed the variance factor to `(k^{k+2} D_A^{k-1} / D_B)(1 + (4^k / k^2) D_A^2 D_B ‖σ‖₂²)` and
restored `Real.sqrt` on `(D ‖σ‖₂² - 1) / (D + 1)`). -/
theorem projens_approxScrooge_repaired {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB] {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ}
    (hk : 1 ≤ k) (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1) :
    ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        traceNorm (projectedMoment (scroogeStateUnit σ φ) k - generalizedScroogeMoment σ k)
        ∂scroogeSphereMeasure σ ≤
      2 * Real.sqrt (((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
          (Fintype.card dB : ℝ)) *
        (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
          (Fintype.card dB : ℝ) * hsNorm σ ^ 2)) +
        6 * (k : ℝ) * ∑ z : dB,
          (σ.partialTraceLeft z z).re * hsNorm (normalizedCondMixedBlock σ z) +
        Real.sqrt (((Fintype.card (dA × dB) : ℝ) * hsNorm σ ^ 2 - 1) /
          ((Fintype.card (dA × dB) : ℝ) + 1)) := by
  set M := generalizedScroogeMoment σ k
  have hint_eq : ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
      traceNorm (projectedMoment (scroogeStateUnit σ φ) k - M) ∂scroogeSphereMeasure σ =
      ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1, scroogeWeight σ φ.val.ofLp *
        traceNorm (projectedMoment (scroogeState σ φ.val.ofLp) k - M)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) := by
    rw [integral_scroogeSphereMeasure hσ.posSemidef]; refine integral_congr_ae ?_
    filter_upwards [ae_eq_scroogeState_scroogeStateUnit hσ] with φ hφ; simp [smul_eq_mul, hφ]
  have hcomp := (abs_sub_le_iff.mp (projens_approxScrooge2_repaired hσ k M)).1
  have hM := traceNorm_generalizedScroogeMoment_le_one hσ k
  have hs_nn : 0 ≤ Real.sqrt (((Fintype.card (dA × dB) : ℝ) * hsNorm σ ^ 2 - 1) /
      ((Fintype.card (dA × dB) : ℝ) + 1)) := Real.sqrt_nonneg _
  rw [hint_eq]; nlinarith [projens_approxScrooge_unnormalized_bound hσ hk hsmall]

/-! ### 3. Approximate Scrooge `2k`-design projected ensembles -/

section ApproxScrooge2kGenerator

private lemma nontrivial_prod' {dA dB : Type*} [Nonempty dA] [Nonempty dB] :
    Nontrivial (EuclideanSpace ℂ (dA × dB)) :=
  let ⟨a₀⟩ := ‹Nonempty dA›; let ⟨b₀⟩ := ‹Nonempty dB›
  ⟨⟨WithLp.toLp 2 fun _ ↦ 1, 0, fun h ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h) (a₀, b₀))⟩⟩

private lemma nonneg_of_relScrooge {d : Type*} [Fintype d] [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) {m : ℕ} {A : Matrix (Fin m → d) (Fin m → d) ℂ} {ε : ℝ}
    (h : IsRelativeOperatorApprox A (scroogeMoment σ m) ε) : 0 ≤ ε := by
  obtain ⟨h1, h2⟩ := (isRelativeOperatorApprox_iff_posSemidef ..).mp h
  have hsum : (((2 * ε : ℝ) : ℂ) • scroogeMoment σ m).PosSemidef := by
    convert h1.add h2 using 1; ext I J; simp [Matrix.add_apply, Matrix.sub_apply]; ring
  have htr := (Complex.nonneg_iff.mp hsum.trace_nonneg).1
  rw [Matrix.trace_smul, trace_scroogeMoment hσ m, smul_eq_mul, mul_one, Complex.ofReal_re] at htr
  linarith

private lemma isRelativeOperatorApprox_mono {m : Type*} {A B : Matrix m m ℂ} {ε₁ ε₂ : ℝ}
    (h : IsRelativeOperatorApprox A B ε₁) (hB : B.PosSemidef) (hε : ε₁ ≤ ε₂) :
    IsRelativeOperatorApprox A B ε₂ := by
  rw [isRelativeOperatorApprox_iff_posSemidef] at h ⊢
  have hsm := hB.smul (Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩ : (0 : ℂ) ≤ ((ε₂ - ε₁ : ℝ) : ℂ))
  exact ⟨(show A - ((1 - ε₂ : ℝ) : ℂ) • B = (A - ((1 - ε₁ : ℝ) : ℂ) • B) +
      ((ε₂ - ε₁ : ℝ) : ℂ) • B by ext; simp; ring) ▸ h.1.add hsm,
    (show ((1 + ε₂ : ℝ) : ℂ) • B - A = (((1 + ε₁ : ℝ) : ℂ) • B - A) +
      ((ε₂ - ε₁ : ℝ) : ℂ) • B by ext; simp; ring) ▸ h.2.add hsm⟩

private lemma two_mul_factorial_le' : ∀ k : ℕ, (2 * k).factorial ≤ 4 ^ k * k.factorial * k ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := two_mul_factorial_le' k
    have hstep : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring
    calc (2 * (k + 1)).factorial ≤ (4 * (k + 1) * (k + 1)) * (4 ^ k * k.factorial * k ^ k) :=
          hstep ▸ Nat.mul_le_mul (by nlinarith) ih
      _ ≤ (4 * (k + 1) * (k + 1)) * (4 ^ k * k.factorial * (k + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k))
      _ = 4 ^ (k + 1) * (k + 1).factorial * (k + 1) ^ (k + 1) := by
          rw [Nat.factorial_succ, pow_succ, pow_succ]; ring

private lemma norm_coord_le_one {d : Type*} [Fintype d] {ψ : d → ℂ} (h : ∑ p, ‖ψ p‖ ^ 2 = 1)
    (p : d) : ‖ψ p‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
  rw [one_pow, ← h]; exact Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖ψ q‖) (Finset.mem_univ p)

private lemma integrable_tensorPower_of_unit {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype d] {Ψ : Ω → d → ℂ} (hΨ_norm : ∀ ω, ∑ p, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : d, Measurable (fun ω ↦ Ψ ω p)) (m : ℕ) (I J : Fin m → d) :
    Integrable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ ω))) I J) μ := by
  have hm : Measurable (fun ω ↦ (tensorPower m (pureStateProjector (Ψ ω))) I J) := by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact Finset.measurable_prod _ fun r _ ↦
      (hΨ_meas (I r)).mul (continuous_star.measurable.comp (hΨ_meas (J r)))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [tensorPower_apply, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
  rw [pureStateProjector_apply, norm_mul, norm_star]
  simpa using mul_le_mul (norm_coord_le_one (hΨ_norm ω) (I r))
    (norm_coord_le_one (hΨ_norm ω) (J r)) (norm_nonneg _) zero_le_one

private lemma integrable_unnormScroogeGen_tensorPower {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (σ : Matrix (dA × dB) (dA × dB) ℂ) (m : ℕ)
    (I J : Fin m → dA × dB) : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      (tensorPower m (pureStateProjector (unnormScroogeGen σ φ.val.ofLp))) I J)
      (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) :=
  integrable_of_continuous_sphere <| by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact continuous_finsetProd _ fun r _ ↦ (continuous_unnormScroogeGen_coord σ (I r)).mul
      (continuous_star.comp (continuous_unnormScroogeGen_coord σ (J r)))

private lemma measurable_projOutcomeProb {Ω dA dB : Type*} [MeasurableSpace Ω] [Fintype dA]
    {Ψ : Ω → dA × dB → ℂ} (hΨ : ∀ p, Measurable (fun ω ↦ Ψ ω p)) (zB : dB) :
    Measurable (fun ω ↦ projOutcomeProb (Ψ ω) zB) := by
  simp_rw [projOutcomeProb_def]
  exact Finset.measurable_sum _ fun iA _ ↦ ((hΨ (iA, zB)).norm).pow_const 2

private lemma integrable_projOutcomeProb_pow_of_unit {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [Fintype dB] {Ψ : Ω → dA × dB → ℂ}
    (hΨ_norm : ∀ ω, ∑ p, ‖Ψ ω p‖ ^ 2 = 1) (hΨ_meas : ∀ p, Measurable (fun ω ↦ Ψ ω p))
    (l : ℕ) (zB : dB) : Integrable (fun ω ↦ projOutcomeProb (Ψ ω) zB ^ l) μ := by
  refine Integrable.of_bound
    ((measurable_projOutcomeProb hΨ_meas zB).pow_const l).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hp_le : projOutcomeProb (Ψ ω) zB ≤ 1 := by
    rw [← hΨ_norm ω, ← sum_projOutcomeProb]
    exact Finset.single_le_sum (fun b _ ↦ projOutcomeProb_nonneg (Ψ ω) b) (Finset.mem_univ zB)
  rw [Real.norm_of_nonneg (pow_nonneg (projOutcomeProb_nonneg (Ψ ω) zB) l)]
  exact pow_le_one₀ (projOutcomeProb_nonneg (Ψ ω) zB) hp_le

private lemma measurable_unnormalizedProjectedMoment_entry {Ω dA dB : Type*} [MeasurableSpace Ω]
    [Fintype dB] (q : dB → ℝ) {Ψ : Ω → dA × dB → ℂ}
    (hΨ_meas : ∀ p, Measurable (fun ω ↦ Ψ ω p)) (k : ℕ) (I J : Fin k → dA) :
    Measurable (fun ω ↦ unnormalizedProjectedMoment q (Ψ ω) k I J) := by
  simp_rw [unnormalizedProjectedMoment_apply, tensorPower_apply, condBlockProjector_apply]
  exact Finset.measurable_sum _ fun zB _ ↦ measurable_const.mul <| Finset.measurable_prod _
    fun r _ ↦ (hΨ_meas (I r, zB)).mul (continuous_star.measurable.comp (hΨ_meas (J r, zB)))

private lemma measurable_projectedMoment_entry_of_meas {Ω dA dB : Type*} [MeasurableSpace Ω]
    [Fintype dA] [Fintype dB] {Ψ : Ω → dA × dB → ℂ}
    (hΨ_meas : ∀ p, Measurable (fun ω ↦ Ψ ω p)) {k : ℕ} (I J : Fin k → dA) :
    Measurable (fun ω ↦ projectedMoment (Ψ ω) k I J) := by
  simp_rw [projectedMoment_apply, tensorPower_apply, condBlockProjector_apply]
  exact Finset.measurable_sum _ fun zB _ ↦
    ((Complex.continuous_ofReal.measurable.comp (measurable_projOutcomeProb hΨ_meas zB)).pow_const
      _).mul <| Finset.measurable_prod _ fun r _ ↦
      (hΨ_meas (I r, zB)).mul (continuous_star.measurable.comp (hΨ_meas (J r, zB)))

private lemma traceNorm_projectedMoment_le_one {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] {ψ : dA × dB → ℂ} (hnorm : ∑ p, ‖ψ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    traceNorm (projectedMoment ψ k) ≤ 1 := by
  rw [traceNorm_of_posSemidef (posSemidef_projectedMoment ψ k), projectedMoment_def,
    Matrix.trace_sum, Complex.re_sum]
  have hterm (zB : dB) : ((((projOutcomeProb ψ zB : ℂ) ^ (1 - (k : ℤ))) •
      tensorPower k (condBlockProjector ψ zB)).trace).re = projOutcomeProb ψ zB := by
    rw [Matrix.trace_smul, trace_tensorPower, trace_condBlockProjector, smul_eq_mul,
      ← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rcases eq_or_ne (projOutcomeProb ψ zB) 0 with h0 | hne
    · rw [h0, zero_pow (by omega), mul_zero]
    · rw [← zpow_natCast, ← zpow_add₀ hne, show 1 - (k : ℤ) + (k : ℤ) = 1 by omega, zpow_one]
  simp_rw [hterm]; rw [sum_projOutcomeProb, hnorm]

private lemma integrable_traceNorm_projected_sub_const {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Fintype dB]
    {Ψ : Ω → dA × dB → ℂ} {k : ℕ} (hk : 1 ≤ k) (hΨ_norm : ∀ ω, ∑ p, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p, Measurable (fun ω ↦ Ψ ω p)) (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) :
    Integrable (fun ω ↦ traceNorm (projectedMoment (Ψ ω) k - M)) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ traceNorm (projectedMoment (Ψ ω) k - M)) μ :=
    continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
      fun I J ↦ ((measurable_projectedMoment_entry_of_meas hΨ_meas I J).sub
        measurable_const).aestronglyMeasurable)
  refine Integrable.of_bound hm (1 + traceNorm M) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
  have htri := traceNorm_sub_le (projectedMoment (Ψ ω) k) 0 M
  simp only [sub_zero, zero_sub, traceNorm_neg] at htri
  linarith [traceNorm_projectedMoment_le_one (hΨ_norm ω) hk]

private lemma integrable_hsNorm_sq_proxy_sub {Ω dA dB : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Fintype dB] {k : ℕ} (q : dB → ℝ)
    (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) {Ψ : Ω → dA × dB → ℂ}
    (hΨ_norm : ∀ ω, ∑ p, ‖Ψ ω p‖ ^ 2 = 1) (hΨ_meas : ∀ p, Measurable (fun ω ↦ Ψ ω p)) :
    Integrable (fun ω ↦ hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ^ 2) μ ∧
      Integrable (fun ω ↦ hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M)) μ := by
  let F ω := unnormalizedProjectedMoment q (Ψ ω) k - M
  have hm : Measurable (fun ω ↦ hsNorm (F ω) ^ 2) := by
    simp_rw [hsNorm_sq_eq_sum]
    exact Finset.measurable_sum _ fun J _ ↦ Finset.measurable_sum _ fun I _ ↦
      (((measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J).sub
        measurable_const).norm).pow_const 2
  let B : ℝ := ∑ zB : dB, ‖(q zB : ℂ) ^ (1 - (k : ℤ))‖ + 1
  let C2 : ℝ := ∑ I : Fin k → dA, ∑ J : Fin k → dA, (B + ‖M J I‖) ^ 2
  have hle (ω) : hsNorm (F ω) ^ 2 ≤ C2 := by
    rw [hsNorm_sq_eq_sum]; refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun J _ ↦
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) 2
    rw [unnormalizedProjectedMoment_apply]; refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun zB _ ↦ ?_).trans (by dsimp [B]; linarith)
    rw [norm_mul, tensorPower_apply, norm_prod]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun r _ ↦ ?_)
    rw [condBlockProjector_apply, norm_mul, norm_star]
    simpa using mul_le_mul (norm_coord_le_one (hΨ_norm ω) (J r, zB))
      (norm_coord_le_one (hΨ_norm ω) (I r, zB)) (norm_nonneg _) zero_le_one
  have hsq : Integrable (fun ω ↦ hsNorm (F ω) ^ 2) μ :=
    Integrable.of_bound hm.aestronglyMeasurable C2 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
  have hlin : AEStronglyMeasurable (fun ω ↦ hsNorm (F ω)) μ :=
    (show (fun ω ↦ hsNorm (F ω)) = fun ω ↦ Real.sqrt (hsNorm (F ω) ^ 2) from
      funext fun _ ↦ (Real.sqrt_sq (hsNorm_nonneg _)).symm) ▸
      (Real.continuous_sqrt.measurable.comp hm).aestronglyMeasurable
  exact ⟨hsq, Integrable.mono' ((integrable_const (1 : ℝ)).add hsq) hlin
    (Filter.Eventually.of_forall fun ω ↦ by
      change |hsNorm (F ω)| ≤ 1 + hsNorm (F ω) ^ 2
      rw [abs_of_nonneg (hsNorm_nonneg _)]; nlinarith [sq_nonneg (hsNorm (F ω) - 1)])⟩

private lemma isRelativeOperatorApprox_unnormScroogeGen_of_le {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB] {Ψ : Ω → dA × dB → ℂ}
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix) {k l : ℕ} (hl : l ≤ 2 * k)
    {ε : ℝ} (hsmall : 20 * ((2 * k - 1 : ℕ) : ℝ) ^ 2 * hsNorm σ ≤ 1)
    (hΨ_norm : ∀ ω, ∑ p, ‖Ψ ω p‖ ^ 2 = 1) (hΨ_meas : ∀ p, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k)) (scroogeMoment σ (2 * k)) ε) :
    IsRelativeOperatorApprox (ensembleMoment μ Ψ l)
      (ensembleMoment (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)))
        (fun φ ↦ unnormScroogeGen σ φ.val.ofLp) l)
      (ε + 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ +
        ε * (3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ)) := by
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_prod'
  have : IsProbabilityMeasure (scroogeSphereMeasure σ) :=
    isProbabilityMeasure_scroogeSphereMeasure hσ
  have hε_nn : 0 ≤ ε := nonneg_of_relScrooge hσ h2k
  have hl_sc : IsRelativeOperatorApprox (ensembleMoment μ Ψ l) (scroogeMoment σ l) ε := by
    rw [← ensembleMoment_scroogeSphereMeasure hσ l]
    exact isRelativeOperatorApprox_ensembleMoment_of_le hl
      (fun φ ↦ norm_sq_scroogeStateUnit hσ.posSemidef φ) hΨ_norm
      (by rwa [ensembleMoment_scroogeSphereMeasure hσ (2 * k)])
      (integrable_tensorPower_of_unit (fun φ ↦ norm_sq_scroogeStateUnit hσ.posSemidef φ)
        (measurable_scroogeStateUnit σ) (2 * k))
      (integrable_tensorPower_of_unit hΨ_norm hΨ_meas (2 * k))
  let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
  have hε'_nn : 0 ≤ ε' := mul_nonneg (by positivity) (hsNorm_nonneg σ)
  have hl_un : IsRelativeOperatorApprox (scroogeMoment σ l) (unnormalizedScroogeMoment σ l) ε' := by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · have hzero : scroogeMoment σ 0 = unnormalizedScroogeMoment σ 0 := by
        ext I J; rw [scroogeMoment_apply, unnormalizedScroogeMoment_def, pow_zero, one_smul]
        have h1 : tensorPower 0 (sqrtDensity σ) = 1 := by
          ext a b; simp [tensorPower_apply, Subsingleton.elim a b, Matrix.one_apply]
        have hH : Matrix.haarStateMoment (dA × dB) 0 = 1 := by
          ext a b; simp [Matrix.haarStateMoment_apply, Subsingleton.elim a b, Matrix.one_apply,
            show ∀ x : Equiv.Perm (Fin 0), (fun r ↦ b (x r)) = b from fun _ ↦ Subsingleton.elim _ _]
        rw [h1, hH, Matrix.one_mul, Matrix.one_mul, Subsingleton.elim I J, Matrix.one_apply_eq]
        simp only [tensorPower_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
        rw [integral_scroogeWeight_eq_trace hσ.posSemidef, hσ.trace]
      exact hzero ▸ isRelativeOperatorApprox_self (posSemidef_unnormalizedScroogeMoment σ 0) hε'_nn
    · have hle : ((l - 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * k - 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 2
      have hsm_l : 20 * ((l - 1 : ℕ) : ℝ) ^ 2 * hsNorm σ ≤ 1 := by nlinarith [hsNorm_nonneg σ]
      have hle_err : 3 * (4 : ℝ) ^ l * ((l - 1 : ℕ) : ℝ) * hsNorm σ ≤ ε' :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hl) (by norm_num))
          (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _) (by positivity)) (hsNorm_nonneg σ)
      exact isRelativeOperatorApprox_mono
        (isRelativeOperatorApprox_scroogeMoment_unnormalized hσ hl_pos hsm_l)
        (posSemidef_unnormalizedScroogeMoment σ l) hle_err
  rw [ensembleMoment_unnormScroogeGen]
  exact hl_sc.trans hl_un (posSemidef_unnormalizedScroogeMoment σ l) hε_nn hε'_nn

private lemma symSubspaceDim_dA_bounds {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix)
    {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1) :
    (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) / (Fintype.card dA : ℝ) ^ k ≤
        1 + (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) ∧
      (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) ≤
        2 * (Fintype.card dA : ℝ) ^ k / (k.factorial : ℝ) := by
  have hb0 : ∃ z : dB, 0 < (σ.partialTraceLeft z z).re := by
    by_contra! hle
    have h0 : ∑ z : dB, (σ.partialTraceLeft z z).re ≤ 0 := Finset.sum_nonpos fun z _ ↦ hle z
    linarith [sum_partialTraceLeft_re hσ]
  obtain ⟨b₀, hb₀⟩ := hb0
  have hD : (0 : ℝ) < (Fintype.card dA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1d := one_le_card_mul_hsNorm_sq
    (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hb₀)
  have hkh : (k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₀) ≤ 1 / 4 := by
    nlinarith [hsmall b₀, hsNorm_nonneg (normalizedCondMixedBlock σ b₀)]
  have hkh_sq := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
    (hsNorm_nonneg _)) hkh 2).trans_eq (by norm_num : (1 / 4 : ℝ) ^ 2 = 1 / 16)
  have hk2 : (k : ℝ) ^ 2 ≤ (Fintype.card dA : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1d (sq_nonneg (k : ℝ))
    nlinarith [show (k : ℝ) ^ 2 * ((Fintype.card dA : ℝ) *
        hsNorm (normalizedCondMixedBlock σ b₀) ^ 2) =
      (Fintype.card dA : ℝ) * ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ b₀)) ^ 2 by ring]
  set x : ℝ := (Nat.choose k 2 : ℝ) / (Fintype.card dA : ℝ)
  have hch2 : 2 * (Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_le_sq_nat k
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / 2 := by rw [div_le_iff₀ hD]; linarith
  have hexp_1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hprod : Real.exp x * (1 - x) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hexp_1 (Real.exp_pos x).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hexp := factorial_mul_symSubspaceDim_div_pow_le_exp (D := Fintype.card dA) Fintype.card_pos k
  have h1 : (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
      (Fintype.card dA : ℝ) ^ k ≤ 1 + (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) := by
    have h2x : Real.exp x - 1 ≤ 2 * x := by nlinarith [Real.exp_pos x]
    have hchd : 2 * x ≤ (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) := by
      dsimp only [x]; rw [← mul_div_assoc, div_le_div_iff_of_pos_right hD]; exact hch2
    linarith
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm,
    div_le_iff₀ (pow_pos hD k)] at *
  have : (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) ≤ 1 := (div_le_one hD).mpr hk2
  nlinarith [pow_pos hD k]

private lemma traceNorm_proxyMean_sub_generalized_le {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix)
    {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1) :
    traceNorm (unnormScroogeProxyMean σ k - generalizedScroogeMoment σ k) ≤
      (5 / 2 : ℝ) * (k : ℝ) * ∑ z : dB,
        (σ.partialTraceLeft z z).re * hsNorm (normalizedCondMixedBlock σ z) := by
  let q z := (σ.partialTraceLeft z z).re
  let M := unnormScroogeProxyMean σ k; let S := generalizedScroogeMoment σ k
  let Stilde : Matrix (Fin k → dA) (Fin k → dA) ℂ :=
    ∑ z : dB, σ.partialTraceLeft z z • unnormalizedScroogeMoment (normalizedCondMixedBlock σ z) k
  have hsum_q : ∑ z : dB, q z = 1 := sum_partialTraceLeft_re hσ
  have hq_nn (z : dB) : 0 ≤ q z := (partialTraceLeft_diag_nonneg hσ.posSemidef z).1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hStS : traceNorm (Stilde - S) ≤
      2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) := by
    rw [show Stilde - S = ∑ z : dB, (q z : ℂ) • (unnormalizedScroogeMoment
        (normalizedCondMixedBlock σ z) k - scroogeMoment (normalizedCondMixedBlock σ z) k) by
      simp only [Stilde, S, generalizedScroogeMoment_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [show σ.partialTraceLeft z z = (q z : ℂ) from
        Complex.ext rfl (partialTraceLeft_diag_nonneg hσ.posSemidef z).2, smul_sub],
      Finset.mul_sum]
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
    rcases eq_or_lt_of_le (hq_nn z) with hz0 | hzpos
    · rw [← hz0, Complex.ofReal_zero, zero_smul, traceNorm_zero, zero_mul, mul_zero]
    · rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hzpos.le, traceNorm_sub_comm]
      nlinarith [hzpos, traceNorm_scroogeMoment_sub_unnormalized_le
        (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hzpos) (hsmall z)]
  have hSt_tn : traceNorm Stilde ≤ 2 := by
    have hsum_sm : 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) ≤ 1 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (g := fun z ↦ q z) fun z _ ↦ ?_).trans_eq hsum_q
      nlinarith [hk1, hq_nn z, hsmall z, hsNorm_nonneg (normalizedCondMixedBlock σ z)]
    have := traceNorm_add_le (Stilde - S) S
    rw [sub_add_cancel, traceNorm_generalizedScroogeMoment hσ k] at this; linarith
  let c : ℝ := (Fintype.card dB : ℝ) ^ k * (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
    (Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)
  have hM_c : M - Stilde = ((c - 1 : ℝ) : ℂ) • Stilde := by
    change unnormScroogeProxyMean σ k - Stilde = _
    rw [unnormScroogeProxyMean_eq hσ.posSemidef k, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul]; congr 2; simp [c]
  have hden : (0 : ℝ) < (k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (Nat.cast_pos.mpr (Matrix.symSubspaceDim_pos Fintype.card_pos k))
  have hc_ge : 1 ≤ c := by
    rw [show c = ((Fintype.card dB : ℝ) ^ k *
        (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)) /
        (k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) by
      dsimp only [c]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)], one_le_div hden]
    exact_mod_cast show k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k ≤
        Fintype.card dB ^ k * (k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k) by
      rw [Matrix.factorial_mul_symSubspaceDim, Matrix.factorial_mul_symSubspaceDim,
        Fintype.card_prod, show Fintype.card dB ^ k = ∏ _j ∈ Finset.range k, Fintype.card dB by
          simp, ← Finset.prod_mul_distrib]
      have : 1 ≤ Fintype.card dB := Fintype.card_pos; gcongr with j _; nlinarith
  have hD : (0 : ℝ) < (Fintype.card dA : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sub : c - 1 ≤ (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) := by
    have hfac : ((Fintype.card (dA × dB) : ℝ) ^ k) /
        (k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ) ≤ 1 := by
      rw [div_le_one hden]
      exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim (Fintype.card (dA × dB)) k
    have hc_prod : c = (((Fintype.card (dA × dB) : ℝ) ^ k) /
        (k.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) k : ℝ)) *
        ((k.factorial * Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) /
          (Fintype.card dA : ℝ) ^ k) := by
      dsimp only [c]; rw [Fintype.card_prod, Nat.cast_mul, mul_pow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), pow_ne_zero k hD.ne']
    have := hc_prod ▸ mul_le_of_le_one_left (by positivity) hfac
    linarith [(symSubspaceDim_dA_bounds hσ hk hsmall).1]
  have hk2_le : (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) ≤
      (1 / 4 : ℝ) * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) := by
    have hz_pt (z : dB) (hzpos : 0 < q z) : (k : ℝ) ^ 2 / (Fintype.card dA : ℝ) ≤
        (1 / 4 : ℝ) * (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z) := by
      rw [div_le_iff₀ hD]
      have h1d := one_le_card_mul_hsNorm_sq
        (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hzpos)
      have hk_hs : (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z) ≤ 1 / 4 := by
        nlinarith [hsmall z, hsNorm_nonneg (normalizedCondMixedBlock σ z)]
      have hsq_z : (k : ℝ) ^ 2 ≤ (Fintype.card dA : ℝ) *
          ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1d (sq_nonneg (k : ℝ))
        linarith [show (k : ℝ) ^ 2 * ((Fintype.card dA : ℝ) *
            hsNorm (normalizedCondMixedBlock σ z) ^ 2) =
          (Fintype.card dA : ℝ) * ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ^ 2 by ring]
      have hmul_z : ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ^ 2 ≤
          (1 / 4 : ℝ) * (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z) := by
        nlinarith [hk_hs, mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
          (hsNorm_nonneg (normalizedCondMixedBlock σ z))]
      exact hsq_z.trans (by nlinarith [hD])
    calc (k : ℝ) ^ 2 / (Fintype.card dA : ℝ)
        = ∑ z : dB, q z * ((k : ℝ) ^ 2 / (Fintype.card dA : ℝ)) := by
          rw [← Finset.sum_mul, hsum_q, one_mul]
      _ ≤ ∑ z : dB, q z * ((1 / 4 : ℝ) * (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) :=
          Finset.sum_le_sum fun z _ ↦ by
            rcases eq_or_lt_of_le (hq_nn z) with hz0 | hzpos
            · simp [← hz0]
            · exact mul_le_mul_of_nonneg_left (hz_pt z hzpos) hzpos.le
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hMSt : traceNorm (M - Stilde) ≤
      (1 / 2 : ℝ) * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) := by
    rw [hM_c, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [traceNorm_nonneg Stilde, Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) ↦
      mul_nonneg (hq_nn z) (hsNorm_nonneg (normalizedCondMixedBlock σ z))]
  linarith [traceNorm_sub_le M Stilde S]

section Bipartite2k
variable {Ω dA dB : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype dA] [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
  {Ψ : Ω → dA × dB → ℂ} {σ : Matrix (dA × dB) (dA × dB) ℂ}

private lemma projens_2ktok_ym_sq_le {k : ℕ} {ε'' : ℝ} (hk : 1 ≤ k) (hε'' : 0 ≤ ε'')
    (hσ : σ.IsDensityMatrix)
    (hsmall_cond : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1)
    (hΨ_norm : ∀ ω, ∑ p, ‖Ψ ω p‖ ^ 2 = 1) (hΨ_meas : ∀ p, Measurable (fun ω ↦ Ψ ω p))
    (hrel : ∀ l ≤ 2 * k, IsRelativeOperatorApprox (ensembleMoment μ Ψ l)
      (ensembleMoment (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)))
        (fun φ ↦ unnormScroogeGen σ φ.val.ofLp) l) ε'') :
    (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) * ∫ ω,
        hsNorm (unnormalizedProjectedMoment (fun z ↦ (σ.partialTraceLeft z z).re)
          (Ψ ω) k - unnormScroogeProxyMean σ k) ^ 2 ∂μ ≤
      2 * ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
          (Fintype.card dB : ℝ)) *
        (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
          (Fintype.card dB : ℝ) * hsNorm σ ^ 2) +
        8 * (k.factorial : ℝ) * ((Fintype.card dA : ℝ) ^ (k - 1) / (Fintype.card dB : ℝ)) *
          ((Fintype.card (dA × dB) : ℝ) * ε'') := by
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_prod'
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  let Ψ₁ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 → dA × dB → ℂ :=
    fun φ ↦ unnormScroogeGen σ φ.val.ofLp
  let q z := (σ.partialTraceLeft z z).re; let M := unnormScroogeProxyMean σ k
  have hq_nn (z : dB) : 0 ≤ q z := (partialTraceLeft_diag_nonneg hσ.posSemidef z).1
  set DA : ℝ := (Fintype.card dA : ℝ); set DB : ℝ := (Fintype.card dB : ℝ)
  set D : ℝ := (Fintype.card (dA × dB) : ℝ)
  set DAk : ℝ := (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)
  have hDA_pos : 0 < DA := Nat.cast_pos.mpr Fintype.card_pos
  have hDB_pos : 0 < DB := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff := (abs_sub_le_iff.mp (projens_relerrorgens_bound (q := q) (M := M)
    hq_nn (posSemidef_unnormScroogeProxyMean hσ.posSemidef k)
    (hrel k (by omega)) (hrel (2 * k) le_rfl)
    (integrable_unnormScroogeGen_tensorPower σ k) (integrable_tensorPower_of_unit hΨ_norm hΨ_meas k)
    (integrable_unnormScroogeGen_tensorPower σ (2 * k))
    (integrable_tensorPower_of_unit hΨ_norm hΨ_meas (2 * k)))).2
  have hvar :=
    integral_hsNorm_unnormalizedProjectedMoment_sub_proxyMean_sq_le_hsNorm hσ.posSemidef k
  have htr_le := integral_unnormScrooge_trace_proxy_mul_mean_le_factorial_sq hσ k
  have hsum_le := integral_unnormScrooge_sq_sum_weighted_prob_pow_le hσ k hsmall_cond
  have hsum_le2 : 1 + 4 * (k : ℝ) ^ 2 * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) ^ 2 ≤
      2 * (k.factorial : ℝ) ^ 2 := by
    have hsum_b : ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σ z) ^ 2 ≤
        1 / (4 * (k : ℝ) ^ 2) := by
      refine (Finset.sum_le_sum fun z _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, sum_partialTraceLeft_re hσ, one_mul])
      rcases eq_or_lt_of_le (hq_nn z) with hz0 | hzpos
      · have hz0' : (σ.partialTraceLeft z z).re = 0 := hz0.symm
        rw [show q z = 0 from hz0', hz0', zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hzpos.le
        have hhz : hsNorm (normalizedCondMixedBlock σ z) ≤ 1 / (4 * (k : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith [hsmall_cond z]
        nlinarith [hsNorm_le_one_of_isDensityMatrix
          (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hzpos),
          hsNorm_nonneg (normalizedCondMixedBlock σ z)]
    have : 4 * (k : ℝ) ^ 2 * (1 / (4 * (k : ℝ) ^ 2)) = 1 := by field_simp
    have hkfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
    nlinarith [mul_le_mul_of_nonneg_left hsum_b (by positivity : 0 ≤ 4 * (k : ℝ) ^ 2)]
  have hDAk_le : DAk ≤ 2 * DA ^ k / (k.factorial : ℝ) :=
    (symSubspaceDim_dA_bounds hσ hk hsmall_cond).2
  have hvar2 : ∫ φ, hsNorm (unnormalizedProjectedMoment q (Ψ₁ φ) k - M) ^ 2 ∂μS ≤
      (4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ k * DA * hsNorm σ ^ 2 :=
    hvar.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (Nat.sub_le _ _).trans (two_mul_factorial_le' k)) hDA_pos.le) (sq_nonneg _)
  have hprod_var : DAk * ∫ φ, hsNorm (unnormalizedProjectedMoment q (Ψ₁ φ) k - M) ^ 2 ∂μS ≤
      2 * ((k : ℝ) ^ (k + 2) * DA ^ (k - 1) / DB) *
        (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * DA ^ 2 * DB * hsNorm σ ^ 2) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hDA_pow : DA ^ (k + 1) = DA ^ (k - 1) * DA ^ 2 :=
      (congrArg (fun n : ℕ ↦ DA ^ n) (by omega : k + 1 = k - 1 + 2)).trans
        (pow_add DA (k - 1) 2)
    have hmul1 := mul_le_mul hDAk_le hvar2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    have hLHS : (2 * DA ^ k / (k.factorial : ℝ)) *
        ((4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ k * DA * hsNorm σ ^ 2) =
        2 * ((4 : ℝ) ^ k * (k : ℝ) ^ k * DA ^ (k + 1) * hsNorm σ ^ 2) := by
      rw [pow_succ DA k]
      calc (2 * DA ^ k / (k.factorial : ℝ)) *
            ((4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ k * DA * hsNorm σ ^ 2)
          = ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)) *
              (2 * ((4 : ℝ) ^ k * (k : ℝ) ^ k * (DA ^ k * DA) * hsNorm σ ^ 2)) := by
            rw [div_eq_mul_inv]; ring
        _ = _ := by rw [inv_mul_cancel₀ hkfac_ne, one_mul]
    have hRHS : ((k : ℝ) ^ (k + 2) * DA ^ (k - 1) / DB) *
        (((4 : ℝ) ^ k / (k : ℝ) ^ 2) * DA ^ 2 * DB * hsNorm σ ^ 2) =
        (4 : ℝ) ^ k * (k : ℝ) ^ k * DA ^ (k + 1) * hsNorm σ ^ 2 := by
      rw [pow_add (k : ℝ) k 2, hDA_pow]
      calc (((k : ℝ) ^ k * (k : ℝ) ^ 2) * DA ^ (k - 1) / DB) *
            (((4 : ℝ) ^ k / (k : ℝ) ^ 2) * DA ^ 2 * DB * hsNorm σ ^ 2)
          = (DB⁻¹ * DB) * (((k : ℝ) ^ 2)⁻¹ * (k : ℝ) ^ 2) *
              ((4 : ℝ) ^ k * (k : ℝ) ^ k * (DA ^ (k - 1) * DA ^ 2) * hsNorm σ ^ 2) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = _ := by
            rw [inv_mul_cancel₀ hDB_pos.ne', inv_mul_cancel₀ (pow_ne_zero 2 hk_ne),
              one_mul, one_mul]
    have hdist : 2 * ((k : ℝ) ^ (k + 2) * DA ^ (k - 1) / DB) *
        (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * DA ^ 2 * DB * hsNorm σ ^ 2) =
        2 * ((k : ℝ) ^ (k + 2) * DA ^ (k - 1) / DB) +
        2 * ((4 : ℝ) ^ k * (k : ℝ) ^ k * DA ^ (k + 1) * hsNorm σ ^ 2) := by
      rw [mul_add, mul_one]; congr 1; rw [mul_assoc, hRHS]
    rw [hLHS] at hmul1
    rw [hdist]
    linarith [hmul1, show (0 : ℝ) ≤ 2 * ((k : ℝ) ^ (k + 2) * DA ^ (k - 1) / DB) by positivity]
  have hsum_eps :
      2 * ∫ φ, (unnormalizedProjectedMoment q (Ψ₁ φ) k * M).trace.re ∂μS +
        ∫ φ, (∑ z, q z ^ (1 - (k : ℤ)) * projOutcomeProb (Ψ₁ φ) z ^ k) ^ 2 ∂μS ≤
      4 * (k.factorial : ℝ) ^ 2 := by
    dsimp only [q, M, Ψ₁, μS]
    linarith
  have hprod_eps : DAk * (ε'' * (2 * ∫ φ, (unnormalizedProjectedMoment q (Ψ₁ φ) k * M).trace.re ∂μS
      + ∫ φ, (∑ z, q z ^ (1 - (k : ℤ)) * projOutcomeProb (Ψ₁ φ) z ^ k) ^ 2 ∂μS)) ≤
      8 * (k.factorial : ℝ) * (DA ^ (k - 1) / DB) * (D * ε'') := by
    have h1 := mul_le_mul_of_nonneg_left hsum_eps hε''
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ DAk)
    have h3 := mul_le_mul_of_nonneg_right hDAk_le
      (mul_nonneg hε'' (by positivity : 0 ≤ 4 * (k.factorial : ℝ) ^ 2))
    refine (h2.trans h3).trans_eq ?_
    have hD_eq : D = DA * DB := by simp only [D, DA, DB, Fintype.card_prod, Nat.cast_mul]
    have hDA_k : DA ^ (k - 1) * DA = DA ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_add, pow_one]
    rw [hD_eq]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), hDB_pos.ne']
    rw [← hDA_k]; ring
  have hcomb := mul_le_mul_of_nonneg_left (by linarith :
      ∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ^ 2 ∂μ ≤
        (∫ φ, hsNorm (unnormalizedProjectedMoment q (Ψ₁ φ) k - M) ^ 2 ∂μS) +
        ε'' * (2 * ∫ φ, (unnormalizedProjectedMoment q (Ψ₁ φ) k * M).trace.re ∂μS +
          ∫ φ, (∑ z, q z ^ (1 - (k : ℤ)) * projOutcomeProb (Ψ₁ φ) z ^ k) ^ 2 ∂μS))
    (by positivity : 0 ≤ DAk)
  rw [mul_add] at hcomb; linarith

private lemma projens_2ktok_py_z_le {k : ℕ} {ε'' : ℝ} (hk : 1 ≤ k) (hε'' : 0 ≤ ε'')
    (hσ : σ.IsDensityMatrix)
    (hsmall_cond : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1)
    (hΨ_norm : ∀ ω, ∑ p, ‖Ψ ω p‖ ^ 2 = 1) (hΨ_meas : ∀ p, Measurable (fun ω ↦ Ψ ω p))
    (hrel : ∀ l ≤ 2 * k, IsRelativeOperatorApprox (ensembleMoment μ Ψ l)
      (ensembleMoment (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)))
        (fun φ ↦ unnormScroogeGen σ φ.val.ofLp) l) ε'')
    (z : dB) (hqz : 0 < (σ.partialTraceLeft z z).re) :
    Real.sqrt (∫ ω, projOutcomeProb (Ψ ω) z ^ 2 ∂μ) *
      Real.sqrt (1 - 2 / (σ.partialTraceLeft z z).re ^ (k - 1) *
          (∫ ω, projOutcomeProb (Ψ ω) z ^ (k - 1) ∂μ) +
        1 / (σ.partialTraceLeft z z).re ^ (2 * k - 2) *
          (∫ ω, projOutcomeProb (Ψ ω) z ^ (2 * k - 2) ∂μ)) ≤
      (5 / 2 : ℝ) * (σ.partialTraceLeft z z).re * Real.sqrt
        ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) := by
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_prod'
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  let Ψ₁ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 → dA × dB → ℂ :=
    fun φ ↦ unnormScroogeGen σ φ.val.ofLp
  let f (m : ℕ) := ∫ ω, projOutcomeProb (Ψ ω) z ^ m ∂μ
  let g (m : ℕ) := ∫ φ, projOutcomeProb (Ψ₁ φ) z ^ m ∂μS
  set qz : ℝ := (σ.partialTraceLeft z z).re; set h : ℝ := hsNorm (normalizedCondMixedBlock σ z)
  have hh_nn : 0 ≤ h := hsNorm_nonneg _
  have hh_le : h ≤ 1 / 4 := by
    have hk1_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 k hk
    nlinarith [hsmall_cond z]
  have hmom_rel {l : ℕ} (hl : l ≤ 2 * k) := isRelativeOperatorApprox_projOutcomeProb_pow (hrel l hl)
    (fun I ↦ integrable_unnormScroogeGen_tensorPower σ l I I)
    (fun I ↦ integrable_tensorPower_of_unit hΨ_norm hΨ_meas l I I) z
  have hch_lt {l : ℕ} (hl : l ≤ 2 * k) : (Nat.choose l 2 : ℝ) * h < 1 := by
    have h2l : (2 * Nat.choose l 2 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      exact_mod_cast (two_mul_choose_two_le_sq_nat l).trans
        ((Nat.pow_le_pow_left hl 2).trans_eq (by ring))
    linarith [mul_le_mul_of_nonneg_right h2l hh_nn, hsmall_cond z]
  have hsqrt1 : Real.sqrt (f 2) ≤ qz * Real.sqrt ((1 + ε'') * (13 / 12 : ℝ)) := by
    have h1 := (hmom_rel (by omega : 2 ≤ 2 * k)).2
    have h2 := integral_unnormScrooge_projOutcomeProb_pow_le hσ.posSemidef hqz 2 (hch_lt (by omega))
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at h2
    have hdiv : h ^ 2 / (1 - h) ≤ 1 / 12 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2' : g 2 ≤ (13 / 12 : ℝ) * qz ^ 2 := by have : 0 ≤ qz ^ 2 := sq_nonneg _; nlinarith
    have hp2 : f 2 ≤ (1 + ε'') * (13 / 12 : ℝ) * qz ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2' (by linarith : 0 ≤ 1 + ε'')]
    exact (Real.sqrt_le_sqrt hp2).trans_eq
      (by rw [mul_comm _ (qz ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqz.le])
  set p : ℕ := k - 1
  have hp_le_k : (p : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le k 1)) 2
  have h4p2_le : 4 * (p : ℝ) ^ 2 * h ^ 2 ≤ 1 / 4 := by
    have hkh : (k : ℝ) * h ≤ 1 / 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [hsmall_cond z]
    have hp_h : (p : ℝ) * h ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) hh_nn).trans hkh
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hh_nn]
  have hp2p_ub : 1 / qz ^ (2 * k - 2) * f (2 * k - 2) ≤
      1 + (5 / 4 : ℝ) * ε'' + 4 * (p : ℝ) ^ 2 * h ^ 2 := by
    rw [show 2 * k - 2 = 2 * p by omega]
    set c2p : ℝ := (Nat.choose (2 * p) 2 : ℝ)
    have h1 := (hmom_rel (by omega : 2 * p ≤ 2 * k)).2
    have h2 := integral_unnormScrooge_projOutcomeProb_pow_le hσ.posSemidef hqz (2 * p)
      (hch_lt (by omega))
    have hch2p : 2 * c2p ≤ 4 * (p : ℝ) ^ 2 := by
      dsimp only [c2p]; have h' : (2 * Nat.choose (2 * p) 2 : ℝ) ≤ ((2 * p : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast two_mul_choose_two_le_sq_nat (2 * p)
      linarith [show ((2 * p : ℕ) : ℝ) ^ 2 = 4 * (p : ℝ) ^ 2 by push_cast; ring]
    have hc2p_h : c2p * h ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hch2p hh_nn
      have := mul_le_mul_of_nonneg_right hp_le_k hh_nn; linarith [hsmall_cond z]
    have hdiv : c2p * h ^ 2 / (1 - c2p * h) ≤ 4 * (p : ℝ) ^ 2 * h ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hsub1 : c2p * h ^ 2 ≤ (2 * c2p * h ^ 2) * (1 - c2p * h) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (2 * p) 2)) (sq_nonneg h)]
      exact hsub1.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h]) (by linarith))
    have hq_pos : 0 < qz ^ (2 * p) := pow_pos hqz (2 * p)
    have h2' : g (2 * p) ≤ qz ^ (2 * p) * (1 + 4 * (p : ℝ) ^ 2 * h ^ 2) := by
      have : 0 ≤ qz ^ (2 * p) := hq_pos.le; nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left h2' (by linarith))) (inv_nonneg.mpr hq_pos.le)
    rw [mul_left_comm (qz ^ (2 * p))⁻¹ (1 + ε''), inv_mul_cancel_left₀ hq_pos.ne'] at hmul
    rw [one_div]; nlinarith
  have hpk1_lb : 2 - 2 * ε'' - (p : ℝ) ^ 2 * h ^ 2 ≤ 2 / qz ^ (k - 1) * f (k - 1) := by
    rw [show k - 1 = p from rfl]
    rcases le_or_gt ε'' 1 with hε1 | hε1
    · have h1 := (hmom_rel (by omega : p ≤ 2 * k)).1
      have h2 := integral_unnormScrooge_projOutcomeProb_pow_ge hσ.posSemidef hqz p
      have hrat := pow_div_factorial_mul_symSubspaceDim_ge (Fintype.card_pos (α := dA × dB)) p
      have h1d := one_le_card_mul_hsNorm_sq
        (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hqz)
      have hD_ge : (Fintype.card dA : ℝ) ≤ (Fintype.card (dA × dB) : ℝ) := by
        rw [Fintype.card_prod, Nat.cast_mul]
        nlinarith [show (1 : ℝ) ≤ (Fintype.card dB : ℝ) from by
          exact_mod_cast Fintype.card_pos (α := dB)]
      have hinvD : 1 / (Fintype.card (dA × dB) : ℝ) ≤ h ^ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]; nlinarith
      have hchp : (Nat.choose p 2 : ℝ) / (Fintype.card (dA × dB) : ℝ) ≤
          (1 / 2 : ℝ) * (p : ℝ) ^ 2 * h ^ 2 := by
        have hch2 : 2 * (Nat.choose p 2 : ℝ) ≤ (p : ℝ) ^ 2 := by
          exact_mod_cast two_mul_choose_two_le_sq_nat p
        have h1' : (Nat.choose p 2 : ℝ) / (Fintype.card (dA × dB) : ℝ) ≤
            (Nat.choose p 2 : ℝ) * h ^ 2 := by
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinvD (Nat.cast_nonneg _)
        nlinarith [sq_nonneg h]
      have hbrac : 1 - (1 / 2 : ℝ) * (p : ℝ) ^ 2 * h ^ 2 ≤
          ((Fintype.card (dA × dB) : ℝ) ^ p /
              (p.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) p : ℝ)) *
            (1 + (Nat.choose p 2 : ℝ) * h ^ 2) := by
        have h12 : 1 ≤ 1 + (Nat.choose p 2 : ℝ) * h ^ 2 := le_add_of_nonneg_right (by positivity)
        have : 1 - (1 / 2 : ℝ) * (p : ℝ) ^ 2 * h ^ 2 ≤ (Fintype.card (dA × dB) : ℝ) ^ p /
            (p.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) p : ℝ) := by linarith
        nlinarith
      have hq_pos : 0 < qz ^ p := pow_pos hqz p
      have hge1 : qz ^ p * (1 - (1 / 2 : ℝ) * (p : ℝ) ^ 2 * h ^ 2) ≤ g p := by
        have hmul_q := mul_le_mul_of_nonneg_left hbrac hq_pos.le
        linarith [show qz ^ p * (((Fintype.card (dA × dB) : ℝ) ^ p /
            (p.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) p : ℝ)) *
            (1 + (Nat.choose p 2 : ℝ) * h ^ 2)) =
          ((Fintype.card (dA × dB) : ℝ) ^ p /
            (p.factorial * Matrix.symSubspaceDim (Fintype.card (dA × dB)) p : ℝ)) *
            qz ^ p * (1 + (Nat.choose p 2 : ℝ) * h ^ 2) by ring]
      have hge3 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hge1 (by linarith)).trans h1) (inv_nonneg.mpr hq_pos.le)
      rw [mul_left_comm (qz ^ p)⁻¹ (1 - ε''), inv_mul_cancel_left₀ hq_pos.ne'] at hge3
      have htriple : 0 ≤ ε'' * ((p : ℝ) ^ 2 * h ^ 2) :=
        mul_nonneg hε'' (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [div_eq_mul_inv, mul_assoc]
      linarith [hge3, htriple, show (1 - ε'') * (1 - (1 / 2 : ℝ) * (p : ℝ) ^ 2 * h ^ 2) =
        1 - ε'' - (1 / 2 : ℝ) * (p : ℝ) ^ 2 * h ^ 2 +
          (1 / 2 : ℝ) * (ε'' * ((p : ℝ) ^ 2 * h ^ 2)) by ring]
    · have hnn : 0 ≤ 2 / qz ^ p * f p := mul_nonneg (div_nonneg zero_le_two (pow_pos hqz p).le)
        (integral_nonneg fun ω ↦ pow_nonneg (projOutcomeProb_nonneg (Ψ ω) z) p)
      have : 0 ≤ (p : ℝ) ^ 2 * h ^ 2 := by positivity
      linarith
  have hrad : 1 - 2 / qz ^ (k - 1) * f (k - 1) + 1 / qz ^ (2 * k - 2) * f (2 * k - 2) ≤
      5 * (ε'' + (k : ℝ) ^ 2 * h ^ 2) := by
    have : (p : ℝ) ^ 2 * h ^ 2 ≤ (k : ℝ) ^ 2 * h ^ 2 :=
      mul_le_mul_of_nonneg_right hp_le_k (sq_nonneg h)
    linarith
  calc Real.sqrt (f 2) *
        Real.sqrt (1 - 2 / qz ^ (k - 1) * f (k - 1) + 1 / qz ^ (2 * k - 2) * f (2 * k - 2))
      ≤ (qz * Real.sqrt ((1 + ε'') * (13 / 12 : ℝ))) *
          Real.sqrt (5 * (ε'' + (k : ℝ) ^ 2 * h ^ 2)) :=
        mul_le_mul hsqrt1 (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by positivity)
    _ = qz * Real.sqrt ((65 / 12 : ℝ) * ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * h ^ 2))) := by
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]; congr 2; ring
    _ ≤ qz * Real.sqrt ((25 / 4 : ℝ) * ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * h ^ 2))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by norm_num)
          (by positivity))) hqz.le
    _ = (5 / 2 : ℝ) * qz * Real.sqrt ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * h ^ 2)) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt (25 / 4 : ℝ) = 5 / 2 by
          rw [show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring

/-- Projected-ensemble approximation theorem for an approximate Scrooge `2k`-design generator
(`arXiv:2601.00266v3`, App. D `thm:2ktok_scrooge_app`, `eq:gen_scrooge_proj_errorbound`,
`main_v8.tex:1841-1944`, where v3 fixed the earlier `D_B` omission and `√(D/k)` typo to
`(k^{k+2} D_A^{k-1} / D_B)(1 + (4^k / k^2) D_A^2 D_B ‖σ‖₂² + ...)`). -/
theorem projens_2ktok_scrooge_repaired {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hσ : σ.IsDensityMatrix)
    (hsmall_cond : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1)
    (hsmall_2k : 20 * ((2 * k - 1 : ℕ) : ℝ) ^ 2 * hsNorm σ ≤ 1)
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k)) (scroogeMoment σ (2 * k)) ε) :
    let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
    let ε'' : ℝ := ε + ε' + ε * ε'
    ∫ ω, traceNorm (projectedMoment (Ψ ω) k - generalizedScroogeMoment σ k) ∂μ ≤
      Real.sqrt (2 * ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
            (Fintype.card dB : ℝ)) *
          (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
            (Fintype.card dB : ℝ) * hsNorm σ ^ 2) +
        8 * (k.factorial : ℝ) * ((Fintype.card dA : ℝ) ^ (k - 1) / (Fintype.card dB : ℝ)) *
          ((Fintype.card (dA × dB) : ℝ) * ε'')) +
      5 * ∑ z : dB, (σ.partialTraceLeft z z).re * Real.sqrt
        ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) := by
  let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
  let ε'' : ℝ := ε + ε' + ε * ε'
  have hε_nn : 0 ≤ ε := nonneg_of_relScrooge hσ h2k
  have hε''_nn : 0 ≤ ε'' := mul_nonneg (by positivity) (hsNorm_nonneg σ) |> fun h ↦
    add_nonneg (add_nonneg hε_nn h) (mul_nonneg hε_nn h)
  let q z := (σ.partialTraceLeft z z).re
  have hq_nn (z : dB) : 0 ≤ q z := (partialTraceLeft_diag_nonneg hσ.posSemidef z).1
  let M := unnormScroogeProxyMean σ k; let S := generalizedScroogeMoment σ k
  let P ω := projectedMoment (Ψ ω) k; let Y ω := unnormalizedProjectedMoment q (Ψ ω) k
  set DAk : ℝ := (Matrix.symSubspaceDim (Fintype.card dA) k : ℝ)
  have hrel (l : ℕ) (hl : l ≤ 2 * k) : IsRelativeOperatorApprox (ensembleMoment μ Ψ l)
      (ensembleMoment (uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)))
        (fun φ ↦ unnormScroogeGen σ φ.val.ofLp) l) ε'' :=
    isRelativeOperatorApprox_unnormScroogeGen_of_le hσ hl hsmall_2k hΨ_norm hΨ_meas h2k
  have hint_hs := integrable_hsNorm_sq_proxy_sub (μ := μ) q M hΨ_norm hΨ_meas
  have hint_tr_P := integrable_traceNorm_projected_sub_const (μ := μ) hk hΨ_norm hΨ_meas S
  have hint_tr_PM := integrable_traceNorm_projected_sub_const (μ := μ) hk hΨ_norm hΨ_meas M
  have hsym_YM (ω : Ω) : Matrix.symSubspaceProj dA k * (Y ω - M) = Y ω - M := by
    rw [Matrix.mul_sub, symSubspaceProj_mul_unnormalizedProjectedMoment,
      symSubspaceProj_mul_unnormScroogeProxyMean]
  have hint_YM : Integrable (fun ω ↦ traceNorm (Y ω - M)) μ :=
    Integrable.mono' (hint_hs.2.const_mul (Real.sqrt DAk))
      (continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
        fun I J ↦ ((measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J).sub
          measurable_const).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
        exact traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (hsym_YM ω))
  have hint_PY : Integrable (fun ω ↦ traceNorm (P ω - Y ω)) μ :=
    Integrable.mono' (hint_tr_PM.add hint_YM)
      (continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
        fun I J ↦ ((measurable_projectedMoment_entry_of_meas hΨ_meas I J).sub
          (measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
        have htri := traceNorm_sub_le (P ω) M (Y ω); rwa [traceNorm_sub_comm M] at htri)
  have htri_int : ∫ ω, traceNorm (P ω - S) ∂μ ≤
      (∫ ω, traceNorm (P ω - Y ω) ∂μ) + (∫ ω, traceNorm (Y ω - M) ∂μ) + traceNorm (M - S) := by
    have hint_PY_YM : Integrable (fun ω ↦ traceNorm (P ω - Y ω) + traceNorm (Y ω - M)) μ :=
      hint_PY.add hint_YM
    have h123 : Integrable (fun ω ↦
        traceNorm (P ω - Y ω) + traceNorm (Y ω - M) + traceNorm (M - S)) μ :=
      hint_PY_YM.add (integrable_const (traceNorm (M - S)))
    refine (integral_mono hint_tr_P h123 fun ω ↦ ?_).trans_eq ?_
    · have h1 := traceNorm_sub_le (P ω) (Y ω) S; have h2 := traceNorm_sub_le (Y ω) M S
      dsimp only [P, Y, M, S] at h1 h2 ⊢; linarith
    · rw [integral_add hint_PY_YM (integrable_const _), integral_add hint_PY hint_YM,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hYM_tr : ∫ ω, traceNorm (Y ω - M) ∂μ ≤
      Real.sqrt (DAk * ∫ ω, hsNorm (Y ω - M) ^ 2 ∂μ) := by
    refine (show ∫ ω, traceNorm (Y ω - M) ∂μ ≤ Real.sqrt DAk * ∫ ω, hsNorm (Y ω - M) ∂μ by
      rw [← integral_const_mul]
      exact integral_mono hint_YM (hint_hs.2.const_mul _) fun ω ↦
        traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (hsym_YM ω)).trans ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (integral_le_sqrt_integral_sq hint_hs.2.aestronglyMeasurable hint_hs.1) (Real.sqrt_nonneg _)
  have hPY_tot : ∫ ω, traceNorm (P ω - Y ω) ∂μ ≤ (5 / 2 : ℝ) * ∑ z : dB, q z *
      Real.sqrt ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) := by
    have hzero (z : dB) (hz0 : q z = 0) : ∀ᵐ ω ∂μ, projOutcomeProb (Ψ ω) z = 0 := by
      have h2_rel := (isRelativeOperatorApprox_projOutcomeProb_pow (hrel 2 (by omega))
        (fun I ↦ integrable_unnormScroogeGen_tensorPower σ 2 I I)
        (fun I ↦ integrable_tensorPower_of_unit hΨ_norm hΨ_meas 2 I I) z).2
      have hunn_zero : ∀ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
          projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ 2 = 0 := fun φ ↦ by
        rw [projOutcomeProb_unnormScroogeGen_eq_zero hσ.posSemidef hz0, sq, mul_zero]
      have hint_le : ∫ ω, projOutcomeProb (Ψ ω) z ^ 2 ∂μ ≤ 0 := by
        calc ∫ ω, projOutcomeProb (Ψ ω) z ^ 2 ∂μ
            ≤ (1 + ε'') * ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
                projOutcomeProb (unnormScroogeGen σ φ.val.ofLp) z ^ 2
                ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB)) := h2_rel
          _ = 0 := by simp_rw [hunn_zero]; simp
      have hint_eq0 : ∫ ω, projOutcomeProb (Ψ ω) z ^ 2 ∂μ = 0 :=
        le_antisymm hint_le (integral_nonneg fun ω ↦ sq_nonneg _)
      have hae_sq : ∀ᵐ ω ∂μ, projOutcomeProb (Ψ ω) z ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
          (integrable_projOutcomeProb_pow_of_unit hΨ_norm hΨ_meas 2 z)).mp hint_eq0
      filter_upwards [hae_sq] with ω hω
      exact sq_eq_zero_iff.mp hω
    refine (integral_traceNorm_projectedMoment_sub_unnormalized_le_of_nonneg hq_nn hk hzero
      hint_PY.aestronglyMeasurable (integrable_projOutcomeProb_pow_of_unit hΨ_norm hΨ_meas 2)
      (integrable_projOutcomeProb_pow_of_unit hΨ_norm hΨ_meas (2 * k - 2))).trans ?_
    calc ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < q z),
          Real.sqrt (∫ ω, projOutcomeProb (Ψ ω) z ^ 2 ∂μ) *
            Real.sqrt (1 - 2 / q z ^ (k - 1) * (∫ ω, projOutcomeProb (Ψ ω) z ^ (k - 1) ∂μ) +
              1 / q z ^ (2 * k - 2) * (∫ ω, projOutcomeProb (Ψ ω) z ^ (2 * k - 2) ∂μ))
        ≤ ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < q z), (5 / 2 : ℝ) * q z * Real.sqrt
            ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) :=
          Finset.sum_le_sum fun z hz ↦
            projens_2ktok_py_z_le hk hε''_nn hσ hsmall_cond hΨ_norm hΨ_meas hrel z
              (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z : dB, (5 / 2 : ℝ) * q z * Real.sqrt
            ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦
            mul_nonneg (mul_nonneg (by norm_num) (hq_nn z)) (Real.sqrt_nonneg _)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hMS_tot : traceNorm (M - S) ≤ (5 / 2 : ℝ) * ∑ z : dB, q z *
      Real.sqrt ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) := by
    refine (traceNorm_proxyMean_sub_generalized_le hσ hk hsmall_cond).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun z _ ↦ ?_
    have h1 : (k : ℝ) * hsNorm (normalizedCondMixedBlock σ z) ≤ Real.sqrt
        ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) := by
      rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (hsNorm_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      have hsq : ((k : ℝ) * hsNorm (normalizedCondMixedBlock σ z)) ^ 2 =
          (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2 := by ring
      nlinarith [sq_nonneg (hsNorm (normalizedCondMixedBlock σ z))]
    nlinarith [hq_nn z]
  linarith [hYM_tr.trans (Real.sqrt_le_sqrt
    (projens_2ktok_ym_sq_le hk hε''_nn hσ hsmall_cond hΨ_norm hΨ_meas hrel))]

/-- Clean Sec. III.B `thm:2kgenerator` projected-ensemble bound under
`6 · 4^{2k} · (2k) · ‖σ‖₂ ≤ 1` (`arXiv:2601.00266v3`, Sec. III.B
`eq:avg_td_2kgenerator_scrooge`, `main_v8.tex:469-478` and lines 1936–1944, where v3 fixed
the earlier `D_A ‖σ‖₂²` omission). -/
theorem projectedGenerator_2kdesign_bound {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hσ : σ.IsDensityMatrix)
    (hsmall_cond : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1)
    (hsmall : 6 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ ≤ 1)
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k)) (scroogeMoment σ (2 * k)) ε) :
    let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
    ∫ ω, traceNorm (projectedMoment (Ψ ω) k - generalizedScroogeMoment σ k) ∂μ ≤
      Real.sqrt (2 * ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
            (Fintype.card dB : ℝ)) * (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) *
          (Fintype.card dA : ℝ) ^ 2 * (Fintype.card dB : ℝ) * hsNorm σ ^ 2) +
        12 * (k.factorial : ℝ) * (Fintype.card dA : ℝ) ^ k * (ε + ε')) +
      7 * ∑ z : dB, (σ.partialTraceLeft z z).re * Real.sqrt ((1 + ε) *
        ((3 / 2 : ℝ) * ε + ε' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) := by
  have hε_nn : 0 ≤ ε := nonneg_of_relScrooge hσ h2k
  have h20 : 20 * ((2 * k - 1 : ℕ) : ℝ) ^ 2 * hsNorm σ ≤ 1 := by
    have hpow : ∀ n : ℕ, 1 ≤ n → 20 * n ≤ 3 * 16 ^ n := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n _ ih => rw [pow_succ]; omega
    have hnat : 20 * (2 * k - 1) ^ 2 ≤ 6 * 4 ^ (2 * k) * (2 * k) := by
      have h1 : (2 * k - 1) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le (2 * k) 1) 2
      have h3 : 6 * 4 ^ (2 * k) * (2 * k) = (3 * 16 ^ k) * (4 * k) := by
        rw [show 4 ^ (2 * k) = (4 ^ 2) ^ k from pow_mul 4 2 k]; norm_num; ring
      have := Nat.mul_le_mul_right (4 * k) (hpow k hk); nlinarith
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (hsNorm_nonneg σ)).trans hsmall
  let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
  let ε'' : ℝ := ε + ε' + ε * ε'
  have hε'_nn : 0 ≤ ε' := mul_nonneg (by positivity) (hsNorm_nonneg σ)
  have hε'_le : ε' ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (2 * k) 1 :
      ((2 * k - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ)) (by positivity : 0 ≤ 3 * (4 : ℝ) ^ (2 * k))
    linarith [mul_le_mul_of_nonneg_right h1 (hsNorm_nonneg σ)]
  have hε''_nn : 0 ≤ ε'' := add_nonneg (add_nonneg hε_nn hε'_nn) (mul_nonneg hε_nn hε'_nn)
  have hε''_le : ε'' ≤ (3 / 2 : ℝ) * ε + ε' := by dsimp [ε'']; nlinarith
  have h1ε''_le : 1 + ε'' ≤ (3 / 2 : ℝ) * (1 + ε) := by dsimp [ε'']; nlinarith
  have hD_rew : ((Fintype.card dA : ℝ) ^ (k - 1) / (Fintype.card dB : ℝ)) *
      ((Fintype.card (dA × dB) : ℝ) * ε'') = (Fintype.card dA : ℝ) ^ k * ε'' := by
    have hDA_k : (Fintype.card dA : ℝ) ^ (k - 1) * (Fintype.card dA : ℝ) =
        (Fintype.card dA : ℝ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_add, pow_one]
    rw [Fintype.card_prod, Nat.cast_mul]
    field_simp [(Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := dB)) |>.ne']
    rw [← hDA_k]; ring
  have hmain := projens_2ktok_scrooge_repaired hk hσ hsmall_cond h20 hΨ_norm hΨ_meas h2k
  dsimp only at hmain; rw [mul_assoc (8 * (k.factorial : ℝ)), hD_rew] at hmain
  refine hmain.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl ?_)) ?_)
  · have h8 : 8 * ε'' ≤ 12 * (ε + ε') := by linarith
    nlinarith [show (0 : ℝ) ≤ (k.factorial : ℝ) * (Fintype.card dA : ℝ) ^ k by positivity]
  · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun z _ ↦ ?_
    set hz := hsNorm (normalizedCondMixedBlock σ z)
    have hsum_le : ε'' + (k : ℝ) ^ 2 * hz ^ 2 ≤ (3 / 2 : ℝ) * ε + ε' + (k : ℝ) ^ 2 * hz ^ 2 := by
      linarith [hε''_le]
    have hprod1 : (1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hz ^ 2) ≤
        ((3 / 2 : ℝ) * (1 + ε)) * ((3 / 2 : ℝ) * ε + ε' + (k : ℝ) ^ 2 * hz ^ 2) :=
      mul_le_mul h1ε''_le hsum_le (add_nonneg hε''_nn (by positivity)) (by positivity)
    have hprod : (1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hz ^ 2) ≤
        (3 / 2 : ℝ) * ((1 + ε) * ((3 / 2 : ℝ) * ε + ε' + (k : ℝ) ^ 2 * hz ^ 2)) :=
      hprod1.trans_eq (by ring)
    have hsq := (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_mul (by norm_num) _)
    have h57 : 5 * Real.sqrt (3 / 2 : ℝ) ≤ 7 := by
      have : (5 * Real.sqrt (3 / 2 : ℝ)) ^ 2 ≤ 7 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
    have h5sq : 5 * Real.sqrt ((1 + ε'') * (ε'' + (k : ℝ) ^ 2 * hz ^ 2)) ≤
        7 * Real.sqrt ((1 + ε) * ((3 / 2 : ℝ) * ε + ε' + (k : ℝ) ^ 2 * hz ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5)
      nlinarith [Real.sqrt_nonneg ((1 + ε) * ((3 / 2 : ℝ) * ε + ε' + (k : ℝ) ^ 2 * hz ^ 2))]
    dsimp only [ε'', ε'] at h5sq
    have hqz_nn : 0 ≤ (σ.partialTraceLeft z z).re :=
      (partialTraceLeft_diag_nonneg hσ.posSemidef z).1
    nlinarith [hqz_nn]

/-- Trace-distance corollary of `projectedGenerator_2kdesign_bound`. -/
theorem projectedGenerator_2kdesign_traceDist_bound {k : ℕ} {ε : ℝ} (hk : 1 ≤ k)
    (hσ : σ.IsDensityMatrix)
    (hsmall_cond : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1)
    (hsmall : 6 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ ≤ 1)
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k)) (scroogeMoment σ (2 * k)) ε) :
    let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
    ∫ ω, traceDist (projectedMoment (Ψ ω) k) (generalizedScroogeMoment σ k) ∂μ ≤
      (1 / 2 : ℝ) * (Real.sqrt (2 * ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
            (Fintype.card dB : ℝ)) * (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) *
          (Fintype.card dA : ℝ) ^ 2 * (Fintype.card dB : ℝ) * hsNorm σ ^ 2) +
        12 * (k.factorial : ℝ) * (Fintype.card dA : ℝ) ^ k * (ε + ε')) +
      7 * ∑ z : dB, (σ.partialTraceLeft z z).re * Real.sqrt ((1 + ε) *
        ((3 / 2 : ℝ) * ε + ε' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2))) := by
  simp_rw [traceDist_def, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (projectedGenerator_2kdesign_bound hk hσ hsmall_cond hsmall
    hΨ_norm hΨ_meas h2k) (by positivity)

/-- High-probability Markov concentration bound for emergent generalized Scrooge `k`-designs. -/
theorem projectedGenerator_2kdesign_prob_bound {k : ℕ} {ε δ : ℝ} (hk : 1 ≤ k)
    (hσ : σ.IsDensityMatrix)
    (hsmall_cond : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1)
    (hsmall : 6 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ ≤ 1)
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    (h2k : IsRelativeOperatorApprox (ensembleMoment μ Ψ (2 * k)) (scroogeMoment σ (2 * k)) ε)
    (hδ : 0 < δ) :
    let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
    (μ {ω | δ < traceDist (projectedMoment (Ψ ω) k) (generalizedScroogeMoment σ k)}).toReal ≤
      ((1 / 2 : ℝ) * (Real.sqrt (2 * ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
            (Fintype.card dB : ℝ)) * (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) *
          (Fintype.card dA : ℝ) ^ 2 * (Fintype.card dB : ℝ) * hsNorm σ ^ 2) +
        12 * (k.factorial : ℝ) * (Fintype.card dA : ℝ) ^ k * (ε + ε')) +
      7 * ∑ z : dB, (σ.partialTraceLeft z z).re * Real.sqrt ((1 + ε) *
        ((3 / 2 : ℝ) * ε + ε' +
          (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)))) / δ := by
  have hint : Integrable (fun ω ↦
      traceDist (projectedMoment (Ψ ω) k) (generalizedScroogeMoment σ k)) μ := by
    simp_rw [traceDist_def]
    exact (integrable_traceNorm_projected_sub_const (μ := μ) hk hΨ_norm hΨ_meas _).const_mul _
  exact (markov_traceDist_bound hint hδ).trans (div_le_div_of_nonneg_right
    (projectedGenerator_2kdesign_traceDist_bound hk hσ hsmall_cond hsmall hΨ_norm hΨ_meas h2k)
    hδ.le)

end Bipartite2k
end ApproxScrooge2kGenerator

/-! ### 4. Deep thermalization of cTPQ and thermal Gibbs cTPQ ensembles (Sec. III.B.3) -/

section CTPQProjected

private lemma ae_ne_zero_properComplexGaussianMeasure' {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] : ∀ᵐ g ∂properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ), g ≠ 0 := by
  have : Nonempty (d ⊕ d) := ⟨Sum.inl (Classical.arbitrary d)⟩
  have hsqrt : CFC.sqrt ((2⁻¹ : ℝ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ)) =
      (Real.sqrt 2⁻¹ : ℝ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) := by
    rw [CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.one.smul (by positivity)).nonneg
      (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg, smul_mul_smul_comm,
      Real.mul_self_sqrt (by positivity), mul_one]
  let F : EuclideanSpace ℝ (d ⊕ d) → (d → ℂ) :=
    fun y ↦ (TauCeti.complexToRealEuclidean d).symm ((Real.sqrt 2⁻¹ : ℝ) • y)
  have hF_meas : Measurable F := ((TauCeti.complexToRealEuclidean d).symm.continuous.comp
    (continuous_id.const_smul (Real.sqrt 2⁻¹ : ℝ))).measurable
  have hmap : properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ) =
      (stdGaussian (EuclideanSpace ℝ (d ⊕ d))).map F := by
    rw [properComplexGaussianMeasure_def, map_zero, complexGaussianRealCovariance_def,
      Matrix.realify_one, multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      Measure.map_map (TauCeti.complexToRealEuclidean d).symm.continuous.measurable
        (ContinuousLinearMap.continuous _).measurable]
    congr 1; funext y; simp [F, hsqrt, Matrix.toEuclideanCLM]
  have hpre : F ⁻¹' {(0 : d → ℂ)} = {(0 : EuclideanSpace ℝ (d ⊕ d))} := by
    ext y; simp [F, (TauCeti.complexToRealEuclidean d).symm.map_eq_zero_iff]
  have hzero : (stdGaussian (EuclideanSpace ℝ (d ⊕ d))) {(0 : EuclideanSpace ℝ (d ⊕ d))} = 0 := by
    rw [stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  rw [ae_iff, show {g : d → ℂ | ¬ g ≠ 0} = {(0 : d → ℂ)} by ext g; simp, hmap,
    Measure.map_apply hF_meas (measurableSet_singleton 0), hpre, hzero]

private lemma ae_ctpqState_eq_scroogeStateUnit {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (e₀ : sphere (0 : EuclideanSpace ℂ d) 1) :
    ∀ᵐ g ∂properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ),
      ctpqState σ g = scroogeStateUnit σ (TauCeti.sphereDirection e₀ (WithLp.toLp 2 g)) := by
  let dir (g : d → ℂ) := TauCeti.sphereDirection e₀ (WithLp.toLp 2 g)
  have hdir_meas : Measurable dir :=
    (TauCeti.measurable_sphereDirection e₀).comp (PiLp.continuous_toLp 2 (fun _ : d ↦ ℂ)).measurable
  have hae_sph : ∀ᵐ g ∂properComplexGaussianMeasure (0 : d → ℂ) (1 : Matrix d d ℂ),
      scroogeStateUnit σ (dir g) = scroogeState σ (dir g).val.ofLp :=
    ae_of_ae_map (p := fun φ ↦ scroogeStateUnit σ φ = scroogeState σ φ.val.ofLp)
      hdir_meas.aemeasurable ((map_sphereDirection_properComplexGaussianMeasure e₀).symm ▸
        ae_eq_scroogeState_scroogeStateUnit hσ)
  filter_upwards [ae_ne_zero_properComplexGaussianMeasure', hae_sph] with g hg hsc
  have hnorm : 0 < ‖(WithLp.toLp 2 g : EuclideanSpace ℂ d)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hg (congrArg WithLp.ofLp h0)
  have hg_eq : g = (‖(WithLp.toLp 2 g : EuclideanSpace ℂ d)‖ : ℂ) • (dir g).val.ofLp := by
    have hsm := congrArg WithLp.ofLp (TauCeti.norm_smul_sphereDirection (e := e₀) (WithLp.toLp 2 g))
    ext i; simp only [dir, Pi.smul_apply, smul_eq_mul, ← Complex.real_smul]
    exact (congrFun hsm i).symm
  rw [ctpqState_def]; conv_lhs => rw [hg_eq, scroogeState_smul_pos σ hnorm]; exact hsc.symm

private lemma ctpq_sphere_bridge {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB] {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ} (hk : 1 ≤ k) :
    (∫ g : dA × dB → ℂ, traceNorm (projectedMoment (ctpqState σ g) k - generalizedScroogeMoment σ k)
        ∂properComplexGaussianMeasure (0 : dA × dB → ℂ) (1 : Matrix (dA × dB) (dA × dB) ℂ) =
      ∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        traceNorm (projectedMoment (scroogeStateUnit σ φ) k - generalizedScroogeMoment σ k)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))) ∧
    Integrable (fun g : dA × dB → ℂ ↦
      traceDist (projectedMoment (ctpqState σ g) k) (generalizedScroogeMoment σ k))
      (properComplexGaussianMeasure (0 : dA × dB → ℂ) (1 : Matrix (dA × dB) (dA × dB) ℂ)) := by
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_prod'
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  set γ := properComplexGaussianMeasure (0 : dA × dB → ℂ) (1 : Matrix (dA × dB) (dA × dB) ℂ)
  let e₀ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 :=
    ⟨EuclideanSpace.single (Classical.arbitrary (dA × dB)) 1, by simp⟩
  let dir (g : dA × dB → ℂ) := TauCeti.sphereDirection e₀ (WithLp.toLp 2 g)
  have hdir_meas : Measurable dir := (TauCeti.measurable_sphereDirection e₀).comp
    (PiLp.continuous_toLp 2 (fun _ : dA × dB ↦ ℂ)).measurable
  have hmap : γ.map dir = μS := map_sphereDirection_properComplexGaussianMeasure e₀
  have haesm : AEStronglyMeasurable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      traceNorm (projectedMoment (scroogeStateUnit σ φ) k - generalizedScroogeMoment σ k)) μS :=
    continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
      fun I J ↦ ((measurable_projectedMoment_entry_of_meas (measurable_scroogeStateUnit σ) I J).sub
        measurable_const).aestronglyMeasurable)
  have hint_unit : Integrable (fun φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1 ↦
      traceDist (projectedMoment (scroogeStateUnit σ φ) k) (generalizedScroogeMoment σ k)) μS := by
    simp_rw [traceDist_def]
    exact (integrable_traceNorm_projected_sub_const (μ := μS) hk
      (fun φ ↦ norm_sq_scroogeStateUnit hσ.posSemidef φ)
      (measurable_scroogeStateUnit σ) _).const_mul _
  refine ⟨?_, ?_⟩
  · rw [show ∫ g, traceNorm (projectedMoment (ctpqState σ g) k - generalizedScroogeMoment σ k) ∂γ =
        ∫ g, traceNorm (projectedMoment (scroogeStateUnit σ (dir g)) k -
          generalizedScroogeMoment σ k) ∂γ from integral_congr_ae
      (by filter_upwards [ae_ctpqState_eq_scroogeStateUnit hσ e₀] with g hg; rw [hg]),
      ← hmap, integral_map hdir_meas.aemeasurable (hmap ▸ haesm)]
  · exact ((integrable_map_measure (hmap ▸ hint_unit.aestronglyMeasurable)
      hdir_meas.aemeasurable).mp (hmap ▸ hint_unit)).congr
      (by filter_upwards [ae_ctpqState_eq_scroogeStateUnit hσ e₀] with g hg
          dsimp only [Function.comp_def]; rw [hg])

/-- Emergent local generalized Scrooge `k`-design for the cTPQ ensemble `ctpqState σ`
(`arXiv:2601.00266v3`, Sec. III.B.3, `main_v8.tex:526-541`). -/
theorem ctpq_projectedGenerator_bound {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] [Nonempty dB] {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.IsDensityMatrix) {k : ℕ}
    (hk : 1 ≤ k)
    (hsmall_cond : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1)
    (hsmall : 6 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ ≤ 1) :
    let ε_c : ℝ := 12 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ
    let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
    ∫ g : dA × dB → ℂ, traceNorm (projectedMoment (ctpqState σ g) k - generalizedScroogeMoment σ k)
        ∂properComplexGaussianMeasure (0 : dA × dB → ℂ) (1 : Matrix (dA × dB) (dA × dB) ℂ) ≤
      Real.sqrt (2 * ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
            (Fintype.card dB : ℝ)) * (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) *
          (Fintype.card dA : ℝ) ^ 2 * (Fintype.card dB : ℝ) * hsNorm σ ^ 2) +
        12 * (k.factorial : ℝ) * (Fintype.card dA : ℝ) ^ k * (ε_c + ε')) +
      7 * ∑ z : dB, (σ.partialTraceLeft z z).re * Real.sqrt ((1 + ε_c) *
        ((3 / 2 : ℝ) * ε_c + ε' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) := by
  have : Nontrivial (EuclideanSpace ℂ (dA × dB)) := nontrivial_prod'
  set μS := uniformSphereMeasure (EuclideanSpace ℂ (dA × dB))
  have h2k_sph : IsRelativeOperatorApprox (ensembleMoment μS (scroogeStateUnit σ) (2 * k))
      (scroogeMoment σ (2 * k)) (12 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ) := by
    have heq : ensembleMoment μS (scroogeStateUnit σ) (2 * k) = ctpqMoment σ (2 * k) := by
      rw [ctpqMoment_eq_ensembleMoment_sphere σ (2 * k)]; ext I J
      rw [ensembleMoment_apply, ensembleMoment_apply]; refine integral_congr_ae ?_
      filter_upwards [ae_eq_scroogeState_scroogeStateUnit hσ] with φ hφ; rw [hφ]
    rw [heq]
    exact (isRelativeScroogeDesign_def ..).mp (ctpq_isRelativeScroogeDesign_linear hσ hsmall)
  rw [(ctpq_sphere_bridge hσ hk).1]
  exact projectedGenerator_2kdesign_bound hk hσ hsmall_cond hsmall
    (fun φ ↦ norm_sq_scroogeStateUnit hσ.posSemidef φ) (measurable_scroogeStateUnit σ) h2k_sph

/-- Trace-distance and Markov tail corollary of `ctpq_projectedGenerator_bound`. -/
theorem ctpq_projectedGenerator_prob_bound {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix)
    {k : ℕ} (hk : 1 ≤ k)
    (hsmall_cond : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1)
    (hsmall : 6 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    let γ := properComplexGaussianMeasure (0 : dA × dB → ℂ) (1 : Matrix (dA × dB) (dA × dB) ℂ)
    let ε_c : ℝ := 12 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ
    let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
    let B : ℝ := (1 / 2 : ℝ) * (Real.sqrt (2 * ((k : ℝ) ^ (k + 2) *
            (Fintype.card dA : ℝ) ^ (k - 1) / (Fintype.card dB : ℝ)) *
          (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) * (Fintype.card dA : ℝ) ^ 2 *
            (Fintype.card dB : ℝ) * hsNorm σ ^ 2) +
        12 * (k.factorial : ℝ) * (Fintype.card dA : ℝ) ^ k * (ε_c + ε')) +
      7 * ∑ z : dB, (σ.partialTraceLeft z z).re * Real.sqrt ((1 + ε_c) *
        ((3 / 2 : ℝ) * ε_c + ε' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)))
    ∫ g, traceDist (projectedMoment (ctpqState σ g) k) (generalizedScroogeMoment σ k) ∂γ ≤ B ∧
    (γ {g | δ < traceDist (projectedMoment (ctpqState σ g) k)
      (generalizedScroogeMoment σ k)}).toReal ≤ B / δ := by
  intro γ ε_c ε' B
  have htd : ∫ g, traceDist (projectedMoment (ctpqState σ g) k)
      (generalizedScroogeMoment σ k) ∂γ ≤ B := by
    simp_rw [traceDist_def, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (ctpq_projectedGenerator_bound hσ hk hsmall_cond hsmall) (by positivity)
  exact ⟨htd, (markov_traceDist_bound (ctpq_sphere_bridge hσ hk).2 hδ).trans
    (div_le_div_of_nonneg_right htd hδ.le)⟩

/-- Emergent local generalized Scrooge `k`-design for thermal Gibbs cTPQ states
`ctpqGibbsState H β` relative to `σ_β = Matrix.gibbsDensity H β⁻¹`
(`arXiv:2601.00266v3`, Sec. III.B.3, `main_v8.tex:526-541`). -/
theorem ctpqGibbs_projectedGenerator_bound {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Nonempty dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    {H : Matrix (dA × dB) (dA × dB) ℂ} (hH : H.IsHermitian) (β : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hsmall_cond : ∀ z : dB,
      4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock (Matrix.gibbsDensity H β⁻¹) z) ≤ 1)
    (hsmall : 6 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) *
      hsNorm (Matrix.gibbsDensity H β⁻¹) ≤ 1) :
    let σ := Matrix.gibbsDensity H β⁻¹
    let ε_c : ℝ := 12 * (4 : ℝ) ^ (2 * k) * ((2 * k : ℕ) : ℝ) * hsNorm σ
    let ε' : ℝ := 3 * (4 : ℝ) ^ (2 * k) * ((2 * k - 1 : ℕ) : ℝ) * hsNorm σ
    ∫ g : dA × dB → ℂ,
        traceNorm (projectedMoment (ctpqGibbsState H β g) k - generalizedScroogeMoment σ k)
        ∂properComplexGaussianMeasure (0 : dA × dB → ℂ) (1 : Matrix (dA × dB) (dA × dB) ℂ) ≤
      Real.sqrt (2 * ((k : ℝ) ^ (k + 2) * (Fintype.card dA : ℝ) ^ (k - 1) /
            (Fintype.card dB : ℝ)) * (1 + ((4 : ℝ) ^ k / (k : ℝ) ^ 2) *
          (Fintype.card dA : ℝ) ^ 2 * (Fintype.card dB : ℝ) * hsNorm σ ^ 2) +
        12 * (k.factorial : ℝ) * (Fintype.card dA : ℝ) ^ k * (ε_c + ε')) +
      7 * ∑ z : dB, (σ.partialTraceLeft z z).re * Real.sqrt ((1 + ε_c) *
        ((3 / 2 : ℝ) * ε_c + ε' + (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ^ 2)) := by
  have hσ := hH.isDensityMatrix_gibbsDensity β⁻¹
  simp_rw [ctpqGibbsState_eq_ctpqState_gibbsDensity hH β]
  exact ctpq_projectedGenerator_bound hσ hk hsmall_cond hsmall

end CTPQProjected

/-! ### 5. Concrete joint non-degenerate witness -/

section Witness

private lemma witness_scalar_bounds {s : ℝ} (hs_sq : s ^ 2 = (101 / 30000 : ℝ) / (10 ^ 24 : ℕ)) :
    s < 6 / 10 ^ 14 ∧
    (let eps1 : ℝ := (1 / 100000000 : ℝ) + 3 * (4 : ℝ) ^ (2 * 2) * ((2 * 2 - 1 : ℕ) : ℝ) * s +
        (1 / 100000000 : ℝ) * (3 * (4 : ℝ) ^ (2 * 2) * ((2 * 2 - 1 : ℕ) : ℝ) * s);
      Real.sqrt (2 * (((2 : ℕ) : ℝ) ^ (2 + 2) * (300 : ℝ) ^ (2 - 1) /
            ((10 ^ 24 : ℕ) : ℝ)) *
          (1 + ((4 : ℝ) ^ 2 / ((2 : ℕ) : ℝ) ^ 2) * (300 : ℝ) ^ 2 *
            ((10 ^ 24 : ℕ) : ℝ) * s ^ 2) +
        8 * ((Nat.factorial 2 : ℕ) : ℝ) * ((300 : ℝ) ^ (2 - 1) / ((10 ^ 24 : ℕ) : ℝ)) *
          ((300 * ((10 ^ 24 : ℕ) : ℝ)) * eps1)) +
      5 * Real.sqrt ((1 + eps1) * (eps1 + ((2 : ℕ) : ℝ) ^ 2 * (101 / 30000 : ℝ))) < 1) ∧
    (let ec : ℝ := 12 * (4 : ℝ) ^ (2 * 2) * ((2 * 2 : ℕ) : ℝ) * s;
      let ep : ℝ := 3 * (4 : ℝ) ^ (2 * 2) * ((2 * 2 - 1 : ℕ) : ℝ) * s;
      Real.sqrt (2 * (((2 : ℕ) : ℝ) ^ (2 + 2) * (300 : ℝ) ^ (2 - 1) /
            ((10 ^ 24 : ℕ) : ℝ)) *
          (1 + ((4 : ℝ) ^ 2 / ((2 : ℕ) : ℝ) ^ 2) * (300 : ℝ) ^ 2 *
            ((10 ^ 24 : ℕ) : ℝ) * s ^ 2) +
        12 * ((Nat.factorial 2 : ℕ) : ℝ) * (300 : ℝ) ^ 2 * (ec + ep)) +
      7 * Real.sqrt ((1 + ec) * ((3 / 2 : ℝ) * ec + ep +
        ((2 : ℕ) : ℝ) ^ 2 * (101 / 30000 : ℝ))) < 9 / 10) := by
  have hs_lt : s < 6 / 10 ^ 14 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hs_sq]; norm_num)
  refine ⟨hs_lt, ?_, ?_⟩
  · refine lt_of_lt_of_le (add_lt_add ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 5)).mpr ?_)
      (mul_lt_mul_of_pos_left ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 25)).mpr ?_)
        (by norm_num))) (by norm_num)
    · rw [hs_sq]; norm_num; nlinarith
    · norm_num; nlinarith
  · refine lt_of_lt_of_le (add_lt_add ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 20)).mpr ?_)
      (mul_lt_mul_of_pos_left ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 25)).mpr ?_)
        (by norm_num))) (by norm_num)
    · rw [hs_sq]; norm_num; nlinarith
    · norm_num; nlinarith

/-- Concrete non-maximally-mixed diagonal density matrix on `(Fin 2 × Fin 150) × Fin 10^24` at
`k = 2` simultaneously instantiating `projens_2ktok_scrooge_repaired < 1` (at `ε = 10⁻⁸`) and the
cTPQ trace-norm, trace-distance, and Markov concentration bounds (`< 1`). -/
theorem projectedGenerator_witness :
    let dA := Fin 2 × Fin 150
    let dB := Fin (10 ^ 24)
    let v : dA × dB → ℂ := fun p ↦
      if p.1.1 = 0 then (9 / (3000 * (Fintype.card dB : ℂ)))
      else (11 / (3000 * (Fintype.card dB : ℂ)))
    let σ : Matrix (dA × dB) (dA × dB) ℂ := Matrix.diagonal v
    let γ := properComplexGaussianMeasure (0 : dA × dB → ℂ) (1 : Matrix (dA × dB) (dA × dB) ℂ)
    σ.IsDensityMatrix ∧
    σ ≠ ((Fintype.card (dA × dB) : ℂ)⁻¹) • (1 : Matrix (dA × dB) (dA × dB) ℂ) ∧
    (∀ z : dB, hsNorm (normalizedCondMixedBlock σ z) < 1 / 16) ∧
    (∀ z : dB, 4 * (2 : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1) ∧
    80 * (2 : ℝ) ^ 2 * hsNorm σ ≤ 1 ∧
    6 * (4 : ℝ) ^ (2 * 2) * ((2 * 2 : ℕ) : ℝ) * hsNorm σ ≤ 1 ∧
    (∫ φ : sphere (0 : EuclideanSpace ℂ (dA × dB)) 1,
        traceNorm (projectedMoment (scroogeStateUnit σ φ) 2 - generalizedScroogeMoment σ 2)
        ∂scroogeSphereMeasure σ < 1) ∧
    (∫ g : dA × dB → ℂ,
        traceNorm (projectedMoment (ctpqState σ g) 2 - generalizedScroogeMoment σ 2) ∂γ < 1) ∧
    (∫ g : dA × dB → ℂ,
        traceDist (projectedMoment (ctpqState σ g) 2) (generalizedScroogeMoment σ 2) ∂γ < 1) ∧
    ((γ {g : dA × dB → ℂ | (99 / 100 : ℝ) <
        traceDist (projectedMoment (ctpqState σ g) 2)
          (generalizedScroogeMoment σ 2)}).toReal < 1) := by
  let dA := Fin 2 × Fin 150; let dB := Fin (10 ^ 24); let DB_N : ℕ := 10 ^ 24
  let v : dA × dB → ℂ := fun p ↦
    if p.1.1 = 0 then (9 / (3000 * (Fintype.card dB : ℂ)))
    else (11 / (3000 * (Fintype.card dB : ℂ)))
  let σ : Matrix (dA × dB) (dA × dB) ℂ := Matrix.diagonal v
  let γ := properComplexGaussianMeasure (0 : dA × dB → ℂ) (1 : Matrix (dA × dB) (dA × dB) ℂ)
  have hDB_card : Fintype.card dB = DB_N := Fintype.card_fin _
  have hDA_card : Fintype.card dA = 300 := by simp [dA]
  have hDB_pos : (0 : ℝ) < (DB_N : ℝ) := by norm_num [DB_N]
  have hv_re (p : dA × dB) : v p =
      (((if p.1.1 = 0 then (9 : ℝ) else 11) / (3000 * (DB_N : ℝ)) : ℝ) : ℂ) := by
    dsimp only [v]; rw [hDB_card]; split_ifs <;> push_cast <;> rfl
  have hσ_dens : σ.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_diagonal_iff.mpr fun p ↦ ?_, ?_⟩
    · rw [hv_re, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by split_ifs <;> positivity, rfl⟩
    · rw [Matrix.trace_diagonal, Fintype.sum_prod_type, Finset.sum_comm]; dsimp only [dA]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, hv_re]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [hDB_card]; push_cast; field_simp [hDB_pos.ne']; norm_num
  have hσ_ne : σ ≠ ((Fintype.card (dA × dB) : ℂ)⁻¹) • (1 : Matrix (dA × dB) (dA × dB) ℂ) := by
    intro heq; have h0 := congrArg Complex.re (congrFun (congrFun heq ((0, 0), 0)) ((0, 0), 0))
    simp only [σ, Matrix.diagonal_apply_eq, hv_re, ↓reduceIte, Complex.ofReal_re, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Fintype.card_prod, hDA_card, hDB_card] at h0
    norm_num [DB_N] at h0
  have hq_eq (z : dB) : σ.partialTraceLeft z z = ((DB_N : ℂ)⁻¹) := by
    rw [Matrix.partialTraceLeft_apply]; simp only [σ, Matrix.diagonal_apply_eq, hv_re]
    dsimp only [dA]; rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hDB_pos.ne']; norm_num
  have hq (z : dB) : 0 < (σ.partialTraceLeft z z).re := by rw [hq_eq z]; norm_num [DB_N]
  let σA : Matrix dA dA ℂ := Matrix.diagonal fun a : dA ↦
    (((if a.1 = 0 then (9 : ℝ) else 11) / 3000 : ℝ) : ℂ)
  have hcond_eq (z : dB) : normalizedCondMixedBlock σ z = σA := by
    ext i j; simp only [normalizedCondMixedBlock_def, condMixedBlock_apply, hq_eq z, inv_inv,
      Matrix.smul_apply, smul_eq_mul, σ, σA, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hv_re]; push_cast; field_simp [hDB_pos.ne']; ring
    · have hij' : (i, z) ≠ (j, z) := fun h ↦ hij (congrArg Prod.fst h); simp [hij, hij']
  have hσA_herm : σA.IsHermitian := by
    ext i j; simp only [σA, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : j ≠ i := fun h ↦ hij h.symm; simp [hij, hij']
  have hσA_sq : hsNorm σA ^ 2 = 101 / 30000 := by
    rw [hsNorm_sq_of_isHermitian hσA_herm]; simp only [σA, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]; dsimp only [dA]; rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp; norm_num
  have hσA_lt : hsNorm σA < 3 / 50 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hσA_sq]; norm_num)
  have hcond_lt (z : dB) : hsNorm (normalizedCondMixedBlock σ z) < 1 / 16 := by
    rw [hcond_eq z]; linarith
  have hcond_sm (z : dB) : 4 * (2 : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σ z) ≤ 1 := by
    rw [hcond_eq z]; linarith
  have hσ_sq : hsNorm σ ^ 2 = (101 / 30000 : ℝ) / (DB_N : ℝ) := by
    rw [hsNorm_sq_of_isHermitian hσ_dens.isHermitian]
    simp only [σ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [Fintype.sum_prod_type, Finset.sum_comm]; dsimp only [dA]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, hv_re]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_mul, Complex.add_re,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero]
    rw [hDB_card]; field_simp [hDB_pos.ne']; norm_num
  obtain ⟨hσ_lt, hsph_num, hctpq_num⟩ := witness_scalar_bounds hσ_sq
  have h80 : 80 * (2 : ℝ) ^ 2 * hsNorm σ ≤ 1 := by linarith
  have h6144 : 6 * (4 : ℝ) ^ (2 * 2) * ((2 * 2 : ℕ) : ℝ) * hsNorm σ ≤ 1 := by norm_num; linarith
  have h20 : 20 * ((2 * 2 - 1 : ℕ) : ℝ) ^ 2 * hsNorm σ ≤ 1 := by norm_num; linarith
  have : IsProbabilityMeasure (scroogeSphereMeasure σ) :=
    isProbabilityMeasure_scroogeSphereMeasure hσ_dens
  have hsph_rel : IsRelativeOperatorApprox
      (ensembleMoment (scroogeSphereMeasure σ) (scroogeStateUnit σ) (2 * 2))
      (scroogeMoment σ (2 * 2)) (1 / 100000000) := by
    rw [ensembleMoment_scroogeSphereMeasure hσ_dens (2 * 2)]
    exact isRelativeOperatorApprox_self (posSemidef_scroogeMoment hσ_dens.posSemidef _)
      (by norm_num)
  have hsph_b := projens_2ktok_scrooge_repaired (by omega : 1 ≤ 2) hσ_dens hcond_sm h20
    (fun φ ↦ norm_sq_scroogeStateUnit hσ_dens.posSemidef φ) (measurable_scroogeStateUnit σ) hsph_rel
  have hctpq_b := ctpq_projectedGenerator_bound hσ_dens (by omega : 1 ≤ 2) hcond_sm h6144
  have hctpq_pr := ctpq_projectedGenerator_prob_bound hσ_dens (by omega : 1 ≤ 2) hcond_sm h6144
    (by norm_num : (0 : ℝ) < 99 / 100)
  dsimp only at hsph_b hctpq_b hctpq_pr hsph_num hctpq_num
  have hDA_real : (Fintype.card dA : ℝ) = 300 := by simp [hDA_card]
  have hDB_real : (Fintype.card dB : ℝ) = (DB_N : ℝ) := by rw [hDB_card]
  have hD_real : (Fintype.card (dA × dB) : ℝ) = 300 * (DB_N : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, hDA_real, hDB_real]
  have hsum_q : ∑ z : dB, (σ.partialTraceLeft z z).re = 1 := sum_partialTraceLeft_re hσ_dens
  simp only [hD_real, hDA_real, hDB_real, DB_N, hcond_eq, hσA_sq] at hsph_b hctpq_b hctpq_pr
  simp_rw [← Finset.sum_mul, hsum_q, one_mul] at hsph_b hctpq_b hctpq_pr
  exact ⟨hσ_dens, hσ_ne, hcond_lt, hcond_sm, h80, h6144, hsph_b.trans_lt hsph_num,
    hctpq_b.trans_lt (by linarith), hctpq_pr.1.trans_lt (by linarith),
    hctpq_pr.2.trans_lt (by linarith)⟩

end Witness

end Papers.arxiv_2601_00266
