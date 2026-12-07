module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Zeng, Yixuan Jiang, Pipi Hu,
   Zuoqiang Shi, "Constant-Target Energy Matching: A Unified Framework for Continuous and
   Discrete Density Estimation", arXiv:2605.09085 (v1), https://arxiv.org/abs/2605.09085v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09085.Basic
import Papers.arxiv_2605_09085.UnifiedObjective
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Continuous-Space Comparison Kernels and Training Losses for CTEM

Formalizes the Gaussian and spherical comparison kernels (`eq:omega-continuous-choices`), their
Monte Carlo training losses (`eq:continuous-training-losses`), the change-of-variables reductions
(`app:continuous-loss`), the singular Markov kernel and measure-level Theorem 1 reduction for
`continuousSphericalLoss`, the thin spherical shell limit (`eq:appendix-fixed-radius-reduction`),
and the effective comparison scale relation (`app:gauss-vs-sphere`).

## Main declarations

- `Papers.arxiv_2605_09085.standardGaussianDensity`,
  `Papers.arxiv_2605_09085.gaussianComparisonWeight`,
  `Papers.arxiv_2605_09085.gaussian_inner_integral_eq`,
  `Papers.arxiv_2605_09085.continuousGaussianLoss_eq_sampleObjective`,
  `Papers.arxiv_2605_09085.empiricalGaussianLoss`.
- `Papers.arxiv_2605_09085.sphericalUniformMeasure`,
  `Papers.arxiv_2605_09085.sphericalUniformMeasure_map_neg`,
  `Papers.arxiv_2605_09085.sphericalInnerExpectation`,
  `Papers.arxiv_2605_09085.continuousSphericalLoss`,
  `Papers.arxiv_2605_09085.sphericalComparisonKernel`,
  `Papers.arxiv_2605_09085.sphericalComparisonMeasure`,
  `Papers.arxiv_2605_09085.sphericalComparisonMeasure_measurePreserving_swap`,
  `Papers.arxiv_2605_09085.continuousSphericalLoss_eq_sampleObjectiveOn`,
  `Papers.arxiv_2605_09085.continuous_spherical_ctem_objective`,
  `Papers.arxiv_2605_09085.empiricalSphericalLoss`,
  `Papers.arxiv_2605_09085.tendsto_sphericalShellAverage`,
  `Papers.arxiv_2605_09085.integral_sphericalUniformMeasure_neg`.
- `Papers.arxiv_2605_09085.spherical_perturbation_sq_norm`,
  `Papers.arxiv_2605_09085.gaussian_perturbation_expected_sq_norm`.

## Source correspondence

- `ctem.tex`, `subsec:training-loss` (`eq:omega-continuous-choices`,
  `eq:continuous-training-losses`).
- `ctem.tex`, `app:continuous-loss` (`eq:appendix-sphere-weight`–`eq:appendix-gaussian-loss`).
- `ctem.tex`, `app:gauss-vs-sphere`.

## Formalization Notes

- The spherical comparison weight in `eq:omega-continuous-choices` and `eq:appendix-sphere-weight`
  involves a formal Dirac delta on `‖z - z'‖ = 2ε`. We formalize both (1) the exact singular
  spherical Markov kernel `sphericalComparisonKernel` and its swap-invariant composition-product
  measure `sphericalComparisonMeasure`, proving the measure-level Theorem 1 reduction
  `continuous_spherical_ctem_objective`, and (2) the thin open spherical shell limit
  `tendsto_sphericalShellAverage` as `δ → 0⁺` for continuous `f`.
-/

public section

namespace Papers.arxiv_2605_09085

open MeasureTheory Filter Topology
open scoped Pointwise ProbabilityTheory

section Gaussian

private noncomputable def stdNormal1D (x : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2)

private lemma integrable_stdNormal1D : Integrable stdNormal1D := by
  have h : Integrable (fun x : ℝ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  exact h.congr (Filter.Eventually.of_forall fun x ↦ by dsimp [stdNormal1D]; ring_nf)

private lemma integral_stdNormal1D : ∫ x : ℝ, stdNormal1D x = 1 := by
  have hrew : (fun x : ℝ ↦ stdNormal1D x) =
      fun x : ℝ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2) * x ^ 2) := by
    ext x; dsimp [stdNormal1D]; ring_nf
  rw [hrew, integral_const_mul, integral_gaussian (1 / 2)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num

private lemma integral_sq_mul_stdNormal1D : ∫ x : ℝ, x ^ 2 * stdNormal1D x = 1 := by
  have hv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2))
      (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
    convert h1.exp.neg using 1; ring
  have huv' : Integrable ((fun t : ℝ ↦ t) * fun t : ℝ ↦ t * Real.exp (-t ^ 2 / 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by dsimp; norm_cast; ring_nf)
  have hu'v : Integrable ((fun _ : ℝ ↦ (1 : ℝ)) * fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).neg
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by dsimp; ring_nf)
  have huv : Integrable ((fun t : ℝ ↦ t) * fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) := by
    have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).neg
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by dsimp; ring_nf)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hv x) huv' hu'v huv
  simp only [id_eq, one_mul, integral_neg, neg_neg] at hibp
  calc
    ∫ x : ℝ, x ^ 2 * stdNormal1D x
      = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp [stdNormal1D]; ring)
    _ = ∫ x : ℝ, stdNormal1D x := by
        have hsq : (∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2)) =
            ∫ x : ℝ, x * (x * Real.exp (-x ^ 2 / 2)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
        rw [hsq, hibp, ← integral_const_mul]; rfl
    _ = 1 := integral_stdNormal1D

/-- Standard isotropic Gaussian density `(2π)^(-d/2) exp(-‖ξ‖² / 2)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def standardGaussianDensity (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)

lemma standardGaussianDensity_def (d : ℕ) :
    standardGaussianDensity d = fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) := by
  unfold standardGaussianDensity; rfl

@[simp]
lemma standardGaussianDensity_apply (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    standardGaussianDensity d ξ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) := by
  unfold standardGaussianDensity; rfl

theorem standardGaussianDensity_nonneg (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ standardGaussianDensity d ξ := by
  rw [standardGaussianDensity_apply]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

theorem standardGaussianDensity_pos (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < standardGaussianDensity d ξ := by
  rw [standardGaussianDensity_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

private lemma standardGaussianDensity_eq_prod (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    standardGaussianDensity d ξ = ∏ i : Fin d, stdNormal1D (ξ.ofLp i) := by
  rw [standardGaussianDensity_apply, EuclideanSpace.norm_sq_eq]
  have hsum : (-(∑ i : Fin d, ‖ξ.ofLp i‖ ^ 2)) / 2 = ∑ i : Fin d, -(ξ.ofLp i) ^ 2 / 2 := by
    simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  simp only [stdNormal1D, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring

theorem measurable_standardGaussianDensity (d : ℕ) : Measurable (standardGaussianDensity d) := by
  unfold standardGaussianDensity
  have hnorm : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖) := continuous_norm
  fun_prop

theorem integrable_standardGaussianDensity (d : ℕ) : Integrable (standardGaussianDensity d) := by
  let emb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hprod : Integrable (fun x : Fin d → ℝ ↦
      standardGaussianDensity d (MeasurableEquiv.toLp 2 (Fin d → ℝ) x)) := by
    have h1 : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, stdNormal1D (x i)) := by
      have hpi : (volume : Measure (Fin d → ℝ)) =
          Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := volume_pi
      rw [hpi]; exact Integrable.fintype_prod fun _ ↦ integrable_stdNormal1D
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ (standardGaussianDensity_eq_prod d _).symm)
  exact (hmp.integrable_comp_emb emb).mp hprod

/-- The standard isotropic Gaussian density integrates to `1` over `EuclideanSpace ℝ (Fin d)`. -/
theorem standardGaussianDensity_integral_eq_one (d : ℕ) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), standardGaussianDensity d ξ = 1 := by
  let emb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have h1 : (∫ ξ : EuclideanSpace ℝ (Fin d), standardGaussianDensity d ξ) =
      ∫ x : Fin d → ℝ, ∏ i : Fin d, stdNormal1D (x i) := by
    rw [← hmp.integral_comp emb]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ standardGaussianDensity_eq_prod d _)
  rw [h1, integral_fintype_prod_volume_eq_pow, integral_stdNormal1D, Fintype.card_fin, one_pow]

/-- Isotropic Gaussian comparison kernel
`ω_ε^{gauss}(z, z') = (8 π ε²)^(-d/2) exp(-‖z - z'‖² / (8 ε²))`. -/
noncomputable def gaussianComparisonWeight (d : ℕ) (ε : ℝ)
    (z z' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - z'‖ ^ 2 / (8 * ε ^ 2))

lemma gaussianComparisonWeight_def (d : ℕ) (ε : ℝ) :
    gaussianComparisonWeight d ε = fun z z' : EuclideanSpace ℝ (Fin d) ↦
      (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - z'‖ ^ 2 / (8 * ε ^ 2)) := by
  unfold gaussianComparisonWeight; rfl

@[simp]
lemma gaussianComparisonWeight_apply (d : ℕ) (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin d)) :
    gaussianComparisonWeight d ε z z' =
      (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - z'‖ ^ 2 / (8 * ε ^ 2)) := by
  unfold gaussianComparisonWeight; rfl

theorem gaussianComparisonWeight_nonneg (d : ℕ) (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianComparisonWeight d ε z z' := by
  rw [gaussianComparisonWeight_apply]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

theorem gaussianComparisonWeight_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z z' : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianComparisonWeight d ε z z' := by
  rw [gaussianComparisonWeight_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem gaussianComparisonWeight_symm (d : ℕ) (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin d)) :
    gaussianComparisonWeight d ε z z' = gaussianComparisonWeight d ε z' z := by
  simp only [gaussianComparisonWeight_apply, norm_sub_rev]

/-- Jacobian identity for `z' = z - (2 * ε) • ξ` on the Gaussian comparison kernel. -/
theorem gaussianComparisonWeight_sub_smul (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z ξ : EuclideanSpace ℝ (Fin d)) :
    (2 * ε) ^ d * gaussianComparisonWeight d ε z (z - (2 * ε) • ξ) =
      standardGaussianDensity d ξ := by
  rw [gaussianComparisonWeight_apply, standardGaussianDensity_apply, sub_sub_cancel]
  have hnorm : -‖(2 * ε) • ξ‖ ^ 2 / (8 * ε ^ 2) = -‖ξ‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hε.ne']; ring
  have hbase : 8 * Real.pi * ε ^ 2 = (2 * Real.pi) * (2 * ε) ^ 2 := by ring
  rw [hnorm, hbase, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 * ε) 2, ← Real.rpow_mul (by positivity)]
  have hexp : ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by norm_num; ring
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hne : (2 * ε) ^ d ≠ 0 := pow_ne_zero d (by positivity)
  calc
    (2 * ε) ^ d * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 * ε) ^ d)⁻¹ * Real.exp (-‖ξ‖ ^ 2 / 2))
      = ((2 * ε) ^ d * ((2 * ε) ^ d)⁻¹) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)) := by ring
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) := by
        rw [mul_inv_cancel₀ hne, one_mul]

/-- Linear change of variables `z' = z - (2 * ε) • ξ` against `gaussianComparisonWeight`. -/
theorem integral_mul_gaussianComparisonWeight (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z', g z' * gaussianComparisonWeight d ε z z' =
      ∫ ξ, g (z - (2 * ε) • ξ) * standardGaussianDensity d ξ := by
  have htrans : (∫ z', g z' * gaussianComparisonWeight d ε z z') =
      ∫ y, g (z - y) * gaussianComparisonWeight d ε z (z - y) :=
    (integral_sub_left_eq_self (fun y ↦ g y * gaussianComparisonWeight d ε z y) volume z).symm
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y ↦ g (z - y) * gaussianComparisonWeight d ε z (z - y)) (2 * ε) (hR := by positivity)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
  have hne : (2 * ε) ^ d ≠ 0 := pow_ne_zero d (by positivity)
  have hvol : (∫ y, g (z - y) * gaussianComparisonWeight d ε z (z - y)) =
      (2 * ε) ^ d *
        ∫ ξ, g (z - (2 * ε) • ξ) * gaussianComparisonWeight d ε z (z - (2 * ε) • ξ) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [htrans, hvol, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  calc
    (2 * ε) ^ d * (g (z - (2 * ε) • ξ) * gaussianComparisonWeight d ε z (z - (2 * ε) • ξ))
      = g (z - (2 * ε) • ξ) *
          ((2 * ε) ^ d * gaussianComparisonWeight d ε z (z - (2 * ε) • ξ)) := by ring
    _ = g (z - (2 * ε) • ξ) * standardGaussianDensity d ξ := by
        rw [gaussianComparisonWeight_sub_smul d hε z ξ]

/-- For every `ε > 0` and anchor `z`, the Gaussian comparison kernel integrates to `1`. -/
theorem gaussianComparisonWeight_integral_eq_one (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ z', gaussianComparisonWeight d ε z z' = 1 := by
  have h := integral_mul_gaussianComparisonWeight d hε z (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h, standardGaussianDensity_integral_eq_one]

/-- Inner expectation `𝔼_{ξ ~ N(0, I_d)}[ctemPointwiseLoss f z (z - 2 ε ξ)]`. -/
noncomputable def gaussianInnerExpectation (d : ℕ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ξ, ctemPointwiseLoss f z (z - (2 * ε) • ξ) * standardGaussianDensity d ξ

lemma gaussianInnerExpectation_def (d : ℕ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    gaussianInnerExpectation d ε f = fun z ↦
      ∫ ξ, ctemPointwiseLoss f z (z - (2 * ε) • ξ) * standardGaussianDensity d ξ := by
  unfold gaussianInnerExpectation; rfl

@[simp]
lemma gaussianInnerExpectation_apply (d : ℕ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianInnerExpectation d ε f z =
      ∫ ξ, ctemPointwiseLoss f z (z - (2 * ε) • ξ) * standardGaussianDensity d ξ := by
  unfold gaussianInnerExpectation; rfl

/-- Reduction of the Gaussian inner integral (`eq:appendix-gaussian-reduction`). -/
theorem gaussian_inner_integral_eq (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ z', ctemPointwiseLoss f z z' * gaussianComparisonWeight d ε z z' =
      gaussianInnerExpectation d ε f z :=
  integral_mul_gaussianComparisonWeight d hε z (ctemPointwiseLoss f z)

/-- Continuous-space Gaussian CTEM population loss `L_ε^{gauss}(f)`
(`eq:appendix-gaussian-loss`). -/
noncomputable def continuousGaussianLoss (d : ℕ) (ε : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ z, ρ z * gaussianInnerExpectation d ε f z

lemma continuousGaussianLoss_def (d : ℕ) (ε : ℝ) (ρ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousGaussianLoss d ε ρ f = ∫ z, ρ z * gaussianInnerExpectation d ε f z := by
  unfold continuousGaussianLoss; rfl

/-- Equivalence of `continuousGaussianLoss` with `sampleObjective` under product integrability. -/
theorem continuousGaussianLoss_eq_sampleObjective (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {ρ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      sampleIntegrand ρ (gaussianComparisonWeight d ε) f p.1 p.2)
      (volume.prod volume)) :
    continuousGaussianLoss d ε ρ f =
      sampleObjective volume ρ (gaussianComparisonWeight d ε) f := by
  rw [sampleObjective_def, integral_prod _ hInt, continuousGaussianLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [sampleIntegrand_apply, integral_mul_const, gaussian_inner_integral_eq d hε f z,
    mul_comm (ρ z)]

/-- Empirical mini-batch Gaussian CTEM training loss (`eq:continuous-training-losses`). -/
noncomputable def empiricalGaussianLoss {d B M : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (ξ : Fin B → Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / ((B : ℝ) * (M : ℝ))) *
    ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (z b - (2 * ε) • ξ b m)

lemma empiricalGaussianLoss_def {d B M : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (ξ : Fin B → Fin M → EuclideanSpace ℝ (Fin d)) :
    empiricalGaussianLoss ε f z ξ =
      (1 / ((B : ℝ) * (M : ℝ))) *
        ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (z b - (2 * ε) • ξ b m) := by
  unfold empiricalGaussianLoss; rfl

@[simp]
lemma empiricalGaussianLoss_apply {d B M : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (ξ : Fin B → Fin M → EuclideanSpace ℝ (Fin d)) :
    empiricalGaussianLoss ε f z ξ =
      (1 / ((B : ℝ) * (M : ℝ))) *
        ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (z b - (2 * ε) • ξ b m) := by
  unfold empiricalGaussianLoss; rfl

theorem empiricalGaussianLoss_nonneg {d B M : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (ξ : Fin B → Fin M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalGaussianLoss ε f z ξ := by
  rw [empiricalGaussianLoss_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun m _ ↦ ctemPointwiseLoss_nonneg _ _ _)

theorem empiricalGaussianLoss_le_four {d B M : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (ξ : Fin B → Fin M → EuclideanSpace ℝ (Fin d)) :
    empiricalGaussianLoss ε f z ξ ≤ 4 := by
  rw [empiricalGaussianLoss_apply]
  have hsum : (∑ b : Fin B, ∑ m : Fin M,
      ctemPointwiseLoss f (z b) (z b - (2 * ε) • ξ b m)) ≤ (B : ℝ) * (M : ℝ) * 4 := by
    calc
      (∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (z b - (2 * ε) • ξ b m))
        ≤ ∑ _b : Fin B, ∑ _m : Fin M, (4 : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun m _ ↦ ctemPointwiseLoss_le_four _ _ _
      _ = (B : ℝ) * (M : ℝ) * 4 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  by_cases hBM : (B : ℝ) * (M : ℝ) = 0
  · simp [hBM]
  · have hpos : 0 < (B : ℝ) * (M : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hBM)
    calc
      (1 / ((B : ℝ) * (M : ℝ))) *
          ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (z b - (2 * ε) • ξ b m)
        ≤ (1 / ((B : ℝ) * (M : ℝ))) * ((B : ℝ) * (M : ℝ) * 4) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 := by field_simp [hpos.ne']; exact div_self hpos.ne'

end Gaussian

section Spherical

/-- Normalized uniform surface probability measure `Unif(𝕊^{d-1})` on the unit sphere in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sphericalUniformMeasure (d : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.ofReal ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

lemma sphericalUniformMeasure_def (d : ℕ) :
    sphericalUniformMeasure d =
      ENNReal.ofReal ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  unfold sphericalUniformMeasure; rfl

/-- For `d ≥ 1`, `sphericalUniformMeasure d` is a probability measure. -/
instance isProbabilityMeasure_sphericalUniformMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (sphericalUniformMeasure d) where
  measure_univ := by
    have hfin : Nonempty (Fin d) := ⟨0, NeZero.pos d⟩
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    have hne : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≠ 0 :=
      Measure.toSphere_ne_zero volume
    have huniv_ne_zero : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ ≠ 0 :=
      fun h0 ↦ hne (Measure.measure_univ_eq_zero.mp h0)
    have huniv_ne_top : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ ≠ ⊤ :=
      measure_ne_top _ Set.univ
    have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ :=
      ENNReal.toReal_pos huniv_ne_zero huniv_ne_top
    have hreal : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ =
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal := rfl
    rw [sphericalUniformMeasure_def, smul_apply, smul_eq_mul, hreal]
    conv_lhs => rhs; rw [← ENNReal.ofReal_toReal huniv_ne_top]
    rw [← ENNReal.ofReal_mul (by positivity), ← hreal, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

private def sphereNeg (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨-(u : EuclideanSpace ℝ (Fin d)), by simp [norm_neg, mem_sphere_zero_iff_norm.mp u.2]⟩

private def sphereNegHomeomorph (d : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun := sphereNeg d
  invFun := sphereNeg d
  left_inv u := by ext; simp [sphereNeg]
  right_inv u := by ext; simp [sphereNeg]
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

/-- Antipodal map invariance of `sphericalUniformMeasure d` under `u ↦ -u`. -/
theorem sphericalUniformMeasure_map_neg (d : ℕ) :
    Measure.map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (⟨-(u : EuclideanSpace ℝ (Fin d)),
          by simp [norm_neg, mem_sphere_zero_iff_norm.mp u.2]⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (sphericalUniformMeasure d) =
      sphericalUniformMeasure d := by
  refine Measure.ext fun s hs ↦ ?_
  change Measure.map (sphereNegHomeomorph d) (sphericalUniformMeasure d) s =
    sphericalUniformMeasure d s
  rw [(sphereNegHomeomorph d).measurableEmbedding.map_apply,
    sphericalUniformMeasure_def, smul_apply, smul_apply,
    volume.toSphere_apply' ((sphereNegHomeomorph d).measurable hs),
    volume.toSphere_apply' hs]
  congr 2
  have himg : ((↑) '' (sphereNegHomeomorph d ⁻¹' s) : Set (EuclideanSpace ℝ (Fin d))) =
      (-1 : ℝ) • ((↑) '' s : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set, neg_one_smul]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-(u : EuclideanSpace ℝ (Fin d)), ⟨sphereNegHomeomorph d u, hu, rfl⟩, by simp⟩
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨sphereNegHomeomorph d u, ?_, rfl⟩
      have hinv : sphereNegHomeomorph d (sphereNegHomeomorph d u) = u :=
        (sphereNegHomeomorph d).left_inv u
      rw [hinv]; exact hu
  rw [himg]
  have hcomm : Set.Ioo (0 : ℝ) 1 • ((-1 : ℝ) • ((↑) '' s : Set (EuclideanSpace ℝ (Fin d)))) =
      (-1 : ℝ) • (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set (EuclideanSpace ℝ (Fin d)))) := by
    ext x
    simp only [Set.mem_smul_set]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hxeq⟩
      exact ⟨r • y, ⟨r, hr, y, hy, rfl⟩, by
        dsimp only at hxeq ⊢; rw [smul_smul, mul_comm, ← smul_smul] at hxeq; exact hxeq⟩
    · rintro ⟨_, ⟨r, hr, y, hy, rfl⟩, hxeq⟩
      exact ⟨r, hr, (-1 : ℝ) • y, ⟨y, hy, rfl⟩, by
        dsimp only at hxeq ⊢; rw [smul_smul, mul_comm, ← smul_smul] at hxeq; exact hxeq⟩
  rw [hcomm, volume.addHaar_smul (-1 : ℝ)]
  simp

/-- Antipodal invariance of the uniform spherical measure under `u ↦ -u`. -/
theorem integral_sphericalUniformMeasure_neg (d : ℕ)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    ∫ u, g ⟨-(u : EuclideanSpace ℝ (Fin d)),
        by simp [norm_neg, mem_sphere_zero_iff_norm.mp u.2]⟩ ∂(sphericalUniformMeasure d) =
      ∫ u, g u ∂(sphericalUniformMeasure d) := by
  have hmap : Measure.map (sphereNegHomeomorph d).toMeasurableEquiv (sphericalUniformMeasure d) =
      sphericalUniformMeasure d :=
    sphericalUniformMeasure_map_neg d
  have hcomp := integral_map_equiv (μ := sphericalUniformMeasure d)
    (sphereNegHomeomorph d).toMeasurableEquiv g
  rw [hmap] at hcomp
  exact hcomp.symm

/-- Inner expectation `𝔼_{u ~ Unif(𝕊^{d-1})}[ctemPointwiseLoss f z (z - 2 ε u)]`. -/
noncomputable def sphericalInnerExpectation (d : ℕ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ctemPointwiseLoss f z (z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d)))
      ∂(sphericalUniformMeasure d)

lemma sphericalInnerExpectation_def (d : ℕ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sphericalInnerExpectation d ε f = fun z ↦
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ctemPointwiseLoss f z (z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d)))
          ∂(sphericalUniformMeasure d) := by
  unfold sphericalInnerExpectation; rfl

@[simp]
lemma sphericalInnerExpectation_apply (d : ℕ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    sphericalInnerExpectation d ε f z =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ctemPointwiseLoss f z (z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d)))
          ∂(sphericalUniformMeasure d) := by
  unfold sphericalInnerExpectation; rfl

/-- Continuous-space spherical CTEM population loss `L_ε^{sphere}(f)`
(`eq:appendix-sphere-loss`). -/
noncomputable def continuousSphericalLoss (d : ℕ) (ε : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ z, ρ z * sphericalInnerExpectation d ε f z

lemma continuousSphericalLoss_def (d : ℕ) (ε : ℝ) (ρ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousSphericalLoss d ε ρ f = ∫ z, ρ z * sphericalInnerExpectation d ε f z := by
  unfold continuousSphericalLoss; rfl

private instance isFiniteMeasure_sphericalUniformMeasure (d : ℕ) :
    IsFiniteMeasure (sphericalUniformMeasure d) := by
  refine ⟨?_⟩
  rw [sphericalUniformMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Singular spherical comparison kernel mapping `z` to the pushforward of
`sphericalUniformMeasure d` under `u ↦ z - (2 * ε) • u`
(`eq:omega-continuous-choices`, `eq:appendix-sphere-weight`). -/
noncomputable def sphericalComparisonKernel (d : ℕ) (ε : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun z := (sphericalUniformMeasure d).map
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d)))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        p.1 - (2 * ε) • (p.2 : EuclideanSpace ℝ (Fin d))) := by fun_prop
    have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ((fun q : EuclideanSpace ℝ (Fin d) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          q.1 - (2 * ε) • (q.2 : EuclideanSpace ℝ (Fin d))) ⁻¹' s).indicator
          (fun _ ↦ (1 : ENNReal)) p) :=
      Measurable.indicator measurable_const (hcont.measurable hs)
    have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦
        ((sphericalUniformMeasure d).map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d)))) s) =
        fun z ↦ ∫⁻ u, ((fun q : EuclideanSpace ℝ (Fin d) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          q.1 - (2 * ε) • (q.2 : EuclideanSpace ℝ (Fin d))) ⁻¹' s).indicator
          (fun _ ↦ (1 : ENNReal)) (z, u)
          ∂(sphericalUniformMeasure d) := by
      ext z
      have hcu : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d))) := by fun_prop
      rw [Measure.map_apply hcu hs, ← lintegral_indicator_one (hcu hs)]
      rfl
    rw [hfn]
    exact hmeas.lintegral_prod_right'

lemma sphericalComparisonKernel_apply (d : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    sphericalComparisonKernel d ε z =
      (sphericalUniformMeasure d).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d))) := by
  unfold sphericalComparisonKernel; rfl

instance isMarkovKernel_sphericalComparisonKernel (d : ℕ) [NeZero d] (ε : ℝ) :
    ProbabilityTheory.IsMarkovKernel (sphericalComparisonKernel d ε) where
  isProbabilityMeasure z := by
    rw [sphericalComparisonKernel_apply]
    have hcu : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d))) := by fun_prop
    exact ⟨by rw [Measure.map_apply hcu MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Singular spherical comparison measure `volume ⊗ₘ sphericalComparisonKernel d ε` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` representing
`ω_ε^{sphere}(z, z') dz dz'`. -/
noncomputable def sphericalComparisonMeasure (d : ℕ) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊗ₘ sphericalComparisonKernel d ε

private lemma sphericalComparisonMeasure_apply (d : ℕ) [NeZero d] (ε : ℝ)
    {t : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (ht : MeasurableSet t) :
    sphericalComparisonMeasure d ε t =
      ∫⁻ z : EuclideanSpace ℝ (Fin d),
        ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          t.indicator (fun _ ↦ (1 : ENNReal)) (z, z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d)))
            ∂(sphericalUniformMeasure d) ∂volume := by
  rw [sphericalComparisonMeasure, Measure.compProd_apply ht]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hcu : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d))) := by fun_prop
  rw [sphericalComparisonKernel_apply, Measure.map_apply hcu (measurable_prodMk_left ht),
    ← lintegral_indicator_one (hcu (measurable_prodMk_left ht))]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases h : (z, z - (2 * ε) • (u : EuclideanSpace ℝ (Fin d))) ∈ t <;> simp [h]

/-- The singular spherical comparison measure `sphericalComparisonMeasure d ε` is invariant under
swapping `(z, z')`, combining Lebesgue translation invariance with antipodal symmetry of
`sphericalUniformMeasure d`. -/
theorem sphericalComparisonMeasure_measurePreserving_swap (d : ℕ) [NeZero d] (ε : ℝ) :
    MeasurePreserving Prod.swap
      (sphericalComparisonMeasure d ε) (sphericalComparisonMeasure d ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := Metric.sphere (0 : E) 1
  refine ⟨measurable_swap, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_swap hs]
  have hmeas_swap : Measurable (fun p : E × S ↦
      (Prod.swap ⁻¹' s).indicator (fun _ ↦ (1 : ENNReal))
        (p.1, p.1 - (2 * ε) • (p.2 : E))) :=
    measurable_const.indicator
      ((by fun_prop : Continuous (fun p : E × S ↦
        (p.1, p.1 - (2 * ε) • (p.2 : E)))).measurable (measurable_swap hs))
  have hswap1 : sphericalComparisonMeasure d ε (Prod.swap ⁻¹' s) =
      ∫⁻ u : S, ∫⁻ z : E, s.indicator (fun _ ↦ (1 : ENNReal))
        (z - (2 * ε) • (u : E), z) ∂volume ∂(sphericalUniformMeasure d) := by
    rw [sphericalComparisonMeasure_apply d ε (measurable_swap hs),
      lintegral_lintegral_swap hmeas_swap.aemeasurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases h : (z - (2 * ε) • (u : E), z) ∈ s <;> simp [h]
  have htrans : ∀ u : S,
      (∫⁻ z : E, s.indicator (fun _ ↦ (1 : ENNReal)) (z - (2 * ε) • (u : E), z) ∂volume) =
        ∫⁻ z' : E, s.indicator (fun _ ↦ (1 : ENNReal))
          (z', z' + (2 * ε) • (u : E)) ∂volume := by
    intro u
    have hsub := lintegral_sub_right_eq_self (μ := (volume : Measure E))
      (fun z' ↦ s.indicator (fun _ ↦ (1 : ENNReal)) (z', z' + (2 * ε) • (u : E)))
      ((2 * ε) • (u : E))
    simpa only [sub_add_cancel] using hsub
  have hneg_map :
      (∫⁻ u : S, ∫⁻ z' : E, s.indicator (fun _ ↦ (1 : ENNReal))
          (z', z' + (2 * ε) • (u : E)) ∂volume ∂(sphericalUniformMeasure d)) =
        ∫⁻ u : S, ∫⁻ z' : E, s.indicator (fun _ ↦ (1 : ENNReal))
          (z', z' - (2 * ε) • (u : E)) ∂volume ∂(sphericalUniformMeasure d) := by
    let negS : S → S := fun u ↦
      ⟨-(u : E), mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩
    have hneg_meas : Measurable negS := by fun_prop
    have hbody_meas : Measurable (fun u : S ↦
        ∫⁻ z' : E, s.indicator (fun _ ↦ (1 : ENNReal))
          (z', z' - (2 * ε) • (u : E)) ∂volume) := by
      have hm : Measurable (fun p : S × E ↦ s.indicator (fun _ ↦ (1 : ENNReal))
          (p.2, p.2 - (2 * ε) • (p.1 : E))) :=
        measurable_const.indicator
          ((by fun_prop : Continuous (fun p : S × E ↦
            (p.2, p.2 - (2 * ε) • (p.1 : E)))).measurable hs)
      exact hm.lintegral_prod_right'
    have hmap_eq := lintegral_map hbody_meas hneg_meas (μ := sphericalUniformMeasure d)
    rw [sphericalUniformMeasure_map_neg d] at hmap_eq
    refine (lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)).trans hmap_eq.symm
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
    have hpt : z' + (2 * ε) • (u : E) = z' - (2 * ε) • (negS u : E) := by
      simp [negS, smul_neg, sub_neg_eq_add]
    dsimp only
    rw [hpt]
  have hmeas_orig : Measurable (fun p : E × S ↦
      s.indicator (fun _ ↦ (1 : ENNReal)) (p.1, p.1 - (2 * ε) • (p.2 : E))) :=
    measurable_const.indicator
      ((by fun_prop : Continuous (fun p : E × S ↦
        (p.1, p.1 - (2 * ε) • (p.2 : E)))).measurable hs)
  rw [hswap1]
  simp_rw [htrans]
  rw [hneg_map, ← lintegral_lintegral_swap hmeas_orig.aemeasurable,
    sphericalComparisonMeasure_apply d ε hs]

private lemma integrable_fst_sphericalComparisonMeasure (d : ℕ) [NeZero d] (ε : ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Measurable ρ) (hint : Integrable ρ volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ρ p.1)
      (sphericalComparisonMeasure d ε) := by
  rw [sphericalComparisonMeasure]
  refine (Measure.integrable_compProd_iff (f := fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ ρ p.1)
      (hρ.comp measurable_fst).aestronglyMeasurable).mpr ?_
  refine ⟨Filter.Eventually.of_forall fun z ↦ integrable_const (ρ z), ?_⟩
  simpa [integral_const, measureReal_def, measure_univ, smul_eq_mul] using hint.norm

/-- `continuousSphericalLoss` coincides with `sampleObjectiveOn` against the singular spherical
comparison measure `sphericalComparisonMeasure d ε`. -/
theorem continuousSphericalLoss_eq_sampleObjectiveOn (d : ℕ) [NeZero d] (ε : ℝ)
    {ρ f : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Measurable ρ) (hf : Measurable f)
    (hint : Integrable ρ volume) :
    continuousSphericalLoss d ε ρ f =
      sampleObjectiveOn (sphericalComparisonMeasure d ε) ρ f := by
  let E := EuclideanSpace ℝ (Fin d)
  have htanh : Measurable Real.tanh := by
    have h : Real.tanh = fun x ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
      funext Real.tanh_eq
    rw [h]
    exact (Real.measurable_exp.sub (Real.measurable_exp.comp measurable_neg)).div
      (Real.measurable_exp.add (Real.measurable_exp.comp measurable_neg))
  have hmeas_sample : Measurable (fun p : E × E ↦ sampleIntegrandOn ρ f p.1 p.2) := by
    simp only [sampleIntegrandOn_def, ctemPointwiseLoss_apply, modelTransform_apply]
    exact (((htanh.comp (((hf.comp measurable_fst).sub
      (hf.comp measurable_snd)).div_const 2)).sub measurable_const).pow_const 2).mul
      (hρ.comp measurable_fst)
  have hint_sample : Integrable (fun p : E × E ↦ sampleIntegrandOn ρ f p.1 p.2)
      (sphericalComparisonMeasure d ε) := by
    refine Integrable.mono'
      ((integrable_fst_sphericalComparisonMeasure d ε hρ hint).norm.const_mul 4)
      hmeas_sample.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [sampleIntegrandOn_apply, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (ctemPointwiseLoss_nonneg f p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (ctemPointwiseLoss_le_four f p.1 p.2) (norm_nonneg (ρ p.1))
  rw [sampleObjectiveOn_def, sphericalComparisonMeasure, Measure.integral_compProd hint_sample,
    continuousSphericalLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [sampleIntegrandOn_apply, integral_mul_const]
  rw [mul_comm (∫ z', ctemPointwiseLoss f z z' ∂(sphericalComparisonKernel d ε z)) (ρ z)]
  congr 1
  have hcu : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ z - (2 * ε) • (u : E)) := by fun_prop
  have hloss_meas : Measurable (fun z' : E ↦ ctemPointwiseLoss f z z') := by
    simp only [ctemPointwiseLoss_apply, modelTransform_apply]
    exact ((htanh.comp ((measurable_const.sub hf).div_const 2)).sub
      measurable_const).pow_const 2
  rw [sphericalComparisonKernel_apply,
    integral_map hcu.aemeasurable hloss_meas.aestronglyMeasurable,
    sphericalInnerExpectation_apply]

/-- **Singular-measure Theorem 1 for spherical CTEM**: under `d ≥ 1`, measurable non-negative
integrable density `ρ`, and measurable `f`, the singular spherical oracle objective equals
`2 * continuousSphericalLoss d ε ρ f + oracleObjectiveShiftOn (sphericalComparisonMeasure d ε) ρ`.
-/
theorem continuous_spherical_ctem_objective (d : ℕ) [NeZero d] (ε : ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : Measurable ρ) (hf : Measurable f) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hint : Integrable ρ volume) :
    oracleObjectiveOn (sphericalComparisonMeasure d ε) ρ f =
      2 * continuousSphericalLoss d ε ρ f +
        oracleObjectiveShiftOn (sphericalComparisonMeasure d ε) ρ := by
  rw [continuousSphericalLoss_eq_sampleObjectiveOn d ε hρ hf hint]
  exact computable_ctem_objectiveOn (sphericalComparisonMeasure_measurePreserving_swap d ε)
    f hρ hf hρ_nonneg (integrable_fst_sphericalComparisonMeasure d ε hρ hint)

/-- Minimizing the singular spherical oracle objective is equivalent to minimizing
`continuousSphericalLoss`. -/
theorem continuous_spherical_minimizer_iff (d : ℕ) [NeZero d] (ε : ℝ)
    {ρ f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Measurable ρ) (hf : Measurable f) (hg : Measurable g)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hint : Integrable ρ volume) :
    oracleObjectiveOn (sphericalComparisonMeasure d ε) ρ f ≤
        oracleObjectiveOn (sphericalComparisonMeasure d ε) ρ g ↔
      continuousSphericalLoss d ε ρ f ≤ continuousSphericalLoss d ε ρ g := by
  rw [continuous_spherical_ctem_objective d ε f hρ hf hρ_nonneg hint,
    continuous_spherical_ctem_objective d ε g hρ hg hρ_nonneg hint]
  constructor <;> intro h <;> linarith

/-- Zero-loss characterization for the singular spherical oracle objective under `volume`-a.e.
strictly positive density `ρ`. -/
theorem continuous_spherical_oracleObjective_eq_zero_iff (d : ℕ) [NeZero d] (ε : ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : Measurable ρ) (hf : Measurable f) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_pos_ae : ∀ᵐ z ∂volume, 0 < ρ z) (hint : Integrable ρ volume) :
    oracleObjectiveOn (sphericalComparisonMeasure d ε) ρ f = 0 ↔
      ∀ᵐ p ∂(sphericalComparisonMeasure d ε),
        f p.1 - Real.log (ρ p.1) = f p.2 - Real.log (ρ p.2) := by
  have hpos : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      ∂(sphericalComparisonMeasure d ε), 0 < ρ p.1 :=
    Measure.ae_compProd_of_ae_fst (sphericalComparisonKernel d ε)
      (measurableSet_lt measurable_const hρ) hρ_pos_ae
  exact oracleObjectiveOn_eq_zero_iff_ae (sphericalComparisonMeasure_measurePreserving_swap d ε)
    f hρ hf hρ_nonneg hpos (integrable_fst_sphericalComparisonMeasure d ε hρ hint)

/-- Empirical mini-batch spherical CTEM training loss (`eq:continuous-training-losses`). -/
noncomputable def empiricalSphericalLoss {d B M : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (u : Fin B → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  (1 / ((B : ℝ) * (M : ℝ))) *
    ∑ b : Fin B, ∑ m : Fin M,
      ctemPointwiseLoss f (z b) (z b - (2 * ε) • (u b m : EuclideanSpace ℝ (Fin d)))

lemma empiricalSphericalLoss_def {d B M : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (u : Fin B → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    empiricalSphericalLoss ε f z u =
      (1 / ((B : ℝ) * (M : ℝ))) *
        ∑ b : Fin B, ∑ m : Fin M,
          ctemPointwiseLoss f (z b) (z b - (2 * ε) • (u b m : EuclideanSpace ℝ (Fin d))) := by
  unfold empiricalSphericalLoss; rfl

@[simp]
lemma empiricalSphericalLoss_apply {d B M : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (u : Fin B → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    empiricalSphericalLoss ε f z u =
      (1 / ((B : ℝ) * (M : ℝ))) *
        ∑ b : Fin B, ∑ m : Fin M,
          ctemPointwiseLoss f (z b) (z b - (2 * ε) • (u b m : EuclideanSpace ℝ (Fin d))) := by
  unfold empiricalSphericalLoss; rfl

theorem empiricalSphericalLoss_nonneg {d B M : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (u : Fin B → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ empiricalSphericalLoss ε f z u := by
  rw [empiricalSphericalLoss_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun m _ ↦ ctemPointwiseLoss_nonneg _ _ _)

theorem empiricalSphericalLoss_le_four {d B M : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin B → EuclideanSpace ℝ (Fin d))
    (u : Fin B → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    empiricalSphericalLoss ε f z u ≤ 4 := by
  rw [empiricalSphericalLoss_apply]
  have hsum : (∑ b : Fin B, ∑ m : Fin M,
      ctemPointwiseLoss f (z b) (z b - (2 * ε) • (u b m : EuclideanSpace ℝ (Fin d)))) ≤
      (B : ℝ) * (M : ℝ) * 4 := by
    calc
      (∑ b : Fin B, ∑ m : Fin M,
          ctemPointwiseLoss f (z b) (z b - (2 * ε) • (u b m : EuclideanSpace ℝ (Fin d))))
        ≤ ∑ _b : Fin B, ∑ _m : Fin M, (4 : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun m _ ↦ ctemPointwiseLoss_le_four _ _ _
      _ = (B : ℝ) * (M : ℝ) * 4 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  by_cases hBM : (B : ℝ) * (M : ℝ) = 0
  · simp [hBM]
  · have hpos : 0 < (B : ℝ) * (M : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hBM)
    calc
      (1 / ((B : ℝ) * (M : ℝ))) *
          ∑ b : Fin B, ∑ m : Fin M,
            ctemPointwiseLoss f (z b) (z b - (2 * ε) • (u b m : EuclideanSpace ℝ (Fin d)))
        ≤ (1 / ((B : ℝ) * (M : ℝ))) * ((B : ℝ) * (M : ℝ) * 4) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 := by field_simp [hpos.ne']; exact div_self hpos.ne'

/-- Open spherical shell `{z' | 2 * ε - δ < ‖z - z'‖ < 2 * ε + δ}` around `z`. -/
def sphericalShell (d : ℕ) (ε δ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z' | 2 * ε - δ < ‖z - z'‖ ∧ ‖z - z'‖ < 2 * ε + δ}

lemma sphericalShell_def (d : ℕ) (ε δ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    sphericalShell d ε δ z = {z' | 2 * ε - δ < ‖z - z'‖ ∧ ‖z - z'‖ < 2 * ε + δ} := by
  unfold sphericalShell; rfl

/-- Normalized average of `ctemPointwiseLoss f z z'` over `sphericalShell d ε δ z`. -/
noncomputable def sphericalShellAverage (d : ℕ) (ε δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real (sphericalShell d ε δ z))⁻¹ *
    ∫ z' in sphericalShell d ε δ z, ctemPointwiseLoss f z z'

lemma sphericalShellAverage_def (d : ℕ) (ε δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sphericalShellAverage d ε δ f = fun z ↦
      (volume.real (sphericalShell d ε δ z))⁻¹ *
        ∫ z' in sphericalShell d ε δ z, ctemPointwiseLoss f z z' := by
  unfold sphericalShellAverage; rfl

private noncomputable def radialInterval (ε δ : ℝ) : Set (Set.Ioi (0 : ℝ)) :=
  {r | 2 * ε - δ < (r : ℝ) ∧ (r : ℝ) < 2 * ε + δ}

private lemma measurableSet_radialInterval (ε δ : ℝ) : MeasurableSet (radialInterval ε δ) :=
  (measurableSet_Ioo (a := 2 * ε - δ) (b := 2 * ε + δ)).preimage measurable_subtype_coe

private lemma continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]; exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma continuous_ctemPointwiseLoss {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ctemPointwiseLoss f p.1 p.2) := by
  simp only [ctemPointwiseLoss_apply, modelTransform_apply]
  exact ((continuous_tanh.comp
    (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).div_const 2)).sub
    continuous_const).pow 2

private lemma volumeIoiPow_radialInterval_lt_top (n : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Measure.volumeIoiPow n (radialInterval ε δ) < ⊤ := by
  have hsub : radialInterval ε δ ⊆ Set.Iio ⟨2 * ε + δ, Set.mem_Ioi.2 (by positivity)⟩ :=
    fun _ hr ↦ hr.2
  exact lt_of_le_of_lt (measure_mono hsub) (by simp [Measure.volumeIoiPow_apply_Iio])

private lemma volumeIoiPow_real_radialInterval_pos (n : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : δ < 2 * ε) :
    0 < (Measure.volumeIoiPow n).real (radialInterval ε δ) := by
  refine ENNReal.toReal_pos ?_ (volumeIoiPow_radialInterval_lt_top n hε hδ0).ne
  intro h0
  rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_radialInterval ε δ)] at h0
  have hae := (setLIntegral_eq_zero_iff (measurableSet_radialInterval ε δ)
    (measurable_subtype_coe.pow_const n).ennreal_ofReal).mp h0
  have hcomap_ne : (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume)
      (radialInterval ε δ) ≠ 0 := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
    have himg : ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' radialInterval ε δ) =
        Set.Ioo (2 * ε - δ) (2 * ε + δ) := by
      ext t
      simp only [Set.mem_image, radialInterval, Subtype.exists, Set.mem_Ioi,
        exists_and_right, exists_eq_right, Set.mem_Ioo]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1, h2⟩⟩
    rw [himg, Real.volume_Ioo]; simp [ENNReal.ofReal_eq_zero]; linarith
  have hex : ∃ r ∈ radialInterval ε δ, ENNReal.ofReal ((r : ℝ) ^ n) = 0 := by
    by_contra hnot; push Not at hnot
    have hnone : ∀ᵐ r ∂Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume,
        r ∉ radialInterval ε δ := by
      filter_upwards [hae] with r hr hrin; exact hnot r hrin (hr hrin)
    have hset : {a : Set.Ioi (0 : ℝ) | ¬a ∉ radialInterval ε δ} = radialInterval ε δ := by
      ext x; simp
    have hzero := ae_iff.mp hnone; rw [hset] at hzero; exact hcomap_ne hzero
  rcases hex with ⟨r, _, hpow0⟩; rw [ENNReal.ofReal_eq_zero] at hpow0; linarith [pow_pos r.2 n]

private lemma map_subLeft_volume (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    Measure.map (Homeomorph.subLeft z) volume = volume := by
  refine Measure.ext fun s hs ↦ ?_
  rw [(Homeomorph.subLeft z).measurableEmbedding.map_apply]
  have hpre : (Homeomorph.subLeft z) ⁻¹' s = Neg.neg ⁻¹' ((z + ·) ⁻¹' s) := by
    ext x; simp [Homeomorph.subLeft, sub_eq_add_neg]
  have hneg : Measure.map Neg.neg (volume : Measure (EuclideanSpace ℝ (Fin d))) = volume :=
    Measure.map_neg_eq_self volume
  rw [hpre, ← Measure.map_apply measurable_neg (hs.preimage (measurable_const_add z)),
    hneg, measure_preimage_add]

private lemma sphericalShellAverage_eq_radialAverage (d : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : δ < 2 * ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (z : EuclideanSpace ℝ (Fin d)) :
    sphericalShellAverage d ε δ f z =
      ((Measure.volumeIoiPow (d - 1)).real (radialInterval ε δ))⁻¹ *
        ∫ r in radialInterval ε δ,
          sphericalInnerExpectation d ((r : ℝ) / 2) f z ∂(Measure.volumeIoiPow (d - 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A0 : Set E := {x | 2 * ε - δ < ‖x‖ ∧ ‖x‖ < 2 * ε + δ}
  have hA0_sub : A0 ⊆ ({0}ᶜ : Set E) := by
    intro x hx h0; simp only [Set.mem_singleton_iff] at h0; subst h0
    change 2 * ε - δ < ‖(0 : E)‖ ∧ ‖(0 : E)‖ < 2 * ε + δ at hx; rw [norm_zero] at hx; linarith
  have hA0_meas : MeasurableSet A0 :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  let A0c : Set ({0}ᶜ : Set E) := Subtype.val ⁻¹' A0
  have hpre : homeomorphUnitSphereProd E ⁻¹' (Set.univ ×ˢ radialInterval ε δ) = A0c := by
    ext x; simp [A0c, A0, radialInterval, homeomorphUnitSphereProd_apply_snd_coe]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
  have hcomapA0 : (volume.comap (Subtype.val : ({0}ᶜ : Set E) → E)) A0c = volume A0 := by
    rw [hemb.comap_apply, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hA0_sub]
  have hmeas_prod : (volume.comap (Subtype.val : ({0}ᶜ : Set E) → E)) A0c =
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1)))
        (Set.univ ×ˢ radialInterval ε δ) := by
    rw [← hpre, ← hmp.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_radialInterval ε δ)).nullMeasurableSet]
  have hvolA0 : volume.real A0 =
      (volume : Measure E).toSphere.real Set.univ *
        (Measure.volumeIoiPow (d - 1)).real (radialInterval ε δ) := by
    rw [measureReal_def, ← hcomapA0, hmeas_prod, Measure.prod_prod, ENNReal.toReal_mul,
      measureReal_def, measureReal_def]
  have himg_sub : (Homeomorph.subLeft z) ⁻¹' sphericalShell d ε δ z = A0 := by
    ext x
    change (2 * ε - δ < ‖z - (z - x)‖ ∧ ‖z - (z - x)‖ < 2 * ε + δ) ↔
      (2 * ε - δ < ‖x‖ ∧ ‖x‖ < 2 * ε + δ)
    rw [sub_sub_cancel]
  have htrans_vol : volume.real (sphericalShell d ε δ z) = volume.real A0 := by
    conv_lhs =>
      rw [measureReal_def, ← map_subLeft_volume d z,
        (Homeomorph.subLeft z).measurableEmbedding.map_apply, himg_sub]
    rfl
  have htrans_int : (∫ z' in sphericalShell d ε δ z, ctemPointwiseLoss f z z') =
      ∫ x in A0, ctemPointwiseLoss f z (z - x) := by
    have hset := setIntegral_map_equiv (μ := volume) (Homeomorph.subLeft z).toMeasurableEquiv
      (fun z' ↦ ctemPointwiseLoss f z z') (sphericalShell d ε δ z)
    have hmap' : Measure.map (Homeomorph.subLeft z).toMeasurableEquiv volume = volume :=
      map_subLeft_volume d z
    have himg_sub' : ⇑(Homeomorph.subLeft z).toMeasurableEquiv ⁻¹' sphericalShell d ε δ z = A0 :=
      himg_sub
    rw [hmap', himg_sub'] at hset; exact hset
  have hpol_int : (∫ x in A0, ctemPointwiseLoss f z (z - x)) =
      ∫ p in Set.univ ×ˢ radialInterval ε δ,
        ctemPointwiseLoss f z (z - (p.2 : ℝ) • (p.1 : E))
          ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    have hsub_int : (∫ x in A0, ctemPointwiseLoss f z (z - x)) =
        ∫ x in A0c, ctemPointwiseLoss f z (z - (x : E))
          ∂(volume.comap (Subtype.val : ({0}ᶜ : Set E) → E)) := by
      have h1 := hemb.setIntegral_map (μ := volume.comap (Subtype.val : ({0}ᶜ : Set E) → E))
        (fun x : E ↦ ctemPointwiseLoss f z (z - x)) A0c
      rw [Set.preimage_image_eq _ Subtype.coe_injective] at h1
      rw [← h1, hemb.map_comap, Subtype.image_preimage_coe,
        Set.inter_eq_right.mpr hA0_sub, Measure.restrict_restrict hA0_meas,
        Subtype.range_coe, Set.inter_eq_left.mpr hA0_sub]
    have hmp_int := hmp.setIntegral_preimage_emb (homeomorphUnitSphereProd E).measurableEmbedding
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦
        ctemPointwiseLoss f z (z - (p.2 : ℝ) • (p.1 : E)))
      (Set.univ ×ˢ radialInterval ε δ)
    rw [hpre] at hmp_int; rw [hsub_int, ← hmp_int]
    refine setIntegral_congr_fun (hA0_meas.preimage measurable_subtype_coe) fun x _ ↦ ?_
    simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]
  let νR := (Measure.volumeIoiPow (d - 1)).restrict (radialInterval ε δ)
  have hfin_νR : IsFiniteMeasure νR :=
    ⟨by simp [νR, volumeIoiPow_radialInterval_lt_top (d - 1) hε hδ0]⟩
  have hInt_prod : Integrable
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦
        ctemPointwiseLoss f z (z - (p.2 : ℝ) • (p.1 : E)))
      ((volume : Measure E).toSphere.prod νR) := by
    refine Integrable.of_bound ?_ 4 (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact ((continuous_ctemPointwiseLoss hf).comp (continuous_const.prodMk
        (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).smul
          (continuous_subtype_val.comp continuous_fst))))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (ctemPointwiseLoss_nonneg _ _ _)]
      exact ctemPointwiseLoss_le_four _ _ _
  have hrest_prod : ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))).restrict
      (Set.univ ×ˢ radialInterval ε δ) = (volume : Measure E).toSphere.prod νR := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hfub : (∫ p in Set.univ ×ˢ radialInterval ε δ,
      ctemPointwiseLoss f z (z - (p.2 : ℝ) • (p.1 : E))
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1)))) =
      ∫ r in radialInterval ε δ,
        (∫ u : Metric.sphere (0 : E) 1,
          ctemPointwiseLoss f z (z - (r : ℝ) • (u : E)) ∂(volume : Measure E).toSphere)
        ∂(Measure.volumeIoiPow (d - 1)) := by
    rw [hrest_prod, integral_prod_symm _ hInt_prod]
  rw [sphericalShellAverage, htrans_vol, hvolA0, htrans_int, hpol_int, hfub, mul_inv,
    mul_comm ((volume : Measure E).toSphere.real Set.univ)⁻¹, mul_assoc, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun (measurableSet_radialInterval ε δ) fun r _ ↦ ?_
  rw [sphericalInnerExpectation_apply, sphericalUniformMeasure_def, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
  have hr2 : 2 * ((r : ℝ) / 2) = (r : ℝ) := by ring
  simp only [hr2]

/-- Polar-coordinate shell limit (`eq:appendix-fixed-radius-reduction`): for continuous `f` and
`ε > 0`, the normalized average of `ctemPointwiseLoss f z z'` over the thin spherical shell
`2 * ε - δ < ‖z - z'‖ < 2 * ε + δ` converges to `sphericalInnerExpectation d ε f z` as
`δ → 0⁺`. -/
theorem tendsto_sphericalShellAverage (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (z : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun δ ↦ sphericalShellAverage d ε δ f z)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sphericalInnerExpectation d ε f z)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ : ℝ → ℝ := fun t ↦
    ∫ u : Metric.sphere (0 : E) 1,
      ctemPointwiseLoss f z (z - t • (u : E)) ∂(sphericalUniformMeasure d)
  have hΦ_cont : Continuous Φ := by
    refine continuous_of_dominated (bound := fun _ ↦ (4 : ℝ)) ?_ ?_ (integrable_const 4) ?_
    · intro t
      have hid : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ (u : E)) := continuous_subtype_val
      have hconst : Continuous (fun _ : Metric.sphere (0 : E) 1 ↦ t) := continuous_const
      exact ((continuous_ctemPointwiseLoss hf).comp (continuous_const.prodMk
        (continuous_const.sub (hconst.smul hid)))).aestronglyMeasurable
    · intro t
      refine Filter.Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_of_nonneg (ctemPointwiseLoss_nonneg _ _ _)]
      exact ctemPointwiseLoss_le_four _ _ _
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hid : Continuous (fun t : ℝ ↦ t) := continuous_id
      have hconst : Continuous (fun _ : ℝ ↦ (u : E)) := continuous_const
      exact (continuous_ctemPointwiseLoss hf).comp
        (continuous_const.prodMk (continuous_const.sub (hid.smul hconst)))
  have hΦ_2ε : Φ (2 * ε) = sphericalInnerExpectation d ε f z := by
    simp [Φ, sphericalInnerExpectation_apply]
  rw [Metric.tendsto_nhds]
  intro η hη
  rcases Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := 2 * ε)) (η / 2) (half_pos hη) with
    ⟨γ, hγ, hball⟩
  have hmin : 0 < min (2 * ε) γ := lt_min (by positivity) hγ
  filter_upwards [Ioo_mem_nhdsGT hmin] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ2ε : δ < 2 * ε := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδγ : δ < γ := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  rw [sphericalShellAverage_eq_radialAverage d hε hδ0 hδ2ε hf z, ← hΦ_2ε]
  let μR := Measure.volumeIoiPow (d - 1)
  have hμR_pos : 0 < μR.real (radialInterval ε δ) :=
    volumeIoiPow_real_radialInterval_pos (d - 1) hε hδ0 hδ2ε
  have hrew : (∫ r in radialInterval ε δ,
      sphericalInnerExpectation d ((r : ℝ) / 2) f z ∂μR) =
      ∫ r in radialInterval ε δ, Φ (r : ℝ) ∂μR := by
    refine setIntegral_congr_fun (measurableSet_radialInterval ε δ) fun r _ ↦ ?_
    have hr2 : 2 * ((r : ℝ) / 2) = (r : ℝ) := by ring
    simp [Φ, sphericalInnerExpectation_apply, hr2]
  rw [hrew, Real.dist_eq, abs_lt]
  have hbound_pt : ∀ r ∈ radialInterval ε δ,
      Φ (2 * ε) - η / 2 ≤ Φ (r : ℝ) ∧ Φ (r : ℝ) ≤ Φ (2 * ε) + η / 2 := by
    intro r hr
    have hdist : dist (r : ℝ) (2 * ε) < γ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    have hdiff := hball hdist; rw [Real.dist_eq, abs_lt] at hdiff
    exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
  have hIntΦ : IntegrableOn (fun r : Set.Ioi (0 : ℝ) ↦ Φ (r : ℝ)) (radialInterval ε δ) μR := by
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (hΦ_cont.continuousOn (s := Set.Icc 0 (2 * ε + δ))) with ⟨C, hC⟩
    refine IntegrableOn.of_bound (volumeIoiPow_radialInterval_lt_top (d - 1) hε hδ0)
      (hΦ_cont.comp continuous_subtype_val).aestronglyMeasurable C ?_
    rw [ae_restrict_iff' (measurableSet_radialInterval ε δ)]
    refine Filter.Eventually.of_forall fun r hr ↦ hC (r : ℝ) ⟨r.2.le, hr.2.le⟩
  have hlow : (Φ (2 * ε) - η / 2) * μR.real (radialInterval ε δ) ≤
      ∫ r in radialInterval ε δ, Φ (r : ℝ) ∂μR := by
    have hc := setIntegral_const (μ := μR) (s := radialInterval ε δ) (Φ (2 * ε) - η / 2)
    rw [smul_eq_mul, mul_comm (μR.real _)] at hc
    exact hc ▸ setIntegral_mono_on
      (integrableOn_const (hs := (volumeIoiPow_radialInterval_lt_top (d - 1) hε hδ0).ne))
      hIntΦ (measurableSet_radialInterval ε δ) fun r hr ↦ (hbound_pt r hr).1
  have hhigh : (∫ r in radialInterval ε δ, Φ (r : ℝ) ∂μR) ≤
      (Φ (2 * ε) + η / 2) * μR.real (radialInterval ε δ) := by
    have hc := setIntegral_const (μ := μR) (s := radialInterval ε δ) (Φ (2 * ε) + η / 2)
    rw [smul_eq_mul, mul_comm (μR.real _)] at hc
    exact hc ▸ setIntegral_mono_on hIntΦ
      (integrableOn_const (hs := (volumeIoiPow_radialInterval_lt_top (d - 1) hε hδ0).ne))
      (measurableSet_radialInterval ε δ) fun r hr ↦ (hbound_pt r hr).2
  have hdiv1 : Φ (2 * ε) - η / 2 ≤
      (μR.real (radialInterval ε δ))⁻¹ * ∫ r in radialInterval ε δ, Φ (r : ℝ) ∂μR := by
    calc
      Φ (2 * ε) - η / 2 = (μR.real (radialInterval ε δ))⁻¹ *
          ((Φ (2 * ε) - η / 2) * μR.real (radialInterval ε δ)) := by field_simp [hμR_pos.ne']
      _ ≤ (μR.real (radialInterval ε δ))⁻¹ * ∫ r in radialInterval ε δ, Φ (r : ℝ) ∂μR :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
  have hdiv2 : (μR.real (radialInterval ε δ))⁻¹ * ∫ r in radialInterval ε δ, Φ (r : ℝ) ∂μR ≤
      Φ (2 * ε) + η / 2 := by
    calc
      (μR.real (radialInterval ε δ))⁻¹ * ∫ r in radialInterval ε δ, Φ (r : ℝ) ∂μR
        ≤ (μR.real (radialInterval ε δ))⁻¹ *
            ((Φ (2 * ε) + η / 2) * μR.real (radialInterval ε δ)) :=
          mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = Φ (2 * ε) + η / 2 := by field_simp [hμR_pos.ne']
  constructor <;> linarith

end Spherical

section ScaleComparison

/-- Every fixed-radius spherical perturbation `(2 * ε) • u` has squared Euclidean norm `4 * ε²`
(`app:gauss-vs-sphere`). -/
theorem spherical_perturbation_sq_norm (d : ℕ) (ε : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖(2 * ε) • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 4 * ε ^ 2 := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]; ring

/-- The expected squared Euclidean norm of a Gaussian perturbation `(2 * ε) • ξ` with
`ξ ~ N(0, I_d)` equals `4 * ε² * d` (`app:gauss-vs-sphere`). -/
theorem gaussian_perturbation_expected_sq_norm (d : ℕ) (ε : ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖(2 * ε) • ξ‖ ^ 2 * standardGaussianDensity d ξ =
      4 * ε ^ 2 * d := by
  have hfactor : (∫ ξ : EuclideanSpace ℝ (Fin d),
      ‖(2 * ε) • ξ‖ ^ 2 * standardGaussianDensity d ξ) =
      4 * ε ^ 2 * ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 * standardGaussianDensity d ξ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hfactor]
  congr 1
  let emb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hpi : (∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 * standardGaussianDensity d ξ) =
      ∫ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) * ∏ j : Fin d, stdNormal1D (x j) := by
    rw [← hmp.integral_comp emb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [EuclideanSpace.norm_sq_eq, standardGaussianDensity_eq_prod]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hpi]
  have hrew_coord : ∀ i : Fin d, ∀ x : Fin d → ℝ,
      (x i) ^ 2 * ∏ j : Fin d, stdNormal1D (x j) =
        ∏ j : Fin d, (if j = i then (x j) ^ 2 * stdNormal1D (x j) else stdNormal1D (x j)) := by
    intro i x
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ if j = i then (x j) ^ 2 * stdNormal1D (x j) else stdNormal1D (x j))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        (if j = i then (x j) ^ 2 * stdNormal1D (x j) else stdNormal1D (x j))) =
        ∏ j ∈ Finset.univ.erase i, stdNormal1D (x j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [hrest, mul_assoc ((x i) ^ 2), mul_comm ((x i) ^ 2),
      Finset.mul_prod_erase Finset.univ (fun j ↦ stdNormal1D (x j)) (Finset.mem_univ i)]
    exact mul_comm _ _
  have hterm_int : ∀ i : Fin d, Integrable
      (fun x : Fin d → ℝ ↦ (x i) ^ 2 * ∏ j : Fin d, stdNormal1D (x j)) := by
    intro i
    have hprod : Integrable (fun x : Fin d → ℝ ↦
        ∏ j : Fin d, (if j = i then (x j) ^ 2 * stdNormal1D (x j) else stdNormal1D (x j))) := by
      have hpi_vol : (volume : Measure (Fin d → ℝ)) =
          Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := volume_pi
      rw [hpi_vol]
      refine Integrable.fintype_prod
        (f := fun j (t : ℝ) ↦ if j = i then t ^ 2 * stdNormal1D t else stdNormal1D t) fun j ↦ ?_
      split_ifs
      · have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (-1 : ℝ) < 2)).const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2))
        exact h.congr (Filter.Eventually.of_forall fun t ↦ by
          dsimp [stdNormal1D]; norm_cast; ring_nf)
      · exact integrable_stdNormal1D
    exact hprod.congr (Filter.Eventually.of_forall fun x ↦ (hrew_coord i x).symm)
  have hsum_int : ∀ s : Finset (Fin d), Integrable
      (fun x : Fin d → ℝ ↦ ∑ i ∈ s, (x i) ^ 2 * ∏ j : Fin d, stdNormal1D (x j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero _ _ _
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm_int a).add ih
  have hlin : ∀ s : Finset (Fin d),
      (∫ x : Fin d → ℝ, ∑ i ∈ s, (x i) ^ 2 * ∏ j : Fin d, stdNormal1D (x j)) =
        ∑ i ∈ s, ∫ x : Fin d → ℝ, (x i) ^ 2 * ∏ j : Fin d, stdNormal1D (x j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hterm_int a) (hsum_int s), ih]
  have hsum_rew : (∫ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) * ∏ j : Fin d, stdNormal1D (x j)) =
      ∑ i : Fin d, ∫ x : Fin d → ℝ, (x i) ^ 2 * ∏ j : Fin d, stdNormal1D (x j) := by
    have h1 : (fun x : Fin d → ℝ ↦ (∑ i : Fin d, (x i) ^ 2) * ∏ j : Fin d, stdNormal1D (x j)) =
        fun x : Fin d → ℝ ↦ ∑ i : Fin d, (x i) ^ 2 * ∏ j : Fin d, stdNormal1D (x j) := by
      ext x; exact Finset.sum_mul _ _ _
    rw [h1]
    exact hlin Finset.univ
  rw [hsum_rew]
  have heach : ∀ i : Fin d,
      (∫ x : Fin d → ℝ, (x i) ^ 2 * ∏ j : Fin d, stdNormal1D (x j)) = 1 := by
    intro i
    simp_rw [hrew_coord i]
    rw [integral_fintype_prod_volume_eq_prod
      (fun j (t : ℝ) ↦ if j = i then t ^ 2 * stdNormal1D t else stdNormal1D t),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ ∫ t : ℝ, if j = i then t ^ 2 * stdNormal1D t else stdNormal1D t)
        (Finset.mem_univ i)]
    simp only [↓reduceIte, integral_sq_mul_stdNormal1D, one_mul]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hne, integral_stdNormal1D]
  simp [heach]

end ScaleComparison

end Papers.arxiv_2605_09085
