module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16976.IntervalsAndTests

import PaperLib.Statistics.Asymptotic.SalicruTest
import PaperLib.Statistics.HypothesisTesting.StudentT
import PaperLib.Statistics.Sufficiency.GaussianCompleteness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.StudentT.ChiSquared
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Exact UMPU Optimality of the Two-Sided Student-`t` Test

Exact uniformly most powerful unbiased (UMPU) optimality of the two-sided Student-`t` test
`twoSidedTTest` for `H₀ : θ = θ₀` against `H₁ : θ ≠ θ₀` with unknown nuisance scale `α > 0`
(Corollary 3.13(i), `arXiv:2609.16976`).

## Main declarations

* `Papers.arxiv_2609_16976.isUMPU_twoSidedTTest_modelLaw`: exact UMPU optimality of
  `twoSidedTTest h H N θ₀ β` (Corollary 3.13).

## Source correspondence

* Corollary 3.13 (`manuscript.tex:756–778`): `isUMPU_twoSidedTTest_modelLaw`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section UMPUProof

private lemma nat_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  linarith

private lemma isProbabilityMeasure_modelLaw (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (θ α : ℝ) : IsProbabilityMeasure (modelLaw h H N θ α) := by
  rw [modelLaw_def]; infer_instance

private lemma whitenInv_det_ne_zero {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    ((CFC.sqrt (mmfbmCovMatrix h H N))⁻¹).det ≠ 0 := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hsq : (CFC.sqrt (mmfbmCovMatrix h H N)).det = √(mmfbmCovMatrix h H N).det := by
    simpa using hΓ.posSemidef.det_sqrt
  have hdet_pos : 0 < (CFC.sqrt (mmfbmCovMatrix h H N)).det := by
    rw [hsq]; exact Real.sqrt_pos.mpr hΓ.det_pos
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero hdet_pos.ne'

private noncomputable def whitenShiftEquiv {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ₀ : ℝ) :
    EuclideanSpace ℝ (Fin N) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
  let Wcle := Matrix.toEuclideanCLE ((CFC.sqrt (mmfbmCovMatrix h H N))⁻¹)
    (whitenInv_det_ne_zero hh hm hH N)
  { toFun := fun z ↦ Wcle (z - θ₀ • obsTimeLp h N)
    invFun := fun y ↦ Wcle.symm y + θ₀ • obsTimeLp h N
    left_inv := fun z ↦ by simp
    right_inv := fun y ↦ by simp
    measurable_toFun := (Wcle.continuous.comp (continuous_id.sub continuous_const)).measurable
    measurable_invFun := (Wcle.symm.continuous.add continuous_const).measurable }

private lemma whitenShiftEquiv_apply {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    whitenShiftEquiv hh hm hH N θ₀ z = whitenMap h H N (z - θ₀ • obsTimeLp h N) := by
  simp [whitenShiftEquiv, whitenMap_def, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]

private lemma map_whitenShiftEquiv_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ θ α : ℝ) :
    (modelLaw h H N θ α).map (whitenShiftEquiv hh hm hH N θ₀) =
      multivariateGaussian (((θ - θ₀) * Real.sqrt (infoScalar h H N)) • canonUnitVec h H N)
        (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  have hw := hasLaw_whitenMap_modelLaw hh hm hH hN θ α
  have hobs : whitenMap h H N (obsTimeLp h N) =
    Real.sqrt (infoScalar h H N) • canonUnitVec h H N := by
    rw [canonUnitVec_def, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd).ne', one_smul]
  have hcomp : (whitenShiftEquiv hh hm hH N θ₀ :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      (fun v ↦ -(θ₀ * Real.sqrt (infoScalar h H N)) • canonUnitVec h H N + (1 : ℝ) • v) ∘
        whitenMap h H N := by
    ext z i
    simp only [Function.comp_apply, whitenShiftEquiv_apply, map_sub, map_smul, hobs,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hm1 : Measurable (fun v : EuclideanSpace ℝ (Fin N) ↦
      -(θ₀ * Real.sqrt (infoScalar h H N)) • canonUnitVec h H N + (1 : ℝ) • v) := by fun_prop
  rw [hcomp, ← Measure.map_map hm1 (whitenMap h H N).continuous.measurable, hw.map_eq,
    TauCeti.Probability.map_add_smul_multivariateGaussian _
      (Matrix.PosDef.one.posSemidef.smul (sq_nonneg α))]
  congr 1
  · ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp

private lemma canonIsoLaw_zero_eq_map_smul (N : ℕ) (α : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin N))).map (fun x ↦ α • x) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N)) (Matrix.PosDef.one.posSemidef)
    (0 : EuclideanSpace ℝ (Fin N)) α
  simp only [smul_zero, add_zero, zero_add, multivariateGaussian_zero_one] at h
  exact h.symm

private lemma canonIsoLaw_zero_map_neg (N : ℕ) (α : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
        (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))).map (fun y ↦ -y) =
      multivariateGaussian 0 (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N)) (Matrix.PosDef.one.posSemidef.smul (sq_nonneg α))
    (0 : EuclideanSpace ℝ (Fin N)) (-1)
  have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ (0 : EuclideanSpace ℝ (Fin N)) + (-1 : ℝ) • y) =
      fun y ↦ -y := by ext y; simp
  rw [hfun] at h
  simpa using h

private lemma canonIsoLaw_eq_withDensity {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) (ha : ‖a‖ = 1)
    (μ : ℝ) {α : ℝ} (hα : 0 < α) :
    multivariateGaussian (μ • a) (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      (multivariateGaussian 0 (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp ((μ / α ^ 2) * ⟪a, y⟫ - μ ^ 2 / (2 * α ^ 2)))) := by
  have hS : (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hα)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS (μ • a),
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    ← withDensity_mul _ (measurable_multivariateGaussianPDF 0 _)
      ((by fun_prop : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
        Real.exp ((μ / α ^ 2) * ⟪a, y⟫ - μ ^ 2 / (2 * α ^ 2)))).ennreal_ofReal)]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hinv : (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = (α ^ 2)⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hα).ne', one_smul]
  have hquad (v : EuclideanSpace ℝ (Fin N)) :
      ⟪v, (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.toEuclideanLin v⟫ =
        (α ^ 2)⁻¹ * ‖v‖ ^ 2 := by
    have hlin : ((α ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)).toEuclideanLin v =
        (α ^ 2)⁻¹ • v := by
      ext i; simp
    rw [hinv, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_sub : ‖y - μ • a‖ ^ 2 = ‖y‖ ^ 2 - 2 * μ * ⟪a, y⟫ + μ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, one_pow, mul_one,
      real_inner_comm y a]
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, hquad (y - μ • a), hquad y, hnorm_sub]
  have hexp_eq :
      Real.exp (-((α ^ 2)⁻¹ * (‖y‖ ^ 2 - 2 * μ * ⟪a, y⟫ + μ ^ 2)) / 2) =
        Real.exp (-((α ^ 2)⁻¹ * ‖y‖ ^ 2) / 2) *
          Real.exp (μ / α ^ 2 * ⟪a, y⟫ - μ ^ 2 / (2 * α ^ 2)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hα.ne']; ring
  rw [hexp_eq]; ring

private lemma integrable_norm_mul_exp_norm_gaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsGaussian ν] (M : ℝ) :
    Integrable (fun y : E ↦ (1 + ‖y‖) * Real.exp (M * ‖y‖)) ν := by
  obtain ⟨C, hC, hC_int⟩ := IsGaussian.exists_integrable_exp_sq ν
  have hbound : ∀ y : E, ‖(1 + ‖y‖) * Real.exp (M * ‖y‖)‖ ≤
      Real.exp ((1 + |M|) ^ 2 / (4 * C)) * Real.exp (C * ‖y‖ ^ 2) := fun y ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 1 + ‖y‖ ≤ Real.exp ‖y‖ := by linarith [Real.add_one_le_exp ‖y‖]
    have h2 : Real.exp (M * ‖y‖) ≤ Real.exp (|M| * ‖y‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg y))
    have h3 : (1 + ‖y‖) * Real.exp (M * ‖y‖) ≤ Real.exp ((1 + |M|) * ‖y‖) :=
      (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    have h4 : (1 + |M|) * ‖y‖ ≤ (1 + |M|) ^ 2 / (4 * C) + C * ‖y‖ ^ 2 := by
      have hdiv : 0 ≤ (2 * C * ‖y‖ - (1 + |M|)) ^ 2 / (4 * C) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith [show (2 * C * ‖y‖ - (1 + |M|)) ^ 2 / (4 * C) =
        (1 + |M|) ^ 2 / (4 * C) + C * ‖y‖ ^ 2 - (1 + |M|) * ‖y‖ by field_simp [hC.ne']; ring]
    exact h3.trans ((Real.exp_le_exp.mpr h4).trans_eq (Real.exp_add _ _))
  exact (hC_int.const_mul _).mono' (by fun_prop) (ae_of_all _ hbound)

private lemma canon_null_ortho_integral_eq_zero {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ₀ β : ℝ)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : IsRandomizedTest φ)
    (hle : ∀ α : ℝ, 0 < α → testPower φ (modelLaw h H N θ₀ α) ≤ β)
    (hunb : ∀ θ α : ℝ, θ ≠ θ₀ → 0 < α → β ≤ testPower φ (modelLaw h H N θ α))
    {α : ℝ} (hα : 0 < α) :
    let e := whitenShiftEquiv hh hm hH N θ₀
    let Φ := fun y : EuclideanSpace ℝ (Fin N) ↦ φ (e.symm y)
    let Q₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
      (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))
    ∫ y, Φ y ∂Q₀ = β ∧ ∫ y, ⟪canonUnitVec h H N, y⟫ * Φ y ∂Q₀ = 0 := by
  intro e Φ Q₀
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH (by omega)
  have ha1 : ‖canonUnitVec h H N‖ = 1 := norm_canonUnitVec hh hm hH (by omega)
  have hΦ_meas : Measurable Φ := hφ.measurable.comp e.symm.measurable
  have hΦ_Icc : ∀ y, Φ y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ hφ.mem_Icc _
  have hpow_eq (θ : ℝ) : testPower φ (modelLaw h H N θ α) =
      Real.exp (-(((θ - θ₀) * Real.sqrt (infoScalar h H N)) ^ 2) / (2 * α ^ 2)) *
        ∫ y, Φ y * Real.exp
          ((((θ - θ₀) * Real.sqrt (infoScalar h H N)) / α ^ 2) * ⟪canonUnitVec h H N, y⟫)
          ∂Q₀ := by
    have hcomp : φ = Φ ∘ e := by
      ext z; dsimp only [Φ, Function.comp_apply]; rw [e.symm_apply_apply]
    rw [testPower_def, hcomp]
    simp_rw [Function.comp_apply]
    rw [← integral_map e.measurable.aemeasurable hΦ_meas.aestronglyMeasurable,
      map_whitenShiftEquiv_modelLaw hh hm hH (by omega),
      canonIsoLaw_eq_withDensity (canonUnitVec h H N) ha1 _ hα]
    have hm_dens : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
        Real.exp (((θ - θ₀) * Real.sqrt (infoScalar h H N)) / α ^ 2 *
          ⟪canonUnitVec h H N, y⟫ -
          ((θ - θ₀) * Real.sqrt (infoScalar h H N)) ^ 2 / (2 * α ^ 2))) :=
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.inner continuous_id)).sub
          continuous_const)).measurable
    rw [← testPower_def Φ, testPower_withDensity_ofReal Q₀ hm_dens
      (fun _ ↦ (Real.exp_pos _).le) Φ]
    have hexp_split (y : EuclideanSpace ℝ (Fin N)) :
        Φ y * Real.exp (((θ - θ₀) * Real.sqrt (infoScalar h H N)) / α ^ 2 *
            ⟪canonUnitVec h H N, y⟫ -
            ((θ - θ₀) * Real.sqrt (infoScalar h H N)) ^ 2 / (2 * α ^ 2)) =
          Real.exp (-(((θ - θ₀) * Real.sqrt (infoScalar h H N)) ^ 2) / (2 * α ^ 2)) *
            (Φ y * Real.exp (((θ - θ₀) * Real.sqrt (infoScalar h H N)) / α ^ 2 *
              ⟪canonUnitVec h H N, y⟫)) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring_nf
    simp_rw [hexp_split, integral_const_mul]
  let G : ℝ → ℝ := fun t ↦ ∫ y, Φ y * Real.exp (t * ⟪canonUnitVec h H N, y⟫) ∂Q₀
  let F : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun t y ↦ Φ y * Real.exp (t * ⟪canonUnitVec h H N, y⟫)
  let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun t y ↦ ⟪canonUnitVec h H N, y⟫ * Φ y * Real.exp (t * ⟪canonUnitVec h H N, y⟫)
  have hint_dom := integrable_norm_mul_exp_norm_gaussian Q₀ 1
  have hF_int0 : Integrable (F 0) Q₀ := by
    have : F 0 = Φ := by ext y; simp [F]
    rw [this]; exact (isRandomizedTest_iff.mpr ⟨hΦ_meas, hΦ_Icc⟩).integrable Q₀
  have hF'_meas : Measurable (F' 0) := by
    have : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪canonUnitVec h H N, y⟫) :=
      (continuous_const.inner continuous_id).measurable
    dsimp only [F']
    exact (this.mul hΦ_meas).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).measurable
  have hG_deriv : HasDerivAt G (∫ y, ⟪canonUnitVec h H N, y⟫ * Φ y ∂Q₀) 0 := by
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun y ↦ (1 + ‖y‖) * Real.exp (1 * ‖y‖))
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Eventually.of_forall fun t ↦ (hΦ_meas.mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.inner continuous_id))).measurable
        ).aestronglyMeasurable)
      hF_int0 hF'_meas.aestronglyMeasurable
      (ae_of_all _ fun y t ht ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        have hinn : |⟪canonUnitVec h H N, y⟫| ≤ ‖y‖ := by
          simpa [ha1] using abs_real_inner_le_norm (canonUnitVec h H N) y
        have hΦb : |Φ y| ≤ 1 := abs_le.mpr ⟨by linarith [(hΦ_Icc y).1], (hΦ_Icc y).2⟩
        have hexp : Real.exp (t * ⟪canonUnitVec h H N, y⟫) ≤ Real.exp (1 * ‖y‖) := by
          refine Real.exp_le_exp.mpr ?_
          calc t * ⟪canonUnitVec h H N, y⟫ ≤ |t * ⟪canonUnitVec h H N, y⟫| := le_abs_self _
            _ = |t| * |⟪canonUnitVec h H N, y⟫| := abs_mul _ _
            _ ≤ 1 * ‖y‖ := mul_le_mul ht.le hinn (abs_nonneg _) zero_le_one
        have hmul1 : |⟪canonUnitVec h H N, y⟫| * |Φ y| ≤ 1 + ‖y‖ := by
          nlinarith [norm_nonneg y, abs_nonneg (Φ y)]
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hmul1 hexp (Real.exp_pos _).le (by positivity))
      hint_dom
      (ae_of_all _ fun y t _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ s * ⟪canonUnitVec h H N, y⟫)
            ⟪canonUnitVec h H N, y⟫ t := by
          simpa using (hasDerivAt_id' t).mul_const ⟪canonUnitVec h H N, y⟫
        exact (hd1.exp.const_mul (Φ y)).congr_deriv (by dsimp only [F']; ring))
    simpa [F'] using hderiv.2
  let g : ℝ → ℝ := fun θ ↦ testPower φ (modelLaw h H N θ α)
  let c₀ : ℝ := Real.sqrt (infoScalar h H N) / α ^ 2
  have hg_deriv : HasDerivAt g (c₀ * ∫ y, ⟪canonUnitVec h H N, y⟫ * Φ y ∂Q₀) θ₀ := by
    let u : ℝ → ℝ := fun θ ↦ -(((θ - θ₀) * Real.sqrt (infoScalar h H N)) ^ 2) / (2 * α ^ 2)
    let v : ℝ → ℝ := fun θ ↦ ((θ - θ₀) * Real.sqrt (infoScalar h H N)) / α ^ 2
    have hu : HasDerivAt u 0 θ₀ := by
      have hu1 : HasDerivAt (fun θ ↦ (θ - θ₀) * Real.sqrt (infoScalar h H N))
          (Real.sqrt (infoScalar h H N)) θ₀ := by
        simpa using ((hasDerivAt_id' θ₀).sub_const θ₀).mul_const _
      convert ((hu1.pow 2).neg.div_const (2 * α ^ 2)) using 1
      simp
    have hv : HasDerivAt v c₀ θ₀ := by
      simpa [v, c₀] using (((hasDerivAt_id' θ₀).sub_const θ₀).mul_const _).div_const (α ^ 2)
    have hv0 : v θ₀ = 0 := by simp [v]
    have huv : HasDerivAt (fun θ ↦ Real.exp (u θ) * G (v θ))
        (Real.exp (u θ₀) * 0 * G (v θ₀) + Real.exp (u θ₀) *
          ((∫ y, ⟪canonUnitVec h H N, y⟫ * Φ y ∂Q₀) * c₀)) θ₀ :=
      (hu.exp.mul ((hv0 ▸ hG_deriv).comp θ₀ hv)).congr_deriv (by simp)
    have hgeq : g = fun θ ↦ Real.exp (u θ) * G (v θ) := funext hpow_eq
    rw [hgeq]; convert huv using 1; simp [u, Real.exp_zero, mul_comm]
  have hβ_eq : g θ₀ = β := by
    refine le_antisymm (hle α hα) ?_
    exact ge_of_tendsto
      (hg_deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {θ₀}ᶜ)))
      (eventually_nhdsWithin_of_forall fun θ (hθ : θ ≠ θ₀) ↦ hunb θ α hθ hα)
  have hG0 : ∫ y, Φ y ∂Q₀ = β := by
    have h0 := hpow_eq θ₀
    simp only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, one_mul, mul_one] at h0
    exact h0.symm.trans hβ_eq
  have hmin : IsLocalMin g θ₀ := Eventually.of_forall fun θ ↦ by
    rcases eq_or_ne θ θ₀ with rfl | hne
    · exact le_rfl
    · exact hβ_eq ▸ hunb θ α hne hα
  have hder0 : c₀ * ∫ y, ⟪canonUnitVec h H N, y⟫ * Φ y ∂Q₀ = 0 := by
    rw [← hg_deriv.deriv]; exact hmin.deriv_eq_zero
  have hc₀ : c₀ ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hd).ne' (pow_ne_zero 2 hα.ne')
  exact ⟨hG0, (mul_eq_zero.mp hder0).resolve_left hc₀⟩

private lemma twoSidedTTest_canonical_ae_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ₀ : ℝ)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    let e := whitenShiftEquiv hh hm hH N θ₀
    let ΦStar := fun y : EuclideanSpace ℝ (Fin N) ↦ twoSidedTTest h H N θ₀ β (e.symm y)
    let a := canonUnitVec h H N
    let c := studentTCritical β ((N : ℝ) - 1)
    let k := c / Real.sqrt (((N : ℝ) - 1) + c ^ 2)
    (k ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ y, ΦStar (-y) = ΦStar y) ∧
    (∀ᵐ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))),
      |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| < 1) ∧
    (∀ (v : ℝ) (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1),
      0 < v → |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| < 1 →
        ΦStar (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) =
          if k < |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| then 1 else 0) := by
  intro e ΦStar a c k
  have hN1 := nat_sub_one_pos hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH (by omega)
  have ha1 : ‖a‖ = 1 := norm_canonUnitVec hh hm hH (by omega)
  let eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    ⟨a, mem_sphere_zero_iff_norm.mpr ha1⟩
  have hc : 0 < c := studentTCritical_pos hN1 hβ
  have hk_mem : k ∈ Set.Ioo (0 : ℝ) 1 := by
    have hden : 0 < Real.sqrt (((N : ℝ) - 1) + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨div_pos hc hden, (div_lt_one hden).mpr ?_⟩
    nth_rw 1 [← Real.sqrt_sq hc.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  have hpivot (y : EuclideanSpace ℝ (Fin N)) :
      Real.sqrt (infoScalar h H N) * (thetaHat h H N (e.symm y).ofLp - θ₀) = ⟪a, y⟫ ∧
        alphaSqTilde h H N (e.symm y).ofLp = (‖y‖ ^ 2 - ⟪a, y⟫ ^ 2) / ((N : ℝ) - 1) := by
    let z := e.symm y
    let u := z - θ₀ • obsTimeLp h N
    have hzu : z - θ₀ • obsTimeLp h N = (1 : ℝ) • u := by simp [u]
    have hwu : whitenMap h H N u = y := by
      dsimp only [u, z]; rw [← whitenShiftEquiv_apply hh hm hH N θ₀ (e.symm y), e.apply_symm_apply]
    have hθ := canon_thetaHat_eq hh hm hH (by omega) hzu
    rw [hwu, one_mul] at hθ
    have h1 : Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) = ⟪a, y⟫ := by
      change Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) = ⟪canonUnitVec h H N, y⟫
      rw [hθ]; field_simp [(Real.sqrt_pos.mpr hd).ne']
    obtain ⟨hα1, hα2⟩ := canon_alphaSqHat_eq hh hm hH (by omega) hzu
    simp only [hwu, one_pow, one_mul] at hα1 hα2
    rw [hα2] at hα1
    have horth : ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto y‖ ^ 2 =
        ‖y‖ ^ 2 - ⟪a, y⟫ ^ 2 := by
      rw [← Submodule.norm_coe, canonOrthSubmodule_proj_eq hh hm hH (by omega) y,
        ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha1, one_pow, mul_one,
        real_inner_comm y a]
      ring
    rw [horth] at hα1
    have h2 : alphaSqTilde h H N z.ofLp = (‖y‖ ^ 2 - ⟪a, y⟫ ^ 2) / ((N : ℝ) - 1) := by
      rw [alphaSqTilde_def]
      have hdiv : alphaSqHat h H N z.ofLp = (‖y‖ ^ 2 - ⟪a, y⟫ ^ 2) / N := by
        rw [← hα1]; field_simp [hN0.ne']
      rw [hdiv]; field_simp [hN0.ne', hN1.ne']
    exact ⟨h1, h2⟩
  have hneg (y : EuclideanSpace ℝ (Fin N)) : ΦStar (-y) = ΦStar y := by
    obtain ⟨h1n, h2n⟩ := hpivot (-y)
    obtain ⟨h1p, h2p⟩ := hpivot y
    have hin : ⟪a, -y⟫ = -⟪a, y⟫ := inner_neg_right _ _
    have hno : ‖-y‖ ^ 2 - ⟪a, -y⟫ ^ 2 = ‖y‖ ^ 2 - ⟪a, y⟫ ^ 2 := by rw [norm_neg, hin, neg_sq]
    simp only [ΦStar, twoSidedTTest_apply]
    rw [h1n, h2n, h1p, h2p, hno, hin, neg_div, abs_neg]
  have hae_sph : ∀ᵐ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))),
      |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| < 1 := by
    have hae_z := ae_pos_alphaSqHat_modelLaw hh hm hH hN θ₀ one_pos
    have hae_y : ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N))), 0 < ‖y‖ ^ 2 - ⟪a, y⟫ ^ 2 := by
      have hmap : (modelLaw h H N θ₀ 1).map e = stdGaussian (EuclideanSpace ℝ (Fin N)) := by
        rw [map_whitenShiftEquiv_modelLaw hh hm hH (by omega), sub_self, zero_mul, zero_smul,
          one_pow, one_smul, multivariateGaussian_zero_one]
      have hae_m : ∀ᵐ y ∂((modelLaw h H N θ₀ 1).map e), 0 < ‖y‖ ^ 2 - ⟪a, y⟫ ^ 2 := by
        refine (ae_map_iff e.measurable.aemeasurable ?_).mpr ?_
        · exact measurableSet_Ioi.preimage
            ((continuous_norm.pow 2).sub ((continuous_const.inner continuous_id).pow 2)).measurable
        · filter_upwards [hae_z] with z hz
          obtain ⟨_, h2⟩ := hpivot (e z)
          simp only [MeasurableEquiv.symm_apply_apply] at h2
          have htilde : 0 < alphaSqTilde h H N z.ofLp := by rw [alphaSqTilde_def]; positivity
          rw [h2] at htilde
          exact (div_pos_iff_of_pos_right hN1).mp htilde
      rwa [hmap] at hae_m
    have hae_dir : ∀ᵐ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N))),
        |⟪a, (sphereDirection eS y : EuclideanSpace ℝ (Fin N))⟫| < 1 := by
      filter_upwards [hae_y] with y hy
      have hdecomp : ‖y‖ ^ 2 - ⟪a, y⟫ ^ 2 =
          ‖y‖ ^ 2 * (1 - ⟪a, (sphereDirection eS y : EuclideanSpace ℝ (Fin N))⟫ ^ 2) := by
        nth_rw 2 [← norm_smul_sphereDirection eS y]
        rw [real_inner_smul_right]; ring
      rw [hdecomp] at hy
      have h1x : 0 < 1 - ⟪a, (sphereDirection eS y : EuclideanSpace ℝ (Fin N))⟫ ^ 2 :=
        pos_of_mul_pos_right hy (sq_nonneg _)
      exact by simpa only [abs_one] using (sq_lt_sq (b := (1 : ℝ))).mp (by linarith)
    have hae_map : ∀ᵐ (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
          ∂((stdGaussian (EuclideanSpace ℝ (Fin N))).map (sphereDirection eS)),
        |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| < 1 := by
      refine (ae_map_iff (measurable_sphereDirection eS).aemeasurable ?_).mpr hae_dir
      exact (measurableSet_Iio (a := (1 : ℝ))).preimage
        (continuous_const.inner continuous_subtype_val).abs.measurable
    rwa [TauCeti.Probability.stdGaussian_map_sphereDirection eS] at hae_map
  refine ⟨hk_mem, hneg, hae_sph, fun v d hv hdlt ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin N) := Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))
  obtain ⟨h1, h2⟩ := hpivot y
  have hdn : ‖(d : EuclideanSpace ℝ (Fin N))‖ = 1 := norm_eq_of_mem_sphere d
  have hyn : ‖y‖ = Real.sqrt v := by
    simp [y, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v), hdn]
  have hyi : ⟪a, y⟫ = Real.sqrt v * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ := by
    simp [y, real_inner_smul_right]
  have hsqv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hsq1 : ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ ^ 2 < 1 := by
    simpa [one_pow] using (sq_lt_sq (b := (1 : ℝ))).mpr (by simpa using hdlt)
  have h1x : 0 < 1 - ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ ^ 2 := sub_pos.mpr hsq1
  have hden_pos : 0 < Real.sqrt ((1 - ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ ^ 2) / ((N : ℝ) - 1)) :=
    Real.sqrt_pos.mpr (div_pos h1x hN1)
  have hsub_y : (‖y‖ ^ 2 - ⟪a, y⟫ ^ 2) / ((N : ℝ) - 1) =
      v * ((1 - ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ ^ 2) / ((N : ℝ) - 1)) := by
    rw [hyn, hyi, mul_pow, hsqv]; ring
  have hrhs_eq : |⟪a, y⟫ / Real.sqrt ((‖y‖ ^ 2 - ⟪a, y⟫ ^ 2) / ((N : ℝ) - 1))| =
      |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| /
        Real.sqrt ((1 - ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ ^ 2) / ((N : ℝ) - 1)) := by
    rw [hsub_y, Real.sqrt_mul hv.le, hyi, abs_div, abs_mul, abs_mul,
      abs_of_pos (Real.sqrt_pos.mpr hv), abs_of_pos hden_pos,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr hv).ne']
  have hiff : c < |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| /
        Real.sqrt ((1 - ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ ^ 2) / ((N : ℝ) - 1)) ↔
      k < |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| := by
    let x := ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫
    change c < |x| / Real.sqrt ((1 - x ^ 2) / ((N : ℝ) - 1)) ↔ k < |x|
    rw [lt_div_iff₀ hden_pos]
    have hsq1 : c * Real.sqrt ((1 - x ^ 2) / ((N : ℝ) - 1)) < |x| ↔
        (c * Real.sqrt ((1 - x ^ 2) / ((N : ℝ) - 1))) ^ 2 < |x| ^ 2 :=
      (sq_lt_sq₀ (mul_nonneg hc.le hden_pos.le) (abs_nonneg x)).symm
    have hsq2 : k < |x| ↔ k ^ 2 < |x| ^ 2 :=
      (sq_lt_sq₀ hk_mem.1.le (abs_nonneg x)).symm
    rw [hsq1, hsq2, mul_pow, Real.sq_sqrt (div_nonneg h1x.le hN1.le), sq_abs]
    have hk2 : k ^ 2 = c ^ 2 / (((N : ℝ) - 1) + c ^ 2) := by
      dsimp only [k]; rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [hk2, div_lt_iff₀ (by positivity), mul_div_assoc', div_lt_iff₀ hN1]
    constructor <;> intro h <;> linarith
  dsimp only [ΦStar]
  simp only [twoSidedTTest_apply]
  change (if c < |Real.sqrt (infoScalar h H N) * (thetaHat h H N (e.symm y).ofLp - θ₀) /
        Real.sqrt (alphaSqTilde h H N (e.symm y).ofLp)| then (1 : ℝ) else 0) =
      if k < |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| then 1 else 0
  rw [h1, h2, hrhs_eq]
  simp only [hiff]

private lemma exp_chord_ineq {c₁ k x : ℝ} (hk : 0 < k) :
    (k < |x| → Real.cosh (c₁ * k) + (Real.sinh (c₁ * k) / k) * x ≤ Real.exp (c₁ * x)) ∧
      (|x| ≤ k → Real.exp (c₁ * x) ≤ Real.cosh (c₁ * k) + (Real.sinh (c₁ * k) / k) * x) := by
  let a₀ := Real.cosh (c₁ * k)
  let a₁ := Real.sinh (c₁ * k) / k
  have hat_pos : a₀ + a₁ * k = Real.exp (c₁ * k) := by
    dsimp only [a₀, a₁]; rw [div_mul_cancel₀ _ hk.ne', Real.cosh_add_sinh]
  have hat_neg : a₀ + a₁ * (-k) = Real.exp (c₁ * (-k)) := by
    dsimp only [a₀, a₁]
    rw [mul_neg, div_mul_cancel₀ _ hk.ne', ← sub_eq_add_neg, Real.cosh_sub_sinh, mul_neg]
  have hconv := convexOn_exp.2
  refine ⟨fun hgt ↦ ?_, fun hle ↦ ?_⟩
  · rcases lt_abs.mp hgt with hkx | hxnk
    · set s := (2 * k) / (x + k)
      have hs_pos : 0 < s := div_pos (by positivity) (by linarith)
      have hs1 : 0 ≤ 1 - s := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hcomb : (1 - s) * (c₁ * (-k)) + s * (c₁ * x) = c₁ * k := by
        dsimp only [s]; field_simp [show x + k ≠ 0 by linarith]; ring
      have hc := hconv (Set.mem_univ (c₁ * (-k))) (Set.mem_univ (c₁ * x)) hs1 hs_pos.le (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcomb, ← hat_pos, ← hat_neg] at hc
      have haff : a₀ + a₁ * k = (1 - s) * (a₀ + a₁ * (-k)) + s * (a₀ + a₁ * x) := by
        dsimp only [s]; field_simp [show x + k ≠ 0 by linarith]; ring
      rw [haff] at hc
      exact le_of_mul_le_mul_left (by linarith) hs_pos
    · set s := (2 * k) / (k - x)
      have hnk : x < -k := by linarith
      have hs_pos : 0 < s := div_pos (by positivity) (by linarith)
      have hs1 : 0 ≤ 1 - s := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hcomb : s * (c₁ * x) + (1 - s) * (c₁ * k) = c₁ * (-k) := by
        dsimp only [s]; field_simp [show k - x ≠ 0 by linarith]; ring
      have hc := hconv (Set.mem_univ (c₁ * x)) (Set.mem_univ (c₁ * k)) hs_pos.le hs1 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcomb, ← hat_neg, ← hat_pos] at hc
      have haff : a₀ + a₁ * (-k) = s * (a₀ + a₁ * x) + (1 - s) * (a₀ + a₁ * k) := by
        dsimp only [s]; field_simp [show k - x ≠ 0 by linarith]; ring
      rw [haff] at hc
      exact le_of_mul_le_mul_left (by linarith) hs_pos
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hle
    set t := (k + x) / (2 * k)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
    have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hcomb : (1 - t) * (c₁ * (-k)) + t * (c₁ * k) = c₁ * x := by
      dsimp only [t]; field_simp [hk.ne']; ring
    have hc := hconv (Set.mem_univ (c₁ * (-k))) (Set.mem_univ (c₁ * k)) ht1 ht0 (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb, ← hat_neg, ← hat_pos] at hc
    have haff : a₀ + a₁ * x = (1 - t) * (a₀ + a₁ * (-k)) + t * (a₀ + a₁ * k) := by
      dsimp only [t]; field_simp [hk.ne']; ring
    rwa [← haff] at hc

private lemma chiSquared_ae_scale_null {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {ψ : ℝ → ℝ} (hψ : ψ =ᵐ[chiSquaredMeasure (N : ℝ)] 0) :
    ∀ᵐ u ∂(chiSquaredMeasure (N : ℝ)), ψ (α ^ 2 * u) = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpdf : ∀ v : ℝ, 0 < v → chiSquaredPDF (N : ℝ) v ≠ 0 := fun v hv0 ↦ by
    rw [chiSquaredPDF_of_nonneg hv0.le, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hv0 _) (Real.exp_pos _))
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (half_pos hNpos)))
  have hae_vol : ∀ᵐ v ∂(volume : Measure ℝ), 0 < v → ψ v = 0 := by
    change ∀ᵐ v ∂(chiSquaredMeasure (N : ℝ)), ψ v = 0 at hψ
    rw [chiSquaredMeasure_eq_withDensity hNpos,
      ae_withDensity_iff (measurable_chiSquaredPDF (N : ℝ))] at hψ
    filter_upwards [hψ] with v hv hv0
    exact hv (hpdf v hv0)
  have hnull : (volume : Measure ℝ) {v | ¬ (0 < v → ψ v = 0)} = 0 := ae_iff.mp hae_vol
  have hpre : (volume : Measure ℝ) {u | ¬ (0 < α ^ 2 * u → ψ (α ^ 2 * u) = 0)} = 0 := by
    have heq : {u : ℝ | ¬ (0 < α ^ 2 * u → ψ (α ^ 2 * u) = 0)} =
        (fun u ↦ α ^ 2 * u) ⁻¹' {v | ¬ (0 < v → ψ v = 0)} := rfl
    rw [heq, Real.volume_preimage_mul_left (sq_pos_of_pos hα).ne', hnull, mul_zero]
  have hac : chiSquaredMeasure (N : ℝ) ≪ volume := by
    rw [chiSquaredMeasure_eq_withDensity hNpos]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [ae_iff.mpr (hac hpre), ae_pos_chiSquaredMeasure hNpos] with u hu hpos
  exact hu (mul_pos (sq_pos_of_pos hα) hpos)

private lemma chiSquared_integral_scale_eq_exp_tilt {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {g : ℝ → ℝ} :
    ∫ u, g (α ^ 2 * u) ∂(chiSquaredMeasure (N : ℝ)) =
      (α ^ 2) ^ (-(N : ℝ) / 2) *
        ∫ v, g v * Real.exp ((1 / 2 - 1 / (2 * α ^ 2)) * v) ∂(chiSquaredMeasure (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hwd : chiSquaredMeasure (N : ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (chiSquaredPDFReal (N : ℝ) x) := by
    rw [chiSquaredMeasure_eq_withDensity hNpos]
    congr 1; ext x; exact chiSquaredPDF_eq_ofReal _ x
  rw [hwd]
  have hL := testPower_withDensity_ofReal volume (measurable_chiSquaredPDFReal (N : ℝ))
    (chiSquaredPDFReal_nonneg hNpos.le) (fun u ↦ g (α ^ 2 * u))
  have hR := testPower_withDensity_ofReal volume (measurable_chiSquaredPDFReal (N : ℝ))
    (chiSquaredPDFReal_nonneg hNpos.le)
    (fun v ↦ g v * Real.exp ((1 / 2 - 1 / (2 * α ^ 2)) * v))
  simp only [testPower_def] at hL hR
  rw [hL, hR]
  have hcomp : ∫ u, g (α ^ 2 * u) * chiSquaredPDFReal (N : ℝ) u =
      (α ^ 2)⁻¹ * ∫ v, g v * chiSquaredPDFReal (N : ℝ) (v / α ^ 2) := by
    have heq := Measure.integral_comp_mul_left
      (fun v ↦ g v * chiSquaredPDFReal (N : ℝ) (v / α ^ 2)) (α ^ 2)
    have hmul : (fun u ↦ g (α ^ 2 * u) * chiSquaredPDFReal (N : ℝ) (α ^ 2 * u / α ^ 2)) =
        fun u ↦ g (α ^ 2 * u) * chiSquaredPDFReal (N : ℝ) u := by
      ext u; rw [mul_div_cancel_left₀ _ hα2.ne']
    rw [hmul, smul_eq_mul, abs_of_pos (inv_pos.mpr hα2)] at heq
    exact heq
  have hscale (v : ℝ) : g v * chiSquaredPDFReal (N : ℝ) (v / α ^ 2) =
      (α ^ 2) ^ (1 - (N : ℝ) / 2) *
        ((g v * Real.exp ((1 / 2 - 1 / (2 * α ^ 2)) * v)) * chiSquaredPDFReal (N : ℝ) v) := by
    rcases lt_or_ge v 0 with hv | hv
    · have hv' : v / α ^ 2 < 0 := div_neg_of_neg_of_pos hv hα2
      rw [chiSquaredPDFReal_of_neg hv', chiSquaredPDFReal_of_neg hv]; ring
    · rw [chiSquaredPDFReal_of_nonneg (div_nonneg hv hα2.le), chiSquaredPDFReal_of_nonneg hv,
        Real.div_rpow hv hα2.le]
      have hrpow_div : v ^ ((N : ℝ) / 2 - 1) / (α ^ 2) ^ ((N : ℝ) / 2 - 1) =
          (α ^ 2) ^ (1 - (N : ℝ) / 2) * v ^ ((N : ℝ) / 2 - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hα2.le, neg_sub, mul_comm]
      have hexp : Real.exp (-(v / α ^ 2) / 2) =
          Real.exp ((1 / 2 - 1 / (2 * α ^ 2)) * v) * Real.exp (-v / 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hα.ne']; ring
      rw [hrpow_div, hexp]; ring
  rw [hcomp]
  simp_rw [hscale, integral_const_mul]
  rw [← mul_assoc, ← Real.rpow_neg_one (α ^ 2), ← Real.rpow_add hα2]
  congr 2; ring

private lemma stdGaussian_polar_integral_eq {N : ℕ} (hN : 1 ≤ N)
    (eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF_meas : Measurable F)
    (hF : Integrable F (stdGaussian (EuclideanSpace ℝ (Fin N)))) :
    ∫ x, F x ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) =
      ∫ u, ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        F (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))
        ∂(chiSquaredMeasure (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨⟨(eS : EuclideanSpace ℝ (Fin N)), 0, ne_zero_of_mem_sphere one_ne_zero eS⟩⟩
  have : IsProbabilityMeasure (chiMeasure (N : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure hNpos.le one_pos
  have : IsProbabilityMeasure (chiSquaredMeasure (N : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hNpos.le
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  let P_pol : EuclideanSpace ℝ (Fin N) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × ℝ :=
    fun x ↦ (sphereDirection eS x, ‖x‖)
  have hP_meas : Measurable P_pol := (measurable_sphereDirection eS).prodMk measurable_norm
  let G : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × ℝ → ℝ :=
    fun p ↦ F (p.2 • (p.1 : EuclideanSpace ℝ (Fin N)))
  have hG_meas : Measurable G := hF_meas.comp (continuous_smul.measurable.comp
    (measurable_snd.prodMk (continuous_subtype_val.measurable.comp measurable_fst)))
  have hG_eq : G ∘ P_pol = F := by ext x; simp [G, P_pol, norm_smul_sphereDirection]
  have hpol := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm eS
  rw [hdim] at hpol
  have hG_int : Integrable G ((uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).prod
      (chiMeasure (N : ℝ) 1)) := by
    rw [← hpol]
    exact (integrable_map_measure hG_meas.aestronglyMeasurable hP_meas.aemeasurable).mpr
      (by simpa [hG_eq] using hF)
  conv_lhs =>
    rw [show F = fun x ↦ G (P_pol x) from hG_eq.symm]
  rw [← integral_map hP_meas.aemeasurable hG_meas.aestronglyMeasurable, hpol,
    integral_prod_symm _ hG_int, TauCeti.Probability.chiMeasure_of_scale_pos one_pos]
  simp only [one_mul]
  have hI_meas : Measurable (fun r : ℝ ↦
      ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        F (r • (d : EuclideanSpace ℝ (Fin N)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))) :=
    hG_meas.stronglyMeasurable.integral_prod_left.measurable
  rw [integral_map Real.continuous_sqrt.measurable.aemeasurable hI_meas.aestronglyMeasurable]

private lemma umpu_stepC_nonneg {N : ℕ} (hN : 2 ≤ N)
    {a : EuclideanSpace ℝ (Fin N)} (ha1 : ‖a‖ = 1)
    {ΦStar Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦStar_meas : Measurable ΦStar) (hΦ_meas : Measurable Φ)
    (hΦStar_Icc : ∀ y, ΦStar y ∈ Set.Icc (0 : ℝ) 1)
    (hΦ_Icc : ∀ y, Φ y ∈ Set.Icc (0 : ℝ) 1)
    {k : ℝ} (hk_pos : 0 < k)
    (hae_sph : ∀ᵐ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))),
      |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| < 1)
    (hΦStar_sph : ∀ (v : ℝ) (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1),
      0 < v → |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| < 1 →
        ΦStar (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) =
          if k < |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| then 1 else 0)
    (hψ₁_zero : (fun u : ℝ ↦ ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (ΦStar - Φ) (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))) =ᵐ[chiSquaredMeasure (N : ℝ)] 0)
    (hψ₂_zero : (fun u : ℝ ↦ ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
          (ΦStar - Φ) (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))) =ᵐ[chiSquaredMeasure (N : ℝ)] 0)
    (μ₁ : ℝ) {α₁ : ℝ} (hα₁ : 0 < α₁) :
    0 ≤ ∫ y, (ΦStar y - Φ y) * Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, y⟫)
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
        (α₁ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) := by
  have hN1_nat : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1_nat
  let eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    ⟨a, mem_sphere_zero_iff_norm.mpr ha1⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨⟨a, 0, ne_zero_of_mem_sphere one_ne_zero eS⟩⟩
  let Δ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ΦStar y - Φ y
  have hΔ_meas : Measurable Δ := hΦStar_meas.sub hΦ_meas
  have hΔ_bd : ∀ y, |Δ y| ≤ 1 := fun y ↦ by
    have h1 := hΦStar_Icc y; have h2 := hΦ_Icc y
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  let F₁ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ Δ (α₁ • x) * Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, α₁ • x⟫)
  have hsmul_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ α₁ • x) :=
    (continuous_id.const_smul α₁).measurable
  have hF₁_meas : Measurable F₁ :=
    (hΔ_meas.comp hsmul_meas).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.inner (continuous_id.const_smul α₁)))
        ).measurable
  have hF₁_int : Integrable F₁ (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    refine (integrable_norm_mul_exp_norm_gaussian _ ((|μ₁| / α₁ ^ 2) * α₁)).mono'
      hF₁_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h1 : |⟪a, α₁ • x⟫| ≤ α₁ * ‖x‖ := by
      rw [real_inner_smul_right, abs_mul, abs_of_pos hα₁]
      exact mul_le_mul_of_nonneg_left
        (by simpa [ha1] using abs_real_inner_le_norm a x) hα₁.le
    have hexp : Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, α₁ • x⟫) ≤
        Real.exp ((|μ₁| / α₁ ^ 2) * α₁ * ‖x‖) := by
      refine Real.exp_le_exp.mpr ?_
      calc (μ₁ / α₁ ^ 2) * ⟪a, α₁ • x⟫
          ≤ |(μ₁ / α₁ ^ 2) * ⟪a, α₁ • x⟫| := le_abs_self _
        _ = (|μ₁| / α₁ ^ 2) * |⟪a, α₁ • x⟫| := by
            rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hα₁)]
        _ ≤ (|μ₁| / α₁ ^ 2) * (α₁ * ‖x‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (|μ₁| / α₁ ^ 2) * α₁ * ‖x‖ := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Δ (α₁ • x)| * Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, α₁ • x⟫)
        ≤ 1 * Real.exp ((|μ₁| / α₁ ^ 2) * α₁ * ‖x‖) :=
          mul_le_mul (hΔ_bd _) hexp (Real.exp_pos _).le zero_le_one
      _ ≤ (1 + ‖x‖) * Real.exp ((|μ₁| / α₁ ^ 2) * α₁ * ‖x‖) := by
          nlinarith [norm_nonneg x, Real.exp_pos ((|μ₁| / α₁ ^ 2) * α₁ * ‖x‖)]
  have hint_meas : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
      Δ y * Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, y⟫)) :=
    hΔ_meas.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).measurable
  rw [canonIsoLaw_zero_eq_map_smul,
    integral_map hsmul_meas.aemeasurable hint_meas.aestronglyMeasurable]
  change 0 ≤ ∫ x, F₁ x ∂(stdGaussian (EuclideanSpace ℝ (Fin N)))
  rw [stdGaussian_polar_integral_eq hN1_nat eS hF₁_meas hF₁_int]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_pos_chiSquaredMeasure hNpos,
    chiSquared_ae_scale_null hN1_nat hα₁ hψ₁_zero,
    chiSquared_ae_scale_null hN1_nat hα₁ hψ₂_zero] with u hu hψ₁u hψ₂u
  let v := α₁ ^ 2 * u
  have hv : 0 < v := mul_pos (sq_pos_of_pos hα₁) hu
  let c₁ := (μ₁ / α₁ ^ 2) * Real.sqrt v
  let a₀ := Real.cosh (c₁ * k)
  let a₁ := Real.sinh (c₁ * k) / k
  have heq_f : (fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      F₁ (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))) =
      fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) *
          Real.exp (c₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫) := by
    ext d
    dsimp only [F₁, v, c₁]
    rw [smul_smul, Real.sqrt_mul (sq_nonneg α₁), Real.sqrt_sq hα₁.le, real_inner_smul_right]
    ring_nf
  rw [heq_f]
  have hpt : ∀ᵐ (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))),
      0 ≤ Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) *
          Real.exp (c₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫) -
        (a₀ * Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) +
          a₁ * (⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
            Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))))) := by
    filter_upwards [hae_sph] with d hdlt
    have hStar_d := hΦStar_sph v d hv hdlt
    have hineq := exp_chord_ineq (c₁ := c₁) hk_pos (x := ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫)
    have hfac : Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) *
          Real.exp (c₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫) -
        (a₀ * Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) +
          a₁ * (⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
            Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))))) =
        Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) *
          (Real.exp (c₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫) -
            (a₀ + a₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫)) := by ring
    rw [hfac]
    by_cases hklt : k < |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫|
    · have hΔ_pos : 0 ≤ Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) := by
        dsimp only [Δ]
        rw [hStar_d, ite_eq_left_iff.mpr (fun h ↦ absurd hklt h)]
        linarith [(hΦ_Icc (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N)))).2]
      exact mul_nonneg hΔ_pos (sub_nonneg.mpr (hineq.1 hklt))
    · have hΔ_neg : Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) ≤ 0 := by
        dsimp only [Δ]
        rw [hStar_d, ite_eq_right_iff.mpr (fun h ↦ absurd h hklt)]
        linarith [(hΦ_Icc (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N)))).1]
      exact mul_nonneg_of_nonpos_of_nonpos hΔ_neg (sub_nonpos.mpr (hineq.2 (not_lt.mp hklt)))
  have hsmul_sph : Measurable (fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) := by fun_prop
  have hinner_sph : Measurable (fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫) := by fun_prop
  have hint_exp : Integrable (fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) *
        Real.exp (c₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) := by
    refine Integrable.of_bound ?_ (Real.exp |c₁|) (ae_of_all _ fun d ↦ ?_)
    · exact ((hΔ_meas.comp hsmul_sph).mul
        (Real.continuous_exp.measurable.comp (hinner_sph.const_mul c₁))
        ).aestronglyMeasurable
    · have hd1 : |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| ≤ 1 := by
        simpa [ha1, norm_eq_of_mem_sphere d] using
          abs_real_inner_le_norm a (d : EuclideanSpace ℝ (Fin N))
      have hexp : Real.exp (c₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫) ≤ Real.exp |c₁| :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hd1))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hΔ_bd _) |>.trans hexp
  have hint_1 : Integrable (fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) :=
    Integrable.of_bound (hΔ_meas.comp hsmul_sph).aestronglyMeasurable
      1 (ae_of_all _ fun d ↦ by simpa using hΔ_bd _)
  have hint_2 : Integrable (fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
        Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) := by
    refine Integrable.of_bound
      (hinner_sph.mul (hΔ_meas.comp hsmul_sph)).aestronglyMeasurable 1 (ae_of_all _ fun d ↦ ?_)
    have hd1 : |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| ≤ 1 := by
      simpa [ha1, norm_eq_of_mem_sphere d] using
        abs_real_inner_le_norm a (d : EuclideanSpace ℝ (Fin N))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hd1 (hΔ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hzero_int : 0 ≤ ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) *
          Real.exp (c₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫) -
        (a₀ * Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) +
          a₁ * (⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
            Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))))))
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) :=
    integral_nonneg_of_ae hpt
  have hsub_int := integral_sub hint_exp ((hint_1.const_mul a₀).add (hint_2.const_mul a₁))
  have hadd_int := integral_add (hint_1.const_mul a₀) (hint_2.const_mul a₁)
  simp only [Pi.add_apply, integral_const_mul] at hsub_int hadd_int
  rw [hsub_int, hadd_int] at hzero_int
  change 0 ≤ ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      Δ (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N))) *
        Real.exp (c₁ * ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫)
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) -
    (a₀ * (∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (ΦStar - Φ) (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))) +
      a₁ * (∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
          (ΦStar - Φ) (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))))) at hzero_int
  change ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (ΦStar - Φ) (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N)))
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) = 0 at hψ₁u
  change ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
        (ΦStar - Φ) (Real.sqrt v • (d : EuclideanSpace ℝ (Fin N)))
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) = 0 at hψ₂u
  rw [hψ₁u, hψ₂u, mul_zero, mul_zero, add_zero, sub_zero] at hzero_int
  exact hzero_int

/-- **Corollary 3.13 (part i, UMPU optimality)**: for any `β ∈ (0, 1)`, `2 ≤ N`, and
`θ₀ : ℝ`, the two-sided `t`-test `twoSidedTTest h H N θ₀ β` is uniformly most powerful unbiased
for `H₀ : θ = θ₀` against `H₁ : θ ≠ θ₀` with unknown nuisance scale `α > 0`. -/
theorem isUMPU_twoSidedTTest_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ₀ : ℝ)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    IsRandomizedTest (twoSidedTTest h H N θ₀ β) ∧
      (∀ α : ℝ, 0 < α → testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ₀ α) = β) ∧
      (∀ θ α : ℝ, θ ≠ θ₀ → 0 < α →
        β ≤ testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ α)) ∧
      (∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, IsRandomizedTest φ →
        (∀ α : ℝ, 0 < α → testPower φ (modelLaw h H N θ₀ α) ≤ β) →
        (∀ θ α : ℝ, θ ≠ θ₀ → 0 < α → β ≤ testPower φ (modelLaw h H N θ α)) →
        ∀ θ₁ α₁ : ℝ, θ₁ ≠ θ₀ → 0 < α₁ →
          testPower φ (modelLaw h H N θ₁ α₁) ≤
            testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ₁ α₁)) := by
  have hUMPU : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, IsRandomizedTest φ →
      (∀ α : ℝ, 0 < α → testPower φ (modelLaw h H N θ₀ α) ≤ β) →
      (∀ θ α : ℝ, θ ≠ θ₀ → 0 < α → β ≤ testPower φ (modelLaw h H N θ α)) →
      ∀ θ₁ α₁ : ℝ, θ₁ ≠ θ₀ → 0 < α₁ →
        testPower φ (modelLaw h H N θ₁ α₁) ≤
          testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ₁ α₁) := by
    intro φ hφ hle hunb θ₁ α₁ hθ₁ hα₁
    have hN1_nat : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1_nat
    have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN1_nat
    let a := canonUnitVec h H N
    have ha1 : ‖a‖ = 1 := norm_canonUnitVec hh hm hH hN1_nat
    let eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      ⟨a, mem_sphere_zero_iff_norm.mpr ha1⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
      ⟨⟨(eS : EuclideanSpace ℝ (Fin N)), 0, ne_zero_of_mem_sphere one_ne_zero eS⟩⟩
    let e := whitenShiftEquiv hh hm hH N θ₀
    let Φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ (e.symm y)
    let ΦStar : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ twoSidedTTest h H N θ₀ β (e.symm y)
    let Δ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ΦStar y - Φ y
    have hΦ_meas : Measurable Φ := hφ.measurable.comp e.symm.measurable
    have hΦStar_meas : Measurable ΦStar :=
      (isRandomizedTest_twoSidedTTest h H N θ₀ β).measurable.comp e.symm.measurable
    have hΔ_meas : Measurable Δ := hΦStar_meas.sub hΦ_meas
    have hΔ_bd : ∀ y, |Δ y| ≤ 1 := fun y ↦ by
      have h1 := hφ.mem_Icc (e.symm y)
      have h2 := (isRandomizedTest_twoSidedTTest h H N θ₀ β).mem_Icc (e.symm y)
      exact abs_le.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    obtain ⟨hk_mem, hneg, hae_sph, hΦStar_sph⟩ :=
      twoSidedTTest_canonical_ae_eq hh hm hH hN θ₀ hβ
    let c := studentTCritical β ((N : ℝ) - 1)
    let k := c / Real.sqrt (((N : ℝ) - 1) + c ^ 2)
    let ψ₁ : ℝ → ℝ := fun u ↦
      ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        Δ (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))
    let ψ₂ : ℝ → ℝ := fun u ↦
      ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ * Δ (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))
    have hψ₁_meas : Measurable ψ₁ := by
      have hm : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × ℝ ↦
          Δ (Real.sqrt p.2 • (p.1 : EuclideanSpace ℝ (Fin N)))) :=
        hΔ_meas.comp (continuous_smul.measurable.comp ((Real.continuous_sqrt.measurable.comp
          measurable_snd).prodMk (continuous_subtype_val.measurable.comp measurable_fst)))
      exact hm.stronglyMeasurable.integral_prod_left.measurable
    have hψ₂_meas : Measurable ψ₂ := by
      have hm : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × ℝ ↦
          ⟪a, (p.1 : EuclideanSpace ℝ (Fin N))⟫ *
            Δ (Real.sqrt p.2 • (p.1 : EuclideanSpace ℝ (Fin N)))) :=
        ((continuous_const.inner continuous_subtype_val).measurable.comp measurable_fst).mul
          (hΔ_meas.comp (continuous_smul.measurable.comp ((Real.continuous_sqrt.measurable.comp
            measurable_snd).prodMk (continuous_subtype_val.measurable.comp measurable_fst))))
      exact hm.stronglyMeasurable.integral_prod_left.measurable
    have hψ₁_bd : ∀ u, |ψ₁ u| ≤ 1 := fun u ↦ by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const 1) (ae_of_all _ fun d ↦ hΔ_bd _)).trans_eq ?_
      simp
    have hψ₂_bd : ∀ u, |ψ₂ u| ≤ 1 := fun u ↦ by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const 1) (ae_of_all _ fun d ↦ ?_)).trans_eq ?_
      · have hd1 : |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫| ≤ 1 := by
          simpa [ha1, norm_eq_of_mem_sphere d] using
            abs_real_inner_le_norm a (d : EuclideanSpace ℝ (Fin N))
        change |⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
            Δ (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))| ≤ 1
        rw [abs_mul]
        exact (mul_le_mul hd1 (hΔ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp
    have hnull_int (α : ℝ) (hα : 0 < α) :
        let Q₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
          (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))
        ∫ y, Δ y ∂Q₀ = 0 ∧ ∫ y, ⟪a, y⟫ * Δ y ∂Q₀ = 0 := by
      intro Q₀
      obtain ⟨hΦ_0, hΦ_1⟩ := canon_null_ortho_integral_eq_zero hh hm hH hN θ₀ β hφ hle hunb hα
      have hStar_0 : ∫ y, ΦStar y ∂Q₀ = β := by
        have hcomp : twoSidedTTest h H N θ₀ β = ΦStar ∘ e := by
          ext z; dsimp only [ΦStar, Function.comp_apply]; rw [e.symm_apply_apply]
        have hnull := testPower_twoSidedTTest_null_modelLaw hh hm hH hN θ₀ hα hβ
        rw [testPower_def, hcomp] at hnull
        simp_rw [Function.comp_apply] at hnull
        rw [← integral_map e.measurable.aemeasurable hΦStar_meas.aestronglyMeasurable,
          map_whitenShiftEquiv_modelLaw hh hm hH hN1_nat] at hnull
        simpa [sub_self] using hnull
      have hInt_yStar : Integrable (fun y ↦ ⟪a, y⟫ * ΦStar y) Q₀ := by
        refine (integrable_norm_mul_exp_norm_gaussian Q₀ 0).mono'
          ((continuous_const.inner continuous_id).measurable.mul hΦStar_meas).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        have h1 : |⟪a, y⟫| ≤ ‖y‖ := by simpa [ha1] using abs_real_inner_le_norm a y
        have h2 : |ΦStar y| ≤ 1 := by
          have hm := (isRandomizedTest_twoSidedTTest h H N θ₀ β).mem_Icc (e.symm y)
          exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
        rw [Real.norm_eq_abs, abs_mul, zero_mul, Real.exp_zero, mul_one]
        calc |⟪a, y⟫| * |ΦStar y| ≤ ‖y‖ * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          _ ≤ 1 + ‖y‖ := by linarith
      have hStar_1 : ∫ y, ⟪a, y⟫ * ΦStar y ∂Q₀ = 0 := by
        have hm_yStar : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪a, y⟫ * ΦStar y) :=
          (continuous_const.inner continuous_id).measurable.mul hΦStar_meas
        have hmap_neg := integral_map (μ := Q₀) continuous_neg.measurable.aemeasurable
          hm_yStar.aestronglyMeasurable
        rw [canonIsoLaw_zero_map_neg] at hmap_neg
        have hneg_eq : ∫ y, ⟪a, -y⟫ * ΦStar (-y) ∂Q₀ = -∫ y, ⟪a, y⟫ * ΦStar y ∂Q₀ := by
          rw [← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          have hny : ΦStar (-y) = ΦStar y := hneg y
          dsimp only
          rw [inner_neg_right, hny]; ring
        linarith
      have hInt_Φ : Integrable Φ Q₀ :=
        (isRandomizedTest_iff.mpr ⟨hΦ_meas, fun y ↦ hφ.mem_Icc _⟩).integrable Q₀
      have hInt_Star : Integrable ΦStar Q₀ :=
        (isRandomizedTest_iff.mpr ⟨hΦStar_meas, fun y ↦
          (isRandomizedTest_twoSidedTTest h H N θ₀ β).mem_Icc _⟩).integrable Q₀
      have hInt_yΦ : Integrable (fun y ↦ ⟪a, y⟫ * Φ y) Q₀ := by
        refine (integrable_norm_mul_exp_norm_gaussian Q₀ 0).mono'
          ((continuous_const.inner continuous_id).measurable.mul hΦ_meas).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        have h1 : |⟪a, y⟫| ≤ ‖y‖ := by simpa [ha1] using abs_real_inner_le_norm a y
        have h2 : |Φ y| ≤ 1 := by
          have hm := hφ.mem_Icc (e.symm y)
          exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
        rw [Real.norm_eq_abs, abs_mul, zero_mul, Real.exp_zero, mul_one]
        calc |⟪a, y⟫| * |Φ y| ≤ ‖y‖ * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          _ ≤ 1 + ‖y‖ := by linarith
      refine ⟨?_, ?_⟩
      · change ∫ y, (ΦStar y - Φ y) ∂Q₀ = 0
        rw [integral_sub hInt_Star hInt_Φ, hStar_0, hΦ_0, sub_self]
      · simp_rw [Δ, mul_sub]
        rw [integral_sub hInt_yStar hInt_yΦ, hStar_1, hΦ_1, sub_self]
    have : IsProbabilityMeasure (chiSquaredMeasure (N : ℝ)) :=
      isProbabilityMeasure_chiSquaredMeasure hNpos.le
    have hψ₁_zero : ψ₁ =ᵐ[chiSquaredMeasure (N : ℝ)] 0 := by
      refine ae_eq_zero_of_integral_exp_mul_eq_zero hψ₁_meas.aestronglyMeasurable
        (a := -1) (b := 1 / 4) (by norm_num) ?_ ?_
      · intro t ht
        have hint_exp : Integrable (fun v : ℝ ↦ Real.exp (t * v)) (chiSquaredMeasure (N : ℝ)) :=
          integrable_of_mem_integrableExpSet (by
            change t ∈ integrableExpSet id (chiSquaredMeasure (N : ℝ))
            rw [integrableExpSet_id_chiSquaredMeasure hNpos]; exact ht.2.trans (by norm_num))
        exact hint_exp.mono' (hψ₁_meas.mul (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (Real.exp_pos _).le (hψ₁_bd v))
      · intro t ht
        let α := 1 / Real.sqrt (1 - 2 * t)
        have h12t : 0 < 1 - 2 * t := by linarith [ht.2]
        have hα : 0 < α := by positivity
        have ht_eq : 1 / 2 - 1 / (2 * α ^ 2) = t := by
          dsimp only [α]
          rw [div_pow, one_pow, Real.sq_sqrt h12t.le]
          field_simp; ring
        have hnull0 := (hnull_int α hα).1
        have hsmul_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ α • x) :=
          (continuous_id.const_smul α).measurable
        rw [canonIsoLaw_zero_eq_map_smul,
          integral_map hsmul_meas.aemeasurable hΔ_meas.aestronglyMeasurable] at hnull0
        have hF_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ Δ (α • x))
            (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
          Integrable.of_bound (hΔ_meas.comp hsmul_meas).aestronglyMeasurable 1
            (ae_of_all _ fun x ↦ by simpa using hΔ_bd _)
        rw [stdGaussian_polar_integral_eq hN1_nat eS
          (F := fun x : EuclideanSpace ℝ (Fin N) ↦ Δ (α • x))
          (hΔ_meas.comp hsmul_meas) hF_int] at hnull0
        have hae_u : (fun u : ℝ ↦ ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            Δ (α • (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N))))
            ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))) =ᵐ[chiSquaredMeasure (N : ℝ)]
            fun u ↦ ψ₁ (α ^ 2 * u) := by
          filter_upwards [ae_nonneg_chiSquaredMeasure (N : ℝ)] with u hu
          refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
          change Δ (α • (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))) =
            Δ (Real.sqrt (α ^ 2 * u) • (d : EuclideanSpace ℝ (Fin N)))
          rw [smul_smul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
        rw [integral_congr_ae hae_u, chiSquared_integral_scale_eq_exp_tilt hN1_nat hα, ht_eq]
          at hnull0
        exact (mul_eq_zero.mp hnull0).resolve_left (Real.rpow_pos_of_pos (sq_pos_of_pos hα) _).ne'
    let g₂ : ℝ → ℝ := fun v ↦ Real.sqrt v * ψ₂ v
    have hg₂_zero : g₂ =ᵐ[chiSquaredMeasure (N : ℝ)] 0 := by
      refine ae_eq_zero_of_integral_exp_mul_eq_zero
        (Real.continuous_sqrt.measurable.mul hψ₂_meas).aestronglyMeasurable
        (a := -1) (b := 1 / 4) (by norm_num) ?_ ?_
      · intro t ht
        have hint_exp : Integrable (fun v : ℝ ↦ 8 * Real.exp ((t + 1 / 8) * v))
            (chiSquaredMeasure (N : ℝ)) :=
          Integrable.const_mul (integrable_of_mem_integrableExpSet (by
            change t + 1 / 8 ∈ integrableExpSet id (chiSquaredMeasure (N : ℝ))
            rw [integrableExpSet_id_chiSquaredMeasure hNpos]
            exact add_lt_of_lt_sub_right (ht.2.trans_le (by norm_num)))) 8
        refine hint_exp.mono'
          ((Real.continuous_sqrt.measurable.mul hψ₂_meas).mul (by fun_prop)).aestronglyMeasurable ?_
        filter_upwards [ae_nonneg_chiSquaredMeasure (N : ℝ)] with v hv
        have hsqv : Real.sqrt v ≤ 1 + v :=
          Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        have h1v : 1 + v ≤ 8 * Real.exp (v / 8) := by
          linarith [Real.add_one_le_exp (v / 8)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v),
          abs_of_pos (Real.exp_pos _)]
        calc Real.sqrt v * |ψ₂ v| * Real.exp (t * v)
            ≤ Real.sqrt v * 1 * Real.exp (t * v) := by gcongr; exact hψ₂_bd v
          _ = Real.sqrt v * Real.exp (t * v) := by ring
          _ ≤ (8 * Real.exp (v / 8)) * Real.exp (t * v) :=
              mul_le_mul_of_nonneg_right (hsqv.trans h1v) (Real.exp_pos _).le
          _ = 8 * Real.exp ((t + 1 / 8) * v) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · intro t ht
        let α := 1 / Real.sqrt (1 - 2 * t)
        have h12t : 0 < 1 - 2 * t := by linarith [ht.2]
        have hα : 0 < α := by positivity
        have ht_eq : 1 / 2 - 1 / (2 * α ^ 2) = t := by
          dsimp only [α]; rw [div_pow, one_pow, Real.sq_sqrt h12t.le]; field_simp; ring
        have hnull1 := (hnull_int α hα).2
        have hsmul_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ α • x) :=
          (continuous_id.const_smul α).measurable
        have hint_meas : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪a, y⟫ * Δ y) :=
          (continuous_const.inner continuous_id).measurable.mul hΔ_meas
        rw [canonIsoLaw_zero_eq_map_smul,
          integral_map hsmul_meas.aemeasurable hint_meas.aestronglyMeasurable] at hnull1
        have hF_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪a, α • x⟫ * Δ (α • x))
            (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
          refine ((integrable_norm_mul_exp_norm_gaussian _ 0).const_mul α).mono'
            (((continuous_const.inner (continuous_id.const_smul α)).measurable.mul
              (hΔ_meas.comp hsmul_meas)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
          have h1 : |⟪a, α • x⟫| ≤ α * ‖x‖ := by
            rw [real_inner_smul_right, abs_mul, abs_of_pos hα]
            exact mul_le_mul_of_nonneg_left
              (by simpa [ha1] using abs_real_inner_le_norm a x) hα.le
          change |⟪a, α • x⟫ * Δ (α • x)| ≤ α * ((1 + ‖x‖) * Real.exp (0 * ‖x‖))
          rw [abs_mul, zero_mul, Real.exp_zero, mul_one]
          calc |⟪a, α • x⟫| * |Δ (α • x)|
              ≤ (α * ‖x‖) * 1 := mul_le_mul h1 (hΔ_bd _) (abs_nonneg _) (by positivity)
            _ ≤ α * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
        rw [stdGaussian_polar_integral_eq hN1_nat eS
          (F := fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪a, α • x⟫ * Δ (α • x))
          (((continuous_const.inner (continuous_id.const_smul α)).measurable.mul
            (hΔ_meas.comp hsmul_meas))) hF_int] at hnull1
        have hae_u : (fun u : ℝ ↦ ∫ d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            ⟪a, α • (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))⟫ *
              Δ (α • (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N))))
            ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))) =ᵐ[chiSquaredMeasure (N : ℝ)]
            fun u ↦ g₂ (α ^ 2 * u) := by
          filter_upwards [ae_nonneg_chiSquaredMeasure (N : ℝ)] with u hu
          have hpull : (fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
              ⟪a, α • (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N)))⟫ *
                Δ (α • (Real.sqrt u • (d : EuclideanSpace ℝ (Fin N))))) =
              fun d : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
                Real.sqrt (α ^ 2 * u) *
                  (⟪a, (d : EuclideanSpace ℝ (Fin N))⟫ *
                    Δ (Real.sqrt (α ^ 2 * u) • (d : EuclideanSpace ℝ (Fin N)))) := by
            ext d
            rw [smul_smul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le, real_inner_smul_right]
            ring
          rw [hpull, integral_const_mul]
        rw [integral_congr_ae hae_u, chiSquared_integral_scale_eq_exp_tilt hN1_nat hα, ht_eq]
          at hnull1
        exact (mul_eq_zero.mp hnull1).resolve_left (Real.rpow_pos_of_pos (sq_pos_of_pos hα) _).ne'
    have hψ₂_zero : ψ₂ =ᵐ[chiSquaredMeasure (N : ℝ)] 0 := by
      filter_upwards [hg₂_zero, ae_pos_chiSquaredMeasure hNpos] with v hv hvpos
      exact (mul_eq_zero.mp hv).resolve_left (Real.sqrt_pos.mpr hvpos).ne'
    let μ₁ := (θ₁ - θ₀) * Real.sqrt (infoScalar h H N)
    let Q₀₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
      (α₁ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))
    have hdiff_eq : testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ₁ α₁) -
        testPower φ (modelLaw h H N θ₁ α₁) =
        Real.exp (-μ₁ ^ 2 / (2 * α₁ ^ 2)) *
          ∫ y, Δ y * Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, y⟫) ∂Q₀₁ := by
      have h1 : testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ₁ α₁) =
          ∫ y, ΦStar y ∂(multivariateGaussian (μ₁ • a)
            (α₁ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) := by
        have hcomp : twoSidedTTest h H N θ₀ β = ΦStar ∘ e := by
          ext z; dsimp only [ΦStar, Function.comp_apply]; rw [e.symm_apply_apply]
        rw [testPower_def, hcomp]
        simp_rw [Function.comp_apply]
        rw [← integral_map e.measurable.aemeasurable hΦStar_meas.aestronglyMeasurable,
          map_whitenShiftEquiv_modelLaw hh hm hH hN1_nat]
      have h2 : testPower φ (modelLaw h H N θ₁ α₁) =
          ∫ y, Φ y ∂(multivariateGaussian (μ₁ • a)
            (α₁ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) := by
        have hcomp : φ = Φ ∘ e := by
          ext z; dsimp only [Φ, Function.comp_apply]; rw [e.symm_apply_apply]
        rw [testPower_def, hcomp]
        simp_rw [Function.comp_apply]
        rw [← integral_map e.measurable.aemeasurable hΦ_meas.aestronglyMeasurable,
          map_whitenShiftEquiv_modelLaw hh hm hH hN1_nat]
      have hQ1 : IsProbabilityMeasure (multivariateGaussian (μ₁ • a)
          (α₁ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) := inferInstance
      have hInt1 : Integrable ΦStar (multivariateGaussian (μ₁ • a)
          (α₁ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) :=
        (isRandomizedTest_iff.mpr ⟨hΦStar_meas, fun y ↦
          (isRandomizedTest_twoSidedTTest h H N θ₀ β).mem_Icc _⟩).integrable _
      have hInt2 : Integrable Φ (multivariateGaussian (μ₁ • a)
          (α₁ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) :=
        (isRandomizedTest_iff.mpr ⟨hΦ_meas, fun y ↦ hφ.mem_Icc _⟩).integrable _
      rw [h1, h2, ← integral_sub hInt1 hInt2, canonIsoLaw_eq_withDensity a ha1 μ₁ hα₁]
      have hm_dens : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
          Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, y⟫ - μ₁ ^ 2 / (2 * α₁ ^ 2))) :=
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_const.inner continuous_id)).sub
            continuous_const)).measurable
      rw [← testPower_def Δ, testPower_withDensity_ofReal Q₀₁ hm_dens
        (fun _ ↦ (Real.exp_pos _).le) Δ]
      have hexp_s (y : EuclideanSpace ℝ (Fin N)) :
          Δ y * Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, y⟫ - μ₁ ^ 2 / (2 * α₁ ^ 2)) =
            Real.exp (-μ₁ ^ 2 / (2 * α₁ ^ 2)) * (Δ y * Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, y⟫)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      simp_rw [hexp_s, integral_const_mul]
    have hnonneg : 0 ≤ ∫ y, Δ y * Real.exp ((μ₁ / α₁ ^ 2) * ⟪a, y⟫) ∂Q₀₁ :=
      umpu_stepC_nonneg hN ha1 hΦStar_meas hΦ_meas
        (fun y ↦ (isRandomizedTest_twoSidedTTest h H N θ₀ β).mem_Icc (e.symm y))
        (fun y ↦ hφ.mem_Icc (e.symm y)) hk_mem.1 hae_sph hΦStar_sph hψ₁_zero hψ₂_zero μ₁ hα₁
    have hdiff_nonneg : 0 ≤ testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ₁ α₁) -
        testPower φ (modelLaw h H N θ₁ α₁) := by
      rw [hdiff_eq]; exact mul_nonneg (Real.exp_pos _).le hnonneg
    linarith
  refine ⟨isRandomizedTest_twoSidedTTest h H N θ₀ β,
    fun α hα ↦ testPower_twoSidedTTest_null_modelLaw hh hm hH hN θ₀ hα hβ,
    fun θ α hθ hα ↦ ?_, hUMPU⟩
  have hconst : IsRandomizedTest (fun _ : EuclideanSpace ℝ (Fin N) ↦ β) :=
    isRandomizedTest_const ⟨hβ.1.le, hβ.2.le⟩
  have hpow (θ' α' : ℝ) :
      testPower (fun _ : EuclideanSpace ℝ (Fin N) ↦ β) (modelLaw h H N θ' α') = β := by
    have : IsProbabilityMeasure (modelLaw h H N θ' α') := isProbabilityMeasure_modelLaw h H N θ' α'
    rw [testPower_const, probReal_univ, mul_one]
  calc β = testPower (fun _ : EuclideanSpace ℝ (Fin N) ↦ β) (modelLaw h H N θ α) :=
        (hpow θ α).symm
    _ ≤ testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ α) :=
        hUMPU _ hconst (fun α' _ ↦ (hpow θ₀ α').le) (fun θ' α' _ _ ↦ (hpow θ' α').ge)
          θ α hθ hα

end UMPUProof

end Papers.arxiv_2609_16976
