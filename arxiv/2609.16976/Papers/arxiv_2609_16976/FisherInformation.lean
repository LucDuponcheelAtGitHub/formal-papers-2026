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

public import Papers.arxiv_2609_16976.Optimality
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Basic

import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Fisher Information Matrix and Cramér–Rao Analysis

DQM, exact diagonal Fisher information matrix of `(θ, α²)`, Cramér–Rao attainment for `θ̂`, and
strict Cramér–Rao non-attainment for `α²` (Proposition 3.10, Remark 2.2)
for `arXiv:2609.16976`, formalized under standard Lean axioms.
-/

public section

open Filter Finset InformationTheory Matrix MeasureTheory Metric ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section ScoreOperator

/-- Law of `Z` parameterized by `ψ = (θ, s)` with `s = α²` (`modelLaw h H N θ √s`). -/
noncomputable def modelLawVec (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (ψ : Fin 2 → ℝ) :
    Measure (EuclideanSpace ℝ (Fin N)) := modelLaw h H N (ψ 0) (Real.sqrt (ψ 1))

lemma modelLawVec_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (ψ : Fin 2 → ℝ) :
    modelLawVec h H N ψ = modelLaw h H N (ψ 0) (Real.sqrt (ψ 1)) := by rfl

@[simp] theorem modelLawVec_apply (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ s : ℝ) :
    modelLawVec h H N ![θ, s] = modelLaw h H N θ (Real.sqrt s) := by simp [modelLawVec_def]

theorem modelLawVec_sq (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    modelLawVec h H N ![θ, α ^ 2] = modelLaw h H N θ α := by
  rw [modelLawVec_apply, Real.sqrt_sq hα]

/-- Pointwise `θ`-score `(Tᵀ Γ_H⁻¹ (z - θ₀ T)) / s₀` (`s₀ = α₀²`). -/
noncomputable def scoreThetaFun (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ s₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ₀ • obsTimeVec h N))) / s₀

lemma scoreThetaFun_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ s₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : scoreThetaFun h H N θ₀ s₀ z =
      (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ₀ • obsTimeVec h N))) / s₀ := by
  rfl

/-- Pointwise `α²`-score `-N / (2 s₀) + Q(θ₀) / (2 s₀²)` (`s₀ = α₀²`). -/
noncomputable def scoreScaleFun (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ s₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -((N : ℝ) / (2 * s₀)) + quadResidual h H N z.ofLp θ₀ / (2 * s₀ ^ 2)

lemma scoreScaleFun_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ s₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : scoreScaleFun h H N θ₀ s₀ z =
      -((N : ℝ) / (2 * s₀)) + quadResidual h H N z.ofLp θ₀ / (2 * s₀ ^ 2) := by
  rfl

private lemma obsTimeLp_ofLp_eq (h : ℝ) (N : ℕ) : (obsTimeLp h N).ofLp = obsTimeVec h N :=
  funext fun i ↦ obsTimeLp_apply h N i

private lemma sub_obsTimeLp_ofLp (h : ℝ) (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) (a : ℝ) :
    (z - a • obsTimeLp h N).ofLp = z.ofLp - a • obsTimeVec h N :=
  funext fun i ↦ by simp [obsTimeLp_apply]

private noncomputable def whitenedVec (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (θ₀ s₀ : ℝ) (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (Real.sqrt s₀)⁻¹ • whitenMap h H N (z - θ₀ • obsTimeLp h N)

private lemma hasLaw_whitenedVec {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ₀ : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasLaw (whitenedVec h H N θ₀ s₀) (stdGaussian (EuclideanSpace ℝ (Fin N)))
      (modelLawVec h H N ![θ₀, s₀]) := by
  rw [modelLawVec_apply]
  exact hasLaw_whitenMap_stdGaussian_modelLaw hh hm hH N θ₀ (Real.sqrt_pos.mpr hs₀).ne'

private lemma hasLaw_inner_stdGaussian_unit {N : ℕ} {a : EuclideanSpace ℝ (Fin N)}
    (ha : ‖a‖ = 1) : HasLaw (fun v : EuclideanSpace ℝ (Fin N) ↦ ⟪a, v⟫) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) := innerSL ℝ a
  refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
  change (stdGaussian (EuclideanSpace ℝ (Fin N))).map L = gaussianReal 0 1
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, ha]; norm_num

private lemma scoreThetaFun_eq_inner {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (z : EuclideanSpace ℝ (Fin N)) : scoreThetaFun h H N θ₀ s₀ z =
      (Real.sqrt (infoScalar h H N) / Real.sqrt s₀) *
        ⟪canonUnitVec h H N, whitenedVec h H N θ₀ s₀ z⟫ := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  rw [whitenedVec, canonUnitVec_def, real_inner_smul_left, real_inner_smul_right,
    inner_whitenMap_eq hh hm hH N, obsTimeLp_ofLp_eq, scoreThetaFun_def, sub_obsTimeLp_ofLp]
  field_simp [(Real.sqrt_pos.mpr hd).ne', (Real.sqrt_pos.mpr hs₀).ne']
  rw [Real.sq_sqrt hs₀.le]

private lemma scoreScaleFun_eq_norm_sq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ₀ : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (z : EuclideanSpace ℝ (Fin N)) : scoreScaleFun h H N θ₀ s₀ z =
      (‖whitenedVec h H N θ₀ s₀ z‖ ^ 2 - (N : ℝ)) / (2 * s₀) := by
  have hnorm : ‖whitenedVec h H N θ₀ s₀ z‖ ^ 2 = s₀⁻¹ * quadResidual h H N z.ofLp θ₀ := by
    rw [whitenedVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt hs₀.le, ← real_inner_self_eq_norm_sq, inner_whitenMap_eq hh hm hH N,
      quadResidual_def, sub_obsTimeLp_ofLp]
  rw [scoreScaleFun_def, hnorm]; field_simp [hs₀.ne']; ring

private lemma memLp_id_chiSquared {k : ℝ} (hk : 0 < k) :
    MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure k) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (((integrable_rpow_chiSquaredMeasure_iff hk 2).mpr (by linarith)).congr
      (by filter_upwards [ae_nonneg_chiSquaredMeasure k] with x _; simp))

private lemma memLp_scoreThetaFun {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : MemLp (scoreThetaFun h H N θ₀ s₀) 2 (modelLawVec h H N ![θ₀, s₀]) := by
  have hinner := (hasLaw_inner_stdGaussian_unit (norm_canonUnitVec hh hm hH hN)).comp
    (hasLaw_whitenedVec hh hm hH N θ₀ hs₀)
  have hmem : MemLp (fun z ↦ ⟪canonUnitVec h H N, whitenedVec h H N θ₀ s₀ z⟫) 2
      (modelLawVec h H N ![θ₀, s₀]) := by
    refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable hinner.aemeasurable).mp ?_
    rw [hinner.map_eq]; exact memLp_id_gaussianReal 2
  exact MemLp.ae_eq (ae_of_all _ fun z ↦ (scoreThetaFun_eq_inner hh hm hH hN θ₀ hs₀ z).symm)
    (hmem.const_mul _)

private lemma memLp_scoreScaleFun {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : MemLp (scoreScaleFun h H N θ₀ s₀) 2 (modelLawVec h H N ![θ₀, s₀]) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hV := (hasLaw_whitenedVec hh hm hH N θ₀ hs₀).norm_sq_stdGaussian
  rw [finrank_euclideanSpace_fin] at hV
  have hnorm : MemLp (fun z ↦ ‖whitenedVec h H N θ₀ s₀ z‖ ^ 2) 2
      (modelLawVec h H N ![θ₀, s₀]) := by
    refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable hV.aemeasurable).mp ?_
    rw [hV.map_eq]; exact memLp_id_chiSquared hNpos
  let _ : IsProbabilityMeasure (modelLawVec h H N ![θ₀, s₀]) := by
    rw [modelLawVec_apply, modelLaw_def]; infer_instance
  exact MemLp.ae_eq (ae_of_all _ fun z ↦ (scoreScaleFun_eq_norm_sq hh hm hH N θ₀ hs₀ z).symm)
    (((hnorm.sub (memLp_const (N : ℝ))).const_mul (2 * s₀)⁻¹).ae_eq
      (ae_of_all _ fun z ↦ by simp [div_eq_mul_inv, mul_comm]))

/-- Linear `L²` score operator `(v₀, v₁) ↦ v₀ • scoreTheta + v₁ • scoreScale` at `(θ₀, s₀)`. -/
noncomputable def mmfbmScoreOp {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (modelLawVec h H N ![θ₀, s₀]) :=
  let lpθ := (memLp_scoreThetaFun hh hm hH hN θ₀ hs₀).toLp (scoreThetaFun h H N θ₀ s₀)
  let lps := (memLp_scoreScaleFun hh hm hH hN θ₀ hs₀).toLp (scoreScaleFun h H N θ₀ s₀)
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0 • lpθ + v 1 • lps
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }

theorem mmfbmScoreOp_apply_ae {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (v : Fin 2 → ℝ) :
    ((mmfbmScoreOp hh hm hH hN θ₀ hs₀ v : Lp ℝ 2 (modelLawVec h H N ![θ₀, s₀])) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[modelLawVec h H N ![θ₀, s₀]]
      fun z ↦ v 0 * scoreThetaFun h H N θ₀ s₀ z + v 1 * scoreScaleFun h H N θ₀ s₀ z := by
  let lpθ := (memLp_scoreThetaFun hh hm hH hN θ₀ hs₀).toLp (scoreThetaFun h H N θ₀ s₀)
  let lps := (memLp_scoreScaleFun hh hm hH hN θ₀ hs₀).toLp (scoreScaleFun h H N θ₀ s₀)
  change ((v 0 • lpθ + v 1 • lps : Lp ℝ 2 (modelLawVec h H N ![θ₀, s₀])) :
    EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[modelLawVec h H N ![θ₀, s₀]] _
  filter_upwards [Lp.coeFn_add (v 0 • lpθ) (v 1 • lps), Lp.coeFn_smul (v 0) lpθ,
    Lp.coeFn_smul (v 1) lps, (memLp_scoreThetaFun hh hm hH hN θ₀ hs₀).coeFn_toLp,
    (memLp_scoreScaleFun hh hm hH hN θ₀ hs₀).coeFn_toLp] with z hz ha1 ha2 ht hs'
  rw [hz, Pi.add_apply, ha1, ha2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ht, hs']

end ScoreOperator

section DQM

private lemma volume_absCont_modelLawVec {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ₀ : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) ≪ modelLawVec h H N ![θ₀, s₀] := by
  have hsΓ : (s₀ • mmfbmCovMatrix h H N).PosDef := (posDef_mmfbmCovMatrix hh hm hH N).smul hs₀
  rw [modelLawVec_apply, modelLaw_def, Real.sq_sqrt hs₀.le,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hsΓ]
  refine Measure.AbsolutelyContinuous.mk fun A hA hzero ↦ ?_
  rw [withDensity_apply _ hA, lintegral_eq_zero_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)] at hzero
  have hfalse : ∀ᵐ z ∂(volume.restrict A), False := by
    filter_upwards [hzero] with z hz
    exact (TauCeti.Probability.multivariateGaussianPDF_pos hsΓ.det_pos _ z).ne' hz
  simpa using ae_iff.mp hfalse

private lemma inner_inv_smul_cov_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (z : EuclideanSpace ℝ (Fin N))
    (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : ⟪z - a • obsTimeLp h N,
        (σ • mmfbmCovMatrix h H N)⁻¹.toEuclideanLin (z - a • obsTimeLp h N)⟫ =
      quadResidual h H N z.ofLp a / σ := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hinv : (σ • mmfbmCovMatrix h H N)⁻¹ = σ⁻¹ • (mmfbmCovMatrix h H N)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσ, one_smul,
      Matrix.nonsing_inv_mul _ hΓ.det_pos.ne'.isUnit]
  have hrow (i : Fin N) : ((σ • mmfbmCovMatrix h H N)⁻¹.toEuclideanLin
      (z - a • obsTimeLp h N)) i =
        σ⁻¹ * ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - a • obsTimeVec h N)) i := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply, hinv,
      sub_obsTimeLp_ofLp]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [PiLp.inner_apply, quadResidual_def, div_eq_mul_inv, mul_comm _ σ⁻¹]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, sub_obsTimeLp_ofLp]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hrow i]; ring

private lemma quadResidual_shift {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (z : EuclideanSpace ℝ (Fin N))
    (θ₀ a : ℝ) : quadResidual h H N z.ofLp (θ₀ + a) = quadResidual h H N z.ofLp θ₀ -
      2 * a * (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ₀ • obsTimeVec h N))) +
      a ^ 2 * infoScalar h H N := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hcross : z.ofLp ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ obsTimeVec h N) =
      obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z.ofLp) := by
    conv_lhs => rw [dotProduct_comm, ← hΓ.inv.isHermitian.isSymm.eq, Matrix.mulVec_transpose,
      ← dotProduct_mulVec]
  have hsub : z.ofLp - (θ₀ + a) • obsTimeVec h N =
      (z.ofLp - θ₀ • obsTimeVec h N) - a • obsTimeVec h N := by ext i; simp [add_smul]; ring
  rw [quadResidual_def, quadResidual_def, infoScalar_def, hsub]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]; rw [hcross]; ring

private lemma abs_scoreCross_le {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (z : EuclideanSpace ℝ (Fin N))
    (θ₀ : ℝ) : |obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ₀ • obsTimeVec h N))| ≤
      Real.sqrt (infoScalar h H N) * Real.sqrt (quadResidual h H N z.ofLp θ₀) := by
  have h1 : obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ₀ • obsTimeVec h N)) =
      ⟪whitenMap h H N (obsTimeLp h N), whitenMap h H N (z - θ₀ • obsTimeLp h N)⟫ := by
    rw [inner_whitenMap_eq hh hm hH N, obsTimeLp_ofLp_eq, sub_obsTimeLp_ofLp]
  have hnT : ‖whitenMap h H N (obsTimeLp h N)‖ = Real.sqrt (infoScalar h H N) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      inner_whitenMap_eq hh hm hH N, obsTimeLp_ofLp_eq, ← infoScalar_def]
  have hnz : ‖whitenMap h H N (z - θ₀ • obsTimeLp h N)‖ =
      Real.sqrt (quadResidual h H N z.ofLp θ₀) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      inner_whitenMap_eq hh hm hH N, quadResidual_def, sub_obsTimeLp_ofLp]
  rw [h1, ← hnT, ← hnz]; exact abs_real_inner_le_norm _ _

private lemma hasDerivAt_div_eq_slope {f f' : ℝ → ℝ} {δ t : ℝ} (hf0 : f 0 = 0)
    (hd : ∀ c ∈ Set.Ioo (-δ) δ, HasDerivAt f (f' c) c) (ht0 : t ≠ 0) (htδ : |t| < δ) :
    ∃ c, |c| < |t| ∧ f t / t = f' c := by
  have ⟨htl, htu⟩ := abs_lt.mp htδ
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' ht_neg
      (fun x hx ↦ (hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ⟨c, by rw [abs_of_neg hc.2, abs_of_neg ht_neg]; linarith [hc.1],
      by rw [hs, hf0, zero_sub, zero_sub, neg_div_neg_eq]⟩
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' ht_pos
      (fun x hx ↦ (hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ⟨c, by rw [abs_of_pos hc.1, abs_of_pos ht_pos]; linarith [hc.2],
      by rw [hs, hf0, sub_zero, sub_zero]⟩

private lemma exists_hasDerivAt_eq_mul {f f' : ℝ → ℝ} {δ t : ℝ} (hf0 : f 0 = 0)
    (hd : ∀ c ∈ Set.Ioo (-δ) δ, HasDerivAt f (f' c) c) (htδ : |t| < δ) :
    ∃ c, |c| ≤ |t| ∧ f t = f' c * t := by
  by_cases ht0 : t = 0
  · exact ⟨0, by simp, by simp [ht0, hf0]⟩
  · obtain ⟨c, hc, hs⟩ := hasDerivAt_div_eq_slope hf0 hd ht0 htδ
    exact ⟨c, hc.le, by rw [← hs, div_mul_cancel₀ _ ht0]⟩

private lemma abs_div_le_of_le {a A d dMin : ℝ} (ha : |a| ≤ A) (hdMin : 0 < dMin)
    (hd : dMin ≤ d) : |a / d| ≤ A / dMin := by
  have hd_pos : 0 < d := lt_of_lt_of_le hdMin hd
  rw [abs_div, abs_of_pos hd_pos]
  exact (div_le_div_of_nonneg_right ha hd_pos.le).trans
    (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) ha) hdMin hd)

private noncomputable def dqmW (n₀ d s₀ v₀ v₁ q₀ q₁ t : ℝ) : ℝ :=
  -(n₀ / 4) * (Real.log (s₀ + t * v₁) - Real.log s₀) + q₀ / (4 * s₀) -
    (q₀ - 2 * (t * v₀) * q₁ + (t * v₀) ^ 2 * d) / (4 * (s₀ + t * v₁))

private noncomputable def dqmW' (n₀ d s₀ v₀ v₁ q₀ q₁ t : ℝ) : ℝ :=
  (-(n₀ * v₁) + (2 * v₀ * q₁ - 2 * t * v₀ ^ 2 * d)) / (4 * (s₀ + t * v₁)) +
    v₁ * (q₀ - 2 * (t * v₀) * q₁ + (t * v₀) ^ 2 * d) / (4 * (s₀ + t * v₁) ^ 2)

private noncomputable def dqmA1 (n₀ d s₀ v₀ v₁ : ℝ) : ℝ :=
  (n₀ * |v₁| + (2 * |v₀| * Real.sqrt d + 2 * v₀ ^ 2 * d)) / (4 * (4 * s₀ / 5)) +
    |v₁| * (1 + 2 * |v₀| * Real.sqrt d + v₀ ^ 2 * d) / (4 * (4 * s₀ / 5) ^ 2)

private noncomputable def dqmA2 (n₀ d s₀ v₀ v₁ : ℝ) : ℝ :=
  (n₀ * v₁ ^ 2 + 2 * |v₀| * |v₁| * Real.sqrt d) / (4 * (4 * s₀ / 5) * s₀) +
    2 * v₀ ^ 2 * d / (4 * (4 * s₀ / 5)) +
    |v₁| * (2 * |v₀| * Real.sqrt d + v₀ ^ 2 * d) / (4 * (4 * s₀ / 5) ^ 2) +
    v₁ ^ 2 * (s₀ + 6 * s₀ / 5) / (4 * (4 * s₀ / 5) ^ 2 * s₀ ^ 2)

private noncomputable def dqmC0 (n₀ d s₀ v₀ : ℝ) : ℝ :=
  n₀ / 4 * |Real.log (4 / 5)| + 4 * s₀ * (5 * |v₀| * Real.sqrt d / (8 * s₀)) ^ 2

private lemma dqmW_zero {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (n₀ d v₀ v₁ q₀ q₁ : ℝ) :
    dqmW n₀ d s₀ v₀ v₁ q₀ q₁ 0 = 0 := by
  simp only [dqmW, zero_mul, add_zero, sub_self, mul_zero, sub_zero]; field_simp [hs₀]; ring

private lemma hasDerivAt_dqmW (n₀ d s₀ v₀ v₁ q₀ q₁ c : ℝ) (hs : 0 < s₀ + c * v₁) :
    HasDerivAt (dqmW n₀ d s₀ v₀ v₁ q₀ q₁) (dqmW' n₀ d s₀ v₀ v₁ q₀ q₁ c) c := by
  have hs_der : HasDerivAt (fun x ↦ s₀ + x * v₁) v₁ c := by
    simpa using ((hasDerivAt_id c).mul_const v₁).const_add s₀
  have hlog : HasDerivAt
      (fun x ↦ -(n₀ / 4) * (Real.log (s₀ + x * v₁) - Real.log s₀) + q₀ / (4 * s₀))
      (-(n₀ * v₁) / (4 * (s₀ + c * v₁))) c := by
    convert ((hs_der.log hs.ne').sub_const (Real.log s₀)).const_mul (-(n₀ / 4))
      |>.add_const (q₀ / (4 * s₀)) using 1; field_simp [hs.ne']
  have hx : HasDerivAt (fun x ↦ x * v₀) v₀ c := by simpa using (hasDerivAt_id c).mul_const v₀
  have hnum : HasDerivAt (fun x ↦ q₀ - 2 * (x * v₀) * q₁ + (x * v₀) ^ 2 * d)
      (-(2 * v₀ * q₁ - 2 * c * v₀ ^ 2 * d)) c := by
    have h1 := (hx.const_mul 2).mul_const q₁
    have h2 : HasDerivAt (fun x ↦ (x * v₀) ^ 2 * d) (2 * c * v₀ ^ 2 * d) c := by
      convert (hx.pow 2).mul_const d using 1; ring
    convert ((hasDerivAt_const c q₀).sub h1).add h2 using 1; ring
  convert hlog.sub (hnum.div (hs_der.const_mul 4) (by linarith)) using 1
  · ext x; simp [dqmW]
  · simp only [dqmW']; field_simp [hs.ne']; ring

private lemma dqmW'_sub_eq (n₀ d s₀ v₀ v₁ q₀ q₁ c s : ℝ) (hs₀ : s₀ ≠ 0) (hs : s ≠ 0)
    (hcs : s = s₀ + c * v₁) :
    (-(n₀ * v₁) + (2 * v₀ * q₁ - 2 * c * v₀ ^ 2 * d)) / (4 * s) +
      v₁ * (q₀ - 2 * (c * v₀) * q₁ + (c * v₀) ^ 2 * d) / (4 * s ^ 2) -
      ((-(n₀ * v₁) + 2 * v₀ * q₁) / (4 * s₀) + v₁ * q₀ / (4 * s₀ ^ 2)) =
    c * ((n₀ * v₁ ^ 2 - 2 * v₀ * v₁ * q₁) / (4 * s * s₀) - 2 * v₀ ^ 2 * d / (4 * s) +
      v₁ * (-2 * v₀ * q₁ + c * v₀ ^ 2 * d) / (4 * s ^ 2) -
      v₁ ^ 2 * q₀ * (s₀ + s) / (4 * s ^ 2 * s₀ ^ 2)) := by
  field_simp [hs₀, hs]; subst hcs; ring

private lemma dqmW'_bounds (n₀ d s₀ v₀ v₁ q₀ q₁ c : ℝ) (hn : 0 ≤ n₀) (hd : 0 < d)
    (hs₀ : 0 < s₀) (hs_lo : 4 * s₀ / 5 ≤ s₀ + c * v₁) (hs_hi : s₀ + c * v₁ ≤ 6 * s₀ / 5)
    (hc1 : |c| ≤ 1) (hq0 : 0 ≤ q₀) (hq1 : |q₁| ≤ Real.sqrt d * Real.sqrt q₀) :
    |dqmW' n₀ d s₀ v₀ v₁ q₀ q₁ c| ≤ dqmA1 n₀ d s₀ v₀ v₁ * (1 + q₀) ∧
      |dqmW' n₀ d s₀ v₀ v₁ q₀ q₁ c - dqmW' n₀ d s₀ v₀ v₁ q₀ q₁ 0| ≤
        dqmA2 n₀ d s₀ v₀ v₁ * (1 + q₀) * |c| := by
  have hs : 0 < s₀ + c * v₁ := lt_of_lt_of_le (by positivity) hs_lo
  have h1q : 1 ≤ 1 + q₀ := by linarith
  have hq0_le : q₀ ≤ 1 + q₀ := by linarith
  have hq1_le : |q₁| ≤ Real.sqrt d * (1 + q₀) := hq1.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [Real.sq_sqrt hq0, Real.sqrt_nonneg q₀]) (Real.sqrt_nonneg _))
  have hc2 : |c| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c]
  have hA : |-(n₀ * v₁) + (2 * v₀ * q₁ - 2 * c * v₀ ^ 2 * d)| ≤
      (n₀ * |v₁| + (2 * |v₀| * Real.sqrt d + 2 * v₀ ^ 2 * d)) * (1 + q₀) := by
    have h : |-(n₀ * v₁) + (2 * v₀ * q₁ - 2 * c * v₀ ^ 2 * d)| ≤
        |-(n₀ * v₁)| + (|2 * v₀ * q₁| + |2 * c * v₀ ^ 2 * d|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    simp only [abs_neg, abs_mul, abs_two, abs_of_nonneg hn, abs_pow, sq_abs, abs_of_pos hd] at h
    have ht3 : 2 * |c| * v₀ ^ 2 * d ≤ 2 * 1 * v₀ ^ 2 * d * (1 + q₀) := by
      have h1 : 2 * |c| * v₀ ^ 2 * d ≤ 2 * 1 * v₀ ^ 2 * d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 zero_le_two) (sq_nonneg _))
          hd.le
      exact h1.trans (le_mul_of_one_le_right (by positivity) h1q)
    have ht2 : 2 * |v₀| * |q₁| ≤ 2 * |v₀| * (Real.sqrt d * (1 + q₀)) :=
      mul_le_mul_of_nonneg_left hq1_le (by positivity)
    exact h.trans ((add_le_add (le_mul_of_one_le_right (by positivity) h1q)
      (add_le_add ht2 ht3)).trans_eq (by ring))
  have hBm : |v₁ * (q₀ - 2 * (c * v₀) * q₁ + (c * v₀) ^ 2 * d)| ≤
      |v₁| * (1 + 2 * |v₀| * Real.sqrt d + v₀ ^ 2 * d) * (1 + q₀) := by
    have h : |q₀ - 2 * (c * v₀) * q₁ + (c * v₀) ^ 2 * d| ≤
        (|q₀| + |2 * (c * v₀) * q₁|) + |(c * v₀) ^ 2 * d| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    simp only [abs_of_nonneg hq0, abs_mul, abs_two, abs_pow, abs_of_pos hd] at h
    have hcv_le : |c| * |v₀| ≤ 1 * |v₀| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
    have ht2 : 2 * (|c| * |v₀|) * |q₁| ≤ 2 * (1 * |v₀|) * (Real.sqrt d * (1 + q₀)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcv_le zero_le_two) hq1_le (abs_nonneg _)
        (by positivity)
    have ht3 : (|c| * |v₀|) ^ 2 * d ≤ (1 * |v₀|) ^ 2 * d * (1 + q₀) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcv_le 2) hd.le).trans
        (le_mul_of_one_le_right (by positivity) h1q)
    have hB : |q₀ - 2 * (c * v₀) * q₁ + (c * v₀) ^ 2 * d| ≤
        (1 + 2 * |v₀| * Real.sqrt d + v₀ ^ 2 * d) * (1 + q₀) := by
      rw [one_mul, sq_abs] at ht3
      exact h.trans ((add_le_add (add_le_add hq0_le ht2) ht3).trans_eq (by ring))
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hB (abs_nonneg _)).trans_eq (by ring)
  have hb1 : |dqmW' n₀ d s₀ v₀ v₁ q₀ q₁ c| ≤ dqmA1 n₀ d s₀ v₀ v₁ * (1 + q₀) := by
    have ht1 := abs_div_le_of_le (d := 4 * (s₀ + c * v₁)) (dMin := 4 * (4 * s₀ / 5)) hA
      (by positivity) (mul_le_mul_of_nonneg_left hs_lo zero_le_four)
    have ht2 := abs_div_le_of_le (d := 4 * (s₀ + c * v₁) ^ 2) (dMin := 4 * (4 * s₀ / 5) ^ 2) hBm
      (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs_lo 2) zero_le_four)
    dsimp [dqmA1]; rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hn1 : |n₀ * v₁ ^ 2 - 2 * v₀ * v₁ * q₁| ≤
      (n₀ * v₁ ^ 2 + 2 * |v₀| * |v₁| * Real.sqrt d) * (1 + q₀) := by
    have h := abs_sub (n₀ * v₁ ^ 2) (2 * v₀ * v₁ * q₁)
    simp only [abs_mul, abs_two, abs_pow, sq_abs, abs_of_nonneg hn] at h
    have ht2 : 2 * |v₀| * |v₁| * |q₁| ≤ 2 * |v₀| * |v₁| * Real.sqrt d * (1 + q₀) :=
      (mul_le_mul_of_nonneg_left hq1_le (by positivity)).trans_eq (by ring)
    exact h.trans ((add_le_add (le_mul_of_one_le_right (by positivity) h1q) ht2).trans_eq (by ring))
  have hn3 : |v₁ * (-2 * v₀ * q₁ + c * v₀ ^ 2 * d)| ≤
      |v₁| * (2 * |v₀| * Real.sqrt d + v₀ ^ 2 * d) * (1 + q₀) := by
    have h := abs_add_le (-2 * v₀ * q₁) (c * v₀ ^ 2 * d)
    simp only [abs_mul, abs_neg, abs_two, abs_pow, sq_abs, abs_of_pos hd] at h
    have ht1 : 2 * |v₀| * |q₁| ≤ 2 * |v₀| * Real.sqrt d * (1 + q₀) :=
      (mul_le_mul_of_nonneg_left hq1_le (by positivity)).trans_eq (by ring)
    have ht2 : |c| * v₀ ^ 2 * d ≤ v₀ ^ 2 * d * (1 + q₀) := by
      have h2 : |c| * v₀ ^ 2 * d ≤ v₀ ^ 2 * d :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)) hd.le).trans_eq
          (by ring)
      exact h2.trans (le_mul_of_one_le_right (by positivity) h1q)
    have h1 : |-2 * v₀ * q₁ + c * v₀ ^ 2 * d| ≤
        (2 * |v₀| * Real.sqrt d + v₀ ^ 2 * d) * (1 + q₀) :=
      h.trans ((add_le_add ht1 ht2).trans_eq (by ring))
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
  have hd1 := abs_div_le_of_le (d := 4 * (s₀ + c * v₁) * s₀) (dMin := 4 * (4 * s₀ / 5) * s₀) hn1
    (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_lo zero_le_four) hs₀.le)
  have hd2 := abs_div_le_of_le (d := 4 * (s₀ + c * v₁)) (dMin := 4 * (4 * s₀ / 5))
    (show |2 * v₀ ^ 2 * d| ≤ 2 * v₀ ^ 2 * d * (1 + q₀) by
      rw [abs_of_nonneg (by positivity)]; exact le_mul_of_one_le_right (by positivity) h1q)
    (by positivity) (mul_le_mul_of_nonneg_left hs_lo zero_le_four)
  have hd3 := abs_div_le_of_le (d := 4 * (s₀ + c * v₁) ^ 2) (dMin := 4 * (4 * s₀ / 5) ^ 2) hn3
    (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs_lo 2) zero_le_four)
  have hd4 := abs_div_le_of_le (d := 4 * (s₀ + c * v₁) ^ 2 * s₀ ^ 2)
    (dMin := 4 * (4 * s₀ / 5) ^ 2 * s₀ ^ 2)
    (show |v₁ ^ 2 * q₀ * (s₀ + (s₀ + c * v₁))| ≤ v₁ ^ 2 * (s₀ + 6 * s₀ / 5) * (1 + q₀) by
      rw [abs_of_nonneg (by positivity)]
      have h4a : v₁ ^ 2 * q₀ * (s₀ + (s₀ + c * v₁)) ≤ v₁ ^ 2 * (1 + q₀) * (s₀ + 6 * s₀ / 5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq0_le (sq_nonneg _)) (add_le_add le_rfl hs_hi)
          (by positivity) (by positivity)
      exact h4a.trans_eq (by ring))
    (by positivity)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs_lo 2) zero_le_four)
      (sq_nonneg _))
  refine ⟨hb1, ?_⟩
  have hdiff : dqmW' n₀ d s₀ v₀ v₁ q₀ q₁ c - dqmW' n₀ d s₀ v₀ v₁ q₀ q₁ 0 =
      c * ((n₀ * v₁ ^ 2 - 2 * v₀ * v₁ * q₁) / (4 * (s₀ + c * v₁) * s₀) -
        2 * v₀ ^ 2 * d / (4 * (s₀ + c * v₁)) +
        v₁ * (-2 * v₀ * q₁ + c * v₀ ^ 2 * d) / (4 * (s₀ + c * v₁) ^ 2) -
        v₁ ^ 2 * q₀ * (s₀ + (s₀ + c * v₁)) / (4 * (s₀ + c * v₁) ^ 2 * s₀ ^ 2)) := by
    simp only [dqmW', zero_mul, add_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact dqmW'_sub_eq n₀ d s₀ v₀ v₁ q₀ q₁ c (s₀ + c * v₁) hs₀.ne' hs.ne' rfl
  rw [hdiff, abs_mul, mul_comm |c|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have htri : ∀ a₁ a₂ a₃ a₄ : ℝ, |a₁ - a₂ + a₃ - a₄| ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
    fun a₁ a₂ a₃ a₄ ↦ by
      linarith [abs_sub (a₁ - a₂ + a₃) a₄, abs_add_le (a₁ - a₂) a₃, abs_sub a₁ a₂]
  have hsum : |(n₀ * v₁ ^ 2 - 2 * v₀ * v₁ * q₁) / (4 * (s₀ + c * v₁) * s₀)| +
      |2 * v₀ ^ 2 * d / (4 * (s₀ + c * v₁))| +
      |v₁ * (-2 * v₀ * q₁ + c * v₀ ^ 2 * d) / (4 * (s₀ + c * v₁) ^ 2)| +
      |v₁ ^ 2 * q₀ * (s₀ + (s₀ + c * v₁)) / (4 * (s₀ + c * v₁) ^ 2 * s₀ ^ 2)| ≤
      dqmA2 n₀ d s₀ v₀ v₁ * (1 + q₀) := by
    dsimp [dqmA2]; simp only [add_mul, div_mul_eq_mul_div]
    have hd1' : |(n₀ * v₁ ^ 2 - 2 * v₀ * v₁ * q₁) / (4 * (s₀ + c * v₁) * s₀)| ≤
        (n₀ * v₁ ^ 2 * (1 + q₀) + 2 * |v₀| * |v₁| * Real.sqrt d * (1 + q₀)) /
          (4 * (4 * s₀ / 5) * s₀) := by
      convert hd1 using 2; ring
    linarith [hd1', hd2, hd3, hd4]
  exact (htri _ _ _ _).trans hsum

private lemma dqmW_le (n₀ d s₀ v₀ v₁ q₀ q₁ c : ℝ) (hn : 0 ≤ n₀) (hd : 0 < d) (hs₀ : 0 < s₀)
    (hs_lo : 4 * s₀ / 5 ≤ s₀ + c * v₁) (hcv : |c * v₁| ≤ s₀ / 5) (hc1 : |c| ≤ 1)
    (hq0 : 0 ≤ q₀) (hq1 : |q₁| ≤ Real.sqrt d * Real.sqrt q₀) :
    dqmW n₀ d s₀ v₀ v₁ q₀ q₁ c ≤ dqmC0 n₀ d s₀ v₀ + q₀ / (8 * s₀) := by
  set M := 5 * |v₀| * Real.sqrt d / (8 * s₀)
  have hs_pos : 0 < s₀ + c * v₁ := lt_of_lt_of_le (by positivity) hs_lo
  have hcv2 : c * v₁ ≤ s₀ / 5 := (abs_le.mp hcv).2
  have hlog : -(n₀ / 4) * (Real.log (s₀ + c * v₁) - Real.log s₀) ≤
      n₀ / 4 * |Real.log (4 / 5)| := by
    have h1 : Real.log (4 / 5) ≤ Real.log (s₀ + c * v₁) - Real.log s₀ := by
      rw [← Real.log_div hs_pos.ne' hs₀.ne']
      exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hs₀]; linarith)
    nlinarith [show -(Real.log (s₀ + c * v₁) - Real.log s₀) ≤ |Real.log (4 / 5)| by
      linarith [neg_le_abs (Real.log (4 / 5))]]
  have hq0_coeff : q₀ / (4 * s₀) - q₀ / (4 * (s₀ + c * v₁)) ≤ q₀ / (16 * s₀) := by
    rw [show q₀ / (4 * s₀) - q₀ / (4 * (s₀ + c * v₁)) =
        q₀ * (c * v₁) / (4 * s₀ * (s₀ + c * v₁)) by field_simp [hs₀.ne', hs_pos.ne']; ring]
    rcases le_or_gt (c * v₁) 0 with hneg | _
    · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq0 hneg)
        (by positivity)).trans (by positivity)
    · calc q₀ * (c * v₁) / (4 * s₀ * (s₀ + c * v₁))
          ≤ q₀ * (s₀ / 5) / (4 * s₀ * (s₀ + c * v₁)) := by gcongr
        _ ≤ q₀ * (s₀ / 5) / (16 * s₀ ^ 2 / 5) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ = q₀ / (16 * s₀) := by field_simp [hs₀.ne']
  have hq1_term : 2 * (c * v₀) * q₁ / (4 * (s₀ + c * v₁)) ≤ q₀ / (16 * s₀) + 4 * s₀ * M ^ 2 := by
    have hnum : 2 * (c * v₀) * q₁ / (4 * (s₀ + c * v₁)) ≤ M * Real.sqrt q₀ := calc
      _ ≤ |2 * (c * v₀) * q₁ / (4 * (s₀ + c * v₁))| := le_abs_self _
      _ = |c| * |v₀| * |q₁| / (2 * (s₀ + c * v₁)) := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (s₀ + c * v₁)), abs_mul, abs_mul,
            abs_two, abs_mul]; field_simp [hs_pos.ne']; ring
      _ ≤ 1 * |v₀| * (Real.sqrt d * Real.sqrt q₀) / (2 * (4 * s₀ / 5)) := by gcongr
      _ = M * Real.sqrt q₀ := by dsimp [M]; field_simp [hs₀.ne']; ring
    have hsq := sq_nonneg (Real.sqrt q₀ / (4 * Real.sqrt s₀) - 2 * Real.sqrt s₀ * M)
    rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hs₀.le] at hsq
    have hcalc : q₀ / (4 ^ 2 * s₀) - 2 * (Real.sqrt q₀ / (4 * Real.sqrt s₀)) *
        (2 * Real.sqrt s₀ * M) + (2 * Real.sqrt s₀ * M) ^ 2 =
        q₀ / (16 * s₀) + 4 * s₀ * M ^ 2 - M * Real.sqrt q₀ := by
      field_simp [(Real.sqrt_pos.mpr hs₀).ne']; rw [Real.sq_sqrt hs₀.le]; ring
    linarith
  have hsq : -((c * v₀) ^ 2 * d / (4 * (s₀ + c * v₁))) ≤ 0 := neg_nonpos.mpr (by positivity)
  rw [show dqmW n₀ d s₀ v₀ v₁ q₀ q₁ c = -(n₀ / 4) * (Real.log (s₀ + c * v₁) - Real.log s₀) +
      (q₀ / (4 * s₀) - q₀ / (4 * (s₀ + c * v₁))) + 2 * (c * v₀) * q₁ / (4 * (s₀ + c * v₁)) -
      (c * v₀) ^ 2 * d / (4 * (s₀ + c * v₁)) by dsimp [dqmW]; ring]
  dsimp [dqmC0, M] at *; linarith [show q₀ / (16 * s₀) + q₀ / (16 * s₀) = q₀ / (8 * s₀) by ring]

private lemma dqm_step_bounds {s₀ v₁ c : ℝ} (hs₀ : 0 < s₀)
    (hc : |c| < min 1 (s₀ / (5 * (|v₁| + 1)))) :
    |c * v₁| ≤ s₀ / 5 ∧ (4 * s₀ / 5 ≤ s₀ + c * v₁ ∧ s₀ + c * v₁ ≤ 6 * s₀ / 5) ∧ |c| < 1 := by
  have hpos : (0 : ℝ) < |v₁| + 1 := by positivity
  have hcv : |c * v₁| ≤ s₀ / 5 := calc
    |c * v₁| = |c| * |v₁| := abs_mul _ _
    _ ≤ |c| * (|v₁| + 1) := by gcongr; linarith
    _ ≤ (s₀ / (5 * (|v₁| + 1))) * (|v₁| + 1) := by
        gcongr; exact (lt_of_lt_of_le hc (min_le_right _ _)).le
    _ = s₀ / 5 := by field_simp [hpos.ne']
  have ha := abs_le.mp hcv
  exact ⟨hcv, ⟨by linarith [ha.1], by linarith [ha.2]⟩, lt_of_lt_of_le hc (min_le_left _ _)⟩

private lemma dqm_remainder_bound (n₀ d s₀ v₀ v₁ q₀ q₁ t : ℝ) (hn : 0 ≤ n₀) (hd : 0 < d)
    (hs₀ : 0 < s₀) (hq0 : 0 ≤ q₀) (hq1 : |q₁| ≤ Real.sqrt d * Real.sqrt q₀)
    (ht0 : t ≠ 0) (htδ : |t| < min 1 (s₀ / (5 * (|v₁| + 1)))) :
    |(Real.exp (dqmW n₀ d s₀ v₀ v₁ q₀ q₁ t) - 1 - dqmW' n₀ d s₀ v₀ v₁ q₀ q₁ 0 * t) / t| ≤
      ((dqmA1 n₀ d s₀ v₀ v₁ ^ 2 + dqmA2 n₀ d s₀ v₀ v₁) * Real.exp (dqmC0 n₀ d s₀ v₀)) *
        (1 + q₀) ^ 2 * Real.exp (q₀ / (8 * s₀)) * |t| := by
  set δ := min 1 (s₀ / (5 * (|v₁| + 1)))
  let w := dqmW n₀ d s₀ v₀ v₁ q₀ q₁; let w' := dqmW' n₀ d s₀ v₀ v₁ q₀ q₁
  let F : ℝ → ℝ := fun x ↦ Real.exp (w x) - 1 - w' 0 * x
  let F' : ℝ → ℝ := fun x ↦ Real.exp (w x) * w' x - w' 0
  have hwd : ∀ c ∈ Set.Ioo (-δ) δ, HasDerivAt w (w' c) c := fun c hc ↦ hasDerivAt_dqmW
    n₀ d s₀ v₀ v₁ q₀ q₁ c (by linarith [(dqm_step_bounds hs₀ (abs_lt.mpr hc)).2.1.1])
  have hed : ∀ c ∈ Set.Ioo (-δ) δ, HasDerivAt (fun x ↦ Real.exp (w x) - 1)
      (Real.exp (w c) * w' c) c := fun c hc ↦ by simpa using (hwd c hc).exp.sub_const 1
  have hFd : ∀ c ∈ Set.Ioo (-δ) δ, HasDerivAt F (F' c) c := fun c hc ↦ by
    convert (hed c hc).sub ((hasDerivAt_id c).const_mul (w' 0)) using 1
    · ext x; dsimp [F]
    · dsimp [F']; ring
  obtain ⟨c₁, hc₁, hslope1⟩ := hasDerivAt_div_eq_slope
    (by simp [F, w, dqmW_zero hs₀.ne']) hFd ht0 htδ
  have hc₁δ : |c₁| < δ := lt_trans hc₁ htδ
  obtain ⟨c₂, hc₂, he2⟩ := exists_hasDerivAt_eq_mul (by simp [w, dqmW_zero hs₀.ne']) hed hc₁δ
  have hc₂δ : |c₂| < δ := lt_of_le_of_lt hc₂ hc₁δ
  obtain ⟨_, ⟨hs1_lo, hs1_hi⟩, hc1_lt⟩ := dqm_step_bounds hs₀ hc₁δ
  obtain ⟨hcv2, ⟨hs2_lo, hs2_hi⟩, hc2_lt⟩ := dqm_step_bounds hs₀ hc₂δ
  obtain ⟨hw1_b, hw1_d⟩ := dqmW'_bounds n₀ d s₀ v₀ v₁ q₀ q₁ c₁ hn hd hs₀ hs1_lo hs1_hi
    hc1_lt.le hq0 hq1
  obtain ⟨hw2_b, _⟩ := dqmW'_bounds n₀ d s₀ v₀ v₁ q₀ q₁ c₂ hn hd hs₀ hs2_lo hs2_hi
    hc2_lt.le hq0 hq1
  have hexp2 : Real.exp (w c₂) ≤ Real.exp (dqmC0 n₀ d s₀ v₀) * Real.exp (q₀ / (8 * s₀)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (dqmW_le n₀ d s₀ v₀ v₁ q₀ q₁ c₂ hn hd hs₀ hs2_lo hcv2 hc2_lt.le
      hq0 hq1)
  have hA₁_nn : 0 ≤ dqmA1 n₀ d s₀ v₀ v₁ := by dsimp [dqmA1]; positivity
  have hA₂_nn : 0 ≤ dqmA2 n₀ d s₀ v₀ v₁ := by dsimp [dqmA2]; positivity
  have hC₀_nn : 0 ≤ dqmC0 n₀ d s₀ v₀ := by dsimp [dqmC0]; positivity
  have h1q_sq : 1 + q₀ ≤ (1 + q₀) ^ 2 := by nlinarith
  have hexp_ge1 : 1 ≤ Real.exp (dqmC0 n₀ d s₀ v₀) * Real.exp (q₀ / (8 * s₀)) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp hC₀_nn) (Real.one_le_exp (by positivity))
  have ht1 : |(Real.exp (w c₁) - 1) * w' c₁| ≤ dqmA1 n₀ d s₀ v₀ v₁ ^ 2 *
      Real.exp (dqmC0 n₀ d s₀ v₀) * (1 + q₀) ^ 2 * Real.exp (q₀ / (8 * s₀)) * |t| := by
    rw [he2, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (w c₂) * |w' c₂| * |c₁| * |w' c₁|
        ≤ (Real.exp (dqmC0 n₀ d s₀ v₀) * Real.exp (q₀ / (8 * s₀))) *
            (dqmA1 n₀ d s₀ v₀ v₁ * (1 + q₀)) * |t| *
            (dqmA1 n₀ d s₀ v₀ v₁ * (1 + q₀)) := by gcongr
      _ = _ := by ring
  have ht2 : |w' c₁ - w' 0| ≤ dqmA2 n₀ d s₀ v₀ v₁ * Real.exp (dqmC0 n₀ d s₀ v₀) *
      (1 + q₀) ^ 2 * Real.exp (q₀ / (8 * s₀)) * |t| := by
    have hc1t : |c₁| ≤ |t| := hc₁.le
    calc |w' c₁ - w' 0| ≤ dqmA2 n₀ d s₀ v₀ v₁ * (1 + q₀) * |c₁| := hw1_d
      _ ≤ dqmA2 n₀ d s₀ v₀ v₁ * (1 + q₀) ^ 2 * |t| := by gcongr
      _ = (dqmA2 n₀ d s₀ v₀ v₁ * (1 + q₀) ^ 2 * |t|) * 1 := (mul_one _).symm
      _ ≤ (dqmA2 n₀ d s₀ v₀ v₁ * (1 + q₀) ^ 2 * |t|) *
            (Real.exp (dqmC0 n₀ d s₀ v₀) * Real.exp (q₀ / (8 * s₀))) :=
          mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
      _ = _ := by ring
  change |F t / t| ≤ _
  rw [hslope1, show F' c₁ = (Real.exp (w c₁) - 1) * w' c₁ + (w' c₁ - w' 0) by dsimp [F']; ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma poly_four_le_exp {s₀ x : ℝ} (hs₀ : 0 ≤ s₀) (hx : 0 ≤ x) :
    (1 + s₀ * x) ^ 4 ≤ (48 * max 1 s₀) ^ 4 * Real.exp (x / 12) := by
  have h1 : 1 + s₀ * x ≤ max 1 s₀ * (1 + x) := by
    nlinarith [le_max_right (1 : ℝ) s₀, le_max_left (1 : ℝ) s₀]
  have hexp : 1 + x ≤ 48 * Real.exp (x / 48) := by
    linarith [Real.add_one_le_exp (x / 48)]
  have h3 : 1 + s₀ * x ≤ (48 * max 1 s₀) * Real.exp (x / 48) := calc
    1 + s₀ * x ≤ max 1 s₀ * (1 + x) := h1
    _ ≤ max 1 s₀ * (48 * Real.exp (x / 48)) :=
        mul_le_mul_of_nonneg_left hexp (le_trans zero_le_one (le_max_left _ _))
    _ = (48 * max 1 s₀) * Real.exp (x / 48) := by ring
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s₀ * x) h3 4
  rw [mul_pow, show Real.exp (x / 48) ^ 4 = Real.exp (x / 12) by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring] at hpow
  exact hpow

private lemma rnDeriv_modelLawVec_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    modelLawVec h H N ![θ, s] = volume.withDensity (multivariateGaussianPDF
      (θ • obsTimeLp h N) (s • mmfbmCovMatrix h H N)) ∧
      (modelLawVec h H N ![θ, s]).rnDeriv volume =ᵐ[volume]
        fun z ↦ ENNReal.ofReal
          (multivariateGaussianPDFReal (θ • obsTimeLp h N) (s • mmfbmCovMatrix h H N) z) := by
  have hsΓ : (s • mmfbmCovMatrix h H N).PosDef := (posDef_mmfbmCovMatrix hh hm hH N).smul hs
  have hP : modelLawVec h H N ![θ, s] = volume.withDensity (multivariateGaussianPDF
      (θ • obsTimeLp h N) (s • mmfbmCovMatrix h H N)) := by
    rw [modelLawVec_apply, modelLaw_def, Real.sq_sqrt hs.le,
      multivariateGaussian_eq_withDensity hsΓ]
  refine ⟨hP, ?_⟩
  have hrn := rnDeriv_multivariateGaussian hsΓ (θ • obsTimeLp h N)
  rw [multivariateGaussian_eq_withDensity hsΓ, ← hP] at hrn
  filter_upwards [hrn] with z hz; rw [hz, multivariateGaussianPDF_def]

/-- **Proposition 3.10 (DQM)**: `(θ, s) ↦ modelLaw h H N θ √s` is differentiable in
quadratic mean at every `(θ₀, s₀) ∈ ℝ × (0, ∞)` with linear score operator `mmfbmScoreOp`. -/
theorem hasLinearScoreOpAt_modelLawVec {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : HasLinearScoreOpAt (modelLawVec h H N) ![θ₀, s₀]
      (mmfbmScoreOp hh hm hH hN θ₀ hs₀) := by
  rw [hasLinearScoreOpAt_iff]; intro v
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  have hP0_prob : IsProbabilityMeasure (modelLawVec h H N ![θ₀, s₀]) := by
    rw [modelLawVec_apply, modelLaw_def]; infer_instance
  refine hasDirectionalScoreAt_iff.mpr ⟨hP0_prob, Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
  · rw [modelLawVec_def, modelLaw_def]; infer_instance
  let P₀ := modelLawVec h H N ![θ₀, s₀]; let S := mmfbmScoreOp hh hm hH hN θ₀ hs₀
  let P_t : ℝ → Measure (EuclideanSpace ℝ (Fin N)) :=
    fun t ↦ modelLawVec h H N (![θ₀, s₀] + t • v)
  let δ : ℝ := min 1 (s₀ / (5 * (|v 1| + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hs₀ (by positivity))
  let q₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ quadResidual h H N z.ofLp θ₀
  let q₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ₀ • obsTimeVec h N))
  have hq₀_nn (z : EuclideanSpace ℝ (Fin N)) : 0 ≤ q₀ z := by
    dsimp [q₀]; rw [quadResidual_def]; exact hΓ.inv.posSemidef.dotProduct_mulVec_nonneg _
  let score_v : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    v 0 * scoreThetaFun h H N θ₀ s₀ z + v 1 * scoreScaleFun h H N θ₀ s₀ z
  have hS_vol : ((S v : Lp ℝ 2 P₀) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] score_v :=
    (mmfbmScoreOp_apply_ae hh hm hH hN θ₀ hs₀ v).filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr (volume_absCont_modelLawVec hh hm hH N θ₀ hs₀))
  let p₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    multivariateGaussianPDFReal (θ₀ • obsTimeLp h N) (s₀ • mmfbmCovMatrix h H N) z
  let p : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t z ↦
    multivariateGaussianPDFReal ((θ₀ + t * v 0) • obsTimeLp h N)
      ((s₀ + t * v 1) • mmfbmCovMatrix h H N) z
  let w := fun z ↦ dqmW (N : ℝ) (infoScalar h H N) s₀ (v 0) (v 1) (q₀ z) (q₁ z)
  let w' := fun z ↦ dqmW' (N : ℝ) (infoScalar h H N) s₀ (v 0) (v 1) (q₀ z) (q₁ z)
  have hscore_eq (z : EuclideanSpace ℝ (Fin N)) : (1 / 2 : ℝ) * score_v z = w' z 0 := by
    dsimp [score_v, w', dqmW', q₀, q₁]; rw [scoreThetaFun_def, scoreScaleFun_def]
    field_simp [hs₀.ne']; ring
  have hratio_eq {t : ℝ} (ht : |t| < δ) (z : EuclideanSpace ℝ (Fin N)) :
      Real.sqrt (p t z / p₀ z) = Real.exp (w z t) := by
    have hs_pos : 0 < s₀ + t * v 1 := by linarith [(dqm_step_bounds hs₀ ht).2.1.1]
    have hdet : ((s₀ + t * v 1) • mmfbmCovMatrix h H N).det ^ (-(1 : ℝ) / 2) /
        (s₀ • mmfbmCovMatrix h H N).det ^ (-(1 : ℝ) / 2) =
        Real.exp (-(N : ℝ) / 2 * (Real.log (s₀ + t * v 1) - Real.log s₀)) := by
      rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
        Real.mul_rpow (pow_nonneg hs_pos.le _) hΓ.det_pos.le,
        Real.mul_rpow (pow_nonneg hs₀.le _) hΓ.det_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs₀.le,
        mul_div_mul_right _ _ (Real.rpow_pos_of_pos hΓ.det_pos _).ne',
        Real.rpow_def_of_pos hs_pos, Real.rpow_def_of_pos hs₀, ← Real.exp_sub]; congr 1; ring
    have hpt_exp : p t z / p₀ z = Real.exp (2 * w z t) := by
      dsimp [p, p₀]; simp only [multivariateGaussianPDFReal_def, Fintype.card_fin]
      rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by positivity) _).ne',
        mul_div_mul_comm, hdet, ← Real.exp_sub, ← Real.exp_add,
        inner_inv_smul_cov_eq hh hm hH N z (θ₀ + t * v 0) hs_pos.ne',
        inner_inv_smul_cov_eq hh hm hH N z θ₀ hs₀.ne']
      congr 1; have hqs := quadResidual_shift hh hm hH N z θ₀ (t * v 0)
      change quadResidual h H N z.ofLp (θ₀ + t * v 0) =
        q₀ z - 2 * (t * v 0) * q₁ z + (t * v 0) ^ 2 * infoScalar h H N at hqs
      rw [hqs]; dsimp [w, dqmW, q₀, q₁]; field_simp [hs₀.ne', hs_pos.ne']; ring
    rw [hpt_exp, show 2 * w z t = w z t + w z t by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le]
  obtain ⟨hP0_eq, hrn0⟩ := rnDeriv_modelLawVec_eq hh hm hH N θ₀ hs₀
  have hd_rw {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < δ) :
      t⁻¹ ^ 2 * dqmRemainderSq P₀ (P_t t) t (S v) =
        ∫ z, ((Real.exp (w z t) - 1 - w' z 0 * t) / t) ^ 2 * p₀ z ∂volume := by
    have hs_pos : 0 < s₀ + t * v 1 := by linarith [(dqm_step_bounds hs₀ ht).2.1.1]
    have hPt_vec : P_t t = modelLawVec h H N ![θ₀ + t * v 0, s₀ + t * v 1] := by
      dsimp [P_t]; congr 1; ext i; fin_cases i <;> simp
    obtain ⟨hPt_eq, hrnt⟩ := rnDeriv_modelLawVec_eq hh hm hH N (θ₀ + t * v 0) hs_pos
    rw [← hPt_vec] at hPt_eq hrnt
    let _ : IsProbabilityMeasure (P_t t) := by
      dsimp [P_t]; rw [modelLawVec_def, modelLaw_def]; infer_instance
    rw [dqmRemainderSq_eq_integral_of_ac (hP0_eq ▸ withDensity_absolutelyContinuous volume _)
      (hPt_eq ▸ withDensity_absolutelyContinuous volume _), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hrn0, hrnt, hS_vol] with z hz0 hzt hzS
    have hp0_pos : 0 < p₀ z :=
      multivariateGaussianPDFReal_pos (hΓ.smul hs₀).det_pos _ z
    have hpt_nn : 0 ≤ p t z := multivariateGaussianPDFReal_nonneg _ _ z
    rw [hz0, hzt, ENNReal.toReal_ofReal hp0_pos.le, ENNReal.toReal_ofReal hpt_nn, hzS]
    have hsqrt_div : Real.sqrt (p t z) = Real.exp (w z t) * Real.sqrt (p₀ z) := by
      rw [← hratio_eq ht z, Real.sqrt_div hpt_nn, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp0_pos).ne']
    rw [hsqrt_div, ← hscore_eq z]
    calc t⁻¹ ^ 2 * (Real.exp (w z t) * Real.sqrt (p₀ z) - Real.sqrt (p₀ z) -
            t / 2 * score_v z * Real.sqrt (p₀ z)) ^ 2
        = ((Real.exp (w z t) - 1 - (1 / 2 * score_v z) * t) / t) ^ 2 * Real.sqrt (p₀ z) ^ 2 := by
          field_simp [ht0]
      _ = ((Real.exp (w z t) - 1 - 1 / 2 * score_v z * t) / t) ^ 2 * p₀ z := by
          rw [Real.sq_sqrt hp0_pos.le]
  let K₁ : ℝ := (dqmA1 (N : ℝ) (infoScalar h H N) s₀ (v 0) (v 1) ^ 2 +
    dqmA2 (N : ℝ) (infoScalar h H N) s₀ (v 0) (v 1)) *
      Real.exp (dqmC0 (N : ℝ) (infoScalar h H N) s₀ (v 0))
  let D₀ : ℝ := K₁ ^ 2 * (48 * max 1 s₀) ^ 4
  let dom : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ D₀ * Real.exp ((1 / 3 : ℝ) * (q₀ z / s₀)) * p₀ z
  have hdom_integrable : Integrable dom volume := by
    have hV_chi : HasLaw (fun z ↦ q₀ z / s₀) (chiSquaredMeasure N) P₀ := by
      have hV := (hasLaw_whitenedVec hh hm hH N θ₀ hs₀).norm_sq_stdGaussian
      rw [finrank_euclideanSpace_fin] at hV
      have hfn : (fun z ↦ ‖whitenedVec h H N θ₀ s₀ z‖ ^ 2) = fun z ↦ q₀ z / s₀ := by
        ext z; dsimp [q₀]
        rw [whitenedVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
          Real.sq_sqrt hs₀.le, ← real_inner_self_eq_norm_sq, inner_whitenMap_eq hh hm hH N,
          quadResidual_def, sub_obsTimeLp_ofLp, div_eq_mul_inv, mul_comm]
      rwa [hfn] at hV
    have hmem_exp : (1 / 3 : ℝ) ∈ integrableExpSet id (chiSquaredMeasure N) := by
      rw [integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr (by omega))]; norm_num
    have hint_P0 : Integrable (fun z ↦ D₀ * Real.exp ((1 / 3 : ℝ) * (q₀ z / s₀)))
        (modelLawVec h H N ![θ₀, s₀]) :=
      (hV_chi.integrable_comp (integrable_of_mem_integrableExpSet hmem_exp)).const_mul D₀
    rw [hP0_eq] at hint_P0; simp_rw [multivariateGaussianPDF_def] at hint_P0
    have hint_wd := (integrable_withDensity_iff
      (ENNReal.measurable_ofReal.comp (measurable_multivariateGaussianPDFReal _ _))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hint_P0
    refine hint_wd.congr (ae_of_all _ fun z ↦ ?_)
    dsimp [dom]; rw [ENNReal.toReal_ofReal (multivariateGaussianPDFReal_nonneg _ _ z)]
  let F_int : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t z ↦
    ((Real.exp (w z t) - 1 - w' z 0 * t) / t) ^ 2 * p₀ z
  have hF_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (F_int t) volume := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hmq0 : Measurable q₀ := by
      simp only [q₀, quadResidual_def, dotProduct, Matrix.mulVec]; fun_prop
    have hmq1 : Measurable q₁ := by simp only [q₁, dotProduct, Matrix.mulVec]; fun_prop
    have hmw : Measurable (fun z ↦ w z t) := by dsimp [w, dqmW]; fun_prop
    have hmw' : Measurable (fun z ↦ w' z 0) := by dsimp [w', dqmW']; fun_prop
    exact (((((Real.continuous_exp.measurable.comp hmw).sub measurable_const).sub
      (hmw'.mul measurable_const)).div_const t).pow_const 2 |>.mul
      (measurable_multivariateGaussianPDFReal _ _)).aestronglyMeasurable
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hrem (z : EuclideanSpace ℝ (Fin N)) {t : ℝ} (ht0 : t ≠ 0) (htδ : |t| < δ) :
      |((Real.exp (w z t) - 1 - w' z 0 * t) / t)| ≤
        K₁ * (1 + q₀ z) ^ 2 * Real.exp (q₀ z / (8 * s₀)) * |t| :=
    dqm_remainder_bound (N : ℝ) (infoScalar h H N) s₀ (v 0) (v 1) (q₀ z) (q₁ z) t
      (Nat.cast_nonneg N) hd hs₀ (hq₀_nn z) (abs_scoreCross_le hh hm hH N z θ₀) ht0 htδ
  have hF_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ z ∂volume, ‖F_int t z‖ ≤ dom z := by
    filter_upwards [nhdsWithin_le_nhds hnhds, eventually_mem_nhdsWithin] with t htδ ht0
    refine ae_of_all _ fun z ↦ ?_
    have hp0_nn : 0 ≤ p₀ z := multivariateGaussianPDFReal_nonneg _ _ z
    have hK_nn : 0 ≤ K₁ * (1 + q₀ z) ^ 2 * Real.exp (q₀ z / (8 * s₀)) := by
      dsimp [K₁, dqmA1, dqmA2]; positivity
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ((hrem z ht0 htδ).trans
      (mul_le_of_le_one_right hK_nn (lt_of_lt_of_le htδ (min_le_left _ _)).le)) 2
    rw [sq_abs, mul_pow, mul_pow, ← pow_mul, show Real.exp (q₀ z / (8 * s₀)) ^ 2 =
      Real.exp (q₀ z / (4 * s₀)) by rw [sq, ← Real.exp_add]; congr 1; field_simp [hs₀.ne']; ring]
      at hsq
    have hpoly : (1 + q₀ z) ^ 4 ≤ (48 * max 1 s₀) ^ 4 * Real.exp ((q₀ z / s₀) / 12) := by
      conv_lhs => rw [(mul_div_cancel₀ (q₀ z) hs₀.ne').symm]
      exact poly_four_le_exp hs₀.le (div_nonneg (hq₀_nn z) hs₀.le)
    have hcombine : K₁ ^ 2 * (1 + q₀ z) ^ 4 * Real.exp (q₀ z / (4 * s₀)) ≤
        D₀ * Real.exp ((1 / 3 : ℝ) * (q₀ z / s₀)) := calc
      _ ≤ K₁ ^ 2 * ((48 * max 1 s₀) ^ 4 * Real.exp ((q₀ z / s₀) / 12)) *
            Real.exp (q₀ z / (4 * s₀)) := by gcongr
      _ = D₀ * Real.exp ((1 / 3 : ℝ) * (q₀ z / s₀)) := by
          dsimp [D₀]
          rw [← mul_assoc (K₁ ^ 2), mul_assoc, ← Real.exp_add]
          congr 2; field_simp [hs₀.ne']; ring
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp0_nn)]
    exact mul_le_mul_of_nonneg_right (hsq.trans hcombine) hp0_nn
  have hF_lim : ∀ᵐ z ∂volume, Tendsto (fun t ↦ F_int t z) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine ae_of_all _ fun z ↦ ?_
    have hp0_nn : 0 ≤ p₀ z := multivariateGaussianPDFReal_nonneg _ _ z
    let C_z : ℝ := (K₁ * (1 + q₀ z) ^ 2 * Real.exp (q₀ z / (8 * s₀))) ^ 2 * p₀ z
    have hlim_z : Tendsto (fun t : ℝ ↦ C_z * t ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_z)).mul
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).pow 2)
    refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg _) hp0_nn) ?_
      (hlim_z.mono_left nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds hnhds, eventually_mem_nhdsWithin] with t htδ ht0
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hrem z ht0 htδ) 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    exact (mul_le_mul_of_nonneg_right hsq hp0_nn).trans_eq (by dsimp [C_z]; ring)
  simpa only [integral_zero] using (tendsto_integral_filter_of_dominated_convergence dom hF_meas
    hF_bound hdom_integrable hF_lim).congr' (by
      filter_upwards [nhdsWithin_le_nhds hnhds, eventually_mem_nhdsWithin] with t htδ ht0
      exact (hd_rw ht0 htδ).symm)

end DQM

section FisherAndCramerRao

private lemma inv_diag_fin2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (!![a, (0 : ℝ); 0, b])⁻¹ = !![a⁻¹, (0 : ℝ); 0, b⁻¹] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private lemma integral_sq_stdGaussian_inner {N : ℕ} {a : EuclideanSpace ℝ (Fin N)}
    (ha : ‖a‖ = 1) :
    ∫ v : EuclideanSpace ℝ (Fin N), ⟪a, v⟫ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) = 1 := by
  rw [show (fun v : EuclideanSpace ℝ (Fin N) ↦ ⟪a, v⟫ ^ 2) =
      (fun x : ℝ ↦ x ^ 2) ∘ fun v ↦ ⟪a, v⟫ from rfl,
    (hasLaw_inner_stdGaussian_unit ha).integral_comp (continuous_pow 2).aestronglyMeasurable]
  have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [variance_id_gaussianReal, integral_id_gaussianReal] at hvar; norm_num at hvar; exact hvar.symm

private lemma integral_sq_sub_chiSquared {k : ℝ} (hk : 0 < k) :
    ∫ q : ℝ, (q - k) ^ 2 ∂(chiSquaredMeasure k) = 2 * k := by
  have hvar := variance_eq_integral (memLp_id_chiSquared hk).aestronglyMeasurable.aemeasurable
  simp only [id_eq] at hvar
  rw [variance_id_chiSquaredMeasure hk.le, integral_id_chiSquaredMeasure hk.le] at hvar
  exact hvar.symm

/-- **Proposition 3.10 (Eq. (3.9), general `s₀ > 0`)**: the Fisher information matrix of
`mmfbmScoreOp` at `(θ₀, s₀)` is `diag(d_N / s₀, N / (2 s₀²))`. -/
theorem fisherMatrix_mmfbmScoreOp_of_pos {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : fisherMatrix (mmfbmScoreOp hh hm hH hN θ₀ hs₀) =
      !![infoScalar h H N / s₀, (0 : ℝ); 0, (N : ℝ) / (2 * s₀ ^ 2)] := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ha1 : ‖canonUnitVec h H N‖ = 1 := norm_canonUnitVec hh hm hH hN
  let P₀ := modelLawVec h H N ![θ₀, s₀]; let S := mmfbmScoreOp hh hm hH hN θ₀ hs₀
  let f₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun v ↦
    (Real.sqrt (infoScalar h H N) / Real.sqrt s₀) * ⟪canonUnitVec h H N, v⟫
  let f₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun v ↦ (‖v‖ ^ 2 - (N : ℝ)) / (2 * s₀)
  have hV := hasLaw_whitenedVec hh hm hH N θ₀ hs₀
  have hS0 : ((S (Pi.single 0 1) : Lp ℝ 2 P₀) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[P₀]
      fun z ↦ f₀ (whitenedVec h H N θ₀ s₀ z) := by
    filter_upwards [mmfbmScoreOp_apply_ae hh hm hH hN θ₀ hs₀ (Pi.single 0 1)] with z hz
    rw [hz, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      one_mul, zero_mul, add_zero]; exact scoreThetaFun_eq_inner hh hm hH hN θ₀ hs₀ z
  have hS1 : ((S (Pi.single 1 1) : Lp ℝ 2 P₀) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[P₀]
      fun z ↦ f₁ (whitenedVec h H N θ₀ s₀ z) := by
    filter_upwards [mmfbmScoreOp_apply_ae hh hm hH hN θ₀ hs₀ (Pi.single 1 1)] with z hz
    rw [hz, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.single_eq_same,
      zero_mul, one_mul, zero_add]; exact scoreScaleFun_eq_norm_sq hh hm hH N θ₀ hs₀ z
  have hf0_meas : Measurable f₀ :=
    (continuous_const.mul (Continuous.inner continuous_const continuous_id)).measurable
  have hf1_meas : Measurable f₁ :=
    (((continuous_norm.pow 2).sub continuous_const).div_const _).measurable
  have h01 : fisherMatrix S 0 1 = 0 := by
    rw [fisherMatrix_apply_eq_integral]
    have hcongr : ∫ z, (S (Pi.single 0 1)) z * (S (Pi.single 1 1)) z ∂P₀ =
        ∫ z, ((f₀ * f₁) ∘ whitenedVec h H N θ₀ s₀) z ∂P₀ := by
      refine integral_congr_ae ?_; filter_upwards [hS0, hS1] with z hz0 hz1; simp [hz0, hz1]
    rw [hcongr, hV.integral_comp (hf0_meas.mul hf1_meas).aestronglyMeasurable]
    let e_neg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin N))
    have hneg_eq : ∫ v : EuclideanSpace ℝ (Fin N), (f₀ * f₁) v
          ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) =
        -(∫ v : EuclideanSpace ℝ (Fin N), (f₀ * f₁) v
          ∂(stdGaussian (EuclideanSpace ℝ (Fin N)))) := by
      conv_lhs => rw [← stdGaussian_map e_neg]
      rw [integral_map e_neg.continuous.measurable.aemeasurable
        (hf0_meas.mul hf1_meas).aestronglyMeasurable, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); simp [e_neg, f₀, f₁, inner_neg_right]
    linarith
  ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · rw [fisherMatrix_apply_eq_integral]
    have hcongr : ∫ z, (S (Pi.single 0 1)) z * (S (Pi.single 0 1)) z ∂P₀ =
        ∫ z, ((fun v ↦ f₀ v ^ 2) ∘ whitenedVec h H N θ₀ s₀) z ∂P₀ := by
      refine integral_congr_ae ?_; filter_upwards [hS0] with z hz0; simp [hz0, sq]
    rw [hcongr, hV.integral_comp (hf0_meas.pow_const 2).aestronglyMeasurable]
    have hexp : (fun v : EuclideanSpace ℝ (Fin N) ↦ f₀ v ^ 2) =
        fun v ↦ (infoScalar h H N / s₀) * ⟪canonUnitVec h H N, v⟫ ^ 2 := by
      ext v; dsimp [f₀]; rw [mul_pow, div_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hs₀.le]
    rw [hexp, integral_const_mul, integral_sq_stdGaussian_inner ha1, mul_one]
  · exact h01
  · rw [← fisherMatrix_transpose S, Matrix.transpose_apply]; exact h01
  · rw [fisherMatrix_apply_eq_integral]
    have hcongr : ∫ z, (S (Pi.single 1 1)) z * (S (Pi.single 1 1)) z ∂P₀ =
        ∫ z, ((fun v ↦ f₁ v ^ 2) ∘ whitenedVec h H N θ₀ s₀) z ∂P₀ := by
      refine integral_congr_ae ?_; filter_upwards [hS1] with z hz1; simp [hz1, sq]
    rw [hcongr, hV.integral_comp (hf1_meas.pow_const 2).aestronglyMeasurable]
    have hstd_chi : HasLaw (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ 2) (chiSquaredMeasure N)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
      ⟨(continuous_norm.pow 2).measurable.aemeasurable, by simp [stdGaussian_map_norm_sq]⟩
    rw [show (fun v : EuclideanSpace ℝ (Fin N) ↦ f₁ v ^ 2) =
        (fun q : ℝ ↦ ((q - (N : ℝ)) / (2 * s₀)) ^ 2) ∘ fun v ↦ ‖v‖ ^ 2 from rfl,
      hstd_chi.integral_comp (by fun_prop : Continuous fun q : ℝ ↦
        ((q - (N : ℝ)) / (2 * s₀)) ^ 2).aestronglyMeasurable,
      show (fun q : ℝ ↦ ((q - (N : ℝ)) / (2 * s₀)) ^ 2) =
        fun q ↦ ((2 * s₀) ^ 2)⁻¹ * (q - (N : ℝ)) ^ 2 from funext fun q ↦ by ring,
      integral_const_mul, integral_sq_sub_chiSquared hNpos]
    field_simp [hs₀.ne']

/-- **Proposition 3.10 (Eq. (3.9), `(θ, α)` parameterization)**:
`I_N(θ₀, α₀²) = diag(d_N / α₀², N / (2 α₀⁴))`. -/
theorem fisherMatrix_mmfbmScoreOp {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {α₀ : ℝ}
    (hα₀ : 0 < α₀) : fisherMatrix (mmfbmScoreOp hh hm hH hN θ₀ (sq_pos_of_pos hα₀)) =
      !![infoScalar h H N / α₀ ^ 2, (0 : ℝ); 0, (N : ℝ) / (2 * α₀ ^ 4)] := by
  rw [fisherMatrix_mmfbmScoreOp_of_pos hh hm hH hN θ₀ (sq_pos_of_pos hα₀)]; congr 2; ring_nf

/-- **Proposition 3.10 (part i)**: `θ` and `α²` are orthogonal parameters (`I_{12} = 0`). -/
theorem fisherMatrix_offDiag_eq_zero {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : fisherMatrix (mmfbmScoreOp hh hm hH hN θ₀ hs₀) 0 1 = 0 ∧
      fisherMatrix (mmfbmScoreOp hh hm hH hN θ₀ hs₀) 1 0 = 0 := by
  rw [fisherMatrix_mmfbmScoreOp_of_pos hh hm hH hN θ₀ hs₀]; simp

private lemma hasScoreAt_of_hasDirectionalScoreAt_eq {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {P : E → Measure Ω} {ψ v : E} {u : Lp ℝ 2 (P ψ)} (h : HasDirectionalScoreAt P ψ v u)
    {P₁ : ℝ → Measure Ω} {θ : ℝ} (hP₁ : ∀ t, P (ψ + t • v) = P₁ (θ + t))
    (hP₀ : P ψ = P₁ θ) : HasScoreAt P₁ θ (hP₀ ▸ u) := by
  rw [hasDirectionalScoreAt_iff] at h; rw [hasScoreAt_iff]
  have aux : ∀ (μ : Measure Ω) (hμ : P ψ = μ) (u' : Lp ℝ 2 μ), u' = hμ ▸ u →
      IsProbabilityMeasure μ ∧ (∀ᶠ t in 𝓝 0, IsProbabilityMeasure (P₁ (θ + t))) ∧
        Tendsto (fun t ↦ t⁻¹ ^ 2 * dqmRemainderSq μ (P₁ (θ + t)) t u') (𝓝[≠] 0) (𝓝 0) := by
    rintro μ rfl u' rfl; rcases h with ⟨hp0, hpe, hlim⟩
    exact ⟨hp0, by simpa [hP₁] using hpe, by simpa [hP₁] using hlim⟩
  exact aux (P₁ θ) hP₀ (hP₀ ▸ u) rfl

private lemma continuousAt_integral_sq_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {α₀ : ℝ}
    (hα₀ : 0 < α₀) {δ : EuclideanSpace ℝ (Fin N) → ℝ} (hδ_meas : Measurable δ)
    (hmem : ∀ θ : ℝ, MemLp δ 2 (modelLaw h H N θ α₀)) :
    ContinuousAt (fun θ ↦ ∫ z, δ z ^ 2 ∂(modelLaw h H N θ α₀)) θ₀ := by
  have hsΓ : (α₀ ^ 2 • mmfbmCovMatrix h H N).PosDef :=
    (posDef_mmfbmCovMatrix hh hm hH N).smul (sq_pos_of_pos hα₀)
  have hd_nn : 0 ≤ infoScalar h H N := (infoScalar_pos hh hm hH hN).le
  let p : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun θ z ↦
    multivariateGaussianPDFReal (θ • obsTimeLp h N) (α₀ ^ 2 • mmfbmCovMatrix h H N) z
  have hrew (θ : ℝ) : ∫ z, δ z ^ 2 ∂(modelLaw h H N θ α₀) = ∫ z, δ z ^ 2 * p θ z ∂volume := by
    rw [modelLaw_def, multivariateGaussian_eq_withDensity hsΓ,
      integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF _ _)
        (ae_of_all _ fun _ ↦ multivariateGaussianPDF_lt_top _ _ _)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
  simp_rw [hrew]
  let C : ℝ := Real.exp (infoScalar h H N / (2 * α₀ ^ 2))
  let dom : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ C * δ z ^ 2 * (p (θ₀ + 1) z + p (θ₀ - 1) z)
  have hdom_int : Integrable dom volume := by
    have hint_one (θ : ℝ) : Integrable (fun z ↦ δ z ^ 2 * p θ z) volume := by
      have hmem_sq : Integrable (fun z ↦ δ z ^ 2) (modelLaw h H N θ α₀) := (hmem θ).integrable_sq
      rw [modelLaw_def, multivariateGaussian_eq_withDensity hsΓ] at hmem_sq
      refine ((integrable_withDensity_iff (measurable_multivariateGaussianPDF _ _)
        (ae_of_all _ fun _ ↦ multivariateGaussianPDF_lt_top _ _ _)).mp hmem_sq).congr
        (ae_of_all _ fun z ↦ by dsimp only; rw [toReal_multivariateGaussianPDF])
    refine (((hint_one (θ₀ + 1)).add (hint_one (θ₀ - 1))).const_mul C).congr
      (ae_of_all _ fun z ↦ by dsimp [dom]; ring)
  have hp_exp (z : EuclideanSpace ℝ (Fin N)) (x : ℝ) :
      p x z = (2 * π) ^ (-(N : ℝ) / 2) *
        (α₀ ^ 2 • mmfbmCovMatrix h H N).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-quadResidual h H N z.ofLp θ₀ / (2 * α₀ ^ 2) +
          (x - θ₀) * (obsTimeVec h N ⬝ᵥ
            ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ₀ • obsTimeVec h N))) / α₀ ^ 2 -
          (x - θ₀) ^ 2 * infoScalar h H N / (2 * α₀ ^ 2)) := by
    dsimp [p]; simp only [multivariateGaussianPDFReal_def, Fintype.card_fin]
    rw [inner_inv_smul_cov_eq hh hm hH N z x (sq_pos_of_pos hα₀).ne',
      show x = θ₀ + (x - θ₀) by ring, quadResidual_shift hh hm hH N z θ₀ (x - θ₀)]
    congr 2; ring
  refine continuousAt_of_dominated (F := fun θ z ↦ δ z ^ 2 * p θ z) (bound := dom)
    (Filter.Eventually.of_forall fun θ ↦
      ((hδ_meas.pow_const 2).mul (measurable_multivariateGaussianPDFReal _ _)).aestronglyMeasurable)
    ?_ hdom_int (ae_of_all _ fun z ↦ Continuous.continuousAt (by simp_rw [hp_exp z]; fun_prop))
  filter_upwards [Metric.ball_mem_nhds θ₀ one_pos] with θ hθ
  refine ae_of_all _ fun z ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (multivariateGaussianPDFReal_nonneg _ _ z))]
  have hθ_abs := abs_le.mp (mem_ball.mp hθ).le
  let q₁ := obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ₀ • obsTimeVec h N))
  have hp_sign (y : ℝ) (hy : (θ - θ₀) * q₁ ≤ (y - θ₀) * q₁) (hy2 : (y - θ₀) ^ 2 = 1) :
      p θ z ≤ C * p y z := by
    rw [hp_exp z θ, hp_exp z y, mul_left_comm C]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by positivity) (Real.rpow_nonneg hsΓ.det_pos.le _))
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsub1 := div_le_div_of_nonneg_right hy (sq_nonneg α₀)
    have hsub2 : -((θ - θ₀) ^ 2 * infoScalar h H N / (2 * α₀ ^ 2)) ≤
        infoScalar h H N / (2 * α₀ ^ 2) - (y - θ₀) ^ 2 * infoScalar h H N / (2 * α₀ ^ 2) := by
      rw [hy2, one_mul, sub_self]; exact neg_nonpos.mpr (by positivity)
    dsimp [C]; linarith
  have hC_nn : 0 ≤ C := (Real.exp_pos _).le
  have hp_le : p θ z ≤ C * (p (θ₀ + 1) z + p (θ₀ - 1) z) := by
    rcases le_or_gt 0 q₁ with _ | _
    · have h1 := hp_sign (θ₀ + 1) (by nlinarith) (by ring)
      have h2 : 0 ≤ C * p (θ₀ - 1) z := mul_nonneg hC_nn (multivariateGaussianPDFReal_nonneg _ _ z)
      linarith
    · have h1 := hp_sign (θ₀ - 1) (by nlinarith) (by ring)
      have h2 : 0 ≤ C * p (θ₀ + 1) z := mul_nonneg hC_nn (multivariateGaussianPDFReal_nonneg _ _ z)
      linarith
  dsimp [dom]
  exact (mul_le_mul_of_nonneg_left hp_le (sq_nonneg _)).trans_eq (by ring)

/-- **Proposition 3.10 (part ii)**: `(I_N(θ₀, α₀²)⁻¹)_{11} = α₀² / d_N = Var(θ̂)`,
and `θ̂` attains the finite-sample Cramér–Rao lower bound for every `N ≥ 1`. -/
theorem thetaHat_attains_cramerRao_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ₀ : ℝ) {α₀ : ℝ}
    (hα₀ : 0 < α₀) :
    (fisherMatrix (mmfbmScoreOp hh hm hH hN θ₀ (sq_pos_of_pos hα₀)))⁻¹ 0 0 =
        thetaVariance h H N α₀ ∧
      Var[fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp; modelLaw h H N θ₀ α₀] =
        (fisherMatrix (mmfbmScoreOp hh hm hH hN θ₀ (sq_pos_of_pos hα₀)))⁻¹ 0 0 ∧
      ∃ u : Lp ℝ 2 (modelLaw h H N θ₀ α₀), HasScoreAt (fun θ ↦ modelLaw h H N θ α₀) θ₀ u ∧
        (fisherInfo (fun θ ↦ modelLaw h H N θ α₀) θ₀).toReal⁻¹ =
          Var[fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp; modelLaw h H N θ₀ α₀] ∧
        ∀ δ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable δ →
          (∀ θ : ℝ, MemLp δ 2 (modelLaw h H N θ α₀)) →
          (∀ θ : ℝ, ∫ z, δ z ∂(modelLaw h H N θ α₀) = θ) →
          (fisherInfo (fun θ ↦ modelLaw h H N θ α₀) θ₀).toReal⁻¹ ≤
            Var[δ; modelLaw h H N θ₀ α₀] := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  let S := mmfbmScoreOp hh hm hH hN θ₀ (sq_pos_of_pos hα₀)
  have hI := fisherMatrix_mmfbmScoreOp hh hm hH hN θ₀ hα₀
  have hI_inv : (fisherMatrix S)⁻¹ =
      !![(infoScalar h H N / α₀ ^ 2)⁻¹, (0 : ℝ); 0, ((N : ℝ) / (2 * α₀ ^ 4))⁻¹] := by
    rw [hI]; exact inv_diag_fin2 (by positivity) (by positivity)
  have hinv00 : (fisherMatrix S)⁻¹ 0 0 = thetaVariance h H N α₀ := by
    rw [hI_inv]; simp [thetaVariance_def]
  have hvar := variance_thetaHat_modelLaw hh hm hH hN θ₀ hα₀
  have hP₁ : ∀ t : ℝ, modelLawVec h H N (![θ₀, α₀ ^ 2] + t • Pi.single 0 1) =
      modelLaw h H N (θ₀ + t) α₀ := fun t ↦ by
    rw [show ![θ₀, α₀ ^ 2] + t • (Pi.single 0 1 : Fin 2 → ℝ) = ![θ₀ + t, α₀ ^ 2] by
      ext i; fin_cases i <;> simp, modelLawVec_sq h H N (θ₀ + t) hα₀.le]
  have hP₀ : modelLawVec h H N ![θ₀, α₀ ^ 2] = modelLaw h H N θ₀ α₀ :=
    modelLawVec_sq h H N θ₀ hα₀.le
  let u : Lp ℝ 2 (modelLaw h H N θ₀ α₀) := hP₀ ▸ S (Pi.single 0 1)
  have hu_score : HasScoreAt (fun θ ↦ modelLaw h H N θ α₀) θ₀ u :=
    hasScoreAt_of_hasDirectionalScoreAt_eq (P₁ := fun θ ↦ modelLaw h H N θ α₀)
      ((hasLinearScoreOpAt_iff.mp (hasLinearScoreOpAt_modelLawVec hh hm hH hN θ₀
        (sq_pos_of_pos hα₀))) (Pi.single 0 1)) hP₁ hP₀
  have hu_norm : ‖u‖ ^ 2 = infoScalar h H N / α₀ ^ 2 := by
    have hnorm_eq : ‖u‖ = ‖S (Pi.single 0 1)‖ := by
      have aux : ∀ (μ : Measure (EuclideanSpace ℝ (Fin N)))
          (hμ : modelLawVec h H N ![θ₀, α₀ ^ 2] = μ) (u' : Lp ℝ 2 μ),
          u' = hμ ▸ S (Pi.single 0 1) → ‖u'‖ = ‖S (Pi.single 0 1)‖ := by rintro μ rfl u' rfl; rfl
      exact aux _ hP₀ u rfl
    rw [hnorm_eq, ← real_inner_self_eq_norm_sq, ← fisherMatrix_apply S 0 0, hI]; simp
  have hinfo_inv : (fisherInfo (fun θ ↦ modelLaw h H N θ α₀) θ₀).toReal⁻¹ =
      Var[fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp; modelLaw h H N θ₀ α₀] := by
    rw [hu_score.toReal_fisherInfo, hu_norm, hvar, thetaVariance_def]; simp
  refine ⟨hinv00, hvar.trans hinv00.symm, u, hu_score, hinfo_inv, fun δ hδ_meas hmem hunb ↦ ?_⟩
  simpa [one_div] using hu_score.inv_fisherInfo_le_variance_of_unbiased hδ_meas
    (Filter.Eventually.of_forall hmem)
    (continuousAt_integral_sq_modelLaw hh hm hH hN θ₀ hα₀ hδ_meas hmem)
    (Filter.Eventually.of_forall hunb)

/-- **Proposition 3.10 (part iii)**: `(I_N(θ₀, α₀²)⁻¹)_{22} = 2 α₀⁴ / N <
2 α₀⁴ / (N - 1) = Var(α̃²)`; `Var(α̃²) / (I_N⁻¹)_{22} = N / (N - 1) → 1`, and no unbiased
estimator of `α²` attains the Cramér–Rao bound. -/
theorem alphaSqTilde_cramerRao_comparison {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ₀ : ℝ) {α₀ : ℝ}
    (hα₀ : 0 < α₀) :
    (fisherMatrix (mmfbmScoreOp hh hm hH (le_trans one_le_two hN) θ₀
          (sq_pos_of_pos hα₀)))⁻¹ 1 1 = 2 * α₀ ^ 4 / (N : ℝ) ∧
      Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp; modelLaw h H N θ₀ α₀] =
        2 * α₀ ^ 4 / ((N : ℝ) - 1) ∧
      (fisherMatrix (mmfbmScoreOp hh hm hH (le_trans one_le_two hN) θ₀
          (sq_pos_of_pos hα₀)))⁻¹ 1 1 <
        Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp; modelLaw h H N θ₀ α₀] ∧
      Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp; modelLaw h H N θ₀ α₀] /
          (fisherMatrix (mmfbmScoreOp hh hm hH (le_trans one_le_two hN) θ₀
            (sq_pos_of_pos hα₀)))⁻¹ 1 1 = (N : ℝ) / ((N : ℝ) - 1) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) ∧
      ∀ δ : EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ (θ : ℝ) {α : ℝ}, 0 < α → MemLp δ 2 (modelLaw h H N θ α)) →
        (∀ (θ : ℝ) {α : ℝ}, 0 < α →
          ∫ z : EuclideanSpace ℝ (Fin N), δ z ∂(modelLaw h H N θ α) = α ^ 2) →
        (fisherMatrix (mmfbmScoreOp hh hm hH (le_trans one_le_two hN) θ₀
            (sq_pos_of_pos hα₀)))⁻¹ 1 1 < Var[δ; modelLaw h H N θ₀ α₀] := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH (le_trans one_le_two hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  let S := mmfbmScoreOp hh hm hH (le_trans one_le_two hN) θ₀ (sq_pos_of_pos hα₀)
  have hI_inv : (fisherMatrix S)⁻¹ =
      !![(infoScalar h H N / α₀ ^ 2)⁻¹, (0 : ℝ); 0, ((N : ℝ) / (2 * α₀ ^ 4))⁻¹] := by
    rw [fisherMatrix_mmfbmScoreOp hh hm hH (le_trans one_le_two hN) θ₀ hα₀]
    exact inv_diag_fin2 (by positivity) (by positivity)
  have hinv11 : (fisherMatrix S)⁻¹ 1 1 = 2 * α₀ ^ 4 / (N : ℝ) := by rw [hI_inv]; simp [inv_div]
  have hvar := variance_alphaSqTilde_modelLaw hh hm hH hN θ₀ hα₀
  have hlt : (fisherMatrix S)⁻¹ 1 1 <
      Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp; modelLaw h H N θ₀ α₀] := by
    rw [hinv11, hvar]; exact div_lt_div_of_pos_left (by positivity) hN1pos (by linarith)
  have hratio : Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp;
        modelLaw h H N θ₀ α₀] / (fisherMatrix S)⁻¹ 1 1 = (N : ℝ) / ((N : ℝ) - 1) := by
    rw [hinv11, hvar]; field_simp [hNpos.ne', hN1pos.ne', hα₀.ne']
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine (by simpa using h1.inv₀ one_ne_zero :
        Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
    field_simp [hn0, hn1]
  refine ⟨hinv11, hvar, hlt, hratio, hlim, fun δ hmem hunb ↦ ?_⟩
  exact lt_of_lt_of_le hlt (alphaSqTilde_umvue_of_pos_modelLaw hh hm hH hN hmem hunb θ₀ hα₀).1

end FisherAndCramerRao

end Papers.arxiv_2609_16976
