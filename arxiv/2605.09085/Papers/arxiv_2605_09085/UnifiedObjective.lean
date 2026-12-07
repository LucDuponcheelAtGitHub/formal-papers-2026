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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2605_09085.Basic

/-!
# Constant-Target Energy Matching: Unified Reduction, Identifiability, and Corollaries

This module proves the central reduction theorem of Constant-Target Energy Matching (CTEM),
showing that `oracleObjective ν ρ ω f = 2 * sampleObjective ν ρ ω f + oracleObjectiveShift ν ρ ω`
under symmetric comparison weights `ω` and almost everywhere positive density `ρ`, together with
minimizer equivalence, connected-component identifiability of `log ∘ ρ` up to an additive
constant, and specializations to continuous Euclidean spaces and finite discrete state spaces.

## Main declarations

- `Papers.arxiv_2605_09085.quad_swap_integral` and
  `Papers.arxiv_2605_09085.linear_swap_integral`: exchange-symmetry identities for the quadratic
  and linear terms of `oracleObjective` under `Measure.measurePreserving_swap`.
- `Papers.arxiv_2605_09085.computable_ctem_objective`: unified reduction
  `oracleObjective ν ρ ω f = 2 * sampleObjective ν ρ ω f + oracleObjectiveShift ν ρ ω`.
- `Papers.arxiv_2605_09085.oracleObjective_minimizer_iff`: equivalence of objective ordering
  between `oracleObjective` and `sampleObjective`.
- `Papers.arxiv_2605_09085.oracleObjective_nonneg`,
  `Papers.arxiv_2605_09085.oracleObjective_eq_zero_iff_ae`, and
  `Papers.arxiv_2605_09085.connected_component_identifiability`: non-negativity, zero-loss
  characterization, and connected-component identifiability of `f z - Real.log (ρ z)`.
- `Papers.arxiv_2605_09085.continuousObjective`,
  `Papers.arxiv_2605_09085.continuousSubsetObjective`,
  `Papers.arxiv_2605_09085.continuous_ctem_objective`,
  `Papers.arxiv_2605_09085.continuous_subset_ctem_objective`, and
  `Papers.arxiv_2605_09085.continuousObjective_eq_rnDeriv_integral`: continuous-variable
  specialization on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2605_09085.discreteObjective`,
  `Papers.arxiv_2605_09085.discreteOracleObjective`,
  `Papers.arxiv_2605_09085.discreteObjectiveShift`,
  `Papers.arxiv_2605_09085.discrete_ctem_objective`, and
  `Papers.arxiv_2605_09085.discrete_connected_identifiability`: finite discrete specialization
  with respect to `Measure.count`.

## Source correspondence

- `ctem.tex`, `subsec:objective` (`thm:unified`, `eq:sample-only`, `cor:continuous`,
  `eq:cont-loss`, `cor:discrete`, `eq:disc-loss`).
- `ctem.tex`, `app:proofs` (`eq:appendix-quad-swap`–`eq:appendix-J-to-L`,
  `eq:appendix-identifiability-difference`, `eq:appendix-identifiability-constant`) and
  `app:direct-corollaries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_09085

open MeasureTheory Filter

section MeasurabilityAndIntegrability

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
  {ρ : Z → ℝ} {ω : Z → Z → ℝ} {f : Z → ℝ}

private lemma measurable_tanh : Measurable Real.tanh := by
  have h : Real.tanh = fun x ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    funext Real.tanh_eq
  rw [h]
  exact (Real.measurable_exp.sub (Real.measurable_exp.comp measurable_neg)).div
    (Real.measurable_exp.add (Real.measurable_exp.comp measurable_neg))

private lemma measurable_modelTransform (hf : Measurable f) :
    Measurable (fun p : Z × Z ↦ modelTransform f p.1 p.2) := by
  simp only [modelTransform_def]
  exact measurable_tanh.comp (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).div_const 2)

private lemma measurable_modifiedDensityRatio (hρ : Measurable ρ) :
    Measurable (fun p : Z × Z ↦ modifiedDensityRatio ρ p.1 p.2) := by
  simp only [modifiedDensityRatio_def]
  exact ((hρ.comp measurable_fst).sub (hρ.comp measurable_snd)).div
    ((hρ.comp measurable_fst).add (hρ.comp measurable_snd))

private lemma integrable_snd_mul_weight [SigmaFinite ν] (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) (ν.prod ν)) :
    Integrable (fun p : Z × Z ↦ ρ p.2 * ω p.1 p.2) (ν.prod ν) := by
  have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).integrable_comp_emb
    (g := fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) MeasurableEquiv.prodComm.measurableEmbedding
  convert hswap.mpr hint using 2 with p; dsimp; rw [hω_symm p.1 p.2]

private lemma integrable_sum_mul_weight [SigmaFinite ν] (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) (ν.prod ν)) :
    Integrable (fun p : Z × Z ↦ (ρ p.1 + ρ p.2) * ω p.1 p.2) (ν.prod ν) :=
  (hint.add (integrable_snd_mul_weight hω_symm hint)).congr
    (Eventually.of_forall fun _ ↦ (add_mul _ _ _).symm)

private lemma integrable_bounded_mul_weight {g w : Z × Z → ℝ} {C : ℝ}
    (hg : Measurable g) (hC : ∀ p, ‖g p‖ ≤ C)
    (hw_meas : Measurable w) (hw_nonneg : ∀ p, 0 ≤ w p) (hint : Integrable w (ν.prod ν)) :
    Integrable (fun p : Z × Z ↦ g p * w p) (ν.prod ν) := by
  refine Integrable.mono' (hint.const_mul C) (hg.mul hw_meas).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg p)]
  exact mul_le_mul_of_nonneg_right (hC p) (hw_nonneg p)

private lemma integrable_constResidueIntegrand [SigmaFinite ν]
    (hρ : Measurable ρ) (hω : Measurable (Function.uncurry ω))
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hω_nonneg : ∀ z z', 0 ≤ ω z z')
    (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) (ν.prod ν)) :
    Integrable (fun p : Z × Z ↦ constResidueIntegrand ρ ω p.1 p.2) (ν.prod ν) := by
  have hmeas : Measurable (fun p : Z × Z ↦ constResidueIntegrand ρ ω p.1 p.2) := by
    simp only [constResidueIntegrand_def]
    exact ((((hρ.comp measurable_fst).sub (hρ.comp measurable_snd)).pow_const 2).div
      ((hρ.comp measurable_fst).add (hρ.comp measurable_snd))).mul hω
  refine Integrable.mono' (integrable_sum_mul_weight hω_symm hint) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  have hnonneg :=
    constResidueIntegrand_nonneg (hρ_nonneg p.1) (hρ_nonneg p.2) (hω_nonneg p.1 p.2)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact constResidueIntegrand_le (hρ_nonneg p.1) (hρ_nonneg p.2) (hω_nonneg p.1 p.2)

private lemma integrable_oracleIntegrand [SigmaFinite ν]
    (hρ : Measurable ρ) (hω : Measurable (Function.uncurry ω)) (hf : Measurable f)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hω_nonneg : ∀ z z', 0 ≤ ω z z')
    (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) (ν.prod ν)) :
    Integrable (fun p : Z × Z ↦ oracleIntegrand ρ ω f p.1 p.2) (ν.prod ν) := by
  have hmeas : Measurable (fun p : Z × Z ↦ oracleIntegrand ρ ω f p.1 p.2) := by
    simp only [oracleIntegrand_def]
    exact ((((measurable_modelTransform hf).sub
      (measurable_modifiedDensityRatio hρ)).pow_const 2).mul
      ((hρ.comp measurable_fst).add (hρ.comp measurable_snd))).mul hω
  refine Integrable.mono' ((integrable_sum_mul_weight hω_symm hint).const_mul 4)
    hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (oracleIntegrand_nonneg f (hρ_nonneg p.1) (hρ_nonneg p.2) (hω_nonneg p.1 p.2)),
    oracleIntegrand_apply]
  have hdiff : |modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2| ≤ 2 := by
    calc
      |modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2|
        ≤ |modelTransform f p.1 p.2| + |modifiedDensityRatio ρ p.1 p.2| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_modelTransform_le_one f p.1 p.2)
          (abs_modifiedDensityRatio_le_one (hρ_nonneg p.1) (hρ_nonneg p.2))
      _ = 2 := by norm_num
  have hsq : (modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2) ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2)]
  have hw : 0 ≤ (ρ p.1 + ρ p.2) * ω p.1 p.2 :=
    mul_nonneg (add_nonneg (hρ_nonneg p.1) (hρ_nonneg p.2)) (hω_nonneg p.1 p.2)
  calc
    (modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2) ^ 2 * (ρ p.1 + ρ p.2) * ω p.1 p.2
      = (modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2) ^ 2 *
          ((ρ p.1 + ρ p.2) * ω p.1 p.2) := by ring
    _ ≤ 4 * ((ρ p.1 + ρ p.2) * ω p.1 p.2) := mul_le_mul_of_nonneg_right hsq hw

private lemma integrable_modelTransform_pow_weight (hf : Measurable f)
    (k : ℕ) {w : Z × Z → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ p, 0 ≤ w p)
    (hint : Integrable w (ν.prod ν)) :
    Integrable (fun p : Z × Z ↦ (modelTransform f p.1 p.2) ^ k * w p) (ν.prod ν) := by
  refine integrable_bounded_mul_weight (C := 1) ((measurable_modelTransform hf).pow_const k)
    (fun p ↦ ?_) hw_meas hw_nonneg hint
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_modelTransform_le_one f p.1 p.2)

end MeasurabilityAndIntegrability

section UnifiedObjective

variable {Z : Type*} [MeasurableSpace Z]

/-- Exchange-symmetry identity for the quadratic term of `oracleObjective`: swapping `(z, z')`
leaves `∬ (modelTransform f z z') ^ 2 * ρ z' * ω z z' dν dν` unchanged. -/
theorem quad_swap_integral (ν : Measure Z) [SigmaFinite ν]
    {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hω_symm : ∀ z z', ω z z' = ω z' z) :
    ∫ p : Z × Z, (modelTransform f p.1 p.2) ^ 2 * ρ p.2 * ω p.1 p.2 ∂(ν.prod ν) =
      ∫ p : Z × Z, (modelTransform f p.1 p.2) ^ 2 * ρ p.1 * ω p.1 p.2 ∂(ν.prod ν) := by
  have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : Z × Z ↦ (modelTransform f p.1 p.2) ^ 2 * ρ p.1 * ω p.1 p.2)
  rw [← hswap]
  congr 1 with p
  simp only [Prod.fst_swap, Prod.snd_swap, modelTransform_sq_swap, hω_symm p.1 p.2]

/-- Exchange-symmetry identity for the linear term of `oracleObjective`: swapping `(z, z')`
negates `∬ modelTransform f z z' * ρ z' * ω z z' dν dν` by antisymmetry of `modelTransform`. -/
theorem linear_swap_integral (ν : Measure Z) [SigmaFinite ν]
    {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hω_symm : ∀ z z', ω z z' = ω z' z) :
    ∫ p : Z × Z, modelTransform f p.1 p.2 * ρ p.2 * ω p.1 p.2 ∂(ν.prod ν) =
      -∫ p : Z × Z, modelTransform f p.1 p.2 * ρ p.1 * ω p.1 p.2 ∂(ν.prod ν) := by
  have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : Z × Z ↦ modelTransform f p.1 p.2 * ρ p.1 * ω p.1 p.2)
  rw [← hswap, ← integral_neg]
  congr 1 with p
  simp only [Prod.fst_swap, Prod.snd_swap, hω_symm p.1 p.2]
  rw [modelTransform_swap]
  ring

private lemma computable_ctem_objective_of_nonneg (ν : Measure Z) [SigmaFinite ν]
    {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hρ : Measurable ρ) (hω : Measurable (Function.uncurry ω)) (hf : Measurable f)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_ae : ∀ᵐ p : Z × Z ∂(ν.prod ν), 0 ≤ ρ p.1 ∧ 0 ≤ ρ p.2)
    (hω_nonneg : ∀ z z', 0 ≤ ω z z') (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) (ν.prod ν)) :
    oracleObjective ν ρ ω f = 2 * sampleObjective ν ρ ω f + oracleObjectiveShift ν ρ ω := by
  have hw1_m : Measurable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) := (hρ.comp measurable_fst).mul hω
  have hw2_m : Measurable (fun p : Z × Z ↦ ρ p.2 * ω p.1 p.2) := (hρ.comp measurable_snd).mul hω
  have hw1_nn : ∀ p : Z × Z, 0 ≤ ρ p.1 * ω p.1 p.2 :=
    fun p ↦ mul_nonneg (hρ_nonneg p.1) (hω_nonneg p.1 p.2)
  have hw2_nn : ∀ p : Z × Z, 0 ≤ ρ p.2 * ω p.1 p.2 :=
    fun p ↦ mul_nonneg (hρ_nonneg p.2) (hω_nonneg p.1 p.2)
  have hint2 := integrable_snd_mul_weight hω_symm hint
  have hq1 : Integrable (fun p : Z × Z ↦ (modelTransform f p.1 p.2) ^ 2 * ρ p.1 * ω p.1 p.2)
      (ν.prod ν) := by
    simpa only [mul_assoc] using integrable_modelTransform_pow_weight hf 2 hw1_m hw1_nn hint
  have hq2 : Integrable (fun p : Z × Z ↦ (modelTransform f p.1 p.2) ^ 2 * ρ p.2 * ω p.1 p.2)
      (ν.prod ν) := by
    simpa only [mul_assoc] using integrable_modelTransform_pow_weight hf 2 hw2_m hw2_nn hint2
  have hl1 : Integrable (fun p : Z × Z ↦ modelTransform f p.1 p.2 * ρ p.1 * ω p.1 p.2)
      (ν.prod ν) := by
    simpa only [mul_assoc, pow_one] using
      integrable_modelTransform_pow_weight hf 1 hw1_m hw1_nn hint
  have hl2 : Integrable (fun p : Z × Z ↦ modelTransform f p.1 p.2 * ρ p.2 * ω p.1 p.2)
      (ν.prod ν) := by
    simpa only [mul_assoc, pow_one] using
      integrable_modelTransform_pow_weight hf 1 hw2_m hw2_nn hint2
  have hc := integrable_constResidueIntegrand hρ hω hρ_nonneg hω_nonneg hω_symm hint
  have hq12 := hq1.add hq2
  have hl12 := hl1.sub hl2
  have hexpand : oracleObjective ν ρ ω f =
      ∫ p : Z × Z,
        ((modelTransform f p.1 p.2) ^ 2 * ρ p.1 * ω p.1 p.2 +
          (modelTransform f p.1 p.2) ^ 2 * ρ p.2 * ω p.1 p.2 -
          2 * (modelTransform f p.1 p.2 * ρ p.1 * ω p.1 p.2 -
            modelTransform f p.1 p.2 * ρ p.2 * ω p.1 p.2) +
          constResidueIntegrand ρ ω p.1 p.2) ∂(ν.prod ν) := by
    rw [oracleObjective_def]
    refine integral_congr_ae (hρ_ae.mono fun p hp ↦ ?_)
    dsimp only; rw [oracleIntegrand_expand ω f hp.1 hp.2]; ring
  have hsplit : oracleObjective ν ρ ω f =
      ((∫ p, (modelTransform f p.1 p.2) ^ 2 * ρ p.1 * ω p.1 p.2 ∂(ν.prod ν)) +
        (∫ p, (modelTransform f p.1 p.2) ^ 2 * ρ p.2 * ω p.1 p.2 ∂(ν.prod ν))) -
        2 * ((∫ p, modelTransform f p.1 p.2 * ρ p.1 * ω p.1 p.2 ∂(ν.prod ν)) -
          (∫ p, modelTransform f p.1 p.2 * ρ p.2 * ω p.1 p.2 ∂(ν.prod ν))) +
        oracleConstResidue ν ρ ω := by
    rw [hexpand, oracleConstResidue_def]
    exact (integral_add (hq12.sub (hl12.const_mul 2)) hc).trans
      (congrArg (· + _) ((integral_sub hq12 (hl12.const_mul 2)).trans
        (congrArg₂ (· - ·) (integral_add hq1 hq2)
          ((integral_const_mul (μ := ν.prod ν) (2 : ℝ) _).trans
            (congrArg (2 * ·) (integral_sub hl1 hl2))))))
  have hsample : sampleObjective ν ρ ω f =
      (∫ p, (modelTransform f p.1 p.2) ^ 2 * ρ p.1 * ω p.1 p.2 ∂(ν.prod ν)) -
        2 * (∫ p, modelTransform f p.1 p.2 * ρ p.1 * ω p.1 p.2 ∂(ν.prod ν)) +
        ∫ p, ρ p.1 * ω p.1 p.2 ∂(ν.prod ν) := by
    rw [sampleObjective_def]
    have hpt : (fun p : Z × Z ↦ sampleIntegrand ρ ω f p.1 p.2) =
        fun p : Z × Z ↦
          (modelTransform f p.1 p.2) ^ 2 * ρ p.1 * ω p.1 p.2 -
            2 * (modelTransform f p.1 p.2 * ρ p.1 * ω p.1 p.2) + ρ p.1 * ω p.1 p.2 := by
      ext p; simp only [sampleIntegrand_apply, ctemPointwiseLoss_apply]; ring
    rw [hpt]
    exact (integral_add (hq1.sub (hl1.const_mul 2)) hint).trans
      (congrArg (· + _) ((integral_sub hq1 (hl1.const_mul 2)).trans
        (congrArg (_ - ·) (integral_const_mul (μ := ν.prod ν) (2 : ℝ) _))))
  rw [hsplit, quad_swap_integral ν f hω_symm, linear_swap_integral ν f hω_symm,
    hsample, oracleObjectiveShift_def]
  ring

/-- **Unified CTEM objective reduction**: under symmetric comparison weights `ω` and `ν`-a.e.
strictly positive density `ρ`, the density-weighted oracle matching objective equals
`2 * sampleObjective ν ρ ω f + oracleObjectiveShift ν ρ ω`. -/
theorem computable_ctem_objective (ν : Measure Z) [SigmaFinite ν]
    {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hρ : Measurable ρ) (hω : Measurable (Function.uncurry ω)) (hf : Measurable f)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_pos_ae : ∀ᵐ z ∂ν, 0 < ρ z)
    (hω_nonneg : ∀ z z', 0 ≤ ω z z') (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) (ν.prod ν)) :
    oracleObjective ν ρ ω f = 2 * sampleObjective ν ρ ω f + oracleObjectiveShift ν ρ ω := by
  have hρ_ae : ∀ᵐ p : Z × Z ∂(ν.prod ν), 0 ≤ ρ p.1 ∧ 0 ≤ ρ p.2 :=
    ((QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hρ_pos_ae).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hρ_pos_ae)).mono
      fun _ h ↦ ⟨h.1.le, h.2.le⟩
  exact computable_ctem_objective_of_nonneg ν f hρ hω hf hρ_nonneg hρ_ae hω_nonneg hω_symm hint

/-- Minimizing `oracleObjective` is equivalent to minimizing `sampleObjective`. -/
theorem oracleObjective_minimizer_iff (ν : Measure Z) [SigmaFinite ν]
    {ρ : Z → ℝ} {ω : Z → Z → ℝ} {f g : Z → ℝ}
    (hρ : Measurable ρ) (hω : Measurable (Function.uncurry ω))
    (hf : Measurable f) (hg : Measurable g)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_pos_ae : ∀ᵐ z ∂ν, 0 < ρ z)
    (hω_nonneg : ∀ z z', 0 ≤ ω z z') (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) (ν.prod ν)) :
    oracleObjective ν ρ ω f ≤ oracleObjective ν ρ ω g ↔
      sampleObjective ν ρ ω f ≤ sampleObjective ν ρ ω g := by
  rw [computable_ctem_objective ν f hρ hω hf hρ_nonneg hρ_pos_ae hω_nonneg hω_symm hint,
    computable_ctem_objective ν g hρ hω hg hρ_nonneg hρ_pos_ae hω_nonneg hω_symm hint]
  constructor <;> intro h <;> linarith

end UnifiedObjective

section Identifiability

variable {Z : Type*} [MeasurableSpace Z]

/-- The density-weighted oracle objective `oracleObjective ν ρ ω f` is always non-negative. -/
theorem oracleObjective_nonneg (ν : Measure Z)
    {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hω_nonneg : ∀ z z', 0 ≤ ω z z') :
    0 ≤ oracleObjective ν ρ ω f := by
  rw [oracleObjective_def]
  exact integral_nonneg fun p ↦ oracleIntegrand_nonneg f (hρ_nonneg p.1) (hρ_nonneg p.2)
    (hω_nonneg p.1 p.2)

/-- Under `ν`-a.e. positive density `ρ`, `oracleObjective ν ρ ω f = 0` holds if and only if
`f z - Real.log (ρ z) = f z' - Real.log (ρ z')` for `(ν.prod ν)`-almost every pair `(z, z')` with
`0 < ω z z'`. -/
theorem oracleObjective_eq_zero_iff_ae (ν : Measure Z) [SigmaFinite ν]
    {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hρ : Measurable ρ) (hω : Measurable (Function.uncurry ω)) (hf : Measurable f)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_pos_ae : ∀ᵐ z ∂ν, 0 < ρ z)
    (hω_nonneg : ∀ z z', 0 ≤ ω z z') (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1 * ω p.1 p.2) (ν.prod ν)) :
    oracleObjective ν ρ ω f = 0 ↔
      ∀ᵐ p ∂(ν.prod ν), 0 < ω p.1 p.2 → f p.1 - Real.log (ρ p.1) = f p.2 - Real.log (ρ p.2) := by
  have hint_oracle := integrable_oracleIntegrand hρ hω hf hρ_nonneg hω_nonneg hω_symm hint
  have hnonneg : 0 ≤ᶠ[ae (ν.prod ν)] fun p : Z × Z ↦ oracleIntegrand ρ ω f p.1 p.2 :=
    Eventually.of_forall fun p ↦
      oracleIntegrand_nonneg f (hρ_nonneg p.1) (hρ_nonneg p.2) (hω_nonneg p.1 p.2)
  rw [oracleObjective_def, integral_eq_zero_iff_of_nonneg_ae hnonneg hint_oracle]
  have hρ_prod_pos : ∀ᵐ p : Z × Z ∂(ν.prod ν), 0 < ρ p.1 ∧ 0 < ρ p.2 :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hρ_pos_ae).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hρ_pos_ae)
  constructor
  · intro hzero
    refine (hzero.and hρ_prod_pos).mono fun p ⟨hz, hp1, hp2⟩ hωpos ↦ ?_
    exact (oracleIntegrand_eq_zero_iff f hp1 hp2 hωpos).mp hz
  · intro hdiff
    refine (hdiff.and hρ_prod_pos).mono fun p ⟨hd, hp1, hp2⟩ ↦ ?_
    rcases eq_or_lt_of_le (hω_nonneg p.1 p.2) with hω0 | hωpos
    · simp [oracleIntegrand_apply, ← hω0]
    · exact (oracleIntegrand_eq_zero_iff f hp1 hp2 hωpos).mpr (hd hωpos)

/-- If `f - Real.log ∘ ρ` is invariant across every admissible comparison `0 < ω z z'`, then it
is constant along every finite chain of positive-weight comparisons (`ReflTransGen`). -/
theorem connected_component_identifiability {Y : Type*}
    {ρ : Y → ℝ} {ω : Y → Y → ℝ} {f : Y → ℝ}
    (hcomp : ∀ z z', 0 < ω z z' → f z - Real.log (ρ z) = f z' - Real.log (ρ z'))
    {z₁ z₂ : Y} (hreach : Relation.ReflTransGen (fun a b ↦ 0 < ω a b) z₁ z₂) :
    f z₁ - Real.log (ρ z₁) = f z₂ - Real.log (ρ z₂) := by
  induction hreach with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hcomp _ _ hstep)

end Identifiability

section MeasureLevelUnifiedObjective

variable {Z : Type*} [MeasurableSpace Z]

private lemma integrable_snd_on {Ω : Measure (Z × Z)} (hΩ : MeasurePreserving Prod.swap Ω Ω)
    {ρ : Z → ℝ} (hint : Integrable (fun p : Z × Z ↦ ρ p.1) Ω) :
    Integrable (fun p : Z × Z ↦ ρ p.2) Ω := by
  have hswap := hΩ.integrable_comp_emb (g := fun p : Z × Z ↦ ρ p.1)
    MeasurableEquiv.prodComm.measurableEmbedding
  exact hswap.mpr hint

private lemma integrable_sum_on {Ω : Measure (Z × Z)} (hΩ : MeasurePreserving Prod.swap Ω Ω)
    {ρ : Z → ℝ} (hint : Integrable (fun p : Z × Z ↦ ρ p.1) Ω) :
    Integrable (fun p : Z × Z ↦ ρ p.1 + ρ p.2) Ω :=
  hint.add (integrable_snd_on hΩ hint)

private lemma integrable_constResidueIntegrandOn {Ω : Measure (Z × Z)}
    (hΩ : MeasurePreserving Prod.swap Ω Ω) {ρ : Z → ℝ} (hρ : Measurable ρ)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hint : Integrable (fun p : Z × Z ↦ ρ p.1) Ω) :
    Integrable (fun p : Z × Z ↦ constResidueIntegrandOn ρ p.1 p.2) Ω := by
  have hmeas : Measurable (fun p : Z × Z ↦ constResidueIntegrandOn ρ p.1 p.2) := by
    simp only [constResidueIntegrandOn_def]
    exact (((hρ.comp measurable_fst).sub (hρ.comp measurable_snd)).pow_const 2).div
      ((hρ.comp measurable_fst).add (hρ.comp measurable_snd))
  refine Integrable.mono' (integrable_sum_on hΩ hint) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (constResidueIntegrandOn_nonneg (hρ_nonneg p.1) (hρ_nonneg p.2))]
  exact constResidueIntegrandOn_le (hρ_nonneg p.1) (hρ_nonneg p.2)

private lemma integrable_oracleIntegrandOn {Ω : Measure (Z × Z)}
    (hΩ : MeasurePreserving Prod.swap Ω Ω) {ρ : Z → ℝ} (f : Z → ℝ)
    (hρ : Measurable ρ) (hf : Measurable f) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1) Ω) :
    Integrable (fun p : Z × Z ↦ oracleIntegrandOn ρ f p.1 p.2) Ω := by
  have hmeas : Measurable (fun p : Z × Z ↦ oracleIntegrandOn ρ f p.1 p.2) := by
    simp only [oracleIntegrandOn_def]
    exact (((measurable_modelTransform hf).sub
      (measurable_modifiedDensityRatio hρ)).pow_const 2).mul
      ((hρ.comp measurable_fst).add (hρ.comp measurable_snd))
  refine Integrable.mono' ((integrable_sum_on hΩ hint).const_mul 4)
    hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (oracleIntegrandOn_nonneg f (hρ_nonneg p.1) (hρ_nonneg p.2)),
    oracleIntegrandOn_apply]
  have hdiff : |modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2| ≤ 2 := by
    calc
      |modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2|
        ≤ |modelTransform f p.1 p.2| + |modifiedDensityRatio ρ p.1 p.2| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_modelTransform_le_one f p.1 p.2)
          (abs_modifiedDensityRatio_le_one (hρ_nonneg p.1) (hρ_nonneg p.2))
      _ = 2 := by norm_num
  have hsq : (modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2) ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (modelTransform f p.1 p.2 - modifiedDensityRatio ρ p.1 p.2)]
  have hsum_nn : 0 ≤ ρ p.1 + ρ p.2 := add_nonneg (hρ_nonneg p.1) (hρ_nonneg p.2)
  exact mul_le_mul_of_nonneg_right hsq hsum_nn

private lemma integrable_modelTransform_pow_on {Ω : Measure (Z × Z)}
    {f : Z → ℝ} (hf : Measurable f) (k : ℕ) {w : Z × Z → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ p, 0 ≤ w p) (hint : Integrable w Ω) :
    Integrable (fun p : Z × Z ↦ (modelTransform f p.1 p.2) ^ k * w p) Ω := by
  refine Integrable.mono' (hint.const_mul 1)
    (((measurable_modelTransform hf).pow_const k).mul hw_meas).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg p)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_one₀ (abs_nonneg _) (abs_modelTransform_le_one f p.1 p.2)) (hw_nonneg p)

/-- Exchange-symmetry identity for the quadratic term of `oracleObjectiveOn` under a swap-invariant
comparison measure `Ω`. -/
theorem quad_swap_integralOn {Ω : Measure (Z × Z)} (hΩ : MeasurePreserving Prod.swap Ω Ω)
    {ρ : Z → ℝ} (f : Z → ℝ) :
    ∫ p : Z × Z, (modelTransform f p.1 p.2) ^ 2 * ρ p.2 ∂Ω =
      ∫ p : Z × Z, (modelTransform f p.1 p.2) ^ 2 * ρ p.1 ∂Ω := by
  have hswap := hΩ.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : Z × Z ↦ (modelTransform f p.1 p.2) ^ 2 * ρ p.1)
  rw [← hswap]
  congr 1 with p
  simp only [Prod.fst_swap, Prod.snd_swap, modelTransform_sq_swap]

/-- Exchange-symmetry identity for the linear term of `oracleObjectiveOn` under a swap-invariant
comparison measure `Ω`. -/
theorem linear_swap_integralOn {Ω : Measure (Z × Z)} (hΩ : MeasurePreserving Prod.swap Ω Ω)
    {ρ : Z → ℝ} (f : Z → ℝ) :
    ∫ p : Z × Z, modelTransform f p.1 p.2 * ρ p.2 ∂Ω =
      -∫ p : Z × Z, modelTransform f p.1 p.2 * ρ p.1 ∂Ω := by
  have hswap := hΩ.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : Z × Z ↦ modelTransform f p.1 p.2 * ρ p.1)
  rw [← hswap, ← integral_neg]
  congr 1 with p
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [modelTransform_swap]
  ring

/-- **Measure-level unified CTEM objective reduction**: for any swap-invariant comparison measure
`Ω : Measure (Z × Z)` (including singular spherical or mixed-space comparison kernels) and
non-negative `ρ`,
`oracleObjectiveOn Ω ρ f = 2 * sampleObjectiveOn Ω ρ f + oracleObjectiveShiftOn Ω ρ`. -/
theorem computable_ctem_objectiveOn {Ω : Measure (Z × Z)} (hΩ : MeasurePreserving Prod.swap Ω Ω)
    {ρ : Z → ℝ} (f : Z → ℝ) (hρ : Measurable ρ) (hf : Measurable f)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hint : Integrable (fun p : Z × Z ↦ ρ p.1) Ω) :
    oracleObjectiveOn Ω ρ f = 2 * sampleObjectiveOn Ω ρ f + oracleObjectiveShiftOn Ω ρ := by
  have hint2 := integrable_snd_on hΩ hint
  have hq1 : Integrable (fun p : Z × Z ↦ (modelTransform f p.1 p.2) ^ 2 * ρ p.1) Ω :=
    integrable_modelTransform_pow_on hf 2 (hρ.comp measurable_fst) (fun p ↦ hρ_nonneg p.1) hint
  have hq2 : Integrable (fun p : Z × Z ↦ (modelTransform f p.1 p.2) ^ 2 * ρ p.2) Ω :=
    integrable_modelTransform_pow_on hf 2 (hρ.comp measurable_snd) (fun p ↦ hρ_nonneg p.2) hint2
  have hl1 : Integrable (fun p : Z × Z ↦ modelTransform f p.1 p.2 * ρ p.1) Ω := by
    simpa only [pow_one, Function.comp_apply] using
      integrable_modelTransform_pow_on hf 1 (hρ.comp measurable_fst) (fun p ↦ hρ_nonneg p.1) hint
  have hl2 : Integrable (fun p : Z × Z ↦ modelTransform f p.1 p.2 * ρ p.2) Ω := by
    simpa only [pow_one, Function.comp_apply] using
      integrable_modelTransform_pow_on hf 1 (hρ.comp measurable_snd) (fun p ↦ hρ_nonneg p.2) hint2
  have hc := integrable_constResidueIntegrandOn hΩ hρ hρ_nonneg hint
  have hq12 := hq1.add hq2
  have hl12 := hl1.sub hl2
  have hexpand : oracleObjectiveOn Ω ρ f =
      ∫ p : Z × Z,
        ((modelTransform f p.1 p.2) ^ 2 * ρ p.1 + (modelTransform f p.1 p.2) ^ 2 * ρ p.2 -
          2 * (modelTransform f p.1 p.2 * ρ p.1 - modelTransform f p.1 p.2 * ρ p.2) +
          constResidueIntegrandOn ρ p.1 p.2) ∂Ω := by
    rw [oracleObjectiveOn_def]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [oracleIntegrandOn_expand f (hρ_nonneg p.1) (hρ_nonneg p.2)]; ring
  have hsplit : oracleObjectiveOn Ω ρ f =
      ((∫ p, (modelTransform f p.1 p.2) ^ 2 * ρ p.1 ∂Ω) +
        (∫ p, (modelTransform f p.1 p.2) ^ 2 * ρ p.2 ∂Ω)) -
        2 * ((∫ p, modelTransform f p.1 p.2 * ρ p.1 ∂Ω) -
          (∫ p, modelTransform f p.1 p.2 * ρ p.2 ∂Ω)) +
        oracleConstResidueOn Ω ρ := by
    rw [hexpand, oracleConstResidueOn_def]
    exact (integral_add (hq12.sub (hl12.const_mul 2)) hc).trans
      (congrArg (· + _) ((integral_sub hq12 (hl12.const_mul 2)).trans
        (congrArg₂ (· - ·) (integral_add hq1 hq2)
          ((integral_const_mul (μ := Ω) (2 : ℝ) _).trans
            (congrArg (2 * ·) (integral_sub hl1 hl2))))))
  have hsample : sampleObjectiveOn Ω ρ f =
      (∫ p, (modelTransform f p.1 p.2) ^ 2 * ρ p.1 ∂Ω) -
        2 * (∫ p, modelTransform f p.1 p.2 * ρ p.1 ∂Ω) +
        ∫ p, ρ p.1 ∂Ω := by
    rw [sampleObjectiveOn_def]
    have hpt : (fun p : Z × Z ↦ sampleIntegrandOn ρ f p.1 p.2) =
        fun p : Z × Z ↦
          (modelTransform f p.1 p.2) ^ 2 * ρ p.1 -
            2 * (modelTransform f p.1 p.2 * ρ p.1) + ρ p.1 := by
      ext p; simp only [sampleIntegrandOn_apply, ctemPointwiseLoss_apply]; ring
    rw [hpt]
    exact (integral_add (hq1.sub (hl1.const_mul 2)) hint).trans
      (congrArg (· + _) ((integral_sub hq1 (hl1.const_mul 2)).trans
        (congrArg (_ - ·) (integral_const_mul (μ := Ω) (2 : ℝ) _))))
  rw [hsplit, quad_swap_integralOn hΩ f, linear_swap_integralOn hΩ f,
    hsample, oracleObjectiveShiftOn_def]
  ring

/-- Minimizing `oracleObjectiveOn` is equivalent to minimizing `sampleObjectiveOn`. -/
theorem oracleObjectiveOn_minimizer_iff {Ω : Measure (Z × Z)} (hΩ : MeasurePreserving Prod.swap Ω Ω)
    {ρ : Z → ℝ} {f g : Z → ℝ} (hρ : Measurable ρ) (hf : Measurable f) (hg : Measurable g)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hint : Integrable (fun p : Z × Z ↦ ρ p.1) Ω) :
    oracleObjectiveOn Ω ρ f ≤ oracleObjectiveOn Ω ρ g ↔
      sampleObjectiveOn Ω ρ f ≤ sampleObjectiveOn Ω ρ g := by
  rw [computable_ctem_objectiveOn hΩ f hρ hf hρ_nonneg hint,
    computable_ctem_objectiveOn hΩ g hρ hg hρ_nonneg hint]
  constructor <;> intro h <;> linarith

/-- The measure-level oracle objective `oracleObjectiveOn Ω ρ f` is non-negative for non-negative
densities. -/
theorem oracleObjectiveOn_nonneg (Ω : Measure (Z × Z)) {ρ : Z → ℝ} (f : Z → ℝ)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) : 0 ≤ oracleObjectiveOn Ω ρ f := by
  rw [oracleObjectiveOn_def]
  exact integral_nonneg fun p ↦ oracleIntegrandOn_nonneg f (hρ_nonneg p.1) (hρ_nonneg p.2)

/-- Under a swap-invariant comparison measure `Ω` and `Ω`-a.e. positive density on the first
coordinate, `oracleObjectiveOn Ω ρ f = 0` holds if and only if
`f p.1 - Real.log (ρ p.1) = f p.2 - Real.log (ρ p.2)` for `Ω`-almost every pair `p`. -/
theorem oracleObjectiveOn_eq_zero_iff_ae {Ω : Measure (Z × Z)}
    (hΩ : MeasurePreserving Prod.swap Ω Ω) {ρ : Z → ℝ} (f : Z → ℝ)
    (hρ : Measurable ρ) (hf : Measurable f) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_pos_ae : ∀ᵐ p : Z × Z ∂Ω, 0 < ρ p.1)
    (hint : Integrable (fun p : Z × Z ↦ ρ p.1) Ω) :
    oracleObjectiveOn Ω ρ f = 0 ↔
      ∀ᵐ p ∂Ω, f p.1 - Real.log (ρ p.1) = f p.2 - Real.log (ρ p.2) := by
  have hint_oracle := integrable_oracleIntegrandOn hΩ f hρ hf hρ_nonneg hint
  have hnonneg : 0 ≤ᶠ[ae Ω] fun p : Z × Z ↦ oracleIntegrandOn ρ f p.1 p.2 :=
    Eventually.of_forall fun p ↦ oracleIntegrandOn_nonneg f (hρ_nonneg p.1) (hρ_nonneg p.2)
  rw [oracleObjectiveOn_def, integral_eq_zero_iff_of_nonneg_ae hnonneg hint_oracle]
  have hρ_snd_pos : ∀ᵐ p : Z × Z ∂Ω, 0 < ρ p.2 :=
    hΩ.quasiMeasurePreserving.ae hρ_pos_ae
  have hρ_prod_pos : ∀ᵐ p : Z × Z ∂Ω, 0 < ρ p.1 ∧ 0 < ρ p.2 := hρ_pos_ae.and hρ_snd_pos
  constructor
  · intro hzero
    refine (hzero.and hρ_prod_pos).mono fun p ⟨hz, hp1, hp2⟩ ↦ ?_
    exact (oracleIntegrandOn_eq_zero_iff f hp1 hp2).mp hz
  · intro hdiff
    refine (hdiff.and hρ_prod_pos).mono fun p ⟨hd, hp1, hp2⟩ ↦ ?_
    exact (oracleIntegrandOn_eq_zero_iff f hp1 hp2).mpr hd

end MeasureLevelUnifiedObjective

section ContinuousVariables

variable {d : ℕ}

/-- Sample-only CTEM objective `L_{ω,cont}(f)` on `EuclideanSpace ℝ (Fin d)` with respect to
Lebesgue measure `volume`. -/
noncomputable def continuousObjective (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sampleObjective volume ρ ω f

@[simp]
lemma continuousObjective_apply (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousObjective ρ ω f = sampleObjective volume ρ ω f := by
  unfold continuousObjective; rfl

/-- Sample-only CTEM objective restricted to a subset `S ⊆ EuclideanSpace ℝ (Fin d)` via
`volume.restrict S`. -/
noncomputable def continuousSubsetObjective (S : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sampleObjective (volume.restrict S) ρ ω f

@[simp]
lemma continuousSubsetObjective_apply (S : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousSubsetObjective S ρ ω f = sampleObjective (volume.restrict S) ρ ω f := by
  unfold continuousSubsetObjective; rfl

/-- Continuous-variable specialization of the CTEM objective reduction on
`EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_ctem_objective {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : Measurable ρ) (hω : Measurable (Function.uncurry ω)) (hf : Measurable f)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_pos_ae : ∀ᵐ z ∂volume, 0 < ρ z)
    (hω_nonneg : ∀ z z', 0 ≤ ω z z') (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ρ p.1 * ω p.1 p.2) (volume.prod volume)) :
    oracleObjective volume ρ ω f =
      2 * continuousObjective ρ ω f + oracleObjectiveShift volume ρ ω :=
  computable_ctem_objective volume f hρ hω hf hρ_nonneg hρ_pos_ae hω_nonneg hω_symm hint

/-- Subset-restricted continuous-variable specialization of the CTEM objective reduction on
`S ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_subset_ctem_objective (S : Set (EuclideanSpace ℝ (Fin d)))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : Measurable ρ) (hω : Measurable (Function.uncurry ω)) (hf : Measurable f)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_pos_ae : ∀ᵐ z ∂(volume.restrict S), 0 < ρ z)
    (hω_nonneg : ∀ z z', 0 ≤ ω z z') (hω_symm : ∀ z z', ω z z' = ω z' z)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ρ p.1 * ω p.1 p.2) ((volume.restrict S).prod (volume.restrict S))) :
    oracleObjective (volume.restrict S) ρ ω f =
      2 * continuousSubsetObjective S ρ ω f +
        oracleObjectiveShift (volume.restrict S) ρ ω :=
  computable_ctem_objective (volume.restrict S) f hρ hω hf
    hρ_nonneg hρ_pos_ae hω_nonneg hω_symm hint

/-- When `P` is a finite measure absolutely continuous with respect to `volume` and
`ρ z = (P.rnDeriv volume z).toReal`, `continuousObjective ρ ω f` equals the expectation of
`ctemPointwiseLoss f z z' * ω z z'` under `P.prod volume`. -/
theorem continuousObjective_eq_rnDeriv_integral
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P ≪ volume)
    (ω : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousObjective (fun z ↦ (P.rnDeriv volume z).toReal) ω f =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ctemPointwiseLoss f p.1 p.2 * ω p.1 p.2 ∂(P.prod volume) := by
  let vol : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have hrn : P = vol.withDensity (P.rnDeriv vol) :=
    (Measure.withDensity_rnDeriv_eq P vol hP).symm
  have hprod : P.prod vol = (vol.prod vol).withDensity
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ P.rnDeriv vol p.1) := by
    conv_lhs => rw [hrn]
    exact prod_withDensity_left (μ := vol) (ν := vol) (P.measurable_rnDeriv vol)
  have hmeas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ P.rnDeriv vol p.1) :=
    (P.measurable_rnDeriv vol).comp measurable_fst
  have hfst := Measure.quasiMeasurePreserving_fst (μ := vol) (ν := vol)
  have hlt : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(vol.prod vol),
      P.rnDeriv vol p.1 < ⊤ :=
    QuasiMeasurePreserving.ae hfst (P.rnDeriv_lt_top vol)
  change continuousObjective (fun z ↦ (P.rnDeriv vol z).toReal) ω f =
    ∫ p, ctemPointwiseLoss f p.1 p.2 * ω p.1 p.2 ∂(P.prod vol)
  rw [hprod, integral_withDensity_eq_integral_toReal_smul hmeas hlt,
    continuousObjective_apply, sampleObjective_def]
  congr 1 with p
  simp only [sampleIntegrand_apply, smul_eq_mul]; ring

end ContinuousVariables

section DiscreteVariables

variable {Z : Type*} [Fintype Z]

/-- Sample-only CTEM objective `L_{ω,disc}(f)` on a finite state space `Z`. -/
noncomputable def discreteObjective (p : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) : ℝ :=
  ∑ z : Z, ∑ z' : Z, p z * ω z z' * ctemPointwiseLoss f z z'

@[simp]
lemma discreteObjective_apply (p : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) :
    discreteObjective p ω f = ∑ z : Z, ∑ z' : Z, p z * ω z z' * ctemPointwiseLoss f z z' := by
  unfold discreteObjective; rfl

/-- Density-weighted oracle matching objective on a finite state space `Z`. -/
noncomputable def discreteOracleObjective (p : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) : ℝ :=
  ∑ z : Z, ∑ z' : Z, oracleIntegrand p ω f z z'

@[simp]
lemma discreteOracleObjective_apply (p : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) :
    discreteOracleObjective p ω f = ∑ z : Z, ∑ z' : Z, oracleIntegrand p ω f z z' := by
  unfold discreteOracleObjective; rfl

/-- Affine shift relating `discreteOracleObjective` and `2 * discreteObjective` on a finite
state space `Z`. -/
noncomputable def discreteObjectiveShift (p : Z → ℝ) (ω : Z → Z → ℝ) : ℝ :=
  (∑ z : Z, ∑ z' : Z, constResidueIntegrand p ω z z') - 2 * ∑ z : Z, ∑ z' : Z, p z * ω z z'

@[simp]
lemma discreteObjectiveShift_apply (p : Z → ℝ) (ω : Z → Z → ℝ) :
    discreteObjectiveShift p ω =
      (∑ z : Z, ∑ z' : Z, constResidueIntegrand p ω z z') -
        2 * ∑ z : Z, ∑ z' : Z, p z * ω z z' := by
  unfold discreteObjectiveShift; rfl

section CountMeasurable

variable [MeasurableSpace Z] [MeasurableSingletonClass Z]

private lemma integral_prod_count_eq_sum (g : Z → Z → ℝ) :
    ∫ q : Z × Z, g q.1 q.2 ∂(Measure.count.prod Measure.count) = ∑ z : Z, ∑ z' : Z, g z z' := by
  rw [integral_prod _ (Integrable.of_finite)]; simp only [integral_count]

/-- On a finite state space equipped with `Measure.count`, `sampleObjective` equals
`discreteObjective`. -/
theorem sampleObjective_count_eq_discreteObjective (p : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) :
    sampleObjective Measure.count p ω f = discreteObjective p ω f := by
  rw [sampleObjective_def, integral_prod_count_eq_sum (sampleIntegrand p ω f),
    discreteObjective_apply]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
  simp only [sampleIntegrand_apply]; ring

/-- On a finite state space equipped with `Measure.count`, `oracleObjective` equals
`discreteOracleObjective`. -/
theorem oracleObjective_count_eq_discreteOracleObjective (p : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) :
    oracleObjective Measure.count p ω f = discreteOracleObjective p ω f := by
  rw [oracleObjective_def, integral_prod_count_eq_sum (oracleIntegrand p ω f),
    discreteOracleObjective_apply]

/-- On a finite state space equipped with `Measure.count`, `oracleObjectiveShift` equals
`discreteObjectiveShift`. -/
theorem oracleObjectiveShift_count_eq_discreteObjectiveShift (p : Z → ℝ) (ω : Z → Z → ℝ) :
    oracleObjectiveShift Measure.count p ω = discreteObjectiveShift p ω := by
  rw [oracleObjectiveShift_def, oracleConstResidue_def,
    integral_prod_count_eq_sum (constResidueIntegrand p ω),
    integral_prod_count_eq_sum (fun z z' ↦ p z * ω z z'), discreteObjectiveShift_apply]

/-- Finite discrete specialization of the CTEM objective reduction with respect to
`Measure.count`. -/
theorem oracleObjective_count_ctem_objective {p : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hω_nonneg : ∀ z z', 0 ≤ ω z z') (hω_symm : ∀ z z', ω z z' = ω z' z) :
    oracleObjective Measure.count p ω f =
      2 * discreteObjective p ω f + discreteObjectiveShift p ω := by
  let _ : DiscreteMeasurableSpace Z := MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hp_ae : ∀ᵐ q : Z × Z ∂(Measure.count.prod Measure.count), 0 ≤ p q.1 ∧ 0 ≤ p q.2 :=
    Eventually.of_forall fun q ↦ ⟨hp q.1, hp q.2⟩
  have h := computable_ctem_objective_of_nonneg (Measure.count : Measure Z) f
    (measurable_of_countable p) (measurable_of_countable (Function.uncurry ω))
    (measurable_of_countable f) hp hp_ae hω_nonneg hω_symm Integrable.of_finite
  rw [← sampleObjective_count_eq_discreteObjective,
    ← oracleObjectiveShift_count_eq_discreteObjectiveShift]
  exact h

end CountMeasurable

/-- Finite discrete algebraic reduction relating `discreteOracleObjective` and
`discreteObjective`. -/
theorem discrete_ctem_objective {p : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hω_nonneg : ∀ z z', 0 ≤ ω z z') (hω_symm : ∀ z z', ω z z' = ω z' z) :
    discreteOracleObjective p ω f =
      2 * discreteObjective p ω f + discreteObjectiveShift p ω := by
  let _ : MeasurableSpace Z := ⊤
  let _ : DiscreteMeasurableSpace Z := ⟨fun _ ↦ trivial⟩
  rw [← oracleObjective_count_eq_discreteOracleObjective]
  exact oracleObjective_count_ctem_objective f hp hω_nonneg hω_symm

/-- On a finite state space with strictly positive probabilities `0 < p z`,
`discreteOracleObjective p ω f = 0` holds if and only if
`f z - Real.log (p z) = f z' - Real.log (p z')` on every positive-weight comparison `0 < ω z z'`. -/
theorem discrete_oracleObjective_eq_zero_iff {p : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hp_pos : ∀ z, 0 < p z) (hω_nonneg : ∀ z z', 0 ≤ ω z z') :
    discreteOracleObjective p ω f = 0 ↔
      ∀ z z', 0 < ω z z' → f z - Real.log (p z) = f z' - Real.log (p z') := by
  have hnn : ∀ z : Z, ∀ y ∈ (Finset.univ : Finset Z), 0 ≤ oracleIntegrand p ω f z y :=
    fun z y _ ↦ oracleIntegrand_nonneg f (hp_pos z).le (hp_pos y).le (hω_nonneg z y)
  rw [discreteOracleObjective_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ Finset.sum_nonneg (hnn z)]
  constructor
  · intro h z z' hωpos
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (hnn z)).mp (h z (Finset.mem_univ z))
      z' (Finset.mem_univ z')
    exact (oracleIntegrand_eq_zero_iff f (hp_pos z) (hp_pos z') hωpos).mp hz
  · intro hdiff z _
    rw [Finset.sum_eq_zero_iff_of_nonneg (hnn z)]; intro z' _
    rcases eq_or_lt_of_le (hω_nonneg z z') with hω0 | hωpos
    · simp [oracleIntegrand_apply, ← hω0]
    · exact (oracleIntegrand_eq_zero_iff f (hp_pos z) (hp_pos z') hωpos).mpr (hdiff z z' hωpos)

/-- Connected-component identifiability on a finite state space with strictly positive
probabilities `0 < p z`: `discreteOracleObjective p ω f = 0` holds if and only if
`f z - Real.log (p z)` is constant along every chain of positive-weight comparisons. -/
theorem discrete_connected_identifiability {p : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ)
    (hp_pos : ∀ z, 0 < p z) (hω_nonneg : ∀ z z', 0 ≤ ω z z') :
    discreteOracleObjective p ω f = 0 ↔
      ∀ z z', Relation.ReflTransGen (fun a b ↦ 0 < ω a b) z z' →
        f z - Real.log (p z) = f z' - Real.log (p z') := by
  rw [discrete_oracleObjective_eq_zero_iff f hp_pos hω_nonneg]
  exact ⟨fun h _ _ hr ↦ connected_component_identifiability h hr,
    fun h z₁ z₂ hw ↦ h z₁ z₂ (Relation.ReflTransGen.single hw)⟩
end DiscreteVariables
end Papers.arxiv_2605_09085
