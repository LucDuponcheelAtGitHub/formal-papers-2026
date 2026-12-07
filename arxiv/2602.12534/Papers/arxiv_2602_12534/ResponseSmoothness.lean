module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.SubGaussianFeatures

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Response Marginal Measures, Oracle Laws, and $(s, q)$-Smoothness

Formalization of the untruncated response marginal distributions, positive/unlabeled oracle laws,
and Lemma 3.4 (`lem:smoothness`) from Section 3.2 (`subsec:learningTruncationSet`) and
Appendix E.1.2 (`subsubsec:smoothnessProof`) of *Linear Regression with Unknown Truncation Beyond
Gaussian Features* (`arXiv:2602.12534v2`), proved under standard Lean axioms:

1. **Response marginal measures and oracle laws (`eq:closenessGuaranteeS`, `alg:wStar` L468--469)**:
   - `untruncatedGaussianKernel`, `responseMarginalMeasure`, `baseResponseMeasure`.
   - `hasLaw_responseMarginalMeasure`, `hasLaw_unlabeledOracle_truncatedModelMeasure`.
   - `snd_truncatedModelMeasure_eq_cond_baseResponseMeasure`: exact identification of the positive
     oracle law with `(baseResponseMeasure D wStar)[|SStar]`.
   - `responseMarginalMass_le_snd_truncatedModelMeasure_of_subset` and
     `responseMarginalMass_le_div_alpha_baseResponseMeasure`.
   - `counterexample_snd_truncatedModelMeasure_ne_cond_responseMarginalMeasure`: explicit 1D
     two-point witness satisfying all standing model assumptions where `(truncatedModelMeasure
     D wStar SStar).snd` differs from `(responseMarginalMeasure D wStar wStar SStar)[|SStar]`.
2. **Smoothness of shifted response marginals (`lem:smoothness`, Lemma 3.4)**:
   - `responseSmoothnessScale`, `responseSmoothnessExponent`,
     `isSmoothDistribution_responseMarginalMeasure`.

## Main declarations

- `untruncatedGaussianKernel`, `responseMarginalMeasure`, `baseResponseMeasure`
- `snd_truncatedModelMeasure_eq_cond_baseResponseMeasure`
- `counterexample_snd_truncatedModelMeasure_ne_cond_responseMarginalMeasure`
- `responseSmoothnessScale`, `responseSmoothnessExponent`
- `isSmoothDistribution_responseMarginalMeasure`

## Formalization notes

- At `main.tex` L680 and L1845 (`arXiv:2602.12534v2`), the prose identifies the positive-sample
  response law $(x, y) \sim \mathcal{D}_{\mathrm{trunc}} \mapsto y$ with
  $\mathcal{D}_y(w^\star)\vert_{S^\star}$. Because the survival factor $p(x, w^\star; S^\star)$ in
  $\mathcal{D}_{\mathrm{obs}}$ cancels $1 / p(x, w^\star; S^\star)$ in
  $\mathcal{N}(\langle w^\star, x \rangle, 1, S^\star)$, the observed $y$-marginal equals
  $(\mathcal{D}_{y,\mathrm{base}}(w^\star))[ \cdot \mid S^\star ]$ rather than
  $\mathcal{D}_y(w^\star)[ \cdot \mid S^\star ]$ (which weights covariates by
  $p(x, w^\star; S^\star)^2$); see `snd_truncatedModelMeasure_eq_cond_baseResponseMeasure` and
  `counterexample_snd_truncatedModelMeasure_ne_cond_responseMarginalMeasure`. Moreover, for every
  measurable $A \subseteq S^\star$, $\mathcal{D}_y(w^\star; A)$ is bounded above by the observed
  $y$-marginal mass on $A$ (`responseMarginalMass_le_snd_truncatedModelMeasure_of_subset`), so
  `alg:unions` transfers directly without sample-complexity loss.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Response Marginal Measures, Oracle Laws, and 1D Counterexample -/

section ResponseMarginalMeasures

variable {d : ℕ}

/-- Untruncated Gaussian Markov kernel $x \mapsto \mathcal{N}(\langle w, x \rangle, 1)$ used to
define the response marginal distribution $\mathcal{D}_y(w)$ (`main.tex` L671, L1538). -/
def untruncatedGaussianKernel (w : EuclideanSpace ℝ (Fin d)) :
    Kernel (EuclideanSpace ℝ (Fin d)) ℝ where
  toFun x := gaussianReal ⟪w, x⟫_ℝ 1
  measurable' := measurable_gaussianReal.comp
    (((innerSL ℝ w).continuous.measurable).prodMk measurable_const)

@[simp]
theorem untruncatedGaussianKernel_apply (w x : EuclideanSpace ℝ (Fin d)) :
    untruncatedGaussianKernel w x = gaussianReal ⟪w, x⟫_ℝ 1 := rfl

instance isMarkovKernel_untruncatedGaussianKernel (w : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (untruncatedGaussianKernel w) :=
  ⟨fun x ↦ by rw [untruncatedGaussianKernel_apply]; infer_instance⟩

private lemma sfinite_obsFeatureMeasure' (D : Measure (Euc d)) [SFinite D] (wStar : Euc d)
    (SStar : Set ℝ) : SFinite (obsFeatureMeasure D wStar SStar) := by
  rw [obsFeatureMeasure_def]; infer_instance

private lemma isFiniteMeasure_obsFeatureMeasure (D : Measure (Euc d)) [IsFiniteMeasure D]
    (wStar : Euc d) {SStar : Set ℝ} (hS : MeasurableSet SStar) :
    IsFiniteMeasure (obsFeatureMeasure D wStar SStar) :=
  (integrable_const_iff.mp
    (integrable_obsFeatureMeasure hS (integrable_const (1 : ℝ)))).resolve_left one_ne_zero

/-- Unconditional response marginal distribution $\mathcal{D}_y(w)$ on $\mathbb{R}$ when
$x \sim \mathcal{D}_{\mathrm{obs}}$ and $y \mid x \sim \mathcal{N}(\langle w, x \rangle, 1)$
(`main.tex` L671--677, L1538--1545). -/
def responseMarginalMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) : Measure ℝ :=
  ((obsFeatureMeasure D wStar SStar) ⊗ₘ untruncatedGaussianKernel w).snd

theorem responseMarginalMeasure_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    responseMarginalMeasure D wStar w SStar =
      ((obsFeatureMeasure D wStar SStar) ⊗ₘ untruncatedGaussianKernel w).snd := rfl

/-- Under positive expected survival mass, `responseMarginalMeasure` is a probability measure. -/
theorem isProbabilityMeasure_responseMarginalMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (wStar w : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    (hS : MeasurableSet SStar) (hpos : 0 < expectedSurvivalProb D wStar SStar) :
    IsProbabilityMeasure (responseMarginalMeasure D wStar w SStar) := by
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hS hpos
  rw [responseMarginalMeasure_def]; infer_instance

/-- Evaluation of `responseMarginalMeasure` on a measurable set $T \subseteq \mathbb{R}$. -/
theorem responseMarginalMeasure_apply (D : Measure (EuclideanSpace ℝ (Fin d))) [SFinite D]
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) {T : Set ℝ} (hT : MeasurableSet T) :
    responseMarginalMeasure D wStar w SStar T =
      ∫⁻ x, (gaussianReal ⟪w, x⟫_ℝ 1) T ∂(obsFeatureMeasure D wStar SStar) := by
  let _ := sfinite_obsFeatureMeasure' D wStar SStar
  rw [responseMarginalMeasure_def, Measure.snd_apply hT,
    Measure.compProd_apply (hT.preimage measurable_snd)]
  exact lintegral_congr fun _ ↦ rfl

/-- Real-valued mass of `responseMarginalMeasure` equals `responseMarginalMass`
(`eq:closenessGuaranteeS`, `main.tex` L1538--1545). -/
@[simp]
theorem responseMarginalMeasure_real_eq_responseMarginalMass
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure D]
    (wStar w : EuclideanSpace ℝ (Fin d)) {SStar T : Set ℝ}
    (hS : MeasurableSet SStar) (hT : MeasurableSet T) :
    (responseMarginalMeasure D wStar w SStar).real T =
      responseMarginalMass D wStar w SStar T := by
  let _ := isFiniteMeasure_obsFeatureMeasure D wStar hS
  rw [Measure.real_def, responseMarginalMeasure_apply D wStar w SStar hT, responseMarginalMass_def]
  have heq : (fun x : Euc d ↦ (gaussianReal ⟪w, x⟫_ℝ 1) T) =
      fun x ↦ ENNReal.ofReal (survivalProb x w T) := funext fun x ↦ by
    rw [survivalProb_def, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_survivalProb (obsFeatureMeasure D wStar SStar) w hT)
    (ae_of_all _ fun x ↦ survivalProb_nonneg x w T),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ survivalProb_nonneg x w T)]

private lemma map_add_inner_prod_gaussianReal (μ : Measure (Euc d)) [SFinite μ] (w : Euc d) :
    (μ.prod (gaussianReal 0 1)).map (fun p : Euc d × ℝ ↦ ⟪w, p.1⟫_ℝ + p.2) =
      (μ ⊗ₘ untruncatedGaussianKernel w).snd := by
  have hm : Measurable (fun p : Euc d × ℝ ↦ ⟪w, p.1⟫_ℝ + p.2) :=
    (((innerSL ℝ w).continuous.comp continuous_fst).add continuous_snd).measurable
  ext T hT
  rw [Measure.map_apply hm hT, Measure.prod_apply (hT.preimage hm), Measure.snd_apply hT,
    Measure.compProd_apply (hT.preimage measurable_snd)]
  refine lintegral_congr fun x ↦ ?_
  have hsh : (gaussianReal 0 1).map (fun z : ℝ ↦ ⟪w, x⟫_ℝ + z) = gaussianReal ⟪w, x⟫_ℝ 1 := by
    simpa [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 1) ⟪w, x⟫_ℝ
  change (gaussianReal 0 1) ((fun z : ℝ ↦ ⟪w, x⟫_ℝ + z) ⁻¹' T) = (gaussianReal ⟪w, x⟫_ℝ 1) T
  rw [← hsh, Measure.map_apply (f := fun z : ℝ ↦ ⟪w, x⟫_ℝ + z) (measurable_const.add measurable_id)
    hT]

/-- If $x \sim \mathcal{D}_{\mathrm{obs}}$ and $\xi \sim \mathcal{N}(0, 1)$ are independent, then
$\langle w, x \rangle + \xi$ has law `responseMarginalMeasure D wStar w SStar`. -/
theorem hasLaw_responseMarginalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))} [SFinite D]
    {wStar : EuclideanSpace ℝ (Fin d)} (w : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {ξ : Ω → ℝ}
    (hx : HasLaw x (obsFeatureMeasure D wStar SStar) P)
    (hξ : HasLaw ξ (gaussianReal 0 1) P) (hindep : IndepFun x ξ P) :
    HasLaw (fun ω ↦ ⟪w, x ω⟫_ℝ + ξ ω) (responseMarginalMeasure D wStar w SStar) P := by
  let _ := sfinite_obsFeatureMeasure' D wStar SStar
  have hprod : HasLaw (fun ω ↦ (x ω, ξ ω))
      ((obsFeatureMeasure D wStar SStar).prod (gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hx hξ).mp hindep
  have hm : Measurable (fun p : Euc d × ℝ ↦ ⟪w, p.1⟫_ℝ + p.2) :=
    (((innerSL ℝ w).continuous.comp continuous_fst).add continuous_snd).measurable
  refine ⟨hm.comp_aemeasurable hprod.aemeasurable, ?_⟩
  rw [show (fun ω ↦ ⟪w, x ω⟫_ℝ + ξ ω) = (fun p : Euc d × ℝ ↦ ⟪w, p.1⟫_ℝ + p.2) ∘
      fun ω ↦ (x ω, ξ ω) from rfl, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
    hprod.aemeasurable, hprod.map_eq, map_add_inner_prod_gaussianReal, responseMarginalMeasure_def]

/-- Exact law of the synthetic unlabeled oracle $\mathcal{O}_{\mathcal{D}}$ (`alg:wStar` L469):
drawing $(x, y) \sim \text{truncatedModelMeasure}$ and independent $\xi \sim \mathcal{N}(0, 1)$
yields $\langle w, x \rangle + \xi \sim \mathcal{D}_y(w)$. -/
theorem hasLaw_unlabeledOracle_truncatedModelMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {D : Measure (EuclideanSpace ℝ (Fin d))} [SFinite D]
    {wStar : EuclideanSpace ℝ (Fin d)} (w : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    {xy : Ω → EuclideanSpace ℝ (Fin d) × ℝ} {ξ : Ω → ℝ}
    (hxy : HasLaw xy (truncatedModelMeasure D wStar SStar) P)
    (hξ : HasLaw ξ (gaussianReal 0 1) P) (hindep : IndepFun xy ξ P) :
    HasLaw (fun ω ↦ ⟪w, (xy ω).1⟫_ℝ + ξ ω) (responseMarginalMeasure D wStar w SStar) P :=
  hasLaw_responseMarginalMeasure w ((hasLaw_fst_truncatedModelMeasure D wStar SStar).comp hxy) hξ
    (hindep.comp measurable_fst measurable_id)

/-- Base (pre-truncation) response marginal distribution on $\mathbb{R}$ when $x \sim \mathcal{D}$
and $y \mid x \sim \mathcal{N}(\langle w, x \rangle, 1)$. -/
def baseResponseMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  (D ⊗ₘ untruncatedGaussianKernel w).snd

theorem baseResponseMeasure_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    baseResponseMeasure D w = (D ⊗ₘ untruncatedGaussianKernel w).snd := rfl

instance isProbabilityMeasure_baseResponseMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (w : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (baseResponseMeasure D w) := by
  rw [baseResponseMeasure_def]; infer_instance

theorem baseResponseMeasure_apply (D : Measure (EuclideanSpace ℝ (Fin d))) [SFinite D]
    (w : EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT : MeasurableSet T) :
    baseResponseMeasure D w T = ∫⁻ x, (gaussianReal ⟪w, x⟫_ℝ 1) T ∂D := by
  rw [baseResponseMeasure_def, Measure.snd_apply hT,
    Measure.compProd_apply (hT.preimage measurable_snd)]
  exact lintegral_congr fun _ ↦ rfl

/-- Real-valued mass of `baseResponseMeasure` as $\int p(x, w; T)\,\mathrm{d}\mathcal{D}$. -/
theorem baseResponseMeasure_real_eq_integral_survivalProb
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure D]
    (w : EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT : MeasurableSet T) :
    (baseResponseMeasure D w).real T = ∫ x, survivalProb x w T ∂D := by
  rw [Measure.real_def, baseResponseMeasure_apply D w hT]
  have heq : (fun x : Euc d ↦ (gaussianReal ⟪w, x⟫_ℝ 1) T) =
      fun x ↦ ENNReal.ofReal (survivalProb x w T) := funext fun x ↦ by
    rw [survivalProb_def, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_survivalProb D w hT)
    (ae_of_all _ fun x ↦ survivalProb_nonneg x w T),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ survivalProb_nonneg x w T)]

@[simp]
theorem baseResponseMeasure_real_eq_expectedSurvivalProb
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure D]
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hS : MeasurableSet SStar) :
    (baseResponseMeasure D wStar).real SStar = expectedSurvivalProb D wStar SStar :=
  baseResponseMeasure_real_eq_integral_survivalProb D wStar hS

/-- **Exact Law of the Positive Oracle $\mathcal{O}_{\mathcal{D}^\star_+}$ (`alg:wStar` L468)**:
The $y$-marginal of `truncatedModelMeasure D wStar SStar` equals the conditional distribution
`(baseResponseMeasure D wStar)[|SStar]`. -/
theorem snd_truncatedModelMeasure_eq_cond_baseResponseMeasure
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure D]
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    (hS : MeasurableSet SStar) (hpos : 0 < expectedSurvivalProb D wStar SStar) :
    (truncatedModelMeasure D wStar SStar).snd = (baseResponseMeasure D wStar)[|SStar] := by
  let _ := sfinite_obsFeatureMeasure' D wStar SStar
  let _ : IsFiniteMeasure (baseResponseMeasure D wStar) := by
    rw [baseResponseMeasure_def]; infer_instance
  set Z := expectedSurvivalProb D wStar SStar
  have hbase_S : (baseResponseMeasure D wStar) SStar = ENNReal.ofReal Z := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
      baseResponseMeasure_real_eq_expectedSurvivalProb D wStar hS]
  ext E hE
  rw [Measure.snd_apply hE, truncatedModelMeasure_def,
    Measure.compProd_apply (hE.preimage measurable_snd), ProbabilityTheory.cond_apply hS, hbase_S,
    baseResponseMeasure_apply D wStar (hS.inter hE)]
  have hm1 : Measurable (fun x ↦ ENNReal.ofReal (survivalProb x wStar SStar / Z)) :=
    ((measurable_survivalProb wStar hS).div_const Z).ennreal_ofReal
  have hm2 : Measurable (fun x : Euc d ↦ truncatedNormalKernel wStar SStar x E) :=
    (truncatedNormalKernel wStar SStar).measurable_coe hE
  change ∫⁻ x, truncatedNormalKernel wStar SStar x E ∂(obsFeatureMeasure D wStar SStar) = _
  have hm3 : Measurable (fun x : Euc d ↦ (gaussianReal ⟪wStar, x⟫_ℝ 1) (SStar ∩ E)) :=
    (untruncatedGaussianKernel wStar).measurable_coe (hS.inter hE)
  rw [obsFeatureMeasure_def, lintegral_withDensity_eq_lintegral_mul D hm1 hm2,
    ← lintegral_const_mul _ hm3]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [truncatedNormalKernel_apply]
  split_ifs with hx
  · rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply hS]
    have hp_eq : (gaussianReal ⟪wStar, x⟫_ℝ 1) SStar =
        ENNReal.ofReal (survivalProb x wStar SStar) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hp_ne : ENNReal.ofReal (survivalProb x wStar SStar) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hx).ne'
    rw [hp_eq, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, mul_comm _ (ENNReal.ofReal Z)⁻¹,
      mul_assoc, ← mul_assoc (ENNReal.ofReal (survivalProb x wStar SStar)),
      ENNReal.mul_inv_cancel hp_ne ENNReal.ofReal_ne_top, one_mul]
  · have hp0 : survivalProb x wStar SStar = 0 :=
      le_antisymm (not_lt.mp hx) (survivalProb_nonneg x wStar SStar)
    have hS0 : (gaussianReal ⟪wStar, x⟫_ℝ 1) SStar = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def, ← survivalProb_def,
        hp0, ENNReal.ofReal_zero]
    have hSE0 : (gaussianReal ⟪wStar, x⟫_ℝ 1) (SStar ∩ E) = 0 :=
      measure_mono_null Set.inter_subset_left hS0
    simp [hp0, hSE0]

/-- If $(x, y) \sim \text{truncatedModelMeasure}$, then $y$ has law
`(baseResponseMeasure D wStar)[|SStar]`. -/
theorem hasLaw_snd_truncatedModelMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    (hS : MeasurableSet SStar) (hpos : 0 < expectedSurvivalProb D wStar SStar)
    {xy : Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hxy : HasLaw xy (truncatedModelMeasure D wStar SStar) P) :
    HasLaw (fun ω ↦ (xy ω).2) ((baseResponseMeasure D wStar)[|SStar]) P := by
  rw [← snd_truncatedModelMeasure_eq_cond_baseResponseMeasure D wStar hS hpos]
  exact HasLaw.comp ⟨measurable_snd.aemeasurable, rfl⟩ hxy

/-- Observed responses under `truncatedModelMeasure` lie in $S^\star$ almost surely. -/
theorem snd_truncatedModelMeasure_compl_eq_zero
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure D]
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    (hS : MeasurableSet SStar) (hpos : 0 < expectedSurvivalProb D wStar SStar) :
    (truncatedModelMeasure D wStar SStar).snd SStarᶜ = 0 := by
  rw [snd_truncatedModelMeasure_eq_cond_baseResponseMeasure D wStar hS hpos,
    ProbabilityTheory.cond_apply hS]; simp

/-- Pointwise domination of `responseMarginalMass` on measurable subsets $A \subseteq S^\star$ by
the positive-oracle response law `(truncatedModelMeasure D wStar SStar).snd`. -/
theorem responseMarginalMass_le_snd_truncatedModelMeasure_of_subset
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure D]
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar A : Set ℝ}
    (hS : MeasurableSet SStar) (hpos : 0 < expectedSurvivalProb D wStar SStar)
    (hA : MeasurableSet A) (hAS : A ⊆ SStar) :
    responseMarginalMass D wStar wStar SStar A ≤
      ((truncatedModelMeasure D wStar SStar).snd).real A := by
  let _ : IsFiniteMeasure (baseResponseMeasure D wStar) := by
    rw [baseResponseMeasure_def]; infer_instance
  rw [responseMarginalMass_def, integral_obsFeatureMeasure_real D wStar hS,
    snd_truncatedModelMeasure_eq_cond_baseResponseMeasure D wStar hS hpos,
    Measure.real_def, ProbabilityTheory.cond_apply hS, Set.inter_eq_self_of_subset_right hAS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def,
    baseResponseMeasure_real_eq_expectedSurvivalProb D wStar hS,
    baseResponseMeasure_real_eq_integral_survivalProb D wStar hA, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  refine integral_mono ?_ (integrable_survivalProb D wStar hA) fun x ↦
    mul_le_of_le_one_left (survivalProb_nonneg x wStar A) (survivalProb_le_one x wStar SStar)
  refine (integrable_survivalProb D wStar hA).mono'
    ((measurable_survivalProb wStar hS).mul (measurable_survivalProb wStar hA)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (survivalProb_nonneg _ _ _) (survivalProb_nonneg _ _ _))]
  exact mul_le_of_le_one_left (survivalProb_nonneg x wStar A) (survivalProb_le_one x wStar SStar)

/-- Change-of-measure upper bound between `responseMarginalMass` and `baseResponseMeasure` under
`HasSurvivalMass`. -/
theorem responseMarginalMass_le_div_alpha_baseResponseMeasure
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar T : Set ℝ} {α : ℝ}
    (hS : MeasurableSet SStar) (hT : MeasurableSet T) (hmass : HasSurvivalMass D wStar SStar α) :
    responseMarginalMass D wStar wStar SStar T ≤
      (1 / α) * (baseResponseMeasure D wStar).real T := by
  have hb := integral_obsFeatureMeasure_bounds hS hmass (integrable_survivalProb D wStar hT)
    fun x ↦ survivalProb_nonneg x wStar T
  rw [baseResponseMeasure_real_eq_integral_survivalProb D wStar hT, responseMarginalMass_def]
  exact hb.2.1.trans hb.2.2

private lemma gaussianReal_Icc_bounds (μ : ℝ) {a b c : ℝ} (hab : a ≤ b) :
    ((∀ z ∈ Set.Icc a b, c ≤ gaussianPDFReal μ 1 z) →
      (b - a) * c ≤ (gaussianReal μ 1).real (Set.Icc a b)) ∧
    ((∀ z ∈ Set.Icc a b, gaussianPDFReal μ 1 z ≤ c) →
      (gaussianReal μ 1).real (Set.Icc a b) ≤ (b - a) * c) := by
  have hfin : (volume : Measure ℝ) (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hconst : ∫ z, (Set.Icc a b).indicator (fun _ ↦ c) z = (b - a) * c := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  have hint_c : Integrable ((Set.Icc a b).indicator (fun _ ↦ c)) :=
    (integrableOn_const (hs := hfin)).integrable_indicator measurableSet_Icc
  have hint_pdf : Integrable ((Set.Icc a b).indicator (gaussianPDFReal μ 1)) :=
    (integrable_gaussianPDFReal μ 1).indicator measurableSet_Icc
  refine ⟨fun hlo ↦ ?_, fun hhi ↦ ?_⟩
  · rw [← hconst, gaussianReal_real_eq_integral_indicator μ measurableSet_Icc]
    exact integral_mono hint_c hint_pdf fun z ↦ by
      by_cases hz : z ∈ Set.Icc a b <;> simp [hz, hlo z]
  · rw [← hconst, gaussianReal_real_eq_integral_indicator μ measurableSet_Icc]
    exact integral_mono hint_pdf hint_c fun z ↦ by
      by_cases hz : z ∈ Set.Icc a b <;> simp [hz, hhi z]

private lemma gaussianPDFReal_le_of_sq_ge (μ₁ μ₂ z₁ z₂ : ℝ)
    (h : (z₂ - μ₂) ^ 2 ≤ (z₁ - μ₁) ^ 2) :
    gaussianPDFReal μ₁ 1 z₁ ≤ gaussianPDFReal μ₂ 1 z₂ := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private lemma gaussianPDFReal_lt_of_sq_gt (μ₁ μ₂ z₁ z₂ : ℝ)
    (h : (z₂ - μ₂) ^ 2 < (z₁ - μ₁) ^ 2) :
    gaussianPDFReal μ₁ 1 z₁ < gaussianPDFReal μ₂ 1 z₂ := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith))
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))

/-- **1D Counterexample to `D*_+ = D_y(wStar)|_{SStar}` (`main.tex` L680 & L1845)**:
There exists a two-point covariate distribution $\mathcal{D}$ on $\mathbb{R}^1$, nonzero $w^\star$,
and single closed interval $S^\star = [1, 3]$ satisfying all standing model assumptions
(`HasSurvivalMass`, `IsSubGaussianFeature`, `HasFeatureMomentBounds`,
`HasIdentifiableObsSecondMoment`, `IsUnionOfClosedIntervals 1 SStar`) for which
`(truncatedModelMeasure D wStar SStar).snd ≠ (responseMarginalMeasure D wStar wStar SStar)[|SStar]`.
The positive-sample response law weights covariates by $p(x, w^\star; S^\star) \cdot (1 / p) = 1$,
whereas conditioning $\mathcal{D}_y(w^\star)$ on $S^\star$ weights covariates by
$p(x, w^\star; S^\star)^2$. -/
theorem counterexample_snd_truncatedModelMeasure_ne_cond_responseMarginalMeasure :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar : EuclideanSpace ℝ (Fin 1)) (SStar : Set ℝ) (α σ Λ M ρ : ℝ),
      wStar ≠ 0 ∧ IsUnionOfClosedIntervals 1 SStar ∧
      HasSurvivalMass D wStar SStar α ∧ IsSubGaussianFeature D σ ∧
      HasFeatureMomentBounds D Λ M ∧ HasIdentifiableObsSecondMoment D wStar SStar ρ ∧
      (truncatedModelMeasure D wStar SStar).snd ≠
        (responseMarginalMeasure D wStar wStar SStar)[|SStar] := by
  let e0 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have he0_ne : e0 ≠ 0 := norm_ne_zero_iff.mp (by rw [he0_norm]; exact one_ne_zero)
  let x1 : Euc 1 := (2 : ℝ) • e0
  let half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  let D : Measure (Euc 1) := half • Measure.dirac 0 + half • Measure.dirac x1
  have hprob : IsProbabilityMeasure D := ⟨by
    simp only [D, half, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩
  have hint_D : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : Euc 1 → E),
      Integrable f D ∧ ∫ x, f x ∂D = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f x1 := fun f ↦ by
    have hi0 := (integrable_dirac (a := (0 : Euc 1)) (f := f) (by simp)).smul_measure
      (c := half) ENNReal.ofReal_ne_top
    have hi1 := (integrable_dirac (a := x1) (f := f) (by simp)).smul_measure
      (c := half) ENNReal.ofReal_ne_top
    refine ⟨hi0.add_measure hi1, ?_⟩
    rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hμ_D : ∫ x, x ∂D = e0 := by
    rw [(hint_D fun x : Euc 1 ↦ x).2, smul_zero, zero_add, smul_smul]; norm_num
  have hsg : IsSubGaussianFeature D 2 := by
    refine ⟨one_le_two, (hint_D fun x : Euc 1 ↦ x).1, fun v hv ↦ ?_⟩
    set X : Euc 1 → ℝ := fun x ↦ ⟪x - ∫ x', x' ∂D, v⟫_ℝ
    have hX_m : Measurable X :=
      ((continuous_id.sub continuous_const).inner continuous_const).measurable
    have hX0 : |X 0| ≤ 1 := by
      dsimp [X]; rw [hμ_D, zero_sub, inner_neg_left, abs_neg]
      exact (abs_real_inner_le_norm e0 v).trans_eq (by rw [he0_norm, hv, mul_one])
    have hX1 : |X x1| ≤ 1 := by
      dsimp [X, x1]; rw [hμ_D, show (2 : ℝ) • e0 - e0 = e0 by rw [two_smul, add_sub_cancel_right]]
      exact (abs_real_inner_le_norm e0 v).trans_eq (by rw [he0_norm, hv, mul_one])
    have hexp_le : ∀ {a : ℝ}, |a| ≤ 1 → Real.exp ((|a| / 2) ^ (2 : ℝ)) ≤ 2 := fun {a} ha ↦ by
      rw [Real.rpow_two]
      exact (Real.exp_le_exp.mpr (by nlinarith [ha, abs_nonneg a, Real.log_two_gt_d9])).trans_eq
        (Real.exp_log zero_lt_two)
    refine psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two zero_lt_two
      hX_m.aestronglyMeasurable ?_
    have hm_exp : Measurable (fun x ↦ ENNReal.ofReal (Real.exp ((|X x| / 2) ^ (2 : ℝ)))) :=
      (((continuous_abs.div_const 2).measurable.comp hX_m).pow_const 2 |>.exp).ennreal_ofReal
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm_exp, lintegral_dirac' _ hm_exp]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hexp_le hX0)) zero_le)
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hexp_le hX1)) zero_le)).trans_eq ?_
    dsimp [half]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hmom : HasFeatureMomentBounds D 6 9 := by
    simpa only [show (2 : ℝ) * (2 + 1) = 6 by norm_num, show (3 : ℝ) * (2 + 1) = 9 by norm_num]
      using hsg.hasFeatureMomentBounds (β := 1) (by rw [hμ_D, he0_norm])
  let SStar : Set ℝ := Set.Icc 1 3; let B : Set ℝ := Set.Icc 1 2; let C : Set ℝ := Set.Ioc 2 3
  have hS_int : IsUnionOfClosedIntervals 1 SStar := ⟨fun _ ↦ 1, fun _ ↦ 3, by ext x; simp [SStar]⟩
  have hS_m : MeasurableSet SStar := measurableSet_Icc
  have hB_m : MeasurableSet B := measurableSet_Icc; have hC_m : MeasurableSet C := measurableSet_Ioc
  have hBS : B ⊆ SStar := Set.Icc_subset_Icc_right (by norm_num)
  have hBC_union : B ∪ C = SStar := Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)
  have hBC_disj : Disjoint B C := Set.disjoint_left.mpr fun _ hb hc ↦ not_lt.mpr hb.2 hc.1
  have hin0 : ⟪e0, (0 : Euc 1)⟫_ℝ = 0 := inner_zero_right _
  have hin1 : ⟪e0, x1⟫_ℝ = 2 := by
    dsimp [x1]; rw [inner_smul_right, real_inner_self_eq_norm_sq, he0_norm]; ring
  set p0 := (gaussianReal 0 1).real SStar; set p1 := (gaussianReal 2 1).real SStar
  set q0 := (gaussianReal 0 1).real B; set q1 := (gaussianReal 2 1).real B
  set r0 := (gaussianReal 0 1).real C; set r1 := (gaussianReal 2 1).real C
  have hp0_split : p0 = q0 + r0 := by
    dsimp [p0, q0, r0]
    rw [← hBC_union, measureReal_union hBC_disj hC_m (measure_ne_top _ _) (measure_ne_top _ _)]
  have hp1_split : p1 = q1 + r1 := by
    dsimp [p1, q1, r1]
    rw [← hBC_union, measureReal_union hBC_disj hC_m (measure_ne_top _ _) (measure_ne_top _ _)]
  have hr1_eq_q1 : r1 = q1 := by
    have := nullSingletonClass_gaussianReal (μ := 2) (v := 1) one_ne_zero
    have hIcc23 : (gaussianReal 2 1).real (Set.Icc 2 3) = r1 := by
      have hu : ({2} : Set ℝ) ∪ C = Set.Icc 2 3 := by
        rw [← Set.Icc_self, Set.Icc_union_Ioc_eq_Icc le_rfl (by norm_num)]
      have hd : Disjoint ({2} : Set ℝ) C := Set.disjoint_singleton_left.mpr fun h ↦ h.1.ne rfl
      rw [← hu, measureReal_union hd hC_m (measure_ne_top _ _) (measure_ne_top _ _)]
      simp [Measure.real_def, measure_singleton, r1]
    have hsym : (gaussianReal 2 1).map (fun z : ℝ ↦ 4 - z) = gaussianReal 2 1 := by
      simpa [show (4 : ℝ) - 2 = 2 by norm_num] using gaussianReal_map_const_sub (μ := 2) (v := 1) 4
    have hm_sub : Measurable (fun z : ℝ ↦ (4 : ℝ) - z) := measurable_const.sub measurable_id
    rw [← hIcc23, Measure.real_def, ← hsym, Measure.map_apply hm_sub measurableSet_Icc,
      ← Measure.real_def]
    congr 1; ext z; simp only [mem_preimage, mem_Icc, B]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hphi2_lt_32 := gaussianPDFReal_lt_of_sq_gt 0 0 2 (3 / 2) (by norm_num)
  have hphi32_lt_1 := gaussianPDFReal_lt_of_sq_gt 0 0 (3 / 2) 1 (by norm_num)
  have hq1_ge : gaussianPDFReal 0 1 1 ≤ q1 := by
    linarith [(gaussianReal_Icc_bounds 2 (a := 1) (b := 2) (c := gaussianPDFReal 0 1 1)
      (by norm_num)).1 fun z hz ↦ gaussianPDFReal_le_of_sq_ge 0 2 1 z (by nlinarith [hz.1, hz.2])]
  have hq1_pos : 0 < q1 := (gaussianPDFReal_pos 0 1 1 one_ne_zero).trans_le hq1_ge
  have hp1_pos : 0 < p1 := by linarith [hp1_split, hr1_eq_q1]
  have hq0_le : q0 ≤ gaussianPDFReal 0 1 1 := by
    linarith [(gaussianReal_Icc_bounds 0 (a := 1) (b := 2) (c := gaussianPDFReal 0 1 1)
      (by norm_num)).2 fun z hz ↦ gaussianPDFReal_le_of_sq_ge 0 0 z 1 (by nlinarith [hz.1, hz.2])]
  have hr0_le : r0 ≤ gaussianPDFReal 0 1 2 := by
    linarith [measureReal_mono (μ := gaussianReal 0 1) (s₁ := C) (s₂ := Set.Icc 2 3)
      Set.Ioc_subset_Icc_self (measure_ne_top _ _),
      (gaussianReal_Icc_bounds 0 (a := 2) (b := 3) (c := gaussianPDFReal 0 1 2)
        (by norm_num)).2 fun z hz ↦ gaussianPDFReal_le_of_sq_ge 0 0 z 2 (by nlinarith [hz.1, hz.2])]
  have hq0_gt_r0 : r0 < q0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hsplit_B : q0 = (gaussianReal 0 1).real (Set.Icc 1 (3 / 2)) +
        (gaussianReal 0 1).real (Set.Icc (3 / 2) 2) := by
      have hu : Set.Icc (1 : ℝ) (3 / 2) ∪ Set.Ioc (3 / 2) 2 = B :=
        Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)
      have hd : Disjoint (Set.Icc (1 : ℝ) (3 / 2)) (Set.Ioc (3 / 2) 2) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
      have h2_eq : (gaussianReal 0 1).real (Set.Ioc (3 / 2) 2) =
          (gaussianReal 0 1).real (Set.Icc (3 / 2) 2) := by
        have hu2 : ({(3 / 2 : ℝ)} : Set ℝ) ∪ Set.Ioc (3 / 2) 2 = Set.Icc (3 / 2) 2 := by
          rw [← Set.Icc_self, Set.Icc_union_Ioc_eq_Icc le_rfl (by norm_num)]
        have hd2 : Disjoint ({(3 / 2 : ℝ)} : Set ℝ) (Set.Ioc (3 / 2) 2) :=
          Set.disjoint_singleton_left.mpr fun h ↦ h.1.ne rfl
        rw [← hu2, measureReal_union hd2 measurableSet_Ioc (measure_ne_top _ _)
          (measure_ne_top _ _)]
        simp [Measure.real_def, measure_singleton]
      dsimp [q0]; rw [← hu, measureReal_union hd measurableSet_Ioc (measure_ne_top _ _)
        (measure_ne_top _ _), h2_eq]
    have hb1 := (gaussianReal_Icc_bounds 0 (a := 1) (b := 3 / 2) (c := gaussianPDFReal 0 1 (3 / 2))
      (by norm_num)).1 fun z hz ↦ gaussianPDFReal_le_of_sq_ge 0 0 (3 / 2) z
        (by nlinarith [hz.1, hz.2])
    have hb2 := (gaussianReal_Icc_bounds 0 (a := 3 / 2) (b := 2) (c := gaussianPDFReal 0 1 2)
      (by norm_num)).1 fun z hz ↦ gaussianPDFReal_le_of_sq_ge 0 0 2 z (by nlinarith [hz.1, hz.2])
    linarith
  have hp0_lt_p1 : p0 < p1 := by linarith
  have hp0_nn : 0 ≤ p0 := measureReal_nonneg; have hp1_le1 : p1 ≤ 1 := measureReal_le_one
  have hZ_eq : expectedSurvivalProb D e0 SStar = (p0 + p1) / 2 := by
    rw [expectedSurvivalProb_def, (hint_D _).2]
    simp only [survivalProb_def, hin0, hin1, smul_eq_mul, p0, p1]; ring
  have hZ_pos : 0 < expectedSurvivalProb D e0 SStar := by rw [hZ_eq]; linarith
  have hmass : HasSurvivalMass D e0 SStar (p1 / 2) :=
    ⟨by linarith, by linarith, by rw [hZ_eq]; linarith⟩
  have hcons : HasIdentifiableObsSecondMoment D e0 SStar (Real.sqrt (2 * p1)) := by
    refine ⟨Real.sqrt_pos.mpr (by linarith), fun v ↦ ?_⟩
    rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * p1), integral_obsFeatureMeasure_real D e0 hS_m,
      (hint_D _).2, hZ_eq]
    have hv_norm : ‖v‖ ^ 2 = ⟪e0, v⟫_ℝ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      simp [e0, EuclideanSpace.inner_single_left]
    have hx1v : ⟪x1, v⟫_ℝ ^ 2 = 4 * ‖v‖ ^ 2 := by
      dsimp [x1]; rw [inner_smul_left, RCLike.conj_to_real, mul_pow, hv_norm]; ring
    simp only [survivalProb_def, hin0, hin1, inner_zero_left, zero_pow two_ne_zero, mul_zero,
      smul_eq_mul, zero_add, hx1v, p0, p1]
    rw [le_div_iff₀ (by linarith : 0 < (p0 + p1) / 2)]
    nlinarith [mul_nonneg hp1_pos.le (sq_nonneg ‖v‖)]
  refine ⟨D, hprob, e0, SStar, p1 / 2, 2, 6, 9, Real.sqrt (2 * p1), he0_ne, hS_int, hmass, hsg,
    hmom, hcons, fun heq ↦ ?_⟩
  have hval := congrArg (fun μ : Measure ℝ ↦ μ.real B) heq
  have hlhs : ((truncatedModelMeasure D e0 SStar).snd).real B = (q0 + q1) / (p0 + p1) := by
    rw [snd_truncatedModelMeasure_eq_cond_baseResponseMeasure D e0 hS_m hZ_pos,
      Measure.real_def, ProbabilityTheory.cond_apply hS_m, Set.inter_eq_self_of_subset_right hBS,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def,
      baseResponseMeasure_real_eq_expectedSurvivalProb D e0 hS_m, hZ_eq,
      baseResponseMeasure_real_eq_integral_survivalProb D e0 hB_m, (hint_D _).2]
    simp only [survivalProb_def, hin0, hin1, smul_eq_mul, q0, q1]
    field_simp [(by linarith : p0 + p1 ≠ 0)]
  have hrhs_B : (responseMarginalMeasure D e0 e0 SStar).real B =
      (p0 * q0 + p1 * q1) / (p0 + p1) := by
    rw [responseMarginalMeasure_real_eq_responseMarginalMass D e0 e0 hS_m hB_m,
      responseMarginalMass_def, integral_obsFeatureMeasure_real D e0 hS_m, (hint_D _).2, hZ_eq]
    simp only [survivalProb_def, hin0, hin1, smul_eq_mul, p0, p1, q0, q1]
    field_simp [(by linarith : p0 + p1 ≠ 0)]
  have hrhs_S : (responseMarginalMeasure D e0 e0 SStar).real SStar =
      (p0 ^ 2 + p1 ^ 2) / (p0 + p1) := by
    rw [responseMarginalMeasure_real_eq_responseMarginalMass D e0 e0 hS_m hS_m,
      responseMarginalMass_def, integral_obsFeatureMeasure_real D e0 hS_m, (hint_D _).2, hZ_eq]
    simp only [survivalProb_def, hin0, hin1, smul_eq_mul, p0, p1]
    field_simp [(by linarith : p0 + p1 ≠ 0)]
  have hrhs : ((responseMarginalMeasure D e0 e0 SStar)[|SStar]).real B =
      (p0 * q0 + p1 * q1) / (p0 ^ 2 + p1 ^ 2) := by
    have := isProbabilityMeasure_responseMarginalMeasure D e0 e0 hS_m hZ_pos
    rw [Measure.real_def, ProbabilityTheory.cond_apply hS_m, Set.inter_eq_self_of_subset_right hBS,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def, hrhs_S,
      hrhs_B]
    field_simp [(by linarith : p0 + p1 ≠ 0), (by nlinarith : p0 ^ 2 + p1 ^ 2 ≠ 0)]
  rw [hlhs, hrhs] at hval
  have hcross := (div_eq_div_iff (by linarith : p0 + p1 ≠ 0)
    (by nlinarith : p0 ^ 2 + p1 ^ 2 ≠ 0)).mp hval
  have hdiff : (q0 + q1) * (p0 ^ 2 + p1 ^ 2) - (p0 * q0 + p1 * q1) * (p0 + p1) =
      (p1 - p0) * q1 * (q0 - r0) := by rw [hp0_split, hp1_split, hr1_eq_q1]; ring
  linarith [mul_pos (mul_pos (sub_pos.mpr hp0_lt_p1) hq1_pos) (sub_pos.mpr hq0_gt_r0)]

end ResponseMarginalMeasures

/-! ### Section 2: Smoothness of Shifted Response Marginals (`lem:smoothness`, Lemma 3.4) -/

section ResponseSmoothness

variable {d : ℕ}

/-- Smoothness scale constant $s = 1 / 4 \in (0, 1]$ for `responseMarginalMeasure` in Lemma 3.4
(`lem:smoothness`). -/
def responseSmoothnessScale : ℝ := 1 / 4

theorem responseSmoothnessScale_def : responseSmoothnessScale = 1 / 4 := rfl

/-- Smoothness exponent
$q = 2 + \frac{25}{8} D_{\mathrm{dist}}^2 (\sigma \sqrt{1 + \log(1 / \alpha)} + \beta)^2$
for `responseMarginalMeasure` in Lemma 3.4 (`lem:smoothness`). -/
def responseSmoothnessExponent (D_dist σ α β : ℝ) : ℝ :=
  2 + (25 / 8) * D_dist ^ 2 * (σ * Real.sqrt (1 + Real.log (1 / α)) + β) ^ 2

theorem responseSmoothnessExponent_def (D_dist σ α β : ℝ) :
    responseSmoothnessExponent D_dist σ α β =
      2 + (25 / 8) * D_dist ^ 2 * (σ * Real.sqrt (1 + Real.log (1 / α)) + β) ^ 2 := rfl

theorem one_le_responseSmoothnessExponent (D_dist σ α β : ℝ) :
    1 ≤ responseSmoothnessExponent D_dist σ α β := by
  rw [responseSmoothnessExponent_def]
  have : 0 ≤ (25 / 8) * D_dist ^ 2 * (σ * Real.sqrt (1 + Real.log (1 / α)) + β) ^ 2 := by
    positivity
  linarith

private lemma measureReal_abs_gt_le_of_psiOrliczNorm_two_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ) {K : ℝ} (hK : 0 < K)
    (hle : psiOrliczNorm 2 X μ ≤ K) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < |X ω|} ≤ 2 * Real.exp (-((t / K) ^ 2)) := by
  have hsub : {ω | t < |X ω|} ⊆ {ω | t ≤ |X ω|} := fun _ (h : t < _) ↦ h.le
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 X μ) with h0 | hpos
  · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_two hX hmem h0.symm ht]
    positivity
  · refine (measureReal_abs_ge_le_of_memOrliczPsi zero_lt_two hX hmem hpos ht.le).trans ?_
    rw [Real.rpow_two]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
    exact pow_le_pow_left₀ (div_nonneg ht.le hK.le) (div_le_div_of_nonneg_left ht.le hpos hle) 2

private lemma integral_mul_sq_le_obs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
  set A := ∫ ω, f ω ^ 2 ∂μ; set B := ∫ ω, g ω ^ 2 ∂μ; set C := ∫ ω, f ω * g ω ∂μ
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have h2 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) μ := hf2.const_mul (t ^ 2)
    have h3 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) μ := hfg.const_mul (2 * t)
    have h23 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) μ := h2.sub h3
    have hnn : 0 ≤ ∫ ω, ((t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) + g ω ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ by change (0 : ℝ) ≤ _; nlinarith [sq_nonneg (t * f ω - g ω)]
    rwa [integral_add h23 hg2, integral_sub h2 h3, integral_const_mul, integral_const_mul] at hnn
  have hA_nn : 0 ≤ A := integral_nonneg fun ω ↦ show (0 : ℝ) ≤ f ω ^ 2 from sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_cases hC0 : C = 0
    · rw [← hA0, zero_mul, hC0]; norm_num
    · have hq := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub, show 2 * ((B + 1) / (2 * C)) * C = B + 1 by
        field_simp [hC0]] at hq
      linarith
  · have hq := hquad (C / A)
    rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A by
      field_simp [hA_pos.ne']; ring] at hq
    linarith [(div_le_iff₀ hA_pos).mp (sub_nonneg.mp hq)]

/-- **Lemma 3.4 (`lem:smoothness`, `main.tex` L685--699 & L1692--1841)**:
Under `HasSurvivalMass D wStar SStar α` and `IsSubGaussianFeature D σ`, for any parameter vector
$w \in \mathbb{R}^d$ with $\|w - w^\star\|_2 \le D_{\mathrm{dist}}$ and mean bound
$\|\mathbb{E}_{\mathcal{D}}[x]\|_2 \le \beta$, the response marginal $\mathcal{D}_y(w)$ is
$(s, q)$-smooth with respect to $\mathcal{D}_y(w^\star)$ with $s = 1 / 4$ and
$q = 2 + \frac{25}{8} D_{\mathrm{dist}}^2 (\sigma \sqrt{1 + \log(1/\alpha)} + \beta)^2$. -/
theorem isSmoothDistribution_responseMarginalMeasure
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar w : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α σ D_dist β : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) (hw : ‖w - wStar‖ ≤ D_dist)
    (hβ : ‖∫ x, x ∂D‖ ≤ β) :
    IsSmoothDistribution responseSmoothnessScale (responseSmoothnessExponent D_dist σ α β)
      (responseMarginalMeasure D wStar w SStar)
      (responseMarginalMeasure D wStar wStar SStar) := by
  have hDobs_prob :=
    isProbabilityMeasure_obsFeatureMeasure D wStar hS hmass.expectedSurvivalProb_pos
  set Dobs := obsFeatureMeasure D wStar SStar
  have hσ_nn : 0 ≤ σ := zero_le_one.trans hsg.1
  have hD_nn : 0 ≤ D_dist := (norm_nonneg _).trans hw
  have hβ_nn : 0 ≤ β := (norm_nonneg _).trans hβ
  have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hmass.1).mpr hmass.2.1)
  have hsqrt1 : 1 ≤ Real.sqrt (1 + Real.log (1 / α)) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hfac_pos : 0 < σ * Real.sqrt (1 + Real.log (1 / α)) + β := by
    have := hsg.1; nlinarith
  set K : ℝ := (5 / 4 : ℝ) * D_dist * (σ * Real.sqrt (1 + Real.log (1 / α)) + β)
  set q : ℝ := responseSmoothnessExponent D_dist σ α β
  have hq_eq : q = 2 * (K ^ 2 + 1) := by dsimp [q, responseSmoothnessExponent, K]; ring
  have hq1 : 1 ≤ q := one_le_responseSmoothnessExponent D_dist σ α β
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  refine ⟨by norm_num [responseSmoothnessScale], by norm_num [responseSmoothnessScale], hq1,
    fun T hT ↦ ?_⟩
  rw [responseMarginalMeasure_real_eq_responseMarginalMass D wStar wStar hS hT,
    responseMarginalMeasure_real_eq_responseMarginalMass D wStar w hS hT,
    responseSmoothnessScale_def, show (1 : ℝ) / (1 / 4) = 4 by norm_num]
  set m1 : ℝ := responseMarginalMass D wStar wStar SStar T
  set mw : ℝ := responseMarginalMass D wStar w SStar T
  have hm1_nn : 0 ≤ m1 := integral_nonneg fun x ↦ survivalProb_nonneg x wStar T
  have hmw_nn : 0 ≤ mw := integral_nonneg fun x ↦ survivalProb_nonneg x w T
  rcases eq_or_lt_of_le hm1_nn with hm1_0 | hm1_pos
  · rw [← hm1_0]; positivity
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · have hw_eq : w = wStar := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hw.trans hD0.symm.le)
      (norm_nonneg _)))
    subst hw_eq
    have hm1_le1 : m1 ≤ 1 := (integral_mono (integrable_survivalProb Dobs w hT)
      (integrable_const 1) fun x ↦ survivalProb_le_one x w T).trans_eq (by simp)
    have hrpow : m1 ≤ m1 ^ (1 / q) := (Real.rpow_one m1).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hm1_pos hm1_le1 (div_le_one_of_le₀ hq1 hq_pos.le))
    linarith [show 0 ≤ m1 ^ (1 / q) from Real.rpow_nonneg hm1_nn _]
  have hK_pos : 0 < K := by positivity
  set pT : Euc d → ℝ := fun x ↦ survivalProb x wStar T
  have hpT_m : Measurable pT := measurable_survivalProb wStar hT
  have hpT_int : ∀ m : ℕ, Integrable (fun x ↦ pT x ^ m) Dobs := fun m ↦
    (integrable_const (1 : ℝ)).mono' (hpT_m.pow_const m).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (survivalProb_nonneg x wStar T) m)]
        exact pow_le_one₀ (survivalProb_nonneg x wStar T) (survivalProb_le_one x wStar T))
  set m2 : ℝ := ∫ x, pT x ^ 2 ∂Dobs
  set m4 : ℝ := ∫ x, pT x ^ 4 ∂Dobs
  have hm1_sq_le : m1 ^ 2 ≤ m2 := by
    have h1 := hpT_int 1
    simp only [pow_one] at h1
    have hcs := integral_mul_sq_le_obs (hpT_int 2) (integrable_const ((1 : ℝ) ^ 2))
      (by simpa using h1 : Integrable (fun x ↦ pT x * 1) Dobs)
    simpa [responseMarginalMass_def, pT, m1, m2] using hcs
  have hm2_pos : 0 < m2 := (sq_pos_of_pos hm1_pos).trans_le hm1_sq_le
  have hm2_le1 : m2 ≤ 1 := (integral_mono (hpT_int 2) (integrable_const 1) fun x ↦
    pow_le_one₀ (survivalProb_nonneg x wStar T) (survivalProb_le_one x wStar T)).trans_eq (by simp)
  have hm4_le_m2 : m4 ≤ m2 := integral_mono (hpT_int 4) (hpT_int 2) fun x ↦ by
    dsimp only
    calc pT x ^ 4 = pT x ^ 2 * pT x ^ 2 := by ring
      _ ≤ pT x ^ 2 * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (survivalProb_nonneg x wStar T) (survivalProb_le_one x wStar T))
          (sq_nonneg _)
      _ = pT x ^ 2 := mul_one _
  have h8m2 : 8 ≤ 8 / m2 := (le_div_iff₀ hm2_pos).mpr (by linarith)
  have hlog8_pos : 0 < Real.log (8 / m2) := Real.log_pos (by linarith)
  set t : ℝ := K * Real.sqrt (Real.log (8 / m2))
  have ht_pos : 0 < t := mul_pos hK_pos (Real.sqrt_pos.mpr hlog8_pos)
  set Z : Euc d → ℝ := fun x ↦ ⟪w - wStar, x⟫_ℝ
  have hZ_m : Measurable Z := (innerSL ℝ (w - wStar)).continuous.measurable
  obtain ⟨hZ_mem, hZ_norm⟩ := psiOrliczNorm_two_obsFeatureMeasure_le_clean hS hmass hsg (w - wStar)
  have hZ_le_K : psiOrliczNorm 2 Z Dobs ≤ K := hZ_norm.trans (by
    dsimp only [K]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num))
      (add_le_add le_rfl hβ) (by positivity) (by positivity))
  have htail : Dobs.real {x | t < |Z x|} ≤ m2 / 4 := by
    refine (measureReal_abs_gt_le_of_psiOrliczNorm_two_le hZ_m.aestronglyMeasurable hZ_mem hK_pos
      hZ_le_K ht_pos).trans_eq ?_
    rw [show t / K = Real.sqrt (Real.log (8 / m2)) by dsimp [t]; field_simp [hK_pos.ne'],
      Real.sq_sqrt hlog8_pos.le, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    ring
  let A_gt : Set (Euc d) := {x | t < |Z x|}
  let A_le : Set (Euc d) := {x | |Z x| ≤ t}
  have hA_gt_m : MeasurableSet A_gt :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hZ_m)
  have hA_le_m : MeasurableSet A_le :=
    measurableSet_le (continuous_abs.measurable.comp hZ_m) measurable_const
  have hcs_gt : ∫ x, A_gt.indicator (fun x ↦ pT x ^ 2) x ∂Dobs ≤ m2 / 2 := by
    have hf2 : Integrable (fun x ↦ (pT x ^ 2) ^ 2) Dobs :=
      (hpT_int 4).congr (ae_of_all _ fun x ↦ by dsimp only; ring)
    have hg2 : Integrable (fun x ↦ (A_gt.indicator (1 : Euc d → ℝ) x) ^ 2) Dobs :=
      ((integrable_const (1 : ℝ)).indicator hA_gt_m).congr (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ A_gt <;> simp [hx])
    have hfg : Integrable (fun x ↦ pT x ^ 2 * A_gt.indicator (1 : Euc d → ℝ) x) Dobs :=
      ((hpT_int 2).indicator hA_gt_m).congr (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ A_gt <;> simp [hx])
    have hsq := integral_mul_sq_le_obs hf2 hg2 hfg
    have heq_l : ∫ x, pT x ^ 2 * A_gt.indicator (1 : Euc d → ℝ) x ∂Dobs =
        ∫ x, A_gt.indicator (fun x ↦ pT x ^ 2) x ∂Dobs :=
      integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A_gt <;> simp [hx])
    have heq_f : ∫ x, (pT x ^ 2) ^ 2 ∂Dobs = m4 :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    have heq_g : ∫ x, (A_gt.indicator (1 : Euc d → ℝ) x) ^ 2 ∂Dobs = Dobs.real A_gt := by
      rw [integral_congr_ae (ae_of_all _ fun x ↦ show (A_gt.indicator (1 : Euc d → ℝ) x) ^ 2 =
        A_gt.indicator (1 : Euc d → ℝ) x by by_cases hx : x ∈ A_gt <;> simp [hx]),
        integral_indicator_one hA_gt_m]
    rw [heq_l, heq_f, heq_g] at hsq
    have hprod_le : m4 * Dobs.real A_gt ≤ (m2 / 2) ^ 2 :=
      (mul_le_mul hm4_le_m2 htail measureReal_nonneg hm2_pos.le).trans_eq (by ring)
    exact (sq_le_sq₀ (integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
      (by positivity)).mp (hsq.trans hprod_le)
  have h_le_ge : m2 / 2 ≤ ∫ x, A_le.indicator (fun x ↦ pT x ^ 2) x ∂Dobs := by
    have hsum : (fun x ↦ pT x ^ 2) = fun x ↦
        A_le.indicator (fun x ↦ pT x ^ 2) x + A_gt.indicator (fun x ↦ pT x ^ 2) x := by
      ext x; dsimp only [A_le, A_gt]
      rcases le_or_gt |Z x| t with h | h
      · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (not_lt.mpr h), add_zero]
      · rw [Set.indicator_of_notMem (not_le.mpr h), Set.indicator_of_mem h, zero_add]
    have hadd := integral_add ((hpT_int 2).indicator hA_le_m) ((hpT_int 2).indicator hA_gt_m)
    rw [← hsum] at hadd
    change m2 = _ + _ at hadd
    linarith
  have hmw_ge1 : Real.exp (-t ^ 2) * (m2 / 2) ≤ mw := by
    calc Real.exp (-t ^ 2) * (m2 / 2)
        ≤ Real.exp (-t ^ 2) * ∫ x, A_le.indicator (fun x ↦ pT x ^ 2) x ∂Dobs :=
          mul_le_mul_of_nonneg_left h_le_ge (Real.exp_nonneg _)
      _ = ∫ x, Real.exp (-t ^ 2) * A_le.indicator (fun x ↦ pT x ^ 2) x ∂Dobs :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ x, survivalProb x w T ∂Dobs := by
          refine integral_mono (((hpT_int 2).indicator hA_le_m).const_mul _)
            (integrable_survivalProb Dobs w hT) fun x ↦ ?_
          dsimp only
          by_cases hx : x ∈ A_le
          · rw [Set.indicator_of_mem hx, mul_comm]
            have hsq_le : Z x ^ 2 ≤ t ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsq_le))
              (sq_nonneg _)).trans (survivalProb_ge_sq_mul_exp_w_sharp x w wStar hT)
          · rw [Set.indicator_of_notMem hx, mul_zero]
            exact survivalProb_nonneg x w T
  have hexp_t2 : Real.exp (-t ^ 2) = (m2 / 8) ^ (K ^ 2) := by
    have ht2 : -t ^ 2 = Real.log (m2 / 8) * K ^ 2 := by
      dsimp [t]
      rw [mul_pow, Real.sq_sqrt hlog8_pos.le,
        show -(K ^ 2 * Real.log (8 / m2)) = (-Real.log (8 / m2)) * K ^ 2 by ring,
        ← Real.log_inv, inv_div]
    rw [ht2, ← Real.rpow_def_of_pos (by positivity : 0 < m2 / 8)]
  have hmw_ge : (m2 / 16) ^ (K ^ 2 + 1) ≤ mw := by
    rw [Real.rpow_add_one (by positivity : (m2 / 16 : ℝ) ≠ 0)]
    have h1 : (m2 / 16) ^ (K ^ 2) ≤ (m2 / 8) ^ (K ^ 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (sq_nonneg K)
    have h2 : m2 / 16 ≤ m2 / 2 := by linarith
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (hexp_t2 ▸ hmw_ge1)
  have hrpow_mw : Real.sqrt m2 / 4 ≤ mw ^ (1 / q) := by
    have h1 := Real.rpow_le_rpow (by positivity) hmw_ge (one_div_nonneg.mpr hq_pos.le)
    have hexp_simpl : ((m2 / 16) ^ (K ^ 2 + 1)) ^ (1 / q) = Real.sqrt m2 / 4 := by
      rw [← Real.rpow_mul (by positivity), hq_eq,
        show (K ^ 2 + 1) * (1 / (2 * (K ^ 2 + 1))) = (1 / 2 : ℝ) by
          have : K ^ 2 + 1 ≠ 0 := by positivity
          field_simp,
        ← Real.sqrt_eq_rpow, Real.sqrt_div hm2_pos.le,
        show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rwa [hexp_simpl] at h1
  have hm1_sqrt : m1 ≤ Real.sqrt m2 :=
    (Real.sqrt_sq hm1_pos.le).symm.trans_le (Real.sqrt_le_sqrt hm1_sq_le)
  linarith

end ResponseSmoothness

end Papers.arxiv_2602_12534

end
