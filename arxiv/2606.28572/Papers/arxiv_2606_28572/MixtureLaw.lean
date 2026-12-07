module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rodrigo Mendoza-Smith, "Geometric Measurements of the Axiom of Choice in Neural Proof
Embeddings", arXiv:2606.28572 (v1), https://arxiv.org/abs/2606.28572v1. Original paper copyright
(c) 2026 Rodrigo Mendoza-Smith, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Statistics.Classification.RocAuc
public import PaperLib.Probability.Kernel.Mixture

/-!
# Depth Mixture Law and Implied Mixing-Weight Calibration

Formalizes Equation (1) (`eq:mixture`), Proposition 2.1 (`prop:mixture`), and the implied
mixture-weight estimators and cross-metric affine predictions of Appendix F (`sec:lambda-fit`)
from Rodrigo Mendoza-Smith, *Geometric Measurements of the Axiom of Choice in Neural Proof
Embeddings* (`arXiv:2606.28572v1`).

Specifically:

1. **Two-population depth mixture (`depthMixture`)**: `Q_d = (1 - \lambda_d) P + \lambda_d R`,
   defined via `ProbabilityTheory.binaryMixtureMeasure (1 - \lambda_d) P R` on an arbitrary
   measurable space `X`, proved to be a probability measure for `\lambda_d \in [0, 1]` and
   monotonicity-ordered in `\lambda_d`.
2. **Proposition (`prop:mixture`)**: exact expectation identity
   `\mathbb{E}_{x \sim Q_d}[g(x)] = (1 - \lambda_d) \mathbb{E}_P[g] + \lambda_d \mathbb{E}_R[g]`
   and its three affine corollaries:
   - expected reconstruction loss (`integral_reconLoss_depthMixture`);
   - density-superlevel containment `Q_d.real S` and outside-`S` rate `Q_d.real Sᶜ`
     (`superlevelContainment_depthMixture`, `outsideRate_depthMixture`);
   - distributional ROC-AUC of any measurable score `s : X → ℝ` against `P` under the half-credit
     tie kernel `ProbabilityTheory.rocIndicator` (`distributionalAuc_depthMixture`), derived via
     Fubini/Tonelli from the self-AUC identity `1 / 2` (`ProbabilityTheory.distributionalAuc_self`).
3. **Implied weights and cross-metric predictions (`sec:lambda-fit`)**: endpoint rescalings
   `\hat{\lambda}^{\mathrm{AUC}}`, `\hat{\lambda}^{\mathrm{loss}}`, and
   `\hat{\lambda}^{S_{90}}` (`impliedLambdaAuc`, `impliedLambdaLoss`, `impliedLambdaContainment`,
   unified via `affineRescale`), exact recovery `\hat{\lambda} = \lambda_d` when the anchor
   `\lambda_2 = 1` (and general ratio identity `\hat{\lambda} = \lambda_d / \lambda_2`),
   and exact zero-error cross-metric predictions (`predictLossFromAuc`,
   `predictContainmentFromAuc`).
4. **Joint concrete witness**: explicit probability measures on `ℝ` with non-overlapping and
   overlapping scores, verifying all three parts of `prop:mixture` and exact `\lambda`-recovery
   simultaneously.

## Main declarations

- `Papers.arxiv_2606_28572.depthMixture`,
  `Papers.arxiv_2606_28572.isProbabilityMeasure_depthMixture`
- `Papers.arxiv_2606_28572.integral_depthMixture`,
  `Papers.arxiv_2606_28572.integral_depthMixture_affine`,
  `Papers.arxiv_2606_28572.integral_reconLoss_depthMixture`,
  `Papers.arxiv_2606_28572.superlevelContainment_depthMixture`,
  `Papers.arxiv_2606_28572.outsideRate_depthMixture`,
  `Papers.arxiv_2606_28572.distributionalAuc_depthMixture`,
  `Papers.arxiv_2606_28572.mixture_law_depth_stratified_measurements`
- `Papers.arxiv_2606_28572.affineRescale`, `Papers.arxiv_2606_28572.impliedLambdaAuc`,
  `Papers.arxiv_2606_28572.impliedLambdaLoss`,
  `Papers.arxiv_2606_28572.impliedLambdaContainment`,
  `Papers.arxiv_2606_28572.impliedLambdaAuc_eq_div`,
  `Papers.arxiv_2606_28572.impliedLambdaLoss_eq_div`,
  `Papers.arxiv_2606_28572.impliedLambdaContainment_eq_div`,
  `Papers.arxiv_2606_28572.predictLossFromAuc`,
  `Papers.arxiv_2606_28572.predictContainmentFromAuc`,
  `Papers.arxiv_2606_28572.predictLossFromAuc_eq`,
  `Papers.arxiv_2606_28572.predictContainmentFromAuc_eq`
- `Papers.arxiv_2606_28572.exists_nontrivial_depthMixture_witness`

## Source correspondence

- Introduction (Eq. 1): `depthMixture`, `isProbabilityMeasure_depthMixture`,
  `depthMixture_zero`, `depthMixture_one`, `depthMixture_real`.
- Section 2 (`prop:mixture`): `integral_depthMixture`, `integral_depthMixture_affine`,
  `integral_reconLoss_depthMixture`, `superlevelContainment_depthMixture`,
  `outsideRate_depthMixture`, `distributionalAuc_depthMixture`,
  `mixture_law_depth_stratified_measurements`, `integral_depthMixture_mono`.
- Appendix F: `affineRescale`, `impliedLambdaAuc`,
  `impliedLambdaLoss`, `impliedLambdaContainment`, `impliedLambdaAuc_eq_div`,
  `impliedLambdaLoss_eq_div`, `impliedLambdaContainment_eq_div`, `predictLossFromAuc`,
  `predictContainmentFromAuc`, `predictLossFromAuc_eq`, `predictContainmentFromAuc_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2606_28572

/-! ### Two-Population Depth Mixture Measure (`eq:mixture`) -/

section DepthMixture

variable {X : Type*} [MeasurableSpace X]

/-- Two-population mixture model `Q_d = (1 - \lambda) P + \lambda R` interpolating between the
constructive proof distribution `P` and the directly-classical frontier `R`, built via
`ProbabilityTheory.binaryMixtureMeasure`. -/
noncomputable def depthMixture (lambda : ℝ) (P R : Measure X) : Measure X :=
  binaryMixtureMeasure (1 - lambda) P R

/-- Unfolding lemma for `depthMixture`. -/
lemma depthMixture_def (lambda : ℝ) (P R : Measure X) :
    depthMixture lambda P R = binaryMixtureMeasure (1 - lambda) P R := by rfl

/-- Evaluation of `depthMixture` on a measurable or arbitrary set `s : Set X` when
`lambda ∈ [0, 1]`. -/
@[simp, grind =]
theorem depthMixture_apply {lambda : ℝ} (_h0 : 0 ≤ lambda) (_h1 : lambda ≤ 1)
    (P R : Measure X) (s : Set X) :
    depthMixture lambda P R s =
      ENNReal.ofReal (1 - lambda) * P s + ENNReal.ofReal lambda * R s := by
  rw [depthMixture_def, binaryMixtureMeasure_apply, sub_sub_cancel]

/-- At `\lambda = 0`, `depthMixture 0 P R = P`. -/
@[simp]
theorem depthMixture_zero (P R : Measure X) : depthMixture 0 P R = P := by
  ext s _
  rw [depthMixture_apply le_rfl zero_le_one]
  simp

/-- At `\lambda = 1`, `depthMixture 1 P R = R`. -/
@[simp]
theorem depthMixture_one (P R : Measure X) : depthMixture 1 P R = R := by
  ext s _
  rw [depthMixture_apply zero_le_one le_rfl]
  simp

/-- For any `\lambda ∈ [0, 1]` and probability measures `P, R`, `depthMixture \lambda P R` is a
probability measure. -/
theorem isProbabilityMeasure_depthMixture {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    (P R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    IsProbabilityMeasure (depthMixture lambda P R) where
  measure_univ := by
    rw [depthMixture_apply h0 h1, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]

/-- Real measure identity
`(depthMixture \lambda P R).real s = (1 - \lambda) P.real s + \lambda R.real s` for probability
(or finite) measures `P, R` and `\lambda ∈ [0, 1]`. -/
theorem depthMixture_real {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    (P R : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure R] (s : Set X) :
    (depthMixture lambda P R).real s = (1 - lambda) * P.real s + lambda * R.real s := by
  rw [measureReal_def, depthMixture_apply h0 h1,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R s)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h1),
    ENNReal.toReal_ofReal h0, measureReal_def, measureReal_def]

end DepthMixture

/-! ### Mixture Law Proposition (`prop:mixture`) -/

section PropositionMixture

variable {X : Type*} [MeasurableSpace X]

/-- Integrability of a real observable `g` under `depthMixture \lambda P R` follows from
integrability under `P` and `R`. -/
theorem integrable_depthMixture {lambda : ℝ} {P R : Measure X} {g : X → ℝ}
    (hgP : Integrable g P) (hgR : Integrable g R) :
    Integrable g (depthMixture lambda P R) := by
  rw [depthMixture_def, binaryMixtureMeasure_def]
  exact (hgP.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hgR.smul_measure ENNReal.ofReal_ne_top)

/-- **Expectation linearity under the depth mixture (`prop:mixture`, first claim)**: for any
`\lambda ∈ [0, 1]` and observable `g` integrable under both `P` and `R`,
`\mathbb{E}_{Q_d}[g] = (1 - \lambda) \mathbb{E}_P[g] + \lambda \mathbb{E}_R[g]`. -/
theorem integral_depthMixture {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} {g : X → ℝ} (hgP : Integrable g P) (hgR : Integrable g R) :
    ∫ x, g x ∂(depthMixture lambda P R) =
      (1 - lambda) * ∫ x, g x ∂P + lambda * ∫ x, g x ∂R := by
  have h1lam : 0 ≤ 1 - lambda := sub_nonneg.mpr h1
  rw [depthMixture_def, binaryMixtureMeasure_def, integral_add_measure
    (hgP.smul_measure ENNReal.ofReal_ne_top) (hgR.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, sub_sub_cancel,
    ENNReal.toReal_ofReal h1lam, ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

/-- Affine form of `integral_depthMixture`:
`\mathbb{E}_{Q_d}[g] = \mathbb{E}_P[g] + \lambda (\mathbb{E}_R[g] - \mathbb{E}_P[g])`. -/
theorem integral_depthMixture_affine {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} {g : X → ℝ} (hgP : Integrable g P) (hgR : Integrable g R) :
    ∫ x, g x ∂(depthMixture lambda P R) =
      (∫ x, g x ∂P) + lambda * ((∫ x, g x ∂R) - ∫ x, g x ∂P) := by
  rw [integral_depthMixture h0 h1 hgP hgR]
  ring

/-- Excess expectation `\mathbb{E}_{Q_d}[g] - \mathbb{E}_P[g] = \lambda (\mathbb{E}_R[g] -
\mathbb{E}_P[g])`. -/
theorem excess_integral_depthMixture {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} {g : X → ℝ} (hgP : Integrable g P) (hgR : Integrable g R) :
    (∫ x, g x ∂(depthMixture lambda P R)) - ∫ x, g x ∂P =
      lambda * ((∫ x, g x ∂R) - ∫ x, g x ∂P) := by
  rw [integral_depthMixture_affine h0 h1 hgP hgR, add_sub_cancel_left]

/-- Along a decreasing sequence of depth weights `lambda₂ ≤ lambda₁`, the expected measurement
moves monotonically between `\mathbb{E}_P[g]` and `\mathbb{E}_R[g]` whenever
`\mathbb{E}_P[g] ≤ \mathbb{E}_R[g]`. -/
theorem integral_depthMixture_mono {lambda₁ lambda₂ : ℝ} (h0₁ : 0 ≤ lambda₁) (h1₁ : lambda₁ ≤ 1)
    (h0₂ : 0 ≤ lambda₂) (h1₂ : lambda₂ ≤ 1) (hle : lambda₂ ≤ lambda₁)
    {P R : Measure X} {g : X → ℝ} (hgP : Integrable g P) (hgR : Integrable g R)
    (hPR : ∫ x, g x ∂P ≤ ∫ x, g x ∂R) :
    ∫ x, g x ∂(depthMixture lambda₂ P R) ≤ ∫ x, g x ∂(depthMixture lambda₁ P R) := by
  rw [integral_depthMixture_affine h0₁ h1₁ hgP hgR,
    integral_depthMixture_affine h0₂ h1₂ hgP hgR]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hPR)) _

/-- **Corollary 1 (`prop:mixture` for reconstruction loss)**: expected reconstruction loss under
`Q_d = depthMixture \lambda P R` is affine in `\lambda`. -/
theorem integral_reconLoss_depthMixture {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} {loss : X → ℝ} (hP : Integrable loss P) (hR : Integrable loss R) :
    ∫ x, loss x ∂(depthMixture lambda P R) =
      (∫ x, loss x ∂P) + lambda * ((∫ x, loss x ∂R) - ∫ x, loss x ∂P) :=
  integral_depthMixture_affine h0 h1 hP hR

/-- **Corollary 2a (`prop:mixture` for superlevel containment)**: for any measurable set `S`, the
in-`S` probability `(depthMixture \lambda P R).real S` is affine in `\lambda`, derived directly from
the indicator expectation formula `integral_depthMixture`. -/
theorem superlevelContainment_depthMixture {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure R] {S : Set X} (hS : MeasurableSet S) :
    (depthMixture lambda P R).real S =
      P.real S + lambda * (R.real S - P.real S) := by
  have hP : Integrable (S.indicator fun _ ↦ (1 : ℝ)) P := (integrable_const 1).indicator hS
  have hR : Integrable (S.indicator fun _ ↦ (1 : ℝ)) R := (integrable_const 1).indicator hS
  have h := integral_depthMixture_affine h0 h1 hP hR
  simp only [integral_indicator_const _ hS, smul_eq_mul, mul_one] at h
  exact h

/-- **Corollary 2b (`prop:mixture` for outside-superlevel rate)**: for any measurable set `S`,
`(depthMixture \lambda P R).real Sᶜ` is affine in `\lambda`. -/
theorem outsideRate_depthMixture {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {S : Set X} (hS : MeasurableSet S) :
    (depthMixture lambda P R).real Sᶜ =
      (1 - P.real S) + lambda * ((1 - R.real S) - (1 - P.real S)) := by
  have : IsProbabilityMeasure (depthMixture lambda P R) :=
    isProbabilityMeasure_depthMixture h0 h1 P R
  rw [measureReal_compl hS, measureReal_def, measure_univ, ENNReal.toReal_one,
    superlevelContainment_depthMixture h0 h1 (P := P) (R := R) hS]
  ring

private lemma integrable_rocRank (s : X → ℝ) (hs : Measurable s)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable (fun y : X ↦ ∫ x : X, rocIndicator (s y) (s x) ∂P) Q := by
  have hm_prod : Measurable (fun p : X × X ↦ rocIndicator (s p.1) (s p.2)) :=
    measurable_rocIndicator.comp (hs.prodMap hs)
  have hint_prod : Integrable (fun p : X × X ↦ rocIndicator (s p.1) (s p.2)) (Q.prod P) := by
    refine Integrable.of_bound hm_prod.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (rocIndicator_nonneg _ _)]
    exact rocIndicator_le_one _ _
  exact hint_prod.integral_prod_left

private lemma distributionalAuc_map_eq_integral_rank (s : X → ℝ) (hs : Measurable s)
    (Q P : Measure X) [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    distributionalAuc (Q.map s) (P.map s) =
      ∫ y : X, (∫ x : X, rocIndicator (s y) (s x) ∂P) ∂Q := by
  have hm_prod : Measurable (fun p : X × X ↦ rocIndicator (s p.1) (s p.2)) :=
    measurable_rocIndicator.comp (hs.prodMap hs)
  have hint_prod : Integrable (fun p : X × X ↦ rocIndicator (s p.1) (s p.2)) (Q.prod P) := by
    refine Integrable.of_bound hm_prod.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (rocIndicator_nonneg _ _)]
    exact rocIndicator_le_one _ _
  rw [distributionalAuc_def, Measure.map_prod_map Q P hs hs,
    integral_map (hs.prodMap hs).aemeasurable measurable_rocIndicator.aestronglyMeasurable,
    ← integral_prod _ hint_prod]
  rfl

/-- **Corollary 3 (`prop:mixture` for distributional ROC-AUC)**: for any measurable score
`s : X → ℝ`, let `g(y) = \int \mathrm{rocIndicator}(s(y), s(x))\,dP(x)` be the probability (with
half-credit for ties) that `y` outranks an independent constructive draw `x ~ P`. Then under
`Q_d = depthMixture \lambda P R`:
1. `distributionalAuc (Q_d.map s) (P.map s) = \mathbb{E}_{Q_d}[g]`;
2. `distributionalAuc (Q_d.map s) (P.map s) = (1 - \lambda)/2 + \lambda ·
   distributionalAuc (R.map s) (P.map s) = 1/2 + \lambda · (distributionalAuc (R.map s) (P.map s)
   - 1/2)`. -/
theorem distributionalAuc_depthMixture {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {s : X → ℝ} (hs : Measurable s) :
    distributionalAuc ((depthMixture lambda P R).map s) (P.map s) =
      1 / 2 + lambda * (distributionalAuc (R.map s) (P.map s) - 1 / 2) := by
  have : IsProbabilityMeasure (depthMixture lambda P R) :=
    isProbabilityMeasure_depthMixture h0 h1 P R
  have : IsProbabilityMeasure (P.map s) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let g : X → ℝ := fun y ↦ ∫ x : X, rocIndicator (s y) (s x) ∂P
  have hgP : Integrable g P := integrable_rocRank s hs P P
  have hgR : Integrable g R := integrable_rocRank s hs P R
  have hQ_eq : distributionalAuc ((depthMixture lambda P R).map s) (P.map s) =
      ∫ y : X, g y ∂(depthMixture lambda P R) :=
    distributionalAuc_map_eq_integral_rank s hs (depthMixture lambda P R) P
  have hP_eq : ∫ y : X, g y ∂P = 1 / 2 := by
    rw [← distributionalAuc_map_eq_integral_rank s hs P P, distributionalAuc_self]
  have hR_eq : ∫ y : X, g y ∂R = distributionalAuc (R.map s) (P.map s) :=
    (distributionalAuc_map_eq_integral_rank s hs R P).symm
  rw [hQ_eq, integral_depthMixture_affine h0 h1 hgP hgR, hP_eq, hR_eq]

/-- Bundled **Proposition (`prop:mixture`)** uniting the general expectation law and its three
depth-stratified measurement corollaries (reconstruction loss, density-superlevel containment, and
AUC under the half-credit tie kernel) for a single scalar mixing weight `\lambda_d \in [0, 1]`. -/
theorem mixture_law_depth_stratified_measurements {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {loss : X → ℝ} (hlossP : Integrable loss P) (hlossR : Integrable loss R)
    {S : Set X} (hS : MeasurableSet S) {score : X → ℝ} (hscore : Measurable score) :
    (∀ g : X → ℝ, Integrable g P → Integrable g R →
      ∫ x, g x ∂(depthMixture lambda P R) = (1 - lambda) * ∫ x, g x ∂P + lambda * ∫ x, g x ∂R) ∧
    (∫ x, loss x ∂(depthMixture lambda P R) =
      (∫ x, loss x ∂P) + lambda * ((∫ x, loss x ∂R) - ∫ x, loss x ∂P)) ∧
    ((depthMixture lambda P R).real S = P.real S + lambda * (R.real S - P.real S)) ∧
    (distributionalAuc ((depthMixture lambda P R).map score) (P.map score) =
      1 / 2 + lambda * (distributionalAuc (R.map score) (P.map score) - 1 / 2)) :=
  ⟨fun _ hP hR ↦ integral_depthMixture h0 h1 hP hR,
   integral_reconLoss_depthMixture h0 h1 hlossP hlossR,
   superlevelContainment_depthMixture h0 h1 hS,
   distributionalAuc_depthMixture h0 h1 hscore⟩

end PropositionMixture

/-! ### Implied Mixture Weights and Cross-Metric Predictions (`sec:lambda-fit`) -/

section LambdaCalibration

/-- Endpoint-calibrated boundary-strength rescaling `(m - m₀) / (m₁ - m₀)` mapping the
constructive baseline `m₀` to `0` and the shallow classical endpoint `m₁` to `1`. -/
noncomputable def affineRescale (m₀ m₁ m : ℝ) : ℝ :=
  (m - m₀) / (m₁ - m₀)

/-- Unfolding lemma for `affineRescale`. -/
lemma affineRescale_def (m₀ m₁ m : ℝ) : affineRescale m₀ m₁ m = (m - m₀) / (m₁ - m₀) := by rfl

@[simp]
lemma affineRescale_left (m₀ m₁ : ℝ) : affineRescale m₀ m₁ m₀ = 0 := by
  simp [affineRescale_def]

@[simp]
lemma affineRescale_right {m₀ m₁ : ℝ} (hne : m₁ ≠ m₀) : affineRescale m₀ m₁ m₁ = 1 := by
  rw [affineRescale_def, div_self (sub_ne_zero.mpr hne)]

/-- Implied mixture weight estimated from depth-`d` AUC (`\hat{\lambda}^{\mathrm{AUC}}_d =
(\mathrm{AUC}_d - 0.5) / (\mathrm{AUC}_2 - 0.5)`). -/
noncomputable def impliedLambdaAuc (auc₂ aucD : ℝ) : ℝ :=
  affineRescale (1 / 2) auc₂ aucD

/-- Unfolding lemma for `impliedLambdaAuc`. -/
lemma impliedLambdaAuc_def (auc₂ aucD : ℝ) :
    impliedLambdaAuc auc₂ aucD = (aucD - 1 / 2) / (auc₂ - 1 / 2) := by rfl

/-- Implied mixture weight estimated from depth-`d` reconstruction loss
(`\hat{\lambda}^{\mathrm{loss}}_d = (\ell_d - \ell_{\mathrm{con}}) / (\ell_{\le 2} -
\ell_{\mathrm{con}})`). -/
noncomputable def impliedLambdaLoss (ellCon ell₂ ellD : ℝ) : ℝ :=
  affineRescale ellCon ell₂ ellD

/-- Unfolding lemma for `impliedLambdaLoss`. -/
lemma impliedLambdaLoss_def (ellCon ell₂ ellD : ℝ) :
    impliedLambdaLoss ellCon ell₂ ellD = (ellD - ellCon) / (ell₂ - ellCon) := by rfl

/-- Implied mixture weight estimated from depth-`d` `S_{90}` containment (`\hat{\lambda}^{S_{90}}_d
= (0.90 - c_d) / (0.90 - c_2)`). -/
noncomputable def impliedLambdaContainment (cCon c₂ cD : ℝ) : ℝ :=
  affineRescale cCon c₂ cD

/-- Unfolding lemma for `impliedLambdaContainment`. -/
lemma impliedLambdaContainment_def (cCon c₂ cD : ℝ) :
    impliedLambdaContainment cCon c₂ cD = (cD - cCon) / (c₂ - cCon) := by rfl

/-- Algebraic invariance for `0.90 - c_d` form: `impliedLambdaContainment q c₂ c_d` equals
`(q - c_d) / (q - c₂)`. -/
theorem impliedLambdaContainment_eq_sub (q c₂ cD : ℝ) :
    impliedLambdaContainment q c₂ cD = (q - cD) / (q - c₂) := by
  rw [impliedLambdaContainment_def]
  have h1 : cD - q = -(q - cD) := by ring
  have h2 : c₂ - q = -(q - c₂) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- General ratio recovery for any affine observable `m(λ) = m₀ + λ (m_R - m₀)`: whenever the
anchor `λ₂` and frontier separation `m_R - m₀` are nonzero, `affineRescale m₀ (m λ₂) (m λ_d)`
equals the exact ratio `λ_d / λ₂` (and hence equals `λ_d` when the anchor `λ₂ = 1`). -/
theorem affineRescale_mixture_eq_div {m₀ mR lam₂ lamD : ℝ} (hm : mR ≠ m₀) (hl : lam₂ ≠ 0) :
    affineRescale m₀ (m₀ + lam₂ * (mR - m₀)) (m₀ + lamD * (mR - m₀)) = lamD / lam₂ := by
  rw [affineRescale_def]
  have hdiff : mR - m₀ ≠ 0 := sub_ne_zero.mpr hm
  have heq : (m₀ + lamD * (mR - m₀) - m₀) / (m₀ + lam₂ * (mR - m₀) - m₀) =
      (lamD * (mR - m₀)) / (lam₂ * (mR - m₀)) := by ring_nf
  have : lam₂ ≠ 0 := hl
  rw [heq, mul_div_mul_right _ _ hdiff]

/-- Under `depthMixture`, `impliedLambdaAuc` recovers `\lambda_d / \lambda_2` (and exactly
`\lambda_d` when `\lambda_2 = 1`) provided `distributionalAuc (R.map s) (P.map s) ≠ 1 / 2` and
`\lambda_2 ≠ 0`. -/
theorem impliedLambdaAuc_eq_div {X : Type*} [MeasurableSpace X]
    {lam₂ lamD : ℝ} (h0₂ : 0 ≤ lam₂) (h1₂ : lam₂ ≤ 1) (h0D : 0 ≤ lamD) (h1D : lamD ≤ 1)
    (hl₂ : lam₂ ≠ 0) {P R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {s : X → ℝ} (hs : Measurable s)
    (haucR : distributionalAuc (R.map s) (P.map s) ≠ 1 / 2) :
    impliedLambdaAuc
      (distributionalAuc ((depthMixture lam₂ P R).map s) (P.map s))
      (distributionalAuc ((depthMixture lamD P R).map s) (P.map s)) = lamD / lam₂ := by
  rw [impliedLambdaAuc, distributionalAuc_depthMixture h0₂ h1₂ hs,
    distributionalAuc_depthMixture h0D h1D hs]
  exact affineRescale_mixture_eq_div haucR hl₂

/-- Under `depthMixture`, `impliedLambdaLoss` recovers `\lambda_d / \lambda_2` whenever `R` has a
distinct mean reconstruction loss from `P` and `\lambda_2 ≠ 0`. -/
theorem impliedLambdaLoss_eq_div {X : Type*} [MeasurableSpace X]
    {lam₂ lamD : ℝ} (h0₂ : 0 ≤ lam₂) (h1₂ : lam₂ ≤ 1) (h0D : 0 ≤ lamD) (h1D : lamD ≤ 1)
    (hl₂ : lam₂ ≠ 0) {P R : Measure X} {loss : X → ℝ}
    (hP : Integrable loss P) (hR : Integrable loss R)
    (hdiff : ∫ x, loss x ∂R ≠ ∫ x, loss x ∂P) :
    impliedLambdaLoss (∫ x, loss x ∂P)
      (∫ x, loss x ∂(depthMixture lam₂ P R))
      (∫ x, loss x ∂(depthMixture lamD P R)) = lamD / lam₂ := by
  rw [impliedLambdaLoss, integral_reconLoss_depthMixture h0₂ h1₂ hP hR,
    integral_reconLoss_depthMixture h0D h1D hP hR]
  exact affineRescale_mixture_eq_div hdiff hl₂

/-- Under `depthMixture`, `impliedLambdaContainment` recovers `\lambda_d / \lambda_2` whenever `R`
and `P` differ in superlevel containment `S` and `\lambda_2 ≠ 0`. -/
theorem impliedLambdaContainment_eq_div {X : Type*} [MeasurableSpace X]
    {lam₂ lamD : ℝ} (h0₂ : 0 ≤ lam₂) (h1₂ : lam₂ ≤ 1) (h0D : 0 ≤ lamD) (h1D : lamD ≤ 1)
    (hl₂ : lam₂ ≠ 0) {P R : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure R]
    {S : Set X} (hS : MeasurableSet S) (hdiff : R.real S ≠ P.real S) :
    impliedLambdaContainment (P.real S)
      ((depthMixture lam₂ P R).real S)
      ((depthMixture lamD P R).real S) = lamD / lam₂ := by
  rw [impliedLambdaContainment, superlevelContainment_depthMixture h0₂ h1₂ hS,
    superlevelContainment_depthMixture h0D h1D hS]
  exact affineRescale_mixture_eq_div hdiff hl₂

/-- Cross-metric prediction of mean reconstruction loss at depth `d` from the AUC-implied weight
`\hat{\lambda}^{\mathrm{AUC}}_d`:
`\hat{\ell}_d = (1 - \hat{\lambda}^{\mathrm{AUC}}_d)\ell_{\mathrm{con}} +
\hat{\lambda}^{\mathrm{AUC}}_d \ell_{\le 2}`. -/
def predictLossFromAuc (lamAuc ellCon ell₂ : ℝ) : ℝ :=
  (1 - lamAuc) * ellCon + lamAuc * ell₂

/-- Unfolding lemma for `predictLossFromAuc`. -/
lemma predictLossFromAuc_def (lamAuc ellCon ell₂ : ℝ) :
    predictLossFromAuc lamAuc ellCon ell₂ = (1 - lamAuc) * ellCon + lamAuc * ell₂ := by rfl

/-- Cross-metric prediction of `S_{90}` containment at depth `d` from the AUC-implied weight
`\hat{\lambda}^{\mathrm{AUC}}_d`:
`\hat{c}_d = (1 - \hat{\lambda}^{\mathrm{AUC}}_d) c_{\mathrm{con}} +
\hat{\lambda}^{\mathrm{AUC}}_d c_2`. -/
def predictContainmentFromAuc (lamAuc cCon c₂ : ℝ) : ℝ :=
  (1 - lamAuc) * cCon + lamAuc * c₂

/-- Unfolding lemma for `predictContainmentFromAuc`. -/
lemma predictContainmentFromAuc_def (lamAuc cCon c₂ : ℝ) :
    predictContainmentFromAuc lamAuc cCon c₂ = (1 - lamAuc) * cCon + lamAuc * c₂ := by rfl

/-- **Exact cross-metric prediction consistency**: when `depthMixture \lambda_d P R` governs all
three measurements and the anchor endpoint has weight `\lambda_2 = 1`, predicting reconstruction
loss from `impliedLambdaAuc` alone reproduces the true expected loss under `Q_d` identically (zero
RMSE). -/
theorem predictLossFromAuc_eq {X : Type*} [MeasurableSpace X]
    {lamD : ℝ} (h0 : 0 ≤ lamD) (h1 : lamD ≤ 1)
    {P R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {s : X → ℝ} (hs : Measurable s) (haucR : distributionalAuc (R.map s) (P.map s) ≠ 1 / 2)
    {loss : X → ℝ} (hP : Integrable loss P) (hR : Integrable loss R) :
    predictLossFromAuc
      (impliedLambdaAuc
        (distributionalAuc ((depthMixture 1 P R).map s) (P.map s))
        (distributionalAuc ((depthMixture lamD P R).map s) (P.map s)))
      (∫ x, loss x ∂P) (∫ x, loss x ∂R) =
      ∫ x, loss x ∂(depthMixture lamD P R) := by
  have hlam := impliedLambdaAuc_eq_div zero_le_one le_rfl h0 h1 one_ne_zero hs haucR
  rw [hlam, div_one, predictLossFromAuc_def, integral_depthMixture h0 h1 hP hR]

/-- **Exact cross-metric containment prediction consistency**: when `depthMixture \lambda_d P R`
governs all measurements and `\lambda_2 = 1`, predicting superlevel containment `S` from
`impliedLambdaAuc` alone reproduces `(depthMixture \lambda_d P R).real S` identically. -/
theorem predictContainmentFromAuc_eq {X : Type*} [MeasurableSpace X]
    {lamD : ℝ} (h0 : 0 ≤ lamD) (h1 : lamD ≤ 1)
    {P R : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {s : X → ℝ} (hs : Measurable s) (haucR : distributionalAuc (R.map s) (P.map s) ≠ 1 / 2)
    {S : Set X} (hS : MeasurableSet S) :
    predictContainmentFromAuc
      (impliedLambdaAuc
        (distributionalAuc ((depthMixture 1 P R).map s) (P.map s))
        (distributionalAuc ((depthMixture lamD P R).map s) (P.map s)))
      (P.real S) (R.real S) =
      (depthMixture lamD P R).real S := by
  have hlam := impliedLambdaAuc_eq_div zero_le_one le_rfl h0 h1 one_ne_zero hs haucR
  rw [hlam, div_one, predictContainmentFromAuc_def, superlevelContainment_depthMixture h0 h1 hS]
  ring

end LambdaCalibration

/-! ### Joint Non-Vacuity Witness for `prop:mixture` and `\lambda`-Recovery -/

section Witness

/-- Concrete non-vacuity witness on `ℝ` with `P = Measure.dirac 0`, `R = Measure.dirac 1`,
score `id`, loss `fun x ↦ 2 * x + 1`, superlevel set `S = Set.Iic 0`, and mixture weight
`\lambda = 1 / 4`, verifying exact AUC `5/8`, expected loss `3/2`, containment `3/4`, and exact
`\lambda`-recovery `impliedLambdaAuc = 1/4`. -/
theorem exists_nontrivial_depthMixture_witness :
    ∃ (P R : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure R),
      distributionalAuc ((depthMixture (1 / 4) P R).map id) (P.map id) = 5 / 8 ∧
      (∫ x, (2 * x + 1) ∂(depthMixture (1 / 4) P R)) = 3 / 2 ∧
      (depthMixture (1 / 4) P R).real (Set.Iic 0) = 3 / 4 ∧
      impliedLambdaAuc
        (distributionalAuc ((depthMixture 1 P R).map id) (P.map id))
        (distributionalAuc ((depthMixture (1 / 4) P R).map id) (P.map id)) = 1 / 4 := by
  let P : Measure ℝ := Measure.dirac 0
  let R : Measure ℝ := Measure.dirac 1
  have hP : IsProbabilityMeasure P := inferInstance
  have hR : IsProbabilityMeasure R := inferInstance
  refine ⟨P, R, hP, hR, ?_, ?_, ?_, ?_⟩
  · have haucR : distributionalAuc (R.map id) (P.map id) = 1 := by
      simp only [Measure.map_id]
      exact distributionalAuc_dirac_separated
    rw [distributionalAuc_depthMixture (by norm_num) (by norm_num) measurable_id, haucR]
    norm_num
  · have hintP : Integrable (fun x : ℝ ↦ 2 * x + 1) P := integrable_dirac (by norm_num)
    have hintR : Integrable (fun x : ℝ ↦ 2 * x + 1) R := integrable_dirac (by norm_num)
    rw [integral_depthMixture (by norm_num) (by norm_num) hintP hintR]
    simp only [P, R, integral_dirac]
    norm_num
  · rw [superlevelContainment_depthMixture (by norm_num) (by norm_num) measurableSet_Iic]
    simp [P, R]
    norm_num
  · have haucR : distributionalAuc (R.map id) (P.map id) = 1 := by
      simp only [Measure.map_id]
      exact distributionalAuc_dirac_separated
    rw [impliedLambdaAuc_eq_div zero_le_one le_rfl (by norm_num) (by norm_num) one_ne_zero
      measurable_id (by rw [haucR]; norm_num), div_one]

end Witness

end Papers.arxiv_2606_28572
