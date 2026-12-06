module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Castorrini, Stefano Galatolo, and Matteo Tanzi, "Repulsive Mean-Field Couplings and
Self-Consistent Transfer Operators", arXiv:2609.28664 (v1), https://arxiv.org/abs/2609.28664.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Wasserstein Distance, Cumulative Distribution Functions, and Quantiles on the Unit Interval

This module develops optimal transport, cumulative distribution functions, quantile functions,
and empirical probability measures on the compact unit interval `I = [0, 1]` for the analysis
of repulsive mean-field couplings and self-consistent transfer operators in `arXiv:2609.28664v1`.

Because `I` is compact, every Borel probability measure on `I` has finite first moment, so
`ProbabilityMeasure I` is canonically homeomorphic to `TauCeti.WassersteinSpace 1 I` and carries
the `1`-Wasserstein metric `wassersteinDistI`. We establish the primal coupling infimum formula,
Kantorovich--Rubinstein `1`-Lipschitz duality, equivalence of Wasserstein convergence and weak
convergence, Lipschitz pushforward contraction, and Wasserstein density of the set
`acProbMeasures` of Lebesgue-absolutely-continuous probability measures.

We then define the right-continuous cumulative distribution function `cdfI`, the left-continuous
cumulative distribution function `leftCdfI`, and the quantile function `quantileI` on `I` (with
`quantileI μ 0` defined as the right-hand limit at `0`), prove inverse transform sampling, the
probability integral transform for atomless measures, the one-dimensional `L¹` quantile formula
for `wassersteinDistI`, and equivariance of `quantileI` under monotone left-continuous
pushforwards. Finally, we define empirical probability measures `empiricalProbMeasure` and derive
their left-CDF, quantile, and Wasserstein formulas for ordered particle configurations.

## Main declarations

* `Papers.arxiv_2609_28664.unitLebesgue`: Lebesgue measure on `I` bundled as a `ProbabilityMeasure
  I`.
* `Papers.arxiv_2609_28664.acProbMeasures`: probability measures on `I` absolutely continuous with
  respect
  to Lebesgue measure, together with `Papers.arxiv_2609_28664.dense_acProbMeasures`.
* `Papers.arxiv_2609_28664.isCoupling_iff_measure_prod` and
  `Papers.arxiv_2609_28664.isCoupling_iff_forall_continuousMap_integral`: measurable-cylinder and
  continuous-test-function characterizations of couplings on `I × I`.
* `Papers.arxiv_2609_28664.toWassersteinSpaceI` and
  `Papers.arxiv_2609_28664.wassersteinHomeomorphI`: the canonical
  homeomorphism `ProbabilityMeasure I ≃ₜ TauCeti.WassersteinSpace 1 I`.
* `Papers.arxiv_2609_28664.wassersteinDistI`: the `1`-Wasserstein metric on `ProbabilityMeasure
  I`, with
  `Papers.arxiv_2609_28664.wassersteinEDist_map_coe`,
  `Papers.arxiv_2609_28664.wassersteinDistI_eq_ciInf_coupling`,
  `Papers.arxiv_2609_28664.wassersteinDistI_eq_ciSup_lipschitz`,
  `Papers.arxiv_2609_28664.tendsto_iff_wassersteinDistI_tendsto_zero`, and
  `Papers.arxiv_2609_28664.wassersteinDistI_map_le`.
* `Papers.arxiv_2609_28664.cdfI`, `Papers.arxiv_2609_28664.leftCdfI`, and
  `Papers.arxiv_2609_28664.quantileI`: cumulative
  distribution functions and generalized inverse quantile function on `I`.
* `Papers.arxiv_2609_28664.wassersteinDistI_eq_integral_abs_quantileI` and
  `Papers.arxiv_2609_28664.wassersteinDistI_eq_intervalIntegral_abs_quantileI`: one-dimensional
  `L¹`
  quantile representation of the `1`-Wasserstein distance on `I`.
* `Papers.arxiv_2609_28664.quantileI_map_of_monotone_of_leftContinuous`: pushforward equivariance
  of
  `quantileI` along monotone left-continuous maps `T : I → I`.
* `Papers.arxiv_2609_28664.empiricalProbMeasure`: empirical probability measure of an `N`-particle
  configuration `Fin N → I`, with
  `Papers.arxiv_2609_28664.leftCdfI_empiricalProbMeasure_apply_of_strictMono`,
  `Papers.arxiv_2609_28664.quantileI_empiricalProbMeasure_of_monotone`,
  `Papers.arxiv_2609_28664.wassersteinDistI_empiricalProbMeasure_of_monotone`, and
  `Papers.arxiv_2609_28664.wassersteinDistI_empiricalProbMeasure_left_of_monotone`.

## Source correspondence

* Section 3.1 (`Setting`) and Section 3.3 (`AC(I)`): `Papers.arxiv_2609_28664.unitLebesgue`,
  `Papers.arxiv_2609_28664.acProbMeasures`, `Papers.arxiv_2609_28664.leftCdfI`.
* Section 3.2 (`\label{subsec:wasserstein}`, `\label{eq:special-property-W}`,
  `\label{def:bL-dist}`, `\label{rmk:weak}`):
  `Papers.arxiv_2609_28664.isCoupling_iff_measure_prod`,
  `Papers.arxiv_2609_28664.isCoupling_iff_forall_continuousMap_integral`,
  `Papers.arxiv_2609_28664.wassersteinDistI_eq_ciInf_coupling`,
  `Papers.arxiv_2609_28664.wassersteinDistI_eq_ciSup_lipschitz`,
  `Papers.arxiv_2609_28664.tendsto_iff_wassersteinDistI_tendsto_zero`,
  `Papers.arxiv_2609_28664.wassersteinDistI_map_le`.
* Density step in the proof of `\label{lem:self}`:
  `Papers.arxiv_2609_28664.exists_acProbMeasures_wassersteinDistI_lt`,
  `Papers.arxiv_2609_28664.dense_acProbMeasures`,
  `Papers.arxiv_2609_28664.dense_image_toWassersteinSpaceI_acProbMeasures`.
* Section 3.4 (`\label{def:pseudo}`, `\label{eq:d_w-dim1}`, `\label{lem:quantile-push}`):
  `Papers.arxiv_2609_28664.cdfI`, `Papers.arxiv_2609_28664.quantileI`,
  `Papers.arxiv_2609_28664.wassersteinDistI_eq_integral_abs_quantileI`,
  `Papers.arxiv_2609_28664.wassersteinDistI_eq_intervalIntegral_abs_quantileI`,
  `Papers.arxiv_2609_28664.quantileI_map_of_monotone_of_leftContinuous`.
* Section 4 (`\label{sec:finiteN}`, ordered empirical quantiles and Wasserstein identities):
  `Papers.arxiv_2609_28664.empiricalProbMeasure`,
  `Papers.arxiv_2609_28664.leftCdfI_empiricalProbMeasure_apply_of_strictMono`,
  `Papers.arxiv_2609_28664.quantileI_empiricalProbMeasure_of_monotone`,
  `Papers.arxiv_2609_28664.wassersteinDistI_empiricalProbMeasure_of_monotone`,
  `Papers.arxiv_2609_28664.wassersteinDistI_empiricalProbMeasure_left_of_monotone`.
-/

public section

namespace Papers.arxiv_2609_28664

open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal NNReal Topology

/-! ### 1. Lebesgue and Absolutely Continuous Probability Measures on `I` -/

/-- Lebesgue measure on the unit interval `I = [0, 1]`, bundled as a probability measure. -/
noncomputable def unitLebesgue : ProbabilityMeasure I :=
  ⟨volume, inferInstance⟩

theorem unitLebesgue_def : unitLebesgue = ⟨volume, inferInstance⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_unitLebesgue : (unitLebesgue : Measure I) = volume :=
  (rfl)

/-- Lebesgue probability measure on `I` assigns mass zero to every singleton. -/
scoped instance instNoAtomsUnitLebesgue : NullSingletonClass (unitLebesgue : Measure I) := by
  rw [coe_unitLebesgue]
  infer_instance

/-- The set of Borel probability measures on `I` that are absolutely continuous with respect to
Lebesgue measure on `I`. -/
def acProbMeasures : Set (ProbabilityMeasure I) :=
  {μ : ProbabilityMeasure I | (μ : Measure I) ≪ (volume : Measure I)}

theorem acProbMeasures_def :
    acProbMeasures = {μ : ProbabilityMeasure I | (μ : Measure I) ≪ (volume : Measure I)} :=
  (rfl)

@[simp, grind =]
theorem mem_acProbMeasures_iff {μ : ProbabilityMeasure I} :
    μ ∈ acProbMeasures ↔ (μ : Measure I) ≪ (volume : Measure I) :=
  Iff.rfl

/-- Lebesgue probability measure on `I` belongs to `acProbMeasures`. -/
theorem unitLebesgue_mem_acProbMeasures : unitLebesgue ∈ acProbMeasures :=
  Measure.AbsolutelyContinuous.rfl

/-- Every probability measure on `I` that is absolutely continuous with respect to Lebesgue
measure is atomless (assigns mass zero to singletons). -/
theorem noAtoms_of_mem_acProbMeasures {μ : ProbabilityMeasure I} (hμ : μ ∈ acProbMeasures) :
    NullSingletonClass (μ : Measure I) :=
  ⟨fun x ↦ hμ (measure_singleton x)⟩

/-! ### 2. Couplings and the `1`-Wasserstein Distance on `ProbabilityMeasure I` -/

/-- A probability measure `π` on `I × I` is a coupling of `μ` and `ν` if and only if its values on
measurable horizontal and vertical cylinders match `μ` and `ν`. -/
theorem isCoupling_iff_measure_prod {π : ProbabilityMeasure (I × I)}
    {μ ν : ProbabilityMeasure I} :
    TauCeti.IsCoupling (π : Measure (I × I)) (μ : Measure I) (ν : Measure I) ↔
      ∀ B : Set I, MeasurableSet B →
        (π : Measure (I × I)) (B ×ˢ Set.univ) = (μ : Measure I) B ∧
          (π : Measure (I × I)) (Set.univ ×ˢ B) = (ν : Measure I) B :=
  ⟨fun h _ hB ↦ ⟨h.measure_prod_univ hB, h.measure_univ_prod hB⟩,
    fun h ↦ TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod
      (fun s hs ↦ (h s hs).1) (fun t ht ↦ (h t ht).2)⟩

/-- A probability measure `π` on `I × I` is a coupling of `μ` and `ν` if and only if every split
sum `g(x) + ψ(y)` of continuous functions on `I` integrates against `π` to the sum of its marginal
integrals against `μ` and `ν`. -/
theorem isCoupling_iff_forall_continuousMap_integral {π : ProbabilityMeasure (I × I)}
    {μ ν : ProbabilityMeasure I} :
    TauCeti.IsCoupling (π : Measure (I × I)) (μ : Measure I) (ν : Measure I) ↔
      ∀ g ψ : C(I, ℝ),
        ∫ p, (g p.1 + ψ p.2) ∂(π : Measure (I × I)) =
          ∫ x, g x ∂(μ : Measure I) + ∫ y, ψ y ∂(ν : Measure I) := by
  constructor
  · intro h g ψ
    have hg : Integrable g (μ : Measure I) :=
      g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hψ : Integrable ψ (ν : Measure I) :=
      ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_add (h.integrable_comp_fst hg) (h.integrable_comp_snd hψ),
      h.integral_comp_fst hg.aestronglyMeasurable, h.integral_comp_snd hψ.aestronglyMeasurable]
  · intro H
    refine ⟨ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_,
      ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
    · have h0 := H f.toContinuousMap 0
      simp only [ContinuousMap.zero_apply, add_zero, integral_zero,
        BoundedContinuousFunction.coe_toContinuousMap] at h0
      rw [Measure.fst, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
      exact h0
    · have h0 := H 0 f.toContinuousMap
      simp only [ContinuousMap.zero_apply, zero_add, integral_zero,
        BoundedContinuousFunction.coe_toContinuousMap] at h0
      rw [Measure.snd, integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
      exact h0

/-- Embedding of `ProbabilityMeasure I` into `TauCeti.WassersteinSpace 1 I`, using compactness
(boundedness) of `I` to supply finite first moments for all probability measures. -/
noncomputable def toWassersteinSpaceI (μ : ProbabilityMeasure I) :
    TauCeti.WassersteinSpace 1 I :=
  TauCeti.WassersteinSpace.mk μ (TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure I))

@[simp, grind =]
theorem toProbabilityMeasure_toWassersteinSpaceI (μ : ProbabilityMeasure I) :
    (toWassersteinSpaceI μ : ProbabilityMeasure I) = μ :=
  TauCeti.WassersteinSpace.coe_mk _ _

@[simp]
theorem toWassersteinSpaceI_toProbabilityMeasure (μ : TauCeti.WassersteinSpace 1 I) :
    toWassersteinSpaceI (μ : ProbabilityMeasure I) = μ :=
  TauCeti.WassersteinSpace.ext (toProbabilityMeasure_toWassersteinSpaceI _)

private theorem continuous_toWassersteinSpaceI : Continuous toWassersteinSpaceI := by
  rw [continuous_iff_continuousAt]
  intro μ
  rw [ContinuousAt, TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
    ENNReal.one_ne_top (0 : I)]
  simp only [toProbabilityMeasure_toWassersteinSpaceI, ENNReal.toReal_one, ENNReal.rpow_one]
  refine ⟨tendsto_id, ?_⟩
  let g : C(I, ℝ≥0) := ⟨fun y ↦ nndist (0 : I) y, continuous_const.nndist continuous_id⟩
  have hcont := ProbabilityMeasure.continuous_lintegral_continuousMap (X := I) g
  simpa only [g, ContinuousMap.coe_mk, edist_nndist] using hcont.tendsto μ

/-- Because `I` is compact, the canonical bijection between `ProbabilityMeasure I` (with the weak
topology) and `TauCeti.WassersteinSpace 1 I` (with the `1`-Wasserstein metric topology) is a
homeomorphism. -/
noncomputable def wassersteinHomeomorphI :
    ProbabilityMeasure I ≃ₜ TauCeti.WassersteinSpace 1 I where
  toFun := toWassersteinSpaceI
  invFun := TauCeti.WassersteinSpace.toProbabilityMeasure
  left_inv := toProbabilityMeasure_toWassersteinSpaceI
  right_inv := toWassersteinSpaceI_toProbabilityMeasure
  continuous_toFun := continuous_toWassersteinSpaceI
  continuous_invFun := TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

@[simp]
theorem wassersteinHomeomorphI_apply (μ : ProbabilityMeasure I) :
    wassersteinHomeomorphI μ = toWassersteinSpaceI μ :=
  (rfl)

@[simp]
theorem wassersteinHomeomorphI_symm_apply (μ : TauCeti.WassersteinSpace 1 I) :
    wassersteinHomeomorphI.symm μ = (μ : ProbabilityMeasure I) :=
  (rfl)

/-- The real-valued `1`-Wasserstein distance on `ProbabilityMeasure I`. -/
noncomputable def wassersteinDistI (μ ν : ProbabilityMeasure I) : ℝ :=
  dist (toWassersteinSpaceI μ) (toWassersteinSpaceI ν)

theorem wassersteinDistI_def (μ ν : ProbabilityMeasure I) :
    wassersteinDistI μ ν = dist (toWassersteinSpaceI μ) (toWassersteinSpaceI ν) :=
  (rfl)

/-- `wassersteinDistI` is the real value of the extended `1`-Wasserstein distance. -/
theorem wassersteinDistI_eq_toReal_wassersteinEDist (μ ν : ProbabilityMeasure I) :
    wassersteinDistI μ ν =
      (TauCeti.wassersteinEDist 1 (μ : Measure I) (ν : Measure I)).toReal := by
  simp [wassersteinDistI_def]

/-- Coercing `wassersteinDistI` back to `ℝ≥0∞` recovers `TauCeti.wassersteinEDist 1`. -/
theorem ofReal_wassersteinDistI (μ ν : ProbabilityMeasure I) :
    ENNReal.ofReal (wassersteinDistI μ ν) =
      TauCeti.wassersteinEDist 1 (μ : Measure I) (ν : Measure I) := by
  rw [wassersteinDistI_def, ← edist_dist, TauCeti.WassersteinSpace.edist_def,
    toProbabilityMeasure_toWassersteinSpaceI, toProbabilityMeasure_toWassersteinSpaceI]

@[simp, grind =]
theorem wassersteinDistI_self (μ : ProbabilityMeasure I) :
    wassersteinDistI μ μ = 0 :=
  dist_self _

/-- Symmetry of the `1`-Wasserstein distance on `ProbabilityMeasure I`. -/
theorem wassersteinDistI_comm (μ ν : ProbabilityMeasure I) :
    wassersteinDistI μ ν = wassersteinDistI ν μ :=
  dist_comm _ _

/-- Nonnegativity of the `1`-Wasserstein distance on `ProbabilityMeasure I`. -/
theorem wassersteinDistI_nonneg (μ ν : ProbabilityMeasure I) :
    0 ≤ wassersteinDistI μ ν :=
  dist_nonneg

private lemma dist_unitInterval_le_one (x y : I) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩

/-- Since `I` has diameter `1`, the `1`-Wasserstein distance between any two probability measures
on `I` is at most `1`. -/
theorem wassersteinDistI_le_one (μ ν : ProbabilityMeasure I) :
    wassersteinDistI μ ν ≤ 1 := by
  rw [ ← ENNReal.ofReal_le_ofReal_iff zero_le_one, ofReal_wassersteinDistI, ENNReal.ofReal_one]
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod (μ : Measure I) (ν : Measure I))
    1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
  calc
    ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂(μ : Measure I).prod (ν : Measure I)
        ≤ ∫⁻ _ : I × I, (1 : ℝ≥0∞) ∂(μ : Measure I).prod (ν : Measure I) := by
          refine lintegral_mono fun z ↦ ?_
          rw [eNorm_eq_self, edist_dist, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (dist_unitInterval_le_one z.1 z.2)
    _ = 1 := by simp

/-- Triangle inequality for the `1`-Wasserstein distance on `ProbabilityMeasure I`. -/
theorem wassersteinDistI_triangle (μ ν ρ : ProbabilityMeasure I) :
    wassersteinDistI μ ρ ≤ wassersteinDistI μ ν + wassersteinDistI ν ρ :=
  dist_triangle _ _ _

@[simp, grind =]
theorem wassersteinDistI_eq_zero_iff {μ ν : ProbabilityMeasure I} :
    wassersteinDistI μ ν = 0 ↔ μ = ν := by
  rw [wassersteinDistI_def, dist_eq_zero]
  exact ⟨fun h ↦ by simpa using congrArg TauCeti.WassersteinSpace.toProbabilityMeasure h,
    congrArg toWassersteinSpaceI⟩

/-- Pushing probability measures on `I` forward along the isometric measurable inclusion `I → ℝ`
preserves their `1`-Wasserstein distance. -/
@[simp]
theorem wassersteinEDist_map_coe (μ ν : ProbabilityMeasure I) :
    TauCeti.wassersteinEDist 1 ((μ : Measure I).map Subtype.val) ((ν : Measure I).map Subtype.val) =
      TauCeti.wassersteinEDist 1 (μ : Measure I) (ν : Measure I) :=
  TauCeti.wassersteinEDist_map_eq unitInterval.measurableEmbedding_coe isometry_subtype_coe _ _

private lemma eLpNorm_one_edist_eq_ofReal_integral (π : ProbabilityMeasure (I × I)) :
    eLpNorm (fun p : I × I ↦ edist p.1 p.2) 1 (π : Measure (I × I)) =
      ENNReal.ofReal (∫ p, |(p.1 : ℝ) - (p.2 : ℝ)| ∂(π : Measure (I × I))) := by
  have hint : Integrable (fun p : I × I ↦ |(p.1 : ℝ) - (p.2 : ℝ)|) (π : Measure (I × I)) :=
    (continuous_fst.subtype_val.sub
      continuous_snd.subtype_val).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _)]
  refine lintegral_congr fun p ↦ ?_
  rw [eNorm_eq_self, edist_dist, Subtype.dist_eq, Real.dist_eq]

/-- Primal Kantorovich infimum representation of the `1`-Wasserstein distance on
`ProbabilityMeasure I` over all probability couplings `TauCeti.Coupling μ ν`. -/
theorem wassersteinDistI_eq_ciInf_coupling (μ ν : ProbabilityMeasure I) :
    wassersteinDistI μ ν =
      ⨅ π : TauCeti.Coupling μ ν,
        ∫ p, |(p.1 : ℝ) - (p.2 : ℝ)| ∂((π : ProbabilityMeasure (I × I)) : Measure (I × I)) := by
  apply le_antisymm
  · refine le_ciInf fun π ↦ ?_
    have hle := TauCeti.wassersteinEDist_le π.2 1
    rw [eLpNorm_one_edist_eq_ofReal_integral π.1, ← ofReal_wassersteinDistI] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).1 hle
  · have hbdd : BddBelow (Set.range fun π : TauCeti.Coupling μ ν ↦
        ∫ p, |(p.1 : ℝ) - (p.2 : ℝ)| ∂((π : ProbabilityMeasure (I × I)) : Measure (I × I))) :=
      ⟨0, by rintro _ ⟨π, rfl⟩; exact integral_nonneg fun _ ↦ abs_nonneg _⟩
    have hW : ENNReal.ofReal (⨅ π : TauCeti.Coupling μ ν,
        ∫ p, |(p.1 : ℝ) - (p.2 : ℝ)| ∂((π : ProbabilityMeasure (I × I)) : Measure (I × I))) ≤
          TauCeti.wassersteinEDist 1 (μ : Measure I) (ν : Measure I) := by
      refine TauCeti.le_wassersteinEDist fun π₀ hπ₀ ↦ ?_
      let π : TauCeti.Coupling μ ν := ⟨⟨π₀, hπ₀.isProbabilityMeasure⟩, hπ₀⟩
      rw [show π₀ = ((π : ProbabilityMeasure (I × I)) : Measure (I × I)) from rfl,
        eLpNorm_one_edist_eq_ofReal_integral π.1]
      exact ENNReal.ofReal_le_ofReal (ciInf_le hbdd π)
    rw [← ofReal_wassersteinDistI] at hW
    exact (ENNReal.ofReal_le_ofReal_iff (wassersteinDistI_nonneg μ ν)).1 hW

/-- Kantorovich--Rubinstein duality on `ProbabilityMeasure I`: the `1`-Wasserstein distance is the
supremum of expectation differences over all `1`-Lipschitz real functions on `I`. -/
theorem wassersteinDistI_eq_ciSup_lipschitz (μ ν : ProbabilityMeasure I) :
    wassersteinDistI μ ν =
      ⨆ φ : {φ : I → ℝ // LipschitzWith 1 φ},
        |∫ x, φ.1 x ∂(μ : Measure I) - ∫ x, φ.1 x ∂(ν : Measure I)| := by
  have hle_W : ∀ φ : {φ : I → ℝ // LipschitzWith 1 φ},
      |∫ x, φ.1 x ∂(μ : Measure I) - ∫ x, φ.1 x ∂(ν : Measure I)| ≤ wassersteinDistI μ ν := by
    intro ⟨φ, hφ⟩
    have hint_μ : Integrable φ (μ : Measure I) :=
      hφ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_ν : Integrable φ (ν : Measure I) :=
      hφ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hφ hint_μ hint_ν
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hφ.neg
      hint_μ.neg hint_ν.neg
    simp only [Pi.neg_apply, integral_neg, ← ofReal_wassersteinDistI] at hpos hneg
    rw [abs_le]
    refine ⟨?_, (ENNReal.ofReal_le_ofReal_iff (wassersteinDistI_nonneg μ ν)).1 hpos⟩
    have hneg' := (ENNReal.ofReal_le_ofReal_iff (wassersteinDistI_nonneg μ ν)).1 hneg
    linarith
  have hbdd : BddAbove (Set.range fun φ : {φ : I → ℝ // LipschitzWith 1 φ} ↦
      |∫ x, φ.1 x ∂(μ : Measure I) - ∫ x, φ.1 x ∂(ν : Measure I)|) :=
    ⟨wassersteinDistI μ ν, by rintro _ ⟨φ, rfl⟩; exact hle_W φ⟩
  have h0 : Nonempty {φ : I → ℝ // LipschitzWith 1 φ} :=
    ⟨⟨0, (LipschitzWith.const 0).weaken zero_le_one⟩⟩
  apply le_antisymm
  · have hnonneg : 0 ≤ ⨆ φ : {φ : I → ℝ // LipschitzWith 1 φ},
        |∫ x, φ.1 x ∂(μ : Measure I) - ∫ x, φ.1 x ∂(ν : Measure I)| :=
      (abs_nonneg _).trans (le_ciSup hbdd h0.some)
    rw [← ENNReal.ofReal_le_ofReal_iff hnonneg, ofReal_wassersteinDistI,
      TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (le_ciSup hbdd ⟨φ, hφ⟩)
  · exact ciSup_le hle_W

/-- On `ProbabilityMeasure I`, weak convergence of sequences is equivalent to convergence to `0` in
the `1`-Wasserstein distance. -/
theorem tendsto_iff_wassersteinDistI_tendsto_zero {μs : ℕ → ProbabilityMeasure I}
    {μ : ProbabilityMeasure I} :
    Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ wassersteinDistI (μs n) μ) atTop (𝓝 0) := by
  refine wassersteinHomeomorphI.isInducing.tendsto_nhds_iff.trans ?_
  simpa only [Function.comp_def, wassersteinHomeomorphI_apply, wassersteinDistI_def] using
    (tendsto_iff_dist_tendsto_zero (f := fun n ↦ toWassersteinSpaceI (μs n))
      (x := atTop) (a := toWassersteinSpaceI μ))

/-- Pushforward along a `K`-Lipschitz map `f : I → I` scales `wassersteinDistI` by at most `K`. -/
theorem wassersteinDistI_map_le {f : I → I} {K : NNReal} (hLip : LipschitzWith K f)
    (μ ν : ProbabilityMeasure I) :
    wassersteinDistI (μ.map f) (ν.map f) ≤ (K : ℝ) * wassersteinDistI μ ν := by
  have hle := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist
    hLip.continuous.measurable hLip (μ : Measure I) (ν : Measure I)
  rw [← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.toMeasure_map,
    ← ofReal_wassersteinDistI, ← ofReal_wassersteinDistI, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg K.coe_nonneg (wassersteinDistI_nonneg μ ν))).1 hle

/-- Every probability measure on `I` can be approximated arbitrarily closely in `wassersteinDistI`
by a probability measure that is absolutely continuous with respect to Lebesgue measure. -/
theorem exists_acProbMeasures_wassersteinDistI_lt (μ : ProbabilityMeasure I) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ν ∈ acProbMeasures, wassersteinDistI ν μ < δ := by
  let tval : ℝ := min (δ / 2) 1
  have ht_pos : 0 < tval := lt_min (half_pos hδ) zero_lt_one
  have ht_le_one : tval ≤ 1 := min_le_right _ _
  have ht_lt_δ : tval < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let t : I := ⟨tval, ht_pos.le, ht_le_one⟩
  let Φ : I × I → I := fun p ↦ Set.Icc.convexComb p.1 p.2 t
  have hΦ_cont : Continuous Φ :=
    Set.Icc.continuous_convexComb_prod.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const))
  let γ : ProbabilityMeasure (I × I) := μ.prod unitLebesgue
  let ν : ProbabilityMeasure I := γ.map Φ
  refine ⟨ν, ?_, ?_⟩
  · rw [mem_acProbMeasures_iff]
    intro s hs
    obtain ⟨A, hsA, hAm, hA0⟩ := exists_measurable_superset_of_null hs
    refine measure_mono_null hsA ?_
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hΦ_cont.measurable hAm,
      ProbabilityMeasure.toMeasure_prod, coe_unitLebesgue,
      Measure.prod_apply (hΦ_cont.measurable hAm)]
    have hslice : ∀ x : I, (volume : Measure I) ((Prod.mk x) ⁻¹' (Φ ⁻¹' A)) = 0 := by
      intro x
      rw [unitInterval.volume_apply]
      have hA0' : (volume : Measure ℝ) (Subtype.val '' A) = 0 := by
        rwa [← unitInterval.volume_apply]
      refine measure_mono_null (t := (tval * ·) ⁻¹' (((1 - tval) * (x : ℝ) + ·) ⁻¹'
          (Subtype.val '' A))) ?_ ?_
      · rintro r ⟨u, hu, rfl⟩
        exact ⟨Φ (x, u), hu, rfl⟩
      · rw [Real.volume_preimage_mul_left ht_pos.ne', measure_preimage_add, hA0', mul_zero]
    simp [hslice]
  · have hμ_eq : (γ : Measure (I × I)).map Prod.fst = (μ : Measure I) := by
      rw [ProbabilityMeasure.toMeasure_prod]
      exact (TauCeti.isCoupling_prod (μ : Measure I) (unitLebesgue : Measure I)).fst_eq
    have hcoup : TauCeti.IsCoupling ((γ : Measure (I × I)).map fun p ↦ (Φ p, p.1))
        (ν : Measure I) (μ : Measure I) :=
      TauCeti.isCoupling_map_prodMk_of_aemeasurable hΦ_cont.measurable.aemeasurable
        measurable_fst.aemeasurable rfl hμ_eq
    have hle : wassersteinDistI ν μ ≤ tval := by
      rw [← ENNReal.ofReal_le_ofReal_iff ht_pos.le, ofReal_wassersteinDistI]
      refine (TauCeti.wassersteinEDist_le hcoup 1).trans ?_
      rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
        (hΦ_cont.measurable.prodMk measurable_fst).aemeasurable,
        eLpNorm_one_eq_lintegral_eNorm
          (measurable_edist.comp (hΦ_cont.measurable.prodMk measurable_fst)).aestronglyMeasurable]
      calc
        ∫⁻ p, ‖edist (Φ p) p.1‖ₑ ∂(γ : Measure (I × I))
            ≤ ∫⁻ _ : I × I, ENNReal.ofReal tval ∂(γ : Measure (I × I)) := by
              refine lintegral_mono fun p ↦ ?_
              rw [eNorm_eq_self, edist_dist]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_convexComb]
              have hdiff : (1 - (t : ℝ)) * (p.1 : ℝ) + (t : ℝ) * (p.2 : ℝ) - (p.1 : ℝ) =
                  tval * ((p.2 : ℝ) - (p.1 : ℝ)) := by
                change (1 - tval) * (p.1 : ℝ) + tval * (p.2 : ℝ) - (p.1 : ℝ) = _
                ring
              rw [hdiff, abs_mul, abs_of_pos ht_pos]
              have hp : |(p.2 : ℝ) - (p.1 : ℝ)| ≤ 1 := dist_unitInterval_le_one p.2 p.1
              exact mul_le_of_le_one_right ht_pos.le hp
        _ = ENNReal.ofReal tval := by simp
    exact hle.trans_lt ht_lt_δ

/-- The image of `acProbMeasures` in `TauCeti.WassersteinSpace 1 I` is dense with respect to the
`1`-Wasserstein metric. -/
theorem dense_image_toWassersteinSpaceI_acProbMeasures :
    Dense (toWassersteinSpaceI '' acProbMeasures) := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨ν, hν, hdist⟩ :=
    exists_acProbMeasures_wassersteinDistI_lt (x : ProbabilityMeasure I) hr
  refine ⟨toWassersteinSpaceI ν, ?_, ⟨ν, hν, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm]
  simpa only [wassersteinDistI_def, toWassersteinSpaceI_toProbabilityMeasure, dist_comm]
    using hdist

/-- Probability measures absolutely continuous with respect to Lebesgue measure are dense in
`ProbabilityMeasure I`. -/
theorem dense_acProbMeasures : Dense acProbMeasures := by
  have himg : wassersteinHomeomorphI.symm '' (toWassersteinSpaceI '' acProbMeasures) =
      acProbMeasures := by
    ext μ
    simp [wassersteinHomeomorphI_symm_apply]
  rw [← himg]
  exact wassersteinHomeomorphI.symm.surjective.denseRange.dense_image
    wassersteinHomeomorphI.symm.continuous dense_image_toWassersteinSpaceI_acProbMeasures

/-! ### 3. Cumulative Distribution Functions, Quantiles on `I`, and Pushforward Equivariance -/

/-- The right-continuous cumulative distribution function `F_μ(x) = μ([0, x])` of a probability
measure `μ` on `I`. -/
noncomputable def cdfI (μ : ProbabilityMeasure I) (x : I) : ℝ :=
  (μ : Measure I).real (Set.Iic x)

theorem cdfI_def (μ : ProbabilityMeasure I) (x : I) :
    cdfI μ x = (μ : Measure I).real (Set.Iic x) :=
  (rfl)

/-- Pushing `μ` forward along `(↑) : I → ℝ` identifies `cdfI μ x` with `ProbabilityTheory.cdf` at
`(x : ℝ)`. -/
theorem cdfI_eq_cdf_map (μ : ProbabilityMeasure I) (x : I) :
    cdfI μ x = ProbabilityTheory.cdf ((μ : Measure I).map Subtype.val) (x : ℝ) := by
  rw [Measure.cdf_map _ Subtype.val measurable_subtype_coe.aemeasurable,
    preimage_subtype_val_Iic, cdfI_def]

theorem cdfI_nonneg (μ : ProbabilityMeasure I) (x : I) : 0 ≤ cdfI μ x :=
  measureReal_nonneg

theorem cdfI_le_one (μ : ProbabilityMeasure I) (x : I) : cdfI μ x ≤ 1 :=
  measureReal_le_one

@[simp]
theorem cdfI_one (μ : ProbabilityMeasure I) : cdfI μ 1 = 1 := by
  have huniv : Set.Iic (1 : I) = Set.univ := Set.Iic_top
  rw [cdfI_def, huniv, probReal_univ]

/-- The cumulative distribution function `cdfI μ` is monotone on `I`. -/
theorem monotone_cdfI (μ : ProbabilityMeasure I) : Monotone (cdfI μ) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.2 hxy)

/-- The cumulative distribution function `cdfI μ` is right-continuous at every point of `I`. -/
theorem continuousWithinAt_Ici_cdfI (μ : ProbabilityMeasure I) (x : I) :
    ContinuousWithinAt (cdfI μ) (Set.Ici x) x := by
  have heq : cdfI μ = ProbabilityTheory.cdf ((μ : Measure I).map Subtype.val) ∘ Subtype.val :=
    funext (cdfI_eq_cdf_map μ)
  rw [heq]
  exact ((ProbabilityTheory.cdf ((μ : Measure I).map Subtype.val)).right_continuous (x : ℝ)).comp
    continuous_subtype_val.continuousWithinAt fun _ hy ↦ hy

/-- The left-continuous cumulative distribution function `F_μ^-(x) = μ([0, x))` of a probability
measure `μ` on `I`. -/
noncomputable def leftCdfI (μ : ProbabilityMeasure I) (x : I) : ℝ :=
  (μ : Measure I).real (Set.Iio x)

theorem leftCdfI_def (μ : ProbabilityMeasure I) (x : I) :
    leftCdfI μ x = (μ : Measure I).real (Set.Iio x) :=
  (rfl)

@[simp, grind =]
theorem leftCdfI_zero (μ : ProbabilityMeasure I) : leftCdfI μ 0 = 0 := by
  have hempty : Set.Iio (0 : I) = ∅ := Set.Iio_bot
  rw [leftCdfI_def, hempty, measureReal_empty]

theorem leftCdfI_nonneg (μ : ProbabilityMeasure I) (x : I) : 0 ≤ leftCdfI μ x :=
  measureReal_nonneg

theorem leftCdfI_le_cdfI (μ : ProbabilityMeasure I) (x : I) : leftCdfI μ x ≤ cdfI μ x :=
  measureReal_mono Set.Iio_subset_Iic_self

theorem leftCdfI_le_one (μ : ProbabilityMeasure I) (x : I) : leftCdfI μ x ≤ 1 :=
  (leftCdfI_le_cdfI μ x).trans (cdfI_le_one μ x)

/-- The left cumulative distribution function `leftCdfI μ` is monotone on `I`. -/
theorem monotone_leftCdfI (μ : ProbabilityMeasure I) : Monotone (leftCdfI μ) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iio_subset_Iio hxy)

/-- The left cumulative distribution function `leftCdfI μ` is Borel measurable on `I`. -/
theorem measurable_leftCdfI (μ : ProbabilityMeasure I) : Measurable (leftCdfI μ) :=
  (monotone_leftCdfI μ).measurable

/-- The left cumulative distribution function `leftCdfI μ` is left-continuous at every point of
`I`. -/
theorem continuousWithinAt_Iic_leftCdfI (μ : ProbabilityMeasure I) (x : I) :
    ContinuousWithinAt (leftCdfI μ) (Set.Iic x) x := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' : (0 : I) ≤ x) with rfl | hx_pos
  · have hbot : Set.Iic (0 : I) = {0} := Set.Iic_bot
    rw [hbot]
    exact continuousWithinAt_singleton
  · rw [ContinuousWithinAt, ← Set.Iio_union_right, nhdsWithin_union, tendsto_sup]
    refine ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, continuousWithinAt_singleton⟩
    · let μR : Measure ℝ := (μ : Measure I).map Subtype.val
      have hleft : Function.leftLim (ProbabilityTheory.cdf μR) (x : ℝ) = leftCdfI μ x := by
        rw [Measure.leftLim_cdf μR (x : ℝ),
          map_measureReal_apply measurable_subtype_coe measurableSet_Iio, preimage_subtype_val_Iio,
          leftCdfI_def]
      have htend := (ProbabilityTheory.cdf μR).mono.tendsto_leftLim (x : ℝ)
      rw [hleft] at htend
      have hne : (𝓝[<] (x : ℝ)).NeBot :=
        nhdsLT_neBot_of_exists_lt ⟨0, unitInterval.coe_pos.2 hx_pos⟩
      obtain ⟨z, hza, hz0, hzx⟩ :=
        ((htend.eventually (eventually_gt_nhds ha)).and
          (Ioo_mem_nhdsLT (unitInterval.coe_pos.2 hx_pos))).exists
      let zI : I := ⟨z, hz0.le, hzx.le.trans x.2.2⟩
      have hzI_lt : zI < x := Subtype.coe_lt_coe.1 hzx
      filter_upwards [Ioo_mem_nhdsLT hzI_lt] with y hy
      calc
        a < ProbabilityTheory.cdf μR (zI : ℝ) := hza
        _ = cdfI μ zI := (cdfI_eq_cdf_map μ zI).symm
        _ ≤ leftCdfI μ y := measureReal_mono fun w hw ↦ hw.trans_lt hy.1
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (monotone_leftCdfI μ hy.le).trans_lt hb

private lemma nullSingletonClass_map_coe' {μ : ProbabilityMeasure I}
    [NullSingletonClass (μ : Measure I)] :
    NullSingletonClass ((μ : Measure I).map Subtype.val) where
  measure_singleton r := by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton r)]
    have hsub : (Subtype.val ⁻¹' ({r} : Set ℝ) : Set I).Subsingleton :=
      fun _ ha _ hb ↦ Subtype.val_injective (ha.trans hb.symm)
    exact hsub.measure_zero (μ : Measure I)

@[simp, grind =]
theorem leftCdfI_eq_cdfI (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (x : I) :
    leftCdfI μ x = cdfI μ x :=
  measureReal_congr Iio_ae_eq_Iic

/-- For an atomless probability measure on `I`, `cdfI μ` is continuous on `I`. -/
theorem continuous_cdfI (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    Continuous (cdfI μ) := by
  have : NullSingletonClass ((μ : Measure I).map Subtype.val) := nullSingletonClass_map_coe'
  have heq : cdfI μ = ProbabilityTheory.cdf ((μ : Measure I).map Subtype.val) ∘ Subtype.val :=
    funext (cdfI_eq_cdf_map μ)
  rw [heq]
  exact (Measure.continuous_cdf_of_noAtoms _).comp continuous_subtype_val

/-- For an atomless probability measure on `I`, `leftCdfI μ` is continuous on `I`. -/
theorem continuous_leftCdfI (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    Continuous (leftCdfI μ) := by
  have heq : leftCdfI μ = cdfI μ := funext (leftCdfI_eq_cdfI μ)
  rw [heq]
  exact continuous_cdfI μ

@[simp]
theorem cdfI_zero_of_noAtoms (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    cdfI μ 0 = 0 := by
  rw [← leftCdfI_eq_cdfI, leftCdfI_zero]

/-- For an atomless probability measure `μ` on `I`, the left cumulative distribution function
reaches `1` at the right endpoint `1`. -/
theorem leftCdfI_one_of_noAtoms (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    leftCdfI μ 1 = 1 := by
  rw [leftCdfI_eq_cdfI, cdfI_one]

/-- Probability integral transform on `I`: pushing an atomless probability measure `μ` forward by
its left cumulative distribution function yields `unitLebesgue`. -/
theorem map_leftCdfI_eq_unitLebesgue (μ : ProbabilityMeasure I)
    [NullSingletonClass (μ : Measure I)] :
    μ.map (fun x : I ↦ (⟨leftCdfI μ x, ⟨leftCdfI_nonneg μ x, leftCdfI_le_one μ x⟩⟩ : I)) =
      unitLebesgue := by
  have : NullSingletonClass ((μ : Measure I).map Subtype.val) := nullSingletonClass_map_coe'
  let F : I → I := fun x ↦ ⟨leftCdfI μ x, ⟨leftCdfI_nonneg μ x, leftCdfI_le_one μ x⟩⟩
  have hFm : Measurable F := (measurable_leftCdfI μ).subtype_mk
  apply ProbabilityMeasure.toMeasure_injective
  apply unitInterval.measurableEmbedding_coe.map_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_unitLebesgue, unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map measurable_subtype_coe hFm]
  have hcomp : Subtype.val ∘ F =
      ProbabilityTheory.cdf ((μ : Measure I).map Subtype.val) ∘ Subtype.val := by
    ext x
    simp [F, leftCdfI_eq_cdfI, cdfI_eq_cdf_map]
  rw [hcomp, ← Measure.map_map (ProbabilityTheory.cdf _).mono.measurable measurable_subtype_coe,
    Measure.cdf_map_eq_volume_restrict]

@[simp, grind =]
theorem cdfI_unitLebesgue (x : I) : cdfI unitLebesgue x = (x : ℝ) := by
  rw [cdfI_def, coe_unitLebesgue, measureReal_def, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal x.2.1]

/-- The left cumulative distribution function of `unitLebesgue` on `I` is the identity `x`. -/
@[grind =]
theorem leftCdfI_unitLebesgue (x : I) : leftCdfI unitLebesgue x = (x : ℝ) := by
  rw [leftCdfI_eq_cdfI, cdfI_unitLebesgue]

/-- The generalized inverse, or quantile function, `Q_μ : I → I` of a probability measure `μ` on
`I`: for `0 < u`, `Q_μ(u) = inf {x ∈ I : u ≤ F_μ(x)}`, and at `u = 0`, `Q_μ(0)` is the right-hand
limit `lim_{v ↓ 0} Q_μ(v)`. -/
noncomputable def quantileI (μ : ProbabilityMeasure I) (u : I) : I :=
  if (0 : I) < u then sInf {x : I | (u : ℝ) ≤ cdfI μ x}
  else ⨅ v : Set.Ioi (0 : I), sInf {x : I | (v.1 : ℝ) ≤ cdfI μ x}

theorem quantileI_def (μ : ProbabilityMeasure I) (u : I) :
    quantileI μ u =
      if (0 : I) < u then sInf {x : I | (u : ℝ) ≤ cdfI μ x}
      else ⨅ v : Set.Ioi (0 : I), sInf {x : I | (v.1 : ℝ) ≤ cdfI μ x} :=
  (rfl)

/-- For every positive level `0 < u` in `I`, `quantileI μ u` is the infimum in `I` of the points
where `cdfI μ` reaches `u`. -/
theorem quantileI_of_pos (μ : ProbabilityMeasure I) {u : I} (hu : 0 < u) :
    quantileI μ u = sInf {x : I | (u : ℝ) ≤ cdfI μ x} := by
  simp only [quantileI_def, hu, ↓reduceIte]

/-- The quantile function `quantileI μ` is monotone on all of `I`. -/
theorem monotone_quantileI (μ : ProbabilityMeasure I) : Monotone (quantileI μ) := by
  intro u v huv
  by_cases hu : (0 : I) < u
  · have hv : (0 : I) < v := hu.trans_le huv
    rw [quantileI_of_pos μ hu, quantileI_of_pos μ hv]
    exact sInf_le_sInf fun x hx ↦ (Subtype.coe_le_coe.2 huv).trans hx
  · have hu0 : u = 0 := le_antisymm (not_lt.1 hu) bot_le
    subst hu0
    rcases eq_or_lt_of_le (bot_le : (0 : I) ≤ v) with rfl | hv
    · exact le_rfl
    · rw [quantileI_of_pos μ hv]
      simp only [quantileI_def, lt_irrefl, ↓reduceIte]
      exact iInf_le (fun w : Set.Ioi (0 : I) ↦ sInf {x : I | (w.1 : ℝ) ≤ cdfI μ x}) ⟨v, hv⟩

/-- At `u = 0`, `quantileI μ` equals its right-hand limit along `(0, 1]`. -/
theorem tendsto_quantileI_nhdsGT_zero (μ : ProbabilityMeasure I) :
    Tendsto (quantileI μ) (𝓝[>] 0) (𝓝 (quantileI μ 0)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact ha.trans_le (monotone_quantileI μ hv.le)
  · have h0 : quantileI μ 0 = ⨅ v : Set.Ioi (0 : I), quantileI μ v.1 := by
      simp only [quantileI_def, lt_irrefl, ↓reduceIte]
      exact iInf_congr fun v ↦ (quantileI_of_pos μ v.2).symm
    rw [h0] at hb
    obtain ⟨v, hv⟩ := iInf_lt_iff.1 hb
    have hmem : Set.Iio v.1 ∈ 𝓝[>] (0 : I) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds v.2)
    filter_upwards [hmem] with w hw
    exact (monotone_quantileI μ hw.le).trans_lt hv

/-- For every positive level `0 < u` in `I` (including `u = 1`), `quantileI μ u` agrees as a real
number with `Measure.quantile` of the real pushforward measure `(μ : Measure I).map Subtype.val`. -/
theorem coe_quantileI_eq_quantile_map (μ : ProbabilityMeasure I) {u : I} (hu : 0 < u) :
    (quantileI μ u : ℝ) = ((μ : Measure I).map Subtype.val).quantile (u : ℝ) := by
  let μR : Measure ℝ := (μ : Measure I).map Subtype.val
  let S : Set I := {x : I | (u : ℝ) ≤ cdfI μ x}
  let T : Set ℝ := {r : ℝ | (u : ℝ) ≤ ProbabilityTheory.cdf μR r}
  have h1S : (1 : I) ∈ S := by simp [S, u.2.2]
  have h1T : (1 : ℝ) ∈ T := by
    change (u : ℝ) ≤ ProbabilityTheory.cdf μR ((1 : I) : ℝ)
    rw [← cdfI_eq_cdf_map, cdfI_one]
    exact u.2.2
  rw [quantileI_of_pos μ hu, Set.Icc.coe_sInf zero_le_one ⟨1, h1S⟩, Measure.quantile_def]
  have hsub : Subtype.val '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [S, T, Set.mem_ofPred_eq, cdfI_eq_cdf_map] using hx
  have h0_le : ∀ r ∈ T, 0 ≤ r := by
    intro r hr
    refine le_of_not_gt fun hr0 ↦ ?_
    have hcdf0 : ProbabilityTheory.cdf μR r = 0 := by
      rw [Measure.cdf_map _ Subtype.val measurable_subtype_coe.aemeasurable]
      have hempty : Subtype.val ⁻¹' Set.Iic r = (∅ : Set I) :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ not_le.2 hr0 (x.2.1.trans hx)
      rw [hempty, measureReal_empty]
    exact (not_le_of_gt (unitInterval.coe_pos.2 hu)) (hr.trans_eq hcdf0)
  apply le_antisymm
  · refine le_csInf ⟨1, h1T⟩ fun r hr ↦ ?_
    rcases le_or_gt r 1 with hr1 | hr1
    · let x : I := ⟨r, h0_le r hr, hr1⟩
      have hxS : x ∈ S := by
        simpa only [S, Set.mem_ofPred_eq, cdfI_eq_cdf_map] using hr
      exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact y.2.1⟩ ⟨x, hxS, rfl⟩
    · calc
        sInf (Subtype.val '' S) ≤ (1 : ℝ) :=
          csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact y.2.1⟩ ⟨1, h1S, rfl⟩
        _ ≤ r := hr1.le
  · exact csInf_le_csInf ⟨0, h0_le⟩ ⟨1, 1, h1S, rfl⟩ hsub

private lemma le_cdfI_quantileI (μ : ProbabilityMeasure I) (u : I) :
    (u : ℝ) ≤ cdfI μ (quantileI μ u) := by
  rcases eq_or_lt_of_le (bot_le : (0 : I) ≤ u) with rfl | hu
  · exact cdfI_nonneg μ _
  · set q := quantileI μ u
    rcases eq_or_lt_of_le (q.2.2 : (q : ℝ) ≤ 1) with hq1 | hq1
    · have hq : q = 1 := Subtype.ext hq1
      rw [hq, cdfI_one]
      exact u.2.2
    · have hq_lt : q < 1 := Subtype.coe_lt_coe.1 hq1
      have hne : (𝓝[>] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hq_lt⟩
      have htend : Tendsto (cdfI μ) (𝓝[>] q) (𝓝 (cdfI μ q)) :=
        (continuousWithinAt_Ici_cdfI μ q).mono Set.Ioi_subset_Ici_self
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hq_def : sInf {x : I | (u : ℝ) ≤ cdfI μ x} < y := by
        rwa [← quantileI_of_pos μ hu]
      obtain ⟨z, hz, hzy⟩ := sInf_lt_iff.1 hq_def
      exact hz.trans (monotone_cdfI μ hzy.le)

/-- Galois connection between `quantileI μ` and `cdfI μ` for all positive levels `0 < u` in `I`. -/
theorem quantileI_le_iff (μ : ProbabilityMeasure I) {u x : I} (hu : 0 < u) :
    quantileI μ u ≤ x ↔ (u : ℝ) ≤ cdfI μ x :=
  ⟨fun h ↦ (le_cdfI_quantileI μ u).trans (monotone_cdfI μ h),
    fun h ↦ by rw [quantileI_of_pos μ hu]; exact sInf_le h⟩

/-- The quantile function `quantileI μ` is Borel measurable on `I`. -/
theorem measurable_quantileI (μ : ProbabilityMeasure I) : Measurable (quantileI μ) :=
  (monotone_quantileI μ).measurable

/-- Inverse transform sampling on `I`: pushing `unitLebesgue` forward along `quantileI μ` recovers
`μ`. -/
theorem map_quantileI_unitLebesgue (μ : ProbabilityMeasure I) :
    unitLebesgue.map (quantileI μ) = μ := by
  let μR : Measure ℝ := (μ : Measure I).map Subtype.val
  apply ProbabilityMeasure.toMeasure_injective
  apply unitInterval.measurableEmbedding_coe.map_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_unitLebesgue,
    Measure.map_map measurable_subtype_coe (measurable_quantileI μ)]
  have hae : (Subtype.val ∘ quantileI μ) =ᵐ[(volume : Measure I)] (μR.quantile ∘ Subtype.val) := by
    filter_upwards [Measure.ae_ne (volume : Measure I) (0 : I)] with u hu
    exact coe_quantileI_eq_quantile_map μ (lt_of_le_of_ne bot_le hu.symm)
  rw [Measure.map_congr hae, ← Measure.map_map (Measure.measurable_quantile μR)
    measurable_subtype_coe, unitInterval.measurePreserving_coe.map_eq,
    ← restrict_Ioo_eq_restrict_Icc, Measure.map_quantile_volume_Ioo]

/-- Two probability measures on `I` whose quantile functions agree on the open interval `(0, 1)`
are equal. -/
theorem eq_of_quantileI_eq_on_Ioo {μ ν : ProbabilityMeasure I}
    (h : ∀ u : I, 0 < u → u < 1 → quantileI μ u = quantileI ν u) : μ = ν := by
  rw [← map_quantileI_unitLebesgue μ, ← map_quantileI_unitLebesgue ν]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, coe_unitLebesgue]
  refine Measure.map_congr ?_
  filter_upwards [Measure.ae_ne (volume : Measure I) (0 : I),
    Measure.ae_ne (volume : Measure I) (1 : I)] with u hu0 hu1
  exact h u (lt_of_le_of_ne bot_le hu0.symm) (lt_of_le_of_ne u.2.2 hu1)

@[simp, grind =]
theorem quantileI_unitLebesgue (u : I) : quantileI unitLebesgue u = u := by
  rcases eq_or_lt_of_le (bot_le : (0 : I) ≤ u) with rfl | hu
  · have hpos : ∀ v : Set.Ioi (0 : I), quantileI unitLebesgue v.1 = v.1 := fun ⟨v, hv⟩ ↦ by
      refine le_antisymm ((quantileI_le_iff unitLebesgue hv).2 (by simp)) ?_
      simpa using (quantileI_le_iff unitLebesgue hv).1 le_rfl
    have htend : Tendsto (quantileI unitLebesgue) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_id.mono_left nhdsWithin_le_nhds |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (hpos ⟨v, hv⟩).symm
    have hne : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    exact tendsto_nhds_unique (tendsto_quantileI_nhdsGT_zero unitLebesgue) htend
  · refine le_antisymm ((quantileI_le_iff unitLebesgue hu).2 (by simp)) ?_
    simpa using (quantileI_le_iff unitLebesgue hu).1 le_rfl

@[simp]
theorem cdfI_quantileI (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (u : I) :
    cdfI μ (quantileI μ u) = (u : ℝ) := by
  have : NullSingletonClass ((μ : Measure I).map Subtype.val) := nullSingletonClass_map_coe'
  have hIoo : ∀ v : I, 0 < v → v < 1 → cdfI μ (quantileI μ v) = (v : ℝ) := by
    intro v hv0 hv1
    rw [cdfI_eq_cdf_map, coe_quantileI_eq_quantile_map μ hv0]
    exact Measure.cdf_quantile_of_noAtoms _
      (unitInterval.coe_pos.2 hv0) (unitInterval.coe_lt_one.2 hv1)
  rcases eq_or_lt_of_le (bot_le : (0 : I) ≤ u) with rfl | hu0
  · have hne : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    have htend1 : Tendsto (fun v : I ↦ cdfI μ (quantileI μ v)) (𝓝[>] 0)
        (𝓝 (cdfI μ (quantileI μ 0))) :=
      ((continuous_cdfI μ).tendsto _).comp (tendsto_quantileI_nhdsGT_zero μ)
    have htend2 : Tendsto (fun v : I ↦ cdfI μ (quantileI μ v)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      refine (continuous_subtype_val.tendsto (0 : I) |>.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : I) < 1)] with v hv
      exact (hIoo v hv.1 hv.2).symm
    exact tendsto_nhds_unique htend1 htend2
  · rcases eq_or_lt_of_le (u.2.2 : (u : ℝ) ≤ 1) with hu1 | hu1
    · have hu_eq : u = 1 := Subtype.ext hu1
      subst hu_eq
      exact le_antisymm (cdfI_le_one μ _) (le_cdfI_quantileI μ 1)
    · exact hIoo u hu0 (Subtype.coe_lt_coe.1 hu1)

/-- For an atomless probability measure `μ` on `I`, evaluating `leftCdfI μ` at `quantileI μ u`
recovers `u` across all of `I`. -/
theorem leftCdfI_quantileI (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (u : I) :
    leftCdfI μ (quantileI μ u) = (u : ℝ) := by
  rw [leftCdfI_eq_cdfI, cdfI_quantileI]

private lemma integral_unitInterval_eq_intervalIntegral {f : I → ℝ} (hf : Measurable f) :
    ∫ u : I, f u ∂(volume : Measure I) =
      ∫ u in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one u) := by
  rw [intervalIntegral.integral_of_le zero_le_one,
  restrict_Ioc_eq_restrict_Icc,
    ← unitInterval.measurePreserving_coe.map_eq,
    integral_map (f := fun u : ℝ ↦ f (Set.projIcc 0 1 zero_le_one u))
      measurable_subtype_coe.aemeasurable
      (hf.comp continuous_projIcc.measurable).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Set.projIcc_val]

/-- One-dimensional quantile representation of the `1`-Wasserstein distance on `I`:
`d_W(μ, ν) = ∫_I |Q_μ(u) - Q_ν(u)| du`. -/
theorem wassersteinDistI_eq_integral_abs_quantileI (μ ν : ProbabilityMeasure I) :
    wassersteinDistI μ ν =
      ∫ u : I, |(quantileI μ u : ℝ) - (quantileI ν u : ℝ)| ∂(volume : Measure I) := by
  let μR : Measure ℝ := (μ : Measure I).map Subtype.val
  let νR : Measure ℝ := (ν : Measure I).map Subtype.val
  let g : I → ℝ := fun u ↦ |(quantileI μ u : ℝ) - (quantileI ν u : ℝ)|
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp
      ((measurable_subtype_coe.comp (measurable_quantileI μ)).sub
        (measurable_subtype_coe.comp (measurable_quantileI ν)))
  have hg_int : Integrable g (volume : Measure I) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact dist_unitInterval_le_one (quantileI μ u) (quantileI ν u))
  have hW := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
    (p := 1) le_rfl μR νR
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hW
  have hqm : Measurable fun t : ℝ ↦ ‖μR.quantile t - νR.quantile t‖ₑ := by
    have h1 := Measure.measurable_quantile μR
    have h2 := Measure.measurable_quantile νR
    exact (h1.sub h2).eNorm
  rw [restrict_Ioo_eq_restrict_Icc, ←
  unitInterval.measurePreserving_coe.map_eq,
    lintegral_map (f := fun t : ℝ ↦ ‖μR.quantile t - νR.quantile t‖ₑ) hqm
      measurable_subtype_coe] at hW
  have hae : (fun u : I ↦ ‖μR.quantile (u : ℝ) - νR.quantile (u : ℝ)‖ₑ) =ᵐ[(volume : Measure I)]
      (fun u : I ↦ ENNReal.ofReal (g u)) := by
    filter_upwards [Measure.ae_ne (volume : Measure I) (0 : I)] with u hu
    have hu_pos : (0 : I) < u := lt_of_le_of_ne bot_le hu.symm
    rw [← coe_quantileI_eq_quantile_map μ hu_pos, ← coe_quantileI_eq_quantile_map ν hu_pos,
      Real.eNorm_eq_ofReal_abs]
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun _ ↦ abs_nonneg _)] at hW
  rw [wassersteinDistI_eq_toReal_wassersteinEDist, ← wassersteinEDist_map_coe, hW,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- Interval-integral form of the one-dimensional quantile representation of `wassersteinDistI`
over `[0, 1]`. -/
theorem wassersteinDistI_eq_intervalIntegral_abs_quantileI (μ ν : ProbabilityMeasure I) :
    wassersteinDistI μ ν =
      ∫ u in (0 : ℝ)..1,
        |(quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ) -
          (quantileI ν (Set.projIcc 0 1 zero_le_one u) : ℝ)| := by
  rw [wassersteinDistI_eq_integral_abs_quantileI]
  exact integral_unitInterval_eq_intervalIntegral
    (continuous_abs.measurable.comp
      ((measurable_subtype_coe.comp (measurable_quantileI μ)).sub
        (measurable_subtype_coe.comp (measurable_quantileI ν))))

/-- For every non-decreasing left-continuous map `T : I → I`, every probability measure `μ` on `I`,
and every positive level `0 < u` in `I`, the quantile function commutes with pushforward along `T`:
`Q_{T_* μ}(u) = T(Q_μ(u))`. -/
theorem quantileI_map_of_monotone_of_leftContinuous {T : I → I} (hmono : Monotone T)
    (hleft : ∀ x : I, ContinuousWithinAt T (Set.Iic x) x) (μ : ProbabilityMeasure I)
    {u : I} (hu : 0 < u) :
    quantileI (μ.map T) u = T (quantileI μ u) := by
  let ν : ProbabilityMeasure I := μ.map T
  have hcdf_ν : ∀ y : I, cdfI ν y = (μ : Measure I).real (T ⁻¹' Set.Iic y) := fun y ↦ by
    rw [cdfI_def, ProbabilityMeasure.toMeasure_map,
      map_measureReal_apply hmono.measurable measurableSet_Iic]
  apply le_antisymm
  · rw [quantileI_le_iff ν hu, hcdf_ν]
    exact (le_cdfI_quantileI μ u).trans (measureReal_mono fun x hx ↦ hmono hx)
  · set q := quantileI ν u
    let A : Set I := T ⁻¹' Set.Iic q
    have hA_ne : A.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : cdfI ν q = 0 := by
        rw [hcdf_ν]
        change (μ : Measure I).real A = 0
        rw [hempty, measureReal_empty]
      exact (not_le_of_gt (unitInterval.coe_pos.2 hu)) ((le_cdfI_quantileI ν u).trans_eq h0)
    let α : I := sSup A
    have hα_cl : α ∈ closure A := (isLUB_sSup A).mem_closure hA_ne
    have hne : (𝓝[A] α).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hα_cl
    have hTA : Tendsto T (𝓝[A] α) (𝓝 (T α)) := (hleft α).mono fun x hx ↦ le_sSup hx
    have hTα : T α ≤ q := le_of_tendsto hTA (eventually_nhdsWithin_of_forall fun x hx ↦ hx)
    have hA_eq : A = Set.Iic α := by
      ext x
      exact ⟨fun hx ↦ le_sSup hx, fun hx ↦ (hmono hx).trans hTα⟩
    have hu_α : (u : ℝ) ≤ cdfI μ α := by
      rw [cdfI_def, ← hA_eq, ← hcdf_ν]
      exact le_cdfI_quantileI ν u
    exact (hmono ((quantileI_le_iff μ hu).2 hu_α)).trans hTα

/-- Specialization of `quantileI_map_of_monotone_of_leftContinuous` to interior levels
`u ∈ (0, 1)`. -/
theorem quantileI_map_of_monotone_of_leftContinuous_Ioo {T : I → I} (hmono : Monotone T)
    (hleft : ∀ x : I, ContinuousWithinAt T (Set.Iic x) x) (μ : ProbabilityMeasure I)
    {u : I} (hu : u ∈ Set.Ioo (0 : I) 1) :
    quantileI (μ.map T) u = T (quantileI μ u) :=
  quantileI_map_of_monotone_of_leftContinuous hmono hleft μ hu.1

/-- For every non-decreasing continuous map `T : I → I`, every probability measure `μ` on `I`, and
every level `u : I` (including `u = 0` and `u = 1`), `Q_{T_* μ}(u) = T(Q_μ(u))`. -/
theorem quantileI_map_of_monotone_of_continuous {T : I → I} (hmono : Monotone T)
    (hcont : Continuous T) (μ : ProbabilityMeasure I) (u : I) :
    quantileI (μ.map T) u = T (quantileI μ u) := by
  rcases eq_or_lt_of_le (bot_le : (0 : I) ≤ u) with rfl | hu
  · have hne : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    have htend1 := tendsto_quantileI_nhdsGT_zero (μ.map T)
    have htend2 : Tendsto (fun v : I ↦ quantileI (μ.map T) v) (𝓝[>] 0)
        (𝓝 (T (quantileI μ 0))) := by
      refine ((hcont.tendsto _).comp (tendsto_quantileI_nhdsGT_zero μ)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (quantileI_map_of_monotone_of_leftContinuous hmono
        (fun x ↦ hcont.continuousAt.continuousWithinAt) μ hv).symm
    exact tendsto_nhds_unique htend1 htend2
  · exact quantileI_map_of_monotone_of_leftContinuous hmono
      (fun x ↦ hcont.continuousAt.continuousWithinAt) μ hu

/-! ### 4. Empirical Probability Measures on `I` and Ordered Quantile / Wasserstein Formulas -/

/-- The empirical probability measure `(1 / N) ∑_{i=0}^{N-1} δ_{x_i}` on `I` associated with an
`N`-particle configuration `x : Fin N → I` (`N ≥ 1`). -/
noncomputable def empiricalProbMeasure {N : ℕ} [NeZero N] (x : Fin N → I) :
    ProbabilityMeasure I :=
  ⟨(N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i),
    ⟨by
      simp only [smul_apply, sum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N)⟩⟩

theorem empiricalProbMeasure_def {N : ℕ} [NeZero N] (x : Fin N → I) :
    (empiricalProbMeasure x : Measure I) = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i) :=
  (rfl)

@[simp, grind =]
theorem coe_empiricalProbMeasure {N : ℕ} [NeZero N] (x : Fin N → I) :
    (empiricalProbMeasure x : Measure I) = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i) :=
  (rfl)

@[simp]
theorem empiricalProbMeasure_map {N : ℕ} [NeZero N] {f : I → I} (hf : Measurable f)
    (x : Fin N → I) :
    (empiricalProbMeasure x).map f = empiricalProbMeasure (f ∘ x) := by
  ext s hs
  simp only [ProbabilityMeasure.toMeasure_map, coe_empiricalProbMeasure,
    Measure.map_apply hf hs, smul_apply, sum_apply, Measure.dirac_apply' _ (hf hs),
    Measure.dirac_apply' _ hs, Function.comp_apply]
  rfl

@[simp]
theorem empiricalProbMeasure_comp_equiv {N : ℕ} [NeZero N] (e : Fin N ≃ Fin N)
    (x : Fin N → I) :
    empiricalProbMeasure (x ∘ e) = empiricalProbMeasure x := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [coe_empiricalProbMeasure, Function.comp_apply]
  rw [Equiv.sum_comp e fun i ↦ Measure.dirac (x i)]

private lemma cdfI_empiricalProbMeasure {N : ℕ} [NeZero N] (x : Fin N → I) (z : I) :
    cdfI (empiricalProbMeasure x) z =
      ((Finset.univ.filter (fun j : Fin N ↦ x j ≤ z)).card : ℝ) / N := by
  rw [cdfI_def, coe_empiricalProbMeasure, measureReal_def]
  simp only [smul_apply, sum_apply, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_apply, Set.mem_Iic, Pi.one_apply, Finset.sum_boole, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The left cumulative distribution function of an empirical measure counts the fraction of
particles strictly to the left of `z`. -/
theorem leftCdfI_empiricalProbMeasure {N : ℕ} [NeZero N] (x : Fin N → I) (z : I) :
    leftCdfI (empiricalProbMeasure x) z =
      ((Finset.univ.filter (fun j : Fin N ↦ x j < z)).card : ℝ) / N := by
  rw [leftCdfI_def, coe_empiricalProbMeasure, measureReal_def]
  simp only [smul_apply, sum_apply, Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_apply, Set.mem_Iio, Pi.one_apply, Finset.sum_boole, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- For a strictly increasing `N`-particle configuration `x`, the left cumulative distribution
function of its empirical measure at `x i` equals `i / N`. -/
theorem leftCdfI_empiricalProbMeasure_apply_of_strictMono {N : ℕ} [NeZero N] {x : Fin N → I}
    (hx : StrictMono x) (i : Fin N) :
    leftCdfI (empiricalProbMeasure x) (x i) = (i : ℝ) / N := by
  rw [leftCdfI_empiricalProbMeasure]
  have hfilter : Finset.univ.filter (fun j : Fin N ↦ x j < x i) = Finset.Iio i := by
    ext j
    simp [hx.lt_iff_lt]
  rw [hfilter, Fin.card_Iio]

/-- For a monotone `N`-particle configuration `x`, the quantile of `empiricalProbMeasure x` on the
half-open interval `(i / N, (i + 1) / N]` is `x i`. -/
theorem quantileI_empiricalProbMeasure_of_monotone {N : ℕ} [NeZero N] {x : Fin N → I}
    (hx : Monotone x) (i : Fin N) {u : I} (hu_lo : (i : ℝ) / N < (u : ℝ))
    (hu_hi : (u : ℝ) ≤ ((i : ℝ) + 1) / N) :
    quantileI (empiricalProbMeasure x) u = x i := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hu_pos : (0 : I) < u :=
    unitInterval.coe_pos.1 ((div_nonneg (Nat.cast_nonneg _) hN_pos.le).trans_lt hu_lo)
  apply le_antisymm
  · rw [quantileI_le_iff _ hu_pos, cdfI_empiricalProbMeasure]
    refine hu_hi.trans ?_
    gcongr
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin N ↦ x j ≤ x i) := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx hj⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact_mod_cast hcard
  · rw [quantileI_of_pos _ hu_pos]
    refine le_sInf fun y hy ↦ le_of_not_gt fun hy_lt ↦ ?_
    rw [Set.mem_ofPred_eq, cdfI_empiricalProbMeasure] at hy
    have hsub : Finset.univ.filter (fun j : Fin N ↦ x j ≤ y) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact (not_le_of_gt hy_lt) ((hx (not_lt.1 hji)).trans hj.2)
    have hcard : ((Finset.univ.filter (fun j : Fin N ↦ x j ≤ y)).card : ℝ) ≤ (i : ℝ) := by
      have hc := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
      exact_mod_cast hc
    exact (not_lt_of_ge hy) ((div_le_div_of_nonneg_right hcard hN_pos.le).trans_lt hu_lo)

private lemma quantileI_empiricalProbMeasure_projIcc_of_mem_Ioc {N : ℕ} [NeZero N]
    {x : Fin N → I} (hx : Monotone x) (i : Fin N) {u : ℝ}
    (hu : u ∈ Set.Ioc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :
    quantileI (empiricalProbMeasure x) (Set.projIcc 0 1 zero_le_one u) = x i := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hN_pos.le).trans hu.1.le, hu.2.trans ?_⟩
    rw [div_le_one hN_pos]
    exact_mod_cast Nat.succ_le_of_lt i.2
  have hproj : (Set.projIcc 0 1 zero_le_one u : ℝ) = u := by
    rw [Set.projIcc_of_mem zero_le_one hu_mem]
  exact quantileI_empiricalProbMeasure_of_monotone hx i
    (by rw [hproj]; exact hu.1) (by rw [hproj]; exact hu.2)

/-- Piece-by-piece interval-integral decomposition of the `1`-Wasserstein distance between an
ordered empirical probability measure and an arbitrary probability measure `μ` on `I`. -/
theorem wassersteinDistI_empiricalProbMeasure_left_of_monotone {N : ℕ} [NeZero N]
    {x : Fin N → I} (hx : Monotone x) (μ : ProbabilityMeasure I) :
    wassersteinDistI (empiricalProbMeasure x) μ =
      ∑ i : Fin N, ∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N),
        |(x i : ℝ) - (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)| := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  let G : ℝ → ℝ := fun u ↦
    |(quantileI (empiricalProbMeasure x) (Set.projIcc 0 1 zero_le_one u) : ℝ) -
      (quantileI μ (Set.projIcc 0 1 zero_le_one u) : ℝ)|
  have hG_meas : Measurable G :=
    continuous_abs.measurable.comp
      ((measurable_subtype_coe.comp
          ((measurable_quantileI _).comp continuous_projIcc.measurable)).sub
        (measurable_subtype_coe.comp
          ((measurable_quantileI μ).comp continuous_projIcc.measurable)))
  have hG_bound : ∀ a b : ℝ, IntegrableOn G (Set.Ioc a b) volume := fun _ _ ↦
    IntegrableOn.of_bound measure_Ioc_lt_top hG_meas.aestronglyMeasurable 1
      (.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact dist_unitInterval_le_one _ _)
  rw [wassersteinDistI_eq_intervalIntegral_abs_quantileI]
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) / N) (n := N) (f := G) (μ := volume)
    (fun k _ ↦ ⟨hG_bound _ _, hG_bound _ _⟩)
  simp only [Nat.cast_zero, zero_div, div_self hN_ne, Nat.cast_add, Nat.cast_one] at hsplit
  rw [← hsplit, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hN_pos.le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  dsimp only [G]
  rw [quantileI_empiricalProbMeasure_projIcc_of_mem_Ioc hx i hu]

/-- The `1`-Wasserstein distance between the empirical probability measures of two monotone
`N`-particle configurations `x, y : Fin N → I` is `(1 / N) ∑_{i=0}^{N-1} |x_i - y_i|`. -/
theorem wassersteinDistI_empiricalProbMeasure_of_monotone {N : ℕ} [NeZero N]
    {x y : Fin N → I} (hx : Monotone x) (hy : Monotone y) :
    wassersteinDistI (empiricalProbMeasure x) (empiricalProbMeasure y) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, |(x i : ℝ) - (y i : ℝ)| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [wassersteinDistI_empiricalProbMeasure_left_of_monotone hx (empiricalProbMeasure y),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hpiece : ∫ u in ((i : ℝ) / N)..(((i : ℝ) + 1) / N),
      |(x i : ℝ) - (quantileI (empiricalProbMeasure y) (Set.projIcc 0 1 zero_le_one u) : ℝ)| =
        ∫ _ in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), |(x i : ℝ) - (y i : ℝ)| := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [quantileI_empiricalProbMeasure_projIcc_of_mem_Ioc hy i hu]
  rw [hpiece, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  ring

end Papers.arxiv_2609_28664
