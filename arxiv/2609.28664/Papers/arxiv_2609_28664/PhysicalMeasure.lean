module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Castorrini, Stefano Galatolo, and Matteo Tanzi, "Repulsive Mean-Field Couplings and
Self-Consistent Transfer Operators", arXiv:2609.28664 (v1), https://arxiv.org/abs/2609.28664.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_28664.QuantileEquilibrium
public import Papers.arxiv_2609_28664.RepulsiveCoupling

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

/-!
# Physical Invariant Measure, Continuous Extension, and Uniqueness

This module establishes the existence, uniqueness, global exponential convergence, and
non-uniqueness among general invariant measures for the self-consistent transfer operator
$\mathcal{L}(\mu) = (T \circ g_{\varepsilon, \mu})_* \mu$ associated with a strictly increasing
$C^1$ contraction $T : I \to I$ ($0 < T' \le \lambda^{-1}$, $\lambda > 1$) and repulsive coupling
strength $\varepsilon \in (0, 1)$ on the compact unit interval $I = [0, 1]$ (`arXiv:2609.28664v1`).

We define physical invariant measures (`IsPhysicalInvariantMeasure`) as invariant measures
attracting every absolutely continuous initial distribution `μ₀ ∈ acProbMeasures` under weak
convergence of iterates. We construct the explicit continuous extension
$\overline{\mathcal{L}}(\mu) = (u \mapsto T((1 - \varepsilon) Q_\mu(u) + \varepsilon u))_* m$
(`extSelfConsistentTransfer`) across all probability measures on `I`, prove that it agrees with
$\mathcal{L}$ on atomless measures and contracts the `1`-Wasserstein metric globally at rate
$\sigma_\varepsilon = \lambda^{-1}(1 - \varepsilon) < 1$, and apply Banach's fixed-point theorem
on the complete Wasserstein space to obtain a unique attracting limit $\overline{\mu}^\varepsilon$
(`attractingLimitMeasure`).

Using the quantile characterization of `physicalMeasure`, we show that `physicalMeasure T ε` is
the unique atomless invariant measure of $\mathcal{L}$ and coincides with `attractingLimitMeasure`,
whereas the Dirac mass $\delta_{a_\varepsilon}$ (`atomicEquilibriumMeasure`) at the atomic fixed
point $a_\varepsilon = T((1 - \varepsilon) a_\varepsilon)$ is an additional invariant measure that
is not physical. Consequently, `physicalMeasure T ε` is the unique physical invariant measure of
$\mathcal{L}$, attracting every initial measure in `acProbMeasures` exponentially fast in
`wassersteinDistI` and weakly.

## Main declarations

- `Papers.arxiv_2609_28664.IsPhysicalInvariantMeasure`,
  `Papers.arxiv_2609_28664.isPhysicalInvariantMeasure_def`,
  `Papers.arxiv_2609_28664.isPhysicalInvariantMeasure_iff`: predicate for physical invariant
  probability
  measures attracting `acProbMeasures`.
- `Papers.arxiv_2609_28664.extSelfConsistentTransfer`,
  `Papers.arxiv_2609_28664.extSelfConsistentTransfer_def`,
  `Papers.arxiv_2609_28664.coe_extSelfConsistentTransfer`,
  `Papers.arxiv_2609_28664.extSelfConsistentTransfer_eq_of_noAtoms`,
  `Papers.arxiv_2609_28664.extSelfConsistentTransfer_eq_of_mem_acProbMeasures`,
  `Papers.arxiv_2609_28664.wassersteinDistI_extSelfConsistentTransfer_le`,
  `Papers.arxiv_2609_28664.continuous_extSelfConsistentTransfer`,
  `Papers.arxiv_2609_28664.exists_unique_continuous_extension_selfConsistentTransfer`: continuous
  extension
  $\overline{\mathcal{L}}$ on `ProbabilityMeasure I` and its global $\sigma_\varepsilon$
  contraction.
- `Papers.arxiv_2609_28664.attractingLimitMeasure`,
  `Papers.arxiv_2609_28664.attractingLimitMeasure_def`,
  `Papers.arxiv_2609_28664.exists_unique_extSelfConsistentTransfer_fixedPoint`,
  `Papers.arxiv_2609_28664.extSelfConsistentTransfer_attractingLimitMeasure`,
  `Papers.arxiv_2609_28664.eq_attractingLimitMeasure_of_fixedPoint`,
  `Papers.arxiv_2609_28664.iterate_extSelfConsistentTransfer_eq`,
  `Papers.arxiv_2609_28664.wassersteinDistI_iterate_attractingLimitMeasure_le`,
  `Papers.arxiv_2609_28664.tendsto_wassersteinDistI_attractingLimitMeasure`,
  `Papers.arxiv_2609_28664.tendsto_attractingLimitMeasure`: unique fixed point
  $\overline{\mu}^\varepsilon$
  and exponential convergence of iterates starting in `acProbMeasures`.
- `Papers.arxiv_2609_28664.selfConsistentTransfer_physicalMeasure`,
  `Papers.arxiv_2609_28664.eq_physicalMeasure_of_noAtoms_of_fixedPoint`,
  `Papers.arxiv_2609_28664.exists_unique_noAtoms_selfConsistentTransfer_fixedPoint`,
  `Papers.arxiv_2609_28664.physicalMeasure_eq_attractingLimitMeasure`: invariance, uniqueness
  among atomless
  invariant measures, and identification $\mu^\varepsilon = \overline{\mu}^\varepsilon$.
- `Papers.arxiv_2609_28664.atomicEquilibriumMeasure`,
  `Papers.arxiv_2609_28664.atomicEquilibriumMeasure_def`,
  `Papers.arxiv_2609_28664.coe_atomicEquilibriumMeasure`,
  `Papers.arxiv_2609_28664.leftCdfI_atomicEquilibriumMeasure_self`,
  `Papers.arxiv_2609_28664.repulsiveCoupling_atomicEquilibriumMeasure_self`,
  `Papers.arxiv_2609_28664.coe_repulsiveCoupling_atomicEquilibriumMeasure_self`,
  `Papers.arxiv_2609_28664.selfConsistentTransfer_atomicEquilibriumMeasure`,
  `Papers.arxiv_2609_28664.atomicEquilibriumMeasure_ne_physicalMeasure`,
  `Papers.arxiv_2609_28664.not_isPhysicalInvariantMeasure_atomicEquilibriumMeasure`: coexistence
  of the
  non-physical atomic invariant measure $\delta_{a_\varepsilon}$.
- `Papers.arxiv_2609_28664.isPhysicalInvariantMeasure_physicalMeasure`,
  `Papers.arxiv_2609_28664.eq_physicalMeasure_of_isPhysicalInvariantMeasure`,
  `Papers.arxiv_2609_28664.exists_unique_isPhysicalInvariantMeasure`,
  `Papers.arxiv_2609_28664.wassersteinDistI_iterate_selfConsistentTransfer_le`,
  `Papers.arxiv_2609_28664.tendsto_wassersteinDistI_iterate_selfConsistentTransfer`,
  `Papers.arxiv_2609_28664.tendsto_iterate_selfConsistentTransfer`,
  `Papers.arxiv_2609_28664.exists_unique_isPhysicalInvariantMeasure_quadContraction`: existence,
  uniqueness,
  and exponential convergence to the physical invariant measure, instantiated on
  `Papers.arxiv_2609_28664.quadContraction`.

## Source correspondence

Corresponds to `selfrep8.tex` (`arXiv:2609.28664v1`):
- Section 3.3 (`\label{def:physical}`, lines 440--449):
  `Papers.arxiv_2609_28664.IsPhysicalInvariantMeasure`.
- Section 3.3 (`\label{thm:main-physical}`, lines 451--471, and proof at lines 1023--1048):
  `Papers.arxiv_2609_28664.isPhysicalInvariantMeasure_physicalMeasure`,
  `Papers.arxiv_2609_28664.eq_physicalMeasure_of_isPhysicalInvariantMeasure`,
  `Papers.arxiv_2609_28664.exists_unique_isPhysicalInvariantMeasure`,
  `Papers.arxiv_2609_28664.wassersteinDistI_iterate_selfConsistentTransfer_le`,
  `Papers.arxiv_2609_28664.tendsto_wassersteinDistI_iterate_selfConsistentTransfer`,
  `Papers.arxiv_2609_28664.tendsto_iterate_selfConsistentTransfer`.
- Section 3.3 (`\label{lem:self}`, lines 501--555):
  `Papers.arxiv_2609_28664.extSelfConsistentTransfer`,
  `Papers.arxiv_2609_28664.attractingLimitMeasure`,
  `Papers.arxiv_2609_28664.exists_unique_continuous_extension_selfConsistentTransfer`,
  `Papers.arxiv_2609_28664.exists_unique_extSelfConsistentTransfer_fixedPoint`,
  `Papers.arxiv_2609_28664.wassersteinDistI_iterate_attractingLimitMeasure_le`,
  `Papers.arxiv_2609_28664.tendsto_attractingLimitMeasure`.
- Section 3.4 (`\label{cor:corunique}`, lines 718--802):
  `Papers.arxiv_2609_28664.selfConsistentTransfer_physicalMeasure`,
  `Papers.arxiv_2609_28664.eq_physicalMeasure_of_noAtoms_of_fixedPoint`,
  `Papers.arxiv_2609_28664.exists_unique_noAtoms_selfConsistentTransfer_fixedPoint`,
  `Papers.arxiv_2609_28664.physicalMeasure_eq_attractingLimitMeasure`.
- Section 3.4 (`\label{rmk:nonunique}`, lines 804--845):
  `Papers.arxiv_2609_28664.atomicEquilibriumMeasure`,
  `Papers.arxiv_2609_28664.leftCdfI_atomicEquilibriumMeasure_self`,
  `Papers.arxiv_2609_28664.repulsiveCoupling_atomicEquilibriumMeasure_self`,
  `Papers.arxiv_2609_28664.selfConsistentTransfer_atomicEquilibriumMeasure`,
  `Papers.arxiv_2609_28664.atomicEquilibriumMeasure_ne_physicalMeasure`,
  `Papers.arxiv_2609_28664.not_isPhysicalInvariantMeasure_atomicEquilibriumMeasure`.
-/

public section

namespace Papers.arxiv_2609_28664

open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal NNReal Topology

/-! ### 1. Physical Invariant Measures -/

/-- A probability measure `μ` on `I` is a physical invariant measure for
`selfConsistentTransfer T ε` if it is invariant under `selfConsistentTransfer T ε` and every
iterate sequence starting at a Lebesgue-absolutely-continuous probability measure
`μ₀ ∈ acProbMeasures` converges weakly to `μ`. -/
def IsPhysicalInvariantMeasure (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) : Prop :=
  selfConsistentTransfer T ε μ = μ ∧
    ∀ μ₀ ∈ acProbMeasures,
      Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] μ₀) Filter.atTop (nhds μ)

/-- Definitional unfolding of `IsPhysicalInvariantMeasure`. -/
theorem isPhysicalInvariantMeasure_def (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) :
    IsPhysicalInvariantMeasure T ε μ =
      (selfConsistentTransfer T ε μ = μ ∧
        ∀ μ₀ ∈ acProbMeasures,
          Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] μ₀) Filter.atTop (nhds μ)) := by
  rfl

/-- Characterization of `IsPhysicalInvariantMeasure` as invariance and attraction of all
Lebesgue-absolutely-continuous initial distributions. -/
@[simp, grind =]
theorem isPhysicalInvariantMeasure_iff (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) :
    IsPhysicalInvariantMeasure T ε μ ↔
      selfConsistentTransfer T ε μ = μ ∧
        ∀ μ₀ ∈ acProbMeasures,
          Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] μ₀) Filter.atTop (nhds μ) := by
  rfl

/-! ### 2. Continuous Extension and Global Contraction -/

/-- Explicit continuous extension `Lbar(μ) = (u ↦ T((1 - ε) * Q_μ(u) + ε * u))_* m` of the
self-consistent transfer operator across all probability measures on `I`. -/
noncomputable def extSelfConsistentTransfer (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) :
    ProbabilityMeasure I :=
  unitLebesgue.map (fun u : I ↦ T (unitIntervalMix ε (quantileI μ u) u))

/-- Definitional unfolding of `extSelfConsistentTransfer`. -/
theorem extSelfConsistentTransfer_def (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) :
    extSelfConsistentTransfer T ε μ =
      unitLebesgue.map (fun u : I ↦ T (unitIntervalMix ε (quantileI μ u) u)) := by
  rfl

/-- Underlying `Measure I` of `extSelfConsistentTransfer T ε μ` as the pushforward of Lebesgue
measure on `I`. -/
@[simp, grind =]
theorem coe_extSelfConsistentTransfer (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) :
    (extSelfConsistentTransfer T ε μ : Measure I) =
      (volume : Measure I).map (fun u : I ↦ T (unitIntervalMix ε (quantileI μ u) u)) := by
  rw [extSelfConsistentTransfer_def, ProbabilityMeasure.toMeasure_map, coe_unitLebesgue]

section ExtAgreement

variable {T : I → I} {ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))

include hT_c1 in
/-- For a $C^1$ self-map `T : I → I`, `extSelfConsistentTransfer T ε` agrees with
`selfConsistentTransfer T ε` on every atomless probability measure `μ`. -/
theorem extSelfConsistentTransfer_eq_of_noAtoms {μ : ProbabilityMeasure I}
    [NullSingletonClass (μ : Measure I)] :
    extSelfConsistentTransfer T ε μ = selfConsistentTransfer T ε μ := by
  have hμ : (μ : Measure I) = (volume : Measure I).map (quantileI μ) := by
    rw [← coe_unitLebesgue, ← ProbabilityMeasure.toMeasure_map, map_quantileI_unitLebesgue]
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_extSelfConsistentTransfer, coe_selfConsistentTransfer]
  calc
    (volume : Measure I).map (fun u : I ↦ T (unitIntervalMix ε (quantileI μ u) u))
        = (volume : Measure I).map ((T ∘ repulsiveCoupling ε μ) ∘ quantileI μ) := by
          congr 1
          ext u
          simp only [Function.comp_apply, repulsiveCoupling_quantileI_of_noAtoms]
    _ = ((volume : Measure I).map (quantileI μ)).map (T ∘ repulsiveCoupling ε μ) :=
          (Measure.map_map
            ((measurable_of_c1_unitInterval hT_c1).comp (measurable_repulsiveCoupling ε μ))
            (measurable_quantileI μ)).symm
    _ = (μ : Measure I).map (T ∘ repulsiveCoupling ε μ) := by rw [← hμ]

include hT_c1 in
/-- For a $C^1$ self-map `T : I → I`, `extSelfConsistentTransfer T ε` agrees with
`selfConsistentTransfer T ε` on `acProbMeasures`. -/
theorem extSelfConsistentTransfer_eq_of_mem_acProbMeasures {μ : ProbabilityMeasure I}
    (hμ : μ ∈ acProbMeasures) :
    extSelfConsistentTransfer T ε μ = selfConsistentTransfer T ε μ := by
  have : NullSingletonClass (μ : Measure I) := noAtoms_of_mem_acProbMeasures hμ
  exact extSelfConsistentTransfer_eq_of_noAtoms hT_c1

end ExtAgreement

section ExtContraction

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

private lemma measurable_extTransferMap
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (ε : ℝ) (μ : ProbabilityMeasure I) :
    Measurable (fun u : I ↦ T (unitIntervalMix ε (quantileI μ u) u)) :=
  (measurable_of_c1_unitInterval hT_c1).comp
    ((continuous_unitIntervalMix ε).measurable.comp ((measurable_quantileI μ).prodMk measurable_id))

include hT_c1 hT_pos hT_le hε in
/-- Global `1`-Wasserstein contraction estimate for `extSelfConsistentTransfer T ε` across all
pairs of probability measures on `I`. -/
theorem wassersteinDistI_extSelfConsistentTransfer_le (μ ν : ProbabilityMeasure I) :
    wassersteinDistI (extSelfConsistentTransfer T ε μ) (extSelfConsistentTransfer T ε ν) ≤
      stoContractionRate lam ε * wassersteinDistI μ ν := by
  let fμ : I → I := fun u ↦ T (unitIntervalMix ε (quantileI μ u) u)
  let fν : I → I := fun u ↦ T (unitIntervalMix ε (quantileI ν u) u)
  have hfμ : Measurable fμ := measurable_extTransferMap hT_c1 ε μ
  have hfν : Measurable fν := measurable_extTransferMap hT_c1 ε ν
  let π : ProbabilityMeasure (I × I) := unitLebesgue.map (fun u : I ↦ (fμ u, fν u))
  have hπ : TauCeti.IsCoupling (π : Measure (I × I))
      (extSelfConsistentTransfer T ε μ : Measure I)
      (extSelfConsistentTransfer T ε ν : Measure I) := by
    rw [ProbabilityMeasure.toMeasure_map, coe_unitLebesgue]
    exact TauCeti.isCoupling_map_prodMk_of_aemeasurable hfμ.aemeasurable hfν.aemeasurable
      (coe_extSelfConsistentTransfer T ε μ).symm (coe_extSelfConsistentTransfer T ε ν).symm
  let πC : TauCeti.Coupling (extSelfConsistentTransfer T ε μ) (extSelfConsistentTransfer T ε ν) :=
    ⟨π, hπ⟩
  have hle_coup :
      wassersteinDistI (extSelfConsistentTransfer T ε μ) (extSelfConsistentTransfer T ε ν) ≤
        ∫ p, |(p.1 : ℝ) - (p.2 : ℝ)| ∂(π : Measure (I × I)) := by
    rw [wassersteinDistI_eq_ciInf_coupling]
    refine ciInf_le ⟨0, ?_⟩ πC
    rintro _ ⟨c, rfl⟩
    exact integral_nonneg fun _ ↦ abs_nonneg _
  have hint_eq :
      ∫ p, |(p.1 : ℝ) - (p.2 : ℝ)| ∂(π : Measure (I × I)) =
        ∫ u : I, |(fμ u : ℝ) - (fν u : ℝ)| ∂(volume : Measure I) := by
    rw [ProbabilityMeasure.toMeasure_map, coe_unitLebesgue]
    exact integral_map (hfμ.prodMk hfν).aemeasurable
      (continuous_fst.subtype_val.sub continuous_snd.subtype_val).abs.aestronglyMeasurable
  have hpt : ∀ u : I,
      |(fμ u : ℝ) - (fν u : ℝ)| ≤
        stoContractionRate lam ε * |(quantileI μ u : ℝ) - (quantileI ν u : ℝ)| := fun u ↦ by
    have hT_dist :
        dist (fμ u) (fν u) ≤
          lam⁻¹ * dist (unitIntervalMix ε (quantileI μ u) u)
            (unitIntervalMix ε (quantileI ν u) u) :=
      dist_apply_le_inv_lam hT_c1 hT_pos hT_le _ _
    have hmix_dist :
        dist (unitIntervalMix ε (quantileI μ u) u) (unitIntervalMix ε (quantileI ν u) u) =
          (1 - ε) * |(quantileI μ u : ℝ) - (quantileI ν u : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq, coe_unitIntervalMix hε.1.le hε.2.le,
        coe_unitIntervalMix hε.1.le hε.2.le]
      have hring :
          ((1 - ε) * (quantileI μ u : ℝ) + ε * (u : ℝ)) -
              ((1 - ε) * (quantileI ν u : ℝ) + ε * (u : ℝ)) =
            (1 - ε) * ((quantileI μ u : ℝ) - (quantileI ν u : ℝ)) := by
        ring
      rw [hring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε.2.le)]
    rw [Subtype.dist_eq, Real.dist_eq, hmix_dist, ← mul_assoc, ← stoContractionRate_def] at hT_dist
    exact hT_dist
  have hmeas_lhs : Measurable fun u : I ↦ |(fμ u : ℝ) - (fν u : ℝ)| :=
    continuous_abs.measurable.comp
      ((measurable_subtype_coe.comp hfμ).sub (measurable_subtype_coe.comp hfν))
  have hint_lhs : Integrable (fun u : I ↦ |(fμ u : ℝ) - (fν u : ℝ)|) (volume : Measure I) :=
    Integrable.of_bound hmeas_lhs.aestronglyMeasurable 1 (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact abs_le.2 ⟨by linarith [(fμ u).2.1, (fν u).2.2],
        by linarith [(fμ u).2.2, (fν u).2.1]⟩)
  have hmeas_q : Measurable fun u : I ↦ |(quantileI μ u : ℝ) - (quantileI ν u : ℝ)| :=
    continuous_abs.measurable.comp
      ((measurable_subtype_coe.comp (measurable_quantileI μ)).sub
        (measurable_subtype_coe.comp (measurable_quantileI ν)))
  have hint_q :
      Integrable (fun u : I ↦ |(quantileI μ u : ℝ) - (quantileI ν u : ℝ)|) (volume : Measure I) :=
    Integrable.of_bound hmeas_q.aestronglyMeasurable 1 (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact abs_le.2 ⟨by linarith [(quantileI μ u).2.1, (quantileI ν u).2.2],
        by linarith [(quantileI μ u).2.2, (quantileI ν u).2.1]⟩)
  calc
    wassersteinDistI (extSelfConsistentTransfer T ε μ) (extSelfConsistentTransfer T ε ν)
        ≤ ∫ u : I, |(fμ u : ℝ) - (fν u : ℝ)| ∂(volume : Measure I) := hle_coup.trans_eq hint_eq
    _ ≤ ∫ u : I, stoContractionRate lam ε * |(quantileI μ u : ℝ) - (quantileI ν u : ℝ)|
          ∂(volume : Measure I) :=
        integral_mono hint_lhs (hint_q.const_mul _) hpt
    _ = stoContractionRate lam ε *
          ∫ u : I, |(quantileI μ u : ℝ) - (quantileI ν u : ℝ)| ∂(volume : Measure I) :=
        integral_const_mul _ _
    _ = stoContractionRate lam ε * wassersteinDistI μ ν := by
        rw [wassersteinDistI_eq_integral_abs_quantileI]

include hT_c1 hT_pos hT_le hε in
/-- The extended operator `extSelfConsistentTransfer T ε` is continuous on `ProbabilityMeasure I`
equipped with the weak topology. -/
theorem continuous_extSelfConsistentTransfer :
    Continuous (extSelfConsistentTransfer T ε) := by
  let fW : TauCeti.WassersteinSpace 1 I → TauCeti.WassersteinSpace 1 I :=
    fun μ ↦ toWassersteinSpaceI (extSelfConsistentTransfer T ε (μ : ProbabilityMeasure I))
  have hlam_nn : 0 ≤ lam⁻¹ := (hT_pos 0).le.trans (hT_le 0)
  have hrate_nn : 0 ≤ stoContractionRate lam ε := by
    rw [stoContractionRate_def]
    exact mul_nonneg hlam_nn (sub_nonneg.mpr hε.2.le)
  have hfW_lip : LipschitzWith (Real.toNNReal (stoContractionRate lam ε)) fW := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro μ ν
    rw [Real.coe_toNNReal _ hrate_nn]
    calc
      dist (fW μ) (fW ν)
          = wassersteinDistI (extSelfConsistentTransfer T ε (μ : ProbabilityMeasure I))
              (extSelfConsistentTransfer T ε (ν : ProbabilityMeasure I)) := by
            rw [wassersteinDistI_def]
      _ ≤ stoContractionRate lam ε *
            wassersteinDistI (μ : ProbabilityMeasure I) (ν : ProbabilityMeasure I) :=
          wassersteinDistI_extSelfConsistentTransfer_le hT_c1 hT_pos hT_le hε _ _
      _ = stoContractionRate lam ε * dist μ ν := by
          rw [wassersteinDistI_def, toWassersteinSpaceI_toProbabilityMeasure,
            toWassersteinSpaceI_toProbabilityMeasure]
  have heq :
      extSelfConsistentTransfer T ε =
        wassersteinHomeomorphI.symm ∘ fW ∘ wassersteinHomeomorphI := by
    ext1 μ
    simp only [Function.comp_apply, wassersteinHomeomorphI_apply, wassersteinHomeomorphI_symm_apply,
      fW, toProbabilityMeasure_toWassersteinSpaceI]
  rw [heq]
  exact wassersteinHomeomorphI.symm.continuous.comp
    (hfW_lip.continuous.comp wassersteinHomeomorphI.continuous)

include hT_c1 hT_pos hT_le hε in
/-- Existence and uniqueness of a continuous extension of `selfConsistentTransfer T ε` from
`acProbMeasures` to all of `ProbabilityMeasure I`. -/
theorem exists_unique_continuous_extension_selfConsistentTransfer :
    ∃! Lbar : ProbabilityMeasure I → ProbabilityMeasure I,
      Continuous Lbar ∧ ∀ μ ∈ acProbMeasures, Lbar μ = selfConsistentTransfer T ε μ := by
  refine ⟨extSelfConsistentTransfer T ε,
    ⟨continuous_extSelfConsistentTransfer hT_c1 hT_pos hT_le hε,
      fun μ hμ ↦ extSelfConsistentTransfer_eq_of_mem_acProbMeasures hT_c1 hμ⟩, ?_⟩
  rintro Lbar ⟨hL_cont, hL_eq⟩
  refine Continuous.ext_on dense_acProbMeasures hL_cont
    (continuous_extSelfConsistentTransfer hT_c1 hT_pos hT_le hε) fun μ hμ ↦ ?_
  rw [hL_eq μ hμ, extSelfConsistentTransfer_eq_of_mem_acProbMeasures hT_c1 hμ]

end ExtContraction

/-- Unique attracting fixed-point measure of the continuous extension
`extSelfConsistentTransfer T ε` on `ProbabilityMeasure I` (defaulting to `unitLebesgue` outside the
contracting regime). -/
noncomputable def attractingLimitMeasure (T : I → I) (ε : ℝ) : ProbabilityMeasure I := by
  classical
  exact if h : ∃! μ : ProbabilityMeasure I, extSelfConsistentTransfer T ε μ = μ then
    h.exists.choose
  else unitLebesgue

/-- Definitional unfolding of `attractingLimitMeasure`. -/
theorem attractingLimitMeasure_def (T : I → I) (ε : ℝ) :
    attractingLimitMeasure T ε =
      @dite (ProbabilityMeasure I)
        (∃! μ : ProbabilityMeasure I, extSelfConsistentTransfer T ε μ = μ)
        (Classical.propDecidable _)
        (fun h ↦ h.exists.choose)
        (fun _ ↦ unitLebesgue) := by
  rfl

section ExtIterateAgreement

variable {T : I → I} {ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hT_pos hε in
/-- Along any orbit starting in `acProbMeasures`, iterates of `extSelfConsistentTransfer T ε`
coincide with iterates of `selfConsistentTransfer T ε`. -/
theorem iterate_extSelfConsistentTransfer_eq {μ₀ : ProbabilityMeasure I}
    (hμ₀ : μ₀ ∈ acProbMeasures) (n : ℕ) :
    (extSelfConsistentTransfer T ε)^[n] μ₀ = (selfConsistentTransfer T ε)^[n] μ₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact extSelfConsistentTransfer_eq_of_mem_acProbMeasures hT_c1
      (iterate_selfConsistentTransfer_mem_acProbMeasures hT_c1 hT_pos hε hμ₀ n)

end ExtIterateAgreement

section AttractingLimit

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hlam : 1 < lam)
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

private noncomputable def extTransferW (T : I → I) (ε : ℝ) :
    TauCeti.WassersteinSpace 1 I → TauCeti.WassersteinSpace 1 I :=
  fun μ ↦ toWassersteinSpaceI (extSelfConsistentTransfer T ε (μ : ProbabilityMeasure I))

include hT_c1 hlam hT_pos hT_le hε in
private lemma contractingWith_extTransferW :
    ContractingWith (Real.toNNReal (stoContractionRate lam ε)) (extTransferW T ε) := by
  have hrate_pos : 0 ≤ stoContractionRate lam ε := (stoContractionRate_pos hlam hε).le
  have hrate_lt : Real.toNNReal (stoContractionRate lam ε) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ hrate_pos]
    exact stoContractionRate_lt_one hlam hε
  refine ⟨hrate_lt, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro μ ν
  rw [Real.coe_toNNReal _ hrate_pos]
  calc
    dist (extTransferW T ε μ) (extTransferW T ε ν)
        = wassersteinDistI (extSelfConsistentTransfer T ε (μ : ProbabilityMeasure I))
            (extSelfConsistentTransfer T ε (ν : ProbabilityMeasure I)) := by
          rw [wassersteinDistI_def]
          rfl
    _ ≤ stoContractionRate lam ε *
          wassersteinDistI (μ : ProbabilityMeasure I) (ν : ProbabilityMeasure I) :=
        wassersteinDistI_extSelfConsistentTransfer_le hT_c1 hT_pos hT_le hε _ _
    _ = stoContractionRate lam ε * dist μ ν := by
        rw [wassersteinDistI_def, toWassersteinSpaceI_toProbabilityMeasure,
          toWassersteinSpaceI_toProbabilityMeasure]

include hT_c1 hlam hT_pos hT_le hε in
/-- The continuous extension `extSelfConsistentTransfer T ε` admits a unique fixed point in
`ProbabilityMeasure I`. -/
theorem exists_unique_extSelfConsistentTransfer_fixedPoint :
    ∃! μ : ProbabilityMeasure I, extSelfConsistentTransfer T ε μ = μ := by
  have hne : Nonempty (TauCeti.WassersteinSpace 1 I) := ⟨toWassersteinSpaceI unitLebesgue⟩
  have hcontr := contractingWith_extTransferW hT_c1 hlam hT_pos hT_le hε
  let fpW := hcontr.fixedPoint (extTransferW T ε)
  refine ⟨(fpW : ProbabilityMeasure I), ?_, ?_⟩
  · have hfpW : extTransferW T ε fpW = fpW := hcontr.fixedPoint_isFixedPt.eq
    simpa only [extTransferW, toProbabilityMeasure_toWassersteinSpaceI] using
      congrArg TauCeti.WassersteinSpace.toProbabilityMeasure hfpW
  · intro ν hν
    have hνW : Function.IsFixedPt (extTransferW T ε) (toWassersteinSpaceI ν) := by
      change toWassersteinSpaceI
        (extSelfConsistentTransfer T ε ((toWassersteinSpaceI ν : ProbabilityMeasure I))) =
          toWassersteinSpaceI ν
      rw [toProbabilityMeasure_toWassersteinSpaceI, hν]
    have huniq := hcontr.fixedPoint_unique hνW
    simpa only [toProbabilityMeasure_toWassersteinSpaceI] using
      congrArg TauCeti.WassersteinSpace.toProbabilityMeasure huniq

include hT_c1 hlam hT_pos hT_le hε in
/-- `attractingLimitMeasure T ε` is a fixed point of `extSelfConsistentTransfer T ε`. -/
theorem extSelfConsistentTransfer_attractingLimitMeasure :
    extSelfConsistentTransfer T ε (attractingLimitMeasure T ε) = attractingLimitMeasure T ε := by
  have huniq := exists_unique_extSelfConsistentTransfer_fixedPoint hT_c1 hlam hT_pos hT_le hε
  have hdef : attractingLimitMeasure T ε = huniq.exists.choose := by
    simp only [attractingLimitMeasure, huniq, ↓reduceDIte]
  rw [hdef]
  exact huniq.exists.choose_spec

include hT_c1 hlam hT_pos hT_le hε in
/-- Any fixed point of `extSelfConsistentTransfer T ε` equals `attractingLimitMeasure T ε`. -/
theorem eq_attractingLimitMeasure_of_fixedPoint {μ : ProbabilityMeasure I}
    (hμ : extSelfConsistentTransfer T ε μ = μ) :
    μ = attractingLimitMeasure T ε := by
  have huniq := exists_unique_extSelfConsistentTransfer_fixedPoint hT_c1 hlam hT_pos hT_le hε
  exact huniq.unique hμ
    (extSelfConsistentTransfer_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε)

include hT_c1 hlam hT_pos hT_le hε in
/-- Exponential `1`-Wasserstein convergence rate of `(selfConsistentTransfer T ε)^[n] μ₀` to
`attractingLimitMeasure T ε` for every `μ₀ ∈ acProbMeasures`. -/
theorem wassersteinDistI_iterate_attractingLimitMeasure_le {μ₀ : ProbabilityMeasure I}
    (hμ₀ : μ₀ ∈ acProbMeasures) (n : ℕ) :
    wassersteinDistI ((selfConsistentTransfer T ε)^[n] μ₀) (attractingLimitMeasure T ε) ≤
      (stoContractionRate lam ε) ^ n * wassersteinDistI μ₀ (attractingLimitMeasure T ε) := by
  rw [← iterate_extSelfConsistentTransfer_eq hT_c1 hT_pos hε hμ₀ n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    calc
      wassersteinDistI
          (extSelfConsistentTransfer T ε ((extSelfConsistentTransfer T ε)^[n] μ₀))
          (attractingLimitMeasure T ε)
          = wassersteinDistI
              (extSelfConsistentTransfer T ε ((extSelfConsistentTransfer T ε)^[n] μ₀))
              (extSelfConsistentTransfer T ε (attractingLimitMeasure T ε)) := by
            rw [extSelfConsistentTransfer_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε]
      _ ≤ stoContractionRate lam ε *
            wassersteinDistI ((extSelfConsistentTransfer T ε)^[n] μ₀)
              (attractingLimitMeasure T ε) :=
          wassersteinDistI_extSelfConsistentTransfer_le hT_c1 hT_pos hT_le hε _ _
      _ ≤ stoContractionRate lam ε *
            ((stoContractionRate lam ε) ^ n * wassersteinDistI μ₀ (attractingLimitMeasure T ε)) :=
          mul_le_mul_of_nonneg_left ih (stoContractionRate_pos hlam hε).le

include hT_c1 hlam hT_pos hT_le hε in
/-- Convergence in `1`-Wasserstein distance of `(selfConsistentTransfer T ε)^[n] μ₀` to
`attractingLimitMeasure T ε` for every `μ₀ ∈ acProbMeasures`. -/
theorem tendsto_wassersteinDistI_attractingLimitMeasure {μ₀ : ProbabilityMeasure I}
    (hμ₀ : μ₀ ∈ acProbMeasures) :
    Filter.Tendsto
      (fun n ↦ wassersteinDistI ((selfConsistentTransfer T ε)^[n] μ₀)
        (attractingLimitMeasure T ε))
      Filter.atTop (nhds 0) := by
  have hpow :
      Filter.Tendsto
        (fun n ↦ (stoContractionRate lam ε) ^ n *
          wassersteinDistI μ₀ (attractingLimitMeasure T ε))
        Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (stoContractionRate_pos hlam hε).le
        (stoContractionRate_lt_one hlam hε)).mul_const
        (wassersteinDistI μ₀ (attractingLimitMeasure T ε))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ wassersteinDistI_nonneg _ _)
    (wassersteinDistI_iterate_attractingLimitMeasure_le hT_c1 hlam hT_pos hT_le hε hμ₀)

include hT_c1 hlam hT_pos hT_le hε in
/-- Weak convergence of `(selfConsistentTransfer T ε)^[n] μ₀` to `attractingLimitMeasure T ε`
for every `μ₀ ∈ acProbMeasures`. -/
theorem tendsto_attractingLimitMeasure {μ₀ : ProbabilityMeasure I}
    (hμ₀ : μ₀ ∈ acProbMeasures) :
    Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] μ₀) Filter.atTop
      (nhds (attractingLimitMeasure T ε)) :=
  tendsto_iff_wassersteinDistI_tendsto_zero.mpr
    (tendsto_wassersteinDistI_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε hμ₀)

end AttractingLimit

/-! ### 3. Invariance, Nonatomic Uniqueness, and Identification -/

section NonatomicUniqueness

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hlam : 1 < lam)
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hlam hT_pos hT_le hε in
/-- The quantile equilibrium measure `physicalMeasure T ε` is invariant under
`selfConsistentTransfer T ε`. -/
theorem selfConsistentTransfer_physicalMeasure :
    selfConsistentTransfer T ε (physicalMeasure T ε) = physicalMeasure T ε := by
  have : NullSingletonClass (physicalMeasure T ε : Measure I) :=
    nullSingletonClass_physicalMeasure hT_c1 hlam hT_pos hT_le hε
  apply eq_physicalMeasure_of_quantileI_eq
  funext u
  rw [quantileI_selfConsistentTransfer_of_noAtoms hT_c1 hT_pos hε,
    quantileI_physicalMeasure hT_c1 hlam hT_pos hT_le hε,
    ← physicalQuantile_fixedPoint hT_c1 hlam hT_pos hT_le hε u]

include hT_c1 hlam hT_pos hT_le hε in
/-- Every atomless invariant probability measure of `selfConsistentTransfer T ε` coincides with
`physicalMeasure T ε`. -/
theorem eq_physicalMeasure_of_noAtoms_of_fixedPoint {ν : ProbabilityMeasure I}
    [NullSingletonClass (ν : Measure I)] (hν : selfConsistentTransfer T ε ν = ν) :
    ν = physicalMeasure T ε := by
  apply eq_physicalMeasure_of_quantileI_eq
  funext u
  have hfp : quantileI ν u = T (unitIntervalMix ε (quantileI ν u) u) := by
    calc
      quantileI ν u = quantileI (selfConsistentTransfer T ε ν) u := by rw [hν]
      _ = T (unitIntervalMix ε (quantileI ν u) u) :=
          quantileI_selfConsistentTransfer_of_noAtoms hT_c1 hT_pos hε ν u
  exact eq_physicalQuantile_of_fixedPoint hT_c1 hlam hT_pos hT_le hε hfp

include hT_c1 hlam hT_pos hT_le hε in
/-- `physicalMeasure T ε` is the unique atomless invariant probability measure of
`selfConsistentTransfer T ε`. -/
theorem exists_unique_noAtoms_selfConsistentTransfer_fixedPoint :
    ∃! ν : ProbabilityMeasure I,
      NullSingletonClass (ν : Measure I) ∧ selfConsistentTransfer T ε ν = ν := by
  refine ⟨physicalMeasure T ε,
    ⟨nullSingletonClass_physicalMeasure hT_c1 hlam hT_pos hT_le hε,
      selfConsistentTransfer_physicalMeasure hT_c1 hlam hT_pos hT_le hε⟩, ?_⟩
  rintro ν ⟨hν_na, hν_fp⟩
  exact @eq_physicalMeasure_of_noAtoms_of_fixedPoint T lam ε hT_c1 hlam hT_pos hT_le hε ν hν_na
    hν_fp

include hT_c1 hlam hT_pos hT_le hε in
/-- The quantile equilibrium measure `physicalMeasure T ε` coincides with the attracting limit
`attractingLimitMeasure T ε`. -/
theorem physicalMeasure_eq_attractingLimitMeasure :
    physicalMeasure T ε = attractingLimitMeasure T ε := by
  apply eq_attractingLimitMeasure_of_fixedPoint hT_c1 hlam hT_pos hT_le hε
  rw [extSelfConsistentTransfer_eq_of_mem_acProbMeasures hT_c1
      (physicalMeasure_mem_acProbMeasures hT_c1 hlam hT_pos hT_le hε),
    selfConsistentTransfer_physicalMeasure hT_c1 hlam hT_pos hT_le hε]

end NonatomicUniqueness

/-! ### 4. Coexistence of the Atomic Invariant Measure -/

/-- Dirac probability measure concentrated at the atomic fixed point `atomicFixedPoint T ε`. -/
noncomputable def atomicEquilibriumMeasure (T : I → I) (ε : ℝ) : ProbabilityMeasure I :=
  ⟨Measure.dirac (atomicFixedPoint T ε), inferInstance⟩

/-- Definitional unfolding of `atomicEquilibriumMeasure`. -/
theorem atomicEquilibriumMeasure_def (T : I → I) (ε : ℝ) :
    atomicEquilibriumMeasure T ε = ⟨Measure.dirac (atomicFixedPoint T ε), inferInstance⟩ := by
  rfl

/-- Underlying `Measure I` of `atomicEquilibriumMeasure T ε` as a Dirac measure. -/
@[simp, grind =]
theorem coe_atomicEquilibriumMeasure (T : I → I) (ε : ℝ) :
    (atomicEquilibriumMeasure T ε : Measure I) = Measure.dirac (atomicFixedPoint T ε) := by
  rfl

/-- At `atomicFixedPoint T ε`, the left cumulative distribution function of the Dirac measure
`atomicEquilibriumMeasure T ε` vanishes. -/
theorem leftCdfI_atomicEquilibriumMeasure_self (T : I → I) (ε : ℝ) :
    leftCdfI (atomicEquilibriumMeasure T ε) (atomicFixedPoint T ε) = 0 := by
  rw [leftCdfI_def, coe_atomicEquilibriumMeasure, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (Set.notMem_Iio.mpr le_rfl)]
  simp

/-- At `atomicFixedPoint T ε`, the repulsive coupling of `atomicEquilibriumMeasure T ε` reduces
to convex interpolation with `0`. -/
theorem repulsiveCoupling_atomicEquilibriumMeasure_self (T : I → I) (ε : ℝ) :
    repulsiveCoupling ε (atomicEquilibriumMeasure T ε) (atomicFixedPoint T ε) =
      unitIntervalMix ε (atomicFixedPoint T ε) 0 := by
  rw [repulsiveCoupling_def]
  congr 1
  exact Subtype.ext (leftCdfI_atomicEquilibriumMeasure_self T ε)

/-- Real-valued formula `(g_{ε, δ_{a_ε}}(a_ε) : ℝ) = (1 - ε) * a_ε` for `ε ∈ [0, 1]`. -/
theorem coe_repulsiveCoupling_atomicEquilibriumMeasure_self (T : I → I) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (repulsiveCoupling ε (atomicEquilibriumMeasure T ε) (atomicFixedPoint T ε) : ℝ) =
      (1 - ε) * (atomicFixedPoint T ε : ℝ) := by
  rw [repulsiveCoupling_atomicEquilibriumMeasure_self, coe_unitIntervalMix hε0 hε1,
    Set.Icc.coe_zero, mul_zero, add_zero]

section AtomicEquilibrium

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hlam : 1 < lam)
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hlam hT_pos hT_le hε in
/-- The Dirac measure `atomicEquilibriumMeasure T ε` is invariant under
`selfConsistentTransfer T ε`. -/
theorem selfConsistentTransfer_atomicEquilibriumMeasure :
    selfConsistentTransfer T ε (atomicEquilibriumMeasure T ε) = atomicEquilibriumMeasure T ε := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_selfConsistentTransfer, coe_atomicEquilibriumMeasure]
  have hmeas : Measurable (T ∘ repulsiveCoupling ε (atomicEquilibriumMeasure T ε)) :=
    (measurable_of_c1_unitInterval hT_c1).comp
      (measurable_repulsiveCoupling ε (atomicEquilibriumMeasure T ε))
  rw [Measure.map_dirac' hmeas, Function.comp_apply,
    repulsiveCoupling_atomicEquilibriumMeasure_self,
    ← atomicFixedPoint_fixedPoint hT_c1 hlam hT_pos hT_le hε]

include hT_c1 hlam hT_pos hT_le hε in
/-- The atomic equilibrium measure `atomicEquilibriumMeasure T ε` is distinct from the physical
equilibrium measure `physicalMeasure T ε`. -/
theorem atomicEquilibriumMeasure_ne_physicalMeasure :
    atomicEquilibriumMeasure T ε ≠ physicalMeasure T ε := by
  intro heq
  have hna := nullSingletonClass_physicalMeasure hT_c1 hlam hT_pos hT_le hε
  have h0 : (physicalMeasure T ε : Measure I) {atomicFixedPoint T ε} = 0 :=
    hna.measure_singleton (atomicFixedPoint T ε)
  have h1 : (atomicEquilibriumMeasure T ε : Measure I) {atomicFixedPoint T ε} = 1 := by
    rw [coe_atomicEquilibriumMeasure, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  rw [heq, h0] at h1
  exact zero_ne_one h1

include hT_c1 hlam hT_pos hT_le hε in
/-- Although invariant under `selfConsistentTransfer T ε`, the Dirac measure
`atomicEquilibriumMeasure T ε` is not a physical invariant measure. -/
theorem not_isPhysicalInvariantMeasure_atomicEquilibriumMeasure :
    ¬ IsPhysicalInvariantMeasure T ε (atomicEquilibriumMeasure T ε) := by
  intro hphys
  have hlim1 :
      Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] unitLebesgue) Filter.atTop
        (nhds (atomicEquilibriumMeasure T ε)) :=
    hphys.2 unitLebesgue unitLebesgue_mem_acProbMeasures
  have hlim2 :
      Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] unitLebesgue) Filter.atTop
        (nhds (physicalMeasure T ε)) := by
    rw [physicalMeasure_eq_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε]
    exact tendsto_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε unitLebesgue_mem_acProbMeasures
  exact atomicEquilibriumMeasure_ne_physicalMeasure hT_c1 hlam hT_pos hT_le hε
    (tendsto_nhds_unique hlim1 hlim2)

end AtomicEquilibrium

/-! ### 5. Existence, Uniqueness, and Exponential Convergence of the Physical Measure -/

section MainTheorem

variable {T : I → I} {lam ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hlam : 1 < lam)
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hlam hT_pos hT_le hε in
/-- The quantile equilibrium measure `physicalMeasure T ε` is a physical invariant measure for
`selfConsistentTransfer T ε`. -/
theorem isPhysicalInvariantMeasure_physicalMeasure :
    IsPhysicalInvariantMeasure T ε (physicalMeasure T ε) := by
  refine ⟨selfConsistentTransfer_physicalMeasure hT_c1 hlam hT_pos hT_le hε, fun μ₀ hμ₀ ↦ ?_⟩
  rw [physicalMeasure_eq_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε]
  exact tendsto_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε hμ₀

include hT_c1 hlam hT_pos hT_le hε in
/-- Every physical invariant measure of `selfConsistentTransfer T ε` coincides with
`physicalMeasure T ε`. -/
theorem eq_physicalMeasure_of_isPhysicalInvariantMeasure {ν : ProbabilityMeasure I}
    (hν : IsPhysicalInvariantMeasure T ε ν) :
    ν = physicalMeasure T ε := by
  have hlim1 :
      Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] unitLebesgue) Filter.atTop
        (nhds ν) :=
    hν.2 unitLebesgue unitLebesgue_mem_acProbMeasures
  have hlim2 :
      Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] unitLebesgue) Filter.atTop
        (nhds (physicalMeasure T ε)) :=
    (isPhysicalInvariantMeasure_physicalMeasure hT_c1 hlam hT_pos hT_le hε).2
      unitLebesgue unitLebesgue_mem_acProbMeasures
  exact tendsto_nhds_unique hlim1 hlim2

include hT_c1 hlam hT_pos hT_le hε in
/-- Existence and uniqueness of the physical invariant measure for `selfConsistentTransfer T ε`. -/
theorem exists_unique_isPhysicalInvariantMeasure :
    ∃! μ : ProbabilityMeasure I, IsPhysicalInvariantMeasure T ε μ :=
  ⟨physicalMeasure T ε,
    isPhysicalInvariantMeasure_physicalMeasure hT_c1 hlam hT_pos hT_le hε,
    fun _ hν ↦ eq_physicalMeasure_of_isPhysicalInvariantMeasure hT_c1 hlam hT_pos hT_le hε hν⟩

include hT_c1 hlam hT_pos hT_le hε in
/-- Exponential `1`-Wasserstein contraction estimate toward `physicalMeasure T ε` along orbits
starting in `acProbMeasures`. -/
theorem wassersteinDistI_iterate_selfConsistentTransfer_le {μ₀ : ProbabilityMeasure I}
    (hμ₀ : μ₀ ∈ acProbMeasures) (n : ℕ) :
    wassersteinDistI ((selfConsistentTransfer T ε)^[n] μ₀) (physicalMeasure T ε) ≤
      (stoContractionRate lam ε) ^ n * wassersteinDistI μ₀ (physicalMeasure T ε) := by
  rw [physicalMeasure_eq_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε]
  exact wassersteinDistI_iterate_attractingLimitMeasure_le hT_c1 hlam hT_pos hT_le hε hμ₀ n

include hT_c1 hlam hT_pos hT_le hε in
/-- Convergence in `1`-Wasserstein distance of `(selfConsistentTransfer T ε)^[n] μ₀` to
`physicalMeasure T ε` for every `μ₀ ∈ acProbMeasures`. -/
theorem tendsto_wassersteinDistI_iterate_selfConsistentTransfer {μ₀ : ProbabilityMeasure I}
    (hμ₀ : μ₀ ∈ acProbMeasures) :
    Filter.Tendsto
      (fun n ↦ wassersteinDistI ((selfConsistentTransfer T ε)^[n] μ₀) (physicalMeasure T ε))
      Filter.atTop (nhds 0) := by
  rw [physicalMeasure_eq_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε]
  exact tendsto_wassersteinDistI_attractingLimitMeasure hT_c1 hlam hT_pos hT_le hε hμ₀

include hT_c1 hlam hT_pos hT_le hε in
/-- Weak convergence of `(selfConsistentTransfer T ε)^[n] μ₀` to `physicalMeasure T ε` for every
`μ₀ ∈ acProbMeasures`. -/
theorem tendsto_iterate_selfConsistentTransfer {μ₀ : ProbabilityMeasure I}
    (hμ₀ : μ₀ ∈ acProbMeasures) :
    Filter.Tendsto (fun n ↦ (selfConsistentTransfer T ε)^[n] μ₀) Filter.atTop
      (nhds (physicalMeasure T ε)) :=
  (isPhysicalInvariantMeasure_physicalMeasure hT_c1 hlam hT_pos hT_le hε).2 μ₀ hμ₀

end MainTheorem

/-- Concrete instantiation of existence, uniqueness, and exponential convergence of the physical
invariant measure on the nonlinear quadratic contraction `quadContraction`
(`T(x) = x / 3 + x^2 / 6`, `lam = 3 / 2`) for every `ε ∈ (0, 1)`. -/
theorem exists_unique_isPhysicalInvariantMeasure_quadContraction {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) :
    (∃! μ : ProbabilityMeasure I, IsPhysicalInvariantMeasure quadContraction ε μ) ∧
      IsPhysicalInvariantMeasure quadContraction ε (physicalMeasure quadContraction ε) ∧
      (∀ μ₀ ∈ acProbMeasures, ∀ n : ℕ,
        wassersteinDistI ((selfConsistentTransfer quadContraction ε)^[n] μ₀)
            (physicalMeasure quadContraction ε) ≤
          (stoContractionRate (3 / 2) ε) ^ n *
            wassersteinDistI μ₀ (physicalMeasure quadContraction ε)) :=
  ⟨exists_unique_isPhysicalInvariantMeasure contDiffOn_quadContraction
      (by norm_num : (1 : ℝ) < 3 / 2) unitIntervalDeriv_quadContraction_pos
      unitIntervalDeriv_quadContraction_le hε,
    isPhysicalInvariantMeasure_physicalMeasure contDiffOn_quadContraction
      (by norm_num : (1 : ℝ) < 3 / 2) unitIntervalDeriv_quadContraction_pos
      unitIntervalDeriv_quadContraction_le hε,
    fun _ hμ₀ n ↦ wassersteinDistI_iterate_selfConsistentTransfer_le contDiffOn_quadContraction
      (by norm_num : (1 : ℝ) < 3 / 2) unitIntervalDeriv_quadContraction_pos
      unitIntervalDeriv_quadContraction_le hε hμ₀ n⟩

end Papers.arxiv_2609_28664
