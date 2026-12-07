module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2606_22406.ReducedObjective

import PaperLib.Probability.StochasticApproximation.LyapunovLimit
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2606_22406.Landscape
import Papers.arxiv_2606_22406.MartingaleBounds
import Papers.arxiv_2606_22406.ReducedObjectiveDeriv
import Papers.arxiv_2606_22406.ReducedObjectiveMonotonicity
import Papers.arxiv_2606_22406.RotationalReduction
import Papers.arxiv_2606_22406.StochasticBounds
import Papers.arxiv_2606_22406.TrajectoryTracking

/-!
# Equilibrium Set Characterization and Global Convergence of Projected Spherical SGA

Formalizes Definition 1 and Theorem 1 of
Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention Models*
(`arXiv:2606.22406v2`), wiring the rotational drift-derivative identity from
`Papers/arxiv_2606_22406/RotationalReduction.lean`, the asymptotic pseudotrajectory tracking from
`Papers/arxiv_2606_22406/TrajectoryTracking.lean`, and Repaired Lemma 4 from
`Papers/arxiv_2606_22406/ReducedObjectiveMonotonicity.lean` into Benaïm's internal chain
transitivity and set-Lyapunov invariance principle.

## Main declarations

* `Papers.arxiv_2606_22406.asymptoticEquilibriumSet_eq_pair`,
  `eventually_asymptoticEquilibriumSet_eq_pair_{of_mul_lt_one,of_proportional,of_ratio_atTop}`:
  characterization `Λ = {ξ, -ξ}` under `deriv (reducedObjective1D L d β v θ) > 0` on `[-1, 1]`
  and unconditionally across the three Repaired Lemma 4 regimes.
* `Papers.arxiv_2606_22406.ae_tendsto_infDist_sgaIterate_signalSubspace_of_deriv_pos`,
  `Papers.arxiv_2606_22406.ae_exists_tendsto_sgaIterate_sign_ambiguous_of_deriv_pos`:
  almost sure convergence of spherical SGA iterates to `{ξ, -ξ}` whenever `deriv Ψ_d > 0` on
  `[-1, 1]`.
* **Theorem 1 (repaired)** (`eventually_ae_tendsto_infDist_sgaIterate_*`,
  `eventually_ae_exists_tendsto_sgaIterate_*`): unconditional asymptotic convergence in the
  subcritical (`β * θ < 1`), proportional (`β * θ < 1 + c exp(-β θ)`), and super-proportional
  (`R_m / N_m → ∞`) regimes.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 5, Definition 1: `asymptoticEquilibriumSet_eq_pair`
    and its three `eventually_asymptoticEquilibriumSet_eq_pair_*` specializations.
  - Section 5, Theorem 1: `eventually_ae_tendsto_infDist_sgaIterate_*` and
    `eventually_ae_exists_tendsto_sgaIterate_*`.

## Formalization Notes

In `arXiv:2606.22406v2`, Theorem 1 relies on Lemma 4 claiming strict
monotonicity of `Ψ_d` on `[-1, 1]` for arbitrary `β, θ > 0` without a temperature or
signal-to-noise ratio condition; that claim is false for `β θ` large when `R_m / N_m` stays
bounded (see `Papers/arxiv_2606_22406/ErrataLemma4FiniteR.lean` and
`Papers/arxiv_2606_22406/ErrataLemma4Asymptotic.lean`). The `eventually_ae_*` theorems above
formalize the sharp repaired Theorem 1 under the three valid regimes from Repaired Lemma 4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Equilibrium Set Characterization (`Λ = {ξ, -ξ}`) -/

section EquilibriumSet

/-- **Equilibrium Set Characterization**: for `d ≥ 1`, a unit
signal vector `ξ` (`‖ξ‖ = 1`), and i.i.d. isotropic Gaussian token noise `z`, if the reduced 1D
objective `reducedObjective1D L d β v θ` is strictly increasing on `[-1, 1]`, then the asymptotic
equilibrium set `Λ = {q ∈ S^{d-1} : H_d(q) = 0}` equals `{ξ, -ξ}`. -/
theorem asymptoticEquilibriumSet_eq_pair {d L : ℕ} (hd : 1 ≤ d) [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    (hΨ_deriv : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < deriv (reducedObjective1D L d β v θ) ρ) :
    asymptoticEquilibriumSet P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) = {ξ, -ξ} := by
  ext q
  simp only [asymptoticEquilibriumSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (reducedObjective1D L d β v θ) (Set.Icc (-1 : ℝ) 1) :=
    (contDiff_reducedObjective1D L d β v θ).contDiffOn
  have hJ_eq : ∀ q' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q' =
        reducedObjective1D L d β v θ (inner ℝ q' ξ) := fun q' hq' ↦
    populationObjective_eq_reducedObjective1D hd β v θ hξ hz hq'
  constructor
  · rintro ⟨hq_sph, hdrift⟩
    have hformula := driftField_eq_deriv_reducedObjective_smul_tangentProj
      β v θ hξ hz hΨ_cd hJ_eq hq_sph
    rw [hdrift] at hformula
    have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq_sph
    have hρ_mem : inner ℝ q ξ ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le]
      calc |inner ℝ q ξ| ≤ ‖q‖ * ‖ξ‖ := abs_real_inner_le_norm q ξ
        _ = 1 := by rw [hq_norm, hξ, mul_one]
    rcases smul_eq_zero.mp hformula.symm with hd0 | htp0
    · exact absurd hd0 (hΨ_deriv _ hρ_mem).ne'
    · exact (tangentProj_eq_zero_iff hq_norm ξ hξ).mp htp0
  · rintro (hq_eq | hq_eq)
    · rw [hq_eq]
      refine ⟨mem_sphere_zero_iff_norm.mpr hξ, ?_⟩
      rw [driftField_eq_deriv_reducedObjective_smul_tangentProj
          β v θ hξ hz hΨ_cd hJ_eq (mem_sphere_zero_iff_norm.mpr hξ),
        (tangentProj_eq_zero_iff hξ ξ hξ).mpr (Or.inl rfl), smul_zero]
    · rw [hq_eq]
      have hneg : ‖-ξ‖ = 1 := by rw [norm_neg, hξ]
      refine ⟨mem_sphere_zero_iff_norm.mpr hneg, ?_⟩
      rw [driftField_eq_deriv_reducedObjective_smul_tangentProj
          β v θ hξ hz hΨ_cd hJ_eq (mem_sphere_zero_iff_norm.mpr hneg),
        (tangentProj_eq_zero_iff hneg ξ hξ).mpr (Or.inr rfl), smul_zero]

/-- Unconditional asymptotic equilibrium set characterization `Λ_m = {ξ, -ξ}` in the subcritical
regime `β * θ < 1` as `R_m → ∞` and `N_m → ∞`. -/
theorem eventually_asymptoticEquilibriumSet_eq_pair_of_mul_lt_one {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hbt : β * θ < 1)
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {z : Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)}, IsTokenNoise P z →
          asymptoticEquilibriumSet P β (fun ω ↦ tokenMatrix (v m) θ ξ (z ω)) = {ξ, -ξ} := by
  filter_upwards [hR.eventually_ge_atTop 1,
    eventually_deriv_reducedObjective1D_pos_of_mul_lt_one d hβ hθ hbt hv hR hN] with m hmR hderiv
  have : NeZero (L m) := ⟨by have := card_informative_add_noise (hv m); omega⟩
  intro Ω _ P _ ξ hξ z hz
  exact asymptoticEquilibriumSet_eq_pair hd β (v m) θ hξ hz hderiv

/-- Unconditional asymptotic equilibrium set characterization `Λ_m = {ξ, -ξ}` in the
proportional regime `R_m / N_m → c > 0` with `β * θ < 1 + c exp(-β θ)`. -/
theorem eventually_asymptoticEquilibriumSet_eq_pair_of_proportional {d : ℕ} (hd : 1 ≤ d)
    {β θ c : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hc : 0 < c)
    (hbt : β * θ < 1 + c * Real.exp (-(β * θ)))
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop)
    (hratio : Tendsto (fun m ↦
      ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {z : Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)}, IsTokenNoise P z →
          asymptoticEquilibriumSet P β (fun ω ↦ tokenMatrix (v m) θ ξ (z ω)) = {ξ, -ξ} := by
  filter_upwards [hR.eventually_ge_atTop 1,
    eventually_deriv_reducedObjective1D_pos_proportional d hβ hθ hc hbt hv hR hN hratio]
    with m hmR hderiv
  have : NeZero (L m) := ⟨by have := card_informative_add_noise (hv m); omega⟩
  intro Ω _ P _ ξ hξ z hz
  exact asymptoticEquilibriumSet_eq_pair hd β (v m) θ hξ hz hderiv

/-- Unconditional asymptotic equilibrium set characterization `Λ_m = {ξ, -ξ}` in the
super-proportional regime `R_m / N_m → ∞` for arbitrary `β, θ > 0`. -/
theorem eventually_asymptoticEquilibriumSet_eq_pair_of_ratio_atTop {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop)
    (hratio : Tendsto (fun m ↦
      ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) atTop atTop) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {z : Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)}, IsTokenNoise P z →
          asymptoticEquilibriumSet P β (fun ω ↦ tokenMatrix (v m) θ ξ (z ω)) = {ξ, -ξ} := by
  filter_upwards [hR.eventually_ge_atTop 1,
    eventually_deriv_reducedObjective1D_pos_of_ratio_atTop d hβ hθ hv hR hN hratio]
    with m hmR hderiv
  have : NeZero (L m) := ⟨by have := card_informative_add_noise (hv m); omega⟩
  intro Ω _ P _ ξ hξ z hz
  exact asymptoticEquilibriumSet_eq_pair hd β (v m) θ hξ hz hderiv

end EquilibriumSet

/-! ### 2. Theorem 1: Global Convergence to the Signal Subspace -/

section Theorem1

private lemma hasDerivAt_populationObjective_driftFlow {d L : ℕ} [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {K : ℝ≥0} (hLip : LipschitzWith K
      (sphericalCutoffDrift (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)))))
    {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    HasDerivAt
      (fun s ↦ populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))
        (driftFlowSemiflow (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) hLip s q))
      (‖driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω))
        (driftFlowSemiflow
          (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) hLip t q)‖ ^ 2) t := by
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω ↦ tokenMatrix v θ ξ (z ω)
  let y : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ driftFlowSemiflow (driftField P β X) hLip s q
  have hy_sph := driftFlowSemiflow_driftField_mem_sphere P β X hLip hq t
  have hy_deriv : HasDerivAt y (driftField P β X (y t)) t := by
    have hd := hasDerivAt_driftFlowSemiflow (driftField P β X) hLip q t
    rwa [sphericalCutoffDrift_eq_of_mem_sphere _ hy_sph] at hd
  have hgrad := hasGradientAt_populationObjective (P := P) β v θ ξ hz (y t)
  rw [← gradient_populationObjective_eq_integral (P := P) β v θ ξ hz (y t)] at hgrad
  have hcomp := hgrad.hasFDerivAt.comp_hasDerivAt t hy_deriv
  simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at hcomp
  rw [driftField_def]
  exact (inner_tangentProj_self (mem_sphere_zero_iff_norm.mp hy_sph)
    (gradient (populationObjective P β X) (y t))) ▸ hcomp

private lemma neg_populationObjective_antitone_along_driftFlow {d L : ℕ} [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {K : ℝ≥0} (hLip : LipschitzWith K
      (sphericalCutoffDrift (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)))))
    {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    -populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))
      (driftFlowSemiflow (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) hLip t q) ≤
      -populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q := by
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω ↦ tokenMatrix v θ ξ (z ω)
  let f : ℝ → ℝ := fun s ↦
    populationObjective P β X (driftFlowSemiflow (driftField P β X) hLip s q)
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun s ↦ (hasDerivAt_populationObjective_driftFlow β v θ ξ hz hLip hq s).differentiableAt)
    (fun s ↦ by
      rw [(hasDerivAt_populationObjective_driftFlow β v θ ξ hz hLip hq s).deriv]
      exact sq_nonneg _)
  have hle : f 0 ≤ f t := hmono ht
  dsimp only [f] at hle; rw [driftFlowSemiflow_zero] at hle; linarith

private lemma driftField_eq_zero_of_const_along_driftFlow {d L : ℕ} [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {K : ℝ≥0} (hLip : LipschitzWith K
      (sphericalCutoffDrift (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)))))
    {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hconst : ∀ t ≥ (0 : ℝ),
      -populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))
        (driftFlowSemiflow (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) hLip t q) =
        -populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q) :
    driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q = 0 := by
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω ↦ tokenMatrix v θ ξ (z ω)
  let f : ℝ → ℝ := fun s ↦
    populationObjective P β X (driftFlowSemiflow (driftField P β X) hLip s q)
  have hd0 : HasDerivWithinAt f (‖driftField P β X q‖ ^ 2) (Set.Ici 0) 0 := by
    have h := (hasDerivAt_populationObjective_driftFlow β v θ ξ hz hLip hq 0).hasDerivWithinAt
      (s := Set.Ici 0)
    rwa [driftFlowSemiflow_zero] at h
  have hd_const : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ))
      (populationObjective P β X q)).congr (fun s hs ↦ ?_) ?_
    · have h := hconst s hs; dsimp only [f]; linarith
    · dsimp only [f]; rw [driftFlowSemiflow_zero]
  have huniq : ‖driftField P β X q‖ ^ 2 = 0 := by
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq hd0 hd_const)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one, one_mul] using heq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp huniq)

private lemma interior_image_pair_eq_empty {α : Type*} (f : α → ℝ) (x y : α) :
    interior (f '' ({x, y} : Set α)) = ∅ := by
  rw [← Set.subset_empty_iff]; intro u hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hmem : ∀ c ∈ ({0, ε / 3, 2 * ε / 3} : Finset ℝ), u + c ∈ f '' ({x, y} : Set α) := by
    intro c hc; refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> rw [abs_of_nonneg (by positivity)] <;> linarith
  have hu0 := hmem 0 (by simp)
  have hu1 := hmem (ε / 3) (by simp)
  have hu2 := hmem (2 * ε / 3) (by simp)
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff] at hu0 hu1 hu2
  rcases hu0 with ⟨_, rfl | rfl, _⟩ <;> rcases hu1 with ⟨_, rfl | rfl, _⟩ <;>
    rcases hu2 with ⟨_, rfl | rfl, _⟩ <;> linarith

/-- **Theorem 1 (Fixed-`L` Distance Form)**: when `deriv (reducedObjective1D L
d β v θ) > 0` on `[-1, 1]`, the spherical SGA iterates converge almost surely to `{ξ, -ξ}`:
`lim_{k → ∞} inf_{q* ∈ {ξ, -ξ}} ‖q_k - q*‖ = 0` `P`-almost surely. -/
theorem ae_tendsto_infDist_sgaIterate_signalSubspace_of_deriv_pos {d L : ℕ} [NeZero L]
    (hd : 1 ≤ d) {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (β θ : ℝ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {zSeq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k, IsTokenNoise P (zSeq k))
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ) (hγ_ne : ∀ k, γ k ≠ 0)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)))
    (hX_ind : ∀ k, Indep
      (MeasurableSpace.comap (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)) inferInstance)
      (ℱ k) P)
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hΨ_deriv : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < deriv (reducedObjective1D L d β v θ) ρ) :
    let η := fun k ↦ γ k / (d : ℝ) ^ 2
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (sgaIterate β η Xseq q₀ k ω) {ξ, -ξ})
      atTop (𝓝 0) := by
  intro η Xseq
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_sphericalCutoffDrift_driftField (P := P) β v θ ξ (hz 0)
  let S := driftFlowSemiflow (driftField P β (Xseq 0)) hLip
  have hS_semigroup : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup S :=
    ProbabilityTheory.isContinuousSemigroup_of_continuousOn_uncurry
      (driftFlowSemiflow_zero _ hLip)
      (fun t s _ _ y ↦ by rw [add_comm t s]; exact driftFlowSemiflow_add _ hLip s t y)
      (continuous_driftFlowSemiflow _ hLip).continuousOn
  have hη_rm := isRobbinsMonroStepSize_div_dim_sq hd hγ
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    lt_of_le_of_ne (hη_rm.nonneg k) (div_ne_zero (hγ_ne k) (pow_ne_zero 2 hd_ne)).symm
  have heq_set := asymptoticEquilibriumSet_eq_pair hd β v θ hξ (hz 0) hΨ_deriv
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ -populationObjective P β (Xseq 0) q
  have hV_cont : Continuous V :=
    (contDiff_populationObjective (P := P) β v θ ξ (hz 0)).continuous.neg
  have hapt := ae_isAsymptoticPseudotrajectory_sgaIterate hd β |β| θ |θ| le_rfl le_rfl hv
    (le_of_eq hξ) hz hγ hγ_ne hX_meas hX_ind hq₀ hLip
  have hdiff := ae_tendsto_norm_sgaIterate_sub_zero hd β |β| θ |θ| le_rfl le_rfl hv
    (le_of_eq hξ) hz hγ hγ_ne hX_meas hX_ind hq₀
  filter_upwards [hapt, hdiff] with ω hapt_ω hdiff_ω
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ sgaIterate β η Xseq q₀ k ω
  let X_path := ProbabilityTheory.interpolatedPath η x
  let K_ball : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hK_comp : IsCompact K_ball := isCompact_closedBall 0 1
  have hXK : ∀ t ≥ (0 : ℝ), X_path t ∈ K_ball := fun t _ ↦
    ProbabilityTheory.interpolatedPath_mem_of_convex hη_pos hη_rm.not_summable
      (convex_closedBall 0 1) (fun k ↦ Metric.sphere_subset_closedBall
        (sgaIterate_mem_sphere β η Xseq hq₀ k ω)) t
  have homega_sph := aptOmegaLimit_subset_sphere_of_norm_eq_one hη_pos hη_rm.not_summable
    (fun k ↦ sgaIterate_mem_sphere β η Xseq hq₀ k ω) hdiff_ω
  have hICT := hapt_ω.isInternallyChainTransitive_aptOmegaLimit hS_semigroup
    (continuous_driftFlowSemiflow _ hLip).continuousOn hK_comp hXK
  have hsub_Λ : ProbabilityTheory.aptOmegaLimit X_path ⊆ {ξ, -ξ} := by
    refine (hICT.const_and_subset_of_setLyapunov hS_semigroup hV_cont.continuousOn
      (V := V) (Λ := {ξ, -ξ})
      (fun q hq _ ht ↦ neg_populationObjective_antitone_along_driftFlow
        β v θ ξ (hz 0) hLip (homega_sph hq) ht)
      (fun q hq hconst ↦ ?_) (interior_image_pair_eq_empty V ξ (-ξ))).2
    have hdrift0 := driftField_eq_zero_of_const_along_driftFlow
      β v θ ξ (hz 0) hLip (homega_sph hq) (fun t ht ↦ hconst ht)
    rw [← heq_set, asymptoticEquilibriumSet_def]; exact ⟨homega_sph hq, hdrift0⟩
  have hinf := (ProbabilityTheory.tendsto_infDist_of_aptOmegaLimit_subset hK_comp hXK hsub_Λ).2.2
  have hclock := (ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable
    fun k ↦ (hη_pos k).le).mpr hη_rm.not_summable
  exact (hinf.comp hclock).congr fun k ↦ by
    dsimp only [Function.comp_def, X_path, x]
    rw [ProbabilityTheory.interpolatedPath_stepClock hη_pos]

private lemma infDist_pair_eq_min {E : Type*} [PseudoMetricSpace E] (z a b : E) :
    Metric.infDist z ({a, b} : Set E) = min (dist z a) (dist z b) := by
  refine le_antisymm (le_min (Metric.infDist_le_dist_of_mem (Set.mem_insert a {b}))
    (Metric.infDist_le_dist_of_mem (Set.mem_insert_of_mem a rfl))) ?_
  refine (Metric.le_infDist ⟨a, Set.mem_insert a {b}⟩).mpr fun y hy ↦ ?_
  rcases hy with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

private lemma tendsto_target_of_tendsto_min_dist {E : Type*} [PseudoMetricSpace E]
    {a b : E} (hab : dist a b = 2) {x : ℕ → E}
    (hmin : Tendsto (fun k ↦ min (dist (x k) a) (dist (x k) b)) atTop (𝓝 0))
    {N : ℕ} (hN_min : ∀ k ≥ N, min (dist (x k) a) (dist (x k) b) < 1 / 2)
    (hN_step : ∀ k ≥ N, dist (x (k + 1)) (x k) < 1 / 2)
    (hNa : dist (x N) a < 1 / 2) :
    Tendsto x atTop (𝓝 a) := by
  have hstay : ∀ k ≥ N, dist (x k) a < 1 / 2 := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simpa using hNa
    | succ m ih =>
      have hstep := hN_step (N + m) (Nat.le_add_right N m)
      have hlt1 : dist (x (N + m + 1)) a < 1 := by
        linarith [dist_triangle (x (N + m + 1)) (x (N + m)) a, ih (Nat.le_add_right N m)]
      have htri := dist_triangle a (x (N + m + 1)) b
      rw [dist_comm a (x (N + m + 1))] at htri
      rcases min_lt_iff.mp (hN_min (N + m + 1) (Nat.le_add_right N (m + 1))) with h1 | h2
      · exact h1
      · linarith [hab]
  have heq_ev : (fun k ↦ dist (x k) a) =ᶠ[atTop] fun k ↦ min (dist (x k) a) (dist (x k) b) := by
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have h1 := hstay k hk
    have htri := dist_triangle a (x k) b; rw [dist_comm a (x k)] at htri
    exact (min_eq_left (by linarith [hab])).symm
  exact tendsto_iff_dist_tendsto_zero.mpr (hmin.congr' heq_ev.symm)

private lemma exists_tendsto_pair_of_tendsto_infDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ξ : E} (hξ : ‖ξ‖ = 1) {x : ℕ → E}
    (hinf : Tendsto (fun k ↦ Metric.infDist (x k) {ξ, -ξ}) atTop (𝓝 0))
    (hdiff : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    ∃ qStar ∈ ({ξ, -ξ} : Set E), Tendsto x atTop (𝓝 qStar) := by
  have hdist_pair : dist ξ (-ξ) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ ξ, norm_smul,
      Real.norm_of_nonneg (by norm_num), hξ, mul_one]
  simp_rw [infDist_pair_eq_min] at hinf
  have hdiff' : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hdiff
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hinf.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hdiff'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N := max N₁ N₂
  have hN_min : ∀ k ≥ N, min (dist (x k) ξ) (dist (x k) (-ξ)) < 1 / 2 :=
    fun k hk ↦ hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hN_step : ∀ k ≥ N, dist (x (k + 1)) (x k) < 1 / 2 :=
    fun k hk ↦ hN₂ k ((le_max_right N₁ N₂).trans hk)
  rcases min_lt_iff.mp (hN_min N le_rfl) with hN_pos | hN_neg
  · exact ⟨ξ, Set.mem_insert ξ {-ξ},
      tendsto_target_of_tendsto_min_dist hdist_pair hinf hN_min hN_step hN_pos⟩
  · exact ⟨-ξ, Set.mem_insert_of_mem ξ rfl,
      tendsto_target_of_tendsto_min_dist (by rwa [dist_comm])
        (hinf.congr fun k ↦ min_comm _ _)
        (fun k hk ↦ by rw [min_comm]; exact hN_min k hk) hN_step hN_neg⟩

/-- **Theorem 1 (Fixed-`L` Sign-Ambiguous Trajectory Convergence)**: when
`deriv (reducedObjective1D L d β v θ) > 0` on `[-1, 1]`, for `P`-almost every sample path `ω`
the discrete SGA iterate sequence `q_k(ω)` converges to a single equilibrium `q* ∈ {ξ, -ξ}`. -/
theorem ae_exists_tendsto_sgaIterate_sign_ambiguous_of_deriv_pos {d L : ℕ} [NeZero L]
    (hd : 1 ≤ d) {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (β θ : ℝ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {zSeq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k, IsTokenNoise P (zSeq k))
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ) (hγ_ne : ∀ k, γ k ≠ 0)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)))
    (hX_ind : ∀ k, Indep
      (MeasurableSpace.comap (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)) inferInstance)
      (ℱ k) P)
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hΨ_deriv : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, 0 < deriv (reducedObjective1D L d β v θ) ρ) :
    let η := fun k ↦ γ k / (d : ℝ) ^ 2
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    ∀ᵐ ω ∂P, ∃ qStar ∈ ({ξ, -ξ} : Set (EuclideanSpace ℝ (Fin d))),
      Tendsto (fun k ↦ sgaIterate β η Xseq q₀ k ω) atTop (𝓝 qStar) := by
  intro η Xseq
  have hinf := ae_tendsto_infDist_sgaIterate_signalSubspace_of_deriv_pos hd β θ hv hξ
    hz hγ hγ_ne hX_meas hX_ind hq₀ hΨ_deriv
  have hdiff := ae_tendsto_norm_sgaIterate_sub_zero hd β |β| θ |θ| le_rfl le_rfl hv
    (le_of_eq hξ) hz hγ hγ_ne hX_meas hX_ind hq₀
  filter_upwards [hinf, hdiff] with ω hinf_ω hdiff_ω
  exact exists_tendsto_pair_of_tendsto_infDist hξ hinf_ω hdiff_ω

private lemma eventually_ae_tendsto_infDist_sgaIterate_of_ev_deriv_pos {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hderiv_ev : ∀ᶠ m in atTop, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      0 < deriv (reducedObjective1D (L m) d β (v m) θ) ρ) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)},
          (∀ k, IsTokenNoise P (zSeq k)) →
          ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
          (∀ k, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
          (∀ k, Indep
            (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
              inferInstance) (ℱ k) P) →
          ∀ {q₀ : EuclideanSpace ℝ (Fin d)},
            q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
            ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist
              (sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
                (fun n ω ↦ tokenMatrix (v m) θ ξ (zSeq n ω)) q₀ k ω) {ξ, -ξ})
              atTop (𝓝 0) := by
  filter_upwards [hR.eventually_ge_atTop 1, hderiv_ev] with m hmR hderiv
  have : NeZero (L m) := ⟨by have := card_informative_add_noise (hv m); omega⟩
  intro Ω mΩ ℱ P _ ξ hξ zSeq hz γ hγ hγ_ne hX_meas hX_ind q₀ hq₀
  exact ae_tendsto_infDist_sgaIterate_signalSubspace_of_deriv_pos hd β θ (hv m) hξ hz hγ hγ_ne
    hX_meas hX_ind hq₀ hderiv

private lemma eventually_ae_exists_tendsto_sgaIterate_of_ev_deriv_pos {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hderiv_ev : ∀ᶠ m in atTop, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      0 < deriv (reducedObjective1D (L m) d β (v m) θ) ρ) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)},
          (∀ k, IsTokenNoise P (zSeq k)) →
          ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
          (∀ k, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
          (∀ k, Indep
            (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
              inferInstance) (ℱ k) P) →
          ∀ {q₀ : EuclideanSpace ℝ (Fin d)},
            q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
            ∀ᵐ ω ∂P, ∃ qStar ∈ ({ξ, -ξ} : Set (EuclideanSpace ℝ (Fin d))),
              Tendsto (fun k ↦ sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
                (fun n ω ↦ tokenMatrix (v m) θ ξ (zSeq n ω)) q₀ k ω) atTop (𝓝 qStar) := by
  filter_upwards [hR.eventually_ge_atTop 1, hderiv_ev] with m hmR hderiv
  have : NeZero (L m) := ⟨by have := card_informative_add_noise (hv m); omega⟩
  intro Ω mΩ ℱ P _ ξ hξ zSeq hz γ hγ hγ_ne hX_meas hX_ind q₀ hq₀
  exact ae_exists_tendsto_sgaIterate_sign_ambiguous_of_deriv_pos hd β θ (hv m) hξ hz hγ hγ_ne
    hX_meas hX_ind hq₀ hderiv

/-- **Theorem 1 (Subcritical Distance Form)**: for `d ≥ 1`, `0 < β`, `0 < θ`
with `β * θ < 1`, and partitions satisfying `R_m → ∞` and `N_m → ∞`, for all sufficiently large
`m` the spherical SGA iterates converge `P`-almost surely in distance to `{ξ, -ξ}`. -/
theorem eventually_ae_tendsto_infDist_sgaIterate_signalSubspace {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hbt : β * θ < 1)
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)},
          (∀ k, IsTokenNoise P (zSeq k)) →
          ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
          (∀ k, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
          (∀ k, Indep
            (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
              inferInstance) (ℱ k) P) →
          ∀ {q₀ : EuclideanSpace ℝ (Fin d)},
            q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
            ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist
              (sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
                (fun n ω ↦ tokenMatrix (v m) θ ξ (zSeq n ω)) q₀ k ω) {ξ, -ξ})
              atTop (𝓝 0) :=
  eventually_ae_tendsto_infDist_sgaIterate_of_ev_deriv_pos hd hv hR
    (eventually_deriv_reducedObjective1D_pos_of_mul_lt_one d hβ hθ hbt hv hR hN)

/-- **Theorem 1 (Subcritical Sign-Ambiguous Form)**: for `d ≥ 1`, `0 < β`,
`0 < θ` with `β * θ < 1`, and partitions satisfying `R_m → ∞` and `N_m → ∞`, for all sufficiently
large `m` the discrete SGA trajectory converges almost surely to a single point `q* ∈ {ξ, -ξ}`. -/
theorem eventually_ae_exists_tendsto_sgaIterate_sign_ambiguous {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hbt : β * θ < 1)
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)},
          (∀ k, IsTokenNoise P (zSeq k)) →
          ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
          (∀ k, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
          (∀ k, Indep
            (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
              inferInstance) (ℱ k) P) →
          ∀ {q₀ : EuclideanSpace ℝ (Fin d)},
            q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
            ∀ᵐ ω ∂P, ∃ qStar ∈ ({ξ, -ξ} : Set (EuclideanSpace ℝ (Fin d))),
              Tendsto (fun k ↦ sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
                (fun n ω ↦ tokenMatrix (v m) θ ξ (zSeq n ω)) q₀ k ω) atTop (𝓝 qStar) :=
  eventually_ae_exists_tendsto_sgaIterate_of_ev_deriv_pos hd hv hR
    (eventually_deriv_reducedObjective1D_pos_of_mul_lt_one d hβ hθ hbt hv hR hN)

/-- **Theorem 1 (Proportional Distance Form)**: for `d ≥ 1`, `0 < β`,
`0 < θ`, `0 < c`, `R_m → ∞`, `N_m → ∞`, `R_m / N_m → c`, and `β * θ < 1 + c exp(-β θ)`,
eventually the spherical SGA iterates converge `P`-almost surely in distance to `{ξ, -ξ}`. -/
theorem eventually_ae_tendsto_infDist_sgaIterate_of_proportional {d : ℕ} (hd : 1 ≤ d)
    {β θ c : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hc : 0 < c)
    (hbt : β * θ < 1 + c * Real.exp (-(β * θ)))
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop)
    (hratio : Tendsto (fun m ↦
      ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)},
          (∀ k, IsTokenNoise P (zSeq k)) →
          ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
          (∀ k, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
          (∀ k, Indep
            (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
              inferInstance) (ℱ k) P) →
          ∀ {q₀ : EuclideanSpace ℝ (Fin d)},
            q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
            ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist
              (sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
                (fun n ω ↦ tokenMatrix (v m) θ ξ (zSeq n ω)) q₀ k ω) {ξ, -ξ})
              atTop (𝓝 0) :=
  eventually_ae_tendsto_infDist_sgaIterate_of_ev_deriv_pos hd hv hR
    (eventually_deriv_reducedObjective1D_pos_proportional d hβ hθ hc hbt hv hR hN hratio)

/-- **Theorem 1 (Proportional Sign-Ambiguous Form)**: in the proportional
regime `R_m / N_m → c > 0` with `β * θ < 1 + c exp(-β θ)`, eventually the discrete SGA
trajectory converges almost surely to a single point `q* ∈ {ξ, -ξ}`. -/
theorem eventually_ae_exists_tendsto_sgaIterate_of_proportional {d : ℕ} (hd : 1 ≤ d)
    {β θ c : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hc : 0 < c)
    (hbt : β * θ < 1 + c * Real.exp (-(β * θ)))
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop)
    (hratio : Tendsto (fun m ↦
      ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)},
          (∀ k, IsTokenNoise P (zSeq k)) →
          ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
          (∀ k, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
          (∀ k, Indep
            (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
              inferInstance) (ℱ k) P) →
          ∀ {q₀ : EuclideanSpace ℝ (Fin d)},
            q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
            ∀ᵐ ω ∂P, ∃ qStar ∈ ({ξ, -ξ} : Set (EuclideanSpace ℝ (Fin d))),
              Tendsto (fun k ↦ sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
                (fun n ω ↦ tokenMatrix (v m) θ ξ (zSeq n ω)) q₀ k ω) atTop (𝓝 qStar) :=
  eventually_ae_exists_tendsto_sgaIterate_of_ev_deriv_pos hd hv hR
    (eventually_deriv_reducedObjective1D_pos_proportional d hβ hθ hc hbt hv hR hN hratio)

/-- **Theorem 1 (Super-Proportional Distance Form)**: for `d ≥ 1` and
arbitrary `0 < β`, `0 < θ` (with no `β θ < 1` restriction) when `R_m → ∞`, `N_m → ∞`, and
`R_m / N_m → ∞`, eventually the spherical SGA iterates converge `P`-almost surely in distance to
`{ξ, -ξ}`. -/
theorem eventually_ae_tendsto_infDist_sgaIterate_of_ratio_atTop {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop)
    (hratio : Tendsto (fun m ↦
      ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) atTop atTop) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)},
          (∀ k, IsTokenNoise P (zSeq k)) →
          ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
          (∀ k, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
          (∀ k, Indep
            (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
              inferInstance) (ℱ k) P) →
          ∀ {q₀ : EuclideanSpace ℝ (Fin d)},
            q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
            ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist
              (sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
                (fun n ω ↦ tokenMatrix (v m) θ ξ (zSeq n ω)) q₀ k ω) {ξ, -ξ})
              atTop (𝓝 0) :=
  eventually_ae_tendsto_infDist_sgaIterate_of_ev_deriv_pos hd hv hR
    (eventually_deriv_reducedObjective1D_pos_of_ratio_atTop d hβ hθ hv hR hN hratio)

/-- **Theorem 1 (Super-Proportional Sign-Ambiguous Form)**: for `d ≥ 1` and
arbitrary `0 < β`, `0 < θ` when `R_m → ∞`, `N_m → ∞`, and `R_m / N_m → ∞`, eventually the discrete
SGA trajectory converges almost surely to a single equilibrium `q* ∈ {ξ, -ξ}`. -/
theorem eventually_ae_exists_tendsto_sgaIterate_of_ratio_atTop {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ} (hv : ∀ m, IsPartitionIndicator (v m))
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop)
    (hratio : Tendsto (fun m ↦
      ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) atTop atTop) :
    ∀ᶠ m in atTop,
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)},
          (∀ k, IsTokenNoise P (zSeq k)) →
          ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
          (∀ k, StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
          (∀ k, Indep
            (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
              inferInstance) (ℱ k) P) →
          ∀ {q₀ : EuclideanSpace ℝ (Fin d)},
            q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
            ∀ᵐ ω ∂P, ∃ qStar ∈ ({ξ, -ξ} : Set (EuclideanSpace ℝ (Fin d))),
              Tendsto (fun k ↦ sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
                (fun n ω ↦ tokenMatrix (v m) θ ξ (zSeq n ω)) q₀ k ω) atTop (𝓝 qStar) :=
  eventually_ae_exists_tendsto_sgaIterate_of_ev_deriv_pos hd hv hR
    (eventually_deriv_reducedObjective1D_pos_of_ratio_atTop d hβ hθ hv hR hN hratio)

end Theorem1

end Papers.arxiv_2606_22406
