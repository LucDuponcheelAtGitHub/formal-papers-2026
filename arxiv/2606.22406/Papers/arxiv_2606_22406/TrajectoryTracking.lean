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

public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import Papers.arxiv_2606_22406.StochasticBounds

import Papers.arxiv_2606_22406.Landscape
import Papers.arxiv_2606_22406.MartingaleBounds

/-!
# Asymptotic Pseudotrajectory Tracking for Projected Spherical SGA

Formalizes Proposition 1 of Lan V. Truong, *Asymptotic Signal Subspace
Recovery in Softmax Attention Models* (`arXiv:2606.22406v2`), together with distributional
invariance of the population drift field, Lipschitz regularity of its radial cutoff, almost sure
increment decay of the discrete iterates, and sphere invariance of the interpolated `ω`-limit set.

## Main declarations

* `Papers.arxiv_2606_22406.map_eq_of_isStdGaussianVec`,
  `Papers.arxiv_2606_22406.driftField_eq_of_isTokenNoise`: distributional equality of standard
  isotropic Gaussian vectors and equality of population drift fields across token-noise copies.
* `Papers.arxiv_2606_22406.exists_lipschitzWith_sphericalCutoffDrift_driftField`: existence of a
  global Lipschitz constant for the radially cut-off spherical drift field.
* `ae_isAsymptoticPseudotrajectory_sgaIterate`: **Proposition 1**: almost sure
  Benaïm–Kushner–Clark asymptotic pseudotrajectory
  approximation of the piecewise-linear interpolated SGA trajectory by `driftFlowSemiflow`.
* `Papers.arxiv_2606_22406.ae_tendsto_norm_sgaIterate_sub_zero`: almost sure convergence of
  adjacent SGA step sizes `‖q_{k+1} - q_k‖ → 0`.
* `Papers.arxiv_2606_22406.aptOmegaLimit_subset_sphere_of_norm_eq_one`: containment of the
  interpolated `ω`-limit set in the unit sphere `S^{d-1}`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 4.5, Proposition 1:
    `ae_isAsymptoticPseudotrajectory_sgaIterate`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Distributional Invariance and Cutoff Drift Regularity -/

section TrackingHelpers

private lemma continuous_finset_sum_real {ι α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isKushnerClarkNoise_add {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {a : ℕ → ℝ} {ζ₁ ζ₂ : ℕ → E}
    (hζ₁ : ProbabilityTheory.IsKushnerClarkNoise a ζ₁)
    (hζ₂ : ProbabilityTheory.IsKushnerClarkNoise a ζ₂) :
    ProbabilityTheory.IsKushnerClarkNoise a (fun k ↦ ζ₁ k + ζ₂ k) := by
  rw [ProbabilityTheory.isKushnerClarkNoise_iff] at hζ₁ hζ₂ ⊢
  intro T hT ε hε
  obtain ⟨N₁, hN₁⟩ := hζ₁ T hT (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hζ₂ T hT (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn m hnm hmT ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.Ico n m, a k • (ζ₁ k + ζ₂ k) =
      (∑ k ∈ Finset.Ico n m, a k • ζ₁ k) + (∑ k ∈ Finset.Ico n m, a k • ζ₂ k) := by
    simp_rw [smul_add]; exact Finset.sum_add_distrib
  rw [hsum]
  have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn) m hnm hmT
  have h2 := hN₂ n ((le_max_right N₁ N₂).trans hn) m hnm hmT
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Any two standard isotropic Gaussian random vectors on `(Ω, P)` have the same pushforward
measure. -/
lemma map_eq_of_isStdGaussianVec {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {w₁ w₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hw₁ : IsStdGaussianVec P w₁) (hw₂ : IsStdGaussianVec P w₂) :
    P.map w₁ = P.map w₂ := by
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm
  have hφ : Measurable φ := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hcoord₁ : P.map (fun ω (c : Fin d) ↦ w₁ ω c) =
      Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
    rw [hw₁.2.map_fun_eq_pi_map (fun c ↦ (hw₁.1 c).aemeasurable)]
    congr 1; funext c; exact (hw₁.1 c).map_eq
  have hcoord₂ : P.map (fun ω (c : Fin d) ↦ w₂ ω c) =
      Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
    rw [hw₂.2.map_fun_eq_pi_map (fun c ↦ (hw₂.1 c).aemeasurable)]
    congr 1; funext c; exact (hw₂.1 c).map_eq
  have hm₁ : AEMeasurable (fun ω (c : Fin d) ↦ w₁ ω c) P :=
    aemeasurable_pi_iff.mpr fun c ↦ (hw₁.1 c).aemeasurable
  have hm₂ : AEMeasurable (fun ω (c : Fin d) ↦ w₂ ω c) P :=
    aemeasurable_pi_iff.mpr fun c ↦ (hw₂.1 c).aemeasurable
  change P.map (φ ∘ fun ω (c : Fin d) ↦ w₁ ω c) = P.map (φ ∘ fun ω (c : Fin d) ↦ w₂ ω c)
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hm₁,
    ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hm₂, hcoord₁, hcoord₂]

private lemma map_eq_of_isTokenNoise {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z₁ z₂ : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz₁ : IsTokenNoise P z₁) (hz₂ : IsTokenNoise P z₂) :
    P.map z₁ = P.map z₂ := by
  rw [hz₁.2.map_fun_eq_pi_map (fun i ↦ (hz₁.1 i).aemeasurable),
    hz₂.2.map_fun_eq_pi_map (fun i ↦ (hz₂.1 i).aemeasurable)]
  congr 1; funext i; exact map_eq_of_isStdGaussianVec (hz₁.1 i) (hz₂.1 i)

private lemma populationObjective_eq_of_isTokenNoise {d L : ℕ} [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (β : ℝ) (v : Fin L → ℝ) (θ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) {z₁ z₂ : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz₁ : IsTokenNoise P z₁) (hz₂ : IsTokenNoise P z₂) :
    populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z₁ ω)) =
      populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z₂ ω)) := by
  ext q
  have hcont_out : Continuous (fun X : Fin L → EuclideanSpace ℝ (Fin d) ↦
      ‖pooledOutput β q X‖ ^ 2) := by
    refine (continuous_norm.pow 2).comp
      (continuous_finset_sum_real (Finset.univ : Finset (Fin L)) fun i _ ↦ ?_)
    have hw : Continuous (fun X : Fin L → EuclideanSpace ℝ (Fin d) ↦
        attentionWeight β q X i) := by
      simp only [attentionWeight_def, softmaxDenom_def]
      refine Continuous.div
        (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_apply i).inner continuous_const)))
        (continuous_finset_sum_real (Finset.univ : Finset (Fin L)) fun j _ ↦
          Real.continuous_exp.comp
            (continuous_const.mul ((continuous_apply j).inner continuous_const)))
        (fun X ↦ (softmaxDenom_pos β q X).ne')
    exact hw.smul (continuous_apply i)
  have hcont : Continuous (fun z : Fin L → EuclideanSpace ℝ (Fin d) ↦
      ‖pooledOutput β q (tokenMatrix v θ ξ z)‖ ^ 2) :=
    hcont_out.comp (continuous_pi fun i ↦ continuous_const.add (continuous_apply i))
  rw [populationObjective_def, populationObjective_def,
    ← integral_map hz₁.aemeasurable hcont.aestronglyMeasurable,
    ← integral_map hz₂.aemeasurable hcont.aestronglyMeasurable,
    map_eq_of_isTokenNoise hz₁ hz₂]

/-- Two token-noise realizations `z₁, z₂` induce identical projected spherical drift fields. -/
lemma driftField_eq_of_isTokenNoise {d L : ℕ} [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (β : ℝ) (v : Fin L → ℝ) (θ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) {z₁ z₂ : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz₁ : IsTokenNoise P z₁) (hz₂ : IsTokenNoise P z₂) :
    driftField P β (fun ω ↦ tokenMatrix v θ ξ (z₁ ω)) =
      driftField P β (fun ω ↦ tokenMatrix v θ ξ (z₂ ω)) := by
  ext q; simp only [driftField_def, populationObjective_eq_of_isTokenNoise β v θ ξ hz₁ hz₂]

/-- Existence of a global Lipschitz constant `K : ℝ≥0` for the radially cut-off spherical drift
field `sphericalCutoffDrift (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)))` under i.i.d.
isotropic Gaussian token noise. -/
theorem exists_lipschitzWith_sphericalCutoffDrift_driftField {d L : ℕ} [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    ∃ K : ℝ≥0, LipschitzWith K
      (sphericalCutoffDrift (driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lipschitz_gradient_populationObjective (P := P) β v θ ξ hz
  have hg_lip : LipschitzWith (⟨C, hC_pos.le⟩ : ℝ≥0)
      (gradient (populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)))) :=
    lipschitzWith_iff_dist_le_mul.mpr fun q₁ q₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hC q₁ q₂
  obtain ⟨K_s, hK_s⟩ := lipschitzWith_driftField_on_sphere P β
    (fun ω ↦ tokenMatrix v θ ξ (z ω)) hg_lip
  exact lipschitzWith_sphericalCutoffDrift hK_s

end TrackingHelpers

/-! ### 2. Proposition 1: Asymptotic Pseudo-Trajectory Approximation -/

section Proposition1

/-- **Proposition 1 (`AttentionLearningv6.tex:295-297`, Asymptotic Pseudo-Trajectory)**:
under Robbins–Monro step sizes `η_k = γ_k / d²` (`γ_k ≠ 0`), bounded parameters `|β| ≤ B`,
`|θ| ≤ Θ`, unit-bounded signal `‖ξ‖ ≤ 1`, and fresh i.i.d. isotropic Gaussian token noise
`z_{k+1}`, for `P`-almost every `ω` the piecewise-linear interpolated SGA trajectory
`interpolatedPath η (fun k ↦ sgaIterate β η Xseq q₀ k ω)` is an asymptotic pseudotrajectory of
the spherical drift ODE semiflow `driftFlowSemiflow (driftField P β X₀) hLip`. -/
theorem ae_isAsymptoticPseudotrajectory_sgaIterate {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (β B θ Θ : ℝ) (hβ : |β| ≤ B) (hθ : |θ| ≤ Θ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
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
    {K : ℝ≥0} (hLip : LipschitzWith K
      (sphericalCutoffDrift (driftField P β (fun ω ↦ tokenMatrix v θ ξ (zSeq 0 ω))))) :
    let η := fun k ↦ γ k / (d : ℝ) ^ 2
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    let S := driftFlowSemiflow (driftField P β (Xseq 0)) hLip
    ∀ᵐ ω ∂P, ProbabilityTheory.IsAsymptoticPseudotrajectory S
      (ProbabilityTheory.interpolatedPath η (fun k ↦ sgaIterate β η Xseq q₀ k ω)) := by
  intro η Xseq S
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hη_rm := isRobbinsMonroStepSize_div_dim_sq hd hγ
  have hη_ne : ∀ k, η k ≠ 0 := fun k ↦ div_ne_zero (hγ_ne k) (pow_ne_zero 2 hd_ne)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ lt_of_le_of_ne (hη_rm.nonneg k) (hη_ne k).symm
  have hdrift_stat : ∀ k, driftField P β (Xseq (k + 1)) = driftField P β (Xseq 0) :=
    fun k ↦ driftField_eq_of_isTokenNoise β v θ ξ (hz (k + 1)) (hz 0)
  have hkc_mart := ae_isKushnerClarkNoise_sgaMartingaleDiff hd β B θ Θ hβ hθ hv hξ
    (fun k ↦ hz (k + 1)) hγ hX_meas hX_ind hq₀
  have hkc_rem := ae_isKushnerClarkNoise_inv_smul_sgaRemainder hd β B θ Θ hβ hθ hv hξ
    (fun k ↦ hz (k + 1)) hγ hγ_ne hX_meas hq₀
  filter_upwards [hkc_mart, hkc_rem] with ω hmart hrem
  let h := sphericalCutoffDrift (driftField P β (Xseq 0))
  let ζ : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    sgaMartingaleDiff P β η Xseq q₀ k ω +
      (η k)⁻¹ • sgaRemainder β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω)
  let b : ℕ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  have hrec : ∀ k, sgaIterate β η Xseq q₀ (k + 1) ω =
      sgaIterate β η Xseq q₀ k ω +
        η k • (h (sgaIterate β η Xseq q₀ k ω) + ζ k + b k) := by
    intro k
    let qk := sgaIterate β η Xseq q₀ k ω
    have hqk_sph := sgaIterate_mem_sphere β η Xseq hq₀ k ω
    have hstep := sgaStep_eq_add_tangentProj_add_sgaRemainder β (η k) (Xseq (k + 1) ω) qk
    have htp : tangentProj qk (empiricalGradient β qk (Xseq (k + 1) ω)) =
        h qk + sgaMartingaleDiff P β η Xseq q₀ k ω := by
      rw [sgaMartingaleDiff_def, hdrift_stat k,
        ← sphericalCutoffDrift_eq_of_mem_sphere (driftField P β (Xseq 0)) hqk_sph]
      dsimp only [h, qk]; abel
    rw [sgaIterate_succ, hstep, htp, ← smul_inv_smul₀ (hη_ne k)
      (sgaRemainder β (η k) (Xseq (k + 1) ω) qk)]
    dsimp only [ζ, b, qk]; rw [add_zero, smul_add, smul_add]; module
  have hx_bdd : Bornology.IsBounded (Set.range (fun k ↦ sgaIterate β η Xseq q₀ k ω)) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).isBounded.subset ?_
    rintro _ ⟨k, rfl⟩
    exact Metric.sphere_subset_closedBall (sgaIterate_mem_sphere β η Xseq hq₀ k ω)
  have hh_lip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖h x - h y‖ ≤ (K : ℝ) * ‖x - y‖ := fun x y ↦ by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x y
  exact ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath_of_hasDerivAt
    K.coe_nonneg hh_lip (driftFlowSemiflow_zero _ hLip)
    (fun y r _ s _ ↦ driftFlowSemiflow_add _ hLip r s y)
    (hasDerivAt_driftFlowSemiflow _ hLip)
    hη_pos hη_rm.not_summable hη_rm.tendsto_zero hrec hx_bdd
    (isKushnerClarkNoise_add hmart hrem) tendsto_const_nhds

/-- Almost sure decay of consecutive spherical SGA step increments `‖q_{k+1} - q_k‖ → 0`. -/
lemma ae_tendsto_norm_sgaIterate_sub_zero {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (β B θ Θ : ℝ) (hβ : |β| ≤ B) (hθ : |θ| ≤ Θ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {zSeq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k, IsTokenNoise P (zSeq k))
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ) (hγ_ne : ∀ k, γ k ≠ 0)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)))
    (hX_ind : ∀ k, Indep
      (MeasurableSpace.comap (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)) inferInstance)
      (ℱ k) P)
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let η := fun k ↦ γ k / (d : ℝ) ^ 2
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖sgaIterate β η Xseq q₀ (k + 1) ω -
      sgaIterate β η Xseq q₀ k ω‖) atTop (𝓝 0) := by
  intro η Xseq
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hη_rm := isRobbinsMonroStepSize_div_dim_sq hd hγ
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    lt_of_le_of_ne (hη_rm.nonneg k) (div_ne_zero (hγ_ne k) (pow_ne_zero 2 hd_ne)).symm
  have hdrift_stat : ∀ k, driftField P β (Xseq (k + 1)) = driftField P β (Xseq 0) :=
    fun k ↦ driftField_eq_of_isTokenNoise β v θ ξ (hz (k + 1)) (hz 0)
  obtain ⟨M_d, hM_d⟩ : ∃ M_d : ℝ, ∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖driftField P β (Xseq 0) q‖ ≤ M_d := by
    obtain ⟨L_H, hL_pos, hL_H⟩ := exists_lipschitz_driftField_sphere (P := P) β v θ ξ (hz 0)
    refine ⟨L_H * 2 + ‖driftField P β (Xseq 0) q₀‖, fun q hq ↦ ?_⟩
    have hdist : ‖q - q₀‖ ≤ 2 := by
      calc ‖q - q₀‖ ≤ ‖q‖ + ‖q₀‖ := norm_sub_le q q₀
        _ = 1 + 1 := by rw [mem_sphere_zero_iff_norm.mp hq, mem_sphere_zero_iff_norm.mp hq₀]
        _ = 2 := by ring
    have htri : ‖driftField P β (Xseq 0) q‖ ≤
        ‖driftField P β (Xseq 0) q - driftField P β (Xseq 0) q₀‖ +
          ‖driftField P β (Xseq 0) q₀‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (driftField P β (Xseq 0) q - driftField P β (Xseq 0) q₀)
          (driftField P β (Xseq 0) q₀)
    have hmul : L_H * ‖q - q₀‖ ≤ L_H * 2 := mul_le_mul_of_nonneg_left hdist hL_pos.le
    linarith [hL_H q hq q₀ hq₀]
  obtain ⟨S_lim, hmart_sum⟩ := ae_tendsto_sgaMartingaleSum hd β B θ Θ hβ hθ hv hξ
    (fun k ↦ hz (k + 1)) hγ hX_meas hX_ind hq₀
  have hrem_sum := ae_summable_norm_sgaRemainder hd β B θ Θ hβ hθ hv hξ
    (fun k ↦ hz (k + 1)) hγ hX_meas hq₀
  filter_upwards [hmart_sum, hrem_sum] with ω hmart hrem
  have hdrift_lim : Tendsto (fun k ↦ ‖η k • driftField P β (Xseq 0)
      (sgaIterate β η Xseq q₀ k ω)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hη_rm.tendsto_zero.mul_const M_d)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hη_pos k).le]
    exact mul_le_mul_of_nonneg_left
      (hM_d _ (sgaIterate_mem_sphere β η Xseq hq₀ k ω)) (hη_pos k).le
  have hmart_term : Tendsto (fun k ↦ ‖η k • sgaMartingaleDiff P β η Xseq q₀ k ω‖)
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ η k • sgaMartingaleDiff P β η Xseq q₀ k ω) atTop (𝓝 0) := by
      have h1 := (hmart.comp (tendsto_add_atTop_nat 1)).sub hmart
      rw [sub_self] at h1
      exact h1.congr fun k ↦ by
        dsimp only [Pi.sub_apply, Function.comp_def]
        rw [Finset.sum_range_succ, add_sub_cancel_left]
    simpa only [norm_zero] using hdiff.norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hdrift_lim.add hmart_term).add hrem.tendsto_atTop_zero)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  let qk := sgaIterate β η Xseq q₀ k ω
  have hstep := sgaStep_eq_add_tangentProj_add_sgaRemainder β (η k) (Xseq (k + 1) ω) qk
  have hdecomp : sgaIterate β η Xseq q₀ (k + 1) ω - qk =
      η k • driftField P β (Xseq 0) qk +
        η k • sgaMartingaleDiff P β η Xseq q₀ k ω +
        sgaRemainder β (η k) (Xseq (k + 1) ω) qk := by
    rw [sgaIterate_succ, hstep, sgaMartingaleDiff_def, hdrift_stat k]
    dsimp only [qk]; rw [add_assoc, add_sub_cancel_left, smul_sub]; module
  rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- If a discrete sequence `x : ℕ → EuclideanSpace ℝ (Fin d)` lies on the unit sphere `S^{d-1}`
and satisfies `‖x (k + 1) - x k‖ → 0`, then every `ω`-limit point of its linear interpolation
`interpolatedPath a x` lies on `S^{d-1}`. -/
lemma aptOmegaLimit_subset_sphere_of_norm_eq_one {d : ℕ}
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_div : ¬ Summable a)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx_sph : ∀ k, x k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hx_diff : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath a x) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  have hnorm_lim : Tendsto (fun t ↦ ‖ProbabilityTheory.interpolatedPath a x t‖) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop] at hx_diff ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hx_diff ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((ProbabilityTheory.tendsto_stepClockIndex_atTop ha_pos ha_div).eventually_ge_atTop N)
    refine ⟨max 1 T₀, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left 1 T₀).trans ht)
    let n := ProbabilityTheory.stepClockIndex a t
    have hspec := ProbabilityTheory.stepClockIndex_spec ha_pos ha_div ht_pos
    have hdiff_le := ProbabilityTheory.norm_interpolatedPath_sub_le ha_pos x ⟨hspec.1, hspec.2.le⟩
    have habs : |‖ProbabilityTheory.interpolatedPath a x t‖ - 1| ≤ ‖x (n + 1) - x n‖ := by
      rw [← mem_sphere_zero_iff_norm.mp (hx_sph n)]
      exact (abs_norm_sub_norm_le _ _).trans hdiff_le
    have hlt := hN n (hT₀ t ((le_max_right 1 T₀).trans ht))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    rw [Real.dist_eq]; exact habs.trans_lt hlt
  intro z hz
  obtain ⟨τ, hτ_top, hτ_lim⟩ := ProbabilityTheory.mem_aptOmegaLimit_iff.mp hz
  exact mem_sphere_zero_iff_norm.mpr (tendsto_nhds_unique hτ_lim.norm (hnorm_lim.comp hτ_top))

end Proposition1

end Papers.arxiv_2606_22406
