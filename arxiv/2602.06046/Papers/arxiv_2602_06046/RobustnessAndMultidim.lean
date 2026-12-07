module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadeus Brandes, "The Preservation
   Tradeoff: A Thermodynamic Bound in the Diminishing-Returns Regime", arXiv:2602.06046 (v2),
   https://arxiv.org/abs/2602.06046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06046.PreservationBand
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Deriv

/-!
# Robustness, Asymmetry of Risk, and Multi-Dimensional Extension

This module formalizes Section 7 (Robustness and the Asymmetry of Risk) and Section 8
(Multi-Dimensional Extension) of Amadeus Brandes's *"The Preservation Tradeoff: A Thermodynamic
Bound in the Diminishing-Returns Regime"* (`arXiv:2602.06046v2`):

1. **Error Cliff vs. Stagnation Slope (Section 7.1, Figure 3 `\ref{fig:landscape}`)**:
   - At zero maintenance ($\kappa = 0$), the marginal throughput slope equals $g'(0) > 0$
     (steep positive Error Cliff), whereas in the over-protected stagnation zone
     $\kappa \in [1/2, 1)$ the throughput derivative satisfies $-1 < T'_{\mathrm{eff}}(\kappa) < 0$
     (mild linear capacity decay).
   - **Global strict risk asymmetry**: in the linear reference regime $g(\kappa) = a\kappa$
     ($a > 0$), for every symmetric perturbation $\delta \in (0, \kappa^*(a)]$ around the
     optimal maintenance fraction $\kappa^*(a)$, under-protection incurs strictly worse
     throughput loss than over-protection:
     $T_{\mathrm{eff}}(\kappa^*(a) - \delta) < T_{\mathrm{eff}}(\kappa^*(a) + \delta)$.
2. **Robustness to Objective Variation (Section 7.2)**:
   - For reliability-weighted throughput $T_\alpha(\kappa) = (1 - \kappa) R(\kappa)^\alpha$
     ($\alpha > 0$), interior optimality yields the generalized Stiffness-Odds Identity
     $\mathcal{S}_\kappa(\kappa^*) = \alpha (1 - \kappa^*) / \kappa^*$, giving the upper bound
     $\kappa^* < \alpha / (1 + \alpha)$ in the diminishing-returns regime, where
     $\alpha / (1 + \alpha)$ increases strictly with $\alpha$ and tends to $1$ as
     $\alpha \to \infty$.
3. **Multi-Dimensional Extension (Section 8, Eq. `\ref{eq:multidim_identity}`)**:
   - For vector allocations $\bm{\kappa} = (\kappa_i)_{i \in \iota}$ on the maintenance
     simplex with $\kappa_{\mathrm{tot}} = \sum_i \kappa_i$, independent channels with
     exponential-saturation reliabilities $R_i(\kappa_i) = 1 - e^{-g_i(\kappa_i)}$ combine via
     $1 - \prod_i (1 - R_i(\kappa_i)) = 1 - \exp(-\sum_i g_i(\kappa_i))$, reducing to a function
     of $\kappa_{\mathrm{tot}}$ under homogeneous coupling.
   - Whenever $R_{\mathrm{vec}}(\bm{\kappa}) = R(\kappa_{\mathrm{tot}})$, any interior simplex
     maximizer satisfies $\mathcal{S}_{\kappa_{\mathrm{tot}}}(\kappa^*_{\mathrm{tot}}) =
     (1 - \kappa^*_{\mathrm{tot}}) / \kappa^*_{\mathrm{tot}}$ and $\kappa^*_{\mathrm{tot}} < 1/2$
     in the diminishing-returns regime, realized explicitly by the balanced allocation
     $\kappa^*_i = \kappa^*_{\mathrm{tot}} / |\iota|$.

## Main declarations

* `Papers.arxiv_2602_06046.hasDerivAt_effectiveThroughput_expSaturation_zero`,
  `Papers.arxiv_2602_06046.stagnation_slope_deriv_bounds`,
  `Papers.arxiv_2602_06046.strict_asymmetry_linear_around_optimum`.
* `Papers.arxiv_2602_06046.weightedThroughput`,
  `Papers.arxiv_2602_06046.hasDerivAt_weightedThroughput`,
  `Papers.arxiv_2602_06046.weighted_stiffness_odds_of_isLocalMax`,
  `Papers.arxiv_2602_06046.weighted_optimal_maintenance_lt_ratio`,
  `Papers.arxiv_2602_06046.weightedRatio`,
  `Papers.arxiv_2602_06046.weightedRatio_strictMonoOn`,
  `Papers.arxiv_2602_06046.tendsto_weightedRatio_atTop`.
* `Papers.arxiv_2602_06046.totalMaintenance`,
  `Papers.arxiv_2602_06046.multidimEffectiveThroughput`,
  `Papers.arxiv_2602_06046.maintenanceSimplex`,
  `Papers.arxiv_2602_06046.independentChannelReliability`,
  `Papers.arxiv_2602_06046.independentChannelReliability_expSaturation`,
  `Papers.arxiv_2602_06046.independentChannelReliability_homogeneous_linear`,
  `Papers.arxiv_2602_06046.isMaxOn_Icc_totalMaintenance_of_multidim`,
  `Papers.arxiv_2602_06046.multidim_stiffness_odds_identity`,
  `Papers.arxiv_2602_06046.multidim_total_maintenance_lt_half`,
  `Papers.arxiv_2602_06046.multidim_balanced_allocation_isMaxOn`.

## Source correspondence

In `preservation_tradeoff_arXiv_ABrandes.tex` (`arXiv:2602.06046v2`):
* Section 7 (`\ref{sec:robustness}`):
  - Error Cliff vs. Stagnation Slope & Figure `\ref{fig:landscape}`:
    `hasDerivAt_effectiveThroughput_expSaturation_zero`, `stagnation_slope_deriv_bounds`,
    `strict_asymmetry_linear_around_optimum`.
  - Objective variation $(1 - \kappa) R(\kappa)^\alpha$:
    `weightedThroughput`, `hasDerivAt_weightedThroughput`, `weighted_stiffness_odds_of_isLocalMax`,
    `weighted_optimal_maintenance_lt_ratio`, `weightedRatio`, `weightedRatio_strictMonoOn`,
    `tendsto_weightedRatio_atTop`.
* Section 8 (`\ref{sec:multidim}`, Eq. `\ref{eq:multidim_identity}`):
  - Multi-dimensional allocation and Stiffness-Odds Identity:
    `totalMaintenance`, `multidimEffectiveThroughput`, `maintenanceSimplex`,
    `independentChannelReliability`, `independentChannelReliability_expSaturation`,
    `independentChannelReliability_homogeneous_linear`, `isMaxOn_Icc_totalMaintenance_of_multidim`,
    `multidim_stiffness_odds_identity`, `multidim_total_maintenance_lt_half`,
    `multidim_balanced_allocation_isMaxOn`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_06046

open Filter Set BigOperators
open scoped Topology

/-! ### Section 7.1: Error Cliff vs. Stagnation Slope and Strict Risk Asymmetry -/

/-- At zero maintenance ($\kappa = 0$), if $g(0) = 0$ and $g'(0) = g'_0$, the marginal slope
of effective throughput equals $g'_0$ (governing the initial rise out of the Error Cliff). -/
theorem hasDerivAt_effectiveThroughput_expSaturation_zero {g : ℝ → ℝ} {g'₀ : ℝ}
    (hg0 : g 0 = 0) (hg' : HasDerivAt g g'₀ 0) :
    HasDerivAt (effectiveThroughput (expSaturationReliability g)) g'₀ 0 := by
  have hR : HasDerivAt (expSaturationReliability g) g'₀ 0 := by
    simpa [hg0] using hasDerivAt_expSaturationReliability hg'
  refine (hasDerivAt_effectiveThroughput hR).congr_deriv ?_
  rw [expSaturationReliability_zero hg0]
  ring

/-- **Stagnation Slope derivative bounds (Section 7.1)**: in the diminishing-returns regime,
for every over-protected allocation $\kappa \in [1/2, 1)$, the throughput derivative is bounded
strictly between $-1$ and $0$: $-1 < T'_{\mathrm{eff}}(\kappa) < 0$. -/
theorem stagnation_slope_deriv_bounds {g : ℝ → ℝ}
    (hg : IsDiminishingReturnsRegime g) {κ : ℝ}
    (hκ_lo : 1 / 2 ≤ κ) (hκ_hi : κ < 1) :
    deriv (effectiveThroughput (expSaturationReliability g)) κ ∈ Set.Ioo (-1) 0 := by
  have hκ0 : 0 < κ := by linarith
  have hg_diff : DifferentiableAt ℝ g κ := hg.differentiableOn.differentiableAt (Ici_mem_nhds hκ0)
  have hR : HasDerivAt (expSaturationReliability g) (deriv g κ * Real.exp (-g κ)) κ :=
    hasDerivAt_expSaturationReliability hg_diff.hasDerivAt
  have hr'_pos : 0 < deriv g κ * Real.exp (-g κ) :=
    mul_pos (hg.deriv_pos hκ0) (Real.exp_pos (-g κ))
  have hR_lt1 : expSaturationReliability g κ < 1 :=
    (expSaturationReliability_mem_Ioo (hg.pos_of_pos hκ0)).2
  refine ⟨?_, ?_⟩
  · rw [deriv_effectiveThroughput_eq hR]
    have hterm : 0 < (1 - κ) * (deriv g κ * Real.exp (-g κ)) :=
      mul_pos (sub_pos.mpr hκ_hi) hr'_pos
    linarith
  · rw [← isStiffMode_iff_deriv_neg hκ0 hR hr'_pos, isStiffMode_iff]
    have hodds : resourceOdds κ ≤ 1 := by
      rw [resourceOdds_def, div_le_one hκ0]
      linarith
    exact hodds.trans_lt (theorem_one_stiffness_gt_one hg hκ0)

/-- **Strict Asymmetry of Risk (Section 7.1, Figure `\ref{fig:landscape}`)**: in the linear
reference regime $g(\kappa) = a\kappa$ ($a > 0$), for every symmetric perturbation
$\delta \in (0, \kappa^*(a)]$ around $\kappa^*(a)$, under-protection ($\kappa^*(a) - \delta$)
suffers strictly lower effective throughput than equal-magnitude over-protection
($\kappa^*(a) + \delta$). -/
theorem strict_asymmetry_linear_around_optimum {a δ : ℝ} (ha : 0 < a)
    (hδ0 : 0 < δ) (hδk : δ ≤ linearReferenceOptimum a) :
    effectiveThroughput (expSaturationReliability (fun κ ↦ a * κ))
        (linearReferenceOptimum a - δ) <
      effectiveThroughput (expSaturationReliability (fun κ ↦ a * κ))
        (linearReferenceOptimum a + δ) := by
  set R := expSaturationReliability (fun κ ↦ a * κ)
  set f := effectiveThroughput R
  set k0 := linearReferenceOptimum a
  have hk0 : k0 ∈ Set.Ioo 0 (1 / 2) := linearReferenceOptimum_mem_Ioo_half ha
  have hR_deriv : ∀ x : ℝ, HasDerivAt R (a * Real.exp (-a * x)) x := fun x ↦ by
    have hg : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    simpa [R, neg_mul] using hasDerivAt_expSaturationReliability hg
  let f' : ℝ → ℝ := fun x ↦ (1 + a * (1 - x)) * Real.exp (-a * x) - 1
  let f'' : ℝ → ℝ := fun x ↦ -(2 * a + a ^ 2 * (1 - x)) * Real.exp (-a * x)
  let f''' : ℝ → ℝ := fun x ↦ (3 * a ^ 2 + a ^ 3 * (1 - x)) * Real.exp (-a * x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    refine (hasDerivAt_effectiveThroughput (hR_deriv x)).congr_deriv ?_
    simp only [R, f', expSaturationReliability_def]
    ring_nf
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (f'' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + a * (1 - t)) (-a) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      simpa using (hsub.const_mul a).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      exact (Real.hasDerivAt_exp (-a * x)).comp x hlin
    refine ((h1.mul h2).sub_const 1).congr_deriv ?_
    dsimp only [f'']
    ring
  have hf''_deriv : ∀ x : ℝ, HasDerivAt f'' (f''' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * a + a ^ 2 * (1 - t))) (a ^ 2) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hneg := ((hsub.const_mul (a ^ 2)).const_add (2 * a)).neg
      exact hneg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      exact (Real.hasDerivAt_exp (-a * x)).comp x hlin
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [f''']
    ring
  have hf''_strictMono : StrictMonoOn f'' (Set.Iic 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 1)
      (fun x _ ↦ (hf''_deriv x).continuousAt.continuousWithinAt) ?_
    rw [interior_Iic]
    intro x hx
    rw [(hf''_deriv x).deriv]
    dsimp only [f''']
    have h1 : 0 < 3 * a ^ 2 + a ^ 3 * (1 - x) := by
      have : 0 < 1 - x := sub_pos.mpr hx
      positivity
    exact mul_pos h1 (Real.exp_pos (-a * x))
  let Δ : ℝ → ℝ := fun t ↦ f (k0 + t) - f (k0 - t)
  let Δ' : ℝ → ℝ := fun t ↦ f' (k0 + t) + f' (k0 - t)
  have hΔ_deriv : ∀ t : ℝ, HasDerivAt Δ (Δ' t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ f (k0 + s)) (f' (k0 + t)) t :=
      ((hf_deriv (k0 + t)).comp t ((hasDerivAt_id t).const_add k0)).congr_deriv (mul_one _)
    have hm : HasDerivAt (fun s : ℝ ↦ f (k0 - s)) (-f' (k0 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ k0 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub k0
      exact ((hf_deriv (k0 - t)).comp t hsub).congr_deriv (by ring)
    refine (hp.sub hm).congr_deriv ?_
    dsimp only [Δ']
    ring
  have hf'_zero : f' k0 = 0 := by
    dsimp only [f']
    have hexp : Real.exp (a * k0) = a * (1 - k0) + 1 := exp_mul_linearReferenceOptimum ha
    have hneg : Real.exp (-a * k0) = (Real.exp (a * k0))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hneg]
    have hpos : 0 < Real.exp (a * k0) := Real.exp_pos (a * k0)
    rw [hexp] at hpos ⊢
    field_simp [hpos.ne']
    ring
  have hΔ'_pos : ∀ t ∈ Set.Ioo 0 k0, 0 < Δ' t := by
    intro t ht
    have hΔ'_deriv : ∀ s : ℝ, HasDerivAt Δ' (f'' (k0 + s) - f'' (k0 - s)) s := fun s ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ f' (k0 + u)) (f'' (k0 + s)) s :=
        ((hf'_deriv (k0 + s)).comp s ((hasDerivAt_id s).const_add k0)).congr_deriv (mul_one _)
      have hm : HasDerivAt (fun u : ℝ ↦ f' (k0 - u)) (-f'' (k0 - s)) s := by
        have hsub : HasDerivAt (fun u : ℝ ↦ k0 - u) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub k0
        exact ((hf'_deriv (k0 - s)).comp s hsub).congr_deriv (by ring)
      exact (hp.add hm).congr_deriv (by ring)
    have hstrict : StrictMonoOn Δ' (Set.Icc 0 k0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 k0)
        (fun s _ ↦ (hΔ'_deriv s).continuousAt.continuousWithinAt) ?_
      rw [interior_Icc]
      intro s hs
      rw [(hΔ'_deriv s).deriv]
      have hmem1 : k0 - s ∈ Set.Iic 1 := Set.mem_Iic.mpr (by linarith [hs.1, hk0.2])
      have hmem2 : k0 + s ∈ Set.Iic 1 := Set.mem_Iic.mpr (by linarith [hs.2, hk0.2])
      have hlt : f'' (k0 - s) < f'' (k0 + s) :=
        hf''_strictMono hmem1 hmem2 (by linarith [hs.1])
      linarith
    have h0 : Δ' 0 = 0 := by
      dsimp only [Δ']
      rw [add_zero, sub_zero, hf'_zero, add_zero]
    have hlt := hstrict ⟨le_refl 0, hk0.1.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    rwa [h0] at hlt
  have hΔ_strict : StrictMonoOn Δ (Set.Icc 0 k0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 k0)
      (fun t _ ↦ (hΔ_deriv t).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hΔ_deriv t).deriv]
    exact hΔ'_pos t ht
  have hΔ0 : Δ 0 = 0 := by
    dsimp only [Δ]
    rw [add_zero, sub_zero, sub_self]
  have hpos := hΔ_strict ⟨le_refl 0, hk0.1.le⟩ ⟨hδ0.le, hδk⟩ hδ0
  rw [hΔ0] at hpos
  dsimp only [Δ, f] at hpos
  linarith

/-! ### Section 7.2: Robustness to Objective Variation -/

/-- Reliability-weighted throughput objective $T_\alpha(\kappa) = (1 - \kappa) R(\kappa)^\alpha$
(Section 7.2). -/
def weightedThroughput (α : ℝ) (R : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (1 - κ) * (R κ) ^ α

/-- Definitional unfolding of `weightedThroughput`. -/
theorem weightedThroughput_def (α : ℝ) (R : ℝ → ℝ) (κ : ℝ) :
    weightedThroughput α R κ = (1 - κ) * (R κ) ^ α :=
  rfl

/-- Derivative of reliability-weighted throughput when $R(\kappa) > 0$. -/
theorem hasDerivAt_weightedThroughput {α r' κ : ℝ} {R : ℝ → ℝ}
    (hRpos : 0 < R κ) (hR : HasDerivAt R r' κ) :
    HasDerivAt (weightedThroughput α R)
      (-(R κ) ^ α + α * (1 - κ) * (R κ) ^ (α - 1) * r') κ := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) κ := by
    simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
  have hpow : HasDerivAt (fun x : ℝ ↦ (R x) ^ α) (α * (R κ) ^ (α - 1) * r') κ :=
    (Real.hasDerivAt_rpow_const (Or.inl hRpos.ne')).comp κ hR
  exact (hsub.mul hpow).congr_deriv (by ring)

/-- Generalized Stiffness-Odds Identity under objective variation (Section 7.2): at any interior
local maximizer $\kappa^* \in (0, 1)$ of $T_\alpha(\kappa) = (1 - \kappa) R(\kappa)^\alpha$
with $\alpha > 0$, $R(\kappa^*) > 0$, and $R'(\kappa^*) \neq 0$,
$\mathcal{S}_\kappa(\kappa^*) = \alpha (1 - \kappa^*) / \kappa^*$. -/
theorem weighted_stiffness_odds_of_isLocalMax {α r' κ : ℝ} {R : ℝ → ℝ}
    (hα : 0 < α) (hκ : κ ∈ Set.Ioo 0 1)
    (hmax : IsLocalMax (weightedThroughput α R) κ)
    (hR : HasDerivAt R r' κ) (hRpos : 0 < R κ) (hr' : r' ≠ 0) :
    preservationStiffness R κ = α * resourceOdds κ := by
  have hcrit : -(R κ) ^ α + α * (1 - κ) * (R κ) ^ (α - 1) * r' = 0 :=
    hmax.hasDerivAt_eq_zero (hasDerivAt_weightedThroughput hRpos hR)
  have hpow_split : (R κ) ^ α = (R κ) ^ (α - 1) * R κ := by
    rw [← Real.rpow_add_one hRpos.ne', sub_add_cancel]
  have hpow_ne : (R κ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hRpos (α - 1)).ne'
  have hrel : R κ = α * (1 - κ) * r' := by
    rw [hpow_split] at hcrit
    have hfac : (R κ) ^ (α - 1) * (-R κ + α * (1 - κ) * r') = 0 := by linarith
    have hzero := (mul_eq_zero.mp hfac).resolve_left hpow_ne
    linarith
  rw [preservationStiffness_eq_of_hasDerivAt hR, resourceOdds_def, hrel]
  field_simp [hα.ne', hκ.1.ne', hr']

/-- Generalized upper bound $\kappa^* < \alpha / (1 + \alpha)$ in the diminishing-returns regime
under reliability weighting $\alpha > 0$ (Section 7.2). -/
theorem weighted_optimal_maintenance_lt_ratio {α κ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : IsDiminishingReturnsRegime g)
    (hκ : κ ∈ Set.Ioo 0 1)
    (hmax : IsLocalMax (weightedThroughput α (expSaturationReliability g)) κ) :
    κ < α / (1 + α) := by
  have hg_diff : DifferentiableAt ℝ g κ := hg.differentiableOn.differentiableAt (Ici_mem_nhds hκ.1)
  have hR : HasDerivAt (expSaturationReliability g) (deriv g κ * Real.exp (-g κ)) κ :=
    hasDerivAt_expSaturationReliability hg_diff.hasDerivAt
  have hr'_pos : 0 < deriv g κ * Real.exp (-g κ) :=
    mul_pos (hg.deriv_pos hκ.1) (Real.exp_pos (-g κ))
  have hRpos : 0 < expSaturationReliability g κ :=
    (expSaturationReliability_mem_Ioo (hg.pos_of_pos hκ.1)).1
  have hid := weighted_stiffness_odds_of_isLocalMax hα hκ hmax hR hRpos hr'_pos.ne'
  have hgt := theorem_one_stiffness_gt_one hg hκ.1
  rw [hid, resourceOdds_def] at hgt
  have h1 : 1 < α * (1 - κ) / κ := by
    simpa [mul_div_assoc] using hgt
  rw [one_lt_div hκ.1] at h1
  have h1α : 0 < 1 + α := by linarith
  rw [lt_div_iff₀ h1α]
  nlinarith

/-- Objective-variation upper bound ratio $\alpha / (1 + \alpha)$ (Section 7.2). -/
def weightedRatio (α : ℝ) : ℝ :=
  α / (1 + α)

/-- The upper bound $\alpha / (1 + \alpha)$ increases strictly with $\alpha > 0$. -/
theorem weightedRatio_strictMonoOn :
    StrictMonoOn weightedRatio (Set.Ioi 0) := by
  intro α hα β hβ hαβ
  have hα0 : 0 < α := hα
  have hβ0 : 0 < β := hβ
  rw [weightedRatio, weightedRatio, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- As reliability weighting $\alpha \to \infty$, the upper bound $\alpha / (1 + \alpha)$
approaches $1$. -/
theorem tendsto_weightedRatio_atTop :
    Tendsto weightedRatio atTop (𝓝 1) := by
  have hadd : Tendsto (fun α : ℝ ↦ 1 + α) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
  have hinv : Tendsto (fun α : ℝ ↦ 1 - (1 + α)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hadd.inv_tendsto_atTop
  rw [sub_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [weightedRatio]
  field_simp [show 1 + α ≠ 0 by linarith]
  ring

/-! ### Section 8: Multi-Dimensional Extension -/

/-- Total maintenance allocation $\kappa_{\mathrm{tot}} = \sum_i \kappa_i$ across channels
(Section 8). -/
def totalMaintenance {ι : Type*} [Fintype ι] (κ : ι → ℝ) : ℝ :=
  ∑ i, κ i

/-- Effective throughput $T_{\mathrm{eff}}(\bm{\kappa}) = (1 - \kappa_{\mathrm{tot}})
R(\bm{\kappa})$ for multi-channel maintenance allocation $\bm{\kappa}$ (Section 8). -/
def multidimEffectiveThroughput {ι : Type*} [Fintype ι]
    (R_vec : (ι → ℝ) → ℝ) (κ : ι → ℝ) : ℝ :=
  (1 - totalMaintenance κ) * R_vec κ

/-- Feasible allocation simplex $\{\bm{\kappa} \mid (\forall i, \kappa_i \ge 0) \wedge
\sum_i \kappa_i \le 1\}$. -/
def maintenanceSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {κ | (∀ i, 0 ≤ κ i) ∧ totalMaintenance κ ≤ 1}

/-- Independent-channel reliability $R(\bm{\kappa}) = 1 - \prod_i (1 - R_i(\kappa_i))$. -/
def independentChannelReliability {ι : Type*} [Fintype ι]
    (R_i : ι → ℝ → ℝ) (κ : ι → ℝ) : ℝ :=
  1 - ∏ i, (1 - R_i i (κ i))

/-- Independent channels with exponential-saturation reliabilities $R_i(\kappa_i) =
1 - e^{-g_i(\kappa_i)}$ combine into exponential-saturation reliability with aggregate
exponent $\sum_i g_i(\kappa_i)$. -/
theorem independentChannelReliability_expSaturation {ι : Type*} [Fintype ι]
    (g_i : ι → ℝ → ℝ) (κ : ι → ℝ) :
    independentChannelReliability (fun i ↦ expSaturationReliability (g_i i)) κ =
      1 - Real.exp (-∑ i, g_i i (κ i)) := by
  rw [independentChannelReliability]
  simp only [expSaturationReliability_def, sub_sub_cancel]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- Under homogeneous linear coupling $g_i(\kappa_i) = a \kappa_i$, independent-channel
reliability factors through $\kappa_{\mathrm{tot}} = \sum_i \kappa_i$:
$R(\bm{\kappa}) = 1 - e^{-a \kappa_{\mathrm{tot}}}$. -/
theorem independentChannelReliability_homogeneous_linear {ι : Type*} [Fintype ι]
    (a : ℝ) (κ : ι → ℝ) :
    independentChannelReliability (fun _ ↦ expSaturationReliability (fun t ↦ a * t)) κ =
      expSaturationReliability (fun s ↦ a * s) (totalMaintenance κ) := by
  rw [independentChannelReliability_expSaturation, expSaturationReliability_def,
    totalMaintenance, Finset.mul_sum]

/-- Projection of multi-dimensional optimality onto total maintenance: if $R_{\mathrm{vec}}
(\bm{\kappa}) = R(\kappa_{\mathrm{tot}})$ and $\bm{\kappa}^* \in \Delta$ maximizes
$(1 - \kappa_{\mathrm{tot}}) R(\kappa_{\mathrm{tot}})$ over the maintenance simplex $\Delta$ with
$\kappa^*_{\mathrm{tot}} \in (0, 1)$, then $\kappa^*_{\mathrm{tot}}$ globally maximizes the
scalar effective throughput $(1 - s) R(s)$ on $[0, 1]$. -/
theorem isMaxOn_Icc_totalMaintenance_of_multidim {ι : Type*} [Fintype ι]
    {R : ℝ → ℝ} {κ : ι → ℝ}
    (hκ_mem : κ ∈ maintenanceSimplex ι)
    (hmax : IsMaxOn (multidimEffectiveThroughput (fun x ↦ R (totalMaintenance x)))
      (maintenanceSimplex ι) κ)
    (htot : totalMaintenance κ ∈ Set.Ioo 0 1) :
    IsMaxOn (effectiveThroughput R) (Set.Icc 0 1) (totalMaintenance κ) := by
  set s0 := totalMaintenance κ
  intro s hs
  let κ_s : ι → ℝ := fun i ↦ (s / s0) * κ i
  have hscale_nonneg : 0 ≤ s / s0 := div_nonneg hs.1 htot.1.le
  have hsum_s : totalMaintenance κ_s = s := by
    rw [totalMaintenance, ← Finset.mul_sum]
    change (s / s0) * s0 = s
    exact div_mul_cancel₀ s htot.1.ne'
  have hmem_s : κ_s ∈ maintenanceSimplex ι := by
    refine ⟨fun i ↦ mul_nonneg hscale_nonneg (hκ_mem.1 i), ?_⟩
    rw [hsum_s]
    exact hs.2
  have hle : (1 - totalMaintenance κ_s) * R (totalMaintenance κ_s) ≤ (1 - s0) * R s0 :=
    hmax hmem_s
  change (1 - s) * R s ≤ (1 - s0) * R s0
  rwa [hsum_s] at hle

/-- **Multi-Dimensional Stiffness-Odds Identity (Section 8, Eq. `\ref{eq:multidim_identity}`)**:
when $R(\bm{\kappa}) = R(\kappa_{\mathrm{tot}})$ depends on total maintenance
$\kappa_{\mathrm{tot}} = \sum_i \kappa_i$, at any interior simplex maximizer $\bm{\kappa}^*$
with $\kappa^*_{\mathrm{tot}} \in (0, 1)$, $R$ differentiable at $\kappa^*_{\mathrm{tot}}$, and
$R(\kappa^*_{\mathrm{tot}}) \neq 0$, the aggregate stiffness matches the aggregate resource odds:
$\mathcal{S}_{\kappa_{\mathrm{tot}}}(\kappa^*_{\mathrm{tot}}) =
(1 - \kappa^*_{\mathrm{tot}}) / \kappa^*_{\mathrm{tot}}$. -/
theorem multidim_stiffness_odds_identity {ι : Type*} [Fintype ι]
    {R : ℝ → ℝ} {r' : ℝ} {κ : ι → ℝ}
    (hκ_mem : κ ∈ maintenanceSimplex ι)
    (hmax : IsMaxOn (multidimEffectiveThroughput (fun x ↦ R (totalMaintenance x)))
      (maintenanceSimplex ι) κ)
    (htot : totalMaintenance κ ∈ Set.Ioo 0 1)
    (hR : HasDerivAt R r' (totalMaintenance κ)) (hRne : R (totalMaintenance κ) ≠ 0) :
    preservationStiffness R (totalMaintenance κ) =
      (1 - totalMaintenance κ) / totalMaintenance κ :=
  stiffness_odds_identity_of_isMaxOn_Icc htot
    (isMaxOn_Icc_totalMaintenance_of_multidim hκ_mem hmax htot) hR hRne

/-- **Multi-Dimensional 50% Upper Bound (Section 8)**: in the diminishing-returns regime
$R(\bm{\kappa}) = 1 - e^{-g(\kappa_{\mathrm{tot}})}$, every interior simplex maximizer satisfies
$\kappa^*_{\mathrm{tot}} = \sum_i \kappa^*_i < 1 / 2$ regardless of the internal channel
decomposition. -/
theorem multidim_total_maintenance_lt_half {ι : Type*} [Fintype ι]
    {g : ℝ → ℝ} (hg : IsDiminishingReturnsRegime g) {κ : ι → ℝ}
    (hκ_mem : κ ∈ maintenanceSimplex ι)
    (hmax : IsMaxOn
      (multidimEffectiveThroughput (fun x ↦ expSaturationReliability g (totalMaintenance x)))
      (maintenanceSimplex ι) κ)
    (htot : totalMaintenance κ ∈ Set.Ioo 0 1) :
    totalMaintenance κ < 1 / 2 :=
  optimal_maintenance_lt_half_of_isMaxOn_Icc hg htot
    (isMaxOn_Icc_totalMaintenance_of_multidim hκ_mem hmax htot)

/-- Explicit realization on the maintenance simplex: when $[Nonempty\ \iota]$ and
$s^* \in [0, 1]$ maximizes scalar effective throughput $(1 - s) R(s)$ on $[0, 1]$, the balanced
channel allocation $\kappa^*_i = s^* / |\iota|$ lies in `maintenanceSimplex ι`, has total
maintenance $s^*$, and globally maximizes $(1 - \kappa_{\mathrm{tot}}) R(\kappa_{\mathrm{tot}})$
over `maintenanceSimplex ι`. -/
theorem multidim_balanced_allocation_isMaxOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {R : ℝ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    (hmax : IsMaxOn (effectiveThroughput R) (Set.Icc 0 1) s) :
    let κ : ι → ℝ := fun _ ↦ s / (Fintype.card ι : ℝ)
    κ ∈ maintenanceSimplex ι ∧
      totalMaintenance κ = s ∧
      IsMaxOn (multidimEffectiveThroughput (fun x ↦ R (totalMaintenance x)))
        (maintenanceSimplex ι) κ := by
  intro κ
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have htot : totalMaintenance κ = s := by
    simp [totalMaintenance, κ, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ s hcard.ne']
  have hmem : κ ∈ maintenanceSimplex ι := by
    refine ⟨fun _ ↦ div_nonneg hs.1 hcard.le, ?_⟩
    rw [htot]
    exact hs.2
  refine ⟨hmem, htot, ?_⟩
  intro y hy
  change (1 - totalMaintenance y) * R (totalMaintenance y) ≤
    (1 - totalMaintenance κ) * R (totalMaintenance κ)
  rw [htot]
  exact hmax ⟨Finset.sum_nonneg (fun i _ ↦ hy.1 i), hy.2⟩

end Papers.arxiv_2602_06046
