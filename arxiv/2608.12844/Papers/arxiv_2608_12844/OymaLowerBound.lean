module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaStep
public import Papers.arxiv_2608_12844.OymaWaveStep

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Øyma's Lower-Bound Construction for the Hayman--Wu Constant

This module wraps `Papers.«arxiv-2608.12844».oymaWave_existence` to expose Øyma's lower-bound
theorems for the Hayman--Wu constant (`oyma_lower_bound`, `oyma_lower_bound_on_line`, and
`oyma_lower_bound_witness_nine`): for every `ε > 0` (and on any straight line `L ⊆ ℂ`), there exist
a proper open simply connected domain `Ω ⊂ ℂ` and a conformal bijection `φ : ball 0 1 → Ω` such
that `ENNReal.ofReal (π ^ 2 - ε) < μH[1] (ball 0 1 ∩ φ ⁻¹' (L ∩ Ω))`.

## Main declarations

* `Papers.«arxiv-2608.12844».oyma_lower_bound_on_line`: Øyma's `π ^ 2 - ε` lower bound on any
  prescribed straight line `L`.
* `Papers.«arxiv-2608.12844».oyma_lower_bound`: existential witness `(Ω, φ, L)` achieving
  `ENNReal.ofReal (π ^ 2 - ε) < μH[1] (ball 0 1 ∩ φ ⁻¹' (L ∩ Ω))`.
* `Papers.«arxiv-2608.12844».oyma_lower_bound_witness_nine`: non-vacuity witness achieving
  `ENNReal.ofReal 9 < μH[1] (ball 0 1 ∩ φ ⁻¹' (L ∩ Ω))`.

## Source correspondence

Corresponds to Section 1 and Section 4 of `S-V3.tex`:
* `\label{thm:main}`: sharpness half (`C_HW ≥ π^2`) citing Øyma's construction
  `\cite{OymaConstant}`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

/-- **Øyma's lower-bound construction on any straight line**: for every `ε > 0` and every
straight line `L ⊆ ℂ`, there exist a proper open simply connected domain `Ω ⊂ ℂ` and a conformal
bijection `φ : ball 0 1 → Ω` such that `ENNReal.ofReal (π ^ 2 - ε) < μH[1] (ball 0 1 ∩
φ ⁻¹' (L ∩ Ω))`. -/
theorem oyma_lower_bound_on_line {L : Set ℂ} (hL : IsAffineLine L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Set ℂ) (φ : ℂ → ℂ),
      IsOpen Ω ∧ Ω ≠ Set.univ ∧ IsSimplyConnected Ω ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Set.BijOn φ (ball (0 : ℂ) 1) Ω ∧
      ENNReal.ofReal (π ^ 2 - ε) < μH[1] (ball (0 : ℂ) 1 ∩ φ ⁻¹' (L ∩ Ω)) := by
  obtain ⟨Ω₀, φ₀, hΩ₀_open, hΩ₀_ne, hΩ₀_sc, hφ₀_diff, hφ₀_bij, hmeas⟩ :=
    oymaWave_existence hε
  obtain ⟨z₀, v, hv, rfl⟩ := (isAffineLine_iff L).mp hL
  let A : ℂ → ℂ := fun z ↦ z₀ + v * z
  have hA_diff : DifferentiableOn ℂ A Ω₀ :=
    ((differentiable_const z₀).add
      ((differentiable_const v).mul differentiable_id)).differentiableOn
  have hA_inj_univ : Function.Injective A := fun z₁ z₂ heq ↦ by
    have : v * (z₁ - z₂) = 0 := by dsimp [A] at heq; linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hv)
  have hA_inj : InjOn A Ω₀ := hA_inj_univ.injOn
  let φ : ℂ → ℂ := A ∘ φ₀
  let Ω : Set ℂ := A '' Ω₀
  have hΩ_open : IsOpen Ω :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩ₀_open hA_diff hA_inj
  have hΩ_sc : IsSimplyConnected Ω :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hΩ₀_open hΩ₀_sc hA_diff hA_inj
  have hΩ_ne : Ω ≠ Set.univ := fun heq ↦ by
    have hex : ∃ w : ℂ, w ∉ Ω₀ := by
      by_contra h; push Not at h; exact hΩ₀_ne (eq_univ_iff_forall.mpr h)
    obtain ⟨w, hw⟩ := hex
    have hw' : A w ∈ Ω := by rw [heq]; trivial
    obtain ⟨w', hw', hww'⟩ := hw'
    exact hw ((hA_inj_univ hww') ▸ hw')
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    hA_diff.comp hφ₀_diff hφ₀_bij.mapsTo
  have hφ_bij : Set.BijOn φ (ball (0 : ℂ) 1) Ω :=
    (hA_inj.bijOn_image).comp hφ₀_bij
  have hpre_eq :
      ball (0 : ℂ) 1 ∩ φ ⁻¹' ((Set.range fun t : ℝ ↦ z₀ + (t : ℂ) * v) ∩ Ω) =
        ball (0 : ℂ) 1 ∩ φ₀ ⁻¹' (Set.range Complex.ofReal ∩ Ω₀) := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_range, φ, Function.comp_apply]
    constructor
    · rintro ⟨hw, ⟨t, ht⟩, hwΩ⟩
      refine ⟨hw, ⟨t, ?_⟩, hφ₀_bij.mapsTo hw⟩
      apply hA_inj_univ
      dsimp [A] at ht ⊢
      rw [← ht]; ring
    · rintro ⟨hw, ⟨t, ht⟩, hwΩ₀⟩
      refine ⟨hw, ⟨t, ?_⟩, ⟨φ₀ w, hwΩ₀, rfl⟩⟩
      dsimp [A]; rw [← ht]; ring
  exact ⟨Ω, φ, hΩ_open, hΩ_ne, hΩ_sc, hφ_diff, hφ_bij, hpre_eq ▸ hmeas⟩

/-- **Øyma's lower-bound construction**: for every `ε > 0`, there exist a proper open simply
connected domain `Ω ⊂ ℂ`, a conformal bijection `φ : ball 0 1 → Ω`, and a straight line `L ⊆ ℂ`
such that `ENNReal.ofReal (π ^ 2 - ε) < μH[1] (ball 0 1 ∩ φ ⁻¹' (L ∩ Ω))`. -/
theorem oyma_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Set ℂ) (φ : ℂ → ℂ) (L : Set ℂ),
      IsOpen Ω ∧ Ω ≠ Set.univ ∧ IsSimplyConnected Ω ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Set.BijOn φ (ball (0 : ℂ) 1) Ω ∧
      IsAffineLine L ∧
      ENNReal.ofReal (π ^ 2 - ε) < μH[1] (ball (0 : ℂ) 1 ∩ φ ⁻¹' (L ∩ Ω)) := by
  obtain ⟨Ω, φ, h1, h2, h3, h4, h5, h6⟩ :=
    oyma_lower_bound_on_line isAffineLine_realAxis hε
  exact ⟨Ω, φ, Set.range Complex.ofReal, h1, h2, h3, h4, h5, isAffineLine_realAxis, h6⟩

/-- Non-vacuity witness for Øyma's construction: there exist `(Ω, φ, L)` with
`ENNReal.ofReal 9 < μH[1] (ball 0 1 ∩ φ ⁻¹' (L ∩ Ω))`. -/
theorem oyma_lower_bound_witness_nine :
    ∃ (Ω : Set ℂ) (φ : ℂ → ℂ) (L : Set ℂ),
      IsOpen Ω ∧ Ω ≠ Set.univ ∧ IsSimplyConnected Ω ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Set.BijOn φ (ball (0 : ℂ) 1) Ω ∧
      IsAffineLine L ∧
      ENNReal.ofReal 9 < μH[1] (ball (0 : ℂ) 1 ∩ φ ⁻¹' (L ∩ Ω)) := by
  obtain ⟨Ω, φ, L, h1, h2, h3, h4, h5, h6, h7⟩ :=
    oyma_lower_bound (ε := (1 / 2 : ℝ)) (by norm_num)
  have h9 : (9 : ℝ) ≤ π ^ 2 - (1 / 2 : ℝ) := by
    have hpi := Real.pi_gt_d2
    nlinarith only [hpi]
  exact ⟨Ω, φ, L, h1, h2, h3, h4, h5, h6, (ENNReal.ofReal_le_ofReal h9).trans_lt h7⟩

end Papers.arxiv_2608_12844
