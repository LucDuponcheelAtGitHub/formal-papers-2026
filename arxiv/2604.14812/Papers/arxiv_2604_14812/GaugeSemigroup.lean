module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.Defs
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Similarity
public import TauCeti.Analysis.Semigroups.Generator.Similarity
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.NormalTrace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.SmoothGaussGreen
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Gauge-Rotated Semigroup, Duhamel Representation, and Expectation Evolution

This module formalizes the functional-analytic framework for Time-Dependent Logarithmic
Perturbation Theory (TDLPT) from del Valle, Bergold, and Kropielnicka (`arXiv:2604.14812v2`,
`TDLPT-revised_v2.tex`).

## Main declarations

* `Papers.arxiv_2604_14812.weightedMeasure`, `Papers.arxiv_2604_14812.WeightedL2`: the
  ground-state weighted measure `ψ₀^2 dx` on `Ω` and its complex `L²(Ω, ψ₀² dx)` Hilbert space.
* `Papers.arxiv_2604_14812.gaugeEquiv`: unitary multiplication isomorphism
  `WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω)` mapping
  `u ↦ e^{-φ₀} u`.
* `Papers.arxiv_2604_14812.gaugeSemigroup`: the gauge-rotated strongly continuous semigroup
  `t ↦ e^{φ₀} U(t) e^{-φ₀}` on `WeightedL2`, together with its complex linearity, unitarity,
  unit operator norm on nontrivial spaces, and generator conjugation formula.
* `Papers.arxiv_2604_14812.tdlpt_duhamel_solution`,
  `Papers.arxiv_2604_14812.tdlpt_duhamel_solution_zero_init`,
  `Papers.arxiv_2604_14812.tdlpt_duhamel_isClassicalSolution`: closed Duhamel integral
  representations for inhomogeneous classical solutions and classical solvability.
* `Papers.arxiv_2604_14812.constOneWeighted`,
  `Papers.arxiv_2604_14812.weightedExpectation_eq_inner`,
  `Papers.arxiv_2604_14812.weighted_expectation_gaugeSemigroup_eq`,
  `Papers.arxiv_2604_14812.expectation_duhamel_integral_eq`,
  `Papers.arxiv_2604_14812.expectation_evolution_ode`: ground-state expectation invariance
  under the gauge-rotated semigroup and the expectation-value evolution ODE.
* `Papers.arxiv_2604_14812.volume_divergence_eq_zero_of_expectation_ode`,
  `Papers.arxiv_2604_14812.box_divergence_eq_boundary_flux`,
  `Papers.arxiv_2604_14812.box_boundary_flux_eq_zero`,
  `Papers.arxiv_2604_14812.boundedLipschitz_divergence_eq_boundary_flux`,
  `Papers.arxiv_2604_14812.boundedLipschitz_boundary_flux_eq_zero`,
  `Papers.arxiv_2604_14812.boundedLipschitz_boundary_flux_nonvacuity_witness`: vanishing volume
  divergence and vanishing outward boundary particle flux across both coordinate boxes and general
  bounded Lipschitz domains `Ω ⊆ ℝ^d` via the Gauss--Ostrogradsky divergence theorem.
* `Papers.arxiv_2604_14812.recover_ti_energy_correction`,
  `Papers.arxiv_2604_14812.instantaneousEnergyShift_const`,
  `Papers.arxiv_2604_14812.dynamicEnergyShift_const`: recovery of time-independent LPT energy
  corrections and constant-forcing instantaneous and dynamic energy shifts.

## Source correspondence

* `TDLPT-revised_v2.tex` Section 3.3 (`lines 410–479`, Eqs. (III.14), (III.18)–(III.21)): Duhamel
  variation-of-constants integral representation for `Φ_n`.
* `TDLPT-revised_v2.tex` Section 3.4 (`lines 482–561`, Eqs. (III.22), (III.23), (III.25)):
  expectation-value conservation, ODE, and vanishing boundary particle current.
* `TDLPT-revised_v2.tex` Sections 3.5–3.6 (`lines 564–639`, Eqs. (III.36), (I.6),
  (III.37)–(III.38)): time-independent LPT recovery and dynamic energy shifts.
* `TDLPT-revised_v2.tex` Appendix A (`lines 1165–1236`): weighted `L²(Ω, ψ₀² dx)` space, unitary
  gauge rotation `M`, and norm invariance.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14812

open scoped BigOperators NNReal ENNReal ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Set TauCeti.Semigroups

section WeightedSpaceAndGaugeSemigroup

variable {d : ℕ}

/-- Ground-state weighted Lebesgue measure `ψ₀(x)^2 dx` restricted to the spatial domain `Ω`. -/
def weightedMeasure (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2))

/-- Equational unfolding of `weightedMeasure`. -/
theorem weightedMeasure_def (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    weightedMeasure ψ₀ Ω =
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2)) :=
  (rfl)

/-- Complex weighted `L²` Hilbert space `L²(Ω, ψ₀² dx)` with respect to `weightedMeasure ψ₀ Ω`. -/
abbrev WeightedL2 (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  Lp ℂ 2 (weightedMeasure ψ₀ Ω)

private lemma weightedMeasure_ac_volume (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    weightedMeasure ψ₀ Ω ≪ volume.restrict Ω := by
  rw [weightedMeasure_def]
  exact withDensity_absolutelyContinuous _ _

private lemma volume_ac_weightedMeasure_exp (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    volume.restrict Ω ≪ weightedMeasure (fun x ↦ Real.exp (-φ₀ x)) Ω := by
  rw [weightedMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal
    (hφ.neg.exp.pow_const 2).aemeasurable
    (Eventually.of_forall fun x ↦ sq_pos_of_pos (Real.exp_pos (-φ₀ x)))

/-- Unitary multiplication isomorphism `WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω ≃ₗᵢ[ℂ]
Lp ℂ 2 (volume.restrict Ω)` sending `u ↦ e^{-φ₀} u` with inverse `v ↦ e^{φ₀} v`. -/
def gaugeEquiv (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  TauCeti.weightL2Isometry ℂ (volume.restrict Ω) (fun x ↦ Real.exp (-φ₀ x) ^ 2)
    (Eventually.of_forall fun x ↦ sq_pos_of_pos (Real.exp_pos (-φ₀ x)))
    (hφ.neg.exp.pow_const 2).aemeasurable

/-- Almost-everywhere action of `gaugeEquiv` as multiplication by `e^{-φ₀}`. -/
theorem gaugeEquiv_ae (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    gaugeEquiv φ₀ hφ Ω u =ᵐ[volume.restrict Ω]
      fun x ↦ (Real.exp (-φ₀ x) : ℂ) * u x := by
  have hcoe : (gaugeEquiv φ₀ hφ Ω u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ √(Real.exp (-φ₀ x) ^ 2) • u x :=
    TauCeti.coeFn_weightL2Isometry ℂ (volume.restrict Ω) (fun x ↦ Real.exp (-φ₀ x) ^ 2)
      (Eventually.of_forall fun x ↦ sq_pos_of_pos (Real.exp_pos (-φ₀ x)))
      (hφ.neg.exp.pow_const 2).aemeasurable u
  filter_upwards [hcoe] with x hx
  rw [hx, Real.sqrt_sq (Real.exp_pos _).le, Complex.real_smul]

/-- Almost-everywhere action of `(gaugeEquiv φ₀ hφ Ω).symm` with respect to Lebesgue measure
restricted to `Ω` as multiplication by `e^{φ₀}`. -/
theorem gaugeEquiv_symm_ae (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : Lp ℂ 2 (volume.restrict Ω)) :
    (gaugeEquiv φ₀ hφ Ω).symm v =ᵐ[volume.restrict Ω]
      fun x ↦ (Real.exp (φ₀ x) : ℂ) * v x := by
  have hcoe : ((gaugeEquiv φ₀ hφ Ω).symm v : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ (√(Real.exp (-φ₀ x) ^ 2))⁻¹ • v x :=
    TauCeti.coeFn_weightL2Isometry_symm ℂ (volume.restrict Ω) (fun x ↦ Real.exp (-φ₀ x) ^ 2)
      (Eventually.of_forall fun x ↦ sq_pos_of_pos (Real.exp_pos (-φ₀ x)))
      (hφ.neg.exp.pow_const 2).aemeasurable v
  filter_upwards [hcoe] with x hx
  rw [hx, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_neg, inv_inv, Complex.real_smul]

/-- Almost-everywhere action of `(gaugeEquiv φ₀ hφ Ω).symm` with respect to the weighted
measure on `Ω` as multiplication by `e^{φ₀}`. -/
theorem gaugeEquiv_symm_ae_weighted (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : Lp ℂ 2 (volume.restrict Ω)) :
    (gaugeEquiv φ₀ hφ Ω).symm v =ᵐ[weightedMeasure (fun x ↦ Real.exp (-φ₀ x)) Ω]
      fun x ↦ (Real.exp (φ₀ x) : ℂ) * v x :=
  (gaugeEquiv_symm_ae φ₀ hφ Ω v).filter_mono
    (weightedMeasure_ac_volume (fun x ↦ Real.exp (-φ₀ x)) Ω).ae_le

/-- `gaugeEquiv` preserves the `L²` norm. -/
theorem norm_gaugeEquiv (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ‖gaugeEquiv φ₀ hφ Ω u‖ = ‖u‖ :=
  (gaugeEquiv φ₀ hφ Ω).norm_map u

/-- `gaugeEquiv` preserves the complex `L²` inner product. -/
theorem inner_gaugeEquiv (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₁ u₂ : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ⟪gaugeEquiv φ₀ hφ Ω u₁, gaugeEquiv φ₀ hφ Ω u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ :=
  (gaugeEquiv φ₀ hφ Ω).inner_map_map u₁ u₂

/-- `(gaugeEquiv φ₀ hφ Ω).symm` preserves the complex `L²` inner product. -/
theorem inner_gaugeEquiv_symm (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v₁ v₂ : Lp ℂ 2 (volume.restrict Ω)) :
    ⟪(gaugeEquiv φ₀ hφ Ω).symm v₁, (gaugeEquiv φ₀ hφ Ω).symm v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ :=
  (gaugeEquiv φ₀ hφ Ω).symm.inner_map_map v₁ v₂

/-- Gauge-rotated strongly continuous semigroup `t ↦ e^{φ₀} U(t) e^{-φ₀}` on
`WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω` induced by a semigroup `U` on `L²(Ω)`. -/
def gaugeSemigroup (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω))) :
    StronglyContinuousSemigroup (WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :=
  U.similar ((gaugeEquiv φ₀ hφ Ω).symm.toContinuousLinearEquiv.restrictScalars' ℝ)

/-- Equational unfolding of `gaugeSemigroup`. -/
theorem gaugeSemigroup_def (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω))) :
    gaugeSemigroup φ₀ hφ Ω U =
      U.similar ((gaugeEquiv φ₀ hφ Ω).symm.toContinuousLinearEquiv.restrictScalars' ℝ) :=
  (rfl)

/-- Pointwise evaluation of `gaugeSemigroup`: `e^{φ₀} U(t) (e^{-φ₀} u)`. -/
@[simp]
theorem gaugeSemigroup_apply (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (t : ℝ≥0) (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    gaugeSemigroup φ₀ hφ Ω U t u =
      (gaugeEquiv φ₀ hφ Ω).symm (U t (gaugeEquiv φ₀ hφ Ω u)) := by
  rw [gaugeSemigroup_def, StronglyContinuousSemigroup.similar_apply_apply,
    ContinuousLinearEquiv.coe_restrictScalars',
    ContinuousLinearEquiv.coe_restrictScalars'_symm,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_symm]

/-- Real-time evaluation of `gaugeSemigroup` for any `t : ℝ`. -/
@[simp]
theorem gaugeSemigroup_realOperator_apply (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (t : ℝ) (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    (gaugeSemigroup φ₀ hφ Ω U).realOperator t u =
      (gaugeEquiv φ₀ hφ Ω).symm (U.realOperator t (gaugeEquiv φ₀ hφ Ω u)) := by
  rw [gaugeSemigroup_def, StronglyContinuousSemigroup.similar_realOperator_apply,
    ContinuousLinearEquiv.coe_restrictScalars',
    ContinuousLinearEquiv.coe_restrictScalars'_symm,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_symm]

/-- Almost-everywhere evaluation of `gaugeSemigroup` as multiplication by `e^{φ₀}` composed with
`U(t)` and multiplication by `e^{-φ₀}`. -/
theorem gaugeSemigroup_apply_ae (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (t : ℝ≥0) (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    (gaugeSemigroup φ₀ hφ Ω U t u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ (Real.exp (φ₀ x) : ℂ) * (U t (gaugeEquiv φ₀ hφ Ω u)) x := by
  rw [gaugeSemigroup_apply]
  exact gaugeEquiv_symm_ae φ₀ hφ Ω _

/-- The gauge-rotated semigroup is complex-linear whenever `U` is complex-linear. -/
theorem gaugeSemigroup_isComplexLinear (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_lin : U.IsComplexLinear) :
    (gaugeSemigroup φ₀ hφ Ω U).IsComplexLinear := by
  refine (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t z u ↦ ?_
  have h1 := gaugeSemigroup_apply φ₀ hφ Ω U t (z • u)
  have h2 := gaugeSemigroup_apply φ₀ hφ Ω U t u
  have hU := hU_lin.map_smul t z (gaugeEquiv φ₀ hφ Ω u)
  have h3 : (gaugeEquiv φ₀ hφ Ω).symm (U t (gaugeEquiv φ₀ hφ Ω (z • u))) =
      z • (gaugeEquiv φ₀ hφ Ω).symm (U t (gaugeEquiv φ₀ hφ Ω u)) := by
    rw [map_smul]
    exact congrArg (gaugeEquiv φ₀ hφ Ω).symm (hU.trans (congrArg _ rfl)) |>.trans (map_smul _ z _)
  exact h1.trans (h3.trans (congrArg (z • ·) h2.symm))

/-- Complex-linear isometric semigroup operators preserve the complex inner product by the
polarization identity. -/
theorem inner_eq_of_isComplexLinear_isometry (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_lin : U.IsComplexLinear)
    (hU_iso : ∀ (t : ℝ≥0) (v : Lp ℂ 2 (volume.restrict Ω)), ‖U t v‖ = ‖v‖)
    (t : ℝ≥0) (v₁ v₂ : Lp ℂ 2 (volume.restrict Ω)) :
    ⟪U t v₁, U t v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ := by
  let L : Lp ℂ 2 (volume.restrict Ω) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
    { toLinearMap := (U.complexLinearOperator hU_lin t).toLinearMap
      norm_map' := fun v ↦ by
        change ‖U.complexLinearOperator hU_lin t v‖ = ‖v‖
        rw [U.complexLinearOperator_apply]
        exact hU_iso t v }
  have h : ⟪U.complexLinearOperator hU_lin t v₁, U.complexLinearOperator hU_lin t v₂⟫_ℂ =
      ⟪v₁, v₂⟫_ℂ := L.inner_map_map v₁ v₂
  rw [U.complexLinearOperator_apply, U.complexLinearOperator_apply] at h
  exact h

/-- Each operator `gaugeSemigroup φ₀ hφ Ω U t` is an isometry whenever `U t` is an isometry. -/
theorem gaugeSemigroup_isometry (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_iso : ∀ (t : ℝ≥0) (v : Lp ℂ 2 (volume.restrict Ω)), ‖U t v‖ = ‖v‖)
    (t : ℝ≥0) (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ‖gaugeSemigroup φ₀ hφ Ω U t u‖ = ‖u‖ := by
  rw [gaugeSemigroup_apply, (gaugeEquiv φ₀ hφ Ω).symm.norm_map, hU_iso, norm_gaugeEquiv]

/-- Each real-time operator `(gaugeSemigroup φ₀ hφ Ω U).realOperator t` is an isometry whenever
`U` acts by isometries. -/
theorem gaugeSemigroup_realOperator_isometry (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_iso : ∀ (t : ℝ≥0) (v : Lp ℂ 2 (volume.restrict Ω)), ‖U t v‖ = ‖v‖)
    (t : ℝ) (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ‖(gaugeSemigroup φ₀ hφ Ω U).realOperator t u‖ = ‖u‖ := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  exact gaugeSemigroup_isometry φ₀ hφ Ω U hU_iso t.toNNReal u

/-- Each operator `gaugeSemigroup φ₀ hφ Ω U t` preserves the complex `WeightedL2` inner product
when `U` is complex-linear and isometric. -/
theorem gaugeSemigroup_inner_eq (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_lin : U.IsComplexLinear)
    (hU_iso : ∀ (t : ℝ≥0) (v : Lp ℂ 2 (volume.restrict Ω)), ‖U t v‖ = ‖v‖)
    (t : ℝ≥0) (u₁ u₂ : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ⟪gaugeSemigroup φ₀ hφ Ω U t u₁, gaugeSemigroup φ₀ hφ Ω U t u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ := by
  rw [gaugeSemigroup_apply, gaugeSemigroup_apply, inner_gaugeEquiv_symm,
    inner_eq_of_isComplexLinear_isometry Ω U hU_lin hU_iso, inner_gaugeEquiv]

/-- Each operator `gaugeSemigroup φ₀ hφ Ω U t` has operator norm `1` on a nontrivial weighted
space `WeightedL2` when `U` acts by isometries. -/
theorem gaugeSemigroup_opNorm_eq_one (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_iso : ∀ (t : ℝ≥0) (v : Lp ℂ 2 (volume.restrict Ω)), ‖U t v‖ = ‖v‖)
    [Nontrivial (WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω)] (t : ℝ≥0) :
    ‖gaugeSemigroup φ₀ hφ Ω U t‖ = 1 := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one (fun u ↦ ?_) (fun N hN hbound ↦ ?_)
  · rw [gaugeSemigroup_isometry φ₀ hφ Ω U hU_iso, one_mul]
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω)
    have hpos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
    have h1 : ‖u₀‖ ≤ N * ‖u₀‖ := by
      simpa only [gaugeSemigroup_isometry φ₀ hφ Ω U hU_iso] using hbound u₀
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h1) hpos

/-- Domain characterization of the gauge-rotated generator: `u` lies in the generator domain of
`gaugeSemigroup φ₀ hφ Ω U` iff `e^{-φ₀} u` lies in `U.domain`. -/
theorem gaugeSemigroup_mem_domain_iff (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    u ∈ (gaugeSemigroup φ₀ hφ Ω U).domain ↔ gaugeEquiv φ₀ hφ Ω u ∈ U.domain := by
  rw [gaugeSemigroup_def, StronglyContinuousSemigroup.mem_similar_domain_iff,
    ContinuousLinearEquiv.coe_restrictScalars'_symm,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_symm]

/-- Generator conjugation identity: the generator of `gaugeSemigroup φ₀ hφ Ω U` acts on its
domain as `e^{φ₀} ∘ U.generator ∘ e^{-φ₀}`. -/
theorem gaugeSemigroup_generator_apply (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    {u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω}
    (hu : u ∈ (gaugeSemigroup φ₀ hφ Ω U).domain) :
    (gaugeSemigroup φ₀ hφ Ω U).generator
        ⟨u, by rw [(gaugeSemigroup φ₀ hφ Ω U).generator_domain]; exact hu⟩ =
      (gaugeEquiv φ₀ hφ Ω).symm (U.generator ⟨gaugeEquiv φ₀ hφ Ω u, by
        rw [U.generator_domain]
        exact (gaugeSemigroup_mem_domain_iff φ₀ hφ Ω U u).mp hu⟩) := by
  let e := (gaugeEquiv φ₀ hφ Ω).symm.toContinuousLinearEquiv.restrictScalars' ℝ
  have hu' : u ∈ (U.similar e).domain := by
    rwa [← gaugeSemigroup_def]
  have heq : ∀ (S₁ S₂ : StronglyContinuousSemigroup (WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω))
      (_ : S₁ = S₂) (hu₁ : u ∈ S₁.domain) (hu₂ : u ∈ S₂.domain),
      S₁.generator ⟨u, by rw [S₁.generator_domain]; exact hu₁⟩ =
        S₂.generator ⟨u, by rw [S₂.generator_domain]; exact hu₂⟩ := by
    rintro S₁ S₂ rfl hu₁ hu₂
    rfl
  rw [heq (gaugeSemigroup φ₀ hφ Ω U) (U.similar e) (gaugeSemigroup_def φ₀ hφ Ω U) hu hu',
    StronglyContinuousSemigroup.similar_generator_apply U e hu',
    ContinuousLinearEquiv.coe_restrictScalars',
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  refine congrArg (gaugeEquiv φ₀ hφ Ω).symm (congrArg U.generator (Subtype.ext ?_))
  change e.symm u = gaugeEquiv φ₀ hφ Ω u
  dsimp only [e]
  rw [ContinuousLinearEquiv.coe_restrictScalars'_symm,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_symm]

/-- Closed Duhamel integral representation for any classical solution of the inhomogeneous TDLPT
equation `∂_t u = gen(S_L) u - i Q` with initial value `u 0 = u₀`. -/
theorem tdlpt_duhamel_solution (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    {Q u : ℝ → WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω}
    {u₀ : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω}
    (hQ : ContinuousOn Q (Ici 0))
    (hu : IsInhomogeneousClassicalSolution (gaugeSemigroup φ₀ hφ Ω U).generator
      (fun s ↦ (-Complex.I) • Q s) u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = (gaugeSemigroup φ₀ hφ Ω U).realOperator t u₀ +
      ∫ s in (0 : ℝ)..t,
        (gaugeSemigroup φ₀ hφ Ω U).realOperator (t - s) ((-Complex.I) • Q s) := by
  have hf_cont : ContinuousOn (fun s ↦ (-Complex.I) • Q s) (Ici 0) :=
    hQ.const_smul (-Complex.I)
  rw [hu.eq_duhamel hf_cont ht,
    (gaugeSemigroup φ₀ hφ Ω U).duhamel_eq_add_intervalIntegral _ u₀ ht]

/-- Specialization of `tdlpt_duhamel_solution` to zero initial condition `u₀ = 0`, pulling `-i`
outside the integral via complex linearity of `U`. -/
theorem tdlpt_duhamel_solution_zero_init (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_lin : U.IsComplexLinear)
    {Q u : ℝ → WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω}
    (hQ : ContinuousOn Q (Ici 0))
    (hu : IsInhomogeneousClassicalSolution (gaugeSemigroup φ₀ hφ Ω U).generator
      (fun s ↦ (-Complex.I) • Q s) 0 u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = (-Complex.I) • ∫ s in (0 : ℝ)..t,
      (gaugeEquiv φ₀ hφ Ω).symm (U.realOperator (t - s) (gaugeEquiv φ₀ hφ Ω (Q s))) := by
  have hS_lin := gaugeSemigroup_isComplexLinear φ₀ hφ Ω U hU_lin
  have hsol := tdlpt_duhamel_solution φ₀ hφ Ω U hQ hu ht
  rw [map_zero, zero_add] at hsol
  rw [hsol]
  have h_eq :
      (fun s ↦ (gaugeSemigroup φ₀ hφ Ω U).realOperator (t - s) ((-Complex.I) • Q s)) =
      (fun s ↦ (-Complex.I) •
        (gaugeEquiv φ₀ hφ Ω).symm (U.realOperator (t - s) (gaugeEquiv φ₀ hφ Ω (Q s)))) := by
    funext s
    exact (hS_lin.realOperator_map_smul (t - s) (-Complex.I) (Q s)).trans
      (congrArg ((-Complex.I) • ·) (gaugeSemigroup_realOperator_apply φ₀ hφ Ω U (t - s) (Q s)))
  rw [h_eq]
  exact intervalIntegral.integral_smul (-Complex.I) _

/-- Classical solvability of the inhomogeneous TDLPT evolution problem via Duhamel's formula
whenever `u₀` and `Q(s)` lie in the generator domain with continuous generator image. -/
theorem tdlpt_duhamel_isClassicalSolution (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_lin : U.IsComplexLinear)
    {Q : ℝ → WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω}
    {u₀ : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω}
    (hu₀ : u₀ ∈ (gaugeSemigroup φ₀ hφ Ω U).domain)
    (hQ : ContinuousOn Q (Ici 0))
    (hAQ : ∃ g : ℝ → WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω,
      ContinuousOn g (Ici 0) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ hs : Q s ∈ (gaugeSemigroup φ₀ hφ Ω U).domain,
        (gaugeSemigroup φ₀ hφ Ω U).generator ⟨Q s, by
          rw [(gaugeSemigroup φ₀ hφ Ω U).generator_domain]; exact hs⟩ = g s) :
    IsInhomogeneousClassicalSolution (gaugeSemigroup φ₀ hφ Ω U).generator
      (fun s ↦ (-Complex.I) • Q s) u₀
      ((gaugeSemigroup φ₀ hφ Ω U).duhamel (fun s ↦ (-Complex.I) • Q s) u₀) := by
  let S := gaugeSemigroup φ₀ hφ Ω U
  have hS_lin := gaugeSemigroup_isComplexLinear φ₀ hφ Ω U hU_lin
  obtain ⟨g, hg_cont, hg_eq⟩ := hAQ
  refine S.isInhomogeneousClassicalSolution_duhamel hu₀ (hQ.const_smul (-Complex.I))
    ⟨fun s ↦ (-Complex.I) • g s, hg_cont.const_smul (-Complex.I), fun s hs ↦ ?_⟩
  obtain ⟨hQs, hQ_eq⟩ := hg_eq s hs
  have hmemC : Q s ∈ S.complexDomain hS_lin := (S.mem_complexDomain_iff hS_lin _).mpr hQs
  have hImemC : (-Complex.I) • Q s ∈ S.complexDomain hS_lin :=
    (S.complexDomain hS_lin).smul_mem (-Complex.I) hmemC
  have hImem : (-Complex.I) • Q s ∈ S.domain := (S.mem_complexDomain_iff hS_lin _).mp hImemC
  refine ⟨hImem, ?_⟩
  have hmemG : Q s ∈ (S.complexGenerator hS_lin).domain := by
    rw [S.complexGenerator_domain hS_lin]
    exact hmemC
  have hImemG : (-Complex.I) • Q s ∈ (S.complexGenerator hS_lin).domain := by
    rw [S.complexGenerator_domain hS_lin]
    exact hImemC
  have h1 : S.generator ⟨(-Complex.I) • Q s, by rw [S.generator_domain]; exact hImem⟩ =
      S.complexGenerator hS_lin ⟨(-Complex.I) • Q s, hImemG⟩ :=
    (S.complexGenerator_apply hS_lin ⟨(-Complex.I) • Q s, hImemG⟩).symm
  have hmk : (⟨(-Complex.I) • Q s, hImemG⟩ : (S.complexGenerator hS_lin).domain) =
      (-Complex.I) • ⟨Q s, hmemG⟩ := Subtype.ext rfl
  rw [h1, hmk, (S.complexGenerator hS_lin).map_smul,
    S.complexGenerator_apply hS_lin ⟨Q s, hmemG⟩]
  exact congrArg ((-Complex.I) • ·) hQ_eq

end WeightedSpaceAndGaugeSemigroup

section ExpectationEvolutionAndBoundaryCurrent

variable {d : ℕ}

private lemma memLp_constOne_weightedMeasure (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hψ : MemLp ψ₀ 2 (volume.restrict Ω)) :
    MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) 2 (weightedMeasure ψ₀ Ω) := by
  rw [memLp_iff, weightedMeasure_def]
  have hsq : AEMeasurable (fun x ↦ ψ₀ x ^ 2) (volume.restrict Ω) :=
    hψ.aestronglyMeasurable.aemeasurable.pow_const 2
  rw [← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity (volume.restrict Ω)
    (fun x ↦ ψ₀ x ^ 2) hsq aestronglyMeasurable_const]
  have hm : AEStronglyMeasurable (fun x ↦ √(ψ₀ x ^ 2) • (1 : ℂ)) (volume.restrict Ω) :=
    hsq.sqrt.aestronglyMeasurable.smul aestronglyMeasurable_const
  have heq : eLpNorm (fun x ↦ √(ψ₀ x ^ 2) • (1 : ℂ)) 2 (volume.restrict Ω) =
      eLpNorm ψ₀ 2 (volume.restrict Ω) := by
    refine eLpNorm_congr_norm_ae hm hψ.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs, abs_abs]
  rw [heq]
  exact hψ.eLpNorm_lt_top

private lemma memLp_complex_of_real {ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hψ : MemLp ψ₀ 2 μ) :
    MemLp (fun x ↦ (ψ₀ x : ℂ)) 2 μ := by
  have hm : AEStronglyMeasurable (fun x ↦ (ψ₀ x : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hψ.aestronglyMeasurable
  have heq : eLpNorm (fun x ↦ (ψ₀ x : ℂ)) 2 μ = eLpNorm ψ₀ 2 μ :=
    eLpNorm_congr_norm_ae hm hψ.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      simp [Complex.norm_real])
  rw [memLp_iff, heq]
  exact hψ.eLpNorm_lt_top

/-- Constant function `1` embedded in `WeightedL2 ψ₀ Ω` when `ψ₀ ∈ L²(Ω)`. -/
def constOneWeighted (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hψ : MemLp ψ₀ 2 (volume.restrict Ω)) :
    WeightedL2 ψ₀ Ω :=
  (memLp_constOne_weightedMeasure ψ₀ Ω hψ).toLp (fun _ ↦ (1 : ℂ))

/-- Real ground-state wave function `ψ₀` embedded as a complex element of `Lp ℂ 2
(volume.restrict Ω)`. -/
def groundStateLp (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hψ : MemLp ψ₀ 2 (volume.restrict Ω)) :
    Lp ℂ 2 (volume.restrict Ω) :=
  (memLp_complex_of_real hψ).toLp (fun x ↦ (ψ₀ x : ℂ))

/-- Weighted expectation `⟨u⟩_{ψ₀}` coincides with the `WeightedL2` inner product against
`constOneWeighted`. -/
theorem weightedExpectation_eq_inner (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hψ : MemLp ψ₀ 2 (volume.restrict Ω))
    (u : WeightedL2 ψ₀ Ω) :
    weightedExpectation ψ₀ Ω (u : EuclideanSpace ℝ (Fin d) → ℂ) =
      ⟪constOneWeighted ψ₀ Ω hψ, u⟫_ℂ := by
  symm
  rw [L2.inner_def]
  have h1 : ∀ᵐ x ∂(weightedMeasure ψ₀ Ω),
      ⟪(constOneWeighted ψ₀ Ω hψ) x, u x⟫_ℂ = u x := by
    filter_upwards [MemLp.coeFn_toLp (memLp_constOne_weightedMeasure ψ₀ Ω hψ)] with x hx
    dsimp only [constOneWeighted] at *
    rw [hx, RCLike.inner_apply, map_one, mul_one]
  let ufun : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ u x
  have hμ : (∫ x, (u : EuclideanSpace ℝ (Fin d) → ℂ) x ∂(weightedMeasure ψ₀ Ω)) =
      ∫ x, ufun x ∂((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2))) :=
    congrArg (fun ν ↦ ∫ x, ufun x ∂ν) (weightedMeasure_def ψ₀ Ω)
  rw [integral_congr_ae h1, hμ]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2)) (volume.restrict Ω) :=
    (hψ.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) ufun,
    weightedExpectation_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [ufun]
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]

/-- Weighted expectation of a square-integrable function `f` equals the `WeightedL2` inner
product of `constOneWeighted` with the `Lp` class of `f`. -/
theorem weightedExpectation_memLp_eq_inner (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hψ : MemLp ψ₀ 2 (volume.restrict Ω))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 (weightedMeasure ψ₀ Ω)) :
    weightedExpectation ψ₀ Ω f =
      ⟪constOneWeighted ψ₀ Ω hψ, hf.toLp f⟫_ℂ := by
  rw [← weightedExpectation_eq_inner ψ₀ Ω hψ (hf.toLp f),
    weightedExpectation_def, weightedExpectation_def]
  refine integral_congr_ae ?_
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2)) (volume.restrict Ω) :=
    (hψ.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
  let g : EuclideanSpace ℝ (Fin d) → ℂ := hf.toLp f
  have hg : ∀ᵐ x ∂(weightedMeasure ψ₀ Ω), g x = f x := MemLp.coeFn_toLp hf
  have hg' : ∀ᵐ x ∂((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2)),
      g x = f x := by
    rwa [weightedMeasure_def] at hg
  have hae : ∀ᵐ x ∂(volume.restrict Ω),
      ENNReal.ofReal (ψ₀ x ^ 2) ≠ 0 → (hf.toLp f) x = f x :=
    (ae_withDensity_iff' hmeas).1 hg'
  filter_upwards [hae] with x hx
  by_cases hw : ENNReal.ofReal (ψ₀ x ^ 2) = 0
  · have hsq0 : ψ₀ x ^ 2 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hw) (sq_nonneg _)
    simp [hsq0]
  · rw [hx hw]

/-- `gaugeEquiv` maps `constOneWeighted` for `ψ₀ = e^{-φ₀}` to the ground state `groundStateLp`
in `Lp ℂ 2 (volume.restrict Ω)`. -/
theorem gaugeEquiv_constOneWeighted (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hψ : MemLp (fun x ↦ Real.exp (-φ₀ x)) 2 (volume.restrict Ω)) :
    gaugeEquiv φ₀ hφ Ω (constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ) =
      groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ := by
  refine Lp.ext ?_
  have h1 : (constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℂ) :=
    (MemLp.coeFn_toLp (memLp_constOne_weightedMeasure _ Ω hψ)).filter_mono
      (volume_ac_weightedMeasure_exp φ₀ hφ Ω).ae_le
  have h2 := gaugeEquiv_ae φ₀ hφ Ω (constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ)
  have h3 : (groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] fun x ↦ (Real.exp (-φ₀ x) : ℂ) :=
    MemLp.coeFn_toLp (memLp_complex_of_real hψ)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx2, hx1, mul_one, hx3]

/-- Ground-state expectation invariance under the gauge-rotated semigroup: if `U` is unitary and
fixes the ground state `ψ₀`, then `⟨e^{-i t L} q⟩_{ψ₀} = ⟨q⟩_{ψ₀}`. -/
theorem weighted_expectation_gaugeSemigroup_eq (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hψ : MemLp (fun x ↦ Real.exp (-φ₀ x)) 2 (volume.restrict Ω))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_unitary : ∀ (t : ℝ≥0) (v₁ v₂ : Lp ℂ 2 (volume.restrict Ω)),
      ⟪U t v₁, U t v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ)
    (hU_inv : ∀ t : ℝ≥0,
      U t (groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ) =
        groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ)
    (t : ℝ≥0) (q : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ,
      gaugeSemigroup φ₀ hφ Ω U t q⟫_ℂ =
    ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ, q⟫_ℂ := by
  let ψ₀ := fun x ↦ Real.exp (-φ₀ x)
  calc ⟪constOneWeighted ψ₀ Ω hψ, gaugeSemigroup φ₀ hφ Ω U t q⟫_ℂ
      = ⟪gaugeEquiv φ₀ hφ Ω (constOneWeighted ψ₀ Ω hψ),
          gaugeEquiv φ₀ hφ Ω (gaugeSemigroup φ₀ hφ Ω U t q)⟫_ℂ :=
        (inner_gaugeEquiv φ₀ hφ Ω _ _).symm
    _ = ⟪groundStateLp ψ₀ Ω hψ, U t (gaugeEquiv φ₀ hφ Ω q)⟫_ℂ := by
        rw [gaugeSemigroup_apply, LinearIsometryEquiv.apply_symm_apply,
          gaugeEquiv_constOneWeighted]
    _ = ⟪U t (groundStateLp ψ₀ Ω hψ), U t (gaugeEquiv φ₀ hφ Ω q)⟫_ℂ := by
        rw [hU_inv t]
    _ = ⟪groundStateLp ψ₀ Ω hψ, gaugeEquiv φ₀ hφ Ω q⟫_ℂ := hU_unitary t _ _
    _ = ⟪gaugeEquiv φ₀ hφ Ω (constOneWeighted ψ₀ Ω hψ), gaugeEquiv φ₀ hφ Ω q⟫_ℂ := by
        rw [gaugeEquiv_constOneWeighted]
    _ = ⟪constOneWeighted ψ₀ Ω hψ, q⟫_ℂ := inner_gaugeEquiv φ₀ hφ Ω _ _

/-- Real-time form of ground-state expectation invariance under `gaugeSemigroup`. -/
theorem weighted_expectation_gaugeSemigroup_realOperator_eq (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hψ : MemLp (fun x ↦ Real.exp (-φ₀ x)) 2 (volume.restrict Ω))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_unitary : ∀ (t : ℝ≥0) (v₁ v₂ : Lp ℂ 2 (volume.restrict Ω)),
      ⟪U t v₁, U t v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ)
    (hU_inv : ∀ t : ℝ≥0,
      U t (groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ) =
        groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ)
    (t : ℝ) (q : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ,
      (gaugeSemigroup φ₀ hφ Ω U).realOperator t q⟫_ℂ =
    ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ, q⟫_ℂ := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  exact weighted_expectation_gaugeSemigroup_eq φ₀ hφ Ω hψ U hU_unitary hU_inv t.toNNReal q

/-- Integral evolution identity for the expectation value of a Duhamel solution: for `0 ≤ t`,
`⟨u(t)⟩_{ψ₀} = ⟨u₀⟩_{ψ₀} - i ∫_0^t ⟨Q(s)⟩_{ψ₀} ds`. -/
theorem expectation_duhamel_integral_eq (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hψ : MemLp (fun x ↦ Real.exp (-φ₀ x)) 2 (volume.restrict Ω))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_unitary : ∀ (t : ℝ≥0) (v₁ v₂ : Lp ℂ 2 (volume.restrict Ω)),
      ⟪U t v₁, U t v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ)
    (hU_inv : ∀ t : ℝ≥0,
      U t (groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ) =
        groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ)
    (Q : ℝ → WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) (hQ : ContinuousOn Q (Ici 0))
    (u₀ : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) {t : ℝ} (ht : 0 ≤ t) :
    ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ,
      (gaugeSemigroup φ₀ hφ Ω U).duhamel (fun s ↦ (-Complex.I) • Q s) u₀ t⟫_ℂ =
    ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ, u₀⟫_ℂ -
      Complex.I * ∫ s in (0 : ℝ)..t,
        ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ, Q s⟫_ℂ := by
  let S := gaugeSemigroup φ₀ hφ Ω U
  let c := constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ
  rw [S.duhamel_eq_add_intervalIntegral (fun s ↦ (-Complex.I) • Q s) u₀ ht, inner_add_right,
    weighted_expectation_gaugeSemigroup_realOperator_eq φ₀ hφ Ω hψ U hU_unitary hU_inv t u₀]
  have hcont : ContinuousOn (fun s ↦ S.realOperator (t - s) ((-Complex.I) • Q s)) (Icc 0 t) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      ((hQ.const_smul (-Complex.I)).mono Icc_subset_Ici_self)
  have hiiv : IntervalIntegrable
      (fun s ↦ S.realOperator (t - s) ((-Complex.I) • Q s)) volume 0 t :=
    (uIcc_of_le ht ▸ hcont).intervalIntegrable
  have hL : ⟪c, ∫ s in (0 : ℝ)..t, S.realOperator (t - s) ((-Complex.I) • Q s)⟫_ℂ =
      ∫ s in (0 : ℝ)..t, ⟪c, S.realOperator (t - s) ((-Complex.I) • Q s)⟫_ℂ := by
    have hc := ((innerSL ℂ c).restrictScalars ℝ).intervalIntegral_comp_comm hiiv
    exact hc.symm
  rw [hL]
  have hcongr : ∫ s in (0 : ℝ)..t, ⟪c, S.realOperator (t - s) ((-Complex.I) • Q s)⟫_ℂ =
      ∫ s in (0 : ℝ)..t, (-Complex.I) * ⟪c, Q s⟫_ℂ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [weighted_expectation_gaugeSemigroup_realOperator_eq φ₀ hφ Ω hψ U hU_unitary hU_inv,
      inner_smul_right]
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

/-- Expectation-value evolution ODE: for `t > 0` and continuous `Q` on `[0, ∞)`,
`i ∂_t ⟨u(t)⟩_{ψ₀} = ⟨Q(t)⟩_{ψ₀}`. -/
theorem expectation_evolution_ode (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hψ : MemLp (fun x ↦ Real.exp (-φ₀ x)) 2 (volume.restrict Ω))
    (U : StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU_unitary : ∀ (t : ℝ≥0) (v₁ v₂ : Lp ℂ 2 (volume.restrict Ω)),
      ⟪U t v₁, U t v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ)
    (hU_inv : ∀ t : ℝ≥0,
      U t (groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ) =
        groundStateLp (fun x ↦ Real.exp (-φ₀ x)) Ω hψ)
    (Q : ℝ → WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) (hQ : ContinuousOn Q (Ici 0))
    (u₀ : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) {t : ℝ} (ht : 0 < t) :
    Complex.I * deriv (fun τ ↦
        ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ,
          (gaugeSemigroup φ₀ hφ Ω U).duhamel (fun s ↦ (-Complex.I) • Q s) u₀ τ⟫_ℂ) t =
      ⟪constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ, Q t⟫_ℂ := by
  let c := constOneWeighted (fun x ↦ Real.exp (-φ₀ x)) Ω hψ
  let g : ℝ → ℂ := fun s ↦ ⟪c, Q s⟫_ℂ
  have hg_cont : ContinuousOn g (Ici 0) := (innerSL ℂ c).continuous.comp_continuousOn hQ
  have hiiv : IntervalIntegrable g volume 0 t :=
    (uIcc_of_le ht.le ▸ (hg_cont.mono Icc_subset_Ici_self)).intervalIntegrable
  have hg_at : ContinuousAt g t := (hg_cont t ht.le).continuousAt (Ici_mem_nhds ht)
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
    (hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hftc : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hiiv hmeas hg_at
  have hlin := ((hasDerivAt_const t ⟪c, u₀⟫_ℂ).sub (hftc.const_mul Complex.I)).congr_deriv
    (by ring : 0 - Complex.I * g t = -Complex.I * g t)
  have heq : (fun τ ↦ ⟪c, (gaugeSemigroup φ₀ hφ Ω U).duhamel (fun s ↦ (-Complex.I) • Q s) u₀ τ⟫_ℂ)
      =ᶠ[𝓝 t] ((fun _ ↦ ⟪c, u₀⟫_ℂ) - fun τ ↦ Complex.I * ∫ s in (0 : ℝ)..τ, g s) := by
    refine Eventually.mono (Ioi_mem_nhds ht) fun τ hτ ↦ ?_
    exact expectation_duhamel_integral_eq φ₀ hφ Ω hψ U hU_unitary hU_inv Q hQ u₀ hτ.le
  have hderiv := hlin.congr_of_eventuallyEq heq
  rw [hderiv.deriv]
  calc Complex.I * (-Complex.I * g t)
      = -(Complex.I * Complex.I) * g t := by ring
    _ = g t := by rw [Complex.I_mul_I]; ring

/-- Pointwise divergence identity: `∑ i, ∂_i (e^{-2 φ₀} ∂_i u) = -2 (ℒ u) e^{-2 φ₀}`. -/
theorem gaugeOp_mul_exp_eq_neg_half_div (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d))
    (hφ : DifferentiableAt ℝ φ₀ x)
    (hu : ∀ i : Fin d, DifferentiableAt ℝ (partialDir i u) x) :
    ∑ i : Fin d, partialDir i (fun y ↦
        ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i u y) x =
      -2 * gaugeOp φ₀ u x * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) := by
  have hexp_sq : (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ)) =
      fun y ↦ ((Real.exp (-2 * φ₀ y) : ℝ) : ℂ) := by
    funext y
    rw [← Real.exp_nat_mul]
    ring_nf
  have hfd_w : HasFDerivAt (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((Real.exp (-2 * φ₀ x)) • ((-2 : ℝ) • fderiv ℝ φ₀ x))) x := by
    rw [hexp_sq]
    have h1 : HasFDerivAt (fun y ↦ -2 * φ₀ y) ((-2 : ℝ) • fderiv ℝ φ₀ x) x :=
      hφ.hasFDerivAt.const_smul (-2 : ℝ)
    have h2 : HasFDerivAt (fun y ↦ Real.exp (-2 * φ₀ y))
        ((Real.exp (-2 * φ₀ x)) • ((-2 : ℝ) • fderiv ℝ φ₀ x)) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-2 * φ₀ x)).comp_hasFDerivAt x h1
    exact Complex.ofRealCLM.hasFDerivAt.comp x h2
  have hdiff_w : DifferentiableAt ℝ (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ)) x :=
    hfd_w.differentiableAt
  have hpartial_w : ∀ i : Fin d,
      partialDir i (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ)) x =
        -2 * partialDir i (fun y ↦ (φ₀ y : ℂ)) x * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) := by
    intro i
    have hφc : partialDir i (fun y ↦ (φ₀ y : ℂ)) x = (fderiv ℝ φ₀ x (stdBasis i) : ℂ) := by
      have hcomp : HasFDerivAt (fun y ↦ (φ₀ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ₀ x)) x :=
        (Complex.ofRealCLM.hasFDerivAt (x := φ₀ x)).comp x hφ.hasFDerivAt
      rw [partialDir_def, hcomp.fderiv]
      rfl
    rw [partialDir_def, hfd_w.fderiv, hφc]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply]
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hsum : ∀ i : Fin d,
      partialDir i (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i u y) x =
        ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (partialDir i u) x -
          2 * partialDir i (fun y ↦ (φ₀ y : ℂ)) x * partialDir i u x *
            ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [partialDir_mul i hdiff_w (hu i), hpartial_w i]
    ring
  have h_eq1 : ∑ i : Fin d, ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (partialDir i u) x =
      ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * laplacian u x := by
    rw [laplacian_def, Finset.mul_sum]
  have h_eq2 : ∑ i : Fin d, 2 * partialDir i (fun y ↦ (φ₀ y : ℂ)) x * partialDir i u x *
      ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) =
      2 * gradDot (fun y ↦ (φ₀ y : ℂ)) u x * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) := by
    rw [gradDot_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc ∑ i : Fin d, partialDir i (fun y ↦
        ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i u y) x
      = ∑ i : Fin d, (((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (partialDir i u) x -
          2 * partialDir i (fun y ↦ (φ₀ y : ℂ)) x * partialDir i u x *
            ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun i _ ↦ hsum i
    _ = ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * laplacian u x -
          2 * gradDot (fun y ↦ (φ₀ y : ℂ)) u x * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_sub_distrib, h_eq1, h_eq2]
    _ = -2 * gaugeOp φ₀ u x * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) := by
        rw [gaugeOp_def]
        ring

/-- Vanishing volume divergence of the weighted probability flux `ψ₀^2 ∇Φ_n` from the PDE and
expectation-value evolution ODE. -/
theorem volume_divergence_eq_zero_of_expectation_ode
    (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : MeasurableSet Ω) (Φ Q : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (t : ℝ)
    (h_ode : Complex.I * deriv (fun τ ↦
        weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Φ x τ)) t =
      weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Q x t))
    (h_comm : ∫ x in Ω, Complex.I * deriv (fun τ ↦ Φ x τ) t *
        ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) =
      Complex.I * deriv (fun τ ↦
        weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Φ x τ)) t)
    (h_pde : ∀ x ∈ Ω, Complex.I * deriv (fun τ ↦ Φ x τ) t =
      gaugeOp φ₀ (fun y ↦ Φ y t) x + Q x t)
    (hφ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ φ₀ x)
    (hΦ_diff : ∀ x ∈ Ω, ∀ i : Fin d,
      DifferentiableAt ℝ (partialDir i (fun y ↦ Φ y t)) x)
    (h_div_int : IntegrableOn (fun x ↦ ∑ i : Fin d,
      partialDir i (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) *
        partialDir i (fun z ↦ Φ z t) y) x) Ω)
    (hQ_int : IntegrableOn (fun x ↦ Q x t * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ)) Ω) :
    ∫ x in Ω, ∑ i : Fin d, partialDir i (fun y ↦
      ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z t) y) x = 0 := by
  let w : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ)
  let divF : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ i : Fin d,
    partialDir i (fun y ↦ w y * partialDir i (fun z ↦ Φ z t) y) x
  have h_pt : EqOn (fun x ↦ Complex.I * deriv (fun τ ↦ Φ x τ) t * w x)
      (fun x ↦ (-(1 / 2 : ℂ)) * divF x + Q x t * w x) Ω := by
    intro x hx
    have hdiv := gaugeOp_mul_exp_eq_neg_half_div φ₀ (fun z ↦ Φ z t) x (hφ_diff x hx)
      (hΦ_diff x hx)
    dsimp only
    rw [h_pde x hx, add_mul]
    have hL : gaugeOp φ₀ (fun y ↦ Φ y t) x * w x = -(1 / 2 : ℂ) * divF x := by
      dsimp only [divF, w]
      rw [hdiv]
      ring
    rw [hL]
  have h_int_eq : ∫ x in Ω, Complex.I * deriv (fun τ ↦ Φ x τ) t * w x =
      (-(1 / 2 : ℂ)) * (∫ x in Ω, divF x) + ∫ x in Ω, Q x t * w x := by
    rw [setIntegral_congr_fun hΩ h_pt,
      integral_add (h_div_int.const_mul (-(1 / 2 : ℂ))) hQ_int, integral_const_mul]
  have h_lhs : ∫ x in Ω, Complex.I * deriv (fun τ ↦ Φ x τ) t * w x =
      ∫ x in Ω, Q x t * w x := by
    simpa only [w, weightedExpectation_def] using h_comm.trans h_ode
  have h_half : (-(1 / 2 : ℂ)) * (∫ x in Ω, divF x) = 0 := by
    linear_combination h_lhs - h_int_eq
  exact (mul_eq_zero.mp h_half).resolve_left (by norm_num)

/-- Gauss--Ostrogradsky divergence identity on a coordinate box
`Ω = (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b` for the weighted gradient flux
`ψ₀^2 ∇u`. -/
theorem box_divergence_eq_boundary_flux {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (ψ₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) (hs : s.Countable)
    (Hc : ∀ i : Fin (n + 1), ContinuousOn
      (fun x ↦ ((ψ₀ x ^ 2 : ℝ) : ℂ) * partialDir i u x)
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b))
    (Hd : ∀ x ∈ interior ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b) \ s,
      ∀ i : Fin (n + 1), DifferentiableAt ℝ
        (fun y ↦ ((ψ₀ y ^ 2 : ℝ) : ℂ) * partialDir i u y) x)
    (Hi : IntegrableOn (fun x ↦ ∑ i : Fin (n + 1), partialDir i
      (fun y ↦ ((ψ₀ y ^ 2 : ℝ) : ℂ) * partialDir i u y) x)
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b)) :
    ∫ x in (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b,
      ∑ i : Fin (n + 1), partialDir i (fun y ↦
        ((ψ₀ y ^ 2 : ℝ) : ℂ) * partialDir i u y) x =
    ∑ i : Fin (n + 1),
      ((∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          ((ψ₀ (WithLp.toLp 2 (Fin.insertNth i (b i) y)) ^ 2 : ℝ) : ℂ) *
            partialDir i u (WithLp.toLp 2 (Fin.insertNth i (b i) y))) -
        ∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          ((ψ₀ (WithLp.toLp 2 (Fin.insertNth i (a i) y)) ^ 2 : ℝ) : ℂ) *
            partialDir i u (WithLp.toLp 2 (Fin.insertNth i (a i) y))) := by
  let e : (Fin (n + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℂ) := fun y i ↦
    ((ψ₀ (e y) ^ 2 : ℝ) : ℂ) * partialDir i u (e y)
  let F' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℂ) := fun y ↦
    ContinuousLinearMap.pi fun i ↦
      (fderiv ℝ (fun z ↦ ((ψ₀ z ^ 2 : ℝ) : ℂ) * partialDir i u z) (e y)).comp
        (e : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  have he_coe : (e : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) = WithLp.toLp 2 := rfl
  have he_pre : e ⁻¹' ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b) = Set.Icc a b := by
    ext y
    simp [e]
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have he_mp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
  have hF_deriv_apply : ∀ y (i : Fin (n + 1)),
      F' y (Pi.single i (1 : ℝ)) i =
        partialDir i (fun z ↦ ((ψ₀ z ^ 2 : ℝ) : ℂ) * partialDir i u z) (e y) := by
    intro y i
    have hsingle : (e : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (Pi.single i (1 : ℝ)) = stdBasis i := by
      change e (Pi.single i (1 : ℝ)) = stdBasis i
      rw [he_coe, PiLp.toLp_single, stdBasis_def]
    dsimp only [F']
    rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, hsingle, partialDir_def]
  have hvol : ∫ x in (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b,
      ∑ i : Fin (n + 1), partialDir i (fun z ↦ ((ψ₀ z ^ 2 : ℝ) : ℂ) * partialDir i u z) x =
      ∫ y in Set.Icc a b, ∑ i : Fin (n + 1), F' y (Pi.single i (1 : ℝ)) i := by
    rw [← he_mp.setIntegral_preimage_emb he_emb _
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b), he_pre]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    exact Finset.sum_congr rfl fun i _ ↦ (hF_deriv_apply y i).symm
  have hHc : ContinuousOn F (Set.Icc a b) := by
    rw [continuousOn_pi]
    intro i
    exact (Hc i).comp e.continuousOn fun y hy ↦ by
      dsimp only [e]
      change (EuclideanSpace.equiv (Fin (n + 1)) ℝ)
        ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm y) ∈ Set.Icc a b
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hy
  have hHd : ∀ y ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ (e ⁻¹' s),
      HasFDerivAt F (F' y) y := by
    intro y hy
    rw [hasFDerivAt_pi]
    intro i
    have hy_int : e y ∈ interior ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b) := by
      have hopen : interior (Set.Icc a b) = Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := by
        rw [← pi_univ_Icc, interior_pi_set (@finite_univ (Fin _) _)]
        simp [interior_Icc]
      have hy_pre : y ∈ interior (Set.Icc a b) := hopen ▸ hy.1
      have hhomeo : e.toHomeomorph '' interior (Set.Icc a b) =
          interior (e.toHomeomorph '' Set.Icc a b) := e.toHomeomorph.image_interior _
      have himg : e.toHomeomorph '' Set.Icc a b =
          (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b := by
        ext x
        simp only [ContinuousLinearEquiv.coe_toHomeomorph, mem_image, mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩
          dsimp only [e]
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact hz
        · intro hx
          refine ⟨EuclideanSpace.equiv (Fin (n + 1)) ℝ x, hx, ?_⟩
          dsimp only [e]
          exact ContinuousLinearEquiv.symm_apply_apply _ x
      rw [← himg, ← hhomeo]
      exact ⟨y, hy_pre, rfl⟩
    have hdiff := Hd (e y) ⟨hy_int, hy.2⟩ i
    exact (hdiff.hasFDerivAt).comp y e.hasFDerivAt
  have hHi : IntegrableOn (fun y ↦ ∑ i : Fin (n + 1), F' y (Pi.single i (1 : ℝ)) i)
      (Set.Icc a b) := by
    have hHi' : IntegrableOn ((fun x ↦ ∑ i : Fin (n + 1), partialDir i
        (fun z ↦ ((ψ₀ z ^ 2 : ℝ) : ℂ) * partialDir i u z) x) ∘ e) (Set.Icc a b) := by
      rw [← he_pre, he_mp.integrableOn_comp_preimage he_emb]
      exact Hi
    refine hHi'.congr_fun (fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ (hF_deriv_apply y i).symm)
      measurableSet_Icc
  rw [hvol]
  exact integral_divergence_of_hasFDerivAt_off_countable a b hle F F' (e ⁻¹' s)
    (hs.preimage e.injective) hHc hHd hHi

/-- Vanishing of the signed outward boundary particle flux of `ψ₀^2 ∇Φ_n` across the faces of
a coordinate box `[a, b]` (`a ≤ b`). -/
theorem box_boundary_flux_eq_zero {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (φ₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (Φ Q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℂ) (t : ℝ)
    (h_ode : Complex.I * deriv (fun τ ↦
        weightedExpectation (fun x ↦ Real.exp (-φ₀ x))
          ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b) (fun x ↦ Φ x τ)) t =
      weightedExpectation (fun x ↦ Real.exp (-φ₀ x))
        ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b) (fun x ↦ Q x t))
    (h_comm : ∫ x in (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b,
        Complex.I * deriv (fun τ ↦ Φ x τ) t * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) =
      Complex.I * deriv (fun τ ↦
        weightedExpectation (fun x ↦ Real.exp (-φ₀ x))
          ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b) (fun x ↦ Φ x τ)) t)
    (h_pde : ∀ x ∈ (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b,
      Complex.I * deriv (fun τ ↦ Φ x τ) t = gaugeOp φ₀ (fun y ↦ Φ y t) x + Q x t)
    (hφ_diff : ∀ x ∈ (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b,
      DifferentiableAt ℝ φ₀ x)
    (hΦ_diff : ∀ x ∈ (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b,
      ∀ i : Fin (n + 1), DifferentiableAt ℝ (partialDir i (fun y ↦ Φ y t)) x)
    (Hc : ∀ i : Fin (n + 1), ContinuousOn
      (fun x ↦ ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z t) x)
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b))
    (h_div_int : IntegrableOn (fun x ↦ ∑ i : Fin (n + 1), partialDir i (fun y ↦
      ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z t) y) x)
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b))
    (hQ_int : IntegrableOn (fun x ↦ Q x t * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ))
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b)) :
    ∑ i : Fin (n + 1),
      ((∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          ((Real.exp (-φ₀ (WithLp.toLp 2 (Fin.insertNth i (b i) y))) ^ 2 : ℝ) : ℂ) *
            partialDir i (fun z ↦ Φ z t) (WithLp.toLp 2 (Fin.insertNth i (b i) y))) -
        ∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          ((Real.exp (-φ₀ (WithLp.toLp 2 (Fin.insertNth i (a i) y))) ^ 2 : ℝ) : ℂ) *
            partialDir i (fun z ↦ Φ z t) (WithLp.toLp 2 (Fin.insertNth i (a i) y))) = 0 := by
  let Ω := (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' Set.Icc a b
  have hΩ : MeasurableSet Ω :=
    isClosed_Icc.measurableSet.preimage
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.measurable
  have h_div0 := volume_divergence_eq_zero_of_expectation_ode φ₀ Ω hΩ Φ Q t
    h_ode h_comm h_pde hφ_diff hΦ_diff h_div_int hQ_int
  have hHd : ∀ x ∈ interior Ω \ (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ i : Fin (n + 1), DifferentiableAt ℝ
        (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z t) y) x := by
    intro x hx i
    have hxΩ : x ∈ Ω := interior_subset hx.1
    have hw : DifferentiableAt ℝ (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ)) x := by
      have h1 : DifferentiableAt ℝ (fun y ↦ -φ₀ y) x := (hφ_diff x hxΩ).neg
      have h2 : DifferentiableAt ℝ (fun y ↦ Real.exp (-φ₀ y) ^ 2) x :=
        ((Real.hasDerivAt_exp _).differentiableAt.comp x h1).pow 2
      exact Complex.ofRealCLM.differentiableAt.comp x h2
    exact hw.mul (hΦ_diff x hxΩ i)
  have hflux := box_divergence_eq_boundary_flux a b hle (fun x ↦ Real.exp (-φ₀ x))
    (fun z ↦ Φ z t) ∅ countable_empty Hc hHd h_div_int
  exact hflux.symm.trans h_div0

private lemma integrableOn_partialDir_of_contDiffOn {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : ContDiffOn ℝ 1 F U) (i : Fin d) :
    IntegrableOn (partialDir i F) Ω := by
  have hKc : IsCompact (closure Ω) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  have hcont_within : ContinuousOn (fun x ↦ fderivWithin ℝ F U x (stdBasis i)) U :=
    (hF.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).clm_apply continuousOn_const
  have hcont_U : ContinuousOn (partialDir i F) U := by
    refine hcont_within.congr fun x hx ↦ ?_
    dsimp only
    rw [partialDir_def, fderivWithin_of_isOpen hU hx]
  exact ((hcont_U.mono hsub).integrableOn_compact hKc).mono_set subset_closure

private lemma integrableOn_real_partialDir_of_contDiffOn {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (i : Fin d) :
    IntegrableOn (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) Ω := by
  have hKc : IsCompact (closure Ω) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  have hcont_within :
      ContinuousOn (fun x ↦ fderivWithin ℝ f U x (EuclideanSpace.single i 1)) U :=
    (hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).clm_apply continuousOn_const
  have hcont_U : ContinuousOn (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) U := by
    refine hcont_within.congr fun x hx ↦ ?_
    dsimp only
    rw [fderivWithin_of_isOpen hU hx]
  exact ((hcont_U.mono hsub).integrableOn_compact hKc).mono_set subset_closure

private lemma integrableOn_frontier_mul_outerNormal {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (_hU : IsOpen U) (hsub : closure Ω ⊆ U) {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : ContDiffOn ℝ 1 F U) (i : Fin d) :
    IntegrableOn (fun y ↦ F y * ((lipschitzOutwardNormal Ω y i : ℝ) : ℂ))
      (frontier Ω) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hKc : IsCompact (closure Ω) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  have hF_cont : ContinuousOn F (closure Ω) := hF.continuousOn.mono hsub
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hF_cont
  have hfin : IsFiniteMeasure
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    rwa [TauCeti.PDE.euclideanSurfaceMeasure_def,
      Measure.restrict_apply isClosed_frontier.measurableSet, Set.inter_self] at hlt
  have hmeas_F : AEStronglyMeasurable F
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)) :=
    (hF_cont.mono frontier_subset_closure).aestronglyMeasurable isClosed_frontier.measurableSet
  have hmeas_n : AEStronglyMeasurable
      (fun y ↦ ((lipschitzOutwardNormal Ω y i : ℝ) : ℂ))
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)) :=
    ((Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).measurable.comp
      (measurable_lipschitzOutwardNormal Ω)).aestronglyMeasurable
  refine Integrable.of_bound (hmeas_F.mul hmeas_n) (max C 0) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  have hFy : ‖F y‖ ≤ max C 0 := (hC y (frontier_subset_closure hy)).trans (le_max_left C 0)
  have hny : ‖((lipschitzOutwardNormal Ω y i : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (lipschitzOutwardNormal Ω y) i).trans
      (norm_lipschitzOutwardNormal_le_one Ω y)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hny).trans hFy

private lemma integrableOn_frontier_real_mul_outerNormal {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (i : Fin d) :
    IntegrableOn (fun y ↦ f y * lipschitzOutwardNormal Ω y i)
      (frontier Ω) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hC := integrableOn_frontier_mul_outerNormal hΩ hU hsub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hf) i
  exact (Complex.reCLM.integrable_comp hC).congr
    (ae_of_all _ fun y ↦ by simp)

private lemma single_partialDir_eq_frontier_surface {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : ContDiffOn ℝ 1 F U) (i : Fin d) :
    ∫ x in Ω, partialDir i F x =
      ∫ y in frontier Ω, F y * ((lipschitzOutwardNormal Ω y i : ℝ) : ℂ)
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  let Fre : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (F x).re
  let Fim : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (F x).im
  have hFre : ContDiffOn ℝ 1 Fre U := Complex.reCLM.contDiff.comp_contDiffOn hF
  have hFim : ContDiffOn ℝ 1 Fim U := Complex.imCLM.contDiff.comp_contDiffOn hF
  have hgg_re := hΩ.integral_fderiv_single_eq_integral_outerNormal hU hsub hFre i
  have hgg_im := hΩ.integral_fderiv_single_eq_integral_outerNormal hU hsub hFim i
  have hrhs_conv : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
      (∫ y in TauCeti.reducedBoundary volume
            (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) Ω,
          g y * TauCeti.outerNormal volume
            (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) Ω y i
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
        ∫ y in frontier Ω, g y * lipschitzOutwardNormal Ω y i
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro g
    have hcongr :
        (∫ y in TauCeti.reducedBoundary volume
              (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) Ω,
            g y * TauCeti.outerNormal volume
              (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) Ω y i
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
          ∫ y in TauCeti.reducedBoundary volume
              (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) Ω,
            g y * lipschitzOutwardNormal Ω y i
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability ?_
      intro y hy
      dsimp only
      rw [lipschitzOutwardNormal_apply, TauCeti.outerNormalBorel_of_mem hy]
    rw [hcongr]
    change ∫ y, g y * lipschitzOutwardNormal Ω y i
        ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (TauCeti.reducedBoundary volume ⊤ Ω)) = _
    rw [hΩ.restrict_reducedBoundary_eq_euclideanSurfaceMeasure,
      TauCeti.PDE.euclideanSurfaceMeasure_def]
  rw [hrhs_conv Fre] at hgg_re
  rw [hrhs_conv Fim] at hgg_im
  have h_pt_lhs : EqOn (partialDir i F) (fun x ↦
      ((fderiv ℝ Fre x (EuclideanSpace.single i 1) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ Fim x (EuclideanSpace.single i 1) : ℝ) : ℂ)) Ω := by
    intro x hx
    have hFx : DifferentiableAt ℝ F x :=
      (hF.differentiableOn one_ne_zero x (hsub (subset_closure hx))).differentiableAt
        (hU.mem_nhds (hsub (subset_closure hx)))
    have hre_f : fderiv ℝ Fre x = Complex.reCLM.comp (fderiv ℝ F x) :=
      (Complex.reCLM.hasFDerivAt.comp x hFx.hasFDerivAt).fderiv
    have him_f : fderiv ℝ Fim x = Complex.imCLM.comp (fderiv ℝ F x) :=
      (Complex.imCLM.hasFDerivAt.comp x hFx.hasFDerivAt).fderiv
    dsimp only
    rw [partialDir_def, stdBasis_def, hre_f, him_f]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hint_re_lhs := integrableOn_real_partialDir_of_contDiffOn hΩ hU hsub hFre i
  have hint_im_lhs := integrableOn_real_partialDir_of_contDiffOn hΩ hU hsub hFim i
  have hint_re_rhs := integrableOn_frontier_real_mul_outerNormal hΩ hU hsub hFre i
  have hint_im_rhs := integrableOn_frontier_real_mul_outerNormal hΩ hU hsub hFim i
  have hi_re_lhs := Complex.ofRealCLM.integral_comp_comm hint_re_lhs
  have hi_im_lhs := Complex.ofRealCLM.integral_comp_comm hint_im_lhs
  simp only [Complex.ofRealCLM_apply] at hi_re_lhs hi_im_lhs
  have hint_re_lhsC : IntegrableOn (fun x ↦ ((fderiv ℝ Fre x (EuclideanSpace.single i 1) : ℝ) : ℂ))
      Ω := by
    simpa only [IntegrableOn, Complex.ofRealCLM_apply, Function.comp_def] using
      Complex.ofRealCLM.integrable_comp hint_re_lhs
  have hint_im_lhsC : IntegrableOn (fun x ↦ ((fderiv ℝ Fim x (EuclideanSpace.single i 1) : ℝ) : ℂ))
      Ω := by
    simpa only [IntegrableOn, Complex.ofRealCLM_apply, Function.comp_def] using
      Complex.ofRealCLM.integrable_comp hint_im_lhs
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet h_pt_lhs,
    integral_add hint_re_lhsC (hint_im_lhsC.const_mul Complex.I),
    integral_const_mul, hi_re_lhs, hi_im_lhs]
  have h_pt_rhs : ∀ y : EuclideanSpace ℝ (Fin d),
      F y * ((lipschitzOutwardNormal Ω y i : ℝ) : ℂ) =
        ((Fre y * lipschitzOutwardNormal Ω y i : ℝ) : ℂ) +
          Complex.I * ((Fim y * lipschitzOutwardNormal Ω y i : ℝ) : ℂ) := by
    intro y
    apply Complex.ext <;> simp [Fre, Fim]
  simp_rw [h_pt_rhs]
  have hi_re_rhs := Complex.ofRealCLM.integral_comp_comm hint_re_rhs
  have hi_im_rhs := Complex.ofRealCLM.integral_comp_comm hint_im_rhs
  simp only [Complex.ofRealCLM_apply] at hi_re_rhs hi_im_rhs
  have hint_re_rhsC : IntegrableOn (fun y ↦ ((Fre y * lipschitzOutwardNormal Ω y i : ℝ) : ℂ))
      (frontier Ω) μHE[d - 1] := by
    simpa only [IntegrableOn, Complex.ofRealCLM_apply, Function.comp_def] using
      Complex.ofRealCLM.integrable_comp hint_re_rhs
  have hint_im_rhsC : IntegrableOn (fun y ↦ ((Fim y * lipschitzOutwardNormal Ω y i : ℝ) : ℂ))
      (frontier Ω) μHE[d - 1] := by
    simpa only [IntegrableOn, Complex.ofRealCLM_apply, Function.comp_def] using
      Complex.ofRealCLM.integrable_comp hint_im_rhs
  rw [integral_add hint_re_rhsC (hint_im_rhsC.const_mul Complex.I),
    integral_const_mul, hi_re_rhs, hi_im_rhs, hgg_re, hgg_im]

private lemma integrableOn_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
        (integrableOn_finset_sum' t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Gauss--Ostrogradsky divergence identity on an arbitrary bounded Lipschitz domain `Ω ⊆ ℝ^d`
(`TDLPT-revised_v2.tex`, Section 3.4, lines 551–556): for any `C¹` flux `ψ₀^2 ∇u` on an open
neighborhood `U ⊇ closure Ω`, the volume integral of `div (ψ₀^2 ∇u)` equals the boundary surface
integral `∫_{∂Ω} ψ₀^2 (∇u · n) dS` against `(d - 1)`-dimensional Euclidean Hausdorff measure
and the outward unit normal `lipschitzOutwardNormal Ω`. -/
theorem boundedLipschitz_divergence_eq_boundary_flux
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (hflux : ∀ i : Fin d, ContDiffOn ℝ 1
      (fun x ↦ ((ψ₀ x ^ 2 : ℝ) : ℂ) * partialDir i u x) U) :
    ∫ x in Ω, ∑ i : Fin d, partialDir i
        (fun y ↦ ((ψ₀ y ^ 2 : ℝ) : ℂ) * partialDir i u y) x =
      ∫ y in frontier Ω, ∑ i : Fin d,
        ((ψ₀ y ^ 2 : ℝ) : ℂ) * partialDir i u y *
          ((lipschitzOutwardNormal Ω y i : ℝ) : ℂ)
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hint_lhs : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn (partialDir i (fun y ↦ ((ψ₀ y ^ 2 : ℝ) : ℂ) * partialDir i u y)) Ω :=
    fun i _ ↦ integrableOn_partialDir_of_contDiffOn hΩ hU hsub (hflux i) i
  have hint_rhs : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn (fun y ↦ ((ψ₀ y ^ 2 : ℝ) : ℂ) * partialDir i u y *
          ((lipschitzOutwardNormal Ω y i : ℝ) : ℂ))
        (frontier Ω) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i _ ↦ integrableOn_frontier_mul_outerNormal hΩ hU hsub (hflux i) i
  rw [setIntegral_finset_sum' _ _ hint_lhs, setIntegral_finset_sum' _ _ hint_rhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact single_partialDir_eq_frontier_surface hΩ hU hsub (hflux i) i

/-- Vanishing of the outward boundary particle flux of `ψ₀^2 ∇Φ_n` across `∂Ω` for any bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`TDLPT-revised_v2.tex`, Section 3.4, lines 551–558), with
`‖lipschitzOutwardNormal Ω y‖ = 1` almost everywhere on `∂Ω`. -/
theorem boundedLipschitz_boundary_flux_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ Q : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (t : ℝ)
    (h_ode : Complex.I * deriv (fun τ ↦
        weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Φ x τ)) t =
      weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Q x t))
    (h_comm : ∫ x in Ω, Complex.I * deriv (fun τ ↦ Φ x τ) t *
        ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) =
      Complex.I * deriv (fun τ ↦
        weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Φ x τ)) t)
    (h_pde : ∀ x ∈ Ω, Complex.I * deriv (fun τ ↦ Φ x τ) t =
      gaugeOp φ₀ (fun y ↦ Φ y t) x + Q x t)
    (hφ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ φ₀ x)
    (hΦ_diff : ∀ x ∈ Ω, ∀ i : Fin d,
      DifferentiableAt ℝ (partialDir i (fun y ↦ Φ y t)) x)
    (hflux : ∀ i : Fin d, ContDiffOn ℝ 1
      (fun x ↦ ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z t) x) U)
    (hQ_int : IntegrableOn (fun x ↦ Q x t * ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ)) Ω) :
    (∫ y in frontier Ω, ∑ i : Fin d,
        ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z t) y *
          ((lipschitzOutwardNormal Ω y i : ℝ) : ℂ)
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) = 0) ∧
    (∀ᵐ y ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω),
      ‖lipschitzOutwardNormal Ω y‖ = 1) := by
  have h_div_int : IntegrableOn (fun x ↦ ∑ i : Fin d, partialDir i
      (fun y ↦ ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z t) y) x) Ω :=
    integrableOn_finset_sum' _ _ fun i _ ↦
      integrableOn_partialDir_of_contDiffOn hΩ hU hsub (hflux i) i
  have h_div0 := volume_divergence_eq_zero_of_expectation_ode φ₀ Ω hΩ.isOpen.measurableSet
    Φ Q t h_ode h_comm h_pde hφ_diff hΦ_diff h_div_int hQ_int
  have h_flux := boundedLipschitz_divergence_eq_boundary_flux hΩ hU hsub
    (fun x ↦ Real.exp (-φ₀ x)) (fun z ↦ Φ z t) hflux
  have hnorm := hΩ.norm_lipschitzOutwardNormal_ae
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def] at hnorm
  exact ⟨h_flux.symm.trans h_div0, hnorm⟩

/-- Unconditional non-vacuity witness for `boundedLipschitz_boundary_flux_eq_zero` on the open
planar unit ball `Metric.ball 0 1 ⊆ ℝ²` with non-constant phase `Φ x _ = (x 0 : ℂ)`
(`∂₀ Φ = 1 ≠ 0`), `φ₀ = 0`, and `Q = 0`. -/
theorem boundedLipschitz_boundary_flux_nonvacuity_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ := fun x _ ↦ (x 0 : ℂ)
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ := fun _ _ ↦ 0
    IsBoundedLipschitzDomain Ω ∧
      (Complex.I * deriv (fun τ ↦
          weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Φ x τ)) 0 =
        weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Q x 0)) ∧
      (∀ x ∈ Ω, Complex.I * deriv (fun τ ↦ Φ x τ) 0 =
        gaugeOp φ₀ (fun y ↦ Φ y 0) x + Q x 0) ∧
      (∀ i : Fin 2, ContDiffOn ℝ 1
        (fun x ↦ ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z 0) x)
        Set.univ) ∧
      (∫ y in frontier Ω, ∑ i : Fin 2,
          ((Real.exp (-φ₀ y) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z 0) y *
            ((lipschitzOutwardNormal Ω y i : ℝ) : ℂ)
          ∂(μHE[2 - 1] : Measure (EuclideanSpace ℝ (Fin 2))) = 0) ∧
      (∀ᵐ y ∂(μHE[2 - 1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (frontier Ω),
        ‖lipschitzOutwardNormal Ω y‖ = 1) := by
  intro Ω φ₀ Φ Q
  have hΩ : IsBoundedLipschitzDomain Ω :=
    isBoundedLipschitzDomain_ball (by decide) 0 one_pos
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hΦ_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Φ y 0) = L := rfl
  have h_partial : ∀ i : Fin 2, ∀ y : EuclideanSpace ℝ (Fin 2),
      partialDir i (fun z ↦ Φ z 0) y = L (stdBasis i) := fun i y ↦ by
    rw [partialDir_def, hΦ_eq, L.hasFDerivAt.fderiv]
  have hflux : ∀ i : Fin 2, ContDiffOn ℝ 1
      (fun x ↦ ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z 0) x)
      Set.univ := fun i ↦ by
    have hfun : (fun x ↦ ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) * partialDir i (fun z ↦ Φ z 0) x) =
        fun _ ↦ L (stdBasis i) := funext fun y ↦ by
      simp [φ₀, h_partial i y]
    rw [hfun]
    exact contDiffOn_const
  have hΦ_diff : ∀ x ∈ Ω, ∀ i : Fin 2,
      DifferentiableAt ℝ (partialDir i (fun y ↦ Φ y 0)) x := fun x _ i ↦ by
    have hfun : partialDir i (fun y ↦ Φ y 0) = fun _ ↦ L (stdBasis i) := funext (h_partial i)
    rw [hfun]
    exact differentiableAt_const _
  have h_pde : ∀ x ∈ Ω, Complex.I * deriv (fun τ ↦ Φ x τ) 0 =
      gaugeOp φ₀ (fun y ↦ Φ y 0) x + Q x 0 := fun x _ ↦ by
    have hlap : laplacian (fun y ↦ Φ y 0) x = 0 := by
      rw [laplacian_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfun : partialDir i (fun y ↦ Φ y 0) = fun _ ↦ L (stdBasis i) := funext (h_partial i)
      rw [partialDir_congr_eventuallyEq (Eventually.of_forall (congrFun hfun)),
        partialDir_def, (hasFDerivAt_const (L (stdBasis i)) x).fderiv]
      simp
    have hgrad : gradDot (fun y ↦ (φ₀ y : ℂ)) (fun y ↦ Φ y 0) x = 0 := by
      rw [gradDot_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [φ₀, partialDir_def]
    simp [Φ, Q, gaugeOp_def, hlap, hgrad]
  have h_int_zero : ∫ x in Ω, (x 0 : ℂ) = 0 := by
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) :=
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
    have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) ⁻¹' Ω = Ω := by
      ext x
      simp [Ω, Metric.mem_ball, dist_zero_right]
    have hneg_eq : ∫ x in Ω, (x 0 : ℂ) = ∫ x in Ω, -(x 0 : ℂ) := by
      have hi := hmp.setIntegral_preimage_emb hemb (fun x ↦ (x 0 : ℂ)) Ω
      rw [hpre] at hi
      exact hi.symm.trans (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
        simp [Complex.ofReal_neg])
    rw [integral_neg] at hneg_eq
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hneg_eq)
  have h_wexp : ∀ τ : ℝ,
      weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Φ x τ) = 0 := fun τ ↦ by
    simp [weightedExpectation_def, φ₀, Φ, h_int_zero]
  have h_ode : Complex.I * deriv (fun τ ↦
      weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Φ x τ)) 0 =
      weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Q x 0) := by
    simp_rw [h_wexp]
    simp [weightedExpectation_def, Q]
  have h_comm : ∫ x in Ω, Complex.I * deriv (fun τ ↦ Φ x τ) 0 *
      ((Real.exp (-φ₀ x) ^ 2 : ℝ) : ℂ) =
      Complex.I * deriv (fun τ ↦
        weightedExpectation (fun x ↦ Real.exp (-φ₀ x)) Ω (fun x ↦ Φ x τ)) 0 := by
    simp_rw [h_wexp]
    simp [Φ]
  have h_res := boundedLipschitz_boundary_flux_eq_zero hΩ isOpen_univ (subset_univ _) φ₀ Φ Q 0
    h_ode h_comm h_pde (fun _ _ ↦ differentiableAt_const _) hΦ_diff hflux
    (integrableOn_zero.congr_fun (fun _ _ ↦ by simp [Q]) Metric.isOpen_ball.measurableSet)
  exact ⟨hΩ, h_ode, h_pde, hflux, h_res.1, h_res.2⟩

end ExpectationEvolutionAndBoundaryCurrent

section TimeIndependentRecoveryAndDynamicShifts

variable {d : ℕ}

/-- Recovery of the time-independent LPT energy correction: if `Φ(x, t) = -φ(x) - i E_n t`
with normalized `ψ₀`, integrable `φ ψ₀^2`, and expectation ODE `i ∂_t ⟨Φ⟩_{ψ₀} = ⟨Q_n⟩_{ψ₀}`,
then `E_n = ⟨Q_n⟩_{ψ₀}`. -/
theorem recover_ti_energy_correction (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_n Q_n : EuclideanSpace ℝ (Fin d) → ℂ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (E_n : ℂ) (t : ℝ)
    (hΦ : ∀ x τ, Φ x τ = -φ_n x - Complex.I * E_n * (τ : ℂ))
    (hnorm : ∫ x in Ω, ψ₀ x ^ 2 = (1 : ℝ))
    (hφ_int : IntegrableOn (fun x ↦ φ_n x * ((ψ₀ x ^ 2 : ℝ) : ℂ)) Ω)
    (h_ode : Complex.I * deriv (fun τ ↦
        weightedExpectation ψ₀ Ω (fun x ↦ Φ x τ)) t =
      weightedExpectation ψ₀ Ω Q_n) :
    E_n = weightedExpectation ψ₀ Ω Q_n := by
  have hψ_int : IntegrableOn (fun x ↦ ψ₀ x ^ 2) Ω := by
    by_contra hnot
    rw [integral_undef hnot] at hnorm
    norm_num at hnorm
  have hψc_int : IntegrableOn (fun x ↦ ((ψ₀ x ^ 2 : ℝ) : ℂ)) Ω :=
    Complex.ofRealCLM.integrable_comp hψ_int
  have hψc_norm : ∫ x in Ω, ((ψ₀ x ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
    have h := Complex.ofRealCLM.integral_comp_comm hψ_int
    simp only [Complex.ofRealCLM_apply, hnorm, Complex.ofReal_one] at h
    exact h
  have hexp_τ : ∀ τ : ℝ, weightedExpectation ψ₀ Ω (fun x ↦ Φ x τ) =
      -(∫ x in Ω, φ_n x * ((ψ₀ x ^ 2 : ℝ) : ℂ)) - Complex.I * E_n * (τ : ℂ) := by
    intro τ
    rw [weightedExpectation_def]
    have hsplit : (fun x ↦ Φ x τ * ((ψ₀ x ^ 2 : ℝ) : ℂ)) =
        fun x ↦ -(φ_n x * ((ψ₀ x ^ 2 : ℝ) : ℂ)) -
          (Complex.I * E_n * (τ : ℂ)) * ((ψ₀ x ^ 2 : ℝ) : ℂ) := by
      funext x
      rw [hΦ x τ]
      ring
    have h1 : IntegrableOn (fun x ↦ -(φ_n x * ((ψ₀ x ^ 2 : ℝ) : ℂ))) Ω := hφ_int.neg
    have h2 : IntegrableOn (fun x ↦ (Complex.I * E_n * (τ : ℂ)) * ((ψ₀ x ^ 2 : ℝ) : ℂ)) Ω :=
      hψc_int.const_mul _
    rw [hsplit, integral_sub h1 h2, integral_neg, integral_const_mul, hψc_norm, mul_one]
  have hderiv : HasDerivAt (fun τ : ℝ ↦ weightedExpectation ψ₀ Ω (fun x ↦ Φ x τ))
      (-Complex.I * E_n) t := by
    have hc := (Complex.ofRealCLM.hasDerivAt (x := t)).congr_deriv
      (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] :
        Complex.ofRealCLM (1 : ℝ) = (1 : ℂ))
    have h_aff := ((hasDerivAt_const t
        (-(∫ x in Ω, φ_n x * ((ψ₀ x ^ 2 : ℝ) : ℂ)))).sub
        (hc.const_mul (Complex.I * E_n))).congr_deriv
      (by ring : (0 : ℂ) - Complex.I * E_n * (1 : ℂ) = -Complex.I * E_n)
    exact h_aff.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp only [Pi.sub_apply, Complex.ofRealCLM_apply]
      exact hexp_τ τ)
  rw [hderiv.deriv] at h_ode
  calc E_n = -(Complex.I * Complex.I) * E_n := by rw [Complex.I_mul_I]; ring
    _ = Complex.I * (-Complex.I * E_n) := by ring
    _ = weightedExpectation ψ₀ Ω Q_n := h_ode

/-- For a time-independent pseudopotential `Q_n`, the instantaneous energy shift is constant in
time and equals `⟨Q_n⟩_{ψ₀}`. -/
theorem instantaneousEnergyShift_const (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (Q_n : EuclideanSpace ℝ (Fin d) → ℂ) (n : ℕ)
    (hQ : ∀ x t, Q n x t = Q_n x) (t : ℝ) :
    instantaneousEnergyShift ψ₀ Ω Q n t = weightedExpectation ψ₀ Ω Q_n := by
  rw [instantaneousEnergyShift_def]
  congr 1
  funext x
  exact hQ x t

/-- For a time-independent pseudopotential `Q_n` and any averaging window `T > 0`, the dynamic
energy shift equals the time-independent expectation value `⟨Q_n⟩_{ψ₀}`. -/
theorem dynamicEnergyShift_const (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (Q_n : EuclideanSpace ℝ (Fin d) → ℂ) (n : ℕ)
    (hQ : ∀ x t, Q n x t = Q_n x) (t₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    dynamicEnergyShift ψ₀ Ω Q n t₀ T = weightedExpectation ψ₀ Ω Q_n := by
  rw [dynamicEnergyShift_of_pos ψ₀ Ω Q n t₀ hT]
  have hconst : (fun t ↦ instantaneousEnergyShift ψ₀ Ω Q n t) =
      fun _ ↦ weightedExpectation ψ₀ Ω Q_n := by
    funext t
    exact instantaneousEnergyShift_const ψ₀ Ω Q Q_n n hQ t
  rw [hconst, intervalIntegral.integral_const, Complex.real_smul]
  have hlen : (t₀ + T / 2) - (t₀ - T / 2) = T := by ring
  rw [hlen, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne', Complex.ofReal_one,
    one_mul]

end TimeIndependentRecoveryAndDynamicShifts

end Papers.arxiv_2604_14812
