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

public import Papers.arxiv_2604_14812.GaugeSemigroup
public import TauCeti.Analysis.Semigroups.Group.Basic
public import TauCeti.Analysis.Semigroups.Group.Generator
public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.LinearAlgebra.LinearPMap.Shift
public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential

/-!
# Gauge-Rotated Unitary Group, Stone's Theorem, and `t₀`-Duhamel Representation

This module formalizes Appendix A (`lines 1165–1236`) and the
Section 4.1 `t₀`-initial-time Duhamel footnote (`line 762`) of del Valle, Bergold, and
Kropielnicka (`arXiv:2604.14812v2`, `TDLPT-revised_v2.tex`).

## Main declarations

* `Papers.«arxiv-2604.14812».weightedL2_inner_eq`,
  `Papers.«arxiv-2604.14812».norm_sq_gaugeEquiv`,
  `Papers.«arxiv-2604.14812».integral_norm_sq_gaugeEquiv`: explicit weighted `L²(Ω, ψ₀² dx)`
  inner product and norm-squared identity `‖M h‖²_{L²(Ω)} = ∫_Ω |h(x)|² ψ₀(x)² dx = ‖h‖²`.
* `Papers.«arxiv-2604.14812».gaugeGroup`,
  `Papers.«arxiv-2604.14812».gaugeGroup_isUnitary`,
  `Papers.«arxiv-2604.14812».gaugeGroup_toSemigroup_eq`,
  `Papers.«arxiv-2604.14812».gaugeGroup_stoneGenerator_eq`: strongly continuous unitary group
  `M⁻¹ U(t) M` on `WeightedL2`, its forward restriction to `gaugeSemigroup`, and generator
  conjugation.
* `Papers.«arxiv-2604.14812».freeUnitaryGroup`,
  `Papers.«arxiv-2604.14812».freeUnitaryGroup_apply_eq_phase_smul`,
  `Papers.«arxiv-2604.14812».gaugeHamiltonian`,
  `Papers.«arxiv-2604.14812».gaugeUnitaryGroup`,
  `Papers.«arxiv-2604.14812».gaugeUnitaryGroup_eq_unique_stone`: Stone's theorem construction
  of `e^{-i t (H₀ - E₀)}` and `e^{-i t L̂} = M⁻¹ e^{-i t (H₀ - E₀)} M` via
  `IsSelfAdjoint.existsUnique_isUnitary_complexGenerator_eq_I_smul`, phase factorization
  `e^{-i t (H₀ - E₀)} = e^{i t E₀} e^{-i t H₀}`, and unitary equivalence to `L̂ = M⁻¹ (H₀ - E₀) M`.
* `Papers.«arxiv-2604.14812».duhamelFrom`,
  `Papers.«arxiv-2604.14812».duhamelFrom_hasDerivAt`,
  `Papers.«arxiv-2604.14812».duhamelFrom_schrodinger_hasDerivAt`: `t₀`-anchored Duhamel
  representation with vanishing initial condition at `t = t₀` and two-sided classical solvability.
* `Papers.«arxiv-2604.14812».gaugeUnitaryGroup_nonvacuity_witness`: unconditional non-vacuity
  witness on `Ω = Set.univ ⊆ ℝ`, `φ₀(x) = x₀² / 2`, `H₀ = 0`, `E₀ = 1 / 2`.

## Source correspondence

* `TDLPT-revised_v2.tex` Section 4.1 footnote (`line 762`): `t₀`-anchored Duhamel integral
  `Φ_n(x, t) = -i ∫_{t₀}^t e^{-i(t - s) L̂} Q_n(x, s) ds` with vanishing value at `t = t₀`.
* `TDLPT-revised_v2.tex` Appendix A (`lines 1165–1236`):
  weighted inner product `⟨f | g⟩_{ψ₀²}`, unitary operator `M h = ψ₀ h`, `L̂ = M⁻¹ (H₀ - E₀) M`,
  and Stone unitary group `e^{-i t L̂} = M⁻¹ e^{-i t (H₀ - E₀)} M`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14812

open scoped BigOperators ENNReal InnerProductSpace Topology
open MeasureTheory Filter Set TauCeti.Semigroups

section WeightedInnerAndUnitaryM

variable {d : ℕ}

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hint : Integrable (fun x ↦ ⟪f x, f x⟫_ℂ) μ := L2.integrable_inner f f
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact inner_self_eq_norm_sq (f x)

/-- Restricting `weightedMeasure ψ₀ Ω` to `Ω` leaves the measure unchanged. -/
theorem weightedMeasure_restrict_self (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (weightedMeasure ψ₀ Ω).restrict Ω = weightedMeasure ψ₀ Ω := by
  rw [weightedMeasure_def, MeasureTheory.restrict_withDensity' (s := Ω),
    MeasureTheory.Measure.restrict_restrict_of_subset Subset.rfl]

/-- Explicit integral formula for the `WeightedL2` inner product:
`⟪f, g⟫_ℂ = ∫ x in Ω, star (f x) * g x * ψ₀(x)^2`. -/
theorem weightedL2_inner_eq (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hψ : AEMeasurable ψ₀ (volume.restrict Ω))
    (f g : WeightedL2 ψ₀ Ω) :
    ⟪f, g⟫_ℂ = ∫ x in Ω, star ((f : EuclideanSpace ℝ (Fin d) → ℂ) x) *
      (g : EuclideanSpace ℝ (Fin d) → ℂ) x * ((ψ₀ x ^ 2 : ℝ) : ℂ) := by
  let kfun : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ⟪f x, g x⟫_ℂ
  have hμ : (∫ x, ⟪f x, g x⟫_ℂ ∂weightedMeasure ψ₀ Ω) =
      ∫ x, kfun x ∂((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2))) :=
    congrArg (fun ν ↦ ∫ x, kfun x ∂ν) (weightedMeasure_def ψ₀ Ω)
  rw [L2.inner_def, hμ]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2)) (volume.restrict Ω) :=
    (hψ.pow_const 2).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) kfun]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [kfun]
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, RCLike.inner_apply, RCLike.star_def]
  change ((ψ₀ x ^ 2 : ℝ) : ℂ) * (g x * star (f x)) =
    star (f x) * g x * ((ψ₀ x ^ 2 : ℝ) : ℂ)
  ring

/-- The squared norm on `WeightedL2 ψ₀ Ω` equals the weighted integral of `‖h x‖ ^ 2`. -/
theorem weightedL2_norm_sq_eq_integral (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (h : WeightedL2 ψ₀ Ω) :
    ‖h‖ ^ 2 = ∫ x in Ω, ‖h x‖ ^ 2 ∂weightedMeasure ψ₀ Ω := by
  rw [weightedMeasure_restrict_self]
  exact lp_norm_sq_eq_integral h

/-- The squared norm on `WeightedL2 ψ₀ Ω` equals `∫ x in Ω, ‖h x‖ ^ 2 * ψ₀(x)^2`. -/
theorem weightedL2_norm_sq_eq (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hψ : AEMeasurable ψ₀ (volume.restrict Ω))
    (h : WeightedL2 ψ₀ Ω) :
    ‖h‖ ^ 2 = ∫ x in Ω, ‖h x‖ ^ 2 * ψ₀ x ^ 2 := by
  let nfun : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖h x‖ ^ 2
  have hμ : (∫ x, ‖h x‖ ^ 2 ∂weightedMeasure ψ₀ Ω) =
      ∫ x, nfun x ∂((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2))) :=
    congrArg (fun ν ↦ ∫ x, nfun x ∂ν) (weightedMeasure_def ψ₀ Ω)
  rw [lp_norm_sq_eq_integral h, hμ]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (ψ₀ x ^ 2)) (volume.restrict Ω) :=
    (hψ.pow_const 2).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) nfun]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [nfun]
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

/-- Norm-squared preservation under `gaugeEquiv`: `‖M h‖² = ‖h‖²`. -/
theorem norm_sq_gaugeEquiv (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (h : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ‖gaugeEquiv φ₀ hφ Ω h‖ ^ 2 = ‖h‖ ^ 2 := by
  rw [norm_gaugeEquiv]

/-- Integral norm-squared identity for `gaugeEquiv` against `weightedMeasure`. -/
theorem integral_norm_sq_gaugeEquiv (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (h : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ∫ x in Ω, ‖(gaugeEquiv φ₀ hφ Ω h) x‖ ^ 2 =
      ∫ x in Ω, ‖h x‖ ^ 2 ∂weightedMeasure (fun y ↦ Real.exp (-φ₀ y)) Ω := by
  rw [← lp_norm_sq_eq_integral (gaugeEquiv φ₀ hφ Ω h), norm_sq_gaugeEquiv,
    weightedL2_norm_sq_eq_integral]

/-- Integral norm-squared identity for `gaugeEquiv` in Lebesgue coordinates:
`∫_Ω |M h(x)|² dx = ∫_Ω |h(x)|² e^{-2 φ₀(x)} dx`. -/
theorem integral_norm_sq_gaugeEquiv_eq_lebesgue (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Measurable φ₀) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (h : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ∫ x in Ω, ‖(gaugeEquiv φ₀ hφ Ω h) x‖ ^ 2 =
      ∫ x in Ω, ‖h x‖ ^ 2 * Real.exp (-φ₀ x) ^ 2 := by
  rw [← lp_norm_sq_eq_integral (gaugeEquiv φ₀ hφ Ω h), norm_sq_gaugeEquiv]
  exact weightedL2_norm_sq_eq _ Ω hφ.neg.exp.aemeasurable h

end WeightedInnerAndUnitaryM

section GaugeGroupAndStone

variable {d : ℕ}

private def groupSimilar {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (U : StronglyContinuousGroup X) (e : X ≃L[ℝ] Y) :
    StronglyContinuousGroup Y where
  toFun t := e.conjContinuousAlgEquiv (U t)
  map_zero' := by
    rw [U.map_zero, ← ContinuousLinearMap.one_def, map_one, ContinuousLinearMap.one_def]
  map_add' s t := by
    rw [U.map_add, ← ContinuousLinearMap.mul_def, map_mul, ContinuousLinearMap.mul_def]
  continuousAt_zero' y :=
    e.continuous.continuousAt.comp (U.continuousAt_zero' (e.symm y))

/-- Gauge-rotated strongly continuous group `t ↦ M⁻¹ U(t) M` on
`WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω` induced by a `C₀`-group `U` on `L²(Ω)`. -/
def gaugeGroup (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω))) :
    StronglyContinuousGroup (WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :=
  groupSimilar U ((gaugeEquiv φ₀ hφ Ω).symm.toContinuousLinearEquiv.restrictScalars' ℝ)

/-- Equational unfolding of `gaugeGroup` at time `t`. -/
theorem gaugeGroup_def (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω))) (t : ℝ) :
    gaugeGroup φ₀ hφ Ω U t =
      ((gaugeEquiv φ₀ hφ Ω).symm.toContinuousLinearEquiv.restrictScalars'
        ℝ).conjContinuousAlgEquiv (U t) :=
  (rfl)

/-- Pointwise evaluation of `gaugeGroup`: `M⁻¹ (U t (M u))`. -/
@[simp]
theorem gaugeGroup_apply (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)))
    (t : ℝ) (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    gaugeGroup φ₀ hφ Ω U t u =
      (gaugeEquiv φ₀ hφ Ω).symm (U t (gaugeEquiv φ₀ hφ Ω u)) := by
  rw [gaugeGroup_def, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.coe_restrictScalars',
    ContinuousLinearEquiv.coe_restrictScalars'_symm,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_symm]

/-- `gaugeGroup` preserves unitarity of a `C₀`-group. -/
theorem gaugeGroup_isUnitary (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU : U.IsUnitary) :
    (gaugeGroup φ₀ hφ Ω U).IsUnitary := by
  refine StronglyContinuousGroup.IsUnitary.intro fun t u₁ u₂ ↦ ?_
  change ⟪gaugeGroup φ₀ hφ Ω U t u₁, gaugeGroup φ₀ hφ Ω U t u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ
  rw [gaugeGroup_apply, gaugeGroup_apply, inner_gaugeEquiv_symm,
    show ⟪U t (gaugeEquiv φ₀ hφ Ω u₁), U t (gaugeEquiv φ₀ hφ Ω u₂)⟫_ℂ =
        ⟪gaugeEquiv φ₀ hφ Ω u₁, gaugeEquiv φ₀ hφ Ω u₂⟫_ℂ from hU.inner_map_map t _ _,
    inner_gaugeEquiv]

/-- Each operator of `gaugeGroup` preserves the `WeightedL2` norm when `U` is unitary. -/
theorem gaugeGroup_norm (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU : U.IsUnitary) (t : ℝ) (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ‖gaugeGroup φ₀ hφ Ω U t u‖ = ‖u‖ :=
  (gaugeGroup_isUnitary φ₀ hφ Ω U hU).norm_map t u

/-- The forward semigroup of `gaugeGroup` coincides with `gaugeSemigroup` of `U.toSemigroup`. -/
theorem gaugeGroup_toSemigroup_eq (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω))) :
    (gaugeGroup φ₀ hφ Ω U).toSemigroup = gaugeSemigroup φ₀ hφ Ω U.toSemigroup := by
  refine StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun u ↦ ?_
  simp only [StronglyContinuousGroup.toSemigroup_apply, gaugeGroup_apply, gaugeSemigroup_apply]

/-- Domain characterization for the generator of `gaugeGroup`. -/
theorem gaugeGroup_mem_domain_iff (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)))
    (u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    u ∈ (gaugeGroup φ₀ hφ Ω U).domain ↔ gaugeEquiv φ₀ hφ Ω u ∈ U.domain := by
  rw [StronglyContinuousGroup.domain_def, gaugeGroup_toSemigroup_eq,
    gaugeSemigroup_mem_domain_iff, StronglyContinuousGroup.domain_def]

private lemma group_toSemigroup_generator_coe {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (U : StronglyContinuousGroup X) {x : X}
    (hx₁ : x ∈ U.toSemigroup.generator.domain) (hx₂ : x ∈ U.generator.domain) :
    U.toSemigroup.generator ⟨x, hx₁⟩ = U.generator ⟨x, hx₂⟩ := by
  have h : ∀ (G₁ G₂ : X →ₗ.[ℝ] X) (_ : G₁ = G₂)
      (h₁ : x ∈ G₁.domain) (h₂ : x ∈ G₂.domain), G₁ ⟨x, h₁⟩ = G₂ ⟨x, h₂⟩ := by
    rintro G₁ G₂ rfl h₁ h₂
    rfl
  exact h U.toSemigroup.generator U.generator U.generator_def.symm hx₁ hx₂

/-- Generator conjugation formula for `gaugeGroup`: `M⁻¹ ∘ U.generator ∘ M`. -/
theorem gaugeGroup_generator_apply (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)))
    {u : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω}
    (hu : u ∈ (gaugeGroup φ₀ hφ Ω U).domain) :
    (gaugeGroup φ₀ hφ Ω U).generator
        ⟨u, by rw [(gaugeGroup φ₀ hφ Ω U).generator_domain]; exact hu⟩ =
      (gaugeEquiv φ₀ hφ Ω).symm (U.generator ⟨gaugeEquiv φ₀ hφ Ω u, by
        rw [U.generator_domain]
        exact (gaugeGroup_mem_domain_iff φ₀ hφ Ω U u).mp hu⟩) := by
  have huS : u ∈ (gaugeGroup φ₀ hφ Ω U).toSemigroup.domain := by
    rwa [← (gaugeGroup φ₀ hφ Ω U).domain_def]
  have hu' : u ∈ (gaugeSemigroup φ₀ hφ Ω U.toSemigroup).domain := by
    rwa [← gaugeGroup_toSemigroup_eq]
  have hcoe := group_toSemigroup_generator_coe (gaugeGroup φ₀ hφ Ω U)
    (by rw [(gaugeGroup φ₀ hφ Ω U).toSemigroup.generator_domain]; exact huS)
    (by rw [(gaugeGroup φ₀ hφ Ω U).generator_domain]; exact hu)
  have huM : gaugeEquiv φ₀ hφ Ω u ∈ U.domain := (gaugeGroup_mem_domain_iff φ₀ hφ Ω U u).mp hu
  have hcoeU := group_toSemigroup_generator_coe U
    (by rw [U.toSemigroup.generator_domain, ← U.domain_def]; exact huM)
    (by rw [U.generator_domain]; exact huM)
  have heq : ∀ (S₁ S₂ : StronglyContinuousSemigroup (WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω))
      (_ : S₁ = S₂) (hu₁ : u ∈ S₁.domain) (hu₂ : u ∈ S₂.domain),
      S₁.generator ⟨u, by rw [S₁.generator_domain]; exact hu₁⟩ =
        S₂.generator ⟨u, by rw [S₂.generator_domain]; exact hu₂⟩ := by
    rintro S₁ S₂ rfl hu₁ hu₂
    rfl
  rw [← hcoe, heq (gaugeGroup φ₀ hφ Ω U).toSemigroup (gaugeSemigroup φ₀ hφ Ω U.toSemigroup)
    (gaugeGroup_toSemigroup_eq φ₀ hφ Ω U) huS hu', ← hcoeU]
  exact gaugeSemigroup_generator_apply φ₀ hφ Ω U.toSemigroup hu'

/-- Complex generator of `gaugeGroup` equals the unitary conjugate of `U.complexGenerator`. -/
theorem gaugeGroup_complexGenerator_eq (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU : U.IsUnitary) :
    (gaugeGroup φ₀ hφ Ω U).complexGenerator (gaugeGroup_isUnitary φ₀ hφ Ω U hU) =
      LinearPMap.unitaryConj (gaugeEquiv φ₀ hφ Ω).symm (U.complexGenerator hU) := by
  refine StronglyContinuousGroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _ ?_
  refine LinearPMap.ext ?_ ?_
  · ext u
    rw [LinearPMap.mem_restrictScalars_domain, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm]
    change u ∈ (gaugeGroup φ₀ hφ Ω U).generator.domain ↔
      gaugeEquiv φ₀ hφ Ω u ∈ (U.complexGenerator hU).domain
    rw [(gaugeGroup φ₀ hφ Ω U).generator_domain]
    erw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]
    exact gaugeGroup_mem_domain_iff φ₀ hφ Ω U u
  · intro u hg₁ hg₂
    have hu_dom : u ∈ (gaugeGroup φ₀ hφ Ω U).domain := by
      rwa [← (gaugeGroup φ₀ hφ Ω U).generator_domain]
    have hM_dom : gaugeEquiv φ₀ hφ Ω u ∈ (U.complexGenerator hU).domain := by
      rw [LinearPMap.mem_restrictScalars_domain, LinearPMap.mem_unitaryConj_domain_iff,
        LinearIsometryEquiv.symm_symm] at hg₂
      exact hg₂
    rw [LinearPMap.restrictScalars_apply, LinearPMap.unitaryConj_apply]
    have h1 := gaugeGroup_generator_apply φ₀ hφ Ω U hu_dom
    have h2 : U.complexGenerator hU ⟨gaugeEquiv φ₀ hφ Ω u, hM_dom⟩ =
        U.generator ⟨gaugeEquiv φ₀ hφ Ω u, by
          rw [U.generator_domain]
          exact (gaugeGroup_mem_domain_iff φ₀ hφ Ω U u).mp hu_dom⟩ :=
      U.complexGenerator_apply hU ⟨gaugeEquiv φ₀ hφ Ω u, hM_dom⟩
    calc (gaugeGroup φ₀ hφ Ω U).generator ⟨u, hg₁⟩
        = (gaugeEquiv φ₀ hφ Ω).symm (U.generator ⟨gaugeEquiv φ₀ hφ Ω u, by
            rw [U.generator_domain]
            exact (gaugeGroup_mem_domain_iff φ₀ hφ Ω U u).mp hu_dom⟩) := h1
      _ = (gaugeEquiv φ₀ hφ Ω).symm (U.complexGenerator hU ⟨gaugeEquiv φ₀ hφ Ω u, hM_dom⟩) :=
          congrArg (gaugeEquiv φ₀ hφ Ω).symm h2.symm
      _ = (gaugeEquiv φ₀ hφ Ω).symm (U.complexGenerator hU ⟨(gaugeEquiv φ₀ hφ Ω).symm.symm u,
            (LinearPMap.mem_unitaryConj_domain_iff).mp
              ((LinearPMap.mem_restrictScalars_domain _ _).mp hg₂)⟩) := by
          refine congrArg (gaugeEquiv φ₀ hφ Ω).symm (congrArg (U.complexGenerator hU) ?_)
          exact Subtype.ext (by simp)

private lemma smul_unitaryConj_eq {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (c : ℂ) (V : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    c • LinearPMap.unitaryConj V A = LinearPMap.unitaryConj V (c • A) := by
  refine LinearPMap.ext ?_ ?_
  · ext y
    rw [LinearPMap.smul_domain, LinearPMap.mem_unitaryConj_domain_iff,
      LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.smul_domain]
  · intro y hy₁ hy₂
    rw [LinearPMap.smul_apply, LinearPMap.unitaryConj_apply, LinearPMap.unitaryConj_apply,
      LinearPMap.smul_apply, map_smul]

/-- Stone generator of `gaugeGroup` equals the unitary conjugate of `U.stoneGenerator`. -/
theorem gaugeGroup_stoneGenerator_eq (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)))
    (hU : U.IsUnitary) :
    (gaugeGroup φ₀ hφ Ω U).stoneGenerator (gaugeGroup_isUnitary φ₀ hφ Ω U hU) =
      LinearPMap.unitaryConj (gaugeEquiv φ₀ hφ Ω).symm (U.stoneGenerator hU) := by
  have hGdef := StronglyContinuousGroup.stoneGenerator_def
    (gaugeGroup φ₀ hφ Ω U) (gaugeGroup_isUnitary φ₀ hφ Ω U hU)
  have hUdef := StronglyContinuousGroup.stoneGenerator_def U hU
  rw [hGdef, hUdef, gaugeGroup_complexGenerator_eq, smul_unitaryConj_eq (-Complex.I)]

private lemma isSelfAdjoint_subScalar_ofReal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (c : ℝ) :
    IsSelfAdjoint (A.subScalar (c : ℂ)) := by
  have hsub : A.subScalar (c : ℂ) = ((-(c : ℂ)) • (1 : H →L[ℂ] H)).toLinearMap +ᵥ A := by
    refine LinearPMap.ext (by simp) fun x _ hx₂ ↦ ?_
    rw [LinearPMap.subScalar_apply, LinearPMap.vadd_apply]
    simp [sub_eq_add_neg, add_comm]
  rw [hsub]
  refine LinearPMap.isSelfAdjoint_perturb_bounded hA ?_
  rw [IsSelfAdjoint, star_smul, star_one, RCLike.star_def, map_neg, Complex.conj_ofReal]

private lemma isSelfAdjoint_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (-A) := by
  have hneg : (-A : H →ₗ.[ℂ] H) = (-1 : ℂ) • A := by
    refine LinearPMap.ext ?_ ?_
    · rw [LinearPMap.neg_domain, LinearPMap.smul_domain]
    · intro x hx₁ hx₂
      rw [LinearPMap.neg_apply, LinearPMap.smul_apply, neg_one_smul]
  rw [LinearPMap.isSelfAdjoint_def, hneg, LinearPMap.adjoint_smul A (by norm_num),
    LinearPMap.isSelfAdjoint_def.mp hA]
  simp

private lemma smul_neg_linearPMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (A : H →ₗ.[ℂ] H) :
    c • (-A) = -(c • A) := by
  refine LinearPMap.ext ?_ ?_
  · rw [LinearPMap.smul_domain, LinearPMap.neg_domain, LinearPMap.neg_domain,
      LinearPMap.smul_domain]
  · intro x hx₁ hx₂
    rw [LinearPMap.smul_apply, LinearPMap.neg_apply, LinearPMap.neg_apply, LinearPMap.smul_apply,
      smul_neg]

private lemma reflect_complexGenerator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : StronglyContinuousGroup H) (hU : U.IsUnitary) :
    U.reflect.complexGenerator hU.reflect = -(U.complexGenerator hU) := by
  refine StronglyContinuousGroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _ ?_
  rw [U.reflect_generator, ← U.complexGenerator_restrictScalars hU,
    ← LinearPMap.restrictScalars_neg]

/-- Free shifted unitary group `t ↦ e^{-i t (H₀ - E₀)}` on `L²(Ω)` obtained from Stone's theorem
(`IsSelfAdjoint.existsUnique_isUnitary_complexGenerator_eq_I_smul`) applied to `H₀ - E₀`. -/
def freeUnitaryGroup {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) :
    StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)) :=
  (isSelfAdjoint_subScalar_ofReal hH₀
    E₀).existsUnique_isUnitary_complexGenerator_eq_I_smul.choose.reflect

/-- `freeUnitaryGroup H₀ hH₀ E₀` is a strongly continuous unitary group. -/
theorem freeUnitaryGroup_isUnitary {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) :
    (freeUnitaryGroup H₀ hH₀ E₀).IsUnitary :=
  ((isSelfAdjoint_subScalar_ofReal hH₀
    E₀).existsUnique_isUnitary_complexGenerator_eq_I_smul.choose_spec.1.choose).reflect

/-- The complex generator of `e^{-i t (H₀ - E₀)}` is `-i (H₀ - E₀)`. -/
theorem freeUnitaryGroup_complexGenerator {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) :
    (freeUnitaryGroup H₀ hH₀ E₀).complexGenerator (freeUnitaryGroup_isUnitary H₀ hH₀ E₀) =
      (-Complex.I) • H₀.subScalar (E₀ : ℂ) := by
  have hspec :=
    (isSelfAdjoint_subScalar_ofReal hH₀
      E₀).existsUnique_isUnitary_complexGenerator_eq_I_smul.choose_spec.1
  have hU := hspec.choose
  have hgen := hspec.choose_spec
  change ((isSelfAdjoint_subScalar_ofReal hH₀
    E₀).existsUnique_isUnitary_complexGenerator_eq_I_smul.choose).reflect.complexGenerator
      hU.reflect = _
  rw [reflect_complexGenerator _ hU, hgen]
  refine LinearPMap.ext ?_ ?_
  · rw [LinearPMap.neg_domain, LinearPMap.smul_domain, LinearPMap.smul_domain]
  · intro x hx₁ hx₂
    rw [LinearPMap.neg_apply, LinearPMap.smul_apply, LinearPMap.smul_apply, neg_smul]

/-- The Stone generator of `e^{-i t (H₀ - E₀)}` is `-(H₀ - E₀)`. -/
theorem freeUnitaryGroup_stoneGenerator {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) :
    (freeUnitaryGroup H₀ hH₀ E₀).stoneGenerator (freeUnitaryGroup_isUnitary H₀ hH₀ E₀) =
      -(H₀.subScalar (E₀ : ℂ)) := by
  have hdef := StronglyContinuousGroup.stoneGenerator_def
    (freeUnitaryGroup H₀ hH₀ E₀) (freeUnitaryGroup_isUnitary H₀ hH₀ E₀)
  rw [hdef, freeUnitaryGroup_complexGenerator]
  refine LinearPMap.ext ?_ ?_
  · rw [LinearPMap.smul_domain, LinearPMap.neg_domain, LinearPMap.smul_domain]
  · intro x hx₁ hx₂
    rw [LinearPMap.smul_apply, LinearPMap.smul_apply, LinearPMap.neg_apply, smul_smul]
    simp only [mul_neg, neg_mul, neg_neg, Complex.I_mul_I, neg_one_smul]

/-- Uniqueness of `freeUnitaryGroup`: any unitary `C₀`-group with complex generator
`-i (H₀ - E₀)` equals `freeUnitaryGroup H₀ hH₀ E₀`. -/
theorem freeUnitaryGroup_eq_of_complexGenerator {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ)
    {V : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω))} (hV : V.IsUnitary)
    (hgen : V.complexGenerator hV = (-Complex.I) • H₀.subScalar (E₀ : ℂ)) :
    V = freeUnitaryGroup H₀ hH₀ E₀ :=
  StronglyContinuousGroup.eq_of_complexGenerator_eq hV (freeUnitaryGroup_isUnitary H₀ hH₀ E₀)
    (hgen.trans (freeUnitaryGroup_complexGenerator H₀ hH₀ E₀).symm)

private def phaseModulatedGroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U₀ : StronglyContinuousGroup H) (hU₀ : U₀.IsUnitary) (E₀ : ℝ) :
    StronglyContinuousGroup H where
  toFun τ :=
    ((Complex.exp (Complex.I * (τ : ℂ) * (E₀ : ℂ)) • ContinuousLinearMap.id ℂ H).restrictScalars
      ℝ).comp (U₀ τ)
  map_zero' := ContinuousLinearMap.ext fun x ↦ by
    change Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (E₀ : ℂ)) • U₀ 0 x = x
    rw [U₀.map_zero_apply]
    simp
  map_add' s r := ContinuousLinearMap.ext fun x ↦ by
    change Complex.exp (Complex.I * ((s + r : ℝ) : ℂ) * (E₀ : ℂ)) • U₀ (s + r) x =
      Complex.exp (Complex.I * (s : ℂ) * (E₀ : ℂ)) •
        U₀ s (Complex.exp (Complex.I * (r : ℂ) * (E₀ : ℂ)) • U₀ r x)
    rw [U₀.map_add_apply, hU₀.map_smul, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  continuousAt_zero' x := by
    have hcont : Continuous fun τ : ℝ ↦
        Complex.exp (Complex.I * (τ : ℂ) * (E₀ : ℂ)) • U₀ τ x :=
      Continuous.smul (by fun_prop) (U₀.continuous_orbit x)
    exact hcont.continuousAt

private lemma phaseModulatedGroup_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U₀ : StronglyContinuousGroup H) (hU₀ : U₀.IsUnitary) (E₀ τ : ℝ) (x : H) :
    phaseModulatedGroup U₀ hU₀ E₀ τ x =
      Complex.exp (Complex.I * (τ : ℂ) * (E₀ : ℂ)) • U₀ τ x :=
  (rfl)

private lemma phaseModulatedGroup_isUnitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U₀ : StronglyContinuousGroup H) (hU₀ : U₀.IsUnitary) (E₀ : ℝ) :
    (phaseModulatedGroup U₀ hU₀ E₀).IsUnitary := by
  refine StronglyContinuousGroup.IsUnitary.intro fun τ x y ↦ ?_
  rw [phaseModulatedGroup_apply, phaseModulatedGroup_apply, inner_smul_left, inner_smul_right,
    hU₀.inner_map_map]
  have hnorm : ‖Complex.exp (Complex.I * (τ : ℂ) * (E₀ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hmul : (starRingEnd ℂ) (Complex.exp (Complex.I * (τ : ℂ) * (E₀ : ℂ))) *
      Complex.exp (Complex.I * (τ : ℂ) * (E₀ : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  rw [← mul_assoc, hmul, one_mul]

private lemma phaseModulatedGroup_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} (E₀ : ℝ)
    {U₀ : StronglyContinuousGroup H} (hU₀ : U₀.IsUnitary)
    (hgen₀ : U₀.complexGenerator hU₀ = (-Complex.I) • A)
    {x : H} (hx : x ∈ A.domain) :
    Tendsto (fun τ : ℝ ↦ (1 / τ) • (phaseModulatedGroup U₀ hU₀ E₀ τ x - x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-Complex.I) • (A ⟨x, hx⟩ - (E₀ : ℂ) • x))) := by
  let φ : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (τ : ℂ) * (E₀ : ℂ))
  have hxU₀ : x ∈ U₀.domain := by
    rw [← U₀.mem_complexDomain_iff hU₀, ← U₀.complexGenerator_domain hU₀, hgen₀,
      LinearPMap.smul_domain]
    exact hx
  have hU₀_lim : Tendsto (fun τ : ℝ ↦ (1 / τ) • (U₀ τ x - x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-Complex.I) • A ⟨x, hx⟩)) := by
    have hgt := U₀.generator_tendsto ⟨x, hxU₀⟩
    have hxC : x ∈ (U₀.complexGenerator hU₀).domain := by
      rw [U₀.complexGenerator_domain hU₀, U₀.mem_complexDomain_iff hU₀]
      exact hxU₀
    have happ : U₀.complexGenerator hU₀ ⟨x, hxC⟩ =
        U₀.generator ⟨x, by rw [U₀.generator_domain]; exact hxU₀⟩ :=
      U₀.complexGenerator_apply hU₀ ⟨x, hxC⟩
    have hstep : ∀ (G₁ G₂ : H →ₗ.[ℂ] H) (_ : G₁ = (-Complex.I) • G₂)
        (h₁ : x ∈ G₁.domain) (h₂ : x ∈ G₂.domain), G₁ ⟨x, h₁⟩ = (-Complex.I) • G₂ ⟨x, h₂⟩ := by
      rintro G₁ G₂ rfl h₁ h₂
      rw [LinearPMap.smul_apply]
    have hgen_eq := happ.symm.trans (hstep (U₀.complexGenerator hU₀) A hgen₀ hxC hx)
    rwa [hgen_eq] at hgt
  have hφ_cont : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hcont : Continuous φ := by dsimp only [φ]; fun_prop
    have h0 : φ 0 = 1 := by simp [φ]
    rw [← h0]
    exact (hcont.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
  have hφ_deriv : HasDerivAt φ (Complex.I * (E₀ : ℂ)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (τ : ℂ) * (E₀ : ℂ))
        (Complex.I * (1 : ℂ) * (E₀ : ℂ)) 0 :=
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).mul_const (E₀ : ℂ)
    simpa [φ] using h1.cexp
  have hφ_slope : Tendsto (fun τ : ℝ ↦ (1 / τ) • (φ τ - 1)) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.I * (E₀ : ℂ))) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hτ ↦ ne_of_gt hτ
    have hs := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left (nhdsWithin_mono 0 hsub)
    refine hs.congr fun τ ↦ ?_
    rw [slope_def_module, sub_zero, one_div]
    simp [φ]
  have hcomb := (hφ_cont.smul hU₀_lim).add (hφ_slope.smul_const x)
  have htarget : (1 : ℂ) • ((-Complex.I) • A ⟨x, hx⟩) + (Complex.I * (E₀ : ℂ)) • x =
      (-Complex.I) • (A ⟨x, hx⟩ - (E₀ : ℂ) • x) := by
    simp only [one_smul, smul_sub, smul_smul, neg_mul, neg_smul, mul_comm Complex.I, sub_neg_eq_add]
  rw [htarget] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [phaseModulatedGroup_apply]
  change φ τ • ((1 / τ) • (U₀ τ x - x)) + ((1 / τ) • (φ τ - 1)) • x =
    (1 / τ) • (φ τ • U₀ τ x - x)
  rw [smul_comm (φ τ) (1 / τ), smul_assoc (1 / τ) (φ τ - 1) x, ← smul_add, smul_sub, sub_smul,
    one_smul]
  congr 1
  abel

private lemma phaseModulatedGroup_complexGenerator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (E₀ : ℝ)
    {U₀ : StronglyContinuousGroup H} (hU₀ : U₀.IsUnitary)
    (hgen₀ : U₀.complexGenerator hU₀ = (-Complex.I) • A) :
    (phaseModulatedGroup U₀ hU₀ E₀).complexGenerator
        (phaseModulatedGroup_isUnitary U₀ hU₀ E₀) =
      (-Complex.I) • A.subScalar (E₀ : ℂ) := by
  let V := phaseModulatedGroup U₀ hU₀ E₀
  have hV : V.IsUnitary := phaseModulatedGroup_isUnitary U₀ hU₀ E₀
  have hle : -(A.subScalar (E₀ : ℂ)) ≤ V.stoneGenerator hV := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [LinearPMap.neg_domain, LinearPMap.subScalar_domain] at hx
      rw [V.stoneGenerator_domain hV, V.mem_complexDomain_iff hV, V.mem_domain_iff_tendsto]
      exact ⟨(-Complex.I) • (A ⟨x, hx⟩ - (E₀ : ℂ) • x),
        phaseModulatedGroup_tendsto E₀ hU₀ hgen₀ hx⟩
    · rintro ⟨x, hx₁⟩ ⟨y, hx₂⟩ rfl
      have hx₁' : x ∈ A.domain := by
        simpa [LinearPMap.neg_domain, LinearPMap.subScalar_domain] using hx₁
      have hxV : x ∈ V.domain := by
        rw [← V.mem_complexDomain_iff hV, ← V.stoneGenerator_domain hV]
        exact hx₂
      have hgen_eq := V.generator_eq_of_tendsto hxV (phaseModulatedGroup_tendsto E₀ hU₀ hgen₀ hx₁')
      have hstone_app : V.stoneGenerator hV ⟨x, hx₂⟩ =
          (-Complex.I) • V.complexGenerator hV ⟨x, by
            rw [V.complexGenerator_domain hV, ← V.stoneGenerator_domain hV]
            exact hx₂⟩ :=
        V.stoneGenerator_apply hV ⟨x, hx₂⟩
      have hcomp_app : V.complexGenerator hV ⟨x, by
          rw [V.complexGenerator_domain hV, ← V.stoneGenerator_domain hV]
          exact hx₂⟩ =
          V.generator ⟨x, by rw [V.generator_domain]; exact hxV⟩ :=
        V.complexGenerator_apply hV _
      have hI : (-Complex.I) * (-Complex.I) = -1 := by
        rw [neg_mul_neg, Complex.I_mul_I]
      rw [hstone_app, hcomp_app, hgen_eq, smul_smul, hI, neg_one_smul, LinearPMap.neg_apply,
        LinearPMap.subScalar_apply]
  have hstone : -(A.subScalar (E₀ : ℂ)) = V.stoneGenerator hV :=
    LinearPMap.eq_of_le_of_isSelfAdjoint
      (isSelfAdjoint_neg (isSelfAdjoint_subScalar_ofReal hA E₀))
      (V.isSelfAdjoint_stoneGenerator hV) hle
  rw [V.complexGenerator_eq_I_smul_stoneGenerator hV, ← hstone]
  refine (smul_neg_linearPMap Complex.I _).trans ?_
  refine LinearPMap.ext ?_ ?_
  · rw [LinearPMap.neg_domain, LinearPMap.smul_domain, LinearPMap.smul_domain]
  · intro x hx₁ hx₂
    rw [LinearPMap.neg_apply, LinearPMap.smul_apply, LinearPMap.smul_apply, ← neg_smul]

private lemma apply_eq_phase_smul_of_complexGenerator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (E₀ : ℝ)
    {U₀ U : StronglyContinuousGroup H} (hU₀ : U₀.IsUnitary) (hU : U.IsUnitary)
    (hgen₀ : U₀.complexGenerator hU₀ = (-Complex.I) • A)
    (hgen : U.complexGenerator hU = (-Complex.I) • A.subScalar (E₀ : ℂ))
    (t : ℝ) (v : H) :
    U t v = Complex.exp (Complex.I * (t : ℂ) * (E₀ : ℂ)) • U₀ t v := by
  have hV_eq : phaseModulatedGroup U₀ hU₀ E₀ = U :=
    StronglyContinuousGroup.eq_of_complexGenerator_eq
      (phaseModulatedGroup_isUnitary U₀ hU₀ E₀) hU
      ((phaseModulatedGroup_complexGenerator hA E₀ hU₀ hgen₀).trans hgen.symm)
  calc U t v = phaseModulatedGroup U₀ hU₀ E₀ t v :=
      congrArg (fun G : StronglyContinuousGroup H ↦ G t v) hV_eq.symm
    _ = Complex.exp (Complex.I * (t : ℂ) * (E₀ : ℂ)) • U₀ t v :=
      phaseModulatedGroup_apply U₀ hU₀ E₀ t v

/-- Phase-shift decomposition `e^{-i t (H₀ - E₀)} v = e^{i t E₀} • e^{-i t H₀} v`. -/
theorem freeUnitaryGroup_apply_eq_phase_smul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ t : ℝ) (v : Lp ℂ 2 (volume.restrict Ω)) :
    freeUnitaryGroup H₀ hH₀ E₀ t v =
      Complex.exp (Complex.I * (t : ℂ) * (E₀ : ℂ)) •
        freeUnitaryGroup H₀ hH₀ 0 t v := by
  have h0 : (freeUnitaryGroup H₀ hH₀ 0).complexGenerator (freeUnitaryGroup_isUnitary H₀ hH₀ 0) =
      (-Complex.I) • H₀ := by
    have h := freeUnitaryGroup_complexGenerator H₀ hH₀ 0
    rwa [Complex.ofReal_zero, LinearPMap.subScalar_zero] at h
  exact apply_eq_phase_smul_of_complexGenerator hH₀ E₀
    (freeUnitaryGroup_isUnitary H₀ hH₀ 0) (freeUnitaryGroup_isUnitary H₀ hH₀ E₀)
    h0 (freeUnitaryGroup_complexGenerator H₀ hH₀ E₀) t v

/-- Gauge-rotated Hamiltonian `L̂ = M⁻¹ (H₀ - E₀) M` on `WeightedL2` (`eq:formula_LR`). -/
def gaugeHamiltonian {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω →ₗ.[ℂ]
      WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω :=
  LinearPMap.unitaryConj (gaugeEquiv φ₀ hφ Ω).symm (H₀.subScalar (E₀ : ℂ))

/-- Equational unfolding of `gaugeHamiltonian`. -/
theorem gaugeHamiltonian_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    gaugeHamiltonian H₀ E₀ φ₀ hφ =
      LinearPMap.unitaryConj (gaugeEquiv φ₀ hφ Ω).symm (H₀.subScalar (E₀ : ℂ)) :=
  (rfl)

/-- `gaugeHamiltonian` is self-adjoint on `WeightedL2` whenever `H₀` is self-adjoint. -/
theorem gaugeHamiltonian_isSelfAdjoint {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    IsSelfAdjoint (gaugeHamiltonian H₀ E₀ φ₀ hφ) :=
  LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_subScalar_ofReal hH₀ E₀)

/-- Gauge-rotated unitary `C₀`-group `t ↦ M⁻¹ e^{-i t (H₀ - E₀)} M` on `WeightedL2`
(Appendix A, `TDLPT-revised_v2.tex:1211-1216`). -/
def gaugeUnitaryGroup {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    StronglyContinuousGroup (WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :=
  gaugeGroup φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀)

/-- Equational unfolding of `gaugeUnitaryGroup`. -/
theorem gaugeUnitaryGroup_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ = gaugeGroup φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀) :=
  (rfl)

/-- Pointwise evaluation of `gaugeUnitaryGroup`. -/
@[simp]
theorem gaugeUnitaryGroup_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (t : ℝ) (h : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ t h =
      (gaugeEquiv φ₀ hφ Ω).symm (freeUnitaryGroup H₀ hH₀ E₀ t (gaugeEquiv φ₀ hφ Ω h)) :=
  gaugeGroup_apply φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀) t h

/-- `gaugeUnitaryGroup` is a strongly continuous unitary group on `WeightedL2`. -/
theorem gaugeUnitaryGroup_isUnitary {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    (gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ).IsUnitary :=
  gaugeGroup_isUnitary φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀)
    (freeUnitaryGroup_isUnitary H₀ hH₀ E₀)

/-- Weighted `L²` norm invariance `‖e^{-i t L̂} h‖ = ‖h‖` for all `t : ℝ` (`TDLPT-revised_v2.tex`
line 1220). -/
theorem gaugeUnitaryGroup_norm {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (t : ℝ) (h : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    ‖gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ t h‖ = ‖h‖ :=
  (gaugeUnitaryGroup_isUnitary H₀ hH₀ E₀ φ₀ hφ).norm_map t h

/-- Complex generator of `gaugeUnitaryGroup` is `-i L̂`. -/
theorem gaugeUnitaryGroup_complexGenerator {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    (gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ).complexGenerator
        (gaugeUnitaryGroup_isUnitary H₀ hH₀ E₀ φ₀ hφ) =
      (-Complex.I) • gaugeHamiltonian H₀ E₀ φ₀ hφ := by
  have h1 := gaugeGroup_complexGenerator_eq φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀)
    (freeUnitaryGroup_isUnitary H₀ hH₀ E₀)
  change (gaugeGroup φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀)).complexGenerator
    (gaugeGroup_isUnitary φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀)
      (freeUnitaryGroup_isUnitary H₀ hH₀ E₀)) = _
  rw [h1, freeUnitaryGroup_complexGenerator, ← smul_unitaryConj_eq (-Complex.I),
    gaugeHamiltonian_def]

/-- Stone generator of `gaugeUnitaryGroup` is `-L̂`. -/
theorem gaugeUnitaryGroup_stoneGenerator {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    (gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ).stoneGenerator
        (gaugeUnitaryGroup_isUnitary H₀ hH₀ E₀ φ₀ hφ) =
      -(gaugeHamiltonian H₀ E₀ φ₀ hφ) := by
  have hdef := StronglyContinuousGroup.stoneGenerator_def
    (gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ) (gaugeUnitaryGroup_isUnitary H₀ hH₀ E₀ φ₀ hφ)
  rw [hdef, gaugeUnitaryGroup_complexGenerator]
  refine LinearPMap.ext ?_ ?_
  · rw [LinearPMap.smul_domain, LinearPMap.neg_domain, LinearPMap.smul_domain]
  · intro x hx₁ hx₂
    rw [LinearPMap.smul_apply, LinearPMap.smul_apply, LinearPMap.neg_apply, smul_smul]
    simp only [mul_neg, neg_mul, neg_neg, Complex.I_mul_I, neg_one_smul]

/-- Stone uniqueness: `gaugeUnitaryGroup` coincides with the reflected unique Stone unitary group
generated by the self-adjoint operator `gaugeHamiltonian H₀ E₀ φ₀ hφ`. -/
theorem gaugeUnitaryGroup_eq_unique_stone {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ =
      ((gaugeHamiltonian_isSelfAdjoint hH₀ E₀ φ₀
        hφ).existsUnique_isUnitary_complexGenerator_eq_I_smul.choose).reflect := by
  have hspec :=
    (gaugeHamiltonian_isSelfAdjoint hH₀ E₀ φ₀
      hφ).existsUnique_isUnitary_complexGenerator_eq_I_smul.choose_spec.1
  have hU := hspec.choose
  have hgen := hspec.choose_spec
  refine StronglyContinuousGroup.eq_of_complexGenerator_eq
    (gaugeUnitaryGroup_isUnitary H₀ hH₀ E₀ φ₀ hφ) hU.reflect ?_
  rw [gaugeUnitaryGroup_complexGenerator, reflect_complexGenerator _ hU, hgen]
  refine LinearPMap.ext ?_ ?_
  · rw [LinearPMap.smul_domain, LinearPMap.neg_domain, LinearPMap.smul_domain]
  · intro x hx₁ hx₂
    rw [LinearPMap.smul_apply, LinearPMap.neg_apply, LinearPMap.smul_apply, neg_smul]

/-- Phase-shift decomposition on `WeightedL2`:
`gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ t h = e^{i t E₀} • gaugeUnitaryGroup H₀ hH₀ 0 φ₀ hφ t h`. -/
theorem gaugeUnitaryGroup_apply_eq_phase_smul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀)
    (t : ℝ) (h : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω) :
    gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ t h =
      Complex.exp (Complex.I * (t : ℂ) * (E₀ : ℂ)) •
        gaugeUnitaryGroup H₀ hH₀ 0 φ₀ hφ t h := by
  rw [gaugeUnitaryGroup_apply, freeUnitaryGroup_apply_eq_phase_smul, map_smul,
    ← gaugeUnitaryGroup_apply]

/-- Forward restriction of `gaugeUnitaryGroup` recovers `gaugeSemigroup`. -/
theorem gaugeUnitaryGroup_toSemigroup_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
    (hH₀ : IsSelfAdjoint H₀) (E₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ₀) :
    (gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ).toSemigroup =
      gaugeSemigroup φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀).toSemigroup :=
  gaugeGroup_toSemigroup_eq φ₀ hφ Ω (freeUnitaryGroup H₀ hH₀ E₀)

end GaugeGroupAndStone

section DuhamelFromInitialTime

section DuhamelFromGeneral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `t₀`-anchored Duhamel variation-of-constants trajectory for a strongly continuous group `U`:
`duhamelFrom U f x₀ t₀ t = U (t - t₀) x₀ + ∫ s in t₀..t, U (t - s) (f s)`
(`TDLPT-revised_v2.tex`, Section 4.1 footnote, line 762). -/
def duhamelFrom (U : StronglyContinuousGroup X) (f : ℝ → X) (x₀ : X) (t₀ t : ℝ) : X :=
  U (t - t₀) x₀ + ∫ s in t₀..t, U (t - s) (f s)

/-- Equational unfolding of `duhamelFrom` as a function of `t`. -/
theorem duhamelFrom_def (U : StronglyContinuousGroup X) (f : ℝ → X) (x₀ : X) (t₀ : ℝ) :
    duhamelFrom U f x₀ t₀ = fun t ↦ U (t - t₀) x₀ + ∫ s in t₀..t, U (t - s) (f s) :=
  (rfl)

/-- Pointwise evaluation of `duhamelFrom`. -/
@[simp]
theorem duhamelFrom_apply (U : StronglyContinuousGroup X) (f : ℝ → X) (x₀ : X) (t₀ t : ℝ) :
    duhamelFrom U f x₀ t₀ t = U (t - t₀) x₀ + ∫ s in t₀..t, U (t - s) (f s) :=
  (rfl)

/-- Initial condition at `t = t₀`: `duhamelFrom U f x₀ t₀ t₀ = x₀`. -/
theorem duhamelFrom_self (U : StronglyContinuousGroup X) (f : ℝ → X) (x₀ : X) (t₀ : ℝ) :
    duhamelFrom U f x₀ t₀ t₀ = x₀ := by
  rw [duhamelFrom_apply, sub_self, U.map_zero_apply, intervalIntegral.integral_same, add_zero]

/-- Vanishing initial condition at `t = t₀` when `x₀ = 0`. -/
theorem duhamelFrom_zero_self (U : StronglyContinuousGroup X) (f : ℝ → X) (t₀ : ℝ) :
    duhamelFrom U f 0 t₀ t₀ = 0 :=
  duhamelFrom_self U f 0 t₀

/-- Zero-initial-state simplification `duhamelFrom U f 0 t₀ t = ∫ s in t₀..t, U (t - s) (f s)`. -/
theorem duhamelFrom_zero_init (U : StronglyContinuousGroup X) (f : ℝ → X) (t₀ t : ℝ) :
    duhamelFrom U f 0 t₀ t = ∫ s in t₀..t, U (t - s) (f s) := by
  rw [duhamelFrom_apply, map_zero, zero_add]

/-- On `t₀ ≤ t`, `duhamelFrom` equals the time-shifted semigroup Duhamel formula
`U.toSemigroup.duhamel (fun r ↦ f (t₀ + r)) x₀ (t - t₀)`. -/
theorem duhamelFrom_eq_duhamel_shift (U : StronglyContinuousGroup X) (f : ℝ → X) (x₀ : X)
    {t₀ t : ℝ} (ht : t₀ ≤ t) :
    duhamelFrom U f x₀ t₀ t = U.toSemigroup.duhamel (fun r ↦ f (t₀ + r)) x₀ (t - t₀) := by
  have hnonneg : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  rw [U.toSemigroup.duhamel_eq_add_intervalIntegral _ x₀ hnonneg,
    U.toSemigroup_realOperator_of_nonneg hnonneg, duhamelFrom_apply]
  congr 1
  have hcongr : ∫ r in (0 : ℝ)..(t - t₀),
      U.toSemigroup.realOperator ((t - t₀) - r) (f (t₀ + r)) =
      ∫ r in (0 : ℝ)..(t - t₀), U (t - (t₀ + r)) (f (t₀ + r)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hnonneg] at hr
    rw [U.toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hr.2)]
    have heq : (t - t₀) - r = t - (t₀ + r) := by ring
    rw [heq]
  have hcomp := intervalIntegral.integral_comp_add_left (fun s ↦ U (t - s) (f s)) t₀
    (a := 0) (b := t - t₀)
  rw [add_zero, add_sub_cancel] at hcomp
  exact hcomp.symm.trans hcongr.symm

/-- On `t ≤ t₀`, `duhamelFrom` equals the time-reversed semigroup Duhamel formula
`U.reflect.toSemigroup.duhamel (fun r ↦ -f (t₀ - r)) x₀ (t₀ - t)`. -/
theorem duhamelFrom_eq_reflect_duhamel_shift (U : StronglyContinuousGroup X) (f : ℝ → X) (x₀ : X)
    {t₀ t : ℝ} (ht : t ≤ t₀) :
    duhamelFrom U f x₀ t₀ t =
      U.reflect.toSemigroup.duhamel (fun r ↦ -f (t₀ - r)) x₀ (t₀ - t) := by
  have hnonneg : 0 ≤ t₀ - t := sub_nonneg.mpr ht
  rw [U.reflect.toSemigroup.duhamel_eq_add_intervalIntegral _ x₀ hnonneg,
    U.reflect.toSemigroup_realOperator_of_nonneg hnonneg, U.reflect_apply,
    show -(t₀ - t) = t - t₀ by ring, duhamelFrom_apply]
  congr 1
  have hcongr : ∫ r in (0 : ℝ)..(t₀ - t),
      U.reflect.toSemigroup.realOperator ((t₀ - t) - r) (-f (t₀ - r)) =
      -∫ r in (0 : ℝ)..(t₀ - t), U (t - (t₀ - r)) (f (t₀ - r)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hnonneg] at hr
    rw [U.reflect.toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hr.2), U.reflect_apply,
      map_neg]
    have heq : -((t₀ - t) - r) = t - (t₀ - r) := by ring
    rw [heq]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun s ↦ U (t - s) (f s)) t₀
    (a := 0) (b := t₀ - t)
  rw [sub_zero, sub_sub_cancel] at hcomp
  rw [hcongr, hcomp, intervalIntegral.integral_symm]

/-- Two-sided classical solvability of `duhamelFrom` on all of `ℝ`: for `x₀ ∈ U.domain` and
continuous `f`, `s ↦ U.generator (f s)`, `u t = duhamelFrom U f x₀ t₀ t` satisfies
`u'(t) = U.generator (u t) + f t` at every `t : ℝ`. -/
theorem duhamelFrom_hasDerivAt [CompleteSpace X] (U : StronglyContinuousGroup X)
    {f : ℝ → X} {x₀ : X} (hx₀ : x₀ ∈ U.domain) (hf : Continuous f)
    (hAf : ∃ g : ℝ → X, Continuous g ∧
      ∀ s : ℝ, ∃ hs : f s ∈ U.domain,
        U.generator ⟨f s, by rw [U.generator_domain]; exact hs⟩ = g s)
    (t₀ t : ℝ) :
    ∃ hut : duhamelFrom U f x₀ t₀ t ∈ U.domain,
      HasDerivAt (duhamelFrom U f x₀ t₀)
        (U.generator ⟨duhamelFrom U f x₀ t₀ t, by rw [U.generator_domain]; exact hut⟩ + f t)
        t := by
  obtain ⟨g, hg_cont, hg_eq⟩ := hAf
  have hx₀S : x₀ ∈ U.toSemigroup.domain := by rwa [← U.domain_def]
  have hfwd : IsInhomogeneousClassicalSolution U.toSemigroup.generator
      (fun r ↦ f (t₀ + r)) x₀ (U.toSemigroup.duhamel (fun r ↦ f (t₀ + r)) x₀) := by
    refine U.toSemigroup.isInhomogeneousClassicalSolution_duhamel hx₀S
      (hf.comp (continuous_const.add continuous_id)).continuousOn
      ⟨fun r ↦ g (t₀ + r), (hg_cont.comp (continuous_const.add continuous_id)).continuousOn,
        fun r _ ↦ ?_⟩
    obtain ⟨hs, hgs⟩ := hg_eq (t₀ + r)
    have hsS : f (t₀ + r) ∈ U.toSemigroup.domain := by rwa [← U.domain_def]
    refine ⟨hsS, ?_⟩
    exact (group_toSemigroup_generator_coe U _ (by rw [U.generator_domain]; exact hs)).trans hgs
  have hx₀_refl : x₀ ∈ U.reflect.toSemigroup.domain := by
    rw [← U.reflect.domain_def, U.reflect_domain]
    exact hx₀
  have hbwd : IsInhomogeneousClassicalSolution U.reflect.toSemigroup.generator
      (fun r ↦ -f (t₀ - r)) x₀ (U.reflect.toSemigroup.duhamel (fun r ↦ -f (t₀ - r)) x₀) := by
    refine U.reflect.toSemigroup.isInhomogeneousClassicalSolution_duhamel hx₀_refl
      (hf.comp (continuous_const.sub continuous_id)).neg.continuousOn
      ⟨fun r ↦ g (t₀ - r), (hg_cont.comp (continuous_const.sub continuous_id)).continuousOn,
        fun r _ ↦ ?_⟩
    obtain ⟨hs, hgs⟩ := hg_eq (t₀ - r)
    have hs_refl : -f (t₀ - r) ∈ U.reflect.toSemigroup.domain := by
      rw [← U.reflect.domain_def, U.reflect_domain]
      exact U.domain.neg_mem hs
    refine ⟨hs_refl, ?_⟩
    have h1 := group_toSemigroup_generator_coe U.reflect
      (by rw [U.reflect.toSemigroup.generator_domain]; exact hs_refl)
      (by rw [U.reflect.generator_domain, U.reflect_domain]; exact U.domain.neg_mem hs)
    have hgen_neg : ∀ (G₁ G₂ : X →ₗ.[ℝ] X) (_ : G₁ = -G₂)
        (h₁ : -f (t₀ - r) ∈ G₁.domain) (h₂ : f (t₀ - r) ∈ G₂.domain),
        G₁ ⟨-f (t₀ - r), h₁⟩ = G₂ ⟨f (t₀ - r), h₂⟩ := by
      rintro G₁ G₂ rfl h₁ h₂
      rw [LinearPMap.neg_apply, show (⟨-f (t₀ - r), h₁⟩ : G₂.domain) = -⟨f (t₀ - r), h₂⟩
        from Subtype.ext rfl, G₂.map_neg, neg_neg]
    exact h1.trans ((hgen_neg U.reflect.generator U.generator U.reflect_generator _ _).trans hgs)
  have hderiv_ge : ∀ τ : ℝ, t₀ ≤ τ →
      ∃ hτ : duhamelFrom U f x₀ t₀ τ ∈ U.domain,
        HasDerivWithinAt (duhamelFrom U f x₀ t₀)
          (U.generator ⟨duhamelFrom U f x₀ t₀ τ, by rw [U.generator_domain]; exact hτ⟩ + f τ)
          (Ici t₀) τ := by
    intro τ hτ
    have hmem : τ - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr hτ
    have hdom : duhamelFrom U f x₀ t₀ τ ∈ U.domain := by
      rw [duhamelFrom_eq_duhamel_shift U f x₀ hτ, U.domain_def, ← U.toSemigroup.generator_domain]
      exact hfwd.mem_domain hmem
    refine ⟨hdom, ?_⟩
    have hd_shift := hfwd.hasDerivWithinAt hmem
    have hsub : HasDerivWithinAt (fun s : ℝ ↦ s - t₀) 1 (Ici t₀) τ :=
      ((hasDerivAt_id τ).sub_const t₀).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (Ici t₀) (Ici 0) :=
      fun s hs ↦ sub_nonneg.mpr hs
    have hcomp := hd_shift.scomp τ hsub hmaps
    simp only [one_smul, add_sub_cancel] at hcomp
    have hgen_eq : U.toSemigroup.generator ⟨U.toSemigroup.duhamel (fun r ↦ f (t₀ + r)) x₀ (τ - t₀),
        hfwd.mem_domain hmem⟩ =
        U.generator ⟨duhamelFrom U f x₀ t₀ τ, by rw [U.generator_domain]; exact hdom⟩ := by
      have h1 := group_toSemigroup_generator_coe U (hfwd.mem_domain hmem)
        (by rw [U.generator_def]; exact hfwd.mem_domain hmem)
      exact h1.trans (congrArg U.generator
        (Subtype.ext (duhamelFrom_eq_duhamel_shift U f x₀ hτ).symm))
    rw [hgen_eq] at hcomp
    exact hcomp.congr (fun s hs ↦ duhamelFrom_eq_duhamel_shift U f x₀ hs)
      (duhamelFrom_eq_duhamel_shift U f x₀ hτ)
  have hderiv_le : ∀ τ : ℝ, τ ≤ t₀ →
      ∃ hτ : duhamelFrom U f x₀ t₀ τ ∈ U.domain,
        HasDerivWithinAt (duhamelFrom U f x₀ t₀)
          (U.generator ⟨duhamelFrom U f x₀ t₀ τ, by rw [U.generator_domain]; exact hτ⟩ + f τ)
          (Iic t₀) τ := by
    intro τ hτ
    have hmem : t₀ - τ ∈ Ici (0 : ℝ) := sub_nonneg.mpr hτ
    have hdom : duhamelFrom U f x₀ t₀ τ ∈ U.domain := by
      rw [← U.reflect_domain, U.reflect.domain_def, ← U.reflect.toSemigroup.generator_domain,
        duhamelFrom_eq_reflect_duhamel_shift U f x₀ hτ]
      exact hbwd.mem_domain hmem
    refine ⟨hdom, ?_⟩
    have hd_refl := hbwd.hasDerivWithinAt hmem
    have hsub : HasDerivWithinAt (fun s : ℝ ↦ t₀ - s) (-1) (Iic t₀) τ :=
      ((hasDerivAt_const τ t₀).sub (hasDerivAt_id τ)).congr_deriv (by ring) |>.hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ ↦ t₀ - s) (Iic t₀) (Ici 0) :=
      fun s hs ↦ sub_nonneg.mpr hs
    have hcomp := hd_refl.scomp τ hsub hmaps
    simp only [sub_sub_cancel] at hcomp
    have hneg_eq :
        (-1 : ℝ) • (U.reflect.toSemigroup.generator
          ⟨U.reflect.toSemigroup.duhamel (fun r ↦ -f (t₀ - r)) x₀ (t₀ - τ),
            hbwd.mem_domain hmem⟩ + -f τ) =
        U.generator ⟨duhamelFrom U f x₀ t₀ τ, by rw [U.generator_domain]; exact hdom⟩ + f τ := by
      have hgen_refl : U.reflect.toSemigroup.generator
          ⟨U.reflect.toSemigroup.duhamel (fun r ↦ -f (t₀ - r)) x₀ (t₀ - τ),
            hbwd.mem_domain hmem⟩ =
          -(U.generator ⟨duhamelFrom U f x₀ t₀ τ, by rw [U.generator_domain]; exact hdom⟩) := by
        have h1 := group_toSemigroup_generator_coe U.reflect (hbwd.mem_domain hmem)
          (by rw [U.reflect.generator_def]; exact hbwd.mem_domain hmem)
        have hstep : ∀ (G₁ G₂ : X →ₗ.[ℝ] X) (_ : G₁ = -G₂)
            (h₁ : U.reflect.toSemigroup.duhamel (fun r ↦ -f (t₀ - r)) x₀ (t₀ - τ) ∈ G₁.domain)
            (h₂ : duhamelFrom U f x₀ t₀ τ ∈ G₂.domain),
            G₁ ⟨U.reflect.toSemigroup.duhamel (fun r ↦ -f (t₀ - r)) x₀ (t₀ - τ), h₁⟩ =
              -G₂ ⟨duhamelFrom U f x₀ t₀ τ, h₂⟩ := by
          rintro G₁ G₂ rfl h₁ h₂
          rw [LinearPMap.neg_apply]
          exact congrArg (-G₂ ·) (Subtype.ext (duhamelFrom_eq_reflect_duhamel_shift U f x₀ hτ).symm)
        exact h1.trans (hstep U.reflect.generator U.generator U.reflect_generator _ _)
      rw [hgen_refl, neg_one_smul, neg_add, neg_neg, neg_neg]
    rw [hneg_eq] at hcomp
    exact hcomp.congr (fun s hs ↦ duhamelFrom_eq_reflect_duhamel_shift U f x₀ hs)
      (duhamelFrom_eq_reflect_duhamel_shift U f x₀ hτ)
  rcases lt_trichotomy t t₀ with ht | h_eq | ht
  · obtain ⟨hut, hd⟩ := hderiv_le t ht.le
    exact ⟨hut, hd.hasDerivAt (Iic_mem_nhds ht)⟩
  · subst h_eq
    obtain ⟨hut, hd_ge⟩ := hderiv_ge t le_rfl
    obtain ⟨_, hd_le⟩ := hderiv_le t le_rfl
    have h_univ : HasDerivWithinAt (duhamelFrom U f x₀ t)
        (U.generator ⟨duhamelFrom U f x₀ t t, by rw [U.generator_domain]; exact hut⟩ + f t)
        univ t := by
      simpa only [Iic_union_Ici] using hd_le.union hd_ge
    exact ⟨hut, hasDerivWithinAt_univ.mp h_univ⟩
  · obtain ⟨hut, hd⟩ := hderiv_ge t ht.le
    exact ⟨hut, hd.hasDerivAt (Ici_mem_nhds ht)⟩

end DuhamelFromGeneral

section DuhamelFromComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex-linear Schrödinger `t₀`-Duhamel formula with vanishing initial condition at `t = t₀`:
`duhamelFrom U (fun s ↦ (-i) • Q s) 0 t₀ t = (-i) • ∫ s in t₀..t, U (t - s) (Q s)`
(`TDLPT-revised_v2.tex:762`). -/
theorem duhamelFrom_schrodinger_zero_init (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    (Q : ℝ → H) (t₀ t : ℝ) :
    duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀ t =
      (-Complex.I) • ∫ s in t₀..t, U (t - s) (Q s) := by
  rw [duhamelFrom_zero_init]
  have heq : (fun s ↦ U (t - s) ((-Complex.I) • Q s)) =
      fun s ↦ (-Complex.I) • U (t - s) (Q s) := by
    funext s
    exact hU.map_smul (t - s) (-Complex.I) (Q s)
  rw [heq]
  exact intervalIntegral.integral_smul (-Complex.I) _

/-- Complex Schrödinger classical ODE for the `t₀`-Duhamel formula: when `U.complexGenerator hU =
(-i) • L`, `u(t) = -i ∫_{t₀}^t U(t - s) Q(s) ds` solves `i u'(t) = L u(t) + Q(t)` with
`u(t₀) = 0` for all `t : ℝ`. -/
theorem duhamelFrom_schrodinger_hasDerivAt [CompleteSpace H] (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) {L : H →ₗ.[ℂ] H} (hgen : U.complexGenerator hU = (-Complex.I) • L)
    {Q : ℝ → H} (hQ : Continuous Q)
    (hLQ : ∃ g : ℝ → H, Continuous g ∧
      ∀ s : ℝ, ∃ hs : Q s ∈ L.domain, L ⟨Q s, hs⟩ = g s)
    (t₀ t : ℝ) :
    ∃ hut : duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀ t ∈ L.domain,
      HasDerivAt (duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀)
        ((-Complex.I) • (L ⟨duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀ t, hut⟩ + Q t)) t ∧
      Complex.I • deriv (duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀) t =
        L ⟨duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀ t, hut⟩ + Q t := by
  obtain ⟨g, hg_cont, hg_eq⟩ := hLQ
  have hdom_iff : ∀ x : H, x ∈ U.domain ↔ x ∈ L.domain := fun x ↦ by
    erw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hgen,
      LinearPMap.smul_domain]
  have hU_apply : ∀ (x : H) (hxU : x ∈ U.domain) (hxL : x ∈ L.domain),
      U.generator ⟨x, by rw [U.generator_domain]; exact hxU⟩ = (-Complex.I) • L ⟨x, hxL⟩ := by
    intro x hxU hxL
    have hxC : x ∈ (U.complexGenerator hU).domain := by
      rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]
      exact hxU
    rw [← U.complexGenerator_apply hU ⟨x, hxC⟩]
    have hsm : ∀ (G₁ G₂ : H →ₗ.[ℂ] H) (_ : G₁ = (-Complex.I) • G₂)
        (h₁ : x ∈ G₁.domain) (h₂ : x ∈ G₂.domain), G₁ ⟨x, h₁⟩ = (-Complex.I) • G₂ ⟨x, h₂⟩ := by
      rintro G₁ G₂ rfl h₁ h₂
      rw [LinearPMap.smul_apply]
    exact hsm (U.complexGenerator hU) L hgen hxC hxL
  have hAf : ∃ g' : ℝ → H, Continuous g' ∧
      ∀ s : ℝ, ∃ hs : (-Complex.I) • Q s ∈ U.domain,
        U.generator ⟨(-Complex.I) • Q s, by rw [U.generator_domain]; exact hs⟩ = g' s := by
    refine ⟨fun s ↦ -(g s), hg_cont.neg, fun s ↦ ?_⟩
    obtain ⟨hsL, hgs⟩ := hg_eq s
    have hImemL : (-Complex.I) • Q s ∈ L.domain := L.domain.smul_mem (-Complex.I) hsL
    have hImemU : (-Complex.I) • Q s ∈ U.domain := (hdom_iff _).mpr hImemL
    refine ⟨hImemU, ?_⟩
    rw [hU_apply ((-Complex.I) • Q s) hImemU hImemL,
      show (⟨(-Complex.I) • Q s, hImemL⟩ : L.domain) = (-Complex.I) • ⟨Q s, hsL⟩
        from Subtype.ext rfl, L.map_smul, hgs, smul_smul]
    simp only [mul_neg, neg_mul, neg_neg, Complex.I_mul_I, neg_one_smul]
  have hQ_cont : Continuous fun s : ℝ ↦ (-Complex.I) • Q s := continuous_const.smul hQ
  obtain ⟨hutU, hd⟩ := duhamelFrom_hasDerivAt U U.domain.zero_mem hQ_cont hAf t₀ t
  have hutL : duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀ t ∈ L.domain :=
    (hdom_iff _).mp hutU
  have h_rhs : U.generator ⟨duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀ t,
      by rw [U.generator_domain]; exact hutU⟩ + (-Complex.I) • Q t =
      (-Complex.I) • (L ⟨duhamelFrom U (fun s ↦ (-Complex.I) • Q s) 0 t₀ t, hutL⟩ + Q t) := by
    rw [hU_apply _ hutU hutL, smul_add]
  rw [h_rhs] at hd
  refine ⟨hutL, hd, ?_⟩
  rw [hd.deriv, smul_smul]
  simp

end DuhamelFromComplex

end DuhamelFromInitialTime

section NonVacuityWitness

private lemma freeUnitaryGroup_zero_eq_id (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    let H := Lp ℂ 2 (volume.restrict Ω)
    let H₀ : H →ₗ.[ℂ] H := ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤
    let hH₀ : IsSelfAdjoint H₀ :=
      LinearPMap.isSelfAdjoint_toPMap_top (by rw [IsSelfAdjoint, star_zero] :
        IsSelfAdjoint (0 : H →L[ℂ] H))
    ∀ t v, freeUnitaryGroup H₀ hH₀ 0 t v = v := by
  intro H H₀ hH₀ t v
  let I₀ : StronglyContinuousGroup H :=
    { toFun := fun _ ↦ ContinuousLinearMap.id ℝ H
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      continuousAt_zero' := fun _ ↦ continuousAt_const }
  have hI₀ : I₀.IsUnitary := StronglyContinuousGroup.IsUnitary.intro fun _ _ _ ↦ rfl
  have hlim : ∀ x : H, Tendsto (fun s : ℝ ↦ (1 / s) • (I₀ s x - x)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : H)) :=
    fun x ↦ by
      have hfun : (fun s : ℝ ↦ (1 / s) • (I₀ s x - x)) = fun _ ↦ (0 : H) := funext fun s ↦ by
        change (1 / s) • (x - x) = 0
        simp
      rw [hfun]
      exact tendsto_const_nhds
  have hdom : ∀ x : H, x ∈ I₀.domain := fun x ↦
    (I₀.mem_domain_iff_tendsto x).mpr ⟨0, hlim x⟩
  have hgen0 : I₀.generator = (((0 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤).restrictScalars ℝ := by
    refine LinearPMap.ext ?_ ?_
    · ext x
      rw [I₀.generator_domain, LinearPMap.mem_restrictScalars_domain]
      exact ⟨fun _ ↦ trivial, fun _ ↦ hdom x⟩
    · intro x _ _
      rw [LinearPMap.restrictScalars_apply]
      exact I₀.generator_eq_of_tendsto (hdom x) (hlim x)
  have hcomplex : I₀.complexGenerator hI₀ = (-Complex.I) • H₀.subScalar (0 : ℂ) := by
    rw [StronglyContinuousGroup.complexGenerator_eq_of_generator_eq_restrictScalars I₀ hI₀ hgen0,
      LinearPMap.subScalar_zero]
    refine LinearPMap.ext ?_ ?_
    · rw [LinearPMap.smul_domain]
    · intro x _ _
      rw [LinearPMap.smul_apply]
      change (0 : H →L[ℂ] H) x = (-Complex.I) • ((0 : H →L[ℂ] H) x)
      simp
  have heq : I₀ = freeUnitaryGroup H₀ hH₀ 0 :=
    freeUnitaryGroup_eq_of_complexGenerator hH₀ 0 hI₀ hcomplex
  rw [← heq]
  rfl

/-- Unconditional non-vacuity witness on `d = 1`, `Ω = Set.univ`, `φ₀(x) = x₀² / 2`,
`H₀ = (0 : L² →ₗ[ℂ] L²).toPMap ⊤`, `E₀ = 1 / 2`: verifies `IsSelfAdjoint H₀`,
`gaugeUnitaryGroup_isUnitary`, nontriviality of the forced `duhamelFrom` solution at `t = π`,
and exact satisfaction of the complex Schrödinger Cauchy equation everywhere. -/
theorem gaugeUnitaryGroup_nonvacuity_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let φ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2 / 2
    have hφ : Measurable φ₀ := by fun_prop
    let H₀ : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
      ((0 : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)) :
        Lp ℂ 2 (volume.restrict Ω) →ₗ[ℂ] Lp ℂ 2 (volume.restrict Ω)).toPMap ⊤
    ∃ hH₀ : IsSelfAdjoint H₀,
      let E₀ : ℝ := 1 / 2
      let U := gaugeUnitaryGroup H₀ hH₀ E₀ φ₀ hφ
      let L := gaugeHamiltonian H₀ E₀ φ₀ hφ
      U.IsUnitary ∧
      ∃ q₀ : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω,
        q₀ ≠ 0 ∧
        duhamelFrom U (fun _ ↦ (-Complex.I) • q₀) 0 0 Real.pi ≠ 0 ∧
        ∀ t : ℝ, ∃ hut : duhamelFrom U (fun _ ↦ (-Complex.I) • q₀) 0 0 t ∈ L.domain,
          Complex.I • deriv (duhamelFrom U (fun _ ↦ (-Complex.I) • q₀) 0 0) t =
            L ⟨duhamelFrom U (fun _ ↦ (-Complex.I) • q₀) 0 0 t, hut⟩ + q₀ := by
  intro Ω φ₀ hφ H₀
  have hH₀ : IsSelfAdjoint H₀ :=
    LinearPMap.isSelfAdjoint_toPMap_top (by rw [IsSelfAdjoint, star_zero] :
      IsSelfAdjoint (0 : _ →L[ℂ] _))
  refine ⟨hH₀, ?_⟩
  intro E₀ U L
  refine ⟨gaugeUnitaryGroup_isUnitary H₀ hH₀ E₀ φ₀ hφ, ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let μ := weightedMeasure (fun x ↦ Real.exp (-φ₀ x)) Ω
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_le : μ B ≤ volume B := by
    dsimp only [μ]
    rw [weightedMeasure_def]
    have hmono : (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ₀ x) ^ 2)) ≤
        (volume.restrict Ω).withDensity (fun _ ↦ (1 : ℝ≥0∞)) :=
      MeasureTheory.withDensity_mono (Eventually.of_forall fun x ↦ by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : Real.exp (-φ₀ x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp only [φ₀]; positivity))
        nlinarith [Real.exp_pos (-φ₀ x)])
    refine (hmono B).trans ?_
    simp [Measure.restrict_univ, Ω]
  have hB_lt_top : μ B ≠ ⊤ := (lt_of_le_of_lt hB_le measure_ball_lt_top).ne
  have hq_mem : MemLp (B.indicator fun _ ↦ (1 : ℂ)) 2 μ :=
    MeasureTheory.memLp_indicator_const 2 hB_meas.nullMeasurableSet (1 : ℂ) (Or.inr hB_lt_top)
  let q₀ : WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω := hq_mem.toLp _
  have hq_ne : q₀ ≠ 0 := by
    intro h0
    have hnorm0 : ‖q₀‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    have hnorm_eq : ‖q₀‖ ^ 2 = ∫ x in Ω, ‖(q₀ : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 *
        Real.exp (-φ₀ x) ^ 2 :=
      weightedL2_norm_sq_eq _ Ω hφ.neg.exp.aemeasurable q₀
    have hae_q : (q₀ : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] B.indicator fun _ ↦ (1 : ℂ) := by
      have hae_μ : (q₀ : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μ] B.indicator fun _ ↦ (1 : ℂ) :=
        MemLp.coeFn_toLp hq_mem
      have hac : volume.restrict Ω ≪ μ := by
        dsimp only [μ]
        rw [weightedMeasure_def]
        exact withDensity_absolutelyContinuous'
          ((hφ.neg.exp.pow_const 2).ennreal_ofReal.aemeasurable)
          (Eventually.of_forall fun x ↦
            (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (Real.exp_pos (-φ₀ x)))).ne')
      simpa only [Ω, Measure.restrict_univ] using hae_μ.filter_mono hac.ae_le
    have hint_eq : ∫ x in Ω, ‖(q₀ : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 * Real.exp (-φ₀ x) ^ 2 =
        ∫ x in B, Real.exp (-φ₀ x) ^ 2 := by
      have h1 : ∫ x in Ω, ‖(q₀ : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 * Real.exp (-φ₀ x) ^ 2 =
          ∫ x, ‖B.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 * Real.exp (-φ₀ x) ^ 2 := by
        change ∫ x in Set.univ,
          ‖(q₀ : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 * Real.exp (-φ₀ x) ^ 2 = _
        rw [MeasureTheory.setIntegral_univ]
        refine integral_congr_ae ?_
        filter_upwards [hae_q] with x hx
        rw [hx]
      rw [h1]
      have h2 : (fun x ↦ ‖B.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 * Real.exp (-φ₀ x) ^ 2) =
          B.indicator (fun x ↦ Real.exp (-φ₀ x) ^ 2) := by
        funext x
        by_cases hx : x ∈ B <;> simp [hx]
      rw [h2, integral_indicator hB_meas]
    have hpos : 0 < ∫ x in B, Real.exp (-φ₀ x) ^ 2 := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-φ₀ x) ^ 2) := by
        dsimp only [φ₀]
        fun_prop
      have hint_B : IntegrableOn (fun x ↦ Real.exp (-φ₀ x) ^ 2) B volume :=
        (hcont.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set
          Metric.ball_subset_closedBall
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun x ↦ sq_nonneg _) hint_B]
      have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-φ₀ x) ^ 2) =
          Set.univ := by
        ext x
        simp
      rw [hsupp, univ_inter]
      exact Metric.measure_ball_pos volume 0 one_pos
    linarith [hnorm0, hnorm_eq, hint_eq]
  refine ⟨q₀, hq_ne, ?_, ?_⟩
  · have hU_act : ∀ s : ℝ, U s q₀ = Complex.exp (Complex.I * (s : ℂ) * (E₀ : ℂ)) • q₀ := by
      intro s
      dsimp only [U]
      rw [gaugeUnitaryGroup_apply, freeUnitaryGroup_apply_eq_phase_smul,
        freeUnitaryGroup_zero_eq_id, map_smul, LinearIsometryEquiv.symm_apply_apply]
    have hdu := duhamelFrom_schrodinger_zero_init U
      (gaugeUnitaryGroup_isUnitary H₀ hH₀ E₀ φ₀ hφ) (fun _ ↦ q₀) 0 Real.pi
    rw [show duhamelFrom U (fun _ ↦ (-Complex.I) • q₀) 0 0 Real.pi =
        (-Complex.I) • ∫ s in (0 : ℝ)..Real.pi, U (Real.pi - s) q₀ from hdu]
    have hcongr : (fun s : ℝ ↦ U (Real.pi - s) q₀) =
        fun s : ℝ ↦ Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * (E₀ : ℂ)) • q₀ := by
      funext s
      exact hU_act (Real.pi - s)
    rw [hcongr, intervalIntegral.integral_smul_const]
    let F : ℝ → ℂ := fun s ↦
      (2 : ℂ) * Complex.I * Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * (E₀ : ℂ))
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * (E₀ : ℂ))) s := by
      intro s _
      have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((Real.pi - τ : ℝ) : ℂ) * (E₀ : ℂ))
          (Complex.I * (-1 : ℂ) * (E₀ : ℂ)) s := by
        have hsub : HasDerivAt (fun τ : ℝ ↦ Real.pi - τ) (-1 : ℝ) s :=
          ((hasDerivAt_const s Real.pi).sub (hasDerivAt_id s)).congr_deriv (by ring)
        have hsubC : HasDerivAt (fun τ : ℝ ↦ ((Real.pi - τ : ℝ) : ℂ)) (-1 : ℂ) s := by
          simpa using hsub.ofReal_comp
        exact (hsubC.const_mul Complex.I).mul_const (E₀ : ℂ)
      have h2 := h1.cexp
      have h3 := h2.const_mul ((2 : ℂ) * Complex.I)
      have hcoeff : (2 : ℂ) * Complex.I *
          (Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * (E₀ : ℂ)) *
            (Complex.I * (-1 : ℂ) * (E₀ : ℂ))) =
          Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * (E₀ : ℂ)) := by
        dsimp only [E₀]
        calc (2 : ℂ) * Complex.I *
              (Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
                (Complex.I * (-1 : ℂ) * ((1 / 2 : ℝ) : ℂ)))
            = -(Complex.I * Complex.I) *
                Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) := by
              push_cast; ring
          _ = Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) := by
              rw [Complex.I_mul_I]; ring
      exact h3.congr_deriv hcoeff
    have hint_cont : IntervalIntegrable
        (fun s : ℝ ↦ Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * (E₀ : ℂ)))
        volume 0 Real.pi :=
      (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (Complex.I * ((Real.pi - s : ℝ) : ℂ) * (E₀ : ℂ))).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
    have hF_pi : F Real.pi = 2 * Complex.I := by simp [F]
    have hF_zero : F 0 = -2 := by
      have hexp : Complex.exp (Complex.I * ((Real.pi - 0 : ℝ) : ℂ) * (E₀ : ℂ)) = Complex.I := by
        dsimp only [E₀]
        rw [sub_zero, show Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
        simp
      dsimp only [F]
      rw [hexp, mul_assoc, Complex.I_mul_I]
      ring
    rw [hF_pi, hF_zero, smul_smul]
    have hscalar : (-Complex.I) * (2 * Complex.I - (-2 : ℂ)) = 2 - 2 * Complex.I := by
      calc (-Complex.I) * (2 * Complex.I - (-2 : ℂ))
          = -(2 : ℂ) * (Complex.I * Complex.I) - 2 * Complex.I := by ring
        _ = 2 - 2 * Complex.I := by rw [Complex.I_mul_I]; ring
    rw [hscalar]
    refine smul_ne_zero ?_ hq_ne
    intro hzero
    have hre := congrArg Complex.re hzero
    norm_num at hre
  · intro t
    have hqL : q₀ ∈ L.domain := by
      dsimp only [L, gaugeHamiltonian]
      rw [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.subScalar_domain]
      trivial
    have hLQ' : ∃ g : ℝ → WeightedL2 (fun x ↦ Real.exp (-φ₀ x)) Ω, Continuous g ∧
        ∀ s : ℝ, ∃ hs : q₀ ∈ L.domain, L ⟨q₀, hs⟩ = g s :=
      ⟨fun _ ↦ L ⟨q₀, hqL⟩, continuous_const, fun _ ↦ ⟨hqL, rfl⟩⟩
    obtain ⟨hut, _, hode⟩ := duhamelFrom_schrodinger_hasDerivAt U
      (gaugeUnitaryGroup_isUnitary H₀ hH₀ E₀ φ₀ hφ)
      (gaugeUnitaryGroup_complexGenerator H₀ hH₀ E₀ φ₀ hφ) continuous_const hLQ' 0 t
    exact ⟨hut, hode⟩

end NonVacuityWitness

end Papers.arxiv_2604_14812
