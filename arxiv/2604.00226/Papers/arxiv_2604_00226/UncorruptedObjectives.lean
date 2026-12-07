module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Uncorrupted Objectives, Change of Measure, and Rockafellian Formulations

This module formalizes the augmented CVaR objective `φ`, reduced random objectives `𝒥`,
Radon–Nikodym change-of-measure framework `(ℙ ≪ μ, ρ = dℙ / dμ)`, uncorrupted Rockafellian `Φ`,
and `δ`-smoothed uncorrupted objective `φ^δ` and Rockafellian `Φ^δ` from Section 3 of Antil, Bustos,
Carney, and Venegas (`arXiv:2604.00226v2`).

## Main declarations

* `Papers.«arxiv-2604.00226».controlObj`,
  `Papers.«arxiv-2604.00226».reducedObj`,
  `Papers.«arxiv-2604.00226».reducedObjShift`,
  `Papers.«arxiv-2604.00226».posPartReducedObj`,
  `Papers.«arxiv-2604.00226».smoothReducedObj`,
* `Papers.«arxiv-2604.00226».uncorruptedObj`,
  `Papers.«arxiv-2604.00226».uncorruptedObj_eq_bochner`,
  `Papers.«arxiv-2604.00226».uncorruptedObjEReal`,
  `Papers.«arxiv-2604.00226».uncorruptedObjEReal_coe`.
* `Papers.«arxiv-2604.00226».MeasureChangeAssump`,
  `Papers.«arxiv-2604.00226».rnDensity`,
  `Papers.«arxiv-2604.00226».lintegral_rnDensity_eq_one`,
  `Papers.«arxiv-2604.00226».lintegral_ofReal_eq_lintegral_mul_rnDensity`,
  `Papers.«arxiv-2604.00226».uncorruptedObj_eq_rnIntegral`.
* `Papers.«arxiv-2604.00226».uncorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».isRockafellian_uncorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».uncorruptedRockafellianEReal`,
  `Papers.«arxiv-2604.00226».isRockafellian_uncorruptedRockafellianEReal`,
  `Papers.«arxiv-2604.00226».uncorruptedRockafellianEReal_coe`.
* `Papers.«arxiv-2604.00226».smoothedObj`,
  `Papers.«arxiv-2604.00226».smoothedObj_eq_probIntegral`,
  `Papers.«arxiv-2604.00226».smoothedObj_eq_bochner`,
  `Papers.«arxiv-2604.00226».smoothedRockafellian`,
  `Papers.«arxiv-2604.00226».isRockafellian_smoothedRockafellian`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (3.1): `Papers.«arxiv-2604.00226».controlObj`,
  `Papers.«arxiv-2604.00226».reducedObj`, `Papers.«arxiv-2604.00226».reducedObjShift`,
  `Papers.«arxiv-2604.00226».posPartReducedObj`,
  `Papers.«arxiv-2604.00226».smoothReducedObj`,
  `Papers.«arxiv-2604.00226».uncorruptedObj`,
  `Papers.«arxiv-2604.00226».uncorruptedObj_eq_bochner`,
  `Papers.«arxiv-2604.00226».uncorruptedObjEReal`.
* `Preprint.tex` (`arXiv:2604.00226v2`), Assumption 3.1:
  `Papers.«arxiv-2604.00226».MeasureChangeAssump`,
  `Papers.«arxiv-2604.00226».rnDensity`,
  `Papers.«arxiv-2604.00226».lintegral_rnDensity_eq_one`,
  `Papers.«arxiv-2604.00226».uncorruptedObj_eq_rnIntegral`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (3.3): `Papers.«arxiv-2604.00226».uncorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».isRockafellian_uncorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».uncorruptedRockafellianEReal`,
  `Papers.«arxiv-2604.00226».isRockafellian_uncorruptedRockafellianEReal`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (3.9) and eq. (3.10):
  `Papers.«arxiv-2604.00226».smoothedObj`,
  `Papers.«arxiv-2604.00226».smoothedRockafellian`,
  `Papers.«arxiv-2604.00226».isRockafellian_smoothedRockafellian`.

## Source notes

* In `arXiv:2604.00226v2`, eq. (3.9) prints `f(z)` where
  `f(z, γ) = f₀(z) + γ` is intended, matching eq. (3.10).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Reduced objectives and augmented uncorrupted objective -/

section ReducedObjectives

variable {Ξ Z U : Type*}

/-- The augmented deterministic control objective `f(z, γ) = f₀(z) + γ`. -/
noncomputable def controlObj (f₀ : Z → EReal) (p : Z × ℝ) : EReal :=
  f₀ p.1 + (p.2 : EReal)

/-- Definitional formula for `controlObj`. -/
theorem controlObj_def (f₀ : Z → EReal) (p : Z × ℝ) :
    controlObj f₀ p = f₀ p.1 + (p.2 : EReal) := by
  rfl

@[simp, grind =]
theorem controlObj_mk (f₀ : Z → EReal) (z : Z) (γ : ℝ) :
    controlObj f₀ (z, γ) = f₀ z + (γ : EReal) := by
  rfl

/-- The reduced random objective `𝒥(z, γ)(ξ) = g(s(ξ, z)) - γ`. -/
def reducedObj (g : U → ℝ) (s : Ξ → Z → U) (z : Z) (γ : ℝ) (ξ : Ξ) : ℝ :=
  g (s ξ z) - γ

/-- Definitional formula for `reducedObj`. -/
theorem reducedObj_def (g : U → ℝ) (s : Ξ → Z → U) (z : Z) (γ : ℝ) (ξ : Ξ) :
    reducedObj g s z γ ξ = g (s ξ z) - γ := by
  rfl

@[simp, grind =]
theorem reducedObj_apply {g : U → ℝ} {s : Ξ → Z → U} {z : Z} {γ : ℝ} {ξ : Ξ} :
    reducedObj g s z γ ξ = g (s ξ z) - γ := by
  rfl

/-- The support-shifted reduced objective `𝒥(z, γ; ψ)(ξ) = g(s(ψ(ξ), z)) - γ`. -/
def reducedObjShift (g : U → ℝ) (s : Ξ → Z → U) (z : Z) (γ : ℝ) (ψ : Ξ → Ξ) (ξ : Ξ) : ℝ :=
  g (s (ψ ξ) z) - γ

/-- Definitional formula for `reducedObjShift`. -/
theorem reducedObjShift_def (g : U → ℝ) (s : Ξ → Z → U) (z : Z) (γ : ℝ) (ψ : Ξ → Ξ) (ξ : Ξ) :
    reducedObjShift g s z γ ψ ξ = g (s (ψ ξ) z) - γ := by
  rfl

@[simp, grind =]
theorem reducedObjShift_apply {g : U → ℝ} {s : Ξ → Z → U} {z : Z} {γ : ℝ}
    {ψ : Ξ → Ξ} {ξ : Ξ} :
    reducedObjShift g s z γ ψ ξ = g (s (ψ ξ) z) - γ := by
  rfl

/-- Shifting by the identity map recovers `reducedObj`. -/
theorem reducedObjShift_id (g : U → ℝ) (s : Ξ → Z → U) (z : Z) (γ : ℝ) (ξ : Ξ) :
    reducedObjShift g s z γ id ξ = reducedObj g s z γ ξ := by
  rfl

/-- Positive part of the support-shifted reduced objective `𝒥_+(z, γ; ψ)(ξ)`. -/
def posPartReducedObj (g : U → ℝ) (s : Ξ → Z → U) (z : Z) (γ : ℝ) (ψ : Ξ → Ξ) (ξ : Ξ) : ℝ :=
  posPart (reducedObjShift g s z γ ψ ξ)

/-- Definitional formula for `posPartReducedObj`. -/
theorem posPartReducedObj_def (g : U → ℝ) (s : Ξ → Z → U) (z : Z) (γ : ℝ) (ψ : Ξ → Ξ) (ξ : Ξ) :
    posPartReducedObj g s z γ ψ ξ = posPart (reducedObjShift g s z γ ψ ξ) := by
  rfl

@[simp, grind =]
theorem posPartReducedObj_apply {g : U → ℝ} {s : Ξ → Z → U} {z : Z} {γ : ℝ}
    {ψ : Ξ → Ξ} {ξ : Ξ} :
    posPartReducedObj g s z γ ψ ξ = posPart (g (s (ψ ξ) z) - γ) := by
  rfl

/-- `δ`-smoothed positive part of the support-shifted reduced objective `𝒥_{+, δ}(z, γ; ψ)(ξ)`. -/
noncomputable def smoothReducedObj (ζ : ℝ → ℝ) (δ : ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (z : Z) (γ : ℝ) (ψ : Ξ → Ξ) (ξ : Ξ) : ℝ :=
  smoothPosPart ζ δ (reducedObjShift g s z γ ψ ξ)

/-- Definitional formula for `smoothReducedObj`. -/
theorem smoothReducedObj_def (ζ : ℝ → ℝ) (δ : ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (z : Z) (γ : ℝ) (ψ : Ξ → Ξ) (ξ : Ξ) :
    smoothReducedObj ζ δ g s z γ ψ ξ = smoothPosPart ζ δ (reducedObjShift g s z γ ψ ξ) := by
  rfl

@[simp, grind =]
theorem smoothReducedObj_apply {ζ : ℝ → ℝ} {δ : ℝ} {g : U → ℝ} {s : Ξ → Z → U}
    {z : Z} {γ : ℝ} {ψ : Ξ → Ξ} {ξ : Ξ} :
    smoothReducedObj ζ δ g s z γ ψ ξ = smoothPosPart ζ δ (g (s (ψ ξ) z) - γ) := by
  rfl

/-- The uncorrupted augmented CVaR objective functional
`φ(z, γ) = f₀(z) + γ + κ ∫ (g(s(ξ, z)) - γ)_+ dℙ(ξ)`, with the nonnegative expectation evaluated
in `ℝ≥0∞` and coerced to `EReal`. -/
noncomputable def uncorruptedObj [MeasurableSpace Ξ] (ℙ : Measure Ξ) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) : EReal :=
  controlObj f₀ p +
    (κ : EReal) *
      ((∫⁻ ξ, ENNReal.ofReal (posPart (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal)

/-- Definitional formula for `uncorruptedObj`. -/
theorem uncorruptedObj_def [MeasurableSpace Ξ] (ℙ : Measure Ξ) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) :
    uncorruptedObj ℙ κ f₀ g s p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (posPart (reducedObj g s p.1 p.2 ξ)) ∂ℙ : ℝ≥0∞) : EReal) := by
  rfl

/-- When `ξ ↦ (g(s(ξ, z)) - γ)_+` is `ℙ`-integrable, `uncorruptedObj` agrees with the Bochner
integral formulation. -/
theorem uncorruptedObj_eq_bochner [MeasurableSpace Ξ] {ℙ : Measure Ξ} {κ : ℝ}
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U} {p : Z × ℝ}
    (hInt : Integrable (fun ξ ↦ posPart (reducedObj g s p.1 p.2 ξ)) ℙ) :
    uncorruptedObj ℙ κ f₀ g s p =
      controlObj f₀ p +
        (κ : EReal) * ((∫ ξ, posPart (reducedObj g s p.1 p.2 ξ) ∂ℙ : ℝ) : EReal) := by
  rw [uncorruptedObj_def]
  have hnonneg : 0 ≤ ∫ ξ, posPart (reducedObj g s p.1 p.2 ξ) ∂ℙ :=
    integral_nonneg fun _ ↦ posPart_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ posPart_nonneg _),
    EReal.coe_ennreal_ofReal, max_eq_left hnonneg]

/-- The uncorrupted augmented CVaR objective functional for extended-real state objectives
`g : U → EReal`, defined by
`φ(z, γ) = f₀(z) + γ + κ ∫ (g(s(ξ, z)) - γ)_+ dℙ(ξ)` with the expectation evaluated in `ℝ≥0∞`
via `EReal.toENNReal` and coerced to `EReal`. -/
noncomputable def uncorruptedObjEReal [MeasurableSpace Ξ] (ℙ : Measure Ξ) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → EReal) (s : Ξ → Z → U) (p : Z × ℝ) : EReal :=
  controlObj f₀ p +
    (κ : EReal) *
      ((∫⁻ ξ, (erealPosPart (g (s ξ p.1) - (p.2 : EReal))).toENNReal ∂ℙ : ℝ≥0∞) : EReal)

/-- Definitional formula for `uncorruptedObjEReal`. -/
theorem uncorruptedObjEReal_def [MeasurableSpace Ξ] (ℙ : Measure Ξ) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → EReal) (s : Ξ → Z → U) (p : Z × ℝ) :
    uncorruptedObjEReal ℙ κ f₀ g s p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, (erealPosPart (g (s ξ p.1) - (p.2 : EReal))).toENNReal ∂ℙ : ℝ≥0∞) : EReal) := by
  rfl

/-- When `g` is real-valued, `uncorruptedObjEReal` agrees with `uncorruptedObj`. -/
@[grind =_]
theorem uncorruptedObjEReal_coe [MeasurableSpace Ξ] (ℙ : Measure Ξ) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) :
    uncorruptedObjEReal ℙ κ f₀ (fun u ↦ (g u : EReal)) s p = uncorruptedObj ℙ κ f₀ g s p := by
  rw [uncorruptedObjEReal_def, uncorruptedObj_def]
  congr 3
  refine lintegral_congr fun ξ ↦ ?_
  rw [← EReal.coe_sub, erealPosPart_coe, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe, reducedObj_apply]

end ReducedObjectives

/-! ### Change of measure and Radon–Nikodym density -/

section MeasureChange

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]

/-- Change-of-measure assumption: `μ` is a `σ`-finite reference measure on `Ξ` and `ℙ` is
absolutely continuous with respect to `μ`. -/
structure MeasureChangeAssump (ℙ μ : Measure Ξ) : Prop where
  /-- The reference measure `μ` is `σ`-finite. -/
  sigmaFinite : SigmaFinite μ
  /-- The probability measure `ℙ` is absolutely continuous with respect to `μ`. -/
  ac : ℙ ≪ μ

/-- The real-valued Radon–Nikodym density `ρ = (dℙ / dμ).toReal`. -/
noncomputable def rnDensity (ℙ μ : Measure Ξ) (ξ : Ξ) : ℝ :=
  (ℙ.rnDeriv μ ξ).toReal

/-- Definitional formula for `rnDensity`. -/
theorem rnDensity_def (ℙ μ : Measure Ξ) (ξ : Ξ) :
    rnDensity ℙ μ ξ = (ℙ.rnDeriv μ ξ).toReal := by
  rfl

/-- The Radon–Nikodym density `rnDensity ℙ μ` is everywhere nonnegative. -/
theorem rnDensity_nonneg (ℙ μ : Measure Ξ) (ξ : Ξ) : 0 ≤ rnDensity ℙ μ ξ :=
  ENNReal.toReal_nonneg

/-- The Radon–Nikodym density `rnDensity ℙ μ` is measurable. -/
theorem measurable_rnDensity (ℙ μ : Measure Ξ) : Measurable (rnDensity ℙ μ) :=
  (Measure.measurable_rnDeriv ℙ μ).ennreal_toReal

/-- For a probability measure `ℙ` satisfying `MeasureChangeAssump ℙ μ`, the Lebesgue integral of
`rnDensity ℙ μ` with respect to `μ` equals `1`. -/
theorem lintegral_rnDensity_eq_one {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ]
    (hμ : MeasureChangeAssump ℙ μ) :
    ∫⁻ ξ, ENNReal.ofReal (rnDensity ℙ μ ξ) ∂μ = 1 := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hcongr : (fun ξ ↦ ENNReal.ofReal (rnDensity ℙ μ ξ)) =ᵐ[μ] ℙ.rnDeriv μ := by
    filter_upwards [Measure.rnDeriv_lt_top ℙ μ] with ξ hξ
    exact ENNReal.ofReal_toReal hξ.ne
  rw [lintegral_congr_ae hcongr, Measure.lintegral_rnDeriv hμ.ac, measure_univ]

/-- Unconditional change-of-measure identity in `lintegral`: for any `σ`-finite `ℙ` with
`MeasureChangeAssump ℙ μ` and any real-valued `h : Ξ → ℝ`,
`∫⁻ ξ, ofReal (h ξ) ∂ℙ = ∫⁻ ξ, ofReal (h ξ * rnDensity ℙ μ ξ) ∂μ`. -/
theorem lintegral_ofReal_eq_lintegral_mul_rnDensity {ℙ μ : Measure Ξ} [SigmaFinite ℙ]
    (hμ : MeasureChangeAssump ℙ μ) (h : Ξ → ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (h ξ) ∂ℙ =
      ∫⁻ ξ, ENNReal.ofReal (h ξ * rnDensity ℙ μ ξ) ∂μ := by
  have : SigmaFinite μ := hμ.sigmaFinite
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ℙ μ hμ.ac]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable μ (Measure.measurable_rnDeriv ℙ μ)
    (Measure.rnDeriv_lt_top ℙ μ)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top ℙ μ] with ξ hξ
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_toReal hξ.ne, ← rnDensity_def,
    ← ENNReal.ofReal_mul (rnDensity_nonneg ℙ μ ξ), mul_comm]

/-- Change-of-measure representation of `uncorruptedObj` via `rnDensity ℙ μ`. -/
theorem uncorruptedObj_eq_rnIntegral {ℙ μ : Measure Ξ} [SigmaFinite ℙ]
    (hμ : MeasureChangeAssump ℙ μ) (κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : Z × ℝ) :
    uncorruptedObj ℙ κ f₀ g s p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (posPart (reducedObj g s p.1 p.2 ξ) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) := by
  rw [uncorruptedObj_def, lintegral_ofReal_eq_lintegral_mul_rnDensity hμ]

end MeasureChange

/-! ### Uncorrupted Rockafellian `Φ` -/

section UncorruptedRockafellian

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]

/-- The uncorrupted Rockafellian functional `Φ : (Z × ℝ) × (L^q(Ξ) × L^{q'}(Ξ; Ξ)) → EReal`,
agreeing with `φ` when the perturbation pair vanishes `μ`-a.e. and taking `⊤` otherwise. -/
noncomputable def uncorruptedRockafellian (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) : EReal := by
  classical
  exact if p.2 = (0, 0) then
    controlObj f₀ p.1 +
      (κ : EReal) *
        ((∫⁻ ξ, ENNReal.ofReal (posPart (reducedObj g s p.1.1 p.1.2 ξ) * rnDensity ℙ μ ξ) ∂μ :
          ℝ≥0∞) : EReal)
  else ⊤

/-- Definitional formula for `uncorruptedRockafellian`. -/
theorem uncorruptedRockafellian_def (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    uncorruptedRockafellian ℙ μ q q' κ f₀ g s p =
      by
        classical
        exact if p.2 = (0, 0) then
          controlObj f₀ p.1 +
            (κ : EReal) *
              ((∫⁻ ξ, ENNReal.ofReal
                  (posPart (reducedObj g s p.1.1 p.1.2 ξ) * rnDensity ℙ μ ξ) ∂μ :
                ℝ≥0∞) : EReal)
        else ⊤ := by
  rfl

@[simp, grind =]
theorem uncorruptedRockafellian_zero (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) :
    uncorruptedRockafellian ℙ μ q q' κ f₀ g s (p, (0, 0)) =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (posPart (g (s ξ p.1) - p.2) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) := by
  classical simp [uncorruptedRockafellian]

@[simp, grind =]
theorem uncorruptedRockafellian_of_ne (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ)
    {w : Lp ℝ q μ × Lp Ξ q' μ} (hw : w ≠ (0, 0)) :
    uncorruptedRockafellian ℙ μ q q' κ f₀ g s (p, w) = ⊤ := by
  classical simp [uncorruptedRockafellian, hw]

/-- Under `MeasureChangeAssump ℙ μ` and `[IsProbabilityMeasure ℙ]`, `uncorruptedRockafellian` is a
Rockafellian for `uncorruptedObj ℙ κ f₀ g s` anchored at `(0, 0)`. -/
theorem isRockafellian_uncorruptedRockafellian {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ]
    (hμ : MeasureChangeAssump ℙ μ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) :
    IsRockafellian (uncorruptedObj ℙ κ f₀ g s)
      (uncorruptedRockafellian ℙ μ q q' κ f₀ g s) (0, 0) := by
  rw [isRockafellian_iff]
  intro p
  rw [uncorruptedRockafellian_zero, uncorruptedObj_eq_rnIntegral hμ]
  rfl

/-- The uncorrupted Rockafellian functional `Φ : (Z × ℝ) × (L^q(Ξ) × L^{q'}(Ξ; Ξ)) → EReal` for
extended-real state objectives `g : U → EReal`, agreeing with `uncorruptedObjEReal` when the
perturbation pair vanishes `μ`-a.e. and taking `⊤` otherwise. -/
noncomputable def uncorruptedRockafellianEReal (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → EReal) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) : EReal := by
  classical
  exact if p.2 = (0, 0) then
    controlObj f₀ p.1 +
      (κ : EReal) *
        ((∫⁻ ξ, (erealPosPart (g (s ξ p.1.1) - (p.1.2 : EReal))).toENNReal *
            ENNReal.ofReal (rnDensity ℙ μ ξ) ∂μ : ℝ≥0∞) : EReal)
  else ⊤

/-- Definitional formula for `uncorruptedRockafellianEReal`. -/
theorem uncorruptedRockafellianEReal_def (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → EReal) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    uncorruptedRockafellianEReal ℙ μ q q' κ f₀ g s p =
      by
        classical
        exact if p.2 = (0, 0) then
          controlObj f₀ p.1 +
            (κ : EReal) *
              ((∫⁻ ξ, (erealPosPart (g (s ξ p.1.1) - (p.1.2 : EReal))).toENNReal *
                  ENNReal.ofReal (rnDensity ℙ μ ξ) ∂μ : ℝ≥0∞) : EReal)
        else ⊤ := by
  rfl

@[simp, grind =]
theorem uncorruptedRockafellianEReal_zero (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → EReal) (s : Ξ → Z → U) (p : Z × ℝ) :
    uncorruptedRockafellianEReal ℙ μ q q' κ f₀ g s (p, (0, 0)) =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, (erealPosPart (g (s ξ p.1) - (p.2 : EReal))).toENNReal *
              ENNReal.ofReal (rnDensity ℙ μ ξ) ∂μ : ℝ≥0∞) : EReal) := by
  classical simp [uncorruptedRockafellianEReal]

@[simp, grind =]
theorem uncorruptedRockafellianEReal_of_ne (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → EReal) (s : Ξ → Z → U) (p : Z × ℝ)
    {w : Lp ℝ q μ × Lp Ξ q' μ} (hw : w ≠ (0, 0)) :
    uncorruptedRockafellianEReal ℙ μ q q' κ f₀ g s (p, w) = ⊤ := by
  classical simp [uncorruptedRockafellianEReal, hw]

/-- Under `MeasureChangeAssump ℙ μ` and `[IsProbabilityMeasure ℙ]`, `uncorruptedRockafellianEReal`
is a Rockafellian for `uncorruptedObjEReal ℙ κ f₀ g s` anchored at `(0, 0)`. -/
theorem isRockafellian_uncorruptedRockafellianEReal {ℙ μ : Measure Ξ} [IsProbabilityMeasure ℙ]
    (hμ : MeasureChangeAssump ℙ μ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → EReal) (s : Ξ → Z → U) :
    IsRockafellian (uncorruptedObjEReal ℙ κ f₀ g s)
      (uncorruptedRockafellianEReal ℙ μ q q' κ f₀ g s) (0, 0) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  rw [isRockafellian_iff]
  intro p
  rw [uncorruptedRockafellianEReal_zero, uncorruptedObjEReal_def]
  congr 3
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq ℙ μ hμ.ac]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable μ (Measure.measurable_rnDeriv ℙ μ)
    (Measure.rnDeriv_lt_top ℙ μ)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top ℙ μ] with ξ hξ
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_toReal hξ.ne, ← rnDensity_def, mul_comm]

/-- When `g` is real-valued, `uncorruptedRockafellianEReal` agrees with
`uncorruptedRockafellian`. -/
@[grind =_]
theorem uncorruptedRockafellianEReal_coe (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    uncorruptedRockafellianEReal ℙ μ q q' κ f₀ (fun u ↦ (g u : EReal)) s p =
      uncorruptedRockafellian ℙ μ q q' κ f₀ g s p := by
  rcases p with ⟨p1, w⟩
  by_cases hw : w = (0, 0)
  · subst hw
    rw [uncorruptedRockafellianEReal_zero, uncorruptedRockafellian_zero]
    congr 3
    refine lintegral_congr fun ξ ↦ ?_
    rw [← EReal.coe_sub, erealPosPart_coe, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
      EReal.toReal_coe, ENNReal.ofReal_mul (posPart_nonneg _)]
  · rw [uncorruptedRockafellianEReal_of_ne _ _ _ _ _ _ _ _ _ hw,
      uncorruptedRockafellian_of_ne _ _ _ _ _ _ _ _ _ hw]

end UncorruptedRockafellian

/-! ### `δ`-smoothed uncorrupted objective and Rockafellian -/

section SmoothedObjectives

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]

/-- The `δ`-smoothed uncorrupted objective functional
`φ^δ(z, γ) = f₀(z) + γ + κ ∫ (g(s(ξ, z)) - γ)_{+, δ} ρ(ξ) dμ(ξ)`. -/
noncomputable def smoothedObj (ℙ μ : Measure Ξ) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) : EReal :=
  controlObj f₀ p +
    (κ : EReal) *
      ((∫⁻ ξ, ENNReal.ofReal
          (smoothPosPart ζ δ (reducedObj g s p.1 p.2 ξ) * rnDensity ℙ μ ξ) ∂μ :
        ℝ≥0∞) : EReal)

/-- Definitional formula for `smoothedObj`. -/
theorem smoothedObj_def (ℙ μ : Measure Ξ) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) :
    smoothedObj ℙ μ ζ δ κ f₀ g s p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal
              (smoothPosPart ζ δ (reducedObj g s p.1 p.2 ξ) * rnDensity ℙ μ ξ) ∂μ :
            ℝ≥0∞) : EReal) := by
  rfl

/-- Under `MeasureChangeAssump ℙ μ`, the `μ`-integral in `smoothedObj` coincides with the
expectation with respect to `ℙ`. -/
theorem smoothedObj_eq_probIntegral {ℙ μ : Measure Ξ} [SigmaFinite ℙ]
    (hμ : MeasureChangeAssump ℙ μ) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) :
    smoothedObj ℙ μ ζ δ κ f₀ g s p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (reducedObj g s p.1 p.2 ξ)) ∂ℙ :
            ℝ≥0∞) : EReal) := by
  rw [smoothedObj_def, ← lintegral_ofReal_eq_lintegral_mul_rnDensity hμ]

/-- Pointwise function equality form of `smoothedObj_eq_probIntegral`. -/
theorem smoothedObj_eq_probIntegral_fun {ℙ μ : Measure Ξ} [SigmaFinite ℙ]
    (hμ : MeasureChangeAssump ℙ μ) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) :
    smoothedObj ℙ μ ζ δ κ f₀ g s =
      fun p : Z × ℝ ↦ controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (reducedObj g s p.1 p.2 ξ)) ∂ℙ :
            ℝ≥0∞) : EReal) :=
  funext fun p ↦ smoothedObj_eq_probIntegral hμ ζ δ κ f₀ g s p

/-- When `ξ ↦ (g(s(ξ, z)) - γ)_{+, δ} ρ(ξ)` is `μ`-integrable, `smoothedObj` agrees with the
Bochner integral formulation. -/
theorem smoothedObj_eq_bochner {ℙ μ : Measure Ξ} {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) {κ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U} {p : Z × ℝ}
    (hInt : Integrable
      (fun ξ ↦ smoothPosPart ζ δ (reducedObj g s p.1 p.2 ξ) * rnDensity ℙ μ ξ) μ) :
    smoothedObj ℙ μ ζ δ κ f₀ g s p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫ ξ, smoothPosPart ζ δ (reducedObj g s p.1 p.2 ξ) * rnDensity ℙ μ ξ ∂μ : ℝ) :
            EReal) := by
  rw [smoothedObj_def]
  have hnn : ∀ ξ, 0 ≤ smoothPosPart ζ δ (reducedObj g s p.1 p.2 ξ) * rnDensity ℙ μ ξ :=
    fun ξ ↦ mul_nonneg (smoothPosPart_nonneg hζ hδ _) (rnDensity_nonneg ℙ μ ξ)
  have hnonneg :
      0 ≤ ∫ ξ, smoothPosPart ζ δ (reducedObj g s p.1 p.2 ξ) * rnDensity ℙ μ ξ ∂μ :=
    integral_nonneg hnn
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hnn),
    EReal.coe_ennreal_ofReal, max_eq_left hnonneg]

variable [NormedAddCommGroup Ξ]

/-- The `δ`-smoothed uncorrupted Rockafellian functional `Φ^δ`, agreeing with `φ^δ` at `(0, 0)`
and taking `⊤` otherwise. -/
noncomputable def smoothedRockafellian (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) : EReal := by
  classical
  exact if p.2 = (0, 0) then smoothedObj ℙ μ ζ δ κ f₀ g s p.1 else ⊤

/-- Definitional formula for `smoothedRockafellian`. -/
theorem smoothedRockafellian_def (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)) :
    smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s p =
      by
        classical
        exact if p.2 = (0, 0) then smoothedObj ℙ μ ζ δ κ f₀ g s p.1 else ⊤ := by
  rfl

@[simp, grind =]
theorem smoothedRockafellian_zero (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) :
    smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s (p, (0, 0)) =
      smoothedObj ℙ μ ζ δ κ f₀ g s p := by
  classical simp [smoothedRockafellian]

@[simp, grind =]
theorem smoothedRockafellian_of_ne (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ)
    {w : Lp ℝ q μ × Lp Ξ q' μ} (hw : w ≠ (0, 0)) :
    smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s (p, w) = ⊤ := by
  classical simp [smoothedRockafellian, hw]

/-- `smoothedRockafellian` is a Rockafellian for `smoothedObj` anchored at `(0, 0)`. -/
theorem isRockafellian_smoothedRockafellian (ℙ μ : Measure Ξ) (q q' : ℝ≥0∞) (ζ : ℝ → ℝ)
    (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) :
    IsRockafellian (smoothedObj ℙ μ ζ δ κ f₀ g s)
      (smoothedRockafellian ℙ μ q q' ζ δ κ f₀ g s) (0, 0) := by
  rw [isRockafellian_iff]
  intro p
  exact smoothedRockafellian_zero ℙ μ q q' ζ δ κ f₀ g s p

end SmoothedObjectives

end Papers.arxiv_2604_00226
