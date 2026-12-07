module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Jimenez, Svitlana Mayboroda, Pavlos
   Protopapas, Leonid Sarieddine, David N. Spergel, Pedro Tarancón-Álvarez, "Physics-Informed
   Neural Embeddings of PDE Solution Families", arXiv:2607.06348 (v1),
   https://arxiv.org/abs/2607.06348v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_06348.HardyBound

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.Compact

/-!
# Viscous Burgers PDE Residual and Counterexample to Singular-Time `H¹_x` Stability

This module defines the genuine viscous Burgers PDE differential residual and squared `L²(D)`
residual energy from Section 3.3 and Appendix D of Raul Jimenez, Svitlana Mayboroda, Pavlos
Protopapas, Leonid Sarieddine, David N. Spergel, and Pedro Tarancón-Álvarez, *Physics-Informed
Neural Embeddings of PDE Solution Families*, `arXiv:2607.06348v1`, and proves a formal
counterexample refuting the mode-independent singular-time `H¹_x` stability inequality on
`D = Ω × (0, T)` down to `t = 0` (`paper_NCA.tex`, lines 1257–1270), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06348.cylinderMeasure`, `Papers.arxiv_2607_06348.timeDeriv`,
  `Papers.arxiv_2607_06348.spatialDeriv`, `Papers.arxiv_2607_06348.spatialSecondDeriv`,
  `Papers.arxiv_2607_06348.mixedTimeSpatialDeriv`: space-time cylinder measure and partial
  differential operators.
* `Papers.arxiv_2607_06348.burgersResidual`,
  `Papers.arxiv_2607_06348.burgersResidualEnergy`,
  `Papers.arxiv_2607_06348.parabolicH1Const`: viscous Burgers PDE residual, `L²` residual energy,
  and explicit parabolic `H¹_x` stability constant.
* `Papers.arxiv_2607_06348.continuumL2Norm_sub_le`: vector-valued `L²(μ)` triangle inequality.
* `Papers.arxiv_2607_06348.singularModeCounterexample`,
  `Papers.arxiv_2607_06348.singularModeCounterexample_quotient_dx_ge`,
  `Papers.arxiv_2607_06348.singularModeCounterexample_residual_le`,
  `Papers.arxiv_2607_06348.not_singular_time_h1_stability_bound`: formal counterexample refuting
  the singular-time `H¹_x` claim down to `t = 0`.

## Source correspondence

* `paper_NCA.tex` (`arXiv:2607.06348v1`):
  * Section 3.3, lines 319–323, and Appendix D, lines 1150–1164:
    `burgersResidual`, `burgersResidualEnergy`.
  * Appendix D, lines 1255–1270: `singularModeCounterexample`,
    `singularModeCounterexample_quotient_dx_ge`, `singularModeCounterexample_residual_le`,
    `not_singular_time_h1_stability_bound`.

## Formalization Notes

* Appendix D (`paper_NCA.tex`, lines 1257–1270): on the full cylinder `D = Ω × (0, T)` down to
  `t = 0`, `‖∂_x(z / (1 - exp(-t)))‖_{L²(D)} ≤ K_{H¹} (√ε + √ε̂)` fails to hold with a
  mode-independent constant `K_{H¹}` (`not_singular_time_h1_stability_bound`), because
  `ψ_{k,c}(x, t) = c sin(k x) t exp(-k² t)` vs `ψ̂ = 0` satisfies `(∂_t - ∂_{xx}) ψ_{k,c} =
  c sin(k x) exp(-k² t)` so `√ε = O(c / k)` while `‖∂_x(ψ_{k,c} / (1 - exp(-t)))‖_{L²(D)} ≥
  √(π / 8) c`. The repaired parabolic stability and space-time Hardy theorems are proved in
  `Papers.arxiv_2607_06348.BurgersStability`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_06348

open MeasureTheory Set Filter
open scoped Topology ContDiff

/-! ### 1. Space-time cylinder measure, viscous Burgers PDE residual, and `L²` norms -/

/-- Product Lebesgue measure on the space-time cylinder `(xMin, xMax) × (tMin, tMax)`. -/
@[expose] noncomputable def cylinderMeasure (xMin xMax tMin tMax : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo xMin xMax)).prod (volume.restrict (Ioo tMin tMax))

theorem cylinderMeasure_def (xMin xMax tMin tMax : ℝ) :
    cylinderMeasure xMin xMax tMin tMax =
      (volume.restrict (Ioo xMin xMax)).prod (volume.restrict (Ioo tMin tMax)) :=
  rfl

/-- Time partial derivative `∂_t ψ(x, t)_i` of an `n`-head space-time field `ψ`. -/
@[expose] noncomputable def timeDeriv {n : ℕ} (ψ : ℝ × ℝ → Fin n → ℝ)
    (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  deriv (fun s ↦ ψ (ξ.1, s) i) ξ.2

@[simp]
theorem timeDeriv_apply {n : ℕ} (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) :
    timeDeriv ψ ξ i = deriv (fun s ↦ ψ (ξ.1, s) i) ξ.2 :=
  rfl

/-- Spatial partial derivative `∂_x ψ(x, t)_i` of an `n`-head space-time field `ψ`. -/
@[expose] noncomputable def spatialDeriv {n : ℕ} (ψ : ℝ × ℝ → Fin n → ℝ)
    (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  deriv (fun y ↦ ψ (y, ξ.2) i) ξ.1

@[simp]
theorem spatialDeriv_apply {n : ℕ} (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) :
    spatialDeriv ψ ξ i = deriv (fun y ↦ ψ (y, ξ.2) i) ξ.1 :=
  rfl

/-- Second spatial partial derivative `∂_{xx} ψ(x, t)_i` of an `n`-head space-time field `ψ`. -/
@[expose] noncomputable def spatialSecondDeriv {n : ℕ} (ψ : ℝ × ℝ → Fin n → ℝ)
    (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  deriv (fun y ↦ deriv (fun w ↦ ψ (w, ξ.2) i) y) ξ.1

@[simp]
theorem spatialSecondDeriv_apply {n : ℕ} (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) :
    spatialSecondDeriv ψ ξ i = deriv (fun y ↦ deriv (fun w ↦ ψ (w, ξ.2) i) y) ξ.1 :=
  rfl

/-- Mixed space-time partial derivative `∂_t ∂_x ψ(x, t)_i` of an `n`-head space-time field `ψ`. -/
@[expose] noncomputable def mixedTimeSpatialDeriv {n : ℕ} (ψ : ℝ × ℝ → Fin n → ℝ)
    (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  deriv (fun s ↦ spatialDeriv ψ (ξ.1, s) i) ξ.2

@[simp]
theorem mixedTimeSpatialDeriv_apply {n : ℕ} (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) :
    mixedTimeSpatialDeriv ψ ξ i = deriv (fun s ↦ spatialDeriv ψ (ξ.1, s) i) ξ.2 :=
  rfl

/-- Pointwise viscous Burgers PDE residual
`R(ψ)(x, t)_i = ∂_t ψ_i(x, t) + ψ_i(x, t) ∂_x ψ_i(x, t) - ν ∂_{xx} ψ_i(x, t)`
(`paper_NCA.tex`, Appendix D, lines 1154–1158). -/
@[expose] noncomputable def burgersResidual {n : ℕ} (ν : ℝ)
    (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  timeDeriv ψ ξ i + ψ ξ i * spatialDeriv ψ ξ i - ν * spatialSecondDeriv ψ ξ i

@[simp]
theorem burgersResidual_apply {n : ℕ} (ν : ℝ) (ψ : ℝ × ℝ → Fin n → ℝ)
    (ξ : ℝ × ℝ) (i : Fin n) :
    burgersResidual ν ψ ξ i =
      timeDeriv ψ ξ i + ψ ξ i * spatialDeriv ψ ξ i - ν * spatialSecondDeriv ψ ξ i :=
  rfl

/-- Squared `L²` viscous Burgers residual energy `ε = ‖R(ψ)‖_{L²(D)}²` on
`D = (xMin, xMax) × (tMin, tMax)` (`paper_NCA.tex`, Section 3.3, lines 320–322;
Appendix D, lines 1160–1164). -/
@[expose] noncomputable def burgersResidualEnergy {n : ℕ} (ν xMin xMax tMin tMax : ℝ)
    (ψ : ℝ × ℝ → Fin n → ℝ) : ℝ :=
  (continuumL2Norm (cylinderMeasure xMin xMax tMin tMax) (burgersResidual ν ψ)) ^ 2

theorem burgersResidualEnergy_def {n : ℕ} (ν xMin xMax tMin tMax : ℝ)
    (ψ : ℝ × ℝ → Fin n → ℝ) :
    burgersResidualEnergy ν xMin xMax tMin tMax ψ =
      (continuumL2Norm (cylinderMeasure xMin xMax tMin tMax) (burgersResidual ν ψ)) ^ 2 :=
  rfl

/-- Taking the square root of `burgersResidualEnergy` recovers the `L²` norm of `R(ψ)`. -/
@[simp]
theorem sqrt_burgersResidualEnergy {n : ℕ} (ν xMin xMax tMin tMax : ℝ)
    (ψ : ℝ × ℝ → Fin n → ℝ) :
    Real.sqrt (burgersResidualEnergy ν xMin xMax tMin tMax ψ) =
      continuumL2Norm (cylinderMeasure xMin xMax tMin tMax) (burgersResidual ν ψ) :=
  Real.sqrt_sq (continuumL2Norm_nonneg _ _)

/-- Explicit parabolic `H¹_x` stability constant
`K_{H¹} = exp(((M_ψ² / ν + 2 M_{ψ̂_x} + 1) T) / 2) / √ν` for viscous Burgers perturbations on
`(xMin, xMax) × (0, T)`. -/
@[expose] noncomputable def parabolicH1Const (ν T M_ψ M_ψhat_x : ℝ) : ℝ :=
  Real.exp (((M_ψ ^ 2 / ν + 2 * M_ψhat_x + 1) * T) / 2) / Real.sqrt ν

theorem parabolicH1Const_def (ν T M_ψ M_ψhat_x : ℝ) :
    parabolicH1Const ν T M_ψ M_ψhat_x =
      Real.exp (((M_ψ ^ 2 / ν + 2 * M_ψhat_x + 1) * T) / 2) / Real.sqrt ν :=
  rfl

/-- `parabolicH1Const` is strictly positive whenever viscosity `ν > 0`. -/
theorem parabolicH1Const_pos {ν T M_ψ M_ψhat_x : ℝ} (hν : 0 < ν) :
    0 < parabolicH1Const ν T M_ψ M_ψhat_x :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hν)

/-- The viscous Burgers residual of the identically zero field vanishes everywhere. -/
@[simp]
theorem burgersResidual_zero {n : ℕ} (ν : ℝ) :
    burgersResidual ν (fun (_ : ℝ × ℝ) (_ : Fin n) ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
  ext ξ i
  simp [burgersResidual_apply, timeDeriv_apply, spatialDeriv_apply, spatialSecondDeriv_apply]

/-- The residual energy of the identically zero field is zero. -/
@[simp]
theorem burgersResidualEnergy_zero {n : ℕ} (ν xMin xMax tMin tMax : ℝ) :
    burgersResidualEnergy ν xMin xMax tMin tMax (fun (_ : ℝ × ℝ) (_ : Fin n) ↦ (0 : ℝ)) = 0 := by
  simp [burgersResidualEnergy_def, continuumL2Norm_def]

private lemma integral_mul_le_sqrt_mul_sqrt_bc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ}
    (hf2 : Integrable (fun ξ ↦ (f ξ) ^ 2) μ) (hg2 : Integrable (fun ξ ↦ (g ξ) ^ 2) μ)
    (hfg : Integrable (fun ξ ↦ f ξ * g ξ) μ) :
    ∫ ξ, f ξ * g ξ ∂μ ≤
      Real.sqrt (∫ ξ, (f ξ) ^ 2 ∂μ) * Real.sqrt (∫ ξ, (g ξ) ^ 2 ∂μ) := by
  set A2 : ℝ := ∫ ξ, (f ξ) ^ 2 ∂μ
  set B2 : ℝ := ∫ ξ, (g ξ) ^ 2 ∂μ
  have hA2_nn : 0 ≤ A2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hB2_nn : 0 ≤ B2 := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA2_nn with hA0 | hApos
  · have hae_f2 : (fun ξ ↦ (f ξ) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp hA0.symm
    have hae_fg : (fun ξ ↦ f ξ * g ξ) =ᵐ[μ] 0 := by
      filter_upwards [hae_f2] with ξ hξ
      simp [sq_eq_zero_iff.mp hξ]
    rw [integral_congr_ae hae_fg]
    simp [← hA0]
  · rcases eq_or_lt_of_le hB2_nn with hB0 | hBpos
    · have hae_g2 : (fun ξ ↦ (g ξ) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg2).mp hB0.symm
      have hae_fg : (fun ξ ↦ f ξ * g ξ) =ᵐ[μ] 0 := by
        filter_upwards [hae_g2] with ξ hξ
        simp [sq_eq_zero_iff.mp hξ]
      rw [integral_congr_ae hae_fg]
      simp [← hB0]
    · set a : ℝ := Real.sqrt A2
      set b : ℝ := Real.sqrt B2
      have ha : 0 < a := Real.sqrt_pos.mpr hApos
      have hb : 0 < b := Real.sqrt_pos.mpr hBpos
      have ha2 : a ^ 2 = A2 := Real.sq_sqrt hA2_nn
      have hb2 : b ^ 2 = B2 := Real.sq_sqrt hB2_nn
      have hpt : ∀ ξ, (2 / (a * b)) * (f ξ * g ξ) ≤
          (1 / a ^ 2) * (f ξ) ^ 2 + (1 / b ^ 2) * (g ξ) ^ 2 := by
        intro ξ
        have hsq : 0 ≤ (f ξ / a - g ξ / b) ^ 2 := sq_nonneg _
        have hexp : (f ξ / a - g ξ / b) ^ 2 =
            (1 / a ^ 2) * (f ξ) ^ 2 + (1 / b ^ 2) * (g ξ) ^ 2 -
              (2 / (a * b)) * (f ξ * g ξ) := by
          field_simp [ha.ne', hb.ne']
          ring
        linarith
      have hint :
          ∫ ξ, (2 / (a * b)) * (f ξ * g ξ) ∂μ ≤
            ∫ ξ, ((1 / a ^ 2) * (f ξ) ^ 2 + (1 / b ^ 2) * (g ξ) ^ 2) ∂μ :=
        integral_mono (hfg.const_mul _) ((hf2.const_mul _).add (hg2.const_mul _)) hpt
      rw [integral_const_mul, integral_add (hf2.const_mul _) (hg2.const_mul _),
        integral_const_mul, integral_const_mul] at hint
      change (2 / (a * b)) * ∫ ξ, f ξ * g ξ ∂μ ≤ (1 / a ^ 2) * A2 + (1 / b ^ 2) * B2 at hint
      have hrhs : (1 / a ^ 2) * A2 + (1 / b ^ 2) * B2 = 2 := by
        rw [← ha2, ← hb2]
        field_simp [ha.ne', hb.ne']
        ring
      rw [hrhs] at hint
      have hab : 0 < a * b := mul_pos ha hb
      have hmul := mul_le_mul_of_nonneg_left hint hab.le
      have hlhs : a * b * ((2 / (a * b)) * ∫ ξ, f ξ * g ξ ∂μ) = 2 * ∫ ξ, f ξ * g ξ ∂μ := by
        field_simp [hab.ne']
      linarith

/-- Triangle inequality for the vector-valued `L²(μ)` norm on `Fin n → ℝ`. -/
theorem continuumL2Norm_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {n : ℕ}
    (f g : α → Fin n → ℝ)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_int : Integrable (fun ξ ↦ ∑ i : Fin n, (f ξ i) ^ 2) μ)
    (hg_int : Integrable (fun ξ ↦ ∑ i : Fin n, (g ξ i) ^ 2) μ) :
    continuumL2Norm μ (fun ξ i ↦ f ξ i - g ξ i) ≤
      continuumL2Norm μ f + continuumL2Norm μ g := by
  let nf : α → ℝ := fun ξ ↦ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (f ξ)‖
  let ng : α → ℝ := fun ξ ↦ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (g ξ)‖
  have hnf_sq : (fun ξ ↦ (nf ξ) ^ 2) = fun ξ ↦ ∑ i : Fin n, (f ξ i) ^ 2 := by
    ext ξ
    simp only [nf, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hng_sq : (fun ξ ↦ (ng ξ) ^ 2) = fun ξ ↦ ∑ i : Fin n, (g ξ i) ^ 2 := by
    ext ξ
    simp only [ng, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hnf_meas : AEStronglyMeasurable nf μ :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable hf_meas).norm
  have hng_meas : AEStronglyMeasurable ng μ :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable hg_meas).norm
  have hnfg_int : Integrable (fun ξ ↦ nf ξ * ng ξ) μ := by
    refine (hf_int.add hg_int).mono (hnf_meas.mul hng_meas) (Eventually.of_forall fun ξ ↦ ?_)
    have h1 : (nf ξ) ^ 2 = ∑ i : Fin n, (f ξ i) ^ 2 := congrFun hnf_sq ξ
    have h2 : (ng ξ) ^ 2 = ∑ i : Fin n, (g ξ i) ^ 2 := congrFun hng_sq ξ
    rw [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    nlinarith [sq_nonneg (nf ξ - ng ξ)]
  have hdiff_meas : AEStronglyMeasurable (fun ξ ↦ ∑ i : Fin n, (f ξ i - g ξ i) ^ 2) μ := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact (((continuous_apply i).comp_aestronglyMeasurable hf_meas).sub
      ((continuous_apply i).comp_aestronglyMeasurable hg_meas)).pow 2
  have hpt : ∀ ξ, ∑ i : Fin n, (f ξ i - g ξ i) ^ 2 ≤
      (nf ξ) ^ 2 + 2 * (nf ξ * ng ξ) + (ng ξ) ^ 2 := by
    intro ξ
    let ef : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (f ξ)
    let eg : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (g ξ)
    have hsub_sq : ‖ef - eg‖ ^ 2 = ∑ i : Fin n, (f ξ i - g ξ i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ef, eg, Real.norm_eq_abs, sq_abs]
    have htri : ‖ef - eg‖ ≤ nf ξ + ng ξ := norm_sub_le ef eg
    have hsq : ‖ef - eg‖ ^ 2 ≤ (nf ξ + ng ξ) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (add_nonneg (norm_nonneg ef) (norm_nonneg eg))]
        exact htri)
    linarith [hsub_sq, hsq]
  have hrhs_int : Integrable (fun ξ ↦ (nf ξ) ^ 2 + 2 * (nf ξ * ng ξ) + (ng ξ) ^ 2) μ :=
    ((hnf_sq ▸ hf_int).add (hnfg_int.const_mul 2)).add (hng_sq ▸ hg_int)
  have hdiff_int : Integrable (fun ξ ↦ ∑ i : Fin n, (f ξ i - g ξ i) ^ 2) μ := by
    refine hrhs_int.mono hdiff_meas (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    exact hpt ξ
  have hint_le : ∫ ξ, (∑ i : Fin n, (f ξ i - g ξ i) ^ 2) ∂μ ≤
      (continuumL2Norm μ f + continuumL2Norm μ g) ^ 2 := by
    have hmono := integral_mono hdiff_int hrhs_int hpt
    rw [integral_add ((hnf_sq ▸ hf_int).add (hnfg_int.const_mul 2)) (hng_sq ▸ hg_int),
      integral_add (hnf_sq ▸ hf_int) (hnfg_int.const_mul 2), integral_const_mul] at hmono
    have hcs := integral_mul_le_sqrt_mul_sqrt_bc μ (hnf_sq ▸ hf_int) (hng_sq ▸ hg_int) hnfg_int
    rw [hnf_sq] at hmono hcs
    rw [hng_sq] at hmono hcs
    have h1_nn : 0 ≤ ∫ ξ, ∑ i : Fin n, (f ξ i) ^ 2 ∂μ :=
      integral_nonneg fun ξ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (f ξ i)
    have h2_nn : 0 ≤ ∫ ξ, ∑ i : Fin n, (g ξ i) ^ 2 ∂μ :=
      integral_nonneg fun ξ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (g ξ i)
    have hsq_sum : (continuumL2Norm μ f + continuumL2Norm μ g) ^ 2 =
        (∫ ξ, ∑ i : Fin n, (f ξ i) ^ 2 ∂μ) +
          2 * (Real.sqrt (∫ ξ, ∑ i : Fin n, (f ξ i) ^ 2 ∂μ) *
            Real.sqrt (∫ ξ, ∑ i : Fin n, (g ξ i) ^ 2 ∂μ)) +
          (∫ ξ, ∑ i : Fin n, (g ξ i) ^ 2 ∂μ) := by
      rw [continuumL2Norm_def, continuumL2Norm_def]
      nlinarith [Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
    linarith
  rw [continuumL2Norm_def]
  calc Real.sqrt (∫ ξ, ∑ i : Fin n, (f ξ i - g ξ i) ^ 2 ∂μ)
      ≤ Real.sqrt ((continuumL2Norm μ f + continuumL2Norm μ g) ^ 2) :=
        Real.sqrt_le_sqrt hint_le
    _ = continuumL2Norm μ f + continuumL2Norm μ g :=
        Real.sqrt_sq (add_nonneg (continuumL2Norm_nonneg _ _) (continuumL2Norm_nonneg _ _))

/-! ### 2. Smoothness consequences of `ContDiff ℝ 2` on `ℝ × ℝ` -/

/-- For a `C²` field `ψ` on `ℝ × ℝ`, `timeDeriv ψ` is `C¹` in each coordinate. -/
theorem contDiff_one_timeDeriv {n : ℕ} {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (i : Fin n) :
    ContDiff ℝ 1 (fun ξ ↦ timeDeriv ψ ξ i) := by
  have hi := hψ i
  dsimp only [timeDeriv]
  unfold deriv
  fun_prop

/-- For a `C²` field `ψ` on `ℝ × ℝ`, `spatialDeriv ψ` is `C¹` in each coordinate. -/
theorem contDiff_one_spatialDeriv {n : ℕ} {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (i : Fin n) :
    ContDiff ℝ 1 (fun ξ ↦ spatialDeriv ψ ξ i) := by
  have hi := hψ i
  dsimp only [spatialDeriv]
  unfold deriv
  fun_prop

/-- For a `C²` field `ψ` on `ℝ × ℝ`, `spatialSecondDeriv ψ` is continuous in each coordinate. -/
theorem continuous_spatialSecondDeriv {n : ℕ} {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (i : Fin n) :
    Continuous (fun ξ ↦ spatialSecondDeriv ψ ξ i) := by
  have h1 := contDiff_one_spatialDeriv hψ i
  change Continuous (fun ξ : ℝ × ℝ ↦ deriv (fun y ↦ spatialDeriv ψ (y, ξ.2) i) ξ.1)
  unfold deriv
  fun_prop

/-- For a `C²` field `ψ` on `ℝ × ℝ`, `mixedTimeSpatialDeriv ψ` is continuous in each coordinate. -/
theorem continuous_mixedTimeSpatialDeriv {n : ℕ} {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (i : Fin n) :
    Continuous (fun ξ ↦ mixedTimeSpatialDeriv ψ ξ i) := by
  have h1 := contDiff_one_spatialDeriv hψ i
  dsimp only [mixedTimeSpatialDeriv]
  unfold deriv
  fun_prop

/-- For a `C²` field `ψ` on `ℝ × ℝ`, `burgersResidual ν ψ` is continuous in each coordinate. -/
theorem continuous_burgersResidual {n : ℕ} (ν : ℝ) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (i : Fin n) :
    Continuous (fun ξ ↦ burgersResidual ν ψ ξ i) := by
  have h0 : Continuous (fun ξ ↦ ψ ξ i) := (hψ i).continuous
  have ht : Continuous (fun ξ ↦ timeDeriv ψ ξ i) := (contDiff_one_timeDeriv hψ i).continuous
  have hx : Continuous (fun ξ ↦ spatialDeriv ψ ξ i) := (contDiff_one_spatialDeriv hψ i).continuous
  have hxx : Continuous (fun ξ ↦ spatialSecondDeriv ψ ξ i) := continuous_spatialSecondDeriv hψ i
  exact (ht.add (h0.mul hx)).sub (continuous_const.mul hxx)

/-- `cylinderMeasure` agrees with Lebesgue `volume` restricted to the open rectangle
`(xMin, xMax) × (tMin, tMax)`. -/
theorem cylinderMeasure_eq_restrict (xMin xMax tMin tMax : ℝ) :
    cylinderMeasure xMin xMax tMin tMax =
      volume.restrict (Ioo xMin xMax ×ˢ Ioo tMin tMax) := by
  rw [cylinderMeasure_def, Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- Any function continuous on `[xMin, xMax] × [tMin, tMax]` is Bochner integrable with respect to
`cylinderMeasure xMin xMax tMin tMax`. -/
theorem integrable_cylinder_of_continuousOn {xMin xMax tMin tMax : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc xMin xMax ×ˢ Icc tMin tMax)) :
    Integrable f (cylinderMeasure xMin xMax tMin tMax) := by
  rw [cylinderMeasure_eq_restrict]
  have hcompact : IsCompact (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.integrableOn_compact hcompact).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- Pointwise time-derivative relation `HasDerivAt` for `C²` fields on `ℝ × ℝ`. -/
theorem hasDerivAt_time_of_contDiff {n : ℕ} {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (x t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ ψ (x, s) i) (timeDeriv ψ (x, t) i) t := by
  have hslice : Differentiable ℝ (fun s ↦ ψ (x, s) i) := by
    have hc : ContDiff ℝ 2 (fun s ↦ ψ (x, s) i) :=
      (hψ i).comp (contDiff_const.prodMk contDiff_id)
    exact hc.differentiable (by norm_num)
  exact (hslice t).hasDerivAt

/-- Pointwise spatial-derivative relation `HasDerivAt` for `C²` fields on `ℝ × ℝ`. -/
theorem hasDerivAt_space_of_contDiff {n : ℕ} {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (x t : ℝ) (i : Fin n) :
    HasDerivAt (fun y ↦ ψ (y, t) i) (spatialDeriv ψ (x, t) i) x := by
  have hslice : Differentiable ℝ (fun y ↦ ψ (y, t) i) := by
    have hc : ContDiff ℝ 2 (fun y ↦ ψ (y, t) i) :=
      (hψ i).comp (contDiff_id.prodMk contDiff_const)
    exact hc.differentiable (by norm_num)
  exact (hslice x).hasDerivAt

/-- Pointwise second-spatial-derivative relation `HasDerivAt` for `C²` fields on `ℝ × ℝ`. -/
theorem hasDerivAt_space_second_of_contDiff {n : ℕ} {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (x t : ℝ) (i : Fin n) :
    HasDerivAt (fun y ↦ spatialDeriv ψ (y, t) i) (spatialSecondDeriv ψ (x, t) i) x := by
  have h1 : ContDiff ℝ 1 (fun y ↦ spatialDeriv ψ (y, t) i) :=
    (contDiff_one_spatialDeriv hψ i).comp (contDiff_id.prodMk contDiff_const)
  exact (h1.differentiable (by norm_num) x).hasDerivAt

/-- Pointwise mixed-derivative relation `HasDerivAt` for `C²` fields on `ℝ × ℝ`. -/
theorem hasDerivAt_mixed_of_contDiff {n : ℕ} {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) (x t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ spatialDeriv ψ (x, s) i) (mixedTimeSpatialDeriv ψ (x, t) i) t := by
  have h1 : ContDiff ℝ 1 (fun s ↦ spatialDeriv ψ (x, s) i) :=
    (contDiff_one_spatialDeriv hψ i).comp (contDiff_const.prodMk contDiff_id)
  exact (h1.differentiable (by norm_num) t).hasDerivAt

/-! ### 2b. Domain-restricted `ContDiffOn ℝ 2` derivatives on `[xMin, xMax] × [tMin, tMax]` -/

/-- Continuous extension of `spatialDeriv ψ · i` on `[xMin, xMax] × [tMin, tMax]` via
`fderivWithin` along `(1, 0)`. -/
@[expose] noncomputable def spatialDerivOn {n : ℕ} (xMin xMax tMin tMax : ℝ)
    (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  fderivWithin ℝ (fun p ↦ ψ p i) (Icc xMin xMax ×ˢ Icc tMin tMax) ξ (1, 0)

/-- Continuous extension of `timeDeriv ψ · i` on `[xMin, xMax] × [tMin, tMax]` via
`fderivWithin` along `(0, 1)`. -/
@[expose] noncomputable def timeDerivOn {n : ℕ} (xMin xMax tMin tMax : ℝ)
    (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  fderivWithin ℝ (fun p ↦ ψ p i) (Icc xMin xMax ×ˢ Icc tMin tMax) ξ (0, 1)

/-- Continuous extension of `spatialSecondDeriv ψ · i` on `[xMin, xMax] × [tMin, tMax]`. -/
@[expose] noncomputable def spatialSecondDerivOn {n : ℕ} (xMin xMax tMin tMax : ℝ)
    (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  fderivWithin ℝ (fun p ↦ spatialDerivOn xMin xMax tMin tMax ψ p i)
    (Icc xMin xMax ×ˢ Icc tMin tMax) ξ (1, 0)

/-- Continuous extension of `mixedTimeSpatialDeriv ψ · i` on `[xMin, xMax] × [tMin, tMax]`. -/
@[expose] noncomputable def mixedTimeSpatialDerivOn {n : ℕ} (xMin xMax tMin tMax : ℝ)
    (ψ : ℝ × ℝ → Fin n → ℝ) (ξ : ℝ × ℝ) (i : Fin n) : ℝ :=
  fderivWithin ℝ (fun p ↦ spatialDerivOn xMin xMax tMin tMax ψ p i)
    (Icc xMin xMax ×ˢ Icc tMin tMax) ξ (0, 1)

private lemma uniqueDiffOn_rect {xMin xMax tMin tMax : ℝ} (hx : xMin < xMax) (ht : tMin < tMax) :
    UniqueDiffOn ℝ (Icc xMin xMax ×ˢ Icc tMin tMax) :=
  (uniqueDiffOn_Icc hx).prod (uniqueDiffOn_Icc ht)

/-- For a `C²` field on `[xMin, xMax] × [tMin, tMax]`, `spatialDerivOn` is `C¹` on the rectangle. -/
theorem contDiffOn_one_spatialDerivOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    (hx : xMin < xMax) (ht : tMin < tMax) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax)) (i : Fin n) :
    ContDiffOn ℝ 1 (fun ξ ↦ spatialDerivOn xMin xMax tMin tMax ψ ξ i)
      (Icc xMin xMax ×ˢ Icc tMin tMax) := by
  have h1 : ContDiffOn ℝ 1
      (fderivWithin ℝ (fun p ↦ ψ p i) (Icc xMin xMax ×ˢ Icc tMin tMax))
      (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    (hψ i).fderivWithin (uniqueDiffOn_rect hx ht) (by norm_num)
  exact h1.clm_apply contDiffOn_const

/-- For a `C²` field on `[xMin, xMax] × [tMin, tMax]`, `timeDerivOn` is `C¹` on the rectangle. -/
theorem contDiffOn_one_timeDerivOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    (hx : xMin < xMax) (ht : tMin < tMax) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax)) (i : Fin n) :
    ContDiffOn ℝ 1 (fun ξ ↦ timeDerivOn xMin xMax tMin tMax ψ ξ i)
      (Icc xMin xMax ×ˢ Icc tMin tMax) := by
  have h1 : ContDiffOn ℝ 1
      (fderivWithin ℝ (fun p ↦ ψ p i) (Icc xMin xMax ×ˢ Icc tMin tMax))
      (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    (hψ i).fderivWithin (uniqueDiffOn_rect hx ht) (by norm_num)
  exact h1.clm_apply contDiffOn_const

/-- For a `C²` field on `[xMin, xMax] × [tMin, tMax]`, `spatialSecondDerivOn` is continuous on the
rectangle. -/
theorem continuousOn_spatialSecondDerivOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    (hx : xMin < xMax) (ht : tMin < tMax) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax)) (i : Fin n) :
    ContinuousOn (fun ξ ↦ spatialSecondDerivOn xMin xMax tMin tMax ψ ξ i)
      (Icc xMin xMax ×ˢ Icc tMin tMax) := by
  have h0 : ContDiffOn ℝ 0
      (fderivWithin ℝ (fun p ↦ spatialDerivOn xMin xMax tMin tMax ψ p i)
        (Icc xMin xMax ×ˢ Icc tMin tMax))
      (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    (contDiffOn_one_spatialDerivOn hx ht hψ i).fderivWithin (uniqueDiffOn_rect hx ht) le_rfl
  exact (h0.clm_apply contDiffOn_const).continuousOn

/-- For a `C²` field on `[xMin, xMax] × [tMin, tMax]`, `mixedTimeSpatialDerivOn` is continuous on
the rectangle. -/
theorem continuousOn_mixedTimeSpatialDerivOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    (hx : xMin < xMax) (ht : tMin < tMax) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax)) (i : Fin n) :
    ContinuousOn (fun ξ ↦ mixedTimeSpatialDerivOn xMin xMax tMin tMax ψ ξ i)
      (Icc xMin xMax ×ˢ Icc tMin tMax) := by
  have h0 : ContDiffOn ℝ 0
      (fderivWithin ℝ (fun p ↦ spatialDerivOn xMin xMax tMin tMax ψ p i)
        (Icc xMin xMax ×ˢ Icc tMin tMax))
      (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    (contDiffOn_one_spatialDerivOn hx ht hψ i).fderivWithin (uniqueDiffOn_rect hx ht) le_rfl
  exact (h0.clm_apply contDiffOn_const).continuousOn

/-- Spatial `HasDerivAt` for `C²` fields on `[xMin, xMax] × [tMin, tMax]` at any `x ∈ (xMin, xMax)`
and `t ∈ [tMin, tMax]`. -/
theorem hasDerivAt_space_of_contDiffOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax))
    {x t : ℝ} (hx_in : x ∈ Ioo xMin xMax) (ht_in : t ∈ Icc tMin tMax) (i : Fin n) :
    HasDerivAt (fun y ↦ ψ (y, t) i) (spatialDerivOn xMin xMax tMin tMax ψ (x, t) i) x := by
  have hmem : (x, t) ∈ Icc xMin xMax ×ˢ Icc tMin tMax := ⟨Ioo_subset_Icc_self hx_in, ht_in⟩
  have hdiff : HasFDerivWithinAt (fun p ↦ ψ p i)
      (fderivWithin ℝ (fun p ↦ ψ p i) (Icc xMin xMax ×ˢ Icc tMin tMax) (x, t))
      (Icc xMin xMax ×ˢ Icc tMin tMax) (x, t) :=
    ((hψ i).differentiableOn (by norm_num) (x, t) hmem).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) (Ioo xMin xMax) x :=
    (hasDerivAt_id x).hasDerivWithinAt.prodMk (hasDerivAt_const x t).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) (Ioo xMin xMax) (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    fun y hy ↦ ⟨Ioo_subset_Icc_self hy, ht_in⟩
  have hcomp := hdiff.comp_hasDerivWithinAt x hline hmaps
  exact hcomp.hasDerivAt (isOpen_Ioo.mem_nhds hx_in)

/-- Time `HasDerivAt` for `C²` fields on `[xMin, xMax] × [tMin, tMax]` at any `x ∈ [xMin, xMax]`
and `t ∈ (tMin, tMax)`. -/
theorem hasDerivAt_time_of_contDiffOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax))
    {x t : ℝ} (hx_in : x ∈ Icc xMin xMax) (ht_in : t ∈ Ioo tMin tMax) (i : Fin n) :
    HasDerivAt (fun s ↦ ψ (x, s) i) (timeDerivOn xMin xMax tMin tMax ψ (x, t) i) t := by
  have hmem : (x, t) ∈ Icc xMin xMax ×ˢ Icc tMin tMax := ⟨hx_in, Ioo_subset_Icc_self ht_in⟩
  have hdiff : HasFDerivWithinAt (fun p ↦ ψ p i)
      (fderivWithin ℝ (fun p ↦ ψ p i) (Icc xMin xMax ×ˢ Icc tMin tMax) (x, t))
      (Icc xMin xMax ×ˢ Icc tMin tMax) (x, t) :=
    ((hψ i).differentiableOn (by norm_num) (x, t) hmem).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) (Ioo tMin tMax) t :=
    (hasDerivAt_const t x).hasDerivWithinAt.prodMk (hasDerivAt_id t).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ ↦ (x, s)) (Ioo tMin tMax) (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    fun s hs ↦ ⟨hx_in, Ioo_subset_Icc_self hs⟩
  have hcomp := hdiff.comp_hasDerivWithinAt t hline hmaps
  exact hcomp.hasDerivAt (isOpen_Ioo.mem_nhds ht_in)

/-- Second spatial `HasDerivAt` for `C²` fields on `[xMin, xMax] × [tMin, tMax]` at any
`x ∈ (xMin, xMax)` and `t ∈ [tMin, tMax]`. -/
theorem hasDerivAt_space_second_of_contDiffOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    (hx : xMin < xMax) (ht : tMin < tMax) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax))
    {x t : ℝ} (hx_in : x ∈ Ioo xMin xMax) (ht_in : t ∈ Icc tMin tMax) (i : Fin n) :
    HasDerivAt (fun y ↦ spatialDerivOn xMin xMax tMin tMax ψ (y, t) i)
      (spatialSecondDerivOn xMin xMax tMin tMax ψ (x, t) i) x := by
  have hmem : (x, t) ∈ Icc xMin xMax ×ˢ Icc tMin tMax := ⟨Ioo_subset_Icc_self hx_in, ht_in⟩
  have hdiff : HasFDerivWithinAt (fun p ↦ spatialDerivOn xMin xMax tMin tMax ψ p i)
      (fderivWithin ℝ (fun p ↦ spatialDerivOn xMin xMax tMin tMax ψ p i)
        (Icc xMin xMax ×ˢ Icc tMin tMax) (x, t))
      (Icc xMin xMax ×ˢ Icc tMin tMax) (x, t) :=
    ((contDiffOn_one_spatialDerivOn hx ht hψ i).differentiableOn one_ne_zero (x, t)
      hmem).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) (Ioo xMin xMax) x :=
    (hasDerivAt_id x).hasDerivWithinAt.prodMk (hasDerivAt_const x t).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) (Ioo xMin xMax) (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    fun y hy ↦ ⟨Ioo_subset_Icc_self hy, ht_in⟩
  have hcomp := hdiff.comp_hasDerivWithinAt x hline hmaps
  exact hcomp.hasDerivAt (isOpen_Ioo.mem_nhds hx_in)

/-- Mixed time-spatial `HasDerivAt` for `C²` fields on `[xMin, xMax] × [tMin, tMax]` at any
`x ∈ [xMin, xMax]` and `t ∈ (tMin, tMax)`. -/
theorem hasDerivAt_mixed_of_contDiffOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    (hx : xMin < xMax) (ht : tMin < tMax) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax))
    {x t : ℝ} (hx_in : x ∈ Icc xMin xMax) (ht_in : t ∈ Ioo tMin tMax) (i : Fin n) :
    HasDerivAt (fun s ↦ spatialDerivOn xMin xMax tMin tMax ψ (x, s) i)
      (mixedTimeSpatialDerivOn xMin xMax tMin tMax ψ (x, t) i) t := by
  have hmem : (x, t) ∈ Icc xMin xMax ×ˢ Icc tMin tMax := ⟨hx_in, Ioo_subset_Icc_self ht_in⟩
  have hdiff : HasFDerivWithinAt (fun p ↦ spatialDerivOn xMin xMax tMin tMax ψ p i)
      (fderivWithin ℝ (fun p ↦ spatialDerivOn xMin xMax tMin tMax ψ p i)
        (Icc xMin xMax ×ˢ Icc tMin tMax) (x, t))
      (Icc xMin xMax ×ˢ Icc tMin tMax) (x, t) :=
    ((contDiffOn_one_spatialDerivOn hx ht hψ i).differentiableOn one_ne_zero (x, t)
      hmem).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) (Ioo tMin tMax) t :=
    (hasDerivAt_const t x).hasDerivWithinAt.prodMk (hasDerivAt_id t).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ ↦ (x, s)) (Ioo tMin tMax) (Icc xMin xMax ×ˢ Icc tMin tMax) :=
    fun s hs ↦ ⟨hx_in, Ioo_subset_Icc_self hs⟩
  have hcomp := hdiff.comp_hasDerivWithinAt t hline hmaps
  exact hcomp.hasDerivAt (isOpen_Ioo.mem_nhds ht_in)

/-- On `(xMin, xMax) × [tMin, tMax]`, `spatialDeriv` coincides with `spatialDerivOn`. -/
theorem spatialDeriv_eq_spatialDerivOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax))
    {x t : ℝ} (hx_in : x ∈ Ioo xMin xMax) (ht_in : t ∈ Icc tMin tMax) (i : Fin n) :
    spatialDeriv ψ (x, t) i = spatialDerivOn xMin xMax tMin tMax ψ (x, t) i :=
  (hasDerivAt_space_of_contDiffOn hψ hx_in ht_in i).deriv

/-- On `[xMin, xMax] × (tMin, tMax)`, `timeDeriv` coincides with `timeDerivOn`. -/
theorem timeDeriv_eq_timeDerivOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax))
    {x t : ℝ} (hx_in : x ∈ Icc xMin xMax) (ht_in : t ∈ Ioo tMin tMax) (i : Fin n) :
    timeDeriv ψ (x, t) i = timeDerivOn xMin xMax tMin tMax ψ (x, t) i :=
  (hasDerivAt_time_of_contDiffOn hψ hx_in ht_in i).deriv

/-- On `(xMin, xMax) × (tMin, tMax)`, `spatialSecondDeriv` coincides with
`spatialSecondDerivOn`. -/
theorem spatialSecondDeriv_eq_spatialSecondDerivOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    (hx : xMin < xMax) (ht : tMin < tMax) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax))
    {x t : ℝ} (hx_in : x ∈ Ioo xMin xMax) (ht_in : t ∈ Ioo tMin tMax) (i : Fin n) :
    spatialSecondDeriv ψ (x, t) i =
      spatialSecondDerivOn xMin xMax tMin tMax ψ (x, t) i := by
  have hev : (fun y ↦ deriv (fun w ↦ ψ (w, t) i) y) =ᶠ[𝓝 x]
      fun y ↦ spatialDerivOn xMin xMax tMin tMax ψ (y, t) i := by
    filter_upwards [Ioo_mem_nhds hx_in.1 hx_in.2] with y hy
    exact spatialDeriv_eq_spatialDerivOn hψ hy (Ioo_subset_Icc_self ht_in) i
  rw [spatialSecondDeriv_apply, hev.deriv_eq]
  exact (hasDerivAt_space_second_of_contDiffOn hx ht hψ hx_in
    (Ioo_subset_Icc_self ht_in) i).deriv

/-- On `(xMin, xMax) × (tMin, tMax)`, `mixedTimeSpatialDeriv` coincides with
`mixedTimeSpatialDerivOn`. -/
theorem mixedTimeSpatialDeriv_eq_mixedTimeSpatialDerivOn {n : ℕ} {xMin xMax tMin tMax : ℝ}
    (hx : xMin < xMax) (ht : tMin < tMax) {ψ : ℝ × ℝ → Fin n → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ i) (Icc xMin xMax ×ˢ Icc tMin tMax))
    {x t : ℝ} (hx_in : x ∈ Ioo xMin xMax) (ht_in : t ∈ Ioo tMin tMax) (i : Fin n) :
    mixedTimeSpatialDeriv ψ (x, t) i =
      mixedTimeSpatialDerivOn xMin xMax tMin tMax ψ (x, t) i := by
  have hev : (fun s ↦ spatialDeriv ψ (x, s) i) =ᶠ[𝓝 t]
      fun s ↦ spatialDerivOn xMin xMax tMin tMax ψ (x, s) i := by
    filter_upwards [Ioo_mem_nhds ht_in.1 ht_in.2] with s hs
    exact spatialDeriv_eq_spatialDerivOn hψ hx_in (Ioo_subset_Icc_self hs) i
  rw [mixedTimeSpatialDeriv_apply, hev.deriv_eq]
  exact (hasDerivAt_mixed_of_contDiffOn hx ht hψ (Ioo_subset_Icc_self hx_in) ht_in i).deriv

/-! ### 3. Counterexample to singular-time `H¹_x` stability (`paper_NCA.tex`, lines 1257–1270) -/

/-- High-frequency viscous Burgers mode `ψ_{k,c}(x, t) = c sin(k x) t exp(-k² t)` on `Fin 1`,
whose linear heat-operator part `(∂_t - ∂_{xx}) ψ_{k,c} = c sin(k x) exp(-k² t)` cancels the
`k² t` factor while `∂_x(ψ_{k,c} / (1 - exp(-t)))` retains order `c k` near `t = 0`. -/
@[expose] noncomputable def singularModeCounterexample (k : ℕ) (c : ℝ) :
    ℝ × ℝ → Fin 1 → ℝ :=
  fun ξ _ ↦ c * Real.sin ((k : ℝ) * ξ.1) * ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2))

@[simp]
theorem singularModeCounterexample_apply (k : ℕ) (c : ℝ) (ξ : ℝ × ℝ) (i : Fin 1) :
    singularModeCounterexample k c ξ i =
      c * Real.sin ((k : ℝ) * ξ.1) * ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) :=
  rfl

/-- `singularModeCounterexample k c` is `C²` on `ℝ × ℝ` in each coordinate. -/
theorem contDiff_singularModeCounterexample (k : ℕ) (c : ℝ) (i : Fin 1) :
    ContDiff ℝ 2 (fun ξ ↦ singularModeCounterexample k c ξ i) := by
  dsimp only [singularModeCounterexample]
  fun_prop

/-- `singularModeCounterexample k c` vanishes on the left boundary `x = 0`. -/
theorem singularModeCounterexample_zero_left (k : ℕ) (c t : ℝ) (i : Fin 1) :
    singularModeCounterexample k c (0, t) i = 0 := by
  simp

/-- `singularModeCounterexample k c` vanishes on the right boundary `x = π`. -/
theorem singularModeCounterexample_pi_right (k : ℕ) (c t : ℝ) (i : Fin 1) :
    singularModeCounterexample k c (Real.pi, t) i = 0 := by
  simp [Real.sin_nat_mul_pi]

/-- `singularModeCounterexample k c` vanishes at initial time `t = 0`. -/
theorem singularModeCounterexample_zero_time (k : ℕ) (c x : ℝ) (i : Fin 1) :
    singularModeCounterexample k c (x, 0) i = 0 := by
  simp

/-- On the open space-time cylinder `(0, π) × (0, 1)`, `singularModeCounterexample k c` admits
the exact hard-enforcement factorization `g(x) (1 - exp(-t)) H(x, t)`. -/
theorem singularModeCounterexample_eq_hard_enforcement (k : ℕ) (c : ℝ) :
    ∃ H : ℝ × ℝ → Fin 1 → ℝ, ∀ x ∈ Ioo 0 Real.pi, ∀ t ∈ Ioo (0 : ℝ) 1,
      singularModeCounterexample k c (x, t) 0 =
        boundaryWeight 0 Real.pi x * timeWeight t * H (x, t) 0 := by
  refine ⟨fun ξ _ ↦ singularModeCounterexample k c ξ 0 /
    (boundaryWeight 0 Real.pi ξ.1 * timeWeight ξ.2), fun x hx t ht ↦ ?_⟩
  have hg : 0 < boundaryWeight 0 Real.pi x :=
    lt_of_lt_of_le (div_pos (boundaryDist_pos_of_mem_Ioo hx.1 hx.2) (by linarith [Real.pi_pos]))
      (boundaryWeight_ge_boundaryDist_div hx.1 hx.2)
  have htw : 0 < timeWeight t := timeWeight_pos ht.1
  field_simp [hg.ne', htw.ne']

private lemma singularMode_spatialDeriv_eq (k : ℕ) (c x t : ℝ) (i : Fin 1) :
    spatialDeriv (singularModeCounterexample k c) (x, t) i =
      c * (k : ℝ) * Real.cos ((k : ℝ) * x) * t * Real.exp (-((k : ℝ) ^ 2 * t)) := by
  dsimp only [spatialDeriv]
  have hd1 : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * y) (k : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (k : ℝ)
  have hd_sin : HasDerivAt (fun y : ℝ ↦ Real.sin ((k : ℝ) * y))
      (Real.cos ((k : ℝ) * x) * (k : ℝ)) x :=
    (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x hd1
  have hd : HasDerivAt (fun y : ℝ ↦ singularModeCounterexample k c (y, t) i)
      (c * (k : ℝ) * Real.cos ((k : ℝ) * x) * t * Real.exp (-((k : ℝ) ^ 2 * t))) x := by
    have hfun : (fun y : ℝ ↦ singularModeCounterexample k c (y, t) i) =
        fun y ↦ (c * t * Real.exp (-((k : ℝ) ^ 2 * t))) * Real.sin ((k : ℝ) * y) := by
      ext y; simp [singularModeCounterexample]; ring
    rw [hfun]
    refine (hd_sin.const_mul (c * t * Real.exp (-((k : ℝ) ^ 2 * t)))).congr_deriv ?_
    ring
  exact hd.deriv

private lemma singularMode_spatialSecondDeriv_eq (k : ℕ) (c x t : ℝ) (i : Fin 1) :
    spatialSecondDeriv (singularModeCounterexample k c) (x, t) i =
      -c * (k : ℝ) ^ 2 * Real.sin ((k : ℝ) * x) * t * Real.exp (-((k : ℝ) ^ 2 * t)) := by
  have h1 : (fun y : ℝ ↦ deriv (fun w ↦ singularModeCounterexample k c (w, t) i) y) =
      fun y ↦ c * (k : ℝ) * Real.cos ((k : ℝ) * y) * t * Real.exp (-((k : ℝ) ^ 2 * t)) := by
    ext y
    exact singularMode_spatialDeriv_eq k c y t i
  dsimp only [spatialSecondDeriv]
  rw [h1]
  have hd1 : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * y) (k : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (k : ℝ)
  have hd_cos : HasDerivAt (fun y : ℝ ↦ Real.cos ((k : ℝ) * y))
      (-Real.sin ((k : ℝ) * x) * (k : ℝ)) x :=
    (Real.hasDerivAt_cos ((k : ℝ) * x)).comp x hd1
  have hd : HasDerivAt
      (fun y : ℝ ↦ c * (k : ℝ) * Real.cos ((k : ℝ) * y) * t * Real.exp (-((k : ℝ) ^ 2 * t)))
      (-c * (k : ℝ) ^ 2 * Real.sin ((k : ℝ) * x) * t * Real.exp (-((k : ℝ) ^ 2 * t))) x := by
    have hfun : (fun y : ℝ ↦
        c * (k : ℝ) * Real.cos ((k : ℝ) * y) * t * Real.exp (-((k : ℝ) ^ 2 * t))) =
        fun y ↦ (c * (k : ℝ) * t * Real.exp (-((k : ℝ) ^ 2 * t))) *
          Real.cos ((k : ℝ) * y) := by
      ext y; ring
    rw [hfun]
    refine (hd_cos.const_mul (c * (k : ℝ) * t * Real.exp (-((k : ℝ) ^ 2 * t)))).congr_deriv ?_
    ring
  exact hd.deriv

private lemma singularMode_timeDeriv_eq (k : ℕ) (c x t : ℝ) (i : Fin 1) :
    timeDeriv (singularModeCounterexample k c) (x, t) i =
      c * Real.sin ((k : ℝ) * x) * (1 - (k : ℝ) ^ 2 * t) * Real.exp (-((k : ℝ) ^ 2 * t)) := by
  dsimp only [timeDeriv]
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -((k : ℝ) ^ 2 * s)) (-((k : ℝ) ^ 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul ((k : ℝ) ^ 2)).fun_neg
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-((k : ℝ) ^ 2 * s)))
      (Real.exp (-((k : ℝ) ^ 2 * t)) * (-((k : ℝ) ^ 2))) t := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_exp (-((k : ℝ) ^ 2 * t))).comp t hd_arg
  have hd_prod : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-((k : ℝ) ^ 2 * s)))
      (1 * Real.exp (-((k : ℝ) ^ 2 * t)) +
        t * (Real.exp (-((k : ℝ) ^ 2 * t)) * (-((k : ℝ) ^ 2)))) t :=
    (hasDerivAt_id t).mul hd_exp
  have hd : HasDerivAt (fun s : ℝ ↦ singularModeCounterexample k c (x, s) i)
      (c * Real.sin ((k : ℝ) * x) * (1 - (k : ℝ) ^ 2 * t) *
        Real.exp (-((k : ℝ) ^ 2 * t))) t := by
    have hfun : (fun s : ℝ ↦ singularModeCounterexample k c (x, s) i) =
        fun s ↦ (c * Real.sin ((k : ℝ) * x)) * (s * Real.exp (-((k : ℝ) ^ 2 * s))) := by
      ext s; simp [singularModeCounterexample]; ring
    rw [hfun]
    refine (hd_prod.const_mul (c * Real.sin ((k : ℝ) * x))).congr_deriv ?_
    ring
  exact hd.deriv

private lemma integral_exp_neg_rate (a : ℝ) (ha : 0 < a) :
    ∫ t in Ioo (0 : ℝ) 1, Real.exp (-a * t) = (1 - Real.exp (-a)) / a := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-a * t) / a
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const a).continuousOn
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (Real.exp (-a * t)) t := by
    intro t _
    have hd_arg : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-a * t)).comp t hd_arg
    refine (hd_exp.neg.div_const a).congr_deriv ?_
    field_simp [ha.ne']
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-a * t)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
    hF_deriv hf_int
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]
  dsimp only [F]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

/-- Quantitative lower bound on the singular-time `H¹_x` quotient norm for
`singularModeCounterexample k c` on `(0, π) × (0, 1)`: for `k ≥ 1` and `c ≥ 0`,
`√(π / 8) * c ≤ ‖∂_x ψ_{k,c} / (1 - exp(-t))‖_{L²((0, π) × (0, 1))}`. -/
theorem singularModeCounterexample_quotient_dx_ge {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (Real.pi / 8) * c ≤
      continuumL2Norm (cylinderMeasure 0 Real.pi 0 1)
        (fun ξ i ↦ spatialDeriv (singularModeCounterexample k c) ξ i / timeWeight ξ.2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk2_pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by positivity
  let fq : ℝ × ℝ → ℝ := fun ξ ↦
    ∑ i : Fin 1, (spatialDeriv (singularModeCounterexample k c) ξ i / timeWeight ξ.2) ^ 2
  let fl : ℝ × ℝ → ℝ := fun ξ ↦
    (c ^ 2 * Real.cos ((k : ℝ) * ξ.1) ^ 2) *
      ((k : ℝ) ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * ξ.2))
  have htw_ratio_ge : ∀ t : ℝ, 0 < t → 1 ≤ t / timeWeight t := by
    intro t ht
    have htw_pos : 0 < timeWeight t := timeWeight_pos ht
    have hexp := Real.add_one_le_exp (-t)
    have htw_le : timeWeight t ≤ t := by
      rw [timeWeight_apply]
      linarith
    exact (one_le_div htw_pos).mpr htw_le
  have htw_ratio_le : ∀ t ∈ Ioo (0 : ℝ) 1, t / timeWeight t ≤ 1 / timeWeight 1 := by
    intro t ht
    have hlin := timeWeight_ge_mul_div zero_lt_one ht.1 ht.2
    have htw_pos : 0 < timeWeight t := timeWeight_pos ht.1
    have htw1_pos : 0 < timeWeight 1 := timeWeight_pos zero_lt_one
    rw [div_one] at hlin
    rw [div_le_div_iff₀ htw_pos htw1_pos, one_mul]
    linarith
  have hfq_meas : AEStronglyMeasurable fq (cylinderMeasure 0 Real.pi 0 1) := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hnum : Measurable (fun ξ : ℝ × ℝ ↦ spatialDeriv (singularModeCounterexample k c) ξ i) :=
      (contDiff_one_spatialDeriv (contDiff_singularModeCounterexample k c) i).continuous.measurable
    have hden : Measurable (fun ξ : ℝ × ℝ ↦ timeWeight ξ.2) :=
      measurable_const.sub (Real.measurable_exp.comp measurable_snd.neg)
    exact ((hnum.div hden).pow_const 2).aestronglyMeasurable
  have hfq_int : Integrable fq (cylinderMeasure 0 Real.pi 0 1) := by
    have hvol_lt : volume (Ioo 0 Real.pi ×ˢ Ioo (0 : ℝ) 1) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [Real.volume_Ioo]
    have hfq_meas_r : AEStronglyMeasurable fq (volume.restrict (Ioo 0 Real.pi ×ˢ Ioo (0 : ℝ) 1)) :=
      by rwa [← cylinderMeasure_eq_restrict]
    rw [cylinderMeasure_eq_restrict]
    refine IntegrableOn.of_bound hvol_lt hfq_meas_r ((c * (k : ℝ) / timeWeight 1) ^ 2) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_one,
      singularMode_spatialDeriv_eq]
    have htw_pos : 0 < timeWeight ξ.2 := timeWeight_pos hξ.2.1
    have htw1_pos : 0 < timeWeight 1 := timeWeight_pos zero_lt_one
    have hrat := htw_ratio_le ξ.2 hξ.2
    have hexp_le : Real.exp (-((k : ℝ) ^ 2 * ξ.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hξ.2.1])
    have hdiv_pos : 0 < ξ.2 / timeWeight ξ.2 := div_pos hξ.2.1 htw_pos
    have habs : |c * (k : ℝ) * Real.cos ((k : ℝ) * ξ.1) * ξ.2 *
        Real.exp (-((k : ℝ) ^ 2 * ξ.2)) / timeWeight ξ.2| ≤ c * (k : ℝ) / timeWeight 1 := by
      have hrew : c * (k : ℝ) * Real.cos ((k : ℝ) * ξ.1) * ξ.2 *
          Real.exp (-((k : ℝ) ^ 2 * ξ.2)) / timeWeight ξ.2 =
          (c * (k : ℝ)) * Real.cos ((k : ℝ) * ξ.1) * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) *
            (ξ.2 / timeWeight ξ.2) := by ring
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hc hk_pos.le),
        abs_of_pos (Real.exp_pos _), abs_of_pos hdiv_pos]
      have hm1 : |Real.cos ((k : ℝ) * ξ.1)| * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) ≤ 1 := by
        calc |Real.cos ((k : ℝ) * ξ.1)| * Real.exp (-((k : ℝ) ^ 2 * ξ.2))
            ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) hexp_le (Real.exp_pos _).le zero_le_one
          _ = 1 := mul_one 1
      have hm2 : (|Real.cos ((k : ℝ) * ξ.1)| * Real.exp (-((k : ℝ) ^ 2 * ξ.2))) *
          (ξ.2 / timeWeight ξ.2) ≤ 1 / timeWeight 1 := by
        calc (|Real.cos ((k : ℝ) * ξ.1)| * Real.exp (-((k : ℝ) ^ 2 * ξ.2))) *
                (ξ.2 / timeWeight ξ.2)
            ≤ 1 * (1 / timeWeight 1) := mul_le_mul hm1 hrat hdiv_pos.le zero_le_one
          _ = 1 / timeWeight 1 := one_mul _
      calc c * (k : ℝ) * |Real.cos ((k : ℝ) * ξ.1)| * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) *
              (ξ.2 / timeWeight ξ.2)
          = (c * (k : ℝ)) * ((|Real.cos ((k : ℝ) * ξ.1)| * Real.exp (-((k : ℝ) ^ 2 * ξ.2))) *
              (ξ.2 / timeWeight ξ.2)) := by ring
        _ ≤ (c * (k : ℝ)) * (1 / timeWeight 1) :=
            mul_le_mul_of_nonneg_left hm2 (mul_nonneg hc hk_pos.le)
        _ = c * (k : ℝ) / timeWeight 1 := by ring
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hfl_int : Integrable fl (cylinderMeasure 0 Real.pi 0 1) := by
    refine integrable_cylinder_of_continuousOn ?_
    exact (((continuous_const.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).pow 2)).mul
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd)))).continuousOn)
  have hpt : ∀ᵐ ξ ∂(cylinderMeasure 0 Real.pi 0 1), fl ξ ≤ fq ξ := by
    rw [cylinderMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    dsimp only [fq, fl]
    rw [Fin.sum_univ_one, singularMode_spatialDeriv_eq]
    have hrat : 1 ≤ ξ.2 / timeWeight ξ.2 := htw_ratio_ge ξ.2 hξ.2.1
    have hrat_sq : 1 ≤ (ξ.2 / timeWeight ξ.2) ^ 2 := by nlinarith
    have hrew : (c * (k : ℝ) * Real.cos ((k : ℝ) * ξ.1) * ξ.2 *
        Real.exp (-((k : ℝ) ^ 2 * ξ.2)) / timeWeight ξ.2) ^ 2 =
        ((c ^ 2 * Real.cos ((k : ℝ) * ξ.1) ^ 2) *
          ((k : ℝ) ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * ξ.2))) *
          (ξ.2 / timeWeight ξ.2) ^ 2 := by
      have hexp2 : Real.exp (-((k : ℝ) ^ 2 * ξ.2)) ^ 2 =
          Real.exp (-2 * (k : ℝ) ^ 2 * ξ.2) := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
      calc (c * (k : ℝ) * Real.cos ((k : ℝ) * ξ.1) * ξ.2 *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2)) / timeWeight ξ.2) ^ 2
          = c ^ 2 * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * ξ.1) ^ 2 *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2)) ^ 2 * (ξ.2 / timeWeight ξ.2) ^ 2 := by ring
        _ = ((c ^ 2 * Real.cos ((k : ℝ) * ξ.1) ^ 2) *
              ((k : ℝ) ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * ξ.2))) *
              (ξ.2 / timeWeight ξ.2) ^ 2 := by rw [hexp2]; ring
    rw [hrew]
    exact le_mul_of_one_le_right (by positivity) hrat_sq
  have hint_ge : ∫ ξ, fl ξ ∂(cylinderMeasure 0 Real.pi 0 1) ≤
      ∫ ξ, fq ξ ∂(cylinderMeasure 0 Real.pi 0 1) :=
    integral_mono_ae hfl_int hfq_int hpt
  have hcos_int : ∫ x in Ioo 0 Real.pi, Real.cos ((k : ℝ) * x) ^ 2 = Real.pi / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hcomp := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ ↦ Real.cos u ^ 2)
      (a := (0 : ℝ)) (b := Real.pi) hk_pos.ne'
    rw [smul_eq_mul] at hcomp
    rw [hcomp, integral_cos_sq]
    have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
    simp only [mul_zero, Real.sin_zero, hsin, sub_zero]
    field_simp [hk_pos.ne']
    ring
  have hexp_int : ∫ t in Ioo (0 : ℝ) 1, (k : ℝ) ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * t) =
      (1 - Real.exp (-2 * (k : ℝ) ^ 2)) / 2 := by
    have heq : (fun t : ℝ ↦ (k : ℝ) ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * t)) =
        fun t ↦ (k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ) ^ 2) * t) := by
      ext t
      congr 2
      ring
    rw [heq, integral_const_mul, integral_exp_neg_rate (2 * (k : ℝ) ^ 2) hk2_pos]
    have hexp_neg2 : Real.exp (-(2 * (k : ℝ) ^ 2)) = Real.exp (-2 * (k : ℝ) ^ 2) := by
      congr 1; ring
    rw [hexp_neg2]
    field_simp [hk_pos.ne']
  have hfl_eval : ∫ ξ, fl ξ ∂(cylinderMeasure 0 Real.pi 0 1) =
      c ^ 2 * (Real.pi / 2) * ((1 - Real.exp (-2 * (k : ℝ) ^ 2)) / 2) := by
    rw [cylinderMeasure_def, integral_prod fl hfl_int]
    have hinner : ∀ x : ℝ, (∫ t in Ioo (0 : ℝ) 1, fl (x, t)) =
        (c ^ 2 * Real.cos ((k : ℝ) * x) ^ 2) * ((1 - Real.exp (-2 * (k : ℝ) ^ 2)) / 2) := by
      intro x
      dsimp only [fl]
      rw [integral_const_mul, hexp_int]
    simp_rw [hinner]
    rw [integral_mul_const, integral_const_mul, hcos_int]
  have hexp_bound : 1 / 4 ≤ (1 - Real.exp (-2 * (k : ℝ) ^ 2)) / 2 := by
    have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hexp_pos := Real.add_one_le_exp (2 * (k : ℝ) ^ 2)
    have hexp_ge3 : (3 : ℝ) ≤ Real.exp (2 * (k : ℝ) ^ 2) := by linarith
    have hexp_neg : Real.exp (-2 * (k : ℝ) ^ 2) = (Real.exp (2 * (k : ℝ) ^ 2))⁻¹ := by
      rw [show -2 * (k : ℝ) ^ 2 = -(2 * (k : ℝ) ^ 2) by ring, Real.exp_neg]
    rw [hexp_neg]
    have hinv_le : (Real.exp (2 * (k : ℝ) ^ 2))⁻¹ ≤ (3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ) < 3) hexp_ge3
    linarith
  have hfl_ge : (Real.pi / 8) * c ^ 2 ≤ ∫ ξ, fl ξ ∂(cylinderMeasure 0 Real.pi 0 1) := by
    rw [hfl_eval]
    have h1 : c ^ 2 * (Real.pi / 2) * (1 / 4) ≤
        c ^ 2 * (Real.pi / 2) * ((1 - Real.exp (-2 * (k : ℝ) ^ 2)) / 2) :=
      mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    linarith
  have htotal : (Real.sqrt (Real.pi / 8) * c) ^ 2 ≤
      ∫ ξ, fq ξ ∂(cylinderMeasure 0 Real.pi 0 1) := by
    have hsq_lhs : (Real.sqrt (Real.pi / 8) * c) ^ 2 = (Real.pi / 8) * c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  rw [continuumL2Norm_def]
  calc Real.sqrt (Real.pi / 8) * c
      = Real.sqrt ((Real.sqrt (Real.pi / 8) * c) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hc)).symm
    _ ≤ Real.sqrt (∫ ξ, fq ξ ∂(cylinderMeasure 0 Real.pi 0 1)) := Real.sqrt_le_sqrt htotal

/-- Quantitative upper bound on the viscous Burgers `L²` residual of
`singularModeCounterexample k c` at viscosity `ν = 1` on `(0, π) × (0, 1)`: because
`(∂_t - ∂_{xx}) ψ_{k,c} = c sin(k x) exp(-k² t)` cancels the `k² t` factor, for `k ≥ 1` and
`0 ≤ c ≤ 1`, `√ε(ψ_{k,c}) ≤ 5 √π c / k`. -/
theorem singularModeCounterexample_residual_le {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.sqrt (burgersResidualEnergy 1 0 Real.pi 0 1 (singularModeCounterexample k c)) ≤
      5 * Real.sqrt Real.pi * c / (k : ℝ) := by
  rw [sqrt_burgersResidualEnergy, continuumL2Norm_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by positivity
  let fr : ℝ × ℝ → ℝ := fun ξ ↦
    ∑ i : Fin 1, (burgersResidual 1 (singularModeCounterexample k c) ξ i) ^ 2
  let fu : ℝ × ℝ → ℝ := fun ξ ↦ 25 * c ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * ξ.2)
  have hfr_int : Integrable fr (cylinderMeasure 0 Real.pi 0 1) := by
    refine integrable_cylinder_of_continuousOn ?_
    have hc_res := continuous_burgersResidual 1 (contDiff_singularModeCounterexample k c) 0
    have hfn : fr = fun ξ ↦ (burgersResidual 1 (singularModeCounterexample k c) ξ 0) ^ 2 := by
      ext ξ; simp [fr]
    rw [hfn]
    exact (hc_res.pow 2).continuousOn
  have hfu_int : Integrable fu (cylinderMeasure 0 Real.pi 0 1) := by
    refine integrable_cylinder_of_continuousOn ?_
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).continuousOn
  have hpt : ∀ᵐ ξ ∂(cylinderMeasure 0 Real.pi 0 1), fr ξ ≤ fu ξ := by
    rw [cylinderMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ξ hξ
    dsimp only [fr, fu]
    rw [Fin.sum_univ_one, burgersResidual_apply, singularMode_timeDeriv_eq,
      singularMode_spatialDeriv_eq, singularMode_spatialSecondDeriv_eq,
      singularModeCounterexample_apply]
    have hrew :
        c * Real.sin ((k : ℝ) * ξ.1) * (1 - (k : ℝ) ^ 2 * ξ.2) *
            Real.exp (-((k : ℝ) ^ 2 * ξ.2)) +
          c * Real.sin ((k : ℝ) * ξ.1) * ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) *
            (c * (k : ℝ) * Real.cos ((k : ℝ) * ξ.1) * ξ.2 *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2))) -
          1 * (-c * (k : ℝ) ^ 2 * Real.sin ((k : ℝ) * ξ.1) * ξ.2 *
            Real.exp (-((k : ℝ) ^ 2 * ξ.2))) =
        c * Real.sin ((k : ℝ) * ξ.1) * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) +
          c ^ 2 * (k : ℝ) * Real.sin ((k : ℝ) * ξ.1) * Real.cos ((k : ℝ) * ξ.1) *
            (ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 *
            Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by
      have hexp_split : Real.exp (-((k : ℝ) ^ 2 * ξ.2)) * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) =
          Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2)) ^ 2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by
        have h1 : Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2)) ^ 2 = Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by
          rw [sq, ← Real.exp_add]
          congr 1; ring
        rw [h1]
      calc
        c * Real.sin ((k : ℝ) * ξ.1) * (1 - (k : ℝ) ^ 2 * ξ.2) *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2)) +
            c * Real.sin ((k : ℝ) * ξ.1) * ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) *
              (c * (k : ℝ) * Real.cos ((k : ℝ) * ξ.1) * ξ.2 *
                Real.exp (-((k : ℝ) ^ 2 * ξ.2))) -
            1 * (-c * (k : ℝ) ^ 2 * Real.sin ((k : ℝ) * ξ.1) * ξ.2 *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2)))
          = c * Real.sin ((k : ℝ) * ξ.1) * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) +
              c ^ 2 * (k : ℝ) * Real.sin ((k : ℝ) * ξ.1) * Real.cos ((k : ℝ) * ξ.1) *
                ξ.2 ^ 2 * (Real.exp (-((k : ℝ) ^ 2 * ξ.2)) *
                  Real.exp (-((k : ℝ) ^ 2 * ξ.2))) := by ring
        _ = c * Real.sin ((k : ℝ) * ξ.1) * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) +
              c ^ 2 * (k : ℝ) * Real.sin ((k : ℝ) * ξ.1) * Real.cos ((k : ℝ) * ξ.1) *
                (ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 *
                Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by rw [hexp_split]; ring
    rw [hrew]
    have ht_pos : 0 < ξ.2 := hξ.2.1
    have hexp_half := Real.add_one_le_exp ((k : ℝ) ^ 2 * ξ.2 / 2)
    have hprod_one :
        Real.exp ((k : ℝ) ^ 2 * ξ.2 / 2) * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hhalf_le : ((k : ℝ) ^ 2 * ξ.2 / 2) * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2)) ≤ 1 := by
      calc ((k : ℝ) ^ 2 * ξ.2 / 2) * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))
          ≤ Real.exp ((k : ℝ) ^ 2 * ξ.2 / 2) * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 1 := hprod_one
    have ht_exp_le : ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2)) ≤ 2 / (k : ℝ) ^ 2 := by
      have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
      rw [le_div_iff₀ hk2]
      linarith
    have ht_exp_sq : (ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 ≤ 4 / (k : ℝ) ^ 4 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg ht_pos.le (Real.exp_pos _).le) ht_exp_le 2
      calc (ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2
          ≤ (2 / (k : ℝ) ^ 2) ^ 2 := hsq
        _ = 4 / (k : ℝ) ^ 4 := by ring
    have hterm1 : |c * Real.sin ((k : ℝ) * ξ.1) * Real.exp (-((k : ℝ) ^ 2 * ξ.2))| ≤
        c * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos (Real.exp_pos _)]
      calc c * |Real.sin ((k : ℝ) * ξ.1)| * Real.exp (-((k : ℝ) ^ 2 * ξ.2))
          ≤ c * 1 * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by
            gcongr
            exact Real.abs_sin_le_one _
        _ = c * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by ring
    have hterm2 : |c ^ 2 * (k : ℝ) * Real.sin ((k : ℝ) * ξ.1) * Real.cos ((k : ℝ) * ξ.1) *
        (ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 *
        Real.exp (-((k : ℝ) ^ 2 * ξ.2))| ≤
        4 * c * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by
      have hrew2 : c ^ 2 * (k : ℝ) * Real.sin ((k : ℝ) * ξ.1) * Real.cos ((k : ℝ) * ξ.1) *
          (ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 *
          Real.exp (-((k : ℝ) ^ 2 * ξ.2)) =
          (c ^ 2 * (k : ℝ)) * (Real.sin ((k : ℝ) * ξ.1) * Real.cos ((k : ℝ) * ξ.1)) *
            ((ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2))) := by ring
      rw [hrew2, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg c) hk_pos.le),
        abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have hc2_le : c ^ 2 ≤ c := by nlinarith
      have hsc_le : |Real.sin ((k : ℝ) * ξ.1)| * |Real.cos ((k : ℝ) * ξ.1)| ≤ 1 := by
        calc |Real.sin ((k : ℝ) * ξ.1)| * |Real.cos ((k : ℝ) * ξ.1)|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
              (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      have hk_div : (k : ℝ) * (4 / (k : ℝ) ^ 4) ≤ 4 := by
        have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_one
        have heq : (k : ℝ) * (4 / (k : ℝ) ^ 4) = 4 / (k : ℝ) ^ 3 := by
          field_simp [hk_pos.ne']
        rw [heq]
        exact div_le_self (by norm_num) hk3
      calc c ^ 2 * (k : ℝ) * (|Real.sin ((k : ℝ) * ξ.1)| * |Real.cos ((k : ℝ) * ξ.1)|) *
              ((ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 *
                Real.exp (-((k : ℝ) ^ 2 * ξ.2)))
          ≤ c * (k : ℝ) * 1 * ((4 / (k : ℝ) ^ 4) * Real.exp (-((k : ℝ) ^ 2 * ξ.2))) := by
            gcongr
        _ = c * ((k : ℝ) * (4 / (k : ℝ) ^ 4)) * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by ring
        _ ≤ c * 4 * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by gcongr
        _ = 4 * c * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by ring
    have habs_sum : |c * Real.sin ((k : ℝ) * ξ.1) * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) +
        c ^ 2 * (k : ℝ) * Real.sin ((k : ℝ) * ξ.1) * Real.cos ((k : ℝ) * ξ.1) *
          (ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 *
          Real.exp (-((k : ℝ) ^ 2 * ξ.2))| ≤
        5 * c * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by
      calc _ ≤ |c * Real.sin ((k : ℝ) * ξ.1) * Real.exp (-((k : ℝ) ^ 2 * ξ.2))| +
              |c ^ 2 * (k : ℝ) * Real.sin ((k : ℝ) * ξ.1) * Real.cos ((k : ℝ) * ξ.1) *
                (ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2 / 2))) ^ 2 *
                Real.exp (-((k : ℝ) ^ 2 * ξ.2))| := abs_add_le _ _
        _ ≤ c * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) + 4 * c * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) :=
            add_le_add hterm1 hterm2
        _ = 5 * c * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
    rw [sq_abs] at hsq
    calc _ ≤ (5 * c * Real.exp (-((k : ℝ) ^ 2 * ξ.2))) ^ 2 := hsq
      _ = 25 * c ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * ξ.2) := by
          have hexp2 : Real.exp (-((k : ℝ) ^ 2 * ξ.2)) ^ 2 =
              Real.exp (-2 * (k : ℝ) ^ 2 * ξ.2) := by
            rw [sq, ← Real.exp_add]
            congr 1; ring
          calc (5 * c * Real.exp (-((k : ℝ) ^ 2 * ξ.2))) ^ 2
              = 25 * c ^ 2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2)) ^ 2 := by ring
            _ = 25 * c ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * ξ.2) := by rw [hexp2]
  have hint_le : ∫ ξ, fr ξ ∂(cylinderMeasure 0 Real.pi 0 1) ≤
      ∫ ξ, fu ξ ∂(cylinderMeasure 0 Real.pi 0 1) :=
    integral_mono_ae hfr_int hfu_int hpt
  have hfu_eval : ∫ ξ, fu ξ ∂(cylinderMeasure 0 Real.pi 0 1) ≤
      (5 * Real.sqrt Real.pi * c / (k : ℝ)) ^ 2 := by
    rw [cylinderMeasure_def, integral_prod fu hfu_int]
    have hinner : ∀ x : ℝ, ∫ t in Ioo (0 : ℝ) 1, fu (x, t) =
        25 * c ^ 2 * ((1 - Real.exp (-2 * (k : ℝ) ^ 2)) / (2 * (k : ℝ) ^ 2)) := by
      intro x
      dsimp only [fu]
      have heq : (fun t : ℝ ↦ 25 * c ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * t)) =
          fun t ↦ 25 * c ^ 2 * Real.exp (-(2 * (k : ℝ) ^ 2) * t) := by
        ext t
        congr 2
        ring
      rw [heq, integral_const_mul, integral_exp_neg_rate (2 * (k : ℝ) ^ 2) hk2_pos]
      have hexp_neg2 : Real.exp (-(2 * (k : ℝ) ^ 2)) = Real.exp (-2 * (k : ℝ) ^ 2) := by
        congr 1; ring
      rw [hexp_neg2]
    simp_rw [hinner]
    rw [integral_const]
    have hmeas_pi : (volume.restrict (Ioo 0 Real.pi)).real Set.univ = Real.pi := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [hmeas_pi, smul_eq_mul]
    have hexp_le :
        (1 - Real.exp (-2 * (k : ℝ) ^ 2)) / (2 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) ^ 2 := by
      have hexp_pos : 0 < Real.exp (-2 * (k : ℝ) ^ 2) := Real.exp_pos _
      rw [div_le_div_iff₀ hk2_pos (sq_pos_of_pos hk_pos)]
      nlinarith [sq_pos_of_pos hk_pos]
    have h1 : Real.pi *
        (25 * c ^ 2 * ((1 - Real.exp (-2 * (k : ℝ) ^ 2)) / (2 * (k : ℝ) ^ 2))) ≤
        Real.pi * (25 * c ^ 2 * (1 / (k : ℝ) ^ 2)) := by
      gcongr
    have hrhs_sq : (5 * Real.sqrt Real.pi * c / (k : ℝ)) ^ 2 =
        Real.pi * (25 * c ^ 2 * (1 / (k : ℝ) ^ 2)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      ring
    linarith
  calc Real.sqrt (∫ ξ, fr ξ ∂(cylinderMeasure 0 Real.pi 0 1))
      ≤ Real.sqrt ((5 * Real.sqrt Real.pi * c / (k : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (hint_le.trans hfu_eval)
    _ = 5 * Real.sqrt Real.pi * c / (k : ℝ) := Real.sqrt_sq (by positivity)

/-- **Refutation of the singular-time `H¹_x` stability claim down to `t = 0`**
(`paper_NCA.tex`, Appendix D, lines 1257–1270):
Even on the fixed cylinder `D = (0, π) × (0, 1)` at viscosity `ν = 1`, comparing `C²` fields `ψ`
against the exact solution `ψ̂ = 0` (`ε̂ = 0`) with identical homogeneous Dirichlet boundary and
initial conditions and uniform `C^{2,1}` norm at most `1` on `[0, π] × [0, 1]`, there exists NO
constant `K_{H¹}` satisfying
`‖∂_x((ψ - ψ̂) / (1 - exp(-t)))‖_{L²(D)} ≤ K_{H¹} (√ε(ψ) + √ε(ψ̂))` for all such `ψ`. -/
theorem not_singular_time_h1_stability_bound :
    ¬ ∃ K_H1 : ℝ, ∀ ψ : ℝ × ℝ → Fin 1 → ℝ,
      (∀ i, ContDiff ℝ 2 (fun ξ ↦ ψ ξ i)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ψ (0, t) 0 = 0 ∧ ψ (Real.pi, t) 0 = 0) →
      (∀ x ∈ Icc 0 Real.pi, ψ (x, 0) 0 = 0) →
      (∀ ξ ∈ Icc 0 Real.pi ×ˢ Icc (0 : ℝ) 1,
        |ψ ξ 0| ≤ 1 ∧ |timeDeriv ψ ξ 0| ≤ 1 ∧
          |spatialDeriv ψ ξ 0| ≤ 1 ∧ |spatialSecondDeriv ψ ξ 0| ≤ 1) →
      continuumL2Norm (cylinderMeasure 0 Real.pi 0 1)
          (fun ξ i ↦ spatialDeriv (fun p j ↦ ψ p j - (0 : ℝ)) ξ i / timeWeight ξ.2) ≤
        K_H1 * (Real.sqrt (burgersResidualEnergy 1 0 Real.pi 0 1 ψ) +
          Real.sqrt (burgersResidualEnergy 1 0 Real.pi 0 1
            (fun (_ : ℝ × ℝ) (_ : Fin 1) ↦ (0 : ℝ)))) := by
  rintro ⟨K_H1, hbound⟩
  let K : ℝ := max K_H1 0
  obtain ⟨m, hm⟩ := exists_nat_gt (5 * K * Real.sqrt 8)
  let k : ℕ := max m 2
  have hk2 : 2 ≤ k := le_max_right m 2
  have hk1 : 1 ≤ k := by omega
  have hk_gt : 5 * K * Real.sqrt 8 < (k : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let c : ℝ := ((k : ℝ) ^ 4)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hk1))
  let ψ : ℝ × ℝ → Fin 1 → ℝ := singularModeCounterexample k c
  have hreg : ∀ ξ ∈ Icc 0 Real.pi ×ˢ Icc (0 : ℝ) 1,
      |ψ ξ 0| ≤ 1 ∧ |timeDeriv ψ ξ 0| ≤ 1 ∧
        |spatialDeriv ψ ξ 0| ≤ 1 ∧ |spatialSecondDeriv ψ ξ 0| ≤ 1 := by
    intro ξ hξ
    have ht0 : 0 ≤ ξ.2 := hξ.2.1
    have ht1 : ξ.2 ≤ 1 := hξ.2.2
    have hexp1 : Real.exp (-((k : ℝ) ^ 2 * ξ.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk_sq4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk4_ge : 1 + (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
      nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 4)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [ψ]
      rw [singularModeCounterexample_apply, abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
        abs_of_nonneg ht0, abs_of_pos (Real.exp_pos _)]
      calc c * |Real.sin ((k : ℝ) * ξ.1)| * ξ.2 * Real.exp (-((k : ℝ) ^ 2 * ξ.2))
          ≤ 1 * 1 * 1 * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
        _ = 1 := by ring
    · dsimp only [ψ]
      rw [singularMode_timeDeriv_eq, abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (Real.exp_pos _)]
      have h1mk : |1 - (k : ℝ) ^ 2 * ξ.2| ≤ 1 + (k : ℝ) ^ 2 :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hck : c * (1 + (k : ℝ) ^ 2) ≤ 1 := by
        dsimp only [c]
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact hk4_ge
      calc c * |Real.sin ((k : ℝ) * ξ.1)| * |1 - (k : ℝ) ^ 2 * ξ.2| *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2))
          ≤ c * 1 * (1 + (k : ℝ) ^ 2) * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
        _ = c * (1 + (k : ℝ) ^ 2) := by ring
        _ ≤ 1 := hck
    · dsimp only [ψ]
      rw [singularMode_spatialDeriv_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
        abs_of_pos hk_pos, abs_of_nonneg ht0, abs_of_pos (Real.exp_pos _)]
      have hck : c * (k : ℝ) ≤ 1 := by
        dsimp only [c]
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith
      calc c * (k : ℝ) * |Real.cos ((k : ℝ) * ξ.1)| * ξ.2 *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2))
          ≤ (c * (k : ℝ)) * 1 * 1 * 1 := by
            gcongr
            exact Real.abs_cos_le_one _
        _ ≤ 1 := by linarith
    · dsimp only [ψ]
      rw [singularMode_spatialSecondDeriv_eq]
      have hrew : -c * (k : ℝ) ^ 2 * Real.sin ((k : ℝ) * ξ.1) * ξ.2 *
          Real.exp (-((k : ℝ) ^ 2 * ξ.2)) =
          -(c * (k : ℝ) ^ 2 * Real.sin ((k : ℝ) * ξ.1) * ξ.2 *
            Real.exp (-((k : ℝ) ^ 2 * ξ.2))) := by ring
      rw [hrew, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (sq_pos_of_pos hk_pos), abs_of_nonneg ht0, abs_of_pos (Real.exp_pos _)]
      have hck : c * (k : ℝ) ^ 2 ≤ 1 := by
        dsimp only [c]
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith
      calc c * (k : ℝ) ^ 2 * |Real.sin ((k : ℝ) * ξ.1)| * ξ.2 *
              Real.exp (-((k : ℝ) ^ 2 * ξ.2))
          ≤ (c * (k : ℝ) ^ 2) * 1 * 1 * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
        _ ≤ 1 := by linarith
  have hinst := hbound ψ (contDiff_singularModeCounterexample k c)
    (fun t _ ↦ ⟨singularModeCounterexample_zero_left k c t 0,
      singularModeCounterexample_pi_right k c t 0⟩)
    (fun x _ ↦ singularModeCounterexample_zero_time k c x 0) hreg
  have hsub0 : (fun p j ↦ ψ p j - (0 : ℝ)) = ψ := by ext p j; simp
  rw [hsub0, burgersResidualEnergy_zero, Real.sqrt_zero, add_zero] at hinst
  have hlow := singularModeCounterexample_quotient_dx_ge hk1 hc_pos.le
  have hup := singularModeCounterexample_residual_le hk1 hc_pos.le hc_le1
  have hK_ge : K_H1 ≤ K := le_max_left K_H1 0
  have hK_nn : 0 ≤ K := le_max_right K_H1 0
  have hcomb : Real.sqrt (Real.pi / 8) * c ≤ K * (5 * Real.sqrt Real.pi * c / (k : ℝ)) := by
    calc Real.sqrt (Real.pi / 8) * c
        ≤ continuumL2Norm (cylinderMeasure 0 Real.pi 0 1)
            (fun ξ i ↦ spatialDeriv ψ ξ i / timeWeight ξ.2) := hlow
      _ ≤ K_H1 * Real.sqrt (burgersResidualEnergy 1 0 Real.pi 0 1 ψ) := hinst
      _ ≤ K * Real.sqrt (burgersResidualEnergy 1 0 Real.pi 0 1 ψ) :=
          mul_le_mul_of_nonneg_right hK_ge (Real.sqrt_nonneg _)
      _ ≤ K * (5 * Real.sqrt Real.pi * c / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hup hK_nn
  have hsqrt_div : Real.sqrt (Real.pi / 8) = Real.sqrt Real.pi / Real.sqrt 8 :=
    Real.sqrt_div Real.pi_pos.le 8
  rw [hsqrt_div] at hcomb
  have hpi_c_pos : 0 < Real.sqrt Real.pi * c := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hc_pos
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hmul1 : (Real.sqrt Real.pi * c) * (k : ℝ) ≤
      (Real.sqrt Real.pi * c) * (5 * K * Real.sqrt 8) := by
    have hm := mul_le_mul_of_nonneg_right hcomb (mul_nonneg hsqrt8_pos.le hk_pos.le)
    have hlhs_eq : (Real.sqrt Real.pi / Real.sqrt 8 * c) * (Real.sqrt 8 * (k : ℝ)) =
        (Real.sqrt Real.pi * c) * (k : ℝ) := by
      field_simp [hsqrt8_pos.ne']
    have hrhs_eq : (K * (5 * Real.sqrt Real.pi * c / (k : ℝ))) * (Real.sqrt 8 * (k : ℝ)) =
        (Real.sqrt Real.pi * c) * (5 * K * Real.sqrt 8) := by
      field_simp [hk_pos.ne']
    linarith
  have hk_le : (k : ℝ) ≤ 5 * K * Real.sqrt 8 := le_of_mul_le_mul_left hmul1 hpi_c_pos
  linarith

end Papers.arxiv_2607_06348
