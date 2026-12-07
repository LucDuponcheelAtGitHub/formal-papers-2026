module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Alexandrov, "Duck hunting with
   quantum mechanics", arXiv:2608.00579 (v3), https://arxiv.org/abs/2608.00579v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.TranslationQuasimorphism
public import Papers.arxiv_2608_00579.Defs
public import Papers.arxiv_2608_00579.SchrodingerFloquet
public import Papers.arxiv_2608_00579.EllipticModuliAndDualities

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Variational Floquet Multiplier, Seed Calibration, Balance Law & Phase-Locking Persistence

This module resolves the dynamical variational identities and parameter-persistence results from
Sections 4.2–4.5 and Appendix A of `main.tex` (`arXiv:2608.00579v3`):

1. **Linearized torus flow & variational Floquet exponent** (`main.tex:498, 518, 563–565`):
   for `Y(t) = rsjTorusVec A B ω t φ₀` and `N(t) = Y(t) 0 ^ 2 + Y(t) 1 ^ 2`, differentiating
   `N` along the shifted torus flow gives
   `HasDerivAt N (-(Real.sin (rsjTorusFlow A B ω t φ₀) / ω) * N t) t`.
   Integrating via `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` proves:
   - `N(τ₁) / N(τ₀) = exp(-(1 / ω) * ∫_{τ₀}^{τ₁} sin(φ(s; φ₀)) ds)` (`main.tex:498, 518`),
   - along a periodic orbit (`φ(2π; φ₀) = φ₀ + 2π k`), the Poincaré multiplier satisfies
     `HasDerivAt (fun φ ↦ rsjTorusFlow A B ω (2π) φ) Λ φ₀` with
     `Λ = (N(2π))⁻¹ = exp((1 / ω) * ∫₀^{2π} sin(φ(s; φ₀)) ds) > 0`, whence
     `ω * log Λ = ∫₀^{2π} sin(φ(s; φ₀)) ds` (`eq:balance`, `main.tex:563–565`).
2. **Slow-curve Floquet exponent & periodic-orbit instanton balance law** (`main.tex:498, 561–575,
   585–587, 640–642`):
   evaluating `sin(±arccos(q(τ)))` gives `±rsjLeadingFloquetExp A B τ` (`2 √(f₋ f₊)`) when
   `|q(τ)| ≤ 1`; along any `2π`-periodic orbit `rsjTorusFlow A B ω (2π) φ₀ = φ₀ + 2π k`,
   partitioning `[τ₋, 2π - τ₋]` (`SFP`, budget `2 * S_inst`) or both `[τ₋, τ₊]` and
   `[2π - τ₊, 2π - τ₋]` (`2FP`, total budget `4 * S_inst`) decomposes `ω log Λ = S_+ - S_- + R_well`
   and establishes `eq:unstable-bank` cleanly with slow-manifold residual `δ_slow`.
3. **Phase-locking persistence** (`main.tex:761`): joint continuity of
   `(A, B) ↦ rsjHillDiscriminant`, openness of the hyperbolic gap domain
   `2 < |rsjHillDiscriminant A B ω|`, continuity of the Poincaré lift in `(A, B)`, and local
   constancy of `unitTranslationNumber (rsjPoincareLift A B ω)` and
   `Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0` on connected open gap subsets.

## Source correspondence

* `main.tex` (§4.2–§4.5 `eq:balance`, `eq:unstable-bank`,
  `eq:precision`, lines 498–575, 585–587, 640–642; Appendix A lines 760–762).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Matrix Matrix.Norms.Operator Real Topology
open Filter MeasureTheory intervalIntegral Set

/-! ### 1. Variational norm equation along `rsjTorusVec` and Floquet multiplier (`eq:balance`) -/

/-- Squared Euclidean norm `‖rsjTorusVec A B ω τ φ₀‖²` along the lifted torus trajectory. -/
def rsjTorusVecNormSq (A B ω τ φ₀ : ℝ) : ℝ :=
  rsjTorusVec A B ω τ φ₀ 0 ^ 2 + rsjTorusVec A B ω τ φ₀ 1 ^ 2

theorem rsjTorusVecNormSq_apply (A B ω τ φ₀ : ℝ) :
    rsjTorusVecNormSq A B ω τ φ₀ =
      rsjTorusVec A B ω τ φ₀ 0 ^ 2 + rsjTorusVec A B ω τ φ₀ 1 ^ 2 := by
  unfold rsjTorusVecNormSq; rfl

@[simp] theorem rsjTorusVecNormSq_zero (A B ω φ₀ : ℝ) :
    rsjTorusVecNormSq A B ω 0 φ₀ = 1 := by
  rw [rsjTorusVecNormSq_apply, rsjTorusVec_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
  exact Real.cos_sq_add_sin_sq (φ₀ / 2)

theorem rsjTorusVecNormSq_pos {A B ω : ℝ} (hω : ω ≠ 0) (τ φ₀ : ℝ) :
    0 < rsjTorusVecNormSq A B ω τ φ₀ := by
  have hr := (rsjTorusVec_eq_polar (A := A) (B := B) hω τ φ₀).1
  rw [Real.sqrt_pos] at hr
  exact hr

theorem continuous_rsjTorusVecNormSq (A B ω φ₀ : ℝ) :
    Continuous (fun τ ↦ rsjTorusVecNormSq A B ω τ φ₀) := by
  have hY : Continuous (fun τ ↦ rsjTorusVec A B ω τ φ₀) := by
    rw [show (fun τ ↦ rsjTorusVec A B ω τ φ₀) = fun τ ↦
      TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) τ *ᵥ
        ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] from
      funext fun τ ↦ rsjTorusVec_apply A B ω τ φ₀]
    exact (TauCeti.continuous_dysonSeriesLeft (continuous_rsjLinearMatrix A B ω)).matrix_mulVec
      continuous_const
  exact ((continuous_apply 0).comp hY).pow 2 |>.add (((continuous_apply 1).comp hY).pow 2)

private lemma hasDerivAt_rsjTorusVec_local (A B ω φ₀ τ : ℝ) :
    HasDerivAt (fun t ↦ rsjTorusVec A B ω t φ₀)
      (rsjLinearMatrix A B ω τ *ᵥ rsjTorusVec A B ω τ φ₀) τ := by
  simpa only [rsjTorusVec_apply] using TauCeti.hasDerivAt_dysonSeriesLeft_mulVec
    (continuous_rsjLinearMatrix A B ω) ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] τ

/-- Variational norm ODE along `rsjTorusFlow`:
`(d/dτ) ‖Y(τ)‖² = -(sin(φ(τ; φ₀)) / ω) * ‖Y(τ)‖²`, matching `μ(τ) = sin φ = ∂(-cos φ + q)/∂φ`. -/
theorem hasDerivAt_rsjTorusVecNormSq {A B ω : ℝ} (hω : ω ≠ 0) (τ φ₀ : ℝ) :
    HasDerivAt (fun t ↦ rsjTorusVecNormSq A B ω t φ₀)
      (-(Real.sin (rsjTorusFlow A B ω τ φ₀) / ω) * rsjTorusVecNormSq A B ω τ φ₀) τ := by
  have ⟨h0, h1⟩ := rsjLinearODE_iff_components.mp
    ((hasDerivAt_rsjTorusVec_local A B ω φ₀ τ).hasDerivWithinAt (s := univ))
  rw [hasDerivWithinAt_univ] at h0 h1
  have hd : HasDerivAt (fun t ↦ rsjTorusVecNormSq A B ω t φ₀)
      (2 * rsjTorusVec A B ω τ φ₀ 0 * (rsjFPlus A B τ / ω * rsjTorusVec A B ω τ φ₀ 1) +
        2 * rsjTorusVec A B ω τ φ₀ 1 * (rsjFMinus A B τ / ω * rsjTorusVec A B ω τ φ₀ 0)) τ := by
    refine ((h0.mul h0).add (h1.mul h1)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      |>.congr_deriv (by ring)
    simp only [Pi.add_apply, Pi.mul_apply, rsjTorusVecNormSq_apply, sq]
  refine hd.congr_deriv ?_
  obtain ⟨hr_pos, hY0, hY1⟩ := rsjTorusVec_eq_polar (A := A) (B := B) hω τ φ₀
  set N := rsjTorusVecNormSq A B ω τ φ₀
  have hN_nonneg : 0 ≤ N := (rsjTorusVecNormSq_pos hω τ φ₀).le
  have hN_sq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_nonneg
  have hsin : Real.sin (rsjTorusFlow A B ω τ φ₀) =
      2 * Real.sin (rsjTorusFlow A B ω τ φ₀ / 2) * Real.cos (rsjTorusFlow A B ω τ φ₀ / 2) := by
    conv_lhs => rw [show rsjTorusFlow A B ω τ φ₀ = 2 * (rsjTorusFlow A B ω τ φ₀ / 2) by ring]
    exact Real.sin_two_mul _
  have hsum : rsjFPlus A B τ + rsjFMinus A B τ = 1 := rsjFPlus_add_rsjFMinus A B τ
  change 2 * rsjTorusVec A B ω τ φ₀ 0 * (rsjFPlus A B τ / ω * rsjTorusVec A B ω τ φ₀ 1) +
      2 * rsjTorusVec A B ω τ φ₀ 1 * (rsjFMinus A B τ / ω * rsjTorusVec A B ω τ φ₀ 0) =
    -(Real.sin (rsjTorusFlow A B ω τ φ₀) / ω) * N
  rw [show rsjTorusVec A B ω τ φ₀ 0 = Real.sqrt N * Real.cos (rsjTorusFlow A B ω τ φ₀ / 2) from hY0,
    show rsjTorusVec A B ω τ φ₀ 1 = -Real.sqrt N * Real.sin (rsjTorusFlow A B ω τ φ₀ / 2) from hY1,
    hsin]
  have hfm : rsjFMinus A B τ = 1 - rsjFPlus A B τ := by linarith
  rw [hfm]
  field_simp [hω]
  rw [hN_sq]
  ring

/-- Integrated variational norm along `rsjTorusFlow`:
`‖Y(τ)‖² = exp(-(1 / ω) * ∫₀^τ sin(φ(s; φ₀)) ds)` (`main.tex:498, 518`). -/
theorem rsjTorusVecNormSq_eq_exp {A B ω : ℝ} (hω : ω ≠ 0) (τ φ₀ : ℝ) :
    rsjTorusVecNormSq A B ω τ φ₀ =
      Real.exp (-(1 / ω) * ∫ s in (0 : ℝ)..τ, Real.sin (rsjTorusFlow A B ω s φ₀)) := by
  let a : ℝ → ℝ := fun t ↦ -(Real.sin (rsjTorusFlow A B ω t φ₀) / ω)
  have hflow_cont : Continuous (fun t ↦ rsjTorusFlow A B ω t φ₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_rsjTorusFlow hω t φ₀).continuousAt
  have ha_cont : Continuous a := (Real.continuous_sin.comp hflow_cont).div_const ω |>.neg
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
    ha_cont.continuousOn (fun t _ ↦ (hasDerivAt_rsjTorusVecNormSq hω t φ₀).hasDerivWithinAt)
    (mem_univ 0) (mem_univ τ)
  rw [rsjTorusVecNormSq_zero, smul_eq_mul, mul_one] at hsol
  rw [hsol]
  congr 1
  have hint_eq : ∫ t in (0 : ℝ)..τ, a t =
      -(1 / ω) * ∫ s in (0 : ℝ)..τ, Real.sin (rsjTorusFlow A B ω s φ₀) := by
    have hfn : a = fun t ↦ -(1 / ω) * Real.sin (rsjTorusFlow A B ω t φ₀) := by
      ext t; dsimp [a]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  exact hint_eq

/-- Ratio of squared variational norms between two times `τ_L` and `τ_*` (`main.tex:498, 518`):
`‖Y(τ_L)‖² / ‖Y(τ_*)‖² = exp((1 / ω) * ∫_{τ_L}^{τ_*} sin(φ(s; φ₀)) ds)` and exact seed-calibration
cancellation. -/
theorem rsjTorusVariational_ratio_eq_exp {A B ω : ℝ} (hω : ω ≠ 0) (τL τStar φ₀ : ℝ) :
    let Δ₀ := Real.exp (-(1 / ω) * ∫ s in τL..τStar, Real.sin (rsjTorusFlow A B ω s φ₀))
    let amp := rsjTorusVecNormSq A B ω τL φ₀ / rsjTorusVecNormSq A B ω τStar φ₀
    amp = Real.exp ((1 / ω) * ∫ s in τL..τStar, Real.sin (rsjTorusFlow A B ω s φ₀)) ∧
      Δ₀ * amp = 1 := by
  intro Δ₀ amp
  have hflow_cont : Continuous (fun t ↦ rsjTorusFlow A B ω t φ₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_rsjTorusFlow hω t φ₀).continuousAt
  have hsin_cont : Continuous (fun t ↦ Real.sin (rsjTorusFlow A B ω t φ₀)) :=
    Real.continuous_sin.comp hflow_cont
  have hsplit : (∫ s in (0 : ℝ)..τStar, Real.sin (rsjTorusFlow A B ω s φ₀)) -
      (∫ s in (0 : ℝ)..τL, Real.sin (rsjTorusFlow A B ω s φ₀)) =
      ∫ s in τL..τStar, Real.sin (rsjTorusFlow A B ω s φ₀) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hsin_cont.intervalIntegrable (0 : ℝ) τL) (hsin_cont.intervalIntegrable τL τStar)
    linarith
  have hamp : amp =
      Real.exp ((1 / ω) * ∫ s in τL..τStar, Real.sin (rsjTorusFlow A B ω s φ₀)) := by
    dsimp [amp]
    rw [rsjTorusVecNormSq_eq_exp hω τL φ₀, rsjTorusVecNormSq_eq_exp hω τStar φ₀,
      ← Real.exp_sub, ← hsplit]
    congr 1; ring
  have hmul : Δ₀ * amp = 1 := by
    dsimp [Δ₀]
    rw [hamp, ← Real.exp_add, show -(1 / ω) * _ + (1 / ω) * _ = 0 by ring, Real.exp_zero]
  exact ⟨hamp, hmul⟩

private lemma rsjLeadingFloquetExp_eq_sqrt (A B τ : ℝ) :
    rsjLeadingFloquetExp A B τ = Real.sqrt (1 - rsjForce A B τ ^ 2) := by
  rw [rsjLeadingFloquetExp_def, ← rsjActionIntegrand_def, rsjActionIntegrand_eq_sqrt,
    rsjForce_apply]

/-- Slow-curve instantaneous Floquet exponent identity (`main.tex:309, 463–464, 563`):
`sin(arccos(q(τ))) = √(1 - q(τ)²) = rsjLeadingFloquetExp A B τ` (matching identically by Real.sqrt
convention off `|q(τ)| ≤ 1`). -/
theorem sin_arccos_rsjForce_eq_leadingFloquetExp (A B τ : ℝ) :
    Real.sin (Real.arccos (rsjForce A B τ)) = rsjLeadingFloquetExp A B τ := by
  rw [Real.sin_arccos, rsjLeadingFloquetExp_eq_sqrt]

/-- **Exact variational Floquet multiplier formula** (`eq:balance`, `main.tex:561–566`):
for any `ω ≠ 0` and any initial angle `φ₀`, the Poincaré derivative
`Λ := ∂(rsjTorusFlow A B ω (2π) φ) / ∂φ |_{φ₀}` satisfies
1. `HasDerivAt (fun φ ↦ rsjTorusFlow A B ω (2 * π) φ) Λ φ₀` with
   `Λ = Real.exp ((1 / ω) * ∫ s in (0 : ℝ)..2 * π, Real.sin (rsjTorusFlow A B ω s φ₀)) > 0`,
2. `ω * Real.log Λ = ∫ s in (0 : ℝ)..2 * π, Real.sin (rsjTorusFlow A B ω s φ₀)`. -/
theorem rsjTorusFlow_floquetMultiplier_eq {A B ω : ℝ} (hω : ω ≠ 0) (φ₀ : ℝ) :
    let Λ := Real.exp ((1 / ω) * ∫ s in (0 : ℝ)..2 * π, Real.sin (rsjTorusFlow A B ω s φ₀))
    0 < Λ ∧
      HasDerivAt (fun φ ↦ rsjTorusFlow A B ω (2 * π) φ) Λ φ₀ ∧
      ω * Real.log Λ = ∫ s in (0 : ℝ)..2 * π, Real.sin (rsjTorusFlow A B ω s φ₀) := by
  intro Λ
  have hnorm := rsjTorusVecNormSq_eq_exp (A := A) (B := B) hω (2 * π) φ₀
  have hinv : 1 / rsjTorusVecNormSq A B ω (2 * π) φ₀ = Λ := by
    rw [hnorm, one_div, ← Real.exp_neg]
    dsimp [Λ]; congr 1; ring
  have hd : HasDerivAt (fun φ ↦ rsjTorusFlow A B ω (2 * π) φ) Λ φ₀ := by
    rw [← hinv]
    simpa [rsjTorusVecNormSq_apply] using hasDerivAt_rsjTorusFlow_init hω (2 * π) φ₀
  have hlog : ω * Real.log Λ = ∫ s in (0 : ℝ)..2 * π, Real.sin (rsjTorusFlow A B ω s φ₀) := by
    dsimp [Λ]; rw [Real.log_exp]; field_simp [hω]
  exact ⟨Real.exp_pos _, hd, hlog⟩

/-- **Exact single-lens SFP periodic-orbit action balance law** (`eq:balance`, `eq:unstable-bank`,
`main.tex:561–575, 586–587`):
in the `A > 0, B > 0` single-fold regime (`IsSingleFoldRegime A B`, `0 < ω`), along any
`2π`-periodic orbit `rsjTorusFlow A B ω (2π) φ₀ = φ₀ + 2π k` of the shifted torus flow:
1. The Poincaré map fixes `(φ₀ / (2π) : UnitAddCircle)`, locking
   `unitTranslationNumber (rsjPoincareLift A B ω) = k` and
   `Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0`;
2. The unique real lens `[τ₋, 2π - τ₋]` carries total slow-manifold instanton budget
   `2 * S_inst = 2 * ∫_{τ₋}^π √(1 - (B + A cos τ)²) dτ = ∫_{τ₋}^{2π - τ₋} μ₀(τ) dτ > 0`;
3. Splitting the lens `[τ₋, 2π - τ₋]` at `τ_* ∈ [τ₋, 2π - τ₋]` (`τ₋ ≤ τ_* ≤ 2π - τ₋`) into the
   unstable-branch tracking segment `[τ₋, τ_*]` (`S_+`) and stable-branch segment `[τ_*, 2π - τ₋]`
   (`S_-`), with running-well complement `R_well` and slow-manifold remainder `δ_slow`:
   - `ω * Real.log Λ = S_+ - S_- + R_well` (`eq:balance`),
   - `S_+ = S_inst + (ω * Real.log Λ - R_well + δ_slow) / 2` (`eq:unstable-bank`),
   - `S_- = S_inst - (ω * Real.log Λ - R_well - δ_slow) / 2`,
   - `S_+ / (2 * S_inst) = (1 + (ω * Real.log Λ - R_well + δ_slow) / (2 * S_inst)) / 2`.
And in the ideal balanced limit (`R_well = 0` and `δ_slow = 0`), `S_+ = S_inst + ω log Λ / 2`,
`Λ = 1 ↔ S_+ = S_- = S_inst`, and `Λ ≤ 1 → S_+ ≤ S_inst`. -/
theorem rsjSFP_periodic_balance_law {A B ω φ₀ τStar : ℝ} {k : ℤ}
    (hAp : 0 < A) (hB : 0 < B) (hS : IsSingleFoldRegime A B) (hω : 0 < ω)
    (hper : rsjTorusFlow A B ω (2 * π) φ₀ = φ₀ + 2 * π * (k : ℝ))
    (hτStar : τStar ∈ Icc (rsjFoldMinus A B) (2 * π - rsjFoldMinus A B)) :
    let τm := rsjFoldMinus A B
    let Λ := Real.exp ((1 / ω) * ∫ s in (0 : ℝ)..2 * π, Real.sin (rsjTorusFlow A B ω s φ₀))
    let S_inst := ∫ τ in τm..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)
    let S_plus := ∫ s in τm..τStar, Real.sin (rsjTorusFlow A B ω s φ₀)
    let S_minus := -∫ s in τStar..(2 * π - τm), Real.sin (rsjTorusFlow A B ω s φ₀)
    let R_well :=
      (∫ s in (0 : ℝ)..τm, Real.sin (rsjTorusFlow A B ω s φ₀)) +
        (∫ s in (2 * π - τm)..(2 * π), Real.sin (rsjTorusFlow A B ω s φ₀))
    let δ_slow := S_plus + S_minus - 2 * S_inst
    rsjPoincareMap A B ω ((φ₀ / (2 * π) : ℝ) : UnitAddCircle) =
        ((φ₀ / (2 * π) : ℝ) : UnitAddCircle) ∧
      CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = k ∧
      Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0 ∧
      0 < τm ∧ τm ≤ τStar ∧ τStar ≤ 2 * π - τm ∧ τm < π ∧ π < 2 * π - τm ∧
      2 * π - τm < 2 * π ∧
      0 < S_inst ∧ 0 < Λ ∧
      2 * S_inst = ∫ τ in τm..(2 * π - τm), rsjLeadingFloquetExp A B τ ∧
      HasDerivAt (fun φ ↦ rsjTorusFlow A B ω (2 * π) φ) Λ φ₀ ∧
      ω * Real.log Λ = S_plus - S_minus + R_well ∧
      S_plus = S_inst + (ω * Real.log Λ - R_well + δ_slow) / 2 ∧
      S_minus = S_inst - (ω * Real.log Λ - R_well - δ_slow) / 2 ∧
      S_plus / (2 * S_inst) = (1 + (ω * Real.log Λ - R_well + δ_slow) / (2 * S_inst)) / 2 ∧
      (R_well = 0 → δ_slow = 0 →
        S_plus = S_inst + ω * Real.log Λ / 2 ∧
        (Λ = 1 ↔ S_plus = S_inst ∧ S_minus = S_inst) ∧
        (Λ ≤ 1 → S_plus ≤ S_inst)) := by
  intro τm Λ S_inst S_plus S_minus R_well δ_slow
  have hlift_fix :
      (rsjPoincareLift A B ω : CircleDeg1Lift) (φ₀ / (2 * π)) = φ₀ / (2 * π) + k := by
    rw [rsjPoincareLift_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne', hper, add_div,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hpoinc_fix : rsjPoincareMap A B ω ((φ₀ / (2 * π) : ℝ) : UnitAddCircle) =
      ((φ₀ / (2 * π) : ℝ) : UnitAddCircle) := by
    rw [rsjPoincareMap_coe, hlift_fix]
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨k, by ring⟩
  have hτ_int : CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = k :=
    CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int ⟨φ₀ / (2 * π), hlift_fix⟩
  have hrot_zero : Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0 := by
    rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo, hτ_int,
      Int.fract_intCast]
  obtain ⟨_, hA1B, _, hd0, h1BA⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hm_abs : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]
    exact (sfp_posA_posB_ineqs hAp hB hS).1
  have hm_lt := abs_lt.mp hm_abs
  have h0m : 0 < τm := by dsimp only [τm]; rw [rsjFoldMinus_def]; exact Real.arccos_pos.mpr hm_lt.2
  have hmπ : τm < π := by
    dsimp only [τm]; rw [rsjFoldMinus_def]; exact Real.arccos_lt_pi.mpr hm_lt.1
  have hS_pos : 0 < S_inst := by
    dsimp only [S_inst, τm]
    refine intervalIntegral.integral_pos hmπ (Continuous.continuousOn (by fun_prop))
      (fun τ _ ↦ Real.sqrt_nonneg _) ?_
    refine ⟨π, ⟨hmπ.le, le_rfl⟩, Real.sqrt_pos.mpr ?_⟩
    rw [Real.cos_pi]
    nlinarith
  have h2S_eq : 2 * S_inst = ∫ τ in τm..(2 * π - τm), rsjLeadingFloquetExp A B τ := by
    have hcont : Continuous (fun τ ↦ rsjLeadingFloquetExp A B τ) := by
      simp_rw [rsjLeadingFloquetExp_eq_sqrt, rsjForce_apply]; fun_prop
    have h1 : S_inst = ∫ τ in τm..π, rsjLeadingFloquetExp A B τ :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [rsjLeadingFloquetExp_eq_sqrt, rsjForce_apply]
    have h2 : S_inst = ∫ τ in π..(2 * π - τm), rsjLeadingFloquetExp A B τ := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun τ ↦ rsjLeadingFloquetExp A B τ) (2 * π) (a := τm) (b := π)
      rw [show 2 * π - π = π by ring] at hcomp
      calc S_inst = ∫ τ in τm..π, rsjLeadingFloquetExp A B (2 * π - τ) := by
            rw [h1]
            refine intervalIntegral.integral_congr fun τ _ ↦ ?_
            rw [rsjLeadingFloquetExp_eq_sqrt, rsjLeadingFloquetExp_eq_sqrt,
              rsjForce_apply, rsjForce_apply, Real.cos_two_pi_sub]
        _ = ∫ τ in π..(2 * π - τm), rsjLeadingFloquetExp A B τ := hcomp
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) τm π)
      (hcont.intervalIntegrable (μ := volume) π (2 * π - τm))
    linarith
  obtain ⟨hΛ_pos, hdΛ, hlog⟩ := rsjTorusFlow_floquetMultiplier_eq (A := A) (B := B) hω.ne' φ₀
  have hflow_cont : Continuous (fun s ↦ rsjTorusFlow A B ω s φ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_rsjTorusFlow hω.ne' s φ₀).continuousAt
  have hsin_int : ∀ a b : ℝ,
      IntervalIntegrable (fun s ↦ Real.sin (rsjTorusFlow A B ω s φ₀)) volume a b :=
    fun a b ↦ (Real.continuous_sin.comp hflow_cont).intervalIntegrable a b
  have h01 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 τm) (hsin_int τm τStar)
  have h02 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 τStar)
    (hsin_int τStar (2 * π - τm))
  have h03 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 (2 * π - τm))
    (hsin_int (2 * π - τm) (2 * π))
  have hbal : ω * Real.log Λ = S_plus - S_minus + R_well := by
    dsimp [S_plus, S_minus, R_well] at *; linarith
  have hSp : S_plus = S_inst + (ω * Real.log Λ - R_well + δ_slow) / 2 := by
    dsimp [δ_slow]; linarith
  have hSm : S_minus = S_inst - (ω * Real.log Λ - R_well - δ_slow) / 2 := by
    dsimp [δ_slow]; linarith
  have hfrac : S_plus / (2 * S_inst) =
      (1 + (ω * Real.log Λ - R_well + δ_slow) / (2 * S_inst)) / 2 := by
    rw [hSp]
    field_simp [hS_pos.ne']
  refine ⟨hpoinc_fix, hτ_int, hrot_zero, h0m, hτStar.1, hτStar.2, hmπ, by linarith, by linarith,
    hS_pos, hΛ_pos, h2S_eq, hdΛ, hbal, hSp, hSm, hfrac, fun hR hδ ↦ ?_⟩
  have hSp0 : S_plus = S_inst + ω * Real.log Λ / 2 := by rw [hR, hδ] at hSp; linarith
  have hSm0 : S_minus = S_inst - ω * Real.log Λ / 2 := by rw [hR, hδ] at hSm; linarith
  refine ⟨hSp0, ?_, ?_⟩
  · constructor
    · intro hΛ1; rw [hΛ1, Real.log_one, mul_zero] at hSp0 hSm0; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hSp_eq, hSm_eq⟩
      have hmul0 : ω * Real.log Λ = 0 := by linarith
      have hlog0 : Real.log Λ = 0 := (mul_eq_zero.mp hmul0).resolve_left hω.ne'
      rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
      · exact absurd h0 hΛ_pos.ne'
      · exact h1
      · linarith
  · intro hΛ1
    have hlog_np : Real.log Λ ≤ 0 := Real.log_nonpos hΛ_pos.le hΛ1
    nlinarith

/-- **Exact two-lens `2FP` periodic-orbit action balance law** (`eq:balance`, `eq:unstable-bank`,
`main.tex:561–575, 585–586`):
in the positive-`A` `2FP` regime (`1 + |B| < A`, `0 < ω`), along any `2π`-periodic orbit
`rsjTorusFlow A B ω (2π) φ₀ = φ₀ + 2π k`, the Poincaré map fixes `(φ₀ / (2π) : UnitAddCircle)`
with `unitTranslationNumber = k` and `circleRotationNumber = 0`, and the two real lenses
`[τ₋, τ₊]` and `[2π - τ₊, 2π - τ₋]` each have slow-manifold instanton budget
`2 * S_inst = rsjBetaIntegral A B > 0` (total two-lens budget `4 * S_inst`, `main.tex:585–586`).
Splitting both lenses via partition times `τ₁ ∈ [τ₋, τ₊]` and `τ₂ ∈ [2π - τ₊, 2π - τ₋]` into
unstable-branch segments (`S_plus_1 + S_plus_2 = S_plus`) and stable-branch segments
(`S_minus_1 + S_minus_2 = S_minus`), with `R_well` denoting the running-well complement over
`[0, τ₋] ∪ [τ₊, 2π - τ₊] ∪ [2π - τ₋, 2π]` and `δ_slow := S_plus + S_minus - 4 * S_inst`:
- `ω * Real.log Λ = S_plus - S_minus + R_well`,
- `S_plus = 2 * S_inst + (ω * Real.log Λ - R_well + δ_slow) / 2`,
- `S_minus = 2 * S_inst - (ω * Real.log Λ - R_well - δ_slow) / 2`,
- and when `R_well = 0` and `δ_slow = 0`, `S_plus = 2 * S_inst + ω * Real.log Λ / 2` and
  `Λ = 1 ↔ S_plus = 2 * S_inst ∧ S_minus = 2 * S_inst`. -/
theorem rsj2FP_balance_law {A B ω φ₀ τ₁ τ₂ : ℝ} {k : ℤ}
    (hA : 1 + |B| < A) (hω : 0 < ω)
    (hper : rsjTorusFlow A B ω (2 * π) φ₀ = φ₀ + 2 * π * (k : ℝ))
    (hτ1 : τ₁ ∈ Icc (rsjFoldMinus A B) (rsjFoldPlus A B))
    (hτ2 : τ₂ ∈ Icc (2 * π - rsjFoldPlus A B) (2 * π - rsjFoldMinus A B)) :
    let τm := rsjFoldMinus A B
    let τp := rsjFoldPlus A B
    let Λ := Real.exp ((1 / ω) * ∫ s in (0 : ℝ)..2 * π, Real.sin (rsjTorusFlow A B ω s φ₀))
    let S_plus :=
      (∫ s in τm..τ₁, Real.sin (rsjTorusFlow A B ω s φ₀)) +
        (∫ s in (2 * π - τp)..τ₂, Real.sin (rsjTorusFlow A B ω s φ₀))
    let S_minus :=
      -(∫ s in τ₁..τp, Real.sin (rsjTorusFlow A B ω s φ₀)) -
        (∫ s in τ₂..(2 * π - τm), Real.sin (rsjTorusFlow A B ω s φ₀))
    let R_well :=
      (∫ s in (0 : ℝ)..τm, Real.sin (rsjTorusFlow A B ω s φ₀)) +
        (∫ s in τp..(2 * π - τp), Real.sin (rsjTorusFlow A B ω s φ₀)) +
        (∫ s in (2 * π - τm)..(2 * π), Real.sin (rsjTorusFlow A B ω s φ₀))
    let S_inst := rsjBetaIntegral A B / 2
    let δ_slow := S_plus + S_minus - 4 * S_inst
    rsjPoincareMap A B ω ((φ₀ / (2 * π) : ℝ) : UnitAddCircle) =
        ((φ₀ / (2 * π) : ℝ) : UnitAddCircle) ∧
      CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = k ∧
      Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0 ∧
      0 < τm ∧ τm ≤ τ₁ ∧ τ₁ ≤ τp ∧ τm < τp ∧ τp < 2 * π - τp ∧
      2 * π - τp ≤ τ₂ ∧ τ₂ ≤ 2 * π - τm ∧ 2 * π - τp < 2 * π - τm ∧ 2 * π - τm < 2 * π ∧
      0 < S_inst ∧ 0 < Λ ∧
      HasDerivAt (fun φ ↦ rsjTorusFlow A B ω (2 * π) φ) Λ φ₀ ∧
      2 * S_inst = ∫ τ in τm..τp, rsjLeadingFloquetExp A B τ ∧
      2 * S_inst = ∫ τ in (2 * π - τp)..(2 * π - τm), rsjLeadingFloquetExp A B τ ∧
      ω * Real.log Λ = S_plus - S_minus + R_well ∧
      S_plus = 2 * S_inst + (ω * Real.log Λ - R_well + δ_slow) / 2 ∧
      S_minus = 2 * S_inst - (ω * Real.log Λ - R_well - δ_slow) / 2 ∧
      (R_well = 0 → δ_slow = 0 →
        S_plus = 2 * S_inst + ω * Real.log Λ / 2 ∧
        (Λ = 1 ↔ S_plus = 2 * S_inst ∧ S_minus = 2 * S_inst) ∧
        (Λ ≤ 1 → S_plus ≤ 2 * S_inst)) := by
  intro τm τp Λ S_plus S_minus R_well S_inst δ_slow
  have hlift_fix :
      (rsjPoincareLift A B ω : CircleDeg1Lift) (φ₀ / (2 * π)) = φ₀ / (2 * π) + k := by
    rw [rsjPoincareLift_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne', hper, add_div,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hpoinc_fix : rsjPoincareMap A B ω ((φ₀ / (2 * π) : ℝ) : UnitAddCircle) =
      ((φ₀ / (2 * π) : ℝ) : UnitAddCircle) := by
    rw [rsjPoincareMap_coe, hlift_fix]
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨k, by ring⟩
  have hτ_int : CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = k :=
    CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int ⟨φ₀ / (2 * π), hlift_fix⟩
  have hrot_zero : Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0 := by
    rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo, hτ_int,
      Int.fract_intCast]
  have hord := twoFold_ordering hA
  have hS_pos : 0 < S_inst := by
    dsimp only [S_inst]
    rw [rsjBetaIntegral_def]
    refine div_pos (intervalIntegral.integral_pos hord.2.1 ?_ (fun τ _ ↦ Real.sqrt_nonneg _) ?_)
      two_pos
    · exact (Continuous.sqrt (by fun_prop)).continuousOn
    · let τmid : ℝ := (τm + τp) / 2
      have hmem : τmid ∈ Set.Icc τm τp :=
        ⟨by dsimp [τmid]; linarith [hord.2.1], by dsimp [τmid]; linarith [hord.2.1]⟩
      have hfm : 0 < rsjFMinus A B τmid := twoFold_fMinus_pos_on_Ioi hA
        (by dsimp [τmid, τm, τp]; linarith [hord.2.1])
        (by dsimp [τmid, τm, τp]; linarith [hord.2.1, hord.2.2])
      have hfp : 0 < rsjFPlus A B τmid := twoFold_fPlus_pos_on_Icc hA
        (by dsimp [τmid, τm, τp]; linarith [hord.1, hord.2.1])
        (by dsimp [τmid, τm, τp]; linarith [hord.2.1])
      refine ⟨τmid, hmem, Real.sqrt_pos.mpr ?_⟩
      have hV : 0 < rsjFMinus A B τmid * rsjFPlus A B τmid := mul_pos hfm hfp
      rw [rsjFPlus_mul_rsjFMinus, rsjForce_apply] at hV
      linarith
  obtain ⟨hΛ_pos, hdΛ, hlog⟩ := rsjTorusFlow_floquetMultiplier_eq (A := A) (B := B) hω.ne' φ₀
  have hflow_cont : Continuous (fun s ↦ rsjTorusFlow A B ω s φ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_rsjTorusFlow hω.ne' s φ₀).continuousAt
  have hsin_int : ∀ a b : ℝ,
      IntervalIntegrable (fun s ↦ Real.sin (rsjTorusFlow A B ω s φ₀)) volume a b :=
    fun a b ↦ (Real.continuous_sin.comp hflow_cont).intervalIntegrable a b
  have h01 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 τm) (hsin_int τm τ₁)
  have h02 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 τ₁) (hsin_int τ₁ τp)
  have h03 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 τp)
    (hsin_int τp (2 * π - τp))
  have h04 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 (2 * π - τp))
    (hsin_int (2 * π - τp) τ₂)
  have h05 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 τ₂)
    (hsin_int τ₂ (2 * π - τm))
  have h06 := intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 (2 * π - τm))
    (hsin_int (2 * π - τm) (2 * π))
  have hsplit : ω * Real.log Λ = S_plus - S_minus + R_well := by
    dsimp [S_plus, S_minus, R_well] at *; linarith
  have hS_upper : 2 * S_inst = ∫ τ in τm..τp, rsjLeadingFloquetExp A B τ := by
    dsimp [S_inst, τm, τp]
    rw [show 2 * (rsjBetaIntegral A B / 2) = rsjBetaIntegral A B by ring, rsjBetaIntegral_def]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [rsjLeadingFloquetExp_eq_sqrt, rsjForce_apply]
  have hS_lower : 2 * S_inst = ∫ τ in (2 * π - τp)..(2 * π - τm), rsjLeadingFloquetExp A B τ := by
    rw [hS_upper]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun τ ↦ rsjLeadingFloquetExp A B τ)
      (2 * π) (a := τm) (b := τp)
    calc ∫ τ in τm..τp, rsjLeadingFloquetExp A B τ
        = ∫ τ in τm..τp, rsjLeadingFloquetExp A B (2 * π - τ) := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [rsjLeadingFloquetExp_eq_sqrt, rsjLeadingFloquetExp_eq_sqrt,
            rsjForce_apply, rsjForce_apply, Real.cos_two_pi_sub]
      _ = ∫ τ in (2 * π - τp)..(2 * π - τm), rsjLeadingFloquetExp A B τ := hcomp
  have hSp : S_plus = 2 * S_inst + (ω * Real.log Λ - R_well + δ_slow) / 2 := by
    dsimp [δ_slow]; linarith
  have hSm : S_minus = 2 * S_inst - (ω * Real.log Λ - R_well - δ_slow) / 2 := by
    dsimp [δ_slow]; linarith
  refine ⟨hpoinc_fix, hτ_int, hrot_zero, hord.1, hτ1.1, hτ1.2, hord.2.1, by linarith [hord.2.2],
    hτ2.1, hτ2.2, by linarith [hord.2.1], by linarith [hord.1],
    hS_pos, hΛ_pos, hdΛ, hS_upper, hS_lower, hsplit, hSp, hSm, fun hR hδ ↦ ?_⟩
  have hSp0 : S_plus = 2 * S_inst + ω * Real.log Λ / 2 := by rw [hR, hδ] at hSp; linarith
  have hSm0 : S_minus = 2 * S_inst - ω * Real.log Λ / 2 := by rw [hR, hδ] at hSm; linarith
  refine ⟨hSp0, ?_, ?_⟩
  · constructor
    · intro hΛ1; rw [hΛ1, Real.log_one, mul_zero] at hSp0 hSm0; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hSp_eq, hSm_eq⟩
      have hmul0 : ω * Real.log Λ = 0 := by linarith
      have hlog0 : Real.log Λ = 0 := (mul_eq_zero.mp hmul0).resolve_left hω.ne'
      rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
      · exact absurd h0 hΛ_pos.ne'
      · exact h1
      · linarith
  · intro hΛ1
    have hlog_np : Real.log Λ ≤ 0 := Real.log_nonpos hΛ_pos.le hΛ1
    nlinarith

/-- Concrete `eq:precision` & seed-calibration theorem (`main.tex:498, 518–524`):
for `ω ≠ 0` (here `0 < ω`), `[τ_L, τ_*] ⊆ [rsjFoldMinus A B, rsjFoldPlus A B]` with canard
fraction `ζ ∈ [0, 1]`, and `τ_* = τ_L + ζ * (τ_R - τ_L)`:
1. The exact variational contraction factor `Δ₀` cancels the linearized forward amplification
   `‖Y(τ_L)‖² / ‖Y(τ_*)‖²` along `rsjTorusFlow`: `Δ₀ * amp = 1`;
2. The banked unstable-branch action `S(ζ) = ∫_{τ_L}^{τ_*} sin(arccos(q(τ))) dτ` is bounded
   between `0` and the full instanton budget `2 * S_inst = rsjBetaIntegral A B`. -/
theorem rsjSeedCalibration_envelope {A B ω ζ τL τR : ℝ} (hω : 0 < ω)
    (hζ : ζ ∈ Icc 0 1) (hL_ge : rsjFoldMinus A B ≤ τL) (hR_le : τR ≤ rsjFoldPlus A B)
    (hLR : τL ≤ τR) (φ₀ : ℝ) :
    let τStar := τL + ζ * (τR - τL)
    let Δ₀ := Real.exp (-(1 / ω) * ∫ s in τL..τStar, Real.sin (rsjTorusFlow A B ω s φ₀))
    let amp := rsjTorusVecNormSq A B ω τL φ₀ / rsjTorusVecNormSq A B ω τStar φ₀
    let Sζ := ∫ τ in τL..τStar, Real.sin (Real.arccos (rsjForce A B τ))
    τL ≤ τStar ∧ τStar ≤ τR ∧
      amp = Real.exp ((1 / ω) * ∫ s in τL..τStar, Real.sin (rsjTorusFlow A B ω s φ₀)) ∧
      Δ₀ * amp = 1 ∧
      0 ≤ Sζ ∧ Sζ ≤ rsjBetaIntegral A B := by
  intro τStar Δ₀ amp Sζ
  have hLStar : τL ≤ τStar := by dsimp [τStar]; nlinarith [hζ.1, sub_nonneg.mpr hLR]
  have hStarR : τStar ≤ τR := by dsimp [τStar]; nlinarith [hζ.2, sub_nonneg.mpr hLR]
  obtain ⟨hamp, hmul⟩ := rsjTorusVariational_ratio_eq_exp hω.ne' τL τStar φ₀
  have hcont : Continuous (fun τ ↦ rsjLeadingFloquetExp A B τ) := by
    simp_rw [rsjLeadingFloquetExp_eq_sqrt, rsjForce_apply]; fun_prop
  have hS_eq : Sζ = ∫ τ in τL..τStar, rsjLeadingFloquetExp A B τ := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact sin_arccos_rsjForce_eq_leadingFloquetExp A B τ
  have hS_nn : 0 ≤ Sζ := by
    rw [hS_eq]
    exact intervalIntegral.integral_nonneg hLStar fun τ _ ↦ by
      rw [rsjLeadingFloquetExp_eq_sqrt]; exact Real.sqrt_nonneg _
  have hS_le : Sζ ≤ rsjBetaIntegral A B := by
    rw [hS_eq, rsjBetaIntegral_def]
    have hsub1 := intervalIntegral.integral_mono_interval (μ := volume) (c := rsjFoldMinus A B)
      (d := rsjFoldPlus A B) hL_ge hLStar (hStarR.trans hR_le)
      (Eventually.of_forall fun τ ↦ by
        rw [rsjLeadingFloquetExp_eq_sqrt]; exact Real.sqrt_nonneg _)
      (hcont.intervalIntegrable (rsjFoldMinus A B) (rsjFoldPlus A B))
    refine hsub1.trans_eq ?_
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [rsjLeadingFloquetExp_eq_sqrt, rsjForce_apply]
  exact ⟨hLStar, hStarR, hamp, hmul, hS_nn, hS_le⟩

/-! ### 2. Phase-locking persistence under `(A, B)` perturbations (`App. A`, `main.tex:761`) -/

private lemma continuous_rsjLinearMatrix_uncurry (ω : ℝ) :
    @Continuous ((ℝ × ℝ) × ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
      instTopologicalSpaceProd PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (Function.uncurry fun p : ℝ × ℝ ↦ rsjLinearMatrix p.1 p.2 ω) := by
  refine continuous_matrix fun i j ↦ ?_
  dsimp only [Function.uncurry]
  simp_rw [rsjLinearMatrix_def, rsjFPlus_def, rsjFMinus_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      one_ne_zero, zero_ne_one, and_self, and_true, and_false, ↓reduceIte] <;>
    fun_prop

/-- Joint continuity of `(A, B) ↦ rsjHillDiscriminant A B ω` for fixed `ω : ℝ`. -/
theorem continuous_rsjHillDiscriminant (ω : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ rsjHillDiscriminant p.1 p.2 ω) := by
  have hp := continuous_rsjLinearMatrix_uncurry ω
  have hd : Continuous fun p : ℝ × ℝ ↦
      TauCeti.dysonSeriesLeft (rsjLinearMatrix p.1 p.2 ω) (2 * π) :=
    (TauCeti.continuous_parametric_dysonSeriesLeft (B := Matrix (Fin 2) (Fin 2) ℝ) hp).comp
      (continuous_id.prodMk continuous_const)
  rw [show (fun p : ℝ × ℝ ↦ rsjHillDiscriminant p.1 p.2 ω) =
    fun p : ℝ × ℝ ↦ (TauCeti.dysonSeriesLeft (rsjLinearMatrix p.1 p.2 ω) (2 * π)).trace from
      funext fun p ↦ by rw [rsjHillDiscriminant_eq_trace, rsjMonodromy_apply]]
  exact Continuous.matrix_trace hd

/-- The phase-locked hyperbolic gap locus `{(A, B) | 2 < |rsjHillDiscriminant A B ω|}` is open
in `ℝ × ℝ`. -/
theorem isOpen_rsjPhaseLocking_locus (ω : ℝ) :
    IsOpen {p : ℝ × ℝ | 2 < |rsjHillDiscriminant p.1 p.2 ω|} :=
  isOpen_Ioi.preimage (continuous_rsjHillDiscriminant ω).abs

private def rsjTorusRateLocal (A B ω s φ₀ : ℝ) : ℝ :=
  (rsjFPlus A B s * rsjTorusVec A B ω s φ₀ 1 ^ 2 -
    rsjFMinus A B s * rsjTorusVec A B ω s φ₀ 0 ^ 2) /
    (ω * rsjTorusVecNormSq A B ω s φ₀)

private lemma continuous_rsjPoincareLift_eval (ω u : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ (rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) u) := by
  have hM := continuous_rsjLinearMatrix_uncurry ω
  have hY : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ rsjTorusVec q.1.1 q.1.2 ω q.2 (2 * π * u)) := by
    rw [show (fun q : (ℝ × ℝ) × ℝ ↦ rsjTorusVec q.1.1 q.1.2 ω q.2 (2 * π * u)) =
      fun q ↦ TauCeti.dysonSeriesLeft (rsjLinearMatrix q.1.1 q.1.2 ω) q.2 *ᵥ
        ![Real.cos ((2 * π * u) / 2), -Real.sin ((2 * π * u) / 2)] from
      funext fun q ↦ rsjTorusVec_apply _ _ _ _ _]
    exact (TauCeti.continuous_parametric_dysonSeriesLeft hM).matrix_mulVec continuous_const
  have hrate : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦
      rsjTorusRateLocal p.1 p.2 ω s (2 * π * u)) := by
    by_cases hω : ω = 0
    · subst hω
      exact (continuous_const (y := (0 : ℝ))).congr fun q ↦ by
        simp [Function.uncurry, rsjTorusRateLocal]
    refine Continuous.div ?_ ?_ (fun q ↦
        mul_ne_zero hω (rsjTorusVecNormSq_pos hω q.2 (2 * π * u)).ne')
    · have hfp : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ rsjFPlus q.1.1 q.1.2 q.2) := by
        simp_rw [rsjFPlus_apply]; fun_prop
      have hfm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ rsjFMinus q.1.1 q.1.2 q.2) := by
        simp_rw [rsjFMinus_apply]; fun_prop
      exact (hfp.mul (((continuous_apply 1).comp hY).pow 2)).sub
        (hfm.mul (((continuous_apply 0).comp hY).pow 2))
    · exact continuous_const.mul
        ((((continuous_apply 0).comp hY).pow 2).add (((continuous_apply 1).comp hY).pow 2))
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hrate 0 (2 * π) (μ := MeasureTheory.volume)
  rw [show (fun p : ℝ × ℝ ↦ (rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) u) =
    fun p : ℝ × ℝ ↦ ((2 * π * u) + 2 * ∫ s in (0 : ℝ)..(2 * π),
      rsjTorusRateLocal p.1 p.2 ω s (2 * π * u)) / (2 * π) from funext fun p ↦ by
      rw [rsjPoincareLift_apply, rsjTorusFlow_apply]
      simp only [rsjTorusRateLocal, rsjTorusVecNormSq_apply]]
  exact (continuous_const.add (continuous_const.mul hint)).div_const (2 * π)

/-- **Phase-locking persistence (Appendix A, `main.tex:761`)**:
for any `ω ≠ 0` and any parameter point `(A₀, B₀)` in the hyperbolic gap locus
`2 < |rsjHillDiscriminant A₀ B₀ ω|`, letting `k : ℤ` be the unique integer translation number of
`rsjPoincareLift A₀ B₀ ω`:
1. There exists an open neighborhood `W` of `(A₀, B₀)` contained in the gap locus on which
   `unitTranslationNumber (rsjPoincareLift p.1 p.2 ω) = k` and
   `Dynamics.circleRotationNumber (rsjPoincareMap p.1 p.2 ω) = 0` identically;
2. Consequently, on any connected open subset
   `U ⊆ {p : ℝ × ℝ | 2 < |rsjHillDiscriminant p.1 p.2 ω|}`,
   the integer `unitTranslationNumber (rsjPoincareLift p.1 p.2 ω)` is globally constant across all
   `(A, B) ∈ U` and `Dynamics.circleRotationNumber (rsjPoincareMap p.1 p.2 ω) = 0`. -/
theorem rsjPhaseLocking_locally_constant {A₀ B₀ ω : ℝ} (hω : ω ≠ 0)
    (hΔ₀ : 2 < |rsjHillDiscriminant A₀ B₀ ω|) :
    ∃ k : ℤ, ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (A₀, B₀) ∈ W ∧
      (∀ p ∈ W, 2 < |rsjHillDiscriminant p.1 p.2 ω|) ∧
      (∀ p ∈ W, CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift p.1 p.2 ω) = k ∧
        Dynamics.circleRotationNumber (rsjPoincareMap p.1 p.2 ω) = 0) := by
  obtain ⟨u₁, u₂, k, Λ₁, Λ₂, hΛ₁_pos, hΛ₁_lt, hΛ₂_gt, hfp₁, hfp₂, hd₁, hd₂, -, -, -, hτ₀, -⟩ :=
    rsjGap_poincare_quantized hω hΔ₀
  let F₀ : ℝ → ℝ := fun u ↦ (rsjPoincareLift A₀ B₀ ω : CircleDeg1Lift) u - (u + (k : ℝ))
  have hF₁_deriv : HasDerivAt F₀ (Λ₁ - 1) u₁ := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(u + (k : ℝ))) (-1) u₁ :=
      ((hasDerivAt_id u₁).add_const (k : ℝ)).neg
    have heq : F₀ = fun u ↦ (rsjPoincareLift A₀ B₀ ω : CircleDeg1Lift) u + -(u + (k : ℝ)) := by
      ext u; dsimp [F₀]; ring
    rw [heq]
    exact (hd₁.add hlin).congr_deriv (by ring)
  have hF₁_zero : F₀ u₁ = 0 := by dsimp [F₀]; linarith [hfp₁]
  have hF₁_neg : Λ₁ - 1 < 0 := sub_neg.mpr hΛ₁_lt
  have hv₁_ex : ∃ v₁ : ℝ, F₀ v₁ < 0 := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hF₁_deriv
    have ht' : Tendsto (slope F₀ u₁) (𝓝[>] u₁) (𝓝 (Λ₁ - 1)) :=
      ht.mono_left (nhdsWithin_mono u₁ fun _ hy ↦ (Set.mem_Ioi.mp hy).ne')
    have hev : ∀ᶠ y in 𝓝[>] u₁, slope F₀ u₁ y < 0 := ht'.eventually (eventually_lt_nhds hF₁_neg)
    obtain ⟨v₁, hv₁_sl, hv₁_gt⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [slope_def_field, hF₁_zero, sub_zero, div_neg_iff] at hv₁_sl
    rcases hv₁_sl with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact False.elim (by linarith [Set.mem_Ioi.mp hv₁_gt])
    · exact ⟨v₁, hneg⟩
  have hF₂_deriv : HasDerivAt F₀ (Λ₂ - 1) u₂ := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(u + (k : ℝ))) (-1) u₂ :=
      ((hasDerivAt_id u₂).add_const (k : ℝ)).neg
    have heq : F₀ = fun u ↦ (rsjPoincareLift A₀ B₀ ω : CircleDeg1Lift) u + -(u + (k : ℝ)) := by
      ext u; dsimp [F₀]; ring
    rw [heq]
    exact (hd₂.add hlin).congr_deriv (by ring)
  have hF₂_zero : F₀ u₂ = 0 := by dsimp [F₀]; linarith [hfp₂]
  have hF₂_pos : 0 < Λ₂ - 1 := sub_pos.mpr hΛ₂_gt
  have hv₂_ex : ∃ v₂ : ℝ, 0 < F₀ v₂ := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hF₂_deriv
    have ht' : Tendsto (slope F₀ u₂) (𝓝[>] u₂) (𝓝 (Λ₂ - 1)) :=
      ht.mono_left (nhdsWithin_mono u₂ fun _ hy ↦ (Set.mem_Ioi.mp hy).ne')
    have hev : ∀ᶠ y in 𝓝[>] u₂, 0 < slope F₀ u₂ y := ht'.eventually (eventually_gt_nhds hF₂_pos)
    obtain ⟨v₂, hv₂_sl, hv₂_gt⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [slope_def_field, hF₂_zero, sub_zero, div_pos_iff] at hv₂_sl
    rcases hv₂_sl with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact ⟨v₂, hpos⟩
    · exact False.elim (by linarith [Set.mem_Ioi.mp hv₂_gt])
  obtain ⟨v₁, hv₁⟩ := hv₁_ex
  obtain ⟨v₂, hv₂⟩ := hv₂_ex
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ (rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) v₁ - (v₁ + (k : ℝ))
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ (rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) v₂ - (v₂ + (k : ℝ))
  have hg₁_cont : Continuous g₁ := (continuous_rsjPoincareLift_eval ω v₁).sub continuous_const
  have hg₂_cont : Continuous g₂ := (continuous_rsjPoincareLift_eval ω v₂).sub continuous_const
  let W : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 2 < |rsjHillDiscriminant p.1 p.2 ω|} ∩
      (g₁ ⁻¹' Iio 0) ∩ (g₂ ⁻¹' Ioi 0)
  have hW_open : IsOpen W :=
    ((isOpen_rsjPhaseLocking_locus ω).inter (isOpen_Iio.preimage hg₁_cont)).inter
      (isOpen_Ioi.preimage hg₂_cont)
  have hW_mem : (A₀, B₀) ∈ W := ⟨⟨hΔ₀, hv₁⟩, hv₂⟩
  refine ⟨k, W, hW_open, hW_mem, fun p hp ↦ hp.1.1, fun p hp ↦ ?_⟩
  have h1 : (rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) v₁ - (v₁ + (k : ℝ)) < 0 := hp.1.2
  have h2 : 0 < (rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) v₂ - (v₂ + (k : ℝ)) := hp.2
  have hdiff_cont : Continuous fun u : ℝ ↦
      (rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) u - (u + (k : ℝ)) :=
    (CircleDeg1Lift.continuous_units (rsjPoincareLift p.1 p.2 ω)).sub
      (continuous_id.add continuous_const)
  have hzero_mem : (0 : ℝ) ∈ uIcc
      ((rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) v₁ - (v₁ + (k : ℝ)))
      ((rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) v₂ - (v₂ + (k : ℝ))) :=
    mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩)
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hdiff_cont.continuousOn hzero_mem
  have hfix : (rsjPoincareLift p.1 p.2 ω : CircleDeg1Lift) u = u + (k : ℝ) := by linarith
  have hτp : CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift p.1 p.2 ω) = k :=
    CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int ⟨u, hfix⟩
  have hrotp : Dynamics.circleRotationNumber (rsjPoincareMap p.1 p.2 ω) = 0 := by
    rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo, hτp,
      Int.fract_intCast]
  exact ⟨hτp, hrotp⟩

/-- Global phase-locking theorem on any connected open subset `U` of the hyperbolic gap locus:
`unitTranslationNumber (rsjPoincareLift A B ω)` is an invariant integer `k` on all of `U`, and
`Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0` on `U` (`main.tex:761`). -/
theorem rsjPhaseLocking_on_connected_gap {ω : ℝ} (hω : ω ≠ 0) {U : Set (ℝ × ℝ)}
    (hU_conn : IsPreconnected U) (hU_gap : U ⊆ {p : ℝ × ℝ | 2 < |rsjHillDiscriminant p.1 p.2 ω|})
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) :
    ∃ k : ℤ, ∀ p ∈ U,
      CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift p.1 p.2 ω) = k ∧
        Dynamics.circleRotationNumber (rsjPoincareMap p.1 p.2 ω) = 0 := by
  obtain ⟨u₀, _, k, _, _, _, _, _, hfp₀, _, _, _, _, _, _, hτ₀, _⟩ :=
    rsjGap_poincare_quantized hω (hU_gap hp₀)
  refine ⟨k, fun p hp ↦ ?_⟩
  let S_same : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q ∈ U ∧ CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift q.1 q.2 ω) = k}
  let S_diff : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q ∈ U ∧ CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift q.1 q.2 ω) ≠ k}
  have hloc_same : ∀ q ∈ S_same, ∃ W, IsOpen W ∧ q ∈ W ∧ ∀ r ∈ W,
      CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift r.1 r.2 ω) = k := fun q hq ↦ by
    obtain ⟨kq, W, hWo, hqm, _, hWq⟩ := rsjPhaseLocking_locally_constant hω (hU_gap hq.1)
    have hkeq : kq = k := Int.cast_injective ((hWq q hqm).1.symm.trans hq.2)
    subst hkeq
    exact ⟨W, hWo, hqm, fun r hr ↦ (hWq r hr).1⟩
  have hloc_diff : ∀ q ∈ S_diff, ∃ W, IsOpen W ∧ q ∈ W ∧ ∀ r ∈ W,
      CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift r.1 r.2 ω) ≠ k := fun q hq ↦ by
    obtain ⟨kq, W, hWo, hqm, _, hWq⟩ := rsjPhaseLocking_locally_constant hω (hU_gap hq.1)
    have hkne : (kq : ℝ) ≠ (k : ℝ) := fun heq ↦
      hq.2 ((hWq q hqm).1.trans heq)
    exact ⟨W, hWo, hqm, fun r hr hre ↦ hkne ((hWq r hr).1.symm.trans hre)⟩
  let V₁ : Set (ℝ × ℝ) :=
    ⋃ q : S_same, (hloc_same q.1 q.2).choose
  let V₂ : Set (ℝ × ℝ) :=
    ⋃ q : S_diff, (hloc_diff q.1 q.2).choose
  have hV₁_open : IsOpen V₁ := isOpen_iUnion fun q ↦ (hloc_same q.1 q.2).choose_spec.1
  have hV₂_open : IsOpen V₂ := isOpen_iUnion fun q ↦ (hloc_diff q.1 q.2).choose_spec.1
  have hU_sub : U ⊆ V₁ ∪ V₂ := fun q hq ↦ by
    by_cases heq : CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift q.1 q.2 ω) = k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨q, hq, heq⟩, (hloc_same q ⟨hq, heq⟩).choose_spec.2.1⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨q, hq, heq⟩, (hloc_diff q ⟨hq, heq⟩).choose_spec.2.1⟩)
  have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun r hr₁ hr₂ ↦ by
    obtain ⟨q₁, hq₁⟩ := mem_iUnion.mp hr₁
    obtain ⟨q₂, hq₂⟩ := mem_iUnion.mp hr₂
    exact (hloc_diff q₂.1 q₂.2).choose_spec.2.2 r hq₂
      ((hloc_same q₁.1 q₁.2).choose_spec.2.2 r hq₁)
  have hp₀_V₁ : p₀ ∈ U ∩ V₁ := ⟨hp₀, mem_iUnion.mpr
    ⟨⟨p₀, hp₀, hτ₀⟩, (hloc_same p₀ ⟨hp₀, hτ₀⟩).choose_spec.2.1⟩⟩
  have hsub1 := hU_conn.subset_left_of_subset_union hV₁_open hV₂_open hdisj hU_sub ⟨p₀, hp₀_V₁⟩
  have hp_V₁ : p ∈ V₁ := hsub1 hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp hp_V₁
  have hτp := (hloc_same q.1 q.2).choose_spec.2.2 p hq
  refine ⟨hτp, ?_⟩
  rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo, hτp,
    Int.fract_intCast]

/-- Existence of concrete periodic orbits realizing `rsjSFP_periodic_balance_law` and
`rsj2FP_balance_law` whenever the Hill discriminant is hyperbolic or parabolic (`2 ≤ |Δ|`). -/
theorem rsjPeriodicBalanceLaw_witness_of_discriminant {A B ω : ℝ} (hω : 0 < ω)
    (hΔ : 2 ≤ |rsjHillDiscriminant A B ω|) :
    ∃ φ₀ : ℝ, ∃ k : ℤ,
      rsjTorusFlow A B ω (2 * π) φ₀ = φ₀ + 2 * π * (k : ℝ) := by
  rcases hΔ.eq_or_lt with h2 | hgt
  · obtain ⟨u, k, hfp, -⟩ := rsjEdge_poincare_neutral hω.ne' h2.symm
    refine ⟨2 * π * u, k, ?_⟩
    have hmul := congrArg (· * (2 * π)) hfp
    rw [rsjPoincareLift_apply, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul
    rw [hmul]; ring
  · obtain ⟨u₁, _, k, _, _, _, _, _, hfp₁, -⟩ := rsjGap_poincare_quantized hω.ne' hgt
    refine ⟨2 * π * u₁, k, ?_⟩
    have hmul := congrArg (· * (2 * π)) hfp₁
    rw [rsjPoincareLift_apply, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul
    rw [hmul]; ring

end Papers.arxiv_2608_00579

end
