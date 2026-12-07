module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_17888.HarmonicStates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2603_17888.InteractionAveraging

/-!
# Short-Time Estimates and Stereographic--Sphere Averaging Bridges

Supporting results for Section 1 and Section 7 of
A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch
equations: pure states* (`arXiv:2603.17888v5`, 2026-03-30):

1. **Signed ratio re-parameterization & short-time estimates**:
   `MBEParams.withSignedRatio`, uniform complex Maxwell bounds `uniform_maxwellComplex_bound`,
   linear growth `shortTime_maxwellComplex_linear_bound`, and the `O(|p|^{1/2})` short-time
   asymptotics `shortTime_singleFreq_asymptotics` and `shortTime_singleFreq_isBigO_mbeSol` on
   `[0, |p|^{-1/2}]` without resonance or quasiperiodic pumping hypotheses.
2. **Stereographic--sphere ODE bridges and compact averaging**:
   chain rules `hasDerivWithinAt_invNorthStereo`, `hasDerivWithinAt_sphereAvg_of_avgRes`,
   `hasDerivWithinAt_sphereMBE_of_northReduced`, `hasDerivWithinAt_northReduced_of_northInt`,
   the compact-manifold averaging bridge `sphere_compact_averaging`, and the general finite-time
   tracking theorem `sphere_avg_track_on_Icc` on `[0, p⁻¹]`.

## Main declarations

- **Short-time**: `MBEParams.withSignedRatio`,
  `MBEParams.withSignedRatio_abs_p_div_γ`, `normSq_maxwellComplex_le`,
  `uniform_maxwellComplex_bound`, `shortTime_maxwellComplex_linear_bound`,
  `shortTime_singleFreq_asymptotics`, `shortTime_singleFreq_isBigO_mbeSol`.
- **Sphere bridges**: `hasDerivWithinAt_sphereMBE_of_northReduced`,
  `hasDerivWithinAt_northReduced_of_northInt`, `sphere_avg_track_on_Icc`.

## Source correspondence

- `\label{intriad0}`: `shortTime_maxwellComplex_linear_bound`, `shortTime_singleFreq_asymptotics`,
  `shortTime_singleFreq_isBigO_mbeSol`.
- Section `\label{sing}` / Theorem `\label{tC}`: `sphere_avg_track_on_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

open HopfMap TauCeti.ComplexProjectiveSpace

/-! ### 1. Signed Ratio Re-Parameterization and Short-Time Estimate -/

section ShortTime

/-- Re-parameterize `P` with possibly negative dipole `p' ≠ 0` and fixed ratio `|p'| / γ' = r'`. -/
noncomputable def MBEParams.withSignedRatio (P : MBEParams) (p' r' : ℝ) (hp' : p' ≠ 0)
    (hr' : 0 < r') : MBEParams where
  Ω := P.Ω; ω₁ := P.ω₁; ω₂ := P.ω₂; γ := |p'| / r'; c := P.c; hbar := P.hbar; p := p'
  hΩ := P.hΩ; hω := P.hω; hγ := div_pos (abs_pos.2 hp') hr'; hc := P.hc; hhbar := P.hhbar

@[simp, grind =] lemma MBEParams.withSignedRatio_Ω (P : MBEParams) (p' r' : ℝ) (hp' : p' ≠ 0)
    (hr' : 0 < r') : (P.withSignedRatio p' r' hp' hr').Ω = P.Ω := rfl
@[simp, grind =] lemma MBEParams.withSignedRatio_ω (P : MBEParams) (p' r' : ℝ) (hp' : p' ≠ 0)
    (hr' : 0 < r') : (P.withSignedRatio p' r' hp' hr').ω = P.ω := rfl
@[simp, grind =] lemma MBEParams.withSignedRatio_γ (P : MBEParams) (p' r' : ℝ) (hp' : p' ≠ 0)
    (hr' : 0 < r') : (P.withSignedRatio p' r' hp' hr').γ = |p'| / r' := rfl
@[simp, grind =] lemma MBEParams.withSignedRatio_c (P : MBEParams) (p' r' : ℝ) (hp' : p' ≠ 0)
    (hr' : 0 < r') : (P.withSignedRatio p' r' hp' hr').c = P.c := rfl
@[simp, grind =] lemma MBEParams.withSignedRatio_hbar (P : MBEParams) (p' r' : ℝ) (hp' : p' ≠ 0)
    (hr' : 0 < r') : (P.withSignedRatio p' r' hp' hr').hbar = P.hbar := rfl
@[simp, grind =] lemma MBEParams.withSignedRatio_p (P : MBEParams) (p' r' : ℝ) (hp' : p' ≠ 0)
    (hr' : 0 < r') : (P.withSignedRatio p' r' hp' hr').p = p' := rfl

/-- The signed re-parameterization `P.withSignedRatio p' r' hp' hr'` preserves `|p'| / γ' = r'`. -/
lemma MBEParams.withSignedRatio_abs_p_div_γ (P : MBEParams) (p' r' : ℝ) (hp' : p' ≠ 0)
    (hr' : 0 < r') :
    |(P.withSignedRatio p' r' hp' hr').p| / (P.withSignedRatio p' r' hp' hr').γ = r' := by
  simp only [MBEParams.withSignedRatio_p, MBEParams.withSignedRatio_γ]
  field_simp [(abs_pos.2 hp').ne', hr'.ne']

/-- Quadratic bound `‖maxwellComplex P A B‖² ≤ (1 + 1 / P.Ω²) * (A² + B²)`. -/
lemma normSq_maxwellComplex_le (P : MBEParams) (A B : ℝ) :
    ‖maxwellComplex P A B‖ ^ 2 ≤ (1 + 1 / P.Ω ^ 2) * (A ^ 2 + B ^ 2) := by
  have hΩ := P.hΩ
  have hnorm : ‖maxwellComplex P A B‖ ^ 2 = A ^ 2 + B ^ 2 / P.Ω ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, maxwellComplex_re, maxwellComplex_im]
    ring
  rw [hnorm]
  have hA : 0 ≤ A ^ 2 / P.Ω ^ 2 := div_nonneg (sq_nonneg A) (sq_nonneg P.Ω)
  have hB : 0 ≤ B ^ 2 := sq_nonneg B
  nlinarith [show (1 + 1 / P.Ω ^ 2) * (A ^ 2 + B ^ 2) - (A ^ 2 + B ^ 2 / P.Ω ^ 2) =
    A ^ 2 / P.Ω ^ 2 + B ^ 2 by ring]

/-- Uniform complex Maxwell amplitude bound for `|P.p| / P.γ = r` and `P.γ ≤ 2 * Ω`. -/
lemma uniform_maxwellComplex_bound {Ω c ω : ℝ} (hΩ : 0 < Ω) (hc : 0 < c)
    (hω : 0 < ω) (r : ℝ) {R_init : ℝ} (hR : 0 ≤ R_init) :
    ∃ R_M ≥ (0 : ℝ), ∀ (P : MBEParams), P.Ω = Ω → P.c = c → P.ω = ω → P.γ ≤ 2 * Ω →
      |P.p| / P.γ = r → ∀ (A_ext : ℝ → ℝ) (X : ℝ → AmbientState),
      IsMBESolution P A_ext X → ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 = 1 →
      (X 0).1 ^ 2 + (X 0).2.1 ^ 2 ≤ R_init →
      ∀ t ≥ (0 : ℝ), ‖maxwellComplex P (X t).1 (X t).2.1‖ ≤ R_M := by
  obtain ⟨a₁, ha₁, a₂, _, bL, hbL, dL, _, hbound⟩ := exists_uniform_apriori_bound Ω c ω r hΩ hc hω
  let B_AB : ℝ := (a₂ / a₁) * R_init + (dL / (a₁ * bL)) * r ^ 2
  have hB_nn : 0 ≤ B_AB := by positivity
  let R_M : ℝ := Real.sqrt ((1 + 1 / Ω ^ 2) * B_AB)
  refine ⟨R_M, Real.sqrt_nonneg _, fun P hPΩ hPc hPω hγ hpγ A_ext X hX hC0 hAB0 t ht ↦ ?_⟩
  have hABt := (hbound P hPΩ hPc hPω hγ hpγ A_ext X hX hC0 t ht).trans
    (add_le_add (mul_le_mul_of_nonneg_left hAB0 (div_nonneg (by positivity) ha₁.le)) le_rfl)
  have hsq : ‖maxwellComplex P (X t).1 (X t).2.1‖ ^ 2 ≤ R_M ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (by positivity) hB_nn), ← hPΩ]
    exact (normSq_maxwellComplex_le P (X t).1 (X t).2.1).trans
      (mul_le_mul_of_nonneg_left hABt (by positivity))
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

private lemma abs_conj_mul_im_le_half {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) :
    |(starRingEnd ℂ C₁ * C₂).im| ≤ 1 / 2 := by
  have h1 := (Complex.abs_im_le_norm (starRingEnd ℂ C₁ * C₂)).trans_eq
    (by rw [norm_mul, Complex.norm_conj])
  nlinarith [sq_nonneg (‖C₁‖ - ‖C₂‖)]

/-- Short-time linear growth bound `‖M(t) - e^{-iΩt} M(0)‖ ≤ C * |p| * t`,
uniform in `P.p, P.γ` at fixed `|P.p| / P.γ = r > 0` and in arbitrary external fields `A_ext`. -/
theorem shortTime_maxwellComplex_linear_bound {Ω c ω r R_init : ℝ} (hΩ : 0 < Ω) (hc : 0 < c)
    (hω : 0 < ω) (hr : 0 < r) (hR : 0 ≤ R_init) :
    ∃ C ≥ (0 : ℝ), ∀ (P : MBEParams), P.Ω = Ω → P.c = c → P.ω = ω → P.γ ≤ 2 * Ω →
      |P.p| / P.γ = r → ∀ (A_ext : ℝ → ℝ) (X : ℝ → AmbientState),
      IsMBESolution P A_ext X → ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 = 1 →
      (X 0).1 ^ 2 + (X 0).2.1 ^ 2 ≤ R_init →
      ∀ t ≥ (0 : ℝ),
        ‖maxwellComplex P (X t).1 (X t).2.1 -
          rotComplex Ω (-t) (maxwellComplex P (X 0).1 (X 0).2.1)‖ ≤ C * |P.p| * t := by
  obtain ⟨R_M, hRM_nn, hRM⟩ := uniform_maxwellComplex_bound hΩ hc hω r hR
  let C : ℝ := R_M / r + c * ω / Ω
  refine ⟨C, by positivity, fun P hPΩ hPc hPω hγ hpγ A_ext X hX hC0 hAB0 t ht ↦ ?_⟩
  let M : ℝ → ℂ := fun τ ↦ maxwellComplex P (X τ).1 (X τ).2.1
  let W : ℝ → ℂ := fun τ ↦ rotComplex P.Ω τ (M τ)
  let W' : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (P.Ω : ℂ) * (τ : ℂ)) *
    (-Complex.I * (P.γ : ℂ) * ((M τ).im : ℂ) +
      Complex.I * (((2 * P.c * P.p * P.ω *
        (starRingEnd ℂ (X τ).2.2.1 * (X τ).2.2.2).im / P.Ω : ℝ) : ℂ)))
  have hW_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' τ) (Ici 0) τ := fun τ hτ ↦ by
    have hMτ := hasDerivWithinAt_maxwellComplex_of_isMBESolutionOn hX hτ
    refine (hasDerivWithinAt_rotComplex_mul hMτ).congr_deriv ?_
    dsimp [W', M]; simp only [rotComplex_def]; push_cast; simp only [div_eq_mul_inv]; ring
  have hγ_eq : P.γ = |P.p| / r := by
    have h := congrArg (· * (P.γ / r)) hpγ
    field_simp [P.hγ.ne', hr.ne'] at h ⊢
    linarith
  have hW_bd : ∀ τ ∈ Ici (0 : ℝ), ‖W' τ‖ ≤ C * |P.p| := fun τ hτ ↦ by
    have hexp : ‖Complex.exp (Complex.I * (P.Ω : ℂ) * (τ : ℂ))‖ = 1 := by
      rw [show Complex.I * (P.Ω : ℂ) * (τ : ℂ) = ((P.Ω * τ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hMim : |(M τ).im| ≤ R_M :=
      (Complex.abs_im_le_norm _).trans (hRM P hPΩ hPc hPω hγ hpγ A_ext X hX hC0 hAB0 τ hτ)
    have hCτ : ‖(X τ).2.2.1‖ ^ 2 + ‖(X τ).2.2.2‖ ^ 2 = 1 := by
      rw [normSq_C_eq_of_isMBESolution hX hτ, hC0]
    have himC := abs_conj_mul_im_le_half hCτ
    have ht1 : ‖-Complex.I * (P.γ : ℂ) * ((M τ).im : ℂ)‖ ≤ (R_M / r) * |P.p| := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg P.hγ.le, Real.norm_eq_abs, hγ_eq]
      calc (|P.p| / r) * |(M τ).im| ≤ (|P.p| / r) * R_M := by gcongr
        _ = (R_M / r) * |P.p| := by ring
    have ht2 : ‖Complex.I * (((2 * P.c * P.p * P.ω *
        (starRingEnd ℂ (X τ).2.2.1 * (X τ).2.2.2).im / P.Ω : ℝ) : ℂ))‖ ≤
        (P.c * P.ω / P.Ω) * |P.p| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos P.hΩ, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_pos P.hc, abs_of_pos P.ω_pos]
      have hΩ_nn : 0 ≤ P.Ω := P.hΩ.le
      have hnum_nn : 0 ≤ 2 * P.c * |P.p| * P.ω := by
        have := P.hc; have := P.ω_pos; positivity
      calc 2 * P.c * |P.p| * P.ω * |(starRingEnd ℂ (X τ).2.2.1 * (X τ).2.2.2).im| / P.Ω
          ≤ 2 * P.c * |P.p| * P.ω * (1 / 2) / P.Ω := by gcongr
        _ = (P.c * P.ω / P.Ω) * |P.p| := by ring
    have hW'_eq : ‖W' τ‖ = ‖-Complex.I * (P.γ : ℂ) * ((M τ).im : ℂ) +
        Complex.I * (((2 * P.c * P.p * P.ω *
          (starRingEnd ℂ (X τ).2.2.1 * (X τ).2.2.2).im / P.Ω : ℝ) : ℂ))‖ := by
      dsimp [W']; rw [norm_mul, hexp, one_mul]
    rw [hW'_eq]; rw [hPc, hPω, hPΩ] at ht2 ⊢
    exact (norm_add_le _ _).trans (by dsimp [C]; linarith)
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hW_deriv hW_bd
    (mem_Ici.2 le_rfl) (mem_Ici.2 ht)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hmvt
  have heq : ‖M t - rotComplex Ω (-t) (M 0)‖ = ‖W t - W 0‖ := by
    rw [← hPΩ, ← norm_rotComplex P.Ω t (M t - rotComplex P.Ω (-t) (M 0))]
    congr 1; simp only [W, rotComplex_def, mul_sub]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, ← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (P.Ω : ℂ) * (t : ℂ) + Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [heq]; exact hmvt

/-- **Short-time single-frequency estimate**: without assuming resonance
`Ω = ω` or quasiperiodic pumping, `‖M(t) - e^{-iΩt} M(0)‖ ≤ C * √|p|` uniformly on
`[0, |p|^{-1/2}]` as `p → 0` with `|p| / γ = r > 0`. -/
theorem shortTime_singleFreq_asymptotics {Ω c ω r R_init : ℝ} (hΩ : 0 < Ω) (hc : 0 < c)
    (hω : 0 < ω) (hr : 0 < r) (hR : 0 ≤ R_init) :
    ∃ C > (0 : ℝ), ∀ (P : MBEParams), P.Ω = Ω → P.c = c → P.ω = ω → P.p ≠ 0 →
      |P.p| ≤ 2 * Ω * r → |P.p| / P.γ = r → ∀ (A_ext : ℝ → ℝ) (X : ℝ → AmbientState),
      IsMBESolution P A_ext X → ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 = 1 →
      (X 0).1 ^ 2 + (X 0).2.1 ^ 2 ≤ R_init →
      ∀ t ∈ Icc (0 : ℝ) (Real.sqrt |P.p|)⁻¹,
        ‖maxwellComplex P (X t).1 (X t).2.1 -
          rotComplex Ω (-t) (maxwellComplex P (X 0).1 (X 0).2.1)‖ ≤ C * Real.sqrt |P.p| := by
  obtain ⟨C₀, hC₀, hlin⟩ := shortTime_maxwellComplex_linear_bound hΩ hc hω hr hR
  refine ⟨C₀ + 1, by linarith, fun P hPΩ hPc hPω hp hpbd hpγ A_ext X hX hC0 hAB0 t ht ↦ ?_⟩
  have hγ_eq : P.γ = |P.p| / r := by
    have h1 := congrArg (· * (P.γ / r)) hpγ
    field_simp [P.hγ.ne', hr.ne'] at h1 ⊢; linarith
  have hγ : P.γ ≤ 2 * Ω := by rw [hγ_eq, div_le_iff₀ hr]; exact hpbd
  have h1 := hlin P hPΩ hPc hPω hγ hpγ A_ext X hX hC0 hAB0 t ht.1
  have hsqrt_pos : 0 < Real.sqrt |P.p| := Real.sqrt_pos.2 (abs_pos.2 hp)
  have hpt : |P.p| * t ≤ Real.sqrt |P.p| := by
    calc |P.p| * t ≤ |P.p| * (Real.sqrt |P.p|)⁻¹ := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      _ = (Real.sqrt |P.p| * Real.sqrt |P.p|) * (Real.sqrt |P.p|)⁻¹ := by
          rw [Real.mul_self_sqrt (abs_nonneg P.p)]
      _ = Real.sqrt |P.p| := by field_simp [hsqrt_pos.ne']
  calc ‖maxwellComplex P (X t).1 (X t).2.1 -
        rotComplex Ω (-t) (maxwellComplex P (X 0).1 (X 0).2.1)‖
      ≤ C₀ * (|P.p| * t) := h1.trans_eq (by ring)
    _ ≤ C₀ * Real.sqrt |P.p| := mul_le_mul_of_nonneg_left hpt hC₀
    _ ≤ (C₀ + 1) * Real.sqrt |P.p| := by nlinarith [hsqrt_pos.le]

/-- `Asymptotics.IsBigO` formulation of `\label{intriad0}` for `mbeSol` as `p → 0, p ≠ 0`. -/
theorem shortTime_singleFreq_isBigO_mbeSol (P₀ : MBEParams) {r : ℝ} (hr : 0 < r)
    {A_ext : ℝ → ℝ} (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) :
    (fun p : ℝ ↦ if hp : p = 0 then (0 : ℝ) else
      sSup ((fun t ↦ ‖maxwellComplex P₀
          (mbeSol (P₀.withSignedRatio p r hp hr) A_ext X₀ t).1
          (mbeSol (P₀.withSignedRatio p r hp hr) A_ext X₀ t).2.1 -
        rotComplex P₀.Ω (-t) (maxwellComplex P₀ X₀.A X₀.B)‖) '' Icc 0 (Real.sqrt |p|)⁻¹))
      =O[𝓝[≠] (0 : ℝ)] fun p ↦ Real.sqrt |p| := by
  obtain ⟨C, _, hasymp⟩ := shortTime_singleFreq_asymptotics P₀.hΩ P₀.hc P₀.ω_pos hr
    (add_nonneg (sq_nonneg X₀.A) (sq_nonneg X₀.B))
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  let δ : ℝ := 2 * P₀.Ω * r
  have hδ : 0 < δ := by have := P₀.hΩ; positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ),
    self_mem_nhdsWithin] with p hp_ball hp_ne
  have hp_mem : p ≠ 0 := hp_ne
  have hp_abs : |p| ≤ δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hp_ball; exact hp_ball.le
  rw [dite_eq_right hp_mem]
  let P := P₀.withSignedRatio p r hp_mem hr
  let X := mbeSol P A_ext X₀
  have hX : IsMBESolution P A_ext X := isMBESolution_mbeSol hA_ext X₀
  have hX0 : X 0 = X₀.toAmbient := mbeSol_zero P A_ext X₀
  have hC0 : ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 = 1 := by
    rw [hX0]; exact X₀.normSq_C_eq_one
  have hAB0 : (X 0).1 ^ 2 + (X 0).2.1 ^ 2 ≤ X₀.A ^ 2 + X₀.B ^ 2 := by
    rw [hX0]; simp
  have hM_eq (t : ℝ) : maxwellComplex P₀ (X t).1 (X t).2.1 =
      maxwellComplex P (X t).1 (X t).2.1 := by
    simp [maxwellComplex_def, P]
  have hM0_eq : maxwellComplex P (X 0).1 (X 0).2.1 = maxwellComplex P₀ X₀.A X₀.B := by
    rw [hX0]; simp [maxwellComplex_def, P]
  have hpt : ∀ t ∈ Icc (0 : ℝ) (Real.sqrt |p|)⁻¹,
      ‖maxwellComplex P₀ (X t).1 (X t).2.1 -
        rotComplex P₀.Ω (-t) (maxwellComplex P₀ X₀.A X₀.B)‖ ≤ C * Real.sqrt |p| := fun t ht ↦ by
    rw [hM_eq, ← hM0_eq]
    exact hasymp P rfl rfl rfl hp_mem hp_abs (P₀.withSignedRatio_abs_p_div_γ p r hp_mem hr)
      A_ext X hX hC0 hAB0 t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (Real.sqrt |p|)⁻¹ :=
    ⟨le_rfl, inv_nonneg.2 (Real.sqrt_nonneg _)⟩
  have hsup_nn : 0 ≤ sSup ((fun t ↦ ‖maxwellComplex P₀ (X t).1 (X t).2.1 -
      rotComplex P₀.Ω (-t) (maxwellComplex P₀ X₀.A X₀.B)‖) '' Icc 0 (Real.sqrt |p|)⁻¹) :=
    le_trans (norm_nonneg _) (le_csSup ⟨C * Real.sqrt |p|, by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht⟩
      ⟨0, h0, rfl⟩)
  rw [Real.norm_of_nonneg hsup_nn, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact csSup_le ⟨_, 0, h0, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)

end ShortTime

/-! ### 2. Stereographic-Sphere ODE Bridges and Compact Averaging Helper -/

section SphereBridges

private lemma hopfVec_withLp_mem_sphere {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) :
    hopfVec (WithLp.toLp 2 ![C₁, C₂]) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨WithLp.toLp 2 ![C₁, C₂], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa using hC⟩
  exact (hopfSphereMap C).2

private lemma hopfVec_two_eq_one_sub_two_normSq {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) :
    hopfVec (WithLp.toLp 2 ![C₁, C₂]) 2 = 1 - 2 * ‖C₁‖ ^ 2 := by
  rw [hopfVec_apply_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

private lemma northStereoOfSphere_hopfVec_eq_div {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1)
    (hC₁ : C₁ ≠ 0) :
    northStereoOfSphere (hopfVec (WithLp.toLp 2 ![C₁, C₂])) = C₂ / C₁ := by
  let C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨WithLp.toLp 2 ![C₁, C₂], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa using hC⟩
  have h0 : C.1 0 ≠ 0 := by simpa [C] using hC₁
  have h1 := (northStereo_eq_northStereoOfSphere h0).symm
  rw [northStereo_eq_div] at h1
  simpa [C] using h1

private lemma hasDerivWithinAt_re_c {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun τ ↦ (f τ).re) f'.re s t := by
  simpa only [Function.comp_def, Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_im_c {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun τ ↦ (f τ).im) f'.im s t := by
  simpa only [Function.comp_def, Complex.imCLM_apply] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_eucl3 {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {y' : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ y τ i) (y' i) s t) :
    HasDerivWithinAt y y' s t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  convert e.symm.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.2 h) <;> rfl

/-- Exact coordinatewise chain rule for `invNorthStereo ∘ Q` along any differentiable `Q`. -/
private lemma hasDerivWithinAt_invNorthStereo {Q : ℝ → ℂ} {Q' : ℂ} {s : Set ℝ} {t : ℝ}
    (hQ : HasDerivWithinAt Q Q' s t) :
    let q := Q t
    let d := ‖q‖ ^ 2 + 1
    let d' := 2 * q.re * Q'.re + 2 * q.im * Q'.im
    HasDerivWithinAt (fun τ ↦ invNorthStereo (Q τ))
      (WithLp.toLp 2 ![
        (2 * Q'.re * d - 2 * q.re * d') / d ^ 2,
        (2 * Q'.im * d - 2 * q.im * d') / d ^ 2,
        2 * d' / d ^ 2]) s t := by
  intro q d d'
  have hre := hasDerivWithinAt_re_c hQ
  have him := hasDerivWithinAt_im_c hQ
  have hd_eq (τ : ℝ) : ‖Q τ‖ ^ 2 + 1 = (Q τ).re ^ 2 + (Q τ).im ^ 2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hd_pos : 0 < d := by positivity
  have hd_deriv : HasDerivWithinAt (fun τ ↦ ‖Q τ‖ ^ 2 + 1) d' s t := by
    have hsum : HasDerivWithinAt (fun τ ↦ (Q τ).re ^ 2 + (Q τ).im ^ 2 + 1)
        (2 * q.re * Q'.re + 2 * q.im * Q'.im) s t := by
      have h1 := ((hre.pow 2).add (him.pow 2)).add_const 1
      refine h1.congr_deriv ?_; simp [q]
    exact hsum.congr (fun τ _ ↦ hd_eq τ) (hd_eq t)
  refine hasDerivWithinAt_eucl3 fun i ↦ ?_; fin_cases i
  · have h0 := ((hre.const_mul 2).div hd_deriv hd_pos.ne').congr
      (fun τ _ ↦ (invNorthStereo_apply_zero (Q τ)).symm) (invNorthStereo_apply_zero (Q t)).symm
    refine h0.congr_deriv ?_; dsimp [d, d']
  · have h1 := ((him.const_mul 2).div hd_deriv hd_pos.ne').congr
      (fun τ _ ↦ (invNorthStereo_apply_one (Q τ)).symm) (invNorthStereo_apply_one (Q t)).symm
    refine h1.congr_deriv ?_; dsimp [d, d']
  · have h2_eq (τ : ℝ) : invNorthStereo (Q τ) 2 = 1 - 2 / (‖Q τ‖ ^ 2 + 1) := by
      rw [invNorthStereo_apply_two]
      have hpos : ‖Q τ‖ ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hpos]; ring
    have h2_inv : HasDerivWithinAt (fun τ ↦ 1 - 2 / (‖Q τ‖ ^ 2 + 1)) (2 * d' / d ^ 2) s t := by
      have hdiv := ((hasDerivWithinAt_const t s (1 : ℝ)).sub
        ((hasDerivWithinAt_const t s (2 : ℝ)).div hd_deriv hd_pos.ne'))
      refine hdiv.congr_deriv ?_; simp [d, d']; ring
    exact h2_inv.congr (fun τ _ ↦ h2_eq τ) (h2_eq t)

/-- Pushing forward solutions of `c • avgResField` through `(M, Q) ↦ (M, invNorthStereo Q)`. -/
private lemma hasDerivWithinAt_sphereAvg_of_avgRes {P : MBEParams} {Ae : ℂ} {c : ℝ}
    {Y : ℝ → ℂ × ℂ} {s : Set ℝ} {t : ℝ}
    (hY : HasDerivWithinAt Y (c • avgResField P Ae (Y t)) s t) :
    HasDerivWithinAt (fun τ ↦ ((Y τ).1, invNorthStereo (Y τ).2))
      (c • avgSphereField P Ae ((Y t).1, invNorthStereo (Y t).2)) s t := by
  have hd : 0 < ‖(Y t).2‖ ^ 2 + 1 := by positivity
  have hQ_sq : (Y t).2.re ^ 2 + (Y t).2.im ^ 2 = ‖(Y t).2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hden' : (Y t).2.re ^ 2 + (Y t).2.im ^ 2 + 1 ≠ 0 := by rw [hQ_sq]; exact hd.ne'
  have hY_fst : HasDerivWithinAt (fun τ ↦ (Y τ).1) (c • avgResField P Ae (Y t)).1 s t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hY
  have hY_snd : HasDerivWithinAt (fun τ ↦ (Y τ).2) (c • avgResField P Ae (Y t)).2 s t :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hY
  have h1 : HasDerivWithinAt (fun τ ↦ (Y τ).1)
      (c • (avgSphereField P Ae ((Y t).1, invNorthStereo (Y t).2)).1) s t := by
    refine hY_fst.congr_deriv ?_
    rw [Prod.smul_fst, avgResField_fst, avgResF_def, avgSphereField_def]
    dsimp only; rw [invNorthStereo_apply_zero, invNorthStereo_apply_one]
    have hQ : ((Y t).2.re : ℂ) + Complex.I * ((Y t).2.im : ℂ) = (Y t).2 := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im (Y t).2
    have hden_c : ((‖(Y t).2‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
    have hdiv : ((2 * (Y t).2.re / (‖(Y t).2‖ ^ 2 + 1) : ℝ) : ℂ) +
        Complex.I * ((2 * (Y t).2.im / (‖(Y t).2‖ ^ 2 + 1) : ℝ) : ℂ) =
        2 * (Y t).2 / ((‖(Y t).2‖ ^ 2 + 1 : ℝ) : ℂ) := by
      push_cast at hden_c ⊢; field_simp [hden_c]; exact hQ
    rw [hdiv]; simp only [Complex.real_smul]; push_cast; field_simp [hden_c]; ring
  have h2_raw := hasDerivWithinAt_invNorthStereo hY_snd
  have h2 : HasDerivWithinAt (fun τ ↦ invNorthStereo (Y τ).2)
      (c • (avgSphereField P Ae ((Y t).1, invNorthStereo (Y t).2)).2) s t := by
    refine h2_raw.congr_deriv ?_
    refine PiLp.ext fun i ↦ ?_
    have hG_re : (c • avgResField P Ae (Y t)).2.re = c * (P.b₁ / 2) *
        (((Y t).1.re + Ae.re) * (‖(Y t).2‖ ^ 2 - 1) -
          2 * (Y t).2.re * (((Y t).1.re + Ae.re) * (Y t).2.re +
            ((Y t).1.im + Ae.im) * (Y t).2.im)) := by
      simp only [Prod.smul_snd, avgResField_snd, avgResG_def, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num; ring
    have hG_im : (c • avgResField P Ae (Y t)).2.im = c * (P.b₁ / 2) *
        (((Y t).1.im + Ae.im) * (‖(Y t).2‖ ^ 2 - 1) -
          2 * (Y t).2.im * (((Y t).1.re + Ae.re) * (Y t).2.re +
            ((Y t).1.im + Ae.im) * (Y t).2.im)) := by
      simp only [Prod.smul_snd, avgResField_snd, avgResG_def, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num; ring
    fin_cases i
    · change (2 * (c • avgResField P Ae (Y t)).2.re * (‖(Y t).2‖ ^ 2 + 1) -
          2 * (Y t).2.re * (2 * (Y t).2.re * (c • avgResField P Ae (Y t)).2.re +
            2 * (Y t).2.im * (c • avgResField P Ae (Y t)).2.im)) /
          (‖(Y t).2‖ ^ 2 + 1) ^ 2 =
        c * (P.b₁ * ((Y t).1.re + Ae.re) * invNorthStereo (Y t).2 2)
      rw [invNorthStereo_apply_two, hG_re, hG_im, ← hQ_sq]
      field_simp [hden']; ring
    · change (2 * (c • avgResField P Ae (Y t)).2.im * (‖(Y t).2‖ ^ 2 + 1) -
          2 * (Y t).2.im * (2 * (Y t).2.re * (c • avgResField P Ae (Y t)).2.re +
            2 * (Y t).2.im * (c • avgResField P Ae (Y t)).2.im)) /
          (‖(Y t).2‖ ^ 2 + 1) ^ 2 =
        c * (P.b₁ * ((Y t).1.im + Ae.im) * invNorthStereo (Y t).2 2)
      rw [invNorthStereo_apply_two, hG_re, hG_im, ← hQ_sq]
      field_simp [hden']; ring
    · change (2 * (2 * (Y t).2.re * (c • avgResField P Ae (Y t)).2.re +
            2 * (Y t).2.im * (c • avgResField P Ae (Y t)).2.im)) /
          (‖(Y t).2‖ ^ 2 + 1) ^ 2 =
        c * (-P.b₁ * (((Y t).1.re + Ae.re) * invNorthStereo (Y t).2 0 +
          ((Y t).1.im + Ae.im) * invNorthStereo (Y t).2 1))
      rw [invNorthStereo_apply_zero, invNorthStereo_apply_one, hG_re, hG_im, ← hQ_sq]
      field_simp [hden']; ring
  exact h1.prodMk h2

/-- Pushing forward solutions of `northReducedField` through `(M, Q) ↦ (M, invNorthStereo Q)`. -/
lemma hasDerivWithinAt_sphereMBE_of_northReduced {P : MBEParams} {A_ext : ℝ → ℝ}
    {M Q : ℝ → ℂ} {s : Set ℝ} {t : ℝ}
    (hsol : HasDerivWithinAt (fun τ ↦ (M τ, Q τ)) (northReducedField P A_ext t (M t) (Q t)) s t) :
    HasDerivWithinAt (fun τ ↦ (M τ, invNorthStereo (Q τ)))
      (sphereMBEField P A_ext t (M t) (invNorthStereo (Q t))) s t := by
  have hd : 0 < ‖Q t‖ ^ 2 + 1 := by positivity
  have hQ_sq : (Q t).re ^ 2 + (Q t).im ^ 2 = ‖Q t‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hden' : (Q t).re ^ 2 + (Q t).im ^ 2 + 1 ≠ 0 := by rw [hQ_sq]; exact hd.ne'
  have hsol_fst : HasDerivWithinAt M (northReducedField P A_ext t (M t) (Q t)).1 s t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have hsol_snd : HasDerivWithinAt Q (northReducedField P A_ext t (M t) (Q t)).2 s t :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have h1 : HasDerivWithinAt M (sphereMBEField P A_ext t (M t) (invNorthStereo (Q t))).1 s t := by
    refine hsol_fst.congr_deriv ?_
    rw [northReducedField_def, sphereMBEField_fst, invNorthStereo_apply_one,
      MBEParams.vkaTilde_def]
    push_cast; ring
  have h2_raw := hasDerivWithinAt_invNorthStereo hsol_snd
  have h2 : HasDerivWithinAt (fun τ ↦ invNorthStereo (Q τ))
      (sphereMBEField P A_ext t (M t) (invNorthStereo (Q t))).2 s t := by
    refine h2_raw.congr_deriv ?_
    refine PiLp.ext fun i ↦ ?_
    have hQre : (northReducedField P A_ext t (M t) (Q t)).2.re =
        P.ω * (Q t).im - P.b * ((M t).re + A_ext t) * ((Q t).re ^ 2 - (Q t).im ^ 2 + 1) := by
      simp [northReducedField_def, sq]
    have hQim : (northReducedField P A_ext t (M t) (Q t)).2.im =
        -P.ω * (Q t).re - 2 * P.b * ((M t).re + A_ext t) * (Q t).re * (Q t).im := by
      simp [northReducedField_def, sq]; ring
    fin_cases i
    · change (2 * (northReducedField P A_ext t (M t) (Q t)).2.re * (‖Q t‖ ^ 2 + 1) -
          2 * (Q t).re * (2 * (Q t).re * (northReducedField P A_ext t (M t) (Q t)).2.re +
            2 * (Q t).im * (northReducedField P A_ext t (M t) (Q t)).2.im)) /
          (‖Q t‖ ^ 2 + 1) ^ 2 =
        (sphereMBEField P A_ext t (M t) (invNorthStereo (Q t))).2 0
      simp only [sphereMBEField_snd_apply, Fin.isValue, Matrix.cons_val_zero,
        invNorthStereo_apply_one, invNorthStereo_apply_two, hQre, hQim, ← hQ_sq]
      field_simp [hden']; ring
    · change (2 * (northReducedField P A_ext t (M t) (Q t)).2.im * (‖Q t‖ ^ 2 + 1) -
          2 * (Q t).im * (2 * (Q t).re * (northReducedField P A_ext t (M t) (Q t)).2.re +
            2 * (Q t).im * (northReducedField P A_ext t (M t) (Q t)).2.im)) /
          (‖Q t‖ ^ 2 + 1) ^ 2 =
        (sphereMBEField P A_ext t (M t) (invNorthStereo (Q t))).2 1
      simp only [sphereMBEField_snd_apply, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, invNorthStereo_apply_zero, hQre, hQim, ← hQ_sq]
      field_simp [hden']; ring
    · change (2 * (2 * (Q t).re * (northReducedField P A_ext t (M t) (Q t)).2.re +
            2 * (Q t).im * (northReducedField P A_ext t (M t) (Q t)).2.im)) /
          (‖Q t‖ ^ 2 + 1) ^ 2 =
        (sphereMBEField P A_ext t (M t) (invNorthStereo (Q t))).2 2
      simp only [sphereMBEField_snd_apply, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, invNorthStereo_apply_zero, hQre, hQim, ← hQ_sq]
      field_simp [hden']; ring
  exact h1.prodMk h2

/-- Inverse interaction pullback from `P.p • northIntField` back to `northReducedField`. -/
lemma hasDerivWithinAt_northReduced_of_northInt {P : MBEParams} (hp : P.p ≠ 0)
    {A_ext : ℝ → ℝ} {𝔐 𝔔 : ℝ → ℂ} {s : Set ℝ} {t : ℝ}
    (hsol : HasDerivWithinAt (fun τ ↦ (𝔐 τ, 𝔔 τ))
      (P.p • northIntField P A_ext t (𝔐 t, 𝔔 t)) s t) :
    let M : ℝ → ℂ := fun τ ↦ rotComplex P.Ω (-τ) (𝔐 τ)
    let Q : ℝ → ℂ := fun τ ↦ rotComplex P.ω (-τ) (𝔔 τ)
    HasDerivWithinAt (fun τ ↦ (M τ, Q τ)) (northReducedField P A_ext t (M t) (Q t)) s t := by
  intro M Q
  have hsol_fst : HasDerivWithinAt 𝔐 (P.p • northIntField P A_ext t (𝔐 t, 𝔔 t)).1 s t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have hsol_snd : HasDerivWithinAt 𝔔 (P.p • northIntField P A_ext t (𝔐 t, 𝔔 t)).2 s t :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hsol
  have hasNegDeriv {r : ℝ} {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivWithinAt f f' s t) :
      HasDerivWithinAt (fun τ ↦ rotComplex r (-τ) (f τ))
        (-Complex.I * (r : ℂ) * rotComplex r (-t) (f t) + rotComplex r (-t) f') s t := by
    have he : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * ((-τ : ℝ) : ℂ)))
        (-Complex.I * (r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * ((-t : ℝ) : ℂ))) t := by
      have harg : HasDerivAt (fun τ : ℝ ↦ Complex.I * (r : ℂ) * ((-τ : ℝ) : ℂ))
          (-Complex.I * (r : ℂ)) t := by
        simpa using (((hasDerivAt_id t).neg.ofReal_comp).const_mul (Complex.I * (r : ℂ)))
      exact harg.cexp.congr_deriv (by ring)
    refine (he.hasDerivWithinAt.mul hf).congr_deriv ?_; simp only [rotComplex_def]; ring
  have hγ : (P.p : ℂ) * (P.γ₁ : ℂ) = (P.γ : ℂ) := by
    rw [MBEParams.γ₁_def]; push_cast; field_simp [hp]
  have hv : (P.p : ℂ) * (P.vka₁ : ℂ) = (P.vkaTilde : ℂ) := by
    rw [MBEParams.vka₁_def, MBEParams.vkaTilde_def, MBEParams.vka_def]; push_cast; ring
  have hb : (P.p : ℂ) * (P.b₁ : ℂ) = (P.b : ℂ) := by
    rw [MBEParams.b₁_def, MBEParams.b_def, MBEParams.vka_def]; push_cast; ring
  have h1 : HasDerivWithinAt M (northReducedField P A_ext t (M t) (Q t)).1 s t := by
    refine (hasNegDeriv hsol_fst).congr_deriv ?_
    dsimp [M, Q]
    rw [northIntF_def, northReducedField_def]
    simp only [rotComplex_def]
    have he1 : Complex.exp (Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    have hnorm : ‖Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔔 t‖ = ‖𝔔 t‖ := by
      rw [← rotComplex_def, norm_rotComplex]
    rw [hnorm]
    linear_combination -Complex.I *
        ((Complex.exp (Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔐 t).im : ℂ) * hγ +
      Complex.I * (((Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔔 t).im /
        (‖𝔔 t‖ ^ 2 + 1) : ℝ) : ℂ) * hv +
      Complex.I * (-(P.p : ℂ) * ((P.γ₁ : ℂ) *
        ((Complex.exp (Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔐 t).im : ℂ) -
        (P.vka₁ : ℂ) * (((Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔔 t).im /
          (‖𝔔 t‖ ^ 2 + 1) : ℝ) : ℂ))) * he1
  have h2 : HasDerivWithinAt Q (northReducedField P A_ext t (M t) (Q t)).2 s t := by
    refine (hasNegDeriv hsol_snd).congr_deriv ?_
    dsimp [M, Q]
    rw [northIntG_def, northReducedField_def]
    simp only [rotComplex_def]
    have he2 : Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    have he4 : Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)) *
        Complex.exp (-2 * Complex.I * (P.ω : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) ^ 2 := by
      rw [← Complex.exp_add, ← Complex.exp_add, sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hLHS :
        -Complex.I * (P.ω : ℂ) * (Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔔 t) +
          Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) *
            ((P.p : ℂ) * (-(P.b₁ : ℂ) * Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)) *
              (((Complex.exp (Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔐 t).re +
                A_ext t : ℝ) : ℂ) *
              (Complex.exp (-2 * Complex.I * (P.ω : ℂ) * (t : ℂ)) * 𝔔 t ^ 2 + 1))) =
        -Complex.I * (P.ω : ℂ) * (Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔔 t) -
          (P.p : ℂ) * (P.b₁ : ℂ) *
            (((Complex.exp (Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔐 t).re +
              A_ext t : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)) *
              Complex.exp (-2 * Complex.I * (P.ω : ℂ) * (t : ℂ))) * 𝔔 t ^ 2 +
              (Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)))) := by
      ring
    rw [hLHS, he4, he2, Complex.ofReal_mul]
    linear_combination
      -(((Complex.exp (Complex.I * (P.Ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔐 t).re +
          A_ext t : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * (P.ω : ℂ) * ((-t : ℝ) : ℂ)) * 𝔔 t) ^ 2 + 1) * hb
  exact h1.prodMk h2

private lemma sphere_compact_averaging {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    let K_sph : Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
      closedBall (0 : ℂ) R ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    ∃ C > (0 : ℝ), ∃ p₀ > (0 : ℝ), ∀ p ∈ Ioc (0 : ℝ) p₀,
      ∀ y ybar : ℝ → (ℂ × EuclideanSpace ℝ (Fin 3)),
        (∀ t ∈ Icc 0 p⁻¹, y t ∈ K_sph) → (∀ t ∈ Icc 0 p⁻¹, ybar t ∈ K_sph) →
        ContinuousOn y (Icc 0 p⁻¹) → ContinuousOn ybar (Icc 0 p⁻¹) →
        (∀ t ∈ Ico 0 p⁻¹,
          HasDerivWithinAt y (p • sphereIntField P₁ pumping.eval t (y t).1 (y t).2) (Ici 0) t) →
        (∀ t ∈ Ico 0 p⁻¹, HasDerivWithinAt ybar (p • avgSphereField P₁ pumping.resAmp (ybar t))
          (Ici 0) t) →
        ∀ t ∈ Icc 0 p⁻¹, ‖y t - ybar t‖ ≤ C * (‖y 0 - ybar 0‖ + Real.sqrt p) := by
  intro P₁ K_sph
  have hK_cpt : IsCompact K_sph := (isCompact_closedBall (0 : ℂ) R).prod (isCompact_sphere _ _)
  let R_cov : ℝ := max R 1 + 1
  have hR_cov : 0 ≤ R_cov := by positivity
  let U : Unit → Set (ℂ × EuclideanSpace ℝ (Fin 3)) := fun _ ↦
    ball (0 : ℂ × EuclideanSpace ℝ (Fin 3)) R_cov
  have hU_open : ∀ _ : Unit, IsOpen (U ()) := fun _ ↦ isOpen_ball
  have hU_cover : K_sph ⊆ ⋃ i : Unit, U i := fun Z hZ ↦ by
    rw [mem_iUnion]; refine ⟨(), mem_ball_zero_iff.2 ?_⟩
    rw [Prod.norm_def]
    have hZ1 : ‖Z.1‖ ≤ R := mem_closedBall_zero_iff.1 hZ.1
    have hZ2 : ‖Z.2‖ = 1 := mem_sphere_zero_iff_norm.1 hZ.2
    linarith [max_le (hZ1.trans (le_max_left R 1)) (hZ2.le.trans (le_max_right R 1))]
  obtain ⟨M_A, hM_A, hA_bd⟩ := pumping.bounded_eval
  obtain ⟨L_v, hL_v⟩ := lipschitzOnWith_sphereIntField P₁ hA_bd hM_A hR_cov
  obtain ⟨L_vb, hL_vb⟩ := lipschitzOnWith_avgSphereField P₁ pumping.resAmp hR_cov
  have hv_loc : ∀ _ : Unit, ∃ L : ℝ≥0, ∀ t ≥ (0 : ℝ),
      LipschitzOnWith L (fun Z : ℂ × EuclideanSpace ℝ (Fin 3) ↦
        sphereIntField P₁ pumping.eval t Z.1 Z.2) (U ()) :=
    fun _ ↦ ⟨L_v, fun t _ ↦ (hL_v t).mono ball_subset_closedBall⟩
  have hvbar_loc : ∀ _ : Unit, ∃ L : ℝ≥0,
      LipschitzOnWith L (avgSphereField P₁ pumping.resAmp) (U ()) :=
    fun _ ↦ ⟨L_vb, hL_vb.mono ball_subset_closedBall⟩
  let B_v : ℝ := (|P₁.γ₁| * R + P₁.vka₁) + 5 * P₁.b₁ * (R + M_A)
  have hv_bdd : ∀ t ≥ (0 : ℝ), ∀ Z ∈ K_sph,
      ‖sphereIntField P₁ pumping.eval t Z.1 Z.2‖ ≤ B_v := fun t _ Z hZ ↦ by
    have hZ1 : ‖Z.1‖ ≤ R := mem_closedBall_zero_iff.1 hZ.1
    have hZ2 (i : Fin 3) : |Z.2 i| ≤ 1 := by
      have h := PiLp.norm_apply_le Z.2 i
      rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 hZ.2] at h; exact h
    have hexp : ‖Complex.exp (Complex.I * (P₁.Ω : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (P₁.Ω : ℂ) * (t : ℂ) = ((P₁.Ω * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hφ : |(rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t| ≤ R + M_A :=
      (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans
        (by rw [norm_rotComplex]; exact hZ1)) (hA_bd t))
    have hfst : ‖(sphereIntField P₁ pumping.eval t Z.1 Z.2).1‖ ≤ |P₁.γ₁| * R + P₁.vka₁ := by
      rw [sphereIntField_def]; dsimp only
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hexp, one_mul]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(P₁.γ₁ : ℂ) * ((rotComplex P₁.Ω (-t) Z.1).im : ℂ)‖ ≤ |P₁.γ₁| * R := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((Complex.abs_im_le_norm _).trans (by rw [norm_rotComplex]; exact hZ1)) (abs_nonneg _)
      have h2 : ‖((P₁.vka₁ / 2 : ℝ) : ℂ) * ((Real.cos (P₁.ω * t) * Z.2 1 -
          Real.sin (P₁.ω * t) * Z.2 0 : ℝ) : ℂ)‖ ≤ P₁.vka₁ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (half_pos P₁.vka₁_pos).le, Real.norm_eq_abs]
        have hc : |Real.cos (P₁.ω * t) * Z.2 1 - Real.sin (P₁.ω * t) * Z.2 0| ≤ 2 := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
          linarith [mul_le_mul (Real.abs_cos_le_one (P₁.ω * t)) (hZ2 1) (abs_nonneg _) zero_le_one,
            mul_le_mul (Real.abs_sin_le_one (P₁.ω * t)) (hZ2 0) (abs_nonneg _) zero_le_one]
        nlinarith [P₁.vka₁_pos]
      exact add_le_add h1 h2
    have hsnd : ‖(sphereIntField P₁ pumping.eval t Z.1 Z.2).2‖ ≤ 5 * P₁.b₁ * (R + M_A) := by
      have hsq : ‖(sphereIntField P₁ pumping.eval t Z.1 Z.2).2‖ ^ 2 ≤
          (5 * P₁.b₁ * (R + M_A)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [sphereIntField_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have hb0 : |2 * P₁.b₁ * ((rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t) *
            Real.cos (P₁.ω * t) * Z.2 2| ≤ 2 * P₁.b₁ * (R + M_A) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos P₁.b₁_pos]
          calc 2 * P₁.b₁ * |(rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t| *
                |Real.cos (P₁.ω * t)| * |Z.2 2|
              ≤ 2 * P₁.b₁ * (R + M_A) * 1 * 1 := by
                have := P₁.b₁_pos; gcongr
                · exact Real.abs_cos_le_one _
                · exact hZ2 2
            _ = 2 * P₁.b₁ * (R + M_A) := by ring
        have hb1 : |2 * P₁.b₁ * ((rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t) *
            Real.sin (P₁.ω * t) * Z.2 2| ≤ 2 * P₁.b₁ * (R + M_A) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos P₁.b₁_pos]
          calc 2 * P₁.b₁ * |(rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t| *
                |Real.sin (P₁.ω * t)| * |Z.2 2|
              ≤ 2 * P₁.b₁ * (R + M_A) * 1 * 1 := by
                have := P₁.b₁_pos; gcongr
                · exact Real.abs_sin_le_one _
                · exact hZ2 2
            _ = 2 * P₁.b₁ * (R + M_A) := by ring
        have hb2 : |-2 * P₁.b₁ * ((rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t) *
            (Real.cos (P₁.ω * t) * Z.2 0 + Real.sin (P₁.ω * t) * Z.2 1)| ≤
            4 * P₁.b₁ * (R + M_A) := by
          rw [abs_mul, abs_mul, show |-2 * P₁.b₁| = 2 * P₁.b₁ by
            rw [show -2 * P₁.b₁ = -(2 * P₁.b₁) by ring, abs_neg,
              abs_of_pos (mul_pos two_pos P₁.b₁_pos)]]
          have hsum : |Real.cos (P₁.ω * t) * Z.2 0 + Real.sin (P₁.ω * t) * Z.2 1| ≤ 2 := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
            linarith [mul_le_mul (Real.abs_cos_le_one (P₁.ω * t)) (hZ2 0) (abs_nonneg _)
              zero_le_one,
              mul_le_mul (Real.abs_sin_le_one (P₁.ω * t)) (hZ2 1) (abs_nonneg _) zero_le_one]
          calc 2 * P₁.b₁ * |(rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t| *
                |Real.cos (P₁.ω * t) * Z.2 0 + Real.sin (P₁.ω * t) * Z.2 1|
              ≤ 2 * P₁.b₁ * (R + M_A) * 2 := by have := P₁.b₁_pos; gcongr
            _ = 4 * P₁.b₁ * (R + M_A) := by ring
        have sq_le (a b : ℝ) (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
        have s0 := sq_le _ _ hb0; have s1 := sq_le _ _ hb1; have s2 := sq_le _ _ hb2
        have hpos_sq : 0 ≤ (P₁.b₁ * (R + M_A)) ^ 2 := sq_nonneg _
        nlinarith [s0, s1, s2, hpos_sq]
      exact le_of_sq_le_sq hsq (by have := P₁.b₁_pos; positivity)
    rw [Prod.norm_def]; exact max_le (hfst.trans (le_add_of_nonneg_right (by
      have := P₁.b₁_pos; positivity))) (hsnd.trans (le_add_of_nonneg_left (by
      have := P₁.vka₁_pos; positivity)))
  have hv_cont : ∀ Z ∈ K_sph,
      ContinuousOn (fun t ↦ sphereIntField P₁ pumping.eval t Z.1 Z.2) (Ici 0) := fun Z _ ↦ by
    have hcont : Continuous fun t ↦ sphereIntField P₁ pumping.eval t Z.1 Z.2 := by
      have hp_cont := pumping.continuous_eval
      rw [show (fun t ↦ sphereIntField P₁ pumping.eval t Z.1 Z.2) = fun t : ℝ ↦
          (-Complex.I * Complex.exp (Complex.I * (P₁.Ω : ℂ) * (t : ℂ)) *
            ((P₁.γ₁ : ℂ) * ((rotComplex P₁.Ω (-t) Z.1).im : ℂ) - ((P₁.vka₁ / 2 : ℝ) : ℂ) *
              ((Real.cos (P₁.ω * t) * Z.2 1 - Real.sin (P₁.ω * t) * Z.2 0 : ℝ) : ℂ)),
           WithLp.toLp 2 ![2 * P₁.b₁ * ((rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t) *
              Real.cos (P₁.ω * t) * Z.2 2,
             2 * P₁.b₁ * ((rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t) *
              Real.sin (P₁.ω * t) * Z.2 2,
             -2 * P₁.b₁ * ((rotComplex P₁.Ω (-t) Z.1).re + pumping.eval t) *
              (Real.cos (P₁.ω * t) * Z.2 0 + Real.sin (P₁.ω * t) * Z.2 1)]) from
        funext fun t ↦ sphereIntField_def P₁ pumping.eval t Z.1 Z.2]
      refine Continuous.prodMk ?_ ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
      · refine Continuous.mul ?_ (Continuous.sub ?_ ?_)
        · fun_prop
        · refine continuous_const.mul (Complex.continuous_ofReal.comp
            (Complex.continuous_im.comp ?_))
          simp only [rotComplex_def]; fun_prop
        · fun_prop
      · fin_cases i <;> simp only [rotComplex_def] <;> fun_prop
    exact hcont.continuousOn
  obtain ⟨C_kbm, hCkbm, hord⟩ :=
    exists_hasKBMOrderBound_sphereIntField_on_sphere_withRatio hres pumping r hr R
  have hkbm : ∀ p ∈ Ioc (0 : ℝ) 1,
      ODE.HasKBMOrderBound (fun t (Z : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
          sphereIntField P₁ pumping.eval t Z.1 Z.2)
        (avgSphereField P₁ pumping.resAmp) K_sph p (C_kbm * p) := fun p hp ↦ by
    have h := hord p hp.1 hp.1
    rw [show (fun t (Z : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
        sphereIntField (P₀.withRatio p r hp.1 hr) pumping.eval t Z.1 Z.2) =
        fun t (Z : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
        sphereIntField P₁ pumping.eval t Z.1 Z.2 from
      funext fun t ↦ funext fun Z ↦ withRatio_sphereIntField P₀ hp.1 hr pumping.eval t Z.1 Z.2,
      show avgSphereField (P₀.withRatio p r hp.1 hr) pumping.resAmp =
        avgSphereField P₁ pumping.resAmp from
      funext fun Z ↦ withRatio_avgSphereField P₀ hp.1 hr pumping.resAmp Z] at h
    exact h
  exact ODE.compact_averaging_bigO (ρ := fun x z ↦ ‖x - z‖) hK_cpt one_pos one_pos
    (fun x _ z _ ↦ ⟨by linarith [norm_nonneg (x - z)], by linarith [norm_nonneg (x - z)]⟩)
    hU_open hU_cover hv_loc hv_bdd hv_cont hU_open hU_cover hvbar_loc hCkbm one_pos hkbm

private lemma rot_sphere_sol_props {P₀ : MBEParams} (pumping : QuasiperiodicPumping P₀.Ω)
    {r p R_M : ℝ} (hp : 0 < p) (hr : 0 < r)
    {X₀ : PhasePoint} (hC₁ : X₀.C₁ ≠ 0) {X : ℝ → AmbientState}
    (hX : IsMBESolution (P₀.withRatio p r hp hr) pumping.eval X) (hX0 : X 0 = X₀.toAmbient)
    (hRM : ∀ t ≥ (0 : ℝ), ‖maxwellComplex P₀ (X t).1 (X t).2.1‖ ≤ R_M) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    let M : ℝ → ℂ := fun t ↦ maxwellComplex P₀ (X t).1 (X t).2.1
    let y_sph : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ hopfVec (WithLp.toLp 2 ![(X t).2.2.1, (X t).2.2.2])
    let y_rot : ℝ → (ℂ × EuclideanSpace ℝ (Fin 3)) :=
      fun t ↦ (rotComplex P₀.Ω t (M t), xyRot P₀.ω t (y_sph t))
    (∀ t ≥ (0 : ℝ),
      y_rot t ∈ closedBall (0 : ℂ) R_M ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ContinuousOn y_rot (Ici 0) ∧
    (∀ t ≥ (0 : ℝ),
      HasDerivWithinAt y_rot (p • sphereIntField P₁ pumping.eval t (y_rot t).1 (y_rot t).2)
        (Ici 0) t) ∧
    y_rot 0 = (maxwellComplex P₀ X₀.A X₀.B, invNorthStereo (northStereo X₀.2.2)) := by
  intro P₁ M y_sph y_rot
  let P := P₀.withRatio p r hp hr
  have hmem : ∀ t ≥ (0 : ℝ),
      y_rot t ∈ closedBall (0 : ℂ) R_M ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun t ht ↦ ⟨mem_closedBall_zero_iff.2 (by dsimp [y_rot]; rw [norm_rotComplex]; exact hRM t ht),
      xyRot_mem_sphere (hopfVec_withLp_mem_sphere (normSq_C_eq_one_of_isMBESolution hX hX0 ht))⟩
  have hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt y_rot
      (p • sphereIntField P₁ pumping.eval t (y_rot t).1 (y_rot t).2) (Ici 0) t := fun t ht ↦ by
    have hs1 := hasDerivWithinAt_sphereMBE_of_isMBESolutionOn hX ht
    have hs2 := hasDerivWithinAt_sphereInt_of_sphereMBE (P := P) hp.ne' hs1
    refine hs2.congr_deriv ?_
    change P.p • sphereIntField P pumping.eval t (y_rot t).1 (y_rot t).2 = _
    rw [MBEParams.withRatio_p, withRatio_sphereIntField]
  have hcont : ContinuousOn y_rot (Ici 0) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have h0 : y_rot 0 = (maxwellComplex P₀ X₀.A X₀.B, invNorthStereo (northStereo X₀.2.2)) := by
    dsimp [y_rot, M, y_sph]; rw [rotComplex_zero, xyRot_zero, hX0]
    refine Prod.ext rfl ?_
    have hX0C : ‖X₀.C₁‖ ^ 2 + ‖X₀.C₂‖ ^ 2 = 1 := X₀.normSq_C_eq_one
    have hmem0 : hopfVec (WithLp.toLp 2 ![X₀.C₁, X₀.C₂]) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := hopfVec_withLp_mem_sphere hX0C
    have h2 : hopfVec (WithLp.toLp 2 ![X₀.C₁, X₀.C₂]) 2 ≠ 1 := by
      rw [hopfVec_two_eq_one_sub_two_normSq hX0C]
      linarith [sq_pos_of_pos (norm_pos_iff.2 hC₁)]
    have hinv := invNorthStereo_northStereoOfSphere hmem0 h2
    have hX0_vec : X₀.2.2.1 = WithLp.toLp 2 ![X₀.C₁, X₀.C₂] := by ext i; fin_cases i <;> rfl
    have hN : northStereoOfSphere (hopfVec (WithLp.toLp 2 ![X₀.C₁, X₀.C₂])) =
        northStereo X₀.2.2 := by
      rw [northStereoOfSphere_hopfVec_eq_div hX0C hC₁, northStereo_eq_div]; rfl
    rw [hN] at hinv; exact hinv.symm
  exact ⟨hmem, hcont, hderiv, h0⟩

private lemma recover_stereo_of_sphere_close {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    {X : ℝ → AmbientState} {t δ_pole : ℝ} (hδ : 0 < δ_pole)
    (hC_eq : ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 = 1)
    {M_r Q_r : ℂ} {M_t : ℂ} {z_t : EuclideanSpace ℝ (Fin 3)}
    (hz_eq : (M_t, z_t) =
      (rotComplex P₀.Ω t (maxwellComplex P₀ (X t).1 (X t).2.1),
        xyRot P₀.ω t (hopfVec (WithLp.toLp 2 ![(X t).2.2.1, (X t).2.2.2]))))
    (hQr_bd : invNorthStereo Q_r 2 ≤ 1 - 2 * δ_pole)
    (hclose : ‖(M_t, z_t) - (M_r, invNorthStereo Q_r)‖ ≤ δ_pole / 2) :
    (X t).2.2.1 ≠ 0 ∧
      ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ +
        ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤
        (1 + (2 / δ_pole + 1 / δ_pole ^ 2)) * ‖(M_t, z_t) - (M_r, invNorthStereo Q_r)‖ := by
  have hz_fst : M_t = rotComplex P₀.Ω t (maxwellComplex P₀ (X t).1 (X t).2.1) :=
    congrArg Prod.fst hz_eq
  have hz_snd : z_t = xyRot P₀.ω t (hopfVec (WithLp.toLp 2 ![(X t).2.2.1, (X t).2.2.2])) :=
    congrArg Prod.snd hz_eq
  have hz_mem : z_t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [hz_snd]; exact xyRot_mem_sphere (hopfVec_withLp_mem_sphere hC_eq)
  have hz2_sub : |z_t 2 - invNorthStereo Q_r 2| ≤ ‖(M_t, z_t) - (M_r, invNorthStereo Q_r)‖ :=
    (PiLp.norm_apply_le (z_t - invNorthStereo Q_r) 2).trans (le_max_right _ _)
  have hz2_le : z_t 2 ≤ 1 - δ_pole := by linarith [(abs_le.1 (hz2_sub.trans hclose)).2]
  have hy_sph2 : hopfVec (WithLp.toLp 2 ![(X t).2.2.1, (X t).2.2.2]) 2 = z_t 2 := by
    have hz2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hz_snd
    simpa only [xyRot_apply_two] using hz2.symm
  have hC₁_ne : (X t).2.2.1 ≠ 0 := by
    rw [hopfVec_two_eq_one_sub_two_normSq hC_eq] at hy_sph2
    have hpos : 0 < ‖(X t).2.2.1‖ ^ 2 := by linarith
    exact norm_ne_zero_iff.1 (by nlinarith [norm_nonneg (X t).2.2.1])
  have hM_eq : ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ = ‖M_t - M_r‖ := by
    rw [← norm_rotComplex P₀.Ω t, rotComplex_def, mul_sub, ← rotComplex_def, ← hz_fst,
      ← rotComplex_def, rotComplex_cancel_neg]
  have hQ_eq : (X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r =
      rotComplex P₀.ω (-t)
        (northStereoOfSphere z_t - northStereoOfSphere (invNorthStereo Q_r)) := by
    have hn1 : northStereoOfSphere (invNorthStereo Q_r) = Q_r :=
      northStereoOfSphere_invNorthStereo Q_r
    have hn2 : northStereoOfSphere (hopfVec (WithLp.toLp 2 ![(X t).2.2.1, (X t).2.2.2])) =
        (X t).2.2.2 / (X t).2.2.1 := northStereoOfSphere_hopfVec_eq_div hC_eq hC₁_ne
    rw [hz_snd, northStereoOfSphere_xyRot P₀ t, hn2, hn1, hres, rotComplex_def, rotComplex_def,
      rotComplex_def, mul_sub, ← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (P₀.ω : ℂ) * ((-t : ℝ) : ℂ) + Complex.I * (P₀.ω : ℂ) * (t : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  have hQr2_le : invNorthStereo Q_r 2 ≤ 1 - δ_pole := by linarith
  have hlip := (lipschitzOn_northStereoOfSphere_of_le hδ).dist_le_mul
    z_t ⟨hz_mem, hz2_le⟩ (invNorthStereo Q_r) ⟨invNorthStereo_mem_sphere Q_r, hQr2_le⟩
  rw [dist_eq_norm, dist_eq_norm] at hlip
  have hQ_norm : ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤
      (2 / δ_pole + 1 / δ_pole ^ 2) * ‖(M_t, z_t) - (M_r, invNorthStereo Q_r)‖ := by
    rw [hQ_eq, norm_rotComplex]
    have hrhs : ‖z_t - invNorthStereo Q_r‖ ≤ ‖(M_t, z_t) - (M_r, invNorthStereo Q_r)‖ :=
      le_max_right _ _
    have hlip' : ‖northStereoOfSphere z_t - northStereoOfSphere (invNorthStereo Q_r)‖ ≤
        (2 / δ_pole + 1 / δ_pole ^ 2) * ‖z_t - invNorthStereo Q_r‖ := hlip
    exact hlip'.trans (mul_le_mul_of_nonneg_left hrhs (by positivity))
  have hM_norm : ‖M_t - M_r‖ ≤ ‖(M_t, z_t) - (M_r, invNorthStereo Q_r)‖ := le_max_left _ _
  refine ⟨hC₁_ne, ?_⟩
  nlinarith [hM_eq, hM_norm, hQ_norm]

/-- Shared finite-time `[0, p⁻¹]` sphere-averaging tracking theorem for any curve `(Mbar, Qbar)`
solving `p • avgResField` inside `closedBall (0 : ℂ × ℂ) B`. -/
theorem sphere_avg_track_on_Icc {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    ∃ C > (0 : ℝ), ∃ p₀ > (0 : ℝ), ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
      (X₀ : PhasePoint), X₀.C₁ ≠ 0 →
      (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∈ closedBall (0 : ℂ × ℂ) B →
      ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
      X 0 = X₀.toAmbient →
      ∀ (Mbar Qbar : ℝ → ℂ),
        (Mbar 0, Qbar 0) = (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) →
        (∀ t ∈ Icc (0 : ℝ) p⁻¹, (Mbar t, Qbar t) ∈ closedBall (0 : ℂ × ℂ) B) →
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ (Mbar τ, Qbar τ))
          (p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)) (Ici 0) t) →
        ∀ t ∈ Icc (0 : ℝ) p⁻¹,
          (X t).2.2.1 ≠ 0 ∧
          ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) (Mbar t)‖ +
            ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) (Qbar t)‖ ≤
            C * Real.sqrt p := by
  intro P₁
  let R_init : ℝ := (max 1 P₀.Ω) ^ 2 * B ^ 2
  obtain ⟨R_M, hRM_nn, hRM⟩ := uniform_maxwellComplex_bound P₀.hΩ P₀.hc P₀.ω_pos r
    (by positivity : 0 ≤ R_init)
  let R := max R_M B
  have hR_nn : 0 ≤ R := le_trans hRM_nn (le_max_left _ _)
  obtain ⟨C_avg, hC_avg, p_avg, hp_avg, havg⟩ := sphere_compact_averaging hres pumping hr hR_nn
  let δ_pole : ℝ := 1 / (B ^ 2 + 1)
  have hδ : 0 < δ_pole := by positivity
  let p₀ := min (min p_avg (2 * P₀.Ω * r)) ((δ_pole / (2 * C_avg)) ^ 2)
  have hp₀_pos : 0 < p₀ :=
    lt_min (lt_min hp_avg (by have := P₀.hΩ; positivity)) (sq_pos_of_pos (by positivity))
  let K_lip : ℝ := 1 + (2 / δ_pole + 1 / δ_pole ^ 2)
  refine ⟨K_lip * C_avg + 1, by positivity, p₀, hp₀_pos,
    fun p hp X₀ hC₁ hX₀B X hX hX0 Mbar Qbar hbar0 hbar_mem hbar_deriv t ht ↦ ?_⟩
  let P := P₀.withRatio p r hp.1 hr
  have hp_avg_mem : p ∈ Ioc 0 p_avg :=
    ⟨hp.1, hp.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hp_bd : p ≤ 2 * P₀.Ω * r := hp.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ : P.γ ≤ 2 * P.Ω := by
    rw [MBEParams.withRatio_γ, MBEParams.withRatio_Ω, div_le_iff₀ hr]; exact hp_bd
  have hX₀AB : X₀.A ^ 2 + X₀.B ^ 2 ≤ R_init := by
    have hM0_bd : ‖maxwellComplex P₀ X₀.A X₀.B‖ ≤ B :=
      (le_max_left _ _).trans (mem_closedBall_zero_iff.1 hX₀B)
    have hM_sq : X₀.A ^ 2 + (X₀.B / P₀.Ω) ^ 2 ≤ B ^ 2 := by
      have h1 : ‖maxwellComplex P₀ X₀.A X₀.B‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hM0_bd 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, maxwellComplex_re,
        maxwellComplex_im] at h1
      nlinarith [show X₀.A ^ 2 + (X₀.B / P₀.Ω) ^ 2 =
        X₀.A * X₀.A + X₀.B / P₀.Ω * (X₀.B / P₀.Ω) by ring]
    have hΩ1 : X₀.B ^ 2 ≤ P₀.Ω ^ 2 * (X₀.B / P₀.Ω) ^ 2 := by field_simp [P₀.hΩ.ne']; rfl
    have h1 : X₀.A ^ 2 ≤ (max 1 P₀.Ω) ^ 2 * X₀.A ^ 2 := by
      have hm : 1 ≤ (max 1 P₀.Ω) ^ 2 := by nlinarith [le_max_left 1 P₀.Ω]
      exact le_mul_of_one_le_left (sq_nonneg _) hm
    have h2 : X₀.B ^ 2 ≤ (max 1 P₀.Ω) ^ 2 * (X₀.B / P₀.Ω) ^ 2 :=
      hΩ1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ P₀.hΩ.le (le_max_right 1 P₀.Ω) 2)
        (sq_nonneg _))
    dsimp [R_init]; nlinarith
  have hRM_t : ∀ τ ≥ (0 : ℝ), ‖maxwellComplex P₀ (X τ).1 (X τ).2.1‖ ≤ R := fun τ hτ ↦ by
    have hC0 : ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 = 1 := by rw [hX0]; exact X₀.normSq_C_eq_one
    have hAB0 : (X 0).1 ^ 2 + (X 0).2.1 ^ 2 ≤ R_init := by rw [hX0]; exact hX₀AB
    have hpγ : |P.p| / P.γ = r := by
      rw [MBEParams.withRatio_p, MBEParams.withRatio_γ, abs_of_pos hp.1]
      field_simp [hp.1.ne', hr.ne']
    exact (hRM P rfl rfl rfl hγ hpγ pumping.eval X hX hC0 hAB0 τ hτ).trans (le_max_left _ _)
  obtain ⟨hy_mem, hy_cont, hy_deriv, hy0_rot⟩ :=
    rot_sphere_sol_props pumping hp.1 hr hC₁ hX hX0 hRM_t
  let y_rot : ℝ → (ℂ × EuclideanSpace ℝ (Fin 3)) := fun τ ↦
    (rotComplex P₀.Ω τ (maxwellComplex P₀ (X τ).1 (X τ).2.1),
      xyRot P₀.ω τ (hopfVec (WithLp.toLp 2 ![(X τ).2.2.1, (X τ).2.2.2])))
  let ybar : ℝ → (ℂ × EuclideanSpace ℝ (Fin 3)) := fun τ ↦ (Mbar τ, invNorthStereo (Qbar τ))
  have hybar_mem : ∀ τ ∈ Icc (0 : ℝ) p⁻¹,
      ybar τ ∈ closedBall (0 : ℂ) R ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun τ hτ ↦ by
    have hM_bd : ‖Mbar τ‖ ≤ B := (le_max_left _ _).trans (mem_closedBall_zero_iff.1 (hbar_mem τ hτ))
    exact ⟨mem_closedBall_zero_iff.2 (hM_bd.trans (le_max_right _ _)), invNorthStereo_mem_sphere _⟩
  have hybar_deriv : ∀ τ ≥ (0 : ℝ),
      HasDerivWithinAt ybar (p • avgSphereField P₁ pumping.resAmp (ybar τ)) (Ici 0) τ :=
    fun τ hτ ↦ hasDerivWithinAt_sphereAvg_of_avgRes (hbar_deriv τ hτ)
  have hybar_cont : ContinuousOn ybar (Icc 0 p⁻¹) :=
    fun τ hτ ↦ ((hybar_deriv τ hτ.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hbd := havg p hp_avg_mem y_rot ybar (fun τ hτ ↦ hy_mem τ hτ.1) hybar_mem
    (hy_cont.mono Icc_subset_Ici_self) hybar_cont (fun τ hτ ↦ hy_deriv τ hτ.1)
    (fun τ hτ ↦ hybar_deriv τ hτ.1) t ht
  have hy0_eq : y_rot 0 - ybar 0 = 0 := by
    have h0_eq : y_rot 0 = (maxwellComplex P₀ X₀.A X₀.B, invNorthStereo (northStereo X₀.2.2)) :=
      hy0_rot
    have hb0_eq : ybar 0 = (maxwellComplex P₀ X₀.A X₀.B, invNorthStereo (northStereo X₀.2.2)) := by
      have hM0 : Mbar 0 = maxwellComplex P₀ X₀.A X₀.B := congrArg Prod.fst hbar0
      have hQ0 : Qbar 0 = northStereo X₀.2.2 := congrArg Prod.snd hbar0
      dsimp [ybar]; rw [hM0, hQ0]
    rw [h0_eq, hb0_eq, sub_self]
  rw [hy0_eq, norm_zero, zero_add] at hbd
  have hQbar_bd : ‖Qbar t‖ ≤ B :=
    (le_max_right _ _).trans (mem_closedBall_zero_iff.1 (hbar_mem t ht))
  have hQbar2 : invNorthStereo (Qbar t) 2 ≤ 1 - 2 * δ_pole := by
    rw [invNorthStereo_apply_two]
    have hden_pos : 0 < ‖Qbar t‖ ^ 2 + 1 := by positivity
    have hden_le : ‖Qbar t‖ ^ 2 + 1 ≤ B ^ 2 + 1 := by nlinarith [norm_nonneg (Qbar t)]
    have hinv_ge : δ_pole ≤ 1 / (‖Qbar t‖ ^ 2 + 1) := by
      dsimp [δ_pole]; exact one_div_le_one_div_of_le hden_pos hden_le
    rw [show (‖Qbar t‖ ^ 2 - 1) / (‖Qbar t‖ ^ 2 + 1) = 1 - 2 * (1 / (‖Qbar t‖ ^ 2 + 1)) by
      field_simp [hden_pos.ne']; ring]
    linarith
  have hsqrt_le : C_avg * Real.sqrt p ≤ δ_pole / 2 := by
    have hp_sq : p ≤ (δ_pole / (2 * C_avg)) ^ 2 := hp.2.trans (min_le_right _ _)
    have hsqrt : Real.sqrt p ≤ δ_pole / (2 * C_avg) :=
      (Real.sqrt_le_sqrt hp_sq).trans_eq (Real.sqrt_sq (by positivity))
    calc C_avg * Real.sqrt p ≤ C_avg * (δ_pole / (2 * C_avg)) :=
          mul_le_mul_of_nonneg_left hsqrt hC_avg.le
      _ = δ_pole / 2 := by field_simp [hC_avg.ne']
  obtain ⟨hC₁_t, hsum⟩ := recover_stereo_of_sphere_close hres hδ
    (normSq_C_eq_one_of_isMBESolution hX hX0 ht.1) rfl hQbar2 (hbd.trans hsqrt_le)
  refine ⟨hC₁_t, hsum.trans ?_⟩
  have hmul : K_lip * ‖y_rot t - ybar t‖ ≤ K_lip * (C_avg * Real.sqrt p) :=
    mul_le_mul_of_nonneg_left hbd (by positivity)
  nlinarith [Real.sqrt_nonneg p]

end SphereBridges

end Papers.arxiv_2603_17888
