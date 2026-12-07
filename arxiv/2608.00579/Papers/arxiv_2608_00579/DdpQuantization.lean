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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2608_00579.Defs
public import Papers.arxiv_2608_00579.EllipticCycleIntegrals
public import Papers.arxiv_2608_00579.EllipticModuliAndDualities
public import Papers.arxiv_2608_00579.ErrataAndWitnesses
public import Papers.arxiv_2608_00579.HarmonicCanardWKB
public import Papers.arxiv_2608_00579.SfpModifiedPhase

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# DDP Quantization, Band-Center Convergence & Regime-Boundary Degenerations

This module instantiates the Dillinger–Delabaere–Pham (DDP) monodromy matrix and quantization
condition on the RSJ cycle action integrals (`§5.1`, Appendix E, `main.tex:655–688, 949–954,
1037–1050`):

1. **RSJ DDP instantiations (`2FP` and `SFP`)**:
   - `rsj2FP_ddpMonodromy_half_trace`: instantiates `ddpMonodromy γ θ₁ θ₂` at
     `θ₁ = I_α / (2 ω)`, `θ₂ = (I_α - 2π B) / (2 ω)`, `γ = I_β / (2 ω) = S_inst / ω`, proving
     `det = 1`, exact discriminant `cos(π B / ω) + 2 s(γ)² cos θ₁ cos θ₂`
     (`eq:RSJ-2FP-discriminant`), and comparison against the gauge-dropped `U = 0` trace
     `cos((I_α - π B) / ω)`.
   - `rsjSFP_ddpMonodromy_half_trace`: in the `A > 0, B > 0` SFP regime, `θ₂ = 0` reduces the DDP
     discriminant to `(1 + 2 s(γ)²) cos θ₁` at the SFP barrier exponent
     `γ = (∫_{τ_-}^π √(1 - (B + A cos τ)²) dτ) / (2 ω) = S_inst / (2 ω)` (where `Re I_β = S_inst`
     and `Im I_α = 0` gives `γ_paper = 2 Re I_β / (2 ω) = 2 γ`), with exact edge width
     `|cos θ₁| = 1 / (1 + 2 s(γ)²) ~ (1 / 2) e^{-2 γ} = (1 / 2) e^{-S_inst / ω}`
     (`ddpS_bandEdge_width_tendsto`, comparing SFP `e^{-S_inst / ω}` vs. 2FP `e^{-2 S_inst / ω}`,
     `main.tex:619–620, 687, 1050`).
2. **Band-edge quantization & thick-barrier limit (`ω → 0⁺`)** (`main.tex:662–672`):
   - `ddpBandEdge_abs_discriminant_eq_one_iff`, `ddpBand_center_quantization_iff`,
     `ddpGap_center_quantization_iff`, `ddp_bandEdge_cos_zero_exact`;
   - `ddp_thickBarrier_sSq_tendsto`, `ddpS_bandEdge_width_tendsto`,
     `ddp_thickBarrier_cos_prod_tendsto_zero`, `ddp_asymp_vs_exact_half_trace`;
   - `rsj2FP_band_gap_center_iff`, `rsjSFP_band_gap_center_iff`,
     `rsj2FP_thickBarrier_omega_tendsto_zero`, `rsjSFP_thickBarrier_omega_tendsto_zero`: direct RSJ
     instantiations on `rsjAlphaIntegral A B`, `rsjBetaIntegral A B / (2 ω)`, and the real SFP
     barrier action (`NeBot` band-restricted thick-barrier limits as `ω → 0⁺`).
3. **Regime-boundary degenerations & joint non-vacuity** (`main.tex:687, 949–954`):
   - `rsjBoundary_2FP_to_SFP_moduli_tendsto`: `k_α² → 0` and `k_β² → 1` as `A → (1 + |B|)⁺`;
   - `rsjBoundary_SFP_to_NFPt_tendsto`: for `1 < B`, `(k')² → 1`, `τ₋ → π`, and the real SFP
     instanton integral `∫_{τ₋}^π √(1 - (B + A cos τ)²) dτ → 0` as `A → (B - 1)⁺`;
   - `rsjDDP_regimes_nonvacuous`: concrete witness inhabiting `2FP` and `SFP` DDP realizations.

## Source correspondence

* `main.tex` (§5.1 lines 655–688; Appendix D lines 949–954;
  Appendix E lines 1037–1050).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Matrix Real Topology
open Filter Matrix

/-! ### 1. RSJ `2FP` and `SFP` DDP instantiations (`§5.1`, `App. E`) -/

/-- Positivity of the real SFP barrier action
`S_inst = ∫_{τ_-}^π √(1 - (B + A cos τ)²) dτ = 2 ∫_{τ_-}^π √V₀(τ) dτ` in the `A > 0, B > 0`
single-fold regime (`IsSingleFoldRegime A B`). -/
theorem rsjSFP_realBarrierAction_pos {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    0 < ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) := by
  obtain ⟨hm_abs, _, _, _, _⟩ := sfp_posA_posB_ineqs hAp hB hS
  have hm_abs' : |(1 - B) / A| < 1 := by
    rw [abs_div, abs_of_pos hAp, div_lt_one hAp]; exact hm_abs
  have hmπ : rsjFoldMinus A B < π := by
    rw [rsjFoldMinus_def]; exact Real.arccos_lt_pi.mpr (abs_lt.mp hm_abs').1
  refine intervalIntegral.integral_pos hmπ (Continuous.continuousOn (by fun_prop))
    (fun τ _ ↦ Real.sqrt_nonneg _) ?_
  refine ⟨π, ⟨hmπ.le, le_rfl⟩, Real.sqrt_pos.mpr ?_⟩
  rw [Real.cos_pi]
  obtain ⟨_, hA1B, _, _, _⟩ := sfp_posA_posB_ineqs hAp hB hS
  nlinarith

/-- **RSJ `2FP` DDP instantiation** (`main.tex:670–672, 1037–1050`):
in the `2FP` regime (`1 + |B| < A`, `0 < ω`), setting `θ₁ = I_α / (2 ω)`,
`θ₂ = (I_α - 2π B) / (2 ω)`, and `γ = I_β / (2 ω)` (`= S_inst / ω > 0`):
1. `(ddpMonodromy γ θ₁ θ₂).det = 1`,
2. `(ddpMonodromy γ θ₁ θ₂).trace / 2 = cos(π B / ω) + 2 s(γ)² cos θ₁ cos θ₂`,
3. whereas dropping the Maslov/gauge `U`-sign flip yields
   `cos((I_α - π B) / ω) + 2 s(γ)² cos θ₁ cos θ₂`. -/
theorem rsj2FP_ddpMonodromy_half_trace {A B ω : ℝ} (hA : 1 + |B| < A) (hω : 0 < ω) :
    let θ₁ := rsjAlphaIntegral A B / (2 * ω)
    let θ₂ := (rsjAlphaIntegral A B - 2 * π * B) / (2 * ω)
    let γ := rsjBetaIntegral A B / (2 * ω)
    0 < γ ∧
      2 * ∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, Real.sqrt (rsjPotentialZero A B τ) =
        2 * ω * γ ∧
      (ddpMonodromy γ θ₁ θ₂).det = 1 ∧
      (ddpMonodromy γ θ₁ θ₂).trace / 2 =
        ((Real.cos (π * B / ω) + 2 * ddpS γ ^ 2 * Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ) ∧
      (ddpConnectionMat γ * ddpPhaseMat θ₁ * ddpConnectionMat γ * ddpPhaseMat θ₂).trace / 2 =
        ((Real.cos ((rsjAlphaIntegral A B - π * B) / ω) +
          2 * ddpS γ ^ 2 * Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ) := by
  intro θ₁ θ₂ γ
  obtain ⟨hS, hβ_pos⟩ := rsj2FP_instantonAction_eq_half_beta hA
  have hγ_pos : 0 < γ := div_pos hβ_pos (by positivity)
  have hS_eq : 2 * ∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, Real.sqrt (rsjPotentialZero A B τ) =
      2 * ω * γ := by
    rw [hS]; dsimp only [γ]; field_simp [hω.ne']
  have hsub : θ₁ - θ₂ = π * B / ω := by
    dsimp only [θ₁, θ₂]; field_simp [hω.ne']; ring
  have hadd : θ₁ + θ₂ = (rsjAlphaIntegral A B - π * B) / ω := by
    dsimp only [θ₁, θ₂]; field_simp [hω.ne']; ring
  refine ⟨hγ_pos, hS_eq, ddpMonodromy_det γ θ₁ θ₂, ?_, ?_⟩
  · rw [ddpMonodromy_half_trace, hsub]
  · rw [ddpMonodromy_noGauge_half_trace, hadd]

/-- **RSJ `SFP` DDP specialization** (`main.tex:586–587, 619–620, 687, 1050`):
in the `A > 0, B > 0` single-fold regime (`0 < ω`), `rsjSFP_ddp_theta2_eq_zero` gives `θ₂ = 0`,
and the real SFP barrier action
`S_inst := ∫_{τ_-}^π √(1 - (B + A cos τ)²) dτ = 2 ∫_{τ_-}^π √V₀(τ) dτ > 0` fixes the barrier
exponent `γ = S_inst / (2 ω) > 0` (matching `2 γ = S_inst / ω`, i.e. half of the `2FP` exponent
per instanton action, `main.tex:619–620, 687`), reducing `ddpMonodromy γ θ₁ θ₂` to half-trace
`(1 + 2 s(γ)²) cos θ₁` with band-edge width `|cos θ₁| = 1 / (1 + 2 s(γ)²)`. -/
theorem rsjSFP_ddpMonodromy_half_trace {A B ω : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) (hω : 0 < ω) :
    let θ₁ := rsjAlphaIntegral A B / (2 * ω)
    let θ₂ := θ₁ - (rsjSfpBetaImagPart A B + π * B) / ω
    let S_inst := ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)
    let γ := S_inst / (2 * ω)
    θ₂ = 0 ∧ 0 < γ ∧
      2 * ∫ τ in rsjFoldMinus A B..π, Real.sqrt (rsjPotentialZero A B τ) = S_inst ∧
      2 * ω * γ = S_inst ∧
      (ddpMonodromy γ θ₁ θ₂).det = 1 ∧
      (ddpMonodromy γ θ₁ θ₂).trace / 2 =
        (((1 + 2 * ddpS γ ^ 2) * Real.cos θ₁ : ℝ) : ℂ) ∧
      (‖(ddpMonodromy γ θ₁ θ₂).trace / 2‖ = 1 ↔
        |Real.cos θ₁| = 1 / (1 + 2 * ddpS γ ^ 2)) := by
  intro θ₁ θ₂ S_inst γ
  have hS_pos : 0 < S_inst := rsjSFP_realBarrierAction_pos hAp hB hS
  have hγ_pos : 0 < γ := div_pos hS_pos (by positivity)
  have hV0 : 2 * ∫ τ in rsjFoldMinus A B..π, Real.sqrt (rsjPotentialZero A B τ) = S_inst := by
    dsimp only [S_inst]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [rsjPotentialZero_apply, show (1 - (B + A * Real.cos τ) ^ 2) / 4 =
      (1 - (B + A * Real.cos τ) ^ 2) / 2 ^ 2 by norm_num,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
    ring
  have hωγ : 2 * ω * γ = S_inst := by dsimp only [γ]; field_simp [hω.ne']
  have hθ2 : θ₂ = 0 := rsjSFP_ddp_theta2_eq_zero hAp hB hS hω.ne'
  have htr : (ddpMonodromy γ θ₁ θ₂).trace / 2 =
      (((1 + 2 * ddpS γ ^ 2) * Real.cos θ₁ : ℝ) : ℂ) := by
    rw [hθ2, ddpMonodromy_half_trace, sub_zero, Real.cos_zero, mul_one]
    congr 1; ring
  have hpos : 0 < 1 + 2 * ddpS γ ^ 2 := by positivity
  refine ⟨hθ2, hγ_pos, hV0, hωγ, ddpMonodromy_det γ θ₁ θ₂, htr, ?_⟩
  rw [htr, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  constructor <;> intro h
  · rw [eq_div_iff hpos.ne']; linarith
  · rw [h, mul_div_cancel₀ _ hpos.ne']

/-! ### 2. Band-edge quantization, band/gap centers & thick-barrier limit (`main.tex:662–672`) -/

/-- Exact DDP band-edge quantization condition `‖tr(M_A) / 2‖ = 1` (`main.tex:670, 1050`). -/
theorem ddpBandEdge_abs_discriminant_eq_one_iff (γ θ₁ θ₂ : ℝ) :
    ‖(ddpMonodromy γ θ₁ θ₂).trace / 2‖ = 1 ↔
      |Real.cos (θ₁ - θ₂) + 2 * ddpS γ ^ 2 * Real.cos θ₁ * Real.cos θ₂| = 1 := by
  rw [ddpMonodromy_half_trace, Complex.norm_real, Real.norm_eq_abs]

/-- **QM band-center quantization** (`main.tex:662`): for `ω ≠ 0`,
`cos(I_α / (2 ω)) = 0 ↔ ∃ n : ℤ, I_α = 2π ω (n + 1/2)`. -/
theorem ddpBand_center_quantization_iff {Iα ω : ℝ} (hω : ω ≠ 0) :
    Real.cos (Iα / (2 * ω)) = 0 ↔ ∃ n : ℤ, Iα = 2 * π * ω * ((n : ℝ) + 1 / 2) := by
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 := congrArg (· * (2 * ω)) hn
    field_simp [hω] at h1
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp [hω]

/-- **QM gap-center quantization** (`main.tex:664`): for `ω ≠ 0`,
`|cos(I_α / (2 ω))| = 1 ↔ ∃ n : ℤ, I_α = 2π ω n`. -/
theorem ddpGap_center_quantization_iff {Iα ω : ℝ} (hω : ω ≠ 0) :
    |Real.cos (Iα / (2 * ω))| = 1 ↔ ∃ n : ℤ, Iα = 2 * π * ω * (n : ℝ) := by
  rw [abs_eq zero_le_one, Real.cos_eq_one_iff, Real.cos_eq_neg_one_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨2 * k, ?_⟩
      have h1 := congrArg (· * (2 * ω)) hk
      push_cast; field_simp [hω] at h1 ⊢; linarith
    · refine ⟨2 * k + 1, ?_⟩
      have h1 := congrArg (· * (2 * ω)) hk
      push_cast; field_simp [hω] at h1 ⊢; linarith
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; refine ⟨k, ?_⟩; push_cast; field_simp [hω]; ring
    · right; refine ⟨k, ?_⟩; push_cast; field_simp [hω]; ring

/-- RSJ `2FP` band-center and gap-center quantization directly on `rsjAlphaIntegral A B`
(`main.tex:662–664, 687`), covering both wells `θ₁ = I_α / (2 ω)` and `θ₂ = (I_α - 2π B)/(2 ω)`. -/
theorem rsj2FP_band_gap_center_iff {A B ω : ℝ} (hA : 1 + |B| < A) (hω : 0 < ω) :
    0 < rsjBetaIntegral A B ∧
    (Real.cos (rsjAlphaIntegral A B / (2 * ω)) = 0 ↔
      ∃ n : ℤ, rsjAlphaIntegral A B = 2 * π * ω * ((n : ℝ) + 1 / 2)) ∧
    (|Real.cos (rsjAlphaIntegral A B / (2 * ω))| = 1 ↔
      ∃ n : ℤ, rsjAlphaIntegral A B = 2 * π * ω * (n : ℝ)) ∧
    (Real.cos ((rsjAlphaIntegral A B - 2 * π * B) / (2 * ω)) = 0 ↔
      ∃ m : ℤ, rsjAlphaIntegral A B - 2 * π * B = 2 * π * ω * ((m : ℝ) + 1 / 2)) :=
  ⟨(rsj2FP_instantonAction_eq_half_beta hA).2,
    ddpBand_center_quantization_iff hω.ne', ddpGap_center_quantization_iff hω.ne',
    ddpBand_center_quantization_iff hω.ne'⟩

/-- RSJ `SFP` band-center and gap-center quantization directly on `rsjAlphaIntegral A B`
(`main.tex:662–664, 687`), where `θ₂ = 0` leaves only the single `0`-centered well `θ₁`. -/
theorem rsjSFP_band_gap_center_iff {A B ω : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) (hω : 0 < ω) :
    0 < ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) ∧
    (Real.cos (rsjAlphaIntegral A B / (2 * ω)) = 0 ↔
      ∃ n : ℤ, rsjAlphaIntegral A B = 2 * π * ω * ((n : ℝ) + 1 / 2)) ∧
    (|Real.cos (rsjAlphaIntegral A B / (2 * ω))| = 1 ↔
      ∃ n : ℤ, rsjAlphaIntegral A B = 2 * π * ω * (n : ℝ)) :=
  ⟨rsjSFP_realBarrierAction_pos hAp hB hS,
    ddpBand_center_quantization_iff hω.ne', ddpGap_center_quantization_iff hω.ne'⟩

/-- Exact zero-splitting locus: whenever `cos θ₁ = 0` or `cos θ₂ = 0`, the DDP discriminant is
independent of the barrier exponent `γ` (`D_A = cos(θ₁ - θ₂)`), so `‖tr(M_A) / 2‖ ≤ 1`. -/
theorem ddp_bandEdge_cos_zero_exact {γ θ₁ θ₂ : ℝ} (hzero : Real.cos θ₁ = 0 ∨ Real.cos θ₂ = 0) :
    (ddpMonodromy γ θ₁ θ₂).trace / 2 = (Real.cos (θ₁ - θ₂) : ℂ) ∧
      ‖(ddpMonodromy γ θ₁ θ₂).trace / 2‖ ≤ 1 := by
  have htr : (ddpMonodromy γ θ₁ θ₂).trace / 2 = (Real.cos (θ₁ - θ₂) : ℂ) := by
    rw [ddpMonodromy_half_trace]
    rcases hzero with h1 | h1 <;> simp [h1]
  refine ⟨htr, ?_⟩
  rw [htr, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Divergence of the tunneling coupling `2 s(γ)² → +∞` as `γ → +∞` (`main.tex:670, 1050`). -/
theorem ddp_thickBarrier_sSq_tendsto :
    Tendsto (fun γ : ℝ ↦ 2 * ddpS γ ^ 2) atTop atTop := by
  have hrew : (fun γ : ℝ ↦ 2 * ddpS γ ^ 2) =
      fun γ ↦ 2 * Real.exp (2 * γ) - 1 + Real.exp (-2 * γ) / 8 :=
    funext ddpS_sq_asymptotic
  rw [hrew]
  have hle : ∀ γ : ℝ, 2 * Real.exp (2 * γ) + (-1 : ℝ) ≤
      2 * Real.exp (2 * γ) - 1 + Real.exp (-2 * γ) / 8 := fun γ ↦ by
    have hpos : 0 < Real.exp (-2 * γ) / 8 := by positivity
    linarith
  refine tendsto_atTop_mono hle ?_
  have hexp : Tendsto (fun γ : ℝ ↦ 2 * Real.exp (2 * γ)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop two_pos
  exact hexp.atTop_add tendsto_const_nhds

/-- Exact large-barrier edge-width scaling ratio (`main.tex:619–620, 687, 1050`):
`(1 / (1 + 2 s(γ)²)) / ((1 / 2) e^{-2 γ}) → 1` as `γ → +∞`, i.e. `1 / (1 + 2 s(γ)²) ~ (1/2) e^{-2γ}`
(giving `e^{-2γ} = e^{-S_inst / ω}` in SFP vs. `e^{-2 S_inst / ω}` for detuned `2FP`). -/
theorem ddpS_bandEdge_width_tendsto :
    Tendsto (fun γ : ℝ ↦ (1 / (1 + 2 * ddpS γ ^ 2)) / ((1 / 2) * Real.exp (-2 * γ)))
      atTop (𝓝 1) := by
  have hrew : (fun γ : ℝ ↦ (1 / (1 + 2 * ddpS γ ^ 2)) / ((1 / 2) * Real.exp (-2 * γ))) =
      fun γ ↦ (1 + Real.exp (-4 * γ) / 16)⁻¹ := by
    ext γ
    have hsq := ddpS_sq_asymptotic γ
    have hpos1 : 0 < 1 + 2 * ddpS γ ^ 2 := by positivity
    have hpos_e : 0 < Real.exp (2 * γ) := Real.exp_pos _
    have hexp_inv : Real.exp (-2 * γ) = (Real.exp (2 * γ))⁻¹ := by
      rw [← Real.exp_neg, show -(2 * γ) = -2 * γ by ring]
    have hexp4 : Real.exp (-4 * γ) = Real.exp (-2 * γ) * Real.exp (-2 * γ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hden : 1 + 2 * ddpS γ ^ 2 =
        2 * Real.exp (2 * γ) * (1 + Real.exp (-4 * γ) / 16) := by
      rw [hsq, hexp4, hexp_inv]
      field_simp [hpos_e.ne']
      ring
    rw [hden, hexp_inv]
    field_simp [hpos_e.ne', (show 0 < 1 + Real.exp (-4 * γ) / 16 by positivity).ne']
  rw [hrew]
  have h4 : Tendsto (fun γ : ℝ ↦ Real.exp (-4 * γ) / 16) atTop (𝓝 0) := by
    have hlin : Tendsto (fun γ : ℝ ↦ -4 * γ) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).div_const (16 : ℝ)
  have hlim : Tendsto (fun γ : ℝ ↦ 1 + Real.exp (-4 * γ) / 16) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h4
  simpa using hlim.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)

/-- **Thick-barrier reduction** (`main.tex:670–678`):
along any family `(γ i, θ₁ i, θ₂ i)` with `γ i → +∞` remaining in the spectral band
`‖(ddpMonodromy (γ i) (θ₁ i) (θ₂ i)).trace / 2‖ ≤ 1`, the cosine product vanishes
`cos(θ₁ i) * cos(θ₂ i) → 0` (forcing states toward band centers `cos θ₁ = 0` or `cos θ₂ = 0`). -/
theorem ddp_thickBarrier_cos_prod_tendsto_zero {ι : Type*} {l : Filter ι}
    {γ θ₁ θ₂ : ι → ℝ} (hγ : Tendsto γ l atTop)
    (hband : ∀ᶠ i in l, ‖(ddpMonodromy (γ i) (θ₁ i) (θ₂ i)).trace / 2‖ ≤ 1) :
    Tendsto (fun i ↦ Real.cos (θ₁ i) * Real.cos (θ₂ i)) l (𝓝 0) := by
  have hS : Tendsto (fun i ↦ 2 * ddpS (γ i) ^ 2) l atTop :=
    ddp_thickBarrier_sSq_tendsto.comp hγ
  have hinv : Tendsto (fun i ↦ (2 : ℝ) / (2 * ddpS (γ i) ^ 2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS
  have hnorm_bnd : ∀ᶠ i in l,
      ‖Real.cos (θ₁ i) * Real.cos (θ₂ i)‖ ≤ (2 : ℝ) / (2 * ddpS (γ i) ^ 2) := by
    filter_upwards [hband, hS.eventually_gt_atTop (0 : ℝ)] with i hi hSi
    rw [ddpMonodromy_half_trace, Complex.norm_real, Real.norm_eq_abs] at hi
    have htri : |2 * ddpS (γ i) ^ 2 * Real.cos (θ₁ i) * Real.cos (θ₂ i)| ≤ 2 := by
      have h1 : |Real.cos (θ₁ i - θ₂ i)| ≤ 1 := Real.abs_cos_le_one _
      calc |2 * ddpS (γ i) ^ 2 * Real.cos (θ₁ i) * Real.cos (θ₂ i)|
          = |(Real.cos (θ₁ i - θ₂ i) + 2 * ddpS (γ i) ^ 2 * Real.cos (θ₁ i) * Real.cos (θ₂ i)) -
              Real.cos (θ₁ i - θ₂ i)| := by ring_nf
        _ ≤ |Real.cos (θ₁ i - θ₂ i) + 2 * ddpS (γ i) ^ 2 * Real.cos (θ₁ i) * Real.cos (θ₂ i)| +
              |Real.cos (θ₁ i - θ₂ i)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hi h1
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs, le_div_iff₀ hSi]
    have heq : |Real.cos (θ₁ i) * Real.cos (θ₂ i)| * (2 * ddpS (γ i) ^ 2) =
        |2 * ddpS (γ i) ^ 2 * Real.cos (θ₁ i) * Real.cos (θ₂ i)| := by
      conv_lhs => rw [← abs_of_pos hSi, ← abs_mul]
      congr 1; ring
    linarith
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun i ↦ norm_nonneg _) hnorm_bnd)

private lemma rsjAlphaIntegral_pos_of_twoFold_or_sfp {A B : ℝ}
    (hreg : 1 + |B| < A ∨ (0 < A ∧ 0 < B ∧ IsSingleFoldRegime A B)) :
    0 < rsjAlphaIntegral A B := by
  have hm_pos : 0 < rsjFoldMinus A B := by
    rcases hreg with hA | ⟨hAp, hB, hS⟩
    · exact (twoFold_ordering hA).1
    · obtain ⟨hm_abs, _, _, _, _⟩ := sfp_posA_posB_ineqs hAp hB hS
      have hm_abs' : |(1 - B) / A| < 1 := by
        rw [abs_div, abs_of_pos hAp, div_lt_one hAp]; exact hm_abs
      rw [rsjFoldMinus_def]
      exact Real.arccos_pos.mpr (abs_lt.mp hm_abs').2
  have hAt0 : 1 < (B + A) ^ 2 := by
    rcases hreg with hA | ⟨hAp, hB, hS⟩
    · have : 1 < B + A := by linarith [neg_abs_le B]
      nlinarith
    · have : 1 < B + A := by
        rw [isSingleFoldRegime_iff] at hS
        rcases hS with ⟨_, hm, _⟩ | ⟨hBn, _, _⟩
        · rw [abs_of_pos hAp] at hm
          linarith [(abs_lt.mp hm).2]
        · exact False.elim (hB.not_gt hBn)
      nlinarith
  rw [rsjAlphaIntegral_def, rsjHalfAlphaIntegral_def]
  refine mul_pos two_pos (intervalIntegral.integral_pos hm_pos
    (Continuous.continuousOn (by fun_prop)) (fun τ _ ↦ Real.sqrt_nonneg _) ?_)
  refine ⟨0, ⟨le_rfl, hm_pos.le⟩, Real.sqrt_pos.mpr ?_⟩
  rw [Real.cos_zero, mul_one]
  linarith

private lemma nhdsGT_two_mul_tendsto :
    Tendsto (fun ω : ℝ ↦ 2 * ω) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Tendsto (fun ω : ℝ ↦ 2 * ω) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds.mul tendsto_id :
        Tendsto (fun ω : ℝ ↦ (2 : ℝ) * ω) (𝓝 (0 : ℝ)) (𝓝 ((2 : ℝ) * 0)))
    exact hcont.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    exact mul_pos two_pos hω

private lemma bandCenter_seq_tendsto_nhdsGT {Iα : ℝ} (hI : 0 < Iα) :
    Tendsto (fun n : ℕ ↦ Iα / (2 * π * ((n : ℝ) + 1 / 2))) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hden : Tendsto (fun n : ℕ ↦ 2 * π * ((n : ℝ) + 1 / 2)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        Real.two_pi_pos)
    exact tendsto_const_nhds.div_atTop hden
  · exact Eventually.of_forall fun n ↦ by
      have hpos : 0 < (n : ℝ) + 1 / 2 := by positivity
      exact div_pos hI (mul_pos Real.two_pi_pos hpos)

private lemma bandCenter_seq_cos_eq_zero {Iα : ℝ} (hI : Iα ≠ 0) (n : ℕ) :
    Real.cos (Iα / (2 * (Iα / (2 * π * ((n : ℝ) + 1 / 2))))) = 0 := by
  have harg : Iα / (2 * (Iα / (2 * π * ((n : ℝ) + 1 / 2)))) =
      ((n : ℝ) + 1 / 2) * π := by
    field_simp [hI, Real.pi_ne_zero, (show (0 : ℝ) < (n : ℝ) + 1 / 2 by positivity).ne']
  rw [harg]
  exact Real.cos_eq_zero_iff.mpr ⟨(n : ℤ), by push_cast; ring⟩

/-- RSJ `2FP` `ω → 0⁺` thick-barrier limit (`main.tex:670–678`):
in the `2FP` regime (`1 + |B| < A`), the band-restricted filter
`𝓝[>] (0 : ℝ) ⊓ 𝓟 {ω : ℝ | ‖(ddpMonodromy ...).trace / 2‖ ≤ 1}` is nontrivial (`NeBot`,
inhabited by band-center frequencies `ω_n = I_α / (2π (n + 1/2)) → 0⁺`), and along it
`cos(I_α / (2 ω)) * cos((I_α - 2π B) / (2 ω)) → 0` (isolated well band centers). -/
theorem rsj2FP_thickBarrier_omega_tendsto_zero {A B : ℝ} (hA : 1 + |B| < A) :
    let bandFilter : Filter ℝ := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {ω : ℝ |
      ‖(ddpMonodromy (rsjBetaIntegral A B / (2 * ω)) (rsjAlphaIntegral A B / (2 * ω))
        ((rsjAlphaIntegral A B - 2 * π * B) / (2 * ω))).trace / 2‖ ≤ 1}
    NeBot bandFilter ∧
      Tendsto (fun ω : ℝ ↦ Real.cos (rsjAlphaIntegral A B / (2 * ω)) *
        Real.cos ((rsjAlphaIntegral A B - 2 * π * B) / (2 * ω))) bandFilter (𝓝 0) := by
  intro bandFilter
  have hI_pos : 0 < rsjAlphaIntegral A B := rsjAlphaIntegral_pos_of_twoFold_or_sfp (Or.inl hA)
  have hne : NeBot bandFilter := by
    rw [inf_principal_neBot_iff]
    intro S hS
    have hseq : ∀ᶠ n : ℕ in atTop, rsjAlphaIntegral A B / (2 * π * ((n : ℝ) + 1 / 2)) ∈ S :=
      bandCenter_seq_tendsto_nhdsGT hI_pos hS
    obtain ⟨n, hn⟩ := hseq.exists
    refine ⟨rsjAlphaIntegral A B / (2 * π * ((n : ℝ) + 1 / 2)), hn, ?_⟩
    rw [Set.mem_ofPred_eq]
    exact (ddp_bandEdge_cos_zero_exact
      (Or.inl (bandCenter_seq_cos_eq_zero hI_pos.ne' n))).2
  have hβ : 0 < rsjBetaIntegral A B := (rsj2FP_instantonAction_eq_half_beta hA).2
  have hγ : Tendsto (fun ω : ℝ ↦ rsjBetaIntegral A B / (2 * ω)) bandFilter atTop := by
    have hbase : Tendsto (fun ω : ℝ ↦ rsjBetaIntegral A B / (2 * ω)) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using
        Tendsto.const_mul_atTop hβ (tendsto_inv_nhdsGT_zero.comp nhdsGT_two_mul_tendsto)
    exact hbase.mono_left inf_le_left
  have hband : ∀ᶠ ω in bandFilter,
      ‖(ddpMonodromy (rsjBetaIntegral A B / (2 * ω)) (rsjAlphaIntegral A B / (2 * ω))
        ((rsjAlphaIntegral A B - 2 * π * B) / (2 * ω))).trace / 2‖ ≤ 1 :=
    mem_inf_of_right (mem_principal_self _)
  exact ⟨hne, ddp_thickBarrier_cos_prod_tendsto_zero hγ hband⟩

/-- RSJ `SFP` `ω → 0⁺` thick-barrier and bandwidth-scaling limit (`main.tex:619–620, 687, 1050`):
in the `A > 0, B > 0` SFP regime:
1. the band-restricted filter `𝓝[>] (0 : ℝ) ⊓ 𝓟 {ω : ℝ | ‖(ddpMonodromy ...).trace / 2‖ ≤ 1}` is
   nontrivial (`NeBot`, inhabited by band centers `ω_n = I_α / (2π (n + 1/2)) → 0⁺`);
2. on unrestricted `ω → 0⁺`, the edge width `1 / (1 + 2 s(γ(ω))²)` (`γ(ω) = S_inst / (2 ω)`)
   satisfies `(1 / (1 + 2 s(γ(ω))²)) / ((1 / 2) exp(-S_inst / ω)) → 1` (`~ (1/2) e^{-S_inst / ω}`,
   compared to `2FP` detuned edge width `~ e^{-2 S_inst / ω}`);
3. along the band-restricted filter `ω → 0⁺` in `‖tr M_A / 2‖ ≤ 1`, `cos(I_α / (2 ω)) → 0`. -/
theorem rsjSFP_thickBarrier_omega_tendsto_zero {A B : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) :
    let S_inst := ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)
    let bandFilter : Filter ℝ := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {ω : ℝ |
      let θ₁ := rsjAlphaIntegral A B / (2 * ω)
      let θ₂ := θ₁ - (rsjSfpBetaImagPart A B + π * B) / ω
      ‖(ddpMonodromy (S_inst / (2 * ω)) θ₁ θ₂).trace / 2‖ ≤ 1}
    NeBot bandFilter ∧
      Tendsto (fun ω : ℝ ↦ (1 / (1 + 2 * ddpS (S_inst / (2 * ω)) ^ 2)) /
        ((1 / 2) * Real.exp (-S_inst / ω))) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ω : ℝ ↦ Real.cos (rsjAlphaIntegral A B / (2 * ω))) bandFilter (𝓝 0) := by
  intro S_inst bandFilter
  have hI_pos : 0 < rsjAlphaIntegral A B :=
    rsjAlphaIntegral_pos_of_twoFold_or_sfp (Or.inr ⟨hAp, hB, hS⟩)
  have hne : NeBot bandFilter := by
    rw [inf_principal_neBot_iff]
    intro S hS'
    have hseq : ∀ᶠ n : ℕ in atTop, rsjAlphaIntegral A B / (2 * π * ((n : ℝ) + 1 / 2)) ∈ S :=
      bandCenter_seq_tendsto_nhdsGT hI_pos hS'
    obtain ⟨n, hn⟩ := hseq.exists
    refine ⟨rsjAlphaIntegral A B / (2 * π * ((n : ℝ) + 1 / 2)), hn, ?_⟩
    rw [Set.mem_ofPred_eq]
    exact (ddp_bandEdge_cos_zero_exact
      (Or.inl (bandCenter_seq_cos_eq_zero hI_pos.ne' n))).2
  have hS_pos : 0 < S_inst := rsjSFP_realBarrierAction_pos hAp hB hS
  have hγ : Tendsto (fun ω : ℝ ↦ S_inst / (2 * ω)) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop hS_pos (tendsto_inv_nhdsGT_zero.comp nhdsGT_two_mul_tendsto)
  refine ⟨hne, ?_, ?_⟩
  · refine (ddpS_bandEdge_width_tendsto.comp hγ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    simp only [Function.comp_apply]
    congr 2
    rw [show -2 * (S_inst / (2 * ω)) = -S_inst / ω by field_simp [hω.ne']]
  · have hband : ∀ᶠ ω in bandFilter,
        let θ₁ := rsjAlphaIntegral A B / (2 * ω)
        let θ₂ := θ₁ - (rsjSfpBetaImagPart A B + π * B) / ω
        ‖(ddpMonodromy (S_inst / (2 * ω)) θ₁ θ₂).trace / 2‖ ≤ 1 :=
      mem_inf_of_right (mem_principal_self _)
    have hprod := ddp_thickBarrier_cos_prod_tendsto_zero (hγ.mono_left inf_le_left) hband
    refine hprod.congr' ?_
    have hgt0 : ∀ᶠ ω in bandFilter, (0 : ℝ) < ω := mem_inf_of_left self_mem_nhdsWithin
    filter_upwards [hgt0] with ω (hω : 0 < ω)
    have hθ2 : rsjAlphaIntegral A B / (2 * ω) - (rsjSfpBetaImagPart A B + π * B) / ω = 0 :=
      rsjSFP_ddp_theta2_eq_zero hAp hB hS hω.ne'
    rw [hθ2, Real.cos_zero, mul_one]

/-- Quantitative comparison between the exact DDP half-trace and the asymptotic formula of
`main.tex:670` using `γ₂ = 2 γ₁`: `|D_A - (2 e^{γ₂} cos θ₁ cos θ₂ + cos(θ₁ - θ₂))| ≤ 1`. -/
theorem ddp_asymp_vs_exact_half_trace {γ₁ : ℝ} (hγ : 0 ≤ γ₁) (θ₁ θ₂ : ℝ) :
    let γ₂ := 2 * γ₁
    let dExact := Real.cos (θ₁ - θ₂) + 2 * ddpS γ₁ ^ 2 * Real.cos θ₁ * Real.cos θ₂
    let dAsymp := 2 * Real.exp γ₂ * Real.cos θ₁ * Real.cos θ₂ + Real.cos (θ₁ - θ₂)
    dExact - dAsymp = (-1 + Real.exp (-γ₂) / 8) * Real.cos θ₁ * Real.cos θ₂ ∧
      |dExact - dAsymp| ≤ 1 := by
  intro γ₂ dExact dAsymp
  have hs := ddpS_sq_asymptotic γ₁
  have hexp_ge : 0 < Real.exp (-γ₂) := Real.exp_pos _
  have hexp_le : Real.exp (-γ₂) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [γ₂]; linarith)
  have hdiff : dExact - dAsymp = (-1 + Real.exp (-γ₂) / 8) * Real.cos θ₁ * Real.cos θ₂ := by
    dsimp only [dExact, dAsymp, γ₂]
    rw [show -(2 * γ₁) = -2 * γ₁ by ring]
    linear_combination (Real.cos θ₁ * Real.cos θ₂) * hs
  have hcoeff_bd : |-1 + Real.exp (-γ₂) / 8| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hcos_bd : |Real.cos θ₁ * Real.cos θ₂| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_cos_le_one θ₁, Real.abs_cos_le_one θ₂,
      abs_nonneg (Real.cos θ₁), abs_nonneg (Real.cos θ₂)]
  refine ⟨hdiff, ?_⟩
  rw [hdiff, mul_assoc, abs_mul]
  nlinarith [hcoeff_bd, hcos_bd, abs_nonneg (-1 + Real.exp (-γ₂) / 8),
    abs_nonneg (Real.cos θ₁ * Real.cos θ₂)]

/-! ### 3. Regime-boundary degenerations & joint non-vacuity (`main.tex:687, 949–954`) -/

/-- **`2FP → SFP` boundary degeneration** (`main.tex:687, 950`):
fixing `B : ℝ` and letting `A → (1 + |B|)⁺`, the $\alpha$-cycle squared modulus vanishes
`rsjKAlphaSq A B → 0` while the $\beta$-cycle squared modulus approaches `1`
(`rsjKBetaSq A B → 1`). -/
theorem rsjBoundary_2FP_to_SFP_moduli_tendsto (B : ℝ) :
    Tendsto (fun A : ℝ ↦ rsjKAlphaSq A B) (𝓝[>] (1 + |B|)) (𝓝 0) ∧
      Tendsto (fun A : ℝ ↦ rsjKBetaSq A B) (𝓝[>] (1 + |B|)) (𝓝 1) := by
  have hden_val : (1 + |B| + 1) ^ 2 - B ^ 2 ≠ 0 := by
    nlinarith [sq_abs B, abs_nonneg B]
  have hnum_a : ((1 + |B| - 1) ^ 2 - B ^ 2) / ((1 + |B| + 1) ^ 2 - B ^ 2) = 0 := by
    rw [show 1 + |B| - 1 = |B| by ring, sq_abs, sub_self, zero_div]
  have hnum_b : (4 * (1 + |B|)) / ((1 + |B| + 1) ^ 2 - B ^ 2) = 1 := by
    have hnum : (1 + |B| + 1) ^ 2 - B ^ 2 = 4 * (1 + |B|) := by
      rw [← sq_abs B]; ring
    rw [hnum, div_self (by positivity)]
  have hcont_a : ContinuousAt (fun A : ℝ ↦ rsjKAlphaSq A B) (1 + |B|) := by
    simp_rw [rsjKAlphaSq_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden_val
  have hcont_b : ContinuousAt (fun A : ℝ ↦ rsjKBetaSq A B) (1 + |B|) := by
    simp_rw [rsjKBetaSq_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden_val
  refine ⟨?_, ?_⟩
  · simpa [rsjKAlphaSq_apply, hnum_a] using hcont_a.tendsto.mono_left nhdsWithin_le_nhds
  · simpa [rsjKBetaSq_apply, hnum_b] using
      hcont_b.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 + |B|)))

/-- **`SFP → NFP-t` boundary degeneration** (`main.tex:687, 954`):
for `1 < B`, as `A → (B - 1)⁺`:
1. `rsjKTildeSq A B → 1` (`main.tex:954`),
2. the real fold point coalesces at `π` (`rsjFoldMinus A B → π`),
3. and the real SFP instanton integral `∫_{τ_-}^π √(1 - (B + A cos τ)²) dτ → 0`
   (`S_inst → 0`, `main.tex:687`). -/
theorem rsjBoundary_SFP_to_NFPt_tendsto {B : ℝ} (hB : 1 < B) :
    Tendsto (fun A : ℝ ↦ rsjKTildeSq A B) (𝓝[>] (B - 1)) (𝓝 1) ∧
      Tendsto (fun A : ℝ ↦ rsjFoldMinus A B) (𝓝[>] (B - 1)) (𝓝 π) ∧
      Tendsto (fun A : ℝ ↦ ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2))
        (𝓝[>] (B - 1)) (𝓝 0) := by
  have hBm1 : 0 < B - 1 := sub_pos.mpr hB
  have hkt : Tendsto (fun A : ℝ ↦ rsjKTildeSq A B) (𝓝[>] (B - 1)) (𝓝 1) := by
    have hcont : ContinuousAt (fun A : ℝ ↦ rsjKTildeSq A B) (B - 1) := by
      simp_rw [rsjKTildeSq_def]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    have hval : rsjKTildeSq (B - 1) B = 1 := by
      rw [rsjKTildeSq_apply]
      have heq : B ^ 2 - (B - 1 - 1) ^ 2 = 4 * (B - 1) := by ring
      rw [heq, div_self (by positivity)]
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (B - 1)))
    rwa [hval] at ht
  have hfold : Tendsto (fun A : ℝ ↦ rsjFoldMinus A B) (𝓝[>] (B - 1)) (𝓝 π) := by
    have hcont : ContinuousAt (fun A : ℝ ↦ rsjFoldMinus A B) (B - 1) := by
      simp_rw [rsjFoldMinus_def]
      exact Real.continuous_arccos.continuousAt.comp
        ((continuousAt_const).div continuousAt_id hBm1.ne')
    have hval : rsjFoldMinus (B - 1) B = π := by
      rw [rsjFoldMinus_apply, show (1 - B) / (B - 1) = -1 by field_simp [hBm1.ne']; ring,
        Real.arccos_neg_one]
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (B - 1)))
    rwa [hval] at ht
  have hint : Tendsto
      (fun A : ℝ ↦ ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2))
      (𝓝[>] (B - 1)) (𝓝 0) := by
    have hmem : Set.Ioo (B - 1) (B + 1) ∈ 𝓝[>] (B - 1) := Ioo_mem_nhdsGT (by linarith)
    have hupper : Tendsto (fun A : ℝ ↦ (π - rsjFoldMinus A B) * 1) (𝓝[>] (B - 1)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := π)).sub hfold).mul_const (1 : ℝ)
    refine tendsto_const_nhds.squeeze' hupper ?_ ?_
    · filter_upwards [hmem] with A _
      rw [rsjFoldMinus_apply]
      exact intervalIntegral.integral_nonneg (Real.arccos_le_pi _) fun τ _ ↦ Real.sqrt_nonneg _
    · filter_upwards [hmem] with A _
      have hτm : rsjFoldMinus A B ≤ π := by rw [rsjFoldMinus_apply]; exact Real.arccos_le_pi _
      change ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) ≤
        (π - rsjFoldMinus A B) * 1
      have hmono : ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2) ≤
          ∫ _τ in rsjFoldMinus A B..π, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hτm
          ((Continuous.sqrt (by fun_prop)).intervalIntegrable _ _)
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          fun τ _ ↦ Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _))
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact ⟨hkt, hfold, hint⟩

/-- Concrete joint non-vacuity witness for the `2FP` (`(5/2, 7/10, 1/10)`) and `SFP`
(`(4/5, 1/2, 1/5)`) RSJ DDP monodromy specializations, binding `γ` to the genuine `2FP` and
`SFP` barrier action integrals. -/
theorem rsjDDP_regimes_nonvacuous :
    (let A : ℝ := 5 / 2; let B : ℝ := 7 / 10; let ω : ℝ := 1 / 10
     let θ₁ := rsjAlphaIntegral A B / (2 * ω)
     let θ₂ := (rsjAlphaIntegral A B - 2 * π * B) / (2 * ω)
     let γ := rsjBetaIntegral A B / (2 * ω)
     1 + |B| < A ∧ 0 < γ ∧ (ddpMonodromy γ θ₁ θ₂).det = 1 ∧
       (ddpMonodromy γ θ₁ θ₂).trace / 2 =
         ((Real.cos (π * B / ω) + 2 * ddpS γ ^ 2 * Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ)) ∧
    (let A : ℝ := 4 / 5; let B : ℝ := 1 / 2; let ω : ℝ := 1 / 5
     let θ₁ := rsjAlphaIntegral A B / (2 * ω)
     let θ₂ := θ₁ - (rsjSfpBetaImagPart A B + π * B) / ω
     let S_inst := ∫ τ in rsjFoldMinus A B..π, Real.sqrt (1 - (B + A * Real.cos τ) ^ 2)
     let γ := S_inst / (2 * ω)
     IsSingleFoldRegime A B ∧ θ₂ = 0 ∧ 0 < γ ∧
       (ddpMonodromy γ θ₁ θ₂).det = 1 ∧
       (ddpMonodromy γ θ₁ θ₂).trace / 2 =
         (((1 + 2 * ddpS γ ^ 2) * Real.cos θ₁ : ℝ) : ℂ)) := by
  refine ⟨?_, ?_⟩
  · have hA : (1 : ℝ) + |7 / 10| < 5 / 2 := by norm_num
    obtain ⟨hγ, _, hdet, htr, _⟩ :=
      rsj2FP_ddpMonodromy_half_trace hA (by norm_num : (0 : ℝ) < 1 / 10)
    exact ⟨hA, hγ, hdet, htr⟩
  · have hS : IsSingleFoldRegime (4 / 5) (1 / 2) := by
      rw [isSingleFoldRegime_iff]; left; refine ⟨by norm_num, by norm_num, by norm_num⟩
    obtain ⟨hθ2, hγ, _, _, hdet, htr, _⟩ :=
      rsjSFP_ddpMonodromy_half_trace (A := 4 / 5) (B := 1 / 2) (ω := 1 / 5)
        (by norm_num) (by norm_num) hS (by norm_num)
    exact ⟨hS, hθ2, hγ, hdet, htr⟩

end Papers.arxiv_2608_00579

end
