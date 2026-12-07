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

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.UnitaryPropagator
public import Papers.arxiv_2608_00579.Defs
public import Papers.arxiv_2608_00579.EllipticCycleIntegrals
public import Papers.arxiv_2608_00579.EllipticModuliAndDualities
public import Papers.arxiv_2608_00579.EllipticSfpIntegrals
public import Papers.arxiv_2608_00579.EllipticWeierstrass
public import Papers.arxiv_2608_00579.HarmonicCanardWKB
public import Papers.arxiv_2608_00579.ResidueAndNodeCounting
public import Papers.arxiv_2608_00579.SchrodingerFloquet
public import Papers.arxiv_2608_00579.SfpModifiedPhase

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

/-!
# Negative-`A` Floquet Symmetry, DDP Specializations, Errata Counterexamples & Non-Vacuity

This module completes the formalization of `main.tex`
(`arXiv:2608.00579v3`) inside `namespace Papers.arxiv_2608_00579`:

1. **Negative-`A` Floquet symmetry** (`main.tex:445`): shifting `τ ↦ τ + π` under `A ↦ -A`
   gives `rsjLinearMatrix (-A) B ω τ = rsjLinearMatrix A B ω (π + τ)`, so
   `rsjMonodromy (-A) B ω` is conjugate in `SL(2, ℝ)` to `rsjMonodromy A B ω`, preserving
   the characteristic polynomial, `rsjHillDiscriminant`, `rsjPaperDiscriminant`, and the
   band/gap/edge trichotomy.
2. **SFP `θ₂` specialization & `S_inst` (`main.tex:475, 670–672, 1050`)**:
   combining `rsjSFP_modified_phase_identity` (`2π B = I_α - 2 Im I_β`) with the DDP phase
   `θ₂ = θ₁ - (Im I_β + π B) / ω` forces `θ₂ = 0` identically in the `A > 0, B > 0`
   single-fold regime; `S_inst = I_β / 2 > 0` in 2FP.
3. **Compiling counterexamples** on genuine canonical carriers for every discrepancy in
   `Papers/arxiv_2608_00579/README.md` (`## Formalization Notes`; `main.tex:333–334, 374,
   670–671, 802–804, 943–944, 1037, 1048–1050`).
4. **Joint non-vacuity witnesses** across all parameter regimes (`2FP`, `SFP`, `NFP-c`, `NFP-t`),
   exact residue identity, Callot harmonic quantization, SFP modified phase identity, both
   gauge-domain wells (`0 < f₊` and `f₊ < 0`, `rsjGauge_both_wells_nonvacuous`), and
   constant-driving RSJ monodromy realizations (`gap`, `edge`, `band`, `band center`).

## Main declarations

* `Papers.arxiv_2608_00579.rsjLinearMatrix_neg_A_eq_shift`,
  `Papers.arxiv_2608_00579.rsjFoldPlus_neg_A`,
  `Papers.arxiv_2608_00579.rsjFoldMinus_neg_A`,
  `Papers.arxiv_2608_00579.rsjMonodromy_neg_A_conj`,
  `Papers.arxiv_2608_00579.rsjMonodromy_neg_A_invariants`: negative-$A$ Floquet conjugacy.
* `Papers.arxiv_2608_00579.rsjSFP_ddp_theta2_eq_zero`,
  `Papers.arxiv_2608_00579.rsj2FP_instantonAction_eq_half_beta`: SFP $\theta_2 = 0$ and
  $S_{\mathrm{inst}} = I_\beta / 2 > 0$.
* `Papers.arxiv_2608_00579.errata_nfp_diamond_counterexample`,
  `Papers.arxiv_2608_00579.errata_closed_regime_boundary_counterexample`,
  `Papers.arxiv_2608_00579.errata_weierstrass_constant_counterexample`,
  `Papers.arxiv_2608_00579.errata_dehnTwist_kprime_modulus_witness`,
  `Papers.arxiv_2608_00579.errata_ddp_gamma_and_sfp_theta2_witness`: counterexample witnesses.
* `Papers.arxiv_2608_00579.rsj_regimes_and_integrals_nonvacuous`,
  `Papers.arxiv_2608_00579.rsjGauge_both_wells_nonvacuous`,
  `Papers.arxiv_2608_00579.rsjMonodromy_const_driving_realizations`: joint non-vacuity,
  two-well Schrödinger–ODE gauge witnesses, and constant-driving realizations.

## Source correspondence

* `main.tex` (Sections 2.4, 3, 4.1, 4.4, 5.1,
  Appendices B, D, E).

## Formalization notes

* Every formalizable discrepancy cataloged in `Papers/arxiv_2608_00579/README.md`
  (`#formalization-notes`, `## Formalization Notes`) is verified by a concrete compiling
  counterexample theorem in Section 3 below.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Matrix Matrix.Norms.Operator Real
open Matrix

/-! ### 1. Negative-`A` Floquet conjugacy and band-gap invariance (`main.tex:445`) -/

/-- Shifting time by `π` under `A ↦ -A` maps `rsjLinearMatrix (-A) B ω τ` to
`rsjLinearMatrix A B ω (π + τ)` (`main.tex:445`). -/
theorem rsjLinearMatrix_neg_A_eq_shift (A B ω τ : ℝ) :
    rsjLinearMatrix (-A) B ω τ = rsjLinearMatrix A B ω (π + τ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rsjLinearMatrix_zero_zero, rsjLinearMatrix_zero_one, rsjLinearMatrix_one_zero,
      rsjLinearMatrix_one_one, rsjFPlus_apply, rsjFMinus_apply, Real.cos_add, Real.cos_pi,
      Real.sin_pi]

/-- Negating `A` maps `rsjFoldPlus A B` to `π - rsjFoldPlus A B` (`main.tex:445`). -/
theorem rsjFoldPlus_neg_A (A B : ℝ) : rsjFoldPlus (-A) B = π - rsjFoldPlus A B := by
  rw [rsjFoldPlus_apply, rsjFoldPlus_apply, div_neg, Real.arccos_neg]

/-- Negating `A` maps `rsjFoldMinus A B` to `π - rsjFoldMinus A B` (`main.tex:445`). -/
theorem rsjFoldMinus_neg_A (A B : ℝ) : rsjFoldMinus (-A) B = π - rsjFoldMinus A B := by
  rw [rsjFoldMinus_apply, rsjFoldMinus_apply, div_neg, Real.arccos_neg]

/-- Under `A ↦ -A`, `rsjMonodromy (-A) B ω` equals `monodromyOp (rsjLinearMatrix A B ω) (2π) π`
and is conjugate in `SL(2, ℝ)` via the half-period propagator `Ψ(π)` to `rsjMonodromy A B ω`. -/
theorem rsjMonodromy_neg_A_conj (A B ω : ℝ) :
    let P := TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) π
    let Pinv := TauCeti.linearPropagator (rsjLinearMatrix A B ω) 0 π
    P.det = 1 ∧ P * Pinv = 1 ∧ Pinv * P = 1 ∧
      rsjMonodromy (-A) B ω = P * rsjMonodromy A B ω * Pinv := by
  have hcont := continuous_rsjLinearMatrix A B ω
  have hper := rsjLinearMatrix_periodic A B ω
  have hshift_fn : (rsjLinearMatrix (-A) B ω) = fun u ↦ rsjLinearMatrix A B ω (π + u) :=
    funext (rsjLinearMatrix_neg_A_eq_shift A B ω)
  have hshift := TauCeti.dysonSeriesLeft_shift hcont (π + 2 * π) π
  rw [add_sub_cancel_left, ← hshift_fn] at hshift
  have hconj := TauCeti.monodromyOp_conj hcont hper π
  rw [TauCeti.monodromyOp_def, TauCeti.monodromyOp_zero_right,
    TauCeti.linearPropagator_zero_right] at hconj
  rw [rsjMonodromy_apply, hshift, hconj, ← rsjMonodromy_apply]
  have hdetP : (TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) π).det = 1 :=
    TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hcont (by simp)
  have hmul1 : TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) π *
      TauCeti.linearPropagator (rsjLinearMatrix A B ω) 0 π = 1 := by
    rw [← TauCeti.linearPropagator_zero_right (rsjLinearMatrix A B ω) π]
    exact TauCeti.linearPropagator_mul_swap hcont π 0
  have hmul2 : TauCeti.linearPropagator (rsjLinearMatrix A B ω) 0 π *
      TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) π = 1 := by
    rw [← TauCeti.linearPropagator_zero_right (rsjLinearMatrix A B ω) π]
    exact TauCeti.linearPropagator_mul_swap hcont 0 π
  exact ⟨hdetP, hmul1, hmul2, rfl⟩

/-- Exact invariance of `rsjMonodromy.charpoly`, `rsjHillDiscriminant`, `rsjPaperDiscriminant`,
and the band/gap/edge classification under `A ↦ -A` (`main.tex:445`). -/
theorem rsjMonodromy_neg_A_invariants (A B ω : ℝ) :
    (rsjMonodromy (-A) B ω).charpoly = (rsjMonodromy A B ω).charpoly ∧
      rsjHillDiscriminant (-A) B ω = rsjHillDiscriminant A B ω ∧
      rsjPaperDiscriminant (-A) B ω = rsjPaperDiscriminant A B ω := by
  have hcont := continuous_rsjLinearMatrix A B ω
  have hper := rsjLinearMatrix_periodic A B ω
  have hshift_fn : (rsjLinearMatrix (-A) B ω) = fun u ↦ rsjLinearMatrix A B ω (π + u) :=
    funext (rsjLinearMatrix_neg_A_eq_shift A B ω)
  have hshift := TauCeti.dysonSeriesLeft_shift hcont (π + 2 * π) π
  rw [add_sub_cancel_left, ← hshift_fn] at hshift
  have hmon : rsjMonodromy (-A) B ω = TauCeti.monodromyOp (rsjLinearMatrix A B ω) (2 * π) π := by
    rw [rsjMonodromy_apply, hshift, TauCeti.monodromyOp_def]
  have hcp := hmon ▸ TauCeti.charpoly_monodromyOp_eq hcont hper π
  have htr := hmon ▸ TauCeti.trace_monodromyOp_eq hcont hper π
  rw [← rsjMonodromy_apply] at hcp htr
  have hdisc : rsjHillDiscriminant (-A) B ω = rsjHillDiscriminant A B ω := by
    rw [rsjHillDiscriminant_eq_trace, rsjHillDiscriminant_eq_trace, htr]
  exact ⟨hcp, hdisc, by simp only [rsjPaperDiscriminant_def, hdisc]⟩

/-! ### 2. SFP `θ₂` specialization and `S_inst` identity -/

/-- Combining `rsjSFP_modified_phase_identity` (`2π B = Re I_α - 2 Im I_β`) with the DDP
definition `θ₁ = Re I_α / (2 ω)` and `θ₂ = θ₁ - (Im I_β + π B) / ω` (`main.tex:671, 1050`)
forces `θ₂ = 0` identically in the `A > 0, B > 0` SFP regime. -/
theorem rsjSFP_ddp_theta2_eq_zero {A B ω : ℝ} (hAp : 0 < A) (hB : 0 < B)
    (hS : IsSingleFoldRegime A B) (hω : ω ≠ 0) :
    let θ₁ := rsjAlphaIntegral A B / (2 * ω)
    let θ₂ := θ₁ - (rsjSfpBetaImagPart A B + π * B) / ω
    θ₂ = 0 := by
  have hid := rsjSFP_modified_phase_identity hAp hB hS
  dsimp only
  field_simp [hω]
  linarith

/-- In the 2FP regime (`1 + |B| < A`), the DDP barrier exponent `γ = I_β / (2 ω)` equals
`S_inst / ω`, where `S_inst = (1/2) ∮_β √V₀ dτ = ∫_{τ_-}^{τ_+} √(f_- f_+) dτ = I_β / 2 > 0`
(`main.tex:475, 994, 1037`). -/
theorem rsj2FP_instantonAction_eq_half_beta {A B : ℝ} (hA : 1 + |B| < A) :
    2 * (∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, Real.sqrt (rsjPotentialZero A B τ)) =
      rsjBetaIntegral A B ∧ 0 < rsjBetaIntegral A B := by
  have heq :
      2 * (∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, Real.sqrt (rsjPotentialZero A B τ)) =
        rsjBetaIntegral A B := by
    rw [rsjBetaIntegral_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [rsjPotentialZero_apply, show (1 - (B + A * Real.cos τ) ^ 2) / 4 =
      (1 - (B + A * Real.cos τ) ^ 2) / 2 ^ 2 by norm_num,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
    ring
  have hord := twoFold_ordering hA
  have hpos : 0 < rsjBetaIntegral A B := by
    rw [← heq]
    refine mul_pos two_pos (intervalIntegral.integral_pos hord.2.1 ?_ (fun τ _ ↦ Real.sqrt_nonneg _)
      ?_)
    · have hc : Continuous fun τ ↦ Real.sqrt (rsjPotentialZero A B τ) := by
        simp_rw [rsjPotentialZero_apply]; fun_prop
      exact hc.continuousOn
    · let τm : ℝ := (rsjFoldMinus A B + rsjFoldPlus A B) / 2
      have hmem : τm ∈ Set.Icc (rsjFoldMinus A B) (rsjFoldPlus A B) :=
        ⟨by dsimp [τm]; linarith [hord.2.1], by dsimp [τm]; linarith [hord.2.1]⟩
      have hfm : 0 < rsjFMinus A B τm := twoFold_fMinus_pos_on_Ioi hA
        (by dsimp [τm]; linarith [hord.2.1]) (by dsimp [τm]; linarith [hord.2.1, hord.2.2])
      have hfp : 0 < rsjFPlus A B τm := twoFold_fPlus_pos_on_Icc hA
        (by dsimp [τm]; linarith [hord.1, hord.2.1]) (by dsimp [τm]; linarith [hord.2.1])
      refine ⟨τm, hmem, Real.sqrt_pos.mpr ?_⟩
      rw [rsjPotentialZero_def]
      exact mul_pos hfm hfp
  exact ⟨heq, hpos⟩

/-! ### 3. Compiling counterexamples (`main.tex` vs. `README.md#formalization-notes`) -/

/-- Counterexample to `main.tex:374` (`NFP-c` complex fold-point formula
`τ_± = π(1 ± δ)/2 ∓ i δ arcosh((1 ∓ B)/A)`): at `A = 0.3, B = 0.2` (`|A| + |B| = 0.5 < 1`,
so `IsNoFoldDiamond (3/10) (1/5)` holds with `δ = 1`), the source formula gives
`f_+(π - i arcosh((1 - B)/A)) = 1/5 ≠ 0`, whereas the corrected `rsjComplexFoldDiamondPlus`
is an exact zero (`rsjFPlusC_rsjComplexFoldDiamondPlus`). Furthermore, at `A = -0.3, B = 0.2`,
`(1 - B)/A = -8/3 < 1` lies outside the real `arcosh` domain `[1, ∞)`. -/
theorem errata_nfp_diamond_counterexample :
    let A : ℝ := 3 / 10
    let B : ℝ := 1 / 5
    IsNoFoldDiamond A B ∧
    IsNoFoldDiamond (-A) B ∧
    (let τPlusPaper : ℂ :=
      (π : ℂ) - Complex.I * (Real.arcosh ((1 - B) / A) : ℂ)
     rsjFPlusC A B τPlusPaper = (1 / 5 : ℂ) ∧ rsjFPlusC A B τPlusPaper ≠ 0) ∧
    (1 - B) / (-A) < 1 ∧
    rsjFPlusC A B (rsjComplexFoldDiamondPlus A B) = 0 ∧
    rsjFMinusC A B (rsjComplexFoldDiamondMinus A B) = 0 := by
  have hD : IsNoFoldDiamond (3 / 10) (1 / 5) := by
    rw [isNoFoldDiamond_iff]; norm_num
  have hDn : IsNoFoldDiamond (-(3 / 10)) (1 / 5) := by
    rw [isNoFoldDiamond_iff]; norm_num
  have hge : (1 : ℝ) ≤ (1 - 1 / 5 : ℝ) / (3 / 10) := by norm_num
  have hcosh : Real.cosh (Real.arcosh ((1 - 1 / 5 : ℝ) / (3 / 10))) = 8 / 3 := by
    rw [Real.cosh_arcosh hge]; norm_num
  have hcos : Complex.cos ((π : ℂ) - Complex.I * (Real.arcosh ((1 - 1 / 5 : ℝ) / (3 / 10)) : ℂ)) =
      -((8 / 3 : ℝ) : ℂ) := by
    rw [Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi,
      mul_comm Complex.I _, Complex.cos_mul_I, ← Complex.ofReal_cosh, hcosh]
    push_cast
    ring
  have hval : rsjFPlusC (3 / 10) (1 / 5)
      ((π : ℂ) - Complex.I * (Real.arcosh ((1 - 1 / 5 : ℝ) / (3 / 10)) : ℂ)) = (1 / 5 : ℂ) := by
    rw [rsjFPlusC_apply, hcos]; norm_num
  refine ⟨hD, hDn, ⟨hval, ?_⟩, by norm_num,
    rsjFPlusC_rsjComplexFoldDiamondPlus hD (by norm_num),
    rsjFMinusC_rsjComplexFoldDiamondMinus hD (by norm_num)⟩
  rw [hval]; norm_num

/-- Counterexample to the closed inequalities in `tab:FP-regimes` (`main.tex:333–334`):
1. `(A, B) = (0, 1)` satisfies `IsSingleFoldRegimeClosed 0 1` (`|1 - 1| ≤ |0| ≤ 1 + 1`, `B > 0`),
   yet `rsjFMinus 0 1 τ = 0` identically for all `τ : ℝ` (degenerate zero forcing, no simple
   fold `f_-' ≠ 0`).
2. `(A, B) = (2, 1)` satisfies both `IsTwoFoldRegimeClosed 2 1` (`|2| - |1| = 1 ≥ 1`) and
   `IsSingleFoldRegimeClosed 2 1` (`0 ≤ 2 ≤ 2`, `B > 0`), showing boundary overlap where the fold
   points coalesce at `rsjFoldPlus 2 1 = π` (`f₊'(π) = 0`), while `(A, B) = (1, 2)` satisfies both
   `IsSingleFoldRegimeClosed 1 2` and `IsNoFoldRegimeClosed 1 2` with coalescing fold
   `rsjFoldMinus 1 2 = π` (`f₋'(π) = 0`). -/
theorem errata_closed_regime_boundary_counterexample :
    IsSingleFoldRegimeClosed 0 1 ∧
      (∀ τ : ℝ, rsjFMinus 0 1 τ = 0 ∧ deriv (rsjFMinus 0 1) τ = 0) ∧
      (IsTwoFoldRegimeClosed 2 1 ∧ IsSingleFoldRegimeClosed 2 1 ∧
        rsjFoldPlus 2 1 = π ∧ deriv (rsjFPlus 2 1) (rsjFoldPlus 2 1) = 0) ∧
      (IsSingleFoldRegimeClosed 1 2 ∧ IsNoFoldRegimeClosed 1 2 ∧
        rsjFoldMinus 1 2 = π ∧ deriv (rsjFMinus 1 2) (rsjFoldMinus 1 2) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSingleFoldRegimeClosed_iff]; left; norm_num
  · intro τ; refine ⟨?_, ?_⟩
    · simp [rsjFMinus_apply]
    · rw [deriv_rsjFMinus]; ring
  · have hp : rsjFoldPlus 2 1 = π := by
      rw [rsjFoldPlus_apply, show (-1 - 1 : ℝ) / 2 = -1 by norm_num, Real.arccos_neg_one]
    have hdp : deriv (rsjFPlus 2 1) (rsjFoldPlus 2 1) = 0 := by
      rw [hp, deriv_rsjFPlus, Real.sin_pi, mul_zero]
    refine ⟨by rw [isTwoFoldRegimeClosed_iff]; norm_num,
      by rw [isSingleFoldRegimeClosed_iff]; left; norm_num, hp, hdp⟩
  · have hm : rsjFoldMinus 1 2 = π := by
      rw [rsjFoldMinus_apply, show (1 - 2 : ℝ) / 1 = -1 by norm_num, Real.arccos_neg_one]
    have hdm : deriv (rsjFMinus 1 2) (rsjFoldMinus 1 2) = 0 := by
      rw [hm, deriv_rsjFMinus, Real.sin_pi, mul_zero]
    refine ⟨by rw [isSingleFoldRegimeClosed_iff]; left; norm_num,
      by rw [isNoFoldRegimeClosed_iff]; norm_num, hm, hdm⟩

/-- Counterexample to `main.tex:802–804` (`C = √(1 - (A - B)²)` in Appendix B) vs.
`main.tex:970–972` (`C = 2 √((A - B)² - 1)` in Appendix D): at `(A, B) = (2.5, 0.7)` (in `2FP`,
`1 + |B| < A`), `1 - (A - B)² = -56/25 < 0` makes the real square root under `main.tex:804` vanish
(`0`) and its absolute complex norm miss the `main.tex:972` coefficient by a factor of `2`, while
`rsjActionIntegrand_weierstrass_eq` proves the exact factor `2 √((A - B)² - 1) = 2 √(56/25)`. -/
theorem errata_weierstrass_constant_counterexample :
    let A : ℝ := 5 / 2
    let B : ℝ := 7 / 10
    1 + |B| < A ∧
      1 - (A - B) ^ 2 < 0 ∧
      Real.sqrt (1 - (A - B) ^ 2) = 0 ∧
      rsjActionFormConst A B > 0 ∧
      (2 / (1 + Real.tan (1 / 10 : ℝ) ^ 2)) *
        Real.sqrt ((B + A * Real.cos (1 / 5)) ^ 2 - 1) =
        rsjActionFormConst A B *
          (Real.sqrt ((rsjUZeroSq A B - Real.tan (1 / 10) ^ 2) *
            (rsjUInfSq A B - Real.tan (1 / 10) ^ 2)) /
            (1 + Real.tan (1 / 10) ^ 2) ^ 2) := by
  have hA : (1 : ℝ) + |7 / 10| < 5 / 2 := by norm_num
  have hneg : (1 : ℝ) - (5 / 2 - 7 / 10) ^ 2 < 0 := by norm_num
  have hpos : (0 : ℝ) < rsjActionFormConst (5 / 2) (7 / 10) := by
    rw [rsjActionFormConst_apply]
    refine mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num))
  have hcos_ne : Real.cos ((1 / 5 : ℝ) / 2) ≠ 0 := by
    have hgt : -(π / 2) < (1 / 5 : ℝ) / 2 := by linarith [Real.pi_pos]
    have hlt : (1 / 5 : ℝ) / 2 < π / 2 := by linarith [Real.two_le_pi]
    exact (Real.cos_pos_of_mem_Ioo ⟨hgt, hlt⟩).ne'
  have heq := rsjActionIntegrand_weierstrass_eq hA hcos_ne
  rw [show ((1 / 5 : ℝ) / 2) = 1 / 10 by norm_num] at heq
  exact ⟨hA, hneg, Real.sqrt_eq_zero_of_nonpos hneg.le, hpos, heq⟩

/-- Witness verifying the modulus discrepancy at `main.tex:943–944` vs. `main.tex:796, 935`:
for `k = 1.6 > 1` (`κ = 1 / k = 5 / 8`), if `k' = √(1 - k²)` or `1 / √(1 - κ²)` then
`1 / √(1 - κ²) > 1` lies outside `[0, 1)`, whereas the genuine Legendre modulus of the imaginary
term in `rsjDehnTwist_ellipticPi` is `√(1 - κ²) = √(39)/8 ∈ (0, 1)`, which agrees with `1 / k'`
only under the T-duality sign convention `(k')² = -k²/(1 - k²) = 1/(1 - κ²)`. -/
theorem errata_dehnTwist_kprime_modulus_witness :
    let k : ℝ := 8 / 5
    let κ : ℝ := k⁻¹
    1 < k ∧ 1 < 1 / Real.sqrt (1 - κ ^ 2) ∧
      Real.sqrt (1 - κ ^ 2) ∈ Set.Ioo 0 1 ∧
      (-k ^ 2 / (1 - k ^ 2)) = 1 / (1 - κ ^ 2) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · have hpos : (0 : ℝ) < Real.sqrt (1 - (8 / 5 : ℝ)⁻¹ ^ 2) :=
      Real.sqrt_pos.mpr (by norm_num)
    rw [one_lt_div hpos, Real.sqrt_lt' one_pos]
    norm_num
  · exact ⟨Real.sqrt_pos.mpr (by norm_num),
      (Real.sqrt_lt' one_pos).mpr (by norm_num)⟩

private lemma ddpS_asymptotic_strict_lt_of_nonneg {γ₁ : ℝ} (hγ : 0 ≤ γ₁) :
    2 * ddpS γ₁ ^ 2 = 2 * Real.exp (2 * γ₁) - 1 + Real.exp (-2 * γ₁) / 8 ∧
      2 * ddpS γ₁ ^ 2 < 2 * Real.exp (2 * γ₁) := by
  have h := ddpS_sq_asymptotic γ₁
  have hexp_le : Real.exp (-2 * γ₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨h, by linarith⟩

private lemma sfp_beta_imagPart_neg_witness :
    rsjSfpBetaImagPart (4 / 5) (1 / 2) < 0 := by
  have hlt : 1 < (1 + (1 / 2 : ℝ)) / (4 / 5) := by norm_num
  have hyp_pos : 0 < Real.arcosh ((1 + (1 / 2 : ℝ)) / (4 / 5)) :=
    (Real.arcosh_pos_iff hlt.le).mpr hlt
  have hint_pos :
      0 < ∫ y in (0 : ℝ)..Real.arcosh ((1 + (1 / 2 : ℝ)) / (4 / 5)),
        Real.sqrt (1 - ((1 / 2 : ℝ) - (4 / 5) * Real.cosh y) ^ 2) := by
    refine intervalIntegral.integral_pos hyp_pos
      (Continuous.continuousOn (by fun_prop))
      (fun y _ ↦ Real.sqrt_nonneg _) ?_
    refine ⟨0, ⟨le_rfl, hyp_pos.le⟩, Real.sqrt_pos.mpr ?_⟩
    rw [Real.cosh_zero]
    norm_num
  rw [rsjSfpBetaImagPart_def]
  exact neg_lt_zero.mpr hint_pos

/-- Verification of the factor-of-2 `γ` overloading and finite-`γ` DDP mismatch
(`main.tex:670–671` vs. `1037, 1045, 1048–1050`), plus the SFP `θ₂` remark (`main.tex:1050`):
1. If `γ₁ = I_β / (2 ω) ≥ 0` (`main.tex:1037`) and `γ₂ = (2 Re I_β - Im I_α) / (2 ω)`
   (`main.tex:671`), then for `Im I_α = 0` (`2FP`), `γ₂ = 2 γ₁`, and
   `2 s(γ₁)² = 2 e^{γ₂} - 1 + e^{-γ₂}/8 < 2 e^{γ₂}` strictly.
2. In the `A > 0, B > 0` SFP regime at `(A, B, ω) = (4/5, 1/2, 1/5)`, `main.tex:671` already
   gives `θ₂ = 0`, whereas subtracting `Im I_β / ω` again yields `-(Im I_β / ω) > 0`, since
   `rsjSfpBetaImagPart (4/5) (1/2) < 0`. -/
theorem errata_ddp_gamma_and_sfp_theta2_witness :
    (∀ γ₁ : ℝ, 0 ≤ γ₁ → let γ₂ := 2 * γ₁
      2 * ddpS γ₁ ^ 2 = 2 * Real.exp γ₂ - 1 + Real.exp (-γ₂) / 8 ∧
      2 * ddpS γ₁ ^ 2 < 2 * Real.exp γ₂) ∧
    (let A : ℝ := 4 / 5
     let B : ℝ := 1 / 2
     let ω : ℝ := 1 / 5
     let θ₁ := rsjAlphaIntegral A B / (2 * ω)
     let θ₂ := θ₁ - (rsjSfpBetaImagPart A B + π * B) / ω
     IsSingleFoldRegime A B ∧ θ₂ = 0 ∧ rsjSfpBetaImagPart A B < 0 ∧
       0 < θ₂ - rsjSfpBetaImagPart A B / ω) := by
  refine ⟨fun γ₁ hγ ↦ ?_, ?_⟩
  · dsimp only
    simpa [neg_mul] using ddpS_asymptotic_strict_lt_of_nonneg hγ
  · have hS : IsSingleFoldRegime (4 / 5) (1 / 2) := by
      rw [isSingleFoldRegime_iff]
      left
      refine ⟨by norm_num, by norm_num, by norm_num⟩
    have hθ : rsjAlphaIntegral (4 / 5) (1 / 2) / (2 * (1 / 5)) -
        (rsjSfpBetaImagPart (4 / 5) (1 / 2) + π * (1 / 2)) / (1 / 5) = 0 :=
      rsjSFP_ddp_theta2_eq_zero (by norm_num) (by norm_num) hS (by norm_num)
    have him : rsjSfpBetaImagPart (4 / 5) (1 / 2) < 0 := sfp_beta_imagPart_neg_witness
    refine ⟨hS, hθ, him, ?_⟩
    rw [hθ, zero_sub]
    exact neg_pos.mpr (div_neg_of_neg_of_pos him (by norm_num))

/-! ### 4. Joint non-vacuity and constant-driving monodromy witnesses -/

/-- Joint intended-domain non-vacuity witness across the four RSJ regimes (`2FP`, `SFP`, `NFP-c`,
`NFP-t`), elliptic cycle identities, SFP modified phase identity, and Callot harmonic
quantization (`n = 0`). -/
theorem rsj_regimes_and_integrals_nonvacuous :
    (let A : ℝ := 5 / 2; let B : ℝ := 7 / 10; let ω : ℝ := 1 / 10
     IsTwoFoldRegime A B ∧ 1 + |B| < A ∧
       0 < rsjFoldMinus A B ∧ rsjFoldMinus A B < rsjFoldPlus A B ∧ rsjFoldPlus A B < π ∧
       ω * (rsjNodesZeroWell A B ω - rsjNodesPiWell A B ω) = π * B ∧
       rsjKAlphaSq A B + rsjKBetaSq A B = 1 ∧
       2 * (∫ τ in rsjFoldMinus A B..rsjFoldPlus A B, Real.sqrt (rsjPotentialZero A B τ)) =
         rsjBetaIntegral A B) ∧
    (let A : ℝ := 4 / 5; let B : ℝ := 1 / 2; let ω : ℝ := 1 / 5
     IsSingleFoldRegime A B ∧
       2 * π * B = rsjAlphaIntegral A B - 2 * rsjSfpBetaImagPart A B ∧
       rsjAlphaIntegral A B / (2 * ω) - (rsjSfpBetaImagPart A B + π * B) / ω = 0) ∧
    (let A : ℝ := 3 / 10; let B : ℝ := 1 / 5
     IsNoFoldDiamond A B ∧ IsNoFoldRegime A B ∧
       rsjFPlusC A B (rsjComplexFoldDiamondPlus A B) = 0 ∧
       rsjFMinusC A B (rsjComplexFoldDiamondMinus A B) = 0) ∧
    (let A : ℝ := 1 / 2; let B : ℝ := 2
     IsNoFoldTails A B ∧ IsNoFoldRegime A B ∧
       rsjFPlusC A B (rsjComplexFoldTailPlus A B) = 0 ∧
       rsjFMinusC A B (rsjComplexFoldTailMinus A B) = 0) ∧
    (let A : ℝ := 1; let B : ℝ := 1 / 2
     let ω : ℝ := ((A + B) ^ 2 - 1) / (2 * Real.sqrt (A * (A + B)))
     0 < A * (A + B) ∧ 0 < ω ∧
       ∀ τ : ℝ, -ω ^ 2 *
           deriv (deriv (Real.harmonicOscillatorEigenfun (rsjHarmonicScale A B ω) 0)) τ +
         rsjHarmonicPotential A B τ *
           Real.harmonicOscillatorEigenfun (rsjHarmonicScale A B ω) 0 τ = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hA : (1 : ℝ) + |7 / 10| < 5 / 2 := by norm_num
    have h2 : IsTwoFoldRegime (5 / 2) (7 / 10) := by rw [isTwoFoldRegime_iff]; norm_num
    have hord := twoFold_ordering hA
    have hden : ((5 / 2 : ℝ) + 1) ^ 2 - (7 / 10) ^ 2 ≠ 0 := by norm_num
    exact ⟨h2, hA, hord.1, hord.2.1, hord.2.2, rsjNodes_diff_exact hA (by norm_num),
      rsjKAlphaSq_add_rsjKBetaSq hden, (rsj2FP_instantonAction_eq_half_beta hA).1⟩
  · have hS : IsSingleFoldRegime (4 / 5) (1 / 2) := by
      rw [isSingleFoldRegime_iff]; left; refine ⟨by norm_num, by norm_num, by norm_num⟩
    exact ⟨hS, rsjSFP_modified_phase_identity (by norm_num) (by norm_num) hS,
      rsjSFP_ddp_theta2_eq_zero (by norm_num) (by norm_num) hS (by norm_num)⟩
  · have hD : IsNoFoldDiamond (3 / 10) (1 / 5) := by rw [isNoFoldDiamond_iff]; norm_num
    exact ⟨hD, (isNoFoldRegime_iff_diamond_or_tails (3 / 10) (1 / 5)).mpr (Or.inl hD),
      rsjFPlusC_rsjComplexFoldDiamondPlus hD (by norm_num),
      rsjFMinusC_rsjComplexFoldDiamondMinus hD (by norm_num)⟩
  · have hT : IsNoFoldTails (1 / 2) 2 := by rw [isNoFoldTails_iff]; norm_num
    exact ⟨hT, (isNoFoldRegime_iff_diamond_or_tails (1 / 2) 2).mpr (Or.inr hT),
      rsjFPlusC_rsjComplexFoldTailPlus hT (by norm_num),
      rsjFMinusC_rsjComplexFoldTailMinus hT (by norm_num)⟩
  · have hpos : (0 : ℝ) < 1 * (1 + 1 / 2) := by norm_num
    have hnum : (0 : ℝ) < (1 + 1 / 2 : ℝ) ^ 2 - 1 := by norm_num
    have hω : 0 < ((1 + 1 / 2 : ℝ) ^ 2 - 1) / (2 * Real.sqrt (1 * (1 + 1 / 2))) :=
      div_pos hnum (mul_pos two_pos (Real.sqrt_pos.mpr hpos))
    refine ⟨hpos, hω, ?_⟩
    rw [rsjHarmonicOscillator_zeroEnergy_iff_callot_pos hpos hω 0]
    have hs : Real.sqrt (1 * (1 + 1 / 2 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hs]
    norm_num

private lemma rsjLinearMatrix_zero_A_const (B ω τ : ℝ) :
    rsjLinearMatrix 0 B ω τ = rsjLinearMatrix 0 B ω 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rsjLinearMatrix_zero_zero, rsjLinearMatrix_zero_one, rsjLinearMatrix_one_zero,
      rsjLinearMatrix_one_one, rsjFPlus_apply, rsjFMinus_apply]

private lemma rsjMonodromy_zero_A_eq_exp (B ω : ℝ) :
    rsjMonodromy 0 B ω = NormedSpace.exp ((2 * π) • rsjLinearMatrix 0 B ω 0) := by
  have hfn : rsjLinearMatrix 0 B ω = fun _ ↦ rsjLinearMatrix 0 B ω 0 :=
    funext (rsjLinearMatrix_zero_A_const B ω)
  rw [rsjMonodromy_apply, hfn]
  exact TauCeti.dysonSeriesLeft_const (rsjLinearMatrix 0 B ω 0) (2 * π)

private lemma sq_rsjLinearMatrix_zero_A {B ω : ℝ} (hω : ω ≠ 0) :
    ((2 * π) • rsjLinearMatrix 0 B ω 0) ^ 2 =
      ((π ^ 2 * (1 - B ^ 2) / ω ^ 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  have h01 : rsjLinearMatrix 0 B ω 0 0 1 = (1 + B) / (2 * ω) := by
    rw [rsjLinearMatrix_zero_one, rsjFPlus_apply]; ring
  have h10 : rsjLinearMatrix 0 B ω 0 1 0 = (1 - B) / (2 * ω) := by
    rw [rsjLinearMatrix_one_zero, rsjFMinus_apply]; ring
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, sq, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, rsjLinearMatrix_zero_zero, rsjLinearMatrix_one_one,
      mul_zero, zero_mul, add_zero, zero_add, h01, h10, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
  · field_simp [hω]; ring
  · field_simp [hω]; ring

private lemma exp_eq_of_product_ode {M : Matrix (Fin 2) (Fin 2) ℝ}
    {Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hZ0 : Z 0 = 1)
    (hZ : ∀ s : ℝ, HasDerivAt Z (M * Z s) s) :
    NormedSpace.exp M = Z 1 := by
  have h := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ : ℝ ↦ M) continuous_const hZ 1
  rw [TauCeti.dysonSeriesLeft_const, one_smul, hZ0, mul_one] at h
  exact h.symm

private lemma exp_neg_sq_smul {M : Matrix (Fin 2) (Fin 2) ℝ} {α : ℝ} (hα : α ≠ 0)
    (hsq : M ^ 2 = (-(α ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    NormedSpace.exp M = Real.cos α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sin α / α) • M := by
  let Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Real.cos (s * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sin (s * α) / α) • M
  have hZ0 : Z 0 = 1 := by simp [Z]
  have hZ : ∀ s : ℝ, HasDerivAt Z (M * Z s) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * α) α s := by
      simpa using (hasDerivAt_id s).mul_const α
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (t * α)) (-Real.sin (s * α) * α) s := by
      have h1 := (Real.hasDerivAt_cos (s * α)).comp s hlin
      exact h1.congr_deriv (by ring)
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (t * α) / α) (Real.cos (s * α)) s := by
      have h1 := ((Real.hasDerivAt_sin (s * α)).comp s hlin).div_const α
      exact h1.congr_deriv (by field_simp [hα])
    have hsum := (hc.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (hs.smul_const M)
    refine hsum.congr_deriv ?_
    dsimp only [Z]
    rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← sq, hsq, smul_smul]
    have hneg : (-Real.sin (s * α) * α) = (Real.sin (s * α) / α) * -(α ^ 2) := by
      field_simp [hα]
    rw [hneg, add_comm]
  simpa [Z] using exp_eq_of_product_ode hZ0 hZ

private lemma exp_pos_sq_smul {M : Matrix (Fin 2) (Fin 2) ℝ} {α : ℝ} (hα : α ≠ 0)
    (hsq : M ^ 2 = (α ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    NormedSpace.exp M = Real.cosh α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh α / α) • M := by
  let Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Real.cosh (s * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh (s * α) / α) • M
  have hZ0 : Z 0 = 1 := by simp [Z]
  have hZ : ∀ s : ℝ, HasDerivAt Z (M * Z s) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * α) α s := by
      simpa using (hasDerivAt_id s).mul_const α
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cosh (t * α)) (Real.sinh (s * α) * α) s := by
      have h1 := (Real.hasDerivAt_cosh (s * α)).comp s hlin
      exact h1.congr_deriv (by ring)
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * α) / α) (Real.cosh (s * α)) s := by
      have h1 := ((Real.hasDerivAt_sinh (s * α)).comp s hlin).div_const α
      exact h1.congr_deriv (by field_simp [hα])
    have hsum := (hc.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (hs.smul_const M)
    refine hsum.congr_deriv ?_
    dsimp only [Z]
    rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← sq, hsq, smul_smul]
    have hpos : Real.sinh (s * α) * α = (Real.sinh (s * α) / α) * (α ^ 2) := by
      field_simp [hα]
    rw [hpos, add_comm]
  simpa [Z] using exp_eq_of_product_ode hZ0 hZ

private lemma exp_sq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hsq : M ^ 2 = 0) :
    NormedSpace.exp M = 1 + M := by
  let Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • M
  have hZ0 : Z 0 = 1 := by simp [Z]
  have hZ : ∀ s : ℝ, HasDerivAt Z (M * Z s) s := fun s ↦ by
    have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 s :=
      hasDerivAt_const s _
    have h1 : HasDerivAt (fun t : ℝ ↦ t • M) ((1 : ℝ) • M) s :=
      (hasDerivAt_id s).smul_const M
    refine (h0.add h1).congr_deriv ?_
    dsimp only [Z]
    rw [zero_add, one_smul, mul_add, mul_one, mul_smul_comm, ← sq, hsq, smul_zero, add_zero]
  simpa [Z] using exp_eq_of_product_ode hZ0 hZ

private lemma trace_exp_neg_sq_smul {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace = 0)
    {α : ℝ} (hα : α ≠ 0) (hsq : M ^ 2 = (-(α ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    (NormedSpace.exp M).trace = 2 * Real.cos α := by
  rw [exp_neg_sq_smul hα hsq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, htr, smul_zero, add_zero, smul_eq_mul]
  norm_num [mul_comm]

private lemma trace_exp_pos_sq_smul {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace = 0)
    {α : ℝ} (hα : α ≠ 0) (hsq : M ^ 2 = (α ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    (NormedSpace.exp M).trace = 2 * Real.cosh α := by
  rw [exp_pos_sq_smul hα hsq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, htr, smul_zero, add_zero, smul_eq_mul]
  norm_num [mul_comm]

/-- Concrete constant-driving (`A = 0`) realizations of all four Floquet–Poincaré dynamical
regimes (`gap`, `band-gap edge`, `band`, and `band center`) of `SchrodingerFloquet.lean`:
- **Gap (`2 < |Δ|`, phase-locked)**: `(A, B, ω) = (0, 0, 1)` gives `Δ = 2 cosh π > 2`;
- **Edge (`|Δ| = 2`, parabolic balanced)**: `(A, B, ω) = (0, 1, 1)` gives `Δ = 2`;
- **Band (`|Δ| < 2`, no fixed point)**: `(A, B, ω) = (0, 2, 3 √3)` gives `α = π / 3` and `Δ = 1`;
- **Band center (`Δ = 0`, duck that never jumps)**: `(A, B, ω) = (0, 2, 2 √3)` gives
  `α = π / 2`, `Δ = 0`, `M² = -1`, and `circleRotationNumber = 1 / 2`. -/
theorem rsjMonodromy_const_driving_realizations :
    (let ω : ℝ := 1
     rsjHillDiscriminant 0 0 ω = 2 * Real.cosh π ∧
       2 < |rsjHillDiscriminant 0 0 ω| ∧
       Dynamics.circleRotationNumber (rsjPoincareMap 0 0 ω) = 0) ∧
    (let ω : ℝ := 1
     rsjHillDiscriminant 0 1 ω = 2 ∧
       |rsjHillDiscriminant 0 1 ω| = 2 ∧
       Dynamics.circleRotationNumber (rsjPoincareMap 0 1 ω) = 0) ∧
    (let ω : ℝ := 3 * Real.sqrt 3
     rsjHillDiscriminant 0 2 ω = 1 ∧
       |rsjHillDiscriminant 0 2 ω| < 2 ∧
       (∀ z : UnitAddCircle, rsjPoincareMap 0 2 ω z ≠ z) ∧
       Dynamics.circleRotationNumber (rsjPoincareMap 0 2 ω) ≠ 0) ∧
    (let ω : ℝ := 2 * Real.sqrt 3
     rsjHillDiscriminant 0 2 ω = 0 ∧
       rsjMonodromy 0 2 ω ^ 2 = -1 ∧
       Dynamics.circleRotationNumber (rsjPoincareMap 0 2 ω) = 1 / 2 ∧
       ∀ z : UnitAddCircle, rsjPoincareMap 0 2 ω (rsjPoincareMap 0 2 ω z) = z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htr_M : ((2 * π) • rsjLinearMatrix 0 0 1 0).trace = 0 := by
      simp [Matrix.trace_smul]
    have hsq := sq_rsjLinearMatrix_zero_A (B := 0) (ω := 1) one_ne_zero
    have hsq' : ((2 * π) • rsjLinearMatrix 0 0 1 0) ^ 2 =
        (π ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simpa using hsq
    have hΔ : rsjHillDiscriminant 0 0 1 = 2 * Real.cosh π := by
      rw [rsjHillDiscriminant_eq_trace, rsjMonodromy_zero_A_eq_exp]
      exact trace_exp_pos_sq_smul htr_M Real.pi_ne_zero hsq'
    have hgt : 2 < |rsjHillDiscriminant 0 0 1| := by
      rw [hΔ, abs_of_pos (by linarith [Real.one_lt_cosh.mpr Real.pi_ne_zero])]
      linarith [Real.one_lt_cosh.mpr Real.pi_ne_zero]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrot⟩ :=
      rsjGap_poincare_quantized one_ne_zero hgt
    exact ⟨hΔ, hgt, hrot⟩
  · have hsq := sq_rsjLinearMatrix_zero_A (B := 1) (ω := 1) one_ne_zero
    have hsq0 : ((2 * π) • rsjLinearMatrix 0 1 1 0) ^ 2 = 0 := by
      simpa using hsq
    have hexp : NormedSpace.exp ((2 * π) • rsjLinearMatrix 0 1 1 0) =
        1 + (2 * π) • rsjLinearMatrix 0 1 1 0 := exp_sq_zero hsq0
    have hΔ : rsjHillDiscriminant 0 1 1 = 2 := by
      rw [rsjHillDiscriminant_eq_trace, rsjMonodromy_zero_A_eq_exp, hexp, Matrix.trace_add,
        Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, rsjLinearMatrix_trace, smul_zero,
        add_zero]
      norm_num
    have h2 : |rsjHillDiscriminant 0 1 1| = 2 := by rw [hΔ]; norm_num
    obtain ⟨_, _, _, _, _, _, hrot, _, _⟩ := rsjEdge_poincare_neutral one_ne_zero h2
    exact ⟨hΔ, h2, hrot⟩
  · have hω : (3 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    have htr_M : ((2 * π) • rsjLinearMatrix 0 2 (3 * Real.sqrt 3) 0).trace = 0 := by
      simp [Matrix.trace_smul]
    have hsq : ((2 * π) • rsjLinearMatrix 0 2 (3 * Real.sqrt 3) 0) ^ 2 =
        (-(π / 3) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sq_rsjLinearMatrix_zero_A (B := 2) hω]
      congr 1
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp
      rw [hs3]
      ring
    have hΔ : rsjHillDiscriminant 0 2 (3 * Real.sqrt 3) = 1 := by
      rw [rsjHillDiscriminant_eq_trace, rsjMonodromy_zero_A_eq_exp,
        trace_exp_neg_sq_smul htr_M (div_ne_zero Real.pi_ne_zero (by norm_num)) hsq,
        Real.cos_pi_div_three]
      norm_num
    have hlt : |rsjHillDiscriminant 0 2 (3 * Real.sqrt 3)| < 2 := by rw [hΔ]; norm_num
    obtain ⟨_, hnofix, _, hrot_ne⟩ := rsjBand_poincare_no_fixedPt hω hlt
    exact ⟨hΔ, hlt, hnofix, hrot_ne⟩
  · have hω : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    have htr_M : ((2 * π) • rsjLinearMatrix 0 2 (2 * Real.sqrt 3) 0).trace = 0 := by
      simp [Matrix.trace_smul]
    have hsq : ((2 * π) • rsjLinearMatrix 0 2 (2 * Real.sqrt 3) 0) ^ 2 =
        (-(π / 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sq_rsjLinearMatrix_zero_A (B := 2) hω]
      congr 1
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp
      rw [hs3]
      ring
    have hΔ : rsjHillDiscriminant 0 2 (2 * Real.sqrt 3) = 0 := by
      rw [rsjHillDiscriminant_eq_trace, rsjMonodromy_zero_A_eq_exp,
        trace_exp_neg_sq_smul htr_M (div_ne_zero Real.pi_ne_zero (by norm_num)) hsq,
        Real.cos_pi_div_two]
      ring
    obtain ⟨_, _, _, hrot, hper2⟩ := rsjCenter_poincare_half_integer hω hΔ
    exact ⟨hΔ, (rsjCenter_sq_eq_neg_one hΔ).1, hrot, fun z ↦ (hper2 z).1⟩

private lemma hasDerivAt_linearPropagator_mulVec {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Continuous A) (v : Fin 2 → ℝ) (t s : ℝ) :
    HasDerivAt (fun τ ↦ TauCeti.linearPropagator A τ s *ᵥ v)
      (A t *ᵥ (TauCeti.linearPropagator A t s *ᵥ v)) t := by
  have hfn : (fun τ ↦ TauCeti.linearPropagator A τ s *ᵥ v) =
      fun τ ↦ TauCeti.dysonSeriesLeft A τ *ᵥ (TauCeti.dysonSeries (-A) s *ᵥ v) := by
    funext τ
    rw [TauCeti.linearPropagator_def, Matrix.mulVec_mulVec]
  rw [hfn]
  simpa [TauCeti.linearPropagator_def, Matrix.mulVec_mulVec] using
    TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA (TauCeti.dysonSeries (-A) s *ᵥ v) t

private lemma rsjGauge_roundTrip_eq {A B ω : ℝ} {S : Set ℝ} (hS : IsOpen S) (hω : ω ≠ 0)
    (hf : ∀ τ ∈ S, rsjFPlus A B τ ≠ 0) {Y : ℝ → Fin 2 → ℝ}
    (hY : ∀ τ ∈ S, HasDerivWithinAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) S τ) :
    let ψ : ℝ → ℝ := fun τ ↦ Y τ 0 / Real.sqrt |rsjFPlus A B τ|
    let x : ℝ → ℝ := fun τ ↦ Real.sqrt |rsjFPlus A B τ| * ψ τ
    let y : ℝ → ℝ := fun τ ↦ (ω / rsjFPlus A B τ) * deriv x τ
    ∀ τ ∈ S, ![x τ, y τ] = Y τ := by
  intro ψ x y τ hτ
  have hx_eq : ∀ t ∈ S, x t = Y t 0 := fun t ht ↦ by
    have hsne : Real.sqrt |rsjFPlus A B t| ≠ 0 :=
      (Real.sqrt_pos.mpr (abs_pos.mpr (hf t ht))).ne'
    dsimp only [x, ψ]
    exact mul_div_cancel₀ (Y t 0) hsne
  have heq : x =ᶠ[nhds τ] fun t ↦ Y t 0 :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds hτ) hx_eq
  have h0 : HasDerivWithinAt (fun t ↦ Y t 0) (rsjFPlus A B τ / ω * Y τ 1) S τ :=
    (rsjLinearODE_iff_components.mp (hY τ hτ)).1
  have hdx : deriv x τ = rsjFPlus A B τ / ω * Y τ 1 := by
    rw [heq.deriv_eq, (h0.hasDerivAt (hS.mem_nhds hτ)).deriv]
  have hy_eq : y τ = Y τ 1 := by
    dsimp only [y]
    rw [hdx]
    have hfτ := hf τ hτ
    field_simp [hω, hfτ]
  ext i
  fin_cases i
  · exact hx_eq τ hτ
  · exact hy_eq

/-- Non-vacuity witness for the gauge equivalence (`rsjGauge_schrodinger_of_linearODE` and
`rsjGauge_linearODE_of_schrodinger`) across both potential wells in the `2FP` regime
`(A, B, ω) = (5/2, 7/10, 1)`:
- On `S₀ = (-1/10, 1/10)` around `0` (`0 < rsjFPlus`), `Y₀ τ = Ψ(τ) ![1, 0]` produces a nontrivial
  Schrödinger solution `ψ₀` (`ψ₀ 0 ≠ 0`) solving `-ω² ψ₀'' + V ψ₀ = 0` that lifts back to `Y₀`.
- On `Sπ = (π - 1/10, π + 1/10)` around `π` (`rsjFPlus < 0`), `Yπ τ = U(τ, π) ![1, 0]` produces
  a nontrivial Schrödinger solution `ψπ` (`ψπ π ≠ 0`) solving `-ω² ψπ'' + V ψπ = 0` that lifts
  back to `Yπ`. -/
theorem rsjGauge_both_wells_nonvacuous :
    let A : ℝ := 5 / 2
    let B : ℝ := 7 / 10
    let ω : ℝ := 1
    let S₀ : Set ℝ := Set.Ioo (-(1 / 10 : ℝ)) (1 / 10)
    let Sπ : Set ℝ := Set.Ioo (π - 1 / 10) (π + 1 / 10)
    let Y₀ : ℝ → Fin 2 → ℝ :=
      fun τ ↦ TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) τ *ᵥ ![1, 0]
    let Yπ : ℝ → Fin 2 → ℝ :=
      fun τ ↦ TauCeti.linearPropagator (rsjLinearMatrix A B ω) τ π *ᵥ ![1, 0]
    let ψ₀ : ℝ → ℝ := fun τ ↦ Y₀ τ 0 / Real.sqrt |rsjFPlus A B τ|
    let ψπ : ℝ → ℝ := fun τ ↦ Yπ τ 0 / Real.sqrt |rsjFPlus A B τ|
    let Y₀Lift : ℝ → Fin 2 → ℝ := fun τ ↦
      ![Real.sqrt |rsjFPlus A B τ| * ψ₀ τ,
        (ω / rsjFPlus A B τ) * deriv (fun t ↦ Real.sqrt |rsjFPlus A B t| * ψ₀ t) τ]
    let YπLift : ℝ → Fin 2 → ℝ := fun τ ↦
      ![Real.sqrt |rsjFPlus A B τ| * ψπ τ,
        (ω / rsjFPlus A B τ) * deriv (fun t ↦ Real.sqrt |rsjFPlus A B t| * ψπ t) τ]
    IsTwoFoldRegime A B ∧
      (IsOpen S₀ ∧ (0 : ℝ) ∈ S₀ ∧ (∀ τ ∈ S₀, 0 < rsjFPlus A B τ) ∧
        Y₀ 0 0 = 1 ∧ ψ₀ 0 ≠ 0 ∧
        (∀ τ ∈ S₀, DifferentiableAt ℝ ψ₀ τ ∧ DifferentiableAt ℝ (deriv ψ₀) τ ∧
          -ω ^ 2 * deriv (deriv ψ₀) τ + rsjPotential A B ω τ * ψ₀ τ = 0) ∧
        (∀ τ ∈ S₀, HasDerivWithinAt Y₀Lift (rsjLinearMatrix A B ω τ *ᵥ Y₀Lift τ) S₀ τ) ∧
        (∀ τ ∈ S₀, Y₀Lift τ = Y₀ τ)) ∧
      (IsOpen Sπ ∧ π ∈ Sπ ∧ (∀ τ ∈ Sπ, rsjFPlus A B τ < 0) ∧
        Yπ π 0 = 1 ∧ ψπ π ≠ 0 ∧
        (∀ τ ∈ Sπ, DifferentiableAt ℝ ψπ τ ∧ DifferentiableAt ℝ (deriv ψπ) τ ∧
          -ω ^ 2 * deriv (deriv ψπ) τ + rsjPotential A B ω τ * ψπ τ = 0) ∧
        (∀ τ ∈ Sπ, HasDerivWithinAt YπLift (rsjLinearMatrix A B ω τ *ᵥ YπLift τ) Sπ τ) ∧
        (∀ τ ∈ Sπ, YπLift τ = Yπ τ)) := by
  intro A B ω S₀ Sπ Y₀ Yπ ψ₀ ψπ Y₀Lift YπLift
  have h2 : IsTwoFoldRegime A B := by
    rw [isTwoFoldRegime_iff]
    dsimp only [A, B]
    norm_num
  have hcont : Continuous (rsjLinearMatrix A B ω) := continuous_rsjLinearMatrix A B ω
  have hω : ω ≠ 0 := by dsimp only [ω]; exact one_ne_zero
  have hS₀ : IsOpen S₀ := isOpen_Ioo
  have h0_mem : (0 : ℝ) ∈ S₀ := ⟨by norm_num, by norm_num⟩
  have hf₀_pos : ∀ τ ∈ S₀, 0 < rsjFPlus A B τ := fun τ hτ ↦ by
    have hτ_sq : τ ^ 2 < (1 / 10 : ℝ) ^ 2 := by nlinarith [hτ.1, hτ.2]
    have hcos : 1 - (1 / 10 : ℝ) ^ 2 / 2 < Real.cos τ := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := τ)]
    rw [rsjFPlus_apply]
    dsimp only [A, B]
    linarith
  have hf₀ : ∀ τ ∈ S₀, rsjFPlus A B τ ≠ 0 := fun τ hτ ↦ (hf₀_pos τ hτ).ne'
  have hY₀_ode : ∀ τ ∈ S₀, HasDerivWithinAt Y₀ (rsjLinearMatrix A B ω τ *ᵥ Y₀ τ) S₀ τ :=
    fun τ _ ↦ (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hcont ![1, 0] τ).hasDerivWithinAt
  have hY₀_val : Y₀ 0 0 = 1 := by
    dsimp only [Y₀]
    rw [TauCeti.dysonSeriesLeft_zero, Matrix.one_mulVec]
    simp
  have hψ₀_ne : ψ₀ 0 ≠ 0 := by
    dsimp only [ψ₀]
    rw [hY₀_val]
    exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr (hf₀ 0 h0_mem))).ne'
  have hψ₀_ode := rsjGauge_schrodinger_of_linearODE hS₀ hω hf₀ hY₀_ode
  have hY₀Lift_ode := rsjGauge_linearODE_of_schrodinger hS₀ hω hf₀
    (fun τ hτ ↦ (hψ₀_ode τ hτ).1) (fun τ hτ ↦ (hψ₀_ode τ hτ).2.1)
    (fun τ hτ ↦ (hψ₀_ode τ hτ).2.2)
  have hY₀_rt := rsjGauge_roundTrip_eq hS₀ hω hf₀ hY₀_ode
  have hSπ : IsOpen Sπ := isOpen_Ioo
  have hπ_mem : π ∈ Sπ := ⟨by linarith, by linarith⟩
  have hfπ_neg : ∀ τ ∈ Sπ, rsjFPlus A B τ < 0 := fun τ hτ ↦ by
    have hu_sq : (τ - π) ^ 2 < (1 / 10 : ℝ) ^ 2 := by nlinarith [hτ.1, hτ.2]
    have hcos_u : 1 - (1 / 10 : ℝ) ^ 2 / 2 < Real.cos (τ - π) := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := τ - π)]
    have hcos : Real.cos τ < -(1 - (1 / 10 : ℝ) ^ 2 / 2) := by
      rw [← neg_neg (Real.cos τ), ← Real.cos_sub_pi τ]
      linarith
    rw [rsjFPlus_apply]
    dsimp only [A, B]
    linarith
  have hfπ : ∀ τ ∈ Sπ, rsjFPlus A B τ ≠ 0 := fun τ hτ ↦ (hfπ_neg τ hτ).ne
  have hYπ_ode : ∀ τ ∈ Sπ, HasDerivWithinAt Yπ (rsjLinearMatrix A B ω τ *ᵥ Yπ τ) Sπ τ :=
    fun τ _ ↦ (hasDerivAt_linearPropagator_mulVec hcont ![1, 0] τ π).hasDerivWithinAt
  have hYπ_val : Yπ π 0 = 1 := by
    dsimp only [Yπ]
    rw [TauCeti.linearPropagator_self hcont π, Matrix.one_mulVec]
    simp
  have hψπ_ne : ψπ π ≠ 0 := by
    dsimp only [ψπ]
    rw [hYπ_val]
    exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr (hfπ π hπ_mem))).ne'
  have hψπ_ode := rsjGauge_schrodinger_of_linearODE hSπ hω hfπ hYπ_ode
  have hYπLift_ode := rsjGauge_linearODE_of_schrodinger hSπ hω hfπ
    (fun τ hτ ↦ (hψπ_ode τ hτ).1) (fun τ hτ ↦ (hψπ_ode τ hτ).2.1)
    (fun τ hτ ↦ (hψπ_ode τ hτ).2.2)
  have hYπ_rt := rsjGauge_roundTrip_eq hSπ hω hfπ hYπ_ode
  exact ⟨h2, ⟨hS₀, h0_mem, hf₀_pos, hY₀_val, hψ₀_ne, hψ₀_ode, hY₀Lift_ode, hY₀_rt⟩,
    ⟨hSπ, hπ_mem, hfπ_neg, hYπ_val, hψπ_ne, hψπ_ode, hYπLift_ode, hYπ_rt⟩⟩

end Papers.arxiv_2608_00579

end
