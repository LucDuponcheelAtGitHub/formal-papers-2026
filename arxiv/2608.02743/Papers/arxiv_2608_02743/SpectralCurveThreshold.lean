module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SokhotskiLimit
public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Curve Regularization and Sokhotski--Plemelj Boundary Values

Formalization of Section 3.1 of `erratic_draft_revised.tex`
(`arXiv:2608.02743v2`):

* Diagonal analytic regulators `DiagonalResolventRegulator`, the Gaussian regulator
  `gaussianRegulator` (including QFT sub-Gaussian growth `|ρ̄(E)| ≤ C exp(M |E|^α)` for
  `α < 2`, `α = (d - 1) / d`), large-`Λ` unregularized limit `f_Λ → 1`, holomorphicity of
  `regResolvent` off `[E₀, ∞)`, Laplace representation for `Re z < E₀`, Sokhotski--Plemelj
  discontinuity across `(E₀, ∞)`, entire real-valued regulator difference `regulatorDiff`, and
  sheet-independent analytic continuation across the spectral cut.

## Source correspondence

`erratic_draft_revised.tex` (`arXiv:2608.02743v2`), Sec. 3.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open Asymptotics Complex Filter MeasureTheory Metric Set
open scoped Topology

/-! ### Section 3.1: Diagonal Analytic Regulators and the Spectral Curve -/

section DiagonalRegulators

/-- Diagonal analytic regulator `f(E, z)` relative to threshold `E₀` and density `ρbar`: entire in
`z`, real-valued on `ℝ × ℝ`, satisfying the diagonal condition `f(E, E) = 1`, measurable in `E`,
and uniformly compactly integrable against `|ρbar E| / (1 + |E - z|)`. -/
structure DiagonalResolventRegulator (E₀ : ℝ) (ρbar : ℝ → ℝ) where
  /-- Kernel function `f(E, z)`. -/
  fn : ℝ → ℂ → ℂ
  /-- Analyticity in `z : ℂ` for every real energy `E`. -/
  differentiable_fn : ∀ E : ℝ, Differentiable ℂ (fn E)
  /-- Real-valuedness on `ℝ × ℝ`. -/
  real_valued : ∀ E x : ℝ, (fn E (x : ℂ)).im = 0
  /-- Diagonal normalization `f(E, E) = 1`. -/
  diag_eq_one : ∀ E : ℝ, fn E (E : ℂ) = 1
  /-- Measurability in `E` on `(E₀, ∞)` for every `z : ℂ`. -/
  measurable_fn : ∀ z : ℂ, AEStronglyMeasurable (fun E : ℝ ↦ fn E z) (volume.restrict (Ioi E₀))
  /-- Uniform integrable majorant on compact subsets of `ℂ`. -/
  bound_compact : ∀ K : Set ℂ, IsCompact K →
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi E₀) ∧
      ∀ z ∈ K, ∀ E ∈ Ioi E₀, ‖(ρbar E : ℂ) * fn E z‖ / (1 + ‖(E : ℂ) - z‖) ≤ g E

/-- The branch cut `[E₀, ∞) ⊆ ℂ` of the smooth Weyl resolvent. -/
def spectralCut (E₀ : ℝ) : Set ℂ := ((↑) : ℝ → ℂ) '' Ici E₀

/-- Definitional unfolding for `spectralCut`. -/
theorem spectralCut_def (E₀ : ℝ) : spectralCut E₀ = ((↑) : ℝ → ℂ) '' Ici E₀ := by rfl

/-- Membership characterization for `spectralCut E₀`. -/
@[simp] theorem mem_spectralCut_iff (E₀ : ℝ) (z : ℂ) :
    z ∈ spectralCut E₀ ↔ z.im = 0 ∧ E₀ ≤ z.re := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩
  · rintro ⟨him, hre⟩; exact ⟨z.re, hre, Complex.ext rfl him.symm⟩

/-- `spectralCut E₀` is closed in `ℂ`. -/
theorem isClosed_spectralCut (E₀ : ℝ) : IsClosed (spectralCut E₀) := by
  rw [show spectralCut E₀ = {z : ℂ | z.im = 0 ∧ E₀ ≤ z.re} by ext z; simp]
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

/-- Regularized smooth Weyl resolvent `R_{f}(z) = ∫_{E₀}^∞ dE ρbar(E) f(E, z) / (z - E)`. -/
noncomputable def regResolvent {E₀ : ℝ} {ρbar : ℝ → ℝ} (reg : DiagonalResolventRegulator E₀ ρbar)
    (z : ℂ) : ℂ :=
  ∫ E in Ioi E₀, (ρbar E : ℂ) * reg.fn E z / (z - (E : ℂ))

/-- Definitional unfolding for `regResolvent`. -/
theorem regResolvent_def {E₀ : ℝ} {ρbar : ℝ → ℝ} (reg : DiagonalResolventRegulator E₀ ρbar)
    (z : ℂ) :
    regResolvent reg z = ∫ E in Ioi E₀, (ρbar E : ℂ) * reg.fn E z / (z - (E : ℂ)) := by rfl

/-- Regularized thermal partition function `Z_{f}(β, z) = ∫_{E₀}^∞ dE ρbar(E) e^{-β E} f(E, z)`. -/
noncomputable def regPartition {E₀ : ℝ} {ρbar : ℝ → ℝ} (reg : DiagonalResolventRegulator E₀ ρbar)
    (β : ℝ) (z : ℂ) : ℂ :=
  ∫ E in Ioi E₀, (ρbar E : ℂ) * Complex.exp (-((β : ℂ) * (E : ℂ))) * reg.fn E z

/-- Definitional unfolding for `regPartition`. -/
theorem regPartition_def {E₀ : ℝ} {ρbar : ℝ → ℝ} (reg : DiagonalResolventRegulator E₀ ρbar)
    (β : ℝ) (z : ℂ) :
    regPartition reg β z =
      ∫ E in Ioi E₀, (ρbar E : ℂ) * Complex.exp (-((β : ℂ) * (E : ℂ))) * reg.fn E z := by rfl

/-- Entire regulator difference `E_{f, f̃}(z)` extending `R_{f}(z) - R_{f̃}(z)` across `[E₀, ∞)`. -/
noncomputable def regulatorDiff {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar) (z : ℂ) : ℂ :=
  ∫ E in Ioi E₀, (ρbar E : ℂ) * (dslope (reg₁.fn E) (E : ℂ) z - dslope (reg₂.fn E) (E : ℂ) z)

/-- Definitional unfolding for `regulatorDiff`. -/
theorem regulatorDiff_def {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar) (z : ℂ) :
    regulatorDiff reg₁ reg₂ z =
      ∫ E in Ioi E₀, (ρbar E : ℂ) *
        (dslope (reg₁.fn E) (E : ℂ) z - dslope (reg₂.fn E) (E : ℂ) z) := by rfl

/-- Gaussian diagonal regulator kernel `f_Λ(E, z) = exp(-(E - z)^2 / (2 Λ^2))`. -/
noncomputable def gaussianRegulatorFn (Λ E : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(((E : ℂ) - z) ^ 2 / (2 * (Λ : ℂ) ^ 2)))

/-- Definitional unfolding for `gaussianRegulatorFn`. -/
theorem gaussianRegulatorFn_def (Λ E : ℝ) (z : ℂ) :
    gaussianRegulatorFn Λ E z =
      Complex.exp (-(((E : ℂ) - z) ^ 2 / (2 * (Λ : ℂ) ^ 2))) := by rfl

@[simp] theorem gaussianRegulatorFn_diag (Λ E : ℝ) :
    gaussianRegulatorFn Λ E (E : ℂ) = 1 := by
  simp [gaussianRegulatorFn_def]

/-- For fixed `Λ` and `z`, `E ↦ gaussianRegulatorFn Λ E z` is continuous on `ℝ`. -/
theorem continuous_gaussianRegulatorFn_fst (Λ : ℝ) (z : ℂ) :
    Continuous (fun E : ℝ ↦ gaussianRegulatorFn Λ E z) := by
  simp_rw [gaussianRegulatorFn_def]; fun_prop

/-- Unregularized limit `lim_{Λ → ∞} f_Λ(E, z) = 1` for the Gaussian regulator. -/
theorem tendsto_gaussianRegulatorFn_atTop (E : ℝ) (z : ℂ) :
    Tendsto (fun Λ : ℝ ↦ gaussianRegulatorFn Λ E z) atTop (𝓝 1) := by
  have hnorm : Tendsto (fun Λ : ℝ ↦ ‖-(((E : ℂ) - z) ^ 2 / (2 * (Λ : ℂ) ^ 2))‖) atTop (𝓝 0) := by
    have hden : Tendsto (fun Λ : ℝ ↦ 2 * Λ ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num)
    have hlim := tendsto_const_nhds (x := ‖(E : ℂ) - z‖ ^ 2).div_atTop hden
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    rw [norm_neg, norm_div, norm_pow, norm_mul, Complex.norm_ofNat, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hΛ.le]
  have harg : Tendsto (fun Λ : ℝ ↦ -(((E : ℂ) - z) ^ 2 / (2 * (Λ : ℂ) ^ 2))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hexp := (Complex.continuous_exp.tendsto 0).comp harg
  rw [Complex.exp_zero] at hexp
  exact hexp.congr fun Λ ↦ (gaussianRegulatorFn_def Λ E z).symm

private lemma exp_sub_sq_bound_of_sub_two {M α b : ℝ} (hα₀ : 0 ≤ α) (hα₂ : α < 2) (hb : 0 < b) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ E : ℝ, M * |E| ^ α - b * E ^ 2 ≤ B₀ := by
  rcases le_or_gt M 0 with hM | hM
  · refine ⟨0, le_rfl, fun E ↦ ?_⟩
    have h1 : M * |E| ^ α ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hM (Real.rpow_nonneg (abs_nonneg E) α)
    have h2 : 0 ≤ b * E ^ 2 := mul_nonneg hb.le (sq_nonneg E)
    linarith
  · obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
      ((tendsto_rpow_atTop (by linarith : 0 < 2 - α)).eventually_ge_atTop (M / b))
    let R := max R₁ 1
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₁ 1)
    refine ⟨M * R ^ α, mul_nonneg hM.le (Real.rpow_nonneg hR_pos.le α), fun E ↦ ?_⟩
    rcases le_or_gt R |E| with hbig | hsmall
    · have hpow : M / b ≤ |E| ^ (2 - α) := hR₁ |E| ((le_max_left R₁ 1).trans hbig)
      have hmul : M ≤ b * |E| ^ (2 - α) := by linarith [(div_le_iff₀ hb).mp hpow]
      have hpos : 0 < |E| := lt_of_lt_of_le hR_pos hbig
      have hmul2 : M * |E| ^ α ≤ b * E ^ 2 := by
        calc M * |E| ^ α ≤ (b * |E| ^ (2 - α)) * |E| ^ α :=
              mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hpos.le α)
          _ = b * (|E| ^ (2 - α) * |E| ^ α) := mul_assoc _ _ _
          _ = b * E ^ 2 := by rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_two, sq_abs]
      have hnonneg : 0 ≤ M * R ^ α := mul_nonneg hM.le (Real.rpow_nonneg hR_pos.le α)
      linarith
    · have h1 : M * |E| ^ α ≤ M * R ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg E) hsmall.le hα₀) hM.le
      have h2 : 0 ≤ b * E ^ 2 := mul_nonneg hb.le (sq_nonneg E)
      linarith

/-- The Gaussian regulator satisfies all diagonal regulator axioms for any density of sub-Gaussian
growth `|ρbar(E)| ≤ C exp(M |E|^α)` with `0 ≤ α < 2`. -/
noncomputable def gaussianRegulator {E₀ Λ : ℝ} (hΛ : 0 < Λ) {ρbar : ℝ → ℝ}
    {C M α : ℝ} (hα₀ : 0 ≤ α) (hα₂ : α < 2)
    (hbound : ∀ E ∈ Ioi E₀, |ρbar E| ≤ C * Real.exp (M * |E| ^ α)) :
    DiagonalResolventRegulator E₀ ρbar where
  fn := gaussianRegulatorFn Λ
  differentiable_fn E := by
    change Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-(((E : ℂ) - z) ^ 2 / (2 * (Λ : ℂ) ^ 2))))
    fun_prop
  real_valued E x := by
    rw [gaussianRegulatorFn_def]
    have h : -(((E : ℂ) - (x : ℂ)) ^ 2 / (2 * (Λ : ℂ) ^ 2)) =
        (((-((E - x) ^ 2 / (2 * Λ ^ 2)) : ℝ) : ℂ)) := by push_cast; ring
    rw [h, ← Complex.ofReal_exp, Complex.ofReal_im]
  diag_eq_one E := gaussianRegulatorFn_diag Λ E
  measurable_fn z := (continuous_gaussianRegulatorFn_fst Λ z).aestronglyMeasurable
  bound_compact K hK := by
    obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
    have hb : 0 < 1 / (8 * Λ ^ 2) := by positivity
    obtain ⟨B₀, _, hB₀⟩ := exp_sub_sq_bound_of_sub_two hα₀ hα₂ hb
    let A := max C 0 * Real.exp (R ^ 2 / Λ ^ 2 + B₀)
    refine ⟨fun E : ℝ ↦ A * Real.exp (-(1 / (8 * Λ ^ 2)) * E ^ 2),
      ((integrable_exp_neg_mul_sq hb).const_mul A).integrableOn, fun z hz E hE ↦ ?_⟩
    have hden : 1 ≤ 1 + ‖(E : ℂ) - z‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hdiv : ‖(ρbar E : ℂ) * gaussianRegulatorFn Λ E z‖ / (1 + ‖(E : ℂ) - z‖) ≤
        |ρbar E| * ‖gaussianRegulatorFn Λ E z‖ := by
      refine (div_le_self (norm_nonneg _) hden).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine hdiv.trans ?_
    have hnorm : ‖gaussianRegulatorFn Λ E z‖ =
        Real.exp (-((E - z.re) ^ 2 - z.im ^ 2) / (2 * Λ ^ 2)) := by
      rw [gaussianRegulatorFn_def, Complex.norm_exp]
      have hden_eq : (2 * (Λ : ℂ) ^ 2) = (((2 * Λ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [neg_div, Complex.neg_re, hden_eq, Complex.div_ofReal_re, sq, Complex.mul_re]
      simp [sq]
    have hre_sq : z.re ^ 2 ≤ R ^ 2 := by
      have h1 : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans (hR z hz)
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg z.re]) h1
    have him_sq : z.im ^ 2 ≤ R ^ 2 := by
      have h1 : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans (hR z hz)
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg z.im]) h1
    have hEsq : E ^ 2 ≤ 2 * (E - z.re) ^ 2 + 2 * z.re ^ 2 := by nlinarith [sq_nonneg (E - 2 * z.re)]
    have hexp_bound : -((E - z.re) ^ 2 - z.im ^ 2) / (2 * Λ ^ 2) ≤
        R ^ 2 / Λ ^ 2 - E ^ 2 / (4 * Λ ^ 2) := by
      calc -((E - z.re) ^ 2 - z.im ^ 2) / (2 * Λ ^ 2)
          ≤ (2 * R ^ 2 - E ^ 2 / 2) / (2 * Λ ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = R ^ 2 / Λ ^ 2 - E ^ 2 / (4 * Λ ^ 2) := by ring
    have hrho : |ρbar E| ≤ max C 0 * Real.exp (M * |E| ^ α) :=
      (hbound E hE).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
    calc |ρbar E| * ‖gaussianRegulatorFn Λ E z‖
        ≤ (max C 0 * Real.exp (M * |E| ^ α)) *
            Real.exp (R ^ 2 / Λ ^ 2 - E ^ 2 / (4 * Λ ^ 2)) := by
          rw [hnorm]
          exact mul_le_mul hrho (Real.exp_le_exp.mpr hexp_bound) (Real.exp_pos _).le (by positivity)
      _ = max C 0 * Real.exp (R ^ 2 / Λ ^ 2 + (M * |E| ^ α - 1 / (8 * Λ ^ 2) * E ^ 2)) *
            Real.exp (-(1 / (8 * Λ ^ 2)) * E ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc (max C 0), ← Real.exp_add]; congr 2; ring
      _ ≤ A * Real.exp (-(1 / (8 * Λ ^ 2)) * E ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (le_max_right C 0))
            (Real.exp_pos _).le
          exact Real.exp_le_exp.mpr (add_le_add_right (hB₀ E) _)

/-- QFT density-of-states specialization of `gaussianRegulator` with exponent
`α = (d - 1) / d < 1 < 2` for spatial/spacetime dimension `d ≥ 1`. -/
noncomputable def gaussianRegulator_qft {E₀ Λ : ℝ} (hΛ : 0 < Λ) {d : ℕ} (hd : 1 ≤ d)
    {ρbar : ℝ → ℝ} {C M : ℝ}
    (hbound : ∀ E ∈ Ioi E₀, |ρbar E| ≤ C * Real.exp (M * |E| ^ (((d : ℝ) - 1) / d))) :
    DiagonalResolventRegulator E₀ ρbar := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact gaussianRegulator hΛ (div_nonneg (by linarith) hd_pos.le)
    ((div_lt_iff₀ hd_pos).mpr (by linarith)) hbound

private lemma dist_spectralCut_pos {E₀ : ℝ} {z : ℂ} (hz : z ∉ spectralCut E₀) :
    ∃ δ > 0, ∀ w ∈ closedBall z (2 * δ),
      w ∉ spectralCut E₀ ∧ ∀ E ∈ Ioi E₀, 2 * δ ≤ ‖w - (E : ℂ)‖ := by
  rw [mem_spectralCut_iff, not_and_or, not_le] at hz
  by_cases him : z.im = 0
  · have hre : z.re < E₀ := hz.resolve_left (not_not.mpr him)
    refine ⟨(E₀ - z.re) / 4, by linarith, fun w hw ↦ ?_⟩
    have hdw := abs_le.mp ((Complex.abs_re_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw))
    rw [Complex.sub_re] at hdw
    have hw_le : w.re ≤ (E₀ + z.re) / 2 := by linarith [hdw.2]
    refine ⟨fun hmem ↦ by linarith [(mem_spectralCut_iff E₀ w).mp hmem |>.2], fun E hE ↦ ?_⟩
    have h1 : (E₀ - z.re) / 2 ≤ E - w.re := by linarith [mem_Ioi.mp hE]
    calc 2 * ((E₀ - z.re) / 4) = (E₀ - z.re) / 2 := by ring
      _ ≤ |w.re - E| := h1.trans (by rw [abs_sub_comm, abs_of_nonneg (by linarith)])
      _ = |(w - (E : ℂ)).re| := by simp
      _ ≤ ‖w - (E : ℂ)‖ := Complex.abs_re_le_norm _
  · refine ⟨|z.im| / 4, by positivity, fun w hw ↦ ?_⟩
    have hdw := abs_le.mp ((Complex.abs_im_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw))
    rw [Complex.sub_im] at hdw
    have him_w : |z.im| / 2 ≤ |w.im| := by
      rcases le_total 0 z.im with h | h
      · rw [abs_of_nonneg h] at hdw ⊢; rw [abs_of_nonneg (by linarith)]; linarith [hdw.1]
      · rw [abs_of_nonpos h] at hdw ⊢; rw [abs_of_nonpos (by linarith)]; linarith [hdw.2]
    refine ⟨fun hmem ↦ ?_, fun E _ ↦ ?_⟩
    · have h0 := (mem_spectralCut_iff E₀ w).mp hmem |>.1
      rw [h0, abs_zero] at him_w; linarith [abs_pos.mpr him]
    · calc 2 * (|z.im| / 4) = |z.im| / 2 := by ring
        _ ≤ |w.im| := him_w
        _ = |(w - (E : ℂ)).im| := by simp
        _ ≤ ‖w - (E : ℂ)‖ := Complex.abs_im_le_norm _

private lemma hasDerivAt_setIntegral_Ioi_of_holomorphic {E₀ : ℝ} {F : ℝ → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {r : ℝ} (hr : 0 < r)
    (hball : closedBall z₀ (2 * r) ⊆ U)
    (hholo : ∀ E ∈ Ioi E₀, DifferentiableOn ℂ (F E) U)
    (hmeas : ∀ w ∈ closedBall z₀ (2 * r),
      AEStronglyMeasurable (fun E : ℝ ↦ F E w) (volume.restrict (Ioi E₀)))
    {G : ℝ → ℝ} (hG_int : IntegrableOn G (Ioi E₀))
    (hG_bd : ∀ w ∈ closedBall z₀ (2 * r), ∀ E ∈ Ioi E₀, ‖F E w‖ ≤ G E) :
    HasDerivAt (fun z ↦ ∫ E in Ioi E₀, F E z) (∫ E in Ioi E₀, deriv (F E) z₀) z₀ := by
  have hF_meas : ∀ᶠ w in 𝓝 z₀,
      AEStronglyMeasurable (fun E : ℝ ↦ F E w) (volume.restrict (Ioi E₀)) :=
    Filter.eventually_of_mem (closedBall_mem_nhds z₀ (by positivity : 0 < 2 * r)) hmeas
  have hF_int : Integrable (fun E : ℝ ↦ F E z₀) (volume.restrict (Ioi E₀)) := by
    refine hG_int.mono' (hmeas z₀ (mem_closedBall_self (by positivity))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    exact hG_bd z₀ (mem_closedBall_self (by positivity)) E hE
  have hderiv_bd : ∀ E ∈ Ioi E₀, ∀ w ∈ ball z₀ r, ‖deriv (F E) w‖ ≤ r⁻¹ * G E := by
    intro E hE w hw
    have hcw : closedBall w r ⊆ closedBall z₀ (2 * r) :=
      closedBall_subset_closedBall' (by linarith [mem_ball.mp hw])
    have hcif := ((hholo E hE).mono (hcw.trans hball)).deriv_eq_smul_circleIntegral hr
    have hnorm := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun u : ℂ ↦ (1 / (u - w) ^ 2) • F E u) hr.le (c := w) (R := r)
      (C := r⁻¹ ^ 2 * G E) fun u hu ↦ by
        have hu_mem : u ∈ closedBall z₀ (2 * r) := hcw (sphere_subset_closedBall hu)
        rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, mem_sphere_iff_norm.mp hu,
          one_div, inv_pow]
        exact mul_le_mul_of_nonneg_left (hG_bd u hu_mem E hE) (by positivity)
    rw [hcif, smul_smul, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero), one_smul] at hnorm
    exact hnorm.trans_eq (by field_simp [hr.ne'])
  have hF'_meas : AEStronglyMeasurable (fun E : ℝ ↦ deriv (F E) z₀) (volume.restrict (Ioi E₀)) := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < 2 * r)
    let q : ℕ → ℝ → ℂ := fun n E ↦
      ((n + 1 : ℝ) : ℂ) * (F E (z₀ + (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) - F E z₀)
    have hq_meas : ∀ n : ℕ, N ≤ n → AEStronglyMeasurable (q n) (volume.restrict (Ioi E₀)) := by
      intro n hn
      have hcast : (N : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      have hlt : ((n + 1 : ℝ)⁻¹) < 2 * r := lt_of_le_of_lt
        (inv_anti₀ (by positivity) hcast)
        (by simpa [one_div] using hN)
      have hw : z₀ + (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) ∈ closedBall z₀ (2 * r) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact hlt.le
      exact ((hmeas _ hw).sub (hmeas z₀ (mem_closedBall_self (by positivity)))).const_mul _
    have hinv : Tendsto (fun n : ℕ ↦ (((n + N : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M, fun n hn ↦ ?_⟩
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      have hcast : (M : ℝ) + 1 ≤ ((n + N : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : M + 1 ≤ n + N + 1)
      exact (inv_anti₀ (by positivity) hcast).trans_lt (by simpa [one_div] using hM)
    have hq_lim : ∀ᵐ E ∂(volume.restrict (Ioi E₀)),
        Tendsto (fun n : ℕ ↦ q (n + N) E) atTop (𝓝 (deriv (F E) z₀)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      have hd := ((hholo E hE).differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
      have hseq : Tendsto (fun n : ℕ ↦ z₀ + (((((n + N : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ))
          atTop (𝓝[≠] z₀) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n heq ↦ ?_⟩
        · simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hinv)
        · have hzero : z₀ + (((((n + N : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ) = z₀ :=
            mem_singleton_iff.mp heq
          have h1 : (((n + N : ℕ) : ℝ) + 1)⁻¹ = 0 :=
            Complex.ofReal_eq_zero.mp ((add_eq_left (a := z₀)).mp hzero)
          exact absurd h1 (inv_ne_zero (by positivity))
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).comp hseq
      refine hslope.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul, q]
      rw [add_sub_cancel_left, Complex.ofReal_inv, inv_inv, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, add_assoc]
    exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun n ↦ hq_meas (n + N) (by omega)) hq_lim
  have h_bound : ∀ᵐ E ∂(volume.restrict (Ioi E₀)), ∀ w ∈ ball z₀ r, ‖deriv (F E) w‖ ≤ r⁻¹ * G E :=
    ae_restrict_mem measurableSet_Ioi |>.mono fun E hE ↦ hderiv_bd E hE
  have h_diff : ∀ᵐ E ∂(volume.restrict (Ioi E₀)),
      ∀ w ∈ ball z₀ r, HasDerivAt (F E) (deriv (F E) w) w :=
    ae_restrict_mem measurableSet_Ioi |>.mono fun E hE w hw ↦
      ((hholo E hE).differentiableAt (hU.mem_nhds
        (hball (ball_subset_closedBall (ball_subset_ball (by linarith) hw))))).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hr) hF_meas hF_int
    hF'_meas h_bound (hG_int.const_mul r⁻¹) h_diff).2

/-- Integrability of the regularized resolvent integrand away from the spectral cut `[E₀, ∞)`. -/
theorem regResolvent_integrableOn {E₀ : ℝ} {ρbar : ℝ → ℝ} (reg : DiagonalResolventRegulator E₀ ρbar)
    (hρ_meas : AEStronglyMeasurable ρbar (volume.restrict (Ioi E₀)))
    {z : ℂ} (hz : z ∉ spectralCut E₀) :
    IntegrableOn (fun E : ℝ ↦ (ρbar E : ℂ) * reg.fn E z / (z - (E : ℂ))) (Ioi E₀) := by
  obtain ⟨δ, hδ, hδ_spec⟩ := dist_spectralCut_pos hz
  obtain ⟨g, hg_int, hg_bd⟩ := reg.bound_compact {z} isCompact_singleton
  have hmeas : AEStronglyMeasurable (fun E : ℝ ↦ (ρbar E : ℂ) * reg.fn E z / (z - (E : ℂ)))
      (volume.restrict (Ioi E₀)) := by
    simp_rw [div_eq_mul_inv]
    exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_meas).mul
      (reg.measurable_fn z)).mul
      (continuous_const.sub Complex.continuous_ofReal).measurable.inv.aestronglyMeasurable
  refine (hg_int.const_mul (1 + (2 * δ)⁻¹)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  have hdist : 2 * δ ≤ ‖z - (E : ℂ)‖ := (hδ_spec z (mem_closedBall_self (by positivity))).2 E hE
  have hnum : 1 + ‖(E : ℂ) - z‖ ≤ (1 + (2 * δ)⁻¹) * ‖z - (E : ℂ)‖ := by
    rw [norm_sub_rev]
    have h1 : 1 ≤ (2 * δ)⁻¹ * ‖z - (E : ℂ)‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
    linarith
  calc ‖(ρbar E : ℂ) * reg.fn E z / (z - (E : ℂ))‖
      = ‖(ρbar E : ℂ) * reg.fn E z‖ / ‖z - (E : ℂ)‖ := norm_div _ _
    _ ≤ (1 + (2 * δ)⁻¹) * (‖(ρbar E : ℂ) * reg.fn E z‖ / (1 + ‖(E : ℂ) - z‖)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith [hdist]) (by positivity)]
        exact (mul_le_mul_of_nonneg_left hnum (norm_nonneg _)).trans_eq (by ring)
    _ ≤ (1 + (2 * δ)⁻¹) * g E := mul_le_mul_of_nonneg_left (hg_bd z rfl E hE) (by positivity)

/-- The regularized smooth resolvent `regResolvent reg` is holomorphic on `ℂ \ [E₀, ∞)`. -/
theorem differentiableOn_regResolvent {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg : DiagonalResolventRegulator E₀ ρbar)
    (hρ_meas : AEStronglyMeasurable ρbar (volume.restrict (Ioi E₀))) :
    DifferentiableOn ℂ (regResolvent reg) (spectralCut E₀)ᶜ := by
  intro z₀ hz₀
  obtain ⟨δ, hδ, hδ_spec⟩ := dist_spectralCut_pos hz₀
  obtain ⟨g, hg_int, hg_bd⟩ :=
    reg.bound_compact (closedBall z₀ (2 * δ)) (isCompact_closedBall z₀ (2 * δ))
  have hd := hasDerivAt_setIntegral_Ioi_of_holomorphic (isClosed_spectralCut E₀).isOpen_compl hz₀
    hδ (fun w hw ↦ (hδ_spec w hw).1)
    (fun E hE ↦ DifferentiableOn.div
      (DifferentiableOn.const_mul (reg.differentiable_fn E).differentiableOn _)
      (differentiableOn_id.sub_const _) fun w hw hsub ↦ hw ⟨E, hE.le, (sub_eq_zero.mp hsub).symm⟩)
    (fun w _ ↦ by
      simp_rw [div_eq_mul_inv]
      exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_meas).mul
        (reg.measurable_fn w)).mul
        (continuous_const.sub Complex.continuous_ofReal).measurable.inv.aestronglyMeasurable)
    (hg_int.const_mul (1 + (2 * δ)⁻¹))
    (fun w hw E hE ↦ by
      have hdist : 2 * δ ≤ ‖w - (E : ℂ)‖ := (hδ_spec w hw).2 E hE
      have hnum : 1 + ‖(E : ℂ) - w‖ ≤ (1 + (2 * δ)⁻¹) * ‖w - (E : ℂ)‖ := by
        rw [norm_sub_rev]
        have h1 : 1 ≤ (2 * δ)⁻¹ * ‖w - (E : ℂ)‖ := by
          rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
        linarith
      calc ‖(ρbar E : ℂ) * reg.fn E w / (w - (E : ℂ))‖
          = ‖(ρbar E : ℂ) * reg.fn E w‖ / ‖w - (E : ℂ)‖ := norm_div _ _
        _ ≤ (1 + (2 * δ)⁻¹) * (‖(ρbar E : ℂ) * reg.fn E w‖ / (1 + ‖(E : ℂ) - w‖)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith [hdist]) (by positivity)]
            exact (mul_le_mul_of_nonneg_left hnum (norm_nonneg _)).trans_eq (by ring)
        _ ≤ (1 + (2 * δ)⁻¹) * g E := mul_le_mul_of_nonneg_left (hg_bd w hw E hE) (by positivity))
  exact hd.differentiableAt.differentiableWithinAt

/-- Laplace transform identity (eq. 3.7): for `Re z < E₀`,
`R_{f}(z) = - ∫_0^∞ dβ e^{β z} Z_{f}(β, z)`. -/
theorem regResolvent_eq_neg_laplace {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg : DiagonalResolventRegulator E₀ ρbar)
    (hρ_meas : AEStronglyMeasurable ρbar (volume.restrict (Ioi E₀)))
    {z : ℂ} (hz : z.re < E₀) :
    regResolvent reg z =
      -∫ β in Ioi (0 : ℝ), Complex.exp ((β : ℂ) * z) * regPartition reg β z := by
  obtain ⟨g, hg_int, hg_bd⟩ := reg.bound_compact {z} isCompact_singleton
  let μ : Measure ℝ := volume.restrict (Ioi E₀)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℂ := fun p ↦
    ((ρbar p.1 : ℂ) * reg.fn p.1 z) * Complex.exp ((p.2 : ℂ) * (z - (p.1 : ℂ)))
  have hC : ∀ E ∈ Ioi E₀,
      (1 + ‖(E : ℂ) - z‖) / (E - z.re) ≤ 1 + (E₀ - z.re)⁻¹ * (1 + |z.im|) := by
    intro E hE
    have hEre : E₀ - z.re < E - z.re := by linarith [mem_Ioi.mp hE]
    have hnorm : ‖(E : ℂ) - z‖ ≤ (E - z.re) + |z.im| := by
      have : (E : ℂ) - z = ((E - z.re : ℝ) : ℂ) - (z.im : ℂ) * Complex.I :=
        Complex.ext (by simp) (by simp)
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    rw [div_le_iff₀ (by linarith)]
    have hinv : 1 ≤ (E₀ - z.re)⁻¹ * (E - z.re) := by
      rw [← div_eq_inv_mul, one_le_div (by linarith)]; linarith
    nlinarith [abs_nonneg z.im]
  have hG_meas : AEStronglyMeasurable G (μ.prod ν) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (ρbar p.1 : ℂ) * reg.fn p.1 z) (μ.prod ν) :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_meas).mul
        (reg.measurable_fn z)).comp_fst
    exact h1.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp ((p.2 : ℂ) * (z - (p.1 : ℂ)))).aestronglyMeasurable
  have hG_int : Integrable G (μ.prod ν) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      have hre : (z - (E : ℂ)).re < 0 := by simpa using by linarith [mem_Ioi.mp hE]
      exact IntegrableOn.congr_fun
        ((integrableOn_exp_mul_complex_Ioi hre 0).const_mul ((ρbar E : ℂ) * reg.fn E z))
        (fun β _ ↦ by dsimp only [G]; congr 2; ring) measurableSet_Ioi
    · have hm : AEStronglyMeasurable (fun E : ℝ ↦ ∫ β in Ioi (0 : ℝ), ‖G (E, β)‖) μ :=
        hG_meas.norm.integral_prod_right'
      refine (hg_int.const_mul (1 + (E₀ - z.re)⁻¹ * (1 + |z.im|))).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      have hre : z.re - E < 0 := by linarith [mem_Ioi.mp hE]
      have hnorm_eq : (∫ β in Ioi (0 : ℝ), ‖G (E, β)‖) =
          ‖(ρbar E : ℂ) * reg.fn E z‖ / (E - z.re) := by
        have heq : ∀ β : ℝ,
            ‖G (E, β)‖ = ‖(ρbar E : ℂ) * reg.fn E z‖ * Real.exp ((z.re - E) * β) := by
          intro β; rw [norm_mul, Complex.norm_exp]
          have : ((β : ℂ) * (z - (E : ℂ))).re = (z.re - E) * β := by simp; ring
          rw [this]
        simp_rw [heq, integral_const_mul, integral_exp_mul_Ioi hre 0, mul_zero, Real.exp_zero]
        have hne1 : E - z.re ≠ 0 := by linarith
        have hne2 : z.re - E ≠ 0 := hre.ne
        field_simp [hne1, hne2]; ring
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq]
      have hg0 : 0 ≤ g E := (div_nonneg (norm_nonneg _) (by positivity)).trans (hg_bd z rfl E hE)
      calc ‖(ρbar E : ℂ) * reg.fn E z‖ / (E - z.re)
          = (‖(ρbar E : ℂ) * reg.fn E z‖ / (1 + ‖(E : ℂ) - z‖)) *
              ((1 + ‖(E : ℂ) - z‖) / (E - z.re)) := by rw [div_mul_div_cancel₀ (by positivity)]
        _ ≤ g E * (1 + (E₀ - z.re)⁻¹ * (1 + |z.im|)) := mul_le_mul (hg_bd z rfl E hE) (hC E hE)
            (div_nonneg (by positivity) (by linarith [mem_Ioi.mp hE])) hg0
        _ = (1 + (E₀ - z.re)⁻¹ * (1 + |z.im|)) * g E := mul_comm _ _
  have hswap := integral_integral_swap (f := fun E β ↦ G (E, β)) hG_int
  have hlhs : (∫ E in Ioi E₀, ∫ β in Ioi (0 : ℝ), G (E, β)) = -regResolvent reg z := by
    rw [regResolvent_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
    have hre : (z - (E : ℂ)).re < 0 := by simpa using by linarith [mem_Ioi.mp hE]
    dsimp only [G]
    rw [integral_const_mul, show (fun β : ℝ ↦ Complex.exp ((β : ℂ) * (z - (E : ℂ)))) =
        fun β : ℝ ↦ Complex.exp ((z - (E : ℂ)) * (β : ℂ)) from
          funext fun β ↦ by congr 1; ring,
      integral_exp_mul_complex_Ioi hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have hrhs : (∫ β in Ioi (0 : ℝ), ∫ E in Ioi E₀, G (E, β)) =
      ∫ β in Ioi (0 : ℝ), Complex.exp ((β : ℂ) * z) * regPartition reg β z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun β _ ↦ ?_
    rw [regPartition_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ ?_
    have hexp : Complex.exp ((β : ℂ) * (z - (E : ℂ))) =
        Complex.exp ((β : ℂ) * z) * Complex.exp (-((β : ℂ) * (E : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    dsimp only [G]
    rw [hexp]
    ring
  rw [hlhs, hrhs] at hswap
  exact neg_eq_iff_eq_neg.mp hswap

private lemma dslope_real_ofReal {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_real : ∀ x : ℝ, (f (x : ℂ)).im = 0) (E x : ℝ) :
    (dslope f (E : ℂ) (x : ℂ)).im = 0 := by
  rcases eq_or_ne x E with rfl | hne
  · rw [dslope_same]
    have hd : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) ((deriv f (x : ℂ)).im) x := by
      have hc := (hf_diff (x : ℂ)).hasDerivAt.comp_ofReal
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hc
    have hzero : (fun t : ℝ ↦ (f (t : ℂ)).im) = fun _ ↦ 0 := funext hf_real
    rw [hzero] at hd
    exact hd.unique (hasDerivAt_const x 0)
  · rw [dslope_of_ne _ (Complex.ofReal_injective.ne hne), slope_def_field]
    have h1 : f (x : ℂ) - f (E : ℂ) = (((f (x : ℂ)).re - (f (E : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hf_real x, hf_real E])
    rw [h1, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]

private lemma integrableOn_dslope_Ioc_bound {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    (z₀ : ℂ) (B R : ℝ) (hR : 0 < R) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioc E₀ B) ∧
      ∀ w ∈ closedBall z₀ R, ∀ E ∈ Ioc E₀ B,
        ‖(ρbar E : ℂ) * dslope (reg.fn E) (E : ℂ) w‖ ≤ G E := by
  let Rc : ℝ := R + max |E₀| |B| + ‖z₀‖ + 1
  have hRc : 0 < Rc := by positivity
  obtain ⟨g, hg_int, hg_bd⟩ := reg.bound_compact (closedBall z₀ Rc) (isCompact_closedBall z₀ Rc)
  let C₁ : ℝ := 1 + Rc + max |E₀| |B| + ‖z₀‖
  refine ⟨fun E : ℝ ↦ Rc * (C₁ * g E + ‖ρbar E‖), ?_, fun w hw E hE ↦ ?_⟩
  · have hrho_ioc : IntegrableOn (fun E : ℝ ↦ ‖ρbar E‖) (Ioc E₀ B) :=
      IntegrableOn.mono_set
        ((hρ_loc.integrableOn_compact_subset
          (Icc_subset_Ici_self : Icc E₀ B ⊆ Ici E₀) isCompact_Icc).norm)
        Ioc_subset_Icc_self
    exact (((hg_int.mono_set Ioc_subset_Ioi_self).const_mul C₁).add hrho_ioc).const_mul Rc
  · have hmax0 : 0 ≤ max |E₀| |B| := le_trans (abs_nonneg E₀) (le_max_left _ _)
    have hE_abs : |E| ≤ max |E₀| |B| := by
      rcases le_total 0 E with h0 | h0
      · rw [abs_of_nonneg h0]; exact (hE.2.trans (le_abs_self B)).trans (le_max_right _ _)
      · rw [abs_of_nonpos h0]
        exact ((by linarith [hE.1] : -E ≤ -E₀).trans (neg_le_abs E₀)).trans (le_max_left _ _)
    let F : ℂ → ℂ := fun z ↦ (ρbar E : ℂ) * dslope (reg.fn E) (E : ℂ) z
    have hF_diff : Differentiable ℂ F :=
      (differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
        (reg.differentiable_fn E).differentiableOn)).const_mul (ρbar E : ℂ)
    have hw_ball : w ∈ ball z₀ Rc := by
      rw [mem_ball]
      have hRc_lt : R < Rc := by
        dsimp only [Rc]; linarith [hmax0, norm_nonneg z₀]
      exact (mem_closedBall.mp hw).trans_lt hRc_lt
    have hcif := (hF_diff.diffContOnCl :
      DiffContOnCl ℂ F (ball z₀ Rc)).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw_ball
    have hbound : ∀ u ∈ sphere z₀ Rc, ‖(u - w)⁻¹ • F u‖ ≤ C₁ * g E + ‖ρbar E‖ := by
      intro u hu
      have hu_norm : ‖u - z₀‖ = Rc := mem_sphere_iff_norm.mp hu
      have hu_cb : u ∈ closedBall z₀ Rc := sphere_subset_closedBall hu
      have hEz : ‖(E : ℂ) - z₀‖ ≤ max |E₀| |B| + ‖z₀‖ := by
        refine (norm_sub_le (E : ℂ) z₀).trans ?_; rw [Complex.norm_real, Real.norm_eq_abs]; gcongr
      have huw : 1 ≤ ‖u - w‖ := by
        have htri : ‖u - z₀‖ ≤ ‖u - w‖ + ‖w - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (u - w) (w - z₀)
        have hw_le : ‖w - z₀‖ ≤ R := mem_closedBall_iff_norm.mp hw
        dsimp only [Rc] at hu_norm; linarith [hmax0, norm_nonneg z₀]
      have huE_norm : 1 ≤ ‖u - (E : ℂ)‖ := by
        have htri : ‖u - z₀‖ ≤ ‖u - (E : ℂ)‖ + ‖(E : ℂ) - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (u - (E : ℂ)) ((E : ℂ) - z₀)
        dsimp only [Rc] at hu_norm; linarith [hR]
      have huE_ne : u ≠ (E : ℂ) := fun h ↦ by rw [h, sub_self, norm_zero] at huE_norm; linarith
      have hEu : 1 + ‖(E : ℂ) - u‖ ≤ C₁ := by
        have htri : ‖(E : ℂ) - u‖ ≤ ‖(E : ℂ) - z₀‖ + ‖z₀ - u‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le ((E : ℂ) - z₀) (z₀ - u)
        have h2 : ‖z₀ - u‖ = Rc := by rw [norm_sub_rev]; exact hu_norm
        dsimp only [C₁]; linarith
      have hFu : ‖F u‖ ≤ C₁ * g E + ‖ρbar E‖ := by
        dsimp only [F]
        rw [dslope_of_ne _ huE_ne, slope_def_field, reg.diag_eq_one E, mul_div_assoc', norm_div,
          mul_sub, mul_one]
        have hnum : ‖(ρbar E : ℂ) * reg.fn E u - (ρbar E : ℂ)‖ ≤
            ‖(ρbar E : ℂ) * reg.fn E u‖ + ‖ρbar E‖ := by
          simpa [Complex.norm_real] using norm_sub_le ((ρbar E : ℂ) * reg.fn E u) (ρbar E : ℂ)
        have hg_u : ‖(ρbar E : ℂ) * reg.fn E u‖ ≤ C₁ * g E := by
          calc ‖(ρbar E : ℂ) * reg.fn E u‖
              = (1 + ‖(E : ℂ) - u‖) * (‖(ρbar E : ℂ) * reg.fn E u‖ / (1 + ‖(E : ℂ) - u‖)) := by
                field_simp [show 0 < 1 + ‖(E : ℂ) - u‖ by positivity]
            _ ≤ C₁ * g E := mul_le_mul hEu (hg_bd u hu_cb E hE.1) (by positivity)
                (by dsimp only [C₁]; positivity)
        calc ‖(ρbar E : ℂ) * reg.fn E u - (ρbar E : ℂ)‖ / ‖u - (E : ℂ)‖
            ≤ (‖(ρbar E : ℂ) * reg.fn E u‖ + ‖ρbar E‖) / 1 :=
              div_le_div₀ (by positivity) hnum one_pos huE_norm
          _ ≤ C₁ * g E + ‖ρbar E‖ := by rw [div_one]; gcongr
      rw [norm_smul, norm_inv]
      calc ‖u - w‖⁻¹ * ‖F u‖ ≤ 1⁻¹ * (C₁ * g E + ‖ρbar E‖) :=
            mul_le_mul (inv_anti₀ one_pos huw) hFu (norm_nonneg _) (by positivity)
        _ = C₁ * g E + ‖ρbar E‖ := by rw [inv_one, one_mul]
    change ‖F w‖ ≤ _
    rw [← hcif]
    exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hRc.le hbound

private lemma aestronglyMeasurable_dslope {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg : DiagonalResolventRegulator E₀ ρbar)
    (hρ_meas : AEStronglyMeasurable ρbar (volume.restrict (Ioi E₀))) (w : ℂ) :
    AEStronglyMeasurable (fun E : ℝ ↦ (ρbar E : ℂ) * dslope (reg.fn E) (E : ℂ) w)
      (volume.restrict (Ioi E₀)) := by
  have hbase : AEStronglyMeasurable
      (fun E : ℝ ↦ (ρbar E : ℂ) * ((reg.fn E w - 1) / (w - (E : ℂ))))
      (volume.restrict (Ioi E₀)) := by
    simp_rw [div_eq_mul_inv]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_meas).mul
      (((reg.measurable_fn w).sub aestronglyMeasurable_const).mul
        (continuous_const.sub Complex.continuous_ofReal).measurable.inv.aestronglyMeasurable)
  refine hbase.congr ?_
  have hnull : (volume.restrict (Ioi E₀)) {w.re} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le
  filter_upwards [compl_mem_ae_iff.mpr hnull] with E hE
  have hne : (E : ℂ) ≠ w :=
    fun heq ↦ hE (by simpa [mem_singleton_iff] using congrArg Complex.re heq)
  rw [dslope_of_ne _ hne.symm, slope_def_field, reg.diag_eq_one E]

private lemma regulatorDiff_local_majorant {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    (z₀ : ℂ) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioi E₀) ∧
      ∀ w ∈ closedBall z₀ 1, ∀ E ∈ Ioi E₀,
        ‖(ρbar E : ℂ) * (dslope (reg₁.fn E) (E : ℂ) w - dslope (reg₂.fn E) (E : ℂ) w)‖ ≤ G E := by
  let B : ℝ := max E₀ (z₀.re + 2)
  obtain ⟨G₁, hG₁_int, hG₁⟩ := integrableOn_dslope_Ioc_bound reg₁ hρ_loc z₀ B 1 one_pos
  obtain ⟨G₂, hG₂_int, hG₂⟩ := integrableOn_dslope_Ioc_bound reg₂ hρ_loc z₀ B 1 one_pos
  obtain ⟨g₁, hg₁_int, hg₁_bd⟩ := reg₁.bound_compact (closedBall z₀ 1) (isCompact_closedBall z₀ 1)
  obtain ⟨g₂, hg₂_int, hg₂_bd⟩ := reg₂.bound_compact (closedBall z₀ 1) (isCompact_closedBall z₀ 1)
  refine ⟨fun E : ℝ ↦ 2 * (g₁ E + g₂ E) + (Ioc E₀ B).indicator (fun t ↦ G₁ t + G₂ t) E,
    ((hg₁_int.add hg₂_int).const_mul 2).add
      ((hG₁_int.add hG₂_int).integrable_indicator measurableSet_Ioc).integrableOn,
    fun w hw E hE ↦ ?_⟩
  rcases le_or_gt E B with hEB | hEB
  · have hE_ioc : E ∈ Ioc E₀ B := ⟨hE, hEB⟩
    dsimp only
    rw [indicator_of_mem hE_ioc, mul_sub]
    have hg1 : 0 ≤ g₁ E := (div_nonneg (norm_nonneg _) (by positivity)).trans (hg₁_bd w hw E hE)
    have hg2 : 0 ≤ g₂ E := (div_nonneg (norm_nonneg _) (by positivity)).trans (hg₂_bd w hw E hE)
    calc ‖(ρbar E : ℂ) * dslope (reg₁.fn E) (E : ℂ) w - (ρbar E : ℂ) * dslope (reg₂.fn E) (E : ℂ) w‖
        ≤ ‖(ρbar E : ℂ) * dslope (reg₁.fn E) (E : ℂ) w‖ +
            ‖(ρbar E : ℂ) * dslope (reg₂.fn E) (E : ℂ) w‖ := norm_sub_le _ _
      _ ≤ G₁ E + G₂ E := add_le_add (hG₁ w hw E hE_ioc) (hG₂ w hw E hE_ioc)
      _ ≤ 2 * (g₁ E + g₂ E) + (G₁ E + G₂ E) := by linarith
  · have hE_far : 2 ≤ ‖(E : ℂ) - z₀‖ := by
      have h1 : 2 < E - z₀.re := by linarith [le_max_right E₀ (z₀.re + 2), hEB]
      exact (h1.le.trans (le_abs_self _)).trans
        (by simpa using Complex.abs_re_le_norm ((E : ℂ) - z₀))
    have hwE : 1 ≤ ‖w - (E : ℂ)‖ := by
      have htri : ‖(E : ℂ) - z₀‖ ≤ ‖(E : ℂ) - w‖ + ‖w - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le ((E : ℂ) - w) (w - z₀)
      rw [norm_sub_rev (E : ℂ) w] at htri
      linarith [mem_closedBall_iff_norm.mp hw]
    have hwE_ne : w ≠ (E : ℂ) := fun h ↦ by rw [h, sub_self, norm_zero] at hwE; linarith
    have h1 : 1 + ‖(E : ℂ) - w‖ ≤ 2 * ‖w - (E : ℂ)‖ := by rw [norm_sub_rev]; linarith
    have hdiff : (ρbar E : ℂ) * (dslope (reg₁.fn E) (E : ℂ) w - dslope (reg₂.fn E) (E : ℂ) w) =
        ((ρbar E : ℂ) * reg₁.fn E w - (ρbar E : ℂ) * reg₂.fn E w) / (w - (E : ℂ)) := by
      rw [dslope_of_ne _ hwE_ne, dslope_of_ne _ hwE_ne, slope_def_field, slope_def_field,
        reg₁.diag_eq_one E, reg₂.diag_eq_one E]
      ring
    dsimp only
    rw [indicator_of_notMem (fun h ↦ by linarith [h.2]), add_zero, hdiff, norm_div]
    calc ‖(ρbar E : ℂ) * reg₁.fn E w - (ρbar E : ℂ) * reg₂.fn E w‖ / ‖w - (E : ℂ)‖
        ≤ ‖(ρbar E : ℂ) * reg₁.fn E w‖ / ‖w - (E : ℂ)‖ +
            ‖(ρbar E : ℂ) * reg₂.fn E w‖ / ‖w - (E : ℂ)‖ := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
      _ ≤ 2 * (‖(ρbar E : ℂ) * reg₁.fn E w‖ / (1 + ‖(E : ℂ) - w‖)) +
            2 * (‖(ρbar E : ℂ) * reg₂.fn E w‖ / (1 + ‖(E : ℂ) - w‖)) := by
          gcongr <;>
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith [hwE]) (by positivity)] <;>
            exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
      _ ≤ 2 * (g₁ E + g₂ E) := by
          have := hg₁_bd w hw E hE; have := hg₂_bd w hw E hE; linarith

/-- Integrability of the `regulatorDiff` integrand at every complex energy `z : ℂ`. -/
theorem regulatorDiff_integrableOn {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    (z : ℂ) :
    IntegrableOn (fun E : ℝ ↦
      (ρbar E : ℂ) * (dslope (reg₁.fn E) (E : ℂ) z - dslope (reg₂.fn E) (E : ℂ) z)) (Ioi E₀) := by
  have hρ_meas :=
    hρ_loc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  obtain ⟨G, hG_int, hG_bd⟩ := regulatorDiff_local_majorant reg₁ reg₂ hρ_loc z
  refine hG_int.mono' (((aestronglyMeasurable_dslope reg₁ hρ_meas z).sub
    (aestronglyMeasurable_dslope reg₂ hρ_meas z)).congr
    (.of_forall fun E ↦ (mul_sub _ _ _).symm)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  exact hG_bd z (mem_closedBall_self zero_le_one) E hE

/-- The regulator difference `regulatorDiff reg₁ reg₂` is an entire holomorphic function on `ℂ`
(eqs. 3.11--3.12). -/
theorem differentiable_regulatorDiff {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀)) :
    Differentiable ℂ (regulatorDiff reg₁ reg₂) := by
  intro z₀
  have hρ_meas :=
    hρ_loc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  obtain ⟨G, hG_int, hG_bd⟩ := regulatorDiff_local_majorant reg₁ reg₂ hρ_loc z₀
  exact (hasDerivAt_setIntegral_Ioi_of_holomorphic isOpen_univ (mem_univ z₀)
    (by norm_num : (0 : ℝ) < 1 / 2) (subset_univ _)
    (fun E _ ↦ ((Complex.differentiableOn_dslope univ_mem).mpr
      (reg₁.differentiable_fn E).differentiableOn |>.sub
      ((Complex.differentiableOn_dslope univ_mem).mpr
      (reg₂.differentiable_fn E).differentiableOn)).const_mul (ρbar E : ℂ))
    (fun w _ ↦ ((aestronglyMeasurable_dslope reg₁ hρ_meas w).sub
      (aestronglyMeasurable_dslope reg₂ hρ_meas w)).congr
      (.of_forall fun E ↦ (mul_sub _ _ _).symm))
    hG_int (fun w hw E hE ↦ hG_bd w (by simpa [mul_comm] using hw) E hE)).differentiableAt

/-- On the real axis, `regulatorDiff reg₁ reg₂` is real-valued. -/
theorem im_regulatorDiff_ofReal {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    (x : ℝ) :
    (regulatorDiff reg₁ reg₂ (x : ℂ)).im = 0 := by
  have hint := regulatorDiff_integrableOn reg₁ reg₂ hρ_loc (x : ℂ)
  rw [regulatorDiff_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E _
  simp [Complex.imCLM_apply, dslope_real_ofReal (reg₁.differentiable_fn E) (reg₁.real_valued E) E x,
    dslope_real_ofReal (reg₂.differentiable_fn E) (reg₂.real_valued E) E x]

/-- Outside the spectral cut `[E₀, ∞)`, `R_{f}(z) - R_{f̃}(z) = regulatorDiff reg₁ reg₂ z`. -/
theorem regResolvent_sub_eq_regulatorDiff {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    {z : ℂ} (hz : z ∉ spectralCut E₀) :
    regResolvent reg₁ z - regResolvent reg₂ z = regulatorDiff reg₁ reg₂ z := by
  have hρ_meas :=
    hρ_loc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  rw [regResolvent_def, regResolvent_def, regulatorDiff_def,
    ← integral_sub (regResolvent_integrableOn reg₁ hρ_meas hz)
      (regResolvent_integrableOn reg₂ hρ_meas hz)]
  refine setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
  have hne : z ≠ (E : ℂ) := fun h ↦ hz ⟨E, hE.le, h.symm⟩
  rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field,
    reg₁.diag_eq_one E, reg₂.diag_eq_one E]
  ring

/-- Sheet-independence of analytic continuation (eq. 3.12): any holomorphic extensions `R₁, R₂` of
`regResolvent reg₁, regResolvent reg₂` across a connected domain `U` (agreeing on an open patch
`V ⊆ U \ [E₀, ∞)`) differ everywhere on `U` by the same entire function
`regulatorDiff reg₁ reg₂`. -/
theorem analyticContinuation_regulatorDiff_sheet {E₀ : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    {U V : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hV_open : IsOpen V)
    (hV_ne : V.Nonempty) (hVU : V ⊆ U) (hV_cut : V ⊆ (spectralCut E₀)ᶜ)
    {R₁ R₂ : ℂ → ℂ} (hR₁_diff : DifferentiableOn ℂ R₁ U) (hR₂_diff : DifferentiableOn ℂ R₂ U)
    (hR₁_eq : EqOn R₁ (regResolvent reg₁) V) (hR₂_eq : EqOn R₂ (regResolvent reg₂) V) :
    ∀ z ∈ U, R₁ z = R₂ z + regulatorDiff reg₁ reg₂ z := by
  obtain ⟨z₀, hz₀⟩ := hV_ne
  have hana_sub := (analyticOnNhd_iff_differentiableOn hU_open).mpr (hR₁_diff.sub hR₂_diff)
  have hana_reg := (analyticOnNhd_iff_differentiableOn hU_open).mpr
    (differentiable_regulatorDiff reg₁ reg₂ hρ_loc).differentiableOn
  have hev : (fun z ↦ R₁ z - R₂ z) =ᶠ[𝓝 z₀] regulatorDiff reg₁ reg₂ := by
    filter_upwards [hV_open.mem_nhds hz₀] with z hz
    rw [hR₁_eq hz, hR₂_eq hz, regResolvent_sub_eq_regulatorDiff reg₁ reg₂ hρ_loc (hV_cut hz)]
  intro z hz
  exact eq_add_of_sub_eq'
    (hana_sub.eqOn_of_preconnected_of_eventuallyEq hana_reg hU_conn (hVU hz₀) hev hz)

private lemma regFn_conj {E₀ : ℝ} {ρbar : ℝ → ℝ} (reg : DiagonalResolventRegulator E₀ ρbar)
    (t : ℝ) (z : ℂ) :
    reg.fn t (starRingEnd ℂ z) = starRingEnd ℂ (reg.fn t z) := by
  let fstar : ℂ → ℂ := fun w ↦ starRingEnd ℂ (reg.fn t (starRingEnd ℂ w))
  have hfstar_diff : Differentiable ℂ fstar := by
    intro w
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp
      ((reg.differentiable_fn t (starRingEnd ℂ w)).hasDerivAt)).comp_tendsto
      (by simpa using Complex.continuous_conj.tendsto 0 :
        Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝 0) (𝓝 0))
    refine (hasDerivAt_iff_isLittleO_nhds_zero
      (f' := starRingEnd ℂ (deriv (reg.fn t) (starRingEnd ℂ w))).mpr ?_).differentiableAt
    rw [Asymptotics.isLittleO_iff] at ho ⊢
    intro c hc
    filter_upwards [ho hc] with v hv
    have hlhs : fstar (w + v) - fstar w -
        v * starRingEnd ℂ (deriv (reg.fn t) (starRingEnd ℂ w)) =
        starRingEnd ℂ (reg.fn t (starRingEnd ℂ w + starRingEnd ℂ v) -
          reg.fn t (starRingEnd ℂ w) -
          starRingEnd ℂ v * deriv (reg.fn t) (starRingEnd ℂ w)) := by
      dsimp only [fstar]; simp only [map_sub, map_add, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
    simp_rw [smul_eq_mul]
    rw [hlhs, Complex.norm_conj]
    simpa [Function.comp_apply, smul_eq_mul, Complex.norm_conj] using hv
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), fstar w = reg.fn t w := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨(((N + 1 : ℝ)⁻¹ : ℝ) : ℂ), ?_, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simpa [one_div] using hN
    · dsimp only [fstar]; rw [Complex.conj_ofReal]
      have him : (reg.fn t ((((N + 1 : ℝ)⁻¹ : ℝ) : ℂ))).im = 0 := reg.real_valued t _
      exact Complex.ext (by simp) (by rw [Complex.conj_im, him, neg_zero])
    · rw [mem_compl_singleton_iff, Complex.ofReal_ne_zero]; positivity
  have heq :=
    ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      hfstar_diff.differentiableOn).eq_of_frequently_eq
    ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      (reg.differentiable_fn t).differentiableOn)
    hfreq
  simpa [fstar] using congrArg (starRingEnd ℂ) (congrFun heq z)

/-- Conjugate symmetry of `regResolvent`. -/
theorem regResolvent_conj {E₀ : ℝ} {ρbar : ℝ → ℝ} (reg : DiagonalResolventRegulator E₀ ρbar)
    {z : ℂ} :
    regResolvent reg (starRingEnd ℂ z) = starRingEnd ℂ (regResolvent reg z) := by
  rw [regResolvent_def, regResolvent_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ ?_
  rw [regFn_conj reg E z]; simp [map_div₀, map_sub, map_mul]

private lemma integral_sokhotskiDeltaKernel_univ {η : ℝ} (hη : 0 < η) :
    ∫ u : ℝ, Real.sokhotskiDeltaKernel η u = Real.pi := by
  have hint := Real.integrable_sokhotskiDeltaKernel hη.ne'
  have hsum :=
    intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn hint.integrableOn
  have hiic : (∫ u in Iic (0 : ℝ), Real.sokhotskiDeltaKernel η u) =
      ∫ u in Ioi (0 : ℝ), Real.sokhotskiDeltaKernel η u := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (Real.sokhotskiDeltaKernel η)
    simp only [neg_zero] at hneg
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      Real.sokhotskiDeltaKernel_neg_right η u
  rw [hiic, Real.integral_Ioi_sokhotskiDeltaKernel hη] at hsum; linarith

private lemma tendsto_sokhotski_local_err {E₀ E : ℝ} (hE : E₀ < E) {ψ : ℝ → ℝ}
    (hψ_int : IntegrableOn ψ (Ioc E₀ (E + 1))) (hψ_cont : ContinuousAt ψ E) (hψ_zero : ψ E = 0) :
    Tendsto (fun η : ℝ ↦ ∫ t in Ioc E₀ (E + 1), ψ t * Real.sokhotskiDeltaKernel η (t - E))
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ :=
    Metric.tendsto_nhds_nhds.mp (by simpa [hψ_zero] using hψ_cont.tendsto)
      (ε / (2 * Real.pi + 1)) (div_pos hε (by positivity))
  let δ : ℝ := min (δ₀ / 2) (min ((E - E₀) / 2) (1 / 2))
  have hδ_pos : 0 < δ := by positivity
  let Mψ : ℝ := ∫ t in Ioc E₀ (E + 1), |ψ t|
  have hMψ_nonneg : 0 ≤ Mψ := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  refine ⟨δ ^ 2 * ε / (2 * (Mψ + 1)), by positivity, fun η hη hη_lt ↦ ?_⟩
  have hη0 : 0 < η := mem_Ioi.mp hη
  rw [dist_zero_right, Real.norm_eq_abs] at hη_lt ⊢
  rw [abs_of_pos hη0] at hη_lt
  let S₁ : Set ℝ := Ioo (E - δ) (E + δ)
  let S₂ : Set ℝ := Ioc E₀ (E + 1) \ S₁
  have hS₁_sub : S₁ ⊆ Ioc E₀ (E + 1) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_right (δ₀ / 2) (min ((E - E₀) / 2) (1 / 2)),
        min_le_left ((E - E₀) / 2) (1 / 2)],
     by linarith [ht.2, min_le_right (δ₀ / 2) (min ((E - E₀) / 2) (1 / 2)),
        min_le_right ((E - E₀) / 2) (1 / 2)]⟩
  have hprod_int : IntegrableOn (fun t ↦ ψ t * Real.sokhotskiDeltaKernel η (t - E))
      (Ioc E₀ (E + 1)) := by
    refine (hψ_int.norm.const_mul η⁻¹).mono'
      (hψ_int.1.mul ((Real.continuous_sokhotskiDeltaKernel hη0.ne').comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    have hle : Real.sokhotskiDeltaKernel η (t - E) ≤ η⁻¹ := by
      rw [Real.sokhotskiDeltaKernel_def]
      exact (div_le_div_of_nonneg_left hη0.le (sq_pos_of_pos hη0)
        (le_add_of_nonneg_left (sq_nonneg _))).trans_eq (by field_simp [hη0.ne'])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sokhotskiDeltaKernel_nonneg hη0.le _),
      mul_comm η⁻¹]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hsplit := setIntegral_union disjoint_sdiff_self_right
    (measurableSet_Ioc.diff measurableSet_Ioo)
    (hprod_int.mono_set hS₁_sub) (hprod_int.mono_set sdiff_subset)
  rw [← (union_sdiff_cancel hS₁_sub).symm] at hsplit
  rw [hsplit]
  have h1 : |∫ t in S₁, ψ t * Real.sokhotskiDeltaKernel η (t - E)| < ε / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in S₁, ψ t * Real.sokhotskiDeltaKernel η (t - E)‖
        ≤ ∫ t in S₁, ‖ψ t * Real.sokhotskiDeltaKernel η (t - E)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t in S₁, |ψ t * Real.sokhotskiDeltaKernel η (t - E)| := by
          simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ t in S₁, (ε / (2 * Real.pi + 1)) * Real.sokhotskiDeltaKernel η (t - E) := by
          refine setIntegral_mono_on (hprod_int.mono_set hS₁_sub).norm
            (((Real.integrable_sokhotskiDeltaKernel
              hη0.ne').comp_sub_right E).integrableOn.const_mul _)
            measurableSet_Ioo fun t ht ↦ ?_
          have hdist : dist t E < δ₀ := by
            rw [Real.dist_eq]
            exact (abs_lt.mpr (show -δ < t - E ∧ t - E < δ from
              ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans_le
              (by linarith [min_le_left (δ₀ / 2) (min ((E - E₀) / 2) (1 / 2))])
          have hψ_bd := hδ₀_spec hdist
          rw [dist_zero_right, Real.norm_eq_abs] at hψ_bd
          rw [abs_mul, abs_of_nonneg (Real.sokhotskiDeltaKernel_nonneg hη0.le _)]
          exact mul_le_mul_of_nonneg_right hψ_bd.le (Real.sokhotskiDeltaKernel_nonneg hη0.le _)
      _ ≤ (ε / (2 * Real.pi + 1)) * Real.pi := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∫ t in S₁, Real.sokhotskiDeltaKernel η (t - E))
              ≤ ∫ t : ℝ, Real.sokhotskiDeltaKernel η (t - E) :=
                setIntegral_le_integral
                  ((Real.integrable_sokhotskiDeltaKernel hη0.ne').comp_sub_right E)
                  (Eventually.of_forall fun _ ↦ Real.sokhotskiDeltaKernel_nonneg hη0.le _)
            _ = Real.pi := (integral_sub_right_eq_self _ E).trans
                (integral_sokhotskiDeltaKernel_univ hη0)
      _ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith [Real.pi_pos]
  have h2 : |∫ t in S₂, ψ t * Real.sokhotskiDeltaKernel η (t - E)| < ε / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in S₂, ψ t * Real.sokhotskiDeltaKernel η (t - E)‖
        ≤ ∫ t in S₂, ‖ψ t * Real.sokhotskiDeltaKernel η (t - E)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t in S₂, |ψ t * Real.sokhotskiDeltaKernel η (t - E)| := by
          simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ t in S₂, (η / δ ^ 2) * |ψ t| := by
          refine setIntegral_mono_on (hprod_int.mono_set sdiff_subset).norm
            ((hψ_int.mono_set sdiff_subset).norm.const_mul _)
            (measurableSet_Ioc.diff measurableSet_Ioo) fun t ht ↦ ?_
          have hdist : δ ^ 2 ≤ (t - E) ^ 2 := by
            have habs : δ ≤ |t - E| := by
              rcases le_or_gt t (E - δ) with h | h
              · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
              · have := (not_and.mp ht.2) h; rw [abs_of_nonneg (by linarith)]; linarith
            simpa [sq_abs] using sq_le_sq' (by linarith) habs
          have hker : Real.sokhotskiDeltaKernel η (t - E) ≤ η / δ ^ 2 := by
            rw [Real.sokhotskiDeltaKernel_def]
            exact div_le_div_of_nonneg_left hη0.le (sq_pos_of_pos hδ_pos)
              (hdist.trans (le_add_of_nonneg_right (sq_nonneg η)))
          rw [abs_mul, abs_of_nonneg (Real.sokhotskiDeltaKernel_nonneg hη0.le _),
            mul_comm (η / δ ^ 2)]
          exact mul_le_mul_of_nonneg_left hker (abs_nonneg _)
      _ ≤ (η / δ ^ 2) * Mψ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hψ_int.norm
            (Eventually.of_forall fun _ ↦ abs_nonneg _) sdiff_subset.eventuallySubset)
            (div_nonneg hη0.le (sq_nonneg δ))
      _ < ε / 2 := by
          have hmul : η * Mψ < δ ^ 2 * ε / 2 := calc
            η * Mψ ≤ η * (Mψ + 1) := by nlinarith [hη0.le]
            _ < (δ ^ 2 * ε / (2 * (Mψ + 1))) * (Mψ + 1) :=
                mul_lt_mul_of_pos_right hη_lt (by positivity)
            _ = δ ^ 2 * ε / 2 := by field_simp [(by positivity : Mψ + 1 ≠ 0)]
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (sq_pos_of_pos hδ_pos) two_pos]
          linarith
  dsimp only [S₁, S₂] at h1 h2
  exact (abs_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- Lower/upper-half-plane boundary imaginary part (eq. 3.10): for `E > E₀`,
`lim_{η → 0⁺} Im R_f(E + i η) = -π ρbar(E)`, independent of the regulator `f`. -/
theorem tendsto_im_regResolvent_add_I_mul {E₀ E : ℝ} (hE : E₀ < E) {ρbar : ℝ → ℝ}
    (reg : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    (hρ_cont : ContinuousAt ρbar E)
    (hfn_cont : ContinuousAt (fun t : ℝ ↦ reg.fn t (E : ℂ)) E) :
    Tendsto (fun η : ℝ ↦ (regResolvent reg ((E : ℂ) + Complex.I * (η : ℂ))).im)
      (𝓝[>] 0) (𝓝 (-Real.pi * ρbar E)) := by
  have hρ_meas :=
    hρ_loc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  let z : ℝ → ℂ := fun η ↦ (E : ℂ) + Complex.I * (η : ℂ)
  have hz_not_mem : ∀ η : ℝ, 0 < η → z η ∉ spectralCut E₀ := fun η hη hmem ↦ by
    have := (mem_spectralCut_iff E₀ (z η)).mp hmem; simp [z] at this; linarith
  have hz_tend : Tendsto z (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have hc : Continuous z := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    simpa [z] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have htail : Tendsto
      (fun η : ℝ ↦ ∫ t in Ioi (E + 1), ((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im)
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨g, hg_int, hg_bd⟩ :=
      reg.bound_compact (closedBall (E : ℂ) 1) (isCompact_closedBall (E : ℂ) 1)
    suffices Tendsto
        (fun η : ℝ ↦ ∫ t in Ioi (E + 1), ((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im)
        (𝓝[>] 0) (𝓝 (∫ _ in Ioi (E + 1), (0 : ℝ))) by
      simpa using this
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ 2 * g t) ?_ ?_
      ((hg_int.mono_set (Ioi_subset_Ioi (by linarith))).const_mul 2) ?_
    · filter_upwards [Ioo_mem_nhdsGT (b := (0 : ℝ)) zero_lt_one] with η hη
      exact Complex.continuous_im.comp_aestronglyMeasurable
        ((regResolvent_integrableOn reg hρ_meas (hz_not_mem η hη.1)).mono_set
          (Ioi_subset_Ioi (by linarith))).1
    · filter_upwards [Ioo_mem_nhdsGT (b := (0 : ℝ)) zero_lt_one] with η hη
      have hz_cb : z η ∈ closedBall (E : ℂ) 1 := by
        rw [mem_closedBall, dist_eq_norm]; simp [z, abs_of_pos hη.1, hη.2.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hdist : 1 ≤ ‖z η - (t : ℂ)‖ := by
        have ht1 : E + 1 < t := mem_Ioi.mp ht
        calc (1 : ℝ) ≤ |E - t| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          _ = |(z η - (t : ℂ)).re| := by simp [z]
          _ ≤ ‖z η - (t : ℂ)‖ := Complex.abs_re_le_norm _
      have hnum : 1 + ‖(t : ℂ) - z η‖ ≤ 2 * ‖z η - (t : ℂ)‖ := by rw [norm_sub_rev]; linarith
      rw [Real.norm_eq_abs]
      calc |((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im|
          ≤ ‖(ρbar t : ℂ) * reg.fn t (z η)‖ / ‖z η - (t : ℂ)‖ :=
            (Complex.abs_im_le_norm _).trans_eq (norm_div _ _)
        _ ≤ 2 * (‖(ρbar t : ℂ) * reg.fn t (z η)‖ / (1 + ‖(t : ℂ) - z η‖)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith [hdist]) (by positivity)]
            exact (mul_le_mul_of_nonneg_left hnum (norm_nonneg _)).trans_eq (by ring)
        _ ≤ 2 * g t :=
            mul_le_mul_of_nonneg_left
              (hg_bd (z η) hz_cb t (mem_Ioi.mpr (by linarith [hE, mem_Ioi.mp ht])))
              zero_le_two
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_ne : (E : ℂ) - (t : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [mem_Ioi.mp ht]))
      have hq := (Complex.continuous_im.tendsto
        ((ρbar t : ℂ) * reg.fn t (E : ℂ) / ((E : ℂ) - (t : ℂ)))).comp
        (((tendsto_const_nhds (x := (ρbar t : ℂ))).mul
          (((reg.differentiable_fn t (E : ℂ)).continuousAt.tendsto).comp hz_tend)).div
          (hz_tend.sub (tendsto_const_nhds (x := (t : ℂ)))) ht_ne)
      have him0 : ((ρbar t : ℂ) * reg.fn t (E : ℂ) / ((E : ℂ) - (t : ℂ))).im = 0 := by
        have hre : (ρbar t : ℂ) * reg.fn t (E : ℂ) =
            (((ρbar t * (reg.fn t (E : ℂ)).re : ℝ) : ℂ)) :=
          Complex.ext (by simp) (by simp [reg.real_valued t E])
        rw [hre, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]
      rwa [him0] at hq
  have him_ker : ∀ η t : ℝ, ∀ r : ℝ, (((r : ℂ) / (z η - (t : ℂ))).im) =
      -r * Real.sokhotskiDeltaKernel η (t - E) := fun η t r ↦ by
    have hinv : (z η - (t : ℂ))⁻¹ = -Complex.sokhotskiKernelSub η (t - E) := by
      rw [Complex.sokhotskiKernelSub_def, ← inv_neg]; congr 1; simp [z]; ring
    rw [div_eq_mul_inv, hinv, mul_neg, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.im_sokhotskiKernelSub, zero_mul, add_zero]; ring
  have hA1 : Tendsto (fun η : ℝ ↦ ∫ t in Ioc E₀ (E + 1), ((ρbar E : ℂ) / (z η - (t : ℂ))).im)
      (𝓝[>] 0) (𝓝 (-Real.pi * ρbar E)) := by
    have ht1 : Tendsto (fun η : ℝ ↦ Real.arctan (1 / η)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
      simp_rw [one_div]
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        tendsto_inv_nhdsGT_zero
    have ht2 : Tendsto (fun η : ℝ ↦ Real.arctan ((E₀ - E) / η)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
      refine ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : E₀ - E < 0)
          tendsto_inv_nhdsGT_zero)).congr fun η ↦ ?_
      dsimp; rw [div_eq_mul_inv]
    have hlim := (tendsto_const_nhds (x := -ρbar E)).mul (ht1.sub ht2)
    rw [show -ρbar E * (Real.pi / 2 - -(Real.pi / 2)) = -Real.pi * ρbar E by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    simp_rw [him_ker η _ (ρbar E), integral_const_mul]
    rw [← intervalIntegral.integral_of_le (by linarith : E₀ ≤ E + 1)]
    have hsh := intervalIntegral.integral_comp_sub_right (fun u ↦ Real.sokhotskiDeltaKernel η u) E
      (a := E₀) (b := E + 1)
    rw [show (∫ t in E₀..(E + 1), Real.sokhotskiDeltaKernel η (t - E)) =
        ∫ u in (E₀ - E)..1, Real.sokhotskiDeltaKernel η u by rw [hsh, add_sub_cancel_left],
      Real.integral_sokhotskiDeltaKernel hη (E₀ - E) 1]
  obtain ⟨g₂, hg₂_int, hg₂_bd⟩ :=
    reg.bound_compact (closedBall (E : ℂ) 2) (isCompact_closedBall (E : ℂ) 2)
  let C₀ : ℝ := 1 + max (E - E₀) 1 + 2
  have hfn_bound_E : ∀ t ∈ Ioc E₀ (E + 1), ‖(ρbar t : ℂ) * reg.fn t (E : ℂ)‖ ≤ C₀ * g₂ t := by
    intro t ht
    have hEt : 1 + ‖(t : ℂ) - (E : ℂ)‖ ≤ C₀ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have : |t - E| ≤ max (E - E₀) 1 :=
        abs_le.mpr ⟨by linarith [ht.1, le_max_left (E - E₀) 1],
          by linarith [ht.2, le_max_right (E - E₀) 1]⟩
      dsimp only [C₀]; linarith
    calc ‖(ρbar t : ℂ) * reg.fn t (E : ℂ)‖
        = (1 + ‖(t : ℂ) - (E : ℂ)‖) *
            (‖(ρbar t : ℂ) * reg.fn t (E : ℂ)‖ / (1 + ‖(t : ℂ) - (E : ℂ)‖)) := by
          field_simp [show 0 < 1 + ‖(t : ℂ) - (E : ℂ)‖ by positivity]
      _ ≤ C₀ * g₂ t := mul_le_mul hEt (hg₂_bd (E : ℂ) (mem_closedBall_self (by norm_num)) t ht.1)
          (by positivity) (by dsimp only [C₀]; positivity)
  have hA2 : Tendsto (fun η : ℝ ↦ ∫ t in Ioc E₀ (E + 1),
        ((ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ))).im)
      (𝓝[>] 0) (𝓝 0) := by
    suffices Tendsto (fun η : ℝ ↦ ∫ t in Ioc E₀ (E + 1),
        ((ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ))).im)
        (𝓝[>] 0) (𝓝 (∫ _ in Ioc E₀ (E + 1), (0 : ℝ))) by
      simpa using this
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ C₀ * g₂ t) ?_ ?_
      ((hg₂_int.mono_set Ioc_subset_Ioi_self).const_mul C₀) ?_
    · filter_upwards [Ioo_mem_nhdsGT (b := (0 : ℝ)) zero_lt_one] with η hη
      have h1 : IntegrableOn (fun t : ℝ ↦ (ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ)))
          (Ioc E₀ (E + 1)) :=
        (regResolvent_integrableOn reg hρ_meas (hz_not_mem η hη.1)).mono_set
          Ioc_subset_Ioi_self
      have h2_meas :
          AEStronglyMeasurable (fun t : ℝ ↦ (ρbar t : ℂ) * reg.fn t (E : ℂ) / (z η - (t : ℂ)))
          (volume.restrict (Ioc E₀ (E + 1))) := by
        simp_rw [div_eq_mul_inv]
        exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hρ_meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))).mul
          ((reg.measurable_fn (E : ℂ)).mono_measure
            (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))).mul
          (continuous_const.sub Complex.continuous_ofReal).measurable.inv.aestronglyMeasurable
      have h2 : IntegrableOn (fun t : ℝ ↦ (ρbar t : ℂ) * reg.fn t (E : ℂ) / (z η - (t : ℂ)))
          (Ioc E₀ (E + 1)) := by
        refine ((hg₂_int.mono_set Ioc_subset_Ioi_self).const_mul (C₀ * η⁻¹)).mono' h2_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hden : η ≤ ‖z η - (t : ℂ)‖ := by
          calc η = |(z η - (t : ℂ)).im| := by simp [z, abs_of_pos hη.1]
            _ ≤ ‖z η - (t : ℂ)‖ := Complex.abs_im_le_norm _
        rw [norm_div]
        exact (div_le_div₀ ((norm_nonneg _).trans (hfn_bound_E t ht))
          (hfn_bound_E t ht) hη.1 hden).trans_eq (by ring)
      exact (Complex.continuous_im.comp_aestronglyMeasurable (h1.sub h2).1).congr
        (.of_forall fun t ↦ by simp [mul_sub, sub_div])
    · filter_upwards [Ioo_mem_nhdsGT (b := (0 : ℝ)) zero_lt_one] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hderiv_bd : ∀ w ∈ closedBall (E : ℂ) 1,
          ‖deriv (fun ζ : ℂ ↦ (ρbar t : ℂ) * reg.fn t ζ) w‖ ≤ C₀ * g₂ t := by
        intro w hw
        have hcw := closedBall_subset_closedBall' (x := w) (y := (E : ℂ)) (ε₁ := 1) (ε₂ := 2)
          (by linarith [mem_closedBall.mp hw])
        have hcif := ((reg.differentiable_fn t).const_mul
          (ρbar t : ℂ)).differentiableOn.deriv_eq_smul_circleIntegral one_pos (c := w)
        have hnorm := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
          (f := fun u : ℂ ↦ (1 / (u - w) ^ 2) • ((ρbar t : ℂ) * reg.fn t u))
          zero_le_one (c := w) (R := 1) (C := C₀ * g₂ t) fun u hu ↦ by
            have hu_cb : u ∈ closedBall (E : ℂ) 2 := hcw (sphere_subset_closedBall hu)
            have htu : 1 + ‖(t : ℂ) - u‖ ≤ C₀ := by
              have h1 : ‖(t : ℂ) - (E : ℂ)‖ ≤ max (E - E₀) 1 := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                exact abs_le.mpr ⟨by linarith [ht.1, le_max_left (E - E₀) 1],
                  by linarith [ht.2, le_max_right (E - E₀) 1]⟩
              have htri := norm_add_le ((t : ℂ) - (E : ℂ)) ((E : ℂ) - u)
              rw [sub_add_sub_cancel] at htri
              dsimp only [C₀]
              linarith [show ‖(E : ℂ) - u‖ ≤ 2 by
                rw [norm_sub_rev, ← dist_eq_norm]; exact mem_closedBall.mp hu_cb]
            rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, mem_sphere_iff_norm.mp hu,
              one_pow, div_one, one_mul]
            calc ‖(ρbar t : ℂ) * reg.fn t u‖
                = (1 + ‖(t : ℂ) - u‖) *
                    (‖(ρbar t : ℂ) * reg.fn t u‖ / (1 + ‖(t : ℂ) - u‖)) := by
                  field_simp [show 0 < 1 + ‖(t : ℂ) - u‖ by positivity]
              _ ≤ C₀ * g₂ t :=
                  mul_le_mul htu (hg₂_bd u hu_cb t ht.1) (by positivity)
                    (by dsimp only [C₀]; positivity)
        rw [hcif, smul_smul, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero), one_smul] at hnorm
        simpa using hnorm
      have hz_cb : z η ∈ closedBall (E : ℂ) 1 := by
        rw [mem_closedBall, dist_eq_norm]
        dsimp only [z]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hη.1.le]
        exact hη.2.le
      have hmvt := (convex_closedBall (E : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := fun ζ : ℂ ↦ (ρbar t : ℂ) * reg.fn t ζ)
        (fun w _ ↦ ((reg.differentiable_fn t).const_mul (ρbar t : ℂ) w))
        hderiv_bd (mem_closedBall_self zero_le_one) hz_cb
      have hden : η ≤ ‖z η - (t : ℂ)‖ := by
        calc η = |(z η - (t : ℂ)).im| := by simp [z, abs_of_pos hη.1]
          _ ≤ ‖z η - (t : ℂ)‖ := Complex.abs_im_le_norm _
      have hg2_nn : 0 ≤ g₂ t :=
        (div_nonneg (norm_nonneg _) (by positivity)).trans
          (hg₂_bd (E : ℂ) (mem_closedBall_self (by norm_num)) t ht.1)
      rw [Real.norm_eq_abs]
      calc |((ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ))).im|
          ≤ ‖(ρbar t : ℂ) * reg.fn t (z η) - (ρbar t : ℂ) * reg.fn t (E : ℂ)‖ /
              ‖z η - (t : ℂ)‖ := by
            rw [← mul_sub]; exact (Complex.abs_im_le_norm _).trans_eq (norm_div _ _)
        _ ≤ (C₀ * g₂ t * ‖z η - (E : ℂ)‖) / η :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by dsimp only [C₀]; positivity) hg2_nn)
              (norm_nonneg _)) hmvt hη.1 hden
        _ = C₀ * g₂ t := by
            rw [show ‖z η - (E : ℂ)‖ = η by simp [z, abs_of_pos hη.1]]
            field_simp [hη.1.ne']
    · have hnull : (volume.restrict (Ioc E₀ (E + 1))) {E} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le
      filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
      have hne : (E : ℂ) - (t : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (fun h ↦ ht (by simp [h])))
      have h0 := ((tendsto_const_nhds (x := (ρbar t : ℂ))).mul
        ((((reg.differentiable_fn t (E : ℂ)).continuousAt.tendsto).comp hz_tend).sub
          (tendsto_const_nhds (x := reg.fn t (E : ℂ))))).div
        (hz_tend.sub (tendsto_const_nhds (x := (t : ℂ)))) hne
      rw [sub_self, mul_zero, zero_div] at h0
      have hlim := (Complex.continuous_im.tendsto 0).comp h0
      exact hlim.congr fun _ ↦ rfl
  let ψ : ℝ → ℝ := fun t ↦ ρbar t * (reg.fn t (E : ℂ)).re - ρbar E
  have hψ_int : IntegrableOn ψ (Ioc E₀ (E + 1)) := by
    have hmeas1 : AEStronglyMeasurable (fun t : ℝ ↦ ρbar t * (reg.fn t (E : ℂ)).re)
        (volume.restrict (Ioc E₀ (E + 1))) :=
      (hρ_meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).mul
        (Complex.continuous_re.comp_aestronglyMeasurable
          ((reg.measurable_fn (E : ℂ)).mono_measure
            (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)))
    have h1 : IntegrableOn (fun t : ℝ ↦ ρbar t * (reg.fn t (E : ℂ)).re) (Ioc E₀ (E + 1)) := by
      refine ((hg₂_int.mono_set Ioc_subset_Ioi_self).const_mul C₀).mono' hmeas1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hfn : reg.fn t (E : ℂ) = (((reg.fn t (E : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simp [reg.real_valued t E])
      have heq : ‖ρbar t * (reg.fn t (E : ℂ)).re‖ = ‖(ρbar t : ℂ) * reg.fn t (E : ℂ)‖ := by
        calc ‖ρbar t * (reg.fn t (E : ℂ)).re‖
            = ‖((ρbar t * (reg.fn t (E : ℂ)).re : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
          _ = ‖(ρbar t : ℂ) * reg.fn t (E : ℂ)‖ := by rw [Complex.ofReal_mul, ← hfn]
      rw [heq]; exact hfn_bound_E t ht
    exact h1.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hA3 : Tendsto (fun η : ℝ ↦ ∫ t in Ioc E₀ (E + 1), (((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))).im)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_sokhotski_local_err hE hψ_int
      ((hρ_cont.mul ((Complex.continuous_re.continuousAt).comp hfn_cont)).sub continuousAt_const)
      (by simp [ψ, reg.diag_eq_one E])).neg
    rw [neg_zero] at h
    have hker_eq : ∀ η : ℝ, (fun t : ℝ ↦ (((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))).im) =
        fun t : ℝ ↦ -(ψ t * Real.sokhotskiDeltaKernel η (t - E)) :=
      fun η ↦ funext fun t ↦ by rw [him_ker η t (ψ t)]; ring
    refine h.congr fun η ↦ ?_
    simp_rw [hker_eq, integral_neg]
  have hnear :
      Tendsto (fun η : ℝ ↦
          ∫ t in Ioc E₀ (E + 1), ((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im)
      (𝓝[>] 0) (𝓝 (-Real.pi * ρbar E)) := by
    have hsum := (hA1.add hA2).add hA3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (b := (0 : ℝ)) zero_lt_one] with η hη
    have h_int_full : IntegrableOn (fun t : ℝ ↦ (ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ)))
        (Ioc E₀ (E + 1)) :=
      (regResolvent_integrableOn reg hρ_meas (hz_not_mem η hη.1)).mono_set Ioc_subset_Ioi_self
    have h1 : IntegrableOn (fun t : ℝ ↦ ((ρbar E : ℂ) / (z η - (t : ℂ))).im) (Ioc E₀ (E + 1)) := by
      refine (Continuous.continuousOn ?_).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine Complex.continuous_im.comp (continuous_const.div
        (continuous_const.sub Complex.continuous_ofReal) fun t ht ↦ ?_)
      have him : (z η - (t : ℂ)).im = η := by simp [z]
      rw [ht, Complex.zero_im] at him; exact hη.1.ne' him.symm
    have h3 :
        IntegrableOn (fun t : ℝ ↦ (((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))).im) (Ioc E₀ (E + 1)) := by
      refine (hψ_int.norm.const_mul η⁻¹).mono' ?_ (.of_forall fun t ↦ ?_)
      · simp_rw [div_eq_mul_inv]
        exact Complex.continuous_im.comp_aestronglyMeasurable
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hψ_int.1).mul
            (continuous_const.sub Complex.continuous_ofReal).measurable.inv.aestronglyMeasurable)
      · have hden : η ≤ ‖z η - (t : ℂ)‖ := by
          calc η = |(z η - (t : ℂ)).im| := by simp [z, abs_of_pos hη.1]
            _ ≤ ‖z η - (t : ℂ)‖ := Complex.abs_im_le_norm _
        rw [Real.norm_eq_abs]
        calc |(((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))).im|
            ≤ ‖((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))‖ := Complex.abs_im_le_norm _
          _ = |ψ t| / ‖z η - (t : ℂ)‖ := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ η⁻¹ * ‖ψ t‖ := by
              rw [mul_comm η⁻¹, Real.norm_eq_abs, ← div_eq_mul_inv]
              exact div_le_div_of_nonneg_left (abs_nonneg _) hη.1 hden
    have h2 : IntegrableOn (fun t : ℝ ↦
        ((ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ))).im)
        (Ioc E₀ (E + 1)) := by
      have him_full : IntegrableOn
          (fun t : ℝ ↦ ((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im)
          (Ioc E₀ (E + 1)) :=
        IntegrableOn.congr_fun (Complex.imCLM.integrable_comp h_int_full)
          (fun _ _ ↦ Complex.imCLM_apply _) measurableSet_Ioc
      refine IntegrableOn.congr_fun (him_full.sub (h1.add h3)) (fun t _ ↦ ?_) measurableSet_Ioc
      have hfn : reg.fn t (E : ℂ) = (((reg.fn t (E : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simp [reg.real_valued t E])
      have hψ_re : (ψ t : ℂ) = (ρbar t : ℂ) * reg.fn t (E : ℂ) - (ρbar E : ℂ) := by
        dsimp only [ψ]
        rw [Complex.ofReal_sub, Complex.ofReal_mul, ← hfn]
      have hpt : (ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ)) =
          ((ρbar E : ℂ) / (z η - (t : ℂ)) + (((ψ t : ℝ) : ℂ) / (z η - (t : ℂ)))) +
          (ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ)) := by
        rw [hψ_re]; ring
      have h_im := congrArg Complex.im hpt
      simp only [Complex.add_im] at h_im
      dsimp only [Pi.sub_apply, Pi.add_apply]
      linarith
    symm
    calc ∫ t in Ioc E₀ (E + 1), ((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im
        = ∫ t in Ioc E₀ (E + 1),
            ((((ρbar E : ℂ) / (z η - (t : ℂ))).im +
              ((ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ))).im) +
              (((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))).im) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          have hfn : reg.fn t (E : ℂ) = (((reg.fn t (E : ℂ)).re : ℝ) : ℂ) :=
            Complex.ext rfl (by simp [reg.real_valued t E])
          have hψ_re : (ψ t : ℂ) = (ρbar t : ℂ) * reg.fn t (E : ℂ) - (ρbar E : ℂ) := by
            dsimp only [ψ]
            rw [Complex.ofReal_sub, Complex.ofReal_mul, ← hfn]
          have hpt : (ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ)) =
              (ρbar E : ℂ) / (z η - (t : ℂ)) +
              (ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ)) +
              (((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))) := by
            rw [hψ_re]; ring
          have := congrArg Complex.im hpt; simpa only [Complex.add_im] using this
      _ = (∫ t in Ioc E₀ (E + 1),
            ((ρbar E : ℂ) / (z η - (t : ℂ))).im +
            ((ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ))).im) +
          ∫ t in Ioc E₀ (E + 1), (((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))).im :=
          integral_add (h1.add h2) h3
      _ = ((∫ t in Ioc E₀ (E + 1), ((ρbar E : ℂ) / (z η - (t : ℂ))).im) +
            ∫ t in Ioc E₀ (E + 1),
              ((ρbar t : ℂ) * (reg.fn t (z η) - reg.fn t (E : ℂ)) / (z η - (t : ℂ))).im) +
          ∫ t in Ioc E₀ (E + 1), (((ψ t : ℝ) : ℂ) / (z η - (t : ℂ))).im := by
          rw [integral_add h1 h2]
  have htot : Tendsto (fun η : ℝ ↦
        (∫ t in Ioc E₀ (E + 1), ((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im) +
        ∫ t in Ioi (E + 1), ((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im)
      (𝓝[>] 0) (𝓝 (-Real.pi * ρbar E)) := by
    simpa only [add_zero] using hnear.add htail
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hint := regResolvent_integrableOn reg hρ_meas (hz_not_mem η hη)
  have hint_im : IntegrableOn
      (fun t : ℝ ↦ ((ρbar t : ℂ) * reg.fn t (z η) / (z η - (t : ℂ))).im) (Ioi E₀) :=
    IntegrableOn.congr_fun (Complex.imCLM.integrable_comp hint)
      (fun _ _ ↦ Complex.imCLM_apply _) measurableSet_Ioi
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := E₀) (b := E + 1))
    measurableSet_Ioi (hint_im.mono_set Ioc_subset_Ioi_self)
    (hint_im.mono_set (Ioi_subset_Ioi (by linarith)))
  rw [Ioc_union_Ioi_eq_Ioi (by linarith : E₀ ≤ E + 1)] at hsplit
  rw [regResolvent_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  simp only [Complex.imCLM_apply]
  exact hsplit.symm

/-- Lower-half-plane boundary imaginary part (eq. 3.10):
`lim_{η → 0⁺} Im R_f(E - i η) = π ρbar(E)`. -/
theorem tendsto_im_regResolvent_sub_I_mul {E₀ E : ℝ} (hE : E₀ < E) {ρbar : ℝ → ℝ}
    (reg : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    (hρ_cont : ContinuousAt ρbar E)
    (hfn_cont : ContinuousAt (fun t : ℝ ↦ reg.fn t (E : ℂ)) E) :
    Tendsto (fun η : ℝ ↦ (regResolvent reg ((E : ℂ) - Complex.I * (η : ℂ))).im)
      (𝓝[>] 0) (𝓝 (Real.pi * ρbar E)) := by
  have h := (tendsto_im_regResolvent_add_I_mul hE reg hρ_loc hρ_cont hfn_cont).neg
  rw [neg_mul_eq_neg_mul, neg_neg] at h
  refine h.congr fun η ↦ ?_
  have hconj : (E : ℂ) - Complex.I * (η : ℂ) =
      starRingEnd ℂ ((E : ℂ) + Complex.I * (η : ℂ)) := by
    simp [map_add, map_mul, Complex.conj_I, sub_eq_add_neg]
  rw [hconj, regResolvent_conj, Complex.conj_im]

/-- Sokhotski--Plemelj jump across the spectral cut (eq. 3.10): for `E > E₀`,
`lim_{η → 0⁺} (R_f(E + i η) - R_f(E - i η)) = -2π i ρbar(E)`. -/
theorem tendsto_regResolvent_jump {E₀ E : ℝ} (hE : E₀ < E) {ρbar : ℝ → ℝ}
    (reg : DiagonalResolventRegulator E₀ ρbar) (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀))
    (hρ_cont : ContinuousAt ρbar E)
    (hfn_cont : ContinuousAt (fun t : ℝ ↦ reg.fn t (E : ℂ)) E) :
    Tendsto (fun η : ℝ ↦ regResolvent reg ((E : ℂ) + Complex.I * (η : ℂ)) -
        regResolvent reg ((E : ℂ) - Complex.I * (η : ℂ)))
      (𝓝[>] 0) (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I * (ρbar E : ℂ)))) := by
  have h := ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_im_regResolvent_add_I_mul hE reg hρ_loc hρ_cont hfn_cont)).const_mul (2 * Complex.I)
  rw [show (2 * Complex.I * ((-Real.pi * ρbar E : ℝ) : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (ρbar E : ℂ)) by push_cast; ring] at h
  refine h.congr fun η ↦ ?_
  have hconj : (E : ℂ) - Complex.I * (η : ℂ) = starRingEnd ℂ ((E : ℂ) + Complex.I * (η : ℂ)) := by
    simp [map_add, map_mul, Complex.conj_I, sub_eq_add_neg]
  rw [hconj, regResolvent_conj, Complex.sub_conj]
  dsimp only [Function.comp_apply]
  push_cast; ring

/-- Regulator-independence of the spectral cut jump (eq. 3.10): both upper and lower limits of
`R_{f₁}(z) - R_{f₂}(z)` at `E : ℝ` equal `regulatorDiff reg₁ reg₂ E`, so the jump difference
is `0`. -/
theorem tendsto_regResolvent_jump_indep {E₀ E : ℝ} {ρbar : ℝ → ℝ}
    (reg₁ reg₂ : DiagonalResolventRegulator E₀ ρbar)
    (hρ_loc : LocallyIntegrableOn ρbar (Ici E₀)) :
    Tendsto (fun η : ℝ ↦ regResolvent reg₁ ((E : ℂ) + Complex.I * (η : ℂ)) -
        regResolvent reg₂ ((E : ℂ) + Complex.I * (η : ℂ)))
      (𝓝[>] 0) (𝓝 (regulatorDiff reg₁ reg₂ (E : ℂ))) ∧
    Tendsto (fun η : ℝ ↦ regResolvent reg₁ ((E : ℂ) - Complex.I * (η : ℂ)) -
        regResolvent reg₂ ((E : ℂ) - Complex.I * (η : ℂ)))
      (𝓝[>] 0) (𝓝 (regulatorDiff reg₁ reg₂ (E : ℂ))) := by
  have hcont := (differentiable_regulatorDiff reg₁ reg₂ hρ_loc (E : ℂ)).continuousAt.tendsto
  have hz_plus : Tendsto (fun η : ℝ ↦ (E : ℂ) + Complex.I * (η : ℂ)) (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have hc : Continuous (fun η : ℝ ↦ (E : ℂ) + Complex.I * (η : ℂ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hz_minus : Tendsto (fun η : ℝ ↦ (E : ℂ) - Complex.I * (η : ℂ)) (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have hc : Continuous (fun η : ℝ ↦ (E : ℂ) - Complex.I * (η : ℂ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨(hcont.comp hz_plus).congr' ?_, (hcont.comp hz_minus).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (regResolvent_sub_eq_regulatorDiff reg₁ reg₂ hρ_loc (fun h ↦ by
      have := (mem_spectralCut_iff E₀ _).mp h; simp at this; linarith)).symm
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (regResolvent_sub_eq_regulatorDiff reg₁ reg₂ hρ_loc (fun h ↦ by
      have := (mem_spectralCut_iff E₀ _).mp h; simp at this; linarith)).symm

/-- Concrete non-vacuity witness for `DiagonalResolventRegulator`: two distinct Gaussian
regulators (`Λ = 1` and `Λ = 2`, via `gaussianRegulator_qft` for `d = 1` on `ρ̄ ≡ 1`, `E₀ = 0`)
jointly satisfy off-cut holomorphicity, Laplace transform identity at `z = -1`, entire
regulator difference, Sokhotski--Plemelj jump `-2π i` at `E = 1`, and sheet-independent
boundary limits. -/
theorem witness_spectralCurveRegulator :
    let ρbar : ℝ → ℝ := fun _ ↦ 1
    let reg₁ := gaussianRegulator_qft (E₀ := 0) (Λ := 1) one_pos (d := 1) le_rfl
      (ρbar := ρbar) (C := 1) (M := 0) (fun _ _ ↦ by norm_num)
    let reg₂ := gaussianRegulator_qft (E₀ := 0) (Λ := 2) two_pos (d := 1) le_rfl
      (ρbar := ρbar) (C := 1) (M := 0) (fun _ _ ↦ by norm_num)
    reg₁.fn 1 (1 : ℂ) = 1 ∧ reg₂.fn 1 (1 : ℂ) = 1 ∧ reg₁.fn 0 (1 : ℂ) ≠ reg₂.fn 0 (1 : ℂ) ∧
      DifferentiableOn ℂ (regResolvent reg₁) (spectralCut 0)ᶜ ∧
      regResolvent reg₁ (-1 : ℂ) =
        -∫ β in Ioi (0 : ℝ), Complex.exp ((β : ℂ) * (-1 : ℂ)) * regPartition reg₁ β (-1 : ℂ) ∧
      Differentiable ℂ (regulatorDiff reg₁ reg₂) ∧
      Tendsto (fun η : ℝ ↦ regResolvent reg₁ ((1 : ℂ) + Complex.I * (η : ℂ)) -
          regResolvent reg₁ ((1 : ℂ) - Complex.I * (η : ℂ)))
        (𝓝[>] 0) (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I))) ∧
      Tendsto (fun η : ℝ ↦ regResolvent reg₁ ((1 : ℂ) + Complex.I * (η : ℂ)) -
          regResolvent reg₂ ((1 : ℂ) + Complex.I * (η : ℂ)))
        (𝓝[>] 0) (𝓝 (regulatorDiff reg₁ reg₂ (1 : ℂ))) ∧
      Tendsto (fun η : ℝ ↦ regResolvent reg₁ ((1 : ℂ) - Complex.I * (η : ℂ)) -
          regResolvent reg₂ ((1 : ℂ) - Complex.I * (η : ℂ)))
        (𝓝[>] 0) (𝓝 (regulatorDiff reg₁ reg₂ (1 : ℂ))) := by
  intro ρbar reg₁ reg₂
  have hmeas : AEStronglyMeasurable ρbar (volume.restrict (Ioi 0)) := aestronglyMeasurable_const
  have hloc : LocallyIntegrableOn ρbar (Ici 0) :=
    continuousOn_const.locallyIntegrableOn measurableSet_Ici
  have hfn_cont : ContinuousAt (fun t : ℝ ↦ reg₁.fn t (1 : ℂ)) 1 :=
    (continuous_gaussianRegulatorFn_fst 1 (1 : ℂ)).continuousAt
  have hne_fn : reg₁.fn 0 (1 : ℂ) ≠ reg₂.fn 0 (1 : ℂ) := by
    change gaussianRegulatorFn 1 0 (1 : ℂ) ≠ gaussianRegulatorFn 2 0 (1 : ℂ)
    intro heq
    have hnorm := congrArg norm heq
    have hnorm1 : ‖gaussianRegulatorFn 1 0 (1 : ℂ)‖ = Real.exp (-(1 / 2)) := by
      rw [gaussianRegulatorFn_def,
        show -((((0 : ℝ) : ℂ) - (1 : ℂ)) ^ 2 / (2 * ((1 : ℝ) : ℂ) ^ 2)) =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnorm2 : ‖gaussianRegulatorFn 2 0 (1 : ℂ)‖ = Real.exp (-(1 / 8)) := by
      rw [gaussianRegulatorFn_def,
        show -((((0 : ℝ) : ℂ) - (1 : ℂ)) ^ 2 / (2 * ((2 : ℝ) : ℂ) ^ 2)) =
          ((-(1 / 8 : ℝ) : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm1, hnorm2] at hnorm
    linarith [Real.exp_injective hnorm]
  have hj := tendsto_regResolvent_jump (E₀ := 0) (E := 1) zero_lt_one reg₁ hloc
    continuousAt_const hfn_cont
  have hjind := tendsto_regResolvent_jump_indep (E₀ := 0) (E := 1) reg₁ reg₂ hloc
  refine ⟨reg₁.diag_eq_one 1, reg₂.diag_eq_one 1, hne_fn,
    differentiableOn_regResolvent reg₁ hmeas,
    regResolvent_eq_neg_laplace reg₁ hmeas (by norm_num),
    differentiable_regulatorDiff reg₁ reg₂ hloc, ?_, hjind.1, hjind.2⟩
  simpa [ρbar] using hj

end DiagonalRegulators

end Papers.arxiv_2608_02743
