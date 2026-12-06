module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, Thomas Hillen,
   "Travelling waves in a mathematical model for oncolytic virotherapy", arXiv:2601.02568 (v2),
   https://arxiv.org/abs/2601.02568, DOI: https://doi.org/10.1016/j.jde.2026.114593. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DriftSecondOrder.Comparison
public import PaperLib.Analysis.ODE.DriftSecondOrder.Kernel
public import PaperLib.Analysis.ODE.DriftSecondOrder.WeightedCompactness
public import Papers.arxiv_2601_02568.Operator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Resolvent Representation, Uniform `C¹` Bounds, and Vanishing for Small Solutions

Whole-line Green's kernel representation, uniform `C¹` derivative estimates for bounded `C²`
solutions of `\eqref{ODE_B}`, and the weighted integration-by-parts vanishing theorem used in the
Fang–Zhao critical-speed non-collapse argument.

## Main declarations

* `ovtF_abs_bounds` and `bounded_ode_eq_driftResolvent`: uniform bounds on the modified reaction
  nonlinearities and whole-line resolvent representation for bounded `C²` solutions of
  `\eqref{ODE_B}`.
* `abs_deriv_le_of_bounded_ode`: uniform `C¹` derivative estimates depending only on
  `(M_B, M_I, M_V)` and `c`.
* `eq_zero_of_bounded_ode_of_le`: non-existence of bounded nonnegative solutions with `0 < c` and
  `B ≤ (1 - a * γ / θ) / 2` everywhere (`(B, I, V) ≡ (0, 0, 0)`).

## Source correspondence

* `main.tex:2040-2225`: uniform derivative estimates and Fang–Zhao non-collapse ingredient at the
  critical wave speed `c = c̄`.

## Formalization notes

* `main.tex:2040-2225` omits the normalizing spatial shifts `ξₙ` before extracting a subsequence
  at `c = c̄`; `eq_zero_of_bounded_ode_of_le` supplies the non-existence lemma for small bounded
  waves needed to rule out collapse to `(0, 0, 0)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2601_02568

/-! ### 1. Resolvent Representation and Uniform `C¹` Bounds -/

private lemma bddAbove_abs_of_le {u : ℝ → ℝ} {M : ℝ} (hM : ∀ x : ℝ, |u x| ≤ M) :
    BddAbove (Set.range fun x : ℝ ↦ |u x|) :=
  ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩

private lemma deriv2_differentiable_of_contDiff2 {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ u ∧ Differentiable ℝ (deriv u) := by
  have hd1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv u) := by
    change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u at hu
    exact (contDiff_succ_iff_deriv.mp hu).2.2.differentiable (by simp)
  exact ⟨hd1, hd2⟩

private lemma continuous_deriv2_of_contDiff2 {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (deriv (deriv u)) := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u at hu
  have h1 := (contDiff_succ_iff_deriv.mp hu).2.2
  change ContDiff ℝ (0 + 1) (deriv u) at h1
  exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous

/-- Pointwise bounds on `F₁/D`, `F₂/D`, and `F₃` from `L^∞` bounds on `(B, I, V)`. -/
theorem ovtF_abs_bounds {D a γ θ α M_B M_I M_V : ℝ} (hD : 0 < D)
    {B I V : ℝ → ℝ} (hB_bd : ∀ x : ℝ, |B x| ≤ M_B) (hI_bd : ∀ x : ℝ, |I x| ≤ M_I)
    (hV_bd : ∀ x : ℝ, |V x| ≤ M_V) (t : ℝ) :
    |ovtF1 α (B t) (I t) (V t) / D| ≤
      ((|α| + 1) * M_B + M_B ^ 2 + M_B * M_I + M_B * M_V + M_I + M_V) / D ∧
    |ovtF2 a α (B t) (I t) (V t) / D| ≤
      ((|α| + |a|) * M_I + (1 + M_B) * M_V) / D ∧
    |ovtF3 γ θ α (I t) (V t)| ≤ (|α| + |γ|) * M_V + |θ| * M_I := by
  have hM_B : 0 ≤ M_B := (abs_nonneg (B 0)).trans (hB_bd 0)
  have hb1 : |ovtF1 α (B t) (I t) (V t) / D| ≤
      ((|α| + 1) * M_B + M_B ^ 2 + M_B * M_I + M_B * M_V + M_I + M_V) / D := by
    rw [ovtF1_def, ovtSmallF1_def, abs_div, abs_of_pos hD]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have h1 : |α * B t| ≤ |α| * M_B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB_bd t) (abs_nonneg _)
    have h2 : |B t ^ 2| ≤ M_B ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_bd t) 2
    have h3 : |B t * I t| ≤ M_B * M_I := by
      rw [abs_mul]; exact mul_le_mul (hB_bd t) (hI_bd t) (abs_nonneg _) hM_B
    have h4 : |B t * V t| ≤ M_B * M_V := by
      rw [abs_mul]; exact mul_le_mul (hB_bd t) (hV_bd t) (abs_nonneg _) hM_B
    have h5 := abs_add_le (α * B t) (-B t + B t ^ 2 - B t * I t - B t * V t + I t + V t)
    have h6 := abs_add_le (-B t + B t ^ 2 - B t * I t - B t * V t + I t) (V t)
    have h7 := abs_add_le (-B t + B t ^ 2 - B t * I t - B t * V t) (I t)
    have h8 := abs_sub (-B t + B t ^ 2 - B t * I t) (B t * V t)
    have h9 := abs_sub (-B t + B t ^ 2) (B t * I t)
    have h10 := abs_add_le (-B t) (B t ^ 2)
    rw [abs_neg] at h10
    linarith [hB_bd t, hI_bd t, hV_bd t]
  have hb2 : |ovtF2 a α (B t) (I t) (V t) / D| ≤
      ((|α| + |a|) * M_I + (1 + M_B) * M_V) / D := by
    rw [ovtF2_def, ovtSmallF2_def, abs_div, abs_of_pos hD]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have h1 : |α * I t| ≤ |α| * M_I := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hI_bd t) (abs_nonneg _)
    have h2 : |-a * I t| ≤ |a| * M_I := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hI_bd t) (abs_nonneg _)
    have h3 : |(1 - B t) * V t| ≤ (1 + M_B) * M_V := by
      rw [abs_mul]
      have h1B : |1 - B t| ≤ 1 + M_B :=
        (abs_sub 1 (B t)).trans (by rw [abs_one]; linarith [hB_bd t])
      exact mul_le_mul h1B (hV_bd t) (abs_nonneg _) (by positivity)
    have h4 := abs_add_le (α * I t) (-a * I t + (1 - B t) * V t)
    have h5 := abs_add_le (-a * I t) ((1 - B t) * V t)
    linarith
  have hb3 : |ovtF3 γ θ α (I t) (V t)| ≤ (|α| + |γ|) * M_V + |θ| * M_I := by
    rw [ovtF3_def, ovtSmallF3_def]
    have h1 : |α * V t| ≤ |α| * M_V := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV_bd t) (abs_nonneg _)
    have h2 : |θ * I t| ≤ |θ| * M_I := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hI_bd t) (abs_nonneg _)
    have h3 : |γ * V t| ≤ |γ| * M_V := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV_bd t) (abs_nonneg _)
    have h4 := abs_add_le (α * V t) (θ * I t - γ * V t)
    have h5 := abs_sub (θ * I t) (γ * V t)
    linarith
  exact ⟨hb1, hb2, hb3⟩

private lemma ovtF_continuous_of_continuous {D a γ θ α : ℝ} {B I V : ℝ → ℝ}
    (hcB : Continuous B) (hcI : Continuous I) (hcV : Continuous V) :
    Continuous (fun t ↦ ovtF1 α (B t) (I t) (V t) / D) ∧
    Continuous (fun t ↦ ovtF2 a α (B t) (I t) (V t) / D) ∧
    Continuous (fun t ↦ ovtF3 γ θ α (I t) (V t)) := by
  have hc1 : Continuous fun t ↦ ovtF1 α (B t) (I t) (V t) / D := by
    have heq : (fun t ↦ ovtF1 α (B t) (I t) (V t) / D) = fun t ↦
        (α * B t + (-B t + B t ^ 2 - B t * I t - B t * V t + I t + V t)) / D := by
      ext t; rw [ovtF1_def, ovtSmallF1_def]
    rw [heq]
    exact ((continuous_const.mul hcB).add (((((hcB.neg.add (hcB.pow 2)).sub (hcB.mul hcI)).sub
      (hcB.mul hcV)).add hcI).add hcV)).div_const D
  have hc2 : Continuous fun t ↦ ovtF2 a α (B t) (I t) (V t) / D := by
    have heq : (fun t ↦ ovtF2 a α (B t) (I t) (V t) / D) = fun t ↦
        (α * I t + (-a * I t + (1 - B t) * V t)) / D := by
      ext t; rw [ovtF2_def, ovtSmallF2_def]
    rw [heq]
    exact ((continuous_const.mul hcI).add ((continuous_const.mul hcI).add
      ((continuous_const.sub hcB).mul hcV))).div_const D
  have hc3 : Continuous fun t ↦ ovtF3 γ θ α (I t) (V t) := by
    have heq : (fun t ↦ ovtF3 γ θ α (I t) (V t)) = fun t ↦
        α * V t + (θ * I t - γ * V t) := by
      ext t; rw [ovtF3_def, ovtSmallF3_def]
    rw [heq]
    exact (continuous_const.mul hcV).add ((continuous_const.mul hcI).sub (continuous_const.mul hcV))
  exact ⟨hc1, hc2, hc3⟩

/-- Whole-line Green's kernel representation for any bounded `C²` solution of `\eqref{ODE_B}`. -/
theorem bounded_ode_eq_driftResolvent {D a γ θ c α : ℝ} (hD : 0 < D) (hα : 0 < α)
    {B I V : ℝ → ℝ} (hode : IsTravellingWaveOde D a γ θ c B I V)
    {M_B M_I M_V : ℝ} (hB_bd : ∀ x : ℝ, |B x| ≤ M_B) (hI_bd : ∀ x : ℝ, |I x| ≤ M_I)
    (hV_bd : ∀ x : ℝ, |V x| ≤ M_V) :
    (∀ x : ℝ, B x = ODE.driftResolvent (-c / D) (α / D)
      (fun t ↦ ovtF1 α (B t) (I t) (V t) / D) x) ∧
    (∀ x : ℝ, I x = ODE.driftResolvent (-c / D) (α / D)
      (fun t ↦ ovtF2 a α (B t) (I t) (V t) / D) x) ∧
    (∀ x : ℝ, V x = ODE.driftResolvent (-c) α
      (fun t ↦ ovtF3 γ θ α (I t) (V t)) x) := by
  rw [isTravellingWaveOde_def] at hode
  obtain ⟨hBcd, hIcd, hVcd, heq⟩ := hode
  obtain ⟨hdB1, hdB2⟩ := deriv2_differentiable_of_contDiff2 hBcd
  obtain ⟨hdI1, hdI2⟩ := deriv2_differentiable_of_contDiff2 hIcd
  obtain ⟨hdV1, hdV2⟩ := deriv2_differentiable_of_contDiff2 hVcd
  obtain ⟨hc1, hc2, hc3⟩ := ovtF_continuous_of_continuous (D := D) (a := a) (γ := γ) (θ := θ)
    (α := α) hdB1.continuous hdI1.continuous hdV1.continuous
  have hM_B : 0 ≤ M_B := (abs_nonneg (B 0)).trans (hB_bd 0)
  have hM_I : 0 ≤ M_I := (abs_nonneg (I 0)).trans (hI_bd 0)
  have hM_V : 0 ≤ M_V := (abs_nonneg (V 0)).trans (hV_bd 0)
  set K₁ : ℝ := ((|α| + 1) * M_B + M_B ^ 2 + M_B * M_I + M_B * M_V + M_I + M_V) / D
  set K₂ : ℝ := ((|α| + |a|) * M_I + (1 + M_B) * M_V) / D
  set K₃ : ℝ := (|α| + |γ|) * M_V + |θ| * M_I
  have hb := fun t ↦ ovtF_abs_bounds (a := a) (γ := γ) (θ := θ) (α := α) hD hB_bd hI_bd hV_bd t
  let bcf1 : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ ovtF1 α (B t) (I t) (V t) / D) hc1 K₁ fun t ↦ by
      rw [Real.norm_eq_abs]; exact (hb t).1
  let bcf2 : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ ovtF2 a α (B t) (I t) (V t) / D) hc2 K₂ fun t ↦ by
      rw [Real.norm_eq_abs]; exact (hb t).2.1
  let bcf3 : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ ovtF3 γ θ α (I t) (V t)) hc3 K₃ fun t ↦ by
      rw [Real.norm_eq_abs]; exact (hb t).2.2
  have hαD : 0 < α / D := div_pos hα hD
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hres := ODE.eq_driftResolventBCF_of_ode hαD bcf1 (bddAbove_abs_of_le hB_bd) hdB1 hdB2
      (fun y ↦ by
        rw [ODE.driftEllipticOp_apply]
        have hode_y := (heq y).1
        change -deriv (deriv B) y - (-c / D) * deriv B y + (α / D) * B y =
          ovtF1 α (B y) (I y) (V y) / D
        rw [ovtF1_def]; field_simp [hD.ne']; linarith) x
    simpa [ODE.driftResolventBCF_apply, bcf1] using hres
  · have hres := ODE.eq_driftResolventBCF_of_ode hαD bcf2 (bddAbove_abs_of_le hI_bd) hdI1 hdI2
      (fun y ↦ by
        rw [ODE.driftEllipticOp_apply]
        have hode_y := (heq y).2.1
        change -deriv (deriv I) y - (-c / D) * deriv I y + (α / D) * I y =
          ovtF2 a α (B y) (I y) (V y) / D
        rw [ovtF2_def]; field_simp [hD.ne']; linarith) x
    simpa [ODE.driftResolventBCF_apply, bcf2] using hres
  · have hres := ODE.eq_driftResolventBCF_of_ode hα bcf3 (bddAbove_abs_of_le hV_bd) hdV1 hdV2
      (fun y ↦ by
        rw [ODE.driftEllipticOp_apply]
        have hode_y := (heq y).2.2
        change -deriv (deriv V) y - (-c) * deriv V y + α * V y = ovtF3 γ θ α (I y) (V y)
        rw [ovtF3_def]; linarith) x
    simpa [ODE.driftResolventBCF_apply, bcf3] using hres

/-- Uniform `C¹` derivative bounds for any bounded `C²` solution of `\eqref{ODE_B}`. -/
theorem abs_deriv_le_of_bounded_ode {D a γ θ c : ℝ} (hD : 0 < D)
    {B I V : ℝ → ℝ} (hode : IsTravellingWaveOde D a γ θ c B I V)
    {M_B M_I M_V : ℝ} (hB_bd : ∀ x : ℝ, |B x| ≤ M_B) (hI_bd : ∀ x : ℝ, |I x| ≤ M_I)
    (hV_bd : ∀ x : ℝ, |V x| ≤ M_V) :
    let K₁ : ℝ := ((1 + 1) * M_B + M_B ^ 2 + M_B * M_I + M_B * M_V + M_I + M_V) / D
    let K₂ : ℝ := ((1 + |a|) * M_I + (1 + M_B) * M_V) / D
    let K₃ : ℝ := (1 + |γ|) * M_V + |θ| * M_I
    (∀ x : ℝ, |deriv B x| ≤ (2 / ODE.driftGap (-c / D) (1 / D)) * K₁) ∧
    (∀ x : ℝ, |deriv I x| ≤ (2 / ODE.driftGap (-c / D) (1 / D)) * K₂) ∧
    (∀ x : ℝ, |deriv V x| ≤ (2 / ODE.driftGap (-c) 1) * K₃) := by
  intro K₁ K₂ K₃
  have hres := bounded_ode_eq_driftResolvent hD zero_lt_one hode hB_bd hI_bd hV_bd
  have hode' := hode
  rw [isTravellingWaveOde_def] at hode'
  obtain ⟨hBcd, hIcd, hVcd, _⟩ := hode'
  obtain ⟨hc1, hc2, hc3⟩ := ovtF_continuous_of_continuous (D := D) (a := a) (γ := γ) (θ := θ)
    (α := 1) (deriv2_differentiable_of_contDiff2 hBcd).1.continuous
    (deriv2_differentiable_of_contDiff2 hIcd).1.continuous
    (deriv2_differentiable_of_contDiff2 hVcd).1.continuous
  have hb := fun t ↦ ovtF_abs_bounds (a := a) (γ := γ) (θ := θ) (α := 1) hD hB_bd hI_bd hV_bd t
  have hb1' : ∀ t : ℝ, |ovtF1 1 (B t) (I t) (V t) / D| ≤ K₁ := fun t ↦ by
    simpa [abs_one, K₁] using (hb t).1
  have hb2' : ∀ t : ℝ, |ovtF2 a 1 (B t) (I t) (V t) / D| ≤ K₂ := fun t ↦ by
    simpa [abs_one, K₂] using (hb t).2.1
  have hb3' : ∀ t : ℝ, |ovtF3 γ θ 1 (I t) (V t)| ≤ K₃ := fun t ↦ by
    simpa [abs_one, K₃] using (hb t).2.2
  have hB_eq : B = ODE.driftResolvent (-c / D) (1 / D)
      (fun t ↦ ovtF1 1 (B t) (I t) (V t) / D) := funext hres.1
  have hI_eq : I = ODE.driftResolvent (-c / D) (1 / D)
      (fun t ↦ ovtF2 a 1 (B t) (I t) (V t) / D) := funext hres.2.1
  have hV_eq : V = ODE.driftResolvent (-c) 1
      (fun t ↦ ovtF3 γ θ 1 (I t) (V t)) := funext hres.2.2
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hB_eq]
    exact ODE.abs_deriv_driftResolvent_le_of_bound (div_pos zero_lt_one hD) hc1 hb1' x
  · rw [hI_eq]
    exact ODE.abs_deriv_driftResolvent_le_of_bound (div_pos zero_lt_one hD) hc2 hb2' x
  · rw [hV_eq]
    exact ODE.abs_deriv_driftResolvent_le_of_bound zero_lt_one hc3 hb3' x

/-! ### 2. Weighted Integration by Parts and Vanishing for Small `B` -/

private lemma ibp_second_order_test {φ u : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hu : ContDiff ℝ 2 u)
    (A c R : ℝ) :
    ∫ x in -R..R, φ x * (c * deriv u x - A * deriv (deriv u) x) =
      (c * φ R * u R - A * φ R * deriv u R + A * deriv φ R * u R) -
        (c * φ (-R) * u (-R) - A * φ (-R) * deriv u (-R) + A * deriv φ (-R) * u (-R)) +
      ∫ x in -R..R, (-c * deriv φ x - A * deriv (deriv φ) x) * u x := by
  obtain ⟨hφ1, hφ2⟩ := deriv2_differentiable_of_contDiff2 hφ
  obtain ⟨hu1, hu2⟩ := deriv2_differentiable_of_contDiff2 hu
  have hc_φ : Continuous φ := hφ1.continuous
  have hc_φ' : Continuous (deriv φ) := hφ2.continuous
  have hc_φ'' : Continuous (deriv (deriv φ)) := continuous_deriv2_of_contDiff2 hφ
  have hc_u : Continuous u := hu1.continuous
  have hc_u' : Continuous (deriv u) := hu2.continuous
  have hc_u'' : Continuous (deriv (deriv u)) := continuous_deriv2_of_contDiff2 hu
  have h_ibp1 : ∫ x in -R..R, φ x * deriv u x =
      φ R * u R - φ (-R) * u (-R) - ∫ x in -R..R, deriv φ x * u x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hφ1 x).hasDerivAt) (fun x _ ↦ (hu1 x).hasDerivAt)
      (hc_φ'.intervalIntegrable _ _) (hc_u'.intervalIntegrable _ _)
  have h_ibp2 : ∫ x in -R..R, φ x * deriv (deriv u) x =
      φ R * deriv u R - φ (-R) * deriv u (-R) - ∫ x in -R..R, deriv φ x * deriv u x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hφ1 x).hasDerivAt) (fun x _ ↦ (hu2 x).hasDerivAt)
      (hc_φ'.intervalIntegrable _ _) (hc_u''.intervalIntegrable _ _)
  have h_ibp3 : ∫ x in -R..R, deriv φ x * deriv u x =
      deriv φ R * u R - deriv φ (-R) * u (-R) - ∫ x in -R..R, deriv (deriv φ) x * u x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hφ2 x).hasDerivAt) (fun x _ ↦ (hu1 x).hasDerivAt)
      (hc_φ''.intervalIntegrable _ _) (hc_u'.intervalIntegrable _ _)
  have hi1' : IntervalIntegrable (fun x ↦ c * (φ x * deriv u x)) volume (-R) R :=
    (continuous_const.mul (hc_φ.mul hc_u')).intervalIntegrable _ _
  have hi2' : IntervalIntegrable (fun x ↦ A * (φ x * deriv (deriv u) x)) volume (-R) R :=
    (continuous_const.mul (hc_φ.mul hc_u'')).intervalIntegrable _ _
  have hr1 : IntervalIntegrable (fun x ↦ -(c * (deriv φ x * u x))) volume (-R) R :=
    ((continuous_const.mul (hc_φ'.mul hc_u)).neg).intervalIntegrable _ _
  have hr2 : IntervalIntegrable (fun x ↦ A * (deriv (deriv φ) x * u x)) volume (-R) R :=
    (continuous_const.mul (hc_φ''.mul hc_u)).intervalIntegrable _ _
  have hsplit : (fun x ↦ φ x * (c * deriv u x - A * deriv (deriv u) x)) =
      fun x ↦ c * (φ x * deriv u x) - A * (φ x * deriv (deriv u) x) := by
    ext x; ring
  have hrhs_split : (fun x ↦ (-c * deriv φ x - A * deriv (deriv φ) x) * u x) =
      fun x ↦ -(c * (deriv φ x * u x)) - A * (deriv (deriv φ) x * u x) := by
    ext x; ring
  rw [hsplit, intervalIntegral.integral_sub hi1' hi2',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    h_ibp1, h_ibp2, h_ibp3, hrhs_split, intervalIntegral.integral_sub hr1 hr2,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

private lemma inv_driftBarrier_props {r : ℝ} (hr : 0 < r) :
    let φ : ℝ → ℝ := fun x ↦ (ODE.driftBarrier r x)⁻¹
    ContDiff ℝ 2 φ ∧
    (∀ x : ℝ, 0 < φ x) ∧
    (∀ x : ℝ, φ x ≤ ODE.expWeight r x) ∧
    (∀ x : ℝ, |deriv φ x| ≤ r * φ x) ∧
    (∀ x : ℝ, |deriv (deriv φ) x| ≤ r ^ 2 * φ x) := by
  intro φ
  set b := ODE.driftBarrier r
  have hb_pos : ∀ x : ℝ, 0 < b x := ODE.driftBarrier_pos r
  have hb_cd : ContDiff ℝ ⊤ b := ODE.contDiff_driftBarrier r
  have hφ_cd : ContDiff ℝ 2 φ :=
    (hb_cd.inv fun x ↦ (hb_pos x).ne').of_le (by simp)
  have hφ_pos : ∀ x : ℝ, 0 < φ x := fun x ↦ inv_pos.mpr (hb_pos x)
  have hφ_le_exp : ∀ x : ℝ, φ x ≤ ODE.expWeight r x := fun x ↦ by
    rw [ODE.expWeight_apply, show Real.exp (-r * |x|) = (Real.exp (r * |x|))⁻¹ from by
      rw [← Real.exp_neg, neg_mul]]
    refine inv_anti₀ (Real.exp_pos _) ?_
    change Real.exp (r * |x|) ≤ b x
    dsimp only [b]; rw [ODE.driftBarrier_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-r * x)]
    · rw [abs_of_nonpos hx, show r * -x = -r * x by ring]; linarith [Real.exp_pos (r * x)]
  have hb_d1 : ∀ x : ℝ, HasDerivAt b (r * Real.exp (r * x) - r * Real.exp (-r * x)) x :=
    fun x ↦ by
      have hd := (ODE.differentiable_driftBarrier r x).hasDerivAt
      rwa [ODE.deriv_driftBarrier] at hd
  have hb_d2 : ∀ x : ℝ, HasDerivAt (fun y ↦ r * Real.exp (r * y) - r * Real.exp (-r * y))
      (r ^ 2 * b x) x := fun x ↦ by
    have hderiv_eq : (fun y ↦ r * Real.exp (r * y) - r * Real.exp (-r * y)) = deriv b :=
      funext fun y ↦ (ODE.deriv_driftBarrier r y).symm
    have hb2_diff := (deriv2_differentiable_of_contDiff2 (hb_cd.of_le (by simp))).2
    have h2 : HasDerivAt (deriv b) (r ^ 2 * b x) x := by
      have hd := (hb2_diff x).hasDerivAt
      rwa [ODE.deriv_deriv_driftBarrier] at hd
    rwa [← hderiv_eq] at h2
  have hφ_d1 : ∀ x : ℝ, HasDerivAt φ
      (-(r * Real.exp (r * x) - r * Real.exp (-r * x)) * φ x ^ 2) x := fun x ↦ by
    have h := (hb_d1 x).inv (hb_pos x).ne'
    refine h.congr_deriv ?_
    change -(r * Real.exp (r * x) - r * Real.exp (-r * x)) / b x ^ 2 =
      -(r * Real.exp (r * x) - r * Real.exp (-r * x)) * φ x ^ 2
    dsimp only [φ, b]
    ring
  have hφ_deriv1 : ∀ x : ℝ, |deriv φ x| ≤ r * φ x := fun x ↦ by
    rw [(hφ_d1 x).deriv, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos (hφ_pos x))]
    have hdiff : |r * Real.exp (r * x) - r * Real.exp (-r * x)| ≤ r * b x := by
      rw [show r * Real.exp (r * x) - r * Real.exp (-r * x) =
          r * (Real.exp (r * x) - Real.exp (-r * x)) from by ring, abs_mul, abs_of_pos hr]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      dsimp only [b]; rw [abs_sub_le_iff, ODE.driftBarrier_apply]
      constructor <;> linarith [Real.exp_pos (r * x), Real.exp_pos (-r * x)]
    calc
      |r * Real.exp (r * x) - r * Real.exp (-r * x)| * φ x ^ 2 ≤ (r * b x) * φ x ^ 2 :=
        mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
      _ = r * φ x := by
        dsimp only [φ, b]
        rw [sq, ← mul_assoc, mul_assoc r (ODE.driftBarrier r x),
          mul_inv_cancel₀ (ODE.driftBarrier_pos r x).ne', mul_one]
  have hφ_deriv2 : ∀ x : ℝ, |deriv (deriv φ) x| ≤ r ^ 2 * φ x := fun x ↦ by
    have hdeq : deriv φ = fun y ↦ -(r * Real.exp (r * y) - r * Real.exp (-r * y)) * φ y ^ 2 :=
      funext fun y ↦ (hφ_d1 y).deriv
    have h_sq_d : HasDerivAt (fun y ↦ φ y ^ 2) (2 * φ x * deriv φ x) x := by
      have hp := (hφ_d1 x).pow 2
      refine hp.congr_deriv ?_
      rw [(hφ_d1 x).deriv]
      simp [pow_one]
    have h_neg_d : HasDerivAt (fun y ↦ -(r * Real.exp (r * y) - r * Real.exp (-r * y)))
        (-(r ^ 2 * b x)) x := (hb_d2 x).fun_neg
    have h_prod := h_neg_d.mul h_sq_d
    have hd2 : HasDerivAt (deriv φ)
        (-r ^ 2 * b x * φ x ^ 2 +
          2 * (r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 3) x := by
      rw [hdeq]
      refine h_prod.congr_deriv ?_
      rw [(hφ_d1 x).deriv]
      ring
    rw [hd2.deriv]
    have hsq_b : (Real.exp (r * x) - Real.exp (-r * x)) ^ 2 ≤ b x ^ 2 := by
      dsimp only [b]; rw [ODE.driftBarrier_apply]
      nlinarith [Real.exp_pos (r * x), Real.exp_pos (-r * x)]
    have hscale : (r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 2 ≤ r ^ 2 := by
      calc
        (r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 2
            = r ^ 2 * ((Real.exp (r * x) - Real.exp (-r * x)) ^ 2 * φ x ^ 2) := by ring
        _ ≤ r ^ 2 * (b x ^ 2 * φ x ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_b (sq_nonneg _)) (sq_nonneg _)
        _ = r ^ 2 * 1 := by
          congr 1; dsimp only [φ, b]
          rw [← mul_pow, mul_inv_cancel₀ (ODE.driftBarrier_pos r x).ne', one_pow]
        _ = r ^ 2 := mul_one _
    have hident : -r ^ 2 * b x * φ x ^ 2 +
          2 * (r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 3 =
        φ x * (-r ^ 2 + 2 * ((r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 2)) := by
      have h1 : b x * φ x = 1 := mul_inv_cancel₀ (hb_pos x).ne'
      calc
        -r ^ 2 * b x * φ x ^ 2 +
            2 * (r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 3
            = -r ^ 2 * (b x * φ x) * φ x +
                φ x * (2 * ((r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 2)) := by
              ring
        _ = φ x * (-r ^ 2 +
              2 * ((r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 2)) := by
          rw [h1]; ring
    rw [hident, abs_mul, abs_of_pos (hφ_pos x)]
    have hmid : |-r ^ 2 + 2 * ((r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 2)| ≤
        r ^ 2 := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (r * Real.exp (r * x) - r * Real.exp (-r * x)), sq_nonneg (φ x)]
      · linarith
    calc
      φ x * |-r ^ 2 + 2 * ((r * Real.exp (r * x) - r * Real.exp (-r * x)) ^ 2 * φ x ^ 2)|
          ≤ φ x * r ^ 2 := mul_le_mul_of_nonneg_left hmid (hφ_pos x).le
      _ = r ^ 2 * φ x := mul_comm _ _
  exact ⟨hφ_cd, hφ_pos, hφ_le_exp, hφ_deriv1, hφ_deriv2⟩

private lemma integral_inv_driftBarrier_le {r A c : ℝ} (a₀ : ℝ) {M_u M_du M_g : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hc : 0 ≤ c)
    {u g : ℝ → ℝ} (hucd : ContDiff ℝ 2 u) (hcg : Continuous g)
    (hu_nn : ∀ x : ℝ, 0 ≤ u x) (hu_bd : ∀ x : ℝ, |u x| ≤ M_u)
    (hdu_bd : ∀ x : ℝ, |deriv u x| ≤ M_du) (hg_bd : ∀ x : ℝ, |g x| ≤ M_g)
    (hineq : ∀ x : ℝ, g x ≤ c * deriv u x - A * deriv (deriv u) x + a₀ * u x) :
    ∫ x : ℝ, (ODE.driftBarrier r x)⁻¹ * g x ≤
      (a₀ + c * r + A * r ^ 2) * ∫ x : ℝ, (ODE.driftBarrier r x)⁻¹ * u x := by
  set φ : ℝ → ℝ := fun x ↦ (ODE.driftBarrier r x)⁻¹
  obtain ⟨hφ_cd, hφ_pos, hφ_exp, hφ_d1, hφ_d2⟩ := inv_driftBarrier_props hr
  obtain ⟨hu1, hu2⟩ := deriv2_differentiable_of_contDiff2 hucd
  have hc_u : Continuous u := hu1.continuous
  have hc_u' : Continuous (deriv u) := hu2.continuous
  have hc_u'' : Continuous (deriv (deriv u)) := continuous_deriv2_of_contDiff2 hucd
  have hc_φ : Continuous φ := (deriv2_differentiable_of_contDiff2 hφ_cd).1.continuous
  have hc_φ' : Continuous (deriv φ) := (deriv2_differentiable_of_contDiff2 hφ_cd).2.continuous
  have hc_φ'' : Continuous (deriv (deriv φ)) := continuous_deriv2_of_contDiff2 hφ_cd
  have hc_φg : Continuous fun x : ℝ ↦ φ x * g x := hc_φ.mul hcg
  have huφ_int : Integrable (fun x : ℝ ↦ φ x * u x) := by
    refine ((ODE.integrable_expWeight hr).const_mul M_u).mono'
      (hc_φ.mul hc_u).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hφ_pos x)]
    exact (mul_le_mul (hφ_exp x) (hu_bd x) (abs_nonneg _)
      (ODE.expWeight_nonneg r x)).trans_eq (mul_comm _ _)
  have hgφ_int : Integrable (fun x : ℝ ↦ φ x * g x) := by
    refine ((ODE.integrable_expWeight hr).const_mul M_g).mono'
      hc_φg.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hφ_pos x)]
    exact (mul_le_mul (hφ_exp x) (hg_bd x) (abs_nonneg _)
      (ODE.expWeight_nonneg r x)).trans_eq (mul_comm _ _)
  let G : ℝ → ℝ := fun x ↦ (a₀ * φ x - c * deriv φ x - A * deriv (deriv φ) x) * u x
  have hM_u : 0 ≤ M_u := (abs_nonneg (u 0)).trans (hu_bd 0)
  have hM_du : 0 ≤ M_du := (abs_nonneg (deriv u 0)).trans (hdu_bd 0)
  have hG_cont : Continuous G :=
    (((continuous_const.mul hc_φ).sub (continuous_const.mul hc_φ')).sub
      (continuous_const.mul hc_φ'')).mul hc_u
  have hG_int : Integrable G := by
    refine ((ODE.integrable_expWeight hr).const_mul
      ((|a₀| + |c| * r + |A| * r ^ 2) * M_u)).mono'
      hG_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [G]; rw [abs_mul]
    have hK_nn : 0 ≤ |a₀| + |c| * r + |A| * r ^ 2 := by positivity
    have hcoeff : |a₀ * φ x - c * deriv φ x - A * deriv (deriv φ) x| ≤
        (|a₀| + |c| * r + |A| * r ^ 2) * ODE.expWeight r x := by
      have h0 : |a₀ * φ x| ≤ |a₀| * φ x := by rw [abs_mul, abs_of_pos (hφ_pos x)]
      have h1 : |c * deriv φ x| ≤ |c| * (r * φ x) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ_d1 x) (abs_nonneg _)
      have h2 : |A * deriv (deriv φ) x| ≤ |A| * (r ^ 2 * φ x) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ_d2 x) (abs_nonneg _)
      have htri := (abs_sub (a₀ * φ x - c * deriv φ x) (A * deriv (deriv φ) x)).trans
        (add_le_add (abs_sub (a₀ * φ x) (c * deriv φ x)) le_rfl)
      calc
        |a₀ * φ x - c * deriv φ x - A * deriv (deriv φ) x|
            ≤ (|a₀| + |c| * r + |A| * r ^ 2) * φ x := by linarith
        _ ≤ (|a₀| + |c| * r + |A| * r ^ 2) * ODE.expWeight r x :=
          mul_le_mul_of_nonneg_left (hφ_exp x) hK_nn
    calc
      |a₀ * φ x - c * deriv φ x - A * deriv (deriv φ) x| * |u x|
          ≤ ((|a₀| + |c| * r + |A| * r ^ 2) * ODE.expWeight r x) * M_u :=
        mul_le_mul hcoeff (hu_bd x) (abs_nonneg _)
          (mul_nonneg hK_nn (ODE.expWeight_nonneg r x))
      _ = ((|a₀| + |c| * r + |A| * r ^ 2) * M_u) * ODE.expWeight r x := by ring
  let Bdy : ℝ → ℝ := fun R ↦
    (c * φ R * u R - A * φ R * deriv u R + A * deriv φ R * u R) -
      (c * φ (-R) * u (-R) - A * φ (-R) * deriv u (-R) + A * deriv φ (-R) * u (-R))
  have hBdy_t : Tendsto Bdy atTop (𝓝 0) := by
    set C₀ : ℝ := 2 * (c * M_u + A * M_du + A * r * M_u)
    have h0 : Tendsto (fun R : ℝ ↦ C₀ * Real.exp (-r * |R|)) atTop (𝓝 0) := by
      have habs : Tendsto (fun R : ℝ ↦ |R|) atTop atTop :=
        tendsto_abs_atTop_atTop.comp tendsto_id
      have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-r * |R|)) atTop (𝓝 0) := by
        have hcomp := Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (habs.const_mul_atTop hr))
        refine hcomp.congr fun R ↦ ?_
        simp [neg_mul]
      simpa using hexp.const_mul C₀
    have hbd : ∀ R : ℝ, |Bdy R| ≤ C₀ * Real.exp (-r * |R|) := fun R ↦ by
      have hterm : ∀ y : ℝ, |c * φ y * u y - A * φ y * deriv u y + A * deriv φ y * u y| ≤
          (c * M_u + A * M_du + A * r * M_u) * Real.exp (-r * |y|) := fun y ↦ by
        have h1 : |c * φ y * u y| ≤ (c * M_u) * φ y := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_pos (hφ_pos y)]
          exact (mul_le_mul_of_nonneg_left (hu_bd y) (mul_nonneg hc (hφ_pos y).le)).trans_eq
            (by ring)
        have h2 : |A * φ y * deriv u y| ≤ (A * M_du) * φ y := by
          rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos (hφ_pos y)]
          exact (mul_le_mul_of_nonneg_left (hdu_bd y) (mul_nonneg hA (hφ_pos y).le)).trans_eq
            (by ring)
        have h3 : |A * deriv φ y * u y| ≤ (A * r * M_u) * φ y := by
          rw [abs_mul, abs_mul, abs_of_nonneg hA]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hφ_d1 y) hA) (hu_bd y)
            (abs_nonneg _) (mul_nonneg hA (mul_nonneg hr.le (hφ_pos y).le))).trans_eq (by ring)
        have htri := (abs_add_le (c * φ y * u y - A * φ y * deriv u y)
          (A * deriv φ y * u y)).trans (add_le_add (abs_sub _ _) le_rfl)
        have hφ_y : φ y ≤ Real.exp (-r * |y|) := (hφ_exp y).trans_eq (ODE.expWeight_apply r y)
        have hcoef_nn : 0 ≤ c * M_u + A * M_du + A * r * M_u := by positivity
        have hmul := mul_le_mul_of_nonneg_left hφ_y hcoef_nn
        linarith
      have hr1 := hterm R
      have hr2 := hterm (-R)
      rw [abs_neg] at hr2
      exact (abs_sub _ _).trans (by dsimp only [C₀]; linarith)
    have h0_neg : Tendsto (fun R : ℝ ↦ -(C₀ * Real.exp (-r * |R|))) atTop (𝓝 0) := by
      simpa using h0.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0_neg h0
      (fun R ↦ by linarith [(abs_le.mp (hbd R)).1])
      (fun R ↦ (abs_le.mp (hbd R)).2)
  have hL_tend : Tendsto (fun R : ℝ ↦ ∫ x in -R..R, φ x * g x) atTop
      (𝓝 (∫ x : ℝ, φ x * g x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hgφ_int tendsto_neg_atTop_atBot tendsto_id
  have hR_tend : Tendsto (fun R : ℝ ↦ Bdy R + ∫ x in -R..R, G x) atTop (𝓝 (∫ x : ℝ, G x)) := by
    simpa using hBdy_t.add (MeasureTheory.intervalIntegral_tendsto_integral hG_int
      tendsto_neg_atTop_atBot tendsto_id)
  have h_ev_le : ∀ᶠ R in atTop, ∫ x in -R..R, φ x * g x ≤ Bdy R + ∫ x in -R..R, G x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h_ibp := ibp_second_order_test hφ_cd hucd A c R
    have hc2 : Continuous fun x : ℝ ↦
        φ x * (c * deriv u x - A * deriv (deriv u) x) + a₀ * (φ x * u x) :=
      (hc_φ.mul ((continuous_const.mul hc_u').sub (continuous_const.mul hc_u''))).add
        (continuous_const.mul (hc_φ.mul hc_u))
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
      (hc_φg.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R) fun x _ ↦ by
        have hmul := mul_le_mul_of_nonneg_left (hineq x) (hφ_pos x).le
        linarith
    have hi_a : IntervalIntegrable (fun x ↦ a₀ * (φ x * u x)) volume (-R) R :=
      (continuous_const.mul (hc_φ.mul hc_u)).intervalIntegrable _ _
    have hi_b : IntervalIntegrable
        (fun x ↦ φ x * (c * deriv u x - A * deriv (deriv u) x)) volume (-R) R :=
      (hc_φ.mul ((continuous_const.mul hc_u').sub (continuous_const.mul hc_u''))).intervalIntegrable
        _ _
    have hint_add : ∫ x in -R..R,
        (φ x * (c * deriv u x - A * deriv (deriv u) x) + a₀ * (φ x * u x)) =
        (∫ x in -R..R, φ x * (c * deriv u x - A * deriv (deriv u) x)) +
          a₀ * ∫ x in -R..R, φ x * u x := by
      rw [intervalIntegral.integral_add hi_b hi_a, intervalIntegral.integral_const_mul]
    have hG_add : Bdy R + ∫ x in -R..R, G x =
        (∫ x in -R..R, φ x * (c * deriv u x - A * deriv (deriv u) x)) +
          a₀ * ∫ x in -R..R, φ x * u x := by
      have h1 : G = fun x ↦ (-c * deriv φ x - A * deriv (deriv φ) x) * u x + a₀ * (φ x * u x) := by
        ext x; dsimp only [G]; ring
      have hi_g1 : IntervalIntegrable
          (fun x ↦ (-c * deriv φ x - A * deriv (deriv φ) x) * u x) volume (-R) R :=
        (((continuous_const.mul hc_φ').sub (continuous_const.mul hc_φ'')).mul
          hc_u).intervalIntegrable _ _
      rw [h1, intervalIntegral.integral_add hi_g1 hi_a, intervalIntegral.integral_const_mul]
      dsimp only [Bdy] at *; linarith [h_ibp]
    linarith [hint_mono, hint_add, hG_add]
  have h_int_le : ∫ x : ℝ, φ x * g x ≤ ∫ x : ℝ, G x :=
    le_of_tendsto_of_tendsto hL_tend hR_tend h_ev_le
  have hG_dom : ∫ x : ℝ, G x ≤ (a₀ + c * r + A * r ^ 2) * ∫ x : ℝ, φ x * u x := by
    rw [← integral_const_mul]
    refine integral_mono hG_int (huφ_int.const_mul _) fun x ↦ ?_
    have hc1 : -c * deriv φ x ≤ c * r * φ x := by
      have h := (abs_le.mp (hφ_d1 x)).1; nlinarith [hc]
    have hc2 : -A * deriv (deriv φ) x ≤ A * r ^ 2 * φ x := by
      have h := (abs_le.mp (hφ_d2 x)).1; nlinarith [hA]
    have hcoef : a₀ * φ x - c * deriv φ x - A * deriv (deriv φ) x ≤
        (a₀ + c * r + A * r ^ 2) * φ x := by linarith
    exact (mul_le_mul_of_nonneg_right hcoef (hu_nn x)).trans_eq (by ring)
  exact h_int_le.trans hG_dom

/-- Non-existence of small bounded nonnegative travelling-wave solutions: if `0 < c` and
`0 ≤ B ≤ (1 - a * γ / θ) / 2` everywhere, then `(B, I, V) ≡ (0, 0, 0)`. -/
theorem eq_zero_of_bounded_ode_of_le {D a γ θ c : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hc : 0 < c) {B I V : ℝ → ℝ}
    (hode : IsTravellingWaveOde D a γ θ c B I V)
    (hbdd_B : BddAbove (Set.range B)) (hbdd_I : BddAbove (Set.range I))
    (hbdd_V : BddAbove (Set.range V))
    (hnn : ∀ ξ : ℝ, 0 ≤ B ξ ∧ 0 ≤ I ξ ∧ 0 ≤ V ξ)
    (hle : ∀ ξ : ℝ, B ξ ≤ (1 - a * γ / θ) / 2) :
    ∀ ξ : ℝ, B ξ = 0 ∧ I ξ = 0 ∧ V ξ = 0 := by
  have hθ0 : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  set δ₀ : ℝ := (1 - a * γ / θ) / 2
  have hδ₀_lt : δ₀ < 1 := by
    have h1 : 0 < a * γ / θ := div_pos (mul_pos ha hγ) hθ0
    dsimp only [δ₀]; linarith
  have hgap : a * γ < θ * (1 - δ₀) := by
    have h1 : θ * (1 - δ₀) = (θ + a * γ) / 2 := by
      dsimp only [δ₀]; field_simp [hθ0.ne']; ring
    linarith
  have hp_cont : Continuous fun r : ℝ ↦ (a + c * r + D * r ^ 2) * (γ + c * r + r ^ 2) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).mul
      ((continuous_const.add (continuous_const.mul continuous_id)).add (continuous_id.pow 2))
  have hp_nhds : ∀ᶠ r in 𝓝 (0 : ℝ),
      (a + c * r + D * r ^ 2) * (γ + c * r + r ^ 2) < θ * (1 - δ₀) := by
    refine hp_cont.continuousAt.eventually (Iio_mem_nhds ?_)
    simpa using hgap
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hp_nhds
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hr_ineq : (a + c * r + D * r ^ 2) * (γ + c * r + r ^ 2) < θ * (1 - δ₀) := by
    apply hδ_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
    dsimp only [r]; exact half_lt_self hδ
  obtain ⟨M_B₀, hM_B₀⟩ := id hbdd_B
  obtain ⟨M_I₀, hM_I₀⟩ := id hbdd_I
  obtain ⟨M_V₀, hM_V₀⟩ := id hbdd_V
  have hB_abs : ∀ x : ℝ, |B x| ≤ max M_B₀ 0 := fun x ↦ by
    rw [abs_of_nonneg (hnn x).1]; exact (hM_B₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hI_abs : ∀ x : ℝ, |I x| ≤ max M_I₀ 0 := fun x ↦ by
    rw [abs_of_nonneg (hnn x).2.1]; exact (hM_I₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hV_abs : ∀ x : ℝ, |V x| ≤ max M_V₀ 0 := fun x ↦ by
    rw [abs_of_nonneg (hnn x).2.2]; exact (hM_V₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  obtain ⟨hdI_bd, hdV_bd⟩ := (abs_deriv_le_of_bounded_ode hD hode hB_abs hI_abs hV_abs).2
  have hode' := hode
  rw [isTravellingWaveOde_def] at hode'
  obtain ⟨hBcd, hIcd, hVcd, heq⟩ := hode'
  have hc_I : Continuous I := (deriv2_differentiable_of_contDiff2 hIcd).1.continuous
  have hc_V : Continuous V := (deriv2_differentiable_of_contDiff2 hVcd).1.continuous
  obtain ⟨_, hφ_pos, hφ_exp, _, _⟩ := inv_driftBarrier_props hr
  set φ : ℝ → ℝ := fun x ↦ (ODE.driftBarrier r x)⁻¹
  have hc_φ : Continuous φ :=
    (ODE.continuous_driftBarrier r).inv₀ fun x ↦ (ODE.driftBarrier_pos r x).ne'
  have hIφ_int : Integrable (fun x : ℝ ↦ φ x * I x) := by
    refine ((ODE.integrable_expWeight hr).const_mul (max M_I₀ 0)).mono'
      (hc_φ.mul hc_I).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hφ_pos x)]
    exact (mul_le_mul (hφ_exp x) (hI_abs x) (abs_nonneg _)
      (ODE.expWeight_nonneg r x)).trans_eq (mul_comm _ _)
  have hVφ_int : Integrable (fun x : ℝ ↦ φ x * V x) := by
    refine ((ODE.integrable_expWeight hr).const_mul (max M_V₀ 0)).mono'
      (hc_φ.mul hc_V).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hφ_pos x)]
    exact (mul_le_mul (hφ_exp x) (hV_abs x) (abs_nonneg _)
      (ODE.expWeight_nonneg r x)).trans_eq (mul_comm _ _)
  have hI_ineq : (1 - δ₀) * (∫ x : ℝ, φ x * V x) ≤
      (a + c * r + D * r ^ 2) * (∫ x : ℝ, φ x * I x) := by
    have hg_cont : Continuous fun x : ℝ ↦ (1 - δ₀) * V x := continuous_const.mul hc_V
    have hg_bd : ∀ x : ℝ, |(1 - δ₀) * V x| ≤ |1 - δ₀| * max M_V₀ 0 := fun x ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV_abs x) (abs_nonneg _)
    have hmain := integral_inv_driftBarrier_le a (r := r) (A := D) (c := c)
      hr hD.le hc.le hIcd hg_cont (fun x ↦ (hnn x).2.1) hI_abs hdI_bd hg_bd fun x ↦ by
        have hode_x := (heq x).2.1
        rw [ovtSmallF2_def] at hode_x
        have hBV : (1 - δ₀) * V x ≤ (1 - B x) * V x :=
          mul_le_mul_of_nonneg_right (by linarith [hle x]) (hnn x).2.2
        linarith
    have hpull : (fun x : ℝ ↦ φ x * ((1 - δ₀) * V x)) = fun x ↦ (1 - δ₀) * (φ x * V x) := by
      ext x; ring
    change ∫ x : ℝ, φ x * ((1 - δ₀) * V x) ≤ (a + c * r + D * r ^ 2) * ∫ x : ℝ, φ x * I x
      at hmain
    rw [hpull, integral_const_mul] at hmain
    exact hmain
  have hV_ineq : θ * (∫ x : ℝ, φ x * I x) ≤
      (γ + c * r + r ^ 2) * (∫ x : ℝ, φ x * V x) := by
    have hg_cont : Continuous fun x : ℝ ↦ θ * I x := continuous_const.mul hc_I
    have hg_bd : ∀ x : ℝ, |θ * I x| ≤ θ * max M_I₀ 0 := fun x ↦ by
      rw [abs_mul, abs_of_pos hθ0]; exact mul_le_mul_of_nonneg_left (hI_abs x) hθ0.le
    have hmain := integral_inv_driftBarrier_le γ (r := r) (A := 1) (c := c)
      hr zero_le_one hc.le hVcd hg_cont (fun x ↦ (hnn x).2.2) hV_abs hdV_bd hg_bd fun x ↦ by
        have hode_x := (heq x).2.2
        rw [ovtSmallF3_def] at hode_x
        linarith
    have hpull : (fun x : ℝ ↦ φ x * (θ * I x)) = fun x ↦ θ * (φ x * I x) := by
      ext x; ring
    change ∫ x : ℝ, φ x * (θ * I x) ≤ (γ + c * r + 1 * r ^ 2) * ∫ x : ℝ, φ x * V x at hmain
    rw [hpull, integral_const_mul] at hmain
    simpa [one_mul] using hmain
  set J_I := ∫ x : ℝ, φ x * I x
  set J_V := ∫ x : ℝ, φ x * V x
  have hJI_nn : 0 ≤ J_I := integral_nonneg fun x ↦ mul_nonneg (hφ_pos x).le (hnn x).2.1
  have hJV_nn : 0 ≤ J_V := integral_nonneg fun x ↦ mul_nonneg (hφ_pos x).le (hnn x).2.2
  have hJV_zero : J_V = 0 := by
    have hmul : θ * (1 - δ₀) * J_V ≤ (a + c * r + D * r ^ 2) * (γ + c * r + r ^ 2) * J_V := by
      calc
        θ * (1 - δ₀) * J_V = θ * ((1 - δ₀) * J_V) := by ring
        _ ≤ θ * ((a + c * r + D * r ^ 2) * J_I) := mul_le_mul_of_nonneg_left hI_ineq hθ0.le
        _ = (a + c * r + D * r ^ 2) * (θ * J_I) := by ring
        _ ≤ (a + c * r + D * r ^ 2) * ((γ + c * r + r ^ 2) * J_V) :=
          mul_le_mul_of_nonneg_left hV_ineq (by positivity)
        _ = _ := by ring
    nlinarith
  have hJI_zero : J_I = 0 := by
    have hle0 : θ * J_I ≤ 0 := by
      have h := hV_ineq
      rw [hJV_zero, mul_zero] at h
      exact h
    nlinarith [hθ0, hJI_nn]
  have hV_zero : ∀ ξ : ℝ, V ξ = 0 := by
    have hae : (fun x : ℝ ↦ φ x * V x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hφ_pos x).le (hnn x).2.2)
        hVφ_int).mp hJV_zero
    have heq0 : (fun x : ℝ ↦ φ x * V x) = 0 :=
      MeasureTheory.Measure.eq_of_ae_eq hae (hc_φ.mul hc_V) continuous_zero
    intro ξ
    have hpt : φ ξ * V ξ = 0 := congr_fun heq0 ξ
    exact (mul_eq_zero.mp hpt).resolve_left (hφ_pos ξ).ne'
  have hI_zero : ∀ ξ : ℝ, I ξ = 0 := by
    have hae : (fun x : ℝ ↦ φ x * I x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hφ_pos x).le (hnn x).2.1)
        hIφ_int).mp hJI_zero
    have heq0 : (fun x : ℝ ↦ φ x * I x) = 0 :=
      MeasureTheory.Measure.eq_of_ae_eq hae (hc_φ.mul hc_I) continuous_zero
    intro ξ
    have hpt : φ ξ * I ξ = 0 := congr_fun heq0 ξ
    exact (mul_eq_zero.mp hpt).resolve_left (hφ_pos ξ).ne'
  have hB_zero : ∀ ξ : ℝ, B ξ = 0 := by
    obtain ⟨hdB1, hdB2⟩ := deriv2_differentiable_of_contDiff2 hBcd
    have hle0 : ∀ ξ : ℝ, B ξ ≤ 0 := ODE.nonpos_of_bddAbove_of_driftEllipticOp_nonpos
      (div_pos (sub_pos.mpr hδ₀_lt) hD) hbdd_B hdB1 hdB2 fun x hxpos ↦ by
        rw [ODE.driftEllipticOp_apply]
        have hode_x := (heq x).1
        rw [ovtSmallF1_def, hI_zero x, hV_zero x] at hode_x
        have hlin : -D * deriv (deriv B) x + c * deriv B x + (1 - δ₀) * B x =
            B x * (B x - δ₀) := by linarith
        have hnonpos : B x * (B x - δ₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hxpos.le (sub_nonpos.mpr (hle x))
        have hdiv : (-D * deriv (deriv B) x + c * deriv B x + (1 - δ₀) * B x) / D =
            -deriv (deriv B) x - (-c / D) * deriv B x + ((1 - δ₀) / D) * B x := by
          field_simp [hD.ne']; ring
        rw [← hdiv, hlin]
        exact div_nonpos_of_nonpos_of_nonneg hnonpos hD.le
    exact fun ξ ↦ le_antisymm (hle0 ξ) (hnn ξ).1
  exact fun ξ ↦ ⟨hB_zero ξ, hI_zero ξ, hV_zero ξ⟩

end Papers.arxiv_2601_02568
