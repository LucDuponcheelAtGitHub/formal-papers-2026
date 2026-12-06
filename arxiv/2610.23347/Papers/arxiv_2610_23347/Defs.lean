module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Section 2: The Construction and the One-Parameter Input

Formalization of Section 2 (`\label{sec:construction}`) of Carles Rovira,
*"Uniform transport processes and the Brownian sheet: the one-parameter rate of convergence is
preserved"* (`arXiv:2610.23347`):

1. **Brownian sheet carrier (`IsBrownianSheet`)**: two-parameter centered Gaussian process
   `W : ℝ≥0 × ℝ≥0 → Ω → ℝ` with covariance `cov[W (s₁, t₁), W (s₂, t₂); P] = min s₁ s₂ * min t₁ t₂`,
   measurable coordinates, continuous sample paths, and vanishing boundary values along
   `{0} × ℝ≥0` and `ℝ≥0 × {0}`, together with horizontal (`horizIncrementSheet`) and vertical
   (`vertIncrementSheet`) rescaled rectangular increment invariance.
2. **Vertical strip decomposition (`stripCount`, `stripGridPoint`, `stripIncrement`,
   `rescaledStripBM`)**: for `λ > 0` and `L = ⌊n^λ⌋₊`, the strip increments
   `W_k(t) = W(k / n^λ, t) - W((k - 1) / n^λ, t)` sum to `W(l / n^λ, t) = ∑_{k=1}^l W_k(t)`,
   and the rescaled strip processes `\wt W_k(t) = n^{λ / 2} W_k(t)` (`1 ≤ k ≤ L`) are independent
   standard Brownian motions (`IsBrownianReal`, `iIndepFun`) with covariance
   `𝔼[\wt W_k(t) \wt W_{k'}(t')] = min t t' * δ_{k, k'}`.
3. **One-parameter Gorostiza–Griego rate (`oneParamRate`)**: `r_n = n^{-1/2} (log n)^{5/2}` and
   Equation `(1)` (`\label{eq:rn-bound}`: `r_n ≥ n^{-1}` for all `n ≥ 3`).
4. **Uniform transport process (`uniformTransportProcess`)**:
   `X_n(t) = n (-1)^A ∫_0^t (-1)^{N(n^2 r)} dr = (1/n) (-1)^A ∫_0^{n^2 t} (-1)^{N(u)} du`,
   with deterministic speed-`n` Lipschitz and amplitude bounds `|X_n(t) - X_n(t')| ≤ n |t - t'|`
   and `|X_n(t)| ≤ n` on `[0, 1]`.
5. **One-parameter input hypotheses `(H1)–(H3)` (`IsOneParamTransportApprox`) and two-parameter
   linearly interpolated approximation (`sheetApprox`)**: strip errors
   `D_k = \wt W_k^{(n)} - \wt W_k`, rescaled strip approximations
   `W_k^{(n)}(t) = n^{-λ / 2} \wt W_k^{(n)}(t)`, boundary partial sums
   `W_n(l / n^λ, t) = ∑_{k=1}^l W_k^{(n)}(t)`, and piecewise linear interpolation `W_n(s, t)` in
   `s ∈ [0, 1]`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_23347

/-! ### 1. Brownian sheet carrier and rectangular increment invariance -/

/-- A two-parameter stochastic process `W : ℝ≥0 × ℝ≥0 → Ω → ℝ` is a **Brownian sheet** under `P`
if it is a centered Gaussian process with covariance
`cov[W (s₁, t₁), W (s₂, t₂); P] = min s₁ s₂ * min t₁ t₂`, measurable coordinates, continuous
sample paths, and vanishing values on the coordinate axes `{0} × ℝ≥0` and `ℝ≥0 × {0}`. -/
structure IsBrownianSheet {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop where
  isGaussianProcess : IsGaussianProcess W P
  measurable : ∀ p : ℝ≥0 × ℝ≥0, Measurable (W p)
  integral_eval : ∀ p : ℝ≥0 × ℝ≥0, P[W p] = 0
  covariance_eval : ∀ p q : ℝ≥0 × ℝ≥0,
    cov[W p, W q; P] = (min p.1 q.1 : ℝ) * (min p.2 q.2 : ℝ)
  continuous : ∀ ω, Continuous (W · ω)
  zero_left : ∀ t ω, W (0, t) ω = 0
  zero_right : ∀ s ω, W (s, 0) ω = 0

section SheetAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Every Brownian sheet lives on a probability space. -/
theorem IsBrownianSheet.isProbabilityMeasure {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) : IsProbabilityMeasure P :=
  hW.isGaussianProcess.isProbabilityMeasure

/-- Coordinate evaluation of a Brownian sheet is almost-everywhere measurable. -/
theorem IsBrownianSheet.aemeasurable {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (p : ℝ≥0 × ℝ≥0) : AEMeasurable (W p) P :=
  (hW.measurable p).aemeasurable

/-- Coordinate evaluation of a Brownian sheet is integrable. -/
theorem IsBrownianSheet.integrable_eval {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (p : ℝ≥0 × ℝ≥0) : Integrable (W p) P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval p).integrable

/-- Coordinate evaluation of a Brownian sheet belongs to `L^2(P)`. -/
theorem IsBrownianSheet.memLp_two_eval {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (p : ℝ≥0 × ℝ≥0) : MemLp (W p) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval p).memLp_two

/-- Variance of a Brownian sheet at `(s, t)` equals `s * t`. -/
theorem IsBrownianSheet.variance_eval {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (p : ℝ≥0 × ℝ≥0) :
    Var[W p; P] = (p.1 : ℝ) * (p.2 : ℝ) := by
  rw [← covariance_self (hW.aemeasurable p), hW.covariance_eval p p, min_self, min_self]

/-- Second-moment identity `𝔼[W(p) W(q)] = min p.1 q.1 * min p.2 q.2` for a Brownian sheet. -/
theorem IsBrownianSheet.integral_mul_eval {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (p q : ℝ≥0 × ℝ≥0) :
    ∫ ω, W p ω * W q ω ∂P = (min p.1 q.1 : ℝ) * (min p.2 q.2 : ℝ) := by
  have := hW.isProbabilityMeasure
  have hcov := covariance_eq_sub (hW.memLp_two_eval p) (hW.memLp_two_eval q)
  rw [hW.integral_eval p, zero_mul, sub_zero, hW.covariance_eval p q] at hcov
  exact hcov.symm

end SheetAPI

/-- Horizontal rescaled increment sheet
`B(ρ, t) = c^{-1/2} (W(s₀ + c ρ, t) - W(s₀, t))`, used in Section 4.2 (`\label{sec:proof}`,
line 323). -/
def horizIncrementSheet {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (s₀ c : ℝ≥0)
    (p : ℝ≥0 × ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt (c : ℝ))⁻¹ * (W (s₀ + c * p.1, p.2) ω - W (s₀, p.2) ω)

/-- Definitional expansion of `horizIncrementSheet`. -/
theorem horizIncrementSheet_def {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (s₀ c : ℝ≥0)
    (p : ℝ≥0 × ℝ≥0) (ω : Ω) :
    horizIncrementSheet W s₀ c p ω =
      (Real.sqrt (c : ℝ))⁻¹ * (W (s₀ + c * p.1, p.2) ω - W (s₀, p.2) ω) := by rfl

/-- Pointwise evaluation of `horizIncrementSheet`. -/
@[simp]
theorem horizIncrementSheet_apply {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (s₀ c : ℝ≥0)
    (p : ℝ≥0 × ℝ≥0) (ω : Ω) :
    horizIncrementSheet W s₀ c p ω =
      (Real.sqrt (c : ℝ))⁻¹ * (W (s₀ + c * p.1, p.2) ω - W (s₀, p.2) ω) := by rfl

/-- Vertical rescaled increment sheet
`B(s, ρ) = c^{-1/2} (W(s, t₀ + c ρ) - W(s, t₀))`, used in Section 4.3.2 (`\label{sec:proof}`,
line 418). -/
def vertIncrementSheet {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (t₀ c : ℝ≥0)
    (p : ℝ≥0 × ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt (c : ℝ))⁻¹ * (W (p.1, t₀ + c * p.2) ω - W (p.1, t₀) ω)

/-- Definitional expansion of `vertIncrementSheet`. -/
theorem vertIncrementSheet_def {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (t₀ c : ℝ≥0)
    (p : ℝ≥0 × ℝ≥0) (ω : Ω) :
    vertIncrementSheet W t₀ c p ω =
      (Real.sqrt (c : ℝ))⁻¹ * (W (p.1, t₀ + c * p.2) ω - W (p.1, t₀) ω) := by rfl

/-- Pointwise evaluation of `vertIncrementSheet`. -/
@[simp]
theorem vertIncrementSheet_apply {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (t₀ c : ℝ≥0)
    (p : ℝ≥0 × ℝ≥0) (ω : Ω) :
    vertIncrementSheet W t₀ c p ω =
      (Real.sqrt (c : ℝ))⁻¹ * (W (p.1, t₀ + c * p.2) ω - W (p.1, t₀) ω) := by rfl

private lemma min_add_mul_sub_cancel (s₀ c a b : ℝ≥0) :
    (min (s₀ + c * a) (s₀ + c * b) : ℝ) - (min (s₀ + c * a) s₀ : ℝ) -
      (min s₀ (s₀ + c * b) : ℝ) + (min s₀ s₀ : ℝ) = (c : ℝ) * (min a b : ℝ) := by
  have h1 : (min (s₀ + c * a) s₀ : ℝ≥0) = s₀ := min_eq_right le_self_add
  have h2 : (min s₀ (s₀ + c * b) : ℝ≥0) = s₀ := min_eq_left le_self_add
  have h3 : (min (s₀ + c * a) (s₀ + c * b) : ℝ≥0) = s₀ + c * min a b := by
    rw [← add_min, ← mul_min_of_nonneg _ _ zero_le]
  have h1' : (min (s₀ + c * a) s₀ : ℝ) = (s₀ : ℝ) := by exact_mod_cast h1
  have h2' : (min s₀ (s₀ + c * b) : ℝ) = (s₀ : ℝ) := by exact_mod_cast h2
  have h3' : (min (s₀ + c * a) (s₀ + c * b) : ℝ) = (s₀ : ℝ) + (c : ℝ) * (min a b : ℝ) := by
    exact_mod_cast h3
  rw [h1', h2', h3', min_self]
  ring

section IncrementSheets

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma IsBrownianSheet.covariance_const_mul_sub {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (a : ℝ) (p₁ p₂ q₁ q₂ : ℝ≥0 × ℝ≥0) :
    cov[fun ω ↦ a * (W p₁ ω - W p₂ ω), fun ω ↦ a * (W q₁ ω - W q₂ ω); P] =
      a * (a * ((min p₁.1 q₁.1 : ℝ) * (min p₁.2 q₁.2 : ℝ) -
        (min p₁.1 q₂.1 : ℝ) * (min p₁.2 q₂.2 : ℝ) -
        ((min p₂.1 q₁.1 : ℝ) * (min p₂.2 q₁.2 : ℝ) -
          (min p₂.1 q₂.1 : ℝ) * (min p₂.2 q₂.2 : ℝ)))) := by
  have := hW.isProbabilityMeasure
  change cov[fun ω ↦ a * ((W p₁ - W p₂) ω), fun ω ↦ a * ((W q₁ - W q₂) ω); P] = _
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_sub_left (hW.memLp_two_eval _) (hW.memLp_two_eval _)
      ((hW.memLp_two_eval _).sub (hW.memLp_two_eval _)),
    covariance_sub_right (hW.memLp_two_eval _) (hW.memLp_two_eval _) (hW.memLp_two_eval _),
    covariance_sub_right (hW.memLp_two_eval _) (hW.memLp_two_eval _) (hW.memLp_two_eval _),
    hW.covariance_eval, hW.covariance_eval, hW.covariance_eval, hW.covariance_eval]

/-- For any Brownian sheet `W`, horizontal anchor `s₀ : ℝ≥0`, and scale `c ≠ 0`,
`horizIncrementSheet W s₀ c` is again a Brownian sheet (Section 4.2, line 323). -/
theorem IsBrownianSheet.horizIncrementSheet {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (s₀ : ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) :
    IsBrownianSheet (horizIncrementSheet W s₀ c) P where
  isGaussianProcess := by
    refine hW.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
    classical
    refine ⟨{(s₀ + c * p.1, p.2), (s₀, p.2)},
      { toFun x := (Real.sqrt (c : ℝ))⁻¹ *
          (x ⟨(s₀ + c * p.1, p.2), by simp⟩ - x ⟨(s₀, p.2), by simp⟩)
        map_add' x y := by simp; ring
        map_smul' r x := by simp; ring },
      fun _ ↦ rfl⟩
  measurable p :=
    ((hW.measurable (s₀ + c * p.1, p.2)).sub (hW.measurable (s₀, p.2))).const_mul _
  integral_eval p := by
    change ∫ ω, (Real.sqrt (c : ℝ))⁻¹ * (W (s₀ + c * p.1, p.2) ω - W (s₀, p.2) ω) ∂P = 0
    rw [integral_const_mul, integral_sub (hW.integrable_eval _) (hW.integrable_eval _),
      hW.integral_eval, hW.integral_eval, sub_self, mul_zero]
  covariance_eval p q := by
    change cov[fun ω ↦ (Real.sqrt (c : ℝ))⁻¹ *
        (W (s₀ + c * p.1, p.2) ω - W (s₀, p.2) ω),
      fun ω ↦ (Real.sqrt (c : ℝ))⁻¹ *
        (W (s₀ + c * q.1, q.2) ω - W (s₀, q.2) ω); P] = _
    rw [hW.covariance_const_mul_sub (Real.sqrt (c : ℝ))⁻¹
      (s₀ + c * p.1, p.2) (s₀, p.2) (s₀ + c * q.1, q.2) (s₀, q.2)]
    have hmin := min_add_mul_sub_cancel s₀ c p.1 q.1
    have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    calc (Real.sqrt (c : ℝ))⁻¹ * ((Real.sqrt (c : ℝ))⁻¹ *
          ((min (s₀ + c * p.1) (s₀ + c * q.1) : ℝ) * (min p.2 q.2 : ℝ) -
            (min (s₀ + c * p.1) s₀ : ℝ) * (min p.2 q.2 : ℝ) -
            ((min s₀ (s₀ + c * q.1) : ℝ) * (min p.2 q.2 : ℝ) -
              (min s₀ s₀ : ℝ) * (min p.2 q.2 : ℝ))))
        = ((Real.sqrt (c : ℝ))⁻¹ * (Real.sqrt (c : ℝ))⁻¹) *
            (((min (s₀ + c * p.1) (s₀ + c * q.1) : ℝ) - (min (s₀ + c * p.1) s₀ : ℝ) -
              (min s₀ (s₀ + c * q.1) : ℝ) + (min s₀ s₀ : ℝ)) * (min p.2 q.2 : ℝ)) := by ring
      _ = ((c : ℝ)⁻¹ * (c : ℝ)) * ((min p.1 q.1 : ℝ) * (min p.2 q.2 : ℝ)) := by
          rw [hmin, ← mul_inv, Real.mul_self_sqrt hc_pos.le]
          ring
      _ = (min p.1 q.1 : ℝ) * (min p.2 q.2 : ℝ) := by
          rw [inv_mul_cancel₀ hc_pos.ne', one_mul]
  continuous ω := by
    have hcont := hW.continuous ω
    unfold Papers.arxiv_2610_23347.horizIncrementSheet
    fun_prop
  zero_left t ω := by
    simp
  zero_right s ω := by
    simp [hW.zero_right]

/-- For any Brownian sheet `W`, vertical anchor `t₀ : ℝ≥0`, and scale `c ≠ 0`,
`vertIncrementSheet W t₀ c` is again a Brownian sheet (Section 4.3.2, line 418). -/
theorem IsBrownianSheet.vertIncrementSheet {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (t₀ : ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) :
    IsBrownianSheet (vertIncrementSheet W t₀ c) P where
  isGaussianProcess := by
    refine hW.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
    classical
    refine ⟨{(p.1, t₀ + c * p.2), (p.1, t₀)},
      { toFun x := (Real.sqrt (c : ℝ))⁻¹ *
          (x ⟨(p.1, t₀ + c * p.2), by simp⟩ - x ⟨(p.1, t₀), by simp⟩)
        map_add' x y := by simp; ring
        map_smul' r x := by simp; ring },
      fun _ ↦ rfl⟩
  measurable p :=
    ((hW.measurable (p.1, t₀ + c * p.2)).sub (hW.measurable (p.1, t₀))).const_mul _
  integral_eval p := by
    change ∫ ω, (Real.sqrt (c : ℝ))⁻¹ * (W (p.1, t₀ + c * p.2) ω - W (p.1, t₀) ω) ∂P = 0
    rw [integral_const_mul, integral_sub (hW.integrable_eval _) (hW.integrable_eval _),
      hW.integral_eval, hW.integral_eval, sub_self, mul_zero]
  covariance_eval p q := by
    change cov[fun ω ↦ (Real.sqrt (c : ℝ))⁻¹ *
        (W (p.1, t₀ + c * p.2) ω - W (p.1, t₀) ω),
      fun ω ↦ (Real.sqrt (c : ℝ))⁻¹ *
        (W (q.1, t₀ + c * q.2) ω - W (q.1, t₀) ω); P] = _
    rw [hW.covariance_const_mul_sub (Real.sqrt (c : ℝ))⁻¹
      (p.1, t₀ + c * p.2) (p.1, t₀) (q.1, t₀ + c * q.2) (q.1, t₀)]
    have hmin := min_add_mul_sub_cancel t₀ c p.2 q.2
    have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    calc (Real.sqrt (c : ℝ))⁻¹ * ((Real.sqrt (c : ℝ))⁻¹ *
          ((min p.1 q.1 : ℝ) * (min (t₀ + c * p.2) (t₀ + c * q.2) : ℝ) -
            (min p.1 q.1 : ℝ) * (min (t₀ + c * p.2) t₀ : ℝ) -
            ((min p.1 q.1 : ℝ) * (min t₀ (t₀ + c * q.2) : ℝ) -
              (min p.1 q.1 : ℝ) * (min t₀ t₀ : ℝ))))
        = ((Real.sqrt (c : ℝ))⁻¹ * (Real.sqrt (c : ℝ))⁻¹) *
            ((min p.1 q.1 : ℝ) * ((min (t₀ + c * p.2) (t₀ + c * q.2) : ℝ) -
              (min (t₀ + c * p.2) t₀ : ℝ) - (min t₀ (t₀ + c * q.2) : ℝ) + (min t₀ t₀ : ℝ))) := by
          ring
      _ = ((c : ℝ)⁻¹ * (c : ℝ)) * ((min p.1 q.1 : ℝ) * (min p.2 q.2 : ℝ)) := by
          rw [hmin, ← mul_inv, Real.mul_self_sqrt hc_pos.le]
          ring
      _ = (min p.1 q.1 : ℝ) * (min p.2 q.2 : ℝ) := by
          rw [inv_mul_cancel₀ hc_pos.ne', one_mul]
  continuous ω := by
    have hcont := hW.continuous ω
    unfold Papers.arxiv_2610_23347.vertIncrementSheet
    fun_prop
  zero_left t ω := by
    simp [hW.zero_left]
  zero_right s ω := by
    simp

end IncrementSheets

/-! ### 2. Strip decomposition and independent rescaled strip Brownian motions -/

/-- Number of vertical strips `L = ⌊n^λ⌋₊` (Section 2, line 116). -/
def stripCount (lam : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ lam⌋₊

/-- Definitional expansion of `stripCount`. -/
theorem stripCount_def (lam : ℝ) (n : ℕ) :
    stripCount lam n = ⌊(n : ℝ) ^ lam⌋₊ := by rfl

/-- For `n ≥ 1`, `1 ≤ stripCount lam n` (`L ≥ 1`, Section 2, line 117). -/
theorem one_le_stripCount {lam : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : 0 ≤ lam) :
    1 ≤ stripCount lam n := by
  rw [stripCount_def, Nat.one_le_floor_iff]
  exact Real.one_le_rpow (by exact_mod_cast hn) hlam

/-- Upper bound `(stripCount lam n : ℝ) ≤ (n : ℝ) ^ lam`. -/
theorem stripCount_cast_le (lam : ℝ) (n : ℕ) :
    (stripCount lam n : ℝ) ≤ (n : ℝ) ^ lam :=
  Nat.floor_le (by positivity)

/-- Lower bound `(n : ℝ) ^ lam < (stripCount lam n : ℝ) + 1`. -/
theorem lt_stripCount_cast_add_one (lam : ℝ) (n : ℕ) :
    (n : ℝ) ^ lam < (stripCount lam n : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-- Strip boundary coordinate `k / n^λ` in `ℝ≥0` (Section 2, line 122). -/
def stripGridPoint (lam : ℝ) (n k : ℕ) : ℝ≥0 :=
  Real.toNNReal ((k : ℝ) / (n : ℝ) ^ lam)

/-- Definitional expansion of `stripGridPoint`. -/
theorem stripGridPoint_def (lam : ℝ) (n k : ℕ) :
    stripGridPoint lam n k = Real.toNNReal ((k : ℝ) / (n : ℝ) ^ lam) := by rfl

/-- Real coercion of `stripGridPoint lam n k`. -/
@[simp]
theorem coe_stripGridPoint (lam : ℝ) (n k : ℕ) :
    (stripGridPoint lam n k : ℝ) = (k : ℝ) / (n : ℝ) ^ lam :=
  Real.coe_toNNReal _ (by positivity)

/-- `stripGridPoint lam n 0 = 0`. -/
@[simp]
theorem stripGridPoint_zero (lam : ℝ) (n : ℕ) :
    stripGridPoint lam n 0 = 0 := by
  ext
  simp

/-- Monotonicity of `k ↦ stripGridPoint lam n k`. -/
theorem stripGridPoint_mono (lam : ℝ) (n : ℕ) :
    Monotone (stripGridPoint lam n) := by
  intro k₁ k₂ hk
  rw [← NNReal.coe_le_coe, coe_stripGridPoint, coe_stripGridPoint]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)

/-- Strip increment `W_k(t) = W(k / n^λ, t) - W((k - 1) / n^λ, t)` (Section 2, line 122). -/
def stripIncrement {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  W (stripGridPoint lam n k, t) ω - W (stripGridPoint lam n (k - 1), t) ω

/-- Definitional expansion of `stripIncrement`. -/
theorem stripIncrement_def {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ)
    (t : ℝ≥0) (ω : Ω) :
    stripIncrement W lam n k t ω =
      W (stripGridPoint lam n k, t) ω - W (stripGridPoint lam n (k - 1), t) ω := by rfl

/-- Pointwise evaluation of `stripIncrement`. -/
@[simp]
theorem stripIncrement_apply {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ)
    (t : ℝ≥0) (ω : Ω) :
    stripIncrement W lam n k t ω =
      W (stripGridPoint lam n k, t) ω - W (stripGridPoint lam n (k - 1), t) ω := by rfl

/-- Rescaled strip Brownian motion `\wt W_k(t) = n^{λ / 2} W_k(t)` (Section 2, line 125). -/
def rescaledStripBM {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (lam / 2) * stripIncrement W lam n k t ω

/-- Definitional expansion of `rescaledStripBM`. -/
theorem rescaledStripBM_def {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ)
    (t : ℝ≥0) (ω : Ω) :
    rescaledStripBM W lam n k t ω =
      (n : ℝ) ^ (lam / 2) * stripIncrement W lam n k t ω := by rfl

/-- Pointwise evaluation of `rescaledStripBM`. -/
@[simp]
theorem rescaledStripBM_apply {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ)
    (t : ℝ≥0) (ω : Ω) :
    rescaledStripBM W lam n k t ω =
      (n : ℝ) ^ (lam / 2) * stripIncrement W lam n k t ω := by rfl

section StripProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Telescoping sum identity `W(l / n^λ, t) = ∑_{k=1}^l W_k(t)` (Section 2, line 130). -/
theorem IsBrownianSheet.sum_stripIncrement_eq {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) (n l : ℕ) (t : ℝ≥0) (ω : Ω) :
    ∑ k ∈ Finset.Icc 1 l, stripIncrement W lam n k t ω =
      W (stripGridPoint lam n l, t) ω := by
  induction l with
  | zero =>
    simp [hW.zero_left]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp [stripIncrement_apply]

/-- Each rescaled strip process `\wt W_k` vanishes at `t = 0`. -/
theorem IsBrownianSheet.rescaledStripBM_zero {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) (n k : ℕ) (ω : Ω) :
    rescaledStripBM W lam n k 0 ω = 0 := by
  simp [hW.zero_right]

/-- Each rescaled strip process `\wt W_k` has measurable coordinates. -/
theorem IsBrownianSheet.measurable_rescaledStripBM {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) (n k : ℕ) (t : ℝ≥0) :
    Measurable (rescaledStripBM W lam n k t) :=
  ((hW.measurable (stripGridPoint lam n k, t)).sub
    (hW.measurable (stripGridPoint lam n (k - 1), t))).const_mul _

/-- Each rescaled strip process `\wt W_k` has continuous sample paths. -/
theorem IsBrownianSheet.continuous_rescaledStripBM {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) (n k : ℕ) (ω : Ω) :
    Continuous (rescaledStripBM W lam n k · ω) := by
  have hcont := hW.continuous ω
  unfold rescaledStripBM stripIncrement
  fun_prop

/-- The joint family `(k, t) ↦ \wt W_k(t)` is a Gaussian process. -/
theorem IsBrownianSheet.isGaussianProcess_rescaledStripBM {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) (n : ℕ) :
    IsGaussianProcess (fun (p : ℕ × ℝ≥0) ω ↦ rescaledStripBM W lam n p.1 p.2 ω) P := by
  refine hW.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
  classical
  let a : ℝ≥0 × ℝ≥0 := (stripGridPoint lam n p.1, p.2)
  let b : ℝ≥0 × ℝ≥0 := (stripGridPoint lam n (p.1 - 1), p.2)
  refine ⟨{a, b},
    { toFun x := (n : ℝ) ^ (lam / 2) * (x ⟨a, by simp⟩ - x ⟨b, by simp⟩)
      map_add' x y := by simp; ring
      map_smul' r x := by simp; ring },
    fun _ ↦ rfl⟩

/-- Each rescaled strip process `\wt W_k` is centered: `𝔼[\wt W_k(t)] = 0` (Section 2, line 128). -/
theorem IsBrownianSheet.integral_rescaledStripBM {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) (n k : ℕ) (t : ℝ≥0) :
    P[rescaledStripBM W lam n k t] = 0 := by
  change ∫ ω, (n : ℝ) ^ (lam / 2) *
    (W (stripGridPoint lam n k, t) ω - W (stripGridPoint lam n (k - 1), t) ω) ∂P = 0
  rw [integral_const_mul, integral_sub (hW.integrable_eval _) (hW.integrable_eval _),
    hW.integral_eval, hW.integral_eval, sub_self, mul_zero]

private lemma strip_overlap_eq (lam : ℝ) (n : ℕ)
    {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    (min (stripGridPoint lam n k) (stripGridPoint lam n k') : ℝ) -
      (min (stripGridPoint lam n k) (stripGridPoint lam n (k' - 1)) : ℝ) -
      (min (stripGridPoint lam n (k - 1)) (stripGridPoint lam n k') : ℝ) +
      (min (stripGridPoint lam n (k - 1)) (stripGridPoint lam n (k' - 1)) : ℝ) =
      if k = k' then ((n : ℝ) ^ lam)⁻¹ else 0 := by
  have hmono : Monotone fun j : ℕ ↦ (stripGridPoint lam n j : ℝ) :=
    fun j₁ j₂ hj ↦ NNReal.coe_le_coe.mpr (stripGridPoint_mono lam n hj)
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · have hne : k ≠ k' := hlt.ne
    have h1 : k ≤ k' - 1 := by omega
    have h2 : k - 1 ≤ k' - 1 := by omega
    have h3 : k - 1 ≤ k' := by omega
    simp only [hne, ↓reduceIte,
      min_eq_left (hmono hlt.le), min_eq_left (hmono h1),
      min_eq_left (hmono h3), min_eq_left (hmono h2)]
    ring
  · have h1 : k - 1 ≤ k := by omega
    simp only [↓reduceIte, min_self,
      min_eq_right (hmono h1), min_eq_left (hmono h1)]
    rw [coe_stripGridPoint, coe_stripGridPoint, Nat.cast_sub hk, Nat.cast_one]
    ring
  · have hne : k ≠ k' := hgt.ne'
    have h1 : k' ≤ k - 1 := by omega
    have h2 : k' - 1 ≤ k - 1 := by omega
    have h3 : k' - 1 ≤ k := by omega
    simp only [hne, ↓reduceIte,
      min_eq_right (hmono hgt.le), min_eq_right (hmono h3),
      min_eq_right (hmono h1), min_eq_right (hmono h2)]
    ring

/-- Covariance formula `cov[\wt W_k(t), \wt W_{k'}(t'); P] = (t ∧ t') 1_{k = k'}` (Section 2,
line 129). -/
theorem IsBrownianSheet.covariance_rescaledStripBM {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) {n : ℕ} (hn : 0 < n)
    {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') (t t' : ℝ≥0) :
    cov[rescaledStripBM W lam n k t, rescaledStripBM W lam n k' t'; P] =
      if k = k' then (min t t' : ℝ) else 0 := by
  change cov[fun ω ↦ (n : ℝ) ^ (lam / 2) *
      (W (stripGridPoint lam n k, t) ω - W (stripGridPoint lam n (k - 1), t) ω),
    fun ω ↦ (n : ℝ) ^ (lam / 2) *
      (W (stripGridPoint lam n k', t') ω - W (stripGridPoint lam n (k' - 1), t') ω); P] = _
  rw [hW.covariance_const_mul_sub ((n : ℝ) ^ (lam / 2))
    (stripGridPoint lam n k, t) (stripGridPoint lam n (k - 1), t)
    (stripGridPoint lam n k', t') (stripGridPoint lam n (k' - 1), t')]
  have hov := strip_overlap_eq lam n hk hk'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (lam / 2) * (n : ℝ) ^ (lam / 2) = (n : ℝ) ^ lam := by
    rw [← Real.rpow_add hn_pos, add_halves]
  have hfactor :
      (n : ℝ) ^ (lam / 2) * ((n : ℝ) ^ (lam / 2) *
        ((min (stripGridPoint lam n k) (stripGridPoint lam n k') : ℝ) * (min t t' : ℝ) -
          (min (stripGridPoint lam n k) (stripGridPoint lam n (k' - 1)) : ℝ) * (min t t' : ℝ) -
          ((min (stripGridPoint lam n (k - 1)) (stripGridPoint lam n k') : ℝ) * (min t t' : ℝ) -
            (min (stripGridPoint lam n (k - 1)) (stripGridPoint lam n (k' - 1)) : ℝ) *
              (min t t' : ℝ)))) =
      ((n : ℝ) ^ (lam / 2) * (n : ℝ) ^ (lam / 2)) *
        (((min (stripGridPoint lam n k) (stripGridPoint lam n k') : ℝ) -
          (min (stripGridPoint lam n k) (stripGridPoint lam n (k' - 1)) : ℝ) -
          (min (stripGridPoint lam n (k - 1)) (stripGridPoint lam n k') : ℝ) +
          (min (stripGridPoint lam n (k - 1)) (stripGridPoint lam n (k' - 1)) : ℝ)) *
            (min t t' : ℝ)) := by ring
  rw [hfactor, hpow, hov]
  split_ifs
  · rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos lam).ne', one_mul]
  · ring

/-- Each rescaled strip process `\wt W_k` (`k ≥ 1`) is a standard Brownian motion
(`IsBrownianReal`, Section 2, line 127). -/
theorem IsBrownianSheet.isBrownianReal_rescaledStripBM {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    IsBrownianReal (rescaledStripBM W lam n k) P where
  toIsPreBrownianReal :=
    IsGaussianProcess.isPreBrownianReal_of_covariance
      ((hW.isGaussianProcess_rescaledStripBM lam n).comp_right fun t ↦ (k, t))
      (fun t ↦ hW.integral_rescaledStripBM lam n k t)
      (fun s t hst ↦ by
        rw [hW.covariance_rescaledStripBM lam hn hk hk s t]
        simp [hst])
  cont := Eventually.of_forall (hW.continuous_rescaledStripBM lam n k)

/-- The rescaled strip Brownian motions `\wt W_k` (`k ≥ 1`) are mutually independent
(Section 2, line 127). -/
theorem IsBrownianSheet.iIndepFun_rescaledStripBM {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) {n : ℕ} (hn : 0 < n) :
    iIndepFun (fun (k : {k : ℕ // 1 ≤ k}) ω (t : ℝ≥0) ↦ rescaledStripBM W lam n k.1 t ω) P := by
  have hGP : IsGaussianProcess
      (fun (p : Σ _ : {k : ℕ // 1 ≤ k}, ℝ≥0) ω ↦ rescaledStripBM W lam n p.1.1 p.2 ω) P :=
    (hW.isGaussianProcess_rescaledStripBM lam n).comp_right
      (fun p : Σ _ : {k : ℕ // 1 ≤ k}, ℝ≥0 ↦ (p.1.1, p.2))
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (S := fun _ : {k : ℕ // 1 ≤ k} ↦ ℝ≥0)
    (X := fun k t ω ↦ rescaledStripBM W lam n k.1 t ω) hGP
    (fun k t ↦ (hW.measurable_rescaledStripBM lam n k.1 t).aemeasurable)
    (fun k₁ k₂ hne t₁ t₂ ↦ ?_)
  have hne' : k₁.1 ≠ k₂.1 := Subtype.ext_iff.not.mp hne
  rw [hW.covariance_rescaledStripBM lam hn k₁.2 k₂.2 t₁ t₂]
  simp [hne']

end StripProperties

/-! ### 3. The one-parameter Gorostiza–Griego rate `r_n` and Equation (1) -/

/-- The one-parameter Gorostiza–Griego rate `r_n = n^{-1/2} (log n)^{5/2}`
(Section 2, line 136). -/
def oneParamRate (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (5 / 2 : ℝ)

/-- Definitional expansion of `oneParamRate`. -/
theorem oneParamRate_def (n : ℕ) :
    oneParamRate n = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) := by rfl

/-- Equivalent form `r_n = (log n)^{5/2} / √n` used in Theorem 3.1 (line 208). -/
theorem oneParamRate_eq_div_sqrt (n : ℕ) :
    oneParamRate n = (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) := by
  rw [oneParamRate_def, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  ring

/-- For `n ≥ 2`, `0 < oneParamRate n`. -/
theorem oneParamRate_pos {n : ℕ} (hn : 2 ≤ n) : 0 < oneParamRate n := by
  rw [oneParamRate_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  positivity

/-- For `n ≥ 3`, `1 ≤ Real.log (n : ℝ)`. -/
theorem one_le_log_natCast {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  rw [← Real.log_exp 1]
  refine Real.log_le_log (Real.exp_pos 1) ?_
  have hexp : Real.exp 1 < 3 := by
    linarith [Real.exp_one_lt_d9]
  exact hexp.le.trans (by exact_mod_cast hn)

/-- **Equation (1)** (`\label{eq:rn-bound}`, Section 2, line 141):
`r_n ≥ n^{-1}` for all `n ≥ 3`. -/
theorem inv_le_oneParamRate {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ)⁻¹ ≤ oneParamRate n := by
  rw [oneParamRate_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hlog : 1 ≤ (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) :=
    Real.one_le_rpow (one_le_log_natCast hn) (by norm_num)
  have hpow : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc (n : ℝ)⁻¹ = (n : ℝ)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) :=
        mul_le_mul hpow hlog zero_le_one (by positivity)

/-- For `n ≥ 3`, `(n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ oneParamRate n` (used in Section 4.3.1, line 402). -/
theorem rpow_neg_three_halves_le_oneParamRate {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ oneParamRate n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  calc (n : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
    _ ≤ oneParamRate n := inv_le_oneParamRate hn

/-! ### 4. Explicit uniform transport process and speed-`n` properties -/

/-- Explicit uniform transport process realization
`X_n(t) = n (-1)^A ∫_0^t (-1)^{N(n^2 r)} dr` (Section 2, line 146). -/
def uniformTransportProcess {Ω : Type*} (n : ℕ) (A : Ω → ℕ) (N : ℝ → Ω → ℕ)
    (t : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ) * (-1 : ℝ) ^ (A ω) * ∫ r in (0 : ℝ)..t, (-1 : ℝ) ^ (N ((n : ℝ) ^ 2 * r) ω)

/-- Definitional expansion of `uniformTransportProcess`. -/
theorem uniformTransportProcess_def {Ω : Type*} (n : ℕ) (A : Ω → ℕ) (N : ℝ → Ω → ℕ)
    (t : ℝ) (ω : Ω) :
    uniformTransportProcess n A N t ω =
      (n : ℝ) * (-1 : ℝ) ^ (A ω) *
        ∫ r in (0 : ℝ)..t, (-1 : ℝ) ^ (N ((n : ℝ) ^ 2 * r) ω) := by rfl

/-- Pointwise evaluation of `uniformTransportProcess`. -/
@[simp]
theorem uniformTransportProcess_apply {Ω : Type*} (n : ℕ) (A : Ω → ℕ) (N : ℝ → Ω → ℕ)
    (t : ℝ) (ω : Ω) :
    uniformTransportProcess n A N t ω =
      (n : ℝ) * (-1 : ℝ) ^ (A ω) *
        ∫ r in (0 : ℝ)..t, (-1 : ℝ) ^ (N ((n : ℝ) ^ 2 * r) ω) := by rfl

/-- `uniformTransportProcess` vanishes at `t = 0`. -/
theorem uniformTransportProcess_zero {Ω : Type*} (n : ℕ) (A : Ω → ℕ) (N : ℝ → Ω → ℕ) (ω : Ω) :
    uniformTransportProcess n A N 0 ω = 0 := by
  simp [uniformTransportProcess_apply]

/-- Change-of-variables identity
`X_n(t) = (1 / n) (-1)^A ∫_0^{n^2 t} (-1)^{N(u)} du` (Section 2, line 147). -/
theorem uniformTransportProcess_eq_rescaled_integral {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (A : Ω → ℕ) (N : ℝ → Ω → ℕ) (t : ℝ) (ω : Ω) :
    uniformTransportProcess n A N t ω =
      (1 / (n : ℝ)) * (-1 : ℝ) ^ (A ω) *
        ∫ u in (0 : ℝ)..((n : ℝ) ^ 2 * t), (-1 : ℝ) ^ (N u ω) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
  rw [uniformTransportProcess_apply,
    intervalIntegral.integral_comp_mul_left (fun u ↦ (-1 : ℝ) ^ (N u ω)) hn2_ne,
    mul_zero, smul_eq_mul]
  field_simp

/-- Speed-`n` Lipschitz property `|X_n(t) - X_n(t')| ≤ n |t - t'|` for the uniform transport
process (Section 2, property (H2), line 173). -/
theorem abs_uniformTransportProcess_sub_le {Ω : Type*} (n : ℕ) (A : Ω → ℕ) (N : ℝ → Ω → ℕ)
    (hN : ∀ ω (a b : ℝ), IntervalIntegrable (fun r : ℝ ↦ (-1 : ℝ) ^ (N ((n : ℝ) ^ 2 * r) ω))
      volume a b)
    (t t' : ℝ) (ω : Ω) :
    |uniformTransportProcess n A N t ω - uniformTransportProcess n A N t' ω| ≤
      (n : ℝ) * |t - t'| := by
  rw [uniformTransportProcess_apply, uniformTransportProcess_apply, ← mul_sub,
    intervalIntegral.integral_interval_sub_left (hN ω 0 t) (hN ω 0 t'), abs_mul, abs_mul,
    abs_neg_one_pow, mul_one, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have h1 : ∀ r ∈ Set.uIoc t' t, ‖(-1 : ℝ) ^ (N ((n : ℝ) ^ 2 * r) ω)‖ ≤ (1 : ℝ) := fun r _ ↦ by
    rw [Real.norm_eq_abs, abs_neg_one_pow]
  simpa only [Real.norm_eq_abs, one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const h1

/-- Amplitude bound `|X_n(t)| ≤ n` on `[0, 1]` for the uniform transport process
(Section 2, property (H2), line 172). -/
theorem abs_uniformTransportProcess_le {Ω : Type*} (n : ℕ) (A : Ω → ℕ) (N : ℝ → Ω → ℕ)
    (hN : ∀ ω (a b : ℝ), IntervalIntegrable (fun r : ℝ ↦ (-1 : ℝ) ^ (N ((n : ℝ) ^ 2 * r) ω))
      volume a b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    |uniformTransportProcess n A N t ω| ≤ (n : ℝ) := by
  have hsub := abs_uniformTransportProcess_sub_le n A N hN t 0 ω
  rw [uniformTransportProcess_zero, sub_zero, sub_zero, abs_of_nonneg ht.1] at hsub
  exact hsub.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) ht.2)

/-! ### 5. One-parameter input hypotheses (H1)–(H3) and two-parameter approximation `W_n` -/

/-- Strip approximation error `D_k(t) = \wt W_k^{(n)}(t) - \wt W_k(t)` (Section 2, line 166;
Section 4.1, line 272). -/
def stripApproxError {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  wtWn n k t ω - rescaledStripBM W lam n k t ω

/-- Definitional expansion of `stripApproxError`. -/
theorem stripApproxError_def {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ)
    (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : Ω) :
    stripApproxError W wtWn lam n k t ω =
      wtWn n k t ω - rescaledStripBM W lam n k t ω := by rfl

/-- Pointwise evaluation of `stripApproxError`. -/
@[simp]
theorem stripApproxError_apply {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ)
    (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : Ω) :
    stripApproxError W wtWn lam n k t ω =
      wtWn n k t ω - rescaledStripBM W lam n k t ω := by rfl

/-- Rescaled strip transport approximation `W_k^{(n)}(t) = n^{-λ / 2} \wt W_k^{(n)}(t)`
(Section 2, line 190). -/
def rescaledStripApprox {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ) (n k : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (-(lam / 2)) * wtWn n k t ω

/-- Definitional expansion of `rescaledStripApprox`. -/
theorem rescaledStripApprox_def {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : Ω) :
    rescaledStripApprox wtWn lam n k t ω =
      (n : ℝ) ^ (-(lam / 2)) * wtWn n k t ω := by rfl

/-- Pointwise evaluation of `rescaledStripApprox`. -/
@[simp]
theorem rescaledStripApprox_apply {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : Ω) :
    rescaledStripApprox wtWn lam n k t ω =
      (n : ℝ) ^ (-(lam / 2)) * wtWn n k t ω := by rfl

/-- Approximating process at strip boundaries `W_n(l / n^λ, t) = ∑_{k=1}^l W_k^{(n)}(t)`
(Section 2, line 188). -/
def stripBoundaryApprox {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ) (n l : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 l, rescaledStripApprox wtWn lam n k t ω

/-- Definitional expansion of `stripBoundaryApprox`. -/
theorem stripBoundaryApprox_def {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n l : ℕ) (t : ℝ≥0) (ω : Ω) :
    stripBoundaryApprox wtWn lam n l t ω =
      ∑ k ∈ Finset.Icc 1 l, rescaledStripApprox wtWn lam n k t ω := by rfl

/-- Pointwise evaluation of `stripBoundaryApprox`. -/
@[simp]
theorem stripBoundaryApprox_apply {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n l : ℕ) (t : ℝ≥0) (ω : Ω) :
    stripBoundaryApprox wtWn lam n l t ω =
      ∑ k ∈ Finset.Icc 1 l, rescaledStripApprox wtWn lam n k t ω := by rfl

/-- At `l = 0`, `stripBoundaryApprox wtWn lam n 0 t ω = 0`. -/
theorem stripBoundaryApprox_zero {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    stripBoundaryApprox wtWn lam n 0 t ω = 0 := by
  simp [stripBoundaryApprox_apply]

/-- Factoring `n^{-λ / 2}` out of `stripBoundaryApprox`:
`W_n(l / n^λ, t) = n^{-λ / 2} ∑_{k=1}^l \wt W_k^{(n)}(t)`. -/
theorem stripBoundaryApprox_eq_mul_sum {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (n l : ℕ) (t : ℝ≥0) (ω : Ω) :
    stripBoundaryApprox wtWn lam n l t ω =
      (n : ℝ) ^ (-(lam / 2)) * ∑ k ∈ Finset.Icc 1 l, wtWn n k t ω := by
  rw [stripBoundaryApprox_apply, Finset.mul_sum]
  rfl

/-- Two-parameter approximating process `W_n(s, t)` defined by `stripBoundaryApprox` at the
strip boundaries `l / n^λ` (`0 ≤ l ≤ L`), by linear interpolation in `s` on `[0, L / n^λ]`, and
by `W_n(s, t) = W_n(L / n^λ, t)` for `s ≥ L / n^λ` (Section 2, lines 186–193). -/
def sheetApprox {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ) (n : ℕ)
    (p : ℝ≥0 × ℝ≥0) (ω : Ω) : ℝ :=
  let L := stripCount lam n
  let u := (p.1 : ℝ) * (n : ℝ) ^ lam
  let l := ⌊u⌋₊
  let θ := u - (l : ℝ)
  if l < L then
    (1 - θ) * stripBoundaryApprox wtWn lam n l p.2 ω +
      θ * stripBoundaryApprox wtWn lam n (l + 1) p.2 ω
  else
    stripBoundaryApprox wtWn lam n L p.2 ω

/-- Definitional expansion of `sheetApprox`. -/
theorem sheetApprox_def {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ) (n : ℕ)
    (p : ℝ≥0 × ℝ≥0) (ω : Ω) :
    sheetApprox wtWn lam n p ω =
      let L := stripCount lam n
      let u := (p.1 : ℝ) * (n : ℝ) ^ lam
      let l := ⌊u⌋₊
      let θ := u - (l : ℝ)
      if l < L then
        (1 - θ) * stripBoundaryApprox wtWn lam n l p.2 ω +
          θ * stripBoundaryApprox wtWn lam n (l + 1) p.2 ω
      else
        stripBoundaryApprox wtWn lam n L p.2 ω := by rfl

/-- At any strip boundary `s = l / n^λ` with `l ≤ L` and `n > 0`, `sheetApprox` agrees with
`stripBoundaryApprox` (Section 2, line 188). -/
theorem sheetApprox_stripGridPoint {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ)
    {n l : ℕ} (hn : 0 < n) (hl : l ≤ stripCount lam n) (t : ℝ≥0) (ω : Ω) :
    sheetApprox wtWn lam n (stripGridPoint lam n l, t) ω =
      stripBoundaryApprox wtWn lam n l t ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ lam := Real.rpow_pos_of_pos (by exact_mod_cast hn) lam
  have hu : (stripGridPoint lam n l : ℝ) * (n : ℝ) ^ lam = (l : ℝ) := by
    rw [coe_stripGridPoint, div_mul_cancel₀ _ hn_pos.ne']
  dsimp only [sheetApprox]
  rw [hu, Nat.floor_natCast, sub_self, sub_zero, one_mul, zero_mul, add_zero]
  split_ifs with hlt
  · rfl
  · have hle : stripCount lam n ≤ l := not_lt.mp hlt
    rw [le_antisymm hl hle]

/-- For `s ≥ L / n^λ` with `n > 0`, `W_n(s, t) = W_n(L / n^λ, t)` (Section 2, line 193). -/
theorem sheetApprox_of_stripGridPoint_le {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ)
    {n : ℕ} (hn : 0 < n) {s t : ℝ≥0}
    (hs : stripGridPoint lam n (stripCount lam n) ≤ s) (ω : Ω) :
    sheetApprox wtWn lam n (s, t) ω =
      stripBoundaryApprox wtWn lam n (stripCount lam n) t ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ lam := Real.rpow_pos_of_pos (by exact_mod_cast hn) lam
  have hu : (stripCount lam n : ℝ) ≤ (s : ℝ) * (n : ℝ) ^ lam := by
    have hs' : ((stripCount lam n : ℝ) / (n : ℝ) ^ lam) ≤ (s : ℝ) := by
      simpa [coe_stripGridPoint] using (NNReal.coe_le_coe.mpr hs)
    exact (div_le_iff₀ hn_pos).mp hs'
  have hfl : ¬ ⌊(s : ℝ) * (n : ℝ) ^ lam⌋₊ < stripCount lam n :=
    not_lt.mpr (Nat.le_floor hu)
  dsimp only [sheetApprox]
  simp [hfl]

/-- For `s ∈ [l / n^λ, (l + 1) / n^λ)` with `l < L` and `n > 0`, `W_n(s, t)` is given by linear
interpolation `(1 - θ) W_n(l / n^λ, t) + θ W_n((l + 1) / n^λ, t)` with `θ = n^λ s - l`
(Section 2, line 192; Section 4.1, lines 294–298). -/
theorem sheetApprox_of_mem_strip {Ω : Type*} (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ)
    {n l : ℕ} (hn : 0 < n) (hl : l < stripCount lam n) {s t : ℝ≥0}
    (hs_low : stripGridPoint lam n l ≤ s) (hs_high : s < stripGridPoint lam n (l + 1)) (ω : Ω) :
    sheetApprox wtWn lam n (s, t) ω =
      (1 - ((s : ℝ) * (n : ℝ) ^ lam - (l : ℝ))) * stripBoundaryApprox wtWn lam n l t ω +
        ((s : ℝ) * (n : ℝ) ^ lam - (l : ℝ)) * stripBoundaryApprox wtWn lam n (l + 1) t ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ lam := Real.rpow_pos_of_pos (by exact_mod_cast hn) lam
  have hu_low : (l : ℝ) ≤ (s : ℝ) * (n : ℝ) ^ lam := by
    have h1 : (l : ℝ) / (n : ℝ) ^ lam ≤ (s : ℝ) := by
      simpa [coe_stripGridPoint] using (NNReal.coe_le_coe.mpr hs_low)
    exact (div_le_iff₀ hn_pos).mp h1
  have hu_high : (s : ℝ) * (n : ℝ) ^ lam < (l : ℝ) + 1 := by
    have h1 : (s : ℝ) < ((l + 1 : ℕ) : ℝ) / (n : ℝ) ^ lam := by
      simpa [coe_stripGridPoint] using (NNReal.coe_lt_coe.mpr hs_high)
    simpa [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀ hn_pos).mp h1
  have hfl : ⌊(s : ℝ) * (n : ℝ) ^ lam⌋₊ = l :=
    Nat.floor_eq_iff (by positivity) |>.mpr ⟨hu_low, hu_high⟩
  dsimp only [sheetApprox]
  rw [hfl]
  simp [hl]

/-- Standing one-parameter transport approximation hypotheses **(H1)**, **(H2)**, and **(H3)**
of Section 2 (lines 163–184):
* **(H1)** For every `n`, the pairs `(\wt W_k, \wt W_k^{(n)})` (`1 ≤ k ≤ L`) are independent and
  identically distributed; in particular the error processes `D_k = \wt W_k^{(n)} - \wt W_k`
  (`1 ≤ k ≤ L`) are independent and identically distributed.
* **(H2)** For every `n`, `1 ≤ k ≤ L`, and `t ∈ [0, 1]`, `𝔼[\wt W_k^{(n)}(t)] = 0`, and for all
  `t, t' ∈ [0, 1]`, `|\wt W_k^{(n)}(t)| ≤ n` and
  `|\wt W_k^{(n)}(t) - \wt W_k^{(n)}(t')| ≤ n |t - t'|`.
* **(H3)** For every `q > 0`, there exist `α_q > 0` and `n_q ≥ 3` (depending on `q` but not on `n`
  or `k`) such that for all `n ≥ n_q` and `1 ≤ k ≤ L`,
  `P(sup_{0 ≤ t ≤ 1} |\wt W_k^{(n)}(t) - \wt W_k(t)| > α_q r_n) ≤ n^{-q}`. -/
structure IsOneParamTransportApprox {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (P : Measure Ω := by volume_tac) : Prop where
  measurable_approx : ∀ n k t, Measurable (wtWn n k t)
  continuous_approx : ∀ n k ω, Continuous (wtWn n k · ω)
  h1_indep : ∀ n,
    iIndepFun (fun (k : {k : ℕ // 1 ≤ k ∧ k ≤ stripCount lam n}) ω (t : ℝ≥0) ↦
      (rescaledStripBM W lam n k.1 t ω, wtWn n k.1 t ω)) P
  h1_ident : ∀ n k, 1 ≤ k → k ≤ stripCount lam n →
    IdentDistrib
      (fun ω (t : ℝ≥0) ↦ (rescaledStripBM W lam n k t ω, wtWn n k t ω))
      (fun ω (t : ℝ≥0) ↦ (rescaledStripBM W lam n 1 t ω, wtWn n 1 t ω)) P P
  h2_mean : ∀ n k, 1 ≤ k → k ≤ stripCount lam n → ∀ t : ℝ≥0, t ≤ 1 → P[wtWn n k t] = 0
  h2_bound : ∀ n k, 1 ≤ k → k ≤ stripCount lam n →
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → |wtWn n k t ω| ≤ (n : ℝ)
  h2_lipschitz : ∀ n k, 1 ≤ k → k ≤ stripCount lam n →
    ∀ᵐ ω ∂P, ∀ t t' : ℝ≥0, t ≤ 1 → t' ≤ 1 →
      |wtWn n k t ω - wtWn n k t' ω| ≤ (n : ℝ) * |(t : ℝ) - (t' : ℝ)|
  h3_rate : ∀ q : ℝ, 0 < q →
    ∃ (α_q : ℝ) (n_q : ℕ), 0 < α_q ∧ 3 ≤ n_q ∧
      ∀ n ≥ n_q, ∀ k, 1 ≤ k → k ≤ stripCount lam n →
        P.real {ω | α_q * oneParamRate n <
          sSup ((fun t ↦ |stripApproxError W wtWn lam n k t ω|) '' Set.Icc (0 : ℝ≥0) 1)} ≤
            (n : ℝ) ^ (-q)

section ApproxAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Under **(H1)**, the error processes `D_k = \wt W_k^{(n)} - \wt W_k` (`1 ≤ k ≤ L`) are
independent (Section 2, lines 165–167). -/
theorem IsOneParamTransportApprox.iIndepFun_stripApproxError
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (h : IsOneParamTransportApprox W wtWn lam P) (n : ℕ) :
    iIndepFun (fun (k : {k : ℕ // 1 ≤ k ∧ k ≤ stripCount lam n}) ω (t : ℝ≥0) ↦
      stripApproxError W wtWn lam n k.1 t ω) P := by
  let g : (ℝ≥0 → ℝ × ℝ) → (ℝ≥0 → ℝ) := fun f t ↦ (f t).2 - (f t).1
  have hg : Measurable g :=
    Measurable.of_eval fun t ↦
      (measurable_snd.comp (measurable_pi_apply t)).sub
        (measurable_fst.comp (measurable_pi_apply t))
  exact (h.h1_indep n).comp (fun _ ↦ g) (fun _ ↦ hg)

/-- Under **(H1)**, the error processes `D_k = \wt W_k^{(n)} - \wt W_k` (`1 ≤ k ≤ L`) are
identically distributed (Section 2, lines 165–167). -/
theorem IsOneParamTransportApprox.identDistrib_stripApproxError
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (h : IsOneParamTransportApprox W wtWn lam P) (n k : ℕ)
    (hk1 : 1 ≤ k) (hkL : k ≤ stripCount lam n) :
    IdentDistrib
      (fun ω (t : ℝ≥0) ↦ stripApproxError W wtWn lam n k t ω)
      (fun ω (t : ℝ≥0) ↦ stripApproxError W wtWn lam n 1 t ω) P P := by
  let g : (ℝ≥0 → ℝ × ℝ) → (ℝ≥0 → ℝ) := fun f t ↦ (f t).2 - (f t).1
  have hg : Measurable g :=
    Measurable.of_eval fun t ↦
      (measurable_snd.comp (measurable_pi_apply t)).sub
        (measurable_fst.comp (measurable_pi_apply t))
  exact (h.h1_ident n k hk1 hkL).comp hg

/-- Under `IsBrownianSheet W P` and `IsOneParamTransportApprox`, each strip error `D_k(t)` is
measurable. -/
theorem IsOneParamTransportApprox.measurable_stripApproxError
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (n k : ℕ) (t : ℝ≥0) :
    Measurable (stripApproxError W wtWn lam n k t) :=
  (h.measurable_approx n k t).sub (hW.measurable_rescaledStripBM lam n k t)

/-- Under `IsBrownianSheet W P` and `IsOneParamTransportApprox`, each strip error `D_k` has
continuous sample paths. -/
theorem IsOneParamTransportApprox.continuous_stripApproxError
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (n k : ℕ) (ω : Ω) :
    Continuous (stripApproxError W wtWn lam n k · ω) :=
  (h.continuous_approx n k ω).sub (hW.continuous_rescaledStripBM lam n k ω)

/-- Under `IsBrownianSheet W P` and **(H2)**, each strip error `D_k(t)` is integrable on
`[0, 1]`. -/
theorem IsOneParamTransportApprox.integrable_stripApproxError
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (n k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ stripCount lam n) {t : ℝ≥0} (ht : t ≤ 1) :
    Integrable (stripApproxError W wtWn lam n k t) P := by
  have := hW.isProbabilityMeasure
  have hint_approx : Integrable (wtWn n k t) P := by
    refine Integrable.of_bound (h.measurable_approx n k t).aestronglyMeasurable (n : ℝ) ?_
    filter_upwards [h.h2_bound n k hk1 hkL] with ω hω
    rw [Real.norm_eq_abs]
    exact hω t ht
  have hint_bm : Integrable (rescaledStripBM W lam n k t) P :=
    ((hW.integrable_eval (stripGridPoint lam n k, t)).sub
      (hW.integrable_eval (stripGridPoint lam n (k - 1), t))).const_mul _
  exact hint_approx.sub hint_bm

/-- Under `IsBrownianSheet W P` and **(H2)**, each strip error `D_k(t)` has zero mean
`𝔼[D_k(t)] = 0` for `t ∈ [0, 1]` (Section 4.3, line 351). -/
theorem IsOneParamTransportApprox.integral_stripApproxError
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (n k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ stripCount lam n) {t : ℝ≥0} (ht : t ≤ 1) :
    P[stripApproxError W wtWn lam n k t] = 0 := by
  have := hW.isProbabilityMeasure
  have hint_approx : Integrable (wtWn n k t) P := by
    refine Integrable.of_bound (h.measurable_approx n k t).aestronglyMeasurable (n : ℝ) ?_
    filter_upwards [h.h2_bound n k hk1 hkL] with ω hω
    rw [Real.norm_eq_abs]
    exact hω t ht
  have hint_bm : Integrable (rescaledStripBM W lam n k t) P :=
    ((hW.integrable_eval (stripGridPoint lam n k, t)).sub
      (hW.integrable_eval (stripGridPoint lam n (k - 1), t))).const_mul _
  change ∫ ω, (wtWn n k t ω - rescaledStripBM W lam n k t ω) ∂P = 0
  rw [integral_sub hint_approx hint_bm, h.h2_mean n k hk1 hkL t ht,
    hW.integral_rescaledStripBM lam n k t, sub_self]

end ApproxAPI

end Papers.arxiv_2610_23347
