module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas R. Harvey, "What Neural Network
   Field Theory Can and Cannot Realise on a Computer", arXiv:2608.21523 (v2),
   https://arxiv.org/abs/2608.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21523.Defs
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moments and 1/N Expansion of the Cosine Network in One Dimension

This module formalizes the single-feature and width-`N` moment calculations for the random
cosine network `f_N(x) = √(2 K₀ / N) ∑_{i=1}^N cos(wᵢ x + bᵢ)` with `wᵢ ~ ρ` and
`bᵢ ~ U[0, 2π]` (Section 4 and Appendix B of Thomas R. Harvey, `arXiv:2608.21523v2`).

## Main declarations

* `Papers.arxiv_2608_21523.singleFeature_twoPoint_eq`: exact single-feature two-point
  correlator `M₂(x, y) = K₀ 𝔼_w[cos(w (x - y))]`.
* `Papers.arxiv_2608_21523.singleFeature_threePoint_eq_zero`: vanishing of odd single-feature
  moments from uniform phase averaging.
* `Papers.arxiv_2608_21523.singleFeature_fourPoint_eq`: four-point single-feature moment
  `M₄(x₁, x₂, x₃, x₄)`.
* `Papers.arxiv_2608_21523.cosineNetwork_twoPointFn_eq`: width independence of the two-point
  function `S₂^{(N)}(x, y) = K₀ 𝔼_w[cos(w (x - y))]` (Equation `(4.5)` / `\label{eq:cos2pt}`).
* `Papers.arxiv_2608_21523.cosineNetwork_fourPoint_eq`: exact `1/N` expansion of the four-point
  function into Gaussian Wick contractions plus `1/N` connected cumulant.
* `Papers.arxiv_2608_21523.cosineNetwork_connectedFourPoint_special`: explicit connected
  four-point correlator at `(-t_p, t₁, t₁, T)` (Equation `(B.5)` / `\label{eq:appM4}`).
* `Papers.arxiv_2608_21523.cauchyWeight_integral_cos`: verification that the Cauchy frequency
  density `m / (π (w² + m²))` yields the free-field kernel `exp(-m |t|)` (Section 4).

## Source correspondence

* Section 4 (`\label{sec:d=1}`), Equations `(4.3)`–`(4.5)` (`\label{eq:termination}`,
  `\label{eq:cosnet}`), and Cauchy free-field example.
* Appendix B (`\label{app:d1}`), Equations `(B.1)`–`(B.5)` (`\label{eq:cos2pt}`,
  `\label{eq:moments}`, `\label{eq:appM4}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Real FourierTransform

namespace Papers.arxiv_2608_21523

section UniformBiasIntegrals

private theorem integrable_cos_uniformTwoPi {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun b : ℝ => Real.cos (f b)) uniformTwoPiMeasure :=
  Integrable.of_bound (Real.continuous_cos.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun b => by simpa using Real.abs_cos_le_one (f b))

private theorem integral_cos_add_nat_mul_uniformTwoPi (α : ℝ) (k : ℕ) (hk : k ≠ 0) :
    ∫ b, Real.cos (α + (k : ℝ) * b) ∂uniformTwoPiMeasure = 0 := by
  rw [uniformTwoPiMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  have hderiv : ∀ b ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ => ((k : ℝ))⁻¹ * Real.sin (α + (k : ℝ) * x))
        (Real.cos (α + (k : ℝ) * b)) b := by
    intro b _
    have hd1 : HasDerivAt (fun x : ℝ => α + (k : ℝ) * x) (k : ℝ) b := by
      simpa using ((hasDerivAt_id b).const_mul (k : ℝ)).const_add α
    have hd2 := ((Real.hasDerivAt_sin (α + (k : ℝ) * b)).comp b hd1).const_mul ((k : ℝ))⁻¹
    have hfn : ((fun x : ℝ => ((k : ℝ))⁻¹ * (Real.sin (α + (k : ℝ) * x)))) =
        (fun y => ((k : ℝ))⁻¹ * (Real.sin ∘ fun x : ℝ => α + (k : ℝ) * x) y) := rfl
    rw [hfn]
    convert hd2 using 1
    have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp [hkne]
  have hint :
      IntervalIntegrable (fun x : ℝ => Real.cos (α + (k : ℝ) * x)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp
      (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : ∀ n : ℕ, Real.sin (α + (n : ℝ) * (2 * Real.pi)) = Real.sin α := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have harg : α + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (α + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [harg, Real.sin_add_two_pi, ih]
  simp [hper k]

/-- Integral of `cos(u + b)` over `[0, 2π]` vanishes. -/
theorem integral_cos_add_zero_twoPi (u : ℝ) :
    ∫ b in (0 : ℝ)..(2 * Real.pi), Real.cos (u + b) = 0 := by
  have hderiv : ∀ b ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ => Real.sin (u + x)) (Real.cos (u + b)) b := by
    intro b _
    have hd1 : HasDerivAt (fun x : ℝ => u + x) 1 b := (hasDerivAt_id b).const_add u
    have hd2 := (Real.hasDerivAt_sin (u + b)).comp b hd1
    have hfn : (fun x : ℝ => Real.sin (u + x)) = (Real.sin ∘ fun x : ℝ => u + x) := rfl
    rw [hfn]
    simpa using hd2
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos (u + x)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Real.sin (u + 2 * Real.pi) = Real.sin u := by
    simp
  simp [hper]

/-- Integral of `cos(u + b)` against `uniformTwoPiMeasure` vanishes. -/
theorem integral_cos_add_uniformTwoPi (u : ℝ) :
    ∫ b, Real.cos (u + b) ∂uniformTwoPiMeasure = 0 := by
  rw [uniformTwoPiMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← intervalIntegral.integral_of_le (by positivity), integral_cos_add_zero_twoPi,
    smul_eq_mul, mul_zero]

/-- Product-to-sum identity for `cos(u + b) * cos(v + b)` integrated against
`uniformTwoPiMeasure`. -/
theorem integral_cos_mul_cos_uniformTwoPi (u v : ℝ) :
    ∫ b, Real.cos (u + b) * Real.cos (v + b) ∂uniformTwoPiMeasure =
      (1 / 2 : ℝ) * Real.cos (u - v) := by
  have htrig : ∀ b : ℝ, Real.cos (u + b) * Real.cos (v + b) =
      (1 / 2 : ℝ) * Real.cos (u - v) +
        (1 / 2 : ℝ) * Real.cos ((u + v) + ((2 : ℕ) : ℝ) * b) := by
    intro b
    have h1 := Real.cos_add (u + b) (v + b)
    have h2 := Real.cos_sub (u + b) (v + b)
    have harg1 : (u + b) + (v + b) = (u + v) + ((2 : ℕ) : ℝ) * b := by push_cast; ring
    have harg2 : (u + b) - (v + b) = u - v := by ring
    rw [harg1] at h1
    rw [harg2] at h2
    linear_combination -(1 / 2 : ℝ) * (h1 + h2)
  simp_rw [htrig]
  have hint2 : Integrable (fun b : ℝ =>
      (1 / 2 : ℝ) * Real.cos ((u + v) + ((2 : ℕ) : ℝ) * b)) uniformTwoPiMeasure :=
    (integrable_cos_uniformTwoPi (by fun_prop)).const_mul _
  rw [integral_add (integrable_const _) hint2, integral_const,
    probReal_univ, one_smul, integral_const_mul,
    integral_cos_add_nat_mul_uniformTwoPi (u + v) 2 (by norm_num), mul_zero, add_zero]

/-- Three-cosine product integrated against `uniformTwoPiMeasure` vanishes. -/
theorem integral_cos_three_uniformTwoPi (u₁ u₂ u₃ : ℝ) :
    ∫ b, Real.cos (u₁ + b) * Real.cos (u₂ + b) * Real.cos (u₃ + b) ∂uniformTwoPiMeasure = 0 := by
  have htrig : ∀ b : ℝ, Real.cos (u₁ + b) * Real.cos (u₂ + b) * Real.cos (u₃ + b) =
      (1 / 4 : ℝ) * (Real.cos ((u₁ + u₂ - u₃) + b) + Real.cos ((u₁ - u₂ + u₃) + b) +
        Real.cos ((-u₁ + u₂ + u₃) + b) +
        Real.cos ((u₁ + u₂ + u₃) + ((3 : ℕ) : ℝ) * b)) := by
    intro b
    have p12 : Real.cos (u₁ + b) * Real.cos (u₂ + b) =
        (1 / 2 : ℝ) * (Real.cos ((u₁ + u₂) + 2 * b) + Real.cos (u₁ - u₂)) := by
      have h1 := Real.cos_add (u₁ + b) (u₂ + b)
      have h2 := Real.cos_sub (u₁ + b) (u₂ + b)
      have a1 : (u₁ + b) + (u₂ + b) = (u₁ + u₂) + 2 * b := by ring
      have a2 : (u₁ + b) - (u₂ + b) = u₁ - u₂ := by ring
      rw [a1] at h1; rw [a2] at h2; linear_combination -(1 / 2 : ℝ) * (h1 + h2)
    have c1 := Real.cos_add ((u₁ + u₂) + 2 * b) (u₃ + b)
    have c2 := Real.cos_sub ((u₁ + u₂) + 2 * b) (u₃ + b)
    have c3 := Real.cos_add (u₁ - u₂) (u₃ + b)
    have c4 := Real.cos_sub (u₁ - u₂) (u₃ + b)
    have a1 : (u₁ + u₂) + 2 * b + (u₃ + b) = (u₁ + u₂ + u₃) + ((3 : ℕ) : ℝ) * b := by
      push_cast; ring
    have a2 : (u₁ + u₂) + 2 * b - (u₃ + b) = (u₁ + u₂ - u₃) + b := by ring
    have a3 : (u₁ - u₂) + (u₃ + b) = (u₁ - u₂ + u₃) + b := by ring
    have a4 : (u₁ - u₂) - (u₃ + b) = -((-u₁ + u₂ + u₃) + b) := by ring
    rw [a1] at c1; rw [a2] at c2; rw [a3] at c3; rw [a4, Real.cos_neg] at c4
    have hprod1 : Real.cos ((u₁ + u₂) + 2 * b) * Real.cos (u₃ + b) =
        (1 / 2 : ℝ) * (Real.cos ((u₁ + u₂ + u₃) + ((3 : ℕ) : ℝ) * b) +
          Real.cos ((u₁ + u₂ - u₃) + b)) := by linear_combination -(1 / 2 : ℝ) * (c1 + c2)
    have hprod2 : Real.cos (u₁ - u₂) * Real.cos (u₃ + b) =
        (1 / 2 : ℝ) * (Real.cos ((u₁ - u₂ + u₃) + b) +
          Real.cos ((-u₁ + u₂ + u₃) + b)) := by linear_combination -(1 / 2 : ℝ) * (c3 + c4)
    calc Real.cos (u₁ + b) * Real.cos (u₂ + b) * Real.cos (u₃ + b)
        = (1 / 2 : ℝ) * (Real.cos ((u₁ + u₂) + 2 * b) * Real.cos (u₃ + b) +
            Real.cos (u₁ - u₂) * Real.cos (u₃ + b)) := by rw [p12]; ring
      _ = _ := by rw [hprod1, hprod2]; ring
  simp_rw [htrig]
  have hi1 : Integrable (fun b : ℝ => Real.cos ((u₁ + u₂ - u₃) + b)) uniformTwoPiMeasure :=
    integrable_cos_uniformTwoPi (by fun_prop)
  have hi2 : Integrable (fun b : ℝ => Real.cos ((u₁ - u₂ + u₃) + b)) uniformTwoPiMeasure :=
    integrable_cos_uniformTwoPi (by fun_prop)
  have hi3 : Integrable (fun b : ℝ => Real.cos ((-u₁ + u₂ + u₃) + b)) uniformTwoPiMeasure :=
    integrable_cos_uniformTwoPi (by fun_prop)
  have hi4 : Integrable (fun b : ℝ =>
      Real.cos ((u₁ + u₂ + u₃) + ((3 : ℕ) : ℝ) * b)) uniformTwoPiMeasure :=
    integrable_cos_uniformTwoPi (by fun_prop)
  have hi12 : Integrable (fun b : ℝ =>
      Real.cos ((u₁ + u₂ - u₃) + b) + Real.cos ((u₁ - u₂ + u₃) + b)) uniformTwoPiMeasure :=
    hi1.add hi2
  have hi123 : Integrable (fun b : ℝ =>
      Real.cos ((u₁ + u₂ - u₃) + b) + Real.cos ((u₁ - u₂ + u₃) + b) +
        Real.cos ((-u₁ + u₂ + u₃) + b)) uniformTwoPiMeasure :=
    hi12.add hi3
  rw [integral_const_mul,
    integral_add hi123 hi4,
    integral_add hi12 hi3,
    integral_add hi1 hi2,
    integral_cos_add_uniformTwoPi, integral_cos_add_uniformTwoPi,
    integral_cos_add_uniformTwoPi,
    integral_cos_add_nat_mul_uniformTwoPi (u₁ + u₂ + u₃) 3 (by norm_num)]
  ring

/-- Four-cosine product integrated against `uniformTwoPiMeasure`. -/
theorem integral_cos_four_uniformTwoPi (u₁ u₂ u₃ u₄ : ℝ) :
    ∫ b, Real.cos (u₁ + b) * Real.cos (u₂ + b) * Real.cos (u₃ + b) * Real.cos (u₄ + b)
        ∂uniformTwoPiMeasure =
      (1 / 8 : ℝ) * (Real.cos (u₁ + u₂ - u₃ - u₄) +
        Real.cos (u₁ - u₂ + u₃ - u₄) + Real.cos (u₁ - u₂ - u₃ + u₄)) := by
  have hsplit : ∀ b : ℝ,
      Real.cos (u₁ + b) * Real.cos (u₂ + b) * Real.cos (u₃ + b) * Real.cos (u₄ + b) =
        (1 / 4 : ℝ) * (Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) *
            Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b) +
          Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) * Real.cos (u₃ - u₄) +
          Real.cos (u₁ - u₂) * Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b) +
          Real.cos (u₁ - u₂) * Real.cos (u₃ - u₄)) := by
    intro b
    have p12 : Real.cos (u₁ + b) * Real.cos (u₂ + b) =
        (1 / 2 : ℝ) * (Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) + Real.cos (u₁ - u₂)) := by
      have h1 := Real.cos_add (u₁ + b) (u₂ + b)
      have h2 := Real.cos_sub (u₁ + b) (u₂ + b)
      have a1 : (u₁ + b) + (u₂ + b) = u₁ + u₂ + ((2 : ℕ) : ℝ) * b := by push_cast; ring
      have a2 : (u₁ + b) - (u₂ + b) = u₁ - u₂ := by ring
      rw [a1] at h1; rw [a2] at h2; linear_combination -(1 / 2 : ℝ) * (h1 + h2)
    have p34 : Real.cos (u₃ + b) * Real.cos (u₄ + b) =
        (1 / 2 : ℝ) * (Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b) + Real.cos (u₃ - u₄)) := by
      have h1 := Real.cos_add (u₃ + b) (u₄ + b)
      have h2 := Real.cos_sub (u₃ + b) (u₄ + b)
      have a1 : (u₃ + b) + (u₄ + b) = u₃ + u₄ + ((2 : ℕ) : ℝ) * b := by push_cast; ring
      have a2 : (u₃ + b) - (u₄ + b) = u₃ - u₄ := by ring
      rw [a1] at h1; rw [a2] at h2; linear_combination -(1 / 2 : ℝ) * (h1 + h2)
    calc Real.cos (u₁ + b) * Real.cos (u₂ + b) * Real.cos (u₃ + b) * Real.cos (u₄ + b)
        = (Real.cos (u₁ + b) * Real.cos (u₂ + b)) * (Real.cos (u₃ + b) * Real.cos (u₄ + b)) := by
          ring
      _ = _ := by rw [p12, p34]; ring
  have hprod_2b : ∫ b, Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) *
      Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b)
      ∂uniformTwoPiMeasure = (1 / 2 : ℝ) * Real.cos (u₁ + u₂ - u₃ - u₄) := by
    have htrig : ∀ b : ℝ, Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) *
        Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b) =
        (1 / 2 : ℝ) * Real.cos (u₁ + u₂ - u₃ - u₄) +
          (1 / 2 : ℝ) * Real.cos ((u₁ + u₂ + u₃ + u₄) + ((4 : ℕ) : ℝ) * b) := by
      intro b
      have h1 := Real.cos_add (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) (u₃ + u₄ + ((2 : ℕ) : ℝ) * b)
      have h2 := Real.cos_sub (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) (u₃ + u₄ + ((2 : ℕ) : ℝ) * b)
      have a1 : (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) + (u₃ + u₄ + ((2 : ℕ) : ℝ) * b) =
          (u₁ + u₂ + u₃ + u₄) + ((4 : ℕ) : ℝ) * b := by push_cast; ring
      have a2 : (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) - (u₃ + u₄ + ((2 : ℕ) : ℝ) * b) =
          u₁ + u₂ - u₃ - u₄ := by push_cast; ring
      rw [a1] at h1; rw [a2] at h2; linear_combination -(1 / 2 : ℝ) * (h1 + h2)
    simp_rw [htrig]
    have hint4 : Integrable (fun b : ℝ =>
        (1 / 2 : ℝ) * Real.cos ((u₁ + u₂ + u₃ + u₄) + ((4 : ℕ) : ℝ) * b)) uniformTwoPiMeasure :=
      (integrable_cos_uniformTwoPi (by fun_prop)).const_mul _
    rw [integral_add (integrable_const _) hint4, integral_const, probReal_univ, one_smul,
      integral_const_mul,
      integral_cos_add_nat_mul_uniformTwoPi (u₁ + u₂ + u₃ + u₄) 4 (by norm_num),
      mul_zero, add_zero]
  simp_rw [hsplit]
  have ht1 : Integrable (fun b : ℝ => Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) *
      Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b)) uniformTwoPiMeasure :=
    Integrable.of_bound ((Real.continuous_cos.comp (by fun_prop)).mul
      (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable 1
      (ae_of_all _ fun b => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [Real.abs_cos_le_one (u₁ + u₂ + ((2 : ℕ) : ℝ) * b),
          Real.abs_cos_le_one (u₃ + u₄ + ((2 : ℕ) : ℝ) * b),
          abs_nonneg (Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b)),
          abs_nonneg (Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b))])
  have ht2 : Integrable (fun b : ℝ => Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) *
      Real.cos (u₃ - u₄)) uniformTwoPiMeasure :=
    (integrable_cos_uniformTwoPi (by fun_prop)).mul_const _
  have ht3 : Integrable (fun b : ℝ => Real.cos (u₁ - u₂) *
      Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b)) uniformTwoPiMeasure :=
    (integrable_cos_uniformTwoPi (by fun_prop)).const_mul _
  have ht12 : Integrable (fun b : ℝ =>
      Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) * Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b) +
        Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) * Real.cos (u₃ - u₄)) uniformTwoPiMeasure :=
    ht1.add ht2
  have ht123 : Integrable (fun b : ℝ =>
      Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) * Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b) +
        Real.cos (u₁ + u₂ + ((2 : ℕ) : ℝ) * b) * Real.cos (u₃ - u₄) +
        Real.cos (u₁ - u₂) * Real.cos (u₃ + u₄ + ((2 : ℕ) : ℝ) * b)) uniformTwoPiMeasure :=
    ht12.add ht3
  rw [integral_const_mul,
    integral_add ht123 (integrable_const _),
    integral_add ht12 ht3,
    integral_add ht1 ht2,
    hprod_2b, integral_mul_const,
    integral_cos_add_nat_mul_uniformTwoPi (u₁ + u₂) 2 (by norm_num), zero_mul,
    integral_const_mul,
    integral_cos_add_nat_mul_uniformTwoPi (u₃ + u₄) 2 (by norm_num), mul_zero,
    integral_const, probReal_univ, one_smul]
  have hrem : Real.cos (u₁ - u₂) * Real.cos (u₃ - u₄) =
      (1 / 2 : ℝ) * (Real.cos (u₁ - u₂ + u₃ - u₄) + Real.cos (u₁ - u₂ - u₃ + u₄)) := by
    have h1 := Real.cos_add (u₁ - u₂) (u₃ - u₄)
    have h2 := Real.cos_sub (u₁ - u₂) (u₃ - u₄)
    have a1 : (u₁ - u₂) + (u₃ - u₄) = u₁ - u₂ + u₃ - u₄ := by ring
    have a2 : (u₁ - u₂) - (u₃ - u₄) = u₁ - u₂ - u₃ + u₄ := by ring
    rw [a1] at h1; rw [a2] at h2; linarith [h1, h2]
  rw [hrem]
  ring

end UniformBiasIntegrals

section SingleFeatureMoments

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

private theorem continuous_cosineNetworkFeature (K0 x : ℝ) :
    Continuous (fun wb : ℝ × ℝ => cosineNetworkFeature K0 wb x) := by
  simp_rw [cosineNetworkFeature_def]; fun_prop

/-- A single cosine network feature `g(x) = √(2 K₀) cos(w x + b)` is bounded in absolute value
by `√(2 K₀)`, hence integrable against any finite measure. -/
theorem abs_cosineNetworkFeature_le (K0 : ℝ) (wb : ℝ × ℝ) (x : ℝ) :
    |cosineNetworkFeature K0 wb x| ≤ Real.sqrt (2 * K0) := by
  rw [cosineNetworkFeature_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

/-- Single-feature mean vanishes: `𝔼[g(x)] = 0`. -/
theorem singleFeature_mean_eq_zero (K0 : ℝ) (x : ℝ) :
    ∫ wb, cosineNetworkFeature K0 wb x ∂(ρ.prod uniformTwoPiMeasure) = 0 := by
  have hint : Integrable (fun wb : ℝ × ℝ => cosineNetworkFeature K0 wb x)
      (ρ.prod uniformTwoPiMeasure) :=
    Integrable.of_bound (continuous_cosineNetworkFeature K0 x).aestronglyMeasurable
      (Real.sqrt (2 * K0))
      (ae_of_all _ fun wb => by simpa using abs_cosineNetworkFeature_le K0 wb x)
  rw [integral_prod _ hint]
  have hinner : ∀ w : ℝ,
      ∫ b, cosineNetworkFeature K0 (w, b) x ∂uniformTwoPiMeasure = 0 := fun w => by
    simp only [cosineNetworkFeature_def, integral_const_mul,
      integral_cos_add_uniformTwoPi, mul_zero]
  simp_rw [hinner, integral_zero]

/-- Single-feature two-point correlator `M₂(x, y) = K₀ 𝔼_w[cos(w (x - y))]`. -/
theorem singleFeature_twoPoint_eq {K0 : ℝ} (hK0 : 0 ≤ K0) (x y : ℝ) :
    ∫ wb, cosineNetworkFeature K0 wb x * cosineNetworkFeature K0 wb y
        ∂(ρ.prod uniformTwoPiMeasure) =
      K0 * ∫ w, Real.cos (w * (x - y)) ∂ρ := by
  have hcont : Continuous (fun wb : ℝ × ℝ =>
      cosineNetworkFeature K0 wb x * cosineNetworkFeature K0 wb y) :=
    (continuous_cosineNetworkFeature K0 x).mul (continuous_cosineNetworkFeature K0 y)
  have hint : Integrable (fun wb : ℝ × ℝ =>
      cosineNetworkFeature K0 wb x * cosineNetworkFeature K0 wb y) (ρ.prod uniformTwoPiMeasure) :=
    Integrable.of_bound hcont.aestronglyMeasurable (Real.sqrt (2 * K0) * Real.sqrt (2 * K0))
      (ae_of_all _ fun wb => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_cosineNetworkFeature_le K0 wb x)
          (abs_cosineNetworkFeature_le K0 wb y) (abs_nonneg _) (Real.sqrt_nonneg _))
  rw [integral_prod _ hint]
  have hinner : ∀ w : ℝ, ∫ b, cosineNetworkFeature K0 (w, b) x * cosineNetworkFeature K0 (w, b) y
      ∂uniformTwoPiMeasure = K0 * Real.cos (w * (x - y)) := by
    intro w
    have hmul : ∀ b : ℝ, cosineNetworkFeature K0 (w, b) x * cosineNetworkFeature K0 (w, b) y =
        (2 * K0) * (Real.cos (w * x + b) * Real.cos (w * y + b)) := by
      intro b
      simp only [cosineNetworkFeature_def]
      calc Real.sqrt (2 * K0) * Real.cos (w * x + b) *
              (Real.sqrt (2 * K0) * Real.cos (w * y + b))
          = (Real.sqrt (2 * K0) * Real.sqrt (2 * K0)) *
              (Real.cos (w * x + b) * Real.cos (w * y + b)) := by ring
        _ = (2 * K0) * (Real.cos (w * x + b) * Real.cos (w * y + b)) := by
              rw [Real.mul_self_sqrt (by positivity)]
    simp_rw [hmul]
    rw [integral_const_mul, integral_cos_mul_cos_uniformTwoPi]
    have hsub : w * x - w * y = w * (x - y) := by ring
    rw [hsub]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]

/-- Single-feature three-point correlator vanishes: `M₃(x₁, x₂, x₃) = 0`. -/
theorem singleFeature_threePoint_eq_zero (K0 : ℝ) (x₁ x₂ x₃ : ℝ) :
    ∫ wb, cosineNetworkFeature K0 wb x₁ * cosineNetworkFeature K0 wb x₂ *
        cosineNetworkFeature K0 wb x₃ ∂(ρ.prod uniformTwoPiMeasure) = 0 := by
  have hint : Integrable (fun wb : ℝ × ℝ =>
      cosineNetworkFeature K0 wb x₁ * cosineNetworkFeature K0 wb x₂ *
        cosineNetworkFeature K0 wb x₃) (ρ.prod uniformTwoPiMeasure) :=
    Integrable.of_bound
      (((continuous_cosineNetworkFeature K0 x₁).mul (continuous_cosineNetworkFeature K0 x₂)).mul
        (continuous_cosineNetworkFeature K0 x₃)).aestronglyMeasurable
      (Real.sqrt (2 * K0) * Real.sqrt (2 * K0) * Real.sqrt (2 * K0))
      (ae_of_all _ fun wb => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (abs_cosineNetworkFeature_le K0 wb x₁)
          (abs_cosineNetworkFeature_le K0 wb x₂) (abs_nonneg _) (Real.sqrt_nonneg _))
          (abs_cosineNetworkFeature_le K0 wb x₃) (abs_nonneg _) (by positivity))
  rw [integral_prod _ hint]
  have hinner : ∀ w : ℝ,
      ∫ b, cosineNetworkFeature K0 (w, b) x₁ * cosineNetworkFeature K0 (w, b) x₂ *
        cosineNetworkFeature K0 (w, b) x₃ ∂uniformTwoPiMeasure = 0 := by
    intro w
    simp only [cosineNetworkFeature_def]
    have hfac : ∀ b : ℝ, Real.sqrt (2 * K0) * Real.cos (w * x₁ + b) *
        (Real.sqrt (2 * K0) * Real.cos (w * x₂ + b)) *
        (Real.sqrt (2 * K0) * Real.cos (w * x₃ + b)) =
        (Real.sqrt (2 * K0) ^ 3) *
          (Real.cos (w * x₁ + b) * Real.cos (w * x₂ + b) * Real.cos (w * x₃ + b)) := by
      intro b; ring
    simp_rw [hfac]
    rw [integral_const_mul, integral_cos_three_uniformTwoPi, mul_zero]
  simp_rw [hinner, integral_zero]

/-- Single-feature four-point correlator `M₄(x₁, x₂, x₃, x₄)`. -/
theorem singleFeature_fourPoint_eq {K0 : ℝ} (hK0 : 0 ≤ K0) (x₁ x₂ x₃ x₄ : ℝ) :
    ∫ wb, cosineNetworkFeature K0 wb x₁ * cosineNetworkFeature K0 wb x₂ *
        cosineNetworkFeature K0 wb x₃ * cosineNetworkFeature K0 wb x₄
        ∂(ρ.prod uniformTwoPiMeasure) =
      (K0 / 2) * ((K0 * ∫ w, Real.cos (w * (x₁ + x₂ - x₃ - x₄)) ∂ρ) +
        (K0 * ∫ w, Real.cos (w * (x₁ - x₂ + x₃ - x₄)) ∂ρ) +
        (K0 * ∫ w, Real.cos (w * (x₁ - x₂ - x₃ + x₄)) ∂ρ)) := by
  have hint : Integrable (fun wb : ℝ × ℝ =>
      cosineNetworkFeature K0 wb x₁ * cosineNetworkFeature K0 wb x₂ *
        cosineNetworkFeature K0 wb x₃ * cosineNetworkFeature K0 wb x₄)
      (ρ.prod uniformTwoPiMeasure) :=
    Integrable.of_bound
      ((((continuous_cosineNetworkFeature K0 x₁).mul (continuous_cosineNetworkFeature K0 x₂)).mul
        (continuous_cosineNetworkFeature K0 x₃)).mul
        (continuous_cosineNetworkFeature K0 x₄)).aestronglyMeasurable
      (Real.sqrt (2 * K0) ^ 4)
      (ae_of_all _ fun wb => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have h12 := mul_le_mul (abs_cosineNetworkFeature_le K0 wb x₁)
          (abs_cosineNetworkFeature_le K0 wb x₂) (abs_nonneg _) (Real.sqrt_nonneg _)
        have h123 := mul_le_mul h12 (abs_cosineNetworkFeature_le K0 wb x₃)
          (abs_nonneg _) (by positivity)
        have h1234 := mul_le_mul h123 (abs_cosineNetworkFeature_le K0 wb x₄)
          (abs_nonneg _) (by positivity)
        linarith [show Real.sqrt (2 * K0) * Real.sqrt (2 * K0) *
          Real.sqrt (2 * K0) * Real.sqrt (2 * K0) = Real.sqrt (2 * K0) ^ 4 by ring])
  rw [integral_prod _ hint]
  have hinner : ∀ w : ℝ,
      ∫ b, cosineNetworkFeature K0 (w, b) x₁ * cosineNetworkFeature K0 (w, b) x₂ *
        cosineNetworkFeature K0 (w, b) x₃ * cosineNetworkFeature K0 (w, b) x₄
        ∂uniformTwoPiMeasure =
      (K0 ^ 2 / 2) * (Real.cos (w * (x₁ + x₂ - x₃ - x₄)) +
        Real.cos (w * (x₁ - x₂ + x₃ - x₄)) + Real.cos (w * (x₁ - x₂ - x₃ + x₄))) := by
    intro w
    simp only [cosineNetworkFeature_def]
    have hfac : ∀ b : ℝ, Real.sqrt (2 * K0) * Real.cos (w * x₁ + b) *
        (Real.sqrt (2 * K0) * Real.cos (w * x₂ + b)) *
        (Real.sqrt (2 * K0) * Real.cos (w * x₃ + b)) *
        (Real.sqrt (2 * K0) * Real.cos (w * x₄ + b)) =
        (4 * K0 ^ 2) * (Real.cos (w * x₁ + b) * Real.cos (w * x₂ + b) *
          Real.cos (w * x₃ + b) * Real.cos (w * x₄ + b)) := by
      intro b
      calc Real.sqrt (2 * K0) * Real.cos (w * x₁ + b) *
              (Real.sqrt (2 * K0) * Real.cos (w * x₂ + b)) *
              (Real.sqrt (2 * K0) * Real.cos (w * x₃ + b)) *
              (Real.sqrt (2 * K0) * Real.cos (w * x₄ + b))
          = ((Real.sqrt (2 * K0) * Real.sqrt (2 * K0)) *
              (Real.sqrt (2 * K0) * Real.sqrt (2 * K0))) *
              (Real.cos (w * x₁ + b) * Real.cos (w * x₂ + b) *
                Real.cos (w * x₃ + b) * Real.cos (w * x₄ + b)) := by ring
        _ = (4 * K0 ^ 2) * (Real.cos (w * x₁ + b) * Real.cos (w * x₂ + b) *
              Real.cos (w * x₃ + b) * Real.cos (w * x₄ + b)) := by
              rw [Real.mul_self_sqrt (by positivity)]; ring
    simp_rw [hfac]
    rw [integral_const_mul, integral_cos_four_uniformTwoPi]
    have a1 : w * x₁ + w * x₂ - w * x₃ - w * x₄ = w * (x₁ + x₂ - x₃ - x₄) := by ring
    have a2 : w * x₁ - w * x₂ + w * x₃ - w * x₄ = w * (x₁ - x₂ + x₃ - x₄) := by ring
    have a3 : w * x₁ - w * x₂ - w * x₃ + w * x₄ = w * (x₁ - x₂ - x₃ + x₄) := by ring
    rw [a1, a2, a3]
    ring
  simp_rw [hinner]
  rw [integral_const_mul,
    integral_add (Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun w => by
      have h1 := Real.abs_cos_le_one (w * (x₁ + x₂ - x₃ - x₄))
      have h2 := Real.abs_cos_le_one (w * (x₁ - x₂ + x₃ - x₄))
      rw [Real.norm_eq_abs]; linarith [abs_add_le (Real.cos (w * (x₁ + x₂ - x₃ - x₄)))
        (Real.cos (w * (x₁ - x₂ + x₃ - x₄)))]))
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => by
        simpa using Real.abs_cos_le_one _)),
    integral_add (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => by
      simpa using Real.abs_cos_le_one _))
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => by
        simpa using Real.abs_cos_le_one _))]
  ring

end SingleFeatureMoments

section WidthExpansion

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

/-- Helper for integrating a product of functions over `Measure.pi (fun _ : Fin N => μ₀)`. -/
private theorem integral_pi_prod_factors {N : ℕ} (μ₀ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ₀] (h : Fin N → (ℝ × ℝ) → ℝ) :
    ∫ θ : Fin N → ℝ × ℝ, ∏ i : Fin N, h i (θ i) ∂(Measure.pi fun _ : Fin N => μ₀) =
      ∏ i : Fin N, ∫ wb, h i wb ∂μ₀ :=
  MeasureTheory.integral_fintype_prod_eq_prod h

private theorem prod_univ_eq_mul_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (i : α) :
    ∏ k : α, f k = f i * ∏ k ∈ Finset.univ \ {i}, f k := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]

/-- **Exact width-independent two-point function (`\label{eq:cos2pt}`):** The two-point function
of the cosine network is exact and independent of the width `N ≥ 1`:
`S₂^{(N)}(x, y) = K₀ 𝔼_w[cos(w (x - y))]`. -/
theorem cosineNetwork_twoPointFn_eq {N : ℕ} (hN : 1 ≤ N) {K0 : ℝ} (hK0 : 0 ≤ K0) (x y : ℝ) :
    ∫ θ, cosineNetworkField N K0 θ x * cosineNetworkField N K0 θ y
        ∂(cosineNetworkMeasure N ρ) =
      K0 * ∫ w, Real.cos (w * (x - y)) ∂ρ := by
  let μ₀ := ρ.prod uniformTwoPiMeasure
  have : IsProbabilityMeasure μ₀ := inferInstance
  have hbound : ∀ i : Fin N, Integrable (fun wb : ℝ × ℝ => cosineNetworkFeature K0 wb x) μ₀ :=
    fun _ => Integrable.of_bound (continuous_cosineNetworkFeature K0 x).aestronglyMeasurable
      (Real.sqrt (2 * K0))
      (ae_of_all _ fun wb => by simpa using abs_cosineNetworkFeature_le K0 wb x)
  have hbound_y : ∀ i : Fin N, Integrable (fun wb : ℝ × ℝ => cosineNetworkFeature K0 wb y) μ₀ :=
    fun _ => Integrable.of_bound (continuous_cosineNetworkFeature K0 y).aestronglyMeasurable
      (Real.sqrt (2 * K0))
      (ae_of_all _ fun wb => by simpa using abs_cosineNetworkFeature_le K0 wb y)
  have hbound_xy : ∀ i : Fin N, Integrable (fun wb : ℝ × ℝ =>
      cosineNetworkFeature K0 wb x * cosineNetworkFeature K0 wb y) μ₀ :=
    fun _ => Integrable.of_bound
      ((continuous_cosineNetworkFeature K0 x).mul
        (continuous_cosineNetworkFeature K0 y)).aestronglyMeasurable
      (Real.sqrt (2 * K0) * Real.sqrt (2 * K0))
      (ae_of_all _ fun wb => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_cosineNetworkFeature_le K0 wb x)
          (abs_cosineNetworkFeature_le K0 wb y) (abs_nonneg _) (Real.sqrt_nonneg _))
  have hexp : ∀ θ : Fin N → ℝ × ℝ,
      cosineNetworkField N K0 θ x * cosineNetworkField N K0 θ y =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          cosineNetworkFeature K0 (θ i) x * cosineNetworkFeature K0 (θ j) y := by
    intro θ
    simp only [cosineNetworkField_def]
    have hsq : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc (Real.sqrt (N : ℝ))⁻¹ * (∑ i, cosineNetworkFeature K0 (θ i) x) *
            ((Real.sqrt (N : ℝ))⁻¹ * (∑ j, cosineNetworkFeature K0 (θ j) y))
        = ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
            ((∑ i, cosineNetworkFeature K0 (θ i) x) * (∑ j, cosineNetworkFeature K0 (θ j) y)) := by
          ring
      _ = (N : ℝ)⁻¹ * ∑ i, ∑ j,
            cosineNetworkFeature K0 (θ i) x * cosineNetworkFeature K0 (θ j) y := by
          rw [hsq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_const_mul]
  have hint_pair : ∀ i j : Fin N, Integrable (fun θ : Fin N → ℝ × ℝ =>
      cosineNetworkFeature K0 (θ i) x * cosineNetworkFeature K0 (θ j) y)
      (cosineNetworkMeasure N ρ) := by
    intro i j
    have hcont_ij : Continuous (fun θ : Fin N → ℝ × ℝ =>
        cosineNetworkFeature K0 (θ i) x * cosineNetworkFeature K0 (θ j) y) :=
      ((continuous_cosineNetworkFeature K0 x).comp (continuous_apply i)).mul
        ((continuous_cosineNetworkFeature K0 y).comp (continuous_apply j))
    exact Integrable.of_bound hcont_ij.aestronglyMeasurable
      (Real.sqrt (2 * K0) * Real.sqrt (2 * K0))
      (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_cosineNetworkFeature_le K0 (θ i) x)
          (abs_cosineNetworkFeature_le K0 (θ j) y) (abs_nonneg _) (Real.sqrt_nonneg _))
  have hint_finset : ∀ (s : Finset (Fin N)) (h : Fin N → (Fin N → ℝ × ℝ) → ℝ),
      (∀ a ∈ s, Integrable (h a) (cosineNetworkMeasure N ρ)) →
      Integrable (fun θ => ∑ a ∈ s, h a θ) (cosineNetworkMeasure N ρ) := by
    intro s h hh
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hadd : (fun θ => ∑ b ∈ insert a s, h b θ) = h a + fun θ => ∑ b ∈ s, h b θ := by
        ext θ; simp [Finset.sum_insert ha]
      rw [hadd]
      exact (hh a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hh b (Finset.mem_insert_of_mem hb))
  have hsum_comm : ∀ (s : Finset (Fin N)) (h : Fin N → (Fin N → ℝ × ℝ) → ℝ),
      (∀ a ∈ s, Integrable (h a) (cosineNetworkMeasure N ρ)) →
      (∑ a ∈ s, ∫ θ, h a θ ∂(cosineNetworkMeasure N ρ)) =
        ∫ θ, (∑ a ∈ s, h a θ) ∂(cosineNetworkMeasure N ρ) := by
    intro s h hh
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih fun b hb => hh b (Finset.mem_insert_of_mem hb),
        ← integral_add (hh a (Finset.mem_insert_self a s))
          (hint_finset s h fun b hb => hh b (Finset.mem_insert_of_mem hb))]
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      simp [Finset.sum_insert ha]
  rw [← hsum_comm Finset.univ _ fun i _ => hint_finset Finset.univ _ fun j _ => hint_pair i j]
  simp_rw [← hsum_comm Finset.univ _ fun j _ => hint_pair _ j]
  have hterm : ∀ i j : Fin N,
      ∫ θ, cosineNetworkFeature K0 (θ i) x * cosineNetworkFeature K0 (θ j) y
          ∂(cosineNetworkMeasure N ρ) =
        if i = j then K0 * ∫ w, Real.cos (w * (x - y)) ∂ρ else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      let h : Fin N → (ℝ × ℝ) → ℝ := fun k wb =>
        if k = i then cosineNetworkFeature K0 wb x * cosineNetworkFeature K0 wb y else 1
      have hprod : (fun θ : Fin N → ℝ × ℝ =>
          cosineNetworkFeature K0 (θ i) x * cosineNetworkFeature K0 (θ i) y) =
          fun θ => ∏ k : Fin N, h k (θ k) := by
        ext θ
        simp [h]
      rw [hprod, cosineNetworkMeasure_def, integral_pi_prod_factors μ₀ h]
      rw [Finset.prod_eq_single i (fun k _ hki => by simp [h, hki])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      simp only [h, ↓reduceIte]
      exact singleFeature_twoPoint_eq ρ hK0 x y
    · let h : Fin N → (ℝ × ℝ) → ℝ := fun k wb =>
        if k = i then cosineNetworkFeature K0 wb x
        else if k = j then cosineNetworkFeature K0 wb y else 1
      have hprod : (fun θ : Fin N → ℝ × ℝ =>
          cosineNetworkFeature K0 (θ i) x * cosineNetworkFeature K0 (θ j) y) =
          fun θ => ∏ k : Fin N, h k (θ k) := by
        ext θ
        rw [prod_univ_eq_mul_sdiff (fun k => h k (θ k)) i]
        simp only [h, ↓reduceIte]
        congr 1
        rw [Finset.prod_eq_single j
          (fun k hk hkj => by
            have hki : k ≠ i := (Finset.mem_sdiff.mp hk).2 |> fun hmem =>
              by simpa using hmem
            simp [hki, hkj])
          (fun hj => absurd
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa [eq_comm] using hij⟩) hj)]
        simp [Ne.symm hij]
      rw [hprod, cosineNetworkMeasure_def, integral_pi_prod_factors μ₀ h]
      rw [prod_univ_eq_mul_sdiff (fun k => ∫ wb, h k wb ∂μ₀) i]
      simp only [h, ↓reduceIte]
      rw [singleFeature_mean_eq_zero ρ K0 x, zero_mul]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]

/-- **Degree-1 × degree-3 cross block four-point expansion:**
The four-point correlator of the cosine network expands exactly as
`𝔼[f_N(x₁) f_N(x₂) f_N(x₃) f_N(x₄)] = G_∞(x₁, x₂, x₃, x₄) + (1 / N) D(x₁, x₂, x₃, x₄)`
with zero `1/N²` term, where `D = M₄ - G_∞` is the connected single-feature four-point
cumulant. -/
theorem cosineNetwork_fourPoint_eq {N : ℕ} (hN : 1 ≤ N) {K0 : ℝ} (hK0 : 0 ≤ K0)
    (x₁ x₂ x₃ x₄ : ℝ) :
    ∫ θ, cosineNetworkField N K0 θ x₁ * cosineNetworkField N K0 θ x₂ *
        cosineNetworkField N K0 θ x₃ * cosineNetworkField N K0 θ x₄
        ∂(cosineNetworkMeasure N ρ) =
      let K : ℝ → ℝ := fun t => K0 * ∫ w, Real.cos (w * t) ∂ρ
      let G_inf : ℝ := K (x₁ - x₂) * K (x₃ - x₄) + K (x₁ - x₃) * K (x₂ - x₄) +
        K (x₁ - x₄) * K (x₂ - x₃)
      let M4 : ℝ := (K0 / 2) * (K (x₁ + x₂ - x₃ - x₄) +
        K (x₁ - x₂ + x₃ - x₄) + K (x₁ - x₂ - x₃ + x₄))
      G_inf + (N : ℝ)⁻¹ * (M4 - G_inf) := by
  dsimp only
  let μ₀ := ρ.prod uniformTwoPiMeasure
  have : IsProbabilityMeasure μ₀ := inferInstance
  let g : ℝ → Fin N → (ℝ × ℝ) → ℝ := fun x _ wb => cosineNetworkFeature K0 wb x
  have hg_cont : ∀ x : ℝ, Continuous (fun wb : ℝ × ℝ => cosineNetworkFeature K0 wb x) :=
    fun x => continuous_cosineNetworkFeature K0 x
  -- Compute the expectation of a single 4-tuple `(i₁, i₂, i₃, i₄)` of neuron indices.
  have htuple : ∀ i₁ i₂ i₃ i₄ : Fin N,
      ∫ θ, g x₁ i₁ (θ i₁) * g x₂ i₂ (θ i₂) * g x₃ i₃ (θ i₃) * g x₄ i₄ (θ i₄)
          ∂(cosineNetworkMeasure N ρ) =
        let K : ℝ → ℝ := fun t => K0 * ∫ w, Real.cos (w * t) ∂ρ
        let M4 : ℝ := (K0 / 2) * (K (x₁ + x₂ - x₃ - x₄) +
          K (x₁ - x₂ + x₃ - x₄) + K (x₁ - x₂ - x₃ + x₄))
        if i₁ = i₂ ∧ i₂ = i₃ ∧ i₃ = i₄ then M4
        else if i₁ = i₂ ∧ i₃ = i₄ ∧ i₁ ≠ i₃ then K (x₁ - x₂) * K (x₃ - x₄)
        else if i₁ = i₃ ∧ i₂ = i₄ ∧ i₁ ≠ i₂ then K (x₁ - x₃) * K (x₂ - x₄)
        else if i₁ = i₄ ∧ i₂ = i₃ ∧ i₁ ≠ i₂ then K (x₁ - x₄) * K (x₂ - x₃)
        else 0 := by
    intro i₁ i₂ i₃ i₄
    dsimp only
    let fac : Fin N → (ℝ × ℝ) → ℝ := fun k wb =>
      (if k = i₁ then g x₁ k wb else 1) * (if k = i₂ then g x₂ k wb else 1) *
      (if k = i₃ then g x₃ k wb else 1) * (if k = i₄ then g x₄ k wb else 1)
    have hprod_eq : (fun θ : Fin N → ℝ × ℝ =>
        g x₁ i₁ (θ i₁) * g x₂ i₂ (θ i₂) * g x₃ i₃ (θ i₃) * g x₄ i₄ (θ i₄)) =
        fun θ => ∏ k : Fin N, fac k (θ k) := by
      ext θ
      simp only [fac, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hfac_int : ∀ k : Fin N, Integrable (fac k) μ₀ := by
      intro k
      let B : ℝ := max 1 (Real.sqrt (2 * K0))
      have hB1 : 1 ≤ B := le_max_left _ _
      have hB2 : Real.sqrt (2 * K0) ≤ B := le_max_right _ _
      have hB_nonneg : 0 ≤ B := by positivity
      have h1c : Continuous (fun wb : ℝ × ℝ => if k = i₁ then g x₁ k wb else 1) := by
        dsimp only [g]; split_ifs
        · exact hg_cont x₁
        · exact continuous_const
      have h2c : Continuous (fun wb : ℝ × ℝ => if k = i₂ then g x₂ k wb else 1) := by
        dsimp only [g]; split_ifs
        · exact hg_cont x₂
        · exact continuous_const
      have h3c : Continuous (fun wb : ℝ × ℝ => if k = i₃ then g x₃ k wb else 1) := by
        dsimp only [g]; split_ifs
        · exact hg_cont x₃
        · exact continuous_const
      have h4c : Continuous (fun wb : ℝ × ℝ => if k = i₄ then g x₄ k wb else 1) := by
        dsimp only [g]; split_ifs
        · exact hg_cont x₄
        · exact continuous_const
      have hmeas : AEStronglyMeasurable (fac k) μ₀ :=
        (((h1c.mul h2c).mul h3c).mul h4c).aestronglyMeasurable
      refine Integrable.of_bound hmeas (B ^ 4) (ae_of_all _ fun wb => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hb : ∀ (p : Prop) [Decidable p] (x : ℝ),
          |if p then cosineNetworkFeature K0 wb x else 1| ≤ B := by
        intro p _ x
        split_ifs
        · exact le_trans (abs_cosineNetworkFeature_le K0 wb x) hB2
        · simpa using hB1
      dsimp only [fac, g]
      have h12 := mul_le_mul (hb (k = i₁) x₁) (hb (k = i₂) x₂) (abs_nonneg _) hB_nonneg
      have h123 := mul_le_mul h12 (hb (k = i₃) x₃) (abs_nonneg _) (by positivity)
      have h1234 := mul_le_mul h123 (hb (k = i₄) x₄) (abs_nonneg _) (by positivity)
      linarith [show B * B * B * B = B ^ 4 by ring]
    rw [hprod_eq, cosineNetworkMeasure_def, integral_pi_prod_factors μ₀ fac]
    -- Case split on equality pattern among `(i₁, i₂, i₃, i₄)`
    by_cases h12 : i₁ = i₂ <;> by_cases h13 : i₁ = i₃ <;> by_cases h14 : i₁ = i₄
    · subst h12; subst h13; subst h14
      simp only [↓reduceIte, and_self]
      rw [Finset.prod_eq_single i₁ (fun k _ hki => by simp [fac, hki])
        (fun h => absurd (Finset.mem_univ i₁) h)]
      simp only [fac, ↓reduceIte]
      exact singleFeature_fourPoint_eq ρ hK0 x₁ x₂ x₃ x₄
    · -- `i₁ = i₂ = i₃ ≠ i₄`: index `i₄` appears once, so `∫ fac i₄ = 0`
      subst h12; subst h13
      have hne4 : i₄ ≠ i₁ := Ne.symm h14
      simp only [h14, and_false, false_and, ↓reduceIte]
      rw [prod_univ_eq_mul_sdiff _ i₄]
      have hf4 : ∫ wb, fac i₄ wb ∂μ₀ = 0 := by
        have : fac i₄ = g x₄ i₄ := by ext wb; simp [fac, hne4]
        rw [this]; exact singleFeature_mean_eq_zero ρ K0 x₄
      rw [hf4, zero_mul]
    · -- `i₁ = i₂ = i₄ ≠ i₃`: index `i₃` appears once
      subst h12; subst h14
      have hne3 : i₃ ≠ i₁ := Ne.symm h13
      simp only [h13, hne3, and_false, false_and, ↓reduceIte]
      rw [prod_univ_eq_mul_sdiff _ i₃]
      have hf3 : ∫ wb, fac i₃ wb ∂μ₀ = 0 := by
        have : fac i₃ = g x₃ i₃ := by ext wb; simp [fac, hne3]
        rw [this]; exact singleFeature_mean_eq_zero ρ K0 x₃
      rw [hf3, zero_mul]
    · -- `i₁ = i₂`, `i₁ ≠ i₃`, `i₁ ≠ i₄`
      subst h12
      by_cases h34 : i₃ = i₄
      · subst h34
        have hne3 : i₃ ≠ i₁ := Ne.symm h13
        simp only [h13, true_and, and_false, false_and, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [prod_univ_eq_mul_sdiff _ i₁]
        have hf1 : ∫ wb, fac i₁ wb ∂μ₀ = K0 * ∫ w, Real.cos (w * (x₁ - x₂)) ∂ρ := by
          have : fac i₁ = fun wb => g x₁ i₁ wb * g x₂ i₁ wb := by ext wb; simp [fac, h13]
          rw [this]; exact singleFeature_twoPoint_eq ρ hK0 x₁ x₂
        have hi3_mem : i₃ ∈ Finset.univ \ {i₁} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₃, by simpa using hne3⟩
        rw [← Finset.mul_prod_erase (Finset.univ \ {i₁}) _ hi3_mem]
        have hf3 : ∫ wb, fac i₃ wb ∂μ₀ = K0 * ∫ w, Real.cos (w * (x₃ - x₄)) ∂ρ := by
          have : fac i₃ = fun wb => g x₃ i₃ wb * g x₄ i₃ wb := by ext wb; simp [fac, hne3]
          rw [this]; exact singleFeature_twoPoint_eq ρ hK0 x₃ x₄
        have hrest : ∏ k ∈ (Finset.univ \ {i₁}).erase i₃, ∫ wb, fac k wb ∂μ₀ = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hk3 : k ≠ i₃ := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ i₁ := by simpa using (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk).2).2
          have : fac k = fun _ => 1 := by ext wb; simp [fac, hk1, hk3]
          rw [this, MeasureTheory.integral_const, probReal_univ, one_smul]
        rw [hf1, hf3, hrest, mul_one]
      · -- `i₃` appears once
        have hne3 : i₃ ≠ i₁ := Ne.symm h13
        simp only [h13, h34, and_false, false_and, ↓reduceIte]
        rw [prod_univ_eq_mul_sdiff _ i₃]
        have hf3 : ∫ wb, fac i₃ wb ∂μ₀ = 0 := by
          have : fac i₃ = g x₃ i₃ := by ext wb; simp [fac, hne3, h34]
          rw [this]; exact singleFeature_mean_eq_zero ρ K0 x₃
        rw [hf3, zero_mul]
    · -- `i₁ ≠ i₂`, `i₁ = i₃`, `i₁ = i₄`: `i₂` appears once
      subst h13; subst h14
      have hne2 : i₂ ≠ i₁ := Ne.symm h12
      simp only [h12, hne2, and_false, false_and, ↓reduceIte]
      rw [prod_univ_eq_mul_sdiff _ i₂]
      have hf2 : ∫ wb, fac i₂ wb ∂μ₀ = 0 := by
        have : fac i₂ = g x₂ i₂ := by ext wb; simp [fac, hne2]
        rw [this]; exact singleFeature_mean_eq_zero ρ K0 x₂
      rw [hf2, zero_mul]
    · -- `i₁ ≠ i₂`, `i₁ = i₃`, `i₁ ≠ i₄`
      subst h13
      by_cases h24 : i₂ = i₄
      · subst h24
        have hne2 : i₂ ≠ i₁ := Ne.symm h12
        simp only [h12, true_and, and_false, false_and, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [prod_univ_eq_mul_sdiff _ i₁]
        have hf1 : ∫ wb, fac i₁ wb ∂μ₀ = K0 * ∫ w, Real.cos (w * (x₁ - x₃)) ∂ρ := by
          have : fac i₁ = fun wb => g x₁ i₁ wb * g x₃ i₁ wb := by ext wb; simp [fac, h12]
          rw [this]; exact singleFeature_twoPoint_eq ρ hK0 x₁ x₃
        have hi2_mem : i₂ ∈ Finset.univ \ {i₁} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, by simpa using hne2⟩
        rw [← Finset.mul_prod_erase (Finset.univ \ {i₁}) _ hi2_mem]
        have hf2 : ∫ wb, fac i₂ wb ∂μ₀ = K0 * ∫ w, Real.cos (w * (x₂ - x₄)) ∂ρ := by
          have : fac i₂ = fun wb => g x₂ i₂ wb * g x₄ i₂ wb := by ext wb; simp [fac, hne2]
          rw [this]; exact singleFeature_twoPoint_eq ρ hK0 x₂ x₄
        have hrest : ∏ k ∈ (Finset.univ \ {i₁}).erase i₂, ∫ wb, fac k wb ∂μ₀ = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ i₁ := by simpa using (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk).2).2
          have : fac k = fun _ => 1 := by ext wb; simp [fac, hk1, hk2]
          rw [this, MeasureTheory.integral_const, probReal_univ, one_smul]
        rw [hf1, hf2, hrest, mul_one]
      · have hne2 : i₂ ≠ i₁ := Ne.symm h12
        simp only [h12, h14, hne2, h24, and_false, false_and, ↓reduceIte]
        rw [prod_univ_eq_mul_sdiff _ i₂]
        have hf2 : ∫ wb, fac i₂ wb ∂μ₀ = 0 := by
          have : fac i₂ = g x₂ i₂ := by ext wb; simp [fac, hne2, h24]
          rw [this]; exact singleFeature_mean_eq_zero ρ K0 x₂
        rw [hf2, zero_mul]
    · -- `i₁ ≠ i₂`, `i₁ ≠ i₃`, `i₁ = i₄`
      subst h14
      by_cases h23 : i₂ = i₃
      · subst h23
        have hne2 : i₂ ≠ i₁ := Ne.symm h12
        simp only [h12, true_and, false_and, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [prod_univ_eq_mul_sdiff _ i₁]
        have hf1 : ∫ wb, fac i₁ wb ∂μ₀ = K0 * ∫ w, Real.cos (w * (x₁ - x₄)) ∂ρ := by
          have : fac i₁ = fun wb => g x₁ i₁ wb * g x₄ i₁ wb := by ext wb; simp [fac, h12]
          rw [this]; exact singleFeature_twoPoint_eq ρ hK0 x₁ x₄
        have hi2_mem : i₂ ∈ Finset.univ \ {i₁} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, by simpa using hne2⟩
        rw [← Finset.mul_prod_erase (Finset.univ \ {i₁}) _ hi2_mem]
        have hf2 : ∫ wb, fac i₂ wb ∂μ₀ = K0 * ∫ w, Real.cos (w * (x₂ - x₃)) ∂ρ := by
          have : fac i₂ = fun wb => g x₂ i₂ wb * g x₃ i₂ wb := by ext wb; simp [fac, hne2]
          rw [this]; exact singleFeature_twoPoint_eq ρ hK0 x₂ x₃
        have hrest : ∏ k ∈ (Finset.univ \ {i₁}).erase i₂, ∫ wb, fac k wb ∂μ₀ = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ i₁ := by simpa using (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk).2).2
          have : fac k = fun _ => 1 := by ext wb; simp [fac, hk1, hk2]
          rw [this, MeasureTheory.integral_const, probReal_univ, one_smul]
        rw [hf1, hf2, hrest, mul_one]
      · have hne2 : i₂ ≠ i₁ := Ne.symm h12
        simp only [h12, h13, hne2, h23, and_false, false_and, ↓reduceIte]
        rw [prod_univ_eq_mul_sdiff _ i₂]
        have hf2 : ∫ wb, fac i₂ wb ∂μ₀ = 0 := by
          have : fac i₂ = g x₂ i₂ := by ext wb; simp [fac, hne2, h23]
          rw [this]; exact singleFeature_mean_eq_zero ρ K0 x₂
        rw [hf2, zero_mul]
    · -- `i₁ ≠ i₂`, `i₁ ≠ i₃`, `i₁ ≠ i₄`: index `i₁` appears once!
      simp only [h12, h13, h14, false_and, ↓reduceIte]
      rw [prod_univ_eq_mul_sdiff _ i₁]
      have hf1 : ∫ wb, fac i₁ wb ∂μ₀ = 0 := by
        have : fac i₁ = g x₁ i₁ := by ext wb; simp [fac, h12, h13, h14]
        rw [this]; exact singleFeature_mean_eq_zero ρ K0 x₁
      rw [hf1, zero_mul]
  -- Now sum `htuple` over `(i₁, i₂, i₃, i₄) : (Fin N)^4` and multiply by `(N : ℝ)⁻¹ ^ 2`
  have hexp : ∀ θ : Fin N → ℝ × ℝ,
      cosineNetworkField N K0 θ x₁ * cosineNetworkField N K0 θ x₂ *
        cosineNetworkField N K0 θ x₃ * cosineNetworkField N K0 θ x₄ =
        ((N : ℝ) ^ 2)⁻¹ * ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N, ∑ i₄ : Fin N,
          g x₁ i₁ (θ i₁) * g x₂ i₂ (θ i₂) * g x₃ i₃ (θ i₃) * g x₄ i₄ (θ i₄) := by
    intro θ
    simp only [cosineNetworkField_def, g]
    have h4 : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ *
        (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = ((N : ℝ) ^ 2)⁻¹ := by
      have hs : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ *
              (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹
          = ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)))⁻¹ := by ring
        _ = ((N : ℝ) ^ 2)⁻¹ := by rw [hs]; ring
    have hprod_sum : (∑ i₁, cosineNetworkFeature K0 (θ i₁) x₁) *
        (∑ i₂, cosineNetworkFeature K0 (θ i₂) x₂) *
        (∑ i₃, cosineNetworkFeature K0 (θ i₃) x₃) *
        (∑ i₄, cosineNetworkFeature K0 (θ i₄) x₄) =
        ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄,
          cosineNetworkFeature K0 (θ i₁) x₁ * cosineNetworkFeature K0 (θ i₂) x₂ *
            cosineNetworkFeature K0 (θ i₃) x₃ * cosineNetworkFeature K0 (θ i₄) x₄ := by
      calc (∑ i₁, cosineNetworkFeature K0 (θ i₁) x₁) *
            (∑ i₂, cosineNetworkFeature K0 (θ i₂) x₂) *
            (∑ i₃, cosineNetworkFeature K0 (θ i₃) x₃) *
            (∑ i₄, cosineNetworkFeature K0 (θ i₄) x₄)
          = (∑ i₁, ∑ i₂, cosineNetworkFeature K0 (θ i₁) x₁ *
              cosineNetworkFeature K0 (θ i₂) x₂) *
            (∑ i₃, cosineNetworkFeature K0 (θ i₃) x₃) *
            (∑ i₄, cosineNetworkFeature K0 (θ i₄) x₄) := by rw [Finset.sum_mul_sum]
        _ = (∑ i₁, ∑ i₂, ∑ i₃, cosineNetworkFeature K0 (θ i₁) x₁ *
              cosineNetworkFeature K0 (θ i₂) x₂ *
              cosineNetworkFeature K0 (θ i₃) x₃) *
            (∑ i₄, cosineNetworkFeature K0 (θ i₄) x₄) := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄,
              cosineNetworkFeature K0 (θ i₁) x₁ * cosineNetworkFeature K0 (θ i₂) x₂ *
                cosineNetworkFeature K0 (θ i₃) x₃ * cosineNetworkFeature K0 (θ i₄) x₄ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₃ _ => ?_
              rw [Finset.mul_sum]
    calc (Real.sqrt (N : ℝ))⁻¹ * (∑ i₁, cosineNetworkFeature K0 (θ i₁) x₁) *
            ((Real.sqrt (N : ℝ))⁻¹ * (∑ i₂, cosineNetworkFeature K0 (θ i₂) x₂)) *
            ((Real.sqrt (N : ℝ))⁻¹ * (∑ i₃, cosineNetworkFeature K0 (θ i₃) x₃)) *
            ((Real.sqrt (N : ℝ))⁻¹ * (∑ i₄, cosineNetworkFeature K0 (θ i₄) x₄))
        = ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ *
            (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
            ((∑ i₁, cosineNetworkFeature K0 (θ i₁) x₁) *
             (∑ i₂, cosineNetworkFeature K0 (θ i₂) x₂) *
             (∑ i₃, cosineNetworkFeature K0 (θ i₃) x₃) *
             (∑ i₄, cosineNetworkFeature K0 (θ i₄) x₄)) := by ring
      _ = ((N : ℝ) ^ 2)⁻¹ * ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄,
            cosineNetworkFeature K0 (θ i₁) x₁ * cosineNetworkFeature K0 (θ i₂) x₂ *
              cosineNetworkFeature K0 (θ i₃) x₃ * cosineNetworkFeature K0 (θ i₄) x₄ := by
          rw [h4, hprod_sum]
  have : IsProbabilityMeasure (cosineNetworkMeasure N ρ) :=
    instIsProbabilityMeasureCosineNetworkMeasure N ρ
  have hint_4 : ∀ i₁ i₂ i₃ i₄ : Fin N, Integrable (fun θ : Fin N → ℝ × ℝ =>
      g x₁ i₁ (θ i₁) * g x₂ i₂ (θ i₂) * g x₃ i₃ (θ i₃) * g x₄ i₄ (θ i₄))
      (cosineNetworkMeasure N ρ) := by
    intro i₁ i₂ i₃ i₄
    have hcont4 : Continuous (fun θ : Fin N → ℝ × ℝ =>
        g x₁ i₁ (θ i₁) * g x₂ i₂ (θ i₂) * g x₃ i₃ (θ i₃) * g x₄ i₄ (θ i₄)) := by
      dsimp only [g]
      exact ((((hg_cont x₁).comp (continuous_apply i₁)).mul
        ((hg_cont x₂).comp (continuous_apply i₂))).mul
        ((hg_cont x₃).comp (continuous_apply i₃))).mul
        ((hg_cont x₄).comp (continuous_apply i₄))
    refine Integrable.of_bound hcont4.aestronglyMeasurable (Real.sqrt (2 * K0) ^ 4)
      (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have h12 := mul_le_mul (abs_cosineNetworkFeature_le K0 (θ i₁) x₁)
          (abs_cosineNetworkFeature_le K0 (θ i₂) x₂) (abs_nonneg _) (Real.sqrt_nonneg _)
        have h123 := mul_le_mul h12 (abs_cosineNetworkFeature_le K0 (θ i₃) x₃)
          (abs_nonneg _) (by positivity)
        have h1234 := mul_le_mul h123 (abs_cosineNetworkFeature_le K0 (θ i₄) x₄)
          (abs_nonneg _) (by positivity)
        linarith [show Real.sqrt (2 * K0) * Real.sqrt (2 * K0) *
          Real.sqrt (2 * K0) * Real.sqrt (2 * K0) = Real.sqrt (2 * K0) ^ 4 by ring])
  have hint_finset : ∀ (s : Finset (Fin N)) (h : Fin N → (Fin N → ℝ × ℝ) → ℝ),
      (∀ a ∈ s, Integrable (h a) (cosineNetworkMeasure N ρ)) →
      Integrable (fun θ => ∑ a ∈ s, h a θ) (cosineNetworkMeasure N ρ) := by
    intro s h hh
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hadd : (fun θ => ∑ b ∈ insert a s, h b θ) = h a + fun θ => ∑ b ∈ s, h b θ := by
        ext θ; simp [Finset.sum_insert ha]
      rw [hadd]
      exact (hh a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hh b (Finset.mem_insert_of_mem hb))
  have hsum_comm : ∀ (s : Finset (Fin N)) (h : Fin N → (Fin N → ℝ × ℝ) → ℝ),
      (∀ a ∈ s, Integrable (h a) (cosineNetworkMeasure N ρ)) →
      (∑ a ∈ s, ∫ θ, h a θ ∂(cosineNetworkMeasure N ρ)) =
        ∫ θ, (∑ a ∈ s, h a θ) ∂(cosineNetworkMeasure N ρ) := by
    intro s h hh
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih fun b hb => hh b (Finset.mem_insert_of_mem hb),
        ← integral_add (hh a (Finset.mem_insert_self a s))
          (hint_finset s h fun b hb => hh b (Finset.mem_insert_of_mem hb))]
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      simp [Finset.sum_insert ha]
  simp_rw [hexp]
  rw [integral_const_mul,
    ← hsum_comm Finset.univ _ fun i₁ _ =>
      hint_finset Finset.univ _ fun i₂ _ =>
        hint_finset Finset.univ _ fun i₃ _ =>
          hint_finset Finset.univ _ fun i₄ _ => hint_4 i₁ i₂ i₃ i₄]
  simp_rw [← hsum_comm Finset.univ _ fun i₂ _ =>
      hint_finset Finset.univ _ fun i₃ _ =>
        hint_finset Finset.univ _ fun i₄ _ => hint_4 _ i₂ i₃ i₄,
    ← hsum_comm Finset.univ _ fun i₃ _ =>
      hint_finset Finset.univ _ fun i₄ _ => hint_4 _ _ i₃ i₄,
    ← hsum_comm Finset.univ _ fun i₄ _ => hint_4 _ _ _ i₄, htuple]
  -- Evaluate the finite sums over `Fin N`
  let K : ℝ → ℝ := fun t => K0 * ∫ w, Real.cos (w * t) ∂ρ
  let M4 : ℝ := (K0 / 2) * (K (x₁ + x₂ - x₃ - x₄) +
    K (x₁ - x₂ + x₃ - x₄) + K (x₁ - x₂ - x₃ + x₄))
  let term : Fin N → Fin N → Fin N → Fin N → ℝ := fun i₁ i₂ i₃ i₄ =>
    if i₁ = i₂ ∧ i₂ = i₃ ∧ i₃ = i₄ then M4
    else if i₁ = i₂ ∧ i₃ = i₄ ∧ i₁ ≠ i₃ then K (x₁ - x₂) * K (x₃ - x₄)
    else if i₁ = i₃ ∧ i₂ = i₄ ∧ i₁ ≠ i₂ then K (x₁ - x₃) * K (x₂ - x₄)
    else if i₁ = i₄ ∧ i₂ = i₃ ∧ i₁ ≠ i₂ then K (x₁ - x₄) * K (x₂ - x₃)
    else 0
  have hsum : ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N, ∑ i₄ : Fin N,
      term i₁ i₂ i₃ i₄ =
      (N : ℝ) * M4 + ((N : ℝ) * ((N : ℝ) - 1)) *
        (K (x₁ - x₂) * K (x₃ - x₄) + K (x₁ - x₃) * K (x₂ - x₄) +
          K (x₁ - x₄) * K (x₂ - x₃)) := by
    have hinner_i₁ : ∀ i₁ : Fin N,
        ∑ i₂ : Fin N, ∑ i₃ : Fin N, ∑ i₄ : Fin N, term i₁ i₂ i₃ i₄ =
        M4 + ((N : ℝ) - 1) * (K (x₁ - x₂) * K (x₃ - x₄) +
          K (x₁ - x₃) * K (x₂ - x₄) + K (x₁ - x₄) * K (x₂ - x₃)) := by
      intro i₁
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.sdiff_singleton_eq_erase]
      -- Case `i₂ = i₁`:
      have h_eq1 : ∑ i₃ : Fin N, ∑ i₄ : Fin N, term i₁ i₁ i₃ i₄ =
          M4 + ((N : ℝ) - 1) * (K (x₁ - x₂) * K (x₃ - x₄)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.sdiff_singleton_eq_erase]
        have h31 : ∑ i₄ : Fin N, term i₁ i₁ i₁ i₄ = M4 := by
          rw [Finset.sum_eq_single i₁ (fun i₄ _ h41 => by simp [term, Ne.symm h41])
            (fun h => absurd (Finset.mem_univ i₁) h)]
          simp [term]
        have h3ne : ∑ i₃ ∈ Finset.univ \ {i₁}, ∑ i₄ : Fin N, term i₁ i₁ i₃ i₄ =
            ((N : ℝ) - 1) * (K (x₁ - x₂) * K (x₃ - x₄)) := by
          have hterm3 : ∀ i₃ ∈ Finset.univ \ {i₁},
              ∑ i₄ : Fin N, term i₁ i₁ i₃ i₄ = K (x₁ - x₂) * K (x₃ - x₄) := by
            intro i₃ hi₃
            have h13 : i₁ ≠ i₃ := Ne.symm (by simpa using (Finset.mem_sdiff.mp hi₃).2)
            rw [Finset.sum_eq_single i₃ (fun i₄ _ h43 => by simp [term, h13, Ne.symm h43])
              (fun h => absurd (Finset.mem_univ i₃) h)]
            simp [term, h13]
          rw [Finset.sum_congr rfl hterm3, Finset.sum_const, Finset.card_sdiff,
            Finset.card_univ, Fintype.card_fin, Finset.inter_univ, Finset.card_singleton,
            nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
        rw [h31, h3ne]
      -- Case `i₂ ≠ i₁`:
      have h_ne1 : ∑ i₂ ∈ Finset.univ \ {i₁}, ∑ i₃ : Fin N, ∑ i₄ : Fin N,
          term i₁ i₂ i₃ i₄ =
          ((N : ℝ) - 1) * (K (x₁ - x₃) * K (x₂ - x₄) + K (x₁ - x₄) * K (x₂ - x₃)) := by
        have hterm2 : ∀ i₂ ∈ Finset.univ \ {i₁},
            ∑ i₃ : Fin N, ∑ i₄ : Fin N, term i₁ i₂ i₃ i₄ =
            K (x₁ - x₃) * K (x₂ - x₄) + K (x₁ - x₄) * K (x₂ - x₃) := by
          intro i₂ hi₂
          have h12 : i₁ ≠ i₂ := Ne.symm (by simpa using (Finset.mem_sdiff.mp hi₂).2)
          have h21 : i₂ ≠ i₁ := Ne.symm h12
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
            ← Finset.sdiff_singleton_eq_erase]
          have h3_i1 : ∑ i₄ : Fin N, term i₁ i₂ i₁ i₄ = K (x₁ - x₃) * K (x₂ - x₄) := by
            rw [Finset.sum_eq_single i₂ (fun i₄ _ h42 => by simp [term, h12, h21, Ne.symm h42])
              (fun h => absurd (Finset.mem_univ i₂) h)]
            simp [term, h12]
          have h3_not_i1 : ∑ i₃ ∈ Finset.univ \ {i₁}, ∑ i₄ : Fin N,
              term i₁ i₂ i₃ i₄ = K (x₁ - x₄) * K (x₂ - x₃) := by
            rw [Finset.sum_eq_single i₂
              (fun i₃ hi₃ h32 => by
                have h13 : i₁ ≠ i₃ := Ne.symm (by simpa using (Finset.mem_sdiff.mp hi₃).2)
                simp [term, h12, h13, Ne.symm h32])
              (fun h => absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, by simpa using h21⟩) h)]
            rw [Finset.sum_eq_single i₁ (fun i₄ _ h41 => by simp [term, h12, Ne.symm h41])
              (fun h => absurd (Finset.mem_univ i₁) h)]
            simp [term, h12]
          rw [h3_i1, h3_not_i1]
        rw [Finset.sum_congr rfl hterm2, Finset.sum_const, Finset.card_sdiff,
          Finset.card_univ, Fintype.card_fin, Finset.inter_univ, Finset.card_singleton,
          nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      rw [h_eq1, h_ne1]
      ring
    simp_rw [hinner_i₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have halg : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * M4 + ((N : ℝ) * ((N : ℝ) - 1)) *
      (K (x₁ - x₂) * K (x₃ - x₄) + K (x₁ - x₃) * K (x₂ - x₄) +
        K (x₁ - x₄) * K (x₂ - x₃))) =
      (K (x₁ - x₂) * K (x₃ - x₄) + K (x₁ - x₃) * K (x₂ - x₄) +
        K (x₁ - x₄) * K (x₂ - x₃)) +
      (N : ℝ)⁻¹ * (M4 - (K (x₁ - x₂) * K (x₃ - x₄) + K (x₁ - x₃) * K (x₂ - x₄) +
        K (x₁ - x₄) * K (x₂ - x₃))) := by
    field_simp [hNne]
    ring
  exact halg

/-- Connected four-point single-feature cumulant at `(-t_p, t₁, t₁, T)` equals
`(K₀ / 2) * K(T - t_p - 2 t₁) - 2 K(t_p + t₁) K(T - t₁) + (K₀ - K(0)) K(t_p + T)` for an even
kernel `K`. -/
theorem cosineNetwork_connectedFourPoint_special (K : ℝ → ℝ) (hKeven : ∀ t, K (-t) = K t)
    (K0 t_p t₁ T : ℝ) :
    let M4 : ℝ := (K0 / 2) * (K (-t_p + t₁ - t₁ - T) +
      K (-t_p - t₁ + t₁ - T) + K (-t_p - t₁ - t₁ + T))
    let G_inf : ℝ := K (-t_p - t₁) * K (t₁ - T) + K (-t_p - t₁) * K (t₁ - T) +
      K (-t_p - T) * K (t₁ - t₁)
    M4 - G_inf = (K0 / 2) * K (T - t_p - 2 * t₁) - 2 * K (t_p + t₁) * K (T - t₁) +
      (K0 - K 0) * K (t_p + T) := by
  dsimp only
  have h1 : K (-t_p + t₁ - t₁ - T) = K (t_p + T) := by
    have : -t_p + t₁ - t₁ - T = -(t_p + T) := by ring
    rw [this, hKeven]
  have h2 : K (-t_p - t₁ + t₁ - T) = K (t_p + T) := by
    have : -t_p - t₁ + t₁ - T = -(t_p + T) := by ring
    rw [this, hKeven]
  have h3 : K (-t_p - t₁ - t₁ + T) = K (T - t_p - 2 * t₁) := by
    congr 1; ring
  have h4 : K (-t_p - t₁) = K (t_p + t₁) := by
    have : -t_p - t₁ = -(t_p + t₁) := by ring
    rw [this, hKeven]
  have h5 : K (t₁ - T) = K (T - t₁) := by
    have : t₁ - T = -(T - t₁) := by ring
    rw [this, hKeven]
  have h6 : K (-t_p - T) = K (t_p + T) := by
    have : -t_p - T = -(t_p + T) := by ring
    rw [this, hKeven]
  have h7 : K (t₁ - t₁) = K 0 := by
    congr 1; ring
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

/-- For `m > 0`, the Cauchy density `w ↦ m / (π (w² + m²))` has cosine transform
`∫ w, (m / (π (w² + m²))) cos(w t) = exp(-m |t|)`. -/
theorem cauchyWeight_integral_cos {m : ℝ} (hm : 0 < m) (t : ℝ) :
    ∫ w : ℝ, (m / (Real.pi * (w ^ 2 + m ^ 2))) * Real.cos (w * t) = Real.exp (-m * |t|) := by
  have hint_real : Integrable (fun s : ℝ => Real.exp (-m * |s|)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_exp_mul_Iic hm 0).congr_fun
        (fun s (hs : s ≤ 0) => by rw [abs_of_nonpos hs]; ring_nf) measurableSet_Iic
    · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0).congr_fun
        (fun s (hs : 0 < s) => by rw [abs_of_pos hs]) measurableSet_Ioi
  have hint_f : Integrable (fun s : ℝ => ((Real.exp (-m * |s|) : ℝ) : ℂ)) := hint_real.ofReal
  have hft : ∀ ξ : ℝ, 𝓕 (fun s : ℝ => ((Real.exp (-m * |s|) : ℝ) : ℂ)) ξ =
      ((2 * m / (m ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
    intro ξ
    have hint_prod : Integrable (fun s : ℝ => Complex.exp (-2 * Real.pi * Complex.I * s * ξ) *
        ((Real.exp (-m * |s|) : ℝ) : ℂ)) := by
      refine hint_f.norm.mono' (by fun_prop) (ae_of_all _ fun s => ?_)
      rw [norm_mul]
      have h1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (ξ : ℂ))‖ = 1 := by
        have : -2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (ξ : ℂ) =
            ((-2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    have hf_eq : 𝓕 (fun s : ℝ => ((Real.exp (-m * |s|) : ℝ) : ℂ)) ξ =
        ∫ s : ℝ, Complex.exp (-2 * Real.pi * Complex.I * s * ξ) *
          ((Real.exp (-m * |s|) : ℝ) : ℂ) := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 2; push_cast; ring
    have hne1 : (m : ℂ) + 2 * Real.pi * ξ * Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hne2 : (m : ℂ) - 2 * Real.pi * ξ * Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hpos : ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * s * ξ) *
        ((Real.exp (-m * |s|) : ℝ) : ℂ) =
        1 / ((m : ℂ) + 2 * Real.pi * ξ * Complex.I) := by
      have heq : Set.EqOn (fun s : ℝ => Complex.exp (-2 * Real.pi * Complex.I * s * ξ) *
          ((Real.exp (-m * |s|) : ℝ) : ℂ))
          (fun s : ℝ => Complex.exp (-((m : ℂ) + 2 * Real.pi * ξ * Complex.I) * s))
          (Set.Ioi (0 : ℝ)) := by
        intro s (hs : 0 < s)
        dsimp only
        rw [abs_of_pos hs, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hre_neg : (-(m : ℂ) - 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I).re < 0 := by
        simp [hm]
      have hlim := integral_exp_mul_complex_Ioi hre_neg 0
      have heq2 : Set.EqOn (fun s : ℝ => Complex.exp (-((m : ℂ) + 2 * Real.pi * ξ * Complex.I) * s))
          (fun s : ℝ => Complex.exp ((-(m : ℂ) - 2 * Real.pi * ξ * Complex.I) * s))
          (Set.Ioi (0 : ℝ)) := by
        intro s _
        have harg : -((m : ℂ) + 2 * Real.pi * ξ * Complex.I) =
            -(m : ℂ) - 2 * Real.pi * ξ * Complex.I := by ring
        rw [harg]
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        setIntegral_congr_fun measurableSet_Ioi heq2, hlim]
      have hden_eq : -(m : ℂ) - 2 * Real.pi * ξ * Complex.I =
          -((m : ℂ) + 2 * Real.pi * ξ * Complex.I) := by ring
      rw [hden_eq]
      field_simp [hne1]
      simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
    have hneg : ∫ s in Set.Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * s * ξ) *
        ((Real.exp (-m * |s|) : ℝ) : ℂ) =
        1 / ((m : ℂ) - 2 * Real.pi * ξ * Complex.I) := by
      have heq : Set.EqOn (fun s : ℝ => Complex.exp (-2 * Real.pi * Complex.I * s * ξ) *
          ((Real.exp (-m * |s|) : ℝ) : ℂ))
          (fun s : ℝ => Complex.exp (((m : ℂ) - 2 * Real.pi * ξ * Complex.I) * s))
          (Set.Iic (0 : ℝ)) := by
        intro s (hs : s ≤ 0)
        dsimp only
        rw [abs_of_nonpos hs, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hre_pos : 0 < ((m : ℂ) - 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I).re := by
        simp [hm]
      have hlim := integral_exp_mul_complex_Iic hre_pos 0
      rw [setIntegral_congr_fun measurableSet_Iic heq, hlim, one_div]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]
    rw [hf_eq, ← integral_add_compl measurableSet_Ioi hint_prod, Set.compl_Ioi, hpos, hneg]
    have hdenC : (m : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : m ^ 2 + (2 * Real.pi * ξ) ^ 2 ≠ 0)
    have hconj_prod : ((m : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
        ((m : ℂ) - 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) =
        (m : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 := by
      linear_combination -(2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 * Complex.I_sq
    push_cast
    rw [one_div_add_one_div hne1 hne2, hconj_prod]
    congr 1
    ring
  have hint_ft : Integrable (𝓕 (fun s : ℝ => ((Real.exp (-m * |s|) : ℝ) : ℂ))) := by
    have hfun : 𝓕 (fun s : ℝ => ((Real.exp (-m * |s|) : ℝ) : ℂ)) =
        fun ξ : ℝ => ((2 * m / (m ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := funext hft
    rw [hfun]
    refine Integrable.ofReal ?_
    have hbase : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
    have hscaled := hbase.comp_mul_left' (show 2 * Real.pi / m ≠ 0 by positivity)
    refine (hscaled.const_mul (2 / m)).congr (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hmne : m ≠ 0 := hm.ne'
    have h1 : 1 + (2 * Real.pi / m * ξ) ^ 2 = (m ^ 2 + (2 * Real.pi * ξ) ^ 2) / m ^ 2 := by
      field_simp [hmne]
    rw [h1, inv_div, div_mul_div_comm,
      show 2 * m ^ 2 = m * (2 * m) by ring, mul_div_mul_left _ _ hmne, div_eq_mul_inv]
    rfl
  have hcont_f : Continuous (fun s : ℝ => ((Real.exp (-m * |s|) : ℝ) : ℂ)) := by
    exact Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hval2 : ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ t) * Complex.I) •
      𝓕 (fun s : ℝ => ((Real.exp (-m * |s|) : ℝ) : ℂ)) ξ =
      ((Real.exp (-m * |t|) : ℝ) : ℂ) := by
    rw [← Real.fourierInv_eq']
    exact congrFun (hcont_f.fourierInv_fourier_eq hint_f hint_ft) t
  have hnorm_inv : ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ t) * Complex.I) •
      𝓕 (fun s : ℝ => ((Real.exp (-m * |s|) : ℝ) : ℂ)) ξ =
      ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * t) *
        ((2 * m / (m ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [hft]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 2; push_cast; ring
  rw [hnorm_inv] at hval2
  have hcov : ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * t) *
      ((2 * m / (m ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) =
      ∫ w : ℝ, Complex.exp (Complex.I * w * t) *
        ((m / (Real.pi * (w ^ 2 + m ^ 2)) : ℝ) : ℂ) := by
    have hmul := Measure.integral_comp_mul_left (g := fun w : ℝ =>
      Complex.exp (Complex.I * w * t) * ((m / (Real.pi * (w ^ 2 + m ^ 2)) : ℝ) : ℂ))
      (a := 2 * Real.pi)
    have h2piC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul,
      Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ h2piC] at hmul
    rw [← hmul, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : (2 * Real.pi * ξ) ^ 2 + m ^ 2 ≠ 0 := by positivity
    have hden2 : m ^ 2 + (2 * Real.pi * ξ) ^ 2 ≠ 0 := by positivity
    push_cast
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (t : ℂ) =
        Complex.I * (2 * (Real.pi : ℂ) * (ξ : ℂ)) * (t : ℂ) := by ring
    rw [hexp, mul_left_comm (2 * (Real.pi : ℂ))]
    congr 1
    field_simp [hpi, hden, hden2]
    ring
  rw [hcov] at hval2
  have hre := congrArg Complex.re hval2
  simp only [Complex.ofReal_re] at hre
  rw [← hre]
  have hre_int : (∫ w : ℝ, Complex.exp (Complex.I * w * t) *
      ((m / (Real.pi * (w ^ 2 + m ^ 2)) : ℝ) : ℂ)).re =
      ∫ w : ℝ, (m / (Real.pi * (w ^ 2 + m ^ 2))) * Real.cos (w * t) := by
    have hint_w : Integrable (fun w : ℝ => Complex.exp (Complex.I * w * t) *
        ((m / (Real.pi * (w ^ 2 + m ^ 2)) : ℝ) : ℂ)) := by
      have hbase : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
      have hscaled := (hbase.comp_mul_left' (show m⁻¹ ≠ 0 by positivity)).const_mul
        (1 / (Real.pi * m))
      refine hscaled.mono' (by fun_prop) (ae_of_all _ fun w => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖Complex.exp (Complex.I * (w : ℂ) * (t : ℂ))‖ = 1 := by
        have : Complex.I * (w : ℂ) * (t : ℂ) = ((w * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
      have hmne : m ≠ 0 := hm.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      apply le_of_eq
      field_simp [hmne, hpi]
      ring
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_w]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Complex.reCLM_apply]
    have hexp : Complex.I * (w : ℂ) * (t : ℂ) = ((w * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I, add_mul, Complex.add_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul, add_zero, mul_one]
    ring
  exact hre_int.symm

end WidthExpansion

end Papers.arxiv_2608_21523
