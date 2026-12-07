module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asadollah Aghajani, Juha Kinnunen, "New
   inequalities related to sums of $L^p$ functions in connection with Carbery's problems",
   arXiv:2601.21594 (2026-01-29), https://arxiv.org/abs/2601.21594. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Functionals and Ratio Quantities for Sums of `L^p` Functions

Defines the real Hölder conjugate exponent `conjExpReal`, the `J`-ratios `upperJRatio` and
`lowerJRatio`, the `L^p` sum-bound functionals `upperJ` and `lowerJ`, and the Ivanisvili–Mooney
functional `mooneyGamma` and envelope bound `mooneyBound` on a measure space `(α, μ)` via
`MeasureTheory.lpNorm`, together with `_def`, `congr_ae`, nonnegativity, disjoint-support
simplification, and exact difference identities.

## Main declarations

* `Papers.arxiv_2601_21594.conjExpReal`: conjugate exponent `p / (p - 1)` with `_def`,
  `conjExpReal_gt_one`, `holderConjugate_conjExpReal`, `conjExpReal_sub_one`,
  `conjExpReal_mul_sub_one`, and `conjExpReal_conjExpReal`.
* `Papers.arxiv_2601_21594.upperJRatio`, `Papers.arxiv_2601_21594.lowerJRatio`: interaction
  ratios with `_def`, `_congr_ae`, `_nonneg`, zero-argument, and disjoint-support vanishing lemmas.
* `Papers.arxiv_2601_21594.upperJ`, `Papers.arxiv_2601_21594.lowerJ`: upper and lower sum-bound
  functionals with `_def`, `_congr_ae`, `_eq_one_add`, `_mul_add_rpow`, disjoint-support lemmas,
  `upperJ_sub_lowerJ_eq`, `abs_upperJ_sub_lowerJ_eq`, `abs_upperJ_sub_lowerJ_le`,
  `upperJ_eq_lowerJ_iff_ratio_eq_of_pos`, and `upperJ_eq_lowerJ_iff_ratio_eq`.
* `Papers.arxiv_2601_21594.mooneyGamma`, `Papers.arxiv_2601_21594.mooneyBound`:
  Ivanisvili–Mooney ratio `Γ_p(f, g)` and envelope bound with `_def`, `_congr_ae`, `_nonneg`,
  `_comm`, and disjoint-support lemmas.

## Source correspondence

Corresponds to `pams.tex` (`arXiv:2601.21594`):
* Eq. (1.4) and `\Gamma_p(f,g)`: `Papers.arxiv_2601_21594.mooneyGamma`,
  `Papers.arxiv_2601_21594.mooneyBound`.
* Definitions before Theorem 1.1: `Papers.arxiv_2601_21594.conjExpReal`,
  `Papers.arxiv_2601_21594.upperJRatio`, `Papers.arxiv_2601_21594.lowerJRatio`,
  `Papers.arxiv_2601_21594.upperJ`, `Papers.arxiv_2601_21594.lowerJ`.
* Remark 2.4: `Papers.arxiv_2601_21594.abs_upperJ_sub_lowerJ_eq`,
  `Papers.arxiv_2601_21594.upperJ_eq_lowerJ_iff_ratio_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2601_21594

/-! ### 1. Real Hölder conjugate exponent -/

section ConjugateExponent

/-- The real Hölder conjugate exponent `q = p / (p - 1)` of `p : ℝ`. -/
@[expose] noncomputable def conjExpReal (p : ℝ) : ℝ := p / (p - 1)

/-- Definitional unfolding of `MeasureTheory.conjExpReal`. -/
theorem conjExpReal_def (p : ℝ) : conjExpReal p = p / (p - 1) := rfl

@[simp]
theorem conjExpReal_two : conjExpReal 2 = 2 := by rw [conjExpReal_def]; norm_num

/-- For `1 < p`, `p` and `conjExpReal p` are Hölder conjugate. -/
theorem holderConjugate_conjExpReal {p : ℝ} (hp : 1 < p) : p.HolderConjugate (conjExpReal p) :=
  Real.HolderConjugate.conjExponent hp

/-- For `1 < p`, the conjugate exponent `conjExpReal p` satisfies `1 < conjExpReal p`. -/
theorem conjExpReal_gt_one {p : ℝ} (hp : 1 < p) : 1 < conjExpReal p :=
  (holderConjugate_conjExpReal hp).symm.lt

/-- For `1 < p`, the conjugate exponent `conjExpReal p` is strictly positive. -/
theorem conjExpReal_pos {p : ℝ} (hp : 1 < p) : 0 < conjExpReal p :=
  (holderConjugate_conjExpReal hp).symm.pos

/-- For `1 < p`, the conjugate exponent `conjExpReal p` is nonzero. -/
theorem conjExpReal_ne_zero {p : ℝ} (hp : 1 < p) : conjExpReal p ≠ 0 := (conjExpReal_pos hp).ne'

/-- For `p ≠ 1`, `1 / (p - 1) = conjExpReal p - 1`. -/
theorem conjExpReal_sub_one {p : ℝ} (hp : p ≠ 1) : 1 / (p - 1) = conjExpReal p - 1 := by
  rw [conjExpReal_def]; have hp1 : p - 1 ≠ 0 := sub_ne_zero.2 hp; field_simp [hp1]; ring

/-- For `p ≠ 1`, `conjExpReal p * (p - 1) = p`. -/
theorem conjExpReal_mul_sub_one {p : ℝ} (hp : p ≠ 1) : conjExpReal p * (p - 1) = p := by
  rw [conjExpReal_def, div_mul_cancel₀ _ (sub_ne_zero.2 hp)]

/-- For `1 < p`, `conjExpReal` is an involution: `conjExpReal (conjExpReal p) = p`. -/
theorem conjExpReal_conjExpReal {p : ℝ} (hp : 1 < p) : conjExpReal (conjExpReal p) = p :=
  (holderConjugate_conjExpReal hp).symm.conjugate_eq.symm

end ConjugateExponent

/-! ### 2. Upper and lower `J`-ratios, `J`-bounds, and Mooney quantities -/

section SumFunctionals

variable {α : Type*} [MeasurableSpace α]

private lemma lpNorm_ae_congr {p : ℝ≥0∞} {μ : Measure α} {f₁ f₂ : α → ℝ} (h : f₁ =ᵐ[μ] f₂) :
    lpNorm f₁ p μ = lpNorm f₂ p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

/-- Upper `J`-ratio `‖f * g ^ (1 / (p - 1))‖_{p - 1} / ‖g ^ (p / (p - 1))‖_{p - 1}`. -/
@[expose] noncomputable def upperJRatio (p : ℝ) (μ : Measure α) (f g : α → ℝ) : ℝ :=
  lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ /
    lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ

/-- Definitional unfolding of `MeasureTheory.upperJRatio`. -/
theorem upperJRatio_def (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    upperJRatio p μ f g =
      lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ /
        lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ := rfl

/-- Lower `J`-ratio `‖f * g ^ (p - 1)‖_1 / ‖g‖_p ^ p`. -/
@[expose] noncomputable def lowerJRatio (p : ℝ) (μ : Measure α) (f g : α → ℝ) : ℝ :=
  lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ / lpNorm g (ENNReal.ofReal p) μ ^ p

/-- Definitional unfolding of `MeasureTheory.lowerJRatio`. -/
theorem lowerJRatio_def (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    lowerJRatio p μ f g =
      lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ / lpNorm g (ENNReal.ofReal p) μ ^ p := rfl

/-- Upper `L^p` sum-bound functional `1 + ((1 + R_u)^p - 1 - R_u^p) / (1 + (‖f‖_p / ‖g‖_p)^p)`,
where `R_u = upperJRatio p μ f g`. -/
@[expose] noncomputable def upperJ (p : ℝ) (μ : Measure α) (f g : α → ℝ) : ℝ :=
  1 + ((1 + upperJRatio p μ f g) ^ p - 1 - upperJRatio p μ f g ^ p) /
    (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p)

/-- Definitional unfolding of `MeasureTheory.upperJ`. -/
theorem upperJ_def (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    upperJ p μ f g =
      1 + ((1 + upperJRatio p μ f g) ^ p - 1 - upperJRatio p μ f g ^ p) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) := rfl

/-- Lower `L^p` sum-bound functional `1 + ((1 + R_l)^p - 1 - R_l^p) / (1 + (‖f‖_p / ‖g‖_p)^p)`,
where `R_l = lowerJRatio p μ f g`. -/
@[expose] noncomputable def lowerJ (p : ℝ) (μ : Measure α) (f g : α → ℝ) : ℝ :=
  1 + ((1 + lowerJRatio p μ f g) ^ p - 1 - lowerJRatio p μ f g ^ p) /
    (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p)

/-- Definitional unfolding of `MeasureTheory.lowerJ`. -/
theorem lowerJ_def (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    lowerJ p μ f g =
      1 + ((1 + lowerJRatio p μ f g) ^ p - 1 - lowerJRatio p μ f g ^ p) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) := rfl

/-- The Ivanisvili–Mooney interaction ratio `2 ‖f * g‖_{p/2}^{p/2} / (‖f‖_p^p + ‖g‖_p^p)`. -/
@[expose] noncomputable def mooneyGamma (p : ℝ) (μ : Measure α) (f g : α → ℝ) : ℝ :=
  (2 * lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ^ (p / 2)) /
    (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p)

/-- Definitional unfolding of `MeasureTheory.mooneyGamma`. -/
theorem mooneyGamma_def (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    mooneyGamma p μ f g =
      (2 * lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ^ (p / 2)) /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := rfl

/-- The Ivanisvili–Mooney envelope bound for `‖f + g‖_p^p`. -/
@[expose] noncomputable def mooneyBound (p : ℝ) (μ : Measure α) (f g : α → ℝ) : ℝ :=
  (((1 + √(1 - mooneyGamma p μ f g ^ 2)) / 2) ^ (1 / p) +
    ((1 - √(1 - mooneyGamma p μ f g ^ 2)) / 2) ^ (1 / p)) ^ p *
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p)

/-- Definitional unfolding of `MeasureTheory.mooneyBound`. -/
theorem mooneyBound_def (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    mooneyBound p μ f g =
      (((1 + √(1 - mooneyGamma p μ f g ^ 2)) / 2) ^ (1 / p) +
        ((1 - √(1 - mooneyGamma p μ f g ^ 2)) / 2) ^ (1 / p)) ^ p *
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := rfl

/-! ### 3. Almost-everywhere congruence -/

/-- `upperJRatio` is invariant under `μ`-almost-everywhere equality of `f` and `g`. -/
theorem upperJRatio_congr_ae {p : ℝ} {μ : Measure α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) : upperJRatio p μ f₁ g₁ = upperJRatio p μ f₂ g₂ := by
  have h1 : (fun x ↦ f₁ x * g₁ x ^ (1 / (p - 1))) =ᵐ[μ] fun x ↦ f₂ x * g₂ x ^ (1 / (p - 1)) := by
    filter_upwards [hf, hg] with x hx hy; rw [hx, hy]
  have h2 : (fun x ↦ g₁ x ^ (p / (p - 1))) =ᵐ[μ] fun x ↦ g₂ x ^ (p / (p - 1)) := by
    filter_upwards [hg] with x hy; rw [hy]
  rw [upperJRatio_def, upperJRatio_def, lpNorm_ae_congr h1, lpNorm_ae_congr h2]

/-- `lowerJRatio` is invariant under `μ`-almost-everywhere equality of `f` and `g`. -/
theorem lowerJRatio_congr_ae {p : ℝ} {μ : Measure α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) : lowerJRatio p μ f₁ g₁ = lowerJRatio p μ f₂ g₂ := by
  have h1 : (fun x ↦ f₁ x * g₁ x ^ (p - 1)) =ᵐ[μ] fun x ↦ f₂ x * g₂ x ^ (p - 1) := by
    filter_upwards [hf, hg] with x hx hy; rw [hx, hy]
  rw [lowerJRatio_def, lowerJRatio_def, lpNorm_ae_congr h1, lpNorm_ae_congr hg]

/-- `upperJ` is invariant under `μ`-almost-everywhere equality of `f` and `g`. -/
theorem upperJ_congr_ae {p : ℝ} {μ : Measure α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) : upperJ p μ f₁ g₁ = upperJ p μ f₂ g₂ := by
  rw [upperJ_def, upperJ_def, upperJRatio_congr_ae hf hg, lpNorm_ae_congr hf, lpNorm_ae_congr hg]

/-- `lowerJ` is invariant under `μ`-almost-everywhere equality of `f` and `g`. -/
theorem lowerJ_congr_ae {p : ℝ} {μ : Measure α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) : lowerJ p μ f₁ g₁ = lowerJ p μ f₂ g₂ := by
  rw [lowerJ_def, lowerJ_def, lowerJRatio_congr_ae hf hg, lpNorm_ae_congr hf, lpNorm_ae_congr hg]

/-- `mooneyGamma` is invariant under `μ`-almost-everywhere equality of `f` and `g`. -/
theorem mooneyGamma_congr_ae {p : ℝ} {μ : Measure α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) : mooneyGamma p μ f₁ g₁ = mooneyGamma p μ f₂ g₂ := by
  have h1 : (fun x ↦ f₁ x * g₁ x) =ᵐ[μ] fun x ↦ f₂ x * g₂ x := by
    filter_upwards [hf, hg] with x hx hy; rw [hx, hy]
  rw [mooneyGamma_def, mooneyGamma_def, lpNorm_ae_congr h1, lpNorm_ae_congr hf, lpNorm_ae_congr hg]

/-- `mooneyBound` is invariant under `μ`-almost-everywhere equality of `f` and `g`. -/
theorem mooneyBound_congr_ae {p : ℝ} {μ : Measure α} {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) : mooneyBound p μ f₁ g₁ = mooneyBound p μ f₂ g₂ := by
  rw [mooneyBound_def, mooneyBound_def, mooneyGamma_congr_ae hf hg,
    lpNorm_ae_congr hf, lpNorm_ae_congr hg]

/-! ### 4. Nonnegativity, symmetry, and zero-argument evaluation -/

/-- `upperJRatio` is always nonnegative. -/
theorem upperJRatio_nonneg (p : ℝ) (μ : Measure α) (f g : α → ℝ) : 0 ≤ upperJRatio p μ f g := by
  rw [upperJRatio_def]; exact div_nonneg lpNorm_nonneg lpNorm_nonneg

/-- `lowerJRatio` is always nonnegative. -/
theorem lowerJRatio_nonneg (p : ℝ) (μ : Measure α) (f g : α → ℝ) : 0 ≤ lowerJRatio p μ f g := by
  rw [lowerJRatio_def]; exact div_nonneg lpNorm_nonneg (Real.rpow_nonneg lpNorm_nonneg _)

/-- `mooneyGamma` is always nonnegative. -/
theorem mooneyGamma_nonneg (p : ℝ) (μ : Measure α) (f g : α → ℝ) : 0 ≤ mooneyGamma p μ f g := by
  rw [mooneyGamma_def]
  exact div_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg lpNorm_nonneg _))
    (add_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _))

/-- `mooneyBound` is always nonnegative. -/
theorem mooneyBound_nonneg (p : ℝ) (μ : Measure α) (f g : α → ℝ) : 0 ≤ mooneyBound p μ f g := by
  rw [mooneyBound_def]
  have hsqrt_le : √(1 - mooneyGamma p μ f g ^ 2) ≤ 1 := by
    by_cases h : 0 ≤ 1 - mooneyGamma p μ f g ^ 2
    · exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq Real.sqrt_one
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]; exact zero_le_one
  have h1 : 0 ≤ (1 + √(1 - mooneyGamma p μ f g ^ 2)) / 2 := by positivity
  have h2 : 0 ≤ (1 - √(1 - mooneyGamma p μ f g ^ 2)) / 2 := by linarith
  exact mul_nonneg
    (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _)) _)
    (add_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _))

/-- `mooneyGamma` is symmetric in `f` and `g`. -/
theorem mooneyGamma_comm (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    mooneyGamma p μ f g = mooneyGamma p μ g f := by
  have hmul : (fun x ↦ f x * g x) = fun x ↦ g x * f x := funext fun x ↦ mul_comm (f x) (g x)
  rw [mooneyGamma_def, mooneyGamma_def, hmul, add_comm (lpNorm f _ μ ^ p)]

/-- `mooneyBound` is symmetric in `f` and `g`. -/
theorem mooneyBound_comm (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    mooneyBound p μ f g = mooneyBound p μ g f := by
  rw [mooneyBound_def, mooneyBound_def, mooneyGamma_comm, add_comm (lpNorm f _ μ ^ p)]

@[simp] theorem upperJRatio_measure_zero (p : ℝ) (f g : α → ℝ) :
    upperJRatio p (0 : Measure α) f g = 0 := by simp [upperJRatio_def]

@[simp] theorem lowerJRatio_measure_zero (p : ℝ) (f g : α → ℝ) :
    lowerJRatio p (0 : Measure α) f g = 0 := by simp [lowerJRatio_def]

@[simp] theorem upperJ_measure_zero {p : ℝ} (hp : p ≠ 0) (f g : α → ℝ) :
    upperJ p (0 : Measure α) f g = 1 := by simp [upperJ_def, Real.zero_rpow hp]

@[simp] theorem lowerJ_measure_zero {p : ℝ} (hp : p ≠ 0) (f g : α → ℝ) :
    lowerJ p (0 : Measure α) f g = 1 := by simp [lowerJ_def, Real.zero_rpow hp]

@[simp] theorem mooneyGamma_measure_zero {p : ℝ} (hp : p ≠ 0) (f g : α → ℝ) :
    mooneyGamma p (0 : Measure α) f g = 0 := by
  simp [mooneyGamma_def, Real.zero_rpow (div_ne_zero hp two_ne_zero)]

@[simp] theorem mooneyBound_measure_zero {p : ℝ} (hp : p ≠ 0) (f g : α → ℝ) :
    mooneyBound p (0 : Measure α) f g = 0 := by simp [mooneyBound_def, Real.zero_rpow hp]

@[simp] theorem upperJRatio_zero_left (p : ℝ) (μ : Measure α) (g : α → ℝ) :
    upperJRatio p μ 0 g = 0 := by simp [upperJRatio_def]

@[simp] theorem upperJRatio_zero_right (p : ℝ) (μ : Measure α) (f : α → ℝ) :
    upperJRatio p μ f 0 = 0 := by
  rw [upperJRatio_def]
  rcases le_or_gt p 1 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 hp), lpNorm_exponent_zero, zero_div]
  · have hq : p / (p - 1) ≠ 0 := div_ne_zero (zero_lt_one.trans hp).ne' (sub_pos.2 hp).ne'
    simp [Real.zero_rpow hq]

@[simp] theorem lowerJRatio_zero_left (p : ℝ) (μ : Measure α) (g : α → ℝ) :
    lowerJRatio p μ 0 g = 0 := by simp [lowerJRatio_def]

@[simp] theorem lowerJRatio_zero_right (p : ℝ) (μ : Measure α) (f : α → ℝ) :
    lowerJRatio p μ f 0 = 0 := by
  rw [lowerJRatio_def]
  rcases eq_or_ne p 0 with rfl | hp
  · simp [Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
  · simp [Real.zero_rpow hp]

@[simp] theorem upperJ_zero_left {p : ℝ} (hp : p ≠ 0) (μ : Measure α) (g : α → ℝ) :
    upperJ p μ 0 g = 1 := by simp [upperJ_def, Real.zero_rpow hp]

@[simp] theorem upperJ_zero_right {p : ℝ} (hp : p ≠ 0) (μ : Measure α) (f : α → ℝ) :
    upperJ p μ f 0 = 1 := by simp [upperJ_def, Real.zero_rpow hp]

@[simp] theorem lowerJ_zero_left {p : ℝ} (hp : p ≠ 0) (μ : Measure α) (g : α → ℝ) :
    lowerJ p μ 0 g = 1 := by simp [lowerJ_def, Real.zero_rpow hp]

@[simp] theorem lowerJ_zero_right {p : ℝ} (hp : p ≠ 0) (μ : Measure α) (f : α → ℝ) :
    lowerJ p μ f 0 = 1 := by simp [lowerJ_def, Real.zero_rpow hp]

@[simp] theorem mooneyGamma_zero_left {p : ℝ} (hp : p ≠ 0) (μ : Measure α) (g : α → ℝ) :
    mooneyGamma p μ 0 g = 0 := by
  simp [mooneyGamma_def, Real.zero_rpow (div_ne_zero hp two_ne_zero)]

@[simp] theorem mooneyGamma_zero_right {p : ℝ} (hp : p ≠ 0) (μ : Measure α) (f : α → ℝ) :
    mooneyGamma p μ f 0 = 0 := by rw [mooneyGamma_comm]; exact mooneyGamma_zero_left hp μ f

@[simp] theorem mooneyBound_zero_left {p : ℝ} (hp : p ≠ 0) (μ : Measure α) (g : α → ℝ) :
    mooneyBound p μ 0 g = lpNorm g (ENNReal.ofReal p) μ ^ p := by
  simp [mooneyBound_def, hp, inv_ne_zero hp]

@[simp] theorem mooneyBound_zero_right {p : ℝ} (hp : p ≠ 0) (μ : Measure α) (f : α → ℝ) :
    mooneyBound p μ f 0 = lpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [mooneyBound_comm]; exact mooneyBound_zero_left hp μ f

/-! ### 5. Algebraic rewrites and disjoint-support simplifications -/

private lemma one_add_div_one_add_div_rpow {a b p c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    1 + c / (1 + (a / b) ^ p) = 1 + b ^ p * c / (a ^ p + b ^ p) := by
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha p
  have hden : a ^ p + b ^ p ≠ 0 := by linarith
  rw [Real.div_rpow ha hb.le]; field_simp [hbp.ne', hden]; ring

/-- Symmetric-denominator form of `upperJ p μ f g` when `‖g‖_p ≠ 0`. -/
theorem upperJ_eq_one_add {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hg : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    upperJ p μ f g =
      1 + lpNorm g (ENNReal.ofReal p) μ ^ p *
        ((1 + upperJRatio p μ f g) ^ p - 1 - upperJRatio p μ f g ^ p) /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
  rw [upperJ_def]
  exact one_add_div_one_add_div_rpow lpNorm_nonneg (lt_of_le_of_ne lpNorm_nonneg hg.symm)

/-- Symmetric-denominator form of `lowerJ p μ f g` when `‖g‖_p ≠ 0`. -/
theorem lowerJ_eq_one_add {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hg : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    lowerJ p μ f g =
      1 + lpNorm g (ENNReal.ofReal p) μ ^ p *
        ((1 + lowerJRatio p μ f g) ^ p - 1 - lowerJRatio p μ f g ^ p) /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
  rw [lowerJ_def]
  exact one_add_div_one_add_div_rpow lpNorm_nonneg (lt_of_le_of_ne lpNorm_nonneg hg.symm)

private lemma mul_add_rpow_of_eq_one_add {u a b p c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hu : u = 1 + b ^ p * c / (a ^ p + b ^ p)) :
    u * (a ^ p + b ^ p) = a ^ p + b ^ p + b ^ p * c := by
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha p
  have hden : a ^ p + b ^ p ≠ 0 := by linarith
  rw [hu]; field_simp [hden]

/-- Clearing the `‖f‖_p^p + ‖g‖_p^p` denominator in `upperJ p μ f g` when `‖g‖_p ≠ 0`. -/
theorem upperJ_mul_add_rpow {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hg : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    upperJ p μ f g * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
      lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p +
        lpNorm g (ENNReal.ofReal p) μ ^ p *
          ((1 + upperJRatio p μ f g) ^ p - 1 - upperJRatio p μ f g ^ p) :=
  mul_add_rpow_of_eq_one_add lpNorm_nonneg (lt_of_le_of_ne lpNorm_nonneg hg.symm)
    (upperJ_eq_one_add hg)

/-- Clearing the `‖f‖_p^p + ‖g‖_p^p` denominator in `lowerJ p μ f g` when `‖g‖_p ≠ 0`. -/
theorem lowerJ_mul_add_rpow {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hg : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    lowerJ p μ f g * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
      lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p +
        lpNorm g (ENNReal.ofReal p) μ ^ p *
          ((1 + lowerJRatio p μ f g) ^ p - 1 - lowerJRatio p μ f g ^ p) :=
  mul_add_rpow_of_eq_one_add lpNorm_nonneg (lt_of_le_of_ne lpNorm_nonneg hg.symm)
    (lowerJ_eq_one_add hg)

private lemma mul_rpow_ae_eq_zero {μ : Measure α} {f g : α → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hfg : f * g =ᵐ[μ] 0) : (fun x ↦ f x * g x ^ r) =ᵐ[μ] 0 := by
  filter_upwards [hfg] with x hx
  rcases mul_eq_zero.1 hx with hfx | hgx
  · rw [Pi.zero_apply, hfx, zero_mul]
  · rw [Pi.zero_apply, hgx, Real.zero_rpow hr, mul_zero]

/-- If `f` and `g` have `μ`-almost-everywhere disjoint support (`f * g =ᵐ[μ] 0`), then
`upperJRatio p μ f g = 0`. -/
theorem upperJRatio_eq_zero_of_mul_ae_eq_zero {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hfg : f * g =ᵐ[μ] 0) : upperJRatio p μ f g = 0 := by
  rw [upperJRatio_def]
  rcases le_or_gt p 1 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 hp), lpNorm_exponent_zero, zero_div]
  · have hexp : 1 / (p - 1) ≠ 0 := one_div_ne_zero (sub_pos.2 hp).ne'
    rw [lpNorm_ae_congr (mul_rpow_ae_eq_zero hexp hfg), lpNorm_zero, zero_div]

/-- For `p ≠ 1`, if `f * g =ᵐ[μ] 0`, then `lowerJRatio p μ f g = 0`. -/
theorem lowerJRatio_eq_zero_of_mul_ae_eq_zero {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hp : p ≠ 1) (hfg : f * g =ᵐ[μ] 0) : lowerJRatio p μ f g = 0 := by
  rw [lowerJRatio_def, lpNorm_ae_congr (mul_rpow_ae_eq_zero (sub_ne_zero.2 hp) hfg),
    lpNorm_zero, zero_div]

/-- For `p ≠ 0`, if `f * g =ᵐ[μ] 0`, then `upperJ p μ f g = 1`. -/
theorem upperJ_eq_one_of_mul_ae_eq_zero {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hp : p ≠ 0) (hfg : f * g =ᵐ[μ] 0) : upperJ p μ f g = 1 := by
  rw [upperJ_def, upperJRatio_eq_zero_of_mul_ae_eq_zero hfg]; simp [Real.zero_rpow hp]

/-- For `p ≠ 0` and `p ≠ 1`, if `f * g =ᵐ[μ] 0`, then `lowerJ p μ f g = 1`. -/
theorem lowerJ_eq_one_of_mul_ae_eq_zero {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) (hfg : f * g =ᵐ[μ] 0) : lowerJ p μ f g = 1 := by
  rw [lowerJ_def, lowerJRatio_eq_zero_of_mul_ae_eq_zero hp₁ hfg]; simp [Real.zero_rpow hp₀]

/-- For `p ≠ 0`, if `f * g =ᵐ[μ] 0`, then `mooneyGamma p μ f g = 0`. -/
theorem mooneyGamma_eq_zero_of_mul_ae_eq_zero {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hp : p ≠ 0) (hfg : f * g =ᵐ[μ] 0) : mooneyGamma p μ f g = 0 := by
  have hmul : (fun x ↦ f x * g x) =ᵐ[μ] 0 := hfg
  rw [mooneyGamma_def, lpNorm_ae_congr hmul, lpNorm_zero,
    Real.zero_rpow (div_ne_zero hp two_ne_zero), mul_zero, zero_div]

/-- For `p ≠ 0`, if `f * g =ᵐ[μ] 0`, then `mooneyBound p μ f g = ‖f‖_p^p + ‖g‖_p^p`. -/
theorem mooneyBound_eq_of_mul_ae_eq_zero {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hp : p ≠ 0) (hfg : f * g =ᵐ[μ] 0) :
    mooneyBound p μ f g =
      lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p := by
  rw [mooneyBound_def, mooneyGamma_eq_zero_of_mul_ae_eq_zero hp hfg]; simp [inv_ne_zero hp]

/-! ### 6. Exact difference formulas for `upperJ - lowerJ` -/

/-- Exact formula for `upperJ p μ f g - lowerJ p μ f g`. -/
theorem upperJ_sub_lowerJ_eq (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    upperJ p μ f g - lowerJ p μ f g =
      (((1 + upperJRatio p μ f g) ^ p - upperJRatio p μ f g ^ p) -
        ((1 + lowerJRatio p μ f g) ^ p - lowerJRatio p μ f g ^ p)) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) := by
  rw [upperJ_def, lowerJ_def]; ring

private lemma one_le_one_add_lpNorm_div_rpow (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    1 ≤ 1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p :=
  le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg lpNorm_nonneg lpNorm_nonneg) p)

/-- Exact formula for `|upperJ p μ f g - lowerJ p μ f g|`. -/
theorem abs_upperJ_sub_lowerJ_eq (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    |upperJ p μ f g - lowerJ p μ f g| =
      |((1 + upperJRatio p μ f g) ^ p - upperJRatio p μ f g ^ p) -
        ((1 + lowerJRatio p μ f g) ^ p - lowerJRatio p μ f g ^ p)| /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) := by
  have hden : 0 < 1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p :=
    zero_lt_one.trans_le (one_le_one_add_lpNorm_div_rpow p μ f g)
  rw [upperJ_sub_lowerJ_eq, abs_div, abs_of_pos hden]

/-- Upper bound `|upperJ p μ f g - lowerJ p μ f g| ≤ |H(R_u) - H(R_l)|` where
`H(t) = (1 + t) ^ p - t ^ p`. -/
theorem abs_upperJ_sub_lowerJ_le (p : ℝ) (μ : Measure α) (f g : α → ℝ) :
    |upperJ p μ f g - lowerJ p μ f g| ≤
      |((1 + upperJRatio p μ f g) ^ p - upperJRatio p μ f g ^ p) -
        ((1 + lowerJRatio p μ f g) ^ p - lowerJRatio p μ f g ^ p)| := by
  rw [abs_upperJ_sub_lowerJ_eq]
  exact div_le_self (abs_nonneg _) (one_le_one_add_lpNorm_div_rpow p μ f g)

private lemma strictMonoOn_one_add_sub_of_strictConvexOn {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ici 0) φ) :
    StrictMonoOn (fun t : ℝ ↦ φ (1 + t) - φ t) (Ici 0) := by
  intro a ha b hb hab
  have hL : 0 < 1 + b - a := by linarith
  have hw1 : 0 < 1 / (1 + b - a) := one_div_pos.2 hL
  have hw2 : 0 < (b - a) / (1 + b - a) := div_pos (sub_pos.2 hab) hL
  have hsum : (b - a) / (1 + b - a) + 1 / (1 + b - a) = 1 := by field_simp [hL.ne']; ring
  have hsum' : 1 / (1 + b - a) + (b - a) / (1 + b - a) = 1 := by linarith
  have hb1 : 1 + b ∈ Ici (0 : ℝ) := by dsimp [Ici]; linarith [mem_Ici.1 hb]
  have h1 := hconv.2 ha hb1 (by linarith) hw2 hw1 hsum
  have h2 := hconv.2 ha hb1 (by linarith) hw1 hw2 hsum'
  have heq1 : ((b - a) / (1 + b - a)) • a + (1 / (1 + b - a)) • (1 + b) = 1 + a := by
    simp only [smul_eq_mul]; field_simp [hL.ne']; ring
  have heq2 : (1 / (1 + b - a)) • a + ((b - a) / (1 + b - a)) • (1 + b) = b := by
    simp only [smul_eq_mul]; field_simp [hL.ne']; ring
  rw [heq1] at h1; rw [heq2] at h2; simp only [smul_eq_mul] at h1 h2
  have hcomb : φ (1 + a) + φ b < φ a + φ (1 + b) := calc
    φ (1 + a) + φ b <
        ((b - a) / (1 + b - a) * φ a + 1 / (1 + b - a) * φ (1 + b)) +
        (1 / (1 + b - a) * φ a + (b - a) / (1 + b - a) * φ (1 + b)) := add_lt_add h1 h2
    _ = ((b - a) / (1 + b - a) + 1 / (1 + b - a)) * φ a +
        ((b - a) / (1 + b - a) + 1 / (1 + b - a)) * φ (1 + b) := by ring
    _ = φ a + φ (1 + b) := by rw [hsum, one_mul, one_mul]
  linarith

private lemma strictConcaveOn_rpow_of_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    StrictConcaveOn ℝ (Ici 0) fun x : ℝ ↦ x ^ p := by
  have hq : 1 < p⁻¹ := one_lt_inv₀ hp₀ |>.2 hp₁
  refine ⟨convex_Ici 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy p
  have hne : x ^ p ≠ y ^ p := fun h ↦ hxy ((Real.rpow_left_inj hx hy hp₀.ne').1 h)
  have hsc := (strictConvexOn_rpow hq).2 hxp hyp hne hu hv huv
  simp only [smul_eq_mul] at hsc ⊢
  rw [Real.rpow_rpow_inv hx hp₀.ne', Real.rpow_rpow_inv hy hp₀.ne'] at hsc
  have hsum_nonneg : 0 ≤ u * x ^ p + v * y ^ p :=
    add_nonneg (mul_nonneg hu.le hxp) (mul_nonneg hv.le hyp)
  have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hsum_nonneg p⁻¹) hsc hp₀
  rwa [Real.rpow_inv_rpow hsum_nonneg hp₀.ne'] at hr

private lemma rpow_one_add_sub_rpow_injOn {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≠ 1) :
    InjOn (fun t : ℝ ↦ (1 + t) ^ p - t ^ p) (Ici 0) := by
  rcases lt_or_gt_of_ne hp₁ with hlt | hgt
  · have hmono : StrictMonoOn (fun t : ℝ ↦ -(1 + t) ^ p - (-t ^ p)) (Ici 0) :=
      strictMonoOn_one_add_sub_of_strictConvexOn (strictConcaveOn_rpow_of_lt_one hp₀ hlt).neg
    intro a ha b hb hab
    exact hmono.injOn ha hb (by linarith)
  · exact (strictMonoOn_one_add_sub_of_strictConvexOn (strictConvexOn_rpow hgt)).injOn

/-- For `p > 0` with `p ≠ 1`, equality `upperJ p μ f g = lowerJ p μ f g` holds if and only if
`upperJRatio p μ f g = lowerJRatio p μ f g`. -/
theorem upperJ_eq_lowerJ_iff_ratio_eq_of_pos {p : ℝ} {μ : Measure α} {f g : α → ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≠ 1) :
    upperJ p μ f g = lowerJ p μ f g ↔ upperJRatio p μ f g = lowerJRatio p μ f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [upperJ_def, lowerJ_def, h]⟩
  have hsub : upperJ p μ f g - lowerJ p μ f g = 0 := sub_eq_zero.2 h
  rw [upperJ_sub_lowerJ_eq] at hsub
  have hden : 1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p ≠ 0 :=
    (zero_lt_one.trans_le (one_le_one_add_lpNorm_div_rpow p μ f g)).ne'
  have hH : (1 + upperJRatio p μ f g) ^ p - upperJRatio p μ f g ^ p =
      (1 + lowerJRatio p μ f g) ^ p - lowerJRatio p μ f g ^ p :=
    sub_eq_zero.1 ((div_eq_zero_iff.1 hsub).resolve_right hden)
  exact rpow_one_add_sub_rpow_injOn hp₀ hp₁
    (upperJRatio_nonneg p μ f g) (lowerJRatio_nonneg p μ f g) hH

/-- For `1 < p`, equality `upperJ p μ f g = lowerJ p μ f g` holds if and only if
`upperJRatio p μ f g = lowerJRatio p μ f g`. -/
theorem upperJ_eq_lowerJ_iff_ratio_eq {p : ℝ} {μ : Measure α} {f g : α → ℝ} (hp : 1 < p) :
    upperJ p μ f g = lowerJ p μ f g ↔ upperJRatio p μ f g = lowerJRatio p μ f g :=
  upperJ_eq_lowerJ_iff_ratio_eq_of_pos (zero_lt_one.trans hp) hp.ne'

end SumFunctionals

end Papers.arxiv_2601_21594
