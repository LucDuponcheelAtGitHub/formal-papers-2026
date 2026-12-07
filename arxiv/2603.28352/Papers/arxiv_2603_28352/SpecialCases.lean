module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sawon Pratiher,
"A Simple Trigonometric Classification of Quintic Roots", arXiv:2603.28352v1,
https://arxiv.org/abs/2603.28352v1. Original paper copyright (c) 2026 Sawon Pratiher,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Special Cases: Hyperbolic Substitutions and Biquadratic Critical Points

Formalizes the special cases of the depressed real quintic $P(t) = t^5 + m t^3 + n t^2 + p t + q$
for $m \ge 0$ (hyperbolic substitutions) and for $n = 0$ (the biquadratic critical-point equation
$80 x^4 - 60 x^2 + (\beta + 5) = 0$).

## Main declarations

* `Papers.«arxiv-2603.28352».chebyshev_five_cosh`: quintuple-angle hyperbolic cosine identity
  `16 \cosh^5 \phi - 20 \cosh^3 \phi + 5 \cosh \phi = \cosh (5 \phi)`.
* `Papers.«arxiv-2603.28352».hypScaleV`, `Papers.«arxiv-2603.28352».hypAlpha`,
  `Papers.«arxiv-2603.28352».hypBeta`, `Papers.«arxiv-2603.28352».hypGamma`,
  `Papers.«arxiv-2603.28352».hypF`, `Papers.«arxiv-2603.28352».quinticHypF`:
  hyperbolic scale factor `v = 2 \sqrt{m / 5}`, hyperbolic parameters, and reduced hyperbolic
  cosine function.
* `Papers.«arxiv-2603.28352».eval_hypScaleV_mul_cosh_eq` and
  `Papers.«arxiv-2603.28352».quinticHypF_ne_eval`:
  exact evaluation of the depressed quintic at `t = v \cosh \phi` for `m > 0`, showing the
  residual `+40 \cosh^3 \phi` prevents the `\cosh^3 \phi` term from cancelling.
* `Papers.«arxiv-2603.28352».chebyshev_five_sinh`, `Papers.«arxiv-2603.28352».hypSinhF`,
  `Papers.«arxiv-2603.28352».quinticHypSinhF`, `Papers.«arxiv-2603.28352».quinticHypSinhF_eq_eval`,
  `Papers.«arxiv-2603.28352».strictMono_hypScaleV_mul_sinh`,
  `Papers.«arxiv-2603.28352».bijective_hypScaleV_mul_sinh`: corrected hyperbolic sine substitution
  `t = v \sinh \phi` matching the `+m t^3` term for `m > 0` globally on `\mathbb{R}`.
* `Papers.«arxiv-2603.28352».strictMonoOn_hypScaleV_mul_cosh`,
  `Papers.«arxiv-2603.28352».bijOn_hypScaleV_mul_cosh`,
  `Papers.«arxiv-2603.28352».tendsto_hypScaleV_mul_cosh_atTop`,
  `Papers.«arxiv-2603.28352».not_mem_image_hypScaleV_mul_cosh_of_lt`,
  `Papers.«arxiv-2603.28352».hypScaleV_mul_cosh_eq_zero_of_m_eq_zero`,
  `Papers.«arxiv-2603.28352».eval_X_pow_five_sub_one_not_in_image`: mapping properties of
  `\phi \mapsto v \cosh \phi` for `m > 0` and degeneracy at `m = 0`.
* `Papers.«arxiv-2603.28352».biquadratic_crit_eq_zero_iff`,
  `Papers.«arxiv-2603.28352».biquadratic_crit_no_roots_of_gt`,
  `Papers.«arxiv-2603.28352».biquadratic_crit_roots_in_Ioo_iff`,
  `Papers.«arxiv-2603.28352».biquadratic_crit_cos_eq_zero_iff`,
  `Papers.«arxiv-2603.28352».biquadratic_crit_arccos_mem_Ioo`,
  `Papers.«arxiv-2603.28352».biquadratic_crit_beta_zero_eq_zero_iff`: closed-form solver for the
  biquadratic critical-point equation `80 x^4 - 60 x^2 + (\beta + 5) = 0`.
* `Papers.«arxiv-2603.28352».counterexample_biquadratic_printed_plus`,
  `Papers.«arxiv-2603.28352».counterexample_biquadratic_printed_minus`: counterexamples refuting the
  printed formula `x^2 = (3 \pm \sqrt{9 - (\beta + 5)}) / 8` at `\beta = 0`.

## Source correspondence

`arXiv:2603.28352`:

* Section 3 (`\label{rem:alpha_zero}`) and Section 6 (`n = 0`):
  `biquadratic_crit_eq_zero_iff`, `biquadratic_crit_no_roots_of_gt`,
  `biquadratic_crit_roots_in_Ioo_iff`, `biquadratic_crit_cos_eq_zero_iff`,
  `biquadratic_crit_arccos_mem_Ioo`, `biquadratic_crit_beta_zero_eq_zero_iff`,
  `counterexample_biquadratic_printed_plus`, `counterexample_biquadratic_printed_minus`.
* Section 7 (`\label{sec:mgeq0}`): `chebyshev_five_cosh`, `hypScaleV`, `hypAlpha`, `hypBeta`,
  `hypGamma`, `hypF`, `quinticHypF`, `eval_hypScaleV_mul_cosh_eq`, `quinticHypF_ne_eval`,
  `chebyshev_five_sinh`, `hypSinhF`, `quinticHypSinhF`, `quinticHypSinhF_eq_eval`,
  `strictMonoOn_hypScaleV_mul_cosh`, `bijOn_hypScaleV_mul_cosh`,
  `tendsto_hypScaleV_mul_cosh_atTop`, `not_mem_image_hypScaleV_mul_cosh_of_lt`,
  `hypScaleV_mul_cosh_eq_zero_of_m_eq_zero`, `eval_X_pow_five_sub_one_not_in_image`.
-/

public section

namespace Papers.arxiv_2603_28352

open Polynomial

private theorem chebyshev_T_five_eq :
    Polynomial.Chebyshev.T ℝ 5 = 16 * X ^ 5 - 20 * X ^ 3 + 5 * X := by
  have h2 : Polynomial.Chebyshev.T ℝ 2 = 2 * X ^ 2 - 1 := by
    rw [show (2 : ℤ) = 0 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
    ring
  have h3 : Polynomial.Chebyshev.T ℝ 3 = 4 * X ^ 3 - 3 * X := by
    rw [show (3 : ℤ) = 1 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    rw [show (1 + 1 : ℤ) = 2 by rfl, h2]
    simp [Polynomial.Chebyshev.T_one]
    ring
  have h4 : Polynomial.Chebyshev.T ℝ 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 := by
    rw [show (4 : ℤ) = 2 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
    rw [show (2 + 1 : ℤ) = 3 by rfl, h3, h2]
    ring
  rw [show (5 : ℤ) = 3 + 2 by rfl, Polynomial.Chebyshev.T_add_two]
  rw [show (3 + 1 : ℤ) = 4 by rfl, h4, h3]
  ring

/-! ### Section 7: Hyperbolic substitutions for `m ≥ 0` -/

/-- The quintuple-angle hyperbolic cosine identity
`16 * cosh φ ^ 5 - 20 * cosh φ ^ 3 + 5 * cosh φ = cosh (5 * φ)`, derived from the degree-five
Chebyshev polynomial of the first kind. -/
theorem chebyshev_five_cosh (φ : ℝ) :
    16 * Real.cosh φ ^ 5 - 20 * Real.cosh φ ^ 3 + 5 * Real.cosh φ = Real.cosh (5 * φ) := by
  have h := Polynomial.Chebyshev.T_real_cosh φ 5
  rw [chebyshev_T_five_eq] at h
  simpa using h

/-- The quintuple-angle hyperbolic sine identity
`16 * sinh φ ^ 5 + 20 * sinh φ ^ 3 + 5 * sinh φ = sinh (5 * φ)`. -/
theorem chebyshev_five_sinh (φ : ℝ) :
    16 * Real.sinh φ ^ 5 + 20 * Real.sinh φ ^ 3 + 5 * Real.sinh φ = Real.sinh (5 * φ) := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h5 : Real.exp (5 * φ) = Real.exp φ ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hm5 : Real.exp (-(5 * φ)) = Real.exp (-φ) ^ 5 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : Real.exp φ * Real.exp (-φ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h5, hm5]
  linear_combination
    (-(5 / 2) * Real.exp φ ^ 3 + 5 * Real.exp φ ^ 2 * Real.exp (-φ) - 5 / 2 * Real.exp φ -
      5 * Real.exp φ * Real.exp (-φ) ^ 2 + 5 / 2 * Real.exp (-φ) +
      5 / 2 * Real.exp (-φ) ^ 3) * hprod

/-- The hyperbolic scale factor `v = 2 * √(m / 5)` for a depressed quintic with `m ≥ 0`. -/
noncomputable def hypScaleV (m : ℝ) : ℝ :=
  2 * Real.sqrt (m / 5)

theorem hypScaleV_def (m : ℝ) : hypScaleV m = 2 * Real.sqrt (m / 5) := by rfl

@[simp]
theorem hypScaleV_zero : hypScaleV 0 = 0 := by
  simp [hypScaleV]

/-- Positivity of the hyperbolic scale factor `hypScaleV m` when `m > 0`. -/
theorem hypScaleV_pos {m : ℝ} (hm : 0 < m) : 0 < hypScaleV m := by
  rw [hypScaleV_def]
  positivity

/-- The square of `hypScaleV m` equals `4 * m / 5` for `m ≥ 0`. -/
theorem hypScaleV_sq {m : ℝ} (hm : 0 ≤ m) : hypScaleV m ^ 2 = 4 * m / 5 := by
  rw [hypScaleV_def, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- For `m > 0`, the rescaled cubic coefficient `16 * m / hypScaleV m ^ 2` equals `+20`. -/
theorem sixteen_mul_div_hypScaleV_sq {m : ℝ} (hm : 0 < m) :
    16 * m / hypScaleV m ^ 2 = 20 := by
  rw [hypScaleV_sq hm.le]
  field_simp [hm.ne']
  ring

/-- The quadratic-term hyperbolic parameter `α = 16 * n / v ^ 3`. -/
noncomputable def hypAlpha (m n : ℝ) : ℝ :=
  16 * n / hypScaleV m ^ 3

theorem hypAlpha_def (m n : ℝ) : hypAlpha m n = 16 * n / hypScaleV m ^ 3 := by rfl

@[simp]
theorem hypAlpha_zero_right (m : ℝ) : hypAlpha m 0 = 0 := by
  simp [hypAlpha]

/-- The linear-term hyperbolic parameter `β = 16 * p / v ^ 4 - 5`. -/
noncomputable def hypBeta (m p : ℝ) : ℝ :=
  16 * p / hypScaleV m ^ 4 - 5

theorem hypBeta_def (m p : ℝ) : hypBeta m p = 16 * p / hypScaleV m ^ 4 - 5 := by rfl

/-- The constant-term hyperbolic parameter `γ = 16 * q / v ^ 5`. -/
noncomputable def hypGamma (m q : ℝ) : ℝ :=
  16 * q / hypScaleV m ^ 5

theorem hypGamma_def (m q : ℝ) : hypGamma m q = 16 * q / hypScaleV m ^ 5 := by rfl

@[simp]
theorem hypGamma_zero_right (m : ℝ) : hypGamma m 0 = 0 := by
  simp [hypGamma]

/-- The hyperbolic cosine function `α * cosh φ ^ 2 + β * cosh φ + cosh (5 * φ) + γ`. -/
noncomputable def hypF (α β γ φ : ℝ) : ℝ :=
  α * Real.cosh φ ^ 2 + β * Real.cosh φ + Real.cosh (5 * φ) + γ

theorem hypF_def (α β γ φ : ℝ) :
    hypF α β γ φ = α * Real.cosh φ ^ 2 + β * Real.cosh φ + Real.cosh (5 * φ) + γ := by rfl

@[simp]
theorem hypF_zero (α β γ : ℝ) : hypF α β γ 0 = α + β + 1 + γ := by
  simp [hypF]

/-- The hyperbolic cosine reduction candidate attached to a depressed quintic
`t ^ 5 + m * t ^ 3 + n * t ^ 2 + p * t + q`. -/
noncomputable def quinticHypF (m n p q φ : ℝ) : ℝ :=
  hypF (hypAlpha m n) (hypBeta m p) (hypGamma m q) φ

theorem quinticHypF_def (m n p q φ : ℝ) :
    quinticHypF m n p q φ = hypF (hypAlpha m n) (hypBeta m p) (hypGamma m q) φ := by rfl

/-- Exact evaluation of the rescaled depressed quintic at `t = hypScaleV m * cosh φ` for `m > 0`:
since `16 * m / v ^ 2 = +20` while `chebyshev_five_cosh` has `-20 * cosh φ ^ 3`, a positive
residual `+ 40 * cosh φ ^ 3` remains. -/
theorem eval_hypScaleV_mul_cosh_eq {m : ℝ} (hm : 0 < m) (n p q φ : ℝ) :
    (16 / hypScaleV m ^ 5) *
      ((X ^ 5 + C m * X ^ 3 + C n * X ^ 2 + C p * X + C q : ℝ[X]).eval
        (hypScaleV m * Real.cosh φ)) =
      quinticHypF m n p q φ + 40 * Real.cosh φ ^ 3 := by
  have hv : hypScaleV m ≠ 0 := (hypScaleV_pos hm).ne'
  have h16 : 16 * m / hypScaleV m ^ 2 = 20 := sixteen_mul_div_hypScaleV_sq hm
  rw [quinticHypF_def, hypF_def, hypAlpha_def, hypBeta_def, hypGamma_def, ← chebyshev_five_cosh φ]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hm_eq : 16 * m = 20 * hypScaleV m ^ 2 := by
    have := congrArg (· * hypScaleV m ^ 2) h16
    simpa [div_mul_cancel₀ _ (pow_ne_zero 2 hv)] using this
  field_simp [hv]
  linear_combination Real.cosh φ ^ 3 * hypScaleV m ^ 3 * hm_eq

/-- For `m > 0`, the hyperbolic cosine expression `quinticHypF m n p q φ` never equals the rescaled
depressed quintic evaluated at `hypScaleV m * cosh φ`, because their difference is
`40 * cosh φ ^ 3 ≥ 40 > 0`. -/
theorem quinticHypF_ne_eval {m : ℝ} (hm : 0 < m) (n p q φ : ℝ) :
    quinticHypF m n p q φ ≠
      (16 / hypScaleV m ^ 5) *
        ((X ^ 5 + C m * X ^ 3 + C n * X ^ 2 + C p * X + C q : ℝ[X]).eval
          (hypScaleV m * Real.cosh φ)) := by
  rw [eval_hypScaleV_mul_cosh_eq hm]
  have hc : 0 < Real.cosh φ := Real.cosh_pos φ
  linarith [pow_pos hc 3]

/-- The hyperbolic sine function `α * sinh φ ^ 2 + β * sinh φ + sinh (5 * φ) + γ`. -/
noncomputable def hypSinhF (α β γ φ : ℝ) : ℝ :=
  α * Real.sinh φ ^ 2 + β * Real.sinh φ + Real.sinh (5 * φ) + γ

theorem hypSinhF_def (α β γ φ : ℝ) :
    hypSinhF α β γ φ = α * Real.sinh φ ^ 2 + β * Real.sinh φ + Real.sinh (5 * φ) + γ := by rfl

@[simp]
theorem hypSinhF_zero (α β γ : ℝ) : hypSinhF α β γ 0 = γ := by
  simp [hypSinhF]

/-- The corrected hyperbolic sine reduction attached to a depressed quintic
`t ^ 5 + m * t ^ 3 + n * t ^ 2 + p * t + q` with `m > 0`. -/
noncomputable def quinticHypSinhF (m n p q φ : ℝ) : ℝ :=
  hypSinhF (hypAlpha m n) (hypBeta m p) (hypGamma m q) φ

theorem quinticHypSinhF_def (m n p q φ : ℝ) :
    quinticHypSinhF m n p q φ = hypSinhF (hypAlpha m n) (hypBeta m p) (hypGamma m q) φ := by rfl

/-- For `m > 0`, substituting `t = hypScaleV m * sinh φ` matches the `+m * t ^ 3` term via
`chebyshev_five_sinh` and identifies `quinticHypSinhF m n p q φ` with
`(16 / hypScaleV m ^ 5) * P (hypScaleV m * sinh φ)`. -/
theorem quinticHypSinhF_eq_eval {m : ℝ} (hm : 0 < m) (n p q φ : ℝ) :
    quinticHypSinhF m n p q φ =
      (16 / hypScaleV m ^ 5) *
        ((X ^ 5 + C m * X ^ 3 + C n * X ^ 2 + C p * X + C q : ℝ[X]).eval
          (hypScaleV m * Real.sinh φ)) := by
  have hv : hypScaleV m ≠ 0 := (hypScaleV_pos hm).ne'
  have h16 : 16 * m / hypScaleV m ^ 2 = 20 := sixteen_mul_div_hypScaleV_sq hm
  rw [quinticHypSinhF_def, hypSinhF_def, hypAlpha_def, hypBeta_def, hypGamma_def,
    ← chebyshev_five_sinh φ]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hm_eq : 16 * m = 20 * hypScaleV m ^ 2 := by
    have := congrArg (· * hypScaleV m ^ 2) h16
    simpa [div_mul_cancel₀ _ (pow_ne_zero 2 hv)] using this
  field_simp [hv]
  linear_combination -(Real.sinh φ ^ 3 * hypScaleV m ^ 3 * hm_eq)

/-- For `m > 0`, the hyperbolic sine substitution `φ ↦ hypScaleV m * sinh φ` is strictly
increasing on `ℝ`. -/
theorem strictMono_hypScaleV_mul_sinh {m : ℝ} (hm : 0 < m) :
    StrictMono (fun φ ↦ hypScaleV m * Real.sinh φ) :=
  Real.sinh_strictMono.const_mul (hypScaleV_pos hm)

/-- For `m > 0`, the hyperbolic sine substitution `φ ↦ hypScaleV m * sinh φ` is a global bijection
`ℝ → ℝ`. -/
theorem bijective_hypScaleV_mul_sinh {m : ℝ} (hm : 0 < m) :
    Function.Bijective (fun φ ↦ hypScaleV m * Real.sinh φ) := by
  refine ⟨(strictMono_hypScaleV_mul_sinh hm).injective, fun t ↦ ?_⟩
  refine ⟨Real.arsinh (t / hypScaleV m), ?_⟩
  dsimp only
  rw [Real.sinh_arsinh, mul_div_cancel₀ _ (hypScaleV_pos hm).ne']

/-- For `m > 0`, the map `φ ↦ hypScaleV m * cosh φ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_hypScaleV_mul_cosh {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (fun φ ↦ hypScaleV m * Real.cosh φ) (Set.Ici 0) :=
  fun _ hx _ hy hxy ↦
    mul_lt_mul_of_pos_left (Real.cosh_strictMonoOn hx hy hxy) (hypScaleV_pos hm)

/-- For `m > 0`, the map `φ ↦ hypScaleV m * cosh φ` is injective on `[0, ∞)`. -/
theorem injOn_hypScaleV_mul_cosh {m : ℝ} (hm : 0 < m) :
    Set.InjOn (fun φ ↦ hypScaleV m * Real.cosh φ) (Set.Ici 0) :=
  (strictMonoOn_hypScaleV_mul_cosh hm).injOn

/-- For `m > 0`, the map `φ ↦ hypScaleV m * cosh φ` maps `[0, ∞)` surjectively onto `[v, ∞)`. -/
theorem surjOn_hypScaleV_mul_cosh {m : ℝ} (hm : 0 < m) :
    Set.SurjOn (fun φ ↦ hypScaleV m * Real.cosh φ) (Set.Ici 0) (Set.Ici (hypScaleV m)) := by
  intro t ht
  have hv : 0 < hypScaleV m := hypScaleV_pos hm
  have h1 : 1 ≤ t / hypScaleV m := (one_le_div hv).2 ht
  refine ⟨Real.arcosh (t / hypScaleV m), Real.arcosh_nonneg h1, ?_⟩
  dsimp only
  rw [Real.cosh_arcosh h1, mul_div_cancel₀ _ hv.ne']

/-- For `m > 0`, the map `φ ↦ hypScaleV m * cosh φ` is a bijection from `[0, ∞)` onto `[v, ∞)`. -/
theorem bijOn_hypScaleV_mul_cosh {m : ℝ} (hm : 0 < m) :
    Set.BijOn (fun φ ↦ hypScaleV m * Real.cosh φ) (Set.Ici 0) (Set.Ici (hypScaleV m)) := by
  refine ⟨fun φ _ ↦ ?_, injOn_hypScaleV_mul_cosh hm, surjOn_hypScaleV_mul_cosh hm⟩
  have hv : 0 < hypScaleV m := hypScaleV_pos hm
  simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh φ) hv.le

/-- For `m > 0`, the hyperbolic substitution `φ ↦ hypScaleV m * cosh φ` is unbounded above as
`φ → +∞`. -/
theorem tendsto_hypScaleV_mul_cosh_atTop {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (fun φ ↦ hypScaleV m * Real.cosh φ) Filter.atTop Filter.atTop := by
  have hcosh : Filter.Tendsto Real.cosh Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun φ ↦ ?_)
      (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-φ)]
  exact hcosh.const_mul_atTop (hypScaleV_pos hm)

/-- For `m > 0`, no value `t < hypScaleV m` (in particular, no nonpositive root `t ≤ 0`) lies in
the range of `φ ↦ hypScaleV m * cosh φ`. -/
theorem not_mem_image_hypScaleV_mul_cosh_of_lt {m t : ℝ} (hm : 0 < m) (ht : t < hypScaleV m) :
    t ∉ (fun φ ↦ hypScaleV m * Real.cosh φ) '' Set.univ := by
  rintro ⟨φ, -, rfl⟩
  have hle : hypScaleV m ≤ hypScaleV m * Real.cosh φ := by
    simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh φ) (hypScaleV_pos hm).le
  linarith

/-- When `m = 0`, the hyperbolic substitution collapses identically to `0`. -/
theorem hypScaleV_mul_cosh_eq_zero_of_m_eq_zero (φ : ℝ) :
    hypScaleV 0 * Real.cosh φ = 0 := by
  simp

/-- When `m = 0`, the depressed quintic `X ^ 5 - C 1` has the real root `t = 1`, which lies outside
the collapsed range `{0}` of `φ ↦ hypScaleV 0 * cosh φ`. -/
theorem eval_X_pow_five_sub_one_not_in_image :
    (X ^ 5 - C 1 : ℝ[X]).eval 1 = 0 ∧
      (1 : ℝ) ∉ (fun φ ↦ hypScaleV 0 * Real.cosh φ) '' Set.univ := by
  refine ⟨by simp, ?_⟩
  rintro ⟨φ, -, hφ⟩
  simp at hφ

/-! ### Sections 3 & 6: Biquadratic critical-point solver (`α = 0`) and Remark erratum -/

/-- Exact closed-form characterization of real solutions to the biquadratic critical-point equation
`80 * x ^ 4 - 60 * x ^ 2 + (β + 5) = 0`. -/
theorem biquadratic_crit_eq_zero_iff (β x : ℝ) :
    80 * x ^ 4 - 60 * x ^ 2 + (β + 5) = 0 ↔
      β ≤ 25 / 4 ∧
        (x ^ 2 = (3 + Real.sqrt (9 - 4 * (β + 5) / 5)) / 8 ∨
          x ^ 2 = (3 - Real.sqrt (9 - 4 * (β + 5) / 5)) / 8) := by
  have hcomp :
      80 * x ^ 4 - 60 * x ^ 2 + (β + 5) =
        5 / 4 * ((8 * x ^ 2 - 3) ^ 2 - (9 - 4 * (β + 5) / 5)) := by
    ring
  rw [hcomp, mul_eq_zero]
  have h54 : (5 / 4 : ℝ) ≠ 0 := by norm_num
  simp only [h54, false_or, sub_eq_zero]
  constructor
  · intro h
    have hd : 0 ≤ 9 - 4 * (β + 5) / 5 := h ▸ sq_nonneg (8 * x ^ 2 - 3)
    have hβ : β ≤ 25 / 4 := by linarith
    refine ⟨hβ, ?_⟩
    have hsq : (8 * x ^ 2 - 3) ^ 2 = Real.sqrt (9 - 4 * (β + 5) / 5) ^ 2 := by
      rw [Real.sq_sqrt hd, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left; linarith
    · right; linarith
  · rintro ⟨hβ, hpos | hneg⟩
    · have hd : 0 ≤ 9 - 4 * (β + 5) / 5 := by linarith
      have h8 : 8 * x ^ 2 - 3 = Real.sqrt (9 - 4 * (β + 5) / 5) := by linarith
      rw [h8, Real.sq_sqrt hd]
    · have hd : 0 ≤ 9 - 4 * (β + 5) / 5 := by linarith
      have h8 : 8 * x ^ 2 - 3 = -Real.sqrt (9 - 4 * (β + 5) / 5) := by linarith
      rw [h8, neg_sq, Real.sq_sqrt hd]

/-- When `β > 25 / 4`, the biquadratic critical-point equation has no real solutions. -/
theorem biquadratic_crit_no_roots_of_gt {β : ℝ} (hβ : 25 / 4 < β) (x : ℝ) :
    80 * x ^ 4 - 60 * x ^ 2 + (β + 5) ≠ 0 := by
  intro h
  have hle := ((biquadratic_crit_eq_zero_iff β x).mp h).1
  linarith

/-- Exact characterization of interior critical-point roots `x ∈ (-1, 1)` of the biquadratic
equation `80 * x ^ 4 - 60 * x ^ 2 + (β + 5) = 0`. -/
theorem biquadratic_crit_roots_in_Ioo_iff (β x : ℝ) :
    x ∈ Set.Ioo (-1 : ℝ) 1 ∧ 80 * x ^ 4 - 60 * x ^ 2 + (β + 5) = 0 ↔
      β ≤ 25 / 4 ∧
        ((x ^ 2 = (3 + Real.sqrt (9 - 4 * (β + 5) / 5)) / 8 ∧ -25 < β) ∨
          (x ^ 2 = (3 - Real.sqrt (9 - 4 * (β + 5) / 5)) / 8 ∧ -5 ≤ β)) := by
  have hIoo : x ∈ Set.Ioo (-1 : ℝ) 1 ↔ x ^ 2 < 1 := by
    rw [Set.mem_Ioo, sq_lt_one_iff_abs_lt_one, abs_lt]
  rw [hIoo, biquadratic_crit_eq_zero_iff]
  constructor
  · rintro ⟨hx1, hβ, hplus | hminus⟩
    · refine ⟨hβ, Or.inl ⟨hplus, ?_⟩⟩
      have hlt : Real.sqrt (9 - 4 * (β + 5) / 5) < 5 := by linarith
      have hd : 0 ≤ 9 - 4 * (β + 5) / 5 := by linarith
      have hsq : 9 - 4 * (β + 5) / 5 < 25 := by
        calc 9 - 4 * (β + 5) / 5 = Real.sqrt (9 - 4 * (β + 5) / 5) ^ 2 := (Real.sq_sqrt hd).symm
          _ < 5 ^ 2 := by nlinarith [Real.sqrt_nonneg (9 - 4 * (β + 5) / 5)]
          _ = 25 := by norm_num
      linarith
    · refine ⟨hβ, Or.inr ⟨hminus, ?_⟩⟩
      have hle : Real.sqrt (9 - 4 * (β + 5) / 5) ≤ 3 := by
        have h0 : 0 ≤ x ^ 2 := sq_nonneg x
        linarith
      have hd : 0 ≤ 9 - 4 * (β + 5) / 5 := by linarith
      have hsq : 9 - 4 * (β + 5) / 5 ≤ 9 := by
        calc 9 - 4 * (β + 5) / 5 = Real.sqrt (9 - 4 * (β + 5) / 5) ^ 2 := (Real.sq_sqrt hd).symm
          _ ≤ 3 ^ 2 := by nlinarith [Real.sqrt_nonneg (9 - 4 * (β + 5) / 5)]
          _ = 9 := by norm_num
      linarith
  · rintro ⟨hβ, ⟨hplus, hgt⟩ | ⟨hminus, hge⟩⟩
    · refine ⟨?_, hβ, Or.inl hplus⟩
      have hd : 9 - 4 * (β + 5) / 5 < 5 ^ 2 := by linarith
      have hrt : Real.sqrt (9 - 4 * (β + 5) / 5) < 5 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5)]
        exact hd
      linarith
    · refine ⟨?_, hβ, Or.inr hminus⟩
      have hnn : 0 ≤ Real.sqrt (9 - 4 * (β + 5) / 5) := Real.sqrt_nonneg _
      linarith

/-- Interior angles `θ ∈ (0, π)` satisfying the biquadratic critical-point equation at
`x = Real.cos θ` are characterized by `β ≤ 25 / 4` and the closed-form branches for
`Real.cos θ ^ 2`. -/
theorem biquadratic_crit_cos_eq_zero_iff {β θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    80 * Real.cos θ ^ 4 - 60 * Real.cos θ ^ 2 + (β + 5) = 0 ↔
      β ≤ 25 / 4 ∧
        ((Real.cos θ ^ 2 = (3 + Real.sqrt (9 - 4 * (β + 5) / 5)) / 8 ∧ -25 < β) ∨
          (Real.cos θ ^ 2 = (3 - Real.sqrt (9 - 4 * (β + 5) / 5)) / 8 ∧ -5 ≤ β)) := by
  have hx : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have hlt := Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self hθ)
        ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
      simpa using hlt
    · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        (Set.Ioo_subset_Icc_self hθ) hθ.1
      simpa using hlt
  rw [← biquadratic_crit_roots_in_Ioo_iff β (Real.cos θ)]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- Every interior root `x ∈ (-1, 1)` of `80 * x ^ 4 - 60 * x ^ 2 + (β + 5) = 0` lifts via
`θ = Real.arccos x` to an interior angle `θ ∈ (0, π)` satisfying the cosine form of the
biquadratic critical-point equation. -/
theorem biquadratic_crit_arccos_mem_Ioo {β x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hroot : 80 * x ^ 4 - 60 * x ^ 2 + (β + 5) = 0) :
    Real.arccos x ∈ Set.Ioo 0 Real.pi ∧
      Real.cos (Real.arccos x) = x ∧
      80 * Real.cos (Real.arccos x) ^ 4 - 60 * Real.cos (Real.arccos x) ^ 2 + (β + 5) = 0 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1.le hx.2.le
  refine ⟨⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩, hcos, ?_⟩
  rwa [hcos]

/-- Counterexample refuting the plus branch of the printed closed-form formula
`x ^ 2 = (3 + √(9 - (β + 5))) / 8` at `β = 0`: the candidate `x = √(5 / 8)` lies in `(-1, 1)`
yet evaluates `80 * x ^ 4 - 60 * x ^ 2 + (0 + 5)` to `-5 / 4 ≠ 0`. -/
theorem counterexample_biquadratic_printed_plus :
    let x := Real.sqrt (5 / 8)
    x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      80 * x ^ 4 - 60 * x ^ 2 + (0 + 5) = -5 / 4 ∧
      80 * x ^ 4 - 60 * x ^ 2 + (0 + 5) ≠ 0 := by
  dsimp only
  have hsq : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (5 / 8) ^ 4 = (5 / 8) ^ 2 := by
    calc Real.sqrt (5 / 8) ^ 4 = (Real.sqrt (5 / 8) ^ 2) ^ 2 := by ring
      _ = (5 / 8) ^ 2 := by rw [hsq]
  have hlt : Real.sqrt (5 / 8) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hval : 80 * Real.sqrt (5 / 8) ^ 4 - 60 * Real.sqrt (5 / 8) ^ 2 + (0 + 5) = -5 / 4 := by
    rw [h4, hsq]
    norm_num
  exact ⟨⟨by linarith [Real.sqrt_nonneg (5 / 8)], hlt⟩, hval, by linarith⟩

/-- Counterexample refuting the minus branch of the printed closed-form formula
`x ^ 2 = (3 - √(9 - (β + 5))) / 8` at `β = 0`: the candidate `x = √(1 / 8)` lies in `(-1, 1)`
yet evaluates `80 * x ^ 4 - 60 * x ^ 2 + (0 + 5)` to `-5 / 4 ≠ 0`. -/
theorem counterexample_biquadratic_printed_minus :
    let x := Real.sqrt (1 / 8)
    x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      80 * x ^ 4 - 60 * x ^ 2 + (0 + 5) = -5 / 4 ∧
      80 * x ^ 4 - 60 * x ^ 2 + (0 + 5) ≠ 0 := by
  dsimp only
  have hsq : Real.sqrt (1 / 8) ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (1 / 8) ^ 4 = (1 / 8) ^ 2 := by
    calc Real.sqrt (1 / 8) ^ 4 = (Real.sqrt (1 / 8) ^ 2) ^ 2 := by ring
      _ = (1 / 8) ^ 2 := by rw [hsq]
  have hlt : Real.sqrt (1 / 8) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hval : 80 * Real.sqrt (1 / 8) ^ 4 - 60 * Real.sqrt (1 / 8) ^ 2 + (0 + 5) = -5 / 4 := by
    rw [h4, hsq]
    norm_num
  exact ⟨⟨by linarith [Real.sqrt_nonneg (1 / 8)], hlt⟩, hval, by linarith⟩

/-- At `β = 0`, the exact solutions to `80 * x ^ 4 - 60 * x ^ 2 + 5 = 0` are
`x ^ 2 = (3 ± √5) / 8`, matching `cos (k * π / 5)` for `k = 1, 2, 3, 4`. -/
theorem biquadratic_crit_beta_zero_eq_zero_iff (x : ℝ) :
    80 * x ^ 4 - 60 * x ^ 2 + 5 = 0 ↔
      x ^ 2 = (3 + Real.sqrt 5) / 8 ∨ x ^ 2 = (3 - Real.sqrt 5) / 8 := by
  have h := biquadratic_crit_eq_zero_iff 0 x
  have hβ : (0 : ℝ) ≤ 25 / 4 := by norm_num
  have h9 : (9 - 4 * ((0 : ℝ) + 5) / 5 : ℝ) = 5 := by norm_num
  rw [h9] at h
  simpa [hβ] using h

end Papers.arxiv_2603_28352
