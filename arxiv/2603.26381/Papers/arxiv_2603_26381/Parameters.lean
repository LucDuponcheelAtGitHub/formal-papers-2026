module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_26381.Recurrence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence Parameter Thresholds for ABNKAm and Hybrid ABNKAm

This module defines the repaired convergence-rate threshold constants (`abnkWorstRate`, `epsZero`,
`boundC1`, `momentumGain`, `boundC2`, `boundC4Repaired`) parameterized by the tangential-cone
modulus `η` and block-scale factor `R ≥ 1`, proves positivity, interval bounds, and quadratic
rate inequalities for the two-step and hybrid recurrence coefficients, and records the literal
source parameter formulas (`paperEpsZero`, `paperEpsOne`, `paperBoundC3`, `paperBoundC4`) used in
discrepancy counterexamples.

## Main declarations

- `NonlinearKaczmarz.abnkWorstRate`: worst-case one-step ABNK2 contraction factor
  $d = 1 - (1 - 2\eta) / R$.
- `NonlinearKaczmarz.epsZero`: repaired upper angle threshold $\varepsilon_0(\eta, R) \in (0, 1)$.
- `NonlinearKaczmarz.boundC1`: repaired condition-number upper bound $C_1(\eta, R, \gamma) > 1$.
- `NonlinearKaczmarz.momentumGain`: angle- and conditioning-dependent gain
  $c = (1 - 2\eta\gamma) / (R K^2 \gamma^2)$.
- `NonlinearKaczmarz.boundC2`: momentum upper bound $C_2(\eta, R, \gamma, K) > 0$.
- `NonlinearKaczmarz.boundC4Repaired`: repaired hybrid momentum upper bound
  $C_4^{\mathrm{rep}}(\eta, R, \gamma, K) > 0$ ensuring both $q < d^2 < 1$ and $b_3 + \xi < 1$.
- `NonlinearKaczmarz.ideal_coeff_properties`, `NonlinearKaczmarz.hybrid_coeff_properties`:
  all algebraic inequalities required by the two-step and hybrid convergence inductions.
- `NonlinearKaczmarz.paperEpsZero`, `NonlinearKaczmarz.paperEpsOne`,
  `NonlinearKaczmarz.paperBoundC3`, `NonlinearKaczmarz.paperBoundC4`: literal parameter formulas
  from `ex_article.tex`.

## Source correspondence

- `ex_article.tex` (`arXiv:2603.26381v1`):
  - Section 3.1 (`Theorem 3.9` preliminaries, lines 627–637):
    `NonlinearKaczmarz.abnkWorstRate`, `NonlinearKaczmarz.epsZero`, `NonlinearKaczmarz.boundC1`,
    `NonlinearKaczmarz.momentumGain`, `NonlinearKaczmarz.boundC2`,
    `NonlinearKaczmarz.ideal_coeff_properties`, `NonlinearKaczmarz.paperEpsZero`.
  - Section 3.2 (`Theorem 3.12` preliminaries, lines 841–852):
    `NonlinearKaczmarz.boundC4Repaired`, `NonlinearKaczmarz.hybrid_coeff_properties`,
    `NonlinearKaczmarz.paperEpsOne`, `NonlinearKaczmarz.paperBoundC3`,
    `NonlinearKaczmarz.paperBoundC4`.

## Formalization notes

- On `ex_article.tex:627` (and inside `min` on `ex_article.tex:842`), the source writes
  `+\eta(1+\eta^2)` instead of `-\eta(1+\eta^2)` in the numerator of `\varepsilon_0`, forcing
  `\varepsilon_0 > 1` for every `\eta \in (0, 1/2)`. `epsZero` uses the corrected `-\eta R` sign.
- In `Theorem 3.12` (`ex_article.tex:848–850, 933`), a sign discrepancy in the quadratic
  verification of `b_3 + \xi < 1` leaves `C_4` unable to prevent `b_3 + \xi \ge 1` when `b_1` is
  negative. `boundC4Repaired` enforces `2 \beta_{\max}^2 + \beta_{\max} < d^2 (1 - b_3)` and
  shifts `a_1 = \max(b_1, d^2 + b_3 - 1)`.
-/

public section

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### 1. Repaired Parameter Definitions -/

/-- Worst-case one-step ABNK2 contraction factor $d = 1 - \frac{1 - 2\eta}{R}$. -/
noncomputable def abnkWorstRate (η R : ℝ) : ℝ :=
  1 - (1 - 2 * η) / R

theorem abnkWorstRate_def (η R : ℝ) :
    abnkWorstRate η R = 1 - (1 - 2 * η) / R := by
  rfl

/-- Repaired upper angle threshold $\varepsilon_0(\eta, R)$, the positive root of
$D \gamma^2 + 2\eta R \gamma - R = 0$ where $D = (1 - 2\eta)(2R - 1 + 2\eta)$. -/
noncomputable def epsZero (η R : ℝ) : ℝ :=
  (-η * R + Real.sqrt (η ^ 2 * R ^ 2 + R * ((1 - 2 * η) * (2 * R - 1 + 2 * η)))) /
    ((1 - 2 * η) * (2 * R - 1 + 2 * η))

theorem epsZero_def (η R : ℝ) :
    epsZero η R =
      (-η * R + Real.sqrt (η ^ 2 * R ^ 2 + R * ((1 - 2 * η) * (2 * R - 1 + 2 * η)))) /
        ((1 - 2 * η) * (2 * R - 1 + 2 * η)) := by
  rfl

/-- Repaired condition-number bound $C_1(\eta, R, \gamma) =
\sqrt{\frac{(1 - 2\eta\gamma) R}{(1 - 2\eta)(2R - 1 + 2\eta)\gamma^2}}$. -/
noncomputable def boundC1 (η R γ : ℝ) : ℝ :=
  Real.sqrt (((1 - 2 * η * γ) * R) / (((1 - 2 * η) * (2 * R - 1 + 2 * η)) * γ ^ 2))

theorem boundC1_def (η R γ : ℝ) :
    boundC1 η R γ =
      Real.sqrt (((1 - 2 * η * γ) * R) / (((1 - 2 * η) * (2 * R - 1 + 2 * η)) * γ ^ 2)) := by
  rfl

/-- Angle- and condition-number-dependent descent gain
$c = \frac{1 - 2\eta\gamma}{R K^2 \gamma^2}$. -/
noncomputable def momentumGain (η R γ K : ℝ) : ℝ :=
  (1 - 2 * η * γ) / (R * K ^ 2 * γ ^ 2)

theorem momentumGain_def (η R γ K : ℝ) :
    momentumGain η R γ K = (1 - 2 * η * γ) / (R * K ^ 2 * γ ^ 2) := by
  rfl

/-- Repaired momentum upper bound $C_2(\eta, R, \gamma, K)$ ensuring both `b₁ + b₂ < 1` and
`q < d^2`. -/
noncomputable def boundC2 (η R γ K : ℝ) : ℝ :=
  let d := abnkWorstRate η R
  let c := momentumGain η R γ K
  min
    ((Real.sqrt ((1 + 3 * d ^ 2) ^ 2 + 8 * (1 + d ^ 2) * (d ^ 4 + d ^ 2 * c - d ^ 2)) -
      (1 + 3 * d ^ 2)) / (4 * (1 + d ^ 2)))
    ((Real.sqrt (1 + c) - 1) / 2)

theorem boundC2_def (η R γ K : ℝ) :
    boundC2 η R γ K =
      min
        ((Real.sqrt ((1 + 3 * abnkWorstRate η R ^ 2) ^ 2 +
            8 * (1 + abnkWorstRate η R ^ 2) *
              (abnkWorstRate η R ^ 4 + abnkWorstRate η R ^ 2 * momentumGain η R γ K -
                abnkWorstRate η R ^ 2)) -
          (1 + 3 * abnkWorstRate η R ^ 2)) / (4 * (1 + abnkWorstRate η R ^ 2)))
        ((Real.sqrt (1 + momentumGain η R γ K) - 1) / 2) := by
  rfl

/-- Repaired hybrid momentum upper bound $C_4^{\mathrm{rep}}(\eta, R, \gamma, K)$ further
ensuring `2 β_max^2 + β_max < d^2 (1 - b₃)` so that `b₃ + ξ < 1` holds unconditionally. -/
noncomputable def boundC4Repaired (η R γ K : ℝ) : ℝ :=
  min (boundC2 η R γ K)
    ((-1 + Real.sqrt (1 + 8 * abnkWorstRate η R ^ 2 * ((1 - 2 * η) / (R * K ^ 2)))) / 4)

theorem boundC4Repaired_def (η R γ K : ℝ) :
    boundC4Repaired η R γ K =
      min (boundC2 η R γ K)
        ((-1 + Real.sqrt (1 + 8 * abnkWorstRate η R ^ 2 * ((1 - 2 * η) / (R * K ^ 2)))) / 4) := by
  rfl

/-! ### 2. Literal Source Threshold Formulas -/

/-- Literal formula for $\varepsilon_0$ from line 627 of `ex_article.tex`. -/
noncomputable def paperEpsZero (η : ℝ) : ℝ :=
  (η * (1 + η ^ 2) +
      Real.sqrt (η ^ 2 * (1 + η ^ 2) ^ 2 + (1 + η ^ 2) * (1 - 2 * η ^ 2 - 4 * η ^ 3))) /
    (1 - 2 * η ^ 2 - 4 * η ^ 3)

theorem paperEpsZero_def (η : ℝ) :
    paperEpsZero η =
      (η * (1 + η ^ 2) +
          Real.sqrt (η ^ 2 * (1 + η ^ 2) ^ 2 + (1 + η ^ 2) * (1 - 2 * η ^ 2 - 4 * η ^ 3))) /
        (1 - 2 * η ^ 2 - 4 * η ^ 3) := by
  rfl

/-- Literal formula for $\varepsilon_1$ from line 842 of `ex_article.tex`. -/
noncomputable def paperEpsOne (η : ℝ) : ℝ :=
  min (paperEpsZero η) ((-η + Real.sqrt (2 * η ^ 2 + 2 * η)) / (η ^ 2 + 2 * η))

theorem paperEpsOne_def (η : ℝ) :
    paperEpsOne η =
      min (paperEpsZero η) ((-η + Real.sqrt (2 * η ^ 2 + 2 * η)) / (η ^ 2 + 2 * η)) := by
  rfl

/-- Literal formula for $C_3(\eta, \gamma)$ from line 846 of `ex_article.tex`. -/
noncomputable def paperBoundC3 (η γ : ℝ) : ℝ :=
  min
    (Real.sqrt ((1 - 2 * η * γ + (1 - 2 * η) * γ ^ 2) / ((1 + η ^ 2) * γ ^ 2)))
    (Real.sqrt (((1 - 2 * η * γ) * (1 + η ^ 2)) / ((1 - 2 * η ^ 2 - 4 * η ^ 3) * γ ^ 2)))

theorem paperBoundC3_def (η γ : ℝ) :
    paperBoundC3 η γ =
      min
        (Real.sqrt ((1 - 2 * η * γ + (1 - 2 * η) * γ ^ 2) / ((1 + η ^ 2) * γ ^ 2)))
        (Real.sqrt (((1 - 2 * η * γ) * (1 + η ^ 2)) / ((1 - 2 * η ^ 2 - 4 * η ^ 3) * γ ^ 2))) := by
  rfl

/-- Literal formula for $C_4(\eta, \gamma, K)$ from lines 849–850 of `ex_article.tex`. -/
noncomputable def paperBoundC4 (η γ K : ℝ) : ℝ :=
  let c := momentumGain η (1 + η ^ 2) γ K
  let b₃ := 1 - (1 - 2 * η) / ((1 + η ^ 2) * K ^ 2)
  min (boundC2 η (1 + η ^ 2) γ K)
    ((Real.sqrt ((4 - 3 * b₃) ^ 2 + 8 * (2 - b₃) * (1 - b₃) * (c - b₃)) - (4 - 3 * b₃)) /
      (4 * (2 - b₃)))

theorem paperBoundC4_def (η γ K : ℝ) :
    paperBoundC4 η γ K =
      let c := momentumGain η (1 + η ^ 2) γ K
      let b₃ := 1 - (1 - 2 * η) / ((1 + η ^ 2) * K ^ 2)
      min (boundC2 η (1 + η ^ 2) γ K)
        ((Real.sqrt ((4 - 3 * b₃) ^ 2 + 8 * (2 - b₃) * (1 - b₃) * (c - b₃)) - (4 - 3 * b₃)) /
          (4 * (2 - b₃))) := by
  rfl

/-! ### 3. Algebraic Properties of the Repaired Thresholds -/

/-- Bounds `0 < abnkWorstRate η R < 1` under `0 ≤ η < 1/2`, `1 ≤ R`, and `0 < η ∨ 1 < R`. -/
theorem abnkWorstRate_bounds {η R : ℝ} (_hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R)
    (hstrict : 0 < η ∨ 1 < R) :
    0 < abnkWorstRate η R ∧ abnkWorstRate η R < 1 := by
  rw [abnkWorstRate_def]
  have h12η : 0 < 1 - 2 * η := by linarith
  have hlt : 1 - 2 * η < R := by rcases hstrict with h | h <;> linarith
  constructor
  · rw [sub_pos, div_lt_one (by linarith)]
    exact hlt
  · rw [sub_lt_self_iff]
    exact div_pos h12η (by linarith)

private lemma denom_D_pos {η R : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) :
    0 < (1 - 2 * η) * (2 * R - 1 + 2 * η) := by
  have h1 : 0 < 1 - 2 * η := by linarith
  have h2 : 0 < 2 * R - 1 + 2 * η := by linarith
  exact mul_pos h1 h2

private lemma one_sub_abnkWorstRate_sq {η R : ℝ} (hR : 1 ≤ R) :
    1 - abnkWorstRate η R ^ 2 = ((1 - 2 * η) * (2 * R - 1 + 2 * η)) / R ^ 2 := by
  have hR0 : R ≠ 0 := by linarith
  rw [abnkWorstRate_def]
  field_simp [hR0]
  ring

private lemma epsZero_quadratic {η R : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) :
    ((1 - 2 * η) * (2 * R - 1 + 2 * η)) * epsZero η R ^ 2 + 2 * η * R * epsZero η R = R := by
  set D := (1 - 2 * η) * (2 * R - 1 + 2 * η)
  have hD_pos : 0 < D := denom_D_pos hη₀ hη hR
  have hdisc_nn : 0 ≤ η ^ 2 * R ^ 2 + R * D :=
    add_nonneg (mul_nonneg (sq_nonneg η) (sq_nonneg R)) (mul_nonneg (by linarith) hD_pos.le)
  have hsq : Real.sqrt (η ^ 2 * R ^ 2 + R * D) ^ 2 = η ^ 2 * R ^ 2 + R * D :=
    Real.sq_sqrt hdisc_nn
  rw [epsZero_def]
  have heq : D * ((-η * R + Real.sqrt (η ^ 2 * R ^ 2 + R * D)) / D) + η * R =
      Real.sqrt (η ^ 2 * R ^ 2 + R * D) := by
    field_simp [hD_pos.ne']
    ring
  have hsq2 : (D * ((-η * R + Real.sqrt (η ^ 2 * R ^ 2 + R * D)) / D) + η * R) ^ 2 =
      η ^ 2 * R ^ 2 + R * D := by
    rw [heq, hsq]
  have hmul : D * (D * ((-η * R + Real.sqrt (η ^ 2 * R ^ 2 + R * D)) / D) ^ 2 +
      2 * η * R * ((-η * R + Real.sqrt (η ^ 2 * R ^ 2 + R * D)) / D) - R) = 0 := by
    nlinarith [hsq2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hD_pos.ne')

/-- `0 < epsZero η R` whenever `0 ≤ η < 1/2` and `1 ≤ R`. -/
theorem epsZero_pos {η R : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) :
    0 < epsZero η R := by
  set D := (1 - 2 * η) * (2 * R - 1 + 2 * η)
  have hD_pos : 0 < D := denom_D_pos hη₀ hη hR
  have hηR_nn : 0 ≤ η * R := mul_nonneg hη₀ (by linarith)
  have hlt : η ^ 2 * R ^ 2 < η ^ 2 * R ^ 2 + R * D := by
    linarith [mul_pos (by linarith : 0 < R) hD_pos]
  have hsqrt : η * R < Real.sqrt (η ^ 2 * R ^ 2 + R * D) := by
    have h1 : Real.sqrt ((η * R) ^ 2) < Real.sqrt (η ^ 2 * R ^ 2 + R * D) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    rwa [Real.sqrt_sq hηR_nn] at h1
  rw [epsZero_def]
  exact div_pos (by linarith) hD_pos

private lemma lt_epsZero_iff {η R t : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R)
    (ht : 0 ≤ t) :
    t < epsZero η R ↔ ((1 - 2 * η) * (2 * R - 1 + 2 * η)) * t ^ 2 + 2 * η * R * t < R := by
  set D := (1 - 2 * η) * (2 * R - 1 + 2 * η)
  set e := epsZero η R
  have hD_pos : 0 < D := denom_D_pos hη₀ hη hR
  have he_pos : 0 < e := epsZero_pos hη₀ hη hR
  have hquad : D * e ^ 2 + 2 * η * R * e = R := epsZero_quadratic hη₀ hη hR
  have hpos_fac : 0 < D * (e + t) + 2 * η * R := by
    nlinarith [mul_nonneg hη₀ (by linarith : 0 ≤ R)]
  have hdiff : R - (D * t ^ 2 + 2 * η * R * t) = (e - t) * (D * (e + t) + 2 * η * R) := by
    have hfac : (D * e ^ 2 + 2 * η * R * e) - (D * t ^ 2 + 2 * η * R * t) =
        (e - t) * (D * (e + t) + 2 * η * R) := by
      ring
    linarith
  constructor
  · intro hte
    have hmul : 0 < (e - t) * (D * (e + t) + 2 * η * R) := mul_pos (sub_pos.mpr hte) hpos_fac
    linarith
  · intro hlt
    have hmul : 0 < (e - t) * (D * (e + t) + 2 * η * R) := by linarith
    have he_sub : 0 < e - t := (mul_pos_iff_of_pos_right hpos_fac).mp hmul
    linarith

private lemma epsZero_lt_iff {η R t : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R)
    (ht : 0 ≤ t) :
    epsZero η R < t ↔ R < ((1 - 2 * η) * (2 * R - 1 + 2 * η)) * t ^ 2 + 2 * η * R * t := by
  set D := (1 - 2 * η) * (2 * R - 1 + 2 * η)
  set e := epsZero η R
  have hD_pos : 0 < D := denom_D_pos hη₀ hη hR
  have he_pos : 0 < e := epsZero_pos hη₀ hη hR
  have hquad : D * e ^ 2 + 2 * η * R * e = R := epsZero_quadratic hη₀ hη hR
  have hpos_fac : 0 < D * (e + t) + 2 * η * R := by
    nlinarith [mul_nonneg hη₀ (by linarith : 0 ≤ R)]
  have hdiff : (D * t ^ 2 + 2 * η * R * t) - R = (t - e) * (D * (e + t) + 2 * η * R) := by
    have hfac : (D * t ^ 2 + 2 * η * R * t) - (D * e ^ 2 + 2 * η * R * e) =
        (t - e) * (D * (e + t) + 2 * η * R) := by
      ring
    linarith
  constructor
  · intro het
    have hmul : 0 < (t - e) * (D * (e + t) + 2 * η * R) := mul_pos (sub_pos.mpr het) hpos_fac
    linarith
  · intro hgt
    have hmul : 0 < (t - e) * (D * (e + t) + 2 * η * R) := by linarith
    have ht_sub : 0 < t - e := (mul_pos_iff_of_pos_right hpos_fac).mp hmul
    linarith

/-- For `0 ≤ η < 1/2` and `1 ≤ R`, `1 / √2 < epsZero η R`. -/
theorem one_div_sqrt_two_lt_epsZero {η R : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) :
    1 / Real.sqrt 2 < epsZero η R := by
  have hsqrt2_gt : 1 < Real.sqrt 2 :=
    lt_of_eq_of_lt Real.sqrt_one.symm (Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  have ht_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
  rw [lt_epsZero_iff hη₀ hη hR ht_nn]
  have h12η : 0 < 1 - 2 * η := by linarith
  have hD_lt : (1 - 2 * η) * (2 * R - 1 + 2 * η) < 2 * R * (1 - 2 * η) := by nlinarith
  have hterm1 :
      ((1 - 2 * η) * (2 * R - 1 + 2 * η)) * (1 / Real.sqrt 2) ^ 2 < R * (1 - 2 * η) := by
    rw [one_div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have ht_le1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr hsqrt2_gt.le
  have hterm2 : 2 * η * R * (1 / Real.sqrt 2) ≤ 2 * η * R := by
    simpa using mul_le_mul_of_nonneg_left ht_le1 (by nlinarith : 0 ≤ 2 * η * R)
  linarith

/-- When `0 < η` or `1 < R` (with `0 ≤ η < 1/2` and `1 ≤ R`), `epsZero η R < 1`. -/
theorem epsZero_lt_one {η R : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R)
    (hstrict : 0 < η ∨ 1 < R) :
    epsZero η R < 1 := by
  rw [epsZero_lt_iff hη₀ hη hR zero_le_one]
  have h12η : 0 < 1 - 2 * η := by linarith
  have hstrict' : 0 < R - 1 + 2 * η := by rcases hstrict with h | h <;> linarith
  have hprod : 0 < (1 - 2 * η) * (R - 1 + 2 * η) := mul_pos h12η hstrict'
  nlinarith

/-- For `0 < γ < epsZero η R`, `1 < boundC1 η R γ`. -/
theorem one_lt_boundC1 {η R γ : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R)
    (hγ_pos : 0 < γ) (hγ_lt : γ < epsZero η R) :
    1 < boundC1 η R γ := by
  have hD_pos : 0 < (1 - 2 * η) * (2 * R - 1 + 2 * η) := denom_D_pos hη₀ hη hR
  have hγ_quad : ((1 - 2 * η) * (2 * R - 1 + 2 * η)) * γ ^ 2 + 2 * η * R * γ < R :=
    (lt_epsZero_iff hη₀ hη hR hγ_pos.le).mp hγ_lt
  have hden_pos : 0 < ((1 - 2 * η) * (2 * R - 1 + 2 * η)) * γ ^ 2 :=
    mul_pos hD_pos (sq_pos_of_pos hγ_pos)
  have hgt : 1 < ((1 - 2 * η * γ) * R) / (((1 - 2 * η) * (2 * R - 1 + 2 * η)) * γ ^ 2) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  rw [boundC1_def]
  exact lt_of_eq_of_lt Real.sqrt_one.symm (Real.sqrt_lt_sqrt zero_le_one hgt)

/-- Under `0 < γ < epsZero η R` and `1 ≤ K < boundC1 η R γ`, we have
`1 - abnkWorstRate η R ^ 2 < momentumGain η R γ K`. -/
theorem one_sub_abnkWorstRate_sq_lt_momentumGain {η R γ K : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hγ_pos : 0 < γ) (hγ_lt : γ < epsZero η R) (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ) :
    1 - abnkWorstRate η R ^ 2 < momentumGain η R γ K := by
  have hD_pos : 0 < (1 - 2 * η) * (2 * R - 1 + 2 * η) := denom_D_pos hη₀ hη hR
  have he_lt : epsZero η R < 1 := epsZero_lt_one hη₀ hη hR hstrict
  have hγ_lt1 : γ < 1 := hγ_lt.trans he_lt
  have h12ηγ_pos : 0 < 1 - 2 * η * γ := by nlinarith
  have hK_pos : 0 < K := by linarith
  have hK_sq_lt :
      K ^ 2 < ((1 - 2 * η * γ) * R) / (((1 - 2 * η) * (2 * R - 1 + 2 * η)) * γ ^ 2) := by
    have hsqrt_sq : boundC1 η R γ ^ 2 =
        ((1 - 2 * η * γ) * R) / (((1 - 2 * η) * (2 * R - 1 + 2 * η)) * γ ^ 2) := by
      rw [boundC1_def]
      exact Real.sq_sqrt (div_nonneg (mul_nonneg h12ηγ_pos.le (by linarith))
        (mul_nonneg hD_pos.le (sq_nonneg _)))
    have hlt_sq : K ^ 2 < boundC1 η R γ ^ 2 := by nlinarith [hK_pos, hK_lt]
    rwa [hsqrt_sq] at hlt_sq
  have hden1_pos : 0 < ((1 - 2 * η) * (2 * R - 1 + 2 * η)) * γ ^ 2 :=
    mul_pos hD_pos (sq_pos_of_pos hγ_pos)
  rw [lt_div_iff₀ hden1_pos] at hK_sq_lt
  rw [one_sub_abnkWorstRate_sq hR, momentumGain_def,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    (1 - 2 * η) * (2 * R - 1 + 2 * η) * (R * K ^ 2 * γ ^ 2)
      = R * (((1 - 2 * η) * (2 * R - 1 + 2 * η) * γ ^ 2) * K ^ 2) := by ring
    _ < R * ((1 - 2 * η * γ) * R) := by nlinarith [show 0 < R by linarith]
    _ = (1 - 2 * η * γ) * R ^ 2 := by ring

/-- Under `epsZero η R / 2 < γ` and `1 ≤ K`, we have `momentumGain η R γ K < 8`. -/
theorem momentumGain_lt_eight {η R γ K : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R)
    (hγ_gt : epsZero η R / 2 < γ) (hK_ge : 1 ≤ K) :
    momentumGain η R γ K < 8 := by
  have he_gt : 1 / Real.sqrt 2 < epsZero η R := one_div_sqrt_two_lt_epsZero hη₀ hη hR
  have hγ_gt_rt : 1 / (2 * Real.sqrt 2) < γ := by
    have hhalf : 1 / (2 * Real.sqrt 2) = (1 / Real.sqrt 2) / 2 := by ring
    linarith
  have hγ_pos : 0 < γ := lt_trans (by positivity) hγ_gt_rt
  have hγ_sq : (1 / (2 * Real.sqrt 2)) ^ 2 < γ ^ 2 := by
    have h1 : 0 < 1 / (2 * Real.sqrt 2) := by positivity
    nlinarith
  have hinv8 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hinv8] at hγ_sq
  have hnum_le : 1 - 2 * η * γ ≤ 1 := by nlinarith
  have hRK_ge : 1 ≤ R * K ^ 2 := by nlinarith
  have hden : 1 / 8 < R * K ^ 2 * γ ^ 2 := by nlinarith
  rw [momentumGain_def, div_lt_iff₀ (by positivity)]
  linarith

/-- Positivity of `boundC2 η R γ K`. -/
theorem boundC2_pos {η R γ K : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R)
    (hstrict : 0 < η ∨ 1 < R) (hγ_pos : 0 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ) :
    0 < boundC2 η R γ K := by
  set d := abnkWorstRate η R
  set c := momentumGain η R γ K
  have hd_bounds := abnkWorstRate_bounds hη₀ hη hR hstrict
  have hc_gt : 1 - d ^ 2 < c :=
    one_sub_abnkWorstRate_sq_lt_momentumGain hη₀ hη hR hstrict hγ_pos hγ_lt hK_ge hK_lt
  have hc_pos : 0 < c := by nlinarith [hd_bounds.2]
  have hquad_pos : 0 < d ^ 4 + d ^ 2 * c - d ^ 2 := by
    have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_bounds.1
    nlinarith
  have h1 : 0 < (Real.sqrt ((1 + 3 * d ^ 2) ^ 2 +
      8 * (1 + d ^ 2) * (d ^ 4 + d ^ 2 * c - d ^ 2)) - (1 + 3 * d ^ 2)) / (4 * (1 + d ^ 2)) := by
    have hsqrt_gt : 1 + 3 * d ^ 2 <
        Real.sqrt ((1 + 3 * d ^ 2) ^ 2 + 8 * (1 + d ^ 2) * (d ^ 4 + d ^ 2 * c - d ^ 2)) := by
      have h1 : Real.sqrt ((1 + 3 * d ^ 2) ^ 2) <
          Real.sqrt ((1 + 3 * d ^ 2) ^ 2 + 8 * (1 + d ^ 2) * (d ^ 4 + d ^ 2 * c - d ^ 2)) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg d])
      rwa [Real.sqrt_sq (by positivity)] at h1
    exact div_pos (by linarith) (by positivity)
  have h2 : 0 < (Real.sqrt (1 + c) - 1) / 2 := by
    have hsqrt_gt : 1 < Real.sqrt (1 + c) :=
      lt_of_eq_of_lt Real.sqrt_one.symm (Real.sqrt_lt_sqrt zero_le_one (by linarith))
    linarith
  rw [boundC2_def]
  exact lt_min h1 h2

/-- Positivity of `boundC4Repaired η R γ K`. -/
theorem boundC4Repaired_pos {η R γ K : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R)
    (hstrict : 0 < η ∨ 1 < R) (hγ_pos : 0 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ) :
    0 < boundC4Repaired η R γ K := by
  have hc2 := boundC2_pos hη₀ hη hR hstrict hγ_pos hγ_lt hK_ge hK_lt
  have hd_bounds := abnkWorstRate_bounds hη₀ hη hR hstrict
  have hpos : 0 < 8 * abnkWorstRate η R ^ 2 * ((1 - 2 * η) / (R * K ^ 2)) := by
    have h12η : 0 < 1 - 2 * η := by linarith
    have hR0 : 0 < R := by linarith
    have hK0 : 0 < K := by linarith
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hd_bounds.1))
      (div_pos h12η (mul_pos hR0 (sq_pos_of_pos hK0)))
  have hsqrt_gt :
      1 < Real.sqrt (1 + 8 * abnkWorstRate η R ^ 2 * ((1 - 2 * η) / (R * K ^ 2))) :=
    lt_of_eq_of_lt Real.sqrt_one.symm (Real.sqrt_lt_sqrt zero_le_one (by linarith))
  rw [boundC4Repaired_def]
  exact lt_min hc2 (by linarith)

private lemma lt_quad_root_of_lt {a b p x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 < p)
    (hx_nn : 0 ≤ x) (hx : x < (-b + Real.sqrt (b ^ 2 + 4 * a * p)) / (2 * a)) :
    a * x ^ 2 + b * x < p := by
  have h2ax : 2 * a * x + b < Real.sqrt (b ^ 2 + 4 * a * p) := by
    rw [lt_div_iff₀ (by positivity)] at hx
    linarith
  have hsq : (2 * a * x + b) ^ 2 < Real.sqrt (b ^ 2 + 4 * a * p) ^ 2 := by
    have hnn : 0 ≤ 2 * a * x + b := by nlinarith
    nlinarith
  rw [Real.sq_sqrt (by nlinarith)] at hsq
  nlinarith

/-- Key coefficient properties for ideal ABNKAm under `β_max ∈ (0, boundC2 η R γ K)`:
`0 < b₂`, `b₁ + b₂ < 1`, `momentumRate b₁ b₂ < d^2 < 1`, and `q * (1 + ξ) < 4`. -/
theorem ideal_coeff_properties {η R γ K β_max : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η R γ K) :
    0 < 2 * β_max ^ 2 + β_max ∧
      (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K) + (2 * β_max ^ 2 + β_max) < 1 ∧
      momentumRate (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
        (2 * β_max ^ 2 + β_max) < abnkWorstRate η R ^ 2 ∧
      abnkWorstRate η R ^ 2 < 1 ∧
      momentumRate (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
        (2 * β_max ^ 2 + β_max) *
        (1 + momentumAux (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
          (2 * β_max ^ 2 + β_max)) < 4 := by
  set d := abnkWorstRate η R
  set c := momentumGain η R γ K
  set b₁ := 1 + 3 * β_max + 2 * β_max ^ 2 - c
  set b₂ := 2 * β_max ^ 2 + β_max
  set q := momentumRate b₁ b₂
  set ξ := momentumAux b₁ b₂
  have hd := abnkWorstRate_bounds hη₀ hη hR hstrict
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd.1
  have hd2_lt1 : d ^ 2 < 1 := by nlinarith
  have hγ_pos : 0 < γ := by linarith [epsZero_pos hη₀ hη hR]
  have hc_gt : 1 - d ^ 2 < c :=
    one_sub_abnkWorstRate_sq_lt_momentumGain hη₀ hη hR hstrict hγ_pos hγ_lt hK_ge hK_lt
  have hc_lt8 : c < 8 := momentumGain_lt_eight hη₀ hη hR hγ_gt hK_ge
  have hb₂_pos : 0 < b₂ := by dsimp [b₂]; nlinarith
  rw [boundC2_def] at hβ_lt
  have hβ_t1 : β_max <
      (-(1 + 3 * d ^ 2) + Real.sqrt ((1 + 3 * d ^ 2) ^ 2 +
        4 * (2 * (1 + d ^ 2)) * (d ^ 4 + d ^ 2 * c - d ^ 2))) /
      (2 * (2 * (1 + d ^ 2))) := by
    have h1 := lt_of_lt_of_le hβ_lt (min_le_left _ _)
    change β_max < (Real.sqrt ((1 + 3 * d ^ 2) ^ 2 +
      8 * (1 + d ^ 2) * (d ^ 4 + d ^ 2 * c - d ^ 2)) - (1 + 3 * d ^ 2)) /
      (4 * (1 + d ^ 2)) at h1
    have hring : 4 * (2 * (1 + d ^ 2)) * (d ^ 4 + d ^ 2 * c - d ^ 2) =
        8 * (1 + d ^ 2) * (d ^ 4 + d ^ 2 * c - d ^ 2) := by ring
    have hden : 4 * (1 + d ^ 2) = 2 * (2 * (1 + d ^ 2)) := by ring
    rw [← hring, hden, sub_eq_neg_add] at h1
    exact h1
  have hβ_t2 : β_max < (-4 + Real.sqrt (4 ^ 2 + 4 * 4 * c)) / (2 * 4) := by
    have h2 := lt_of_lt_of_le hβ_lt (min_le_right _ _)
    change β_max < (Real.sqrt (1 + c) - 1) / 2 at h2
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq : Real.sqrt (16 * (1 + c)) = 4 * Real.sqrt (1 + c) := by
      rw [Real.sqrt_mul (by norm_num), hsqrt16]
    have h16 : (4 : ℝ) ^ 2 + 4 * 4 * c = 16 * (1 + c) := by ring
    rw [h16, hsq]
    linarith
  have hq_quad : 2 * (1 + d ^ 2) * β_max ^ 2 + (1 + 3 * d ^ 2) * β_max <
      d ^ 4 + d ^ 2 * c - d ^ 2 :=
    lt_quad_root_of_lt (by positivity) (by positivity) (by nlinarith) hβ_pos.le hβ_t1
  have hsum_quad : 4 * β_max ^ 2 + 4 * β_max < c :=
    lt_quad_root_of_lt (by norm_num) (by norm_num) (by nlinarith) hβ_pos.le hβ_t2
  have hb_sum_lt1 : b₁ + b₂ < 1 := by
    dsimp [b₁, b₂]
    linarith
  have hq_lt_d2 : q < d ^ 2 := by
    refine momentumRate_lt_of_quadratic hb₂_pos.le hd2_pos ?_
    dsimp [b₁, b₂]
    nlinarith
  have hβ_lt1 : β_max < 1 := by
    have h1 : 4 * β_max ^ 2 + 4 * β_max < 8 := hsum_quad.trans hc_lt8
    nlinarith
  have hb₂_lt3 : b₂ < 3 := by
    dsimp [b₂]
    nlinarith
  have hq1ξ : q * (1 + ξ) < 4 := by
    rw [momentumRate_mul_one_add_momentumAux hb₂_pos.le]
    linarith
  exact ⟨hb₂_pos, hb_sum_lt1, hq_lt_d2, hd2_lt1, hq1ξ⟩

/-- Key coefficient properties for hybrid ABNKAm under
`β_max ∈ (0, boundC4Repaired η R γ K)`. -/
theorem hybrid_coeff_properties {η R γ K β_max : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η R γ K) :
    0 < 2 * β_max ^ 2 + β_max ∧
      0 < 1 - (1 - 2 * η) / (R * K ^ 2) ∧
      max (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
        (abnkWorstRate η R ^ 2 + (1 - (1 - 2 * η) / (R * K ^ 2)) - 1) +
        (2 * β_max ^ 2 + β_max) < 1 ∧
      momentumRate
        (max (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
          (abnkWorstRate η R ^ 2 + (1 - (1 - 2 * η) / (R * K ^ 2)) - 1))
        (2 * β_max ^ 2 + β_max) < abnkWorstRate η R ^ 2 ∧
      abnkWorstRate η R ^ 2 < 1 ∧
      momentumRate
        (max (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
          (abnkWorstRate η R ^ 2 + (1 - (1 - 2 * η) / (R * K ^ 2)) - 1))
        (2 * β_max ^ 2 + β_max) ≤
        1 - (1 - 2 * η) / (R * K ^ 2) +
          momentumAux
            (max (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
              (abnkWorstRate η R ^ 2 + (1 - (1 - 2 * η) / (R * K ^ 2)) - 1))
            (2 * β_max ^ 2 + β_max) ∧
      1 - (1 - 2 * η) / (R * K ^ 2) +
        momentumAux
          (max (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
            (abnkWorstRate η R ^ 2 + (1 - (1 - 2 * η) / (R * K ^ 2)) - 1))
          (2 * β_max ^ 2 + β_max) < 1 ∧
      momentumRate
        (max (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
          (abnkWorstRate η R ^ 2 + (1 - (1 - 2 * η) / (R * K ^ 2)) - 1))
        (2 * β_max ^ 2 + β_max) *
        (1 + momentumAux
          (max (1 + 3 * β_max + 2 * β_max ^ 2 - momentumGain η R γ K)
            (abnkWorstRate η R ^ 2 + (1 - (1 - 2 * η) / (R * K ^ 2)) - 1))
          (2 * β_max ^ 2 + β_max)) < 2 := by
  set d := abnkWorstRate η R
  set c := momentumGain η R γ K
  set b₁ := 1 + 3 * β_max + 2 * β_max ^ 2 - c
  set b₂ := 2 * β_max ^ 2 + β_max
  set b₃ := 1 - (1 - 2 * η) / (R * K ^ 2)
  set a₁ := max b₁ (d ^ 2 + b₃ - 1)
  set q := momentumRate a₁ b₂
  set ξ := momentumAux a₁ b₂
  rw [boundC4Repaired_def] at hβ_lt
  have hideal := ideal_coeff_properties hη₀ hη hR hstrict hγ_gt hγ_lt hK_ge hK_lt hβ_pos
    (lt_of_lt_of_le hβ_lt (min_le_left _ _))
  have hb₂_pos : 0 < b₂ := hideal.1
  have hd := abnkWorstRate_bounds hη₀ hη hR hstrict
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd.1
  have hd2_lt1 : d ^ 2 < 1 := hideal.2.2.2.1
  have h12η : 0 < 1 - 2 * η := by linarith
  have hR_pos : 0 < R := by linarith
  have hK_pos : 0 < K := by linarith
  have h1mb3_pos : 0 < 1 - b₃ := by
    dsimp [b₃]
    rw [sub_sub_cancel]
    exact div_pos h12η (mul_pos hR_pos (sq_pos_of_pos hK_pos))
  have hd_le_b3 : d ≤ b₃ := by
    dsimp [d, b₃]
    rw [abnkWorstRate_def]
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have hRK : R ≤ R * K ^ 2 := le_mul_of_one_le_right hR_pos.le hK2
    have hdiv : (1 - 2 * η) / (R * K ^ 2) ≤ (1 - 2 * η) / R :=
      div_le_div_of_nonneg_left h12η.le hR_pos hRK
    linarith
  have hb₃_pos : 0 < b₃ := hd.1.trans_le hd_le_b3
  have hβ_t3 : β_max < (-1 + Real.sqrt (1 ^ 2 + 4 * 2 * (d ^ 2 * (1 - b₃)))) / (2 * 2) := by
    have h3 := lt_of_lt_of_le hβ_lt (min_le_right _ _)
    have heq : 1 ^ 2 + 4 * 2 * (d ^ 2 * (1 - b₃)) =
        1 + 8 * abnkWorstRate η R ^ 2 * ((1 - 2 * η) / (R * K ^ 2)) := by
      dsimp [d, b₃]
      ring
    rw [heq]
    linarith
  have hb₂_lt : b₂ < d ^ 2 * (1 - b₃) := by
    have hquad := lt_quad_root_of_lt (by norm_num) (by norm_num)
      (mul_pos hd2_pos h1mb3_pos) hβ_pos.le hβ_t3
    dsimp [b₂]
    linarith
  have ha₁_sum : a₁ + b₂ < 1 := by
    dsimp [a₁]
    rcases le_total b₁ (d ^ 2 + b₃ - 1) with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      exact hideal.2.1
  have hq_lt_d2 : q < d ^ 2 := by
    refine momentumRate_lt_of_quadratic hb₂_pos.le hd2_pos ?_
    dsimp [a₁]
    rcases le_total b₁ (d ^ 2 + b₃ - 1) with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have h1 : 1 + 3 * β_max + 2 * β_max ^ 2 - c < d ^ 2 - b₂ / d ^ 2 := by
        have hq0 : momentumRate b₁ b₂ < d ^ 2 := hideal.2.2.1
        have hsq := momentumRate_sq (a₁ := b₁) hb₂_pos.le
        have hpos_q : 0 < momentumRate b₁ b₂ := momentumRate_pos hb₂_pos.le (Or.inr hb₂_pos)
        have hξ0 : 0 ≤ momentumRate b₁ b₂ - b₁ := by
          rw [← momentumAux_def]
          exact momentumAux_nonneg hb₂_pos.le
        have hlt_quad : b₁ * d ^ 2 + b₂ < d ^ 4 := by
          nlinarith [hq0, hsq, hξ0, hd2_pos]
        rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_left₀ hd2_pos]
        have hdiv : b₂ / d ^ 2 * d ^ 2 = b₂ := div_mul_cancel₀ b₂ hd2_pos.ne'
        linarith
      nlinarith [div_mul_cancel₀ b₂ hd2_pos.ne']
  have hb₃ξ_lt1 : b₃ + ξ < 1 := by
    have hξ_lt : ξ < 1 - b₃ := by
      refine momentumAux_lt_of_quadratic hb₂_pos.le h1mb3_pos ?_ ?_
      · have hle : d ^ 2 ≤ (1 - b₃) + a₁ := by linarith [le_max_right b₁ (d ^ 2 + b₃ - 1)]
        exact hd2_pos.trans_le hle
      · have hle : d ^ 2 ≤ (1 - b₃) + a₁ := by linarith [le_max_right b₁ (d ^ 2 + b₃ - 1)]
        have hmul := mul_le_mul_of_nonneg_left hle h1mb3_pos.le
        linarith
    linarith
  have hq_le_b3ξ : q ≤ b₃ + ξ := by
    have hξ_nn : 0 ≤ ξ := momentumAux_nonneg hb₂_pos.le
    have hd2_lt_d : d ^ 2 < d := by nlinarith
    linarith
  have hq1ξ : q * (1 + ξ) < 2 := by
    rw [momentumRate_mul_one_add_momentumAux hb₂_pos.le]
    nlinarith
  exact ⟨hb₂_pos, hb₃_pos, ha₁_sum, hq_lt_d2, hd2_lt1, hq_le_b3ξ, hb₃ξ_lt1, hq1ξ⟩

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
