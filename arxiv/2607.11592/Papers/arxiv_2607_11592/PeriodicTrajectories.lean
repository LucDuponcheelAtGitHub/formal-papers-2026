module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2607_11592.OneParameterSubgroups

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Set.Finite.Basic

/-!
# The Lorentzian Problem on $SU(2)$: Integer, Rational, and Non-Subgroup Periodic Trajectories

Two-frequency Fourier decomposition of normal Lorentzian extremals on $\mathrm{SU}(2)$
(`TauCeti.SU2`), complete classification of integer and rational frequency relations, and
infinitude of periodic normal extremals that are not one-parameter subgroups:
1. Positive normal frequencies `normalFreqU` ($u(\theta_0) = \cosh\theta_0 + m/2$) and
   `normalFreqV` ($v(\theta_0) = \cosh\theta_0 - m/2$), product-to-sum identities, and exact
   two-frequency expansion `normalExtremalRealCoords_eq_twoFreqTrig`.
2. Auxiliary function `intRelAuxQ`, absence of reverse integer relations $v = k u$, disproof of the
   printed constants $5/14$ and $3/4$, and exact classification
   `normalFreqU_eq_int_mul_normalFreqV_iff` ($k \in \{3, 4, 5\}$ with $\theta_0 = 0$,
   $\pm\mathrm{arcosh}(5/\sqrt{14})$, $\pm\mathrm{arcosh}(3/\sqrt{2})$).
3. Two-variable auxiliary function `ratRelAuxQ`, exact Diophantine characterization
   `exists_theta_ratRel_normalFreq_iff`, and infinitude `infinite_theta_rational_normalFreq` of
   parameters $\theta_0$ admitting rational frequency relations.
4. Necessary and sufficient periodicity criterion `exists_pos_period_normalExtremalSU2_iff` and
   infinitude `infinite_theta_periodic_not_oneParameterSubgroup` of parameters $\theta_0$ for which
   every normal extremal is periodic without being a one-parameter subgroup.

## Main declarations

* `normalFreqU`, `normalFreqV`, `normalFourierCoeffs`,
  `normalExtremalRealCoords_eq_twoFreqTrig`, `normalExtremalSU2_one_zero_zero_re`.
* `intRelAuxQ`, `intRelAuxQ_radicand_pos_iff`, `one_le_intRelAuxQ_iff`,
  `not_normalFreqV_eq_int_mul_normalFreqU`, `normalFreqU_eq_int_mul_normalFreqV_iff`,
  `disproof_lemma4_printed_constants`.
* `ratRelAuxQ`, `ratRelAuxQ_radicand_pos_iff_of_pos`, `one_le_ratRelAuxQ_iff_of_pos`,
  `ratRelAuxQ_radicand_pos_iff_of_neg`, `one_le_ratRelAuxQ_iff_of_neg`,
  `exists_theta_ratRel_normalFreq_iff`, `infinite_theta_rational_normalFreq`.
* `exists_pos_period_normalExtremalSU2_iff`, `infinite_theta_periodic_not_oneParameterSubgroup`.

## Source correspondence

* `main.tex`, Section 4.5:
  - Fourier expansion (`main.tex:1462--1511`): `normalFreqU`, `normalFreqV`,
    `extremalAlpha1_normal_eq`, `extremalAlpha2_normal_eq`, `extremalAlpha3_normal_eq`,
    `extremalAlpha4_normal_eq`, `normalFourierCoeffs`, `normalExtremalRealCoords_eq_twoFreqTrig`.
  - Lemma 4 (`main.tex:2001--2110`): `intRelAuxQ`,
    `intRelAuxQ_radicand_pos_iff`, `one_le_intRelAuxQ_iff`,
    `not_normalFreqV_eq_int_mul_normalFreqU`, `normalFreqU_eq_int_mul_normalFreqV_iff`,
    `disproof_lemma4_printed_constants`.
  - Lemma 5 (`main.tex:2112--2273`): `ratRelAuxQ`,
    `ratRelAuxQ_radicand_pos_iff_of_pos`, `one_le_ratRelAuxQ_iff_of_pos`,
    `ratRelAuxQ_radicand_pos_iff_of_neg`, `one_le_ratRelAuxQ_iff_of_neg`,
    `exists_theta_ratRel_normalFreq_iff`, `infinite_theta_rational_normalFreq`.
  - Proposition 5 (`main.tex:1439--1560`): `exists_pos_period_normalExtremalSU2_iff`,
    `infinite_theta_periodic_not_oneParameterSubgroup`.

## Formalization notes

* In the statement of Lemma 4 (`main.tex:2005`, `arXiv:2607.11592v1`), the arguments of
  $\mathrm{arcosh}$ for $k = 4$ and $k = 5$ are printed without denominator square roots as
  $5/14$ and $3/4$ (both strictly less than $1$, outside the real range $[1, \infty)$ of $\cosh$),
  whereas the proof at `main.tex:2087` derives $\pm\mathrm{arcosh}(5/\sqrt{14})$ and
  $\pm\mathrm{arcosh}(3/\sqrt{2})$. Formalized via `disproof_lemma4_printed_constants` and
  `normalFreqU_eq_int_mul_normalFreqV_iff`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_2607_11592

open PaperLib TauCeti
open scoped Papers.arxiv_2607_11592

/-! ### 1. Normal Frequencies and Two-Frequency Fourier Decomposition -/

/-- Upper normal frequency $u(\theta_0) = \cosh\theta_0 + \frac{\sqrt{\cosh(2\theta_0)}}{2}$. -/
def normalFreqU (θ₀ : ℝ) : ℝ := Real.cosh θ₀ + normalParamM θ₀ / 2

/-- Definitional unfolding of `normalFreqU`. -/
theorem normalFreqU_def (θ₀ : ℝ) :
    normalFreqU θ₀ = Real.cosh θ₀ + normalParamM θ₀ / 2 := by rw [normalFreqU]

/-- Lower normal frequency $v(\theta_0) = \cosh\theta_0 - \frac{\sqrt{\cosh(2\theta_0)}}{2}$. -/
def normalFreqV (θ₀ : ℝ) : ℝ := Real.cosh θ₀ - normalParamM θ₀ / 2

/-- Definitional unfolding of `normalFreqV`. -/
theorem normalFreqV_def (θ₀ : ℝ) :
    normalFreqV θ₀ = Real.cosh θ₀ - normalParamM θ₀ / 2 := by rw [normalFreqV]

/-- Value of `normalFreqU` at $\theta_0 = 0$. -/
@[simp] theorem normalFreqU_zero : normalFreqU 0 = 3 / 2 := by
  rw [normalFreqU_def, Real.cosh_zero, normalParamM_zero]; norm_num

/-- Value of `normalFreqV` at $\theta_0 = 0$. -/
@[simp] theorem normalFreqV_zero : normalFreqV 0 = 1 / 2 := by
  rw [normalFreqV_def, Real.cosh_zero, normalParamM_zero]; norm_num

/-- Evenness of `normalParamM`. -/
@[simp] theorem normalParamM_neg (θ₀ : ℝ) : normalParamM (-θ₀) = normalParamM θ₀ := by
  rw [normalParamM_def, normalParamM_def, mul_neg, Real.cosh_neg]

/-- Evenness of `normalFreqU`. -/
@[simp] theorem normalFreqU_neg (θ₀ : ℝ) : normalFreqU (-θ₀) = normalFreqU θ₀ := by
  rw [normalFreqU_def, normalFreqU_def, Real.cosh_neg, normalParamM_neg]

/-- Evenness of `normalFreqV`. -/
@[simp] theorem normalFreqV_neg (θ₀ : ℝ) : normalFreqV (-θ₀) = normalFreqV θ₀ := by
  rw [normalFreqV_def, normalFreqV_def, Real.cosh_neg, normalParamM_neg]

private theorem normalParamM_sq_eq (θ₀ : ℝ) :
    normalParamM θ₀ ^ 2 = 2 * Real.cosh θ₀ ^ 2 - 1 := by
  linarith [normalParamM_sq θ₀, Real.cosh_two_mul θ₀, Real.cosh_sq_sub_sinh_sq θ₀]

/-- Product identity $u(\theta_0) v(\theta_0) = \frac{2\cosh^2\theta_0 + 1}{4}$. -/
theorem normalFreqU_mul_normalFreqV (θ₀ : ℝ) :
    normalFreqU θ₀ * normalFreqV θ₀ = (2 * Real.cosh θ₀ ^ 2 + 1) / 4 := by
  rw [normalFreqU_def, normalFreqV_def]
  linear_combination -(normalParamM_sq_eq θ₀) / 4

/-- Strict positivity of `normalFreqU θ₀`. -/
theorem normalFreqU_pos (θ₀ : ℝ) : 0 < normalFreqU θ₀ := by
  rw [normalFreqU_def]
  exact add_pos (Real.cosh_pos θ₀) (half_pos (normalParamM_pos θ₀))

/-- Strict positivity of `normalFreqV θ₀`. -/
theorem normalFreqV_pos (θ₀ : ℝ) : 0 < normalFreqV θ₀ := by
  have hu := normalFreqU_pos θ₀
  have hprod : 0 < normalFreqU θ₀ * normalFreqV θ₀ := by
    rw [normalFreqU_mul_normalFreqV]; positivity
  exact pos_of_mul_pos_right hprod hu.le

/-- Nonvanishing of `normalFreqU θ₀`. -/
theorem normalFreqU_ne_zero (θ₀ : ℝ) : normalFreqU θ₀ ≠ 0 := (normalFreqU_pos θ₀).ne'

/-- Nonvanishing of `normalFreqV θ₀`. -/
theorem normalFreqV_ne_zero (θ₀ : ℝ) : normalFreqV θ₀ ≠ 0 := (normalFreqV_pos θ₀).ne'

/-- Strict ordering `normalFreqV θ₀ < normalFreqU θ₀`. -/
theorem normalFreqV_lt_normalFreqU (θ₀ : ℝ) : normalFreqV θ₀ < normalFreqU θ₀ := by
  rw [normalFreqU_def, normalFreqV_def]
  linarith [normalParamM_pos θ₀]

/-- Distinctness of the two normal frequencies. -/
theorem normalFreqU_ne_normalFreqV (θ₀ : ℝ) : normalFreqU θ₀ ≠ normalFreqV θ₀ :=
  (normalFreqV_lt_normalFreqU θ₀).ne'

/-- Product-to-sum expansion of `extremalAlpha1` for normal extremals. -/
theorem extremalAlpha1_normal_eq (θ₀ t : ℝ) :
    extremalAlpha1 (-Real.cosh θ₀) (normalParamM θ₀) t =
      (Real.cos (normalFreqU θ₀ * t) + Real.cos (normalFreqV θ₀ * t)) / 2 := by
  rw [extremalAlpha1_def, normalFreqU_def, normalFreqV_def,
    show (-Real.cosh θ₀) * t = -(Real.cosh θ₀ * t) by ring, Real.cos_neg,
    show (Real.cosh θ₀ + normalParamM θ₀ / 2) * t =
      Real.cosh θ₀ * t + t / 2 * normalParamM θ₀ by ring,
    show (Real.cosh θ₀ - normalParamM θ₀ / 2) * t =
      Real.cosh θ₀ * t - t / 2 * normalParamM θ₀ by ring,
    Real.cos_add, Real.cos_sub]
  ring

/-- Product-to-sum expansion of `extremalAlpha2` for normal extremals. -/
theorem extremalAlpha2_normal_eq (θ₀ t : ℝ) :
    extremalAlpha2 (-Real.cosh θ₀) (normalParamM θ₀) t =
      (Real.cos (normalFreqU θ₀ * t) - Real.cos (normalFreqV θ₀ * t)) / 2 := by
  rw [extremalAlpha2_def, normalFreqU_def, normalFreqV_def,
    show (-Real.cosh θ₀) * t = -(Real.cosh θ₀ * t) by ring, Real.sin_neg,
    show (Real.cosh θ₀ + normalParamM θ₀ / 2) * t =
      Real.cosh θ₀ * t + t / 2 * normalParamM θ₀ by ring,
    show (Real.cosh θ₀ - normalParamM θ₀ / 2) * t =
      Real.cosh θ₀ * t - t / 2 * normalParamM θ₀ by ring,
    Real.cos_add, Real.cos_sub]
  ring

/-- Product-to-sum expansion of `extremalAlpha3` for normal extremals. -/
theorem extremalAlpha3_normal_eq (θ₀ t : ℝ) :
    extremalAlpha3 (-Real.cosh θ₀) (normalParamM θ₀) t =
      (Real.sin (normalFreqU θ₀ * t) - Real.sin (normalFreqV θ₀ * t)) / 2 := by
  rw [extremalAlpha3_def, normalFreqU_def, normalFreqV_def,
    show (-Real.cosh θ₀) * t = -(Real.cosh θ₀ * t) by ring, Real.cos_neg,
    show (Real.cosh θ₀ + normalParamM θ₀ / 2) * t =
      Real.cosh θ₀ * t + t / 2 * normalParamM θ₀ by ring,
    show (Real.cosh θ₀ - normalParamM θ₀ / 2) * t =
      Real.cosh θ₀ * t - t / 2 * normalParamM θ₀ by ring,
    Real.sin_add, Real.sin_sub]
  ring

/-- Product-to-sum expansion of `extremalAlpha4` for normal extremals. -/
theorem extremalAlpha4_normal_eq (θ₀ t : ℝ) :
    extremalAlpha4 (-Real.cosh θ₀) (normalParamM θ₀) t =
      -(Real.sin (normalFreqU θ₀ * t) + Real.sin (normalFreqV θ₀ * t)) / 2 := by
  rw [extremalAlpha4_def, normalFreqU_def, normalFreqV_def,
    show (-Real.cosh θ₀) * t = -(Real.cosh θ₀ * t) by ring, Real.sin_neg,
    show (Real.cosh θ₀ + normalParamM θ₀ / 2) * t =
      Real.cosh θ₀ * t + t / 2 * normalParamM θ₀ by ring,
    show (Real.cosh θ₀ - normalParamM θ₀ / 2) * t =
      Real.cosh θ₀ * t - t / 2 * normalParamM θ₀ by ring,
    Real.sin_add, Real.sin_sub]
  ring

/-- Four-tuple $(c_{i, 1}, c_{i, 2}, c_{i, 3}, c_{i, 4}) \in \mathbb{R} \times \mathbb{R} \times
\mathbb{R} \times \mathbb{R}$ of Fourier coefficients attached to the $i$-th real coordinate of
`normalExtremalRealCoords` at frequencies `(normalFreqU θ₀, normalFreqV θ₀)`. -/
def normalFourierCoeffs (θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ : ℝ) (i : Fin 4) : ℝ × ℝ × ℝ × ℝ :=
  let h₁ := -Real.cosh θ₀
  let a := Real.sin φ₀ * Real.sinh θ₀
  let c := Real.cos φ₀ * Real.sinh θ₀
  let m := normalParamM θ₀
  let row : ℝ × ℝ × ℝ × ℝ := match i with
    | ⟨0, _⟩ => (x₁₀, x₁₀ * (h₁ / m) + y₁₀ * (c / m) - x₂₀ * (a / m),
        y₁₀ * (a / m) + x₂₀ * (c / m) + y₂₀ * (h₁ / m), -y₂₀)
    | ⟨1, _⟩ => (y₁₀, -x₁₀ * (c / m) + y₁₀ * (h₁ / m) - y₂₀ * (a / m),
        -x₁₀ * (a / m) - x₂₀ * (h₁ / m) + y₂₀ * (c / m), x₂₀)
    | ⟨2, _⟩ => (x₂₀, x₁₀ * (a / m) + x₂₀ * (h₁ / m) - y₂₀ * (c / m),
        -x₁₀ * (c / m) + y₁₀ * (h₁ / m) - y₂₀ * (a / m), -y₁₀)
    | ⟨3, _⟩ => (y₂₀, y₁₀ * (a / m) + x₂₀ * (c / m) + y₂₀ * (h₁ / m),
        -x₁₀ * (h₁ / m) - y₁₀ * (c / m) + x₂₀ * (a / m), x₁₀)
  ((row.1 + row.2.1) / 2, (row.1 - row.2.1) / 2,
    (row.2.2.1 - row.2.2.2) / 2, (-row.2.2.1 - row.2.2.2) / 2)

/-- Definitional unfolding of `normalFourierCoeffs`. -/
theorem normalFourierCoeffs_def (θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ : ℝ) (i : Fin 4) :
    normalFourierCoeffs θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ i =
      let h₁ := -Real.cosh θ₀
      let a := Real.sin φ₀ * Real.sinh θ₀
      let c := Real.cos φ₀ * Real.sinh θ₀
      let m := normalParamM θ₀
      let row : ℝ × ℝ × ℝ × ℝ := match i with
        | ⟨0, _⟩ => (x₁₀, x₁₀ * (h₁ / m) + y₁₀ * (c / m) - x₂₀ * (a / m),
            y₁₀ * (a / m) + x₂₀ * (c / m) + y₂₀ * (h₁ / m), -y₂₀)
        | ⟨1, _⟩ => (y₁₀, -x₁₀ * (c / m) + y₁₀ * (h₁ / m) - y₂₀ * (a / m),
            -x₁₀ * (a / m) - x₂₀ * (h₁ / m) + y₂₀ * (c / m), x₂₀)
        | ⟨2, _⟩ => (x₂₀, x₁₀ * (a / m) + x₂₀ * (h₁ / m) - y₂₀ * (c / m),
            -x₁₀ * (c / m) + y₁₀ * (h₁ / m) - y₂₀ * (a / m), -y₁₀)
        | ⟨3, _⟩ => (y₂₀, y₁₀ * (a / m) + x₂₀ * (c / m) + y₂₀ * (h₁ / m),
            -x₁₀ * (h₁ / m) - y₁₀ * (c / m) + x₂₀ * (a / m), x₁₀)
      ((row.1 + row.2.1) / 2, (row.1 - row.2.1) / 2,
        (row.2.2.1 - row.2.2.2) / 2, (-row.2.2.1 - row.2.2.2) / 2) := by
  rw [normalFourierCoeffs.eq_def]; rfl

/-- Exact two-frequency decomposition of all four real coordinates of a normal extremal in terms of
`twoFreqTrig` at `(normalFreqU θ₀, normalFreqV θ₀)`. -/
theorem normalExtremalRealCoords_eq_twoFreqTrig (θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t : ℝ) (i : Fin 4) :
    normalExtremalRealCoords θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t i =
      let c := normalFourierCoeffs θ₀ φ₀ x₁₀ y₁₀ x₂₀ y₂₀ i
      twoFreqTrig c.1 c.2.1 c.2.2.1 c.2.2.2 (normalFreqU θ₀) (normalFreqV θ₀) t := by
  dsimp only
  rw [normalExtremalRealCoords_def, extremalRealCoordsOfParams_def,
    extremalAlpha1_normal_eq, extremalAlpha2_normal_eq,
    extremalAlpha3_normal_eq, extremalAlpha4_normal_eq,
    normalFourierCoeffs_def, twoFreqTrig_def]
  fin_cases i
  · change x₁₀ * _ + y₁₀ * _ + x₂₀ * _ + y₂₀ * _ = _
    dsimp only; ring
  · change -x₁₀ * _ + y₁₀ * _ + x₂₀ * _ + y₂₀ * _ = _
    dsimp only; ring
  · change x₁₀ * _ + y₁₀ * _ + x₂₀ * _ + y₂₀ * _ = _
    dsimp only; ring
  · change x₁₀ * _ + y₁₀ * _ + x₂₀ * _ + y₂₀ * _ = _
    dsimp only; ring

/-- Explicit two-cosine formula for the `(0, 0)` real part of `normalExtremalSU2 θ₀ φ₀ 1 t`. -/
theorem normalExtremalSU2_one_zero_zero_re (θ₀ φ₀ t : ℝ) :
    ((normalExtremalSU2 θ₀ φ₀ 1 t).1 0 0).re =
      twoFreqTrig ((1 - Real.cosh θ₀ / normalParamM θ₀) / 2)
        ((1 + Real.cosh θ₀ / normalParamM θ₀) / 2) 0 0
        (normalFreqU θ₀) (normalFreqV θ₀) t := by
  have hrc := congrFun (normalExtremalSU2_realCoords θ₀ φ₀ 1 t) 0
  have h00_re : ((1 : SU2).1 0 0).re = 1 := rfl
  have h00_im : ((1 : SU2).1 0 0).im = 0 := rfl
  have h01_re : ((1 : SU2).1 0 1).re = 0 := rfl
  have h01_im : ((1 : SU2).1 0 1).im = 0 := rfl
  rw [h00_re, h00_im, h01_re, h01_im] at hrc
  change ((normalExtremalSU2 θ₀ φ₀ 1 t).1 0 0).re =
    normalExtremalRealCoords θ₀ φ₀ 1 0 0 0 t 0 at hrc
  rw [hrc, normalExtremalRealCoords_eq_twoFreqTrig]
  dsimp only
  rw [normalFourierCoeffs_def, twoFreqTrig_def, twoFreqTrig_def]
  dsimp only
  ring

/-! ### 2. Classification of Integer Frequency Relations -/

/-- No normal frequency parameter $\theta_0 \in \mathbb{R}$ satisfies the reverse integer relation
$v(\theta_0) = k u(\theta_0)$ for any $k \in \mathbb{Z}$. -/
theorem not_normalFreqV_eq_int_mul_normalFreqU (θ₀ : ℝ) (k : ℤ) :
    normalFreqV θ₀ ≠ (k : ℝ) * normalFreqU θ₀ := by
  intro h
  have hu := normalFreqU_pos θ₀
  have hv := normalFreqV_pos θ₀
  have hlt := normalFreqV_lt_normalFreqU θ₀
  rcases le_or_gt k 0 with hk | hk
  · have hle : (k : ℝ) * normalFreqU θ₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk) hu.le
    linarith
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk
    have hge : normalFreqU θ₀ ≤ (k : ℝ) * normalFreqU θ₀ := le_mul_of_one_le_left hu.le hkR
    linarith

/-- Auxiliary single-variable function $q(x) = \frac{x + 1}{\sqrt{-2x^2 + 12x - 2}}$ governing
integer and rational relations $u(\theta_0) = x v(\theta_0)$. -/
def intRelAuxQ (x : ℝ) : ℝ := (x + 1) / √(-2 * x ^ 2 + 12 * x - 2)

/-- Definitional unfolding of `intRelAuxQ`. -/
theorem intRelAuxQ_def (x : ℝ) :
    intRelAuxQ x = (x + 1) / √(-2 * x ^ 2 + 12 * x - 2) := by rw [intRelAuxQ]

private theorem sq_sqrt_two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt_two_bounds : (1 : ℝ) < √2 ∧ √2 < 3 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Domain characterization $-2x^2 + 12x - 2 > 0 \iff 3 - 2\sqrt{2} < x < 3 + 2\sqrt{2}$. -/
theorem intRelAuxQ_radicand_pos_iff (x : ℝ) :
    0 < -2 * x ^ 2 + 12 * x - 2 ↔ 3 - 2 * √2 < x ∧ x < 3 + 2 * √2 := by
  have hfac : -2 * x ^ 2 + 12 * x - 2 =
      2 * ((3 + 2 * √2 - x) * (x - (3 - 2 * √2))) := by
    linear_combination -8 * sq_sqrt_two
  obtain ⟨h2_gt, _⟩ := sqrt_two_bounds
  rw [hfac]
  constructor
  · intro hpos
    by_contra hnot
    rcases le_or_gt (3 + 2 * √2) x with hge | hlt
    · have h1 : 3 + 2 * √2 - x ≤ 0 := by linarith
      have h2 : 0 ≤ x - (3 - 2 * √2) := by linarith
      have hprod : (3 + 2 * √2 - x) * (x - (3 - 2 * √2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 h2
      linarith
    · have hle : x ≤ 3 - 2 * √2 := le_of_not_gt fun hgt ↦ hnot ⟨hgt, hlt⟩
      have h1 : 0 ≤ 3 + 2 * √2 - x := by linarith
      have h2 : x - (3 - 2 * √2) ≤ 0 := by linarith
      have hprod : (3 + 2 * √2 - x) * (x - (3 - 2 * √2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1 h2
      linarith
  · rintro ⟨h1, h2⟩
    have hp1 : 0 < 3 + 2 * √2 - x := by linarith
    have hp2 : 0 < x - (3 - 2 * √2) := by linarith
    positivity

/-- Exact characterization of $1 \le q(x)$ on $\mathbb{R}$:
$1 \le \mathrm{intRelAuxQ}(x) \iff x \in (3 - 2\sqrt{2}, 1/3] \cup [3, 3 + 2\sqrt{2})$. -/
theorem one_le_intRelAuxQ_iff (x : ℝ) :
    1 ≤ intRelAuxQ x ↔ (3 - 2 * √2 < x ∧ x ≤ 1 / 3) ∨ (3 ≤ x ∧ x < 3 + 2 * √2) := by
  rw [intRelAuxQ_def]
  obtain ⟨h2_gt, h2_lt⟩ := sqrt_two_bounds
  by_cases hD : 0 < -2 * x ^ 2 + 12 * x - 2
  · obtain ⟨hx_lo, hx_hi⟩ := (intRelAuxQ_radicand_pos_iff x).mp hD
    have hsqrt_pos : 0 < √(-2 * x ^ 2 + 12 * x - 2) := Real.sqrt_pos.mpr hD
    have hx1_pos : 0 < x + 1 := by linarith
    rw [one_le_div hsqrt_pos, Real.sqrt_le_iff]
    constructor
    · rintro ⟨_, hsq⟩
      have hprod : 0 ≤ (3 * x - 1) * (x - 3) := by linarith
      rcases le_or_gt x (1 / 3) with hle | hgt
      · exact Or.inl ⟨hx_lo, hle⟩
      · have h3x : 0 < 3 * x - 1 := by linarith
        have hx3 : 0 ≤ x - 3 := nonneg_of_mul_nonneg_right hprod h3x
        exact Or.inr ⟨by linarith, hx_hi⟩
    · intro hor
      refine ⟨hx1_pos.le, ?_⟩
      have hprod : 0 ≤ (3 * x - 1) * (x - 3) := by
        rcases hor with ⟨_, hle⟩ | ⟨hge, _⟩
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · exact mul_nonneg (by linarith) (by linarith)
      linarith
  · have hsqrt0 : √(-2 * x ^ 2 + 12 * x - 2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (not_lt.mp hD)
    rw [hsqrt0, div_zero]
    refine ⟨fun h10 ↦ by norm_num at h10, fun hor ↦ ?_⟩
    have hbounds : 3 - 2 * √2 < x ∧ x < 3 + 2 * √2 := by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    exact (hD ((intRelAuxQ_radicand_pos_iff x).mpr hbounds)).elim

/-- Real-ratio characterization: $u(\theta_0) = x v(\theta_0)$ holds if and only if $1 < x$,
$-2x^2 + 12x - 2 > 0$, and $\cosh\theta_0 = \mathrm{intRelAuxQ}(x)$. -/
theorem normalFreqU_eq_mul_normalFreqV_iff {θ₀ x : ℝ} :
    normalFreqU θ₀ = x * normalFreqV θ₀ ↔
      1 < x ∧ 0 < -2 * x ^ 2 + 12 * x - 2 ∧ Real.cosh θ₀ = intRelAuxQ x := by
  have hm := normalParamM_sq_eq θ₀
  constructor
  · intro h
    have hv := normalFreqV_pos θ₀
    have hlt := normalFreqV_lt_normalFreqU θ₀
    have hx1 : 1 < x := by
      have hmul : 1 * normalFreqV θ₀ < x * normalFreqV θ₀ := by linarith
      exact lt_of_mul_lt_mul_right hmul hv.le
    rw [normalFreqU_def, normalFreqV_def] at h
    have hlin : (x + 1) * normalParamM θ₀ = 2 * (x - 1) * Real.cosh θ₀ := by linarith
    have hsq0 := congrArg (· ^ 2) hlin
    have hquad : (-2 * x ^ 2 + 12 * x - 2) * Real.cosh θ₀ ^ 2 = (x + 1) ^ 2 := by
      linear_combination hsq0 - (x + 1) ^ 2 * hm
    have hx1_pos : 0 < x + 1 := by linarith
    have hD : 0 < -2 * x ^ 2 + 12 * x - 2 :=
      pos_of_mul_pos_left (by rw [hquad]; positivity) (sq_nonneg _)
    have hc_sq : Real.cosh θ₀ ^ 2 = intRelAuxQ x ^ 2 := by
      rw [intRelAuxQ_def, div_pow, Real.sq_sqrt hD.le, eq_div_iff hD.ne']
      linarith
    have hq_nonneg : 0 ≤ intRelAuxQ x := by
      rw [intRelAuxQ_def]; positivity
    exact ⟨hx1, hD, (sq_eq_sq₀ (Real.cosh_pos θ₀).le hq_nonneg).mp hc_sq⟩
  · rintro ⟨hx1, hD, hcosh⟩
    have hquad : (-2 * x ^ 2 + 12 * x - 2) * Real.cosh θ₀ ^ 2 = (x + 1) ^ 2 := by
      have hsq := congrArg (· ^ 2) hcosh
      rw [intRelAuxQ_def, div_pow, Real.sq_sqrt hD.le, eq_div_iff hD.ne'] at hsq
      linarith
    have hsq : ((x + 1) * normalParamM θ₀) ^ 2 = (2 * (x - 1) * Real.cosh θ₀) ^ 2 := by
      linear_combination (x + 1) ^ 2 * hm + hquad
    have hnonneg1 : 0 ≤ (x + 1) * normalParamM θ₀ :=
      mul_nonneg (by linarith) (normalParamM_pos θ₀).le
    have hnonneg2 : 0 ≤ 2 * (x - 1) * Real.cosh θ₀ :=
      mul_nonneg (by linarith) (Real.cosh_pos θ₀).le
    have hlin : (x + 1) * normalParamM θ₀ = 2 * (x - 1) * Real.cosh θ₀ :=
      (sq_eq_sq₀ hnonneg1 hnonneg2).mp hsq
    rw [normalFreqU_def, normalFreqV_def]
    linarith

private theorem cosh_eq_iff_eq_arcosh_or_neg {θ c : ℝ} (hc : 1 ≤ c) :
    Real.cosh θ = c ↔ θ = Real.arcosh c ∨ θ = -Real.arcosh c := by
  constructor
  · intro h
    have h' : Real.cosh θ = Real.cosh (Real.arcosh c) := h.trans (Real.cosh_arcosh hc).symm
    have hs : Real.sinh θ ^ 2 = Real.sinh (Real.arcosh c) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ, Real.cosh_sq_sub_sinh_sq (Real.arcosh c),
        congrArg (· ^ 2) h']
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h1 | h1
    · exact Or.inl (Real.sinh_strictMono.injective h1)
    · exact Or.inr (Real.sinh_strictMono.injective (h1.trans (Real.sinh_neg _).symm))
  · rintro (rfl | rfl)
    · exact Real.cosh_arcosh hc
    · rw [Real.cosh_neg, Real.cosh_arcosh hc]

private theorem one_le_five_div_sqrt_fourteen : (1 : ℝ) ≤ 5 / √14 := by
  have hpos : (0 : ℝ) < √14 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_le_div hpos, Real.sqrt_le_iff]
  norm_num

private theorem one_le_three_div_sqrt_two : (1 : ℝ) ≤ 3 / √2 := by
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_le_div hpos, Real.sqrt_le_iff]
  norm_num

/-- Complete classification of integer relations $u(\theta_0) = k v(\theta_0)$ between the normal
frequencies: solutions exist if and only if $k \in \{3, 4, 5\}$ with $\theta_0 = 0$,
$\theta_0 = \pm\mathrm{arcosh}(5 / \sqrt{14})$, or $\theta_0 = \pm\mathrm{arcosh}(3 / \sqrt{2})$. -/
theorem normalFreqU_eq_int_mul_normalFreqV_iff (θ₀ : ℝ) (k : ℤ) :
    normalFreqU θ₀ = (k : ℝ) * normalFreqV θ₀ ↔
      (θ₀ = 0 ∧ k = 3) ∨
      ((θ₀ = Real.arcosh (5 / √14) ∨ θ₀ = -Real.arcosh (5 / √14)) ∧ k = 4) ∨
      ((θ₀ = Real.arcosh (3 / √2) ∨ θ₀ = -Real.arcosh (3 / √2)) ∧ k = 5) := by
  rw [normalFreqU_eq_mul_normalFreqV_iff]
  have hq3 : intRelAuxQ 3 = 1 := by
    rw [intRelAuxQ_def, show (-2 * (3 : ℝ) ^ 2 + 12 * 3 - 2 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hq4 : intRelAuxQ 4 = 5 / √14 := by
    rw [intRelAuxQ_def]
    norm_num
  have hq5 : intRelAuxQ 5 = 3 / √2 := by
    have h8 : √(8 : ℝ) = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h2ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [intRelAuxQ_def, show (-2 * (5 : ℝ) ^ 2 + 12 * 5 - 2 : ℝ) = 8 by norm_num, h8]
    field_simp [h2ne]
    ring
  constructor
  · rintro ⟨hk1, hD, hcosh⟩
    have hge1 : 1 ≤ intRelAuxQ (k : ℝ) := by
      rw [← hcosh]; exact Real.one_le_cosh θ₀
    have hk_range : 3 ≤ (k : ℝ) ∧ (k : ℝ) < 3 + 2 * √2 := by
      rcases (one_le_intRelAuxQ_iff (k : ℝ)).mp hge1 with ⟨_, hle⟩ | hok
      · linarith
      · exact hok
    obtain ⟨_, h2_lt⟩ := sqrt_two_bounds
    have hk_lo : 3 ≤ k := by exact_mod_cast hk_range.1
    have hk_lt6 : (k : ℝ) < (6 : ℝ) := by linarith [hk_range.2]
    have hk_hi : k < 6 := Int.cast_lt.mp hk_lt6
    have hk_cases : k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · left
      rw [Int.cast_ofNat, hq3, cosh_eq_iff_eq_arcosh_or_neg le_rfl, Real.arcosh_zero,
        neg_zero, or_self] at hcosh
      exact ⟨hcosh, rfl⟩
    · right; left
      rw [Int.cast_ofNat, hq4, cosh_eq_iff_eq_arcosh_or_neg one_le_five_div_sqrt_fourteen] at hcosh
      exact ⟨hcosh, rfl⟩
    · right; right
      rw [Int.cast_ofNat, hq5, cosh_eq_iff_eq_arcosh_or_neg one_le_three_div_sqrt_two] at hcosh
      exact ⟨hcosh, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hθ, rfl⟩ | ⟨hθ, rfl⟩)
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [Int.cast_ofNat, hq3, Real.cosh_zero]
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [Int.cast_ofNat, hq4]
      exact (cosh_eq_iff_eq_arcosh_or_neg one_le_five_div_sqrt_fourteen).mpr hθ
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [Int.cast_ofNat, hq5]
      exact (cosh_eq_iff_eq_arcosh_or_neg one_le_three_div_sqrt_two).mpr hθ

/-- Disproof of the printed constants $5/14$ and $3/4$ in the statement of the integer-relation
lemma: neither value lies in the real range of $\cosh$, the $k = 4$ and $k = 5$ solutions satisfy
$\cosh\theta_0 = 5/\sqrt{14} \ne 5/14$ and $\cosh\theta_0 = 3/\sqrt{2} \ne 3/4$, and neither
`Real.arcosh (5 / 14)` nor `Real.arcosh (3 / 4)` satisfies the relation. -/
theorem disproof_lemma4_printed_constants :
    (¬ ∃ θ₀ : ℝ, Real.cosh θ₀ = 5 / 14) ∧
    (¬ ∃ θ₀ : ℝ, Real.cosh θ₀ = 3 / 4) ∧
    (∀ θ₀ : ℝ, normalFreqU θ₀ = 4 * normalFreqV θ₀ →
      Real.cosh θ₀ = 5 / √14 ∧ Real.cosh θ₀ ≠ 5 / 14) ∧
    (∀ θ₀ : ℝ, normalFreqU θ₀ = 5 * normalFreqV θ₀ →
      Real.cosh θ₀ = 3 / √2 ∧ Real.cosh θ₀ ≠ 3 / 4) ∧
    normalFreqU (Real.arcosh (5 / 14)) ≠ 4 * normalFreqV (Real.arcosh (5 / 14)) ∧
    normalFreqU (Real.arcosh (3 / 4)) ≠ 5 * normalFreqV (Real.arcosh (3 / 4)) := by
  have hno1 : ¬ ∃ θ₀ : ℝ, Real.cosh θ₀ = 5 / 14 := by
    rintro ⟨θ₀, h⟩
    linarith [Real.one_le_cosh θ₀]
  have hno2 : ¬ ∃ θ₀ : ℝ, Real.cosh θ₀ = 3 / 4 := by
    rintro ⟨θ₀, h⟩
    linarith [Real.one_le_cosh θ₀]
  have h4 : ∀ θ₀ : ℝ, normalFreqU θ₀ = 4 * normalFreqV θ₀ →
      Real.cosh θ₀ = 5 / √14 ∧ Real.cosh θ₀ ≠ 5 / 14 := by
    intro θ₀ h
    have h' : normalFreqU θ₀ = ((4 : ℤ) : ℝ) * normalFreqV θ₀ := by simpa using h
    rw [normalFreqU_eq_int_mul_normalFreqV_iff] at h'
    have hθ : θ₀ = Real.arcosh (5 / √14) ∨ θ₀ = -Real.arcosh (5 / √14) := by
      rcases h' with ⟨_, hk⟩ | ⟨hθ, _⟩ | ⟨_, hk⟩ <;> [omega; exact hθ; omega]
    have hc : Real.cosh θ₀ = 5 / √14 :=
      (cosh_eq_iff_eq_arcosh_or_neg one_le_five_div_sqrt_fourteen).mpr hθ
    exact ⟨hc, fun hbad ↦ hno1 ⟨θ₀, hbad⟩⟩
  have h5 : ∀ θ₀ : ℝ, normalFreqU θ₀ = 5 * normalFreqV θ₀ →
      Real.cosh θ₀ = 3 / √2 ∧ Real.cosh θ₀ ≠ 3 / 4 := by
    intro θ₀ h
    have h' : normalFreqU θ₀ = ((5 : ℤ) : ℝ) * normalFreqV θ₀ := by simpa using h
    rw [normalFreqU_eq_int_mul_normalFreqV_iff] at h'
    have hθ : θ₀ = Real.arcosh (3 / √2) ∨ θ₀ = -Real.arcosh (3 / √2) := by
      rcases h' with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨hθ, _⟩ <;> [omega; omega; exact hθ]
    have hc : Real.cosh θ₀ = 3 / √2 :=
      (cosh_eq_iff_eq_arcosh_or_neg one_le_three_div_sqrt_two).mpr hθ
    exact ⟨hc, fun hbad ↦ hno2 ⟨θ₀, hbad⟩⟩
  have harc1 : normalFreqU (Real.arcosh (5 / 14)) ≠ 4 * normalFreqV (Real.arcosh (5 / 14)) := by
    intro hbad
    have hc := (h4 (Real.arcosh (5 / 14)) hbad).1
    have hval : Real.cosh (Real.arcosh (5 / 14)) = 221 / 140 := by
      rw [Real.arcosh, Real.sqrt_eq_zero_of_nonpos (by norm_num), add_zero, Real.cosh_eq,
        Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [hval] at hc
    have hsq := congrArg (· ^ 2) hc
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have harc2 : normalFreqU (Real.arcosh (3 / 4)) ≠ 5 * normalFreqV (Real.arcosh (3 / 4)) := by
    intro hbad
    have hc := (h5 (Real.arcosh (3 / 4)) hbad).1
    have hval : Real.cosh (Real.arcosh (3 / 4)) = 25 / 24 := by
      rw [Real.arcosh, Real.sqrt_eq_zero_of_nonpos (by norm_num), add_zero, Real.cosh_eq,
        Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [hval] at hc
    have hsq := congrArg (· ^ 2) hc
    rw [div_pow, div_pow, sq_sqrt_two] at hsq
    norm_num at hsq
  exact ⟨hno1, hno2, h4, h5, harc1, harc2⟩

/-! ### 3. Two-Variable Auxiliary Function and Infinite Rational Frequency Relations -/

/-- Two-variable auxiliary function $q(x, y) = \frac{|x + y|}{\sqrt{12 x y - 2 x^2 - 2 y^2}}$
governing rational relations $x u(\theta_0) = y v(\theta_0)$. -/
def ratRelAuxQ (x y : ℝ) : ℝ := |x + y| / √(12 * x * y - 2 * x ^ 2 - 2 * y ^ 2)

/-- Definitional unfolding of `ratRelAuxQ`. -/
theorem ratRelAuxQ_def (x y : ℝ) :
    ratRelAuxQ x y = |x + y| / √(12 * x * y - 2 * x ^ 2 - 2 * y ^ 2) := by rw [ratRelAuxQ]

private theorem ratRelAuxQ_neg_neg (x y : ℝ) : ratRelAuxQ (-x) (-y) = ratRelAuxQ x y := by
  rw [ratRelAuxQ_def, ratRelAuxQ_def, show -x + -y = -(x + y) by ring, abs_neg]
  congr 2
  ring

private theorem ratRelAuxQ_eq_intRelAuxQ_div {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hy : 0 ≤ x + y) :
    ratRelAuxQ x y = intRelAuxQ (y / x) := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hrad : 12 * x * y - 2 * x ^ 2 - 2 * y ^ 2 =
      x ^ 2 * (-2 * (y / x) ^ 2 + 12 * (y / x) - 2) := by
    field_simp [hx_ne]; ring
  rw [ratRelAuxQ_def, intRelAuxQ_def, abs_of_nonneg hy, hrad,
    Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le,
    show y / x + 1 = (x + y) / x by field_simp [hx_ne]; ring]
  rw [div_div, mul_comm x _]

/-- Positive-$x$ domain characterization: for $x > 0$,
$12 x y - 2 x^2 - 2 y^2 > 0 \iff (3 - 2\sqrt{2}) x < y < (3 + 2\sqrt{2}) x$. -/
theorem ratRelAuxQ_radicand_pos_iff_of_pos {x y : ℝ} (hx : 0 < x) :
    0 < 12 * x * y - 2 * x ^ 2 - 2 * y ^ 2 ↔
      (3 - 2 * √2) * x < y ∧ y < (3 + 2 * √2) * x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hrad : 12 * x * y - 2 * x ^ 2 - 2 * y ^ 2 =
      x ^ 2 * (-2 * (y / x) ^ 2 + 12 * (y / x) - 2) := by
    field_simp [hx_ne]; ring
  rw [hrad, mul_pos_iff_of_pos_left (sq_pos_of_pos hx), intRelAuxQ_radicand_pos_iff,
    lt_div_iff₀ hx, div_lt_iff₀ hx]

/-- Negative-$x$ domain characterization: for $x < 0$,
$12 x y - 2 x^2 - 2 y^2 > 0 \iff (3 + 2\sqrt{2}) x < y < (3 - 2\sqrt{2}) x$. -/
theorem ratRelAuxQ_radicand_pos_iff_of_neg {x y : ℝ} (hx : x < 0) :
    0 < 12 * x * y - 2 * x ^ 2 - 2 * y ^ 2 ↔
      (3 + 2 * √2) * x < y ∧ y < (3 - 2 * √2) * x := by
  have h := ratRelAuxQ_radicand_pos_iff_of_pos (y := -y) (neg_pos.mpr hx)
  rw [show 12 * (-x) * (-y) - 2 * (-x) ^ 2 - 2 * (-y) ^ 2 =
    12 * x * y - 2 * x ^ 2 - 2 * y ^ 2 by ring] at h
  rw [h]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Positive-$x$ level-set characterization of $1 \le q(x, y)$. -/
theorem one_le_ratRelAuxQ_iff_of_pos {x y : ℝ} (hx : 0 < x) :
    1 ≤ ratRelAuxQ x y ↔
      ((3 - 2 * √2) * x < y ∧ y ≤ x / 3) ∨ (3 * x ≤ y ∧ y < (3 + 2 * √2) * x) := by
  obtain ⟨h2_gt, h2_lt⟩ := sqrt_two_bounds
  by_cases hD : 0 < 12 * x * y - 2 * x ^ 2 - 2 * y ^ 2
  · obtain ⟨hlo, _⟩ := (ratRelAuxQ_radicand_pos_iff_of_pos hx).mp hD
    have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos (by linarith) hx) hlo.le
    rw [ratRelAuxQ_eq_intRelAuxQ_div hx y (by linarith), one_le_intRelAuxQ_iff,
      lt_div_iff₀ hx, div_le_iff₀ hx, le_div_iff₀ hx, div_lt_iff₀ hx,
      show (1 / 3 : ℝ) * x = x / 3 by ring]
  · have hsqrt0 : √(12 * x * y - 2 * x ^ 2 - 2 * y ^ 2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (not_lt.mp hD)
    rw [ratRelAuxQ_def, hsqrt0, div_zero]
    refine ⟨fun h10 ↦ by norm_num at h10, fun hor ↦ ?_⟩
    have hbounds : (3 - 2 * √2) * x < y ∧ y < (3 + 2 * √2) * x := by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : x / 3 < (3 + 2 * √2) * x := by
          have hc : (1 / 3 : ℝ) < 3 + 2 * √2 := by linarith
          simpa [div_eq_inv_mul, mul_comm] using mul_lt_mul_of_pos_right hc hx
        exact ⟨h1, lt_of_le_of_lt h2 hlt⟩
      · have hlt : (3 - 2 * √2) * x < 3 * x :=
          mul_lt_mul_of_pos_right (by linarith) hx
        exact ⟨lt_of_lt_of_le hlt h1, h2⟩
    exact (hD ((ratRelAuxQ_radicand_pos_iff_of_pos hx).mpr hbounds)).elim

/-- Negative-$x$ level-set characterization of $1 \le q(x, y)$. -/
theorem one_le_ratRelAuxQ_iff_of_neg {x y : ℝ} (hx : x < 0) :
    1 ≤ ratRelAuxQ x y ↔
      ((3 + 2 * √2) * x < y ∧ y ≤ 3 * x) ∨ (x / 3 ≤ y ∧ y < (3 - 2 * √2) * x) := by
  rw [← ratRelAuxQ_neg_neg, one_le_ratRelAuxQ_iff_of_pos (neg_pos.mpr hx)]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

private theorem exists_theta_ratRel_normalFreq_iff_of_pos {n k : ℤ} (hn : 0 < n) :
    (∃ θ₀ : ℝ, (n : ℝ) * normalFreqU θ₀ = (k : ℝ) * normalFreqV θ₀) ↔
      0 < 12 * n * k - 2 * k ^ 2 - 2 * n ^ 2 ∧
      0 ≤ 3 * k ^ 2 - 10 * n * k + 3 * n ^ 2 ∧
      n < k := by
  have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hnR.ne'
  have heq_iff (θ₀ : ℝ) :
      (n : ℝ) * normalFreqU θ₀ = (k : ℝ) * normalFreqV θ₀ ↔
        normalFreqU θ₀ = ((k : ℝ) / (n : ℝ)) * normalFreqV θ₀ := by
    rw [div_mul_eq_mul_div, eq_div_iff hn_ne, mul_comm (normalFreqU θ₀) (n : ℝ)]
  simp_rw [heq_iff, normalFreqU_eq_mul_normalFreqV_iff]
  set x : ℝ := (k : ℝ) / (n : ℝ)
  have hD_iff : 0 < -2 * x ^ 2 + 12 * x - 2 ↔ 0 < 12 * n * k - 2 * k ^ 2 - 2 * n ^ 2 := by
    have hid : (n : ℝ) ^ 2 * (-2 * x ^ 2 + 12 * x - 2) =
        ((12 * n * k - 2 * k ^ 2 - 2 * n ^ 2 : ℤ) : ℝ) := by
      dsimp only [x]; push_cast; field_simp [hn_ne]; ring
    rw [← mul_pos_iff_of_pos_left (sq_pos_of_pos hnR), hid, Int.cast_pos]
  have hx1_iff : 1 < x ↔ n < k := by
    dsimp only [x]; rw [one_lt_div hnR, Int.cast_lt]
  constructor
  · rintro ⟨θ₀, hx1, hD, hcosh⟩
    have hge1 : 1 ≤ intRelAuxQ x := by rw [← hcosh]; exact Real.one_le_cosh θ₀
    rw [intRelAuxQ_def, one_le_div (Real.sqrt_pos.mpr hD), Real.sqrt_le_iff] at hge1
    have hquad_x : 0 ≤ 3 * x ^ 2 - 10 * x + 3 := by linarith [hge1.2]
    have hquad_int : 0 ≤ 3 * k ^ 2 - 10 * n * k + 3 * n ^ 2 := by
      have hid : (n : ℝ) ^ 2 * (3 * x ^ 2 - 10 * x + 3) =
          ((3 * k ^ 2 - 10 * n * k + 3 * n ^ 2 : ℤ) : ℝ) := by
        dsimp only [x]; push_cast; field_simp [hn_ne]
      have hnn : (0 : ℝ) ≤ ((3 * k ^ 2 - 10 * n * k + 3 * n ^ 2 : ℤ) : ℝ) := by
        rw [← hid]; exact mul_nonneg (sq_nonneg _) hquad_x
      exact_mod_cast hnn
    exact ⟨hD_iff.mp hD, hquad_int, hx1_iff.mp hx1⟩
  · rintro ⟨hD_int, hquad_int, hnk⟩
    have hx1 : 1 < x := hx1_iff.mpr hnk
    have hD : 0 < -2 * x ^ 2 + 12 * x - 2 := hD_iff.mpr hD_int
    have hquad_x : 0 ≤ 3 * x ^ 2 - 10 * x + 3 := by
      have hid : (n : ℝ) ^ 2 * (3 * x ^ 2 - 10 * x + 3) =
          ((3 * k ^ 2 - 10 * n * k + 3 * n ^ 2 : ℤ) : ℝ) := by
        dsimp only [x]; push_cast; field_simp [hn_ne]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (3 * x ^ 2 - 10 * x + 3) := by
        rw [hid]; exact_mod_cast hquad_int
      exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos hnR)
    have hge1 : 1 ≤ intRelAuxQ x := by
      rw [intRelAuxQ_def, one_le_div (Real.sqrt_pos.mpr hD), Real.sqrt_le_iff]
      exact ⟨by linarith, by linarith⟩
    exact ⟨Real.arcosh (intRelAuxQ x), hx1, hD, Real.cosh_arcosh hge1⟩

/-- Exact Diophantine characterization of nonzero integer pairs $(n, k)$ admitting a solution
$\theta_0 \in \mathbb{R}$ to $n u(\theta_0) = k v(\theta_0)$. -/
theorem exists_theta_ratRel_normalFreq_iff {n k : ℤ} (hn : n ≠ 0) :
    (∃ θ₀ : ℝ, (n : ℝ) * normalFreqU θ₀ = (k : ℝ) * normalFreqV θ₀) ↔
      0 < 12 * n * k - 2 * k ^ 2 - 2 * n ^ 2 ∧
      0 ≤ 3 * k ^ 2 - 10 * n * k + 3 * n ^ 2 ∧
      ((0 < n ∧ n < k) ∨ (k < n ∧ n < 0)) := by
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · have hneg := exists_theta_ratRel_normalFreq_iff_of_pos (k := -k) (neg_pos.mpr hn_neg)
    have hlhs : (∃ θ₀ : ℝ, ((-n : ℤ) : ℝ) * normalFreqU θ₀ = ((-k : ℤ) : ℝ) * normalFreqV θ₀) ↔
        ∃ θ₀ : ℝ, (n : ℝ) * normalFreqU θ₀ = (k : ℝ) * normalFreqV θ₀ := by
      refine exists_congr fun θ₀ ↦ ?_
      push_cast
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hlhs] at hneg
    rw [hneg]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, Or.inr ⟨by omega, hn_neg⟩⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rcases h3 with ⟨hbad, _⟩ | ⟨hkn, _⟩ <;> omega
  · rw [exists_theta_ratRel_normalFreq_iff_of_pos hn_pos]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, Or.inl ⟨hn_pos, h3⟩⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rcases h3 with ⟨_, hnk⟩ | ⟨_, hbad⟩ <;> omega

private def ratFreqWitnessTheta (j : ℕ) : ℝ :=
  let m : ℝ := (j : ℝ) + 1
  Real.arcosh ((4 * m + 1) / √(16 * m ^ 2 - 2))

private theorem ratFreqWitnessTheta_spec (j : ℕ) :
    let n : ℤ := (j : ℤ) + 1
    let k : ℤ := 3 * ((j : ℤ) + 1) + 1
    0 < ratFreqWitnessTheta j ∧
      (n : ℝ) * normalFreqU (ratFreqWitnessTheta j) =
        (k : ℝ) * normalFreqV (ratFreqWitnessTheta j) := by
  dsimp only
  set m : ℝ := (j : ℝ) + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hm_pos : 0 < m := by linarith
  have hm_ne : m ≠ 0 := hm_pos.ne'
  set x : ℝ := (3 * m + 1) / m
  have hx1 : 1 < x := by
    dsimp only [x]; rw [one_lt_div hm_pos]; linarith
  have hm_sq1 : 1 ≤ m ^ 2 := by
    have := mul_le_mul hm1 hm1 zero_le_one hm_pos.le
    linarith
  have hrad_m : 0 < 16 * m ^ 2 - 2 := by linarith
  have hD : 0 < -2 * x ^ 2 + 12 * x - 2 := by
    have hid : m ^ 2 * (-2 * x ^ 2 + 12 * x - 2) = 16 * m ^ 2 - 2 := by
      dsimp only [x]; field_simp [hm_ne]; ring
    exact pos_of_mul_pos_right (by rw [hid]; exact hrad_m) (sq_nonneg m)
  have hq_eq : intRelAuxQ x = (4 * m + 1) / √(16 * m ^ 2 - 2) := by
    have hid : -2 * x ^ 2 + 12 * x - 2 = (16 * m ^ 2 - 2) / m ^ 2 := by
      dsimp only [x]; field_simp [hm_ne]; ring
    rw [intRelAuxQ_def, hid, Real.sqrt_div hrad_m.le, Real.sqrt_sq hm_pos.le,
      show x + 1 = (4 * m + 1) / m by dsimp only [x]; field_simp [hm_ne]; ring,
      div_div_div_cancel_right₀ hm_ne]
  have hgt1 : 1 < (4 * m + 1) / √(16 * m ^ 2 - 2) := by
    rw [one_lt_div (Real.sqrt_pos.mpr hrad_m), Real.sqrt_lt' (by positivity)]
    linarith
  have hθ_pos : 0 < ratFreqWitnessTheta j := Real.arcosh_pos hgt1
  have hcosh : Real.cosh (ratFreqWitnessTheta j) = intRelAuxQ x := by
    rw [ratFreqWitnessTheta, hq_eq]
    exact Real.cosh_arcosh hgt1.le
  have hrel := normalFreqU_eq_mul_normalFreqV_iff.mpr ⟨hx1, hD, hcosh⟩
  refine ⟨hθ_pos, ?_⟩
  have hn_cast : (((j : ℤ) + 1 : ℤ) : ℝ) = m := by push_cast; rfl
  have hk_cast : ((3 * ((j : ℤ) + 1) + 1 : ℤ) : ℝ) = 3 * m + 1 := by push_cast; rfl
  rw [hn_cast, hk_cast, hrel]
  dsimp only [x]
  field_simp [hm_ne]

/-- There exists an infinite set of parameters $\theta_0 \in \mathbb{R}$ admitting a rational
relation $n u(\theta_0) = k v(\theta_0)$ with nonzero integers $k, n \in \mathbb{Z}$. -/
theorem infinite_theta_rational_normalFreq :
    Set.Infinite {θ₀ : ℝ |
      ∃ k n : ℤ, k ≠ 0 ∧ n ≠ 0 ∧ (n : ℝ) * normalFreqU θ₀ = (k : ℝ) * normalFreqV θ₀} := by
  refine Set.infinite_of_injective_forall_mem (f := ratFreqWitnessTheta) ?_ ?_
  · intro i j hij
    have hi := (ratFreqWitnessTheta_spec i).2
    have hj := (ratFreqWitnessTheta_spec j).2
    rw [hij] at hi
    set θ := ratFreqWitnessTheta j
    have hv := normalFreqV_ne_zero θ
    have hni : (((i : ℤ) + 1 : ℤ) : ℝ) ≠ 0 := by positivity
    have hnj : (((j : ℤ) + 1 : ℤ) : ℝ) ≠ 0 := by positivity
    have hrat_i : normalFreqU θ / normalFreqV θ =
        ((3 * ((i : ℤ) + 1) + 1 : ℤ) : ℝ) / (((i : ℤ) + 1 : ℤ) : ℝ) := by
      rw [div_eq_div_iff hv hni]; linarith
    have hrat_j : normalFreqU θ / normalFreqV θ =
        ((3 * ((j : ℤ) + 1) + 1 : ℤ) : ℝ) / (((j : ℤ) + 1 : ℤ) : ℝ) := by
      rw [div_eq_div_iff hv hnj]; linarith
    have heq := hrat_i.symm.trans hrat_j
    rw [div_eq_div_iff hni hnj] at heq
    push_cast at heq
    have hij_real : (i : ℝ) = (j : ℝ) := by linarith
    exact Nat.cast_injective hij_real
  · intro j
    refine ⟨3 * ((j : ℤ) + 1) + 1, (j : ℤ) + 1, by omega, by omega,
      (ratFreqWitnessTheta_spec j).2⟩

/-! ### 4. Necessary and Sufficient Periodicity Criterion and Non-Subgroup Periodic Set -/

private theorem su2_ext_realCoords {q₁ q₂ : SU2}
    (h : ![(q₁.1 0 0).re, (q₁.1 0 0).im, (q₁.1 0 1).re, (q₁.1 0 1).im] =
      ![(q₂.1 0 0).re, (q₂.1 0 0).im, (q₂.1 0 1).re, (q₂.1 0 1).im]) :
    q₁ = q₂ := by
  have h0 : (q₁.1 0 0).re = (q₂.1 0 0).re := congrFun h 0
  have h1 : (q₁.1 0 0).im = (q₂.1 0 0).im := congrFun h 1
  have h2 : (q₁.1 0 1).re = (q₂.1 0 1).re := congrFun h 2
  have h3 : (q₁.1 0 1).im = (q₂.1 0 1).im := congrFun h 3
  have hz1 : q₁.1 0 0 = q₂.1 0 0 := Complex.ext h0 h1
  have hz2 : q₁.1 0 1 = q₂.1 0 1 := Complex.ext h2 h3
  have he₁ := mem_specialUnitaryGroup_iff_entries.mp q₁.2
  have he₂ := mem_specialUnitaryGroup_iff_entries.mp q₂.2
  apply Subtype.ext
  ext i j
  revert i j
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨⟨hz1, hz2⟩,
    ⟨he₁.1.trans (by rw [hz2, he₂.1]), he₁.2.1.trans (by rw [hz1, he₂.2.1])⟩⟩

/-- Exact periodicity criterion for normal extremals on `SU2`: for any $\theta_0, \varphi_0 \in
\mathbb{R}$ and $q_0 \in \mathrm{SU}(2)$, `normalExtremalSU2 θ₀ φ₀ q₀` admits a positive period
$T > 0$ if and only if $u(\theta_0)$ and $v(\theta_0)$ are rationally related. -/
theorem exists_pos_period_normalExtremalSU2_iff (θ₀ φ₀ : ℝ) (q₀ : SU2) :
    (∃ T : ℝ, 0 < T ∧ Function.Periodic (normalExtremalSU2 θ₀ φ₀ q₀) T) ↔
      ∃ k n : ℤ, n ≠ 0 ∧ normalFreqU θ₀ = ((k : ℝ) / (n : ℝ)) * normalFreqV θ₀ := by
  constructor
  · rintro ⟨T, hT_pos, hper⟩
    by_cases hθ₀ : θ₀ = 0
    · subst hθ₀
      refine ⟨3, 1, one_ne_zero, ?_⟩
      rw [normalFreqU_zero, normalFreqV_zero]; norm_num
    · have hper1 : Function.Periodic (normalExtremalSU2 θ₀ φ₀ 1) T := fun t ↦ by
        have ht := hper t
        rw [normalExtremalSU2_mul_left θ₀ φ₀ q₀ (t + T),
          normalExtremalSU2_mul_left θ₀ φ₀ q₀ t] at ht
        exact mul_left_cancel ht
      set a : ℝ := (1 - Real.cosh θ₀ / normalParamM θ₀) / 2
      set b : ℝ := (1 + Real.cosh θ₀ / normalParamM θ₀) / 2
      have hper_x1 : Function.Periodic
          (twoFreqTrig a b 0 0 (normalFreqU θ₀) (normalFreqV θ₀)) T := fun t ↦ by
        rw [← normalExtremalSU2_one_zero_zero_re θ₀ φ₀ (t + T),
          ← normalExtremalSU2_one_zero_zero_re θ₀ φ₀ t, hper1 t]
      have hm_pos := normalParamM_pos θ₀
      have hc_pos := Real.cosh_pos θ₀
      have hb_ne : b ≠ 0 := by dsimp only [b]; positivity
      have ha_ne : a ≠ 0 := by
        intro ha0
        have hcm : Real.cosh θ₀ = normalParamM θ₀ := by
          dsimp only [a] at ha0
          have hdiv : Real.cosh θ₀ / normalParamM θ₀ = 1 := by linarith
          rwa [div_eq_one_iff_eq hm_pos.ne'] at hdiv
        have hsq : Real.sinh θ₀ ^ 2 = 0 := by
          linarith [Real.cosh_sq_sub_sinh_sq θ₀, congrArg (· ^ 2) hcm, normalParamM_sq_eq θ₀]
        exact hθ₀ (Real.sinh_strictMono.injective
          ((sq_eq_zero_iff.mp hsq).trans Real.sinh_zero.symm))
      have hv_ne := normalFreqV_ne_zero θ₀
      have hnot_irr : ¬ Irrational (normalFreqU θ₀ / normalFreqV θ₀) := fun hirr ↦
        not_periodic_twoFreqTrig_of_irrational (Or.inl ha_ne) (Or.inl hb_ne) hv_ne hirr
          (div_mul_cancel₀ _ hv_ne).symm ⟨T, hT_pos.ne', hper_x1⟩
      rw [Irrational, not_not] at hnot_irr
      obtain ⟨q, hq⟩ := hnot_irr
      refine ⟨q.num, q.den, Int.natCast_ne_zero.mpr q.den_nz, ?_⟩
      rw [Int.cast_natCast, ← Rat.cast_def, hq, div_mul_cancel₀ _ hv_ne]
  · rintro ⟨k, n, hn, hu⟩
    have hv_ne := normalFreqV_ne_zero θ₀
    let T := (2 * |(n : ℝ)| * Real.pi) / |normalFreqV θ₀|
    have hT_pos : 0 < T :=
      (periodic_twoFreqTrig_of_rat_mul 0 0 0 0 hv_ne hn hu).1
    refine ⟨T, hT_pos, fun t ↦ su2_ext_realCoords ?_⟩
    rw [normalExtremalSU2_realCoords, normalExtremalSU2_realCoords]
    ext i
    rw [normalExtremalRealCoords_eq_twoFreqTrig, normalExtremalRealCoords_eq_twoFreqTrig]
    dsimp only
    exact (periodic_twoFreqTrig_of_rat_mul _ _ _ _ hv_ne hn hu).2 t

/-- There exists an infinite set of parameter values $\theta_0 \in \mathbb{R}$ for which every
normal extremal trajectory `normalExtremalSU2 θ₀ φ₀ q₀` is periodic without being a one-parameter
subgroup. -/
theorem infinite_theta_periodic_not_oneParameterSubgroup :
    Set.Infinite {θ₀ : ℝ |
      (∀ (φ₀ : ℝ) (q₀ : SU2),
        ∃ T : ℝ, 0 < T ∧ Function.Periodic (normalExtremalSU2 θ₀ φ₀ q₀) T) ∧
      ∀ (φ₀ : ℝ) (q₀ : SU2), ¬ IsOneParameterSubgroup (normalExtremalSU2 θ₀ φ₀ q₀)} := by
  refine (infinite_theta_rational_normalFreq.sdiff (Set.finite_singleton (0 : ℝ))).mono ?_
  rintro θ₀ ⟨⟨k, n, _, hn, hrel⟩, hθ₀⟩
  have hθ_ne : θ₀ ≠ 0 := by simpa using hθ₀
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hu : normalFreqU θ₀ = ((k : ℝ) / (n : ℝ)) * normalFreqV θ₀ := by
    rw [div_mul_eq_mul_div, eq_div_iff hnR]
    linarith
  refine ⟨fun φ₀ q₀ ↦ (exists_pos_period_normalExtremalSU2_iff θ₀ φ₀ q₀).mpr ⟨k, n, hn, hu⟩,
    fun φ₀ q₀ hops ↦ hθ_ne ((isOneParameterSubgroup_normalExtremalSU2_iff θ₀ φ₀ q₀).mp hops).2⟩

end Papers.arxiv_2607_11592

end
