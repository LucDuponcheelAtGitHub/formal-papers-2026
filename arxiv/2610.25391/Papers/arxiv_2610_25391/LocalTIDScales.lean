module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.ColoringCore
public import Papers.arxiv_2610_25391.CouplingSpectral
public import Papers.arxiv_2610_25391.GraphBalls
public import Papers.arxiv_2610_25391.LocalTID
public import Papers.arxiv_2610_25391.RandomGraphDefs
public import Papers.arxiv_2610_25391.RefinedTreeSSM
public import Papers.arxiv_2610_25391.TreePaths
public import Papers.arxiv_2610_25391.TreeSSMTID

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Tree Scales, Parameter Decay Inequality, and Ball Conditioning Helpers

Section 3 local scales (`localScaleR`, `localScaler`), decay parameter bound
(`local_decay_parameter_le`), greedy ball extension (`exists_properListColoring_replace_ball_pin`),
and sphere conditioning/mixture helpers for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.localScaleR`, `Papers.arxiv_2610_25391.localScaler`,
  `Papers.arxiv_2610_25391.local_decay_parameter_le`.
* `Papers.arxiv_2610_25391.exists_properListColoring_replace_ball_pin`,
  `Papers.arxiv_2610_25391.isProbDist_listColoringMarginal`,
  `Papers.arxiv_2610_25391.local_ball_marginal_restrict`,
  `Papers.arxiv_2610_25391.listColoringMarginal_insert_mixture`.

## Source correspondence

`section/coupling-independence.tex`, lines 79–238.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

section LocalScalesAndEmbedding

/-- Logarithmic inner radius `R = ⌈max 4, (32/η) ln(2C), (8/κ) ln D⌉`. -/
noncomputable def localScaleR (η d : ℝ) : ℕ :=
  Nat.ceil (max 4 (max ((32 / η) * Real.log (2 * localConstC η (erCutoffD η d)))
    ((8 / localKappa η) * Real.log (erCutoffD η d : ℝ))))

lemma localScaleR_def (η d : ℝ) :
    localScaleR η d =
      Nat.ceil (max 4 (max ((32 / η) * Real.log (2 * localConstC η (erCutoffD η d)))
        ((8 / localKappa η) * Real.log (erCutoffD η d : ℝ)))) := by rfl

/-- Quadratic-logarithmic outer tree radius
`r = ⌈max (R+3), (16 R ln D + 16 κ R + 16 ln(2C))/η⌉`. -/
noncomputable def localScaler (η d : ℝ) : ℕ :=
  Nat.ceil (max ((localScaleR η d : ℝ) + 3)
    ((16 * (localScaleR η d : ℝ) * Real.log (erCutoffD η d : ℝ) +
      16 * localKappa η * (localScaleR η d : ℝ) +
      16 * Real.log (2 * localConstC η (erCutoffD η d))) / η))

lemma localScaler_def (η d : ℝ) :
    localScaler η d =
      Nat.ceil (max ((localScaleR η d : ℝ) + 3)
        ((16 * (localScaleR η d : ℝ) * Real.log (erCutoffD η d : ℝ) +
          16 * localKappa η * (localScaleR η d : ℝ) +
          16 * Real.log (2 * localConstC η (erCutoffD η d))) / η)) := by rfl

lemma four_le_localScaleR (η d : ℝ) : 4 ≤ localScaleR η d := by
  rw [localScaleR_def]
  exact_mod_cast (le_max_left (4 : ℝ) _).trans (Nat.le_ceil _)

lemma localScaleR_add_three_le_localScaler (η d : ℝ) :
    localScaleR η d + 3 ≤ localScaler η d := by
  rw [localScaler_def]
  exact_mod_cast (le_max_left ((localScaleR η d : ℝ) + 3) _).trans (Nat.le_ceil _)

/-- Explicit exponential bounds satisfied by `localScaleR` and `localScaler`. -/
lemma localScaleR_bounds {η d : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hd : localThresholdD η ≤ d) :
    let D := erCutoffD η d
    let C := localConstC η D
    let κ := localKappa η
    let R := localScaleR η d
    let r := localScaler η d
    4 ≤ R ∧ R + 3 ≤ r ∧
      C * Real.exp (-(R : ℝ) * η / 16) ≤ (1 / 2 : ℝ) * Real.exp (-κ * (R : ℝ)) ∧
      (D : ℝ) ^ R * C * Real.exp (-(r : ℝ) * η / 16) ≤ (1 / 2 : ℝ) * Real.exp (-κ * (R : ℝ)) ∧
      Real.log (D : ℝ) ≤ κ * (R : ℝ) / 8 := by
  intro D C κ R r
  obtain ⟨_, _, hD2, _, _⟩ := erCutoffD_bounds_of_threshold hη₀ hη₁ hd
  have hD_pos : 0 < D := by omega
  have hC_pos : 0 < C := localConstC_pos hη₀ hD_pos
  have hκ_pos : 0 < κ := localKappa_pos hη₀
  have hR_ge : max 4 (max ((32 / η) * Real.log (2 * C)) ((8 / κ) * Real.log (D : ℝ))) ≤
      (R : ℝ) := by dsimp only [R]; rw [localScaleR_def]; exact Nat.le_ceil _
  have hr_ge : max ((R : ℝ) + 3)
      ((16 * (R : ℝ) * Real.log (D : ℝ) + 16 * κ * (R : ℝ) + 16 * Real.log (2 * C)) / η) ≤
      (r : ℝ) := by dsimp only [r]; rw [localScaler_def]; exact Nat.le_ceil _
  have hlog2C : Real.log (2 * C) ≤ (R : ℝ) * η / 32 := by
    have h2 := (le_max_left _ _).trans ((le_max_right _ _).trans hR_ge)
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η / 32)
    have hid : η / 32 * ((32 / η) * Real.log (2 * C)) = Real.log (2 * C) := by
      field_simp [hη₀.ne']
    linarith
  have h2C_exp : 2 * C ≤ Real.exp ((R : ℝ) * η / 32) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog2C
  have hC_bd : C * Real.exp (-(R : ℝ) * η / 16) ≤ (1 / 2 : ℝ) * Real.exp (-κ * (R : ℝ)) := by
    have hexp : Real.exp ((R : ℝ) * η / 32) * Real.exp (-(R : ℝ) * η / 16) =
        Real.exp (-κ * (R : ℝ)) := by
      dsimp only [κ]; rw [← Real.exp_add, localKappa_def]; congr 1; ring
    calc C * Real.exp (-(R : ℝ) * η / 16)
        = (1 / 2 : ℝ) * (2 * C) * Real.exp (-(R : ℝ) * η / 16) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp ((R : ℝ) * η / 32) * Real.exp (-(R : ℝ) * η / 16) := by gcongr
      _ = (1 / 2 : ℝ) * Real.exp (-κ * (R : ℝ)) := by rw [mul_assoc, hexp]
  have hlogDr : (R : ℝ) * Real.log (D : ℝ) + Real.log (2 * C) ≤
      (r : ℝ) * η / 16 - κ * (R : ℝ) := by
    have hr_exp := (le_max_right _ _).trans hr_ge
    linarith [(div_le_iff₀ hη₀).mp hr_exp]
  have hDr_bd : (D : ℝ) ^ R * C * Real.exp (-(r : ℝ) * η / 16) ≤
      (1 / 2 : ℝ) * Real.exp (-κ * (R : ℝ)) := by
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hlog_le : Real.log ((D : ℝ) ^ R * (2 * C)) ≤ (r : ℝ) * η / 16 - κ * (R : ℝ) := by
      rw [Real.log_mul (pow_ne_zero R hD_posR.ne') (by positivity), Real.log_pow]; exact hlogDr
    have hexp_le := (Real.log_le_iff_le_exp (by positivity)).mp hlog_le
    have hmul : (D : ℝ) ^ R * (2 * C) * Real.exp (-(r : ℝ) * η / 16) ≤
        Real.exp (-κ * (R : ℝ)) := by
      calc (D : ℝ) ^ R * (2 * C) * Real.exp (-(r : ℝ) * η / 16)
          ≤ Real.exp ((r : ℝ) * η / 16 - κ * (R : ℝ)) * Real.exp (-(r : ℝ) * η / 16) :=
            mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = Real.exp (-κ * (R : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hlogD : Real.log (D : ℝ) ≤ κ * (R : ℝ) / 8 := by
    have h1 := (le_max_right _ _).trans ((le_max_right _ _).trans hR_ge)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ / 8)
    have hid : κ / 8 * ((8 / κ) * Real.log (D : ℝ)) = Real.log (D : ℝ) := by
      field_simp [hκ_pos.ne']
    linarith
  exact ⟨four_le_localScaleR η d, localScaleR_add_three_le_localScaler η d, hC_bd, hDr_bd, hlogD⟩

/-- Asymptotic logarithmic upper bounds for `localScaleR` and `localScaler`. -/
lemma localScales_log_bounds {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ C_R C_r : ℝ, 0 < C_R ∧ 0 < C_r ∧
      ∀ d : ℝ, localThresholdD η ≤ d →
        (localScaleR η d : ℝ) ≤ C_R * Real.log d ∧
        (localScaler η d : ℝ) ≤ C_r * (Real.log d) ^ 2 := by
  let A : ℝ := Real.log (1024 * η ^ (-3 : ℝ)) + 20 / η + 4
  let C_R : ℝ := 5 + (32 / η) * A + 512 / η
  let C_r : ℝ := C_R + 4 + (16 / η) * (2 * C_R + (η / 32) * C_R + A)
  have hη3_gt1 : 1 < η ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη₀.le, Real.rpow_natCast]
    exact one_lt_inv₀ (pow_pos hη₀ 3) |>.mpr (pow_lt_one₀ hη₀.le hη₁ (by norm_num))
  have hA_pos : 0 < A := by
    have : 0 < Real.log (1024 * η ^ (-3 : ℝ)) := Real.log_pos (by linarith)
    dsimp only [A]; positivity
  have hCR_pos : 0 < C_R := by dsimp only [C_R]; positivity
  have hCr_pos : 0 < C_r := by dsimp only [C_r]; positivity
  refine ⟨C_R, C_r, hCR_pos, hCr_pos, fun d hd ↦ ?_⟩
  let D := erCutoffD η d
  let C := localConstC η D
  let R := localScaleR η d
  obtain ⟨_, _, hD2, hD2d, _⟩ := erCutoffD_bounds_of_threshold hη₀ hη₁ hd
  have hd_gt_2000 : 2000 < d := by
    have hd2 : 2000 * (32 / η) ^ 2 + 2 ≤ d :=
      (le_max_right _ _).trans (localThresholdD_def η ▸ hd)
    have h32 : 1 < (32 / η) ^ 2 := by
      have : 1 < 32 / η := by rw [lt_div_iff₀ hη₀]; linarith
      nlinarith
    linarith
  have h1_le_logd : 1 ≤ Real.log d :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_d9.trans (by linarith)).le
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlogD_le : Real.log (D : ℝ) ≤ 2 * Real.log d := by
    have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ d)
    calc Real.log (D : ℝ) ≤ Real.log (2 * d) := Real.log_le_log hD_pos hD2d
      _ = Real.log 2 + Real.log d := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log d := by linarith
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
  have hlog2C_le : Real.log (2 * C) ≤ A * Real.log d := by
    have hmul : 2 * C = (1024 * η ^ (-3 : ℝ)) * Real.exp (20 / η) * (D : ℝ) ^ 2 := by
      dsimp only [C]; rw [localConstC_def]; ring
    rw [hmul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    push_cast
    have hpos_l : 0 < Real.log (1024 * η ^ (-3 : ℝ)) := Real.log_pos (by linarith)
    have h12 : Real.log (1024 * η ^ (-3 : ℝ)) + 20 / η ≤
        (Real.log (1024 * η ^ (-3 : ℝ)) + 20 / η) * Real.log d :=
      le_mul_of_one_le_right (by positivity) h1_le_logd
    dsimp only [A]; linarith
  have hlog2C_nn : 0 ≤ Real.log (2 * C) := by
    refine Real.log_nonneg ?_
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    have h13 : 1 ≤ (1024 * η ^ (-3 : ℝ)) * Real.exp (20 / η) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
    have h14 := one_le_mul_of_one_le_of_one_le h13 (one_le_pow₀ hD1 (n := 2))
    dsimp only [C]; rw [localConstC_def]; linarith
  have ht1 : 0 ≤ (32 / η) * Real.log (2 * C) := mul_nonneg (by positivity) hlog2C_nn
  have ht2 : 0 ≤ (256 / η) * Real.log (D : ℝ) := mul_nonneg (by positivity) hlogD_nn
  have h8k : 8 / localKappa η = 256 / η := by rw [localKappa_def]; ring
  have hR_le : (R : ℝ) ≤ C_R * Real.log d := by
    have hlt := Nat.ceil_lt_add_one (by rw [h8k] at *; positivity :
      0 ≤ max 4 (max ((32 / η) * Real.log (2 * C)) ((8 / localKappa η) * Real.log (D : ℝ))))
    have hmax : max 4 (max ((32 / η) * Real.log (2 * C))
        ((8 / localKappa η) * Real.log (D : ℝ))) ≤
        4 + (32 / η) * Real.log (2 * C) + (256 / η) * Real.log (D : ℝ) := by
      rw [h8k]; exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hR1 : (R : ℝ) ≤ 5 + (32 / η) * Real.log (2 * C) + (256 / η) * Real.log (D : ℝ) := by
      dsimp only [R]; rw [localScaleR_def]; linarith
    calc (R : ℝ) ≤ 5 + (32 / η) * Real.log (2 * C) + (256 / η) * Real.log (D : ℝ) := hR1
      _ ≤ 5 * Real.log d + (32 / η) * (A * Real.log d) + (256 / η) * (2 * Real.log d) := by
          gcongr; linarith
      _ = C_R * Real.log d := by dsimp only [C_R]; ring
  have hlogd_le_sq : Real.log d ≤ (Real.log d) ^ 2 :=
    by rw [sq]; exact le_mul_of_one_le_right (by positivity) h1_le_logd
  have h1_le_sq : 1 ≤ (Real.log d) ^ 2 := h1_le_logd.trans hlogd_le_sq
  have hr_le : (localScaler η d : ℝ) ≤ C_r * (Real.log d) ^ 2 := by
    have hS_nn : 0 ≤ (16 * (R : ℝ) * Real.log (D : ℝ) + 16 * localKappa η * (R : ℝ) +
        16 * Real.log (2 * C)) / η := by have := (localKappa_pos hη₀).le; positivity
    have hlt := Nat.ceil_lt_add_one ((le_max_right _ _).trans' hS_nn :
      0 ≤ max ((R : ℝ) + 3) ((16 * (R : ℝ) * Real.log (D : ℝ) +
        16 * localKappa η * (R : ℝ) + 16 * Real.log (2 * C)) / η))
    have hmax : max ((R : ℝ) + 3) ((16 * (R : ℝ) * Real.log (D : ℝ) +
        16 * localKappa η * (R : ℝ) + 16 * Real.log (2 * C)) / η) ≤
        ((R : ℝ) + 3) + (16 / η) * ((R : ℝ) * Real.log (D : ℝ) +
          localKappa η * (R : ℝ) + Real.log (2 * C)) := by
      have hterm_nn : 0 ≤ (16 / η) * ((R : ℝ) * Real.log (D : ℝ) +
          localKappa η * (R : ℝ) + Real.log (2 * C)) := by
        have := (localKappa_pos hη₀).le; positivity
      refine max_le (le_add_of_nonneg_right hterm_nn) ?_
      rw [show (16 * (R : ℝ) * Real.log (D : ℝ) + 16 * localKappa η * (R : ℝ) +
        16 * Real.log (2 * C)) / η = (16 / η) * ((R : ℝ) * Real.log (D : ℝ) +
          localKappa η * (R : ℝ) + Real.log (2 * C)) by ring]
      exact le_add_of_nonneg_left (by positivity)
    have htR : (R : ℝ) ≤ C_R * (Real.log d) ^ 2 :=
      hR_le.trans (mul_le_mul_of_nonneg_left hlogd_le_sq hCR_pos.le)
    have hterm2 : (R : ℝ) * Real.log (D : ℝ) ≤ 2 * C_R * (Real.log d) ^ 2 :=
      (mul_le_mul hR_le hlogD_le hlogD_nn (by positivity)).trans_eq (by ring)
    have hterm3 : localKappa η * (R : ℝ) ≤ (η / 32) * C_R * (Real.log d) ^ 2 := by
      rw [localKappa_def]; exact (mul_le_mul_of_nonneg_left htR (by positivity)).trans_eq (by ring)
    have hterm4 : Real.log (2 * C) ≤ A * (Real.log d) ^ 2 :=
      hlog2C_le.trans (mul_le_mul_of_nonneg_left hlogd_le_sq hA_pos.le)
    have hr1 : (localScaler η d : ℝ) ≤ ((R : ℝ) + 4) + (16 / η) *
        ((R : ℝ) * Real.log (D : ℝ) + localKappa η * (R : ℝ) + Real.log (2 * C)) := by
      rw [localScaler_def]; dsimp only [R, D, C]; linarith
    have h4 : (4 : ℝ) ≤ 4 * (Real.log d) ^ 2 := by linarith
    have hsum : (R : ℝ) * Real.log (D : ℝ) + localKappa η * (R : ℝ) + Real.log (2 * C) ≤
        (2 * C_R + (η / 32) * C_R + A) * (Real.log d) ^ 2 := by linarith
    calc (localScaler η d : ℝ)
        ≤ ((R : ℝ) + 4) + (16 / η) *
            ((R : ℝ) * Real.log (D : ℝ) + localKappa η * (R : ℝ) + Real.log (2 * C)) := hr1
      _ ≤ (C_R * (Real.log d) ^ 2 + 4 * (Real.log d) ^ 2) +
            (16 / η) * ((2 * C_R + (η / 32) * C_R + A) * (Real.log d) ^ 2) :=
          add_le_add (add_le_add htR h4) (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = C_r * (Real.log d) ^ 2 := by dsimp only [C_r]; ring
  exact ⟨hR_le, hr_le⟩

/-- Parameter inequality (`eq:local-decay-parameter`):
`4 R exp(-κ R) ρ^{-R} H_{D^R} ≤ 1`. -/
theorem local_decay_parameter_le {η d : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hd : localThresholdD η ≤ d) :
    let D := erCutoffD η d
    let R := localScaleR η d
    let κ := localKappa η
    let ρ := localRho η
    4 * (R : ℝ) * Real.exp (-κ * (R : ℝ)) * ρ ^ (-(R : ℝ)) * harmonicReal (D ^ R) ≤ 1 := by
  intro D R κ ρ
  obtain ⟨_, _, hD2, _, hD_sq⟩ := erCutoffD_bounds_of_threshold hη₀ hη₁ hd
  obtain ⟨hR4, _, _, _, hlogD⟩ := localScaleR_bounds hη₀ hη₁ hd
  have hκ_pos : 0 < κ := localKappa_pos hη₀
  have hκ_lt1 : κ < 1 := by rw [show κ = η / 32 from localKappa_def η]; linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hrho_eq : ρ ^ (-(R : ℝ)) = Real.exp (κ * (R : ℝ) / 2) := by
    dsimp only [ρ]; rw [localRho_def, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  have hexp_split : Real.exp (-κ * (R : ℝ)) * ρ ^ (-(R : ℝ)) =
      Real.exp (-κ * (R : ℝ) / 4) * Real.exp (-κ * (R : ℝ) / 4) := by
    rw [hrho_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hH_le : harmonicReal (D ^ R) ≤ 2 * (R : ℝ) * Real.log (D : ℝ) := by
    have h1 := harmonicReal_le_one_add_log (D ^ R)
    have hlog_pow : Real.log ((D ^ R : ℕ) : ℝ) = (R : ℝ) * Real.log (D : ℝ) := by
      push_cast; rw [Real.log_pow]
    have hlogD_ge : Real.log 2 ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hD2)
    have hR_logD : 1 ≤ (R : ℝ) * Real.log (D : ℝ) := by
      have : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
      nlinarith [Real.log_two_gt_d9]
    linarith
  have h4RH : 4 * (R : ℝ) * harmonicReal (D ^ R) ≤ κ * (R : ℝ) ^ 3 := by
    calc 4 * (R : ℝ) * harmonicReal (D ^ R)
        ≤ 4 * (R : ℝ) * (2 * (R : ℝ) * Real.log (D : ℝ)) := by gcongr
      _ = 8 * (R : ℝ) ^ 2 * Real.log (D : ℝ) := by ring
      _ ≤ 8 * (R : ℝ) ^ 2 * (κ * (R : ℝ) / 8) := by gcongr
      _ = κ * (R : ℝ) ^ 3 := by ring
  have hexp1 : Real.exp (-κ * (R : ℝ) / 4) ≤ 384 / (κ * (R : ℝ)) ^ 3 := by
    set x : ℝ := κ * (R : ℝ) / 4
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x) 4
    have hexp4 : ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]
    have hx3' : (κ * (R : ℝ)) ^ 3 / 384 ≤ Real.exp x := by
      rw [hexp4] at hsum; nlinarith [sq_nonneg x, show x ^ 3 / 6 = (κ * (R : ℝ)) ^ 3 / 384 by
        dsimp only [x]; ring]
    rw [show -κ * (R : ℝ) / 4 = -x by dsimp only [x]; ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by positivity) (by rw [inv_div]; exact hx3')
  have hexp2 : Real.exp (-κ * (R : ℝ) / 4) ≤ 1 / (D : ℝ) ^ 2 := by
    have h2 : Real.log ((D : ℝ) ^ 2) ≤ κ * (R : ℝ) / 4 := by rw [Real.log_pow]; push_cast; linarith
    rw [show -κ * (R : ℝ) / 4 = -(κ * (R : ℝ) / 4) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) ((Real.log_le_iff_le_exp (by positivity)).mp h2)
  have hcomb : (κ * (R : ℝ) ^ 3) * (384 / (κ * (R : ℝ)) ^ 3) * (1 / (D : ℝ) ^ 2) ≤ 1 := by
    rw [show (κ * (R : ℝ) ^ 3) * (384 / (κ * (R : ℝ)) ^ 3) = 384 / κ ^ 2 by
      field_simp [hκ_pos.ne', hR_pos.ne']]
    have h384 : 384 / κ ^ 2 ≤ 1536 / κ ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hκ_pos 2) (pow_pos hκ_pos 3)]; nlinarith [sq_nonneg κ]
    exact ((div_le_one (pow_pos hD_pos 2)).mpr (h384.trans hD_sq)).trans_eq' (by ring)
  calc 4 * (R : ℝ) * Real.exp (-κ * (R : ℝ)) * ρ ^ (-(R : ℝ)) * harmonicReal (D ^ R)
      = (4 * (R : ℝ) * harmonicReal (D ^ R)) * Real.exp (-κ * (R : ℝ) / 4) *
          Real.exp (-κ * (R : ℝ) / 4) := by rw [mul_assoc (4 * (R : ℝ)), hexp_split]; ring
    _ ≤ (κ * (R : ℝ) ^ 3) * (384 / (κ * (R : ℝ)) ^ 3) * (1 / (D : ℝ) ^ 2) := by gcongr
    _ ≤ 1 := hcomb

/-- Membership in an induced closed ball implies membership in the ambient closed ball. -/
lemma mem_closedBall_of_mem_induce {V : Type*} [Fintype V]
    {G : SimpleGraph V} {U : Set V} [Fintype U] {v x : U} {r : ℕ}
    (hx : x ∈ closedBall (G.induce U) v r) : x.1 ∈ closedBall G v.1 r := by
  obtain ⟨hreach, hdist⟩ := mem_closedBall.mp hx
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  refine mem_closedBall.mpr ⟨⟨p.map (Embedding.induce U).toHom⟩,
    (SimpleGraph.dist_le (p.map (Embedding.induce U).toHom)).trans ?_⟩
  rw [Walk.length_map, hp]; exact hdist

/-- Sub-instance restriction of a tree closed ball remains a tree. -/
lemma isTree_induce_closedBall_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} {U : Set V} [Fintype U] (v : U) (r : ℕ)
    (hT : (G.induce (closedBall G v.1 r : Set V)).IsTree) :
    ((G.induce U).induce (closedBall (G.induce U) v r : Set U)).IsTree := by
  classical
  let GU := G.induce U
  let B := closedBall GU v r
  have : Nonempty (B : Set U) := ⟨⟨v, mem_closedBall_self GU v r⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have hreach : ∀ c : (B : Set U),
        (GU.induce (B : Set U)).Reachable ⟨v, mem_closedBall_self GU v r⟩ c := fun c ↦ by
      obtain ⟨hc_r, hc_d⟩ := mem_closedBall.mp c.2
      obtain ⟨p, hp⟩ := hc_r.exists_walk_length_eq_dist
      exact ⟨p.induce (B : Set U) fun z hz ↦ mem_closedBall.mpr ⟨⟨p.takeUntil z hz⟩,
        (SimpleGraph.dist_le _).trans ((Walk.length_takeUntil_le_length p hz).trans
          (hp ▸ hc_d))⟩⟩
    exact (hreach a).symm.trans (hreach b)
  · let f : GU.induce (B : Set U) →g G.induce (closedBall G v.1 r : Set V) :=
      ⟨fun x ↦ ⟨x.1.1, mem_closedBall_of_mem_induce x.2⟩, fun h ↦ h⟩
    exact hT.isAcyclic.comap f fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : ↑(closedBall G v.1 r) ↦ z.1) h))

/-- Extended distance from the ball center is preserved in the induced ball. -/
lemma edist_induce_closedBall_sub {V : Type*} {G : SimpleGraph V}
    {U : Set V} [Fintype U] {v : U} {r : ℕ}
    (hTB : ((G.induce U).induce (closedBall (G.induce U) v r : Set U)).IsTree)
    (x : (closedBall (G.induce U) v r : Set U)) :
    ((G.induce U).induce (closedBall (G.induce U) v r : Set U)).edist
      ⟨v, mem_closedBall_self (G.induce U) v r⟩ x = (G.induce U).edist v x.1 := by
  classical
  let GU := G.induce U
  let B := closedBall GU v r
  let TB := GU.induce (B : Set U)
  let v₀ : (B : Set U) := ⟨v, mem_closedBall_self GU v r⟩
  obtain ⟨hx_r, hx_d⟩ := mem_closedBall.mp x.2
  have h1 : GU.edist v x.1 ≤ TB.edist v₀ x := by
    let pT := treePath hTB v₀ x
    rw [edist_eq_length_of_isPath hTB (treePath_isPath hTB v₀ x)]
    exact (SimpleGraph.edist_le (pT.map (Embedding.induce (B : Set U)).toHom)).trans_eq
      (congrArg ((↑) : ℕ → ℕ∞) (Walk.length_map _ _))
  have h2 : TB.edist v₀ x ≤ GU.edist v x.1 := by
    obtain ⟨p, hp⟩ := hx_r.exists_walk_length_eq_dist
    let p_ind := p.induce (B : Set U) fun z hz ↦ mem_closedBall.mpr ⟨⟨p.takeUntil z hz⟩,
      (SimpleGraph.dist_le _).trans ((Walk.length_takeUntil_le_length p hz).trans (hp ▸ hx_d))⟩
    have hlen : p_ind.length = GU.dist v x.1 := by
      have hm := Walk.length_map (Embedding.induce (B : Set U)).toHom p_ind
      rw [Walk.map_induce] at hm; exact hm.symm.trans hp
    exact (SimpleGraph.edist_le p_ind).trans_eq (by rw [hlen, hx_r.coe_dist_eq_edist])
  exact le_antisymm h2 h1

/-- Greedy outward recoloring on `B(v, R - 1)` when `q - D ≥ 3` and `R ≥ 2`. -/
lemma exists_properListColoring_replace_ball_pin {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q D R r : ℕ} (hR : 2 ≤ R) (hRr : R - 1 ≤ r)
    (hqD : 3 ≤ q - D) (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hdeg : ∀ x ∈ closedBall G v.1 r, G.degree x ≤ D)
    {f : Φ.verts → Fin q}
    (hf : IsProperListColoring (G.induce (Φ.verts : Set V)) Φ.lists f)
    {a : Fin q} (ha : a ∈ Φ.lists v) :
    ∃ f' : Φ.verts → Fin q,
      IsProperListColoring (G.induce (Φ.verts : Set V)) Φ.lists f' ∧
      f' v = a ∧
      ∀ z : Φ.verts, z ∉ closedBall (G.induce (Φ.verts : Set V)) v (R - 1) → f' z = f z := by
  classical
  let GΦ := G.induce (Φ.verts : Set V)
  let B := closedBall GΦ v (R - 1)
  let H := GΦ.induce (B : Set Φ.verts)
  let L_in : ↥(B : Set Φ.verts) → Finset (Fin q) := fun x ↦
    (Φ.lists x.1).filter fun c ↦ ∀ y : Φ.verts, y ∉ B → GΦ.Adj x.1 y → f y ≠ c
  have hvB : v ∈ B := mem_closedBall_self GΦ v (R - 1)
  have hLv : L_in ⟨v, hvB⟩ = Φ.lists v := by
    ext c; simp only [L_in, Finset.mem_filter, B]
    refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, fun y hy hadj _ ↦ hy ?_⟩⟩
    change GΦ.Adj v y at hadj
    have hd1 : GΦ.dist v y = 1 := dist_eq_one_iff_adj.mpr hadj
    exact mem_closedBall.mpr ⟨hadj.reachable, by omega⟩
  have hL_deg : ∀ x : ↥(B : Set Φ.verts), H.degree x < (L_in x).card := fun x ↦ by
    have hxG : G.degree x.1.1 ≤ D :=
      hdeg x.1.1 (mem_closedBall_of_mem_induce (closedBall_mono GΦ v hRr x.2))
    have hslack : GΦ.degree x.1 + 3 ≤ (Φ.lists x.1).card := by
      have := Φ.slack x.1; dsimp only [GΦ]; omega
    have hdeg_eq : H.degree x = (GΦ.neighborFinset x.1 ∩ B).card := by
      convert degree_induce_eq_card_neighborFinset_inter GΦ B x
    have hdeg_split : H.degree x + (GΦ.neighborFinset x.1 \ B).card = GΦ.degree x.1 := by
      rw [hdeg_eq, Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : Φ.lists x.1 \ L_in x ⊆ (GΦ.neighborFinset x.1 \ B).image f := fun c hc ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter] at hc; push Not at hc
      obtain ⟨y, hyB, hadj, hfy⟩ := hc.2 hc.1
      exact Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr
        ⟨(GΦ.mem_neighborFinset _ _).mpr hadj, hyB⟩, hfy⟩
    have hforb : (Φ.lists x.1 \ L_in x).card ≤ (GΦ.neighborFinset x.1 \ B).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hpart : (L_in x).card + (Φ.lists x.1 \ L_in x).card = (Φ.lists x.1).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      have hc := Finset.card_le_card (Finset.filter_subset
        (fun c ↦ ∀ y : Φ.verts, y ∉ B → GΦ.Adj x.1 y → f y ≠ c) (Φ.lists x.1))
      dsimp only [L_in]; omega
    omega
  obtain ⟨g, hg, hgv⟩ := exists_properListColoring_pin_single_of_degree_lt H L_in ⟨v, hvB⟩
    (hLv ▸ ha) (fun x _ ↦ hL_deg x)
  rw [mem_properListColorings, isProperListColoring_iff] at hg
  refine ⟨fun z ↦ if hz : z ∈ B then g ⟨z, hz⟩ else f z, ⟨fun z ↦ ?_, fun u w huw ↦ ?_⟩,
    by simp [hvB, hgv], fun z hz ↦ dite_eq_right fun h ↦ absurd h hz⟩
  · by_cases hz : z ∈ B
    · simp only [hz, ↓reduceDIte]; exact (Finset.mem_filter.mp (hg.1 ⟨z, hz⟩)).1
    · simp only [hz, ↓reduceDIte]; exact hf.1 z
  · by_cases hu : u ∈ B <;> by_cases hw : w ∈ B
    · simp only [hu, hw, ↓reduceDIte]; exact hg.2 ⟨u, hu⟩ ⟨w, hw⟩ huw
    · simp only [hu, hw, ↓reduceDIte]
      exact ((Finset.mem_filter.mp (hg.1 ⟨u, hu⟩)).2 w hw huw).symm
    · simp only [hu, hw, ↓reduceDIte]
      exact (Finset.mem_filter.mp (hg.1 ⟨w, hw⟩)).2 u hu huw.symm
    · simp only [hu, hw, ↓reduceDIte]; exact hf.2 u w huw

/-- Every feasible conditional single-site marginal is a probability distribution. -/
lemma isProbDist_listColoringMarginal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) (hNe : (pinExtensions G L Λ π).Nonempty) (v : V) :
    IsProbDist (listColoringMarginal G L Λ π v) := by
  refine ⟨fun c ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp_rw [listColoringMarginal_eq_div, ← Finset.sum_div]
  have hsum : (∑ c : Fin q, ((pinExtensions G L Λ π).filter fun f ↦ f v = c).card) =
      (pinExtensions G L Λ π).card := by
    simpa [Finset.mem_univ] using (Finset.card_eq_sum_card_fiberwise
      (f := fun f : V → Fin q ↦ f v) (s := pinExtensions G L Λ π)
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [← Nat.cast_sum, hsum, div_self (Nat.cast_pos.mpr (Finset.card_pos.mpr hNe)).ne']

private lemma local_ball_boundary_marginal_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q r : ℕ} (hr : 1 ≤ r)
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    {Λ₁ : Finset Φ.verts} {π₁ : Λ₁ → Fin q}
    (hsph : sphereFinset (G.induce (Φ.verts : Set V)) v r ⊆ Λ₁)
    (hπ₁ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ₁ π₁)
    {u : Φ.verts} (huB : u ∈ closedBall (G.induce (Φ.verts : Set V)) v (r - 1))
    (huΛ₁ : u ∉ Λ₁) (c : Fin q) :
    let GΦ := G.induce (Φ.verts : Set V)
    let B : Set Φ.verts := (closedBall GΦ v r : Set Φ.verts)
    let TΦ := GΦ.induce B
    let Λ₁_T : Finset B := Finset.univ.filter fun x : B ↦ x.1 ∈ Λ₁
    let π₁_T : Λ₁_T → Fin q := fun x ↦ π₁ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    let huBr : u ∈ B := closedBall_mono GΦ v (Nat.sub_le r 1) huB
    IsFeasiblePinning TΦ (fun x ↦ Φ.lists x.1) Λ₁_T π₁_T ∧
      listColoringMarginal GΦ Φ.lists Λ₁ π₁ u c =
        listColoringMarginal TΦ (fun x ↦ Φ.lists x.1) Λ₁_T π₁_T ⟨u, huBr⟩ c := by
  classical
  intro GΦ B TΦ Λ₁_T π₁_T huBr
  have ⟨f, hf, hfπ⟩ := hπ₁
  have hπ₁_T : IsFeasiblePinning TΦ (fun x ↦ Φ.lists x.1) Λ₁_T π₁_T :=
    ⟨fun x ↦ f x.1, ⟨fun x ↦ hf.1 x.1, fun _ _ h ↦ hf.2 _ _ h⟩,
      fun x ↦ hfπ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩⟩
  refine ⟨hπ₁_T, ?_⟩
  have hu_T : (⟨u, huBr⟩ : B) ∉ Λ₁_T := fun h ↦ huΛ₁ (Finset.mem_filter.mp h).2
  rw [listColoringMarginal_eq_induce hπ₁ huΛ₁ c, listColoringMarginal_eq_induce hπ₁_T hu_T c]
  let H := GΦ.induce {x : Φ.verts | x ∉ Λ₁}
  let L_H : {x : Φ.verts | x ∉ Λ₁} → Finset (Fin q) :=
    fun x ↦ effectiveList GΦ Φ.lists Λ₁ π₁ x.1
  let H_T := TΦ.induce {x : B | x ∉ Λ₁_T}
  let L_HT : {x : B | x ∉ Λ₁_T} → Finset (Fin q) :=
    fun x ↦ effectiveList TΦ (fun z ↦ Φ.lists z.1) Λ₁_T π₁_T x.1
  let C : Set {x : Φ.verts | x ∉ Λ₁} := {y | y.1 ∈ closedBall GΦ v (r - 1)}
  let C_T : Set {x : B | x ∉ Λ₁_T} := {y | y.1.1 ∈ closedBall GΦ v (r - 1)}
  have hadj_ball : ∀ (x y : Φ.verts), x ∈ closedBall GΦ v (r - 1) → GΦ.Adj x y →
      y ∈ closedBall GΦ v r := fun x y hx hadj ↦ by
    obtain ⟨hxr, hxd⟩ := mem_closedBall.mp hx
    obtain ⟨p, hp⟩ := hxr.exists_walk_length_eq_dist
    have hlen : (p.concat hadj).length ≤ r := by rw [Walk.length_concat, hp]; omega
    exact mem_closedBall.mpr ⟨⟨p.concat hadj⟩, (SimpleGraph.dist_le _).trans hlen⟩
  have hstep : ∀ (x y : Φ.verts), x ∈ closedBall GΦ v (r - 1) → y ∉ Λ₁ → GΦ.Adj x y →
      y ∈ closedBall GΦ v (r - 1) := fun x y hx hy hadj ↦ by
    obtain ⟨hyr, hyd⟩ := mem_closedBall.mp (hadj_ball x y hx hadj)
    have hne : GΦ.dist v y ≠ r := fun h ↦
      hy (hsph (mem_sphereFinset_iff.mpr (by rw [← hyr.coe_dist_eq_edist, h])))
    exact mem_closedBall.mpr ⟨hyr, by omega⟩
  have hC_closed : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C := fun x hx y hxy ↦ hstep x.1 y.1 hx y.2 hxy
  have hCT_closed : ∀ x ∈ C_T, ∀ y, H_T.Adj x y → y ∈ C_T := fun x hx y hxy ↦
    hstep x.1.1 y.1.1 hx (fun h ↦ y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hxy
  have ⟨fT, hfT, hfTπ⟩ := hπ₁_T
  have hNeH : (properListColorings H L_H).Nonempty := ⟨_, restrict_mem_effectiveList hf hfπ⟩
  have hNeHT : (properListColorings H_T L_HT).Nonempty := ⟨_, restrict_mem_effectiveList hfT hfTπ⟩
  change unpinnedMarginal H L_H ⟨u, huΛ₁⟩ c = unpinnedMarginal H_T L_HT ⟨⟨u, huBr⟩, hu_T⟩ c
  rw [unpinnedMarginal_component_eq hNeH C hC_closed (v := ⟨u, huΛ₁⟩) huB c,
    unpinnedMarginal_component_eq hNeHT C_T hCT_closed (v := ⟨⟨u, huBr⟩, hu_T⟩) huB c]
  let e : H.induce C ≃g H_T.induce C_T :=
    { toFun := fun x ↦ ⟨⟨⟨x.1.1, closedBall_mono GΦ v (Nat.sub_le r 1) x.2⟩,
        fun h ↦ x.1.2 (Finset.mem_filter.mp h).2⟩, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1.1, fun h ↦ x.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩,
        x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have heff : ∀ x : C, L_H x.1 = L_HT (e x).1 := fun x ↦ by
    ext a; simp only [L_H, L_HT, mem_effectiveList_iff]; refine and_congr Iff.rfl ⟨fun h z hz ↦ ?_,
      fun h z hz ↦ ?_⟩
    · exact h ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩ hz
    · have hzB : z.1 ∈ B := hadj_ball x.1.1 z.1 x.2 hz
      exact h ⟨⟨z.1, hzB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩ hz
  rw [show (fun x : C ↦ L_H x.1) = (fun x ↦ L_HT (e x).1) from funext heff]
  exact unpinnedMarginal_iso e (fun x ↦ L_HT x.1) ⟨⟨u, huΛ₁⟩, huB⟩ c

/-- Markov spatial restriction of single-site marginals inside a closed ball. -/
lemma local_ball_marginal_restrict {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q r : ℕ} (hr : 1 ≤ r)
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    {Λ₁ : Finset Φ.verts} {π₁ : Λ₁ → Fin q}
    (hsph : sphereFinset (G.induce (Φ.verts : Set V)) v r ⊆ Λ₁)
    (hπ₁ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ₁ π₁)
    {Λ_T : Finset (closedBall (G.induce (Φ.verts : Set V)) v r : Set Φ.verts)}
    (π_T : Λ_T → Fin q)
    (hdom : ∀ z : (closedBall (G.induce (Φ.verts : Set V)) v r : Set Φ.verts),
      z.1 ∈ Λ₁ ↔ z ∈ Λ_T)
    (hval : ∀ z : Λ_T, π_T z = π₁ ⟨z.1.1, (hdom z.1).mpr z.2⟩)
    {u : Φ.verts} (huB : u ∈ closedBall (G.induce (Φ.verts : Set V)) v (r - 1))
    (huΛ₁ : u ∉ Λ₁) :
    let GΦ := G.induce (Φ.verts : Set V)
    let TΦ := GΦ.induce (closedBall GΦ v r : Set Φ.verts)
    let huBr : u ∈ (closedBall GΦ v r : Set Φ.verts) :=
      closedBall_mono GΦ v (Nat.sub_le r 1) huB
    IsFeasiblePinning TΦ (fun x ↦ Φ.lists x.1) Λ_T π_T ∧
      listColoringMarginal GΦ Φ.lists Λ₁ π₁ u =
        listColoringMarginal TΦ (fun x ↦ Φ.lists x.1) Λ_T π_T ⟨u, huBr⟩ := by
  classical
  intro GΦ TΦ huBr
  let B : Set Φ.verts := (closedBall GΦ v r : Set Φ.verts)
  let Λ₁_T : Finset B := Finset.univ.filter fun x : B ↦ x.1 ∈ Λ₁
  let π₁_T : Λ₁_T → Fin q := fun x ↦ π₁ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
  have h12 : ∀ z : Λ₁_T, ∃ hz : z.1 ∈ Λ_T, π₁_T z = π_T ⟨z.1, hz⟩ := fun z ↦
    ⟨(hdom z.1).mp (Finset.mem_filter.mp z.2).2,
      (hval ⟨z.1, (hdom z.1).mp (Finset.mem_filter.mp z.2).2⟩).symm⟩
  have h21 : ∀ z : Λ_T, ∃ hz : z.1 ∈ Λ₁_T, π_T z = π₁_T ⟨z.1, hz⟩ := fun z ↦
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdom z.1).mpr z.2⟩, hval z⟩
  have hcongr := pinExtensions_congr TΦ (fun x ↦ Φ.lists x.1) π₁_T π_T h12 h21
  have ⟨f₀, _, _⟩ := hπ₁
  have hb := fun c ↦ local_ball_boundary_marginal_eq hr Φ v hsph hπ₁ huB huΛ₁ c
  have hpin_T : IsFeasiblePinning TΦ (fun x ↦ Φ.lists x.1) Λ_T π_T :=
    (isFeasiblePinning_iff_nonempty_pinExtensions _ _ _ _).mpr
      (hcongr ▸ (isFeasiblePinning_iff_nonempty_pinExtensions _ _ _ _).mp (hb (f₀ v)).1)
  refine ⟨hpin_T, funext fun c ↦ (hb c).2.trans ?_⟩
  exact congrFun (listColoringMarginal_congr TΦ (fun x ↦ Φ.lists x.1) π₁_T π_T h12 h21 ⟨u, huBr⟩) c

private lemma pinExtensions_fiber_disjoint {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    {Λ S : Finset W} (hdisj : Disjoint Λ S) (π : Λ → Fin q) (σ : S → Fin q) :
    (pinExtensions G L Λ π).filter (fun f ↦ (fun z : S ↦ f z.1) = σ) =
      pinExtensions G L (Λ ∪ S) (mergePin Λ S π σ) := by
  ext f; simp only [Finset.mem_filter, pinExtensions_eq_filter]
  refine ⟨fun ⟨⟨hf, h1⟩, h2⟩ ↦ ⟨hf, fun z ↦ ?_⟩,
    fun ⟨hf, h⟩ ↦ ⟨⟨hf, fun z ↦ ?_⟩, funext fun z ↦ ?_⟩⟩
  · by_cases hz : z.1 ∈ Λ
    · rw [mergePin_apply_mem Λ S π σ z.2 hz]; exact h1 ⟨z.1, hz⟩
    · rw [mergePin_apply_not_mem Λ S π σ z.2 hz]
      exact congrFun h2 ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
  · have hzu := Finset.mem_union_left S z.2
    simpa [mergePin_apply_mem Λ S π σ hzu z.2] using h ⟨z.1, hzu⟩
  · have hzu := Finset.mem_union_right Λ z.2
    have hzΛ : z.1 ∉ Λ := Finset.disjoint_right.mp hdisj z.2
    simpa [mergePin_apply_not_mem Λ S π σ hzu hzΛ] using h ⟨z.1, hzu⟩

private lemma pinExtensions_insert_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    {Λ : Finset W} {v : W} (hv : v ∉ Λ) (π : Λ → Fin q) (x : Fin q) :
    (pinExtensions G L Λ π).filter (fun f ↦ f v = x) =
      pinExtensions G L (insert v Λ) (insertPin Λ π v x) := by
  ext f; simp only [Finset.mem_filter, pinExtensions_eq_filter]
  refine ⟨fun ⟨⟨hf, h1⟩, h2⟩ ↦ ⟨hf, fun ⟨z, hz⟩ ↦ ?_⟩, fun ⟨hf, h⟩ ↦ ⟨⟨hf, fun z ↦ ?_⟩, ?_⟩⟩
  · by_cases hzv : z = v
    · subst hzv; rw [insertPin_apply_self, h2]
    · rw [insertPin_apply_ne Λ π v x hz hzv]
      exact h1 ⟨z, (Finset.mem_insert.mp hz).resolve_left hzv⟩
  · have hzi : z.1 ∈ insert v Λ := Finset.mem_insert.mpr (Or.inr z.2)
    have hne : z.1 ≠ v := fun h ↦ hv (h ▸ z.2)
    simpa [insertPin_apply_ne Λ π v x hzi hne] using h ⟨z.1, hzi⟩
  · simpa [insertPin_apply_self] using h ⟨v, Finset.mem_insert_self v Λ⟩

private lemma pinExtensions_sum_card_fiber {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    {Λ S : Finset W} (hdisj : Disjoint Λ S) (π : Λ → Fin q)
    (P : (W → Fin q) → Prop) [DecidablePred P] :
    ∑ σ : S → Fin q,
      ((pinExtensions G L (Λ ∪ S) (mergePin Λ S π σ)).filter P).card =
      ((pinExtensions G L Λ π).filter P).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : W → Fin q ↦ fun z : S ↦ f z.1)
    (s := (pinExtensions G L Λ π).filter P) (t := (Finset.univ : Finset (S → Fin q)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg Finset.card ?_
  rw [← pinExtensions_fiber_disjoint G L hdisj π σ]
  ext f; simp only [Finset.mem_filter]; tauto

/-- Equivalence between spheres in `GΦ` and spheres in the induced ball `TΦ`. -/
lemma local_tid_sphere_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q k r : ℕ} (hk : k ≤ r)
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hTΦ : ((G.induce (Φ.verts : Set V)).induce
      (closedBall (G.induce (Φ.verts : Set V)) v r : Set Φ.verts)).IsTree) :
    let GΦ := G.induce (Φ.verts : Set V)
    let B : Set Φ.verts := (closedBall GΦ v r : Set Φ.verts)
    let TΦ := GΦ.induce B
    let v_T : B := ⟨v, mem_closedBall_self GΦ v r⟩
    (∀ z : Φ.verts, z ∈ sphereFinset GΦ v k → z ∈ B) ∧
      (∀ z : B, z ∈ sphereFinset TΦ v_T k ↔ z.1 ∈ sphereFinset GΦ v k) := by
  intro GΦ B TΦ v_T
  refine ⟨fun z hz ↦ ?_, fun z ↦ ?_⟩
  · have hed := mem_sphereFinset_iff.mp hz
    have hreach : GΦ.Reachable v z := SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    have hdist : GΦ.dist v z = k :=
      Nat.cast_injective (R := ℕ∞) (hreach.coe_dist_eq_edist.trans hed)
    exact mem_closedBall.mpr ⟨hreach, hdist.le.trans hk⟩
  · rw [mem_sphereFinset_iff, mem_sphereFinset_iff]
    exact (congrArg (· = (k : ℕ∞)) (edist_induce_closedBall_sub hTΦ z)).to_iff

private lemma pinExtensions_insert_mergePin {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    {Λ S : Finset W} (v : W) (π : Λ → Fin q) (σ : S → Fin q) (x : Fin q) :
    pinExtensions G L (insert v (Λ ∪ S)) (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x) =
      pinExtensions G L ((insert v Λ) ∪ S) (mergePin (insert v Λ) S (insertPin Λ π v x) σ) := by
  refine pinExtensions_congr G L _ _ (fun ⟨z, hz⟩ ↦ ?_) (fun ⟨z, hz⟩ ↦ ?_)
  · rcases eq_or_ne z v with rfl | hzv
    · refine ⟨Finset.mem_union_left _ (Finset.mem_insert_self z Λ), ?_⟩
      rw [insertPin_apply_self, mergePin_apply_mem _ _ _ _ _ (Finset.mem_insert_self _ _),
        insertPin_apply_self]
    · have hzu := (Finset.mem_insert.mp hz).resolve_left hzv
      by_cases hzΛ : z ∈ Λ
      · have hz2 : z ∈ insert v Λ := Finset.mem_insert.mpr (Or.inr hzΛ)
        refine ⟨Finset.mem_union_left _ hz2, ?_⟩
        rw [insertPin_apply_ne _ _ _ _ hz hzv, mergePin_apply_mem _ _ _ _ hzu hzΛ,
          mergePin_apply_mem _ _ _ _ _ hz2, insertPin_apply_ne _ _ _ _ hz2 hzv]
      · have hzSr := (Finset.mem_union.mp hzu).resolve_left hzΛ
        have hni : z ∉ insert v Λ := fun h ↦ (Finset.mem_insert.mp h).elim hzv hzΛ
        refine ⟨Finset.mem_union_right _ hzSr, ?_⟩
        rw [insertPin_apply_ne _ _ _ _ hz hzv, mergePin_apply_not_mem _ _ _ _ hzu hzΛ,
          mergePin_apply_not_mem _ _ _ _ _ hni]
  · rcases eq_or_ne z v with rfl | hzv
    · refine ⟨Finset.mem_insert_self z _, ?_⟩
      rw [mergePin_apply_mem _ _ _ _ hz (Finset.mem_insert_self _ _),
        insertPin_apply_self, insertPin_apply_self]
    · by_cases hzΛ : z ∈ Λ
      · have hz2 : z ∈ insert v Λ := Finset.mem_insert.mpr (Or.inr hzΛ)
        have hz1 : z ∈ insert v (Λ ∪ S) :=
          Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ hzΛ))
        refine ⟨hz1, ?_⟩
        rw [mergePin_apply_mem _ _ _ _ hz hz2, insertPin_apply_ne _ _ _ _ hz2 hzv,
          insertPin_apply_ne _ _ _ _ hz1 hzv, mergePin_apply_mem _ _ _ _ _ hzΛ]
      · have hni : z ∉ insert v Λ := fun h ↦ (Finset.mem_insert.mp h).elim hzv hzΛ
        have hzSr := (Finset.mem_union.mp hz).resolve_left hni
        have hz1 : z ∈ insert v (Λ ∪ S) :=
          Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ hzSr))
        refine ⟨hz1, ?_⟩
        rw [mergePin_apply_not_mem _ _ _ _ hz hni,
          insertPin_apply_ne _ _ _ _ hz1 hzv, mergePin_apply_not_mem _ _ _ _ _ hzΛ]

/-- Bayes mixture decomposition of conditional marginals over an exterior sphere. -/
lemma listColoringMarginal_insert_mixture {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    {Λ S : Finset W} (hdisj : Disjoint Λ S) {v : W} (hvΛ : v ∉ Λ) (hvS : v ∉ S)
    (π : Λ → Fin q) (hπ : IsFeasiblePinning G L Λ π) (x : Fin q)
    (hx : IsFeasibleColor G L Λ π v x) :
    let ν : (S → Fin q) → ℝ := fun σ ↦
      ((pinExtensions G L (Λ ∪ S) (mergePin Λ S π σ)).card : ℝ) /
      ((pinExtensions G L Λ π).card : ℝ)
    let ν_x : (S → Fin q) → ℝ := fun σ ↦
      ((pinExtensions G L (insert v (Λ ∪ S))
        (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x)).card : ℝ) /
      ((pinExtensions G L (insert v Λ) (insertPin Λ π v x)).card : ℝ)
    (∀ σ, 0 ≤ ν σ) ∧ (∑ σ, ν σ = 1) ∧
    (∀ σ, 0 ≤ ν_x σ) ∧ (∑ σ, ν_x σ = 1) ∧
    0 < listColoringMarginal G L Λ π v x ∧
    (∀ σ, ν σ * listColoringMarginal G L (Λ ∪ S) (mergePin Λ S π σ) v x =
      listColoringMarginal G L Λ π v x * ν_x σ) ∧
    (∀ u c, listColoringMarginal G L (insert v Λ) (insertPin Λ π v x) u c =
      ∑ σ, ν_x σ * listColoringMarginal G L (insert v (Λ ∪ S))
        (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x) u c) := by
  classical
  intro ν ν_x
  have hdisj_ins : Disjoint (insert v Λ) S := Finset.disjoint_insert_left.mpr ⟨hvS, hdisj⟩
  have hv_nUS : v ∉ Λ ∪ S := Finset.notMem_union.mpr ⟨hvΛ, hvS⟩
  have hP₀_pos : (0 : ℝ) < (pinExtensions G L Λ π).card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ((isFeasiblePinning_iff_nonempty_pinExtensions G L Λ π).mp hπ))
  have hNx_pos : (0 : ℝ) < (pinExtensions G L (insert v Λ) (insertPin Λ π v x)).card := by
    obtain ⟨f, hf, hfπ, hfv⟩ := hx
    refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨f, ?_⟩)
    simp only [← pinExtensions_insert_eq G L hvΛ π x, Finset.mem_filter, pinExtensions_eq_filter,
      mem_properListColorings]
    exact ⟨⟨hf, hfπ⟩, hfv⟩
  have hν_sum : ∑ σ : S → Fin q, ν σ = 1 := by
    simp_rw [ν, ← Finset.sum_div]
    have hs := pinExtensions_sum_card_fiber G L hdisj π (fun _ ↦ True)
    simp only [Finset.filter_true] at hs; rw [← Nat.cast_sum, hs, div_self hP₀_pos.ne']
  have hνx_sum : ∑ σ : S → Fin q, ν_x σ = 1 := by
    simp_rw [ν_x, pinExtensions_insert_mergePin, ← Finset.sum_div]
    have hs := pinExtensions_sum_card_fiber G L hdisj_ins (insertPin Λ π v x) (fun _ ↦ True)
    simp only [Finset.filter_true] at hs; rw [← Nat.cast_sum, hs, div_self hNx_pos.ne']
  have hm₀_pos : 0 < listColoringMarginal G L Λ π v x := by
    rw [listColoringMarginal_eq_div, pinExtensions_insert_eq G L hvΛ π x]
    exact div_pos hNx_pos hP₀_pos
  have hbayes : ∀ σ, ν σ * listColoringMarginal G L (Λ ∪ S) (mergePin Λ S π σ) v x =
      listColoringMarginal G L Λ π v x * ν_x σ := fun σ ↦ by
    dsimp only [ν, ν_x]
    rw [listColoringMarginal_eq_div, listColoringMarginal_eq_div,
      pinExtensions_insert_eq G L hv_nUS (mergePin Λ S π σ) x,
      pinExtensions_insert_eq G L hvΛ π x]
    by_cases hA : (pinExtensions G L (Λ ∪ S) (mergePin Λ S π σ)).card = 0
    · have hB : (pinExtensions G L (insert v (Λ ∪ S))
          (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x)).card = 0 := by
        rw [← pinExtensions_insert_eq G L hv_nUS (mergePin Λ S π σ) x]
        exact Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans hA.le)
      simp [hA, hB]
    · have hA' : ((pinExtensions G L (Λ ∪ S) (mergePin Λ S π σ)).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hA
      have hD' : ((pinExtensions G L (insert v Λ) (insertPin Λ π v x)).card : ℝ) ≠ 0 :=
        hNx_pos.ne'
      field_simp
  refine ⟨fun _ ↦ by positivity, hν_sum, fun _ ↦ by positivity, hνx_sum, hm₀_pos, hbayes, ?_⟩
  intro u c; rw [listColoringMarginal_eq_div]
  have hnum : ∑ σ : S → Fin q, ν_x σ * listColoringMarginal G L (insert v (Λ ∪ S))
        (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x) u c =
      (∑ σ : S → Fin q, (((pinExtensions G L (insert v (Λ ∪ S))
        (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x)).filter fun f ↦ f u = c).card : ℝ)) /
        ((pinExtensions G L (insert v Λ) (insertPin Λ π v x)).card : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp only [ν_x]; rw [listColoringMarginal_eq_div]
    by_cases h0 : (pinExtensions G L (insert v (Λ ∪ S))
        (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x)).card = 0
    · have h0' : ((pinExtensions G L (insert v (Λ ∪ S))
          (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x)).filter fun f ↦ f u = c).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans h0.le)
      simp [h0, h0']
    · have h0' : ((pinExtensions G L (insert v (Λ ∪ S))
          (insertPin (Λ ∪ S) (mergePin Λ S π σ) v x)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp
  rw [hnum, ← Nat.cast_sum]; congr 2; simp_rw [pinExtensions_insert_mergePin]
  exact (pinExtensions_sum_card_fiber G L hdisj_ins (insertPin Λ π v x) (fun f ↦ f u = c)).symm

/-- Degree in an induced subgraph is bounded by ambient degree (arbitrary `Fintype`). -/
lemma degree_induce_le_inst {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) (x : S)
    {inst : Fintype ((G.induce S).neighborSet x)} :
    @SimpleGraph.degree _ (G.induce S) x inst ≤ G.degree x.1 := by
  let := inst
  rw [SimpleGraph.degree, SimpleGraph.degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun y hy ↦ (G.mem_neighborFinset x.1 y.1).mpr
      (((G.induce S).mem_neighborFinset x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h)

end LocalScalesAndEmbedding

end Papers.arxiv_2610_25391
