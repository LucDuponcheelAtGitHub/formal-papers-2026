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
public import Papers.arxiv_2610_25391.GraphBalls
public import Papers.arxiv_2610_25391.RandomGraphDefs
public import Papers.arxiv_2610_25391.TreePaths
public import Papers.arxiv_2610_25391.TreeSSMTID

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refined `q`-Independent Tree Total Influence Decay (`T - v`)

Weak `q`-dependent tree SSM/TID bounds via `[CLMM26, Proposition 8.8]` (`tree_weak_ssm_and_tid`)
and the root-deletion (`T - v`) refinement removing the `√q` factor to obtain refined tree total
influence decay (`tree_refined_tid`) with rate `exp(-η / 16)` and constant `localConstC η D` for
`arXiv:2610.25391v2` (`section/coupling-independence.tex`, L96–170).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.localConstB`, `Papers.arxiv_2610_25391.localConstC`,
  `Papers.arxiv_2610_25391.localKappa`, `Papers.arxiv_2610_25391.localRho`,
  `Papers.arxiv_2610_25391.localThresholdD`,
  `Papers.arxiv_2610_25391.erCutoffD_bounds_of_threshold`.
* `Papers.arxiv_2610_25391.tree_weak_ssm_and_tid`,
  `Papers.arxiv_2610_25391.tree_refined_tid`.

## Source correspondence

`section/coupling-independence.tex`, lines 96–170
(proof of `\label{cor:local-TID-on-tree}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### 1. Parameters and Weak Tree Constants Independent of `q` -/

section WeakTreeParams

/-- Auxiliary constant `B_η = 4 * (6 / η)^(3/2) * exp(12 / η)`. -/
noncomputable def localConstB (η : ℝ) : ℝ :=
  4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η)

lemma localConstB_def (η : ℝ) :
    localConstB η = 4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η) := by rfl

lemma localConstB_pos {η : ℝ} (hη : 0 < η) : 0 < localConstB η := by
  rw [localConstB_def]
  have h1 : 0 < (6 / η) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Refined tree SSM/TID constant `C = 512 * η^(-3) * exp(20 / η) * D^2`. -/
noncomputable def localConstC (η : ℝ) (D : ℕ) : ℝ :=
  512 * η ^ (-3 : ℝ) * Real.exp (20 / η) * (D : ℝ) ^ 2

lemma localConstC_def (η : ℝ) (D : ℕ) :
    localConstC η D = 512 * η ^ (-3 : ℝ) * Real.exp (20 / η) * (D : ℝ) ^ 2 := by rfl

lemma localConstC_pos {η : ℝ} (hη : 0 < η) {D : ℕ} (hD : 0 < D) :
    0 < localConstC η D := by
  rw [localConstC_def]
  have h1 : 0 < η ^ (-3 : ℝ) := Real.rpow_pos_of_pos hη _
  have h2 : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  positivity

/-- Refined contraction parameter `κ = η / 32`. -/
noncomputable def localKappa (η : ℝ) : ℝ := η / 32

lemma localKappa_def (η : ℝ) : localKappa η = η / 32 := by rfl

lemma localKappa_pos {η : ℝ} (hη : 0 < η) : 0 < localKappa η := by
  rw [localKappa_def]; positivity

/-- Rerooting decay base `ρ = exp(-κ / 2)`. -/
noncomputable def localRho (η : ℝ) : ℝ := Real.exp (-localKappa η / 2)

lemma localRho_def (η : ℝ) : localRho η = Real.exp (-localKappa η / 2) := by rfl

lemma localRho_pos (η : ℝ) : 0 < localRho η := by
  rw [localRho_def]; exact Real.exp_pos _

lemma localRho_lt_one {η : ℝ} (hη : 0 < η) : localRho η < 1 := by
  rw [localRho_def, Real.exp_lt_one_iff, localKappa_def]; linarith

/-- Explicit large-degree threshold `d₀(η)` ensuring all local-tree parameter inequalities. -/
noncomputable def localThresholdD (η : ℝ) : ℝ :=
  max (112 / η ^ 2 + 1) (2000 * (32 / η) ^ 2 + 2)

lemma localThresholdD_def (η : ℝ) :
    localThresholdD η = max (112 / η ^ 2 + 1) (2000 * (32 / η) ^ 2 + 2) := by rfl

lemma localThresholdD_gt_one {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 < localThresholdD η := by
  rw [localThresholdD_def]
  have h1 : (112 : ℝ) < 112 / η ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hη₀)]
    nlinarith [sq_nonneg η]
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

lemma erCutoffD_bounds_of_threshold {η d : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hd : localThresholdD η ≤ d) :
    let D := erCutoffD η d
    (112 / η ^ 2 : ℝ) ≤ (D : ℝ) ∧ (D : ℝ) ≤ (1 + η / 3) * d ∧
      2 ≤ D ∧ (D : ℝ) ≤ 2 * d ∧ (1536 / (localKappa η) ^ 3 : ℝ) ≤ (D : ℝ) ^ 2 := by
  intro D
  have hd1 : 112 / η ^ 2 + 1 ≤ d := (le_max_left _ _).trans (localThresholdD_def η ▸ hd)
  have hd2 : 2000 * (32 / η) ^ 2 + 2 ≤ d := (le_max_right _ _).trans (localThresholdD_def η ▸ hd)
  have h112_nn : (0 : ℝ) ≤ 112 / η ^ 2 := by positivity
  have hd_pos : 0 < d := by linarith
  have hD_le : (D : ℝ) ≤ (1 + η / 3) * d := by
    dsimp only [D]; rw [erCutoffD_def]
    exact Nat.floor_le (by positivity)
  have hD_gt : (1 + η / 3) * d - 1 < (D : ℝ) := by
    dsimp only [D]; rw [erCutoffD_def]
    exact Nat.sub_one_lt_floor _
  have hD_ge1 : (112 / η ^ 2 : ℝ) ≤ (D : ℝ) := by
    have : d - 1 ≤ (1 + η / 3) * d - 1 := by nlinarith
    linarith
  have h112 : (112 : ℝ) < 112 / η ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hη₀)]; nlinarith [sq_nonneg η]
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) < (D : ℝ) := by linarith
    exact_mod_cast this.le
  have hD_le_2d : (D : ℝ) ≤ 2 * d := hD_le.trans (by nlinarith)
  have hk_eq : localKappa η = η / 32 := localKappa_def η
  have hD_sq : 1536 / (localKappa η) ^ 3 ≤ (D : ℝ) ^ 2 := by
    rw [hk_eq, show (1536 : ℝ) / (η / 32) ^ 3 = 1536 * (32 / η) ^ 3 by ring]
    have hD_ge_d : 2000 * (32 / η) ^ 2 + 1 ≤ (D : ℝ) := by
      have : d - 1 ≤ (1 + η / 3) * d - 1 := by nlinarith
      linarith
    have h32 : 1 ≤ 32 / η := by rw [le_div_iff₀ hη₀]; linarith
    have hstep : 1536 * (32 / η) ^ 3 ≤ (2000 * (32 / η) ^ 2) ^ 2 := by
      have hpow : (32 / η) ^ 3 ≤ (32 / η) ^ 4 := by
        calc (32 / η) ^ 3 = (32 / η) ^ 3 * 1 := (mul_one _).symm
          _ ≤ (32 / η) ^ 3 * (32 / η) := mul_le_mul_of_nonneg_left h32 (by positivity)
          _ = (32 / η) ^ 4 := by ring
      nlinarith [sq_nonneg ((32 / η) ^ 2)]
    have hD_sq_ge : (2000 * (32 / η) ^ 2) ^ 2 ≤ (D : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 2000 * (32 / η) ^ 2 by positivity]
    exact hstep.trans hD_sq_ge
  exact ⟨hD_ge1, hD_le, hD2, hD_le_2d, hD_sq⟩

lemma weak_param_delta_bounds {η d : ℝ} {q D : ℕ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hD_lb : 112 / η ^ 2 ≤ (D : ℝ)) (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d)
    (hq : (1 + η) * d ≤ (q : ℝ)) :
    let Δ := max D (Nat.ceil (2 * (q : ℝ) / 3))
    let δ := (q : ℝ) / (Δ : ℝ) - 1
    0 < Δ ∧ η / 4 ≤ min (2 * η / (3 + η)) (((q : ℝ) - 3) / (2 * (q : ℝ) + 3)) ∧
      min (2 * η / (3 + η)) (((q : ℝ) - 3) / (2 * (q : ℝ) + 3)) ≤ δ ∧
      δ ≤ 1 / 2 ∧ (7 : ℝ) / δ ^ 2 ≤ (Δ : ℝ) ∧ (q : ℝ) = (1 + δ) * (Δ : ℝ) ∧
      8 ≤ q - D ∧ (η / 2 : ℝ) * (D : ℝ) ≤ ((q - D : ℕ) : ℝ) ∧
      (D : ℝ) * Real.sqrt (q : ℝ) / ((q - D : ℕ) : ℝ) ≤ 3 * Real.sqrt (D : ℝ) / η := by
  intro Δ δ
  have hd_pos : 0 < d := by
    have : 0 < (112 : ℝ) / η ^ 2 := by positivity
    nlinarith
  have h112 : (112 : ℝ) < 112 / η ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hη₀)]; nlinarith [sq_nonneg η]
  have hD_gt112 : (112 : ℝ) < (D : ℝ) := lt_of_lt_of_le h112 hD_lb
  have hq_gt_D : (1 + η / 2) * (D : ℝ) ≤ (q : ℝ) := by
    have hmul : (1 + η / 2) * (1 + η / 3) ≤ 1 + η := by
      nlinarith [sq_nonneg η]
    calc (1 + η / 2) * (D : ℝ)
        ≤ (1 + η / 2) * ((1 + η / 3) * d) := mul_le_mul_of_nonneg_left hD_ub (by positivity)
      _ = ((1 + η / 2) * (1 + η / 3)) * d := by ring
      _ ≤ (1 + η) * d := mul_le_mul_of_nonneg_right hmul hd_pos.le
      _ ≤ (q : ℝ) := hq
  have hq_gt112 : (112 : ℝ) < (q : ℝ) := by nlinarith
  have hq12 : 12 ≤ q := by
    have : (12 : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast this.le
  have hD_le_q : D ≤ q := by exact_mod_cast (by nlinarith : (D : ℝ) ≤ (q : ℝ))
  have hΔ_ge_D : (D : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hΔ_ge_ceil : (Nat.ceil (2 * (q : ℝ) / 3) : ℝ) ≤ (Δ : ℝ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  have hΔ_ge_23q : 2 * (q : ℝ) / 3 ≤ (Δ : ℝ) :=
    (Nat.le_ceil _).trans hΔ_ge_ceil
  have hΔ_pos_real : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (by linarith) hΔ_ge_D
  have hΔ_pos : 0 < Δ := by exact_mod_cast hΔ_pos_real
  have hq_eq : (q : ℝ) = (1 + δ) * (Δ : ℝ) := by
    dsimp only [δ]; field_simp [hΔ_pos_real.ne']; ring
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [sub_le_iff_le_add, div_le_iff₀ hΔ_pos_real]
    linarith
  have hmin_ge : η / 4 ≤ min (2 * η / (3 + η)) (((q : ℝ) - 3) / (2 * (q : ℝ) + 3)) := by
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    · have hqR : (12 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq12
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hδ_ge_min : min (2 * η / (3 + η)) (((q : ℝ) - 3) / (2 * (q : ℝ) + 3)) ≤ δ := by
    dsimp only [Δ, δ] at hΔ_pos_real ⊢
    rcases le_total (D : ℝ) (Nat.ceil (2 * (q : ℝ) / 3) : ℝ) with hcase | hcase
    · have hΔ_eq : max D (Nat.ceil (2 * (q : ℝ) / 3)) = Nat.ceil (2 * (q : ℝ) / 3) :=
        max_eq_right (by exact_mod_cast hcase)
      rw [hΔ_eq]
      have hceil_lt : (Nat.ceil (2 * (q : ℝ) / 3) : ℝ) < 2 * (q : ℝ) / 3 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hceil_pos : (0 : ℝ) < (Nat.ceil (2 * (q : ℝ) / 3) : ℝ) := by
        have := Nat.le_ceil (2 * (q : ℝ) / 3); linarith
      refine le_trans (min_le_right _ _) ?_
      rw [le_sub_iff_add_le, le_div_iff₀ hceil_pos, div_add_one (by linarith),
        div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    · have hΔ_eq : max D (Nat.ceil (2 * (q : ℝ) / 3)) = D :=
        max_eq_left (by exact_mod_cast hcase)
      rw [hΔ_eq]
      refine le_trans (min_le_left _ _) ?_
      have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
      rw [le_sub_iff_add_le, le_div_iff₀ hD_pos, div_add_one (by linarith),
        div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg η]
  have hδ_ge_eta : η / 4 ≤ δ := hmin_ge.trans hδ_ge_min
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge_eta
  have hΔ_lb : (7 : ℝ) / δ ^ 2 ≤ (Δ : ℝ) := by
    have hsq : (η / 4) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hδ_ge_eta 2
    have hdiv : (7 : ℝ) / δ ^ 2 ≤ (7 : ℝ) / (η / 4) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have heq : (7 : ℝ) / (η / 4) ^ 2 = 112 / η ^ 2 := by ring
    linarith
  have hqD_real : ((q - D : ℕ) : ℝ) = (q : ℝ) - (D : ℝ) := Nat.cast_sub hD_le_q
  have hqD_ge_half : (η / 2 : ℝ) * (D : ℝ) ≤ ((q - D : ℕ) : ℝ) := by
    rw [hqD_real]; linarith
  have hqD_ge8 : 8 ≤ q - D := by
    have h1 : (56 : ℝ) / η ≤ (η / 2) * (D : ℝ) := by
      rw [div_le_iff₀ hη₀]
      have h2 := hD_lb
      rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at h2
      nlinarith
    have h2 : (8 : ℝ) ≤ 56 / η := by rw [le_div_iff₀ hη₀]; linarith
    have h3 : (8 : ℝ) ≤ ((q - D : ℕ) : ℝ) := h2.trans (h1.trans hqD_ge_half)
    exact_mod_cast h3
  have hrat_le : (D : ℝ) * Real.sqrt (q : ℝ) / ((q - D : ℕ) : ℝ) ≤ 3 * Real.sqrt (D : ℝ) / η := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
    have hqD_pos : (0 : ℝ) < ((q - D : ℕ) : ℝ) := by
      have : (8 : ℝ) ≤ ((q - D : ℕ) : ℝ) := by exact_mod_cast hqD_ge8
      linarith
    have hqD_ge_q : (η / 3 : ℝ) * (q : ℝ) ≤ (q : ℝ) - (D : ℝ) := by
      have : 0 ≤ (η / 2) * (1 - η) * (D : ℝ) := by positivity
      nlinarith
    have hsq_ge : (η / 3) ^ 2 * ((D : ℝ) * (q : ℝ)) ≤ ((q - D : ℕ) : ℝ) ^ 2 := by
      rw [hqD_real]
      have h1 : (η / 2 : ℝ) * (D : ℝ) * ((η / 3 : ℝ) * (q : ℝ)) ≤
          ((q : ℝ) - (D : ℝ)) * ((q : ℝ) - (D : ℝ)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      nlinarith [show 0 ≤ (D : ℝ) * (q : ℝ) by positivity]
    have hlin_ge : (η / 3) * (Real.sqrt (D : ℝ) * Real.sqrt (q : ℝ)) ≤ ((q - D : ℕ) : ℝ) := by
      have hrt := Real.sqrt_le_sqrt hsq_ge
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hqD_pos.le] at hrt
      exact hrt
    rw [div_le_div_iff₀ hqD_pos hη₀]
    calc (D : ℝ) * Real.sqrt (q : ℝ) * η
        = (Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ)) * Real.sqrt (q : ℝ) * η := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg D)]
      _ = Real.sqrt (D : ℝ) * (Real.sqrt (D : ℝ) * Real.sqrt (q : ℝ) * η) := by ring
      _ ≤ Real.sqrt (D : ℝ) * (3 * ((q - D : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = 3 * Real.sqrt (D : ℝ) * ((q - D : ℕ) : ℝ) := by ring
  exact ⟨hΔ_pos, hmin_ge, hδ_ge_min, hδ_le, hΔ_lb, hq_eq, hqD_ge8, hqD_ge_half, hrat_le⟩

private lemma clmm_constants_le_B_sqrt_q {η : ℝ} {q Δ : ℕ} {δ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hδ_lb : η / 4 ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    (hq : (q : ℝ) = (1 + δ) * (Δ : ℝ)) (hq2 : 2 ≤ q) :
    clmmC_SSM q Δ δ ≤ localConstB η * Real.sqrt q ∧
      clmmC_TID q Δ δ ≤ localConstB η * Real.sqrt q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lb
  have hq_le_Δ : 2 * (q : ℝ) / 3 ≤ (Δ : ℝ) := by nlinarith
  have hδΔ_lb : (η / 6) * (q : ℝ) ≤ δ * (Δ : ℝ) := by
    have h1 : (η / 4) * (2 * (q : ℝ) / 3) ≤ δ * (Δ : ℝ) :=
      mul_le_mul hδ_lb hq_le_Δ (by positivity) hδ_pos.le
    linarith
  have hδΔ_pos : 0 < δ * (Δ : ℝ) := lt_of_lt_of_le (by positivity) hδΔ_lb
  have h6eta_gt1 : (1 : ℝ) < 6 / η := by rw [lt_div_iff₀ hη₀]; linarith
  have hexp_ssm : Real.exp (1 / δ + δ / 4) ≤ Real.exp (12 / η) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1 / δ ≤ 4 / η := by rw [div_le_div_iff₀ hδ_pos hη₀]; linarith
    have h2 : δ / 4 ≤ 1 / η :=
      le_trans (by linarith) (one_div_le_one_div_of_le hη₀ (by linarith : η ≤ 8))
    have h3 : 4 / η + 1 / η ≤ 12 / η := by rw [← add_div]; gcongr; norm_num
    linarith
  have hexp_tid : Real.exp (3 / δ) ≤ Real.exp (12 / η) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ hδ_pos hη₀]; linarith
  have hpow_half_le : (6 / η) ^ ((1 : ℝ) / 2) ≤ (6 / η) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le h6eta_gt1.le (by norm_num)
  have hq_sub1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hssm : clmmC_SSM q Δ δ ≤ localConstB η * Real.sqrt q := by
    have hclmm_ssm : clmmC_SSM q Δ δ =
        2 * (q : ℝ) / Real.sqrt (δ * (Δ : ℝ)) * Real.exp (1 / δ + δ / 4) := rfl
    rw [hclmm_ssm, localConstB_def]
    have hrat1 : 2 * (q : ℝ) / Real.sqrt (δ * (Δ : ℝ)) ≤
        2 * (6 / η) ^ ((1 : ℝ) / 2) * Real.sqrt (q : ℝ) := by
      have hsq : Real.sqrt ((η / 6) * (q : ℝ)) ≤ Real.sqrt (δ * (Δ : ℝ)) :=
        Real.sqrt_le_sqrt hδΔ_lb
      have hdiv : 2 * (q : ℝ) / Real.sqrt (δ * (Δ : ℝ)) ≤
          2 * (q : ℝ) / Real.sqrt ((η / 6) * (q : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsq
      refine hdiv.trans_eq ?_
      have hsq6 : (6 / η) ^ ((1 : ℝ) / 2) = (Real.sqrt (η / 6))⁻¹ := by
        rw [← Real.sqrt_eq_rpow, show 6 / η = (η / 6)⁻¹ by field_simp, Real.sqrt_inv]
      have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
      have h6_pos : 0 < Real.sqrt (η / 6) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.sqrt_mul (by positivity), hsq6, div_eq_iff (mul_ne_zero h6_pos.ne' hsq_pos.ne')]
      calc 2 * (q : ℝ)
          = 2 * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) := by rw [Real.mul_self_sqrt hq_pos.le]
        _ = 2 * (Real.sqrt (η / 6))⁻¹ * Real.sqrt (q : ℝ) *
              (Real.sqrt (η / 6) * Real.sqrt (q : ℝ)) := by field_simp
    have hrat2 : 2 * (6 / η) ^ ((1 : ℝ) / 2) * Real.sqrt (q : ℝ) ≤
        4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.sqrt (q : ℝ) := by
      have hle1 : 2 * (6 / η) ^ ((1 : ℝ) / 2) ≤ 4 * (6 / η) ^ ((3 : ℝ) / 2) := by
        have : 0 ≤ (6 / η) ^ ((1 : ℝ) / 2) := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
    calc 2 * (q : ℝ) / Real.sqrt (δ * (Δ : ℝ)) * Real.exp (1 / δ + δ / 4)
        ≤ (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.sqrt (q : ℝ)) * Real.exp (12 / η) :=
          mul_le_mul (hrat1.trans hrat2) hexp_ssm (Real.exp_pos _).le (by positivity)
      _ = 4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η) * Real.sqrt (q : ℝ) := by ring
  have htid : clmmC_TID q Δ δ ≤ localConstB η * Real.sqrt q := by
    have hclmm_tid : clmmC_TID q Δ δ =
        (q : ℝ) ^ 3 / ((δ * (Δ : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) - 1)) *
          Real.exp (3 / δ) := rfl
    rw [hclmm_tid, localConstB_def]
    have hq_2q1 : (q : ℝ) ≤ 2 * ((q : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      linarith
    have hden_lb : (η / 6 * (q : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) / 2) ≤
        (δ * (Δ : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) - 1) := by
      refine mul_le_mul (Real.rpow_le_rpow (by positivity) hδΔ_lb (by norm_num))
        (by linarith) (by linarith) (Real.rpow_nonneg hδΔ_pos.le _)
    have hden_pos : 0 < (η / 6 * (q : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) / 2) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by linarith)
    have hrat1 : (q : ℝ) ^ 3 / ((δ * (Δ : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) - 1)) ≤
        2 * (6 / η) ^ ((3 : ℝ) / 2) * Real.sqrt (q : ℝ) := by
      refine (div_le_div_of_nonneg_left (by positivity) hden_pos hden_lb).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
        show (η / 6 : ℝ) ^ ((3 : ℝ) / 2) = ((6 / η) ^ ((3 : ℝ) / 2))⁻¹ by
          rw [← Real.inv_rpow (by positivity), inv_div]]
      set s : ℝ := (q : ℝ) ^ ((1 : ℝ) / 2)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos hq_pos _
      have hqs : (q : ℝ) = s ^ 2 := by
        dsimp only [s]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hq_pos.le]
      have hq32 : (q : ℝ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
        dsimp only [s]
        rw [show (3 : ℝ) / 2 = ((1 : ℝ) / 2) * ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_mul hq_pos.le, Real.rpow_natCast]
      have h6_pos : (0 : ℝ) < (6 / η) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      rw [hq32, hqs]
      field_simp
    have hrat2 : 2 * (6 / η) ^ ((3 : ℝ) / 2) * Real.sqrt (q : ℝ) ≤
        4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.sqrt (q : ℝ) := by
      have : 0 ≤ (6 / η) ^ ((3 : ℝ) / 2) * Real.sqrt (q : ℝ) := by positivity
      linarith
    calc (q : ℝ) ^ 3 / ((δ * (Δ : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) - 1)) * Real.exp (3 / δ)
        ≤ (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.sqrt (q : ℝ)) * Real.exp (12 / η) :=
          mul_le_mul (hrat1.trans hrat2) hexp_tid (Real.exp_pos _).le (by positivity)
      _ = 4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η) * Real.sqrt (q : ℝ) := by ring
  exact ⟨hssm, htid⟩

/-- Weak tree SSM and TID with decay `exp(-η / 16)` and constant `localConstB η * √q`. -/
theorem tree_weak_ssm_and_tid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η d : ℝ} {q D : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ))
    (L : V → Finset (Fin q)) (hΔ : ∀ x : V, T.degree x ≤ D)
    (hL : ∀ x : V, T.degree x + (q - D) ≤ (L x).card) :
    HasStrongSpatialMixing T L (Real.exp (-η / 16)) (localConstB η * Real.sqrt q) ∧
      HasTotalInfluenceDecay T L (Real.exp (-η / 16)) (localConstB η * Real.sqrt q) := by
  let Δ := max D (Nat.ceil (2 * (q : ℝ) / 3))
  let δ := (q : ℝ) / (Δ : ℝ) - 1
  obtain ⟨_, hmin_ge, hδ_ge_min, hδ_le, hΔ_lb, hq_eq, hqD8, _, _⟩ :=
    weak_param_delta_bounds hη₀ hη₁ hD_lb hD_ub hq
  have hδ_ge : η / 4 ≤ δ := hmin_ge.trans hδ_ge_min
  have hδ₀ : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  have hδ₁ : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hD_le_Δ : D ≤ Δ := le_max_left _ _
  have hq2 : 2 ≤ q := by omega
  obtain ⟨hΔ_T, hL_T⟩ := show (∀ x : V, T.degree x ≤ Δ) ∧
      (∀ x : V, T.degree x + (q - Δ) ≤ (L x).card) from
    ⟨fun x ↦ (hΔ x).trans hD_le_Δ, fun x ↦ by have := hL x; omega⟩
  obtain ⟨hssm0, htid0⟩ :=
    tree_list_coloring_ssm_and_tid hT hδ₀ hδ₁ hΔ_lb hq_eq L hΔ_T hL_T
  obtain ⟨hB_ssm, hB_tid⟩ := clmm_constants_le_B_sqrt_q hη₀ hη₁ hδ_ge hδ_le hq_eq hq2
  have hrate : Real.exp (-δ / 4) ≤ Real.exp (-η / 16) :=
    Real.exp_le_exp.mpr (by linarith)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hB_pos : 0 < localConstB η * Real.sqrt q :=
    mul_pos (localConstB_pos hη₀) (Real.sqrt_pos.mpr hq_pos)
  refine ⟨⟨hB_pos, fun ℓ hℓ Λ π hπ v hv c hc σ τ hσ hτ ↦ ?_⟩,
    ⟨hB_pos, fun ℓ hℓ Λ π hπ v hv a b ha hb ↦ ?_⟩⟩
  · obtain ⟨h1, h2, hbd⟩ := hssm0.2 ℓ hℓ Λ π hπ v hv c hc σ τ hσ hτ
    refine ⟨h1, h2, hbd.trans ?_⟩
    exact mul_le_mul hB_ssm (pow_le_pow_left₀ (Real.exp_pos _).le hrate ℓ)
      (by positivity) hB_pos.le
  · refine (htid0.2 ℓ hℓ Λ π hπ v hv a b ha hb).trans ?_
    exact mul_le_mul hB_tid (pow_le_pow_left₀ (Real.exp_pos _).le hrate ℓ)
      (by positivity) hB_pos.le

end WeakTreeParams

/-! ### 2. Root-Deletion Refinement (`T - v`) for Tree TID and SSM -/

section TreeRefinement

private lemma isAcyclic_edist_eq_length_of_isPath_local {W : Type*} {G : SimpleGraph W}
    (hG : G.IsAcyclic) {u v : W} {p : G.Walk u v} (hp : p.IsPath) :
    G.edist u v = (p.length : ℕ∞) := by
  classical
  refine le_antisymm (edist_le p) (le_iInf fun q ↦ ?_)
  have hpath : q.toPath = ⟨p, hp⟩ := hG.subsingleton_path u v |>.elim q.toPath ⟨p, hp⟩
  have hle : (q.toPath : G.Walk u v).length ≤ q.length := by
    rw [← Walk.length_darts, ← Walk.length_darts q]
    exact (Walk.darts_bypass_sublist_darts q).length_le
  rw [hpath] at hle
  exact Nat.cast_le.mpr hle

lemma abs_log_sub_log_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  have aux : ∀ {a b : ℝ}, c ≤ a → a ≤ b → Real.log b - Real.log a ≤ (b - a) / c := by
    intro a b ha hab
    have ha0 : 0 < a := hc.trans_le ha
    have hb0 : 0 < b := ha0.trans_le hab
    rw [← Real.log_div hb0.ne' ha0.ne']
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      _ = (b - a) / a := by field_simp
      _ ≤ (b - a) / c := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hc ha
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hc.trans_le hx) hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact aux hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hc.trans_le hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact aux hy hyx

lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
  · have hx' : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx'), abs_of_nonpos hx]
    have h1 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
    have h2 : (1 : ℝ) ≤ Real.exp (-x) := Real.one_le_exp (neg_nonneg.mpr hx)
    nlinarith

lemma tree_refined_const_le_C {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (D : ℕ) :
    (6 * Real.sqrt D * Real.exp (η / 16 + 6 / η) / η) * localConstB η ≤ localConstC η D ∧
      (3 * localConstB η * Real.exp (η / 16) / η) * Real.sqrt D ≤ localConstC η D := by
  rw [localConstB_def, localConstC_def]
  have h6_le : (6 : ℝ) ^ ((3 : ℝ) / 2) ≤ 18 := by
    have h32 : (6 : ℝ) ^ ((3 : ℝ) / 2) = 6 * Real.sqrt 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 2) = (6 : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
        _ = 6 * (6 : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
        _ = 6 * Real.sqrt 6 := by rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 6 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have heta_rpow : η ^ (-((3 : ℝ) / 2)) * η⁻¹ ≤ η ^ (-3 : ℝ) := by
    rw [← Real.rpow_neg_one η, ← Real.rpow_add hη₀]
    exact Real.rpow_le_rpow_of_exponent_ge hη₀ hη₁.le (by norm_num)
  have h6η_eq : (6 / η) ^ ((3 : ℝ) / 2) = 6 ^ ((3 : ℝ) / 2) * η ^ (-((3 : ℝ) / 2)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hη₀.le),
      Real.inv_rpow hη₀.le, ← Real.rpow_neg hη₀.le]
  have hsqrtD : Real.sqrt (D : ℝ) ≤ (D : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp
    · have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have h1 : Real.sqrt (D : ℝ) ≤ (D : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg D, by nlinarith⟩
      nlinarith
  have hexp_le : Real.exp (η / 16 + 6 / η) * Real.exp (12 / η) ≤ Real.exp (20 / η) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : η / 16 ≤ 2 / η := by rw [le_div_iff₀ hη₀]; nlinarith
    calc η / 16 + 6 / η + 12 / η ≤ 2 / η + 6 / η + 12 / η := by linarith
      _ = 20 / η := by ring
  have hssm_C :
      (6 * Real.sqrt (D : ℝ) * Real.exp (η / 16 + 6 / η) / η) *
        (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η)) ≤
      512 * η ^ (-3 : ℝ) * Real.exp (20 / η) * (D : ℝ) ^ 2 := by
    rw [h6η_eq]
    calc 6 * Real.sqrt (D : ℝ) * Real.exp (η / 16 + 6 / η) / η *
          (4 * (6 ^ ((3 : ℝ) / 2) * η ^ (-((3 : ℝ) / 2))) * Real.exp (12 / η))
        = (24 * 6 ^ ((3 : ℝ) / 2)) * (η ^ (-((3 : ℝ) / 2)) * η⁻¹) *
            (Real.exp (η / 16 + 6 / η) * Real.exp (12 / η)) * Real.sqrt (D : ℝ) := by ring
      _ ≤ (24 * 18) * η ^ (-3 : ℝ) * Real.exp (20 / η) * (D : ℝ) ^ 2 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (by linarith) heta_rpow
            (by positivity) (by positivity)) hexp_le (by positivity) (by positivity))
            hsqrtD (Real.sqrt_nonneg _) (by positivity)
      _ ≤ 512 * η ^ (-3 : ℝ) * Real.exp (20 / η) * (D : ℝ) ^ 2 := by
          gcongr; norm_num
  have htid_ssm :
      (3 * (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η)) * Real.exp (η / 16) / η) *
        Real.sqrt (D : ℝ) ≤
      (6 * Real.sqrt (D : ℝ) * Real.exp (η / 16 + 6 / η) / η) *
        (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η)) := by
    have hexp1 : Real.exp (η / 16) ≤ Real.exp (η / 16 + 6 / η) :=
      Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ 6 / η by positivity])
    have hcoeff : 0 ≤ (Real.sqrt (D : ℝ) / η) *
        (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η)) := by positivity
    calc (3 * (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η)) * Real.exp (η / 16) / η) *
          Real.sqrt (D : ℝ)
        = (3 * Real.exp (η / 16)) * ((Real.sqrt (D : ℝ) / η) *
            (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η))) := by ring
      _ ≤ (6 * Real.exp (η / 16 + 6 / η)) * ((Real.sqrt (D : ℝ) / η) *
            (4 * (6 / η) ^ ((3 : ℝ) / 2) * Real.exp (12 / η))) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (η / 16)]) hcoeff
      _ = _ := by ring
  exact ⟨hssm_C, htid_ssm.trans hssm_C⟩

private lemma max_sub_zero_sum_eq_two_mul_tvDistVec {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    ∑ a, max (p a - q a) 0 = tvDistVec p q := by
  have hpt : ∀ a : α, |p a - q a| = 2 * max (p a - q a) 0 - (p a - q a) := fun a ↦ by
    rcases le_total (p a - q a) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  rw [tvDistVec_apply]
  have hsum : ∑ a : α, |p a - q a| = 2 * ∑ a : α, max (p a - q a) 0 := by
    calc ∑ a : α, |p a - q a|
        = ∑ a : α, (2 * max (p a - q a) 0 - (p a - q a)) :=
          Finset.sum_congr rfl fun a _ ↦ hpt a
      _ = 2 * ∑ a : α, max (p a - q a) 0 - (∑ a : α, p a - ∑ a : α, q a) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 2 * ∑ a : α, max (p a - q a) 0 := by rw [hp, hq]; ring
  linarith

lemma sum_tvDistVec_mixture_le {α W : Type*} [Fintype α]
    {U : Finset W} {k : ℕ} {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {F₁ F₂ : α → W → Fin k → ℝ}
    {M_diag M_off : ℝ} (hM_diag_nn : 0 ≤ M_diag)
    (hdiag : ∀ a, 0 < min (p a) (q a) → ∑ u ∈ U, tvDistVec (F₁ a u) (F₂ a u) ≤ M_diag)
    (hoff : ∀ a b, 0 < p a → 0 < q b → ∑ u ∈ U, tvDistVec (F₁ a u) (F₂ b u) ≤ M_off) :
    ∑ u ∈ U, tvDistVec (fun c ↦ ∑ a, p a * F₁ a u c) (fun c ↦ ∑ b, q b * F₂ b u c) ≤
      M_diag + tvDistVec p q * M_off := by
  let m : α → ℝ := fun a ↦ min (p a) (q a)
  let rp : α → ℝ := fun a ↦ p a - m a
  let rq : α → ℝ := fun a ↦ q a - m a
  have hm0 : ∀ a, 0 ≤ m a := fun a ↦ le_min (hp0 a) (hq0 a)
  have hrp0 : ∀ a, 0 ≤ rp a := fun a ↦ sub_nonneg.mpr (min_le_left _ _)
  have hrq0 : ∀ a, 0 ≤ rq a := fun a ↦ sub_nonneg.mpr (min_le_right _ _)
  have hrp_eq : ∀ a, rp a = max (p a - q a) 0 := fun a ↦ by
    dsimp only [rp, m]
    rcases le_total (p a) (q a) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hrq_eq : ∀ b, rq b = max (q b - p b) 0 := fun b ↦ by
    dsimp only [rq, m]
    rcases le_total (q b) (p b) with h | h
    · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  set t := tvDistVec p q
  have hsum_rp : ∑ a, rp a = t := by
    simp_rw [hrp_eq]; exact max_sub_zero_sum_eq_two_mul_tvDistVec hp1 hq1
  have hsum_rq : ∑ b, rq b = t := by
    simp_rw [hrq_eq]
    rw [show t = tvDistVec q p from tvDistVec_comm p q]
    exact max_sub_zero_sum_eq_two_mul_tvDistVec hq1 hp1
  have hsum_m_le : ∑ a, m a ≤ 1 := by
    calc ∑ a, m a ≤ ∑ a, p a := Finset.sum_le_sum fun a _ ↦ min_le_left _ _
      _ = 1 := hp1
  have hdiag_term :
      ∑ u ∈ U, tvDistVec (fun c ↦ ∑ a, m a * F₁ a u c) (fun c ↦ ∑ a, m a * F₂ a u c) ≤
        M_diag := by
    have hpt (u : W) :
        tvDistVec (fun c ↦ ∑ a, m a * F₁ a u c) (fun c ↦ ∑ a, m a * F₂ a u c) ≤
          ∑ a, m a * tvDistVec (F₁ a u) (F₂ a u) := by
      rw [tvDistVec_apply]
      have h1 : ∑ c : Fin k, |(∑ a, m a * F₁ a u c) - (∑ a, m a * F₂ a u c)| ≤
          ∑ c : Fin k, ∑ a : α, m a * |F₁ a u c - F₂ a u c| := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        calc |∑ a, (m a * F₁ a u c - m a * F₂ a u c)|
            ≤ ∑ a, |m a * F₁ a u c - m a * F₂ a u c| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a, m a * |F₁ a u c - F₂ a u c| := Finset.sum_congr rfl fun a _ ↦ by
              rw [← mul_sub, abs_mul, abs_of_nonneg (hm0 a)]
      calc (1 / 2 : ℝ) * ∑ c : Fin k, |(∑ a, m a * F₁ a u c) - (∑ a, m a * F₂ a u c)|
          ≤ (1 / 2 : ℝ) * ∑ c : Fin k, ∑ a : α, m a * |F₁ a u c - F₂ a u c| :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = ∑ a, m a * tvDistVec (F₁ a u) (F₂ a u) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [tvDistVec_apply, ← Finset.mul_sum]; ring
    calc ∑ u ∈ U, tvDistVec (fun c ↦ ∑ a, m a * F₁ a u c) (fun c ↦ ∑ a, m a * F₂ a u c)
        ≤ ∑ u ∈ U, ∑ a, m a * tvDistVec (F₁ a u) (F₂ a u) := Finset.sum_le_sum fun u _ ↦ hpt u
      _ = ∑ a, m a * ∑ u ∈ U, tvDistVec (F₁ a u) (F₂ a u) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a, m a * M_diag := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rcases eq_or_lt_of_le (hm0 a) with ha0 | hapos
          · simp [← ha0]
          · exact mul_le_mul_of_nonneg_left (hdiag a hapos) hapos.le
      _ = (∑ a, m a) * M_diag := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * M_diag := mul_le_mul_of_nonneg_right hsum_m_le hM_diag_nn
      _ = M_diag := one_mul M_diag
  have hoff_term :
      ∑ u ∈ U, tvDistVec (fun c ↦ ∑ a, rp a * F₁ a u c) (fun c ↦ ∑ b, rq b * F₂ b u c) ≤
        t * M_off := by
    rcases eq_or_lt_of_le (tvDistVec_nonneg p q) with ht0 | htpos
    · have ht0' : t = 0 := ht0.symm
      have hrp_zero : ∀ a, rp a = 0 := fun a ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hrp0 x).mp (hsum_rp.trans ht0') a
          (Finset.mem_univ a)
      have hrq_zero : ∀ b, rq b = 0 := fun b ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hrq0 x).mp (hsum_rq.trans ht0') b
          (Finset.mem_univ b)
      simp [ht0', hrp_zero, hrq_zero]
    · have hpt (u : W) :
          tvDistVec (fun c ↦ ∑ a, rp a * F₁ a u c) (fun c ↦ ∑ b, rq b * F₂ b u c) ≤
            (1 / t) * ∑ a, ∑ b, rp a * rq b * tvDistVec (F₁ a u) (F₂ b u) := by
        rw [tvDistVec_apply]
        have hdiff (c : Fin k) :
            (∑ a, rp a * F₁ a u c) - (∑ b, rq b * F₂ b u c) =
              (1 / t) * ∑ a, ∑ b, rp a * rq b * (F₁ a u c - F₂ b u c) := by
          have h1 : ∑ a, ∑ b, rp a * rq b * F₁ a u c = t * ∑ a, rp a * F₁ a u c := by
            calc ∑ a, ∑ b, rp a * rq b * F₁ a u c
                = ∑ a, (rp a * F₁ a u c) * ∑ b, rq b := Finset.sum_congr rfl fun a _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
              _ = t * ∑ a, rp a * F₁ a u c := by rw [hsum_rq, ← Finset.sum_mul, mul_comm]
          have h2 : ∑ a, ∑ b, rp a * rq b * F₂ b u c = t * ∑ b, rq b * F₂ b u c := by
            rw [Finset.sum_comm]
            calc ∑ b, ∑ a, rp a * rq b * F₂ b u c
                = ∑ b, (rq b * F₂ b u c) * ∑ a, rp a := Finset.sum_congr rfl fun b _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
              _ = t * ∑ b, rq b * F₂ b u c := by rw [hsum_rp, ← Finset.sum_mul, mul_comm]
          simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]
          have htne : t ≠ 0 := htpos.ne'
          rw [← mul_sub, ← mul_assoc, one_div_mul_cancel htne, one_mul]
        have hsum_abs :
            ∑ c : Fin k, |(∑ a, rp a * F₁ a u c) - (∑ b, rq b * F₂ b u c)| ≤
              (1 / t) * ∑ a, ∑ b, rp a * rq b * ∑ c : Fin k, |F₁ a u c - F₂ b u c| := by
          calc ∑ c : Fin k, |(∑ a, rp a * F₁ a u c) - (∑ b, rq b * F₂ b u c)|
              = ∑ c : Fin k, |(1 / t) * ∑ a, ∑ b, rp a * rq b * (F₁ a u c - F₂ b u c)| :=
                Finset.sum_congr rfl fun c _ ↦ by rw [hdiff c]
            _ ≤ ∑ c : Fin k, (1 / t) * ∑ a, ∑ b, rp a * rq b * |F₁ a u c - F₂ b u c| := by
                refine Finset.sum_le_sum fun c _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t)]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
                rw [abs_mul, abs_of_nonneg (mul_nonneg (hrp0 a) (hrq0 b))]
            _ = (1 / t) * ∑ a, ∑ b, rp a * rq b * ∑ c : Fin k, |F₁ a u c - F₂ b u c| := by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
        calc (1 / 2 : ℝ) * ∑ c : Fin k, |(∑ a, rp a * F₁ a u c) - (∑ b, rq b * F₂ b u c)|
            ≤ (1 / 2 : ℝ) *
                ((1 / t) * ∑ a, ∑ b, rp a * rq b * ∑ c : Fin k, |F₁ a u c - F₂ b u c|) :=
              mul_le_mul_of_nonneg_left hsum_abs (by norm_num)
          _ = (1 / t) * ∑ a, ∑ b, rp a * rq b * tvDistVec (F₁ a u) (F₂ b u) := by
              rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
              refine congrArg ((1 / t) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [tvDistVec_apply]; ring
      calc ∑ u ∈ U, tvDistVec (fun c ↦ ∑ a, rp a * F₁ a u c) (fun c ↦ ∑ b, rq b * F₂ b u c)
          ≤ ∑ u ∈ U, (1 / t) * ∑ a, ∑ b, rp a * rq b * tvDistVec (F₁ a u) (F₂ b u) :=
            Finset.sum_le_sum fun u _ ↦ hpt u
        _ = (1 / t) * ∑ a, ∑ b, rp a * rq b * ∑ u ∈ U, tvDistVec (F₁ a u) (F₂ b u) := by
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / t) * ∑ a, ∑ b, rp a * rq b * M_off := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
              Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)
            rcases eq_or_lt_of_le (hrp0 a) with ha0 | hapos
            · simp [← ha0]
            · rcases eq_or_lt_of_le (hrq0 b) with hb0 | hbpos
              · simp [← hb0]
              · have hpa : 0 < p a := by linarith [hm0 a, show m a ≤ p a from min_le_left _ _]
                have hqb : 0 < q b := by linarith [hm0 b, show m b ≤ q b from min_le_right _ _]
                exact mul_le_mul_of_nonneg_left (hoff a b hpa hqb) (mul_nonneg (hrp0 a) (hrq0 b))
        _ = t * M_off := by
            have htne : t ≠ 0 := htpos.ne'
            have hsum_prod : (∑ a, ∑ b, rp a * rq b * M_off) = (t * t) * M_off := by
              simp_rw [← Finset.sum_mul]
              rw [show (∑ a, ∑ b, rp a * rq b) = t * t from by
                calc ∑ a, ∑ b, rp a * rq b = ∑ a, rp a * ∑ b, rq b :=
                      Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
                  _ = t * t := by simp_rw [hsum_rq, ← Finset.sum_mul, hsum_rp]]
            rw [hsum_prod]; field_simp [htne]
  have htri :
      ∑ u ∈ U, tvDistVec (fun c ↦ ∑ a, p a * F₁ a u c) (fun c ↦ ∑ b, q b * F₂ b u c) ≤
        ∑ u ∈ U, (tvDistVec (fun c ↦ ∑ a, m a * F₁ a u c) (fun c ↦ ∑ a, m a * F₂ a u c) +
          tvDistVec (fun c ↦ ∑ a, rp a * F₁ a u c) (fun c ↦ ∑ b, rq b * F₂ b u c)) := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [tvDistVec_apply, tvDistVec_apply, tvDistVec_apply, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) (by norm_num)
    have hp_eq : ∑ a, p a * F₁ a u c = (∑ a, m a * F₁ a u c) + ∑ a, rp a * F₁ a u c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [rp]; ring
    have hq_eq : ∑ b, q b * F₂ b u c = (∑ a, m a * F₂ a u c) + ∑ b, rq b * F₂ b u c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; dsimp only [rq]; ring
    rw [hp_eq, hq_eq]
    calc |(∑ a, m a * F₁ a u c + ∑ a, rp a * F₁ a u c) -
            (∑ a, m a * F₂ a u c + ∑ b, rq b * F₂ b u c)|
        = |(∑ a, m a * F₁ a u c - ∑ a, m a * F₂ a u c) +
            (∑ a, rp a * F₁ a u c - ∑ b, rq b * F₂ b u c)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rw [Finset.sum_add_distrib] at htri
  linarith

lemma listColoringMarginal_component_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {q : ℕ} {L : W → Finset (Fin q)}
    (C : Set W) [DecidablePred (· ∈ C)] (hC : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C)
    {S : Finset W} {σ : S → Fin q} (hσ : IsFeasiblePinning H L S σ)
    {S_C : Finset C} (hSC : ∀ x : C, x.1 ∈ S ↔ x ∈ S_C)
    {σ_C : S_C → Fin q} (hσC : ∀ (x : S_C) (hx : x.1.1 ∈ S), σ_C x = σ ⟨x.1.1, hx⟩)
    {w : W} (hw : w ∈ C) (c : Fin q) :
    listColoringMarginal H L S σ w c =
      listColoringMarginal (H.induce C) (fun x ↦ L x.1) S_C σ_C ⟨w, hw⟩ c := by
  classical
  let P₁ : (C → Fin q) → Prop := fun g₁ ↦ ∀ x : S_C, g₁ x.1 = σ_C x
  let P₂ : ({y : W // y ∉ C} → Fin q) → Prop :=
    fun g₂ ↦ ∀ y : {y : W // y ∉ C}, ∀ hy : y.1 ∈ S, g₂ y = σ ⟨y.1, hy⟩
  have hsplit_cond : ∀ g : W → Fin q,
      (∀ x : S, g x.1 = σ x) ↔ P₁ (fun x ↦ g x.1) ∧ P₂ (fun y ↦ g y.1) := fun g ↦ by
    refine ⟨fun hg ↦ ⟨fun x ↦ ?_, fun y hy ↦ hg ⟨y.1, hy⟩⟩, fun ⟨h₁, h₂⟩ z ↦ ?_⟩
    · have hxS : x.1.1 ∈ S := (hSC x.1).mpr x.2
      exact (hg ⟨x.1.1, hxS⟩).trans (hσC x hxS).symm
    · by_cases hzC : z.1 ∈ C
      · have hzSC : (⟨z.1, hzC⟩ : C) ∈ S_C := (hSC ⟨z.1, hzC⟩).mp z.2
        exact (h₁ ⟨⟨z.1, hzC⟩, hzSC⟩).trans (hσC ⟨⟨z.1, hzC⟩, hzSC⟩ z.2)
      · exact h₂ ⟨z.1, hzC⟩ z.2
  have hnum_split := card_properListColorings_split L C hC
    (fun g₁ ↦ g₁ ⟨w, hw⟩ = c ∧ P₁ g₁) P₂
  have hden_split := card_properListColorings_split L C hC P₁ P₂
  have hlhs_num : (pinExtensions H L S σ).filter (fun g ↦ g w = c) =
      (properListColorings H L).filter fun g ↦
        (g w = c ∧ P₁ (fun x ↦ g x.1)) ∧ P₂ (fun y ↦ g y.1) := by
    ext g; simp only [Finset.mem_filter, pinExtensions_eq_filter, hsplit_cond g]; tauto
  have hrhs_num :
      (pinExtensions (H.induce C) (fun x ↦ L x.1) S_C σ_C).filter (fun g₁ ↦ g₁ ⟨w, hw⟩ = c) =
        (properListColorings (H.induce C) (fun x ↦ L x.1)).filter
          (fun g₁ ↦ g₁ ⟨w, hw⟩ = c ∧ P₁ g₁) := by
    ext g₁; simp only [Finset.mem_filter, pinExtensions_eq_filter, P₁]; tauto
  have hlhs_den : pinExtensions H L S σ =
      (properListColorings H L).filter fun g ↦ P₁ (fun x ↦ g x.1) ∧ P₂ (fun y ↦ g y.1) := by
    ext g; simp only [Finset.mem_filter, pinExtensions_eq_filter, hsplit_cond g]
  have hrhs_den : pinExtensions (H.induce C) (fun x ↦ L x.1) S_C σ_C =
      (properListColorings (H.induce C) (fun x ↦ L x.1)).filter P₁ := by
    ext g₁; simp only [Finset.mem_filter, pinExtensions_eq_filter, P₁]
  obtain ⟨g₀, hg₀, hg₀σ⟩ := hσ
  have hN₂_pos : (0 : ℝ) <
      ((properListColorings (H.induce {y : W | y ∉ C}) (fun y ↦ L y.1)).filter P₂).card := by
    refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun y ↦ g₀ y.1, ?_⟩)
    rw [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff]
    exact ⟨⟨fun y ↦ hg₀.1 y.1, fun _ _ h ↦ hg₀.2 _ _ h⟩, fun y hy ↦ hg₀σ ⟨y.1, hy⟩⟩
  rw [listColoringMarginal_eq_div, listColoringMarginal_eq_div,
    hlhs_num, hrhs_num, hnum_split, hlhs_den, hrhs_den, hden_split]
  push_cast
  rw [mul_div_mul_right _ _ hN₂_pos.ne']

lemma restrict_mem_effectiveList {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {Λ : Finset V} {π : Λ → Fin q} {f : V → Fin q}
    (hf : IsProperListColoring G L f) (hfπ : ∀ x : Λ, f x.1 = π x) :
    (fun x : {y : V | y ∉ Λ} ↦ f x.1) ∈
      properListColorings (G.induce {y : V | y ∉ Λ}) (fun x ↦ effectiveList G L Λ π x.1) := by
  rw [mem_properListColorings, isProperListColoring_iff]
  refine ⟨fun x ↦ mem_effectiveList_iff.mpr ⟨hf.1 x.1, fun z hadj ↦ ?_⟩,
    fun x y hxy ↦ hf.2 x.1 y.1 hxy⟩
  rw [← hfπ z]
  exact (hf.2 x.1 z.1 hadj).symm

lemma isTree_induce_reachable {W : Type*} {H : SimpleGraph W}
    (hH : H.IsAcyclic) (v₀ : W) :
    (H.induce {y : W | H.Reachable v₀ y}).IsTree := by
  have : Nonempty {y : W | H.Reachable v₀ y} := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hH.induce _⟩
  have hreach : ∀ c : {y : W | H.Reachable v₀ y},
      (H.induce {y : W | H.Reachable v₀ y}).Reachable
        ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ c := fun ⟨c, ⟨w⟩⟩ ↦ by
    have lift : ∀ {u d : W} (p : H.Walk u d) (hu : H.Reachable v₀ u),
        (H.induce {y : W | H.Reachable v₀ y}).Reachable ⟨u, hu⟩
          ⟨d, hu.trans p.reachable⟩ := by
      intro u d p; induction p with
      | nil => intro hu; exact SimpleGraph.Reachable.refl _
      | @cons a b c' hadj q ih =>
        intro hu
        exact (show (H.induce {y : W | H.Reachable v₀ y}).Adj ⟨a, hu⟩
            ⟨b, hu.trans hadj.reachable⟩ from hadj).reachable.trans
          (ih (hu.trans hadj.reachable))
    exact lift w (SimpleGraph.Reachable.refl v₀)
  exact (hreach a).symm.trans (hreach b)

lemma edist_eq_induce_reachable {V : Type*} {F : SimpleGraph V}
    (hF : F.IsAcyclic) {S : Set V} {v₀ : S}
    (u : {y : S | (F.induce S).Reachable v₀ y}) :
    F.edist v₀.1 u.1.1 =
      ((F.induce S).induce {y : S | (F.induce S).Reachable v₀ y}).edist
        ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ u := by
  let H := F.induce S
  let C : Set S := {y | H.Reachable v₀ y}
  let T_v := H.induce C
  have hTv : T_v.IsTree := isTree_induce_reachable (hF.induce S) v₀
  let v_T : C := ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
  let p := treePath hTv v_T u
  have hp : p.IsPath := treePath_isPath hTv v_T u
  let hom : T_v →g F := (Embedding.induce S).toHom.comp (Embedding.induce C).toHom
  have hpF : (p.map hom).IsPath := hp.map (Subtype.val_injective.comp Subtype.val_injective)
  calc F.edist v₀.1 u.1.1
      = F.edist (hom v_T) (hom u) := rfl
    _ = ((p.map hom).length : ℕ∞) := isAcyclic_edist_eq_length_of_isPath_local hF hpF
    _ = (p.length : ℕ∞) := by rw [Walk.length_map]
    _ = T_v.edist v_T u := (edist_eq_length_of_isPath hTv hp).symm

lemma degree_induce_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    (x : S) : (G.induce S).degree x ≤ G.degree x.1 := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun y hy ↦ (G.mem_neighborFinset x.1 y.1).mpr
      (((G.induce S).mem_neighborFinset x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h)

lemma degree_induce_eq_of_adj_closed {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {S : Set W} [DecidablePred (· ∈ S)]
    (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) (x : S) :
    (H.induce S).degree x = H.degree x.1 := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun (y : S) _ ↦ y.1)
    (fun y hy ↦ (H.mem_neighborFinset x.1 y.1).mpr
      (((H.induce S).mem_neighborFinset x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
  have hadj : H.Adj x.1 y := (H.mem_neighborFinset x.1 y).mp hy
  have hyS : y ∈ S := hS x.1 x.2 y hadj
  exact ⟨⟨y, hyS⟩, ((H.induce S).mem_neighborFinset x ⟨y, hyS⟩).mpr hadj, rfl⟩

private lemma degree_congr_inst_local {W : Type*} (G : SimpleGraph W) (x : W)
    (inst₁ inst₂ : Fintype (G.neighborSet x)) :
    @SimpleGraph.degree W G x inst₁ = @SimpleGraph.degree W G x inst₂ := by
  cases Subsingleton.elim inst₁ inst₂; rfl

lemma effectiveList_induce_degree_slack {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {q M : ℕ} (L : V → Finset (Fin q))
    (hL : ∀ x : V, F.degree x + M ≤ (L x).card) (Λ : Finset V) (π : Λ → Fin q)
    (x : {x : V | x ∉ Λ}) {inst : Fintype ((F.induce {x : V | x ∉ Λ}).neighborSet x)} :
    @SimpleGraph.degree _ (F.induce {x : V | x ∉ Λ}) x inst + M ≤
      (effectiveList F L Λ π x.1).card := by
  rcases x with ⟨x, hx⟩
  have hLx := hL x
  dsimp only
  let dF₀ := F.degree x
  let dI₀ := @SimpleGraph.degree _ (F.induce {x : V | x ∉ Λ}) ⟨x, hx⟩ inst
  have hdegF : ∀ instA, @SimpleGraph.degree V F x instA = dF₀ :=
    fun instA ↦ degree_congr_inst_local F x instA _
  have hdegI : ∀ instB,
      @SimpleGraph.degree _ (F.induce {x : V | x ∉ Λ}) ⟨x, hx⟩ instB = dI₀ :=
    fun instB ↦ degree_congr_inst_local (F.induce {x : V | x ∉ Λ}) ⟨x, hx⟩ instB inst
  classical
  have hslack := effectiveList_degree_slack F L Λ π hx
  rw [hdegI _, hdegF _] at hslack
  change dI₀ + M ≤ (effectiveList F L Λ π x).card
  change dF₀ + M ≤ (L x).card at hLx
  omega

lemma unpinnedMarginal_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) {q : ℕ}
    (L₂ : V₂ → Finset (Fin q)) (v : V₁) (c : Fin q) :
    unpinnedMarginal G₁ (fun x ↦ L₂ (e x)) v c = unpinnedMarginal G₂ L₂ (e v) c := by
  have hcard : ∀ (P : (V₂ → Fin q) → Prop) [DecidablePred P],
      ((properListColorings G₁ (fun x ↦ L₂ (e x))).filter
        (fun f ↦ P (fun y ↦ f (e.symm y)))).card =
        ((properListColorings G₂ L₂).filter P).card := fun P _ ↦
    Finset.card_bij (fun f _ y ↦ f (e.symm y))
      (fun f hf ↦ by
        simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff] at hf ⊢
        exact ⟨⟨fun y ↦ by simpa using hf.1.1 (e.symm y),
          fun x y hxy ↦ hf.1.2 _ _ (e.symm.map_adj_iff.mpr hxy)⟩, hf.2⟩)
      (fun f₁ _ f₂ _ h ↦ funext fun x ↦ by simpa using congr_fun h (e x))
      (fun g hg ↦ ⟨fun x ↦ g (e x), by
        simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff] at hg ⊢
        exact ⟨⟨fun x ↦ hg.1.1 (e x), fun x y hxy ↦ hg.1.2 _ _ (e.map_adj_iff.mpr hxy)⟩,
          by simpa using hg.2⟩, funext fun y ↦ by simp⟩)
  have h1 : ((properListColorings G₁ (fun x ↦ L₂ (e x))).filter (fun f ↦ f v = c)).card =
      ((properListColorings G₂ L₂).filter (fun g ↦ g (e v) = c)).card := by
    simpa using hcard (fun g ↦ g (e v) = c)
  have h2 : (properListColorings G₁ (fun x ↦ L₂ (e x))).card =
      (properListColorings G₂ L₂).card := by simpa using hcard (fun _ ↦ True)
  simp only [unpinnedMarginal_eq_div, h1, h2]

private lemma sum_sphereFinset_succ_local {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (n : ℕ) (g : V → ℝ)
    [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    ∑ u ∈ sphereFinset T r (n + 1), g u =
      ∑ w ∈ (T.neighborFinset r).attach,
        ∑ u ∈ sphereFinset (T.induce (subtreeVerts T r w.1))
          ⟨w.1, mem_subtreeVerts_self hT r w.1⟩ n, g u.1 := by
  classical
  let emb : ∀ w : {x // x ∈ T.neighborFinset r},
      subtreeVerts T r w.1 ↪ V := fun _ ↦ ⟨Subtype.val, Subtype.coe_injective⟩
  have hpart : sphereFinset T r (n + 1) =
      (T.neighborFinset r).attach.biUnion fun w ↦
        (sphereFinset (T.induce (subtreeVerts T r w.1))
          ⟨w.1, mem_subtreeVerts_self hT r w.1⟩ n).map (emb w) := by
    ext u; simp only [mem_sphereFinset_iff, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_map, Subtype.exists, emb, Function.Embedding.coeFn_mk]
    refine ⟨fun hed ↦ ?_, fun ⟨w, hw, _, huw, hed, h⟩ ↦ ?_⟩
    · have hur : u ≠ r := fun h ↦ by
        subst h; rw [SimpleGraph.edist_self] at hed
        exact Nat.succ_ne_zero n (Nat.cast_injective (R := ℕ∞) (by simpa using hed.symm))
      obtain ⟨w, ⟨hw, huw⟩, _⟩ := exists_unique_branch_of_ne hT hur
      refine ⟨w, hw, u, huw, ?_, rfl⟩
      have h1 := subtreeVerts_branch_edist hT ((T.mem_neighborFinset r w).mp hw) huw
      have hTw := subtreeVerts_isTree (T := T) (r := r) (x := w) hT
      rw [hed, edist_eq_length_of_isPath hTw (treePath_isPath hTw _ _), length_treePath] at h1
      rw [edist_eq_length_of_isPath hTw (treePath_isPath hTw _ _), length_treePath]
      have h1' : n + 1 = 1 + (T.induce (subtreeVerts T r w)).dist
          ⟨w, mem_subtreeVerts_self hT r w⟩ ⟨u, huw⟩ := by exact_mod_cast h1
      exact congr_arg ((↑) : ℕ → ℕ∞) (by omega)
    · subst h; rw [subtreeVerts_branch_edist hT ((T.mem_neighborFinset r w).mp hw) huw, hed]
      exact congr_arg ((↑) : ℕ → ℕ∞) (Nat.add_comm 1 n)
  rw [hpart, Finset.sum_biUnion fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hu₁ hu₂
    rcases hu₁ with ⟨⟨v₁, h1⟩, _, rfl⟩; rcases hu₂ with ⟨⟨_, h2⟩, _, heq⟩; dsimp only at heq
    subst heq; exact subtreeVerts_branch_disjoint hT ((T.mem_neighborFinset r w₁.1).mp w₁.2)
      ((T.mem_neighborFinset r w₂.1).mp w₂.2) (fun h ↦ hne (Subtype.ext h)) h1 h2]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_map _ _ _

private lemma effectiveList_singleton_subtreeVerts_local {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℕ} (L : V → Finset (Fin q))
    {r w : V} (hadj : T.Adj r w) (a : Fin q) {x : V} (hx : x ∈ subtreeVerts T r w) :
    effectiveList T L {r} (fun _ ↦ a) x = if x = w then (L w).erase a else L x := by
  ext c; rw [mem_effectiveList_iff]
  by_cases hxw : x = w
  · subst hxw
    simp only [↓reduceIte, Finset.mem_erase, ne_eq, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun ⟨hcL, hne⟩ ↦ ⟨Ne.symm (hne r rfl hadj.symm), hcL⟩,
      fun ⟨hca, hcL⟩ ↦ ⟨hcL, fun _ _ _ ↦ Ne.symm hca⟩⟩
  · simp only [hxw, ↓reduceIte, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun hcL ↦ ⟨hcL, fun z hzr hxz ↦
      False.elim (hxw (adj_root_mem_branch_eq hT hadj hx (hzr ▸ hxz).symm))⟩⟩

private lemma filter_ne_eq_properListColorings_effectiveList_local {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℕ}
    (L : V → Finset (Fin q)) {r w : V} (hadj : T.Adj r w) (a : Fin q)
    [DecidablePred (· ∈ subtreeVerts T r w)] :
    (properListColorings (T.induce (subtreeVerts T r w)) (fun x ↦ L x.1)).filter
        (fun g ↦ g ⟨w, mem_subtreeVerts_self hT r w⟩ ≠ a) =
      properListColorings (T.induce (subtreeVerts T r w))
        (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1) := by
  ext g; simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff]
  constructor
  · rintro ⟨⟨hgL, hgAdj⟩, hgw⟩; refine ⟨fun ⟨x, hx⟩ ↦ ?_, hgAdj⟩
    rw [effectiveList_singleton_subtreeVerts_local hT L hadj a hx]
    split_ifs with hxw
    · subst hxw; exact Finset.mem_erase.mpr ⟨hgw, hgL _⟩
    · exact hgL ⟨x, hx⟩
  · rintro ⟨hgEff, hgAdj⟩; refine ⟨⟨fun x ↦ (mem_effectiveList_iff.mp (hgEff x)).1, hgAdj⟩, ?_⟩
    have hw := hgEff ⟨w, mem_subtreeVerts_self hT r w⟩
    rw [effectiveList_singleton_subtreeVerts_local hT L hadj a
      (mem_subtreeVerts_self hT r w)] at hw
    simp only [↓reduceIte, Finset.mem_erase, ne_eq] at hw; exact hw.1

private lemma subtree_child_cond_marginal_eq_mixture {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q M : ℕ} (hM : 1 ≤ M)
    (L : V → Finset (Fin q)) (hL : ∀ x : V, T.degree x + M ≤ (L x).card)
    (r : V) {w : V} (hw : w ∈ T.neighborFinset r) (u : subtreeVerts T r w)
    {a : Fin q} (ha : a ∈ L r) (c : Fin q) [DecidablePred (· ∈ subtreeVerts T r w)] :
    let Tw := T.induce (subtreeVerts T r w)
    let Lw : subtreeVerts T r w → Finset (Fin q) := fun x ↦ L x.1
    let w₀ : subtreeVerts T r w := ⟨w, mem_subtreeVerts_self hT r w⟩
    let pw := unpinnedMarginal Tw Lw w₀
    1 - pw a ≠ 0 ∧
      listColoringMarginal T L {r} (fun _ ↦ a) u.1 c =
        ∑ e : Fin q, (if e = a then 0 else pw e / (1 - pw a)) *
          listColoringMarginal Tw Lw {w₀} (fun _ ↦ e) u c := by
  intro Tw Lw w₀ pw
  have hNe : (properListColorings T L).Nonempty :=
    card_properListColorings_nonempty_of_degree_lt T L fun x ↦ by have := hL x; omega
  have hTw_ne : (properListColorings Tw Lw).Nonempty :=
    properListColorings_induce_nonempty hNe (subtreeVerts T r w)
  have hpw_le : pw a ≤ 1 / ((M : ℝ) + 1) :=
    tree_nonroot_marginal_le hT L r hM (fun x _ ↦ hL x) hw a
  have h1m : 0 < 1 - pw a := by
    have hlt : 1 / ((M : ℝ) + 1) < 1 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have ha_feas : ∃ f ∈ properListColorings T L, f r = a :=
    exists_properListColoring_pin_single_of_degree_lt T L r ha
      (fun x _ ↦ by have := hL x; omega)
  have hadj : T.Adj r w := (T.mem_neighborFinset r w).mp hw
  have hmarg_sub := listColoringMarginal_root_subtree_eq hT hNe hw u.2 ha_feas c
  rw [hmarg_sub, unpinnedMarginal_eq_div]
  have hnum_eff :
      (((properListColorings Tw (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1)).filter
        fun g ↦ g u = c).card : ℝ) =
      (((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a ∧ g u = c).card : ℝ) := by
    congr 2; rw [← filter_ne_eq_properListColorings_effectiveList_local hT L hadj a,
      Finset.filter_filter]
  have hden_eff :
      ((properListColorings Tw (fun x ↦ effectiveList T L {r} (fun _ ↦ a) x.1)).card : ℝ) =
      (((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a).card : ℝ) := by
    congr 2; exact (filter_ne_eq_properListColorings_effectiveList_local hT L hadj a).symm
  have hNw_pos : (0 : ℝ) < (properListColorings Tw Lw).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hTw_ne)
  have hden_eq :
      (((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a).card : ℝ) /
        ((properListColorings Tw Lw).card : ℝ) = 1 - pw a := by
    have hadd := Finset.card_filter_add_card_filter_not (s := properListColorings Tw Lw)
      (fun g ↦ g w₀ = a)
    have hcast : (((properListColorings Tw Lw).filter fun g ↦ g w₀ = a).card : ℝ) +
        (((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a).card : ℝ) =
        ((properListColorings Tw Lw).card : ℝ) := by exact_mod_cast hadd
    rw [show pw a = (((properListColorings Tw Lw).filter fun g ↦ g w₀ = a).card : ℝ) /
        ((properListColorings Tw Lw).card : ℝ) from rfl]
    field_simp [hNw_pos.ne']
    linarith
  have hnum_sum :
      (((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a ∧ g u = c).card : ℝ) /
        ((properListColorings Tw Lw).card : ℝ) =
      ∑ e : Fin q, (if e = a then 0 else pw e) *
        listColoringMarginal Tw Lw {w₀} (fun _ ↦ e) u c := by
    have hcard_sum :
        ((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a ∧ g u = c).card =
        ∑ e : Fin q, if e = a then 0 else
          ((properListColorings Tw Lw).filter fun g ↦ g w₀ = e ∧ g u = c).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun g : subtreeVerts T r w → Fin q ↦ g w₀)
        (s := (properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a ∧ g u = c)
        (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hea : e = a
      · subst hea; simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g hg hgw; exact (Finset.mem_filter.mp hg).2.1 hgw
      · simp only [hea, ↓reduceIte]; congr 1; ext g
        simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ ↦ ⟨h1, h4, h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2 ▸ hea, h3⟩, h2⟩⟩
    rw [hcard_sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hea : e = a
    · simp [hea]
    · simp only [hea, ↓reduceIte]
      have hj : (((properListColorings Tw Lw).filter fun g ↦ g w₀ = e ∧ g u = c).card : ℝ) /
          ((properListColorings Tw Lw).card : ℝ) = unpinnedJointMarginal Tw Lw w₀ u e c := rfl
      rw [hj, unpinnedJointMarginal_eq_mul_listColoringMarginal]
  refine ⟨h1m.ne', ?_⟩
  rw [hnum_eff, hden_eff, ← div_div_div_cancel_right₀ hNw_pos.ne'
    (((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a ∧ g u = c).card : ℝ)
    (((properListColorings Tw Lw).filter fun g ↦ g w₀ ≠ a).card : ℝ),
    hden_eq, hnum_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hea : e = a <;> [simp [hea]; (simp only [hea, ↓reduceIte]; ring)]

private lemma sum_ite_eq_zero_sub_local {q : ℕ} (p : Fin q → ℝ) (z : Fin q) :
    (∑ e : Fin q, if e = z then (0 : ℝ) else p e) = (∑ e : Fin q, p e) - p z := by
  have hite : ∀ e : Fin q, (if e = z then (0 : ℝ) else p e) = p e - if e = z then p e else 0 :=
    fun e ↦ by by_cases he : e = z <;> simp [he]
  simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

private lemma tvDistVec_cond_erase_le {q M : ℕ} (hM : 1 ≤ M) (p : Fin q → ℝ)
    (hp0 : ∀ c, 0 ≤ p c) (hpM : ∀ c, p c ≤ 1 / ((M : ℝ) + 1)) (hp1 : ∑ c, p c = 1)
    (a b : Fin q) :
    tvDistVec (fun e ↦ if e = a then 0 else p e / (1 - p a))
        (fun e ↦ if e = b then 0 else p e / (1 - p b)) ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlt1 : 1 / ((M : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1p : ∀ c, 0 < 1 - p c := fun c ↦ by linarith [hpM c]
  have hratio_le : ∀ x y, p x ≤ 1 / ((M : ℝ) + 1) → p y ≤ 1 / ((M : ℝ) + 1) →
      p x / (1 - p y) ≤ 1 / (M : ℝ) := fun x y hx hy ↦ by
    have hden : (M : ℝ) / ((M : ℝ) + 1) ≤ 1 - p y := by
      have : 1 - 1 / ((M : ℝ) + 1) = (M : ℝ) / ((M : ℝ) + 1) := by field_simp; ring
      linarith
    have hden_pos : 0 < (M : ℝ) / ((M : ℝ) + 1) := by positivity
    calc p x / (1 - p y)
        ≤ (1 / ((M : ℝ) + 1)) / (1 - p y) := div_le_div_of_nonneg_right hx (h1p y).le
      _ ≤ (1 / ((M : ℝ) + 1)) / ((M : ℝ) / ((M : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = 1 / (M : ℝ) := by field_simp
  by_cases hab : a = b
  · subst hab; simp
  · have aux : ∀ {x y : Fin q}, x ≠ y → p x ≤ p y →
        tvDistVec (fun e ↦ if e = x then 0 else p e / (1 - p x))
          (fun e ↦ if e = y then 0 else p e / (1 - p y)) ≤ 1 / (M : ℝ) := by
      intro x y hxy hpxy
      let αx : Fin q → ℝ := fun e ↦ if e = x then 0 else p e / (1 - p x)
      let αy : Fin q → ℝ := fun e ↦ if e = y then 0 else p e / (1 - p y)
      have hsum_cond : ∀ z : Fin q,
          (∑ e, if e = z then (0 : ℝ) else p e / (1 - p z)) = 1 := fun z ↦ by
        have hdiv : (∑ e, if e = z then (0 : ℝ) else p e / (1 - p z)) =
            (∑ e, if e = z then (0 : ℝ) else p e) / (1 - p z) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hez : e = z <;> simp [hez]
        rw [hdiv, sum_ite_eq_zero_sub_local p z, hp1, div_self (h1p z).ne']
      rw [← max_sub_zero_sum_eq_two_mul_tvDistVec (hsum_cond x) (hsum_cond y)]
      have hterm : ∀ e : Fin q,
          max (αx e - αy e) 0 = if e = y then p y / (1 - p x) else 0 := fun e ↦ by
        by_cases hey : e = y
        · subst hey; simp only [αx, αy, hxy.symm, ↓reduceIte, sub_zero]
          exact max_eq_left (div_nonneg (hp0 e) (h1p x).le)
        · simp only [hey, ↓reduceIte]
          by_cases hex : e = x
          · subst hex; simp only [αx, αy, hxy, ↓reduceIte, zero_sub]
            exact max_eq_right (neg_nonpos.mpr (div_nonneg (hp0 e) (h1p y).le))
          · simp only [αx, αy, hex, hey, ↓reduceIte]
            exact max_eq_right (sub_nonpos.mpr (div_le_div_of_nonneg_left (hp0 e) (h1p y)
              (by linarith)))
      rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      exact hratio_le y x (hpM y) (hpM x)
    rcases le_total (p a) (p b) with h | h
    · exact aux hab h
    · rw [tvDistVec_comm]; exact aux (Ne.symm hab) h

private lemma tree_unpinned_refined_tid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η d : ℝ} {q D : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ))
    (L : V → Finset (Fin q)) (hΔ : ∀ x : V, T.degree x ≤ D)
    (hL : ∀ x : V, T.degree x + (q - D) ≤ (L x).card)
    (r : V) {a b : Fin q} (ha : a ∈ L r) (hb : b ∈ L r) {k : ℕ} (hk : 2 ≤ k) :
    ∑ u ∈ sphereFinset T r k,
      tvDistVec (listColoringMarginal T L {r} (fun _ ↦ a) u)
        (listColoringMarginal T L {r} (fun _ ↦ b) u) ≤
      (3 * localConstB η * Real.exp (η / 16) / η) *
        Real.sqrt D * Real.exp (-(k : ℝ) * η / 16) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨_, _, _, _, _, _, hqD8, _, hrat_le⟩ :=
    weak_param_delta_bounds hη₀ hη₁ hD_lb hD_ub hq
  have hqD1 : 1 ≤ q - D := by omega
  have hqD_pos : (0 : ℝ) < ((q - D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - D)
  have hNe : (properListColorings T L).Nonempty :=
    card_properListColorings_nonempty_of_degree_lt T L fun x ↦ by have := hL x; omega
  rw [sum_sphereFinset_succ_local hT r (m + 1)]
  have hbranch : ∀ w ∈ (T.neighborFinset r).attach,
      ∑ u ∈ sphereFinset (T.induce (subtreeVerts T r w.1))
        ⟨w.1, mem_subtreeVerts_self hT r w.1⟩ (m + 1),
        tvDistVec (listColoringMarginal T L {r} (fun _ ↦ a) u.1)
          (listColoringMarginal T L {r} (fun _ ↦ b) u.1) ≤
      (1 / ((q - D : ℕ) : ℝ)) *
        (localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 1)) := by
    intro w _
    let Tw := T.induce (subtreeVerts T r w.1)
    let Lw : subtreeVerts T r w.1 → Finset (Fin q) := fun x ↦ L x.1
    let w₀ : subtreeVerts T r w.1 := ⟨w.1, mem_subtreeVerts_self hT r w.1⟩
    let pw := unpinnedMarginal Tw Lw w₀
    have hTw : Tw.IsTree := subtreeVerts_isTree (T := T) (r := r) (x := w.1) hT
    have hTw_ne : (properListColorings Tw Lw).Nonempty :=
      properListColorings_induce_nonempty hNe (subtreeVerts T r w.1)
    have hpw0 : ∀ e, 0 ≤ pw e := fun e ↦ unpinnedMarginal_nonneg Tw Lw w₀ e
    have hpw1 : ∑ e, pw e = 1 := sum_unpinnedMarginal_eq_one hTw_ne w₀
    have hpwM : ∀ e, pw e ≤ 1 / (((q - D : ℕ) : ℝ) + 1) := fun e ↦
      tree_nonroot_marginal_le hT L r hqD1 (fun x _ ↦ hL x) w.2 e
    let αa : Fin q → ℝ := fun e ↦ if e = a then 0 else pw e / (1 - pw a)
    let αb : Fin q → ℝ := fun e ↦ if e = b then 0 else pw e / (1 - pw b)
    have h1p : ∀ z : Fin q, 0 < 1 - pw z := fun z ↦ by
      have : 1 / (((q - D : ℕ) : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith [hpwM z]
    have hα_nn : ∀ z e : Fin q, 0 ≤ if e = z then 0 else pw e / (1 - pw z) := fun z e ↦ by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hpw0 e) (h1p z).le
    have hα_sum : ∀ z : Fin q,
        ∑ e, (if e = z then (0 : ℝ) else pw e / (1 - pw z)) = 1 := fun z ↦ by
      have hdiv : (∑ e, if e = z then (0 : ℝ) else pw e / (1 - pw z)) =
          (∑ e, if e = z then (0 : ℝ) else pw e) / (1 - pw z) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hez : e = z <;> simp [hez]
      rw [hdiv, sum_ite_eq_zero_sub_local pw z, hpw1, div_self (h1p z).ne']
    have hmix_eq : ∀ (x : Fin q) (hx : x ∈ L r) (u : subtreeVerts T r w.1),
        listColoringMarginal T L {r} (fun _ ↦ x) u.1 =
          fun c ↦ ∑ e : Fin q, (if e = x then 0 else pw e / (1 - pw x)) *
            listColoringMarginal Tw Lw {w₀} (fun _ ↦ e) u c := fun x hx u ↦ funext fun c ↦
      (subtree_child_cond_marginal_eq_mixture hT hqD1 L hL r w.2 u hx c).2
    have hΔw : ∀ x : subtreeVerts T r w.1, Tw.degree x ≤ D := fun x ↦
      (degree_induce_le (subtreeVerts T r w.1) x).trans (hΔ x.1)
    have hLw : ∀ x : subtreeVerts T r w.1, Tw.degree x + (q - D) ≤ (Lw x).card := fun x ↦
      (Nat.add_le_add_right (degree_induce_le (subtreeVerts T r w.1) x) (q - D)).trans (hL x.1)
    have hweak := (tree_weak_ssm_and_tid hTw hη₀ hη₁ hD_lb hD_ub hq Lw hΔw hLw).2
    let F : Fin q → subtreeVerts T r w.1 → Fin q → ℝ :=
      fun e u c ↦ listColoringMarginal Tw Lw {w₀} (fun _ ↦ e) u c
    have hF_tid : ∀ e₁ e₂, 0 < αa e₁ → 0 < αb e₂ →
        ∑ u ∈ sphereFinset Tw w₀ (m + 1), tvDistVec (F e₁ u) (F e₂ u) ≤
          localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 1) := by
      intro e₁ e₂ he₁ he₂
      have hp1 : 0 < pw e₁ := by
        by_contra h0; have hle := le_antisymm (not_lt.mp h0) (hpw0 e₁)
        simp [αa, hle] at he₁
      have hp2 : 0 < pw e₂ := by
        by_contra h0; have hle := le_antisymm (not_lt.mp h0) (hpw0 e₂)
        simp [αb, hle] at he₂
      obtain ⟨g₁, hg₁, hg₁e⟩ := (unpinnedMarginal_pos_iff hTw_ne w₀ e₁).mp hp1
      obtain ⟨g₂, hg₂, hg₂e⟩ := (unpinnedMarginal_pos_iff hTw_ne w₀ e₂).mp hp2
      have hpi_feas : IsFeasiblePinning Tw Lw ∅ (fun x ↦ absurd x.2 (Finset.notMem_empty _)) :=
        ⟨g₁, mem_properListColorings.mp hg₁, fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩
      have h1_feas : IsFeasibleColor Tw Lw ∅ (fun x ↦ absurd x.2 (Finset.notMem_empty _)) w₀ e₁ :=
        ⟨g₁, mem_properListColorings.mp hg₁, fun x ↦ absurd x.2 (Finset.notMem_empty _), hg₁e⟩
      have h2_feas : IsFeasibleColor Tw Lw ∅ (fun x ↦ absurd x.2 (Finset.notMem_empty _)) w₀ e₂ :=
        ⟨g₂, mem_properListColorings.mp hg₂, fun x ↦ absurd x.2 (Finset.notMem_empty _), hg₂e⟩
      have hbd := hweak.2 (m + 1) (by omega) ∅ _ hpi_feas w₀ (Finset.notMem_empty _) e₁ e₂
        h1_feas h2_feas
      simp only [Finset.sdiff_empty] at hbd
      have h_ins_eq : ∀ (e : Fin q) (u : subtreeVerts T r w.1),
          listColoringMarginal Tw Lw (insert w₀ ∅)
            (insertPin ∅ (fun x ↦ absurd x.2 (Finset.notMem_empty _)) w₀ e) u = F e u := by
        intro e u; dsimp only [F]; congr 1
        funext ⟨y, hy⟩; simp [insertPin, Finset.mem_singleton.mp hy]
      refine le_trans (Finset.sum_le_sum fun u _ ↦ le_of_eq ?_) hbd
      rw [h_ins_eq e₁ u, h_ins_eq e₂ u]
    have hmix := sum_tvDistVec_mixture_le (U := sphereFinset Tw w₀ (m + 1)) (F₁ := F) (F₂ := F)
      (hα_nn a) (hα_sum a) (hα_nn b) (hα_sum b)
      (M_diag := 0) (M_off := localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 1))
      le_rfl (fun e _ ↦ by simp) hF_tid
    rw [zero_add] at hmix
    have htv_le : tvDistVec αa αb ≤ 1 / ((q - D : ℕ) : ℝ) :=
      tvDistVec_cond_erase_le hqD1 pw hpw0 hpwM hpw1 a b
    have hres : ∑ u ∈ sphereFinset Tw w₀ (m + 1),
        tvDistVec (listColoringMarginal T L {r} (fun _ ↦ a) u.1)
          (listColoringMarginal T L {r} (fun _ ↦ b) u.1) ≤
        tvDistVec αa αb * (localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 1)) := by
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans_le hmix
      rw [hmix_eq a ha u, hmix_eq b hb u]
    exact hres.trans (mul_le_mul_of_nonneg_right htv_le
      (by have := localConstB_pos hη₀; positivity))
  calc ∑ w ∈ (T.neighborFinset r).attach,
        ∑ u ∈ sphereFinset (T.induce (subtreeVerts T r w.1))
          ⟨w.1, mem_subtreeVerts_self hT r w.1⟩ (m + 1),
          tvDistVec (listColoringMarginal T L {r} (fun _ ↦ a) u.1)
            (listColoringMarginal T L {r} (fun _ ↦ b) u.1)
      ≤ ∑ _w ∈ (T.neighborFinset r).attach, (1 / ((q - D : ℕ) : ℝ)) *
          (localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 1)) :=
        Finset.sum_le_sum hbranch
    _ = ((T.degree r : ℝ) / ((q - D : ℕ) : ℝ)) *
          (localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 1)) := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
          ← SimpleGraph.card_neighborFinset_eq_degree]; ring
    _ ≤ ((D : ℝ) * Real.sqrt q / ((q - D : ℕ) : ℝ)) *
          (localConstB η * (Real.exp (-η / 16)) ^ (m + 1)) := by
        have hdeg : (T.degree r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hΔ r
        have h1 : (T.degree r : ℝ) * Real.sqrt q / ((q - D : ℕ) : ℝ) ≤
            (D : ℝ) * Real.sqrt q / ((q - D : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdeg (Real.sqrt_nonneg _))
            hqD_pos.le
        have h2 : (T.degree r : ℝ) / ((q - D : ℕ) : ℝ) *
            (localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 1)) =
            ((T.degree r : ℝ) * Real.sqrt q / ((q - D : ℕ) : ℝ)) *
              (localConstB η * (Real.exp (-η / 16)) ^ (m + 1)) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (by have := localConstB_pos hη₀; positivity)
    _ ≤ (3 * Real.sqrt (D : ℝ) / η) * (localConstB η * (Real.exp (-η / 16)) ^ (m + 1)) := by
        exact mul_le_mul_of_nonneg_right hrat_le (by have := localConstB_pos hη₀; positivity)
    _ = (3 * localConstB η * Real.exp (η / 16) / η) * Real.sqrt D *
          Real.exp (-((m + 2 : ℕ) : ℝ) * η / 16) := by
        rw [← Real.exp_nat_mul]
        have hexp : Real.exp (η / 16) * Real.exp (-((m + 2 : ℕ) : ℝ) * η / 16) =
            Real.exp (((m + 1 : ℕ) : ℝ) * (-η / 16)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc (3 * Real.sqrt (D : ℝ) / η) *
              (localConstB η * Real.exp (((m + 1 : ℕ) : ℝ) * (-η / 16)))
            = (3 * localConstB η / η) * Real.sqrt (D : ℝ) *
                (Real.exp (η / 16) * Real.exp (-((m + 2 : ℕ) : ℝ) * η / 16)) := by
              rw [hexp]; ring
          _ = _ := by ring

/-- Refined `q`-independent total influence decay (`HasTotalInfluenceDecay`) on any bounded-degree
tree `T` with list-degree slack `|L(x)| - deg_T(x) ≥ q - D`. -/
theorem tree_refined_tid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η d : ℝ} {q D : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ))
    (L : V → Finset (Fin q)) (hΔ : ∀ x : V, T.degree x ≤ D)
    (hL : ∀ x : V, T.degree x + (q - D) ≤ (L x).card) :
    HasTotalInfluenceDecay T L (Real.exp (-η / 16)) (localConstC η D) := by
  classical
  have h112 : (112 : ℝ) < 112 / η ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hη₀)]; nlinarith [sq_nonneg η]
  have hD_pos : 0 < D := by exact_mod_cast (by linarith : (0 : ℝ) < (D : ℝ))
  obtain ⟨_, _, _, _, _, _, hqD8, hqD_half, _⟩ :=
    weak_param_delta_bounds hη₀ hη₁ hD_lb hD_ub hq
  have hqD1 : 1 ≤ q - D := by omega
  have hqD_pos : (0 : ℝ) < ((q - D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - D)
  refine ⟨localConstC_pos hη₀ hD_pos, fun ℓ hℓ Λ π hπ v hvΛ a b ha hb ↦ ?_⟩
  let H := T.induce {x : V | x ∉ Λ}
  let L' : {x : V | x ∉ Λ} → Finset (Fin q) := fun x ↦ effectiveList T L Λ π x.1
  let v₀ : {x : V | x ∉ Λ} := ⟨v, hvΛ⟩
  let C : Set {x : V | x ∉ Λ} := {y | H.Reachable v₀ y}
  let T_v := H.induce C
  let L'' : C → Finset (Fin q) := fun x ↦ L' x.1
  let v_T : C := ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
  have hTv : T_v.IsTree := isTree_induce_reachable (hT.isAcyclic.induce _) v₀
  have hC_closed : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C := fun _ hx _ hxy ↦ hx.trans hxy.reachable
  have hΔ_Tv : ∀ x : C, T_v.degree x ≤ D := fun x ↦ by
    rw [degree_induce_eq_of_adj_closed hC_closed x]
    exact (degree_induce_le _ x.1).trans (hΔ x.1.1)
  have hL_Tv : ∀ x : C, T_v.degree x + (q - D) ≤ (L'' x).card := fun x ↦ by
    rw [degree_induce_eq_of_adj_closed hC_closed x]
    exact effectiveList_induce_degree_slack T L hL Λ π x.1
  have hcol_H : ∀ x : Fin q, IsFeasibleColor T L Λ π v x →
      ∃ g ∈ properListColorings H L', g v₀ = x := fun x ⟨f, hf, hfπ, hfv⟩ ↦
    ⟨fun y ↦ f y.1, restrict_mem_effectiveList hf hfπ, hfv⟩
  have ha_H := hcol_H a ha
  have hb_H := hcol_H b hb
  have hpin_H : ∀ x : Fin q, (∃ g ∈ properListColorings H L', g v₀ = x) →
      IsFeasiblePinning H L' {v₀} (fun _ ↦ x) := fun x ⟨g, hg, hgv⟩ ↦
    ⟨g, mem_properListColorings.mp hg, fun y ↦ by rw [Finset.mem_singleton.mp y.2, hgv]⟩
  have ha_Tv : a ∈ L'' v_T := isFeasibleColor_mem_effectiveList ha
  have hb_Tv : b ∈ L'' v_T := isFeasibleColor_mem_effectiveList hb
  let S_in := (sphereFinset T v ℓ \ Λ).filter
    fun u ↦ ∃ hu : u ∉ Λ, (⟨u, hu⟩ : {x : V | x ∉ Λ}) ∈ C
  have hsum_split :
      ∑ u ∈ sphereFinset T v ℓ \ Λ,
        tvDistVec (listColoringMarginal T L (insert v Λ) (insertPin Λ π v a) u)
          (listColoringMarginal T L (insert v Λ) (insertPin Λ π v b) u) =
      ∑ u ∈ S_in,
        tvDistVec (listColoringMarginal T L (insert v Λ) (insertPin Λ π v a) u)
          (listColoringMarginal T L (insert v Λ) (insertPin Λ π v b) u) := by
    rw [← Finset.sum_filter_add_sum_filter_not (sphereFinset T v ℓ \ Λ)
      (fun u ↦ ∃ hu : u ∉ Λ, (⟨u, hu⟩ : {x : V | x ∉ Λ}) ∈ C)]
    have hzero :
        ∑ u ∈ (sphereFinset T v ℓ \ Λ).filter
            (fun u ↦ ¬ ∃ hu : u ∉ Λ, (⟨u, hu⟩ : {x : V | x ∉ Λ}) ∈ C),
          tvDistVec (listColoringMarginal T L (insert v Λ) (insertPin Λ π v a) u)
            (listColoringMarginal T L (insert v Λ) (insertPin Λ π v b) u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      obtain ⟨hu_mem, hu_nC⟩ := Finset.mem_filter.mp hu
      have huΛ : u ∉ Λ := (Finset.mem_sdiff.mp hu_mem).2
      have hmarg_eq : listColoringMarginal T L (insert v Λ) (insertPin Λ π v a) u =
          listColoringMarginal T L (insert v Λ) (insertPin Λ π v b) u := by
        ext c
        rw [listColoringMarginal_insertPin_eq_induce hπ hvΛ huΛ a c,
          listColoringMarginal_insertPin_eq_induce hπ hvΛ huΛ b c]
        exact unpinnedMarginal_cond_disjoint_component C hC_closed
          (SimpleGraph.Reachable.refl v₀) (fun h ↦ hu_nC ⟨huΛ, h⟩) a b ha_H hb_H c
      rw [hmarg_eq, tvDistVec_self]
    rw [hzero, add_zero]
  have hsum_bij :
      ∑ u ∈ S_in,
        tvDistVec (listColoringMarginal T L (insert v Λ) (insertPin Λ π v a) u)
          (listColoringMarginal T L (insert v Λ) (insertPin Λ π v b) u) =
      ∑ u_T ∈ sphereFinset T_v v_T ℓ,
        tvDistVec (listColoringMarginal T_v L'' {v_T} (fun _ ↦ a) u_T)
          (listColoringMarginal T_v L'' {v_T} (fun _ ↦ b) u_T) := by
    refine Eq.symm (Finset.sum_bij (fun (u_T : C) _ ↦ u_T.1.1)
      (fun u_T hu_T ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun u hu ↦ ?_) (fun u_T _ ↦ ?_))
    · rw [mem_sphereFinset_iff] at hu_T
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨mem_sphereFinset_iff.mpr ((edist_eq_induce_reachable hT.isAcyclic u_T).trans hu_T),
          u_T.1.2⟩, u_T.1.2, u_T.2⟩
    · obtain ⟨hu_mem, huΛ, huC⟩ := Finset.mem_filter.mp hu
      have hu_sp := mem_sphereFinset_iff.mp (Finset.mem_sdiff.mp hu_mem).1
      refine ⟨⟨⟨u, huΛ⟩, huC⟩, mem_sphereFinset_iff.mpr ?_, rfl⟩
      exact (edist_eq_induce_reachable hT.isAcyclic ⟨⟨u, huΛ⟩, huC⟩).symm.trans hu_sp
    · have hsing : ∀ x : C, x.1 ∈ ({v₀} : Finset {x : V | x ∉ Λ}) ↔ x ∈ ({v_T} : Finset C) :=
        fun x ↦ by
          simp only [Finset.mem_singleton]
          exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      have hmarg_eq : ∀ x : Fin q, IsFeasiblePinning H L' {v₀} (fun _ ↦ x) →
          listColoringMarginal T L (insert v Λ) (insertPin Λ π v x) u_T.1.1 =
            listColoringMarginal T_v L'' {v_T} (fun _ ↦ x) u_T := fun x hx_pin ↦ by
        ext c
        exact (listColoringMarginal_insertPin_eq_induce hπ hvΛ u_T.1.2 x c).trans
          (listColoringMarginal_component_eq C hC_closed hx_pin hsing (fun _ _ ↦ rfl) u_T.2 c)
      rw [hmarg_eq a (hpin_H a ha_H), hmarg_eq b (hpin_H b hb_H)]
  rw [hsum_split, hsum_bij]
  rcases Nat.lt_or_ge 1 ℓ with hℓ2 | hℓ1
  · have hbound := tree_unpinned_refined_tid hTv hη₀ hη₁ hD_lb hD_ub hq L'' hΔ_Tv hL_Tv
      v_T ha_Tv hb_Tv hℓ2
    refine hbound.trans ?_
    rw [← Real.exp_nat_mul, show (ℓ : ℝ) * (-η / 16) = -(ℓ : ℝ) * η / 16 by ring]
    exact mul_le_mul_of_nonneg_right (tree_refined_const_le_C hη₀ hη₁ D).2 (Real.exp_pos _).le
  · have hℓ_eq : ℓ = 1 := by omega
    subst hℓ_eq
    have hsp1 : sphereFinset T_v v_T 1 = T_v.neighborFinset v_T := by
      ext u; rw [mem_sphereFinset_iff, SimpleGraph.mem_neighborFinset]
      rw [edist_eq_length_of_isPath hTv (treePath_isPath hTv v_T u), length_treePath]
      exact ⟨fun h ↦ dist_eq_one_iff_adj.mp (by exact_mod_cast h),
        fun h ↦ congr_arg ((↑) : ℕ → ℕ∞) (dist_eq_one_iff_adj.mpr h)⟩
    rw [hsp1, pow_one]
    have hNe_Tv : (properListColorings T_v L'').Nonempty :=
      card_properListColorings_nonempty_of_degree_lt T_v L'' fun x ↦ by have := hL_Tv x; omega
    have hchild : ∀ w ∈ T_v.neighborFinset v_T,
        tvDistVec (listColoringMarginal T_v L'' {v_T} (fun _ ↦ a) w)
          (listColoringMarginal T_v L'' {v_T} (fun _ ↦ b) w) ≤ 1 / ((q - D : ℕ) : ℝ) := by
      intro w hw
      have heq_side : ∀ x ∈ L'' v_T, listColoringMarginal T_v L'' {v_T} (fun _ ↦ x) w =
          fun c ↦ if c = x then 0 else
            unpinnedMarginal (T_v.induce (subtreeVerts T_v v_T w)) (fun y ↦ L'' y.1)
              ⟨w, mem_subtreeVerts_self hTv v_T w⟩ c /
            (1 - unpinnedMarginal (T_v.induce (subtreeVerts T_v v_T w)) (fun y ↦ L'' y.1)
              ⟨w, mem_subtreeVerts_self hTv v_T w⟩ x) := fun x hx ↦ by
        have hx_feas := exists_properListColoring_pin_single_of_degree_lt T_v L'' v_T hx
          fun y _ ↦ by have := hL_Tv y; omega
        exact funext fun c ↦ listColoringMarginal_root_child_eq hTv hNe_Tv hw hx_feas c
      rw [heq_side a ha_Tv, heq_side b hb_Tv]
      have hTw_ne := properListColorings_induce_nonempty hNe_Tv (subtreeVerts T_v v_T w)
      exact tvDistVec_cond_erase_le hqD1 _ (fun c ↦ unpinnedMarginal_nonneg _ _ _ c)
        (fun c ↦ tree_nonroot_marginal_le hTv L'' v_T hqD1 (fun x _ ↦ hL_Tv x) hw c)
        (sum_unpinnedMarginal_eq_one hTw_ne ⟨w, mem_subtreeVerts_self hTv v_T w⟩) a b
    calc ∑ w ∈ T_v.neighborFinset v_T,
          tvDistVec (listColoringMarginal T_v L'' {v_T} (fun _ ↦ a) w)
            (listColoringMarginal T_v L'' {v_T} (fun _ ↦ b) w)
        ≤ ∑ _w ∈ T_v.neighborFinset v_T, (1 / ((q - D : ℕ) : ℝ)) := Finset.sum_le_sum hchild
      _ = (T_v.degree v_T : ℝ) / ((q - D : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]; ring
      _ ≤ (D : ℝ) / ((q - D : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hΔ_Tv v_T) hqD_pos.le
      _ ≤ 2 / η := by rw [div_le_div_iff₀ hqD_pos hη₀]; linarith
      _ ≤ localConstC η D * Real.exp (-η / 16) := by
          rw [localConstC_def]
          have h512 : 2 / η ≤ 512 * η ^ (-3 : ℝ) := by
            rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη₀.le,
              Real.rpow_natCast, div_le_iff₀ hη₀]
            have h2 : (2 : ℝ) * η ^ 3 ≤ 512 * η := by nlinarith [sq_nonneg η]
            calc 2 = (2 * η ^ 3) * (η ^ 3)⁻¹ := by field_simp
              _ ≤ (512 * η) * (η ^ 3)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = 512 * (η ^ 3)⁻¹ * η := by ring
          have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
          have hexp1 : 1 ≤ Real.exp (20 / η) * Real.exp (-η / 16) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            have h20 : 1 ≤ 20 / η := by rw [le_div_iff₀ hη₀]; linarith
            linarith
          have hη3_nn : (0 : ℝ) ≤ 512 * η ^ (-3 : ℝ) := by
            have : 0 < η ^ (-3 : ℝ) := Real.rpow_pos_of_pos hη₀ _; positivity
          calc 2 / η ≤ 512 * η ^ (-3 : ℝ) := h512
            _ ≤ 512 * η ^ (-3 : ℝ) * (Real.exp (20 / η) * Real.exp (-η / 16)) * (D : ℝ) ^ 2 := by
                have : 1 ≤ (Real.exp (20 / η) * Real.exp (-η / 16)) * (D : ℝ) ^ 2 := by nlinarith
                nlinarith
            _ = _ := by ring

end TreeRefinement

end Papers.arxiv_2610_25391
