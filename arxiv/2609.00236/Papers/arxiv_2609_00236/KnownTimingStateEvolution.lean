module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Karami, Dmitry Trukhachev, "An
   Approach to Asynchronous Unsourced Random Access", arXiv:2609.00236 (v1),
   https://arxiv.org/abs/2609.00236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_00236.BpskMMSE

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Known-Timing Spatially Coupled State Evolution

Formalizes continuity of `bpskAWGNMMSE` and the known-timing spatial-coupling state evolution
recursion in Section III (Eq. (9)) of Alireza
Karami and Dmitry Trukhachev, *"An Approach to Asynchronous Unsourced Random Access"*,
`arXiv:2609.00236v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_00236.continuous_bpskAWGNMMSE`:
  continuity of `bpskAWGNMMSE` on `ℝ` via dominated convergence.
- `Papers.arxiv_2609_00236.knownTimingStateEvolutionStep`,
  `Papers.arxiv_2609_00236.knownTimingStateEvolution`:
  known-timing spatial-coupling state evolution (Eq. (9)), uniform reduction, `[σ², α + σ²]`
  bounds, order preservation via `bpskAWGNMMSE_strictAntiOn`, monotone convergence from `σ²` and
  `α + σ²`, and existence of minimal and maximal fixed points bracketing every bounded fixed point.

## Source correspondence

- Section III, Eq. (9) (line 493).

## Formalization Notes

None in Eq. (9).
-/

public section

namespace Papers.arxiv_2609_00236

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### 1. Continuity of `bpskAWGNMMSE` and Window Helpers -/

private lemma continuous_real_tanh : Continuous Real.tanh := by
  have h :
      Real.tanh = fun u : ℝ ↦ (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) :=
    funext Real.tanh_eq
  rw [h]
  exact Continuous.div (by fun_prop) (by fun_prop) fun u ↦ by positivity

private lemma one_sub_tanh_norm_le_two (u : ℝ) : ‖1 - Real.tanh u‖ ≤ 2 := by
  have h1 : Real.tanh u < 1 := Real.tanh_lt_one u
  have h2 : Real.tanh (-u) < 1 := Real.tanh_lt_one (-u)
  rw [Real.tanh_neg] at h2
  have hpos : 0 ≤ 1 - Real.tanh u := by linarith
  have hle : 1 - Real.tanh u ≤ 2 := by linarith
  rw [Real.norm_of_nonneg hpos]
  exact hle

/-- `bpskAWGNMMSE` is continuous on `ℝ`. -/
theorem continuous_bpskAWGNMMSE : Continuous bpskAWGNMMSE := by
  rw [show bpskAWGNMMSE = fun x : ℝ ↦
      ∫ ζ : ℝ, (1 - Real.tanh (x + ζ * Real.sqrt x)) ∂(gaussianReal 0 1) from
    funext bpskAWGNMMSE_def]
  refine continuous_of_dominated (bound := fun _ ↦ (2 : ℝ))
    (fun x ↦ (continuous_const.sub (continuous_real_tanh.comp (by fun_prop))).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun ζ ↦ one_sub_tanh_norm_le_two _) (integrable_const 2) ?_
  refine ae_of_all _ fun ζ ↦ continuous_const.sub (continuous_real_tanh.comp ?_)
  exact continuous_id.add (continuous_const.mul Real.continuous_sqrt)

private lemma card_Icc_neg_self (W : ℕ) : (Icc (-(W : ℤ)) (W : ℤ)).card = 2 * W + 1 := by
  rw [Int.card_Icc]
  omega

private lemma two_mul_add_one_pos (W : ℕ) : (0 : ℝ) < ((2 * W + 1 : ℕ) : ℝ) := by positivity

private lemma zero_mem_Icc_neg_self (W : ℕ) : (0 : ℤ) ∈ Icc (-(W : ℤ)) (W : ℤ) := by
  simp only [mem_Icc]; omega

/-! ### 2. Known-Timing Spatially Coupled State Evolution (Section III, Eq. (9)) -/

/-- One step of the spatially coupled state evolution recursion for the known-timing baseline
(Section III, Eq. (9), line 493). -/
noncomputable def knownTimingStateEvolutionStep (W : ℕ) (α sigmaSq : ℝ)
    (xPrev : ℤ → ℝ) (τ : ℤ) : ℝ :=
  (α / ((2 * W + 1 : ℕ) : ℝ)) *
    ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
      bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) + sigmaSq

lemma knownTimingStateEvolutionStep_def (W : ℕ) (α sigmaSq : ℝ) (xPrev : ℤ → ℝ) (τ : ℤ) :
    knownTimingStateEvolutionStep W α sigmaSq xPrev τ =
      (α / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) + sigmaSq := by
  unfold knownTimingStateEvolutionStep; rfl

/-- On a spatially uniform profile `fun _ ↦ c`, Eq. (9) reduces to `α * g_{mse}(1 / c) + σ^2`. -/
theorem knownTimingStateEvolutionStep_const (W : ℕ) (α sigmaSq c : ℝ) (τ : ℤ) :
    knownTimingStateEvolutionStep W α sigmaSq (fun _ ↦ c) τ =
      α * bpskAWGNMMSE (1 / c) + sigmaSq := by
  have hW : ((2 * W + 1 : ℕ) : ℝ) ≠ 0 := (two_mul_add_one_pos W).ne'
  rw [knownTimingStateEvolutionStep_def]
  simp_rw [sum_const, card_Icc_neg_self, nsmul_eq_mul]
  have h1 : (1 / ((2 * W + 1 : ℕ) : ℝ)) * (((2 * W + 1 : ℕ) : ℝ) * (1 / c)) = 1 / c := by
    field_simp [hW]
  rw [h1]
  field_simp [hW]

/-- Multi-iteration known-timing state evolution trajectory `i ↦ x_τ^{(i)}` from `xInit`. -/
noncomputable def knownTimingStateEvolution (W : ℕ) (α sigmaSq : ℝ)
    (xInit : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => xInit
  | i + 1 =>
      knownTimingStateEvolutionStep W α sigmaSq (knownTimingStateEvolution W α sigmaSq xInit i)

@[simp]
lemma knownTimingStateEvolution_zero (W : ℕ) (α sigmaSq : ℝ) (xInit : ℤ → ℝ) :
    knownTimingStateEvolution W α sigmaSq xInit 0 = xInit :=
  knownTimingStateEvolution.eq_1 W α sigmaSq xInit

@[simp]
lemma knownTimingStateEvolution_succ (W : ℕ) (α sigmaSq : ℝ) (xInit : ℤ → ℝ) (i : ℕ) :
    knownTimingStateEvolution W α sigmaSq xInit (i + 1) =
      knownTimingStateEvolutionStep W α sigmaSq (knownTimingStateEvolution W α sigmaSq xInit i) :=
  knownTimingStateEvolution.eq_2 W α sigmaSq xInit i

/-- Noise power `σ^2` is a lower bound on `knownTimingStateEvolutionStep` when `0 ≤ α`. -/
theorem sigmaSq_le_knownTimingStateEvolutionStep {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) (xPrev : ℤ → ℝ) (τ : ℤ) :
    sigmaSq ≤ knownTimingStateEvolutionStep W α sigmaSq xPrev τ := by
  rw [knownTimingStateEvolutionStep_def]
  have hsum :
      0 ≤ ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
        bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
          ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) :=
    sum_nonneg fun _ _ ↦ bpskAWGNMMSE_nonneg _
  linarith [mul_nonneg (div_nonneg hα (two_mul_add_one_pos W).le) hsum]

/-- When `0 < α`, `knownTimingStateEvolutionStep` strictly exceeds `σ^2`. -/
theorem sigmaSq_lt_knownTimingStateEvolutionStep {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 < α) (xPrev : ℤ → ℝ) (τ : ℤ) :
    sigmaSq < knownTimingStateEvolutionStep W α sigmaSq xPrev τ := by
  rw [knownTimingStateEvolutionStep_def]
  have hsum :
      0 < ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
        bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
          ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) :=
    sum_pos (fun _ _ ↦ bpskAWGNMMSE_pos _) ⟨0, zero_mem_Icc_neg_self W⟩
  linarith [mul_pos (div_pos hα (two_mul_add_one_pos W)) hsum]

/-- Whenever `0 ≤ α` and `0 < σ^2`, every known-timing update is strictly positive. -/
theorem knownTimingStateEvolutionStep_pos {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) (hσ : 0 < sigmaSq) (xPrev : ℤ → ℝ) (τ : ℤ) :
    0 < knownTimingStateEvolutionStep W α sigmaSq xPrev τ :=
  lt_of_lt_of_le hσ (sigmaSq_le_knownTimingStateEvolutionStep hα xPrev τ)

/-- Whenever `0 ≤ α` and `0 ≤ xPrev τ'`, `knownTimingStateEvolutionStep ≤ α + σ^2`. -/
theorem knownTimingStateEvolutionStep_le_add {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) {xPrev : ℤ → ℝ} (hx : ∀ τ', 0 ≤ xPrev τ') (τ : ℤ) :
    knownTimingStateEvolutionStep W α sigmaSq xPrev τ ≤ α + sigmaSq := by
  have hW : ((2 * W + 1 : ℕ) : ℝ) ≠ 0 := (two_mul_add_one_pos W).ne'
  rw [knownTimingStateEvolutionStep_def]
  have hsum :
      ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
        bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
          ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) ≤
        ((2 * W + 1 : ℕ) : ℝ) := by
    calc ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
            bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
              ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂))
        ≤ ∑ _τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ), (1 : ℝ) :=
          sum_le_sum fun τ₁ _ ↦ bpskAWGNMMSE_le_one
            (mul_nonneg (by positivity) (sum_nonneg fun τ₂ _ ↦ one_div_nonneg.mpr (hx _)))
      _ = ((2 * W + 1 : ℕ) : ℝ) := by rw [sum_const, card_Icc_neg_self, nsmul_eq_mul, mul_one]
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hα (two_mul_add_one_pos W).le)
  rw [div_mul_cancel₀ α hW] at hmul
  linarith

/-- When `0 < α` and `0 < xPrev τ'`, `knownTimingStateEvolutionStep < α + σ^2`. -/
theorem knownTimingStateEvolutionStep_lt_add {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 < α) {xPrev : ℤ → ℝ} (hx : ∀ τ', 0 < xPrev τ') (τ : ℤ) :
    knownTimingStateEvolutionStep W α sigmaSq xPrev τ < α + sigmaSq := by
  have hW : ((2 * W + 1 : ℕ) : ℝ) ≠ 0 := (two_mul_add_one_pos W).ne'
  rw [knownTimingStateEvolutionStep_def]
  have hsum :
      ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
        bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
          ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) <
        ((2 * W + 1 : ℕ) : ℝ) := by
    calc ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
            bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
              ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂))
        < ∑ _τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ), (1 : ℝ) := by
          refine sum_lt_sum (fun τ₁ _ ↦ (bpskAWGNMMSE_lt_one ?_).le)
            ⟨0, zero_mem_Icc_neg_self W, bpskAWGNMMSE_lt_one ?_⟩ <;>
          exact mul_pos (by positivity)
            (sum_pos (fun τ₂ _ ↦ one_div_pos.mpr (hx _)) ⟨0, zero_mem_Icc_neg_self W⟩)
      _ = ((2 * W + 1 : ℕ) : ℝ) := by rw [sum_const, card_Icc_neg_self, nsmul_eq_mul, mul_one]
  have hmul := mul_lt_mul_of_pos_left hsum (div_pos hα (two_mul_add_one_pos W))
  rw [div_mul_cancel₀ α hW] at hmul
  linarith

/-- Order preservation of `knownTimingStateEvolutionStep` on positive interference profiles. -/
theorem knownTimingStateEvolutionStep_mono {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) {x₁ x₂ : ℤ → ℝ} (hx₁ : ∀ τ', 0 < x₁ τ') (hle : ∀ τ', x₁ τ' ≤ x₂ τ')
    (τ : ℤ) :
    knownTimingStateEvolutionStep W α sigmaSq x₁ τ ≤
      knownTimingStateEvolutionStep W α sigmaSq x₂ τ := by
  rw [knownTimingStateEvolutionStep_def, knownTimingStateEvolutionStep_def]
  refine add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum fun τ₁ _ ↦ ?_)
    (div_nonneg hα (two_mul_add_one_pos W).le)) _
  set snr₁ := (1 / ((2 * W + 1 : ℕ) : ℝ)) * ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / x₁ (τ + τ₁ + τ₂)
  set snr₂ := (1 / ((2 * W + 1 : ℕ) : ℝ)) * ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / x₂ (τ + τ₁ + τ₂)
  have hsnr₂_nn : 0 ≤ snr₂ := mul_nonneg (by positivity)
    (sum_nonneg fun τ₂ _ ↦ one_div_nonneg.mpr ((hx₁ _).trans_le (hle _)).le)
  have hsnr_le : snr₂ ≤ snr₁ := mul_le_mul_of_nonneg_left
    (sum_le_sum fun τ₂ _ ↦ one_div_le_one_div_of_le (hx₁ _) (hle _)) (by positivity)
  exact bpskAWGNMMSE_strictAntiOn.antitoneOn hsnr₂_nn (hsnr₂_nn.trans hsnr_le) hsnr_le

/-- For `i ≥ 1`, `knownTimingStateEvolution` stays inside `[σ^2, α + σ^2]`. -/
theorem knownTimingStateEvolution_mem_Icc {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) (hσ : 0 ≤ sigmaSq) {xInit : ℤ → ℝ} (hx : ∀ τ', 0 ≤ xInit τ') :
    ∀ {i : ℕ}, 1 ≤ i → ∀ τ : ℤ,
      sigmaSq ≤ knownTimingStateEvolution W α sigmaSq xInit i τ ∧
        knownTimingStateEvolution W α sigmaSq xInit i τ ≤ α + sigmaSq := by
  have hnn : ∀ i τ', 0 ≤ knownTimingStateEvolution W α sigmaSq xInit i τ' := by
    intro i; induction i with
    | zero => exact hx
    | succ k _ =>
      intro τ'; rw [knownTimingStateEvolution_succ]
      exact hσ.trans (sigmaSq_le_knownTimingStateEvolutionStep hα _ τ')
  intro i hi τ; rcases i with _ | k
  · omega
  · rw [knownTimingStateEvolution_succ]
    exact ⟨sigmaSq_le_knownTimingStateEvolutionStep hα _ τ,
      knownTimingStateEvolutionStep_le_add hα (hnn k) τ⟩

/-- Positivity along the entire known-timing trajectory. -/
theorem knownTimingStateEvolution_pos {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) (hσ : 0 < sigmaSq) {xInit : ℤ → ℝ} (hx : ∀ τ', 0 < xInit τ') :
    ∀ i τ, 0 < knownTimingStateEvolution W α sigmaSq xInit i τ := by
  intro i; induction i with
  | zero => exact hx
  | succ k _ =>
    intro τ; rw [knownTimingStateEvolution_succ]
    exact knownTimingStateEvolutionStep_pos hα hσ _ τ

/-- Starting from a positive super-solution `step xInit ≤ xInit`, `knownTimingStateEvolution`
is antitone in `i`. -/
theorem knownTimingStateEvolution_antitone_of_step_le {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) (hσ : 0 < sigmaSq) {xInit : ℤ → ℝ} (hx : ∀ τ', 0 < xInit τ')
    (hstep : ∀ τ', knownTimingStateEvolutionStep W α sigmaSq xInit τ' ≤ xInit τ') (τ : ℤ) :
    Antitone (fun i ↦ knownTimingStateEvolution W α sigmaSq xInit i τ) := by
  have hsucc : ∀ i τ',
      knownTimingStateEvolution W α sigmaSq xInit (i + 1) τ' ≤
        knownTimingStateEvolution W α sigmaSq xInit i τ' := by
    intro i; induction i with
    | zero => exact hstep
    | succ k ih =>
      intro τ'; rw [knownTimingStateEvolution_succ, knownTimingStateEvolution_succ]
      exact knownTimingStateEvolutionStep_mono hα
        (knownTimingStateEvolution_pos hα hσ hx (k + 1)) ih τ'
  exact antitone_nat_of_succ_le fun i ↦ hsucc i τ

/-- Starting from a positive sub-solution `xInit ≤ step xInit`, `knownTimingStateEvolution`
is monotone in `i`. -/
theorem knownTimingStateEvolution_monotone_of_le_step {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) (hσ : 0 < sigmaSq) {xInit : ℤ → ℝ} (hx : ∀ τ', 0 < xInit τ')
    (hstep : ∀ τ', xInit τ' ≤ knownTimingStateEvolutionStep W α sigmaSq xInit τ') (τ : ℤ) :
    Monotone (fun i ↦ knownTimingStateEvolution W α sigmaSq xInit i τ) := by
  have hsucc : ∀ i τ',
      knownTimingStateEvolution W α sigmaSq xInit i τ' ≤
        knownTimingStateEvolution W α sigmaSq xInit (i + 1) τ' := by
    intro i; induction i with
    | zero => exact hstep
    | succ k ih =>
      intro τ'; rw [knownTimingStateEvolution_succ, knownTimingStateEvolution_succ]
      exact knownTimingStateEvolutionStep_mono hα
        (knownTimingStateEvolution_pos hα hσ hx k) ih τ'
  exact monotone_nat_of_le_succ fun i ↦ hsucc i τ

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun i ↦ ∑ x ∈ s, f x i) atTop (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hmem ih =>
    simp only [sum_insert hmem]
    exact (hf x (mem_insert_self x s)).add (ih fun y hy ↦ hf y (mem_insert_of_mem hy))

private lemma knownTimingStateEvolutionStep_tendsto_of_tendsto {W : ℕ} {α sigmaSq : ℝ}
    (hσ : 0 < sigmaSq) {f : ℕ → ℤ → ℝ} {xLim : ℤ → ℝ}
    (hstep : ∀ i, f (i + 1) = knownTimingStateEvolutionStep W α sigmaSq (f i))
    (hLim_ge : ∀ τ', sigmaSq ≤ xLim τ')
    (htend : ∀ τ', Tendsto (fun i ↦ f i τ') atTop (𝓝 (xLim τ'))) :
    ∀ τ, knownTimingStateEvolutionStep W α sigmaSq xLim τ = xLim τ := by
  intro τ
  have hLim_pos : ∀ τ', 0 < xLim τ' := fun τ' ↦ lt_of_lt_of_le hσ (hLim_ge τ')
  have hstep_tend : Tendsto (fun i ↦ knownTimingStateEvolutionStep W α sigmaSq (f i) τ)
      atTop (𝓝 (knownTimingStateEvolutionStep W α sigmaSq xLim τ)) := by
    simp only [knownTimingStateEvolutionStep_def]
    refine (Tendsto.const_mul _ (tendsto_finset_sum' _ fun τ₁ _ ↦ ?_)).add tendsto_const_nhds
    refine continuous_bpskAWGNMMSE.continuousAt.tendsto.comp ?_
    exact tendsto_const_nhds.mul
      (tendsto_finset_sum' _ fun τ₂ _ ↦ tendsto_const_nhds.div (htend _) (hLim_pos _).ne')
  have hshift : Tendsto (fun i ↦ f (i + 1) τ) atTop (𝓝 (xLim τ)) :=
    (htend τ).comp (tendsto_add_atTop_nat 1)
  have hshift' : Tendsto (fun i ↦ knownTimingStateEvolutionStep W α sigmaSq (f i) τ)
      atTop (𝓝 (xLim τ)) := by
    simpa only [← hstep] using hshift
  exact tendsto_nhds_unique hstep_tend hshift'

/-- Convergence to a maximal bounded fixed point `xTop` starting from `fun _ ↦ α + σ^2`. -/
theorem knownTimingStateEvolution_top_converges_maximal_fixedPoint {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) (hσ : 0 < sigmaSq) :
    ∃ xTop : ℤ → ℝ,
      (∀ τ, sigmaSq ≤ xTop τ ∧ xTop τ ≤ α + sigmaSq) ∧
      (∀ τ, Antitone (fun i ↦
        knownTimingStateEvolution W α sigmaSq (fun _ ↦ α + sigmaSq) i τ)) ∧
      (∀ τ, Tendsto (fun i ↦
        knownTimingStateEvolution W α sigmaSq (fun _ ↦ α + sigmaSq) i τ)
        atTop (𝓝 (xTop τ))) ∧
      (∀ τ, knownTimingStateEvolutionStep W α sigmaSq xTop τ = xTop τ) ∧
      (∀ xFP : ℤ → ℝ,
        (∀ τ', sigmaSq ≤ xFP τ' ∧ xFP τ' ≤ α + sigmaSq) →
        (∀ τ', knownTimingStateEvolutionStep W α sigmaSq xFP τ' = xFP τ') →
        ∀ τ, xFP τ ≤ xTop τ) := by
  let xInit : ℤ → ℝ := fun _ ↦ α + sigmaSq
  have hx_pos : ∀ τ', 0 < xInit τ' := fun _ ↦ by linarith
  have hanti : ∀ τ, Antitone (fun i ↦ knownTimingStateEvolution W α sigmaSq xInit i τ) :=
    knownTimingStateEvolution_antitone_of_step_le hα hσ hx_pos
      (fun τ' ↦ knownTimingStateEvolutionStep_le_add hα (xPrev := xInit)
        (fun s ↦ (hx_pos s).le) τ')
  have hge : ∀ i τ, sigmaSq ≤ knownTimingStateEvolution W α sigmaSq xInit i τ := by
    intro i τ; rcases i with _ | k
    · change sigmaSq ≤ α + sigmaSq; linarith
    · exact (knownTimingStateEvolution_mem_Icc hα hσ.le (xInit := xInit)
        (fun s ↦ (hx_pos s).le) (Nat.succ_pos k) τ).1
  let xTop : ℤ → ℝ := fun τ ↦ ⨅ i, knownTimingStateEvolution W α sigmaSq xInit i τ
  have hLim : ∀ τ, Tendsto (fun i ↦ knownTimingStateEvolution W α sigmaSq xInit i τ)
      atTop (𝓝 (xTop τ)) := fun τ ↦
    tendsto_atTop_ciInf (hanti τ) ⟨sigmaSq, fun _ ⟨i, hi⟩ ↦ hi ▸ hge i τ⟩
  have hTop_mem : ∀ τ, sigmaSq ≤ xTop τ ∧ xTop τ ≤ α + sigmaSq := fun τ ↦
    ⟨le_ciInf fun i ↦ hge i τ, (ciInf_le ⟨sigmaSq, fun _ ⟨i, hi⟩ ↦ hi ▸ hge i τ⟩ 0).trans_eq rfl⟩
  refine ⟨xTop, hTop_mem, hanti, hLim, ?_, ?_⟩
  · exact knownTimingStateEvolutionStep_tendsto_of_tendsto hσ
      (knownTimingStateEvolution_succ W α sigmaSq xInit) (fun τ' ↦ (hTop_mem τ').1) hLim
  · intro xFP hxFP hfix τ
    have hle_iter : ∀ i τ', xFP τ' ≤ knownTimingStateEvolution W α sigmaSq xInit i τ' := by
      intro i; induction i with
      | zero => exact fun τ' ↦ (hxFP τ').2
      | succ k ih =>
        intro τ'; rw [knownTimingStateEvolution_succ, ← hfix τ']
        exact knownTimingStateEvolutionStep_mono hα (fun s ↦ lt_of_lt_of_le hσ (hxFP s).1) ih τ'
    exact le_ciInf fun i ↦ hle_iter i τ

/-- Convergence to a minimal bounded fixed point `xBot` starting from `fun _ ↦ σ^2`. -/
theorem knownTimingStateEvolution_bottom_converges_minimal_fixedPoint {W : ℕ} {α sigmaSq : ℝ}
    (hα : 0 ≤ α) (hσ : 0 < sigmaSq) :
    ∃ xBot : ℤ → ℝ,
      (∀ τ, sigmaSq ≤ xBot τ ∧ xBot τ ≤ α + sigmaSq) ∧
      (∀ τ, Monotone (fun i ↦
        knownTimingStateEvolution W α sigmaSq (fun _ ↦ sigmaSq) i τ)) ∧
      (∀ τ, Tendsto (fun i ↦
        knownTimingStateEvolution W α sigmaSq (fun _ ↦ sigmaSq) i τ)
        atTop (𝓝 (xBot τ))) ∧
      (∀ τ, knownTimingStateEvolutionStep W α sigmaSq xBot τ = xBot τ) ∧
      (∀ xFP : ℤ → ℝ,
        (∀ τ', sigmaSq ≤ xFP τ' ∧ xFP τ' ≤ α + sigmaSq) →
        (∀ τ', knownTimingStateEvolutionStep W α sigmaSq xFP τ' = xFP τ') →
        ∀ τ, xBot τ ≤ xFP τ) := by
  let xInit : ℤ → ℝ := fun _ ↦ sigmaSq
  have hx_pos : ∀ τ', 0 < xInit τ' := fun _ ↦ hσ
  have hmono : ∀ τ, Monotone (fun i ↦ knownTimingStateEvolution W α sigmaSq xInit i τ) :=
    knownTimingStateEvolution_monotone_of_le_step hα hσ hx_pos
      (fun τ' ↦ sigmaSq_le_knownTimingStateEvolutionStep hα xInit τ')
  have hle : ∀ i τ, knownTimingStateEvolution W α sigmaSq xInit i τ ≤ α + sigmaSq := by
    intro i τ; rcases i with _ | k
    · change sigmaSq ≤ α + sigmaSq; linarith
    · exact (knownTimingStateEvolution_mem_Icc hα hσ.le (xInit := xInit)
        (fun _ ↦ hσ.le) (Nat.succ_pos k) τ).2
  let xBot : ℤ → ℝ := fun τ ↦ ⨆ i, knownTimingStateEvolution W α sigmaSq xInit i τ
  have hLim : ∀ τ, Tendsto (fun i ↦ knownTimingStateEvolution W α sigmaSq xInit i τ)
      atTop (𝓝 (xBot τ)) := fun τ ↦
    tendsto_atTop_ciSup (hmono τ) ⟨α + sigmaSq, fun _ ⟨i, hi⟩ ↦ hi ▸ hle i τ⟩
  have hBot_mem : ∀ τ, sigmaSq ≤ xBot τ ∧ xBot τ ≤ α + sigmaSq := fun τ ↦
    ⟨le_ciSup ⟨α + sigmaSq, fun _ ⟨i, hi⟩ ↦ hi ▸ hle i τ⟩ 0, ciSup_le fun i ↦ hle i τ⟩
  refine ⟨xBot, hBot_mem, hmono, hLim, ?_, ?_⟩
  · exact knownTimingStateEvolutionStep_tendsto_of_tendsto hσ
      (knownTimingStateEvolution_succ W α sigmaSq xInit) (fun τ' ↦ (hBot_mem τ').1) hLim
  · intro xFP hxFP hfix τ
    have hle_iter : ∀ i τ', knownTimingStateEvolution W α sigmaSq xInit i τ' ≤ xFP τ' := by
      intro i; induction i with
      | zero => exact fun τ' ↦ (hxFP τ').1
      | succ k ih =>
        intro τ'; rw [knownTimingStateEvolution_succ, ← hfix τ']
        exact knownTimingStateEvolutionStep_mono hα
          (knownTimingStateEvolution_pos hα hσ hx_pos k) ih τ'
    exact ciSup_le fun i ↦ hle_iter i τ

end Papers.arxiv_2609_00236
