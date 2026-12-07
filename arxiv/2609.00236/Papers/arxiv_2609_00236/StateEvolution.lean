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
public import Papers.arxiv_2609_00236.CollisionAnalysis
public import Papers.arxiv_2609_00236.CorrelatorAnalysis
public import Papers.arxiv_2609_00236.KnownTimingStateEvolution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asynchronous URA State Evolution and Coupled Iterative Trajectories

Formalizes the asynchronous URA state evolution updates and coupled iterative timing-detection /
multi-user-decoding trajectories in Section III (Eqs. (11)–(16), (19))
of Alireza Karami and Dmitry Trukhachev, *"An Approach to Asynchronous Unsourced Random Access"*,
`arXiv:2609.00236v1`, built on `KnownTimingStateEvolution`, `CorrelatorAnalysis`, and
`CollisionAnalysis`, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_00236.asyncURAGeneralStep`,
  `Papers.arxiv_2609_00236.asyncURAStateEvolutionStep`,
  `Papers.arxiv_2609_00236.asyncURACollisionStep`,
  `Papers.arxiv_2609_00236.asyncURAGeneralStep_anti_alphaPrev_of_xInit_le_one`,
  `Papers.arxiv_2609_00236.asyncURAGeneralStep_not_anti_alphaPrev_of_one_lt_xInit`:
  asynchronous URA state evolution step (Eq. (11)), collision-coupled step
  using `collisionInterferencePower` (Eq. (16)) and `collisionAdjustedLoad` (Eq. (19)), reduction
  to Eq. (9), monotonicity in interference and detected load, and `xInit > 1` counterexample.
- `Papers.arxiv_2609_00236.cumulativeDetectedLoadUpdate`,
  `Papers.arxiv_2609_00236.directDetectedLoadUpdate`,
  `Papers.arxiv_2609_00236.AsyncURAState`,
  `Papers.arxiv_2609_00236.asyncURACumulativeTrajectory`,
  `Papers.arxiv_2609_00236.asyncURADirectTrajectory`,
  `Papers.arxiv_2609_00236.asyncURACollisionCumulativeTrajectory`,
  `Papers.arxiv_2609_00236.asyncURACollisionDirectTrajectory`,
  `Papers.arxiv_2609_00236.asyncURADirectTrajectory_le_asyncURACumulativeTrajectory`,
  `asyncURADirectTrajectory_not_le_asyncURACumulativeTrajectory_of_one_lt_xInit`:
  coupled trajectories combining Eq. (11) with `iterPositionSuccessProb` (Eqs. (13)–(14)) and
  Eqs. (12)/(15), proving multi-iteration reduction to `knownTimingStateEvolution`, collision-load
  invariance, strict upward drift and geometric saturation of Eq. (12) under bounded thresholds,
  and trajectory-level dominance of cumulative over direct load updates (with `xInit > 1`
  counterexample).

## Source correspondence

- Section III, Eqs. (11)–(16), (19), and line 523.

## Formalization Notes

- Section III Eq. (11) (lines 503–507) literally writes `1 / x_{\tau+\tau_1+\tau_2}^{(1)}` for
  the undetected-user interference term. Keeping this literal term requires `xInit ≤ 1` in
  `asyncURAGeneralStep_anti_alphaPrev_of_xInit_le_one` and
  `asyncURADirectTrajectory_le_asyncURACumulativeTrajectory`, and fails when `xInit > 1` (see
  `asyncURAGeneralStep_not_anti_alphaPrev_of_one_lt_xInit` and
  `asyncURADirectTrajectory_not_le_asyncURACumulativeTrajectory_of_one_lt_xInit`), while holding
  automatically for unit undetected-packet power `xInit = fun _ ↦ 1` (`*_unit_init`).
-/

public section

namespace Papers.arxiv_2609_00236

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

private lemma card_Icc_neg_self (W : ℕ) : (Icc (-(W : ℤ)) (W : ℤ)).card = 2 * W + 1 := by
  rw [Int.card_Icc]
  omega

private lemma two_mul_add_one_pos (W : ℕ) : (0 : ℝ) < ((2 * W + 1 : ℕ) : ℝ) := by positivity

/-! ### 1. Asynchronous URA State Evolution Step (Section III, Eqs. (11), (16), (19)) -/

/-- General position-dependent-load asynchronous URA state evolution step (extending Eq. (11) to
allow collision-adjusted target load `αEff : ℤ → ℝ` from Eq. (19)). -/
noncomputable def asyncURAGeneralStep (W : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (xInit xPrev αPrev : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (i : ℕ) (z : ℤ → ℝ) (τ : ℤ) : ℝ :=
  (1 / ((2 * W + 1 : ℕ) : ℝ)) *
    ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
      αPrev (τ + τ₁) *
        bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
          ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) +
  (1 / ((2 * W + 1 : ℕ) : ℝ)) *
    ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
      ((αEff (τ + τ₁) - αPrev (τ + τ₁)) / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) +
  (∑ i' ∈ Icc 1 i, ySeq i' τ) + z τ + sigmaSq

lemma asyncURAGeneralStep_def (W : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (xInit xPrev αPrev : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (i : ℕ) (z : ℤ → ℝ) (τ : ℤ) :
    asyncURAGeneralStep W αEff sigmaSq xInit xPrev αPrev ySeq i z τ =
      (1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          αPrev (τ + τ₁) *
            bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
              ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) +
      (1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          ((αEff (τ + τ₁) - αPrev (τ + τ₁)) / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) +
      (∑ i' ∈ Icc 1 i, ySeq i' τ) + z τ + sigmaSq := by
  unfold asyncURAGeneralStep; rfl

/-- One step of the asynchronous URA state evolution recursion (Eq. (11)). -/
noncomputable def asyncURAStateEvolutionStep (W : ℕ) (α sigmaSq : ℝ)
    (xInit xPrev αPrev : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (i : ℕ) (z : ℤ → ℝ) (τ : ℤ) : ℝ :=
  asyncURAGeneralStep W (fun _ ↦ α) sigmaSq xInit xPrev αPrev ySeq i z τ

lemma asyncURAStateEvolutionStep_def (W : ℕ) (α sigmaSq : ℝ)
    (xInit xPrev αPrev : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (i : ℕ) (z : ℤ → ℝ) (τ : ℤ) :
    asyncURAStateEvolutionStep W α sigmaSq xInit xPrev αPrev ySeq i z τ =
      (1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          αPrev (τ + τ₁) *
            bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
              ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) +
      (1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          ((α - αPrev (τ + τ₁)) / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) +
      (∑ i' ∈ Icc 1 i, ySeq i' τ) + z τ + sigmaSq := by
  rw [asyncURAStateEvolutionStep, asyncURAGeneralStep_def]

/-- Collision-coupled asynchronous URA state evolution step incorporating `z_τ` (Eq. (16)) and
collision-adjusted load `α - N_{col,τ} / M` (Eq. (19)). -/
noncomputable def asyncURACollisionStep (W M : ℕ) (α sigmaSq : ℝ) (N_col : ℤ → ℝ)
    (xInit xPrev αPrev : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (i : ℕ) (τ : ℤ) : ℝ :=
  asyncURAGeneralStep W (fun τ' ↦ collisionAdjustedLoad M α (N_col τ')) sigmaSq
    xInit xPrev αPrev ySeq i (collisionInterferencePower M W N_col) τ

lemma asyncURACollisionStep_def (W M : ℕ) (α sigmaSq : ℝ) (N_col : ℤ → ℝ)
    (xInit xPrev αPrev : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (i : ℕ) (τ : ℤ) :
    asyncURACollisionStep W M α sigmaSq N_col xInit xPrev αPrev ySeq i τ =
      asyncURAGeneralStep W (fun τ' ↦ collisionAdjustedLoad M α (N_col τ')) sigmaSq
        xInit xPrev αPrev ySeq i (collisionInterferencePower M W N_col) τ := by
  unfold asyncURACollisionStep; rfl

/-- When `N_col = 0`, `asyncURACollisionStep` reduces to Eq. (11) with `z = 0`. -/
theorem asyncURACollisionStep_eq_of_zero_col (W M : ℕ) (α sigmaSq : ℝ)
    {N_col : ℤ → ℝ} (hN : ∀ τ', N_col τ' = 0)
    (xInit xPrev αPrev : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (i : ℕ) (τ : ℤ) :
    asyncURACollisionStep W M α sigmaSq N_col xInit xPrev αPrev ySeq i τ =
      asyncURAStateEvolutionStep W α sigmaSq xInit xPrev αPrev ySeq i (fun _ ↦ 0) τ := by
  have hz : collisionInterferencePower M W N_col = fun _ ↦ 0 := by
    ext τ'; simp [collisionInterferencePower_def, hN]
  have hload : (fun τ' ↦ collisionAdjustedLoad M α (N_col τ')) = fun _ ↦ α := by
    ext τ'; simp [collisionAdjustedLoad_def, hN]
  rw [asyncURACollisionStep_def, asyncURAStateEvolutionStep, hz, hload]

/-- Noise-power lower bound `σ^2 ≤ asyncURAGeneralStep`. -/
theorem sigmaSq_le_asyncURAGeneralStep {W : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ}
    {xInit xPrev αPrev : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {i : ℕ} {z : ℤ → ℝ} {τ : ℤ}
    (hαPrev_nonneg : ∀ τ', 0 ≤ αPrev τ') (hαPrev_le : ∀ τ', αPrev τ' ≤ αEff τ')
    (hxInit : ∀ τ', 0 ≤ xInit τ') (hy : ∀ i' ∈ Icc 1 i, 0 ≤ ySeq i' τ) (hz : 0 ≤ z τ) :
    sigmaSq ≤ asyncURAGeneralStep W αEff sigmaSq xInit xPrev αPrev ySeq i z τ := by
  rw [asyncURAGeneralStep_def]
  have hdet :
      0 ≤ (1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          αPrev (τ + τ₁) *
            bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
              ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) :=
    mul_nonneg (by positivity)
      (sum_nonneg fun τ₁ _ ↦ mul_nonneg (hαPrev_nonneg _) (bpskAWGNMMSE_nonneg _))
  have hundet :
      0 ≤ (1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          ((αEff (τ + τ₁) - αPrev (τ + τ₁)) / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) :=
    mul_nonneg (by positivity) (sum_nonneg fun τ₁ _ ↦ mul_nonneg
      (div_nonneg (sub_nonneg.mpr (hαPrev_le _)) (two_mul_add_one_pos W).le)
      (sum_nonneg fun τ₂ _ ↦ one_div_nonneg.mpr (hxInit _)))
  have hy_sum : 0 ≤ ∑ i' ∈ Icc 1 i, ySeq i' τ := sum_nonneg hy
  linarith

/-- Noise-power lower bound for `asyncURAStateEvolutionStep`. -/
theorem sigmaSq_le_asyncURAStateEvolutionStep {W : ℕ} {α sigmaSq : ℝ}
    {xInit xPrev αPrev : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {i : ℕ} {z : ℤ → ℝ} {τ : ℤ}
    (hαPrev_nonneg : ∀ τ', 0 ≤ αPrev τ') (hαPrev_le : ∀ τ', αPrev τ' ≤ α)
    (hxInit : ∀ τ', 0 ≤ xInit τ') (hy : ∀ i' ∈ Icc 1 i, 0 ≤ ySeq i' τ) (hz : 0 ≤ z τ) :
    sigmaSq ≤ asyncURAStateEvolutionStep W α sigmaSq xInit xPrev αPrev ySeq i z τ :=
  sigmaSq_le_asyncURAGeneralStep hαPrev_nonneg hαPrev_le hxInit hy hz

/-- Strict positivity of `asyncURAStateEvolutionStep` when `0 < σ^2`. -/
theorem asyncURAStateEvolutionStep_pos {W : ℕ} {α sigmaSq : ℝ}
    {xInit xPrev αPrev : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {i : ℕ} {z : ℤ → ℝ} {τ : ℤ}
    (hσ : 0 < sigmaSq) (hαPrev_nonneg : ∀ τ', 0 ≤ αPrev τ') (hαPrev_le : ∀ τ', αPrev τ' ≤ α)
    (hxInit : ∀ τ', 0 ≤ xInit τ') (hy : ∀ i' ∈ Icc 1 i, 0 ≤ ySeq i' τ) (hz : 0 ≤ z τ) :
    0 < asyncURAStateEvolutionStep W α sigmaSq xInit xPrev αPrev ySeq i z τ :=
  lt_of_lt_of_le hσ
    (sigmaSq_le_asyncURAStateEvolutionStep hαPrev_nonneg hαPrev_le hxInit hy hz)

/-- Reduction of Eq. (11) to Eq. (9) when `αPrev = α`, `ySeq = 0`, and `z = 0`. -/
theorem asyncURAStateEvolutionStep_eq_knownTimingStateEvolutionStep
    {W : ℕ} {α sigmaSq : ℝ} {xInit xPrev αPrev : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ}
    {i : ℕ} {z : ℤ → ℝ} {τ : ℤ}
    (hαPrev : ∀ τ', αPrev τ' = α) (hy : ∀ i' ∈ Icc 1 i, ySeq i' τ = 0) (hz : z τ = 0) :
    asyncURAStateEvolutionStep W α sigmaSq xInit xPrev αPrev ySeq i z τ =
      knownTimingStateEvolutionStep W α sigmaSq xPrev τ := by
  rw [asyncURAStateEvolutionStep_def, knownTimingStateEvolutionStep_def]
  have hdet :
      (1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          αPrev (τ + τ₁) *
            bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
              ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) =
      (α / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) := by
    simp only [hαPrev, ← mul_sum]; ring
  have hundet :
      (1 / ((2 * W + 1 : ℕ) : ℝ)) *
        ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
          ((α - αPrev (τ + τ₁)) / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) = 0 := by
    simp [hαPrev]
  rw [hdet, hundet, sum_eq_zero hy, hz]
  ring

/-- Monotonicity of `asyncURAGeneralStep` in previous interference `xPrev`. -/
theorem asyncURAGeneralStep_mono_xPrev {W : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ}
    {xInit xPrev₁ xPrev₂ αPrev : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {i : ℕ} {z : ℤ → ℝ} {τ : ℤ}
    (hαPrev : ∀ τ', 0 ≤ αPrev τ') (hx₁ : ∀ τ', 0 < xPrev₁ τ') (hx : ∀ τ', xPrev₁ τ' ≤ xPrev₂ τ') :
    asyncURAGeneralStep W αEff sigmaSq xInit xPrev₁ αPrev ySeq i z τ ≤
      asyncURAGeneralStep W αEff sigmaSq xInit xPrev₂ αPrev ySeq i z τ := by
  rw [asyncURAGeneralStep_def, asyncURAGeneralStep_def]
  have hdet :
      ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
        αPrev (τ + τ₁) *
          bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev₁ (τ + τ₁ + τ₂)) ≤
      ∑ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
        αPrev (τ + τ₁) *
          bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev₂ (τ + τ₁ + τ₂)) := by
    refine sum_le_sum fun τ₁ _ ↦ mul_le_mul_of_nonneg_left ?_ (hαPrev _)
    set s₁ := (1 / ((2 * W + 1 : ℕ) : ℝ)) * ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev₁ (τ + τ₁ + τ₂)
    set s₂ := (1 / ((2 * W + 1 : ℕ) : ℝ)) * ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev₂ (τ + τ₁ + τ₂)
    have hs₂_nn : 0 ≤ s₂ := mul_nonneg (by positivity)
      (sum_nonneg fun τ₂ _ ↦ one_div_nonneg.mpr ((hx₁ _).trans_le (hx _)).le)
    have hs_le : s₂ ≤ s₁ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun τ₂ _ ↦ one_div_le_one_div_of_le (hx₁ _) (hx _)) (by positivity)
    exact bpskAWGNMMSE_strictAntiOn.antitoneOn hs₂_nn (hs₂_nn.trans hs_le) hs_le
  have h1 := mul_le_mul_of_nonneg_left hdet (by positivity : 0 ≤ 1 / ((2 * W + 1 : ℕ) : ℝ))
  linarith

/-- Higher detected load `αPrev₁ ≤ αPrev₂` reduces `asyncURAGeneralStep` when `0 ≤ xPrev` and
`0 < xInit τ' ≤ 1`. -/
theorem asyncURAGeneralStep_anti_alphaPrev_of_xInit_le_one {W : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ}
    {xInit xPrev αPrev₁ αPrev₂ : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {i : ℕ} {z : ℤ → ℝ} {τ : ℤ}
    (hxInit_pos : ∀ τ', 0 < xInit τ') (hxInit_le : ∀ τ', xInit τ' ≤ 1)
    (hxPrev : ∀ τ', 0 ≤ xPrev τ') (hα : ∀ τ', αPrev₁ τ' ≤ αPrev₂ τ') :
    asyncURAGeneralStep W αEff sigmaSq xInit xPrev αPrev₂ ySeq i z τ ≤
      asyncURAGeneralStep W αEff sigmaSq xInit xPrev αPrev₁ ySeq i z τ := by
  have hW : ((2 * W + 1 : ℕ) : ℝ) ≠ 0 := (two_mul_add_one_pos W).ne'
  rw [asyncURAGeneralStep_def, asyncURAGeneralStep_def]
  have hpair :
      ∀ τ₁ ∈ Icc (-(W : ℤ)) (W : ℤ),
        αPrev₂ (τ + τ₁) *
            bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
              ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) +
          ((αEff (τ + τ₁) - αPrev₂ (τ + τ₁)) / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) ≤
        αPrev₁ (τ + τ₁) *
            bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
              ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂)) +
          ((αEff (τ + τ₁) - αPrev₁ (τ + τ₁)) / ((2 * W + 1 : ℕ) : ℝ)) *
            ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) := by
    intro τ₁ _
    set g := bpskAWGNMMSE ((1 / ((2 * W + 1 : ℕ) : ℝ)) *
      ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xPrev (τ + τ₁ + τ₂))
    set u := (1 / ((2 * W + 1 : ℕ) : ℝ)) * ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂)
    have hg_le : g ≤ 1 := bpskAWGNMMSE_le_one
      (mul_nonneg (by positivity) (sum_nonneg fun τ₂ _ ↦ one_div_nonneg.mpr (hxPrev _)))
    have hu_ge : 1 ≤ u := by
      have hsum : ((2 * W + 1 : ℕ) : ℝ) ≤
          ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) := by
        calc ((2 * W + 1 : ℕ) : ℝ)
            = ∑ _τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), (1 : ℝ) := by
              rw [sum_const, card_Icc_neg_self, nsmul_eq_mul, mul_one]
          _ ≤ ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) :=
              sum_le_sum fun τ₂ _ ↦ one_le_one_div (hxInit_pos _) (hxInit_le _)
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / ((2 * W + 1 : ℕ) : ℝ))
      rwa [one_div_mul_cancel hW] at hmul
    have hdiff : 0 ≤ (αPrev₂ (τ + τ₁) - αPrev₁ (τ + τ₁)) * (u - g) :=
      mul_nonneg (sub_nonneg.mpr (hα _)) (by linarith)
    have hrew (a : ℝ) :
        ((αEff (τ + τ₁) - a) / ((2 * W + 1 : ℕ) : ℝ)) *
          ∑ τ₂ ∈ Icc (-(W : ℤ)) (W : ℤ), 1 / xInit (τ + τ₁ + τ₂) = (αEff (τ + τ₁) - a) * u := by
      dsimp only [u]; ring
    rw [hrew, hrew]
    linarith
  have hsum_le := sum_le_sum hpair
  simp only [sum_add_distrib] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / ((2 * W + 1 : ℕ) : ℝ))
  linarith

/-- In the unit undetected-packet power case `xInit = fun _ ↦ 1` (where `1 / xInit = 1 =
g_{mse}(0)`), higher detected load `αPrev₁ ≤ αPrev₂` reduces `asyncURAGeneralStep` without any
extra hypothesis on `xInit`. -/
theorem asyncURAGeneralStep_anti_alphaPrev_unit_init {W : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ}
    {xPrev αPrev₁ αPrev₂ : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {i : ℕ} {z : ℤ → ℝ} {τ : ℤ}
    (hxPrev : ∀ τ', 0 ≤ xPrev τ') (hα : ∀ τ', αPrev₁ τ' ≤ αPrev₂ τ') :
    asyncURAGeneralStep W αEff sigmaSq (fun _ ↦ 1) xPrev αPrev₂ ySeq i z τ ≤
      asyncURAGeneralStep W αEff sigmaSq (fun _ ↦ 1) xPrev αPrev₁ ySeq i z τ :=
  asyncURAGeneralStep_anti_alphaPrev_of_xInit_le_one (fun _ ↦ one_pos) (fun _ ↦ le_rfl)
    hxPrev hα

/-- Sharpness of `xInit ≤ 1` in Eq. (11) (`Approach_for_Asynchronous_URA_paper_V3.tex:503–506`):
when `xInit = fun _ ↦ 2`, increasing `αPrev` from `0` to `1` strictly increases
`asyncURAGeneralStep` for sufficiently large `xPrev`. -/
theorem asyncURAGeneralStep_not_anti_alphaPrev_of_one_lt_xInit :
    ∃ c : ℝ, 0 < c ∧
      asyncURAGeneralStep 0 (fun _ ↦ 2) 1 (fun _ ↦ 2) (fun _ ↦ c) (fun _ ↦ 0)
          (fun _ _ ↦ 0) 0 (fun _ ↦ 0) 0 <
        asyncURAGeneralStep 0 (fun _ ↦ 2) 1 (fun _ ↦ 2) (fun _ ↦ c) (fun _ ↦ 1)
          (fun _ _ ↦ 0) 0 (fun _ ↦ 0) 0 := by
  have hlim : Tendsto (fun x : ℝ ↦ bpskAWGNMMSE (1 / x)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0))
    have hcomp : Tendsto (fun x : ℝ ↦ bpskAWGNMMSE (1 / x)) atTop (𝓝 (bpskAWGNMMSE 0)) :=
      continuous_bpskAWGNMMSE.continuousAt.tendsto.comp hinv
    rwa [bpskAWGNMMSE_zero] at hcomp
  obtain ⟨M, hM⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max 1 M, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  have hgt : (1 / 2 : ℝ) < bpskAWGNMMSE (1 / max 1 M) := hM (max 1 M) (le_max_right _ _)
  simp only [asyncURAGeneralStep_def, Nat.cast_zero, neg_zero, mul_zero, zero_add,
    Finset.Icc_self, add_zero, div_one, one_mul, Nat.cast_one]
  norm_num at hgt ⊢
  linarith

/-- Collision-coupled bridge to `CollisionAnalysis`: when
`N_col _ = expectedCollidedPackets L_τ n_τ`, `z_τ ≥ 0` and
`collisionAdjustedLoad M (L / M) (N_col τ) ∈ [0, L / M]` for `0 < M`, `0 < n_τ`, and `L_τ ≤ L`. -/
theorem collisionAdjustedLoad_expectedCollidedPackets_mem_Icc {L L_τ n_τ M W : ℕ}
    (hM : 0 < M) (hn : 0 < n_τ) (hL : L_τ ≤ L) (τ : ℤ) :
    0 ≤ collisionAdjustedLoad M ((L : ℝ) / (M : ℝ)) (expectedCollidedPackets L_τ n_τ) ∧
      collisionAdjustedLoad M ((L : ℝ) / (M : ℝ)) (expectedCollidedPackets L_τ n_τ) ≤
        (L : ℝ) / (M : ℝ) ∧
      0 ≤ collisionInterferencePower M W (fun _ ↦ expectedCollidedPackets L_τ n_τ) τ := by
  have hnonneg : 0 ≤ expectedCollidedPackets L_τ n_τ := expectedCollidedPackets_nonneg L_τ n_τ
  have hle : expectedCollidedPackets L_τ n_τ ≤ (L : ℝ) :=
    (expectedCollidedPackets_le hn).trans (Nat.cast_le.mpr hL)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [collisionAdjustedLoad_def, collisionInterferencePower_def]
  exact ⟨by linarith [div_le_div_of_nonneg_right hle hMpos.le],
    by linarith [div_nonneg hnonneg hMpos.le],
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ hnonneg)⟩

/-! ### 2. Detected-Load Updates and Coupled Iterative Trajectories (Eqs. (11)–(16), (19)) -/

/-- Cumulative detected-load recurrence
`α_τ^{(i)} = α_τ^{(i-1)} + (α - α_τ^{(i-1)}) p_{success,τ}^{(i)}` (Eq. (12), line 511). -/
def cumulativeDetectedLoadUpdate (α αPrev pSucc : ℝ) : ℝ :=
  αPrev + (α - αPrev) * pSucc

lemma cumulativeDetectedLoadUpdate_def (α αPrev pSucc : ℝ) :
    cumulativeDetectedLoadUpdate α αPrev pSucc = αPrev + (α - αPrev) * pSucc := by
  unfold cumulativeDetectedLoadUpdate; rfl

/-- Direct detected-load update `α_τ^{(i)} = α p_{success,τ}^{(i)}` (Eq. (15), line 525). -/
def directDetectedLoadUpdate (α pSucc : ℝ) : ℝ := α * pSucc

lemma directDetectedLoadUpdate_def (α pSucc : ℝ) :
    directDetectedLoadUpdate α pSucc = α * pSucc := by
  unfold directDetectedLoadUpdate; rfl

/-- Invariance of `[αPrev, α]` under `cumulativeDetectedLoadUpdate`. -/
theorem cumulativeDetectedLoadUpdate_mem_Icc {α αPrev pSucc : ℝ}
    (hα : αPrev ≤ α) (hp0 : 0 ≤ pSucc) (hp1 : pSucc ≤ 1) :
    αPrev ≤ cumulativeDetectedLoadUpdate α αPrev pSucc ∧
      cumulativeDetectedLoadUpdate α αPrev pSucc ≤ α := by
  rw [cumulativeDetectedLoadUpdate_def]
  have hdiff : 0 ≤ α - αPrev := sub_nonneg.mpr hα
  have hmul0 : 0 ≤ (α - αPrev) * pSucc := mul_nonneg hdiff hp0
  have hmul1 : (α - αPrev) * pSucc ≤ α - αPrev := by
    simpa using mul_le_mul_of_nonneg_left hp1 hdiff
  exact ⟨by linarith, by linarith⟩

/-- Strict upward drift of `cumulativeDetectedLoadUpdate` when `αPrev < α` and `0 < pSucc`. -/
theorem cumulativeDetectedLoadUpdate_gt_prev {α αPrev pSucc : ℝ}
    (hα : αPrev < α) (hp : 0 < pSucc) :
    αPrev < cumulativeDetectedLoadUpdate α αPrev pSucc := by
  rw [cumulativeDetectedLoadUpdate_def]
  linarith [mul_pos (sub_pos.mpr hα) hp]

/-- Gap contraction identity for Eq. (12). -/
theorem sub_cumulativeDetectedLoadUpdate (α αPrev pSucc : ℝ) :
    α - cumulativeDetectedLoadUpdate α αPrev pSucc = (1 - pSucc) * (α - αPrev) := by
  rw [cumulativeDetectedLoadUpdate_def]; ring

/-- Difference between cumulative update (Eq. (12)) and direct update (Eq. (15)). -/
theorem cumulativeDetectedLoadUpdate_sub_directDetectedLoadUpdate (α αPrev pSucc : ℝ) :
    cumulativeDetectedLoadUpdate α αPrev pSucc - directDetectedLoadUpdate α pSucc =
      αPrev * (1 - pSucc) := by
  rw [cumulativeDetectedLoadUpdate_def, directDetectedLoadUpdate_def]; ring

/-- For `0 ≤ αPrev` and `pSucc ≤ 1`, direct update is at most cumulative update. -/
theorem directDetectedLoadUpdate_le_cumulativeDetectedLoadUpdate {α αPrev pSucc : ℝ}
    (hαPrev : 0 ≤ αPrev) (hp1 : pSucc ≤ 1) :
    directDetectedLoadUpdate α pSucc ≤ cumulativeDetectedLoadUpdate α αPrev pSucc := by
  have hdiff := cumulativeDetectedLoadUpdate_sub_directDetectedLoadUpdate α αPrev pSucc
  linarith [mul_nonneg hαPrev (sub_nonneg.mpr hp1)]

/-- For `0 < αPrev` and `pSucc < 1`, direct update is strictly smaller than cumulative update. -/
theorem directDetectedLoadUpdate_lt_cumulativeDetectedLoadUpdate {α αPrev pSucc : ℝ}
    (hαPrev : 0 < αPrev) (hp1 : pSucc < 1) :
    directDetectedLoadUpdate α pSucc < cumulativeDetectedLoadUpdate α αPrev pSucc := by
  have hdiff := cumulativeDetectedLoadUpdate_sub_directDetectedLoadUpdate α αPrev pSucc
  linarith [mul_pos hαPrev (sub_pos.mpr hp1)]

/-- Joint state `(x, alphaDet)` of coupled asynchronous URA state evolution at iteration `i`. -/
@[ext]
structure AsyncURAState where
  /-- Interference-and-noise power profile `x_τ^{(i)}` (Section III, Eq. (11)). -/
  x : ℤ → ℝ
  /-- Detected normalized user load profile `α_τ^{(i)}` (Eq. (12) or Eq. (15)). -/
  alphaDet : ℤ → ℝ

/-- Coupled asynchronous URA trajectory using Eq. (11), Eqs. (13)–(14), and Eq. (12). -/
noncomputable def asyncURACumulativeTrajectory (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ) :
    ℕ → AsyncURAState
  | 0 => ⟨xInit, αInit⟩
  | i + 1 =>
      let prev := asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z i
      let xNext := asyncURAGeneralStep W αEff sigmaSq xInit prev.x prev.alphaDet ySeq (i + 1) z
      ⟨xNext, fun τ ↦ cumulativeDetectedLoadUpdate (αEff τ) (prev.alphaDet τ)
        (iterPositionSuccessProb (Thr (i + 1) τ) (N_p : ℝ) (xNext τ))⟩

@[simp]
lemma asyncURACumulativeTrajectory_zero (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ) :
    asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z 0 = ⟨xInit, αInit⟩ :=
  asyncURACumulativeTrajectory.eq_1 W N_p αEff sigmaSq Thr xInit αInit ySeq z

@[simp]
lemma asyncURACumulativeTrajectory_succ_x (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ)
    (i : ℕ) (τ : ℤ) :
    (asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z (i + 1)).x τ =
      asyncURAGeneralStep W αEff sigmaSq xInit
        (asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z i).x
        (asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z i).alphaDet
        ySeq (i + 1) z τ := by
  rw [asyncURACumulativeTrajectory.eq_2]

@[simp]
lemma asyncURACumulativeTrajectory_succ_alphaDet (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ)
    (i : ℕ) (τ : ℤ) :
    (asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z (i + 1)).alphaDet τ =
      cumulativeDetectedLoadUpdate (αEff τ)
        ((asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z i).alphaDet τ)
        (iterPositionSuccessProb (Thr (i + 1) τ) (N_p : ℝ)
          ((asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z
            (i + 1)).x τ)) := by
  rw [asyncURACumulativeTrajectory.eq_2]

/-- Coupled asynchronous URA trajectory using Eq. (11), Eqs. (13)–(14), and Eq. (15). -/
noncomputable def asyncURADirectTrajectory (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ) :
    ℕ → AsyncURAState
  | 0 => ⟨xInit, αInit⟩
  | i + 1 =>
      let prev := asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z i
      let xNext := asyncURAGeneralStep W αEff sigmaSq xInit prev.x prev.alphaDet ySeq (i + 1) z
      ⟨xNext, fun τ ↦ directDetectedLoadUpdate (αEff τ)
        (iterPositionSuccessProb (Thr (i + 1) τ) (N_p : ℝ) (xNext τ))⟩

@[simp]
lemma asyncURADirectTrajectory_zero (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ) :
    asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z 0 = ⟨xInit, αInit⟩ :=
  asyncURADirectTrajectory.eq_1 W N_p αEff sigmaSq Thr xInit αInit ySeq z

@[simp]
lemma asyncURADirectTrajectory_succ_x (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ)
    (i : ℕ) (τ : ℤ) :
    (asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z (i + 1)).x τ =
      asyncURAGeneralStep W αEff sigmaSq xInit
        (asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z i).x
        (asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z i).alphaDet
        ySeq (i + 1) z τ := by
  rw [asyncURADirectTrajectory.eq_2]

@[simp]
lemma asyncURADirectTrajectory_succ_alphaDet (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ)
    (i : ℕ) (τ : ℤ) :
    (asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z (i + 1)).alphaDet τ =
      directDetectedLoadUpdate (αEff τ)
        (iterPositionSuccessProb (Thr (i + 1) τ) (N_p : ℝ)
          ((asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z
            (i + 1)).x τ)) := by
  rw [asyncURADirectTrajectory.eq_2]

/-- Collision-coupled cumulative trajectory (Eqs. (11)–(14), (16), (19)). -/
noncomputable def asyncURACollisionCumulativeTrajectory (W M N_p : ℕ) (α sigmaSq : ℝ)
    (N_col : ℤ → ℝ) (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) :
    ℕ → AsyncURAState :=
  asyncURACumulativeTrajectory W N_p (fun τ ↦ collisionAdjustedLoad M α (N_col τ)) sigmaSq Thr
    xInit αInit ySeq (collisionInterferencePower M W N_col)

lemma asyncURACollisionCumulativeTrajectory_def (W M N_p : ℕ) (α sigmaSq : ℝ)
    (N_col : ℤ → ℝ) (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) :
    asyncURACollisionCumulativeTrajectory W M N_p α sigmaSq N_col Thr xInit αInit ySeq =
      asyncURACumulativeTrajectory W N_p (fun τ ↦ collisionAdjustedLoad M α (N_col τ)) sigmaSq Thr
        xInit αInit ySeq (collisionInterferencePower M W N_col) := by
  unfold asyncURACollisionCumulativeTrajectory; rfl

/-- Collision-coupled direct trajectory (Eqs. (11), (13)–(16), (19)). -/
noncomputable def asyncURACollisionDirectTrajectory (W M N_p : ℕ) (α sigmaSq : ℝ)
    (N_col : ℤ → ℝ) (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) :
    ℕ → AsyncURAState :=
  asyncURADirectTrajectory W N_p (fun τ ↦ collisionAdjustedLoad M α (N_col τ)) sigmaSq Thr
    xInit αInit ySeq (collisionInterferencePower M W N_col)

lemma asyncURACollisionDirectTrajectory_def (W M N_p : ℕ) (α sigmaSq : ℝ)
    (N_col : ℤ → ℝ) (Thr : ℕ → ℤ → ℝ) (xInit αInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) :
    asyncURACollisionDirectTrajectory W M N_p α sigmaSq N_col Thr xInit αInit ySeq =
      asyncURADirectTrajectory W N_p (fun τ ↦ collisionAdjustedLoad M α (N_col τ)) sigmaSq Thr
        xInit αInit ySeq (collisionInterferencePower M W N_col) := by
  unfold asyncURACollisionDirectTrajectory; rfl

/-- Invariance, positivity, and monotone detected load along `asyncURACumulativeTrajectory`. -/
theorem asyncURACumulativeTrajectory_bounds {W N_p : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ}
    {Thr : ℕ → ℤ → ℝ} {xInit αInit : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {z : ℤ → ℝ}
    (hNp : 0 < N_p) (hσ : 0 < sigmaSq) (hα0 : ∀ τ, 0 ≤ αInit τ ∧ αInit τ ≤ αEff τ)
    (hx0 : ∀ τ, 0 < xInit τ) (hy : ∀ i τ, 0 ≤ ySeq i τ) (hz : ∀ τ, 0 ≤ z τ) :
    let cum := asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z
    ∀ i τ, 0 < (cum i).x τ ∧ sigmaSq ≤ (cum (i + 1)).x τ ∧
      0 ≤ (cum i).alphaDet τ ∧ (cum i).alphaDet τ ≤ αEff τ ∧
      (cum i).alphaDet τ ≤ (cum (i + 1)).alphaDet τ := by
  intro cum
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr hNp
  have hInv : ∀ i τ, 0 < (cum i).x τ ∧ 0 ≤ (cum i).alphaDet τ ∧ (cum i).alphaDet τ ≤ αEff τ := by
    intro i; induction i with
    | zero => exact fun τ ↦ ⟨hx0 τ, (hα0 τ).1, (hα0 τ).2⟩
    | succ k ih =>
      intro τ
      have hx_step : sigmaSq ≤ (cum (k + 1)).x τ :=
        sigmaSq_le_asyncURAGeneralStep (fun τ' ↦ (ih τ').2.1) (fun τ' ↦ (ih τ').2.2)
          (fun τ' ↦ (hx0 τ').le) (fun i' _ ↦ hy i' τ) (hz τ)
      have hx_pos : 0 < (cum (k + 1)).x τ := lt_of_lt_of_le hσ hx_step
      have hp0 := (iterPositionSuccessProb_pos (Thr := Thr (k + 1) τ) hNp_pos hx_pos).le
      have hp1 := (iterPositionSuccessProb_lt_one (Thr := Thr (k + 1) τ) hNp_pos hx_pos).le
      obtain ⟨hlo, hhi⟩ := cumulativeDetectedLoadUpdate_mem_Icc (ih τ).2.2 hp0 hp1
      exact ⟨hx_pos, (ih τ).2.1.trans hlo, hhi⟩
  intro i τ
  obtain ⟨hx_i, hα_nn, hα_le⟩ := hInv i τ
  have hx_next : sigmaSq ≤ (cum (i + 1)).x τ :=
    sigmaSq_le_asyncURAGeneralStep (fun τ' ↦ (hInv i τ').2.1) (fun τ' ↦ (hInv i τ').2.2)
      (fun τ' ↦ (hx0 τ').le) (fun i' _ ↦ hy i' τ) (hz τ)
  have hx_next_pos : 0 < (cum (i + 1)).x τ := lt_of_lt_of_le hσ hx_next
  have hp0 := (iterPositionSuccessProb_pos (Thr := Thr (i + 1) τ) hNp_pos hx_next_pos).le
  have hp1 := (iterPositionSuccessProb_lt_one (Thr := Thr (i + 1) τ) hNp_pos hx_next_pos).le
  exact ⟨hx_i, hx_next, hα_nn, hα_le, (cumulativeDetectedLoadUpdate_mem_Icc hα_le hp0 hp1).1⟩

/-- Multi-iteration reduction of Eqs. (11)–(12) back to Eq. (9) (`knownTimingStateEvolution`):
when all packets start detected (`αInit = α`), false alarms vanish (`ySeq = 0`), and collisions
vanish (`z = 0`), every iteration agrees identically with `knownTimingStateEvolution`. -/
theorem asyncURACumulativeTrajectory_eq_knownTimingStateEvolution
    {W N_p : ℕ} {α sigmaSq : ℝ} {Thr : ℕ → ℤ → ℝ} {xInit : ℤ → ℝ}
    {ySeq : ℕ → ℤ → ℝ} {z : ℤ → ℝ}
    (hy : ∀ i τ, ySeq i τ = 0) (hz : ∀ τ, z τ = 0) :
    ∀ i : ℕ,
      (asyncURACumulativeTrajectory W N_p (fun _ ↦ α) sigmaSq Thr
          xInit (fun _ ↦ α) ySeq z i).x =
        knownTimingStateEvolution W α sigmaSq xInit i ∧
      (asyncURACumulativeTrajectory W N_p (fun _ ↦ α) sigmaSq Thr
          xInit (fun _ ↦ α) ySeq z i).alphaDet = fun _ ↦ α := by
  intro i
  induction i with
  | zero => simp
  | succ k ih =>
    refine ⟨funext fun τ ↦ ?_, funext fun τ ↦ ?_⟩
    · rw [asyncURACumulativeTrajectory_succ_x, knownTimingStateEvolution_succ]
      exact (asyncURAStateEvolutionStep_eq_knownTimingStateEvolutionStep
        (fun τ' ↦ congrFun ih.2 τ') (fun i' _ ↦ hy i' τ) (hz τ)).trans
        (by rw [ih.1])
    · rw [asyncURACumulativeTrajectory_succ_alphaDet, congrFun ih.2 τ,
        cumulativeDetectedLoadUpdate_def]
      ring

/-- Full coupled collision-trajectory bounds combining `CollisionAnalysis.expectedCollidedPackets`
(Eqs. (16)–(17), (19)) with `asyncURACollisionCumulativeTrajectory`. -/
theorem asyncURACollisionCumulativeTrajectory_bounds_of_expectedCollidedPackets
    {W M N_p L L_τ n_τ : ℕ} (hM : 0 < M) (hNp : 0 < N_p) (hn : 0 < n_τ) (hL : L_τ ≤ L)
    {sigmaSq : ℝ} (hσ : 0 < sigmaSq) (Thr : ℕ → ℤ → ℝ)
    {xInit : ℤ → ℝ} (hx0 : ∀ τ, 0 < xInit τ) {ySeq : ℕ → ℤ → ℝ} (hy : ∀ i τ, 0 ≤ ySeq i τ) :
    let traj := asyncURACollisionCumulativeTrajectory W M N_p ((L : ℝ) / (M : ℝ)) sigmaSq
      (fun _ ↦ expectedCollidedPackets L_τ n_τ) Thr xInit (fun _ ↦ 0) ySeq
    ∀ i τ, 0 < (traj i).x τ ∧ sigmaSq ≤ (traj (i + 1)).x τ ∧
      0 ≤ (traj i).alphaDet τ ∧
      (traj i).alphaDet τ ≤
        collisionAdjustedLoad M ((L : ℝ) / (M : ℝ)) (expectedCollidedPackets L_τ n_τ) ∧
      (traj i).alphaDet τ ≤ (traj (i + 1)).alphaDet τ := by
  intro traj i τ
  dsimp only [traj]
  rw [asyncURACollisionCumulativeTrajectory_def]
  exact asyncURACumulativeTrajectory_bounds (W := W) (Thr := Thr) hNp hσ
    (αInit := fun _ ↦ 0)
    (fun s ↦ ⟨le_rfl, (collisionAdjustedLoad_expectedCollidedPackets_mem_Icc
      (W := W) hM hn hL s).1⟩)
    hx0 hy
    (fun s ↦ (collisionAdjustedLoad_expectedCollidedPackets_mem_Icc (W := W) hM hn hL s).2.2)
    i τ

/-- Strict upward drift of Eq. (12) along `asyncURACumulativeTrajectory` (Section III, line 523). -/
theorem asyncURACumulativeTrajectory_strict_drift {W N_p : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ}
    {Thr : ℕ → ℤ → ℝ} {xInit αInit : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {z : ℤ → ℝ}
    (hNp : 0 < N_p) (hσ : 0 < sigmaSq) (hα0 : ∀ τ', 0 ≤ αInit τ' ∧ αInit τ' ≤ αEff τ')
    (hx0 : ∀ τ', 0 < xInit τ') (hy : ∀ i τ', 0 ≤ ySeq i τ') (hz : ∀ τ', 0 ≤ z τ')
    {τ : ℤ} (hα_lt : αInit τ < αEff τ) :
    let cum := asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z
    (∀ i : ℕ, (cum i).alphaDet τ < αEff τ) ∧ StrictMono (fun i ↦ (cum i).alphaDet τ) := by
  intro cum
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr hNp
  have hBnd := asyncURACumulativeTrajectory_bounds (W := W) (Thr := Thr) hNp hσ hα0 hx0 hy hz
  have hlt_all : ∀ i : ℕ, (cum i).alphaDet τ < αEff τ := by
    intro i; induction i with
    | zero => exact hα_lt
    | succ k ih =>
      dsimp only [cum]
      rw [asyncURACumulativeTrajectory_succ_alphaDet]
      have hsub := sub_cumulativeDetectedLoadUpdate (αEff τ) ((cum k).alphaDet τ)
        (iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((cum (k + 1)).x τ))
      have hx_pos : 0 < (cum (k + 1)).x τ := lt_of_lt_of_le hσ (hBnd k τ).2.1
      have hp1 : 0 < 1 - iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((cum (k + 1)).x τ) :=
        sub_pos.mpr (iterPositionSuccessProb_lt_one (Thr := Thr (k + 1) τ) hNp_pos hx_pos)
      linarith [mul_pos hp1 (sub_pos.mpr ih)]
  refine ⟨hlt_all, strictMono_nat_of_lt_succ fun i ↦ ?_⟩
  dsimp only [cum]
  rw [asyncURACumulativeTrajectory_succ_alphaDet]
  have hx_pos : 0 < (cum (i + 1)).x τ := lt_of_lt_of_le hσ (hBnd i τ).2.1
  exact cumulativeDetectedLoadUpdate_gt_prev (hlt_all i)
    (iterPositionSuccessProb_pos (Thr := Thr (i + 1) τ) hNp_pos hx_pos)

/-- Geometric saturation of Eq. (12) under bounded thresholds `Thr i τ ≤ T_max`. -/
theorem asyncURACumulativeTrajectory_tendsto_alphaEff {W N_p : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ}
    {Thr : ℕ → ℤ → ℝ} {xInit αInit : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {z : ℤ → ℝ}
    (hNp : 0 < N_p) (hσ : 0 < sigmaSq) (hα0 : ∀ τ, 0 ≤ αInit τ ∧ αInit τ ≤ αEff τ)
    (hx0 : ∀ τ, 0 < xInit τ) (hy : ∀ i τ, 0 ≤ ySeq i τ) (hz : ∀ τ, 0 ≤ z τ)
    {T_max : ℝ} (hThr : ∀ i τ, Thr i τ ≤ T_max) :
    let cum := asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z
    let pMin :=
      ProbabilityTheory.gaussianQ
        (max (T_max - (N_p : ℝ)) 0 / Real.sqrt ((N_p : ℝ) * sigmaSq))
    0 < pMin ∧ pMin < 1 ∧
      ∀ τ i, 0 ≤ αEff τ - (cum i).alphaDet τ ∧
        αEff τ - (cum i).alphaDet τ ≤ (1 - pMin) ^ i * (αEff τ - αInit τ) ∧
        Tendsto (fun k ↦ (cum k).alphaDet τ) atTop (𝓝 (αEff τ)) := by
  intro cum pMin
  have hpMin_pos : 0 < pMin := gaussianQ_pos _
  have hpMin_lt : pMin < 1 := gaussianQ_lt_one _
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr hNp
  have hden_pos : 0 < Real.sqrt ((N_p : ℝ) * sigmaSq) := Real.sqrt_pos.mpr (mul_pos hNp_pos hσ)
  have hBnd := asyncURACumulativeTrajectory_bounds (W := W) (Thr := Thr) hNp hσ hα0 hx0 hy hz
  have hp_ge : ∀ i τ,
      pMin ≤ iterPositionSuccessProb (Thr (i + 1) τ) (N_p : ℝ) ((cum (i + 1)).x τ) := by
    intro i τ
    have hx_ge : sigmaSq ≤ (cum (i + 1)).x τ := (hBnd i τ).2.1
    have hsqrt_le : Real.sqrt ((N_p : ℝ) * sigmaSq) ≤ Real.sqrt ((N_p : ℝ) * (cum (i + 1)).x τ) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx_ge hNp_pos.le)
    rw [iterPositionSuccessProb_eq_gaussianQ]
    refine antitone_gaussianQ ?_
    by_cases hsign : Thr (i + 1) τ ≤ (N_p : ℝ)
    · have hLHS : (Thr (i + 1) τ - (N_p : ℝ)) / Real.sqrt ((N_p : ℝ) * (cum (i + 1)).x τ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsign) (Real.sqrt_nonneg _)
      exact hLHS.trans (div_nonneg (le_max_right _ _) hden_pos.le)
    · have hnum_le : Thr (i + 1) τ - (N_p : ℝ) ≤ max (T_max - (N_p : ℝ)) 0 :=
        (sub_le_sub_right (hThr (i + 1) τ) _).trans (le_max_left _ _)
      calc (Thr (i + 1) τ - (N_p : ℝ)) / Real.sqrt ((N_p : ℝ) * (cum (i + 1)).x τ)
          ≤ max (T_max - (N_p : ℝ)) 0 / Real.sqrt ((N_p : ℝ) * (cum (i + 1)).x τ) :=
            div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
        _ ≤ max (T_max - (N_p : ℝ)) 0 / Real.sqrt ((N_p : ℝ) * sigmaSq) :=
            div_le_div_of_nonneg_left (le_max_right _ _) hden_pos hsqrt_le
  have hdecay : ∀ τ i, αEff τ - (cum i).alphaDet τ ≤ (1 - pMin) ^ i * (αEff τ - αInit τ) := by
    intro τ i; induction i with
    | zero => simp [cum]
    | succ k ih =>
      have hsub_nn : 0 ≤ αEff τ - (cum k).alphaDet τ := sub_nonneg.mpr (hBnd k τ).2.2.2.1
      have hone_sub :
          1 - iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((cum (k + 1)).x τ) ≤ 1 - pMin := by
        linarith [hp_ge k τ]
      dsimp only [cum]
      rw [asyncURACumulativeTrajectory_succ_alphaDet, sub_cumulativeDetectedLoadUpdate]
      calc (1 - iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((cum (k + 1)).x τ)) *
              (αEff τ - (cum k).alphaDet τ)
          ≤ (1 - pMin) * (αEff τ - (cum k).alphaDet τ) :=
            mul_le_mul_of_nonneg_right hone_sub hsub_nn
        _ ≤ (1 - pMin) * ((1 - pMin) ^ k * (αEff τ - αInit τ)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - pMin) ^ (k + 1) * (αEff τ - αInit τ) := by ring
  refine ⟨hpMin_pos, hpMin_lt, fun τ i ↦ ⟨sub_nonneg.mpr (hBnd i τ).2.2.2.1, hdecay τ i, ?_⟩⟩
  have htend_pow : Tendsto (fun k ↦ (1 - pMin) ^ k * (αEff τ - αInit τ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
      (αEff τ - αInit τ)
  have hgap : Tendsto (fun k ↦ αEff τ - (cum k).alphaDet τ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_pow
      (fun k ↦ sub_nonneg.mpr (hBnd k τ).2.2.2.1) (hdecay τ)
  simpa using tendsto_const_nhds (x := αEff τ) |>.sub hgap

/-- Invariance, positivity, and strict sub-saturation along `asyncURADirectTrajectory`. -/
theorem asyncURADirectTrajectory_bounds {W N_p : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ}
    {Thr : ℕ → ℤ → ℝ} {xInit αInit : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {z : ℤ → ℝ}
    (hNp : 0 < N_p) (hσ : 0 < sigmaSq) (hα0 : ∀ τ, 0 ≤ αInit τ ∧ αInit τ ≤ αEff τ)
    (hx0 : ∀ τ, 0 < xInit τ) (hy : ∀ i τ, 0 ≤ ySeq i τ) (hz : ∀ τ, 0 ≤ z τ) :
    let dir := asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit αInit ySeq z
    ∀ i τ, 0 < (dir i).x τ ∧ sigmaSq ≤ (dir (i + 1)).x τ ∧
      0 ≤ (dir i).alphaDet τ ∧ (dir i).alphaDet τ ≤ αEff τ ∧
      (0 < αEff τ → (dir (i + 1)).alphaDet τ < αEff τ) := by
  intro dir
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr hNp
  have hInv : ∀ i τ, 0 < (dir i).x τ ∧ 0 ≤ (dir i).alphaDet τ ∧ (dir i).alphaDet τ ≤ αEff τ := by
    intro i; induction i with
    | zero => exact fun τ ↦ ⟨hx0 τ, (hα0 τ).1, (hα0 τ).2⟩
    | succ k ih =>
      intro τ
      have hx_step : sigmaSq ≤ (dir (k + 1)).x τ :=
        sigmaSq_le_asyncURAGeneralStep (fun τ' ↦ (ih τ').2.1) (fun τ' ↦ (ih τ').2.2)
          (fun τ' ↦ (hx0 τ').le) (fun i' _ ↦ hy i' τ) (hz τ)
      have hx_pos : 0 < (dir (k + 1)).x τ := lt_of_lt_of_le hσ hx_step
      have hα_nn : 0 ≤ αEff τ := (ih τ).2.1.trans (ih τ).2.2
      have hp0 := (iterPositionSuccessProb_pos (Thr := Thr (k + 1) τ) hNp_pos hx_pos).le
      have hp1 := (iterPositionSuccessProb_lt_one (Thr := Thr (k + 1) τ) hNp_pos hx_pos).le
      dsimp only [dir]
      rw [asyncURADirectTrajectory_succ_alphaDet, directDetectedLoadUpdate_def]
      exact ⟨hx_pos, mul_nonneg hα_nn hp0, mul_le_of_le_one_right hα_nn hp1⟩
  intro i τ
  obtain ⟨hx_i, hα_nn, hα_le⟩ := hInv i τ
  have hx_next : sigmaSq ≤ (dir (i + 1)).x τ :=
    sigmaSq_le_asyncURAGeneralStep (fun τ' ↦ (hInv i τ').2.1) (fun τ' ↦ (hInv i τ').2.2)
      (fun τ' ↦ (hx0 τ').le) (fun i' _ ↦ hy i' τ) (hz τ)
  have hx_next_pos : 0 < (dir (i + 1)).x τ := lt_of_lt_of_le hσ hx_next
  refine ⟨hx_i, hx_next, hα_nn, hα_le, fun hpos ↦ ?_⟩
  dsimp only [dir]
  rw [asyncURADirectTrajectory_succ_alphaDet, directDetectedLoadUpdate_def]
  exact mul_lt_of_lt_one_right hpos
    (iterPositionSuccessProb_lt_one (Thr := Thr (i + 1) τ) hNp_pos hx_next_pos)

/-- Starting from `αInit = 0`, direct (Eq. (15)) and cumulative (Eq. (12)) trajectories agree at
iteration `1`. -/
theorem asyncURADirectTrajectory_step_one_eq_cumulative (W N_p : ℕ) (αEff : ℤ → ℝ) (sigmaSq : ℝ)
    (Thr : ℕ → ℤ → ℝ) (xInit : ℤ → ℝ) (ySeq : ℕ → ℤ → ℝ) (z : ℤ → ℝ) :
    asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit (fun _ ↦ 0) ySeq z 1 =
      asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit (fun _ ↦ 0) ySeq z 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl]
  ext τ
  · simp [asyncURADirectTrajectory_succ_x, asyncURACumulativeTrajectory_succ_x]
  · simp [asyncURADirectTrajectory_succ_alphaDet, asyncURACumulativeTrajectory_succ_alphaDet,
      asyncURADirectTrajectory_succ_x, asyncURACumulativeTrajectory_succ_x,
      cumulativeDetectedLoadUpdate_def, directDetectedLoadUpdate_def]

/-- Coupled trajectory dominance: starting from `αInit = 0` with `0 < xInit τ' ≤ 1` and
`Thr i τ ≤ N_p`, the cumulative trajectory (Eq. (12)) maintains higher detected load (strictly
for `i ≥ 2` when `0 < αEff τ`) and lower interference power than the direct trajectory
(Eq. (15)) at every iteration `i`. -/
theorem asyncURADirectTrajectory_le_asyncURACumulativeTrajectory
    {W N_p : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ} {Thr : ℕ → ℤ → ℝ}
    {xInit : ℤ → ℝ} {ySeq : ℕ → ℤ → ℝ} {z : ℤ → ℝ}
    (hNp : 0 < N_p) (hσ : 0 < sigmaSq) (hαEff : ∀ τ, 0 ≤ αEff τ)
    (hx0_pos : ∀ τ, 0 < xInit τ) (hx0_le : ∀ τ, xInit τ ≤ 1)
    (hy : ∀ i τ, 0 ≤ ySeq i τ) (hz : ∀ τ, 0 ≤ z τ) (hThr : ∀ i τ, Thr i τ ≤ (N_p : ℝ)) :
    let cum := asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr xInit (fun _ ↦ 0) ySeq z
    let dir := asyncURADirectTrajectory W N_p αEff sigmaSq Thr xInit (fun _ ↦ 0) ySeq z
    ∀ i τ, (cum i).x τ ≤ (dir i).x τ ∧ (dir i).alphaDet τ ≤ (cum i).alphaDet τ ∧
      (2 ≤ i → 0 < αEff τ → (dir i).alphaDet τ < (cum i).alphaDet τ) := by
  intro cum dir
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr hNp
  have hCum_bnd := asyncURACumulativeTrajectory_bounds (W := W) (Thr := Thr)
    hNp hσ (αInit := fun _ ↦ 0) (fun s ↦ ⟨le_rfl, hαEff s⟩) hx0_pos hy hz
  have hDir_bnd := asyncURADirectTrajectory_bounds (W := W) (Thr := Thr)
    hNp hσ (αInit := fun _ ↦ 0) (fun s ↦ ⟨le_rfl, hαEff s⟩) hx0_pos hy hz
  have hMain : ∀ i τ, (cum i).x τ ≤ (dir i).x τ ∧ (dir i).alphaDet τ ≤ (cum i).alphaDet τ := by
    intro i; induction i with
    | zero => exact fun _ ↦ ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      intro τ
      have hx_le : (cum (k + 1)).x τ ≤ (dir (k + 1)).x τ := by
        dsimp only [cum, dir]
        rw [asyncURACumulativeTrajectory_succ_x, asyncURADirectTrajectory_succ_x]
        calc asyncURAGeneralStep W αEff sigmaSq xInit (cum k).x (cum k).alphaDet ySeq (k + 1) z τ
            ≤ asyncURAGeneralStep W αEff sigmaSq xInit (dir k).x (cum k).alphaDet ySeq
                (k + 1) z τ :=
              asyncURAGeneralStep_mono_xPrev (fun s ↦ (hCum_bnd k s).2.2.1)
                (fun s ↦ (hCum_bnd k s).1) (fun s ↦ (ih s).1)
          _ ≤ asyncURAGeneralStep W αEff sigmaSq xInit (dir k).x (dir k).alphaDet ySeq
                (k + 1) z τ :=
              asyncURAGeneralStep_anti_alphaPrev_of_xInit_le_one hx0_pos hx0_le
                (fun s ↦ (hDir_bnd k s).1.le) (fun s ↦ (ih s).2)
      have hp_le := iterPositionSuccessProb_anti_of_ge hNp_pos (hThr (k + 1) τ)
        (hCum_bnd (k + 1) τ).1 hx_le
      have hx_cum_pos : 0 < (cum (k + 1)).x τ := (hCum_bnd (k + 1) τ).1
      have hα_le : (dir (k + 1)).alphaDet τ ≤ (cum (k + 1)).alphaDet τ := by
        dsimp only [cum, dir]
        rw [asyncURADirectTrajectory_succ_alphaDet, asyncURACumulativeTrajectory_succ_alphaDet]
        calc directDetectedLoadUpdate (αEff τ)
                (iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((dir (k + 1)).x τ))
            ≤ directDetectedLoadUpdate (αEff τ)
                (iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((cum (k + 1)).x τ)) :=
              mul_le_mul_of_nonneg_left hp_le (hαEff τ)
          _ ≤ cumulativeDetectedLoadUpdate (αEff τ) ((cum k).alphaDet τ)
                (iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((cum (k + 1)).x τ)) :=
              directDetectedLoadUpdate_le_cumulativeDetectedLoadUpdate
                (hCum_bnd k τ).2.2.1
                (iterPositionSuccessProb_lt_one (Thr := Thr (k + 1) τ) hNp_pos hx_cum_pos).le
      exact ⟨hx_le, hα_le⟩
  intro i τ
  obtain ⟨hx_i, hα_i⟩ := hMain i τ
  refine ⟨hx_i, hα_i, fun hi hα_pos ↦ ?_⟩
  rcases i with _ | k
  · omega
  · have hk1 : 1 ≤ k := by omega
    have hCum_drift := (asyncURACumulativeTrajectory_strict_drift (W := W) (Thr := Thr)
      hNp hσ (αInit := fun _ ↦ 0) (fun s ↦ ⟨le_rfl, hαEff s⟩) hx0_pos hy hz hα_pos).2
    have hCum_k_pos : 0 < (cum k).alphaDet τ := by
      have h0 : (cum 0).alphaDet τ = 0 := by simp [cum]
      linarith [hCum_drift hk1]
    have hx_cum_pos : 0 < (cum (k + 1)).x τ := (hCum_bnd (k + 1) τ).1
    have hp_le := iterPositionSuccessProb_anti_of_ge hNp_pos (hThr (k + 1) τ)
      hx_cum_pos (hMain (k + 1) τ).1
    dsimp only [cum, dir]
    rw [asyncURADirectTrajectory_succ_alphaDet, asyncURACumulativeTrajectory_succ_alphaDet]
    calc directDetectedLoadUpdate (αEff τ)
            (iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((dir (k + 1)).x τ))
        ≤ directDetectedLoadUpdate (αEff τ)
            (iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((cum (k + 1)).x τ)) :=
          mul_le_mul_of_nonneg_left hp_le (hαEff τ)
      _ < cumulativeDetectedLoadUpdate (αEff τ) ((cum k).alphaDet τ)
            (iterPositionSuccessProb (Thr (k + 1) τ) (N_p : ℝ) ((cum (k + 1)).x τ)) :=
          directDetectedLoadUpdate_lt_cumulativeDetectedLoadUpdate
            hCum_k_pos (iterPositionSuccessProb_lt_one (Thr := Thr (k + 1) τ) hNp_pos hx_cum_pos)

/-- Specialization of `asyncURADirectTrajectory_le_asyncURACumulativeTrajectory` to unit
undetected-packet power `xInit = fun _ ↦ 1`. -/
theorem asyncURADirectTrajectory_le_asyncURACumulativeTrajectory_unit_init
    {W N_p : ℕ} {αEff : ℤ → ℝ} {sigmaSq : ℝ} {Thr : ℕ → ℤ → ℝ}
    {ySeq : ℕ → ℤ → ℝ} {z : ℤ → ℝ}
    (hNp : 0 < N_p) (hσ : 0 < sigmaSq) (hαEff : ∀ τ, 0 ≤ αEff τ)
    (hy : ∀ i τ, 0 ≤ ySeq i τ) (hz : ∀ τ, 0 ≤ z τ) (hThr : ∀ i τ, Thr i τ ≤ (N_p : ℝ)) :
    let cum :=
      asyncURACumulativeTrajectory W N_p αEff sigmaSq Thr (fun _ ↦ 1) (fun _ ↦ 0) ySeq z
    let dir :=
      asyncURADirectTrajectory W N_p αEff sigmaSq Thr (fun _ ↦ 1) (fun _ ↦ 0) ySeq z
    ∀ i τ, (cum i).x τ ≤ (dir i).x τ ∧ (dir i).alphaDet τ ≤ (cum i).alphaDet τ ∧
      (2 ≤ i → 0 < αEff τ → (dir i).alphaDet τ < (cum i).alphaDet τ) :=
  asyncURADirectTrajectory_le_asyncURACumulativeTrajectory hNp hσ hαEff
    (fun _ ↦ one_pos) (fun _ ↦ le_rfl) hy hz hThr

/-- Counterexample showing `xInit ≤ 1` is also necessary for interference-power dominance in
`asyncURADirectTrajectory_le_asyncURACumulativeTrajectory`: under Eq. (11) with `xInit = fun _ ↦ 2`,
for sufficiently large `sigmaSq > 0` we have `(dir 3).x 0 < (cum 3).x 0`. -/
theorem asyncURADirectTrajectory_not_le_asyncURACumulativeTrajectory_of_one_lt_xInit :
    ∃ sigmaSq : ℝ, 0 < sigmaSq ∧
      let cum := asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0)
        (fun _ ↦ 2) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
      let dir := asyncURADirectTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0)
        (fun _ ↦ 2) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
      (dir 3).x 0 < (cum 3).x 0 := by
  have hlim : Tendsto (fun x : ℝ ↦ bpskAWGNMMSE (1 / x)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0))
    have hcomp : Tendsto (fun x : ℝ ↦ bpskAWGNMMSE (1 / x)) atTop (𝓝 (bpskAWGNMMSE 0)) :=
      continuous_bpskAWGNMMSE.continuousAt.tendsto.comp hinv
    rwa [bpskAWGNMMSE_zero] at hcomp
  obtain ⟨M, hM⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let sigmaSq : ℝ := max 1 M
  have hσ : 0 < sigmaSq := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨sigmaSq, hσ, ?_⟩
  intro cum dir
  have h1 :
      asyncURADirectTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 =
        asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 :=
    asyncURADirectTrajectory_step_one_eq_cumulative 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0)
      (fun _ ↦ 2) (fun _ _ ↦ 0) (fun _ ↦ 0)
  have hCum_bnd := asyncURACumulativeTrajectory_bounds (W := 0) (N_p := 1)
    (αEff := fun _ ↦ 1) (sigmaSq := sigmaSq) (Thr := fun _ _ ↦ 0)
    (xInit := fun _ ↦ 2) (αInit := fun _ ↦ 0) (ySeq := fun _ _ ↦ 0) (z := fun _ ↦ 0)
    one_pos hσ (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (fun _ ↦ by norm_num)
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hx1_pos : 0 < (cum 1).x 0 := (hCum_bnd 1 0).1
  have hx2_ge : sigmaSq ≤ (cum 2).x 0 := (hCum_bnd 1 0).2.1
  have hx2_pos : 0 < (cum 2).x 0 := lt_of_lt_of_le hσ hx2_ge
  have hx2_fun :
      (asyncURADirectTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 2).x =
        (asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 2).x := by
    ext τ
    change (asyncURADirectTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
        (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (1 + 1)).x τ =
      (asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
        (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (1 + 1)).x τ
    rw [asyncURADirectTrajectory_succ_x, asyncURACumulativeTrajectory_succ_x, h1]
  have hx2_eq :
      (asyncURADirectTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 2).x 0 =
        (asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 2).x 0 :=
    congrFun hx2_fun 0
  have ha1_pos :
      0 < (asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
        (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 1).alphaDet 0 := by
    change 0 < (asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (0 + 1)).alphaDet 0
    rw [asyncURACumulativeTrajectory_succ_alphaDet, cumulativeDetectedLoadUpdate_def,
      asyncURACumulativeTrajectory_zero]
    simpa only [sub_zero, one_mul, zero_add, Nat.cast_one] using
      iterPositionSuccessProb_pos (Thr := 0) (N_p := 1) one_pos hx1_pos
  have hp2_lt : iterPositionSuccessProb 0 (1 : ℝ) ((cum 2).x 0) < 1 :=
    iterPositionSuccessProb_lt_one (Thr := 0) one_pos hx2_pos
  have hα2_lt :
      (asyncURADirectTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 2).alphaDet 0 <
        (asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 2).alphaDet 0 := by
    change (asyncURADirectTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
        (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (1 + 1)).alphaDet 0 <
      (asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
        (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (1 + 1)).alphaDet 0
    rw [asyncURADirectTrajectory_succ_alphaDet, asyncURACumulativeTrajectory_succ_alphaDet,
      hx2_eq]
    simpa only [Nat.cast_one] using
      directDetectedLoadUpdate_lt_cumulativeDetectedLoadUpdate ha1_pos hp2_lt
  have hgt : (1 / 2 : ℝ) < bpskAWGNMMSE (1 / (cum 2).x 0) :=
    hM ((cum 2).x 0) ((le_max_right 1 M).trans hx2_ge)
  have hstep (αP : ℤ → ℝ) :
      asyncURAGeneralStep 0 (fun _ ↦ 1) sigmaSq (fun _ ↦ 2) (cum 2).x αP
          (fun _ _ ↦ 0) (2 + 1) (fun _ ↦ 0) 0 =
        sigmaSq + αP 0 * bpskAWGNMMSE (1 / (cum 2).x 0) + (1 - αP 0) * (1 / 2) := by
    rw [asyncURAGeneralStep_def]
    simp only [Nat.cast_zero, neg_zero, mul_zero, zero_add, Finset.Icc_self,
      Finset.sum_singleton, add_zero, div_one, one_mul, Nat.cast_one, Finset.sum_const_zero]
    ring
  change (asyncURADirectTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (2 + 1)).x 0 <
    (asyncURACumulativeTrajectory 0 1 (fun _ ↦ 1) sigmaSq (fun _ _ ↦ 0) (fun _ ↦ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (2 + 1)).x 0
  rw [asyncURADirectTrajectory_succ_x, asyncURACumulativeTrajectory_succ_x, hx2_fun,
    hstep, hstep]
  nlinarith [hα2_lt, hgt]

end Papers.arxiv_2609_00236
