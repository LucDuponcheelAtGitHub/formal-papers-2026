module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Biased SGE Parameter Schedule and Algebraic Absorption Bounds

Parameter schedule and deterministic algebraic inequalities for Theorem 1 and
Appendix A.1 of Gupta & Li, `arXiv:2610.21139v1`
(`main_arXiv.tex`), verified under standard Lean axioms.

## Main declarations

- Parameter definitions and `_def` API: `sgeAlpha`, `sgeTau`, `sgeEta`, `sgeTheta`, `sgeEtaMin`,
  `sgeEtaSum`, `sgeQ`, `sgeA`, `sgeP`.
- Proposition 4 schedule verification: `sge_eta_rel`, `sge_lip_rel`, `sge_lip_init`, `sge_lip_end`.
- Variance absorption, telescoping, and self-bounding bias: `sge_state_var_absorption_core`,
  `sge_state_var_absorption`, `sge_init_var_coeff_le`, `sge_init_two_div_eta_le`,
  `sge_init_state_var_le`, `sgeQ_le`, `sge_residual_var_sum_le`, `sgeP_le_theta_mul`,
  `mu_mul_sq_div_le_sgeP`, `sgeTheta_mul_one_add_two_sgeAlpha`, `sgeTheta_mul_one_add_sgeTau`,
  `sge_telescoping_gap_sum`, `sge_self_bounding_bias`.
-/

public section

namespace Papers.arxiv_2610_21139

section SgeParameters

/-- Extrapolation weight `α_t = (t - 1) / t` in Theorem 1. -/
noncomputable def sgeAlpha (t : ℕ) : ℝ := ((t : ℝ) - 1) / (t : ℝ)

/-- Definitional unfolding of `sgeAlpha`. -/
theorem sgeAlpha_def (t : ℕ) : sgeAlpha t = ((t : ℝ) - 1) / (t : ℝ) := by rfl

/-- Averaging weight `τ_t = (t - 1) / 3` in Theorem 1. -/
noncomputable def sgeTau (t : ℕ) : ℝ := ((t : ℝ) - 1) / 3

/-- Definitional unfolding of `sgeTau`. -/
theorem sgeTau_def (t : ℕ) : sgeTau t = ((t : ℝ) - 1) / 3 := by rfl

/-- Proximal stepsize `η_t` in Theorem 1: `η₀ / t` for `t ≤ 2` and
`η₀ / t + μ (t - 3) / 2` for `t ≥ 3`. -/
noncomputable def sgeEta (μ η₀ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ 2 then η₀ / (t : ℝ) else η₀ / (t : ℝ) + μ * ((t : ℝ) - 3) / 2

/-- Definitional unfolding of `sgeEta`. -/
theorem sgeEta_def (μ η₀ : ℝ) (t : ℕ) :
    sgeEta μ η₀ t = if t ≤ 2 then η₀ / (t : ℝ) else η₀ / (t : ℝ) + μ * ((t : ℝ) - 3) / 2 := by
  rfl

/-- Telescoping weight `θ_t = t` used in Appendix A.1. -/
def sgeTheta (t : ℕ) : ℝ := (t : ℝ)

/-- Definitional unfolding of `sgeTheta`. -/
theorem sgeTheta_def (t : ℕ) : sgeTheta t = (t : ℝ) := by rfl

/-- Minimum initial stepsize parameter `max {24 L, 54 cL / m + 162 cL² / (μ m²)}`
(Theorem 1). -/
noncomputable def sgeEtaMin (μ L cL : ℝ) (m : ℕ) : ℝ :=
  max (24 * L) (54 * cL / (m : ℝ) + 162 * cL ^ 2 / (μ * (m : ℝ) ^ 2))

/-- Definitional unfolding of `sgeEtaMin`. -/
theorem sgeEtaMin_def (μ L cL : ℝ) (m : ℕ) :
    sgeEtaMin μ L cL m = max (24 * L) (54 * cL / (m : ℝ) + 162 * cL ^ 2 / (μ * (m : ℝ) ^ 2)) := by
  rfl

/-- Additive stepsize upper bound `24 L + 54 cL / m + 162 cL² / (μ m²)` bounding `sgeEtaMin`
(Appendix A.1, line 2491). -/
noncomputable def sgeEtaSum (μ L cL : ℝ) (m : ℕ) : ℝ :=
  24 * L + 54 * cL / (m : ℝ) + 162 * cL ^ 2 / (μ * (m : ℝ) ^ 2)

/-- Definitional unfolding of `sgeEtaSum`. -/
theorem sgeEtaSum_def (μ L cL : ℝ) (m : ℕ) :
    sgeEtaSum μ L cL m = 24 * L + 54 * cL / (m : ℝ) + 162 * cL ^ 2 / (μ * (m : ℝ) ^ 2) := by
  rfl

/-- Variance weight `q_r = 2 θ_{r+1} (1 + α_{r+1}²) / η_{r+1} + 2 θ_{r+2} α_{r+2}² / η_{r+2}`
(`Eq. (A.6)`). -/
noncomputable def sgeQ (μ η₀ : ℝ) (r : ℕ) : ℝ :=
  2 * sgeTheta (r + 1) * (1 + sgeAlpha (r + 1) ^ 2) / sgeEta μ η₀ (r + 1) +
    2 * sgeTheta (r + 2) * sgeAlpha (r + 2) ^ 2 / sgeEta μ η₀ (r + 2)

/-- Definitional unfolding of `sgeQ`. -/
theorem sgeQ_def (μ η₀ : ℝ) (r : ℕ) :
    sgeQ μ η₀ r =
      2 * sgeTheta (r + 1) * (1 + sgeAlpha (r + 1) ^ 2) / sgeEta μ η₀ (r + 1) +
        2 * sgeTheta (r + 2) * sgeAlpha (r + 2) ^ 2 / sgeEta μ η₀ (r + 2) := by
  rfl

/-- Objective-gap weight `A_k = k (k + 2) / 3` (`Eq. (A.15)`). -/
noncomputable def sgeA (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) + 2) / 3

/-- Definitional unfolding of `sgeA`. -/
theorem sgeA_def (k : ℕ) : sgeA k = (k : ℝ) * ((k : ℝ) + 2) / 3 := by rfl

/-- Terminal quadratic potential `P_k = η₀ / 2 + μ k (k - 1) / 4` (`Eq. (A.15)`). -/
noncomputable def sgeP (μ η₀ : ℝ) (k : ℕ) : ℝ := η₀ / 2 + μ * (k : ℝ) * ((k : ℝ) - 1) / 4

/-- Definitional unfolding of `sgeP`. -/
theorem sgeP_def (μ η₀ : ℝ) (k : ℕ) :
    sgeP μ η₀ k = η₀ / 2 + μ * (k : ℝ) * ((k : ℝ) - 1) / 4 := by rfl

/-- `sgeAlpha 1 = 0`. -/
@[simp] theorem sgeAlpha_one : sgeAlpha 1 = 0 := by simp [sgeAlpha]

/-- `sgeAlpha 2 = 1 / 2`. -/
@[simp] theorem sgeAlpha_two : sgeAlpha 2 = 1 / 2 := by norm_num [sgeAlpha]

/-- `sgeTau 1 = 0`. -/
@[simp] theorem sgeTau_one : sgeTau 1 = 0 := by simp [sgeTau]

/-- `sgeTheta 1 = 1`. -/
@[simp] theorem sgeTheta_one : sgeTheta 1 = 1 := by simp [sgeTheta]

/-- `sgeTheta 2 = 2`. -/
@[simp] theorem sgeTheta_two : sgeTheta 2 = 2 := by simp [sgeTheta]

/-- `sgeEta μ η₀ 1 = η₀`. -/
@[simp] theorem sgeEta_one (μ η₀ : ℝ) : sgeEta μ η₀ 1 = η₀ := by simp [sgeEta]

/-- `sgeEta μ η₀ 2 = η₀ / 2`. -/
@[simp] theorem sgeEta_two (μ η₀ : ℝ) : sgeEta μ η₀ 2 = η₀ / 2 := by simp [sgeEta]

/-- Explicit formula for `sgeEta μ η₀ t` when `3 ≤ t`. -/
theorem sgeEta_of_three_le (μ η₀ : ℝ) {t : ℕ} (ht : 3 ≤ t) :
    sgeEta μ η₀ t = η₀ / (t : ℝ) + μ * ((t : ℝ) - 3) / 2 := by
  simp [sgeEta, show ¬t ≤ 2 by omega]

/-- `sgeA 1 = 1`. -/
@[simp] theorem sgeA_one : sgeA 1 = 1 := by norm_num [sgeA]

/-- `sgeP μ η₀ 1 = η₀ / 2`. -/
@[simp] theorem sgeP_one (μ η₀ : ℝ) : sgeP μ η₀ 1 = η₀ / 2 := by norm_num [sgeP]

/-- Nonnegativity of `sgeTheta t`. -/
theorem sgeTheta_nonneg (t : ℕ) : 0 ≤ sgeTheta t := by rw [sgeTheta]; exact Nat.cast_nonneg t

/-- Positivity of `sgeA k` for `1 ≤ k`. -/
theorem sgeA_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sgeA k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [sgeA]; positivity

/-- Positivity of `sgeP μ η₀ k` for `0 ≤ μ`, `0 < η₀`, and `1 ≤ k`. -/
theorem sgeP_pos {μ η₀ : ℝ} (hμ : 0 ≤ μ) (hη₀ : 0 < η₀) {k : ℕ} (hk : 1 ≤ k) :
    0 < sgeP μ η₀ k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsub : 0 ≤ (k : ℝ) - 1 := by linarith
  rw [sgeP]; positivity

/-- Lower bound `24 * L ≤ sgeEtaMin μ L cL m`. -/
theorem mul_twentyFour_le_sgeEtaMin (μ L cL : ℝ) (m : ℕ) : 24 * L ≤ sgeEtaMin μ L cL m := by
  rw [sgeEtaMin]; exact le_max_left _ _

/-- Positivity of `sgeEtaMin μ L cL m` when `0 < L`. -/
theorem sgeEtaMin_pos {μ L cL : ℝ} (hL : 0 < L) (m : ℕ) : 0 < sgeEtaMin μ L cL m :=
  lt_of_lt_of_le (by linarith) (mul_twentyFour_le_sgeEtaMin μ L cL m)

/-- `sgeEtaMin μ L cL m ≤ sgeEtaSum μ L cL m` for nonnegative parameters `0 < μ`, `0 ≤ L`,
`0 ≤ cL`. -/
theorem sgeEtaMin_le_sgeEtaSum {μ L cL : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hcL : 0 ≤ cL) (m : ℕ) :
    sgeEtaMin μ L cL m ≤ sgeEtaSum μ L cL m := by
  rw [sgeEtaMin, sgeEtaSum]
  refine max_le ?_ ?_
  · have : 0 ≤ 54 * cL / (m : ℝ) + 162 * cL ^ 2 / (μ * (m : ℝ) ^ 2) := by positivity
    linarith
  · linarith

/-- Scaling invariance: `sgeEtaMin μ L (cL / m) 1 = sgeEtaMin μ L cL m`. -/
theorem sgeEtaMin_div_one (μ L cL : ℝ) (m : ℕ) :
    sgeEtaMin μ L (cL / (m : ℝ)) 1 = sgeEtaMin μ L cL m := by
  simp only [sgeEtaMin, Nat.cast_one, div_one, one_pow, mul_one]; congr 1; ring

/-- Scaling invariance: `sgeEtaSum μ L (cL / m) 1 = sgeEtaSum μ L cL m`. -/
theorem sgeEtaSum_div_one (μ L cL : ℝ) (m : ℕ) :
    sgeEtaSum μ L (cL / (m : ℝ)) 1 = sgeEtaSum μ L cL m := by
  simp only [sgeEtaSum, Nat.cast_one, div_one, one_pow, mul_one]; ring

/-- Nonnegativity of `sgeTau t` for `1 ≤ t`. -/
theorem sgeTau_nonneg {t : ℕ} (ht : 1 ≤ t) : 0 ≤ sgeTau t := by
  have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [sgeTau]; linarith

/-- Positivity of `sgeTau t` for `2 ≤ t`. -/
theorem sgeTau_pos {t : ℕ} (ht : 2 ≤ t) : 0 < sgeTau t := by
  have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [sgeTau]; linarith

/-- Nonnegativity of `sgeAlpha t` for `1 ≤ t`. -/
theorem sgeAlpha_nonneg {t : ℕ} (ht : 1 ≤ t) : 0 ≤ sgeAlpha t := by
  have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [sgeAlpha]; exact div_nonneg (by linarith) (by linarith)

/-- Positivity of `sgeAlpha t` for `2 ≤ t`. -/
theorem sgeAlpha_pos {t : ℕ} (ht : 2 ≤ t) : 0 < sgeAlpha t := by
  have h2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [sgeAlpha]; exact div_pos (by linarith) (by linarith)

/-- Lower bound `η₀ / t ≤ sgeEta μ η₀ t` for `0 ≤ μ` and all `t : ℕ`. -/
theorem div_le_sgeEta {μ η₀ : ℝ} (hμ : 0 ≤ μ) (t : ℕ) :
    η₀ / (t : ℝ) ≤ sgeEta μ η₀ t := by
  by_cases h2 : t ≤ 2
  · simp [sgeEta, h2]
  · rw [sgeEta_of_three_le μ η₀ (by omega)]
    have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 3 ≤ t by omega)
    nlinarith

/-- Positivity of `sgeEta μ η₀ t` for `0 ≤ μ`, `0 < η₀`, and `1 ≤ t`. -/
theorem sgeEta_pos {μ η₀ : ℝ} (hμ : 0 ≤ μ) (hη₀ : 0 < η₀) {t : ℕ} (ht : 1 ≤ t) :
    0 < sgeEta μ η₀ t :=
  lt_of_lt_of_le (div_pos hη₀ (by positivity)) (div_le_sgeEta hμ t)

/-- Nonnegativity of `sgeQ μ η₀ r` for `0 ≤ μ`, `0 < η₀`. -/
theorem sgeQ_nonneg {μ η₀ : ℝ} (hμ : 0 ≤ μ) (hη₀ : 0 < η₀) (r : ℕ) : 0 ≤ sgeQ μ η₀ r := by
  have h1 : 0 < sgeEta μ η₀ (r + 1) := sgeEta_pos hμ hη₀ (Nat.succ_pos r)
  have h2 : 0 < sgeEta μ η₀ (r + 2) := sgeEta_pos hμ hη₀ (by omega)
  have ht1 : 0 ≤ sgeTheta (r + 1) := sgeTheta_nonneg (r + 1)
  have ht2 : 0 ≤ sgeTheta (r + 2) := sgeTheta_nonneg (r + 2)
  rw [sgeQ]; positivity

/-- Weight relation `θ_{t-1} = α_t * θ_t` and stepsize recursion
`η_t ≤ α_t * (η_{t-1} + μ * α_{t-1})` for all `2 ≤ t` when `0 ≤ μ`. -/
theorem sge_eta_rel {μ η₀ : ℝ} (hμ : 0 ≤ μ) {t : ℕ} (ht : 2 ≤ t) :
    sgeTheta (t - 1) = sgeAlpha t * sgeTheta t ∧
      sgeEta μ η₀ t ≤ sgeAlpha t * (sgeEta μ η₀ (t - 1) + μ * sgeAlpha (t - 1)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨by rw [sgeTheta, sgeAlpha, sgeTheta, ht1, div_mul_cancel₀ _ ht_pos.ne'], ?_⟩
  by_cases h2 : t = 2
  · subst h2; norm_num [sgeEta, sgeAlpha]; linarith
  · by_cases h3 : t = 3
    · subst h3; norm_num [sgeEta, sgeAlpha]; linarith
    · have h4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 4 ≤ t by omega)
      have htm1 : (t : ℝ) - 1 ≠ 0 := by linarith
      rw [sgeEta_of_three_le μ η₀ (by omega), sgeEta_of_three_le μ η₀ (by omega),
        sgeAlpha, sgeAlpha, ht1]
      exact le_of_eq (by field_simp [ht_pos.ne', htm1]; ring)

/-- Smoothness relation `4 L ≤ η_t * τ_{t-1} / α_t` for `3 ≤ t` under `0 ≤ μ`, `0 ≤ L`,
`24 L ≤ η₀`. -/
theorem sge_lip_rel {μ L η₀ : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hηL : 24 * L ≤ η₀)
    {t : ℕ} (ht : 3 ≤ t) :
    4 * L ≤ sgeEta μ η₀ t * sgeTau (t - 1) / sgeAlpha t := by
  have ht_r : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hη_ge : 24 * L / (t : ℝ) ≤ sgeEta μ η₀ t :=
    (div_le_div_of_nonneg_right hηL (by positivity)).trans (div_le_sgeEta hμ t)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hη_ge (sgeTau_nonneg (by omega))) (sgeAlpha_pos (by omega)).le)
  rw [sgeTau, sgeAlpha, ht1, le_div_iff₀ (div_pos (by linarith) (by linarith)),
    show 24 * L / (t : ℝ) * (((t : ℝ) - 1 - 1) / 3) = 8 * L * ((t : ℝ) - 2) / (t : ℝ) by ring,
    mul_div_assoc', div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < (t : ℝ))]
  nlinarith

/-- Initial smoothness relation `16 L² ≤ η_1 * η_2 / α_2` under `0 ≤ L`, `24 L ≤ η₀`. -/
theorem sge_lip_init {μ L η₀ : ℝ} (hL : 0 ≤ L) (hηL : 24 * L ≤ η₀) :
    16 * L ^ 2 ≤ sgeEta μ η₀ 1 * sgeEta μ η₀ 2 / sgeAlpha 2 := by
  rw [sgeEta_one, sgeEta_two, sgeAlpha_two, show η₀ * (η₀ / 2) / (1 / 2) = η₀ ^ 2 by ring]
  nlinarith

/-- Terminal smoothness relation `2 L ≤ η_k * τ_k` for `2 ≤ k` under `0 ≤ μ`, `0 ≤ L`,
`24 L ≤ η₀`. -/
theorem sge_lip_end {μ L η₀ : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hηL : 24 * L ≤ η₀)
    {k : ℕ} (hk : 2 ≤ k) :
    2 * L ≤ sgeEta μ η₀ k * sgeTau k := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hη_ge : 24 * L / (k : ℝ) ≤ sgeEta μ η₀ k :=
    (div_le_div_of_nonneg_right hηL (by positivity)).trans (div_le_sgeEta hμ k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hη_ge (sgeTau_nonneg (by omega)))
  rw [sgeTau, show 24 * L / (k : ℝ) * (((k : ℝ) - 1) / 3) = 8 * L * ((k : ℝ) - 1) / (k : ℝ) by
    ring, le_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ))]
  nlinarith

private lemma sgeQ_eq_div (μ η₀ : ℝ) (r : ℕ) :
    sgeQ μ η₀ r =
      (4 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) / (((r : ℝ) + 1) * sgeEta μ η₀ (r + 1)) +
        (2 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) / (((r : ℝ) + 2) * sgeEta μ η₀ (r + 2)) := by
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
  rw [sgeQ, sgeTheta, sgeTheta, sgeAlpha, sgeAlpha, Nat.cast_add, Nat.cast_one, Nat.cast_add,
    Nat.cast_ofNat, ← div_div, ← div_div]
  congr 1
  · congr 1; field_simp [hr1]; ring
  · congr 1; field_simp [hr2]; ring

private lemma mul_sgeEta_of_three_le (μ η₀ : ℝ) {s : ℕ} (hs : 3 ≤ s) :
    (s : ℝ) * sgeEta μ η₀ s = η₀ + μ * (s : ℝ) * ((s : ℝ) - 3) / 2 := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  rw [sgeEta_of_three_le μ η₀ hs]; field_simp [hs0]

private lemma sgeQ_one_eq (μ η₀ : ℝ) : sgeQ μ η₀ 1 = 18 / η₀ := by
  rw [sgeQ_eq_div μ η₀ 1, Nat.cast_one]
  have hd1 : ((1 : ℝ) + 1) * sgeEta μ η₀ 2 = η₀ := by rw [sgeEta_two]; ring
  have hd2 : ((1 : ℝ) + 2) * sgeEta μ η₀ 3 = η₀ := by
    have h := mul_sgeEta_of_three_le μ η₀ (s := 3) le_rfl; norm_num at h ⊢; linarith
  rw [hd1, hd2]; ring

private lemma sgeQ_two_le {μ η₀ : ℝ} (hμ : 0 ≤ μ) (hη₀ : 0 < η₀) :
    sgeQ μ η₀ 2 ≤ 44 / η₀ := by
  rw [sgeQ_eq_div μ η₀ 2, Nat.cast_ofNat]
  have hd1 : ((2 : ℝ) + 1) * sgeEta μ η₀ 3 = η₀ := by
    have h := mul_sgeEta_of_three_le μ η₀ (s := 3) le_rfl; norm_num at h ⊢; linarith
  have hd2 : ((2 : ℝ) + 2) * sgeEta μ η₀ 4 = η₀ + 2 * μ := by
    have h := mul_sgeEta_of_three_le μ η₀ (s := 4) (by decide); norm_num at h ⊢; linarith
  rw [hd1, hd2]
  have hle : (2 * (2 : ℝ) ^ 2 + 4 * 2 + 2) / (η₀ + 2 * μ) ≤
      (2 * (2 : ℝ) ^ 2 + 4 * 2 + 2) / η₀ :=
    div_le_div_of_nonneg_left (by norm_num) hη₀ (by linarith)
  linarith [show (4 * (2 : ℝ) ^ 2 + 4 * 2 + 2) / η₀ + (2 * 2 ^ 2 + 4 * 2 + 2) / η₀ = 44 / η₀ by
    ring]

private lemma poly_sqrt_bound_one {x : ℝ} (hx : 3 ≤ x) :
    2 * x ^ 2 - 4 * x + 1 ≤ 2 * x * Real.sqrt ((x + 1) * (x - 2)) := by
  set s := Real.sqrt ((x + 1) * (x - 2))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (x + 1) * (x - 2) := Real.sq_sqrt (by nlinarith)
  have hpos : 0 ≤ 12 * (x - 3) ^ 3 + 80 * (x - 3) ^ 2 + 164 * (x - 3) + 95 := by
    have h3 : 0 ≤ x - 3 := by linarith
    have hcu : 0 ≤ (x - 3) ^ 3 := pow_nonneg h3 3
    have hsq : 0 ≤ (x - 3) ^ 2 := sq_nonneg (x - 3)
    linarith
  have hdiff : (2 * x * s) ^ 2 - (2 * x ^ 2 - 4 * x + 1) ^ 2 =
      12 * (x - 3) ^ 3 + 80 * (x - 3) ^ 2 + 164 * (x - 3) + 95 := by
    rw [show (2 * x * s) ^ 2 = 4 * x ^ 2 * s ^ 2 by ring, hs_sq]; ring
  nlinarith

private lemma poly_sqrt_bound_two {x : ℝ} (hx : 3 ≤ x) :
    x ^ 2 - x + 1 ≤ x * Real.sqrt ((x + 2) * (x - 1)) := by
  set s := Real.sqrt ((x + 2) * (x - 1))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (x + 2) * (x - 1) := Real.sq_sqrt (by nlinarith)
  have hpos : 0 ≤ 3 * (x - 3) ^ 3 + 22 * (x - 3) ^ 2 + 53 * (x - 3) + 41 := by
    have h3 : 0 ≤ x - 3 := by linarith
    have hcu : 0 ≤ (x - 3) ^ 3 := pow_nonneg h3 3
    have hsq : 0 ≤ (x - 3) ^ 2 := sq_nonneg (x - 3)
    linarith
  have hdiff : (x * s) ^ 2 - (x ^ 2 - x + 1) ^ 2 =
      3 * (x - 3) ^ 3 + 22 * (x - 3) ^ 2 + 53 * (x - 3) + 41 := by
    rw [show (x * s) ^ 2 = x ^ 2 * s ^ 2 by ring, hs_sq]; ring
  nlinarith

/-- Core state-dependent variance absorption bound:
`cL * (sgeQ μ η₀ r / m) ≤ r / 3` for all `r ≥ 1` under `0 < μ ≤ L`, `0 ≤ cL`, `0 < m`, and
`sgeEtaMin μ L cL m ≤ η₀`. -/
theorem sge_state_var_absorption_core {μ L cL η₀ : ℝ} {m : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hcL : 0 ≤ cL) (hm : 0 < m)
    (hη₀ : sgeEtaMin μ L cL m ≤ η₀) {r : ℕ} (hr : 1 ≤ r) :
    cL * (sgeQ μ η₀ r / (m : ℝ)) ≤ (r : ℝ) / 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h24 : 24 * μ ≤ η₀ := by linarith [le_trans (le_max_left _ _) hη₀]
  have h54 : 54 * cL / (m : ℝ) + 162 * cL ^ 2 / (μ * (m : ℝ) ^ 2) ≤ η₀ :=
    le_trans (le_max_right _ _) hη₀
  have hη₀_pos : 0 < η₀ := by linarith
  set u : ℝ := cL / (μ * (m : ℝ))
  have hu_nn : 0 ≤ u := by positivity
  set E : ℝ := η₀ / μ
  have hE_24 : 24 ≤ E := (le_div_iff₀ hμ).mpr (by linarith)
  have hE_u : 54 * u + 162 * u ^ 2 ≤ E := by
    rw [le_div_iff₀ hμ]
    have h1 : (54 * u + 162 * u ^ 2) * μ =
        54 * cL / (m : ℝ) + 162 * cL ^ 2 / (μ * (m : ℝ) ^ 2) := by
      dsimp only [u]; field_simp [hμ.ne', hm_pos.ne']
    linarith
  have hE_pos : 0 < E := by linarith
  have hrew : cL * (sgeQ μ η₀ r / (m : ℝ)) = u * (μ * sgeQ μ η₀ r) := by
    dsimp only [u]; field_simp [hμ.ne', hm_pos.ne']
  rw [hrew]
  by_cases hr1 : r = 1
  · subst hr1; rw [sgeQ_one_eq, Nat.cast_one,
      show u * (μ * (18 / η₀)) = 18 * u / E by dsimp only [E]; field_simp [hμ.ne', hη₀_pos.ne'],
      div_le_div_iff₀ hE_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [sq_nonneg u]
  · by_cases hr2 : r = 2
    · subst hr2; rw [Nat.cast_ofNat]
      have htot := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sgeQ_two_le hμ.le hη₀_pos) hμ.le) hu_nn
      refine htot.trans ?_
      rw [show u * (μ * (44 / η₀)) = 44 * u / E by
        dsimp only [E]; field_simp [hμ.ne', hη₀_pos.ne'],
        div_le_div_iff₀ hE_pos (by norm_num : (0 : ℝ) < 3)]
      by_cases hu : u ≤ 1 / 9 <;> nlinarith
    · have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
      have hd1 : ((r : ℝ) + 1) * sgeEta μ η₀ (r + 1) =
          μ * (E + ((r : ℝ) + 1) * ((r : ℝ) - 2) / 2) := by
        have h := mul_sgeEta_of_three_le μ η₀ (s := r + 1) (by omega)
        rw [Nat.cast_add, Nat.cast_one] at h; rw [h]; dsimp only [E]; field_simp [hμ.ne']; ring
      have hd2 : ((r : ℝ) + 2) * sgeEta μ η₀ (r + 2) =
          μ * (E + ((r : ℝ) + 2) * ((r : ℝ) - 1) / 2) := by
        have h := mul_sgeEta_of_three_le μ η₀ (s := r + 2) (by omega)
        rw [Nat.cast_add, Nat.cast_ofNat] at h; rw [h]; dsimp only [E]; field_simp [hμ.ne']; ring
      set D1 : ℝ := E + ((r : ℝ) + 1) * ((r : ℝ) - 2) / 2
      set D2 : ℝ := E + ((r : ℝ) + 2) * ((r : ℝ) - 1) / 2
      have hD1_pos : 0 < D1 := by dsimp only [D1]; nlinarith
      have hD2_pos : 0 < D2 := by dsimp only [D2]; nlinarith
      rw [sgeQ_eq_div μ η₀ r, hd1, hd2, mul_add, mul_add]
      have ht1 : u * (μ * ((4 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) / (μ * D1))) ≤
          2 * (r : ℝ) / 9 := by
        rw [show u * (μ * ((4 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) / (μ * D1))) =
            u * (4 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) / D1 by
          field_simp [hμ.ne', hD1_pos.ne'],
          div_le_div_iff₀ hD1_pos (by norm_num : (0 : ℝ) < 9)]
        set s1 := Real.sqrt (((r : ℝ) + 1) * ((r : ℝ) - 2))
        have hs1_sq : s1 ^ 2 = ((r : ℝ) + 1) * ((r : ℝ) - 2) := Real.sq_sqrt (by nlinarith)
        have hD1_ge : u * (54 + 18 * s1) ≤ D1 := by
          have ham := sq_nonneg (18 * u - s1); rw [sub_sq, hs1_sq] at ham
          dsimp only [D1]; linarith
        have hnum : 9 * (4 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) ≤ 2 * (r : ℝ) * (54 + 18 * s1) := by
          linarith [poly_sqrt_bound_one hr_r]
        calc u * (4 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) * 9
            = u * (9 * (4 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2)) := by ring
          _ ≤ u * (2 * (r : ℝ) * (54 + 18 * s1)) := mul_le_mul_of_nonneg_left hnum hu_nn
          _ = 2 * (r : ℝ) * (u * (54 + 18 * s1)) := by ring
          _ ≤ 2 * (r : ℝ) * D1 := mul_le_mul_of_nonneg_left hD1_ge (by linarith)
      have ht2 : u * (μ * ((2 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) / (μ * D2))) ≤ (r : ℝ) / 9 := by
        rw [show u * (μ * ((2 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) / (μ * D2))) =
            u * (2 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) / D2 by
          field_simp [hμ.ne', hD2_pos.ne'],
          div_le_div_iff₀ hD2_pos (by norm_num : (0 : ℝ) < 9)]
        set s2 := Real.sqrt (((r : ℝ) + 2) * ((r : ℝ) - 1))
        have hs2_sq : s2 ^ 2 = ((r : ℝ) + 2) * ((r : ℝ) - 1) := Real.sq_sqrt (by nlinarith)
        have hD2_ge : u * (54 + 18 * s2) ≤ D2 := by
          have ham := sq_nonneg (18 * u - s2); rw [sub_sq, hs2_sq] at ham
          dsimp only [D2]; linarith
        have hnum : 9 * (2 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) ≤ (r : ℝ) * (54 + 18 * s2) := by
          linarith [poly_sqrt_bound_two hr_r]
        calc u * (2 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) * 9
            = u * (9 * (2 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2)) := by ring
          _ ≤ u * ((r : ℝ) * (54 + 18 * s2)) := mul_le_mul_of_nonneg_left hnum hu_nn
          _ = (r : ℝ) * (u * (54 + 18 * s2)) := by ring
          _ ≤ (r : ℝ) * D2 := mul_le_mul_of_nonneg_left hD2_ge (by linarith)
      linarith

/-- State-dependent variance absorption (`Eq. (A.7)`):
`θ_t τ_t + cL (q_{t-1} / m) ≤ θ_{t-1} (1 + τ_{t-1})` for every `t ≥ 2`. -/
theorem sge_state_var_absorption {μ L cL η₀ : ℝ} {m : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hcL : 0 ≤ cL) (hm : 0 < m)
    (hη₀ : sgeEtaMin μ L cL m ≤ η₀) {t : ℕ} (ht : 2 ≤ t) :
    sgeTheta t * sgeTau t + cL * (sgeQ μ η₀ (t - 1) / (m : ℝ)) ≤
      sgeTheta (t - 1) * (1 + sgeTau (t - 1)) := by
  have hcore := sge_state_var_absorption_core hμ hμL hcL hm hη₀ (r := t - 1) (by omega)
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdiff : sgeTheta (t - 1) * (1 + sgeTau (t - 1)) - sgeTheta t * sgeTau t =
      ((t - 1 : ℕ) : ℝ) / 3 := by rw [sgeTheta, sgeTheta, sgeTau, sgeTau, ht1]; ring
  linarith

/-- Tight initial `t = 0` variance coefficient bound `18 / (35 η₀) + 40 / (39 η₀) ≤ 2 / η₀`. -/
theorem sge_init_var_coeff_le {η₀ : ℝ} (hη₀ : 0 < η₀) :
    18 / (35 * η₀) + 40 / (39 * η₀) ≤ 2 / η₀ := by
  rw [show 18 / (35 * η₀) + 40 / (39 * η₀) = (2102 / 1365) / η₀ by field_simp [hη₀.ne']; ring]
  exact div_le_div_of_nonneg_right (by norm_num) hη₀.le

/-- Initial `t = 0` state-dependent variance coefficient bound `cL * ((2 / η₀) / m) ≤ 1 / 27`. -/
theorem sge_init_two_div_eta_le {μ L cL η₀ : ℝ} {m : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hm : 0 < m) (hη₀ : sgeEtaMin μ L cL m ≤ η₀) :
    cL * ((2 / η₀) / (m : ℝ)) ≤ 1 / 27 := by
  have hη₀_pos : 0 < η₀ := by linarith [le_trans (le_max_left _ _) hη₀]
  have h54 : 54 * (cL / (m : ℝ)) ≤ η₀ := by
    have h1 := le_trans (le_max_right _ _) hη₀
    have h2 : 0 ≤ 162 * cL ^ 2 / (μ * (m : ℝ) ^ 2) := by positivity
    linarith [show 54 * cL / (m : ℝ) = 54 * (cL / (m : ℝ)) by ring]
  rw [show cL * ((2 / η₀) / (m : ℝ)) = 2 * (cL / (m : ℝ)) / η₀ by ring,
    div_le_div_iff₀ hη₀_pos (by norm_num : (0 : ℝ) < 27)]
  linarith

/-- Initial `t = 0` tight state-dependent variance coefficient bound yielding the `2 / (9 k (k+2))`
constant in Theorem 1 (`Eq. (3.2)`). -/
theorem sge_init_state_var_le {μ L cL η₀ : ℝ} {m : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hcL : 0 ≤ cL) (hm : 0 < m)
    (hη₀ : sgeEtaMin μ L cL m ≤ η₀) :
    cL * ((18 / (35 * η₀) + 40 / (39 * η₀)) / (m : ℝ)) ≤ 1 / 27 := by
  have hη₀_pos : 0 < η₀ := by linarith [le_trans (le_max_left _ _) hη₀]
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sge_init_var_coeff_le hη₀_pos) (Nat.cast_nonneg m)) hcL).trans
    (sge_init_two_div_eta_le hμ hμL hm hη₀)

/-- Uniform residual variance weight bound `sgeQ μ η₀ r ≤ 32 / μ` for every `r ≥ 1` under
`0 < μ` and `24 μ ≤ η₀`. -/
theorem sgeQ_le {μ η₀ : ℝ} (hμ : 0 < μ) (hημ : 24 * μ ≤ η₀) {r : ℕ} (hr : 1 ≤ r) :
    sgeQ μ η₀ r ≤ 32 / μ := by
  have hη₀_pos : 0 < η₀ := by linarith
  by_cases hr1 : r = 1
  · subst hr1; rw [sgeQ_one_eq, div_le_div_iff₀ hη₀_pos hμ]; linarith
  · by_cases hr2 : r = 2
    · subst hr2
      exact (sgeQ_two_le hμ.le hη₀_pos).trans (by rw [div_le_div_iff₀ hη₀_pos hμ]; linarith)
    · have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
      have hd1 : ((r : ℝ) + 1) * sgeEta μ η₀ (r + 1) =
          η₀ + μ * ((r : ℝ) + 1) * ((r : ℝ) - 2) / 2 := by
        have h := mul_sgeEta_of_three_le μ η₀ (s := r + 1) (by omega)
        rw [Nat.cast_add, Nat.cast_one] at h; rw [h]; ring
      have hd2 : ((r : ℝ) + 2) * sgeEta μ η₀ (r + 2) =
          η₀ + μ * ((r : ℝ) + 2) * ((r : ℝ) - 1) / 2 := by
        have h := mul_sgeEta_of_three_le μ η₀ (s := r + 2) (by omega)
        rw [Nat.cast_add, Nat.cast_ofNat] at h; rw [h]; ring
      have hp1 : 0 < η₀ + μ * ((r : ℝ) + 1) * ((r : ℝ) - 2) / 2 :=
        add_pos_of_pos_of_nonneg hη₀_pos
          (div_nonneg (mul_nonneg (mul_nonneg hμ.le (by linarith)) (by linarith)) zero_le_two)
      have hp2 : 0 < η₀ + μ * ((r : ℝ) + 2) * ((r : ℝ) - 1) / 2 :=
        add_pos_of_pos_of_nonneg hη₀_pos
          (div_nonneg (mul_nonneg (mul_nonneg hμ.le (by linarith)) (by linarith)) zero_le_two)
      rw [sgeQ_eq_div μ η₀ r, hd1, hd2]
      have h1 : (4 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) /
          (η₀ + μ * ((r : ℝ) + 1) * ((r : ℝ) - 2) / 2) ≤ 16 / μ := by
        rw [div_le_div_iff₀ hp1 hμ]; nlinarith [sq_nonneg ((r : ℝ) - 3)]
      have h2 : (2 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 2) /
          (η₀ + μ * ((r : ℝ) + 2) * ((r : ℝ) - 1) / 2) ≤ 16 / μ := by
        rw [div_le_div_iff₀ hp2 hμ]; nlinarith [sq_nonneg ((r : ℝ) - 3)]
      linarith [show 16 / μ + 16 / μ = 32 / μ by ring]

/-- Cumulative residual variance weight bound over `k ≥ 1` steps:
`(18 / (35 η₀) + 40 / (39 η₀)) / m + ∑ r ∈ Ico 1 k, sgeQ μ η₀ r / m ≤ 32 k / (μ m)`. -/
theorem sge_residual_var_sum_le {μ η₀ : ℝ} {m k : ℕ}
    (hμ : 0 < μ) (hημ : 24 * μ ≤ η₀) (hm : 0 < m) (hk : 1 ≤ k) :
    (18 / (35 * η₀) + 40 / (39 * η₀)) / (m : ℝ) +
        ∑ r ∈ Finset.Ico 1 k, sgeQ μ η₀ r / (m : ℝ) ≤
      32 * (k : ℝ) / (μ * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hη₀_pos : 0 < η₀ := by linarith
  have h0 : 18 / (35 * η₀) + 40 / (39 * η₀) ≤ 32 / μ :=
    (sge_init_var_coeff_le hη₀_pos).trans (by rw [div_le_div_iff₀ hη₀_pos hμ]; linarith)
  have hterm0 : (18 / (35 * η₀) + 40 / (39 * η₀)) / (m : ℝ) ≤ 32 / (μ * (m : ℝ)) := by
    rw [show 32 / (μ * (m : ℝ)) = (32 / μ) / (m : ℝ) by ring]
    exact div_le_div_of_nonneg_right h0 hm_pos.le
  have hsum : ∑ r ∈ Finset.Ico 1 k, sgeQ μ η₀ r / (m : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * (32 / (μ * (m : ℝ))) := by
    calc ∑ r ∈ Finset.Ico 1 k, sgeQ μ η₀ r / (m : ℝ)
        ≤ ∑ _r ∈ Finset.Ico 1 k, (32 / (μ * (m : ℝ))) :=
          Finset.sum_le_sum fun r hr ↦ by
            rw [show 32 / (μ * (m : ℝ)) = (32 / μ) / (m : ℝ) by ring]
            exact div_le_div_of_nonneg_right (sgeQ_le hμ hημ (Finset.mem_Ico.mp hr).1) hm_pos.le
      _ = ((k - 1 : ℕ) : ℝ) * (32 / (μ * (m : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hk1] at hsum
  linarith [show 32 / (μ * (m : ℝ)) + ((k : ℝ) - 1) * (32 / (μ * (m : ℝ))) =
    32 * (k : ℝ) / (μ * (m : ℝ)) by ring]

/-- Terminal quadratic potential lower bound `P_t ≤ θ_t (η_t / 2 + μ α_t)` for all `t ≥ 2`. -/
theorem sgeP_le_theta_mul {μ η₀ : ℝ} (hμ : 0 ≤ μ) {t : ℕ} (ht : 2 ≤ t) :
    sgeP μ η₀ t ≤ sgeTheta t * (sgeEta μ η₀ t / 2 + μ * sgeAlpha t) := by
  by_cases h2 : t = 2
  · subst h2; rw [sgeP, sgeTheta_two, sgeEta_two, sgeAlpha_two]; norm_num; linarith
  · have ht3 : 3 ≤ t := by omega
    have ht_r : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
    have ht_ne : (t : ℝ) ≠ 0 := by linarith
    rw [sgeP, sgeTheta, sgeEta_of_three_le μ η₀ ht3, sgeAlpha]
    have hrhs : (t : ℝ) * ((η₀ / (t : ℝ) + μ * ((t : ℝ) - 3) / 2) / 2 +
        μ * (((t : ℝ) - 1) / (t : ℝ))) =
        η₀ / 2 + μ * ((t : ℝ) * ((t : ℝ) - 3) / 4 + ((t : ℝ) - 1)) := by
      field_simp [ht_ne]; ring
    rw [hrhs]; nlinarith

/-- Quadratic lower bound `μ (3 t - 2)² / 36 ≤ P_t` for all `t ≥ 1` under `0 ≤ μ`, `24 μ ≤ η₀`. -/
theorem mu_mul_sq_div_le_sgeP {μ η₀ : ℝ} (hμ : 0 ≤ μ) (hημ : 24 * μ ≤ η₀) (t : ℕ) :
    μ * (3 * (t : ℝ) - 2) ^ 2 / 36 ≤ sgeP μ η₀ t := by
  rw [sgeP]; nlinarith [Nat.cast_nonneg (α := ℝ) t]

/-- Linear bias weight identity `θ_t (1 + 2 α_t) = 3 t - 2` for all `t ≥ 1`. -/
theorem sgeTheta_mul_one_add_two_sgeAlpha {t : ℕ} (ht : 1 ≤ t) :
    sgeTheta t * (1 + 2 * sgeAlpha t) = 3 * (t : ℝ) - 2 := by
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  rw [sgeTheta, sgeAlpha]; field_simp [ht_ne]; ring

/-- Objective-gap weight identity `θ_k (1 + τ_k) = A_k` for all `k`. -/
theorem sgeTheta_mul_one_add_sgeTau (k : ℕ) :
    sgeTheta k * (1 + sgeTau k) = sgeA k := by
  rw [sgeTheta, sgeTau, sgeA]; ring

/-- Telescoping identity for the weighted objective-gap difference sum over `1 ≤ t ≤ k`. -/
theorem sge_telescoping_gap_sum (g : ℕ → ℝ) :
    ∀ {k : ℕ}, 1 ≤ k →
      ∑ t ∈ Finset.Icc 1 k,
          (sgeTheta t * (1 + sgeTau t) * g t - sgeTheta t * sgeTau t * g (t - 1)) =
        sgeA k * g k +
          ∑ t ∈ Finset.Ico 1 k,
            (sgeTheta t * (1 + sgeTau t) - sgeTheta (t + 1) * sgeTau (t + 1)) * g t := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [sgeTheta_one, sgeTau_one, sgeA_one]
  | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp),
        Nat.add_sub_cancel, ← sgeTheta_mul_one_add_sgeTau k,
        ← sgeTheta_mul_one_add_sgeTau (k + 1)]
      ring

/-- Self-bounding accumulated linear bias inequality (`Eq. (A.16)`, Appendix A.1 lines
2498–2541). -/
theorem sge_self_bounding_bias {μ η₀ B : ℝ} (hμ : 0 < μ) (hημ : 24 * μ ≤ η₀) (hB : 0 ≤ B)
    {k : ℕ} {Γ E_z E_zSq : ℕ → ℝ} (hΓ_nn : 0 ≤ Γ k)
    (hΓ_mono : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ k → Γ i ≤ Γ j)
    (hEz_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ E_z t)
    (hJensen : ∀ t ∈ Finset.Icc 1 k, (E_z t) ^ 2 ≤ E_zSq t)
    (hmaster : ∀ t ∈ Finset.Icc 1 k,
      (sgeP μ η₀ t / 2) * E_zSq t ≤
        Γ t + B * ∑ j ∈ Finset.Icc 1 t, (3 * (j : ℝ) - 2) * E_z j) :
    Γ k + B * ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * E_z t ≤
      2 * Γ k + 72 * (k : ℝ) ^ 2 * B ^ 2 / μ := by
  set R : ℝ := Γ k + B * ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * E_z t
  have hterm_nn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ (3 * (t : ℝ) - 2) * E_z t := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
    exact mul_nonneg (by linarith) (hEz_nn t ht)
  have hR_nn : 0 ≤ R := add_nonneg hΓ_nn (mul_nonneg hB (Finset.sum_nonneg hterm_nn))
  set S : ℝ := Real.sqrt (72 * R / μ)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = 72 * R / μ := Real.sq_sqrt (by positivity)
  have hbound : ∀ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * E_z t ≤ S := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
    have hsum_le : ∑ j ∈ Finset.Icc 1 t, (3 * (j : ℝ) - 2) * E_z j ≤
        ∑ j ∈ Finset.Icc 1 k, (3 * (j : ℝ) - 2) * E_z j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right htk)
        fun j hj _ ↦ hterm_nn j hj
    have hRt_le : Γ t + B * ∑ j ∈ Finset.Icc 1 t, (3 * (j : ℝ) - 2) * E_z j ≤ R :=
      add_le_add (hΓ_mono ht1 htk le_rfl) (mul_le_mul_of_nonneg_left hsum_le hB)
    have hP_pos : 0 < sgeP μ η₀ t := sgeP_pos hμ.le (by linarith) ht1
    have hEz2 : (sgeP μ η₀ t / 2) * (E_z t) ^ 2 ≤ R :=
      ((mul_le_mul_of_nonneg_left (hJensen t ht) (by linarith)).trans (hmaster t ht)).trans hRt_le
    have hP_lb : μ * (3 * (t : ℝ) - 2) ^ 2 / 72 ≤ sgeP μ η₀ t / 2 := by
      linarith [mu_mul_sq_div_le_sgeP hμ.le hημ t]
    have hsq_le : (μ / 72) * ((3 * (t : ℝ) - 2) * E_z t) ^ 2 ≤ R := by
      have h1 := (mul_le_mul_of_nonneg_right hP_lb (sq_nonneg (E_z t))).trans hEz2
      linarith [show (μ / 72) * ((3 * (t : ℝ) - 2) * E_z t) ^ 2 =
        μ * (3 * (t : ℝ) - 2) ^ 2 / 72 * (E_z t) ^ 2 by ring]
    have hsq_le' : ((3 * (t : ℝ) - 2) * E_z t) ^ 2 ≤ S ^ 2 := by
      rw [hS_sq, le_div_iff₀ hμ]; linarith
    exact (sq_le_sq₀ (hterm_nn t ht) hS_nn).mp hsq_le'
  have hsum_S : ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * E_z t ≤ (k : ℝ) * S := by
    calc ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * E_z t
        ≤ ∑ _t ∈ Finset.Icc 1 k, S := Finset.sum_le_sum hbound
      _ = (k : ℝ) * S := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hR_le : R ≤ Γ k + (k : ℝ) * B * S := by
    have := mul_le_mul_of_nonneg_left hsum_S hB
    linarith [show R = Γ k + B * ∑ t ∈ Finset.Icc 1 k, (3 * (t : ℝ) - 2) * E_z t from rfl,
      show B * ((k : ℝ) * S) = (k : ℝ) * B * S by ring]
  have hyoung : (k : ℝ) * B * S ≤ R / 2 + 36 * (k : ℝ) ^ 2 * B ^ 2 / μ := by
    have hnn : 0 ≤ (μ / 144) * (S - 72 * (k : ℝ) * B / μ) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hid : (μ / 144) * (S - 72 * (k : ℝ) * B / μ) ^ 2 =
        R / 2 - (k : ℝ) * B * S + 36 * (k : ℝ) ^ 2 * B ^ 2 / μ := by
      rw [sub_sq, hS_sq]; field_simp [hμ.ne']; ring
    linarith
  have hhalf : R / 2 ≤ Γ k + 36 * (k : ℝ) ^ 2 * B ^ 2 / μ := by linarith
  have htwo : 2 * (36 * (k : ℝ) ^ 2 * B ^ 2 / μ) = 72 * (k : ℝ) ^ 2 * B ^ 2 / μ := by ring
  linarith

end SgeParameters

end Papers.arxiv_2610_21139
