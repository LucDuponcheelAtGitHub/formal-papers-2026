module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30515.Defs

/-!
# Optimal Virulence in the Large-`m` Regime (`arXiv:2609.30515v1`)

Formalizes the optimal virulence analysis in the long-infection (`m ≫ √ε`) regime under standard
Lean axioms: the large-`m` total infected population identity and positivity threshold, quadratic
reparameterization and strict global maximization on `[0, 1 - m]`, the complete `(R₀, b₀)`
phase diagram with threshold curve monotonicity and asymptotics, interval width monotonicity, and
joint non-vacuity witnesses across all three virulence regimes.

## Main declarations

* `Papers.arxiv_2609_30515.totalInfected_eq_totalInfectedLargeM`,
  `Papers.arxiv_2609_30515.totalInfectedLargeM_pos_iff`,
  `Papers.arxiv_2609_30515.strictMonoOn_largeMInfected`,
  `Papers.arxiv_2609_30515.strictAntiOn_largeMEndemicN`:
  Total infected population identity, positivity criterion, and virulence trade-off monotonicity.
* `Papers.arxiv_2609_30515.b₀Low`, `Papers.arxiv_2609_30515.b₀Low_def`,
  `Papers.arxiv_2609_30515.b₀High`, `Papers.arxiv_2609_30515.b₀High_def`:
  Lower and upper birth-rate threshold curves in the `(R₀, b₀)` plane.
* `Papers.arxiv_2609_30515.totalInfectedLargeM_le_optimal`,
  `Papers.arxiv_2609_30515.totalInfectedLargeM_lt_optimal`,
  `Papers.arxiv_2609_30515.totalInfectedLargeM_optimal_pos`:
  Global maximization, strict uniqueness, and positivity at `optimalVirulenceLargeM`.
* `Papers.arxiv_2609_30515.optimalVirulenceLargeM_eq_one_sub_of_two_le`,
  `Papers.arxiv_2609_30515.optimalVirulenceLargeM_interior_iff_of_mid`,
  `Papers.arxiv_2609_30515.optimalVirulenceLargeM_interior_iff_of_low`,
  `Papers.arxiv_2609_30515.optimalVirulenceLargeM_eq_zero_of_r0_ge`:
  Complete `(R₀, b₀)` phase diagram across `2 ≤ b₀`, `2 * m ≤ b₀ < 2`, and `m < b₀ < 2 * m`.
* `Papers.arxiv_2609_30515.strictMonoOn_r0IntervalWidth`,
  `Papers.arxiv_2609_30515.tendsto_r0CritLow_nhdsLT`,
  `Papers.arxiv_2609_30515.strictMonoOn_r0CritHigh`:
  Monotonicity and blow-up of the intermediate-virulence `R₀`-interval endpoints.
* `Papers.arxiv_2609_30515.nonVacuity_lowBirthRegime`,
  `Papers.arxiv_2609_30515.nonVacuity_intermediateBirthRegime`,
  `Papers.arxiv_2609_30515.nonVacuity_highBirthRegime`:
  Joint non-vacuity witnesses for all three regimes.

## Source correspondence

Corresponds to `arxiv-submission-01.tex` (§3.3, Eq. (31), lines 558–634, and
Figure 7 `figures/w_max_large_m.png`, `arXiv:2609.30515v1`).
-/

namespace Papers.arxiv_2609_30515

public section

open Filter Set
open scoped Topology

/-! ### Large-`m` Total Infected Population and Positivity -/

/-- When `I_asy = m / (1 - w) * (1 - 1 / R₀)`, `totalInfected` coincides with
`totalInfectedLargeM`. -/
theorem totalInfected_eq_totalInfectedLargeM {R₀ m w b₀ Q : ℝ}
    (hw : w ≠ 1) (hb₀ : b₀ ≠ 0) :
    totalInfected (m / (1 - w) * (1 - 1 / R₀)) m w b₀ Q =
      totalInfectedLargeM R₀ m w b₀ Q := by
  have hw' : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [totalInfected_apply, totalInfectedLargeM_apply]
  set α : ℝ := 1 - 1 / R₀
  field_simp
  ring

/-- Quadratic reparameterization of `totalInfectedLargeM` in terms of `y = w / (1 - w)`. -/
theorem totalInfectedLargeM_eq_quad {R₀ m w b₀ Q : ℝ} (hw : w ≠ 1) :
    totalInfectedLargeM R₀ m w b₀ Q =
      m * Q * (1 - 1 / R₀) / b₀ *
        ((1 + w / (1 - w)) * (b₀ - m - m * (1 - 1 / R₀) * (w / (1 - w)))) := by
  have hw' : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [totalInfectedLargeM_apply]
  have h1 : 1 / (1 - w) = 1 + w / (1 - w) := by
    field_simp
    ring
  have h2 : m * Q / ((1 - w) * b₀) * (1 - 1 / R₀) =
      (m * Q * (1 - 1 / R₀) / b₀) * (1 / (1 - w)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [h2, h1]
  have h3 : m * w / (1 - w) * (1 - 1 / R₀) = m * (1 - 1 / R₀) * (w / (1 - w)) := by
    ring
  rw [h3, mul_assoc]

/-- Positivity criterion for `totalInfectedLargeM` when `w < 1`: `totalInfectedLargeM` is
strictly positive iff `m / (1 - w) * (1 - w / R₀) < b₀`. -/
theorem totalInfectedLargeM_pos_iff {R₀ m w b₀ Q : ℝ}
    (hQ : 0 < Q) (hm : 0 < m) (hb₀ : 0 < b₀) (hR₀ : 1 < R₀) (hw : w < 1) :
    0 < totalInfectedLargeM R₀ m w b₀ Q ↔ m / (1 - w) * (1 - w / R₀) < b₀ := by
  have hw' : 0 < 1 - w := sub_pos.mpr hw
  have hR₀' : 0 < R₀ := by linarith
  have hα : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one hR₀').mpr hR₀)
  have hpre : 0 < m * Q / ((1 - w) * b₀) * (1 - 1 / R₀) := by positivity
  have h_eq : b₀ - m - m * w / (1 - w) * (1 - 1 / R₀) =
      b₀ - m / (1 - w) * (1 - w / R₀) := by
    have hne : 1 - w ≠ 0 := hw'.ne'
    have hsub : m + m * w / (1 - w) * (1 - 1 / R₀) = m / (1 - w) * (1 - w / R₀) := by
      field_simp
      ring
    linarith
  rw [totalInfectedLargeM_apply, mul_pos_iff_of_pos_left hpre, h_eq, sub_pos]

/-- Explicit formula for the steady-state population `endemicN` evaluated at the large-`m`
infected proportion `I_asy = m / (1 - w) * (1 - 1 / R₀)`. -/
theorem endemicN_largeM_eq {R₀ m w b₀ Q : ℝ} (hw : w ≠ 1) (hb₀ : b₀ ≠ 0) :
    endemicN Q b₀ m w (m / (1 - w) * (1 - 1 / R₀)) =
      Q / b₀ * (b₀ - m / (1 - w) * (1 - w / R₀)) := by
  have hw' : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [endemicN_apply]
  have h1 : m + w * (m / (1 - w) * (1 - 1 / R₀)) = m / (1 - w) * (1 - w / R₀) := by
    have hwr : w / R₀ = w * (1 / R₀) := div_eq_mul_one_div w R₀
    rw [hwr]
    field_simp
    ring
  rw [h1]
  field_simp

/-- Positivity criterion for `endemicN` at the large-`m` infected proportion. -/
theorem endemicN_largeM_pos_iff {R₀ m w b₀ Q : ℝ}
    (hQ : 0 < Q) (hb₀ : 0 < b₀) (hw : w < 1) :
    0 < endemicN Q b₀ m w (m / (1 - w) * (1 - 1 / R₀)) ↔
      m / (1 - w) * (1 - w / R₀) < b₀ := by
  have hw_ne : w ≠ 1 := hw.ne
  rw [endemicN_largeM_eq hw_ne hb₀.ne', mul_pos_iff_of_pos_left (div_pos hQ hb₀), sub_pos]

/-- At the large-`m` infected proportion `I_asy = m / (1 - w) * (1 - 1 / R₀)`, the steady-state
susceptible proportion `endemicS` equals `1 / R₀`. -/
theorem endemicS_largeM_eq_inv {R₀ m w : ℝ} (hm : 0 < m) (hR₀ : 1 < R₀) (hw : w < 1) :
    endemicS R₀ m w (m / (1 - w) * (1 - 1 / R₀)) = 1 / R₀ := by
  have hw' : 0 < 1 - w := sub_pos.mpr hw
  have hR₀' : 0 < R₀ := by linarith
  have hden_pos : 0 < m + R₀ * (m / (1 - w) * (1 - 1 / R₀)) := by
    have hα : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one hR₀').mpr hR₀)
    positivity
  rw [endemicS_apply, div_eq_div_iff hden_pos.ne' hR₀'.ne']
  have h1 : 1 - w ≠ 0 := hw'.ne'
  have h2 : R₀ ≠ 0 := hR₀'.ne'
  field_simp
  ring

/-- The large-`m` infected proportion `w ↦ m / (1 - w) * (1 - 1 / R₀)` is strictly increasing on
`[0, 1 - m]`. -/
theorem strictMonoOn_largeMInfected {R₀ m : ℝ} (hm₀ : 0 < m) (hR₀ : 1 < R₀) :
    StrictMonoOn (fun w ↦ m / (1 - w) * (1 - 1 / R₀)) (Set.Icc 0 (1 - m)) := by
  intro w₁ _ w₂ hw₂ hw
  have h1w₂ : 0 < 1 - w₂ := sub_pos.mpr (lt_of_le_of_lt hw₂.2 (sub_lt_self 1 hm₀))
  have hα : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hm₀ h1w₂ (by linarith)) hα

/-- The large-`m` steady-state population size `w ↦ endemicN Q b₀ m w I_asy(w)` is strictly
decreasing on `[0, 1 - m]`. -/
theorem strictAntiOn_largeMEndemicN {R₀ m b₀ Q : ℝ}
    (hm₀ : 0 < m) (hb₀ : 0 < b₀) (hR₀ : 1 < R₀) (hQ : 0 < Q) :
    StrictAntiOn (fun w ↦ endemicN Q b₀ m w (m / (1 - w) * (1 - 1 / R₀)))
      (Set.Icc 0 (1 - m)) := by
  intro w₁ hw₁ w₂ hw₂ hw
  dsimp only
  have hw₁_lt : w₁ < 1 := lt_of_le_of_lt hw₁.2 (sub_lt_self 1 hm₀)
  have hw₂_lt : w₂ < 1 := lt_of_le_of_lt hw₂.2 (sub_lt_self 1 hm₀)
  have h1w₁ : 0 < 1 - w₁ := sub_pos.mpr hw₁_lt
  have h1w₂ : 0 < 1 - w₂ := sub_pos.mpr hw₂_lt
  rw [endemicN_largeM_eq hw₂_lt.ne hb₀.ne', endemicN_largeM_eq hw₁_lt.ne hb₀.ne']
  have hα : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)
  have hid (w : ℝ) (hw' : 1 - w ≠ 0) :
      m / (1 - w) * (1 - w / R₀) = m / R₀ + m * (1 - 1 / R₀) / (1 - w) := by
    have hR₀' : R₀ ≠ 0 := by linarith
    field_simp
    ring
  rw [hid w₁ h1w₁.ne', hid w₂ h1w₂.ne']
  have hlt : m * (1 - 1 / R₀) / (1 - w₁) < m * (1 - 1 / R₀) / (1 - w₂) :=
    div_lt_div_of_pos_left (mul_pos hm₀ hα) h1w₂ (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos hQ hb₀)

/-! ### Birth-Rate Threshold Curves -/

/-- Lower birth-rate threshold `b₀Low R₀ m = m * (2 - 1 / R₀)` separating `w_max = 0` from
intermediate optimal virulence. -/
noncomputable def b₀Low (R₀ m : ℝ) : ℝ :=
  m * (2 - 1 / R₀)

/-- Unfolding formula for `b₀Low`. -/
theorem b₀Low_def : b₀Low = fun R₀ m ↦ m * (2 - 1 / R₀) := by
  rfl

/-- Pointwise evaluation formula for `b₀Low`. -/
@[simp]
theorem b₀Low_apply (R₀ m : ℝ) : b₀Low R₀ m = m * (2 - 1 / R₀) := by
  rfl

/-- Upper birth-rate threshold `b₀High R₀ m = m / R₀ + 2 * (1 - 1 / R₀)` separating intermediate
optimal virulence from `w_max = 1 - m`. -/
noncomputable def b₀High (R₀ m : ℝ) : ℝ :=
  m / R₀ + 2 * (1 - 1 / R₀)

/-- Unfolding formula for `b₀High`. -/
theorem b₀High_def : b₀High = fun R₀ m ↦ m / R₀ + 2 * (1 - 1 / R₀) := by
  rfl

/-- Pointwise evaluation formula for `b₀High`. -/
@[simp]
theorem b₀High_apply (R₀ m : ℝ) : b₀High R₀ m = m / R₀ + 2 * (1 - 1 / R₀) := by
  rfl

/-- For `0 < m` and `1 < R₀`, `m < b₀Low R₀ m`. -/
theorem m_lt_b₀Low {R₀ m : ℝ} (hm : 0 < m) (hR₀ : 1 < R₀) : m < b₀Low R₀ m := by
  rw [b₀Low_apply]
  have h1 : 1 / R₀ < 1 := (div_lt_one (by linarith)).mpr hR₀
  nlinarith

/-- For `m < 1` and `1 < R₀`, the lower threshold lies strictly below the upper threshold. -/
theorem b₀Low_lt_b₀High {R₀ m : ℝ} (hm₁ : m < 1) (hR₀ : 1 < R₀) :
    b₀Low R₀ m < b₀High R₀ m := by
  rw [b₀Low_apply, b₀High_apply]
  have h1 : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)
  have hdiff : m / R₀ + 2 * (1 - 1 / R₀) - m * (2 - 1 / R₀) =
      2 * (1 - m) * (1 - 1 / R₀) := by ring
  linarith [mul_pos (mul_pos zero_lt_two (sub_pos.mpr hm₁)) h1]

/-- For `0 < m` and `0 < R₀`, `b₀Low R₀ m < 2 * m`. -/
theorem b₀Low_lt_two_mul {R₀ m : ℝ} (hm : 0 < m) (hR₀ : 0 < R₀) : b₀Low R₀ m < 2 * m := by
  rw [b₀Low_apply]
  have hpos : 0 < m / R₀ := div_pos hm hR₀
  linarith [show m * (2 - 1 / R₀) = 2 * m - m / R₀ by ring]

/-- For `m < 2` and `0 < R₀`, `b₀High R₀ m < 2`. -/
theorem b₀High_lt_two {R₀ m : ℝ} (hm₂ : m < 2) (hR₀ : 0 < R₀) : b₀High R₀ m < 2 := by
  rw [b₀High_apply]
  have hpos : 0 < (2 - m) / R₀ := div_pos (sub_pos.mpr hm₂) hR₀
  linarith [show m / R₀ + 2 * (1 - 1 / R₀) = 2 - (2 - m) / R₀ by ring]

/-- For `0 < m`, `R₀ ↦ b₀Low R₀ m` is strictly increasing on `(1, +∞)`. -/
theorem strictMonoOn_b₀Low {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (fun R₀ ↦ b₀Low R₀ m) (Set.Ioi 1) := by
  intro x hx y _ hxy
  simp only [b₀Low_apply]
  have hdiv : m / y < m / x := div_lt_div_of_pos_left hm (lt_trans zero_lt_one hx) hxy
  linarith [show m * (2 - 1 / x) = 2 * m - m / x by ring,
    show m * (2 - 1 / y) = 2 * m - m / y by ring]

/-- For `m < 2`, `R₀ ↦ b₀High R₀ m` is strictly increasing on `(1, +∞)`. -/
theorem strictMonoOn_b₀High {m : ℝ} (hm₂ : m < 2) :
    StrictMonoOn (fun R₀ ↦ b₀High R₀ m) (Set.Ioi 1) := by
  intro x hx y _ hxy
  simp only [b₀High_apply]
  have hdiv : (2 - m) / y < (2 - m) / x :=
    div_lt_div_of_pos_left (sub_pos.mpr hm₂) (lt_trans zero_lt_one hx) hxy
  linarith [show m / x + 2 * (1 - 1 / x) = 2 - (2 - m) / x by ring,
    show m / y + 2 * (1 - 1 / y) = 2 - (2 - m) / y by ring]

/-- Asymptotic limit `b₀Low R₀ m → 2 * m` as `R₀ → +∞`. -/
theorem tendsto_b₀Low_atTop (m : ℝ) :
    Tendsto (fun R₀ ↦ b₀Low R₀ m) atTop (𝓝 (2 * m)) := by
  have h1 : Tendsto (fun R₀ : ℝ ↦ 1 / R₀) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have h2 : Tendsto (fun R₀ : ℝ ↦ m * (2 - 1 / R₀)) atTop (𝓝 (m * (2 - 0))) :=
    (tendsto_const_nhds.sub h1).const_mul m
  simpa [b₀Low_apply, mul_comm] using h2

/-- Asymptotic limit `b₀High R₀ m → 2` as `R₀ → +∞`. -/
theorem tendsto_b₀High_atTop (m : ℝ) :
    Tendsto (fun R₀ ↦ b₀High R₀ m) atTop (𝓝 2) := by
  have h1 : Tendsto (fun R₀ : ℝ ↦ 1 / R₀) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hm : Tendsto (fun R₀ : ℝ ↦ m / R₀) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_zero] using h1.const_mul m
  have h2 : Tendsto (fun R₀ : ℝ ↦ 2 * (1 - 1 / R₀)) atTop (𝓝 (2 * (1 - 0))) :=
    (tendsto_const_nhds.sub h1).const_mul 2
  simpa [b₀High_apply] using hm.add h2

/-! ### Optimal Virulence Bounds and Global Maximization -/

private lemma b₀_sub_div_pos {R₀ m b₀ : ℝ}
    (hm₀ : 0 < m) (hR₀ : 1 < R₀) (hb₀ : m * (2 - 1 / R₀) < b₀) : 0 < b₀ - m / R₀ := by
  have hα : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)
  have hgap : m * (2 - 1 / R₀) - m / R₀ = 2 * m * (1 - 1 / R₀) := by ring
  linarith [mul_pos (mul_pos zero_lt_two hm₀) hα]

/-- At and above the upper threshold `b₀High R₀ m ≤ b₀`, `optimalVirulenceLargeM` equals
`1 - m`. -/
theorem optimalVirulenceLargeM_eq_one_sub_of_ge {R₀ m b₀ : ℝ}
    (hm₁ : m < 1) (hR₀ : 1 < R₀) (hb₀ : b₀High R₀ m ≤ b₀) :
    optimalVirulenceLargeM R₀ m b₀ = 1 - m := by
  have hlow : m * (2 - 1 / R₀) < b₀ := by
    rw [← b₀Low_apply]
    exact lt_of_lt_of_le (b₀Low_lt_b₀High hm₁ hR₀) hb₀
  rcases eq_or_lt_of_le hb₀ with heq | hgt
  · have hle : b₀ ≤ m / R₀ + 2 * (1 - 1 / R₀) := by rw [← b₀High_apply, heq]
    rw [optimalVirulenceLargeM_of_mem hlow hle, ← heq, b₀High_apply]
    have hα : 1 - 1 / R₀ ≠ 0 := (sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)).ne'
    field_simp
    ring
  · rw [b₀High_apply] at hgt
    exact optimalVirulenceLargeM_of_gt hlow hgt

/-- `optimalVirulenceLargeM` always lies in `[0, 1 - m]`. -/
theorem optimalVirulenceLargeM_mem_Icc {R₀ m b₀ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) :
    optimalVirulenceLargeM R₀ m b₀ ∈ Set.Icc 0 (1 - m) := by
  have hm_nonneg : 0 ≤ 1 - m := sub_nonneg.mpr hm₁.le
  rcases le_or_gt b₀ (b₀Low R₀ m) with h1 | h1
  · rw [b₀Low_apply] at h1
    rw [optimalVirulenceLargeM_of_le h1]
    exact ⟨le_rfl, hm_nonneg⟩
  · rcases le_or_gt b₀ (b₀High R₀ m) with h2 | h2
    · rw [b₀Low_apply] at h1
      rw [b₀High_apply] at h2
      rw [optimalVirulenceLargeM_of_mem h1 h2]
      have hden : 0 < b₀ - m / R₀ := b₀_sub_div_pos hm₀ hR₀ h1
      refine ⟨div_nonneg (sub_nonneg.mpr h1.le) hden.le, (div_le_iff₀ hden).mpr ?_⟩
      have hid : (1 - m) * (b₀ - m / R₀) - (b₀ - m * (2 - 1 / R₀)) =
          m * (m / R₀ + 2 * (1 - 1 / R₀) - b₀) := by ring
      nlinarith
    · rw [optimalVirulenceLargeM_eq_one_sub_of_ge hm₁ hR₀ h2.le]
      exact ⟨hm_nonneg, le_rfl⟩

/-- `0 < optimalVirulenceLargeM R₀ m b₀` iff `b₀Low R₀ m < b₀`. -/
theorem optimalVirulenceLargeM_pos_iff {R₀ m b₀ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) :
    0 < optimalVirulenceLargeM R₀ m b₀ ↔ b₀Low R₀ m < b₀ := by
  constructor
  · intro hpos
    by_contra hle
    have hle' : b₀ ≤ m * (2 - 1 / R₀) := by simpa [b₀Low_apply] using hle
    rw [optimalVirulenceLargeM_of_le hle'] at hpos
    exact lt_irrefl 0 hpos
  · intro hgt
    rcases le_or_gt b₀ (b₀High R₀ m) with h2 | h2
    · rw [b₀Low_apply] at hgt
      rw [b₀High_apply] at h2
      rw [optimalVirulenceLargeM_of_mem hgt h2]
      exact div_pos (sub_pos.mpr hgt) (b₀_sub_div_pos hm₀ hR₀ hgt)
    · rw [optimalVirulenceLargeM_eq_one_sub_of_ge hm₁ hR₀ h2.le]
      exact sub_pos.mpr hm₁

/-- `optimalVirulenceLargeM R₀ m b₀ < 1 - m` iff `b₀ < b₀High R₀ m`. -/
theorem optimalVirulenceLargeM_lt_one_sub_iff {R₀ m b₀ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) :
    optimalVirulenceLargeM R₀ m b₀ < 1 - m ↔ b₀ < b₀High R₀ m := by
  constructor
  · intro hlt
    by_contra hge
    rw [optimalVirulenceLargeM_eq_one_sub_of_ge hm₁ hR₀ (not_lt.mp hge)] at hlt
    exact lt_irrefl (1 - m) hlt
  · intro hlt
    rcases le_or_gt b₀ (b₀Low R₀ m) with h1 | h1
    · rw [b₀Low_apply] at h1
      rw [optimalVirulenceLargeM_of_le h1]
      exact sub_pos.mpr hm₁
    · rw [b₀Low_apply] at h1
      rw [b₀High_apply] at hlt
      rw [optimalVirulenceLargeM_of_mem h1 hlt.le]
      have hden : 0 < b₀ - m / R₀ := b₀_sub_div_pos hm₀ hR₀ h1
      rw [div_lt_iff₀ hden]
      have hid : (1 - m) * (b₀ - m / R₀) - (b₀ - m * (2 - 1 / R₀)) =
          m * (m / R₀ + 2 * (1 - 1 / R₀) - b₀) := by ring
      nlinarith

/-- `optimalVirulenceLargeM R₀ m b₀` lies strictly in `(0, 1 - m)` iff `b₀` lies strictly
between `b₀Low R₀ m` and `b₀High R₀ m`. -/
theorem optimalVirulenceLargeM_mem_Ioo_iff {R₀ m b₀ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) :
    optimalVirulenceLargeM R₀ m b₀ ∈ Set.Ioo 0 (1 - m) ↔
      b₀Low R₀ m < b₀ ∧ b₀ < b₀High R₀ m := by
  simp only [Set.mem_Ioo, optimalVirulenceLargeM_pos_iff hm₀ hm₁ hR₀,
    optimalVirulenceLargeM_lt_one_sub_iff hm₀ hm₁ hR₀]

private lemma totalInfectedLargeM_sub_optimal_ge {R₀ m b₀ Q w : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) (hb₀ : 0 < b₀) (hQ : 0 < Q)
    (hw : w ∈ Set.Icc 0 (1 - m)) :
    m * Q * (1 - 1 / R₀) / b₀ * (m * (1 - 1 / R₀)) *
        (w / (1 - w) -
          optimalVirulenceLargeM R₀ m b₀ / (1 - optimalVirulenceLargeM R₀ m b₀)) ^ 2 ≤
      totalInfectedLargeM R₀ m (optimalVirulenceLargeM R₀ m b₀) b₀ Q -
        totalInfectedLargeM R₀ m w b₀ Q := by
  set w₀ : ℝ := optimalVirulenceLargeM R₀ m b₀
  have hw₀_mem : w₀ ∈ Set.Icc 0 (1 - m) := optimalVirulenceLargeM_mem_Icc hm₀ hm₁ hR₀
  have hw1 : w < 1 := lt_of_le_of_lt hw.2 (sub_lt_self 1 hm₀)
  have hw₀1 : w₀ < 1 := lt_of_le_of_lt hw₀_mem.2 (sub_lt_self 1 hm₀)
  set y : ℝ := w / (1 - w)
  set y₀ : ℝ := w₀ / (1 - w₀)
  set α : ℝ := 1 - 1 / R₀
  have hα : 0 < α := sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)
  have hpre : 0 < m * Q * α / b₀ := by positivity
  have hdiff : totalInfectedLargeM R₀ m w₀ b₀ Q - totalInfectedLargeM R₀ m w b₀ Q =
      m * Q * α / b₀ * (m * α * (y - y₀) ^ 2 +
        (2 * (m * α) * y₀ - (b₀ - m * (2 - 1 / R₀))) * (y - y₀)) := by
    rw [totalInfectedLargeM_eq_quad hw₀1.ne, totalInfectedLargeM_eq_quad hw1.ne]
    have hα_def : m * (2 - 1 / R₀) = m + m * α := by dsimp only [α]; ring
    rw [hα_def]
    dsimp only [α, y, y₀]
    ring
  have hlin : 0 ≤ (2 * (m * α) * y₀ - (b₀ - m * (2 - 1 / R₀))) * (y - y₀) := by
    rcases le_or_gt b₀ (b₀Low R₀ m) with h1 | h1
    · have hw₀_eq : w₀ = 0 := by
        rw [b₀Low_apply] at h1
        exact optimalVirulenceLargeM_of_le h1
      have hy₀_eq : y₀ = 0 := by simp [y₀, hw₀_eq]
      have hy_nonneg : 0 ≤ y := div_nonneg hw.1 (sub_pos.mpr hw1).le
      rw [b₀Low_apply] at h1
      rw [hy₀_eq]
      exact mul_nonneg (by linarith) (by linarith)
    · rcases le_or_gt b₀ (b₀High R₀ m) with h2 | h2
      · have hw₀_eq : w₀ = (b₀ - m * (2 - 1 / R₀)) / (b₀ - m / R₀) := by
          rw [b₀Low_apply] at h1
          rw [b₀High_apply] at h2
          exact optimalVirulenceLargeM_of_mem h1 h2
        have hden : b₀ - m / R₀ ≠ 0 := by
          rw [b₀Low_apply] at h1
          exact (b₀_sub_div_pos hm₀ hR₀ h1).ne'
        have hzero : 2 * (m * α) * y₀ - (b₀ - m * (2 - 1 / R₀)) = 0 := by
          have h2mα : 2 * (m * α) ≠ 0 := by positivity
          have hy₀_eq : y₀ = (b₀ - m * (2 - 1 / R₀)) / (2 * (m * α)) := by
            dsimp only [y₀]
            rw [hw₀_eq]
            have hid : 1 - (b₀ - m * (2 - 1 / R₀)) / (b₀ - m / R₀) =
                2 * (m * α) / (b₀ - m / R₀) := by
              rw [one_sub_div hden]
              congr 1
              dsimp only [α]
              ring
            rw [hid, div_div_div_cancel_right₀ hden]
          rw [hy₀_eq, mul_div_cancel₀ _ h2mα, sub_self]
        rw [hzero, zero_mul]
      · have hw₀_eq : w₀ = 1 - m := optimalVirulenceLargeM_eq_one_sub_of_ge hm₁ hR₀ h2.le
        have hy₀_eq : y₀ = (1 - m) / m := by dsimp only [y₀]; rw [hw₀_eq]; ring_nf
        have hcoef : 2 * (m * α) * y₀ - (b₀ - m * (2 - 1 / R₀)) < 0 := by
          rw [hy₀_eq, b₀High_apply] at *
          have heq : 2 * (m * α) * ((1 - m) / m) - (b₀ - m * (2 - 1 / R₀)) =
              m / R₀ + 2 * (1 - 1 / R₀) - b₀ := by
            dsimp only [α]
            field_simp [hm₀.ne']
            ring
          linarith
        have hy_le : y ≤ y₀ := by
          rw [hy₀_eq]
          rw [div_le_div_iff₀ (sub_pos.mpr hw1) hm₀]
          have hid : (1 - m) * (1 - w) - w * m = 1 - m - w := by ring
          linarith [hw.2]
        exact mul_nonneg_of_nonpos_of_nonpos hcoef.le (sub_nonpos.mpr hy_le)
  rw [hdiff]
  have h1 : m * Q * α / b₀ * (m * α) * (y - y₀) ^ 2 =
      m * Q * α / b₀ * (m * α * (y - y₀) ^ 2) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlin) hpre.le

/-- Global maximization on `[0, 1 - m]`: `optimalVirulenceLargeM R₀ m b₀` maximizes
`totalInfectedLargeM` over all `w ∈ [0, 1 - m]`. -/
theorem totalInfectedLargeM_le_optimal {R₀ m b₀ Q w : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) (hb₀ : 0 < b₀) (hQ : 0 < Q)
    (hw : w ∈ Set.Icc 0 (1 - m)) :
    totalInfectedLargeM R₀ m w b₀ Q ≤
      totalInfectedLargeM R₀ m (optimalVirulenceLargeM R₀ m b₀) b₀ Q := by
  have hge := totalInfectedLargeM_sub_optimal_ge hm₀ hm₁ hR₀ hb₀ hQ hw
  have hα : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)
  have hnonneg : 0 ≤ m * Q * (1 - 1 / R₀) / b₀ * (m * (1 - 1 / R₀)) *
      (w / (1 - w) -
        optimalVirulenceLargeM R₀ m b₀ / (1 - optimalVirulenceLargeM R₀ m b₀)) ^ 2 := by
    positivity
  linarith

/-- Strict uniqueness of the optimal virulence maximizer on `[0, 1 - m]`. -/
theorem totalInfectedLargeM_lt_optimal {R₀ m b₀ Q w : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) (hb₀ : 0 < b₀) (hQ : 0 < Q)
    (hw : w ∈ Set.Icc 0 (1 - m)) (hwne : w ≠ optimalVirulenceLargeM R₀ m b₀) :
    totalInfectedLargeM R₀ m w b₀ Q <
      totalInfectedLargeM R₀ m (optimalVirulenceLargeM R₀ m b₀) b₀ Q := by
  have hge := totalInfectedLargeM_sub_optimal_ge hm₀ hm₁ hR₀ hb₀ hQ hw
  have hw₀_mem := optimalVirulenceLargeM_mem_Icc (R₀ := R₀) (b₀ := b₀) hm₀ hm₁ hR₀
  have hw1 : 0 < 1 - w := sub_pos.mpr (lt_of_le_of_lt hw.2 (sub_lt_self 1 hm₀))
  have hw₀1 : 0 < 1 - optimalVirulenceLargeM R₀ m b₀ :=
    sub_pos.mpr (lt_of_le_of_lt hw₀_mem.2 (sub_lt_self 1 hm₀))
  have hy_ne : w / (1 - w) -
      optimalVirulenceLargeM R₀ m b₀ / (1 - optimalVirulenceLargeM R₀ m b₀) ≠ 0 := by
    intro heq
    have hmul : w * (1 - optimalVirulenceLargeM R₀ m b₀) =
        optimalVirulenceLargeM R₀ m b₀ * (1 - w) :=
      (div_eq_div_iff hw1.ne' hw₀1.ne').mp (sub_eq_zero.mp heq)
    exact hwne (by linarith)
  have hα : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)
  have hsq : 0 < (w / (1 - w) -
      optimalVirulenceLargeM R₀ m b₀ / (1 - optimalVirulenceLargeM R₀ m b₀)) ^ 2 :=
    sq_pos_of_ne_zero hy_ne
  have hpos : 0 < m * Q * (1 - 1 / R₀) / b₀ * (m * (1 - 1 / R₀)) *
      (w / (1 - w) -
        optimalVirulenceLargeM R₀ m b₀ / (1 - optimalVirulenceLargeM R₀ m b₀)) ^ 2 := by
    positivity
  linarith

/-- Positivity of the maximized large-`m` total infected population whenever `m < b₀`. -/
theorem totalInfectedLargeM_optimal_pos {R₀ m b₀ Q : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) (hb₀ : m < b₀) (hQ : 0 < Q) :
    0 < totalInfectedLargeM R₀ m (optimalVirulenceLargeM R₀ m b₀) b₀ Q := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (1 - m) := ⟨le_rfl, sub_nonneg.mpr hm₁.le⟩
  have h0_pos : 0 < totalInfectedLargeM R₀ m 0 b₀ Q := by
    refine (totalInfectedLargeM_pos_iff hQ hm₀ (hm₀.trans hb₀) hR₀ zero_lt_one).mpr ?_
    simpa using hb₀
  exact lt_of_lt_of_le h0_pos
    (totalInfectedLargeM_le_optimal hm₀ hm₁ hR₀ (hm₀.trans hb₀) hQ h0_mem)

/-! ### Phase Diagram in `(R₀, b₀)` and Interval Monotonicity -/

private lemma b₀_lt_b₀High_iff {R₀ m b₀ : ℝ} (hb₀ : b₀ < 2) (hR₀ : 0 < R₀) :
    b₀ < b₀High R₀ m ↔ (2 - m) / (2 - b₀) < R₀ := by
  have hden : 0 < 2 - b₀ := sub_pos.mpr hb₀
  rw [b₀High_apply, show m / R₀ + 2 * (1 - 1 / R₀) = 2 - (2 - m) / R₀ by ring]
  constructor
  · intro h
    have h1 : (2 - m) / R₀ < 2 - b₀ := by linarith
    exact (div_lt_iff₀ hden).mpr (by linarith [(div_lt_iff₀ hR₀).mp h1])
  · intro h
    have h1 : 2 - m < R₀ * (2 - b₀) := (div_lt_iff₀ hden).mp h
    have h2 : (2 - m) / R₀ < 2 - b₀ := (div_lt_iff₀ hR₀).mpr (by linarith)
    linarith

/-- When `2 ≤ b₀`, maximal virulence `w_max = 1 - m` is optimal for all `1 < R₀`. -/
theorem optimalVirulenceLargeM_eq_one_sub_of_two_le {R₀ m b₀ : ℝ}
    (hm₁ : m < 1) (hR₀ : 1 < R₀) (hb₀ : 2 ≤ b₀) :
    optimalVirulenceLargeM R₀ m b₀ = 1 - m :=
  optimalVirulenceLargeM_eq_one_sub_of_ge hm₁ hR₀
    (lt_of_lt_of_le (b₀High_lt_two (by linarith) (by linarith)) hb₀).le

/-- When `m < b₀ < 2`, the critical basic reproduction number `(2 - m) / (2 - b₀)` exceeds
`1`. -/
theorem one_lt_r0CritHigh {m b₀ : ℝ} (hb₀₁ : m < b₀) (hb₀₂ : b₀ < 2) :
    1 < (2 - m) / (2 - b₀) := by
  rw [one_lt_div (sub_pos.mpr hb₀₂)]
  linarith

/-- When `m < b₀ < 2 * m` and `m < 1`, `(2 - m) / (2 - b₀) < m / (2 * m - b₀)`. -/
theorem r0CritHigh_lt_r0CritLow {m b₀ : ℝ} (hm₁ : m < 1) (hb₀₁ : m < b₀) (hb₀₂ : b₀ < 2 * m) :
    (2 - m) / (2 - b₀) < m / (2 * m - b₀) := by
  rw [div_lt_div_iff₀ (by linarith) (sub_pos.mpr hb₀₂)]
  have hid : m * (2 - b₀) - (2 - m) * (2 * m - b₀) = 2 * (1 - m) * (b₀ - m) := by ring
  nlinarith [mul_pos (mul_pos zero_lt_two (sub_pos.mpr hm₁)) (sub_pos.mpr hb₀₁)]

/-- For `b₀ < 2` and `1 < R₀ ≤ (2 - m) / (2 - b₀)`, `optimalVirulenceLargeM R₀ m b₀ = 1 - m`. -/
theorem optimalVirulenceLargeM_eq_one_sub_of_r0_le {R₀ m b₀ : ℝ}
    (hm₁ : m < 1) (hb₀ : b₀ < 2) (hR₀₁ : 1 < R₀) (hR₀₂ : R₀ ≤ (2 - m) / (2 - b₀)) :
    optimalVirulenceLargeM R₀ m b₀ = 1 - m := by
  have hR₀pos : 0 < R₀ := by linarith
  have hmul : R₀ * (2 - b₀) ≤ 2 - m := (le_div_iff₀ (sub_pos.mpr hb₀)).mp hR₀₂
  have hhigh : b₀High R₀ m ≤ b₀ := by
    rw [b₀High_apply]
    have hdiv : (2 - m) / R₀ ≥ 2 - b₀ := (le_div_iff₀ hR₀pos).mpr (by linarith)
    linarith [show m / R₀ + 2 * (1 - 1 / R₀) = 2 - (2 - m) / R₀ by ring]
  exact optimalVirulenceLargeM_eq_one_sub_of_ge hm₁ hR₀₁ hhigh

/-- In the intermediate-birth-rate regime `2 * m ≤ b₀ < 2`, optimal virulence is strictly
interior iff `(2 - m) / (2 - b₀) < R₀`. -/
theorem optimalVirulenceLargeM_interior_iff_of_mid {R₀ m b₀ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hb₀₁ : 2 * m ≤ b₀) (hb₀₂ : b₀ < 2) (hR₀ : 1 < R₀) :
    (0 < optimalVirulenceLargeM R₀ m b₀ ∧ optimalVirulenceLargeM R₀ m b₀ < 1 - m) ↔
      (2 - m) / (2 - b₀) < R₀ := by
  have hR₀pos : 0 < R₀ := by linarith
  have hlow : b₀Low R₀ m < b₀ := lt_of_lt_of_le (b₀Low_lt_two_mul hm₀ hR₀pos) hb₀₁
  rw [optimalVirulenceLargeM_pos_iff hm₀ hm₁ hR₀,
    optimalVirulenceLargeM_lt_one_sub_iff hm₀ hm₁ hR₀, b₀_lt_b₀High_iff hb₀₂ hR₀pos]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlow, h⟩⟩

/-- In the low-birth-rate regime `b₀ < 2 * m`, optimal virulence is strictly interior iff
`(2 - m) / (2 - b₀) < R₀ < m / (2 * m - b₀)`. -/
theorem optimalVirulenceLargeM_interior_iff_of_low {R₀ m b₀ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hb₀ : b₀ < 2 * m) (hR₀ : 1 < R₀) :
    (0 < optimalVirulenceLargeM R₀ m b₀ ∧ optimalVirulenceLargeM R₀ m b₀ < 1 - m) ↔
      (2 - m) / (2 - b₀) < R₀ ∧ R₀ < m / (2 * m - b₀) := by
  have hR₀pos : 0 < R₀ := by linarith
  have hdenL : 0 < 2 * m - b₀ := sub_pos.mpr hb₀
  have hlow_iff : b₀Low R₀ m < b₀ ↔ R₀ < m / (2 * m - b₀) := by
    rw [b₀Low_apply, show m * (2 - 1 / R₀) = 2 * m - m / R₀ by ring]
    constructor
    · intro h
      have h1 : 2 * m - b₀ < m / R₀ := by linarith
      exact (lt_div_iff₀ hdenL).mpr (by linarith [(lt_div_iff₀ hR₀pos).mp h1])
    · intro h
      have h1 : R₀ * (2 * m - b₀) < m := (lt_div_iff₀ hdenL).mp h
      have h2 : 2 * m - b₀ < m / R₀ := (lt_div_iff₀ hR₀pos).mpr (by linarith)
      linarith
  rw [optimalVirulenceLargeM_pos_iff hm₀ hm₁ hR₀,
    optimalVirulenceLargeM_lt_one_sub_iff hm₀ hm₁ hR₀, hlow_iff,
    b₀_lt_b₀High_iff (by linarith) hR₀pos, and_comm]

/-- For `b₀ < 2 * m` and `m / (2 * m - b₀) ≤ R₀` (with `0 < R₀`), `optimalVirulenceLargeM`
equals `0`. -/
theorem optimalVirulenceLargeM_eq_zero_of_r0_ge {R₀ m b₀ : ℝ}
    (hb₀ : b₀ < 2 * m) (hR₀₀ : 0 < R₀) (hR₀ : m / (2 * m - b₀) ≤ R₀) :
    optimalVirulenceLargeM R₀ m b₀ = 0 := by
  have hden : 0 < 2 * m - b₀ := sub_pos.mpr hb₀
  have h1 : m ≤ R₀ * (2 * m - b₀) := (div_le_iff₀ hden).mp hR₀
  have h2 : m / R₀ ≤ 2 * m - b₀ := (div_le_iff₀ hR₀₀).mpr (by linarith)
  have hle : b₀ ≤ m * (2 - 1 / R₀) := by
    linarith [show m * (2 - 1 / R₀) = 2 * m - m / R₀ by ring]
  exact optimalVirulenceLargeM_of_le hle

/-- On `(m, 2 * m)`, the upper `R₀`-threshold `b₀ ↦ m / (2 * m - b₀)` is strictly
increasing. -/
theorem strictMonoOn_r0CritLow {m : ℝ} (hm₀ : 0 < m) :
    StrictMonoOn (fun b₀ ↦ m / (2 * m - b₀)) (Set.Ioo m (2 * m)) := by
  intro b₁ hb₁ b₂ hb₂ hb
  have hd2 : 0 < 2 * m - b₂ := sub_pos.mpr hb₂.2
  exact div_lt_div_of_pos_left hm₀ hd2 (by linarith)

/-- On `(m, 2 * m)`, the length of the intermediate-virulence `R₀`-interval
`b₀ ↦ m / (2 * m - b₀) - (2 - m) / (2 - b₀)` is strictly increasing. -/
theorem strictMonoOn_r0IntervalWidth {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    StrictMonoOn (fun b₀ ↦ m / (2 * m - b₀) - (2 - m) / (2 - b₀)) (Set.Ioo m (2 * m)) := by
  intro b₁ hb₁ b₂ hb₂ hb
  have hd1L : 0 < 2 * m - b₁ := sub_pos.mpr hb₁.2
  have hd2L : 0 < 2 * m - b₂ := sub_pos.mpr hb₂.2
  have hd1H : 0 < 2 - b₁ := by linarith [hb₁.2]
  have hd2H : 0 < 2 - b₂ := by linarith [hb₂.2]
  have hstep1 : (2 - m) * (2 * m - b₁) < m * (2 - b₁) := by
    have hid : m * (2 - b₁) - (2 - m) * (2 * m - b₁) = 2 * (1 - m) * (b₁ - m) := by ring
    linarith [mul_pos (mul_pos zero_lt_two (sub_pos.mpr hm₁)) (sub_pos.mpr hb₁.1)]
  have hstep2 : 2 * m - b₂ < 2 - b₂ := by linarith
  have hprod : (2 - m) * (2 * m - b₁) * (2 * m - b₂) < m * (2 - b₁) * (2 - b₂) :=
    (mul_lt_mul_of_pos_right hstep1 hd2L).trans
      (mul_lt_mul_of_pos_left hstep2 (by positivity))
  have hdiv : (2 - m) / ((2 - b₁) * (2 - b₂)) < m / ((2 * m - b₁) * (2 * m - b₂)) := by
    rw [div_lt_div_iff₀ (mul_pos hd1H hd2H) (mul_pos hd1L hd2L)]
    linarith
  have hmul : (2 - m) * (b₂ - b₁) / ((2 - b₁) * (2 - b₂)) <
      m * (b₂ - b₁) / ((2 * m - b₁) * (2 * m - b₂)) := by
    have hpos : 0 < b₂ - b₁ := sub_pos.mpr hb
    simpa [mul_div_assoc, div_mul_eq_mul_div] using mul_lt_mul_of_pos_right hdiv hpos
  have hdiffL : m / (2 * m - b₂) - m / (2 * m - b₁) =
      m * (b₂ - b₁) / ((2 * m - b₁) * (2 * m - b₂)) := by
    rw [div_sub_div _ _ hd2L.ne' hd1L.ne']
    congr 1 <;> ring
  have hdiffH : (2 - m) / (2 - b₂) - (2 - m) / (2 - b₁) =
      (2 - m) * (b₂ - b₁) / ((2 - b₁) * (2 - b₂)) := by
    rw [div_sub_div _ _ hd2H.ne' hd1H.ne']
    congr 1 <;> ring
  linarith

/-- As `b₀ → (2 * m)⁻`, the upper `R₀`-threshold `m / (2 * m - b₀)` diverges to `+∞`. -/
theorem tendsto_r0CritLow_nhdsLT {m : ℝ} (hm₀ : 0 < m) :
    Tendsto (fun b₀ ↦ m / (2 * m - b₀)) (𝓝[<] (2 * m)) atTop := by
  have hsub : Tendsto (fun b₀ : ℝ ↦ 2 * m - b₀) (𝓝[<] (2 * m)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun b₀ : ℝ ↦ 2 * m - b₀) (𝓝 (2 * m)) (𝓝 (2 * m - 2 * m)) :=
        continuous_const.sub continuous_id |>.continuousAt
      simpa using hc.mono_left nhdsWithin_le_nhds
    · exact eventually_of_mem self_mem_nhdsWithin fun b hb ↦ sub_pos.mpr hb
  have hinv : Tendsto (fun b₀ : ℝ ↦ (2 * m - b₀)⁻¹) (𝓝[<] (2 * m)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  simpa [div_eq_mul_inv] using hinv.const_mul_atTop hm₀

/-- On `[2 * m, 2)`, the lower `R₀`-threshold `b₀ ↦ (2 - m) / (2 - b₀)` is strictly
increasing. -/
theorem strictMonoOn_r0CritHigh {m : ℝ} (hm₁ : m < 1) :
    StrictMonoOn (fun b₀ ↦ (2 - m) / (2 - b₀)) (Set.Ico (2 * m) 2) := by
  intro b₁ _ b₂ hb₂ hb
  have hd2 : 0 < 2 - b₂ := sub_pos.mpr hb₂.2
  exact div_lt_div_of_pos_left (by linarith) hd2 (by linarith)

/-! ### Joint Non-Vacuity Witnesses -/

/-- General consistency theorem: for any valid parameter tuple `(R₀, m, b₀, Q)` with
`0 < m < 1`, `1 < R₀`, `m < b₀`, and `0 < Q`, the optimal virulence `w := optimalVirulenceLargeM`
and large-`m` prevalence `I_asy := m / (1 - w) * (1 - 1 / R₀)` yield a normalized kernel,
positive population size `endemicN > 0`, interior susceptible proportion `0 < endemicS < 1`,
positive maximized `totalInfectedLargeM`, and agreement with `totalInfected`. -/
theorem largeM_steadyState_consistent {R₀ m b₀ Q : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hR₀ : 1 < R₀) (hb₀ : m < b₀) (hQ : 0 < Q) :
    let w := optimalVirulenceLargeM R₀ m b₀
    let I_asy := m / (1 - w) * (1 - 1 / R₀)
    IsNormalizedKernel expKernel ∧
      w ∈ Set.Icc 0 (1 - m) ∧
      (0 < I_asy ∧ I_asy ≤ 1 - 1 / R₀) ∧
      0 < endemicN Q b₀ m w I_asy ∧
      (endemicS R₀ m w I_asy = 1 / R₀ ∧ 0 < endemicS R₀ m w I_asy ∧
        endemicS R₀ m w I_asy < 1) ∧
      totalInfected I_asy m w b₀ Q = totalInfectedLargeM R₀ m w b₀ Q ∧
      0 < totalInfectedLargeM R₀ m w b₀ Q ∧
      ∀ w' ∈ Set.Icc 0 (1 - m),
        totalInfectedLargeM R₀ m w' b₀ Q ≤ totalInfectedLargeM R₀ m w b₀ Q := by
  intro w I_asy
  have hw_mem : w ∈ Set.Icc 0 (1 - m) := optimalVirulenceLargeM_mem_Icc hm₀ hm₁ hR₀
  have hw1 : w < 1 := lt_of_le_of_lt hw_mem.2 (sub_lt_self 1 hm₀)
  have hR₀' : 0 < R₀ := by linarith
  have hα : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one hR₀').mpr hR₀)
  have hI_pos : 0 < I_asy := by
    dsimp only [I_asy]
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    positivity
  have hI_le : I_asy ≤ 1 - 1 / R₀ := by
    dsimp only [I_asy]
    have hm_le : m ≤ 1 - w := by linarith [hw_mem.2]
    have hfrac : m / (1 - w) ≤ 1 := (div_le_one (sub_pos.mpr hw1)).mpr hm_le
    nlinarith
  have hb₀_pos : 0 < b₀ := hm₀.trans hb₀
  have htot_pos : 0 < totalInfectedLargeM R₀ m w b₀ Q :=
    totalInfectedLargeM_optimal_pos hm₀ hm₁ hR₀ hb₀ hQ
  have hN_pos : 0 < endemicN Q b₀ m w I_asy := by
    rw [endemicN_largeM_pos_iff hQ hb₀_pos hw1]
    exact (totalInfectedLargeM_pos_iff hQ hm₀ hb₀_pos hR₀ hw1).mp htot_pos
  have hS_eq : endemicS R₀ m w I_asy = 1 / R₀ := endemicS_largeM_eq_inv hm₀ hR₀ hw1
  have hS_pos : 0 < endemicS R₀ m w I_asy := by rw [hS_eq]; positivity
  have hS_lt : endemicS R₀ m w I_asy < 1 := by
    rw [hS_eq]
    exact (div_lt_one hR₀').mpr hR₀
  refine ⟨isNormalizedKernel_expKernel, hw_mem, ⟨hI_pos, hI_le⟩, hN_pos,
    ⟨hS_eq, hS_pos, hS_lt⟩, totalInfected_eq_totalInfectedLargeM hw1.ne hb₀_pos.ne', htot_pos,
    fun w' hw' ↦ totalInfectedLargeM_le_optimal hm₀ hm₁ hR₀ hb₀_pos hQ hw'⟩

/-- Concrete joint non-vacuity witness in the low-birth-rate regime (`w_max = 0`), with
`R₀ = 2`, `m = 1 / 2`, `b₀ = 2 / 3`, and `Q = 1`. -/
theorem nonVacuity_lowBirthRegime :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 2 / 3 ∧
      (0 : ℝ) < 1) ∧
      IsNormalizedKernel expKernel ∧
      optimalVirulenceLargeM 2 (1 / 2) (2 / 3) = 0 ∧
      let I_asy := (1 / 2 : ℝ) / (1 - 0) * (1 - 1 / 2)
      0 < endemicN 1 (2 / 3) (1 / 2) 0 I_asy ∧
        0 < endemicS 2 (1 / 2) 0 I_asy ∧ endemicS 2 (1 / 2) 0 I_asy < 1 ∧
        0 < totalInfectedLargeM 2 (1 / 2) 0 (2 / 3) 1 := by
  have hopt : optimalVirulenceLargeM 2 (1 / 2) (2 / 3) = 0 :=
    optimalVirulenceLargeM_of_le (by norm_num)
  have hcons := largeM_steadyState_consistent
    (R₀ := 2) (m := 1 / 2) (b₀ := 2 / 3) (Q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hcons
  rw [hopt] at hcons
  exact ⟨by norm_num, hcons.1, hopt, hcons.2.2.2.1, hcons.2.2.2.2.1.2.1,
    hcons.2.2.2.2.1.2.2, hcons.2.2.2.2.2.2.1⟩

/-- Concrete joint non-vacuity witness in the intermediate-birth-rate regime
(`0 < w_max < 1 - m`), with `R₀ = 2`, `m = 1 / 2`, `b₀ = 1`, and `Q = 1` (`w_max = 1 / 3`). -/
theorem nonVacuity_intermediateBirthRegime :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1) ∧
      IsNormalizedKernel expKernel ∧
      optimalVirulenceLargeM 2 (1 / 2) 1 = 1 / 3 ∧
      0 < optimalVirulenceLargeM 2 (1 / 2) 1 ∧
      optimalVirulenceLargeM 2 (1 / 2) 1 < 1 - 1 / 2 ∧
      let w := optimalVirulenceLargeM 2 (1 / 2) 1
      let I_asy := (1 / 2 : ℝ) / (1 - w) * (1 - 1 / 2)
      0 < endemicN 1 1 (1 / 2) w I_asy ∧
        0 < endemicS 2 (1 / 2) w I_asy ∧ endemicS 2 (1 / 2) w I_asy < 1 ∧
        0 < totalInfectedLargeM 2 (1 / 2) w 1 1 := by
  have hopt : optimalVirulenceLargeM 2 (1 / 2) 1 = 1 / 3 := by
    rw [optimalVirulenceLargeM_of_mem (by norm_num) (by norm_num)]
    norm_num
  have hcons := largeM_steadyState_consistent
    (R₀ := 2) (m := 1 / 2) (b₀ := 1) (Q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hcons
  refine ⟨by norm_num, hcons.1, hopt, ?_, ?_, hcons.2.2.2.1, hcons.2.2.2.2.1.2.1,
    hcons.2.2.2.2.1.2.2, hcons.2.2.2.2.2.2.1⟩
  · rw [hopt]; norm_num
  · rw [hopt]; norm_num

/-- Concrete joint non-vacuity witness in the high-birth-rate regime (`w_max = 1 - m`), with
`R₀ = 2`, `m = 1 / 2`, `b₀ = 3 / 2`, and `Q = 1`. -/
theorem nonVacuity_highBirthRegime :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 3 / 2 ∧
      (0 : ℝ) < 1) ∧
      IsNormalizedKernel expKernel ∧
      optimalVirulenceLargeM 2 (1 / 2) (3 / 2) = 1 - 1 / 2 ∧
      let w := optimalVirulenceLargeM 2 (1 / 2) (3 / 2)
      let I_asy := (1 / 2 : ℝ) / (1 - w) * (1 - 1 / 2)
      0 < endemicN 1 (3 / 2) (1 / 2) w I_asy ∧
        0 < endemicS 2 (1 / 2) w I_asy ∧ endemicS 2 (1 / 2) w I_asy < 1 ∧
        0 < totalInfectedLargeM 2 (1 / 2) w (3 / 2) 1 := by
  have hopt : optimalVirulenceLargeM 2 (1 / 2) (3 / 2) = 1 - 1 / 2 :=
    optimalVirulenceLargeM_of_gt (by norm_num) (by norm_num)
  have hcons := largeM_steadyState_consistent
    (R₀ := 2) (m := 1 / 2) (b₀ := 3 / 2) (Q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hcons
  exact ⟨by norm_num, hcons.1, hopt, hcons.2.2.2.1, hcons.2.2.2.2.1.2.1,
    hcons.2.2.2.2.1.2.2, hcons.2.2.2.2.2.2.1⟩

end

end Papers.arxiv_2609_30515
