module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim,
and Yuwei Zhou, "Feasibility Determination for Subjective Probability Constraints",
arXiv:2605.27237 (v2), https://arxiv.org/abs/2605.27237. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Odds-Ratio Indifference Zones, Thresholds, and Error Allocation for Bernoulli Feasibility

This module formalizes the foundational definitions, indifference-zone classifications, slippage
thresholds, acceptable-region endpoints, nominal error-allocation rules, and random-walk barrier
heights from Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim, and Yuwei Zhou, *Feasibility
Determination for Subjective Probability Constraints* (`arXiv:2605.27237v2`).

## Main declarations

* `oddsRatioSelectionThreshold`: the Bernoulli selection odds-ratio threshold
  `θ p / (1 + (θ - 1) p)` and its bounds and odds-ratio characterization.
* `IsOddsRatioDesirable`, `IsOddsRatioUnacceptable`, `IsOddsRatioAcceptable`: cross-multiplied
  odds-ratio indifference-zone predicates on `[0, 1]` together with literal odds-ratio
  equivalences, boundary values, disjointness, and monotonicity.
* `desirableSystems`, `unacceptableSystems`, `acceptableSystems`: finite sets `D_ℓ(h)`, `U_ℓ(h)`,
  and `A_ℓ(h)` of systems and their pairwise disjoint partition of `Finset.univ`.
* `acceptableLowerBound`, `acceptableUpperBound`: the probability-space acceptable-region endpoints
  `LB` and `UB` and their characterizations of desirable, unacceptable, and acceptable
  probabilities.
* `slippageLowerThreshold`, `slippageUpperThreshold`: the threshold-space slippage functions
  `f_ℓ^L(p, θ)` and `f_ℓ^U(p, θ)`, exact slippage odds-ratio identities, monotonicity in `θ`, and
  asymmetry around `p = 1 / 2`.
* `berfSystemBetaIndep`, `berfSystemBetaCRN`, `berfConstraintBetaSplit`,
  `berfEffectiveThresholdTotal`, `berfConstraintBetaEffective`: per-system and per-constraint
  nominal error allocations `β` and `β_ℓ`, Bernoulli-inequality comparison between CRN and
  independent sampling, and coincidence of the two constraint-allocation rules when every
  constraint tests more than one threshold.
* `berfBarrierHeight`, `LastBoundUpdate`, `MPBHeuristicMode`: the minimal positive integer
  barrier height `H_ℓ ≥ 1` satisfying `1 / (1 + θ ^ H_ℓ) ≤ β_ℓ` (with integer minimality when
  `β_ℓ < 1 / 2`, antitone monotonicity, and numerical benchmarks), the running-envelope `LAST`
  update tag, and the later-pass multi-pass heuristic mode tag.

## Source correspondence

Anchored to `BRFRecycleFeasibility_arXiv2.tex` (`arXiv:2605.27237v2`):

* Section 2.2 (odds-ratio IZ selection threshold): `oddsRatioSelectionThreshold`,
  `oddsRatioSelectionThreshold_def`, `oddsRatioSelectionThreshold_nonneg`,
  `le_oddsRatioSelectionThreshold`, `oddsRatioSelectionThreshold_lt_one`,
  `oddsRatioSelectionThreshold_le_iff_odds_ratio`.
* Section 2.2 (desirable, unacceptable, and acceptable system sets `D_ℓ`, `U_ℓ`, `A_ℓ`):
  `IsOddsRatioDesirable`, `IsOddsRatioUnacceptable`, `IsOddsRatioAcceptable`,
  `isOddsRatioDesirable_iff_ratio`, `isOddsRatioDesirable_iff_odds_ratio`,
  `isOddsRatioUnacceptable_iff_ratio`, `isOddsRatioUnacceptable_iff_odds_ratio`,
  `isOddsRatioDesirable_zero`, `isOddsRatioUnacceptable_one`,
  `not_isOddsRatioDesirable_and_unacceptable`, `IsOddsRatioDesirable.mono_threshold`,
  `IsOddsRatioUnacceptable.anti_threshold`, `IsOddsRatioDesirable.anti_prob`,
  `IsOddsRatioUnacceptable.mono_prob`, `desirableSystems`, `unacceptableSystems`,
  `acceptableSystems`, `disjoint_desirableSystems_unacceptableSystems`,
  `desirableSystems_union_unacceptableSystems_union_acceptableSystems`.
* Section 5.2.1 (acceptable probability region `LB` and `UB`): `acceptableLowerBound`,
  `acceptableUpperBound`, `isOddsRatioDesirable_iff_le_acceptableLowerBound`,
  `isOddsRatioUnacceptable_iff_acceptableUpperBound_le`, `isOddsRatioAcceptable_iff_mem_Ioo`.
* Section 4.1 (Equations (8)–(9), Remark 3) and Section 5.3.1:
  `slippageLowerThreshold`, `slippageUpperThreshold`,
  `slippageLowerThreshold_eq_acceptableLowerBound`,
  `slippageUpperThreshold_eq_acceptableUpperBound`, `slippageUpperThreshold_odds_ratio`,
  `slippageLowerThreshold_odds_ratio`, `isOddsRatioUnacceptable_iff_le_slippageLowerThreshold`,
  `isOddsRatioDesirable_iff_slippageUpperThreshold_le`,
  `isOddsRatioAcceptable_iff_mem_slippage_Ioo`, `slippageLowerThreshold_strictAnti_theta`,
  `slippageUpperThreshold_strictMono_theta`, `slippageLowerThreshold_anti_theta`,
  `slippageUpperThreshold_mono_theta`, `sub_slippageLowerThreshold_lt_of_lt_half`,
  `slippageUpperThreshold_sub_lt_of_half_lt`, `sub_slippageLowerThreshold_half_eq`,
  `slippageLowerThreshold_benchmark`, `slippageUpperThreshold_benchmark`.
* Section 3.1–3.2 (Equations (1)–(3), Algorithms 1–4) and Section 5.1 (Table 1):
  `berfSystemBetaIndep`, `berfSystemBetaCRN`, `one_sub_berfSystemBetaIndep_pow`,
  `mul_berfSystemBetaCRN`, `berfSystemBetaCRN_eq_berfSystemBetaIndep_one`,
  `berfSystemBetaCRN_le_berfSystemBetaIndep`, `berfConstraintBetaSplit`,
  `berfEffectiveThresholdTotal`, `berfConstraintBetaEffective`,
  `berfEffectiveThresholdTotal_le_two_mul`, `berfConstraintBetaSplit_eq_effective_of_all_gt_one`,
  `exists_berfBarrierHeight`, `berfBarrierHeight`, `berfBarrierHeight_pos`,
  `one_le_berfBarrierHeight`, `one_div_one_add_pow_berfBarrierHeight_le`,
  `one_sub_le_pow_berfBarrierHeight_div`, `berfBarrierHeight_le_of_pos`,
  `berfBarrierHeight_lt_iff`, `berfBarrierHeight_le_int_of_lt_half`, `berfBarrierHeight_anti_beta`,
  `berfBarrierHeight_anti_theta`, `berfBarrierHeight_six_fifths_one_twentieth`,
  `berfBarrierHeight_three_halves_one_twentieth`, `LastBoundUpdate`, `MPBHeuristicMode`.
-/

public section

namespace Papers.arxiv_2605_27237

/-! ### 1. Odds-ratio selection threshold -/

/-- The Bernoulli selection odds-ratio threshold `θ p / (1 + (θ - 1) p)`, representing the smallest
success probability `p_k` whose odds relative to `p` are at least `θ`. -/
noncomputable def oddsRatioSelectionThreshold (p θ : ℝ) : ℝ := θ * p / (1 + (θ - 1) * p)

/-- Explicit formula for `oddsRatioSelectionThreshold`. -/
theorem oddsRatioSelectionThreshold_def (p θ : ℝ) :
    oddsRatioSelectionThreshold p θ = θ * p / (1 + (θ - 1) * p) := by rfl

private lemma oddsRatioSelectionThreshold_denom_pos {p θ : ℝ} (hp : 0 ≤ p) (hθ : 1 ≤ θ) :
    0 < 1 + (θ - 1) * p := by
  have : 0 ≤ (θ - 1) * p := mul_nonneg (sub_nonneg.mpr hθ) hp
  linarith

/-- For `0 ≤ p` and `1 < θ`, the odds-ratio selection threshold is nonnegative. -/
theorem oddsRatioSelectionThreshold_nonneg {p θ : ℝ} (hp : 0 ≤ p) (hθ : 1 < θ) :
    0 ≤ oddsRatioSelectionThreshold p θ :=
  div_nonneg (mul_nonneg (by linarith) hp) (oddsRatioSelectionThreshold_denom_pos hp hθ.le).le

/-- For `p ∈ [0, 1]` and `1 ≤ θ`, the odds-ratio selection threshold is at least `p`. -/
theorem le_oddsRatioSelectionThreshold {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 1 ≤ θ) :
    p ≤ oddsRatioSelectionThreshold p θ := by
  rw [oddsRatioSelectionThreshold_def, le_div_iff₀ (oddsRatioSelectionThreshold_denom_pos hp0 hθ)]
  have : 0 ≤ (θ - 1) * p * (1 - p) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ) hp0) (sub_nonneg.mpr hp1)
  nlinarith

/-- For `0 ≤ p < 1` and `1 < θ`, the odds-ratio selection threshold is strictly less than `1`. -/
theorem oddsRatioSelectionThreshold_lt_one {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hθ : 1 < θ) :
    oddsRatioSelectionThreshold p θ < 1 := by
  rw [oddsRatioSelectionThreshold_def,
    div_lt_iff₀ (oddsRatioSelectionThreshold_denom_pos hp0 hθ.le)]
  linarith

/-- For `0 < p < 1`, `p_k < 1`, and `1 < θ`, the odds ratio `(p_k / (1 - p_k)) / (p / (1 - p))`
is at least `θ` if and only if `oddsRatioSelectionThreshold p θ ≤ p_k`. -/
theorem oddsRatioSelectionThreshold_le_iff_odds_ratio {p p_k θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hpk1 : p_k < 1) (hθ : 1 < θ) :
    θ ≤ (p_k / (1 - p_k)) / (p / (1 - p)) ↔ oddsRatioSelectionThreshold p θ ≤ p_k := by
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hpk1' : 0 < 1 - p_k := sub_pos.mpr hpk1
  rw [oddsRatioSelectionThreshold_def, le_div_iff₀ (div_pos hp0 hp1'), le_div_iff₀ hpk1',
    div_le_iff₀ (oddsRatioSelectionThreshold_denom_pos hp0.le hθ.le)]
  have hrel : θ * (p / (1 - p)) * (1 - p_k) * (1 - p) = θ * p * (1 - p_k) := by
    field_simp [hp1'.ne']
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h hp1'.le
    rw [hrel] at hmul; linarith
  · intro h
    refine le_of_mul_le_mul_right ?_ hp1'
    rw [hrel]; linarith

/-! ### 2. Desirable, unacceptable, and acceptable classifications & system sets -/

/-- Cross-multiplied desirability predicate for probability `p`, threshold `h`, and odds-ratio
indifference-zone parameter `θ`: `θ p (1 - h) ≤ (1 - p) h`, extending the odds-ratio condition
`((1 - p) h) / (p (1 - h)) ≥ θ` cleanly to boundary probabilities `p ∈ {0, 1}`. -/
def IsOddsRatioDesirable (p h θ : ℝ) : Prop := θ * p * (1 - h) ≤ (1 - p) * h

/-- Cross-multiplied unacceptability predicate for probability `p`, threshold `h`, and odds-ratio
indifference-zone parameter `θ`: `θ (1 - p) h ≤ p (1 - h)`, extending the odds-ratio condition
`(p (1 - h)) / ((1 - p) h) ≥ θ` cleanly to boundary probabilities `p ∈ {0, 1}`. -/
def IsOddsRatioUnacceptable (p h θ : ℝ) : Prop := θ * (1 - p) * h ≤ p * (1 - h)

/-- Acceptability predicate for probability `p`, threshold `h`, and odds-ratio indifference-zone
parameter `θ`: neither desirable nor unacceptable. -/
def IsOddsRatioAcceptable (p h θ : ℝ) : Prop :=
  ¬ IsOddsRatioDesirable p h θ ∧ ¬ IsOddsRatioUnacceptable p h θ

theorem isOddsRatioDesirable_def (p h θ : ℝ) :
    IsOddsRatioDesirable p h θ = (θ * p * (1 - h) ≤ (1 - p) * h) := by rfl

theorem isOddsRatioUnacceptable_def (p h θ : ℝ) :
    IsOddsRatioUnacceptable p h θ = (θ * (1 - p) * h ≤ p * (1 - h)) := by rfl

theorem isOddsRatioAcceptable_def (p h θ : ℝ) :
    IsOddsRatioAcceptable p h θ =
      (¬ IsOddsRatioDesirable p h θ ∧ ¬ IsOddsRatioUnacceptable p h θ) := by rfl

@[simp, grind =] theorem isOddsRatioDesirable_iff (p h θ : ℝ) :
    IsOddsRatioDesirable p h θ ↔ θ * p * (1 - h) ≤ (1 - p) * h := Iff.rfl

@[simp, grind =] theorem isOddsRatioUnacceptable_iff (p h θ : ℝ) :
    IsOddsRatioUnacceptable p h θ ↔ θ * (1 - p) * h ≤ p * (1 - h) := Iff.rfl

@[simp, grind =] theorem isOddsRatioAcceptable_iff (p h θ : ℝ) :
    IsOddsRatioAcceptable p h θ ↔
      ¬ IsOddsRatioDesirable p h θ ∧ ¬ IsOddsRatioUnacceptable p h θ := Iff.rfl

/-- For `0 < p` and `h < 1`, desirability is equivalent to the literal ratio inequality
`θ ≤ ((1 - p) * h) / (p * (1 - h))`. -/
theorem isOddsRatioDesirable_iff_ratio {p h θ : ℝ} (hp : 0 < p) (hh : h < 1) :
    IsOddsRatioDesirable p h θ ↔ θ ≤ ((1 - p) * h) / (p * (1 - h)) := by
  rw [isOddsRatioDesirable_iff, le_div_iff₀ (mul_pos hp (sub_pos.mpr hh)), mul_assoc]

/-- For `0 < p < 1` and `h < 1`, desirability is equivalent to the nested odds-ratio inequality
`θ ≤ (h / (1 - h)) / (p / (1 - p))`. -/
theorem isOddsRatioDesirable_iff_odds_ratio {p h θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hh : h < 1) :
    IsOddsRatioDesirable p h θ ↔ θ ≤ (h / (1 - h)) / (p / (1 - p)) := by
  rw [isOddsRatioDesirable_iff_ratio hp0 hh]
  have heq : ((1 - p) * h) / (p * (1 - h)) = (h / (1 - h)) / (p / (1 - p)) := by
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne', (sub_pos.mpr hh).ne']
  rw [heq]

/-- For `p < 1` and `0 < h`, unacceptability is equivalent to the literal ratio inequality
`θ ≤ (p * (1 - h)) / ((1 - p) * h)`. -/
theorem isOddsRatioUnacceptable_iff_ratio {p h θ : ℝ} (hp : p < 1) (hh : 0 < h) :
    IsOddsRatioUnacceptable p h θ ↔ θ ≤ (p * (1 - h)) / ((1 - p) * h) := by
  rw [isOddsRatioUnacceptable_iff, le_div_iff₀ (mul_pos (sub_pos.mpr hp) hh), mul_assoc]

/-- For `p < 1` and `0 < h < 1`, unacceptability is equivalent to the nested odds-ratio inequality
`θ ≤ (p / (1 - p)) / (h / (1 - h))`. -/
theorem isOddsRatioUnacceptable_iff_odds_ratio {p h θ : ℝ}
    (hp1 : p < 1) (hh0 : 0 < h) (hh1 : h < 1) :
    IsOddsRatioUnacceptable p h θ ↔ θ ≤ (p / (1 - p)) / (h / (1 - h)) := by
  rw [isOddsRatioUnacceptable_iff_ratio hp1 hh0]
  have heq : (p * (1 - h)) / ((1 - p) * h) = (p / (1 - p)) / (h / (1 - h)) := by
    field_simp [(sub_pos.mpr hp1).ne', hh0.ne', (sub_pos.mpr hh1).ne']
  rw [heq]

/-- Boundary probability `p = 0` is desirable for every threshold `0 ≤ h` and parameter `θ`. -/
theorem isOddsRatioDesirable_zero {h : ℝ} (hh : 0 ≤ h) (θ : ℝ) : IsOddsRatioDesirable 0 h θ := by
  simpa [IsOddsRatioDesirable] using hh

/-- Boundary probability `p = 0` is not unacceptable whenever `0 < h` and `0 < θ`. -/
theorem not_isOddsRatioUnacceptable_zero {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ) :
    ¬ IsOddsRatioUnacceptable 0 h θ := by
  rw [isOddsRatioUnacceptable_iff]; have : 0 < θ * (1 - 0) * h := by positivity
  linarith

/-- Boundary probability `p = 1` is unacceptable for every threshold `h ≤ 1` and parameter `θ`. -/
theorem isOddsRatioUnacceptable_one {h : ℝ} (hh : h ≤ 1) (θ : ℝ) :
    IsOddsRatioUnacceptable 1 h θ := by simp [IsOddsRatioUnacceptable, hh]

/-- Boundary probability `p = 1` is not desirable whenever `h < 1` and `0 < θ`. -/
theorem not_isOddsRatioDesirable_one {h θ : ℝ} (hh : h < 1) (hθ : 0 < θ) :
    ¬ IsOddsRatioDesirable 1 h θ := by
  rw [isOddsRatioDesirable_iff]
  have : 0 < θ * 1 * (1 - h) := mul_pos (by linarith) (sub_pos.mpr hh)
  linarith

/-- For `p ∈ [0, 1]`, `0 < h < 1`, and `1 < θ`, no probability is simultaneously desirable and
unacceptable. -/
theorem not_isOddsRatioDesirable_and_unacceptable {p h θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    ¬ (IsOddsRatioDesirable p h θ ∧ IsOddsRatioUnacceptable p h θ) := by
  rintro ⟨hd, hu⟩
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · exact not_isOddsRatioUnacceptable_zero hh0 (by linarith) hu
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · exact not_isOddsRatioDesirable_one hh1 (by linarith) hd
    · rw [isOddsRatioDesirable_iff] at hd; rw [isOddsRatioUnacceptable_iff] at hu
      have hb : 0 < (1 - p) * h := mul_pos (sub_pos.mpr hp1') hh0
      have h1 : θ * (θ * (1 - p) * h) ≤ θ * (p * (1 - h)) :=
        mul_le_mul_of_nonneg_left hu (by linarith)
      have hθsq : 1 < θ * θ := by nlinarith
      linarith [mul_lt_mul_of_pos_right hθsq hb]

/-- Desirability is monotone increasing in the threshold `h` for `p ∈ [0, 1]` and `0 ≤ θ`. -/
theorem IsOddsRatioDesirable.mono_threshold {p h₁ h₂ θ : ℝ}
    (hd : IsOddsRatioDesirable p h₁ θ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 ≤ θ) (hh : h₁ ≤ h₂) :
    IsOddsRatioDesirable p h₂ θ := by
  rw [isOddsRatioDesirable_iff] at hd ⊢
  have hlhs := mul_le_mul_of_nonneg_left (show 1 - h₂ ≤ 1 - h₁ by linarith) (mul_nonneg hθ hp0)
  have hrhs := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hp1)
  linarith

/-- Unacceptability is antitone in the threshold `h` for `p ∈ [0, 1]` and `0 ≤ θ`. -/
theorem IsOddsRatioUnacceptable.anti_threshold {p h₁ h₂ θ : ℝ}
    (hu : IsOddsRatioUnacceptable p h₂ θ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 ≤ θ) (hh : h₁ ≤ h₂) :
    IsOddsRatioUnacceptable p h₁ θ := by
  rw [isOddsRatioUnacceptable_iff] at hu ⊢
  have hlhs := mul_le_mul_of_nonneg_left hh (mul_nonneg hθ (sub_nonneg.mpr hp1))
  have hrhs := mul_le_mul_of_nonneg_left (show 1 - h₂ ≤ 1 - h₁ by linarith) hp0
  linarith

/-- Desirability is antitone in the probability `p` for `h ∈ [0, 1]` and `0 ≤ θ`. -/
theorem IsOddsRatioDesirable.anti_prob {p₁ p₂ h θ : ℝ}
    (hd : IsOddsRatioDesirable p₂ h θ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 ≤ θ) (hp : p₁ ≤ p₂) :
    IsOddsRatioDesirable p₁ h θ := by
  rw [isOddsRatioDesirable_iff] at hd ⊢
  have hlhs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hθ) (sub_nonneg.mpr hh1)
  have hrhs := mul_le_mul_of_nonneg_right (show 1 - p₂ ≤ 1 - p₁ by linarith) hh0
  linarith

/-- Unacceptability is monotone increasing in the probability `p` for `h ∈ [0, 1]` and `0 ≤ θ`. -/
theorem IsOddsRatioUnacceptable.mono_prob {p₁ p₂ h θ : ℝ}
    (hu : IsOddsRatioUnacceptable p₁ h θ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 ≤ θ) (hp : p₁ ≤ p₂) :
    IsOddsRatioUnacceptable p₂ h θ := by
  rw [isOddsRatioUnacceptable_iff] at hu ⊢
  have hlhs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1 - p₂ ≤ 1 - p₁ by linarith) hθ) hh0
  have hrhs := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hh1)
  linarith

/-- The finite set `D_ℓ(h)` of systems `i : Fin k` that are desirable at threshold `h` with
odds-ratio indifference-zone parameter `θ`. -/
noncomputable def desirableSystems {k : ℕ} (p : Fin k → ℝ) (θ h : ℝ) : Finset (Fin k) := by
  classical exact Finset.univ.filter fun i ↦ IsOddsRatioDesirable (p i) h θ

/-- The finite set `U_ℓ(h)` of systems `i : Fin k` that are unacceptable at threshold `h` with
odds-ratio indifference-zone parameter `θ`. -/
noncomputable def unacceptableSystems {k : ℕ} (p : Fin k → ℝ) (θ h : ℝ) : Finset (Fin k) := by
  classical exact Finset.univ.filter fun i ↦ IsOddsRatioUnacceptable (p i) h θ

/-- The finite set `A_ℓ(h)` of systems `i : Fin k` that are acceptable at threshold `h` with
odds-ratio indifference-zone parameter `θ`, defined as the complement of
`desirableSystems p θ h ∪ unacceptableSystems p θ h`. -/
noncomputable def acceptableSystems {k : ℕ} (p : Fin k → ℝ) (θ h : ℝ) : Finset (Fin k) :=
  Finset.univ \ (desirableSystems p θ h ∪ unacceptableSystems p θ h)

theorem acceptableSystems_def {k : ℕ} (p : Fin k → ℝ) (θ h : ℝ) :
    acceptableSystems p θ h =
      Finset.univ \ (desirableSystems p θ h ∪ unacceptableSystems p θ h) := by rfl

@[simp, grind =] theorem mem_desirableSystems_iff {k : ℕ} {p : Fin k → ℝ} {θ h : ℝ} {i : Fin k} :
    i ∈ desirableSystems p θ h ↔ IsOddsRatioDesirable (p i) h θ := by
  classical simp [desirableSystems]

@[simp, grind =] theorem mem_unacceptableSystems_iff {k : ℕ} {p : Fin k → ℝ} {θ h : ℝ} {i : Fin k} :
    i ∈ unacceptableSystems p θ h ↔ IsOddsRatioUnacceptable (p i) h θ := by
  classical simp [unacceptableSystems]

@[simp, grind =] theorem mem_acceptableSystems_iff {k : ℕ} {p : Fin k → ℝ} {θ h : ℝ} {i : Fin k} :
    i ∈ acceptableSystems p θ h ↔ IsOddsRatioAcceptable (p i) h θ := by
  simp only [acceptableSystems, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
    mem_desirableSystems_iff, mem_unacceptableSystems_iff, true_and, not_or,
    isOddsRatioAcceptable_iff]

/-- When all system probabilities lie in `[0, 1]`, `0 < h < 1`, and `1 < θ`, the desirable and
unacceptable system sets are disjoint. -/
theorem disjoint_desirableSystems_unacceptableSystems {k : ℕ} {p : Fin k → ℝ} {θ h : ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    Disjoint (desirableSystems p θ h) (unacceptableSystems p θ h) :=
  Finset.disjoint_left.mpr fun i hd hu ↦ not_isOddsRatioDesirable_and_unacceptable
    (hp i).1 (hp i).2 hh0 hh1 hθ ⟨mem_desirableSystems_iff.mp hd, mem_unacceptableSystems_iff.mp hu⟩

/-- The desirable and acceptable system sets are disjoint. -/
theorem disjoint_desirableSystems_acceptableSystems {k : ℕ} (p : Fin k → ℝ) (θ h : ℝ) :
    Disjoint (desirableSystems p θ h) (acceptableSystems p θ h) :=
  Finset.disjoint_left.mpr fun _ hd ha ↦
    ((isOddsRatioAcceptable_iff _ _ _).mp (mem_acceptableSystems_iff.mp ha)).1
      (mem_desirableSystems_iff.mp hd)

/-- The unacceptable and acceptable system sets are disjoint. -/
theorem disjoint_unacceptableSystems_acceptableSystems {k : ℕ} (p : Fin k → ℝ) (θ h : ℝ) :
    Disjoint (unacceptableSystems p θ h) (acceptableSystems p θ h) :=
  Finset.disjoint_left.mpr fun _ hu ha ↦
    ((isOddsRatioAcceptable_iff _ _ _).mp (mem_acceptableSystems_iff.mp ha)).2
      (mem_unacceptableSystems_iff.mp hu)

/-- The desirable, unacceptable, and acceptable system sets cover `Finset.univ`. -/
theorem desirableSystems_union_unacceptableSystems_union_acceptableSystems
    {k : ℕ} (p : Fin k → ℝ) (θ h : ℝ) :
    desirableSystems p θ h ∪ unacceptableSystems p θ h ∪ acceptableSystems p θ h = Finset.univ := by
  ext i
  simp only [acceptableSystems, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
    iff_true]
  exact em _

/-! ### 3. Acceptable-region probability endpoints `LB` and `UB` -/

/-- Lower endpoint `LB = h / (h + θ (1 - h))` of the acceptable probability interval at threshold
`h` and odds-ratio parameter `θ`, equal to the largest desirable probability. -/
noncomputable def acceptableLowerBound (h θ : ℝ) : ℝ := h / (h + θ * (1 - h))

/-- Upper endpoint `UB = (θ h) / (h (θ - 1) + 1)` of the acceptable probability interval at
threshold `h` and odds-ratio parameter `θ`, equal to the smallest unacceptable probability. -/
noncomputable def acceptableUpperBound (h θ : ℝ) : ℝ := (θ * h) / (h * (θ - 1) + 1)

theorem acceptableLowerBound_def (h θ : ℝ) :
    acceptableLowerBound h θ = h / (h + θ * (1 - h)) := by rfl

theorem acceptableUpperBound_def (h θ : ℝ) :
    acceptableUpperBound h θ = (θ * h) / (h * (θ - 1) + 1) := by rfl

private lemma acceptableLowerBound_denom_pos {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 0 < θ) :
    0 < h + θ * (1 - h) := by have := mul_pos hθ (sub_pos.mpr hh1); linarith

private lemma acceptableUpperBound_denom_pos {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 0 < θ) :
    0 < h * (θ - 1) + 1 := by have := mul_pos hθ hh0; linarith

@[simp, grind =] theorem acceptableLowerBound_zero_left (θ : ℝ) : acceptableLowerBound 0 θ = 0 := by
  simp [acceptableLowerBound]

@[simp, grind =] theorem acceptableUpperBound_zero_left (θ : ℝ) : acceptableUpperBound 0 θ = 0 := by
  simp [acceptableUpperBound]

@[simp, grind =] theorem acceptableLowerBound_one_left (θ : ℝ) : acceptableLowerBound 1 θ = 1 := by
  simp [acceptableLowerBound]

/-- At threshold `h = 1`, `acceptableUpperBound 1 θ = 1` whenever `θ ≠ 0`. -/
theorem acceptableUpperBound_one_left {θ : ℝ} (hθ : θ ≠ 0) : acceptableUpperBound 1 θ = 1 := by
  rw [acceptableUpperBound_def]
  have hden : (1 : ℝ) * (θ - 1) + 1 = θ := by ring
  rw [hden, mul_one, div_self hθ]

@[simp, grind =] theorem acceptableLowerBound_one_right (h : ℝ) : acceptableLowerBound h 1 = h := by
  rw [acceptableLowerBound_def]; ring

@[simp, grind =] theorem acceptableUpperBound_one_right (h : ℝ) : acceptableUpperBound h 1 = h := by
  rw [acceptableUpperBound_def]; ring

/-- For `0 < h < 1` and `1 < θ`, `0 < acceptableLowerBound h θ`. -/
theorem acceptableLowerBound_pos {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    0 < acceptableLowerBound h θ :=
  div_pos hh0 (acceptableLowerBound_denom_pos hh0 hh1 (by linarith))

/-- For `0 < h < 1` and `1 < θ`, `acceptableLowerBound h θ < h`. -/
theorem acceptableLowerBound_lt_self {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    acceptableLowerBound h θ < h := by
  rw [acceptableLowerBound_def, div_lt_iff₀ (acceptableLowerBound_denom_pos hh0 hh1 (by linarith))]
  have : 0 < h * (1 - h) * (θ - 1) := mul_pos (mul_pos hh0 (sub_pos.mpr hh1)) (sub_pos.mpr hθ)
  nlinarith

/-- For `0 < h < 1` and `1 < θ`, `h < acceptableUpperBound h θ`. -/
theorem lt_acceptableUpperBound {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    h < acceptableUpperBound h θ := by
  rw [acceptableUpperBound_def, lt_div_iff₀ (acceptableUpperBound_denom_pos hh0 hh1 (by linarith))]
  have : 0 < h * (1 - h) * (θ - 1) := mul_pos (mul_pos hh0 (sub_pos.mpr hh1)) (sub_pos.mpr hθ)
  nlinarith

/-- For `0 < h < 1` and `1 < θ`, `acceptableUpperBound h θ < 1`. -/
theorem acceptableUpperBound_lt_one {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    acceptableUpperBound h θ < 1 := by
  rw [acceptableUpperBound_def, div_lt_iff₀ (acceptableUpperBound_denom_pos hh0 hh1 (by linarith))]
  linarith

/-- For `0 < h < 1` and `0 < θ`, probability `p` is desirable if and only if
`p ≤ acceptableLowerBound h θ`. -/
theorem isOddsRatioDesirable_iff_le_acceptableLowerBound {p h θ : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hθ : 0 < θ) :
    IsOddsRatioDesirable p h θ ↔ p ≤ acceptableLowerBound h θ := by
  rw [isOddsRatioDesirable_iff, acceptableLowerBound_def,
    le_div_iff₀ (acceptableLowerBound_denom_pos hh0 hh1 hθ)]
  constructor <;> intro <;> linarith

/-- For `0 < h < 1` and `0 < θ`, probability `p` is unacceptable if and only if
`acceptableUpperBound h θ ≤ p`. -/
theorem isOddsRatioUnacceptable_iff_acceptableUpperBound_le {p h θ : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hθ : 0 < θ) :
    IsOddsRatioUnacceptable p h θ ↔ acceptableUpperBound h θ ≤ p := by
  rw [isOddsRatioUnacceptable_iff, acceptableUpperBound_def,
    div_le_iff₀ (acceptableUpperBound_denom_pos hh0 hh1 hθ)]
  constructor <;> intro <;> linarith

/-- For `0 < h < 1` and `0 < θ`, probability `p` is acceptable if and only if
`acceptableLowerBound h θ < p ∧ p < acceptableUpperBound h θ`. -/
theorem isOddsRatioAcceptable_iff_mem_Ioo {p h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 0 < θ) :
    IsOddsRatioAcceptable p h θ ↔ acceptableLowerBound h θ < p ∧ p < acceptableUpperBound h θ := by
  rw [isOddsRatioAcceptable_iff, isOddsRatioDesirable_iff_le_acceptableLowerBound hh0 hh1 hθ,
    isOddsRatioUnacceptable_iff_acceptableUpperBound_le hh0 hh1 hθ, not_le, not_le]

/-! ### 4. Slippage-configuration thresholds `f^L` and `f^U` -/

/-- Lower slippage-configuration threshold `f_ℓ^L(p, θ) = p / (p + (1 - p) θ)`, outputting the
largest threshold `h` with respect to which probability `p` is unacceptable. -/
noncomputable def slippageLowerThreshold (p θ : ℝ) : ℝ := p / (p + (1 - p) * θ)

/-- Upper slippage-configuration threshold `f_ℓ^U(p, θ) = (p θ) / (p (θ - 1) + 1)`, outputting the
smallest threshold `h` with respect to which probability `p` is desirable. -/
noncomputable def slippageUpperThreshold (p θ : ℝ) : ℝ := (p * θ) / (p * (θ - 1) + 1)

theorem slippageLowerThreshold_def (p θ : ℝ) :
    slippageLowerThreshold p θ = p / (p + (1 - p) * θ) := by rfl

theorem slippageUpperThreshold_def (p θ : ℝ) :
    slippageUpperThreshold p θ = (p * θ) / (p * (θ - 1) + 1) := by rfl

/-- The lower slippage threshold `f_ℓ^L(p, θ)` has the same algebraic form as
`acceptableLowerBound p θ`. -/
theorem slippageLowerThreshold_eq_acceptableLowerBound (p θ : ℝ) :
    slippageLowerThreshold p θ = acceptableLowerBound p θ := by
  rw [slippageLowerThreshold_def, acceptableLowerBound_def]; congr 1; ring

/-- The upper slippage threshold `f_ℓ^U(p, θ)` has the same algebraic form as
`acceptableUpperBound p θ`. -/
theorem slippageUpperThreshold_eq_acceptableUpperBound (p θ : ℝ) :
    slippageUpperThreshold p θ = acceptableUpperBound p θ := by
  rw [slippageUpperThreshold_def, acceptableUpperBound_def]; congr 1; ring

private lemma slippageLowerThreshold_denom_pos {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    0 < p + (1 - p) * θ := by have := mul_pos (sub_pos.mpr hp1) hθ; linarith

private lemma slippageUpperThreshold_denom_pos {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    0 < p * (θ - 1) + 1 := by have := mul_pos hp0 hθ; linarith

@[simp, grind =] theorem slippageLowerThreshold_one_right (p : ℝ) :
    slippageLowerThreshold p 1 = p := by
  rw [slippageLowerThreshold_eq_acceptableLowerBound, acceptableLowerBound_one_right]

@[simp, grind =] theorem slippageUpperThreshold_one_right (p : ℝ) :
    slippageUpperThreshold p 1 = p := by
  rw [slippageUpperThreshold_eq_acceptableUpperBound, acceptableUpperBound_one_right]

@[simp, grind =] theorem slippageLowerThreshold_zero_left (θ : ℝ) :
    slippageLowerThreshold 0 θ = 0 := by simp [slippageLowerThreshold]

@[simp, grind =] theorem slippageUpperThreshold_zero_left (θ : ℝ) :
    slippageUpperThreshold 0 θ = 0 := by simp [slippageUpperThreshold]

@[simp, grind =] theorem slippageLowerThreshold_one_left (θ : ℝ) :
    slippageLowerThreshold 1 θ = 1 := by simp [slippageLowerThreshold]

/-- At probability `p = 1`, `slippageUpperThreshold 1 θ = 1` whenever `θ ≠ 0`. -/
theorem slippageUpperThreshold_one_left {θ : ℝ} (hθ : θ ≠ 0) : slippageUpperThreshold 1 θ = 1 := by
  rw [slippageUpperThreshold_eq_acceptableUpperBound, acceptableUpperBound_one_left hθ]

/-- For `0 < p < 1` and `1 < θ`, `0 < slippageLowerThreshold p θ`. -/
theorem slippageLowerThreshold_pos {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) :
    0 < slippageLowerThreshold p θ :=
  slippageLowerThreshold_eq_acceptableLowerBound p θ ▸ acceptableLowerBound_pos hp0 hp1 hθ

/-- For `0 < p < 1` and `1 < θ`, `slippageLowerThreshold p θ < p`. -/
theorem slippageLowerThreshold_lt_self {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) :
    slippageLowerThreshold p θ < p :=
  slippageLowerThreshold_eq_acceptableLowerBound p θ ▸ acceptableLowerBound_lt_self hp0 hp1 hθ

/-- For `0 < p < 1` and `1 < θ`, `p < slippageUpperThreshold p θ`. -/
theorem lt_slippageUpperThreshold {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) :
    p < slippageUpperThreshold p θ :=
  slippageUpperThreshold_eq_acceptableUpperBound p θ ▸ lt_acceptableUpperBound hp0 hp1 hθ

/-- For `0 < p < 1` and `1 < θ`, `slippageUpperThreshold p θ < 1`. -/
theorem slippageUpperThreshold_lt_one {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) :
    slippageUpperThreshold p θ < 1 :=
  slippageUpperThreshold_eq_acceptableUpperBound p θ ▸ acceptableUpperBound_lt_one hp0 hp1 hθ

/-- Exact slippage odds-ratio equation for the upper threshold `f_ℓ^U(p, θ)`: for `0 < p < 1` and
`0 < θ`, `(f_ℓ^U(p, θ) (1 - p)) / ((1 - f_ℓ^U(p, θ)) p) = θ`. -/
theorem slippageUpperThreshold_odds_ratio {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    (slippageUpperThreshold p θ * (1 - p)) / ((1 - slippageUpperThreshold p θ) * p) = θ := by
  have hden : p * (θ - 1) + 1 ≠ 0 := (slippageUpperThreshold_denom_pos hp0 hp1 hθ).ne'
  have hp1' : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hsub : 1 - slippageUpperThreshold p θ = (1 - p) / (p * (θ - 1) + 1) := by
    rw [slippageUpperThreshold_def]; field_simp [hden]; ring
  rw [hsub, slippageUpperThreshold_def]; field_simp [hp0.ne', hp1', hden]

/-- Exact slippage odds-ratio equation for the lower threshold `f_ℓ^L(p, θ)`: for `0 < p < 1` and
`0 < θ`, `((1 - f_ℓ^L(p, θ)) p) / (f_ℓ^L(p, θ) (1 - p)) = θ`. -/
theorem slippageLowerThreshold_odds_ratio {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    ((1 - slippageLowerThreshold p θ) * p) / (slippageLowerThreshold p θ * (1 - p)) = θ := by
  have hden : p + (1 - p) * θ ≠ 0 := (slippageLowerThreshold_denom_pos hp0 hp1 hθ).ne'
  have hp1' : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hsub : 1 - slippageLowerThreshold p θ = (1 - p) * θ / (p + (1 - p) * θ) := by
    rw [slippageLowerThreshold_def]; field_simp [hden]; ring
  rw [hsub, slippageLowerThreshold_def]; field_simp [hp0.ne', hp1', hden]

/-- For `0 < p < 1` and `0 < θ`, probability `p` is unacceptable at threshold `h` if and only if
`h ≤ slippageLowerThreshold p θ`. -/
theorem isOddsRatioUnacceptable_iff_le_slippageLowerThreshold {p h θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    IsOddsRatioUnacceptable p h θ ↔ h ≤ slippageLowerThreshold p θ := by
  rw [isOddsRatioUnacceptable_iff, slippageLowerThreshold_def,
    le_div_iff₀ (slippageLowerThreshold_denom_pos hp0 hp1 hθ)]
  constructor <;> intro hle <;> linarith

/-- For `0 < p < 1` and `0 < θ`, probability `p` is desirable at threshold `h` if and only if
`slippageUpperThreshold p θ ≤ h`. -/
theorem isOddsRatioDesirable_iff_slippageUpperThreshold_le {p h θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    IsOddsRatioDesirable p h θ ↔ slippageUpperThreshold p θ ≤ h := by
  rw [isOddsRatioDesirable_iff, slippageUpperThreshold_def,
    div_le_iff₀ (slippageUpperThreshold_denom_pos hp0 hp1 hθ)]
  constructor <;> intro hle <;> linarith

/-- For `0 < p < 1` and `0 < θ`, probability `p` is acceptable at threshold `h` if and only if
`slippageLowerThreshold p θ < h ∧ h < slippageUpperThreshold p θ`. -/
theorem isOddsRatioAcceptable_iff_mem_slippage_Ioo {p h θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    IsOddsRatioAcceptable p h θ ↔
      slippageLowerThreshold p θ < h ∧ h < slippageUpperThreshold p θ := by
  rw [isOddsRatioAcceptable_iff, isOddsRatioDesirable_iff_slippageUpperThreshold_le hp0 hp1 hθ,
    isOddsRatioUnacceptable_iff_le_slippageLowerThreshold hp0 hp1 hθ, not_le, not_le, and_comm]

/-- For `0 < p < 1` and `0 < θ`, probability `p` is unacceptable at the lower slippage threshold
`slippageLowerThreshold p θ`. -/
theorem isOddsRatioUnacceptable_slippageLowerThreshold {p θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    IsOddsRatioUnacceptable p (slippageLowerThreshold p θ) θ :=
  (isOddsRatioUnacceptable_iff_le_slippageLowerThreshold hp0 hp1 hθ).mpr le_rfl

/-- For `0 < p < 1` and `0 < θ`, probability `p` is desirable at the upper slippage threshold
`slippageUpperThreshold p θ`. -/
theorem isOddsRatioDesirable_slippageUpperThreshold {p θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    IsOddsRatioDesirable p (slippageUpperThreshold p θ) θ :=
  (isOddsRatioDesirable_iff_slippageUpperThreshold_le hp0 hp1 hθ).mpr le_rfl

/-- For fixed `0 < p < 1`, `slippageLowerThreshold p θ` is strictly decreasing on `0 < θ`. -/
theorem slippageLowerThreshold_strictAnti_theta {p θ₁ θ₂ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    slippageLowerThreshold p θ₂ < slippageLowerThreshold p θ₁ := by
  have hθ₂ : 0 < θ₂ := lt_trans hθ₁ hθ
  have hd₁ : 0 < p + (1 - p) * θ₁ := slippageLowerThreshold_denom_pos hp0 hp1 hθ₁
  have hd₂ : 0 < p + (1 - p) * θ₂ := slippageLowerThreshold_denom_pos hp0 hp1 hθ₂
  rw [slippageLowerThreshold_def, slippageLowerThreshold_def, div_lt_div_iff₀ hd₂ hd₁]
  have hdiff : (1 - p) * θ₁ < (1 - p) * θ₂ := mul_lt_mul_of_pos_left hθ (sub_pos.mpr hp1)
  exact mul_lt_mul_of_pos_left (by linarith) hp0

/-- For fixed `0 < p < 1`, `slippageUpperThreshold p θ` is strictly increasing on `0 < θ`. -/
theorem slippageUpperThreshold_strictMono_theta {p θ₁ θ₂ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    slippageUpperThreshold p θ₁ < slippageUpperThreshold p θ₂ := by
  have hθ₂ : 0 < θ₂ := lt_trans hθ₁ hθ
  have hd₁ : 0 < p * (θ₁ - 1) + 1 := slippageUpperThreshold_denom_pos hp0 hp1 hθ₁
  have hd₂ : 0 < p * (θ₂ - 1) + 1 := slippageUpperThreshold_denom_pos hp0 hp1 hθ₂
  rw [slippageUpperThreshold_def, slippageUpperThreshold_def, div_lt_div_iff₀ hd₁ hd₂]
  have hprod : 0 < p * (1 - p) * (θ₂ - θ₁) :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sub_pos.mpr hθ)
  nlinarith

/-- For fixed `0 < p < 1`, `slippageLowerThreshold p θ` is antitone on `0 < θ`. -/
theorem slippageLowerThreshold_anti_theta {p θ₁ θ₂ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂) :
    slippageLowerThreshold p θ₂ ≤ slippageLowerThreshold p θ₁ := by
  rcases eq_or_lt_of_le hθ with rfl | hlt
  · exact le_rfl
  · exact (slippageLowerThreshold_strictAnti_theta hp0 hp1 hθ₁ hlt).le

/-- For fixed `0 < p < 1`, `slippageUpperThreshold p θ` is monotone increasing on `0 < θ`. -/
theorem slippageUpperThreshold_mono_theta {p θ₁ θ₂ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂) :
    slippageUpperThreshold p θ₁ ≤ slippageUpperThreshold p θ₂ := by
  rcases eq_or_lt_of_le hθ with rfl | hlt
  · exact le_rfl
  · exact (slippageUpperThreshold_strictMono_theta hp0 hp1 hθ₁ hlt).le

private lemma sub_slippageLowerThreshold_eq {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    p - slippageLowerThreshold p θ = p * (1 - p) * (θ - 1) / (p + (1 - p) * θ) := by
  have hdL : p + (1 - p) * θ ≠ 0 := (slippageLowerThreshold_denom_pos hp0 hp1 hθ).ne'
  rw [slippageLowerThreshold_def]; field_simp [hdL]; ring

private lemma slippageUpperThreshold_sub_eq {p θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : 0 < θ) :
    slippageUpperThreshold p θ - p = p * (1 - p) * (θ - 1) / (p * (θ - 1) + 1) := by
  have hdU : p * (θ - 1) + 1 ≠ 0 := (slippageUpperThreshold_denom_pos hp0 hp1 hθ).ne'
  rw [slippageUpperThreshold_def]; field_simp [hdU]; ring

/-- Asymmetry of the slippage thresholds below `1 / 2`: when `0 < p < 1 / 2` and `1 < θ`, the
lower slippage threshold `f_ℓ^L(p, θ)` is strictly closer to `p` than `f_ℓ^U(p, θ)`. -/
theorem sub_slippageLowerThreshold_lt_of_lt_half {p θ : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) (hθ : 1 < θ) :
    p - slippageLowerThreshold p θ < slippageUpperThreshold p θ - p := by
  have hp1 : p < 1 := by linarith
  have hθ0 : 0 < θ := by linarith
  rw [sub_slippageLowerThreshold_eq hp0 hp1 hθ0, slippageUpperThreshold_sub_eq hp0 hp1 hθ0,
    div_lt_div_iff₀ (slippageLowerThreshold_denom_pos hp0 hp1 hθ0)
      (slippageUpperThreshold_denom_pos hp0 hp1 hθ0)]
  have hnum : 0 < p * (1 - p) * (θ - 1) :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sub_pos.mpr hθ)
  have hden_diff : 0 < (1 - 2 * p) * (θ - 1) := mul_pos (by linarith) (sub_pos.mpr hθ)
  exact mul_lt_mul_of_pos_left (by linarith) hnum

/-- Asymmetry of the slippage thresholds above `1 / 2`: when `1 / 2 < p < 1` and `1 < θ`, the
upper slippage threshold `f_ℓ^U(p, θ)` is strictly closer to `p` than `f_ℓ^L(p, θ)`. -/
theorem slippageUpperThreshold_sub_lt_of_half_lt {p θ : ℝ}
    (hp_half : 1 / 2 < p) (hp1 : p < 1) (hθ : 1 < θ) :
    slippageUpperThreshold p θ - p < p - slippageLowerThreshold p θ := by
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 < θ := by linarith
  rw [sub_slippageLowerThreshold_eq hp0 hp1 hθ0, slippageUpperThreshold_sub_eq hp0 hp1 hθ0,
    div_lt_div_iff₀ (slippageUpperThreshold_denom_pos hp0 hp1 hθ0)
      (slippageLowerThreshold_denom_pos hp0 hp1 hθ0)]
  have hnum : 0 < p * (1 - p) * (θ - 1) :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sub_pos.mpr hθ)
  have hden_diff : 0 < (2 * p - 1) * (θ - 1) := mul_pos (by linarith) (sub_pos.mpr hθ)
  exact mul_lt_mul_of_pos_left (by linarith) hnum

/-- Symmetry of the slippage thresholds at `p = 1 / 2` for `0 < θ`: both slippage thresholds lie at
the same distance from `1 / 2`. -/
theorem sub_slippageLowerThreshold_half_eq {θ : ℝ} (hθ : 0 < θ) :
    1 / 2 - slippageLowerThreshold (1 / 2) θ = slippageUpperThreshold (1 / 2) θ - 1 / 2 := by
  rw [sub_slippageLowerThreshold_eq (by norm_num) (by norm_num) hθ,
    slippageUpperThreshold_sub_eq (by norm_num) (by norm_num) hθ]
  congr 1; ring

/-- Concrete slippage benchmark at `p = 3 / 20 = 0.15` and `θ = 6 / 5 = 1.2`:
`f_ℓ^L(0.15, 1.2) = 5 / 39` (`≈ 0.1282`). -/
theorem slippageLowerThreshold_benchmark :
    slippageLowerThreshold (3 / 20) (6 / 5) = 5 / 39 := by norm_num [slippageLowerThreshold_def]

/-- Concrete slippage benchmark at `p = 3 / 20 = 0.15` and `θ = 6 / 5 = 1.2`:
`f_ℓ^U(0.15, 1.2) = 18 / 103` (`≈ 0.1748`). -/
theorem slippageUpperThreshold_benchmark :
    slippageUpperThreshold (3 / 20) (6 / 5) = 18 / 103 := by norm_num [slippageUpperThreshold_def]

/-! ### 5. Error allocation `β`, `β_ℓ`, and barrier height `H_ℓ` -/

/-- Per-system nominal error probability `β = 1 - (1 - α) ^ (1 / k)` under independent sampling of
`k` systems at overall nominal error `α`. -/
noncomputable def berfSystemBetaIndep (α : ℝ) (k : ℕ) : ℝ := 1 - (1 - α) ^ ((1 : ℝ) / (k : ℝ))

/-- Per-system nominal error probability `β = α / k` under common random numbers (CRN) across `k`
systems at overall nominal error `α`. -/
noncomputable def berfSystemBetaCRN (α : ℝ) (k : ℕ) : ℝ := α / (k : ℝ)

theorem berfSystemBetaIndep_def (α : ℝ) (k : ℕ) :
    berfSystemBetaIndep α k = 1 - (1 - α) ^ ((1 : ℝ) / (k : ℝ)) := by rfl

theorem berfSystemBetaCRN_def (α : ℝ) (k : ℕ) : berfSystemBetaCRN α k = α / (k : ℝ) := by rfl

/-- For `0 < α < 1` and `0 < k`, `0 < berfSystemBetaIndep α k`. -/
theorem berfSystemBetaIndep_pos {α : ℝ} {k : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k) :
    0 < berfSystemBetaIndep α k := by
  rw [berfSystemBetaIndep_def, sub_pos]
  exact Real.rpow_lt_one (by linarith) (by linarith) (div_pos one_pos (Nat.cast_pos.mpr hk))

/-- For `α < 1`, `berfSystemBetaIndep α k < 1`. -/
theorem berfSystemBetaIndep_lt_one {α : ℝ} (hα1 : α < 1) (k : ℕ) :
    berfSystemBetaIndep α k < 1 := by
  rw [berfSystemBetaIndep_def]
  have : 0 < (1 - α) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos (sub_pos.mpr hα1) _
  linarith

/-- For `α ≤ 1` and `0 < k`, `(1 - berfSystemBetaIndep α k) ^ k = 1 - α`. -/
theorem one_sub_berfSystemBetaIndep_pow {α : ℝ} {k : ℕ} (hα : α ≤ 1) (hk : 0 < k) :
    (1 - berfSystemBetaIndep α k) ^ k = 1 - α := by
  rw [berfSystemBetaIndep_def, sub_sub_cancel, ← Real.rpow_natCast,
    ← Real.rpow_mul (sub_nonneg.mpr hα), one_div_mul_cancel (Nat.cast_ne_zero.mpr hk.ne'),
    Real.rpow_one]

/-- For `0 < α` and `0 < k`, `0 < berfSystemBetaCRN α k`. -/
theorem berfSystemBetaCRN_pos {α : ℝ} {k : ℕ} (hα : 0 < α) (hk : 0 < k) :
    0 < berfSystemBetaCRN α k := div_pos hα (Nat.cast_pos.mpr hk)

/-- For `α < 1` and `0 < k`, `berfSystemBetaCRN α k < 1`. -/
theorem berfSystemBetaCRN_lt_one {α : ℝ} {k : ℕ} (hα : α < 1) (hk : 0 < k) :
    berfSystemBetaCRN α k < 1 := by
  have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [berfSystemBetaCRN_def, div_lt_one (by linarith)]; linarith

/-- For `0 < k`, `(k : ℝ) * berfSystemBetaCRN α k = α`. -/
theorem mul_berfSystemBetaCRN (α : ℝ) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * berfSystemBetaCRN α k = α :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')

/-- For a single system `k = 1`, the CRN and independent-sampling per-system error allocations
coincide. -/
@[simp, grind =]
theorem berfSystemBetaCRN_eq_berfSystemBetaIndep_one (α : ℝ) :
    berfSystemBetaCRN α 1 = berfSystemBetaIndep α 1 := by
  rw [berfSystemBetaCRN_def, berfSystemBetaIndep_def, Nat.cast_one, div_one, div_one,
    Real.rpow_one, sub_sub_cancel]

/-- By Bernoulli's inequality, for `α ≤ 1` and `0 < k`, the CRN per-system error allocation does
not exceed the independent-sampling error allocation:
`berfSystemBetaCRN α k ≤ berfSystemBetaIndep α k`. -/
theorem berfSystemBetaCRN_le_berfSystemBetaIndep {α : ℝ} {k : ℕ} (hα : α ≤ 1) (hk : 0 < k) :
    berfSystemBetaCRN α k ≤ berfSystemBetaIndep α k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdiv_le : α / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hbern : 1 + (k : ℝ) * (-(α / (k : ℝ))) ≤ (1 + -(α / (k : ℝ))) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have hlhs : 1 + (k : ℝ) * (-(α / (k : ℝ))) = 1 - α := by field_simp [hk_ne]; ring
  rw [hlhs, ← one_sub_berfSystemBetaIndep_pow hα hk] at hbern
  have hnonneg_indep : 0 ≤ 1 - berfSystemBetaIndep α k := by
    rw [berfSystemBetaIndep_def, sub_sub_cancel]; exact Real.rpow_nonneg (sub_nonneg.mpr hα) _
  have hle : 1 - berfSystemBetaIndep α k ≤ 1 + -(α / (k : ℝ)) :=
    (pow_le_pow_iff_left₀ hnonneg_indep (by linarith) hk.ne').mp hbern
  rw [berfSystemBetaCRN_def]; linarith

/-- Equal-constraint split error allocation `β_ℓ` (rule `(i)`): allocates `β / s` when a constraint
has a single tested threshold across passes, `β / (2 s)` when it has more than one threshold, and
`0` when it has none. -/
noncomputable def berfConstraintBetaSplit (β : ℝ) (s totalThresholds : ℕ) : ℝ :=
  if totalThresholds = 1 then β / (s : ℝ)
  else if 1 < totalThresholds then β / (2 * (s : ℝ)) else 0

/-- Total number of effective thresholds `D = ∑_ℓ min(∑_u d_ℓ^{(u)}, 2)` across `w` passes and `s`
constraints. -/
def berfEffectiveThresholdTotal (w s : ℕ) (d : Fin w → Fin s → ℕ) : ℕ :=
  ∑ ℓ : Fin s, min (∑ u : Fin w, d u ℓ) 2

/-- Effective-threshold error allocation `β_ℓ = β / D` (rule `(ii)`). -/
noncomputable def berfConstraintBetaEffective (β : ℝ) (w s : ℕ) (d : Fin w → Fin s → ℕ) : ℝ :=
  β / (berfEffectiveThresholdTotal w s d : ℝ)

theorem berfConstraintBetaSplit_def (β : ℝ) (s totalThresholds : ℕ) :
    berfConstraintBetaSplit β s totalThresholds =
      if totalThresholds = 1 then β / (s : ℝ)
      else if 1 < totalThresholds then β / (2 * (s : ℝ)) else 0 := by rfl

theorem berfEffectiveThresholdTotal_def (w s : ℕ) (d : Fin w → Fin s → ℕ) :
    berfEffectiveThresholdTotal w s d = ∑ ℓ : Fin s, min (∑ u : Fin w, d u ℓ) 2 := by rfl

theorem berfConstraintBetaEffective_def (β : ℝ) (w s : ℕ) (d : Fin w → Fin s → ℕ) :
    berfConstraintBetaEffective β w s d = β / (berfEffectiveThresholdTotal w s d : ℝ) := by rfl

@[simp, grind =]
theorem berfConstraintBetaSplit_zero (β : ℝ) (s : ℕ) : berfConstraintBetaSplit β s 0 = 0 := by
  simp [berfConstraintBetaSplit]

@[simp, grind =]
theorem berfConstraintBetaSplit_one (β : ℝ) (s : ℕ) :
    berfConstraintBetaSplit β s 1 = β / (s : ℝ) := by simp [berfConstraintBetaSplit]

/-- When a constraint tests more than one threshold across passes, rule `(i)` allocates
`β / (2 s)`. -/
theorem berfConstraintBetaSplit_of_one_lt (β : ℝ) (s : ℕ) {totalThresholds : ℕ}
    (ht : 1 < totalThresholds) :
    berfConstraintBetaSplit β s totalThresholds = β / (2 * (s : ℝ)) := by
  simp [berfConstraintBetaSplit, ht.ne', ht]

/-- For `0 < β`, `0 < s`, and `0 < totalThresholds`, `berfConstraintBetaSplit β s totalThresholds`
is positive. -/
theorem berfConstraintBetaSplit_pos {β : ℝ} {s totalThresholds : ℕ}
    (hβ : 0 < β) (hs : 0 < s) (ht : 0 < totalThresholds) :
    0 < berfConstraintBetaSplit β s totalThresholds := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with h1 | hgt
  · rw [← h1, berfConstraintBetaSplit_one]; exact div_pos hβ hs_pos
  · rw [berfConstraintBetaSplit_of_one_lt β s hgt]; exact div_pos hβ (by positivity)

/-- The effective threshold total `D` is at most `2 * s`. -/
theorem berfEffectiveThresholdTotal_le_two_mul (w s : ℕ) (d : Fin w → Fin s → ℕ) :
    berfEffectiveThresholdTotal w s d ≤ 2 * s := by
  rw [berfEffectiveThresholdTotal_def]
  calc ∑ ℓ : Fin s, min (∑ u : Fin w, d u ℓ) 2
      ≤ ∑ _ℓ : Fin s, 2 := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = 2 * s := by simp [mul_comm]

/-- When at least one pass and constraint has a positive threshold count, the effective threshold
total `D` is positive. -/
theorem berfEffectiveThresholdTotal_pos {w s : ℕ} {d : Fin w → Fin s → ℕ}
    (hd : ∃ u ℓ, 0 < d u ℓ) : 0 < berfEffectiveThresholdTotal w s d := by
  rcases hd with ⟨u₀, ℓ₀, hpos⟩
  have hsum : 0 < ∑ u : Fin w, d u ℓ₀ :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨u₀, Finset.mem_univ u₀, hpos⟩
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨ℓ₀, Finset.mem_univ ℓ₀, lt_min hsum (by norm_num)⟩

/-- For `0 < β` and at least one positive threshold count, `berfConstraintBetaEffective β w s d` is
positive. -/
theorem berfConstraintBetaEffective_pos {β : ℝ} {w s : ℕ} {d : Fin w → Fin s → ℕ}
    (hβ : 0 < β) (hd : ∃ u ℓ, 0 < d u ℓ) : 0 < berfConstraintBetaEffective β w s d :=
  div_pos hβ (Nat.cast_pos.mpr (berfEffectiveThresholdTotal_pos hd))

/-- When every constraint has more than one threshold across the `w` passes, `D = 2 * s`. -/
theorem berfEffectiveThresholdTotal_eq_two_mul_of_all_gt_one {w s : ℕ} {d : Fin w → Fin s → ℕ}
    (hd : ∀ ℓ : Fin s, 1 < ∑ u : Fin w, d u ℓ) : berfEffectiveThresholdTotal w s d = 2 * s := by
  rw [berfEffectiveThresholdTotal_def]
  have hmin : ∀ ℓ : Fin s, min (∑ u : Fin w, d u ℓ) 2 = 2 := fun ℓ ↦
    min_eq_right (Nat.succ_le_of_lt (hd ℓ))
  simp [hmin, mul_comm]

/-- When every constraint tests more than one threshold across the `w` passes, the split and
effective error allocations coincide and both equal `β / (2 s)`. -/
theorem berfConstraintBetaSplit_eq_effective_of_all_gt_one (β : ℝ) {w s : ℕ}
    {d : Fin w → Fin s → ℕ} (hd : ∀ ℓ : Fin s, 1 < ∑ u : Fin w, d u ℓ) (ℓ : Fin s) :
    berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ) = berfConstraintBetaEffective β w s d ∧
      berfConstraintBetaEffective β w s d = β / (2 * (s : ℝ)) := by
  have heff : berfConstraintBetaEffective β w s d = β / (2 * (s : ℝ)) := by
    rw [berfConstraintBetaEffective_def, berfEffectiveThresholdTotal_eq_two_mul_of_all_gt_one hd,
      Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨(berfConstraintBetaSplit_of_one_lt β s (hd ℓ)).trans heff.symm, heff⟩

/-- Existence of a positive natural-number barrier height `H ≥ 1` satisfying
`1 / (1 + θ ^ H) ≤ β` whenever `1 < θ` and `0 < β`. -/
theorem exists_berfBarrierHeight {θ β : ℝ} (hθ : 1 < θ) (hβ : 0 < β) :
    ∃ H : ℕ, 0 < H ∧ 1 / (1 + θ ^ H) ≤ β := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / β) / (θ - 1))
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hmul : 1 / β < (n : ℝ) * (θ - 1) := (div_lt_iff₀ (sub_pos.mpr hθ)).mp hn
  have hbern : 1 + ((n + 1 : ℕ) : ℝ) * (θ - 1) ≤ (1 + (θ - 1)) ^ (n + 1) :=
    one_add_mul_le_pow (by linarith) (n + 1)
  rw [add_sub_cancel] at hbern
  have hn_le : (n : ℝ) * (θ - 1) ≤ ((n + 1 : ℕ) : ℝ) * (θ - 1) := by push_cast; linarith
  have hθ0 : 0 < θ := by linarith
  have hden : 0 < 1 + θ ^ (n + 1) := by positivity
  have hgt : 1 / β < 1 + θ ^ (n + 1) := by linarith
  rw [div_le_iff₀ hden]; rw [div_lt_iff₀ hβ] at hgt
  linarith [mul_comm (1 + θ ^ (n + 1)) β]

/-- Minimal positive natural-number barrier height `H_ℓ ≥ 1` satisfying `1 / (1 + θ ^ H_ℓ) ≤ β`
when `1 < θ` and `0 < β` (defaulting to `1` outside the domain `1 < θ ∧ 0 < β`). -/
noncomputable def berfBarrierHeight (θ β : ℝ) : ℕ := by
  classical exact if h : 1 < θ ∧ 0 < β then Nat.find (exists_berfBarrierHeight h.1 h.2) else 1

/-- For `1 < θ` and `0 < β`, `0 < berfBarrierHeight θ β`. -/
theorem berfBarrierHeight_pos {θ β : ℝ} (hθ : 1 < θ) (hβ : 0 < β) :
    0 < berfBarrierHeight θ β := by
  classical have h : 1 < θ ∧ 0 < β := ⟨hθ, hβ⟩; simp [berfBarrierHeight, h]

/-- Unconditionally, `1 ≤ berfBarrierHeight θ β`. -/
@[simp]
theorem one_le_berfBarrierHeight (θ β : ℝ) : 1 ≤ berfBarrierHeight θ β := by
  classical
  by_cases h : 1 < θ ∧ 0 < β
  · exact Nat.succ_le_of_lt (berfBarrierHeight_pos h.1 h.2)
  · simp [berfBarrierHeight, h]

/-- For `1 < θ` and `0 < β`, the barrier height `H = berfBarrierHeight θ β` satisfies the error
bound `1 / (1 + θ ^ H) ≤ β`. -/
theorem one_div_one_add_pow_berfBarrierHeight_le {θ β : ℝ} (hθ : 1 < θ) (hβ : 0 < β) :
    1 / (1 + θ ^ berfBarrierHeight θ β) ≤ β := by
  classical have h : 1 < θ ∧ 0 < β := ⟨hθ, hβ⟩
  simpa [berfBarrierHeight, h] using (Nat.find_spec (exists_berfBarrierHeight hθ hβ)).2

/-- Rearranged gambler's-ruin absorption bound: for `1 < θ` and `0 < β`,
`1 - β ≤ θ ^ H / (1 + θ ^ H)` where `H = berfBarrierHeight θ β`. -/
theorem one_sub_le_pow_berfBarrierHeight_div {θ β : ℝ} (hθ : 1 < θ) (hβ : 0 < β) :
    1 - β ≤ θ ^ berfBarrierHeight θ β / (1 + θ ^ berfBarrierHeight θ β) := by
  have hθ0 : 0 < θ := by linarith
  have hden : (1 + θ ^ berfBarrierHeight θ β) ≠ 0 := by positivity
  have hsum : 1 / (1 + θ ^ berfBarrierHeight θ β) +
      θ ^ berfBarrierHeight θ β / (1 + θ ^ berfBarrierHeight θ β) = 1 := by
    rw [← add_div, div_self hden]
  linarith [one_div_one_add_pow_berfBarrierHeight_le hθ hβ]

/-- Minimality of `berfBarrierHeight θ β` among positive natural numbers: for `1 < θ`, `0 < β`,
and any `H > 0` with `1 / (1 + θ ^ H) ≤ β`, `berfBarrierHeight θ β ≤ H`. -/
theorem berfBarrierHeight_le_of_pos {θ β : ℝ} (hθ : 1 < θ) (hβ : 0 < β) {H : ℕ}
    (hH_pos : 0 < H) (hH : 1 / (1 + θ ^ H) ≤ β) : berfBarrierHeight θ β ≤ H := by
  classical have h : 1 < θ ∧ 0 < β := ⟨hθ, hβ⟩
  simpa [berfBarrierHeight, h] using Nat.find_min' (exists_berfBarrierHeight hθ hβ) ⟨hH_pos, hH⟩

/-- Characterization of strict sub-barrier heights: for `1 < θ`, `0 < β`, and `H > 0`,
`H < berfBarrierHeight θ β ↔ β < 1 / (1 + θ ^ H)`. -/
theorem berfBarrierHeight_lt_iff {θ β : ℝ} (hθ : 1 < θ) (hβ : 0 < β) {H : ℕ} (hH_pos : 0 < H) :
    H < berfBarrierHeight θ β ↔ β < 1 / (1 + θ ^ H) := by
  constructor
  · intro hlt; by_contra hnot; push Not at hnot
    exact absurd (berfBarrierHeight_le_of_pos hθ hβ hH_pos hnot) (not_le_of_gt hlt)
  · intro hlt; by_contra hnot; push Not at hnot
    have hθ0 : 0 < θ := by linarith
    have hpow : θ ^ berfBarrierHeight θ β ≤ θ ^ H := pow_le_pow_right₀ hθ.le hnot
    have hdiv : 1 / (1 + θ ^ H) ≤ 1 / (1 + θ ^ berfBarrierHeight θ β) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [one_div_one_add_pow_berfBarrierHeight_le hθ hβ]

/-- Integer minimality of `berfBarrierHeight θ β` when `β < 1 / 2`: for `1 < θ`, `0 < β < 1 / 2`,
and every integer `H : ℤ` satisfying `1 / (1 + θ ^ H) ≤ β`, `(berfBarrierHeight θ β : ℤ) ≤ H`. -/
theorem berfBarrierHeight_le_int_of_lt_half {θ β : ℝ}
    (hθ : 1 < θ) (hβ0 : 0 < β) (hβ_half : β < 1 / 2) {H : ℤ} (hH : 1 / (1 + θ ^ H) ≤ β) :
    (berfBarrierHeight θ β : ℤ) ≤ H := by
  have hθ0 : 0 < θ := by linarith
  have hH_pos : 0 < H := by
    by_contra hnonpos; push Not at hnonpos
    have hzpow_pos : 0 < θ ^ H := zpow_pos hθ0 H
    have hzpow_le : θ ^ H ≤ 1 := zpow_le_one_of_nonpos₀ hθ.le hnonpos
    have hhalf_le : (1 : ℝ) / 2 ≤ 1 / (1 + θ ^ H) :=
      (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
    linarith
  have hcast : (H.toNat : ℤ) = H := Int.toNat_of_nonneg hH_pos.le
  have hH_nat : 1 / (1 + θ ^ H.toNat) ≤ β := by rwa [← zpow_natCast, hcast]
  exact (Int.ofNat_le.mpr (berfBarrierHeight_le_of_pos hθ hβ0
    (Int.pos_iff_toNat_pos.mp hH_pos) hH_nat)).trans_eq hcast

/-- For fixed `1 < θ`, `berfBarrierHeight θ β` is antitone in `β > 0`. -/
theorem berfBarrierHeight_anti_beta {θ β₁ β₂ : ℝ} (hθ : 1 < θ) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    berfBarrierHeight θ β₂ ≤ berfBarrierHeight θ β₁ :=
  berfBarrierHeight_le_of_pos hθ (lt_of_lt_of_le hβ₁ hβ) (berfBarrierHeight_pos hθ hβ₁)
    ((one_div_one_add_pow_berfBarrierHeight_le hθ hβ₁).trans hβ)

/-- For fixed `0 < β`, `berfBarrierHeight θ β` is antitone in `θ > 1`. -/
theorem berfBarrierHeight_anti_theta {θ₁ θ₂ β : ℝ} (hθ₁ : 1 < θ₁) (hθ : θ₁ ≤ θ₂) (hβ : 0 < β) :
    berfBarrierHeight θ₂ β ≤ berfBarrierHeight θ₁ β := by
  have hθ₁_pos : 0 < θ₁ := by linarith
  have hpow : θ₁ ^ berfBarrierHeight θ₁ β ≤ θ₂ ^ berfBarrierHeight θ₁ β :=
    pow_le_pow_left₀ hθ₁_pos.le hθ _
  have hdiv : 1 / (1 + θ₂ ^ berfBarrierHeight θ₁ β) ≤ 1 / (1 + θ₁ ^ berfBarrierHeight θ₁ β) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact berfBarrierHeight_le_of_pos (lt_of_lt_of_le hθ₁ hθ) hβ (berfBarrierHeight_pos hθ₁ hβ)
    (hdiv.trans (one_div_one_add_pow_berfBarrierHeight_le hθ₁ hβ))

/-- Concrete barrier-height benchmark at `θ = 6 / 5 = 1.2` and `β = 1 / 20 = 0.05`:
`berfBarrierHeight (6 / 5) (1 / 20) = 17`. -/
theorem berfBarrierHeight_six_fifths_one_twentieth :
    berfBarrierHeight (6 / 5) (1 / 20) = 17 := by
  have hle := berfBarrierHeight_le_of_pos (θ := 6 / 5) (β := 1 / 20)
    (by norm_num) (by norm_num) (H := 17) (by norm_num) (by norm_num)
  have hgt := (berfBarrierHeight_lt_iff (θ := 6 / 5) (β := 1 / 20)
    (by norm_num) (by norm_num) (H := 16) (by norm_num)).mpr (by norm_num)
  omega

/-- Concrete barrier-height benchmark at `θ = 3 / 2 = 1.5` and `β = 1 / 20 = 0.05`:
`berfBarrierHeight (3 / 2) (1 / 20) = 8`. -/
theorem berfBarrierHeight_three_halves_one_twentieth :
    berfBarrierHeight (3 / 2) (1 / 20) = 8 := by
  have hle := berfBarrierHeight_le_of_pos (θ := 3 / 2) (β := 1 / 20)
    (by norm_num) (by norm_num) (H := 8) (by norm_num) (by norm_num)
  have hgt := (berfBarrierHeight_lt_iff (θ := 3 / 2) (β := 1 / 20)
    (by norm_num) (by norm_num) (H := 7) (by norm_num)).mpr (by norm_num)
  omega

/-- Tag recording which envelope bound (`v^{LB}` or `v^{UB}`) updated most recently during
sequential sampling (`none` prior to observation `1`). -/
inductive LastBoundUpdate
  | none : LastBoundUpdate
  | lb : LastBoundUpdate
  | ub : LastBoundUpdate
  deriving DecidableEq, Repr

/-- Heuristic variant for later passes (`w ≥ 2`) of `\mathcal{MPB}`:
`passB` (`\mathcal{BRF}_B^{(w)}`, running-envelope continuation per Section 3.2),
`passBAlg` (`\mathcal{BRF}_B^{(w)}`, instantaneous continuation per Algorithm 2),
`passN` (`\mathcal{BRF}_N^{(w)}`, Algorithm 3), and
`passBN` (`\mathcal{BRF}_{BN}^{(w)}`, Algorithm 4). -/
inductive MPBHeuristicMode
  | passB : MPBHeuristicMode
  | passBAlg : MPBHeuristicMode
  | passN : MPBHeuristicMode
  | passBN : MPBHeuristicMode
  deriving DecidableEq, Repr

end Papers.arxiv_2605_27237

end
