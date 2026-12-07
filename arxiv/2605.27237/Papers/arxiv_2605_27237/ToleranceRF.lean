module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim,
and Yuwei Zhou, "Feasibility Determination for Subjective Probability Constraints",
arXiv:2605.27237 (v2), https://arxiv.org/abs/2605.27237. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2605_27237.Defs

/-!
# Tolerance Conversions, Adjusted Thresholds, and Procedure `\mathcal{RF}` for Probability Data

This module formalizes the tolerance-level and adjusted-threshold conversions between odds-ratio
indifference zones and normal-data feasibility checks, their analytical properties, and the
batch-means sequential procedure `\mathcal{RF}` from Taehoon Kim, Sigrún Andradóttir, Seong-Hee
Kim, and Yuwei Zhou, *Feasibility Determination for Subjective Probability Constraints*
(`arXiv:2605.27237v2`).

## Main declarations

* `rfToleranceConservative`, `rfAdjustedThreshold`, `rfToleranceAdjusted`: the conservative
  tolerance `ε_{ℓ,m}`, midpoint adjusted threshold `\tilde{h}_{ℓ,m}`, and midpoint tolerance
  `\tilde{ε}_{ℓ,m}`, together with their explicit rational formulas and acceptable-region
  preservation.
* `rfConstraintTolerance`, `rfConstraintToleranceAdjusted`: the constraint-level minimum tolerances
  `ε_ℓ = min_m ε_{ℓ,m}` and `\tilde{ε}_ℓ = min_m \tilde{ε}_{ℓ,m}`, their positivity, lower-bound
  characterizations, and dominance `ε_ℓ ≤ \tilde{ε}_ℓ`.
* Analytical properties of `\tilde{h}_m`, `E(h, θ)`, and `\tilde{E}(h, θ)`: ordering relative to
  `h` around `1 / 2`, fixed points `{0, 1 / 2, 1}`, strict growth of `|\tilde{h} - h|` in `θ`,
  endpoint vanishing and continuity limits as `h → 0` and `h → 1`, symmetry about `1 / 2`, strict
  dominance `E(h, θ) < \tilde{E}(h, θ)` off `{0, 1 / 2, 1}`, unique global maximum
  `(θ - 1) / (2 (θ + 1))` at `h = 1 / 2`, and infeasibility preservation for slippage and
  half-slippage thresholds.
* `rfBatchMean`, `rfCumBatchMean`, `rfSampleVariance`, `rfContinuationRadius`,
  `rfContinuationRadiusInf`, `rfCalibrationFinite`, `rfCalibrationInf`, `rfCalibrationParamOne`,
  `rfStageFeasible`, `rfStageInfeasible`: the batch-means statistics, continuation-region
  half-widths, finite and `c = ∞` calibration functions `g(η)`, closed-form `c = 1` calibration
  inversion and strict antitonicity, and stagewise decision predicates for `\mathcal{RF}`.

## Source correspondence

Anchored to `BRFRecycleFeasibility_arXiv2.tex` (`arXiv:2605.27237v2`):

* Section 5.2.1 (Equations (11)–(16)): `rfToleranceConservative`,
  `rfToleranceConservative_eq_piecewise`, `rfAdjustedThreshold`, `rfAdjustedThreshold_eq_formula`,
  `rfToleranceAdjusted`, `rfToleranceAdjusted_eq_formula`,
  `isOddsRatioAcceptable_iff_adjusted_interval`, `rfConstraintTolerance`,
  `rfConstraintToleranceAdjusted`, `rfConstraintTolerance_le_adjusted`.
* Section 5.2.2:
  `slippageLowerThreshold_infeasible_and_adjusted_lt`,
  `half_slippageLowerThreshold_infeasible_and_adjusted_lt`.
* Appendix B (adjusted threshold and tolerance analysis):
  `lt_rfAdjustedThreshold_of_lt_half`, `rfAdjustedThreshold_lt_of_half_lt`,
  `rfAdjustedThreshold_eq_self_iff`, `abs_rfAdjustedThreshold_sub_strictMono_theta`,
  `tendsto_rfToleranceConservative_zero`, `tendsto_rfToleranceConservative_one`,
  `tendsto_rfToleranceAdjusted_zero`, `tendsto_rfToleranceAdjusted_one`,
  `rfToleranceConservative_one_sub`, `rfToleranceAdjusted_one_sub`,
  `rfToleranceConservative_le_adjusted`, `rfToleranceConservative_lt_adjusted`,
  `rfToleranceConservative_half`, `rfToleranceAdjusted_half`,
  `rfToleranceConservative_lt_half_val`, `rfToleranceAdjusted_lt_half_val`.
* Appendix C (Algorithm 5, Procedure `\mathcal{RF}`) and Appendix D.3: `rfBatchMean`,
  `rfCumBatchMean`, `rfCumBatchMean_eq_overall_mean`, `rfSampleVariance`,
  `rfSampleVariance_nonneg`, `rfContinuationRadius`, `rfContinuationRadiusInf`,
  `tendsto_rfContinuationRadius_atTop`, `rfContinuationRadius_anti_stage`,
  `exists_rfContinuationRadius_eq_zero`, `rfCalibrationFinite`, `rfCalibrationInf`,
  `rfCalibrationFinite_zero`, `rfCalibrationFinite_one`, `strictAntiOn_rfCalibrationFinite_one`,
  `rfCalibrationParamOne`, `rfCalibrationParamOne_pos`,
  `rfCalibrationFinite_one_rfCalibrationParamOne`, `rfCalibrationFinite_one_eq_iff`,
  `rfStageFeasible`, `rfStageInfeasible`, `not_rfStageFeasible_and_infeasible`.
-/

public section

namespace Papers.arxiv_2605_27237

/-! ### 1. Conservative and midpoint tolerance conversions & adjusted thresholds -/

/-- Conservative single-threshold tolerance `ε_{ℓ,m} = min(UB - h, h - LB)` matching an odds-ratio
indifference-zone parameter `θ` at threshold `h`. -/
noncomputable def rfToleranceConservative (h θ : ℝ) : ℝ :=
  min (acceptableUpperBound h θ - h) (h - acceptableLowerBound h θ)

/-- Midpoint adjusted threshold `\tilde{h}_{ℓ,m} = (LB + UB) / 2` centering the odds-ratio
acceptable region `(LB, UB)`. -/
noncomputable def rfAdjustedThreshold (h θ : ℝ) : ℝ :=
  (acceptableLowerBound h θ + acceptableUpperBound h θ) / 2

/-- Half-width tolerance `\tilde{ε}_{ℓ,m} = (UB - LB) / 2` of the odds-ratio acceptable region
`(LB, UB)`. -/
noncomputable def rfToleranceAdjusted (h θ : ℝ) : ℝ :=
  (acceptableUpperBound h θ - acceptableLowerBound h θ) / 2

theorem rfToleranceConservative_def (h θ : ℝ) :
    rfToleranceConservative h θ =
      min (acceptableUpperBound h θ - h) (h - acceptableLowerBound h θ) := by rfl

theorem rfAdjustedThreshold_def (h θ : ℝ) :
    rfAdjustedThreshold h θ = (acceptableLowerBound h θ + acceptableUpperBound h θ) / 2 := by rfl

theorem rfToleranceAdjusted_def (h θ : ℝ) :
    rfToleranceAdjusted h θ = (acceptableUpperBound h θ - acceptableLowerBound h θ) / 2 := by rfl

private lemma denomL_pos {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    0 < h + θ * (1 - h) := by
  rcases eq_or_lt_of_le hh0 with rfl | hh0'
  · simpa using hθ
  · have : 0 ≤ θ * (1 - h) := mul_nonneg hθ.le (sub_nonneg.mpr hh1)
    linarith

private lemma denomU_pos {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    0 < h * (θ - 1) + 1 := by
  rcases eq_or_lt_of_le hh1 with rfl | hh1'
  · linarith
  · have : 0 ≤ θ * h := mul_nonneg hθ.le hh0
    linarith

private lemma acceptableUpperBound_sub_self_eq {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    acceptableUpperBound h θ - h = h * (1 - h) * (θ - 1) / (h * (θ - 1) + 1) := by
  have hdU : h * (θ - 1) + 1 ≠ 0 := (denomU_pos hh0 hh1 hθ).ne'
  rw [acceptableUpperBound_def]; field_simp [hdU]; ring

private lemma self_sub_acceptableLowerBound_eq {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    h - acceptableLowerBound h θ = h * (1 - h) * (θ - 1) / (h + θ * (1 - h)) := by
  have hdL : h + θ * (1 - h) ≠ 0 := (denomL_pos hh0 hh1 hθ).ne'
  rw [acceptableLowerBound_def]; field_simp [hdL]; ring

/-- Piecewise rational formula for `rfToleranceConservative h θ` on `0 ≤ h ≤ 1` and `1 ≤ θ`. -/
theorem rfToleranceConservative_eq_piecewise {h θ : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 1 ≤ θ) :
    rfToleranceConservative h θ =
      if h ≤ 1 / 2 then (h * (1 - h) * (θ - 1)) / (h + θ * (1 - h))
      else (h * (1 - h) * (θ - 1)) / (h * (θ - 1) + 1) := by
  have hθ0 : 0 < θ := by linarith
  have hdL : 0 < h + θ * (1 - h) := denomL_pos hh0 hh1 hθ0
  have hdU : 0 < h * (θ - 1) + 1 := denomU_pos hh0 hh1 hθ0
  have hnum : 0 ≤ h * (1 - h) * (θ - 1) :=
    mul_nonneg (mul_nonneg hh0 (sub_nonneg.mpr hh1)) (sub_nonneg.mpr hθ)
  rw [rfToleranceConservative_def, acceptableUpperBound_sub_self_eq hh0 hh1 hθ0,
    self_sub_acceptableLowerBound_eq hh0 hh1 hθ0]
  split_ifs with hhalf
  · refine min_eq_right ?_
    rw [div_le_div_iff₀ hdL hdU]
    have hdiff : 0 ≤ (1 - 2 * h) * (θ - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hθ)
    exact mul_le_mul_of_nonneg_left (by linarith) hnum
  · refine min_eq_left ?_
    rw [div_le_div_iff₀ hdU hdL]
    have hdiff : 0 ≤ (2 * h - 1) * (θ - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hθ)
    exact mul_le_mul_of_nonneg_left (by linarith) hnum

/-- Explicit rational formula for `rfAdjustedThreshold h θ` on `0 ≤ h ≤ 1` and `0 < θ`. -/
theorem rfAdjustedThreshold_eq_formula {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    rfAdjustedThreshold h θ =
      (h / 2) * ((θ ^ 2 + 1 - h * (θ - 1) ^ 2) /
        ((h + θ * (1 - h)) * (h * (θ - 1) + 1))) := by
  have hdL : h + θ * (1 - h) ≠ 0 := (denomL_pos hh0 hh1 hθ).ne'
  have hdU : h * (θ - 1) + 1 ≠ 0 := (denomU_pos hh0 hh1 hθ).ne'
  rw [rfAdjustedThreshold_def, acceptableLowerBound_def, acceptableUpperBound_def]
  field_simp [hdL, hdU]; ring

/-- Explicit rational formula for `rfToleranceAdjusted h θ` on `0 ≤ h ≤ 1` and `0 < θ`. -/
theorem rfToleranceAdjusted_eq_formula {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    rfToleranceAdjusted h θ =
      (h * (1 - h) * (θ ^ 2 - 1)) / (2 * (h + θ * (1 - h)) * (h * (θ - 1) + 1)) := by
  have hdL : h + θ * (1 - h) ≠ 0 := (denomL_pos hh0 hh1 hθ).ne'
  have hdU : h * (θ - 1) + 1 ≠ 0 := (denomU_pos hh0 hh1 hθ).ne'
  rw [rfToleranceAdjusted_def, acceptableLowerBound_def, acceptableUpperBound_def]
  field_simp [hdL, hdU]; ring

@[simp, grind =] theorem rfAdjustedThreshold_sub_rfToleranceAdjusted (h θ : ℝ) :
    rfAdjustedThreshold h θ - rfToleranceAdjusted h θ = acceptableLowerBound h θ := by
  rw [rfAdjustedThreshold_def, rfToleranceAdjusted_def]; ring

@[simp, grind =] theorem rfAdjustedThreshold_add_rfToleranceAdjusted (h θ : ℝ) :
    rfAdjustedThreshold h θ + rfToleranceAdjusted h θ = acceptableUpperBound h θ := by
  rw [rfAdjustedThreshold_def, rfToleranceAdjusted_def]; ring

/-- Acceptable-region preservation under the midpoint conversion: for `0 < h < 1` and `0 < θ`,
probability `p` is acceptable at `(h, θ)` if and only if `p` lies in
`(rfAdjustedThreshold h θ - rfToleranceAdjusted h θ,
  rfAdjustedThreshold h θ + rfToleranceAdjusted h θ)`. -/
theorem isOddsRatioAcceptable_iff_adjusted_interval {p h θ : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hθ : 0 < θ) :
    IsOddsRatioAcceptable p h θ ↔
      rfAdjustedThreshold h θ - rfToleranceAdjusted h θ < p ∧
        p < rfAdjustedThreshold h θ + rfToleranceAdjusted h θ := by
  rw [rfAdjustedThreshold_sub_rfToleranceAdjusted, rfAdjustedThreshold_add_rfToleranceAdjusted,
    isOddsRatioAcceptable_iff_mem_Ioo hh0 hh1 hθ]

/-- For `0 < h < 1` and `1 < θ`, `0 < rfToleranceConservative h θ`. -/
theorem rfToleranceConservative_pos {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    0 < rfToleranceConservative h θ :=
  lt_min (sub_pos.mpr (lt_acceptableUpperBound hh0 hh1 hθ))
    (sub_pos.mpr (acceptableLowerBound_lt_self hh0 hh1 hθ))

/-- For `0 < h < 1` and `1 < θ`, `0 < rfToleranceAdjusted h θ`. -/
theorem rfToleranceAdjusted_pos {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    0 < rfToleranceAdjusted h θ := by
  rw [rfToleranceAdjusted_def]
  have hlt := (acceptableLowerBound_lt_self hh0 hh1 hθ).trans (lt_acceptableUpperBound hh0 hh1 hθ)
  linarith

/-- Constraint-level conservative tolerance `ε_ℓ = min_m ε_{ℓ,m}` across `d > 0` thresholds. -/
noncomputable def rfConstraintTolerance {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (θ : ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    (fun m ↦ rfToleranceConservative (h m) θ)

/-- Constraint-level midpoint tolerance `\tilde{ε}_ℓ = min_m \tilde{ε}_{ℓ,m}` across `d > 0`
thresholds. -/
noncomputable def rfConstraintToleranceAdjusted {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (θ : ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    (fun m ↦ rfToleranceAdjusted (h m) θ)

theorem rfConstraintTolerance_def {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (θ : ℝ) :
    rfConstraintTolerance hd h θ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun m ↦ rfToleranceConservative (h m) θ) := by rfl

theorem rfConstraintToleranceAdjusted_def {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (θ : ℝ) :
    rfConstraintToleranceAdjusted hd h θ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun m ↦ rfToleranceAdjusted (h m) θ) := by rfl

/-- `rfConstraintTolerance` bounds each threshold's conservative tolerance from below. -/
theorem rfConstraintTolerance_le {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (θ : ℝ) (m : Fin d) :
    rfConstraintTolerance hd h θ ≤ rfToleranceConservative (h m) θ :=
  Finset.inf'_le _ (Finset.mem_univ m)

/-- Greatest-lower-bound characterization of `rfConstraintTolerance`. -/
@[simp, grind =] theorem le_rfConstraintTolerance_iff {d : ℕ} {hd : 0 < d} {h : Fin d → ℝ}
    {θ c : ℝ} :
    c ≤ rfConstraintTolerance hd h θ ↔ ∀ m : Fin d, c ≤ rfToleranceConservative (h m) θ := by
  simp [rfConstraintTolerance]

/-- `rfConstraintToleranceAdjusted` bounds each threshold's midpoint tolerance from below. -/
theorem rfConstraintToleranceAdjusted_le {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (θ : ℝ) (m : Fin d) :
    rfConstraintToleranceAdjusted hd h θ ≤ rfToleranceAdjusted (h m) θ :=
  Finset.inf'_le _ (Finset.mem_univ m)

/-- Greatest-lower-bound characterization of `rfConstraintToleranceAdjusted`. -/
@[simp, grind =] theorem le_rfConstraintToleranceAdjusted_iff {d : ℕ} {hd : 0 < d} {h : Fin d → ℝ}
    {θ c : ℝ} :
    c ≤ rfConstraintToleranceAdjusted hd h θ ↔ ∀ m : Fin d, c ≤ rfToleranceAdjusted (h m) θ := by
  simp [rfConstraintToleranceAdjusted]

/-- When all `d > 0` thresholds lie in `(0, 1)` and `1 < θ`, `0 < rfConstraintTolerance hd h θ`. -/
theorem rfConstraintTolerance_pos {d : ℕ} (hd : 0 < d) {h : Fin d → ℝ} {θ : ℝ}
    (hh : ∀ m, 0 < h m ∧ h m < 1) (hθ : 1 < θ) :
    0 < rfConstraintTolerance hd h θ := by
  rw [rfConstraintTolerance_def, Finset.lt_inf'_iff]
  exact fun m _ ↦ rfToleranceConservative_pos (hh m).1 (hh m).2 hθ

/-- When all `d > 0` thresholds lie in `(0, 1)` and `1 < θ`,
`0 < rfConstraintToleranceAdjusted hd h θ`. -/
theorem rfConstraintToleranceAdjusted_pos {d : ℕ} (hd : 0 < d) {h : Fin d → ℝ} {θ : ℝ}
    (hh : ∀ m, 0 < h m ∧ h m < 1) (hθ : 1 < θ) :
    0 < rfConstraintToleranceAdjusted hd h θ := by
  rw [rfConstraintToleranceAdjusted_def, Finset.lt_inf'_iff]
  exact fun m _ ↦ rfToleranceAdjusted_pos (hh m).1 (hh m).2 hθ

/-! ### 2. Analytical properties of `\tilde{h}_m`, `E(h, θ)`, and `\tilde{E}(h, θ)` -/

private lemma rfAdjustedThreshold_sub_self_eq {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    rfAdjustedThreshold h θ - h =
      h * (1 - h) * (1 - 2 * h) * (θ - 1) ^ 2 /
        (2 * (h + θ * (1 - h)) * (h * (θ - 1) + 1)) := by
  have hdL : h + θ * (1 - h) ≠ 0 := (denomL_pos hh0 hh1 hθ).ne'
  have hdU : h * (θ - 1) + 1 ≠ 0 := (denomU_pos hh0 hh1 hθ).ne'
  rw [rfAdjustedThreshold_def, acceptableLowerBound_def, acceptableUpperBound_def]
  field_simp [hdL, hdU]; ring

@[simp, grind =] theorem rfAdjustedThreshold_zero_left (θ : ℝ) : rfAdjustedThreshold 0 θ = 0 := by
  simp [rfAdjustedThreshold]

/-- At `h = 1 / 2`, `rfAdjustedThreshold (1 / 2) θ = 1 / 2` for `0 < θ`. -/
theorem rfAdjustedThreshold_half_left {θ : ℝ} (hθ : 0 < θ) :
    rfAdjustedThreshold (1 / 2) θ = 1 / 2 := by
  have := rfAdjustedThreshold_sub_self_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hθ
  norm_num at this
  linarith

/-- At `h = 1`, `rfAdjustedThreshold 1 θ = 1` whenever `θ ≠ 0`. -/
theorem rfAdjustedThreshold_one_left {θ : ℝ} (hθ : θ ≠ 0) : rfAdjustedThreshold 1 θ = 1 := by
  rw [rfAdjustedThreshold_def, acceptableLowerBound_one_left, acceptableUpperBound_one_left hθ]
  norm_num

@[simp, grind =] theorem rfAdjustedThreshold_one_right (h : ℝ) : rfAdjustedThreshold h 1 = h := by
  rw [rfAdjustedThreshold_def, acceptableLowerBound_one_right, acceptableUpperBound_one_right]
  ring

/-- Below `1 / 2`, the adjusted threshold strictly exceeds `h`: for `0 < h < 1 / 2` and `1 < θ`,
`h < rfAdjustedThreshold h θ`. -/
theorem lt_rfAdjustedThreshold_of_lt_half {h θ : ℝ}
    (hh0 : 0 < h) (hh_half : h < 1 / 2) (hθ : 1 < θ) :
    h < rfAdjustedThreshold h θ := by
  have hh1 : h ≤ 1 := by linarith
  have hθ0 : 0 < θ := by linarith
  have hsub := rfAdjustedThreshold_sub_self_eq hh0.le hh1 hθ0
  have hdL : 0 < h + θ * (1 - h) := denomL_pos hh0.le hh1 hθ0
  have hdU : 0 < h * (θ - 1) + 1 := denomU_pos hh0.le hh1 hθ0
  have hnum : 0 < h * (1 - h) * (1 - 2 * h) * (θ - 1) ^ 2 :=
    mul_pos (mul_pos (mul_pos hh0 (by linarith)) (by linarith)) (sq_pos_of_pos (sub_pos.mpr hθ))
  have hpos : 0 < rfAdjustedThreshold h θ - h := by rw [hsub]; positivity
  linarith

/-- Above `1 / 2`, the adjusted threshold is strictly below `h`: for `1 / 2 < h < 1` and `1 < θ`,
`rfAdjustedThreshold h θ < h`. -/
theorem rfAdjustedThreshold_lt_of_half_lt {h θ : ℝ}
    (hh_half : 1 / 2 < h) (hh1 : h < 1) (hθ : 1 < θ) :
    rfAdjustedThreshold h θ < h := by
  have hh0 : 0 ≤ h := by linarith
  have hθ0 : 0 < θ := by linarith
  have hsub := rfAdjustedThreshold_sub_self_eq hh0 hh1.le hθ0
  have hdL : 0 < h + θ * (1 - h) := denomL_pos hh0 hh1.le hθ0
  have hdU : 0 < h * (θ - 1) + 1 := denomU_pos hh0 hh1.le hθ0
  have hnum : 0 < h * (1 - h) * (2 * h - 1) * (θ - 1) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by linarith) (sub_pos.mpr hh1)) (by linarith))
      (sq_pos_of_pos (sub_pos.mpr hθ))
  have hneg : rfAdjustedThreshold h θ - h < 0 := by
    rw [hsub]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

/-- Fixed points of `rfAdjustedThreshold` on `[0, 1]` for `1 < θ`:
`rfAdjustedThreshold h θ = h ↔ h = 0 ∨ h = 1 / 2 ∨ h = 1`. -/
theorem rfAdjustedThreshold_eq_self_iff {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 1 < θ) :
    rfAdjustedThreshold h θ = h ↔ h = 0 ∨ h = 1 / 2 ∨ h = 1 := by
  have hθ0 : 0 < θ := by linarith
  constructor
  · intro heq
    have hzero : rfAdjustedThreshold h θ - h = 0 := sub_eq_zero.mpr heq
    rw [rfAdjustedThreshold_sub_self_eq hh0 hh1 hθ0, div_eq_zero_iff] at hzero
    have hden : 2 * (h + θ * (1 - h)) * (h * (θ - 1) + 1) ≠ 0 := by
      have := denomL_pos hh0 hh1 hθ0
      have := denomU_pos hh0 hh1 hθ0
      positivity
    rcases hzero with hnum | hden_zero
    · have hsq : (θ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hθ.ne')
      have hprod : h * (1 - h) * (1 - 2 * h) = 0 := (mul_eq_zero.mp hnum).resolve_right hsq
      rcases mul_eq_zero.mp hprod with h12 | h3
      · rcases mul_eq_zero.mp h12 with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
    · exact absurd hden_zero hden
  · rintro (rfl | rfl | rfl)
    · exact rfAdjustedThreshold_zero_left θ
    · exact rfAdjustedThreshold_half_left hθ0
    · exact rfAdjustedThreshold_one_left hθ0.ne'

/-- For fixed `h ∈ (0, 1) \ {1 / 2}`, the threshold shift `|rfAdjustedThreshold h θ - h|` is
strictly increasing in `θ > 1`. -/
theorem abs_rfAdjustedThreshold_sub_strictMono_theta {h θ₁ θ₂ : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hh_half : h ≠ 1 / 2) (hθ₁ : 1 < θ₁) (hθ : θ₁ < θ₂) :
    |rfAdjustedThreshold h θ₁ - h| < |rfAdjustedThreshold h θ₂ - h| := by
  have hθ₂ : 1 < θ₂ := lt_trans hθ₁ hθ
  have habs_eq : ∀ θ : ℝ, 1 < θ →
      |rfAdjustedThreshold h θ - h| =
        (h * (1 - h) * |1 - 2 * h|) /
          (2 * (1 - h + 1 / (θ - 1)) * (h + 1 / (θ - 1))) := by
    intro θ hθ'
    have hθ0 : 0 < θ := by linarith
    have hdL : 0 < h + θ * (1 - h) := denomL_pos hh0.le hh1.le hθ0
    have hdU : 0 < h * (θ - 1) + 1 := denomU_pos hh0.le hh1.le hθ0
    have hsub : 0 < θ - 1 := sub_pos.mpr hθ'
    rw [rfAdjustedThreshold_sub_self_eq hh0.le hh1.le hθ0, abs_div, abs_mul, abs_mul, abs_mul,
      abs_of_pos hh0, abs_of_pos (sub_pos.mpr hh1), abs_of_pos (sq_pos_of_pos hsub),
      abs_of_pos (by positivity : 0 < 2 * (h + θ * (1 - h)) * (h * (θ - 1) + 1))]
    have hden_id : 2 * (1 - h + 1 / (θ - 1)) * (h + 1 / (θ - 1)) * (θ - 1) ^ 2 =
        2 * (h + θ * (1 - h)) * (h * (θ - 1) + 1) := by
      field_simp [hsub.ne']; ring
    rw [← hden_id, mul_div_mul_right _ _ (pow_ne_zero 2 hsub.ne')]
  rw [habs_eq θ₁ hθ₁, habs_eq θ₂ hθ₂]
  have hnum : 0 < h * (1 - h) * |1 - 2 * h| :=
    mul_pos (mul_pos hh0 (sub_pos.mpr hh1)) (abs_pos.mpr (by intro heq; apply hh_half; linarith))
  have hu : 1 / (θ₂ - 1) < 1 / (θ₁ - 1) :=
    one_div_lt_one_div_of_lt (sub_pos.mpr hθ₁) (sub_lt_sub_right hθ 1)
  have hu₂_pos : 0 < 1 / (θ₂ - 1) := one_div_pos.mpr (sub_pos.mpr hθ₂)
  have hprod_lt : (1 - h + 1 / (θ₂ - 1)) * (h + 1 / (θ₂ - 1)) <
      (1 - h + 1 / (θ₁ - 1)) * (h + 1 / (θ₁ - 1)) :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have hden₂_pos : 0 < 2 * (1 - h + 1 / (θ₂ - 1)) * (h + 1 / (θ₂ - 1)) := by
    have : 0 < 1 - h := sub_pos.mpr hh1
    positivity
  rw [div_lt_div_iff₀ (by linarith) hden₂_pos]
  exact mul_lt_mul_of_pos_left (by linarith) hnum

@[simp, grind =] theorem rfToleranceConservative_zero_left (θ : ℝ) :
    rfToleranceConservative 0 θ = 0 := by simp [rfToleranceConservative]

@[simp, grind =] theorem rfToleranceAdjusted_zero_left (θ : ℝ) :
    rfToleranceAdjusted 0 θ = 0 := by simp [rfToleranceAdjusted]

/-- At `h = 1`, `rfToleranceConservative 1 θ = 0` whenever `θ ≠ 0`. -/
theorem rfToleranceConservative_one_left {θ : ℝ} (hθ : θ ≠ 0) :
    rfToleranceConservative 1 θ = 0 := by
  rw [rfToleranceConservative_def, acceptableLowerBound_one_left,
    acceptableUpperBound_one_left hθ, sub_self, min_self]

/-- At `h = 1`, `rfToleranceAdjusted 1 θ = 0` whenever `θ ≠ 0`. -/
theorem rfToleranceAdjusted_one_left {θ : ℝ} (hθ : θ ≠ 0) : rfToleranceAdjusted 1 θ = 0 := by
  rw [rfToleranceAdjusted_def, acceptableLowerBound_one_left, acceptableUpperBound_one_left hθ]
  ring

private lemma continuousAt_acceptableLowerBound {h₀ θ : ℝ} (hd : h₀ + θ * (1 - h₀) ≠ 0) :
    ContinuousAt (fun h ↦ acceptableLowerBound h θ) h₀ := by
  have heq : (fun h ↦ acceptableLowerBound h θ) = fun h ↦ h / (h + θ * (1 - h)) :=
    funext fun h ↦ acceptableLowerBound_def h θ
  rw [heq]
  exact continuousAt_id.div
    (continuousAt_id.add (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))) hd

private lemma continuousAt_acceptableUpperBound {h₀ θ : ℝ} (hd : h₀ * (θ - 1) + 1 ≠ 0) :
    ContinuousAt (fun h ↦ acceptableUpperBound h θ) h₀ := by
  have heq : (fun h ↦ acceptableUpperBound h θ) = fun h ↦ (θ * h) / (h * (θ - 1) + 1) :=
    funext fun h ↦ acceptableUpperBound_def h θ
  rw [heq]
  exact (continuousAt_const.mul continuousAt_id).div
    ((continuousAt_id.mul continuousAt_const).add continuousAt_const) hd

/-- Limit of `rfToleranceConservative h θ` as `h → 0` for `θ ≠ 0`. -/
theorem tendsto_rfToleranceConservative_zero {θ : ℝ} (hθ : θ ≠ 0) :
    Filter.Tendsto (fun h ↦ rfToleranceConservative h θ) (nhds 0) (nhds 0) := by
  have hc : ContinuousAt (fun h ↦ rfToleranceConservative h θ) 0 := by
    have heq : (fun h ↦ rfToleranceConservative h θ) =
        fun h ↦ min (acceptableUpperBound h θ - h) (h - acceptableLowerBound h θ) :=
      funext fun h ↦ rfToleranceConservative_def h θ
    rw [heq]
    exact ((continuousAt_acceptableUpperBound (by norm_num)).sub continuousAt_id).min
      (continuousAt_id.sub (continuousAt_acceptableLowerBound (by simpa using hθ)))
  simpa [rfToleranceConservative_zero_left] using hc.tendsto

/-- Limit of `rfToleranceConservative h θ` as `h → 1` for `θ ≠ 0`. -/
theorem tendsto_rfToleranceConservative_one {θ : ℝ} (hθ : θ ≠ 0) :
    Filter.Tendsto (fun h ↦ rfToleranceConservative h θ) (nhds 1) (nhds 0) := by
  have hc : ContinuousAt (fun h ↦ rfToleranceConservative h θ) 1 := by
    have heq : (fun h ↦ rfToleranceConservative h θ) =
        fun h ↦ min (acceptableUpperBound h θ - h) (h - acceptableLowerBound h θ) :=
      funext fun h ↦ rfToleranceConservative_def h θ
    rw [heq]
    exact ((continuousAt_acceptableUpperBound (by simpa [sub_add_cancel] using hθ)).sub
      continuousAt_id).min (continuousAt_id.sub (continuousAt_acceptableLowerBound (by norm_num)))
  simpa [rfToleranceConservative_one_left hθ] using hc.tendsto

/-- Limit of `rfToleranceAdjusted h θ` as `h → 0` for `θ ≠ 0`. -/
theorem tendsto_rfToleranceAdjusted_zero {θ : ℝ} (hθ : θ ≠ 0) :
    Filter.Tendsto (fun h ↦ rfToleranceAdjusted h θ) (nhds 0) (nhds 0) := by
  have hc : ContinuousAt (fun h ↦ rfToleranceAdjusted h θ) 0 := by
    have heq : (fun h ↦ rfToleranceAdjusted h θ) =
        fun h ↦ (acceptableUpperBound h θ - acceptableLowerBound h θ) / 2 :=
      funext fun h ↦ rfToleranceAdjusted_def h θ
    rw [heq]
    exact ((continuousAt_acceptableUpperBound (by norm_num)).sub
      (continuousAt_acceptableLowerBound (by simpa using hθ))).div_const 2
  simpa [rfToleranceAdjusted_zero_left] using hc.tendsto

/-- Limit of `rfToleranceAdjusted h θ` as `h → 1` for `θ ≠ 0`. -/
theorem tendsto_rfToleranceAdjusted_one {θ : ℝ} (hθ : θ ≠ 0) :
    Filter.Tendsto (fun h ↦ rfToleranceAdjusted h θ) (nhds 1) (nhds 0) := by
  have hc : ContinuousAt (fun h ↦ rfToleranceAdjusted h θ) 1 := by
    have heq : (fun h ↦ rfToleranceAdjusted h θ) =
        fun h ↦ (acceptableUpperBound h θ - acceptableLowerBound h θ) / 2 :=
      funext fun h ↦ rfToleranceAdjusted_def h θ
    rw [heq]
    exact ((continuousAt_acceptableUpperBound (by simpa [sub_add_cancel] using hθ)).sub
      (continuousAt_acceptableLowerBound (by norm_num))).div_const 2
  simpa [rfToleranceAdjusted_one_left hθ] using hc.tendsto

private lemma acceptableLowerBound_one_sub_eq {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    acceptableLowerBound (1 - h) θ = 1 - acceptableUpperBound h θ := by
  have hdL : (1 - h) + θ * (1 - (1 - h)) ≠ 0 :=
    (denomL_pos (sub_nonneg.mpr hh1) (by linarith) hθ).ne'
  have hdU : h * (θ - 1) + 1 ≠ 0 := (denomU_pos hh0 hh1 hθ).ne'
  rw [acceptableLowerBound_def, acceptableUpperBound_def]
  field_simp [hdL, hdU]; ring

private lemma acceptableUpperBound_one_sub_eq {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    acceptableUpperBound (1 - h) θ = 1 - acceptableLowerBound h θ := by
  have hdU : (1 - h) * (θ - 1) + 1 ≠ 0 :=
    (denomU_pos (sub_nonneg.mpr hh1) (by linarith) hθ).ne'
  have hdL : h + θ * (1 - h) ≠ 0 := (denomL_pos hh0 hh1 hθ).ne'
  rw [acceptableLowerBound_def, acceptableUpperBound_def]
  field_simp [hdL, hdU]; ring

/-- Symmetry of `rfToleranceConservative` about `h = 1 / 2` on `0 ≤ h ≤ 1` for `0 < θ`. -/
theorem rfToleranceConservative_one_sub {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    rfToleranceConservative (1 - h) θ = rfToleranceConservative h θ := by
  rw [rfToleranceConservative_def, rfToleranceConservative_def,
    acceptableLowerBound_one_sub_eq hh0 hh1 hθ, acceptableUpperBound_one_sub_eq hh0 hh1 hθ]
  have h1 : 1 - acceptableLowerBound h θ - (1 - h) = h - acceptableLowerBound h θ := by ring
  have h2 : 1 - h - (1 - acceptableUpperBound h θ) = acceptableUpperBound h θ - h := by ring
  rw [h1, h2, min_comm]

/-- Symmetry of `rfToleranceAdjusted` about `h = 1 / 2` on `0 ≤ h ≤ 1` for `0 < θ`. -/
theorem rfToleranceAdjusted_one_sub {h θ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hθ : 0 < θ) :
    rfToleranceAdjusted (1 - h) θ = rfToleranceAdjusted h θ := by
  rw [rfToleranceAdjusted_def, rfToleranceAdjusted_def,
    acceptableLowerBound_one_sub_eq hh0 hh1 hθ, acceptableUpperBound_one_sub_eq hh0 hh1 hθ]
  ring

/-- The conservative tolerance never exceeds the midpoint tolerance:
`rfToleranceConservative h θ ≤ rfToleranceAdjusted h θ`. -/
theorem rfToleranceConservative_le_adjusted (h θ : ℝ) :
    rfToleranceConservative h θ ≤ rfToleranceAdjusted h θ := by
  rw [rfToleranceConservative_def, rfToleranceAdjusted_def]
  rcases le_total (acceptableUpperBound h θ - h) (h - acceptableLowerBound h θ) with hle | hle
  · rw [min_eq_left hle]; linarith
  · rw [min_eq_right hle]; linarith

/-- Consequently, the constraint-level conservative tolerance never exceeds the constraint-level
midpoint tolerance: `rfConstraintTolerance hd h θ ≤ rfConstraintToleranceAdjusted hd h θ`. -/
theorem rfConstraintTolerance_le_adjusted {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (θ : ℝ) :
    rfConstraintTolerance hd h θ ≤ rfConstraintToleranceAdjusted hd h θ :=
  le_rfConstraintToleranceAdjusted_iff.mpr fun m ↦
    (rfConstraintTolerance_le hd h θ m).trans (rfToleranceConservative_le_adjusted (h m) θ)

/-- Strict dominance off `{0, 1 / 2, 1}`: when `0 < h < 1`, `h ≠ 1 / 2`, and `1 < θ`,
`rfToleranceConservative h θ < rfToleranceAdjusted h θ`. -/
theorem rfToleranceConservative_lt_adjusted {h θ : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hh_half : h ≠ 1 / 2) (hθ : 1 < θ) :
    rfToleranceConservative h θ < rfToleranceAdjusted h θ := by
  have hne : rfAdjustedThreshold h θ ≠ h := by
    rw [ne_eq, rfAdjustedThreshold_eq_self_iff hh0.le hh1.le hθ]
    push Not
    exact ⟨hh0.ne', hh_half, hh1.ne⟩
  rw [rfToleranceConservative_def, rfToleranceAdjusted_def]
  rw [rfAdjustedThreshold_def] at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : acceptableUpperBound h θ - h < h - acceptableLowerBound h θ := by linarith
    rw [min_eq_left hmin.le]; linarith
  · have hmin : h - acceptableLowerBound h θ < acceptableUpperBound h θ - h := by linarith
    rw [min_eq_right hmin.le]; linarith

/-- Value of `rfToleranceConservative` at the midpoint `h = 1 / 2` for `1 ≤ θ`:
`rfToleranceConservative (1 / 2) θ = (θ - 1) / (2 * (θ + 1))`. -/
theorem rfToleranceConservative_half {θ : ℝ} (hθ : 1 ≤ θ) :
    rfToleranceConservative (1 / 2) θ = (θ - 1) / (2 * (θ + 1)) := by
  rw [rfToleranceConservative_eq_piecewise (by norm_num) (by norm_num) hθ]
  simp only [le_rfl, ↓reduceIte]
  have hden : (1 / 2 : ℝ) + θ * (1 - 1 / 2) ≠ 0 := by linarith
  have hden2 : 2 * (θ + 1) ≠ 0 := by linarith
  field_simp [hden, hden2]; ring

/-- Value of `rfToleranceAdjusted` at the midpoint `h = 1 / 2` for `0 < θ`:
`rfToleranceAdjusted (1 / 2) θ = (θ - 1) / (2 * (θ + 1))`. -/
theorem rfToleranceAdjusted_half {θ : ℝ} (hθ : 0 < θ) :
    rfToleranceAdjusted (1 / 2) θ = (θ - 1) / (2 * (θ + 1)) := by
  have h1 : (1 / 2 : ℝ) + θ * (1 - 1 / 2) = (θ + 1) / 2 := by ring
  have h2 : (1 / 2 : ℝ) * (θ - 1) + 1 = (θ + 1) / 2 := by ring
  have hd : θ + 1 ≠ 0 := by linarith
  rw [rfToleranceAdjusted_def, acceptableLowerBound_def, acceptableUpperBound_def, h1, h2]
  field_simp [hd]

/-- Global strict maximum of `rfToleranceAdjusted` at `h = 1 / 2`: for `0 ≤ h ≤ 1` with
`h ≠ 1 / 2` and `1 < θ`, `rfToleranceAdjusted h θ < (θ - 1) / (2 * (θ + 1))`. -/
theorem rfToleranceAdjusted_lt_half_val {h θ : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hh_half : h ≠ 1 / 2) (hθ : 1 < θ) :
    rfToleranceAdjusted h θ < (θ - 1) / (2 * (θ + 1)) := by
  have hθ0 : 0 < θ := by linarith
  have hdL : 0 < h + θ * (1 - h) := denomL_pos hh0 hh1 hθ0
  have hdU : 0 < h * (θ - 1) + 1 := denomU_pos hh0 hh1 hθ0
  rw [rfToleranceAdjusted_eq_formula hh0 hh1 hθ0,
    div_lt_div_iff₀ (by positivity) (by linarith : 0 < 2 * (θ + 1))]
  have hid : (θ - 1) * (2 * (h + θ * (1 - h)) * (h * (θ - 1) + 1)) -
      h * (1 - h) * (θ ^ 2 - 1) * (2 * (θ + 1)) =
      2 * (θ - 1) * (1 - 2 * h) ^ 2 * θ := by ring
  have hsq : 0 < (1 - 2 * h) ^ 2 := sq_pos_of_ne_zero (by intro heq; apply hh_half; linarith)
  have hpos : 0 < 2 * (θ - 1) * (1 - 2 * h) ^ 2 * θ :=
    mul_pos (mul_pos (by linarith) hsq) hθ0
  linarith

/-- Global strict maximum of `rfToleranceConservative` at `h = 1 / 2`: for `0 ≤ h ≤ 1` with
`h ≠ 1 / 2` and `1 < θ`, `rfToleranceConservative h θ < (θ - 1) / (2 * (θ + 1))`. -/
theorem rfToleranceConservative_lt_half_val {h θ : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hh_half : h ≠ 1 / 2) (hθ : 1 < θ) :
    rfToleranceConservative h θ < (θ - 1) / (2 * (θ + 1)) :=
  (rfToleranceConservative_le_adjusted h θ).trans_lt
    (rfToleranceAdjusted_lt_half_val hh0 hh1 hh_half hθ)

/-- Whenever `0 < h < 1`, `1 < θ`, and `p` is unacceptable at `(h, θ)`, the adjusted threshold
satisfies `rfAdjustedThreshold h θ < p`. -/
theorem rfAdjustedThreshold_lt_of_unacceptable {p h θ : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) (hu : IsOddsRatioUnacceptable p h θ) :
    rfAdjustedThreshold h θ < p := by
  have hle : acceptableUpperBound h θ ≤ p :=
    (isOddsRatioUnacceptable_iff_acceptableUpperBound_le hh0 hh1 (by linarith)).mp hu
  have hlt : acceptableLowerBound h θ < acceptableUpperBound h θ :=
    (acceptableLowerBound_lt_self hh0 hh1 hθ).trans (lt_acceptableUpperBound hh0 hh1 hθ)
  rw [rfAdjustedThreshold_def]
  linarith

/-- Infeasibility preservation at the slippage-configuration threshold
`h_SC = slippageLowerThreshold p θ` for `0 < p < 1` and `1 < θ`: both `h_SC < p` and
`rfAdjustedThreshold h_SC θ < p`. -/
theorem slippageLowerThreshold_infeasible_and_adjusted_lt {p θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) :
    slippageLowerThreshold p θ < p ∧
      rfAdjustedThreshold (slippageLowerThreshold p θ) θ < p := by
  have hlt : slippageLowerThreshold p θ < p := slippageLowerThreshold_lt_self hp0 hp1 hθ
  refine ⟨hlt, rfAdjustedThreshold_lt_of_unacceptable
    (slippageLowerThreshold_pos hp0 hp1 hθ) (hlt.trans hp1) hθ
    (isOddsRatioUnacceptable_slippageLowerThreshold hp0 hp1 (by linarith))⟩

/-- Infeasibility preservation at the half-slippage threshold
`h_nonSC = slippageLowerThreshold p θ / 2` for `0 < p < 1` and `1 < θ`: both `h_nonSC < p` and
`rfAdjustedThreshold h_nonSC θ < p`. -/
theorem half_slippageLowerThreshold_infeasible_and_adjusted_lt {p θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) :
    slippageLowerThreshold p θ / 2 < p ∧
      rfAdjustedThreshold (slippageLowerThreshold p θ / 2) θ < p := by
  have hs_pos : 0 < slippageLowerThreshold p θ := slippageLowerThreshold_pos hp0 hp1 hθ
  have hs_lt : slippageLowerThreshold p θ < p := slippageLowerThreshold_lt_self hp0 hp1 hθ
  have hhalf_lt : slippageLowerThreshold p θ / 2 < p := by linarith
  have hu : IsOddsRatioUnacceptable p (slippageLowerThreshold p θ / 2) θ :=
    (isOddsRatioUnacceptable_iff_le_slippageLowerThreshold hp0 hp1 (by linarith)).mpr (by linarith)
  exact ⟨hhalf_lt,
    rfAdjustedThreshold_lt_of_unacceptable (by positivity) (hhalf_lt.trans hp1) hθ hu⟩

/-! ### 3. Procedure `\mathcal{RF}` for subjective probability constraints -/

/-- Batch mean `B_{i,ℓ,n}` of batch size `b` for 0-indexed batch `n`, averaging observations
`Y (b * n + j)` for `0 ≤ j < b`. -/
noncomputable def rfBatchMean {Ω : Type*} (b : ℕ) (Y : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range b, (Y (b * n + j) ω : ℝ)) / (b : ℝ)

/-- Cumulative average `\bar{B}_{i,ℓ}(r)` of the first `r` batch means of size `b`. -/
noncomputable def rfCumBatchMean {Ω : Type*} (b : ℕ) (Y : ℕ → Ω → ℤ) (r : ℕ) (ω : Ω) : ℝ :=
  (∑ n ∈ Finset.range r, rfBatchMean b Y n ω) / (r : ℝ)

/-- Unbiased sample variance `S_{i,ℓ}^2(n₀)` of the initial `n₀` batch means of size `b`. -/
noncomputable def rfSampleVariance {Ω : Type*} (b n₀ : ℕ) (Y : ℕ → Ω → ℤ) (ω : Ω) : ℝ :=
  (∑ n ∈ Finset.range n₀, (rfBatchMean b Y n ω - rfCumBatchMean b Y n₀ ω) ^ 2) / ((n₀ : ℝ) - 1)

theorem rfBatchMean_def {Ω : Type*} (b : ℕ) (Y : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    rfBatchMean b Y n ω = (∑ j ∈ Finset.range b, (Y (b * n + j) ω : ℝ)) / (b : ℝ) := by rfl

theorem rfCumBatchMean_def {Ω : Type*} (b : ℕ) (Y : ℕ → Ω → ℤ) (r : ℕ) (ω : Ω) :
    rfCumBatchMean b Y r ω = (∑ n ∈ Finset.range r, rfBatchMean b Y n ω) / (r : ℝ) := by rfl

theorem rfSampleVariance_def {Ω : Type*} (b n₀ : ℕ) (Y : ℕ → Ω → ℤ) (ω : Ω) :
    rfSampleVariance b n₀ Y ω =
      (∑ n ∈ Finset.range n₀, (rfBatchMean b Y n ω - rfCumBatchMean b Y n₀ ω) ^ 2) /
        ((n₀ : ℝ) - 1) := by rfl

private lemma sum_range_mul_add {α : Type*} [AddCommMonoid α] (f : ℕ → α) (b r : ℕ) :
    ∑ n ∈ Finset.range r, ∑ j ∈ Finset.range b, f (b * n + j) =
      ∑ k ∈ Finset.range (b * r), f k := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

/-- For `0 < b` and `0 < r`, the cumulative average of `r` batch means of size `b` equals the
overall sample mean of the first `b * r` base observations. -/
theorem rfCumBatchMean_eq_overall_mean {Ω : Type*} {b r : ℕ} (hb : 0 < b) (hr : 0 < r)
    (Y : ℕ → Ω → ℤ) (ω : Ω) :
    rfCumBatchMean b Y r ω = (∑ k ∈ Finset.range (b * r), (Y k ω : ℝ)) / ((b * r : ℕ) : ℝ) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [rfCumBatchMean_def]
  simp only [rfBatchMean_def, ← Finset.sum_div, Nat.cast_mul]
  rw [sum_range_mul_add (fun k ↦ (Y k ω : ℝ)) b r]
  field_simp [hb_ne, hr_ne]

/-- For `2 ≤ n₀`, the initial sample variance `rfSampleVariance b n₀ Y ω` is nonnegative. -/
theorem rfSampleVariance_nonneg {Ω : Type*} (b : ℕ) {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    (Y : ℕ → Ω → ℤ) (ω : Ω) : 0 ≤ rfSampleVariance b n₀ Y ω := by
  rw [rfSampleVariance_def]
  have hn₀_real : (2 : ℝ) ≤ (n₀ : ℝ) := Nat.ofNat_le_cast.mpr hn₀
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith)

/-- Continuation-region half-width `R(r_i; v, w, z)` for finite shape parameter `c : ℕ`. -/
noncomputable def rfContinuationRadius (n₀ r c : ℕ) (v w z : ℝ) : ℝ :=
  max 0 (((n₀ : ℝ) - 1) * w * z / v - (v / (2 * (c : ℝ))) * (r : ℝ))

/-- Stage-independent continuation-region half-width `R(r_i; v, w, z)` in the limiting `c = ∞`
regime. -/
noncomputable def rfContinuationRadiusInf (n₀ : ℕ) (v w z : ℝ) : ℝ :=
  max 0 (((n₀ : ℝ) - 1) * w * z / v)

theorem rfContinuationRadius_def (n₀ r c : ℕ) (v w z : ℝ) :
    rfContinuationRadius n₀ r c v w z =
      max 0 (((n₀ : ℝ) - 1) * w * z / v - (v / (2 * (c : ℝ))) * (r : ℝ)) := by rfl

theorem rfContinuationRadiusInf_def (n₀ : ℕ) (v w z : ℝ) :
    rfContinuationRadiusInf n₀ v w z = max 0 (((n₀ : ℝ) - 1) * w * z / v) := by rfl

/-- `rfContinuationRadius` is always nonnegative. -/
theorem rfContinuationRadius_nonneg (n₀ r c : ℕ) (v w z : ℝ) :
    0 ≤ rfContinuationRadius n₀ r c v w z := le_max_left _ _

/-- `rfContinuationRadiusInf` is always nonnegative. -/
theorem rfContinuationRadiusInf_nonneg (n₀ : ℕ) (v w z : ℝ) :
    0 ≤ rfContinuationRadiusInf n₀ v w z := le_max_left _ _

/-- As `c → ∞`, `rfContinuationRadius n₀ r c v w z` converges to `rfContinuationRadiusInf n₀ v w z`
at every stage `r`. -/
theorem tendsto_rfContinuationRadius_atTop (n₀ r : ℕ) (v w z : ℝ) :
    Filter.Tendsto (fun c : ℕ ↦ rfContinuationRadius n₀ r c v w z) Filter.atTop
      (nhds (rfContinuationRadiusInf n₀ v w z)) := by
  have h0 : Filter.Tendsto (fun c : ℕ ↦ (v / (2 * (c : ℝ))) * (r : ℝ)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun c : ℕ ↦ (2 * (c : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using (hinv.const_mul v).mul_const (r : ℝ)
  have hsub := tendsto_const_nhds.sub h0 (a := ((n₀ : ℝ) - 1) * w * z / v)
  simpa [rfContinuationRadius_def, rfContinuationRadiusInf_def, sub_zero] using
    (tendsto_const_nhds (x := (0 : ℝ))).max hsub

/-- For `0 ≤ v`, `rfContinuationRadius` is antitone in the sampling stage `r`. -/
theorem rfContinuationRadius_anti_stage (n₀ : ℕ) {r₁ r₂ : ℕ} (c : ℕ) {v : ℝ} (w z : ℝ)
    (hv : 0 ≤ v) (hr : r₁ ≤ r₂) :
    rfContinuationRadius n₀ r₂ c v w z ≤ rfContinuationRadius n₀ r₁ c v w z := by
  rw [rfContinuationRadius_def, rfContinuationRadius_def]
  have hcoef : 0 ≤ v / (2 * (c : ℝ)) := div_nonneg hv (by positivity)
  have hmul : (v / (2 * (c : ℝ))) * (r₁ : ℝ) ≤ (v / (2 * (c : ℝ))) * (r₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) hcoef
  exact max_le_max_left 0 (by linarith)

/-- Finite exhaustion of `rfContinuationRadius`: when `0 < v` and `0 < c`, the continuation radius
vanishes identically beyond some finite stage `R`. -/
theorem exists_rfContinuationRadius_eq_zero (n₀ : ℕ) {c : ℕ} {v : ℝ} (w z : ℝ)
    (hv : 0 < v) (hc : 0 < c) :
    ∃ R : ℕ, ∀ r ≥ R, rfContinuationRadius n₀ r c v w z = 0 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hslope : 0 < v / (2 * (c : ℝ)) := div_pos hv (by positivity)
  obtain ⟨R, hR⟩ := exists_nat_gt ((((n₀ : ℝ) - 1) * w * z / v) / (v / (2 * (c : ℝ))))
  refine ⟨R, fun r hr ↦ ?_⟩
  rw [rfContinuationRadius_def, max_eq_left_iff]
  have hlt : ((n₀ : ℝ) - 1) * w * z / v < (R : ℝ) * (v / (2 * (c : ℝ))) :=
    (div_lt_iff₀ hslope).mp hR
  have hle : (R : ℝ) * (v / (2 * (c : ℝ))) ≤ (r : ℝ) * (v / (2 * (c : ℝ))) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hslope.le
  linarith [mul_comm (r : ℝ) (v / (2 * (c : ℝ)))]

/-- Finite-`c` calibration function `g(η)` for Procedure `\mathcal{RF}`. -/
noncomputable def rfCalibrationFinite (n₀ c : ℕ) (η : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 c,
    (-1 : ℝ) ^ (j + 1) * (1 - (if j = c then (1 / 2 : ℝ) else 0)) *
      (1 + (2 * η * ((2 * c - j : ℕ) : ℝ) * (j : ℝ)) / (c : ℝ)) ^ (-(((n₀ : ℝ) - 1) / 2))

/-- Limiting `c = ∞` integral calibration function `g(η)` for Procedure `\mathcal{RF}`. -/
noncomputable def rfCalibrationInf (n₀ : ℕ) (η : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (1 / (1 + Real.exp (2 * η * x))) *
      (1 / ((2 : ℝ) ^ (((n₀ : ℝ) - 1) / 2) * Real.Gamma (((n₀ : ℝ) - 1) / 2))) *
      x ^ (((n₀ : ℝ) - 1) / 2 - 1) * Real.exp (-x / 2)

theorem rfCalibrationFinite_def (n₀ c : ℕ) (η : ℝ) :
    rfCalibrationFinite n₀ c η =
      ∑ j ∈ Finset.Icc 1 c,
        (-1 : ℝ) ^ (j + 1) * (1 - (if j = c then (1 / 2 : ℝ) else 0)) *
          (1 + (2 * η * ((2 * c - j : ℕ) : ℝ) * (j : ℝ)) / (c : ℝ)) ^
            (-(((n₀ : ℝ) - 1) / 2)) := by rfl

theorem rfCalibrationInf_def (n₀ : ℕ) (η : ℝ) :
    rfCalibrationInf n₀ η =
      ∫ x in Set.Ioi (0 : ℝ),
        (1 / (1 + Real.exp (2 * η * x))) *
          (1 / ((2 : ℝ) ^ (((n₀ : ℝ) - 1) / 2) * Real.Gamma (((n₀ : ℝ) - 1) / 2))) *
          x ^ (((n₀ : ℝ) - 1) / 2 - 1) * Real.exp (-x / 2) := by rfl

private lemma alternating_half_tail_sum (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m + 1),
      (-1 : ℝ) ^ (j + 1) * (1 - (if j = m + 1 then (1 / 2 : ℝ) else 0)) = 1 / 2 := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)] at ih
    have hsum_eq : ∑ j ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ (j + 1) * (1 - if j = m + 2 then (1 / 2 : ℝ) else 0) =
      ∑ j ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ (j + 1) * (1 - if j = m + 1 then (1 / 2 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      have h1 : j ≠ m + 2 := by omega
      have h2 : j ≠ m + 1 := by omega
      simp [h1, h2]
    have hne : m + 1 ≠ m + 2 := by omega
    rw [hsum_eq]
    simp only [hne, ↓reduceIte] at ih ⊢
    have hpow : (-1 : ℝ) ^ (m + 2 + 1) = -((-1 : ℝ) ^ (m + 1 + 1)) := by
      rw [pow_succ]; ring
    rw [hpow]
    linarith

/-- At `η = 0`, `rfCalibrationFinite n₀ c 0 = 1 / 2` for every positive integer `c`. -/
@[simp] theorem rfCalibrationFinite_zero (n₀ : ℕ) {c : ℕ} (hc : 0 < c) :
    rfCalibrationFinite n₀ c 0 = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [rfCalibrationFinite_def]
  simpa using alternating_half_tail_sum m

/-- Closed-form formula for `rfCalibrationFinite` at the standard choice `c = 1`. -/
@[simp, grind =] theorem rfCalibrationFinite_one (n₀ : ℕ) (η : ℝ) :
    rfCalibrationFinite n₀ 1 η = (1 / 2) * (1 + 2 * η) ^ (-(((n₀ : ℝ) - 1) / 2)) := by
  rw [rfCalibrationFinite_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, Nat.cast_one, mul_one, div_one]
  norm_num

/-- For `2 ≤ n₀`, `rfCalibrationFinite n₀ 1` is strictly decreasing on `[0, ∞)`, confirming that
smaller error budgets `β_ℓ` require strictly larger calibration parameters `η_ℓ`. -/
theorem strictAntiOn_rfCalibrationFinite_one {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    StrictAntiOn (rfCalibrationFinite n₀ 1) (Set.Ici 0) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have h1 : 0 ≤ η₁ := hη₁
  have h2 : 0 ≤ η₂ := hη₂
  have hexp_pos : 0 < ((n₀ : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (n₀ : ℝ) := Nat.ofNat_le_cast.mpr hn₀
    linarith
  rw [rfCalibrationFinite_one, rfCalibrationFinite_one,
    Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
  have hrpow : (1 + 2 * η₁) ^ (((n₀ : ℝ) - 1) / 2) < (1 + 2 * η₂) ^ (((n₀ : ℝ) - 1) / 2) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) hexp_pos
  have hrpow_pos : 0 < (1 + 2 * η₁) ^ (((n₀ : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hinv := inv_strictAnti₀ hrpow_pos hrpow
  linarith

/-- Closed-form `c = 1` calibration parameter `η_ℓ` solving `g(η_ℓ) = β`. -/
noncomputable def rfCalibrationParamOne (n₀ : ℕ) (β : ℝ) : ℝ :=
  ((2 * β) ^ (-2 / ((n₀ : ℝ) - 1)) - 1) / 2

theorem rfCalibrationParamOne_def (n₀ : ℕ) (β : ℝ) :
    rfCalibrationParamOne n₀ β = ((2 * β) ^ (-2 / ((n₀ : ℝ) - 1)) - 1) / 2 := by rfl

/-- For `2 ≤ n₀` and `0 < β < 1 / 2`, `0 < rfCalibrationParamOne n₀ β`. -/
theorem rfCalibrationParamOne_pos {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {β : ℝ}
    (hβ0 : 0 < β) (hβ_half : β < 1 / 2) : 0 < rfCalibrationParamOne n₀ β := by
  have hn₀_real : (2 : ℝ) ≤ (n₀ : ℝ) := Nat.ofNat_le_cast.mpr hn₀
  have hexp_pos : 0 < 2 / ((n₀ : ℝ) - 1) := div_pos (by norm_num) (by linarith)
  have hrpow_lt : (2 * β) ^ (2 / ((n₀ : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) hexp_pos
  have hrpow_pos : 0 < (2 * β) ^ (2 / ((n₀ : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hgt_one : 1 < (2 * β) ^ (-2 / ((n₀ : ℝ) - 1)) := by
    have hneg : -2 / ((n₀ : ℝ) - 1) = -(2 / ((n₀ : ℝ) - 1)) := neg_div _ _
    rw [hneg, Real.rpow_neg (by linarith)]
    exact one_lt_inv₀ hrpow_pos |>.mpr hrpow_lt
  rw [rfCalibrationParamOne_def]
  linarith

/-- For `2 ≤ n₀` and `0 < β ≤ 1 / 2`, `0 ≤ rfCalibrationParamOne n₀ β`. -/
theorem rfCalibrationParamOne_nonneg {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {β : ℝ}
    (hβ0 : 0 < β) (hβ_half : β ≤ 1 / 2) : 0 ≤ rfCalibrationParamOne n₀ β := by
  rcases eq_or_lt_of_le hβ_half with rfl | hlt
  · simp [rfCalibrationParamOne_def]
  · exact (rfCalibrationParamOne_pos hn₀ hβ0 hlt).le

/-- Exact calibration identity at `c = 1`: for `2 ≤ n₀` and `0 < β`,
`rfCalibrationFinite n₀ 1 (rfCalibrationParamOne n₀ β) = β`. -/
theorem rfCalibrationFinite_one_rfCalibrationParamOne {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {β : ℝ}
    (hβ : 0 < β) :
    rfCalibrationFinite n₀ 1 (rfCalibrationParamOne n₀ β) = β := by
  have hn₀_real : (2 : ℝ) ≤ (n₀ : ℝ) := Nat.ofNat_le_cast.mpr hn₀
  have hsub_ne : (n₀ : ℝ) - 1 ≠ 0 := by linarith
  rw [rfCalibrationFinite_one, rfCalibrationParamOne_def]
  have h1 : 1 + 2 * (((2 * β) ^ (-2 / ((n₀ : ℝ) - 1)) - 1) / 2) =
      (2 * β) ^ (-2 / ((n₀ : ℝ) - 1)) := by ring
  have hexp : (-2 / ((n₀ : ℝ) - 1)) * (-(((n₀ : ℝ) - 1) / 2)) = 1 := by field_simp [hsub_ne]
  rw [h1, ← Real.rpow_mul (by linarith), hexp, Real.rpow_one]
  ring

/-- Unique nonnegative solution of `g(η) = β` at `c = 1`: for `2 ≤ n₀`, `0 ≤ η`, and
`0 < β ≤ 1 / 2`, `rfCalibrationFinite n₀ 1 η = β ↔ η = rfCalibrationParamOne n₀ β`. -/
theorem rfCalibrationFinite_one_eq_iff {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {η β : ℝ}
    (hη : 0 ≤ η) (hβ0 : 0 < β) (hβ_half : β ≤ 1 / 2) :
    rfCalibrationFinite n₀ 1 η = β ↔ η = rfCalibrationParamOne n₀ β := by
  constructor
  · intro heq
    rw [← rfCalibrationFinite_one_rfCalibrationParamOne hn₀ hβ0] at heq
    exact (strictAntiOn_rfCalibrationFinite_one hn₀).injOn hη
      (rfCalibrationParamOne_nonneg hn₀ hβ0 hβ_half) heq
  · rintro rfl
    exact rfCalibrationFinite_one_rfCalibrationParamOne hn₀ hβ0

/-- Stage-`r` feasibility declaration predicate for Procedure `\mathcal{RF}` at threshold `h`. -/
def rfStageFeasible {Ω : Type*} (b n₀ c r : ℕ) (ε η h : ℝ) (Y : ℕ → Ω → ℤ) (ω : Ω) : Prop :=
  n₀ ≤ r ∧
    rfCumBatchMean b Y r ω +
      rfContinuationRadius n₀ r c ε η (rfSampleVariance b n₀ Y ω) / (r : ℝ) ≤ h

/-- Stage-`r` infeasibility declaration predicate for Procedure `\mathcal{RF}` at threshold `h`. -/
def rfStageInfeasible {Ω : Type*} (b n₀ c r : ℕ) (ε η h : ℝ) (Y : ℕ → Ω → ℤ) (ω : Ω) : Prop :=
  n₀ ≤ r ∧
    h ≤ rfCumBatchMean b Y r ω -
      rfContinuationRadius n₀ r c ε η (rfSampleVariance b n₀ Y ω) / (r : ℝ)

theorem rfStageFeasible_def {Ω : Type*} (b n₀ c r : ℕ) (ε η h : ℝ) (Y : ℕ → Ω → ℤ) (ω : Ω) :
    rfStageFeasible b n₀ c r ε η h Y ω =
      (n₀ ≤ r ∧
        rfCumBatchMean b Y r ω +
          rfContinuationRadius n₀ r c ε η (rfSampleVariance b n₀ Y ω) / (r : ℝ) ≤ h) := by rfl

theorem rfStageInfeasible_def {Ω : Type*} (b n₀ c r : ℕ) (ε η h : ℝ) (Y : ℕ → Ω → ℤ) (ω : Ω) :
    rfStageInfeasible b n₀ c r ε η h Y ω =
      (n₀ ≤ r ∧
        h ≤ rfCumBatchMean b Y r ω -
          rfContinuationRadius n₀ r c ε η (rfSampleVariance b n₀ Y ω) / (r : ℝ)) := by rfl

@[simp, grind =] theorem rfStageFeasible_iff {Ω : Type*} {b n₀ c r : ℕ} {ε η h : ℝ}
    {Y : ℕ → Ω → ℤ} {ω : Ω} :
    rfStageFeasible b n₀ c r ε η h Y ω ↔
      n₀ ≤ r ∧
        rfCumBatchMean b Y r ω +
          rfContinuationRadius n₀ r c ε η (rfSampleVariance b n₀ Y ω) / (r : ℝ) ≤ h := Iff.rfl

@[simp, grind =] theorem rfStageInfeasible_iff {Ω : Type*} {b n₀ c r : ℕ} {ε η h : ℝ}
    {Y : ℕ → Ω → ℤ} {ω : Ω} :
    rfStageInfeasible b n₀ c r ε η h Y ω ↔
      n₀ ≤ r ∧
        h ≤ rfCumBatchMean b Y r ω -
          rfContinuationRadius n₀ r c ε η (rfSampleVariance b n₀ Y ω) / (r : ℝ) := Iff.rfl

/-- Whenever `0 < r` and the continuation radius at stage `r` is strictly positive, Procedure
`\mathcal{RF}` cannot simultaneously declare feasibility and infeasibility at threshold `h`. -/
theorem not_rfStageFeasible_and_infeasible {Ω : Type*} {b n₀ c r : ℕ} {ε η h : ℝ}
    {Y : ℕ → Ω → ℤ} {ω : Ω} (hr : 0 < r)
    (hR : 0 < rfContinuationRadius n₀ r c ε η (rfSampleVariance b n₀ Y ω)) :
    ¬ (rfStageFeasible b n₀ c r ε η h Y ω ∧ rfStageInfeasible b n₀ c r ε η h Y ω) := by
  rintro ⟨⟨_, hf⟩, ⟨_, hi⟩⟩
  have hpos : 0 < rfContinuationRadius n₀ r c ε η (rfSampleVariance b n₀ Y ω) / (r : ℝ) :=
    div_pos hR (Nat.cast_pos.mpr hr)
  linarith

end Papers.arxiv_2605_27237

end
