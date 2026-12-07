module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim,
and Yuwei Zhou, "Feasibility Determination for Subjective Probability Constraints",
arXiv:2605.27237 (v2), https://arxiv.org/abs/2605.27237. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_27237.Procedures

/-!
# Expected Stopping-Time Analysis, Slippage Formulas, and Table 1 Benchmarks

This module formalizes the analytical expected stopping-time theory, slippage-configuration
identities, Table 1 rational benchmarks, and formal counterexample witnesses and repairs for two
Section 5.1 discrepancies in Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim, and Yuwei Zhou,
*Feasibility Determination for Subjective Probability Constraints* (`arXiv:2605.27237v2`).

## Main declarations

* `berf_expected_stopping_time`: finiteness and exact closed-form expectation
  `(∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U h ω) ∂P).toReal =`
  `berfExpectedStoppingFormula p h H` for sequential Bernoulli observations `Y` and independent
  `[0, 1]`-uniform variables `U`.
* `berfExpectedStoppingFormula_pos`, `berfExpectedStoppingFormula_one`,
  `berfExpectedStoppingFormula_eq_geom_sum`, `tendsto_berfExpectedStoppingFormula_nhds_self`:
  strict positivity across all regimes, `H = 1` reciprocal-rate formula, removable-singularity
  geometric-sum representation, and continuity across the zero-drift threshold `h = p`.
* `berfExpectedStoppingFormula_slippage_lt`,
  `berfExpectedStoppingFormula_slippageUpperThreshold`,
  `berfExpectedStoppingFormula_slippage_gt`,
  `berfExpectedStoppingFormula_slippageLowerThreshold`,
  `berfExpectedStoppingFormula_slippage_piecewise`: expected stopping-time identities in both
  desirable (`p < h`) and unacceptable (`h < p`) slippage configurations, together with the unified
  piecewise and absolute-drift formulas.
* `paperLiteralSlippageIntermediate`, `erratum_slippage_intermediate_neg_of_gt`,
  `erratum_table1_row7_stopping_witness`: the literal intermediate slippage expression in
  Section 5.1 of `arXiv:2605.27237v2`, proof that it equals
  `-berfExpectedStoppingFormula p h H < 0` throughout the unacceptable slippage regime `h < p`,
  and a self-contained probability-space counterexample at the Table 1 row 7 benchmark parameters
  (`p = 1 / 2`, `θ = 3 / 2`, `α = 1 / 20`, `h = 2 / 5`, `H = 8`, true expectation
  `504400 / 6817 ≈ 73.991`).
* `erratum_worst_case_stopping_time_not_maximized_at_self`,
  `erratum_table1_row6_worst_case_witness`, `berfExpectedStoppingFormula_half_le_self`: exact
  rational and probability-space refutations of unrestricted zero-drift maximality (`h = p`) when
  `p ≠ 1 / 2` (including at the Table 1 row 6 parameters `p = 3 / 20`, `H = 8`), alongside global
  maximality at `h = 1 / 2` when `p = 1 / 2`.
* `table1_stopping_p015_h015_theta12`, `table1_stopping_p050_h050_theta12`,
  `table1_stopping_p015_h015_theta15`, `table1_stopping_p050_h050_theta15`,
  `table1_stopping_p050_sc_theta15`: exact rational evaluations of Table 1 theoretical stopping
  times.

## Source correspondence

Anchored to `BRFRecycleFeasibility_arXiv2.tex` (`arXiv:2605.27237v2`):

* Section 5.1 (Equation (10) and zero-drift discussion): `berf_expected_stopping_time`,
  `berfExpectedStoppingFormula_pos`, `berfExpectedStoppingFormula_one`,
  `berfExpectedStoppingFormula_eq_geom_sum`, `continuousAt_berfExpectedStoppingFormula_self`,
  `tendsto_berfExpectedStoppingFormula_nhds_self`,
  `erratum_worst_case_stopping_time_not_maximized_at_self`,
  `erratum_table1_row6_worst_case_witness`, `berfExpectedStoppingFormula_half_le_self`.
* Section 5.1 (slippage-configuration display):
  `berfExpectedStoppingFormula_slippage_lt`, `berfExpectedStoppingFormula_slippageUpperThreshold`,
  `berfExpectedStoppingFormula_slippage_gt`, `berfExpectedStoppingFormula_slippageLowerThreshold`,
  `berfExpectedStoppingFormula_slippage_piecewise`, `berfExpectedStoppingFormula_slippage_abs`,
  `paperLiteralSlippageIntermediate`, `erratum_slippage_intermediate_neg_of_gt`,
  `erratum_table1_row7_stopping_witness`.
* Section 5.1 (Table 1):
  `table1_stopping_p015_h015_theta12`, `table1_stopping_p050_h050_theta12`,
  `table1_stopping_p015_h015_theta15`, `table1_stopping_p050_h050_theta15`,
  `table1_stopping_p050_sc_theta15`.

## Formalization notes

Two statement discrepancies in Section 5.1 (`BRFRecycleFeasibility_arXiv2.tex`,
`arXiv:2605.27237v2`) are documented in `README.md#formalization-notes`:
1. The intermediate slippage display writes `(H / (p - h)) * [2 * ((1 - θ^H) / (1 - θ^(2H))) - 1]`
   prior to the two-branch piecewise display. For `p > h` and `(p (1 - h)) / ((1 - p) h) = θ > 1`,
   the walk odds ratio is `θ⁻¹` rather than `θ`, so the literal intermediate expression evaluates to
   `-berfExpectedStoppingFormula p h H < 0` (`erratum_slippage_intermediate_neg_of_gt`,
   `erratum_table1_row7_stopping_witness`).
2. The paragraph following the slippage-configuration display states unconditionally that the
   expected stopping time is longest when `p` and `h` coincide; this holds at `p = 1 / 2`
   (`berfExpectedStoppingFormula_half_le_self`), whereas for `p ≠ 1 / 2`,
   `h ↦ berfExpectedStoppingFormula p h H` is not maximized at `h = p`
   (`erratum_worst_case_stopping_time_not_maximized_at_self`,
   `erratum_table1_row6_worst_case_witness`).
-/

public section

namespace Papers.arxiv_2605_27237

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### 1. Process expectation and analytical properties of `berfExpectedStoppingFormula` -/

/-- Process-level finiteness and exact closed-form expectation of `berfStoppingTime` for sequential
Bernoulli observations `Y` with success probability `p ∈ (0, 1)` and independent `[0, 1]`-uniform
random numbers `U` at threshold `h ∈ (0, 1)` and barrier height `H > 0`. -/
theorem berf_expected_stopping_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) {H : ℕ} (hH : 0 < H) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U h ω) ∂P) ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U h ω) ∂P).toReal =
        berfExpectedStoppingFormula (p : ℝ) h H := by
  refine ⟨?_, toReal_lintegral_berfStoppingTime hp0 hp1 hh0 hh1 hH
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep⟩
  simp_rw [berfStoppingTime_def, berfWalk_def]
  exact lintegral_hittingAfter_partialSums_sub_dummyBernoulli_ne_top hh0 hh1 hH
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

/-- For all `0 < p < 1`, `0 < h < 1`, and `0 < H`, `0 < berfExpectedStoppingFormula p h H`. -/
theorem berfExpectedStoppingFormula_pos {p h : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    0 < berfExpectedStoppingFormula p h H := by
  rcases lt_trichotomy p h with hlt | rfl | hgt
  · rw [berfExpectedStoppingFormula_of_ne_simplified hp0 hp1 hh0 hh1 hlt.ne hH]
    set ρ : ℝ := ((1 - p) * h) / (p * (1 - h))
    have hqPos : 0 < p * (1 - h) := mul_pos hp0 (sub_pos.mpr hh1)
    have hρ_gt : 1 < ρ := by
      rw [one_lt_div hqPos]
      linarith
    have hρ_pos : 0 < ρ := by linarith
    have hpow_gt : 1 < ρ ^ H := one_lt_pow₀ hρ_gt hH.ne'
    have h1 : (H : ℝ) / (p - h) < 0 :=
      div_neg_of_pos_of_neg (Nat.cast_pos.mpr hH) (sub_neg.mpr hlt)
    have h2 : (1 - ρ ^ H) / (1 + ρ ^ H) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    exact mul_pos_of_neg_of_neg h1 h2
  · rw [berfExpectedStoppingFormula_of_eq rfl H]
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  · rw [berfExpectedStoppingFormula_of_ne_simplified hp0 hp1 hh0 hh1 hgt.ne' hH]
    set ρ : ℝ := ((1 - p) * h) / (p * (1 - h))
    have hqPos : 0 < p * (1 - h) := mul_pos hp0 (sub_pos.mpr hh1)
    have hρ_pos : 0 < ρ := div_pos (mul_pos (sub_pos.mpr hp1) hh0) hqPos
    have hρ_lt : ρ < 1 := by
      rw [div_lt_one hqPos]
      linarith
    have hpow_lt : ρ ^ H < 1 := pow_lt_one₀ hρ_pos.le hρ_lt hH.ne'
    have h1 : 0 < (H : ℝ) / (p - h) :=
      div_pos (Nat.cast_pos.mpr hH) (sub_pos.mpr hgt)
    have h2 : 0 < (1 - ρ ^ H) / (1 + ρ ^ H) :=
      div_pos (by linarith) (by positivity)
    exact mul_pos h1 h2

/-- At barrier height `H = 1`, for all `0 < p < 1` and `0 < h < 1`, the expected stopping time is
the reciprocal of the combined nonzero step probability `p (1 - h) + (1 - p) h`. -/
theorem berfExpectedStoppingFormula_one {p h : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hh0 : 0 < h) (hh1 : h < 1) :
    berfExpectedStoppingFormula p h 1 = 1 / (p * (1 - h) + (1 - p) * h) := by
  have hqPos : 0 < p * (1 - h) := mul_pos hp0 (sub_pos.mpr hh1)
  have hqNeg : 0 < (1 - p) * h := mul_pos (sub_pos.mpr hp1) hh0
  by_cases heq : p = h
  · subst heq
    rw [berfExpectedStoppingFormula_of_eq rfl 1, Nat.cast_one]
    field_simp [hqPos.ne']; ring
  · rw [berfExpectedStoppingFormula_of_ne_simplified hp0 hp1 hh0 hh1 heq Nat.one_pos,
      Nat.cast_one, pow_one]
    have hsub : p - h ≠ 0 := sub_ne_zero.mpr heq
    have hsum : p * (1 - h) + (1 - p) * h ≠ 0 := by linarith
    have h1 : 1 - ((1 - p) * h) / (p * (1 - h)) = (p - h) / (p * (1 - h)) := by
      field_simp [hqPos.ne']; ring
    have h2 : 1 + ((1 - p) * h) / (p * (1 - h)) =
        (p * (1 - h) + (1 - p) * h) / (p * (1 - h)) := by
      field_simp [hqPos.ne']
    rw [h1, h2]
    field_simp [hqPos.ne', hsub, hsum]

/-- Removable-singularity geometric-sum representation of `berfExpectedStoppingFormula`: for all
`0 < p < 1`, `0 < h < 1`, and `0 < H` (including `p = h`),
`berfExpectedStoppingFormula p h H = H * (∑_{j < H} ρ^j) / (p * (1 - h) * (1 + ρ^H))` where
`ρ = ((1 - p) * h) / (p * (1 - h))`. -/
theorem berfExpectedStoppingFormula_eq_geom_sum {p h : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    berfExpectedStoppingFormula p h H =
      (H : ℝ) * (∑ j ∈ Finset.range H, (((1 - p) * h) / (p * (1 - h))) ^ j) /
        (p * (1 - h) * (1 + (((1 - p) * h) / (p * (1 - h))) ^ H)) := by
  have hqPos : 0 < p * (1 - h) := mul_pos hp0 (sub_pos.mpr hh1)
  have hqNeg : 0 < (1 - p) * h := mul_pos (sub_pos.mpr hp1) hh0
  by_cases heq : p = h
  · subst heq
    have hρ1 : ((1 - p) * p) / (p * (1 - p)) = 1 := by field_simp [hqPos.ne']
    rw [berfExpectedStoppingFormula_of_eq rfl H, hρ1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [hqPos.ne']; ring
  · rw [berfExpectedStoppingFormula_of_ne_simplified hp0 hp1 hh0 hh1 heq hH]
    set ρ : ℝ := ((1 - p) * h) / (p * (1 - h))
    have hρ_pos : 0 < ρ := div_pos hqNeg hqPos
    have h1_add : 1 + ρ ^ H ≠ 0 := by positivity
    have hsub : p - h ≠ 0 := sub_ne_zero.mpr heq
    have hgeom : 1 - ρ ^ H = (∑ j ∈ Finset.range H, ρ ^ j) * (1 - ρ) :=
      (geom_sum_mul_neg ρ H).symm
    have h1_sub_ρ : 1 - ρ = (p - h) / (p * (1 - h)) := by
      dsimp only [ρ]; field_simp [hqPos.ne']; ring
    rw [hgeom, h1_sub_ρ]
    field_simp [hqPos.ne', h1_add, hsub]

/-- Continuity of `h ↦ berfExpectedStoppingFormula p h H` at the zero-drift point `h = p` for
`0 < p < 1` and `0 < H`. -/
theorem continuousAt_berfExpectedStoppingFormula_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : ℕ} (hH : 0 < H) :
    ContinuousAt (fun h ↦ berfExpectedStoppingFormula p h H) p := by
  let g : ℝ → ℝ := fun h ↦
    (H : ℝ) * (∑ j ∈ Finset.range H, (((1 - p) * h) / (p * (1 - h))) ^ j) /
      (p * (1 - h) * (1 + (((1 - p) * h) / (p * (1 - h))) ^ H))
  have h_ev : g =ᶠ[nhds p] fun h ↦ berfExpectedStoppingFormula p h H := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with h hh
    exact (berfExpectedStoppingFormula_eq_geom_sum hp0 hp1 hh.1 hh.2 hH).symm
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp1
  have hqPos : p * (1 - p) ≠ 0 := (mul_pos hp0 hp_sub).ne'
  have hρ_cont : ContinuousAt (fun h ↦ ((1 - p) * h) / (p * (1 - h))) p :=
    (continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) hqPos
  have hsum_cont : ∀ n : ℕ, ContinuousAt
      (fun h ↦ ∑ j ∈ Finset.range n, (((1 - p) * h) / (p * (1 - h))) ^ j) p := fun n ↦ by
    induction n with
    | zero => simpa using continuousAt_const
    | succ n ih =>
      have heq : (fun h ↦ ∑ j ∈ Finset.range (n + 1), (((1 - p) * h) / (p * (1 - h))) ^ j) =
          fun h ↦ (∑ j ∈ Finset.range n, (((1 - p) * h) / (p * (1 - h))) ^ j) +
            (((1 - p) * h) / (p * (1 - h))) ^ n :=
        funext fun _ ↦ Finset.sum_range_succ _ n
      rw [heq]; exact ih.add (hρ_cont.pow n)
  have hden_ne : p * (1 - p) * (1 + (((1 - p) * p) / (p * (1 - p))) ^ H) ≠ 0 := by
    have : 0 < (((1 - p) * p) / (p * (1 - p))) :=
      div_pos (mul_pos hp_sub hp0) (mul_pos hp0 hp_sub)
    positivity
  have hg_cont : ContinuousAt g p :=
    (continuousAt_const.mul (hsum_cont H)).div
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
        (continuousAt_const.add (hρ_cont.pow H))) hden_ne
  exact hg_cont.congr h_ev

/-- Limit of `berfExpectedStoppingFormula p h H` as `h → p` for `0 < p < 1` and `0 < H`. -/
theorem tendsto_berfExpectedStoppingFormula_nhds_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : ℕ} (hH : 0 < H) :
    Filter.Tendsto (fun h ↦ berfExpectedStoppingFormula p h H) (nhds p)
      (nhds (berfExpectedStoppingFormula p p H)) :=
  (continuousAt_berfExpectedStoppingFormula_self hp0 hp1 hH).tendsto

/-! ### 2. Slippage-configuration expected stopping-time identities -/

/-- Expected stopping-time identities in the desirable slippage configuration (`p < h` and
`((1 - p) * h) / (p * (1 - h)) = θ`): both the unsimplified ratio expression and the simplified
`(1 - θ^H) / (1 + θ^H)` expression hold. -/
theorem berfExpectedStoppingFormula_slippage_lt {p h θ : ℝ}
    (hp0 : 0 < p) (hph : p < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H)
    (hsc : ((1 - p) * h) / (p * (1 - h)) = θ) :
    berfExpectedStoppingFormula p h H =
        ((H : ℝ) / (p - h)) * (2 * ((1 - θ ^ H) / (1 - θ ^ (2 * H))) - 1) ∧
      berfExpectedStoppingFormula p h H =
        ((H : ℝ) / (p - h)) * ((1 - θ ^ H) / (1 + θ ^ H)) := by
  refine ⟨?_, ?_⟩
  · rw [berfExpectedStoppingFormula_def, ite_eq_right hph.ne, hsc]
  · rw [berfExpectedStoppingFormula_of_ne_simplified hp0 (hph.trans hh1) (hp0.trans hph) hh1
      hph.ne hH, hsc]

/-- Expected stopping time at the upper slippage threshold `h = slippageUpperThreshold p θ` for
`0 < p < 1`, `1 < θ`, and `0 < H`. -/
theorem berfExpectedStoppingFormula_slippageUpperThreshold {p θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) {H : ℕ} (hH : 0 < H) :
    berfExpectedStoppingFormula p (slippageUpperThreshold p θ) H =
      ((H : ℝ) / (p - slippageUpperThreshold p θ)) * ((1 - θ ^ H) / (1 + θ ^ H)) := by
  have hph : p < slippageUpperThreshold p θ := lt_slippageUpperThreshold hp0 hp1 hθ
  have hh1 : slippageUpperThreshold p θ < 1 := slippageUpperThreshold_lt_one hp0 hp1 hθ
  have hsc : ((1 - p) * slippageUpperThreshold p θ) /
      (p * (1 - slippageUpperThreshold p θ)) = θ := by
    simpa only [mul_comm] using slippageUpperThreshold_odds_ratio hp0 hp1 (by linarith)
  exact (berfExpectedStoppingFormula_slippage_lt hp0 hph hh1 hH hsc).2

/-- Expected stopping-time identities in the unacceptable slippage configuration (`h < p` and
`(p * (1 - h)) / ((1 - p) * h) = θ`): the walk odds ratio is `θ⁻¹`, yielding both the repaired
`θ⁻¹` intermediate expression and the simplified `(θ^H - 1) / (θ^H + 1)` expression. -/
theorem berfExpectedStoppingFormula_slippage_gt {p h θ : ℝ}
    (hh0 : 0 < h) (hhp : h < p) (hp1 : p < 1) (hθ : 1 < θ) {H : ℕ} (hH : 0 < H)
    (hsc : (p * (1 - h)) / ((1 - p) * h) = θ) :
    berfExpectedStoppingFormula p h H =
        ((H : ℝ) / (p - h)) * (2 * ((1 - (θ⁻¹) ^ H) / (1 - (θ⁻¹) ^ (2 * H))) - 1) ∧
      berfExpectedStoppingFormula p h H =
        ((H : ℝ) / (p - h)) * ((θ ^ H - 1) / (θ ^ H + 1)) := by
  have hp0 : 0 < p := hh0.trans hhp
  have hh1 : h < 1 := hhp.trans hp1
  have hθ0 : 0 < θ := by linarith
  have hρ_inv : ((1 - p) * h) / (p * (1 - h)) = θ⁻¹ := by
    rw [← hsc, inv_div]
  refine ⟨?_, ?_⟩
  · rw [berfExpectedStoppingFormula_def, ite_eq_right hhp.ne', hρ_inv]
  · rw [berfExpectedStoppingFormula_of_ne_simplified hp0 hp1 hh0 hh1 hhp.ne' hH, hρ_inv, inv_pow]
    have hpow_pos : 0 < θ ^ H := pow_pos hθ0 H
    congr 1
    field_simp [hpow_pos.ne']

/-- Expected stopping time at the lower slippage threshold `h = slippageLowerThreshold p θ` for
`0 < p < 1`, `1 < θ`, and `0 < H`. -/
theorem berfExpectedStoppingFormula_slippageLowerThreshold {p θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : 1 < θ) {H : ℕ} (hH : 0 < H) :
    berfExpectedStoppingFormula p (slippageLowerThreshold p θ) H =
      ((H : ℝ) / (p - slippageLowerThreshold p θ)) * ((θ ^ H - 1) / (θ ^ H + 1)) := by
  have hh0 : 0 < slippageLowerThreshold p θ := slippageLowerThreshold_pos hp0 hp1 hθ
  have hhp : slippageLowerThreshold p θ < p := slippageLowerThreshold_lt_self hp0 hp1 hθ
  have hsc : (p * (1 - slippageLowerThreshold p θ)) /
      ((1 - p) * slippageLowerThreshold p θ) = θ := by
    simpa only [mul_comm] using slippageLowerThreshold_odds_ratio hp0 hp1 (by linarith)
  exact (berfExpectedStoppingFormula_slippage_gt hh0 hhp hp1 hθ hH hsc).2

/-- Unified piecewise expected stopping-time formula across both slippage configurations: for
`0 < p < 1`, `0 < h < 1`, `1 < θ`, and `0 < H`,
`berfExpectedStoppingFormula p h H` equals `(H / (p - h)) * ((1 - θ^H) / (1 + θ^H))` when `p < h`
and `(H / (p - h)) * ((θ^H - 1) / (θ^H + 1))` when `h < p`. -/
theorem berfExpectedStoppingFormula_slippage_piecewise {p h θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) {H : ℕ} (hH : 0 < H)
    (hsc : (p < h ∧ ((1 - p) * h) / (p * (1 - h)) = θ) ∨
      (h < p ∧ (p * (1 - h)) / ((1 - p) * h) = θ)) :
    berfExpectedStoppingFormula p h H =
      if p < h then ((H : ℝ) / (p - h)) * ((1 - θ ^ H) / (1 + θ ^ H))
      else ((H : ℝ) / (p - h)) * ((θ ^ H - 1) / (θ ^ H + 1)) := by
  rcases hsc with ⟨hph, hsc_lt⟩ | ⟨hhp, hsc_gt⟩
  · rw [ite_eq_left hph, (berfExpectedStoppingFormula_slippage_lt hp0 hph hh1 hH hsc_lt).2]
  · rw [ite_eq_right (not_lt_of_gt hhp),
      (berfExpectedStoppingFormula_slippage_gt hh0 hhp hp1 hθ hH hsc_gt).2]

/-- Symmetric absolute-drift form of the slippage expected stopping-time formula across both
branches: `berfExpectedStoppingFormula p h H = (H / |p - h|) * ((θ^H - 1) / (θ^H + 1))`. -/
theorem berfExpectedStoppingFormula_slippage_abs {p h θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) {H : ℕ} (hH : 0 < H)
    (hsc : (p < h ∧ ((1 - p) * h) / (p * (1 - h)) = θ) ∨
      (h < p ∧ (p * (1 - h)) / ((1 - p) * h) = θ)) :
    berfExpectedStoppingFormula p h H =
      ((H : ℝ) / |p - h|) * ((θ ^ H - 1) / (θ ^ H + 1)) := by
  have hθ0 : 0 < θ := by linarith
  have hden : 1 + θ ^ H ≠ 0 := by positivity
  rw [berfExpectedStoppingFormula_slippage_piecewise hp0 hp1 hh0 hh1 hθ hH hsc]
  rcases hsc with ⟨hph, _⟩ | ⟨hhp, _⟩
  · rw [ite_eq_left hph, abs_of_neg (sub_neg.mpr hph)]
    have hsub : p - h ≠ 0 := sub_ne_zero.mpr hph.ne
    have hden' : θ ^ H + 1 ≠ 0 := by positivity
    field_simp [hsub, hden, hden']; ring
  · rw [ite_eq_right (not_lt_of_gt hhp), abs_of_pos (sub_pos.mpr hhp)]

/-! ### 3. Formalization note and probability-space witness for the intermediate slippage display -/

/-- The unbranched rational expression
`(H / (p - h)) * (2 * ((1 - θ^H) / (1 - θ^(2 * H))) - 1)` substituting `θ` directly into the
non-zero-drift stopping-time formula. -/
noncomputable def paperLiteralSlippageIntermediate (p h θ : ℝ) (H : ℕ) : ℝ :=
  ((H : ℝ) / (p - h)) * (2 * ((1 - θ ^ H) / (1 - θ ^ (2 * H))) - 1)

theorem paperLiteralSlippageIntermediate_def (p h θ : ℝ) (H : ℕ) :
    paperLiteralSlippageIntermediate p h θ H =
      ((H : ℝ) / (p - h)) * (2 * ((1 - θ ^ H) / (1 - θ ^ (2 * H))) - 1) := by rfl

/-- Throughout the unacceptable slippage configuration (`0 < h < p < 1`, `1 < θ`, `0 < H`,
`(p * (1 - h)) / ((1 - p) * h) = θ`), `paperLiteralSlippageIntermediate p h θ H` is the exact
negative of `berfExpectedStoppingFormula p h H` and is strictly negative. -/
theorem erratum_slippage_intermediate_neg_of_gt {p h θ : ℝ}
    (hh0 : 0 < h) (hhp : h < p) (hp1 : p < 1) (hθ : 1 < θ) {H : ℕ} (hH : 0 < H)
    (hsc : (p * (1 - h)) / ((1 - p) * h) = θ) :
    paperLiteralSlippageIntermediate p h θ H = -berfExpectedStoppingFormula p h H ∧
      paperLiteralSlippageIntermediate p h θ H < 0 ∧
      paperLiteralSlippageIntermediate p h θ H ≠ berfExpectedStoppingFormula p h H := by
  have hp0 : 0 < p := hh0.trans hhp
  have hh1 : h < 1 := hhp.trans hp1
  have hθ0 : 0 < θ := by linarith
  have hpow_gt : 1 < θ ^ H := one_lt_pow₀ hθ hH.ne'
  have hsub_ne : 1 - θ ^ H ≠ 0 := by linarith
  have h1_add : 1 + θ ^ H ≠ 0 := by positivity
  have hsimp : 2 * ((1 - θ ^ H) / (1 - θ ^ (2 * H))) - 1 = (1 - θ ^ H) / (1 + θ ^ H) := by
    rw [show 2 * H = H * 2 by omega, pow_mul,
      show 1 - (θ ^ H) ^ 2 = (1 - θ ^ H) * (1 + θ ^ H) by ring, div_mul_eq_div_div,
      div_self hsub_ne]
    field_simp [h1_add]; ring
  have hneg_eq : paperLiteralSlippageIntermediate p h θ H = -berfExpectedStoppingFormula p h H := by
    rw [paperLiteralSlippageIntermediate_def, hsimp,
      (berfExpectedStoppingFormula_slippage_gt hh0 hhp hp1 hθ hH hsc).2]
    have hden' : θ ^ H + 1 = 1 + θ ^ H := add_comm _ _
    rw [hden']
    field_simp [h1_add, (sub_pos.mpr hhp).ne']; ring
  have hpos : 0 < berfExpectedStoppingFormula p h H :=
    berfExpectedStoppingFormula_pos hp0 hp1 hh0 hh1 hH
  exact ⟨hneg_eq, by linarith, by linarith⟩

/-- Self-contained probability-space witness at `α = 1 / 20`, `θ = 3 / 2`, `p = 1 / 2`,
`h = slippageLowerThreshold (1 / 2) (3 / 2) = 2 / 5`, and
`H = berfBarrierHeight (3 / 2) (1 / 20) = 8`: constructs an explicit probability space `(Ω, P)`
carrying independent i.i.d. Bernoulli observations `Y` and independent i.i.d. `[0, 1]`-uniform
random numbers `U`, on which the expected stopping time is `504400 / 6817 > 0` (`≈ 73.991`), whereas
`paperLiteralSlippageIntermediate` evaluates to `-504400 / 6817 < 0`. -/
theorem erratum_table1_row7_stopping_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let θ : ℝ := 3 / 2
    let α : ℝ := 1 / 20
    let h : ℝ := slippageLowerThreshold (p : ℝ) θ
    let H : ℕ := berfBarrierHeight θ α
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ),
      h = 2 / 5 ∧ H = 8 ∧ 0 < h ∧ h < (p : ℝ) ∧
      ((p : ℝ) * (1 - h)) / ((1 - (p : ℝ)) * h) = θ ∧
      (∀ n, Measurable (Y n)) ∧ iIndepFun Y P ∧
      (∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) ∧
      (∀ n, Measurable (U n)) ∧ iIndepFun U P ∧
      (∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P) ∧
      IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P ∧
      (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U h ω) ∂P) ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U h ω) ∂P).toReal = 504400 / 6817 ∧
      paperLiteralSlippageIntermediate (p : ℝ) h θ H = -504400 / 6817 := by
  intro p θ α h H
  let μ₀ : Measure ℝ := (volume : Measure ℝ)[|Set.Icc (0 : ℝ) 1]
  have hvol : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    cond_isProbabilityMeasure_of_finite (by simp [hvol]) (by simp [hvol])
  let P : Measure (ℕ × Bool → ℝ) := Measure.infinitePi (fun _ : ℕ × Bool ↦ μ₀)
  let U : ℕ → (ℕ × Bool → ℝ) → ℝ := fun n ω ↦ ω (n, true)
  let Y : ℕ → (ℕ × Bool → ℝ) → ℤ :=
    fun n ω ↦ dummyBernoulli (fun w : ℕ × Bool → ℝ ↦ w (n, false)) (p : ℝ) ω
  have hcoord_indep : iIndepFun (fun (q : ℕ × Bool) (ω : ℕ × Bool → ℝ) ↦ ω q) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ × Bool ↦ μ₀) (X := fun _ x ↦ x) (by fun_prop)
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦ measurable_pi_apply (n, true)
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦
    measurable_dummyBernoulli (measurable_pi_apply (n, false)) (p : ℝ)
  have hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P := fun n ↦
    (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ × Bool ↦ μ₀) (n, true)).hasLaw
  have hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P := fun n ↦
    hasLaw_dummyBernoulli
      ((_root_.measurePreserving_eval_infinitePi (fun _ : ℕ × Bool ↦ μ₀) (n, false)).hasLaw) p
  have hU_indep : iIndepFun U P :=
    iIndepFun.precomp (g := fun n : ℕ ↦ (n, true))
      (fun _ _ h ↦ (Prod.mk.inj h).1) hcoord_indep
  have hY_indep : iIndepFun Y P := by
    convert (iIndepFun.precomp (g := fun n : ℕ ↦ (n, false))
      (fun _ _ h ↦ (Prod.mk.inj h).1) hcoord_indep).comp
      (fun _ x ↦ dummyBernoulli id (p : ℝ) x)
      fun _ ↦ measurable_dummyBernoulli measurable_id (p : ℝ) using 2 with n
    ext ω; simp [Y, dummyBernoulli_def]; rfl
  have hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P := by
    let Φ : Bool → (ℕ × Bool → ℝ) → (ℕ → ℝ) := fun b ω n ↦ ω (n, b)
    have hΦ_indep : iIndepFun Φ P := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
      have hswap_inj : Function.Injective (fun s : (_ : Bool) × ℕ ↦ (s.2, s.1)) := by
        rintro ⟨b₁, n₁⟩ ⟨b₂, n₂⟩ heq; cases heq; rfl
      have hcurry : (fun (ω : ℕ × Bool → ℝ) (b : Bool) (n : ℕ) ↦ ω (n, b)) =
          (MeasurableEquiv.piCurry (fun (_ : Bool) (_ : ℕ) ↦ ℝ)) ∘
            fun (ω : ℕ × Bool → ℝ) (s : (_ : Bool) × ℕ) ↦ ω (s.2, s.1) := by
        ext ω b n; rfl
      rw [hcurry, ← Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_infinitePi_infinitePi_of_inj hswap_inj,
        Measure.infinitePi_map_piCurry (fun (_ : Bool) (_ : ℕ) ↦ μ₀)]
      congr 1; ext b : 1
      exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × Bool ↦ μ₀)
        (f := fun n : ℕ ↦ (n, b)) fun _ _ heq ↦ (Prod.mk.inj heq).1).symm
    convert (hΦ_indep.indepFun Bool.false_ne_true).comp
      (measurable_pi_iff.mpr fun n ↦
        measurable_dummyBernoulli (measurable_pi_apply n) (p : ℝ))
      measurable_id using 1
    · ext ω n; simp [Y, Φ, dummyBernoulli_def]; rfl
    · rfl
  have hh_val : h = 2 / 5 := by
    dsimp only [h, p, θ]; rw [slippageLowerThreshold_def]; norm_num
  have hH_val : H = 8 := berfBarrierHeight_three_halves_one_twentieth
  have hp0 : 0 < (p : ℝ) := by dsimp only [p]; norm_num
  have hp1 : (p : ℝ) < 1 := by dsimp only [p]; norm_num
  have hh0 : 0 < h := by rw [hh_val]; norm_num
  have hhp : h < (p : ℝ) := by rw [hh_val]; dsimp only [p]; norm_num
  have hh1 : h < 1 := hhp.trans hp1
  have hH_pos : 0 < H := by rw [hH_val]; norm_num
  have hsc : ((p : ℝ) * (1 - h)) / ((1 - (p : ℝ)) * h) = θ := by
    rw [hh_val]; dsimp only [p, θ]; norm_num
  have hstop := berf_expected_stopping_time hp0 hp1 hh0 hh1 hH_pos
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
  have hform_val : berfExpectedStoppingFormula (p : ℝ) h H = 504400 / 6817 := by
    rw [(berfExpectedStoppingFormula_slippage_gt hh0 hhp hp1 (by dsimp only [θ]; norm_num)
      hH_pos hsc).2, hh_val, hH_val]
    dsimp only [p, θ]; norm_num
  have hlit_val : paperLiteralSlippageIntermediate (p : ℝ) h θ H = -504400 / 6817 := by
    rw [(erratum_slippage_intermediate_neg_of_gt hh0 hhp hp1 (by dsimp only [θ]; norm_num)
      hH_pos hsc).1, hform_val]
    norm_num
  exact ⟨ℕ × Bool → ℝ, inferInstance, P, inferInstance, Y, U, hh_val, hH_val, hh0, hhp, hsc,
    hY_meas, hY_indep, hY_law, hU_meas, hU_indep, hU_unif, hYU_indep, hstop.1,
    hstop.2.trans hform_val, hlit_val⟩

/-- **Refutation of unrestricted zero-drift maximality.** For `p = 1 / 4`, `h = 1 / 5`, and
`H = 2` (or `H = 1`), the expected stopping time `berfExpectedStoppingFormula p h H` strictly
exceeds the zero-drift value `berfExpectedStoppingFormula p p H` (`56 / 5 > 32 / 3` at `H = 2`,
and `20 / 7 > 8 / 3` at `H = 1`). -/
theorem erratum_worst_case_stopping_time_not_maximized_at_self :
    berfExpectedStoppingFormula (1 / 4) (1 / 4) 2 <
        berfExpectedStoppingFormula (1 / 4) (1 / 5) 2 ∧
      berfExpectedStoppingFormula (1 / 4) (1 / 4) 1 <
        berfExpectedStoppingFormula (1 / 4) (1 / 5) 1 := by
  have hv2 : berfExpectedStoppingFormula (1 / 4) (1 / 5) 2 = 56 / 5 := by
    rw [berfExpectedStoppingFormula_of_ne_simplified (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hv20 : berfExpectedStoppingFormula (1 / 4) (1 / 4) 2 = 32 / 3 := by
    rw [berfExpectedStoppingFormula_of_eq rfl 2]
    norm_num
  have hv1 : berfExpectedStoppingFormula (1 / 4) (1 / 5) 1 = 20 / 7 := by
    rw [berfExpectedStoppingFormula_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hv10 : berfExpectedStoppingFormula (1 / 4) (1 / 4) 1 = 8 / 3 := by
    rw [berfExpectedStoppingFormula_of_eq rfl 1]
    norm_num
  rw [hv2, hv20, hv1, hv10]
  constructor <;> norm_num

/-- Self-contained probability-space witness at the Table 1 row 6 parameters `α = 1 / 20`,
`θ = 3 / 2`, `p = 3 / 20`, and `H = berfBarrierHeight (3 / 2) (1 / 20) = 8` comparing `h = 3 / 20`
against `h = 1 / 7 ∈ (0, 1)`: constructs an explicit probability space `(Ω, P)` carrying
independent i.i.d. Bernoulli observations `Y` and independent i.i.d. `[0, 1]`-uniform random
numbers `U`, on which the expected stopping time at `h = 1 / 7` strictly exceeds the zero-drift
expected stopping time `12800 / 51` at `h = p = 3 / 20`. -/
theorem erratum_table1_row6_worst_case_witness :
    let p : unitInterval := ⟨3 / 20, by norm_num, by norm_num⟩
    let θ : ℝ := 3 / 2
    let α : ℝ := 1 / 20
    let h : ℝ := 1 / 7
    let H : ℕ := berfBarrierHeight θ α
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ),
      H = 8 ∧ 0 < h ∧ h < 1 ∧ h ≠ (p : ℝ) ∧
      (∀ n, Measurable (Y n)) ∧ iIndepFun Y P ∧
      (∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) ∧
      (∀ n, Measurable (U n)) ∧ iIndepFun U P ∧
      (∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P) ∧
      IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P ∧
      (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U (p : ℝ) ω) ∂P) ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U h ω) ∂P) ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U (p : ℝ) ω) ∂P).toReal = 12800 / 51 ∧
      (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U (p : ℝ) ω) ∂P).toReal <
        (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U h ω) ∂P).toReal := by
  intro p θ α h H
  let μ₀ : Measure ℝ := (volume : Measure ℝ)[|Set.Icc (0 : ℝ) 1]
  have hvol : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    cond_isProbabilityMeasure_of_finite (by simp [hvol]) (by simp [hvol])
  let P : Measure (ℕ × Bool → ℝ) := Measure.infinitePi (fun _ : ℕ × Bool ↦ μ₀)
  let U : ℕ → (ℕ × Bool → ℝ) → ℝ := fun n ω ↦ ω (n, true)
  let Y : ℕ → (ℕ × Bool → ℝ) → ℤ :=
    fun n ω ↦ dummyBernoulli (fun w : ℕ × Bool → ℝ ↦ w (n, false)) (p : ℝ) ω
  have hcoord_indep : iIndepFun (fun (q : ℕ × Bool) (ω : ℕ × Bool → ℝ) ↦ ω q) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ × Bool ↦ μ₀) (X := fun _ x ↦ x) (by fun_prop)
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦ measurable_pi_apply (n, true)
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦
    measurable_dummyBernoulli (measurable_pi_apply (n, false)) (p : ℝ)
  have hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P := fun n ↦
    (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ × Bool ↦ μ₀) (n, true)).hasLaw
  have hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P := fun n ↦
    hasLaw_dummyBernoulli
      ((_root_.measurePreserving_eval_infinitePi (fun _ : ℕ × Bool ↦ μ₀) (n, false)).hasLaw) p
  have hU_indep : iIndepFun U P :=
    iIndepFun.precomp (g := fun n : ℕ ↦ (n, true))
      (fun _ _ heq ↦ (Prod.mk.inj heq).1) hcoord_indep
  have hY_indep : iIndepFun Y P := by
    convert (iIndepFun.precomp (g := fun n : ℕ ↦ (n, false))
      (fun _ _ heq ↦ (Prod.mk.inj heq).1) hcoord_indep).comp
      (fun _ x ↦ dummyBernoulli id (p : ℝ) x)
      fun _ ↦ measurable_dummyBernoulli measurable_id (p : ℝ) using 2 with n
    ext ω; simp [Y, dummyBernoulli_def]; rfl
  have hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P := by
    let Φ : Bool → (ℕ × Bool → ℝ) → (ℕ → ℝ) := fun b ω n ↦ ω (n, b)
    have hΦ_indep : iIndepFun Φ P := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
      have hswap_inj : Function.Injective (fun s : (_ : Bool) × ℕ ↦ (s.2, s.1)) := by
        rintro ⟨b₁, n₁⟩ ⟨b₂, n₂⟩ heq; cases heq; rfl
      have hcurry : (fun (ω : ℕ × Bool → ℝ) (b : Bool) (n : ℕ) ↦ ω (n, b)) =
          (MeasurableEquiv.piCurry (fun (_ : Bool) (_ : ℕ) ↦ ℝ)) ∘
            fun (ω : ℕ × Bool → ℝ) (s : (_ : Bool) × ℕ) ↦ ω (s.2, s.1) := by
        ext ω b n; rfl
      rw [hcurry, ← Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_infinitePi_infinitePi_of_inj hswap_inj,
        Measure.infinitePi_map_piCurry (fun (_ : Bool) (_ : ℕ) ↦ μ₀)]
      congr 1; ext b : 1
      exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × Bool ↦ μ₀)
        (f := fun n : ℕ ↦ (n, b)) fun _ _ heq ↦ (Prod.mk.inj heq).1).symm
    convert (hΦ_indep.indepFun Bool.false_ne_true).comp
      (measurable_pi_iff.mpr fun n ↦
        measurable_dummyBernoulli (measurable_pi_apply n) (p : ℝ))
      measurable_id using 1
    · ext ω n; simp [Y, Φ, dummyBernoulli_def]; rfl
    · rfl
  have hH_val : H = 8 := berfBarrierHeight_three_halves_one_twentieth
  have hp0 : 0 < (p : ℝ) := by dsimp only [p]; norm_num
  have hp1 : (p : ℝ) < 1 := by dsimp only [p]; norm_num
  have hh0 : 0 < h := by dsimp only [h]; norm_num
  have hh1 : h < 1 := by dsimp only [h]; norm_num
  have hhp : h ≠ (p : ℝ) := by dsimp only [h, p]; norm_num
  have hH_pos : 0 < H := by rw [hH_val]; norm_num
  have hstop_p := berf_expected_stopping_time hp0 hp1 hp0 hp1 hH_pos
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
  have hstop_h := berf_expected_stopping_time hp0 hp1 hh0 hh1 hH_pos
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
  have hval_p : berfExpectedStoppingFormula (p : ℝ) (p : ℝ) H = 12800 / 51 := by
    rw [hH_val, berfExpectedStoppingFormula_of_eq rfl 8]; dsimp only [p]; norm_num
  have hlt_form : berfExpectedStoppingFormula (p : ℝ) (p : ℝ) H <
      berfExpectedStoppingFormula (p : ℝ) h H := by
    rw [hval_p, hH_val,
      berfExpectedStoppingFormula_of_ne_simplified hp0 hp1 hh0 hh1 hhp.symm (by norm_num)]
    dsimp only [p, h]; norm_num
  exact ⟨ℕ × Bool → ℝ, inferInstance, P, inferInstance, Y, U, hH_val, hh0, hh1, hhp,
    hY_meas, hY_indep, hY_law, hU_meas, hU_indep, hU_unif, hYU_indep, hstop_p.1, hstop_h.1,
    hstop_p.2.trans hval_p, by rw [hstop_p.2, hstop_h.2]; exact hlt_form⟩

/-- **Symmetric worst-case optimality at `p = 1 / 2`.** For `p = 1 / 2`, any `0 < h < 1`, and any
`0 < H`, `berfExpectedStoppingFormula (1 / 2) h H ≤ berfExpectedStoppingFormula (1 / 2) (1 / 2) H`.
-/
theorem berfExpectedStoppingFormula_half_le_self {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ}
    (hH : 0 < H) :
    berfExpectedStoppingFormula (1 / 2) h H ≤ berfExpectedStoppingFormula (1 / 2) (1 / 2) H := by
  by_cases hhp : h = 1 / 2
  · rw [hhp]
  · rw [berfExpectedStoppingFormula_eq_geom_sum (by norm_num) (by norm_num) hh0 hh1 hH,
      berfExpectedStoppingFormula_of_eq rfl H]
    set ρ : ℝ := ((1 - (1 / 2 : ℝ)) * h) / ((1 / 2 : ℝ) * (1 - h))
    have hρ_eq : ρ = h / (1 - h) := by
      dsimp [ρ]; have h1 : 1 - h ≠ 0 := (sub_pos.mpr hh1).ne'; field_simp; ring
    have hρ_pos : 0 < ρ :=
      div_pos (mul_pos (by norm_num) hh0) (mul_pos (by norm_num) (sub_pos.mpr hh1))
    have h1h_pos : 0 < 1 - h := sub_pos.mpr hh1
    have h1_plus_ρ : 1 + ρ = 1 / (1 - h) := by
      rw [hρ_eq]; field_simp [h1h_pos.ne']; ring
    have hpair : ∀ j ∈ Finset.range H,
        ρ ^ j + ρ ^ (H - 1 - j) ≤ 2 * (1 - h) * (1 + ρ ^ H) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hdiff1 : 0 ≤ (1 - ρ ^ j) * (1 - ρ ^ (H - j)) := by
        rcases le_or_gt 1 ρ with h1ρ | hρ1
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (one_le_pow₀ h1ρ)) (sub_nonpos.mpr (one_le_pow₀ h1ρ))
        · exact mul_nonneg
            (sub_nonneg.mpr (pow_le_one₀ hρ_pos.le hρ1.le))
            (sub_nonneg.mpr (pow_le_one₀ hρ_pos.le hρ1.le))
      have hdiff2 : 0 ≤ (1 - ρ ^ (H - 1 - j)) * (1 - ρ ^ (j + 1)) := by
        rcases le_or_gt 1 ρ with h1ρ | hρ1
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (one_le_pow₀ h1ρ)) (sub_nonpos.mpr (one_le_pow₀ h1ρ))
        · exact mul_nonneg
            (sub_nonneg.mpr (pow_le_one₀ hρ_pos.le hρ1.le))
            (sub_nonneg.mpr (pow_le_one₀ hρ_pos.le hρ1.le))
      have hpow1 : ρ ^ j * ρ ^ (H - j) = ρ ^ H := by rw [← pow_add, Nat.add_sub_of_le hj.le]
      have hpow2 : ρ ^ (H - 1 - j) * ρ ^ (j + 1) = ρ ^ H := by
        rw [← pow_add, show H - 1 - j + (j + 1) = H by omega]
      have hpow1' : ρ ^ (H - j) = ρ * ρ ^ (H - 1 - j) := by
        rw [show H - j = (H - 1 - j) + 1 by omega, pow_succ']
      have hpow2' : ρ ^ (j + 1) = ρ * ρ ^ j := pow_succ' ρ j
      have hsum_ineq : (1 + ρ) * (ρ ^ j + ρ ^ (H - 1 - j)) ≤ 2 * (1 + ρ ^ H) := by nlinarith
      calc ρ ^ j + ρ ^ (H - 1 - j)
          = (1 - h) * ((1 + ρ) * (ρ ^ j + ρ ^ (H - 1 - j))) := by
            rw [h1_plus_ρ]; field_simp [h1h_pos.ne']
        _ ≤ (1 - h) * (2 * (1 + ρ ^ H)) := mul_le_mul_of_nonneg_left hsum_ineq h1h_pos.le
        _ = 2 * (1 - h) * (1 + ρ ^ H) := by ring
    have hsum_le : ∑ j ∈ Finset.range H, ρ ^ j ≤ (H : ℝ) * (1 - h) * (1 + ρ ^ H) := by
      have hrev : ∑ j ∈ Finset.range H, ρ ^ (H - 1 - j) = ∑ j ∈ Finset.range H, ρ ^ j :=
        Finset.sum_range_reflect (fun j ↦ ρ ^ j) H
      have h2 : 2 * ∑ j ∈ Finset.range H, ρ ^ j =
          ∑ j ∈ Finset.range H, (ρ ^ j + ρ ^ (H - 1 - j)) := by
        rw [Finset.sum_add_distrib, hrev, two_mul]
      have hle_sum : ∑ j ∈ Finset.range H, (ρ ^ j + ρ ^ (H - 1 - j)) ≤
          ∑ _j ∈ Finset.range H, (2 * (1 - h) * (1 + ρ ^ H)) :=
        Finset.sum_le_sum fun j hj ↦ hpair j hj
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_sum
      linarith
    have hmul_pos : 0 < (1 / 2 : ℝ) * (1 - h) * (1 + ρ ^ H) := by positivity
    have hmid_pos : 0 < 2 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) := by norm_num
    rw [div_le_div_iff₀ hmul_pos hmid_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) H]

/-! ### 4. Exact rational expected stopping-time benchmarks -/

/-- Zero-drift expected stopping-time benchmark at `p = h = 3 / 20`, `θ = 6 / 5`, `α = 1 / 20`
(`H = 17`): `berfExpectedStoppingFormula (3 / 20) (3 / 20) 17 = 3400 / 3` (`≈ 1133.333`). -/
theorem table1_stopping_p015_h015_theta12 :
    berfExpectedStoppingFormula (3 / 20) (3 / 20) (berfBarrierHeight (6 / 5) (1 / 20)) =
      3400 / 3 := by
  rw [berfBarrierHeight_six_fifths_one_twentieth, berfExpectedStoppingFormula_of_eq rfl 17]
  norm_num

/-- Zero-drift expected stopping-time benchmark at `p = h = 1 / 2`, `θ = 6 / 5`, `α = 1 / 20`
(`H = 17`): `berfExpectedStoppingFormula (1 / 2) (1 / 2) 17 = 578`. -/
theorem table1_stopping_p050_h050_theta12 :
    berfExpectedStoppingFormula (1 / 2) (1 / 2) (berfBarrierHeight (6 / 5) (1 / 20)) = 578 := by
  rw [berfBarrierHeight_six_fifths_one_twentieth, berfExpectedStoppingFormula_of_eq rfl 17]
  norm_num

/-- Zero-drift expected stopping-time benchmark at `p = h = 3 / 20`, `θ = 3 / 2`, `α = 1 / 20`
(`H = 8`): `berfExpectedStoppingFormula (3 / 20) (3 / 20) 8 = 12800 / 51` (`≈ 250.980`). -/
theorem table1_stopping_p015_h015_theta15 :
    berfExpectedStoppingFormula (3 / 20) (3 / 20) (berfBarrierHeight (3 / 2) (1 / 20)) =
      12800 / 51 := by
  rw [berfBarrierHeight_three_halves_one_twentieth, berfExpectedStoppingFormula_of_eq rfl 8]
  norm_num

/-- Zero-drift expected stopping-time benchmark at `p = h = 1 / 2`, `θ = 3 / 2`, `α = 1 / 20`
(`H = 8`): `berfExpectedStoppingFormula (1 / 2) (1 / 2) 8 = 128`. -/
theorem table1_stopping_p050_h050_theta15 :
    berfExpectedStoppingFormula (1 / 2) (1 / 2) (berfBarrierHeight (3 / 2) (1 / 20)) = 128 := by
  rw [berfBarrierHeight_three_halves_one_twentieth, berfExpectedStoppingFormula_of_eq rfl 8]
  norm_num

/-- Slippage expected stopping-time benchmark at `p = 1 / 2`, `θ = 3 / 2`, `h = 2 / 5`, `α = 1 / 20`
(`H = 8`): `berfExpectedStoppingFormula (1 / 2) (slippageLowerThreshold (1 / 2) (3 / 2)) 8 =`
`504400 / 6817` (`≈ 73.991`). -/
theorem table1_stopping_p050_sc_theta15 :
    berfExpectedStoppingFormula (1 / 2) (slippageLowerThreshold (1 / 2) (3 / 2))
      (berfBarrierHeight (3 / 2) (1 / 20)) = 504400 / 6817 := by
  rw [berfBarrierHeight_three_halves_one_twentieth,
    berfExpectedStoppingFormula_slippageLowerThreshold (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    slippageLowerThreshold_def]
  norm_num

end Papers.arxiv_2605_27237
