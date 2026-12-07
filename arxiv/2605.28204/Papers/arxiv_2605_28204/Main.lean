module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Khamzin, Mikhail Lifshits,
   "Estimates of $mm$-entropy of a stable Lévy process", arXiv:2605.28204v1,
   https://arxiv.org/abs/2605.28204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28204.LowerBound
public import Papers.arxiv_2605_28204.LargeJumps
public import Papers.arxiv_2605_28204.SmallJumpsNet

import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Main Two-Sided $mm$-Entropy Bounds for $\alpha$-Stable Lévy Processes (`Theorem 1.1`)

This module formalizes Section 3 and the main result `Theorem 1.1` of Viktor Khamzin and Mikhail
Lifshits, *Estimates of $mm$-entropy of a stable
Lévy process* (`arXiv:2605.28204`), establishing matching-order upper and lower bounds
$$B_- \varepsilon^{-\alpha} |\ln \varepsilon| \le H^{mm}(\varepsilon, \delta)
  \le B_+ \varepsilon^{-\alpha} |\ln \varepsilon|$$
for the distribution `stableLevyLaw α d₁ d₂ a` on `ProbabilityTheory.SkorokhodD01` in the
finite-variation regime $0 < \alpha < 1$, together with counterexamples documenting the two omitted
boundary conditions ($d_1 + d_2 > 0$ and $\delta < 1$) for the lower bound.

## Main declarations

- `Papers.arxiv_2605_28204.upper_bound_mmEntropy`:
  asymptotic upper bound $H^{mm}(\varepsilon, \delta) \le B_+ \varepsilon^{-\alpha}
  |\ln \varepsilon|$ for all $\delta > 0$, proved by combining the large-jump net
  (`lemma_largeJump_net`) and the small-jump net (`lemma_smallJump_net`) via the additive
  Skorokhod perturbation inequality (`lemma_skorokhod_add_le`) with $B = \max(1, 2\alpha) + 1$.
- `Papers.arxiv_2605_28204.theorem_mmEntropy_stable_levy`:
  two-sided asymptotic estimate `Theorem 1.1` for $0 < \alpha < 1$,
  $0 < d_1 + d_2$, and $0 < \delta < 1$.
- `Papers.arxiv_2605_28204.counterexample_theorem11_degenerate`,
  `Papers.arxiv_2605_28204.counterexample_theorem11_delta_ge_one`:
  verified counterexamples showing `Theorem 1.1` fails when $d_1 = d_2 = 0$ or $\delta \ge 1$.

## Source correspondence

In `mm_stable_J0C_260626.tex`:
- Section 3: `upper_bound_mmEntropy`.
- Theorem 1.1: `theorem_mmEntropy_stable_levy`.

## Formalization Notes

In `Theorem 1.1`, the source omits the standing non-degeneracy condition
$d_1 + d_2 > 0$ (when $d_1 = d_2 = 0$ the process is deterministic drift $X(t) = at$, so
$H^{mm}(\varepsilon, \delta) = 0$) and the mass condition $\delta < 1$ for the lower bound
(when $\delta \ge 1$, the empty cover suffices so $H^{mm}(\varepsilon, \delta) = 0$). Verified in
`counterexample_theorem11_degenerate` and `counterexample_theorem11_delta_ge_one`; see also
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2605_28204

section MainResults

/-- Section 3: asymptotic upper bound for the $mm$-entropy of an
$\alpha$-stable Lévy process ($0 < \alpha < 1$) in `SkorokhodD01`. For every `δ > 0`, there exist
`B_plus > 0` and `ε₀ > 0` such that for all `0 < ε ≤ ε₀`,
`mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ ≤ B_plus * ε ^ (-α) * |Real.log ε|`. -/
theorem upper_bound_mmEntropy {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B_plus > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ ≤
        B_plus * ε ^ (-α) * |Real.log ε| := by
  let B : ℝ := max 1 (2 * α) + 1
  have hB1 : 1 < B := by dsimp [B]; linarith [le_max_left (1 : ℝ) (2 * α)]
  have hB2α : 2 * α < B := by dsimp [B]; linarith [le_max_right (1 : ℝ) (2 * α)]
  have hB0 : 0 < B := zero_lt_one.trans hB1
  obtain ⟨K₁, hK₁, ε₁, hε₁, hnet1⟩ :=
    lemma_largeJump_net hα0 hα1 hd₁ hd₂ a hB0 (by positivity : 0 < δ / 3)
  obtain ⟨K₂, hK₂, ε₂, hε₂, hnet2⟩ :=
    lemma_smallJump_net hα0 hα1 hd₁ hd₂ hB2α (by positivity : 0 < δ / 3)
  let ε_base : ℝ := min (min ε₁ ε₂) (1 / 2)
  have hε_base : 0 < ε_base := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hsix_bound : ∀ ε', 0 < ε' → ε' ≤ ε_base →
      InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) (6 * ε') δ ≤
        (K₁ + K₂) * ε' ^ (-α) * |Real.log ε'| := by
    intro ε' hε' hε'_le
    classical
    have hε'1 : ε' ≤ ε₁ := (hε'_le.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hε'2 : ε' ≤ ε₂ := (hε'_le.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hε'_half : ε' ≤ 1 / 2 := hε'_le.trans (min_le_right _ _)
    have hε'_one : ε' ≤ 1 := hε'_half.trans (by norm_num)
    obtain ⟨Y_large, hne1, hcard1, hprob1⟩ := hnet1 ε' hε' hε'1
    obtain ⟨Y_small, hne2, hcard2, hosc2, hprob2⟩ := hnet2 ε' hε' hε'2
    let Y_sum : Finset SkorokhodD01 := (Y_large ×ˢ Y_small).image (fun p ↦ p.1 + p.2)
    have hne : Y_sum.Nonempty := (hne1.product hne2).image _
    have hcard_sum : (Y_sum.card : ℝ) ≤ Real.exp ((K₁ + K₂) * ε' ^ (-α) * |Real.log ε'|) := by
      have h1 : (Y_sum.card : ℝ) ≤ ((Y_large ×ˢ Y_small).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      have h2 : ((Y_large ×ˢ Y_small).card : ℝ) = (Y_large.card : ℝ) * (Y_small.card : ℝ) := by
        rw [Finset.card_product, Nat.cast_mul]
      calc (Y_sum.card : ℝ)
          ≤ (Y_large.card : ℝ) * (Y_small.card : ℝ) := h1.trans_eq h2
        _ ≤ Real.exp (K₁ * ε' ^ (-α) * |Real.log ε'|) *
              Real.exp (K₂ * ε' ^ (-α) * |Real.log ε'|) :=
            mul_le_mul hcard1 hcard2 (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp ((K₁ + K₂) * ε' ^ (-α) * |Real.log ε'|) := by
            rw [← Real.exp_add]; congr 1; ring
    let Bad₁ : Set (Measure (ℝ × ℝ)) :=
      {ω | ∀ y₁ ∈ Y_large, ε' ^ B < dist (largeJumpD01 a ε' ω) y₁}
    let Bad₂ : Set (Measure (ℝ × ℝ)) :=
      {ω | ∀ y₂ ∈ Y_small, 3 * ε' < unifDistD01 (smallJumpD01 ε' ω) y₂}
    have hBad₁_m : MeasurableSet Bad₁ := by
      have heq : Bad₁ = ⋂ y₁ ∈ Y_large, {ω | ε' ^ B < dist (largeJumpD01 a ε' ω) y₁} := by
        ext ω; simp [Bad₁]
      rw [heq]
      exact Y_large.measurableSet_biInter fun y₁ _ ↦
        measurableSet_lt measurable_const
          ((continuous_id.dist continuous_const).measurable.comp (measurable_largeJumpD01 a ε'))
    have hBad₂_m : MeasurableSet Bad₂ := by
      have heq : Bad₂ =
          ⋂ y₂ ∈ Y_small, {ω | 3 * ε' < unifDistD01 (smallJumpD01 ε' ω) y₂} := by
        ext ω; simp [Bad₂]
      rw [heq]
      exact Y_small.measurableSet_biInter fun y₂ _ ↦
        measurableSet_lt measurable_const
          ((measurable_unifDistD01_left y₂).comp (measurable_smallJumpD01 ε'))
    have huncov_sub :
        stableLevyD01 a ⁻¹' (Set.univ \ ⋃ y ∈ Y_sum, Metric.closedBall y (6 * ε')) ⊆
          Bad₁ ∪ Bad₂ := by
      intro ω hω
      by_contra hnot
      simp only [Bad₁, Bad₂, mem_union, mem_ofPred_eq, not_or, not_forall, not_lt] at hnot
      rcases hnot with ⟨⟨y₁, hy₁, hd₁_le⟩, ⟨y₂, hy₂, hd₂_le⟩⟩
      have hy_mem : y₁ + y₂ ∈ Y_sum :=
        Finset.mem_image.mpr ⟨(y₁, y₂), Finset.mem_product.mpr ⟨hy₁, hy₂⟩, rfl⟩
      have hε'B_le : ε' ^ B ≤ ε' := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hε' hε'_one hB1.le
      have hosc_le : y₂.oscillation (2 * dist (largeJumpD01 a ε' ω) y₁) ≤ 2 * ε' :=
        (y₂.oscillation_mono (by linarith)).trans (hosc2 y₂ hy₂)
      have hdist_le : dist (stableLevyD01 a ω) (y₁ + y₂) ≤ 6 * ε' := by
        rw [stableLevyD01_eq_add_split a ε' ω]
        have htri := lemma_skorokhod_add_le
          (largeJumpD01 a ε' ω) (smallJumpD01 ε' ω) y₁ y₂
        linarith
      have hball : stableLevyD01 a ω ∈ ⋃ y ∈ Y_sum, Metric.closedBall y (6 * ε') :=
        mem_iUnion₂.mpr ⟨y₁ + y₂, hy_mem, Metric.mem_closedBall.mpr hdist_le⟩
      exact hω.2 hball
    have huncov_m : MeasurableSet (Set.univ \ ⋃ y ∈ Y_sum, Metric.closedBall y (6 * ε')) :=
      MeasurableSet.univ.diff
        (Y_sum.measurableSet_biUnion fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)
    have hP_uncov :
        (stableLevyLaw α d₁ d₂ a) (Set.univ \ ⋃ y ∈ Y_sum, Metric.closedBall y (6 * ε')) ≤
          ENNReal.ofReal δ := by
      rw [stableLevyLaw_apply α d₁ d₂ a huncov_m]
      have h1 : (fvStableLaw α d₁ d₂)
          (stableLevyD01 a ⁻¹' (Set.univ \ ⋃ y ∈ Y_sum, Metric.closedBall y (6 * ε'))) ≤
          (fvStableLaw α d₁ d₂) Bad₁ + (fvStableLaw α d₁ d₂) Bad₂ :=
        (measure_mono huncov_sub).trans (measure_union_le Bad₁ Bad₂)
      have hB1_eq : (fvStableLaw α d₁ d₂) Bad₁ =
          ENNReal.ofReal ((fvStableLaw α d₁ d₂).real Bad₁) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hB2_eq : (fvStableLaw α d₁ d₂) Bad₂ =
          ENNReal.ofReal ((fvStableLaw α d₁ d₂).real Bad₂) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hB1_eq, hB2_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hcard_pos : (0 : ℝ) < (Y_sum.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hlog_le : Real.log (Y_sum.card : ℝ) ≤ (K₁ + K₂) * ε' ^ (-α) * |Real.log ε'| :=
      (Real.log_le_iff_le_exp hcard_pos).mpr hcard_sum
    exact (InformationTheory.mmEntropy_le_log_of_finset hP_uncov).trans hlog_le
  let C_log : ℝ := 1 + Real.log 6 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hC_log : 0 < C_log := by dsimp [C_log]; positivity
  let B_plus : ℝ := (K₁ + K₂) * (6 : ℝ) ^ α * C_log
  have hB_plus : 0 < B_plus := by dsimp [B_plus]; positivity
  refine ⟨B_plus, hB_plus, min (6 * ε_base) (1 / 2), lt_min (by positivity) (by norm_num),
    fun ε hε hε₀ ↦ ?_⟩
  have hε_6 : ε ≤ 6 * ε_base := hε₀.trans (min_le_left _ _)
  have hε_half : ε ≤ 1 / 2 := hε₀.trans (min_le_right _ _)
  let ε' : ℝ := ε / 6
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  have hε'_le : ε' ≤ ε_base := by dsimp [ε']; linarith
  have h6ε' : 6 * ε' = ε := by dsimp [ε']; ring
  have hbase := hsix_bound ε' hε' hε'_le
  rw [h6ε'] at hbase
  have hrpow_eq : ε' ^ (-α) = (6 : ℝ) ^ α * ε ^ (-α) := by
    dsimp [ε']
    rw [Real.div_rpow hε.le (by norm_num : (0 : ℝ) ≤ 6),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6) α, div_inv_eq_mul, mul_comm]
  have habs_log_ε : |Real.log ε| = -Real.log ε :=
    abs_of_neg (Real.log_neg hε (hε_half.trans_lt (by norm_num)))
  have habs_log_ε' : |Real.log ε'| = -Real.log ε + Real.log 6 := by
    have hε'_lt1 : ε' < 1 := by dsimp [ε']; linarith
    dsimp [ε']
    rw [abs_of_neg (Real.log_neg hε' hε'_lt1), Real.log_div hε.ne' (by norm_num)]
    ring
  have hlog2_le : Real.log 2 ≤ |Real.log ε| := by
    rw [habs_log_ε, ← Real.log_inv]
    have h2_le : (2 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith
    exact Real.log_le_log (by norm_num) h2_le
  have hlog_scale : |Real.log ε'| ≤ C_log * |Real.log ε| := by
    have h6_bd : Real.log 6 ≤ (Real.log 6 / Real.log 2) * |Real.log ε| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      nlinarith
    dsimp [C_log]
    linarith [habs_log_ε, habs_log_ε']
  calc InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ
      ≤ (K₁ + K₂) * ε' ^ (-α) * |Real.log ε'| := hbase
    _ ≤ (K₁ + K₂) * ((6 : ℝ) ^ α * ε ^ (-α)) * (C_log * |Real.log ε|) := by
        rw [hrpow_eq]
        exact mul_le_mul_of_nonneg_left hlog_scale (by positivity)
    _ = B_plus * ε ^ (-α) * |Real.log ε| := by dsimp [B_plus]; ring

/-- Theorem 1.1: two-sided asymptotic estimates for the $mm$-entropy of an
$\alpha$-stable Lévy process ($0 < \alpha < 1$, $0 < d_1 + d_2$) in `SkorokhodD01` for any
$0 < \delta < 1$. -/
theorem theorem_mmEntropy_stable_levy {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : 0 < d₁ + d₂) (a : ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ B_minus > 0, ∃ B_plus > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      B_minus * ε ^ (-α) * |Real.log ε| ≤
        InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ ∧
      InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ ≤
        B_plus * ε ^ (-α) * |Real.log ε| := by
  obtain ⟨B_minus, hB_minus, ε₁, hε₁, hlow⟩ :=
    lower_bound_mmEntropy hα0 hα1 hd₁ hd₂ hsum a hδ0 hδ1
  obtain ⟨B_plus, hB_plus, ε₂, hε₂, hhigh⟩ :=
    upper_bound_mmEntropy hα0 hα1 hd₁ hd₂ a hδ0
  refine ⟨B_minus, hB_minus, B_plus, hB_plus, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε₀ ↦ ?_⟩
  exact ⟨hlow ε hε (hε₀.trans (min_le_left _ _)), hhigh ε hε (hε₀.trans (min_le_right _ _))⟩

/-- Counterexample showing `Theorem 1.1` fails when `d₁ = d₂ = 0`:
for `0 < α < 1` and any `a, δ : ℝ` (including `0 < δ < 1`), `stableLevyLaw α 0 0 a` is a
Dirac point mass at the deterministic drift path `t ↦ a * t`, so its $mm$-entropy vanishes
identically and admits no positive asymptotic lower bound. -/
theorem counterexample_theorem11_degenerate {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a δ : ℝ) :
    stableLevyLaw α 0 0 a = Measure.dirac (stableLevyD01 a 0) ∧
    (∀ t : I, stableLevyD01 a 0 t = a * (t : ℝ)) ∧
    (∀ ε, InformationTheory.mmEntropy (stableLevyLaw α 0 0 a) ε δ = 0) ∧
    ¬ ∃ B_minus > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      B_minus * ε ^ (-α) * |Real.log ε| ≤
        InformationTheory.mmEntropy (stableLevyLaw α 0 0 a) ε δ := by
  have hν_levy : IsLevyMeasure (twoSidedStableLevyMeasure α 0 0) :=
    isLevyMeasure_twoSidedStableLevyMeasure hα0 (hα1.trans (by norm_num)) le_rfl le_rfl
  have hν0 : twoSidedStableLevyMeasure α 0 0 ({0} : Set ℝ) = 0 :=
    (isLevyMeasure_iff.mp hν_levy).1
  have hν_univ : twoSidedStableLevyMeasure α 0 0 Set.univ = 0 := by
    have hsub : (Set.univ : Set ℝ) ⊆
        {0} ∪ ⋃ n : ℕ, {u : ℝ | (1 : ℝ) / ((n : ℝ) + 1) < |u|} := by
      intro u _
      by_cases hu : u = 0
      · exact Or.inl hu
      · right
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hu)
        exact mem_iUnion.mpr ⟨n, by simpa using hn⟩
    have h0_i : ∀ n : ℕ,
        twoSidedStableLevyMeasure α 0 0 {u : ℝ | (1 : ℝ) / ((n : ℝ) + 1) < |u|} = 0 := by
      intro n
      have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [twoSidedStableLevyMeasure_abs_gt hα0 (hα1.trans (by norm_num)) le_rfl le_rfl hr]
      simp
    have hsum_zero : (∑' n : ℕ, twoSidedStableLevyMeasure α 0 0
        {u : ℝ | (1 : ℝ) / ((n : ℝ) + 1) < |u|}) = 0 := by
      simp only [h0_i, tsum_zero]
    refine le_antisymm ?_ bot_le
    calc twoSidedStableLevyMeasure α 0 0 Set.univ
        ≤ twoSidedStableLevyMeasure α 0 0
            ({0} ∪ ⋃ n : ℕ, {u : ℝ | (1 : ℝ) / ((n : ℝ) + 1) < |u|}) := measure_mono hsub
      _ ≤ twoSidedStableLevyMeasure α 0 0 {0} +
            twoSidedStableLevyMeasure α 0 0
              (⋃ n : ℕ, {u : ℝ | (1 : ℝ) / ((n : ℝ) + 1) < |u|}) := measure_union_le _ _
      _ ≤ twoSidedStableLevyMeasure α 0 0 {0} +
            ∑' n : ℕ, twoSidedStableLevyMeasure α 0 0
              {u : ℝ | (1 : ℝ) / ((n : ℝ) + 1) < |u|} :=
          add_le_add_right (measure_iUnion_le _) _
      _ = 0 := by rw [hν0, hsum_zero, add_zero]
  have hν_zero : twoSidedStableLevyMeasure α 0 0 = 0 :=
    Measure.measure_univ_eq_zero.mp hν_univ
  have hint0 : fvPrmIntensity (twoSidedStableLevyMeasure α 0 0) = 0 := by
    rw [fvPrmIntensity_def, hν_zero, Measure.prod_zero]
  have hlaw_dirac : stableLevyLaw α 0 0 a = Measure.dirac (stableLevyD01 a 0) := by
    rw [stableLevyLaw_def, fvStableLaw_def, fvPrmLaw_def]
    simp only [hint0, Measure.poissonLaw_zero, Measure.map_dirac' (measurable_stableLevyD01 a)]
  have hdrift : ∀ t : I, stableLevyD01 a 0 t = a * (t : ℝ) := by
    intro t
    have hgood0 : fvPrmGood (0 : Measure (ℝ × ℝ)) := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
    rw [stableLevyD01_apply, fvPrmProcess_pos (a := a) MeasurableSet.univ t.2.1 hgood0]
    simp
  have hent0 : ∀ ε, InformationTheory.mmEntropy (stableLevyLaw α 0 0 a) ε δ = 0 := by
    intro ε
    rw [hlaw_dirac]
    exact InformationTheory.mmEntropy_dirac (stableLevyD01 a 0) ε δ
  refine ⟨hlaw_dirac, hdrift, hent0, ?_⟩
  rintro ⟨B_minus, hB_pos, ε₀, hε₀_pos, hbound⟩
  let ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε_pos (hε_half.trans_lt (by norm_num))
  have habs_pos : 0 < |Real.log ε| := abs_pos.mpr hlog_neg.ne
  have hpow_pos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε_pos (-α)
  have hle := hbound ε hε_pos hε_le
  rw [hent0 ε] at hle
  have hpos : 0 < B_minus * ε ^ (-α) * |Real.log ε| := by positivity
  linarith

/-- Counterexample showing the lower bound of `Theorem 1.1` fails when `δ ≥ 1`:
the empty cover suffices for any probability measure (`1 ≤ δ`), so
`mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ = 0` for all `α, d₁, d₂, a, ε` and admits no
positive asymptotic lower bound. -/
theorem counterexample_theorem11_delta_ge_one (α d₁ d₂ a : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    (∀ ε, InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ = 0) ∧
    ¬ ∃ B_minus > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      B_minus * ε ^ (-α) * |Real.log ε| ≤
        InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ := by
  have hent0 : ∀ ε, InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ = 0 := by
    intro ε
    have huniv : stableLevyLaw α d₁ d₂ a Set.univ ≤ ENNReal.ofReal δ := by
      rw [measure_univ]
      exact ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal hδ)
    exact InformationTheory.mmEntropy_eq_zero_of_le huniv
  refine ⟨hent0, ?_⟩
  rintro ⟨B_minus, hB_pos, ε₀, hε₀_pos, hbound⟩
  let ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε_pos (hε_half.trans_lt (by norm_num))
  have habs_pos : 0 < |Real.log ε| := abs_pos.mpr hlog_neg.ne
  have hpow_pos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε_pos (-α)
  have hle := hbound ε hε_pos hε_le
  rw [hent0 ε] at hle
  have hpos : 0 < B_minus * ε ^ (-α) * |Real.log ε| := by positivity
  linarith

end MainResults

end Papers.arxiv_2605_28204
