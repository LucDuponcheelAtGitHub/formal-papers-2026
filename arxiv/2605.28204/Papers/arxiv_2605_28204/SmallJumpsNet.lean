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

public import Papers.arxiv_2605_28204.SmallJumpsTail

/-!
# Rescaled Small-Jump Net (`Lemma 3.3`)

This module formalizes `Lemma 3.3` of Khamzin and Lifshits
(`arXiv:2605.28204`), combining the pathwise discretized net (`lemma_smallJump_discrete_net`),
the stopping-time tail bounds (`prob_tau_le_bound`, `prob_tau_sub_le_bound`), and the small-jump
scaling identity $X_\varepsilon \stackrel{d}{=} \varepsilon X_1(\varepsilon^{-\alpha} \cdot)$
(`identDistrib_smallJumpD01_scaling`) to construct a finite net
$\mathcal{Y}_\varepsilon \subset \mathcal{D}[0, 1]$ of size at most
$\exp(K_2 \varepsilon^{-\alpha} |\ln \varepsilon|)$ with
$\max_{y \in \mathcal{Y}_\varepsilon} \omega(y, 2\varepsilon^B) \le 2\varepsilon$ and
$\mathbb{P}(\min_{y \in \mathcal{Y}_\varepsilon} \|X_\varepsilon - y\|_\infty > 3\varepsilon)
  \le \delta$.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

namespace Papers.arxiv_2605_28204

public section

section SmallJumpNet

/-- Lemma 3.3: for all `B > 2 * α` and `δ > 0`, there exist
`K₂ > 0` and `ε₀ > 0` such that for all `0 < ε ≤ ε₀`, a finite net `Y_small : Finset SkorokhodD01`
of cardinality at most `exp (K₂ * ε ^ (-α) * |log ε|)` satisfies
`max_{y ∈ Y_small} ω(y, 2 * ε ^ B) ≤ 2 * ε` and
`P(min_{y ∈ Y_small} ||X_ε - y||_∞ > 3 * ε) ≤ δ`. -/
theorem lemma_smallJump_net {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) {B δ : ℝ} (hB : 2 * α < B) (hδ : 0 < δ) :
    ∃ K₂ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ Y_small : Finset SkorokhodD01,
        Y_small.Nonempty ∧
        (Y_small.card : ℝ) ≤ Real.exp (K₂ * ε ^ (-α) * |Real.log ε|) ∧
        (∀ y ∈ Y_small, y.oscillation (2 * ε ^ B) ≤ 2 * ε) ∧
        (fvStableLaw α d₁ d₂).real
          {ω : Measure (ℝ × ℝ) | ∀ y ∈ Y_small, 3 * ε < unifDistD01 (smallJumpD01 ε ω) y} ≤ δ := by
  let P := fvStableLaw α d₁ d₂
  have hfv := isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂
  rcases eq_or_lt_of_le (add_nonneg hd₁ hd₂) with hsum0 | hsum
  · refine ⟨1, zero_lt_one, 1 / 2, by norm_num, fun ε hε _ ↦ ?_⟩
    refine ⟨{0}, Finset.singleton_nonempty _, ?_, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    · simp [SkorokhodD01.zero_oscillation, hε.le]
    · have hSε : MeasurableSet {u : ℝ | |u| ≤ ε} :=
        measurableSet_le continuous_abs.measurable measurable_const
      have h0_ae : ∀ᵐ ω ∂P, smallJumpD01 ε ω = 0 := by
        have hint : ∫⁻ ω, ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ {u : ℝ | |u| ≤ ε},
            ENNReal.ofReal |p.2| ∂ω ∂P = 0 := by
          let g : ℝ × ℝ → ℝ≥0∞ :=
            (Ioc (0 : ℝ) 1 ×ˢ {u : ℝ | |u| ≤ ε}).indicator (fun p ↦ ENNReal.ofReal |p.2|)
          have hg : Measurable g := (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp measurable_snd)).indicator
            (measurableSet_Ioc.prod hSε)
          calc ∫⁻ ω, ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ {u : ℝ | |u| ≤ ε}, ENNReal.ofReal |p.2| ∂ω ∂P
              = ∫⁻ ω, ∫⁻ p, g p ∂ω ∂(fvStableLaw α d₁ d₂) := lintegral_congr fun ω ↦
                  (lintegral_indicator (measurableSet_Ioc.prod hSε) _).symm
            _ = ∫⁻ p, g p ∂fvStableIntensity α d₁ d₂ := by
                  rw [fvStableLaw_def, fvPrmLaw_def, ← Measure.lintegral_join hg.aemeasurable,
                    Measure.join_poissonLaw, fvStableIntensity_def]
            _ = ENNReal.ofReal 1 *
                  ∫⁻ u in {u : ℝ | |u| ≤ ε},
                    ENNReal.ofReal |u| ∂(twoSidedStableLevyMeasure α d₁ d₂) := by
                  rw [lintegral_indicator (measurableSet_Ioc.prod hSε), fvStableIntensity_def,
                    fvPrmIntensity_def, ← Measure.prod_restrict,
                    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.2|) (by fun_prop)]
                  dsimp only
                  rw [mul_comm, lintegral_const, Measure.restrict_apply_univ,
                    Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self (0 : ℝ),
                    Real.volume_Ioc, sub_zero]
            _ = 0 := by
                  rw [lintegral_abs_Icc_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂ hε.le, ← hsum0]
                  simp
        have hm_int : Measurable (fun ω : Measure (ℝ × ℝ) ↦
            ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ {u : ℝ | |u| ≤ ε}, ENNReal.ofReal |p.2| ∂ω) := by
          have heq : (fun ω : Measure (ℝ × ℝ) ↦
                ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ {u : ℝ | |u| ≤ ε}, ENNReal.ofReal |p.2| ∂ω) =
              fun ω ↦ ∫⁻ p, (Ioc (0 : ℝ) 1 ×ˢ {u : ℝ | |u| ≤ ε}).indicator
                (fun p ↦ ENNReal.ofReal |p.2|) p ∂ω :=
            funext fun ω ↦ (lintegral_indicator (measurableSet_Ioc.prod hSε) _).symm
          rw [heq]
          exact Measure.measurable_lintegral
            ((ENNReal.measurable_ofReal.comp
                (continuous_abs.measurable.comp measurable_snd)).indicator
              ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)).prod hSε))
        have h_ae_int : ∀ᵐ ω ∂P,
            ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ {u : ℝ | |u| ≤ ε}, ENNReal.ofReal |p.2| ∂ω = 0 :=
          (lintegral_eq_zero_iff hm_int).mp hint
        filter_upwards [ae_fvPrmGood hfv, h_ae_int] with ω hω h0
        ext t
        rw [smallJumpD01_apply, SkorokhodD01.zero_apply]
        have hle := (abs_fvPrmProcess_zero_le_lintegral hSε t.2.1 ω).trans
          (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right t.2.2) Subset.rfl))
        rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hle
        exact hle
      have h00 : unifDistD01 0 0 = 0 :=
        le_antisymm (unifDistD01_le fun _ ↦ by simp) (unifDistD01_nonneg _ _)
      have hnull : P {ω : Measure (ℝ × ℝ) | ∀ y ∈ ({0} : Finset SkorokhodD01),
          3 * ε < unifDistD01 (smallJumpD01 ε ω) y} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp h0_ae)
        dsimp only [mem_ofPred_eq] at hω
        simp only [Finset.mem_singleton, forall_eq] at hω
        intro heq
        rw [heq, h00] at hω
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact hδ.le
  · let β : ℝ := B - α
    have hβ_gt_α : α < β := by dsimp only [β]; linarith
    have hβ : 0 < β := hα0.trans hβ_gt_α
    have hB_eq : α + β = B := by dsimp only [β]; ring
    have h1α : 0 < 1 - α := by linarith
    let A : ℝ := 24 * (d₁ + d₂) / ((1 - α) * δ) + 1
    have hA : 0 < A := by positivity
    obtain ⟨K₂, hK₂, ε₁, hε₁, hdisc⟩ := lemma_smallJump_discrete_net hα0 hβ hA
    let C_step : ℝ := 36 * ((d₁ + d₂) / (1 - α))
    have hC_step : 0 < C_step := by positivity
    have tendsto_rpow_nhdsGT_zero :
        ∀ {r : ℝ}, 0 < r → Tendsto (fun ε : ℝ ↦ ε ^ r) (𝓝[>] 0) (𝓝 0) := by
      intro r hr
      have h1 : Tendsto (fun ε : ℝ ↦ ((ε⁻¹) ^ r)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hr).comp tendsto_inv_nhdsGT_zero)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.inv_rpow hε.le, inv_inv]
    have htend1 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ β) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero hβ)
    have htend2 : Tendsto (fun ε : ℝ ↦ 2 * C_step * (A + 1) * ε ^ (β - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero (sub_pos.mpr hβ_gt_α))
    obtain ⟨η₁, hη₁, hη₁_bd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (htend1.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨η₂, hη₂, hη₂_bd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (htend2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 6)))
    refine ⟨K₂, hK₂, min (min ε₁ 1) (min η₁ η₂),
      lt_min (lt_min hε₁ zero_lt_one) (lt_min hη₁ hη₂), fun ε hε hε₀ ↦ ?_⟩
    have hε_ε₁ : ε ≤ ε₁ := (hε₀.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hε_1 : ε ≤ 1 := (hε₀.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hε_η₁ : ε ≤ η₁ := (hε₀.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hε_η₂ : ε ≤ η₂ := (hε₀.trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2εβ_lt1 : 2 * ε ^ β < 1 := hη₁_bd ⟨hε, hε_η₁⟩
    have h_step_sum_lt : 2 * C_step * (A + 1) * ε ^ (β - α) < δ / 6 := hη₂_bd ⟨hε, hε_η₂⟩
    let M : ℕ := ⌊A * ε ^ (-α)⌋₊ + 1
    obtain ⟨Y_tilde, hY_ne, hcard, hosc, happrox⟩ := hdisc ε hε hε_ε₁
    rw [hB_eq] at hosc
    refine ⟨Y_tilde, hY_ne, hcard, hosc, ?_⟩
    let Z (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
      ε • fvPrmRescaledD01 (ε ^ (-α)) (Real.rpow_nonneg hε.le _) 0 {u : ℝ | |u| ≤ 1} ω
    let BadSet : Set SkorokhodD01 := {f : SkorokhodD01 | ∀ y ∈ Y_tilde, 3 * ε < unifDistD01 f y}
    have hBad_m : MeasurableSet BadSet := by
      have hset : BadSet = ⋂ y ∈ Y_tilde, {f : SkorokhodD01 | 3 * ε < unifDistD01 f y} := by
        ext f; simp [BadSet]
      rw [hset]
      exact Y_tilde.measurableSet_biInter fun y _ ↦
        measurableSet_lt measurable_const (measurable_unifDistD01_left y)
    have hid := identDistrib_smallJumpD01_scaling hα0 (hα1.trans (by norm_num)) hd₁ hd₂ hε
    have hP_eq : P.real (smallJumpD01 ε ⁻¹' BadSet) = P.real (Z ⁻¹' BadSet) := by
      rw [measureReal_def, measureReal_def, hid.measure_mem_eq hBad_m]
    change P.real (smallJumpD01 ε ⁻¹' BadSet) ≤ δ
    rw [hP_eq]
    let T : ℝ := 2 * ε ^ (-α)
    let E_good : Set (Measure (ℝ × ℝ)) := {ω | fvPrmGood ω}
    let E_simple : Set (Measure (ℝ × ℝ)) := {ω | fvPrmTimeSimple ω}
    let E₁_bad : Set (Measure (ℝ × ℝ)) := {ω | tau (unitTruncProcess · ω) T M ≤ T}
    let E₂_bad : Set (Measure (ℝ × ℝ)) :=
      ⋃ j ∈ Finset.range M,
        {ω | tau (unitTruncProcess · ω) T (j + 1) ≤ T ∧
          tau (unitTruncProcess · ω) T (j + 1) - tau (unitTruncProcess · ω) T j ≤ 2 * ε ^ β}
    have hsub_bad : Z ⁻¹' BadSet ⊆ E_goodᶜ ∪ E_simpleᶜ ∪ E₁_bad ∪ E₂_bad := by
      intro ω hω_bad
      by_cases hg : fvPrmGood ω
      · by_cases hs : fvPrmTimeSimple ω
        · by_cases hE1 : T < tau (unitTruncProcess · ω) T M
          · by_cases hE2 : ∀ j < M, tau (unitTruncProcess · ω) T (j + 1) ≤ T →
                2 * ε ^ β < tau (unitTruncProcess · ω) T (j + 1) - tau (unitTruncProcess · ω) T j
            · obtain ⟨y, hy_mem, hy_approx⟩ :=
                happrox (unitTruncProcess · ω)
                  (by simpa only [unitTruncProcess_apply] using
                    isCadlag_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} ω)
                  (by simpa only [unitTruncProcess_apply] using
                    fvPrmProcess_zero 0 {u : ℝ | |u| ≤ 1} ω)
                  (abs_pathJump_unitTruncProcess_le hg hs) hE1 hE2
              have hunif_le : unifDistD01 (Z ω) y ≤ 3 * ε := by
                refine unifDistD01_le fun t ↦ ?_
                have hZt : Z ω t = ε * unitTruncProcess (ε ^ (-α) * (t : ℝ)) ω := by
                  simp [Z, unitTruncProcess_apply, SkorokhodD01.smul_apply, fvPrmRescaledD01_apply]
                rw [hZt]
                exact hy_approx t
              exact absurd (hω_bad y hy_mem) (not_lt_of_ge hunif_le)
            · push Not at hE2
              rcases hE2 with ⟨j, hjM, hj_hor, hj_le⟩
              exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjM, ⟨hj_hor, hj_le⟩⟩)
          · push Not at hE1
            exact Or.inl (Or.inr hE1)
        · exact Or.inl (Or.inl (Or.inr hs))
      · exact Or.inl (Or.inl (Or.inl hg))
    have hP_good0 : P.real E_goodᶜ = 0 := by
      have h0 : fvStableLaw α d₁ d₂ E_goodᶜ = 0 := ae_iff.mp (ae_fvPrmGood hfv)
      simp [P, measureReal_def, h0]
    have hP_simp0 : P.real E_simpleᶜ = 0 := by
      have h0 : fvStableLaw α d₁ d₂ E_simpleᶜ = 0 := ae_iff.mp (ae_fvPrmTimeSimple hfv.1)
      simp [P, measureReal_def, h0]
    have hM_cond : (24 * (d₁ + d₂) / ((1 - α) * δ)) * ε ^ (-α) ≤ (M : ℝ) := by
      have h1 : (24 * (d₁ + d₂) / ((1 - α) * δ)) * ε ^ (-α) ≤ A * ε ^ (-α) :=
        mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (Real.rpow_nonneg hε.le _)
      have h2 : A * ε ^ (-α) ≤ (M : ℝ) := by
        dsimp only [M]; push_cast; exact (Nat.lt_floor_add_one _).le
      exact h1.trans h2
    have hP_E1 : P.real E₁_bad ≤ δ / 6 :=
      prob_tau_le_bound hα0 hα1 hd₁ hd₂ hε hδ (by dsimp only [M]; omega) hM_cond
    have hP_E2 : P.real E₂_bad ≤ δ / 6 := by
      have h2εβ_pos : 0 < 2 * ε ^ β := by positivity
      have hterm_bd : ∀ j ∈ Finset.range M,
          P.real {ω | tau (unitTruncProcess · ω) T (j + 1) ≤ T ∧
            tau (unitTruncProcess · ω) T (j + 1) - tau (unitTruncProcess · ω) T j ≤
              2 * ε ^ β} ≤ C_step * (2 * ε ^ β) :=
        fun j _ ↦ prob_tau_sub_le_bound hα0 hα1 hd₁ hd₂ h2εβ_pos h2εβ_lt1 T j
      have hunion_le : P.real E₂_bad ≤
          ∑ j ∈ Finset.range M,
            P.real {ω | tau (unitTruncProcess · ω) T (j + 1) ≤ T ∧
              tau (unitTruncProcess · ω) T (j + 1) - tau (unitTruncProcess · ω) T j ≤
                2 * ε ^ β} :=
        measureReal_biUnion_finset_le _ _
      have hM_upper : (M : ℝ) ≤ (A + 1) * ε ^ (-α) := by
        have h1 : 1 ≤ ε ^ (-α) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε_1 (by linarith)
        have hfl : (⌊A * ε ^ (-α)⌋₊ : ℝ) ≤ A * ε ^ (-α) := Nat.floor_le (by positivity)
        dsimp only [M]; push_cast; linarith
      have hpow_comb : ε ^ (-α) * ε ^ β = ε ^ (β - α) := by
        rw [sub_eq_add_neg, add_comm β (-α), Real.rpow_add hε]
      calc P.real E₂_bad
          ≤ ∑ _j ∈ Finset.range M, C_step * (2 * ε ^ β) :=
            hunion_le.trans (Finset.sum_le_sum hterm_bd)
        _ = (M : ℝ) * (C_step * (2 * ε ^ β)) := by simp
        _ ≤ ((A + 1) * ε ^ (-α)) * (C_step * (2 * ε ^ β)) :=
            mul_le_mul_of_nonneg_right hM_upper (by positivity)
        _ = 2 * C_step * (A + 1) * (ε ^ (-α) * ε ^ β) := by ring
        _ = 2 * C_step * (A + 1) * ε ^ (β - α) := by rw [hpow_comb]
        _ ≤ δ / 6 := h_step_sum_lt.le
    have hu1 : P.real (E_goodᶜ ∪ E_simpleᶜ ∪ E₁_bad) ≤
        P.real (E_goodᶜ ∪ E_simpleᶜ) + P.real E₁_bad :=
      measureReal_union_le _ _
    have hu2 : P.real (E_goodᶜ ∪ E_simpleᶜ) ≤ P.real E_goodᶜ + P.real E_simpleᶜ :=
      measureReal_union_le _ _
    calc P.real (Z ⁻¹' BadSet)
        ≤ P.real (E_goodᶜ ∪ E_simpleᶜ ∪ E₁_bad ∪ E₂_bad) :=
          measureReal_mono hsub_bad
      _ ≤ P.real (E_goodᶜ ∪ E_simpleᶜ ∪ E₁_bad) + P.real E₂_bad :=
          measureReal_union_le _ _
      _ ≤ 0 + 0 + δ / 6 + δ / 6 := by linarith
      _ ≤ δ := by linarith

end SmallJumpNet

end

end Papers.arxiv_2605_28204
