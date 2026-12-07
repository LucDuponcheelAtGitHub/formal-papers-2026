module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Quantile
public import Papers.arxiv_2606_30118.MultistageComparison

/-!
# Truncation Inequalities, Quantile Calibration, and Single-Threshold Lower Bounds

This module formalizes stopping-time adaptability and base-reward equivalence for phase-scaled
quantile stopping rules, truncation inequalities connecting the effective-horizon prophet benchmark
to the tail expectation at the acceptance threshold, generalized quantile and randomized
tie-breaking calibration on arbitrary nonnegative distributions, and finite-horizon and asymptotic
competitive-ratio lower bounds for the single-quantile threshold policy in `arXiv:2606.30118v2`.

## Main declarations

- `Papers.arxiv_2606_30118.isStoppingTime_firstAcceptTime`,
  `Papers.arxiv_2606_30118.isStoppingTime_thresholdStoppingTime`,
  `Papers.arxiv_2606_30118.isStoppingTime_tieBreak_firstAcceptTime`: filtration stopping-time
  adaptability of deterministic and tie-breaking threshold rules.
- `Papers.arxiv_2606_30118.stoppedRewardAt_thresholdStoppingTime_decayedReward_eq`,
  `Papers.arxiv_2606_30118.stoppedRewardAt_tieBreak_decayedReward_eq`: pointwise equivalence with
  base-reward stopping across all $\gamma_t \ge 0$.
- `Papers.arxiv_2606_30118.mul_setIntegral_tail_eq_add`,
  `Papers.arxiv_2606_30118.mul_setIntegral_tieBreakAcceptEvent_eq_add`,
  `Papers.arxiv_2606_30118.expectedProphetMax_le_add_mul_integral_max_sub`,
  `Papers.arxiv_2606_30118.effectiveHorizonMaxIntegral_le_add_mul_tail`: tail and survival
  truncation inequalities.
- `Papers.arxiv_2606_30118.baseQuantileThreshold`, `Papers.arxiv_2606_30118.baseTieBreakProb`,
  `Papers.arxiv_2606_30118.baseQuantileThreshold_bracket`,
  `Papers.arxiv_2606_30118.cdf_baseQuantileThreshold_of_continuous`,
  `Papers.arxiv_2606_30118.measureReal_tieBreakAcceptEvent_baseQuantileThreshold`: generalized
  $(1 - 1 / B)$-quantile and atomic tie-breaking calibration.
- `Papers.arxiv_2606_30118.finiteHorizonThresholdFactor`,
  `Papers.arxiv_2606_30118.finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_continuous`,
  `Papers.arxiv_2606_30118.finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_tieBreak`:
  finite-horizon competitive-ratio lower bounds on probability spaces.
- `Papers.arxiv_2606_30118.tendsto_finiteHorizonThresholdFactor`,
  `Papers.arxiv_2606_30118.genThresholdBound_canonical`,
  `Papers.arxiv_2606_30118.genThresholdBound_le_liminf_competitiveRatio_threshold`,
  `Papers.arxiv_2606_30118.genThresholdBound_le_liminf_competitiveRatio_tieBreak`,
  `Papers.arxiv_2606_30118.canonicalThresholdBound_le_liminf_competitiveRatio_threshold`,
  `Papers.arxiv_2606_30118.canonicalThresholdBound_le_liminf_competitiveRatio_tieBreak`:
  asymptotic competitive-ratio lower bounds (Theorems 4 and 7).

## Source correspondence

- `problem.tex` (Section 2) and `upper_bound_common_decay.tex` (Section 4.2, Algorithm 1,
  Remarks 2–3): `isStoppingTime_firstAcceptTime`, `isStoppingTime_thresholdStoppingTime`,
  `isStoppingTime_tieBreak_firstAcceptTime`,
  `stoppedRewardAt_thresholdStoppingTime_decayedReward_eq`,
  `stoppedRewardAt_tieBreak_decayedReward_eq`.
- `proof_lower.tex` (Appendix B.2, Eqs. (68)–(77), Remark 5), `proof_lower_gen.tex` (Appendix B.6,
  Eqs. (157)–(166)), and `proof_continuous_decay_lower.tex` (Appendix B.8, Eq. (67)):
  `mul_setIntegral_eq_add_of_subset`, `mul_setIntegral_tail_eq_add`,
  `mul_setIntegral_tieBreakAcceptEvent_eq_add`, `expectedProphetMax_le_add_mul_integral_max_sub`,
  `one_sub_rpow_le_mul_one_sub`, `effectiveHorizonMaxIntegral_le_add_mul_tail`,
  `baseQuantileThreshold`, `baseTieBreakProb`, `baseQuantileThreshold_bracket`,
  `cdf_baseQuantileThreshold_of_continuous`,
  `measureReal_tieBreakAcceptEvent_baseQuantileThreshold`.
- `upper_bound_common_decay.tex` (Section 4.2, Theorem 4) and `upper_bound.tex` (Section 6,
  Theorem 7): `finiteHorizonThresholdFactor`,
  `finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_continuous`,
  `finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_tieBreak`,
  `tendsto_genEffectiveHorizon_div`, `tendsto_finiteHorizonThresholdFactor`,
  `genThresholdBound_canonical`, `tendsto_canonical_finiteHorizonThresholdFactor`,
  `genThresholdBound_le_liminf_competitiveRatio_threshold`,
  `genThresholdBound_le_liminf_competitiveRatio_tieBreak`,
  `canonicalThresholdBound_le_liminf_competitiveRatio_threshold`,
  `canonicalThresholdBound_le_liminf_competitiveRatio_tieBreak`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Stopping-time adaptability and phase-threshold equivalence -/

/-- If each stage acceptance event $A_i$ ($i < n$) is measurable with respect to $\mathcal{F}_i$,
then the finite-horizon first acceptance time `firstAcceptTime A n` is a stopping time with respect
to the filtration $\mathcal{F}$. -/
theorem isStoppingTime_firstAcceptTime {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℕ m)
    {A : ℕ → Set Ω} {n : ℕ} (hA : ∀ i < n, MeasurableSet[ℱ i] (A i)) :
    IsStoppingTime ℱ (fun ω ↦ (firstAcceptTime A n ω : ℕ∞)) := by
  intro i
  change MeasurableSet[ℱ i] {ω : Ω | (firstAcceptTime A n ω : WithTop ℕ) ≤ (i : WithTop ℕ)}
  have hcoe : {ω : Ω | (firstAcceptTime A n ω : WithTop ℕ) ≤ (i : WithTop ℕ)} =
      {ω : Ω | firstAcceptTime A n ω ≤ i} := Set.ext fun _ ↦ WithTop.coe_le_coe
  rw [hcoe]
  by_cases hi : i < n
  · have hunion : {ω : Ω | firstAcceptTime A n ω ≤ i} = ⋃ k ∈ Finset.range (i + 1), A k := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨fun hle ↦ ?_, fun ⟨k, hki, hkA⟩ ↦ ?_⟩
      · by_contra hnot; push Not at hnot
        have hgt := (lt_firstAcceptTime_iff A hi ω).mpr hnot; omega
      · by_contra hnotle
        exact (lt_firstAcceptTime_iff A hi ω).mp (Nat.lt_of_not_le hnotle) k hki hkA
    rw [hunion]
    refine Finset.measurableSet_biUnion (Finset.range (i + 1)) fun k hk ↦ ?_
    have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact ℱ.mono hki _ (hA k (lt_of_le_of_lt hki hi))
  · have huniv : {ω : Ω | firstAcceptTime A n ω ≤ i} = univ :=
      eq_univ_of_forall fun ω ↦ le_trans (firstAcceptTime_le A n ω) (Nat.le_of_not_lt hi)
    rw [huniv]
    exact @MeasurableSet.univ Ω (ℱ i)

/-- For strongly measurable stage rewards $X_i$, `thresholdStoppingTime X α n` is a stopping time
with respect to the natural filtration generated by $X$. -/
theorem isStoppingTime_thresholdStoppingTime {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable (X i)) (α : ℕ → ℝ) (n : ℕ) :
    IsStoppingTime (Filtration.natural X hX) (fun ω ↦ (thresholdStoppingTime X α n ω : ℕ∞)) :=
  isStoppingTime_firstAcceptTime (Filtration.natural X hX) fun i _ ↦
    (Filtration.stronglyAdapted_natural hX i).measurable measurableSet_Ioi

/-- For strongly measurable paired stage observations $(X_i, U_i)$, the randomized tie-breaking
first acceptance time `firstAcceptTime (tieBreakAcceptEvent X U α θ) n` is a stopping time with
respect to the natural filtration generated by $(X, U)$. -/
theorem isStoppingTime_tieBreak_firstAcceptTime {Ω : Type*} [MeasurableSpace Ω]
    {X U : ℕ → Ω → ℝ} (hXU : ∀ i, StronglyMeasurable (fun ω ↦ (X i ω, U i ω)))
    (α θ : ℕ → ℝ) (n : ℕ) :
    IsStoppingTime (Filtration.natural (fun i ω ↦ (X i ω, U i ω)) hXU)
      (fun ω ↦ (firstAcceptTime (tieBreakAcceptEvent X U α θ) n ω : ℕ∞)) := by
  refine isStoppingTime_firstAcceptTime
    (Filtration.natural (fun i ω ↦ (X i ω, U i ω)) hXU) fun i _ ↦ ?_
  have hset :
      tieBreakAcceptEvent X U α θ i =
        (fun ω ↦ (X i ω, U i ω)) ⁻¹' ((Ioi (α i) ×ˢ (univ : Set ℝ)) ∪ ({α i} ×ˢ Iic (θ i))) := by
    ext ω; simp [tieBreakAcceptEvent_def]
  rw [hset]
  exact (Filtration.stronglyAdapted_natural hXU i).measurable
    ((measurableSet_Ioi.prod MeasurableSet.univ).union
      ((measurableSet_singleton (α i)).prod measurableSet_Iic))

private theorem cumDecay_eq_zero_of_le {γ : ℕ → ℝ} {s s' : ℕ} (hle : s ≤ s')
    (hzero : cumDecay γ s = 0) : cumDecay γ s' = 0 := by
  induction s' with
  | zero => rwa [← Nat.eq_zero_of_le_zero hle]
  | succ t ih =>
    rcases Nat.of_le_succ hle with hlt | rfl
    · rw [cumDecay_succ, ih hlt, zero_mul]
    · exact hzero

private theorem stageDecay_eq_zero_of_le {γ : ℕ → ℝ} (n_s : ℕ → ℕ) (S : ℕ) {j k : ℕ} (hjk : j ≤ k)
    (hzero : stageDecay γ n_s S j = 0) : stageDecay γ n_s S k = 0 := by
  refine cumDecay_eq_zero_of_le ?_ hzero
  rw [stagePhase_def, stagePhase_def]
  exact Finset.card_le_card fun t ht ↦ by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, le_trans ht.2 hjk⟩

private theorem stoppedRewardAt_decayedReward_firstAcceptTime_eq {Ω : Type*} {γ : ℕ → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (n_s : ℕ → ℕ) (S : ℕ) (Y : ℕ → Ω → ℝ) {A₁ A₂ : ℕ → Set Ω} {ω : Ω}
    (hagree : ∀ i < cumPhaseLen n_s S, 0 < stageDecay γ n_s S i → (ω ∈ A₁ i ↔ ω ∈ A₂ i)) :
    stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (firstAcceptTime A₁ (cumPhaseLen n_s S)) ω =
      stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (firstAcceptTime A₂ (cumPhaseLen n_s S)) ω := by
  set N := cumPhaseLen n_s S
  set τ₁ := firstAcceptTime A₁ N ω
  set τ₂ := firstAcceptTime A₂ N ω
  set m := min τ₁ τ₂
  by_cases hmN : N ≤ m
  · have h1 : ¬ τ₁ < N := not_lt.mpr (le_trans hmN (Nat.min_le_left _ _))
    have h2 : ¬ τ₂ < N := not_lt.mpr (le_trans hmN (Nat.min_le_right _ _))
    simp [stoppedRewardAt_def, τ₁, τ₂, h1, h2]
  · have hm_lt : m < N := Nat.lt_of_not_ge hmN
    by_cases hzero : stageDecay γ n_s S m = 0
    · have h1 : stoppedRewardAt (decayedReward γ n_s S Y) N (firstAcceptTime A₁ N) ω = 0 := by
        rw [stoppedRewardAt_def]; split_ifs
        · rw [decayedReward_def, stageDecay_eq_zero_of_le n_s S (Nat.min_le_left _ _) hzero,
            zero_mul]
        · rfl
      have h2 : stoppedRewardAt (decayedReward γ n_s S Y) N (firstAcceptTime A₂ N) ω = 0 := by
        rw [stoppedRewardAt_def]; split_ifs
        · rw [decayedReward_def, stageDecay_eq_zero_of_le n_s S (Nat.min_le_right _ _) hzero,
            zero_mul]
        · rfl
      rw [h1, h2]
    · have hiff_le : ∀ j ≤ m, ω ∈ A₁ j ↔ ω ∈ A₂ j := fun j hjm ↦
        hagree j (lt_of_le_of_lt hjm hm_lt)
          (lt_of_le_of_ne (cumDecay_nonneg hγ0 _)
            (Ne.symm fun hjz ↦ hzero (stageDecay_eq_zero_of_le n_s S hjm hjz)))
      have heq : τ₁ = τ₂ := by
        rcases min_choice τ₁ τ₂ with hm1 | hm2
        · have hlt : τ₁ < N := hm1 ▸ hm_lt
          obtain ⟨hmem1, hnot1⟩ := (firstAcceptTime_eq_iff A₁ hlt ω).mp rfl
          refine ((firstAcceptTime_eq_iff A₂ hlt ω).mpr
            ⟨(hiff_le τ₁ (le_of_eq hm1.symm)).mp hmem1,
              fun j hj hA₂ ↦
                hnot1 j hj ((hiff_le j (le_trans (le_of_lt hj) (le_of_eq hm1.symm))).mpr hA₂)⟩).symm
        · have hlt : τ₂ < N := hm2 ▸ hm_lt
          obtain ⟨hmem2, hnot2⟩ := (firstAcceptTime_eq_iff A₂ hlt ω).mp rfl
          exact (firstAcceptTime_eq_iff A₁ hlt ω).mpr
            ⟨(hiff_le τ₂ (le_of_eq hm2.symm)).mpr hmem2,
              fun j hj hA₁ ↦
                hnot2 j hj ((hiff_le j (le_trans (le_of_lt hj) (le_of_eq hm2.symm))).mp hA₁)⟩
      rw [stoppedRewardAt_def, stoppedRewardAt_def]
      change (if τ₁ < N then decayedReward γ n_s S Y τ₁ ω else 0) =
        if τ₂ < N then decayedReward γ n_s S Y τ₂ ω else 0
      rw [heq]

/-- Pointwise stopped-reward equivalence between applying `thresholdStoppingTime` to the decayed
observations $X_i = \Gamma_s Y_i$ with phase-scaled thresholds $\Gamma_s \alpha_1$ and stopping at
the first base-reward exceedance $Y_i > \alpha_1$, valid for all nonnegative decay profiles
$\gamma_t \ge 0$ (including zero-decay phases). -/
theorem stoppedRewardAt_thresholdStoppingTime_decayedReward_eq {Ω : Type*} {γ : ℕ → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (n_s : ℕ → ℕ) (S : ℕ) (Y : ℕ → Ω → ℝ) (α₁ : ℝ) (ω : Ω) :
    stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (thresholdStoppingTime (decayedReward γ n_s S Y)
          (fun i ↦ stageDecay γ n_s S i * α₁) (cumPhaseLen n_s S)) ω =
      stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (firstAcceptTime (fun i ↦ {ω' | α₁ < Y i ω'}) (cumPhaseLen n_s S)) ω := by
  rw [show thresholdStoppingTime (decayedReward γ n_s S Y) (fun i ↦ stageDecay γ n_s S i * α₁)
      (cumPhaseLen n_s S) = firstAcceptTime
        (thresholdAcceptEvent (decayedReward γ n_s S Y) (fun i ↦ stageDecay γ n_s S i * α₁))
        (cumPhaseLen n_s S) from funext (thresholdStoppingTime_def _ _ _)]
  refine stoppedRewardAt_decayedReward_firstAcceptTime_eq hγ0 n_s S Y fun i _ hpos ↦ ?_
  simp only [thresholdAcceptEvent_def, decayedReward_def, mem_ofPred_eq]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (le_of_lt hpos), fun h ↦ mul_lt_mul_of_pos_left h hpos⟩

/-- Pointwise stopped-reward equivalence between randomized tie-breaking on decayed observations
$X_i = \Gamma_s Y_i$ with phase-scaled thresholds $\Gamma_s \alpha_1$ and randomized tie-breaking
on the base rewards $Y_i$ at threshold $\alpha_1$, valid for all nonnegative decay profiles
$\gamma_t \ge 0$ (including zero-decay phases). -/
theorem stoppedRewardAt_tieBreak_decayedReward_eq {Ω : Type*} {γ : ℕ → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (n_s : ℕ → ℕ) (S : ℕ) (Y U : ℕ → Ω → ℝ) (α₁ θ : ℝ) (ω : Ω) :
    stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (firstAcceptTime
          (tieBreakAcceptEvent (decayedReward γ n_s S Y) U
            (fun i ↦ stageDecay γ n_s S i * α₁) (fun _ ↦ θ))
          (cumPhaseLen n_s S)) ω =
      stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (firstAcceptTime (tieBreakAcceptEvent Y U (fun _ ↦ α₁) (fun _ ↦ θ))
          (cumPhaseLen n_s S)) ω := by
  refine stoppedRewardAt_decayedReward_firstAcceptTime_eq hγ0 n_s S Y fun i _ hpos ↦ ?_
  simp only [tieBreakAcceptEvent_def, decayedReward_def, mem_union, mem_inter_iff, mem_ofPred_eq]
  have hlt : stageDecay γ n_s S i * α₁ < stageDecay γ n_s S i * Y i ω ↔ α₁ < Y i ω :=
    ⟨fun h ↦ lt_of_mul_lt_mul_left h (le_of_lt hpos), fun h ↦ mul_lt_mul_of_pos_left h hpos⟩
  rw [hlt, mul_right_inj' (ne_of_gt hpos)]

/-! ### Truncation inequalities for tail moments, prophet maxima, and survival integrals -/

/-- Pointwise truncation decomposition $Y(\omega) \mathbf{1}_A(\omega) = \max(Y(\omega) - \alpha, 0)
+ \alpha \mathbf{1}_A(\omega)$ for any event $A$ sandwiched between $\{Y > \alpha\}$ and
$\{Y \ge \alpha\}$ (covering both strict threshold acceptance and randomized tie-breaking). -/
theorem indicator_eq_max_sub_add_of_subset {Ω : Type*} (Y : Ω → ℝ) (α : ℝ) {A : Set Ω}
    (hsub1 : {ω | α < Y ω} ⊆ A) (hsub2 : A ⊆ {ω | α ≤ Y ω}) (ω : Ω) :
    A.indicator Y ω = max (Y ω - α) 0 + α * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hA : ω ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA,
      max_eq_left (sub_nonneg.mpr (hsub2 hA))]
    ring
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA,
      max_eq_right (sub_nonpos.mpr (le_of_not_gt fun hlt ↦ hA (hsub1 hlt)))]
    ring

/-- Expected tail truncation identity $B \mathbb{E}[Y \mathbf{1}_A] = B \mathbb{E}[\max(Y - \alpha,
0)] + \alpha$ for any measurable event $A$ with $\{Y > \alpha\} \subseteq A \subseteq \{Y \ge
\alpha\}$ and $\mu_{\mathbb{R}}(A) = 1 / B$. -/
theorem mul_setIntegral_eq_add_of_subset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Y : Ω → ℝ} {α B : ℝ} {A : Set Ω} (hA : MeasurableSet A)
    (hsub1 : {ω | α < Y ω} ⊆ A) (hsub2 : A ⊆ {ω | α ≤ Y ω})
    (hInt : Integrable (fun ω ↦ max (Y ω - α) 0) μ) (hB : B ≠ 0) (hprob : μ.real A = B⁻¹) :
    B * ∫ ω in A, Y ω ∂μ = B * (∫ ω, max (Y ω - α) 0 ∂μ) + α := by
  have hInt1 : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [← integral_indicator hA,
    show A.indicator Y = fun ω ↦ max (Y ω - α) 0 + α * A.indicator (fun _ ↦ (1 : ℝ)) ω from
      funext (indicator_eq_max_sub_add_of_subset Y α hsub1 hsub2),
    integral_add hInt (hInt1.const_mul α), integral_const_mul, integral_indicator hA,
    setIntegral_const, smul_eq_mul, mul_one, hprob]
  field_simp

/-- Expected tail truncation identity $B \mathbb{E}[Y \mathbf{1}\{Y > \alpha_1\}] =
B \mathbb{E}[\max(Y - \alpha_1, 0)] + \alpha_1$ when $\mathbb{P}(Y > \alpha_1) = 1 / B$. -/
theorem mul_setIntegral_tail_eq_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {α₁ B : ℝ}
    (hInt : Integrable (fun ω ↦ max (Y ω - α₁) 0) μ) (hB : B ≠ 0)
    (hprob : μ.real {ω | α₁ < Y ω} = B⁻¹) :
    B * ∫ ω in {ω | α₁ < Y ω}, Y ω ∂μ = B * (∫ ω, max (Y ω - α₁) 0 ∂μ) + α₁ :=
  mul_setIntegral_eq_add_of_subset μ (measurableSet_lt measurable_const hY) Subset.rfl
    (fun _ h ↦ mem_ofPred.mpr (le_of_lt (mem_ofPred.mp h))) hInt hB hprob

/-- Expected tail truncation identity for the randomized tie-breaking acceptance event
`tieBreakAcceptEvent` when $\mathbb{P}(A_i) = 1 / B$. -/
theorem mul_setIntegral_tieBreakAcceptEvent_eq_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X U : ℕ → Ω → ℝ} {α θ : ℕ → ℝ} {i : ℕ} {B : ℝ}
    (hA : MeasurableSet (tieBreakAcceptEvent X U α θ i))
    (hInt : Integrable (fun ω ↦ max (X i ω - α i) 0) μ) (hB : B ≠ 0)
    (hprob : μ.real (tieBreakAcceptEvent X U α θ i) = B⁻¹) :
    B * ∫ ω in tieBreakAcceptEvent X U α θ i, X i ω ∂μ =
      B * (∫ ω, max (X i ω - α i) 0 ∂μ) + α i := by
  refine mul_setIntegral_eq_add_of_subset μ hA subset_union_left (fun ω hω ↦ ?_) hInt hB hprob
  rcases hω with hlt | ⟨heq, _⟩
  · exact le_of_lt (mem_ofPred.mp hlt)
  · exact le_of_eq (mem_ofPred.mp heq).symm

/-- Pointwise bound $\max(\max_{i < m} Y_i - \alpha, 0) \le \sum_{i < m} \max(Y_i - \alpha, 0)$ for
$\alpha \ge 0$. -/
theorem max_prophetMax_sub_le_sum {Ω : Type*} (Y : ℕ → Ω → ℝ) (m : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (ω : Ω) :
    max (prophetMax Y m ω - α) 0 ≤ ∑ i ∈ Finset.range m, max (Y i ω - α) 0 := by
  induction m with
  | zero =>
    simp only [prophetMax_zero, zero_sub, Finset.range_zero, Finset.sum_empty]
    exact max_le (neg_nonpos.mpr hα) le_rfl
  | succ m ih =>
    rw [prophetMax_succ, Finset.sum_range_succ]
    have hns : 0 ≤ ∑ i ∈ Finset.range m, max (Y i ω - α) 0 :=
      Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    have hnl : 0 ≤ max (Y m ω - α) 0 := le_max_right _ _
    refine max_le ?_ (add_nonneg hns hnl)
    rcases max_choice (prophetMax Y m ω) (Y m ω) with hl | hr
    · rw [hl]; exact le_trans (le_trans (le_max_left _ _) ih) (le_add_of_nonneg_right hnl)
    · rw [hr]; exact le_trans (le_max_left _ _) (le_add_of_nonneg_left hns)

/-- Pointwise upper bound on the prophet maximum by $\alpha + \sum_{i < m} \max(Y_i - \alpha, 0)$
for $\alpha \ge 0$. -/
theorem prophetMax_le_add_sum_max_sub {Ω : Type*} (Y : ℕ → Ω → ℝ) (m : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (ω : Ω) :
    prophetMax Y m ω ≤ α + ∑ i ∈ Finset.range m, max (Y i ω - α) 0 := by
  linarith [le_max_left (prophetMax Y m ω - α) 0, max_prophetMax_sub_le_sum Y m hα ω]

/-- Expected prophet maximum truncation inequality $\mathbb{E}[\max_{i < m} Y_i] \le \alpha +
m \mathbb{E}[\max(Y_0 - \alpha, 0)]$ for identically distributed truncated tail moments. -/
theorem expectedProphetMax_le_add_mul_integral_max_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hInt : ∀ i < m, Integrable (fun ω ↦ max (Y i ω - α) 0) μ)
    (hident : ∀ i < m, (∫ ω, max (Y i ω - α) 0 ∂μ) = ∫ ω, max (Y 0 ω - α) 0 ∂μ) :
    expectedProphetMax μ Y m ≤ α + (m : ℝ) * ∫ ω, max (Y 0 ω - α) 0 ∂μ := by
  have hInt_sum : Integrable (fun ω ↦ ∑ i ∈ Finset.range m, max (Y i ω - α) 0) μ :=
    integrable_finsetSum (Finset.range m) fun i hi ↦ hInt i (Finset.mem_range.mp hi)
  have hmono :
      expectedProphetMax μ Y m ≤ ∫ ω, (α + ∑ i ∈ Finset.range m, max (Y i ω - α) 0) ∂μ := by
    rw [expectedProphetMax_def]
    exact integral_mono_of_nonneg (Eventually.of_forall (prophetMax_nonneg Y m))
      ((integrable_const α).add hInt_sum)
      (Eventually.of_forall (prophetMax_le_add_sum_max_sub Y m hα))
  refine le_trans hmono (le_of_eq ?_)
  rw [integral_add (integrable_const α) hInt_sum, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul,
    integral_finsetSum (Finset.range m) fun i hi ↦ hInt i (Finset.mem_range.mp hi),
    Finset.sum_congr rfl fun i hi ↦ hident i (Finset.mem_range.mp hi),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Bernoulli-type power inequality $1 - u^b \le b (1 - u)$ for all $u \in [0, 1]$ and $b \ge 1$,
proved via the two-point weighted AM-GM inequality. -/
theorem one_sub_rpow_le_mul_one_sub {u b : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) (hb : 1 ≤ b) :
    1 - u ^ b ≤ b * (1 - u) := by
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  let w : Fin 2 → ℝ := ![b⁻¹, 1 - b⁻¹]
  let z : Fin 2 → ℝ := ![u ^ b, 1]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i
    · exact inv_nonneg.mpr (le_of_lt hbpos)
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hb)
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z i := fun i _ ↦ by
    fin_cases i
    · exact Real.rpow_nonneg hu0 b
    · exact zero_le_one
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw
    (by simp [w, Fin.sum_univ_two]) hz
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    w, z, Real.one_rpow, mul_one, ← Real.rpow_mul hu0, mul_inv_cancel₀ (ne_of_gt hbpos),
    Real.rpow_one] at hamgm
  have hmul : b * u ≤ b * (b⁻¹ * u ^ b + (1 - b⁻¹)) :=
    mul_le_mul_of_nonneg_left hamgm (le_of_lt hbpos)
  have hsimpl : b * (b⁻¹ * u ^ b + (1 - b⁻¹)) = u ^ b + b - 1 := by
    calc b * (b⁻¹ * u ^ b + (1 - b⁻¹)) = (b * b⁻¹) * u ^ b + b - b * b⁻¹ := by ring
      _ = 1 * u ^ b + b - 1 := by rw [mul_inv_cancel₀ (ne_of_gt hbpos)]
      _ = u ^ b + b - 1 := by ring
  linarith

/-- Fractional survival-integral truncation bound
$\int_0^\infty (1 - F(z)^b)\,dz \le \alpha + b \int_\alpha^\infty (1 - F(z))\,dz$ for $b \ge 1$ and
$\alpha \ge 0$. -/
theorem effectiveHorizonMaxIntegral_le_add_mul_tail {F : ℝ → ℝ} {b α : ℝ} (hb : 1 ≤ b)
    (hα : 0 ≤ α) (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hInt : IntegrableOn (fun z ↦ 1 - F z) (Ioi α)) :
    effectiveHorizonMaxIntegral F b ≤ α + b * ∫ z in Ioi α, (1 - F z) := by
  have hb0 : 0 ≤ b := le_trans zero_le_one hb
  let g : ℝ → ℝ :=
    (Ioc 0 α).indicator (fun _ ↦ (1 : ℝ)) + (Ioi α).indicator (fun z ↦ b * (1 - F z))
  have hInt_Ioc : IntegrableOn (fun _ ↦ (1 : ℝ)) (Ioc (0 : ℝ) α) := by
    rw [integrableOn_const_iff]; right; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hInt_g1 : IntegrableOn ((Ioc 0 α).indicator (fun _ ↦ (1 : ℝ))) (Ioi (0 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hInt_Ioc |>.integrableOn
  have hInt_g2 : IntegrableOn ((Ioi α).indicator (fun z ↦ b * (1 - F z))) (Ioi (0 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (hInt.const_mul b) |>.integrableOn
  have hmono : effectiveHorizonMaxIntegral F b ≤ ∫ z in Ioi (0 : ℝ), g z := by
    rw [effectiveHorizonMaxIntegral_def]
    refine setIntegral_mono_of_nonneg
      (fun z hz ↦ sub_nonneg.mpr (Real.rpow_le_one (hF0 z hz) (hF1 z hz) hb0))
      (fun z hz ↦ ?_) (hInt_g1.add hInt_g2)
    simp only [g, Pi.add_apply]
    by_cases hle : z ≤ α
    · rw [Set.indicator_of_mem (⟨hz, hle⟩ : z ∈ Ioc 0 α),
        Set.indicator_of_notMem (not_lt.mpr hle : z ∉ Ioi α), add_zero]
      exact sub_le_self 1 (Real.rpow_nonneg (hF0 z hz) b)
    · rw [Set.indicator_of_notMem (fun h : z ∈ Ioc 0 α ↦ hle h.2),
        Set.indicator_of_mem (lt_of_not_ge hle : z ∈ Ioi α), zero_add]
      exact one_sub_rpow_le_mul_one_sub (hF0 z hz) (hF1 z hz) hb
  refine le_trans hmono (le_of_eq ?_)
  change ∫ z in Ioi (0 : ℝ), ((Ioc 0 α).indicator (fun _ ↦ (1 : ℝ)) z +
    (Ioi α).indicator (fun z ↦ b * (1 - F z)) z) = α + b * ∫ z in Ioi α, (1 - F z)
  rw [integral_add hInt_g1 hInt_g2, setIntegral_indicator measurableSet_Ioc,
    setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi hα), setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc_of_le hα, sub_zero, integral_const_mul]

/-! ### Generalized $(1 - 1 / B)$-quantile calibration and tie-breaking -/

/-- Generalized $(1 - 1 / B)$-quantile threshold $\alpha_1 = \inf\{x \in \mathbb{R} :
1 - B^{-1} \le F_{Y_0}(x)\}$ of a base reward random variable $Y_0$ under measure $\mu$. -/
noncomputable def baseQuantileThreshold {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y₀ : Ω → ℝ) (B : ℝ) : ℝ :=
  (μ.map Y₀).quantile (1 - B⁻¹)

/-- Unfolding lemma for `baseQuantileThreshold`. -/
theorem baseQuantileThreshold_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y₀ : Ω → ℝ) (B : ℝ) :
    baseQuantileThreshold μ Y₀ B = (μ.map Y₀).quantile (1 - B⁻¹) := by rfl

/-- Randomized tie-breaking probability
$\theta = \frac{B^{-1} - \mathbb{P}(Y_0 > \alpha_1)}{\mathbb{P}(Y_0 = \alpha_1)}$ (with
$\theta = 0$ when $\mathbb{P}(Y_0 = \alpha_1) = 0$) at the generalized $(1 - 1 / B)$-quantile
threshold $\alpha_1$. -/
noncomputable def baseTieBreakProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y₀ : Ω → ℝ) (B : ℝ) : ℝ :=
  let α₁ := baseQuantileThreshold μ Y₀ B
  if μ.real {ω | Y₀ ω = α₁} = 0 then 0
  else (B⁻¹ - μ.real {ω | α₁ < Y₀ ω}) / μ.real {ω | Y₀ ω = α₁}

/-- Unfolding lemma for `baseTieBreakProb`. -/
theorem baseTieBreakProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y₀ : Ω → ℝ) (B : ℝ) :
    baseTieBreakProb μ Y₀ B =
      let α₁ := baseQuantileThreshold μ Y₀ B
      if μ.real {ω | Y₀ ω = α₁} = 0 then 0
      else (B⁻¹ - μ.real {ω | α₁ < Y₀ ω}) / μ.real {ω | Y₀ ω = α₁} := by rfl

/-- For a nonnegative measurable base reward $Y_0$ on a probability space and $B \ge 1$, the
generalized $(1 - 1 / B)$-quantile threshold `baseQuantileThreshold μ Y₀ B` is nonnegative. -/
theorem baseQuantileThreshold_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) {B : ℝ} (hB : 1 ≤ B) :
    0 ≤ baseQuantileThreshold μ Y₀ B := by
  have : IsProbabilityMeasure (μ.map Y₀) :=
    (Measure.isProbabilityMeasure_map_iff hY₀_meas.aemeasurable).mpr inferInstance
  rw [baseQuantileThreshold_def]
  rcases eq_or_lt_of_le hB with rfl | hBlt
  · simp
  · have hae : ∀ᵐ x ∂(μ.map Y₀), x ∈ Ici (0 : ℝ) :=
      (ae_map_iff hY₀_meas.aemeasurable measurableSet_Ici).mpr (Eventually.of_forall hY₀_nn)
    exact ordConnected_Ici.quantile_mem hae (sub_pos.mpr (inv_lt_one_of_one_lt₀ hBlt))
      (sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hBlt)))

/-- Generalized quantile bracket inequalities for any nonnegative measurable base reward $Y_0$ on
a probability space and $B \ge 1$: $\mu_{\mathbb{R}}\{Y_0 < \alpha_1\} \le 1 - B^{-1} \le
F_{Y_0}(\alpha_1)$, or equivalently $\mu_{\mathbb{R}}\{Y_0 > \alpha_1\} \le B^{-1} \le
\mu_{\mathbb{R}}\{Y_0 \ge \alpha_1\}$. -/
theorem baseQuantileThreshold_bracket {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) {B : ℝ} (hB : 1 ≤ B) :
    μ.real {ω | Y₀ ω < baseQuantileThreshold μ Y₀ B} ≤ 1 - B⁻¹ ∧
      1 - B⁻¹ ≤ ProbabilityTheory.cdf (μ.map Y₀) (baseQuantileThreshold μ Y₀ B) ∧
      μ.real {ω | baseQuantileThreshold μ Y₀ B < Y₀ ω} ≤ B⁻¹ ∧
      B⁻¹ ≤ μ.real {ω | baseQuantileThreshold μ Y₀ B ≤ Y₀ ω} := by
  have : IsProbabilityMeasure (μ.map Y₀) :=
    (Measure.isProbabilityMeasure_map_iff hY₀_meas.aemeasurable).mpr inferInstance
  set α₁ := baseQuantileThreshold μ Y₀ B
  have hlt_le : μ.real {ω | Y₀ ω < α₁} ≤ 1 - B⁻¹ := by
    rcases eq_or_lt_of_le hB with rfl | hBlt
    · have hα0 : α₁ = 0 := by simp [α₁, baseQuantileThreshold_def]
      have hempty : {ω | Y₀ ω < α₁} = ∅ := by ext ω; simp [hα0, not_lt.mpr (hY₀_nn ω)]
      simp [hempty]
    · have hmap : μ.real {ω | Y₀ ω < α₁} = (μ.map Y₀).real (Iio α₁) :=
        (map_measureReal_apply hY₀_meas measurableSet_Iio).symm
      rw [hmap]
      exact (μ.map Y₀).measureReal_Iio_quantile_le (sub_pos.mpr (inv_lt_one_of_one_lt₀ hBlt))
  have hle_cdf : 1 - B⁻¹ ≤ ProbabilityTheory.cdf (μ.map Y₀) α₁ := by
    rcases eq_or_lt_of_le hB with rfl | hBlt
    · simpa using ProbabilityTheory.cdf_nonneg (μ.map Y₀) α₁
    · exact (μ.map Y₀).le_cdf_quantile (sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hBlt)))
  have hgt_le : μ.real {ω | α₁ < Y₀ ω} ≤ B⁻¹ := by
    rw [measureReal_gt_eq_one_sub_cdf μ hY₀_meas α₁]; linarith
  have hge_ge : B⁻¹ ≤ μ.real {ω | α₁ ≤ Y₀ ω} := by
    have hcompl : {ω | α₁ ≤ Y₀ ω} = {ω | Y₀ ω < α₁}ᶜ := by ext ω; simp [not_lt]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt hY₀_meas measurable_const)]; linarith
  exact ⟨hlt_le, hle_cdf, hgt_le, hge_ge⟩

/-- When the cumulative distribution function of $Y_0 \ge 0$ is continuous and $B \ge 1$, the
generalized quantile threshold `baseQuantileThreshold μ Y₀ B` satisfies
$F_{Y_0}(\alpha_1) = 1 - B^{-1}$ exactly. -/
theorem cdf_baseQuantileThreshold_of_continuous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) (hcont : Continuous (ProbabilityTheory.cdf (μ.map Y₀)))
    {B : ℝ} (hB : 1 ≤ B) :
    ProbabilityTheory.cdf (μ.map Y₀) (baseQuantileThreshold μ Y₀ B) = 1 - B⁻¹ := by
  have : IsProbabilityMeasure (μ.map Y₀) :=
    (Measure.isProbabilityMeasure_map_iff hY₀_meas.aemeasurable).mpr inferInstance
  rw [baseQuantileThreshold_def]
  rcases eq_or_lt_of_le hB with rfl | hBlt
  · simp only [inv_one, sub_self, Measure.quantile_of_nonpos _ le_rfl]
    have hsing : (μ.map Y₀) {0} = 0 :=
      ((μ.map Y₀).continuousAt_cdf_iff 0).mp hcont.continuousAt
    have hIio : (μ.map Y₀) (Iio 0) = 0 := by
      rw [Measure.map_apply hY₀_meas measurableSet_Iio]
      have hempty : Y₀ ⁻¹' Iio 0 = ∅ := by ext ω; simp [not_lt.mpr (hY₀_nn ω)]
      rw [hempty, measure_empty]
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, ← Iio_union_right,
      measure_union_null hIio hsing, ENNReal.toReal_zero]
  · exact (μ.map Y₀).cdf_quantile hcont (sub_pos.mpr (inv_lt_one_of_one_lt₀ hBlt))
      (sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hBlt)))

/-- When the cumulative distribution function of $Y_0 \ge 0$ is continuous and $B \ge 1$, the
exceedance probability $\mu_{\mathbb{R}}\{Y_0 > \alpha_1\}$ at `baseQuantileThreshold μ Y₀ B`
equals $B^{-1}$. -/
theorem measureReal_gt_baseQuantileThreshold_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) (hcont : Continuous (ProbabilityTheory.cdf (μ.map Y₀)))
    {B : ℝ} (hB : 1 ≤ B) :
    μ.real {ω | baseQuantileThreshold μ Y₀ B < Y₀ ω} = B⁻¹ := by
  rw [measureReal_gt_eq_one_sub_cdf μ hY₀_meas,
    cdf_baseQuantileThreshold_of_continuous μ hY₀_meas hY₀_nn hcont hB]; ring

private theorem measureReal_ge_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀) (α₁ : ℝ) :
    μ.real {ω | α₁ ≤ Y₀ ω} = μ.real {ω | α₁ < Y₀ ω} + μ.real {ω | Y₀ ω = α₁} := by
  have hunion : {ω | α₁ ≤ Y₀ ω} = {ω | α₁ < Y₀ ω} ∪ {ω | Y₀ ω = α₁} := by
    ext ω; simp [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint {ω | α₁ < Y₀ ω} {ω | Y₀ ω = α₁} := by
    rw [Set.disjoint_left]; intro ω (h1 : α₁ < Y₀ ω) (h2 : Y₀ ω = α₁); linarith
  rw [hunion, measureReal_union hdisj (measurableSet_eq_fun hY₀_meas measurable_const)]

/-- For a nonnegative measurable base reward $Y_0$ on a probability space and $B \ge 1$, the
tie-breaking probability `baseTieBreakProb μ Y₀ B` lies in $[0, 1]$. -/
theorem baseTieBreakProb_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) {B : ℝ} (hB : 1 ≤ B) :
    baseTieBreakProb μ Y₀ B ∈ Icc (0 : ℝ) 1 := by
  set α₁ := baseQuantileThreshold μ Y₀ B
  obtain ⟨_, _, hgt_le, hge_ge⟩ := baseQuantileThreshold_bracket μ hY₀_meas hY₀_nn hB
  have hsplit := measureReal_ge_split μ hY₀_meas α₁
  rw [baseTieBreakProb_def]
  change (if μ.real {ω | Y₀ ω = α₁} = 0 then 0
    else (B⁻¹ - μ.real {ω | α₁ < Y₀ ω}) / μ.real {ω | Y₀ ω = α₁}) ∈ Icc 0 1
  split_ifs with hp0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hp_pos : 0 < μ.real {ω | Y₀ ω = α₁} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    exact ⟨div_nonneg (sub_nonneg.mpr hgt_le) (le_of_lt hp_pos),
      (div_le_one hp_pos).mpr (by linarith)⟩

/-- Under randomized tie-breaking with threshold `baseQuantileThreshold μ (Y 0) B` and parameter
`baseTieBreakProb μ (Y 0) B`, every stage $i$ accepts with exact probability $B^{-1}$ for any
nonnegative base distribution (continuous, atomic, or mixed). -/
theorem measureReal_tieBreakAcceptEvent_baseQuantileThreshold {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y U : ℕ → Ω → ℝ}
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hU_meas : ∀ i, Measurable (U i))
    (hYU_indep : ∀ i, ProbabilityTheory.IndepFun (Y i) (U i) μ)
    (hU_unif : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1, μ.real {ω | U i ω ≤ θ} = θ)
    (hY0_nn : ∀ ω, 0 ≤ Y 0 ω) {B : ℝ} (hB : 1 ≤ B) (i : ℕ) :
    μ.real (tieBreakAcceptEvent Y U (fun _ ↦ baseQuantileThreshold μ (Y 0) B)
        (fun _ ↦ baseTieBreakProb μ (Y 0) B) i) = B⁻¹ := by
  set α₁ := baseQuantileThreshold μ (Y 0) B
  set θ := baseTieBreakProb μ (Y 0) B
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := baseTieBreakProb_mem_Icc μ (hY_meas 0) hY0_nn hB
  obtain ⟨_, _, _, hge_ge⟩ := baseQuantileThreshold_bracket μ (hY_meas 0) hY0_nn hB
  have hsplit := measureReal_ge_split μ (hY_meas 0) α₁
  have hdisj_i : Disjoint {ω | α₁ < Y i ω} ({ω | Y i ω = α₁} ∩ {ω | U i ω ≤ θ}) :=
    Set.disjoint_left.mpr fun _ (h1 : α₁ < _) htie ↦ by have h2 : _ = α₁ := htie.1; linarith
  have hmeas_tie : MeasurableSet ({ω | Y i ω = α₁} ∩ {ω | U i ω ≤ θ}) :=
    (measurableSet_eq_fun (hY_meas i) measurable_const).inter
      (measurableSet_le (hU_meas i) measurable_const)
  have hgt_ident : μ.real {ω | α₁ < Y i ω} = μ.real {ω | α₁ < Y 0 ω} := by
    change μ.real (Y i ⁻¹' Ioi α₁) = μ.real (Y 0 ⁻¹' Ioi α₁)
    simp only [measureReal_def, (hY_ident i).measure_mem_eq measurableSet_Ioi]
  have heq_ident : μ.real {ω | Y i ω = α₁} = μ.real {ω | Y 0 ω = α₁} := by
    change μ.real (Y i ⁻¹' {α₁}) = μ.real (Y 0 ⁻¹' {α₁})
    simp only [measureReal_def, (hY_ident i).measure_mem_eq (measurableSet_singleton α₁)]
  have hind_inter : μ.real ({ω | Y i ω = α₁} ∩ {ω | U i ω ≤ θ}) =
      μ.real {ω | Y i ω = α₁} * μ.real {ω | U i ω ≤ θ} := by
    change μ.real (Y i ⁻¹' {α₁} ∩ U i ⁻¹' Iic θ) =
      μ.real (Y i ⁻¹' {α₁}) * μ.real (U i ⁻¹' Iic θ)
    rw [measureReal_def, measureReal_def, measureReal_def,
      (hYU_indep i).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton α₁)
        measurableSet_Iic, ENNReal.toReal_mul]
  rw [tieBreakAcceptEvent_def, measureReal_union hdisj_i hmeas_tie, hind_inter, hgt_ident,
    heq_ident, hU_unif i θ hθ_mem]
  change μ.real {ω | α₁ < Y 0 ω} + μ.real {ω | Y 0 ω = α₁} * baseTieBreakProb μ (Y 0) B = B⁻¹
  rw [baseTieBreakProb_def]
  change μ.real {ω | α₁ < Y 0 ω} + μ.real {ω | Y 0 ω = α₁} * (if μ.real {ω | Y 0 ω = α₁} = 0 then 0
    else (B⁻¹ - μ.real {ω | α₁ < Y 0 ω}) / μ.real {ω | Y 0 ω = α₁}) = B⁻¹
  split_ifs with hp0
  · rw [hp0] at hsplit ⊢; linarith
  · rw [mul_div_cancel₀ _ hp0]; ring

/-! ### Phase geometric sums and finite-horizon competitive ratio lower bounds -/

/-- Closed-form geometric sum $\sum_{i \in \mathcal{T}_s} (1 - p)^i =
(1 - p)^{N_s} \frac{1 - (1 - p)^{n_s}}{p}$ across phase $s$ for $p \ne 0$. -/
theorem sum_phaseInterval_geom (n_s : ℕ → ℕ) (s : ℕ) {p : ℝ} (hp : p ≠ 0) :
    ∑ i ∈ phaseInterval n_s s, (1 - p) ^ i =
      (1 - p) ^ (cumPhaseLen n_s s) * ((1 - (1 - p) ^ (n_s s)) / p) := by
  rw [phaseInterval_def, cumPhaseLen_succ, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hpow : ∑ j ∈ Finset.range (n_s s), (1 - p) ^ (cumPhaseLen n_s s + j) =
      (1 - p) ^ (cumPhaseLen n_s s) * ∑ j ∈ Finset.range (n_s s), (1 - p) ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_add (1 - p) (cumPhaseLen n_s s) j
  have hne1 : 1 - p ≠ 1 := fun h ↦ hp (by linarith)
  rw [hpow, geom_sum_eq hne1, show (1 - p) - 1 = -p by ring]; ring

/-- Phase-weighted geometric sum identity across all $S$ phases for any per-stage acceptance
probability $p \ne 0$. -/
theorem sum_cumDecay_mul_sum_phaseInterval_geom (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) {p : ℝ}
    (hp : p ≠ 0) :
    ∑ s ∈ Finset.range S, cumDecay γ s * ∑ i ∈ phaseInterval n_s s, (1 - p) ^ i =
      ∑ s ∈ Finset.range S,
        cumDecay γ s * (1 - p) ^ (cumPhaseLen n_s s) * ((1 - (1 - p) ^ (n_s s)) / p) :=
  Finset.sum_congr rfl fun s _ ↦ by rw [sum_phaseInterval_geom n_s s hp, mul_assoc]

/-- Finite-horizon pre-limit competitive-ratio lower-bound multiplier
$\sum_{s=0}^{S-1} \Gamma_s (1 - 1 / B_G)^{N_s} \bigl(1 - (1 - 1 / B_G)^{n_s}\bigr)$ under the
effective-horizon quantile calibration $p = 1 / B_G$. -/
noncomputable def finiteHorizonThresholdFactor (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) : ℝ :=
  ∑ s ∈ Finset.range S,
    cumDecay γ s * (1 - (genEffectiveHorizon γ n_s S)⁻¹) ^ (cumPhaseLen n_s s) *
      (1 - (1 - (genEffectiveHorizon γ n_s S)⁻¹) ^ (n_s s))

/-- Unfolding lemma for `finiteHorizonThresholdFactor`. -/
theorem finiteHorizonThresholdFactor_def (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) :
    finiteHorizonThresholdFactor γ n_s S =
      ∑ s ∈ Finset.range S,
        cumDecay γ s * (1 - (genEffectiveHorizon γ n_s S)⁻¹) ^ (cumPhaseLen n_s s) *
          (1 - (1 - (genEffectiveHorizon γ n_s S)⁻¹) ^ (n_s s)) := by rfl

/-- Under the effective-horizon acceptance probability $p = 1 / B_G$ ($B_G \ne 0$), the
phase-weighted geometric sum equals `finiteHorizonThresholdFactor γ n_s S * B_G`. -/
theorem sum_cumDecay_mul_sum_phaseInterval_inv_genEffectiveHorizon (γ : ℕ → ℝ) (n_s : ℕ → ℕ)
    (S : ℕ) (hBG : genEffectiveHorizon γ n_s S ≠ 0) :
    ∑ s ∈ Finset.range S,
      cumDecay γ s * ∑ i ∈ phaseInterval n_s s, (1 - (genEffectiveHorizon γ n_s S)⁻¹) ^ i =
        finiteHorizonThresholdFactor γ n_s S * genEffectiveHorizon γ n_s S := by
  rw [sum_cumDecay_mul_sum_phaseInterval_geom γ n_s S (inv_ne_zero hBG),
    finiteHorizonThresholdFactor, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_inv_eq_mul]; ring

/-- Nonnegativity of `finiteHorizonThresholdFactor` whenever decay factors are nonnegative and
$B_G \ge 1$. -/
theorem finiteHorizonThresholdFactor_nonneg {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) {n_s : ℕ → ℕ}
    {S : ℕ} (hBG : 1 ≤ genEffectiveHorizon γ n_s S) :
    0 ≤ finiteHorizonThresholdFactor γ n_s S := by
  have hinv0 : 0 ≤ (genEffectiveHorizon γ n_s S)⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hBG)
  have hinv1 : (genEffectiveHorizon γ n_s S)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hBG
  refine Finset.sum_nonneg fun s _ ↦
    mul_nonneg (mul_nonneg (cumDecay_nonneg hγ0 s) (pow_nonneg (sub_nonneg.mpr hinv1) _)) ?_
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hinv1) (sub_le_self 1 hinv0))

private theorem expectedStoppedReward_eq_of_stage_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) (τ : Ω → ℕ)
    (p m_tail : ℝ)
    (hInt : ∀ i < cumPhaseLen n_s S, Integrable ({ω | τ ω = i}.indicator (X i)) μ)
    (hstage : ∀ s < S, ∀ i ∈ phaseInterval n_s s,
      (∫ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ∂μ) = cumDecay γ s * (1 - p) ^ i * m_tail) :
    expectedStoppedReward μ X (cumPhaseLen n_s S) τ =
      (∑ s ∈ Finset.range S, cumDecay γ s * ∑ i ∈ phaseInterval n_s s, (1 - p) ^ i) * m_tail := by
  rw [expectedStoppedReward_def,
    show stoppedRewardAt X (cumPhaseLen n_s S) τ =
      fun ω ↦ ∑ i ∈ Finset.range (cumPhaseLen n_s S), ({ω' : Ω | τ ω' = i}.indicator (X i)) ω
      from funext (stoppedRewardAt_eq_sum_indicator X (cumPhaseLen n_s S) τ),
    integral_finsetSum (Finset.range (cumPhaseLen n_s S))
      (fun i hi ↦ hInt i (Finset.mem_range.mp hi)),
    ← biUnion_phaseInterval n_s S,
    Finset.sum_biUnion (fun s _ t _ hst ↦ disjoint_phaseInterval n_s hst), Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hstage s (Finset.mem_range.mp hs) i hi, mul_assoc]

private theorem stageIntegral_firstAcceptTime_preimage
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → β} {π : β → ℝ} {S_acc : Set β} {p : ℝ}
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hπ_meas : Measurable π) (hS_acc : MeasurableSet S_acc)
    (hprob : ∀ j, μ.real (Z j ⁻¹' S_acc) = p) {n i : ℕ} (hi : i < n) :
    (∫ ω, ({ω' | firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) n ω' = i}.indicator
        (fun ω' ↦ π (Z i ω'))) ω ∂μ) =
      (1 - p) ^ i * ∫ ω in Z i ⁻¹' S_acc, π (Z i ω) ∂μ := by
  have hA_meas : ∀ k, MeasurableSet (Z k ⁻¹' S_acc) := fun k ↦ hS_acc.preimage (hZ_meas k)
  let f_i : Ω → ℝ := (Z i ⁻¹' S_acc).indicator (fun ω ↦ π (Z i ω))
  let g_i : Ω → ℝ := (⋂ j ∈ Finset.range i, (Z j ⁻¹' S_acc)ᶜ).indicator (fun _ ↦ (1 : ℝ))
  have hpt : ({ω' | firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) n ω' = i}.indicator
      (fun ω' ↦ π (Z i ω'))) = fun ω ↦ f_i ω * g_i ω := by
    ext ω
    by_cases hacc : firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) n ω = i
    · obtain ⟨hAi, hall⟩ := (firstAcceptTime_eq_iff (fun k ↦ Z k ⁻¹' S_acc) hi ω).mp hacc
      have hgi : ω ∈ ⋂ j ∈ Finset.range i, (Z j ⁻¹' S_acc)ᶜ := by
        simp only [mem_iInter, Finset.mem_range]; exact hall
      dsimp only [f_i, g_i]
      rw [Set.indicator_of_mem hacc, Set.indicator_of_mem hAi, Set.indicator_of_mem hgi, mul_one]
    · rw [Set.indicator_of_notMem hacc]
      by_cases hAi : ω ∈ Z i ⁻¹' S_acc
      · have hngi : ω ∉ ⋂ j ∈ Finset.range i, (Z j ⁻¹' S_acc)ᶜ := fun hgi ↦ by
          simp only [mem_iInter, Finset.mem_range] at hgi
          exact hacc ((firstAcceptTime_eq_iff (fun k ↦ Z k ⁻¹' S_acc) hi ω).mpr ⟨hAi, hgi⟩)
        rw [show g_i ω = 0 from Set.indicator_of_notMem hngi _, mul_zero]
      · rw [show f_i ω = 0 from Set.indicator_of_notMem hAi _, zero_mul]
  have hind_fg : ProbabilityTheory.IndepFun f_i g_i μ := by
    have hfin := hZ_indep.indepFun_finset ({i} : Finset ℕ) (Finset.range i) (by simp) hZ_meas
    have hφ_meas :
        Measurable (fun v : ({i} : Finset ℕ) → β ↦
          (S_acc.indicator π) (v ⟨i, Finset.mem_singleton_self i⟩)) :=
      (hπ_meas.indicator hS_acc).comp (measurable_pi_apply _)
    have hψ_meas :
        Measurable (fun w : Finset.range i → β ↦
          ∏ j : Finset.range i, (S_accᶜ.indicator (fun _ ↦ (1 : ℝ))) (w j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_const.indicator hS_acc.compl).comp (measurable_pi_apply j)
    have hcomp := hfin.comp hφ_meas hψ_meas
    have hφ_eq :
        ((fun v : ({i} : Finset ℕ) → β ↦
            (S_acc.indicator π) (v ⟨i, Finset.mem_singleton_self i⟩)) ∘
          fun ω (k : ({i} : Finset ℕ)) ↦ Z k ω) = f_i := by
      ext ω
      by_cases hmem : Z i ω ∈ S_acc
      · simp [f_i, Set.indicator_of_mem, hmem]
      · simp [f_i, Set.indicator_of_notMem, hmem]
    have hψ_eq :
        ((fun w : Finset.range i → β ↦
            ∏ j : Finset.range i, (S_accᶜ.indicator (fun _ ↦ (1 : ℝ))) (w j)) ∘
          fun ω (j : Finset.range i) ↦ Z j ω) = g_i := by
      ext ω; simp only [Function.comp_apply, g_i]
      by_cases hall : ω ∈ ⋂ j ∈ Finset.range i, (Z j ⁻¹' S_acc)ᶜ
      · rw [Set.indicator_of_mem hall]; simp only [mem_iInter] at hall
        refine Finset.prod_eq_one fun j _ ↦ ?_
        have hjc : Z j.1 ω ∈ S_accᶜ := hall j.1 j.2
        exact Set.indicator_of_mem hjc _
      · rw [Set.indicator_of_notMem hall]; simp only [mem_iInter] at hall; push Not at hall
        rcases hall with ⟨j, hj, hnotc⟩
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) ?_
        have hjnc : Z j ω ∉ S_accᶜ := hnotc
        exact Set.indicator_of_notMem hjnc _
    rwa [hφ_eq, hψ_eq] at hcomp
  have hmeas_inter : MeasurableSet (⋂ j ∈ Finset.range i, (Z j ⁻¹' S_acc)ᶜ) :=
    Finset.measurableSet_biInter (Finset.range i) fun j _ ↦ (hA_meas j).compl
  have hf_aesm : AEStronglyMeasurable f_i μ :=
    ((hπ_meas.comp (hZ_meas i)).indicator (hA_meas i)).aestronglyMeasurable
  have hg_aesm : AEStronglyMeasurable g_i μ :=
    (measurable_const.indicator hmeas_inter).aestronglyMeasurable
  have hg_val : (∫ ω, g_i ω ∂μ) = (1 - p) ^ i := by
    rw [integral_indicator hmeas_inter, setIntegral_const, smul_eq_mul, mul_one]
    have hind_inter :=
      hZ_indep.measure_inter_preimage_eq_mul (Finset.range i) (sets := fun _ ↦ S_accᶜ)
        (fun _ _ ↦ hS_acc.compl)
    change (μ (⋂ j ∈ Finset.range i, Z j ⁻¹' S_accᶜ)).toReal = (1 - p) ^ i
    rw [hind_inter, ENNReal.toReal_prod]
    have hprod_eq :
        ∏ j ∈ Finset.range i, (μ (Z j ⁻¹' S_accᶜ)).toReal = ∏ _j ∈ Finset.range i, (1 - p) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change μ.real (Z j ⁻¹' S_acc)ᶜ = 1 - p
      rw [probReal_compl_eq_one_sub (hA_meas j), hprob j]
    rw [hprod_eq, Finset.prod_const, Finset.card_range]
  rw [hpt, hind_fg.integral_fun_mul_eq_mul_integral hf_aesm hg_aesm,
    show (∫ ω, f_i ω ∂μ) = ∫ ω in Z i ⁻¹' S_acc, π (Z i ω) ∂μ from integral_indicator (hA_meas i),
    hg_val, mul_comm]

private theorem finiteHorizonThresholdFactor_le_competitiveRatio_of_baseAccept
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S : ℕ} {Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → β} {π : β → ℝ}
    {S_acc : Set β} {α₁ : ℝ} {τ : Ω → ℕ} (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω) (hY0_int : Integrable (Y 0) μ)
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hπ_meas : Measurable π) (hπZ : ∀ i ω, π (Z i ω) = Y i ω)
    (hS_acc : MeasurableSet S_acc) (hα₁ : 0 ≤ α₁)
    (hsub1 : ∀ i, {ω | α₁ < Y i ω} ⊆ Z i ⁻¹' S_acc)
    (hsub2 : ∀ i, Z i ⁻¹' S_acc ⊆ {ω | α₁ ≤ Y i ω})
    (hprob : ∀ i, μ.real (Z i ⁻¹' S_acc) = (genEffectiveHorizon γ n_s S)⁻¹)
    (hτ_eq : ∀ ω, stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S) τ ω =
      stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (firstAcceptTime (fun i ↦ Z i ⁻¹' S_acc) (cumPhaseLen n_s S)) ω)
    (hprophet_pos : 0 < expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S))
    (hBG : 1 ≤ genEffectiveHorizon γ n_s S) :
    finiteHorizonThresholdFactor γ n_s S ≤
      competitiveRatio μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S) τ := by
  have hB_ne : genEffectiveHorizon γ n_s S ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hBG)
  have hS_pos : 0 < S := by
    by_contra hnot
    have hB0 : genEffectiveHorizon γ n_s S = 0 := by
      simp [Nat.eq_zero_of_not_pos hnot, genEffectiveHorizon_def]
    linarith
  have hYi_int : ∀ i, Integrable (Y i) μ := fun i ↦ (hY_ident i).symm.integrable_snd hY0_int
  have hmax_int : ∀ i, Integrable (fun ω ↦ max (Y i ω - α₁) 0) μ := fun i ↦
    integrable_max_sub_of_nonneg (hY_meas i) (hY_nn i) (hYi_int i) hα₁
  have hA_meas : ∀ i, MeasurableSet (Z i ⁻¹' S_acc) := fun i ↦ hS_acc.preimage (hZ_meas i)
  have htail_eq :
      ∀ i, (∫ ω in Z i ⁻¹' S_acc, Y i ω ∂μ) = ∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ := by
    intro i
    have hi_eq := mul_setIntegral_eq_add_of_subset μ (hA_meas i) (hsub1 i) (hsub2 i)
      (hmax_int i) hB_ne (hprob i)
    have h0_eq := mul_setIntegral_eq_add_of_subset μ (hA_meas 0) (hsub1 0) (hsub2 0)
      (hmax_int 0) hB_ne (hprob 0)
    have hmax_ident : (∫ ω, max (Y i ω - α₁) 0 ∂μ) = ∫ ω, max (Y 0 ω - α₁) 0 ∂μ :=
      ((hY_ident i).comp ((measurable_id.sub measurable_const).max measurable_const)).integral_eq
    exact mul_left_cancel₀ hB_ne (by rw [hi_eq, hmax_ident, ← h0_eq])
  have hInt_stage :
      ∀ i < cumPhaseLen n_s S,
        Integrable ({ω | firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) (cumPhaseLen n_s S) ω =
          i}.indicator (decayedReward γ n_s S Y i)) μ := by
    intro i hi
    have hset :
        {ω | firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) (cumPhaseLen n_s S) ω = i} =
          Z i ⁻¹' S_acc ∩ ⋂ j ∈ Finset.range i, (Z j ⁻¹' S_acc)ᶜ := by
      ext ω; simp [firstAcceptTime_eq_iff (fun k ↦ Z k ⁻¹' S_acc) hi ω]
    refine ((hYi_int i).const_mul _).indicator ?_
    rw [hset]
    exact (hA_meas i).inter
      (Finset.measurableSet_biInter (Finset.range i) fun j _ ↦ (hA_meas j).compl)
  have hstage :
      ∀ s < S, ∀ i ∈ phaseInterval n_s s,
        (∫ ω, ({ω' | firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) (cumPhaseLen n_s S) ω' =
          i}.indicator (decayedReward γ n_s S Y i)) ω ∂μ) =
          cumDecay γ s * (1 - (genEffectiveHorizon γ n_s S)⁻¹) ^ i *
            ∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ := by
    intro s hs i hi_mem
    have hi_lt : i < cumPhaseLen n_s S :=
      lt_of_lt_of_le (mem_phaseInterval.mp hi_mem).2
        (cumPhaseLen_mono n_s (Nat.succ_le_of_lt hs))
    have hcongr :
        ({ω' | firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) (cumPhaseLen n_s S) ω' = i}.indicator
          (decayedReward γ n_s S Y i)) =
        fun ω ↦ cumDecay γ s *
          ({ω' | firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) (cumPhaseLen n_s S) ω' = i}.indicator
            (fun ω' ↦ π (Z i ω'))) ω := by
      ext ω
      have hX_eq : decayedReward γ n_s S Y i ω = cumDecay γ s * π (Z i ω) := by
        rw [decayedReward_of_mem_phaseInterval γ Y ω hi_mem hs, hπZ i ω]
      by_cases h : firstAcceptTime (fun k ↦ Z k ⁻¹' S_acc) (cumPhaseLen n_s S) ω = i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hX_eq]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    have hπ_set : (∫ ω in Z i ⁻¹' S_acc, π (Z i ω) ∂μ) = ∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ := by
      rw [show (fun ω ↦ π (Z i ω)) = Y i from funext (hπZ i), htail_eq i]
    rw [hcongr, integral_const_mul,
      stageIntegral_firstAcceptTime_preimage μ hZ_indep hZ_meas hπ_meas hS_acc hprob hi_lt,
      hπ_set, mul_assoc]
  have hrew :
      expectedStoppedReward μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S) τ =
        (∑ s ∈ Finset.range S,
          cumDecay γ s * ∑ i ∈ phaseInterval n_s s, (1 - (genEffectiveHorizon γ n_s S)⁻¹) ^ i) *
          ∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ := by
    rw [expectedStoppedReward_def,
      show stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S) τ =
        stoppedRewardAt (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
          (firstAcceptTime (fun i ↦ Z i ⁻¹' S_acc) (cumPhaseLen n_s S)) from funext hτ_eq,
      ← expectedStoppedReward_def]
    exact expectedStoppedReward_eq_of_stage_integral μ (decayedReward γ n_s S Y) γ n_s S
      (firstAcceptTime (fun i ↦ Z i ⁻¹' S_acc) (cumPhaseLen n_s S))
      (genEffectiveHorizon γ n_s S)⁻¹ (∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ) hInt_stage hstage
  have hprophet_le :
      expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S) ≤
        genEffectiveHorizon γ n_s S * ∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ := by
    calc
      expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        = decayedMaxIntegral (ProbabilityTheory.cdf (μ.map (Y 0))) γ n_s S :=
          expectedProphetMax_decayedReward_eq_decayedMaxIntegral_cdf μ hY_indep hY_ident hY_meas
            hY0_int hγ0 n_s S
      _ ≤ effectiveHorizonMaxIntegral (ProbabilityTheory.cdf (μ.map (Y 0)))
            (genEffectiveHorizon γ n_s S) :=
          decayedMaxIntegral_cdf_le_effectiveHorizonMaxIntegral (μ.map (Y 0)) hS_pos hγ0 hγ1
            (integrableOn_one_sub_cdf_rpow_of_iid μ hY_indep hY_ident hY_meas hY0_int n_s S)
      _ ≤ α₁ + genEffectiveHorizon γ n_s S *
            ∫ z in Ioi α₁, (1 - ProbabilityTheory.cdf (μ.map (Y 0)) z) :=
          effectiveHorizonMaxIntegral_le_add_mul_tail hBG hα₁
            (fun z _ ↦ ProbabilityTheory.cdf_nonneg _ z)
            (fun z _ ↦ ProbabilityTheory.cdf_le_one _ z)
            (integrableOn_one_sub_cdf_Ioi μ (hY_meas 0) (hY_nn 0) hY0_int hα₁)
      _ = genEffectiveHorizon γ n_s S * (∫ ω, max (Y 0 ω - α₁) 0 ∂μ) + α₁ := by
          rw [← integral_max_sub_eq_setIntegral_one_sub_cdf μ (hY_meas 0) (hY_nn 0) hY0_int hα₁,
            add_comm]
      _ = genEffectiveHorizon γ n_s S * ∫ ω in Z 0 ⁻¹' S_acc, Y 0 ω ∂μ :=
          (mul_setIntegral_eq_add_of_subset μ (hA_meas 0) (hsub1 0) (hsub2 0)
            (hmax_int 0) hB_ne (hprob 0)).symm
  rw [competitiveRatio_def, le_div_iff₀ hprophet_pos, hrew,
    sum_cumDecay_mul_sum_phaseInterval_inv_genEffectiveHorizon γ n_s S hB_ne, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprophet_le (finiteHorizonThresholdFactor_nonneg hγ0 hBG)

/-- Finite-horizon competitive-ratio lower bound on a probability space for nonnegative integrable
i.i.d. base rewards $Y_i$ with continuous cumulative distribution function: calibrating the base
threshold $\alpha_1$ via `baseQuantileThreshold μ (Y 0) B_G` achieves competitive ratio at least
`finiteHorizonThresholdFactor γ n_s S`. -/
theorem finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_continuous
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S : ℕ} {Y : ℕ → Ω → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω) (hY0_int : Integrable (Y 0) μ)
    (hcont : Continuous (ProbabilityTheory.cdf (μ.map (Y 0))))
    (hprophet_pos : 0 < expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S))
    (hBG : 1 ≤ genEffectiveHorizon γ n_s S) :
    let α₁ := baseQuantileThreshold μ (Y 0) (genEffectiveHorizon γ n_s S)
    finiteHorizonThresholdFactor γ n_s S ≤
      competitiveRatio μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (thresholdStoppingTime (decayedReward γ n_s S Y)
          (fun i ↦ stageDecay γ n_s S i * α₁) (cumPhaseLen n_s S)) := by
  dsimp only
  refine finiteHorizonThresholdFactor_le_competitiveRatio_of_baseAccept μ hγ0 hγ1 hY_indep
    hY_ident hY_meas hY_nn hY0_int hY_indep hY_meas measurable_id (fun _ _ ↦ rfl)
    (S_acc := Ioi (baseQuantileThreshold μ (Y 0) (genEffectiveHorizon γ n_s S))) measurableSet_Ioi
    (baseQuantileThreshold_nonneg μ (hY_meas 0) (hY_nn 0) hBG) (fun _ ↦ Subset.rfl)
    (fun _ _ h ↦ mem_ofPred.mpr (le_of_lt h)) (fun i ↦ ?_)
    (stoppedRewardAt_thresholdStoppingTime_decayedReward_eq hγ0 n_s S Y _) hprophet_pos hBG
  rw [show μ.real (Y i ⁻¹' Ioi (baseQuantileThreshold μ (Y 0) (genEffectiveHorizon γ n_s S))) =
      μ.real {ω | baseQuantileThreshold μ (Y 0) (genEffectiveHorizon γ n_s S) < Y 0 ω} by
    change μ.real (Y i ⁻¹' Ioi _) = μ.real (Y 0 ⁻¹' Ioi _)
    simp only [measureReal_def, (hY_ident i).measure_mem_eq measurableSet_Ioi]]
  exact measureReal_gt_baseQuantileThreshold_of_continuous μ (hY_meas 0) (hY_nn 0) hcont hBG

/-- Existential quantile formulation of the continuous-CDF finite-horizon competitive-ratio lower
bound: there exists $\alpha_1 \ge 0$ with $F_{Y_0}(\alpha_1) = 1 - B_G^{-1}$ whose phase-scaled
threshold rule achieves competitive ratio at least `finiteHorizonThresholdFactor γ n_s S`. -/
theorem exists_quantile_thresholdStoppingTime_competitiveRatio_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S : ℕ} {Y : ℕ → Ω → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω) (hY0_int : Integrable (Y 0) μ)
    (hcont : Continuous (ProbabilityTheory.cdf (μ.map (Y 0))))
    (hprophet_pos : 0 < expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S))
    (hBG : 1 ≤ genEffectiveHorizon γ n_s S) :
    ∃ α₁ ≥ 0, ProbabilityTheory.cdf (μ.map (Y 0)) α₁ = 1 - (genEffectiveHorizon γ n_s S)⁻¹ ∧
      finiteHorizonThresholdFactor γ n_s S ≤
        competitiveRatio μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
          (thresholdStoppingTime (decayedReward γ n_s S Y)
            (fun i ↦ stageDecay γ n_s S i * α₁) (cumPhaseLen n_s S)) :=
  ⟨baseQuantileThreshold μ (Y 0) (genEffectiveHorizon γ n_s S),
    baseQuantileThreshold_nonneg μ (hY_meas 0) (hY_nn 0) hBG,
    cdf_baseQuantileThreshold_of_continuous μ (hY_meas 0) (hY_nn 0) hcont hBG,
    finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_continuous μ hγ0 hγ1 hY_indep
      hY_ident hY_meas hY_nn hY0_int hcont hprophet_pos hBG⟩

/-- Finite-horizon competitive-ratio lower bound on a probability space for arbitrary (possibly
atomic) nonnegative integrable i.i.d. base rewards $Y_i$ with independent tie-breaking variables
$U_i$: calibrating $\alpha_1$ via `baseQuantileThreshold` and $\theta$ via `baseTieBreakProb`
achieves competitive ratio at least `finiteHorizonThresholdFactor γ n_s S` with zero continuity
assumptions on $F_{Y_0}$. -/
theorem finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_tieBreak
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S : ℕ} {Y U : ℕ → Ω → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hYU_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ (Y i ω, U i ω)) μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hU_meas : ∀ i, Measurable (U i))
    (hYU_stage_indep : ∀ i, ProbabilityTheory.IndepFun (Y i) (U i) μ)
    (hU_unif : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1, μ.real {ω | U i ω ≤ θ} = θ)
    (hY_nn : ∀ i ω, 0 ≤ Y i ω) (hY0_int : Integrable (Y 0) μ)
    (hprophet_pos : 0 < expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S))
    (hBG : 1 ≤ genEffectiveHorizon γ n_s S) :
    let B := genEffectiveHorizon γ n_s S
    let α₁ := baseQuantileThreshold μ (Y 0) B
    let θ := baseTieBreakProb μ (Y 0) B
    finiteHorizonThresholdFactor γ n_s S ≤
      competitiveRatio μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
        (firstAcceptTime (tieBreakAcceptEvent (decayedReward γ n_s S Y) U
            (fun i ↦ stageDecay γ n_s S i * α₁) (fun _ ↦ θ)) (cumPhaseLen n_s S)) := by
  dsimp only
  set B := genEffectiveHorizon γ n_s S
  set α₁ := baseQuantileThreshold μ (Y 0) B
  set θ := baseTieBreakProb μ (Y 0) B
  have hY_indep : ProbabilityTheory.iIndepFun Y μ :=
    hYU_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hS_acc : MeasurableSet ((Ioi α₁ ×ˢ (univ : Set ℝ)) ∪ ({α₁} ×ˢ Iic θ)) :=
    (measurableSet_Ioi.prod MeasurableSet.univ).union
      ((measurableSet_singleton α₁).prod measurableSet_Iic)
  have hpre_eq :
      (fun i ↦ (fun ω ↦ (Y i ω, U i ω)) ⁻¹' ((Ioi α₁ ×ˢ (univ : Set ℝ)) ∪ ({α₁} ×ˢ Iic θ))) =
        tieBreakAcceptEvent Y U (fun _ ↦ α₁) (fun _ ↦ θ) := by
    ext i ω; simp [tieBreakAcceptEvent_def]
  refine finiteHorizonThresholdFactor_le_competitiveRatio_of_baseAccept μ hγ0 hγ1 hY_indep
    hY_ident hY_meas hY_nn hY0_int hYU_indep (fun i ↦ (hY_meas i).prodMk (hU_meas i))
    measurable_fst (fun _ _ ↦ rfl) hS_acc
    (baseQuantileThreshold_nonneg μ (hY_meas 0) (hY_nn 0) hBG)
    (fun _ _ hlt ↦ Or.inl ⟨hlt, trivial⟩) (fun _ _ hmem ↦ ?_) (fun i ↦ ?_) (fun ω ↦ ?_)
    hprophet_pos hBG
  · rcases hmem with ⟨hlt, _⟩ | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq.symm
  · rw [congr_fun hpre_eq i]
    exact measureReal_tieBreakAcceptEvent_baseQuantileThreshold μ hY_ident hY_meas hU_meas
      hYU_stage_indep hU_unif (hY_nn 0) hBG i
  · rw [hpre_eq]
    exact stoppedRewardAt_tieBreak_decayedReward_eq hγ0 n_s S Y U α₁ θ ω

/-- Existential generalized-quantile formulation of the atomic tie-breaking finite-horizon
competitive-ratio lower bound: there exist $\alpha_1 \ge 0$ and $\theta \in [0, 1]$ satisfying the
quantile bracket and exact $B_G^{-1}$ stage acceptance probability whose phase-scaled tie-breaking
policy achieves competitive ratio at least `finiteHorizonThresholdFactor γ n_s S`. -/
theorem exists_tieBreak_quantile_competitiveRatio_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S : ℕ} {Y U : ℕ → Ω → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hYU_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ (Y i ω, U i ω)) μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hU_meas : ∀ i, Measurable (U i))
    (hYU_stage_indep : ∀ i, ProbabilityTheory.IndepFun (Y i) (U i) μ)
    (hU_unif : ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1, μ.real {ω | U i ω ≤ θ} = θ)
    (hY_nn : ∀ i ω, 0 ≤ Y i ω) (hY0_int : Integrable (Y 0) μ)
    (hprophet_pos : 0 < expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S))
    (hBG : 1 ≤ genEffectiveHorizon γ n_s S) :
    let B := genEffectiveHorizon γ n_s S
    ∃ α₁ ≥ 0, ∃ θ ∈ Icc (0 : ℝ) 1,
      (μ.real {ω | Y 0 ω < α₁} ≤ 1 - B⁻¹ ∧ 1 - B⁻¹ ≤ ProbabilityTheory.cdf (μ.map (Y 0)) α₁) ∧
      (∀ i, μ.real (tieBreakAcceptEvent Y U (fun _ ↦ α₁) (fun _ ↦ θ) i) = B⁻¹) ∧
      finiteHorizonThresholdFactor γ n_s S ≤
        competitiveRatio μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S)
          (firstAcceptTime (tieBreakAcceptEvent (decayedReward γ n_s S Y) U
              (fun i ↦ stageDecay γ n_s S i * α₁) (fun _ ↦ θ)) (cumPhaseLen n_s S)) := by
  obtain ⟨hlt, hle, _, _⟩ := baseQuantileThreshold_bracket μ (hY_meas 0) (hY_nn 0) hBG
  exact ⟨baseQuantileThreshold μ (Y 0) (genEffectiveHorizon γ n_s S),
    baseQuantileThreshold_nonneg μ (hY_meas 0) (hY_nn 0) hBG,
    baseTieBreakProb μ (Y 0) (genEffectiveHorizon γ n_s S),
    baseTieBreakProb_mem_Icc μ (hY_meas 0) (hY_nn 0) hBG, ⟨hlt, hle⟩,
    measureReal_tieBreakAcceptEvent_baseQuantileThreshold μ hY_ident hY_meas hU_meas
      hYU_stage_indep hU_unif (hY_nn 0) hBG,
    finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_tieBreak μ hγ0 hγ1 hYU_indep
      hY_ident hY_meas hU_meas hYU_stage_indep hU_unif hY_nn hY0_int hprophet_pos hBG⟩

/-- For nonnegative reward observations, the competitive ratio of any stopping rule is at most
$1$. -/
theorem competitiveRatio_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX : ∀ i < n, ∀ ω, 0 ≤ X i ω) (τ : Ω → ℕ) :
    competitiveRatio μ X n τ ≤ 1 := by
  rw [competitiveRatio_def]
  by_cases hInt : Integrable (prophetMax X n) μ
  · have hstopped_nn : ∀ ω, 0 ≤ stoppedRewardAt X n τ ω := fun ω ↦ by
      rw [stoppedRewardAt_def]; split_ifs with hlt
      · exact hX (τ ω) hlt ω
      · exact le_rfl
    have hle : expectedStoppedReward μ X n τ ≤ expectedProphetMax μ X n :=
      integral_mono_of_nonneg (Eventually.of_forall hstopped_nn) hInt
        (Eventually.of_forall (stoppedRewardAt_le_prophetMax X n τ))
    have hnn : 0 ≤ expectedProphetMax μ X n :=
      integral_nonneg (show 0 ≤ prophetMax X n from prophetMax_nonneg X n)
    rcases eq_or_lt_of_le hnn with heq | hpos
    · rw [← heq, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr hle
  · rw [expectedProphetMax_def, integral_undef hInt, div_zero]; exact zero_le_one

private theorem expectedProphetMax_decayedReward_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S : ℕ} {Y : ℕ → Ω → ℝ} (hγ0 : ∀ t, 0 ≤ γ t)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY0_int : Integrable (Y 0) μ) (hY0_pos : 0 < ∫ ω, Y 0 ω ∂μ)
    (hBG_pos : 0 < genEffectiveHorizon γ n_s S) :
    0 < expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S) := by
  have hex : ∃ s ∈ Finset.range S, 0 < cumDecay γ s * (n_s s : ℝ) := by
    by_contra hnot; push Not at hnot
    linarith [show genEffectiveHorizon γ n_s S ≤ 0 from Finset.sum_nonpos hnot]
  rcases hex with ⟨s, hs_mem, hprod_pos⟩
  have hs : s < S := Finset.mem_range.mp hs_mem
  have hΓ_pos : 0 < cumDecay γ s :=
    lt_of_le_of_ne (cumDecay_nonneg hγ0 s) (Ne.symm fun h0 ↦ by simp [h0] at hprod_pos)
  have hns_pos : 0 < n_s s := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hprod_pos
  have hi_mem : cumPhaseLen n_s s ∈ phaseInterval n_s s := by
    rw [mem_phaseInterval, cumPhaseLen_succ]; exact ⟨le_rfl, Nat.lt_add_of_pos_right hns_pos⟩
  have hi_lt : cumPhaseLen n_s s < cumPhaseLen n_s S :=
    lt_of_lt_of_le (mem_phaseInterval.mp hi_mem).2 (cumPhaseLen_mono n_s (Nat.succ_le_of_lt hs))
  have hX_int : ∀ j < cumPhaseLen n_s S, Integrable (decayedReward γ n_s S Y j) μ := fun j _ ↦
    ((hY_ident j).symm.integrable_snd hY0_int).const_mul _
  have hXi_le :
      (∫ ω, decayedReward γ n_s S Y (cumPhaseLen n_s s) ω ∂μ) ≤
        expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S) :=
    integral_mono (hX_int _ hi_lt) (integrable_prophetMax hX_int)
      (le_prophetMax (decayedReward γ n_s S Y) hi_lt)
  have hXi_eq :
      (∫ ω, decayedReward γ n_s S Y (cumPhaseLen n_s s) ω ∂μ) =
        cumDecay γ s * ∫ ω, Y 0 ω ∂μ := by
    rw [show (fun ω ↦ decayedReward γ n_s S Y (cumPhaseLen n_s s) ω) =
        fun ω ↦ cumDecay γ s * Y (cumPhaseLen n_s s) ω from
          funext fun ω ↦ decayedReward_of_mem_phaseInterval γ Y ω hi_mem hs,
      integral_const_mul, (hY_ident _).integral_eq]
  exact lt_of_lt_of_le (hXi_eq ▸ mul_pos hΓ_pos hY0_pos) hXi_le

/-! ### Asymptotic convergence and end-to-end competitive-ratio lower bounds -/

/-- If $n_s(k) / N(k) \to \lambda_s$ for each $s < S$, then the normalized cumulative phase length
$N_s(k) / N(k)$ converges to $\Lambda_s = \sum_{t < s} \lambda_t$ for every $s \le S$. -/
theorem tendsto_cumPhaseLen_div {n_s : ℕ → ℕ → ℕ} {lam : ℕ → ℝ} {S : ℕ}
    (hlam_lim :
      ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) atTop (𝓝 (lam s)))
    {s : ℕ} (hs : s ≤ S) :
    Tendsto (fun k ↦ (cumPhaseLen (n_s k) s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) atTop
      (𝓝 (cumPhaseProp lam s)) := by
  have hrew :
      (fun k ↦ (cumPhaseLen (n_s k) s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) =
        fun k ↦ ∑ t ∈ Finset.range s, (n_s k t : ℝ) / (cumPhaseLen (n_s k) S : ℝ) := by
    ext k; simp [cumPhaseLen_def, Nat.cast_sum, Finset.sum_div]
  rw [hrew, cumPhaseProp_def]
  exact tendsto_finsetSum (Finset.range s) fun t ht ↦
    hlam_lim t (lt_of_lt_of_le (Finset.mem_range.mp ht) hs)

/-- If $n_s(k) / N(k) \to \lambda_s$ for each $s < S$, then the normalized effective horizon
$B_G(k) / N(k)$ converges to $C_S = \sum_{s < S} \Gamma_s \lambda_s$. -/
theorem tendsto_genEffectiveHorizon_div (γ : ℕ → ℝ) {n_s : ℕ → ℕ → ℕ} {lam : ℕ → ℝ} {S : ℕ}
    (hlam_lim :
      ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) atTop (𝓝 (lam s))) :
    Tendsto (fun k ↦ genEffectiveHorizon γ (n_s k) S / (cumPhaseLen (n_s k) S : ℝ)) atTop
      (𝓝 (normEffectiveHorizon γ lam S)) := by
  have hrew :
      (fun k ↦ genEffectiveHorizon γ (n_s k) S / (cumPhaseLen (n_s k) S : ℝ)) =
        fun k ↦ ∑ s ∈ Finset.range S,
          cumDecay γ s * ((n_s k s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) := by
    ext k; rw [genEffectiveHorizon_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ ↦ mul_div_assoc _ _ _
  rw [hrew, normEffectiveHorizon_def]
  exact tendsto_finsetSum (Finset.range S) fun s hs ↦
    (hlam_lim s (Finset.mem_range.mp hs)).const_mul (cumDecay γ s)

private theorem tendsto_mul_log_one_sub_inv :
    Tendsto (fun B : ℝ ↦ B * Real.log (1 - B⁻¹)) atTop (𝓝 (-1)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * Real.log (1 + x)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.log_one] using hderiv.tendsto_slope_zero
  have hneg_inv : Tendsto (fun B : ℝ ↦ -B⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    exact Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (inv_ne_zero (ne_of_gt hB)))
  refine ((hslope.comp hneg_inv).neg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B _
  simp only [Function.comp_apply, neg_inv, inv_inv, sub_eq_add_neg]; ring

/-- Exponential limit lemma: if $B_k \to \infty$ and $m_k / B_k \to c$, then
$(1 - 1 / B_k)^{m_k} \to \exp(-c)$. -/
theorem tendsto_one_sub_inv_pow_of_tendsto_div {B : ℕ → ℝ} {m : ℕ → ℕ} {c : ℝ}
    (hB : Tendsto B atTop atTop) (hm : Tendsto (fun k ↦ (m k : ℝ) / B k) atTop (𝓝 c)) :
    Tendsto (fun k ↦ (1 - (B k)⁻¹) ^ (m k)) atTop (𝓝 (Real.exp (-c))) := by
  have hprod :
      Tendsto (fun k ↦ ((m k : ℝ) / B k) * (B k * Real.log (1 - (B k)⁻¹))) atTop (𝓝 (-c)) := by
    simpa using hm.mul (tendsto_mul_log_one_sub_inv.comp hB)
  refine ((Real.continuous_exp.tendsto (-c)).comp hprod).congr' ?_
  filter_upwards [hB.eventually (eventually_gt_atTop (1 : ℝ))] with k hk
  have hBne : B k ≠ 0 := ne_of_gt (lt_trans zero_lt_one hk)
  have hbase_pos : 0 < 1 - (B k)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk)
  simp only [Function.comp_apply]
  have hcancel : ((m k : ℝ) / B k) * (B k * Real.log (1 - (B k)⁻¹)) =
      Real.log (1 - (B k)⁻¹) * (m k : ℝ) := by field_simp
  rw [hcancel, ← Real.rpow_def_of_pos hbase_pos, Real.rpow_natCast]

private theorem tendsto_genEffectiveHorizon_atTop {γ lam : ℕ → ℝ} {n_s : ℕ → ℕ → ℕ} {S : ℕ}
    (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hlam : ∀ s < S, 0 < lam s)
    (hN : Tendsto (fun k ↦ (cumPhaseLen (n_s k) S : ℝ)) atTop atTop)
    (hlam_lim :
      ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) atTop (𝓝 (lam s))) :
    Tendsto (fun k ↦ genEffectiveHorizon γ (n_s k) S) atTop atTop := by
  refine (Filter.Tendsto.pos_mul_atTop (normEffectiveHorizon_pos hS hγ0 hlam)
    (tendsto_genEffectiveHorizon_div γ hlam_lim) hN).congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  exact div_mul_cancel₀ _ (ne_of_gt hk)

/-- General asymptotic convergence of `finiteHorizonThresholdFactor`: when $S \ge 1$,
$\gamma_t \ge 0$, $\lambda_s > 0$, $N(k) \to \infty$, and $n_s(k) / N(k) \to \lambda_s$, the
finite-horizon threshold multiplier converges to `genThresholdBound γ lam S`. -/
theorem tendsto_finiteHorizonThresholdFactor {γ lam : ℕ → ℝ} {n_s : ℕ → ℕ → ℕ} {S : ℕ}
    (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hlam : ∀ s < S, 0 < lam s)
    (hN : Tendsto (fun k ↦ (cumPhaseLen (n_s k) S : ℝ)) atTop atTop)
    (hlam_lim :
      ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) atTop (𝓝 (lam s))) :
    Tendsto (fun k ↦ finiteHorizonThresholdFactor γ (n_s k) S) atTop
      (𝓝 (genThresholdBound γ lam S)) := by
  have hCS_ne : normEffectiveHorizon γ lam S ≠ 0 := ne_of_gt (normEffectiveHorizon_pos hS hγ0 hlam)
  have hBG_div := tendsto_genEffectiveHorizon_div γ hlam_lim
  have hBG_atTop := tendsto_genEffectiveHorizon_atTop hS hγ0 hlam hN hlam_lim
  rw [genThresholdBound_def, phaseWeightedAcceptProb_def]
  refine tendsto_finsetSum (Finset.range S) fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  have hcum_div :
      Tendsto (fun k ↦ (cumPhaseLen (n_s k) s : ℝ) / genEffectiveHorizon γ (n_s k) S) atTop
        (𝓝 ((normEffectiveHorizon γ lam S)⁻¹ * cumPhaseProp lam s)) := by
    rw [inv_mul_eq_div]
    refine ((tendsto_cumPhaseLen_div hlam_lim (le_of_lt hs)).div hBG_div hCS_ne).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact div_div_div_cancel_right₀ (ne_of_gt hk) _ _
  have hlen_div :
      Tendsto (fun k ↦ (n_s k s : ℝ) / genEffectiveHorizon γ (n_s k) S) atTop
        (𝓝 ((normEffectiveHorizon γ lam S)⁻¹ * lam s)) := by
    rw [inv_mul_eq_div]
    refine ((hlam_lim s hs).div hBG_div hCS_ne).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact div_div_div_cancel_right₀ (ne_of_gt hk) _ _
  have hpow1 := tendsto_one_sub_inv_pow_of_tendsto_div hBG_atTop hcum_div
  have hpow2 := tendsto_one_sub_inv_pow_of_tendsto_div hBG_atTop hlen_div
  simp only [← neg_mul] at hpow1 hpow2
  exact (hpow1.const_mul (cumDecay γ s)).mul (tendsto_const_nhds.sub hpow2)

private theorem liminf_ge_of_tendsto_of_eventually_le {L : ℝ} {l u : ℕ → ℝ}
    (hl : Tendsto l atTop (𝓝 L)) (hle : ∀ᶠ k in atTop, l k ≤ u k) (hu1 : ∀ k, u k ≤ 1) :
    L ≤ Filter.liminf u atTop := by
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) u :=
    ⟨1, fun _b hb ↦
      (((eventually_map.mp hb).and (Eventually.of_forall hu1)).exists).elim
        fun _k hk ↦ le_trans hk.1 hk.2⟩
  rw [← hl.liminf_eq]
  exact Filter.liminf_le_liminf hle hl.isBoundedUnder_ge hcobdd

/-- End-to-end asymptotic competitive-ratio lower bound for the single-quantile threshold policy
under general decay factors $\gamma_t \in [0, 1]$ and phase proportions $\lambda_s > 0$ when the
base distributions have continuous CDFs: as $N(k) \to \infty$ with $n_s(k) / N(k) \to \lambda_s$,
the competitive ratio of `thresholdStoppingTime` calibrated at `baseQuantileThreshold` satisfies
$\liminf_{k \to \infty} \mathrm{CR}_{N(k)}(\tau_k) \ge \mathrm{genThresholdBound}\ \gamma\
\mathrm{lam}\ S$. -/
theorem genThresholdBound_le_liminf_competitiveRatio_threshold
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)] {γ lam : ℕ → ℝ} {n_s : ℕ → ℕ → ℕ} {S : ℕ}
    {Y : ∀ k, ℕ → Ω k → ℝ} (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hlam : ∀ s < S, 0 < lam s) (hN : Tendsto (fun k ↦ (cumPhaseLen (n_s k) S : ℝ)) atTop atTop)
    (hlam_lim :
      ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) atTop (𝓝 (lam s)))
    (hY_indep : ∀ k, ProbabilityTheory.iIndepFun (Y k) (μ k))
    (hY_ident : ∀ k i, ProbabilityTheory.IdentDistrib (Y k i) (Y k 0) (μ k) (μ k))
    (hY_meas : ∀ k i, Measurable (Y k i)) (hY_nn : ∀ k i ω, 0 ≤ Y k i ω)
    (hY0_int : ∀ k, Integrable (Y k 0) (μ k)) (hY0_pos : ∀ k, 0 < ∫ ω, Y k 0 ω ∂(μ k))
    (hcont : ∀ k, Continuous (ProbabilityTheory.cdf ((μ k).map (Y k 0)))) :
    genThresholdBound γ lam S ≤
      Filter.liminf
        (fun k ↦
          let α₁ := baseQuantileThreshold (μ k) (Y k 0) (genEffectiveHorizon γ (n_s k) S)
          competitiveRatio (μ k) (decayedReward γ (n_s k) S (Y k)) (cumPhaseLen (n_s k) S)
            (thresholdStoppingTime (decayedReward γ (n_s k) S (Y k))
              (fun i ↦ stageDecay γ (n_s k) S i * α₁) (cumPhaseLen (n_s k) S))) atTop := by
  refine liminf_ge_of_tendsto_of_eventually_le
    (tendsto_finiteHorizonThresholdFactor hS hγ0 hlam hN hlam_lim) ?_
    (fun k ↦ competitiveRatio_le_one (μ k)
      (fun i _ ω ↦ mul_nonneg (cumDecay_nonneg hγ0 _) (hY_nn k i ω)) _)
  filter_upwards [(tendsto_genEffectiveHorizon_atTop hS hγ0 hlam hN hlam_lim).eventually
    (eventually_ge_atTop (1 : ℝ))] with k hBG
  exact finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_continuous (μ k) hγ0 hγ1
    (hY_indep k) (hY_ident k) (hY_meas k) (hY_nn k) (hY0_int k) (hcont k)
    (expectedProphetMax_decayedReward_pos (μ k) hγ0 (hY_ident k) (hY0_int k) (hY0_pos k)
      (lt_of_lt_of_le zero_lt_one hBG)) hBG

/-- End-to-end asymptotic competitive-ratio lower bound for the single-quantile threshold policy
with randomized tie-breaking under general decay factors $\gamma_t \in [0, 1]$ and phase
proportions $\lambda_s > 0$, valid for arbitrary (continuous, atomic, or mixed) nonnegative
integrable i.i.d. base distributions with zero continuity assumptions. -/
theorem genThresholdBound_le_liminf_competitiveRatio_tieBreak
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)] {γ lam : ℕ → ℝ} {n_s : ℕ → ℕ → ℕ} {S : ℕ}
    {Y U : ∀ k, ℕ → Ω k → ℝ} (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hlam : ∀ s < S, 0 < lam s) (hN : Tendsto (fun k ↦ (cumPhaseLen (n_s k) S : ℝ)) atTop atTop)
    (hlam_lim :
      ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (cumPhaseLen (n_s k) S : ℝ)) atTop (𝓝 (lam s)))
    (hYU_indep : ∀ k, ProbabilityTheory.iIndepFun (fun i ω ↦ (Y k i ω, U k i ω)) (μ k))
    (hY_ident : ∀ k i, ProbabilityTheory.IdentDistrib (Y k i) (Y k 0) (μ k) (μ k))
    (hY_meas : ∀ k i, Measurable (Y k i)) (hU_meas : ∀ k i, Measurable (U k i))
    (hYU_stage_indep : ∀ k i, ProbabilityTheory.IndepFun (Y k i) (U k i) (μ k))
    (hU_unif : ∀ k i, ∀ θ ∈ Icc (0 : ℝ) 1, (μ k).real {ω | U k i ω ≤ θ} = θ)
    (hY_nn : ∀ k i ω, 0 ≤ Y k i ω)
    (hY0_int : ∀ k, Integrable (Y k 0) (μ k)) (hY0_pos : ∀ k, 0 < ∫ ω, Y k 0 ω ∂(μ k)) :
    genThresholdBound γ lam S ≤
      Filter.liminf
        (fun k ↦
          let B := genEffectiveHorizon γ (n_s k) S
          let α₁ := baseQuantileThreshold (μ k) (Y k 0) B
          let θ := baseTieBreakProb (μ k) (Y k 0) B
          competitiveRatio (μ k) (decayedReward γ (n_s k) S (Y k)) (cumPhaseLen (n_s k) S)
            (firstAcceptTime (tieBreakAcceptEvent (decayedReward γ (n_s k) S (Y k)) (U k)
                (fun i ↦ stageDecay γ (n_s k) S i * α₁) (fun _ ↦ θ))
              (cumPhaseLen (n_s k) S))) atTop := by
  refine liminf_ge_of_tendsto_of_eventually_le
    (tendsto_finiteHorizonThresholdFactor hS hγ0 hlam hN hlam_lim) ?_
    (fun k ↦ competitiveRatio_le_one (μ k)
      (fun i _ ω ↦ mul_nonneg (cumDecay_nonneg hγ0 _) (hY_nn k i ω)) _)
  filter_upwards [(tendsto_genEffectiveHorizon_atTop hS hγ0 hlam hN hlam_lim).eventually
    (eventually_ge_atTop (1 : ℝ))] with k hBG
  exact finiteHorizonThresholdFactor_le_competitiveRatio_of_iid_tieBreak (μ k) hγ0 hγ1
    (hYU_indep k) (hY_ident k) (hY_meas k) (hU_meas k) (hYU_stage_indep k) (hU_unif k)
    (hY_nn k) (hY0_int k)
    (expectedProphetMax_decayedReward_pos (μ k) hγ0 (hY_ident k) (hY0_int k) (hY0_pos k)
      (lt_of_lt_of_le zero_lt_one hBG)) hBG

/-- In the canonical common-decay, equal-proportion setting ($\gamma_t \equiv g \in [0, 1]$ and
$\lambda_s \equiv 1 / S$ with $S \ge 1$), the general threshold bound reduces to
`canonicalThresholdBound g S`. -/
theorem genThresholdBound_canonical {g : ℝ} {S : ℕ} (hS : 0 < S) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    genThresholdBound (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S = canonicalThresholdBound g S := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  by_cases hg : g = 1
  · subst hg
    rw [canonicalThresholdBound_one, genThresholdBound_def, normEffectiveHorizon_canonical,
      canonicalDecayAvg_one hS, inv_one, phaseWeightedAcceptProb_def]
    have htele : ∑ s ∈ Finset.range S, cumDecay (fun _ ↦ (1 : ℝ)) s *
        Real.exp (-(1 : ℝ) * cumPhaseProp (fun _ ↦ (S : ℝ)⁻¹) s) *
        (1 - Real.exp (-(1 : ℝ) * (S : ℝ)⁻¹)) =
      ∑ s ∈ Finset.range S, (Real.exp (-(s : ℝ) * (S : ℝ)⁻¹) -
        Real.exp (-((s + 1 : ℕ) : ℝ) * (S : ℝ)⁻¹)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [cumDecay_const, one_pow, one_mul, cumPhaseProp_const, Nat.cast_add, Nat.cast_one]
      have harg : -(1 : ℝ) * ((s : ℝ) * (S : ℝ)⁻¹) = -(s : ℝ) * (S : ℝ)⁻¹ := by ring
      have hexp : Real.exp (-((s : ℝ) + 1) * (S : ℝ)⁻¹) =
          Real.exp (-(s : ℝ) * (S : ℝ)⁻¹) * Real.exp (-(1 : ℝ) * (S : ℝ)⁻¹) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [harg, hexp]; ring
    rw [htele, Finset.sum_range_sub' (fun s : ℕ ↦ Real.exp (-(s : ℝ) * (S : ℝ)⁻¹)) S]; simp [hSr]
  · have hlt1 : g < 1 := lt_of_le_of_ne hg1 hg
    have hgS_lt1 : g ^ S < 1 := pow_lt_one₀ hg0 hlt1 (Nat.ne_of_gt hS)
    let r := (1 - g) / (1 - g ^ S)
    have hr_pos : 0 < r := div_pos (sub_pos.mpr hlt1) (sub_pos.mpr hgS_lt1)
    rw [canonicalThresholdBound_of_ne_one hg S, genThresholdBound_def,
      normEffectiveHorizon_canonical, ← canonicalQuantileRate_def,
      canonicalQuantileRate_eq_of_ne_one hg S, phaseWeightedAcceptProb_def]
    change ∑ s ∈ Finset.range S, cumDecay (fun _ ↦ g) s *
        Real.exp (-((S : ℝ) * (1 - g) / (1 - g ^ S)) * cumPhaseProp (fun _ ↦ (S : ℝ)⁻¹) s) *
        (1 - Real.exp (-((S : ℝ) * (1 - g) / (1 - g ^ S)) * (S : ℝ)⁻¹)) =
      (1 - g ^ S * Real.exp (-(S : ℝ) * r)) * (1 - Real.exp (-r)) / (1 - g * Real.exp (-r))
    have hterm : ∑ s ∈ Finset.range S, cumDecay (fun _ ↦ g) s *
        Real.exp (-((S : ℝ) * (1 - g) / (1 - g ^ S)) * cumPhaseProp (fun _ ↦ (S : ℝ)⁻¹) s) *
        (1 - Real.exp (-((S : ℝ) * (1 - g) / (1 - g ^ S)) * (S : ℝ)⁻¹)) =
      (∑ s ∈ Finset.range S, (g * Real.exp (-r)) ^ s) * (1 - Real.exp (-r)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [cumDecay_const, cumPhaseProp_const]
      have harg1 :
          -((S : ℝ) * (1 - g) / (1 - g ^ S)) * ((s : ℝ) * (S : ℝ)⁻¹) = (s : ℝ) * (-r) := by
        dsimp [r]; field_simp
      have harg2 : -((S : ℝ) * (1 - g) / (1 - g ^ S)) * (S : ℝ)⁻¹ = -r := by dsimp [r]; field_simp
      rw [harg1, harg2, Real.exp_nat_mul, ← mul_pow]
    have hexp_le1 : Real.exp (-r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hr_pos))
    have hbase_ne1 : g * Real.exp (-r) ≠ 1 := ne_of_lt
      (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hexp_le1 hg0) hlt1)
    rw [hterm, geom_sum_eq hbase_ne1, mul_pow, ← Real.exp_nat_mul,
      show (S : ℝ) * (-r) = -(S : ℝ) * r by ring, div_mul_eq_mul_div,
      div_eq_div_iff (sub_ne_zero.mpr hbase_ne1) (sub_ne_zero.mpr hbase_ne1.symm)]; ring

private theorem tendsto_canonical_cumPhaseLen {S : ℕ} (hS : 0 < S) :
    Tendsto (fun m : ℕ ↦ (cumPhaseLen (fun _ ↦ m) S : ℝ)) atTop atTop ∧
      ∀ s < S,
        Tendsto (fun m : ℕ ↦ (m : ℝ) / (cumPhaseLen (fun _ ↦ m) S : ℝ)) atTop (𝓝 ((S : ℝ)⁻¹)) := by
  have hSr_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hSr_ne : (S : ℝ) ≠ 0 := ne_of_gt hSr_pos
  refine ⟨?_, fun _ _ ↦ ?_⟩
  · simp only [cumPhaseLen_const, Nat.cast_mul]
    exact Filter.Tendsto.const_mul_atTop hSr_pos tendsto_natCast_atTop_atTop
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp only [cumPhaseLen_const, Nat.cast_mul]; field_simp

/-- Canonical common-decay, equal-length asymptotic convergence of `finiteHorizonThresholdFactor`:
for $S \ge 1$ and $g \in [0, 1]$, as the per-phase length $m \to \infty$,
`finiteHorizonThresholdFactor (fun _ ↦ g) (fun _ ↦ m) S` converges to
`canonicalThresholdBound g S`. -/
theorem tendsto_canonical_finiteHorizonThresholdFactor {g : ℝ} {S : ℕ} (hS : 0 < S)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    Tendsto (fun m ↦ finiteHorizonThresholdFactor (fun _ ↦ g) (fun _ ↦ m) S) atTop
      (𝓝 (canonicalThresholdBound g S)) := by
  rw [← genThresholdBound_canonical hS hg0 hg1]
  obtain ⟨hN, hlam_lim⟩ := tendsto_canonical_cumPhaseLen hS
  exact tendsto_finiteHorizonThresholdFactor hS (fun _ ↦ hg0)
    (fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hS)) hN hlam_lim

/-- End-to-end asymptotic competitive-ratio lower bound in the canonical common-decay, equal-length
model ($S \ge 1$ phases of length $m \to \infty$, common discount factor $g \in [0, 1]$) for
continuous-CDF base distributions: `thresholdStoppingTime` calibrated at `baseQuantileThreshold`
achieves $\liminf_{m \to \infty} \mathrm{CR}_{S m}(\tau_m) \ge \mathrm{canonicalThresholdBound}\ g\
S$. -/
theorem canonicalThresholdBound_le_liminf_competitiveRatio_threshold
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (μ : ∀ m, Measure (Ω m))
    [∀ m, IsProbabilityMeasure (μ m)] {g : ℝ} {S : ℕ} {Y : ∀ m, ℕ → Ω m → ℝ}
    (hS : 0 < S) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hY_indep : ∀ m, ProbabilityTheory.iIndepFun (Y m) (μ m))
    (hY_ident : ∀ m i, ProbabilityTheory.IdentDistrib (Y m i) (Y m 0) (μ m) (μ m))
    (hY_meas : ∀ m i, Measurable (Y m i)) (hY_nn : ∀ m i ω, 0 ≤ Y m i ω)
    (hY0_int : ∀ m, Integrable (Y m 0) (μ m)) (hY0_pos : ∀ m, 0 < ∫ ω, Y m 0 ω ∂(μ m))
    (hcont : ∀ m, Continuous (ProbabilityTheory.cdf ((μ m).map (Y m 0)))) :
    canonicalThresholdBound g S ≤
      Filter.liminf
        (fun m ↦
          let α₁ := baseQuantileThreshold (μ m) (Y m 0) (canonicalEffectiveHorizon g S m)
          competitiveRatio (μ m) (decayedReward (fun _ ↦ g) (fun _ ↦ m) S (Y m)) (S * m)
            (thresholdStoppingTime (decayedReward (fun _ ↦ g) (fun _ ↦ m) S (Y m))
              (fun i ↦ stageDecay (fun _ ↦ g) (fun _ ↦ m) S i * α₁) (S * m))) atTop := by
  obtain ⟨hN, hlam_lim⟩ := tendsto_canonical_cumPhaseLen hS
  have hgen := genThresholdBound_le_liminf_competitiveRatio_threshold μ
    (γ := fun _ ↦ g) (lam := fun _ ↦ (S : ℝ)⁻¹) (n_s := fun m _ ↦ m)
    hS (fun _ ↦ hg0) (fun _ ↦ hg1) (fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hS))
    hN hlam_lim hY_indep hY_ident hY_meas hY_nn hY0_int hY0_pos hcont
  simpa only [genThresholdBound_canonical hS hg0 hg1, genEffectiveHorizon_canonical,
    cumPhaseLen_const] using hgen

/-- End-to-end asymptotic competitive-ratio lower bound in the canonical common-decay, equal-length
model ($S \ge 1$ phases of length $m \to \infty$, common discount factor $g \in [0, 1]$) with
randomized tie-breaking, valid for arbitrary (continuous, atomic, or mixed) nonnegative integrable
i.i.d. base distributions with zero continuity assumptions. -/
theorem canonicalThresholdBound_le_liminf_competitiveRatio_tieBreak
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (μ : ∀ m, Measure (Ω m))
    [∀ m, IsProbabilityMeasure (μ m)] {g : ℝ} {S : ℕ} {Y U : ∀ m, ℕ → Ω m → ℝ}
    (hS : 0 < S) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hYU_indep : ∀ m, ProbabilityTheory.iIndepFun (fun i ω ↦ (Y m i ω, U m i ω)) (μ m))
    (hY_ident : ∀ m i, ProbabilityTheory.IdentDistrib (Y m i) (Y m 0) (μ m) (μ m))
    (hY_meas : ∀ m i, Measurable (Y m i)) (hU_meas : ∀ m i, Measurable (U m i))
    (hYU_stage_indep : ∀ m i, ProbabilityTheory.IndepFun (Y m i) (U m i) (μ m))
    (hU_unif : ∀ m i, ∀ θ ∈ Icc (0 : ℝ) 1, (μ m).real {ω | U m i ω ≤ θ} = θ)
    (hY_nn : ∀ m i ω, 0 ≤ Y m i ω)
    (hY0_int : ∀ m, Integrable (Y m 0) (μ m)) (hY0_pos : ∀ m, 0 < ∫ ω, Y m 0 ω ∂(μ m)) :
    canonicalThresholdBound g S ≤
      Filter.liminf
        (fun m ↦
          let B := canonicalEffectiveHorizon g S m
          let α₁ := baseQuantileThreshold (μ m) (Y m 0) B
          let θ := baseTieBreakProb (μ m) (Y m 0) B
          competitiveRatio (μ m) (decayedReward (fun _ ↦ g) (fun _ ↦ m) S (Y m)) (S * m)
            (firstAcceptTime (tieBreakAcceptEvent (decayedReward (fun _ ↦ g) (fun _ ↦ m) S (Y m))
                (U m) (fun i ↦ stageDecay (fun _ ↦ g) (fun _ ↦ m) S i * α₁) (fun _ ↦ θ))
              (S * m))) atTop := by
  obtain ⟨hN, hlam_lim⟩ := tendsto_canonical_cumPhaseLen hS
  have hgen := genThresholdBound_le_liminf_competitiveRatio_tieBreak μ
    (γ := fun _ ↦ g) (lam := fun _ ↦ (S : ℝ)⁻¹) (n_s := fun m _ ↦ m)
    hS (fun _ ↦ hg0) (fun _ ↦ hg1) (fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hS))
    hN hlam_lim hYU_indep hY_ident hY_meas hU_meas hYU_stage_indep hU_unif hY_nn hY0_int hY0_pos
  simpa only [genThresholdBound_canonical hS hg0 hg1, genEffectiveHorizon_canonical,
    cumPhaseLen_const] using hgen

end Papers.arxiv_2606_30118
