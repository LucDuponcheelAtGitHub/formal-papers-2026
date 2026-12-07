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

public import Papers.arxiv_2606_30118.TwoPointBridge

/-!
# Two-Point Base-Reward Integrability, Tie-Break Equivalence, and Scale Reduction

This module collects the general two-point base-reward measurability, expectation, and
independence identities together with Algorithm 1's decayed-vs-base tie-breaking equivalence and
the probability-space scale-reduction theorems (Lemma 15) under standard Lean axioms
(`upper_bound_common_decay.tex`, Algorithm 1 and Remark 3; `proof_upper_final.tex`, Appendix A.6,
Lemma 15; `comparision_value_quantile.tex`, Appendix A.1).

## Main declarations

- `Papers.arxiv_2606_30118.comp_twoPointBaseReward_eq_add_indicator`,
  `Papers.arxiv_2606_30118.twoPointBaseReward_eq_add_indicator`,
  `Papers.arxiv_2606_30118.measurable_twoPointBaseReward`,
  `Papers.arxiv_2606_30118.measurable_decayedReward_twoPointBaseReward`,
  `Papers.arxiv_2606_30118.integrable_comp_twoPointBaseReward`,
  `Papers.arxiv_2606_30118.integral_comp_twoPointBaseReward`,
  `Papers.arxiv_2606_30118.iIndepFun_decayedReward_twoPointBaseReward`.
- `Papers.arxiv_2606_30118.stoppedRewardAt_tieBreakAcceptEvent_decayedReward_eq`,
  `Papers.arxiv_2606_30118.competitiveRatio_tieBreakAcceptEvent_decayedReward_eq`.
- `Papers.arxiv_2606_30118.tendsto_competitiveRatio_twoPoint_zero_of_mul_tendsto_zero`,
  `Papers.arxiv_2606_30118.tendsto_competitiveRatio_twoPoint_zero_of_mul_tendsto_atTop`.

## Source correspondence

- `upper_bound_common_decay.tex` (Algorithm 1, Remark 3):
  `stoppedRewardAt_tieBreakAcceptEvent_decayedReward_eq`,
  `competitiveRatio_tieBreakAcceptEvent_decayedReward_eq`.
- `comparision_value_quantile.tex` (Appendix A.1):
  `comp_twoPointBaseReward_eq_add_indicator`, `integral_comp_twoPointBaseReward`,
  `iIndepFun_decayedReward_twoPointBaseReward`.
- `proof_upper_final.tex` (Appendix A.6, Lemma 15):
  `tendsto_competitiveRatio_twoPoint_zero_of_mul_tendsto_zero`,
  `tendsto_competitiveRatio_twoPoint_zero_of_mul_tendsto_atTop`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Base-reward indicator, measurability, integration, and independence -/

/-- Any function of `twoPointBaseReward E n y i ω` decomposes into its baseline value at $y$ plus
an indicator on $E_i$. -/
theorem comp_twoPointBaseReward_eq_add_indicator {Ω : Type*} (Φ : ℝ → ℝ) (E : ℕ → Set Ω)
    (n : ℕ) (y : ℝ) (i : ℕ) (ω : Ω) :
    Φ (twoPointBaseReward E n y i ω) =
      Φ y + (E i).indicator (fun _ ↦ Φ (n : ℝ) - Φ y) ω := by
  by_cases h : ω ∈ E i
  · rw [twoPointBaseReward_of_mem h, Set.indicator_of_mem h]
    ring
  · rw [twoPointBaseReward_of_notMem h, Set.indicator_of_notMem h]
    ring

/-- Indicator representation of `twoPointBaseReward`. -/
theorem twoPointBaseReward_eq_add_indicator {Ω : Type*} (E : ℕ → Set Ω) (n : ℕ) (y : ℝ)
    (i : ℕ) (ω : Ω) :
    twoPointBaseReward E n y i ω =
      y + (E i).indicator (fun _ ↦ (n : ℝ) - y) ω :=
  comp_twoPointBaseReward_eq_add_indicator id E n y i ω

/-- Measurability of `twoPointBaseReward E n y i` when $E_i$ is measurable. -/
theorem measurable_twoPointBaseReward {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Set Ω}
    (n : ℕ) (y : ℝ) {i : ℕ} (hE : MeasurableSet (E i)) :
    Measurable (twoPointBaseReward E n y i) := by
  have heq :
      twoPointBaseReward E n y i = fun ω ↦ y + (E i).indicator (fun _ ↦ (n : ℝ) - y) ω := by
    ext ω
    exact twoPointBaseReward_eq_add_indicator E n y i ω
  rw [heq]
  exact measurable_const.add (measurable_const.indicator hE)

/-- Measurability of `decayedReward γ n_s S (twoPointBaseReward E n y) i` when $E_i$ is
measurable. -/
theorem measurable_decayedReward_twoPointBaseReward {Ω : Type*} [MeasurableSpace Ω]
    (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) {E : ℕ → Set Ω} (n : ℕ) (y : ℝ) {i : ℕ}
    (hE : MeasurableSet (E i)) :
    Measurable (decayedReward γ n_s S (twoPointBaseReward E n y) i) :=
  measurable_const.mul (measurable_twoPointBaseReward n y hE)

/-- Integrability of any composition `Φ ∘ twoPointBaseReward E n y i` on a finite measure space
when $E_i$ is measurable. -/
theorem integrable_comp_twoPointBaseReward {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Φ : ℝ → ℝ) {E : ℕ → Set Ω} (n : ℕ) (y : ℝ) {i : ℕ}
    (hE : MeasurableSet (E i)) :
    Integrable (fun ω ↦ Φ (twoPointBaseReward E n y i ω)) μ := by
  have heq :
      (fun ω ↦ Φ (twoPointBaseReward E n y i ω)) =
        fun ω ↦ Φ y + (E i).indicator (fun _ ↦ Φ (n : ℝ) - Φ y) ω := by
    ext ω
    exact comp_twoPointBaseReward_eq_add_indicator Φ E n y i ω
  rw [heq]
  exact (integrable_const (Φ y)).add ((integrable_const (Φ (n : ℝ) - Φ y)).indicator hE)

/-- Expectation identity for any function of `twoPointBaseReward E n y i` on a probability space. -/
theorem integral_comp_twoPointBaseReward {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Φ : ℝ → ℝ) {E : ℕ → Set Ω} (n : ℕ) (y : ℝ) {i : ℕ}
    (hE : MeasurableSet (E i)) :
    (∫ ω, Φ (twoPointBaseReward E n y i ω) ∂μ) =
      μ.real (E i) * Φ (n : ℝ) + (1 - μ.real (E i)) * Φ y := by
  have heq :
      (fun ω ↦ Φ (twoPointBaseReward E n y i ω)) =
        fun ω ↦ Φ y + (E i).indicator (fun _ ↦ Φ (n : ℝ) - Φ y) ω := by
    ext ω
    exact comp_twoPointBaseReward_eq_add_indicator Φ E n y i ω
  rw [heq, integral_add (integrable_const _) ((integrable_const _).indicator hE),
    integral_const, probReal_univ, one_smul, integral_indicator hE, setIntegral_const,
    smul_eq_mul]
  ring

/-- Mutual independence of the rare events $E_i$ implies mutual independence of the decayed
two-point reward observations $X_i$. -/
theorem iIndepFun_decayedReward_twoPointBaseReward {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {E : ℕ → Set Ω} (hIndep : ProbabilityTheory.iIndepSet E μ)
    (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) :
    ProbabilityTheory.iIndepFun (decayedReward γ n_s S (twoPointBaseReward E n y)) μ := by
  have h1 : ProbabilityTheory.iIndepFun (fun i ↦ (E i).indicator (fun _ ↦ (1 : ℝ))) μ :=
    hIndep.iIndepFun_indicator
  let g : ℕ → ℝ → ℝ := fun i u ↦ stageDecay γ n_s S i * (y + ((n : ℝ) - y) * u)
  have hg : ∀ i, Measurable (g i) := fun i ↦
    measurable_const.mul (measurable_const.add (measurable_const.mul measurable_id))
  have hcomp := h1.comp g hg
  have heq :
      (fun i ↦ g i ∘ (E i).indicator (fun _ ↦ (1 : ℝ))) =
        decayedReward γ n_s S (twoPointBaseReward E n y) := by
    ext i ω
    simp only [Function.comp_apply, g, decayedReward_def, twoPointBaseReward_eq_add_indicator]
    by_cases h : ω ∈ E i
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  rwa [heq] at hcomp

/-! ### Decayed vs. base tie-break equivalence and scale reduction -/

private theorem stagePhase_mono_local (n_s : ℕ → ℕ) (S : ℕ) : Monotone (stagePhase n_s S) := by
  intro _ _ hij
  rw [stagePhase_def, stagePhase_def]
  exact Finset.card_le_card fun _ ht ↦ by
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, le_trans ht.2 hij⟩

private theorem cumDecay_pos_of_le_of_pos {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) {a b : ℕ}
    (hab : a ≤ b) (hb : 0 < cumDecay γ b) : 0 < cumDecay γ a := by
  induction b with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hab
    exact hb
  | succ b ih =>
    rcases Nat.of_le_succ hab with hle | rfl
    · rw [cumDecay_succ] at hb
      exact ih hle (pos_of_mul_pos_left hb (hγ0 b))
    · exact hb

/-- Pointwise equivalence between Algorithm 1's decayed observed-reward threshold policy
($\alpha_i = \Gamma_s \alpha_1$) and the base-reward quantile policy ($\alpha_1$) for any
nonnegative decay factors $\gamma_t \ge 0$ (`upper_bound_common_decay.tex`, Algorithm 1 and
Remark 3). -/
theorem stoppedRewardAt_tieBreakAcceptEvent_decayedReward_eq {Ω : Type*}
    {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (n_s : ℕ → ℕ) (S : ℕ) (Y U : ℕ → Ω → ℝ)
    (α₁ : ℝ) (θ : ℕ → ℝ) (ω : Ω) :
    let N := cumPhaseLen n_s S
    let X := decayedReward γ n_s S Y
    stoppedRewardAt X N
      (firstAcceptTime (tieBreakAcceptEvent X U (fun i ↦ stageDecay γ n_s S i * α₁) θ) N) ω =
    stoppedRewardAt X N
      (firstAcceptTime (tieBreakAcceptEvent Y U (fun _ ↦ α₁) θ) N) ω := by
  intro N X
  let A_X := tieBreakAcceptEvent X U (fun i ↦ stageDecay γ n_s S i * α₁) θ
  let A_Y := tieBreakAcceptEvent Y U (fun _ ↦ α₁) θ
  let τ_X := firstAcceptTime A_X N
  let τ_Y := firstAcceptTime A_Y N
  have hmem_iff : ∀ k, 0 < stageDecay γ n_s S k → (ω ∈ A_X k ↔ ω ∈ A_Y k) := by
    intro k hk
    have hlt_iff : stageDecay γ n_s S k * α₁ < X k ω ↔ α₁ < Y k ω := by
      dsimp only [X]
      rw [decayedReward_def]
      exact mul_lt_mul_iff_right₀ hk
    have heq_iff : X k ω = stageDecay γ n_s S k * α₁ ↔ Y k ω = α₁ := by
      dsimp only [X]
      rw [decayedReward_def]
      exact mul_right_inj' (ne_of_gt hk)
    simp only [A_X, A_Y, tieBreakAcceptEvent_def, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, hlt_iff, heq_iff]
  have hpos_prefix : ∀ {k j}, k ≤ j → 0 < stageDecay γ n_s S j → 0 < stageDecay γ n_s S k :=
    fun hkj hj ↦ cumDecay_pos_of_le_of_pos hγ0 (stagePhase_mono_local n_s S hkj) hj
  by_cases hX : τ_X ω < N ∧ 0 < stageDecay γ n_s S (τ_X ω)
  · rcases firstAcceptTime_eq_iff A_X hX.1 ω |>.mp rfl with ⟨hmem, hnot⟩
    have hτ_eq : τ_Y ω = τ_X ω :=
      (firstAcceptTime_eq_iff A_Y hX.1 ω).mpr
        ⟨(hmem_iff _ hX.2).mp hmem,
          fun j hj ↦ mt (hmem_iff j (hpos_prefix (le_of_lt hj) hX.2)).mpr (hnot j hj)⟩
    change stoppedRewardAt X N τ_X ω = stoppedRewardAt X N τ_Y ω
    rw [stoppedRewardAt_def, stoppedRewardAt_def, hτ_eq]
  · by_cases hY : τ_Y ω < N ∧ 0 < stageDecay γ n_s S (τ_Y ω)
    · rcases firstAcceptTime_eq_iff A_Y hY.1 ω |>.mp rfl with ⟨hmem, hnot⟩
      have hτ_eq : τ_X ω = τ_Y ω :=
        (firstAcceptTime_eq_iff A_X hY.1 ω).mpr
          ⟨(hmem_iff _ hY.2).mpr hmem,
            fun j hj ↦ mt (hmem_iff j (hpos_prefix (le_of_lt hj) hY.2)).mp (hnot j hj)⟩
      exact (hX ⟨hτ_eq ▸ hY.1, hτ_eq ▸ hY.2⟩).elim
    · have hzeroX : stoppedRewardAt X N τ_X ω = 0 := by
        rw [stoppedRewardAt_def]
        split_ifs with hlt
        · have hle0 : stageDecay γ n_s S (τ_X ω) ≤ 0 :=
            not_lt.mp fun hp ↦ hX ⟨hlt, hp⟩
          have heq0 : stageDecay γ n_s S (τ_X ω) = 0 :=
            le_antisymm hle0 (cumDecay_nonneg hγ0 _)
          dsimp only [X]
          rw [decayedReward_def, heq0, zero_mul]
        · rfl
      have hzeroY : stoppedRewardAt X N τ_Y ω = 0 := by
        rw [stoppedRewardAt_def]
        split_ifs with hlt
        · have hle0 : stageDecay γ n_s S (τ_Y ω) ≤ 0 :=
            not_lt.mp fun hp ↦ hY ⟨hlt, hp⟩
          have heq0 : stageDecay γ n_s S (τ_Y ω) = 0 :=
            le_antisymm hle0 (cumDecay_nonneg hγ0 _)
          dsimp only [X]
          rw [decayedReward_def, heq0, zero_mul]
        · rfl
      exact hzeroX.trans hzeroY.symm

/-- For nonnegative decay factors $\gamma_t \ge 0$, Algorithm 1's decayed observed-reward
tie-breaking rule ($\alpha_i = \Gamma_s \alpha_1$) has the same `competitiveRatio` as the
base-reward tie-breaking rule ($\alpha_1$). -/
theorem competitiveRatio_tieBreakAcceptEvent_decayedReward_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (n_s : ℕ → ℕ) (S : ℕ)
    (Y U : ℕ → Ω → ℝ) (α₁ : ℝ) (θ : ℕ → ℝ) :
    let N := cumPhaseLen n_s S
    let X := decayedReward γ n_s S Y
    competitiveRatio μ X N
      (firstAcceptTime (tieBreakAcceptEvent X U (fun i ↦ stageDecay γ n_s S i * α₁) θ) N) =
    competitiveRatio μ X N
      (firstAcceptTime (tieBreakAcceptEvent Y U (fun _ ↦ α₁) θ) N) := by
  intro N X
  have hpt :
      stoppedRewardAt X N
        (firstAcceptTime (tieBreakAcceptEvent X U (fun i ↦ stageDecay γ n_s S i * α₁) θ) N) =
      stoppedRewardAt X N
        (firstAcceptTime (tieBreakAcceptEvent Y U (fun _ ↦ α₁) θ) N) := by
    ext ω
    exact stoppedRewardAt_tieBreakAcceptEvent_decayedReward_eq hγ0 n_s S Y U α₁ θ ω
  simp only [competitiveRatio_def, expectedStoppedReward_def, hpt]

/-- Probability-space form of Lemma 15(1): if $x_k = N_k p_k \to 0$ with $p_k \in [0, 1]$, then on
any sequence of two-point processes `IsTwoPointThresholdProcess (μ k) (N k) (p k) (E k) (A k)` at
$y_k = \sqrt{N_k}$, the competitive ratio converges to $0$ (`proof_upper_final.tex`,
Lemma 15(1)). -/
theorem tendsto_competitiveRatio_twoPoint_zero_of_mul_tendsto_zero
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
    {γ lam : ℕ → ℝ} {S : ℕ} {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {p : ℕ → ℝ}
    {E A : ∀ k, ℕ → Set (Ω k)}
    (hproc : ∀ k, IsTwoPointThresholdProcess (μ k) (N k) (p k) (E k) (A k))
    (hS : 0 < S) (hlam0 : 0 < lam 0) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hN_eq : ∀ k, N k = cumPhaseLen (n_s k) S)
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ (N k : ℝ) * p k) atTop (𝓝 0)) :
    Tendsto
      (fun k ↦
        competitiveRatio (μ k)
          (twoPointDecayedReward γ (n_s k) S (N k) (Real.sqrt (N k)) (E k))
          (N k) (firstAcceptTime (A k) (N k)))
      atTop (𝓝 0) := by
  have hsqrt_inv : Tendsto (fun k ↦ (Real.sqrt (N k))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt ((N k : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp hN)
    simpa [Real.sqrt_inv] using h1
  have hsum :
      Tendsto (fun k ↦ ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ)))
        atTop (𝓝 (normEffectiveHorizon γ lam S)) := by
    rw [normEffectiveHorizon_def]
    exact tendsto_finsetSum (Finset.range S) fun s hs ↦
      tendsto_const_nhds.mul (hlam s (Finset.mem_range.mp hs))
  have hupper : Tendsto (fun k ↦ ((Real.sqrt (N k))⁻¹ + (N k : ℝ) * p k) *
        ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ)))
      atTop (𝓝 0) := by
    simpa using (hsqrt_inv.add hxp).mul hsum
  refine squeeze_zero'
    (Eventually.of_forall fun k ↦ by
      simpa only [← hN_eq k] using
        competitiveRatio_twoPointDecayedReward_nonneg (μ k) hγ0 (n_s k) S (N k)
          (Real.sqrt_nonneg _) (E k) (firstAcceptTime (A k) (cumPhaseLen (n_s k) S)))
    ?_ hupper
  filter_upwards [hN.eventually_ge_atTop 1, (hlam 0 hS).eventually (lt_mem_nhds hlam0)]
    with k hkN hklam0
  have hproc' := hproc k
  have : IsProbabilityMeasure (μ k) := hproc'.isProbabilityMeasure
  have hkN_pos_r : (0 : ℝ) < (N k : ℝ) := lt_of_lt_of_le zero_lt_one hkN
  have hsum_nonneg : 0 ≤ ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ)) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (cumDecay_nonneg hγ0 s) (by positivity)
  rcases eq_or_lt_of_le (hp0 k) with hp_zero | hp_pos
  · have hzero :
        competitiveRatio (μ k)
          (twoPointDecayedReward γ (n_s k) S (N k) (Real.sqrt (N k)) (E k))
          (cumPhaseLen (n_s k) S) (firstAcceptTime (A k) (cumPhaseLen (n_s k) S)) = 0 :=
      competitiveRatio_twoPointDecayedReward_eq_zero_of_accept_zero (μ k) γ (n_s k) S (N k)
        (Real.sqrt (N k)) (E k) fun i _ ↦ (hproc'.measureReal_accept i).trans hp_zero.symm
    rw [← hN_eq k] at hzero
    rw [hzero]
    have hp0' := hp0 k
    exact mul_nonneg (by positivity) hsum_nonneg
  · have hkN_pos : 0 < N k := Nat.cast_pos.mp hkN_pos_r
    have hn0_pos : 0 < n_s k 0 :=
      Nat.cast_pos.mp ((div_pos_iff_of_pos_right hkN_pos_r).mp hklam0)
    have hsqrt_pos : 0 < Real.sqrt (N k) := Real.sqrt_pos.mpr hkN_pos_r
    have hsqrt_le : Real.sqrt (N k) ≤ (N k : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hcr := competitiveRatio_twoPointDecayedReward_le_twoPointCRBound hproc' hkN_pos hS
      hn0_pos hγ0 hγ1 (Real.sqrt_nonneg _) hsqrt_le hp_pos (hp1 k)
    rw [← hN_eq k] at hcr
    have hnum0 := twoPointThresholdUpperBound_nonneg hγ0 (n_s k) S (N k) (le_of_lt hsqrt_pos)
      (le_of_lt hp_pos) (hp1 k)
    refine le_trans hcr ?_
    rw [twoPointCRBound_def]
    calc
      twoPointThresholdUpperBound γ (n_s k) S (N k) (Real.sqrt (N k)) (p k) /
          twoPointProphetMax γ (n_s k) S (N k) (Real.sqrt (N k))
        ≤ twoPointThresholdUpperBound γ (n_s k) S (N k) (Real.sqrt (N k)) (p k) /
            Real.sqrt (N k) :=
          div_le_div_of_nonneg_left hnum0 hsqrt_pos
            (le_twoPointProphetMax γ (n_s k) S (N k) (Real.sqrt (N k)))
      _ ≤ ((1 + Real.sqrt (N k) * ((N k : ℝ) * p k)) *
            ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ))) /
            Real.sqrt (N k) :=
          div_le_div_of_nonneg_right
            (twoPointThresholdUpperBound_le_linear hγ0 (n_s k) S hkN_pos
              (le_of_lt hsqrt_pos) hp_pos (hp1 k))
            (le_of_lt hsqrt_pos)
      _ = ((Real.sqrt (N k))⁻¹ + (N k : ℝ) * p k) *
            ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ)) := by
          have hne : Real.sqrt (N k) ≠ 0 := ne_of_gt hsqrt_pos
          field_simp

/-- Probability-space form of Lemma 15(2): if $x_k = N_k p_k \to \infty$ with $p_k \in [0, 1]$,
then on any sequence of two-point processes `IsTwoPointThresholdProcess (μ k) (N k) (p k) (E k)
(A k)` at $y_k = 1 / N_k$, the competitive ratio converges to $0$ (`proof_upper_final.tex`,
Lemma 15(2)). -/
theorem tendsto_competitiveRatio_twoPoint_zero_of_mul_tendsto_atTop
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
    {γ lam : ℕ → ℝ} {S : ℕ} {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {p : ℕ → ℝ}
    {E A : ∀ k, ℕ → Set (Ω k)}
    (hproc : ∀ k, IsTwoPointThresholdProcess (μ k) (N k) (p k) (E k) (A k))
    (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hlam_pos : ∀ s < S, 0 < lam s)
    (hN_eq : ∀ k, N k = cumPhaseLen (n_s k) S)
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ (N k : ℝ) * p k) atTop atTop) :
    Tendsto
      (fun k ↦
        competitiveRatio (μ k)
          (twoPointDecayedReward γ (n_s k) S (N k) (1 / (N k : ℝ)) (E k))
          (N k) (firstAcceptTime (A k) (N k)))
      atTop (𝓝 0) := by
  let pPos : ℕ → ℝ := fun k ↦ if 0 < p k then p k else 1
  have hpPos0 : ∀ k, 0 < pPos k := fun k ↦ by
    dsimp [pPos]
    split_ifs with h
    exacts [h, zero_lt_one]
  have hpPos1 : ∀ k, pPos k ≤ 1 := fun k ↦ by
    dsimp [pPos]
    split_ifs with h
    exacts [hp1 k, le_rfl]
  have hxpPos : Tendsto (fun k ↦ (N k : ℝ) * pPos k) atTop atTop := by
    refine hxp.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0, hxp.eventually_gt_atTop 0] with k hkN hkxp
    have hp_pos : 0 < p k := pos_of_mul_pos_right hkxp (le_of_lt hkN)
    simp [pPos, hp_pos]
  refine squeeze_zero'
    (Eventually.of_forall fun k ↦ by
      have hy0 : 0 ≤ 1 / (N k : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      simpa only [← hN_eq k] using
        competitiveRatio_twoPointDecayedReward_nonneg (μ k) hγ0 (n_s k) S (N k)
          hy0 (E k) (firstAcceptTime (A k) (cumPhaseLen (n_s k) S)))
    ?_ (tendsto_twoPointCRBound_zero_of_mul_tendsto_atTop hS hγ0 hlam_pos hN hlam
      hpPos0 hpPos1 hxpPos)
  filter_upwards [hN.eventually_ge_atTop 1,
    (hlam 0 hS).eventually (lt_mem_nhds (hlam_pos 0 hS)),
    hxp.eventually_gt_atTop 0] with k hkN hklam0 hkxp
  have hkN_pos_r : (0 : ℝ) < (N k : ℝ) := lt_of_lt_of_le zero_lt_one hkN
  have hp_pos : 0 < p k := pos_of_mul_pos_right hkxp (le_of_lt hkN_pos_r)
  have hkN_pos : 0 < N k := Nat.cast_pos.mp hkN_pos_r
  have hn0_pos : 0 < n_s k 0 :=
    Nat.cast_pos.mp ((div_pos_iff_of_pos_right hkN_pos_r).mp hklam0)
  have hinv_le : 1 / (N k : ℝ) ≤ (N k : ℝ) :=
    le_trans (div_le_one_of_le₀ hkN (by positivity)) hkN
  have hle := competitiveRatio_twoPointDecayedReward_le_twoPointCRBound (hproc k) hkN_pos hS
    hn0_pos hγ0 hγ1 (by positivity) hinv_le hp_pos (hp1 k)
  simpa only [← hN_eq k, pPos, hp_pos, ↓reduceIte] using hle

end Papers.arxiv_2606_30118
