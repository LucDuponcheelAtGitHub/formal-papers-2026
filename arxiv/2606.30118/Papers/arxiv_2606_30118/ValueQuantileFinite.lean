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

public import Papers.arxiv_2606_30118.TwoPointScale

/-!
# Finite-Horizon Static-Value Threshold Bound on Two-Point Processes

This module formalizes the finite-horizon upper bound for arbitrary static observed-value
threshold stopping rules `staticValueStoppingTime` on the two-point i.i.d. reward process and
instantiates it on `twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)`
(`comparision_value_quantile.tex`, Appendix A.1, Proposition 10):

1. **Finite-horizon upper bound**: `staticValueFiniteRewardBound`, `staticValueEffectiveProb`,
   `rare_subset_tieBreakAcceptEvent_phase_zero`, `staticValueEffectiveProb_bounds`,
   `inter_tieBreakAcceptEvent_subset_rare_of_phase_pos`, `tieBreakAcceptEvent_subset_rare_of_gt`,
   `stagePhase_mono`, `stageDecay_const_antitone`,
   `stoppedRewardAt_firstAcceptTime_le_of_subset_rare`,
   `expectedStoppedReward_staticValueStoppingTime_le_staticValueFiniteRewardBound`, and
   `competitiveRatio_staticValueStoppingTime_le`.
2. **Canonical uniform-product instantiation**:
   `isStoppingTime_staticValueStoppingTime_canonical` and
   `competitiveRatio_staticValueStoppingTime_le_canonical`.

## Main declarations

- `Papers.arxiv_2606_30118.staticValueFiniteRewardBound`,
  `Papers.arxiv_2606_30118.staticValueEffectiveProb`,
  `Papers.arxiv_2606_30118.staticValueEffectiveProb_bounds`,
  `Papers.arxiv_2606_30118.competitiveRatio_staticValueStoppingTime_le`,
  `Papers.arxiv_2606_30118.isStoppingTime_staticValueStoppingTime_canonical`,
  `Papers.arxiv_2606_30118.competitiveRatio_staticValueStoppingTime_le_canonical`.

## Source correspondence

- `comparision_value_quantile.tex` (Appendix A.1, Proposition 10, lines 120–199).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2606_30118

/-! ### Finite-horizon upper bound for static observed-value threshold policies -/

/-- Finite-$n$ expected-reward upper bound for a static observed-value threshold policy with
effective phase-$0$ acceptance probability $p_0 \in (0, 1]$ (`comparision_value_quantile.tex`,
lines 150–182). -/
noncomputable def staticValueFiniteRewardBound (g : ℝ) (S m n : ℕ) (y p₀ : ℝ) : ℝ :=
  y * (1 - (1 - p₀) ^ m) +
    (1 / (n : ℝ)) * ((1 - (1 - p₀) ^ m) / p₀) +
    (1 - p₀) ^ m * ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m : ℝ) / (n : ℝ))

theorem staticValueFiniteRewardBound_def (g : ℝ) (S m n : ℕ) (y p₀ : ℝ) :
    staticValueFiniteRewardBound g S m n y p₀ =
      y * (1 - (1 - p₀) ^ m) +
        (1 / (n : ℝ)) * ((1 - (1 - p₀) ^ m) / p₀) +
        (1 - p₀) ^ m * ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m : ℝ) / (n : ℝ)) := by
  simp only [staticValueFiniteRewardBound]

/-- Effective phase-$0$ acceptance probability $p_0 \in [1 / n^2, 1]$ associated with a static
observed-value threshold $\alpha \in \mathbb{R}$ and tie-breaking parameter
$\rho \in \mathbb{R}$. -/
noncomputable def staticValueEffectiveProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X U : ℕ → Ω → ℝ) (n : ℕ) (y α ρ : ℝ) : ℝ :=
  if α ≤ y then
    μ.real (tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) 0)
  else
    1 / (n : ℝ) ^ 2

theorem staticValueEffectiveProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X U : ℕ → Ω → ℝ) (n : ℕ) (y α ρ : ℝ) :
    staticValueEffectiveProb μ X U n y α ρ =
      if α ≤ y then
        μ.real (tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) 0)
      else
        1 / (n : ℝ) ^ 2 := by
  simp only [staticValueEffectiveProb]

/-- For $\alpha \le y < g^{S-1} n$ and $0 < g \le 1$, every rare event $E_i$ in phase $0$
($i < m$) is accepted by `tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) i`. -/
theorem rare_subset_tieBreakAcceptEvent_phase_zero {Ω : Type*} {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    {S m : ℕ} (hS : 0 < S) {E : ℕ → Set Ω} (U : ℕ → Ω → ℝ) (n : ℕ) {y α ρ : ℝ}
    (hα : α ≤ y) (hyn : y < g ^ (S - 1) * (n : ℝ)) {i : ℕ} (hi : i < m) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E n y)
    E i ⊆ tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) i := by
  intro X ω hω
  have hi_mem : i ∈ phaseInterval (fun _ ↦ m) 0 := by
    rw [mem_phaseInterval, cumPhaseLen_const, cumPhaseLen_const]; simp [hi]
  have hXi : X i ω = (n : ℝ) := by
    dsimp only [X]
    rw [decayedReward_of_mem_phaseInterval (fun _ ↦ g) (twoPointBaseReward E n y) ω hi_mem hS,
      cumDecay_const, pow_zero, one_mul, twoPointBaseReward_of_mem hω]
  have hyn' : y < (n : ℝ) := lt_of_lt_of_le hyn
    (mul_le_of_le_one_left (Nat.cast_nonneg n) (pow_le_one₀ (le_of_lt hg0) hg1))
  rw [tieBreakAcceptEvent_def]; left; rw [Set.mem_ofPred_eq, hXi]
  exact lt_of_le_of_lt hα hyn'

/-- Bounds $1 / (S m)^2 \le \mathrm{staticValueEffectiveProb} \le 1$ on the effective phase-$0$
acceptance probability. -/
theorem staticValueEffectiveProb_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) {S m : ℕ}
    (hS : 0 < S) (hm : 0 < m) {E : ℕ → Set Ω} (U : ℕ → Ω → ℝ) {y : ℝ} (α ρ : ℝ)
    (hE0_prob : μ.real (E 0) = 1 / ((S * m : ℕ) : ℝ) ^ 2)
    (hyn : y < g ^ (S - 1) * ((S * m : ℕ) : ℝ)) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E (S * m) y)
    1 / ((S * m : ℕ) : ℝ) ^ 2 ≤ staticValueEffectiveProb μ X U (S * m) y α ρ ∧
      staticValueEffectiveProb μ X U (S * m) y α ρ ≤ 1 := by
  intro X; rw [staticValueEffectiveProb_def]
  split_ifs with hα
  · refine ⟨?_, measureReal_le_one⟩; rw [← hE0_prob]
    exact measureReal_mono
      (rare_subset_tieBreakAcceptEvent_phase_zero hg0 hg1 hS U (S * m) hα hyn hm)
  · refine ⟨le_rfl, ?_⟩
    have hcast : (1 : ℝ) ≤ ((S * m : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hS hm)
    exact div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)

/-- In phases $1 \le s < S$, any path surviving phase $0$ ($\omega \notin A_0$) and accepted at
stage $i \in \mathcal{T}_s$ must be a rare event $\omega \in E_i$. -/
theorem inter_tieBreakAcceptEvent_subset_rare_of_phase_pos {Ω : Type*} {g : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) {S m : ℕ} (hS : 0 < S) (hm : 0 < m)
    (E : ℕ → Set Ω) (U : ℕ → Ω → ℝ) (n : ℕ) {y α ρ : ℝ}
    (hy0 : 0 < y) (hyn : y < g ^ (S - 1) * (n : ℝ))
    {s i : ℕ} (hs1 : 1 ≤ s) (hsS : s < S) (hi : i ∈ phaseInterval (fun _ ↦ m) s) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E n y)
    let A := tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ)
    (⋂ j ∈ Finset.range m, (A j)ᶜ) ∩ A i ⊆ (⋂ j ∈ Finset.range m, (A j)ᶜ) ∩ E i := by
  intro X A ω ⟨hsurv, hAi⟩; refine ⟨hsurv, ?_⟩
  have hnotA0 : ω ∉ A 0 := by
    simp only [mem_iInter, Finset.mem_range] at hsurv; exact hsurv 0 hm
  have h0_mem : 0 ∈ phaseInterval (fun _ ↦ m) 0 := by
    rw [mem_phaseInterval, cumPhaseLen_const, cumPhaseLen_const]; simp [hm]
  have hX0_ge : y ≤ X 0 ω := by
    dsimp only [X]
    rw [decayedReward_of_mem_phaseInterval (fun _ ↦ g) (twoPointBaseReward E n y) ω h0_mem hS,
      cumDecay_const, pow_zero, one_mul]
    by_cases hE0 : ω ∈ E 0
    · rw [twoPointBaseReward_of_mem hE0]
      exact le_of_lt (lt_of_lt_of_le hyn (mul_le_of_le_one_left
        (le_of_lt (pos_of_mul_pos_right (lt_trans hy0 hyn) (pow_nonneg (le_of_lt hg0) _)))
        (pow_le_one₀ (le_of_lt hg0) (le_of_lt hg1))))
    · rw [twoPointBaseReward_of_notMem hE0]
  have hα_ge : y ≤ α := le_trans hX0_ge (not_lt.mp fun hlt ↦
    hnotA0 (by dsimp only [A]; rw [tieBreakAcceptEvent_def]; exact Or.inl hlt))
  have hXi_ge : α ≤ X i ω := by
    dsimp only [A] at hAi; rw [tieBreakAcceptEvent_def] at hAi
    rcases hAi with hlt | ⟨heq, _⟩
    · exact le_of_lt (mem_ofPred.mp hlt)
    · exact le_of_eq (mem_ofPred.mp heq).symm
  by_contra hnotEi
  have hXi_eq : X i ω = g ^ s * y := by
    dsimp only [X]
    rw [decayedReward_of_mem_phaseInterval (fun _ ↦ g) (twoPointBaseReward E n y) ω hi hsS,
      cumDecay_const, twoPointBaseReward_of_notMem hnotEi]
  have hgs_lt : g ^ s * y < y :=
    mul_lt_of_lt_one_left hy0 (pow_lt_one₀ (le_of_lt hg0) hg1 (Nat.ne_of_gt hs1))
  linarith

/-- When $\alpha > y$ and $0 \le g \le 1$, no common value $g^s y \le y < \alpha$ is ever
accepted, so `tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) i ⊆ E i` for all $i < S * m$. -/
theorem tieBreakAcceptEvent_subset_rare_of_gt {Ω : Type*} {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {S m : ℕ} (E : ℕ → Set Ω) (U : ℕ → Ω → ℝ) (n : ℕ) {y α ρ : ℝ}
    (hy0 : 0 ≤ y) (hα : y < α) {i : ℕ} (hi : i < S * m) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E n y)
    tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) i ⊆ E i := by
  intro X ω hAi
  have hm_pos : 0 < m := by
    by_contra hm0; simp [Nat.eq_zero_of_not_pos hm0] at hi
  let s := i / m
  have hs_lt : s < S := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by linarith)
  have hi_mem : i ∈ phaseInterval (fun _ ↦ m) s := by
    rw [mem_phaseInterval, cumPhaseLen_const, cumPhaseLen_const]
    exact ⟨Nat.div_mul_le_self i m, by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hm_pos⟩
  have hXi_ge : α ≤ X i ω := by
    rw [tieBreakAcceptEvent_def] at hAi
    rcases hAi with hlt | ⟨heq, _⟩
    · exact le_of_lt (mem_ofPred.mp hlt)
    · exact le_of_eq (mem_ofPred.mp heq).symm
  by_contra hnotEi
  have hXi_eq : X i ω = g ^ s * y := by
    dsimp only [X]
    rw [decayedReward_of_mem_phaseInterval (fun _ ↦ g) (twoPointBaseReward E n y) ω hi_mem hs_lt,
      cumDecay_const, twoPointBaseReward_of_notMem hnotEi]
  have hgs_le : g ^ s * y ≤ y := mul_le_of_le_one_left hy0 (pow_le_one₀ hg0 hg1)
  linarith

private theorem firstAcceptTime_eq_set {Ω : Type*} (B : ℕ → Set Ω) {n i : ℕ} (hi : i < n) :
    {ω | firstAcceptTime B n ω = i} = (⋂ j ∈ Finset.range i, (B j)ᶜ) ∩ B i := by
  ext ω
  simp only [mem_ofPred, firstAcceptTime_eq_iff B hi, mem_inter_iff, mem_iInter,
    Finset.mem_range, mem_compl_iff]
  exact and_comm

private theorem measurableSet_firstAcceptTime_eq {Ω : Type*} [MeasurableSpace Ω] (B : ℕ → Set Ω)
    {n i : ℕ} (hi : i < n) (hB : ∀ j < n, MeasurableSet (B j)) :
    MeasurableSet {ω | firstAcceptTime B n ω = i} := by
  rw [firstAcceptTime_eq_set B hi]
  exact (Finset.measurableSet_biInter (Finset.range i) fun j hj ↦
    (hB j (lt_trans (Finset.mem_range.mp hj) hi)).compl).inter (hB i hi)

private theorem integrable_firstAcceptTime_stage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : ℝ) (S m n : ℕ) (y : ℝ) {E B : ℕ → Set Ω}
    (hE : ∀ i < S * m, MeasurableSet (E i)) (hB : ∀ i < S * m, MeasurableSet (B i))
    {i : ℕ} (hi : i < S * m) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E n y)
    Integrable ({ω | firstAcceptTime B (S * m) ω = i}.indicator (X i)) μ := by
  intro X
  have heq : X i =
      fun ω ↦ stageDecay (fun _ ↦ g) (fun _ ↦ m) S i * twoPointBaseReward E n y i ω := by
    ext ω; exact decayedReward_def _ _ _ _ _ _
  rw [heq]
  exact (integrable_comp_twoPointBaseReward μ
    (fun u ↦ stageDecay (fun _ ↦ g) (fun _ ↦ m) S i * u) n y
    (hE i hi)).indicator (measurableSet_firstAcceptTime_eq B hi hB)

/-- General finite-horizon reward bound for `firstAcceptTime B (S * m)` on the two-point
process when $(\bigcap_{j < m} B_j^c) \cap B_i \subseteq (\bigcap_{j < m} B_j^c) \cap E_i$
for phases $s \ge 1$. -/
private theorem expectedStoppedReward_firstAcceptTime_le_staticValueFiniteRewardBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : ℝ} (hg0 : 0 ≤ g) {S m : ℕ} (hS : 1 ≤ S) (_hm : 0 < m)
    {E B : ℕ → Set Ω} {n : ℕ} (hn : 0 < n) {y p₀ : ℝ} (hy0 : 0 ≤ y) (hp₀ : 0 < p₀)
    {mStage : ℕ → MeasurableSpace Ω} (hIndep : ProbabilityTheory.iIndep mStage μ)
    (hE_m : ∀ i < S * m, MeasurableSet[mStage i] (E i))
    (hB_m : ∀ i < S * m, MeasurableSet[mStage i] (B i))
    (hE_meas : ∀ i < S * m, MeasurableSet (E i))
    (hB_meas : ∀ i < S * m, MeasurableSet (B i))
    (hE_prob : ∀ i < S * m, μ.real (E i) = 1 / (n : ℝ) ^ 2)
    (hB_prob : ∀ i < m, μ.real (B i) = p₀)
    (hsub_later : ∀ s ∈ Finset.Ico 1 S, ∀ i ∈ phaseInterval (fun _ ↦ m) s,
      (⋂ j ∈ Finset.range m, (B j)ᶜ) ∩ B i ⊆ (⋂ j ∈ Finset.range m, (B j)ᶜ) ∩ E i) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E n y)
    expectedStoppedReward μ X (S * m) (firstAcceptTime B (S * m)) ≤
      staticValueFiniteRewardBound g S m n y p₀ := by
  intro X
  let τ := firstAcceptTime B (S * m)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hp₀_ne : p₀ ≠ 0 := ne_of_gt hp₀
  have hprod_compl : ∀ k ≤ m, ∏ j ∈ Finset.range k, (1 - μ.real (B j)) = (1 - p₀) ^ k :=
    fun k hk ↦ by
      have hcongr : ∏ j ∈ Finset.range k, (1 - μ.real (B j)) = ∏ _j ∈ Finset.range k, (1 - p₀) :=
        Finset.prod_congr rfl fun j hj ↦
          by rw [hB_prob j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)]
      rw [hcongr, Finset.prod_const, Finset.card_range]
  rw [expectedStoppedReward_def]
  have hpt : stoppedRewardAt X (S * m) τ =
      fun ω ↦ ∑ i ∈ Finset.range (S * m), ({ω' | τ ω' = i}.indicator (X i)) ω := by
    ext ω; exact stoppedRewardAt_eq_sum_indicator X (S * m) τ ω
  rw [hpt, integral_finsetSum (Finset.range (S * m)) fun i hi ↦
      integrable_firstAcceptTime_stage μ g S m n y hE_meas hB_meas (Finset.mem_range.mp hi)]
  have hrange_eq : Finset.range (S * m) =
      (Finset.range S).biUnion (phaseInterval (fun _ ↦ m)) := by
    rw [biUnion_phaseInterval, cumPhaseLen_const]
  rw [hrange_eq, Finset.sum_biUnion (fun s _ t _ hst ↦ disjoint_phaseInterval (fun _ ↦ m) hst)]
  have hIco : Finset.range S = insert 0 (Finset.Ico 1 S) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_insert (by simp)]
  have hphase0 :
      ∑ i ∈ phaseInterval (fun _ ↦ m) 0, (∫ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ∂μ) ≤
        y * (1 - (1 - p₀) ^ m) + (1 / (n : ℝ)) * ((1 - (1 - p₀) ^ m) / p₀) := by
    have hphase0_eq : phaseInterval (fun _ ↦ m) 0 = Finset.range m := by
      ext i
      rw [mem_phaseInterval, cumPhaseLen_zero, cumPhaseLen_succ, cumPhaseLen_zero, zero_add]
      simp
    have hstep0 : ∀ i ∈ Finset.range m,
        (∫ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ∂μ) ≤
          y * ((1 - p₀) ^ i * p₀) + (1 / (n : ℝ)) * (1 - p₀) ^ i := by
      intro i hi_rng
      have hi_m : i < m := Finset.mem_range.mp hi_rng
      have hi_n : i < S * m := lt_of_lt_of_le hi_m (Nat.le_mul_of_pos_left m hS)
      have hi_phase : i ∈ phaseInterval (fun _ ↦ m) 0 := by rw [hphase0_eq]; exact hi_rng
      let S_i := ⋂ j ∈ Finset.range i, (B j)ᶜ
      have hSi_meas : MeasurableSet S_i := Finset.measurableSet_biInter (Finset.range i)
        fun j hj ↦ (hB_meas j (lt_trans (Finset.mem_range.mp hj) hi_n)).compl
      have hpt_le : ∀ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ≤
          (S_i ∩ B i).indicator (fun _ ↦ y) ω + (S_i ∩ E i).indicator (fun _ ↦ (n : ℝ)) ω := by
        intro ω; rw [firstAcceptTime_eq_set B hi_n]
        by_cases hSi : ω ∈ S_i
        · by_cases hBi : ω ∈ B i
          · have hmem1 : ω ∈ S_i ∩ B i := ⟨hSi, hBi⟩
            rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem1]; dsimp only [X]
            rw [decayedReward_of_mem_phaseInterval (fun _ ↦ g) (twoPointBaseReward E n y)
                ω hi_phase hS, cumDecay_const, pow_zero, one_mul]
            by_cases hEi : ω ∈ E i
            · rw [twoPointBaseReward_of_mem hEi,
                Set.indicator_of_mem (⟨hSi, hEi⟩ : ω ∈ S_i ∩ E i)]; linarith
            · rw [twoPointBaseReward_of_notMem hEi,
                Set.indicator_of_notMem (fun (h : ω ∈ S_i ∩ E i) ↦ hEi h.2), add_zero]
          · have hnot1 : ω ∉ S_i ∩ B i := fun h ↦ hBi h.2
            rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot1, zero_add]
            by_cases hEi : ω ∈ E i
            · rw [Set.indicator_of_mem (⟨hSi, hEi⟩ : ω ∈ S_i ∩ E i)]; exact le_of_lt hn_pos
            · rw [Set.indicator_of_notMem (fun (h : ω ∈ S_i ∩ E i) ↦ hEi h.2)]
        · have hnot1 : ω ∉ S_i ∩ B i := fun h ↦ hSi h.1
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot1,
            Set.indicator_of_notMem (fun (h : ω ∈ S_i ∩ E i) ↦ hSi h.1), add_zero]
      have hInt1 : Integrable ((S_i ∩ B i).indicator (fun _ ↦ y)) μ :=
        (integrable_const y).indicator (hSi_meas.inter (hB_meas i hi_n))
      have hInt2 : Integrable ((S_i ∩ E i).indicator (fun _ ↦ (n : ℝ))) μ :=
        (integrable_const (n : ℝ)).indicator (hSi_meas.inter (hE_meas i hi_n))
      refine le_trans (integral_mono
        (integrable_firstAcceptTime_stage μ g S m n y hE_meas hB_meas hi_n)
        (hInt1.add hInt2) hpt_le) (le_of_eq ?_)
      rw [Pi.add_def, integral_add hInt1 hInt2,
        integral_indicator (hSi_meas.inter (hB_meas i hi_n)),
        integral_indicator (hSi_meas.inter (hE_meas i hi_n)),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        iIndep_measureReal_biInter_compl_inter μ hIndep le_rfl
          (fun j hj ↦ hB_m j (lt_trans hj hi_n)) (fun j hj ↦ hB_meas j (lt_trans hj hi_n))
          (hB_m i hi_n),
        iIndep_measureReal_biInter_compl_inter μ hIndep le_rfl
          (fun j hj ↦ hB_m j (lt_trans hj hi_n)) (fun j hj ↦ hB_meas j (lt_trans hj hi_n))
          (hE_m i hi_n),
        hprod_compl i (le_of_lt hi_m), hB_prob i hi_m, hE_prob i hi_n]
      field_simp
    rw [hphase0_eq]; refine le_trans (Finset.sum_le_sum hstep0) (le_of_eq ?_)
    have hgeom : ∑ i ∈ Finset.range m, (1 - p₀) ^ i = (1 - (1 - p₀) ^ m) / p₀ := by
      have hne1 : 1 - p₀ ≠ 1 := by intro h; apply hp₀_ne; linarith
      rw [geom_sum_eq hne1]; have hsub : (1 - p₀) - 1 = -p₀ := by ring
      rw [hsub]; ring
    have hsum1 :
        ∑ i ∈ Finset.range m, (y * ((1 - p₀) ^ i * p₀) + (1 / (n : ℝ)) * (1 - p₀) ^ i) =
          (y * p₀ + 1 / (n : ℝ)) * ∑ i ∈ Finset.range m, (1 - p₀) ^ i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_mul]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum1, hgeom]; field_simp
  have hphase_later :
      ∑ s ∈ Finset.Ico 1 S,
        ∑ i ∈ phaseInterval (fun _ ↦ m) s, (∫ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ∂μ) ≤
        (1 - p₀) ^ m * ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m : ℝ) / (n : ℝ)) := by
    let S_m := ⋂ j ∈ Finset.range m, (B j)ᶜ
    have hm_le_n : m ≤ S * m := Nat.le_mul_of_pos_left m hS
    have hSm_meas : MeasurableSet S_m := Finset.measurableSet_biInter (Finset.range m) fun j hj ↦
      (hB_meas j (lt_of_lt_of_le (Finset.mem_range.mp hj) hm_le_n)).compl
    have hstep_s : ∀ s ∈ Finset.Ico 1 S,
        ∑ i ∈ phaseInterval (fun _ ↦ m) s, (∫ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ∂μ) ≤
          (1 - p₀) ^ m * (g ^ s * ((m : ℝ) / (n : ℝ))) := by
      intro s hs_Ico
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs_Ico).1
      have hsS : s < S := (Finset.mem_Ico.mp hs_Ico).2
      have hstep_i : ∀ i ∈ phaseInterval (fun _ ↦ m) s,
          (∫ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ∂μ) ≤
            (1 - p₀) ^ m * (g ^ s * (1 / (n : ℝ))) := by
        intro i hi_phase
        have hi_bounds := mem_phaseInterval.mp hi_phase
        rw [cumPhaseLen_const, cumPhaseLen_const] at hi_bounds
        have hm_le_i : m ≤ i := le_trans (Nat.le_mul_of_pos_left m hs1) hi_bounds.1
        have hi_n : i < S * m :=
          lt_of_lt_of_le hi_bounds.2 (Nat.mul_le_mul_right m (Nat.succ_le_of_lt hsS))
        have hsub_i : {ω | τ ω = i} ⊆ S_m ∩ E i := by
          rw [firstAcceptTime_eq_set B hi_n]
          refine Subset.trans ?_ (hsub_later s hs_Ico i hi_phase)
          intro ω ⟨hsurv, hBi⟩; refine ⟨?_, hBi⟩
          simp only [mem_iInter, Finset.mem_range] at hsurv ⊢
          exact fun j hj ↦ hsurv j (lt_of_lt_of_le hj hm_le_i)
        have hpt_le : ∀ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ≤
            (S_m ∩ E i).indicator (fun _ ↦ g ^ s * (n : ℝ)) ω := fun ω ↦ by
          by_cases hτi : ω ∈ {ω' | τ ω' = i}
          · have hmem := hsub_i hτi
            rw [Set.indicator_of_mem hτi, Set.indicator_of_mem hmem]; dsimp only [X]
            rw [decayedReward_of_mem_phaseInterval (fun _ ↦ g) (twoPointBaseReward E n y)
                ω hi_phase hsS, cumDecay_const, twoPointBaseReward_of_mem hmem.2]
          · rw [Set.indicator_of_notMem hτi]
            by_cases hmem : ω ∈ S_m ∩ E i
            · rw [Set.indicator_of_mem hmem]
              exact mul_nonneg (pow_nonneg hg0 s) (le_of_lt hn_pos)
            · rw [Set.indicator_of_notMem hmem]
        have hInt_rhs : Integrable ((S_m ∩ E i).indicator (fun _ ↦ g ^ s * (n : ℝ))) μ :=
          (integrable_const _).indicator (hSm_meas.inter (hE_meas i hi_n))
        refine le_trans (integral_mono
          (integrable_firstAcceptTime_stage μ g S m n y hE_meas hB_meas hi_n) hInt_rhs hpt_le)
          (le_of_eq ?_)
        rw [integral_indicator (hSm_meas.inter (hE_meas i hi_n)),
          setIntegral_const, smul_eq_mul,
          iIndep_measureReal_biInter_compl_inter μ hIndep hm_le_i
            (fun j hj ↦ hB_m j (lt_of_lt_of_le hj hm_le_n))
            (fun j hj ↦ hB_meas j (lt_of_lt_of_le hj hm_le_n)) (hE_m i hi_n),
          hprod_compl m le_rfl, hE_prob i hi_n]
        field_simp
      calc
        ∑ i ∈ phaseInterval (fun _ ↦ m) s, (∫ ω, ({ω' | τ ω' = i}.indicator (X i)) ω ∂μ)
          ≤ ∑ _i ∈ phaseInterval (fun _ ↦ m) s, ((1 - p₀) ^ m * (g ^ s * (1 / (n : ℝ)))) :=
            Finset.sum_le_sum hstep_i
        _ = (1 - p₀) ^ m * (g ^ s * ((m : ℝ) / (n : ℝ))) := by
            rw [Finset.sum_const, card_phaseInterval, nsmul_eq_mul]; ring
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep_s
  rw [staticValueFiniteRewardBound_def]; linarith

/-- On the canonical two-point reward process with $0 \le g \le 1$, `stagePhase` is monotone in
the stage index. -/
theorem stagePhase_mono (n_s : ℕ → ℕ) (S : ℕ) :
    Monotone (stagePhase n_s S) := fun _ _ hij ↦ by
  rw [stagePhase_def, stagePhase_def]
  exact Finset.card_le_card fun _ ht ↦ by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, le_trans ht.2 hij⟩

/-- For $0 \le g \le 1$, `stageDecay (fun _ ↦ g) n_s S` is antitone in the stage index. -/
theorem stageDecay_const_antitone {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (n_s : ℕ → ℕ) (S : ℕ) :
    Antitone (stageDecay (fun _ ↦ g) n_s S) := fun _ _ hij ↦ by
  rw [stageDecay_def, stageDecay_def]
  exact cumDecay_antitone (fun _ ↦ hg0) (fun _ ↦ hg1) (stagePhase_mono n_s S hij)

/-- When $A_i \subseteq E_i$ for all $i < S * m$, the stopped reward of
`firstAcceptTime A (S * m)` is bounded above pointwise by `firstAcceptTime E (S * m)`. -/
theorem stoppedRewardAt_firstAcceptTime_le_of_subset_rare {Ω : Type*} {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (S m : ℕ) (E A : ℕ → Set Ω) (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hsub : ∀ i < S * m, A i ⊆ E i) (ω : Ω) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E n y)
    stoppedRewardAt X (S * m) (firstAcceptTime A (S * m)) ω ≤
      stoppedRewardAt X (S * m) (firstAcceptTime E (S * m)) ω := by
  intro X
  have hX_nonneg : ∀ j, 0 ≤ X j ω := fun j ↦ by
    dsimp only [X]; rw [decayedReward_def, stageDecay_def]
    refine mul_nonneg (cumDecay_nonneg (fun _ ↦ hg0) _) ?_
    by_cases hEj : ω ∈ E j
    · rw [twoPointBaseReward_of_mem hEj]; exact Nat.cast_nonneg n
    · rw [twoPointBaseReward_of_notMem hEj]; exact hy0
  rw [stoppedRewardAt_def]
  split_ifs with hltA
  · let i := firstAcceptTime A (S * m) ω
    have hi_lt : i < S * m := hltA
    have hω_Ei : ω ∈ E i := hsub i hi_lt (mem_of_firstAcceptTime_lt A hi_lt)
    let j := firstAcceptTime E (S * m) ω
    have hj_le_i : j ≤ i := by
      by_contra hnot; exact notMem_of_lt_firstAcceptTime E hi_lt (Nat.lt_of_not_le hnot) hω_Ei
    have hj_lt : j < S * m := lt_of_le_of_lt hj_le_i hi_lt
    have hω_Ej : ω ∈ E j := mem_of_firstAcceptTime_lt E hj_lt
    rw [stoppedRewardAt_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hj_lt hnot]
    change X i ω ≤ X j ω
    dsimp only [X]; rw [decayedReward_def, decayedReward_def,
      twoPointBaseReward_of_mem hω_Ei, twoPointBaseReward_of_mem hω_Ej]
    exact mul_le_mul_of_nonneg_right
      (stageDecay_const_antitone hg0 hg1 (fun _ ↦ m) S hj_le_i) (Nat.cast_nonneg n)
  · rw [stoppedRewardAt_def]; split_ifs with hltE
    · exact hX_nonneg _
    · exact le_rfl

/-- Finite-$n$ expected stopped reward upper bound for any static observed-value threshold policy
`staticValueStoppingTime X U α ρ (S * m)` on the canonical two-point reward process
(`comparision_value_quantile.tex`, Proposition 10, lines 120–199). -/
theorem expectedStoppedReward_staticValueStoppingTime_le_staticValueFiniteRewardBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {S m : ℕ} (hS : 2 ≤ S) (hm : 0 < m)
    {E : ℕ → Set Ω} (U : ℕ → Ω → ℝ) {y : ℝ} (hy0 : 0 < y)
    (hyn : y < g ^ (S - 1) * ((S * m : ℕ) : ℝ)) (α ρ : ℝ)
    (hE_meas : ∀ i < S * m, MeasurableSet (E i))
    (hA_meas : ∀ i < S * m, MeasurableSet (tieBreakAcceptEvent
      (decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E (S * m) y))
      U (fun _ ↦ α) (fun _ ↦ ρ) i))
    (hIndep : ProbabilityTheory.iIndep (fun i ↦ MeasurableSpace.generateFrom
      {E i, tieBreakAcceptEvent (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward E (S * m) y)) U (fun _ ↦ α) (fun _ ↦ ρ) i}) μ)
    (hE_prob : ∀ i < S * m, μ.real (E i) = 1 / ((S * m : ℕ) : ℝ) ^ 2)
    (hA_prob : ∀ i < m,
      μ.real (tieBreakAcceptEvent (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward E (S * m) y)) U (fun _ ↦ α) (fun _ ↦ ρ) i) =
      μ.real (tieBreakAcceptEvent (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward E (S * m) y)) U (fun _ ↦ α) (fun _ ↦ ρ) 0)) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E (S * m) y)
    let p₀ := staticValueEffectiveProb μ X U (S * m) y α ρ
    expectedStoppedReward μ X (S * m) (staticValueStoppingTime X U α ρ (S * m)) ≤
      staticValueFiniteRewardBound g S m (S * m) y p₀ := by
  intro X p₀
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_two hS
  have hS_ge1 : 1 ≤ S := le_trans (by norm_num) hS
  have hn_pos : 0 < S * m := Nat.mul_pos hS_pos hm
  let A := tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ)
  let mStage : ℕ → MeasurableSpace Ω := fun i ↦ MeasurableSpace.generateFrom {E i, A i}
  have hE_m : ∀ i < S * m, MeasurableSet[mStage i] (E i) := fun i _ ↦
    MeasurableSpace.measurableSet_generateFrom (by simp)
  have hA_m : ∀ i < S * m, MeasurableSet[mStage i] (A i) := fun i _ ↦
    MeasurableSpace.measurableSet_generateFrom (by simp)
  have hp₀_bounds := staticValueEffectiveProb_bounds μ hg0 (le_of_lt hg1) hS_pos hm U α ρ
    (hE_prob 0 hn_pos) hyn
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le
    (div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr hn_pos) 2)) hp₀_bounds.1
  rw [funext fun ω ↦ staticValueStoppingTime_def X U α ρ (S * m) ω]
  by_cases hα : α ≤ y
  · have hp₀_eq : p₀ = μ.real (A 0) := by
      dsimp only [p₀]; rw [staticValueEffectiveProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h]
    exact expectedStoppedReward_firstAcceptTime_le_staticValueFiniteRewardBound
      μ (le_of_lt hg0) hS_ge1 hm hn_pos (le_of_lt hy0) hp₀_pos hIndep hE_m hA_m hE_meas hA_meas
      hE_prob (fun i hi ↦ by rw [hp₀_eq, hA_prob i hi]) (fun s hs i hi ↦
        inter_tieBreakAcceptEvent_subset_rare_of_phase_pos hg0 hg1 hS_pos hm E U (S * m)
          hy0 hyn (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2 hi)
  · have hα_gt : y < α := lt_of_not_ge hα
    have hp₀_eq : p₀ = 1 / ((S * m : ℕ) : ℝ) ^ 2 := by
      dsimp only [p₀]; rw [staticValueEffectiveProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    have hsub : ∀ i < S * m, A i ⊆ E i := fun i hi ↦
      tieBreakAcceptEvent_subset_rare_of_gt (le_of_lt hg0) (le_of_lt hg1) E U (S * m)
        (le_of_lt hy0) hα_gt hi
    have hInt_stop : ∀ B : ℕ → Set Ω, (∀ i < S * m, MeasurableSet (B i)) →
        Integrable (stoppedRewardAt X (S * m) (firstAcceptTime B (S * m))) μ := fun B hB ↦ by
      have hpt : stoppedRewardAt X (S * m) (firstAcceptTime B (S * m)) = fun ω ↦
          ∑ i ∈ Finset.range (S * m),
            ({ω' | firstAcceptTime B (S * m) ω' = i}.indicator (X i)) ω := by
        ext ω; exact stoppedRewardAt_eq_sum_indicator X (S * m) (firstAcceptTime B (S * m)) ω
      rw [hpt]
      exact integrable_finsetSum (Finset.range (S * m)) fun i hi ↦
        integrable_firstAcceptTime_stage μ g S m (S * m) y hE_meas hB (Finset.mem_range.mp hi)
    have hle_E : expectedStoppedReward μ X (S * m) (firstAcceptTime A (S * m)) ≤
        expectedStoppedReward μ X (S * m) (firstAcceptTime E (S * m)) := by
      rw [expectedStoppedReward_def, expectedStoppedReward_def]
      exact integral_mono (hInt_stop A hA_meas) (hInt_stop E hE_meas)
        (stoppedRewardAt_firstAcceptTime_le_of_subset_rare
          (le_of_lt hg0) (le_of_lt hg1) S m E A (S * m) (le_of_lt hy0) hsub)
    exact le_trans hle_E (expectedStoppedReward_firstAcceptTime_le_staticValueFiniteRewardBound
      μ (le_of_lt hg0) hS_ge1 hm hn_pos (le_of_lt hy0) hp₀_pos hIndep hE_m hE_m hE_meas hE_meas
      hE_prob (fun i hi ↦ by
        rw [hp₀_eq, hE_prob i (lt_of_lt_of_le hi (Nat.le_mul_of_pos_left m hS_ge1))])
      (fun _ _ _ _ ↦ Subset.rfl))

/-- Finite-$n$ competitive-ratio upper bound for `staticValueStoppingTime` on the canonical
two-point i.i.d. reward process. -/
theorem competitiveRatio_staticValueStoppingTime_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {S m : ℕ} (hS : 2 ≤ S) (hm : 0 < m)
    {E : ℕ → Set Ω} (U : ℕ → Ω → ℝ) {y : ℝ} (hy0 : 0 < y)
    (hyn : y < g ^ (S - 1) * ((S * m : ℕ) : ℝ)) (α ρ : ℝ)
    (hE_meas : ∀ i < S * m, MeasurableSet (E i))
    (hA_meas : ∀ i < S * m, MeasurableSet (tieBreakAcceptEvent
      (decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E (S * m) y))
      U (fun _ ↦ α) (fun _ ↦ ρ) i))
    (hIndep : ProbabilityTheory.iIndep (fun i ↦ MeasurableSpace.generateFrom
      {E i, tieBreakAcceptEvent (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward E (S * m) y)) U (fun _ ↦ α) (fun _ ↦ ρ) i}) μ)
    (hE_prob : ∀ i < S * m, μ.real (E i) = 1 / ((S * m : ℕ) : ℝ) ^ 2)
    (hA_prob : ∀ i < m,
      μ.real (tieBreakAcceptEvent (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward E (S * m) y)) U (fun _ ↦ α) (fun _ ↦ ρ) i) =
      μ.real (tieBreakAcceptEvent (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward E (S * m) y)) U (fun _ ↦ α) (fun _ ↦ ρ) 0)) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E (S * m) y)
    let p₀ := staticValueEffectiveProb μ X U (S * m) y α ρ
    competitiveRatio μ X (S * m) (staticValueStoppingTime X U α ρ (S * m)) ≤
      staticValueFiniteRewardBound g S m (S * m) y p₀ / dpTwoPointProphet g S m (S * m) y := by
  intro X p₀
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_two hS
  have hIndep_E : ProbabilityTheory.iIndepSet E μ := by
    rw [ProbabilityTheory.iIndepSet_iff_iIndep]
    exact ProbabilityTheory.iIndep_of_iIndep_of_le hIndep fun i ↦
      MeasurableSpace.generateFrom_mono (by simp)
  rw [competitiveRatio_def,
    expectedProphetMax_eq_dpTwoPointProphet μ (le_of_lt hg0) (le_of_lt hg1) hS_pos hm
      hIndep_E hE_meas hE_prob (le_of_lt hy0) (le_of_lt hyn)]
  exact div_le_div_of_nonneg_right
    (expectedStoppedReward_staticValueStoppingTime_le_staticValueFiniteRewardBound
      μ hg0 hg1 hS hm U hy0 hyn α ρ hE_meas hA_meas hIndep hE_prob hA_prob)
    (le_of_lt (dpTwoPointProphet_pos (le_of_lt hg0) hS_pos hm hy0))

/-! ### Instantiation on the canonical uniform product probability space -/

private theorem isStoppingTime_firstAcceptTime_local {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m) {A : ℕ → Set Ω} {n : ℕ} (hA : ∀ i < n, MeasurableSet[ℱ i] (A i)) :
    IsStoppingTime ℱ (fun ω ↦ (firstAcceptTime A n ω : ℕ∞)) := by
  intro i
  change MeasurableSet[ℱ i] {ω : Ω | (firstAcceptTime A n ω : WithTop ℕ) ≤ (i : WithTop ℕ)}
  have hcoe : {ω : Ω | (firstAcceptTime A n ω : WithTop ℕ) ≤ (i : WithTop ℕ)} =
      {ω : Ω | firstAcceptTime A n ω ≤ i} := Set.ext fun _ ↦ WithTop.coe_le_coe
  rw [hcoe]
  by_cases hi : i < n
  · have hunion : {ω : Ω | firstAcceptTime A n ω ≤ i} = ⋃ k ∈ Finset.range (i + 1), A k := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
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
    rw [huniv]; exact @MeasurableSet.univ Ω (ℱ i)

/-- The static observed-value stopping rule `staticValueStoppingTime X U α ρ n` on the canonical
two-point process `X = decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E n y)` with
`U = twoPointCanonicalUnif` is a stopping time with respect to the natural filtration generated
by the paired process `(X, U)`. -/
theorem isStoppingTime_staticValueStoppingTime_canonical (g : ℝ) (S m n : ℕ) (y α ρ : ℝ) :
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S
      (twoPointBaseReward twoPointCanonicalRareEvent n y)
    let U := twoPointCanonicalUnif
    have hXU : ∀ i, StronglyMeasurable (fun ω ↦ (X i ω, U i ω)) := fun i ↦
      ((measurable_twoPointDecayedReward_canonical (fun _ ↦ g) (fun _ ↦ m) S n y i).prodMk
        (measurable_twoPointCanonicalUnif i)).stronglyMeasurable
    IsStoppingTime (Filtration.natural (fun i ω ↦ (X i ω, U i ω)) hXU)
      (fun ω ↦ (staticValueStoppingTime X U α ρ n ω : ℕ∞)) := by
  intro X U hXU
  rw [funext fun ω ↦ staticValueStoppingTime_def X U α ρ n ω]
  refine isStoppingTime_firstAcceptTime_local
    (Filtration.natural (fun i ω ↦ (X i ω, U i ω)) hXU) fun i _ ↦ ?_
  have hset : tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) i =
      (fun ω ↦ (X i ω, U i ω)) ⁻¹' ((Ioi α ×ˢ (univ : Set ℝ)) ∪ ({α} ×ˢ Iic ρ)) := by
    ext ω; simp [tieBreakAcceptEvent_def]
  rw [hset]
  exact (Filtration.stronglyAdapted_natural hXU i).measurable
    ((measurableSet_Ioi.prod MeasurableSet.univ).union
      ((measurableSet_singleton α).prod measurableSet_Iic))

/-- Direct canonical instantiation of the finite-$n$ static-value competitive-ratio bound on the
single product space `twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)`, proving
nonnegativity `0 ≤ competitiveRatio ...`, effective probability bounds
`0 < staticValueEffectiveProb ... ≤ 1`, and `competitiveRatio ≤ staticValueFiniteRewardBound /
dpTwoPointProphet` without external measurability or independence hypotheses. -/
theorem competitiveRatio_staticValueStoppingTime_le_canonical
    {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {S m : ℕ} (hS : 2 ≤ S) (hm : 0 < m)
    {y : ℝ} (hy0 : 0 < y) (hyn : y < g ^ (S - 1) * ((S * m : ℕ) : ℝ)) (α ρ : ℝ) :
    let μ := twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)
    let E := twoPointCanonicalRareEvent
    let U := twoPointCanonicalUnif
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S (twoPointBaseReward E (S * m) y)
    let p₀ := staticValueEffectiveProb μ X U (S * m) y α ρ
    0 ≤ competitiveRatio μ X (S * m) (staticValueStoppingTime X U α ρ (S * m)) ∧
      (0 < p₀ ∧ p₀ ≤ 1) ∧
      competitiveRatio μ X (S * m) (staticValueStoppingTime X U α ρ (S * m)) ≤
        staticValueFiniteRewardBound g S m (S * m) y p₀ / dpTwoPointProphet g S m (S * m) y := by
  intro μ E U X p₀
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_two hS
  have hn_pos : 0 < S * m := Nat.mul_pos hS_pos hm
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m)
  have hq0 : 0 ≤ 1 / ((S * m : ℕ) : ℝ) ^ 2 := by positivity
  have hq1 : 1 / ((S * m : ℕ) : ℝ) ^ 2 ≤ 1 := inv_sq_le_one (S * m)
  have hE_meas : ∀ i < S * m, MeasurableSet (E i) := fun i _ ↦
    measurableSet_twoPointCanonicalRareEvent i
  have hA_meas : ∀ i < S * m,
      MeasurableSet (tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) i) := fun i _ ↦
    measurableSet_tieBreakAcceptEvent_twoPointDecayedReward_canonical
      (fun _ ↦ g) (fun _ ↦ m) S (S * m) y (fun _ ↦ α) (fun _ ↦ ρ) i
  have hIndep : ProbabilityTheory.iIndep (fun i ↦ MeasurableSpace.generateFrom
      {E i, tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) i}) μ :=
    iIndep_rare_tieBreakAcceptEvent_twoPointDecayedReward_canonical hq0 hq1
      (fun _ ↦ g) (fun _ ↦ m) S (S * m) y (fun _ ↦ α) (fun _ ↦ ρ)
  have hE_prob : ∀ i < S * m, μ.real (E i) = 1 / ((S * m : ℕ) : ℝ) ^ 2 := fun i _ ↦
    measureReal_twoPointCanonicalRareEvent_inv_sq (S * m) i
  have hA_prob : ∀ i < m, μ.real (tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) i) =
      μ.real (tieBreakAcceptEvent X U (fun _ ↦ α) (fun _ ↦ ρ) 0) := fun i hi ↦ by
    have hi_phase : i ∈ phaseInterval (fun _ ↦ m) 0 := by
      rw [mem_phaseInterval, cumPhaseLen_zero, cumPhaseLen_succ, cumPhaseLen_zero, zero_add]
      exact ⟨Nat.zero_le i, hi⟩
    have h0_phase : 0 ∈ phaseInterval (fun _ ↦ m) 0 := by
      rw [mem_phaseInterval, cumPhaseLen_zero, cumPhaseLen_succ, cumPhaseLen_zero, zero_add]
      exact ⟨le_rfl, hm⟩
    exact measureReal_tieBreakAcceptEvent_twoPointDecayedReward_eq_of_mem_phaseInterval
      hq0 hq1 (fun _ ↦ g) y α ρ hS_pos hi_phase h0_phase
  have hp₀_bounds := staticValueEffectiveProb_bounds μ hg0 (le_of_lt hg1) hS_pos hm U α ρ
    (hE_prob 0 hn_pos) hyn
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le
    (div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr hn_pos) 2)) hp₀_bounds.1
  have hcr_nonneg :
      0 ≤ competitiveRatio μ X (S * m) (staticValueStoppingTime X U α ρ (S * m)) := by
    have h := competitiveRatio_twoPointDecayedReward_nonneg μ (fun _ ↦ le_of_lt hg0) (fun _ ↦ m)
      S (S * m) (le_of_lt hy0) E (staticValueStoppingTime X U α ρ (S * m))
    simpa only [cumPhaseLen_const, twoPointDecayedReward_def] using h
  refine ⟨hcr_nonneg, ⟨hp₀_pos, hp₀_bounds.2⟩, ?_⟩
  exact competitiveRatio_staticValueStoppingTime_le μ hg0 hg1 hS hm U hy0 hyn α ρ
    hE_meas hA_meas hIndep hE_prob hA_prob

end Papers.arxiv_2606_30118
