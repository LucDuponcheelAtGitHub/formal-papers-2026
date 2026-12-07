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

public import Papers.arxiv_2606_30118.DynamicProgrammingWorstCase
public import Papers.arxiv_2606_30118.InfiniteLower
public import Papers.arxiv_2606_30118.InfiniteTwoPoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Infinite-Horizon Continuous-Decay Impossibility (Theorem 8)

Probability-space formalization of Theorem 8 of `arXiv:2606.30118v2`
(`infinite.tex` Section 7; `proof_S=n.tex` Appendix A.9):

1. **Truncated stopping-time DP domination**: for any natural-filtration stopping time
   $\tau : \Omega \to \mathbb{N}_\infty$, the finite-horizon truncation $\tau \wedge T$ is a
   natural-filtration stopping time, so
   `expectedStoppedReward μ X (T + 1) (truncInfStoppingTime τ T) ≤ dpBellmanValue μ X (T + 1) 0`,
   and dominated convergence yields $\mathbb{E}[X_\tau] = \lim_{T \to \infty} \mathbb{E}[X_{\tau
   \wedge T}]$.
2. **Unit-phase two-point Bellman reduction**: on `twoPointUniformMeasure (1 / N)` with
   `X := infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y)` ($N > 1$,
   $0 \le y < N$, $0 \le g < 1$), backward induction via `infTailCutoffReward` shows
   $V_0^{(T+1)} = \mathrm{infCutoffReward}\ g\ N\ y\ K$ for some $1 \le K \le T + 1$, hence
   $\mathbb{E}[X_\tau] \le \max(\mathbb{E}[X_{\tau_1}], \mathbb{E}[X_{\tau_\infty}])$.
3. **Exact prophet evaluation & Theorem 8**: `expectedInfProphetSup μ X = infTwoPointProphet g N y`,
   giving `thm_continuous_decay_upper`
   ($\mathrm{CR}_\infty(\tau) \le \frac{1}{1 + \widetilde{\gamma}} + \varepsilon$) and
   `thm_continuous_decay_breakdown` ($\limsup_{m \to \infty} \mathrm{CR}_\infty(\tau_m) \le 1 / 2$
   as $\widetilde{\gamma}_m \to 1$, $\varepsilon_m \to 0$).

## Main declarations

- `Papers.arxiv_2606_30118.measurable_infTwoPointReward`,
  `Papers.arxiv_2606_30118.stronglyMeasurable_infTwoPointReward`,
  `Papers.arxiv_2606_30118.iIndepFun_infTwoPointReward`.
- `Papers.arxiv_2606_30118.isStoppingTime_truncInfStoppingTime`,
  `Papers.arxiv_2606_30118.tendsto_expectedStoppedReward_truncInfStoppingTime`,
  `Papers.arxiv_2606_30118.infTailCutoffReward`,
  `Papers.arxiv_2606_30118.expectedInfStoppedReward_infTwoPoint_le`,
  `Papers.arxiv_2606_30118.expectedInfProphetSup_infTwoPoint`.
- `Papers.arxiv_2606_30118.thm_continuous_decay_upper`,
  `Papers.arxiv_2606_30118.thm_continuous_decay_breakdown`.

## Source correspondence

- `infinite.tex` (Section 7, Theorem 8) and `proof_S=n.tex` (Appendix A.9,
  Step 8); source discrepancies: None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2606_30118

/-! ### Two-point infinite-horizon measurability, independence, and bounds -/

private theorem inv_natCast_le_one {N_nat : ℕ} (hN : 1 < N_nat) :
    1 / (N_nat : ℝ) ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ (N_nat : ℝ) := by exact_mod_cast hN.le
  exact div_le_one_of_le₀ hN1 (by positivity)

/-- Measurability of each stage observation of the infinite-horizon decayed two-point process. -/
theorem measurable_infTwoPointReward (g : ℝ) (N_nat : ℕ) (y : ℝ) (i : ℕ) :
    Measurable (infDecayedReward g
      (twoPointBaseReward twoPointCanonicalRareEvent N_nat y) i) := by
  have heq : infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y) i =
      fun ω ↦ g ^ i * twoPointBaseReward twoPointCanonicalRareEvent N_nat y i ω := by
    ext ω; exact infDecayedReward_def _ _ i ω
  rw [heq]
  exact measurable_const.mul (measurable_twoPointBaseReward_canonical N_nat y i)

/-- Strong measurability of each stage observation of the infinite-horizon decayed two-point
process. -/
theorem stronglyMeasurable_infTwoPointReward (g : ℝ) (N_nat : ℕ) (y : ℝ) (i : ℕ) :
    StronglyMeasurable (infDecayedReward g
      (twoPointBaseReward twoPointCanonicalRareEvent N_nat y) i) :=
  (measurable_infTwoPointReward g N_nat y i).stronglyMeasurable

/-- Mutual independence of the infinite-horizon decayed two-point observations under
`twoPointUniformMeasure (1 / N_nat)` for $N_{\mathrm{nat}} > 1$. -/
theorem iIndepFun_infTwoPointReward (g : ℝ) {N_nat : ℕ} (hN : 1 < N_nat) (y : ℝ) :
    ProbabilityTheory.iIndepFun
      (infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y))
      (twoPointUniformMeasure (1 / (N_nat : ℝ))) := by
  have hbase := iIndepFun_twoPointBaseReward_twoPointUniformMeasure
    (by positivity) (inv_natCast_le_one hN) N_nat y
  have hcomp := hbase.comp (fun i r ↦ g ^ i * r) (fun _ ↦ measurable_const.mul measurable_id)
  have heq : (fun i ↦ (fun r ↦ g ^ i * r) ∘
      twoPointBaseReward twoPointCanonicalRareEvent N_nat y i) =
      infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y) := by
    ext i ω; exact (infDecayedReward_def g _ i ω).symm
  rwa [heq] at hcomp

private theorem infTwoPointReward_nonneg {g : ℝ} (hg0 : 0 ≤ g) (N_nat : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (i : ℕ) (ω : ℕ → Bool × ℝ) :
    0 ≤ infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y) i ω := by
  rw [infDecayedReward_def]
  refine mul_nonneg (pow_nonneg hg0 i) ?_
  by_cases hE : ω ∈ twoPointCanonicalRareEvent i
  · rw [twoPointBaseReward_of_mem hE]; exact Nat.cast_nonneg N_nat
  · rw [twoPointBaseReward_of_notMem hE]; exact hy0

private theorem infTwoPointReward_le_pow {g : ℝ} (hg0 : 0 ≤ g) (N_nat : ℕ) {y : ℝ}
    (hyN : y ≤ (N_nat : ℝ)) (i : ℕ) (ω : ℕ → Bool × ℝ) :
    infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y) i ω ≤
      g ^ i * (N_nat : ℝ) := by
  rw [infDecayedReward_def]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hg0 i)
  by_cases hE : ω ∈ twoPointCanonicalRareEvent i
  · rw [twoPointBaseReward_of_mem hE]
  · rw [twoPointBaseReward_of_notMem hE]; exact hyN

private theorem infTwoPointReward_le_N {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (N_nat : ℕ) {y : ℝ}
    (hyN : y ≤ (N_nat : ℝ)) (i : ℕ) (ω : ℕ → Bool × ℝ) :
    infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y) i ω ≤
      (N_nat : ℝ) :=
  (infTwoPointReward_le_pow hg0 N_nat hyN i ω).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg N_nat) (pow_le_one₀ hg0 hg1.le))

/-! ### Truncated stopping-time DP domination and dominated convergence -/

/-- Any finite-horizon truncation `truncInfStoppingTime τ T` of a stopping time `τ : Ω → ℕ∞` is a
stopping time with respect to the same filtration `ℱ`. -/
theorem isStoppingTime_truncInfStoppingTime {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m) (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ) (T : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (truncInfStoppingTime τ T ω : ℕ∞)) := by
  intro i
  change MeasurableSet[ℱ i] {ω : Ω | (truncInfStoppingTime τ T ω : ℕ∞) ≤ (i : WithTop ℕ)}
  by_cases hTi : T ≤ i
  · have huniv :
        {ω : Ω | (truncInfStoppingTime τ T ω : ℕ∞) ≤ (i : WithTop ℕ)} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact WithTop.coe_le_coe.mpr ((truncInfStoppingTime_le τ T ω).trans hTi)
    rw [huniv]
    exact MeasurableSet.univ
  · have heq : {ω : Ω | (truncInfStoppingTime τ T ω : ℕ∞) ≤ (i : WithTop ℕ)} =
        {ω : Ω | τ ω ≤ (i : WithTop ℕ)} := by
      ext ω
      simp only [mem_ofPred_eq]
      cases hτω : τ ω with
      | top =>
        rw [truncInfStoppingTime_top τ T ω hτω]
        constructor
        · intro h
          have : T ≤ i := WithTop.coe_le_coe.mp h
          exact absurd this hTi
        · intro h
          exact absurd h (not_le_of_gt (WithTop.coe_lt_top i))
      | coe k =>
        rw [truncInfStoppingTime_coe τ T ω k hτω]
        constructor
        · intro h
          have hmin : min k T ≤ i := WithTop.coe_le_coe.mp h
          exact WithTop.coe_le_coe.mpr ((min_le_iff.mp hmin).resolve_right hTi)
        · intro h
          have hk : k ≤ i := WithTop.coe_le_coe.mp h
          exact WithTop.coe_le_coe.mpr (min_le_of_left_le hk)
    rw [heq]
    exact hτ i

/-- Supermartingale DP domination for the finite-horizon truncation `truncInfStoppingTime τ T` of
an arbitrary natural-filtration stopping time `τ : Ω → ℕ∞`. -/
theorem expectedStoppedReward_truncInfStoppingTime_le_dpBellmanValue {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ i, StronglyMeasurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hInt : ∀ i, Integrable (X i) μ) (τ : Ω → ℕ∞)
    (hτ : IsStoppingTime (Filtration.natural X hX_meas) τ) (T : ℕ) :
    expectedStoppedReward μ X (T + 1) (truncInfStoppingTime τ T) ≤
      dpBellmanValue μ X (T + 1) 0 :=
  expectedStoppedReward_le_dpBellmanValue μ X (T + 1) (truncInfStoppingTime τ T)
    hX_meas hX_indep (fun i _ ↦ hInt i)
    (isStoppingTime_truncInfStoppingTime (Filtration.natural X hX_meas) τ hτ T)

/-- Dominated convergence for truncated stopping-time expected rewards: if stage rewards are
uniformly bounded by `C` and tend to `0` almost surely, then `expectedStoppedReward μ X (T + 1)
(truncInfStoppingTime τ T)` converges to `expectedInfStoppedReward μ X τ`. -/
theorem tendsto_expectedStoppedReward_truncInfStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ i, StronglyMeasurable (X i)) {C : ℝ} (hX_bound : ∀ i ω, ‖X i ω‖ ≤ C)
    (hX_lim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) atTop (𝓝 0))
    (τ : Ω → ℕ∞) (hτ : IsStoppingTime (Filtration.natural X hX_meas) τ) :
    Tendsto (fun T ↦ expectedStoppedReward μ X (T + 1) (truncInfStoppingTime τ T))
      atTop (𝓝 (expectedInfStoppedReward μ X τ)) := by
  let F : ℕ → Ω → ℝ := fun T ↦ stoppedRewardAt X (T + 1) (truncInfStoppingTime τ T)
  have hF_meas : ∀ T, AEStronglyMeasurable (F T) μ := fun T ↦ by
    have hσ := isStoppingTime_truncInfStoppingTime (Filtration.natural X hX_meas) τ hτ T
    have hpt : F T = ∑ i ∈ Finset.range (T + 1),
        ({ω' : Ω | truncInfStoppingTime τ T ω' = i}.indicator (X i)) := by
      ext ω
      rw [Finset.sum_apply]
      exact stoppedRewardAt_eq_sum_indicator X (T + 1) (truncInfStoppingTime τ T) ω
    rw [hpt]
    refine (Finset.stronglyMeasurable_sum (Finset.range (T + 1)) fun i _ ↦ ?_).aestronglyMeasurable
    have hset : {ω' : Ω | truncInfStoppingTime τ T ω' = i} =
        {ω' : Ω | (truncInfStoppingTime τ T ω' : ℕ∞) = (i : ℕ∞)} := by
      ext ω'; simp
    have hmeas_eq : MeasurableSet {ω' : Ω | truncInfStoppingTime τ T ω' = i} := by
      rw [hset]
      exact (Filtration.natural X hX_meas).le i _ (hσ.measurableSet_eq_of_countable i)
    exact (hX_meas i).indicator hmeas_eq
  have hF_bound : ∀ T, ∀ᵐ ω ∂μ, ‖F T ω‖ ≤ C := fun T ↦ Eventually.of_forall fun ω ↦ by
    dsimp only [F]
    simp only [stoppedRewardAt_def, Nat.lt_succ_of_le (truncInfStoppingTime_le τ T ω), ↓reduceIte]
    exact hX_bound _ ω
  have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun T ↦ F T ω) atTop (𝓝 (infStoppedReward X τ ω)) := by
    filter_upwards [hX_lim] with ω hω
    cases hτω : τ ω with
    | top =>
      rw [infStoppedReward_top X τ ω hτω]
      have hFeq : ∀ T, F T ω = X T ω := fun T ↦ by
        dsimp only [F]
        simp only [stoppedRewardAt_def, truncInfStoppingTime_top τ T ω hτω,
          Nat.lt_succ_self, ↓reduceIte]
      simpa [hFeq] using hω
    | coe k =>
      rw [infStoppedReward_coe X τ ω k hτω]
      refine tendsto_atTop_of_eventually_const (i₀ := k) fun T hT ↦ ?_
      dsimp only [F]
      simp only [stoppedRewardAt_def, truncInfStoppingTime_coe τ T ω k hτω,
        Nat.min_eq_left hT, Nat.lt_succ_of_le hT, ↓reduceIte]
  simpa only [expectedStoppedReward_def, expectedInfStoppedReward_def] using
    tendsto_integral_of_dominated_convergence (fun _ ↦ C) hF_meas (integrable_const C)
      hF_bound hF_lim

/-! ### Unit-phase two-point Bellman reduction and prophet evaluation -/

/-- Tail cutoff reward from stage `i` to cutoff `K` for the infinite-horizon two-point process;
equals `infCutoffReward g N y K` at `i = 0`. -/
noncomputable def infTailCutoffReward (g N y : ℝ) (i K : ℕ) : ℝ :=
  (1 - 1 / N) ^ (K - i) * g ^ (K - 1) * y +
    ∑ s ∈ Finset.Ico i K, (1 - 1 / N) ^ (s - i) * (1 / N) * g ^ s * N

theorem infTailCutoffReward_def (g N y : ℝ) (i K : ℕ) :
    infTailCutoffReward g N y i K =
      (1 - 1 / N) ^ (K - i) * g ^ (K - 1) * y +
        ∑ s ∈ Finset.Ico i K, (1 - 1 / N) ^ (s - i) * (1 / N) * g ^ s * N := by rfl

private theorem infTailCutoffReward_zero (g N y : ℝ) (K : ℕ) :
    infTailCutoffReward g N y 0 K = infCutoffReward g N y K := by
  simp [infTailCutoffReward_def, infCutoffReward_def, Nat.Ico_zero_eq_range]

private theorem infTailCutoffReward_succ_self (g N y : ℝ) (i : ℕ) :
    infTailCutoffReward g N y i (i + 1) =
      (1 / N) * (g ^ i * N) + (1 - 1 / N) * (g ^ i * y) := by
  rw [infTailCutoffReward_def, Nat.Ico_succ_singleton]
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Finset.sum_singleton, Nat.sub_self,
    pow_zero, pow_one, one_mul]
  ring

private theorem infTailCutoffReward_eq_succ (g N y : ℝ) {i K : ℕ} (hK : i + 1 < K) :
    infTailCutoffReward g N y i K =
      (1 / N) * (g ^ i * N) + (1 - 1 / N) * infTailCutoffReward g N y (i + 1) K := by
  have hsum := Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_of_succ_lt hK)
    (fun s ↦ (1 - 1 / N) ^ (s - i) * (1 / N) * g ^ s * N)
  have hshift :
      ∑ s ∈ Finset.Ico (i + 1) K, (1 - 1 / N) ^ (s - i) * (1 / N) * g ^ s * N =
        (1 - 1 / N) *
          ∑ s ∈ Finset.Ico (i + 1) K, (1 - 1 / N) ^ (s - (i + 1)) * (1 / N) * g ^ s * N := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have his : i + 1 ≤ s := (Finset.mem_Ico.mp hs).1
    rw [show s - i = (s - (i + 1)) + 1 by omega, pow_succ']
    ring
  rw [infTailCutoffReward_def, infTailCutoffReward_def, hsum, hshift,
    show K - i = (K - (i + 1)) + 1 by omega, pow_succ']
  simp only [Nat.sub_self, pow_zero, one_mul]
  ring

private theorem dpBellmanValue_infTwoPoint_succ_le {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {N_nat : ℕ} (hN : 1 < N_nat) {y : ℝ} (_hy0 : 0 ≤ y) (hyN : y ≤ (N_nat : ℝ)) (T i : ℕ) :
    dpBellmanValue (twoPointUniformMeasure (1 / (N_nat : ℝ)))
      (infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y))
      (T + 1) (i + 1) ≤ g ^ i * (N_nat : ℝ) := by
  have hprob : IsProbabilityMeasure (twoPointUniformMeasure (1 / (N_nat : ℝ))) :=
    isProbabilityMeasure_twoPointUniformMeasure (by positivity) (inv_natCast_le_one hN)
  refine dpBellmanValue_le_const _ (mul_nonneg (pow_nonneg hg0 i) (Nat.cast_nonneg N_nat)) ?_
  intro j hij _
  refine Eventually.of_forall fun ω ↦ ?_
  exact (infTwoPointReward_le_pow hg0 N_nat hyN j ω).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg0 hg1.le (Nat.le_of_succ_le hij))
      (Nat.cast_nonneg N_nat))

private theorem dpBellmanValue_infTwoPoint_step {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {N_nat : ℕ} (hN : 1 < N_nat) {y : ℝ} (hy0 : 0 ≤ y) (hyN : y ≤ (N_nat : ℝ)) {T i : ℕ}
    (hi : i ≤ T) :
    let μ := twoPointUniformMeasure (1 / (N_nat : ℝ))
    let X := infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y)
    dpBellmanValue μ X (T + 1) i =
      (1 / (N_nat : ℝ)) * (g ^ i * (N_nat : ℝ)) +
        (1 - 1 / (N_nat : ℝ)) * max (g ^ i * y) (dpBellmanValue μ X (T + 1) (i + 1)) := by
  intro μ X
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_twoPointUniformMeasure (by positivity) (inv_natCast_le_one hN)
  have hstep1 := dpBellmanValue_infTwoPoint_succ_le hg0 hg1 hN hy0 hyN T i
  have hX_eq : ∀ ω, max (X i ω) (dpBellmanValue μ X (T + 1) (i + 1)) =
      (fun z ↦ max (g ^ i * z) (dpBellmanValue μ X (T + 1) (i + 1)))
        (twoPointBaseReward twoPointCanonicalRareEvent N_nat y i ω) := fun ω ↦ by
    dsimp only [X]; rw [infDecayedReward_def]
  rw [dpBellmanValue_of_lt μ X (Nat.lt_succ_of_le hi)]
  simp_rw [hX_eq]
  rw [integral_comp_twoPointBaseReward μ
      (fun z ↦ max (g ^ i * z) (dpBellmanValue μ X (T + 1) (i + 1))) N_nat y
      (measurableSet_twoPointCanonicalRareEvent i),
    measureReal_twoPointCanonicalRareEvent (by positivity) (inv_natCast_le_one hN) i,
    max_eq_left hstep1]

private theorem dpBellmanValue_infTwoPoint_tail_reduction {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {N_nat : ℕ} (hN : 1 < N_nat) {y : ℝ} (hy0 : 0 ≤ y) (hyN : y ≤ (N_nat : ℝ)) (T : ℕ) :
    ∀ d i, i + d = T →
      let μ := twoPointUniformMeasure (1 / (N_nat : ℝ))
      let X := infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y)
      ∃ K, i + 1 ≤ K ∧ K ≤ T + 1 ∧
        dpBellmanValue μ X (T + 1) i = infTailCutoffReward g (N_nat : ℝ) y i K := by
  intro d
  induction d with
  | zero =>
    intro i hi μ X
    obtain rfl : T = i := by omega
    have hstep := dpBellmanValue_infTwoPoint_step hg0 hg1 hN hy0 hyN (T := T) (i := T) le_rfl
    dsimp only at hstep
    rw [dpBellmanValue_self, max_eq_left (mul_nonneg (pow_nonneg hg0 T) hy0),
      ← infTailCutoffReward_succ_self g (N_nat : ℝ) y T] at hstep
    exact ⟨T + 1, le_rfl, le_rfl, hstep⟩
  | succ d ih =>
    intro i hi μ X
    obtain ⟨K, hK1, hKT, hVK⟩ := ih (i + 1) (by omega)
    have hstep :=
      dpBellmanValue_infTwoPoint_step hg0 hg1 hN hy0 hyN (T := T) (i := i) (by omega)
    dsimp only at hstep
    rcases le_total (dpBellmanValue μ X (T + 1) (i + 1)) (g ^ i * y) with hle | hge
    · rw [max_eq_left hle, ← infTailCutoffReward_succ_self g (N_nat : ℝ) y i] at hstep
      exact ⟨i + 1, le_rfl, by omega, hstep⟩
    · rw [max_eq_right hge, hVK, ← infTailCutoffReward_eq_succ g (N_nat : ℝ) y (by omega)] at hstep
      exact ⟨K, by omega, hKT, hstep⟩

/-- For every natural-filtration stopping time `τ` on the infinite-horizon two-point instance
($N_{\mathrm{nat}} > 1$, $0 \le g < 1$, $0 \le y \le N_{\mathrm{nat}}$), the expected stopped
reward is bounded above by the endpoint maximum
$\max(\mathrm{infCutoffReward}\ g\ N\ y\ 1,\ \mathrm{infLimitCutoffReward}\ g\ N)$. -/
theorem expectedInfStoppedReward_infTwoPoint_le {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {N_nat : ℕ} (hN : 1 < N_nat) {y : ℝ} (hy0 : 0 ≤ y) (hyN : y ≤ (N_nat : ℝ))
    (hX_meas : ∀ i, StronglyMeasurable
      (infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y) i))
    (τ : (ℕ → Bool × ℝ) → ℕ∞)
    (hτ : IsStoppingTime (Filtration.natural
      (infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y)) hX_meas) τ) :
    expectedInfStoppedReward (twoPointUniformMeasure (1 / (N_nat : ℝ)))
        (infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y)) τ ≤
      max (infCutoffReward g (N_nat : ℝ) y 1) (infLimitCutoffReward g (N_nat : ℝ)) := by
  set μ := twoPointUniformMeasure (1 / (N_nat : ℝ))
  set X := infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_twoPointUniformMeasure (by positivity) (inv_natCast_le_one hN)
  have hIndep : ProbabilityTheory.iIndepFun X μ := iIndepFun_infTwoPointReward g hN y
  have hInt : ∀ i, Integrable (X i) μ := fun i ↦ by
    have heq : X i = fun ω ↦ g ^ i * twoPointBaseReward twoPointCanonicalRareEvent N_nat y i ω := by
      ext ω; exact infDecayedReward_def _ _ i ω
    rw [heq]
    exact integrable_comp_twoPointBaseReward μ (fun z ↦ g ^ i * z) N_nat y
      (measurableSet_twoPointCanonicalRareEvent i)
  have hbound : ∀ i ω, ‖X i ω‖ ≤ (N_nat : ℝ) := fun i ω ↦ by
    rw [Real.norm_of_nonneg (infTwoPointReward_nonneg hg0 N_nat hy0 i ω)]
    exact infTwoPointReward_le_N hg0 hg1 N_nat hyN i ω
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) atTop (𝓝 0) := Eventually.of_forall fun ω ↦ by
    have hpow : Tendsto (fun i : ℕ ↦ g ^ i * (N_nat : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg1).mul_const (N_nat : ℝ)
    refine squeeze_zero (fun i ↦ infTwoPointReward_nonneg hg0 N_nat hy0 i ω)
      (fun i ↦ infTwoPointReward_le_pow hg0 N_nat hyN i ω) hpow
  have htend := tendsto_expectedStoppedReward_truncInfStoppingTime μ X hX_meas hbound hlim τ hτ
  have hN1 : (1 : ℝ) < (N_nat : ℝ) := by exact_mod_cast hN
  refine le_of_tendsto htend (Eventually.of_forall fun T ↦ ?_)
  obtain ⟨K, hK1, _, hVK⟩ :=
    dpBellmanValue_infTwoPoint_tail_reduction hg0 hg1 hN hy0 hyN T T 0 (Nat.zero_add T)
  rw [infTailCutoffReward_zero] at hVK
  exact (expectedStoppedReward_truncInfStoppingTime_le_dpBellmanValue μ X hX_meas hIndep hInt τ
    hτ T).trans (hVK ▸ infCutoffReward_le_max_one_limit hg0 hg1 hN1 hK1)

/-- Exact evaluation of `expectedInfProphetSup` on the infinite-horizon two-point process
(`proof_S=n.tex`, Eq. (151)). -/
theorem expectedInfProphetSup_infTwoPoint {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {N_nat : ℕ} (hN : 1 < N_nat) {y : ℝ} (hy0 : 0 ≤ y) (hyN : y ≤ (N_nat : ℝ)) :
    expectedInfProphetSup (twoPointUniformMeasure (1 / (N_nat : ℝ)))
        (infDecayedReward g (twoPointBaseReward twoPointCanonicalRareEvent N_nat y)) =
      infTwoPointProphet g (N_nat : ℝ) y := by
  set N : ℝ := (N_nat : ℝ)
  set μ := twoPointUniformMeasure (1 / N)
  set E := twoPointCanonicalRareEvent
  set X := infDecayedReward g (twoPointBaseReward E N_nat y)
  set τ_rare := infFirstAcceptTime E
  have hq0 : 0 ≤ 1 / N := by positivity
  have hq1 : 1 / N ≤ 1 := inv_natCast_le_one hN
  have hN1 : (1 : ℝ) < N := by dsimp only [N]; exact_mod_cast hN
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointUniformMeasure hq0 hq1
  have hr_lt1 : 1 - 1 / N < 1 := sub_lt_self 1 (by positivity)
  have hr0 : 0 ≤ 1 - 1 / N := sub_nonneg.mpr hq1
  have hIndep : ProbabilityTheory.iIndep (fun i ↦ MeasurableSpace.generateFrom {E i}) μ := by
    rw [← ProbabilityTheory.iIndepSet_iff_iIndep]
    exact iIndepSet_twoPointCanonicalRareEvent hq0 hq1
  have hmeas_E : ∀ i, MeasurableSet (E i) := measurableSet_twoPointCanonicalRareEvent
  have hprob_E : ∀ i, μ.real (E i) = 1 / N := measureReal_twoPointCanonicalRareEvent hq0 hq1
  have hnull_top : μ {ω | τ_rare ω = ⊤} = 0 := by
    have hle_pow : ∀ k : ℕ, (μ {ω | τ_rare ω = ⊤}).toReal ≤ (1 - 1 / N) ^ k := fun k ↦ by
      have hsub : {ω | τ_rare ω = ⊤} ⊆ ⋂ j ∈ Finset.range k, (E j)ᶜ := fun ω hω ↦ by
        rw [mem_iInter₂]
        intro j _
        exact (infFirstAcceptTime_eq_top_iff E ω).mp (mem_ofPred.mp hω) j
      have hprod : μ.real (⋂ j ∈ Finset.range k, (E j)ᶜ) = (1 - 1 / N) ^ k := by
        rw [iIndep_measureReal_biInter_compl μ hIndep k
            (fun j _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E j)))
            (fun j _ ↦ hmeas_E j),
          Finset.prod_congr rfl (fun j _ ↦ by rw [hprob_E j]), Finset.prod_const,
          Finset.card_range]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_eq hprod
    have hlim : Tendsto (fun k : ℕ ↦ (1 - 1 / N) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr_lt1
    have h0 : (μ {ω | τ_rare ω = ⊤}).toReal = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle_pow) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
  have hsup_coe : ∀ s : ℕ, ∀ ω, τ_rare ω = (s : ℕ∞) →
      infProphetSup X ω = max y (g ^ s * N) := fun s ω hs ↦ by
    obtain ⟨hsE, hbefore⟩ := (infFirstAcceptTime_eq_coe_iff E s ω).mp hs
    have hle : ∀ i : ℕ, X i ω ≤ max y (g ^ s * N) := fun i ↦ by
      by_cases hi : i < s
      · dsimp only [X]
        rw [infDecayedReward_def, twoPointBaseReward_of_notMem (hbefore i hi)]
        exact le_max_of_le_left (mul_le_of_le_one_left hy0 (pow_le_one₀ hg0 hg1.le))
      · have his : s ≤ i := Nat.le_of_not_lt hi
        exact (infTwoPointReward_le_pow hg0 N_nat hyN i ω).trans
          (le_max_of_le_right (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg0 hg1.le his)
            (Nat.cast_nonneg N_nat)))
    have hbdd : BddAbove (Set.range fun i ↦ X i ω) := ⟨_, Set.forall_mem_range.mpr hle⟩
    refine le_antisymm (infProphetSup_def X ω ▸ ciSup_le hle) (max_le ?_ ?_)
    · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · refine hyN.trans ?_
        have hX0 : X 0 ω = N := by
          simp [X, N, infDecayedReward_def, twoPointBaseReward_of_mem hsE]
        exact hX0 ▸ (infProphetSup_def X ω ▸ le_ciSup hbdd 0)
      · have hX0 : X 0 ω = y := by
          simp [X, infDecayedReward_def, twoPointBaseReward_of_notMem (hbefore 0 hs_pos)]
        exact hX0 ▸ (infProphetSup_def X ω ▸ le_ciSup hbdd 0)
    · have hXs : X s ω = g ^ s * N := by
        simp [X, N, infDecayedReward_def, twoPointBaseReward_of_mem hsE]
      exact hXs ▸ (infProphetSup_def X ω ▸ le_ciSup hbdd s)
  let F : ℕ → (ℕ → Bool × ℝ) → ℝ := fun s ↦
    {ω | τ_rare ω = (s : ℕ∞)}.indicator (fun _ ↦ max y (g ^ s * N))
  have hset_eq : ∀ s : ℕ,
      {ω | τ_rare ω = (s : ℕ∞)} = (⋂ j ∈ Finset.range s, (E j)ᶜ) ∩ E s := fun s ↦ by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
    exact (infFirstAcceptTime_eq_coe_iff E s ω).trans and_comm
  have hF_meas : ∀ s : ℕ, MeasurableSet {ω | τ_rare ω = (s : ℕ∞)} := fun s ↦ by
    rw [hset_eq s]
    exact (Finset.measurableSet_biInter _ fun j _ ↦ (hmeas_E j).compl).inter (hmeas_E s)
  have hF_int : ∀ s : ℕ, Integrable (F s) μ := fun s ↦ (integrable_const _).indicator (hF_meas s)
  have hF_eval : ∀ s : ℕ, (∫ ω, F s ω ∂μ) = (1 - 1 / N) ^ s * (1 / N) * max y (g ^ s * N) :=
    fun s ↦ by
      have hpr : μ.real {ω | τ_rare ω = (s : ℕ∞)} = (1 - 1 / N) ^ s * (1 / N) := by
        rw [hset_eq s, iIndep_measureReal_biInter_compl_inter μ hIndep le_rfl
            (fun j _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E j)))
            (fun j _ ↦ hmeas_E j)
            (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E s))),
          Finset.prod_congr rfl (fun j _ ↦ by rw [hprob_E j]), Finset.prod_const,
          Finset.card_range, hprob_E s]
      rw [integral_indicator_const _ (hF_meas s), smul_eq_mul, hpr]
  have hF_sum : Summable fun s : ℕ ↦ ∫ ω, ‖F s ω‖ ∂μ := by
    have hnorm : ∀ s : ℕ, (fun ω ↦ ‖F s ω‖) = F s := fun s ↦ funext fun ω ↦
      Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ le_max_of_le_left hy0) _)
    simp_rw [hnorm, hF_eval]
    exact summable_infTwoPointProphet hg0 hg1 hN1 hy0
  have hae_tsum : infProphetSup X =ᵐ[μ] fun ω ↦ ∑' s : ℕ, F s ω := by
    filter_upwards [compl_mem_ae_iff.mpr hnull_top] with ω hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hω
    rw [hsup_coe s ω hs.symm, tsum_eq_single s]
    · dsimp only [F]
      rw [Set.indicator_of_mem (show ω ∈ {ω | τ_rare ω = (s : ℕ∞)} from hs.symm)]
    · intro k hks
      dsimp only [F]
      exact Set.indicator_of_notMem (fun h ↦ hks (Nat.cast_injective (hs.trans h).symm)) _
  rw [expectedInfProphetSup_def, integral_congr_ae hae_tsum,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, infTwoPointProphet_def]
  exact tsum_congr hF_eval

/-! ### Theorem 8 and discontinuous breakdown corollary -/

/-- Theorem 8: for every continuous decay factor $\widetilde{\gamma} \in
[0, 1)$ and every $\varepsilon > 0$, there exists an explicit two-point instance $N_{\mathrm{nat}}
> 1$ on `twoPointUniformMeasure (1 / N_nat)` with $y^\star < N_{\mathrm{nat}}$ such that
$\mathbb{E}[\mathrm{OPT}_\infty] > 0$ and every natural-filtration stopping time
$\tau : \Omega \to \mathbb{N}_\infty$ satisfies $\mathrm{CR}_\infty(\tau) \le
\frac{1}{1 + \widetilde{\gamma}} + \varepsilon$. -/
theorem thm_continuous_decay_upper {g ε : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hε : 0 < ε) :
    ∃ N_nat : ℕ, 1 < N_nat ∧ infWorstCaseY g < (N_nat : ℝ) ∧
      let N : ℝ := (N_nat : ℝ)
      let μ := twoPointUniformMeasure (1 / N)
      let X := infDecayedReward g
        (twoPointBaseReward twoPointCanonicalRareEvent N_nat (infWorstCaseY g))
      0 < expectedInfProphetSup μ X ∧
        ∀ (hX_meas : ∀ i, StronglyMeasurable (X i)) (τ : (ℕ → Bool × ℝ) → ℕ∞),
          IsStoppingTime (Filtration.natural X hX_meas) τ →
          infCompetitiveRatio μ X τ ≤ infThresholdBound g + ε := by
  have hlim : Tendsto
      (fun N_nat : ℕ ↦
        max (infCutoffReward g (N_nat : ℝ) (infWorstCaseY g) 1)
            (infLimitCutoffReward g (N_nat : ℝ)) /
          infTwoPointProphet g (N_nat : ℝ) (infWorstCaseY g))
      atTop (𝓝 (infThresholdBound g)) :=
    (tendsto_max_infCutoffReward_div_infTwoPointProphet_infWorstCaseY hg0 hg1).comp
      tendsto_natCast_atTop_atTop
  have hev := (tendsto_order.mp hlim).2 (infThresholdBound g + ε) (lt_add_of_pos_right _ hε)
  have hall : ∀ᶠ N_nat : ℕ in atTop, 1 < N_nat ∧ infWorstCaseY g < (N_nat : ℝ) ∧
      max (infCutoffReward g (N_nat : ℝ) (infWorstCaseY g) 1)
          (infLimitCutoffReward g (N_nat : ℝ)) /
        infTwoPointProphet g (N_nat : ℝ) (infWorstCaseY g) < infThresholdBound g + ε := by
    filter_upwards [eventually_gt_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (infWorstCaseY g), hev]
      with N_nat hN1 hNy hcr
    exact ⟨hN1, hNy, hcr⟩
  rcases hall.exists with ⟨N_nat, hN1, hNy, hcr⟩
  have hN1_r : (1 : ℝ) < (N_nat : ℝ) := by exact_mod_cast hN1
  have hy0 : 0 ≤ infWorstCaseY g := infWorstCaseY_nonneg hg0 hg1
  have hopt_eq : expectedInfProphetSup (twoPointUniformMeasure (1 / (N_nat : ℝ)))
      (infDecayedReward g
        (twoPointBaseReward twoPointCanonicalRareEvent N_nat (infWorstCaseY g))) =
      infTwoPointProphet g (N_nat : ℝ) (infWorstCaseY g) :=
    expectedInfProphetSup_infTwoPoint hg0 hg1 hN1 hy0 hNy.le
  have hopt_pos : 0 < infTwoPointProphet g (N_nat : ℝ) (infWorstCaseY g) :=
    infTwoPointProphet_pos hg0 hg1 hN1_r hy0
  refine ⟨N_nat, hN1, hNy, hopt_eq ▸ hopt_pos, fun hX_meas τ hτ ↦ ?_⟩
  rw [infCompetitiveRatio_def, hopt_eq]
  have hrew := expectedInfStoppedReward_infTwoPoint_le hg0 hg1 hN1 hy0 hNy.le hX_meas τ hτ
  exact le_trans (div_le_div_of_nonneg_right hrew hopt_pos.le) hcr.le

/-- Discontinuous stationarity-boundary breakdown corollary: for any sequences
$\widetilde{\gamma}_m \in [0, 1)$ with $\widetilde{\gamma}_m \to 1$ and $\varepsilon_m > 0$ with
$\varepsilon_m \to 0$, there exists a sequence of two-point instances on
`twoPointUniformMeasure (1 / N_m)` such that for every sequence of natural-filtration stopping
times $(\tau_m)$, $\mathbb{E}[\mathrm{OPT}_\infty] > 0$ and
$\limsup_{m \to \infty} \mathrm{CR}_\infty(\tau_m) \le 1 / 2$. -/
theorem thm_continuous_decay_breakdown {g_m ε_m : ℕ → ℝ}
    (hg0 : ∀ m, 0 ≤ g_m m) (hg1 : ∀ m, g_m m < 1) (hε : ∀ m, 0 < ε_m m)
    (hg_lim : Tendsto g_m atTop (𝓝 1)) (hε_lim : Tendsto ε_m atTop (𝓝 0)) :
    ∃ N_m : ℕ → ℕ,
      (∀ m, 1 < N_m m ∧ infWorstCaseY (g_m m) < (N_m m : ℝ) ∧
        0 < expectedInfProphetSup (twoPointUniformMeasure (1 / (N_m m : ℝ)))
          (infDecayedReward (g_m m)
            (twoPointBaseReward twoPointCanonicalRareEvent (N_m m) (infWorstCaseY (g_m m))))) ∧
      ∀ (τ : ℕ → (ℕ → Bool × ℝ) → ℕ∞),
        (∀ m, IsStoppingTime
          (Filtration.natural
            (infDecayedReward (g_m m)
              (twoPointBaseReward twoPointCanonicalRareEvent (N_m m) (infWorstCaseY (g_m m))))
            (stronglyMeasurable_infTwoPointReward (g_m m) (N_m m) (infWorstCaseY (g_m m))))
          (τ m)) →
        Filter.limsup
          (fun m ↦ infCompetitiveRatio (twoPointUniformMeasure (1 / (N_m m : ℝ)))
            (infDecayedReward (g_m m)
              (twoPointBaseReward twoPointCanonicalRareEvent (N_m m) (infWorstCaseY (g_m m))))
            (τ m))
          atTop ≤ 1 / 2 := by
  choose N_m hN_m using fun m ↦ thm_continuous_decay_upper (hg0 m) (hg1 m) (hε m)
  refine ⟨N_m, fun m ↦ ⟨(hN_m m).1, (hN_m m).2.1, (hN_m m).2.2.1⟩, fun τ hτ ↦ ?_⟩
  have hle : ∀ m,
      infCompetitiveRatio (twoPointUniformMeasure (1 / (N_m m : ℝ)))
        (infDecayedReward (g_m m)
          (twoPointBaseReward twoPointCanonicalRareEvent (N_m m) (infWorstCaseY (g_m m))))
        (τ m) ≤
      infThresholdBound (g_m m) + ε_m m :=
    fun m ↦ (hN_m m).2.2.2 _ (τ m) (hτ m)
  have hnn : ∀ m, 0 ≤
      infCompetitiveRatio (twoPointUniformMeasure (1 / (N_m m : ℝ)))
        (infDecayedReward (g_m m)
          (twoPointBaseReward twoPointCanonicalRareEvent (N_m m) (infWorstCaseY (g_m m))))
        (τ m) := fun m ↦ by
    rw [infCompetitiveRatio_def, expectedInfStoppedReward_def]
    refine div_nonneg (integral_nonneg fun ω ↦ ?_) (hN_m m).2.2.1.le
    cases hτω : τ m ω with
    | top => rw [infStoppedReward_top _ _ _ hτω]; rfl
    | coe k =>
      rw [infStoppedReward_coe _ _ _ k hτω]
      exact infTwoPointReward_nonneg (hg0 m) (N_m m)
        (infWorstCaseY_nonneg (hg0 m) (hg1 m)) k ω
  have htend := tendsto_infThresholdBound_add_at_one hg_lim hε_lim
  have hcobdd :=
    (isBoundedUnder_of_eventually_ge (f := (atTop : Filter ℕ))
      (Eventually.of_forall hnn)).isCoboundedUnder_le
  rw [← htend.limsup_eq]
  exact Filter.limsup_le_limsup (Eventually.of_forall hle) hcobdd htend.isBoundedUnder_le

end Papers.arxiv_2606_30118
