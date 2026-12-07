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

public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2606_30118.InfiniteLower
public import Papers.arxiv_2606_30118.TwoPointUniform

/-!
# Classical Infinite-Horizon Prophet Inequalities (Stationary and Non-Identical)

Formalization of the classical infinite-horizon benchmarks of `arXiv:2606.30118v2` (Appendix A.8,
`classical_continuous_decay.tex`, Propositions 17 and 18):

1. **Analytic threshold & non-identical series identities**:
   `stationaryThresholdStopProb`, `stationaryThresholdExpectedReward`,
   `one_sub_eps_le_stationaryThreshold_competitiveRatio`, `nonIdenticalProphetExpected`,
   `nonIdenticalStoppedExpected`, `nonIdentical_competitiveRatio_le`,
   `tendsto_nonIdenticalUpperBound`.
2. **Proposition 17**: for any i.i.d. nonnegative bounded-essSup
   sequence $(X_i)_{i \in \mathbb{N}}$ with $\mathrm{ess\,sup}\, X_0 > 0$, the stationary
   threshold stopping rule $\tau_\varepsilon = \inf\{i : X_i > (1 - \varepsilon)\mathrm{ess\,sup}\,
   X_0\}$ is a natural-filtration stopping time achieving $\mathrm{CR}_\infty(\tau_\varepsilon)
   \ge 1 - \varepsilon$.
3. **Proposition 18**: for any $\varepsilon \in (0, 1)$,
   the independent non-identical process `nonIdenticalProcess ε (twoPointCanonicalRareEvent 1)` on
   `twoPointUniformMeasure ε` satisfies $\mathrm{CR}_\infty(\tau) \le \frac{1}{2 - \varepsilon}$
   for every natural-filtration stopping time $\tau$.

## Main declarations

- `Papers.arxiv_2606_30118.stationaryThresholdStopProb`,
  `Papers.arxiv_2606_30118.stationaryThresholdExpectedReward`,
  `Papers.arxiv_2606_30118.nonIdenticalProphetExpected`,
  `Papers.arxiv_2606_30118.nonIdenticalStoppedExpected`.
- `Papers.arxiv_2606_30118.one_sub_eps_le_stationaryThreshold_competitiveRatio`,
  `Papers.arxiv_2606_30118.nonIdentical_competitiveRatio_le`,
  `Papers.arxiv_2606_30118.tendsto_nonIdenticalUpperBound`.
- `Papers.arxiv_2606_30118.expectedInfProphetSup_eq_essSup_of_iid`,
  `Papers.arxiv_2606_30118.prop_iid_infty_eps`,
  `Papers.arxiv_2606_30118.infCompetitiveRatio_le_one_of_iid`,
  `Papers.arxiv_2606_30118.sSup_infCompetitiveRatio_eq_one_of_iid`,
  `Papers.arxiv_2606_30118.prop_nonidentical_infty_half`,
  `Papers.arxiv_2606_30118.limsup_nonidentical_infty_half`.

## Source correspondence

- `classical_continuous_decay.tex` (Appendix A.8, Propositions 17 and 18); source discrepancies:
  None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2606_30118

/-! ### Analytic stationary and non-identical series identities -/

/-- Total stopping probability $\sum_{i=0}^\infty (1 - p)^i p$ of a constant-threshold stopping
rule with per-stage acceptance probability $p$ in the stationary i.i.d. infinite-horizon
setting. -/
noncomputable def stationaryThresholdStopProb (p : ℝ) : ℝ :=
  ∑' i : ℕ, (1 - p) ^ i * p

theorem stationaryThresholdStopProb_def (p : ℝ) :
    stationaryThresholdStopProb p = ∑' i : ℕ, (1 - p) ^ i * p := by rfl

/-- Expected reward $\sum_{i=0}^\infty (1 - p)^i r$ of a constant-threshold stopping rule with
per-stage acceptance probability $p$ and per-stage truncated reward moment
$r = \mathbb{E}[X_1 \mathbf{1}\{X_1 > a_\varepsilon\}]$. -/
noncomputable def stationaryThresholdExpectedReward (p r : ℝ) : ℝ :=
  ∑' i : ℕ, (1 - p) ^ i * r

theorem stationaryThresholdExpectedReward_def (p r : ℝ) :
    stationaryThresholdExpectedReward p r = ∑' i : ℕ, (1 - p) ^ i * r := by rfl

/-- For $p \in (0, 1]$, the geometric stopping-time distribution $(1 - p)^i p$ sums to $1$
(so $\tau_\varepsilon < \infty$ almost surely). -/
theorem hasSum_stationaryThresholdStopProb {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun i : ℕ ↦ (1 - p) ^ i * p) 1 := by
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h2 : 1 - p < 1 := sub_lt_self 1 hp0
  have hgeom := (hasSum_geometric_of_lt_one h1 h2).mul_right p
  have hval : (1 - (1 - p))⁻¹ * p = 1 := by
    rw [sub_sub_cancel, inv_mul_cancel₀ (ne_of_gt hp0)]
  rwa [hval] at hgeom

/-- For $p \in (0, 1]$, the total stopping probability equals $1$. -/
theorem stationaryThresholdStopProb_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    stationaryThresholdStopProb p = 1 :=
  (hasSum_stationaryThresholdStopProb hp0 hp1).tsum_eq

/-- For $p \in (0, 1]$, the stationary threshold expected reward series sums to $r / p$. -/
theorem hasSum_stationaryThresholdExpectedReward {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (r : ℝ) :
    HasSum (fun i : ℕ ↦ (1 - p) ^ i * r) (r / p) := by
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h2 : 1 - p < 1 := sub_lt_self 1 hp0
  have hgeom := (hasSum_geometric_of_lt_one h1 h2).mul_right r
  have hval : (1 - (1 - p))⁻¹ * r = r / p := by
    rw [sub_sub_cancel, div_eq_inv_mul]
  rwa [hval] at hgeom

/-- Closed-form evaluation `stationaryThresholdExpectedReward p r = r / p` for $p \in (0, 1]$. -/
theorem stationaryThresholdExpectedReward_eq_div {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (r : ℝ) :
    stationaryThresholdExpectedReward p r = r / p :=
  (hasSum_stationaryThresholdExpectedReward hp0 hp1 r).tsum_eq

/-- If the truncated reward moment satisfies $r \ge (1 - \varepsilon) M p$, then the expected
reward of the stationary threshold stopping rule is at least $(1 - \varepsilon) M$. -/
theorem stationaryThresholdExpectedReward_ge {M ε p r : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hr : (1 - ε) * M * p ≤ r) :
    (1 - ε) * M ≤ stationaryThresholdExpectedReward p r := by
  rw [stationaryThresholdExpectedReward_eq_div hp0 hp1, le_div_iff₀ hp0]
  exact hr

/-- Stationary i.i.d. infinite-horizon attainability up to $\varepsilon$: for any distribution with
essential supremum $M > 0$ and threshold $a_\varepsilon = (1 - \varepsilon) M$ having tail
probability $p \in (0, 1]$ and truncated moment $r \ge (1 - \varepsilon) M p$, the threshold
stopping rule achieves competitive ratio at least $1 - \varepsilon$. -/
theorem one_sub_eps_le_stationaryThreshold_competitiveRatio {M ε p r : ℝ} (hM : 0 < M)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : (1 - ε) * M * p ≤ r) :
    1 - ε ≤ stationaryThresholdExpectedReward p r / M := by
  rw [le_div_iff₀ hM]
  exact stationaryThresholdExpectedReward_ge hp0 hp1 hr

/-- Expected prophet maximum $(1 - \varepsilon) \cdot 1 + \varepsilon \cdot (1 / \varepsilon)$ on
the two-stage non-identically distributed infinite-horizon hard instance ($X_0 = 1$ a.s.,
$X_1 = 1 / \varepsilon$ with probability $\varepsilon$ and $0$ with probability $1 - \varepsilon$,
$X_i = 0$ for $i \ge 2$). -/
noncomputable def nonIdenticalProphetExpected (ε : ℝ) : ℝ :=
  (1 - ε) * 1 + ε * (1 / ε)

theorem nonIdenticalProphetExpected_def (ε : ℝ) :
    nonIdenticalProphetExpected ε = (1 - ε) * 1 + ε * (1 / ε) := by rfl

/-- For $\varepsilon \ne 0$, the prophet benchmark on the non-identical instance equals
$2 - \varepsilon$. -/
theorem nonIdenticalProphetExpected_eq {ε : ℝ} (hε : ε ≠ 0) :
    nonIdenticalProphetExpected ε = 2 - ε := by
  rw [nonIdenticalProphetExpected_def, mul_one_div_cancel hε]
  ring

/-- For $\varepsilon < 2$ and $\varepsilon \ne 0$, the prophet benchmark on the non-identical
instance is strictly positive. -/
theorem nonIdenticalProphetExpected_pos {ε : ℝ} (hε0 : ε ≠ 0) (hε2 : ε < 2) :
    0 < nonIdenticalProphetExpected ε := by
  rw [nonIdenticalProphetExpected_eq hε0]
  linarith

/-- Expected reward $p_0 \cdot 1 + p_1 \cdot (\varepsilon \cdot (1 / \varepsilon))$ of a stopping
rule with stage stopping probabilities $p : \mathbb{N} \to \mathbb{R}$ on the non-identical
hard instance. -/
noncomputable def nonIdenticalStoppedExpected (ε : ℝ) (p : ℕ → ℝ) : ℝ :=
  p 0 * 1 + p 1 * (ε * (1 / ε))

theorem nonIdenticalStoppedExpected_def (ε : ℝ) (p : ℕ → ℝ) :
    nonIdenticalStoppedExpected ε p = p 0 * 1 + p 1 * (ε * (1 / ε)) := by rfl

/-- For $\varepsilon \ne 0$, the expected reward of a stopping rule with stage stopping
probabilities $p$ on the non-identical instance simplifies to $p_0 + p_1$. -/
theorem nonIdenticalStoppedExpected_eq_add {ε : ℝ} (hε : ε ≠ 0) (p : ℕ → ℝ) :
    nonIdenticalStoppedExpected ε p = p 0 + p 1 := by
  rw [nonIdenticalStoppedExpected_def, mul_one_div_cancel hε]
  ring

/-- For any stage stopping probability distribution $p : \mathbb{N} \to \mathbb{R}$ with $p_i \ge 0$
and $\sum_{i=0}^\infty p_i \le 1$, the first two stage stopping probabilities satisfy
$p_0 + p_1 \le 1$. -/
theorem add_first_two_le_one_of_tsum_le_one {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : Summable p)
    (htotal : ∑' i : ℕ, p i ≤ 1) :
    p 0 + p 1 ≤ 1 := by
  have h2 : ∑ i ∈ Finset.range 2, p i ≤ ∑' i : ℕ, p i :=
    hsum.sum_le_tsum (Finset.range 2) (fun i _ ↦ hp i)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  exact le_trans h2 htotal

/-- On the non-identical hard instance ($\varepsilon \ne 0$), every stopping rule with stage
stopping probabilities $p_i \ge 0$ and $\sum_{i=0}^\infty p_i \le 1$ collects expected reward at
most $1$. -/
theorem nonIdenticalStoppedExpected_le_one {ε : ℝ} (hε : ε ≠ 0) {p : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (htotal : ∑' i : ℕ, p i ≤ 1) :
    nonIdenticalStoppedExpected ε p ≤ 1 := by
  rw [nonIdenticalStoppedExpected_eq_add hε]
  exact add_first_two_le_one_of_tsum_le_one hp hsum htotal

/-- Analytic classical infinite-horizon non-identical upper bound for stage stopping
probabilities $p_i \ge 0$ with $\sum_{i=0}^\infty p_i \le 1$. -/
theorem nonIdentical_competitiveRatio_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (htotal : ∑' i : ℕ, p i ≤ 1) :
    nonIdenticalStoppedExpected ε p / nonIdenticalProphetExpected ε ≤ 1 / (2 - ε) := by
  have hne : ε ≠ 0 := ne_of_gt hε0
  rw [nonIdenticalProphetExpected_eq hne]
  refine div_le_div_of_nonneg_right (nonIdenticalStoppedExpected_le_one hne hp hsum htotal) ?_
  linarith

/-- Expanded-form competitive-ratio upper bound on the non-identical infinite-horizon hard instance
for stage stopping probabilities $p_i \ge 0$ and $\sum_{i=0}^\infty p_i \le 1$. -/
theorem nonIdentical_competitiveRatio_le' {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {p : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (htotal : ∑' i : ℕ, p i ≤ 1) :
    (p 0 * 1 + p 1 * (ε * (1 / ε))) / nonIdenticalProphetExpected ε ≤ 1 / (2 - ε) :=
  nonIdentical_competitiveRatio_le hε0 hε1 hp hsum htotal

/-- As $\varepsilon \to 0^+$, the non-identical infinite-horizon competitive-ratio upper bound
$\frac{1}{2 - \varepsilon}$ converges to $1 / 2$. -/
theorem tendsto_nonIdenticalUpperBound :
    Tendsto (fun ε : ℝ ↦ 1 / (2 - ε)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ 1 / (2 - ε)) 0 := by
    refine ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id) ?_
    norm_num
  have hlim : Tendsto (fun ε : ℝ ↦ 1 / (2 - ε)) (𝓝 0) (𝓝 (1 / 2)) := by
    simpa using hcont.tendsto
  exact hlim.mono_left nhdsWithin_le_nhds

/-! ### Proposition 17: Stationary i.i.d. infinite-horizon attainability -/

private theorem measure_iInter_compl_gt_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_meas : ∀ i, Measurable (X i)) {b : ℝ} (hb : 0 < μ.real {ω | b < X 0 ω}) :
    μ (⋂ i : ℕ, ({ω | b < X i ω})ᶜ) = 0 := by
  set p : ℝ := μ.real {ω | b < X 0 ω}
  have hp1 : p ≤ 1 := measureReal_le_one
  have hp_eq : ∀ i, μ.real {ω | b < X i ω} = p := fun i ↦
    congrArg ENNReal.toReal ((hX_ident i).measure_mem_eq measurableSet_Ioi)
  have hle_pow : ∀ k : ℕ, (μ (⋂ i : ℕ, ({ω | b < X i ω})ᶜ)).toReal ≤ (1 - p) ^ k := fun k ↦ by
    have hsub : (⋂ i : ℕ, ({ω | b < X i ω})ᶜ) ⊆
        ⋂ i ∈ Finset.range k, X i ⁻¹' (Ioi b)ᶜ := by
      intro ω hω
      simp only [mem_iInter, mem_preimage, mem_compl_iff, mem_Ioi] at hω ⊢
      exact fun i _ ↦ hω i
    have hmeas_prod : μ (⋂ i ∈ Finset.range k, X i ⁻¹' (Ioi b)ᶜ) =
        ENNReal.ofReal ((1 - p) ^ k) := by
      rw [hX_indep.measure_inter_preimage_eq_mul (Finset.range k) (sets := fun _ ↦ (Ioi b)ᶜ)
          (fun _ _ ↦ measurableSet_Ioi.compl),
        Finset.prod_congr rfl (fun i _ ↦ by
          have hAi : MeasurableSet {ω | b < X i ω} := measurableSet_Ioi.preimage (hX_meas i)
          rw [show X i ⁻¹' (Ioi b)ᶜ = ({ω | b < X i ω})ᶜ from rfl,
            ← ENNReal.ofReal_toReal (measure_ne_top μ ({ω | b < X i ω})ᶜ),
            ← measureReal_def, probReal_compl_eq_one_sub hAi, hp_eq i]),
        Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1) k]
    calc
      (μ (⋂ i : ℕ, ({ω | b < X i ω})ᶜ)).toReal
        ≤ (μ (⋂ i ∈ Finset.range k, X i ⁻¹' (Ioi b)ᶜ)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ = (1 - p) ^ k := by
          rw [hmeas_prod, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) k)]
  have hlim : Tendsto (fun k : ℕ ↦ (1 - p) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hb)
  have htoReal0 : (μ (⋂ i : ℕ, ({ω | b < X i ω})ᶜ)).toReal = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle_pow)
      ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp htoReal0).resolve_right (measure_ne_top _ _)

private theorem measureReal_gt_pos_of_lt_essSup {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X₀ : Ω → ℝ} (hX₀_nn : ∀ ω, 0 ≤ X₀ ω)
    {b : ℝ} (hb : b < essSup X₀ μ) :
    0 < μ.real {ω | b < X₀ ω} := by
  have hne : μ {ω | b < X₀ ω} ≠ 0 := by
    intro hzero
    have hae : X₀ ≤ᵐ[μ] fun _ ↦ b := by
      rw [EventuallyLE, ae_iff]
      simpa [not_le] using hzero
    have hle := essSup_le_of_ae_le b hae (Filter.isCoboundedUnder_le_of_le (ae μ) hX₀_nn)
    exact not_le_of_gt hb hle
  exact ENNReal.toReal_pos hne (measure_ne_top μ _)

private theorem ae_forall_le_essSup_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : ℕ → Ω → ℝ}
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_bdd : IsBoundedUnder (· ≤ ·) (ae μ) (X 0)) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω ≤ essSup (X 0) μ := by
  rw [ae_all_iff]
  intro i
  have h0 : μ {ω | essSup (X 0) μ < X 0 ω} = 0 := meas_essSup_lt hX_bdd
  have hi : μ {ω | essSup (X 0) μ < X i ω} = 0 := by
    rw [show {ω | essSup (X 0) μ < X i ω} = X i ⁻¹' Ioi (essSup (X 0) μ) from rfl,
      (hX_ident i).measure_mem_eq measurableSet_Ioi]
    exact h0
  rw [ae_iff]
  simpa [not_le] using hi

/-- Exact evaluation of `expectedInfProphetSup` for i.i.d. nonnegative bounded-essSup rewards:
$\sup_{i \in \mathbb{N}} X_i = \mathrm{ess\,sup}\, X_0$ almost surely, so
$\mathbb{E}[\sup_{i \in \mathbb{N}} X_i] = \mathrm{ess\,sup}\, X_0$. -/
theorem expectedInfProphetSup_eq_essSup_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_bdd : IsBoundedUnder (· ≤ ·) (ae μ) (X 0)) :
    infProphetSup X =ᵐ[μ] (fun _ ↦ essSup (X 0) μ) ∧
      expectedInfProphetSup μ X = essSup (X 0) μ := by
  set M : ℝ := essSup (X 0) μ
  have hae_le : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω ≤ M := ae_forall_le_essSup_of_iid μ hX_ident hX_bdd
  have hae_ge : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ i : ℕ, M - ((k : ℝ) + 1)⁻¹ < X i ω := by
    rw [ae_all_iff]
    intro k
    have hlt : M - ((k : ℝ) + 1)⁻¹ < M := sub_lt_self M (by positivity)
    have hnull := measure_iInter_compl_gt_eq_zero μ hX_indep hX_ident hX_meas
      (measureReal_gt_pos_of_lt_essSup μ (hX_nn 0) hlt)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    simpa [mem_compl_iff, mem_iInter, not_forall, not_not] using hω
  have hae_eq : infProphetSup X =ᵐ[μ] fun _ ↦ M := by
    filter_upwards [hae_le, hae_ge] with ω hle hge
    have hbdd : BddAbove (Set.range fun i ↦ X i ω) := ⟨M, Set.forall_mem_range.mpr hle⟩
    refine le_antisymm (infProphetSup_def X ω ▸ ciSup_le hle) ?_
    have hk_le : ∀ k : ℕ, M - ((k : ℝ) + 1)⁻¹ ≤ infProphetSup X ω := fun k ↦ by
      rcases hge k with ⟨i, hi⟩
      exact le_of_lt (lt_of_lt_of_le hi (infProphetSup_def X ω ▸ le_ciSup hbdd i))
    have hlim : Tendsto (fun k : ℕ ↦ M - ((k : ℝ) + 1)⁻¹) atTop (𝓝 M) := by
      have hcast : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hinv :=
        tendsto_inv_atTop_zero.comp (hcast.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using tendsto_const_nhds.sub hinv
    exact le_of_tendsto hlim (Eventually.of_forall hk_le)
  refine ⟨hae_eq, ?_⟩
  rw [expectedInfProphetSup_def, integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]

private theorem measurable_infStoppedReward {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (τ : Ω → ℕ∞)
    (hτ_stop : IsStoppingTime (Filtration.natural X fun i ↦ (hX_meas i).stronglyMeasurable) τ) :
    Measurable (infStoppedReward X τ) := by
  have hX_smeas : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX_meas i).stronglyMeasurable
  let g : ℕ → Ω → ℝ := fun T ω ↦
    ∑ i ∈ Finset.range T, ({ω' | τ ω' = (i : ℕ∞)}.indicator (X i)) ω
  have hg_meas : ∀ T, Measurable (g T) := fun T ↦ Finset.measurable_sum (Finset.range T) fun i _ ↦
    (hX_meas i).indicator ((Filtration.natural X hX_smeas).le i _
      (hτ_stop.measurableSet_eq_of_countable i))
  have hg_lim : ∀ ω, Tendsto (fun T ↦ g T ω) atTop (𝓝 (infStoppedReward X τ ω)) := fun ω ↦ by
    cases hτω : τ ω with
    | top =>
      rw [infStoppedReward_top X τ ω hτω]
      have hg0 : ∀ T, g T ω = 0 := fun T ↦ Finset.sum_eq_zero fun i _ ↦
        Set.indicator_of_notMem (fun h ↦ WithTop.top_ne_coe (hτω.symm.trans h)) _
      simp_rw [hg0]
      exact tendsto_const_nhds
    | coe k =>
      rw [infStoppedReward_coe X τ ω k hτω]
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun T hT ↦ ?_
      dsimp only [g]
      rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem hτω _
      · intro i _ hik
        exact Set.indicator_of_notMem
          (fun h ↦ hik (Nat.cast_injective (hτω.symm.trans h).symm)) _
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hT)) hnot
  exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr hg_lim)

/-- Proposition 17: in the stationary i.i.d. infinite-horizon
setting with nonnegative rewards and finite positive essential supremum $M = \mathrm{ess\,sup}\,
X_0$, for every $\varepsilon > 0$, the threshold rule $\tau_\varepsilon = \inf\{i : X_i >
(1 - \varepsilon) M\}$ is a stopping time for the natural filtration and satisfies
$\mathrm{CR}_\infty(\tau_\varepsilon) \ge 1 - \varepsilon$. -/
theorem prop_iid_infty_eps {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_bdd : IsBoundedUnder (· ≤ ·) (ae μ) (X 0))
    (hM_pos : 0 < essSup (X 0) μ) {ε : ℝ} (hε : 0 < ε) :
    let M := essSup (X 0) μ
    let τ := infFirstAcceptTime (fun i ↦ {ω | (1 - ε) * M < X i ω})
    IsStoppingTime (Filtration.natural X fun i ↦ (hX_meas i).stronglyMeasurable) τ ∧
      0 < expectedInfProphetSup μ X ∧ 1 - ε ≤ infCompetitiveRatio μ X τ := by
  dsimp only
  set M := essSup (X 0) μ
  set a := (1 - ε) * M
  set τ := infFirstAcceptTime (fun i ↦ {ω | a < X i ω})
  have hX_smeas : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX_meas i).stronglyMeasurable
  have hτ_stop : IsStoppingTime (Filtration.natural X hX_smeas) τ :=
    isStoppingTime_infThreshold hX_smeas (fun _ ↦ a)
  have ha_lt : a < M := mul_lt_of_lt_one_left hM_pos (sub_lt_self 1 hε)
  have hnull_top : μ {ω | τ ω = ⊤} = 0 := by
    have heq : {ω | τ ω = ⊤} = ⋂ i : ℕ, ({ω | a < X i ω})ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, τ, infFirstAcceptTime_eq_top_iff]
    rw [heq]
    exact measure_iInter_compl_gt_eq_zero μ hX_indep hX_ident hX_meas
      (measureReal_gt_pos_of_lt_essSup μ (hX_nn 0) ha_lt)
  have hmeas_rew : Measurable (infStoppedReward X τ) :=
    measurable_infStoppedReward hX_meas τ hτ_stop
  have hae_le_M : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω ≤ M := ae_forall_le_essSup_of_iid μ hX_ident hX_bdd
  have hae_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := compl_mem_ae_iff.mpr hnull_top
  have hae_bounds : ∀ᵐ ω ∂μ, a ≤ infStoppedReward X τ ω ∧ ‖infStoppedReward X τ ω‖ ≤ M := by
    filter_upwards [hae_le_M, hae_fin] with ω hle hfin
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [infStoppedReward_coe X τ ω k hk.symm]
    have hmem := ((infFirstAcceptTime_eq_coe_iff (fun i ↦ {ω' | a < X i ω'}) k ω).mp hk.symm).1
    have hnn : 0 ≤ X k ω := hX_nn k ω
    exact ⟨le_of_lt hmem, by rw [Real.norm_of_nonneg hnn]; exact hle k⟩
  have hInt_rew : Integrable (infStoppedReward X τ) μ :=
    (integrable_const M).mono' hmeas_rew.aestronglyMeasurable (hae_bounds.mono fun _ h ↦ h.2)
  have hrew_ge : a ≤ expectedInfStoppedReward μ X τ := by
    rw [expectedInfStoppedReward_def]
    calc
      a = ∫ _ω : Ω, a ∂μ := by simp [measureReal_def]
      _ ≤ ∫ ω, infStoppedReward X τ ω ∂μ :=
        integral_mono_ae (integrable_const a) hInt_rew (hae_bounds.mono fun _ h ↦ h.1)
  have hopt_eq :=
    (expectedInfProphetSup_eq_essSup_of_iid μ hX_indep hX_ident hX_meas hX_nn hX_bdd).2
  refine ⟨hτ_stop, hopt_eq ▸ hM_pos, ?_⟩
  rw [infCompetitiveRatio_def, hopt_eq, le_div_iff₀ hM_pos]
  exact hrew_ge

/-- Upper bound $\mathrm{CR}_\infty(\tau) \le 1$ for every natural-filtration stopping rule $\tau$
in the stationary i.i.d. infinite-horizon setting of Proposition 17
(`classical_continuous_decay.tex`). -/
theorem infCompetitiveRatio_le_one_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_bdd : IsBoundedUnder (· ≤ ·) (ae μ) (X 0))
    (hM_pos : 0 < essSup (X 0) μ) (τ : Ω → ℕ∞)
    (hτ : IsStoppingTime (Filtration.natural X fun i ↦ (hX_meas i).stronglyMeasurable) τ) :
    infCompetitiveRatio μ X τ ≤ 1 := by
  set M := essSup (X 0) μ
  have hmeas_rew : Measurable (infStoppedReward X τ) :=
    measurable_infStoppedReward hX_meas τ hτ
  have hae_le_M : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω ≤ M := ae_forall_le_essSup_of_iid μ hX_ident hX_bdd
  have hae_bounds : ∀ᵐ ω ∂μ, infStoppedReward X τ ω ≤ M ∧ ‖infStoppedReward X τ ω‖ ≤ M := by
    filter_upwards [hae_le_M] with ω hle
    cases hτω : τ ω with
    | top =>
      rw [infStoppedReward_top X τ ω hτω, norm_zero]
      exact ⟨hM_pos.le, hM_pos.le⟩
    | coe k =>
      rw [infStoppedReward_coe X τ ω k hτω, Real.norm_of_nonneg (hX_nn k ω)]
      exact ⟨hle k, hle k⟩
  have hInt_rew : Integrable (infStoppedReward X τ) μ :=
    (integrable_const M).mono' hmeas_rew.aestronglyMeasurable (hae_bounds.mono fun _ h ↦ h.2)
  have hrew_le : expectedInfStoppedReward μ X τ ≤ M := by
    rw [expectedInfStoppedReward_def]
    calc
      ∫ ω, infStoppedReward X τ ω ∂μ ≤ ∫ _ω : Ω, M ∂μ :=
        integral_mono_ae hInt_rew (integrable_const M) (hae_bounds.mono fun _ h ↦ h.1)
      _ = M := by simp [measureReal_def]
  have hopt_eq :=
    (expectedInfProphetSup_eq_essSup_of_iid μ hX_indep hX_ident hX_meas hX_nn hX_bdd).2
  rw [infCompetitiveRatio_def, hopt_eq]
  exact (div_le_one hM_pos).mpr hrew_le

/-- Optimal competitive ratio equals $1$ in the stationary i.i.d. infinite-horizon setting
(`classical_continuous_decay.tex`): the supremum of
$\mathrm{CR}_\infty(\tau)$ over all natural-filtration stopping rules $\tau$ is $1$. -/
theorem sSup_infCompetitiveRatio_eq_one_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_bdd : IsBoundedUnder (· ≤ ·) (ae μ) (X 0))
    (hM_pos : 0 < essSup (X 0) μ) :
    sSup {r : ℝ | ∃ τ : Ω → ℕ∞,
      IsStoppingTime (Filtration.natural X fun i ↦ (hX_meas i).stronglyMeasurable) τ ∧
      r = infCompetitiveRatio μ X τ} = 1 := by
  let S : Set ℝ := {r : ℝ | ∃ τ : Ω → ℕ∞,
    IsStoppingTime (Filtration.natural X fun i ↦ (hX_meas i).stronglyMeasurable) τ ∧
    r = infCompetitiveRatio μ X τ}
  have hne : S.Nonempty := by
    obtain ⟨hτ, _, _⟩ := prop_iid_infty_eps μ hX_indep hX_ident hX_meas hX_nn hX_bdd hM_pos
      (ε := 1 / 2) (by norm_num)
    exact ⟨_, _, hτ, rfl⟩
  have hbdd : BddAbove S := ⟨1, by
    rintro r ⟨τ, hτ, rfl⟩
    exact infCompetitiveRatio_le_one_of_iid μ hX_indep hX_ident hX_meas hX_nn hX_bdd hM_pos τ hτ⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro r ⟨τ, hτ, rfl⟩
    exact infCompetitiveRatio_le_one_of_iid μ hX_indep hX_ident hX_meas hX_nn hX_bdd hM_pos τ hτ
  · by_contra hlt
    have hs_lt : sSup S < 1 := lt_of_not_ge hlt
    set ε : ℝ := (1 - sSup S) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨hτ, _, hcr⟩ :=
      prop_iid_infty_eps μ hX_indep hX_ident hX_meas hX_nn hX_bdd hM_pos hε
    have hle : infCompetitiveRatio μ X _ ≤ sSup S := le_csSup hbdd ⟨_, hτ, rfl⟩
    dsimp [ε] at hcr
    linarith

/-! ### Proposition 18: Non-identical infinite-horizon $1/2$ upper bound -/

/-- Measurability of each stage of `nonIdenticalProcess ε (twoPointCanonicalRareEvent 1)`. -/
theorem measurable_nonIdenticalProcess (ε : ℝ) (i : ℕ) :
    Measurable (nonIdenticalProcess ε (twoPointCanonicalRareEvent 1) i) := by
  match i with
  | 0 => exact measurable_const
  | 1 => exact measurable_const.indicator (measurableSet_twoPointCanonicalRareEvent 1)
  | _ + 2 => exact measurable_const

/-- Mutual independence of `nonIdenticalProcess ε (twoPointCanonicalRareEvent 1)` under
`twoPointUniformMeasure ε` for $\varepsilon \in [0, 1]$. -/
theorem iIndepFun_nonIdenticalProcess {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ProbabilityTheory.iIndepFun
      (nonIdenticalProcess ε (twoPointCanonicalRareEvent 1))
      (twoPointUniformMeasure ε) := by
  let f : ℕ → (Bool × ℝ) → ℝ
    | 0 => fun _ ↦ 1
    | 1 => fun z ↦ if z.1 = true then 1 / ε else 0
    | _ + 2 => fun _ ↦ 0
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦ by
    match i with
    | 0 => exact measurable_const
    | 1 =>
      exact measurable_const.ite (measurable_fst (MeasurableSet.singleton true)) measurable_const
    | _ + 2 => exact measurable_const
  have hcomp := (iIndepFun_twoPointUniform_coord hε0 hε1).comp f hf_meas
  have heq : (fun i ↦ f i ∘ fun ω : ℕ → Bool × ℝ ↦ ω i) =
      nonIdenticalProcess ε (twoPointCanonicalRareEvent 1) := by
    ext i ω
    match i with
    | 0 => rfl
    | 1 =>
      simp only [Function.comp_apply, f, nonIdenticalProcess_one]
      by_cases h : ω ∈ twoPointCanonicalRareEvent 1
      · simp [mem_twoPointCanonicalRareEvent.mp h]
      · simp [mem_twoPointCanonicalRareEvent.not.mp h]
    | _ + 2 => rfl
  rwa [heq] at hcomp

/-- Proposition 18: for any $\varepsilon \in (0, 1)$, on
`twoPointUniformMeasure ε`, the independent non-identical process `nonIdenticalProcess ε
(twoPointCanonicalRareEvent 1)` has positive expected prophet supremum $2 - \varepsilon$ and every
natural-filtration stopping time $\tau : \Omega \to \mathbb{N}_\infty$ satisfies
$\mathrm{CR}_\infty(\tau) \le \frac{1}{2 - \varepsilon}$. -/
theorem prop_nonidentical_infty_half {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let μ := twoPointUniformMeasure ε
    let E := twoPointCanonicalRareEvent 1
    let X := nonIdenticalProcess ε E
    IsProbabilityMeasure μ ∧
      (∀ i, Measurable (X i)) ∧
      ProbabilityTheory.iIndepFun X μ ∧
      expectedInfProphetSup μ X = 2 - ε ∧
      0 < expectedInfProphetSup μ X ∧
      ∀ (hX_meas : ∀ i, StronglyMeasurable (X i)) (τ : (ℕ → Bool × ℝ) → ℕ∞),
        IsStoppingTime (Filtration.natural X hX_meas) τ →
        infCompetitiveRatio μ X τ ≤ 1 / (2 - ε) := by
  dsimp only
  set μ := twoPointUniformMeasure ε
  set E := twoPointCanonicalRareEvent 1
  set X := nonIdenticalProcess ε E
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointUniformMeasure hε.1.le hε.2.le
  have hX_m : ∀ i, Measurable (X i) := measurable_nonIdenticalProcess ε
  have hX_indep : ProbabilityTheory.iIndepFun X μ := iIndepFun_nonIdenticalProcess hε.1.le hε.2.le
  have hE_meas : MeasurableSet E := measurableSet_twoPointCanonicalRareEvent 1
  have hE_prob : μ.real E = ε := measureReal_twoPointCanonicalRareEvent hε.1.le hε.2.le 1
  have h1_lt : 1 < 1 / ε := one_lt_one_div hε.1 hε.2
  have hsup_eq : ∀ ω, infProphetSup X ω = 1 + E.indicator (fun _ ↦ 1 / ε - 1) ω := fun ω ↦ by
    rw [infProphetSup_def]
    by_cases hω : ω ∈ E
    · have hle : ∀ i : ℕ, X i ω ≤ 1 / ε := fun i ↦ match i with
        | 0 => le_of_lt h1_lt
        | 1 => by simp [X, Set.indicator_of_mem hω]
        | _ + 2 => by simp [X, hε.1.le]
      have hex : 1 / ε ≤ ⨆ i : ℕ, X i ω :=
        le_ciSup ⟨1 / ε, Set.forall_mem_range.mpr hle⟩ 1 |>.trans_eq' (by simp [X, hω])
      rw [Set.indicator_of_mem hω, add_sub_cancel]
      exact le_antisymm (ciSup_le hle) hex
    · have hle : ∀ i : ℕ, X i ω ≤ 1 := fun i ↦ match i with
        | 0 => le_rfl
        | 1 => by simp [X, Set.indicator_of_notMem hω]
        | _ + 2 => by simp [X]
      have hex : 1 ≤ ⨆ i : ℕ, X i ω :=
        le_ciSup ⟨1, Set.forall_mem_range.mpr hle⟩ 0 |>.trans_eq' (by simp [X])
      rw [Set.indicator_of_notMem hω, add_zero]
      exact le_antisymm (ciSup_le hle) hex
  have hopt_eq : expectedInfProphetSup μ X = 2 - ε := by
    rw [expectedInfProphetSup_def]
    simp_rw [hsup_eq]
    rw [integral_add (integrable_const 1) ((integrable_const _).indicator hE_meas),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas,
      smul_eq_mul, hE_prob]
    have hεne : ε ≠ 0 := hε.1.ne'
    field_simp
    ring
  have hopt_pos : 0 < expectedInfProphetSup μ X := by rw [hopt_eq]; linarith [hε.2]
  refine ⟨hprob, hX_m, hX_indep, hopt_eq, hopt_pos, fun hX_meas τ hτ ↦ ?_⟩
  set ℱ := Filtration.natural X hX_meas
  set A₀ : Set (ℕ → Bool × ℝ) := {ω | τ ω ≤ (0 : ℕ∞)}
  have hA₀_F : MeasurableSet[ℱ 0] A₀ := hτ 0
  have hF0_bot : ℱ 0 ≤ ⊥ := by
    change (⨆ j ≤ 0, MeasurableSpace.comap (X j) inferInstance) ≤ ⊥
    refine iSup₂_le fun j hj ↦ ?_
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    intro s ⟨t, _, ht⟩
    by_cases h1 : (1 : ℝ) ∈ t
    · have hs : s = Set.univ := by ext ω; rw [← ht]; simp [X, h1]
      rw [hs]
      exact @MeasurableSet.univ _ ⊥
    · have hs : s = ∅ := by ext ω; rw [← ht]; simp [X, h1]
      rw [hs]
      exact @MeasurableSet.empty _ ⊥
  have hA₀_dich : A₀ = ∅ ∨ A₀ = Set.univ :=
    MeasurableSpace.measurableSet_bot_iff.mp (hF0_bot _ hA₀_F)
  have hrew_pt : ∀ ω, infStoppedReward X τ ω =
      A₀.indicator (fun _ ↦ 1) ω + {ω' | τ ω' = (1 : ℕ∞)}.indicator (X 1) ω := fun ω ↦ by
    have h0_iff : ω ∈ A₀ ↔ τ ω = (0 : ℕ∞) := by
      simp only [A₀, mem_ofPred_eq, nonpos_iff_eq_zero]
    cases hτω : τ ω with
    | top =>
      have h0 : ω ∉ A₀ := fun h ↦ WithTop.top_ne_coe (hτω.symm.trans (h0_iff.mp h))
      have h1 : ω ∉ {ω' | τ ω' = (1 : ℕ∞)} := fun h ↦
        WithTop.top_ne_coe (hτω.symm.trans (mem_ofPred.mp h))
      rw [infStoppedReward_top X τ ω hτω, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        add_zero]
    | coe k =>
      rw [infStoppedReward_coe X τ ω k hτω]
      rcases k with _ | _ | k
      · have h0 : ω ∈ A₀ := h0_iff.mpr hτω
        have h1 : ω ∉ {ω' | τ ω' = (1 : ℕ∞)} := fun h ↦ by
          have : (0 : ℕ∞) = 1 := hτω.symm.trans (mem_ofPred.mp h)
          exact absurd this (by decide)
        rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, add_zero]; rfl
      · have h0 : ω ∉ A₀ := fun h ↦ by
          have : (1 : ℕ∞) = 0 := hτω.symm.trans (h0_iff.mp h)
          exact absurd this (by decide)
        have h1 : ω ∈ {ω' | τ ω' = (1 : ℕ∞)} := hτω
        simp [h0, h1]
      · have h0 : ω ∉ A₀ := fun h ↦ by
          have : ((k + 2 : ℕ) : ℕ∞) = 0 := hτω.symm.trans (h0_iff.mp h)
          exact absurd (Nat.cast_injective this) (Nat.succ_ne_zero _)
        have h1 : ω ∉ {ω' | τ ω' = (1 : ℕ∞)} := fun h ↦ by
          have : ((k + 2 : ℕ) : ℕ∞) = 1 := hτω.symm.trans (mem_ofPred.mp h)
          exact absurd (Nat.cast_injective this) (by omega)
        rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, add_zero]; rfl
  have hX1_int : Integrable (X 1) μ := (integrable_const (1 / ε)).indicator hE_meas
  have hrew_le_one : expectedInfStoppedReward μ X τ ≤ 1 := by
    rw [expectedInfStoppedReward_def]
    rcases hA₀_dich with hA0 | hA0
    · have hpt_le : ∀ ω, infStoppedReward X τ ω ≤ X 1 ω := fun ω ↦ by
        rw [hrew_pt ω, hA0, Set.indicator_empty, zero_add]
        by_cases h1 : ω ∈ {ω' | τ ω' = (1 : ℕ∞)}
        · rw [Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem h1]
          by_cases hE : ω ∈ E <;> simp [X, hE, hε.1.le]
      have h1_meas : MeasurableSet {ω' | τ ω' = (1 : ℕ∞)} :=
        ℱ.le 1 _ (hτ.measurableSet_eq_of_countable 1)
      have hrew_int : Integrable (infStoppedReward X τ) μ := by
        have hfun : infStoppedReward X τ = {ω' | τ ω' = (1 : ℕ∞)}.indicator (X 1) := by
          ext ω; simp [hrew_pt ω, hA0]
        rw [hfun]; exact hX1_int.indicator h1_meas
      have hX1_eq : (∫ ω, X 1 ω ∂μ) = 1 := by
        change ∫ ω, E.indicator (fun _ ↦ 1 / ε) ω ∂μ = 1
        rw [integral_indicator_const _ hE_meas, smul_eq_mul, hE_prob, mul_one_div_cancel hε.1.ne']
      exact (integral_mono hrew_int hX1_int hpt_le).trans_eq hX1_eq
    · have hpt_eq : infStoppedReward X τ = fun _ ↦ 1 := by
        ext ω
        rw [hrew_pt ω, hA0, Set.indicator_univ]
        have hnot1 : ω ∉ {ω' | τ ω' = (1 : ℕ∞)} := fun h ↦ by
          have hmem : ω ∈ (Set.univ : Set (ℕ → Bool × ℝ)) := Set.mem_univ ω
          rw [← hA0] at hmem
          have : τ ω ≤ (0 : ℕ∞) := hmem
          rw [mem_ofPred.mp h] at this
          exact absurd this (by decide)
        rw [Set.indicator_of_notMem hnot1, add_zero]
      rw [hpt_eq, integral_const, probReal_univ, one_smul]
  rw [infCompetitiveRatio_def, hopt_eq]
  exact div_le_div_of_nonneg_right hrew_le_one (by linarith [hε.2])

/-- Breakdown corollary of Proposition 18: for any $\varepsilon_m \in (0, 1)$ with
$\varepsilon_m \to 0^+$, every sequence of natural-filtration stopping times $\tau_m$ on the
non-identical instances satisfies $\limsup_{m \to \infty} \mathrm{CR}_\infty(\tau_m) \le 1 / 2$. -/
theorem limsup_nonidentical_infty_half {ε : ℕ → ℝ} (hε_mem : ∀ m, ε m ∈ Ioo (0 : ℝ) 1)
    (hε_lim : Tendsto ε atTop (𝓝[>] 0))
    (τ : ℕ → (ℕ → Bool × ℝ) → ℕ∞)
    (hτ : ∀ m, IsStoppingTime
      (Filtration.natural (nonIdenticalProcess (ε m) (twoPointCanonicalRareEvent 1))
        fun i ↦ (measurable_nonIdenticalProcess (ε m) i).stronglyMeasurable)
      (τ m)) :
    Filter.limsup
      (fun m ↦ infCompetitiveRatio (twoPointUniformMeasure (ε m))
        (nonIdenticalProcess (ε m) (twoPointCanonicalRareEvent 1)) (τ m))
      atTop ≤ 1 / 2 := by
  have hle : ∀ m, infCompetitiveRatio (twoPointUniformMeasure (ε m))
      (nonIdenticalProcess (ε m) (twoPointCanonicalRareEvent 1)) (τ m) ≤ 1 / (2 - ε m) := fun m ↦
    (prop_nonidentical_infty_half (hε_mem m)).2.2.2.2.2 _ (τ m) (hτ m)
  have hnn : ∀ m, 0 ≤ infCompetitiveRatio (twoPointUniformMeasure (ε m))
      (nonIdenticalProcess (ε m) (twoPointCanonicalRareEvent 1)) (τ m) := fun m ↦ by
    rw [infCompetitiveRatio_def, expectedInfStoppedReward_def, expectedInfProphetSup_def]
    refine div_nonneg (integral_nonneg fun ω ↦ ?_) (integral_nonneg fun ω ↦ ?_)
    · cases hτω : τ m ω with
      | top => rw [infStoppedReward_top _ _ _ hτω]; rfl
      | coe k =>
        rw [infStoppedReward_coe _ _ _ k hτω]
        match k with
        | 0 => simp [nonIdenticalProcess_zero]
        | 1 =>
          by_cases hE : ω ∈ twoPointCanonicalRareEvent 1
          · simp [hE, (hε_mem m).1.le]
          · simp [hE]
        | _ + 2 => simp [nonIdenticalProcess_add_two]
    · have hbdd : BddAbove
          (Set.range fun i ↦ nonIdenticalProcess (ε m) (twoPointCanonicalRareEvent 1) i ω) := by
        refine ⟨max (1 : ℝ) (1 / ε m), Set.forall_mem_range.mpr fun i ↦ match i with
          | 0 => le_max_left (1 : ℝ) (1 / ε m)
          | 1 => by
            by_cases hE : ω ∈ twoPointCanonicalRareEvent 1
            · rw [nonIdenticalProcess_one, Set.indicator_of_mem hE]
              exact le_max_right _ _
            · rw [nonIdenticalProcess_one, Set.indicator_of_notMem hE]
              exact le_trans zero_le_one (le_max_left _ _)
          | _ + 2 => by
            rw [nonIdenticalProcess_add_two]
            exact le_trans zero_le_one (le_max_left _ _)⟩
      exact le_trans (by simp : (0 : ℝ) ≤ nonIdenticalProcess (ε m) _ 0 ω) (le_ciSup hbdd 0)
  have htend : Tendsto (fun m ↦ 1 / (2 - ε m)) atTop (𝓝 (1 / 2)) :=
    tendsto_nonIdenticalUpperBound.comp hε_lim
  have hcobdd :=
    (isBoundedUnder_of_eventually_ge (f := (atTop : Filter ℕ))
      (Eventually.of_forall hnn)).isCoboundedUnder_le
  rw [← htend.limsup_eq]
  exact Filter.limsup_le_limsup (Eventually.of_forall hle) hcobdd htend.isBoundedUnder_le

end Papers.arxiv_2606_30118
