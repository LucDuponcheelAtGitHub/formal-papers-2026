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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2606_30118.Defs

/-!
# Infinite-Horizon Two-Point Cutoff Analysis and Minimax Bound

Analytic evaluation of time-cutoff stopping rules, exact two-point prophet series, and the
minimax saddle-point competitive ratio $\frac{1}{1 + \widetilde{\gamma}}$ for the infinite-horizon
continuous-decay regime ($S = n = \infty$) of `arXiv:2606.30118v2` (Section 7, Appendix B.7).

## Main declarations

- `Papers.arxiv_2606_30118.infCutoffReward`,
  `Papers.arxiv_2606_30118.infLimitCutoffReward`,
  `Papers.arxiv_2606_30118.infTwoPointProphet`,
  `Papers.arxiv_2606_30118.infAsymptoticCR1`,
  `Papers.arxiv_2606_30118.infAsymptoticCRInf`,
  `Papers.arxiv_2606_30118.infWorstCaseY`.
- `Papers.arxiv_2606_30118.infCutoffReward_le_max_one_limit`,
  `Papers.arxiv_2606_30118.tendsto_infTwoPointProphet`,
  `Papers.arxiv_2606_30118.infThresholdBound_le_max_infAsymptoticCR`,
  `Papers.arxiv_2606_30118.tendsto_max_infCutoffReward_div_infTwoPointProphet_infWorstCaseY`,
  `Papers.arxiv_2606_30118.exists_twoPoint_instance_cr_le_infThresholdBound_add`,
  `Papers.arxiv_2606_30118.tendsto_infThresholdBound_add_at_one`.

## Source correspondence

- `infinite.tex` (Section 7, Theorem 8) and `proof_S=n.tex` (Appendix B.7, Steps 3–7,
  Eqs. (94)–(216)): all definitions and theorems in this module. Source discrepancies: None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-- Exact expected reward of the finite time-cutoff stopping rule $\tau_K$ on the two-point base
distribution ($Y_i = N$ with probability $1 / N$ and $y$ with probability $1 - 1 / N$) under
continuous decay $g$. -/
noncomputable def infCutoffReward (g N y : ℝ) (K : ℕ) : ℝ :=
  (1 - 1 / N) ^ K * g ^ (K - 1) * y +
    ∑ s ∈ Finset.range K, (1 - 1 / N) ^ s * (1 / N) * g ^ s * N

theorem infCutoffReward_def (g N y : ℝ) (K : ℕ) :
    infCutoffReward g N y K =
      (1 - 1 / N) ^ K * g ^ (K - 1) * y +
        ∑ s ∈ Finset.range K, (1 - 1 / N) ^ s * (1 / N) * g ^ s * N := by rfl

/-- Exact expected reward of the infinite-cutoff stopping rule $\tau_\infty$ (which waits for the
first arrival of $Y_i = N$) on the two-point base distribution. -/
noncomputable def infLimitCutoffReward (g N : ℝ) : ℝ :=
  ∑' s : ℕ, (1 - 1 / N) ^ s * (1 / N) * g ^ s * N

theorem infLimitCutoffReward_def (g N : ℝ) :
    infLimitCutoffReward g N = ∑' s : ℕ, (1 - 1 / N) ^ s * (1 / N) * g ^ s * N := by rfl

/-- Algebraic simplification of the stage-$s$ high-value arrival contribution when $N \ne 0$. -/
theorem twoPoint_highTerm_eq {g N : ℝ} (hN : N ≠ 0) (s : ℕ) :
    (1 - 1 / N) ^ s * (1 / N) * g ^ s * N = ((1 - 1 / N) * g) ^ s := by
  rw [mul_pow]
  have h1 : (1 / N) * N = 1 := one_div_mul_cancel hN
  calc
    (1 - 1 / N) ^ s * (1 / N) * g ^ s * N
      = (1 - 1 / N) ^ s * g ^ s * ((1 / N) * N) := by ring
    _ = (1 - 1 / N) ^ s * g ^ s * 1 := by rw [h1]
    _ = (1 - 1 / N) ^ s * g ^ s := mul_one _

/-- For $K = 1$ and $N \ne 0$, the expected reward of the immediate-cutoff rule $\tau_1$ equals
$(1 - 1 / N) y + 1$. -/
theorem infCutoffReward_one {g N y : ℝ} (hN : N ≠ 0) :
    infCutoffReward g N y 1 = (1 - 1 / N) * y + 1 := by
  rw [infCutoffReward_def, Finset.sum_range_one, twoPoint_highTerm_eq hN 0]
  simp

/-- For $N > 1$ and $\widetilde{\gamma} \in [0, 1)$, the effective per-step discount factor
$(1 - 1 / N) \widetilde{\gamma}$ lies in $[0, 1)$. -/
theorem one_sub_one_div_mul_bounds {g N : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N) :
    0 ≤ (1 - 1 / N) * g ∧ (1 - 1 / N) * g < 1 := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hdiv_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have hdiv_lt : 1 / N < 1 := div_lt_one hNpos |>.mpr hN
  have hr0 : 0 ≤ 1 - 1 / N := by linarith
  have hr1 : 1 - 1 / N ≤ 1 := by linarith
  refine ⟨mul_nonneg hr0 hg0, ?_⟩
  calc
    (1 - 1 / N) * g ≤ 1 * g := mul_le_mul_of_nonneg_right hr1 hg0
    _ = g := one_mul g
    _ < 1 := hg1

/-- For $N > 1$ and $\widetilde{\gamma} \in [0, 1)$, the infinite-cutoff reward series converges to
$(1 - (1 - 1 / N)\widetilde{\gamma})^{-1}$. -/
theorem hasSum_infLimitCutoffReward {g N : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N) :
    HasSum (fun s : ℕ ↦ (1 - 1 / N) ^ s * (1 / N) * g ^ s * N)
      (1 - (1 - 1 / N) * g)⁻¹ := by
  have hNne : N ≠ 0 := ne_of_gt (lt_trans zero_lt_one hN)
  have hbounds := one_sub_one_div_mul_bounds hg0 hg1 hN
  have heq :
      (fun s : ℕ ↦ (1 - 1 / N) ^ s * (1 / N) * g ^ s * N) =
        (fun s : ℕ ↦ ((1 - 1 / N) * g) ^ s) :=
    funext (twoPoint_highTerm_eq hNne)
  rw [heq]
  exact hasSum_geometric_of_lt_one hbounds.1 hbounds.2

/-- Closed-form geometric-series evaluation of `infLimitCutoffReward` for $N > 1$ and
$\widetilde{\gamma} \in [0, 1)$. -/
theorem infLimitCutoffReward_eq {g N : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N) :
    infLimitCutoffReward g N = (1 - (1 - 1 / N) * g)⁻¹ :=
  (hasSum_infLimitCutoffReward hg0 hg1 hN).tsum_eq

/-- As the cutoff horizon $K \to \infty$, the finite-cutoff expected reward
`infCutoffReward g N y K` converges to `infLimitCutoffReward g N`. -/
theorem tendsto_infCutoffReward_atTop {g N y : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N) :
    Tendsto (fun K : ℕ ↦ infCutoffReward g N y K) atTop (𝓝 (infLimitCutoffReward g N)) := by
  rw [infLimitCutoffReward_eq hg0 hg1 hN]
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hr0 : 0 ≤ 1 - 1 / N := by
    have : 1 / N < 1 := div_lt_one hNpos |>.mpr hN
    linarith
  have hr1 : 1 - 1 / N < 1 := by
    have : 0 < 1 / N := one_div_pos.mpr hNpos
    linarith
  have hfirst :
      Tendsto (fun K : ℕ ↦ (1 - 1 / N) ^ K * g ^ (K - 1) * y) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun K : ℕ ↦ (1 - 1 / N) ^ K * |y|) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |y|
      rwa [zero_mul] at h1
    refine squeeze_zero_norm (fun K ↦ ?_) hpow0
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hr0 K),
      Real.norm_of_nonneg (pow_nonneg hg0 (K - 1))]
    have hgpow : g ^ (K - 1) ≤ 1 := pow_le_one₀ hg0 (le_of_lt hg1)
    calc
      (1 - 1 / N) ^ K * g ^ (K - 1) * |y|
        ≤ (1 - 1 / N) ^ K * 1 * |y| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgpow (pow_nonneg hr0 K)) (abs_nonneg y)
      _ = (1 - 1 / N) ^ K * |y| := by ring
  have hsecond :
      Tendsto (fun K : ℕ ↦ ∑ s ∈ Finset.range K, (1 - 1 / N) ^ s * (1 / N) * g ^ s * N)
        atTop (𝓝 (1 - (1 - 1 / N) * g)⁻¹) :=
    (hasSum_infLimitCutoffReward hg0 hg1 hN).tendsto_sum_nat
  simpa [infCutoffReward_def] using hfirst.add hsecond

/-- As $N \to \infty$, the expected reward of the $K = 1$ cutoff rule $\tau_1$ converges to
$y + 1$. -/
theorem tendsto_infCutoffReward_one (g y : ℝ) :
    Tendsto (fun N : ℝ ↦ infCutoffReward g N y 1) atTop (𝓝 (y + 1)) := by
  have hlim : Tendsto (fun N : ℝ ↦ (1 - 1 / N) * y + 1) atTop (𝓝 (y + 1)) := by
    have hinv : Tendsto (fun N : ℝ ↦ 1 / N) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    have h1 : Tendsto (fun N : ℝ ↦ (1 - 1 / N) * y + 1) atTop (𝓝 ((1 - 0) * y + 1)) :=
      ((tendsto_const_nhds.sub hinv).mul_const y).add tendsto_const_nhds
    simpa using h1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  exact (infCutoffReward_one (ne_of_gt hN)).symm

/-- As $N \to \infty$, the expected reward of the $K = \infty$ cutoff rule $\tau_\infty$ converges
to $(1 - \widetilde{\gamma})^{-1}$. -/
theorem tendsto_infLimitCutoffReward {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    Tendsto (fun N : ℝ ↦ infLimitCutoffReward g N) atTop (𝓝 (1 - g)⁻¹) := by
  have hinv : Tendsto (fun N : ℝ ↦ 1 / N) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hdenom :
      Tendsto (fun N : ℝ ↦ 1 - (1 - 1 / N) * g) atTop (𝓝 (1 - g)) := by
    have h1 :
        Tendsto (fun N : ℝ ↦ 1 - (1 - 1 / N) * g) atTop (𝓝 (1 - (1 - 0) * g)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.sub hinv).mul_const g)
    simpa using h1
  have hlim :
      Tendsto (fun N : ℝ ↦ (1 - (1 - 1 / N) * g)⁻¹) atTop (𝓝 (1 - g)⁻¹) :=
    hdenom.inv₀ (ne_of_gt (sub_pos.mpr hg1))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  exact (infLimitCutoffReward_eq hg0 hg1 hN).symm

/-- Stepwise difference identity for time-cutoff stopping rules: for every $K \ge 1$, with
$r = 1 - 1 / N$,
$\mathbb{E}[X_{\tau_{K+1}}] - \mathbb{E}[X_{\tau_K}] =
r^K \widetilde{\gamma}^{K-1} (\widetilde{\gamma} N (1 - r) + y (\widetilde{\gamma} r - 1))$. -/
theorem infCutoffReward_succ_sub (g N y : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    infCutoffReward g N y (K + 1) - infCutoffReward g N y K =
      (1 - 1 / N) ^ K * g ^ (K - 1) *
        (g * N * (1 - (1 - 1 / N)) + y * (g * (1 - 1 / N) - 1)) := by
  rw [infCutoffReward_def, infCutoffReward_def, Finset.sum_range_succ, Nat.add_sub_cancel]
  have hpow : g ^ K = g ^ (K - 1) * g := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ]
  rw [pow_succ (1 - 1 / N) K, hpow]
  ring

/-- Endpoint optimality among time-cutoff stopping rules: for $N > 1$,
$\widetilde{\gamma} \in [0, 1)$, and every $K \ge 1$, the expected reward of $\tau_K$ is bounded
above by $\max(\mathbb{E}[X_{\tau_1}], \mathbb{E}[X_{\tau_\infty}])$. -/
theorem infCutoffReward_le_max_one_limit {g N y : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N)
    {K : ℕ} (hK : 1 ≤ K) :
    infCutoffReward g N y K ≤ max (infCutoffReward g N y 1) (infLimitCutoffReward g N) := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hr0 : 0 ≤ 1 - 1 / N := by
    have : 1 / N < 1 := div_lt_one hNpos |>.mpr hN
    linarith
  let D : ℝ := g * N * (1 - (1 - 1 / N)) + y * (g * (1 - 1 / N) - 1)
  rcases le_total D 0 with hD_nonpos | hD_nonneg
  · refine le_trans ?_ (le_max_left _ _)
    have hanti : Antitone (fun m : ℕ ↦ infCutoffReward g N y (m + 1)) := by
      refine antitone_nat_of_succ_le fun m ↦ ?_
      have hdiff := infCutoffReward_succ_sub g N y (Nat.le_add_left 1 m)
      have hnonpos :
          (1 - 1 / N) ^ (m + 1) * g ^ (m + 1 - 1) * D ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hg0 _)) hD_nonpos
      linarith
    have hle := hanti (Nat.zero_le (K - 1))
    simpa [Nat.sub_add_cancel hK] using hle
  · refine le_trans ?_ (le_max_right _ _)
    have hmono : Monotone (fun m : ℕ ↦ infCutoffReward g N y (m + 1)) := by
      refine monotone_nat_of_le_succ fun m ↦ ?_
      have hdiff := infCutoffReward_succ_sub g N y (Nat.le_add_left 1 m)
      have hnonneg :
          0 ≤ (1 - 1 / N) ^ (m + 1) * g ^ (m + 1 - 1) * D :=
        mul_nonneg (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hg0 _)) hD_nonneg
      linarith
    have hlim :
        Tendsto (fun m : ℕ ↦ infCutoffReward g N y (m + 1)) atTop
          (𝓝 (infLimitCutoffReward g N)) :=
      (tendsto_infCutoffReward_atTop hg0 hg1 hN).comp (tendsto_add_atTop_nat 1)
    have hle := hmono.ge_of_tendsto hlim (K - 1)
    simpa [Nat.sub_add_cancel hK] using hle

/-- Infinite-horizon two-point prophet expected maximum
$\mathbb{E}[\mathrm{OPT}_\infty] = \sum_{s=0}^\infty (1 - 1 / N)^s (1 / N) \max(y,
\widetilde{\gamma}^s N)$. -/
noncomputable def infTwoPointProphet (g N y : ℝ) : ℝ :=
  ∑' s : ℕ, (1 - 1 / N) ^ s * (1 / N) * max y (g ^ s * N)

theorem infTwoPointProphet_def (g N y : ℝ) :
    infTwoPointProphet g N y = ∑' s : ℕ, (1 - 1 / N) ^ s * (1 / N) * max y (g ^ s * N) := by rfl

/-- For $N > 1$, the geometric arrival probability series
$\sum_{s=0}^\infty (1 - 1 / N)^s (1 / N) y$ sums to $y$. -/
theorem hasSum_twoPoint_const {N : ℝ} (hN : 1 < N) (y : ℝ) :
    HasSum (fun s : ℕ ↦ (1 - 1 / N) ^ s * (1 / N) * y) y := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hr0 : 0 ≤ 1 - 1 / N := by
    have : 1 / N < 1 := div_lt_one hNpos |>.mpr hN
    linarith
  have hr1 : 1 - 1 / N < 1 := by
    have : 0 < 1 / N := one_div_pos.mpr hNpos
    linarith
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_right ((1 / N) * y)
  have hval : (1 - (1 - 1 / N))⁻¹ * ((1 / N) * y) = y := by
    have hsub : 1 - (1 - 1 / N) = 1 / N := by ring
    rw [hsub, one_div, inv_inv, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
  rw [hval] at hgeom
  have heq :
      (fun s : ℕ ↦ (1 - 1 / N) ^ s * (1 / N) * y) =
        (fun s : ℕ ↦ (1 - 1 / N) ^ s * ((1 / N) * y)) :=
    funext fun s ↦ by ring
  rwa [heq]

/-- For $N > 1$ and any cutoff index $s_0 : \mathbb{N}$, the tail geometric series
$\sum_{k=0}^\infty (1 - 1 / N)^{k + s_0} (1 / N) y$ sums to $y (1 - 1 / N)^{s_0}$. -/
theorem hasSum_twoPoint_const_tail {N : ℝ} (hN : 1 < N) (y : ℝ) (s₀ : ℕ) :
    HasSum (fun k : ℕ ↦ (1 - 1 / N) ^ (k + s₀) * (1 / N) * y)
      (y * (1 - 1 / N) ^ s₀) := by
  have h1 := (hasSum_twoPoint_const hN y).mul_left ((1 - 1 / N) ^ s₀)
  rw [mul_comm ((1 - 1 / N) ^ s₀) y] at h1
  have heq :
      (fun k : ℕ ↦ (1 - 1 / N) ^ (k + s₀) * (1 / N) * y) =
        (fun k : ℕ ↦ (1 - 1 / N) ^ s₀ * ((1 - 1 / N) ^ k * (1 / N) * y)) :=
    funext fun k ↦ by rw [pow_add]; ring
  rwa [heq]

/-- For $N > 1$, $\widetilde{\gamma} \in [0, 1)$, and $y \ge 0$, the series defining
`infTwoPointProphet g N y` is summable. -/
theorem summable_infTwoPointProphet {g N y : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N)
    (hy : 0 ≤ y) :
    Summable (fun s : ℕ ↦ (1 - 1 / N) ^ s * (1 / N) * max y (g ^ s * N)) := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hr0 : 0 ≤ 1 - 1 / N := by
    have : 1 / N < 1 := div_lt_one hNpos |>.mpr hN
    linarith
  have hq0 : 0 ≤ 1 / N := le_of_lt (one_div_pos.mpr hNpos)
  have hdom :
      Summable (fun s : ℕ ↦
        (1 - 1 / N) ^ s * (1 / N) * y + (1 - 1 / N) ^ s * (1 / N) * g ^ s * N) :=
    (hasSum_twoPoint_const hN y).summable.add (hasSum_infLimitCutoffReward hg0 hg1 hN).summable
  refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_) hdom
  · exact mul_nonneg (mul_nonneg (pow_nonneg hr0 s) hq0) (le_max_of_le_left hy)
  · have hmax : max y (g ^ s * N) ≤ y + g ^ s * N :=
      max_le (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hg0 s) (le_of_lt hNpos)))
        (le_add_of_nonneg_left hy)
    calc
      (1 - 1 / N) ^ s * (1 / N) * max y (g ^ s * N)
        ≤ (1 - 1 / N) ^ s * (1 / N) * (y + g ^ s * N) :=
          mul_le_mul_of_nonneg_left hmax (mul_nonneg (pow_nonneg hr0 s) hq0)
      _ = (1 - 1 / N) ^ s * (1 / N) * y + (1 - 1 / N) ^ s * (1 / N) * g ^ s * N := by ring

/-- Upper bound $\mathbb{E}[\mathrm{OPT}_\infty] \le y + \mathbb{E}[X_{\tau_\infty}]$ on the
two-point prophet benchmark. -/
theorem infTwoPointProphet_le_add_limit {g N y : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N)
    (hy : 0 ≤ y) :
    infTwoPointProphet g N y ≤ y + infLimitCutoffReward g N := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hr0 : 0 ≤ 1 - 1 / N := by
    have : 1 / N < 1 := div_lt_one hNpos |>.mpr hN
    linarith
  have hq0 : 0 ≤ 1 / N := le_of_lt (one_div_pos.mpr hNpos)
  have hsum1 := hasSum_twoPoint_const hN y
  have hsum2 := hasSum_infLimitCutoffReward hg0 hg1 hN
  rw [infTwoPointProphet_def, infLimitCutoffReward_eq hg0 hg1 hN, ← (hsum1.add hsum2).tsum_eq]
  refine (summable_infTwoPointProphet hg0 hg1 hN hy).tsum_le_tsum (fun s ↦ ?_)
    (hsum1.add hsum2).summable
  have hmax : max y (g ^ s * N) ≤ y + g ^ s * N :=
    max_le (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hg0 s) (le_of_lt hNpos)))
      (le_add_of_nonneg_left hy)
  calc
    (1 - 1 / N) ^ s * (1 / N) * max y (g ^ s * N)
      ≤ (1 - 1 / N) ^ s * (1 / N) * (y + g ^ s * N) :=
        mul_le_mul_of_nonneg_left hmax (mul_nonneg (pow_nonneg hr0 s) hq0)
    _ = (1 - 1 / N) ^ s * (1 / N) * y + (1 - 1 / N) ^ s * (1 / N) * g ^ s * N := by ring

/-- Lower bound on `infTwoPointProphet g N y` from splitting at any cutoff index $s_0 : \mathbb{N}$
such that $y \le \widetilde{\gamma}^s N$ for all $s < s_0$. -/
theorem le_infTwoPointProphet_of_le {g N y : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N)
    (hy : 0 ≤ y) {s₀ : ℕ} (hs₀ : ∀ s < s₀, y ≤ g ^ s * N) :
    y * (1 - 1 / N) ^ s₀ + ∑ s ∈ Finset.range s₀, (1 - 1 / N) ^ s * g ^ s ≤
      infTwoPointProphet g N y := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hr0 : 0 ≤ 1 - 1 / N := by
    have : 1 / N < 1 := div_lt_one hNpos |>.mpr hN
    linarith
  have hq0 : 0 ≤ 1 / N := le_of_lt (one_div_pos.mpr hNpos)
  have hsum := summable_infTwoPointProphet hg0 hg1 hN hy
  rw [infTwoPointProphet_def, ← hsum.sum_add_tsum_nat_add s₀, add_comm (y * (1 - 1 / N) ^ s₀)]
  refine add_le_add ?_ ?_
  · refine le_of_eq ?_
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rw [max_eq_right (hs₀ s hs), ← mul_assoc, twoPoint_highTerm_eq hNne s, mul_pow]
  · rw [← (hasSum_twoPoint_const_tail hN y s₀).tsum_eq]
    refine (hasSum_twoPoint_const_tail hN y s₀).summable.tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff s₀).mpr hsum)
    exact mul_le_mul_of_nonneg_left (le_max_left y _)
      (mul_nonneg (pow_nonneg hr0 _) hq0)

/-- Exact splitting formula for `infTwoPointProphet g N y` at the threshold index $s_0$ where
$y \le \widetilde{\gamma}^s N$ for $s < s_0$ and $\widetilde{\gamma}^s N \le y$ for $s \ge s_0$. -/
theorem infTwoPointProphet_eq_split {g N y : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N)
    (hy : 0 ≤ y) {s₀ : ℕ} (hs₀_lt : ∀ s < s₀, y ≤ g ^ s * N)
    (hs₀_ge : ∀ s ≥ s₀, g ^ s * N ≤ y) :
    infTwoPointProphet g N y =
      y * (1 - 1 / N) ^ s₀ + ∑ s ∈ Finset.range s₀, (1 - 1 / N) ^ s * g ^ s := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hsum := summable_infTwoPointProphet hg0 hg1 hN hy
  rw [infTwoPointProphet_def, ← hsum.sum_add_tsum_nat_add s₀, add_comm (y * (1 - 1 / N) ^ s₀)]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rw [max_eq_right (hs₀_lt s hs), ← mul_assoc, twoPoint_highTerm_eq hNne s, mul_pow]
  · rw [← (hasSum_twoPoint_const_tail hN y s₀).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [max_eq_left (hs₀_ge (k + s₀) (Nat.le_add_left s₀ k))]

/-- Asymptotic limit $\lim_{N \to \infty} \mathbb{E}[\mathrm{OPT}_\infty] =
y + (1 - \widetilde{\gamma})^{-1}$ for the two-point prophet benchmark. -/
theorem tendsto_infTwoPointProphet {g y : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hy : 0 ≤ y) :
    Tendsto (fun N : ℝ ↦ infTwoPointProphet g N y) atTop (𝓝 (y + (1 - g)⁻¹)) := by
  have hinv : Tendsto (fun N : ℝ ↦ 1 / N) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hr : Tendsto (fun N : ℝ ↦ 1 - 1 / N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases eq_or_lt_of_le hg0 with rfl | hgpos
    · have hlim0 :
          Tendsto (fun N : ℝ ↦ y * (1 - 1 / N) ^ 1 +
            ∑ s ∈ Finset.range 1, (1 - 1 / N) ^ s * (0 : ℝ) ^ s)
            atTop (𝓝 (y + (1 - 0)⁻¹)) := by
        simp only [pow_one, Finset.sum_range_one, pow_zero, mul_one]
        have h1 : Tendsto (fun N : ℝ ↦ y * (1 - 1 / N) + 1) atTop (𝓝 (y * 1 + 1)) :=
          (tendsto_const_nhds.mul hr).add tendsto_const_nhds
        simpa using h1
      filter_upwards [(tendsto_order.mp hlim0).1 a ha, eventually_gt_atTop (1 : ℝ),
        eventually_ge_atTop y] with N haN hN1 hNy
      refine lt_of_lt_of_le haN (le_infTwoPointProphet_of_le le_rfl zero_lt_one hN1 hy ?_)
      intro s hs
      have hs0 : s = 0 := Nat.lt_one_iff.mp hs
      subst hs0
      simpa using hNy
    · have hgeom_tendsto :
          Tendsto (fun M : ℕ ↦ y + ∑ s ∈ Finset.range M, g ^ s) atTop
            (𝓝 (y + (1 - g)⁻¹)) :=
        tendsto_const_nhds.add (hasSum_geometric_of_lt_one hg0 hg1).tendsto_sum_nat
      rcases ((tendsto_order.mp hgeom_tendsto).1 a ha).exists with ⟨M, hM⟩
      have hlimM :
          Tendsto (fun N : ℝ ↦ y * (1 - 1 / N) ^ M +
            ∑ s ∈ Finset.range M, (1 - 1 / N) ^ s * g ^ s)
            atTop (𝓝 (y + ∑ s ∈ Finset.range M, g ^ s)) := by
        have hfirst : Tendsto (fun N : ℝ ↦ y * (1 - 1 / N) ^ M) atTop (𝓝 y) := by
          simpa using tendsto_const_nhds.mul (hr.pow M)
        have hsecond :
            Tendsto (fun N : ℝ ↦ ∑ s ∈ Finset.range M, (1 - 1 / N) ^ s * g ^ s)
              atTop (𝓝 (∑ s ∈ Finset.range M, g ^ s)) := by
          clear hM hfirst
          induction M with
          | zero => simp
          | succ M ih =>
            simp only [Finset.sum_range_succ]
            have hterm : Tendsto (fun N : ℝ ↦ (1 - 1 / N) ^ M * g ^ M) atTop (𝓝 (g ^ M)) := by
              simpa using (hr.pow M).mul_const (g ^ M)
            exact ih.add hterm
        exact hfirst.add hsecond
      have hgM_pos : 0 < g ^ M := pow_pos hgpos M
      filter_upwards [(tendsto_order.mp hlimM).1 a hM, eventually_gt_atTop (1 : ℝ),
        eventually_ge_atTop (y / g ^ M)] with N haN hN1 hNy
      refine lt_of_lt_of_le haN (le_infTwoPointProphet_of_le hg0 hg1 hN1 hy ?_)
      intro s hs
      have hpow_le : g ^ M ≤ g ^ s :=
        pow_le_pow_of_le_one hg0 (le_of_lt hg1) (le_of_lt hs)
      have hy_le : y ≤ g ^ M * N := by
        rwa [div_le_iff₀ hgM_pos, mul_comm N (g ^ M)] at hNy
      have hN0 : 0 ≤ N := le_of_lt (lt_trans zero_lt_one hN1)
      exact le_trans hy_le (mul_le_mul_of_nonneg_right hpow_le hN0)
  · have hupper :
        Tendsto (fun N : ℝ ↦ y + infLimitCutoffReward g N) atTop (𝓝 (y + (1 - g)⁻¹)) :=
      tendsto_const_nhds.add (tendsto_infLimitCutoffReward hg0 hg1)
    filter_upwards [(tendsto_order.mp hupper).2 b hb, eventually_gt_atTop (1 : ℝ)] with N hbN hN1
    exact lt_of_le_of_lt (infTwoPointProphet_le_add_limit hg0 hg1 hN1 hy) hbN

/-- Limiting competitive ratio
$A(\alpha) = \frac{\alpha + 1}{\alpha + (1 - \widetilde{\gamma})^{-1}}$ of the immediate-cutoff
rule $\tau_1$ as $N \to \infty$. -/
noncomputable def infAsymptoticCR1 (g α : ℝ) : ℝ :=
  (α + 1) / (α + (1 - g)⁻¹)

theorem infAsymptoticCR1_def (g α : ℝ) :
    infAsymptoticCR1 g α = (α + 1) / (α + (1 - g)⁻¹) := by rfl

/-- Limiting competitive ratio $B(\alpha) =
\frac{(1 - \widetilde{\gamma})^{-1}}{\alpha + (1 - \widetilde{\gamma})^{-1}}$ of the
infinite-cutoff rule $\tau_\infty$ as $N \to \infty$. -/
noncomputable def infAsymptoticCRInf (g α : ℝ) : ℝ :=
  (1 - g)⁻¹ / (α + (1 - g)⁻¹)

theorem infAsymptoticCRInf_def (g α : ℝ) :
    infAsymptoticCRInf g α = (1 - g)⁻¹ / (α + (1 - g)⁻¹) := by rfl

/-- Worst-case two-point low-reward parameter
$y^\star = \frac{\widetilde{\gamma}}{1 - \widetilde{\gamma}}$ equalizing the limiting competitive
ratios of $\tau_1$ and $\tau_\infty$. -/
noncomputable def infWorstCaseY (g : ℝ) : ℝ :=
  g / (1 - g)

theorem infWorstCaseY_def (g : ℝ) :
    infWorstCaseY g = g / (1 - g) := by rfl

/-- For $\widetilde{\gamma} \in [0, 1)$, the worst-case parameter $y^\star$ is nonnegative. -/
theorem infWorstCaseY_nonneg {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    0 ≤ infWorstCaseY g := by
  rw [infWorstCaseY_def]
  exact div_nonneg hg0 (le_of_lt (sub_pos.mpr hg1))

/-- Identity $y^\star + 1 = (1 - \widetilde{\gamma})^{-1}$ for $\widetilde{\gamma} \ne 1$. -/
theorem infWorstCaseY_add_one {g : ℝ} (hg1 : g ≠ 1) :
    infWorstCaseY g + 1 = (1 - g)⁻¹ := by
  have hne : 1 - g ≠ 0 := sub_ne_zero.mpr hg1.symm
  rw [infWorstCaseY_def]
  field_simp
  ring

/-- At the worst-case parameter $y^\star = \widetilde{\gamma} / (1 - \widetilde{\gamma})$, the
limiting competitive ratio of $\tau_1$ equals $(1 + \widetilde{\gamma})^{-1}$. -/
theorem infAsymptoticCR1_infWorstCaseY {g : ℝ} (hg1 : g ≠ 1) :
    infAsymptoticCR1 g (infWorstCaseY g) = infThresholdBound g := by
  have hne : 1 - g ≠ 0 := sub_ne_zero.mpr hg1.symm
  rw [infAsymptoticCR1_def, infWorstCaseY_def, infThresholdBound_def]
  field_simp
  ring

/-- At the worst-case parameter $y^\star = \widetilde{\gamma} / (1 - \widetilde{\gamma})$, the
limiting competitive ratio of $\tau_\infty$ equals $(1 + \widetilde{\gamma})^{-1}$. -/
theorem infAsymptoticCRInf_infWorstCaseY {g : ℝ} (hg1 : g ≠ 1) :
    infAsymptoticCRInf g (infWorstCaseY g) = infThresholdBound g := by
  have hne : 1 - g ≠ 0 := sub_ne_zero.mpr hg1.symm
  rw [infAsymptoticCRInf_def, infWorstCaseY_def, infThresholdBound_def]
  field_simp
  ring

/-- Saddle-point property: for any $\widetilde{\gamma} \in [0, 1)$ and any parameter $\alpha \ge 0$,
$\max(A(\alpha), B(\alpha)) \ge (1 + \widetilde{\gamma})^{-1}$, so $y^\star =
\widetilde{\gamma} / (1 - \widetilde{\gamma})$ minimizes the limiting dynamic-programming
competitive ratio. -/
theorem infThresholdBound_le_max_infAsymptoticCR {g α : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hα : 0 ≤ α) :
    infThresholdBound g ≤ max (infAsymptoticCR1 g α) (infAsymptoticCRInf g α) := by
  have h1g : 0 < 1 - g := sub_pos.mpr hg1
  have h1g_inv : 0 < (1 - g)⁻¹ := inv_pos.mpr h1g
  have hdenom : 0 < α + (1 - g)⁻¹ := add_pos_of_nonneg_of_pos hα h1g_inv
  have h1pg : 0 < 1 + g := by linarith
  rcases le_total α (infWorstCaseY g) with hle | hge
  · refine le_trans ?_ (le_max_right _ _)
    rw [infThresholdBound_def, infAsymptoticCRInf_def, inv_eq_one_div,
      div_le_div_iff₀ h1pg hdenom]
    rw [infWorstCaseY_def, le_div_iff₀ h1g] at hle
    have hmul : (1 - g) * ((1 - g)⁻¹ * (1 + g)) = 1 + g := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1g), one_mul]
    have hmul2 : (1 - g) * (1 * (α + (1 - g)⁻¹)) = α * (1 - g) + 1 := by
      rw [one_mul, mul_add, mul_inv_cancel₀ (ne_of_gt h1g)]
      ring
    nlinarith
  · refine le_trans ?_ (le_max_left _ _)
    rw [infThresholdBound_def, infAsymptoticCR1_def, inv_eq_one_div,
      div_le_div_iff₀ h1pg hdenom]
    rw [infWorstCaseY_def, div_le_iff₀ h1g] at hge
    have hmul : (1 - g) * (1 * (α + (1 - g)⁻¹)) = α * (1 - g) + 1 := by
      rw [one_mul, mul_add, mul_inv_cancel₀ (ne_of_gt h1g)]
      ring
    nlinarith

/-- For any $\alpha \ge 0$ and $\widetilde{\gamma} \in [0, 1)$, the competitive ratio of $\tau_1$
on the two-point instance converges to `infAsymptoticCR1 g α` as $N \to \infty$. -/
theorem tendsto_infCutoffReward_one_div_infTwoPointProphet {g α : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hα : 0 ≤ α) :
    Tendsto (fun N : ℝ ↦ infCutoffReward g N α 1 / infTwoPointProphet g N α)
      atTop (𝓝 (infAsymptoticCR1 g α)) := by
  rw [infAsymptoticCR1_def]
  have hdenom_ne : α + (1 - g)⁻¹ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos hα (inv_pos.mpr (sub_pos.mpr hg1)))
  exact (tendsto_infCutoffReward_one g α).div (tendsto_infTwoPointProphet hg0 hg1 hα) hdenom_ne

/-- For any $\alpha \ge 0$ and $\widetilde{\gamma} \in [0, 1)$, the competitive ratio of
$\tau_\infty$ on the two-point instance converges to `infAsymptoticCRInf g α` as $N \to \infty$. -/
theorem tendsto_infLimitCutoffReward_div_infTwoPointProphet {g α : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hα : 0 ≤ α) :
    Tendsto (fun N : ℝ ↦ infLimitCutoffReward g N / infTwoPointProphet g N α)
      atTop (𝓝 (infAsymptoticCRInf g α)) := by
  rw [infAsymptoticCRInf_def]
  have hdenom_ne : α + (1 - g)⁻¹ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos hα (inv_pos.mpr (sub_pos.mpr hg1)))
  exact (tendsto_infLimitCutoffReward hg0 hg1).div
    (tendsto_infTwoPointProphet hg0 hg1 hα) hdenom_ne

/-- Strictly positive prophet benchmark on the two-point instance for $N > 1$ and $y \ge 0$. -/
theorem infTwoPointProphet_pos {g N y : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hN : 1 < N)
    (hy : 0 ≤ y) :
    0 < infTwoPointProphet g N y := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hsum := summable_infTwoPointProphet hg0 hg1 hN hy
  rw [infTwoPointProphet_def, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h0 : 0 < (1 - 1 / N) ^ 0 * (1 / N) * max y (g ^ 0 * N) := by
    simp only [pow_zero, one_mul]
    refine mul_pos (one_div_pos.mpr hNpos) ?_
    exact lt_of_lt_of_le hNpos (le_max_right y N)
  have htail : 0 ≤ ∑' k : ℕ, (1 - 1 / N) ^ (k + 1) * (1 / N) * max y (g ^ (k + 1) * N) := by
    refine tsum_nonneg fun k ↦ ?_
    have hr0 : 0 ≤ 1 - 1 / N := by
      have : 1 / N < 1 := div_lt_one hNpos |>.mpr hN
      linarith
    exact mul_nonneg (mul_nonneg (pow_nonneg hr0 _) (le_of_lt (one_div_pos.mpr hNpos)))
      (le_max_of_le_left hy)
  linarith

/-- On the worst-case two-point instance family $(N, y^\star)$, the optimal dynamic-programming
competitive ratio $\max(\mathbb{E}[X_{\tau_1}], \mathbb{E}[X_{\tau_\infty}]) /
\mathbb{E}[\mathrm{OPT}_\infty]$ converges to $(1 + \widetilde{\gamma})^{-1}$ as $N \to \infty$. -/
theorem tendsto_max_infCutoffReward_div_infTwoPointProphet_infWorstCaseY {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1) :
    Tendsto
      (fun N : ℝ ↦
        max (infCutoffReward g N (infWorstCaseY g) 1) (infLimitCutoffReward g N) /
          infTwoPointProphet g N (infWorstCaseY g))
      atTop (𝓝 (infThresholdBound g)) := by
  have hy : 0 ≤ infWorstCaseY g := infWorstCaseY_nonneg hg0 hg1
  have h1 := tendsto_infCutoffReward_one_div_infTwoPointProphet hg0 hg1 hy
  have h2 := tendsto_infLimitCutoffReward_div_infTwoPointProphet hg0 hg1 hy
  rw [infAsymptoticCR1_infWorstCaseY (ne_of_lt hg1)] at h1
  rw [infAsymptoticCRInf_infWorstCaseY (ne_of_lt hg1)] at h2
  have hmax := h1.max h2
  rw [max_self] at hmax
  refine hmax.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  have hopt_nonneg : 0 ≤ infTwoPointProphet g N (infWorstCaseY g) :=
    le_of_lt (infTwoPointProphet_pos hg0 hg1 hN hy)
  rcases le_total (infCutoffReward g N (infWorstCaseY g) 1) (infLimitCutoffReward g N) with
    hle | hge
  · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hopt_nonneg)]
  · rw [max_eq_left hge, max_eq_left (div_le_div_of_nonneg_right hge hopt_nonneg)]

/-- Analytic two-point instance existence: for every $\widetilde{\gamma} \in [0, 1)$ and
$\varepsilon > 0$, there exists $N > 1$ with $y^\star < N$ such that every cutoff reward
$\tau_K$, $\tau_\infty$, and any reward dominated by their maximum achieves ratio at most
$(1 + \widetilde{\gamma})^{-1} + \varepsilon$. -/
theorem exists_twoPoint_instance_cr_le_infThresholdBound_add {g ε : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1) (hε : 0 < ε) :
    ∃ N : ℝ, 1 < N ∧ infWorstCaseY g < N ∧
      0 < infTwoPointProphet g N (infWorstCaseY g) ∧
      (∀ K : ℕ, 1 ≤ K →
        infCutoffReward g N (infWorstCaseY g) K / infTwoPointProphet g N (infWorstCaseY g) ≤
          infThresholdBound g + ε) ∧
      infLimitCutoffReward g N / infTwoPointProphet g N (infWorstCaseY g) ≤
        infThresholdBound g + ε ∧
      (∀ rew : ℝ,
        rew ≤ max (infCutoffReward g N (infWorstCaseY g) 1) (infLimitCutoffReward g N) →
        rew / infTwoPointProphet g N (infWorstCaseY g) ≤ infThresholdBound g + ε) := by
  have hlim := tendsto_max_infCutoffReward_div_infTwoPointProphet_infWorstCaseY hg0 hg1
  have hlt : infThresholdBound g < infThresholdBound g + ε := lt_add_of_pos_right _ hε
  have hev := (tendsto_order.mp hlim).2 (infThresholdBound g + ε) hlt
  have hall :
      ∀ᶠ N : ℝ in atTop,
        1 < N ∧ infWorstCaseY g < N ∧
          max (infCutoffReward g N (infWorstCaseY g) 1) (infLimitCutoffReward g N) /
            infTwoPointProphet g N (infWorstCaseY g) < infThresholdBound g + ε := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (infWorstCaseY g), hev]
      with N hN1 hNy hcr
    exact ⟨hN1, hNy, hcr⟩
  rcases hall.exists with ⟨N, hN1, hNy, hcr⟩
  have hopt_pos : 0 < infTwoPointProphet g N (infWorstCaseY g) :=
    infTwoPointProphet_pos hg0 hg1 hN1 (infWorstCaseY_nonneg hg0 hg1)
  have hdom :
      ∀ rew : ℝ,
        rew ≤ max (infCutoffReward g N (infWorstCaseY g) 1) (infLimitCutoffReward g N) →
        rew / infTwoPointProphet g N (infWorstCaseY g) ≤ infThresholdBound g + ε := by
    intro rew hrew
    exact le_trans (div_le_div_of_nonneg_right hrew (le_of_lt hopt_pos)) (le_of_lt hcr)
  refine ⟨N, hN1, hNy, hopt_pos, ?_, ?_, hdom⟩
  · intro K hK
    exact hdom _ (infCutoffReward_le_max_one_limit hg0 hg1 hN1 hK)
  · exact hdom _ (le_max_right _ _)

/-- Discontinuous stationarity-boundary breakdown corollary: as $\widetilde{\gamma}_m \to 1$ and
$\varepsilon_m \to 0$, the infinite-horizon upper bound $\frac{1}{1 + \widetilde{\gamma}_m} +
\varepsilon_m$ converges to $1 / 2$. -/
theorem tendsto_infThresholdBound_add_at_one {g_m ε_m : ℕ → ℝ}
    (hg : Tendsto g_m atTop (𝓝 1)) (hε : Tendsto ε_m atTop (𝓝 0)) :
    Tendsto (fun m ↦ infThresholdBound (g_m m) + ε_m m) atTop (𝓝 (1 / 2)) := by
  have hbound : Tendsto (fun m ↦ infThresholdBound (g_m m)) atTop (𝓝 (1 / 2)) := by
    simp only [infThresholdBound_def]
    have hadd : Tendsto (fun m ↦ 1 + g_m m) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add hg
    have hinv : Tendsto (fun m ↦ (1 + g_m m)⁻¹) atTop (𝓝 (1 + 1)⁻¹) :=
      hadd.inv₀ (by norm_num)
    have hhalf : (1 + 1 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rwa [hhalf] at hinv
  have hsum := hbound.add hε
  rwa [add_zero] at hsum

end Papers.arxiv_2606_30118
