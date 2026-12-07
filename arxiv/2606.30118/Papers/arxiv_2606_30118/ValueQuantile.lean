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

public import Papers.arxiv_2606_30118.StaticValueAnalysis
public import Papers.arxiv_2606_30118.ValueQuantileFinite
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Strict Separation Between Static-Value and Single-Quantile Threshold Policies

This module completes Proposition 10 of
`arXiv:2606.30118v2` (`comparision_value_quantile.tex`, Appendix A.1), proving that on the
canonical two-point discounted i.i.d. reward process with `twoPointUniformMeasure`, **every**
sequence of static observed-value threshold rules `staticValueStoppingTime` with arbitrary
thresholds and tie-breaking probabilities has asymptotic competitive ratio strictly below
`canonicalThresholdBound g S`:

1. **Asymptotic convergence across all regimes of $m_k p_k \in [0, \infty]$**:
   - `tendsto_one_sub_pow_of_mul_tendsto`, `tendsto_one_sub_pow_div_mul`,
     `tendsto_staticValueFiniteRewardBound`, and
     `tendsto_staticValueFiniteRewardBound_div_dpTwoPointProphet` for
     $m_k p_k \to x \in [0, \infty)$.
   - `tendsto_staticValueFiniteRewardBound_div_dpTwoPointProphet_atTop` for $m_k p_k \to \infty$.
2. **Unconditional Proposition 10**:
   - `limsup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound`,
     `limsup_sSup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound`, and
     `proposition_10_static_value_dominated_by_quantile`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_30118.tendsto_staticValueFiniteRewardBound_div_dpTwoPointProphet`
- `Papers.arxiv_2606_30118.tendsto_staticValueFiniteRewardBound_div_dpTwoPointProphet_atTop`
- `Papers.arxiv_2606_30118.proposition_10_static_value_dominated_by_quantile`,
  `limsup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound`, and
  `limsup_sSup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound`

## Source correspondence

- `comparision_value_quantile.tex` (Appendix A.1, Proposition 10, lines 4–199).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Asymptotic convergence of `staticValueFiniteRewardBound` over $[0, \infty]$ -/

private theorem tendsto_zero_of_mul_tendsto {m : ℕ → ℕ} {p : ℕ → ℝ} {x : ℝ}
    (hm : Tendsto m atTop atTop) (hmp : Tendsto (fun k ↦ (m k : ℝ) * p k) atTop (𝓝 x)) :
    Tendsto p atTop (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ ((m k : ℝ) * p k) * (m k : ℝ)⁻¹) atTop (𝓝 (x * 0)) :=
    hmp.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm))
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with k hk
  have hne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  field_simp

private theorem geom_sum_one_sub_div {m : ℕ} {p : ℝ} (hp : p ≠ 0) :
    (1 - (1 - p) ^ m) / p = ∑ i ∈ Finset.range m, (1 - p) ^ i := by
  rw [geom_sum_eq (by intro h; apply hp; linarith), show (1 - p) - 1 = -p by ring]
  ring

private theorem inv_add_sum_Ico_decayAvg (g : ℝ) {S : ℕ} (hS : 0 < S) :
    (S : ℝ)⁻¹ + ∑ s ∈ Finset.Ico 1 S, g ^ s * (S : ℝ)⁻¹ = canonicalDecayAvg g S := by
  have hIco : Finset.range S = insert 0 (Finset.Ico 1 S) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [canonicalDecayAvg_def, div_eq_mul_inv, Finset.sum_mul, hIco,
    Finset.sum_insert (by simp), pow_zero, one_mul]

/-- If $m_k \to \infty$ and $m_k p_k \to x \ge 0$ with $p_k > 0$, then $(1 - p_k)^{m_k} \to
e^{-x}$. -/
theorem tendsto_one_sub_pow_of_mul_tendsto {m : ℕ → ℕ} {p : ℕ → ℝ} {x : ℝ}
    (hm : Tendsto m atTop atTop) (hp_pos : ∀ᶠ k in atTop, 0 < p k)
    (hmp : Tendsto (fun k ↦ (m k : ℝ) * p k) atTop (𝓝 x)) :
    Tendsto (fun k ↦ (1 - p k) ^ (m k)) atTop (𝓝 (Real.exp (-x))) := by
  have hp_zero := tendsto_zero_of_mul_tendsto hm hmp
  have hp_nhdsNE : Tendsto (fun k ↦ -p k) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hp_zero.neg) ?_
    filter_upwards [hp_pos] with k hk
    exact Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (ne_of_gt hk))
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log (1 + u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.log_one] using hderiv.tendsto_slope_zero
  have hprod :
      Tendsto (fun k ↦ -((m k : ℝ) * p k) * ((-p k)⁻¹ * Real.log (1 + -p k)))
        atTop (𝓝 (-x * 1)) :=
    hmp.neg.mul (hslope.comp hp_nhdsNE)
  rw [mul_one] at hprod
  refine ((Real.continuous_exp.tendsto (-x)).comp hprod).congr' ?_
  filter_upwards [hp_pos, hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with k hpk0 hpk1
  have hpk_ne : p k ≠ 0 := ne_of_gt hpk0
  have hbase_pos : 0 < 1 - p k := by linarith
  simp only [Function.comp_apply, ← sub_eq_add_neg]
  have hcancel :
      -((m k : ℝ) * p k) * ((-p k)⁻¹ * Real.log (1 - p k)) = Real.log (1 - p k) * (m k : ℝ) := by
    field_simp
  rw [hcancel, ← Real.rpow_def_of_pos hbase_pos, Real.rpow_natCast]

/-- If $m_k \to \infty$ and $m_k p_k \to x \ge 0$ with $p_k > 0$, then
$\frac{1 - (1 - p_k)^{m_k}}{m_k p_k}$ converges to $1$ if $x = 0$ and to $\frac{1 - e^{-x}}{x}$ if
$x \ne 0$. -/
theorem tendsto_one_sub_pow_div_mul {m : ℕ → ℕ} {p : ℕ → ℝ} {x : ℝ}
    (hm : Tendsto m atTop atTop) (hp_pos : ∀ᶠ k in atTop, 0 < p k)
    (hmp : Tendsto (fun k ↦ (m k : ℝ) * p k) atTop (𝓝 x)) :
    Tendsto (fun k ↦ (1 - (1 - p k) ^ (m k)) / ((m k : ℝ) * p k)) atTop
      (𝓝 (if x = 0 then 1 else (1 - Real.exp (-x)) / x)) := by
  have hpow := tendsto_one_sub_pow_of_mul_tendsto hm hp_pos hmp
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    have hp_zero := tendsto_zero_of_mul_tendsto hm hmp
    rw [neg_zero, Real.exp_zero] at hpow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow tendsto_const_nhds ?_ ?_
    · filter_upwards [hm.eventually_gt_atTop 0, hp_pos,
        hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hmk hpk0 hpk1
      have hmk_pos : 0 < (m k : ℝ) := Nat.cast_pos.mpr hmk
      have hrew : (1 - (1 - p k) ^ (m k)) / ((m k : ℝ) * p k) =
          ((1 - (1 - p k) ^ (m k)) / p k) / (m k : ℝ) := by rw [div_div, mul_comm]
      rw [hrew, geom_sum_one_sub_div (ne_of_gt hpk0), le_div_iff₀ hmk_pos, mul_comm]
      calc (m k : ℝ) * (1 - p k) ^ (m k)
          = ∑ _i ∈ Finset.range (m k), (1 - p k) ^ (m k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range (m k), (1 - p k) ^ i :=
            Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one (by linarith) (by linarith)
              (le_of_lt (Finset.mem_range.mp hi))
    · filter_upwards [hm.eventually_gt_atTop 0, hp_pos,
        hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hmk hpk0 hpk1
      have hmk_pos : 0 < (m k : ℝ) := Nat.cast_pos.mpr hmk
      have hrew : (1 - (1 - p k) ^ (m k)) / ((m k : ℝ) * p k) =
          ((1 - (1 - p k) ^ (m k)) / p k) / (m k : ℝ) := by rw [div_div, mul_comm]
      rw [hrew, geom_sum_one_sub_div (ne_of_gt hpk0), div_le_iff₀ hmk_pos, one_mul]
      calc ∑ i ∈ Finset.range (m k), (1 - p k) ^ i
          ≤ ∑ _i ∈ Finset.range (m k), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (by linarith) (by linarith)
        _ = (m k : ℝ) := by simp
  · simp only [hx, ↓reduceIte]
    exact (tendsto_const_nhds.sub hpow).div hmp hx

private theorem canonicalDecayAvg_mul_staticValueRatioRate {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≠ 1)
    {S : ℕ} (hS : 0 < S) :
    canonicalDecayAvg g S * staticValueRatioRate g S = (S : ℝ)⁻¹ := by
  have hSr_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  have hgS_ne : g ^ S ≠ 1 := by
    intro h
    rcases eq_or_lt_of_le hg0 with rfl | _
    · rw [zero_pow (Nat.ne_of_gt hS)] at h; exact zero_ne_one h
    · exact hg1 ((pow_eq_one_iff_of_nonneg hg0 (Nat.ne_of_gt hS)).mp h)
  have h1gS : 1 - g ^ S ≠ 0 := sub_ne_zero.mpr hgS_ne.symm
  have h1g : 1 - g ≠ 0 := sub_ne_zero.mpr hg1.symm
  rw [canonicalDecayAvg_eq_of_ne_one hg1 S, staticValueRatioRate_def]
  field_simp

private theorem tail_sum_staticValue {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≠ 1) {S : ℕ} (hS : 0 < S)
    {m : ℕ} (hm : 0 < m) :
    ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m : ℝ) / ((S * m : ℕ) : ℝ)) =
      canonicalDecayAvg g S * (1 - staticValueRatioRate g S) := by
  have hSr_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hCr := canonicalDecayAvg_mul_staticValueRatioRate hg0 hg1 hS
  have hsum_all := inv_add_sum_Ico_decayAvg g hS
  have hrew :
      ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m : ℝ) / ((S * m : ℕ) : ℝ)) =
        ∑ s ∈ Finset.Ico 1 S, g ^ s * (S : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_mul]; field_simp
  rw [hrew]; linarith

/-- As $m_k \to \infty$ with $m_k p_k \to x \ge 0$ ($p_k > 0$) and $y = c_{\widetilde{\gamma}} z$,
the finite-$n$ bound `staticValueFiniteRewardBound g S (m k) (S * m k) y (p k)`
converges to $c_{\widetilde{\gamma}} (z a(x) + b_{r_{g, S}}(x))$. -/
theorem tendsto_staticValueFiniteRewardBound {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≠ 1)
    {S : ℕ} (hS : 0 < S) (z : ℝ) {m : ℕ → ℕ} {p : ℕ → ℝ} {x : ℝ}
    (hm : Tendsto m atTop atTop) (hp_pos : ∀ᶠ k in atTop, 0 < p k)
    (hmp : Tendsto (fun k ↦ (m k : ℝ) * p k) atTop (𝓝 x)) :
    let C := canonicalDecayAvg g S
    let r := staticValueRatioRate g S
    Tendsto
      (fun k ↦ staticValueFiniteRewardBound g S (m k) (S * m k) (C * z) (p k))
      atTop (𝓝 (C * (z * staticValueA x + staticValueB r x))) := by
  intro C r
  have hSr_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  have hCr : C * r = (S : ℝ)⁻¹ := canonicalDecayAvg_mul_staticValueRatioRate hg0 hg1 hS
  have hpow := tendsto_one_sub_pow_of_mul_tendsto hm hp_pos hmp
  have hquot := tendsto_one_sub_pow_div_mul hm hp_pos hmp
  have hterm1 : Tendsto (fun k ↦ (C * z) * (1 - (1 - p k) ^ (m k))) atTop
      (𝓝 (C * z * staticValueA x)) := by
    rw [staticValueA_def]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (C * z)
  have hterm2 :
      Tendsto (fun k ↦ (1 / ((S * m k : ℕ) : ℝ)) * ((1 - (1 - p k) ^ (m k)) / p k)) atTop
        (𝓝 (C * r * (if x = 0 then 1 else (1 - Real.exp (-x)) / x))) := by
    refine (hquot.const_mul (C * r)).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with k hmk
    have hmk_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmk)
    rw [hCr, Nat.cast_mul]; field_simp
  have hterm3 :
      Tendsto
        (fun k ↦ (1 - p k) ^ (m k) *
          ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m k : ℝ) / ((S * m k : ℕ) : ℝ)))
        atTop (𝓝 (Real.exp (-x) * (C * (1 - r)))) := by
    refine (hpow.mul_const (C * (1 - r))).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with k hmk
    rw [tail_sum_staticValue hg0 hg1 hS hmk]
  have hsum := (hterm1.add hterm2).add hterm3
  have htarget_eq :
      C * z * staticValueA x + C * r * (if x = 0 then 1 else (1 - Real.exp (-x)) / x) +
        Real.exp (-x) * (C * (1 - r)) =
        C * (z * staticValueA x + staticValueB r x) := by
    rw [staticValueB_def]; split_ifs with hx0
    · subst hx0; simp [Real.exp_zero]; ring
    · ring
  rw [htarget_eq] at hsum
  exact hsum.congr fun k ↦
    (staticValueFiniteRewardBound_def g S (m k) (S * m k) (C * z) (p k)).symm

/-- As $m_k \to \infty$ with $m_k p_k \to x \ge 0$ ($p_k > 0$) and $y = c_{\widetilde{\gamma}} z$
($z \ge 0$), the finite-$n$ bound ratio `staticValueFiniteRewardBound / dpTwoPointProphet`
converges to `staticValueCRFun (staticValueRatioRate g S) z x`. -/
theorem tendsto_staticValueFiniteRewardBound_div_dpTwoPointProphet
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≠ 1) {S : ℕ} (hS : 0 < S) {z : ℝ} (hz : 0 ≤ z)
    {m : ℕ → ℕ} {p : ℕ → ℝ} {x : ℝ} (hm : Tendsto m atTop atTop)
    (hp_pos : ∀ᶠ k in atTop, 0 < p k)
    (hmp : Tendsto (fun k ↦ (m k : ℝ) * p k) atTop (𝓝 x)) :
    let C := canonicalDecayAvg g S
    let r := staticValueRatioRate g S
    Tendsto
      (fun k ↦ staticValueFiniteRewardBound g S (m k) (S * m k) (C * z) (p k) /
        dpTwoPointProphet g S (m k) (S * m k) (C * z))
      atTop (𝓝 (staticValueCRFun r z x)) := by
  intro C r
  have hC_pos : 0 < C := canonicalDecayAvg_pos hg0 hS
  have hnum := tendsto_staticValueFiniteRewardBound hg0 hg1 hS z hm hp_pos hmp
  have hden : Tendsto (fun k ↦ dpTwoPointProphet g S (m k) (S * m k) (C * z)) atTop
      (𝓝 (C * (z + 1))) := by
    have h1 := (tendsto_dpTwoPointProphet g hS (C * z)).comp hm
    rwa [show C * z + C = C * (z + 1) by ring] at h1
  have hdiv := hnum.div hden (ne_of_gt (mul_pos hC_pos (add_pos_of_nonneg_of_pos hz zero_lt_one)))
  rwa [show C * (z * staticValueA x + staticValueB r x) / (C * (z + 1)) =
      staticValueCRFun r z x by
    rw [staticValueCRFun_def, mul_div_mul_left _ _ (ne_of_gt hC_pos)]] at hdiv

/-- As $m_k \to \infty$ with $0 < p_k \le 1$ and $m_k p_k \to \infty$, $(1 - p_k)^{m_k} \to 0$
and `staticValueFiniteRewardBound / dpTwoPointProphet` converges to $z / (z + 1)$. -/
theorem tendsto_staticValueFiniteRewardBound_div_dpTwoPointProphet_atTop
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≠ 1) {S : ℕ} (hS : 0 < S) {z : ℝ} (hz : 0 ≤ z)
    {m : ℕ → ℕ} {p : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hp_bounds : ∀ᶠ k in atTop, 0 < p k ∧ p k ≤ 1)
    (hmp : Tendsto (fun k ↦ (m k : ℝ) * p k) atTop atTop) :
    let C := canonicalDecayAvg g S
    Tendsto
      (fun k ↦ staticValueFiniteRewardBound g S (m k) (S * m k) (C * z) (p k) /
        dpTwoPointProphet g S (m k) (S * m k) (C * z))
      atTop (𝓝 (z / (z + 1))) := by
  intro C
  have hC_pos : 0 < C := canonicalDecayAvg_pos hg0 hS
  have hSr_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hpow_zero : Tendsto (fun k ↦ (1 - p k) ^ (m k)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmp))
    · filter_upwards [hp_bounds] with k hpk; exact pow_nonneg (sub_nonneg.mpr hpk.2) _
    · filter_upwards [hp_bounds] with k hpk
      have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hpk.2) (Real.one_sub_le_exp_neg (p k)) (m k)
      rw [← Real.exp_nat_mul] at h1
      rwa [show (m k : ℝ) * (-p k) = -((m k : ℝ) * p k) by ring] at h1
  have hterm2_zero :
      Tendsto (fun k ↦ (1 / ((S * m k : ℕ) : ℝ)) * ((1 - (1 - p k) ^ (m k)) / p k))
        atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop hSr_pos hmp))
    · filter_upwards [hm.eventually_gt_atTop 0, hp_bounds] with k _ hpk
      have h1 : (1 - p k) ^ (m k) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hpk.2) (by linarith [hpk.1])
      exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr h1) (le_of_lt hpk.1))
    · filter_upwards [hm.eventually_gt_atTop 0, hp_bounds,
        hmp.eventually_gt_atTop 0] with k _ hpk _
      have h1_nonneg : 0 ≤ (1 - p k) ^ (m k) := pow_nonneg (sub_nonneg.mpr hpk.2) _
      have hle1 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith : 1 - (1 - p k) ^ (m k) ≤ 1) (le_of_lt hpk.1))
        (by positivity : 0 ≤ 1 / ((S * m k : ℕ) : ℝ))
      refine le_trans hle1 (le_of_eq ?_)
      dsimp only [Function.comp_apply]
      rw [Nat.cast_mul, one_div_mul_one_div, mul_assoc, one_div]
  let r := staticValueRatioRate g S
  have hterm1 : Tendsto (fun k ↦ (C * z) * (1 - (1 - p k) ^ (m k))) atTop (𝓝 (C * z)) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_zero).const_mul (C * z)
  have hterm3 :
      Tendsto
        (fun k ↦ (1 - p k) ^ (m k) *
          ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m k : ℝ) / ((S * m k : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (1 - p k) ^ (m k) * (C * (1 - r))) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow_zero.mul_const (C * (1 - r))
    refine h0.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with k hmk
    rw [tail_sum_staticValue hg0 hg1 hS hmk]
  have hnum :
      Tendsto (fun k ↦ staticValueFiniteRewardBound g S (m k) (S * m k) (C * z) (p k))
        atTop (𝓝 (C * z)) := by
    have hsum := by simpa only [add_zero] using (hterm1.add hterm2_zero).add hterm3
    exact hsum.congr fun k ↦
      (staticValueFiniteRewardBound_def g S (m k) (S * m k) (C * z) (p k)).symm
  have hden : Tendsto (fun k ↦ dpTwoPointProphet g S (m k) (S * m k) (C * z)) atTop
      (𝓝 (C * (z + 1))) := by
    have h1 := (tendsto_dpTwoPointProphet g hS (C * z)).comp hm
    rwa [show C * z + C = C * (z + 1) by ring] at h1
  have hdiv := hnum.div hden
    (ne_of_gt (mul_pos hC_pos (add_pos_of_nonneg_of_pos hz zero_lt_one)))
  rwa [mul_div_mul_left _ _ (ne_of_gt hC_pos)] at hdiv

/-! ### Unconditional Proposition 10 -/

private theorem exists_subseq_tendsto_atTop_or_nhds (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (x ∘ φ) atTop atTop ∨ ∃ x₀ : ℝ, 0 ≤ x₀ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀)) := by
  by_cases hbound : ∃ M : ℝ, ∀ k, x k ≤ M
  · rcases hbound with ⟨M, hM⟩
    rcases (isCompact_Icc (a := (0 : ℝ)) (b := M)).isSeqCompact.subseq_of_frequently_in
        (Frequently.of_forall fun k ↦ ⟨hx k, hM k⟩) with ⟨x₀, hx₀, φ, hφ, hlim⟩
    exact ⟨φ, hφ, Or.inr ⟨x₀, hx₀.1, hlim⟩⟩
  · have hfreq : ∀ n : ℕ, ∃ k ≥ n, (n : ℝ) ≤ x k := fun n ↦ by
      by_contra hnone; push Not at hnone
      have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      refine hbound ⟨max (n : ℝ) ((Finset.range (n + 1)).sup' hne x), fun k ↦ ?_⟩
      by_cases hk : k < n + 1
      · exact le_trans (Finset.le_sup' x (Finset.mem_range.mpr hk)) (le_max_right _ _)
      · exact le_trans (le_of_lt (hnone k (by omega))) (le_max_left _ _)
    choose next hnext using fun p : ℕ × ℕ ↦ hfreq (max p.1 p.2)
    let g : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) fun n prev ↦ next (n + 1, prev + 1)
    have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (le_trans (le_max_right _ _) (hnext (n + 1, g n + 1)).1)
    have hg_ge : ∀ n : ℕ, (n : ℝ) ≤ x (g n) := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ k =>
          exact le_trans (by exact_mod_cast le_max_left (k + 1) (g k + 1))
            (hnext (k + 1, g k + 1)).2
    exact ⟨g, hg_mono, Or.inl (tendsto_atTop_mono hg_ge tendsto_natCast_atTop_atTop)⟩

private theorem staticValueFiniteRewardBound_le_uniform {g : ℝ} (hg0 : 0 ≤ g) (_hg1 : g ≤ 1)
    {S m : ℕ} (hS : 0 < S) (hm : 0 < m) {y p₀ : ℝ} (hy0 : 0 ≤ y) (hp0 : 0 < p₀)
    (hp1 : p₀ ≤ 1) :
    staticValueFiniteRewardBound g S m (S * m) y p₀ ≤ y + canonicalDecayAvg g S := by
  have h1_sub_nonneg : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp1
  have h1_sub_le1 : 1 - p₀ ≤ 1 := by linarith
  have hpow_le1 : (1 - p₀) ^ m ≤ 1 := pow_le_one₀ h1_sub_nonneg h1_sub_le1
  have hterm1 : y * (1 - (1 - p₀) ^ m) ≤ y :=
    mul_le_of_le_one_right hy0 (by linarith [pow_nonneg h1_sub_nonneg m])
  have hgeom_le : (1 - (1 - p₀) ^ m) / p₀ ≤ (m : ℝ) := by
    rw [geom_sum_one_sub_div (ne_of_gt hp0)]
    calc ∑ i ∈ Finset.range m, (1 - p₀) ^ i
        ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ h1_sub_nonneg h1_sub_le1
      _ = (m : ℝ) := by simp
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hterm2 : (1 / ((S * m : ℕ) : ℝ)) * ((1 - (1 - p₀) ^ m) / p₀) ≤ (S : ℝ)⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_left hgeom_le (by positivity)) (le_of_eq ?_)
    rw [Nat.cast_mul]; field_simp
  have htail_nonneg : 0 ≤ ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m : ℝ) / ((S * m : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hg0 s) (by positivity)
  have hterm3 :
      (1 - p₀) ^ m * ∑ s ∈ Finset.Ico 1 S, g ^ s * ((m : ℝ) / ((S * m : ℕ) : ℝ)) ≤
        ∑ s ∈ Finset.Ico 1 S, g ^ s * (S : ℝ)⁻¹ := by
    refine le_trans (mul_le_of_le_one_left htail_nonneg hpow_le1) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Nat.cast_mul]; field_simp
  have hC := inv_add_sum_Ico_decayAvg g hS
  rw [staticValueFiniteRewardBound_def]
  linarith

private theorem staticValue_canonical_params_pos {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    {S : ℕ} (hS : 2 ≤ S) :
    0 < S ∧
      0 < staticValueRatioRate g S ∧ staticValueRatioRate g S < 1 ∧
      0 < staticValueStationaryY (staticValueRatioRate g S) (staticValueRatioRate g S) ∧
      0 < canonicalDecayAvg g S ∧
      0 < canonicalDecayAvg g S *
        staticValueStationaryY (staticValueRatioRate g S) (staticValueRatioRate g S) := by
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_two hS
  have hr_bounds := staticValueRatioRate_bounds hg0 hg1 hS
  have hr0 : 0 < staticValueRatioRate g S :=
    lt_trans (inv_pos.mpr (Nat.cast_pos.mpr hS_pos)) hr_bounds.1
  have hr1 : staticValueRatioRate g S < 1 := hr_bounds.2
  have hz₀_pos : 0 < staticValueStationaryY (staticValueRatioRate g S) (staticValueRatioRate g S) :=
    staticValueStationaryY_self_pos hr0 (lt_trans hr1 one_lt_two)
  have hC_pos : 0 < canonicalDecayAvg g S := canonicalDecayAvg_pos (le_of_lt hg0) hS_pos
  exact ⟨hS_pos, hr0, hr1, hz₀_pos, hC_pos, mul_pos hC_pos hz₀_pos⟩

private theorem tendsto_decay_mul_horizon_canonical {g : ℝ} (hg0 : 0 < g) {S : ℕ} (hS : 0 < S)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun k ↦ g ^ (S - 1) * ((S * m k : ℕ) : ℝ)) atTop atTop :=
  Filter.Tendsto.const_mul_atTop (pow_pos hg0 (S - 1)) <| by
    simp only [Nat.cast_mul]
    exact Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hS) (tendsto_natCast_atTop_atTop.comp hm)

private theorem eventually_competitiveRatio_staticValue_bounds
    {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {S : ℕ} (hS : 2 ≤ S)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    let y := canonicalDecayAvg g S *
      staticValueStationaryY (staticValueRatioRate g S) (staticValueRatioRate g S)
    ∀ᶠ k in atTop, ∀ α ρ : ℝ,
      0 ≤ competitiveRatio
          (twoPointUniformMeasure (1 / ((S * m k : ℕ) : ℝ) ^ 2))
          (decayedReward (fun _ ↦ g) (fun _ ↦ m k) S
            (twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y))
          (S * m k)
          (staticValueStoppingTime
            (decayedReward (fun _ ↦ g) (fun _ ↦ m k) S
              (twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y))
            twoPointCanonicalUnif α ρ (S * m k)) ∧
      competitiveRatio
          (twoPointUniformMeasure (1 / ((S * m k : ℕ) : ℝ) ^ 2))
          (decayedReward (fun _ ↦ g) (fun _ ↦ m k) S
            (twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y))
          (S * m k)
          (staticValueStoppingTime
            (decayedReward (fun _ ↦ g) (fun _ ↦ m k) S
              (twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y))
            twoPointCanonicalUnif α ρ (S * m k)) ≤ 2 := by
  intro y
  rcases staticValue_canonical_params_pos hg0 hg1 hS with
    ⟨hS_pos, _, _, _, hC_pos, hy_pos⟩
  have hSm_atTop := tendsto_decay_mul_horizon_canonical hg0 hS_pos hm
  have hden_ev : ∀ᶠ k in atTop, (y + canonicalDecayAvg g S) / 2 <
      dpTwoPointProphet g S (m k) (S * m k) y :=
    ((tendsto_dpTwoPointProphet g hS_pos y).comp hm).eventually (lt_mem_nhds (by linarith))
  filter_upwards [hm.eventually_gt_atTop 0, hSm_atTop.eventually_gt_atTop y, hden_ev] with
    k hmk hyn hden α ρ
  have hk := competitiveRatio_staticValueStoppingTime_le_canonical hg0 hg1 hS hmk hy_pos hyn α ρ
  have hnum_le := staticValueFiniteRewardBound_le_uniform (le_of_lt hg0) (le_of_lt hg1)
    hS_pos hmk (le_of_lt hy_pos) hk.2.1.1 hk.2.1.2
  have hfrac_le := div_le_div₀ (by positivity) hnum_le (by positivity) (le_of_lt hden)
  refine ⟨hk.1, le_trans hk.2.2 (le_trans hfrac_le (le_of_eq ?_))⟩
  dsimp only [y]
  have hne : canonicalDecayAvg g S *
      staticValueStationaryY (staticValueRatioRate g S) (staticValueRatioRate g S) +
      canonicalDecayAvg g S ≠ 0 := by positivity
  field_simp

/-- **Proposition 10** (`comparision_value_quantile.tex`), canonical two-point uniform product
space form:
fix any $S \ge 2$, common decay factor $g \in (0, 1)$, and equal phase lengths $m_k \to \infty$.
On `twoPointUniformMeasure (1 / (S * m_k)^2)` at
$y = c_{\widetilde{\gamma}} z_0(r_{\widetilde{\gamma}, S})$, **every** sequence of static
observed-value threshold policies `staticValueStoppingTime (X k) U (α k) (ρ k) (S * m_k)`
with arbitrary thresholds $\alpha_k \in \mathbb{R}$ and tie-breaking parameters
$\rho_k \in \mathbb{R}$ satisfies
$\limsup_{k \to \infty} \mathrm{CR}_{S m_k} \le Q(r_{\widetilde{\gamma}, S}) <
R_q(\widetilde{\gamma}, S)$. -/
theorem limsup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound
    {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {S : ℕ} (hS : 2 ≤ S)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (α ρ : ℕ → ℝ) :
    let r := staticValueRatioRate g S
    let z₀ := staticValueStationaryY r r
    let y := canonicalDecayAvg g S * z₀
    let μ := fun k ↦ twoPointUniformMeasure (1 / ((S * m k : ℕ) : ℝ) ^ 2)
    let U := twoPointCanonicalUnif
    let X := fun k ↦ decayedReward (fun _ ↦ g) (fun _ ↦ m k) S
      (twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y)
    let τ := fun k ↦ staticValueStoppingTime (X k) U (α k) (ρ k) (S * m k)
    Filter.limsup (fun k ↦ competitiveRatio (μ k) (X k) (S * m k) (τ k)) atTop ≤
      staticValueUpperBound r ∧
    Filter.limsup (fun k ↦ competitiveRatio (μ k) (X k) (S * m k) (τ k)) atTop <
      canonicalThresholdBound g S := by
  intro r z₀ y μ U X τ
  rcases staticValue_canonical_params_pos hg0 hg1 hS with
    ⟨hS_pos, hr0, hr1, hz₀_pos, _, hy_pos⟩
  let CR := fun k ↦ competitiveRatio (μ k) (X k) (S * m k) (τ k)
  let p := fun k ↦ staticValueEffectiveProb (μ k) (X k) U (S * m k) y (α k) (ρ k)
  have hSm_atTop := tendsto_decay_mul_horizon_canonical hg0 hS_pos hm
  have hfin_ev :
      ∀ᶠ k in atTop,
        0 ≤ CR k ∧ (0 < p k ∧ p k ≤ 1) ∧
          CR k ≤ staticValueFiniteRewardBound g S (m k) (S * m k) y (p k) /
            dpTwoPointProphet g S (m k) (S * m k) y := by
    filter_upwards [hm.eventually_gt_atTop 0, hSm_atTop.eventually_gt_atTop y] with k hmk hyn
    exact competitiveRatio_staticValueStoppingTime_le_canonical hg0 hg1 hS hmk hy_pos hyn
      (α k) (ρ k)
  have hEv := eventually_competitiveRatio_staticValue_bounds hg0 hg1 hS hm
  have hCR_cobdd : atTop.IsCoboundedUnder (· ≤ ·) CR :=
    ⟨0, fun _ hb ↦ ((hEv.and (Filter.eventually_map.mp hb)).exists).elim fun _ hk ↦
      le_trans (hk.1 _ _).1 hk.2⟩
  have hlimsup_le : Filter.limsup CR atTop ≤ staticValueUpperBound r := by
    by_contra hgt
    let b := staticValueUpperBound r + (Filter.limsup CR atTop - staticValueUpperBound r) / 2
    have hb_gt : staticValueUpperBound r < b := by dsimp [b]; linarith [lt_of_not_ge hgt]
    have hb_lt : b < Filter.limsup CR atTop := by dsimp [b]; linarith [lt_of_not_ge hgt]
    rcases Filter.extraction_of_frequently_atTop
        (Filter.frequently_lt_of_lt_limsup hCR_cobdd hb_lt) with ⟨ψ, hψ_mono, hψ_lt⟩
    let x_seq : ℕ → ℝ := fun k ↦ if 0 ≤ p (ψ k) then (m (ψ k) : ℝ) * p (ψ k) else 0
    have hx_nn : ∀ k, 0 ≤ x_seq k := fun k ↦ by
      dsimp [x_seq]; split_ifs with h
      · exact mul_nonneg (Nat.cast_nonneg _) h
      · exact le_rfl
    rcases exists_subseq_tendsto_atTop_or_nhds x_seq hx_nn with ⟨η, hη_mono, hη_dich⟩
    let φ := ψ ∘ η
    have hφ_top : Tendsto φ atTop atTop := (hψ_mono.comp hη_mono).tendsto_atTop
    have hm_sub : Tendsto (m ∘ φ) atTop atTop := hm.comp hφ_top
    have hfin_sub := hφ_top.eventually hfin_ev
    have hp_pos_sub : ∀ᶠ j in atTop, 0 < p (φ j) := hfin_sub.mono fun _ hj ↦ hj.2.1.1
    have hp_bounds_sub : ∀ᶠ j in atTop, 0 < p (φ j) ∧ p (φ j) ≤ 1 :=
      hfin_sub.mono fun _ hj ↦ hj.2.1
    have hCR_le_sub :
        ∀ᶠ j in atTop,
          CR (φ j) ≤
            staticValueFiniteRewardBound g S (m (φ j)) (S * m (φ j)) y (p (φ j)) /
              dpTwoPointProphet g S (m (φ j)) (S * m (φ j)) y :=
      hfin_sub.mono fun _ hj ↦ hj.2.2
    have hmp_congr : ∀ᶠ j in atTop, x_seq (η j) = (m (φ j) : ℝ) * p (φ j) :=
      hp_pos_sub.mono fun j hj ↦ by
        dsimp only [x_seq, φ, Function.comp_apply]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (le_of_lt hj) hnot
    rcases hη_dich with hx_top | ⟨x₀, hx₀, hx_lim⟩
    · have htend := tendsto_staticValueFiniteRewardBound_div_dpTwoPointProphet_atTop
        (le_of_lt hg0) (ne_of_lt hg1) hS_pos (le_of_lt hz₀_pos) hm_sub hp_bounds_sub
        (hx_top.congr' hmp_congr)
      have hb_le : b ≤ z₀ / (z₀ + 1) := ge_of_tendsto htend
        (hCR_le_sub.mono fun j hj ↦ le_trans (le_of_lt (hψ_lt (η j))) hj)
      have hlim_le := staticValueCRFun_limit_atTop_le_staticValueUpperBound hr0 (le_of_lt hr1)
      exact absurd (le_trans hb_le hlim_le) (not_le_of_gt hb_gt)
    · have htend := tendsto_staticValueFiniteRewardBound_div_dpTwoPointProphet
        (le_of_lt hg0) (ne_of_lt hg1) hS_pos (le_of_lt hz₀_pos) hm_sub hp_pos_sub
        (hx_lim.congr' hmp_congr)
      have hb_le : b ≤ staticValueCRFun r z₀ x₀ := ge_of_tendsto htend
        (hCR_le_sub.mono fun j hj ↦ le_trans (le_of_lt (hψ_lt (η j))) hj)
      have hF_le := staticValueCRFun_le_staticValueUpperBound hr0 (le_of_lt hr1) hx₀
      exact absurd (le_trans hb_le hF_le) (not_le_of_gt hb_gt)
  have hQ_lt : staticValueUpperBound r < canonicalThresholdBound g S :=
    staticValueUpperBound_lt_canonicalThresholdBound hg0 hg1 hS
  exact ⟨hlimsup_le, lt_of_le_of_lt hlimsup_le hQ_lt⟩

/-- **Proposition 10** (`comparision_value_quantile.tex`), supremum form over all static
observed-value
thresholds $\alpha \in \mathbb{R}$ and tie-breaking parameters $\rho \in \mathbb{R}$ (and hence
also over $\rho \in [0, 1]$): $\limsup_{k \to \infty} \sup_{\alpha, \rho} \mathrm{CR}_{S m_k}
\le Q(r_{\widetilde{\gamma}, S}) < R_q(\widetilde{\gamma}, S)$. -/
theorem limsup_sSup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound
    {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {S : ℕ} (hS : 2 ≤ S)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    let r := staticValueRatioRate g S
    let y := canonicalDecayAvg g S * staticValueStationaryY r r
    let CR_of := fun k α ρ ↦
      competitiveRatio (twoPointUniformMeasure (1 / ((S * m k : ℕ) : ℝ) ^ 2))
        (decayedReward (fun _ ↦ g) (fun _ ↦ m k) S
          (twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y))
        (S * m k)
        (staticValueStoppingTime
          (decayedReward (fun _ ↦ g) (fun _ ↦ m k) S
            (twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y))
          twoPointCanonicalUnif α ρ (S * m k))
    let supCR := fun k ↦ sSup {v : ℝ | ∃ α ρ : ℝ, v = CR_of k α ρ}
    let supCR_Icc := fun k ↦ sSup {v : ℝ | ∃ α : ℝ, ∃ ρ ∈ Set.Icc (0 : ℝ) 1, v = CR_of k α ρ}
    (Filter.limsup supCR atTop ≤ staticValueUpperBound r ∧
      Filter.limsup supCR atTop < canonicalThresholdBound g S) ∧
    (Filter.limsup supCR_Icc atTop ≤ staticValueUpperBound r ∧
      Filter.limsup supCR_Icc atTop < canonicalThresholdBound g S) := by
  intro r y CR_of supCR supCR_Icc
  classical
  have hEv := eventually_competitiveRatio_staticValue_bounds hg0 hg1 hS hm
  let P : ℕ → ℝ → ℝ → Prop := fun k α ρ ↦ supCR k - ((k : ℝ) + 1)⁻¹ < CR_of k α ρ
  let α₀ : ℕ → ℝ := fun k ↦ if h : ∃ α ρ, P k α ρ then Classical.choose h else 0
  let ρ₀ : ℕ → ℝ := fun k ↦
    if h : ∃ α ρ, P k α ρ then Classical.choose (Classical.choose_spec h) else 0
  have hex : ∀ᶠ k in atTop, ∃ α ρ, P k α ρ := by
    filter_upwards [hEv] with k _
    have hSk_ne : {v : ℝ | ∃ α ρ : ℝ, v = CR_of k α ρ}.Nonempty := ⟨CR_of k 0 0, 0, 0, rfl⟩
    have hlt : supCR k - ((k : ℝ) + 1)⁻¹ < supCR k := sub_lt_self _ (inv_pos.mpr (by positivity))
    rcases exists_lt_of_lt_csSup hSk_ne hlt with ⟨v, ⟨α, ρ, rfl⟩, hv⟩
    exact ⟨α, ρ, hv⟩
  have hsup_le_add : ∀ᶠ k in atTop, supCR k ≤ CR_of k (α₀ k) (ρ₀ k) + ((k : ℝ) + 1)⁻¹ := by
    filter_upwards [hex] with k hk
    have hspec : P k (α₀ k) (ρ₀ k) := by
      dsimp only [α₀, ρ₀]; simp only [hk, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec hk)
    dsimp only [P] at hspec
    linarith
  have hCR₀_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ CR_of k (α₀ k) (ρ₀ k)) :=
    ⟨2, Filter.eventually_map.mpr (hEv.mono fun k hk ↦ (hk (α₀ k) (ρ₀ k)).2)⟩
  have hsup_bdd : atTop.IsBoundedUnder (· ≤ ·) supCR := by
    refine ⟨2, Filter.eventually_map.mpr (hEv.mono fun k hk ↦ ?_)⟩
    exact csSup_le ⟨CR_of k 0 0, 0, 0, rfl⟩ fun _ ⟨α, ρ, hv⟩ ↦ hv ▸ (hk α ρ).2
  have hsup_cobdd : atTop.IsCoboundedUnder (· ≤ ·) supCR := by
    refine ⟨0, fun _ hb ↦ ((hEv.and (Filter.eventually_map.mp hb)).exists).elim fun k ⟨hk, hle⟩ ↦
      ?_⟩
    have hSk_bdd : BddAbove {v : ℝ | ∃ α ρ : ℝ, v = CR_of k α ρ} :=
      ⟨2, fun _ ⟨α, ρ, hv⟩ ↦ hv ▸ (hk α ρ).2⟩
    exact le_trans (le_csSup_of_le hSk_bdd ⟨0, 0, rfl⟩ (hk 0 0).1) hle
  have hIcc_cobdd : atTop.IsCoboundedUnder (· ≤ ·) supCR_Icc := by
    refine ⟨0, fun _ hb ↦ ((hEv.and (Filter.eventually_map.mp hb)).exists).elim fun k ⟨hk, hle⟩ ↦
      ?_⟩
    have hSk_bdd : BddAbove {v : ℝ | ∃ α : ℝ, ∃ ρ ∈ Set.Icc (0 : ℝ) 1, v = CR_of k α ρ} :=
      ⟨2, fun _ ⟨α, ρ, _, hv⟩ ↦ hv ▸ (hk α ρ).2⟩
    exact le_trans (le_csSup_of_le hSk_bdd ⟨0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (hk 0 0).1) hle
  have hCR₀_lim :
      Filter.limsup (fun k ↦ CR_of k (α₀ k) (ρ₀ k)) atTop ≤ staticValueUpperBound r :=
    (limsup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound
      hg0 hg1 hS hm α₀ ρ₀).1
  have hinv_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop)
  have hsup_lim : Filter.limsup supCR atTop ≤ staticValueUpperBound r := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hCR_ev := Filter.eventually_lt_add_pos_of_limsup_le hCR₀_bdd hCR₀_lim (half_pos hε)
    have hinv_ev : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ < ε / 2 :=
      hinv_tend.eventually (gt_mem_nhds (half_pos hε))
    refine Filter.limsup_le_of_le hsup_cobdd ?_
    filter_upwards [hsup_le_add, hCR_ev, hinv_ev] with k hk1 hk2 hk3
    linarith
  have hQ_lt : staticValueUpperBound r < canonicalThresholdBound g S :=
    staticValueUpperBound_lt_canonicalThresholdBound hg0 hg1 hS
  have hIcc_le_sup : ∀ᶠ k in atTop, supCR_Icc k ≤ supCR k := by
    filter_upwards [hEv] with k hk
    refine csSup_le_csSup ⟨2, fun _ ⟨α, ρ, hv⟩ ↦ hv ▸ (hk α ρ).2⟩
      ⟨CR_of k 0 0, 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨α, ρ, _, rfl⟩
    exact ⟨α, ρ, rfl⟩
  have hIcc_lim : Filter.limsup supCR_Icc atTop ≤ staticValueUpperBound r :=
    le_trans (Filter.limsup_le_limsup hIcc_le_sup hIcc_cobdd hsup_bdd) hsup_lim
  exact ⟨⟨hsup_lim, lt_of_le_of_lt hsup_lim hQ_lt⟩,
    ⟨hIcc_lim, lt_of_le_of_lt hIcc_lim hQ_lt⟩⟩

/-- **Proposition 10** (`comparision_value_quantile.tex`), existential hard-instance form: for every
$S \ge 2$, common decay factor $g \in (0, 1)$, and equal phase lengths $m_k \to \infty$, there
exists a probability space sequence $(\Omega, \mu_k)$ carrying an i.i.d. nonnegative integrable
base reward sequence $Y_k$ with independent $\mathrm{Unif}[0, 1]$ tie-breaking variables $U_k$,
discounted rewards $X_k = \mathrm{decayedReward}(\widetilde{\gamma}, m_k, S, Y_k)$ with strictly
positive offline prophet benchmark $\mathbb{E}[\max_i X_{k,i}] > 0$ eventually, such that
**every** static observed-value threshold stopping rule $(\alpha, \rho)$ is a stopping time for
the paired natural filtration and both **every** sequence $(\alpha_k, \rho_k)$ and the finite-$n$
suprema over all $(\alpha, \rho)$ (and over $\rho \in [0, 1]$) have asymptotic competitive ratio
bounded by `staticValueUpperBound (staticValueRatioRate g S)` and strictly less than
`canonicalThresholdBound g S`. -/
theorem proposition_10_static_value_dominated_by_quantile
    {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {S : ℕ} (hS : 2 ≤ S)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : ℕ → Measure Ω)
      (_ : ∀ k, IsProbabilityMeasure (μ k)) (Y X U : ℕ → ℕ → Ω → ℝ)
      (hXU : ∀ k i, StronglyMeasurable (fun ω ↦ (X k i ω, U k i ω))),
      (∀ k, ProbabilityTheory.iIndepFun (fun i ω ↦ (Y k i ω, U k i ω)) (μ k)) ∧
      (∀ k i, ProbabilityTheory.IdentDistrib (Y k i) (Y k 0) (μ k) (μ k)) ∧
      (∀ k i ω, 0 ≤ Y k i ω) ∧
      (∀ k, Integrable (Y k 0) (μ k)) ∧
      (∀ k i, ProbabilityTheory.IndepFun (Y k i) (U k i) (μ k)) ∧
      (∀ k i ω, U k i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k i, ∀ θ ∈ Set.Icc (0 : ℝ) 1, (μ k).real {ω | U k i ω ≤ θ} = θ) ∧
      (∀ k, X k = decayedReward (fun _ ↦ g) (fun _ ↦ m k) S (Y k)) ∧
      (∀ᶠ k in atTop, 0 < expectedProphetMax (μ k) (X k) (S * m k)) ∧
      (∀ k α ρ,
        IsStoppingTime (Filtration.natural (fun i ω ↦ (X k i ω, U k i ω)) (hXU k))
          (fun ω ↦ (staticValueStoppingTime (X k) (U k) α ρ (S * m k) ω : ℕ∞))) ∧
      (∀ α ρ : ℕ → ℝ,
        Filter.limsup
          (fun k ↦ competitiveRatio (μ k) (X k) (S * m k)
            (staticValueStoppingTime (X k) (U k) (α k) (ρ k) (S * m k))) atTop ≤
          staticValueUpperBound (staticValueRatioRate g S) ∧
        Filter.limsup
          (fun k ↦ competitiveRatio (μ k) (X k) (S * m k)
            (staticValueStoppingTime (X k) (U k) (α k) (ρ k) (S * m k))) atTop <
          canonicalThresholdBound g S) ∧
      (Filter.limsup
        (fun k ↦ sSup {v : ℝ | ∃ α ρ : ℝ,
          v = competitiveRatio (μ k) (X k) (S * m k)
            (staticValueStoppingTime (X k) (U k) α ρ (S * m k))}) atTop ≤
          staticValueUpperBound (staticValueRatioRate g S) ∧
        Filter.limsup
          (fun k ↦ sSup {v : ℝ | ∃ α ρ : ℝ,
            v = competitiveRatio (μ k) (X k) (S * m k)
              (staticValueStoppingTime (X k) (U k) α ρ (S * m k))}) atTop <
          canonicalThresholdBound g S) ∧
      (Filter.limsup
        (fun k ↦ sSup {v : ℝ | ∃ α : ℝ, ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
          v = competitiveRatio (μ k) (X k) (S * m k)
            (staticValueStoppingTime (X k) (U k) α ρ (S * m k))}) atTop ≤
          staticValueUpperBound (staticValueRatioRate g S) ∧
        Filter.limsup
          (fun k ↦ sSup {v : ℝ | ∃ α : ℝ, ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
            v = competitiveRatio (μ k) (X k) (S * m k)
              (staticValueStoppingTime (X k) (U k) α ρ (S * m k))}) atTop <
          canonicalThresholdBound g S) := by
  rcases staticValue_canonical_params_pos hg0 hg1 hS with ⟨hS_pos, _, _, _, _, hy_pos⟩
  let r := staticValueRatioRate g S
  let z₀ := staticValueStationaryY r r
  let y := canonicalDecayAvg g S * z₀
  let μ : ℕ → Measure (ℕ → Bool × ℝ) := fun k ↦
    twoPointUniformMeasure (1 / ((S * m k : ℕ) : ℝ) ^ 2)
  let Y : ℕ → ℕ → (ℕ → Bool × ℝ) → ℝ := fun k ↦
    twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y
  let X : ℕ → ℕ → (ℕ → Bool × ℝ) → ℝ := fun k ↦
    decayedReward (fun _ ↦ g) (fun _ ↦ m k) S (Y k)
  let U : ℕ → ℕ → (ℕ → Bool × ℝ) → ℝ := fun _ ↦ twoPointCanonicalUnif
  have hXU : ∀ k i, StronglyMeasurable (fun ω ↦ (X k i ω, U k i ω)) := fun k i ↦
    ((measurable_twoPointDecayedReward_canonical (fun _ ↦ g) (fun _ ↦ m k) S
      (S * m k) y i).prodMk (measurable_twoPointCanonicalUnif i)).stronglyMeasurable
  have hY_nn : ∀ k i ω, 0 ≤ Y k i ω := fun k i ω ↦ by
    by_cases hE : ω ∈ twoPointCanonicalRareEvent i
    · rw [show Y k i ω = ((S * m k : ℕ) : ℝ) from twoPointBaseReward_of_mem hE]
      exact Nat.cast_nonneg _
    · rw [show Y k i ω = y from twoPointBaseReward_of_notMem hE]
      exact hy_pos.le
  refine ⟨ℕ → Bool × ℝ, inferInstance, μ,
    (fun k ↦ isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m k)), Y, X, U, hXU,
    ?_, ?_, hY_nn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    classical
    let f : Bool × ℝ → ℝ × ℝ := fun z ↦
      (if z.1 = true then ((S * m k : ℕ) : ℝ) else y, if z.2 ∈ Ioc (0 : ℝ) 1 then z.2 else 1)
    have hf : Measurable f :=
      (measurable_const.ite (measurable_fst (MeasurableSet.singleton true)) measurable_const).prodMk
        (measurable_snd.ite (measurable_snd measurableSet_Ioc) measurable_const)
    have hcomp :
        (fun i (ω : ℕ → Bool × ℝ) ↦ (Y k i ω, U k i ω)) =
          fun i ↦ f ∘ fun ω ↦ ω i := by
      ext i ω
      · simp only [Function.comp_apply, Y, twoPointBaseReward_def,
          mem_twoPointCanonicalRareEvent, f]
      · simp only [Function.comp_apply, U, twoPointCanonicalUnif_def, f]
    rw [hcomp]
    exact (iIndepFun_twoPointUniform_coord (by positivity) (inv_sq_le_one (S * m k))).comp
      (fun _ ↦ f) (fun _ ↦ hf)
  · intro k i
    exact identDistrib_twoPointBaseReward_canonical (S * m k) y i 0
  · intro k
    have hprob := isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m k)
    refine Integrable.of_bound
      (measurable_twoPointBaseReward_canonical (S * m k) y 0).aestronglyMeasurable
      (max ((S * m k : ℕ) : ℝ) y) (ae_of_all (μ k) fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hY_nn k 0 ω)]
    by_cases hE : ω ∈ twoPointCanonicalRareEvent 0
    · rw [show Y k 0 ω = ((S * m k : ℕ) : ℝ) from twoPointBaseReward_of_mem hE]
      exact le_max_left _ _
    · rw [show Y k 0 ω = y from twoPointBaseReward_of_notMem hE]
      exact le_max_right _ _
  · intro k i
    exact indepFun_twoPointBaseReward_twoPointCanonicalUnif (by positivity)
      (inv_sq_le_one (S * m k)) (S * m k) y i
  · intro k i ω
    exact ⟨(twoPointCanonicalUnif_pos i ω).le, twoPointCanonicalUnif_le_one i ω⟩
  · intro k i θ hθ
    exact measureReal_twoPointCanonicalUnif_le (by positivity) (inv_sq_le_one (S * m k)) hθ i
  · intro k; rfl
  · filter_upwards [hm.eventually_gt_atTop 0,
      (tendsto_decay_mul_horizon_canonical hg0 hS_pos hm).eventually_gt_atTop y] with k hmk hyn
    have hprob := isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m k)
    rw [show X k = decayedReward (fun _ ↦ g) (fun _ ↦ m k) S
        (twoPointBaseReward twoPointCanonicalRareEvent (S * m k) y) from rfl,
      expectedProphetMax_eq_dpTwoPointProphet (μ k) (le_of_lt hg0) (le_of_lt hg1) hS_pos hmk
        (iIndepSet_twoPointCanonicalRareEvent (by positivity) (inv_sq_le_one (S * m k)))
        (fun i _ ↦ measurableSet_twoPointCanonicalRareEvent i)
        (fun i _ ↦ measureReal_twoPointCanonicalRareEvent_inv_sq (S * m k) i)
        (le_of_lt hy_pos) (le_of_lt hyn)]
    exact dpTwoPointProphet_pos (le_of_lt hg0) hS_pos hmk hy_pos
  · intro k α ρ
    exact isStoppingTime_staticValueStoppingTime_canonical g S (m k) (S * m k) y α ρ
  · intro α ρ
    exact limsup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound
      hg0 hg1 hS hm α ρ
  · exact limsup_sSup_competitiveRatio_staticValueStoppingTime_lt_canonicalThresholdBound
      hg0 hg1 hS hm

end Papers.arxiv_2606_30118
