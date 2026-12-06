module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "On the series expansion of
   the secondary zeta function about $s=1$ and its coefficients", arXiv:2603.21555v2,
   https://arxiv.org/abs/2603.21555. Original paper copyright (c) 2026 Artur Kawalec, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Papers.arxiv_2603_21555.ArgumentMellin

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Meromorphic Continuation of $Z(s)$ and Radius-$2$ Laurent Series Expansion

This module completes the global analytic continuation and Laurent expansion properties of the
secondary zeta function $Z(s)$ from Section 1 (`arXiv:2603.21555v2`,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex`, lines 42–50):

* `secondaryZetaPoles`: the polar set $\{1, -1, -3, -5, \ldots\}$.
* `secondaryZetaRegPart`, `secondaryZeta`: the meromorphic continuation of $Z(s)$ to
  $\mathbb{C} \setminus \{1, -1, -3, -5, \ldots\}$, with a double pole at $s = 1$ of principal part
  $\frac{1}{2\pi(s-1)^2} - \frac{\log(2\pi)}{2\pi(s-1)}$ and simple poles with nonzero negative
  residues $\frac{c_{j+1}}{\pi} < 0$ at every negative odd integer $s_j = -(2j + 1)$.
* `secondaryZeta_eq_series_of_rh`: agreement with $\sum_\gamma \gamma^{-s}$ on $\Re(s) > 1$ under
  `RiemannHypothesis`.
* `hasSum_secondaryStieltjesCoeff_ball_two_of_rh`, `secondaryZeta_eq_laurent_of_rh`,
  `radius_secondaryZetaPowerSeries_eq_two_of_rh`,
  `not_summable_secondaryStieltjesCoeff_of_two_lt_norm_of_rh`: convergence of the Laurent regular
  part $\sum_{n=0}^\infty C_n \frac{(s-1)^n}{n!}$ on the full open disk $|s - 1| < 2$ and
  divergence for $|s - 1| > 2$ (exact radius of convergence $R = 2$ limited by the simple pole at
  $s = -1$).
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_21555

/-! ### 1. Polar Set, Meromorphic Continuation, and Pole Structure of $Z(s)$ -/

/-- Polar set $\{1\} \cup \{-(2j + 1) \mid j \in \mathbb{N}\} = \{1, -1, -3, -5, \ldots\}$ of the
meromorphically continued secondary zeta function
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L45-L46`). -/
def secondaryZetaPoles : Set ℂ :=
  {(1 : ℂ)} ∪ {s : ℂ | ∃ j : ℕ, s = -(2 * (j : ℂ) + 1)}

/-- $s = 1$ belongs to `secondaryZetaPoles`. -/
@[simp]
theorem one_mem_secondaryZetaPoles : (1 : ℂ) ∈ secondaryZetaPoles :=
  Or.inl rfl

/-- Every negative odd integer $-(2j + 1)$ belongs to `secondaryZetaPoles`. -/
theorem neg_odd_mem_secondaryZetaPoles (j : ℕ) :
    -(2 * (j : ℂ) + 1) ∈ secondaryZetaPoles :=
  Or.inr ⟨j, rfl⟩

/-- Regular part $B_0 + s\left(\mathcal{M}[S](s) + \mathcal{M}[f](s)\right)$ of $Z(s)$ after
subtracting the principal part at $s = 1$. -/
noncomputable def secondaryZetaRegPart (s : ℂ) : ℂ :=
  (lowerConstB 0 : ℂ) + s * (argSMellinEntire s + smoothFMellin s)

/-- `secondaryZetaRegPart` is unconditionally holomorphic away from the negative odd integers
$\{-(2j + 1) \mid j \in \mathbb{N}\}$. -/
theorem differentiableOn_secondaryZetaRegPart :
    DifferentiableOn ℂ secondaryZetaRegPart {s : ℂ | ∀ j : ℕ, s ≠ -(2 * (j : ℂ) + 1)} :=
  differentiableOn_const _ |>.add
    (differentiableOn_id.mul
      (differentiable_argSMellinEntire.differentiableOn.add differentiableOn_smoothFMellin))

/-- `secondaryZetaRegPart` is unconditionally holomorphic on the open disk $|s - 1| < 2$ centered
at $s = 1$. -/
theorem differentiableOn_secondaryZetaRegPart_ball_two :
    DifferentiableOn ℂ secondaryZetaRegPart (Metric.ball (1 : ℂ) 2) := by
  refine differentiableOn_secondaryZetaRegPart.mono fun s hs j hpole ↦ ?_
  have hdist : ‖s - 1‖ < 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
  rw [hpole] at hdist
  have hre : (-(2 * (j : ℂ) + 1) - (1 : ℂ)).re = -(2 * (j : ℝ) + 2) := by
    simp
    ring
  have hge : 2 * (j : ℝ) + 2 ≤ ‖-(2 * (j : ℂ) + 1) - (1 : ℂ)‖ := by
    have h1 := Complex.abs_re_le_norm (-(2 * (j : ℂ) + 1) - (1 : ℂ))
    rw [hre, abs_neg, abs_of_pos (by positivity)] at h1
    exact h1
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Under `RiemannHypothesis`, for $\Re(s) > 0$, `secondaryZetaRegPart s` equals
$B_0 + s \int_1^\infty Q(t)\,t^{-s-1}\,dt$. -/
theorem secondaryZetaRegPart_eq_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 0 < s.re) :
    secondaryZetaRegPart s = (lowerConstB 0 : ℂ) + s * secondaryZetaMellinQ s := by
  rw [secondaryZetaRegPart, secondaryZetaMellinQ_eq_add_of_rh hRH hs]

/-- For $\Re(s) > 0$, `secondaryZetaRegPart s` equals $B_0 + s \int_1^\infty Q(t)\,t^{-s-1}\,dt$
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`; see
`secondaryZetaRegPart_eq_of_rh`). -/
theorem secondaryZetaRegPart_eq {s : ℂ} (hs : 0 < s.re) :
    secondaryZetaRegPart s = (lowerConstB 0 : ℂ) + s * secondaryZetaMellinQ s :=
  secondaryZetaRegPart_eq_of_rh PaperLib.RiemannZeta.riemannHypothesis hs

/-- Global meromorphic continuation of the secondary zeta function $Z(s)$ to
$\mathbb{C} \setminus \{1, -1, -3, -5, \ldots\}$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L45-L50`). -/
noncomputable def secondaryZeta (s : ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
    (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
    secondaryZetaRegPart s

/-- `secondaryZeta` is holomorphic on $\mathbb{C} \setminus \{1, -1, -3, -5, \ldots\}$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L45-L46`). -/
theorem differentiableOn_secondaryZeta :
    DifferentiableOn ℂ secondaryZeta (Set.univ \ secondaryZetaPoles) := by
  intro s hs
  have hs_ne1 : s ≠ 1 := fun h1 ↦ hs.2 (h1 ▸ one_mem_secondaryZetaPoles)
  have hs_not_odd : ∀ j : ℕ, s ≠ -(2 * (j : ℂ) + 1) :=
    fun j hj ↦ hs.2 (hj ▸ neg_odd_mem_secondaryZetaPoles j)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (2 * (Real.pi : ℂ) * (z - 1) ^ 2)) s :=
    (differentiableAt_const 1).div
      (((differentiableAt_id.sub_const 1).pow 2).const_mul _)
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) (pow_ne_zero 2 hsub_ne))
  have hd2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (z - 1))) s :=
    (differentiableAt_const _).div
      ((differentiableAt_id.sub_const 1).const_mul _)
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hsub_ne)
  have hopen_odd : IsOpen {z : ℂ | ∀ j : ℕ, z ≠ -(2 * (j : ℂ) + 1)} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    let N : ℕ := Nat.floor (max (0 : ℝ) (1 - z.re)) + 2
    let W : Set ℂ := {u : ℂ | 1 - (N : ℝ) < u.re} ∩
      ⋂ j ∈ Finset.range N, {u : ℂ | u ≠ -(2 * (j : ℂ) + 1)}
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_biInter_finset fun _ _ ↦ isOpen_ne)
    have hzW : z ∈ W := by
      refine ⟨?_, Set.mem_iInter₂.mpr fun j _ ↦ hz j⟩
      have h1 : 1 - z.re ≤ max (0 : ℝ) (1 - z.re) := le_max_right _ _
      have h2 : max (0 : ℝ) (1 - z.re) < (Nat.floor (max (0 : ℝ) (1 - z.re)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      dsimp [N]
      push_cast
      linarith
    refine Filter.mem_of_superset (hW_open.mem_nhds hzW) fun u hu j hj ↦ ?_
    by_cases hlt : j < N
    · exact (Set.mem_iInter₂.mp hu.2 j (Finset.mem_range.mpr hlt)) hj
    · have hu_re : 1 - (N : ℝ) < u.re := hu.1
      rw [hj] at hu_re
      have hre : (-(2 * (j : ℂ) + 1)).re = -(2 * (j : ℝ) + 1) := by simp
      rw [hre] at hu_re
      have hjN : (N : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hlt
      linarith
  have hd3 : DifferentiableAt ℂ secondaryZetaRegPart s :=
    (differentiableOn_secondaryZetaRegPart s hs_not_odd).differentiableAt
      (hopen_odd.mem_nhds hs_not_odd)
  exact ((hd1.sub hd2).add hd3).differentiableWithinAt

/-- Double pole of `secondaryZeta` at $s = 1$ with leading coefficient $\frac{1}{2\pi} \ne 0$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L45-L49`). -/
theorem tendsto_secondaryZeta_double_pole_one :
    Tendsto (fun s : ℂ ↦ (s - 1) ^ 2 * secondaryZeta s) (𝓝[≠] (1 : ℂ))
      (𝓝 (1 / (2 * (Real.pi : ℂ)))) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hreg_cont : ContinuousAt secondaryZetaRegPart (1 : ℂ) :=
    (differentiableOn_secondaryZetaRegPart_ball_two (1 : ℂ)
      (Metric.mem_ball_self zero_lt_two)).differentiableAt
      (Metric.ball_mem_nhds (1 : ℂ) zero_lt_two) |>.continuousAt
  let f : ℂ → ℂ := fun s ↦
    1 / (2 * (Real.pi : ℂ)) -
      (s - 1) * ((Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ))) +
      (s - 1) ^ 2 * secondaryZetaRegPart s
  have hf_cont : ContinuousAt f 1 :=
    (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)).add
      (((continuousAt_id.sub continuousAt_const).pow 2).mul hreg_cont)
  have hf_one : f 1 = 1 / (2 * (Real.pi : ℂ)) := by
    dsimp [f]
    ring
  have hev : (fun s : ℂ ↦ (s - 1) ^ 2 * secondaryZeta s) =ᶠ[𝓝[≠] (1 : ℂ)] f := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs)
    dsimp [secondaryZeta, f]
    field_simp [hpi_ne, hsub_ne]
  exact ((hf_one ▸ hf_cont.tendsto).mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Simple pole of `secondaryZeta` at every negative odd integer $s_j = -(2j + 1)$
($j \in \mathbb{N}$) with nonzero negative residue $\frac{c_{j+1}}{\pi} < 0$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L45-L46`). -/
theorem tendsto_secondaryZeta_simple_pole_neg_odd (j : ℕ) :
    Tendsto (fun s : ℂ ↦ (s + (2 * (j : ℂ) + 1)) * secondaryZeta s)
      (𝓝[≠] (-(2 * (j : ℂ) + 1)))
      (𝓝 (((PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (j + 1) / Real.pi : ℝ)) : ℂ)) := by
  let s_j : ℂ := -(2 * (j : ℂ) + 1)
  have hs_j_ne1 : s_j ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    have hre_lhs : s_j.re = -(2 * (j : ℝ) + 1) := by dsimp [s_j]; simp
    have hre_rhs : (1 : ℂ).re = 1 := by simp
    rw [hre_lhs, hre_rhs] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub_ne : s_j - 1 ≠ 0 := sub_ne_zero.mpr hs_j_ne1
  let smoothPart : ℂ → ℂ := fun s ↦
    1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
      (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
      (lowerConstB 0 : ℂ) + s * argSMellinEntire s
  have hsmooth_cont : ContinuousAt smoothPart s_j := by
    have hc1 : ContinuousAt (fun s : ℂ ↦ 1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2)) s_j :=
      continuousAt_const.div
        (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2))
        (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) (pow_ne_zero 2 hsub_ne))
    have hc2 : ContinuousAt
        (fun s : ℂ ↦ (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1))) s_j :=
      continuousAt_const.div
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hsub_ne)
    exact ((hc1.sub hc2).add continuousAt_const).add
      (continuousAt_id.mul (differentiable_argSMellinEntire s_j).continuousAt)
  have hzero_smooth : Tendsto (fun s : ℂ ↦ (s + (2 * (j : ℂ) + 1)) * smoothPart s)
      (𝓝[≠] s_j) (𝓝 0) := by
    have hc_at : ContinuousAt (fun s : ℂ ↦ (s + (2 * (j : ℂ) + 1)) * smoothPart s) s_j :=
      (continuousAt_id.add continuousAt_const).mul hsmooth_cont
    have hz : (s_j + (2 * (j : ℂ) + 1)) * smoothPart s_j = 0 := by
      have : s_j + (2 * (j : ℂ) + 1) = 0 := by dsimp [s_j]; ring
      rw [this, zero_mul]
    exact (hz ▸ hc_at.tendsto).mono_left nhdsWithin_le_nhds
  have hpole := tendsto_mul_smoothFMellin_pole j
  have hsum := hzero_smooth.add hpole
  rw [zero_add] at hsum
  refine hsum.congr fun s ↦ ?_
  dsimp [secondaryZeta, secondaryZetaRegPart, smoothPart]
  ring

/-- Under `RiemannHypothesis`, for $\Re(s) > 0$, `secondaryZeta s` agrees with the Stieltjes
representation `secondaryZetaRightHalf s` (Eq. 17). -/
theorem secondaryZeta_eq_rightHalf_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 0 < s.re) :
    secondaryZeta s = secondaryZetaRightHalf s := by
  rw [secondaryZeta, secondaryZetaRegPart_eq_of_rh hRH hs, secondaryZetaRightHalf_def]
  ring

/-- For $\Re(s) > 0$, `secondaryZeta s` agrees with the Stieltjes representation
`secondaryZetaRightHalf s` (Eq. 17; discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see `secondaryZeta_eq_rightHalf_of_rh`). -/
theorem secondaryZeta_eq_rightHalf {s : ℂ} (hs : 0 < s.re) :
    secondaryZeta s = secondaryZetaRightHalf s :=
  secondaryZeta_eq_rightHalf_of_rh PaperLib.RiemannZeta.riemannHypothesis hs

/-- Under `RiemannHypothesis`, for $\Re(s) > 1$, `secondaryZeta s` agrees with the defining
Dirichlet-type series `secondaryZetaSeries s` $= \sum_\gamma \gamma^{-s}$ (Eq. 1,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L42-L46`). -/
theorem secondaryZeta_eq_series_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 < s.re) :
    secondaryZeta s = secondaryZetaSeries s := by
  rw [secondaryZeta_eq_rightHalf_of_rh hRH (by linarith), secondaryZetaSeries_eq_rightHalf hs]

/-- For $\Re(s) > 1$, `secondaryZeta s` agrees with the defining Dirichlet-type series
`secondaryZetaSeries s` $= \sum_\gamma \gamma^{-s}$ (Eq. 1,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L42-L46`; discharging
`RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see `secondaryZeta_eq_series_of_rh`). -/
theorem secondaryZeta_eq_series {s : ℂ} (hs : 1 < s.re) :
    secondaryZeta s = secondaryZetaSeries s :=
  secondaryZeta_eq_series_of_rh PaperLib.RiemannZeta.riemannHypothesis hs

/-! ### 2. Laurent Expansion on $0 < |s - 1| < 2$ and Exact Radius of Convergence $R = 2$ -/

/-- Formal power series $\sum_{n=0}^\infty \frac{C_n}{n!} w^n$ of the regular part of $Z(s)$
centered at $s = 1$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L47-L50`). -/
noncomputable def secondaryZetaPowerSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ
    (fun n : ℕ ↦ (secondaryStieltjesCoeff n : ℂ) / (n.factorial : ℂ))

private lemma hasFPowerSeriesAt_secondaryZetaRegPart_one_of_rh (hRH : RiemannHypothesis) :
    HasFPowerSeriesAt secondaryZetaRegPart secondaryZetaPowerSeries 1 := by
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) zero_lt_one] with s hs
  have hnorm : ‖s - 1‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
  have hs_re : 0 < s.re := by
    have h1 : |s.re - 1| ≤ ‖s - 1‖ := by
      simpa [sub_re] using Complex.abs_re_le_norm (s - 1)
    linarith [(abs_lt.mp (h1.trans_lt hnorm)).1]
  rw [secondaryZetaRegPart_eq_of_rh hRH hs_re]
  refine (hasSum_secondaryStieltjesCoeff_regularPart hnorm).congr_fun fun n ↦ ?_
  rw [secondaryZetaPowerSeries, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  ring

private lemma hasFPowerSeriesOnBall_secondaryZetaRegPart_lt_two_of_rh (hRH : RiemannHypothesis)
    {R : ℝ≥0} (hR0 : 0 < R) (hR2 : (R : ℝ) < 2) :
    HasFPowerSeriesOnBall secondaryZetaRegPart secondaryZetaPowerSeries 1 R := by
  have hsub : Metric.closedBall (1 : ℂ) R ⊆ Metric.ball (1 : ℂ) 2 :=
    Metric.closedBall_subset_ball hR2
  have hcauchy :=
    (differentiableOn_secondaryZetaRegPart_ball_two.mono hsub).hasFPowerSeriesOnBall hR0
  have heq : cauchyPowerSeries secondaryZetaRegPart 1 R = secondaryZetaPowerSeries :=
    hcauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hasFPowerSeriesAt_secondaryZetaRegPart_one_of_rh hRH)
  rwa [heq] at hcauchy

/-- Under `RiemannHypothesis`, `secondaryZetaRegPart` admits `secondaryZetaPowerSeries` as its
convergent power series on the open ball of radius $2$ around $s = 1$. -/
theorem hasFPowerSeriesOnBall_secondaryZetaRegPart_of_rh (hRH : RiemannHypothesis) :
    HasFPowerSeriesOnBall secondaryZetaRegPart secondaryZetaPowerSeries 1 2 := by
  refine ⟨?_, by norm_num, fun {y} hy ↦ ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _htop ↦ ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    let r_val : ℝ := max (1 : ℝ) (2 - (ε : ℝ) / 2)
    have hr_pos : 0 < r_val := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hr_lt2 : r_val < 2 := max_lt (by norm_num) (by linarith)
    let R : ℝ≥0 := ⟨r_val, hr_pos.le⟩
    have hR := (hasFPowerSeriesOnBall_secondaryZetaRegPart_lt_two_of_rh hRH
      (show 0 < R from hr_pos) hr_lt2).r_le
    have h2_le : (2 : ℝ≥0∞) ≤ (R : ℝ≥0∞) + ε := by
      have hreal : (2 : ℝ) ≤ (R : ℝ) + (ε : ℝ) := by
        change (2 : ℝ) ≤ r_val + (ε : ℝ)
        dsimp [r_val]
        linarith [le_max_right (1 : ℝ) (2 - (ε : ℝ) / 2)]
      have hnn : (2 : ℝ≥0) ≤ R + ε := by exact_mod_cast hreal
      exact_mod_cast hnn
    exact h2_le.trans (add_le_add hR le_rfl)
  · have hy2 : y ∈ Metric.eball (0 : ℂ) ((2 : ℝ≥0) : ℝ≥0∞) := hy
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy2
    norm_num at hy2
    let R : ℝ≥0 := ⟨(‖y‖ + 2) / 2, by positivity⟩
    have hR0 : 0 < R := by change 0 < (‖y‖ + 2) / 2; positivity
    have hR2 : (R : ℝ) < 2 := by change (‖y‖ + 2) / 2 < 2; linarith
    have hyR : y ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
      change ‖y‖ < (‖y‖ + 2) / 2
      linarith
    exact (hasFPowerSeriesOnBall_secondaryZetaRegPart_lt_two_of_rh hRH hR0 hR2).hasSum hyR

/-- `secondaryZetaRegPart` admits `secondaryZetaPowerSeries` as its convergent power series on the
open ball of radius $2$ around $s = 1$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see
`hasFPowerSeriesOnBall_secondaryZetaRegPart_of_rh`). -/
theorem hasFPowerSeriesOnBall_secondaryZetaRegPart :
    HasFPowerSeriesOnBall secondaryZetaRegPart secondaryZetaPowerSeries 1 2 :=
  hasFPowerSeriesOnBall_secondaryZetaRegPart_of_rh PaperLib.RiemannZeta.riemannHypothesis

/-- Under `RiemannHypothesis`, for every $s \in \mathbb{C}$ in the open disk $|s - 1| < 2$,
$\sum_{n=0}^\infty C_n \frac{(s - 1)^n}{n!}$ converges to `secondaryZetaRegPart s`
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L47-L50`). -/
theorem hasSum_secondaryStieltjesCoeff_ball_two_of_rh (hRH : RiemannHypothesis) {s : ℂ}
    (hs : ‖s - 1‖ < 2) :
    HasSum (fun n : ℕ ↦ (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ))
      (secondaryZetaRegPart s) := by
  have hs_eball : s ∈ Metric.eball (1 : ℂ) 2 := by
    change s ∈ Metric.eball (1 : ℂ) ((2 : ℝ≥0) : ℝ≥0∞)
    rw [Metric.eball_coe, Metric.mem_ball, dist_eq_norm]
    exact hs
  have hsum := (hasFPowerSeriesOnBall_secondaryZetaRegPart_of_rh hRH).hasSum_sub hs_eball
  refine hsum.congr_fun fun n ↦ ?_
  rw [secondaryZetaPowerSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  ring

/-- For every $s \in \mathbb{C}$ in the open disk $|s - 1| < 2$,
$\sum_{n=0}^\infty C_n \frac{(s - 1)^n}{n!}$ converges to `secondaryZetaRegPart s`
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L47-L50`; discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`; see
`hasSum_secondaryStieltjesCoeff_ball_two_of_rh`). -/
theorem hasSum_secondaryStieltjesCoeff_ball_two {s : ℂ} (hs : ‖s - 1‖ < 2) :
    HasSum (fun n : ℕ ↦ (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ))
      (secondaryZetaRegPart s) :=
  hasSum_secondaryStieltjesCoeff_ball_two_of_rh PaperLib.RiemannZeta.riemannHypothesis hs

/-- Equation (2) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L47-L50`): under
`RiemannHypothesis`, on the full punctured disk $0 < |s - 1| < 2$, $s$ avoids `secondaryZetaPoles`
and the Laurent expansion
$$Z(s) = \frac{1}{2\pi(s - 1)^2} - \frac{\log(2\pi)}{2\pi(s - 1)} +
\sum_{n=0}^\infty C_n \frac{(s - 1)^n}{n!}$$
converges to `secondaryZeta s`. -/
theorem secondaryZeta_eq_laurent_of_rh (hRH : RiemannHypothesis) {s : ℂ}
    (hs0 : 0 < ‖s - 1‖) (hs2 : ‖s - 1‖ < 2) :
    s ∉ secondaryZetaPoles ∧
      HasSum (fun n : ℕ ↦ (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ))
        (secondaryZeta s -
          (1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
            (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)))) ∧
      secondaryZeta s =
        1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
          (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
          ∑' n : ℕ, (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ) := by
  have hs_ne1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs0
  have hnot_pole : s ∉ secondaryZetaPoles := by
    rintro (h1 | ⟨j, hj⟩)
    · exact hs_ne1 h1
    · rw [hj] at hs2
      have hre : (-(2 * (j : ℂ) + 1) - (1 : ℂ)).re = -(2 * (j : ℝ) + 2) := by
        simp
        ring
      have hge : 2 * (j : ℝ) + 2 ≤ ‖-(2 * (j : ℂ) + 1) - (1 : ℂ)‖ := by
        have h1 := Complex.abs_re_le_norm (-(2 * (j : ℂ) + 1) - (1 : ℂ))
        rw [hre, abs_neg, abs_of_pos (by positivity)] at h1
        exact h1
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsum := hasSum_secondaryStieltjesCoeff_ball_two_of_rh hRH hs2
  have hsub : secondaryZeta s -
      (1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
        (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1))) =
      secondaryZetaRegPart s := by
    dsimp [secondaryZeta]
    ring
  refine ⟨hnot_pole, hsub.symm ▸ hsum, ?_⟩
  rw [secondaryZeta, hsum.tsum_eq]

/-- Equation (2) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L47-L50`): on the full
punctured disk $0 < |s - 1| < 2$, $s$ avoids `secondaryZetaPoles` and the Laurent expansion
converges to `secondaryZeta s` (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see `secondaryZeta_eq_laurent_of_rh`). -/
theorem secondaryZeta_eq_laurent {s : ℂ} (hs0 : 0 < ‖s - 1‖) (hs2 : ‖s - 1‖ < 2) :
    s ∉ secondaryZetaPoles ∧
      HasSum (fun n : ℕ ↦ (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ))
        (secondaryZeta s -
          (1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
            (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)))) ∧
      secondaryZeta s =
        1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
          (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
          ∑' n : ℕ, (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ) :=
  secondaryZeta_eq_laurent_of_rh PaperLib.RiemannZeta.riemannHypothesis hs0 hs2

/-- Under `RiemannHypothesis`, the Laurent regular-part power series
$\sum_{n=0}^\infty \frac{C_n}{n!} (s - 1)^n$ has exact radius of convergence $R = 2$, limited by
the simple pole of $Z(s)$ at $s = -1$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L50`). -/
theorem radius_secondaryZetaPowerSeries_eq_two_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaPowerSeries.radius = 2 := by
  have hge : (2 : ℝ≥0∞) ≤ secondaryZetaPowerSeries.radius :=
    (hasFPowerSeriesOnBall_secondaryZetaRegPart_of_rh hRH).r_le
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  have hrad_pos : 0 < secondaryZetaPowerSeries.radius := lt_of_le_of_lt (by positivity) hlt
  have hball := secondaryZetaPowerSeries.hasFPowerSeriesOnBall hrad_pos
  have hnorm_neg2 : (‖(-2 : ℂ)‖₊ : ℝ≥0∞) < secondaryZetaPowerSeries.radius := by
    have h2 : (‖(-2 : ℂ)‖₊ : ℝ≥0∞) = 2 := by
      have : ‖(-2 : ℂ)‖₊ = (2 : ℝ≥0) := by
        ext
        simp
      rw [this]
      rfl
    rwa [h2]
  have hcont_sum : ContinuousAt secondaryZetaPowerSeries.sum (-2 : ℂ) := by
    simpa only [zero_add] using (hball.changeOrigin hnorm_neg2).hasFPowerSeriesAt.continuousAt
  have hseq_ne : Tendsto (fun n : ℕ ↦ (-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝[≠] (-1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h1 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.const_add (-1 : ℂ)
    · rw [Set.mem_compl_singleton_iff]
      intro h0
      have hre := congrArg Complex.re h0
      have hre_lhs : ((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re = -1 + 1 / ((n : ℝ) + 1) := by
        rw [Complex.add_re, Complex.ofReal_re]
        norm_num
      have hre_rhs : (-1 : ℂ).re = -1 := by simp
      rw [hre_lhs, hre_rhs] at hre
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hlim_pole : Tendsto
      (fun n : ℕ ↦ (((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) + 1) *
        secondaryZetaRegPart ((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
      atTop
      (𝓝 (((PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff 1 / Real.pi : ℝ)) : ℂ)) := by
    have hp0 : Tendsto (fun s : ℂ ↦ (s + 1) * (s * smoothFMellin s)) (𝓝[≠] (-1 : ℂ))
        (𝓝 (((PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff 1 / Real.pi : ℝ)) : ℂ)) := by
      simpa using tendsto_mul_smoothFMellin_pole 0
    have h0 := hp0.comp hseq_ne
    have harg_zero : Tendsto
        (fun n : ℕ ↦ (((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) + 1) *
          ((lowerConstB 0 : ℂ) +
            ((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) *
              argSMellinEntire ((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))))
        atTop (𝓝 0) := by
      have hc : ContinuousAt
          (fun z : ℂ ↦ (z + 1) * ((lowerConstB 0 : ℂ) + z * argSMellinEntire z)) (-1 : ℂ) :=
        (continuousAt_id.add continuousAt_const).mul
          (continuousAt_const.add
            (continuousAt_id.mul (differentiable_argSMellinEntire (-1)).continuousAt))
      have hz : ((-1 : ℂ) + 1) * ((lowerConstB 0 : ℂ) + (-1 : ℂ) * argSMellinEntire (-1)) = 0 := by
        ring
      exact hz ▸ (hc.tendsto.comp (hseq_ne.mono_right nhdsWithin_le_nhds))
    have hcomb := harg_zero.add h0
    rw [zero_add] at hcomb
    refine hcomb.congr fun n ↦ ?_
    dsimp [secondaryZetaRegPart]
    ring
  have hlim_zero : Tendsto
      (fun n : ℕ ↦ (((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) + 1) *
        secondaryZetaRegPart ((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun n : ℕ ↦ (((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) + 1) *
          secondaryZetaPowerSeries.sum (((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) - 1))
        atTop (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ ↦ (z + 1) * secondaryZetaPowerSeries.sum (z - 1))
          (-1 : ℂ) := by
        refine (continuousAt_id.add continuousAt_const).mul ?_
        have hf_sub : ContinuousAt (fun z : ℂ ↦ z - 1) (-1 : ℂ) :=
          continuousAt_id.sub continuousAt_const
        have hg_sum : ContinuousAt secondaryZetaPowerSeries.sum ((-1 : ℂ) - 1) := by
          have hshift : ((-1 : ℂ) - 1) = (-2 : ℂ) := by norm_num
          rwa [hshift]
        exact ContinuousAt.comp (f := fun z : ℂ ↦ z - 1) hg_sum hf_sub
      have hz : ((-1 : ℂ) + 1) * secondaryZetaPowerSeries.sum ((-1 : ℂ) - 1) = 0 := by ring
      exact hz ▸ (hc.tendsto.comp (hseq_ne.mono_right nhdsWithin_le_nhds))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlt2 : ‖((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) - 1‖ < 2 := by
      have heq : ((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) - 1 =
          (((1 / ((n : ℝ) + 1) - 2 : ℝ)) : ℂ) := by
        push_cast
        ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [abs_of_neg (by linarith)]
      linarith
    have hsum_eq : secondaryZetaPowerSeries.sum
        (((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) - 1) =
        secondaryZetaRegPart ((-1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
      rw [FormalMultilinearSeries.sum]
      refine ((hasSum_secondaryStieltjesCoeff_ball_two_of_rh hRH hlt2).congr_fun fun m ↦ ?_)
        |>.tsum_eq
      rw [secondaryZetaPowerSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      ring
    rw [hsum_eq]
  have heq0 := tendsto_nhds_unique hlim_zero hlim_pole
  have hneg : PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff 1 / Real.pi < 0 :=
    div_neg_of_neg_of_pos (PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff_neg (k := 0))
      Real.pi_pos
  exact hneg.ne (Complex.ofReal_eq_zero.mp heq0.symm)

/-- The Laurent regular-part power series $\sum_{n=0}^\infty \frac{C_n}{n!} (s - 1)^n$ has exact
radius of convergence $R = 2$, limited by the simple pole of $Z(s)$ at $s = -1$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L50`; discharging `RiemannHypothesis`
via `PaperLib.RiemannZeta.riemannHypothesis`; see
`radius_secondaryZetaPowerSeries_eq_two_of_rh`). -/
theorem radius_secondaryZetaPowerSeries_eq_two :
    secondaryZetaPowerSeries.radius = 2 :=
  radius_secondaryZetaPowerSeries_eq_two_of_rh PaperLib.RiemannZeta.riemannHypothesis

/-- Under `RiemannHypothesis`, for every $s \in \mathbb{C}$ outside the closed disk of radius $2$
around $1$ ($|s - 1| > 2$), the regular-part Taylor series
$\sum_{n=0}^\infty C_n \frac{(s - 1)^n}{n!}$ diverges
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L50`). -/
theorem not_summable_secondaryStieltjesCoeff_of_two_lt_norm_of_rh (hRH : RiemannHypothesis)
    {s : ℂ} (hs : 2 < ‖s - 1‖) :
    ¬ Summable
      (fun n : ℕ ↦ (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ)) := by
  intro hsum
  let r : ℝ≥0 := ‖s - 1‖₊
  have hterm_zero : Tendsto
      (fun n : ℕ ↦ ‖(secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ)‖)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsum.tendsto_atTop_zero
  have hp_zero : Tendsto (fun n : ℕ ↦ ‖secondaryZetaPowerSeries n‖ * (r : ℝ) ^ n)
      atTop (𝓝 0) := by
    refine hterm_zero.congr fun n ↦ ?_
    have hnorm_eq : ‖secondaryZetaPowerSeries n‖ =
        ‖(secondaryStieltjesCoeff n : ℂ) / (n.factorial : ℂ)‖ := by
      rw [secondaryZetaPowerSeries, FormalMultilinearSeries.ofScalars_norm]
    have hr_eq : (r : ℝ) = ‖s - 1‖ := rfl
    rw [hnorm_eq, hr_eq, mul_div_right_comm, norm_mul, norm_pow]
  have hle_rad : (r : ℝ≥0∞) ≤ secondaryZetaPowerSeries.radius :=
    secondaryZetaPowerSeries.le_radius_of_tendsto hp_zero
  rw [radius_secondaryZetaPowerSeries_eq_two_of_rh hRH] at hle_rad
  have hr_gt : (2 : ℝ≥0) < r := by exact_mod_cast hs
  exact not_lt_of_ge hle_rad (ENNReal.coe_lt_coe.mpr hr_gt)

/-- For every $s \in \mathbb{C}$ outside the closed disk of radius $2$ around $1$ ($|s - 1| > 2$),
the regular-part Taylor series $\sum_{n=0}^\infty C_n \frac{(s - 1)^n}{n!}$ diverges
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L50`; discharging `RiemannHypothesis`
via `PaperLib.RiemannZeta.riemannHypothesis`; see
`not_summable_secondaryStieltjesCoeff_of_two_lt_norm_of_rh`). -/
theorem not_summable_secondaryStieltjesCoeff_of_two_lt_norm {s : ℂ} (hs : 2 < ‖s - 1‖) :
    ¬ Summable
      (fun n : ℕ ↦ (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ)) :=
  not_summable_secondaryStieltjesCoeff_of_two_lt_norm_of_rh
    PaperLib.RiemannZeta.riemannHypothesis hs

end Papers.arxiv_2603_21555
