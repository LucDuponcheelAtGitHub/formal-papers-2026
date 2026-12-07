module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takara Sakai, Riki Kawase, "Coarse
   Preference Reporting in the Bottleneck Model: Approximate Strategyproofness and Efficiency",
   arXiv:2606.17400v1, https://arxiv.org/abs/2606.17400v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17400.ContinuousLimit

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Approximate Strategyproofness and Local-to-Global $O(\Delta^2)$ Bounds

This module formalizes Section 4.1--4.3 and Appendix B.4 of `arXiv:2606.17400v1`:
- $\varepsilon$-strategyproofness (`SlotGrid.IsEpsStrategyproof`, `dfn:eps_SP`, `eq:eps_SP`) and
  the tightest $\varepsilon$-strategyproofness parameter $\varepsilon^*(\Delta)$
  (`SlotGrid.epsStrategyproofParam`, `eq:eps_Delta_def`).
- Misreport gain $g_\Delta$ (`SlotGrid.misreportGain`, `eq:g_def`) and marginal slot gain $D$
  (`SlotGrid.marginalGain`).
- Universal generalized-cost representation, slotwise gradient bound (`eq:Gt_bound`), slot-level
  marginal gain bound (`eq:D_slot_bound`), and adjacent-slot quadratic bound
  (`lem:eps_quadratic`, `eq:eps_quadratic`).
- Global monotonicity of the generalized cost outside the truthful slot, yielding the sharp
  unconditional bound $\varepsilon^*(\Delta) \le \frac{1}{4}\ddot{c}_{\max}
  (\nu^{\mathrm{peak}}/\mu)\Delta^2$.

## Source correspondence

- `arXiv:2606.17400v1`, Section 4 (`dfn:eps_SP`, `eq:eps_SP`, `eq:eps_Delta_def`, `eq:g_def`,
  `lem:eps_quadratic`, `eq:eps_quadratic`), Appendix B.4 (`app:proof_eps_quadratic`), and
  Appendix B.5 (`eq:D_slot_bound`).
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter
open scoped BigOperators

public section

private lemma integral_pow_unit (n : ℕ) :
    (∫ v in (0 : ℝ)..1, (v : ℝ) ^ n) = 1 / ((n : ℝ) + 1) := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (v ^ n) v := fun v _ ↦ by
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    convert (hasDerivAt_pow (n + 1) v).div_const ((n : ℝ) + 1) using 1
    push_cast; field_simp [hpos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow n).intervalIntegrable 0 1)]
  simp

private lemma integral_id_unit : (∫ v in (0 : ℝ)..1, (v : ℝ)) = 1 / 2 := by
  have h := integral_pow_unit 1; norm_num at h; exact h

private lemma integral_one_sub_unit : (∫ v in (0 : ℝ)..1, (1 - v : ℝ)) = 1 / 2 := by
  have hid : IntervalIntegrable (fun v : ℝ ↦ v) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id_unit]; norm_num

private lemma integral_sq_unit : (∫ v in (0 : ℝ)..1, (v : ℝ) ^ 2) = 1 / 3 := by
  have h := integral_pow_unit 2; norm_num at h; exact h

namespace SlotGrid

/-! ### $\varepsilon$-Strategyproofness and Tightest Parameter (`dfn:eps_SP`, `eq:eps_Delta_def`) -/

/-- $\varepsilon$-strategyproofness (`dfn:eps_SP`, `eq:eps_SP`): no vehicle with true preferred
arrival time $\theta \in [\theta^-, \theta^+]$ can reduce its continuum decision cost by more
than $\varepsilon$ through unilateral slot misreporting. -/
@[expose] def IsEpsStrategyproof {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ ε : ℝ) : Prop :=
  ∀ θ ∈ Icc d.thetaMin d.thetaMax, ∀ j < g.M,
    g.decisionCost d c t₀ (g.roundIdx θ).1 θ ≤ g.decisionCost d c t₀ j θ + ε

theorem isEpsStrategyproof_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ ε : ℝ) :
    g.IsEpsStrategyproof d c t₀ ε ↔
      ∀ θ ∈ Icc d.thetaMin d.thetaMax, ∀ j < g.M,
        g.decisionCost d c t₀ (g.roundIdx θ).1 θ ≤ g.decisionCost d c t₀ j θ + ε := by
  change (∀ θ ∈ Icc d.thetaMin d.thetaMax, ∀ j < g.M,
    g.decisionCost d c t₀ (g.roundIdx θ).1 θ ≤ g.decisionCost d c t₀ j θ + ε) ↔ _
  exact Iff.rfl

/-- Setting $\varepsilon = 0$ in `IsEpsStrategyproof` recovers exact strategyproofness
(`dfn:SP`). -/
theorem IsEpsStrategyproof_zero_iff {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    g.IsEpsStrategyproof d c t₀ 0 ↔ g.IsStrategyproof d c t₀ := by
  simp only [g.isEpsStrategyproof_def d c, add_zero]
  rfl

/-- Unilateral misreport gain $g_\Delta(j; \theta) = C_\Delta(r_\Delta(\theta); \theta) -
C_\Delta(s_j; \theta)$ (`eq:g_def`). -/
@[expose] noncomputable def misreportGain {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) (j : ℕ) : ℝ :=
  g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ

theorem misreportGain_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) (j : ℕ) :
    g.misreportGain d c t₀ θ j =
      g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ := rfl

@[simp]
theorem misreportGain_self {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) :
    g.misreportGain d c t₀ θ (g.roundIdx θ).1 = 0 := by
  rw [g.misreportGain_def d c, sub_self]

/-- Slot-level marginal gain $D(m) = C_\Delta(s_m; \theta) - C_\Delta(s_{m+1}; \theta)$
(`paper.tex:1528`, `app:proof_epsilon_main`). -/
@[expose] noncomputable def marginalGain {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) (m : ℕ) : ℝ :=
  g.decisionCost d c t₀ m θ - g.decisionCost d c t₀ (m + 1) θ

theorem marginalGain_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) (m : ℕ) :
    g.marginalGain d c t₀ θ m =
      g.decisionCost d c t₀ m θ - g.decisionCost d c t₀ (m + 1) θ := rfl

theorem misreportGain_add_eq_sum_marginalGain {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) (k : ℕ) :
    g.misreportGain d c t₀ θ ((g.roundIdx θ).1 + k) =
      ∑ j ∈ Finset.range k, g.marginalGain d c t₀ θ ((g.roundIdx θ).1 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, g.misreportGain_def d c, g.misreportGain_def d c,
      g.marginalGain_def d c, ← Nat.add_assoc]
    ring

/-- Tightest $\varepsilon$-strategyproofness parameter $\varepsilon^*(\Delta)$
(`eq:eps_Delta_def`). -/
@[expose] noncomputable def epsStrategyproofParam {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
    v = max 0 (g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ)}

theorem epsStrategyproofParam_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    g.epsStrategyproofParam d c t₀ =
      sSup {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
        v = max 0 (g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ)} := rfl

/-- Generalized cost $G(\theta, t) = c(\theta, t) + p^*_\Delta(t)$ (`app:proof_eps_quadratic`). -/
@[expose] noncomputable def generalizedCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ t : ℝ) : ℝ :=
  c.cost θ t + g.toll d c t₀ t

theorem generalizedCost_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ t : ℝ) :
    g.generalizedCost d c t₀ θ t = c.cost θ t + g.toll d c t₀ t := rfl

/-- Unit-interval integral representation of `decisionCost`, valid uniformly for both positive
width ($W_\Delta(s_i) > 0$) and degenerate zero-width slots ($W_\Delta(s_i) = 0$). -/
theorem decisionCost_eq_unit_integral {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i : ℕ} (hi : i < g.M) (θ : ℝ) :
    g.decisionCost d c t₀ i θ =
      ∫ v in (0 : ℝ)..1,
        (c.cost θ (g.slotStart d t₀ i + v * g.slotWidth d i) +
          g.toll d c t₀ (g.slotStart d t₀ i + v * g.slotWidth d i)) := by
  rcases eq_or_lt_of_le (g.slotWidth_nonneg d i) with hw0 | hwpos
  · have hwz : g.slotWidth d i = 0 := hw0.symm
    rw [g.decisionCost_of_zero d c t₀ hi hwz]
    have hmem : g.slotStart d t₀ i ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i) :=
      ⟨le_rfl, g.slotStart_le_slotEnd d t₀ i⟩
    simp only [hwz, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [g.toll_eq_on_slot d c t₀ hi hmem]
    ring
  · rw [g.decisionCost_of_pos d c t₀ hwpos]
    set a := g.slotStart d t₀ i
    set W := g.slotWidth d i
    let G : ℝ → ℝ := fun t ↦ c.cost θ t + g.toll d c t₀ t
    have h1 := intervalIntegral.integral_comp_mul_right (fun x ↦ G (a + x)) (ne_of_gt hwpos)
      (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [zero_mul, one_mul, smul_eq_mul] at h1
    have h2 := intervalIntegral.integral_comp_add_left G a (a := (0 : ℝ)) (b := W)
    rw [add_zero, ← g.slotEnd_eq_slotStart_add d t₀ i] at h2
    rw [h1, h2, one_div]

private lemma bddAbove_epsGainSet {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    BddAbove {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
      v = max 0 (g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ)} := by
  have hcont_c : Continuous (fun p : ℝ × ℝ ↦ c.cost p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ c.cost p.1 p.2) = fun p ↦ c.profile (p.1 - p.2) from
      funext fun p ↦ c.cost_def p.1 p.2]
    exact c.continuous_profile.comp (continuous_fst.sub continuous_snd)
  obtain ⟨Bc, hBc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc d.thetaMin d.thetaMax ×ˢ Icc t₀ (t₀ + T)) hcont_c.continuousOn
  obtain ⟨Bp, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc t₀ (t₀ + T)) (g.continuous_toll d c t₀).continuousOn
  set B := max 0 Bc + max 0 Bp
  have hle_B : ∀ k < g.M, ∀ θ ∈ Icc d.thetaMin d.thetaMax, |g.decisionCost d c t₀ k θ| ≤ B := by
    intro k hk θ hθ
    rw [g.decisionCost_eq_unit_integral d c t₀ hk θ]
    have hG_cont : Continuous (fun v : ℝ ↦
        g.generalizedCost d c t₀ θ (g.slotStart d t₀ k + v * g.slotWidth d k)) :=
      ((c.continuous_cost_snd θ).add (g.continuous_toll d c t₀)).comp
        (continuous_const.add (continuous_id.mul continuous_const))
    calc |∫ v in (0 : ℝ)..1,
            (c.cost θ (g.slotStart d t₀ k + v * g.slotWidth d k) +
              g.toll d c t₀ (g.slotStart d t₀ k + v * g.slotWidth d k))|
        ≤ ∫ v in (0 : ℝ)..1,
            |g.generalizedCost d c t₀ θ (g.slotStart d t₀ k + v * g.slotWidth d k)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _v in (0 : ℝ)..1, B := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hG_cont.abs.intervalIntegrable 0 1) intervalIntegrable_const fun v hv ↦ ?_
          set t := g.slotStart d t₀ k + v * g.slotWidth d k
          have hw := g.slotWidth_nonneg d k
          have ht_act : t ∈ Icc t₀ (t₀ + T) :=
            ⟨le_trans (by simpa using g.monotone_slotStart d t₀ (Nat.zero_le k))
                (by dsimp [t]; nlinarith [hv.1]),
             le_trans (b := g.slotEnd d t₀ k)
                (by rw [g.slotEnd_eq_slotStart_add]; dsimp [t]; nlinarith [hv.2])
                (by rw [g.slotEnd_def, ← g.slotStart_M d t₀]
                    exact g.monotone_slotStart d t₀ (Nat.succ_le_of_lt hk))⟩
          have h1 : |c.cost θ t| ≤ Bc := by simpa [Real.norm_eq_abs] using hBc (θ, t) ⟨hθ, ht_act⟩
          have h2 : |g.toll d c t₀ t| ≤ Bp := by simpa [Real.norm_eq_abs] using hBp t ht_act
          exact le_trans (abs_add_le _ _)
            (add_le_add (le_trans h1 (le_max_right _ _)) (le_trans h2 (le_max_right _ _)))
      _ = B := by simp
  refine ⟨2 * B, ?_⟩
  rintro v ⟨θ, hθ, j, hj, rfl⟩
  have hB_nn : 0 ≤ B := add_nonneg (le_max_left 0 _) (le_max_left 0 _)
  have h1 := le_trans (le_abs_self _) (hle_B (g.roundIdx θ).1 (g.roundIdx θ).2 θ hθ)
  have h2 := le_trans (neg_le_abs _) (hle_B j hj θ hθ)
  exact max_le (by linarith) (by linarith)

private lemma nonempty_epsGainSet {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
      v = max 0 (g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ)}.Nonempty :=
  ⟨max 0 (g.decisionCost d c t₀ (g.roundIdx d.thetaMin).1 d.thetaMin -
      g.decisionCost d c t₀ 0 d.thetaMin),
    d.thetaMin, ⟨le_rfl, le_of_lt d.thetaMin_lt_thetaMax⟩, 0, g.M_pos, rfl⟩

theorem epsStrategyproofParam_nonneg {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    0 ≤ g.epsStrategyproofParam d c t₀ := by
  rw [epsStrategyproofParam_def]
  have hmem : (0 : ℝ) ∈ {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
      v = max 0 (g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ)} :=
    ⟨d.thetaMin, ⟨le_rfl, le_of_lt d.thetaMin_lt_thetaMax⟩, (g.roundIdx d.thetaMin).1,
      (g.roundIdx d.thetaMin).2, by simp⟩
  exact le_csSup (g.bddAbove_epsGainSet d c t₀) hmem

theorem isEpsStrategyproof_epsStrategyproofParam {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    g.IsEpsStrategyproof d c t₀ (g.epsStrategyproofParam d c t₀) := by
  intro θ hθ j hj
  have hmem : max 0 (g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ) ∈
      {v : ℝ | ∃ θ' ∈ Icc d.thetaMin d.thetaMax, ∃ j' < g.M,
        v = max 0 (g.decisionCost d c t₀ (g.roundIdx θ').1 θ' - g.decisionCost d c t₀ j' θ')} :=
    ⟨θ, hθ, j, hj, rfl⟩
  have hle := le_csSup (g.bddAbove_epsGainSet d c t₀) hmem
  rw [← epsStrategyproofParam_def] at hle
  linarith [le_max_right 0 (g.decisionCost d c t₀ (g.roundIdx θ).1 θ - g.decisionCost d c t₀ j θ)]

/-- `epsStrategyproofParam` is the tightest nonnegative $\varepsilon$ satisfying
`IsEpsStrategyproof`. -/
theorem epsStrategyproofParam_le_iff {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    g.epsStrategyproofParam d c t₀ ≤ ε ↔ g.IsEpsStrategyproof d c t₀ ε := by
  constructor
  · intro hle θ hθ j hj
    have hsp := g.isEpsStrategyproof_epsStrategyproofParam d c t₀ θ hθ j hj
    linarith
  · intro hsp
    rw [epsStrategyproofParam_def]
    refine csSup_le (g.nonempty_epsGainSet d c t₀) ?_
    rintro v ⟨θ, hθ, j, hj, rfl⟩
    exact max_le hε (by linarith [hsp θ hθ j hj])

/-! ### Slotwise Gradient Bound, Adjacent Gain (`lem:eps_quadratic`), and Global Monotonicity -/

/-- Slotwise gradient Lipschitz bound for the generalized cost on $\mathcal{T} = [0, T]$
(`eq:Gt_bound`): for $\theta \in [0, T]$ and any slot $m < M$,
$|G(\theta, t_1) - G(\theta, t_2)| \le \ddot{c}_{\max} |\theta - s_m| |t_1 - t_2|$ for
$t_1, t_2 \in [t^-_\Delta(s_m), t^+_\Delta(s_m)]$ at $t_0 = 0$. -/
theorem abs_generalizedCost_sub_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {m : ℕ} (hm : m < g.M) {θ : ℝ} (hθ : θ ∈ Icc 0 T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (g.slotStart d 0 m) (g.slotEnd d 0 m))
    (ht₂ : t₂ ∈ Icc (g.slotStart d 0 m) (g.slotEnd d 0 m)) :
    |g.generalizedCost d c.toScheduleCostBase 0 θ t₁ -
        g.generalizedCost d c.toScheduleCostBase 0 θ t₂| ≤
      c.ddotMax * |θ - g.slotCenter m| * |t₁ - t₂| := by
  rw [generalizedCost_def, generalizedCost_def,
    g.toll_eq_on_slot d c.toScheduleCostBase 0 hm ht₁,
    g.toll_eq_on_slot d c.toScheduleCostBase 0 hm ht₂]
  have hdiff : (c.cost θ t₁ + (g.eqCost d c.toScheduleCostBase 0 m -
        c.cost (g.slotCenter m) t₁)) -
      (c.cost θ t₂ + (g.eqCost d c.toScheduleCostBase 0 m -
        c.cost (g.slotCenter m) t₂)) =
      (c.cost θ t₁ - c.cost (g.slotCenter m) t₁) -
        (c.cost θ t₂ - c.cost (g.slotCenter m) t₂) := by ring
  rw [hdiff]
  let H : ℝ → ℝ := fun t ↦ c.cost θ t - c.cost (g.slotCenter m) t
  let H' : ℝ → ℝ := fun t ↦ -c.profileDeriv (θ - t) + c.profileDeriv (g.slotCenter m - t)
  have hH_deriv : ∀ t ∈ uIcc t₂ t₁, HasDerivAt H (H' t) t := fun t _ ↦ by
    convert (c.hasDerivAt_cost_snd θ t).sub (c.hasDerivAt_cost_snd (g.slotCenter m) t) using 1
    dsimp [H']; ring
  have hH'_cont : Continuous H' :=
    ((c.continuous_profileDeriv.comp (continuous_const.sub continuous_id)).neg).add
      (c.continuous_profileDeriv.comp (continuous_const.sub continuous_id))
  have hftc : H t₁ - H t₂ = ∫ t in t₂..t₁, H' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      (hH'_cont.intervalIntegrable t₂ t₁)).symm
  change |H t₁ - H t₂| ≤ _
  rw [hftc]
  have h0m : 0 ≤ g.slotStart d 0 m := by
    simpa using g.monotone_slotStart d 0 (Nat.zero_le m)
  have hmT : g.slotEnd d 0 m ≤ T := by
    have hM := g.slotStart_M d 0
    rw [zero_add] at hM
    rw [g.slotEnd_def]
    exact le_trans (g.monotone_slotStart d 0 (Nat.succ_le_of_lt hm)) hM.le
  have ht0T : ∀ t ∈ uIcc t₂ t₁, t ∈ Icc 0 T := fun t ht ↦ by
    have hsub := uIcc_subset_Icc ht₂ ht₁ ht
    exact ⟨le_trans h0m hsub.1, le_trans hsub.2 hmT⟩
  have hsc0T := g.slotCenter_mem_Icc hm
  have hbound : ∀ t ∈ uIoc t₂ t₁, ‖H' t‖ ≤ c.ddotMax * |θ - g.slotCenter m| := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have htIcc := ht0T t (uIoc_subset_uIcc ht)
    have hθt : θ - t ∈ Icc (-T) T := ⟨by linarith [hθ.1, htIcc.2], by linarith [hθ.2, htIcc.1]⟩
    have hst : g.slotCenter m - t ∈ Icc (-T) T :=
      ⟨by linarith [hsc0T.1, htIcc.2], by linarith [hsc0T.2, htIcc.1]⟩
    have hl := c.abs_profileDeriv_sub_le hθt hst
    have harg : (g.slotCenter m - t) - (θ - t) = -(θ - g.slotCenter m) := by ring
    rw [harg, abs_neg] at hl
    simpa [H', sub_eq_neg_add] using hl
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

private lemma abs_decisionCost_sub_generalizedCost_endpoint_le {T : ℝ} (g : SlotGrid T)
    (d : DemandDensity T) (c : ScheduleDelayCost T) {m : ℕ} (hm : m < g.M) {θ : ℝ}
    (hθ : θ ∈ Icc 0 T) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    |g.decisionCost d c.toScheduleCostBase 0 m θ -
        g.generalizedCost d c.toScheduleCostBase 0 θ
          (g.slotStart d 0 m + u * g.slotWidth d m)| ≤
      (1 / 2) * c.ddotMax * g.slotWidth d m * |θ - g.slotCenter m| := by
  rw [g.decisionCost_eq_unit_integral d c.toScheduleCostBase 0 hm θ]
  set a := g.slotStart d 0 m
  set W := g.slotWidth d m
  set tᵤ := a + u * W
  have hw := g.slotWidth_nonneg d m
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> norm_num
  have htᵤ_mem : tᵤ ∈ Icc a (g.slotEnd d 0 m) :=
    ⟨by nlinarith [hu_mem.1], by rw [g.slotEnd_eq_slotStart_add]; nlinarith [hu_mem.2]⟩
  have hG_cont : Continuous (fun v : ℝ ↦
      g.generalizedCost d c.toScheduleCostBase 0 θ (a + v * W)) :=
    ((c.continuous_cost_snd θ).add (g.continuous_toll d c.toScheduleCostBase 0)).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hsub : (∫ v in (0 : ℝ)..1,
        (c.cost θ (a + v * W) + g.toll d c.toScheduleCostBase 0 (a + v * W))) -
        g.generalizedCost d c.toScheduleCostBase 0 θ tᵤ =
      ∫ v in (0 : ℝ)..1,
        (g.generalizedCost d c.toScheduleCostBase 0 θ (a + v * W) -
          g.generalizedCost d c.toScheduleCostBase 0 θ tᵤ) := by
    rw [intervalIntegral.integral_sub (hG_cont.intervalIntegrable 0 1) intervalIntegrable_const]
    simp [generalizedCost_def]
  have hint_abs : ∫ v in (0 : ℝ)..1, |v - u| = 1 / 2 := by
    rcases hu with rfl | rfl
    · rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦ v) fun v hv ↦ by
        rw [uIcc_of_le zero_le_one] at hv; simp [abs_of_nonneg hv.1]]
      exact integral_id_unit
    · rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦ 1 - v) fun v hv ↦ by
        rw [uIcc_of_le zero_le_one] at hv; rw [abs_of_nonpos (sub_nonpos.mpr hv.2), neg_sub]]
      exact integral_one_sub_unit
  rw [hsub]
  calc |∫ v in (0 : ℝ)..1,
          (g.generalizedCost d c.toScheduleCostBase 0 θ (a + v * W) -
            g.generalizedCost d c.toScheduleCostBase 0 θ tᵤ)|
      ≤ ∫ v in (0 : ℝ)..1,
          |g.generalizedCost d c.toScheduleCostBase 0 θ (a + v * W) -
            g.generalizedCost d c.toScheduleCostBase 0 θ tᵤ| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ v in (0 : ℝ)..1, (c.ddotMax * |θ - g.slotCenter m| * W) * |v - u| :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hG_cont.sub continuous_const).abs.intervalIntegrable 0 1)
          ((continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable 0 1)
          fun v hv ↦ by
            have hmem1 : a + v * W ∈ Icc a (g.slotEnd d 0 m) :=
              ⟨by nlinarith [hv.1], by rw [g.slotEnd_eq_slotStart_add]; nlinarith [hv.2]⟩
            have hb := g.abs_generalizedCost_sub_le d c hm hθ hmem1 htᵤ_mem
            have hdist : |(a + v * W) - tᵤ| = W * |v - u| := by
              rw [show (a + v * W) - tᵤ = W * (v - u) by dsimp [tᵤ]; ring,
                abs_mul, abs_of_nonneg hw]
            rw [hdist] at hb; linarith
    _ = (1 / 2) * c.ddotMax * W * |θ - g.slotCenter m| := by
        rw [intervalIntegral.integral_const_mul, hint_abs]; ring

/-- Adjacent slot marginal gain bound on $\mathcal{T} = [0, T]$ valid for arbitrary unequal slot
widths (including zero-width slots): for $\theta \in [0, T]$,
$|D(m)| \le \frac{1}{2}\ddot{c}_{\max}(W_m |\theta - s_m| + W_{m+1}|\theta - s_{m+1}|)$. -/
theorem abs_marginalGain_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {m : ℕ} (hm : m + 1 < g.M) {θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    |g.marginalGain d c.toScheduleCostBase 0 θ m| ≤
      (1 / 2) * c.ddotMax *
        (g.slotWidth d m * |θ - g.slotCenter m| +
          g.slotWidth d (m + 1) * |θ - g.slotCenter (m + 1)|) := by
  set b := g.slotStart d 0 (m + 1)
  have h1 := g.abs_decisionCost_sub_generalizedCost_endpoint_le d c (Nat.lt_of_succ_lt hm) hθ
    (u := 1) (Or.inr rfl)
  have h2 := g.abs_decisionCost_sub_generalizedCost_endpoint_le d c hm hθ (u := 0) (Or.inl rfl)
  rw [one_mul, ← g.slotEnd_eq_slotStart_add, g.slotEnd_def] at h1
  rw [zero_mul, add_zero] at h2
  rw [marginalGain_def, show g.decisionCost d c.toScheduleCostBase 0 m θ -
      g.decisionCost d c.toScheduleCostBase 0 (m + 1) θ =
      (g.decisionCost d c.toScheduleCostBase 0 m θ -
        g.generalizedCost d c.toScheduleCostBase 0 θ b) -
      (g.decisionCost d c.toScheduleCostBase 0 (m + 1) θ -
        g.generalizedCost d c.toScheduleCostBase 0 θ b) by ring]
  have htri := abs_sub
    (g.decisionCost d c.toScheduleCostBase 0 m θ -
      g.generalizedCost d c.toScheduleCostBase 0 θ b)
    (g.decisionCost d c.toScheduleCostBase 0 (m + 1) θ -
      g.generalizedCost d c.toScheduleCostBase 0 θ b)
  linarith

/-- Slot-level quadratic marginal gain bound (`eq:D_slot_bound`) on $\mathcal{T} = [0, T]$: for
$\theta \in [0, T]$ with truthful slot $i = \mathrm{roundIdx}(\theta)$ and $i + j + 1 < M$,
$|D(i + j)| \le \ddot{c}_{\max} (\nu^{\mathrm{peak}}/\mu) (j + 1) \Delta^2$ at $t_0 = 0$. -/
theorem abs_marginalGain_slot_bound {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {θ : ℝ} (hθ : θ ∈ Icc 0 T) {j : ℕ}
    (hj : (g.roundIdx θ).1 + j + 1 < g.M) :
    |g.marginalGain d c.toScheduleCostBase 0 θ ((g.roundIdx θ).1 + j)| ≤
      c.ddotMax * (d.peakRate / d.mu) * ((j : ℝ) + 1) * g.delta ^ 2 := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos g.T_pos
  set i := (g.roundIdx θ).1
  have hround : |θ - g.slotCenter i| ≤ g.delta / 2 := by
    simpa [g.roundSlot_def] using g.abs_sub_roundSlot_le hθ
  have hdist : ∀ k : ℕ, |θ - g.slotCenter (i + k)| ≤ ((k : ℝ) + 1 / 2) * g.delta := fun k ↦ by
    have hsc : |g.slotCenter i - g.slotCenter (i + k)| = (k : ℝ) * g.delta := by
      rw [g.slotCenter_sub_slotCenter,
        show ((i : ℝ) - ((i + k : ℕ) : ℝ)) * g.delta = -((k : ℝ) * g.delta) by push_cast; ring,
        abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (le_of_lt g.delta_pos))]
    rw [show θ - g.slotCenter (i + k) =
      (θ - g.slotCenter i) + (g.slotCenter i - g.slotCenter (i + k)) by ring]
    have htri := abs_add_le (θ - g.slotCenter i) (g.slotCenter i - g.slotCenter (i + k))
    linarith
  have hd2 : |θ - g.slotCenter (i + j + 1)| ≤ ((j : ℝ) + 3 / 2) * g.delta := by
    have := hdist (j + 1); rw [← Nat.add_assoc] at this; push_cast at this; linarith
  have hpr_nn : 0 ≤ (d.peakRate / d.mu) * g.delta :=
    mul_nonneg (div_nonneg (le_of_lt d.peakRate_pos) (le_of_lt d.mu_pos)) (le_of_lt g.delta_pos)
  have hm1 := mul_le_mul (g.slotWidth_le_peakRatio_mul_delta d (i + j)) (hdist j)
    (abs_nonneg _) hpr_nn
  have hm2 := mul_le_mul (g.slotWidth_le_peakRatio_mul_delta d (i + j + 1)) hd2
    (abs_nonneg _) hpr_nn
  have h1 := g.abs_marginalGain_le d c hj hθ
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by linarith [hdmax_pos] :
    0 ≤ (1 / 2) * c.ddotMax)
  linarith [show (1 / 2) * c.ddotMax *
      ((d.peakRate / d.mu) * g.delta * (((j : ℝ) + 1 / 2) * g.delta) +
        (d.peakRate / d.mu) * g.delta * (((j : ℝ) + 3 / 2) * g.delta)) =
      c.ddotMax * (d.peakRate / d.mu) * ((j : ℝ) + 1) * g.delta ^ 2 by ring]

/-- Adjacent-slot quadratic misreport bound in the $+1$ direction (`lem:eps_quadratic`,
`eq:eps_quadratic`) on $\mathcal{T} = [0, T]$. -/
theorem abs_misreportGain_adj_right {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {θ : ℝ} (hθ : θ ∈ Icc 0 T)
    (hi : (g.roundIdx θ).1 + 1 < g.M) :
    |g.misreportGain d c.toScheduleCostBase 0 θ ((g.roundIdx θ).1 + 1)| ≤
      c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 := by
  simpa [misreportGain_def, marginalGain_def] using
    g.abs_marginalGain_slot_bound d c hθ (j := 0) (by simpa using hi)

/-- Adjacent-slot quadratic misreport bound in the $-1$ direction (`lem:eps_quadratic`,
`eq:eps_quadratic`) on $\mathcal{T} = [0, T]$. -/
theorem abs_misreportGain_adj_left {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {θ : ℝ} (hθ : θ ∈ Icc 0 T)
    (hi : 0 < (g.roundIdx θ).1) :
    |g.misreportGain d c.toScheduleCostBase 0 θ ((g.roundIdx θ).1 - 1)| ≤
      c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos g.T_pos
  set i := (g.roundIdx θ).1
  have hsucc : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have h1 := g.abs_marginalGain_le d c (by rw [hsucc]; exact (g.roundIdx θ).2) hθ
  rw [hsucc] at h1
  have hround : |θ - g.slotCenter i| ≤ g.delta / 2 := by
    simpa [g.roundSlot_def] using g.abs_sub_roundSlot_le hθ
  have hdist_prev : |θ - g.slotCenter (i - 1)| ≤ (3 / 2) * g.delta := by
    have hsc : g.slotCenter i = g.slotCenter (i - 1) + g.delta := by
      have := g.slotCenter_succ (i - 1); rwa [hsucc] at this
    rw [show θ - g.slotCenter (i - 1) = (θ - g.slotCenter i) + g.delta by linarith]
    have htri := abs_add_le (θ - g.slotCenter i) g.delta
    rw [abs_of_pos g.delta_pos] at htri; linarith
  have hpr_nn : 0 ≤ (d.peakRate / d.mu) * g.delta :=
    mul_nonneg (div_nonneg (le_of_lt d.peakRate_pos) (le_of_lt d.mu_pos)) (le_of_lt g.delta_pos)
  have hm1 := mul_le_mul (g.slotWidth_le_peakRatio_mul_delta d (i - 1)) hdist_prev
    (abs_nonneg _) hpr_nn
  have hm2 := mul_le_mul (g.slotWidth_le_peakRatio_mul_delta d i) hround (abs_nonneg _) hpr_nn
  rw [show |g.misreportGain d c.toScheduleCostBase 0 θ (i - 1)| =
      |g.marginalGain d c.toScheduleCostBase 0 θ (i - 1)| by
        rw [misreportGain_def, marginalGain_def, hsucc, abs_sub_comm]]
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by linarith [hdmax_pos] :
    0 ≤ (1 / 2) * c.ddotMax)
  linarith [show (1 / 2) * c.ddotMax *
      ((d.peakRate / d.mu) * g.delta * ((3 / 2) * g.delta) +
        (d.peakRate / d.mu) * g.delta * (g.delta / 2)) =
      c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 by ring]

private lemma monotoneOn_of_slot_monotone {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (t₀ : ℝ) {F : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hslot : ∀ m, a ≤ m → m < b →
      MonotoneOn F (Icc (g.slotStart d t₀ m) (g.slotEnd d t₀ m))) :
    MonotoneOn F (Icc (g.slotStart d t₀ a) (g.slotStart d t₀ b)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero =>
    intro x hx y hy hxy
    rw [le_antisymm hxy (le_trans hy.2 hx.1)]
  | succ k ih =>
    intro x hx y hy hxy
    set mid := g.slotStart d t₀ (a + k)
    have hih := ih (Nat.le_add_right a k) fun m hm1 hm2 ↦ hslot m hm1 (Nat.lt_succ_of_lt hm2)
    have hlast := hslot (a + k) (Nat.le_add_right a k) (Nat.lt_succ_self (a + k))
    rw [g.slotEnd_def, Nat.add_assoc] at hlast
    have hmid_lo : g.slotStart d t₀ a ≤ mid := g.monotone_slotStart d t₀ (Nat.le_add_right a k)
    have hmid_hi : mid ≤ g.slotStart d t₀ (a + (k + 1)) := by
      rw [← Nat.add_assoc]; exact g.slotStart_le_slotEnd d t₀ (a + k)
    rcases le_total y mid with hym | hmy
    · exact hih ⟨hx.1, le_trans hxy hym⟩ ⟨le_trans hx.1 hxy, hym⟩ hxy
    · rcases le_total mid x with hmx | hxm
      · exact hlast ⟨hmx, le_trans hxy hy.2⟩ ⟨hmy, hy.2⟩ hxy
      · exact le_trans (hih ⟨hx.1, hxm⟩ ⟨hmid_lo, le_rfl⟩ hxm)
          (hlast ⟨le_rfl, hmid_hi⟩ ⟨hmy, hy.2⟩ hmy)

private lemma generalizedCost_sub_eq_integral {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) {m : ℕ} (hm : m < g.M) {x y : ℝ}
    (hx : x ∈ Icc (g.slotStart d t₀ m) (g.slotEnd d t₀ m))
    (hy : y ∈ Icc (g.slotStart d t₀ m) (g.slotEnd d t₀ m)) :
    g.generalizedCost d c t₀ θ y - g.generalizedCost d c t₀ θ x =
      ∫ t in x..y, (c.profileDeriv (g.slotCenter m - t) - c.profileDeriv (θ - t)) := by
  rw [generalizedCost_def, generalizedCost_def,
    g.toll_eq_on_slot d c t₀ hm hx, g.toll_eq_on_slot d c t₀ hm hy]
  have hd : ∀ t ∈ uIcc x y, HasDerivAt (fun s ↦ c.cost θ s - c.cost (g.slotCenter m) s)
      (c.profileDeriv (g.slotCenter m - t) - c.profileDeriv (θ - t)) t := fun t _ ↦ by
    convert (c.hasDerivAt_cost_snd θ t).sub (c.hasDerivAt_cost_snd (g.slotCenter m) t) using 1
    ring
  have hcont : Continuous (fun t ↦ c.profileDeriv (g.slotCenter m - t) - c.profileDeriv (θ - t)) :=
    (c.continuous_profileDeriv.comp (continuous_const.sub continuous_id)).sub
      (c.continuous_profileDeriv.comp (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable x y)]
  ring

private lemma generalizedCost_slot_mono_of_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) {m : ℕ} (hm : m < g.M) (hle : θ ≤ g.slotCenter m) :
    MonotoneOn (g.generalizedCost d c t₀ θ) (Icc (g.slotStart d t₀ m) (g.slotEnd d t₀ m)) := by
  intro x hx y hy hxy
  rw [← sub_nonneg, g.generalizedCost_sub_eq_integral d c t₀ θ hm hx hy]
  exact intervalIntegral.integral_nonneg hxy fun t _ ↦
    sub_nonneg.mpr (c.monotone_profileDeriv (by linarith))

private lemma generalizedCost_slot_anti_of_ge {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ θ : ℝ) {m : ℕ} (hm : m < g.M) (hge : g.slotCenter m ≤ θ) :
    MonotoneOn (fun t ↦ -g.generalizedCost d c t₀ θ t)
      (Icc (g.slotStart d t₀ m) (g.slotEnd d t₀ m)) := by
  intro x hx y hy hxy
  dsimp only
  have hsub : 0 ≤ -(g.generalizedCost d c t₀ θ y - g.generalizedCost d c t₀ θ x) := by
    rw [g.generalizedCost_sub_eq_integral d c t₀ θ hm hx hy, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hxy fun t _ ↦ by
      have := c.monotone_profileDeriv (by linarith : g.slotCenter m - t ≤ θ - t)
      linarith
  linarith

/-- Global right monotonicity of the generalized cost $G(\theta, t)$ beyond the truthful slot
interval: for $\theta \in [0, T]$ with truthful slot $i$, $t \mapsto G(\theta, t)$ is nondecreasing
on $[t^+_\Delta(s_i), t_0 + T]$. -/
theorem generalizedCost_monotone_right {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 T) {t₁ t₂ : ℝ}
    (ht₁ : g.slotEnd d t₀ (g.roundIdx θ).1 ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ t₀ + T) :
    g.generalizedCost d c t₀ θ t₁ ≤ g.generalizedCost d c t₀ θ t₂ := by
  set i := (g.roundIdx θ).1
  have hround : |θ - g.slotCenter i| ≤ g.delta / 2 := by
    simpa [g.roundSlot_def] using g.abs_sub_roundSlot_le hθ
  have hθ_le : θ ≤ g.slotCenter i + g.delta / 2 := by linarith [(abs_le.mp hround).2]
  have hmono := g.monotoneOn_of_slot_monotone d t₀ (F := g.generalizedCost d c t₀ θ)
    (Nat.succ_le_of_lt (g.roundIdx θ).2) fun m hm1 hm2 ↦ by
      refine g.generalizedCost_slot_mono_of_le d c t₀ θ hm2 ?_
      have hmi : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
      have hsc := g.slotCenter_sub_slotCenter m i
      nlinarith [g.delta_pos]
  rw [← g.slotEnd_def, g.slotStart_M] at hmono
  exact hmono ⟨ht₁, le_trans h12 ht₂⟩ ⟨le_trans ht₁ h12, ht₂⟩ h12

/-- Global left antitonicity of the generalized cost $G(\theta, t)$ before the truthful slot
interval: for $\theta \in [0, T]$ with truthful slot $i$, $t \mapsto G(\theta, t)$ is
nonincreasing on $[t_0, t^-_\Delta(s_i)]$. -/
theorem generalizedCost_antitone_left {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 T) {t₁ t₂ : ℝ}
    (ht₁ : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ g.slotStart d t₀ (g.roundIdx θ).1) :
    g.generalizedCost d c t₀ θ t₂ ≤ g.generalizedCost d c t₀ θ t₁ := by
  set i := (g.roundIdx θ).1
  have hround : |θ - g.slotCenter i| ≤ g.delta / 2 := by
    simpa [g.roundSlot_def] using g.abs_sub_roundSlot_le hθ
  have hθ_ge : g.slotCenter i - g.delta / 2 ≤ θ := by linarith [(abs_le.mp hround).1]
  have hanti := g.monotoneOn_of_slot_monotone d t₀ (F := fun t ↦ -g.generalizedCost d c t₀ θ t)
    (Nat.zero_le i) fun m _ hm2 ↦ by
      refine g.generalizedCost_slot_anti_of_ge d c t₀ θ (lt_trans hm2 (g.roundIdx θ).2) ?_
      have hmi : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm2
      have hsc := g.slotCenter_sub_slotCenter i m
      nlinarith [g.delta_pos]
  rw [g.slotStart_zero] at hanti
  have hle := hanti ⟨ht₁, le_trans h12 ht₂⟩ ⟨le_trans ht₁ h12, ht₂⟩ h12
  dsimp only at hle
  linarith

/-- Sharp unconditional global misreport bound on $\mathcal{T} = [0, T]$: for every
$\theta \in [0, T]$ and every slot $j < M$,
$g_\Delta(j; \theta) \le \frac{1}{4}\ddot{c}_{\max}(\nu^{\mathrm{peak}}/\mu)\Delta^2$. -/
theorem misreportGain_le_quarter_quadratic {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {θ : ℝ} (hθ : θ ∈ Icc 0 T) {j : ℕ} (hj : j < g.M) :
    g.misreportGain d c.toScheduleCostBase 0 θ j ≤
      (1 / 4) * c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos g.T_pos
  set i := (g.roundIdx θ).1
  have hi : i < g.M := (g.roundIdx θ).2
  have hround : |θ - g.slotCenter i| ≤ g.delta / 2 := by
    simpa [g.roundSlot_def] using g.abs_sub_roundSlot_le hθ
  have hquarter : (1 / 2) * c.ddotMax * g.slotWidth d i * |θ - g.slotCenter i| ≤
      (1 / 4) * c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 := by
    have hpr_nn : 0 ≤ (d.peakRate / d.mu) * g.delta :=
      mul_nonneg (div_nonneg (le_of_lt d.peakRate_pos) (le_of_lt d.mu_pos)) (le_of_lt g.delta_pos)
    have hprod := mul_le_mul (g.slotWidth_le_peakRatio_mul_delta d i) hround (abs_nonneg _) hpr_nn
    calc (1 / 2) * c.ddotMax * g.slotWidth d i * |θ - g.slotCenter i|
        = ((1 / 2) * c.ddotMax) * (g.slotWidth d i * |θ - g.slotCenter i|) := by ring
      _ ≤ ((1 / 2) * c.ddotMax) * ((d.peakRate / d.mu) * g.delta * (g.delta / 2)) :=
          mul_le_mul_of_nonneg_left hprod (by linarith [hdmax_pos])
      _ = (1 / 4) * c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 := by ring
  have hle_dec : ∀ p : ℝ, (∀ v ∈ Icc (0 : ℝ) 1,
      p ≤ g.generalizedCost d c.toScheduleCostBase 0 θ
        (g.slotStart d 0 j + v * g.slotWidth d j)) →
      p ≤ g.decisionCost d c.toScheduleCostBase 0 j θ := fun p hp ↦ by
    have hG_cont : Continuous (fun v : ℝ ↦
        g.generalizedCost d c.toScheduleCostBase 0 θ
          (g.slotStart d 0 j + v * g.slotWidth d j)) :=
      ((c.continuous_cost_snd θ).add (g.continuous_toll d c.toScheduleCostBase 0)).comp
        (continuous_const.add (continuous_id.mul continuous_const))
    rw [g.decisionCost_eq_unit_integral d c.toScheduleCostBase 0 hj θ]
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := volume)) (hG_cont.intervalIntegrable 0 1) hp
    simpa only [generalizedCost_def, intervalIntegral.integral_const, sub_zero, one_smul] using hm
  have hle_end : ∀ v ∈ Icc (0 : ℝ) 1,
      g.slotStart d 0 j + v * g.slotWidth d j ≤ g.slotEnd d 0 j := fun v hv ↦ by
    rw [g.slotEnd_eq_slotStart_add]; nlinarith [g.slotWidth_nonneg d j, hv.2]
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hCj_ge := hle_dec (g.generalizedCost d c.toScheduleCostBase 0 θ (g.slotStart d 0 i))
      fun v hv ↦ by
        have ht0 : 0 ≤ g.slotStart d 0 j + v * g.slotWidth d j := by
          have h0 : 0 ≤ g.slotStart d 0 j := by
            simpa using g.monotone_slotStart d 0 (Nat.zero_le j)
          nlinarith [g.slotWidth_nonneg d j, hv.1]
        have hti : g.slotStart d 0 j + v * g.slotWidth d j ≤ g.slotStart d 0 i :=
          le_trans (hle_end v hv) (by
            rw [g.slotEnd_def]; exact g.monotone_slotStart d 0 (Nat.succ_le_of_lt hji))
        exact g.generalizedCost_antitone_left d c.toScheduleCostBase 0 hθ ht0 hti le_rfl
    have hCi := g.abs_decisionCost_sub_generalizedCost_endpoint_le d c hi hθ (u := 0) (Or.inl rfl)
    rw [zero_mul, add_zero] at hCi
    rw [misreportGain_def]; linarith [(abs_le.mp hCi).2]
  · rw [misreportGain_self]
    have := div_pos d.peakRate_pos d.mu_pos; positivity
  · have hCj_ge := hle_dec (g.generalizedCost d c.toScheduleCostBase 0 θ (g.slotEnd d 0 i))
      fun v hv ↦ by
        have hti : g.slotEnd d 0 i ≤ g.slotStart d 0 j + v * g.slotWidth d j := by
          have h1 : g.slotEnd d 0 i ≤ g.slotStart d 0 j :=
            g.monotone_slotStart d 0 (Nat.succ_le_of_lt hij)
          nlinarith [g.slotWidth_nonneg d j, hv.1]
        have htT : g.slotStart d 0 j + v * g.slotWidth d j ≤ 0 + T :=
          le_trans (hle_end v hv) (by
            rw [g.slotEnd_def, ← g.slotStart_M d 0]
            exact g.monotone_slotStart d 0 (Nat.succ_le_of_lt hj))
        exact g.generalizedCost_monotone_right d c.toScheduleCostBase 0 hθ le_rfl hti htT
    have hCi := g.abs_decisionCost_sub_generalizedCost_endpoint_le d c hi hθ (u := 1) (Or.inr rfl)
    rw [one_mul, ← g.slotEnd_eq_slotStart_add] at hCi
    rw [misreportGain_def]; linarith [(abs_le.mp hCi).2]

/-- Sharp unconditional global $\mathcal{O}(\Delta^2)$ bound on $\varepsilon^*(\Delta)$ on
$\mathcal{T} = [0, T]$: for all grids `g`, demand densities `d`, and schedule delay costs `c`,
$\varepsilon^*(\Delta) \le \frac{1}{4}\ddot{c}_{\max}(\nu^{\mathrm{peak}}/\mu)\Delta^2$ at
$t_0 = 0$. -/
theorem epsStrategyproofParam_le_quarter_quadratic {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    g.epsStrategyproofParam d c.toScheduleCostBase 0 ≤
      (1 / 4) * c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos g.T_pos
  have hnn : 0 ≤ (1 / 4) * c.ddotMax * (d.peakRate / d.mu) * g.delta ^ 2 := by
    have := div_pos d.peakRate_pos d.mu_pos; positivity
  rw [g.epsStrategyproofParam_le_iff d c.toScheduleCostBase 0 hnn]
  intro θ hθ j hj
  have hθ0T : θ ∈ Icc 0 T := ⟨le_trans d.thetaMin_nonneg hθ.1, le_trans hθ.2 d.thetaMax_le_T⟩
  have hmg := g.misreportGain_le_quarter_quadratic d c hθ0T hj
  rw [misreportGain_def] at hmg
  linarith


end SlotGrid

end

end Papers.arxiv_2606_17400
