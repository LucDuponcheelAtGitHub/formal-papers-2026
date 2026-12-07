module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyin Ma, Xinxin Zhang, "Optimal Savings
   under Transition Uncertainty and Learning Dynamics", arXiv:2603.08663 (v1),
   https://arxiv.org/abs/2603.08663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08663.TimeIteration
public import Papers.arxiv_2603_08663.EndogenousGrid

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sufficiency of Euler and Transversality Conditions and Optimality of `c*`

Formalizes Propositions 2.1–2.2 and Theorem 2.1(2) of `arXiv:2603.08663v1`.

## Main declarations
* Prop 2.1: `SavingsModel.UnclampedEulerCondition`,
  `SavingsModel.EulerCondition.toUnclampedEulerCondition_of_marginalAtZero_eq_top`,
  `SavingsModel.overtakes_of_unclampedEuler_of_transversality`,
  `SavingsModel.isOptimalPolicy_of_unclampedEuler_of_transversality`,
  `SavingsModel.isOptimalPolicy_of_euler_of_transversality_of_marginalAtZero_eq_top`.
* Prop 2.2 (`+ _of_expected`): `SavingsModel.CandidatePolicy.transversalityCondition`,
  `SavingsModel.isOptimalPolicy_of_candidate_unclampedEuler`,
  `SavingsModel.isOptimalPolicy_of_candidate_euler_of_marginalAtZero_eq_top`.
* Thm 2.1(2) (`+ _of_expected`): `SavingsModel.optimalPolicy_isOptimalPolicy_of_unclampedEuler`,
  `SavingsModel.optimalPolicy_isOptimalPolicy`, `SavingsModel.unique_isOptimalPolicy`,
  `SavingsModel.unique_optimal_candidatePolicy_of_unclampedEuler`,
  `SavingsModel.unique_optimal_candidatePolicy`.
* Calibrated non-vacuity: `calibratedBayesianModel_optimalPolicy_isOptimalPolicy`,
  `calibratedBayesianModel_optimalPolicy_pos`,
  `calibratedBayesianModel_unique_optimal_candidatePolicy`,
  and `calibratedContinuousBayesianModel_*` counterparts.

## Source correspondence & Formalization Notes (`arXiv:2603.08663v1`, `ifp_bayes.tex`)
* Prop 2.1 (Sec 2.3, L469–473); Prop 2.2 (Sec 2.4, L564–567); Thm 2.1(2) (Sec 2.4, L572–583).
* Eq. (5) (L437) clamps `max(g_c, u'(w))` by `u'(0)`, allowing `g_c > u'(0)` at `c = 0` when
  `u'(0) < ∞`; overtaking uses `UnclampedEulerCondition` (implied by `EulerCondition` when
  `u'(0) = ∞`).
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2603_08663

namespace SavingsModel

section Helpers

private lemma ereal_coe_finset_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    ((∑ t ∈ s, f t : ℝ) : EReal) = ∑ t ∈ s, (f t : EReal) := by
  induction s using Finset.cons_induction <;> simp [*, EReal.coe_add]

private lemma utility_atZero_le_linear_at_one (u : UtilityFn) :
    u.atZero ≤ ((u 1 - deriv u 1 : ℝ) : EReal) := by
  have hrhs : Tendsto (fun x : ℝ ↦ ((u 1 + deriv u 1 * (x - 1) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((u 1 - deriv u 1 : ℝ) : EReal)) := by
    rw [show u 1 - deriv u 1 = u 1 + deriv u 1 * (0 - 1) by ring]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp <| tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds))
  refine le_of_tendsto_of_tendsto u.continuousWithinAt_zero hrhs ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with _ hx
  exact EReal.coe_le_coe_iff.mpr (u.le_linear_at_one_of_pos hx.1)

private lemma utility_eval_ne_top (u : UtilityFn) {y : ℝ} (hy : 0 ≤ y) : u.eval y ≠ ⊤ := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [u.eval_zero]; exact ((utility_atZero_le_linear_at_one u).trans_lt (EReal.coe_lt_top _)).ne
  · rw [u.eval_of_pos hy_pos]; exact EReal.coe_ne_top _

private lemma utility_abs_eval_toReal_le (u : UtilityFn) {x : ℝ} (hx : 0 ≤ x)
    (hx_pos : u.marginalAtZero = ⊤ → 0 < x) :
    |(u.eval x).toReal| ≤ |u 1| + deriv u 1 * x + (u.marginal x).toReal := by
  have hdp := u.deriv_pos zero_lt_one
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · have hfin : u.marginalAtZero < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ (lt_irrefl 0) (hx_pos h)
    have hbot := u.atZero_ne_bot_of_marginalAtZero_lt_top hfin
    have htop := u.eval_zero ▸ utility_eval_ne_top u le_rfl
    have hup := EReal.coe_le_coe_iff.mp <| (EReal.coe_toReal htop hbot).symm ▸
      utility_atZero_le_linear_at_one u
    have hlo := u.eval_le_eval_add_marginal_mul le_rfl zero_le_one hx_pos
    rw [u.eval_of_pos zero_lt_one, u.eval_zero, u.marginal_zero, ← EReal.coe_toReal htop hbot,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hlo
    rw [u.eval_zero, u.marginal_zero, abs_le]
    exact ⟨by linarith [neg_le_abs (u 1)], by linarith [le_abs_self (u 1)]⟩
  · rw [u.eval_of_pos hx_gt, EReal.toReal_coe, u.marginal_of_pos hx_gt,
      ENNReal.toReal_ofReal (u.deriv_pos hx_gt).le, abs_le]
    have hup := u.le_linear_at_one_of_pos hx_gt; have hlo := u.eval_ge_eval_one_sub_deriv hx_gt
    have hdx := (u.deriv_pos hx_gt).le
    exact ⟨by linarith [neg_le_abs (u 1), mul_nonneg hdp.le hx], by linarith [le_abs_self (u 1)]⟩

private lemma utility_sub_lt_deriv_mul_sub_of_pos_of_ne (u : UtilityFn) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hne : y ≠ x) : u y < u x + deriv u x * (y - x) := by
  have hstep : ∀ {a b : ℝ}, 0 < a → a < b → ContinuousOn u (Set.Icc a b) ∧
      DifferentiableOn ℝ u (Set.Ioo a b) := fun {a b} ha _ ↦
    let hs : Set.Icc a b ⊆ Set.Ioi 0 := fun _ ht ↦ ha.trans_le ht.1
    ⟨u.differentiableOn_pos.continuousOn.mono hs,
      u.differentiableOn_pos.mono (Set.Ioo_subset_Icc_self.trans hs)⟩
  rcases lt_or_gt_of_ne hne with h | h <;>
    obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope u h
      (hstep (by positivity) h).1 (hstep (by positivity) h).2
  · have hm := mul_lt_mul_of_pos_right
      (u.deriv_strictAntiOn (hy.trans hξ.1) hx hξ.2) (sub_pos.mpr h)
    rw [hs, div_mul_cancel₀ _ (sub_pos.mpr h).ne'] at hm; linarith
  · have hm := mul_lt_mul_of_pos_right
      (u.deriv_strictAntiOn hx (hx.trans hξ.1) hξ.1) (sub_pos.mpr h)
    rw [hs, div_mul_cancel₀ _ (sub_pos.mpr h).ne'] at hm; linarith

private lemma utility_eval_lt_eval_add_marginal_mul_of_ne (u : UtilityFn) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx_pos : u.marginalAtZero = ⊤ → 0 < x) (hne : y ≠ x) :
    u.eval y < u.eval x + (((u.marginal x).toReal * (y - x) : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · have hy_pos : 0 < y := lt_of_le_of_ne hy hne.symm
    have hfin : u.marginalAtZero < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ (lt_irrefl 0) (hx_pos h)
    have hbot := u.atZero_ne_bot_of_marginalAtZero_lt_top hfin
    have htop := u.eval_zero ▸ utility_eval_ne_top u le_rfl; have hz : 0 < y / 2 := half_pos hy_pos
    have h1 := u.eval_le_eval_add_marginal_mul le_rfl hz.le hx_pos
    rw [u.eval_of_pos hz, u.eval_zero, u.marginal_zero, ← EReal.coe_toReal htop hbot,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have h2 := utility_sub_lt_deriv_mul_sub_of_pos_of_ne u hz hy_pos (half_lt_self hy_pos).ne'
    have hm := mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono hfin.ne (le_iSup (fun w :
      Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (deriv u w.1)) ⟨y / 2, hz⟩)).trans_eq' (ENNReal.toReal_ofReal
        (u.deriv_pos hz).le)) (sub_pos.mpr (half_lt_self hy_pos)).le
    rw [u.eval_of_pos hy_pos, u.eval_zero, u.marginal_zero, ← EReal.coe_toReal htop hbot,
      ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  · rcases eq_or_lt_of_le hy with rfl | hy_gt
    · rcases eq_or_ne u.atZero ⊥ with hbot | hbot
      · rw [u.eval_zero, hbot, u.eval_of_pos hx_gt, ← EReal.coe_add]; exact EReal.bot_lt_coe _
      · have hh : 0 < x / 2 := half_pos hx_gt
        have h1 := u.eval_le_eval_add_marginal_mul hh.le le_rfl (fun _ ↦ hh)
        have htop0 := u.eval_zero ▸ utility_eval_ne_top u le_rfl
        rw [u.eval_zero, ← EReal.coe_toReal htop0 hbot, u.eval_of_pos hh, u.marginal_of_pos hh,
          ENNReal.toReal_ofReal (u.deriv_pos hh).le, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        have h2 := u.sub_le_deriv_mul_sub_of_pos hx_gt hh
        have h3 := u.deriv_strictAntiOn hh hx_gt (half_lt_self hx_gt)
        rw [u.eval_zero, ← EReal.coe_toReal htop0 hbot, u.eval_of_pos hx_gt, u.marginal_of_pos
          hx_gt, ENNReal.toReal_ofReal (u.deriv_pos hx_gt).le, ← EReal.coe_add,
          EReal.coe_lt_coe_iff]; nlinarith
    · rw [u.eval_of_pos hy_gt, u.eval_of_pos hx_gt, u.marginal_of_pos hx_gt,
        ENNReal.toReal_ofReal (u.deriv_pos hx_gt).le, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact utility_sub_lt_deriv_mul_sub_of_pos_of_ne u hx_gt hy_gt hne

private lemma erealPosPart_mono : Monotone erealPosPart := fun x y hxy ↦ by
  cases x using EReal.rec <;> cases y using EReal.rec <;>
    simp only [erealPosPart_bot, erealPosPart_top, erealPosPart_coe] at hxy ⊢
  all_goals first | exact bot_le | exact le_top |
    exact ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp hxy) | exact absurd hxy (by simp)

private lemma ereal_coe_mul_add_coe {a : ℝ} (ha : 0 ≤ a) {x : EReal} (hx : x ≠ ⊤) (r : ℝ) :
    ((a : ℝ) : EReal) * (x + (r : EReal)) = ((a : ℝ) : EReal) * x + ((a * r : ℝ) : EReal) := by
  cases x using EReal.rec
  · rcases ha.eq_or_lt with rfl | hp <;>
      [simp; rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hp, EReal.bot_add]]
  · simp [← EReal.coe_mul, ← EReal.coe_add, mul_add]
  · exact absurd rfl hx

private lemma ereal_coe_mul_ne_top {a : ℝ} (ha : 0 ≤ a) {x : EReal} (hx : x ≠ ⊤) :
    ((a : ℝ) : EReal) * x ≠ ⊤ := by
  cases x using EReal.rec
  · rcases ha.eq_or_lt with rfl | hp <;>
      [simp; (rw [EReal.coe_mul_bot_of_pos hp]; exact (bot_lt_top : (⊥ : EReal) < ⊤).ne)]
  · rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  · exact absurd rfl hx

private def extendPrefix {Z : Type*} {N : ℕ} {E : Type*} (t : ℕ)
    (p : Fin (t + 1) → ExogStep Z N E) : TrajectorySpace Z N E :=
  fun k ↦ if h : k < t + 1 then p ⟨k, h⟩ else p ⟨0, Nat.succ_pos t⟩
private lemma measurable_extendPrefix {Z : Type*} {N : ℕ} {E : Type*} [MeasurableSpace Z]
    [MeasurableSpace E] (t : ℕ) : Measurable (extendPrefix (Z := Z) (N := N) (E := E) t) :=
  measurable_pi_iff.mpr fun _ ↦ by dsimp [extendPrefix]; split_ifs <;> exact measurable_pi_apply _
private lemma extendPrefix_apply_le {Z : Type*} {N : ℕ} {E : Type*} {t k : ℕ} (hk : k ≤ t)
    (ω : TrajectorySpace Z N E) : extendPrefix t (fun i ↦ ω i.1) k = ω k := by
  simp only [extendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
private lemma measurable_on_step_exog {Z : Type*} {N : ℕ} {E α : Type*} [Finite Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace E] [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] {f : Z → E → α} (hf : ∀ z, Measurable (f z)) :
    Measurable (fun x : ExogStep Z N E ↦ f x.1 x.2.2) := by
  have := Fintype.ofFinite Z
  have hfun : (fun p : Z × E ↦ f p.1 p.2) = fun p ↦
      ∑ z₀ : Z, (Prod.fst ⁻¹' ({z₀} : Set Z)).indicator (fun q : Z × E ↦ f z₀ q.2) p := by
    ext p; rw [Finset.sum_eq_single p.1 (fun z₀ _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem rfl]
  exact (hfun ▸ Finset.measurable_sum _ fun z₀ _ ↦ ((hf z₀).comp measurable_snd).indicator
    ((measurableSet_singleton z₀).preimage measurable_fst)).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
end Helpers

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-! ## 1. Unclamped First-Order Condition -/

/-- Unclamped first-order optimality condition: `g_c(c(s), s) ≤ u'_+(c(s))` everywhere on `S`,
and `u'_+(c(s)) = g_c(c(s), s)` whenever `c(s) < w`. -/
def UnclampedEulerCondition (c : M.StateSpace → ℝ) : Prop :=
  ∀ s : M.StateSpace,
    M.expectedNextMarginal c (c s) s.1 s.2.1 s.2.2 ≤ M.u.marginal (c s) ∧
      (c s < s.1.1 → M.u.marginal (c s) = M.expectedNextMarginal c (c s) s.1 s.2.1 s.2.2)

lemma unclampedEulerCondition_def (c : M.StateSpace → ℝ) : M.UnclampedEulerCondition c ↔
    ∀ s : M.StateSpace, M.expectedNextMarginal c (c s) s.1 s.2.1 s.2.2 ≤ M.u.marginal (c s) ∧
      (c s < s.1.1 → M.u.marginal (c s) = M.expectedNextMarginal c (c s) s.1 s.2.1 s.2.2) :=
  Iff.rfl

lemma UnclampedEulerCondition.expectedNextMarginal_le {M : SavingsModel Z N E}
    {c : M.StateSpace → ℝ} (heul : M.UnclampedEulerCondition c) (s : M.StateSpace) :
    M.expectedNextMarginal c (c s) s.1 s.2.1 s.2.2 ≤ M.u.marginal (c s) := (heul s).1

lemma UnclampedEulerCondition.marginal_eq_of_lt {M : SavingsModel Z N E}
    {c : M.StateSpace → ℝ} (heul : M.UnclampedEulerCondition c) {s : M.StateSpace}
    (hlt : c s < s.1.1) :
    M.u.marginal (c s) = M.expectedNextMarginal c (c s) s.1 s.2.1 s.2.2 := (heul s).2 hlt

/-- When `u'_+(0) = ∞`, `M.EulerCondition c` automatically implies `M.UnclampedEulerCondition c`. -/
theorem EulerCondition.toUnclampedEulerCondition_of_marginalAtZero_eq_top
    {M : SavingsModel Z N E} {c : M.StateSpace → ℝ} (heul : M.EulerCondition c)
    (htop : M.u.marginalAtZero = ⊤) : M.UnclampedEulerCondition c := fun s ↦ by
  have hspec := heul s; rw [eulerRHS_def, htop, min_top_right] at hspec
  refine ⟨hspec ▸ le_max_left _ _, fun hlt ↦ ?_⟩
  have hw := M.pos_of_mem_wealthDomain_of_eq_top s.1.2 htop
  have hm : M.u.marginal s.1.1 < M.u.marginal (c s) := by
    rcases le_or_gt (c s) 0 with hc | hc
    · rw [M.u.marginal_of_nonpos hc, htop]; exact M.u.marginal_lt_top_of_pos hw
    · exact M.u.marginal_strictAntiOn hc hw hlt
  rcases le_total (M.expectedNextMarginal c (c s) s.1 s.2.1 s.2.2) (M.u.marginal s.1.1) with h | h
  · exfalso; rw [max_eq_right h] at hspec; exact hm.ne' hspec
  · rwa [max_eq_left h] at hspec

/-- Any policy satisfying `0 ≤ c s ≤ w` and `M.UnclampedEulerCondition c` satisfies
`M.EulerCondition c`. -/
theorem UnclampedEulerCondition.toEulerCondition {M : SavingsModel Z N E}
    {c : M.StateSpace → ℝ} (heul : M.UnclampedEulerCondition c)
    (hnonneg : ∀ s, 0 ≤ c s) (hle : ∀ s, c s ≤ s.1.1) : M.EulerCondition c := fun s ↦ by
  rw [eulerRHS_def]; have hle0 := (M.u.marginal_antitone (hnonneg s)).trans_eq M.u.marginal_zero
  rcases eq_or_lt_of_le (hle s) with heq | hlt
  · rw [max_eq_right (heq ▸ (heul s).1), min_eq_left (heq ▸ hle0), heq]
  · rw [← (heul s).2 hlt, max_eq_left (M.u.marginal_antitone (hle s)), min_eq_left hle0]

/-! ## 2. Utility Bounds, Trajectory Measurability, and Markov Conditioning -/

private noncomputable abbrev margC (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) : ℝ := (M.u.marginal (M.inducedConsumption c s₀ t ω)).toReal
private noncomputable abbrev discMargC (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) : ℝ := M.cumDiscount t ω * M.margC c s₀ t ω
private noncomputable abbrev savingProc (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) : ℝ := M.inducedWealth c s₀ t ω - M.inducedConsumption c s₀ t ω

private lemma ae_pos_imp_of_hpos (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ k, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ k ω) (t : ℕ) :
    ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2),
      M.u.marginalAtZero = ⊤ → 0 < M.inducedConsumption c s₀ t ω := by
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  exacts [(hpos htop t).mono fun ω hω _ ↦ hω, ae_of_all _ fun _ htop ↦ absurd htop hlt.ne]

private lemma ae_inducedWealth_mem_of_hpos (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ k, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ k ω) (t : ℕ) :
    ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), M.inducedWealth c s₀ t ω ∈ M.wealthDomain := by
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  exacts [(hpos htop t).mono fun ω hω ↦ M.mem_wealthDomain_of_pos
    (lt_of_lt_of_le hω (M.inducedConsumption_le_inducedWealth c s₀ t ω)), ae_of_all _ fun ω ↦
    M.mem_wealthDomain_of_nonneg_of_lt_top (M.inducedWealth_nonneg c s₀ t ω) hlt]

private lemma ae_marginal_lt_top_of_hpos (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ k, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ k ω) (t : ℕ) :
    ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), M.u.marginal (M.inducedConsumption c s₀ t ω) < ⊤ := by
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  exacts [(hpos htop t).mono fun ω hω ↦ M.u.marginal_lt_top_of_pos hω, ae_of_all _ fun ω ↦
    ((M.u.marginal_antitone (M.inducedConsumption_nonneg c s₀ t ω)).trans_eq
      M.u.marginal_zero).trans_lt hlt]

private lemma measurable_evalPolicyAt (c : M.FeasiblePolicy) :
    Measurable (fun p : ℝ × Z × StdSimplex ℝ (Fin N) ↦ M.evalPolicyAt c p.1 p.2.1 p.2.2) := by
  classical
  let toW : ℝ → M.wealthDomain := fun y ↦ ⟨if y ∈ M.wealthDomain then y else 1, by
    split_ifs with hy <;> [exact hy; exact M.mem_wealthDomain_of_pos zero_lt_one]⟩
  have htoW : Measurable toW :=
    (Measurable.ite M.measurableSet_wealthDomain measurable_id
      (measurable_const (a := (1 : ℝ)))).subtype_mk
  have heq : (fun p : ℝ × Z × StdSimplex ℝ (Fin N) ↦ M.evalPolicyAt c p.1 p.2.1 p.2.2) =
      fun p ↦ if p.1 ∈ M.wealthDomain then c (toW p.1, p.2.1, p.2.2) else 0 := by
    ext ⟨y, z, θ⟩; by_cases hy : y ∈ M.wealthDomain
    · simp only [M.evalPolicyAt_of_mem c hy, hy, ↓reduceIte, toW]
    · simp [hy]
  exact heq ▸ Measurable.ite (M.measurableSet_wealthDomain.preimage measurable_fst)
    (c.measurable_toFun.comp ((htoW.comp measurable_fst).prodMk measurable_snd)) measurable_const

private lemma cumDiscount_extendPrefix (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.cumDiscount t (extendPrefix t fun i ↦ ω i.1) = M.cumDiscount t ω :=
  Finset.prod_congr rfl fun _ hi ↦ by
    simp [discountProc_apply, stateProc_apply, innovProc_apply,
      extendPrefix_apply_le (Finset.mem_Icc.mp hi).2 ω]

private lemma maxWealthPath_extendPrefix (w₀ : ℝ) (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.maxWealthPath w₀ t (extendPrefix t fun i ↦ ω i.1) = M.maxWealthPath w₀ t ω := by
  suffices ∀ k ≤ t, M.maxWealthPath w₀ k (extendPrefix t fun i ↦ ω i.1) =
      M.maxWealthPath w₀ k ω from this t le_rfl
  intro k hk; induction k with | zero => rfl | succ k ih =>
    simp [maxWealthPath_succ, returnProc_apply, incomeProc_apply, stateProc_apply,
      innovProc_apply, ih (Nat.le_of_succ_le hk), extendPrefix_apply_le hk ω]

private lemma measurable_inducedWealth_and_consumption (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (t : ℕ) :
    Measurable (M.inducedWealth c s₀ t) ∧ Measurable (M.inducedConsumption c s₀ t) := by
  have hmc : ∀ {w : TrajectorySpace Z N E → ℝ}, Measurable w → ∀ k, Measurable fun ω ↦
      M.evalPolicyAt c (w ω) (stateProc k ω) (beliefProc k ω) := fun hw k ↦
    (M.measurable_evalPolicyAt c).comp (hw.prodMk ((measurable_fst.comp (measurable_pi_apply
      k)).prodMk ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply k))))
  induction t with
  | zero =>
    have hw : Measurable (M.inducedWealth c s₀ 0) := (funext (M.inducedWealth_zero c s₀) :
      M.inducedWealth c s₀ 0 = fun _ ↦ s₀.1.1) ▸ measurable_const
    exact ⟨hw, (funext (M.inducedConsumption_def c s₀ 0)).symm ▸ hmc hw 0⟩
  | succ t ih =>
    have hw : Measurable (M.inducedWealth c s₀ (t + 1)) := (funext (M.inducedWealth_succ c
      s₀ t)).symm ▸ ((M.measurable_returnProc (t + 1)).mul (ih.1.sub ih.2)).add
      (M.measurable_incomeProc (t + 1))
    exact ⟨hw, (funext (M.inducedConsumption_def c s₀ (t + 1))).symm ▸ hmc hw (t + 1)⟩

/-- Measurability of `M.inducedWealth c s₀ t` on `TrajectorySpace Z N E`. -/
theorem measurable_inducedWealth (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    Measurable (M.inducedWealth c s₀ t) := (M.measurable_inducedWealth_and_consumption c s₀ t).1
/-- Measurability of `M.inducedConsumption c s₀ t` on `TrajectorySpace Z N E`. -/
theorem measurable_inducedConsumption (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    Measurable (M.inducedConsumption c s₀ t) :=
  (M.measurable_inducedWealth_and_consumption c s₀ t).2
private lemma measurable_margC (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    Measurable (M.margC c s₀ t) := ENNReal.measurable_toReal.comp
  (M.u.marginal_antitone.measurable.comp (M.measurable_inducedConsumption c s₀ t))
private lemma measurable_discMargC (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    Measurable (M.discMargC c s₀ t) := (M.measurable_cumDiscount t).mul (M.measurable_margC c s₀ t)
private lemma measurable_savingProc (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    Measurable (M.savingProc c s₀ t) :=
  (M.measurable_inducedWealth c s₀ t).sub (M.measurable_inducedConsumption c s₀ t)

private lemma inducedWealth_and_consumption_extendPrefix (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.inducedWealth c s₀ t (extendPrefix t fun i ↦ ω i.1) = M.inducedWealth c s₀ t ω ∧
      M.inducedConsumption c s₀ t (extendPrefix t fun i ↦ ω i.1) =
        M.inducedConsumption c s₀ t ω := by
  suffices ∀ k ≤ t, M.inducedWealth c s₀ k (extendPrefix t fun i ↦ ω i.1) =
      M.inducedWealth c s₀ k ω ∧ M.inducedConsumption c s₀ k (extendPrefix t fun i ↦ ω i.1) =
      M.inducedConsumption c s₀ k ω from this t le_rfl
  intro k hk; induction k with
  | zero => simp [inducedWealth_zero, inducedConsumption_def, extendPrefix_apply_le hk ω]
  | succ k ih =>
    obtain ⟨ihw, ihc⟩ := ih (Nat.le_of_succ_le hk)
    have hw : M.inducedWealth c s₀ (k + 1) (extendPrefix t fun i ↦ ω i.1) =
        M.inducedWealth c s₀ (k + 1) ω := by simp only [inducedWealth_succ, returnProc_apply,
      incomeProc_apply, stateProc_apply, innovProc_apply, ihw, ihc, extendPrefix_apply_le hk ω]
    exact ⟨hw, by simp only [inducedConsumption_def, hw, stateProc_apply, beliefProc_apply,
      extendPrefix_apply_le hk ω]⟩

private lemma measurable_eval_utility : Measurable M.u.eval :=
  (by ext x; simp [UtilityFn.eval_def, Set.piecewise] :
      M.u.eval = (Set.Ioi (0 : ℝ)).piecewise (fun x : ℝ ↦ (M.u x : EReal)) (fun _ ↦ M.u.atZero)) ▸
    ContinuousOn.measurable_piecewise (continuous_coe_real_ereal.continuousOn.comp
      M.u.differentiableOn_pos.continuousOn (Set.mapsTo_univ _ _)) continuousOn_const
      measurableSet_Ioi

private lemma marginal_evalPolicyAt_eq_evalMarginalPolicy (c : M.StateSpace → ℝ)
    (y : ℝ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.u.marginal (M.evalPolicyAt c y z θ) = M.evalMarginalPolicy c y z θ := by
  by_cases hy : y ∈ M.wealthDomain
  · rw [M.evalPolicyAt_of_mem c hy, M.evalMarginalPolicy_of_mem c hy]
  · rw [M.evalPolicyAt_of_notMem c hy, M.evalMarginalPolicy_of_notMem c hy, M.u.marginal_zero]

private lemma measurable_evalMarginalPolicy (c : M.FeasiblePolicy) :
    Measurable (fun p : ℝ × Z × StdSimplex ℝ (Fin N) ↦ M.evalMarginalPolicy c p.1 p.2.1 p.2.2) :=
  (show (fun p : ℝ × Z × StdSimplex ℝ (Fin N) ↦ M.evalMarginalPolicy c p.1 p.2.1 p.2.2) =
      fun p ↦ M.u.marginal (M.evalPolicyAt c p.1 p.2.1 p.2.2) from
    funext fun p ↦ (M.marginal_evalPolicyAt_eq_evalMarginalPolicy c p.1 p.2.1 p.2.2).symm) ▸
    M.u.marginal_antitone.measurable.comp (M.measurable_evalPolicyAt c)

private lemma lintegral_pathLaw_prefix_step_succ (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ)
    {H : (Fin (t + 1) → ExogStep Z N E) → ExogStep Z N E → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ ω, H (fun i ↦ ω i.1) (ω (t + 1)) ∂(M.pathLaw z θ) =
      ∫⁻ ω, ∑ z' : Z,
        ENNReal.ofReal (subjectiveTransition M.P (beliefProc t ω) (stateProc t ω) z') *
          ∫⁻ ε', H (fun i ↦ ω i.1) (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
            (beliefProc t ω) (stateProc t ω) z', ε') ∂M.π ∂(M.pathLaw z θ) := by
  let _ := M.prob_π; let _ := M.instIsMarkovKernelStepKernel
  have hjoint := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
    ((Measure.dirac z).prod ((Measure.dirac θ).prod M.π)) M.stepKernel t
  have hproj : Measurable (fun ω : TrajectorySpace Z N E ↦ (fun i : Fin (t + 1) ↦ ω i.1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let F : ((Fin (t + 1) → ExogStep Z N E) × TrajectorySpace Z N E) → ℝ≥0∞ :=
    fun p ↦ H p.1 ((shift (ExogStep Z N E) p.2) 0)
  have hF : Measurable F := hH.comp
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp (measurable_shift.comp measurable_snd)))
  have hlhs : ∫⁻ ω, H (fun i ↦ ω i.1) (ω (t + 1)) ∂(M.pathLaw z θ) = ∫⁻ p, F p ∂((M.pathLaw
      z θ).map fun ω ↦ ((fun i : Fin (t + 1) ↦ ω i.1), (shift (ExogStep Z N E))^[t] ω)) := by
    rw [lintegral_map hF (hproj.prodMk (measurable_shift_iterate t))]
    exact lintegral_congr fun ω ↦ by simp [F, shift_apply, shift_iterate_apply, Nat.add_comm]
  rw [hlhs, pathLaw_def, hjoint, Measure.lintegral_compProd hF,
    lintegral_map hF.lintegral_kernel_prod_right' hproj, ← pathLaw_def]
  refine lintegral_congr fun ω ↦ ?_
  simp only [Kernel.comap_apply, Fin.val_last, Kernel.markovChainKernel_apply]
  have hHp : Measurable (H fun i ↦ ω i.1) := hH.comp (measurable_const.prodMk measurable_id)
  have hmap : ∫⁻ b, H (fun i ↦ ω i.1) ((shift (ExogStep Z N E) b) 0) ∂(markovChainLaw
        (Measure.dirac (ω t)) M.stepKernel) = ∫⁻ b, H (fun i ↦ ω i.1) (b 0)
        ∂((markovChainLaw (Measure.dirac (ω t)) M.stepKernel).map (shift (ExogStep Z N E))) :=
    (lintegral_map (hHp.comp (measurable_pi_apply 0)) measurable_shift).symm
  rw [hmap, show ω t = (stateProc t ω, beliefProc t ω, innovProc t ω) from rfl,
    M.markovChainLaw_dirac_stepKernel_eq_pathLaw (stateProc t ω) (beliefProc t ω) (innovProc t ω),
    lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun z' _ ↦ by
    rw [lintegral_smul_measure, smul_eq_mul, M.lintegral_pathLaw_eval_zero z' _ hHp]

private lemma lintegral_cumDiscount_return_marginal_succ (c : M.FeasiblePolicy)
    (s₀ : M.StateSpace) (t : ℕ) {a : TrajectorySpace Z N E → ℝ} (ha : Measurable a)
    (ha_ext : ∀ ω, a (extendPrefix t fun i ↦ ω i.1) = a ω) (ha_nn : ∀ ω, 0 ≤ a ω)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ k, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ k ω) :
    ∫⁻ ω, ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.returnProc (t + 1) ω *
        M.margC c s₀ (t + 1) ω * a ω) ∂(M.pathLaw s₀.2.1 s₀.2.2) =
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * a ω) *
        (@dite ℝ≥0∞ (M.inducedWealth c s₀ t ω ∈ M.wealthDomain) (Classical.propDecidable _)
          (fun hw ↦ M.expectedNextMarginal c (M.inducedConsumption c s₀ t ω)
            ⟨M.inducedWealth c s₀ t ω, hw⟩ (stateProc t ω) (beliefProc t ω))
          (fun _ ↦ 0)) ∂(M.pathLaw s₀.2.1 s₀.2.2) := by
  classical
  let μ := M.pathLaw s₀.2.1 s₀.2.2
  have hlhs_ae : ∫⁻ ω, ENNReal.ofReal (M.cumDiscount (t + 1) ω * M.returnProc (t + 1) ω *
        M.margC c s₀ (t + 1) ω * a ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * a ω) *
        (ENNReal.ofReal (M.discountProc (t + 1) ω * M.returnProc (t + 1) ω) *
          M.u.marginal (M.inducedConsumption c s₀ (t + 1) ω)) ∂μ :=
    lintegral_congr_ae ((M.ae_marginal_lt_top_of_hpos c s₀ hpos (t + 1)).mono fun ω hω_lt ↦ by
      have hbr : 0 ≤ M.discountProc (t + 1) ω * M.returnProc (t + 1) ω :=
        mul_nonneg (M.nonneg_β _ _) (M.nonneg_R _ _)
      dsimp only [margC]; conv_rhs =>
        rw [← ENNReal.ofReal_toReal hω_lt.ne, ← ENNReal.ofReal_mul hbr,
          ← ENNReal.ofReal_mul (mul_nonneg (M.cumDiscount_nonneg t ω) (ha_nn ω))]
      congr 1; rw [M.cumDiscount_succ t ω]; ring)
  let H : (Fin (t + 1) → ExogStep Z N E) → ExogStep Z N E → ℝ≥0∞ := fun p y ↦
    ENNReal.ofReal (M.cumDiscount t (extendPrefix t p) * a (extendPrefix t p)) *
      (ENNReal.ofReal (M.β y.1 y.2.2 * M.R y.1 y.2.2) * M.evalMarginalPolicy c (M.R y.1 y.2.2 *
        M.savingProc c s₀ t (extendPrefix t p) + M.Y y.1 y.2.2) y.1 y.2.1)
  have hH_meas : Measurable (Function.uncurry H) :=
    (ENNReal.continuous_ofReal.measurable.comp (((M.measurable_cumDiscount t).mul ha).comp
      ((measurable_extendPrefix t).comp measurable_fst))).mul
      ((ENNReal.continuous_ofReal.measurable.comp (((measurable_on_step_exog M.measurable_β).mul
        (measurable_on_step_exog M.measurable_R)).comp measurable_snd)).mul
        ((M.measurable_evalMarginalPolicy c).comp (((((measurable_on_step_exog M.measurable_R).comp
          measurable_snd).mul ((M.measurable_savingProc c s₀ t).comp
          ((measurable_extendPrefix t).comp measurable_fst))).add ((measurable_on_step_exog
            M.measurable_Y).comp measurable_snd)).prodMk ((measurable_fst.comp
              measurable_snd).prodMk ((measurable_fst.comp measurable_snd).comp measurable_snd)))))
  have hH_eval : (fun ω ↦ ENNReal.ofReal (M.cumDiscount t ω * a ω) * (ENNReal.ofReal
      (M.discountProc (t + 1) ω * M.returnProc (t + 1) ω) * M.u.marginal
        (M.inducedConsumption c s₀ (t + 1) ω))) = fun ω ↦ H (fun i ↦ ω i.1) (ω (t + 1)) :=
    funext fun ω ↦ by
      have hev := M.inducedWealth_and_consumption_extendPrefix c s₀ t ω
      dsimp only [H, savingProc]; rw [M.cumDiscount_extendPrefix t ω, ha_ext ω, hev.1, hev.2]
      simp only [discountProc_apply, returnProc_apply, stateProc_apply, beliefProc_apply,
        innovProc_apply, inducedConsumption_def, M.marginal_evalPolicyAt_eq_evalMarginalPolicy,
        inducedWealth_succ, incomeProc_apply]
  rw [hlhs_ae, hH_eval, M.lintegral_pathLaw_prefix_step_succ s₀.2.1 s₀.2.2 t hH_meas]
  refine lintegral_congr_ae ((M.ae_inducedWealth_mem_of_hpos c s₀ hpos t).mono fun ω hw ↦ ?_)
  dsimp only; rw [dite_eq_left hw]
  have hev := M.inducedWealth_and_consumption_extendPrefix c s₀ t ω
  have hinner : ∀ z' : Z, (∫⁻ ε', H (fun i ↦ ω i.1) (z', bayesUpdate M.P (fun i a b ↦
      (M.stochastic_P i).1 a b) (beliefProc t ω) (stateProc t ω) z', ε') ∂M.π) =
      ENNReal.ofReal (M.cumDiscount t ω * a ω) * ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
        M.evalMarginalPolicy c (M.R z' ε' * M.savingProc c s₀ t ω + M.Y z' ε') z' (bayesUpdate
          M.P (fun i a b ↦ (M.stochastic_P i).1 a b) (beliefProc t ω) (stateProc t ω) z') ∂M.π :=
    fun z' ↦ by
      let bu := bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
        (beliefProc t ω) (stateProc t ω) z'
      have hm_ε : Measurable (fun ε' ↦ ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.evalMarginalPolicy c (M.R z' ε' * M.savingProc c s₀ t ω + M.Y z' ε') z' bu) :=
        (ENNReal.continuous_ofReal.measurable.comp ((M.measurable_β z').mul
          (M.measurable_R z'))).mul ((M.measurable_evalMarginalPolicy c).comp
            ((((M.measurable_R z').mul_const (M.savingProc c s₀ t ω)).add
              (M.measurable_Y z')).prodMk (measurable_const (a := (z', bu)))))
      dsimp only [H, savingProc]
      rw [M.cumDiscount_extendPrefix t ω, ha_ext ω, hev.1, hev.2, lintegral_const_mul _ hm_ε]
  simp_rw [hinner, expectedNextMarginal_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z' _ ↦ by ring

/-! ## 3. Proposition 2.1: Sufficiency of Euler and Transversality -/

private lemma integrable_inducedWealth_of_maxWealthPath {c c' : M.FeasiblePolicy}
    {s₀ : M.StateSpace} (hint_max : ∀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.marginal (M.inducedConsumption c s₀ t ω)).toReal * M.maxWealthPath s₀.1.1 t ω)
      (M.pathLaw s₀.2.1 s₀.2.2)) (t : ℕ) :
    Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.marginal (M.inducedConsumption c s₀ t ω)).toReal * M.inducedWealth c' s₀ t ω)
      (M.pathLaw s₀.2.1 s₀.2.2) :=
  (hint_max t).mono' ((M.measurable_discMargC c s₀ t).mul
    (M.measurable_inducedWealth c' s₀ t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    have h : 0 ≤ M.discMargC c s₀ t ω := mul_nonneg (M.cumDiscount_nonneg t ω) ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg h (M.inducedWealth_nonneg c' s₀ t ω))]
    exact mul_le_mul_of_nonneg_left (M.inducedWealth_le_maxWealthPath c' s₀ t ω) h)

private lemma integrable_saving_terms {c c' : M.FeasiblePolicy} {s₀ : M.StateSpace}
    (hint : ∀ k, Integrable (fun ω ↦ M.cumDiscount k ω *
      (M.u.marginal (M.inducedConsumption c s₀ k ω)).toReal * M.inducedWealth c' s₀ k ω)
      (M.pathLaw s₀.2.1 s₀.2.2)) (k : ℕ) :
    Integrable (fun ω ↦ M.discMargC c s₀ k ω * M.savingProc c' s₀ k ω)
      (M.pathLaw s₀.2.1 s₀.2.2) ∧
    Integrable (fun ω ↦ M.cumDiscount (k + 1) ω * M.returnProc (k + 1) ω *
      M.margC c s₀ (k + 1) ω * M.savingProc c' s₀ k ω) (M.pathLaw s₀.2.1 s₀.2.2) := by
  have hs : ∀ j ω, 0 ≤ M.savingProc c' s₀ j ω :=
    fun j ω ↦ sub_nonneg.mpr (M.inducedConsumption_le_inducedWealth _ _ _ _)
  refine ⟨(hint k).mono' ((M.measurable_discMargC c s₀ k).mul
      (M.measurable_savingProc c' s₀ k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_),
    (hint (k + 1)).mono' ((((M.measurable_cumDiscount (k + 1)).mul (M.measurable_returnProc
      (k + 1))).mul (M.measurable_margC c s₀ (k + 1))).mul
      (M.measurable_savingProc c' s₀ k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩
  · have h : 0 ≤ M.discMargC c s₀ k ω := mul_nonneg (M.cumDiscount_nonneg k ω) ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg h (hs k ω))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (M.inducedConsumption_nonneg c' s₀ k ω)) h
  · have hnn : 0 ≤ M.discMargC c s₀ (k + 1) ω :=
      mul_nonneg (M.cumDiscount_nonneg (k + 1) ω) ENNReal.toReal_nonneg
    have hmul : M.cumDiscount (k + 1) ω * M.returnProc (k + 1) ω * M.margC c s₀ (k + 1) ω *
        M.savingProc c' s₀ k ω = M.discMargC c s₀ (k + 1) ω *
        (M.returnProc (k + 1) ω * M.savingProc c' s₀ k ω) := by ring
    have hp : 0 ≤ M.discMargC c s₀ (k + 1) ω * (M.returnProc (k + 1) ω * M.savingProc c' s₀ k ω) :=
      mul_nonneg hnn (mul_nonneg (M.nonneg_R _ _) (hs k ω))
    rw [hmul, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left
      (by rw [M.inducedWealth_succ]; exact le_add_of_nonneg_right (M.nonneg_Y _ _)) hnn

private lemma path_telescoping_identity (c cBar : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (L : ℕ) (ω : TrajectorySpace Z N E) :
    ∑ t ∈ Finset.range (L + 1), M.discMargC c s₀ t ω *
        (M.inducedConsumption cBar s₀ t ω - M.inducedConsumption c s₀ t ω) =
      (∑ t ∈ Finset.range L, M.cumDiscount t ω * (M.discountProc (t + 1) ω *
        M.returnProc (t + 1) ω * M.margC c s₀ (t + 1) ω - M.margC c s₀ t ω) *
        (M.savingProc cBar s₀ t ω - M.savingProc c s₀ t ω)) -
        M.discMargC c s₀ L ω * (M.savingProc cBar s₀ L ω - M.savingProc c s₀ L ω) := by
  let F : ℕ → ℝ := fun t ↦ if t = 0 then 0 else
    M.discMargC c s₀ t ω * (M.inducedWealth cBar s₀ t ω - M.inducedWealth c s₀ t ω)
  have hterm : ∀ t : ℕ, M.discMargC c s₀ t ω * (M.inducedConsumption cBar s₀ t ω -
      M.inducedConsumption c s₀ t ω) = F t - M.discMargC c s₀ t ω *
      (M.savingProc cBar s₀ t ω - M.savingProc c s₀ t ω) := by
    rintro (_ | t) <;> dsimp only [F, discMargC, savingProc, margC]
    · rw [ite_eq_left rfl, M.inducedWealth_zero, M.inducedWealth_zero]; ring
    · rw [ite_eq_right (Nat.succ_ne_zero t)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' F, show F 0 = 0 from rfl, add_zero, Finset.sum_range_succ _ L,
    sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  refine congrArg (· - _) (Finset.sum_congr rfl fun t _ ↦ ?_)
  dsimp only [F, discMargC, savingProc, margC]
  rw [ite_eq_right (Nat.succ_ne_zero t), M.cumDiscount_succ t ω,
    M.inducedWealth_succ cBar, M.inducedWealth_succ c]; ring

private lemma integral_euler_step_nonpos {c cBar : M.FeasiblePolicy} {s₀ : M.StateSpace}
    (heul : M.UnclampedEulerCondition c)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ k, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ k ω)
    (hint_w : ∀ k, Integrable (fun ω ↦ M.cumDiscount k ω *
      (M.u.marginal (M.inducedConsumption c s₀ k ω)).toReal * M.inducedWealth c s₀ k ω)
      (M.pathLaw s₀.2.1 s₀.2.2))
    (hint_wBar : ∀ k, Integrable (fun ω ↦ M.cumDiscount k ω *
      (M.u.marginal (M.inducedConsumption c s₀ k ω)).toReal * M.inducedWealth cBar s₀ k ω)
      (M.pathLaw s₀.2.1 s₀.2.2)) (t : ℕ) :
    ∫ ω, M.cumDiscount t ω * (M.discountProc (t + 1) ω * M.returnProc (t + 1) ω *
      M.margC c s₀ (t + 1) ω - M.margC c s₀ t ω) *
      (M.savingProc cBar s₀ t ω - M.savingProc c s₀ t ω) ∂(M.pathLaw s₀.2.1 s₀.2.2) ≤ 0 := by
  classical
  let μ := M.pathLaw s₀.2.1 s₀.2.2
  let F (c' : M.FeasiblePolicy) ω := M.cumDiscount (t + 1) ω * M.returnProc (t + 1) ω *
    M.margC c s₀ (t + 1) ω * M.savingProc c' s₀ t ω
  let G (c' : M.FeasiblePolicy) ω := M.discMargC c s₀ t ω * M.savingProc c' s₀ t ω
  obtain ⟨hGc, hFc⟩ := M.integrable_saving_terms hint_w t
  obtain ⟨hGcBar, hFcBar⟩ := M.integrable_saving_terms hint_wBar t
  have ha_nn : ∀ c' ω, 0 ≤ M.savingProc c' s₀ t ω :=
    fun c' ω ↦ sub_nonneg.mpr (M.inducedConsumption_le_inducedWealth c' s₀ t ω)
  have h1_nn : ∀ c' ω, 0 ≤ F c' ω := fun c' ω ↦ mul_nonneg (mul_nonneg
    (mul_nonneg (M.cumDiscount_nonneg _ _) (M.nonneg_R _ _)) ENNReal.toReal_nonneg) (ha_nn c' ω)
  have h3_nn : ∀ c' ω, 0 ≤ G c' ω := fun c' ω ↦
    mul_nonneg (mul_nonneg (M.cumDiscount_nonneg _ _) ENNReal.toReal_nonneg) (ha_nn c' ω)
  rw [show (fun ω ↦ M.cumDiscount t ω * (M.discountProc (t + 1) ω * M.returnProc (t + 1) ω *
        M.margC c s₀ (t + 1) ω - M.margC c s₀ t ω) *
        (M.savingProc cBar s₀ t ω - M.savingProc c s₀ t ω)) =
      fun ω ↦ (F cBar + G c) ω - (F c + G cBar) ω from funext fun ω ↦ by
        dsimp only [Pi.add_apply, F, G, discMargC]; rw [M.cumDiscount_succ t ω]; ring,
    integral_sub (hFcBar.add hGc) (hFc.add hGcBar), sub_nonpos]
  have hL : ∀ c' : M.FeasiblePolicy, ∫⁻ ω, ENNReal.ofReal (F c' ω) ∂μ = ∫⁻ ω, ENNReal.ofReal
      (M.cumDiscount t ω * M.savingProc c' s₀ t ω) * (@dite ℝ≥0∞ (M.inducedWealth c s₀ t ω ∈
        M.wealthDomain) (Classical.propDecidable _) (fun hw ↦ M.expectedNextMarginal c
          (M.inducedConsumption c s₀ t ω) ⟨M.inducedWealth c s₀ t ω, hw⟩ (stateProc t ω)
          (beliefProc t ω)) (fun _ ↦ 0)) ∂μ :=
    fun c' ↦ M.lintegral_cumDiscount_return_marginal_succ c s₀ t (M.measurable_savingProc c' s₀ t)
      (fun ω ↦ by obtain ⟨h1, h2⟩ := M.inducedWealth_and_consumption_extendPrefix c' s₀ t ω
                  dsimp only [savingProc]; rw [h1, h2]) (ha_nn c') hpos
  have hT34 : ∀ c' : M.FeasiblePolicy, ∫⁻ ω, ENNReal.ofReal (G c' ω) ∂μ = ∫⁻ ω, ENNReal.ofReal
      (M.cumDiscount t ω * M.savingProc c' s₀ t ω) * M.u.marginal (M.inducedConsumption c s₀ t ω)
      ∂μ := fun c' ↦ lintegral_congr_ae ((M.ae_marginal_lt_top_of_hpos c s₀ hpos t).mono
    fun ω hω_lt ↦ by dsimp only [G, discMargC]; (conv_rhs => rw [← ENNReal.ofReal_toReal hω_lt.ne,
      ← ENNReal.ofReal_mul (mul_nonneg (M.cumDiscount_nonneg _ _) (ha_nn c' ω))]); congr 1; ring)
  have hm_T : ∀ c' : M.FeasiblePolicy, Measurable (fun ω ↦ ENNReal.ofReal (M.cumDiscount t ω *
      M.savingProc c' s₀ t ω) * M.u.marginal (M.inducedConsumption c s₀ t ω)) := fun c' ↦
    (ENNReal.continuous_ofReal.measurable.comp ((M.measurable_cumDiscount t).mul
      (M.measurable_savingProc c' s₀ t))).mul
      (M.u.marginal_antitone.measurable.comp (M.measurable_inducedConsumption c s₀ t))
  change ∫ ω, F cBar ω + G c ω ∂μ ≤ ∫ ω, F c ω + G cBar ω ∂μ
  rw [integral_add hFcBar hGc, integral_add hFc hGcBar, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (integral_nonneg (h1_nn c)) (integral_nonneg (h3_nn cBar))),
    ENNReal.ofReal_add (integral_nonneg (h1_nn cBar)) (integral_nonneg (h3_nn c)),
    ENNReal.ofReal_add (integral_nonneg (h1_nn c)) (integral_nonneg (h3_nn cBar)),
    ofReal_integral_eq_lintegral_ofReal hFcBar (ae_of_all _ (h1_nn cBar)),
    ofReal_integral_eq_lintegral_ofReal hFc (ae_of_all _ (h1_nn c)),
    ofReal_integral_eq_lintegral_ofReal hGcBar (ae_of_all _ (h3_nn cBar)),
    ofReal_integral_eq_lintegral_ofReal hGc (ae_of_all _ (h3_nn c)), hL cBar, hL c, hT34 cBar,
    hT34 c, ← lintegral_add_right _ (hm_T c), ← lintegral_add_right _ (hm_T cBar)]
  refine lintegral_mono_ae ((M.ae_inducedWealth_mem_of_hpos c s₀ hpos t).mono fun ω hw ↦ ?_)
  rw [dite_eq_left hw]
  let st : M.StateSpace := (⟨M.inducedWealth c s₀ t ω, hw⟩, stateProc t ω, beliefProc t ω)
  have hct : M.inducedConsumption c s₀ t ω = c st := by
    rw [inducedConsumption_def, M.evalPolicyAt_of_mem c hw]
  rcases eq_or_lt_of_le (M.inducedConsumption_le_inducedWealth c s₀ t ω) with hEq | hLt
  · rw [show M.savingProc c s₀ t ω = 0 from sub_eq_zero.mpr hEq.symm, mul_zero,
      ENNReal.ofReal_zero, zero_mul, zero_mul, add_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (hct ▸ (heul st).1) bot_le
  · rw [show M.u.marginal (M.inducedConsumption c s₀ t ω) = M.expectedNextMarginal c
      (M.inducedConsumption c s₀ t ω) ⟨M.inducedWealth c s₀ t ω, hw⟩ (stateProc t ω)
      (beliefProc t ω) by simpa [st, hct] using (heul st).2 (hct ▸ hLt), add_comm]

private lemma finiteHorizonUtility_eq_integral_of_ae {c : M.FeasiblePolicy} {s₀ : M.StateSpace}
    {L : ℕ} {f : TrajectorySpace Z N E → ℝ} (hf : Integrable f (M.pathLaw s₀.2.1 s₀.2.2))
    (hae : (fun ω ↦ ∑ t ∈ Finset.range (L + 1),
        ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption c s₀ t ω))
      =ᵐ[M.pathLaw s₀.2.1 s₀.2.2] fun ω ↦ (f ω : EReal)) :
    M.finiteHorizonUtility c s₀ L = ((∫ ω, f ω ∂(M.pathLaw s₀.2.1 s₀.2.2) : ℝ) : EReal) := by
  let μ := M.pathLaw s₀.2.1 s₀.2.2
  let S : TrajectorySpace Z N E → EReal := fun ω ↦ ∑ t ∈ Finset.range (L + 1),
    ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption c s₀ t ω)
  have hp : (∫⁻ ω, erealPosPart (S ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ :=
    lintegral_congr_ae (hae.mono fun ω hω ↦ by dsimp only [S] at hω ⊢; rw [hω, erealPosPart_coe])
  have hn : (∫⁻ ω, erealNegPart (S ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal ((-f) ω) ∂μ :=
    lintegral_congr_ae (hae.mono fun ω hω ↦ by
      dsimp only [S] at hω ⊢; rw [hω, erealNegPart_coe]; rfl)
  rw [finiteHorizonUtility_def]; dsimp only
  change ((∫⁻ ω, erealPosPart (S ω) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, erealNegPart (S ω) ∂μ : ℝ≥0∞) : EReal) = _
  rw [hp, hn, ← EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne,
    ← EReal.coe_ennreal_toReal hf.neg.lintegral_lt_top.ne, ← EReal.coe_sub]
  congr 1; exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf).symm

private lemma finiteHorizonUtility_le_or_bot {c : M.FeasiblePolicy} {s₀ : M.StateSpace} {L : ℕ}
    {h : TrajectorySpace Z N E → ℝ} (hh : Integrable h (M.pathLaw s₀.2.1 s₀.2.2))
    (hle : (fun ω ↦ ∑ t ∈ Finset.range (L + 1), ((M.cumDiscount t ω : ℝ) : EReal) *
        M.u.eval (M.inducedConsumption c s₀ t ω)) ≤ᵐ[M.pathLaw s₀.2.1 s₀.2.2]
      fun ω ↦ (h ω : EReal)) : M.finiteHorizonUtility c s₀ L = ⊥ ∨
      ∃ gReal : TrajectorySpace Z N E → ℝ, Integrable gReal (M.pathLaw s₀.2.1 s₀.2.2) ∧
        M.finiteHorizonUtility c s₀ L = ((∫ ω, gReal ω ∂(M.pathLaw s₀.2.1 s₀.2.2) : ℝ) : EReal) ∧
        ∫ ω, gReal ω ∂(M.pathLaw s₀.2.1 s₀.2.2) ≤ ∫ ω, h ω ∂(M.pathLaw s₀.2.1 s₀.2.2) := by
  let μ := M.pathLaw s₀.2.1 s₀.2.2
  let S := fun ω ↦ ∑ t ∈ Finset.range (L + 1),
    ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption c s₀ t ω)
  have hS_meas : Measurable S := Finset.measurable_sum _ fun t _ ↦
    (measurable_coe_real_ereal.comp (M.measurable_cumDiscount t)).mul
      (M.measurable_eval_utility.comp (M.measurable_inducedConsumption c s₀ t))
  have hS_ne_top : ∀ ω, S ω ≠ ⊤ := fun ω ↦ Finset.sum_induction _ (· ≠ ⊤)
    (fun _ _ ↦ EReal.add_ne_top) (EReal.coe_ne_top 0) fun t _ ↦ ereal_coe_mul_ne_top
    (M.cumDiscount_nonneg t ω) (utility_eval_ne_top M.u (M.inducedConsumption_nonneg c s₀ t ω))
  have hpos_lt : (∫⁻ ω, erealPosPart (S ω) ∂μ) < ⊤ := (lintegral_mono_ae (hle.mono fun ω hω ↦
    (erealPosPart_mono hω).trans_eq (erealPosPart_coe _))).trans_lt hh.lintegral_lt_top
  rw [finiteHorizonUtility_def]; dsimp only
  by_cases hneg : ∫⁻ ω, erealNegPart (S ω) ∂μ = ⊤
  · left; change ((∫⁻ ω, erealPosPart (S ω) ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ ω, erealNegPart (S ω) ∂μ : ℝ≥0∞) : EReal) = ⊥; rw [hneg]; simp
  · right
    have hS_ne_bot : ∀ᵐ ω ∂μ, S ω ≠ ⊥ := (ae_lt_top (measurable_erealNegPart.comp hS_meas)
      hneg).mono fun ω hω hbot ↦ by
        change erealNegPart (S ω) < ⊤ at hω; rw [hbot, erealNegPart_bot] at hω; simp at hω
    let gReal : TrajectorySpace Z N E → ℝ := fun ω ↦ (S ω).toReal
    have hgReal_ae : S =ᵐ[μ] fun ω ↦ (gReal ω : EReal) :=
      hS_ne_bot.mono fun ω hbot ↦ (EReal.coe_toReal (hS_ne_top ω) hbot).symm
    have hgReal_int : Integrable gReal μ :=
      ⟨(measurable_ereal_toReal.comp hS_meas).aestronglyMeasurable, by
      have hnorm : (fun ω ↦ ‖gReal ω‖ₑ) =ᵐ[μ] fun ω ↦ erealPosPart (S ω) + erealNegPart (S ω) :=
        hgReal_ae.mono fun ω hω ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal_abs, hω, erealPosPart_coe, erealNegPart_coe]
          rcases le_total 0 (gReal ω) with hg | hg
          · rw [abs_of_nonneg hg, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hg), add_zero]
          · rw [abs_of_nonpos hg, ENNReal.ofReal_of_nonpos hg, zero_add]
      change ∫⁻ ω, ‖gReal ω‖ₑ ∂μ < ⊤
      rw [lintegral_congr_ae hnorm, lintegral_add_left (f := fun ω ↦ erealPosPart (S ω))
        (measurable_erealPosPart.comp hS_meas)]
      exact ENNReal.add_lt_top.mpr ⟨hpos_lt, lt_top_iff_ne_top.mpr hneg⟩⟩
    exact ⟨gReal, hgReal_int, M.finiteHorizonUtility_eq_integral_of_ae hgReal_int hgReal_ae,
      integral_mono_ae hgReal_int hh ((hle.and hS_ne_bot).mono fun ω ⟨hω, hbot⟩ ↦ by
        rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal (hS_ne_top ω) hbot])⟩

private lemma ae_eval_finite_of_hpos (c : M.FeasiblePolicy) (s₀ : M.StateSpace)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ k, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ k ω) (k : ℕ) :
    ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), M.u.eval (M.inducedConsumption c s₀ k ω) ≠ ⊥ ∧
        M.u.eval (M.inducedConsumption c s₀ k ω) ≠ ⊤ := by
  have htop_ne : ∀ ω, M.u.eval (M.inducedConsumption c s₀ k ω) ≠ ⊤ :=
    fun ω ↦ utility_eval_ne_top M.u (M.inducedConsumption_nonneg c s₀ k ω)
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  · exact (hpos htop k).mono fun ω hω ↦ ⟨M.u.eval_of_pos hω ▸ EReal.coe_ne_bot _, htop_ne ω⟩
  · exact ae_of_all _ fun ω ↦ ⟨by
      rcases eq_or_lt_of_le (M.inducedConsumption_nonneg c s₀ k ω) with hc0 | hcpos
      · rw [← hc0, M.u.eval_zero]; exact M.u.atZero_ne_bot_of_marginalAtZero_lt_top hlt
      · exact M.u.eval_of_pos hcpos ▸ EReal.coe_ne_bot _, htop_ne ω⟩

private lemma finiteHorizonUtility_sub_le_boundary {c cBar : M.FeasiblePolicy} {s₀ : M.StateSpace}
    (heul : M.UnclampedEulerCondition c)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ k, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ k ω)
    (hint_u : ∀ k, Integrable (fun ω ↦ M.cumDiscount k ω *
      (M.u.eval (M.inducedConsumption c s₀ k ω)).toReal) (M.pathLaw s₀.2.1 s₀.2.2))
    (hint_w : ∀ k, Integrable (fun ω ↦ M.cumDiscount k ω *
      (M.u.marginal (M.inducedConsumption c s₀ k ω)).toReal * M.inducedWealth c s₀ k ω)
      (M.pathLaw s₀.2.1 s₀.2.2))
    (hint_wBar : ∀ k, Integrable (fun ω ↦ M.cumDiscount k ω *
      (M.u.marginal (M.inducedConsumption c s₀ k ω)).toReal * M.inducedWealth cBar s₀ k ω)
      (M.pathLaw s₀.2.1 s₀.2.2)) (L : ℕ) {δ : ℝ}
    (hδ : ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), M.u.eval (M.inducedConsumption cBar s₀ 0 ω) ≤
      M.u.eval (M.inducedConsumption c s₀ 0 ω) +
        (((M.u.marginal (M.inducedConsumption c s₀ 0 ω)).toReal *
          (M.inducedConsumption cBar s₀ 0 ω - M.inducedConsumption c s₀ 0 ω) - δ : ℝ) : EReal)) :
    M.finiteHorizonUtility cBar s₀ L - M.finiteHorizonUtility c s₀ L ≤
      ((∫ ω, M.cumDiscount L ω * (M.u.marginal (M.inducedConsumption c s₀ L ω)).toReal *
        M.inducedWealth c s₀ L ω ∂(M.pathLaw s₀.2.1 s₀.2.2) - δ : ℝ) : EReal) := by
  let μ := M.pathLaw s₀.2.1 s₀.2.2; let _ := M.instIsProbabilityMeasurePathLaw s₀.2.1 s₀.2.2
  let Sc := fun ω ↦ ∑ t ∈ Finset.range (L + 1),
    M.cumDiscount t ω * (M.u.eval (M.inducedConsumption c s₀ t ω)).toReal
  have hSc_int : Integrable Sc μ := integrable_finsetSum _ fun t _ ↦ hint_u t
  have h1 := (ae_ball_iff (Finset.range (L + 1)).countable_toSet).mpr fun t _ ↦
    M.ae_eval_finite_of_hpos c s₀ hpos t
  have hVc : M.finiteHorizonUtility c s₀ L = ((∫ ω, Sc ω ∂μ : ℝ) : EReal) :=
    M.finiteHorizonUtility_eq_integral_of_ae hSc_int (h1.mono fun ω hω ↦ by
      simp only [Sc, ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun t ht ↦ by
        conv_lhs => rw [← EReal.coe_toReal (hω t ht).2 (hω t ht).1, ← EReal.coe_mul])
  let diffTerm := fun t ω ↦ M.discMargC c s₀ t ω *
    (M.inducedConsumption cBar s₀ t ω - M.inducedConsumption c s₀ t ω)
  have hdiff_int : ∀ t, Integrable (diffTerm t) μ := fun t ↦ ((hint_wBar t).add (hint_w t)).mono'
    ((M.measurable_discMargC c s₀ t).mul ((M.measurable_inducedConsumption cBar s₀ t).sub
      (M.measurable_inducedConsumption c s₀ t))).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      have hdm : 0 ≤ M.discMargC c s₀ t ω :=
        mul_nonneg (M.cumDiscount_nonneg t ω) ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdm, Pi.add_apply]
      have hab : |M.inducedConsumption cBar s₀ t ω - M.inducedConsumption c s₀ t ω| ≤
          M.inducedWealth cBar s₀ t ω + M.inducedWealth c s₀ t ω := abs_sub_le_iff.mpr
        ⟨by linarith [M.inducedConsumption_le_inducedWealth cBar s₀ t ω,
            M.inducedConsumption_nonneg c s₀ t ω, M.inducedWealth_nonneg c s₀ t ω],
         by linarith [M.inducedConsumption_le_inducedWealth c s₀ t ω,
            M.inducedConsumption_nonneg cBar s₀ t ω, M.inducedWealth_nonneg cBar s₀ t ω]⟩
      exact (mul_le_mul_of_nonneg_left hab hdm).trans_eq (by dsimp only [discMargC]; ring))
  let diffSum := fun ω ↦ ∑ t ∈ Finset.range (L + 1), diffTerm t ω
  have hdiffSum_int : Integrable diffSum μ := integrable_finsetSum _ fun t _ ↦ hdiff_int t
  have hpos_ae := (ae_ball_iff (Finset.range (L + 1)).countable_toSet).mpr fun t _ ↦
    M.ae_pos_imp_of_hpos c s₀ hpos t
  have hcon_ae : (fun ω ↦ ∑ t ∈ Finset.range (L + 1),
        ((M.cumDiscount t ω : ℝ) : EReal) * M.u.eval (M.inducedConsumption cBar s₀ t ω)) ≤ᵐ[μ]
      fun ω ↦ ((Sc ω + diffSum ω - δ : ℝ) : EReal) := by
    filter_upwards [h1, hpos_ae, hδ] with ω hfin_ω hpos_ω hδ_ω
    refine (Finset.sum_le_sum (g := fun t ↦ ((M.cumDiscount t ω * (M.u.eval
        (M.inducedConsumption c s₀ t ω)).toReal + diffTerm t ω -
          if t = 0 then δ else 0 : ℝ) : EReal)) fun t ht ↦ ?_).trans_eq ?_
    · have hpt : M.u.eval (M.inducedConsumption cBar s₀ t ω) ≤
          M.u.eval (M.inducedConsumption c s₀ t ω) + ((M.margC c s₀ t ω *
            (M.inducedConsumption cBar s₀ t ω - M.inducedConsumption c s₀ t ω) -
              if t = 0 then δ else 0 : ℝ) : EReal) := by
        by_cases ht0 : t = 0
        · subst ht0; simpa using hδ_ω
        · simpa [ht0] using M.u.eval_le_eval_add_marginal_mul (M.inducedConsumption_nonneg c s₀ t ω)
            (M.inducedConsumption_nonneg cBar s₀ t ω) (fun htop ↦ hpos_ω t ht htop)
      have hm := mul_le_mul_of_nonneg_left hpt (EReal.coe_nonneg.mpr (M.cumDiscount_nonneg t ω))
      rw [ereal_coe_mul_add_coe (M.cumDiscount_nonneg t ω) (hfin_ω t ht).2,
        ← EReal.coe_toReal (hfin_ω t ht).2 (hfin_ω t ht).1, ← EReal.coe_mul, ← EReal.coe_add] at hm
      exact hm.trans_eq (congrArg (fun r : ℝ ↦ (r : EReal)) (by
        by_cases ht0 : t = 0 <;> simp [diffTerm, discMargC, margC, ht0] <;> ring))
    · rw [← ereal_coe_finset_sum]; congr 1
      simp only [Sc, diffSum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos L))
        (fun _ _ hb ↦ ite_eq_right hb), ite_eq_left rfl]
  rcases M.finiteHorizonUtility_le_or_bot ((hSc_int.add hdiffSum_int).sub (integrable_const δ))
      hcon_ae with hbot | ⟨gReal, _, hVcBar, hg_le⟩
  · rw [hbot]; simp
  · rw [hVcBar, hVc, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    let stepTerm := fun t ω ↦ M.cumDiscount t ω * (M.discountProc (t + 1) ω *
      M.returnProc (t + 1) ω * M.margC c s₀ (t + 1) ω - M.margC c s₀ t ω) *
      (M.savingProc cBar s₀ t ω - M.savingProc c s₀ t ω)
    let bdTerm := fun ω ↦ M.discMargC c s₀ L ω * (M.savingProc cBar s₀ L ω - M.savingProc c s₀ L ω)
    have hstep_int : ∀ t ∈ Finset.range L, Integrable (stepTerm t) μ := fun t _ ↦
      (((M.integrable_saving_terms hint_wBar t).2.sub (M.integrable_saving_terms hint_w t).2).sub
        ((M.integrable_saving_terms hint_wBar t).1.sub
          (M.integrable_saving_terms hint_w t).1)).congr (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.sub_apply, stepTerm]; rw [M.cumDiscount_succ t ω]; ring)
    have hbd_int : Integrable bdTerm μ := ((M.integrable_saving_terms hint_wBar L).1.sub
      (M.integrable_saving_terms hint_w L).1).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.sub_apply, bdTerm]; ring)
    have hbd_le : -∫ ω, bdTerm ω ∂μ ≤ ∫ ω, M.discMargC c s₀ L ω * M.inducedWealth c s₀ L ω ∂μ := by
      rw [← integral_neg]; refine integral_mono hbd_int.neg (hint_w L) fun ω ↦ ?_
      have hdm := mul_nonneg (M.cumDiscount_nonneg L ω)
        (ENNReal.toReal_nonneg (a := M.u.marginal (M.inducedConsumption c s₀ L ω)))
      have hsBar := sub_nonneg.mpr (M.inducedConsumption_le_inducedWealth cBar s₀ L ω)
      dsimp only [bdTerm]; nlinarith [M.inducedConsumption_nonneg c s₀ L ω]
    have htele : ∫ ω, diffSum ω ∂μ ≤ ∫ ω, M.discMargC c s₀ L ω * M.inducedWealth c s₀ L ω ∂μ := by
      rw [show diffSum = fun ω ↦ (∑ t ∈ Finset.range L, stepTerm t ω) - bdTerm ω from
          funext fun ω ↦ M.path_telescoping_identity c cBar s₀ L ω,
        show (∫ ω, (∑ t ∈ Finset.range L, stepTerm t ω) - bdTerm ω ∂μ) =
          ∫ ω, (∑ t ∈ Finset.range L, stepTerm t ω) ∂μ - ∫ ω, bdTerm ω ∂μ from
          integral_sub (integrable_finsetSum _ hstep_int) hbd_int,
        integral_finsetSum _ hstep_int]
      linarith [Finset.sum_nonpos (s := Finset.range L) (f := fun t ↦ ∫ ω, stepTerm t ω ∂μ)
        fun t _ ↦ M.integral_euler_step_nonpos heul hpos hint_w hint_wBar t]
    have hg_le' : ∫ ω, gReal ω ∂μ ≤ ∫ ω, Sc ω ∂μ + ∫ ω, diffSum ω ∂μ - δ := hg_le.trans_eq (by
      rw [show (Sc + diffSum - fun _ ↦ δ) = fun ω ↦ (Sc + diffSum) ω - (fun _ ↦ δ) ω from rfl,
        integral_sub (hSc_int.add hdiffSum_int) (integrable_const δ),
        show (Sc + diffSum) = fun ω ↦ Sc ω + diffSum ω from rfl, integral_add hSc_int hdiffSum_int]
      simp [Measure.real])
    linarith

private lemma tendsto_real_boundary_zero_of_tvc {c : M.FeasiblePolicy}
    (htvc : M.TransversalityCondition c) (s₀ : M.StateSpace)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ k, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ k ω)
    (hint_w : ∀ k, Integrable (fun ω ↦ M.cumDiscount k ω *
      (M.u.marginal (M.inducedConsumption c s₀ k ω)).toReal * M.inducedWealth c s₀ k ω)
      (M.pathLaw s₀.2.1 s₀.2.2)) :
    Tendsto (fun L : ℕ ↦ ∫ ω, M.cumDiscount L ω *
      (M.u.marginal (M.inducedConsumption c s₀ L ω)).toReal * M.inducedWealth c s₀ L ω
      ∂(M.pathLaw s₀.2.1 s₀.2.2)) atTop (𝓝 0) := by
  let μ := M.pathLaw s₀.2.1 s₀.2.2
  have heq : (fun L : ℕ ↦ ENNReal.ofReal (∫ ω, M.cumDiscount L ω *
      (M.u.marginal (M.inducedConsumption c s₀ L ω)).toReal * M.inducedWealth c s₀ L ω ∂μ)) =
      fun L : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (M.cumDiscount L ω) *
        M.u.marginal (M.inducedConsumption c s₀ L ω) * ENNReal.ofReal (M.inducedWealth c s₀ L ω)
        ∂μ := funext fun L ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hint_w L) (ae_of_all _ fun ω ↦ mul_nonneg
      (mul_nonneg (M.cumDiscount_nonneg L ω) ENNReal.toReal_nonneg)
      (M.inducedWealth_nonneg c s₀ L ω))]
    exact lintegral_congr_ae ((M.ae_marginal_lt_top_of_hpos c s₀ hpos L).mono fun ω hω_lt ↦ by
      dsimp only
      rw [ENNReal.ofReal_mul (mul_nonneg (M.cumDiscount_nonneg L ω) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (M.cumDiscount_nonneg L ω), ENNReal.ofReal_toReal hω_lt.ne])
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (heq ▸ htvc s₀)
  simp only [ENNReal.toReal_zero, Function.comp_def] at ht
  exact ht.congr fun L ↦ ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ mul_nonneg
    (mul_nonneg (M.cumDiscount_nonneg L ω) ENNReal.toReal_nonneg) (M.inducedWealth_nonneg c s₀ L ω))

/-- **Proposition 2.1 (pairwise overtaking)**: if a feasible policy `c` satisfies
`UnclampedEulerCondition`, `TransversalityCondition`, positivity of consumption when `u'_+(0) = ∞`,
and finite expected discounted utility and marginal wealth bounds along the trajectory, then `c`
overtakes `cBar`. -/
theorem overtakes_of_unclampedEuler_of_transversality {c cBar : M.FeasiblePolicy}
    (heul : M.UnclampedEulerCondition c) (htvc : M.TransversalityCondition c)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ s₀ t, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ t ω)
    (hint_u : ∀ s₀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.eval (M.inducedConsumption c s₀ t ω)).toReal) (M.pathLaw s₀.2.1 s₀.2.2))
    (hint_w : ∀ s₀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.marginal (M.inducedConsumption c s₀ t ω)).toReal * M.inducedWealth c s₀ t ω)
      (M.pathLaw s₀.2.1 s₀.2.2))
    (hint_wBar : ∀ s₀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.marginal (M.inducedConsumption c s₀ t ω)).toReal * M.inducedWealth cBar s₀ t ω)
      (M.pathLaw s₀.2.1 s₀.2.2)) : M.Overtakes c cBar := fun s₀ ↦ by
  have hle : ∀ L : ℕ, M.finiteHorizonUtility cBar s₀ L - M.finiteHorizonUtility c s₀ L ≤
      ((∫ ω, M.cumDiscount L ω * (M.u.marginal (M.inducedConsumption c s₀ L ω)).toReal *
        M.inducedWealth c s₀ L ω ∂(M.pathLaw s₀.2.1 s₀.2.2) : ℝ) : EReal) := fun L ↦ by
    have hδ0 : ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), M.u.eval (M.inducedConsumption cBar s₀ 0 ω) ≤
        M.u.eval (M.inducedConsumption c s₀ 0 ω) + (((M.u.marginal (M.inducedConsumption c s₀ 0
          ω)).toReal * (M.inducedConsumption cBar s₀ 0 ω - M.inducedConsumption c s₀ 0 ω) - 0 :
          ℝ) : EReal) := (M.ae_pos_imp_of_hpos c s₀ (hpos · s₀) 0).mono fun ω hω ↦ by
      simpa using M.u.eval_le_eval_add_marginal_mul (M.inducedConsumption_nonneg c s₀ 0 ω)
        (M.inducedConsumption_nonneg cBar s₀ 0 ω) hω
    simpa using M.finiteHorizonUtility_sub_le_boundary heul (hpos · s₀) (hint_u s₀) (hint_w s₀)
      (hint_wBar s₀) L hδ0
  exact (limsup_le_limsup (Eventually.of_forall hle)).trans_eq (EReal.tendsto_coe.mpr
    (M.tendsto_real_boundary_zero_of_tvc htvc s₀ (hpos · s₀) (hint_w s₀))).limsup_eq

/-- **Proposition 2.1 (full optimality)**: if a feasible policy `c` satisfies
`UnclampedEulerCondition`, `TransversalityCondition`, positivity when `u'_+(0) = ∞`, and finite
expected discounted utility and marginal-maximal-wealth integrals, then `c` is optimal. -/
theorem isOptimalPolicy_of_unclampedEuler_of_transversality {c : M.FeasiblePolicy}
    (heul : M.UnclampedEulerCondition c) (htvc : M.TransversalityCondition c)
    (hpos : M.u.marginalAtZero = ⊤ →
      ∀ s₀ t, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ t ω)
    (hint_u : ∀ s₀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.eval (M.inducedConsumption c s₀ t ω)).toReal) (M.pathLaw s₀.2.1 s₀.2.2))
    (hint_max : ∀ s₀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.marginal (M.inducedConsumption c s₀ t ω)).toReal * M.maxWealthPath s₀.1.1 t ω)
      (M.pathLaw s₀.2.1 s₀.2.2)) : M.IsOptimalPolicy c := fun _ ↦
  M.overtakes_of_unclampedEuler_of_transversality heul htvc hpos hint_u
    (fun s₀ t ↦ M.integrable_inducedWealth_of_maxWealthPath (hint_max s₀) t)
    (fun s₀ t ↦ M.integrable_inducedWealth_of_maxWealthPath (hint_max s₀) t)

/-- **Proposition 2.1 (clamped Euler with `u'_+(0) = ∞`)**: when `u'_+(0) = ∞`, the clamped
`EulerCondition` together with `TransversalityCondition` and trajectory regularity implies
optimality. -/
theorem isOptimalPolicy_of_euler_of_transversality_of_marginalAtZero_eq_top
    {c : M.FeasiblePolicy} (htop : M.u.marginalAtZero = ⊤)
    (heul : M.EulerCondition c) (htvc : M.TransversalityCondition c)
    (hpos : ∀ s₀ t, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c s₀ t ω)
    (hint_u : ∀ s₀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.eval (M.inducedConsumption c s₀ t ω)).toReal) (M.pathLaw s₀.2.1 s₀.2.2))
    (hint_max : ∀ s₀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.marginal (M.inducedConsumption c s₀ t ω)).toReal * M.maxWealthPath s₀.1.1 t ω)
      (M.pathLaw s₀.2.1 s₀.2.2)) : M.IsOptimalPolicy c :=
  M.isOptimalPolicy_of_unclampedEuler_of_transversality
    (heul.toUnclampedEulerCondition_of_marginalAtZero_eq_top htop) htvc (fun _ ↦ hpos) hint_u
    hint_max

/-! ## 4. Proposition 2.2: Sufficiency of First-Order Condition in `𝒞` -/

private lemma incomeProc_le_inducedWealth (c : M.FeasiblePolicy) (s₀ : M.StateSpace) {t : ℕ}
    (ht : 1 ≤ t) (ω : TrajectorySpace Z N E) : M.incomeProc t ω ≤ M.inducedWealth c s₀ t ω := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨j, rfl⟩
  rw [inducedWealth_succ]
  exact le_add_of_nonneg_left (mul_nonneg (M.nonneg_R _ _)
    (sub_nonneg.mpr (M.inducedConsumption_le_inducedWealth _ _ _ _)))

private lemma lintegral_prefix_mul_step_exog_le (z : Z) (θ : StdSimplex ℝ (Fin N)) (j : ℕ)
    {f : TrajectorySpace Z N E → ℝ≥0∞} (hf : Measurable f)
    (hf_ext : ∀ ω, f (extendPrefix j fun i ↦ ω i.1) = f ω)
    {g : Z → E → ℝ≥0∞} (hg : ∀ z', Measurable (g z')) {C : ℝ≥0∞}
    (hC : ∀ z', ∫⁻ ε', g z' ε' ∂M.π ≤ C) :
    ∫⁻ ω, f ω * g (stateProc (j + 1) ω) (innovProc (j + 1) ω) ∂(M.pathLaw z θ) ≤
      C * ∫⁻ ω, f ω ∂(M.pathLaw z θ) := by
  let H : (Fin (j + 1) → ExogStep Z N E) → ExogStep Z N E → ℝ≥0∞ :=
    fun p y ↦ f (extendPrefix j p) * g y.1 y.2.2
  rw [show (fun ω ↦ f ω * g (stateProc (j + 1) ω) (innovProc (j + 1) ω)) =
      fun ω ↦ H (fun i ↦ ω i.1) (ω (j + 1)) from funext fun ω ↦ by simp [H, hf_ext ω],
    M.lintegral_pathLaw_prefix_step_succ z θ j ((hf.comp ((measurable_extendPrefix j).comp
      measurable_fst)).mul ((measurable_on_step_exog hg).comp measurable_snd)),
    ← lintegral_const_mul _ hf]
  refine lintegral_mono fun ω ↦ ?_
  have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P (beliefProc j ω)
  have hterm : ∀ z' : Z, ENNReal.ofReal (subjectiveTransition M.P (beliefProc j ω) (stateProc j ω)
      z') * ∫⁻ ε', H (fun i ↦ ω i.1) (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
        (beliefProc j ω) (stateProc j ω) z', ε') ∂M.π ≤
      ENNReal.ofReal (subjectiveTransition M.P (beliefProc j ω) (stateProc j ω) z') *
        (f ω * C) := fun z' ↦ by
    dsimp only [H]; rw [hf_ext ω, lintegral_const_mul _ (hg z')]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC z') bot_le) bot_le
  refine (Finset.sum_le_sum fun z' _ ↦ hterm z').trans_eq ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun z' _ ↦ hst.1 _ _, hst.2,
    ENNReal.ofReal_one, one_mul, mul_comm]

private lemma lintegral_cumDiscount_mul_maxWealthPath_mul_marginal_income_lt_top
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (z : Z) (θ : StdSimplex ℝ (Fin N)) {t : ℕ} (ht : 1 ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath w₀ t ω) *
      M.u.marginal (M.incomeProc t ω) ∂(M.pathLaw z θ)) < ⊤ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨j, rfl⟩
  let μ := M.pathLaw z θ
  let f1 := fun ω ↦ ENNReal.ofReal (M.cumDiscount j ω * M.maxWealthPath w₀ j ω)
  let f2 := fun ω ↦ ENNReal.ofReal (M.cumDiscount j ω)
  let g1 : Z → E → ℝ≥0∞ :=
    fun z' ε' ↦ ENNReal.ofReal (M.β z' ε' * M.R z' ε') * M.u.marginal (M.Y z' ε')
  let g2 : Z → E → ℝ≥0∞ :=
    fun z' ε' ↦ ENNReal.ofReal (M.β z' ε' * M.Y z' ε') * M.u.marginal (M.Y z' ε')
  have hg1 : ∀ z', Measurable (g1 z') := fun z' ↦ (ENNReal.continuous_ofReal.measurable.comp
    ((M.measurable_β z').mul (M.measurable_R z'))).mul
      (M.u.marginal_antitone.measurable.comp (M.measurable_Y z'))
  have hg2 : ∀ z', Measurable (g2 z') := fun z' ↦ (ENNReal.continuous_ofReal.measurable.comp
    ((M.measurable_β z').mul (M.measurable_Y z'))).mul
      (M.u.marginal_antitone.measurable.comp (M.measurable_Y z'))
  have hC1 : (Finset.univ.sup' Finset.univ_nonempty fun z' ↦ ∫⁻ ε', g1 z' ε' ∂M.π) < ⊤ :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun z' _ ↦ hfin.lintegral_βR_marginalY_lt_top z'
  have hC2 : (Finset.univ.sup' Finset.univ_nonempty fun z' ↦ ∫⁻ ε', g2 z' ε' ∂M.π) < ⊤ :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun z' _ ↦ by
      refine (lintegral_mono (f := g2 z') fun ε' ↦ ?_).trans_lt (by
        rw [lintegral_add_left ((ENNReal.continuous_ofReal.measurable.comp (M.measurable_β z')).mul
            (M.u.marginal_antitone.measurable.comp (M.measurable_Y z'))),
          lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp
            ((M.measurable_β z').mul (M.measurable_Y z')))]
        exact ENNReal.add_lt_top.mpr ⟨hfin.lintegral_β_marginalY_lt_top z',
          ENNReal.mul_lt_top (M.u.marginal_lt_top_of_pos zero_lt_one)
            (hfin.integrable_βY z').lintegral_lt_top⟩)
      rcases le_or_gt (M.Y z' ε') 1 with hY | hY
      · exact le_self_add.trans' (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (by nlinarith [M.nonneg_β z' ε', M.nonneg_Y z' ε'])) bot_le)
      · rw [mul_comm (M.u.marginal 1)]
        exact le_add_self.trans' (mul_le_mul_of_nonneg_left (M.u.marginal_antitone hY.le) bot_le)
  have hf1_m : Measurable f1 := ENNReal.continuous_ofReal.measurable.comp
    ((M.measurable_cumDiscount j).mul (M.measurable_maxWealthPath w₀ j))
  have hI1 : ∫⁻ ω, f1 ω * g1 (stateProc (j + 1) ω) (innovProc (j + 1) ω) ∂μ < ⊤ :=
    (M.lintegral_prefix_mul_step_exog_le z θ j hf1_m
      (fun ω ↦ by dsimp [f1]; rw [M.cumDiscount_extendPrefix, M.maxWealthPath_extendPrefix])
      hg1 (fun z' ↦ Finset.le_sup' (fun w ↦ ∫⁻ ε', g1 w ε' ∂M.π) (Finset.mem_univ z'))).trans_lt
      (ENNReal.mul_lt_top hC1 (M.integrable_cumDiscount_mul_maxWealthPath_of_expected
        hfin hunif hw₀ z θ j).lintegral_lt_top)
  have hI2 : ∫⁻ ω, f2 ω * g2 (stateProc (j + 1) ω) (innovProc (j + 1) ω) ∂μ < ⊤ :=
    (M.lintegral_prefix_mul_step_exog_le z θ j (ENNReal.continuous_ofReal.measurable.comp
        (M.measurable_cumDiscount j)) (fun ω ↦ by dsimp [f2]; rw [M.cumDiscount_extendPrefix])
      hg2 (fun z' ↦ Finset.le_sup' (fun w ↦ ∫⁻ ε', g2 w ε' ∂M.π) (Finset.mem_univ z'))).trans_lt
      (ENNReal.mul_lt_top hC2 (by simpa [Function.comp_def, discountReturnProd_def] using
        (M.integrable_discountReturnProd_of_expected hfin 0 j z θ).lintegral_lt_top))
  have hbound : ∀ ω, ENNReal.ofReal (M.cumDiscount (j + 1) ω * M.maxWealthPath w₀ (j + 1) ω) *
        M.u.marginal (M.incomeProc (j + 1) ω) ≤ f1 ω * g1 (stateProc (j + 1) ω) (innovProc
        (j + 1) ω) + f2 ω * g2 (stateProc (j + 1) ω) (innovProc (j + 1) ω) := fun ω ↦ by
    have hdj := M.cumDiscount_nonneg j ω; have hmj := M.maxWealthPath_nonneg hw₀ j ω
    have hβ := M.nonneg_β (stateProc (j + 1) ω) (innovProc (j + 1) ω)
    have hR := M.nonneg_R (stateProc (j + 1) ω) (innovProc (j + 1) ω)
    have hY := M.nonneg_Y (stateProc (j + 1) ω) (innovProc (j + 1) ω)
    dsimp only [f1, f2, g1, g2, incomeProc_apply]
    rw [← mul_assoc (ENNReal.ofReal (M.cumDiscount j ω * _)),
      ← ENNReal.ofReal_mul (mul_nonneg hdj hmj), ← mul_assoc (ENNReal.ofReal (M.cumDiscount j ω)),
      ← ENNReal.ofReal_mul hdj, ← add_mul, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hdj hmj)
        (mul_nonneg hβ hR)) (mul_nonneg hdj (mul_nonneg hβ hY))]
    refine mul_le_mul_of_nonneg_right (le_of_eq (congrArg ENNReal.ofReal ?_)) bot_le
    rw [M.cumDiscount_succ j ω, M.maxWealthPath_succ, discountProc_apply, returnProc_apply,
      incomeProc_apply]; ring
  exact ((lintegral_mono hbound).trans_eq (lintegral_add_left (hf1_m.mul
    ((measurable_on_step_exog hg1).comp (measurable_pi_apply (j + 1)))) _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hI1, hI2⟩)

private lemma CandidatePolicy.ae_consumption_pos_of_marginalAtZero_eq_top {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy) (htop : M.u.marginalAtZero = ⊤)
    (s₀ : M.StateSpace) (t : ℕ) :
    ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), 0 < M.inducedConsumption c.toFeasiblePolicy s₀ t ω := by
  filter_upwards [M.ae_inducedWealth_mem_wealthDomain_of_expected hfin c.toFeasiblePolicy s₀ t]
    with ω hw
  rw [inducedConsumption_def, M.evalPolicyAt_of_mem c.toFeasiblePolicy hw]
  exact c.pos_of_marginalAtZero_eq_top htop _

private lemma CandidatePolicy.ae_marginal_le_bound {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy) (s₀ : M.StateSpace) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      (∀ t : ℕ, ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2),
        M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω) ≤
          M.u.marginal (M.inducedWealth c.toFeasiblePolicy s₀ t ω) + ENNReal.ofReal B₀) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2),
        M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω) ≤
          M.u.marginal (M.incomeProc t ω) + ENNReal.ofReal B₀) := by
  obtain ⟨B, hB⟩ := c.bddAbove_marginal_diff
  have hbase : ∀ t ω (hw : M.inducedWealth c.toFeasiblePolicy s₀ t ω ∈ M.wealthDomain),
      M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω) ≤
        M.u.marginal (M.inducedWealth c.toFeasiblePolicy s₀ t ω) + ENNReal.ofReal (max B 0) :=
    fun t ω hw ↦ by
    let s : M.StateSpace :=
      (⟨M.inducedWealth c.toFeasiblePolicy s₀ t ω, hw⟩, stateProc t ω, beliefProc t ω)
    rw [show M.inducedConsumption c.toFeasiblePolicy s₀ t ω = c s by
        rw [inducedConsumption_def, M.evalPolicyAt_of_mem c.toFeasiblePolicy hw]; rfl,
      ← ENNReal.ofReal_toReal (hB s).2.ne, ← ENNReal.ofReal_toReal (c.marginal_wealth_lt_top s).ne,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (le_max_right B 0)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hB s).1, le_max_left B 0])
  exact ⟨max B 0, le_max_right B 0,
    fun t ↦ (M.ae_inducedWealth_mem_wealthDomain_of_expected hfin c.toFeasiblePolicy s₀ t).mono
      (hbase t), fun t ht ↦ (M.ae_inducedWealth_mem_wealthDomain_of_expected hfin
        c.toFeasiblePolicy s₀ t).mono fun ω hw ↦ (hbase t ω hw).trans (add_le_add_left
        (M.u.marginal_antitone (M.incomeProc_le_inducedWealth c.toFeasiblePolicy s₀ ht ω)) _)⟩

/-- Every candidate policy `c ∈ 𝒞` satisfies the transversality condition under
`ExpectedMonotoneAssump` and Assumption 3. -/
theorem CandidatePolicy.transversalityCondition_of_expected {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    (c : M.CandidatePolicy) : M.TransversalityCondition c.toFeasiblePolicy := fun s₀ ↦ by
  obtain ⟨B₀, _, hbd_w, _⟩ := c.ae_marginal_le_bound hfin s₀
  let μ := M.pathLaw s₀.2.1 s₀.2.2
  have hle : ∀ t : ℕ, 1 ≤ t → ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω) *
        M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω) *
        ENNReal.ofReal (M.inducedWealth c.toFeasiblePolicy s₀ t ω) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω) * M.u.marginal (M.incomeProc t ω) ∂μ +
        (M.u.marginal 1 + ENNReal.ofReal B₀) * ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω *
          M.maxWealthPath s₀.1.1 t ω) ∂μ := fun t ht ↦ by
    have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (M.cumDiscount t ω) *
          M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω) *
          ENNReal.ofReal (M.inducedWealth c.toFeasiblePolicy s₀ t ω) ≤
        ENNReal.ofReal (M.cumDiscount t ω) * M.u.marginal (M.incomeProc t ω) +
          (M.u.marginal 1 + ENNReal.ofReal B₀) *
            ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath s₀.1.1 t ω) :=
      (hbd_w t).mono fun ω hω ↦ by
        have hw_max := M.inducedWealth_le_maxWealthPath c.toFeasiblePolicy s₀ t ω
        have hm_w : M.u.marginal (M.inducedWealth c.toFeasiblePolicy s₀ t ω) *
              ENNReal.ofReal (M.inducedWealth c.toFeasiblePolicy s₀ t ω) ≤
            M.u.marginal (M.incomeProc t ω) +
              M.u.marginal 1 * ENNReal.ofReal (M.maxWealthPath s₀.1.1 t ω) := by
          rcases le_or_gt (M.inducedWealth c.toFeasiblePolicy s₀ t ω) 1 with hw1 | hw1
          · exact le_self_add.trans' (mul_le_one' (M.u.marginal_antitone
              (M.incomeProc_le_inducedWealth c.toFeasiblePolicy s₀ ht ω))
              (ENNReal.ofReal_le_one.mpr hw1))
          · exact le_add_self.trans'
              (mul_le_mul' (M.u.marginal_antitone hw1.le) (ENNReal.ofReal_le_ofReal hw_max))
        have hmul1 : M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω) *
              ENNReal.ofReal (M.inducedWealth c.toFeasiblePolicy s₀ t ω) ≤
            M.u.marginal (M.incomeProc t ω) +
              (M.u.marginal 1 + ENNReal.ofReal B₀) * ENNReal.ofReal (M.maxWealthPath s₀.1.1 t ω) :=
          ((mul_le_mul_of_nonneg_right hω bot_le).trans_eq (add_mul _ _ _)).trans
            ((add_le_add hm_w (mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal hw_max) bot_le)).trans_eq (by ring))
        rw [mul_assoc (ENNReal.ofReal (M.cumDiscount t ω))]
        exact (mul_le_mul_of_nonneg_left hmul1 bot_le).trans_eq
          (by rw [mul_add, ENNReal.ofReal_mul (M.cumDiscount_nonneg t ω)]; ring)
    refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [lintegral_add_left
        (f := fun ω ↦ ENNReal.ofReal (M.cumDiscount t ω) * M.u.marginal (M.incomeProc t ω))
        ((ENNReal.continuous_ofReal.measurable.comp (M.measurable_cumDiscount t)).mul
          (M.u.marginal_antitone.measurable.comp (M.measurable_incomeProc t))),
      lintegral_const_mul (f := fun ω ↦ ENNReal.ofReal (M.cumDiscount t ω *
          M.maxWealthPath s₀.1.1 t ω)) _ (ENNReal.continuous_ofReal.measurable.comp
        ((M.measurable_cumDiscount t).mul (M.measurable_maxWealthPath s₀.1.1 t)))]
  have ht_sum :=
    (M.tendsto_lintegral_cumDiscount_mul_marginal_income_of_expected hfin hunif s₀.2.1 s₀.2.2).add
      (ENNReal.Tendsto.const_mul (a := M.u.marginal 1 + ENNReal.ofReal B₀)
        (M.tendsto_lintegral_cumDiscount_mul_maxWealthPath_of_expected hfin hunif
          (M.nonneg_of_mem_wealthDomain s₀.1.2) s₀.2.1 s₀.2.2) (Or.inr <| ENNReal.add_ne_top.mpr
          ⟨(M.u.marginal_lt_top_of_pos zero_lt_one).ne, ENNReal.ofReal_ne_top⟩))
  rw [mul_zero, add_zero] at ht_sum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_sum
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨1, hle⟩)

/-- Every candidate policy `c ∈ 𝒞` satisfies the transversality condition under Assumptions 2–3. -/
theorem CandidatePolicy.transversalityCondition {M : SavingsModel Z N E}
    (hfin : M.FiniteExpectationAssump) (hunif : M.UniformSpectralAssump) (c : M.CandidatePolicy) :
    M.TransversalityCondition c.toFeasiblePolicy :=
  c.transversalityCondition_of_expected hfin.toExpectedMonotoneAssump hunif

private lemma CandidatePolicy.lintegral_cumDiscount_marginal_mul_lt_top {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (c : M.CandidatePolicy) (s₀ : M.StateSpace) (t : ℕ)
    {a : TrajectorySpace Z N E → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) (a₀ : ℝ)
    (h0_const : t = 0 → ∀ ω, a ω ≤ a₀)
    (ha_int : Integrable (fun ω ↦ M.cumDiscount t ω * a ω) (M.pathLaw s₀.2.1 s₀.2.2))
    (ha_inc : 1 ≤ t → (∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * a ω) *
      M.u.marginal (M.incomeProc t ω) ∂(M.pathLaw s₀.2.1 s₀.2.2)) < ⊤) :
    (∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω *
      (M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω)).toReal * a ω)
      ∂(M.pathLaw s₀.2.1 s₀.2.2)) < ⊤ := by
  let μ := M.pathLaw s₀.2.1 s₀.2.2; let _ := M.instIsProbabilityMeasurePathLaw s₀.2.1 s₀.2.2
  obtain ⟨B₀, _, hbd_w, hbd_Y⟩ := c.ae_marginal_le_bound hfin s₀
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · refine (lintegral_mono_ae (g := fun _ ↦ (M.u.marginal s₀.1.1 + ENNReal.ofReal B₀) *
        ENNReal.ofReal a₀) ((hbd_w 0).mono fun ω hω ↦ ?_)).trans_lt (by
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨M.marginal_lt_top_of_mem_wealthDomain
        s₀.1.2, ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top)
    rw [M.inducedWealth_zero] at hω
    rw [M.cumDiscount_zero, one_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact mul_le_mul (ENNReal.ofReal_toReal_le.trans hω) (ENNReal.ofReal_le_ofReal (h0_const rfl ω))
      bot_le bot_le
  · have hm2 : Measurable (fun ω ↦ ENNReal.ofReal (M.cumDiscount t ω * a ω)) :=
      ENNReal.continuous_ofReal.measurable.comp ((M.measurable_cumDiscount t).mul ha_m)
    have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (M.cumDiscount t ω *
          (M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω)).toReal * a ω) ≤
        ENNReal.ofReal (M.cumDiscount t ω * a ω) * M.u.marginal (M.incomeProc t ω) +
          ENNReal.ofReal B₀ * ENNReal.ofReal (M.cumDiscount t ω * a ω) :=
      (hbd_Y t ht_pos).mono fun ω hω ↦ by
        rw [mul_right_comm, ENNReal.ofReal_mul (mul_nonneg (M.cumDiscount_nonneg t ω) (ha_nn ω))]
        refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_toReal_le.trans hω) bot_le).trans_eq ?_
        rw [mul_add, mul_comm (ENNReal.ofReal _) (ENNReal.ofReal B₀)]
    refine ((lintegral_mono_ae hpt).trans_eq (lintegral_add_left (f := fun ω ↦ ENNReal.ofReal
      (M.cumDiscount t ω * a ω) * M.u.marginal (M.incomeProc t ω)) (hm2.mul
        (M.u.marginal_antitone.measurable.comp (M.measurable_incomeProc t))) _)).trans_lt ?_
    rw [lintegral_const_mul _ hm2]
    exact ENNReal.add_lt_top.mpr
      ⟨ha_inc ht_pos, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha_int.lintegral_lt_top⟩

private lemma CandidatePolicy.integrable_cumDiscount_mul_marginal_mul_maxWealthPath
    {M : SavingsModel Z N E} (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    (c : M.CandidatePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.marginal (M.inducedConsumption c.toFeasiblePolicy s₀ t ω)).toReal *
      M.maxWealthPath s₀.1.1 t ω) (M.pathLaw s₀.2.1 s₀.2.2) := by
  have hw₀ := M.nonneg_of_mem_wealthDomain s₀.1.2
  refine ⟨((M.measurable_discMargC c.toFeasiblePolicy s₀ t).mul
    (M.measurable_maxWealthPath s₀.1.1 t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg
    (M.cumDiscount_nonneg t ω) ENNReal.toReal_nonneg) (M.maxWealthPath_nonneg hw₀ t ω))]
  exact c.lintegral_cumDiscount_marginal_mul_lt_top hfin s₀ t
    (M.measurable_maxWealthPath s₀.1.1 t) (M.maxWealthPath_nonneg hw₀ t) s₀.1.1
    (fun ht0 ω ↦ by subst ht0; simp)
    (M.integrable_cumDiscount_mul_maxWealthPath_of_expected hfin hunif hw₀ s₀.2.1 s₀.2.2 t)
    (fun ht ↦ M.lintegral_cumDiscount_mul_maxWealthPath_mul_marginal_income_lt_top
      hfin hunif hw₀ s₀.2.1 s₀.2.2 ht)

private lemma CandidatePolicy.integrable_cumDiscount_mul_eval {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    (c : M.CandidatePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    Integrable (fun ω ↦ M.cumDiscount t ω *
      (M.u.eval (M.inducedConsumption c.toFeasiblePolicy s₀ t ω)).toReal)
      (M.pathLaw s₀.2.1 s₀.2.2) := by
  let μ := M.pathLaw s₀.2.1 s₀.2.2
  have hm_d_int : Integrable (M.cumDiscount t) μ :=
    (M.integrable_discountReturnProd_of_expected hfin 0 t s₀.2.1 s₀.2.2).congr
      (ae_of_all _ fun ω ↦ by simp [discountReturnProd_def])
  have hm_dm_int : Integrable (M.discMargC c.toFeasiblePolicy s₀ t) μ :=
    ⟨(M.measurable_discMargC c.toFeasiblePolicy s₀ t).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ mul_nonneg (M.cumDiscount_nonneg t ω)
        ENNReal.toReal_nonneg)).mpr (by
        simpa only [mul_one] using c.lintegral_cumDiscount_marginal_mul_lt_top hfin s₀ t
          measurable_const (fun _ ↦ zero_le_one) 1 (fun _ _ ↦ le_rfl)
          (hm_d_int.congr (ae_of_all _ fun ω ↦ (mul_one _).symm)) (fun ht ↦ by
            obtain ⟨C₀, hC₀_lt, hC₀⟩ :=
              M.lintegral_cumDiscount_mul_marginal_income_le_of_expected hfin
            simpa only [mul_one] using (hC₀ s₀.2.1 s₀.2.2 t ht).trans_lt
              (ENNReal.mul_lt_top hC₀_lt ENNReal.ofReal_lt_top)))⟩
  refine (((hm_d_int.const_mul |M.u 1|).add ((M.integrable_cumDiscount_mul_maxWealthPath_of_expected
    hfin hunif (M.nonneg_of_mem_wealthDomain s₀.1.2) s₀.2.1 s₀.2.2 t).const_mul
    (deriv M.u 1))).add hm_dm_int).mono' ((M.measurable_cumDiscount t).mul
      (measurable_ereal_toReal.comp (M.measurable_eval_utility.comp
        (M.measurable_inducedConsumption c.toFeasiblePolicy s₀ t))) |>.aestronglyMeasurable)
    ((M.ae_pos_imp_of_hpos c.toFeasiblePolicy s₀
      (c.ae_consumption_pos_of_marginalAtZero_eq_top hfin · s₀) t).mono fun ω hω ↦ ?_)
  have hd := M.cumDiscount_nonneg t ω
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]; dsimp only [Pi.add_apply]
  have hbound : |(M.u.eval (M.inducedConsumption c.toFeasiblePolicy s₀ t ω)).toReal| ≤
      |M.u 1| + deriv M.u 1 * M.maxWealthPath s₀.1.1 t ω + M.margC c.toFeasiblePolicy s₀ t ω := by
    nlinarith [utility_abs_eval_toReal_le M.u
        (M.inducedConsumption_nonneg c.toFeasiblePolicy s₀ t ω) hω,
      (M.inducedConsumption_le_inducedWealth c.toFeasiblePolicy s₀ t ω).trans
        (M.inducedWealth_le_maxWealthPath c.toFeasiblePolicy s₀ t ω), M.u.deriv_pos zero_lt_one]
  exact (mul_le_mul_of_nonneg_left hbound hd).trans_eq (by dsimp only [discMargC]; ring)

/-- **Proposition 2.2 (general utility)** under `ExpectedMonotoneAssump`: every `c ∈ 𝒞`
satisfying `M.UnclampedEulerCondition c` is optimal. -/
theorem isOptimalPolicy_of_candidate_unclampedEuler_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) {c : M.CandidatePolicy} (heul : M.UnclampedEulerCondition c) :
    M.IsOptimalPolicy c.toFeasiblePolicy :=
  M.isOptimalPolicy_of_unclampedEuler_of_transversality (c := c.toFeasiblePolicy) heul
    (c.transversalityCondition_of_expected hfin hunif)
    (c.ae_consumption_pos_of_marginalAtZero_eq_top hfin)
    (c.integrable_cumDiscount_mul_eval hfin hunif)
    (c.integrable_cumDiscount_mul_marginal_mul_maxWealthPath hfin hunif)

/-- **Proposition 2.2 (general utility)**: every `c ∈ 𝒞` satisfying `M.UnclampedEulerCondition c`
is an optimal policy under Assumptions 2 and 3. -/
theorem isOptimalPolicy_of_candidate_unclampedEuler (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {c : M.CandidatePolicy} (heul : M.UnclampedEulerCondition c) :
    M.IsOptimalPolicy c.toFeasiblePolicy :=
  M.isOptimalPolicy_of_candidate_unclampedEuler_of_expected hfin.toExpectedMonotoneAssump hunif heul

/-- **Proposition 2.2 (unbounded marginal utility at zero)** under `ExpectedMonotoneAssump`. -/
theorem isOptimalPolicy_of_candidate_euler_of_marginalAtZero_eq_top_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    (htop : M.u.marginalAtZero = ⊤) {c : M.CandidatePolicy} (heul : M.EulerCondition c) :
    M.IsOptimalPolicy c.toFeasiblePolicy :=
  M.isOptimalPolicy_of_candidate_unclampedEuler_of_expected hfin hunif
    (heul.toUnclampedEulerCondition_of_marginalAtZero_eq_top htop)

/-- **Proposition 2.2 (unbounded marginal utility at zero)** under Assumptions 2 and 3. -/
theorem isOptimalPolicy_of_candidate_euler_of_marginalAtZero_eq_top
    (hfin : M.FiniteExpectationAssump) (hunif : M.UniformSpectralAssump)
    (htop : M.u.marginalAtZero = ⊤) {c : M.CandidatePolicy} (heul : M.EulerCondition c) :
    M.IsOptimalPolicy c.toFeasiblePolicy :=
  M.isOptimalPolicy_of_candidate_euler_of_marginalAtZero_eq_top_of_expected
    hfin.toExpectedMonotoneAssump hunif htop heul

/-! ## 5. Theorem 2.1(2): Optimality and Uniqueness of `c*` -/

/-- **Theorem 2.1(2)** (`ExpectedMonotoneAssump`): `c*` is optimal under
`UnclampedEulerCondition`. -/
theorem optimalPolicy_isOptimalPolicy_of_unclampedEuler_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    (heul : M.UnclampedEulerCondition (M.optimalPolicyOfExpected hfin hunif)) :
    M.IsOptimalPolicy (M.optimalPolicyOfExpected hfin hunif).toFeasiblePolicy :=
  M.isOptimalPolicy_of_candidate_unclampedEuler_of_expected hfin hunif heul

/-- **Theorem 2.1(2)**: `c*` is optimal whenever it satisfies `UnclampedEulerCondition`. -/
theorem optimalPolicy_isOptimalPolicy_of_unclampedEuler (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump)
    (heul : M.UnclampedEulerCondition (M.optimalPolicy hfin hunif)) :
    M.IsOptimalPolicy (M.optimalPolicy hfin hunif).toFeasiblePolicy :=
  M.optimalPolicy_isOptimalPolicy_of_unclampedEuler_of_expected hfin.toExpectedMonotoneAssump
    hunif heul

/-- **Theorem 2.1(2) (unbounded marginal utility at zero)** under `ExpectedMonotoneAssump`. -/
theorem optimalPolicy_isOptimalPolicy_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (htop : M.u.marginalAtZero = ⊤) :
    M.IsOptimalPolicy (M.optimalPolicyOfExpected hfin hunif).toFeasiblePolicy :=
  M.isOptimalPolicy_of_candidate_euler_of_marginalAtZero_eq_top_of_expected hfin hunif htop
    (M.optimalPolicy_euler_of_expected hfin hunif)

/-- **Theorem 2.1(2) (`u'_+(0) = ∞`)**: `c*` is an optimal policy under Assumptions 1–3. -/
theorem optimalPolicy_isOptimalPolicy (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (htop : M.u.marginalAtZero = ⊤) :
    M.IsOptimalPolicy (M.optimalPolicy hfin hunif).toFeasiblePolicy :=
  M.optimalPolicy_isOptimalPolicy_of_expected hfin.toExpectedMonotoneAssump hunif htop

private lemma CandidatePolicy.exists_finiteHorizonUtility_coe {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    (c : M.CandidatePolicy) (s₀ : M.StateSpace) (L : ℕ) :
    ∃ r : ℝ, M.finiteHorizonUtility c.toFeasiblePolicy s₀ L = (r : EReal) := by
  let Sc := fun ω ↦ ∑ t ∈ Finset.range (L + 1),
    M.cumDiscount t ω * (M.u.eval (M.inducedConsumption c.toFeasiblePolicy s₀ t ω)).toReal
  have hall := (ae_ball_iff (Finset.range (L + 1)).countable_toSet).mpr fun t _ ↦
    M.ae_eval_finite_of_hpos c.toFeasiblePolicy s₀
      (c.ae_consumption_pos_of_marginalAtZero_eq_top hfin · s₀) t
  refine ⟨∫ ω, Sc ω ∂(M.pathLaw s₀.2.1 s₀.2.2), M.finiteHorizonUtility_eq_integral_of_ae
    (integrable_finsetSum _ fun t _ ↦ c.integrable_cumDiscount_mul_eval hfin hunif s₀ t)
    (hall.mono fun ω hω ↦ ?_)⟩
  simp only [Sc, ereal_coe_finset_sum]
  exact Finset.sum_congr rfl fun t ht ↦ by
    conv_lhs => rw [← EReal.coe_toReal (hω t ht).2 (hω t ht).1, ← EReal.coe_mul]

/-- **Theorem 2.1(2) (uniqueness in `FeasiblePolicy`)** under `ExpectedMonotoneAssump`. -/
theorem unique_isOptimalPolicy_of_unclampedEuler_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump)
    (heul : M.UnclampedEulerCondition (M.optimalPolicyOfExpected hfin hunif))
    {c : M.FeasiblePolicy} (hopt : M.IsOptimalPolicy c) :
    c = (M.optimalPolicyOfExpected hfin hunif).toFeasiblePolicy := by
  let cStar := M.optimalPolicyOfExpected hfin hunif; by_contra hne
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : M.StateSpace, c s₀ ≠ cStar s₀ :=
    not_forall.mp fun hall ↦ hne (FeasiblePolicy.ext (M := M) hall)
  let μ := M.pathLaw s₀.2.1 s₀.2.2; let _ := M.instIsProbabilityMeasurePathLaw s₀.2.1 s₀.2.2
  have hov := hopt cStar.toFeasiblePolicy s₀
  have h0 : ∀ᵐ ω ∂μ, M.inducedConsumption c s₀ 0 ω = c s₀ ∧
      M.inducedConsumption cStar.toFeasiblePolicy s₀ 0 ω = cStar s₀ :=
    (M.ae_stateProc_beliefProc_zero s₀.2.1 s₀.2.2).mono fun ω ⟨hz, hθ⟩ ↦ by
      simp only [inducedConsumption_def, inducedWealth_zero, hz, hθ,
        M.evalPolicyAt_of_mem _ s₀.1.2]; exact ⟨trivial, rfl⟩
  have hVcStar_fin := cStar.exists_finiteHorizonUtility_coe hfin hunif s₀
  by_cases hbot : M.u.eval (c s₀) = ⊥
  · have hdiff_top : (fun L ↦ M.finiteHorizonUtility cStar.toFeasiblePolicy s₀ L -
        M.finiteHorizonUtility c s₀ L) = fun _ ↦ ⊤ := funext fun L ↦ by
      obtain ⟨r, hr⟩ := hVcStar_fin L
      have hneg : (∫⁻ ω, erealNegPart (∑ t ∈ Finset.range (L + 1),
          ((M.cumDiscount t ω : ℝ) : EReal) *
            M.u.eval (M.inducedConsumption c s₀ t ω)) ∂μ) = ⊤ :=
        (lintegral_congr_ae (g := fun _ ↦ (⊤ : ℝ≥0∞)) (h0.mono fun ω ⟨hω, _⟩ ↦ by
          dsimp only; rw [Finset.sum_range_succ', M.cumDiscount_zero, EReal.coe_one, one_mul,
            hω, hbot, EReal.add_bot, erealNegPart_bot])).trans (by simp)
      have hVc_bot : M.finiteHorizonUtility c s₀ L = ⊥ := by
        rw [finiteHorizonUtility_def]; dsimp only; rw [hneg]; simp
      rw [hr, hVc_bot]; simp
    rw [hdiff_top, limsup_const] at hov
    exact (lt_irrefl (0 : EReal)) (hov.trans_lt' EReal.zero_lt_top)
  · have htop_u := utility_eval_ne_top M.u (c.nonneg s₀)
    have hbot_star : M.u.eval (cStar s₀) ≠ ⊥ := by
      rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
      · simp [M.u.eval_of_pos (cStar.pos_of_marginalAtZero_eq_top htop s₀)]
      · rcases eq_or_lt_of_le (cStar.nonneg s₀) with h0s | hpos
        exacts [h0s ▸ M.u.eval_zero.symm ▸ M.u.atZero_ne_bot_of_marginalAtZero_lt_top hlt,
          by simp [M.u.eval_of_pos hpos]]
    have htop_star := utility_eval_ne_top M.u (cStar.nonneg s₀)
    let δ := (M.u.eval (cStar s₀)).toReal + (M.u.marginal (cStar s₀)).toReal * (c s₀ - cStar s₀) -
      (M.u.eval (c s₀)).toReal
    have hlt_u := utility_eval_lt_eval_add_marginal_mul_of_ne M.u (cStar.nonneg s₀) (c.nonneg s₀)
      (fun htop ↦ cStar.pos_of_marginalAtZero_eq_top htop s₀) hs₀
    rw [← EReal.coe_toReal htop_u hbot, ← EReal.coe_toReal htop_star hbot_star, ← EReal.coe_add,
      EReal.coe_lt_coe_iff] at hlt_u
    have hδ_pos : 0 < δ := sub_pos.mpr hlt_u
    have hδ_ae : ∀ᵐ ω ∂μ, M.u.eval (M.inducedConsumption c s₀ 0 ω) ≤
        M.u.eval (M.inducedConsumption cStar.toFeasiblePolicy s₀ 0 ω) + (((M.u.marginal
          (M.inducedConsumption cStar.toFeasiblePolicy s₀ 0 ω)).toReal * (M.inducedConsumption c
            s₀ 0 ω - M.inducedConsumption cStar.toFeasiblePolicy s₀ 0 ω) - δ : ℝ) : EReal) :=
      h0.mono fun ω ⟨h1, h2⟩ ↦ by
        rw [h1, h2, ← EReal.coe_toReal htop_u hbot, ← EReal.coe_toReal htop_star hbot_star,
          ← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [δ]; linarith
    have hint_dom : ∀ c' : M.FeasiblePolicy, ∀ t, Integrable (fun ω ↦ M.cumDiscount t ω *
        (M.u.marginal (M.inducedConsumption cStar.toFeasiblePolicy s₀ t ω)).toReal *
        M.inducedWealth c' s₀ t ω) μ := fun c' t ↦ M.integrable_inducedWealth_of_maxWealthPath
      (cStar.integrable_cumDiscount_mul_marginal_mul_maxWealthPath hfin hunif s₀) t
    have hev : ∀ᶠ L in atTop, ((δ / 2 : ℝ) : EReal) ≤
        M.finiteHorizonUtility cStar.toFeasiblePolicy s₀ L - M.finiteHorizonUtility c s₀ L :=
      Eventually.mono ((M.tendsto_real_boundary_zero_of_tvc
        (cStar.transversalityCondition_of_expected hfin hunif) s₀
        (cStar.ae_consumption_pos_of_marginalAtZero_eq_top hfin · s₀)
        (hint_dom cStar.toFeasiblePolicy)) (gt_mem_nhds (half_pos hδ_pos))) fun L hL ↦ by
        have hsub := M.finiteHorizonUtility_sub_le_boundary (c := cStar.toFeasiblePolicy) heul
          (cStar.ae_consumption_pos_of_marginalAtZero_eq_top hfin · s₀)
          (cStar.integrable_cumDiscount_mul_eval hfin hunif s₀)
          (hint_dom cStar.toFeasiblePolicy) (hint_dom c) L hδ_ae
        obtain ⟨rStar, hrStar⟩ := hVcStar_fin L
        cases hV : M.finiteHorizonUtility c s₀ L using EReal.rec with
        | bot => rw [hrStar]; simp
        | top =>
          rw [hV, hrStar, EReal.top_sub_coe] at hsub; exact absurd hsub (EReal.coe_lt_top _).not_ge
        | coe r => rw [hV] at hsub; rw [hrStar, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub ⊢
                   simp only [Set.mem_ofPred_eq] at hL; linarith
    exact (EReal.coe_pos.mpr (half_pos hδ_pos)).not_ge
      ((le_limsup_of_frequently_le hev.frequently).trans hov)

/-- **Theorem 2.1(2) (uniqueness in `FeasiblePolicy`)** under `UnclampedEulerCondition`. -/
theorem unique_isOptimalPolicy_of_unclampedEuler (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump)
    (heul : M.UnclampedEulerCondition (M.optimalPolicy hfin hunif))
    {c : M.FeasiblePolicy} (hopt : M.IsOptimalPolicy c) :
    c = (M.optimalPolicy hfin hunif).toFeasiblePolicy :=
  M.unique_isOptimalPolicy_of_unclampedEuler_of_expected hfin.toExpectedMonotoneAssump
    hunif heul hopt

/-- **Theorem 2.1(2) (uniqueness in `FeasiblePolicy`)** under `ExpectedMonotoneAssump`. -/
theorem unique_isOptimalPolicy_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (htop : M.u.marginalAtZero = ⊤)
    {c : M.FeasiblePolicy} (hopt : M.IsOptimalPolicy c) :
    c = (M.optimalPolicyOfExpected hfin hunif).toFeasiblePolicy :=
  M.unique_isOptimalPolicy_of_unclampedEuler_of_expected hfin hunif
    ((M.optimalPolicy_euler_of_expected hfin
      hunif).toUnclampedEulerCondition_of_marginalAtZero_eq_top htop) hopt

/-- **Theorem 2.1(2) (uniqueness in `FeasiblePolicy`)** when `u'_+(0) = ∞`. -/
theorem unique_isOptimalPolicy (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (htop : M.u.marginalAtZero = ⊤)
    {c : M.FeasiblePolicy} (hopt : M.IsOptimalPolicy c) :
    c = (M.optimalPolicy hfin hunif).toFeasiblePolicy :=
  M.unique_isOptimalPolicy_of_expected hfin.toExpectedMonotoneAssump hunif htop hopt

/-- **Theorem 2.1(2) (uniqueness in `𝒞`)** (`UnclampedEulerCondition`, `ExpectedMonotoneAssump`). -/
theorem unique_optimal_candidatePolicy_of_unclampedEuler_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump)
    (heul : M.UnclampedEulerCondition (M.optimalPolicyOfExpected hfin hunif))
    {c : M.CandidatePolicy} (hopt : M.IsOptimalPolicy c.toFeasiblePolicy) :
    c = M.optimalPolicyOfExpected hfin hunif := by
  ext s; exact congrArg (fun f : M.FeasiblePolicy ↦ f s)
    (M.unique_isOptimalPolicy_of_unclampedEuler_of_expected hfin hunif heul hopt)

/-- **Theorem 2.1(2) (uniqueness in `𝒞`)** under `UnclampedEulerCondition`. -/
theorem unique_optimal_candidatePolicy_of_unclampedEuler (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump)
    (heul : M.UnclampedEulerCondition (M.optimalPolicy hfin hunif))
    {c : M.CandidatePolicy} (hopt : M.IsOptimalPolicy c.toFeasiblePolicy) :
    c = M.optimalPolicy hfin hunif :=
  M.unique_optimal_candidatePolicy_of_unclampedEuler_of_expected
    hfin.toExpectedMonotoneAssump hunif heul hopt

/-- **Theorem 2.1(2) (uniqueness in `𝒞`)** under `ExpectedMonotoneAssump`. -/
theorem unique_optimal_candidatePolicy_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (htop : M.u.marginalAtZero = ⊤)
    {c : M.CandidatePolicy} (hopt : M.IsOptimalPolicy c.toFeasiblePolicy) :
    c = M.optimalPolicyOfExpected hfin hunif := by
  ext s; exact congrArg (fun f : M.FeasiblePolicy ↦ f s)
    (M.unique_isOptimalPolicy_of_expected hfin hunif htop hopt)

/-- **Theorem 2.1(2) (uniqueness in `𝒞`)** when `u'_+(0) = ∞`. -/
theorem unique_optimal_candidatePolicy (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (htop : M.u.marginalAtZero = ⊤)
    {c : M.CandidatePolicy} (hopt : M.IsOptimalPolicy c.toFeasiblePolicy) :
    c = M.optimalPolicy hfin hunif :=
  M.unique_optimal_candidatePolicy_of_expected hfin.toExpectedMonotoneAssump hunif htop hopt

end SavingsModel

/-! ## 6. Concrete Non-Vacuity Checks on the Calibrated Economy -/

/-- Joint non-vacuity check: `calibratedBayesianModel` admits an optimal policy `c* ∈ 𝒞`. -/
theorem calibratedBayesianModel_optimalPolicy_isOptimalPolicy :
    calibratedBayesianModel.IsOptimalPolicy (calibratedBayesianModel.optimalPolicy
      calibratedBayesianModel_finiteExpectationAssump
      calibratedBayesianModel_uniformSpectralAssump).toFeasiblePolicy :=
  calibratedBayesianModel.optimalPolicy_isOptimalPolicy
    calibratedBayesianModel_finiteExpectationAssump calibratedBayesianModel_uniformSpectralAssump
    (calibratedBayesianModel_u ▸ crraUtility_marginalAtZero zero_lt_two)

/-- Strict positivity `0 < c*(s)` on the calibrated Bayesian economy. -/
theorem calibratedBayesianModel_optimalPolicy_pos (s : calibratedBayesianModel.StateSpace) :
    0 < calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
      calibratedBayesianModel_uniformSpectralAssump s :=
  SavingsModel.CandidatePolicy.pos_of_marginalAtZero_eq_top _
    (calibratedBayesianModel_u ▸ crraUtility_marginalAtZero zero_lt_two) s

/-- Uniqueness of the optimal policy in `𝒞` on `calibratedBayesianModel`. -/
theorem calibratedBayesianModel_unique_optimal_candidatePolicy
    {c : calibratedBayesianModel.CandidatePolicy}
    (hopt : calibratedBayesianModel.IsOptimalPolicy c.toFeasiblePolicy) :
    c = calibratedBayesianModel.optimalPolicy calibratedBayesianModel_finiteExpectationAssump
      calibratedBayesianModel_uniformSpectralAssump :=
  calibratedBayesianModel.unique_optimal_candidatePolicy
    calibratedBayesianModel_finiteExpectationAssump calibratedBayesianModel_uniformSpectralAssump
    (calibratedBayesianModel_u ▸ crraUtility_marginalAtZero zero_lt_two) hopt

/-- Non-vacuity check: continuous `calibratedContinuousBayesianModel` admits `c* ∈ 𝒞`. -/
theorem calibratedContinuousBayesianModel_optimalPolicy_isOptimalPolicy :
    calibratedContinuousBayesianModel.IsOptimalPolicy
      (calibratedContinuousBayesianModel.optimalPolicyOfExpected
        calibratedContinuousBayesianModel_expectedMonotoneAssump
        calibratedContinuousBayesianModel_uniformSpectralAssump).toFeasiblePolicy :=
  calibratedContinuousBayesianModel.optimalPolicy_isOptimalPolicy_of_expected
    calibratedContinuousBayesianModel_expectedMonotoneAssump
    calibratedContinuousBayesianModel_uniformSpectralAssump
    (calibratedContinuousBayesianModel_u ▸ crraUtility_marginalAtZero zero_lt_two)

/-- Strict positivity `0 < c*(s)` on `calibratedContinuousBayesianModel`. -/
theorem calibratedContinuousBayesianModel_optimalPolicy_pos
    (s : calibratedContinuousBayesianModel.StateSpace) :
    0 < calibratedContinuousBayesianModel.optimalPolicyOfExpected
      calibratedContinuousBayesianModel_expectedMonotoneAssump
      calibratedContinuousBayesianModel_uniformSpectralAssump s :=
  SavingsModel.CandidatePolicy.pos_of_marginalAtZero_eq_top _
    (calibratedContinuousBayesianModel_u ▸ crraUtility_marginalAtZero zero_lt_two) s

/-- Uniqueness of the optimal policy in `𝒞` on `calibratedContinuousBayesianModel`. -/
theorem calibratedContinuousBayesianModel_unique_optimal_candidatePolicy
    {c : calibratedContinuousBayesianModel.CandidatePolicy}
    (hopt : calibratedContinuousBayesianModel.IsOptimalPolicy c.toFeasiblePolicy) :
    c = calibratedContinuousBayesianModel.optimalPolicyOfExpected
      calibratedContinuousBayesianModel_expectedMonotoneAssump
      calibratedContinuousBayesianModel_uniformSpectralAssump :=
  calibratedContinuousBayesianModel.unique_optimal_candidatePolicy_of_expected
    calibratedContinuousBayesianModel_expectedMonotoneAssump
    calibratedContinuousBayesianModel_uniformSpectralAssump
    (calibratedContinuousBayesianModel_u ▸ crraUtility_marginalAtZero zero_lt_two) hopt

end Papers.arxiv_2603_08663
end
