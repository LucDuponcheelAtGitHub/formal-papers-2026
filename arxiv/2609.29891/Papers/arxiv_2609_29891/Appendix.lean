module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.TreePoincare
public import Papers.arxiv_2609_29891.LogSobolev

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Appendix: Straight-Line Tree-Weight Failure and Path Transition Kernel

This module formalizes the Appendix of Jens Scholten, *Long Time Behaviour of the Two-Component
Becker--Döring System*, `arXiv:2609.29891v2` (`appendix.tex`, `remarks/straightLineIsNotGood.tex`,
`remarks/eresContinuous.tex`), under standard Lean axioms:
* `linearEdgeRate`, `hasDerivAt_linearEdgeRate`, `linearEdgeDeriv_formula`,
  `linearEdgeRate_sign_change_of_crit`, `concaveCounterexamplePhi`,
  `exists_concave_linearEdgeRate_gt_one`, `continuousCanonicalEdge`,
  `continuousCanonicalEdge_solves`, `continuousCanonicalEdge_mem_Icc_of_concave`.
* `linearTreeEdge`, `eer_linearTreeEdge`, `ees_linearTreeEdge`, `omegaTri`, `omegaTri_properties`,
  `gibbsExpQ`, `straightLineIsNotGood`, `exists_concave_straightLine_blowup`.
* `pathVisitProb`, `treeExpect_pathVertexSum_eq_sum_pathVisitProb`, `pathVisitProb_eq_zero_of_gt`,
  `pathVisitProb_self`, `pathVisitProb_backward_step`, `pathVisitProb_forward_step`,
  `sum_omegaEq_pathVisitProb`, `pathVisitProb_adjoint_identity`.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Continuous Straight-Line Growth Rate and Concave Counterexample -/

/-- Continuous straight-line growth rate $H(\xi)$ associated with $e(\xi) = \xi$. -/
@[expose]
noncomputable def linearEdgeRate (Φ : ℝ → ℝ) (z w ξ : ℝ) : ℝ :=
  ξ * Real.exp (bindingEnergy Φ z w ξ + (1 - ξ) * deriv (bindingEnergy Φ z w) ξ) +
    (1 - ξ) * Real.exp (bindingEnergy Φ z w ξ - ξ * deriv (bindingEnergy Φ z w) ξ)
lemma linearEdgeRate_def (Φ : ℝ → ℝ) (z w ξ : ℝ) : linearEdgeRate Φ z w ξ =
    ξ * Real.exp (bindingEnergy Φ z w ξ + (1 - ξ) * deriv (bindingEnergy Φ z w) ξ) +
      (1 - ξ) * Real.exp (bindingEnergy Φ z w ξ - ξ * deriv (bindingEnergy Φ z w) ξ) := rfl
/-- At any critical point $G'(\xi_c) = 0$, `linearEdgeRate Φ z w ξc = exp(G(ξc))`. -/
theorem linearEdgeRate_at_crit (Φ : ℝ → ℝ) (z w ξc : ℝ)
    (hcrit : deriv (bindingEnergy Φ z w) ξc = 0) :
    linearEdgeRate Φ z w ξc = Real.exp (bindingEnergy Φ z w ξc) := by
  simp only [linearEdgeRate_def, hcrit, mul_zero, add_zero, sub_zero]; ring
/-- At a critical point $\xi_c$ with $G(\xi_c) < 0$, `linearEdgeRate Φ z w ξc < 1`. -/
theorem linearEdgeRate_lt_one_of_crit (Φ : ℝ → ℝ) (z w ξc : ℝ)
    (hcrit : deriv (bindingEnergy Φ z w) ξc = 0) (hneg : bindingEnergy Φ z w ξc < 0) :
    linearEdgeRate Φ z w ξc < 1 :=
  linearEdgeRate_at_crit Φ z w ξc hcrit ▸ Real.exp_lt_one_iff.mpr hneg
private lemma hasDerivAt_one_sub_real (ξ : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ξ :=
  ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id' ξ)).congr_deriv (by ring)
private lemma hasDerivAt_bindingEnergy_of_c2 {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1))
    (z w : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (bindingEnergy Φ z w) (Real.log z - Real.log w + deriv Φ ξ) ξ := by
  have hdΦ := ((hΦ.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)).hasDerivAt
  exact (((((hasDerivAt_id' ξ).mul_const (Real.log z)).add
    ((hasDerivAt_one_sub_real ξ).mul_const (Real.log w))).add hdΦ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (bindingEnergy_apply Φ z w t).symm)).congr_deriv
      (by ring)
private lemma hasDerivAt_deriv_bindingEnergy_of_c2 {Φ : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1)) (z w : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (bindingEnergy Φ z w)) (deriv (deriv Φ) ξ) ξ := by
  have hC1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioo 0 1) := hΦ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 := ((hC1.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)).hasDerivAt
  exact (hd2.const_add (Real.log z - Real.log w)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht ↦
      (hasDerivAt_bindingEnergy_of_c2 hΦ z w ht).deriv)
/-- Exact derivative of `linearEdgeRate Φ z w` on $(0, 1)$ when $\Phi \in C^2((0, 1))$. -/
theorem hasDerivAt_linearEdgeRate {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1)) (z w : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt (linearEdgeRate Φ z w)
      (Real.exp (bindingEnergy Φ z w ξ) * (Real.exp ((1 - ξ) * deriv (bindingEnergy Φ z w) ξ) -
        Real.exp (-ξ * deriv (bindingEnergy Φ z w) ξ)) *
        (1 + ξ * (1 - ξ) * deriv (deriv Φ) ξ)) ξ := by
  let G := bindingEnergy Φ z w; have hG' := hasDerivAt_deriv_bindingEnergy_of_c2 hΦ z w hξ
  have hG : HasDerivAt G (deriv G ξ) ξ := by
    have h := hasDerivAt_bindingEnergy_of_c2 hΦ z w hξ; rwa [← h.deriv] at h
  have hA : HasDerivAt (fun t ↦ G t + (1 - t) * deriv G t) ((1 - ξ) * deriv (deriv Φ) ξ) ξ :=
    (hG.add ((hasDerivAt_one_sub_real ξ).mul hG')).congr_deriv (by ring)
  have hB : HasDerivAt (fun t ↦ G t - t * deriv G t) (-ξ * deriv (deriv Φ) ξ) ξ :=
    (hG.sub ((hasDerivAt_id' ξ).mul hG')).congr_deriv (by ring)
  refine ((((hasDerivAt_id' ξ).mul hA.exp).add
    ((hasDerivAt_one_sub_real ξ).mul hB.exp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (linearEdgeRate_def Φ z w t).symm)).congr_deriv ?_
  rw [Real.exp_add, show G ξ - ξ * deriv G ξ = G ξ + (-ξ * deriv G ξ) by ring, Real.exp_add]
  dsimp only [G]; ring
/-- Pointwise derivative formula for `linearEdgeRate Φ z w` on $(0, 1)$. -/
theorem linearEdgeDeriv_formula {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1)) (z w : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) : deriv (linearEdgeRate Φ z w) ξ =
      Real.exp (bindingEnergy Φ z w ξ) * (Real.exp ((1 - ξ) * deriv (bindingEnergy Φ z w) ξ) -
        Real.exp (-ξ * deriv (bindingEnergy Φ z w) ξ)) * (1 + ξ * (1 - ξ) * deriv (deriv Φ) ξ) :=
  (hasDerivAt_linearEdgeRate hΦ z w hξ).deriv
/-- Sign change of `H'` and strict local minimum at $\xi_c$ when $1 + \xi_c(1-\xi_c)\Phi'' < 0$. -/
theorem linearEdgeRate_sign_change_of_crit {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1))
    (z w : ℝ) {ξc : ℝ} (hξc : ξc ∈ Set.Ioo (0 : ℝ) 1) (hcrit : deriv (bindingEnergy Φ z w) ξc = 0)
    (hcurv : 1 + ξc * (1 - ξc) * deriv (deriv Φ) ξc < 0) :
    ∃ δ > 0, Set.Ioo (ξc - δ) (ξc + δ) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      (∀ ξ ∈ Set.Ioo (ξc - δ) ξc, deriv (linearEdgeRate Φ z w) ξ < 0) ∧
      (∀ ξ ∈ Set.Ioo ξc (ξc + δ), 0 < deriv (linearEdgeRate Φ z w) ξ) ∧
      (∀ ξ ∈ Set.Ioo (ξc - δ) (ξc + δ), ξ ≠ ξc →
        linearEdgeRate Φ z w ξc < linearEdgeRate Φ z w ξ) := by
  have hC1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioo 0 1) := hΦ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hCont2 := (hC1.deriv_of_isOpen (m := 0) isOpen_Ioo (by norm_num)).continuousOn
  have hd2_neg : deriv (deriv Φ) ξc < 0 := by
    by_contra hge; push Not at hge
    nlinarith [mul_nonneg (mul_nonneg hξc.1.le (sub_nonneg.mpr hξc.2.le)) hge]
  have hContAt2 := (hCont2 ξc hξc).continuousAt (isOpen_Ioo.mem_nhds hξc)
  have hContFac : ContinuousAt (fun t : ℝ ↦ 1 + t * (1 - t) * deriv (deriv Φ) t) ξc :=
    continuousAt_const.add
      ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul hContAt2)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <|
    (Filter.eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hξc)).and
      ((hContAt2.eventually (isOpen_Iio.mem_nhds hd2_neg)).and
        (hContFac.eventually (isOpen_Iio.mem_nhds hcurv)))
  have hball : ∀ t ∈ Set.Ioo (ξc - δ) (ξc + δ), dist t ξc < δ := fun t ht ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub : Set.Ioo (ξc - δ) (ξc + δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ (hδ (hball t ht)).1
  let G := bindingEnergy Φ z w
  have hξc_in : ξc ∈ Set.Ioo (ξc - δ) (ξc + δ) := ⟨by linarith, by linarith⟩
  have hG'_anti : StrictAntiOn (deriv G) (Set.Ioo (ξc - δ) (ξc + δ)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht ↦ (hasDerivAt_deriv_bindingEnergy_of_c2 hΦ z w
        (hsub ht)).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Ioo] at ht; rw [(hasDerivAt_deriv_bindingEnergy_of_c2 hΦ z w (hsub ht)).deriv]
        exact (hδ (hball t ht)).2.1
  have hleft : ∀ ξ ∈ Set.Ioo (ξc - δ) ξc, deriv (linearEdgeRate Φ z w) ξ < 0 := fun ξ hξ ↦ by
    have hξb : ξ ∈ Set.Ioo (ξc - δ) (ξc + δ) := ⟨hξ.1, by linarith [hξ.2]⟩
    obtain ⟨hξ01, _, hfac⟩ := hδ (hball ξ hξb)
    have hdG : 0 < deriv G ξ := by linarith [hG'_anti hξb hξc_in hξ.2, hcrit]
    rw [linearEdgeDeriv_formula hΦ z w hξ01]; exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _)
      (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [hξ01.1, hξ01.2])))) hfac
  have hright : ∀ ξ ∈ Set.Ioo ξc (ξc + δ), 0 < deriv (linearEdgeRate Φ z w) ξ := fun ξ hξ ↦ by
    have hξb : ξ ∈ Set.Ioo (ξc - δ) (ξc + δ) := ⟨by linarith [hξ.1], hξ.2⟩
    obtain ⟨hξ01, _, hfac⟩ := hδ (hball ξ hξb)
    have hdG : deriv G ξ < 0 := by linarith [hG'_anti hξc_in hξb hξ.1, hcrit]
    rw [linearEdgeDeriv_formula hΦ z w hξ01]; exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (Real.exp_pos _)
        (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith [hξ01.1, hξ01.2])))) hfac
  refine ⟨δ, hδ_pos, hsub, hleft, hright, fun ξ hξ hne ↦ ?_⟩
  have hContH : ContinuousOn (linearEdgeRate Φ z w) (Set.Ioo (ξc - δ) (ξc + δ)) := fun t ht ↦
    (hasDerivAt_linearEdgeRate hΦ z w (hsub ht)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (hContH.mono fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hξc_in.2⟩)
      (fun t ht ↦ hleft t (by simpa [interior_Ioc] using ht)) ⟨hξ.1, hlt.le⟩ ⟨by linarith, le_rfl⟩
      hlt
  · exact strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (hContH.mono fun t ht ↦ ⟨lt_of_lt_of_le hξc_in.1 ht.1, ht.2⟩)
      (fun t ht ↦ hright t (by simpa [interior_Ico] using ht)) ⟨le_rfl, by linarith⟩ ⟨hgt.le, hξ.2⟩
      hgt
/-- Smooth strictly concave potential $-1 - \xi\ln\xi - (1-\xi)\ln(1-\xi) - 100(\xi - 1/2)^2$. -/
@[expose]
noncomputable def concaveCounterexamplePhi (ξ : ℝ) : ℝ :=
  -1 - ξ * Real.log ξ - (1 - ξ) * Real.log (1 - ξ) - 100 * (ξ - 1 / 2) ^ 2
lemma concaveCounterexamplePhi_def (ξ : ℝ) : concaveCounterexamplePhi ξ =
    -1 - ξ * Real.log ξ - (1 - ξ) * Real.log (1 - ξ) - 100 * (ξ - 1 / 2) ^ 2 := rfl
private lemma hasDerivAt_concaveCounterexamplePhi {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt concaveCounterexamplePhi (Real.log (1 - ξ) - Real.log ξ - 200 * (ξ - 1 / 2)) ξ := by
  have h2 := HasDerivAt.comp ξ (Real.hasDerivAt_mul_log (sub_pos.mpr hξ.2).ne')
    (hasDerivAt_one_sub_real ξ)
  have h3 : HasDerivAt (fun t : ℝ ↦ 100 * (t - 1 / 2) ^ 2) (200 * (ξ - 1 / 2)) ξ :=
    ((((hasDerivAt_id' ξ).sub_const (1 / 2 : ℝ)).pow 2).const_mul (100 : ℝ)).congr_deriv (by ring)
  exact (((((hasDerivAt_const ξ (-1 : ℝ)).sub (Real.hasDerivAt_mul_log hξ.1.ne')).sub h2).sub
    h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      (concaveCounterexamplePhi_def t).symm)).congr_deriv (by ring)
private lemma deriv2_concaveCounterexamplePhi {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv concaveCounterexamplePhi) ξ = -1 / (1 - ξ) - 1 / ξ - 200 := by
  have hev : deriv concaveCounterexamplePhi =ᶠ[nhds ξ]
      fun t ↦ Real.log (1 - t) - Real.log t - 200 * (t - 1 / 2) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht ↦
      (hasDerivAt_concaveCounterexamplePhi ht).deriv
  have h1s : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) - Real.log t - 200 * (t - 1 / 2))
      (-1 / (1 - ξ) - 1 / ξ - 200) ξ :=
    (((hasDerivAt_one_sub_real ξ).log h1s.ne').sub (Real.hasDerivAt_log hξ.1.ne') |>.sub
      (((hasDerivAt_id' ξ).sub_const (1 / 2 : ℝ)).const_mul (200 : ℝ))).congr_deriv
        (by field_simp [h1s.ne', hξ.1.ne'])
  rw [hev.deriv_eq, hd.deriv]
/-- `concaveCounterexamplePhi` at $z = w = 1$ has $G < 0$ on $[0, 1]$, $H(1/2) < 1$, and
$H \ge 11$ on $[3/5, 7/10]$. -/
theorem exists_concave_linearEdgeRate_gt_one :
    let Φ := concaveCounterexamplePhi
    ContDiffOn ℝ 2 Φ (Set.Ioo 0 1) ∧ ContinuousOn Φ (Set.Icc 0 1) ∧
    StrictConcaveOn ℝ (Set.Icc 0 1) Φ ∧
    (∀ ξ ∈ Set.Ioo (0 : ℝ) 1, (1 - ξ) * deriv (deriv Φ) ξ ≤ -1 ∧ ξ * deriv (deriv Φ) ξ ≤ -1) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, bindingEnergy Φ 1 1 ξ < 0) ∧
    deriv (bindingEnergy Φ 1 1) (1 / 2) = 0 ∧ linearEdgeRate Φ 1 1 (1 / 2) < 1 ∧
    (∀ ξ ∈ Set.Icc (3 / 5 : ℝ) (7 / 10), 11 ≤ linearEdgeRate Φ 1 1 ξ) := by
  intro Φ; have hbind_eq : bindingEnergy Φ 1 1 = Φ := funext fun ξ ↦ by simp [bindingEnergy_apply]
  have hCont : Continuous Φ :=
    (((continuous_const.sub Real.continuous_mul_log).sub
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))
  have hl1 : ContDiffOn ℝ 2 Real.log (Set.Ioo 0 1) := contDiffOn_id.log fun _ hx ↦ hx.1.ne'
  have hl2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.log (1 - x)) (Set.Ioo 0 1) :=
    (contDiffOn_const.sub contDiffOn_id).log fun _ hx ↦ (sub_pos.mpr hx.2).ne'
  have hC2 : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1) :=
    (((contDiffOn_const.sub (contDiffOn_id.mul hl1)).sub
      ((contDiffOn_const.sub contDiffOn_id).mul hl2)).sub
      (contDiffOn_const.mul ((contDiffOn_id.sub contDiffOn_const).pow 2)))
  have hConcBnd : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      (1 - ξ) * deriv (deriv Φ) ξ ≤ -1 ∧ ξ * deriv (deriv Φ) ξ ≤ -1 := fun ξ hξ ↦ by
    have h1s : 0 < 1 - ξ := sub_pos.mpr hξ.2; rw [deriv2_concaveCounterexamplePhi hξ,
      show (1 - ξ) * (-1 / (1 - ξ) - 1 / ξ - 200) = -1 - (1 - ξ) / ξ - 200 * (1 - ξ) by
        field_simp [h1s.ne', hξ.1.ne'],
      show ξ * (-1 / (1 - ξ) - 1 / ξ - 200) = -1 - ξ / (1 - ξ) - 200 * ξ by
        field_simp [h1s.ne', hξ.1.ne']; ring]
    exact ⟨by linarith [div_pos h1s hξ.1, h1s], by linarith [div_pos hξ.1 h1s, hξ.1]⟩
  have hStrictConc : StrictConcaveOn ℝ (Set.Icc 0 1) Φ := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hCont.continuousOn fun ξ hξ ↦ ?_
    rw [interior_Icc] at hξ; have h1s : 0 < 1 - ξ := sub_pos.mpr hξ.2; change deriv (deriv Φ) ξ < 0
    rw [deriv2_concaveCounterexamplePhi hξ,
      show (-1 : ℝ) / (1 - ξ) - 1 / ξ - 200 = -(1 / (1 - ξ)) - 1 / ξ - 200 by ring]
    linarith [one_div_pos.mpr h1s, one_div_pos.mpr hξ.1]
  have hG_neg : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, bindingEnergy Φ 1 1 ξ < 0 := fun ξ hξ ↦ by
    rw [hbind_eq]; rcases eq_or_lt_of_le hξ.1 with rfl | hgt
    · norm_num [Φ, concaveCounterexamplePhi_def]
    · rcases eq_or_lt_of_le hξ.2 with rfl | hlt
      · norm_num [Φ, concaveCounterexamplePhi_def]
      · have h1s : 0 < 1 - ξ := sub_pos.mpr hlt
        have hj1 := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hgt)) hgt.le
        have hj2 := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) h1s)) h1s.le
        rw [Real.log_div (by norm_num) hgt.ne'] at hj1
        rw [Real.log_div (by norm_num) h1s.ne'] at hj2
        have hr1 : ξ * (1 / 2 / ξ - 1) = 1 / 2 - ξ := by field_simp [hgt.ne']
        have hr2 : (1 - ξ) * (1 / 2 / (1 - ξ) - 1) = 1 / 2 - (1 - ξ) := by field_simp [h1s.ne']
        have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        have hsq : 0 ≤ 100 * (ξ - 1 / 2) ^ 2 := by positivity
        change -1 - ξ * Real.log ξ - (1 - ξ) * Real.log (1 - ξ) - 100 * (ξ - 1 / 2) ^ 2 < 0
        linarith [Real.log_two_lt_d9]
  have hcrit : deriv (bindingEnergy Φ 1 1) (1 / 2) = 0 := by
    rw [hbind_eq, (hasDerivAt_concaveCounterexamplePhi ⟨by norm_num, by norm_num⟩).deriv]; norm_num
  refine ⟨hC2, hCont.continuousOn, hStrictConc, hConcBnd, hG_neg, hcrit,
    linearEdgeRate_lt_one_of_crit Φ 1 1 (1 / 2) hcrit (hG_neg (1 / 2) ⟨by norm_num, by norm_num⟩),
    fun ξ hξ ↦ ?_⟩
  have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have h1s : 0 < 1 - ξ := sub_pos.mpr hξ_Ioo.2
  rw [linearEdgeRate_def, hbind_eq, (hasDerivAt_concaveCounterexamplePhi hξ_Ioo).deriv]
  have hterm1 : 0 < ξ * Real.exp (Φ ξ + (1 - ξ) *
      (Real.log (1 - ξ) - Real.log ξ - 200 * (ξ - 1 / 2))) := mul_pos hξ_Ioo.1 (Real.exp_pos _)
  have hterm2 : (1 - ξ) * Real.exp (Φ ξ - ξ *
      (Real.log (1 - ξ) - Real.log ξ - 200 * (ξ - 1 / 2))) =
      Real.exp (-1 + 100 * (ξ - 1 / 2) * (ξ + 1 / 2)) := by
    rw [show Φ ξ - ξ * (Real.log (1 - ξ) - Real.log ξ - 200 * (ξ - 1 / 2)) =
      -Real.log (1 - ξ) + (-1 + 100 * (ξ - 1 / 2) * (ξ + 1 / 2)) by
        dsimp [Φ, concaveCounterexamplePhi]; ring,
      Real.exp_add, Real.exp_neg, Real.exp_log h1s]; field_simp [h1s.ne']
  have hexp10 : (11 : ℝ) < Real.exp (-1 + 100 * (ξ - 1 / 2) * (ξ + 1 / 2)) :=
    lt_of_lt_of_le ((by norm_num : (11 : ℝ) = 10 + 1) ▸
      Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0)) (Real.exp_le_exp.mpr (by nlinarith [hξ.1]))
  linarith
/-- Continuum level-adapted edge weight solving the asymptotic ratio equation for $e(\xi)$. -/
@[expose]
noncomputable def continuousCanonicalEdge (Φ : ℝ → ℝ) (z w gMax ξ : ℝ) : ℝ :=
  (Real.exp gMax - Real.exp (bindingEnergy Φ z w ξ - ξ * deriv (bindingEnergy Φ z w) ξ)) /
    (Real.exp (bindingEnergy Φ z w ξ + (1 - ξ) * deriv (bindingEnergy Φ z w) ξ) -
      Real.exp (bindingEnergy Φ z w ξ - ξ * deriv (bindingEnergy Φ z w) ξ))
lemma continuousCanonicalEdge_def (Φ : ℝ → ℝ) (z w gMax ξ : ℝ) :
    continuousCanonicalEdge Φ z w gMax ξ =
      (Real.exp gMax - Real.exp (bindingEnergy Φ z w ξ - ξ * deriv (bindingEnergy Φ z w) ξ)) /
        (Real.exp (bindingEnergy Φ z w ξ + (1 - ξ) * deriv (bindingEnergy Φ z w) ξ) -
          Real.exp (bindingEnergy Φ z w ξ - ξ * deriv (bindingEnergy Φ z w) ξ)) := rfl
/-- When $G'(\xi) \ne 0$, `continuousCanonicalEdge` solves the continuum ratio equation. -/
theorem continuousCanonicalEdge_solves (Φ : ℝ → ℝ) (z w gMax ξ : ℝ)
    (hne : deriv (bindingEnergy Φ z w) ξ ≠ 0) : let e := continuousCanonicalEdge Φ z w gMax ξ
    e * Real.exp (bindingEnergy Φ z w ξ + (1 - ξ) * deriv (bindingEnergy Φ z w) ξ) +
      (1 - e) * Real.exp (bindingEnergy Φ z w ξ - ξ * deriv (bindingEnergy Φ z w) ξ) =
      Real.exp gMax := by
  intro e; let A := Real.exp (bindingEnergy Φ z w ξ + (1 - ξ) * deriv (bindingEnergy Φ z w) ξ)
  let B := Real.exp (bindingEnergy Φ z w ξ - ξ * deriv (bindingEnergy Φ z w) ξ)
  have hAB : A - B ≠ 0 := fun h0 ↦ hne (by linarith [Real.exp_injective (sub_eq_zero.mp h0)])
  change ((Real.exp gMax - B) / (A - B)) * A + (1 - (Real.exp gMax - B) / (A - B)) * B =
    Real.exp gMax
  field_simp [hAB]; ring
/-- Under concavity of $\Phi$ on $[0, 1]$, `continuousCanonicalEdge Φ z w (G ξc) ξ ∈ [0, 1]`. -/
theorem continuousCanonicalEdge_mem_Icc_of_concave {Φ : ℝ → ℝ}
    (hConc : ConcaveOn ℝ (Set.Icc 0 1) Φ) (z w : ℝ) {ξc ξ : ℝ} (hξc : ξc ∈ Set.Icc (0 : ℝ) 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hDiff : DifferentiableAt ℝ Φ ξ)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, bindingEnergy Φ z w t ≤ bindingEnergy Φ z w ξc)
    (hne : deriv (bindingEnergy Φ z w) ξ ≠ 0) :
    continuousCanonicalEdge Φ z w (bindingEnergy Φ z w ξc) ξ ∈ Set.Icc (0 : ℝ) 1 := by
  let G := bindingEnergy Φ z w
  have hAff : ConcaveOn ℝ (Set.Icc 0 1) (fun t : ℝ ↦ t * Real.log z + (1 - t) * Real.log w) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩; dsimp only
    have h : a * (x * Real.log z + (1 - x) * Real.log w) +
        b * (y * Real.log z + (1 - y) * Real.log w) =
        (a * x + b * y) * Real.log z + (a + b - (a * x + b * y)) * Real.log w := by ring
    rw [hab] at h; exact h.le
  have hConcG : ConcaveOn ℝ (Set.Icc 0 1) G :=
    (funext fun t ↦ bindingEnergy_apply Φ z w t : G = _) ▸ hAff.add hConc
  have hDiffG : DifferentiableAt ℝ G ξ :=
    (funext fun t ↦ bindingEnergy_apply Φ z w t : G = _) ▸
      (((differentiableAt_id.mul_const _).add
        (((differentiableAt_const 1).sub differentiableAt_id).mul_const _)).add hDiff)
  have htan : G ξc ≤ G ξ + (ξc - ξ) * deriv G ξ := by
    rcases lt_trichotomy ξ ξc with hlt | rfl | hgt
    · have hsl := hConcG.neg.deriv_le_slope (Set.Ioo_subset_Icc_self hξ) hξc hlt hDiffG.neg
      rw [deriv.neg, slope_def_field] at hsl; dsimp at hsl
      linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp hsl]
    · simp
    · have hsl := hConcG.neg.slope_le_of_hasDerivAt hξc (Set.Ioo_subset_Icc_self hξ) hgt
        hDiffG.neg.hasDerivAt
      rw [slope_def_field] at hsl; dsimp at hsl
      have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp hsl; rw [deriv.neg] at hmul; linarith
  have hle_max : G ξ ≤ G ξc := hmax ξ (Set.Ioo_subset_Icc_self hξ); rw [continuousCanonicalEdge_def]
  change (Real.exp (G ξc) - Real.exp (G ξ - ξ * deriv G ξ)) /
    (Real.exp (G ξ + (1 - ξ) * deriv G ξ) - Real.exp (G ξ - ξ * deriv G ξ)) ∈ Set.Icc 0 1
  rcases lt_or_gt_of_ne hne with hd_neg | hd_pos
  · have hlt := Real.exp_lt_exp.mpr (by linarith : G ξ + (1 - ξ) * deriv G ξ < G ξ - ξ * deriv G ξ)
    have h1 := Real.exp_le_exp.mpr (by nlinarith [hξ.2] : G ξ + (1 - ξ) * deriv G ξ ≤ G ξc)
    have h2 := Real.exp_le_exp.mpr (by nlinarith [hξc.1] : G ξc ≤ G ξ - ξ * deriv G ξ)
    exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
      (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
  · have hlt := Real.exp_lt_exp.mpr (by linarith : G ξ - ξ * deriv G ξ < G ξ + (1 - ξ) * deriv G ξ)
    have h1 := Real.exp_le_exp.mpr (by nlinarith [hξ.1] : G ξ - ξ * deriv G ξ ≤ G ξc)
    have h2 := Real.exp_le_exp.mpr (by nlinarith [hξc.2] : G ξc ≤ G ξ + (1 - ξ) * deriv G ξ)
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-! ### Discrete Blowup for Straight-Line Edge Weights $e_{r,s} = r / (r + s)$ -/

/-- Straight-line spanning-tree edge weight assigning $r$ (horizontal) and $s$ (vertical). -/
@[expose]
def linearTreeEdge (N : ℕ) (f : TreeEdge N) : ℝ :=
  if f.2 = (f.1.1 + 1, f.1.2) then (f.2.1 : ℝ) else (f.2.2 : ℝ)
lemma linearTreeEdge_def (N : ℕ) (f : TreeEdge N) :
    linearTreeEdge N f = if f.2 = (f.1.1 + 1, f.1.2) then (f.2.1 : ℝ) else (f.2.2 : ℝ) := rfl
/-- Positivity of `linearTreeEdge N` on every directed edge of $G_N$. -/
theorem linearTreeEdge_pos (N : ℕ) (f : TreeEdge N) : 0 < linearTreeEdge N f := by
  rw [linearTreeEdge_def]; rcases f.snd_eq with hsnd | hsnd
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsnd h, hsnd]; exact Nat.cast_pos.mpr (Nat.succ_pos _)
  · have hne : f.2 ≠ (f.1.1 + 1, f.1.2) := by
      rw [hsnd]; intro h; have := congrArg Prod.fst h; dsimp at this; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hsnd]; exact Nat.cast_pos.mpr (Nat.succ_pos _)
private lemma er_es_linearTreeEdge {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) :
    er (linearTreeEdge N) p = (p.1 : ℝ) ∧ es (linearTreeEdge N) p = (p.2 : ℝ) := by
  rcases p with ⟨r, s⟩; constructor
  · by_cases hr : 1 ≤ r
    · have hc : (inHorizEdge (r, s) hp h2 hr).2 =
          ((inHorizEdge (r, s) hp h2 hr).1.1 + 1, (inHorizEdge (r, s) hp h2 hr).1.2) :=
        Prod.ext (by simp; omega) rfl
      simp only [er_def, hp, h2, hr, ↓reduceDIte, linearTreeEdge_def]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, inHorizEdge_snd]
    · obtain rfl : r = 0 := (by omega); simp
  · by_cases hs : 1 ≤ s
    · have hne : (inVertEdge (r, s) hp h2 hs).2 ≠
          ((inVertEdge (r, s) hp h2 hs).1.1 + 1, (inVertEdge (r, s) hp h2 hs).1.2) := by
        intro h; have := congrArg Prod.fst h; simp at this
      simp only [es_def, hp, h2, hs, ↓reduceDIte, linearTreeEdge_def]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, inVertEdge_snd]
    · obtain rfl : s = 0 := (by omega); simp
/-- Normalized horizontal incoming probability $r / (r + s)$ for `linearTreeEdge N`. -/
theorem eer_linearTreeEdge {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) :
    eer (linearTreeEdge N) p = (p.1 : ℝ) / ((p.1 : ℝ) + (p.2 : ℝ)) := by
  have hpos : (0 : ℝ) < (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast (by omega : 0 < p.1 + p.2)
  rw [eer_def, (er_es_linearTreeEdge hp h2).1, (er_es_linearTreeEdge hp h2).2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
/-- Normalized vertical incoming probability $s / (r + s)$ for `linearTreeEdge N`. -/
theorem ees_linearTreeEdge {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) :
    ees (linearTreeEdge N) p = (p.2 : ℝ) / ((p.1 : ℝ) + (p.2 : ℝ)) := by
  have hpos : (0 : ℝ) < (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast (by omega : 0 < p.1 + p.2)
  rw [ees_def, (er_es_linearTreeEdge hp h2).1, (er_es_linearTreeEdge hp h2).2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
/-- Scaled subtriangle $\omega_N(\xi_1, \xi_2) = \{p \in \Omega_{\le N} \mid \xi_1 N \le p_1
\wedge (1 - \xi_2) N \le p_2\}$. -/
@[expose]
noncomputable def omegaTri (N : ℕ) (ξ₁ ξ₂ : ℝ) : Finset (ℕ × ℕ) :=
  (omegaLe N).filter (fun p ↦ ξ₁ * (N : ℝ) ≤ (p.1 : ℝ) ∧ (1 - ξ₂) * (N : ℝ) ≤ (p.2 : ℝ))
lemma omegaTri_def (N : ℕ) (ξ₁ ξ₂ : ℝ) : omegaTri N ξ₁ ξ₂ = (omegaLe N).filter
    (fun p ↦ ξ₁ * (N : ℝ) ≤ (p.1 : ℝ) ∧ (1 - ξ₂) * (N : ℝ) ≤ (p.2 : ℝ)) := rfl
@[simp, grind =]
lemma mem_omegaTri_iff {N : ℕ} {ξ₁ ξ₂ : ℝ} {p : ℕ × ℕ} : p ∈ omegaTri N ξ₁ ξ₂ ↔
    p ∈ omegaLe N ∧ ξ₁ * (N : ℝ) ≤ (p.1 : ℝ) ∧ (1 - ξ₂) * (N : ℝ) ≤ (p.2 : ℝ) := Finset.mem_filter
/-- Structural properties of `omegaTri N ξ₁ ξ₂`. -/
theorem omegaTri_properties {N : ℕ} {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hξ₂ : ξ₂ < 1) {p : ℕ × ℕ}
    (hp : p ∈ omegaTri N ξ₁ ξ₂) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 2 ≤ p.1 + p.2 ∧ (ξ₁ + (1 - ξ₂)) * (N : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) ∧
      (p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ∈ Set.Icc ξ₁ ξ₂ ∧
      (p.1 + p.2 < N → (p.1 + 1, p.2) ∈ omegaTri N ξ₁ ξ₂ ∧ (p.1, p.2 + 1) ∈ omegaTri N ξ₁ ξ₂) := by
  obtain ⟨hp_om, hr_lo, hs_lo⟩ := mem_omegaTri_iff.mp hp; obtain ⟨_, hp_leN⟩ :=
    mem_omegaLe_iff.mp hp_om
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr_pos : (0 : ℝ) < (p.1 : ℝ) := lt_of_lt_of_le (mul_pos hξ₁ hN_pos) hr_lo
  have hs_pos : (0 : ℝ) < (p.2 : ℝ) := lt_of_lt_of_le (mul_pos (sub_pos.mpr hξ₂) hN_pos) hs_lo
  have hr1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr_pos
  have hs1 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hs_pos
  have hm_pos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p.1 + p.2)
  have hm_leN : ((p.1 + p.2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp_leN
  have hxi_lo : ξ₁ ≤ (p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) :=
    (le_div_iff₀ hm_pos).mpr ((mul_le_mul_of_nonneg_left hm_leN hξ₁.le).trans hr_lo)
  have hxi_hi : (p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ≤ ξ₂ := by
    rw [div_le_iff₀ hm_pos]
    have hs_ge := (mul_le_mul_of_nonneg_left hm_leN (sub_pos.mpr hξ₂).le).trans hs_lo
    push_cast at hs_ge ⊢; linarith
  refine ⟨hr1, hs1, by omega, by push_cast; linarith, ⟨hxi_lo, hxi_hi⟩, fun hlt ↦
    ⟨mem_omegaTri_iff.mpr ⟨mem_omegaLe_iff.mpr ⟨by omega, by omega⟩, by push_cast; linarith, hs_lo⟩,
     mem_omegaTri_iff.mpr ⟨mem_omegaLe_iff.mpr ⟨by omega, by omega⟩, hr_lo,
       by push_cast; linarith⟩⟩⟩
private lemma exists_omegaTri_height {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hξ₁₂ : ξ₁ < ξ₂) (hξ₂ : ξ₂ < 1)
    (H : ℕ) : ∃ N₁ : ℕ, ∀ N ≥ N₁, ∃ p ∈ omegaTri N ξ₁ ξ₂, H ≤ N - (p.1 + p.2) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((H : ℝ) + 2) / (ξ₂ - ξ₁)); refine ⟨max 1 N₁, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₁).trans hN
  have hN_ge : ((H : ℝ) + 2) / (ξ₂ - ξ₁) < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_right 1 N₁).trans hN))
  have hgap : (H : ℝ) + 2 < (ξ₂ - ξ₁) * N := by linarith [(div_lt_iff₀ (sub_pos.mpr hξ₁₂)).mp hN_ge]
  let r₀ : ℕ := ⌈ξ₁ * (N : ℝ)⌉₊; let s₀ : ℕ := ⌈(1 - ξ₂) * (N : ℝ)⌉₊
  have hr_lo : ξ₁ * (N : ℝ) ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hs_lo : (1 - ξ₂) * (N : ℝ) ≤ (s₀ : ℝ) := Nat.le_ceil _
  have hr_hi : (r₀ : ℝ) < ξ₁ * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hξ₁.le (Nat.cast_nonneg N))
  have hs_hi : (s₀ : ℝ) < (1 - ξ₂) * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (sub_pos.mpr hξ₂).le (Nat.cast_nonneg N))
  have hsum_real : ((r₀ + s₀ + H : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
  have hsum_nat : r₀ + s₀ + H < N := Nat.cast_lt.mp hsum_real
  have hr_pos : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le (mul_pos hξ₁ (Nat.cast_pos.mpr hN1)) hr_lo
  have hr1 : 1 ≤ r₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr_pos
  exact ⟨(r₀, s₀), mem_omegaTri_iff.mpr ⟨mem_omegaLe_iff.mpr ⟨by omega, by omega⟩, hr_lo, hs_lo⟩,
    by omega⟩
private lemma subtreeVertexSum_ge_geom_on_omegaTri {N : ℕ} {e : TreeEdge N → ℝ}
    (he : ∀ f, 0 < e f) {d : ℕ × ℕ → ℝ} {ξ₁ ξ₂ q' : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : ξ₂ < 1) (hq' : 0 ≤ q') (hd : ∀ p ∈ omegaTri N ξ₁ ξ₂, 0 < d p)
    (hstep : ∀ p ∈ omegaTri N ξ₁ ξ₂, p.1 + p.2 < N →
      q' ≤ eer e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
        ees e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p)) :
    ∀ p ∈ omegaTri N ξ₁ ξ₂, d p * (∑ k ∈ Finset.range (N - (p.1 + p.2) + 1), q' ^ k) ≤
      treeExpect e (subtreeVertexSum d p) := by
  suffices ∀ m : ℕ, ∀ p ∈ omegaTri N ξ₁ ξ₂, N - (p.1 + p.2) = m →
      d p * (∑ k ∈ Finset.range (m + 1), q' ^ k) ≤ treeExpect e (subtreeVertexSum d p) from
    fun p hp ↦ this (N - (p.1 + p.2)) p hp rfl
  intro m; induction m with
  | zero =>
    intro p hp hm; have hp_om := (mem_omegaTri_iff.mp hp).1
    have hN : p.1 + p.2 = N := by have := (mem_omegaLe_iff.mp hp_om).2; omega
    rw [show subtreeVertexSum (N := N) d p = fun _ ↦ d p from
      funext fun T ↦ by simp [subtreeVertexSum_def, treeSubtree_of_sum_eq T hp_om hN],
      treeExpect_const he]; simp
  | succ m ih =>
    intro p hp hm; have hp_om := (mem_omegaTri_iff.mp hp).1; have hlt : p.1 + p.2 < N := by omega
    obtain ⟨hp1, hp2⟩ := (omegaTri_properties hξ₁ hξ₂ hp).2.2.2.2.2 hlt
    let S := ∑ k ∈ Finset.range (m + 1), q' ^ k
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ pow_nonneg hq' k
    have hE := subtreeVertexSum_expect_step he d hp_om; have hdp := hd p hp
    have h1 := mul_le_mul_of_nonneg_left (ih _ hp1 (by omega)) (eer_nonneg he (p.1 + 1, p.2))
    have h2 := mul_le_mul_of_nonneg_left (ih _ hp2 (by omega)) (ees_nonneg he (p.1, p.2 + 1))
    have hcomb : eer e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) * S) +
        ees e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) * S) =
        d p * ((eer e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
          ees e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p)) * S) := by field_simp [hdp.ne']
    calc d p * (∑ k ∈ Finset.range (m + 2), q' ^ k)
        = d p * ((∑ k ∈ Finset.range (m + 1), q' * q' ^ k) + 1) := by
          rw [Finset.sum_range_succ']; simp [pow_succ']
      _ = d p + d p * (q' * S) := by rw [← Finset.mul_sum]; dsimp only [S]; ring
      _ ≤ d p + d p * ((eer e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) / d p) +
            ees e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) / d p)) * S) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hstep p hp hlt) hS_nn) hdp.le)
      _ = d p + (eer e (p.1 + 1, p.2) * (d (p.1 + 1, p.2) * S) +
            ees e (p.1, p.2 + 1) * (d (p.1, p.2 + 1) * S)) := by rw [← hcomb]
      _ ≤ treeExpect e (subtreeVertexSum d p) := by linarith
/-- Pure exponential Gibbs partition function $Q_{r,s} = \exp((r + s) \Phi(r / (r + s)))$. -/
@[expose]
noncomputable def gibbsExpQ (Φ : ℝ → ℝ) (p : ℕ × ℕ) : ℝ :=
  Real.exp (((p.1 + p.2 : ℕ) : ℝ) * Φ ((p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ)))
lemma gibbsExpQ_def (Φ : ℝ → ℝ) (p : ℕ × ℕ) : gibbsExpQ Φ p =
    Real.exp (((p.1 + p.2 : ℕ) : ℝ) * Φ ((p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ))) := rfl
lemma gibbsExpQ_pos (Φ : ℝ → ℝ) (p : ℕ × ℕ) : 0 < gibbsExpQ Φ p := Real.exp_pos _
/-- Discrete blowup for `linearTreeEdge N` on `gibbsExpQ Φ` when $H \ge q > 1$. -/
theorem straightLineIsNotGood {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1))
    {z w ξ₁ ξ₂ q : ℝ} (hz : 0 < z) (hw : 0 < w) (hξ₁ : 0 < ξ₁) (hξ₁₂ : ξ₁ < ξ₂) (hξ₂ : ξ₂ < 1)
    (hq : 1 < q) (hH : ∀ ξ ∈ Set.Icc ξ₁ ξ₂, q ≤ linearEdgeRate Φ z w ξ) :
    (∀ q' : ℝ, 1 < q' → q' < q → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ omegaTri N ξ₁ ξ₂,
      equil (gibbsExpQ Φ) z w p * (∑ k ∈ Finset.range (N - (p.1 + p.2) + 1), q' ^ k) ≤
        treeExpect (linearTreeEdge N) (subtreeVertexSum (equil (gibbsExpQ Φ) z w) p)) ∧
    (∀ B : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p ∈ omegaLe N,
      B ≤ treeExpect (linearTreeEdge N) (subtreeVertexSum (equil (gibbsExpQ Φ) z w) p) /
        equil (gibbsExpQ Φ) z w p) := by
  let I := Set.Icc ξ₁ ξ₂; let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (I ×ˢ I) ×ˢ (I ×ˢ I)
  let G := bindingEnergy Φ z w; let d := equil (gibbsExpQ Φ) z w
  have hd_pos : ∀ p, 0 < d p := fun p ↦
    mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _)) (gibbsExpQ_pos Φ p)
  have hd_exp : ∀ p : ℕ × ℕ, 1 ≤ p.1 + p.2 →
      d p = Real.exp (((p.1 + p.2 : ℕ) : ℝ) * G ((p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ))) := by
    intro p hp; have hm_ne : ((p.1 + p.2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [d]; rw [equil_apply, gibbsExpQ_def, ← Real.exp_log hz, ← Real.exp_nat_mul,
      ← Real.exp_log hw, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      show G ((p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ)) =
        bindingEnergy Φ z w ((p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ)) from rfl, bindingEnergy_apply]
    congr 1; field_simp [hm_ne]; push_cast; ring
  have hsub : I ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨lt_of_lt_of_le hξ₁ ht.1, lt_of_le_of_lt ht.2 hξ₂⟩
  have hContG : ContinuousOn G I := fun t ht ↦
    (hasDerivAt_bindingEnergy_of_c2 hΦ z w (hsub ht)).continuousAt.continuousWithinAt
  have hContG' : ContinuousOn (deriv G) I := fun t ht ↦
    (hasDerivAt_deriv_bindingEnergy_of_c2 hΦ z w (hsub ht)).continuousAt.continuousWithinAt
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦
    x.1.1 * Real.exp (G x.1.1 + (1 - x.1.1) * deriv G x.2.1) +
      (1 - x.1.2) * Real.exp (G x.1.2 - x.1.2 * deriv G x.2.2)
  have hc11 : ContinuousOn (fun x ↦ x.1.1) S := (continuous_fst.comp continuous_fst).continuousOn
  have hc12 : ContinuousOn (fun x ↦ x.1.2) S := (continuous_snd.comp continuous_fst).continuousOn
  have hc21 : ContinuousOn (fun x ↦ x.2.1) S := (continuous_fst.comp continuous_snd).continuousOn
  have hc22 : ContinuousOn (fun x ↦ x.2.2) S := (continuous_snd.comp continuous_snd).continuousOn
  have hContF : ContinuousOn F S :=
    (hc11.mul (Real.continuous_exp.comp_continuousOn ((hContG.comp hc11 fun _ hx ↦ hx.1.1).add
      ((continuousOn_const.sub hc11).mul (hContG'.comp hc21 fun _ hx ↦ hx.2.1))))).add
    ((continuousOn_const.sub hc12).mul (Real.continuous_exp.comp_continuousOn
      ((hContG.comp hc12 fun _ hx ↦ hx.1.2).sub (hc12.mul (hContG'.comp hc22 fun _ hx ↦ hx.2.2)))))
  have hgeom : ∀ q' : ℝ, 1 < q' → q' < q → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ omegaTri N ξ₁ ξ₂,
      d p * (∑ k ∈ Finset.range (N - (p.1 + p.2) + 1), q' ^ k) ≤
        treeExpect (linearTreeEdge N) (subtreeVertexSum d p) := by
    intro q' hq'1 hq'q; have hc_pos : 0 < ξ₁ + (1 - ξ₂) := add_pos hξ₁ (sub_pos.mpr hξ₂)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (((isCompact_Icc.prod
      isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      hContF) (q - q') (sub_pos.mpr hq'q)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 / δ) / (ξ₁ + (1 - ξ₂)))
    refine ⟨N₀, fun N hN ↦ subtreeVertexSum_ge_geom_on_omegaTri (linearTreeEdge_pos N) hξ₁ hξ₂
      (zero_lt_one.trans hq'1).le (fun p _ ↦ hd_pos p) fun p hp hlt ↦ ?_⟩
    obtain ⟨hr1, hs1, _, hm_lo, hξ_mem, hup⟩ := omegaTri_properties hξ₁ hξ₂ hp
    obtain ⟨hp1, hp2⟩ := hup hlt; let m : ℝ := ((p.1 + p.2 : ℕ) : ℝ); let ξ : ℝ := (p.1 : ℝ) / m
    let ξr : ℝ := ((p.1 + 1 : ℕ) : ℝ) / (m + 1); let ξs : ℝ := (p.1 : ℝ) / (m + 1)
    have hξr_mem : ξr ∈ I := by
      simpa [I, ξr, m, Nat.cast_add, add_assoc, add_comm, add_left_comm] using
        (omegaTri_properties hξ₁ hξ₂ hp1).2.2.2.2.1
    have hξs_mem : ξs ∈ I := by
      simpa [I, ξs, m, Nat.cast_add, add_assoc] using (omegaTri_properties hξ₁ hξ₂ hp2).2.2.2.2.1
    have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega); have hm1_pos : 0 < m + 1 := by linarith
    have hlt_r : ξ < ξr := by
      dsimp only [ξ, ξr]; rw [div_lt_div_iff₀ hm_pos hm1_pos]; dsimp only [m]
      have : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hs1; push_cast; linarith
    have hlt_s : ξs < ξ := by
      dsimp only [ξ, ξs]; rw [div_lt_div_iff₀ hm1_pos hm_pos]; dsimp only [m]
      have : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hr1; push_cast; linarith
    have hdr : m * (ξr - ξ) = 1 - ξr := by
      dsimp [ξr, ξ, m]; field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
    have hds : m * (ξ - ξs) = ξs := by dsimp [ξs, ξ, m]; field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have hm : 1 / δ < m := by
      linarith [(div_lt_iff₀ hc_pos).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)), hm_lo]
    have h1m_lt : 1 / m < δ := (div_lt_iff₀ hm_pos).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hm])
    have hle_r : ξr - ξ ≤ 1 / m := (le_div_iff₀ hm_pos).mpr (by linarith [hξr_mem.1])
    have hle_s : ξ - ξs ≤ 1 / m := (le_div_iff₀ hm_pos).mpr (by linarith [hξs_mem.2])
    have hIcc_r : Set.Icc ξ ξr ⊆ I := fun t ht ↦ ⟨hξ_mem.1.trans ht.1, ht.2.trans hξr_mem.2⟩
    have hIcc_s : Set.Icc ξs ξ ⊆ I := fun t ht ↦ ⟨hξs_mem.1.trans ht.1, ht.2.trans hξ_mem.2⟩
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope G (deriv G) hlt_r
      (hContG.mono hIcc_r) fun t ht ↦ by
        have hd := hasDerivAt_bindingEnergy_of_c2 hΦ z w
          (hsub (hIcc_r (Set.Ioo_subset_Icc_self ht))); rwa [← hd.deriv] at hd
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope G (deriv G) hlt_s
      (hContG.mono hIcc_s) fun t ht ↦ by
        have hd := hasDerivAt_bindingEnergy_of_c2 hΦ z w
          (hsub (hIcc_s (Set.Ioo_subset_Icc_self ht))); rwa [← hd.deriv] at hd
    have hdr_eq : d (p.1 + 1, p.2) / d p = Real.exp (G ξr + (1 - ξr) * deriv G c₁) := by
      have hsl := (div_eq_iff (sub_ne_zero.mpr hlt_r.ne')).mp hc₁_eq.symm
      rw [hd_exp (p.1 + 1, p.2) (by omega), hd_exp p (by omega), ← Real.exp_sub]; congr 1
      have harg : (((p.1 + 1 + p.2 : ℕ) : ℝ) *
          G (((p.1 + 1 : ℕ) : ℝ) / ((p.1 + 1 + p.2 : ℕ) : ℝ))) - m * G ξ =
          G ξr + m * (G ξr - G ξ) := by
        rw [show ((p.1 + 1 + p.2 : ℕ) : ℝ) = m + 1 by dsimp [m]; push_cast; ring]; dsimp [ξr]; ring
      rw [harg, hsl]; linear_combination deriv G c₁ * hdr
    have hds_eq : d (p.1, p.2 + 1) / d p = Real.exp (G ξs - ξs * deriv G c₂) := by
      have hsl := (div_eq_iff (sub_ne_zero.mpr hlt_s.ne')).mp hc₂_eq.symm
      rw [hd_exp (p.1, p.2 + 1) (by omega), hd_exp p (by omega), ← Real.exp_sub]; congr 1
      have harg : (((p.1 + (p.2 + 1) : ℕ) : ℝ) *
          G ((p.1 : ℝ) / ((p.1 + (p.2 + 1) : ℕ) : ℝ))) - m * G ξ =
          G ξs - m * (G ξ - G ξs) := by
        rw [show (↑(p.1 + (p.2 + 1)) : ℝ) = m + 1 by dsimp [m]; push_cast; ring]; dsimp [ξs]; ring
      rw [harg, hsl]; linear_combination -deriv G c₂ * hds
    have hdist : dist ((ξr, ξs), (c₁, c₂)) ((ξ, ξ), (ξ, ξ)) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        Real.dist_eq, abs_of_pos (sub_pos.mpr hlt_r), abs_sub_comm ξs,
        abs_of_pos (sub_pos.mpr hlt_s), abs_of_pos (sub_pos.mpr hc₁.1),
        abs_sub_comm c₂, abs_of_pos (sub_pos.mpr hc₂.2)]
      exact max_lt (max_lt (hle_r.trans_lt h1m_lt) (hle_s.trans_lt h1m_lt))
        (max_lt (lt_of_le_of_lt ((sub_le_sub_right hc₁.2.le ξ).trans hle_r) h1m_lt)
          (lt_of_le_of_lt ((sub_le_sub_left hc₂.1.le ξ).trans hle_s) h1m_lt))
    have hclose := hδ ((ξr, ξs), (c₁, c₂)) ⟨⟨hξr_mem, hξs_mem⟩,
      ⟨hIcc_r (Set.Ioo_subset_Icc_self hc₁), hIcc_s (Set.Ioo_subset_Icc_self hc₂)⟩⟩
      ((ξ, ξ), (ξ, ξ)) ⟨⟨hξ_mem, hξ_mem⟩, ⟨hξ_mem, hξ_mem⟩⟩ hdist
    rw [Real.dist_eq] at hclose; have heer : eer (linearTreeEdge N) (p.1 + 1, p.2) = ξr := by
      rw [eer_linearTreeEdge (mem_omegaTri_iff.mp hp1).1 (by omega)]; dsimp [ξr, m]; push_cast; ring
    have hees : ees (linearTreeEdge N) (p.1, p.2 + 1) = 1 - ξs := by
      rw [ees_linearTreeEdge (mem_omegaTri_iff.mp hp2).1 (by omega)]
      dsimp [ξs, m]; field_simp [hm1_pos.ne']; push_cast; ring
    rw [heer, hees, hdr_eq, hds_eq]; change q' ≤ F ((ξr, ξs), (c₁, c₂))
    have hFξ : F ((ξ, ξ), (ξ, ξ)) = linearEdgeRate Φ z w ξ := rfl
    linarith [(abs_lt.mp hclose).1, hH ξ hξ_mem]
  refine ⟨hgeom, fun B ↦ ?_⟩; let q' := (1 + q) / 2; have hq'1 : 1 < q' := by dsimp [q']; linarith
  obtain ⟨N₀, hN₀⟩ := hgeom q' hq'1 (by dsimp [q']; linarith)
  obtain ⟨N₁, hN₁⟩ := exists_omegaTri_height hξ₁ hξ₁₂ hξ₂ ⌈max 0 B⌉₊
  refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
  obtain ⟨p, hp_tri, hH_le⟩ := hN₁ N ((le_max_right N₀ N₁).trans hN)
  have hp_om := (mem_omegaTri_iff.mp hp_tri).1
  have hge := hN₀ N ((le_max_left N₀ N₁).trans hN) p hp_tri
  have hsum_ge : B ≤ ∑ k ∈ Finset.range (N - (p.1 + p.2) + 1), q' ^ k :=
    calc B ≤ (⌈max 0 B⌉₊ : ℝ) + 1 := by linarith [le_max_right (0 : ℝ) B, Nat.le_ceil (max 0 B)]
      _ ≤ ((N - (p.1 + p.2) : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hH_le
      _ = ∑ _k ∈ Finset.range (N - (p.1 + p.2) + 1), (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range (N - (p.1 + p.2) + 1), q' ^ k :=
          Finset.sum_le_sum fun k _ ↦ one_le_pow₀ hq'1.le
  exact ⟨p, hp_om, hsum_ge.trans ((le_div_iff₀ (hd_pos p)).mpr (by linarith))⟩
/-- Concrete unconditional blowup on `concaveCounterexamplePhi` under `linearTreeEdge N`. -/
theorem exists_concave_straightLine_blowup :
    let Φ := concaveCounterexamplePhi
    ContDiffOn ℝ 2 Φ (Set.Ioo 0 1) ∧ StrictConcaveOn ℝ (Set.Icc 0 1) Φ ∧
    (∀ ξ ∈ Set.Ioo (0 : ℝ) 1, (1 - ξ) * deriv (deriv Φ) ξ ≤ -1 ∧ ξ * deriv (deriv Φ) ξ ≤ -1) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, bindingEnergy Φ 1 1 ξ < 0) ∧
    (∀ B : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p ∈ omegaLe N,
      B ≤ treeExpect (linearTreeEdge N) (subtreeVertexSum (equil (gibbsExpQ Φ) 1 1) p) /
        equil (gibbsExpQ Φ) 1 1 p) := by
  obtain ⟨hC2, _, hStrictConc, hConcBnd, hG_neg, _, _, hH⟩ := exists_concave_linearEdgeRate_gt_one
  exact ⟨hC2, hStrictConc, hConcBnd, hG_neg, (straightLineIsNotGood hC2 zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num : (3 / 5 : ℝ) < 7 / 10)
    (by norm_num : (7 / 10 : ℝ) < 1) (by norm_num : (1 : ℝ) < 11) hH).2⟩

/-! ### Discrete Path Transition Kernel $q^{r,s}_{u,v}$ and Weak-Transport Identity -/

/-- Expected visit count $q^{r,s}_{u,v} = \mathbb{E}[P^{r,s} \delta_{(k,l)=(u,v)}]$. -/
@[expose]
noncomputable def pathVisitProb (N : ℕ) (e : TreeEdge N → ℝ) (p q : ℕ × ℕ) : ℝ :=
  treeExpect e (pathVertexSum (fun x ↦ if x = q then (1 : ℝ) else 0) p)
lemma pathVisitProb_def (N : ℕ) (e : TreeEdge N → ℝ) (p q : ℕ × ℕ) : pathVisitProb N e p q =
    treeExpect e (pathVertexSum (fun x ↦ if x = q then (1 : ℝ) else 0) p) := rfl
private lemma pathVisitProb_eq_edge (N : ℕ) (e : TreeEdge N → ℝ) (p q : ℕ × ℕ) :
    pathVisitProb N e p q =
      treeExpect e (pathEdgeSum (fun f ↦ if f.2 = q then (1 : ℝ) else 0) p) := rfl
/-- Expected path target-vertex sum $\mathbb{E}[P^{r,s} g]$ paired against `pathVisitProb`. -/
theorem treeExpect_pathVertexSum_eq_sum_pathVisitProb (N : ℕ) (e : TreeEdge N → ℝ)
    (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : treeExpect e (pathVertexSum g p) =
      ∑ q ∈ (omegaLe N).filter (fun u ↦ 2 ≤ u.1 + u.2), pathVisitProb N e p q * g q := by
  let V₂ := (omegaLe N).filter (fun u ↦ 2 ≤ u.1 + u.2)
  have htree : ∀ T : SpanningTree N, pathVertexSum g p T =
      ∑ q ∈ V₂, pathVertexSum (fun x ↦ if x = q then (1 : ℝ) else 0) p T * g q := fun T ↦ by
    simp only [pathVertexSum_def, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hf_mem : f.2 ∈ V₂ := Finset.mem_filter.mpr ⟨f.snd_mem, f.two_le_snd_sum⟩
    rw [Finset.sum_eq_single f.2 (fun q _ hqf ↦ by simp [Ne.symm hqf])
      (fun hnot ↦ absurd hf_mem hnot)]; simp
  simp only [treeExpect_def, pathVisitProb_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [htree T, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma coord_le_of_mem_treePath {N : ℕ} (T : SpanningTree N) {p : ℕ × ℕ} {f : TreeEdge N}
    (hf : f ∈ treePath T p) : f.2.1 ≤ p.1 ∧ f.2.2 ≤ p.2 := by
  by_cases hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2
  · rw [treePath_of_two_le T hp.1 hp.2] at hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · rw [T.inEdge_snd hp.1 hp.2]; exact ⟨le_rfl, le_rfl⟩
    · let eq := T.inEdge hp.1 hp.2
      have hlt : eq.1.1 + eq.1.2 < p.1 + p.2 := by
        have hs := eq.snd_sum; rw [T.inEdge_snd hp.1 hp.2] at hs; omega
      have hprev := coord_le_of_mem_treePath T hf'; have hsnd := T.inEdge_snd hp.1 hp.2
      have hstep : eq.1.1 ≤ p.1 ∧ eq.1.2 ≤ p.2 := by
        rcases eq.snd_eq with h | h <;>
          [have := Prod.ext_iff.mp (hsnd.symm.trans h);
           have := Prod.ext_iff.mp (hsnd.symm.trans h)] <;> dsimp at this <;> omega
      exact ⟨hprev.1.trans hstep.1, hprev.2.trans hstep.2⟩
  · simp [treePath_of_not_two_le T hp] at hf
termination_by p.1 + p.2
/-- `pathVisitProb N e p q = 0` whenever $q_1 > p_1$ or $q_2 > p_2$. -/
theorem pathVisitProb_eq_zero_of_gt (N : ℕ) (e : TreeEdge N → ℝ) {p q : ℕ × ℕ}
    (hgt : p.1 < q.1 ∨ p.2 < q.2) : pathVisitProb N e p q = 0 := by
  rw [pathVisitProb_def, show pathVertexSum (N := N) (fun x ↦ if x = q then (1 : ℝ) else 0) p =
    fun _ ↦ 0 from funext fun T ↦ Finset.sum_eq_zero fun f hf ↦ by
      obtain ⟨h1, h2⟩ := coord_le_of_mem_treePath T hf
      exact ite_eq_right_iff.mpr fun heq ↦ by subst heq; omega, treeExpect_def]; simp
private lemma pathVisitProb_eq_zero_of_sum_le_ne (N : ℕ) (e : TreeEdge N → ℝ) {p q : ℕ × ℕ}
    (hle : p.1 + p.2 ≤ q.1 + q.2) (hne : q ≠ p) : pathVisitProb N e p q = 0 :=
  pathVisitProb_eq_zero_of_gt N e <| by
    by_contra hnot; push Not at hnot; exact hne (Prod.ext (by omega) (by omega))
private lemma pathVisitProb_eq_subtreeExpect {N : ℕ} (e : TreeEdge N → ℝ) {p w : ℕ × ℕ}
    (hp : p ∈ omegaLe N) (hw2 : 2 ≤ w.1 + w.2) : pathVisitProb N e p w =
      treeExpect e (subtreeVertexSum (fun x ↦ if x = p then (1 : ℝ) else 0) w) := by
  rw [pathVisitProb_def]; congr 1; ext T; rw [pathVertexSum_def, subtreeVertexSum_def]
  by_cases hw : w ∈ omegaLe N
  · let fw := T.inEdge hw hw2
    have hiff : fw ∈ treePath T p ↔ p ∈ treeSubtree T w := by
      simpa [fw, T.inEdge_snd hw hw2] using
        mem_treePath_iff_mem_treeSubtree T (T.inEdge_mem hw hw2) hp
    by_cases hmem : fw ∈ treePath T p
    · rw [Finset.sum_eq_single fw
        (fun f hf hne ↦ ite_eq_right_iff.mpr fun hfw : f.2 = w ↦ False.elim <| hne <| by
          rw [T.eq_inEdge (treePath_subset_edges T p hf)]; dsimp only [fw]; congr 1)
        (fun hnot ↦ absurd hmem hnot), Finset.sum_eq_single p (fun x _ hxp ↦ by simp [hxp])
          (fun hnot ↦ absurd (hiff.mp hmem) hnot)]; simp [fw]
    · rw [Finset.sum_eq_zero fun f hf ↦ ite_eq_right_iff.mpr fun hfw : f.2 = w ↦
        False.elim <| hmem <| by
          have heq : f = fw := by
            rw [T.eq_inEdge (treePath_subset_edges T p hf)]; dsimp only [fw]; congr 1
          exact heq ▸ hf, Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hxp : x = p ↦
          False.elim (hiff.not.mp hmem (hxp ▸ hx))]
  · rw [Finset.sum_eq_zero fun f _ ↦ ite_eq_right_iff.mpr fun hfw : f.2 = w ↦
      False.elim (hw (hfw ▸ f.snd_mem)), show treeSubtree T w = ∅ by simp [treeSubtree_def, hw],
      Finset.sum_empty]
/-- Terminal condition $q^{r,s}_{r,s} = 1$ for every non-monomer vertex $p \in \Omega_{\le N}$. -/
theorem pathVisitProb_self {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f) {p : ℕ × ℕ}
    (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) : pathVisitProb N e p p = 1 := by
  rw [pathVisitProb_eq_subtreeExpect e hp h2,
    show subtreeVertexSum (N := N) (fun x ↦ if x = p then (1 : ℝ) else 0) p = fun _ ↦ 1 from
      funext fun T ↦ by
        rw [subtreeVertexSum_def, Finset.sum_eq_single p (fun x _ hxp ↦ by simp [hxp])
          (fun hnot ↦ absurd (self_mem_treeSubtree T hp) hnot)]; simp, treeExpect_const he]
/-- Backward recurrence $q^{r,s}_{u,v} = \tilde{e}_{r,s} q^{r-1,s}_{u,v} +
\tilde{\dot{e}}_{r,s} q^{r,s-1}_{u,v}$ for $q \ne p$. -/
theorem pathVisitProb_backward_step {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {p q : ℕ × ℕ} (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) (hne : q ≠ p) :
    pathVisitProb N e p q = eer e p * pathVisitProb N e (p.1 - 1, p.2) q +
      ees e p * pathVisitProb N e (p.1, p.2 - 1) q := by
  let hq : TreeEdge N → ℝ := fun f ↦ if f.2 = q then 1 else 0
  have hin_val := treeExpect_incomingEdgeVal he hq p
  have hin_diff := treeExpect_incomingEdgeVal_eq_diff he hq p
  have hr_val : eer e p * edgeValR hq p = 0 := by
    by_cases hr : 1 ≤ p.1
    · simp [edgeValR_def, er_def, hp, h2, hr, hq, Ne.symm hne]
    · rcases p with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
  have hs_val : ees e p * edgeValS hq p = 0 := by
    by_cases hs : 1 ≤ p.2
    · simp [edgeValS_def, es_def, hp, h2, hs, hq, Ne.symm hne]
    · rcases p with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
  have hr_diff : eer e p * delr (fun u ↦ treeExpect e (pathEdgeSum hq u)) p =
      eer e p * pathVisitProb N e p q - eer e p * pathVisitProb N e (p.1 - 1, p.2) q := by
    by_cases hr : 1 ≤ p.1
    · have hd := delr_succ_fst (fun u ↦ treeExpect e (pathEdgeSum hq u))
        (r := p.1 - 1) (s := p.2) (by omega)
      rw [Nat.sub_add_cancel hr] at hd
      rw [hd, ← pathVisitProb_eq_edge, ← pathVisitProb_eq_edge]; ring
    · rcases p with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
  have hs_diff : ees e p * dels (fun u ↦ treeExpect e (pathEdgeSum hq u)) p =
      ees e p * pathVisitProb N e p q - ees e p * pathVisitProb N e (p.1, p.2 - 1) q := by
    by_cases hs : 1 ≤ p.2
    · have hd := dels_succ_snd (fun u ↦ treeExpect e (pathEdgeSum hq u))
        (r := p.1) (s := p.2 - 1) (by omega)
      rw [Nat.sub_add_cancel hs] at hd
      rw [hd, ← pathVisitProb_eq_edge, ← pathVisitProb_eq_edge]; ring
    · rcases p with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
  have hsum : (eer e p + ees e p) * pathVisitProb N e p q = pathVisitProb N e p q := by
    rw [eer_add_ees he hp h2, one_mul]
  linarith
/-- Forward (adjoint) recurrence $q^{r,s}_{k,l} = \tilde{e}_{k+1,l} q^{r,s}_{k+1,l} +
\tilde{\dot{e}}_{k,l+1} q^{r,s}_{k,l+1}$ for $q \ne p$, $2 \le q_1 + q_2$. -/
theorem pathVisitProb_forward_step {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {p q : ℕ × ℕ} (h2 : 2 ≤ q.1 + q.2) (hne : q ≠ p) :
    pathVisitProb N e p q = eer e (q.1 + 1, q.2) * pathVisitProb N e p (q.1 + 1, q.2) +
      ees e (q.1, q.2 + 1) * pathVisitProb N e p (q.1, q.2 + 1) := by
  by_cases hp : p ∈ omegaLe N
  · by_cases hq : q ∈ omegaLe N
    · have hstep := subtreeVertexSum_expect_step he (fun x ↦ if x = p then (1 : ℝ) else 0) hq
      simp only [hne, ↓reduceIte] at hstep
      rw [pathVisitProb_eq_subtreeExpect e hp h2, pathVisitProb_eq_subtreeExpect e hp (by omega),
        pathVisitProb_eq_subtreeExpect e hp (by omega)]; linarith
    · have hout : ∀ w : ℕ × ℕ, q.1 + q.2 ≤ w.1 + w.2 → pathVisitProb N e p w = 0 := fun w hw ↦ by
        have hnw : w ∉ omegaLe N := fun hm ↦ hq (mem_omegaLe_iff.mpr
          ⟨by omega, hw.trans (mem_omegaLe_iff.mp hm).2⟩)
        rw [pathVisitProb_def, show pathVertexSum (N := N)
          (fun x ↦ if x = w then (1 : ℝ) else 0) p = fun _ ↦ 0 from funext fun T ↦
            Finset.sum_eq_zero fun f _ ↦ ite_eq_right_iff.mpr fun hfw ↦
              False.elim (hnw (hfw ▸ f.snd_mem)), treeExpect_def]; simp
      rw [hout q le_rfl, hout (q.1 + 1, q.2) (by omega), hout (q.1, q.2 + 1) (by omega)]; ring
  · have h0 : ∀ w, pathVisitProb N e p w = 0 := fun w ↦ by
      rw [pathVisitProb_def, show pathVertexSum (N := N) (fun x ↦ if x = w then (1 : ℝ) else 0) p =
        fun _ ↦ 0 from funext fun T ↦ by
          simp [pathVertexSum_def, treePath_of_not_two_le T fun h ↦ hp h.1], treeExpect_def]; simp
    simp [h0]
/-- Every level slice $2 \le m \le p_1 + p_2$ carries total visit probability $1$. -/
theorem sum_omegaEq_pathVisitProb {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {p : ℕ × ℕ} (hp : p ∈ omegaLe N) {m : ℕ} (hm2 : 2 ≤ m) (hmp : m ≤ p.1 + p.2) :
    ∑ q ∈ omegaEq m, pathVisitProb N e p q = 1 := by
  let gm : ℕ × ℕ → ℝ := fun q ↦ if q.1 + q.2 = m then 1 else 0
  have hpath : ∀ k : ℕ, ∀ u : ℕ × ℕ, u.1 + u.2 = k → u ∈ omegaLe N →
      ∀ T : SpanningTree N, pathVertexSum gm u T = if m ≤ u.1 + u.2 then 1 else 0 := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u huk hu T; by_cases hu2 : 2 ≤ u.1 + u.2
      · let eq := T.inEdge hu hu2
        have hs : eq.1.1 + eq.1.2 + 1 = u.1 + u.2 := by
          have := eq.snd_sum; rw [T.inEdge_snd hu hu2] at this; omega
        rw [pathVertexSum_def, treePath_of_two_le T hu hu2,
          Finset.sum_insert (inEdge_notMem_treePath_fst T hu hu2), T.inEdge_snd hu hu2,
          ← pathVertexSum_def, ih (eq.1.1 + eq.1.2) (by omega) eq.1 rfl eq.fst_mem T]
        dsimp [gm]; split_ifs <;> first | omega | linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), pathVertexSum_def,
          treePath_of_not_two_le T (fun h ↦ hu2 h.2), Finset.sum_empty]
  have hLHS : treeExpect e (pathVertexSum gm p) = 1 := by
    rw [show pathVertexSum (N := N) gm p = fun _ ↦ 1 from funext fun T ↦
      (hpath (p.1 + p.2) p rfl hp T).trans (ite_eq_left_iff.mpr fun h ↦ absurd hmp h),
      treeExpect_const he]
  rw [treeExpect_pathVertexSum_eq_sum_pathVisitProb N e gm p] at hLHS
  have hfilt : ((omegaLe N).filter (fun u ↦ 2 ≤ u.1 + u.2)).filter (fun u ↦ u.1 + u.2 = m) =
      omegaEq m := by
    ext u; simp only [Finset.mem_filter, mem_omegaLe_iff, mem_omegaEq_iff]
    have := (mem_omegaLe_iff.mp hp).2; omega
  rw [← hLHS, ← hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun q _ ↦ by dsimp [gm]; split_ifs <;> ring
/-- Discrete divergence-free / weak-transport summation-by-parts identity for `pathVisitProb`. -/
theorem pathVisitProb_adjoint_identity {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    (g : ℕ × ℕ → ℝ) {p : ℕ × ℕ} (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) :
    ∑ q ∈ (omegaLe N).filter (fun u ↦ 2 ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ p.1 + p.2 - 1),
        (pathVisitProb N e p q - eer e (q.1 + 1, q.2) * pathVisitProb N e p (q.1 + 1, q.2) -
          ees e (q.1, q.2 + 1) * pathVisitProb N e p (q.1, q.2 + 1)) * g q = 0 ∧
    -pathVisitProb N e p p * g p +
      (∑ q ∈ omegaEq 2,
        pathVisitProb N e p q * (eer e q * g (q.1 - 1, q.2) + ees e q * g (q.1, q.2 - 1))) +
      (∑ q ∈ (omegaLe N).filter (fun u ↦ 2 ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ p.1 + p.2),
        pathVisitProb N e p q * (eer e q * delr g q + ees e q * dels g q)) = 0 := by
  let Vlt := (omegaLe N).filter (fun u ↦ 2 ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ p.1 + p.2 - 1)
  let Vle := (omegaLe N).filter (fun u ↦ 2 ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ p.1 + p.2)
  let V3 := (omegaLe N).filter (fun u ↦ 3 ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ p.1 + p.2)
  have hp_leN := (mem_omegaLe_iff.mp hp).2; have hzero : ∑ q ∈ Vlt, (pathVisitProb N e p q -
      eer e (q.1 + 1, q.2) * pathVisitProb N e p (q.1 + 1, q.2) -
      ees e (q.1, q.2 + 1) * pathVisitProb N e p (q.1, q.2 + 1)) * g q = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      obtain ⟨_, hq2, _⟩ := Finset.mem_filter.mp hq
      rw [pathVisitProb_forward_step he hq2 (by intro h; subst h; omega)]; ring
  refine ⟨hzero, ?_⟩
  have hS1 : ∑ q ∈ Vlt, pathVisitProb N e p q * g q =
      (∑ q ∈ Vle, pathVisitProb N e p q * g q) - pathVisitProb N e p p * g p := by
    have hsub : Vlt ⊆ Vle := fun u hu ↦ by
      simp only [Vlt, Vle, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1, hu.2.2.trans (Nat.sub_le _ _)⟩
    have hp_mem : p ∈ Vle \ Vlt := by
      simp only [Vle, Vlt, Finset.mem_sdiff, Finset.mem_filter, hp, h2, le_rfl, and_self,
        true_and]; omega
    have hdiff : ∑ q ∈ Vle \ Vlt, pathVisitProb N e p q * g q = pathVisitProb N e p p * g p := by
      refine Finset.sum_eq_single p (fun q hq hqp ↦ ?_) (fun hnot ↦ absurd hp_mem hnot)
      rcases Finset.mem_sdiff.mp hq with ⟨hq1, hq2⟩
      simp only [Vle, Vlt, Finset.mem_filter] at hq1 hq2
      have hnot_lt : ¬ q.1 + q.2 ≤ p.1 + p.2 - 1 := fun h ↦ hq2 ⟨hq1.1, hq1.2.1, h⟩
      rw [pathVisitProb_eq_zero_of_sum_le_ne N e (by have := h2; omega) hqp, zero_mul]
    rw [← Finset.sum_sdiff hsub, hdiff]; ring
  have hS2 : ∑ q ∈ Vlt, eer e (q.1 + 1, q.2) * pathVisitProb N e p (q.1 + 1, q.2) * g q =
      ∑ u ∈ V3, pathVisitProb N e p u * (eer e u * g (u.1 - 1, u.2)) := by
    have hfilt : ∑ u ∈ V3.filter (fun u ↦ 1 ≤ u.1),
          pathVisitProb N e p u * (eer e u * g (u.1 - 1, u.2)) =
        ∑ u ∈ V3, pathVisitProb N e p u * (eer e u * g (u.1 - 1, u.2)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hu1; · rfl
      · rcases u with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
    rw [← hfilt]; exact Finset.sum_bij (fun q _ ↦ (q.1 + 1, q.2))
      (fun q hq ↦ by simp [Vlt, V3, mem_omegaLe_iff] at hq ⊢; have := h2; omega)
      (fun q₁ _ q₂ _ h ↦ by cases q₁; cases q₂; simp only [Prod.mk.injEq] at h ⊢; omega)
      (fun u hu ↦ ⟨(u.1 - 1, u.2), by simp [Vlt, V3, mem_omegaLe_iff] at hu ⊢; have := h2; omega,
        Prod.ext (by simp only [Finset.mem_filter] at hu; omega) rfl⟩) fun q _ ↦ by simp; ring
  have hS3 : ∑ q ∈ Vlt, ees e (q.1, q.2 + 1) * pathVisitProb N e p (q.1, q.2 + 1) * g q =
      ∑ u ∈ V3, pathVisitProb N e p u * (ees e u * g (u.1, u.2 - 1)) := by
    have hfilt : ∑ u ∈ V3.filter (fun u ↦ 1 ≤ u.2),
          pathVisitProb N e p u * (ees e u * g (u.1, u.2 - 1)) =
        ∑ u ∈ V3, pathVisitProb N e p u * (ees e u * g (u.1, u.2 - 1)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hu2; · rfl
      · rcases u with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
    rw [← hfilt]; exact Finset.sum_bij (fun q _ ↦ (q.1, q.2 + 1))
      (fun q hq ↦ by simp [Vlt, V3, mem_omegaLe_iff] at hq ⊢; have := h2; omega)
      (fun q₁ _ q₂ _ h ↦ by cases q₁; cases q₂; simp only [Prod.mk.injEq] at h ⊢; omega)
      (fun u hu ↦ ⟨(u.1, u.2 - 1), by simp [Vlt, V3, mem_omegaLe_iff] at hu ⊢; have := h2; omega,
        Prod.ext rfl (by simp only [Finset.mem_filter] at hu; omega)⟩) fun q _ ↦ by simp; ring
  have hpart : Vle = omegaEq 2 ∪ V3 := by
    ext u
    simp only [Vle, V3, Finset.mem_filter, Finset.mem_union, mem_omegaLe_iff, mem_omegaEq_iff]
    omega
  have hdisj : Disjoint (omegaEq 2) V3 := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
    simp only [V3, Finset.mem_filter, mem_omegaEq_iff] at hu1 hu2; omega
  have hgrad : ∀ u ∈ Vle, pathVisitProb N e p u * g u -
      pathVisitProb N e p u * (eer e u * g (u.1 - 1, u.2) + ees e u * g (u.1, u.2 - 1)) =
      pathVisitProb N e p u * (eer e u * delr g u + ees e u * dels g u) := fun u hu ↦ by
    obtain ⟨hu_om, hu2, _⟩ := Finset.mem_filter.mp hu
    have hr_del : eer e u * delr g u = eer e u * g u - eer e u * g (u.1 - 1, u.2) := by
      by_cases hu1 : 1 ≤ u.1
      · have hd := delr_succ_fst g (r := u.1 - 1) (s := u.2) (by omega)
        rw [Nat.sub_add_cancel hu1] at hd; rw [hd]; ring
      · rcases u with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
    have hs_del : ees e u * dels g u = ees e u * g u - ees e u * g (u.1, u.2 - 1) := by
      by_cases hu2' : 1 ≤ u.2
      · have hd := dels_succ_snd g (r := u.1) (s := u.2 - 1) (by omega)
        rw [Nat.sub_add_cancel hu2'] at hd; rw [hd]; ring
      · rcases u with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
    have hsum : (eer e u + ees e u) * g u = g u := by rw [eer_add_ees he hu_om hu2, one_mul]
    rw [hr_del, hs_del]; linear_combination -pathVisitProb N e p u * hsum
  have hgrad_sum : ∑ u ∈ Vle, pathVisitProb N e p u * (eer e u * delr g u + ees e u * dels g u) =
      (∑ u ∈ Vle, pathVisitProb N e p u * g u) -
        (∑ u ∈ omegaEq 2,
          pathVisitProb N e p u * (eer e u * g (u.1 - 1, u.2) + ees e u * g (u.1, u.2 - 1))) -
        (∑ u ∈ V3,
          pathVisitProb N e p u * (eer e u * g (u.1 - 1, u.2) + ees e u * g (u.1, u.2 - 1))) := by
    rw [← Finset.sum_congr rfl hgrad, Finset.sum_sub_distrib, hpart, Finset.sum_union hdisj,
      Finset.sum_union hdisj]; ring
  simp only [mul_add, Finset.sum_add_distrib] at hgrad_sum ⊢
  simp only [sub_mul, Finset.sum_sub_distrib, hS1, hS2, hS3] at hzero
  dsimp only [Vle] at hgrad_sum hzero; linarith

end Papers.arxiv_2609_29891
