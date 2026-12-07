module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07851.DoubleIntegratorOptimal
public import Papers.arxiv_2602_07851.InconsistentDR
public import Papers.arxiv_2602_07851.RegularizedDR

import Papers.arxiv_2602_07851.DoubleIntegratorAsymptotics
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relaxed Douglas--Rachford Algorithm for Infeasible `(PDI)` (Algorithm 1 & Section 4.2)

Specialization of the regularized Douglas--Rachford (DR) splitting scheme to the infeasible double
integrator optimal control problem `(PDI)` (`0 < a < a_c`) from Sections 4–4.2 (Algorithm 1,
eqs. (44)–(48), lines 750–921) of Burachik--Caldwell--Kaya--Moursi (*Best Approximation Optimal
Control for Infeasible Double Integrator and Douglas--Rachford Algorithm*, `arXiv:2602.07851v2`):

1. `diDRShadowDiff` and `diDRStep`: exact Hilbert-space step
   `T(u) = u + 2 λ (P_{diDynamicsSet}(2 P_{diBoxSet}(γ u) - u) - P_{diBoxSet}(γ u))`
   (Algorithm 1, Steps 2–4) and its equivalence `diDRStep_eq_relaxedDROpOne` with the swapped
   relaxed DR operator for `f = τ ι_{diDynamicsSet}` and `g = τ (ι_{diBoxSet} + (1/2) ‖·‖²)` with
   `γ = 1 / (τ + 1)` (eqs. (44)–(45)).
2. `tendsto_diDR_shadow_and_step`: strong `L²([0, 1])` convergence of the individual DR shadows
   `ũ^k = P_{diBoxSet}(γ u^k) → u_B^*` (Algorithm 1's returned box control) and
   `û^k = P_{diDynamicsSet}(2 ũ^k - u^k) → u_A^*`, together with the shadow difference
   `û^k - ũ^k → u_A^* - u_B^*` and step increment `u^{k+1} - u^k → 2 λ (u_A^* - u_B^*)`, for every
   `0 < a < a_c`, `γ ∈ (0, 1)`, `λ ∈ (0, 1)`, and arbitrary initial iterate `u⁰ ∈ L²([0, 1])`.
3. `drPrimalSet_di_eq_empty_of_switchingSol` and
   `counterexample_diCaseStudy_drPrimalSet_eq_empty`: in every interior-switching `(PDI)` regime
   (`t_s ∈ (0, 1)`, including the entire Section 4.2 case study `(0, 0, 1, 0)` for
   `a ∈ (0, 1 + √2)`), with `f = τ ι_A` and `g = τ (ι_B + (1/2) ‖·‖²)` (`τ > 0`), the shifted
   argmin sets `drShiftedArgmin f g = {u_A^*}` and `drShiftedArgmin g f = {u_B^*}` (Theorem 3's
   `argmin` set `Z` under the corrected minimal-displacement vector `drGapVec`) are nonempty, yet
   the subdifferential-sum primal attainment sets `drPrimalSet f g` and `drPrimalSet g f` required
   by `[Theorem 5.3]{incon2024}` (invoked in Theorem 3's proof) are empty in both operator orders;
   `tendsto_diDR_shadow_and_step` establishes individual shadow convergence directly without
   assuming `drPrimalSet ≠ ∅`.
4. `diCaseStudy_dr_convergence`: non-vacuous instantiation on the Section 4.2 benchmark
   `(s₀, sf, v₀, vf) = (0, 0, 1, 0)` with classical DR relaxation `λ = 1 / 2`, `γ = 0.95`, and
   `a ∈ (0, 1 + √2)` (in particular `a ∈ {0.1, 0.5, 1, 1.5, 2}`, Table 2).

## Main declarations

* `Papers.arxiv_2602_07851.diDRShadowDiff`,
  `Papers.arxiv_2602_07851.diDRStep`,
  `Papers.arxiv_2602_07851.diDRStep_eq_proj_form`,
  `Papers.arxiv_2602_07851.diDRStep_eq_relaxedDROpOne`
* `Papers.arxiv_2602_07851.tendsto_diDR_shadow_and_step`
* `Papers.arxiv_2602_07851.drPrimalSet_di_eq_empty_of_switchingSol`,
  `Papers.arxiv_2602_07851.counterexample_diCaseStudy_drPrimalSet_eq_empty`,
  `Papers.arxiv_2602_07851.counterexample_diCaseStudy_table2_drPrimalSet_eq_empty`
* `Papers.arxiv_2602_07851.diCaseStudy_dr_convergence`

## Source correspondence

* `infeasible_DI.tex`:
  * Section 4 (lines 750–799): eqs. (44)–(45), the regularized DR
    operator `T x = x + 2 λ (P_A(2 P_B(γ x) - x) - P_B(γ x))`, and Theorem 3.
  * Section 4.1 (lines 802–849): eqs. (47)–(48) and Algorithm 1.
  * Section 4.2 (lines 853–921, Table 2): numerical case study `(s₀, sf, v₀, vf) = (0, 0, 1, 0)`
    with `λ = 0.5`, `γ = 0.95`, and `a ∈ {0.1, 0.5, 1, 1.5, 2}`.
-/

public section

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2602_07851

section DIDouglasRachford

/-- Shadow difference `û - ũ = P_A(2 P_B(γ u) - u) - P_B(γ u)` for Algorithm 1 on `(PDI)`. -/
noncomputable def diDRShadowDiff (s₀ sf v₀ vf a γ : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  regDRShadowDiff (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ u

lemma diDRShadowDiff_def (s₀ sf v₀ vf a γ : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diDRShadowDiff s₀ sf v₀ vf a γ u =
      regDRShadowDiff (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ u := by
  unfold diDRShadowDiff; rfl

/-- One iteration `u^{k+1} = u^k + 2 λ (û^k - ũ^k)` of Algorithm 1 on `(PDI)`. -/
noncomputable def diDRStep (s₀ sf v₀ vf a γ lam : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  regDRStep (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ lam u

lemma diDRStep_def (s₀ sf v₀ vf a γ lam : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diDRStep s₀ sf v₀ vf a γ lam u =
      regDRStep (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ lam u := by
  unfold diDRStep; rfl

/-- Explicit projection form of `diDRStep` (Algorithm 1, Steps 2–4). -/
theorem diDRStep_eq_proj_form (s₀ sf v₀ vf a γ lam : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diDRStep s₀ sf v₀ vf a γ lam u =
      u + (2 * lam) •
        (Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf)
          ((2 : ℝ) • Metric.nearestPointProj (diBoxSet a) (γ • u) - u) -
          Metric.nearestPointProj (diBoxSet a) (γ • u)) := by
  unfold diDRStep; simp [regDRStep_apply, regDRShadowDiff_apply]

/-- Proximal-splitting equivalence (eqs. (44)–(45)): for `γ ∈ (0, 1)` and
`τ = (1 - γ) / γ`, `diDRStep` equals the relaxed DR operator for `f = τ ι_A` (equivalent to
`ι_A` for `τ > 0`) and `g = τ (ι_B + (1/2) ‖·‖²)`. -/
theorem diDRStep_eq_relaxedDROpOne (s₀ sf v₀ vf : ℝ) {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (lam : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    let τ : ℝ≥0 := ⟨(1 - γ) / γ, div_nonneg (sub_nonneg.mpr hγ.2.le) hγ.1.le⟩
    let f := fun x ↦ (τ : EReal) * MonotoneOperator.indicatorEReal (diDynamicsSet s₀ sf v₀ vf) x
    let g := fun x ↦ (τ : EReal) * halfSqIndicatorEReal (diBoxSet a) x
    diDRStep s₀ sf v₀ vf a γ lam u =
      relaxedDROpOne g f lam u := by
  intro τ f g
  have hτ_pos : 0 < τ := div_pos (sub_pos.mpr hγ.2) hγ.1
  have hγ_eq : γ = 1 / ((τ : ℝ) + 1) := by
    change γ = 1 / ((1 - γ) / γ + 1)
    field_simp [hγ.1.ne']; ring
  rw [diDRStep_eq_proj_form]
  exact (relaxedDROpOne_coe_mul_halfSq_indicator_eq (nonempty_diDynamicsSet s₀ sf v₀ vf)
    (isClosed_diDynamicsSet s₀ sf v₀ vf) (convex_diDynamicsSet s₀ sf v₀ vf)
    (nonempty_diBoxSet ha) (isClosed_diBoxSet a) (convex_diBoxSet a) hτ_pos hγ_eq lam u).symm

private lemma inner_affine_sub_eq_zero_di {s₀ sf v₀ vf c₁ c₂ : ℝ}
    {v p q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hp : p ∈ diDynamicsSet s₀ sf v₀ vf) (hq : q ∈ diDynamicsSet s₀ sf v₀ vf)
    (hv : v =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂) :
    ⟪v, q - p⟫_ℝ = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hint_lp : ∀ w : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      IntervalIntegrable w volume 0 1 := fun w ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((Lp.memLp w).integrable fact_one_le_two_ennreal.elim)
  have hae_ioc : ∀ {P : ℝ → Prop},
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), P t) → ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → P t := by
    intro P h
    rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [mem_diDynamicsSet_iff_integrals] at hq hp
  have hq₁ : ∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    calc ∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
      _ = ∫ t in (0 : ℝ)..1, (q t - p t) :=
          intervalIntegral.integral_congr_ae (hae_ioc (Lp.coeFn_sub q p))
      _ = 0 := by
          rw [intervalIntegral.integral_sub (hint_lp q) (hint_lp p), hq.1, hp.1, sub_self]
  have hq₂ : ∫ t in (0 : ℝ)..1,
      (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    calc ∫ t in (0 : ℝ)..1, (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
      _ = ∫ t in (0 : ℝ)..1, ((1 - t) * q t - (1 - t) * p t) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hae_ioc (Lp.coeFn_sub q p)] with t ht hmem
          rw [ht hmem, Pi.sub_apply]; ring
      _ = 0 := by
          rw [intervalIntegral.integral_sub ((hint_lp q).continuousOn_mul (by fun_prop))
            ((hint_lp p).continuousOn_mul (by fun_prop)), hq.2, hp.2, sub_self]
  have hqt : ∫ t in (0 : ℝ)..1,
      t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    have hsub : (fun t : ℝ ↦ t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) =
        fun t : ℝ ↦ (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t -
          (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t := by ext t; ring
    rw [hsub, intervalIntegral.integral_sub (hint_lp (q - p))
      ((hint_lp (q - p)).continuousOn_mul (by fun_prop)), hq₁, hq₂, sub_zero]
  rw [L2.inner_def, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_eq : (∫ t in (0 : ℝ)..1, ⟪v t, (q - p) t⟫_ℝ) =
      c₁ * (∫ t in (0 : ℝ)..1, t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) +
        c₂ * (∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) := by
    rw [← intervalIntegral.integral_const_mul c₁, ← intervalIntegral.integral_const_mul c₂,
      ← intervalIntegral.integral_add
        (((hint_lp (q - p)).continuousOn_mul (by fun_prop)).const_mul c₁)
        ((hint_lp (q - p)).const_mul c₂)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ioc hv] with t ht hmem
    rw [RCLike.inner_apply, conj_trivial, ht hmem]; ring
  rw [hint_eq, hqt, hq₁, mul_zero, mul_zero, add_zero]

private lemma exists_affine_gap_and_bangBang_of_infeasible {s₀ sf v₀ vf a : ℝ}
    (ha : 0 < a) (hac : a < diCritBound s₀ sf v₀ vf)
    {uA uB : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hp : IsDIBestApproxPair s₀ sf v₀ vf a (uA, uB)) :
    ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      (uA - uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂) ∧
      (uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diBangBangGap a c₁ c₂) := by
  by_cases hd : sf - s₀ = (v₀ + vf) / 2
  · obtain ⟨hv, _, hcase⟩ := diBestApprox_case_b hd ha hac
    obtain ⟨hub, hgap⟩ := hcase (uA, uB) hp
    set r := if a < vf - v₀ then a else -a
    refine ⟨0, vf - v₀ - r, Or.inr fun h0 ↦ ?_, ?_, ?_⟩
    · dsimp only [r] at h0
      split_ifs at h0 with hlt
      · linarith
      · have hgt : vf - v₀ < -a := by
          rw [diCritBound_eq_of_half_sum hd] at hac
          rcases abs_cases (vf - v₀) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        linarith
    · simpa using hgap
    · filter_upwards [hub] with t ht
      rw [ht, diBangBangGap_apply, zero_mul, zero_add]
      dsimp only [r]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2; linarith
      · exfalso; apply h1
        rw [diCritBound_eq_of_half_sum hd] at hac
        rcases abs_cases (vf - v₀) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
      · rfl
  · by_cases hv : v₀ = vf
    · obtain ⟨hsol, _, hcase⟩ := diBestApprox_case_aii hd hv ha hac
      obtain ⟨hub, hgap⟩ := hcase (uA, uB) hp
      set r := if 4 * (vf + s₀ - sf) < -a then a else -a
      set c₁ := 12 * (vf + s₀ - sf) + 3 * r
      have hc₁_ne : c₁ ≠ 0 := (isDISwitchingSol_iff.mp hsol).1
      have hsign : r = -Real.sign c₁ * a := by
        dsimp only [c₁, r]
        split_ifs with hlt
        · have hneg : 12 * (vf + s₀ - sf) + 3 * a < 0 := by linarith
          rw [Real.sign_of_neg hneg]; ring
        · have hpos : 0 < 12 * (vf + s₀ - sf) + 3 * (-a) := by
            rw [diCritBound_eq_of_v_eq hv] at hac
            rcases abs_cases (vf + s₀ - sf) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          rw [Real.sign_of_pos hpos]; ring
      have hprod1 : c₁ * (-c₁ * (1 / 2)) < 0 := by
        have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁_ne
        nlinarith
      have hprod2 : (-c₁ * (1 / 2)) * (c₁ + (-c₁ * (1 / 2))) ≤ 0 := by
        have : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
        nlinarith
      have hts_eq : -(-c₁ * (1 / 2)) / c₁ = 1 / 2 := by field_simp [hc₁_ne]
      have hs2_eq : Real.sign (-c₁ * (1 / 2)) = -Real.sign c₁ := by
        rcases lt_or_gt_of_ne hc₁_ne with h | h
        · rw [Real.sign_of_neg h, Real.sign_of_pos (by linarith)]; ring
        · rw [Real.sign_of_pos h, Real.sign_of_neg (by linarith)]
      refine ⟨c₁, -c₁ * (1 / 2), Or.inl hc₁_ne, ?_, ?_⟩
      · filter_upwards [hgap] with t ht; rw [ht]; ring
      · filter_upwards [hub, diBangBangGap_ae_eq_diSingleSwitch (a := a) hprod1 hprod2]
          with t ht hbb
        rw [ht, hsign, hbb, hs2_eq, hts_eq]
    · by_cases h1 : a ≤ min (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf)
      · obtain ⟨_, hcase⟩ := diBestApprox_case_ai_const_upper hd hv ha hac h1
        obtain ⟨hub, hgap⟩ := hcase (uA, uB) hp
        set c₁ := diUncRight s₀ sf v₀ vf - diUncLeft s₀ sf v₀ vf
        set c₂ := diUncLeft s₀ sf v₀ vf - a
        have hc₁_ne : c₁ ≠ 0 := by
          intro h0
          apply hd
          dsimp only [c₁] at h0
          rw [diUncLeft_def, diUncRight_def] at h0
          linarith
        refine ⟨c₁, c₂, Or.inl hc₁_ne, ?_, ?_⟩
        · filter_upwards [hgap] with t ht; rw [ht]
        · filter_upwards [hub, ae_restrict_mem measurableSet_Icc] with t ht ht_icc
          rw [ht, diBangBangGap_apply]
          have hpos : 0 ≤ c₁ * t + c₂ := by
            have hL1 : a ≤ diUncRight s₀ sf v₀ vf := h1.trans (min_le_right _ _)
            have hL0 : a ≤ diUncLeft s₀ sf v₀ vf := h1.trans (min_le_left _ _)
            have heq : c₁ * t + c₂ =
                (1 - t) * (diUncLeft s₀ sf v₀ vf - a) + t * (diUncRight s₀ sf v₀ vf - a) := by
              dsimp only [c₁, c₂]; ring
            rw [heq]
            nlinarith [ht_icc.1, ht_icc.2]
          simp only [hpos, ↓reduceIte]
      · by_cases h2 : max (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ≤ -a
        · obtain ⟨_, hcase⟩ := diBestApprox_case_ai_const_lower hd hv ha hac h2
          obtain ⟨hub, hgap⟩ := hcase (uA, uB) hp
          set c₁ := diUncRight s₀ sf v₀ vf - diUncLeft s₀ sf v₀ vf
          set c₂ := diUncLeft s₀ sf v₀ vf + a
          have hc₁_ne : c₁ ≠ 0 := by
            intro h0
            apply hd
            dsimp only [c₁] at h0
            rw [diUncLeft_def, diUncRight_def] at h0
            linarith
          have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
          have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
          refine ⟨c₁, c₂, Or.inl hc₁_ne, ?_, ?_⟩
          · filter_upwards [hgap] with t ht; rw [ht]
          · filter_upwards [hub, ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae hne0, ae_restrict_of_ae hne1] with t ht ht_icc ht0 ht1
            rw [ht, diBangBangGap_apply]
            have hneg : c₁ * t + c₂ < 0 := by
              have hL1 : diUncRight s₀ sf v₀ vf + a ≤ 0 := by linarith [(le_max_right _ _).trans h2]
              have hL0 : diUncLeft s₀ sf v₀ vf + a ≤ 0 := by linarith [(le_max_left _ _).trans h2]
              have hnot_both : diUncLeft s₀ sf v₀ vf + a < 0 ∨ diUncRight s₀ sf v₀ vf + a < 0 := by
                rcases lt_or_eq_of_le hL0 with hlt0 | heq0
                · exact Or.inl hlt0
                · right
                  have hne_LR : diUncLeft s₀ sf v₀ vf ≠ diUncRight s₀ sf v₀ vf := by
                    intro hsame; apply hc₁_ne; dsimp only [c₁]; linarith
                  exact lt_of_le_of_ne hL1 fun h ↦ hne_LR (by linarith)
              have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 ht0.symm
              have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_icc.2 ht1)
              have heq : c₁ * t + c₂ =
                  (1 - t) * (diUncLeft s₀ sf v₀ vf + a) + t * (diUncRight s₀ sf v₀ vf + a) := by
                dsimp only [c₁, c₂]; ring
              rw [heq]
              rcases hnot_both with hlt0 | hlt1
              · nlinarith
              · nlinarith
            simp only [not_le.mpr hneg, ↓reduceIte]
        · obtain ⟨⟨⟨ts, c₁⟩, ⟨hts, hsol⟩, _⟩, _, hcase⟩ :=
            diBestApprox_case_ai_switch hd hv ha hac h1 h2
          obtain ⟨hub, hgap⟩ := hcase ts c₁ hts hsol (uA, uB) hp
          have hc₁_ne : c₁ ≠ 0 := (isDISwitchingSol_iff.mp hsol).1
          have hprod1 : c₁ * (-c₁ * ts) < 0 := by
            have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁_ne
            nlinarith [hts.1]
          have hprod2 : (-c₁ * ts) * (c₁ + (-c₁ * ts)) ≤ 0 := by
            have : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
            nlinarith [hts.1, hts.2]
          have hts_eq : -(-c₁ * ts) / c₁ = ts := by field_simp [hc₁_ne]
          have hs2_eq : Real.sign (-c₁ * ts) = -Real.sign c₁ := by
            rcases lt_or_gt_of_ne hc₁_ne with h | h
            · rw [Real.sign_of_neg h, Real.sign_of_pos (by nlinarith [hts.1])]; ring
            · rw [Real.sign_of_pos h, Real.sign_of_neg (by nlinarith [hts.1])]
          refine ⟨c₁, -c₁ * ts, Or.inl hc₁_ne, ?_, ?_⟩
          · filter_upwards [hgap] with t ht; rw [ht]; ring
          · filter_upwards [hub, diBangBangGap_ae_eq_diSingleSwitch (a := a) hprod1 hprod2]
              with t ht hbb
            rw [ht, hbb, hs2_eq, hts_eq]

private lemma measure_abs_affine_le_bound {c₁ c₂ : ℝ} (_hne : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    (volume.restrict (Icc (0 : ℝ) 1)) {t : ℝ | |c₁ * t + c₂| ≤ δ} ≤
      ENNReal.ofReal (if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁|) := by
  by_cases hc₁ : c₁ = 0
  · subst hc₁
    simp only [zero_mul, zero_add, ↓reduceIte]
    split_ifs with hle
    · rw [Measure.restrict_apply (measurableSet_le measurable_const measurable_const)]
      refine (measure_mono inter_subset_right).trans ?_
      rw [Real.volume_Icc]; norm_num
    · have hempty : {t : ℝ | |c₂| ≤ δ} = ∅ := by ext t; simp [hle]
      rw [hempty, measure_empty]; simp
  · simp only [hc₁, ↓reduceIte]
    have habs_pos : 0 < |c₁| := abs_pos.mpr hc₁
    have hsub : {t : ℝ | |c₁ * t + c₂| ≤ δ} ⊆
        Icc (min ((-δ - c₂) / c₁) ((δ - c₂) / c₁))
            (max ((-δ - c₂) / c₁) ((δ - c₂) / c₁)) := by
      intro t ht
      rw [mem_ofPred_eq, abs_le] at ht
      rcases lt_or_gt_of_ne hc₁ with hneg | hpos
      · rw [min_eq_right, max_eq_left]
        · have hc : t * c₁ = c₁ * t := mul_comm t c₁
          constructor
          · have h2 : t * c₁ ≤ δ - c₂ := by linarith [ht.2, hc]
            exact (div_le_iff_of_neg hneg).mpr h2
          · have h1 : -δ - c₂ ≤ t * c₁ := by linarith [ht.1, hc]
            exact (le_div_iff_of_neg hneg).mpr h1
        · exact div_le_div_of_nonpos_of_le hneg.le (by linarith)
        · exact div_le_div_of_nonpos_of_le hneg.le (by linarith)
      · rw [min_eq_left, max_eq_right]
        · exact ⟨(div_le_iff₀ hpos).mpr (by linarith [ht.1]),
            (le_div_iff₀ hpos).mpr (by linarith [ht.2])⟩
        · exact div_le_div_of_nonneg_right (by linarith) hpos.le
        · exact div_le_div_of_nonneg_right (by linarith) hpos.le
    rw [Measure.restrict_apply' (μ := volume) measurableSet_Icc]
    refine (measure_mono (inter_subset_left.trans hsub)).trans ?_
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases lt_or_gt_of_ne hc₁ with hneg | hpos
    · rw [min_eq_right (div_le_div_of_nonpos_of_le hneg.le (by linarith)),
        max_eq_left (div_le_div_of_nonpos_of_le hneg.le (by linarith)), abs_of_neg hneg]
      have heq : (-δ - c₂) / c₁ - (δ - c₂) / c₁ = 2 * δ / (-c₁) := by
        field_simp [hneg.ne]; ring
      rw [heq]
    · rw [min_eq_left (div_le_div_of_nonneg_right (by linarith) hpos.le),
        max_eq_right (div_le_div_of_nonneg_right (by linarith) hpos.le), abs_of_pos hpos]
      have heq : (δ - c₂) / c₁ - (-δ - c₂) / c₁ = 2 * δ / c₁ := by
        field_simp [hpos.ne']; ring
      rw [heq]

private lemma nearestPointProj_diDynamicsSet_ray_eq {s₀ sf v₀ vf c₁ c₂ : ℝ}
    {uA_star uB_star : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (huA : uA_star ∈ diDynamicsSet s₀ sf v₀ vf)
    (hv_ae : uA_star - uB_star =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂)
    (M : ℝ) :
    Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf)
      ((2 : ℝ) • uB_star - (uB_star + M • (uA_star - uB_star))) = uA_star := by
  have hunp : (2 : ℝ) • uB_star - (uB_star + M • (uA_star - uB_star)) ∈
      Metric.unpSet (diDynamicsSet s₀ sf v₀ vf) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_diDynamicsSet s₀ sf v₀ vf)
      (isClosed_diDynamicsSet s₀ sf v₀ vf) (convex_diDynamicsSet s₀ sf v₀ vf)]
    exact mem_univ _
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_diDynamicsSet s₀ sf v₀ vf)]
  refine ⟨huA, fun q hq ↦ ?_⟩
  have horth_ae : ((2 : ℝ) • uB_star - (uB_star + M • (uA_star - uB_star))) - uA_star =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ (-(M + 1) * c₁) * t + (-(M + 1) * c₂) := by
    have hsub : ((2 : ℝ) • uB_star - (uB_star + M • (uA_star - uB_star))) - uA_star =
        -(M + 1) • (uA_star - uB_star) := by module
    filter_upwards [hv_ae, Lp.coeFn_smul (-(M + 1)) (uA_star - uB_star)] with t hvt hsm
    rw [hsub, hsm, Pi.smul_apply, smul_eq_mul, hvt]; ring
  exact (inner_affine_sub_eq_zero_di huA hq horth_ae).le

private lemma norm_nearestPointProj_diBoxSet_ray_sub_sq_le {a γ c₁ c₂ M : ℝ}
    (ha : 0 < a) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M)
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {uA_star uB_star : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hv_ae : uA_star - uB_star =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂)
    (hub_ae : uB_star =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diBangBangGap a c₁ c₂) :
    let δ := ((1 - γ) * a) / (γ * M)
    ‖Metric.nearestPointProj (diBoxSet a) (γ • (uB_star + M • (uA_star - uB_star))) -
      uB_star‖ ^ 2 ≤
      4 * a ^ 2 * (if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁|) := by
  intro δ
  have hδ_pos : 0 < δ := div_pos (mul_pos (sub_pos.mpr hγ.2) ha) (mul_pos hγ.1 hM)
  let yM := uB_star + M • (uA_star - uB_star)
  let pB := Metric.nearestPointProj (diBoxSet a) (γ • yM)
  have hpB_ae := nearestPointProj_diBoxSet_ae_eq ha.le (γ • yM)
  let E : Set ℝ := {t : ℝ | |c₁ * t + c₂| ≤ δ}
  have hagree : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∉ E → (pB - uB_star) t = 0 := by
    filter_upwards [hpB_ae, hub_ae, hv_ae, Lp.coeFn_sub pB uB_star,
      Lp.coeFn_smul γ yM, Lp.coeFn_add uB_star (M • (uA_star - uB_star)),
      Lp.coeFn_smul M (uA_star - uB_star)] with t hpB hub hvt hsub hγy hadd hMv htE
    rw [hsub, Pi.sub_apply, hpB, hγy, Pi.smul_apply, hadd, Pi.add_apply, hMv,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, hub, hvt, diBangBangGap_apply]
    have hgt : δ < |c₁ * t + c₂| := not_le.mp htE
    have hmul_gt : (1 - γ) * a < γ * M * |c₁ * t + c₂| := by
      have := (div_lt_iff₀ (mul_pos hγ.1 hM)).mp hgt; linarith
    by_cases hpos : 0 ≤ c₁ * t + c₂
    · rw [abs_of_nonneg hpos] at hmul_gt
      have hge : a ≤ γ * (a + M * (c₁ * t + c₂)) := by linarith
      simp only [hpos, hge, ↓reduceIte, sub_self]
    · have hneg : c₁ * t + c₂ < 0 := not_le.mp hpos
      rw [abs_of_neg hneg] at hmul_gt
      have hle : γ * (-a + M * (c₁ * t + c₂)) ≤ -a := by linarith
      have hnle : ¬(a ≤ γ * (-a + M * (c₁ * t + c₂))) := by linarith
      simp only [hpos, hnle, hle, ↓reduceIte, sub_self]
  have hsq_le : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖(pB - uB_star) t‖ ^ 2 ≤ E.indicator (fun _ ↦ 4 * a ^ 2) t := by
    filter_upwards [hagree, hpB_ae, hub_ae, Lp.coeFn_sub pB uB_star] with t hag hpB hub hsub
    by_cases htE : t ∈ E
    · rw [Set.indicator_of_mem htE, hsub, Pi.sub_apply, hpB, hub, diBangBangGap_apply,
        Real.norm_eq_abs, sq_abs]
      split_ifs <;> nlinarith [ha]
    · rw [Set.indicator_of_notMem htE, hag htE, norm_zero, sq, mul_zero]
  have hnorm_sq : ‖pB - uB_star‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖(pB - uB_star) t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
  rw [hnorm_sq]
  have hmeasE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hint_ind : IntegrableOn (E.indicator (fun _ ↦ (4 * a ^ 2 : ℝ))) (Ioc 0 1) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hmeasE
  have hint_lhs : IntegrableOn (fun t ↦ ‖(pB - uB_star) t‖ ^ 2) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (Lp.memLp (pB - uB_star)).norm.integrable_sq)
  have hsq_Ioc : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      ‖(pB - uB_star) t‖ ^ 2 ≤ E.indicator (fun _ ↦ 4 * a ^ 2) t := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hle_int := integral_mono_ae hint_lhs hint_ind hsq_Ioc
  rw [← intervalIntegral.integral_of_le zero_le_one] at hle_int
  rw [integral_indicator hmeasE, setIntegral_const, smul_eq_mul,
    Measure.real, Measure.restrict_apply hmeasE] at hle_int
  have hmeas_le := measure_abs_affine_le_bound hne hδ_pos
  rw [Measure.restrict_apply hmeasE] at hmeas_le
  have hvol_mono : volume.real (E ∩ Ioc 0 1) ≤ volume.real (E ∩ Icc 0 1) :=
    ENNReal.toReal_mono
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
      (measure_mono (inter_subset_inter_right _ Ioc_subset_Icc_self))
  have hδ_nn : 0 ≤ δ := hδ_pos.le
  have hbound_nn : 0 ≤ (if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁|) := by
    split_ifs <;> positivity
  have hreal_le : volume.real (E ∩ Ioc 0 1) ≤
      if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁| := by
    refine hvol_mono.trans ?_
    rw [Measure.real, ← ENNReal.toReal_ofReal hbound_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  calc ∫ t in (0 : ℝ)..1, ‖(pB - uB_star) t‖ ^ 2
    _ ≤ volume.real (E ∩ Ioc 0 1) * (4 * a ^ 2) := hle_int
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hreal_le (by positivity)

private lemma norm_sub_diBangBangGap_sq_le {s₀ sf v₀ vf a c₁ c₂ δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {uA_star uB_star p q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (huA : uA_star ∈ diDynamicsSet s₀ sf v₀ vf)
    (hp : p ∈ diDynamicsSet s₀ sf v₀ vf)
    (hq : q ∈ diBoxSet a)
    (hv_ae : uA_star - uB_star =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂)
    (hub_ae : uB_star =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diBangBangGap a c₁ c₂) :
    ‖q - uB_star‖ ^ 2 ≤
      4 * a ^ 2 * (if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁|) +
        (2 * a / δ) * ⟪uA_star - uB_star, (p - q) - (uA_star - uB_star)⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  set v_star := uA_star - uB_star
  let E : Set ℝ := {t : ℝ | |c₁ * t + c₂| ≤ δ}
  have horth : ⟪v_star, p - uA_star⟫_ℝ = 0 := inner_affine_sub_eq_zero_di huA hp hv_ae
  have hinner_eq : ⟪v_star, (p - q) - v_star⟫_ℝ = ⟪v_star, uB_star - q⟫_ℝ := by
    rw [show (p - q) - v_star = (p - uA_star) + (uB_star - q) by dsimp only [v_star]; abel,
      inner_add_right, horth, zero_add]
  rw [hinner_eq]
  have hpt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖(q - uB_star) t‖ ^ 2 ≤
        E.indicator (fun _ ↦ 4 * a ^ 2) t + (2 * a / δ) * ⟪v_star t, (uB_star - q) t⟫_ℝ := by
    filter_upwards [mem_diBoxSet_iff.mp hq, hv_ae, hub_ae, Lp.coeFn_sub q uB_star,
        Lp.coeFn_sub uB_star q]
      with t hqt hvt hub hqu hbu
    rw [hqu, Pi.sub_apply, hbu, Pi.sub_apply, hub, hvt, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs, diBangBangGap_apply]
    obtain ⟨hq_lo, hq_hi⟩ := abs_le.mp hqt
    have hprod_nn : 0 ≤ ((if 0 ≤ c₁ * t + c₂ then a else -a) - q t) * (c₁ * t + c₂) := by
      split_ifs with h0
      · exact mul_nonneg (sub_nonneg.mpr hq_hi) h0
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq_lo) (not_le.mp h0).le
    by_cases htE : t ∈ E
    · rw [Set.indicator_of_mem htE]
      have h4 : (q t - if 0 ≤ c₁ * t + c₂ then a else -a) ^ 2 ≤ 4 * a ^ 2 := by
        split_ifs <;> nlinarith
      have hterm_nn : 0 ≤ (2 * a / δ) *
          (((if 0 ≤ c₁ * t + c₂ then a else -a) - q t) * (c₁ * t + c₂)) :=
        mul_nonneg (by positivity) hprod_nn
      linarith
    · rw [Set.indicator_of_notMem htE, zero_add]
      have hgt : δ < |c₁ * t + c₂| := not_le.mp htE
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hgt
        have h1 : (q t - a) ^ 2 ≤ 2 * a * (a - q t) := by nlinarith
        have h2 : a - q t ≤ ((c₁ * t + c₂) / δ) * (a - q t) :=
          le_mul_of_one_le_left (by linarith) ((one_le_div hδ).mpr hgt.le)
        calc (q t - a) ^ 2
          _ ≤ 2 * a * (a - q t) := h1
          _ ≤ 2 * a * (((c₁ * t + c₂) / δ) * (a - q t)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 * a / δ) * ((a - q t) * (c₁ * t + c₂)) := by ring
      · have hneg : c₁ * t + c₂ < 0 := not_le.mp h0
        rw [abs_of_neg hneg] at hgt
        have h1 : (q t - -a) ^ 2 ≤ 2 * a * (q t + a) := by nlinarith
        have h2 : q t + a ≤ (-(c₁ * t + c₂) / δ) * (q t + a) :=
          le_mul_of_one_le_left (by linarith) ((one_le_div hδ).mpr hgt.le)
        calc (q t - -a) ^ 2
          _ ≤ 2 * a * (q t + a) := h1
          _ ≤ 2 * a * ((-(c₁ * t + c₂) / δ) * (q t + a)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 * a / δ) * ((-a - q t) * (c₁ * t + c₂)) := by ring
  have hmeasE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hint_lhs : Integrable (fun t ↦ ‖(q - uB_star) t‖ ^ 2)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (Lp.memLp (q - uB_star)).norm.integrable_sq
  have hint_ind : Integrable (E.indicator (fun _ ↦ (4 * a ^ 2 : ℝ)))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (integrable_const (4 * a ^ 2 : ℝ)).indicator hmeasE
  have hint_inn : Integrable (fun t ↦ (2 * a / δ) * ⟪v_star t, (uB_star - q) t⟫_ℝ)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (L2.integrable_inner (𝕜 := ℝ) v_star (uB_star - q)).const_mul (2 * a / δ)
  have hnorm_sq : ‖q - uB_star‖ ^ 2 =
      ∫ t, ‖(q - uB_star) t‖ ^ 2 ∂volume.restrict (Icc (0 : ℝ) 1) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
  have hint_rhs : Integrable
      (fun t ↦ E.indicator (fun _ ↦ (4 * a ^ 2 : ℝ)) t +
        (2 * a / δ) * ⟪v_star t, (uB_star - q) t⟫_ℝ)
      (volume.restrict (Icc (0 : ℝ) 1)) := hint_ind.add hint_inn
  have hle_int := integral_mono_ae hint_lhs hint_rhs hpt
  rw [← hnorm_sq, integral_add hint_ind hint_inn, integral_indicator hmeasE, setIntegral_const,
    smul_eq_mul, Measure.real, integral_const_mul, ← L2.inner_def] at hle_int
  have hmeas_le := measure_abs_affine_le_bound hne hδ
  have hbound_nn : 0 ≤ (if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁|) := by
    split_ifs <;> positivity
  have hreal_le : (volume.restrict (Icc (0 : ℝ) 1) E).toReal ≤
      if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁| := by
    rw [← ENNReal.toReal_ofReal hbound_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  have hmul_le : (volume.restrict (Icc (0 : ℝ) 1) E).toReal * (4 * a ^ 2) ≤
      4 * a ^ 2 * (if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁|) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hreal_le (by positivity)
  linarith

/-- **Strong $L^2([0, 1])$ Convergence of Algorithm 1 for Infeasible `(PDI)`**: whenever
`0 < a < a_c`, `γ ∈ (0, 1)`, and `λ ∈ (0, 1)`, for the unique best approximation pair
`(u_A^*, u_B^*)` of `(PDI)` and every initial iterate `u⁰ ∈ L²([0, 1])`, the individual DR shadows
`ũ^k = P_B(γ u^k)` (Algorithm 1's returned control) and `û^k = P_A(2 ũ^k - u^k)` converge strongly
in `L²([0, 1])` to `u_B^*` and `u_A^*`, the shadow difference `û^k - ũ^k` converges strongly to
`u_A^* - u_B^*`, and the step increment `u^{k+1} - u^k` converges strongly to
`2 λ (u_A^* - u_B^*)`. -/
theorem tendsto_diDR_shadow_and_step {s₀ sf v₀ vf a γ lam : ℝ}
    (ha : 0 < a) (hac : a < diCritBound s₀ sf v₀ vf)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {uA_star uB_star : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hbest : IsDIBestApproxPair s₀ sf v₀ vf a (uA_star, uB_star))
    (u₀ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Tendsto (fun k : ℕ ↦
        Metric.nearestPointProj (diBoxSet a)
          (γ • (diDRStep s₀ sf v₀ vf a γ lam)^[k] u₀))
      atTop (𝓝 uB_star) ∧
    Tendsto (fun k : ℕ ↦
        Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf)
          ((2 : ℝ) • Metric.nearestPointProj (diBoxSet a)
            (γ • (diDRStep s₀ sf v₀ vf a γ lam)^[k] u₀) -
            (diDRStep s₀ sf v₀ vf a γ lam)^[k] u₀))
      atTop (𝓝 uA_star) ∧
    Tendsto (fun k : ℕ ↦ diDRShadowDiff s₀ sf v₀ vf a γ ((diDRStep s₀ sf v₀ vf a γ lam)^[k] u₀))
      atTop (𝓝 (uA_star - uB_star)) ∧
    Tendsto (fun k : ℕ ↦ (diDRStep s₀ sf v₀ vf a γ lam)^[k + 1] u₀ -
      (diDRStep s₀ sf v₀ vf a γ lam)^[k] u₀)
      atTop (𝓝 ((2 * lam) • (uA_star - uB_star))) := by
  have hA_ne := nonempty_diDynamicsSet s₀ sf v₀ vf
  have hA_cl := isClosed_diDynamicsSet s₀ sf v₀ vf
  have hA_cv := convex_diDynamicsSet s₀ sf v₀ vf
  have hB_ne := nonempty_diBoxSet ha.le
  have hB_cl := isClosed_diBoxSet a
  have hB_cv := convex_diBoxSet a
  have hbest' := isDIBestApproxPair_iff.mp hbest
  have hv_mem : uA_star - uB_star ∈ closure (diDynamicsSet s₀ sf v₀ vf - diBoxSet a) :=
    subset_closure ⟨uA_star, hbest'.1, uB_star, hbest'.2.1, rfl⟩
  have hv_min : ∀ w ∈ diDynamicsSet s₀ sf v₀ vf - diBoxSet a, ‖uA_star - uB_star‖ ≤ ‖w‖ := by
    rintro w ⟨wA, hwA, wB, hwB, rfl⟩
    exact le_of_sq_le_sq (by linarith [hbest'.2.2 wA hwA wB hwB]) (norm_nonneg _)
  obtain ⟨c₁, c₂, hne, hv_ae, hub_ae⟩ := exists_affine_gap_and_bangBang_of_infeasible ha hac hbest
  have hPA_lip :=
    (isFirmlyNonexpansive_nearestPointProj_smul hA_ne hA_cl hA_cv
      ⟨zero_lt_one, le_rfl⟩).lipschitzWith_one
  have hdiff_bound : ∀ {M : ℝ}, 0 < M →
      ‖regDRShadowDiff (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ
          (uB_star + M • (uA_star - uB_star)) - (uA_star - uB_star)‖ ≤
        3 * ‖Metric.nearestPointProj (diBoxSet a)
          (γ • (uB_star + M • (uA_star - uB_star))) - uB_star‖ := by
    intro M _
    set yM := uB_star + M • (uA_star - uB_star)
    set pB := Metric.nearestPointProj (diBoxSet a) (γ • yM)
    have hsplit : regDRShadowDiff (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ yM -
        (uA_star - uB_star) =
        (Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • pB - yM) -
          Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • uB_star - yM)) -
        (pB - uB_star) := by
      rw [regDRShadowDiff_apply, nearestPointProj_diDynamicsSet_ray_eq hbest'.1 hv_ae M]
      dsimp only [yM, pB]; module
    rw [hsplit]
    have hlip : ‖Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • pB - yM) -
        Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • uB_star - yM)‖ ≤
        2 * ‖pB - uB_star‖ := by
      have hd := hPA_lip.dist_le_mul ((2 : ℝ) • pB - yM) ((2 : ℝ) • uB_star - yM)
      rw [one_smul, one_smul, dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
        show ((2 : ℝ) • pB - yM) - ((2 : ℝ) • uB_star - yM) = (2 : ℝ) • (pB - uB_star) by module,
        norm_smul, Real.norm_ofNat] at hd
      exact hd
    calc ‖(Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • pB - yM) -
          Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • uB_star - yM)) -
          (pB - uB_star)‖
      _ ≤ ‖Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • pB - yM) -
            Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • uB_star - yM)‖ +
          ‖pB - uB_star‖ := norm_sub_le _ _
      _ ≤ 2 * ‖pB - uB_star‖ + ‖pB - uB_star‖ := by gcongr
      _ = 3 * ‖pB - uB_star‖ := by ring
  have hv_approx : ∀ ε > 0, ∃ y : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      ‖regDRShadowDiff (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ y -
        (uA_star - uB_star)‖ < ε := by
    intro ε hε
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
    by_cases hc₁ : c₁ = 0
    · have hc₂ : c₂ ≠ 0 := hne.resolve_left (not_not.mpr hc₁)
      have hc₂_pos : 0 < |c₂| := abs_pos.mpr hc₂
      let M : ℝ := ((1 - γ) * a) / (γ * |c₂|) + 1
      have hM : 0 < M := add_pos (div_pos (mul_pos h1γ ha) (mul_pos hγ.1 hc₂_pos)) zero_lt_one
      have hnot_le : ¬(|c₂| ≤ ((1 - γ) * a) / (γ * M)) := by
        rw [not_le, div_lt_iff₀ (mul_pos hγ.1 hM)]
        have : (1 - γ) * a < γ * M * |c₂| := by
          dsimp only [M]
          calc (1 - γ) * a
            _ = γ * (((1 - γ) * a) / (γ * |c₂|)) * |c₂| := by
                field_simp [hγ.1.ne', hc₂_pos.ne']
            _ < γ * (((1 - γ) * a) / (γ * |c₂|) + 1) * |c₂| := by
                nlinarith [hγ.1, hc₂_pos]
        linarith
      have hsq := norm_nearestPointProj_diBoxSet_ray_sub_sq_le ha hγ hM hne hv_ae hub_ae
      simp only [hc₁, ↓reduceIte, hnot_le, mul_zero] at hsq
      have hpB0 : ‖Metric.nearestPointProj (diBoxSet a)
          (γ • (uB_star + M • (uA_star - uB_star))) - uB_star‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      refine ⟨uB_star + M • (uA_star - uB_star), ?_⟩
      linarith [hdiff_bound hM, hpB0]
    · have habs_pos : 0 < |c₁| := abs_pos.mpr hc₁
      let C : ℝ := 4 * a ^ 2 * (2 * ((1 - γ) * a) / (γ * |c₁|))
      have hC_nn : 0 ≤ C := by
        dsimp only [C]
        exact mul_nonneg (by positivity)
          (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg h1γ.le ha.le))
            (mul_nonneg hγ.1.le habs_pos.le))
      let M : ℝ := 9 * C / (ε ^ 2) + 1
      have hM : 0 < M :=
        add_pos_of_nonneg_of_pos
          (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hC_nn) (sq_nonneg ε))
          zero_lt_one
      have hsq := norm_nearestPointProj_diBoxSet_ray_sub_sq_le ha hγ hM hne hv_ae hub_ae
      simp only [hc₁, ↓reduceIte] at hsq
      have hsq_eq : 4 * a ^ 2 * (2 * (((1 - γ) * a) / (γ * M)) / |c₁|) = C / M := by
        dsimp only [C]; field_simp [hγ.1.ne', habs_pos.ne', hM.ne']
      rw [hsq_eq] at hsq
      have hlt_eps : 3 * ‖Metric.nearestPointProj (diBoxSet a)
          (γ • (uB_star + M • (uA_star - uB_star))) - uB_star‖ < ε := by
        have hsq9 : (3 * ‖Metric.nearestPointProj (diBoxSet a)
            (γ • (uB_star + M • (uA_star - uB_star))) - uB_star‖) ^ 2 < ε ^ 2 := by
          have hCM : 9 * (C / M) < ε ^ 2 := by
            rw [mul_div_assoc', div_lt_iff₀ hM]
            have hM_gt : 9 * C / ε ^ 2 < M := by dsimp only [M]; linarith
            have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hM_gt
            linarith
          nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq9
      exact ⟨uB_star + M • (uA_star - uB_star), (hdiff_bound hM).trans_lt hlt_eps⟩
  obtain ⟨hsh, hst⟩ := tendsto_regularizedDR_shadow_sub hA_ne hA_cl hA_cv hB_ne hB_cl hB_cv
    ⟨hγ.1, hγ.2.le⟩ hlam hv_mem hv_min hv_approx u₀
  let u : ℕ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun k ↦ (diDRStep s₀ sf v₀ vf a γ lam)^[k] u₀
  let uTilde : ℕ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun k ↦ Metric.nearestPointProj (diBoxSet a) (γ • u k)
  let uHat : ℕ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun k ↦ Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) ((2 : ℝ) • uTilde k - u k)
  have huTilde_mem (k : ℕ) : uTilde k ∈ diBoxSet a :=
    Metric.nearestPointProj_mem_of_mem_unpSet
      ((Metric.unpSet_eq_univ_of_isClosed_convex hB_ne hB_cl hB_cv) ▸ mem_univ _)
  have huHat_mem (k : ℕ) : uHat k ∈ diDynamicsSet s₀ sf v₀ vf :=
    Metric.nearestPointProj_mem_of_mem_unpSet
      ((Metric.unpSet_eq_univ_of_isClosed_convex hA_ne hA_cl hA_cv) ▸ mem_univ _)
  have huTilde_sq_lim : Tendsto (fun k ↦ ‖uTilde k - uB_star‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ_exists : ∃ δ > 0,
        4 * a ^ 2 * (if c₁ = 0 then (if |c₂| ≤ δ then 1 else 0) else 2 * δ / |c₁|) < ε / 2 := by
      by_cases hc₁ : c₁ = 0
      · have hc₂ : c₂ ≠ 0 := hne.resolve_left (not_not.mpr hc₁)
        have hc₂_pos : 0 < |c₂| := abs_pos.mpr hc₂
        refine ⟨|c₂| / 2, half_pos hc₂_pos, ?_⟩
        have hnot : ¬(|c₂| ≤ |c₂| / 2) := by linarith
        simp only [hc₁, hnot, ↓reduceIte, mul_zero]
        exact half_pos hε
      · have habs_pos : 0 < |c₁| := abs_pos.mpr hc₁
        let δ := ε * |c₁| / (16 * a ^ 2 + 1)
        have hden : 0 < 16 * a ^ 2 + 1 := by positivity
        have hδ : 0 < δ := div_pos (mul_pos hε habs_pos) hden
        refine ⟨δ, hδ, ?_⟩
        simp only [hc₁, ↓reduceIte]
        have heq : 4 * a ^ 2 * (2 * δ / |c₁|) = (8 * a ^ 2 * ε) / (16 * a ^ 2 + 1) := by
          dsimp only [δ]; field_simp [habs_pos.ne', hden.ne']; ring
        rw [heq, div_lt_iff₀ hden]
        linarith
    obtain ⟨δ, hδ, hδ_lt⟩ := hδ_exists
    have hinn_lim : Tendsto
        (fun k ↦ (2 * a / δ) * ⟪uA_star - uB_star, (uHat k - uTilde k) - (uA_star - uB_star)⟫_ℝ)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ (uHat k - uTilde k) - (uA_star - uB_star)) atTop (𝓝 0) := by
        refine (tendsto_sub_nhds_zero_iff.mpr hsh).congr fun k ↦ ?_
        have hstep : diDRStep s₀ sf v₀ vf a γ lam =
            regDRStep (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ lam :=
          funext (diDRStep_def s₀ sf v₀ vf a γ lam)
        dsimp only [uHat, uTilde, u]
        rw [hstep, regDRShadowDiff_apply]
      have h1 := (((innerSL ℝ (uA_star - uB_star)).continuous.tendsto 0).comp h0).const_mul
        (2 * a / δ)
      simpa only [Function.comp_def, innerSL_apply_apply, inner_zero_right, mul_zero] using h1
    filter_upwards [hinn_lim.eventually (Iio_mem_nhds (half_pos hε))] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    have hbd := norm_sub_diBangBangGap_sq_le ha hδ hne hbest'.1 (huHat_mem k) (huTilde_mem k)
      hv_ae hub_ae
    linarith [mem_Iio.mp hk]
  have huTilde_lim : Tendsto uTilde atTop (𝓝 uB_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp huTilde_sq_lim
  have huHat_lim : Tendsto uHat atTop (𝓝 uA_star) := by
    have hadd := huTilde_lim.add hsh
    rw [add_sub_cancel] at hadd
    refine hadd.congr fun k ↦ ?_
    change uTilde k + regDRShadowDiff (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) γ (u k) = uHat k
    dsimp only [uHat, uTilde]
    rw [regDRShadowDiff_apply]; abel
  exact ⟨huTilde_lim, huHat_lim, hsh, hst⟩

private lemma exists_affine_ae_of_mem_convexNormalCone_diDynamicsSet {s₀ sf v₀ vf : ℝ}
    {uA ξ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (huA : uA ∈ diDynamicsSet s₀ sf v₀ vf)
    (hξ : ξ ∈ VariationalAnalysis.convexNormalCone (diDynamicsSet s₀ sf v₀ vf) uA) :
    ∃ α₁ α₂ : ℝ, ξ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ α₁ * t + α₂ := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hint_lp : ∀ w : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      IntervalIntegrable w volume 0 1 := fun w ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((Lp.memLp w).integrable fact_one_le_two_ennreal.elim)
  have hae_ioc : ∀ {P : ℝ → Prop},
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), P t) → ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → P t := by
    intro P h
    rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let z := Metric.nearestPointProj (diDynamicsSet 0 0 0 0) ξ
  have hz_mem : z ∈ diDynamicsSet 0 0 0 0 :=
    Metric.nearestPointProj_mem_of_mem_unpSet
      ((Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_diDynamicsSet 0 0 0 0)
        (isClosed_diDynamicsSet 0 0 0 0) (convex_diDynamicsSet 0 0 0 0)) ▸ mem_univ _)
  have h0_mem : (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) ∈ diDynamicsSet 0 0 0 0 := by
    rw [mem_diDynamicsSet_iff_integrals]
    have h0_ae := Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))
    constructor
    · calc ∫ t in (0 : ℝ)..1, (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
        _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr_ae (hae_ioc h0_ae)
        _ = 0 - 0 := by rw [intervalIntegral.integral_zero, sub_self]
    · calc ∫ t in (0 : ℝ)..1, (1 - t) * (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
        _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [hae_ioc h0_ae] with t ht hm
            rw [ht hm, Pi.zero_apply, mul_zero]
        _ = 0 - 0 - 0 := by rw [intervalIntegral.integral_zero]; ring
  have huAz_mem : uA + z ∈ diDynamicsSet s₀ sf v₀ vf := by
    rw [mem_diDynamicsSet_iff_integrals] at huA hz_mem ⊢
    constructor
    · calc ∫ t in (0 : ℝ)..1, (uA + z : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
        _ = ∫ t in (0 : ℝ)..1, (uA t + z t) :=
            intervalIntegral.integral_congr_ae (hae_ioc (Lp.coeFn_add uA z))
        _ = vf - v₀ := by
            rw [intervalIntegral.integral_add (hint_lp uA) (hint_lp z), huA.1, hz_mem.1]; ring
    · calc ∫ t in (0 : ℝ)..1, (1 - t) * (uA + z : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
        _ = ∫ t in (0 : ℝ)..1, ((1 - t) * uA t + (1 - t) * z t) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [hae_ioc (Lp.coeFn_add uA z)] with t ht hm
            rw [ht hm, Pi.add_apply]; ring
        _ = sf - s₀ - v₀ := by
            rw [intervalIntegral.integral_add ((hint_lp uA).continuousOn_mul (by fun_prop))
              ((hint_lp z).continuousOn_mul (by fun_prop)), huA.2, hz_mem.2]; ring
  let c₁ := diProjACoeff1 0 0 0 0 ξ
  let c₂ := diProjACoeff2 0 0 0 0 ξ
  have hdiff_ae : ξ - z =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ (-c₁) * t + (-c₂) := by
    filter_upwards [nearestPointProj_diDynamicsSet_ae_eq 0 0 0 0 ξ, Lp.coeFn_sub ξ z]
      with t hzt hsub
    rw [hsub, Pi.sub_apply, hzt]; dsimp only [c₁, c₂]; ring
  have horth := inner_affine_sub_eq_zero_di h0_mem hz_mem hdiff_ae
  rw [sub_zero, inner_sub_left, real_inner_self_eq_norm_sq] at horth
  rw [VariationalAnalysis.convexNormalCone_def] at hξ
  have hle : ⟪ξ, z⟫_ℝ ≤ 0 := by
    simpa only [add_sub_cancel_left] using hξ.2 (uA + z) huAz_mem
  have hz_zero : z = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖z‖)))
  refine ⟨-c₁, -c₂, ?_⟩
  simpa only [hz_zero, sub_zero] using hdiff_ae

private lemma inner_window_perturbation_le_zero {a r ts m₁ m₂ τ_real α β c : ℝ}
    (ha : 0 < a) (hr : |r| = a) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hc_on : ∀ t ∈ Ioo α β, diSingleSwitch r ts t = c)
    {uB ζ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hub_ae : uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diSingleSwitch r ts)
    (hζ_cone : ζ ∈ VariationalAnalysis.convexNormalCone (diBoxSet a) uB)
    (hζ_ae : ζ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ m₁ * t + m₂ - τ_real * diSingleSwitch r ts t) :
    (-c) * (m₁ * ((β ^ 2 - α ^ 2) / 2) + (m₂ - τ_real * c) * (β - α)) ≤ 0 := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let W : Set ℝ := Ioo α β
  let q_fn : ℝ → ℝ := Wᶜ.indicator (diSingleSwitch r ts)
  have hmeas_ss : Measurable (diSingleSwitch r ts) := by
    rw [diSingleSwitch_def]
    exact measurable_const.ite measurableSet_Iio measurable_const
  have hq_bound : ∀ t : ℝ, ‖q_fn t‖ ≤ a := fun t ↦ by
    dsimp only [q_fn]
    by_cases ht : t ∈ Wᶜ
    · rw [Set.indicator_of_mem ht, diSingleSwitch_apply, Real.norm_eq_abs]
      split_ifs <;> simp [abs_neg, hr]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact ha.le
  have hq_memLp : MemLp q_fn 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (hmeas_ss.indicator measurableSet_Ioo.compl).aestronglyMeasurable a
      (ae_of_all _ hq_bound)
  let q := hq_memLp.toLp q_fn
  have hq_box : q ∈ diBoxSet a := by
    rw [mem_diBoxSet_iff]
    filter_upwards [hq_memLp.coeFn_toLp] with t ht
    rw [ht]; simpa only [Real.norm_eq_abs] using hq_bound t
  rw [VariationalAnalysis.convexNormalCone_def] at hζ_cone
  have hle : ⟪ζ, q - uB⟫_ℝ ≤ 0 := hζ_cone.2 q hq_box
  rw [L2.inner_def] at hle
  have hcongr : (∫ t, ⟪ζ t, (q - uB) t⟫_ℝ ∂volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ t, W.indicator (fun t ↦ (-c) * (m₁ * t + m₂ - τ_real * c)) t
        ∂volume.restrict (Icc (0 : ℝ) 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hζ_ae, hub_ae, hq_memLp.coeFn_toLp, Lp.coeFn_sub q uB] with t hζt hubt hqt hsub
    rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hqt, hubt, hζt]
    dsimp only [q_fn]
    by_cases htW : t ∈ W
    · have hnot : t ∉ Wᶜ := fun hc' ↦ hc' htW
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem htW, hc_on t htW]; ring
    · have hmem : t ∈ Wᶜ := htW
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem htW, sub_self, zero_mul]
  rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc hα0 hβ1)),
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hαβ] at hle
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ (-c) * (m₁ / 2 * s ^ 2 + (m₂ - τ_real * c) * s))
        ((-c) * (m₁ * x + m₂ - τ_real * c)) x := fun x ↦ by
    have hd := (((hasDerivAt_pow 2 x).const_mul (m₁ / 2)).add
      ((hasDerivAt_id' x).const_mul (m₂ - τ_real * c))).const_mul (-c)
    convert hd using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (by apply Continuous.intervalIntegrable; fun_prop)] at hle
  linarith

private lemma not_affine_sub_smul_mem_convexNormalCone_diBoxSet {a r ts m₁ m₂ τ_real : ℝ}
    (ha : 0 < a) (hτ : 0 < τ_real) (hts : ts ∈ Ioo (0 : ℝ) 1) (hr : |r| = a)
    {uB ζ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hub_ae : uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diSingleSwitch r ts)
    (hζ_cone : ζ ∈ VariationalAnalysis.convexNormalCone (diBoxSet a) uB)
    (hζ_ae : ζ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ m₁ * t + m₂ - τ_real * diSingleSwitch r ts t) : False := by
  let δ := min (min (ts / 2) ((1 - ts) / 2)) (τ_real * a / (|m₁| + 1))
  have hm1_pos : 0 < |m₁| + 1 := by positivity
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hts.1) (half_pos (sub_pos.mpr hts.2)))
      (div_pos (mul_pos hτ ha) hm1_pos)
  have hδ_ts : δ ≤ ts / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_1ts : δ ≤ (1 - ts) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_m : δ ≤ τ_real * a / (|m₁| + 1) := min_le_right _ _
  have h1 := inner_window_perturbation_le_zero (α := ts - δ) (β := ts) (c := r)
    ha hr (by linarith [hts.1]) (by linarith) hts.2.le
    (fun t ht ↦ by simp only [diSingleSwitch_apply, ht.2, ↓reduceIte]) hub_ae hζ_cone hζ_ae
  have h2 := inner_window_perturbation_le_zero (α := ts) (β := ts + δ) (c := -r)
    ha hr hts.1.le (by linarith) (by linarith [hts.2])
    (fun t ht ↦ by simp only [diSingleSwitch_apply, not_lt.mpr ht.1.le, ↓reduceIte])
    hub_ae hζ_cone hζ_ae
  have hsum : (-r) * (m₁ * ((ts ^ 2 - (ts - δ) ^ 2) / 2) + (m₂ - τ_real * r) * (ts - (ts - δ))) +
      (- -r) * (m₁ * (((ts + δ) ^ 2 - ts ^ 2) / 2) + (m₂ - τ_real * (-r)) * ((ts + δ) - ts)) =
      δ * (r * m₁ * δ + 2 * τ_real * r ^ 2) := by ring
  have hle0 : δ * (r * m₁ * δ + 2 * τ_real * a ^ 2) ≤ 0 := by
    have hr_sq : r ^ 2 = a ^ 2 := by rw [← sq_abs r, hr]
    linarith [h1, h2, hsum, hr_sq ▸ hsum]
  have hquad_le : r * m₁ * δ + 2 * τ_real * a ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle0 hδ_pos
  have habs_rm : -(a * |m₁|) ≤ r * m₁ := by
    have h := neg_abs_le (r * m₁)
    rwa [abs_mul, hr] at h
  have hrm_ge : -(a * |m₁| * δ) ≤ r * m₁ * δ := by
    have := mul_le_mul_of_nonneg_right habs_rm hδ_pos.le
    linarith
  have ham_le : a * |m₁| * δ ≤ τ_real * a ^ 2 := by
    calc a * |m₁| * δ
      _ ≤ a * |m₁| * (τ_real * a / (|m₁| + 1)) :=
          mul_le_mul_of_nonneg_left hδ_m (by positivity)
      _ = τ_real * a ^ 2 * (|m₁| / (|m₁| + 1)) := by ring
      _ ≤ τ_real * a ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hm1_pos).mpr (by linarith)) (by positivity)
      _ = τ_real * a ^ 2 := mul_one _
  have hpos : 0 < τ_real * a ^ 2 := by positivity
  linarith

private lemma nearestPointProj_closure_sub_zero_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {C D : Set X}
    (hC_ne : C.Nonempty) (hC_cv : Convex ℝ C) (hD_ne : D.Nonempty) (hD_cv : Convex ℝ D)
    {p q : X} (hp : p ∈ C) (hq : q ∈ D) (hmin : ∀ wC ∈ C, ∀ wD ∈ D, ‖p - q‖ ≤ ‖wC - wD‖) :
    Metric.nearestPointProj (closure (C - D)) 0 = p - q := by
  have hne : (closure (C - D)).Nonempty := (Set.Nonempty.sub hC_ne hD_ne).closure
  have hcl : IsClosed (closure (C - D)) := isClosed_closure
  have hcv : Convex ℝ (closure (C - D)) := (hC_cv.sub hD_cv).closure
  have hunp : (0 : X) ∈ Metric.unpSet (closure (C - D)) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hcl hcv]; exact mem_univ 0
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_norm]
  refine ⟨subset_closure (Set.sub_mem_sub hp hq), fun w hw ↦ ?_⟩
  rw [zero_sub, zero_sub, norm_neg, norm_neg]
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hw
  refine ge_of_tendsto ((continuous_norm.tendsto w).comp hseq_lim)
    (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨wC, hwC, wD, hwD, hsub_eq⟩ := hseq_mem n
  dsimp only [Function.comp_def]
  rw [← hsub_eq]
  exact hmin wC hwC wD hwD

/-- **Emptiness of `drPrimalSet` in Interior-Switching `(PDI)` Regimes**: whenever `0 < a < a_c`,
`ts ∈ (0, 1)`, `IsDISwitchingSol s₀ sf v₀ vf a ts c₁`, and `τ > 0`, for
`f = τ ι_{diDynamicsSet}` and `g = τ (ι_{diBoxSet} + (1/2) ‖·‖²)`:
1. `(drShiftedArgmin f g).Nonempty ∧ (drShiftedArgmin g f).Nonempty` (in fact
   `drShiftedArgmin f g = {u_A^*}` and `drShiftedArgmin g f = {u_B^*}` via
   `eq_of_mem_drShiftedArgmin_of_isUniformlyConvex`, where `(u_A^*, u_B^*)` is the unique best
   approximation pair);
2. `drPrimalSet f g = ∅` and `drPrimalSet g f = ∅` (so `[Theorem 5.3]{incon2024}`'s
   subdifferential-sum attainment hypothesis—invoked in Theorem 3's proof—fails in both operator
   orders, even though Theorem 3's `argmin` condition `drShiftedArgmin ≠ ∅` holds under the
   corrected gap sign `drGapVec`). -/
theorem drPrimalSet_di_eq_empty_of_switchingSol {s₀ sf v₀ vf a ts c₁ : ℝ} {τ : ℝ≥0}
    (ha : 0 < a) (hts : ts ∈ Ioo (0 : ℝ) 1)
    (hsol : IsDISwitchingSol s₀ sf v₀ vf a ts c₁) (hτ : 0 < τ) :
    let f := fun x ↦ (τ : EReal) * MonotoneOperator.indicatorEReal (diDynamicsSet s₀ sf v₀ vf) x
    let g := fun x ↦ (τ : EReal) * halfSqIndicatorEReal (diBoxSet a) x
    (drShiftedArgmin f g).Nonempty ∧ (drShiftedArgmin g f).Nonempty ∧
      drPrimalSet f g = ∅ ∧ drPrimalSet g f = ∅ := by
  intro f g
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hτ_coe : (τ : EReal) = ((τ : ℝ) : EReal) := rfl
  let A := diDynamicsSet s₀ sf v₀ vf
  let B := diBoxSet a
  obtain ⟨⟨⟨uA_star, uB_star⟩, hbest, huniq⟩, hchar⟩ :=
    diBestApproxPair_of_switchingSol ha hts hsol
  obtain ⟨hub_ae, hgap_ae⟩ := hchar (uA_star, uB_star) hbest
  rw [isDIBestApproxPair_iff] at hbest
  have hf_iff (x) : f x ≠ ⊤ ↔ x ∈ A := by
    dsimp only [f]
    by_cases hx : x ∈ A
    · rw [hτ_coe, MonotoneOperator.indicatorEReal_of_mem hx, mul_zero]
      exact iff_of_true EReal.zero_ne_top hx
    · rw [hτ_coe, MonotoneOperator.indicatorEReal_of_notMem hx,
        EReal.coe_mul_top_of_pos hτ_pos]
      exact iff_of_false (fun h ↦ h rfl) hx
  have hg_iff (y) : g y ≠ ⊤ ↔ y ∈ B := by
    dsimp only [g]
    by_cases hy : y ∈ B
    · rw [hτ_coe, halfSqIndicatorEReal_of_mem hy, ← EReal.coe_mul]
      exact iff_of_true (EReal.coe_ne_top _) hy
    · rw [hτ_coe, halfSqIndicatorEReal_of_notMem hy, EReal.coe_mul_top_of_pos hτ_pos]
      exact iff_of_false (fun h ↦ h rfl) hy
  have hf_dom : {x | f x ≠ ⊤} = A := Set.ext hf_iff
  have hg_dom : {y | g y ≠ ⊤} = B := Set.ext hg_iff
  have hv_min : ∀ wA ∈ A, ∀ wB ∈ B, ‖uA_star - uB_star‖ ≤ ‖wA - wB‖ := fun wA hwA wB hwB ↦
    le_of_sq_le_sq (by linarith [hbest.2.2 wA hwA wB hwB]) (norm_nonneg _)
  have hv_fg : drGapVec f g = uA_star - uB_star := by
    rw [drGapVec_def, drDomainDiffClosure_def, hf_dom, hg_dom]
    exact nearestPointProj_closure_sub_zero_eq (nonempty_diDynamicsSet s₀ sf v₀ vf)
      (convex_diDynamicsSet s₀ sf v₀ vf) (nonempty_diBoxSet ha.le) (convex_diBoxSet a)
      hbest.1 hbest.2.1 hv_min
  have hv_gf : drGapVec g f = uB_star - uA_star := by
    rw [drGapVec_def, drDomainDiffClosure_def, hg_dom, hf_dom]
    exact nearestPointProj_closure_sub_zero_eq (nonempty_diBoxSet ha.le) (convex_diBoxSet a)
      (nonempty_diDynamicsSet s₀ sf v₀ vf) (convex_diDynamicsSet s₀ sf v₀ vf)
      hbest.2.1 hbest.1 fun wB hwB wA hwA ↦ by
        rw [norm_sub_rev uB_star uA_star, norm_sub_rev wB wA]; exact hv_min wA hwA wB hwB
  have hf_prop : IsProperPotential f :=
    isProperPotential_coe_mul_of_pos
      (isProperPotential_indicatorEReal (nonempty_diDynamicsSet s₀ sf v₀ vf)) hτ_pos
  have hg_prop : IsProperPotential g :=
    isProperPotential_coe_mul_of_pos
      (isProperPotential_halfSqIndicatorEReal (nonempty_diBoxSet ha.le)) hτ_pos
  have hf_uA : f uA_star ≠ ⊤ := (hf_iff uA_star).mpr hbest.1
  have hg_uB : g uB_star ≠ ⊤ := (hg_iff uB_star).mpr hbest.2.1
  have harg_fg : drShiftedArgmin f g = {uA_star} := by
    have huA_mem : uA_star ∈ drShiftedArgmin f g := by
      rw [mem_drShiftedArgmin_iff]
      have htop : drShiftedObj f g uA_star ≠ ⊤ := by
        rw [drShiftedObj_def, hv_fg, sub_sub_cancel]
        exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hf_uA) hg_uB
      refine ⟨htop, fun z ↦ ?_⟩
      by_cases hz : z = uA_star
      · rw [hz]
      · suffices drShiftedObj f g z = ⊤ by rw [this]; exact le_top
        by_contra hnt
        rw [drShiftedObj_def] at hnt
        have hfz : f z ≠ ⊤ := fun hft ↦ hnt <| by
          rw [hft, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
            EReal.top_add_of_ne_bot (hg_prop.ne_bot _)]
        have hgz : g (z - drGapVec f g) ≠ ⊤ := fun hgt ↦ hnt <| by
          rw [hgt, EReal.add_top_of_ne_bot
            (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hf_prop.ne_bot z⟩)]
        have hpair : IsDIBestApproxPair s₀ sf v₀ vf a (z, z - (uA_star - uB_star)) := by
          rw [isDIBestApproxPair_iff]
          exact ⟨(hf_iff z).mp hfz, (hg_iff _).mp (hv_fg ▸ hgz), fun wA hwA wB hwB ↦ by
            rw [sub_sub_cancel]; exact hbest.2.2 wA hwA wB hwB⟩
        exact hz (congrArg Prod.fst (huniq _ hpair))
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ (mem_singleton_iff.mp hz) ▸ huA_mem⟩
    rw [mem_singleton_iff]
    by_contra hne_z
    obtain ⟨hnt, -⟩ := mem_drShiftedArgmin_iff.mp hz
    rw [drShiftedObj_def] at hnt
    have hfz : f z ≠ ⊤ := fun hft ↦ hnt <| by
      rw [hft, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (hg_prop.ne_bot _)]
    have hgz : g (z - drGapVec f g) ≠ ⊤ := fun hgt ↦ hnt <| by
      rw [hgt, EReal.add_top_of_ne_bot
        (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hf_prop.ne_bot z⟩)]
    have hpair : IsDIBestApproxPair s₀ sf v₀ vf a (z, z - (uA_star - uB_star)) := by
      rw [isDIBestApproxPair_iff]
      exact ⟨(hf_iff z).mp hfz, (hg_iff _).mp (hv_fg ▸ hgz), fun wA hwA wB hwB ↦ by
        rw [sub_sub_cancel]; exact hbest.2.2 wA hwA wB hwB⟩
    exact hne_z (congrArg Prod.fst (huniq _ hpair))
  have harg_gf : drShiftedArgmin g f = {uB_star} := by
    have huB_mem : uB_star ∈ drShiftedArgmin g f := by
      rw [mem_drShiftedArgmin_iff]
      have htop : drShiftedObj g f uB_star ≠ ⊤ := by
        rw [drShiftedObj_def, hv_gf, sub_sub_cancel]
        exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hg_uB) hf_uA
      refine ⟨htop, fun z ↦ ?_⟩
      by_cases hz : z = uB_star
      · rw [hz]
      · suffices drShiftedObj g f z = ⊤ by rw [this]; exact le_top
        by_contra hnt
        rw [drShiftedObj_def] at hnt
        have hgz : g z ≠ ⊤ := fun hgt ↦ hnt <| by
          rw [hgt, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
            EReal.top_add_of_ne_bot (hf_prop.ne_bot _)]
        have hfz : f (z - drGapVec g f) ≠ ⊤ := fun hft ↦ hnt <| by
          rw [hft, EReal.add_top_of_ne_bot
            (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_prop.ne_bot z⟩)]
        have hpair : IsDIBestApproxPair s₀ sf v₀ vf a (z - (uB_star - uA_star), z) := by
          rw [isDIBestApproxPair_iff]
          exact ⟨(hf_iff _).mp (hv_gf ▸ hfz), (hg_iff z).mp hgz, fun wA hwA wB hwB ↦ by
            rw [show z - (uB_star - uA_star) - z = uA_star - uB_star by abel]
            exact hbest.2.2 wA hwA wB hwB⟩
        exact hz (congrArg Prod.snd (huniq _ hpair))
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ (mem_singleton_iff.mp hz) ▸ huB_mem⟩
    rw [mem_singleton_iff]
    by_contra hne_z
    obtain ⟨hnt, -⟩ := mem_drShiftedArgmin_iff.mp hz
    rw [drShiftedObj_def] at hnt
    have hgz : g z ≠ ⊤ := fun hgt ↦ hnt <| by
      rw [hgt, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (hf_prop.ne_bot _)]
    have hfz : f (z - drGapVec g f) ≠ ⊤ := fun hft ↦ hnt <| by
      rw [hft, EReal.add_top_of_ne_bot
        (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_prop.ne_bot z⟩)]
    have hpair : IsDIBestApproxPair s₀ sf v₀ vf a (z - (uB_star - uA_star), z) := by
      rw [isDIBestApproxPair_iff]
      exact ⟨(hf_iff _).mp (hv_gf ▸ hfz), (hg_iff z).mp hgz, fun wA hwA wB hwB ↦ by
        rw [show z - (uB_star - uA_star) - z = uA_star - uB_star by abel]
        exact hbest.2.2 wA hwA wB hwB⟩
    exact hne_z (congrArg Prod.snd (huniq _ hpair))
  let r := -Real.sign c₁ * a
  have hr_abs : |r| = a := by
    dsimp only [r]
    rcases lt_or_gt_of_ne (isDISwitchingSol_iff.mp hsol).1 with hneg | hpos
    · rw [Real.sign_of_neg hneg]; simp [abs_of_pos ha]
    · rw [Real.sign_of_pos hpos]; simp [abs_of_pos ha]
  have hsub_f : ∀ ξ, ξ ∈ TauCeti.subdifferential (innerₗ _) f uA_star →
      ∃ α₁ α₂ : ℝ, ξ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ α₁ * t + α₂ := by
    intro ξ hξ
    rw [show f = fun x ↦ ((τ : ℝ) : EReal) * MonotoneOperator.indicatorEReal A x from rfl,
      mem_subdifferential_coe_mul_iff hτ_pos,
      MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone] at hξ
    obtain ⟨β₁, β₂, hβ⟩ := exists_affine_ae_of_mem_convexNormalCone_diDynamicsSet hbest.1 hξ
    refine ⟨(τ : ℝ) * β₁, (τ : ℝ) * β₂, ?_⟩
    have hsm : ξ = (τ : ℝ) • ((τ : ℝ)⁻¹ • ξ) := (smul_inv_smul₀ hτ_pos.ne' ξ).symm
    rw [hsm]
    filter_upwards [Lp.coeFn_smul (τ : ℝ) ((τ : ℝ)⁻¹ • ξ), hβ] with t hst hβt
    rw [hst, Pi.smul_apply, smul_eq_mul, hβt]; ring
  have hsub_g : ∀ η, η ∈ TauCeti.subdifferential (innerₗ _) g uB_star →
      η - (τ : ℝ) • uB_star ∈ VariationalAnalysis.convexNormalCone B uB_star := by
    intro η hη
    rw [show g = fun x ↦ ((τ : ℝ) : EReal) * halfSqIndicatorEReal B x from rfl,
      mem_subdifferential_coe_mul_iff hτ_pos, halfSqIndicatorEReal_eq_quadIndicator,
      MonotoneOperator.subdifferential_quadIndicator_eq (convex_diBoxSet a) zero_le_one,
      MonotoneOperator.mem_opAdd_iff] at hη
    obtain ⟨u₁, hu₁, ζ₀, hζ₀, huζ⟩ := hη
    rw [MonotoneOperator.mem_ofFun_iff.mp hu₁, one_smul] at huζ
    have heq : η - (τ : ℝ) • uB_star = (τ : ℝ) • ζ₀ := by
      have hmul := congrArg ((τ : ℝ) • ·) huζ
      rw [smul_inv_smul₀ hτ_pos.ne' η, smul_add] at hmul
      rw [← hmul]; abel
    rw [heq]
    exact VariationalAnalysis.smul_mem_convexNormalCone hτ_pos.le hζ₀
  refine ⟨harg_fg ▸ singleton_nonempty uA_star, harg_gf ▸ singleton_nonempty uB_star, ?_, ?_⟩
  · refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hx_eq : x = uA_star :=
      mem_singleton_iff.mp (harg_fg ▸ drPrimalSet_subset_drShiftedArgmin hf_prop hg_prop hx)
    rw [hx_eq, mem_drPrimalSet_iff, hv_fg, sub_sub_cancel] at hx
    obtain ⟨ξ, hξ, η, hη, hξη⟩ := Set.mem_add.mp hx
    obtain ⟨α₁, α₂, hα⟩ := hsub_f ξ hξ
    have hcone := hsub_g η hη
    have hζ_eq : η - (τ : ℝ) • uB_star = (uA_star - uB_star) - ξ - (τ : ℝ) • uB_star := by
      rw [← hξη]; abel
    have hζ_ae : η - (τ : ℝ) • uB_star =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun t ↦ (c₁ - α₁) * t + (-c₁ * ts - α₂) - (τ : ℝ) * diSingleSwitch r ts t := by
      rw [hζ_eq]
      filter_upwards [hgap_ae, hα, hub_ae, Lp.coeFn_sub (uA_star - uB_star) ξ,
        Lp.coeFn_sub ((uA_star - uB_star) - ξ) ((τ : ℝ) • uB_star),
        Lp.coeFn_smul (τ : ℝ) uB_star] with t hgt hαt hubt hs1 hs2 hsm
      rw [hs2, Pi.sub_apply, hs1, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul,
        hgt, hαt, hubt]; dsimp only [r]; ring
    exact not_affine_sub_smul_mem_convexNormalCone_diBoxSet ha hτ_pos hts hr_abs hub_ae hcone hζ_ae
  · refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    have hy_eq : y = uB_star :=
      mem_singleton_iff.mp (harg_gf ▸ drPrimalSet_subset_drShiftedArgmin hg_prop hf_prop hy)
    rw [hy_eq, mem_drPrimalSet_iff, hv_gf, sub_sub_cancel] at hy
    obtain ⟨η, hη, ξ, hξ, hηξ⟩ := Set.mem_add.mp hy
    obtain ⟨α₁, α₂, hα⟩ := hsub_f ξ hξ
    have hcone := hsub_g η hη
    have hζ_eq : η - (τ : ℝ) • uB_star = -(uA_star - uB_star) - ξ - (τ : ℝ) • uB_star := by
      rw [show -(uA_star - uB_star) = uB_star - uA_star by abel, ← hηξ]; abel
    have hζ_ae : η - (τ : ℝ) • uB_star =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun t ↦ (-c₁ - α₁) * t + (c₁ * ts - α₂) - (τ : ℝ) * diSingleSwitch r ts t := by
      rw [hζ_eq]
      filter_upwards [hgap_ae, hα, hub_ae, Lp.coeFn_neg (uA_star - uB_star),
        Lp.coeFn_sub (-(uA_star - uB_star)) ξ,
        Lp.coeFn_sub (-(uA_star - uB_star) - ξ) ((τ : ℝ) • uB_star),
        Lp.coeFn_smul (τ : ℝ) uB_star] with t hgt hαt hubt hneg hs1 hs2 hsm
      rw [hs2, Pi.sub_apply, hs1, Pi.sub_apply, hneg, Pi.neg_apply, hsm, Pi.smul_apply,
        smul_eq_mul, hgt, hαt, hubt]; dsimp only [r]; ring
    exact not_affine_sub_smul_mem_convexNormalCone_diBoxSet ha hτ_pos hts hr_abs hub_ae hcone hζ_ae

/-- **Counterexample to `[Theorem 5.3]{incon2024}`'s Subdifferential-Sum Attainment Hypothesis
(`drPrimalSet ≠ ∅`) on the Section 4.2 Case Study (`(0, 0, 1, 0)`)**: for every `a ∈ (0, 1 + √2)`
and `γ ∈ (0, 1)` (with `τ = (1 - γ) / γ > 0`), both scaled potentials
`(f, g) = (τ ι_A, τ (ι_B + (1/2) ‖·‖²))` and unscaled potentials
`(f₀, g₀) = (ι_A, ι_B + (1/2) ‖·‖²)` satisfy `drShiftedArgmin ≠ ∅` (under `drGapVec`) while
`drPrimalSet f g = ∅`, `drPrimalSet g f = ∅`, `drPrimalSet f₀ g₀ = ∅`, and
`drPrimalSet g₀ f₀ = ∅`. -/
theorem counterexample_diCaseStudy_drPrimalSet_eq_empty {a γ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) (1 + Real.sqrt 2)) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    let τ : ℝ≥0 := ⟨(1 - γ) / γ, div_nonneg (sub_nonneg.mpr hγ.2.le) hγ.1.le⟩
    let f := fun x ↦ (τ : EReal) * MonotoneOperator.indicatorEReal (diDynamicsSet 0 0 1 0) x
    let g := fun x ↦ (τ : EReal) * halfSqIndicatorEReal (diBoxSet a) x
    let f₀ := MonotoneOperator.indicatorEReal (diDynamicsSet 0 0 1 0)
    let g₀ := halfSqIndicatorEReal (diBoxSet a)
    (drShiftedArgmin f g).Nonempty ∧ (drShiftedArgmin g f).Nonempty ∧
      drPrimalSet f g = ∅ ∧ drPrimalSet g f = ∅ ∧
      drPrimalSet f₀ g₀ = ∅ ∧ drPrimalSet g₀ f₀ = ∅ := by
  intro τ f g f₀ g₀
  obtain ⟨⟨ts, c₁⟩, ⟨hts, hsol⟩, -⟩ := diCaseStudy_switching_and_limit.1 a ha
  have hτ : 0 < τ := div_pos (sub_pos.mpr hγ.2) hγ.1
  obtain ⟨harg1, harg2, hZ1, hZ2⟩ := drPrimalSet_di_eq_empty_of_switchingSol ha.1 hts hsol hτ
  obtain ⟨-, -, hZ1_one, hZ2_one⟩ :=
    drPrimalSet_di_eq_empty_of_switchingSol ha.1 hts hsol (zero_lt_one : (0 : ℝ≥0) < 1)
  have hf₀_eq : (fun x ↦ ((1 : ℝ≥0) : EReal) *
      MonotoneOperator.indicatorEReal (diDynamicsSet 0 0 1 0) x) = f₀ := by
    funext x; simp [f₀]
  have hg₀_eq : (fun x ↦ ((1 : ℝ≥0) : EReal) * halfSqIndicatorEReal (diBoxSet a) x) = g₀ := by
    funext x; simp [g₀]
  rw [hf₀_eq, hg₀_eq] at hZ1_one hZ2_one
  exact ⟨harg1, harg2, hZ1, hZ2, hZ1_one, hZ2_one⟩

/-- Closed Table 2 non-vacuity witness (`a = 1`, `γ = 0.95`) for
`counterexample_diCaseStudy_drPrimalSet_eq_empty`. -/
theorem counterexample_diCaseStudy_table2_drPrimalSet_eq_empty :
    let τ : ℝ≥0 := ⟨(1 - 95 / 100) / (95 / 100), by norm_num⟩
    let f := fun x ↦ (τ : EReal) * MonotoneOperator.indicatorEReal (diDynamicsSet 0 0 1 0) x
    let g := fun x ↦ (τ : EReal) * halfSqIndicatorEReal (diBoxSet 1) x
    (drShiftedArgmin f g).Nonempty ∧ (drShiftedArgmin g f).Nonempty ∧
      drPrimalSet f g = ∅ ∧ drPrimalSet g f = ∅ := by
  have ha : (1 : ℝ) ∈ Ioo (0 : ℝ) (1 + Real.sqrt 2) :=
    ⟨zero_lt_one, by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
  have hγ : (95 / 100 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨h1, h2, h3, h4, -, -⟩ := counterexample_diCaseStudy_drPrimalSet_eq_empty ha hγ
  exact ⟨h1, h2, h3, h4⟩

/-- **Section 4.2 Case Study (`(s₀, sf, v₀, vf) = (0, 0, 1, 0)`, Table 2)**: for classical DR
relaxation `λ = 1 / 2`, `γ = 0.95`, and every `a ∈ (0, 1 + √2)` (in particular `a ∈ {0.1, 0.5, 1,
1.5, 2}`), Algorithm 1 converges strongly in `L²([0, 1])` from any initial iterate `u⁰`: the
individual shadows `ũ^k = P_B(0.95 u^k)` and `û^k = P_A(2 ũ^k - u^k)` converge strongly to the
unique optimal controls `u_B^*` and `u_A^*` characterized by Theorem 2, and both `û^k - ũ^k` and
`u^{k+1} - u^k` converge strongly to `u_A^* - u_B^*`. -/
theorem diCaseStudy_dr_convergence {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 + Real.sqrt 2))
    (u₀ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    ∃! p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) ×
        Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      IsDIBestApproxPair 0 0 1 0 a p ∧
      Tendsto (fun k : ℕ ↦
        Metric.nearestPointProj (diBoxSet a)
          ((95 / 100 : ℝ) • (diDRStep 0 0 1 0 a (95 / 100) (1 / 2))^[k] u₀))
        atTop (𝓝 p.2) ∧
      Tendsto (fun k : ℕ ↦
        Metric.nearestPointProj (diDynamicsSet 0 0 1 0)
          ((2 : ℝ) • Metric.nearestPointProj (diBoxSet a)
            ((95 / 100 : ℝ) • (diDRStep 0 0 1 0 a (95 / 100) (1 / 2))^[k] u₀) -
            (diDRStep 0 0 1 0 a (95 / 100) (1 / 2))^[k] u₀))
        atTop (𝓝 p.1) ∧
      Tendsto (fun k : ℕ ↦
        diDRShadowDiff 0 0 1 0 a (95 / 100) ((diDRStep 0 0 1 0 a (95 / 100) (1 / 2))^[k] u₀))
        atTop (𝓝 (p.1 - p.2)) ∧
      Tendsto (fun k : ℕ ↦
        (diDRStep 0 0 1 0 a (95 / 100) (1 / 2))^[k + 1] u₀ -
        (diDRStep 0 0 1 0 a (95 / 100) (1 / 2))^[k] u₀)
        atTop (𝓝 (p.1 - p.2)) := by
  have hac : a < diCritBound 0 0 1 0 := by
    rw [diCaseStudy_critBound]
    exact ha.2
  obtain ⟨p, hp, huniq⟩ := existsUnique_isDIBestApproxPair ha.1 hac
  obtain ⟨huTilde, huHat, hsh, hst⟩ := tendsto_diDR_shadow_and_step ha.1 hac
    (by constructor <;> norm_num : (95 / 100 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) hp u₀
  rw [show (2 * (1 / 2 : ℝ)) • (p.1 - p.2) = p.1 - p.2 by norm_num] at hst
  exact ⟨p, ⟨hp, huTilde, huHat, hsh, hst⟩, fun q hq ↦ huniq q hq.1⟩

end DIDouglasRachford

end Papers.arxiv_2602_07851
