module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Pointwise-in-Space Uniqueness for Bounded Linear Cauchy Problems on $C([0, 1], \mathbb{R})$

Provides `exp_eq_of_pointwise_deriv`: any curve `u : ℝ → C([0, 1], ℝ)` whose coordinate functions
`s ↦ u s x` are differentiable on `[0, ∞)` with `∂_t u(t, x) = (A (u t)) x` agrees with
`NormedSpace.exp (t • A) (u 0)` for all `t ≥ 0`.
-/

public section

namespace Papers.arxiv_2608_02103

open Filter Topology
open scoped unitInterval

section CLMExpHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem clmExp_shift_tsum (A : X →L[ℝ] X) (M t : ℝ) (ev : (X →L[ℝ] X) →L[ℝ] ℝ) :
    ev (NormedSpace.exp (t • A)) =
      Real.exp (-(t * M)) * ∑' n : ℕ, ev ((n.factorial : ℝ)⁻¹ • (t • (A + M • 1)) ^ n) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have hshift :
      Real.exp (-(t * M)) • NormedSpace.exp (t • (A + M • 1)) = NormedSpace.exp (t • A) := by
    rw [← smul_one_mul (Real.exp (-(t * M))) (NormedSpace.exp _), ← NormedSpace.exp_real_smul_one,
      ← NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _)]
    congr 1; ext v; simp only [add_apply, smul_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]; module
  rw [← hshift, map_smul, smul_eq_mul, ← ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
    (t • (A + M • 1))).map ev ev.continuous).tsum_eq]; rfl

theorem clmExp_shift_uniformized (A : X →L[ℝ] X) {M : ℝ} (hM : M ≠ 0) (t : ℝ)
    (ev : (X →L[ℝ] X) →L[ℝ] ℝ) : ev (NormedSpace.exp (t • A)) = ∑' n : ℕ,
      Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ)) * ev ((1 + M⁻¹ • A) ^ n) := by
  rw [clmExp_shift_tsum A M t ev, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  have hsm : t • (A + M • (1 : X →L[ℝ] X)) = (M * t) • (1 + M⁻¹ • A) := by
    ext v; simp only [add_apply, smul_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_add, smul_smul]
    rw [show M * t * M⁻¹ = t by field_simp [hM], mul_comm t M, add_comm]
  rw [hsm, smul_pow, smul_smul, map_smul, smul_eq_mul, mul_comm t M, div_eq_inv_mul]; ring

theorem clmExp_hasDerivAt (A : X →L[ℝ] X) (u : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) u) (A (NormedSpace.exp (t • A) u)) t := by
  simpa [Function.comp_def, ContinuousLinearMap.mul_def] using
    (ContinuousLinearMap.apply ℝ X u).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

end CLMExpHelpers

private lemma exp_flow_of_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {v w : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hw_cont : Continuous w) (hvg : ∀ s ∈ Set.Icc a b, v s = v a + ∫ r in a..s, w r)
    (hw_eq : ∀ s ∈ Set.Icc a b, w s = A (v s)) :
    ∀ s ∈ Set.Icc a b, v s = NormedSpace.exp ((s - a) • A) (v a) := by
  let g : ℝ → E := fun s ↦ v a + ∫ r in a..s, w r
  let h : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • A) (g s)
  have hh_deriv (s : ℝ) (hs : s ∈ Set.Icc a b) : HasDerivWithinAt h 0 (Set.Icc a b) s := by
    have hexp_d : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (-(NormedSpace.exp ((-s) • A) * A)) s := by
      have h0 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
          (NormedSpace.exp ((-s) • A) * A) (-s) :=
        hasDerivAt_exp_smul_const (𝕂 := ℝ) A (-s)
      have hd := h0.scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def, neg_one_smul] using hd
    have hg_d : HasDerivAt g (w s) s := by
      have hsum : HasDerivAt g (0 + w s) s := (hasDerivAt_const s (v a)).add
        (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable a s)
          (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt)
      rwa [zero_add] at hsum
    have hclm := (hexp_d.clm_apply hg_d).hasDerivWithinAt (s := Set.Icc a b)
    have hwg : w s = A (g s) := by rw [hw_eq s hs, hvg s hs]
    convert hclm using 1
    simp [hwg, ContinuousLinearMap.mul_def]
  intro s hs
  have hconst : h s = h a := by
    have hsub := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hh_deriv (fun _ _ ↦ by simp) ⟨le_rfl, hab⟩ hs
    simpa [sub_eq_zero] using hsub
  have hvs : NormedSpace.exp ((-s) • A) (v s) = NormedSpace.exp ((-a) • A) (v a) := by
    have hconst' : NormedSpace.exp ((-s) • A) (g s) = NormedSpace.exp ((-a) • A) (g a) := hconst
    dsimp only [g] at hconst'
    rwa [← hvg s hs, ← hvg a ⟨le_rfl, hab⟩] at hconst'
  calc v s = NormedSpace.exp (s • A) (NormedSpace.exp ((-s) • A) (v s)) := by
        rw [← ContinuousLinearMap.exp_add_smul_apply]; simp
    _ = NormedSpace.exp (s • A) (NormedSpace.exp ((-a) • A) (v a)) := by rw [hvs]
    _ = NormedSpace.exp ((s - a) • A) (v a) := by
        rw [← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]

private lemma pointwise_flow_on_Icc (A : C(I, ℝ) →L[ℝ] C(I, ℝ)) {v : ℝ → C(I, ℝ)}
    (hvdiff : ∀ t ≥ 0, ∀ x : I, HasDerivWithinAt (fun s ↦ v s x) (A (v t) x) (Set.Ici 0) t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {B : ℝ} (hB : ∀ s ∈ Set.Icc a b, ‖v s‖ ≤ B) :
    ∀ s ∈ Set.Icc a b, v s = NormedSpace.exp ((s - a) • A) (v a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro s hs; obtain rfl : s = a := le_antisymm hs.2 hs.1; simp
  have hB0 : 0 ≤ B := (norm_nonneg (v a)).trans (hB a ⟨le_rfl, hab_lt.le⟩)
  have hv_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
      ‖v r₂ - v r₁‖ ≤ (‖A‖ * B) * ‖r₂ - r₁‖ := by
    intro r₁ hr₁ r₂ hr₂
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hsub : Set.Icc a b ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ ha.trans hs.1
    have hdx : ∀ s ∈ Set.Icc a b,
        HasDerivWithinAt (fun r ↦ v r x) (A (v s) x) (Set.Icc a b) s :=
      fun s hs ↦ (hvdiff s (hsub hs) x).mono hsub
    have hbd : ∀ s ∈ Set.Icc a b, ‖A (v s) x‖ ≤ ‖A‖ * B := fun s hs ↦
      (ContinuousMap.norm_coe_le_norm (A (v s)) x).trans
        ((A.le_opNorm (v s)).trans (mul_le_mul_of_nonneg_left (hB s hs) (norm_nonneg A)))
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hdx hbd hr₁ hr₂
  have hv_cont : ContinuousOn v (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    refine ⟨ε / (‖A‖ * B + 1), div_pos hε (by positivity), fun s hs hsr ↦ ?_⟩
    rw [dist_eq_norm] at hsr ⊢
    refine (hv_lip r hr s hs).trans_lt ?_
    have hpos : 0 < ‖A‖ * B + 1 := by positivity
    calc (‖A‖ * B) * ‖s - r‖ < (‖A‖ * B + 1) * (ε / (‖A‖ * B + 1)) := by
          by_cases h0 : ‖s - r‖ = 0
          · rw [h0, mul_zero]; exact mul_pos hpos (div_pos hε hpos)
          · have hsr_pos : 0 < ‖s - r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
            calc (‖A‖ * B) * ‖s - r‖ < (‖A‖ * B + 1) * ‖s - r‖ := by nlinarith
              _ < (‖A‖ * B + 1) * (ε / (‖A‖ * B + 1)) := mul_lt_mul_of_pos_left hsr hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  let clamp : ℝ → ℝ := fun r ↦ max a (min b r)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem (r : ℝ) : clamp r ∈ Set.Icc a b :=
    ⟨le_max_left _ _, max_le hab_lt.le (min_le_left _ _)⟩
  have hclamp_eq {r : ℝ} (hr : r ∈ Set.Icc a b) : clamp r = r := by
    simp [clamp, min_eq_right hr.2, max_eq_right hr.1]
  let w : ℝ → C(I, ℝ) := fun r ↦ A (v (clamp r))
  have hw_cont : Continuous w :=
    A.continuous.comp (hv_cont.comp_continuous hclamp_cont hclamp_mem)
  have hvg (s : ℝ) (hs : s ∈ Set.Icc a b) : v s = v a + ∫ r in a..s, w r := by
    ext x
    let ev : C(I, ℝ) →L[ℝ] ℝ :=
      { toFun := fun φ ↦ φ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_eval_const x }
    have hftc : ∫ r in a..s, ev (A (v r)) = ev (v s) - ev (v a) := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
        (ev.continuous.comp_continuousOn (hv_cont.mono (Set.Icc_subset_Icc_right hs.2)))
        (fun r hr ↦ (hvdiff r (ha.trans hr.1.le) x).mono
          (fun z hz ↦ (ha.trans hr.1.le).trans hz.le)) ?_
      exact ContinuousOn.intervalIntegrable_of_Icc hs.1
        (ev.continuous.comp_continuousOn
          (A.continuous.comp_continuousOn (hv_cont.mono (Set.Icc_subset_Icc_right hs.2))))
    have heq : ∫ r in a..s, ev (A (v r)) = ∫ r in a..s, ev (w r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hr
      simp [w, hclamp_eq ⟨hr.1, hr.2.trans hs.2⟩]
    rw [heq, ev.intervalIntegral_comp_comm (hw_cont.intervalIntegrable a s)] at hftc
    change v s x = v a x + ev (∫ r in a..s, w r)
    linarith [show ev (v s) = v s x from rfl, show ev (v a) = v a x from rfl]
  exact exp_flow_of_integral A hab_lt.le hw_cont hvg (fun s hs ↦ by simp [w, hclamp_eq hs])

private def localBddSet (v : ℝ → C(I, ℝ)) (T : ℝ) : Set ℝ :=
  { s ∈ Set.Icc 0 T | ∃ ε > 0, ∃ B : ℝ, ∀ r ∈ Set.Icc 0 T, |r - s| < ε → ‖v r‖ ≤ B }

private lemma compact_bdd_of_subset_localBdd {v : ℝ → C(I, ℝ)} {T c d : ℝ} (hcd : c ≤ d)
    (hsub : Set.Icc c d ⊆ localBddSet v T) : ∃ B : ℝ, ∀ r ∈ Set.Icc c d, ‖v r‖ ≤ B := by
  have hcov : ∀ q ∈ Set.Icc c d, ∃ ε > 0, ∃ Mq : ℝ,
      ∀ r' ∈ Set.Icc c d, |r' - q| < ε → ‖v r'‖ ≤ Mq := by
    intro q hq
    obtain ⟨_, ε, hε, Mq, hMq⟩ := hsub hq
    exact ⟨ε, hε, Mq, fun r' hr' hrq ↦ hMq r' (hsub hr').1 hrq⟩
  choose ε hε Mq hMq using hcov
  obtain ⟨tfin, htfin_sub⟩ := isCompact_Icc.elim_finite_subcover
    (fun q : Set.Icc c d ↦ Metric.ball q.1 (ε q.1 q.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hε q hq)⟩)
  refine ⟨tfin.sup' (by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at htfin_sub
    simpa using htfin_sub (show c ∈ Set.Icc c d from ⟨le_rfl, hcd⟩))
    (fun q ↦ max (Mq q.1 q.2) 0), fun r' hr' ↦ ?_⟩
  obtain ⟨q, hqt, hqball⟩ := Set.mem_iUnion₂.mp (htfin_sub hr')
  exact (hMq q.1 q.2 r' hr' (by simpa [Real.dist_eq] using hqball)).trans
    ((le_max_left _ _).trans (Finset.le_sup' (fun q : Set.Icc c d ↦ max (Mq q.1 q.2) 0) hqt))

private lemma isClosed_sdiff_localBdd (v : ℝ → C(I, ℝ)) (T : ℝ) :
    IsClosed (Set.Icc 0 T \ localBddSet v T) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro s hs
  by_cases hsS : s ∈ Set.Icc 0 T
  · have hsU : s ∈ localBddSet v T := by_contra fun h ↦ hs ⟨hsS, h⟩
    rcases hsU with ⟨_, ε, hε, B, hB⟩
    refine ⟨ε / 2, half_pos hε, fun s' hs' hmem ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    by_cases hs'S : s' ∈ Set.Icc 0 T
    · apply hmem.2
      refine ⟨hs'S, ε / 2, half_pos hε, B, fun r hr hrs' ↦ hB r hr ?_⟩
      exact (abs_sub_le r s' s).trans_lt (by linarith)
    · exact hs'S hmem.1
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl s hsS
    exact ⟨ε, hε, fun s' hs' hmem ↦ hball hs' hmem.1⟩

private lemma exp_norm_bound_from_flow (A : C(I, ℝ) →L[ℝ] C(I, ℝ)) {v : ℝ → C(I, ℝ)}
    {T s d : ℝ} (hs : s ∈ Set.Icc 0 T) (hd : d ∈ Set.Icc 0 T) {N : ℕ} (hnorm : ‖v d‖ ≤ N)
    (hflow : v d = NormedSpace.exp ((d - s) • A) (v s)) :
    ‖v s‖ ≤ (N : ℝ) * Real.exp (T * ‖A‖) := by
  have hinv : v s = NormedSpace.exp ((s - d) • A) (v d) := by
    calc v s = NormedSpace.exp ((s - d) • A) (NormedSpace.exp ((d - s) • A) (v s)) := by
          rw [← ContinuousLinearMap.exp_add_smul_apply]; simp
      _ = NormedSpace.exp ((s - d) • A) (v d) := by rw [← hflow]
  have hsd : |s - d| ≤ T := abs_sub_le_iff.mpr
    ⟨by linarith [hs.2, hd.1], by linarith [hs.1, hd.2]⟩
  have hexp_le : ‖NormedSpace.exp ((s - d) • A)‖ ≤ Real.exp (T * ‖A‖) :=
    (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le A (s - d)).trans
      (Real.exp_le_exp.mpr (by
        rw [Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hsd (norm_nonneg A)))
  rw [hinv]
  exact ((NormedSpace.exp ((s - d) • A)).le_opNorm (v d)).trans
    ((mul_le_mul hexp_le hnorm (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _))

private lemma flow_bound_of_lt (A : C(I, ℝ) →L[ℝ] C(I, ℝ)) {v : ℝ → C(I, ℝ)}
    (hvdiff : ∀ t ≥ 0, ∀ x : I, HasDerivWithinAt (fun s ↦ v s x) (A (v t) x) (Set.Ici 0) t)
    {T r t₀ s : ℝ} {N : ℕ} (ht₀ : t₀ ∈ Set.Icc 0 T \ localBddSet v T)
    (hN_ball : ∀ q ∈ Set.Icc 0 T \ localBddSet v T, |q - t₀| < r → ‖v q‖ ≤ N)
    (hs : s ∈ Set.Icc 0 T) (hsU : s ∈ localBddSet v T) (hst : s < t₀) (hst_dist : |s - t₀| < r) :
    ‖v s‖ ≤ (N : ℝ) * Real.exp (T * ‖A‖) := by
  let E : Set ℝ := { q ∈ Set.Icc s t₀ | Set.Ico s q ⊆ localBddSet v T }
  let qStar : ℝ := sSup E
  have hE_ne : E.Nonempty := ⟨s, ⟨le_rfl, hst.le⟩, by simp⟩
  have hE_bdd : BddAbove E := ⟨t₀, fun _ hq ↦ hq.1.2⟩
  have hsq : s < qStar := by
    obtain ⟨_, ε, hε, Mε, hMε⟩ := hsU
    let q₁ : ℝ := min t₀ (s + ε / 2)
    have hq₁E : q₁ ∈ E := ⟨⟨le_min hst.le (by linarith), min_le_left _ _⟩, fun p hp ↦
      ⟨⟨hs.1.trans hp.1, hp.2.le.trans ((min_le_left _ _).trans ht₀.1.2)⟩, ε / 2,
        half_pos hε, Mε, fun r' hr' hrp ↦ hMε r' hr' (by
          have hps : |p - s| < ε / 2 := abs_lt.mpr
            ⟨by linarith [hp.1], by linarith [hp.2, min_le_right t₀ (s + ε / 2)]⟩
          exact (abs_sub_le r' p s).trans_lt (by linarith))⟩⟩
    exact lt_of_lt_of_le (lt_min hst (by linarith)) (le_csSup hE_bdd hq₁E)
  have hqt₀ : qStar ≤ t₀ := csSup_le hE_ne fun _ hq ↦ hq.1.2
  have hqS : qStar ∈ Set.Icc 0 T := ⟨hs.1.trans hsq.le, hqt₀.trans ht₀.1.2⟩
  have hIco_sub : Set.Ico s qStar ⊆ localBddSet v T := fun p hp ↦ by
    obtain ⟨q, hqE, hpq⟩ := exists_lt_of_lt_csSup hE_ne hp.2
    exact hqE.2 ⟨hp.1, hpq⟩
  have hqK : qStar ∈ Set.Icc 0 T \ localBddSet v T := by
    refine ⟨hqS, fun hqU ↦ ?_⟩
    rcases eq_or_lt_of_le hqt₀ with h_eq | h_lt
    · exact ht₀.2 (h_eq ▸ hqU)
    · obtain ⟨_, ε, hε, Mε, hMε⟩ := hqU
      let q₂ : ℝ := min t₀ (qStar + ε / 2)
      have hq₂_gt : qStar < q₂ := lt_min h_lt (by linarith)
      have hq₂E : q₂ ∈ E := ⟨⟨hsq.le.trans hq₂_gt.le, min_le_left _ _⟩, fun p hp ↦ by
        rcases lt_or_ge p qStar with hpq | hpq
        · exact hIco_sub ⟨hp.1, hpq⟩
        · refine ⟨⟨hs.1.trans hp.1, hp.2.le.trans ((min_le_left _ _).trans ht₀.1.2)⟩,
            ε / 2, half_pos hε, Mε, fun r' hr' hrp ↦ hMε r' hr' ?_⟩
          have hpq' : |p - qStar| < ε / 2 := abs_lt.mpr
            ⟨by linarith, by linarith [hp.2, min_le_right t₀ (qStar + ε / 2)]⟩
          exact (abs_sub_le r' p qStar).trans_lt (by linarith)⟩
      exact (le_csSup hE_bdd hq₂E).not_gt hq₂_gt
  have hq_dist : |qStar - t₀| < r := by
    rw [abs_of_nonpos (sub_nonpos.mpr hqt₀)]
    rw [abs_of_neg (sub_neg.mpr hst)] at hst_dist
    linarith
  have hq_norm : ‖v qStar‖ ≤ N := hN_ball qStar hqK hq_dist
  have hflow_Ico : ∀ p ∈ Set.Ico s qStar, v p = NormedSpace.exp ((p - s) • A) (v s) := by
    intro p hp
    obtain ⟨Bp, hBp⟩ := compact_bdd_of_subset_localBdd hp.1
      (fun z hz ↦ hIco_sub ⟨hz.1, hz.2.trans_lt hp.2⟩)
    exact pointwise_flow_on_Icc A hvdiff hs.1 hp.1 hBp p ⟨hp.1, le_rfl⟩
  have hflow_q : v qStar = NormedSpace.exp ((qStar - s) • A) (v s) := by
    ext x
    have : (𝓝[Set.Ico s qStar] qStar).NeBot := right_nhdsWithin_Ico_neBot hsq
    have h1 : Filter.Tendsto (fun p ↦ v p x) (𝓝[Set.Ico s qStar] qStar) (𝓝 (v qStar x)) :=
      ((hvdiff qStar hqS.1 x).continuousWithinAt).mono_left
        (nhdsWithin_mono _ fun p hp ↦ hs.1.trans hp.1)
    have h2 : Filter.Tendsto (fun p ↦ (NormedSpace.exp ((p - s) • A) (v s)) x)
        (𝓝[Set.Ico s qStar] qStar) (𝓝 ((NormedSpace.exp ((qStar - s) • A) (v s)) x)) :=
      ((continuous_eval_const x).comp (((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_id.sub continuous_const)).clm_apply
        continuous_const)).continuousAt.continuousWithinAt
    exact tendsto_nhds_unique
      (h1.congr' (eventually_nhdsWithin_of_forall fun p hp ↦ by rw [hflow_Ico p hp])) h2
  exact exp_norm_bound_from_flow A hs hqS hq_norm hflow_q

private lemma flow_bound_of_gt (A : C(I, ℝ) →L[ℝ] C(I, ℝ)) {v : ℝ → C(I, ℝ)}
    (hvdiff : ∀ t ≥ 0, ∀ x : I, HasDerivWithinAt (fun s ↦ v s x) (A (v t) x) (Set.Ici 0) t)
    {T r t₀ s : ℝ} {N : ℕ} (ht₀ : t₀ ∈ Set.Icc 0 T \ localBddSet v T)
    (hN_ball : ∀ q ∈ Set.Icc 0 T \ localBddSet v T, |q - t₀| < r → ‖v q‖ ≤ N)
    (hs : s ∈ Set.Icc 0 T) (hsU : s ∈ localBddSet v T) (hts : t₀ < s) (hst_dist : |s - t₀| < r) :
    ‖v s‖ ≤ (N : ℝ) * Real.exp (T * ‖A‖) := by
  let E : Set ℝ := { q ∈ Set.Icc t₀ s | Set.Ioc q s ⊆ localBddSet v T }
  let qStar : ℝ := sInf E
  have hE_ne : E.Nonempty := ⟨s, ⟨hts.le, le_rfl⟩, by simp⟩
  have hE_bdd : BddBelow E := ⟨t₀, fun _ hq ↦ hq.1.1⟩
  have hqs : qStar < s := by
    obtain ⟨_, ε, hε, Mε, hMε⟩ := hsU
    let q₁ : ℝ := max t₀ (s - ε / 2)
    have hq₁E : q₁ ∈ E := ⟨⟨le_max_left _ _, max_le hts.le (by linarith)⟩, fun p hp ↦
      ⟨⟨ht₀.1.1.trans ((le_max_left _ _).trans hp.1.le), hp.2.trans hs.2⟩, ε / 2,
        half_pos hε, Mε, fun r' hr' hrp ↦ hMε r' hr' (by
          have hps : |p - s| < ε / 2 := abs_lt.mpr
            ⟨by linarith [hp.1, le_max_right t₀ (s - ε / 2)], by linarith [hp.2]⟩
          exact (abs_sub_le r' p s).trans_lt (by linarith))⟩⟩
    exact lt_of_le_of_lt (csInf_le hE_bdd hq₁E) (max_lt hts (by linarith))
  have ht₀q : t₀ ≤ qStar := le_csInf hE_ne fun _ hq ↦ hq.1.1
  have hqS : qStar ∈ Set.Icc 0 T := ⟨ht₀.1.1.trans ht₀q, hqs.le.trans hs.2⟩
  have hIoc_sub : Set.Ioc qStar s ⊆ localBddSet v T := fun p hp ↦ by
    obtain ⟨q, hqE, hqp⟩ := exists_lt_of_csInf_lt hE_ne hp.1
    exact hqE.2 ⟨hqp, hp.2⟩
  have hqK : qStar ∈ Set.Icc 0 T \ localBddSet v T := by
    refine ⟨hqS, fun hqU ↦ ?_⟩
    rcases eq_or_lt_of_le ht₀q with h_eq | h_lt
    · exact ht₀.2 (h_eq.symm ▸ hqU)
    · obtain ⟨_, ε, hε, Mε, hMε⟩ := hqU
      let q₂ : ℝ := max t₀ (qStar - ε / 2)
      have hq₂_lt : q₂ < qStar := max_lt h_lt (by linarith)
      have hq₂E : q₂ ∈ E := ⟨⟨le_max_left _ _, hq₂_lt.le.trans hqs.le⟩, fun p hp ↦ by
        rcases lt_or_ge qStar p with hqp | hqp
        · exact hIoc_sub ⟨hqp, hp.2⟩
        · refine ⟨⟨ht₀.1.1.trans ((le_max_left _ _).trans hp.1.le), hp.2.trans hs.2⟩,
            ε / 2, half_pos hε, Mε, fun r' hr' hrp ↦ hMε r' hr' ?_⟩
          have hpq' : |p - qStar| < ε / 2 := abs_lt.mpr
            ⟨by linarith [hp.1, le_max_right t₀ (qStar - ε / 2)], by linarith⟩
          exact (abs_sub_le r' p qStar).trans_lt (by linarith)⟩
      exact (csInf_le hE_bdd hq₂E).not_gt hq₂_lt
  have hq_dist : |qStar - t₀| < r := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht₀q)]
    rw [abs_of_pos (sub_pos.mpr hts)] at hst_dist
    linarith
  have hq_norm : ‖v qStar‖ ≤ N := hN_ball qStar hqK hq_dist
  have hflow_Ioc : ∀ p ∈ Set.Ioc qStar s, v s = NormedSpace.exp ((s - p) • A) (v p) := by
    intro p hp
    obtain ⟨Bp, hBp⟩ := compact_bdd_of_subset_localBdd hp.2
      (fun z hz ↦ hIoc_sub ⟨hp.1.trans_le hz.1, hz.2⟩)
    exact pointwise_flow_on_Icc A hvdiff (hqS.1.trans hp.1.le) hp.2 hBp s ⟨hp.2, le_rfl⟩
  have hflow_q : v qStar = NormedSpace.exp ((qStar - s) • A) (v s) := by
    ext x
    have : (𝓝[Set.Ioc qStar s] qStar).NeBot := left_nhdsWithin_Ioc_neBot hqs
    have h1 : Filter.Tendsto (fun p ↦ v p x) (𝓝[Set.Ioc qStar s] qStar) (𝓝 (v qStar x)) :=
      ((hvdiff qStar hqS.1 x).continuousWithinAt).mono_left
        (nhdsWithin_mono _ fun p hp ↦ hqS.1.trans hp.1.le)
    have h2 : Filter.Tendsto (fun p ↦ (NormedSpace.exp ((p - s) • A) (v s)) x)
        (𝓝[Set.Ioc qStar s] qStar) (𝓝 ((NormedSpace.exp ((qStar - s) • A) (v s)) x)) :=
      ((continuous_eval_const x).comp (((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_id.sub continuous_const)).clm_apply
        continuous_const)).continuousAt.continuousWithinAt
    have h1' : Filter.Tendsto (fun p ↦ (NormedSpace.exp ((p - s) • A) (v s)) x)
        (𝓝[Set.Ioc qStar s] qStar) (𝓝 (v qStar x)) :=
      h1.congr' (eventually_nhdsWithin_of_forall fun p hp ↦ by
        calc v p x
            = (NormedSpace.exp ((p - s) • A) (NormedSpace.exp ((s - p) • A) (v p))) x := by
                rw [← ContinuousLinearMap.exp_add_smul_apply]; simp
          _ = (NormedSpace.exp ((p - s) • A) (v s)) x := by rw [← hflow_Ioc p hp])
    exact tendsto_nhds_unique h1' h2
  exact exp_norm_bound_from_flow A hs hqS hq_norm hflow_q

private lemma baire_empty_sdiff_localBdd (A : C(I, ℝ) →L[ℝ] C(I, ℝ)) {v : ℝ → C(I, ℝ)}
    (hvdiff : ∀ t ≥ 0, ∀ x : I, HasDerivWithinAt (fun s ↦ v s x) (A (v t) x) (Set.Ici 0) t)
    {T : ℝ} (hT : 0 ≤ T) : Set.Icc 0 T \ localBddSet v T = ∅ := by
  by_contra hK_ne
  have hK_ne' : (Set.Icc 0 T \ localBddSet v T).Nonempty := Set.nonempty_iff_ne_empty.mpr hK_ne
  have hK_cpt : IsCompact (Set.Icc 0 T \ localBddSet v T) :=
    isCompact_Icc.of_isClosed_subset (isClosed_sdiff_localBdd v T) Set.sdiff_subset
  have : Nonempty (↥(Set.Icc 0 T \ localBddSet v T)) := hK_ne'.to_subtype
  have : CompactSpace (↥(Set.Icc 0 T \ localBddSet v T)) := isCompact_iff_compactSpace.mp hK_cpt
  have : BaireSpace (↥(Set.Icc 0 T \ localBddSet v T)) := BaireSpace.of_t2Space_locallyCompactSpace
  let F : ℕ → Set (↥(Set.Icc 0 T \ localBddSet v T)) := fun N ↦ { k | ‖v k.1‖ ≤ N }
  have hF_closed (N : ℕ) : IsClosed (F N) := by
    have hFeq : F N = ⋂ x : I, { k | |v k.1 x| ≤ N } := by
      ext k
      simp only [F, Set.mem_iInter]
      exact ContinuousMap.norm_le _ (Nat.cast_nonneg N)
    rw [hFeq]
    refine isClosed_iInter fun x ↦ isClosed_le ?_ continuous_const
    have hcont : ContinuousOn (fun s ↦ v s x) (Set.Ici 0) :=
      fun s hs ↦ (hvdiff s hs x).continuousWithinAt
    exact continuousOn_univ.mp
      ((hcont.comp continuous_subtype_val.continuousOn fun k _ ↦ k.2.1.1).abs)
  have hF_union : (⋃ N : ℕ, F N) = Set.univ := by
    ext k
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F]
    exact exists_nat_ge ‖v k.1‖
  have h_not_nd : ∃ N : ℕ, ¬ IsNowhereDense (F N) := by
    by_contra h_all
    push Not at h_all
    have hempty := interior_iUnion_eq_empty_of_isClosed_nat hF_closed h_all
    rw [hF_union, interior_univ] at hempty
    exact Set.univ_nonempty.ne_empty hempty
  obtain ⟨N, hN⟩ := h_not_nd
  have hint_ne : (interior (F N)).Nonempty := by
    rw [IsNowhereDense, (hF_closed N).closure_eq] at hN
    exact Set.nonempty_iff_ne_empty.mpr hN
  obtain ⟨k₀, hk₀⟩ := hint_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior k₀ hk₀
  have hN_ball : ∀ q ∈ Set.Icc 0 T \ localBddSet v T, |q - k₀.1| < r → ‖v q‖ ≤ N := by
    intro q hq hqdist
    have hk_ball : dist (⟨q, hq⟩ : ↥(Set.Icc 0 T \ localBddSet v T)) k₀ < r := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hqdist
    exact interior_subset (hball hk_ball)
  have hU_nbhd : k₀.1 ∈ localBddSet v T := by
    refine ⟨k₀.2.1, r, hr, (N : ℝ) * Real.exp (T * ‖A‖), fun s hs hst₀ ↦ ?_⟩
    by_cases hsK : s ∈ Set.Icc 0 T \ localBddSet v T
    · exact (hN_ball s hsK hst₀).trans (le_mul_of_one_le_right (Nat.cast_nonneg N)
        (Real.one_le_exp (mul_nonneg hT (norm_nonneg A))))
    · have hsU : s ∈ localBddSet v T := by_contra fun h ↦ hsK ⟨hs, h⟩
      have hne : s ≠ k₀.1 := fun h ↦ hsK (h ▸ k₀.2)
      rcases lt_or_gt_of_ne hne with hst | hts
      · exact flow_bound_of_lt A hvdiff k₀.2 hN_ball hs hsU hst hst₀
      · exact flow_bound_of_gt A hvdiff k₀.2 hN_ball hs hsU hts hst₀
  exact k₀.2.2 hU_nbhd

/-- Uniqueness of pointwise-in-`x` differentiable solutions to `∂_t u(t, x) = (A (u t)) x`
on `[0, ∞)` for a bounded linear operator `A : C([0, 1], ℝ) →L[ℝ] C([0, 1], ℝ)`. -/
theorem exp_eq_of_pointwise_deriv (A : C(I, ℝ) →L[ℝ] C(I, ℝ)) {u₀ : C(I, ℝ)}
    {u : ℝ → C(I, ℝ)} (hu0 : u 0 = u₀)
    (hudiff : ∀ t ≥ 0, ∀ x : I,
      HasDerivWithinAt (fun s ↦ u s x) (A (u t) x) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : u t = NormedSpace.exp (t • A) u₀ := by
  let v : ℝ → C(I, ℝ) := fun s ↦ u s - NormedSpace.exp (s • A) u₀
  have hvdiff : ∀ s ≥ 0, ∀ x : I,
      HasDerivWithinAt (fun r ↦ v r x) (A (v s) x) (Set.Ici 0) s := by
    intro s hs x
    let ev : C(I, ℝ) →L[ℝ] ℝ :=
      { toFun := fun φ ↦ φ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_eval_const x }
    have hexp : HasDerivWithinAt (fun r ↦ (NormedSpace.exp (r • A) u₀) x)
        (A (NormedSpace.exp (s • A) u₀) x) (Set.Ici 0) s :=
      (ev.hasFDerivAt.comp_hasDerivAt s (clmExp_hasDerivAt A u₀ s)).hasDerivWithinAt
    convert (hudiff s hs x).sub hexp using 1
    simp [v, map_sub]
  have hempty := baire_empty_sdiff_localBdd A hvdiff ht
  obtain ⟨B, hB⟩ := compact_bdd_of_subset_localBdd ht fun s hs ↦ by_contra fun hns ↦ by
    have hmem : s ∈ Set.Icc 0 t \ localBddSet v t := ⟨hs, hns⟩
    rw [hempty] at hmem
    exact hmem
  have hv_eq := pointwise_flow_on_Icc A hvdiff le_rfl ht hB t ⟨ht, le_rfl⟩
  have hv0 : v 0 = 0 := by simp [v, hu0]
  rw [hv0, map_zero] at hv_eq
  exact sub_eq_zero.mp hv_eq

end Papers.arxiv_2608_02103
