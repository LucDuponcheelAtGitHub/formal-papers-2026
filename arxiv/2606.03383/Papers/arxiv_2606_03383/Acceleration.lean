module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03383.Convergence
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.MeanInequalities

/-! # Accelerated Convergence Under Outer and Inner Domain Approximations
Outer-domain acceleration (`THM:outerAcceleratedConvergence`), strong-convexity inner-product
bounds (`LEM:improvedInnerProductBound1`, `LEM:improvedInnerProductBound2`), sharp repaired
induction (`PRO:advancedInductionBound`), and inner-domain acceleration (`THM:advancedConvergence`)
of Kaiser–Sutter (`arXiv:2606.03383v2`) under standard Lean axioms. -/
public section
noncomputable section
namespace Papers.arxiv_2606_03383
open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise RealInnerProductSpace ENNReal
variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma ereal_coe_toReal {x : EReal} (h0 : (0 : EReal) ≤ x) (ht : x ≠ ⊤) :
    x = (x.toReal : EReal) :=
  (EReal.coe_toReal ht (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0))).symm
private lemma measure_inter_ae [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (hB : ∀ᵐ ω ∂P, ω ∈ B) : P (A ∩ B) = P A := by
  classical
  have hBc : P Bᶜ = 0 := ae_iff.mp hB
  exact le_antisymm (measure_mono inter_subset_left) ((measure_mono fun ω hω ↦
    if hb : ω ∈ B then Or.inl ⟨hω, hb⟩ else Or.inr hb).trans
    ((measure_union_le (A ∩ B) Bᶜ).trans (by rw [hBc, add_zero])))
private lemma norm_inv_smul {v : H} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
private lemma infDist_rec_rate {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {Xproc Sproc : ℕ → Ω → H} {c₁ r₁ η₁ : ℝ} {ω : Ω} {n : ℕ}
    (hX : Xproc (n + 1) ω = Xproc n ω + fwStepSize n • (Sproc (n + 1) ω - Xproc n ω))
    (hS : Sproc (n + 1) ω ∈ Dproc (n + 1) ω)
    (hD : dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁) :
    Metric.infDist (Xproc (n + 1) ω) (D : Set H) ≤ (1 - fwStepSize n) *
      Metric.infDist (Xproc n ω) (D : Set H) + c₁ * (fwStepSize n) ^ (1 + r₁) +
      η₁ * fwStepSize n := by
  have := infDist_add_smul_sub_le_hausdorffDist D (Dproc (n + 1) ω) (Xproc n ω) hS
    (fwStepSize_pos n).le (fwStepSize_le_one n)
  rw [← hX] at this; rw [Real.rpow_add (fwStepSize_pos n), Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_left hD (fwStepSize_pos n).le]
section OuterDomainApproximation
variable [MeasurableSpace Ω] [MeasurableSpace H] {domF : Set H} {f : H → ℝ} {gradF : H → H}
  {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H} {X0 : Ω → H}
  (run : KnownObjFWRun Dproc D Eproc domF gradF X0)
include run
/-- On outer containment intersected with $N_0$, the LMO beats `-suboptGap`. -/
theorem outer_lmo_le_neg_suboptGap (n : ℕ) {ω : Ω}
    (hω : ω ∈ eventOuterContainment Dproc D ∩ eventN0 Dproc D Eproc domF X0) :
    ⟪run.Sproc (n + 1) ω - run.Xproc n ω, gradF (run.Xproc n ω)⟫ ≤
      -suboptGap D gradF (eventN0 Dproc D Eproc domF X0) run.Xproc n ω := by
  obtain ⟨s, hsD, hs⟩ :=
    exists_attains_suboptGap (D := D) (gradF := gradF) (Xproc := run.Xproc) (n := n) hω.2
  have := run.S_optim n ω hω.2 s (mem_eventOuterContainment_iff.mp hω.1 n hsD)
  rw [← hs, ← inner_neg_left, neg_sub, inner_sub_left, inner_sub_left]; linarith

variable (hf : IsC1ConvexOn domF f gradF)
include hf
/-- Outer containment upper bound: $f(\mathbf{X}_n(\omega)) - \mathrm{P}^\star \le C \lambda_n$. -/
theorem outer_err_le_curv_mul_step {ω : Ω}
    (hω : ω ∈ eventOuterContainment Dproc D ∩ eventN0 Dproc D Eproc domF X0) {C : ℝ}
    (hC : randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω ≤ (C : EReal)) :
    ∀ n : ℕ, 1 ≤ n → f (run.Xproc n ω) - optVal f D ≤ C * fwStepSize n := fun n hn ↦ by
  have hC' : unifCurvConst f gradF (Eproc ω) ≤ (C : EReal) := by
    rwa [randCurvConst_of_mem hω.2] at hC
  have hbd := generalInductionBound_zero (T := fun k ↦ f (run.Xproc k ω) - optVal f D) (r := 1)
    (A₁ := C / 2) (A₂ := 0) ⟨zero_le_one, le_rfl⟩
    (by linarith [EReal.coe_le_coe_iff.mp ((randCurvConst_nonneg f gradF Eproc _ ω).trans hC)])
    (fun k ↦ by
      have := curv_quad_bound_of_le hC' (run.X_mem_Eproc k ω hω.2) (run.S_mem_Eproc k hω.2)
        (fwStepSize_pos k).le (fwStepSize_le_one k); rw [← run.X_succ k ω] at this
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      nlinarith [outer_lmo_le_neg_suboptGap run k hω,
        suboptGap_ge_subopt_on_eventN0 hf run k hω.2, fwStepSize_pos k]) n hn
  rw [Real.rpow_one] at hbd; linarith
/-- Unconditional `EReal` outer-containment upper bound. -/
theorem outer_err_le_randCurvConst_ereal {ω : Ω}
    (hω : ω ∈ eventOuterContainment Dproc D ∩ eventN0 Dproc D Eproc domF X0) :
    ∀ n : ℕ, 1 ≤ n → ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal) ≤
      randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω *
        ((fwStepSize n : ℝ) : EReal) := fun n hn ↦ by
  by_cases htop : randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω = ⊤
  · rw [htop, EReal.top_mul_coe_of_pos (fwStepSize_pos n)]; exact le_top
  · have hC := ereal_coe_toReal (randCurvConst_nonneg f gradF Eproc _ ω) htop
    rw [hC, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact outer_err_le_curv_mul_step run hf hω (le_of_eq hC) n hn

variable [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
  {P : Measure Ω} [IsProbabilityMeasure P] {β₁ r₁ η₁ c₁ ε₀ δ : ℝ}
  (hD_meas : ∀ n, Measurable (Dproc n))
  (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
  (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H)) (hOuter : AssumpOuterDomain P Dproc D δ)
include hD_meas hN0Plus hX0_ae hOuter
/-- `THM:outerAcceleratedConvergence` (unconditional `EReal` form). -/
theorem outerAcceleratedConvergence_ereal (hDRate : AssumpDomainRate P Dproc D β₁ r₁ η₁ c₁) :
    ∃ A : Ω → ℝ, (∀ ω, 0 ≤ A ω) ∧
      (Measurable (randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0)) →
        Measurable Eproc → Measurable A) ∧
      ENNReal.ofReal (1 - (β₁ + ε₀ + δ)) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
        -A ω * (fwStepSize n) ^ r₁ -
            η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω ≤
          f (run.Xproc n ω) - optVal f D ∧
        ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal) ≤
          randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω *
            ((fwStepSize n : ℝ) : EReal)} := by
  obtain ⟨_, hr₁, hη₁, hc₁, hPD⟩ := assumpDomainRate_iff.mp hDRate
  set N0 := eventN0 Dproc D Eproc domF X0; let Lf := randLipschitzBound gradF Eproc N0
  have hdc : Continuous (fun K : ConvexBody H ↦ Metric.diam (K : Set H)) :=
    Metric.continuous_iff.mpr fun K ε hε ↦ ⟨ε / 2, half_pos hε, fun K' hK' ↦ by
      have hle (X Y : ConvexBody H) : Metric.diam (X : Set H) ≤ Metric.diam (Y : Set H) +
          2 * dist X Y := Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
        obtain ⟨x', hx', hxx'⟩ := Y.isCompact.exists_infDist_eq_dist Y.nonempty x
        obtain ⟨y', hy', hyy'⟩ := Y.isCompact.exists_infDist_eq_dist Y.nonempty y
        have hi {z w} (hz : z ∈ X) (h : Metric.infDist z (Y : Set H) = dist z w) :=
          h ▸ hausdorffDist_convexBody_eq_dist X Y ▸
            Metric.infDist_le_hausdorffDist_of_mem hz ConvexBody.hausdorffEDist_ne_top
        linarith [hi hx hxx', hi hy hyy', dist_triangle4 x x' y' y, dist_comm y y',
          Metric.dist_le_diam_of_mem Y.isCompact.isBounded hx' hy']
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hle K K', hle K' K, dist_comm K' K]⟩
  refine ⟨fun ω ↦ 4 * max (Metric.diam (Eproc ω : Set H)) c₁ * Lf ω, fun ω ↦ mul_nonneg
    (mul_nonneg (by norm_num) (Metric.diam_nonneg.trans (le_max_left _ _)))
    (randLipschitzBound_nonneg gradF Eproc N0 ω),
    fun hL hE ↦ (((hdc.measurable.comp hE).max measurable_const).const_mul 4).mul hL, ?_⟩
  rw [show β₁ + ε₀ + δ = β₁ + δ + ε₀ by ring]
  refine (prob_inter_three_ge (measurableSet_eventDomainRate hD_meas D c₁ r₁ η₁)
    (measurableSet_eventOuterContainment (fun n ↦ hD_meas (n + 1)) D) hPD
    (assumpOuterDomain_iff.mp hOuter).2 (prob_eventN0_ge hN0Plus hX0_ae)).trans
    (measure_mono fun ω ⟨⟨hωD, hωO⟩, hωN0⟩ n hn ↦ ⟨?_,
      outer_err_le_randCurvConst_ereal run hf ⟨hωO, hωN0⟩ n hn⟩)
  have := generalInductionBound_one (T := fun k ↦ Metric.infDist (run.Xproc k ω) (D : Set H))
    ⟨hr₁.1.le, hr₁.2⟩ hc₁.le hη₁ (fun k hk ↦ infDist_rec_rate (run.X_succ k ω) (run.S_mem_D k ω)
      (mem_eventDomainRate_iff.mp hωD k hk)) n hn
  have h1 : |Metric.infDist (run.Xproc 1 ω) (D : Set H)| ≤ Metric.diam (Eproc ω : Set H) := by
    rw [abs_of_nonneg Metric.infDist_nonneg]; obtain ⟨y, hyD⟩ := D.nonempty
    exact (Metric.infDist_le_dist_of_mem hyD).trans (Metric.dist_le_diam_of_mem
      (Eproc ω).isCompact.isBounded (run.X_mem_Eproc 1 ω hωN0) ((mem_eventN0_iff.mp hωN0).2.1 hyD))
  have hinf : Metric.infDist (run.Xproc n ω) (D : Set H) ≤
      4 * max (Metric.diam (Eproc ω : Set H)) c₁ * (fwStepSize n) ^ r₁ + η₁ := by
    nlinarith [max_le_max_right c₁ h1, Real.rpow_nonneg (fwStepSize_pos n).le r₁]
  dsimp [Lf]
  nlinarith [randLipschitzBound_nonneg gradF Eproc N0 ω, lowerBoundError_knownObj hf run n hωN0]
/-- `THM:outerAcceleratedConvergence` (real-valued corollary when $\mathbf{C} < \infty$). -/
theorem outerAcceleratedConvergence (hDRate : AssumpDomainRate P Dproc D β₁ r₁ η₁ c₁)
    (hCurv_fin : ∀ ω, randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω < ⊤) :
    ∃ A : Ω → ℝ, (∀ ω, 0 ≤ A ω) ∧
      (Measurable (randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0)) →
        Measurable Eproc → Measurable A) ∧
      ENNReal.ofReal (1 - (β₁ + ε₀ + δ)) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
        -A ω * (fwStepSize n) ^ r₁ -
            η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω ≤
          f (run.Xproc n ω) - optVal f D ∧
        f (run.Xproc n ω) - optVal f D ≤
          (randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω).toReal *
            fwStepSize n} :=
  let ⟨A, hA_nn, hA_meas, hP⟩ :=
    outerAcceleratedConvergence_ereal run hf hD_meas hN0Plus hX0_ae hOuter hDRate
  ⟨A, hA_nn, hA_meas, hP.trans (measure_mono fun ω hω n hn ↦ ⟨(hω n hn).1, by
    have hub := (hω n hn).2
    rwa [ereal_coe_toReal (randCurvConst_nonneg f gradF Eproc _ ω) (hCurv_fin ω).ne,
      ← EReal.coe_mul, EReal.coe_le_coe_iff] at hub⟩)⟩
/-- `THM:outerAcceleratedConvergence` with $n = 0$-indexed rate bound. -/
theorem outerAcceleratedConvergence_explicit (hr₁ : r₁ ∈ Set.Ioc (0 : ℝ) 1) (hc₁ : 0 < c₁)
    (hPD0 : ENNReal.ofReal (1 - β₁) ≤
      P {ω : Ω | ∀ n : ℕ, dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁}) :
    ENNReal.ofReal (1 - (β₁ + ε₀ + δ)) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
      -(2 * c₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω) *
            (fwStepSize n) ^ r₁ -
          η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω ≤
        f (run.Xproc n ω) - optVal f D ∧
      ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal) ≤
        randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω *
          ((fwStepSize n : ℝ) : EReal)} := by
  have hM0 : MeasurableSet
      {ω : Ω | ∀ n : ℕ, dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁} := by
    simpa only [ofPred_forall] using MeasurableSet.iInter fun n ↦ measurableSet_le
      (show Measurable fun ω ↦ dist (Dproc (n + 1) ω) D from
        (continuous_id.dist continuous_const).measurable.comp (hD_meas (n + 1))) measurable_const
  rw [show β₁ + ε₀ + δ = β₁ + δ + ε₀ by ring]
  refine (prob_inter_three_ge hM0 (measurableSet_eventOuterContainment (fun n ↦ hD_meas (n + 1)) D)
    hPD0 (assumpOuterDomain_iff.mp hOuter).2 (prob_eventN0_ge hN0Plus hX0_ae)).trans
    (measure_mono fun ω ⟨⟨hωD, hωO⟩, hωN0⟩ n hn ↦ ⟨?_,
      outer_err_le_randCurvConst_ereal run hf ⟨hωO, hωN0⟩ n hn⟩)
  nlinarith [generalInductionBound_zero (T := fun k ↦ Metric.infDist (run.Xproc k ω) (D : Set H))
    ⟨hr₁.1.le, hr₁.2⟩ hc₁.le (fun k ↦ infDist_rec_rate (run.X_succ k ω) (run.S_mem_D k ω) (hωD k))
    n hn, randLipschitzBound_nonneg gradF Eproc (eventN0 Dproc D Eproc domF X0) ω,
    lowerBoundError_knownObj hf run n hωN0]
end OuterDomainApproximation

section StrongConvexityBounds
variable {domF : Set H} {f : H → ℝ} {gradF : H → H} {D : ConvexBody H} {μ α : ℝ}
  (hf : IsC1ConvexOn domF f gradF) (hD : (D : Set H) ⊆ domF)
include hf hD

/-- First-order optimality at a minimizer $x^\star \in D$. -/
theorem inner_sub_minimizer_nonneg {xstar : H} (hxstar : xstar ∈ D) (hopt : f xstar = optVal f D)
    {x : H} (hx : x ∈ D) : 0 ≤ ⟪x - xstar, gradF xstar⟫ := by
  let g := hf.restrictToConvexBody hD; let xp : BodyPt D := ⟨xstar, hxstar⟩
  let yp : BodyPt D := ⟨x, hx⟩; let φ : ℝ → ℝ := fun u ↦ ⟪x - xstar, g.grad (segPoint D xp yp u)⟫
  have hφc : Continuous φ :=
    continuous_const.inner (g.grad.continuous.comp (continuous_segPoint D xp yp))
  have hφ0 : φ 0 = ⟪x - xstar, gradF xstar⟫ := by
    have : segPoint D xp yp 0 = xp := BodyPt.ext (by simp [xp]); simp [φ, g, xp, this]
  by_contra hlt; push Not at hlt; rw [← hφ0] at hlt
  obtain ⟨r, hrp, hr⟩ := Metric.continuousAt_iff.mp hφc.continuousAt (-φ 0 / 2) (by linarith)
  let s := min (1 : ℝ) (r / 2); have hsp : 0 < s := lt_min zero_lt_one (half_pos hrp)
  have hint := intervalIntegral.integral_mono_on (f := φ) (g := fun _ ↦ φ 0 / 2) hsp.le
    (hφc.intervalIntegrable (μ := volume) 0 s) intervalIntegrable_const fun u hu ↦ by
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hr (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        linarith [hu.2, min_le_right (1 : ℝ) (r / 2)]))).2]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have hseg := g.sub_eq_integral_segment xp yp hsp.le (min_le_left _ _)
  simp only [g, xp, IsC1ConvexOn.restrictToConvexBody_val] at hseg
  linarith [optVal_le_of_mem (hf.continuousOn_val.mono hD) (segPoint D xp yp s).mem,
    mul_neg_of_pos_of_neg hsp (by linarith : φ 0 / 2 < 0)]
/-- Quadratic growth of a $\mu$-strongly convex objective away from $x^\star \in D$. -/
theorem sq_dist_minimizer_le_of_isStronglyConvexFunOn
    (hμ : IsStronglyConvexFunOn μ (D : Set H) f gradF) {xstar : H} (hxstar : xstar ∈ D)
    (hopt : f xstar = optVal f D) {x : H} (hx : x ∈ D) :
    (μ / 2) * ‖x - xstar‖ ^ 2 ≤ f x - optVal f D := by
  linarith [(isStronglyConvexFunOn_iff.mp hμ).2 x hx xstar hxstar,
    inner_sub_minimizer_nonneg hf hD hxstar hopt hx]
/-- Uniqueness of the optimal solution $x^\star \in D$ for a $\mu$-strongly convex objective. -/
theorem unique_minimizer_of_isStronglyConvexFunOn
    (hμ : IsStronglyConvexFunOn μ (D : Set H) f gradF) :
    ∃! xstar, xstar ∈ D ∧ f xstar = optVal f D :=
  let ⟨xstar, hxstar, hopt, _⟩ := exists_minimizer_optVal (hf.continuousOn_val.mono hD)
  ⟨xstar, ⟨hxstar, hopt⟩, fun y ⟨hyD, hyopt⟩ ↦ sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [(isStronglyConvexFunOn_iff.mp hμ).1,
      sq_dist_minimizer_le_of_isStronglyConvexFunOn hf hD hμ hxstar hopt hyD]) (sq_nonneg _))))⟩
/-- `LEM:improvedInnerProductBound1` (pointwise) for $\mu$-strongly convex $f$. -/
theorem improvedInnerProductBound1_pointwise (hμ : IsStronglyConvexFunOn μ (D : Set H) f gradF)
    {x : H} (hx : x ∈ D) : (μ / 2) * (f x - optVal f D) ≤ ‖gradF x‖ ^ 2 := by
  obtain ⟨xstar, hxstar, hopt, _⟩ := exists_minimizer_optVal (hf.continuousOn_val.mono hD)
  by_cases heq : x = xstar
  · rw [heq, hopt, sub_self, mul_zero]; exact sq_nonneg _
  · have := hf.firstOrder_convex hD hx hxstar
    have : ⟪xstar - x, gradF x⟫ = -⟪x - xstar, gradF x⟫ := by rw [← inner_neg_left, neg_sub]
    have hgap := sub_nonneg.mpr (optVal_le_of_mem (hf.continuousOn_val.mono hD) hx)
    have hq := sq_dist_minimizer_le_of_isStronglyConvexFunOn hf hD hμ hxstar hopt hx
    have : (f x - optVal f D) ^ 2 ≤ ‖x - xstar‖ ^ 2 * ‖gradF x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hgap ((by linarith :
        f x - optVal f D ≤ ⟪x - xstar, gradF x⟫).trans (real_inner_le_norm _ _)) 2
    exact le_of_mul_le_mul_right (by nlinarith)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr heq)))
/-- `LEM:improvedInnerProductBound2` (pointwise) for $\alpha$-strongly convex $D$. -/
theorem improvedInnerProductBound2_pointwise {D' : ConvexBody H}
    (hα : IsStronglyConvexSet α (D : Set H)) (hD'D : (D' : Set H) ⊆ (D : Set H)) {x s : H}
    (hx : x ∈ D) (hs : s ∈ D') (hopt : ∀ t ∈ D', ⟪s, gradF x⟫ ≤ ⟪t, gradF x⟫) :
    ⟪s - x, gradF x⟫ ≤ -(1 / 2) * (f x - optVal f D) -
      (α / 8) * ‖s - x‖ ^ 2 * ‖gradF x‖ + (3 / 2) * dist D' D * lipschitzBound gradF D := by
  have hcomp (w : H) (hw : w ∈ D) : ⟪s - x, gradF x⟫ ≤
      ⟪w - x, gradF x⟫ + dist D' D * lipschitzBound gradF D := by
    obtain ⟨u, huD', hwu⟩ := D'.isCompact.exists_infDist_eq_dist D'.nonempty w
    have hwu_le : ‖u - w‖ ≤ dist D' D := by
      rw [← dist_eq_norm, dist_comm, ← hwu, ← hausdorffDist_convexBody_eq_dist,
        Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hw ConvexBody.hausdorffEDist_ne_top
    have : ⟪s - x, gradF x⟫ ≤ ⟪w - x, gradF x⟫ + ⟪u - w, gradF x⟫ := by
      rw [← inner_add_left, show w - x + (u - w) = u - x by abel, inner_sub_left, inner_sub_left]
      linarith [hopt u huD']
    linarith [(real_inner_le_norm (u - w) (gradF x)).trans (mul_le_mul hwu_le
      (norm_grad_le_lipschitzBound (hf.continuousOn_grad.mono hD) hx) (norm_nonneg _) dist_nonneg)]
  obtain ⟨xstar, hxstar, hopt_eq, _⟩ := exists_minimizer_optVal (hf.continuousOn_val.mono hD)
  have h1 : ⟪s - x, gradF x⟫ ≤ -(f x - optVal f D) + dist D' D * lipschitzBound gradF D := by
    linarith [hcomp xstar hxstar, hf.firstOrder_convex hD hx hxstar]
  by_cases hg : gradF x = 0
  · have := hf.firstOrder_convex hD hx hxstar
    simp only [hg, inner_zero_right, add_zero, norm_zero, mul_zero, sub_zero] at this ⊢
    nlinarith [optVal_le_of_mem (hf.continuousOn_val.mono hD) hx,
      dist_nonneg (x := D') (y := D), lipschitzBound_nonneg gradF D]
  · have hgpos : 0 < ‖gradF x‖ := norm_pos_iff.mpr hg
    have h2' := hcomp _ ((isStronglyConvexSet_iff.mp hα).2 s (hD'D hs) x hx (1 / 2)
      ⟨by norm_num, by norm_num⟩ (-‖gradF x‖⁻¹ • gradF x)
      (by rw [neg_smul, norm_neg]; exact norm_inv_smul hg))
    rw [show (1 / 2 : ℝ) • s + (1 - 1 / 2 : ℝ) • x +
        ((1 / 2) * (1 - 1 / 2) * (α / 2) * ‖s - x‖ ^ 2) • (-‖gradF x‖⁻¹ • gradF x) - x =
        (1 / 2 : ℝ) • (s - x) - ((α / 8) * ‖s - x‖ ^ 2 * ‖gradF x‖⁻¹) • gradF x by module,
      inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, show (α / 8) * ‖s - x‖ ^ 2 * ‖gradF x‖⁻¹ * ‖gradF x‖ ^ 2 =
        (α / 8) * ‖s - x‖ ^ 2 * ‖gradF x‖ by field_simp, ← inner_sub_left] at h2'; linarith

omit hf in
private lemma mem_eventN0_inner {Dproc : ℕ → Ω → ConvexBody H} {X0 : Ω → H} {ω : Ω}
    (hω : ω ∈ eventInnerContainment Dproc D ∩ {ω | X0 ω ∈ (D : Set H)}) :
    ω ∈ eventN0 Dproc D (fun _ ↦ D) domF X0 :=
  mem_eventN0_iff.mpr ⟨mem_eventInnerContainment_iff.mp hω.1, Subset.rfl, hD, hω.2⟩

variable [MeasurableSpace Ω] [MeasurableSpace H] {Dproc : ℕ → Ω → ConvexBody H} {X0 : Ω → H}
  {P : Measure Ω} {δ : ℝ} (run : KnownObjFWRun Dproc D (fun _ ↦ D) domF gradF X0)
include run
/-- `LEM:improvedInnerProductBound1` on $I \cap \{\mathbf{X}_0 \in D\}$ for all $n$. -/
theorem improvedInnerProductBound1_on_event (hμ : IsStronglyConvexFunOn μ (D : Set H) f gradF)
    {ω : Ω} (hω : ω ∈ eventInnerContainment Dproc D ∩ {ω | X0 ω ∈ (D : Set H)}) (n : ℕ) :
    (μ / 2) * (f (run.Xproc n ω) - optVal f D) ≤ ‖gradF (run.Xproc n ω)‖ ^ 2 :=
  improvedInnerProductBound1_pointwise hf hD hμ (run.X_mem_Eproc n ω (mem_eventN0_inner hD hω))
/-- `LEM:improvedInnerProductBound1` on $I$ for all $n \ge 1$ (without $\mathbf{X}_0 \in D$). -/
theorem improvedInnerProductBound1_ge_one (hμ : IsStronglyConvexFunOn μ (D : Set H) f gradF)
    {ω : Ω} (hω : ω ∈ eventInnerContainment Dproc D) (n : ℕ) (hn : 1 ≤ n) :
    (μ / 2) * (f (run.Xproc n ω) - optVal f D) ≤ ‖gradF (run.Xproc n ω)‖ ^ 2 := by
  refine improvedInnerProductBound1_pointwise hf hD hμ ?_
  induction n, hn using Nat.le_induction with
  | base => rw [run.X_one ω]; exact mem_eventInnerContainment_iff.mp hω 0 (run.S_mem_D 0 ω)
  | succ k _ ih =>
    rw [run.X_succ_convexComb k ω]; exact D.convex ih
      (mem_eventInnerContainment_iff.mp hω k (run.S_mem_D k ω))
      (sub_nonneg.mpr (fwStepSize_le_one k)) (fwStepSize_pos k).le (sub_add_cancel 1 _)
/-- Probabilistic `LEM:improvedInnerProductBound1` for all $n \in \mathbb{N}$ ($\ge 1 - \delta$). -/
theorem prob_improvedInnerProductBound1_ge (hμ : IsStronglyConvexFunOn μ (D : Set H) f gradF)
    (hInner : AssumpInnerDomain P Dproc D δ) (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (D : Set H)) :
    ENNReal.ofReal (1 - δ) ≤ P {ω : Ω | ∀ n : ℕ,
      (μ / 2) * (f (run.Xproc n ω) - optVal f D) ≤ ‖gradF (run.Xproc n ω)‖ ^ 2} :=
  ((assumpInnerDomain_iff.mp hInner).2.trans_eq
    (measure_inter_ae (B := {ω | X0 ω ∈ (D : Set H)}) hX0_ae).symm).trans
    (measure_mono fun _ hω n ↦ improvedInnerProductBound1_on_event hf hD run hμ hω n)
/-- Probabilistic `LEM:improvedInnerProductBound1` for $n \ge 1$ without $\mathbf{X}_0 \in D$. -/
theorem prob_improvedInnerProductBound1_ge_one (hμ : IsStronglyConvexFunOn μ (D : Set H) f gradF)
    (hInner : AssumpInnerDomain P Dproc D δ) :
    ENNReal.ofReal (1 - δ) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
      (μ / 2) * (f (run.Xproc n ω) - optVal f D) ≤ ‖gradF (run.Xproc n ω)‖ ^ 2} :=
  (assumpInnerDomain_iff.mp hInner).2.trans (measure_mono fun _ hω n hn ↦
    improvedInnerProductBound1_ge_one hf hD run hμ hω n hn)
/-- `LEM:improvedInnerProductBound2` on $I \cap \{\mathbf{X}_0 \in D\}$ for all $n$. -/
theorem improvedInnerProductBound2_on_event (hα : IsStronglyConvexSet α (D : Set H)) {ω : Ω}
    (hω : ω ∈ eventInnerContainment Dproc D ∩ {ω | X0 ω ∈ (D : Set H)}) (n : ℕ) :
    ⟪run.Sproc (n + 1) ω - run.Xproc n ω, gradF (run.Xproc n ω)⟫ ≤
      -(1 / 2) * (f (run.Xproc n ω) - optVal f D) -
      (α / 8) * ‖run.Sproc (n + 1) ω - run.Xproc n ω‖ ^ 2 * ‖gradF (run.Xproc n ω)‖ +
      (3 / 2) * dist (Dproc (n + 1) ω) D * lipschitzBound gradF D :=
  improvedInnerProductBound2_pointwise hf hD hα (mem_eventInnerContainment_iff.mp hω.1 n)
    (run.X_mem_Eproc n ω (mem_eventN0_inner hD hω)) (run.S_mem_D n ω)
    (run.S_optim n ω (mem_eventN0_inner hD hω))
/-- Probabilistic form of `LEM:improvedInnerProductBound2` ($\ge 1 - \delta$). -/
theorem prob_improvedInnerProductBound2_ge (hα : IsStronglyConvexSet α (D : Set H))
    (hInner : AssumpInnerDomain P Dproc D δ) (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (D : Set H)) :
    ENNReal.ofReal (1 - δ) ≤ P {ω : Ω | ∀ n : ℕ,
      ⟪run.Sproc (n + 1) ω - run.Xproc n ω, gradF (run.Xproc n ω)⟫ ≤
        -(1 / 2) * (f (run.Xproc n ω) - optVal f D) -
        (α / 8) * ‖run.Sproc (n + 1) ω - run.Xproc n ω‖ ^ 2 * ‖gradF (run.Xproc n ω)‖ +
        (3 / 2) * dist (Dproc (n + 1) ω) D * lipschitzBound gradF D} :=
  ((assumpInnerDomain_iff.mp hInner).2.trans_eq
    (measure_inter_ae (B := {ω | X0 ω ∈ (D : Set H)}) hX0_ae).symm).trans
    (measure_mono fun _ hω n ↦ improvedInnerProductBound2_on_event hf hD run hα hω n)
end StrongConvexityBounds

section AdvancedInductionBound
variable {A B₁ B₂ B₃ r : ℝ} (hA : 0 < A) (hB₁ : 0 < B₁)
include hA hB₁
private lemma sqrt_kill {t l : ℝ} (hl : 0 < l) (h : ((2 * B₂ / (A * B₁)) * l ^ r) ^ 2 < t) :
    2 * B₂ * l ^ (1 + r) ≤ A * B₁ * √t * l := by
  have hAB : A * B₁ ≠ 0 := (mul_pos hA hB₁).ne'
  have : A * B₁ * (2 * B₂ / (A * B₁) * l ^ r) = 2 * B₂ * l ^ r := by field_simp
  rw [Real.rpow_add hl, Real.rpow_one]
  nlinarith [mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt h) (mul_pos hA hB₁)]
variable (hB₂ : 0 < B₂)
include hB₂
private lemma adv_ind_step {M₀ tn tn1 an : ℝ} {n : ℕ} (hB₃ : 0 ≤ B₃) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hM₀ : 0 ≤ M₀) (han : A ≤ an)
    (hrec : tn1 ≤ (1 - fwStepSize n / 2) * tn - an * √tn * B₁ * fwStepSize n +
      B₂ * (fwStepSize n) ^ (1 + r) + B₃ * fwStepSize n)
    (hor : tn ≤ ((2 * B₂ / (A * B₁)) * (fwStepSize n) ^ r) ^ 2 ∨
      (1 ≤ n ∧ (1 / 2 < r → (M₀ + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize n) ^ r ≤ B₂) ∧
        tn ≤ (M₀ + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize (n - 1)) ^ (2 * r) + 2 * B₃)) :
    tn1 ≤ (M₀ + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize n) ^ (2 * r) + 2 * B₃ := by
  set C := M₀ + 4 * (B₂ / (A * B₁)) ^ 2 + B₂; set l := fwStepSize n
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hl0 := fwStepSize_pos n; have hl1 := fwStepSize_le_one n
  by_cases hsmall : tn ≤ ((2 * B₂ / (A * B₁)) * l ^ r) ^ 2
  · have hsq : ((2 * B₂ / (A * B₁)) * l ^ r) ^ 2 = 4 * (B₂ / (A * B₁)) ^ 2 * l ^ (2 * r) := by
      rw [mul_pow, ← Real.rpow_natCast (l ^ r) 2, ← Real.rpow_mul hl0.le,
        show r * ((2 : ℕ) : ℝ) = 2 * r by push_cast; ring]; ring
    nlinarith [Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (by linarith [hr.2] : 2 * r ≤ 1 + r),
      sq_nonneg ((2 * B₂ / (A * B₁)) * l ^ r), mul_nonneg hM₀ (Real.rpow_nonneg hl0.le (2 * r)),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ an) (Real.sqrt_nonneg tn)) (mul_pos hB₁ hl0).le]
  · obtain ⟨hn, htail, hih⟩ := hor.resolve_left hsmall; push Not at hsmall
    have := sqrt_kill hA hB₁ hl0 hsmall
    have := mul_nonneg (Real.sqrt_nonneg tn) (mul_pos hB₁ hl0).le
    set q : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2); have hq0 : 0 < q := by positivity
    have h1ml : 1 - l / 2 = q := by
      rw [show l = fwStepSize n from rfl, fwStepSize_eq]; dsimp [q]; field_simp; ring
    have hprod : fwStepSize (n - 1) * q = l := by
      rw [show l = fwStepSize n from rfl, fwStepSize_eq, fwStepSize_eq, Nat.cast_sub hn]; push_cast
      rw [show (n : ℝ) - 1 + 2 = (n : ℝ) + 1 by ring]; dsimp [q]; field_simp
    by_cases hr_half : 1 / 2 < r
    · have hrat : (fwStepSize (n - 1)) ^ (2 * r) * (1 - l / 2) ≤
          l ^ (2 * r) + l ^ r * l ^ (1 + r) := by
        have heq : (fwStepSize (n - 1)) ^ (2 * r) * q = l ^ (2 * r) * q⁻¹ ^ (2 * r - 1) := by
          rw [← hprod, Real.mul_rpow (fwStepSize_pos _).le hq0.le, mul_assoc, Real.inv_rpow hq0.le,
            ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0, show 2 * r + -(2 * r - 1) = 1 by ring,
            Real.rpow_one]
        have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 * r - 1) (w₂ := 1 - (2 * r - 1))
          (p₁ := q⁻¹) (p₂ := 1) (by linarith) (by linarith [hr.2]) (inv_nonneg.mpr hq0.le)
          zero_le_one (by ring); rw [Real.one_rpow, mul_one] at hgm
        have hqi : q⁻¹ = 1 + 1 / ((n : ℝ) + 1) := by dsimp [q]; field_simp; ring
        have hfrac : (2 * r - 1) * (1 / ((n : ℝ) + 1)) ≤ l := by
          rw [show l = fwStepSize n from rfl, fwStepSize_eq, mul_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) n, hr.2]
        have hlin : (2 * r - 1) * q⁻¹ + (1 - (2 * r - 1)) * 1 ≤ 1 + l := by rw [hqi]; linarith
        rw [h1ml, heq, ← Real.rpow_add hl0, show r + (1 + r) = 2 * r + 1 by ring,
          Real.rpow_add hl0, Real.rpow_one, ← mul_one_add]
        exact mul_le_mul_of_nonneg_left (hgm.trans hlin) (Real.rpow_nonneg hl0.le _)
      nlinarith [mul_le_mul_of_nonneg_left hrat hC0,
        mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - l / 2),
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (htail hr_half))
          (Real.rpow_nonneg hl0.le (1 + r))]
    · have hrat : (fwStepSize (n - 1)) ^ (2 * r) * (1 - l / 2) ≤ l ^ (2 * r) := by
        rw [h1ml, ← hprod, Real.mul_rpow (fwStepSize_pos _).le hq0.le]
        have hqle : q ≤ q ^ (2 * r) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0
            ((div_le_one (by positivity)).mpr (by linarith)) (by linarith : 2 * r ≤ 1)
        exact mul_le_mul_of_nonneg_left hqle (Real.rpow_nonneg (fwStepSize_pos _).le _)
      nlinarith [mul_le_mul_of_nonneg_left hrat hC0,
        mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - l / 2),
        mul_nonneg hB₂.le (Real.rpow_nonneg hl0.le (1 + r))]
/-- Sharp repaired uniform form of `PRO:advancedInductionBound` with deterministic $N \ge m$. -/
theorem advancedInductionBound_uniform {M₀ : ℝ} (hB₃ : 0 ≤ B₃) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hM₀ : 0 ≤ M₀) (m : ℕ) :
    ∃ N : ℕ, m ≤ N ∧ ∀ (T Aseq : ℕ → ℝ), (∀ n, 0 ≤ T n) → T m ≤ M₀ →
      (∀ n, m ≤ n → A ≤ Aseq n) →
      (∀ n, m ≤ n → T (n + 1) ≤ (1 - fwStepSize n / 2) * T n -
        Aseq n * Real.sqrt (T n) * B₁ * fwStepSize n +
        B₂ * (fwStepSize n) ^ (1 + r) + B₃ * fwStepSize n) →
      ∀ n, N + 1 ≤ n →
        T n ≤ (M₀ + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize (n - 1)) ^ (2 * r) + 2 * B₃ := by
  set C := M₀ + 4 * (B₂ / (A * B₁)) ^ 2 + B₂
  obtain ⟨N₀, hmN₀, htail⟩ :
      ∃ N₀ : ℕ, m ≤ N₀ ∧ (1 / 2 < r → ∀ n, N₀ ≤ n → C * (fwStepSize n) ^ r ≤ B₂) := by
    by_cases hr_half : 1 / 2 < r
    · have ht0 : Tendsto (fun n : ℕ ↦ C * (fwStepSize n) ^ r) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_fwStepSize_rpow_zero (by linarith))
      obtain ⟨N', hN'⟩ := Filter.eventually_atTop.mp (ht0.eventually (gt_mem_nhds hB₂))
      exact ⟨max m N', le_max_left _ _, fun _ n hn ↦ (hN' n ((le_max_right _ _).trans hn)).le⟩
    · exact ⟨m, le_rfl, fun h ↦ (hr_half h).elim⟩
  set M_S : ℝ := ((m : ℝ) + 1) * M₀ + 2 * B₂ * (N₀ : ℝ); set R : ℝ := 2 * √M_S / (A * B₁) + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [show 0 ≤ 2 * √M_S / (A * B₁) by positivity]
  set D : ℕ := ⌈2 * R ^ 2 * ((N₀ : ℝ) + 2)⌉₊ + 1; set K : ℕ := N₀ + D
  refine ⟨K, hmN₀.trans (Nat.le_add_right N₀ D), fun T Aseq _ hTm hAseq hrec ↦ ?_⟩
  let S : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * (T k - 2 * B₃)
  have hfw1 (k : ℕ) : ((k : ℝ) + 2) * (1 - fwStepSize k / 2) = (k : ℝ) + 1 := by
    rw [fwStepSize_eq]; field_simp; ring
  have hfw2 (k : ℕ) : ((k : ℝ) + 2) * fwStepSize k = 2 := by rw [fwStepSize_eq]; field_simp
  have hSN₀ : S N₀ ≤ M_S := by
    have hind (j : ℕ) : S (m + j) ≤ S m + 2 * B₂ * (j : ℝ) := by
      induction j with
      | zero => simp
      | succ j ih =>
        set k := m + j; have hk : m ≤ k := Nat.le_add_right m j; have hl0 := fwStepSize_pos k
        have hpow : (fwStepSize k) ^ (1 + r) ≤ fwStepSize k := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hl0
            (fwStepSize_le_one k) (by linarith [hr.1] : (1 : ℝ) ≤ 1 + r)
        have hmul := mul_le_mul_of_nonneg_left (by
          nlinarith [hrec k hk, mul_nonneg (mul_nonneg (by linarith [hAseq k hk] : 0 ≤ Aseq k)
            (Real.sqrt_nonneg (T k))) (mul_pos hB₁ hl0).le] : T (k + 1) - 2 * B₃ ≤
            (1 - fwStepSize k / 2) * (T k - 2 * B₃) + B₂ * fwStepSize k)
          (by positivity : (0 : ℝ) ≤ k + 2)
        have : S (k + 1) ≤ S k + 2 * B₂ := by
          dsimp [S]; push_cast; linear_combination hmul + (T k - 2 * B₃) * hfw1 k + B₂ * hfw2 k
        rw [← Nat.add_assoc]; push_cast; linarith
    have h1 := hind (N₀ - m); rw [Nat.add_sub_of_le hmN₀] at h1; dsimp [S, M_S] at h1 ⊢
    nlinarith [show ((N₀ - m : ℕ) : ℝ) ≤ N₀ by exact_mod_cast Nat.sub_le N₀ m]
  obtain ⟨k0, hk0_ge, hk0_le, hk0_case⟩ : ∃ k, N₀ ≤ k ∧ k ≤ K ∧
      (T k ≤ 2 * B₃ ∨ T k ≤ ((2 * B₂ / (A * B₁)) * (fwStepSize k) ^ r) ^ 2) := by
    by_contra hno; push Not at hno
    have hpos (j : ℕ) (h1 : N₀ ≤ j) (h2 : j ≤ K) : 0 < S j :=
      mul_pos (by positivity) (sub_pos.mpr (hno j h1 h2).1)
    have htele (j : ℕ) : j ≤ D →
        √(S (N₀ + j)) ≤ √(S N₀) - (j : ℝ) * (A * B₁ / (2 * √((K : ℝ) + 1))) := by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj; set k := N₀ + j
        have hsk := hpos k (by omega) (by omega); have hsk1 := hpos (k + 1) (by omega) (by omega)
        have hS_dec : S (k + 1) ≤ S k - A * B₁ * √(T k - 2 * B₃) := by
          have := sqrt_kill hA hB₁ (fwStepSize_pos k) (hno k (by omega) (by omega)).2
          have := Real.sqrt_le_sqrt (by linarith : T k - 2 * B₃ ≤ T k)
          have := mul_nonneg (Real.sqrt_nonneg (T k)) (mul_pos hB₁ (fwStepSize_pos k)).le
          have hmul := mul_le_mul_of_nonneg_left
            (by nlinarith [hrec k (by omega), hAseq k (by omega),
                  mul_nonneg (mul_pos hA hB₁).le (fwStepSize_pos k).le] :
              T (k + 1) - 2 * B₃ ≤ (1 - fwStepSize k / 2) * (T k - 2 * B₃) -
                (1 / 2) * A * B₁ * √(T k - 2 * B₃) * fwStepSize k) (by positivity : (0 : ℝ) ≤ k + 2)
          dsimp [S]; push_cast; linear_combination hmul + (T k - 2 * B₃) * hfw1 k -
            (1 / 2) * A * B₁ * √(T k - 2 * B₃) * hfw2 k
        have : S k - S (k + 1) = (√(S k) - √(S (k + 1))) * (√(S k) + √(S (k + 1))) := by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hsk.le, Real.sq_sqrt hsk1.le]
        have := Real.sqrt_le_sqrt
          (by nlinarith [mul_pos hA hB₁, Real.sqrt_nonneg (T k - 2 * B₃)] : S (k + 1) ≤ S k)
        have hrt_step : A * B₁ / (2 * √((k : ℝ) + 1)) ≤ √(S k) - √(S (k + 1)) := by
          have : √((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have : A * B₁ / (2 * √((k : ℝ) + 1)) * (2 * √(S k)) = A * B₁ * √(T k - 2 * B₃) := by
            rw [show √(S k) = √((k : ℝ) + 1) * √(T k - 2 * B₃) from Real.sqrt_mul (by positivity) _]
            field_simp
          exact le_of_mul_le_mul_right (by nlinarith) (by positivity : 0 < 2 * √(S k))
        have : A * B₁ / (2 * √((K : ℝ) + 1)) ≤ A * B₁ / (2 * √((k : ℝ) + 1)) := by
          gcongr; exact_mod_cast (by omega : k ≤ K)
        have := ih (Nat.le_of_succ_le hj); rw [← Nat.add_assoc, Nat.cast_succ]; linarith
    have hD_ge : 2 * R ^ 2 * ((N₀ : ℝ) + 2) + 1 ≤ (D : ℝ) := by
      dsimp [D]; push_cast; linarith [Nat.le_ceil (2 * R ^ 2 * ((N₀ : ℝ) + 2))]
    have hD_gt : R * √((K : ℝ) + 1) < (D : ℝ) := by
      have hsq : R ^ 2 * ((K : ℝ) + 1) < (D : ℝ) ^ 2 := by
        have : 2 * R ^ 2 ≤ (D : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N₀, sq_nonneg R]
        rw [show (K : ℝ) = (N₀ : ℝ) + (D : ℝ) by dsimp [K]; push_cast; rfl]
        nlinarith [sq_nonneg R, hR1]
      simpa [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (by linarith : 0 ≤ R),
        Real.sqrt_sq (Nat.cast_nonneg D)] using Real.sqrt_lt_sqrt (by positivity) hsq
    have := mul_lt_mul_of_pos_right hD_gt (by positivity : 0 < A * B₁ / (2 * √((K : ℝ) + 1)))
    have : R * √((K : ℝ) + 1) * (A * B₁ / (2 * √((K : ℝ) + 1))) = √M_S + A * B₁ / 2 := by
      have : √((K : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have : A * B₁ ≠ 0 := (mul_pos hA hB₁).ne'; dsimp [R]; field_simp
    linarith [htele D le_rfl, Real.sqrt_le_sqrt hSN₀, Real.sqrt_nonneg (S K), mul_pos hA hB₁]
  have hbase : T (k0 + 1) ≤ C * (fwStepSize k0) ^ (2 * r) + 2 * B₃ := by
    rcases hk0_case with hle2 | hsmall
    · have hl0 := fwStepSize_pos k0; have hl1 := fwStepSize_le_one k0
      nlinarith [hrec k0 (hmN₀.trans hk0_ge),
        Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (by linarith [hr.2] : 2 * r ≤ 1 + r),
        mul_le_mul_of_nonneg_right (show B₂ ≤ C by
          dsimp [C]; linarith [show 0 ≤ 4 * (B₂ / (A * B₁)) ^ 2 by positivity])
          (Real.rpow_nonneg hl0.le (2 * r)),
        mul_nonneg (mul_nonneg (by linarith [hAseq k0 (hmN₀.trans hk0_ge)] : 0 ≤ Aseq k0)
          (Real.sqrt_nonneg (T k0))) (mul_pos hB₁ hl0).le]
    · exact adv_ind_step hA hB₁ hB₂ hB₃ hr hM₀ (hAseq k0 (hmN₀.trans hk0_ge))
        (hrec k0 (hmN₀.trans hk0_ge)) (Or.inl hsmall)
  have hall (n : ℕ) (hn' : k0 + 1 ≤ n) : T n ≤ C * (fwStepSize (n - 1)) ^ (2 * r) + 2 * B₃ := by
    induction n, hn' using Nat.le_induction with
    | base => simpa using hbase
    | succ j hj ih =>
      simpa using adv_ind_step hA hB₁ hB₂ hB₃ hr hM₀ (hAseq j (by omega)) (hrec j (by omega))
        (Or.inr ⟨by omega, fun hr' ↦ htail hr' j (by omega), ih⟩)
  exact fun n hn ↦ hall n (by omega)
/-- Repaired sharp `PRO:advancedInductionBound` with `M₀ = T m` and offset `2 * B₃`. -/
theorem advancedInductionBound {T Aseq : ℕ → ℝ} {m : ℕ} (hT : ∀ n, 0 ≤ T n) (hB₃ : 0 ≤ B₃)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hAseq : ∀ n, m ≤ n → A ≤ Aseq n)
    (hrec : ∀ n, m ≤ n → T (n + 1) ≤ (1 - fwStepSize n / 2) * T n -
      Aseq n * Real.sqrt (T n) * B₁ * fwStepSize n +
      B₂ * (fwStepSize n) ^ (1 + r) + B₃ * fwStepSize n) :
    ∃ N : ℕ, m ≤ N ∧ ∀ n, N + 1 ≤ n →
      T n ≤ (T m + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize (n - 1)) ^ (2 * r) + 2 * B₃ :=
  let ⟨N, hN, hb⟩ := advancedInductionBound_uniform hA hB₁ hB₂ hB₃ hr (hT m) m
  ⟨N, hN, hb T Aseq hT le_rfl hAseq hrec⟩
/-- Special case of `PRO:advancedInductionBound` for $m = 0$ and $2r \le 1$, where $N = 0$. -/
theorem advancedInductionBound_zero_le_half {T Aseq : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n) (hB₃ : 0 ≤ B₃)
    (hr0 : 0 ≤ r) (hr_half : 2 * r ≤ 1) (hAseq : ∀ n, A ≤ Aseq n)
    (hrec : ∀ n, T (n + 1) ≤ (1 - fwStepSize n / 2) * T n -
      Aseq n * Real.sqrt (T n) * B₁ * fwStepSize n +
      B₂ * (fwStepSize n) ^ (1 + r) + B₃ * fwStepSize n) :
    ∀ n, 1 ≤ n →
      T n ≤ (T 0 + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize (n - 1)) ^ (2 * r) + 2 * B₃ := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base =>
    have h0 := hrec 0; rw [fwStepSize_zero, Real.one_rpow, mul_one, mul_one] at h0
    simp only [Nat.sub_self, fwStepSize_zero, Real.one_rpow, mul_one]
    linarith [hT 0, show 0 ≤ 4 * (B₂ / (A * B₁)) ^ 2 by positivity,
      mul_nonneg (mul_nonneg (by linarith [hAseq 0] : 0 ≤ Aseq 0) (Real.sqrt_nonneg (T 0))) hB₁.le]
  | succ k hk ih =>
    simpa using adv_ind_step hA hB₁ hB₂ hB₃ ⟨hr0, by linarith⟩ (hT 0) (hAseq k) (hrec k)
      (Or.inr ⟨hk, fun h ↦ by linarith, ih⟩)
/-- Exact zero-bias corollary of `PRO:advancedInductionBound` ($B_3 = 0$). -/
theorem advancedInductionBound_B3_zero {T Aseq : ℕ → ℝ} {m : ℕ} (hT : ∀ n, 0 ≤ T n)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hAseq : ∀ n, m ≤ n → A ≤ Aseq n)
    (hrec : ∀ n, m ≤ n → T (n + 1) ≤ (1 - fwStepSize n / 2) * T n -
      Aseq n * Real.sqrt (T n) * B₁ * fwStepSize n + B₂ * (fwStepSize n) ^ (1 + r)) :
    ∃ N : ℕ, m ≤ N ∧ ∀ n, N + 1 ≤ n →
      T n ≤ (T m + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize (n - 1)) ^ (2 * r) :=
  let ⟨N, hN, hb⟩ := advancedInductionBound hA hB₁ hB₂ hT (B₃ := 0) le_rfl hr hAseq
    (fun n hn ↦ by simpa using hrec n hn)
  ⟨N, hN, fun n hn ↦ by simpa using hb n hn⟩
end AdvancedInductionBound

section AdvancedConvergence
/-- Strongly convex $D$ contains $\overline{B}(x^\star, \rho)$ up to the intrinsic frontier. -/
theorem closedBall_subset_of_isStronglyConvexSet_intrinsicInterior
    {D : ConvexBody H} {α : ℝ} (hα : IsStronglyConvexSet α (D : Set H))
    {xstar : H} (hxstar : xstar ∈ intrinsicInterior ℝ (D : Set H)) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ Metric.infDist xstar (intrinsicFrontier ℝ (D : Set H))) :
    Metric.closedBall xstar ρ ⊆ (D : Set H) := by
  have hxstarD : xstar ∈ (D : Set H) := intrinsicInterior_subset hxstar
  have hfr_ne : (intrinsicFrontier ℝ (D : Set H)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by rw [h, Metric.infDist_empty] at hρ_le; linarith
  obtain ⟨b, hbD, hbx⟩ : ∃ b ∈ (D : Set H), b ≠ xstar := by
    by_contra hall; push Not at hall
    rw [(Subset.antisymm (fun b hb ↦ hall b hb) (by simpa) : (D : Set H) = {xstar}),
      intrinsicFrontier_singleton] at hfr_ne; exact hfr_ne.ne_empty rfl
  have hint_ne : (interior (D : Set H)).Nonempty := by
    let m : H := (1 / 2 : ℝ) • b + (1 - 1 / 2 : ℝ) • xstar
    let r : ℝ := (1 / 2) * (1 - 1 / 2) * (α / 2) * ‖b - xstar‖ ^ 2
    have hr_pos : 0 < r := by
      have := (isStronglyConvexSet_iff.mp hα).1; have := norm_pos_iff.mpr (sub_ne_zero.mpr hbx)
      dsimp [r]; positivity
    have hmD : m ∈ (D : Set H) := D.convex hbD hxstarD (by norm_num) (by norm_num) (by norm_num)
    refine ⟨m, mem_interior.mpr ⟨Metric.ball m r, fun w hw ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩⟩
    by_cases hwm : w = m
    · exact hwm ▸ hmD
    · have hw_ne : w - m ≠ 0 := sub_ne_zero.mpr hwm
      have hw_lt : ‖w - m‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      let z : H := ‖w - m‖⁻¹ • (w - m); let t : ℝ := ‖w - m‖ / r
      have hcomb : (1 - t) • m + t • (m + r • z) = w := by
        rw [smul_add t, smul_smul t, div_mul_cancel₀ _ hr_pos.ne']; dsimp [z]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]; module
      rw [← hcomb]; exact D.convex hmD ((isStronglyConvexSet_iff.mp hα).2 b hbD xstar hxstarD
        (1 / 2) ⟨by norm_num, by norm_num⟩ z (norm_inv_smul hw_ne))
        (sub_nonneg.mpr ((div_le_one hr_pos).mpr hw_lt.le))
        (by dsimp [t]; positivity) (sub_add_cancel 1 t)
  have hspan : affineSpan ℝ (D : Set H) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hint_ne.mono (interior_mono (subset_convexHull ℝ _)))
  have hρ_fr : ρ ≤ Metric.infDist xstar (frontier (D : Set H)) :=
    hρ_le.trans (Metric.infDist_le_infDist_of_subset (fun x hx ↦ by
      let e : (affineSpan ℝ (D : Set H)) ≃ₜ H :=
        ⟨⟨Subtype.val, fun y ↦ ⟨y, hspan.symm ▸ AffineSubspace.mem_top ℝ H y⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_subtype_val, continuous_id.subtype_mk _⟩
      exact mem_intrinsicFrontier.mpr ⟨e.symm x, by
        change e.symm x ∈ frontier (e ⁻¹' (D : Set H)); rw [← e.preimage_frontier]; exact hx, rfl⟩)
      (hfr_ne.mono intrinsicFrontier_subset_frontier))
  rw [← closure_ball xstar hρ_pos.ne']
  refine closure_minimal (fun w hw ↦ by_contra fun hwD ↦ ?_) D.isClosed
  have hnf (z : H) (hz : z ∈ Metric.ball xstar ρ) (hfr : z ∈ frontier (D : Set H)) : False := by
    linarith [Metric.infDist_le_dist_of_mem (x := xstar) hfr,
      dist_comm xstar z ▸ Metric.mem_ball.mp hz]
  obtain ⟨z, _, hzint, hznD⟩ := (convex_ball xstar ρ).isPreconnected (interior (D : Set H))
    (D : Set H)ᶜ isOpen_interior D.isClosed.isOpen_compl
    (fun z hz ↦ (Classical.em (z ∈ (D : Set H))).imp
      (fun h ↦ by_contra fun hni ↦ hnf z hz (D.isClosed.frontier_eq ▸ ⟨h, hni⟩)) id)
    ⟨xstar, Metric.mem_ball_self hρ_pos, by_contra fun hni ↦
      hnf xstar (Metric.mem_ball_self hρ_pos) (D.isClosed.frontier_eq ▸ ⟨hxstarD, hni⟩)⟩
    ⟨w, hw, hwD⟩
  exact hznD (interior_subset hzint)
/-- Inner Hausdorff ball-shrinkage: $\overline{B}(x^\star,\rho-\varepsilon)\subseteq K$. -/
theorem closedBall_sub_subset_of_hausdorffDist {K D : ConvexBody H}
    {xstar : H} {ρ ε : ℝ} (hball : Metric.closedBall xstar ρ ⊆ (D : Set H))
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ ρ) (hdist : dist K D ≤ ε) :
    Metric.closedBall xstar (ρ - ε) ⊆ (K : Set H) := fun t ht ↦ by_contra fun htK ↦ by
  obtain ⟨y, hyK, hty⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty t
  have hty_ne : t - y ≠ 0 := sub_ne_zero.mpr fun h ↦ htK (h ▸ hyK)
  let u := ‖t - y‖⁻¹ • (t - y); have hu : ‖u‖ = 1 := norm_inv_smul hty_ne; let p := xstar + ρ • u
  have hpD : p ∈ (D : Set H) := hball (by
    rw [Metric.mem_closedBall, dist_eq_norm, show p - xstar = ρ • u by dsimp [p]; abel,
      norm_smul, Real.norm_of_nonneg (hε_nn.trans hε_le), hu, mul_one])
  have hinf_ge : ε + ‖t - y‖ ≤ Metric.infDist p (K : Set H) :=
    (Metric.le_infDist K.nonempty).mpr fun k hkK ↦ by
      have : ⟪t - y, u⟫ = ‖t - y‖ := by
        dsimp [u]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
      have : ⟪k - y, u⟫ ≤ 0 := by
        dsimp [u]; rw [real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (inner_sub_le_zero_of_infDist_eq_dist K.convex hyK hty hkK)
      have : ⟪t - xstar, u⟫ ≤ ρ - ε := (real_inner_le_norm _ _).trans (by
        rw [hu, mul_one]; simpa [Metric.mem_closedBall, dist_eq_norm] using ht)
      have : ⟪p - k, u⟫ = ρ - ⟪t - xstar, u⟫ + ⟪t - y, u⟫ - ⟪k - y, u⟫ := by
        rw [show p - k = ρ • u - (t - xstar) + (t - y) - (k - y) by dsimp [p]; abel,
          inner_sub_left, inner_add_left, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu]; ring
      have : ⟪p - k, u⟫ ≤ dist p k := by
        rw [dist_eq_norm]; simpa [hu] using real_inner_le_norm (p - k) u
      linarith
  have : Metric.infDist p (K : Set H) ≤ dist K D := by
    rw [← hausdorffDist_convexBody_eq_dist, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hpD ConvexBody.hausdorffEDist_ne_top
  linarith [norm_pos_iff.mpr hty_ne]
/-- Event $\{\exists n \ge 1,\ \nabla f(\mathbf{X}_n) = 0\}$ (`EQ:piEvent`). -/
def eventGradZero (gradF : H → H) (Xproc : ℕ → Ω → H) : Set Ω :=
  {ω : Ω | ∃ n : ℕ, 1 ≤ n ∧ gradF (Xproc n ω) = 0}
omit [InnerProductSpace ℝ H] in
/-- Definitional unfolding of `eventGradZero`. -/
theorem eventGradZero_def (gradF : H → H) (Xproc : ℕ → Ω → H) :
    eventGradZero gradF Xproc = {ω : Ω | ∃ n : ℕ, 1 ≤ n ∧ gradF (Xproc n ω) = 0} := by rfl
omit [InnerProductSpace ℝ H] in
/-- Membership characterization for `eventGradZero`. -/
@[simp] theorem mem_eventGradZero_iff {gradF : H → H} {Xproc : ℕ → Ω → H} {ω : Ω} :
    ω ∈ eventGradZero gradF Xproc ↔ ∃ n : ℕ, 1 ≤ n ∧ gradF (Xproc n ω) = 0 := by rfl
/-- LMO descent and lower step-length bound (`EQ:lowerDistanceBound`, `EQ:lowerConstantBound`). -/
theorem lmo_step_bound_of_closedBall_subset {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {D D' : ConvexBody H} (hD : (D : Set H) ⊆ domF)
    {xstar x s : H} (hxstar : xstar ∈ D) (hopt : f xstar = optVal f D) (hx : x ∈ D)
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall xstar r ⊆ (D' : Set H))
    (hgrad_ne : gradF x ≠ 0) (hs : ∀ t ∈ D', ⟪s, gradF x⟫ ≤ ⟪t, gradF x⟫) :
    ⟪s - x, gradF x⟫ ≤ -(f x - optVal f D) - r * ‖gradF x‖ ∧ r ≤ ‖s - x‖ := by
  have hgpos : 0 < ‖gradF x‖ := norm_pos_iff.mpr hgrad_ne
  let t : H := xstar - (r / ‖gradF x‖) • gradF x
  have htD' : t ∈ D' := hball (by
    rw [Metric.mem_closedBall, dist_eq_norm, show t - xstar = -((r / ‖gradF x‖) • gradF x) by
      dsimp [t]; module, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hgpos.ne'])
  have hdesc : ⟪s - x, gradF x⟫ ≤ -(f x - optVal f D) - r * ‖gradF x‖ := by
    have : ⟪s - x, gradF x⟫ ≤ ⟪xstar - x, gradF x⟫ - r * ‖gradF x‖ := by
      have := hs t htD'; rw [inner_sub_left]
      have : ⟪t - x, gradF x⟫ = ⟪xstar - x, gradF x⟫ - r * ‖gradF x‖ := by
        rw [show t - x = (xstar - x) - (r / ‖gradF x‖) • gradF x by dsimp [t]; abel, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq,
          show r / ‖gradF x‖ * ‖gradF x‖ ^ 2 = r * ‖gradF x‖ by field_simp]
      rw [inner_sub_left] at this; linarith
    linarith [hf.firstOrder_convex hD hx hxstar]
  refine ⟨hdesc, le_of_mul_le_mul_right ?_ hgpos⟩
  have : -⟪s - x, gradF x⟫ ≤ ‖s - x‖ * ‖gradF x‖ := by
    rw [← inner_neg_left, neg_sub, norm_sub_rev s x]; exact real_inner_le_norm _ _
  linarith [optVal_le_of_mem (hf.continuousOn_val.mono hD) hx]
/-- `THM:advancedConvergence`: accelerated $O(\lambda_{n-1}^{2r_1})$ convergence. -/
theorem advancedConvergence [SeparableSpace H] [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {X0 : Ω → H} (hD_dom : (D : Set H) ⊆ domF)
    {μ α : ℝ} (hμ : IsStronglyConvexFunOn μ (D : Set H) f gradF)
    (hα : IsStronglyConvexSet α (D : Set H))
    {xstar : H} (hxstar_mem : xstar ∈ D) (hxstar_opt : f xstar = optVal f D)
    (hxstar_relint : xstar ∈ intrinsicInterior ℝ (D : Set H))
    {β₁ r₁ η₁ c₁ δ : ℝ} (hη₁_lt : 3 * η₁ < Metric.infDist xstar (intrinsicFrontier ℝ (D : Set H)))
    (hD_meas : ∀ n, Measurable (Dproc n)) (hDRate : AssumpDomainRate P Dproc D β₁ r₁ η₁ c₁)
    (hInner : AssumpInnerDomain P Dproc D δ) (hCurv : unifCurvConst f gradF D < ⊤)
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (D : Set H))
    (run : KnownObjFWRun Dproc D (fun _ ↦ D) domF gradF X0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ B ≥ 0,
      ENNReal.ofReal (1 - (β₁ + δ + (P (eventGradZero gradF run.Xproc)).toReal)) ≤
        P {ω : Ω | ∀ n : ℕ, N ≤ n →
          0 ≤ f (run.Xproc n ω) - optVal f D ∧
          f (run.Xproc n ω) - optVal f D ≤
            B * (fwStepSize (n - 1)) ^ (2 * r₁) + (3 / 2) * η₁ * lipschitzBound gradF D} := by
  obtain ⟨_, hr₁, hη₁, hc₁, hPD⟩ := assumpDomainRate_iff.mp hDRate
  set ρ := Metric.infDist xstar (intrinsicFrontier ℝ (D : Set H))
  have hρ_pos : 0 < ρ := by linarith
  have hball_D := closedBall_subset_of_isStronglyConvexSet_intrinsicInterior hα hxstar_relint
    hρ_pos le_rfl
  have ht0 : Tendsto (fun n : ℕ ↦ c₁ * (fwStepSize n) ^ r₁) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_fwStepSize_rpow_zero hr₁.1)
  obtain ⟨N₀', hN₀'⟩ := Filter.eventually_atTop.mp
    (ht0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ρ / 6)))
  let N₀ := max 1 N₀'; set Cf := (unifCurvConst f gradF D).toReal
  have hCf_eq := ereal_coe_toReal (unifCurvConst_nonneg f gradF D) hCurv.ne
  have hCf_nn : 0 ≤ Cf := EReal.coe_le_coe_iff.mp (hCf_eq ▸ unifCurvConst_nonneg f gradF D)
  set B₁ := (ρ / 2) * √(μ / 2); set B₂ := Cf / 2 + 1
  set M₀ := lipschitzBound gradF D * Metric.diam (D : Set H)
  have hB₁_pos : 0 < B₁ := mul_pos (half_pos hρ_pos)
    (Real.sqrt_pos.mpr (half_pos (isStronglyConvexFunOn_iff.mp hμ).1))
  have hB₂_pos : 0 < B₂ := by dsimp [B₂]; linarith
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (lipschitzBound_nonneg gradF D) Metric.diam_nonneg
  obtain ⟨N', _, hUnif⟩ := advancedInductionBound_uniform (A := 1) (B₁ := B₁) (B₂ := B₂) (B₃ := 0)
    (r := r₁) (M₀ := M₀) zero_lt_one hB₁_pos hB₂_pos le_rfl ⟨hr₁.1.le, hr₁.2⟩ hM₀_nn N₀
  refine ⟨N' + 1, Nat.succ_le_succ (Nat.zero_le N'), M₀ + 4 * (B₂ / (1 * B₁)) ^ 2 + B₂,
    by positivity, ?_⟩
  have hPcompl : ENNReal.ofReal (1 - (P (eventGradZero gradF run.Xproc)).toReal) ≤
      P (eventGradZero gradF run.Xproc)ᶜ := by
    set S := eventGradZero gradF run.Xproc; have hfin := measure_ne_top P S
    have hsum : ENNReal.ofReal (P S).toReal + ENNReal.ofReal (1 - (P S).toReal) = 1 := by
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))),
        add_sub_cancel, ENNReal.ofReal_one]
    rw [ENNReal.ofReal_toReal hfin] at hsum
    exact (ENNReal.add_le_add_iff_left hfin).mp (hsum.trans_le
      (by rw [← measure_univ (μ := P), ← Set.union_compl_self S]; exact measure_union_le S Sᶜ))
  refine ((prob_inter_three_ge (measurableSet_eventDomainRate hD_meas D c₁ r₁ η₁)
    (measurableSet_eventInnerContainment (fun n ↦ hD_meas (n + 1)) D) hPD
    (assumpInnerDomain_iff.mp hInner).2 hPcompl).trans_eq
    (measure_inter_ae (B := {ω | X0 ω ∈ (D : Set H)}) hX0_ae).symm).trans
    (measure_mono fun ω ⟨⟨⟨hωM, hωI⟩, hωG⟩, hωX0⟩ ↦ ?_)
  have hωN0 := mem_eventN0_inner hD_dom ⟨hωI, hωX0⟩
  have hT_nn (n : ℕ) : 0 ≤ f (run.Xproc n ω) - optVal f D :=
    sub_nonneg.mpr (optVal_le_of_mem (hf.continuousOn_val.mono hD_dom) (run.X_mem_Eproc n ω hωN0))
  have hT_N0 : f (run.Xproc N₀ ω) - optVal f D ≤ M₀ := by
    rw [← hxstar_opt]; exact ((abs_le.mp (abs_sub_le_lipschitzBound hf hD_dom hxstar_mem
      (run.X_mem_Eproc N₀ ω hωN0))).2).trans (mul_le_mul_of_nonneg_left (by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem D.isCompact.isBounded
          (run.X_mem_Eproc N₀ ω hωN0) hxstar_mem) (lipschitzBound_nonneg gradF D))
  have hbd := hUnif (fun n ↦ f (run.Xproc n ω) - optVal f D) (fun _ ↦ 1) hT_nn hT_N0
    (fun _ _ ↦ le_rfl) fun n hn ↦ by
      have hn1 : 1 ≤ n := (le_max_left 1 N₀').trans hn; have hl0 := fwStepSize_pos n
      have hball_n : Metric.closedBall xstar (ρ / 2) ⊆ (Dproc (n + 1) ω : Set H) := by
        simpa [show ρ - ρ / 2 = ρ / 2 by ring] using closedBall_sub_subset_of_hausdorffDist hball_D
          (half_pos hρ_pos).le (by linarith) (by
            linarith [mem_eventDomainRate_iff.mp hωM n hn1, hN₀' n ((le_max_right 1 N₀').trans hn)])
      have hdesc := (lmo_step_bound_of_closedBall_subset hf hD_dom hxstar_mem hxstar_opt
        (run.X_mem_Eproc n ω hωN0) (half_pos hρ_pos) hball_n
        (fun h0 ↦ hωG (mem_eventGradZero_iff.mpr ⟨n, hn1, h0⟩)) (run.S_optim n ω hωN0)).1
      have hgrad_lb : √(μ / 2) * √(f (run.Xproc n ω) - optVal f D) ≤ ‖gradF (run.Xproc n ω)‖ := by
        rw [← Real.sqrt_mul (by linarith [(isStronglyConvexFunOn_iff.mp hμ).1])]
        exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
          improvedInnerProductBound1_pointwise hf hD_dom hμ (run.X_mem_Eproc n ω hωN0)⟩
      have hcurv := curv_quad_bound_of_le (le_of_eq hCf_eq) (run.X_mem_Eproc n ω hωN0)
        (run.S_mem_Eproc n hωN0) hl0.le (fwStepSize_le_one n); rw [← run.X_succ n ω] at hcurv
      have hpow : (fwStepSize n) ^ 2 ≤ (fwStepSize n) ^ (1 + r₁) := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge hl0 (fwStepSize_le_one n) (by linarith [hr₁.2])
      have := mul_le_mul_of_nonneg_left (by dsimp [B₁]; nlinarith :
        ⟪run.Sproc (n + 1) ω - run.Xproc n ω, gradF (run.Xproc n ω)⟫ ≤
          -(f (run.Xproc n ω) - optVal f D) - B₁ * √(f (run.Xproc n ω) - optVal f D)) hl0.le
      dsimp [B₂]; nlinarith [hT_nn n, Real.rpow_nonneg hl0.le (1 + r₁)]
  exact fun n hn ↦ ⟨hT_nn n, by nlinarith [hbd n hn, lipschitzBound_nonneg gradF D]⟩
end AdvancedConvergence
end Papers.arxiv_2606_03383
