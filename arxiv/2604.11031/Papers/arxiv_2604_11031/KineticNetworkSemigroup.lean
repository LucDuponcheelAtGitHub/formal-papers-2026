module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkAppendix
public import Papers.arxiv_2604_11031.CoupledSemigroup
public import Papers.arxiv_2604_11031.PositiveAdmissibility
public import Papers.arxiv_2604_11031.AdmissibilityISS

import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain

/-!
# Kinetic Transport Networks: $L^1$-Admissibility Criterion and Uncoupled Resolvent

This module establishes the general resolvent-bound Weiss $L^1$-admissibility criterion and
constructs the explicit uncoupled Volterra resolvents for infinite kinetic transport networks
under standard Lean axioms for `Papers/arxiv_2604_11031`:

1. **General $L^1$-admissibility from uniform $\|\lambda R(\lambda, A_{-1}) B\|$ bounds**:
   `norm_of_embed_eq_inputMap_le`, `isLpAdmissible_one_of_resolvent_mul_le`, and
   `norm_liftedInputMap_le_of_resolvent_mul_le` on arbitrary Banach spaces without cone lower
   bounds.
2. **Uncoupled kinetic network operator $A_0 = \tilde{A}|_{\ker G}$**:
   `uncoupledEdgeResolventCLM`, `uncoupledHistoryResolventCLM`, `uncoupledNetworkResolventCLM`,
   positivity (`uncoupledNetworkResolventCLM_nonneg`), exact resolvent characterization
   `isResolventAt_uncoupledNetworkOp` / `resolvent_uncoupledNetworkOp` for every
   $\lambda \in \mathbb{R}$, and `spectralBound_uncoupledNetworkOp` ($s(A_0) = -\infty$).

## Main declarations

* `Papers.arxiv_2604_11031.norm_of_embed_eq_inputMap_le`
* `Papers.arxiv_2604_11031.isLpAdmissible_one_of_resolvent_mul_le`
* `Papers.arxiv_2604_11031.norm_liftedInputMap_le_of_resolvent_mul_le`
* `Papers.arxiv_2604_11031.uncoupledEdgeResolventCLM`
* `Papers.arxiv_2604_11031.uncoupledHistoryResolventCLM`
* `Papers.arxiv_2604_11031.uncoupledNetworkResolventCLM`
* `Papers.arxiv_2604_11031.isResolventAt_uncoupledNetworkOp`
* `Papers.arxiv_2604_11031.resolvent_uncoupledNetworkOp`
* `Papers.arxiv_2604_11031.spectralBound_uncoupledNetworkOp`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 and Appendix A
  (Volterra resolvent formulas and $s(A) = -\infty$).
* Because `counterexample_appendix_resolvent_lower_bound` (`KineticNetworkAppendix.lean`) refutes
  the uniform cone resolvent lower bound `(A.2)` on $X^{\mathsf{e}} \times X^o$, Section 1 provides
  `isLpAdmissible_one_of_resolvent_mul_le` from uniform $O(1 / \lambda)$ bounds on
  $R(\lambda, \mathcal{A}_{-1}) B_{\mathcal{A}}$ without cone lower bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11031

/-! ### 1. General $L^1$-Admissibility from Uniform $\|\lambda R(\lambda, A_{-1}) B\|$ Bounds -/

private lemma tendsto_smul_gen_resolvent_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (T : StronglyContinuousSemigroup X) (x : X) :
    Tendsto (fun lam : ℝ ↦ lam • T.generator.resolvent lam x) atTop (𝓝 x) := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  refine (T.tendsto_smul_resolventFun_apply hb x).congr' ?_
  filter_upwards [eventually_gt_atTop ω] with lam hlam
  rw [T.generator_resolvent_eq hb hlam, T.resolventFun_of_lt hb hlam]

/-- Quantitative exponential-convolution estimate on any $x \in X$ lifting `inputMap T B t v`
under a uniform $O(1 / \lambda)$ bound on $R(\lambda, A_{-1}) B$. -/
theorem norm_of_embed_eq_inputMap_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    {ω M lam₁ K_B : ℝ} (hb : T.HasGrowthBound ω M)
    (hres_ub : ∀ lam : ℝ, lam₁ ≤ lam → 0 < lam → ∃ hlam : lam ∈ T.generator.resolventSet,
      ‖(ExtrapolationSpace.resolventEquiv T lam hlam).toContinuousLinearMap.comp B‖ ≤ K_B / lam)
    {t : ℝ} {v : ℝ → Y} (hv : IntegrableOn v (Set.Ioc 0 t) volume)
    {x : X} (hx : ExtrapolationSpace.embed T x = inputMap T B t v) :
    ‖x‖ ≤ (M * K_B) * ∫ s in Set.Ioc 0 t, Real.exp (ω * (t - s)) * ‖v s‖ := by
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  have hexp_int : IntegrableOn (fun s ↦ Real.exp (ω * (t - s)) * ‖v s‖) (Set.Ioc 0 t) volume := by
    refine (hv.norm.const_mul (Real.exp (|ω| * |t|))).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hv.aestronglyMeasurable.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc ω * (t - s) ≤ |ω * (t - s)| := le_abs_self _
      _ = |ω| * (t - s) := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      _ ≤ |ω| * |t| := mul_le_mul_of_nonneg_left
          ((by linarith [hs.1] : t - s ≤ t).trans (le_abs_self t)) (abs_nonneg _)
  have hbound_lam : ∀ᶠ lam : ℝ in atTop,
      ‖lam • T.generator.resolvent lam x‖ ≤
        (M * K_B) * ∫ s in Set.Ioc 0 t, Real.exp (ω * (t - s)) * ‖v s‖ := by
    filter_upwards [eventually_gt_atTop (max ω (max lam₁ 0))] with lam hlam_gt
    have hlam₁ : lam₁ ≤ lam := ((le_max_left _ _).trans (le_max_right _ _)).trans hlam_gt.le
    have hlam_pos : 0 < lam := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlam_gt
    obtain ⟨hlam, hRB_le⟩ := hres_ub lam hlam₁ hlam_pos
    let RB : Y →L[ℝ] X :=
      (ExtrapolationSpace.resolventEquiv T lam hlam).toContinuousLinearMap.comp B
    have hres_eq : T.generator.resolvent lam x =
        ∫ s in Set.Ioc 0 t, T.realOperator (t - s) (RB (v s)) := by
      calc T.generator.resolvent lam x
          = ExtrapolationSpace.resolventEquiv T lam hlam (ExtrapolationSpace.embed T x) :=
            (ExtrapolationSpace.resolventEquiv_embed T lam hlam x).symm
        _ = ExtrapolationSpace.resolventEquiv T lam hlam (inputMap T B t v) := by rw [hx]
        _ = ∫ s in Set.Ioc 0 t, T.realOperator (t - s) (RB (v s)) :=
            resolventEquiv_inputMap T B lam hlam t v
    rw [hres_eq, ← integral_smul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hexp_int.integrable.const_mul (M * K_B)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    calc lam * ‖T.realOperator (t - s) (RB (v s))‖
        ≤ lam * ((M * Real.exp (ω * (t - s))) * ((K_B / lam) * ‖v s‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
          calc ‖T.realOperator (t - s) (RB (v s))‖
              ≤ ‖T.realOperator (t - s)‖ * ‖RB (v s)‖ := (T.realOperator (t - s)).le_opNorm _
            _ ≤ (M * Real.exp (ω * (t - s))) * (‖RB‖ * ‖v s‖) :=
                mul_le_mul (hb.bound (t - s) (sub_nonneg.mpr hs.2)) (RB.le_opNorm _)
                  (norm_nonneg _) (mul_nonneg hM_nn (Real.exp_nonneg _))
            _ ≤ (M * Real.exp (ω * (t - s))) * ((K_B / lam) * ‖v s‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRB_le (norm_nonneg _))
                  (mul_nonneg hM_nn (Real.exp_nonneg _))
      _ = (M * K_B) * (Real.exp (ω * (t - s)) * ‖v s‖) := by field_simp [hlam_pos.ne']
  exact le_of_tendsto ((continuous_norm.tendsto x).comp (tendsto_smul_gen_resolvent_apply T x))
    hbound_lam

private lemma lift_of_approx_L1 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) {v : ℝ → Y} (hv : MemLpLoc 1 v)
    (hnorm : ∀ {ψ : ℝ → Y} {z : X}, IntegrableOn ψ (Set.Ioc 0 t) volume →
      ExtrapolationSpace.embed T z = inputMap T B t ψ → ‖z‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖ψ s‖)
    {φ : ℕ → ℝ → Y} (hφ : ∀ n, MemLpLoc 1 (φ n))
    (hx : ∀ n, ∃ x : X, ExtrapolationSpace.embed T x = inputMap T B t (φ n))
    (htend : Tendsto (fun n ↦ ∫ s in Set.Ioc 0 t, ‖v s - φ n s‖) atTop (𝓝 0)) :
    ∃ x : X, ExtrapolationSpace.embed T x = inputMap T B t v := by
  choose x_n hx_emb using hx
  have hx_cauchy : CauchySeq x_n := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / (2 * (C + 1))) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_emb : ExtrapolationSpace.embed T (x_n m - x_n n) = inputMap T B t (φ m - φ n) := by
      rw [map_sub, hx_emb m, hx_emb n]
      have hadd := inputMap_add T B t ((hφ m).sub (hφ n)) (hφ n)
      rw [sub_add_cancel] at hadd; rw [hadd]; abel
    have hdiff_le := hnorm (((hφ m).integrableOn_Ioc t).sub ((hφ n).integrableOn_Ioc t)) hm_emb
    have hvm := (hv.integrableOn_Ioc t).sub ((hφ m).integrableOn_Ioc t)
    have hvn := (hv.integrableOn_Ioc t).sub ((hφ n).integrableOn_Ioc t)
    have hmn := ((hφ m).integrableOn_Ioc t).sub ((hφ n).integrableOn_Ioc t)
    have htri : ∫ s in Set.Ioc 0 t, ‖(φ m - φ n) s‖ ≤
        (∫ s in Set.Ioc 0 t, ‖v s - φ n s‖) + ∫ s in Set.Ioc 0 t, ‖v s - φ m s‖ :=
      (setIntegral_mono_on hmn.integrable.norm (hvn.integrable.norm.add hvm.integrable.norm)
        measurableSet_Ioc fun s _ ↦ by
          rw [Pi.sub_apply, show φ m s - φ n s = (v s - φ n s) - (v s - φ m s) by abel]
          exact norm_sub_le _ _).trans_eq (integral_add hvn.integrable.norm hvm.integrable.norm)
    have hnn_m : 0 ≤ ∫ s in Set.Ioc 0 t, ‖v s - φ m s‖ :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    have hnn_n : 0 ≤ ∫ s in Set.Ioc 0 t, ‖v s - φ n s‖ :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    have hm_lt := hN m hm; have hn_lt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_m] at hm_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_n] at hn_lt
    have hsum_lt : (∫ s in Set.Ioc 0 t, ‖v s - φ n s‖) + ∫ s in Set.Ioc 0 t, ‖v s - φ m s‖ <
        ε / (C + 1) := by
      have : ε / (2 * (C + 1)) + ε / (2 * (C + 1)) = ε / (C + 1) := by field_simp [hC1.ne']; ring
      linarith
    rw [dist_eq_norm]
    calc ‖x_n m - x_n n‖
        ≤ C * ((∫ s in Set.Ioc 0 t, ‖v s - φ n s‖) + ∫ s in Set.Ioc 0 t, ‖v s - φ m s‖) :=
          hdiff_le.trans (mul_le_mul_of_nonneg_left htri hC)
      _ ≤ (C + 1) * ((∫ s in Set.Ioc 0 t, ‖v s - φ n s‖) + ∫ s in Set.Ioc 0 t, ‖v s - φ m s‖) :=
          by nlinarith [hnn_m, hnn_n]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hsum_lt hC1
      _ = ε := mul_div_cancel₀ _ hC1.ne'
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  refine ⟨x, ?_⟩
  have h1 : Tendsto (fun n ↦ inputMap T B t (φ n)) atTop (𝓝 (ExtrapolationSpace.embed T x)) := by
    have h1_raw := ((ExtrapolationSpace.embed T).continuous.tendsto x).comp hx_lim
    simpa only [Function.comp_def, ← hx_emb] using h1_raw
  let w_n : ℕ → Lp Y 1 posRayMeasure := fun n ↦ truncateToPosRayLp (hφ n) t
  let w : Lp Y 1 posRayMeasure := truncateToPosRayLp hv t
  have hw_lim : Tendsto w_n atTop (𝓝 w) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff_ae : ((w - w_n n : Lp Y 1 posRayMeasure) : ℝ → Y) =ᵐ[posRayMeasure]
        (Set.Ioc 0 t).indicator (fun s ↦ v s - φ n s) := by
      filter_upwards [Lp.coeFn_sub w (w_n n), coeFn_truncateToPosRayLp_of_pos hv ht,
        coeFn_truncateToPosRayLp_of_pos (hφ n) ht] with s hs h1' h2'
      rw [hs, Pi.sub_apply, h1', h2']; by_cases hmem : s ∈ Set.Ioc 0 t <;> simp [hmem]
    have h_int1 : Integrable (fun s ↦ v s - φ n s) (intervalMeasure t) :=
      memLp_one_iff_integrable.mp
        ((hv.memLp_intervalMeasure t).sub ((hφ n).memLp_intervalMeasure t))
    have hdist : dist (w_n n) w = ∫ s in Set.Ioc 0 t, ‖v s - φ n s‖ := by
      rw [dist_comm, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff_ae,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
        ← intervalMeasure_eq_posRayMeasure_restrict,
        eLpNorm_one_eq_lintegral_eNorm h_int1.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm h_int1, intervalMeasure_def,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [hdist]
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)] using hN n hn
  have hcont := ((inputMapCLM T B 1 t).continuous.tendsto w).comp hw_lim
  have heq_lhs : (fun n ↦ inputMapCLM T B 1 t (w_n n)) = fun n ↦ inputMap T B t (φ n) :=
    funext fun n ↦ (inputMapCLM_apply T B 1 t (w_n n)).trans (inputMap_truncateToPosRayLp T B _ t)
  have heq_rhs : inputMapCLM T B 1 t w = inputMap T B t v :=
    (inputMapCLM_apply T B 1 t w).trans (inputMap_truncateToPosRayLp T B _ t)
  change Tendsto (fun n ↦ inputMapCLM T B 1 t (w_n n)) atTop (𝓝 (inputMapCLM T B 1 t w)) at hcont
  rw [heq_lhs, heq_rhs] at hcont
  exact tendsto_nhds_unique h1 hcont

/-- Weiss $L^1$-admissibility of $(T, B)$ on any Banach space $X$ from a uniform $O(1 / \lambda)$
bound on $R(\lambda, A_{-1}) B$. -/
theorem isLpAdmissible_one_of_resolvent_mul_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    {lam₁ K_B : ℝ} (hKB : 0 ≤ K_B)
    (hres_ub : ∀ lam : ℝ, lam₁ ≤ lam → 0 < lam → ∃ hlam : lam ∈ T.generator.resolventSet,
      ‖(ExtrapolationSpace.resolventEquiv T lam hlam).toContinuousLinearMap.comp B‖ ≤ K_B / lam) :
    IsLpAdmissible T B 1 := by
  intro t ht v
  have hweak : (intervalMeasure t).WeaklyRegular := by rw [intervalMeasure_def]; infer_instance
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  let C : ℝ := M * Real.exp (max ω 0 * t) * K_B
  have hC_nn : 0 ≤ C := by positivity
  have hnorm_C : ∀ {ψ : ℝ → Y} {z : X}, IntegrableOn ψ (Set.Ioc 0 t) volume →
      ExtrapolationSpace.embed T z = inputMap T B t ψ →
      ‖z‖ ≤ C * ∫ s in Set.Ioc 0 t, ‖ψ s‖ := fun {ψ z} hψ hz ↦ by
    refine (norm_of_embed_eq_inputMap_le T B hb hres_ub hψ hz).trans ?_
    have hexp_le : ∀ s ∈ Set.Ioc 0 t, Real.exp (ω * (t - s)) ≤ Real.exp (max ω 0 * t) :=
      fun s hs ↦ Real.exp_le_exp.mpr <|
        (mul_le_mul_of_nonneg_right (le_max_left ω 0) (sub_nonneg.mpr hs.2)).trans
          (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (le_max_right ω 0))
    calc (M * K_B) * ∫ s in Set.Ioc 0 t, Real.exp (ω * (t - s)) * ‖ψ s‖
        ≤ (M * K_B) * ∫ s in Set.Ioc 0 t, Real.exp (max ω 0 * t) * ‖ψ s‖ := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_
            (hψ.integrable.norm.const_mul _) measurableSet_Ioc fun s hs ↦
              mul_le_mul_of_nonneg_right (hexp_le s hs) (norm_nonneg _)) (mul_nonneg hM_nn hKB)
          exact (hψ.norm.const_mul (Real.exp (max ω 0 * t))).mono'
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul hψ.aestronglyMeasurable.norm)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
                exact mul_le_mul_of_nonneg_right (hexp_le s hs) (norm_nonneg _))
      _ = C * ∫ s in Set.Ioc 0 t, ‖ψ s‖ := by dsimp [C]; rw [integral_const_mul]; ring
  have hbcf : ∀ g : BoundedContinuousFunction ℝ Y,
      ∃ x : X, ExtrapolationSpace.embed T x = inputMap T B t g := fun g ↦ by
    let dyadA : ℕ → ℕ → ℝ := fun n k ↦ (k : ℝ) * t / ((2 ^ n : ℕ) : ℝ)
    let dyadFun : ℕ → ℝ → Y := fun n s ↦ ∑ k ∈ Finset.range (2 ^ n),
      (Set.Ioc (dyadA n k) (dyadA n (k + 1))).indicator (fun _ ↦ g (dyadA n (k + 1))) s
    have hdyad_loc : ∀ n : ℕ, MemLpLoc 1 (dyadFun n) := fun n _ _ ↦
      memLp_finset_sum_posRay (Finset.range (2 ^ n)) fun k _ ↦
        memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet (g (dyadA n (k + 1)))
          (Or.inr (measure_ne_top _ _))
    refine lift_of_approx_L1 T B ht hC_nn (Continuous.memLpLoc g.continuous) hnorm_C hdyad_loc
      (fun n ↦ ⟨∑ k ∈ Finset.range (2 ^ n),
        stepLifted T (B (g (dyadA n (k + 1)))) (dyadA n k) (dyadA n (k + 1)) t, ?_⟩) ?_
    · have ha_nn : ∀ k : ℕ, 0 ≤ dyadA n k := fun _ ↦ by dsimp [dyadA]; positivity
      have ha_mono : ∀ k : ℕ, dyadA n k ≤ dyadA n (k + 1) := fun k ↦
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by push_cast; linarith) ht.le) (by positivity)
      rw [map_sum]; simp_rw [embed_stepLifted T _ (ha_nn _) (ha_mono _)]
      have h_int_sum :
          ∫ s in Set.Ioc 0 t, ∑ k ∈ Finset.range (2 ^ n),
            (Set.Ioc (dyadA n k) (dyadA n (k + 1))).indicator
              (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
                (B (g (dyadA n (k + 1))))) s =
          ∑ k ∈ Finset.range (2 ^ n), ∫ s in Set.Ioc 0 t,
            (Set.Ioc (dyadA n k) (dyadA n (k + 1))).indicator
              (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
                (B (g (dyadA n (k + 1))))) s :=
        integral_finsetSum (Finset.range (2 ^ n)) fun k _ ↦
          (((ExtrapolationSpace.semigroup T).continuous_realOperator_apply _).comp
            (continuous_const.sub continuous_id)).integrableOn_Ioc.indicator measurableSet_Ioc
      rw [inputMap_def, ← h_int_sum]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [dyadFun]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hks : s ∈ Set.Ioc (dyadA n k) (dyadA n (k + 1)) <;> simp [hks]
    · have hunif : UniformContinuousOn g (Set.Icc 0 t) :=
        isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * t))
        (div_pos hε (by positivity))
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      have hmesh_lt : t / ((2 ^ n : ℕ) : ℝ) < δ := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : t < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
        have h2 : (N₀ : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
          exact_mod_cast hn.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))
        nlinarith
      have hdisj : ∀ j k : ℕ, j < k →
          Disjoint (Set.Ioc (dyadA n j) (dyadA n (j + 1)))
            (Set.Ioc (dyadA n k) (dyadA n (k + 1))) := fun j k hjk ↦
        Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hjk)) ht.le)
          (by positivity))
      have hpt : ∀ s ∈ Set.Ioc 0 t, ‖g s - dyadFun n s‖ ≤ ε / (2 * t) := fun s hs ↦ by
        let q : ℝ := s * ((2 ^ n : ℕ) : ℝ) / t
        have hq_pos : 0 < q := by dsimp [q]; exact div_pos (mul_pos hs.1 hn_pos) ht
        have hq_le : q ≤ ((2 ^ n : ℕ) : ℝ) := by dsimp [q]; rw [div_le_iff₀ ht]; nlinarith [hs.2]
        let k₀ : ℕ := Nat.ceil q - 1
        have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
        have hceil_le : Nat.ceil q ≤ 2 ^ n := Nat.ceil_le.mpr hq_le
        have hk₀_mem : k₀ ∈ Finset.range (2 ^ n) := Finset.mem_range.mpr (by omega)
        have hk₀_s : s ∈ Set.Ioc (dyadA n k₀) (dyadA n (k₀ + 1)) := by
          refine ⟨?_, ?_⟩
          · dsimp [dyadA]; rw [div_lt_iff₀ hn_pos]
            have hk_eq : (k₀ : ℝ) = (Nat.ceil q : ℝ) - (1 : ℕ) := Nat.cast_sub hceil_pos
            rw [Nat.cast_one] at hk_eq; rw [hk_eq]
            linarith [(lt_div_iff₀ ht).mp (by linarith [Nat.ceil_lt_add_one hq_pos.le] :
              (Nat.ceil q : ℝ) - 1 < q)]
          · dsimp [dyadA]
            rw [le_div_iff₀ hn_pos, show k₀ + 1 = Nat.ceil q from Nat.sub_add_cancel hceil_pos]
            linarith [(div_le_iff₀ ht).mp (Nat.le_ceil q)]
        have hval : dyadFun n s = g (dyadA n (k₀ + 1)) := by
          dsimp [dyadFun]; rw [Finset.sum_eq_single k₀]
          · exact Set.indicator_of_mem hk₀_s _
          · intro j _ hne; refine Set.indicator_of_notMem (fun hjs ↦ ?_) _
            rcases lt_trichotomy j k₀ with hlt | rfl | hgt
            · exact Set.disjoint_left.mp (hdisj j k₀ hlt) hjs hk₀_s
            · exact hne rfl
            · exact Set.disjoint_left.mp (hdisj k₀ j hgt) hk₀_s hjs
          · intro hnot; exact absurd hk₀_mem hnot
        rw [hval]
        have ha_mem : dyadA n (k₀ + 1) ∈ Set.Icc 0 t := ⟨by dsimp [dyadA]; positivity, by
          dsimp [dyadA]; rw [div_le_iff₀ hn_pos]
          have : ((k₀ + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Finset.mem_range.mp hk₀_mem)
          nlinarith [ht.le]⟩
        have hdist_sa : dist s (dyadA n (k₀ + 1)) < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hk₀_s.2]), neg_sub]
          have hlen : dyadA n (k₀ + 1) - dyadA n k₀ = t / ((2 ^ n : ℕ) : ℝ) := by
            dsimp [dyadA]; push_cast; rw [add_mul, one_mul, add_div]; ring
          linarith [hk₀_s.1]
        have hlt := hδ s ⟨hs.1.le, hs.2⟩ (dyadA n (k₀ + 1)) ha_mem hdist_sa
        rw [dist_eq_norm] at hlt; exact hlt.le
      have hint_le : ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖ ≤ (ε / (2 * t)) * t :=
        (setIntegral_mono_on
          (g.continuous.integrableOn_Ioc.sub ((hdyad_loc n).integrableOn_Ioc t)).integrable.norm
          (integrableOn_const (by simp)) measurableSet_Ioc hpt).trans_eq <| by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul,
              mul_comm]
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
      calc ∫ s in Set.Ioc 0 t, ‖g s - dyadFun n s‖ ≤ (ε / (2 * t)) * t := hint_le
        _ = ε / 2 := by field_simp [ht.ne']
        _ < ε := half_lt_self hε
  have hv_mem := (lp_memLpLoc v).memLp_intervalMeasure t
  choose g hg_err _ using fun n : ℕ ↦
    hv_mem.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).ne'
  refine lift_of_approx_L1 T B ht hC_nn (lp_memLpLoc v) hnorm_C (φ := fun n ↦ (g n : ℝ → Y))
    (fun n ↦ Continuous.memLpLoc (g n).continuous) (fun n ↦ hbcf (g n)) ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hint : Integrable (fun s ↦ (v : ℝ → Y) s - g n s) (intervalMeasure t) :=
    memLp_one_iff_integrable.mp
      (hv_mem.sub ((Continuous.memLpLoc (g n).continuous).memLp_intervalMeasure t))
  have hnorm_eq : ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖ =
      (eLpNorm (fun s ↦ (v : ℝ → Y) s - g n s) 1 (intervalMeasure t)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint, intervalMeasure_def,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hle_n : ∫ s in Set.Ioc 0 t, ‖(v : ℝ → Y) s - g n s‖ ≤ 1 / ((n : ℝ) + 1) := by
    rw [hnorm_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg_err n)).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  have hlt_eps : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
    nlinarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
  exact hle_n.trans_lt hlt_eps

/-- Quantitative exponential-convolution bound on `liftedInputMap` for any $p \ge 1$. -/
theorem norm_liftedInputMap_le_of_resolvent_mul_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hadm : IsLpAdmissible T B p)
    {ω M lam₁ K_B : ℝ} (hb : T.HasGrowthBound ω M)
    (hres_ub : ∀ lam : ℝ, lam₁ ≤ lam → 0 < lam → ∃ hlam : lam ∈ T.generator.resolventSet,
      ‖(ExtrapolationSpace.resolventEquiv T lam hlam).toContinuousLinearMap.comp B‖ ≤ K_B / lam)
    (t : ℝ) {v : ℝ → Y} (hv : MemLpLoc p v) :
    ‖liftedInputMap hadm t hv‖ ≤
      (M * K_B) * ∫ s in Set.Ioc 0 t, Real.exp (ω * (t - s)) * ‖v s‖ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [liftedInputMap_of_nonpos hadm ht, norm_zero, Set.Ioc_eq_empty (not_lt.mpr ht),
      setIntegral_empty, mul_zero]
  · exact norm_of_embed_eq_inputMap_le T B hb hres_ub (hv.integrableOn_Ioc t)
      (embed_liftedInputMap hadm t hv)

/-! ### 2. Uncoupled Kinetic Network Operator $A_0$, Resolvent, Density, and Semigroup -/

private lemma ae_slice_ae_of_ae_prod {a b vmin vmax : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (h : u₁ =ᵐ[(volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)] u₂) :
    ∀ᵐ v ∂(velocityMeasure vmin vmax), ∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),
      u₁ (y, v) = u₂ (y, v) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h)

private lemma ae_hist_exp_bdd {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr_bdd : BddAbove (Set.range r)) (lam : ℝ) (j : J) :
    ∀ᵐ p ∂(historyMeasure (r j) vmin vmax),
      |Real.exp (lam * p.1)| ≤ Real.exp (|lam| * max 0 (rSup r)) := by
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc lam * p.1 ≤ |lam| * |p.1| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |lam| * r j := by gcongr; rw [abs_of_neg hp.2]; linarith [hp.1]
    _ ≤ |lam| * max 0 (rSup r) := by gcongr; exact (le_rSup hr_bdd j).trans (le_max_right _ _)

private lemma exp_integral_mul_primitive_eq {p q : ℝ} (hpq : p ≤ q) {a b : ℝ → ℝ}
    (ha : IntegrableOn a (Set.Ioc p q) volume) (hb : IntegrableOn b (Set.Ioc p q) volume)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc p q) (hx : x ∈ Set.Icc p q) :
    Real.exp (∫ y in x₀..x, a y) * (∫ y in x₀..x, b y) =
      ∫ y in x₀..x,
        (a y * Real.exp (∫ s in x₀..y, a s) * (∫ s in x₀..y, b s) +
          Real.exp (∫ s in x₀..y, a s) * b y) := by
  have ha_int : IntervalIntegrable a volume p q :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr ha
  have hb_int : IntervalIntegrable b volume p q :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr hb
  have hx₀_u : x₀ ∈ uIcc p q := by rwa [uIcc_of_le hpq]
  let A : ℝ → ℝ := fun z ↦ ∫ y in x₀..z, a y
  let F : ℝ → ℝ := Real.exp ∘ A
  let G : ℝ → ℝ := fun z ↦ ∫ y in x₀..z, b y
  have hA_ac : AbsolutelyContinuousOnInterval A p q :=
    ha_int.absolutelyContinuousOnInterval_intervalIntegral hx₀_u
  obtain ⟨R, hR⟩ := (isCompact_uIcc.image_of_continuousOn hA_ac.continuousOn).bddAbove
  have hlip_exp : LipschitzOnWith (Real.exp R).toNNReal Real.exp (A '' uIcc p q) :=
    (Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun _ _ ↦ Real.differentiableAt_exp)
      (fun z (hz : z ≤ R) ↦ by
        rw [← NNReal.coe_le_coe, Real.deriv_exp, coe_nnNorm,
          Real.norm_of_nonneg (Real.exp_nonneg _), Real.coe_toNNReal _ (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr hz) (convex_Iic R)).mono (fun _ hw ↦ hR hw)
  have hF_ac : AbsolutelyContinuousOnInterval F p q :=
    hlip_exp.comp_absolutelyContinuousOnInterval (mapsTo_image A (uIcc p q)) hA_ac
  have hG_ac : AbsolutelyContinuousOnInterval G p q :=
    hb_int.absolutelyContinuousOnInterval_intervalIntegral hx₀_u
  let m := min x₀ x; let M := max x₀ x
  have hmM : m ≤ M := min_le_max
  have hsub_u : uIcc m M ⊆ uIcc p q := by
    rw [uIcc_of_le hmM, uIcc_of_le hpq]
    exact fun _ h ↦ ⟨(le_min hx₀.1 hx.1).trans h.1, h.2.trans (max_le hx₀.2 hx.2)⟩
  have hftc := (hF_ac.mono hsub_u).integral_deriv_mul_eq_sub (hG_ac.mono hsub_u)
  have hcongr : ∫ y in m..M, (deriv F y * G y + F y * deriv G y) =
      ∫ y in m..M, (a y * F y * G y + F y * b y) := by
    rw [intervalIntegral.integral_of_le hmM, intervalIntegral.integral_of_le hmM]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ha_int.ae_hasDerivAt_integral, hb_int.ae_hasDerivAt_integral] with y hya hyb
    intro hy_in
    have hy_u : y ∈ uIcc p q := hsub_u (by rw [uIcc_of_le hmM]; exact ⟨hy_in.1.le, hy_in.2⟩)
    have hdF : HasDerivAt F (Real.exp (A y) * a y) y :=
      (Real.hasDerivAt_exp (A y)).comp y (hya hy_u x₀ hx₀_u)
    have hdG : HasDerivAt G (b y) y := hyb hy_u x₀ hx₀_u
    rw [hdF.deriv, hdG.deriv]; dsimp [F]; ring
  rw [hcongr] at hftc
  have hFG₀ : F x₀ * G x₀ = 0 := by simp [G]
  rcases le_total x₀ x with hle | hge
  · rw [show m = x₀ from min_eq_left hle, show M = x from max_eq_right hle, hFG₀, sub_zero] at hftc
    exact hftc.symm
  · rw [show m = x from min_eq_right hge, show M = x₀ from max_eq_left hge, hFG₀, zero_sub] at hftc
    rw [intervalIntegral.integral_symm x₀ x] at hftc
    change F x * G x = ∫ y in x₀..x, (a y * F y * G y + F y * b y)
    linarith

private lemma memLp_volterra_Ioo {a b vmin vmax : ℝ}
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hE_sub : ∀ x ∈ Set.Ioo a b, {y : ℝ | (x, y) ∈ E} ⊆ Set.Icc a b)
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))) :
    MemLp (fun p : ℝ × ℝ ↦ ∫ y in {y : ℝ | (p.1, y) ∈ E}, u (y, p.2)) 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)) := by
  let μx := volume.restrict (Set.Ioo a b); let μv := velocityMeasure vmin vmax
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ∫ y, ‖u (y, p.2)‖ ∂μx) (μx.prod μv) :=
    (integrable_const (1 : ℝ)).mul_prod (L1.integrable_coeFn u).norm.integral_prod_right
  refine memLp_one_iff_integrable.mpr <| hdom.mono'
    (aestronglyMeasurable_volterra (Lp.aestronglyMeasurable u) hE hE_sub) ?_
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_restrict_mem isOpen_Ioo.measurableSet),
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (L1.integrable_coeFn u).norm.prod_left_ae] with p hp1 hpv
  have hS_meas : MeasurableSet {y : ℝ | (p.1, y) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [one_mul, restrict_eq_restrict_Ioo_of_subset_Icc hS_meas (hE_sub p.1 hp1)]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hpv (Eventually.of_forall fun _ ↦ norm_nonneg _))

private lemma norm_toLp_volterra_Ioo_le {a b vmin vmax : ℝ} (hab : a ≤ b)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hE_sub : ∀ x ∈ Set.Ioo a b, {y : ℝ | (x, y) ∈ E} ⊆ Set.Icc a b)
    (u : ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))) :
    ‖(memLp_volterra_Ioo hE hE_sub u).toLp _‖ ≤ (b - a) * ‖u‖ := by
  let μx := volume.restrict (Set.Ioo a b); let μv := velocityMeasure vmin vmax
  have hmem := memLp_volterra_Ioo hE hE_sub u
  have hm := aestronglyMeasurable_volterra (Lp.aestronglyMeasurable u) hE hE_sub
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ∫ y, ‖u (y, p.2)‖ ∂μx) (μx.prod μv) :=
    (integrable_const (1 : ℝ)).mul_prod (L1.integrable_coeFn u).norm.integral_prod_right
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hm,
    ← integral_norm_eq_lintegral_eNorm hm]
  calc ∫ p, ‖∫ y in {y : ℝ | (p.1, y) ∈ E}, u (y, p.2)‖ ∂(μx.prod μv)
      ≤ ∫ p, (1 : ℝ) * ∫ y, ‖u (y, p.2)‖ ∂μx ∂(μx.prod μv) := by
        refine integral_mono_ae (memLp_one_iff_integrable.mp hmem).norm hdom ?_
        filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet),
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (L1.integrable_coeFn u).norm.prod_left_ae] with p hp1 hpv
        have hS_meas : MeasurableSet {y : ℝ | (p.1, y) ∈ E} :=
          hE.preimage (measurable_const.prodMk measurable_id)
        rw [one_mul, restrict_eq_restrict_Ioo_of_subset_Icc hS_meas (hE_sub p.1 hp1)]
        exact (norm_integral_le_integral_norm _).trans
          (setIntegral_le_integral hpv (Eventually.of_forall fun _ ↦ norm_nonneg _))
    _ = (∫ _, (1 : ℝ) ∂μx) * ∫ v, (∫ y, ‖u (y, v)‖ ∂μx) ∂μv :=
        integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ ∫ y, ‖u (y, v)‖ ∂μx)
    _ = (b - a) * ‖u‖ := by
        rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one,
          ← integral_prod_symm _ (L1.integrable_coeFn u).norm,
          integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u), ← Lp.norm_def]

private noncomputable def volterraSingleCLM {a b vmin vmax : ℝ} (hab : a ≤ b)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (hE_sub : ∀ x ∈ Set.Ioo a b, {y : ℝ | (x, y) ∈ E} ⊆ Set.Icc a b) :
    ↥(MeasureTheory.Lp ℝ 1
      ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax))) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ 1
        ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_volterra_Ioo hE hE_sub u).toLp _
      map_add' := fun u₁ u₂ ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_volterra_Ioo hE hE_sub (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_volterra_Ioo hE hE_sub u₁).toLp _)
            ((memLp_volterra_Ioo hE hE_sub u₂).toLp _),
          (memLp_volterra_Ioo hE hE_sub u₁).coeFn_toLp,
          (memLp_volterra_Ioo hE hE_sub u₂).coeFn_toLp,
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (ae_slice_eq_of_ae_prod (Lp.coeFn_add u₁ u₂)),
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (ae_velocity_integrable_slice u₁),
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (ae_velocity_integrable_slice u₂),
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (ae_restrict_mem isOpen_Ioo.measurableSet)]
          with p h12 hadd h1 h2 hsl hi1 hi2 hp1
        have hS_meas : MeasurableSet {y : ℝ | (p.1, y) ∈ E} :=
          hE.preimage (measurable_const.prodMk measurable_id)
        have hS_sub := hE_sub p.1 hp1
        have hio : ∀ {w : ↥(MeasureTheory.Lp ℝ 1
            ((volume.restrict (Set.Ioo a b)).prod (velocityMeasure vmin vmax)))},
            IntegrableOn (fun y ↦ w (y, p.2)) (Set.Ioc a b) volume →
            IntegrableOn (fun y ↦ w (y, p.2)) {y : ℝ | (p.1, y) ∈ E} volume := fun hw ↦ by
          rw [IntegrableOn, restrict_eq_restrict_Ioo_of_subset_Icc hS_meas hS_sub]
          rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hw; exact hw.restrict
        rw [h12, hadd, Pi.add_apply, h1, h2, hsl _ hS_meas hS_sub]
        exact integral_add (hio hi1) (hio hi2)
      map_smul' := fun c u ↦ Lp.ext_iff.mpr <| by
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_volterra_Ioo hE hE_sub (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_volterra_Ioo hE hE_sub u).toLp _),
          (memLp_volterra_Ioo hE hE_sub u).coeFn_toLp,
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (ae_slice_eq_of_ae_prod (Lp.coeFn_smul c u)),
          MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hcu hsm hu hsl hp1
        have hS_meas : MeasurableSet {y : ℝ | (p.1, y) ∈ E} :=
          hE.preimage (measurable_const.prodMk measurable_id)
        rw [hcu, hsm, Pi.smul_apply, hu, hsl _ hS_meas (hE_sub p.1 hp1)]
        simp [Pi.smul_apply, smul_eq_mul, integral_const_mul] }
    (b - a) (norm_toLp_volterra_Ioo_le hab hE hE_sub)

private lemma expKernel_meas_and_bdd {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (sgn lam : ℝ) (j : J) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    let C_exp := Real.exp (|sgn| * (((|lam| + max |γ₁| |γ₂|) / vmin) * max 0 (lSup l)))
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (sgn * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2))
      (edgeMeasure (l j) vmin vmax) ∧
    ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      |Real.exp (sgn * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2)| ≤ C_exp := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_m : ℝ := (|lam| + max |γ₁| |γ₂|) / vmin
  refine ⟨Real.continuous_exp.comp_aestronglyMeasurable <|
    (aestronglyMeasurable_volterra (damping_rate_meas_and_bdd hvmin hcoeff lam j).1
      ((measurableSet_Ioi.preimage measurable_snd).inter
        (isClosed_le continuous_snd continuous_fst).measurableSet)
      (fun _ hx _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩)).const_mul sgn, ?_⟩
  have hqv : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 (l j))), |(lam + q j (y, v)) / v| ≤ C_m :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (damping_rate_meas_and_bdd hvmin hcoeff lam j).2)
  filter_upwards [ae_edge_of_ae_velocity (lj := l j) hqv,
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hqp hpin
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hsub : Set.Ioc 0 p.1 ⊆ Set.Icc 0 (l j) := fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩
  calc sgn * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2
      ≤ |sgn| * ‖∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2‖ :=
        (le_abs_self _).trans_eq ((abs_mul _ _).trans (by rw [Real.norm_eq_abs]))
    _ ≤ |sgn| * ∫ y in Set.Ioc 0 p.1, ‖(lam + q j (y, p.2)) / p.2‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)
    _ ≤ |sgn| * ∫ _ in Set.Ioc 0 p.1, C_m := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc hsub]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_restrict_of_ae (hqp.mono fun y hy ↦ by
            change ‖(lam + q j (y, p.2)) / p.2‖ ≤ C_m; rwa [Real.norm_eq_abs]))
    _ = |sgn| * (C_m * p.1) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hpin.1.le, smul_eq_mul, mul_comm C_m]
    _ ≤ |sgn| * (C_m * max 0 (lSup l)) := by
        gcongr; exact hpin.2.le.trans ((le_lSup hl_bdd j).trans (le_max_right _ _))

/-- Explicit bounded edge resolvent $R(\lambda, A_{\mathsf{e}}) : X^{\mathsf{e}} \toL[\mathbb{R}]
X^{\mathsf{e}}$. -/
noncomputable def uncoupledEdgeResolventCLM {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    EdgeSpace J l vmin vmax →L[ℝ] EdgeSpace J l vmin vmax :=
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_exp := Real.exp ((1 : ℝ) * (((|lam| + max |γ₁| |γ₂|) / vmin) * max 0 (lSup l)))
  let hinv_meas : ∀ j : J, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2⁻¹)
      (edgeMeasure (l j) vmin vmax) := fun _ ↦
    (ContinuousOn.aestronglyMeasurable
      (continuousOn_id.inv₀ fun v (hv : v ∈ Set.Icc vmin vmax) ↦ (hvmin.trans_le hv.1).ne')
      measurableSet_Icc).comp_snd
  let M_in := edgeMultiplierCLM
    (fun j p ↦ p.2⁻¹ * Real.exp (1 * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2))
    (fun j ↦ (hinv_meas j).mul (expKernel_meas_and_bdd hvmin hl_bdd hcoeff 1 lam j).1)
    (vmin⁻¹ * C_exp) (by positivity)
    (fun j ↦ by
      filter_upwards [(expKernel_meas_and_bdd hvmin hl_bdd hcoeff 1 lam j).2,
        ae_edge_of_ae_velocity (lj := l j) (ae_restrict_mem measurableSet_Icc)] with p hexp hpv
      rw [abs_one] at hexp
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hvmin.trans_le hpv.1))]
      exact mul_le_mul (inv_anti₀ hvmin hpv.1) hexp (abs_nonneg _) (inv_nonneg.mpr hvmin.le))
  let E_vol : Set (ℝ × ℝ) := {r : ℝ × ℝ | 0 < r.2 ∧ r.2 ≤ r.1}
  let hE_meas : MeasurableSet E_vol :=
    (measurableSet_Ioi.preimage measurable_snd).inter
      (isClosed_le continuous_snd continuous_fst).measurableSet
  let V_op : EdgeSpace J l vmin vmax →L[ℝ] EdgeSpace J l vmin vmax :=
    diagLpOneCLM
      (fun j ↦ volterraSingleCLM (hl j) E_vol hE_meas
        (fun _ hx _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩))
      (max 0 (lSup l)) (le_max_left _ _)
      (fun j ↦ (LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr (hl j)) _).trans <| by
        rw [sub_zero]; exact (le_lSup hl_bdd j).trans (le_max_right _ _))
  let M_out := edgeMultiplierCLM
    (fun j p ↦ Real.exp ((-1 : ℝ) * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2))
    (fun j ↦ (expKernel_meas_and_bdd hvmin hl_bdd hcoeff (-1) lam j).1)
    C_exp (Real.exp_nonneg _)
    (fun j ↦ (expKernel_meas_and_bdd hvmin hl_bdd hcoeff (-1) lam j).2.mono fun _ hp ↦ by
      simpa only [abs_neg, abs_one] using hp)
  M_out.comp (V_op.comp M_in)

/-- Almost-everywhere Volterra evaluation of `uncoupledEdgeResolventCLM`. -/
theorem uncoupledEdgeResolventCLM_coeFn {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (lam : ℝ) (f : EdgeSpace J l vmin vmax) (j : J) :
    (uncoupledEdgeResolventCLM hvmin hl hl_bdd hcoeff lam f j : ℝ × ℝ → ℝ) =ᵐ[edgeMeasure (l j)
        vmin vmax]
      fun p ↦ p.2⁻¹ * ∫ y in Set.Ioc 0 p.1,
        Real.exp (-∫ s in Set.Ioc y p.1, (lam + q j (s, p.2)) / p.2) * f j (y, p.2) := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_exp := Real.exp ((1 : ℝ) * (((|lam| + max |γ₁| |γ₂|) / vmin) * max 0 (lSup l)))
  let hinv_meas : ∀ k : J, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2⁻¹)
      (edgeMeasure (l k) vmin vmax) := fun _ ↦
    (ContinuousOn.aestronglyMeasurable
      (continuousOn_id.inv₀ fun v (hv : v ∈ Set.Icc vmin vmax) ↦ (hvmin.trans_le hv.1).ne')
      measurableSet_Icc).comp_snd
  let M_in := edgeMultiplierCLM
    (fun k p ↦ p.2⁻¹ * Real.exp (1 * ∫ y in Set.Ioc 0 p.1, (lam + q k (y, p.2)) / p.2))
    (fun k ↦ (hinv_meas k).mul (expKernel_meas_and_bdd hvmin hl_bdd hcoeff 1 lam k).1)
    (vmin⁻¹ * C_exp) (by positivity)
    (fun k ↦ by
      filter_upwards [(expKernel_meas_and_bdd hvmin hl_bdd hcoeff 1 lam k).2,
        ae_edge_of_ae_velocity (lj := l k) (ae_restrict_mem measurableSet_Icc)] with p hexp hpv
      rw [abs_one] at hexp
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hvmin.trans_le hpv.1))]
      exact mul_le_mul (inv_anti₀ hvmin hpv.1) hexp (abs_nonneg _) (inv_nonneg.mpr hvmin.le))
  let E_vol : Set (ℝ × ℝ) := {r : ℝ × ℝ | 0 < r.2 ∧ r.2 ≤ r.1}
  have hE_meas : MeasurableSet E_vol :=
    (measurableSet_Ioi.preimage measurable_snd).inter
      (isClosed_le continuous_snd continuous_fst).measurableSet
  let V_op : EdgeSpace J l vmin vmax →L[ℝ] EdgeSpace J l vmin vmax :=
    diagLpOneCLM
      (fun k ↦ volterraSingleCLM (hl k) E_vol hE_meas
        (fun _ hx _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩))
      (max 0 (lSup l)) (le_max_left _ _)
      (fun k ↦ (LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr (hl k)) _).trans <| by
        rw [sub_zero]; exact (le_lSup hl_bdd k).trans (le_max_right _ _))
  let M_out := edgeMultiplierCLM
    (fun k p ↦ Real.exp ((-1 : ℝ) * ∫ y in Set.Ioc 0 p.1, (lam + q k (y, p.2)) / p.2))
    (fun k ↦ (expKernel_meas_and_bdd hvmin hl_bdd hcoeff (-1) lam k).1)
    C_exp (Real.exp_nonneg _)
    (fun k ↦ (expKernel_meas_and_bdd hvmin hl_bdd hcoeff (-1) lam k).2.mono fun _ hp ↦ by
      simpa only [abs_neg, abs_one] using hp)
  have hq_int_v : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      IntegrableOn (fun s ↦ (lam + q j (s, v)) / v) (Set.Ioc 0 (l j)) volume := by
    filter_upwards [((integrable_const ((|lam| + max |γ₁| |γ₂|) / vmin)).mono'
      (damping_rate_meas_and_bdd hvmin hcoeff lam j).1
      ((damping_rate_meas_and_bdd hvmin hcoeff lam j).2.mono fun _ hp ↦ by
        rwa [Real.norm_eq_abs])).prod_left_ae] with v hv
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hV_coord : V_op (M_in f) j =
      volterraSingleCLM (hl j) E_vol hE_meas (fun _ hx _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩)
        (M_in f j) :=
    diagLpOneCLM_apply _ _ _ _ (M_in f) j
  have hvol_ae : (V_op (M_in f) j : ℝ × ℝ → ℝ) =ᵐ[edgeMeasure (l j) vmin vmax]
      fun p ↦ ∫ y in {y : ℝ | (p.1, y) ∈ E_vol}, (M_in f j) (y, p.2) := by
    rw [hV_coord]
    exact (memLp_volterra_Ioo hE_meas (fun _ hx _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩)
      (M_in f j)).coeFn_toLp
  change (M_out (V_op (M_in f)) j : ℝ × ℝ → ℝ) =ᵐ[edgeMeasure (l j) vmin vmax] _
  filter_upwards [edgeMultiplierCLM_coeFn _ _ _ _ _ (V_op (M_in f)) j,
    ae_edge_of_ae_velocity (lj := l j) hq_int_v,
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet),
    hvol_ae,
    ae_edge_of_ae_velocity (lj := l j)
      (ae_slice_eq_of_ae_prod (edgeMultiplierCLM_coeFn
        (fun k p ↦ p.2⁻¹ * Real.exp (1 * ∫ y in Set.Ioc 0 p.1, (lam + q k (y, p.2)) / p.2))
        (fun k ↦ (hinv_meas k).mul (expKernel_meas_and_bdd hvmin hl_bdd hcoeff 1 lam k).1)
        (vmin⁻¹ * C_exp) (by positivity) _ f j))]
    with p hout hqv hpin hvol hin
  rw [hout, hvol]
  have hset : {y : ℝ | (p.1, y) ∈ E_vol} = Set.Ioc 0 p.1 := by ext y; simp [E_vol, Set.mem_Ioc]
  rw [hset]
  have hin' := hin (Set.Ioc 0 p.1) measurableSet_Ioc (fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩)
  let E_out := Real.exp ((-1 : ℝ) * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2)
  change E_out * (∫ y in Set.Ioc 0 p.1, (M_in f j) (y, p.2)) = _
  rw [show (∫ y in Set.Ioc 0 p.1, (M_in f j) (y, p.2)) =
      ∫ y in Set.Ioc 0 p.1,
        p.2⁻¹ * Real.exp (1 * ∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) *
          f j (y, p.2) from hin',
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  have hsplit : (∫ s in Set.Ioc 0 p.1, (lam + q j (s, p.2)) / p.2) =
      (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) +
        ∫ s in Set.Ioc y p.1, (lam + q j (s, p.2)) / p.2 := by
    rw [← Ioc_union_Ioc_eq_Ioc hy.1.le hy.2,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hqv.mono_set (Ioc_subset_Ioc_right (hy.2.trans hpin.2.le)))
        (hqv.mono_set (fun _ hs ↦ ⟨hy.1.trans hs.1, hs.2.trans hpin.2.le⟩))]
  have hexp_prod : E_out *
      Real.exp (1 * ∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) =
      Real.exp (-∫ s in Set.Ioc y p.1, (lam + q j (s, p.2)) / p.2) := by
    dsimp [E_out]; rw [← Real.exp_add]; congr 1; rw [hsplit]; ring
  calc E_out *
        (p.2⁻¹ * Real.exp (1 * ∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) * f j (y, p.2))
      = p.2⁻¹ * ((E_out *
          Real.exp (1 * ∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2)) * f j (y, p.2)) := by
        ring
    _ = p.2⁻¹ * (Real.exp (-∫ s in Set.Ioc y p.1, (lam + q j (s, p.2)) / p.2) * f j (y, p.2)) := by
        rw [hexp_prod]

/-- Positivity of `uncoupledEdgeResolventCLM`. -/
theorem uncoupledEdgeResolventCLM_nonneg {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    {f : EdgeSpace J l vmin vmax} (hf : 0 ≤ f) :
    0 ≤ uncoupledEdgeResolventCLM hvmin hl hl_bdd hcoeff lam f := by
  rw [lp.nonneg_iff] at hf ⊢; intro j; rw [← Lp.coeFn_nonneg]
  have hf_slice : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 (l j))), 0 ≤ f j (y, v) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Lp.coeFn_nonneg (f j)).mpr (hf j)))
  filter_upwards [uncoupledEdgeResolventCLM_coeFn hvmin hl hl_bdd hcoeff lam f j,
    ae_edge_of_ae_velocity (lj := l j) hf_slice,
    ae_edge_of_ae_velocity (lj := l j) (ae_restrict_mem measurableSet_Icc),
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp hfv hpv hpin
  rw [hp, Pi.zero_apply]
  refine mul_nonneg (inv_nonneg.mpr (hvmin.le.trans hpv.1)) ?_
  rw [restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc
    (fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩)]
  exact integral_nonneg_of_ae (ae_restrict_of_ae (hfv.mono fun _ hy ↦
    mul_nonneg (Real.exp_nonneg _) hy))

/-- Explicit bounded history resolvent $R(\lambda, A_\theta) : X^o \toL[\mathbb{R}] X^o$. -/
noncomputable def uncoupledHistoryResolventCLM {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ) :
    HistorySpace J r vmin vmax →L[ℝ] HistorySpace J r vmin vmax :=
  let C_exp := Real.exp (|lam| * max 0 (rSup r))
  let M_in : HistorySpace J r vmin vmax →L[ℝ] HistorySpace J r vmin vmax :=
    diagLpOneCLM
      (fun j ↦ mulL1CLM (fun p : ℝ × ℝ ↦ Real.exp ((-lam) * p.1)) (by fun_prop) C_exp
        (Real.exp_nonneg _) (by simpa only [abs_neg] using ae_hist_exp_bdd hr_bdd (-lam) j))
      C_exp (Real.exp_nonneg _) (fun _ ↦ norm_mulL1CLM_le _ _ _ _ _)
  let E_vol : Set (ℝ × ℝ) := {s : ℝ × ℝ | s.1 < s.2 ∧ s.2 ≤ 0}
  let hE_meas : MeasurableSet E_vol :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
      (measurableSet_Iic.preimage measurable_snd)
  let V_op : HistorySpace J r vmin vmax →L[ℝ] HistorySpace J r vmin vmax :=
    diagLpOneCLM
      (fun j ↦ volterraSingleCLM (neg_nonpos.mpr (hr j)) E_vol hE_meas
        (fun _ hθ _ hσ ↦ ⟨hθ.1.le.trans hσ.1.le, hσ.2⟩))
      (max 0 (rSup r)) (le_max_left _ _)
      (fun j ↦
        (LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr (neg_nonpos.mpr (hr j))) _).trans <| by
          rw [sub_neg_eq_add, zero_add]; exact (le_rSup hr_bdd j).trans (le_max_right _ _))
  let M_out : HistorySpace J r vmin vmax →L[ℝ] HistorySpace J r vmin vmax :=
    diagLpOneCLM
      (fun j ↦ mulL1CLM (fun p : ℝ × ℝ ↦ Real.exp (lam * p.1)) (by fun_prop) C_exp
        (Real.exp_nonneg _) (ae_hist_exp_bdd hr_bdd lam j))
      C_exp (Real.exp_nonneg _) (fun _ ↦ norm_mulL1CLM_le _ _ _ _ _)
  M_out.comp (V_op.comp M_in)

/-- Almost-everywhere Volterra evaluation of `uncoupledHistoryResolventCLM`. -/
theorem uncoupledHistoryResolventCLM_coeFn {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ)
    (φ : HistorySpace J r vmin vmax) (j : J) :
    (uncoupledHistoryResolventCLM hr hr_bdd lam φ j : ℝ × ℝ → ℝ) =ᵐ[historyMeasure (r j) vmin vmax]
      fun p ↦ ∫ σ in Set.Ioc p.1 0, Real.exp (lam * (p.1 - σ)) * φ j (σ, p.2) := by
  let C_exp := Real.exp (|lam| * max 0 (rSup r))
  let M_in : HistorySpace J r vmin vmax →L[ℝ] HistorySpace J r vmin vmax :=
    diagLpOneCLM
      (fun k ↦ mulL1CLM (fun p : ℝ × ℝ ↦ Real.exp ((-lam) * p.1)) (by fun_prop) C_exp
        (Real.exp_nonneg _) (by simpa only [abs_neg] using ae_hist_exp_bdd hr_bdd (-lam) k))
      C_exp (Real.exp_nonneg _) (fun _ ↦ norm_mulL1CLM_le _ _ _ _ _)
  let E_vol : Set (ℝ × ℝ) := {s : ℝ × ℝ | s.1 < s.2 ∧ s.2 ≤ 0}
  have hE_meas : MeasurableSet E_vol :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
      (measurableSet_Iic.preimage measurable_snd)
  let V_op : HistorySpace J r vmin vmax →L[ℝ] HistorySpace J r vmin vmax :=
    diagLpOneCLM
      (fun k ↦ volterraSingleCLM (neg_nonpos.mpr (hr k)) E_vol hE_meas
        (fun _ hθ _ hσ ↦ ⟨hθ.1.le.trans hσ.1.le, hσ.2⟩))
      (max 0 (rSup r)) (le_max_left _ _)
      (fun k ↦
        (LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr (neg_nonpos.mpr (hr k))) _).trans <| by
          rw [sub_neg_eq_add, zero_add]; exact (le_rSup hr_bdd k).trans (le_max_right _ _))
  let M_out : HistorySpace J r vmin vmax →L[ℝ] HistorySpace J r vmin vmax :=
    diagLpOneCLM
      (fun k ↦ mulL1CLM (fun p : ℝ × ℝ ↦ Real.exp (lam * p.1)) (by fun_prop) C_exp
        (Real.exp_nonneg _) (ae_hist_exp_bdd hr_bdd lam k))
      C_exp (Real.exp_nonneg _) (fun _ ↦ norm_mulL1CLM_le _ _ _ _ _)
  have hout_ae : (M_out (V_op (M_in φ)) j : ℝ × ℝ → ℝ) =ᵐ[historyMeasure (r j) vmin vmax]
      fun p ↦ Real.exp (lam * p.1) * (V_op (M_in φ) j) p := by
    have hc : M_out (V_op (M_in φ)) j = _ := diagLpOneCLM_apply _ _ _ _ (V_op (M_in φ)) j
    rw [hc]; exact mulL1CLM_coeFn _ _ _ _ _ _
  have hV_coord : V_op (M_in φ) j =
      volterraSingleCLM (neg_nonpos.mpr (hr j)) E_vol hE_meas
        (fun _ hθ _ hσ ↦ ⟨hθ.1.le.trans hσ.1.le, hσ.2⟩) (M_in φ j) :=
    diagLpOneCLM_apply _ _ _ _ (M_in φ) j
  have hvol_ae : (V_op (M_in φ) j : ℝ × ℝ → ℝ) =ᵐ[historyMeasure (r j) vmin vmax]
      fun p ↦ ∫ y in {y : ℝ | (p.1, y) ∈ E_vol}, (M_in φ j) (y, p.2) := by
    rw [hV_coord]
    exact (memLp_volterra_Ioo hE_meas
      (fun _ hθ _ hσ ↦ ⟨hθ.1.le.trans hσ.1.le, hσ.2⟩) (M_in φ j)).coeFn_toLp
  have hin_ae : (M_in φ j : ℝ × ℝ → ℝ) =ᵐ[historyMeasure (r j) vmin vmax]
      fun p ↦ Real.exp ((-lam) * p.1) * φ j p := by
    have hc : M_in φ j = _ := diagLpOneCLM_apply _ _ _ _ φ j
    rw [hc]; exact mulL1CLM_coeFn _ _ _ _ _ _
  change (M_out (V_op (M_in φ)) j : ℝ × ℝ → ℝ) =ᵐ[historyMeasure (r j) vmin vmax] _
  filter_upwards [hout_ae, hvol_ae,
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet),
    ae_history_of_ae_velocity (rj := r j) (ae_slice_eq_of_ae_prod hin_ae)]
    with p hout hvol hpin hin
  rw [hout, hvol]
  have hset : {σ : ℝ | (p.1, σ) ∈ E_vol} = Set.Ioc p.1 0 := by ext σ; simp [E_vol, Set.mem_Ioc]
  rw [hset, hin (Set.Ioc p.1 0) measurableSet_Ioc (fun _ hσ ↦ ⟨hpin.1.le.trans hσ.1.le, hσ.2⟩),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun σ _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Positivity of `uncoupledHistoryResolventCLM`. -/
theorem uncoupledHistoryResolventCLM_nonneg {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ)
    {φ : HistorySpace J r vmin vmax} (hφ : 0 ≤ φ) :
    0 ≤ uncoupledHistoryResolventCLM hr hr_bdd lam φ := by
  rw [lp.nonneg_iff] at hφ ⊢; intro j; rw [← Lp.coeFn_nonneg]
  have hφ_slice : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ σ ∂(volume.restrict (Set.Ioo (-(r j)) 0)), 0 ≤ φ j (σ, v) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Lp.coeFn_nonneg (φ j)).mpr (hφ j)))
  filter_upwards [uncoupledHistoryResolventCLM_coeFn hr hr_bdd lam φ j,
    ae_history_of_ae_velocity (rj := r j) hφ_slice,
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp hφv hpin
  rw [hp, Pi.zero_apply,
    restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc
      (fun _ hσ ↦ ⟨hpin.1.le.trans hσ.1.le, hσ.2⟩)]
  exact integral_nonneg_of_ae (ae_restrict_of_ae (hφv.mono fun _ hσ ↦
    mul_nonneg (Real.exp_nonneg _) hσ))

/-- Explicit bounded uncoupled network resolvent $R(\lambda, A_0) = \mathrm{diag}(R_{\mathsf{e}},
R_\theta)$ on `NetworkStateSpace`. -/
noncomputable def uncoupledNetworkResolventCLM {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    NetworkStateSpace J l r vmin vmax →L[ℝ] NetworkStateSpace J l r vmin vmax :=
  let Re := uncoupledEdgeResolventCLM hvmin hl hl_bdd hcoeff lam
  let Rθ := uncoupledHistoryResolventCLM (vmin := vmin) (vmax := vmax) hr hr_bdd lam
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 1 (Re z.fst, Rθ z.snd)
      map_add' := fun z₁ z₂ ↦ WithLp.ofLp_injective 1 <|
        Prod.ext (map_add Re z₁.fst z₂.fst) (map_add Rθ z₁.snd z₂.snd)
      map_smul' := fun c z ↦ WithLp.ofLp_injective 1 <|
        Prod.ext (map_smul Re c z.fst) (map_smul Rθ c z.snd) }
    (max ‖Re‖ ‖Rθ‖)
    (fun z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst,
        WithLp.toLp_snd]
      calc ‖Re z.fst‖ + ‖Rθ z.snd‖
          ≤ ‖Re‖ * ‖z.fst‖ + ‖Rθ‖ * ‖z.snd‖ := add_le_add (Re.le_opNorm _) (Rθ.le_opNorm _)
        _ ≤ max ‖Re‖ ‖Rθ‖ * (‖z.fst‖ + ‖z.snd‖) := by
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- Evaluation of `uncoupledNetworkResolventCLM`. -/
@[simp, grind =]
theorem uncoupledNetworkResolventCLM_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    (z : NetworkStateSpace J l r vmin vmax) :
    uncoupledNetworkResolventCLM hvmin hl hl_bdd hr hr_bdd hcoeff lam z =
      WithLp.toLp 1
        (uncoupledEdgeResolventCLM hvmin hl hl_bdd hcoeff lam z.fst,
         uncoupledHistoryResolventCLM hr hr_bdd lam z.snd) := by rfl

/-- Positivity of `uncoupledNetworkResolventCLM`. -/
theorem uncoupledNetworkResolventCLM_nonneg {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    {z : NetworkStateSpace J l r vmin vmax} (hz : 0 ≤ z) :
    0 ≤ uncoupledNetworkResolventCLM hvmin hl hl_bdd hr hr_bdd hcoeff lam z :=
  ⟨uncoupledEdgeResolventCLM_nonneg hvmin hl hl_bdd hcoeff lam hz.1,
    uncoupledHistoryResolventCLM_nonneg hr hr_bdd lam hz.2⟩

private lemma edgeResolvent_right_and_inj {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    let hl0 : ∀ j : J, 0 ≤ l j := fun j ↦ (hl j).le
    (∀ f : EdgeSpace J l vmin vmax,
      ∃ hRf : uncoupledEdgeResolventCLM hvmin hl0 hl_bdd hcoeff lam f ∈
          EdgeACDomain J l vmin vmax,
        edgeTraceZero hl ⟨_, hRf⟩ = 0 ∧
        lam • uncoupledEdgeResolventCLM hvmin hl0 hl_bdd hcoeff lam f -
          edgeTransportOp hl hcoeff ⟨_, by rw [edgeTransportOp_domain]; exact hRf⟩ = f) ∧
    (∀ w : EdgeACDomain J l vmin vmax, edgeTraceZero hl w = 0 →
      lam • (w : EdgeSpace J l vmin vmax) -
        edgeTransportOp hl hcoeff ⟨w.1, by rw [edgeTransportOp_domain]; exact w.2⟩ = 0 →
      w.1 = 0) := by
  let hl0 : ∀ j : J, 0 ≤ l j := fun j ↦ (hl j).le
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_m : ℝ := (|lam| + max |γ₁| |γ₂|) / vmin
  have hq_int_v : ∀ j : J, ∀ᵐ v ∂(velocityMeasure vmin vmax),
      IntegrableOn (fun s ↦ (lam + q j (s, v)) / v) (Set.Ioc 0 (l j)) volume := fun j ↦ by
    filter_upwards [((integrable_const C_m).mono'
      (damping_rate_meas_and_bdd hvmin hcoeff lam j).1
      ((damping_rate_meas_and_bdd hvmin hcoeff lam j).2.mono fun _ hp ↦ by
        rwa [Real.norm_eq_abs])).prod_left_ae] with v hv
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hinv_meas : ∀ j : J, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2⁻¹)
      (edgeMeasure (l j) vmin vmax) := fun _ ↦
    (ContinuousOn.aestronglyMeasurable
      (continuousOn_id.inv₀ fun v (hv : v ∈ Set.Icc vmin vmax) ↦ (hvmin.trans_le hv.1).ne')
      measurableSet_Icc).comp_snd
  have hinv_bdd : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax), |p.2⁻¹| ≤ vmin⁻¹ := fun j ↦
    (ae_edge_of_ae_velocity (lj := l j) (ae_restrict_mem measurableSet_Icc)).mono fun p hpv ↦ by
      rw [abs_of_pos (inv_pos.mpr (hvmin.trans_le hpv.1))]; exact inv_anti₀ hvmin hpv.1
  let T_inv := edgeMultiplierCLM (fun _ p ↦ p.2⁻¹) hinv_meas vmin⁻¹ (by positivity) hinv_bdd
  let T_q := edgeMultiplierCLM (fun j p ↦ (lam + q j p) / p.2)
    (fun j ↦ (damping_rate_meas_and_bdd hvmin hcoeff lam j).1) C_m (by positivity)
    (fun j ↦ (damping_rate_meas_and_bdd hvmin hcoeff lam j).2)
  refine ⟨fun f ↦ ?_, fun w hw0 hker ↦ ?_⟩
  · let Rf := uncoupledEdgeResolventCLM hvmin hl0 hl_bdd hcoeff lam f
    let df := T_inv f - T_q Rf
    have hdf_ae : ∀ j : J, (df j : ℝ × ℝ → ℝ) =ᵐ[edgeMeasure (l j) vmin vmax]
        fun p ↦ p.2⁻¹ * f j p - ((lam + q j p) / p.2) * Rf j p := fun j ↦ by
      have hcoord : df j = T_inv f j - T_q Rf j := rfl
      rw [hcoord]
      filter_upwards [Lp.coeFn_sub (T_inv f j) (T_q Rf j),
        edgeMultiplierCLM_coeFn (fun _ p ↦ p.2⁻¹) hinv_meas vmin⁻¹ (by positivity) hinv_bdd f j,
        edgeMultiplierCLM_coeFn (fun k p ↦ (lam + q k p) / p.2) _ C_m (by positivity) _ Rf j]
        with p hsub hf_p hRf_p
      rw [hsub, Pi.sub_apply, hf_p, hRf_p]
    have hb_int_v : ∀ j : J, ∀ᵐ v ∂(velocityMeasure vmin vmax),
        IntegrableOn
          (fun y ↦ v⁻¹ * Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, v)) / v) * f j (y, v))
          (Set.Ioc 0 (l j)) volume := fun j ↦ by
      let C_e := Real.exp ((1 : ℝ) * (C_m * max 0 (lSup l)))
      have hm_in_bdd : ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
          |p.2⁻¹ * Real.exp (1 * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2)| ≤
            vmin⁻¹ * C_e := by
        filter_upwards [(expKernel_meas_and_bdd hvmin hl_bdd hcoeff 1 lam j).2,
          ae_edge_of_ae_velocity (lj := l j) (ae_restrict_mem measurableSet_Icc)] with p hexp hpv
        rw [abs_one] at hexp
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hvmin.trans_le hpv.1))]
        exact mul_le_mul (inv_anti₀ hvmin hpv.1) hexp (abs_nonneg _) (inv_nonneg.mpr hvmin.le)
      let M_in := mulL1CLM
        (fun p : ℝ × ℝ ↦ p.2⁻¹ * Real.exp (1 * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2))
        ((hinv_meas j).mul (expKernel_meas_and_bdd hvmin hl_bdd hcoeff 1 lam j).1)
        (vmin⁻¹ * C_e) (by positivity) hm_in_bdd
      filter_upwards [ae_velocity_integrable_slice (M_in (f j)),
        ae_slice_ae_of_ae_prod (mulL1CLM_coeFn
          (fun p : ℝ × ℝ ↦ p.2⁻¹ * Real.exp (1 * ∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2))
          ((hinv_meas j).mul (expKernel_meas_and_bdd hvmin hl_bdd hcoeff 1 lam j).1)
          (vmin⁻¹ * C_e) (by positivity) hm_in_bdd (f j))] with v hint hae
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hint ⊢
      exact hint.congr (hae.mono fun y hy ↦ by dsimp only; rw [hy, one_mul])
    have hrep : IsEdgeACRep Rf 0 df := fun j ↦ by
      filter_upwards [uncoupledEdgeResolventCLM_coeFn hvmin hl0 hl_bdd hcoeff lam f j,
        ae_edge_of_ae_velocity (lj := l j) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax)),
        ae_edge_of_ae_velocity (lj := l j) (ae_slice_ae_of_ae_prod (hdf_ae j)),
        ae_edge_of_ae_velocity (lj := l j)
          (ae_slice_ae_of_ae_prod
            (uncoupledEdgeResolventCLM_coeFn hvmin hl0 hl_bdd hcoeff lam f j)),
        ae_edge_of_ae_velocity (lj := l j) (hq_int_v j),
        ae_edge_of_ae_velocity (lj := l j) (hb_int_v j),
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)]
        with p hRf_p hz0 hdf_sl hRf_sl hqv hbv hpin
      have hsub : Set.Ioc 0 p.1 ⊆ Set.Icc 0 (l j) := fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩
      change Rf j p = (0 : JunctionSpace J vmin vmax) j p.2 + ∫ y in Set.Ioc 0 p.1, df j (y, p.2)
      rw [show (0 : JunctionSpace J vmin vmax) j p.2 = 0 from hz0, zero_add]
      have hftc := exp_integral_mul_primitive_eq (hl j).le
        (a := fun s ↦ -((lam + q j (s, p.2)) / p.2)) hqv.neg hbv ⟨le_rfl, (hl j).le⟩
        ⟨hpin.1.le, hpin.2.le⟩
      simp only [intervalIntegral.integral_of_le hpin.1.le] at hftc
      have hvol_eq : ∀ z : ℝ, z ∈ Set.Icc 0 (l j) →
          Real.exp (∫ y in Set.Ioc 0 z, -((lam + q j (y, p.2)) / p.2)) *
            (∫ y in Set.Ioc 0 z,
              p.2⁻¹ * Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) * f j (y, p.2)) =
          p.2⁻¹ * ∫ y in Set.Ioc 0 z,
            Real.exp (-∫ s in Set.Ioc y z, (lam + q j (s, p.2)) / p.2) * f j (y, p.2) := by
        intro z hz
        rw [integral_neg, ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        have hsp : (∫ s in Set.Ioc 0 z, (lam + q j (s, p.2)) / p.2) =
            (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) +
              ∫ s in Set.Ioc y z, (lam + q j (s, p.2)) / p.2 := by
          rw [← Ioc_union_Ioc_eq_Ioc hy.1.le hy.2,
            setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hqv.mono_set (Ioc_subset_Ioc_right (hy.2.trans hz.2)))
              (hqv.mono_set (fun _ hs ↦ ⟨hy.1.trans hs.1, hs.2.trans hz.2⟩))]
        have hexp : Real.exp (-∫ s in Set.Ioc 0 z, (lam + q j (s, p.2)) / p.2) *
            Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) =
            Real.exp (-∫ s in Set.Ioc y z, (lam + q j (s, p.2)) / p.2) := by
          rw [← Real.exp_add]; congr 1; rw [hsp]; ring
        calc Real.exp (-∫ s in Set.Ioc 0 z, (lam + q j (s, p.2)) / p.2) *
              (p.2⁻¹ * Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) * f j (y, p.2))
            = p.2⁻¹ * ((Real.exp (-∫ s in Set.Ioc 0 z, (lam + q j (s, p.2)) / p.2) *
                Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2)) * f j (y, p.2)) := by
              ring
          _ = _ := by rw [hexp]
      rw [hRf_p, ← hvol_eq p.1 ⟨hpin.1.le, hpin.2.le⟩, hftc,
        restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc hsub]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hdf_sl, ae_restrict_of_ae hRf_sl,
        ae_restrict_mem measurableSet_Ioc] with y hdf_y hRf_y hy_in
      simp only [intervalIntegral.integral_of_le hy_in.1.le]
      have hterm1 : -((lam + q j (y, p.2)) / p.2) *
            Real.exp (∫ s in Set.Ioc 0 y, -((lam + q j (s, p.2)) / p.2)) *
            (∫ s in Set.Ioc 0 y,
              p.2⁻¹ * Real.exp (∫ u in Set.Ioc 0 s, (lam + q j (u, p.2)) / p.2) * f j (s, p.2)) =
          -((lam + q j (y, p.2)) / p.2) * Rf j (y, p.2) := by
        rw [mul_assoc, hvol_eq y ⟨hy_in.1.le, hy_in.2.trans hpin.2.le⟩, ← hRf_y]
      have hterm2 : Real.exp (∫ s in Set.Ioc 0 y, -((lam + q j (s, p.2)) / p.2)) *
            (p.2⁻¹ * Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) * f j (y, p.2)) =
          p.2⁻¹ * f j (y, p.2) := by
        rw [integral_neg, Real.exp_neg]
        calc (Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2))⁻¹ *
              (p.2⁻¹ * Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) * f j (y, p.2))
            = p.2⁻¹ * ((Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2))⁻¹ *
                Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2)) * f j (y, p.2) := by
              ring
          _ = p.2⁻¹ * f j (y, p.2) := by rw [inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]
      rw [hterm1, hterm2, hdf_y]; ring
    obtain ⟨hRf, htr, hder⟩ := edgeTraceZero_and_edgeDeriv_eq_of_isEdgeACRep hl hrep
    refine ⟨hRf, htr, lp.ext <| funext fun j ↦ Lp.ext_iff.mpr ?_⟩
    filter_upwards [Lp.coeFn_sub (lam • Rf j)
        ((edgeTransportOp hl hcoeff ⟨Rf, by rw [edgeTransportOp_domain]; exact hRf⟩) j),
      Lp.coeFn_smul lam (Rf j), edgeTransportOp_coeFn hl hcoeff ⟨Rf, hRf⟩ j, hdf_ae j,
      ae_edge_of_ae_velocity (lj := l j) (ae_restrict_mem measurableSet_Icc)]
      with p hsub hsm htop hdf_p hpv
    have hv_ne : p.2 ≠ 0 := (hvmin.trans_le hpv.1).ne'
    change (lam • Rf j - (edgeTransportOp hl hcoeff _) j) p = f j p
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, htop,
      show edgeDeriv hl ⟨Rf, hRf⟩ = df from hder, hdf_p]
    field_simp [hv_ne]; ring
  · refine lp.ext <| funext fun j ↦ Lp.ext_iff.mpr ?_
    have hzero_ae : ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
        p.2 * edgeDeriv hl w j p + (lam + q j p) * w.1 j p = 0 := by
      have hkj : (lam • w.1 j -
          (edgeTransportOp hl hcoeff ⟨w.1, by rw [edgeTransportOp_domain]; exact w.2⟩) j) = 0 :=
        congrArg (fun x : EdgeSpace J l vmin vmax ↦ x j) hker
      filter_upwards [Lp.coeFn_sub (lam • w.1 j)
          ((edgeTransportOp hl hcoeff ⟨w.1, by rw [edgeTransportOp_domain]; exact w.2⟩) j),
        Lp.coeFn_smul lam (w.1 j), edgeTransportOp_coeFn hl hcoeff w j,
        hkj ▸ Lp.coeFn_zero ℝ 1 (edgeMeasure (l j) vmin vmax)] with p hsub hsm htop hz
      rw [Pi.zero_apply] at hz; rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, htop] at hz
      linarith
    have hw_rep : (w.1 j : ℝ × ℝ → ℝ) =ᵐ[edgeMeasure (l j) vmin vmax]
        fun p ↦ ∫ s in Set.Ioc 0 p.1, edgeDeriv hl w j (s, p.2) := by
      filter_upwards [isEdgeACRep_edgeTraceZero_edgeDeriv hl w j,
        ae_edge_of_ae_velocity (lj := l j) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax))]
        with p hp hz0
      rw [hp, hw0, show (0 : JunctionSpace J vmin vmax) j p.2 = 0 from hz0, zero_add]
    filter_upwards [hw_rep, Lp.coeFn_zero ℝ 1 (edgeMeasure (l j) vmin vmax),
      ae_edge_of_ae_velocity (lj := l j) (ae_slice_ae_of_ae_prod hw_rep),
      ae_edge_of_ae_velocity (lj := l j) (ae_slice_ae_of_ae_prod hzero_ae),
      ae_edge_of_ae_velocity (lj := l j) (hq_int_v j),
      ae_edge_of_ae_velocity (lj := l j) (ae_velocity_integrable_slice (edgeDeriv hl w j)),
      ae_edge_of_ae_velocity (lj := l j) (ae_restrict_mem measurableSet_Icc),
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem isOpen_Ioo.measurableSet)]
      with p hw_p h0p hw_sl hz_sl hqv hdwv hpv hpin
    have hv_ne : p.2 ≠ 0 := (hvmin.trans_le hpv.1).ne'
    have hftc := exp_integral_mul_primitive_eq (hl j).le hqv hdwv ⟨le_rfl, (hl j).le⟩
      ⟨hpin.1.le, hpin.2.le⟩
    simp only [intervalIntegral.integral_of_le hpin.1.le] at hftc
    have hrhs0 : (∫ y in Set.Ioc 0 p.1,
        (((lam + q j (y, p.2)) / p.2) *
            Real.exp (∫ s in (0 : ℝ)..y, (lam + q j (s, p.2)) / p.2) *
            (∫ s in (0 : ℝ)..y, edgeDeriv hl w j (s, p.2)) +
          Real.exp (∫ s in (0 : ℝ)..y, (lam + q j (s, p.2)) / p.2) *
            edgeDeriv hl w j (y, p.2))) = 0 := by
      rw [restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc
        (fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩)]
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [ae_restrict_of_ae hw_sl, ae_restrict_of_ae hz_sl,
        ae_restrict_mem measurableSet_Ioc] with y hwy hzy hy_in
      simp only [intervalIntegral.integral_of_le hy_in.1.le, ← hwy]
      have hode :
          ((lam + q j (y, p.2)) / p.2) * w.1 j (y, p.2) + edgeDeriv hl w j (y, p.2) = 0 := by
        field_simp [hv_ne]; linarith
      let Ey := Real.exp (∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2)
      calc ((lam + q j (y, p.2)) / p.2) * Ey * w.1 j (y, p.2) + Ey * edgeDeriv hl w j (y, p.2)
          = Ey * (((lam + q j (y, p.2)) / p.2) * w.1 j (y, p.2) + edgeDeriv hl w j (y, p.2)) := by
            ring
        _ = 0 := by rw [hode, mul_zero]
    rw [hrhs0] at hftc
    have hI0 := (mul_eq_zero.mp hftc).resolve_left (Real.exp_ne_zero _)
    change w.1 j p = (0 : ↥(MeasureTheory.Lp ℝ 1 (edgeMeasure (l j) vmin vmax))) p
    rw [hw_p, hI0, h0p, Pi.zero_apply]

private lemma historyResolvent_right_and_inj {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ) :
    let hr0 : ∀ j : J, 0 ≤ r j := fun j ↦ (hr j).le
    (∀ φ : HistorySpace J r vmin vmax,
      ∃ hRφ : uncoupledHistoryResolventCLM hr0 hr_bdd lam φ ∈ HistoryACDomain J r vmin vmax,
        historyTraceZero hr ⟨_, hRφ⟩ = 0 ∧
        lam • uncoupledHistoryResolventCLM hr0 hr_bdd lam φ -
          historyShiftOp hr ⟨_, by rw [historyShiftOp_domain]; exact hRφ⟩ = φ) ∧
    (∀ w : HistoryACDomain J r vmin vmax, historyTraceZero hr w = 0 →
      lam • (w : HistorySpace J r vmin vmax) -
        historyShiftOp hr ⟨w.1, by rw [historyShiftOp_domain]; exact w.2⟩ = 0 →
      w.1 = 0) := by
  let hr0 : ∀ j : J, 0 ≤ r j := fun j ↦ (hr j).le
  refine ⟨fun φ ↦ ?_, fun w hw0 hker ↦ ?_⟩
  · let Rφ := uncoupledHistoryResolventCLM hr0 hr_bdd lam φ
    let dφ := lam • Rφ - φ
    have hdφ_ae : ∀ j : J, (dφ j : ℝ × ℝ → ℝ) =ᵐ[historyMeasure (r j) vmin vmax]
        fun p ↦ lam * Rφ j p - φ j p := fun j ↦ by
      filter_upwards [Lp.coeFn_sub (lam • Rφ j) (φ j), Lp.coeFn_smul lam (Rφ j)] with p hsub hsm
      change (lam • Rφ j - φ j) p = _; rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
    have hb_int_v : ∀ j : J, ∀ᵐ v ∂(velocityMeasure vmin vmax),
        IntegrableOn (fun σ ↦ -Real.exp ((-lam) * σ) * φ j (σ, v))
          (Set.Ioc (-(r j)) 0) volume := fun j ↦ by
      let C_exp := Real.exp (|lam| * max 0 (rSup r))
      have hm_bdd : ∀ᵐ p ∂(historyMeasure (r j) vmin vmax),
          |Real.exp ((-lam) * p.1)| ≤ C_exp := by
        simpa only [abs_neg] using ae_hist_exp_bdd (vmin := vmin) (vmax := vmax) hr_bdd (-lam) j
      let M_in := mulL1CLM (fun p : ℝ × ℝ ↦ Real.exp ((-lam) * p.1)) (by fun_prop) C_exp
        (Real.exp_nonneg _) hm_bdd
      filter_upwards [ae_velocity_integrable_slice (M_in (φ j)),
        ae_slice_ae_of_ae_prod (mulL1CLM_coeFn (fun p : ℝ × ℝ ↦ Real.exp ((-lam) * p.1))
          (by fun_prop) C_exp (Real.exp_nonneg _) hm_bdd (φ j))] with v hint hae
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hint ⊢
      exact hint.neg.congr (hae.mono fun σ hσ ↦ by
        change -(M_in (φ j) (σ, v)) = _; dsimp [M_in]; rw [hσ]; ring)
    have hrep : IsHistoryACRep Rφ 0 dφ := fun j ↦ by
      filter_upwards [uncoupledHistoryResolventCLM_coeFn hr0 hr_bdd lam φ j,
        ae_history_of_ae_velocity (rj := r j) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax)),
        ae_history_of_ae_velocity (rj := r j) (ae_slice_ae_of_ae_prod (hdφ_ae j)),
        ae_history_of_ae_velocity (rj := r j)
          (ae_slice_ae_of_ae_prod (uncoupledHistoryResolventCLM_coeFn hr0 hr_bdd lam φ j)),
        ae_history_of_ae_velocity (rj := r j) (hb_int_v j),
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)]
        with p hRφ_p hz0 hdφ_sl hRφ_sl hbv hpin
      have hsub : Set.Ioc p.1 0 ⊆ Set.Icc (-(r j)) 0 := fun _ hσ ↦ ⟨hpin.1.le.trans hσ.1.le, hσ.2⟩
      change Rφ j p = (0 : JunctionSpace J vmin vmax) j p.2 - ∫ σ in Set.Ioc p.1 0, dφ j (σ, p.2)
      rw [show (0 : JunctionSpace J vmin vmax) j p.2 = 0 from hz0, zero_sub]
      have hftc := exp_integral_mul_primitive_eq (neg_nonpos.mpr (hr j).le)
        (a := fun _ ↦ lam) (integrableOn_const (by simp)) hbv
        ⟨neg_nonpos.mpr (hr j).le, le_rfl⟩ ⟨hpin.1.le, hpin.2.le⟩
      have hint_const : ∀ z : ℝ, (∫ _ in (0 : ℝ)..z, lam) = lam * z := fun _ ↦ by
        simp [smul_eq_mul, mul_comm]
      have hvol_eq : ∀ z : ℝ, z ≤ 0 →
          Real.exp (∫ _ in (0 : ℝ)..z, lam) *
            (∫ y in (0 : ℝ)..z, -Real.exp ((-lam) * y) * φ j (y, p.2)) =
          ∫ σ in Set.Ioc z 0, Real.exp (lam * (z - σ)) * φ j (σ, p.2) := fun z hz ↦ by
        rw [hint_const z, intervalIntegral.integral_symm z 0, intervalIntegral.integral_of_le hz,
          show -(∫ y in Set.Ioc z 0, -Real.exp ((-lam) * y) * φ j (y, p.2)) =
            ∫ y in Set.Ioc z 0, Real.exp ((-lam) * y) * φ j (y, p.2) by
            rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun σ _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      change (uncoupledHistoryResolventCLM hr0 hr_bdd lam φ j : ℝ × ℝ → ℝ) p = _
      rw [hRφ_p, ← hvol_eq p.1 hpin.2.le, hftc, intervalIntegral.integral_symm p.1 0,
        intervalIntegral.integral_of_le hpin.2.le, neg_inj,
        restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc hsub]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hdφ_sl, ae_restrict_of_ae hRφ_sl,
        ae_restrict_mem measurableSet_Ioc] with σ hdφ_σ hRφ_σ hσ_in
      have hterm1 : lam * Real.exp (∫ _ in (0 : ℝ)..σ, lam) *
            (∫ s in (0 : ℝ)..σ, -Real.exp ((-lam) * s) * φ j (s, p.2)) =
          lam * Rφ j (σ, p.2) := by rw [mul_assoc, hvol_eq σ hσ_in.2, ← hRφ_σ]
      have hterm2 : Real.exp (∫ _ in (0 : ℝ)..σ, lam) *
            (-Real.exp ((-lam) * σ) * φ j (σ, p.2)) = -φ j (σ, p.2) := by
        rw [hint_const σ]
        calc Real.exp (lam * σ) * (-Real.exp ((-lam) * σ) * φ j (σ, p.2))
            = -(Real.exp (lam * σ) * Real.exp (-(lam * σ))) * φ j (σ, p.2) := by ring_nf
          _ = -φ j (σ, p.2) := by
              rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _), neg_one_mul]
      rw [hterm1, hterm2, hdφ_σ]; ring
    obtain ⟨hRφ, htr, hder⟩ := historyTraceZero_and_historyDeriv_eq_of_isHistoryACRep hr hrep
    refine ⟨hRφ, htr, ?_⟩
    rw [historyShiftOp_apply hr ⟨Rφ, hRφ⟩, hder]; dsimp [dφ]; abel
  · refine lp.ext <| funext fun j ↦ Lp.ext_iff.mpr ?_
    have hzero_ae : ∀ᵐ p ∂(historyMeasure (r j) vmin vmax),
        lam * w.1 j p - historyDeriv hr w j p = 0 := by
      rw [historyShiftOp_apply hr w] at hker
      have hkj : lam • w.1 j - historyDeriv hr w j = 0 :=
        congrArg (fun x : HistorySpace J r vmin vmax ↦ x j) hker
      filter_upwards [Lp.coeFn_sub (lam • w.1 j) (historyDeriv hr w j),
        Lp.coeFn_smul lam (w.1 j), hkj ▸ Lp.coeFn_zero ℝ 1 (historyMeasure (r j) vmin vmax)]
        with p hsub hsm hz
      rw [Pi.zero_apply] at hz; rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul] at hz
      exact hz
    have hw_rep : (w.1 j : ℝ × ℝ → ℝ) =ᵐ[historyMeasure (r j) vmin vmax]
        fun p ↦ -∫ σ in Set.Ioc p.1 0, historyDeriv hr w j (σ, p.2) := by
      filter_upwards [isHistoryACRep_historyTraceZero_historyDeriv hr w j,
        ae_history_of_ae_velocity (rj := r j) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax))]
        with p hp hz0
      rw [hp, hw0, show (0 : JunctionSpace J vmin vmax) j p.2 = 0 from hz0, zero_sub]
    filter_upwards [hw_rep, Lp.coeFn_zero ℝ 1 (historyMeasure (r j) vmin vmax),
      ae_history_of_ae_velocity (rj := r j) (ae_slice_ae_of_ae_prod hw_rep),
      ae_history_of_ae_velocity (rj := r j) (ae_slice_ae_of_ae_prod hzero_ae),
      ae_history_of_ae_velocity (rj := r j) (ae_velocity_integrable_slice (historyDeriv hr w j)),
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem isOpen_Ioo.measurableSet)]
      with p hw_p h0p hw_sl hz_sl hdwv hpin
    have hftc := exp_integral_mul_primitive_eq (neg_nonpos.mpr (hr j).le)
      (a := fun _ ↦ -lam) (integrableOn_const (by simp)) hdwv
      ⟨neg_nonpos.mpr (hr j).le, le_rfl⟩ ⟨hpin.1.le, hpin.2.le⟩
    have hrhs0 : (∫ y in (0 : ℝ)..p.1,
        ((-lam) * Real.exp (∫ _ in (0 : ℝ)..y, -lam) *
            (∫ s in (0 : ℝ)..y, historyDeriv hr w j (s, p.2)) +
          Real.exp (∫ _ in (0 : ℝ)..y, -lam) * historyDeriv hr w j (y, p.2))) = 0 := by
      rw [intervalIntegral.integral_symm p.1 0, intervalIntegral.integral_of_le hpin.2.le,
        restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc
          (fun _ hσ ↦ ⟨hpin.1.le.trans hσ.1.le, hσ.2⟩)]
      refine neg_eq_zero.mpr
        ((integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _))
      filter_upwards [ae_restrict_of_ae hw_sl, ae_restrict_of_ae hz_sl,
        ae_restrict_mem measurableSet_Ioc] with σ hw_σ hz_σ hσ_in
      have hsym : (∫ s in (0 : ℝ)..σ, historyDeriv hr w j (s, p.2)) = w.1 j (σ, p.2) := by
        rw [intervalIntegral.integral_symm σ 0, intervalIntegral.integral_of_le hσ_in.2, ← hw_σ]
      rw [hsym, show historyDeriv hr w j (σ, p.2) = lam * w.1 j (σ, p.2) by linarith]; ring
    rw [hrhs0] at hftc
    have hI0 := (mul_eq_zero.mp hftc).resolve_left (Real.exp_ne_zero _)
    rw [intervalIntegral.integral_symm p.1 0, intervalIntegral.integral_of_le hpin.2.le] at hI0
    change w.1 j p = (0 : ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax))) p
    rw [hw_p, hI0, h0p, Pi.zero_apply]

/-- `uncoupledNetworkResolventCLM ... lam` is the exact resolvent of
$A_0 = \mathrm{kerOp}\,\tilde{A}\,G$ at **every** $\lambda \in \mathbb{R}$. -/
theorem isResolventAt_uncoupledNetworkOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    LinearPMap.IsResolventAt
      (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)) lam
      (uncoupledNetworkResolventCLM hvmin (fun j ↦ (hl j).le) hl_bdd
        (fun j ↦ (hr j).le) hr_bdd hcoeff lam) := by
  obtain ⟨he_r, he_inj⟩ := edgeResolvent_right_and_inj hvmin hl hl_bdd hcoeff lam
  obtain ⟨hh_r, hh_inj⟩ := historyResolvent_right_and_inj (vmin := vmin) (vmax := vmax)
    hr hr_bdd lam
  let R₀ := uncoupledNetworkResolventCLM hvmin (fun j ↦ (hl j).le) hl_bdd
    (fun j ↦ (hr j).le) hr_bdd hcoeff lam
  have hdom : ∀ z : NetworkStateSpace J l r vmin vmax,
      R₀ z ∈ (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).domain := fun z ↦ by
    obtain ⟨hRe, htr_e, _⟩ := he_r z.fst
    obtain ⟨hRθ, htr_θ, _⟩ := hh_r z.snd
    rw [mem_kerOp_domain_iff]
    refine ⟨(mem_networkMaxOp_domain_iff hl hr hcoeff _).mpr ⟨hRe, hRθ⟩, ?_⟩
    rw [networkTraceG_apply]
    exact WithLp.ofLp_injective 1 <| Prod.ext htr_e htr_θ
  have hright : ∀ z : NetworkStateSpace J l r vmin vmax,
      lam • R₀ z - kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
        ⟨R₀ z, hdom z⟩ = z := fun z ↦ by
    obtain ⟨_, _, hact_e⟩ := he_r z.fst
    obtain ⟨_, _, hact_θ⟩ := hh_r z.snd
    rw [kerOp_apply, networkMaxOp_apply]
    exact WithLp.ofLp_injective 1 <| Prod.ext hact_e hact_θ
  refine ⟨hdom, hright, fun w ↦ ?_⟩
  let z₀ : NetworkStateSpace J l r vmin vmax :=
    lam • w.1 - kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff) w
  let u : NetworkStateSpace J l r vmin vmax := R₀ z₀ - w.1
  have hu_dom : u ∈ (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).domain :=
    Submodule.sub_mem _ (hdom z₀) w.2
  have hu_ker : lam • u - kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
      ⟨u, hu_dom⟩ = 0 := by
    let A₀ := kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)
    have hmap : A₀ ⟨u, hu_dom⟩ = A₀ ⟨R₀ z₀, hdom z₀⟩ - A₀ w := by
      have hsub : (⟨u, hu_dom⟩ : A₀.domain) = ⟨R₀ z₀, hdom z₀⟩ - w := Subtype.ext rfl
      rw [hsub]; exact A₀.map_sub ⟨R₀ z₀, hdom z₀⟩ w
    change lam • u - A₀ ⟨u, hu_dom⟩ = 0
    rw [hmap]
    have hval : lam • u - (A₀ ⟨R₀ z₀, hdom z₀⟩ - A₀ w) =
        (lam • R₀ z₀ - A₀ ⟨R₀ z₀, hdom z₀⟩) - z₀ := by
      dsimp [u, z₀, A₀]; rw [smul_sub]; abel
    rw [hval, hright z₀, sub_self]
  obtain ⟨hu_max, hu_tr⟩ := (mem_kerOp_domain_iff _ _).mp hu_dom
  have hu_doms := (mem_networkMaxOp_domain_iff hl hr hcoeff u).mp hu_max
  rw [networkTraceG_apply] at hu_tr
  rw [kerOp_apply, networkMaxOp_apply] at hu_ker
  exact sub_eq_zero.mp <| WithLp.ofLp_injective 1 <| Prod.ext
    (he_inj ⟨u.fst, hu_doms.1⟩ (congrArg WithLp.fst hu_tr) (congrArg WithLp.fst hu_ker))
    (hh_inj ⟨u.snd, hu_doms.2⟩ (congrArg WithLp.snd hu_tr) (congrArg WithLp.snd hu_ker))

/-- Every $\lambda \in \mathbb{R}$ belongs to the resolvent set of
$A_0 = \mathrm{kerOp}\,\tilde{A}\,G$. -/
theorem mem_resolventSet_uncoupledNetworkOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    lam ∈ (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).resolventSet :=
  (isResolventAt_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam).mem_resolventSet

/-- Explicit formula for the resolvent of $A_0 = \mathrm{kerOp}\,\tilde{A}\,G$. -/
theorem resolvent_uncoupledNetworkOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)).resolvent lam =
      uncoupledNetworkResolventCLM hvmin (fun j ↦ (hl j).le) hl_bdd
        (fun j ↦ (hr j).le) hr_bdd hcoeff lam :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff lam)

/-- Spectral bound of the uncoupled kinetic network operator $A_0$ is $-\infty$. -/
theorem spectralBound_uncoupledNetworkOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) :
    spectralBound (kerOp (networkMaxOp hl hr hcoeff) (networkTraceG hl hr hcoeff)) = ⊥ := by
  rw [spectralBound_def, sSup_eq_bot]
  rintro _ ⟨μ, hμ, rfl⟩
  exact False.elim ((LinearPMap.mem_spectrum_iff _ μ).mp hμ
    (mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff μ))

end Papers.arxiv_2604_11031

end
