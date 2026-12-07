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


public import Papers.arxiv_2606_03383.Acceleration
public import Papers.arxiv_2606_03383.UniformExample
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.NumberTheory.Real.Irrational

/-!
# Source Statement Discrepancy Counterexamples

Compiling counterexamples under standard Lean axioms for the six repairable statement discrepancies
documented in `Papers/arxiv-2606.03383/README.md` (`## Formalization Notes`) for Kaiser–Sutter
(`arXiv:2606.03383v2`).
-/

public section
noncomputable section
namespace Papers.arxiv_2606_03383

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Shared Calculus and Dirac-Measure Helpers -/
private def absRpowDeriv (p x : ℝ) : ℝ := p * (if 0 ≤ x then 1 else -1) * |x| ^ (p - 1)
private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (absRpowDeriv p x) x := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (((Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hx).ne')).comp x
      (hasDerivAt_neg x)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hx] with y hy; simp [abs_of_neg hy])).congr_deriv (by
      simp only [absRpowDeriv, not_le.mpr hx, ↓reduceIte, abs_of_neg hx]; ring)
  · rw [hasDerivAt_iff_tendsto_slope_zero,
      show absRpowDeriv p 0 = 0 by simp [absRpowDeriv, Real.zero_rpow hp1.ne']]
    refine squeeze_zero_norm' ?_ (by simpa [Real.zero_rpow hp1.ne'] using
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs, smul_eq_mul, zero_add, abs_zero, Real.zero_rpow (by linarith), sub_zero,
      abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p), ← Real.rpow_neg_one,
      ← Real.rpow_add (abs_pos.mpr ht), show -1 + p = p - 1 by ring]
  · refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y hy; rw [abs_of_pos hy])).congr_deriv (by
      simp only [absRpowDeriv, hx.le, ↓reduceIte, abs_of_pos hx]; ring)
private lemma continuous_absRpowDeriv {p : ℝ} (hp : 1 < p) : Continuous (absRpowDeriv p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hb : Continuous (fun x : ℝ ↦ p * |x| ^ (p - 1)) :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le)
  rw [continuous_iff_continuousAt]; intro x; rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine hb.neg.continuousAt.congr ?_; filter_upwards [Iio_mem_nhds hx] with y hy
    simp only [absRpowDeriv, Pi.neg_apply, not_le.mpr hy, ↓reduceIte]; ring
  · rw [ContinuousAt, show absRpowDeriv p 0 = 0 by simp [absRpowDeriv, Real.zero_rpow hp1.ne']]
    refine squeeze_zero_norm (fun y ↦ ?_) (by simpa [Real.zero_rpow hp1.ne'] using hb.tendsto 0)
    simp only [Real.norm_eq_abs, absRpowDeriv, abs_mul, abs_of_pos (by linarith : 0 < p),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) (p - 1))]; split_ifs <;> simp
  · refine hb.continuousAt.congr ?_; filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [absRpowDeriv, hy.le, ↓reduceIte]; ring
private lemma abs_rpow_convex_comb {p : ℝ} (hp : 1 < p) (x y : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 - t) * x + t * y| ^ p ≤ (1 - t) * |x| ^ p + t * |y| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]))
    (by linarith)).trans (by
      simpa only [smul_eq_mul] using (convexOn_rpow hp.le).2 (abs_nonneg x) (abs_nonneg y)
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t))
private lemma isC1ConvexOn_absRpow {p : ℝ} (hp : 1 < p) :
    IsC1ConvexOn Set.univ (fun x : ℝ ↦ |x| ^ p) (absRpowDeriv p) :=
  isC1ConvexOn_of_hasFDerivAt isClosed_univ
    (fun x _ ↦ by convert (hasDerivAt_abs_rpow hp x).hasFDerivAt using 1; ext; simp)
    (continuous_absRpowDeriv hp).continuousOn
    (fun x _ y _ t ht0 ht1 _ ↦ by simpa [smul_eq_mul] using abs_rpow_convex_comb hp x y ht0 ht1)
private lemma dirac_ge_one {S : Set Unit} (h : () ∈ S) :
    ENNReal.ofReal (1 - 0) ≤ (Measure.dirac () : Measure Unit) S := by
  rw [sub_zero, ENNReal.ofReal_one,
    show S = Set.univ by ext ⟨⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ h⟩, measure_univ]
private lemma mem_of_dirac_ge_one {S : Set Unit}
    (h : ENNReal.ofReal 1 ≤ (Measure.dirac () : Measure Unit) S) : () ∈ S := by
  by_contra hnm; rw [show (Measure.dirac () : Measure Unit) S = 0 by simp [hnm]] at h; norm_num at h
section DiracHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma dirac_assumpUnifDomainExt (D : ConvexBody H) :
    AssumpUnifDomainExt (Measure.dirac () : Measure Unit) (fun _ _ ↦ D) D D Set.univ 0 :=
  assumpUnifDomainExt_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, subset_rfl, Set.subset_univ _,
    dirac_ge_one <| by simp [mem_eventNPlus_iff]⟩
private lemma dirac_assumpDomainRate (D : ConvexBody H) :
    AssumpDomainRate (Measure.dirac () : Measure Unit) (fun _ _ ↦ D) D 0 1 0 1 :=
  assumpDomainRate_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_lt_one, le_rfl⟩, le_rfl, zero_lt_one,
    dirac_ge_one <| by
      simp only [mem_eventDomainRate_iff, dist_self, Real.rpow_one, one_mul, add_zero]
      exact fun n _ ↦ (fwStepSize_pos n).le⟩
private lemma dirac_assumpGradRate {E : ConvexBody H} (fE : C1Convex E) :
    AssumpGradRate (Measure.dirac () : Measure Unit) (fun _ _ ↦ fE) fE 0 1 0 1 :=
  assumpGradRate_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_lt_one, le_rfl⟩, le_rfl, zero_lt_one,
    dirac_ge_one <| by
      simp only [mem_eventGradRate_iff, gradDist_def, sub_self, norm_zero, Real.rpow_one, one_mul,
        add_zero]
      exact fun n _ ↦ (fwStepSize_pos n).le⟩
private lemma dirac_assumpInnerDomain (D : ConvexBody H) :
    AssumpInnerDomain (Measure.dirac () : Measure Unit) (fun _ _ ↦ D) D 0 :=
  assumpInnerDomain_iff.mpr ⟨⟨le_rfl, zero_le_one⟩,
    dirac_ge_one <| by simp [mem_eventInnerContainment_iff]⟩
end DiracHelpers

/-! ### 1. Discrepancy 1: Unsquared Denominator in `THM:hoeffdingInequality` -/
/-- Refutation of the literal printed one-sided Hoeffding bound (`THM:hoeffdingInequality`,
`EQ:hoeffdingInequality`, Appendix B.4) whose denominator omits the square on $(b_i - a_i)$:
for $n = 1$, $Y_1 \sim \mathrm{Unif}\{0, 2\}$, $a_1 = 0$, $b_1 = 2$, $\varepsilon = 1$, the LHS
is $1/2$ while the printed RHS is $e^{-1} < 1/2$. -/
theorem counterexample_hoeffding_unsquared :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (Y : Fin 1 → Bool → ℝ) (a b : Fin 1 → ℝ) (ε : ℝ),
      0 < ε ∧ (∀ i, Measurable (Y i)) ∧ iIndepFun Y P ∧
      (∀ i ω, a i ≤ Y i ω ∧ Y i ω ≤ b i) ∧ (∀ i, a i < b i) ∧
      ¬ (P {ω | ∑ i : Fin 1, (Y i ω - ∫ u, Y i u ∂P) ≥ ε} ≤
        ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i : Fin 1, (b i - a i)))) := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
  let Y : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 2 else 0
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  refine ⟨P, hP, Y, fun _ ↦ 0, fun _ ↦ 2, 1, zero_lt_one, fun _ ↦ measurable_of_countable _, ?_,
    fun _ ω ↦ by cases ω <;> simp [Y], fun _ ↦ by norm_num, ?_⟩
  · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets _
    by_cases hs : s = ∅
    · subst hs; rw [show (⋂ i ∈ (∅ : Finset (Fin 1)), Y i ⁻¹' sets i) = Set.univ by ext; simp,
        measure_univ, Finset.prod_empty]
    · simp [show s = {0} by ext i; fin_cases i; simpa [Finset.eq_empty_iff_forall_notMem] using hs]
  · have hint : ∫ u, Y 0 u ∂P = 1 := by
      simp only [P, Y]; rw [integral_smul_measure, integral_add_measure
        (integrable_dirac (by norm_num)) (integrable_dirac (by norm_num)),
        integral_dirac, integral_dirac]; simp [ENNReal.toReal_inv]
    have hset : {ω : Bool | ∑ i : Fin 1, (Y i ω - ∫ u, Y i u ∂P) ≥ 1} = {true} := by
      ext ω; simp only [Fin.sum_univ_one, hint, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      cases ω <;> norm_num [Y]
    have hPtrue : P {true} = ENNReal.ofReal (1 / 2) := by
      simp only [P, smul_apply, add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_singleton, smul_eq_mul]
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [hset, hPtrue]
    refine not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr ?_)
    rw [show -2 * (1 : ℝ) ^ 2 / ∑ _ : Fin 1, ((2 : ℝ) - 0) = -1 by simp,
      Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.exp_one_gt_d9]

/-! ### 2. Discrepancy 2: Omitting Finite Curvature in `THM:errorBoundWithAdditionalAssumption` -/
section Discrepancy2Triangle
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def triSet : Set E2 := {p | 0 ≤ p 1 ∧ -p 1 ≤ p 0 ∧ p 0 ≤ Real.sqrt 2 * p 1 ∧ p 1 ≤ 1}
/-- Planar triangle domain $D = \{(x, y) \in \mathbb{R}^2 : 0 \le y \le 1,\ -y \le x \le
\sqrt{2}\, y\}$ bundled as a `ConvexBody (EuclideanSpace ℝ (Fin 2))`. -/
def triBody : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := triSet
  convex' p hp q hq a b ha hb hab := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      nlinarith [hp.1, hq.1, hp.2.1, hq.2.1, hp.2.2.1, hq.2.2.1, hp.2.2.2, hq.2.2.2]
  isCompact' := by
    have hc0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    refine (isCompact_closedBall (0 : E2) 3).of_isClosed_subset
      ((isClosed_le continuous_const hc1).inter ((isClosed_le hc1.neg hc0).inter
        ((isClosed_le hc0 (continuous_const.mul hc1)).inter (isClosed_le hc1 continuous_const))))
      fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have : |p 0| ≤ 2 := abs_le.mpr ⟨by linarith [hp.1, hp.2.1, hp.2.2.2],
      by nlinarith [hp.1, hp.2.2.1, hp.2.2.2]⟩
    have : ‖p‖ ^ 2 ≤ 9 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (p 0), abs_nonneg (p 0), hp.1, hp.2.2.2]
    nlinarith [norm_nonneg p]
  nonempty' := ⟨0, by simp [triSet]⟩
/-- Membership characterization for `triBody`. -/
@[simp] theorem mem_triBody_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ triBody ↔ 0 ≤ p 1 ∧ -p 1 ≤ p 0 ∧ p 0 ≤ Real.sqrt 2 * p 1 ∧ p 1 ≤ 1 := by rfl
/-- $C^1$ convex objective $f(x, y) = \frac{10}{11} |x|^{11/10} + \frac{1}{2} y^2$. -/
def triObj (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (10 / 11 : ℝ) * |p 0| ^ (11 / 10 : ℝ) + (1 / 2 : ℝ) * (p 1) ^ 2
/-- Definitional formula for `triObj`. -/
theorem triObj_def : triObj = fun p : EuclideanSpace ℝ (Fin 2) ↦
    (10 / 11 : ℝ) * |p 0| ^ (11 / 10 : ℝ) + (1 / 2 : ℝ) * (p 1) ^ 2 := by rfl
/-- Evaluation of `triObj`. -/
@[simp] theorem triObj_apply (p : EuclideanSpace ℝ (Fin 2)) :
    triObj p = (10 / 11 : ℝ) * |p 0| ^ (11 / 10 : ℝ) + (1 / 2 : ℝ) * (p 1) ^ 2 := by rfl
/-- Gradient $\nabla f(x, y) = (\mathrm{sgn}(x) |x|^{1/10}, y)$ of `triObj`. -/
def triGrad (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(if 0 ≤ p 0 then 1 else -1) * |p 0| ^ (1 / 10 : ℝ), p 1]
/-- First coordinate of `triGrad`. -/
@[simp] theorem triGrad_zero (p : EuclideanSpace ℝ (Fin 2)) :
    triGrad p 0 = (if 0 ≤ p 0 then 1 else -1) * |p 0| ^ (1 / 10 : ℝ) := by rfl
/-- Second coordinate of `triGrad`. -/
@[simp] theorem triGrad_one (p : EuclideanSpace ℝ (Fin 2)) : triGrad p 1 = p 1 := by rfl
/-- `triObj` is `IsC1ConvexOn` all of $\mathbb{R}^2$ with gradient `triGrad`. -/
theorem isC1ConvexOn_triObj : IsC1ConvexOn Set.univ triObj triGrad := by
  have hp : (1 : ℝ) < 11 / 10 := by norm_num
  refine isC1ConvexOn_of_hasFDerivAt isClosed_univ (fun p _ ↦ ?_) ?_ fun p _ q _ t ht0 ht1 _ ↦ ?_
  · have h0 : HasDerivAt (fun x : ℝ ↦ (10 / 11 : ℝ) * |x| ^ (11 / 10 : ℝ)) (triGrad p 0) (p 0) :=
      ((hasDerivAt_abs_rpow hp (p 0)).const_mul _).congr_deriv (by
        simp only [triGrad_zero, absRpowDeriv, show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num]; ring)
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) (p 1) (p 1) :=
      ((hasDerivAt_pow 2 (p 1)).const_mul _).congr_deriv (by ring)
    have hf0 := h0.comp_hasFDerivAt p (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
    have hf1 := h1.comp_hasFDerivAt p (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
    have hsum : HasFDerivAt (fun v : E2 ↦ (10 / 11 : ℝ) * |v 0| ^ (11 / 10 : ℝ) +
        (1 / 2 : ℝ) * (v 1) ^ 2) ((triGrad p 0) • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) +
          (p 1) • (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)) p := hf0.add hf1
    refine hsum.congr_fderiv (by ext v; simp only [innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      _root_.add_apply, _root_.smul_apply, PiLp.proj_apply, smul_eq_mul, triGrad_one]; ring)
  · have hc0 : Continuous (fun p : E2 ↦ triGrad p 0) := by
      rw [show (fun p : E2 ↦ triGrad p 0) = fun p ↦ (10 / 11 : ℝ) * absRpowDeriv (11 / 10) (p 0)
        by funext p; simp only [triGrad_zero, absRpowDeriv,
          show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num]; ring]
      exact continuous_const.mul ((continuous_absRpowDeriv hp).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_)).continuousOn
    fin_cases i; exacts [hc0, PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1]
  · simp only [triObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [abs_rpow_convex_comb hp (p 0) (q 0) ht0 ht1, sq_nonneg (p 1 - q 1),
      mul_nonneg ht0 (sub_nonneg.mpr ht1)]
/-- Minimum value of `triObj` on `triBody` is $0$ (attained at $(0, 0)$). -/
theorem optVal_triObj_triBody : optVal triObj triBody = 0 := by
  have hc : ContinuousOn triObj (triBody : Set E2) :=
    isC1ConvexOn_triObj.continuousOn_val.mono (Set.subset_univ _)
  refine le_antisymm
    (by simpa [triObj_apply] using optVal_le_of_mem hc (show (0 : E2) ∈ triBody by simp)) ?_
  obtain ⟨_, _, hopt, _⟩ := exists_minimizer_optVal hc; rw [← hopt, triObj_apply]; positivity
private def triV0 : E2 := WithLp.toLp 2 ![0, 0]
private def triVL : E2 := WithLp.toLp 2 ![-1, 1]
private def triVR : E2 := WithLp.toLp 2 ![Real.sqrt 2, 1]
private lemma triVL_mem : triVL ∈ triBody := by
  change (0 : ℝ) ≤ 1 ∧ -(1 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ Real.sqrt 2 * 1 ∧ (1 : ℝ) ≤ 1
  exact ⟨by norm_num, by norm_num, by linarith [Real.sqrt_nonneg 2], le_rfl⟩
private lemma triVR_mem : triVR ∈ triBody := by
  change (0 : ℝ) ≤ 1 ∧ -(1 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ Real.sqrt 2 * 1 ∧ (1 : ℝ) ≤ 1
  exact ⟨by norm_num, by linarith [Real.sqrt_nonneg 2], by linarith, le_rfl⟩
private def triLMO (p : E2) : E2 :=
  if 0 < p 0 ∧ p 1 < (p 0) ^ (1 / 10 : ℝ) then triVL
  else if p 0 < 0 ∧ p 1 < Real.sqrt 2 * (-p 0) ^ (1 / 10 : ℝ) then triVR else triV0
private lemma triLMO_mem (p : E2) : triLMO p ∈ triBody := by
  unfold triLMO; split_ifs; exacts [triVL_mem, triVR_mem, by simp [triV0]]
private lemma triLMO_optim {p s : E2} (hp : p ∈ triBody) (hs : s ∈ triBody) :
    ⟪triLMO p, triGrad p⟫ ≤ ⟪s, triGrad p⟫ := by
  have hi : ∀ u : E2, ⟪u, triGrad p⟫ = u 0 * triGrad p 0 + u 1 * p 1 := fun u ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      triGrad_one]; ring
  rw [hi, hi]; have ⟨hy0, hxl, hxr, hy1⟩ := hs; unfold triLMO
  have hpos : ∀ h : 0 < p 0, triGrad p 0 = (p 0) ^ (1 / 10 : ℝ) := fun h ↦ by
    simp [triGrad_zero, h.le, abs_of_pos h]
  have hneg : ∀ h : p 0 < 0, triGrad p 0 = -((-p 0) ^ (1 / 10 : ℝ)) := fun h ↦ by
    simp [triGrad_zero, not_le.mpr h, abs_of_neg h]
  split_ifs with h1 h2
  · have := hpos h1.1; change (-1 : ℝ) * triGrad p 0 + 1 * p 1 ≤ _
    nlinarith [h1.2, Real.rpow_nonneg h1.1.le (1 / 10 : ℝ)]
  · have hg := hneg h2.1
    have := mul_le_mul_of_nonpos_right hxr (show triGrad p 0 ≤ 0 by
      rw [hg]; linarith [Real.rpow_nonneg (by linarith [h2.1] : 0 ≤ -p 0) (1 / 10 : ℝ)])
    have : Real.sqrt 2 * triGrad p 0 + p 1 ≤ 0 := by rw [hg]; linarith [h2.2]
    change Real.sqrt 2 * triGrad p 0 + 1 * p 1 ≤ _; nlinarith
  · change (0 : ℝ) * triGrad p 0 + 0 * p 1 ≤ _; rcases lt_trichotomy (p 0) 0 with hx | hx | hx
    · have hg := hneg hx
      have := mul_le_mul_of_nonpos_right hxr (show triGrad p 0 ≤ 0 by
        rw [hg]; linarith [Real.rpow_nonneg (by linarith : 0 ≤ -p 0) (1 / 10 : ℝ)])
      have : Real.sqrt 2 * (-p 0) ^ (1 / 10 : ℝ) ≤ p 1 := not_lt.mp fun h ↦ h2 ⟨hx, h⟩
      nlinarith
    · rw [show triGrad p 0 = 0 by simp [triGrad_zero, hx]]; nlinarith [mul_nonneg hy0 hp.1]
    · have := hpos hx; have : (p 0) ^ (1 / 10 : ℝ) ≤ p 1 := not_lt.mp fun h ↦ h1 ⟨hx, h⟩
      nlinarith [Real.rpow_nonneg hx.le (1 / 10 : ℝ)]
private def triX : ℕ → E2
  | 0 => triVL | n + 1 => triX n + fwStepSize n • (triLMO (triX n) - triX n)
private def triS : ℕ → E2 | 0 => triV0 | n + 1 => triLMO (triX n)
private lemma triX_mem (n : ℕ) : triX n ∈ triBody := by
  induction n with
  | zero => exact triVL_mem
  | succ n ih =>
    rw [show triX (n + 1) = (1 - fwStepSize n) • triX n + fwStepSize n • triLMO (triX n) by
      simp only [triX]; module]
    exact triBody.convex ih (triLMO_mem (triX n)) (sub_nonneg.mpr (fwStepSize_le_one n))
      (fwStepSize_pos n).le (sub_add_cancel 1 (fwStepSize n))
/-- Deterministic `StochasticFWRun` on `triBody` for `triObj`. -/
def triRun : StochasticFWRun (fun _ (_ : Unit) ↦ triBody) triBody
    (fun _ _ ↦ isC1ConvexOn_triObj.restrictToConvexBody (Set.subset_univ _))
    (fun _ ↦ WithLp.toLp 2 ![-1, 1]) where
  Sproc n _ := triS n; Xproc n _ := triX n; measurable_S _ := measurable_const
  measurable_X _ := measurable_const; X_zero := rfl; X_succ _ _ := rfl
  S_mem_D n _ := triLMO_mem (triX n); X_mem_E n _ _ := triX_mem n
  S_optim n _ _ _ hs := by
    change ⟪triLMO (triX n), _⟫ ≤ _
    simpa [IsC1ConvexOn.restrictToConvexBody_grad] using triLMO_optim (triX_mem n) hs
/-- Deterministic `KnownObjFWRun` on `triBody` for `triObj` sharing the iterates of `triRun`. -/
def triKnownRun : KnownObjFWRun (fun _ (_ : Unit) ↦ triBody) triBody (fun _ ↦ triBody) Set.univ
    triGrad (fun _ ↦ WithLp.toLp 2 ![-1, 1]) where
  Sproc n _ := triS n; Xproc n _ := triX n; measurable_S _ := measurable_const
  measurable_X _ := measurable_const; X_zero := rfl; X_succ _ _ := rfl
  S_mem_D n _ := triLMO_mem (triX n); X_mem_Eproc n _ _ := triX_mem n
  S_optim n _ _ _ hs := triLMO_optim (triX_mem n) hs
private lemma triX_scaled_succ (n : ℕ) (i : Fin 2) :
    ((n + 1 : ℝ) * ((n + 1 : ℝ) + 1)) * triX (n + 1) i =
      ((n : ℝ) * ((n : ℝ) + 1)) * triX n i + 2 * ((n : ℝ) + 1) * triLMO (triX n) i := by
  have hc : triX (n + 1) = (1 - fwStepSize n) • triX n + fwStepSize n • triLMO (triX n) := by
    simp only [triX]; module
  rw [show triX (n + 1) i = (1 - fwStepSize n) * triX n i + fwStepSize n * triLMO (triX n) i by
    simp [hc], fwStepSize_eq]
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring
private lemma triX_liouville (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ 2 * ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 * |triX n 0| * triX n 1 := by
  have hinv : ∃ a b : ℤ, a ≤ 0 ∧ 2 ≤ b ∧
      ((n : ℝ) * ((n : ℝ) + 1)) * triX n 0 = (a : ℝ) + (b : ℝ) * Real.sqrt 2 ∧
      ((n : ℝ) * ((n : ℝ) + 1)) * triX n 1 = (b : ℝ) - (a : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h1 : triX 1 = triVR := by
        rw [show triX 1 = triLMO triVL by simp [triX]]; unfold triLMO; split_ifs with hlt1 hlt2
        · exact absurd hlt1.1 (by norm_num [triVL])
        · rfl
        · exfalso; apply hlt2; refine ⟨by norm_num [triVL], ?_⟩
          change (1 : ℝ) < Real.sqrt 2 * (-(-1 : ℝ)) ^ (1 / 10 : ℝ)
          rw [show -(-1 : ℝ) = 1 by norm_num, Real.one_rpow, mul_one]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      exact ⟨0, 2, le_rfl, le_rfl, by rw [h1]; change _ * Real.sqrt 2 = _; norm_num,
        by rw [h1]; change _ * (1 : ℝ) = _; norm_num⟩
    | succ k _ ih =>
      obtain ⟨a, b, ha, hb, hx, hy⟩ := ih
      have h0 := triX_scaled_succ k 0; have h1 := triX_scaled_succ k 1
      rw [hx] at h0; rw [hy] at h1; push_cast; unfold triLMO at h0 h1; split_ifs at h0 h1
      · change _ = _ + _ * (-1 : ℝ) at h0; change _ = _ + _ * (1 : ℝ) at h1
        exact ⟨a - 2 * ((k : ℤ) + 1), b, by omega, hb,
          by push_cast; linarith, by push_cast; linarith⟩
      · change _ = _ + _ * Real.sqrt 2 at h0; change _ = _ + _ * (1 : ℝ) at h1
        exact ⟨a, b + 2 * ((k : ℤ) + 1), ha, by omega,
          by push_cast; linarith, by push_cast; linarith⟩
      · change _ = _ + _ * (0 : ℝ) at h0; change _ = _ + _ * (0 : ℝ) at h1
        exact ⟨a, b, ha, hb, by linarith, by linarith⟩
  obtain ⟨a, b, ha, hb, hx, hy⟩ := hinv
  have hne : 2 * b ^ 2 - a ^ 2 ≠ 0 := fun hzero ↦ by
    have hbp : (0 : ℝ) < b := by exact_mod_cast (show (0 : ℤ) < b by omega)
    have hsq : (|(a : ℝ)| / b) ^ 2 = 2 := by
      rw [div_pow, sq_abs, div_eq_iff (sq_pos_of_pos hbp).ne']
      linarith [show (2 : ℝ) * (b : ℝ) ^ 2 - (a : ℝ) ^ 2 = 0 by exact_mod_cast hzero]
    exact irrational_sqrt_two ((by rw [← Real.sqrt_sq (div_nonneg (abs_nonneg _) hbp.le), hsq] :
      Real.sqrt 2 = |(a : ℝ)| / b) ▸ ⟨(|a| : ℚ) / b, by push_cast; rfl⟩)
  have hge1 : (1 : ℝ) ≤ |(2 : ℝ) * (b : ℝ) ^ 2 - (a : ℝ) ^ 2| := by
    exact_mod_cast Int.one_le_abs hne
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : |(b : ℝ) * Real.sqrt 2 - a| ≤ 2 * (((n : ℝ) * ((n : ℝ) + 1)) * triX n 1) := by
    have : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    rw [abs_of_nonneg (by nlinarith [Real.sqrt_nonneg 2]), hy]; nlinarith
  rw [show (2 : ℝ) * (b : ℝ) ^ 2 - (a : ℝ) ^ 2 = (a + b * Real.sqrt 2) * (b * Real.sqrt 2 - a) by
      nlinarith, abs_mul, ← hx, abs_mul, abs_of_nonneg hnn] at hge1
  nlinarith [mul_le_mul_of_nonneg_left hdiff (mul_nonneg hnn (abs_nonneg (triX n 0)))]
private lemma triX_no_linear_rate :
    ¬ ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → triObj (triX n) ≤ B * fwStepSize n := by
  rintro ⟨B, hB, hrate⟩
  have hy_sq : ∀ n : ℕ, 1 ≤ n → (triX n 1) ^ 2 ≤ 4 * B / ((n : ℝ) + 2) := fun n hn ↦ by
    have h := hrate n hn; rw [triObj_apply, fwStepSize_eq] at h
    have : 0 ≤ (10 / 11 : ℝ) * |triX n 0| ^ (11 / 10 : ℝ) := by positivity
    linarith [show 2 * (B * (2 / ((n : ℝ) + 2))) = 4 * B / ((n : ℝ) + 2) by ring]
  let K₀ : ℕ := Nat.ceil (4 * (4 * B) ^ 11) + 1
  have hkick : ∀ n : ℕ, K₀ ≤ n → triLMO (triX n) 1 = 1 := fun n hn ↦ by
    have hn1 : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hn
    set q : ℝ := (n : ℝ) * ((n : ℝ) + 1)
    have hliou := triX_liouville n hn1; have hy_nn : 0 ≤ triX n 1 := (triX_mem n).1
    have hprod : 2 * q ^ 2 * (triX n 1) ^ 11 < 1 := by
      have : 4 * (4 * B) ^ 11 ≤ (K₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have : (K₀ : ℝ) ≤ n := by exact_mod_cast hn
      have hK : 4 * (4 * B) ^ 11 < ((n : ℝ) + 2) ^ 3 := by
        nlinarith [sq_nonneg ((n : ℝ) + 2 - 1), Nat.cast_nonneg (α := ℝ) n]
      have hsq : (2 * q ^ 2 * (triX n 1) ^ 11) ^ 2 < 1 := calc
        _ = 4 * q ^ 4 * ((triX n 1) ^ 2) ^ 11 := by ring
        _ ≤ 4 * (((n : ℝ) + 2) ^ 2) ^ 4 * (4 * B / ((n : ℝ) + 2)) ^ 11 := by
          gcongr; · dsimp [q]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
          · exact hy_sq n hn1
        _ = 4 * (4 * B) ^ 11 / ((n : ℝ) + 2) ^ 3 := by field_simp
        _ < 1 := (div_lt_one (by positivity)).mpr hK
      nlinarith [show 0 ≤ 2 * q ^ 2 * (triX n 1) ^ 11 by positivity]
    have hy10 : (triX n 1) ^ 10 < |triX n 0| := by
      have hy_pos : 0 < triX n 1 :=
        lt_of_le_of_ne hy_nn fun h0 ↦ by rw [← h0, mul_zero] at hliou; linarith
      have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
      exact lt_of_mul_lt_mul_left (by linarith [show 2 * q ^ 2 * triX n 1 * (triX n 1) ^ 10 =
        2 * q ^ 2 * (triX n 1) ^ 11 by ring]) (show 0 ≤ 2 * q ^ 2 * triX n 1 by positivity)
    have hy_lt : triX n 1 < |triX n 0| ^ (1 / 10 : ℝ) := by
      have hlt := Real.rpow_lt_rpow (pow_nonneg hy_nn 10) hy10 (by norm_num : (0 : ℝ) < 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy_nn] at hlt; norm_num at hlt; exact hlt
    unfold triLMO; split_ifs with h1 h2 <;> try rfl
    exfalso; rcases lt_or_gt_of_ne (abs_pos.mp ((pow_nonneg hy_nn 10).trans_lt hy10)) with hx | hx
    · apply h2; refine ⟨hx, ?_⟩; rw [abs_of_neg hx] at hy_lt
      have : (1 : ℝ) < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < -triX n 0) (1 / 10 : ℝ)]
    · exact h1 ⟨hx, by rwa [abs_of_pos hx] at hy_lt⟩
  have hgrow : ∀ n : ℕ, K₀ ≤ n → ((n : ℝ) * ((n : ℝ) + 1)) * triX n 1 ≥
      ((n : ℝ) * ((n : ℝ) + 1)) - ((K₀ : ℝ) * ((K₀ : ℝ) + 1)) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base =>
      nlinarith [show 0 ≤ (K₀ : ℝ) * ((K₀ : ℝ) + 1) by positivity, (triX_mem K₀).1]
    | succ k hk ih =>
      have hsc := triX_scaled_succ k 1; rw [hkick k hk, mul_one] at hsc; push_cast; linarith
  let N : ℕ := max (2 * K₀ + 2) (Nat.ceil (16 * B) + 1)
  have hNK : K₀ ≤ N := le_trans (by omega) (le_max_left _ _)
  have hN1 : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hNK
  have hN_half : (1 / 2 : ℝ) ≤ triX N 1 := by
    have : (2 * K₀ + 2 : ℝ) ≤ N := by exact_mod_cast le_max_left _ _
    have : (0 : ℝ) < N := by exact_mod_cast hN1
    have : 2 * ((K₀ : ℝ) * ((K₀ : ℝ) + 1)) ≤ (N : ℝ) * ((N : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) K₀]
    have : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
    nlinarith [hgrow N hNK]
  have : 4 * B / ((N : ℝ) + 2) < 1 / 4 := by
    have : (Nat.ceil (16 * B) + 1 : ℝ) ≤ N := by exact_mod_cast le_max_right _ _
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.le_ceil (16 * B)]
  nlinarith [hy_sq N hN1]
/-- Refutation of `THM:errorBoundWithAdditionalAssumption` (Theorem 2) without finite curvature
`unifCurvConst f gradF E < ⊤`. -/
theorem counterexample_convergenceRate_without_finiteCurv :
    let P : Measure Unit := Measure.dirac ()
    let Dproc : ℕ → Unit → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun _ _ ↦ triBody
    let fE : C1Convex triBody := isC1ConvexOn_triObj.restrictToConvexBody (Set.subset_univ _)
    let Fproc : ℕ → Unit → C1Convex triBody := fun _ _ ↦ fE
    IsProbabilityMeasure P ∧ AssumpUnifDomainExt P Dproc triBody triBody Set.univ 0 ∧
      AssumpDomainRate P Dproc triBody 0 1 0 1 ∧ AssumpGradRate P Fproc fE 0 1 0 1 ∧
      (∀ᵐ ω ∂P, (fun _ : Unit ↦ (WithLp.toLp 2 ![-1, 1] : EuclideanSpace ℝ (Fin 2))) ω ∈
        (triBody : Set _)) ∧
      ¬ ∃ B ≥ 0, ENNReal.ofReal (1 - (0 + 0 + 0)) ≤ P {ω : Unit | ∀ n : ℕ, 1 ≤ n →
        triObj (triRun.Xproc n ω) - optVal triObj triBody ≤
          B * (fwStepSize n) ^ min (1 : ℝ) 1 + 0} := by
  intro P Dproc fE Fproc
  refine ⟨Measure.dirac.isProbabilityMeasure, dirac_assumpUnifDomainExt triBody,
    dirac_assumpDomainRate triBody, dirac_assumpGradRate fE,
    Filter.Eventually.of_forall fun _ ↦ triVL_mem, fun ⟨B, hB, hprob⟩ ↦ ?_⟩
  rw [show (1 : ℝ) - (0 + 0 + 0) = 1 by norm_num] at hprob
  exact triX_no_linear_rate ⟨B, hB, fun n hn ↦ by
    simpa [triRun, optVal_triObj_triBody] using mem_of_dirac_ge_one hprob n hn⟩
end Discrepancy2Triangle

/-! ### 3. Discrepancy 3: Counterexamples to `PRO:advancedInductionBound` -/
/-- Refutation of the additive $+ B_3$ term in `PRO:advancedInductionBound`. -/
theorem counterexample_advancedInductionBound_additiveB3 :
    let T : ℕ → ℝ := fun _ ↦ 160; let Aseq : ℕ → ℝ := fun _ ↦ 1
    let A : ℝ := 1; let B₁ : ℝ := 1; let B₂ : ℝ := 1; let B₃ : ℝ := 100; let r : ℝ := 1 / 2
    (∀ n, 0 ≤ T n) ∧ (∀ n, A ≤ Aseq n) ∧
      (∀ n : ℕ, 0 ≤ n → T (n + 1) ≤ (1 - fwStepSize n / 2) * T n -
        Aseq n * Real.sqrt (T n) * B₁ * fwStepSize n +
        B₂ * (fwStepSize n) ^ (1 + r) + B₃ * fwStepSize n) ∧
      ¬ ∃ N : ℕ, 0 ≤ N ∧ ∀ n : ℕ, N + 1 ≤ n →
        T n ≤ (T 0 + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize (n - 1)) ^ (2 * r) + B₃ := by
  intro T Aseq A B₁ B₂ B₃ r
  refine ⟨fun _ ↦ by norm_num [T], fun _ ↦ le_rfl, fun n _ ↦ ?_, fun ⟨N, _, hbd⟩ ↦ ?_⟩
  · have hl0 := fwStepSize_pos n; have := Real.rpow_nonneg hl0.le (1 + r)
    have := mul_lt_mul_of_pos_right
      (show Real.sqrt 160 < 20 by rw [Real.sqrt_lt' (by norm_num)]; norm_num) hl0
    dsimp only [T, Aseq, B₁, B₂, B₃]; simp only [one_mul, mul_one]
    rw [show (1 - fwStepSize n / 2) * 160 = 160 - 80 * fwStepSize n by ring]; linarith
  · let n := max (N + 1) 10; have h := hbd n (le_max_left _ _)
    rw [show 2 * r = 1 by norm_num [r], Real.rpow_one, fwStepSize_eq,
      show T 0 + 4 * (B₂ / (A * B₁)) ^ 2 + B₂ = 165 by norm_num [T, A, B₁, B₂]] at h
    have : (9 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 9 ≤ n - 1 by have := le_max_right (N + 1) 10; omega)
    have : 165 * (2 / (((n - 1 : ℕ) : ℝ) + 2)) ≤ 30 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
    dsimp only [T, B₃] at h; linarith
/-- Refutation of the base-case claim $2 r \le 1 \implies N = m$ in `PRO:advancedInductionBound`
when $m \ge 1$ (even with the repaired $+ 2 B_3$ bias). -/
theorem counterexample_advancedInductionBound_baseCase_m_pos :
    let T : ℕ → ℝ := fun n ↦ if n = 10 then 1000 else if n = 11 then 900 else 0
    let Aseq : ℕ → ℝ := fun _ ↦ 1
    let A : ℝ := 1; let B₁ : ℝ := 1; let B₂ : ℝ := 1; let B₃ : ℝ := 1
    let r : ℝ := 1 / 2; let m : ℕ := 10
    2 * r ≤ 1 ∧ (∀ n, 0 ≤ T n) ∧ (∀ n, m ≤ n → A ≤ Aseq n) ∧
      (∀ n : ℕ, m ≤ n → T (n + 1) ≤ (1 - fwStepSize n / 2) * T n -
        Aseq n * Real.sqrt (T n) * B₁ * fwStepSize n +
        B₂ * (fwStepSize n) ^ (1 + r) + B₃ * fwStepSize n) ∧
      ¬ (T (m + 1) ≤ (T m + 4 * (B₂ / (A * B₁)) ^ 2 + B₂) * (fwStepSize m) ^ (2 * r) + 2 * B₃) := by
  intro T Aseq A B₁ B₂ B₃ r m
  refine ⟨by norm_num [r], fun n ↦ by dsimp [T]; split_ifs <;> norm_num, fun _ _ ↦ le_rfl,
    fun n hn ↦ ?_, ?_⟩
  · have hrpow : 0 ≤ (fwStepSize n) ^ (1 + r) := Real.rpow_nonneg (fwStepSize_pos n).le _
    rcases eq_or_lt_of_le hn with rfl | hgt
    · have : Real.sqrt 1000 < 32 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      dsimp only [T, Aseq, B₁, B₂, B₃, m] at hrpow ⊢
      rw [show fwStepSize 10 = 1 / 6 by rw [fwStepSize_eq]; norm_num] at hrpow ⊢
      simp only [show (11 : ℕ) ≠ 10 by decide, ↓reduceIte]; linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · have hsq : Real.sqrt 900 = 30 := by rw [show (900 : ℝ) = 30 ^ 2 by norm_num]; simp
        dsimp only [T, Aseq, B₁, B₂, B₃, m] at hrpow ⊢
        rw [show fwStepSize 11 = 2 / 13 by rw [fwStepSize_eq]; norm_num] at hrpow ⊢
        simp only [show (12 : ℕ) ≠ 10 by decide, show (12 : ℕ) ≠ 11 by decide,
          show (11 : ℕ) ≠ 10 by decide, ↓reduceIte, hsq]; linarith
      · dsimp only [T, Aseq, B₁, B₂, B₃, m] at hrpow ⊢
        simp only [show n + 1 ≠ 10 by omega, show n + 1 ≠ 11 by omega, show n ≠ 10 by omega,
          show n ≠ 11 by omega, ↓reduceIte, mul_zero, Real.sqrt_zero, sub_zero, zero_mul, one_mul,
          zero_add]; linarith [fwStepSize_pos n]
  · dsimp only [T, A, B₁, B₂, B₃, m]
    rw [show 2 * r = 1 by norm_num [r], Real.rpow_one,
      show fwStepSize 10 = 1 / 6 by rw [fwStepSize_eq]; norm_num]; norm_num

/-! ### 4. Discrepancy 4: Omitting Finite Curvature in `THM:advancedConvergence` -/
section Discrepancy4AdvancedConvergence
private abbrev unitIccBody : ConvexBody ℝ := intervalBody (-1 : ℝ) 1 (by norm_num)
/-- $2$-strongly convex $C^1$ objective $f(x) = x^2 + |x|^{3/2}$ on $\mathbb{R}$. -/
def scObj (x : ℝ) : ℝ := x ^ 2 + |x| ^ (3 / 2 : ℝ)
/-- Definitional formula for `scObj`. -/
theorem scObj_def : scObj = fun x : ℝ ↦ x ^ 2 + |x| ^ (3 / 2 : ℝ) := by rfl
/-- Evaluation of `scObj`. -/
@[simp] theorem scObj_apply (x : ℝ) : scObj x = x ^ 2 + |x| ^ (3 / 2 : ℝ) := by rfl
/-- Gradient $\nabla f(x) = 2x + \frac{3}{2} \mathrm{sgn}(x) |x|^{1/2}$ of `scObj`. -/
def scGrad (x : ℝ) : ℝ := 2 * x + (3 / 2 : ℝ) * (if 0 ≤ x then 1 else -1) * |x| ^ (1 / 2 : ℝ)
/-- Definitional formula for `scGrad`. -/
theorem scGrad_def : scGrad = fun x : ℝ ↦
    2 * x + (3 / 2 : ℝ) * (if 0 ≤ x then 1 else -1) * |x| ^ (1 / 2 : ℝ) := by rfl
/-- Evaluation of `scGrad`. -/
@[simp] theorem scGrad_apply (x : ℝ) :
    scGrad x = 2 * x + (3 / 2 : ℝ) * (if 0 ≤ x then 1 else -1) * |x| ^ (1 / 2 : ℝ) := by rfl
/-- `scObj` is `IsC1ConvexOn` all of $\mathbb{R}$ with gradient `scGrad`. -/
theorem isC1ConvexOn_scObj : IsC1ConvexOn Set.univ scObj scGrad := by
  have hp : (1 : ℝ) < 3 / 2 := by norm_num
  have hhalf : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  refine isC1ConvexOn_of_hasFDerivAt isClosed_univ (fun x _ ↦ ?_) ?_ fun x _ y _ t ht0 ht1 _ ↦ ?_
  · have hd : HasDerivAt scObj (scGrad x) x := HasDerivAt.add (by simpa using hasDerivAt_pow 2 x)
      (by simpa [absRpowDeriv, hhalf] using hasDerivAt_abs_rpow hp x)
    convert hd.hasFDerivAt using 1; ext; simp [innerSL_apply_apply]
  · rw [show scGrad = fun x : ℝ ↦ 2 * x + absRpowDeriv (3 / 2) x by
      funext x; simp only [scGrad_apply, absRpowDeriv, hhalf]]
    exact ((continuous_const.mul continuous_id).add (continuous_absRpowDeriv hp)).continuousOn
  · simp only [scObj_apply, smul_eq_mul]
    nlinarith [abs_rpow_convex_comb hp x y ht0 ht1, sq_nonneg (x - y),
      mul_nonneg ht0 (sub_nonneg.mpr ht1)]
/-- `scObj` is $2$-strongly convex on $[-1, 1]$. -/
theorem isStronglyConvexFunOn_scObj :
    IsStronglyConvexFunOn 2 (intervalBody (-1 : ℝ) 1 (by norm_num) : Set ℝ) scObj scGrad := by
  rw [isStronglyConvexFunOn_iff]; refine ⟨two_pos, fun x hx y hy ↦ ?_⟩
  have h1 := (isC1ConvexOn_absRpow (by norm_num : (1 : ℝ) < 3 / 2)).firstOrder_convex
    (Set.subset_univ _) hy hx
  simp only [absRpowDeriv, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, RCLike.inner_apply,
    conj_trivial, scObj_apply, scGrad_apply, Real.norm_eq_abs, sq_abs] at h1 ⊢; nlinarith
/-- Minimum value of `scObj` on $[-1, 1]$ is $0$ (attained at $x^\star = 0$). -/
theorem optVal_scObj_D : optVal scObj (intervalBody (-1 : ℝ) 1 (by norm_num)) = 0 := by
  have hc : ContinuousOn scObj (unitIccBody : Set ℝ) :=
    isC1ConvexOn_scObj.continuousOn_val.mono (Set.subset_univ _)
  refine le_antisymm
    (by simpa [scObj_apply] using optVal_le_of_mem hc (show (0 : ℝ) ∈ unitIccBody by simp)) ?_
  obtain ⟨_, _, hopt, _⟩ := exists_minimizer_optVal hc; rw [← hopt, scObj_apply]; positivity
private def altX : ℕ → ℝ
  | 0 => 1 | n + 1 => if n % 2 = 0 then -1 / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 2)
private def altS : ℕ → ℝ | 0 => 0 | n + 1 => if n % 2 = 0 then -1 else 1
private lemma altX_sign (n : ℕ) : (n % 2 = 0 → 0 < altX n) ∧ (n % 2 ≠ 0 → altX n < 0) := by
  cases n with | zero => simp [altX] | succ k =>
  exact ⟨fun h ↦ by simp only [altX, show k % 2 ≠ 0 by omega, ↓reduceIte]; positivity,
    fun h ↦ by
      simp only [altX, show k % 2 = 0 by omega, ↓reduceIte, neg_div]
      exact neg_lt_zero.mpr (by positivity)⟩
private lemma scGrad_sign {x : ℝ} : (0 < x → 0 < scGrad x) ∧ (x < 0 → scGrad x < 0) :=
  ⟨fun hx ↦ by simp only [scGrad_apply, hx.le, ↓reduceIte, mul_one, abs_of_pos hx]; positivity,
   fun hx ↦ by
     simp only [scGrad_apply, not_le.mpr hx, ↓reduceIte, mul_neg, mul_one, abs_of_neg hx]
     linarith [Real.rpow_nonneg (show 0 ≤ -x by linarith) (1 / 2 : ℝ)]⟩
/-- Concrete `KnownObjFWRun` on $[-1, 1]$ for `scObj` alternating as $X_0 = 1$,
$X_{2k+1} = -\frac{1}{2k+1}$, $X_{2k+2} = \frac{1}{2k+3}$. -/
def scRun :
    KnownObjFWRun (fun _ (_ : Unit) ↦ intervalBody (-1 : ℝ) 1 (by norm_num))
      (intervalBody (-1 : ℝ) 1 (by norm_num))
      (fun _ ↦ intervalBody (-1 : ℝ) 1 (by norm_num)) Set.univ scGrad (fun _ ↦ 1) where
  Sproc n _ := altS n; Xproc n _ := altX n; measurable_S _ := measurable_const
  measurable_X _ := measurable_const; X_zero := rfl
  X_succ n _ := by
    rw [smul_eq_mul, fwStepSize_eq]; cases n with | zero => simp [altX, altS] | succ k =>
    have ⟨_, _, _, _⟩ : (k : ℝ) + 1 ≠ 0 ∧ (k : ℝ) + 2 ≠ 0 ∧ (k : ℝ) + 3 ≠ 0 ∧
        (k : ℝ) + 1 + 2 ≠ 0 := ⟨by positivity, by positivity, by positivity, by positivity⟩
    simp only [altX, altS]; by_cases hk : k % 2 = 0
    · simp only [hk, show (k + 1) % 2 ≠ 0 by omega, ↓reduceIte]; push_cast; field_simp; ring
    · simp only [hk, show (k + 1) % 2 = 0 by omega, ↓reduceIte]; push_cast; field_simp; ring
  S_mem_D n _ := by rw [mem_intervalBody_iff]; simp only [altS]; split_ifs <;> norm_num
  X_mem_Eproc n _ _ := by
    rw [mem_intervalBody_iff]; cases n with | zero => simp [altX] | succ k =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; simp only [altX]; split_ifs
    · exact ⟨by rw [neg_div, neg_le_neg_iff]; exact div_le_one_of_le₀ (by linarith) (by positivity),
        by rw [neg_div]; linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]⟩
    · exact ⟨by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) by positivity],
        div_le_one_of_le₀ (by linarith) (by positivity)⟩
  S_optim n _ _ s hs := by
    rw [mem_intervalBody_iff] at hs; simp only [RCLike.inner_apply, conj_trivial, altS]
    split_ifs with hn
    · nlinarith [scGrad_sign.1 ((altX_sign n).1 hn)]
    · nlinarith [scGrad_sign.2 ((altX_sign n).2 hn)]
private def unitIccSpanHomeo : (affineSpan ℝ (Set.Icc (-1 : ℝ) 1)) ≃ₜ ℝ :=
  have hspan : affineSpan ℝ (Set.Icc (-1 : ℝ) 1) = ⊤ := affineSpan_eq_top_of_nonempty_interior
    ⟨0, by rw [(convex_Icc (-1 : ℝ) 1).convexHull_eq, interior_Icc]; norm_num⟩
  ⟨⟨Subtype.val, fun y ↦ ⟨y, hspan.symm ▸ AffineSubspace.mem_top ℝ ℝ y⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_subtype_val, continuous_id.subtype_mk _⟩
private lemma zero_mem_intrinsicInterior_Icc :
    (0 : ℝ) ∈ intrinsicInterior ℝ (unitIccBody : Set ℝ) := by
  rw [coe_intervalBody, mem_intrinsicInterior]; refine ⟨unitIccSpanHomeo.symm 0, ?_, rfl⟩
  change _ ∈ interior (unitIccSpanHomeo ⁻¹' _)
  rw [← unitIccSpanHomeo.preimage_interior, Set.mem_preimage, unitIccSpanHomeo.apply_symm_apply,
    interior_Icc]; norm_num
private lemma infDist_zero_intrinsicFrontier_Icc :
    Metric.infDist (0 : ℝ) (intrinsicFrontier ℝ (unitIccBody : Set ℝ)) = 1 := by
  have hfr : intrinsicFrontier ℝ (unitIccBody : Set ℝ) = {-1, 1} := by
    rw [coe_intervalBody, ← frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]; ext x
    rw [mem_intrinsicFrontier]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [unitIccSpanHomeo, hyx] using
        (show y ∈ unitIccSpanHomeo ⁻¹' frontier (Set.Icc (-1 : ℝ) 1) by
          rwa [unitIccSpanHomeo.preimage_frontier]),
      fun hx ↦ ⟨unitIccSpanHomeo.symm x, by
        change _ ∈ frontier (unitIccSpanHomeo ⁻¹' _)
        rwa [← unitIccSpanHomeo.preimage_frontier], rfl⟩⟩
  rw [hfr]; exact le_antisymm
    ((Metric.infDist_le_dist_of_mem (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ))).trans
      (by simp [Real.dist_eq]))
    ((Metric.le_infDist ⟨1, by simp⟩).mpr fun y hy ↦ by
      rcases hy with rfl | rfl <;> norm_num [Real.dist_eq])
private lemma isStronglyConvexSet_unitIcc : IsStronglyConvexSet 1 (unitIccBody : Set ℝ) := by
  have h := isStronglyConvexSet_Icc (by norm_num : (-1 : ℝ) < 1)
  rw [show (2 : ℝ) / (1 - -1) = 1 by norm_num] at h; rwa [coe_intervalBody]
/-- Refutation of `THM:advancedConvergence` (Theorem 4) without finite curvature
`unifCurvConst f gradF D < ⊤`. -/
theorem counterexample_advancedConvergence_without_finiteCurv :
    let P : Measure Unit := Measure.dirac ()
    let D : ConvexBody ℝ := intervalBody (-1 : ℝ) 1 (by norm_num)
    let Dproc : ℕ → Unit → ConvexBody ℝ := fun _ _ ↦ D
    IsProbabilityMeasure P ∧ IsC1ConvexOn Set.univ scObj scGrad ∧
      IsStronglyConvexFunOn 2 (D : Set ℝ) scObj scGrad ∧
      IsStronglyConvexSet 1 (D : Set ℝ) ∧ (0 : ℝ) ∈ D ∧ scObj 0 = optVal scObj D ∧
      (0 : ℝ) ∈ intrinsicInterior ℝ (D : Set ℝ) ∧
      3 * (0 : ℝ) < Metric.infDist (0 : ℝ) (intrinsicFrontier ℝ (D : Set ℝ)) ∧
      AssumpDomainRate P Dproc D 0 1 0 1 ∧ AssumpInnerDomain P Dproc D 0 ∧
      eventGradZero scGrad scRun.Xproc = ∅ ∧ (∀ᵐ _ ∂P, (1 : ℝ) ∈ (D : Set ℝ)) ∧
      ¬ ∃ N : ℕ, 1 ≤ N ∧ ∃ B ≥ 0, ENNReal.ofReal 1 ≤ P {ω : Unit | ∀ n : ℕ, N ≤ n →
        0 ≤ scObj (scRun.Xproc n ω) - optVal scObj D ∧
        scObj (scRun.Xproc n ω) - optVal scObj D ≤
          B * (fwStepSize (n - 1)) ^ (2 * (1 : ℝ)) + 0} := by
  intro P D Dproc
  refine ⟨Measure.dirac.isProbabilityMeasure, isC1ConvexOn_scObj, isStronglyConvexFunOn_scObj,
    isStronglyConvexSet_unitIcc, by simp [D], by dsimp [D]; rw [optVal_scObj_D]; simp,
    zero_mem_intrinsicInterior_Icc, by rw [infDist_zero_intrinsicFrontier_Icc]; norm_num,
    dirac_assumpDomainRate D, dirac_assumpInnerDomain D, by
      ext ω; simp only [mem_eventGradZero_iff, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro n _; by_cases hn : n % 2 = 0
      · exact (scGrad_sign.1 ((altX_sign n).1 hn)).ne'
      · exact (scGrad_sign.2 ((altX_sign n).2 hn)).ne,
    Filter.Eventually.of_forall fun _ ↦ by simp [D], fun ⟨N, _, B, hB, hprob⟩ ↦ ?_⟩
  let k : ℕ := N + Nat.ceil ((4 * B + 1) ^ 2); set m : ℝ := (2 * k + 3 : ℝ)
  have hm_pos : 0 < m := by positivity
  have hbd := (mem_of_dirac_ge_one hprob (2 * k + 2) (by omega)).2; dsimp only [D] at hbd
  rw [optVal_scObj_D, sub_zero, add_zero, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, show scRun.Xproc (2 * k + 2) () = 1 / m by
      change altX (2 * k + 2) = 1 / m
      simp only [altX, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]; push_cast [m]; ring,
    show fwStepSize (2 * k + 2 - 1) = 2 / m by
      rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, fwStepSize_eq]; push_cast [m]; ring,
    scObj_apply, abs_of_pos (div_pos one_pos hm_pos)] at hbd
  have hsqrt_le : Real.sqrt m ≤ 4 * B := by
    have := mul_le_mul_of_nonneg_right (show (1 / m) ^ (3 / 2 : ℝ) ≤ B * (2 / m) ^ 2 by
      linarith [sq_nonneg (1 / m)]) (sq_nonneg m)
    rwa [show (1 / m) ^ (3 / 2 : ℝ) * m ^ 2 = Real.sqrt m by
        rw [one_div, Real.inv_rpow hm_pos.le, Real.sqrt_eq_rpow,
          show m ^ (2 : ℕ) = m ^ (2 : ℝ) by norm_num, ← Real.rpow_neg hm_pos.le,
          ← Real.rpow_add hm_pos]; norm_num,
      show B * (2 / m) ^ 2 * m ^ 2 = 4 * B by field_simp; ring] at this
  have : m ≤ (4 * B) ^ 2 := by
    simpa [Real.sq_sqrt hm_pos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg m) hsqrt_le 2
  have : (4 * B + 1) ^ 2 < m := by
    have : (Nat.ceil ((4 * B + 1) ^ 2) : ℝ) ≤ k := by exact_mod_cast Nat.le_add_left _ _
    dsimp only [m]; linarith [Nat.le_ceil ((4 * B + 1) ^ 2)]
  nlinarith
end Discrepancy4AdvancedConvergence

/-! ### 5. Discrepancy 5: Strong-Convexity Constant $\alpha =
  4/(b - a)$ on $[a, b]$ (Section 5.1) -/
/-- Refutation of the Section 5.1 claim (L2105) that $[a, b]$ ($a < b$) is
$\frac{4}{b - a}$-strongly convex under `DEF:stronglyConvexSet`: evaluating at
$x = b$, $y = a$, $\lambda = 3/4$, $z = 1$ yields $b + (b - a)/8 \notin [a, b]$. -/
theorem counterexample_stronglyConvex_Icc_four {a b : ℝ} (hab : a < b) :
    ¬ IsStronglyConvexSet (4 / (b - a)) (Set.Icc a b) := by
  intro hsc
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmem := (isStronglyConvexSet_iff.mp hsc).2 b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩
    (3 / 4 : ℝ) ⟨by norm_num, by norm_num⟩ (1 : ℝ) (by simp)
  have hval : (3 / 4 : ℝ) • b + (1 - 3 / 4 : ℝ) • a +
      ((3 / 4 : ℝ) * (1 - 3 / 4 : ℝ) * (4 / (b - a) / 2) * ‖b - a‖ ^ 2) • (1 : ℝ) =
      b + (b - a) / 8 := by
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hne : b - a ≠ 0 := hba.ne'
    field_simp; ring
  rw [hval] at hmem
  linarith [hmem.2]

/-! ### 6. Discrepancy 6: Misprinted Factor $2$ vs. $8$ in $c^{\mathrm{MB}}$ Factorial Formula -/
/-- Refutation of the Section 5.1 factorial formula (L2000) printing
$(2 \cdot 10^\tau m!)^{1/(2m)}$ instead of $(8 \cdot 10^\tau m!)^{1/(2m)}$ for `mbConst`:
for every $a < b$, $\tau \in \mathbb{R}$, and $m \ge 1$, the printed formula is strictly smaller
than `mbConst a b ((m - 1)/(2m)) (10^(-τ))`. -/
theorem counterexample_mbConst_two_vs_eight {a b τ : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m) :
    6 * (b - a) * ((2 * (10 : ℝ) ^ τ * (Nat.factorial m : ℝ)) ^ (1 / (2 * (m : ℝ))) + 2) ^ 2 <
      mbConst a b (((m : ℝ) - 1) / (2 * (m : ℝ))) ((10 : ℝ) ^ (-τ)) := by
  rw [mbConst_eq_factorial hm]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h10 : (0 : ℝ) < (10 : ℝ) ^ τ := Real.rpow_pos_of_pos (by norm_num) τ
  have hexp : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  have hlt : (2 * (10 : ℝ) ^ τ * (Nat.factorial m : ℝ)) ^ (1 / (2 * (m : ℝ))) <
      (8 * (10 : ℝ) ^ τ * (Nat.factorial m : ℝ)) ^ (1 / (2 * (m : ℝ))) :=
    Real.rpow_lt_rpow (by positivity) (by nlinarith) hexp
  have hnn : 0 ≤ (2 * (10 : ℝ) ^ τ * (Nat.factorial m : ℝ)) ^ (1 / (2 * (m : ℝ))) :=
    Real.rpow_nonneg (by positivity) _
  have hsq : ((2 * (10 : ℝ) ^ τ * (Nat.factorial m : ℝ)) ^ (1 / (2 * (m : ℝ))) + 2) ^ 2 <
      (2 + (8 * (10 : ℝ) ^ τ * (Nat.factorial m : ℝ)) ^ (1 / (2 * (m : ℝ)))) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  exact mul_lt_mul_of_pos_left hsq (by linarith)


end Papers.arxiv_2606_03383
