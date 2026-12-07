module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of
   Dimensionality", arXiv:2610.21717v1, https://arxiv.org/abs/2610.21717v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21717.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Orlicz–Hölder Sharpness, Anchored Sobolev–Orlicz Space, and Discrepancy–Integration Duality

This module formalizes the convex-conjugate calculus of $\Phi(s) = s \log(1 + s)$, the associate
Orlicz norm $\|\cdot\|_{\Phi, *}$ and sharp Orlicz–Hölder inequality with explicit norming
functions, the anchored Sobolev–Orlicz normed space $\mathcal{F}_d$ on $[0, 1]^d$, and the exact
discrepancy–integration duality for weighted linear quadrature rules under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21717.llogLDeriv`, `Papers.arxiv_2610_21717.llogLDerivInv`,
  `Papers.arxiv_2610_21717.llogLConjugate`, `Papers.arxiv_2610_21717.llogLConjugate_llogLDeriv`,
  `Papers.arxiv_2610_21717.llogLConjugate_eq_mul_llogLDerivInv_sub`.
* `Papers.arxiv_2610_21717.eAssociateNorm`, `Papers.arxiv_2610_21717.associateNorm`,
  `Papers.arxiv_2610_21717.integral_abs_mul_le_llogLNorm_mul_associateNorm`,
  `Papers.arxiv_2610_21717.normingFun`, `Papers.arxiv_2610_21717.associateNorm_normingFun`,
  `Papers.arxiv_2610_21717.integral_abs_mul_normingFun`.
* `Papers.arxiv_2610_21717.anchoredPrimitive`, `Papers.arxiv_2610_21717.AnchoredSobolevOrlicz`,
  `Papers.arxiv_2610_21717.anchoredDeriv`, `Papers.arxiv_2610_21717.boxVolumeSobolev`.
* `Papers.arxiv_2610_21717.cubeIntegralFun`, `Papers.arxiv_2610_21717.quadratureRule`,
  `Papers.arxiv_2610_21717.worstCaseError`, `Papers.arxiv_2610_21717.initialIntegrationError`,
  `Papers.arxiv_2610_21717.reflectedPoints`, `Papers.arxiv_2610_21717.upperLocalDiscrepancy`,
  `Papers.arxiv_2610_21717.worstCaseError_eq_luxemburgDiscrepancy_reflected`,
  `Papers.arxiv_2610_21717.initialIntegrationError_eq_initialDiscrepancy`.

## Source correspondence

Corresponds to `LlogLintractabilityv8.tex`:
* Section 2 (`\label{re:duality}`, `\label{def:assoc:norm}`, `\label{disc:int:dual}`,
  lines 139–155 & 193–198): `eAssociateNorm`, `associateNorm`, `associateNorm_eq_sSup`,
  `AnchoredSobolevOrlicz`, `anchoredDeriv`, `cubeIntegralFun`, `quadratureRule`, `worstCaseError`,
  `initialIntegrationError`, `reflectedPoints`,
  `worstCaseError_eq_luxemburgDiscrepancy_reflected`,
  `initialIntegrationError_eq_initialDiscrepancy`,
  `sInf_worstCaseError_nonneg_eq_minDiscrepancyNonneg`.
* Section 5 Appendix Discrepancy–integration duality (`\label{eq:Aast}`, `\label{eq:compAalpha}`,
  `\label{le:OrHo}`, `\label{eq:orlicz-holder-associate}`, `\label{hoe:disc}`, lines 643–739):
  `llogLDeriv`, `llogLDerivInv`, `llogLConjugate`, `llogLConjugate_llogLDeriv`,
  `llogLConjugate_eq_mul_llogLDerivInv_sub`,
  `lintegral_abs_mul_le_eLlogLNorm_mul_eAssociateNorm`,
  `integral_abs_mul_le_llogLNorm_mul_associateNorm`, `normingFun`, `associateNorm_normingFun`,
  `integral_abs_mul_normingFun`, `upperLocalDiscrepancy`, `not_ae_zero_upperLocalDiscrepancy`,
  `integrationError_eq_integral_anchoredDeriv_mul_upperLocalDiscrepancy`,
  `upperLocalDiscrepancy_comp_cubeReflect_ae_eq`, `llogLNorm_upperLocalDiscrepancy`,
  `abs_integrationError_le`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_21717

/-! ### Derivative $\Phi'$, Inverse $(\Phi')^{-1}$, and Convex Conjugate $\Phi^*$ -/

/-- The odd derivative $\Phi'$ of `llogL`, equal to $\log(1 + t) + \frac{t}{1 + t}$ on $[0, \infty)$
and extended oddly to $(-\infty, 0)$. -/
def llogLDeriv (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.log (1 + t) + t / (1 + t) else -(Real.log (1 - t) + (-t) / (1 - t))
theorem llogLDeriv_def (t : ℝ) : llogLDeriv t =
    if 0 ≤ t then Real.log (1 + t) + t / (1 + t) else -(Real.log (1 - t) + (-t) / (1 - t)) := (rfl)
/-- On $[0, \infty)$, `llogLDeriv t` equals $\log(1 + t) + \frac{t}{1 + t}$. -/
theorem llogLDeriv_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    llogLDeriv t = Real.log (1 + t) + t / (1 + t) := ite_eq_left_iff.2 fun h ↦ (h ht).elim
/-- On $(-\infty, 0)$, `llogLDeriv t` equals $-\left(\log(1 - t) + \frac{-t}{1 - t}\right)$. -/
theorem llogLDeriv_of_neg {t : ℝ} (ht : t < 0) :
    llogLDeriv t = -(Real.log (1 - t) + (-t) / (1 - t)) :=
  ite_eq_right_iff.2 fun h ↦ (not_le_of_gt ht h).elim
@[simp, grind =] theorem llogLDeriv_zero : llogLDeriv 0 = 0 := by simp [llogLDeriv_def]
@[simp, grind =] theorem llogLDeriv_neg (t : ℝ) : llogLDeriv (-t) = -llogLDeriv t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [llogLDeriv_of_nonneg (by linarith : 0 ≤ -t), llogLDeriv_of_neg ht]; ring_nf
  · simp
  · rw [llogLDeriv_of_neg (by linarith : -t < 0), llogLDeriv_of_nonneg ht.le]; ring_nf
/-- `llogLDeriv` is an odd function on $\mathbb{R}$. -/
theorem odd_llogLDeriv : Function.Odd llogLDeriv := llogLDeriv_neg
/-- Nonnegativity of `llogLDeriv t` for $t \ge 0$. -/
theorem llogLDeriv_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ llogLDeriv t := by
  rw [llogLDeriv_of_nonneg ht]
  exact add_nonneg (Real.log_nonneg (by linarith)) (div_nonneg ht (by linarith))
/-- Strict positivity of `llogLDeriv t` for $t > 0$. -/
theorem llogLDeriv_pos {t : ℝ} (ht : 0 < t) : 0 < llogLDeriv t := by
  rw [llogLDeriv_of_nonneg ht.le]
  exact add_pos (Real.log_pos (by linarith)) (div_pos ht (by linarith))

/-- Differentiability of `llogL` on $(0, \infty)$ with derivative `llogLDeriv t`. -/
theorem hasDerivAt_llogL_of_pos {t : ℝ} (ht : 0 < t) : HasDerivAt llogL (llogLDeriv t) t := by
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add 1).log (by linarith : (1 : ℝ) + t ≠ 0)
  exact (((hasDerivAt_id t).mul hd_log).congr_deriv
    (by rw [llogLDeriv_of_nonneg ht.le]; dsimp; ring)).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds ht) fun _ (hx : 0 < _) ↦ llogL_of_nonneg hx.le)
/-- Global differentiability of `llogL` on $\mathbb{R}$ with derivative `llogLDeriv t`. -/
theorem hasDerivAt_llogL (t : ℝ) : HasDerivAt llogL (llogLDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 := (hasDerivAt_llogL_of_pos (neg_pos.2 ht)).comp t (hasDerivAt_neg t)
    rw [show llogL ∘ Neg.neg = llogL from funext llogL_neg, llogLDeriv_neg] at h1
    exact h1.congr_deriv (by ring)
  · rw [llogLDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.log (1 + |x|)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.add continuous_abs.continuousAt)
    refine squeeze_zero_norm' ?_ (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0); dsimp only [smul_eq_mul]
    rw [zero_add, llogL_zero, sub_zero, llogL_def, ← mul_assoc, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_inv, abs_abs, inv_mul_cancel₀ (abs_pos.2 hx).ne', one_mul,
      abs_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg x]))]
  · exact hasDerivAt_llogL_of_pos ht
/-- Right-sided differentiability of `llogL` on $[0, \infty)$ with derivative `llogLDeriv t`. -/
theorem hasDerivWithinAt_llogL_Ici {t : ℝ} (_ht : 0 ≤ t) :
    HasDerivWithinAt llogL (llogLDeriv t) (Set.Ici 0) t := (hasDerivAt_llogL t).hasDerivWithinAt
/-- Strict monotonicity of `llogLDeriv` on $[0, \infty)$. -/
theorem strictMonoOn_llogLDeriv : StrictMonoOn llogLDeriv (Set.Ici 0) := fun a ha b hb hab ↦ by
  rw [llogLDeriv_of_nonneg ha, llogLDeriv_of_nonneg hb]
  have ha0 : 0 ≤ a := ha; have hb0 : 0 ≤ b := hb
  exact add_lt_add (Real.log_lt_log (by linarith) (by linarith))
    ((div_lt_div_iff₀ (by linarith) (by linarith)).2 (by linarith))
/-- Global strict monotonicity of `llogLDeriv` on $\mathbb{R}$. -/
theorem strictMono_llogLDeriv : StrictMono llogLDeriv := fun a b hab ↦ by
  rcases le_or_gt 0 a with ha | ha
  · exact strictMonoOn_llogLDeriv ha (ha.trans hab.le) hab
  · rcases le_or_gt 0 b with hb | hb
    · have h := llogLDeriv_pos (neg_pos.2 ha); rw [llogLDeriv_neg, Left.neg_pos_iff] at h
      exact h.trans_le (llogLDeriv_nonneg hb)
    · have h := strictMonoOn_llogLDeriv (by linarith : 0 ≤ -b) (by linarith : 0 ≤ -a) (by linarith)
      rw [llogLDeriv_neg, llogLDeriv_neg] at h; linarith
/-- Continuity of `llogLDeriv` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_llogLDeriv : Continuous llogLDeriv := by
  have hIci : ContinuousOn llogLDeriv (Ici 0) :=
    ContinuousOn.congr (f := fun t : ℝ ↦ Real.log (1 + t) + t / (1 + t))
      (fun t (ht : 0 ≤ t) ↦ (((Real.continuousAt_log (by linarith : (1 : ℝ) + t ≠ 0)).comp
        (continuousAt_const.add continuousAt_id)).add
        (continuousAt_id.div (continuousAt_const.add continuousAt_id)
          (by linarith : (1 : ℝ) + t ≠ 0))).continuousWithinAt)
      fun _ ht ↦ llogLDeriv_of_nonneg ht
  have hIic : ContinuousOn llogLDeriv (Iic 0) :=
    (ContinuousOn.comp (s := Iic 0) (t := Ici 0) hIci continuous_neg.continuousOn
      fun _ (ht : _ ≤ 0) ↦ Set.mem_Ici.2 (neg_nonneg.2 ht)).neg.congr
      fun t _ ↦ by dsimp; rw [llogLDeriv_neg, neg_neg]
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by ext x; simp]
  exact ContinuousOn.union_of_isClosed hIic hIci isClosed_Iic isClosed_Ici
/-- Borel measurability of `llogLDeriv`. -/
@[fun_prop] theorem measurable_llogLDeriv : Measurable llogLDeriv :=
  continuous_llogLDeriv.measurable
/-- Coercivity: `llogLDeriv t → +∞` as `t → +∞`. -/
theorem tendsto_llogLDeriv_atTop : Tendsto llogLDeriv atTop atTop := by
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id))
  rw [llogLDeriv_of_nonneg ht]; exact le_add_of_nonneg_right (div_nonneg ht (by linarith))
/-- `llogLDeriv` maps $[0, \infty)$ surjectively onto $[0, \infty)$. -/
theorem surjOn_llogLDeriv_Ici : Set.SurjOn llogLDeriv (Set.Ici 0) (Set.Ici 0) := by
  have h := intermediate_value_Ici (a := (0 : ℝ)) continuous_llogLDeriv.continuousOn
    tendsto_llogLDeriv_atTop
  rwa [llogLDeriv_zero] at h

/-- The inverse $(\Phi')^{-1}$ of `llogLDeriv` on $[0, \infty)$, extended by $0$ on
$(-\infty, 0]$. -/
def llogLDerivInv (s : ℝ) : ℝ := if 0 < s then sSup {t : ℝ | 0 ≤ t ∧ llogLDeriv t ≤ s} else 0
theorem llogLDerivInv_def (s : ℝ) :
    llogLDerivInv s = if 0 < s then sSup {t : ℝ | 0 ≤ t ∧ llogLDeriv t ≤ s} else 0 := (rfl)
/-- For $s \le 0$, `llogLDerivInv s = 0`. -/
theorem llogLDerivInv_of_nonpos {s : ℝ} (hs : s ≤ 0) : llogLDerivInv s = 0 :=
  ite_eq_right_iff.2 fun h ↦ (not_lt_of_ge hs h).elim
@[simp, grind =] theorem llogLDerivInv_zero : llogLDerivInv 0 = 0 := llogLDerivInv_of_nonpos le_rfl
private lemma bddAbove_llogLDeriv_sublevel (s : ℝ) :
    BddAbove {t : ℝ | 0 ≤ t ∧ llogLDeriv t ≤ s} := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 tendsto_llogLDeriv_atTop (s + 1))
  refine ⟨max M 0, fun t ht ↦ ?_⟩
  by_contra hgt; push Not at hgt; linarith [hM t ((le_max_left M 0).trans hgt.le), ht.2]
/-- Nonnegativity of `llogLDerivInv s` for all $s \in \mathbb{R}$. -/
theorem llogLDerivInv_nonneg (s : ℝ) : 0 ≤ llogLDerivInv s := by
  rw [llogLDerivInv_def]; split_ifs with hs
  · exact le_csSup (bddAbove_llogLDeriv_sublevel s) ⟨le_rfl, by simp [hs.le]⟩
  · exact le_rfl
/-- Right-inverse identity: $\Phi'((\Phi')^{-1}(s)) = s$ for all $s \ge 0$. -/
@[simp] theorem llogLDeriv_llogLDerivInv {s : ℝ} (hs : 0 ≤ s) :
    llogLDeriv (llogLDerivInv s) = s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp
  obtain ⟨t₀, ht₀, hdt₀⟩ := surjOn_llogLDeriv_Ici hs
  suffices llogLDerivInv s = t₀ by rw [this, hdt₀]
  rw [llogLDerivInv_def, ite_eq_left_iff.2 fun h ↦ (h hs_pos).elim]
  refine le_antisymm (csSup_le ⟨t₀, ht₀, hdt₀.le⟩ fun t ht ↦ ?_)
    (le_csSup (bddAbove_llogLDeriv_sublevel s) ⟨ht₀, hdt₀.le⟩)
  by_contra hgt; push Not at hgt; linarith [strictMonoOn_llogLDeriv ht₀ ht.1 hgt, ht.2]
/-- Left-inverse identity: $(\Phi')^{-1}(\Phi'(t)) = t$ for all $t \ge 0$. -/
@[simp] theorem llogLDerivInv_llogLDeriv {t : ℝ} (ht : 0 ≤ t) : llogLDerivInv (llogLDeriv t) = t :=
  strictMonoOn_llogLDeriv.injOn (llogLDerivInv_nonneg _) ht
    (llogLDeriv_llogLDerivInv (llogLDeriv_nonneg ht))

/-- The complementary (convex conjugate) Young function $\Phi^*(s)$ of `llogL`. -/
def llogLConjugate (s : ℝ) : ℝ := MeasureTheory.nComplement llogL s
theorem llogLConjugate_def (s : ℝ) : llogLConjugate s = MeasureTheory.nComplement llogL s := (rfl)
/-- `llogLConjugate` is an $N$-function (`MeasureTheory.IsNFunction`). -/
theorem isNFunction_llogLConjugate : IsNFunction llogLConjugate := by
  rw [show llogLConjugate = MeasureTheory.nComplement llogL from funext llogLConjugate_def]
  exact isNFunction_llogL.nComplement
@[simp, grind =] theorem llogLConjugate_zero : llogLConjugate 0 = 0 := by
  rw [llogLConjugate_def]; exact isNFunction_llogL.nComplement_zero
@[simp, grind =] theorem llogLConjugate_neg (s : ℝ) : llogLConjugate (-s) = llogLConjugate s := by
  rw [llogLConjugate_def, llogLConjugate_def, nComplement_neg]
@[simp, grind =] theorem llogLConjugate_abs (s : ℝ) : llogLConjugate |s| = llogLConjugate s := by
  rw [llogLConjugate_def, llogLConjugate_def, nComplement_abs]
/-- Nonnegativity of `llogLConjugate s`. -/
theorem llogLConjugate_nonneg (s : ℝ) : 0 ≤ llogLConjugate s := by
  rw [llogLConjugate_def]; exact isNFunction_llogL.nComplement_nonneg s
/-- Supremum representation $\Phi^*(s) = \sup_{t \ge 0} (s t - \Phi(t))$ for $s \ge 0$. -/
theorem llogLConjugate_eq_sSup {s : ℝ} (hs : 0 ≤ s) :
    llogLConjugate s = sSup {y : ℝ | ∃ t ≥ 0, y = s * t - llogL t} := by
  rw [llogLConjugate_def, nComplement_def]; congr 1; ext y
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [abs_of_nonneg hs, mul_comm]
/-- Young's inequality $|v w| \le \Phi(v) + \Phi^*(w)$ for all $v, w \in \mathbb{R}$. -/
theorem abs_mul_le_llogL_add_llogLConjugate (v w : ℝ) :
    |v * w| ≤ llogL v + llogLConjugate w := by
  rw [llogLConjugate_def]; exact abs_mul_le_add_nComplement isNFunction_llogL v w
/-- Young's inequality $v w \le \Phi(v) + \Phi^*(w)$ for $v, w \ge 0$. -/
theorem mul_le_llogL_add_llogLConjugate {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    v * w ≤ llogL v + llogLConjugate w := by
  simpa [abs_of_nonneg (mul_nonneg hv hw)] using abs_mul_le_llogL_add_llogLConjugate v w

private lemma llogL_sub_ge_llogLDeriv_mul (t u : ℝ) :
    llogLDeriv t * (u - t) ≤ llogL u - llogL t := by
  rcases lt_trichotomy t u with htu | rfl | hut
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope llogL llogLDeriv htu
      continuous_llogL.continuousOn fun x _ ↦ hasDerivAt_llogL x
    have hmul := mul_le_mul_of_nonneg_right (strictMono_llogLDeriv hc.1).le (sub_pos.2 htu).le
    rwa [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 htu.ne')] at hmul
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope llogL llogLDeriv hut
      continuous_llogL.continuousOn fun x _ ↦ hasDerivAt_llogL x
    have hmul := mul_le_mul_of_nonneg_right (strictMono_llogLDeriv hc.2).le (sub_pos.2 hut).le
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hut.ne')] at hmul; linarith
/-- Legendre identity $\Phi^*(\Phi'(t)) = t \Phi'(t) - \Phi(t)$ for $t \ge 0$. -/
theorem llogLConjugate_llogLDeriv {t : ℝ} (ht : 0 ≤ t) :
    llogLConjugate (llogLDeriv t) = t * llogLDeriv t - llogL t := by
  have hd_nn : 0 ≤ llogLDeriv t := llogLDeriv_nonneg ht
  refine le_antisymm ?_ ?_
  · rw [llogLConjugate_eq_sSup hd_nn]; refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
    rintro _ ⟨u, _, rfl⟩; linarith [llogL_sub_ge_llogLDeriv_mul t u]
  · rw [llogLConjugate_def]
    have h := isNFunction_llogL.sub_le_nComplement ht (llogLDeriv t)
    rwa [abs_of_nonneg hd_nn] at h
/-- Explicit conjugate formula $\Phi^*(s) = s (\Phi')^{-1}(s) - \Phi((\Phi')^{-1}(s))$ for
$s \ge 0$. -/
theorem llogLConjugate_eq_mul_llogLDerivInv_sub {s : ℝ} (hs : 0 ≤ s) :
    llogLConjugate s = s * llogLDerivInv s - llogL (llogLDerivInv s) := by
  conv_lhs => rw [← llogLDeriv_llogLDerivInv hs]
  rw [llogLConjugate_llogLDeriv (llogLDerivInv_nonneg s), llogLDeriv_llogLDerivInv hs, mul_comm]
/-- Pointwise inequality $\Phi(t) \le t \Phi'(t)$ for $t \ge 0$. -/
theorem llogL_le_mul_llogLDeriv {t : ℝ} (ht : 0 ≤ t) : llogL t ≤ t * llogLDeriv t := by
  have h := llogLConjugate_nonneg (llogLDeriv t)
  rw [llogLConjugate_llogLDeriv ht] at h; linarith

/-! ### Associate Norm $\|\cdot\|_{\Phi, *}$ and Sharp Orlicz–Hölder Inequality -/

/-- Extended associate Orlicz norm
$\|g\|_{\Phi, *} = \sup_{\|f\|_\Phi \le 1} \int_{[0, 1]^d} |f(\boldsymbol{t}) g(\boldsymbol{t})|$
valued in $[0, \infty]$. -/
def eAssociateNorm (d : ℕ) (g : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (f : (Fin d → ℝ) → ℝ) (_ : Measurable f) (_ : eLlogLNorm d f ≤ 1),
    ∫⁻ t, ENNReal.ofReal |f t * g t| ∂cubeMeasure d
theorem eAssociateNorm_def (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    eAssociateNorm d g = ⨆ (f : (Fin d → ℝ) → ℝ) (_ : Measurable f) (_ : eLlogLNorm d f ≤ 1),
      ∫⁻ t, ENNReal.ofReal |f t * g t| ∂cubeMeasure d := (rfl)
/-- Real-valued associate Orlicz norm $\|g\|_{\Phi, *}$ on $[0, 1]^d$. -/
def associateNorm (d : ℕ) (g : (Fin d → ℝ) → ℝ) : ℝ := (eAssociateNorm d g).toReal
theorem associateNorm_def (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    associateNorm d g = (eAssociateNorm d g).toReal := (rfl)
/-- Nonnegativity of `associateNorm d g`. -/
theorem associateNorm_nonneg (d : ℕ) (g : (Fin d → ℝ) → ℝ) : 0 ≤ associateNorm d g :=
  ENNReal.toReal_nonneg
/-- Under `eAssociateNorm d g < ∞`, `ENNReal.ofReal (associateNorm d g)` recovers
`eAssociateNorm d g`. -/
theorem ofReal_associateNorm_eq_eAssociateNorm {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hfin : eAssociateNorm d g < ∞) :
    ENNReal.ofReal (associateNorm d g) = eAssociateNorm d g := by
  rw [associateNorm_def, ENNReal.ofReal_toReal hfin.ne]
@[simp, grind =] theorem eAssociateNorm_zero (d : ℕ) : eAssociateNorm d 0 = 0 := by
  simp [eAssociateNorm_def]
@[simp, grind =] theorem associateNorm_zero (d : ℕ) : associateNorm d 0 = 0 := by
  simp [associateNorm_def]
@[simp, grind =] theorem eAssociateNorm_neg (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    eAssociateNorm d (-g) = eAssociateNorm d g := by simp [eAssociateNorm_def]
@[simp, grind =] theorem associateNorm_neg (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    associateNorm d (-g) = associateNorm d g := by
  rw [associateNorm_def, eAssociateNorm_neg, ← associateNorm_def]
@[simp] theorem eAssociateNorm_abs (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    eAssociateNorm d (fun t ↦ |g t|) = eAssociateNorm d g := by simp [eAssociateNorm_def, abs_mul]
@[simp] theorem associateNorm_abs (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    associateNorm d (fun t ↦ |g t|) = associateNorm d g := by
  rw [associateNorm_def, eAssociateNorm_abs, ← associateNorm_def]
/-- Almost-everywhere congruence of `eAssociateNorm`. -/
theorem eAssociateNorm_congr_ae {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ} (h : g₁ =ᵐ[cubeMeasure d] g₂) :
    eAssociateNorm d g₁ = eAssociateNorm d g₂ := by
  rw [eAssociateNorm_def, eAssociateNorm_def]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    lintegral_congr_ae (h.mono fun _ ht ↦ by simp [ht])
/-- Almost-everywhere congruence of `associateNorm`. -/
theorem associateNorm_congr_ae {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ} (h : g₁ =ᵐ[cubeMeasure d] g₂) :
    associateNorm d g₁ = associateNorm d g₂ := by
  rw [associateNorm_def, eAssociateNorm_congr_ae h, ← associateNorm_def]
/-- Almost-everywhere monotonicity of `eAssociateNorm`. -/
theorem eAssociateNorm_mono_ae {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ}
    (h : ∀ᵐ t ∂cubeMeasure d, |g₁ t| ≤ |g₂ t|) :
    eAssociateNorm d g₁ ≤ eAssociateNorm d g₂ := by
  rw [eAssociateNorm_def]
  refine iSup₂_le fun f hf ↦ iSup_le fun hfn ↦
    (lintegral_mono_ae (h.mono fun _ ht ↦ ?_)).trans
      (le_iSup₂_of_le f hf (le_iSup_of_le hfn le_rfl))
  rw [abs_mul, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
/-- Scalar homogeneity of `eAssociateNorm`. -/
theorem eAssociateNorm_const_smul (d : ℕ) (c : ℝ) (g : (Fin d → ℝ) → ℝ) :
    eAssociateNorm d (c • g) = ‖c‖ₑ * eAssociateNorm d g := by
  rcases eq_or_ne c 0 with rfl | _; · simp
  rw [show ‖c‖ₑ = ENNReal.ofReal |c| by rw [← ofReal_norm, Real.norm_eq_abs],
    eAssociateNorm_def, eAssociateNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun t ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (abs_nonneg c), ← abs_mul, mul_left_comm]
/-- Scalar homogeneity of `associateNorm`. -/
theorem associateNorm_const_smul (d : ℕ) (c : ℝ) (g : (Fin d → ℝ) → ℝ) :
    associateNorm d (c • g) = |c| * associateNorm d g := by
  rw [associateNorm_def, eAssociateNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs, ← associateNorm_def]
/-- Triangle inequality for `eAssociateNorm`. -/
theorem eAssociateNorm_add_le {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ} (hg₁ : Measurable g₁) :
    eAssociateNorm d (g₁ + g₂) ≤ eAssociateNorm d g₁ + eAssociateNorm d g₂ := by
  rw [eAssociateNorm_def]; refine iSup₂_le fun f hf ↦ iSup_le fun hfn ↦ ?_
  have hpt : ∀ t, ENNReal.ofReal |f t * (g₁ t + g₂ t)| ≤
      ENNReal.ofReal |f t * g₁ t| + ENNReal.ofReal |f t * g₂ t| := fun t ↦ by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), mul_add]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
  have hm₁ : Measurable fun t ↦ ENNReal.ofReal |f t * g₁ t| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hf.mul hg₁))
  refine (lintegral_mono hpt).trans ?_; rw [lintegral_add_left hm₁]
  exact add_le_add (le_iSup₂_of_le f hf (le_iSup_of_le hfn le_rfl))
    (le_iSup₂_of_le f hf (le_iSup_of_le hfn le_rfl))
/-- Triangle inequality for `associateNorm` on functions with finite extended associate norm. -/
theorem associateNorm_add_le {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ} (hg₁ : Measurable g₁)
    (hfin₁ : eAssociateNorm d g₁ < ∞) (hfin₂ : eAssociateNorm d g₂ < ∞) :
    associateNorm d (g₁ + g₂) ≤ associateNorm d g₁ + associateNorm d g₂ := by
  rw [associateNorm_def, associateNorm_def, associateNorm_def,
    ← ENNReal.toReal_add hfin₁.ne hfin₂.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin₁.ne, hfin₂.ne⟩) (eAssociateNorm_add_le hg₁)
private lemma eLlogLNorm_const_kappa (d : ℕ) : eLlogLNorm d (fun _ ↦ kappa) = 1 := by
  have heq : (fun _ : Fin d → ℝ ↦ kappa) = kappa • fun _ ↦ (1 : ℝ) := by ext; simp
  rw [heq, eLlogLNorm_const_smul, eLlogLNorm_const_one, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg kappa_nonneg, ← ENNReal.ofReal_mul kappa_nonneg,
    mul_inv_cancel₀ kappa_pos.ne', ENNReal.ofReal_one]
/-- Testing against the constant function $\kappa$ yields
$\kappa \int_{[0, 1]^d} |g| \le \|g\|_{\Phi, *}$ in $[0, \infty]$. -/
theorem kappa_mul_lintegral_le_eAssociateNorm (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    ENNReal.ofReal kappa * ∫⁻ t, ENNReal.ofReal |g t| ∂cubeMeasure d ≤ eAssociateNorm d g := by
  have hle : ∫⁻ t, ENNReal.ofReal |(fun _ : Fin d → ℝ ↦ kappa) t * g t| ∂cubeMeasure d ≤
      eAssociateNorm d g := by
    rw [eAssociateNorm_def]
    exact le_iSup₂_of_le (fun _ ↦ kappa) measurable_const
      (le_iSup_of_le (eLlogLNorm_const_kappa d).le le_rfl)
  refine (le_of_eq ?_).trans hle
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ by
    rw [← ENNReal.ofReal_mul kappa_nonneg, abs_mul, abs_of_nonneg kappa_nonneg]

/-- Extended $L_1$ bound $\int_{[0, 1]^d} |g| \le \kappa^{-1} \|g\|_{\Phi, *}$. -/
theorem lintegral_abs_le_inv_kappa_mul_eAssociateNorm (d : ℕ) (g : (Fin d → ℝ) → ℝ) :
    ∫⁻ t, ENNReal.ofReal |g t| ∂cubeMeasure d ≤ ENNReal.ofReal kappa⁻¹ * eAssociateNorm d g := by
  have h := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal kappa⁻¹)
    (kappa_mul_lintegral_le_eAssociateNorm d g) zero_le
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 kappa_nonneg),
    inv_mul_cancel₀ kappa_pos.ne', ENNReal.ofReal_one, one_mul] at h

/-- Extended associate norm of the constant function $1$ equals $\kappa$. -/
@[simp] theorem eAssociateNorm_const_one (d : ℕ) :
    eAssociateNorm d (fun _ ↦ 1) = ENNReal.ofReal kappa := by
  refine le_antisymm ?_ (by simpa using kappa_mul_lintegral_le_eAssociateNorm d (fun _ ↦ 1))
  rw [eAssociateNorm_def]; refine iSup₂_le fun f hf ↦ iSup_le fun hfn ↦ ?_
  have heq : (∫⁻ t, ENNReal.ofReal |f t * 1| ∂cubeMeasure d) = eLpNorm f 1 (cubeMeasure d) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact lintegral_congr fun t ↦ by rw [mul_one, ← Real.norm_eq_abs, ofReal_norm]
  rw [heq]; exact (eLpNorm_one_le_kappa_mul_eLlogLNorm hf).trans
    ((mul_le_mul_of_nonneg_left hfn zero_le).trans_eq (mul_one _))
/-- Real associate norm of the constant function $1$ equals $\kappa$. -/
@[simp] theorem associateNorm_const_one (d : ℕ) : associateNorm d (fun _ ↦ 1) = kappa := by
  rw [associateNorm_def, eAssociateNorm_const_one, ENNReal.toReal_ofReal kappa_nonneg]
/-- Nullity characterization for `eAssociateNorm` on Borel measurable functions. -/
theorem eAssociateNorm_eq_zero_iff_ae_zero {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) :
    eAssociateNorm d g = 0 ↔ g =ᵐ[cubeMeasure d] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ (eAssociateNorm_congr_ae hae).trans (eAssociateNorm_zero d)⟩
  have hle := lintegral_abs_le_inv_kappa_mul_eAssociateNorm d g; rw [h0, mul_zero] at hle
  exact ((lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp hg))).1 (nonpos_iff_eq_zero.1 hle)).mono fun _ ht ↦
    abs_eq_zero.1 (le_antisymm (ENNReal.ofReal_eq_zero.1 ht) (abs_nonneg _))
/-- Nullity characterization for `associateNorm` under `eAssociateNorm d g < ∞`. -/
theorem associateNorm_eq_zero_iff_ae_zero {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    (hfin : eAssociateNorm d g < ∞) : associateNorm d g = 0 ↔ g =ᵐ[cubeMeasure d] 0 := by
  rw [associateNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin.ne,
    eAssociateNorm_eq_zero_iff_ae_zero hg]
/-- Every measurable function with `eAssociateNorm d g < ∞` is integrable on $[0, 1]^d$. -/
theorem integrable_of_eAssociateNorm_lt_top {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    (hfin : eAssociateNorm d g < ∞) : Integrable g (cubeMeasure d) := by
  have hlt := (lintegral_abs_le_inv_kappa_mul_eAssociateNorm d g).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  exact (integrable_norm_iff hg.aestronglyMeasurable).1
    (((lintegral_ofReal_ne_top_iff_integrable
      (continuous_abs.measurable.comp hg).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).1 hlt.ne).congr
      (Eventually.of_forall fun t ↦ (Real.norm_eq_abs (g t)).symm))
/-- Real $L_1$ bound $\int_{[0, 1]^d} |g(\boldsymbol{t})|\,\mathrm{d}\boldsymbol{t} \le
\kappa^{-1} \|g\|_{\Phi, *}$ for measurable $g$ with finite associate norm. -/
theorem integral_abs_le_inv_kappa_mul_associateNorm {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : Measurable g) (hfin : eAssociateNorm d g < ∞) :
    ∫ t, |g t| ∂cubeMeasure d ≤ kappa⁻¹ * associateNorm d g := by
  have hint := (integrable_of_eAssociateNorm_lt_top hg hfin).abs
  have hle := lintegral_abs_le_inv_kappa_mul_eAssociateNorm d g
  rwa [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ← ofReal_associateNorm_eq_eAssociateNorm hfin,
    ← ENNReal.ofReal_mul (inv_nonneg.2 kappa_nonneg),
    ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (inv_nonneg.2 kappa_nonneg) (associateNorm_nonneg d g))] at hle

/-- Real supremum representation
$\|g\|_{\Phi, *} = \sup_{\|f\|_\Phi \le 1} \int_{[0, 1]^d} |f(\boldsymbol{t}) g(\boldsymbol{t})|$
for measurable $g$ with finite associate norm. -/
theorem associateNorm_eq_sSup {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Measurable g)
    (hfin : eAssociateNorm d g < ∞) :
    associateNorm d g = sSup {v : ℝ | ∃ f : (Fin d → ℝ) → ℝ,
      Measurable f ∧ MemOrlicz llogLYoung f (cubeMeasure d) ∧
        llogLNorm d f ≤ 1 ∧ v = ∫ t, |f t * g t| ∂cubeMeasure d} := by
  set S : Set ℝ := {v : ℝ | ∃ f : (Fin d → ℝ) → ℝ,
    Measurable f ∧ MemOrlicz llogLYoung f (cubeMeasure d) ∧
      llogLNorm d f ≤ 1 ∧ v = ∫ t, |f t * g t| ∂cubeMeasure d}
  have h0_mem : (0 : ℝ) ∈ S :=
    ⟨0, measurable_const, memOrlicz_of_bound_on_unitCube measurable_const ⟨0, fun _ _ ↦ by simp⟩,
      by simp, by simp⟩
  have h_int_of_le : ∀ {f : (Fin d → ℝ) → ℝ}, Measurable f → eLlogLNorm d f ≤ 1 →
      Integrable (fun t ↦ |f t * g t|) (cubeMeasure d) := fun {f} hf he1 ↦ by
    have hlint_le : ∫⁻ t, ENNReal.ofReal |f t * g t| ∂cubeMeasure d ≤ eAssociateNorm d g := by
      rw [eAssociateNorm_def]; exact le_iSup₂_of_le f hf (le_iSup_of_le he1 le_rfl)
    exact (lintegral_ofReal_ne_top_iff_integrable
      (continuous_abs.measurable.comp (hf.mul hg)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).1 (hlint_le.trans_lt hfin).ne
  have h_ub : ∀ v ∈ S, v ≤ associateNorm d g := by
    rintro _ ⟨f, hf, hf_mem, hfn, rfl⟩
    have he1 : eLlogLNorm d f ≤ 1 := by
      rw [← ofReal_llogLNorm_eq_eLlogLNorm hf_mem, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hfn
    have hlint_le : ∫⁻ t, ENNReal.ofReal |f t * g t| ∂cubeMeasure d ≤ eAssociateNorm d g := by
      rw [eAssociateNorm_def]; exact le_iSup₂_of_le f hf (le_iSup_of_le he1 le_rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal (h_int_of_le hf he1)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hlint_le
    rw [associateNorm_def]; exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 hlint_le
  have hbdd : BddAbove S := ⟨associateNorm d g, h_ub⟩
  refine le_antisymm ?_ (csSup_le ⟨0, h0_mem⟩ h_ub)
  rw [associateNorm_def]; refine ENNReal.toReal_le_of_le_ofReal (le_csSup hbdd h0_mem) ?_
  rw [eAssociateNorm_def]; refine iSup₂_le fun f hf ↦ iSup_le fun he1 ↦ ?_
  have hf_mem : MemOrlicz llogLYoung f (cubeMeasure d) :=
    memOrlicz_iff.2 ⟨hf.aestronglyMeasurable,
      by rw [← eLlogLNorm_def]; exact he1.trans_lt ENNReal.one_lt_top⟩
  have hfn : llogLNorm d f ≤ 1 := by
    rw [llogLNorm_eq_toReal_eLlogLNorm]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top he1).trans_eq ENNReal.toReal_one
  rw [← ofReal_integral_eq_lintegral_ofReal (h_int_of_le hf he1)
    (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨f, hf, hf_mem, hfn, rfl⟩)

private lemma lintegral_abs_mul_le_of_lt_top {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hfin : eLlogLNorm d f < ∞) :
    ∫⁻ t, ENNReal.ofReal |f t * g t| ∂cubeMeasure d ≤ eLlogLNorm d f * eAssociateNorm d g := by
  rcases eq_or_ne (eLlogLNorm d f) 0 with h0 | hne0
  · have hae0 := (eLlogLNorm_eq_zero_iff hf.aestronglyMeasurable).1 h0
    rw [(lintegral_congr_ae (hae0.mono fun _ ht ↦ by simp [ht])).trans lintegral_zero, h0,
      zero_mul]
  set r := llogLNorm d f with hr_def
  have hr_pos : 0 < r := by
    rw [hr_def, llogLNorm_eq_toReal_eLlogLNorm]; exact ENNReal.toReal_pos hne0 hfin.ne
  have he_eq : eLlogLNorm d f = ENNReal.ofReal r := by
    rw [hr_def, llogLNorm_eq_toReal_eLlogLNorm, ENNReal.ofReal_toReal hfin.ne]
  let f₁ : (Fin d → ℝ) → ℝ := r⁻¹ • f
  have hf₁_norm : eLlogLNorm d f₁ ≤ 1 := by
    rw [eLlogLNorm_const_smul, he_eq, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr_pos), ← ENNReal.ofReal_mul (inv_nonneg.2 hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne', ENNReal.ofReal_one]
  have hle : ∫⁻ t, ENNReal.ofReal |f₁ t * g t| ∂cubeMeasure d ≤ eAssociateNorm d g := by
    rw [eAssociateNorm_def]
    exact le_iSup₂_of_le f₁ (hf.const_smul r⁻¹) (le_iSup_of_le hf₁_norm le_rfl)
  have hmul := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal r) hle zero_le
  rw [← he_eq] at hmul; refine (le_of_eq ?_).trans hmul
  rw [he_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun t ↦ by
    simp only [f₁, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hr_pos.le]; congr 1
    rw [mul_assoc (r⁻¹), abs_mul (r⁻¹), abs_of_pos (inv_pos.2 hr_pos), ← mul_assoc,
      mul_inv_cancel₀ hr_pos.ne', one_mul]

/-- Extended unconditional Orlicz–Hölder inequality:
$\int_{[0, 1]^d} |f g| \le \|f\|_\Phi \|g\|_{\Phi, *}$ in $[0, \infty]$ for every measurable $f$
and arbitrary $g$. -/
theorem lintegral_abs_mul_le_eLlogLNorm_mul_eAssociateNorm {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) :
    ∫⁻ t, ENNReal.ofReal |f t * g t| ∂cubeMeasure d ≤ eLlogLNorm d f * eAssociateNorm d g := by
  rcases lt_or_eq_of_le (le_top : eLlogLNorm d f ≤ ∞) with hfin | htop
  · exact lintegral_abs_mul_le_of_lt_top hf hfin
  rcases eq_or_ne (eAssociateNorm d g) 0 with hg0 | hg_ne0
  · obtain ⟨h, hh_meas, hh_le, hh_eq⟩ :=
      exists_measurable_le_lintegral_eq (cubeMeasure d) fun t ↦ ENNReal.ofReal |f t * g t|
    rw [hh_eq, htop, hg0, mul_zero]
    let S : ℕ → Set (Fin d → ℝ) := fun n ↦ {t | |f t| ≤ (n : ℝ)}
    have hS_meas : ∀ n, MeasurableSet (S n) := fun _ ↦
      measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
    have hmono : Monotone fun n t ↦ (S n).indicator h t := fun m n hmn t ↦ by
      dsimp only; by_cases htm : t ∈ S m
      · have htn : t ∈ S n := show |f t| ≤ (n : ℝ) from le_trans htm (Nat.cast_le.2 hmn)
        rw [Set.indicator_of_mem htm, Set.indicator_of_mem htn]
      · rw [Set.indicator_of_notMem htm]; exact zero_le
    have hsup_eq : (fun t ↦ ⨆ n : ℕ, (S n).indicator h t) = h := by
      ext t; obtain ⟨n, hn⟩ := exists_nat_ge |f t|
      exact le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ t)
        (le_of_eq_of_le (Set.indicator_of_mem (s := S n) hn h).symm
          (le_iSup (fun m : ℕ ↦ (S m).indicator h t) n))
    rw [← hsup_eq, lintegral_iSup (fun n ↦ hh_meas.indicator (hS_meas n)) hmono]
    refine iSup_le fun n ↦ ?_
    let fn : (Fin d → ℝ) → ℝ := (S n).indicator f
    have hfn_meas : Measurable fn := hf.indicator (hS_meas n)
    have hfn_fin : eLlogLNorm d fn < ∞ := by
      rw [eLlogLNorm_def]
      exact (memOrlicz_of_bound_on_unitCube hfn_meas ⟨n, fun t _ ↦ by
        dsimp [fn]; by_cases ht : t ∈ S n
        · rw [Set.indicator_of_mem ht]; exact ht
        · rw [Set.indicator_of_notMem ht, abs_zero]; exact Nat.cast_nonneg n⟩).eLuxemburgNorm_lt_top
    have hpt : ∀ t, (S n).indicator h t ≤ ENNReal.ofReal |fn t * g t| := fun t ↦ by
      dsimp [fn]; by_cases ht : t ∈ S n
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; exact hh_le t
      · rw [Set.indicator_of_notMem ht]; exact zero_le
    exact (lintegral_mono hpt).trans
      ((lintegral_abs_mul_le_of_lt_top hfn_meas hfn_fin).trans_eq (by rw [hg0, mul_zero]))
  · rw [htop, ENNReal.top_mul hg_ne0]; exact le_top
/-- Integrability of `f * g` for measurable $f \in L^\Phi([0, 1]^d)$ and measurable $g$ with
$\|g\|_{\Phi, *} < \infty$. -/
theorem integrable_mul_of_memOrlicz_of_eAssociateNorm_lt_top {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hf_mem : MemOrlicz llogLYoung f (cubeMeasure d))
    (hg : Measurable g) (hg_fin : eAssociateNorm d g < ∞) :
    Integrable (fun t ↦ f t * g t) (cubeMeasure d) := by
  have hf_fin : eLlogLNorm d f < ∞ := by rw [eLlogLNorm_def]; exact hf_mem.eLuxemburgNorm_lt_top
  have hlt := (lintegral_abs_mul_le_eLlogLNorm_mul_eAssociateNorm (g := g) hf).trans_lt
    (ENNReal.mul_lt_top hf_fin hg_fin)
  exact (integrable_norm_iff (hf.mul hg).aestronglyMeasurable).1
    (((lintegral_ofReal_ne_top_iff_integrable
      (continuous_abs.measurable.comp (hf.mul hg)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).1 hlt.ne).congr
      (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm))
/-- Real Orlicz–Hölder inequality on $L^\Phi([0, 1]^d)$:
$\int_{[0, 1]^d} |f(\boldsymbol{t}) g(\boldsymbol{t})|\,\mathrm{d}\boldsymbol{t} \le
\|f\|_\Phi \|g\|_{\Phi, *}$. -/
theorem integral_abs_mul_le_llogLNorm_mul_associateNorm_of_memOrlicz {d : ℕ}
    {f g : (Fin d → ℝ) → ℝ} (hf : Measurable f) (hf_mem : MemOrlicz llogLYoung f (cubeMeasure d))
    (hg : Measurable g) (hg_fin : eAssociateNorm d g < ∞) :
    ∫ t, |f t * g t| ∂cubeMeasure d ≤ llogLNorm d f * associateNorm d g := by
  have hint := (integrable_mul_of_memOrlicz_of_eAssociateNorm_lt_top hf hf_mem hg hg_fin).abs
  have hle := lintegral_abs_mul_le_eLlogLNorm_mul_eAssociateNorm (g := g) hf
  rwa [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ← ofReal_llogLNorm_eq_eLlogLNorm hf_mem, ← ofReal_associateNorm_eq_eAssociateNorm hg_fin,
    ← ENNReal.ofReal_mul (llogLNorm_nonneg d f),
    ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (llogLNorm_nonneg d f) (associateNorm_nonneg d g))] at hle
/-- Real Orlicz–Hölder inequality for measurable $f$ bounded on $[0, 1]^d$ and measurable $g$ with
$\|g\|_{\Phi, *} < \infty$. -/
theorem integral_abs_mul_le_llogLNorm_mul_associateNorm {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Measurable f) (hfb : ∃ M, ∀ t ∈ unitCube d, |f t| ≤ M)
    (hg : Measurable g) (hg_fin : eAssociateNorm d g < ∞) :
    ∫ t, |f t * g t| ∂cubeMeasure d ≤ llogLNorm d f * associateNorm d g :=
  integral_abs_mul_le_llogLNorm_mul_associateNorm_of_memOrlicz hf
    (memOrlicz_of_bound_on_unitCube hf hfb) hg hg_fin

/-- Normalization denominator of the Orlicz–Hölder norming function. -/
def normingDenom (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ s, (|f s| / llogLNorm d f) * llogLDeriv (|f s| / llogLNorm d f) ∂cubeMeasure d
theorem normingDenom_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) : normingDenom d f =
    ∫ s, (|f s| / llogLNorm d f) * llogLDeriv (|f s| / llogLNorm d f) ∂cubeMeasure d := (rfl)
/-- The Orlicz–Hölder norming function $g_f$ associated with a bounded measurable function $f$ not
almost everywhere zero on $[0, 1]^d$. -/
def normingFun (d : ℕ) (f : (Fin d → ℝ) → ℝ) (t : Fin d → ℝ) : ℝ :=
  llogLDeriv (|f t| / llogLNorm d f) / normingDenom d f
theorem normingFun_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) (t : Fin d → ℝ) :
    normingFun d f t = llogLDeriv (|f t| / llogLNorm d f) / normingDenom d f := (rfl)
/-- Borel measurability of `normingFun d f`. -/
@[fun_prop] theorem measurable_normingFun {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (normingFun d f) := by
  rw [show normingFun d f = fun t ↦ llogLDeriv (|f t| / llogLNorm d f) / normingDenom d f from
    funext (normingFun_def d f)]
  exact (measurable_llogLDeriv.comp ((continuous_abs.measurable.comp hf).div_const _)).div_const _
/-- Nonnegativity of `normingDenom d f`. -/
theorem normingDenom_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) : 0 ≤ normingDenom d f := by
  rw [normingDenom_def]
  exact integral_nonneg fun s ↦ mul_nonneg (div_nonneg (abs_nonneg _) (llogLNorm_nonneg d f))
    (llogLDeriv_nonneg (div_nonneg (abs_nonneg _) (llogLNorm_nonneg d f)))
/-- Pointwise nonnegativity of `normingFun d f`. -/
theorem normingFun_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) (t : Fin d → ℝ) :
    0 ≤ normingFun d f t := by
  rw [normingFun_def]
  exact div_nonneg (llogLDeriv_nonneg (div_nonneg (abs_nonneg _) (llogLNorm_nonneg d f)))
    (normingDenom_nonneg d f)

private lemma integrable_normingDenom_integrand {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ t ∈ unitCube d, |f t| ≤ M) :
    Integrable (fun s ↦ (|f s| / llogLNorm d f) * llogLDeriv (|f s| / llogLNorm d f))
      (cubeMeasure d) := by
  obtain ⟨M, hM⟩ := hfb; set B : ℝ := max M 0 / llogLNorm d f
  have hB_nn : 0 ≤ B := div_nonneg (le_max_right M 0) (llogLNorm_nonneg d f)
  have hmeas_u : Measurable fun s ↦ |f s| / llogLNorm d f :=
    (continuous_abs.measurable.comp hf).div_const _
  refine (integrable_const (B * llogLDeriv B)).mono'
    (hmeas_u.mul (measurable_llogLDeriv.comp hmeas_u)).aestronglyMeasurable
    ((ae_mem_unitCube d).mono fun s hs ↦ ?_)
  have hu_nn : 0 ≤ |f s| / llogLNorm d f := div_nonneg (abs_nonneg _) (llogLNorm_nonneg d f)
  have hu_le : |f s| / llogLNorm d f ≤ B :=
    div_le_div_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (llogLNorm_nonneg d f)
  rw [Real.norm_of_nonneg (mul_nonneg hu_nn (llogLDeriv_nonneg hu_nn))]
  exact mul_le_mul hu_le (strictMonoOn_llogLDeriv.monotoneOn hu_nn hB_nn hu_le)
    (llogLDeriv_nonneg hu_nn) hB_nn

/-- Lower bound $1 \le n_f$ (and strict positivity) on `normingDenom d f` for bounded measurable
$f$ not almost everywhere zero. -/
theorem one_le_normingDenom {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ t ∈ unitCube d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    1 ≤ normingDenom d f := by
  have hf_mem := memOrlicz_of_bound_on_unitCube hf hfb
  have hr := llogLNorm_pos_of_not_ae_zero_of_memOrlicz hf_mem hne
  rw [← llogLModular_div_llogLNorm_eq_one_of_memOrlicz hf_mem hne, llogLModular_def,
    normingDenom_def]
  refine integral_mono (integrable_llogL_div_of_memOrlicz hf_mem hr)
    (integrable_normingDenom_integrand hf hfb) fun s ↦ ?_
  rw [← llogL_abs (f s / llogLNorm d f), abs_div, abs_of_pos hr]
  exact llogL_le_mul_llogLDeriv (div_nonneg (abs_nonneg _) hr.le)

/-- Exact extended associate norm $\|g_f\|_{\Phi, *} = 1$ of the norming function $g_f$. -/
theorem eAssociateNorm_normingFun {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ t ∈ unitCube d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    eAssociateNorm d (normingFun d f) = 1 := by
  have hf_mem := memOrlicz_of_bound_on_unitCube hf hfb
  have hr := llogLNorm_pos_of_not_ae_zero_of_memOrlicz hf_mem hne
  have hden_pos : 0 < normingDenom d f := zero_lt_one.trans_le (one_le_normingDenom hf hfb hne)
  have hint_num := integrable_normingDenom_integrand hf hfb
  have hmod_f : ∫ s, llogL (|f s| / llogLNorm d f) ∂cubeMeasure d = 1 := by
    rw [← llogLModular_div_llogLNorm_eq_one_of_memOrlicz hf_mem hne, llogLModular_def]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      dsimp only; rw [← llogL_abs (f s / llogLNorm d f), abs_div, abs_of_pos hr])
  have hint_phi_f' : Integrable (fun s ↦ llogL (|f s| / llogLNorm d f)) (cubeMeasure d) :=
    (integrable_llogL_div_of_memOrlicz hf_mem hr).congr (Eventually.of_forall fun s ↦ by
      dsimp only; rw [← llogL_abs (f s / llogLNorm d f), abs_div, abs_of_pos hr])
  refine le_antisymm ?_ ?_
  · rw [eAssociateNorm_def]; refine iSup₂_le fun h hh ↦ iSup_le fun hhn ↦ ?_
    have hh_mem : MemOrlicz llogLYoung h (cubeMeasure d) :=
      memOrlicz_iff.2 ⟨hh.aestronglyMeasurable,
        by rw [← eLlogLNorm_def]; exact hhn.trans_lt ENNReal.one_lt_top⟩
    have hhn_real : llogLNorm d h ≤ 1 := by
      rw [llogLNorm_eq_toReal_eLlogLNorm]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hhn).trans_eq ENNReal.toReal_one
    have hmod_h : ∫ t, llogL (h t) ∂cubeMeasure d ≤ 1 := by
      simpa [llogLModular_def] using
        (llogLNorm_le_iff_llogLModular_div_le_one hh_mem zero_lt_one).1 hhn_real
    have hint_phi_h := integrable_llogL_of_memOrlicz hh_mem
    let maj : (Fin d → ℝ) → ℝ := ((fun t ↦ llogL (h t)) +
      fun t ↦ (|f t| / llogLNorm d f) * llogLDeriv (|f t| / llogLNorm d f)) -
      fun t ↦ llogL (|f t| / llogLNorm d f)
    have hint_maj : Integrable maj (cubeMeasure d) := (hint_phi_h.add hint_num).sub hint_phi_f'
    have hpt : ∀ t, |h t| * llogLDeriv (|f t| / llogLNorm d f) ≤ maj t := fun t ↦ by
      have hu_nn : 0 ≤ |f t| / llogLNorm d f := div_nonneg (abs_nonneg _) hr.le
      have hy := mul_le_llogL_add_llogLConjugate (abs_nonneg (h t)) (llogLDeriv_nonneg hu_nn)
      rw [llogL_abs, llogLConjugate_llogLDeriv hu_nn] at hy
      simp only [maj, Pi.sub_apply, Pi.add_apply]; linarith
    have hint_prod : Integrable (fun t ↦ |h t| * llogLDeriv (|f t| / llogLNorm d f))
        (cubeMeasure d) :=
      hint_maj.mono' ((continuous_abs.measurable.comp hh).mul (measurable_llogLDeriv.comp
        ((continuous_abs.measurable.comp hf).div_const _))).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
            (llogLDeriv_nonneg (div_nonneg (abs_nonneg _) hr.le)))]; exact hpt t)
    have hcongr_hg : (fun t ↦ |h t * normingFun d f t|) =
        fun t ↦ (|h t| * llogLDeriv (|f t| / llogLNorm d f)) / normingDenom d f := by
      ext t; rw [abs_mul, abs_of_nonneg (normingFun_nonneg d f t), normingFun_def, mul_div_assoc]
    have hint_hg : Integrable (fun t ↦ |h t * normingFun d f t|) (cubeMeasure d) := by
      rw [hcongr_hg]; exact hint_prod.div_const _
    have hint_le : ∫ t, |h t * normingFun d f t| ∂cubeMeasure d ≤ 1 := by
      rw [hcongr_hg, integral_div, div_le_one hden_pos]
      have hmono := integral_mono hint_prod hint_maj hpt
      have hmaj_int : ∫ t, maj t ∂cubeMeasure d =
          ∫ t, llogL (h t) ∂cubeMeasure d + normingDenom d f - 1 := by
        rw [integral_sub' (hint_phi_h.add hint_num) hint_phi_f',
          integral_add' hint_phi_h hint_num, hmod_f, ← normingDenom_def]
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_hg (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hint_le
  · let h₀ : (Fin d → ℝ) → ℝ := (llogLNorm d f)⁻¹ • f
    have hh₀_norm : eLlogLNorm d h₀ ≤ 1 := by
      rw [eLlogLNorm_const_smul, ← ofReal_llogLNorm_eq_eLlogLNorm hf_mem, ← ofReal_norm,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
        inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
    have hcongr : (fun t ↦ |h₀ t * normingFun d f t|) =
        fun t ↦ ((|f t| / llogLNorm d f) * llogLDeriv (|f t| / llogLNorm d f)) /
          normingDenom d f := by
      ext t; dsimp only [h₀, Pi.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hr), abs_of_nonneg (normingFun_nonneg d f t),
        normingFun_def, inv_mul_eq_div, mul_div_assoc]
    have hlint_eq : ∫⁻ t, ENNReal.ofReal |h₀ t * normingFun d f t| ∂cubeMeasure d = 1 := by
      rw [lintegral_congr fun t ↦ congrArg ENNReal.ofReal (congrFun hcongr t),
        ← ofReal_integral_eq_lintegral_ofReal (hint_num.div_const _)
          (Eventually.of_forall fun t ↦ div_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) hr.le)
            (llogLDeriv_nonneg (div_nonneg (abs_nonneg _) hr.le))) hden_pos.le),
        integral_div, ← normingDenom_def, div_self hden_pos.ne', ENNReal.ofReal_one]
    rw [← hlint_eq, eAssociateNorm_def]
    exact le_iSup₂_of_le h₀ (hf.const_smul _) (le_iSup_of_le hh₀_norm le_rfl)
/-- Exact real associate norm $\|g_f\|_{\Phi, *} = 1$ of the norming function $g_f$. -/
theorem associateNorm_normingFun {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ t ∈ unitCube d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    associateNorm d (normingFun d f) = 1 := by
  rw [associateNorm_def, eAssociateNorm_normingFun hf hfb hne, ENNReal.toReal_one]
/-- Sharp Orlicz–Hölder attainment
$\int_{[0, 1]^d} |f(\boldsymbol{t})| g_f(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t} = \|f\|_\Phi$. -/
theorem integral_abs_mul_normingFun {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ t ∈ unitCube d, |f t| ≤ M) (hne : ¬(f =ᵐ[cubeMeasure d] 0)) :
    ∫ t, |f t| * normingFun d f t ∂cubeMeasure d = llogLNorm d f := by
  have hr := llogLNorm_pos_of_not_ae_zero_of_memOrlicz (memOrlicz_of_bound_on_unitCube hf hfb) hne
  have hden_pos : 0 < normingDenom d f := zero_lt_one.trans_le (one_le_normingDenom hf hfb hne)
  have heq : (fun t ↦ |f t| * normingFun d f t) =
      fun t ↦ llogLNorm d f * (((|f t| / llogLNorm d f) *
        llogLDeriv (|f t| / llogLNorm d f)) / normingDenom d f) := by
    ext t; rw [normingFun_def]; field_simp [hr.ne', hden_pos.ne']
  rw [heq, integral_const_mul, integral_div, ← normingDenom_def, div_self hden_pos.ne', mul_one]

/-! ### Anchored Sobolev–Orlicz Space $\mathcal{F}_d$ -/

/-- The anchored primitive $\boldsymbol{x} \mapsto \int_{[\boldsymbol{0}, \boldsymbol{x}]}
g(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t}$ with respect to `cubeMeasure d`. -/
def anchoredPrimitive (d : ℕ) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ t in Set.Icc 0 x, g t ∂cubeMeasure d
theorem anchoredPrimitive_def (d : ℕ) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    anchoredPrimitive d g x = ∫ t in Set.Icc 0 x, g t ∂cubeMeasure d := (rfl)
@[simp, grind =] theorem anchoredPrimitive_zero (d : ℕ) : anchoredPrimitive d 0 = 0 := by
  ext x; simp [anchoredPrimitive_def]
/-- Scalar homogeneity of `anchoredPrimitive`. -/
theorem anchoredPrimitive_smul (d : ℕ) (c : ℝ) (g : (Fin d → ℝ) → ℝ) :
    anchoredPrimitive d (c • g) = c • anchoredPrimitive d g := by
  ext x; simp [anchoredPrimitive_def, integral_const_mul]
/-- Additivity of `anchoredPrimitive` on integrable functions. -/
theorem anchoredPrimitive_add {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ}
    (hg₁ : Integrable g₁ (cubeMeasure d)) (hg₂ : Integrable g₂ (cubeMeasure d)) :
    anchoredPrimitive d (g₁ + g₂) = anchoredPrimitive d g₁ + anchoredPrimitive d g₂ := by
  ext x; simp only [anchoredPrimitive_def, Pi.add_apply]
  exact integral_add hg₁.restrict hg₂.restrict
/-- Almost-everywhere congruence of `anchoredPrimitive`. -/
theorem anchoredPrimitive_congr_ae {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ}
    (h : g₁ =ᵐ[cubeMeasure d] g₂) : anchoredPrimitive d g₁ = anchoredPrimitive d g₂ := by
  ext x; rw [anchoredPrimitive_def, anchoredPrimitive_def]
  exact setIntegral_congr_ae measurableSet_Icc (h.mono fun _ ht _ ↦ ht)
/-- For $\boldsymbol{x} \in [0, 1]^d$, `anchoredPrimitive d g x` coincides with the Lebesgue set
integral over $[\boldsymbol{0}, \boldsymbol{x}]$. -/
theorem anchoredPrimitive_eq_setIntegral {d : ℕ} (g : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) :
    anchoredPrimitive d g x = ∫ t in Set.Icc (0 : Fin d → ℝ) x, g t := by
  have hsub : Set.Icc (0 : Fin d → ℝ) x ⊆ unitCube d := fun t ht ↦
    mem_unitCube.2 fun j ↦ ⟨ht.1 j, (ht.2 j).trans (mem_unitCube.1 hx j).2⟩
  rw [anchoredPrimitive_def, cubeMeasure_def, Measure.restrict_restrict_of_subset hsub]

private instance instNullSingletonClassRestrictIcc :
    NullSingletonClass (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨fun x ↦ by rw [Measure.restrict_apply (measurableSet_singleton x)]
              exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
private lemma indicator_ae_eq_of_ae_eq_set {α β : Type*} [MeasurableSpace α] [Zero β]
    {μ : Measure α} {s t : Set α} (h : s =ᵐ[μ] t) (f : α → β) :
    s.indicator f =ᵐ[μ] t.indicator f :=
  h.mono fun x hx ↦ by
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (hx.1 hxs)]
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem (mt hx.2 hxs)]
private lemma coordLt_left_ae_eq_Iic {d : ℕ} (x : Fin d → ℝ) :
    {s : Fin d → ℝ | coordLt s x} =ᵐ[cubeMeasure d] Set.Iic x := by
  rw [show {s : Fin d → ℝ | coordLt s x} = Set.univ.pi fun j : Fin d ↦ Set.Iio (x j) by
    ext s; simp [coordLt_iff], cubeMeasure_eq_pi]; exact Measure.univ_pi_Iio_ae_eq_Iic
private lemma coordLt_right_ae_eq_Ici {d : ℕ} (x : Fin d → ℝ) :
    {s : Fin d → ℝ | coordLt x s} =ᵐ[cubeMeasure d] Set.Ici x := by
  rw [setOf_coordLt_eq_univ_pi, cubeMeasure_eq_pi]; exact Measure.univ_pi_Ioi_ae_eq_Ici

/-- Strict-order indicator representation
$\int_{[\boldsymbol{0}, \boldsymbol{x}]} g(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t} =
\int_{[0, 1]^d} g(\boldsymbol{t}) \mathbf{1}_{\{\boldsymbol{t} < \boldsymbol{x}\}}\,
\mathrm{d}\boldsymbol{t}$ for $\boldsymbol{x} \in [0, 1]^d$. -/
theorem anchoredPrimitive_eq_integral_indicator_coordLt {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (_hg : Integrable g (cubeMeasure d)) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    anchoredPrimitive d g x =
      ∫ t, g t * Set.indicator {s | coordLt s x} 1 t ∂cubeMeasure d := by
  have hsub : Set.Icc (0 : Fin d → ℝ) x ⊆ unitCube d := fun t ht ↦
    mem_unitCube.2 fun j ↦ ⟨ht.1 j, (ht.2 j).trans (mem_unitCube.1 hx j).2⟩
  have hIcc_eq_Iic : (Set.Icc (0 : Fin d → ℝ) x : Set (Fin d → ℝ)) =ᵐ[cubeMeasure d] Set.Iic x :=
    (ae_mem_unitCube d).mono fun t ht ↦ ⟨fun h ↦ h.2,
      fun h ↦ ⟨fun j ↦ (mem_unitCube.1 ht j).1, h⟩⟩
  have hae_set := hIcc_eq_Iic.trans (coordLt_left_ae_eq_Iic x).symm
  rw [anchoredPrimitive_eq_setIntegral g hx, ← Measure.restrict_restrict_of_subset hsub,
    ← cubeMeasure_def, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ((indicator_ae_eq_of_ae_eq_set hae_set g).trans
    (Eventually.of_forall fun t ↦ ?_))
  dsimp only; by_cases ht : t ∈ {s | coordLt s x}
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]

private lemma measurableSpace_pi_eq_generateFrom_Iic (d : ℕ) :
    (inferInstance : MeasurableSpace (Fin d → ℝ)) =
      MeasurableSpace.generateFrom (Set.range (Set.Iic : (Fin d → ℝ) → Set (Fin d → ℝ))) := by
  have h1d : ∀ _ : Fin d, MeasurableSpace.generateFrom (Set.range (Set.Iic : ℝ → Set ℝ)) =
      (inferInstance : MeasurableSpace ℝ) := fun _ ↦
    (borel_eq_generateFrom_Iic (α := ℝ)).symm.trans (BorelSpace.measurable_eq (α := ℝ)).symm
  have hspan : ∀ _ : Fin d, IsCountablySpanning (Set.range (Set.Iic : ℝ → Set ℝ)) := fun _ ↦
    ⟨fun n : ℕ ↦ Set.Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩, Set.eq_univ_of_forall fun r ↦
      Set.mem_iUnion.2 <| let ⟨n, hn⟩ := exists_nat_ge r; ⟨n, hn⟩⟩
  have hgen := (generateFrom_eq_pi h1d hspan).symm
  have himg : (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin d ↦
      Set.range (Set.Iic : ℝ → Set ℝ)) = Set.range (Set.Iic : (Fin d → ℝ) → Set (Fin d → ℝ)) := by
    ext S; refine ⟨?_, fun ⟨x, hx⟩ ↦ hx ▸ ⟨fun i ↦ Set.Iic (x i), fun i _ ↦ ⟨x i, rfl⟩,
      Set.pi_univ_Iic x⟩⟩
    rintro ⟨s, hs, rfl⟩; choose x hx using fun i : Fin d ↦ hs i (Set.mem_univ i)
    exact ⟨x, (Set.pi_univ_Iic x).symm.trans (Set.pi_congr rfl fun i _ ↦ hx i)⟩
  rwa [himg] at hgen

/-- Almost-everywhere uniqueness of the anchored weak derivative: if two integrable functions on
$[0, 1]^d$ have equal anchored primitives at all $\boldsymbol{x} \in [0, 1]^d$, then they agree
almost everywhere under `cubeMeasure d`. -/
theorem anchoredPrimitive_eq_imp_ae_eq {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → ℝ}
    (hg₁ : Integrable g₁ (cubeMeasure d)) (hg₂ : Integrable g₂ (cubeMeasure d))
    (heq : ∀ x ∈ unitCube d, anchoredPrimitive d g₁ x = anchoredPrimitive d g₂ x) :
    g₁ =ᵐ[cubeMeasure d] g₂ := by
  let u : (Fin d → ℝ) → ℝ := fun t ↦ g₁ t - g₂ t
  have hu_pos_int : Integrable (fun t ↦ max (u t) 0) (cubeMeasure d) := (hg₁.sub hg₂).pos_part
  have hu_neg_int : Integrable (fun t ↦ max (-u t) 0) (cubeMeasure d) :=
    (hg₁.sub hg₂).neg.pos_part
  let w₁ : (Fin d → ℝ) → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (max (u t) 0)
  let w₂ : (Fin d → ℝ) → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (max (-u t) 0)
  have hw₁_meas : AEMeasurable w₁ (cubeMeasure d) :=
    hu_pos_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hw₂_meas : AEMeasurable w₂ (cubeMeasure d) :=
    hu_neg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hw₁_fin : ∫⁻ t, w₁ t ∂cubeMeasure d < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu_pos_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]; exact ENNReal.ofReal_lt_top
  let μ₁ : Measure (Fin d → ℝ) := (cubeMeasure d).withDensity w₁
  let μ₂ : Measure (Fin d → ℝ) := (cubeMeasure d).withDensity w₂
  have hfin₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity hw₁_fin.ne
  have hIcc_eq : ∀ x ∈ unitCube d, μ₁ (Set.Icc 0 x) = μ₂ (Set.Icc 0 x) := fun x hx ↦ by
    have h0 : ∫ t in Set.Icc 0 x, u t ∂cubeMeasure d = 0 := by
      dsimp [u]; rw [integral_sub hg₁.restrict hg₂.restrict, ← anchoredPrimitive_def,
        ← anchoredPrimitive_def, heq x hx, sub_self]
    have hdecomp : (fun t ↦ max (u t) 0 - max (-u t) 0) = u := by
      ext t; rcases le_total 0 (u t) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    have hint_eq : ∫ t in Set.Icc 0 x, max (u t) 0 ∂cubeMeasure d =
        ∫ t in Set.Icc 0 x, max (-u t) 0 ∂cubeMeasure d := by
      rw [← sub_eq_zero, ← integral_sub hu_pos_int.restrict hu_neg_int.restrict]
      simpa [hdecomp] using h0
    rw [withDensity_apply _ measurableSet_Icc, withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hu_pos_int.restrict
        (Eventually.of_forall fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hu_neg_int.restrict
        (Eventually.of_forall fun _ ↦ le_max_right _ _), hint_eq]
  have hinter_eq : ∀ (w : (Fin d → ℝ) → ℝ≥0∞) (A : Set (Fin d → ℝ)), MeasurableSet A →
      (cubeMeasure d).withDensity w A = (cubeMeasure d).withDensity w (A ∩ unitCube d) :=
    fun w A hA ↦ by
      rw [withDensity_apply _ hA, withDensity_apply _ (hA.inter (measurableSet_unitCube d)),
        ← lintegral_indicator hA, ← lintegral_indicator (hA.inter (measurableSet_unitCube d))]
      refine lintegral_congr_ae ?_; filter_upwards [ae_mem_unitCube d] with t ht
      by_cases htA : t ∈ A
      · have hmem : t ∈ A ∩ unitCube d := ⟨htA, ht⟩
        rw [Set.indicator_of_mem htA, Set.indicator_of_mem hmem]
      · have hnot : t ∉ A ∩ unitCube d := fun h ↦ htA h.1
        rw [Set.indicator_of_notMem htA, Set.indicator_of_notMem hnot]
  have hIic_eq : ∀ x : Fin d → ℝ, μ₁ (Set.Iic x) = μ₂ (Set.Iic x) := fun x ↦ by
    rw [hinter_eq w₁ _ measurableSet_Iic, hinter_eq w₂ _ measurableSet_Iic]
    by_cases hneg : ∃ j : Fin d, x j < 0
    · obtain ⟨j, hj⟩ := hneg
      have hemp : Set.Iic x ∩ unitCube d = ∅ := Set.eq_empty_of_forall_notMem fun t ⟨htx, htc⟩ ↦
        not_lt_of_ge ((mem_unitCube.1 htc j).1.trans (htx j)) hj
      rw [hemp, measure_empty, measure_empty]
    · push Not at hneg; let y : Fin d → ℝ := fun j ↦ min (x j) 1
      have hy : y ∈ unitCube d :=
        mem_unitCube.2 fun j ↦ ⟨le_min (hneg j) zero_le_one, min_le_right _ _⟩
      have heq_set : Set.Iic x ∩ unitCube d = Set.Icc 0 y ∩ unitCube d := by
        ext t; exact ⟨fun ⟨htx, htc⟩ ↦ ⟨⟨fun j ↦ (mem_unitCube.1 htc j).1,
          fun j ↦ le_min (htx j) (mem_unitCube.1 htc j).2⟩, htc⟩,
          fun ⟨hty, htc⟩ ↦ ⟨fun j ↦ (hty.2 j).trans (min_le_left _ _), htc⟩⟩
      rw [heq_set, ← hinter_eq w₁ _ measurableSet_Icc, ← hinter_eq w₂ _ measurableSet_Icc,
        hIcc_eq y hy]
  have huniv_eq : μ₁ Set.univ = μ₂ Set.univ := by
    have huniv_inter : (Set.univ : Set (Fin d → ℝ)) ∩ unitCube d = Set.Iic 1 ∩ unitCube d := by
      ext t; exact ⟨fun ⟨_, ht⟩ ↦ ⟨fun j ↦ (mem_unitCube.1 ht j).2, ht⟩,
        fun ⟨_, ht⟩ ↦ ⟨Set.mem_univ t, ht⟩⟩
    rw [hinter_eq w₁ _ MeasurableSet.univ, hinter_eq w₂ _ MeasurableSet.univ, huniv_inter,
      ← hinter_eq w₁ _ measurableSet_Iic, ← hinter_eq w₂ _ measurableSet_Iic, hIic_eq 1]
  have hpi : IsPiSystem (Set.range (Set.Iic : (Fin d → ℝ) → Set (Fin d → ℝ))) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨a ⊓ b, Set.Iic_inter_Iic.symm⟩
  have hμ_eq : μ₁ = μ₂ := by
    refine ext_of_generate_finite _ (measurableSpace_pi_eq_generateFrom_Iic d) hpi ?_ huniv_eq
    rintro _ ⟨x, rfl⟩; exact hIic_eq x
  refine ((withDensity_eq_iff_of_sigmaFinite hw₁_meas hw₂_meas).1 hμ_eq).mono fun t ht ↦ ?_
  have hreal : max (u t) 0 = max (-u t) 0 := by
    have h1 : (w₁ t).toReal = (w₂ t).toReal := congrArg ENNReal.toReal ht; dsimp [w₁, w₂] at h1
    rwa [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)] at h1
  rcases le_total 0 (u t) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)] at hreal; exact sub_eq_zero.1 hreal
  · rw [max_eq_right h, max_eq_left (by linarith)] at hreal; exact sub_eq_zero.1 (by linarith)

/-- The anchored Sobolev–Orlicz space $\mathcal{F}_d$ as a real linear subspace of
$(\mathrm{Fin}\,d \to \mathbb{R}) \to \mathbb{R}$, consisting of anchored primitives of Borel
measurable functions with finite associate norm $\|\cdot\|_{\Phi, *}$. -/
def AnchoredSobolevOrlicz (d : ℕ) : Submodule ℝ ((Fin d → ℝ) → ℝ) where
  carrier := {h | ∃ g : (Fin d → ℝ) → ℝ,
    Measurable g ∧ eAssociateNorm d g < ∞ ∧ h = anchoredPrimitive d g}
  zero_mem' := ⟨0, measurable_const, by simp, (anchoredPrimitive_zero d).symm⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, hfin₁, rfl⟩ ⟨g₂, hg₂, hfin₂, rfl⟩
    exact ⟨g₁ + g₂, hg₁.add hg₂,
      (eAssociateNorm_add_le hg₁).trans_lt (ENNReal.add_lt_top.2 ⟨hfin₁, hfin₂⟩),
      (anchoredPrimitive_add (integrable_of_eAssociateNorm_lt_top hg₁ hfin₁)
        (integrable_of_eAssociateNorm_lt_top hg₂ hfin₂)).symm⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, hfin, rfl⟩
    refine ⟨c • g, hg.const_smul c, ?_, (anchoredPrimitive_smul d c g).symm⟩
    rw [eAssociateNorm_const_smul, ← ofReal_norm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
@[simp, grind =] theorem mem_anchoredSobolevOrlicz {d : ℕ} {h : (Fin d → ℝ) → ℝ} :
    h ∈ AnchoredSobolevOrlicz d ↔
      ∃ g : (Fin d → ℝ) → ℝ, Measurable g ∧ eAssociateNorm d g < ∞ ∧ h = anchoredPrimitive d g :=
  Iff.rfl
/-- Constructor packaging a measurable function $g$ with $\|g\|_{\Phi, *} < \infty$ as an element
of `AnchoredSobolevOrlicz d`. -/
def mkAnchoredSobolevOrlicz {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Measurable g)
    (hfin : eAssociateNorm d g < ∞) : AnchoredSobolevOrlicz d :=
  ⟨anchoredPrimitive d g, g, hg, hfin, rfl⟩
@[simp] theorem coe_mkAnchoredSobolevOrlicz {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Measurable g)
    (hfin : eAssociateNorm d g < ∞) :
    (mkAnchoredSobolevOrlicz g hg hfin : (Fin d → ℝ) → ℝ) = anchoredPrimitive d g := (rfl)
/-- The anchored weak mixed derivative $Dh$ of $h \in \mathcal{F}_d$. -/
def anchoredDeriv {d : ℕ} (h : AnchoredSobolevOrlicz d) : (Fin d → ℝ) → ℝ := h.2.choose
/-- Borel measurability of `anchoredDeriv h`. -/
@[fun_prop] theorem measurable_anchoredDeriv {d : ℕ} (h : AnchoredSobolevOrlicz d) :
    Measurable (anchoredDeriv h) := h.2.choose_spec.1
/-- Finiteness $\|Dh\|_{\Phi, *} < \infty$ for every $h \in \mathcal{F}_d$. -/
theorem eAssociateNorm_anchoredDeriv_lt_top {d : ℕ} (h : AnchoredSobolevOrlicz d) :
    eAssociateNorm d (anchoredDeriv h) < ∞ := h.2.choose_spec.2.1
/-- Integrability of $Dh$ on $[0, 1]^d$ for every $h \in \mathcal{F}_d$. -/
theorem integrable_anchoredDeriv {d : ℕ} (h : AnchoredSobolevOrlicz d) :
    Integrable (anchoredDeriv h) (cubeMeasure d) :=
  integrable_of_eAssociateNorm_lt_top (measurable_anchoredDeriv h)
    (eAssociateNorm_anchoredDeriv_lt_top h)
/-- Fundamental representation $h = \mathrm{anchoredPrimitive}_d(Dh)$ for $h \in \mathcal{F}_d$. -/
theorem coe_eq_anchoredPrimitive_anchoredDeriv {d : ℕ} (h : AnchoredSobolevOrlicz d) :
    (h : (Fin d → ℝ) → ℝ) = anchoredPrimitive d (anchoredDeriv h) := h.2.choose_spec.2.2
/-- Almost-everywhere characterization of `anchoredDeriv h`: any integrable $g$ whose anchored
primitive agrees with $h$ on $[0, 1]^d$ coincides with $Dh$ almost everywhere. -/
theorem anchoredDeriv_ae_eq_of_eq {d : ℕ} (h : AnchoredSobolevOrlicz d) {g : (Fin d → ℝ) → ℝ}
    (hg : Integrable g (cubeMeasure d))
    (heq : ∀ x ∈ unitCube d, (h : (Fin d → ℝ) → ℝ) x = anchoredPrimitive d g x) :
    anchoredDeriv h =ᵐ[cubeMeasure d] g :=
  anchoredPrimitive_eq_imp_ae_eq (integrable_anchoredDeriv h) hg fun x hx ↦ by
    rw [← heq x hx, coe_eq_anchoredPrimitive_anchoredDeriv]
/-- Almost-everywhere identification of `anchoredDeriv (mkAnchoredSobolevOrlicz g hg hfin)` with
$g$. -/
theorem anchoredDeriv_mkAnchoredSobolevOrlicz_ae {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (hg : Measurable g) (hfin : eAssociateNorm d g < ∞) :
    anchoredDeriv (mkAnchoredSobolevOrlicz g hg hfin) =ᵐ[cubeMeasure d] g :=
  anchoredDeriv_ae_eq_of_eq _ (integrable_of_eAssociateNorm_lt_top hg hfin) fun _ _ ↦ rfl
/-- Almost-everywhere vanishing of `anchoredDeriv 0`. -/
theorem anchoredDeriv_zero_ae (d : ℕ) :
    anchoredDeriv (0 : AnchoredSobolevOrlicz d) =ᵐ[cubeMeasure d] 0 :=
  anchoredDeriv_ae_eq_of_eq 0 (integrable_zero _ _ _) fun _ _ ↦ by simp
/-- Almost-everywhere additivity of `anchoredDeriv`. -/
theorem anchoredDeriv_add_ae {d : ℕ} (h₁ h₂ : AnchoredSobolevOrlicz d) :
    anchoredDeriv (h₁ + h₂) =ᵐ[cubeMeasure d] anchoredDeriv h₁ + anchoredDeriv h₂ :=
  anchoredDeriv_ae_eq_of_eq (h₁ + h₂)
    ((integrable_anchoredDeriv h₁).add (integrable_anchoredDeriv h₂)) fun _ _ ↦ by
    rw [Submodule.coe_add, Pi.add_apply,
      anchoredPrimitive_add (integrable_anchoredDeriv h₁) (integrable_anchoredDeriv h₂),
      Pi.add_apply, ← coe_eq_anchoredPrimitive_anchoredDeriv,
      ← coe_eq_anchoredPrimitive_anchoredDeriv]
/-- Almost-everywhere scalar homogeneity of `anchoredDeriv`. -/
theorem anchoredDeriv_smul_ae {d : ℕ} (c : ℝ) (h : AnchoredSobolevOrlicz d) :
    anchoredDeriv (c • h) =ᵐ[cubeMeasure d] c • anchoredDeriv h :=
  anchoredDeriv_ae_eq_of_eq (c • h) ((integrable_anchoredDeriv h).smul c) fun _ _ ↦ by
    rw [Submodule.coe_smul, Pi.smul_apply, anchoredPrimitive_smul, Pi.smul_apply,
      ← coe_eq_anchoredPrimitive_anchoredDeriv]

/-- Norm $\|h\|_{\mathcal{F}_d} = \|Dh\|_{\Phi, *}$ on `AnchoredSobolevOrlicz d`. -/
instance instNormAnchoredSobolevOrlicz (d : ℕ) : Norm (AnchoredSobolevOrlicz d) where
  norm h := associateNorm d (anchoredDeriv h)
/-- Definitional formula $\|h\|_{\mathcal{F}_d} = \|Dh\|_{\Phi, *}$. -/
theorem norm_anchoredSobolevOrlicz_def {d : ℕ} (h : AnchoredSobolevOrlicz d) :
    ‖h‖ = associateNorm d (anchoredDeriv h) := (rfl)
/-- Norm of `mkAnchoredSobolevOrlicz g hg hfin` equals `associateNorm d g`. -/
@[simp] theorem norm_mkAnchoredSobolevOrlicz {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Measurable g)
    (hfin : eAssociateNorm d g < ∞) : ‖mkAnchoredSobolevOrlicz g hg hfin‖ = associateNorm d g := by
  rw [norm_anchoredSobolevOrlicz_def]
  exact associateNorm_congr_ae (anchoredDeriv_mkAnchoredSobolevOrlicz_ae g hg hfin)
/-- `AnchoredSobolevOrlicz d` is a normed additive commutative group under
$\|h\|_{\mathcal{F}_d} = \|Dh\|_{\Phi, *}$. -/
instance instNormedAddCommGroupAnchoredSobolevOrlicz (d : ℕ) :
    NormedAddCommGroup (AnchoredSobolevOrlicz d) :=
  let core : NormedSpace.Core ℝ (AnchoredSobolevOrlicz d) :=
    { norm_nonneg := fun h ↦ associateNorm_nonneg d (anchoredDeriv h)
      norm_smul := fun c h ↦ by
        rw [norm_anchoredSobolevOrlicz_def, norm_anchoredSobolevOrlicz_def,
          associateNorm_congr_ae (anchoredDeriv_smul_ae c h), associateNorm_const_smul,
          Real.norm_eq_abs]
      norm_triangle := fun h₁ h₂ ↦ by
        rw [norm_anchoredSobolevOrlicz_def, norm_anchoredSobolevOrlicz_def,
          norm_anchoredSobolevOrlicz_def, associateNorm_congr_ae (anchoredDeriv_add_ae h₁ h₂)]
        exact associateNorm_add_le (measurable_anchoredDeriv h₁)
          (eAssociateNorm_anchoredDeriv_lt_top h₁) (eAssociateNorm_anchoredDeriv_lt_top h₂)
      norm_eq_zero_iff := fun h ↦ by
        rw [norm_anchoredSobolevOrlicz_def,
          associateNorm_eq_zero_iff_ae_zero (measurable_anchoredDeriv h)
            (eAssociateNorm_anchoredDeriv_lt_top h)]
        refine ⟨fun hae ↦ Subtype.ext ?_, fun h0 ↦ h0 ▸ anchoredDeriv_zero_ae d⟩
        rw [coe_eq_anchoredPrimitive_anchoredDeriv, anchoredPrimitive_congr_ae hae,
          anchoredPrimitive_zero, Submodule.coe_zero] }
  NormedAddCommGroup.ofCore core
/-- `AnchoredSobolevOrlicz d` is a real normed vector space. -/
instance instNormedSpaceAnchoredSobolevOrlicz (d : ℕ) :
    NormedSpace ℝ (AnchoredSobolevOrlicz d) where
  norm_smul_le c h := by
    rw [norm_anchoredSobolevOrlicz_def, norm_anchoredSobolevOrlicz_def,
      associateNorm_congr_ae (anchoredDeriv_smul_ae c h), associateNorm_const_smul,
      Real.norm_eq_abs]
/-- Concrete benchmark element $v_d \in \mathcal{F}_d$ generated by $g \equiv 1$, agreeing on
$[0, 1]^d$ with the anchored box volume $\boldsymbol{x} \mapsto \prod_{j=1}^d x_j$. -/
def boxVolumeSobolev (d : ℕ) : AnchoredSobolevOrlicz d :=
  mkAnchoredSobolevOrlicz (fun _ ↦ 1) measurable_const
    (by rw [eAssociateNorm_const_one]; exact ENNReal.ofReal_lt_top)
/-- On $[0, 1]^d$, `boxVolumeSobolev d` agrees pointwise with `boxVolume d`. -/
theorem boxVolumeSobolev_apply_of_mem_unitCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    (boxVolumeSobolev d : (Fin d → ℝ) → ℝ) x = boxVolume d x := by
  have hle : (0 : Fin d → ℝ) ≤ x := fun j ↦ (mem_unitCube.1 hx j).1
  rw [boxVolumeSobolev, coe_mkAnchoredSobolevOrlicz, anchoredPrimitive_eq_setIntegral _ hx,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Icc_pi_toReal hle, boxVolume_def]
  exact Finset.prod_congr rfl fun j _ ↦ sub_zero (x j)
/-- Exact norm $\|v_d\|_{\mathcal{F}_d} = \kappa > 0$ of the benchmark witness
`boxVolumeSobolev d`. -/
@[simp] theorem norm_boxVolumeSobolev (d : ℕ) : ‖boxVolumeSobolev d‖ = kappa := by
  rw [boxVolumeSobolev, norm_mkAnchoredSobolevOrlicz, associateNorm_const_one]
/-- `boxVolumeSobolev d` is non-zero in every dimension $d$. -/
theorem boxVolumeSobolev_ne_zero (d : ℕ) : boxVolumeSobolev d ≠ 0 := fun h0 ↦ by
  have hnorm := norm_boxVolumeSobolev d; rw [h0, norm_zero] at hnorm
  exact kappa_pos.ne' hnorm.symm

/-! ### Discrepancy–Integration Duality -/

/-- Exact integration functional
$I(f) = \int_{[0, 1]^d} f(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t}$ on $[0, 1]^d$. -/
def cubeIntegralFun (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ := ∫ t, f t ∂cubeMeasure d
theorem cubeIntegralFun_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    cubeIntegralFun d f = ∫ t, f t ∂cubeMeasure d := (rfl)
/-- Weighted linear quadrature rule
$Q_{\mathcal{P}, \mathcal{A}}(f) = \sum_{k=1}^N a_k f(\boldsymbol{x}_k)$. -/
def quadratureRule {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ := ∑ k : Fin N, a k * f (P k)
theorem quadratureRule_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    (f : (Fin d → ℝ) → ℝ) : quadratureRule P a f = ∑ k : Fin N, a k * f (P k) := (rfl)
@[simp, grind =] theorem quadratureRule_zero_nodes {d : ℕ} (P : Fin 0 → Fin d → ℝ) (a : Fin 0 → ℝ)
    (f : (Fin d → ℝ) → ℝ) : quadratureRule P a f = 0 := by simp [quadratureRule_def]
/-- Worst-case integration error
$e(Q_{\mathcal{P}, \mathcal{A}}; \mathcal{F}_d) =
\sup_{f \in \mathcal{F}_d,\, \|f\|_{\mathcal{F}_d} \le 1} |I(f) - Q_{\mathcal{P}, \mathcal{A}}(f)|$
in `AnchoredSobolevOrlicz d`. -/
def worstCaseError {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ f : AnchoredSobolevOrlicz d,
    ‖f‖ ≤ 1 ∧ v = |cubeIntegralFun d f - quadratureRule P a f|}
theorem worstCaseError_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    worstCaseError P a = sSup {v : ℝ | ∃ f : AnchoredSobolevOrlicz d,
      ‖f‖ ≤ 1 ∧ v = |cubeIntegralFun d f - quadratureRule P a f|} := (rfl)
/-- Initial integration error
$e(0; \mathcal{F}_d) = \sup_{f \in \mathcal{F}_d,\, \|f\|_{\mathcal{F}_d} \le 1} |I(f)|$. -/
def initialIntegrationError (d : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ f : AnchoredSobolevOrlicz d, ‖f‖ ≤ 1 ∧ v = |cubeIntegralFun d f|}
theorem initialIntegrationError_def (d : ℕ) :
    initialIntegrationError d =
      sSup {v : ℝ | ∃ f : AnchoredSobolevOrlicz d, ‖f‖ ≤ 1 ∧ v = |cubeIntegralFun d f|} := (rfl)
/-- Coordinatewise reflected point set $\overline{\mathcal{P}} = \{\boldsymbol{1} - \boldsymbol{x} :
\boldsymbol{x} \in \mathcal{P}\}$. -/
def reflectedPoints {N d : ℕ} (P : Fin N → Fin d → ℝ) : Fin N → Fin d → ℝ :=
  fun k ↦ cubeReflect d (P k)
theorem reflectedPoints_def {N d : ℕ} (P : Fin N → Fin d → ℝ) :
    reflectedPoints P = fun k ↦ cubeReflect d (P k) := (rfl)
@[simp, grind =] theorem reflectedPoints_apply {N d : ℕ} (P : Fin N → Fin d → ℝ) (k : Fin N) :
    reflectedPoints P k = cubeReflect d (P k) := (rfl)
@[simp, grind =] theorem reflectedPoints_reflectedPoints {N d : ℕ} (P : Fin N → Fin d → ℝ) :
    reflectedPoints (reflectedPoints P) = P := by ext k j; simp
/-- Reflection preserves membership of every quadrature node in $[0, 1]^d$. -/
theorem reflectedPoints_mem_unitCube {N d : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) (k : Fin N) : reflectedPoints P k ∈ unitCube d :=
  cubeReflect_mem_unitCube.2 (hP k)

/-- Upper anchored local discrepancy
$\nabla_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t}) = \prod_{j=1}^d (1 - t_j) -
\sum_{k=1}^N a_k \mathbf{1}_{\{\boldsymbol{t} \le \boldsymbol{x}_k\}}$. -/
def upperLocalDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    (t : Fin d → ℝ) : ℝ :=
  (∏ j : Fin d, (1 - t j)) - ∑ k : Fin N, Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t
theorem upperLocalDiscrepancy_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    (t : Fin d → ℝ) : upperLocalDiscrepancy P a t =
      (∏ j : Fin d, (1 - t j)) - ∑ k : Fin N, Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t := (rfl)
/-- Borel measurability of `upperLocalDiscrepancy P a`. -/
@[fun_prop] theorem measurable_upperLocalDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) : Measurable (upperLocalDiscrepancy P a) := by
  rw [show upperLocalDiscrepancy P a = fun t ↦ (∏ j : Fin d, (1 - t j)) -
    ∑ k : Fin N, Set.indicator (Set.Iic (P k)) (fun _ ↦ a k) t from
    funext (upperLocalDiscrepancy_def P a)]
  exact (Finset.measurable_prod Finset.univ fun j _ ↦
    measurable_const.sub (measurable_pi_apply j)).sub
      (Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Iic)
/-- Uniform bound on `upperLocalDiscrepancy P a` over $[0, 1]^d$. -/
theorem exists_bound_upperLocalDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    ∃ M : ℝ, ∀ t ∈ unitCube d, |upperLocalDiscrepancy P a t| ≤ M := by
  refine ⟨1 + ∑ k : Fin N, |a k|, fun t ht ↦ ?_⟩
  rw [upperLocalDiscrepancy_def]
  have hprod : |∏ j : Fin d, (1 - t j)| ≤ 1 := by
    simpa [boxVolume_def, cubeReflect_apply] using
      abs_boxVolume_le_one (cubeReflect_mem_unitCube.2 ht)
  have hsum : |∑ k : Fin N, Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t| ≤
      ∑ k : Fin N, |a k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      by_cases hk : t ∈ {s | s ≤ P k}
      · rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk, abs_zero]; exact abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add hprod hsum)
/-- `upperLocalDiscrepancy P a` belongs to $L^\Phi([0, 1]^d)$. -/
theorem memOrlicz_upperLocalDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    MemOrlicz llogLYoung (upperLocalDiscrepancy P a) (cubeMeasure d) :=
  memOrlicz_of_bound_on_unitCube (measurable_upperLocalDiscrepancy P a)
    (exists_bound_upperLocalDiscrepancy P a)

/-- For $d \ge 1$, the upper anchored local discrepancy $\nabla_{\mathcal{P}, \mathcal{A}}$ is never
almost everywhere zero on $[0, 1]^d$. -/
theorem not_ae_zero_upperLocalDiscrepancy {N d : ℕ} (hd : 1 ≤ d) (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) : ¬(upperLocalDiscrepancy P a =ᵐ[cubeMeasure d] 0) := by
  classical
  intro hae; let j₀ : Fin d := ⟨0, by omega⟩
  let S : Finset ℝ := Finset.univ.image fun k : Fin N ↦ P k j₀
  obtain ⟨c, hc_Ioo, hc_notS⟩ := ((Ioo_infinite zero_lt_one).sdiff S.finite_toSet).nonempty
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_Ioo.sdiff S.finite_toSet.isClosed) c ⟨hc_Ioo, hc_notS⟩
  set r : ℝ := δ / 2; have hr_pos : 0 < r := half_pos hδ_pos
  set u₀ : ℝ := c - r; set u₁ : ℝ := c + r
  have hu_sub : Set.Icc u₀ u₁ ⊆ Set.Ioo (0 : ℝ) 1 \ (S : Set ℝ) := fun y hy ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by dsimp [u₀, r] at hy; linarith [hy.1],
                by dsimp [u₁, r] at hy; linarith [hy.2]⟩)
  have hu₀_pos : 0 < u₀ := (hu_sub ⟨le_rfl, by dsimp [u₀, u₁]; linarith⟩).1.1
  have hu₁_lt : u₁ < 1 := (hu_sub ⟨by dsimp [u₀, u₁]; linarith, le_rfl⟩).1.2
  let aPt : Fin d → ℝ := Function.update (0 : Fin d → ℝ) j₀ u₀
  let bPt : Fin d → ℝ := Function.update (fun _ : Fin d ↦ (1 / 2 : ℝ)) j₀ c
  have hab : aPt ≤ bPt := fun j ↦ by
    by_cases hj : j = j₀; · subst hj; simp [aPt, bPt, u₀, hr_pos.le]
    · simp [aPt, bPt, hj]
  let v : Fin d → ℝ := Function.update (0 : Fin d → ℝ) j₀ r
  let B : Set (Fin d → ℝ) := Set.Icc aPt bPt
  have hB_sub : B ⊆ unitCube d := fun t ht ↦ mem_unitCube.2 fun j ↦ by
    have h1 := ht.1 j; have h2 := ht.2 j; by_cases hj : j = j₀
    · subst hj; simp only [aPt, bPt, Function.update_self] at h1 h2
      exact ⟨hu₀_pos.le.trans h1, h2.trans (by dsimp [u₁] at hu₁_lt; linarith)⟩
    · simp only [aPt, bPt, Function.update_of_ne hj, Pi.zero_apply] at h1 h2
      exact ⟨h1, h2.trans (by norm_num)⟩
  have hBv_sub : ∀ t ∈ B, t + v ∈ unitCube d := fun t ht ↦ mem_unitCube.2 fun j ↦ by
    have h1 := ht.1 j; have h2 := ht.2 j; by_cases hj : j = j₀
    · subst hj; simp only [aPt, bPt, Function.update_self] at h1 h2
      simp only [Pi.add_apply, v, Function.update_self]
      exact ⟨by linarith, by dsimp [u₁] at hu₁_lt; linarith⟩
    · simp only [aPt, bPt, Function.update_of_ne hj, Pi.zero_apply] at h1 h2
      simp only [Pi.add_apply, v, Function.update_of_ne hj, Pi.zero_apply, add_zero]
      exact ⟨h1, h2.trans (by norm_num)⟩
  have hdiff_ne : ∀ t ∈ B,
      upperLocalDiscrepancy P a t ≠ upperLocalDiscrepancy P a (t + v) := fun t ht ↦ by
    have hind_eq : ∀ k : Fin N, Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t =
        Set.indicator {s | s ≤ P k} (fun _ ↦ a k) (t + v) := fun k ↦ by
      have h1 := ht.1 j₀; have h2 := ht.2 j₀
      simp only [aPt, bPt, Function.update_self] at h1 h2
      have ht_mem : t j₀ ∈ Set.Icc u₀ u₁ := ⟨h1, by dsimp [u₁]; linarith⟩
      have htv_mem : (t + v) j₀ ∈ Set.Icc u₀ u₁ := by
        simp only [Pi.add_apply, v, Function.update_self]
        exact ⟨by linarith, by dsimp [u₁]; linarith⟩
      have hk_not : P k j₀ ∉ Set.Icc u₀ u₁ := fun hmem ↦
        (hu_sub hmem).2 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      have hiff_j₀ : t j₀ ≤ P k j₀ ↔ (t + v) j₀ ≤ P k j₀ := by
        rcases lt_or_gt_of_ne (fun (heq : t j₀ = P k j₀) ↦ hk_not (heq ▸ ht_mem)) with hlt | hgt
        · have hp_gt : u₁ < P k j₀ := by
            by_contra hle; push Not at hle; exact hk_not ⟨ht_mem.1.trans hlt.le, hle⟩
          exact ⟨fun _ ↦ htv_mem.2.trans hp_gt.le, fun _ ↦ ht_mem.2.trans hp_gt.le⟩
        · have hp_lt : P k j₀ < u₀ := by
            by_contra hge; push Not at hge; exact hk_not ⟨hge, hgt.le.trans ht_mem.2⟩
          exact ⟨fun h ↦ absurd (ht_mem.1.trans h) hp_lt.not_ge,
            fun h ↦ absurd (htv_mem.1.trans h) hp_lt.not_ge⟩
      have hiff : t ≤ P k ↔ t + v ≤ P k := forall_congr' fun j ↦ by
        by_cases hj : j = j₀; · subst hj; exact hiff_j₀
        · simp [v, hj]
      by_cases htk : t ≤ P k
      · rw [Set.indicator_of_mem htk, Set.indicator_of_mem (hiff.1 htk)]
      · rw [Set.indicator_of_notMem htk, Set.indicator_of_notMem (mt hiff.2 htk)]
    intro heq
    simp only [upperLocalDiscrepancy_def, Finset.sum_congr rfl fun k _ ↦ hind_eq k] at heq
    have hprod_eq : (∏ j : Fin d, (1 - t j)) = ∏ j : Fin d, (1 - (t + v) j) := by linarith
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - (t + v) j) (Finset.mem_univ j₀)] at hprod_eq
    have herase_eq : (∏ j ∈ Finset.univ.erase j₀, (1 - (t + v) j)) =
        ∏ j ∈ Finset.univ.erase j₀, (1 - t j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [v, Finset.ne_of_mem_erase hj]
    have herase_pos : 0 < ∏ j ∈ Finset.univ.erase j₀, (1 - t j) :=
      Finset.prod_pos fun j hj ↦ by
        have h2 := ht.2 j
        simp only [bPt, Function.update_of_ne (Finset.ne_of_mem_erase hj)] at h2; linarith
    rw [herase_eq] at hprod_eq; have hfactor := mul_right_cancel₀ herase_pos.ne' hprod_eq
    simp only [Pi.add_apply, v, Function.update_self] at hfactor; linarith
  let Nset : Set (Fin d → ℝ) := unitCube d ∩ {t | upperLocalDiscrepancy P a t ≠ 0}
  have hN_null : volume Nset = 0 := by
    have h0 : cubeMeasure d {t | upperLocalDiscrepancy P a t ≠ 0} = 0 := ae_iff.1 hae
    rwa [cubeMeasure_def, Measure.restrict_apply' (measurableSet_unitCube d), Set.inter_comm] at h0
  have hB_cov : B ⊆ Nset ∪ ((fun t ↦ t + v) ⁻¹' Nset) := fun t ht ↦ by
    by_contra hnot; rw [Set.mem_union, not_or] at hnot
    exact hdiff_ne t ht ((by_contra fun h1 ↦ hnot.1 ⟨hB_sub ht, h1⟩).trans
      (by_contra fun h2 ↦ hnot.2 ⟨hBv_sub t ht, h2⟩).symm)
  have hB_zero : volume B = 0 :=
    measure_mono_null hB_cov (measure_union_null hN_null (by rwa [measure_preimage_add_right]))
  have hB_pos : 0 < (volume B).toReal := by
    rw [Real.volume_Icc_pi_toReal hab]; refine Finset.prod_pos fun j _ ↦ ?_
    by_cases hj : j = j₀; · subst hj; simp [aPt, bPt, u₀, hr_pos]
    · simp [aPt, bPt, hj]
  rw [hB_zero, ENNReal.toReal_zero] at hB_pos; exact lt_irrefl 0 hB_pos

/-- Reflection identity $\nabla_{\mathcal{P}, \mathcal{A}} \circ (\boldsymbol{1} - \cdot) =
-\Delta_{\overline{\mathcal{P}}, \mathcal{A}}$ almost everywhere on $[0, 1]^d$. -/
theorem upperLocalDiscrepancy_comp_cubeReflect_ae_eq {N d : ℕ} (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) :
    upperLocalDiscrepancy P a ∘ cubeReflect d =ᵐ[cubeMeasure d]
      -discrepancyFun (reflectedPoints P) a := by
  have hae_each : ∀ k : Fin N,
      (fun t ↦ Set.indicator {s | s ≤ P k} (fun _ ↦ a k) (cubeReflect d t)) =ᵐ[cubeMeasure d]
        fun t ↦ Set.indicator {s | coordLt (reflectedPoints P k) s} (fun _ ↦ a k) t := fun k ↦ by
    have hset_eq : {t : Fin d → ℝ | cubeReflect d t ≤ P k} = Set.Ici (reflectedPoints P k) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ici, Pi.le_def, cubeReflect_apply,
        reflectedPoints_apply]
      exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hae_set := (coordLt_right_ae_eq_Ici (reflectedPoints P k)).symm; rw [← hset_eq] at hae_set
    exact (indicator_ae_eq_of_ae_eq_set hae_set fun _ ↦ a k).mono fun t ht ↦ by
      simpa [Set.indicator_apply] using ht
  refine ((ae_all_iff.2 hae_each).mono fun t ht ↦ ?_ : ∀ᵐ t ∂cubeMeasure d,
      (∑ k : Fin N, Set.indicator {s | s ≤ P k} (fun _ ↦ a k) (cubeReflect d t)) =
        weightedCount (reflectedPoints P) a t).mono fun t ht ↦ ?_
  · rw [weightedCount_def]; exact Finset.sum_congr rfl fun k _ ↦ ht k
  simp only [Function.comp_apply, upperLocalDiscrepancy_def, Pi.neg_apply, discrepancyFun_def,
    boxVolume_def, cubeReflect_apply]
  rw [show (∏ j : Fin d, (1 - (1 - t j))) = ∏ j : Fin d, t j from
    Finset.prod_congr rfl fun _ _ ↦ by ring, ht]; ring
/-- Equality of Luxemburg norms
$\|\nabla_{\mathcal{P}, \mathcal{A}}\|_\Phi = D_N^\Phi(\overline{\mathcal{P}}, \mathcal{A})$. -/
theorem llogLNorm_upperLocalDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    llogLNorm d (upperLocalDiscrepancy P a) = luxemburgDiscrepancy (reflectedPoints P) a := by
  rw [← llogLNorm_comp_cubeReflect,
    llogLNorm_congr_ae (upperLocalDiscrepancy_comp_cubeReflect_ae_eq P a),
    llogLNorm_neg, luxemburgDiscrepancy_def]

/-- Fubini integration-by-parts representation of the integration error:
$I(f) - Q_{\mathcal{P}, \mathcal{A}}(f) = \int_{[0, 1]^d} Df(\boldsymbol{t})
\nabla_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t}$ for every
$f \in \mathcal{F}_d$ and $\mathcal{P} \subseteq [0, 1]^d$. -/
theorem integrationError_eq_integral_anchoredDeriv_mul_upperLocalDiscrepancy {N d : ℕ}
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) (a : Fin N → ℝ)
    (f : AnchoredSobolevOrlicz d) :
    cubeIntegralFun d f - quadratureRule P a f =
      ∫ t, anchoredDeriv f t * upperLocalDiscrepancy P a t ∂cubeMeasure d := by
  have hg : Integrable (anchoredDeriv f) (cubeMeasure d) := integrable_anchoredDeriv f
  let E : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {p | p.2 ≤ p.1}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ j : Fin d, {p : (Fin d → ℝ) × (Fin d → ℝ) | p.2 j ≤ p.1 j} by
      ext p; simp [E, Pi.le_def]]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_fst)
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := E.indicator fun p ↦ anchoredDeriv f p.2
  have hF_int : Integrable F ((cubeMeasure d).prod (cubeMeasure d)) :=
    (hg.comp_snd (cubeMeasure d)).indicator hE_meas
  have hleft_ae : ∀ᵐ x ∂cubeMeasure d,
      (∫ t, F (x, t) ∂cubeMeasure d) = (f : (Fin d → ℝ) → ℝ) x :=
    (ae_mem_unitCube d).mono fun x _ ↦ by
      rw [coe_eq_anchoredPrimitive_anchoredDeriv, anchoredPrimitive_def,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ((ae_mem_unitCube d).mono fun t ht ↦ ?_)
      have hiff : (x, t) ∈ E ↔ t ∈ Set.Icc 0 x :=
        ⟨fun h ↦ ⟨fun j ↦ (mem_unitCube.1 ht j).1, h⟩, fun h ↦ h.2⟩
      by_cases hxt : t ∈ Set.Icc 0 x
      · rw [Set.indicator_of_mem hxt]; exact Set.indicator_of_mem (hiff.2 hxt) _
      · rw [Set.indicator_of_notMem hxt]; exact Set.indicator_of_notMem (mt hiff.1 hxt) _
  have hright_ae : ∀ᵐ t ∂cubeMeasure d,
      (∫ x, F (x, t) ∂cubeMeasure d) = anchoredDeriv f t * ∏ j : Fin d, (1 - t j) :=
    (ae_mem_unitCube d).mono fun t ht ↦ by
      have hslice : (fun x ↦ F (x, t)) = (Set.Ici t).indicator fun _ ↦ anchoredDeriv f t := by
        ext x; simp [F, E, Set.indicator_apply, Set.mem_Ici]
      have hinter : Set.Ici t ∩ unitCube d = Set.Icc t 1 := by
        ext x; exact ⟨fun ⟨htx, hxc⟩ ↦ ⟨htx, fun j ↦ (mem_unitCube.1 hxc j).2⟩,
          fun ⟨htx, hx1⟩ ↦ ⟨htx, mem_unitCube.2 fun j ↦ ⟨(mem_unitCube.1 ht j).1.trans (htx j),
            hx1 j⟩⟩⟩
      have hle1 : t ≤ (1 : Fin d → ℝ) := fun j ↦ (mem_unitCube.1 ht j).2
      have hvol : (cubeMeasure d).real (Set.Ici t) = ∏ j : Fin d, (1 - t j) := by
        rw [Measure.real, cubeMeasure_def, Measure.restrict_apply measurableSet_Ici, hinter,
          Real.volume_Icc_pi_toReal hle1]; rfl
      rw [hslice, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, hvol,
        mul_comm]
  have hI_eq : cubeIntegralFun d f =
      ∫ t, anchoredDeriv f t * (∏ j : Fin d, (1 - t j)) ∂cubeMeasure d := by
    rw [cubeIntegralFun_def, ← integral_congr_ae hleft_ae,
      integral_integral_swap (f := fun x t ↦ F (x, t)) hF_int, integral_congr_ae hright_ae]
  have hQ_each : ∀ k : Fin N, a k * (f : (Fin d → ℝ) → ℝ) (P k) =
      ∫ t, anchoredDeriv f t * Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t ∂cubeMeasure d :=
    fun k ↦ by
      rw [coe_eq_anchoredPrimitive_anchoredDeriv,
        anchoredPrimitive_eq_integral_indicator_coordLt hg (hP k), ← integral_const_mul]
      refine integral_congr_ae ((indicator_ae_eq_of_ae_eq_set (coordLt_left_ae_eq_Iic (P k))
        (1 : (Fin d → ℝ) → ℝ)).mono fun t ht ↦ ?_)
      dsimp only; by_cases htk : t ∈ Set.Iic (P k)
      · rw [Set.indicator_of_mem htk, Pi.one_apply] at ht
        rw [ht, Set.indicator_of_mem (s := {s | s ≤ P k}) htk]; ring
      · rw [Set.indicator_of_notMem htk] at ht
        rw [ht, Set.indicator_of_notMem (s := {s | s ≤ P k}) htk]; ring
  have hint_ind : ∀ k : Fin N,
      Integrable (fun t ↦ anchoredDeriv f t * Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t)
        (cubeMeasure d) := fun k ↦ by
    have heq : (fun t ↦ anchoredDeriv f t * Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t) =
        (Set.Iic (P k)).indicator fun t ↦ a k * anchoredDeriv f t := by
      ext t; by_cases ht : t ∈ Set.Iic (P k)
      · rw [Set.indicator_of_mem (s := {s | s ≤ P k}) ht, Set.indicator_of_mem ht, mul_comm]
      · rw [Set.indicator_of_notMem (s := {s | s ≤ P k}) ht, Set.indicator_of_notMem ht, mul_zero]
    rw [heq]; exact (hg.const_mul (a k)).indicator measurableSet_Iic
  have hQ_eq : quadratureRule P a f = ∫ t, anchoredDeriv f t *
      (∑ k : Fin N, Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t) ∂cubeMeasure d := by
    rw [quadratureRule_def, Finset.sum_congr rfl fun k _ ↦ hQ_each k,
      ← integral_finsetSum Finset.univ fun k _ ↦ hint_ind k]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [Finset.mul_sum])
  have hint_prod : Integrable (fun t ↦ anchoredDeriv f t * (∏ j : Fin d, (1 - t j)))
      (cubeMeasure d) := (hF_int.swap.integral_prod_left).congr hright_ae
  have hint_sum : Integrable
      (fun t ↦ anchoredDeriv f t * ∑ k : Fin N, Set.indicator {s | s ≤ P k} (fun _ ↦ a k) t)
      (cubeMeasure d) := (integrable_finsetSum Finset.univ fun k _ ↦ hint_ind k).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [Finset.mul_sum])
  rw [hI_eq, hQ_eq, ← integral_sub hint_prod hint_sum]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [upperLocalDiscrepancy_def]; ring)

/-- Orlicz–Hölder integration error bound
$|I(f) - Q_{\mathcal{P}, \mathcal{A}}(f)| \le
\|f\|_{\mathcal{F}_d} D_N^\Phi(\overline{\mathcal{P}}, \mathcal{A})$. -/
theorem abs_integrationError_le {N d : ℕ} {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d)
    (a : Fin N → ℝ) (f : AnchoredSobolevOrlicz d) :
    |cubeIntegralFun d f - quadratureRule P a f| ≤
      ‖f‖ * luxemburgDiscrepancy (reflectedPoints P) a := by
  rw [integrationError_eq_integral_anchoredDeriv_mul_upperLocalDiscrepancy hP a f,
    ← llogLNorm_upperLocalDiscrepancy P a, norm_anchoredSobolevOrlicz_def]
  calc |∫ t, anchoredDeriv f t * upperLocalDiscrepancy P a t ∂cubeMeasure d|
      ≤ ∫ t, |anchoredDeriv f t * upperLocalDiscrepancy P a t| ∂cubeMeasure d :=
        abs_integral_le_integral_abs
    _ = ∫ t, |upperLocalDiscrepancy P a t * anchoredDeriv f t| ∂cubeMeasure d :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_comm])
    _ ≤ llogLNorm d (upperLocalDiscrepancy P a) * associateNorm d (anchoredDeriv f) :=
        integral_abs_mul_le_llogLNorm_mul_associateNorm
          (measurable_upperLocalDiscrepancy P a) (exists_bound_upperLocalDiscrepancy P a)
          (measurable_anchoredDeriv f) (eAssociateNorm_anchoredDeriv_lt_top f)
    _ = associateNorm d (anchoredDeriv f) * llogLNorm d (upperLocalDiscrepancy P a) := mul_comm _ _

/-- **Discrepancy–integration duality**: for $d \ge 1$ and $\mathcal{P} \subseteq [0, 1]^d$, the
worst-case error of $Q_{\mathcal{P}, \mathcal{A}}$ on the anchored Sobolev–Orlicz space
$\mathcal{F}_d$ equals the $L\log L$-Luxemburg discrepancy of the reflected point set
$\overline{\mathcal{P}}$:
$$e(Q_{\mathcal{P}, \mathcal{A}}; \mathcal{F}_d) = D_N^\Phi(\overline{\mathcal{P}}, \mathcal{A}).$$
-/
theorem worstCaseError_eq_luxemburgDiscrepancy_reflected {N d : ℕ} (hd : 1 ≤ d)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) (a : Fin N → ℝ) :
    worstCaseError P a = luxemburgDiscrepancy (reflectedPoints P) a := by
  set S : Set ℝ := {v : ℝ | ∃ f : AnchoredSobolevOrlicz d,
    ‖f‖ ≤ 1 ∧ v = |cubeIntegralFun d f - quadratureRule P a f|}
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, by simp, by simp [cubeIntegralFun_def, quadratureRule_def]⟩
  have h_ub : ∀ v ∈ S, v ≤ luxemburgDiscrepancy (reflectedPoints P) a := by
    rintro _ ⟨f, hfn, rfl⟩
    exact (abs_integrationError_le hP a f).trans
      ((mul_le_mul_of_nonneg_right hfn (luxemburgDiscrepancy_nonneg _ _)).trans_eq (one_mul _))
  have hbdd : BddAbove S := ⟨luxemburgDiscrepancy (reflectedPoints P) a, h_ub⟩
  rw [worstCaseError_def]; refine le_antisymm (csSup_le ⟨0, h0_mem⟩ h_ub) ?_
  have hu_meas : Measurable (upperLocalDiscrepancy P a) := measurable_upperLocalDiscrepancy P a
  have hu_bdd := exists_bound_upperLocalDiscrepancy P a
  have hu_ne := not_ae_zero_upperLocalDiscrepancy hd P a
  let sgn : (Fin d → ℝ) → ℝ := fun t ↦ if 0 ≤ upperLocalDiscrepancy P a t then 1 else -1
  have hsgn_meas : Measurable sgn :=
    measurable_const.ite (measurableSet_le measurable_const hu_meas) measurable_const
  let gStar : (Fin d → ℝ) → ℝ := fun t ↦ sgn t * normingFun d (upperLocalDiscrepancy P a) t
  have hgStar_meas : Measurable gStar := hsgn_meas.mul (measurable_normingFun hu_meas)
  have hgStar_abs : (fun t ↦ |gStar t|) = normingFun d (upperLocalDiscrepancy P a) := by
    ext t; dsimp [gStar, sgn]; rw [abs_mul, abs_of_nonneg (normingFun_nonneg d _ t)]
    split_ifs <;> simp
  have hgStar_eNorm : eAssociateNorm d gStar = 1 := by
    rw [← eAssociateNorm_abs, hgStar_abs, eAssociateNorm_normingFun hu_meas hu_bdd hu_ne]
  have hgStar_fin : eAssociateNorm d gStar < ∞ := by rw [hgStar_eNorm]; exact ENNReal.one_lt_top
  let fStar : AnchoredSobolevOrlicz d := mkAnchoredSobolevOrlicz gStar hgStar_meas hgStar_fin
  have hfStar_norm : ‖fStar‖ ≤ 1 := by
    rw [norm_mkAnchoredSobolevOrlicz, associateNorm_def, hgStar_eNorm, ENNReal.toReal_one]
  have hint_eq : cubeIntegralFun d fStar - quadratureRule P a fStar =
      luxemburgDiscrepancy (reflectedPoints P) a := by
    rw [integrationError_eq_integral_anchoredDeriv_mul_upperLocalDiscrepancy hP a fStar,
      ← llogLNorm_upperLocalDiscrepancy P a, ← integral_abs_mul_normingFun hu_meas hu_bdd hu_ne]
    refine integral_congr_ae ((anchoredDeriv_mkAnchoredSobolevOrlicz_ae gStar hgStar_meas
      hgStar_fin).mono fun t ht ↦ ?_)
    dsimp only [gStar, sgn] at ht ⊢; rw [ht]
    by_cases hut : 0 ≤ upperLocalDiscrepancy P a t
    · rw [ite_eq_left_iff.2 fun h ↦ (h hut).elim, abs_of_nonneg hut]; ring
    · push Not at hut; rw [ite_eq_right_iff.2 fun h ↦ (not_le_of_gt hut h).elim, abs_of_neg hut]
      ring
  exact le_csSup hbdd ⟨fStar, hfStar_norm,
    by rw [hint_eq, abs_of_nonneg (luxemburgDiscrepancy_nonneg _ _)]⟩

/-- **Initial integration error identity**: for $d \ge 1$,
$e(0; \mathcal{F}_d) = \mathrm{disc}_\Phi(0, d) = \|v_d\|_\Phi$. -/
theorem initialIntegrationError_eq_initialDiscrepancy {d : ℕ} (hd : 1 ≤ d) :
    initialIntegrationError d = initialDiscrepancy d := by
  let P₀ : Fin 0 → Fin d → ℝ := Fin.elim0; let a₀ : Fin 0 → ℝ := Fin.elim0
  have hdual := worstCaseError_eq_luxemburgDiscrepancy_reflected hd (fun k ↦ Fin.elim0 k) a₀
    (P := P₀)
  have hlhs : worstCaseError P₀ a₀ = initialIntegrationError d := by
    rw [worstCaseError_def, initialIntegrationError_def]; congr 1; ext v
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [quadratureRule_zero_nodes, sub_zero]
  have hrhs : luxemburgDiscrepancy (reflectedPoints P₀) a₀ = initialDiscrepancy d := by
    rw [luxemburgDiscrepancy_def, show discrepancyFun (reflectedPoints P₀) a₀ = -boxVolume d from
      funext fun t ↦ discrepancyFun_zero _ _ t, llogLNorm_neg, initialDiscrepancy_def]
  rwa [hlhs, hrhs] at hdual
/-- Minimal nonnegative-weight integration error equals `minDiscrepancyNonneg N d` for $d \ge 1$. -/
theorem sInf_worstCaseError_nonneg_eq_minDiscrepancyNonneg {N d : ℕ} (hd : 1 ≤ d) :
    sInf {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
      (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = worstCaseError P a} =
      minDiscrepancyNonneg N d := by
  rw [minDiscrepancyNonneg_def]; congr 1; ext v; constructor
  · rintro ⟨P, a, hP, ha, rfl⟩
    exact ⟨reflectedPoints P, a, reflectedPoints_mem_unitCube hP, ha,
      worstCaseError_eq_luxemburgDiscrepancy_reflected hd hP a⟩
  · rintro ⟨P, a, hP, ha, rfl⟩
    refine ⟨reflectedPoints P, a, reflectedPoints_mem_unitCube hP, ha, ?_⟩
    rw [worstCaseError_eq_luxemburgDiscrepancy_reflected hd (reflectedPoints_mem_unitCube hP) a,
      reflectedPoints_reflectedPoints]

end Papers.arxiv_2610_21717
