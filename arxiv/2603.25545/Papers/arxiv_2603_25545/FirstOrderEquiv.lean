module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Subham Pal,
   "Characterisation of Convergence, Boundedness and Unboundedness in Solutions of Second Order
   Linear Differential Equations", arXiv:2603.25545v1, https://arxiv.org/abs/2603.25545v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25545.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# First-Order Equivalence and Convergence/Boundedness Characterizations (`arXiv:2603.25545`)

This module formalizes the first-order reduction and asymptotic characterizations for the forced
second-order linear differential equation $x''(t) + a x'(t) + b x(t) = f(t)$ on $[0, \infty)$
under standard Lean axioms:

1. **Variation-of-constants and converse representations (`eq.Xvoc`, `eq.y1xrep`)**: expressing
   the state vector $X(t) = (x(t), x'(t))$ in terms of $Y(t) = (0, y_1(t))$ via $\Phi(t)$, and
   conversely expressing $y_1(t)$ in terms of $x$ and $x'$.
2. **Fubini integral identity (`lemma:delta_integral`, Lemma 8)** and integration by parts for
   $y_1$ in terms of $f_1$ and $\delta f$.
3. **Sliding-average identity (`eq.fthetarepy1`)** and **Gripenberg–Londen–Staffans uniform
   boundedness** via the Baire Category Theorem on $[0, 1]$, yielding $y_1(t) \to 0$ from
   pointwise convergence $f_\theta(t) \to 0$ ($\theta \in [0, 1]$).
4. **Theorem 2 (`thm.xxprintf`)**: four-way equivalence of convergence to $0$ of $(x, x')$,
   $y_1$, $\sup_{\theta \in [0, 1]} |f_\theta(t)|$, and pointwise $f_\theta(t)$ for $a > 0, b > 0$.
5. **Theorem 3 (`thm.xxprintfbdd`)**: three-way equivalence of boundedness of $(x, x')$, $y_1$,
   and uniform boundedness of $f_\theta(t)$ on $[0, \infty) \times [0, 1]$ for $a > 0, b > 0$.
6. **Theorem 4 (`thm.xf`)** and its boundedness counterpart: equivalence of convergence (resp.
   boundedness) of $(x, x', x'')$ with convergence (resp. boundedness) of continuous $f$.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ENNReal ContDiff InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_25545

/-! ### 1. Integration-by-Parts Helpers and First-Order Representations (`eq.Xvoc`, `eq.y1xrep`) -/

private lemma abs_add3_le (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| := by
  have h1 : |x + y + z| ≤ |x + y| + |z| := by
    simpa only [Real.norm_eq_abs] using norm_add_le (x + y) z
  have h2 : |x + y| ≤ |x| + |y| := by
    simpa only [Real.norm_eq_abs] using norm_add_le x y
  linarith

private lemma abs_sub3_le (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add3_le x (-y) (-z)

private lemma abs_sub_add_le (x y z : ℝ) : |x - y + z| ≤ |x| + |y| + |z| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add3_le x (-y) z

private lemma abs_add_sub_le (x y z : ℝ) : |x + y - z| ≤ |x| + |y| + |z| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add3_le x y (-z)

private lemma integrableOn_Icc_of_locallyIntegrableOn_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) (t : ℝ) :
    IntegrableOn g (Set.Icc 0 t) volume :=
  (hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc

private lemma integrableOn_Ioc_of_locallyIntegrableOn_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) (t : ℝ) :
    IntegrableOn g (Set.Ioc 0 t) volume :=
  (integrableOn_Icc_of_locallyIntegrableOn_Ici hg t).mono_set Set.Ioc_subset_Icc_self

private lemma intervalIntegrable_of_locallyIntegrableOn_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b := by
  have hint := integrableOn_Icc_of_locallyIntegrableOn_Ici hg (max a b)
  refine ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_of_le_left ha)).mpr hint).mono_set
    ?_
  rw [Set.uIcc_of_le (le_max_of_le_left ha)]
  exact Set.uIcc_subset_Icc ⟨ha, le_max_left a b⟩ ⟨hb, le_max_right a b⟩

private lemma integrableOn_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) volume :=
  (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one).congr_fun
    (fun u _ ↦ by simp) measurableSet_Ioi

private lemma integrableOn_exp_mul_Icc {w g : ℝ → ℝ} (hw : Continuous w) {t : ℝ}
    (hg : IntegrableOn g (Set.Icc 0 t) volume) :
    IntegrableOn (fun s ↦ Real.exp (w s) * g s) (Set.Icc 0 t) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hw).continuousOn
  refine (hg.norm.const_mul (max C 0)).mono'
    ((Real.continuous_exp.comp hw).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hbnd : Real.exp (w s) ≤ max C 0 := by
    have h1 : ‖Real.exp (w s)‖ ≤ C := hC s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg (w s))] at h1
    exact h1.trans (le_max_left C 0)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg (w s))]
  exact mul_le_mul_of_nonneg_right hbnd (abs_nonneg (g s))

private lemma intervalIntegrable_exp_sub_mul {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : IntegrableOn g (Set.Icc 0 t) volume) :
    IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * g s) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (integrableOn_exp_mul_Icc (continuous_const.sub continuous_id).neg hg)

private lemma exp_neg_mul_integral_exp_mul (g : ℝ → ℝ) (t : ℝ) :
    Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * g s =
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * g s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (Set.Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [show (0 : ℝ) ≤ t from ht]
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_of_locallyIntegrableOn_Ici hg le_rfl hT) left_mem_uIcc
  rw [Set.uIcc_of_le hT] at hprim
  exact (hprim.continuousWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t,
      fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩)

private lemma continuousOn_movingAvg_one {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    ContinuousOn (movingAvg g 1) (Set.Ici 0) := by
  have hp := continuousOn_primitive_Ici hg
  have hmap : Set.MapsTo (fun r : ℝ ↦ max (r - 1) 0) (Set.Ici 0) (Set.Ici 0) :=
    fun _ _ ↦ le_max_right _ _
  refine (hp.sub (hp.comp ((continuous_id.sub continuous_const).max continuous_const).continuousOn
    hmap)).congr fun r hr ↦ ?_
  simp only [Function.comp_apply, Pi.sub_apply, id_eq, movingAvg_def]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_locallyIntegrableOn_Ici hg le_rfl (le_max_right (r - 1) 0))
    (intervalIntegrable_of_locallyIntegrableOn_Ici hg (le_max_right (r - 1) 0) hr)]

private lemma bdd_of_continuousOn_Ici_of_tendsto_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_lim : Tendsto g atTop (𝓝 0)) :
    ∃ B > 0, ∀ t ≥ 0, |g t| ≤ B := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg_lim 1 zero_lt_one
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono fun _ h ↦ h.1)
  refine ⟨max 1 (C + 1), by positivity, fun t ht ↦ ?_⟩
  rcases le_total t (max T 0) with hle | hge
  · have h1 : |g t| ≤ C := by simpa only [Real.norm_eq_abs] using hC t ⟨ht, hle⟩
    exact h1.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 (C + 1)))
  · have h2 : |g t| < 1 := by
      simpa only [Real.dist_eq, sub_zero] using hT t ((le_max_left T 0).trans hge)
    exact h2.le.trans (le_max_left 1 (C + 1))

private lemma exp_mul_sub_eq_integral {g h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh : IntegrableOn h (Set.Icc 0 t) volume)
    (hg : ∀ r ∈ Set.Icc 0 t, g r = g 0 + ∫ s in (0 : ℝ)..r, h s) :
    Real.exp t * g t - g 0 = ∫ s in (0 : ℝ)..t, Real.exp s * (g s + h s) := by
  have hAC :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht hh).mpr hg
  have hexp_ac : AbsolutelyContinuousOnInterval Real.exp 0 t :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hderiv_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      deriv (fun r ↦ Real.exp r * g r) s = Real.exp s * (g s + h s) := by
    filter_upwards [hAC.2] with s hgs
    have hmul : HasDerivAt (fun r ↦ Real.exp r * g r) (Real.exp s * g s + Real.exp s * h s) s :=
      (Real.hasDerivAt_exp s).mul hgs
    rw [hmul.deriv]; ring
  have hftc := (hexp_ac.mul hAC.1).integral_deriv_eq_sub
  dsimp only [Pi.mul_apply] at hftc
  rw [Real.exp_zero, one_mul] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le ht]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_ae] with s hs hsmem
  exact hs (Set.Ioc_subset_Icc_self hsmem)

private lemma y1_eq_exp_neg_mul_primitive (f : ℝ → ℝ) (r : ℝ) :
    y1 f r = Real.exp (-r) * ∫ s in (0 : ℝ)..r, Real.exp s * f s := by
  rw [y1_def, exp_neg_mul_integral_exp_mul]

private lemma y1_eq_add_integral {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    y1 f t = ∫ s in (0 : ℝ)..t, (-y1 f s + f s) := by
  have hint_ef := integrableOn_exp_mul_Icc continuous_id
    (integrableOn_Icc_of_locallyIntegrableOn_Ici hf t)
  let W : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, Real.exp s * f s
  have hW_ac :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht hint_ef).mpr fun r _ ↦ by
        change W r = W 0 + ∫ s in (0 : ℝ)..r, Real.exp s * f s
        dsimp only [W]; rw [intervalIntegral.integral_same, zero_add]
  have hexp_neg_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-s)) 0 t :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.neg.comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hy1_ac : AbsolutelyContinuousOnInterval (y1 f) 0 t :=
    (hexp_neg_ac.mul hW_ac.1).congr fun r _ ↦ (y1_eq_exp_neg_mul_primitive f r).symm
  have hderiv_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      deriv (y1 f) s = -y1 f s + f s := by
    rw [show y1 f = fun r ↦ Real.exp (-r) * W r from funext (y1_eq_exp_neg_mul_primitive f)]
    filter_upwards [hW_ac.2] with s hWs
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have hmul : HasDerivAt (fun r ↦ Real.exp (-r) * W r)
        (-Real.exp (-s) * W s + Real.exp (-s) * (Real.exp s * f s)) s := hd1.mul hWs
    rw [hmul.deriv]
    have hcancel : Real.exp (-s) * (Real.exp s * f s) = f s := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hftc := hy1_ac.integral_deriv_eq_sub
  rw [y1_zero, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le ht]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_ae] with s hs hsmem
  exact hs (Set.Ioc_subset_Icc_self hsmem)

private lemma continuousOn_y1 {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    ContinuousOn (y1 f) (Set.Ici 0) := by
  have hef_loc : LocallyIntegrableOn (fun s ↦ Real.exp s * f s) (Set.Ici 0) volume := fun t _ ↦
    ⟨Set.Icc 0 (t + 1), mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t,
      fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩,
      integrableOn_exp_mul_Icc continuous_id (integrableOn_Icc_of_locallyIntegrableOn_Ici hf _)⟩
  exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
    (continuousOn_primitive_Ici hef_loc)).congr fun r _ ↦ y1_eq_exp_neg_mul_primitive f r

private noncomputable def inrCLM : ℝ →L[ℝ] StateSpace :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (Sum.inr ()) (1 : ℝ))

private lemma inrCLM_comp (g : ℝ → ℝ) : (fun s ↦ inrCLM (g s)) = forcingVec g := by
  ext s i; cases i with
  | inl u => cases u; simp [inrCLM, EuclideanSpace.single]
  | inr u => cases u; simp [inrCLM, EuclideanSpace.single]

private lemma continuousOn_forcingVec {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (forcingVec g) (Set.Ici 0) := by
  rw [← inrCLM_comp g]; exact inrCLM.continuous.comp_continuousOn hg

/-- The vector `Y(t) = (0, y₁(t))` is a Carathéodory solution of `Y' = -Y + F` on `[0, ∞)`. -/
theorem isLinearCaratheodorySolFrom_forcingVec_y1 {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    ODE.IsLinearCaratheodorySolFrom (-ContinuousLinearMap.id ℝ StateSpace)
      (forcingVec f) 0 (forcingVec (y1 f)) := by
  have hy1_cont := continuousOn_y1 hf
  rw [ODE.isLinearCaratheodorySolFrom_iff]
  refine ⟨continuousOn_forcingVec hy1_cont, fun T hT ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · rw [← inrCLM_comp f]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (inrCLM.integrable_comp (integrableOn_Icc_of_locallyIntegrableOn_Ici hf T))
  · have hint_g : IntervalIntegrable (fun s ↦ -y1 f s + f s) volume 0 t :=
      ((hy1_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1).neg.add
        (intervalIntegrable_of_locallyIntegrableOn_Ici hf le_rfl ht.1)
    have hfun : (fun s ↦ (-ContinuousLinearMap.id ℝ StateSpace) (forcingVec (y1 f) s) +
        forcingVec f s) = fun s ↦ inrCLM (-y1 f s + f s) := by
      ext s i; cases i with
      | inl u => cases u; simp [inrCLM, EuclideanSpace.single]
      | inr u => cases u; simp [inrCLM, EuclideanSpace.single]
    rw [hfun, ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) inrCLM hint_g,
      ← y1_eq_add_integral hf ht.1]
    ext i; cases i with
    | inl u => cases u; simp [inrCLM, EuclideanSpace.single]
    | inr u => cases u; simp [inrCLM, EuclideanSpace.single]

/-- **Equation (`eq.Xvoc`)**: variation-of-constants representation of `X(t) = (x(t), v(t))` in
terms of `Y(t) = (0, y₁(t))` and `Φ(t) = exp(t A)` for `t ≥ 0`. -/
theorem stateVec_eq_variationOfConstants_y1 {a b : ℝ} {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x v : ℝ → ℝ}
    (hx0 : x 0 = ξ₀) (hv0 : v 0 = ξ₁)
    (hX : ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 (stateVec x v))
    {t : ℝ} (ht : 0 ≤ t) :
    stateVec x v t = forcingVec (y1 f) t +
      NormedSpace.exp (t • companionCLM a b) (stateVec (fun _ ↦ ξ₀) (fun _ ↦ ξ₁) 0) +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • companionCLM a b)
        ((ContinuousLinearMap.id ℝ StateSpace + companionCLM a b) (forcingVec (y1 f) s)) := by
  let A : StateSpace →L[ℝ] StateSpace := companionCLM a b
  let I : StateSpace →L[ℝ] StateSpace := ContinuousLinearMap.id ℝ StateSpace
  have hY := isLinearCaratheodorySolFrom_forcingVec_y1 hf
  have hZ : ODE.IsLinearCaratheodorySolFrom A
      (fun s ↦ (I + A) (forcingVec (y1 f) s)) 0 (stateVec x v - forcingVec (y1 f)) := by
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hX.continuousOn.sub hY.continuousOn, fun T hT ↦ ⟨?_, fun r hr ↦ ?_⟩⟩
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        ((I + A).integrable_comp ((hY.continuousOn.mono Set.Icc_subset_Ici_self).integrableOn_Icc))
    · have hfun : (fun s ↦ A ((stateVec x v - forcingVec (y1 f)) s) +
          (I + A) (forcingVec (y1 f) s)) =
          fun s ↦ (A (stateVec x v s) + forcingVec f s) -
            ((-I) (forcingVec (y1 f) s) + forcingVec f s) := by
        ext s; simp only [Pi.sub_apply, add_apply, neg_apply, map_sub]; abel_nf
      rw [Pi.sub_apply, Pi.sub_apply, hfun,
        intervalIntegral.integral_sub (hX.intervalIntegrable_rhs hr.1)
          (hY.intervalIntegrable_rhs hr.1),
        hX.eq_add_intervalIntegral hr.1, hY.eq_add_intervalIntegral hr.1]
      abel_nf
  have hvoc := hZ.eq_variationOfConstants ht
  have hZ0 : (stateVec x v - forcingVec (y1 f)) 0 = stateVec (fun _ ↦ ξ₀) (fun _ ↦ ξ₁) 0 := by
    ext i; cases i with
    | inl u => cases u; simp [hx0]
    | inr u => cases u; simp [hv0]
  rw [sub_zero, hZ0, Pi.sub_apply] at hvoc
  exact eq_add_of_sub_eq' (by rw [sub_add_eq_sub_sub, hvoc, add_sub_cancel_left])

private lemma stateVec_second_coord_props {a b : ℝ} {f : ℝ → ℝ} {x v : ℝ → ℝ}
    (hX : ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 (stateVec x v)) :
    ContinuousOn x (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧
      ∀ r ≥ (0 : ℝ), v r = v 0 + ∫ s in (0 : ℝ)..r, (-b * x s - a * v s + f s) := by
  let proj₂ : StateSpace →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (Sum.inr ()) (1 : ℝ))
  have hproj₂ : ∀ z : StateSpace, proj₂ z = z (Sum.inr ()) := fun z ↦ by
    simp [proj₂, EuclideanSpace.inner_single_left]
  refine ⟨fun r hr ↦
      (PiLp.continuous_apply 2 (fun _ : Unit ⊕ Unit ↦ ℝ) (Sum.inl ())).continuousAt
        |>.comp_continuousWithinAt (hX.continuousOn r hr),
    fun r hr ↦
      (PiLp.continuous_apply 2 (fun _ : Unit ⊕ Unit ↦ ℝ) (Sum.inr ())).continuousAt
        |>.comp_continuousWithinAt (hX.continuousOn r hr),
    fun r hr ↦ ?_⟩
  have hcoord := congrArg proj₂ (hX.eq_add_intervalIntegral hr)
  rw [hproj₂, stateVec_apply_inr, map_add, hproj₂, stateVec_apply_inr,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) proj₂
      (hX.intervalIntegrable_rhs hr)] at hcoord
  rw [hcoord]; congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hproj₂]; simp

/-- **Equation (`eq.y1xrep`, velocity form)**: converse representation of `y₁(t)` in terms of
`x` and its velocity `v` for `t ≥ 0`. -/
theorem y1_eq_of_isSecondOrderCaratheodorySol {a b : ℝ} {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₁ : ℝ} {x v : ℝ → ℝ}
    (hv0 : v 0 = ξ₁)
    (hX : ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 (stateVec x v))
    {t : ℝ} (ht : 0 ≤ t) :
    y1 f t = v t - Real.exp (-t) * ξ₁ +
      (a - 1) * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * v s) +
      b * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * x s := by
  obtain ⟨hx_cont, hv_cont, hv_eq⟩ := stateVec_second_coord_props hX
  let h : ℝ → ℝ := fun s ↦ -b * x s - a * v s + f s
  have hx_icc : IntegrableOn x (Set.Icc 0 t) volume :=
    (hx_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hv_icc : IntegrableOn v (Set.Icc 0 t) volume :=
    (hv_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hf_icc := integrableOn_Icc_of_locallyIntegrableOn_Ici hf t
  have hibp := exp_mul_sub_eq_integral (g := v) ht
    (((hx_icc.const_mul (-b)).sub (hv_icc.const_mul a)).add hf_icc) fun r hr ↦ hv_eq r hr.1
  rw [hv0] at hibp
  have hibp' := congrArg (fun z ↦ Real.exp (-t) * z) hibp
  change Real.exp (-t) * (Real.exp t * v t - ξ₁) =
    Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (v s + h s) at hibp'
  have hlhs : Real.exp (-t) * (Real.exp t * v t - ξ₁) = v t - Real.exp (-t) * ξ₁ := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hx_ii := (intervalIntegrable_exp_sub_mul ht hx_icc).const_mul b
  have hv_ii := (intervalIntegrable_exp_sub_mul ht hv_icc).const_mul (a - 1)
  have hf_ii := intervalIntegrable_exp_sub_mul ht hf_icc
  have hrhs : Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (v s + h s) =
      y1 f t - (a - 1) * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * v s) -
        b * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * x s := by
    rw [exp_neg_mul_integral_exp_mul, y1_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hf_ii hv_ii,
      ← intervalIntegral.integral_sub (hf_ii.sub hv_ii) hx_ii]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [h]; ring
  linarith

private lemma deriv_eq_of_hasDerivWithinAt_Ici {x v : ℝ → ℝ}
    (hv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t) {t : ℝ} (ht : 0 < t) :
    deriv x t = v t :=
  ((hv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv

/-- **Equation (`eq.y1xrep`, derivative form)**: representation of `y₁(t)` in terms of `x` and
`deriv x` for `t > 0`. -/
theorem y1_eq_deriv_of_isSecondOrderCaratheodorySol {a b : ℝ} {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₁ : ℝ} {x v : ℝ → ℝ}
    (hv0 : v 0 = ξ₁) (hv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
    (hX : ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 (stateVec x v))
    {t : ℝ} (ht : 0 < t) :
    y1 f t = deriv x t - Real.exp (-t) * ξ₁ +
      (a - 1) * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * deriv x s) +
      b * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * x s := by
  rw [y1_eq_of_isSecondOrderCaratheodorySol hf hv0 hX ht.le,
    deriv_eq_of_hasDerivWithinAt_Ici hv ht]
  congr 1; congr 1; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le ht.le]
  exact Filter.Eventually.of_forall fun s hs ↦ by
    rw [deriv_eq_of_hasDerivWithinAt_Ici hv hs.1]

/-! ### 2. Lemma 8 (`lemma:delta_integral`) and Integration by Parts for `y₁` -/

/-- **Lemma 8 (`lemma:delta_integral`)**: for `g ∈ L¹_loc([0, ∞))` and `t ≥ 0`,
`∫₀ᵗ (δg)(s) ds = ∫₀¹ g_θ(t) dθ`. -/
theorem integral_deltaAvg_eq_integral_movingAvg {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, deltaAvg g s = ∫ θ in (0 : ℝ)..1, movingAvg g θ t := by
  have hg_int := integrableOn_Ioc_of_locallyIntegrableOn_Ici hg t
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (p.1 - 1) 0 < p.2 ∧ p.2 ≤ p.1}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (t - p.1) 0 < p.2 ∧ p.2 ≤ t}
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_lt ((measurable_fst.sub measurable_const).max measurable_const)
      measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_lt ((measurable_const.sub measurable_fst).max measurable_const)
      measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  let K₁ : ℝ → ℝ → ℝ := fun s u ↦ S₁.indicator (fun p ↦ g p.2) (s, u)
  let K₂ : ℝ → ℝ → ℝ := fun θ u ↦ S₂.indicator (fun p ↦ g p.2) (θ, u)
  have hI₁ : (∫ s in (0 : ℝ)..t, movingAvg g 1 s) =
      ∫ u in Set.Ioc 0 t, (min t (u + 1) - u) * g u := by
    rw [intervalIntegral.integral_of_le ht]
    have hrow : ∀ s ∈ Set.Ioc 0 t, movingAvg g 1 s = ∫ u, K₁ s u ∂μ := fun s hs ↦ by
      rw [movingAvg_def, intervalIntegral.integral_of_le (max_le (by linarith) hs.1.le)]
      have hind : (fun u ↦ K₁ s u) = (Set.Ioc (max (s - 1) 0) s).indicator g := by
        ext u; simp [K₁, S₁, Set.indicator_apply]
      rw [hind, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc (le_max_right (s - 1) 0) hs.2)]
    have hswap1 : Integrable (Function.uncurry K₁) (μ.prod μ) :=
      (hg_int.comp_snd (μ := μ)).indicator hS₁_meas
    rw [setIntegral_congr_fun measurableSet_Ioc hrow, MeasureTheory.integral_integral_swap hswap1]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hind : (fun s ↦ K₁ s u) = (Set.Ico u (u + 1)).indicator (fun _ ↦ g u) := by
      ext s; simp only [K₁, S₁, Set.indicator_apply, Set.mem_ofPred_eq, max_lt_iff, Set.mem_Ico]
      congr 1; exact propext ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h2, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, hu.1⟩, h1⟩⟩
    have hinter : Set.Ioc u (u + 1) ∩ Set.Ioc 0 t = Set.Ioc u (min t (u + 1)) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩ ↦ ⟨h1, le_min h4 h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (le_min_iff.mp h2).2⟩, ⟨hu.1.trans h1, (le_min_iff.mp h2).1⟩⟩⟩
    have hinter' : Set.Ioc 0 t ∩ Set.Ioc u (u + 1) = Set.Ioc u (min t (u + 1)) := by
      rw [Set.inter_comm]; exact hinter
    have hae : (Set.Ioc 0 t ∩ Set.Ico u (u + 1) : Set ℝ) =ᵐ[volume] Set.Ioc u (min t (u + 1)) := by
      rw [← hinter']
      exact Filter.EventuallyEqSet.rfl.inter MeasureTheory.Ico_ae_eq_Ioc
    rw [hind, setIntegral_indicator measurableSet_Ico, MeasureTheory.setIntegral_congr_set hae,
      setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min hu.2 (by linarith : u ≤ u + 1))), smul_eq_mul]
  have hI₂ : (∫ θ in (0 : ℝ)..1, movingAvg g θ t) =
      ∫ u in Set.Ioc 0 t, max (1 - (t - u)) 0 * g u := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hrow : ∀ θ ∈ Set.Ioc 0 1, movingAvg g θ t = ∫ u, K₂ θ u ∂μ := fun θ hθ ↦ by
      rw [movingAvg_def, intervalIntegral.integral_of_le (max_le (by linarith [hθ.1]) ht)]
      have hind : (fun u ↦ K₂ θ u) = (Set.Ioc (max (t - θ) 0) t).indicator g := by
        ext u; simp [K₂, S₂, Set.indicator_apply]
      rw [hind, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc (le_max_right (t - θ) 0) le_rfl)]
    have hswap2 : Integrable (Function.uncurry K₂) (ν.prod μ) :=
      (hg_int.comp_snd (μ := ν)).indicator hS₂_meas
    rw [setIntegral_congr_fun measurableSet_Ioc hrow, MeasureTheory.integral_integral_swap hswap2]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hind : (fun θ ↦ K₂ θ u) = (Set.Ioi (t - u)).indicator (fun _ ↦ g u) := by
      ext θ; simp only [K₂, S₂, Set.indicator_apply, Set.mem_ofPred_eq, max_lt_iff, Set.mem_Ioi]
      congr 1; exact propext ⟨fun ⟨⟨h1, _⟩, _⟩ ↦ by linarith, fun h1 ↦ ⟨⟨by linarith, hu.1⟩, hu.2⟩⟩
    have hinter : Set.Ioi (t - u) ∩ Set.Ioc 0 1 = Set.Ioc (t - u) 1 := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, ⟨_, h3⟩⟩ ↦ ⟨h1, h3⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨(sub_nonneg.mpr hu.2).trans_lt h1, h2⟩⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ioi, Set.inter_comm, hinter, setIntegral_const,
      Measure.real, Real.volume_Ioc, smul_eq_mul]
    rcases le_total (t - u) 1 with hle | hge
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hge), ENNReal.toReal_zero,
        max_eq_right (sub_nonpos.mpr hge)]
  have hint_g1 : IntervalIntegrable (movingAvg g 1) volume 0 t :=
    ((continuousOn_movingAvg_one hg).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [show (fun s ↦ deltaAvg g s) = fun s ↦ g s - movingAvg g 1 s from funext (deltaAvg_def g),
    intervalIntegral.integral_sub (intervalIntegrable_of_locallyIntegrableOn_Ici hg le_rfl ht)
      hint_g1, hI₁, hI₂, intervalIntegral.integral_of_le ht]
  have hint_term1 : IntegrableOn (fun u ↦ (min t (u + 1) - u) * g u) (Set.Ioc 0 t) volume := by
    refine (hg_int.norm.const_mul (t + 1)).mono'
      (((measurable_const.min (measurable_id.add measurable_const)).sub
        measurable_id).aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (abs_nonneg _)
    exact ⟨by linarith [le_min hu.2 (by linarith : u ≤ u + 1)],
      by linarith [min_le_right t (u + 1)]⟩
  have hint_term2 : IntegrableOn (fun u ↦ max (1 - (t - u)) 0 * g u) (Set.Ioc 0 t) volume := by
    refine (hg_int.norm.const_mul (1 + |t|)).mono'
      (((measurable_const.sub (measurable_const.sub measurable_id)).max
        measurable_const).aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith [hu.2, abs_nonneg t]) (by positivity))
      (abs_nonneg _)
  have hsum : (∫ u in Set.Ioc 0 t, (min t (u + 1) - u) * g u) +
      (∫ u in Set.Ioc 0 t, max (1 - (t - u)) 0 * g u) = ∫ u in Set.Ioc 0 t, g u := by
    rw [← integral_add hint_term1 hint_term2]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rcases le_total t (u + 1) with hle | hge
    · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
  linarith

private lemma locallyIntegrableOn_deltaAvg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    LocallyIntegrableOn (deltaAvg f) (Set.Ici 0) volume := by
  rw [show deltaAvg f = fun s ↦ f s - movingAvg f 1 s from funext (deltaAvg_def f)]
  exact hf.sub ((continuousOn_movingAvg_one hf).locallyIntegrableOn measurableSet_Ici)

/-- Integration-by-parts decomposition of `y₁(t)` in terms of `f₁` and `F₁(t) = ∫₀ᵗ (δf)(s) ds`. -/
theorem y1_eq_conv_movingAvg_one_add_primitive_deltaAvg {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    y1 f t = (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f 1 s) +
      (∫ s in (0 : ℝ)..t, deltaAvg f s) -
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ∫ u in (0 : ℝ)..s, deltaAvg f u := by
  let F₁ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, deltaAvg f s
  have hdelta_loc := locallyIntegrableOn_deltaAvg hf
  have hdelta_cc := integrableOn_Icc_of_locallyIntegrableOn_Ici hdelta_loc t
  have hF₁0 : F₁ 0 = 0 := intervalIntegral.integral_same
  have hibp := exp_mul_sub_eq_integral (g := F₁) ht hdelta_cc fun r _ ↦ by rw [hF₁0, zero_add]
  have hibp' := congrArg (fun z ↦ Real.exp (-t) * z) (by simpa only [hF₁0, sub_zero] using hibp)
  have hlhs : Real.exp (-t) * (Real.exp t * F₁ t) = F₁ t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hint1 := intervalIntegrable_exp_sub_mul ht
    ((continuousOn_primitive_Ici hdelta_loc).mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hint2 := intervalIntegrable_exp_sub_mul ht hdelta_cc
  have hrhs : Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * (F₁ s + deltaAvg f s) =
      (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * F₁ s) +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * deltaAvg f s := by
    rw [exp_neg_mul_integral_exp_mul, ← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hint_f1 := intervalIntegrable_exp_sub_mul ht
    ((continuousOn_movingAvg_one hf).mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hy1_split : y1 f t = (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f 1 s) +
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * deltaAvg f s := by
    rw [y1_def, ← intervalIntegral.integral_add hint_f1 hint2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [deltaAvg_def]; ring
  linarith

/-! ### 3. Relation `eq.fthetarepy1` and Gripenberg–Londen–Staffans Uniform Boundedness -/

/-- **Equation (`eq.fthetarepy1`)**: for `t ≥ 1` and `θ ∈ [0, 1]`,
`f_θ(t) = y₁(t) - y₁(t - θ) + ∫_{t - θ}^t y₁(s) ds`. -/
theorem movingAvg_eq_y1_sub_add_integral {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t θ : ℝ}
    (ht : 1 ≤ t) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    movingAvg f θ t = y1 f t - y1 f (t - θ) + ∫ s in (t - θ)..t, y1 f s := by
  have ht0 : 0 ≤ t := by linarith
  have htθ0 : 0 ≤ t - θ := by linarith [hθ.2]
  rw [movingAvg_eq_of_le f (hθ.2.trans ht), y1_eq_add_integral hf ht0, y1_eq_add_integral hf htθ0]
  have hy1_ii : IntervalIntegrable (y1 f) volume 0 t :=
    ((continuousOn_y1 hf).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0
  have hf_ii : IntervalIntegrable f volume 0 t :=
    intervalIntegrable_of_locallyIntegrableOn_Ici hf le_rfl ht0
  have htot_ii : IntervalIntegrable (fun s ↦ -y1 f s + f s) volume 0 t := hy1_ii.neg.add hf_ii
  have hmem : t - θ ∈ Set.uIcc 0 t := Set.mem_uIcc_of_le htθ0 (by linarith [hθ.1])
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (htot_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem))
    (htot_ii.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc))
  have hint_eq : (∫ s in (t - θ)..t, (-y1 f s + f s)) =
      -(∫ s in (t - θ)..t, y1 f s) + ∫ s in (t - θ)..t, f s := by
    rw [intervalIntegral.integral_add (f := fun s ↦ -y1 f s) (g := f)
      (hy1_ii.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)).neg
      (hf_ii.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)),
      intervalIntegral.integral_neg]
  linarith

private lemma continuousOn_movingAvg_param {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun θ ↦ movingAvg f θ t) (Set.Icc 0 1) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_of_locallyIntegrableOn_Ici hf le_rfl ht) left_mem_uIcc
  rw [Set.uIcc_of_le ht] at hprim
  have hmap : Set.MapsTo (fun θ : ℝ ↦ max (t - θ) 0) (Set.Icc 0 1) (Set.Icc 0 t) :=
    fun θ hθ ↦ ⟨le_max_right _ _, max_le (by linarith [hθ.1]) ht⟩
  refine ((continuousOn_const (c := ∫ u in (0 : ℝ)..t, f u)).sub (hprim.comp
    ((continuous_const.sub continuous_id).max continuous_const).continuousOn hmap)).congr ?_
  intro θ _
  simp only [Function.comp_apply, Pi.sub_apply, id_eq, movingAvg_def]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_locallyIntegrableOn_Ici hf le_rfl (le_max_right (t - θ) 0))
    (intervalIntegrable_of_locallyIntegrableOn_Ici hf (le_max_right (t - θ) 0) ht)]

/-- **Gripenberg–Londen–Staffans uniform boundedness** via the Baire Category Theorem: if
`f_θ(t) → 0` as `t → ∞` for every `θ ∈ [0, 1]`, then `f_θ(t)` is uniformly bounded on
`[T₂, ∞) × [0, 1]` for some `T₂ ≥ 0`. -/
theorem exists_uniform_bound_movingAvg_of_tendsto_zero {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hlim : ∀ θ ∈ Set.Icc (0 : ℝ) 1, Tendsto (movingAvg f θ) atTop (𝓝 0)) :
    ∃ K₂ > 0, ∃ T₂ ≥ 0, ∀ t ≥ T₂, ∀ θ ∈ Set.Icc (0 : ℝ) 1, |movingAvg f θ t| ≤ K₂ := by
  let X := Set.Icc (0 : ℝ) 1
  have : Nonempty X := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have : CompleteSpace X := isClosed_Icc.completeSpace_coe
  let E : ℕ → Set X := fun m ↦ {θ : X | ∀ t ≥ (m : ℝ), |movingAvg f θ.1 t| ≤ 1}
  have hE_closed : ∀ m : ℕ, IsClosed (E m) := by
    intro m
    rw [show E m = ⋂ (t : {t : ℝ // (m : ℝ) ≤ t}), {θ : X | |movingAvg f θ.1 t.1| ≤ 1} by
      ext θ; simp [E]]
    refine isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
    exact continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_movingAvg_param hf ((Nat.cast_nonneg m).trans t.2)).abs
  have hE_union : ⋃ m : ℕ, E m = Set.univ := by
    ext θ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E, Set.mem_ofPred_eq]
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hlim θ.1 θ.2) 1 zero_lt_one
    obtain ⟨m, hm⟩ := exists_nat_ge T
    exact ⟨m, fun t ht ↦ by simpa only [Real.dist_eq, sub_zero] using (hT t (hm.trans ht)).le⟩
  obtain ⟨m₀, θ₀, hθ₀_int⟩ := nonempty_interior_of_iUnion_of_closed hE_closed hE_union
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hθ₀_int
  obtain ⟨η, hη_pos, hball⟩ := hθ₀_int
  set α : ℝ := max 0 (θ₀.1 - η / 2)
  set β : ℝ := min 1 (θ₀.1 + η / 2)
  have hα_nn : 0 ≤ α := le_max_left 0 _
  have hβ_le : β ≤ 1 := min_le_left 1 _
  have hα_le_θ₀ : α ≤ θ₀.1 := max_le θ₀.2.1 (by linarith)
  have hθ₀_le_β : θ₀.1 ≤ β := le_min θ₀.2.2 (by linarith)
  have hα_lt_β : α < β := by
    rcases lt_or_eq_of_le θ₀.2.1 with hpos | h0
    · exact (max_lt hpos (by linarith)).trans_le hθ₀_le_β
    · rw [show α = 0 from max_eq_left (by linarith)]; exact lt_min zero_lt_one (by linarith)
  have hsub_Em₀ : ∀ θ ∈ Set.Icc α β, ∀ t ≥ (m₀ : ℝ), |movingAvg f θ t| ≤ 1 := by
    intro θ hθ t ht
    have hdist : dist (⟨θ, ⟨hα_nn.trans hθ.1, hθ.2.trans hβ_le⟩⟩ : X) θ₀ < η := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have := le_max_right (0 : ℝ) (θ₀.1 - η / 2)
      have := min_le_right (1 : ℝ) (θ₀.1 + η / 2)
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    exact hball hdist t ht
  set δ : ℝ := β - α
  have hδ_pos : 0 < δ := sub_pos.mpr hα_lt_β
  set T₁ : ℝ := max (m₀ : ℝ) 1
  have hT₁_ge_one : 1 ≤ T₁ := le_max_right _ 1
  have hT₁_ge_m₀ : (m₀ : ℝ) ≤ T₁ := le_max_left _ 1
  have hsmall : ∀ s ≥ T₁, ∀ φ ∈ Set.Icc 0 δ, |movingAvg f φ s| ≤ 2 := by
    intro s hs φ hφ
    have hα_le1 : α ≤ 1 := hα_le_θ₀.trans θ₀.2.2
    have hαφ_mem : α + φ ∈ Set.Icc α β := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hαφ_le1 : α + φ ≤ 1 := hαφ_mem.2.trans hβ_le
    have hsplit : movingAvg f (α + φ) (s + α) = movingAvg f φ s + movingAvg f α (s + α) := by
      rw [movingAvg_eq_of_le f (θ := α + φ) (t := s + α) (by linarith),
        movingAvg_eq_of_le f (θ := φ) (t := s) (by linarith),
        movingAvg_eq_of_le f (θ := α) (t := s + α) (by linarith),
        show s + α - (α + φ) = s - φ by ring, show s + α - α = s by ring]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_locallyIntegrableOn_Ici hf (by linarith) (by linarith))
        (intervalIntegrable_of_locallyIntegrableOn_Ici hf (by linarith) (by linarith))).symm
    have hb1 := hsub_Em₀ (α + φ) hαφ_mem (s + α) (by linarith)
    have hb2 := hsub_Em₀ α ⟨le_rfl, hα_le_θ₀.trans hθ₀_le_β⟩ (s + α) (by linarith)
    calc |movingAvg f φ s|
      _ = |movingAvg f (α + φ) (s + α) - movingAvg f α (s + α)| := by
          rw [hsplit, add_sub_cancel_right]
      _ ≤ |movingAvg f (α + φ) (s + α)| + |movingAvg f α (s + α)| := abs_sub _ _
      _ ≤ 2 := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (1 / δ)
  set N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1))
  have hN_inv_le : 1 / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN_pos]
    have h1 : 1 / δ ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr (le_max_left N₀ 1))
    rw [div_le_iff₀ hδ_pos] at h1; linarith
  refine ⟨2 * (N : ℝ), by positivity, T₁ + 1, by linarith, fun t ht θ hθ ↦ ?_⟩
  set h : ℝ := θ / (N : ℝ)
  have hh_mem : h ∈ Set.Icc 0 δ :=
    ⟨div_nonneg hθ.1 hN_pos.le, (div_le_div_of_nonneg_right hθ.2 hN_pos.le).trans hN_inv_le⟩
  have hjk_le1 : ∀ k : ℕ, k ≤ N → (k : ℝ) * h ≤ 1 := fun k hk ↦
    calc (k : ℝ) * (θ / (N : ℝ))
      _ ≤ (N : ℝ) * (1 / (N : ℝ)) :=
          mul_le_mul (Nat.cast_le.mpr hk) (div_le_div_of_nonneg_right hθ.2 hN_pos.le)
            (div_nonneg hθ.1 hN_pos.le) hN_pos.le
      _ = 1 := mul_one_div_cancel hN_pos.ne'
  have ht0 : 0 ≤ t := by linarith
  have hsum_eq : ∀ k : ℕ, k ≤ N →
      (∫ s in (t - (k : ℝ) * h)..t, f s) =
        ∑ j ∈ Finset.range k, movingAvg f h (t - (j : ℝ) * h) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      have h1 : (k : ℝ) * h + h ≤ 1 := by
        have := hjk_le1 (k + 1) hk; push_cast at this; linarith
      have h2 := hjk_le1 k (Nat.le_of_succ_le hk)
      have hstep : t - (k : ℝ) * h - h = t - ((1 + k : ℕ) : ℝ) * h := by push_cast; ring
      have hsub_ge : 0 ≤ t - ((1 + k : ℕ) : ℝ) * h := by push_cast; linarith
      have hsub_ge' : 0 ≤ t - (k : ℝ) * h := by linarith
      rw [movingAvg_eq_of_le f (θ := h) (t := t - (k : ℝ) * h) (by linarith), hstep,
        Nat.add_comm k 1]
      have ha := intervalIntegrable_of_locallyIntegrableOn_Ici hf hsub_ge hsub_ge'
      have hb := intervalIntegrable_of_locallyIntegrableOn_Ici hf hsub_ge' ht0
      exact (intervalIntegral.integral_add_adjacent_intervals ha hb).symm.trans (add_comm _ _)
  rw [movingAvg_eq_of_le f (θ := θ) (t := t) (by linarith [hθ.2]),
    ← mul_div_cancel₀ θ hN_pos.ne', hsum_eq N le_rfl]
  calc |∑ j ∈ Finset.range N, movingAvg f h (t - (j : ℝ) * h)|
    _ ≤ ∑ j ∈ Finset.range N, |movingAvg f h (t - (j : ℝ) * h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, (2 : ℝ) := Finset.sum_le_sum fun j hj ↦
        hsmall (t - (j : ℝ) * h) (by linarith [hjk_le1 j (Finset.mem_range.mp hj).le]) h hh_mem
    _ = 2 * (N : ℝ) := by simp [mul_comm]

/-- Dominated-convergence step: if `f_θ(t) → 0` pointwise for `θ ∈ [0, 1]`, then
`∫₀¹ f_θ(t) dθ → 0` as `t → ∞`. -/
theorem tendsto_integral_movingAvg_zero_of_pointwise {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hlim : ∀ θ ∈ Set.Icc (0 : ℝ) 1, Tendsto (movingAvg f θ) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..1, movingAvg f θ t) atTop (𝓝 0) := by
  obtain ⟨K₂, _, T₂, _, hK₂⟩ := exists_uniform_bound_movingAvg_of_tendsto_zero hf hlim
  have h0 : Tendsto (fun t ↦ ∫ θ in Set.Ioc 0 1, movingAvg f θ t)
      (atTop : Filter ℝ) (𝓝 (∫ _ in Set.Ioc (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun t θ ↦ movingAvg f θ t) (f := fun _ ↦ (0 : ℝ))
      (l := (Filter.atTop : Filter ℝ)) (fun _ ↦ K₂) ?_ ?_ (integrableOn_const (hs := by simp)) ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact ((continuousOn_movingAvg_param hf ht).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Filter.eventually_ge_atTop T₂] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [Real.norm_eq_abs]; exact hK₂ t ht θ (Set.Ioc_subset_Icc_self hθ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hlim θ (Set.Ioc_subset_Icc_self hθ)
  exact (by simpa using h0 : Tendsto (fun t ↦ ∫ θ in Set.Ioc 0 1, movingAvg f θ t)
    (atTop : Filter ℝ) (𝓝 0)).congr fun t ↦ (intervalIntegral.integral_of_le zero_le_one).symm

/-- Implication `(iv) → (ii)` of Theorem 2: if `f_θ(t) → 0` for each `θ ∈ [0, 1]`, then
`y₁(t) → 0` as `t → ∞`. -/
theorem tendsto_y1_zero_of_tendsto_movingAvg_zero {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hlim : ∀ θ ∈ Set.Icc (0 : ℝ) 1, Tendsto (movingAvg f θ) atTop (𝓝 0)) :
    Tendsto (y1 f) atTop (𝓝 0) := by
  let F₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, deltaAvg f s
  have hdelta_loc := locallyIntegrableOn_deltaAvg hf
  have hF₁_cont : ContinuousOn F₁ (Set.Ici 0) := continuousOn_primitive_Ici hdelta_loc
  have hF₁_lim : Tendsto F₁ atTop (𝓝 0) :=
    (tendsto_integral_movingAvg_zero_of_pointwise hf hlim).congr'
      (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
          exact (integral_deltaAvg_eq_integral_movingAvg hf ht).symm)
  have hf₁_cont : ContinuousOn (movingAvg f 1) (Set.Ici 0) := continuousOn_movingAvg_one hf
  have hf₁_lim : Tendsto (movingAvg f 1) atTop (𝓝 0) := hlim 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨B₁, _, hB₁⟩ := bdd_of_continuousOn_Ici_of_tendsto_zero hf₁_cont hf₁_lim
  obtain ⟨B₂, _, hB₂⟩ := bdd_of_continuousOn_Ici_of_tendsto_zero hF₁_cont hF₁_lim
  have hconv1 := tendsto_halfLineConv_zero_of_bdd integrableOn_exp_neg_Ioi
    (hf₁_cont.locallyIntegrableOn measurableSet_Ici) ⟨B₁, hB₁⟩ hf₁_lim
  have hconv2 := tendsto_halfLineConv_zero_of_bdd integrableOn_exp_neg_Ioi
    (hF₁_cont.locallyIntegrableOn measurableSet_Ici) ⟨B₂, hB₂⟩ hF₁_lim
  have htot : Tendsto (fun t ↦
      (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f 1 s) + F₁ t -
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * F₁ s) atTop (𝓝 0) := by
    simpa only [add_zero, sub_zero] using (hconv1.add hF₁_lim).sub hconv2
  refine htot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact (y1_eq_conv_movingAvg_one_add_primitive_deltaAvg hf ht).symm

/-! ### 4. Theorem 2 (`thm.xxprintf`) — Equivalence of Convergence for `(x, x')`, `y₁`, and `f_θ` -/

private lemma integrableOn_fundamentalMatrix_entry {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (i j : Unit ⊕ Unit) :
    IntegrableOn (fun u : ℝ ↦ fundamentalMatrix a b u i j) (Set.Ioi 0) volume := by
  obtain ⟨K, α, _, hα, hmat⟩ := exists_exp_decay_fundamentalMatrix ha hb
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-α * u)) (Set.Ioi 0) volume :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hα).congr_fun
      (fun u _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have hcont : Continuous (fun u : ℝ ↦ fundamentalMatrix a b u i j) :=
    (continuous_apply j).comp
      ((continuous_apply i).comp (contDiff_fundamentalMatrix a b 1).continuous)
  refine (hexp.const_mul K).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs]; exact hmat u hu.le i j

private lemma abs_homCoord_le {a b K α : ℝ}
    (hmat : ∀ t ≥ 0, ∀ i j : Unit ⊕ Unit, |fundamentalMatrix a b t i j| ≤ K * Real.exp (-α * t))
    (ξ₀ ξ₁ : ℝ) (i : Unit ⊕ Unit) {t : ℝ} (ht : 0 ≤ t) :
    |fundamentalMatrix a b t i (Sum.inl ()) * ξ₀ +
      fundamentalMatrix a b t i (Sum.inr ()) * ξ₁| ≤ K * (|ξ₀| + |ξ₁|) * Real.exp (-α * t) := by
  calc |fundamentalMatrix a b t i (Sum.inl ()) * ξ₀ +
        fundamentalMatrix a b t i (Sum.inr ()) * ξ₁|
    _ ≤ |fundamentalMatrix a b t i (Sum.inl ())| * |ξ₀| +
        |fundamentalMatrix a b t i (Sum.inr ())| * |ξ₁| := by
        simpa only [abs_mul] using abs_add_le (fundamentalMatrix a b t i (Sum.inl ()) * ξ₀)
          (fundamentalMatrix a b t i (Sum.inr ()) * ξ₁)
    _ ≤ (K * Real.exp (-α * t)) * |ξ₀| + (K * Real.exp (-α * t)) * |ξ₁| := by
        gcongr
        · exact hmat t ht i (Sum.inl ())
        · exact hmat t ht i (Sum.inr ())
    _ = K * (|ξ₀| + |ξ₁|) * Real.exp (-α * t) := by ring

private lemma stateVec_coord_eq_conv_y1 {a b : ℝ} {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {ξ₀ ξ₁ : ℝ} {x v : ℝ → ℝ}
    (hx0 : x 0 = ξ₀) (hv0 : v 0 = ξ₁)
    (hX : ODE.IsLinearCaratheodorySolFrom (companionCLM a b) (forcingVec f) 0 (stateVec x v))
    {t : ℝ} (ht : 0 ≤ t) (i : Unit ⊕ Unit) :
    stateVec x v t i = forcingVec (y1 f) t i +
      (fundamentalMatrix a b t i (Sum.inl ()) * ξ₀ +
        fundamentalMatrix a b t i (Sum.inr ()) * ξ₁) +
      ∫ s in (0 : ℝ)..t,
        (fundamentalMatrix a b (t - s) i (Sum.inl ()) +
          (1 - a) * fundamentalMatrix a b (t - s) i (Sum.inr ())) * y1 f s := by
  let proj : StateSpace →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hproj : ∀ z : StateSpace, proj z = z i := fun z ↦ by
    simp [proj, EuclideanSpace.inner_single_left]
  have hvoc := congrArg proj (stateVec_eq_variationOfConstants_y1 hf hx0 hv0 hX ht)
  rw [hproj, map_add, map_add, hproj, hproj] at hvoc
  have hhom : NormedSpace.exp (t • companionCLM a b) (stateVec (fun _ ↦ ξ₀) (fun _ ↦ ξ₁) 0) i =
      fundamentalMatrix a b t i (Sum.inl ()) * ξ₀ +
        fundamentalMatrix a b t i (Sum.inr ()) * ξ₁ := by
    rw [← toEuclideanCLM_fundamentalMatrix, Matrix.toEuclideanCLM_apply_apply]
    simp [Fintype.sum_sum_type]
  have hint_ii : IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • companionCLM a b)
      ((ContinuousLinearMap.id ℝ StateSpace + companionCLM a b) (forcingVec (y1 f) s)))
      volume 0 t := by
    have h1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • companionCLM a b)) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 1)).continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)
    exact (isBoundedBilinearMap_apply.continuous.comp_continuousOn (h1.continuousOn.prodMk
      ((ContinuousLinearMap.id ℝ StateSpace + companionCLM a b).continuous.comp_continuousOn
        ((continuousOn_forcingVec (continuousOn_y1 hf)).mono
          Set.Icc_subset_Ici_self)))).intervalIntegrable_of_Icc ht
  rw [hhom, ← proj.intervalIntegral_comp_comm hint_ii] at hvoc
  rw [hvoc]; congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hproj, ← toEuclideanCLM_fundamentalMatrix, Matrix.toEuclideanCLM_apply_apply]
  simp [Fintype.sum_sum_type]; ring

private lemma tendsto_canonicalSol_and_deriv_of_tendsto_y1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hy1 : Tendsto (y1 f) atTop (𝓝 0)) (ξ₀ ξ₁ : ℝ) :
    Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0) ∧
      Tendsto (deriv (canonicalSol a b f ξ₀ ξ₁)) atTop (𝓝 0) := by
  obtain ⟨_, _, v, hv0, hv, hX⟩ := canonicalSol_isSecondOrderCaratheodorySol a b hf ξ₀ ξ₁
  obtain ⟨By1, _, hBy1⟩ := bdd_of_continuousOn_Ici_of_tendsto_zero (continuousOn_y1 hf) hy1
  obtain ⟨K, α, _, hα, hmat⟩ := exists_exp_decay_fundamentalMatrix ha hb
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(α * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
  have hmul : Tendsto (fun t : ℝ ↦ K * (|ξ₀| + |ξ₁|) * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp_lim.const_mul (K * (|ξ₀| + |ξ₁|))
  have hcoord_lim : ∀ i : Unit ⊕ Unit, Tendsto (fun t ↦ stateVec (canonicalSol a b f ξ₀ ξ₁) v t i)
      atTop (𝓝 0) := by
    intro i
    have h1 : Tendsto (fun t ↦ forcingVec (y1 f) t i) atTop (𝓝 0) := by
      cases i with
      | inl u => cases u; simp
      | inr u => cases u; simpa using hy1
    have h2 : Tendsto (fun t ↦ fundamentalMatrix a b t i (Sum.inl ()) * ξ₀ +
        fundamentalMatrix a b t i (Sum.inr ()) * ξ₁) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hmul
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs]; exact abs_homCoord_le hmat ξ₀ ξ₁ i ht
    have hkern_int : IntegrableOn (fun u ↦ fundamentalMatrix a b u i (Sum.inl ()) +
        (1 - a) * fundamentalMatrix a b u i (Sum.inr ())) (Set.Ioi 0) volume :=
      (integrableOn_fundamentalMatrix_entry ha hb i (Sum.inl ())).add
        ((integrableOn_fundamentalMatrix_entry ha hb i (Sum.inr ())).const_mul (1 - a))
    have h3 := tendsto_halfLineConv_zero_of_bdd hkern_int
      ((continuousOn_y1 hf).locallyIntegrableOn measurableSet_Ici) ⟨By1, hBy1⟩ hy1
    have htot := (h1.add h2).add h3
    rw [add_zero, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact (stateVec_coord_eq_conv_y1 hf (canonicalSol_zero a b f ξ₀ ξ₁) hv0 hX ht i).symm
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    simpa only [stateVec_apply_inr] using hcoord_lim (Sum.inr ())
  refine ⟨by simpa only [stateVec_apply_inl] using hcoord_lim (Sum.inl ()), hv_lim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (deriv_eq_of_hasDerivWithinAt_Ici hv ht).symm

private lemma tendsto_y1_of_tendsto_canonicalSol_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hx : Tendsto (canonicalSol a b f 0 0) atTop (𝓝 0))
    (hdx : Tendsto (deriv (canonicalSol a b f 0 0)) atTop (𝓝 0)) :
    Tendsto (y1 f) atTop (𝓝 0) := by
  obtain ⟨_, hx_cont, v, hv0, hv, hX⟩ := canonicalSol_isSecondOrderCaratheodorySol a b hf 0 0
  have hv_lim : Tendsto v atTop (𝓝 0) := hdx.congr'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact deriv_eq_of_hasDerivWithinAt_Ici hv ht)
  have hv_cont := (stateVec_second_coord_props hX).2.1
  obtain ⟨Bx, _, hBx⟩ := bdd_of_continuousOn_Ici_of_tendsto_zero hx_cont hx
  obtain ⟨Bv, _, hBv⟩ := bdd_of_continuousOn_Ici_of_tendsto_zero hv_cont hv_lim
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * (0 : ℝ)) atTop (𝓝 0) := by simp
  have hconv_v := tendsto_halfLineConv_zero_of_bdd integrableOn_exp_neg_Ioi
    (hv_cont.locallyIntegrableOn measurableSet_Ici) ⟨Bv, hBv⟩ hv_lim
  have hconv_x := tendsto_halfLineConv_zero_of_bdd integrableOn_exp_neg_Ioi
    (hx_cont.locallyIntegrableOn measurableSet_Ici) ⟨Bx, hBx⟩ hx
  have htot := ((hv_lim.sub hexp0).add (hconv_v.const_mul (a - 1))).add (hconv_x.const_mul b)
  simp only [sub_zero, mul_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [y1_eq_of_isSecondOrderCaratheodorySol hf hv0 hX ht, mul_zero, sub_zero]

private lemma abs_integral_sub_le_of_mem_Icc {g : ℝ → ℝ} {t θ C : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C) (hg : ∀ s ∈ Set.Ioc (t - θ) t, |g s| ≤ C) :
    |∫ s in (t - θ)..t, g s| ≤ C := by
  rw [← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - θ) (b := t) (C := C)
    fun s hs ↦ by
      rw [Set.uIoc_of_le (by linarith [hθ.1])] at hs
      rw [Real.norm_eq_abs]; exact hg s hs
  rw [abs_of_nonneg (by linarith [hθ.1])] at hle
  nlinarith [hθ.2]

/-- **Theorem 2 (`thm.xxprintf`)**: for `f ∈ L¹_loc([0, ∞); ℝ)` and `a > 0, b > 0`, the following
are equivalent:
(i) for every `(ξ₀, ξ₁) ∈ ℝ²`, `x(t; ξ₀, ξ₁) → 0` and `x'(t; ξ₀, ξ₁) → 0` as `t → ∞`;
(ii) `y₁(t) → 0` as `t → ∞`;
(iii) `sup_{θ ∈ [0, 1]} |f_θ(t)| → 0` as `t → ∞`;
(iv) `f_θ(t) → 0` as `t → ∞` for each `θ ∈ [0, 1]`. -/
theorem tfae_tendsto_canonicalSol_deriv_y1_movingAvg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    List.TFAE [
      ∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0) ∧
        Tendsto (deriv (canonicalSol a b f ξ₀ ξ₁)) atTop (𝓝 0),
      Tendsto (y1 f) atTop (𝓝 0),
      Tendsto (fun t ↦ sSup ((fun θ ↦ |movingAvg f θ t|) '' Set.Icc 0 1)) atTop (𝓝 0),
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, Tendsto (movingAvg f θ) atTop (𝓝 0)
    ] := by
  tfae_have 1 → 2 := fun h ↦ tendsto_y1_of_tendsto_canonicalSol_zero hf (h 0 0).1 (h 0 0).2
  tfae_have 2 → 3 := by
    intro hy1
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hy1 (ε / 4) (by positivity)
    refine ⟨max T 0 + 1, fun t ht ↦ ?_⟩
    have hT_le : T ≤ max T 0 := le_max_left T 0
    have h0_le : 0 ≤ max T 0 := le_max_right T 0
    have hub : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |movingAvg f θ t| ≤ 3 * (ε / 4) := fun θ hθ ↦ by
      rw [movingAvg_eq_y1_sub_add_integral hf (by linarith) hθ]
      have h1 : |y1 f t| ≤ ε / 4 := by
        simpa only [Real.dist_eq, sub_zero] using (hT t (by linarith)).le
      have h2 : |y1 f (t - θ)| ≤ ε / 4 := by
        simpa only [Real.dist_eq, sub_zero] using (hT (t - θ) (by linarith [hθ.2])).le
      have h3 := abs_integral_sub_le_of_mem_Icc (g := y1 f) (t := t) (C := ε / 4) hθ (by positivity)
        fun s hs ↦ by
          simpa only [Real.dist_eq, sub_zero] using (hT s (by linarith [hs.1, hθ.2])).le
      linarith [abs_sub_add_le (y1 f t) (y1 f (t - θ)) (∫ s in (t - θ)..t, y1 f s)]
    have hne : ((fun θ ↦ |movingAvg f θ t|) '' Set.Icc 0 1).Nonempty :=
      ⟨|movingAvg f 0 t|, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
    have hbdd : BddAbove ((fun θ ↦ |movingAvg f θ t|) '' Set.Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn
        (continuousOn_movingAvg_param hf (by linarith)).abs).bddAbove
    have hsup_nn : 0 ≤ sSup ((fun θ ↦ |movingAvg f θ t|) '' Set.Icc 0 1) :=
      le_csSup_of_le hbdd ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩ (abs_nonneg _)
    have hsup_le := csSup_le hne (by rintro _ ⟨θ, hθ, rfl⟩; exact hub θ hθ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; linarith
  tfae_have 3 → 4 := fun hsup θ hθ ↦ squeeze_zero_norm' (by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact le_csSup
      (isCompact_Icc.image_of_continuousOn (continuousOn_movingAvg_param hf ht).abs).bddAbove
      ⟨θ, hθ, rfl⟩) hsup
  tfae_have 4 → 2 := tendsto_y1_zero_of_tendsto_movingAvg_zero hf
  tfae_have 2 → 1 := tendsto_canonicalSol_and_deriv_of_tendsto_y1 ha hb hf
  tfae_finish

/-- **Theorem 2 (`thm.xxprintf`, Carathéodory solution form)**: equivalence stated across all
second-order Carathéodory solutions `x` with initial data `(ξ₀, ξ₁) ∈ ℝ²`. -/
theorem tfae_tendsto_isSecondOrderCaratheodorySol_deriv_y1_movingAvg {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    List.TFAE [
      ∀ ξ₀ ξ₁ : ℝ, ∀ x : ℝ → ℝ, IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x →
        Tendsto x atTop (𝓝 0) ∧ Tendsto (deriv x) atTop (𝓝 0),
      Tendsto (y1 f) atTop (𝓝 0),
      Tendsto (fun t ↦ sSup ((fun θ ↦ |movingAvg f θ t|) '' Set.Icc 0 1)) atTop (𝓝 0),
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, Tendsto (movingAvg f θ) atTop (𝓝 0)
    ] := by
  have hcan := tfae_tendsto_canonicalSol_deriv_y1_movingAvg ha hb hf
  have h1iff : (∀ ξ₀ ξ₁ : ℝ, ∀ x : ℝ → ℝ, IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x →
      Tendsto x atTop (𝓝 0) ∧ Tendsto (deriv x) atTop (𝓝 0)) ↔
      (∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0) ∧
        Tendsto (deriv (canonicalSol a b f ξ₀ ξ₁)) atTop (𝓝 0)) := by
    refine ⟨fun h ξ₀ ξ₁ ↦ h ξ₀ ξ₁ _ (canonicalSol_isSecondOrderCaratheodorySol a b hf ξ₀ ξ₁),
      fun h ξ₀ ξ₁ x hx ↦ ?_⟩
    have heq := eqOn_canonicalSol_of_isSecondOrderCaratheodorySol hx
    obtain ⟨hc1, hc2⟩ := h ξ₀ ξ₁
    refine ⟨hc1.congr' ?_, hc2.congr' ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq ht).symm
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ heq hs.le).deriv_eq.symm
  tfae_have 1 ↔ 2 := h1iff.trans (hcan.out 1 2)
  tfae_have 2 ↔ 3 := hcan.out 2 3
  tfae_have 3 ↔ 4 := hcan.out 3 4
  tfae_finish

/-! ### 5. Theorem 3 (`thm.xxprintfbdd`) — Equivalence of Boundedness for `(x, x')`, `y₁`, and `f_θ`
-/

private lemma bdd_canonicalSol_and_deriv_of_bdd_y1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    (hy1_bdd : ∃ B > 0, ∀ t ≥ 0, |y1 f t| ≤ B) (ξ₀ ξ₁ : ℝ) :
    ∃ B > 0, ∀ t ≥ 0,
      |canonicalSol a b f ξ₀ ξ₁ t| ≤ B ∧ |deriv (canonicalSol a b f ξ₀ ξ₁) t| ≤ B := by
  obtain ⟨By1, _, hBy1⟩ := hy1_bdd
  obtain ⟨_, _, v, hv0, hv, hX⟩ := canonicalSol_isSecondOrderCaratheodorySol a b hf ξ₀ ξ₁
  obtain ⟨K, α, _, hα, hmat⟩ := exists_exp_decay_fundamentalMatrix ha hb
  have hcoord_bdd : ∀ i : Unit ⊕ Unit, ∃ M > 0, ∀ t ≥ 0,
      |stateVec (canonicalSol a b f ξ₀ ξ₁) v t i| ≤ M := by
    intro i
    have hkern_int : IntegrableOn (fun u ↦ fundamentalMatrix a b u i (Sum.inl ()) +
        (1 - a) * fundamentalMatrix a b u i (Sum.inr ())) (Set.Ioi 0) volume :=
      (integrableOn_fundamentalMatrix_entry ha hb i (Sum.inl ())).add
        ((integrableOn_fundamentalMatrix_entry ha hb i (Sum.inr ())).const_mul (1 - a))
    obtain ⟨Mc, hMc⟩ := bdd_halfLineConv_of_bdd hkern_int
      ((continuousOn_y1 hf).locallyIntegrableOn measurableSet_Ici) ⟨By1, hBy1⟩
    refine ⟨By1 + K * (|ξ₀| + |ξ₁|) + max Mc 0 + 1, by positivity, fun t ht ↦ ?_⟩
    rw [stateVec_coord_eq_conv_y1 hf (canonicalSol_zero a b f ξ₀ ξ₁) hv0 hX ht i]
    have h1 : |forcingVec (y1 f) t i| ≤ By1 := by
      cases i with
      | inl u => cases u; simp only [forcingVec_apply_inl, abs_zero]; positivity
      | inr u => cases u; simpa using hBy1 t ht
    have h2 : |fundamentalMatrix a b t i (Sum.inl ()) * ξ₀ +
        fundamentalMatrix a b t i (Sum.inr ()) * ξ₁| ≤ K * (|ξ₀| + |ξ₁|) := by
      have hexp_le := Real.exp_le_one_iff.mpr (by nlinarith : -α * t ≤ 0)
      have hmul_le : K * (|ξ₀| + |ξ₁|) * Real.exp (-α * t) ≤ K * (|ξ₀| + |ξ₁|) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ K * (|ξ₀| + |ξ₁|))
      exact (abs_homCoord_le hmat ξ₀ ξ₁ i ht).trans hmul_le
    linarith [abs_add3_le (forcingVec (y1 f) t i)
        (fundamentalMatrix a b t i (Sum.inl ()) * ξ₀ +
          fundamentalMatrix a b t i (Sum.inr ()) * ξ₁)
        (∫ s in (0 : ℝ)..t, (fundamentalMatrix a b (t - s) i (Sum.inl ()) +
          (1 - a) * fundamentalMatrix a b (t - s) i (Sum.inr ())) * y1 f s),
      (hMc t ht).trans (le_max_left Mc 0)]
  obtain ⟨Mx, hMx_pos, hMx⟩ := hcoord_bdd (Sum.inl ())
  obtain ⟨Mv, _, hMv⟩ := hcoord_bdd (Sum.inr ())
  refine ⟨max Mx (max Mv |deriv (canonicalSol a b f ξ₀ ξ₁) 0|),
    lt_of_lt_of_le hMx_pos (le_max_left _ _), fun t ht ↦ ⟨(hMx t ht).trans (le_max_left _ _), ?_⟩⟩
  rcases ht.eq_or_lt with rfl | hpos
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [deriv_eq_of_hasDerivWithinAt_Ici hv hpos]
    exact ((hMv t ht).trans (le_max_left _ _)).trans (le_max_right _ _)

/-- **Theorem 3 (`thm.xxprintfbdd`)**: for `f ∈ L¹_loc([0, ∞); ℝ)` and `a > 0, b > 0`, the following
are equivalent:
(i) for every `(ξ₀, ξ₁) ∈ ℝ²`, `x(·; ξ₀, ξ₁)` and `x'(·; ξ₀, ξ₁)` are bounded on `[0, ∞)`;
(ii) `y₁` is bounded on `[0, ∞)`;
(iii) `f_θ(t)` is uniformly bounded for `(t, θ) ∈ [0, ∞) × [0, 1]`. -/
theorem tfae_bdd_canonicalSol_deriv_y1_movingAvg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    List.TFAE [
      ∀ ξ₀ ξ₁ : ℝ, ∃ B > 0, ∀ t ≥ 0,
        |canonicalSol a b f ξ₀ ξ₁ t| ≤ B ∧ |deriv (canonicalSol a b f ξ₀ ξ₁) t| ≤ B,
      ∃ B > 0, ∀ t ≥ 0, |y1 f t| ≤ B,
      ∃ B' > 0, ∀ t ≥ 0, ∀ θ ∈ Set.Icc (0 : ℝ) 1, |movingAvg f θ t| ≤ B'
    ] := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨B, hB_pos, hB⟩ := h 0 0
    obtain ⟨_, hx_cont, v, hv0, hv, hX⟩ := canonicalSol_isSecondOrderCaratheodorySol a b hf 0 0
    have hv_cont := (stateVec_second_coord_props hX).2.1
    have hv_bdd : ∀ t ≥ 0, |v t| ≤ B := fun t ht ↦ by
      rcases ht.eq_or_lt with rfl | hpos
      · rw [hv0, abs_zero]; exact hB_pos.le
      · rw [← deriv_eq_of_hasDerivWithinAt_Ici hv hpos]; exact (hB t ht).2
    obtain ⟨Mv, hMv⟩ := bdd_halfLineConv_of_bdd integrableOn_exp_neg_Ioi
      (hv_cont.locallyIntegrableOn measurableSet_Ici) ⟨B, hv_bdd⟩
    obtain ⟨Mx, hMx⟩ := bdd_halfLineConv_of_bdd integrableOn_exp_neg_Ioi
      (hx_cont.locallyIntegrableOn measurableSet_Ici) ⟨B, fun t ht ↦ (hB t ht).1⟩
    refine ⟨B + |a - 1| * max Mv 0 + |b| * max Mx 0 + 1, by positivity, fun t ht ↦ ?_⟩
    rw [y1_eq_of_isSecondOrderCaratheodorySol hf hv0 hX ht, mul_zero, sub_zero]
    have htri := abs_add3_le (v t) ((a - 1) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * v s)
      (b * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * canonicalSol a b f 0 0 s)
    rw [abs_mul, abs_mul] at htri
    have := hv_bdd t ht
    have := (hMv t ht).trans (le_max_left Mv 0)
    have := (hMx t ht).trans (le_max_left Mx 0)
    nlinarith [abs_nonneg (a - 1), abs_nonneg b]
  tfae_have 2 → 3 := by
    rintro ⟨B, hB_pos, hB⟩
    have hf_int1 := integrableOn_Ioc_of_locallyIntegrableOn_Ici hf 1
    set I₁ : ℝ := ∫ s in Set.Ioc 0 1, |f s|
    have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
    refine ⟨max (3 * B) (I₁ + 1), by positivity, fun t ht θ hθ ↦ ?_⟩
    rcases le_total 1 t with ht1 | ht1
    · rw [movingAvg_eq_y1_sub_add_integral hf ht1 hθ]
      have h3 := abs_integral_sub_le_of_mem_Icc (t := t) hθ hB_pos.le
        fun s hs ↦ hB s (by linarith [hs.1, hθ.2])
      linarith [abs_sub_add_le (y1 f t) (y1 f (t - θ)) (∫ s in (t - θ)..t, y1 f s),
        hB t ht, hB (t - θ) (by linarith [hθ.2]), le_max_left (3 * B) (I₁ + 1)]
    · rw [movingAvg_def, intervalIntegral.integral_of_le (max_le (by linarith [hθ.1]) ht)]
      have hmono : |∫ s in Set.Ioc (max (t - θ) 0) t, f s| ≤ I₁ := by
        calc |∫ s in Set.Ioc (max (t - θ) 0) t, f s|
          _ ≤ ∫ s in Set.Ioc (max (t - θ) 0) t, |f s| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
          _ ≤ I₁ := setIntegral_mono_set hf_int1.abs
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Set.Ioc_subset_Ioc (le_max_right _ _) ht1).eventuallySubset
      linarith [le_max_right (3 * B) (I₁ + 1)]
  tfae_have 3 → 2 := by
    rintro ⟨B', _, hB'⟩
    let F₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, deltaAvg f s
    have hF₁_bdd : ∀ t ≥ 0, |F₁ t| ≤ B' := fun t ht ↦ by
      change |∫ s in (0 : ℝ)..t, deltaAvg f s| ≤ B'
      rw [integral_deltaAvg_eq_integral_movingAvg hf ht,
        intervalIntegral.integral_of_le zero_le_one]
      have hint_abs : IntegrableOn (fun θ ↦ |movingAvg f θ t|) (Set.Ioc 0 1) volume :=
        ((((continuousOn_movingAvg_param hf ht).abs).locallyIntegrableOn
          measurableSet_Icc).integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      calc |∫ θ in Set.Ioc 0 1, movingAvg f θ t|
        _ ≤ ∫ θ in Set.Ioc 0 1, |movingAvg f θ t| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (movingAvg f · t)
        _ ≤ ∫ _θ in Set.Ioc (0 : ℝ) 1, B' :=
            setIntegral_mono_on hint_abs (integrableOn_const (hs := by simp)) measurableSet_Ioc
              fun θ hθ ↦ hB' t ht θ (Set.Ioc_subset_Icc_self hθ)
        _ = B' := by simp [Measure.real]
    obtain ⟨M1, hM1⟩ := bdd_halfLineConv_of_bdd integrableOn_exp_neg_Ioi
      ((continuousOn_movingAvg_one hf).locallyIntegrableOn measurableSet_Ici)
      ⟨B', fun t ht ↦ hB' t ht 1 (right_mem_Icc.mpr zero_le_one)⟩
    obtain ⟨M2, hM2⟩ := bdd_halfLineConv_of_bdd integrableOn_exp_neg_Ioi
      ((continuousOn_primitive_Ici (locallyIntegrableOn_deltaAvg hf)).locallyIntegrableOn
        measurableSet_Ici) ⟨B', hF₁_bdd⟩
    refine ⟨max M1 0 + B' + max M2 0 + 1, by positivity, fun t ht ↦ ?_⟩
    rw [y1_eq_conv_movingAvg_one_add_primitive_deltaAvg hf ht]
    linarith [abs_add_sub_le (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f 1 s) (F₁ t)
        (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * F₁ s),
      (hM1 t ht).trans (le_max_left M1 0), hF₁_bdd t ht, (hM2 t ht).trans (le_max_left M2 0)]
  tfae_have 2 → 1 := bdd_canonicalSol_and_deriv_of_bdd_y1 ha hb hf
  tfae_finish

/-! ### 6. Theorem 4 (`thm.xf`) and Boundedness Equivalence for `(x, x', x'')` and `f` -/

/-- Pointwise second-order ODE `x''(t) = f(t) - a x'(t) - b x(t)` for `t > 0` when `f` is
continuous on `[0, ∞)`. -/
theorem second_deriv_canonicalSol_eq_of_continuousOn (a b : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (ξ₀ ξ₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (canonicalSol a b f ξ₀ ξ₁)) t =
      f t - a * deriv (canonicalSol a b f ξ₀ ξ₁) t - b * canonicalSol a b f ξ₀ ξ₁ t := by
  obtain ⟨_, hx_cont, v, _, hv, hX⟩ :=
    canonicalSol_isSecondOrderCaratheodorySol a b (hf.locallyIntegrableOn measurableSet_Ici) ξ₀ ξ₁
  obtain ⟨_, hv_cont, hv_int⟩ := stateVec_second_coord_props hX
  let rhs : ℝ → ℝ := fun s ↦ -b * canonicalSol a b f ξ₀ ξ₁ s - a * v s + f s
  have hrhs_cont : ContinuousOn rhs (Set.Ici 0) :=
    ((continuousOn_const.mul hx_cont).sub (continuousOn_const.mul hv_cont)).add hf
  let rhsExt : ℝ → ℝ := fun s ↦ if 0 ≤ s then rhs s else rhs 0
  have hrhsExt_cont : Continuous rhsExt :=
    continuous_if_le continuous_const continuous_id hrhs_cont continuousOn_const
      fun _ h ↦ by simp [← h]
  have hda : HasDerivAt v (rhs t) t := by
    have hda_int := intervalIntegral.integral_hasDerivAt_right
      (hrhsExt_cont.intervalIntegrable 0 t)
      (hrhsExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hrhsExt_cont.continuousAt
    dsimp only [rhsExt] at hda_int
    rw [ite_eq_left_iff.mpr fun h ↦ (h ht.le).elim] at hda_int
    have hcongr : v =ᶠ[𝓝 t] fun r ↦ v 0 + ∫ s in (0 : ℝ)..r, rhsExt s := by
      refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun r hr ↦ ?_
      rw [hv_int r hr.le]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.le] at hs
      exact (ite_eq_left_iff.mpr fun h ↦ (h hs.1).elim).symm
    exact (hda_int.const_add (v 0)).congr_of_eventuallyEq hcongr
  have hev : deriv (canonicalSol a b f ξ₀ ξ₁) =ᶠ[𝓝 t] v :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ deriv_eq_of_hasDerivWithinAt_Ici hv hs
  rw [hev.deriv_eq, hda.deriv, deriv_eq_of_hasDerivWithinAt_Ici hv ht]
  dsimp only [rhs]; ring

/-- **Theorem 4 (`thm.xf`)**: for `f ∈ C([0, ∞); ℝ)` and `a > 0, b > 0`, `x(t; ξ₀, ξ₁)`,
`x'(t; ξ₀, ξ₁)`, and `x''(t; ξ₀, ξ₁)` tend to `0` as `t → ∞` for every `(ξ₀, ξ₁) ∈ ℝ²` if and
only if `f(t) → 0` as `t → ∞`. -/
theorem tendsto_canonicalSol_deriv_second_deriv_iff_tendsto_forcing {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    (∀ ξ₀ ξ₁ : ℝ,
      Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0) ∧
      Tendsto (deriv (canonicalSol a b f ξ₀ ξ₁)) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv (canonicalSol a b f ξ₀ ξ₁))) atTop (𝓝 0)) ↔
    Tendsto f atTop (𝓝 0) := by
  have hf_loc : LocallyIntegrableOn f (Set.Ici 0) volume := hf.locallyIntegrableOn measurableSet_Ici
  constructor
  · intro h
    obtain ⟨hx0, hx1, hx2⟩ := h 0 0
    have htot := (hx2.add (hx1.const_mul a)).add (hx0.const_mul b)
    simp only [mul_zero, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [second_deriv_canonicalSol_eq_of_continuousOn a b hf 0 0 ht]; ring
  · intro hf_lim ξ₀ ξ₁
    obtain ⟨Bf, _, hBf⟩ := bdd_of_continuousOn_Ici_of_tendsto_zero hf hf_lim
    have hy1_lim : Tendsto (y1 f) atTop (𝓝 0) :=
      (tendsto_halfLineConv_zero_of_bdd integrableOn_exp_neg_Ioi hf_loc ⟨Bf, hBf⟩ hf_lim).congr
        fun t ↦ (y1_def f t).symm
    have htfae : List.TFAE [
        ∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0) ∧
          Tendsto (deriv (canonicalSol a b f ξ₀ ξ₁)) atTop (𝓝 0),
        Tendsto (y1 f) atTop (𝓝 0),
        Tendsto (fun t ↦ sSup ((fun θ ↦ |movingAvg f θ t|) '' Set.Icc 0 1)) atTop (𝓝 0),
        ∀ θ ∈ Set.Icc (0 : ℝ) 1, Tendsto (movingAvg f θ) atTop (𝓝 0)
      ] := tfae_tendsto_canonicalSol_deriv_y1_movingAvg ha hb hf_loc
    have h21 : Tendsto (y1 f) atTop (𝓝 0) ↔
        ∀ ξ₀ ξ₁ : ℝ, Tendsto (canonicalSol a b f ξ₀ ξ₁) atTop (𝓝 0) ∧
          Tendsto (deriv (canonicalSol a b f ξ₀ ξ₁)) atTop (𝓝 0) := htfae.out 2 1
    obtain ⟨hx0, hx1⟩ := h21.mp hy1_lim ξ₀ ξ₁
    refine ⟨hx0, hx1, ?_⟩
    have htot := (hf_lim.sub (hx1.const_mul a)).sub (hx0.const_mul b)
    simp only [mul_zero, sub_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (second_deriv_canonicalSol_eq_of_continuousOn a b hf ξ₀ ξ₁ ht).symm

/-- **Boundedness counterpart of Theorem 4**: for `f ∈ C([0, ∞); ℝ)` and `a > 0, b > 0`,
`x(·; ξ₀, ξ₁)`, `x'(·; ξ₀, ξ₁)`, and `x''(·; ξ₀, ξ₁)` are bounded on `[0, ∞)` for every
`(ξ₀, ξ₁) ∈ ℝ²` if and only if `f` is bounded on `[0, ∞)`. -/
theorem bdd_canonicalSol_deriv_second_deriv_iff_bdd_forcing {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    (∀ ξ₀ ξ₁ : ℝ, ∃ B > 0, ∀ t ≥ 0,
      |canonicalSol a b f ξ₀ ξ₁ t| ≤ B ∧
      |deriv (canonicalSol a b f ξ₀ ξ₁) t| ≤ B ∧
      |deriv (deriv (canonicalSol a b f ξ₀ ξ₁)) t| ≤ B) ↔
    ∃ B > 0, ∀ t ≥ 0, |f t| ≤ B := by
  have hf_loc : LocallyIntegrableOn f (Set.Ici 0) volume := hf.locallyIntegrableOn measurableSet_Ici
  constructor
  · intro h
    obtain ⟨B, hB_pos, hB⟩ := h 0 0
    refine ⟨(1 + |a| + |b|) * B + |f 0| + 1, by positivity, fun t ht ↦ ?_⟩
    rcases ht.eq_or_lt with rfl | hpos
    · linarith [abs_nonneg (f 0), mul_nonneg (by positivity : 0 ≤ 1 + |a| + |b|) hB_pos.le]
    · have hf_eq : f t = deriv (deriv (canonicalSol a b f 0 0)) t +
          a * deriv (canonicalSol a b f 0 0) t + b * canonicalSol a b f 0 0 t := by
        rw [second_deriv_canonicalSol_eq_of_continuousOn a b hf 0 0 hpos]; ring
      rw [hf_eq]
      obtain ⟨h0, h1, h2⟩ := hB t ht
      have htri := abs_add3_le (deriv (deriv (canonicalSol a b f 0 0)) t)
        (a * deriv (canonicalSol a b f 0 0) t) (b * canonicalSol a b f 0 0 t)
      rw [abs_mul, abs_mul] at htri
      have : |a| * |deriv (canonicalSol a b f 0 0) t| ≤ |a| * B := by gcongr
      have : |b| * |canonicalSol a b f 0 0 t| ≤ |b| * B := by gcongr
      linarith [abs_nonneg (f 0)]
  · rintro ⟨Bf, _, hBf⟩ ξ₀ ξ₁
    obtain ⟨My, hMy⟩ := bdd_halfLineConv_of_bdd integrableOn_exp_neg_Ioi hf_loc ⟨Bf, hBf⟩
    have hy1_bdd : ∃ B > 0, ∀ t ≥ 0, |y1 f t| ≤ B :=
      ⟨max My 0 + 1, by positivity, fun t ht ↦ by
        rw [y1_def]; exact (hMy t ht).trans ((le_max_left My 0).trans (by linarith))⟩
    have htfae : List.TFAE [
        ∀ ξ₀ ξ₁ : ℝ, ∃ B > 0, ∀ t ≥ 0,
          |canonicalSol a b f ξ₀ ξ₁ t| ≤ B ∧ |deriv (canonicalSol a b f ξ₀ ξ₁) t| ≤ B,
        ∃ B > 0, ∀ t ≥ 0, |y1 f t| ≤ B,
        ∃ B' > 0, ∀ t ≥ 0, ∀ θ ∈ Set.Icc (0 : ℝ) 1, |movingAvg f θ t| ≤ B'
      ] := tfae_bdd_canonicalSol_deriv_y1_movingAvg ha hb hf_loc
    have h21 : (∃ B > 0, ∀ t ≥ 0, |y1 f t| ≤ B) ↔
        ∀ ξ₀ ξ₁ : ℝ, ∃ B > 0, ∀ t ≥ 0,
          |canonicalSol a b f ξ₀ ξ₁ t| ≤ B ∧ |deriv (canonicalSol a b f ξ₀ ξ₁) t| ≤ B :=
      htfae.out 2 1
    obtain ⟨B₁, hB₁_pos, hB₁⟩ := h21.mp hy1_bdd ξ₀ ξ₁
    set B₂ : ℝ := max B₁ (Bf + (|a| + |b|) * B₁ + |deriv (deriv (canonicalSol a b f ξ₀ ξ₁)) 0|)
    refine ⟨B₂, lt_of_lt_of_le hB₁_pos (le_max_left _ _), fun t ht ↦
      ⟨(hB₁ t ht).1.trans (le_max_left _ _), (hB₁ t ht).2.trans (le_max_left _ _), ?_⟩⟩
    rcases ht.eq_or_lt with rfl | hpos
    · exact (le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)
    · rw [second_deriv_canonicalSol_eq_of_continuousOn a b hf ξ₀ ξ₁ hpos]
      obtain ⟨h0, h1⟩ := hB₁ t ht
      have htri := abs_sub3_le (f t) (a * deriv (canonicalSol a b f ξ₀ ξ₁) t)
        (b * canonicalSol a b f ξ₀ ξ₁ t)
      rw [abs_mul, abs_mul] at htri
      have : |a| * |deriv (canonicalSol a b f ξ₀ ξ₁) t| ≤ |a| * B₁ := by gcongr
      have : |b| * |canonicalSol a b f ξ₀ ξ₁ t| ≤ |b| * B₁ := by gcongr
      have := hBf t ht
      have := abs_nonneg (deriv (deriv (canonicalSol a b f ξ₀ ξ₁)) 0)
      linarith [le_max_right B₁
        (Bf + (|a| + |b|) * B₁ + |deriv (deriv (canonicalSol a b f ξ₀ ξ₁)) 0|)]

end Papers.arxiv_2603_25545

end
