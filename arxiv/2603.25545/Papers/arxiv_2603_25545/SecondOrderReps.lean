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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Second-Order Convolution and Averaging Representations (`arXiv:2603.25545`)

This module formalizes Section 3 and Section 4 of Appleby and Pal (`arXiv:2603.25545`) under
standard Lean axioms:
* **Theorem 6** (`zeroInitSol_eq_y2_add_conv`, `y2_eq_zeroInitSol_add_conv`): bidirectional
  Volterra convolution representations relating $x_0 = k * f$ and $y_2$ via the $L^1(0,\infty)$
  kernel $\phi(s) = (a - 2)e^{-s} + (b - a + 1)s e^{-s}$ (`integrableOn_phiKernel`).
* **Theorem 7** (`iteratedAvg_eq_y2`) and **Equation `(eq.Frepx)`**
  (`iteratedAvg_eq_of_isSecondOrderCaratheodorySol`): exact identities expressing
  $F_{(\theta_1, \theta_2)}(t)$ for $t \ge 2$ in terms of $y_2$ and any Carathéodory solution $x$.
* **Theorem 9** (`conv_eq_iteratedAvg_of_contDiffOn`) and the intermediate $C^1$ representation
  (`conv_eq_movingAvg_of_contDiffOn`): expressing $(k * f)(t)$ purely in terms of $f_\theta$ and
  $F_{(\phi, \theta)}$.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ENNReal ContDiff

namespace Papers.arxiv_2603_25545

/-! ### 1. Integration-by-Parts Helpers and Theorem 6 (`thm.x0y2y2x0`) -/

/-- Auxiliary kernel `φ(s) = (a - 2) e^{-s} + (b - a + 1) s e^{-s}` relating `x₀` and `y₂`. -/
@[expose] noncomputable def phiKernel (a b s : ℝ) : ℝ :=
  (a - 2) * Real.exp (-s) + (b - a + 1) * s * Real.exp (-s)

/-- Definitional unfolding of `phiKernel`. -/
theorem phiKernel_def (a b s : ℝ) :
    phiKernel a b s = (a - 2) * Real.exp (-s) + (b - a + 1) * s * Real.exp (-s) := rfl

@[simp] theorem phiKernel_zero (a b : ℝ) : phiKernel a b 0 = a - 2 := by
  simp [phiKernel_def]

/-- `phiKernel a b` belongs to `L¹(0, ∞)` for all `a, b ∈ ℝ`. -/
theorem integrableOn_phiKernel (a b : ℝ) :
    IntegrableOn (phiKernel a b) (Set.Ioi 0) volume := by
  have h0 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) volume :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one).congr_fun
      (fun s _ ↦ by simp) measurableSet_Ioi
  have h1 : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s)) (Set.Ioi 0) volume :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one).congr_fun
      (fun s _ ↦ by simp) measurableSet_Ioi
  have hcomb : IntegrableOn
      (fun s : ℝ ↦ (a - 2) * Real.exp (-s) + (b - a + 1) * (s * Real.exp (-s)))
      (Set.Ioi 0) volume :=
    (h0.const_mul (a - 2)).add (h1.const_mul (b - a + 1))
  refine hcomb.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  rw [phiKernel_def]; ring

private lemma kernelK_two_one_eq_on_Ici :
    Set.EqOn (kernelK 2 1) (fun s ↦ s * Real.exp (-s)) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun r ↦ r * Real.exp (-r)
  let v : ℝ → ℝ := fun r ↦ (1 - r) * Real.exp (-r)
  have hg_cont : Continuous g := continuous_id.mul (Real.continuous_exp.comp continuous_neg)
  have hv_cont : Continuous v :=
    (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp continuous_neg)
  have hgv : ∀ r : ℝ, HasDerivAt g (v r) r := fun r ↦
    ((hasDerivAt_id r).mul (hasDerivAt_id r).neg.exp).congr_deriv (by simp [v]; ring)
  have hvd : ∀ r : ℝ, HasDerivAt v (-1 * g r - 2 * v r) r := fun r ↦
    (((hasDerivAt_id r).const_sub 1).mul (hasDerivAt_id r).neg.exp).congr_deriv
      (by simp [g, v]; ring)
  have hsol_ode : ODE.IsLinearCaratheodorySolFrom (companionCLM 2 1) (forcingVec 0) 0
      (stateVec g v) := by
    have heq : stateVec g v = fun r ↦
        g r • EuclideanSpace.single (Sum.inl ()) (1 : ℝ) +
          v r • EuclideanSpace.single (Sum.inr ()) (1 : ℝ) :=
      funext fun r ↦ by ext i; cases i <;> simp [stateVec_def, EuclideanSpace.single]
    have hZ_cont : Continuous (stateVec g v) := by
      rw [heq]; exact (hg_cont.smul continuous_const).add (hv_cont.smul continuous_const)
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    have hf0 : forcingVec 0 = fun _ ↦ (0 : StateSpace) :=
      funext fun _ ↦ by ext i; cases i <;> rfl
    refine ⟨hZ_cont.continuousOn, fun T _ ↦ ⟨hf0 ▸ intervalIntegrable_const, fun t ht ↦ ?_⟩⟩
    have hrhs_cont : Continuous
        (fun r : ℝ ↦ companionCLM 2 1 (stateVec g v r) + forcingVec 0 r) := by
      rw [hf0]; exact ((companionCLM 2 1).continuous.comp hZ_cont).add continuous_const
    have hZ_deriv : ∀ r ∈ Set.Ioo 0 t,
        HasDerivAt (stateVec g v) (companionCLM 2 1 (stateVec g v r) + forcingVec 0 r) r := by
      intro r _; rw [heq]
      refine (((hgv r).smul_const (EuclideanSpace.single (Sum.inl ()) (1 : ℝ))).add
        ((hvd r).smul_const (EuclideanSpace.single (Sum.inr ()) (1 : ℝ)))).congr_deriv ?_
      ext i; cases i with
      | inl u => cases u; simp [companionCLM_apply_inl, forcingVec_apply_inl, EuclideanSpace.single]
      | inr u =>
        cases u; simp [companionCLM_apply_inr, forcingVec_apply_inr, EuclideanSpace.single]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hZ_cont.continuousOn
      hZ_deriv (hrhs_cont.intervalIntegrable 0 t)
    exact eq_add_of_sub_eq' hftc.symm
  have hg_sol : IsSecondOrderCaratheodorySol 2 1 0 0 1 g :=
    ⟨by simp [g], hg_cont.continuousOn, v, by simp [v],
      fun r _ ↦ (hgv r).hasDerivWithinAt, hsol_ode⟩
  have huniq := eqOn_canonicalSol_of_isSecondOrderCaratheodorySol hg_sol
  intro s hs
  have h := huniq hs
  rw [canonicalSol_def, homSol_def, zeroInitSol_def] at h
  simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, add_zero, mul_one,
    zero_add] at h
  exact h.symm

/-- `y₂ f t` coincides with `zeroInitSol 2 1 f t` for all `t ≥ 0`. -/
theorem y2_eq_zeroInitSol (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    y2 f t = zeroInitSol 2 1 f t := by
  rw [y2_def, zeroInitSol_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  rw [kernelK_two_one_eq_on_Ici (sub_nonneg.mpr hs.2)]

/-- `y₂ f` is a second-order Carathéodory solution of `y₂'' + 2 y₂' + y₂ = f` with zero initial
data. -/
theorem y2_isSecondOrderCaratheodorySol {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) :
    IsSecondOrderCaratheodorySol 2 1 f 0 0 (y2 f) := by
  obtain ⟨_, _, v, hv0, hxv, hsol⟩ := zeroInitSol_isSecondOrderCaratheodorySol 2 1 hf
  have heq : Set.EqOn (y2 f) (zeroInitSol 2 1 f) (Set.Ici 0) :=
    fun t ht ↦ y2_eq_zeroInitSol f ht
  have hvec : Set.EqOn (stateVec (y2 f) v) (stateVec (zeroInitSol 2 1 f) v) (Set.Ici 0) := by
    intro t ht
    ext i
    cases i with
    | inl u => cases u; exact heq ht
    | inr u => cases u; rfl
  refine ⟨y2_zero f, ?_, v, hv0, ?_, ?_⟩
  · have h0_cont : ContinuousOn (zeroInitSol 2 1 f) (Set.Ici 0) :=
      (zeroInitSol_isSecondOrderCaratheodorySol 2 1 hf).2.1
    exact h0_cont.congr heq
  · intro t ht
    exact (hxv t ht).congr heq (heq ht)
  · rw [ODE.isLinearCaratheodorySolFrom_iff] at hsol ⊢
    refine ⟨hsol.1.congr hvec, fun T hT ↦ ⟨(hsol.2 T hT).1, fun t ht ↦ ?_⟩⟩
    rw [hvec ht.1, hvec le_rfl, (hsol.2 T hT).2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [hvec hs.1]

private lemma ibp_of_hasDerivAt_Ioo_of_eq_add_integral {u u' w w' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ContinuousOn u (Set.Icc 0 t)) (hu' : ContinuousOn u' (Set.Icc 0 t))
    (huu' : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (u' s) s)
    (hw'_int : IntegrableOn w' (Set.Icc 0 t) volume)
    (hw : ∀ r ∈ Set.Icc 0 t, w r = w 0 + ∫ τ in (0 : ℝ)..r, w' τ) :
    ∫ s in (0 : ℝ)..t, u s * w' s = u t * w t - u 0 * w 0 - ∫ s in (0 : ℝ)..t, u' s * w s := by
  have hu'_int : IntegrableOn u' (Set.Icc 0 t) volume :=
    (hu'.locallyIntegrableOn measurableSet_Icc).integrableOn_isCompact isCompact_Icc
  have hu'_ii : IntervalIntegrable u' volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hu'_int
  have hu_eq : ∀ r ∈ Set.Icc 0 t, u r = u 0 + ∫ τ in (0 : ℝ)..r, u' τ := by
    intro r hr
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hu.mono (Set.Icc_subset_Icc_right hr.2))
      (fun s hs ↦ huu' s ⟨hs.1, lt_of_lt_of_le hs.2 hr.2⟩)
      (hu'_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr.1 hr.2)))
    linarith
  have hu_ac : AbsolutelyContinuousOnInterval u 0 t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
      hu'_int).mpr hu_eq).1
  obtain ⟨hw_ac, hw_ae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
      hw'_int).mpr hw
  have hu_ae : ∀ᵐ s, s ∈ Set.uIoc 0 t → HasDerivAt u (u' s) s := by
    have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hst hs
    rw [Set.uIoc_of_le ht] at hs
    exact huu' s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
  have hw_ae' : ∀ᵐ s, s ∈ Set.uIoc 0 t → HasDerivAt w (w' s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw_ae] with s hs hmem
    rw [Set.uIoc_of_le ht] at hmem
    exact hs ⟨hmem.1.le, hmem.2⟩
  exact hu_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hw_ac hu_ae hw_ae'

private lemma caratheodorySol_coords {c₁ c₂ : ℝ} {f x v : ℝ → ℝ}
    (hsol : ODE.IsLinearCaratheodorySolFrom (companionCLM c₁ c₂) (forcingVec f) 0 (stateVec x v)) :
    ContinuousOn v (Set.Ici 0) ∧
      (∀ r ≥ 0, x r = x 0 + ∫ τ in (0 : ℝ)..r, v τ) ∧
      (∀ r ≥ 0, v r = v 0 + ∫ τ in (0 : ℝ)..r, (-c₂ * x τ - c₁ * v τ + f τ)) ∧
      (∀ t ≥ 0, IntegrableOn f (Set.Icc 0 t) volume) := by
  let proj1 : StateSpace →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (Sum.inl ()) (1 : ℝ))
  let proj2 : StateSpace →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (Sum.inr ()) (1 : ℝ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (proj2.continuous.comp_continuousOn hsol.continuousOn).congr fun r _ ↦ ?_
    simp [proj2, EuclideanSpace.inner_single_left, stateVec_apply_inr]
  · intro r hr
    have h1 := congrArg proj1 (hsol.eq_add_intervalIntegral hr)
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) proj1
      (hsol.intervalIntegrable_rhs hr)
    rw [map_add, ← hcomm] at h1
    simpa only [proj1, EuclideanSpace.inner_single_left, innerSL_apply_apply,
      RCLike.conj_to_real, one_mul, stateVec_apply_inl, stateVec_apply_inr, map_add,
      companionCLM_apply_inl, forcingVec_apply_inl, add_zero] using h1
  · intro r hr
    have h2 := congrArg proj2 (hsol.eq_add_intervalIntegral hr)
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) proj2
      (hsol.intervalIntegrable_rhs hr)
    rw [map_add, ← hcomm] at h2
    simpa only [proj2, EuclideanSpace.inner_single_left, innerSL_apply_apply,
      RCLike.conj_to_real, one_mul, stateVec_apply_inl, stateVec_apply_inr, map_add,
      companionCLM_apply_inr, forcingVec_apply_inr] using h2
  · intro t ht
    have h2 : IntegrableOn (fun τ ↦ proj2 (forcingVec f τ)) (Set.Icc 0 t) volume :=
      proj2.integrable_comp
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hsol.intervalIntegrable ht))
    refine h2.congr_fun (fun τ _ ↦ ?_) measurableSet_Icc
    simp [proj2, EuclideanSpace.inner_single_left, forcingVec_apply_inr]

private lemma second_order_kernel_ibp {c₁ c₂ : ℝ} {f x K K' K'' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hx : IsSecondOrderCaratheodorySol c₁ c₂ f 0 0 x)
    (hK : ContinuousOn K (Set.Icc 0 t)) (hK' : ContinuousOn K' (Set.Icc 0 t))
    (hK'' : ContinuousOn K'' (Set.Icc 0 t))
    (hKK' : ∀ r ∈ Set.Ioo 0 t, HasDerivAt K (K' r) r)
    (hK'K'' : ∀ r ∈ Set.Ioo 0 t, HasDerivAt K' (K'' r) r)
    (hK0 : K 0 = 0) (hK'0 : K' 0 = 1) :
    ∫ s in (0 : ℝ)..t, K (t - s) * f s =
      x t + ∫ s in (0 : ℝ)..t, (K'' (t - s) + c₁ * K' (t - s) + c₂ * K (t - s)) * x s := by
  obtain ⟨hx0, hx_cont, v, hv0, _, hsol⟩ := hx
  obtain ⟨hv_cont_Ici, hx_eq_Ici, hv_eq_Ici, hf_int_Icc⟩ := caratheodorySol_coords hsol
  have hx_Icc : ContinuousOn x (Set.Icc 0 t) := hx_cont.mono Set.Icc_subset_Ici_self
  have hv_cont : ContinuousOn v (Set.Icc 0 t) := hv_cont_Ici.mono Set.Icc_subset_Ici_self
  have hmap : MapsTo (fun s ↦ t - s) (Set.Icc 0 t) (Set.Icc 0 t) :=
    fun _ hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  have hx_eq : ∀ r ∈ Set.Icc 0 t, x r = x 0 + ∫ τ in (0 : ℝ)..r, v τ :=
    fun r hr ↦ hx_eq_Ici r hr.1
  have hv_eq : ∀ r ∈ Set.Icc 0 t,
      v r = v 0 + ∫ τ in (0 : ℝ)..r, (-c₂ * x τ - c₁ * v τ + f τ) :=
    fun r hr ↦ hv_eq_Ici r hr.1
  have hf_int : IntegrableOn f (Set.Icc 0 t) volume := hf_int_Icc t ht
  have hx_int : IntegrableOn x (Set.Icc 0 t) volume :=
    (hx_Icc.locallyIntegrableOn measurableSet_Icc).integrableOn_isCompact isCompact_Icc
  have hv_int : IntegrableOn v (Set.Icc 0 t) volume :=
    (hv_cont.locallyIntegrableOn measurableSet_Icc).integrableOn_isCompact isCompact_Icc
  have hrhs_int : IntegrableOn (fun τ ↦ -c₂ * x τ - c₁ * v τ + f τ) (Set.Icc 0 t) volume :=
    ((hx_int.const_mul (-c₂)).sub (hv_int.const_mul c₁)).add hf_int
  have hK_comp : ContinuousOn (fun s ↦ K (t - s)) (Set.Icc 0 t) :=
    hK.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hK'_comp : ContinuousOn (fun s ↦ K' (t - s)) (Set.Icc 0 t) :=
    hK'.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hK''_comp : ContinuousOn (fun s ↦ K'' (t - s)) (Set.Icc 0 t) :=
    hK''.comp (continuous_const.sub continuous_id).continuousOn hmap
  have h1 := ibp_of_hasDerivAt_Ioo_of_eq_add_integral ht hK_comp
    (fun s hs ↦ (hK'_comp s hs).neg)
    (fun s hs ↦ ((hKK' (t - s) ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩).comp s
      ((hasDerivAt_id s).const_sub t)).congr_deriv (by simp))
    hrhs_int hv_eq
  simp only [Pi.neg_apply, sub_self, hK0, hv0, mul_zero] at h1
  have h1_neg :
      (∫ s in (0 : ℝ)..t, (-K' (t - s)) * v s) = -(∫ s in (0 : ℝ)..t, K' (t - s) * v s) := by
    have hc : (∫ s in (0 : ℝ)..t, (-K' (t - s)) * v s) = ∫ s in (0 : ℝ)..t, -(K' (t - s) * v s) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hc, intervalIntegral.integral_neg]
  have h2 := ibp_of_hasDerivAt_Ioo_of_eq_add_integral ht
    (fun s hs ↦ (hK'_comp s hs).add ((hK_comp s hs).const_mul c₁))
    (fun s hs ↦ (hK''_comp s hs).neg.sub ((hK'_comp s hs).const_mul c₁))
    (fun s hs ↦ by
      have hd1 := (hK'K'' (t - s) ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩).comp s
        ((hasDerivAt_id s).const_sub t)
      have hd0 := ((hKK' (t - s) ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩).comp s
        ((hasDerivAt_id s).const_sub t)).const_mul c₁
      exact (hd1.add hd0).congr_deriv (by simp; ring))
    hv_int hx_eq
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sub_self, hK'0, hK0, hx0, mul_zero,
    add_zero, one_mul, sub_zero] at h2
  have hi_Kf : IntervalIntegrable (fun s ↦ K (t - s) * f s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (hf_int.continuousOn_mul hK_comp isCompact_Icc)
  have hi_Kx : IntervalIntegrable (fun s ↦ c₂ * K (t - s) * x s) volume 0 t :=
    ((hK_comp.const_mul c₂).mul hx_Icc).intervalIntegrable_of_Icc ht
  have hi_Kv : IntervalIntegrable (fun s ↦ c₁ * K (t - s) * v s) volume 0 t :=
    ((hK_comp.const_mul c₁).mul hv_cont).intervalIntegrable_of_Icc ht
  have hi_K'v : IntervalIntegrable (fun s ↦ K' (t - s) * v s) volume 0 t :=
    (hK'_comp.mul hv_cont).intervalIntegrable_of_Icc ht
  have hi_K''x : IntervalIntegrable (fun s ↦ K'' (t - s) * x s) volume 0 t :=
    (hK''_comp.mul hx_Icc).intervalIntegrable_of_Icc ht
  have hi_c1K'x : IntervalIntegrable (fun s ↦ c₁ * K' (t - s) * x s) volume 0 t :=
    ((hK'_comp.const_mul c₁).mul hx_Icc).intervalIntegrable_of_Icc ht
  have hsplit1 :
      (∫ s in (0 : ℝ)..t, K (t - s) * (-c₂ * x s - c₁ * v s + f s)) =
        (∫ s in (0 : ℝ)..t, K (t - s) * f s) -
          (∫ s in (0 : ℝ)..t, c₂ * K (t - s) * x s) -
          (∫ s in (0 : ℝ)..t, c₁ * K (t - s) * v s) := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ (by ring :
        K (t - s) * (-c₂ * x s - c₁ * v s + f s) =
          K (t - s) * f s - c₂ * K (t - s) * x s - c₁ * K (t - s) * v s)),
      intervalIntegral.integral_sub (hi_Kf.sub hi_Kx) hi_Kv,
      intervalIntegral.integral_sub hi_Kf hi_Kx]
  have hsplit2 :
      (∫ s in (0 : ℝ)..t, (K' (t - s) + c₁ * K (t - s)) * v s) =
        (∫ s in (0 : ℝ)..t, K' (t - s) * v s) + (∫ s in (0 : ℝ)..t, c₁ * K (t - s) * v s) := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ (by ring :
        (K' (t - s) + c₁ * K (t - s)) * v s = K' (t - s) * v s + c₁ * K (t - s) * v s)),
      intervalIntegral.integral_add hi_K'v hi_Kv]
  have hsplit3 :
      (∫ s in (0 : ℝ)..t, (-K'' (t - s) - c₁ * K' (t - s)) * x s) =
        -(∫ s in (0 : ℝ)..t, K'' (t - s) * x s) - (∫ s in (0 : ℝ)..t, c₁ * K' (t - s) * x s) := by
    have hi_neg : IntervalIntegrable (fun s ↦ -(K'' (t - s) * x s)) volume 0 t := hi_K''x.neg
    rw [intervalIntegral.integral_congr (fun s _ ↦ (by ring :
        (-K'' (t - s) - c₁ * K' (t - s)) * x s = -(K'' (t - s) * x s) - c₁ * K' (t - s) * x s)),
      intervalIntegral.integral_sub hi_neg hi_c1K'x, intervalIntegral.integral_neg]
  have hsplit4 :
      (∫ s in (0 : ℝ)..t, (K'' (t - s) + c₁ * K' (t - s) + c₂ * K (t - s)) * x s) =
        (∫ s in (0 : ℝ)..t, K'' (t - s) * x s) + (∫ s in (0 : ℝ)..t, c₁ * K' (t - s) * x s) +
          (∫ s in (0 : ℝ)..t, c₂ * K (t - s) * x s) := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ (by ring :
        (K'' (t - s) + c₁ * K' (t - s) + c₂ * K (t - s)) * x s =
          K'' (t - s) * x s + c₁ * K' (t - s) * x s + c₂ * K (t - s) * x s)),
      intervalIntegral.integral_add (hi_K''x.add hi_c1K'x) hi_Kx,
      intervalIntegral.integral_add hi_K''x hi_c1K'x]
  linarith [h1, h1_neg, h2, hsplit1, hsplit2, hsplit3, hsplit4]

/-- **Theorem 6 (first identity, `thm.x0y2y2x0`)**: for `t ≥ 0`,
`x₀(t) = y₂(t) + ((k'' + 2k' + k) * y₂)(t)`. -/
theorem zeroInitSol_eq_y2_add_conv (a b : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    zeroInitSol a b f t =
      y2 f t + ∫ s in (0 : ℝ)..t,
        (deriv (deriv (kernelK a b)) (t - s) + 2 * deriv (kernelK a b) (t - s) +
          kernelK a b (t - s)) * y2 f s := by
  rw [zeroInitSol_def]
  have hK' : Continuous (deriv (kernelK a b)) :=
    (contDiff_kernelK a b 2).continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hK'' : Continuous (deriv (deriv (kernelK a b))) := by
    have hfun : deriv (deriv (kernelK a b)) =
        fun s ↦ -a * deriv (kernelK a b) s - b * kernelK a b s :=
      funext fun s ↦ (hasDerivAt_deriv_kernelK a b s).deriv
    rw [hfun]
    exact (continuous_const.mul hK').sub
      (continuous_const.mul (contDiff_kernelK a b 1).continuous)
  simpa only [one_mul] using second_order_kernel_ibp ht (y2_isSecondOrderCaratheodorySol hf)
    (contDiff_kernelK a b 1).continuous.continuousOn hK'.continuousOn hK''.continuousOn
    (fun r _ ↦ (hasDerivAt_kernelK a b r).congr_deriv (deriv_kernelK a b r).symm)
    (fun r _ ↦
      (hasDerivAt_deriv_kernelK a b r).congr_deriv (hasDerivAt_deriv_kernelK a b r).deriv.symm)
    (kernelK_zero a b) (deriv_kernelK_zero a b)

/-- **Theorem 6 (second identity, `thm.x0y2y2x0`)**: for `t ≥ 0`,
`y₂(t) = x₀(t) + (φ * x₀)(t)`. -/
theorem y2_eq_zeroInitSol_add_conv (a b : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    y2 f t =
      zeroInitSol a b f t + ∫ s in (0 : ℝ)..t, phiKernel a b (t - s) * zeroInitSol a b f s := by
  rw [y2_def]
  let g : ℝ → ℝ := fun r ↦ r * Real.exp (-r)
  let g' : ℝ → ℝ := fun r ↦ (1 - r) * Real.exp (-r)
  let g'' : ℝ → ℝ := fun r ↦ (r - 2) * Real.exp (-r)
  have hg_cont : Continuous g := continuous_id.mul (Real.continuous_exp.comp continuous_neg)
  have hg'_cont : Continuous g' :=
    (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp continuous_neg)
  have hg''_cont : Continuous g'' :=
    (continuous_id.sub continuous_const).mul (Real.continuous_exp.comp continuous_neg)
  have hres := second_order_kernel_ibp (K := g) (K' := g') (K'' := g'') ht
    (zeroInitSol_isSecondOrderCaratheodorySol a b hf)
    hg_cont.continuousOn hg'_cont.continuousOn hg''_cont.continuousOn
    (fun r _ ↦ ((hasDerivAt_id r).mul (hasDerivAt_id r).neg.exp).congr_deriv
      (by simp [g']; ring))
    (fun r _ ↦ (((hasDerivAt_id r).const_sub 1).mul (hasDerivAt_id r).neg.exp).congr_deriv
      (by simp [g'']; ring))
    (by simp [g]) (by simp [g'])
  rw [hres]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [g, g', g'']
  rw [phiKernel_def]; ring

/-! ### 2. Second-Order Averaging Representations (`eq.Frepx` and Theorem 7 `thm.Frepy2`) -/

/-- **Equation `(eq.Frepx)`**: representation of `F_{(θ₁, θ₂)}(t)` for `t ≥ 2` and
`θ₁, θ₂ ∈ [0, 1]` in terms of any Carathéodory solution `x` of `x'' + a x' + b x = f`. -/
theorem iteratedAvg_eq_of_isSecondOrderCaratheodorySol {a b : ℝ} {f : ℝ → ℝ} {ξ₀ ξ₁ : ℝ}
    {x : ℝ → ℝ} (hx : IsSecondOrderCaratheodorySol a b f ξ₀ ξ₁ x)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 2 ≤ t) :
    iteratedAvg f θ₁ θ₂ t =
      x t - x (t - θ₁) - x (t - θ₂) + x (t - θ₁ - θ₂) +
        a * (∫ s in (t - θ₁)..t, (x s - x (s - θ₂))) +
        b * ∫ s in (t - θ₁)..t, ∫ u in (s - θ₂)..s, x u := by
  obtain ⟨_, hx_cont, v, _, _, hsol⟩ := hx
  obtain ⟨hv_cont, hx_eq_Ici, hv_eq_Ici, hf_int_Icc⟩ := caratheodorySol_coords hsol
  have ht0 : 0 ≤ t := by linarith
  have ht1_nn : 0 ≤ t - θ₁ := by linarith [hθ₁.2]
  have ht1_le : t - θ₁ ≤ t := by linarith [hθ₁.1]
  have ht2_nn : 0 ≤ t - θ₂ := by linarith [hθ₂.2]
  have ht12_nn : 0 ≤ t - θ₁ - θ₂ := by linarith [hθ₁.2, hθ₂.2]
  have ht12_le : t - θ₁ - θ₂ ≤ t - θ₂ := by linarith [hθ₁.1]
  have ht2_le : t - θ₂ ≤ t := by linarith [hθ₂.1]
  have hv_int_t : IntervalIntegrable v volume 0 t :=
    (hv_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0
  have hx_int_t : IntervalIntegrable x volume 0 t :=
    (hx_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht0
  have hf_int_t : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (hf_int_Icc t ht0)
  have hx_eq : ∀ r ∈ Set.Icc 0 t, x r = x 0 + ∫ τ in (0 : ℝ)..r, v τ :=
    fun r hr ↦ hx_eq_Ici r hr.1
  have hv_eq : ∀ r ∈ Set.Icc 0 t,
      v r = v 0 + ∫ τ in (0 : ℝ)..r, (-b * x τ - a * v τ + f τ) :=
    fun r hr ↦ hv_eq_Ici r hr.1
  have hv_ftc : ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ t → ∫ r in α..β, v r = x β - x α := by
    intro α β hα hαβ hβt
    have h1 := hx_eq β ⟨hα.trans hαβ, hβt⟩
    have h2 := hx_eq α ⟨hα, hαβ.trans hβt⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hv_int_t.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc_of_le hα (hαβ.trans hβt))))
      (hv_int_t.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hα (hαβ.trans hβt))
        (Set.mem_uIcc_of_le (hα.trans hαβ) hβt)))
    linarith
  have hinner : ∀ s ∈ Set.Icc (t - θ₁) t,
      (∫ u in (s - θ₂)..s, f u) =
        (v s - v (s - θ₂)) + a * (x s - x (s - θ₂)) + b * ∫ u in (s - θ₂)..s, x u := by
    intro s hs
    have hs2_nn : 0 ≤ s - θ₂ := by linarith [hs.1, hθ₁.2, hθ₂.2]
    have hs2_le : s - θ₂ ≤ s := by linarith [hθ₂.1]
    have hs_le : s ≤ t := hs.2
    have h1 := hv_eq s ⟨hs2_nn.trans hs2_le, hs_le⟩
    have h2 := hv_eq (s - θ₂) ⟨hs2_nn, hs2_le.trans hs_le⟩
    have hrhs_ii : IntervalIntegrable (fun τ ↦ -b * x τ - a * v τ + f τ) volume 0 t :=
      ((hx_int_t.const_mul (-b)).sub (hv_int_t.const_mul a)).add hf_int_t
    have hmem2 : s ∈ Set.uIcc 0 t := Set.mem_uIcc_of_le (hs2_nn.trans hs2_le) hs_le
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hrhs_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc_of_le hs2_nn (hs2_le.trans hs_le))))
      (hrhs_ii.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hs2_nn (hs2_le.trans hs_le))
        hmem2))
    have hdiff : v s - v (s - θ₂) = ∫ u in (s - θ₂)..s, (-b * x u - a * v u + f u) := by
      linarith
    have hsub_uIcc : Set.uIcc (s - θ₂) s ⊆ Set.uIcc 0 t :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hs2_nn (hs2_le.trans hs_le)) hmem2
    have hx_sub : IntervalIntegrable x volume (s - θ₂) s := hx_int_t.mono_set hsub_uIcc
    have hv_sub : IntervalIntegrable v volume (s - θ₂) s := hv_int_t.mono_set hsub_uIcc
    have hf_sub : IntervalIntegrable f volume (s - θ₂) s := hf_int_t.mono_set hsub_uIcc
    rw [intervalIntegral.integral_add ((hx_sub.const_mul (-b)).sub (hv_sub.const_mul a)) hf_sub,
      intervalIntegral.integral_sub (hx_sub.const_mul (-b)) (hv_sub.const_mul a),
      intervalIntegral.integral_const_mul (-b) _, intervalIntegral.integral_const_mul a _,
      hv_ftc (s - θ₂) s hs2_nn hs2_le hs_le] at hdiff
    linarith
  have hF_eq : iteratedAvg f θ₁ θ₂ t = ∫ s in (t - θ₁)..t, ∫ u in (s - θ₂)..s, f u := by
    rw [iteratedAvg_def, max_eq_left ht1_nn]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht1_le] at hs
    rw [max_eq_left (by linarith [hs.1, hθ₁.2, hθ₂.2])]
  rw [hF_eq, intervalIntegral.integral_congr (fun s hs ↦ hinner s (Set.uIcc_of_le ht1_le ▸ hs))]
  have hv_sub1 : IntervalIntegrable v volume (t - θ₁) t :=
    hv_int_t.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht1_nn ht1_le) Set.right_mem_uIcc)
  have hv_sub2 : IntervalIntegrable (fun s ↦ v (s - θ₂)) volume (t - θ₁) t := by
    simpa only [sub_add_cancel] using
      (hv_int_t.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht12_nn (ht12_le.trans ht2_le))
        (Set.mem_uIcc_of_le ht2_nn ht2_le))).comp_sub_right θ₂
  have hx_sub1 : IntervalIntegrable x volume (t - θ₁) t :=
    hx_int_t.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht1_nn ht1_le) Set.right_mem_uIcc)
  have hx_sub2 : IntervalIntegrable (fun s ↦ x (s - θ₂)) volume (t - θ₁) t := by
    simpa only [sub_add_cancel] using
      (hx_int_t.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht12_nn (ht12_le.trans ht2_le))
        (Set.mem_uIcc_of_le ht2_nn ht2_le))).comp_sub_right θ₂
  have hx_int_cont : ContinuousOn (fun s ↦ ∫ u in (s - θ₂)..s, x u) (Set.Icc (t - θ₁) t) := by
    have hprim : ContinuousOn (fun r ↦ ∫ u in (0 : ℝ)..r, x u) (Set.Icc 0 t) := by
      simpa [Set.uIcc_of_le ht0] using
        intervalIntegral.continuousOn_primitive_interval' hx_int_t left_mem_uIcc
    have hcongr : Set.EqOn (fun s ↦ ∫ u in (s - θ₂)..s, x u)
        (fun s ↦ (∫ u in (0 : ℝ)..s, x u) - (∫ u in (0 : ℝ)..(s - θ₂), x u))
        (Set.Icc (t - θ₁) t) := by
      intro s hs
      have hs2_nn : 0 ≤ s - θ₂ := by linarith [hs.1, hθ₁.2, hθ₂.2]
      have hs2_le : s - θ₂ ≤ s := by linarith [hθ₂.1]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hx_int_t.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc_of_le hs2_nn (hs2_le.trans hs.2))))
        (hx_int_t.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc_of_le hs2_nn (hs2_le.trans hs.2))
          (Set.mem_uIcc_of_le (hs2_nn.trans hs2_le) hs.2)))
      linarith
    exact ((hprim.mono (Set.Icc_subset_Icc_left ht1_nn)).sub
      (hprim.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ ⟨by simp; linarith [hs.1, hθ₁.2, hθ₂.2],
          by simp; linarith [hs.2, hθ₂.1]⟩)).congr hcongr
  have hbx_ii : IntervalIntegrable (fun s ↦ b * ∫ u in (s - θ₂)..s, x u) volume (t - θ₁) t :=
    (hx_int_cont.const_mul b).intervalIntegrable_of_Icc ht1_le
  rw [intervalIntegral.integral_add
      (((hv_sub1.sub hv_sub2).add ((hx_sub1.sub hx_sub2).const_mul a))) hbx_ii,
    intervalIntegral.integral_add (hv_sub1.sub hv_sub2) ((hx_sub1.sub hx_sub2).const_mul a),
    intervalIntegral.integral_sub hv_sub1 hv_sub2,
    intervalIntegral.integral_const_mul b (fun s ↦ ∫ u in (s - θ₂)..s, x u),
    intervalIntegral.integral_const_mul a _,
    hv_ftc (t - θ₁) t ht1_nn ht1_le le_rfl,
    intervalIntegral.integral_comp_sub_right v θ₂,
    hv_ftc (t - θ₁ - θ₂) (t - θ₂) ht12_nn ht12_le ht2_le]
  simp only [sub_eq_neg_add]
  ring

/-- **Theorem 7 (`thm.Frepy2`)**: representation of `F_{(θ₁, θ₂)}(t)` for `t ≥ 2` and
`θ₁, θ₂ ∈ [0, 1]` in terms of `y₂`. -/
theorem iteratedAvg_eq_y2 {f : ℝ → ℝ} (hf : LocallyIntegrableOn f (Set.Ici 0) volume)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 2 ≤ t) :
    iteratedAvg f θ₁ θ₂ t =
      y2 f t - y2 f (t - θ₁) - y2 f (t - θ₂) + y2 f (t - θ₁ - θ₂) +
        2 * (∫ s in (t - θ₁)..t, (y2 f s - y2 f (s - θ₂))) +
        ∫ s in (t - θ₁)..t, ∫ u in (s - θ₂)..s, y2 f u := by
  simpa only [one_mul] using
    iteratedAvg_eq_of_isSecondOrderCaratheodorySol (y2_isSecondOrderCaratheodorySol hf) hθ₁ hθ₂ ht

/-! ### 3. First-Order `C¹` Representation and Theorem 9 (`thm.xrepF`) -/

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    ContinuousOn (fun r ↦ ∫ u in (0 : ℝ)..r, g u) (Set.Ici 0) := by
  intro r hr
  have hT : 0 ≤ r + 1 := by linarith [show (0 : ℝ) ≤ r from hr]
  have g_ii : IntervalIntegrable g volume 0 (r + 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  have hprim := intervalIntegral.continuousOn_primitive_interval' g_ii left_mem_uIcc
  rw [Set.uIcc_of_le hT] at hprim
  exact (hprim.continuousWithinAt ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.Iio (r + 1), isOpen_Iio, lt_add_one r,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩)

private lemma continuousOn_movingAvg {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    ContinuousOn (fun p : ℝ × ℝ ↦ movingAvg g p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  have hF0 := continuousOn_primitive_Ici hg
  have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ max (p.2 - p.1) 0) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    ((continuous_snd.sub continuous_fst).max continuous_const).continuousOn
  have hF1 : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..max (p.2 - p.1) 0, g u)
      (Set.Ici 0 ×ˢ Set.Ici 0) :=
    hF0.comp hsub fun _ _ ↦ le_max_right _ _
  have hcongr : Set.EqOn (fun p : ℝ × ℝ ↦ movingAvg g p.1 p.2)
      (fun p : ℝ × ℝ ↦ (∫ u in (0 : ℝ)..p.2, g u) - ∫ u in (0 : ℝ)..max (p.2 - p.1) 0, g u)
      (Set.Ici 0 ×ˢ Set.Ici 0) := by
    intro p hp
    have hp2 : 0 ≤ p.2 := hp.2
    have hm_nn : 0 ≤ max (p.2 - p.1) 0 := le_max_right _ _
    have hm_le : max (p.2 - p.1) 0 ≤ p.2 := max_le (sub_le_self p.2 hp.1) hp2
    have g_ii : IntervalIntegrable g volume 0 p.2 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hp2).mpr
        ((hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (g_ii.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hm_nn hm_le)))
      (g_ii.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hm_nn hm_le) Set.right_mem_uIcc))
    dsimp only
    rw [movingAvg_def]
    linarith
  exact ((hF0.comp continuous_snd.continuousOn fun _ hp ↦ (Set.mem_prod.mp hp).2).sub hF1).congr
    hcongr

private lemma deltaAvg_integral_eq {g : ℝ → ℝ} (hg : LocallyIntegrableOn g (Set.Ici 0) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, deltaAvg g s = ∫ θ in (0 : ℝ)..1, movingAvg g θ t := by
  have hg_Icc : IntegrableOn g (Set.Icc 0 t) volume :=
    (hg.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have hg_ii : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hg_Icc
  have hg_Ioc : IntegrableOn g (Set.Ioc 0 t) volume := hg_Icc.mono_set Set.Ioc_subset_Icc_self
  let μt : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have h1 : (∫ s in (0 : ℝ)..t, movingAvg g 1 s) =
      ∫ u in (0 : ℝ)..t, min 1 (t - u) * g u := by
    let S₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1 ∧ p.1 < p.2 + 1}
    have hS₁_meas : MeasurableSet S₁ :=
      (measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_snd.add measurable_const))
    have hprod_int : Integrable (S₁.indicator (fun p : ℝ × ℝ ↦ g p.2)) (μt.prod μt) :=
      (hg_Ioc.integrable.comp_snd (μ := μt)).indicator hS₁_meas
    have hinner1 : ∀ s ∈ Set.Ioc 0 t,
        movingAvg g 1 s = ∫ u, S₁.indicator (fun p : ℝ × ℝ ↦ g p.2) (s, u) ∂μt := by
      intro s hs
      have hmax0 : 0 ≤ max (s - 1) 0 := le_max_right _ _
      have hmaxs : max (s - 1) 0 ≤ s := max_le (by linarith) hs.1.le
      rw [movingAvg_def, intervalIntegral.integral_of_le hmaxs,
        ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hmax0 hs.2),
        ← setIntegral_indicator measurableSet_Ioc]
      change ∫ u in Set.Ioc 0 t, (Set.Ioc (max (s - 1) 0) s).indicator g u =
        ∫ u in Set.Ioc 0 t, S₁.indicator (fun p : ℝ × ℝ ↦ g p.2) (s, u)
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      by_cases hmem : u ∈ Set.Ioc (max (s - 1) 0) s
      · have hmem' : (s, u) ∈ S₁ := by
          simp only [Set.mem_Ioc, max_lt_iff] at hmem
          exact ⟨hmem.2, by linarith [hmem.1.1]⟩
        simp [hmem, hmem']
      · have hmem' : (s, u) ∉ S₁ := by
          simp only [Set.mem_Ioc, max_lt_iff, not_and_or, not_lt, not_le] at hmem
          intro hp
          rcases hmem with (h | h) | h <;> linarith [hp.1, hp.2, hu.1]
        simp [hmem, hmem']
    have hinner2 : ∀ u ∈ Set.Ioc 0 t,
        (∫ s, S₁.indicator (fun p : ℝ × ℝ ↦ g p.2) (s, u) ∂μt) = min 1 (t - u) * g u := by
      intro u hu
      have hslice : (fun s ↦ S₁.indicator (fun p : ℝ × ℝ ↦ g p.2) (s, u)) =
          (Set.Ico u (u + 1)).indicator (fun _ ↦ g u) := by
        ext s
        by_cases hs : s ∈ Set.Ico u (u + 1)
        · have hs' : (s, u) ∈ S₁ := hs
          simp [hs, hs']
        · have hs' : (s, u) ∉ S₁ := hs
          simp [hs, hs']
      change ∫ s in Set.Ioc 0 t, S₁.indicator (fun p : ℝ × ℝ ↦ g p.2) (s, u) = _
      rw [hslice, setIntegral_indicator measurableSet_Ico, setIntegral_const,
        Measure.real, smul_eq_mul]
      congr 1
      by_cases hut : u + 1 ≤ t
      · have hinter : Set.Ioc 0 t ∩ Set.Ico u (u + 1) = Set.Ico u (u + 1) :=
          Set.inter_eq_right.mpr fun s hs ↦ ⟨lt_of_lt_of_le hu.1 hs.1, hs.2.le.trans hut⟩
        rw [hinter, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith),
          min_eq_left (by linarith)]
        ring
      · push Not at hut
        have hinter : Set.Ioc 0 t ∩ Set.Ico u (u + 1) = Set.Icc u t := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_lt_of_le hu.1 h1, h2⟩, ⟨h1, h2.trans_lt hut⟩⟩⟩
        rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hu.2]),
          min_eq_right (by linarith)]
    rw [intervalIntegral.integral_of_le ht, setIntegral_congr_fun measurableSet_Ioc hinner1]
    change ∫ s, (∫ u, S₁.indicator (fun p : ℝ × ℝ ↦ g p.2) (s, u) ∂μt) ∂μt = _
    rw [MeasureTheory.integral_integral_swap
      (f := fun s u ↦ S₁.indicator (fun p : ℝ × ℝ ↦ g p.2) (s, u)) hprod_int,
      intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc hinner2
  have h2 : (∫ θ in (0 : ℝ)..1, movingAvg g θ t) =
      ∫ u in (0 : ℝ)..t, (1 - min 1 (t - u)) * g u := by
    let S₂ : Set (ℝ × ℝ) := {p | t - p.2 < p.1}
    have hS₂_meas : MeasurableSet S₂ :=
      measurableSet_lt (measurable_const.sub measurable_snd) measurable_fst
    let μ1 : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    have : IsFiniteMeasure μ1 :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hprod_int : Integrable (S₂.indicator (fun p : ℝ × ℝ ↦ g p.2)) (μ1.prod μt) :=
      (hg_Ioc.integrable.comp_snd (μ := μ1)).indicator hS₂_meas
    have hinner1 : ∀ θ ∈ Set.Ioc 0 1,
        movingAvg g θ t = ∫ u, S₂.indicator (fun p : ℝ × ℝ ↦ g p.2) (θ, u) ∂μt := by
      intro θ hθ
      have hmax0 : 0 ≤ max (t - θ) 0 := le_max_right _ _
      have hmaxt : max (t - θ) 0 ≤ t := max_le (by linarith [hθ.1]) ht
      rw [movingAvg_def, intervalIntegral.integral_of_le hmaxt,
        ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hmax0 le_rfl),
        ← setIntegral_indicator measurableSet_Ioc]
      change ∫ u in Set.Ioc 0 t, (Set.Ioc (max (t - θ) 0) t).indicator g u =
        ∫ u in Set.Ioc 0 t, S₂.indicator (fun p : ℝ × ℝ ↦ g p.2) (θ, u)
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      by_cases hmem : u ∈ Set.Ioc (max (t - θ) 0) t
      · have hmem' : (θ, u) ∈ S₂ := by
          simp only [Set.mem_Ioc, max_lt_iff] at hmem
          change t - u < θ; linarith [hmem.1.1]
        simp [hmem, hmem']
      · have hmem' : (θ, u) ∉ S₂ := by
          simp only [Set.mem_Ioc, max_lt_iff, not_and_or, not_lt, not_le] at hmem
          change ¬(t - u < θ)
          rcases hmem with (h | h) | h <;> linarith [hu.1, hu.2]
        simp [hmem, hmem']
    have hinner2 : ∀ u ∈ Set.Ioc 0 t,
        (∫ θ, S₂.indicator (fun p : ℝ × ℝ ↦ g p.2) (θ, u) ∂μ1) = (1 - min 1 (t - u)) * g u := by
      intro u hu
      have hslice : (fun θ ↦ S₂.indicator (fun p : ℝ × ℝ ↦ g p.2) (θ, u)) =
          (Set.Ioi (t - u)).indicator (fun _ ↦ g u) := by
        ext θ
        simp only [Set.mem_ofPred_eq, Set.indicator_apply, S₂, Set.mem_Ioi]
      change ∫ θ in Set.Ioc 0 1, S₂.indicator (fun p : ℝ × ℝ ↦ g p.2) (θ, u) = _
      rw [hslice, setIntegral_indicator measurableSet_Ioi, setIntegral_const,
        Measure.real, smul_eq_mul]
      congr 1
      by_cases hut : u + 1 ≤ t
      · have hinter : Set.Ioc 0 1 ∩ Set.Ioi (t - u) = ∅ := by
          ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false,
            iff_false, not_and]; intro h1 h2; linarith [h1.2, h2]
        rw [hinter, measure_empty, ENNReal.toReal_zero, min_eq_left (by linarith), sub_self]
      · push Not at hut
        have hinter : Set.Ioc 0 1 ∩ Set.Ioi (t - u) = Set.Ioc (t - u) 1 := by
          ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_le_of_lt (sub_nonneg.mpr hu.2) h1, h2⟩, h1⟩⟩
        rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
          min_eq_right (by linarith)]
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hinner1]
    change ∫ θ, (∫ u, S₂.indicator (fun p : ℝ × ℝ ↦ g p.2) (θ, u) ∂μt) ∂μ1 = _
    rw [MeasureTheory.integral_integral_swap
      (f := fun θ u ↦ S₂.indicator (fun p : ℝ × ℝ ↦ g p.2) (θ, u)) hprod_int,
      intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc hinner2
  have hm1_cont : ContinuousOn (movingAvg g 1) (Set.Ici 0) :=
    (continuousOn_movingAvg hg).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨zero_le_one, hs⟩
  have hm1_ii : IntervalIntegrable (movingAvg g 1) volume 0 t :=
    (hm1_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hcongr : (∫ s in (0 : ℝ)..t, deltaAvg g s) =
      (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..t, movingAvg g 1 s := by
    have h0 : (∫ s in (0 : ℝ)..t, deltaAvg g s) = ∫ s in (0 : ℝ)..t, (g s - movingAvg g 1 s) :=
      intervalIntegral.integral_congr fun s _ ↦ deltaAvg_def g s
    rw [h0, intervalIntegral.integral_sub hg_ii hm1_ii]
  have hdiff_int : (∫ u in (0 : ℝ)..t, g u) - (∫ u in (0 : ℝ)..t, min 1 (t - u) * g u) =
      ∫ u in (0 : ℝ)..t, (1 - min 1 (t - u)) * g u := by
    have hmin_cont : Continuous (fun u : ℝ ↦ min 1 (t - u)) :=
      continuous_const.min (continuous_const.sub continuous_id)
    have hmin_ii : IntervalIntegrable (fun u ↦ min 1 (t - u) * g u) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (hg_Icc.continuousOn_mul hmin_cont.continuousOn isCompact_Icc)
    rw [← intervalIntegral.integral_sub hg_ii hmin_ii]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hcongr, h1, h2, hdiff_int]

private lemma continuousOn_movingAvg_one {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    ContinuousOn (movingAvg g 1) (Set.Ici 0) :=
  (continuousOn_movingAvg hg).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hs ↦ ⟨zero_le_one, hs⟩

private lemma locallyIntegrableOn_deltaAvg {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici 0) volume) :
    LocallyIntegrableOn (deltaAvg g) (Set.Ici 0) volume := by
  have hae : (fun s ↦ g s - movingAvg g 1 s) =ᵐ[volume.restrict (Set.Ici 0)] deltaAvg g :=
    Filter.Eventually.of_forall fun s ↦ (deltaAvg_def g s).symm
  exact (hg.sub ((continuousOn_movingAvg_one hg).locallyIntegrableOn measurableSet_Ici)).congr hae

private lemma first_order_conv_decomp {k g : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Set.Ici 0)) (hg : LocallyIntegrableOn g (Set.Ici 0) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, k (t - s) * g s =
      (∫ s in (0 : ℝ)..t, k (t - s) * movingAvg g 1 s) +
        k 0 * (∫ θ in (0 : ℝ)..1, movingAvg g θ t) +
        ∫ s in (0 : ℝ)..t,
          derivWithin k (Set.Ici 0) (t - s) * ∫ θ in (0 : ℝ)..1, movingAvg g θ s := by
  let k' : ℝ → ℝ := derivWithin k (Set.Ici 0)
  have hk_cont : ContinuousOn k (Set.Ici 0) := hk.continuousOn
  have hk'_cont : ContinuousOn k' (Set.Ici 0) :=
    hk.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hkk' : ∀ r > (0 : ℝ), HasDerivAt k (k' r) r := fun r hr ↦
    ((hk.differentiableOn one_ne_zero r (le_of_lt hr)).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds hr)
  let B : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..1, movingAvg g θ s
  have hm1_cont : ContinuousOn (movingAvg g 1) (Set.Ici 0) := continuousOn_movingAvg_one hg
  have hB0 : B 0 = 0 := by
    dsimp only [B]
    have h0 : Set.EqOn (fun θ ↦ movingAvg g θ 0) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 1) := by
      intro θ hθ; rw [Set.uIcc_of_le zero_le_one] at hθ; exact movingAvg_at_zero g hθ.1
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hB_eq : ∀ r ∈ Set.Icc 0 t, B r = B 0 + ∫ τ in (0 : ℝ)..r, deltaAvg g τ := fun r hr ↦ by
    rw [hB0, zero_add]; exact (deltaAvg_integral_eq hg hr.1).symm
  have hdg_Icc : IntegrableOn (deltaAvg g) (Set.Icc 0 t) volume :=
    ((locallyIntegrableOn_deltaAvg hg).mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact
      isCompact_Icc
  have hmap : MapsTo (fun s ↦ t - s) (Set.Icc 0 t) (Set.Icc 0 t) :=
    fun _ hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  have hk_comp : ContinuousOn (fun s ↦ k (t - s)) (Set.Icc 0 t) :=
    (hk_cont.mono Set.Icc_subset_Ici_self).comp
      (continuous_const.sub continuous_id).continuousOn hmap
  have hk'_comp : ContinuousOn (fun s ↦ k' (t - s)) (Set.Icc 0 t) :=
    (hk'_cont.mono Set.Icc_subset_Ici_self).comp
      (continuous_const.sub continuous_id).continuousOn hmap
  have hibp := ibp_of_hasDerivAt_Ioo_of_eq_add_integral ht hk_comp
    (fun s hs ↦ (hk'_comp s hs).neg)
    (fun s hs ↦ ((hkk' (t - s) (sub_pos.mpr hs.2)).comp s
      ((hasDerivAt_id s).const_sub t)).congr_deriv (by simp))
    hdg_Icc hB_eq
  simp only [Pi.neg_apply, sub_self, hB0, mul_zero] at hibp
  have hi_km1 : IntervalIntegrable (fun s ↦ k (t - s) * movingAvg g 1 s) volume 0 t :=
    (hk_comp.mul (hm1_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  have hi_kdg : IntervalIntegrable (fun s ↦ k (t - s) * deltaAvg g s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (hdg_Icc.continuousOn_mul hk_comp isCompact_Icc)
  have hsplit : (∫ s in (0 : ℝ)..t, k (t - s) * g s) =
      (∫ s in (0 : ℝ)..t, k (t - s) * movingAvg g 1 s) +
        ∫ s in (0 : ℝ)..t, k (t - s) * deltaAvg g s := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ (by rw [deltaAvg_def]; ring :
        k (t - s) * g s = k (t - s) * movingAvg g 1 s + k (t - s) * deltaAvg g s)),
      intervalIntegral.integral_add hi_km1 hi_kdg]
  have hneg :
      (∫ s in (0 : ℝ)..t, (-k' (t - s)) * B s) = -(∫ s in (0 : ℝ)..t, k' (t - s) * B s) := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ (by ring :
        (-k' (t - s)) * B s = -(k' (t - s) * B s))),
      intervalIntegral.integral_neg]
  dsimp only [B, k'] at hibp hneg
  linarith [hsplit, hibp, hneg]

/-- **Intermediate `C¹` representation (line 405)**: for `k ∈ C¹([0, ∞))` with `k(0) = 1`,
`f ∈ L¹_loc([0, ∞))`, and `t ≥ 0`,
`(k * f)(t) = (k * f₁)(t) + ∫₀¹ f_θ(t) dθ + (k' * ∫₀¹ f_θ dθ)(t)`. -/
theorem conv_eq_movingAvg_of_contDiffOn {k f : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Set.Ici 0)) (hk0 : k 0 = 1)
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, k (t - s) * f s =
      (∫ s in (0 : ℝ)..t, k (t - s) * movingAvg f 1 s) +
        (∫ θ in (0 : ℝ)..1, movingAvg f θ t) +
        ∫ s in (0 : ℝ)..t,
          derivWithin k (Set.Ici 0) (t - s) * ∫ θ in (0 : ℝ)..1, movingAvg f θ s := by
  simpa only [hk0, one_mul] using first_order_conv_decomp hk hf ht

/-- **Theorem 9 (`thm.xrepF`)**: for `k ∈ C²([0, ∞))` with `k(0) = 0` and `k'(0) = 1`,
`f ∈ L¹_loc([0, ∞))`, and `t ≥ 0`, `(k * f)(t)` admits the iterated-average representation in
terms of `F_{(φ, θ)}`. -/
theorem conv_eq_iteratedAvg_of_contDiffOn {k f : ℝ → ℝ}
    (hk : ContDiffOn ℝ 2 k (Set.Ici 0)) (hk0 : k 0 = 0)
    (hk'0 : derivWithin k (Set.Ici 0) 0 = 1)
    (hf : LocallyIntegrableOn f (Set.Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, k (t - s) * f s =
      (∫ s in (0 : ℝ)..t, k (t - s) * iteratedAvg f 1 1 s) +
        (∫ s in (0 : ℝ)..t, derivWithin k (Set.Ici 0) (t - s) *
          ∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s) +
        (∫ s in (0 : ℝ)..t, derivWithin k (Set.Ici 0) (t - s) *
          ∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s) +
        (∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ t) +
        ∫ s in (0 : ℝ)..t, derivWithin (derivWithin k (Set.Ici 0)) (Set.Ici 0) (t - s) *
          ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s := by
  let k' : ℝ → ℝ := derivWithin k (Set.Ici 0)
  have hk1 : ContDiffOn ℝ 1 k (Set.Ici 0) := hk.of_le one_le_two
  have hk'1 : ContDiffOn ℝ 1 k' (Set.Ici 0) :=
    hk.derivWithin (uniqueDiffOn_Ici 0) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  let a : ℝ → ℝ := movingAvg f 1
  let b : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..1, movingAvg f θ s
  have ha_cont : ContinuousOn a (Set.Ici 0) := continuousOn_movingAvg_one hf
  have hb_cont : ContinuousOn b (Set.Ici 0) :=
    (continuousOn_primitive_Ici (locallyIntegrableOn_deltaAvg hf)).congr
      fun s hs ↦ (deltaAvg_integral_eq hf hs).symm
  have hstep0 := first_order_conv_decomp hk1 hf ht
  rw [hk0, zero_mul, add_zero] at hstep0
  have hstep1 := first_order_conv_decomp hk'1 (hb_cont.locallyIntegrableOn measurableSet_Ici) ht
  dsimp only [k'] at hstep1
  rw [hk'0, one_mul] at hstep1
  have hstep2 := first_order_conv_decomp hk1 (ha_cont.locallyIntegrableOn measurableSet_Ici) ht
  rw [hk0, zero_mul, add_zero] at hstep2
  have hm_b_φ : ∀ φ ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ),
      movingAvg b φ s = ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s := by
    intro φ hφ s hs
    have hm_nn : 0 ≤ max (s - φ) 0 := le_max_right _ _
    have hm_le : max (s - φ) 0 ≤ s := max_le (by linarith) hs
    have hrect : ContinuousOn (fun p : ℝ × ℝ ↦ movingAvg f p.2 p.1)
        (Set.Icc (max (s - φ) 0) s ×ˢ Set.Icc 0 1) :=
      (continuousOn_movingAvg hf).comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨hp.2.1, hm_nn.trans hp.1.1⟩
    have hprod_int : Integrable (Function.uncurry (fun u θ ↦ movingAvg f θ u))
        ((volume.restrict (Set.uIoc (max (s - φ) 0) s)).prod
          (volume.restrict (Set.Ioc 0 1))) := by
      rw [Set.uIoc_of_le hm_le]
      have hloc := hrect.locallyIntegrableOn (μ := volume)
        (measurableSet_Icc.prod measurableSet_Icc)
      have hcomp := hloc.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, Measure.volume_eq_prod,
        ← Measure.prod_restrict (Set.Icc (max (s - φ) 0) s) (Set.Icc 0 1)] at hcomp
      exact hcomp.mono_measure
        (Measure.prod_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
    rw [movingAvg_def]
    dsimp only [b]
    have hswap := MeasureTheory.intervalIntegral_integral_swap (a := max (s - φ) 0) (b := s)
      (μ := volume.restrict (Set.Ioc 0 1)) (f := fun u θ ↦ movingAvg f θ u) hprod_int
    simp only [← intervalIntegral.integral_of_le zero_le_one] at hswap
    exact hswap
  have h1_term1 :
      (∫ s in (0 : ℝ)..t, k' (t - s) * movingAvg b 1 s) =
        ∫ s in (0 : ℝ)..t, k' (t - s) * ∫ θ in (0 : ℝ)..1, iteratedAvg f 1 θ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs; rw [hm_b_φ 1 zero_le_one s hs.1]
  have h1_term2 :
      (∫ φ in (0 : ℝ)..1, movingAvg b φ t) =
        ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ t :=
    intervalIntegral.integral_congr fun φ hφ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hφ; rw [hm_b_φ φ hφ.1 t ht]
  have h1_term3 :
      (∫ s in (0 : ℝ)..t, derivWithin k' (Set.Ici 0) (t - s) * ∫ φ in (0 : ℝ)..1, movingAvg b φ s) =
        ∫ s in (0 : ℝ)..t, derivWithin k' (Set.Ici 0) (t - s) *
          ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, iteratedAvg f φ θ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      congr 1
      exact intervalIntegral.integral_congr fun φ hφ ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hφ; rw [hm_b_φ φ hφ.1 s hs.1]
  have hstep2' : (∫ s in (0 : ℝ)..t, k (t - s) * movingAvg f 1 s) =
      (∫ s in (0 : ℝ)..t, k (t - s) * iteratedAvg f 1 1 s) +
        ∫ s in (0 : ℝ)..t, k' (t - s) * ∫ φ in (0 : ℝ)..1, iteratedAvg f φ 1 s := hstep2
  rw [hstep0, hstep2', hstep1, h1_term1, h1_term2, h1_term3]
  dsimp only [k']
  abel

end Papers.arxiv_2603_25545

end
