module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "From Transition-State
   Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics",
   arXiv:2609.14378 (v2), https://arxiv.org/abs/2609.14378. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_14378.Defs
public import Papers.arxiv_2609_14378.LinearSaddleCenter
public import Papers.arxiv_2609_14378.NonlinearEstimate
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Split-Time Averaged Bounds and Logarithmic Escape-Time Flattening

Formalizes Section 3.4-3.5 (Eqs. 299-325) and Appendix A (Eqs. 855-862) of Stephen Wiggins,
*From Transition-State Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical
Reaction Dynamics* (`arXiv:2609.14378v2`), under standard Lean axioms. Source discrepancies: None.
-/

public section
open Filter MeasureTheory Set Topology
open scoped Asymptotics NNReal
namespace Papers.arxiv_2609_14378

/-! ### 1. Split-Time Averaged Bound and Fixed-Time Convergence -/
section SplitTimeBound

/-- Exact split-time exponential integral identity (Eq. 860). -/
theorem integral_split_exp_sub_one {a τ : ℝ} (ha : a ≠ 0) (hτ : 0 < τ) :
    τ⁻¹ * ∫ s in (0 : ℝ)..τ, ((Real.exp (a * s) - 1) + (Real.exp (a * (τ - s)) - 1)) =
      2 * ((Real.exp (a * τ) - 1) / (a * τ) - 1) := by
  have hsym : ∫ s in (0 : ℝ)..τ, (Real.exp (a * (τ - s)) - 1) =
      ∫ s in (0 : ℝ)..τ, (Real.exp (a * s) - 1) := by
    simpa using intervalIntegral.integral_comp_sub_left (fun s ↦ Real.exp (a * s) - 1) τ
      (a := 0) (b := τ)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 τ)
      (Continuous.intervalIntegrable (by fun_prop) 0 τ), hsym,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 τ)
      intervalIntegrable_const, integral_exp_mul_sub_one ha τ, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_one]; field_simp [ha, hτ.ne']; ring

/-- **Split-time averaged nonlinear deviation bound (Eqs. 299-304, 855-861)**. -/
theorem lb_nonlinear_split_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {φ : ℝ → E → E} {z₀ : E} {τ C_rel δ ν lam : ℝ}
    (hτ : 0 < τ) (hC_rel : 0 ≤ C_rel) (hδ : 0 ≤ δ) (hν : 0 < ν) (hlam : 0 < lam)
    (hM_cont_fwd : ContinuousOn (fun s ↦ fderiv ℝ (φ s) z₀) (Icc 0 τ))
    (hM_cont_bwd : ContinuousOn (fun s ↦ fderiv ℝ (φ (-s)) z₀) (Icc 0 τ))
    (hlin : ∀ t ∈ Icc 0 τ, sigmaMax (NormedSpace.exp (t • A)) = Real.exp (lam * t) ∧
      sigmaMax (NormedSpace.exp ((-t) • A)) = Real.exp (lam * t))
    (hfwd : ∀ t ∈ Icc 0 τ, ‖fderiv ℝ (φ t) z₀ - NormedSpace.exp (t • A)‖ / Real.exp (lam * t) ≤
      C_rel * δ ^ ν * ((Real.exp (ν * lam * t) - 1) / (ν * lam)))
    (hbwd : ∀ t ∈ Icc 0 τ,
      ‖fderiv ℝ (φ (-t)) z₀ - NormedSpace.exp ((-t) • A)‖ / Real.exp (lam * t) ≤
        C_rel * δ ^ ν * ((Real.exp (ν * lam * t) - 1) / (ν * lam))) :
    let C_tilde := C_rel / (ν * lam)
    |autoLagrangianBetweenness φ z₀ τ / Real.exp (lam * τ) - 1| ≤
      2 * C_tilde * δ ^ ν * ((Real.exp (ν * lam * τ) - 1) / (ν * lam * τ) - 1) +
        C_tilde ^ 2 * δ ^ (2 * ν) * Real.exp (ν * lam * τ) := by
  intro C_tilde; have hνlam : 0 < ν * lam := mul_pos hν hlam
  have hC_tilde : 0 ≤ C_tilde := div_nonneg hC_rel hνlam.le
  have hsplit_cont : ContinuousOn (fun s ↦ autoSplitProduct φ z₀ s τ) (Icc 0 τ) := by
    simp_rw [autoSplitProduct_def, autoStretchBwd_def, autoStretchFwd_def, autoTangentMap_def,
      sigmaMax_def]
    exact hM_cont_bwd.norm.mul ((hM_cont_fwd.comp
      (continuous_const.sub continuous_id).continuousOn
      fun (s : ℝ) (hs : s ∈ Icc 0 τ) ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self τ hs.1⟩).norm)
  have hrew : autoLagrangianBetweenness φ z₀ τ / Real.exp (lam * τ) - 1 =
      τ⁻¹ * ∫ s in (0 : ℝ)..τ, (autoSplitProduct φ z₀ s τ / Real.exp (lam * τ) - 1) := by
    rw [autoLagrangianBetweenness_def, intervalIntegral.integral_sub
      ((hsplit_cont.div_const _).intervalIntegrable_of_Icc hτ.le) intervalIntegrable_const,
      intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_one, mul_sub, inv_mul_cancel₀ hτ.ne']; ring
  let g s := C_tilde * δ ^ ν * ((Real.exp (ν * lam * s) - 1) +
    (Real.exp (ν * lam * (τ - s)) - 1)) + C_tilde ^ 2 * δ ^ (2 * ν) * Real.exp (ν * lam * τ)
  have hpt : ∀ s ∈ Icc 0 τ, |autoSplitProduct φ z₀ s τ / Real.exp (lam * τ) - 1| ≤ g s := by
    intro s hs; have hts : τ - s ∈ Icc 0 τ := ⟨sub_nonneg.mpr hs.2, sub_le_self τ hs.1⟩
    have hdev {M N : E →L[ℝ] E} {r : ℝ} (hN : sigmaMax N = Real.exp (lam * r)) (hbd : ‖M - N‖ /
        Real.exp (lam * r) ≤ C_rel * δ ^ ν * ((Real.exp (ν * lam * r) - 1) / (ν * lam))) :
        |sigmaMax M / Real.exp (lam * r) - 1| ≤ C_tilde * δ ^ ν * (Real.exp (ν * lam * r) - 1) :=
      ((show |sigmaMax M / Real.exp (lam * r) - 1| =
          |sigmaMax M - sigmaMax N| / Real.exp (lam * r)
          by simp [hN, abs_div, abs_of_pos (Real.exp_pos _),
            div_sub_one (Real.exp_pos _).ne']).symm ▸
        div_le_div_of_nonneg_right (abs_sigmaMax_sub_le M N) (Real.exp_pos _).le).trans
        (hbd.trans_eq (by simp [C_tilde]; ring))
    let a := autoStretchBwd φ z₀ s / Real.exp (lam * s) - 1
    let b := autoStretchFwd φ z₀ (τ - s) / Real.exp (lam * (τ - s)) - 1
    have ha : |a| ≤ C_tilde * δ ^ ν * (Real.exp (ν * lam * s) - 1) := by
      simpa [a, autoStretchBwd_def, autoTangentMap_def] using hdev (hlin s hs).2 (hbwd s hs)
    have hb : |b| ≤ C_tilde * δ ^ ν * (Real.exp (ν * lam * (τ - s)) - 1) := by
      simpa [b, autoStretchFwd_def, autoTangentMap_def] using
        hdev (hlin (τ - s) hts).1 (hfwd (τ - s) hts)
    have hprod_eq : autoSplitProduct φ z₀ s τ / Real.exp (lam * τ) - 1 = a + b + a * b := by
      rw [autoSplitProduct_def, ← show Real.exp (lam * s) * Real.exp (lam * (τ - s)) =
        Real.exp (lam * τ) by rw [← Real.exp_add]; congr 1; ring]
      dsimp only [a, b]; field_simp [(Real.exp_pos (lam * s)).ne',
        (Real.exp_pos (lam * (τ - s))).ne']; ring
    have hpow : δ ^ ν * δ ^ ν = δ ^ (2 * ν) := by
      rcases hδ.eq_or_lt with rfl | hδ_pos; · simp [hν.ne', (mul_pos two_pos hν).ne']
      · rw [← Real.rpow_add hδ_pos, two_mul]
    have hCδ : 0 ≤ C_tilde * δ ^ ν := mul_nonneg hC_tilde (Real.rpow_nonneg hδ ν)
    have hab_cross : |a| * |b| ≤ C_tilde ^ 2 * δ ^ (2 * ν) * Real.exp (ν * lam * τ) :=
      (mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hCδ))
        (hb.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hCδ))
        (abs_nonneg _) (by positivity)).trans_eq <| by
          rw [show (C_tilde * δ ^ ν * Real.exp (ν * lam * s)) * (C_tilde * δ ^ ν *
            Real.exp (ν * lam * (τ - s))) = (C_tilde ^ 2 * (δ ^ ν * δ ^ ν)) *
            (Real.exp (ν * lam * s) * Real.exp (ν * lam * (τ - s))) by ring, hpow,
            ← Real.exp_add]; ring_nf
    calc |autoSplitProduct φ z₀ s τ / Real.exp (lam * τ) - 1|
        = |a + b + a * b| := by rw [hprod_eq]
      _ ≤ |a + b| + |a * b| := abs_add_le _ _
      _ ≤ (|a| + |b|) + |a| * |b| := by
          rw [abs_mul]; exact add_le_add (abs_add_le a b) le_rfl
      _ ≤ g s := by dsimp [g]; rw [mul_add]; linarith
  have hint_g : τ⁻¹ * ∫ s in (0 : ℝ)..τ, g s = 2 * C_tilde * δ ^ ν * ((Real.exp (ν * lam * τ) - 1)
      / (ν * lam * τ) - 1) + C_tilde ^ 2 * δ ^ (2 * ν) * Real.exp (ν * lam * τ) := by
    rw [show (∫ s in (0 : ℝ)..τ, g s) = (∫ s in (0 : ℝ)..τ, C_tilde * δ ^ ν *
        ((Real.exp (ν * lam * s) - 1) + (Real.exp (ν * lam * (τ - s)) - 1))) +
        ∫ _ in (0 : ℝ)..τ, C_tilde ^ 2 * δ ^ (2 * ν) * Real.exp (ν * lam * τ) from
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 τ)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_add,
      mul_left_comm τ⁻¹ (C_tilde * δ ^ ν), integral_split_exp_sub_one hνlam.ne' hτ,
      ← mul_assoc τ⁻¹ τ, inv_mul_cancel₀ hτ.ne', one_mul]; ring
  have hnorm : |∫ s in (0 : ℝ)..τ, (autoSplitProduct φ z₀ s τ / Real.exp (lam * τ) - 1)| ≤
      ∫ s in (0 : ℝ)..τ, |autoSplitProduct φ z₀ s τ / Real.exp (lam * τ) - 1| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun s ↦ autoSplitProduct φ z₀ s τ / Real.exp (lam * τ) - 1) hτ.le
  exact ((show |autoLagrangianBetweenness φ z₀ τ / Real.exp (lam * τ) - 1| =
      τ⁻¹ * |∫ s in (0 : ℝ)..τ, (autoSplitProduct φ z₀ s τ / Real.exp (lam * τ) - 1)| by
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hτ)]).symm ▸ (mul_le_mul_of_nonneg_left hnorm
      (inv_pos.mpr hτ).le).trans (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hτ.le
        (((hsplit_cont.div_const _).sub continuousOn_const).intervalIntegrable_of_Icc
          hτ.le).norm
        ((by fun_prop : Continuous g).intervalIntegrable 0 τ) hpt)
      (inv_pos.mpr hτ).le)).trans_eq hint_g

section SplitODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E} {R : E → E} {φ : ℝ → E → E} {S : Set ℝ} {U Ω : Set E}

/-- End-to-end split-time nonlinear bound directly from the local `C¹` ODE and orbit
hypotheses. -/
theorem lb_nonlinear_split_bound_of_ode {z₀ : E} {τ ρ C_A K C₀ δ ν lam : ℝ} (hτ0 : 0 < τ)
    (hτ : τ ≤ escapeTimeScale ρ C₀ lam δ) (hρ : 0 < ρ) (hC_A : 0 ≤ C_A) (hK : 0 ≤ K)
    (hC₀ : 0 < C₀) (hδ : 0 < δ) (hν : 0 < ν) (hlam : 0 < lam) (hS : IsOpen S)
    (hτS : Icc (-τ) τ ⊆ S) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΩ : IsOpen Ω)
    (hφΩ : ∀ t ∈ Icc (-τ) τ, φ t z₀ ∈ Ω) (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U))
    (hR_cd : ContDiffOn ℝ 1 R Ω) (hφ0 : ∀ y ∈ U, φ 0 y = y) (hode : ∀ y ∈ U, ∀ t ∈ Icc (-τ) τ,
      φ t y ∈ Ω → HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc (-τ) τ) t)
    (hlin : ∀ t ∈ Icc 0 τ, sigmaMax (NormedSpace.exp (t • A)) = Real.exp (lam * t) ∧
      sigmaMax (NormedSpace.exp ((-t) • A)) = Real.exp (lam * t))
    (hA_bound : ∀ r ∈ Icc 0 τ, ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r) ∧
      ‖NormedSpace.exp (r • (-A))‖ ≤ C_A * Real.exp (lam * r))
    (hDR : ∀ z ∈ Ω, ‖fderiv ℝ R z‖ ≤ K * ‖z‖ ^ ν) (horbit : ∀ s ∈ Icc 0 τ,
      ‖φ s z₀‖ ≤ C₀ * δ * Real.exp (lam * s) ∧ ‖φ (-s) z₀‖ ≤ C₀ * δ * Real.exp (lam * s)) :
    let C_M := C_A * Real.exp (C_A * K * ρ ^ ν / (ν * lam))
    let C_tilde := C_A * C_M * K * C₀ ^ ν / (ν * lam)
    |autoLagrangianBetweenness φ z₀ τ / Real.exp (lam * τ) - 1| ≤
      2 * C_tilde * δ ^ ν * ((Real.exp (ν * lam * τ) - 1) / (ν * lam * τ) - 1) +
        C_tilde ^ 2 * δ ^ (2 * ν) * Real.exp (ν * lam * τ) := by
  intro C_M C_tilde
  have hsub : Icc 0 τ ⊆ Icc (-τ) τ := Icc_subset_Icc_left (neg_nonpos.mpr hτ0.le)
  have hfwd := tangentMap_fwd_duhamel_bound hτ0.le hτ hρ hC_A hK hC₀ hδ hν hlam hS
    (hsub.trans hτS) hU hz₀ hΩ (fun t ht ↦ hφΩ t (hsub ht)) hφ_cd hR_cd hφ0
    (fun y hy t ht hm ↦ (hode y hy t (hsub ht) hm).mono hsub) (fun r hr ↦ (hA_bound r hr).1) hDR
    fun s hs ↦ (horbit s hs).1
  have hbwd := tangentMap_bwd_duhamel_bound hτ0.le hτ hρ hC_A hK hC₀ hδ hν hlam hS hτS hU hz₀
    hΩ hφΩ hφ_cd hR_cd hφ0 hode (fun r hr ↦ (hA_bound r hr).2) hDR fun s hs ↦ (horbit s hs).2
  exact lb_nonlinear_split_bound hτ0 (by positivity) hδ.le hν hlam
    ((continuousOn_fderiv_uncurry_snd hS hU hφ_cd).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨(hsub.trans hτS) hs, hz₀⟩)
    ((continuousOn_fderiv_uncurry_snd hS hU hφ_cd).comp (continuous_neg.continuousOn.prodMk
      continuousOn_const) fun s hs ↦ ⟨hτS ⟨by linarith [hs.2], by linarith [hs.1]⟩, hz₀⟩)
    hlin (fun t ht ↦ (hfwd t ht).2) (fun t ht ↦ (hbwd t ht).2)

/-- Fixed-`τ` asymptotic convergence `B^L(z₀; τ) / e^{λ τ} - 1 = O(δ^ν)` as `δ → 0⁺` (Eq. 299). -/
theorem lb_fixed_time_isBigO {z₀ : ℝ → E} {τ ρ C_A K C₀ ν lam : ℝ} (hτ0 : 0 < τ) (hρ : 0 < ρ)
    (hC_A : 0 ≤ C_A) (hK : 0 ≤ K) (hC₀ : 0 < C₀) (hν : 0 < ν) (hlam : 0 < lam) (hS : IsOpen S)
    (hτS : Icc (-τ) τ ⊆ S) (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U)) (hR_cd : ContDiffOn ℝ 1 R Ω)
    (hφ0 : ∀ y ∈ U, φ 0 y = y) (hode : ∀ y ∈ U, ∀ t ∈ Icc (-τ) τ, φ t y ∈ Ω →
      HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc (-τ) τ) t)
    (hlin : ∀ t ∈ Icc 0 τ, sigmaMax (NormedSpace.exp (t • A)) = Real.exp (lam * t) ∧
      sigmaMax (NormedSpace.exp ((-t) • A)) = Real.exp (lam * t))
    (hA_bound : ∀ r ∈ Icc 0 τ, ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r) ∧
      ‖NormedSpace.exp (r • (-A))‖ ≤ C_A * Real.exp (lam * r))
    (hDR : ∀ z ∈ Ω, ‖fderiv ℝ R z‖ ≤ K * ‖z‖ ^ ν)
    (hz₀_mem : ∀ᶠ δ in 𝓝[>] 0, z₀ δ ∈ U ∧ (∀ t ∈ Icc (-τ) τ, φ t (z₀ δ) ∈ Ω) ∧
      ∀ s ∈ Icc 0 τ, ‖φ s (z₀ δ)‖ ≤ C₀ * δ * Real.exp (lam * s) ∧
        ‖φ (-s) (z₀ δ)‖ ≤ C₀ * δ * Real.exp (lam * s)) :
    (fun δ ↦ autoLagrangianBetweenness φ (z₀ δ) τ / Real.exp (lam * τ) - 1) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ ν) := by
  let C_M := C_A * Real.exp (C_A * K * ρ ^ ν / (ν * lam))
  let C_tilde := C_A * C_M * K * C₀ ^ ν / (ν * lam)
  let C_τ := 2 * C_tilde * ((Real.exp (ν * lam * τ) - 1) / (ν * lam * τ) - 1) +
    C_tilde ^ 2 * Real.exp (ν * lam * τ)
  refine Asymptotics.IsBigO.of_bound C_τ ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hρ (mul_pos hC₀ (Real.exp_pos _)))),
    hz₀_mem] with δ hδ_lt ⟨hzU, hφΩ, horbit⟩
  have hδ : 0 < δ := hδ_lt.1
  have hτ_esc : τ ≤ escapeTimeScale ρ C₀ lam δ := by
    have hlog : lam * τ ≤ Real.log (ρ / (C₀ * δ)) := by
      rw [Real.le_log_iff_exp_le (div_pos hρ (mul_pos hC₀ hδ)), le_div_iff₀ (mul_pos hC₀ hδ)]
      have h1 := hδ_lt.2.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (mul_pos hC₀ (Real.exp_pos _))] at h1; linarith
    rw [escapeTimeScale_def]
    exact (show τ = lam⁻¹ * (lam * τ) by rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]) ▸
      mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hlam).le
  have h2ν : δ ^ (2 * ν) ≤ δ ^ ν := by
    rw [two_mul, Real.rpow_add hδ]; exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hδ.le
      (hδ_lt.2.le.trans (min_le_left _ _)) hν.le) (Real.rpow_nonneg hδ.le _)).trans_eq (mul_one _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hδ ν)]
  exact ((lb_nonlinear_split_bound_of_ode hτ0 hτ_esc hρ hC_A hK hC₀ hδ hν hlam hS hτS hU hzU hΩ
    hφΩ hφ_cd hR_cd hφ0 hode hlin hA_bound hDR horbit).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2ν (sq_nonneg C_tilde))
      (Real.exp_pos _).le))).trans_eq (by dsimp [C_τ]; ring)

end SplitODE
end SplitTimeBound

/-! ### 2. Uniform Logarithmic Escape-Time Flattening Theorem -/
section EscapeTimeFlattening

/-- Elementary bound `δ^ν ≤ (ν ln(1/δ))⁻¹` for `0 < δ < 1` and `0 < ν`. -/
theorem rpow_le_inv_mul_log_inv {δ ν : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hν : 0 < ν) :
    δ ^ ν ≤ (ν * Real.log δ⁻¹)⁻¹ := by
  rw [show δ ^ ν = (Real.exp (ν * Real.log δ⁻¹))⁻¹ by
    rw [← Real.exp_neg, Real.log_inv, mul_neg, neg_neg, mul_comm ν, Real.exp_mul,
      Real.exp_log hδ0]]
  exact inv_anti₀ (mul_pos hν (Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)))
    (by linarith [Real.add_one_le_exp (ν * Real.log δ⁻¹)])

section EscapeTimeTheorems
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : E →L[ℝ] E} {R : E → E} {φ : ℝ → E → E} {S : Set ℝ} {U Ω : Set E}

/-- **Uniform logarithmic escape-time flattening bound (Eq. 320)**:
on `[0, τ_ρ(δ)]`, `|B^L(z₀; τ_ρ(δ)) / exp(λ τ_ρ(δ)) - 1| ≤ C_esc / ln(1/δ)`. -/
theorem lb_escapeTime_bound {z₀ : E} {ρ C_A K C₀ δ ν lam : ℝ} (hρ : 0 < ρ) (hC_A : 0 ≤ C_A)
    (hK : 0 ≤ K) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ_sq : δ ≤ (ρ / C₀) ^ 2)
    (hν : 0 < ν) (hlam : 0 < lam) (hS : IsOpen S)
    (hτS : Icc (-escapeTimeScale ρ C₀ lam δ) (escapeTimeScale ρ C₀ lam δ) ⊆ S) (hU : IsOpen U)
    (hz₀ : z₀ ∈ U) (hΩ : IsOpen Ω)
    (hφΩ : ∀ t ∈ Icc (-escapeTimeScale ρ C₀ lam δ) (escapeTimeScale ρ C₀ lam δ), φ t z₀ ∈ Ω)
    (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U)) (hR_cd : ContDiffOn ℝ 1 R Ω)
    (hφ0 : ∀ y ∈ U, φ 0 y = y)
    (hode : ∀ y ∈ U, ∀ t ∈ Icc (-escapeTimeScale ρ C₀ lam δ) (escapeTimeScale ρ C₀ lam δ),
      φ t y ∈ Ω → HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y))
        (Icc (-escapeTimeScale ρ C₀ lam δ) (escapeTimeScale ρ C₀ lam δ)) t)
    (hlin : ∀ t ∈ Icc 0 (escapeTimeScale ρ C₀ lam δ),
      sigmaMax (NormedSpace.exp (t • A)) = Real.exp (lam * t) ∧
        sigmaMax (NormedSpace.exp ((-t) • A)) = Real.exp (lam * t))
    (hA_bound : ∀ r ∈ Icc 0 (escapeTimeScale ρ C₀ lam δ),
      ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r) ∧
        ‖NormedSpace.exp (r • (-A))‖ ≤ C_A * Real.exp (lam * r))
    (hDR : ∀ z ∈ Ω, ‖fderiv ℝ R z‖ ≤ K * ‖z‖ ^ ν)
    (horbit : ∀ s ∈ Icc 0 (escapeTimeScale ρ C₀ lam δ),
      ‖φ s z₀‖ ≤ C₀ * δ * Real.exp (lam * s) ∧ ‖φ (-s) z₀‖ ≤ C₀ * δ * Real.exp (lam * s)) :
    let τ := escapeTimeScale ρ C₀ lam δ
    let C_M := C_A * Real.exp (C_A * K * ρ ^ ν / (ν * lam))
    let C_tilde := C_A * C_M * K * C₀ ^ ν / (ν * lam)
    let C_esc := (4 * C_tilde + C_tilde ^ 2) * (ρ / C₀) ^ ν / ν
    |autoLagrangianBetweenness φ z₀ τ / Real.exp (lam * τ) - 1| ≤ C_esc / Real.log δ⁻¹ := by
  intro τ C_M C_tilde C_esc
  have hlog_inv : 0 < Real.log δ⁻¹ := Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)
  have hlog_half : (1 / 2 : ℝ) * Real.log δ⁻¹ ≤ Real.log (ρ / (C₀ * δ)) := by
    have hlog_le : Real.log δ ≤ 2 * Real.log (ρ / C₀) :=
      (Real.log_le_log hδ0 hδ_sq).trans_eq (by rw [Real.log_pow]; norm_num)
    rw [show ρ / (C₀ * δ) = (ρ / C₀) / δ by ring,
      Real.log_div (div_pos hρ hC₀).ne' hδ0.ne', Real.log_inv]; linarith
  have hlamτ : lam * τ = Real.log (ρ / (C₀ * δ)) := by
    dsimp [τ]; rw [escapeTimeScale_def, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  have hτ_pos : 0 < τ := by
    dsimp [τ]; rw [escapeTimeScale_def]
    exact mul_pos (inv_pos.mpr hlam) (lt_of_lt_of_le (by positivity) hlog_half)
  have hexp_τ : Real.exp (ν * lam * τ) = (ρ / C₀) ^ ν * (δ ^ ν)⁻¹ := by
    rw [mul_assoc ν, hlamτ, mul_comm ν, Real.exp_mul, Real.exp_log (div_pos hρ (mul_pos hC₀ hδ0)),
      show ρ / (C₀ * δ) = (ρ / C₀) * δ⁻¹ by ring,
      Real.mul_rpow (div_pos hρ hC₀).le (inv_pos.mpr hδ0).le, Real.inv_rpow hδ0.le]
  have hδν_ne : δ ^ ν ≠ 0 := (Real.rpow_pos_of_pos hδ0 ν).ne'
  have h1 : (Real.exp (ν * lam * τ) - 1) / (ν * lam * τ) - 1 ≤
      Real.exp (ν * lam * τ) / (ν * lam * τ) := by
    linarith [div_le_div_of_nonneg_right (sub_le_self (Real.exp (ν * lam * τ)) zero_le_one)
      (mul_pos (mul_pos hν hlam) hτ_pos).le]
  have hterm1 : 2 * C_tilde * δ ^ ν * ((Real.exp (ν * lam * τ) - 1) / (ν * lam * τ) - 1) ≤
      (4 * C_tilde * (ρ / C₀) ^ ν / ν) / Real.log δ⁻¹ :=
    calc 2 * C_tilde * δ ^ ν * ((Real.exp (ν * lam * τ) - 1) / (ν * lam * τ) - 1)
        ≤ 2 * C_tilde * δ ^ ν * (Real.exp (ν * lam * τ) / (ν * lam * τ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * C_tilde * (ρ / C₀) ^ ν / (ν * (lam * τ)) := by
          rw [hexp_τ]; field_simp [hδν_ne, hν.ne', hlam.ne', hτ_pos.ne']
      _ ≤ 2 * C_tilde * (ρ / C₀) ^ ν / (ν * ((1 / 2 : ℝ) * Real.log δ⁻¹)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (hlamτ ▸ hlog_half) hν.le)
      _ = (4 * C_tilde * (ρ / C₀) ^ ν / ν) / Real.log δ⁻¹ := by ring
  have hterm2 : C_tilde ^ 2 * δ ^ (2 * ν) * Real.exp (ν * lam * τ) ≤
      (C_tilde ^ 2 * (ρ / C₀) ^ ν / ν) / Real.log δ⁻¹ := by
    rw [show C_tilde ^ 2 * δ ^ (2 * ν) * Real.exp (ν * lam * τ) =
        C_tilde ^ 2 * (ρ / C₀) ^ ν * δ ^ ν by
      rw [two_mul, Real.rpow_add hδ0, hexp_τ]; field_simp [hδν_ne]]
    exact (mul_le_mul_of_nonneg_left
      (rpow_le_inv_mul_log_inv hδ0 hδ1 hν) (by positivity)).trans_eq
      (by rw [mul_inv, ← mul_assoc]; ring)
  exact ((lb_nonlinear_split_bound_of_ode hτ_pos le_rfl hρ hC_A hK hC₀ hδ0 hν hlam hS hτS hU hz₀
    hΩ hφΩ hφ_cd hR_cd hφ0 hode hlin hA_bound hDR horbit).trans
    (add_le_add hterm1 hterm2)).trans_eq (by dsimp [C_esc]; ring)

/-- Uniform logarithmic escape-time flattening asymptotic `O(1 / ln(1/δ))` and limit `→ 0`
as `δ → 0⁺` (Eqs. 320-324). -/
theorem lb_escapeTime_isBigO_and_tendsto {z₀ : ℝ → E} {ρ C_A K C₀ ν lam : ℝ} (hρ : 0 < ρ)
    (hC_A : 0 ≤ C_A) (hK : 0 ≤ K) (hC₀ : 0 < C₀) (hν : 0 < ν) (hlam : 0 < lam) (hS : IsOpen S)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U))
    (hR_cd : ContDiffOn ℝ 1 R Ω) (hφ0 : ∀ y ∈ U, φ 0 y = y)
    (hlin : ∀ t ≥ 0, sigmaMax (NormedSpace.exp (t • A)) = Real.exp (lam * t) ∧
      sigmaMax (NormedSpace.exp ((-t) • A)) = Real.exp (lam * t))
    (hA_bound : ∀ r ≥ 0, ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r) ∧
      ‖NormedSpace.exp (r • (-A))‖ ≤ C_A * Real.exp (lam * r))
    (hDR : ∀ z ∈ Ω, ‖fderiv ℝ R z‖ ≤ K * ‖z‖ ^ ν)
    (hloc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), let τ := escapeTimeScale ρ C₀ lam δ
      Icc (-τ) τ ⊆ S ∧ z₀ δ ∈ U ∧ (∀ t ∈ Icc (-τ) τ, φ t (z₀ δ) ∈ Ω) ∧
        (∀ y ∈ U, ∀ t ∈ Icc (-τ) τ, φ t y ∈ Ω →
          HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc (-τ) τ) t) ∧
        ∀ s ∈ Icc 0 τ, ‖φ s (z₀ δ)‖ ≤ C₀ * δ * Real.exp (lam * s) ∧
          ‖φ (-s) (z₀ δ)‖ ≤ C₀ * δ * Real.exp (lam * s)) :
    let f := fun δ ↦ autoLagrangianBetweenness φ (z₀ δ) (escapeTimeScale ρ C₀ lam δ) /
      Real.exp (lam * escapeTimeScale ρ C₀ lam δ) - 1
    f =O[𝓝[>] 0] (fun δ ↦ (Real.log δ⁻¹)⁻¹) ∧ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  intro f
  let C_M := C_A * Real.exp (C_A * K * ρ ^ ν / (ν * lam))
  let C_tilde := C_A * C_M * K * C₀ ^ ν / (ν * lam)
  let C_esc := (4 * C_tilde + C_tilde ^ 2) * (ρ / C₀) ^ ν / ν
  have h_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |f δ| ≤ C_esc * (Real.log δ⁻¹)⁻¹ ∧ 0 < Real.log δ⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (sq_pos_of_pos (div_pos hρ hC₀))), hloc]
      with δ hδ ⟨hτS, hzU, hφΩ, hode, horbit⟩
    have hbd := lb_escapeTime_bound hρ hC_A hK hC₀ hδ.1 (hδ.2.trans_le (min_le_left _ _))
      (hδ.2.le.trans (min_le_right _ _)) hν hlam hS hτS hU hzU hΩ hφΩ hφ_cd hR_cd hφ0 hode
      (fun t ht ↦ hlin t ht.1) (fun r hr ↦ hA_bound r hr.1) hDR horbit
    rw [div_eq_mul_inv] at hbd
    exact ⟨hbd, Real.log_pos ((one_lt_inv₀ hδ.1).mpr (hδ.2.trans_le (min_le_left _ _)))⟩
  refine ⟨Asymptotics.IsBigO.of_bound C_esc (h_ev.mono fun δ ⟨hbd, hlog⟩ ↦ ?_),
    tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).const_mul C_esc)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (h_ev.mono fun δ ⟨hbd, _⟩ ↦ by simpa [Real.norm_eq_abs] using hbd)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog)]; exact hbd

end EscapeTimeTheorems
end EscapeTimeFlattening

/-! ### 3. Non-Vacuity Witness on a Perturbed 4D Saddle-Center System -/
section NonvacuityWitness

/-- Skew-symmetric center rotation `(q, p, x, y) ↦ (0, 0, y, -x)` on `SaddleCenterPhase 1`. -/
noncomputable def witnessJ : SaddleCenterPhase 1 →L[ℝ] SaddleCenterPhase 1 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (saddleGeneratorMatrix 0 (fun _ : Fin 1 ↦ 1))
theorem witnessJ_def : witnessJ =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (saddleGeneratorMatrix 0 (fun _ : Fin 1 ↦ 1)) := by
  rw [witnessJ]
@[simp] theorem witnessJ_apply (z : SaddleCenterPhase 1) : witnessJ z =
    mkSaddleCenterPhase 0 0 (fun _ ↦ z (Sum.inr (0, 1))) (fun _ ↦ -z (Sum.inr (0, 0))) := by
  ext i; rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> (try fin_cases j) <;>
    simp [witnessJ_def, saddleGeneratorMatrix_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma norm_witnessJ_le : ‖witnessJ‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_le_iff zero_le_one).mpr fun z ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fintype.sum_prod_type]; nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inl 1))]

/-- 4D linear saddle-center generator operator `A` (`λ = 1, ω = 1`). -/
noncomputable def witnessSaddleOp : SaddleCenterPhase 1 →L[ℝ] SaddleCenterPhase 1 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (saddleGeneratorMatrix 1 (fun _ : Fin 1 ↦ 1))
theorem witnessSaddleOp_def : witnessSaddleOp =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (saddleGeneratorMatrix 1 (fun _ : Fin 1 ↦ 1)) := by
  rw [witnessSaddleOp]
@[simp] theorem witnessSaddleOp_apply (z : SaddleCenterPhase 1) : witnessSaddleOp z =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (saddleGeneratorMatrix 1 (fun _ : Fin 1 ↦ 1)) z := by
  rw [witnessSaddleOp_def]

/-- Smooth bounded-derivative nonlinear center perturbation `R(z)` with `R(0) = 0, DR(0) = 0`. -/
noncomputable def witnessPerturbation (z : SaddleCenterPhase 1) : SaddleCenterPhase 1 :=
  (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) • witnessJ z
theorem witnessPerturbation_def (z : SaddleCenterPhase 1) :
    witnessPerturbation z = (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) • witnessJ z := by rw [witnessPerturbation]

private lemma norm_fderiv_witnessPerturbation_le (z : SaddleCenterPhase 1) :
    ‖fderiv ℝ witnessPerturbation z‖ ≤ 3 * ‖z‖ ^ 2 ∧
      ‖fderiv ℝ witnessPerturbation z‖ ≤ 3 / 2 := by
  set u := ‖z‖ ^ 2; have hu : 0 ≤ u := sq_nonneg _
  set f' := (((1 + u) ^ 2)⁻¹ * 2) • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ _)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (1 + t)⁻¹) ((1 + u) ^ 2)⁻¹ u := by
    have hinv := ((hasDerivAt_id' u).const_add 1).inv (by positivity : 1 + u ≠ 0)
    refine ((hasDerivAt_const u (1 : ℝ)).sub hinv).congr_deriv ?_
    have hne : 1 + u ≠ 0 := by positivity
    field_simp [hne]; ring
  have hsc : HasFDerivAt (fun x : SaddleCenterPhase 1 ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) f' z := by
    refine ((h1.comp_hasFDerivAt z (hasFDerivAt_id z).norm_sq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · have hne : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
      dsimp [Function.comp_def]; field_simp [hne]; ring
    · ext v; simp [f', two_smul]; ring
  have hfd : fderiv ℝ witnessPerturbation z = (u / (1 + u)) • witnessJ +
      f'.smulRight (witnessJ z) := ((hsc.smul witnessJ.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (witnessPerturbation_def x).symm)).fderiv
  have hJz : ‖witnessJ z‖ ≤ ‖z‖ := (witnessJ.le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right norm_witnessJ_le (norm_nonneg z)).trans_eq (one_mul _))
  have hinner : ‖(innerSL ℝ z).comp (ContinuousLinearMap.id ℝ (SaddleCenterPhase 1))‖ ≤ ‖z‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
  have ht2 : ‖f'.smulRight (witnessJ z)‖ ≤ 2 * u / (1 + u) ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (((1 + u) ^ 2)⁻¹ * 2) *
          ‖(innerSL ℝ z).comp (ContinuousLinearMap.id ℝ (SaddleCenterPhase 1))‖ * ‖witnessJ z‖
        ≤ (((1 + u) ^ 2)⁻¹ * 2) * ‖z‖ * ‖z‖ := by gcongr
      _ = 2 * u / (1 + u) ^ 2 := by dsimp [u]; ring
  have hsum : ‖fderiv ℝ witnessPerturbation z‖ ≤ u / (1 + u) + 2 * u / (1 + u) ^ 2 := by
    rw [hfd]; refine (norm_add_le _ _).trans (add_le_add ?_ ht2)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left norm_witnessJ_le (by positivity)).trans_eq (mul_one _)
  refine ⟨hsum.trans ((add_le_add (div_le_self hu (le_add_of_nonneg_right hu))
      (div_le_self (by positivity) (by nlinarith [sq_nonneg u]))).trans_eq (by ring)), ?_⟩
  have : 2 * u / (1 + u) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (u - 1)]
  linarith [(div_le_one (by positivity : 0 < 1 + u)).mpr (le_add_of_nonneg_left zero_le_one)]

private lemma contDiff_witnessPerturbation : ContDiff ℝ 1 witnessPerturbation :=
  (show witnessPerturbation = fun x ↦ (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) • witnessJ x from
    funext witnessPerturbation_def) ▸ ((contDiff_norm_sq ℝ).div
    (contDiff_const.add (contDiff_norm_sq ℝ)) fun x ↦ ne_of_gt
      (by positivity : 0 < 1 + ‖x‖ ^ 2)).smul witnessJ.contDiff

theorem lipschitzWith_witness_vf :
    LipschitzWith (‖witnessSaddleOp‖₊ + 3 / 2)
      (fun z ↦ witnessSaddleOp z + witnessPerturbation z) :=
  witnessSaddleOp.lipschitzWith.add (lipschitzWith_of_nnNorm_fderiv_le
    (contDiff_witnessPerturbation.differentiable one_ne_zero) fun z ↦ by
      exact_mod_cast (norm_fderiv_witnessPerturbation_le z).2)

/-- Global `C¹` flow of the nonlinearly perturbed 4D saddle-center vector field `A + R`. -/
noncomputable def witnessFlow : Flow ℝ (SaddleCenterPhase 1) :=
  TauCeti.flowOfLipschitz (fun z ↦ witnessSaddleOp z + witnessPerturbation z)
    lipschitzWith_witness_vf
theorem witnessFlow_def : witnessFlow = TauCeti.flowOfLipschitz
    (fun z ↦ witnessSaddleOp z + witnessPerturbation z) lipschitzWith_witness_vf := by
  rw [witnessFlow]
@[simp] theorem witnessFlow_apply (t : ℝ) (z : SaddleCenterPhase 1) : witnessFlow t z =
    TauCeti.flowOfLipschitz (fun w ↦ witnessSaddleOp w + witnessPerturbation w)
      lipschitzWith_witness_vf t z := by rw [witnessFlow_def]

private lemma witnessFlow_norm_le (z : SaddleCenterPhase 1) (t : ℝ) :
    ‖witnessFlow t z‖ ≤ ‖z‖ * Real.exp |t| := by
  have hflow (s : ℝ) : HasDerivAt (fun r ↦ witnessFlow r z)
      (witnessSaddleOp (witnessFlow s z) + witnessPerturbation (witnessFlow s z)) s := by
    simpa only [witnessFlow_apply] using
      TauCeti.hasDerivAt_flowOfLipschitz lipschitzWith_witness_vf z s
  have hcoord i (s : ℝ) : HasDerivAt (fun r ↦ witnessFlow r z i)
      ((witnessSaddleOp (witnessFlow s z) + witnessPerturbation (witnessFlow s z)) i) s :=
    (EuclideanSpace.proj i :
      SaddleCenterPhase 1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hflow s)
  have hA_c (w : SaddleCenterPhase 1) : witnessSaddleOp w (Sum.inl 0) = w (Sum.inl 0) ∧
      witnessSaddleOp w (Sum.inl 1) = -w (Sum.inl 1) ∧ witnessSaddleOp w (Sum.inr (0, 0)) =
      w (Sum.inr (0, 1)) ∧ witnessSaddleOp w (Sum.inr (0, 1)) = -w (Sum.inr (0, 0)) := by
    simp [witnessSaddleOp_apply, saddleGeneratorMatrix_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hR_c (w : SaddleCenterPhase 1) : witnessPerturbation w (Sum.inl 0) = 0 ∧
      witnessPerturbation w (Sum.inl 1) = 0 ∧ witnessPerturbation w (Sum.inr (0, 0)) =
      (‖w‖ ^ 2 / (1 + ‖w‖ ^ 2)) * w (Sum.inr (0, 1)) ∧ witnessPerturbation w (Sum.inr (0, 1)) =
      -(‖w‖ ^ 2 / (1 + ‖w‖ ^ 2)) * w (Sum.inr (0, 0)) := by
    rw [witnessPerturbation_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [PiLp.smul_apply, smul_eq_mul]
  let N2 (s : ℝ) : ℝ := ‖witnessFlow s z‖ ^ 2
  have hN2 (s : ℝ) : N2 s = witnessFlow s z (Sum.inl 0) ^ 2 + witnessFlow s z (Sum.inl 1) ^ 2 +
      witnessFlow s z (Sum.inr (0, 0)) ^ 2 + witnessFlow s z (Sum.inr (0, 1)) ^ 2 := by
    simp [N2, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fintype.sum_prod_type]; ring
  have hN2_d (s : ℝ) : HasDerivAt N2
      (2 * (witnessFlow s z (Sum.inl 0) ^ 2 - witnessFlow s z (Sum.inl 1) ^ 2)) s := by
    refine ((((((hcoord (Sum.inl 0) s).pow 2).add ((hcoord (Sum.inl 1) s).pow 2)).add
      ((hcoord (Sum.inr (0, 0)) s).pow 2)).add ((hcoord (Sum.inr (0, 1)) s).pow 2)
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall hN2)).congr_deriv ?_
    simp only [PiLp.add_apply, (hA_c _).1, (hA_c _).2.1, (hA_c _).2.2.1, (hA_c _).2.2.2,
      (hR_c _).1, (hR_c _).2.1, (hR_c _).2.2.1, (hR_c _).2.2.2]; ring
  have hN2_0 : N2 0 = ‖z‖ ^ 2 := by simp [N2, witnessFlow_apply]
  have hsq_le : N2 t ≤ ‖z‖ ^ 2 * Real.exp (2 * |t|) := by
    rcases le_total 0 t with ht | ht
    · have hanti : N2 t * Real.exp (-2 * t) ≤ N2 0 * Real.exp (-2 * 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (f' := fun s ↦ 2 * ((witnessFlow s z (Sum.inl 0) ^ 2 -
            witnessFlow s z (Sum.inl 1) ^ 2) - N2 s) * Real.exp (-2 * s))
          (fun s _ ↦ ((hN2_d s).continuousAt.mul (by fun_prop)).continuousWithinAt)
          (fun s _ ↦ (((hN2_d s).mul (((hasDerivAt_id' s).const_mul (-2)).exp)).congr_deriv
            (by ring)).hasDerivWithinAt)
          (fun s _ ↦ by
            rw [hN2 s]; nlinarith [Real.exp_pos (-2 * s), sq_nonneg (witnessFlow s z (Sum.inl 1)),
              sq_nonneg (witnessFlow s z (Sum.inr (0, 0))),
              sq_nonneg (witnessFlow s z (Sum.inr (0, 1)))]) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      rw [mul_zero, Real.exp_zero, mul_one, hN2_0] at hanti
      have h1 := mul_le_mul_of_nonneg_right hanti (Real.exp_pos (2 * t)).le
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h1
      exact h1.trans_eq (by rw [abs_of_nonneg ht])
    · have hmono : N2 t * Real.exp (2 * t) ≤ N2 0 * Real.exp (2 * 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 0)
          (f' := fun s ↦ 2 * ((witnessFlow s z (Sum.inl 0) ^ 2 -
            witnessFlow s z (Sum.inl 1) ^ 2) + N2 s) * Real.exp (2 * s))
          (fun s _ ↦ ((hN2_d s).continuousAt.mul (by fun_prop)).continuousWithinAt)
          (fun s _ ↦ (((hN2_d s).mul (((hasDerivAt_id' s).const_mul 2).exp)).congr_deriv
            (by ring)).hasDerivWithinAt)
          (fun s _ ↦ by
            rw [hN2 s]; nlinarith [Real.exp_pos (2 * s), sq_nonneg (witnessFlow s z (Sum.inl 0)),
              sq_nonneg (witnessFlow s z (Sum.inr (0, 0))),
              sq_nonneg (witnessFlow s z (Sum.inr (0, 1)))]) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      rw [mul_zero, Real.exp_zero, mul_one, hN2_0] at hmono
      have h1 := mul_le_mul_of_nonneg_right hmono (Real.exp_pos (-2 * t)).le
      rw [mul_assoc, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero, mul_one]
        at h1
      exact h1.trans_eq (by rw [abs_of_nonpos ht]; ring_nf)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <|
    hsq_le.trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)

/-- **Non-vacuity witness** showing all hypotheses of `lb_escapeTime_isBigO_and_tendsto` hold
jointly on a genuinely nonlinear (`R ≠ 0`, `R 0 = 0`, `DR(0) = 0`, active along `z₀ δ`) `C¹`
perturbation of the 4D saddle-center system. -/
theorem nonlinearEstimate_nonvacuity_witness :
    let R := witnessPerturbation
    let φ := ⇑witnessFlow
    let z₀ : ℝ → SaddleCenterPhase 1 :=
      fun δ ↦ mkSaddleCenterPhase (δ / 2) 0 (fun _ ↦ δ / 2) (fun _ ↦ 0)
    R ≠ 0 ∧ R 0 = 0 ∧ fderiv ℝ R 0 = 0 ∧
      (∀ δ > 0, 0 < ‖z₀ δ‖ ∧ ‖z₀ δ‖ ≤ δ ∧ R (z₀ δ) ≠ 0) ∧
      (let f := fun δ ↦ autoLagrangianBetweenness φ (z₀ δ) (escapeTimeScale 1 1 1 δ) /
          Real.exp (1 * escapeTimeScale 1 1 1 δ) - 1;
        f =O[𝓝[>] 0] (fun δ ↦ (Real.log δ⁻¹)⁻¹) ∧ Tendsto f (𝓝[>] 0) (𝓝 0)) := by
  intro R φ z₀; let A := witnessSaddleOp
  have hR_nz : R ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun g : SaddleCenterPhase 1 → SaddleCenterPhase 1 ↦
      g (mkSaddleCenterPhase 0 0 (fun _ ↦ 1) (fun _ ↦ 0)) (Sum.inr (0, 1))) h0
    simp [R, witnessPerturbation_def, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type] at hz
  have hz₀_prop : ∀ δ > 0, 0 < ‖z₀ δ‖ ∧ ‖z₀ δ‖ ≤ δ ∧ R (z₀ δ) ≠ 0 := fun δ hδ ↦ by
    have hsq : ‖z₀ δ‖ ^ 2 = (δ / 2) ^ 2 + (δ / 2) ^ 2 := by
      simp [z₀, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fintype.sum_prod_type]
    have hpos : 0 < ‖z₀ δ‖ := norm_pos_iff.mpr fun h ↦ by
      have : (δ / 2) ^ 2 + (δ / 2) ^ 2 = 0 := by simpa [h] using hsq.symm
      nlinarith
    have hRz : R (z₀ δ) ≠ 0 := fun h ↦ by
      have hz := congrArg (fun w : SaddleCenterPhase 1 ↦ w (Sum.inr (0, 1))) h
      dsimp only [R] at hz; rw [witnessPerturbation_def, PiLp.smul_apply, smul_eq_mul,
        witnessJ_apply, mkSaddleCenterPhase_inr_one, PiLp.zero_apply, hsq] at hz
      dsimp only [z₀] at hz; rw [mkSaddleCenterPhase_inr_zero] at hz
      linarith [(by positivity : 0 < (((δ / 2) ^ 2 + (δ / 2) ^ 2) /
        (1 + ((δ / 2) ^ 2 + (δ / 2) ^ 2))) * (δ / 2))]
    exact ⟨hpos, (sq_le_sq₀ (norm_nonneg _) hδ.le).mp (by rw [hsq]; nlinarith), hRz⟩
  have hlin : ∀ t ≥ 0, sigmaMax (NormedSpace.exp (t • A)) = Real.exp (1 * t) ∧
      sigmaMax (NormedSpace.exp ((-t) • A)) = Real.exp (1 * t) := by
    have hAv (w : SaddleCenterPhase 1) :
        linearSaddleVectorField 1 (fun _ : Fin 1 ↦ 1) w = A w := by
      ext i; rcases i with i | ⟨j, i⟩ <;> fin_cases i <;> (try fin_cases j) <;>
        simp [A, witnessSaddleOp_apply, saddleGeneratorMatrix_def, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hexp_dir (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
        NormedSpace.exp ((ε * t) • A) = linearSaddleOp 1 (fun _ : Fin 1 ↦ 1) (ε * t) :=
      ContinuousLinearMap.ext fun z ↦ by
        let φz s := linearSaddleFlow 1 (fun _ : Fin 1 ↦ 1) (ε * s) z
        have hd (r : ℝ) : HasDerivAt φz ((ε • A) (φz r)) r :=
          (((hasDerivAt_linearSaddleFlow 1 (fun _ : Fin 1 ↦ 1) z (ε * r)).congr_deriv
            (hAv _)).scomp r ((hasDerivAt_id' r).const_mul ε)).congr_deriv (by simp [φz])
        rw [show (ε * t) • A = t • (ε • A) by rw [mul_comm, smul_smul]]
        simpa [φz, linearSaddleFlow_apply, linearSaddleOp_zero] using
          (ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt (A := ε • A)
            (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
            (fun r _ ↦ (hd r).hasDerivWithinAt) ht).symm
    intro t ht
    rw [show t • A = (1 * t) • A by rw [one_mul], show (-t) • A = (-1 * t) • A by ring_nf,
      hexp_dir 1 ht, hexp_dir (-1) ht, sigmaMax_linearSaddleOp zero_le_one,
      sigmaMax_linearSaddleOp zero_le_one]; simp [abs_of_nonneg ht]
  have hA_bd : ∀ r ≥ 0, ‖NormedSpace.exp (r • A)‖ ≤ 1 * Real.exp (1 * r) ∧
      ‖NormedSpace.exp (r • (-A))‖ ≤ 1 * Real.exp (1 * r) := fun r hr ↦ by
    have hl := hlin r hr; rw [sigmaMax_def, sigmaMax_def] at hl
    rw [smul_neg, ← neg_smul, hl.1, hl.2, one_mul, one_mul]; exact ⟨le_rfl, le_rfl⟩
  have hloc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), let τ := escapeTimeScale 1 1 1 δ
      Icc (-τ) τ ⊆ univ ∧ z₀ δ ∈ univ ∧ (∀ t ∈ Icc (-τ) τ, φ t (z₀ δ) ∈ univ) ∧
        (∀ y ∈ univ, ∀ t ∈ Icc (-τ) τ, φ t y ∈ univ →
          HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc (-τ) τ) t) ∧
        ∀ s ∈ Icc 0 τ, ‖φ s (z₀ δ)‖ ≤ 1 * δ * Real.exp (1 * s) ∧
          ‖φ (-s) (z₀ δ)‖ ≤ 1 * δ * Real.exp (1 * s) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    refine ⟨subset_univ _, mem_univ _, fun _ _ ↦ mem_univ _, fun y _ t _ _ ↦ ?_, fun s hs ↦ ?_⟩
    · dsimp only [φ, A, R]; simpa only [witnessFlow_apply] using
        (TauCeti.hasDerivAt_flowOfLipschitz lipschitzWith_witness_vf y t).hasDerivWithinAt
          (s := Icc (-escapeTimeScale 1 1 1 δ) (escapeTimeScale 1 1 1 δ))
    · have hf := (witnessFlow_norm_le (z₀ δ) s).trans
        (mul_le_mul_of_nonneg_right (hz₀_prop δ hδ).2.1 (Real.exp_pos _).le)
      have hb := (witnessFlow_norm_le (z₀ δ) (-s)).trans
        (mul_le_mul_of_nonneg_right (hz₀_prop δ hδ).2.1 (Real.exp_pos _).le)
      rw [abs_of_nonneg hs.1] at hf; rw [abs_neg, abs_of_nonneg hs.1] at hb
      dsimp only [φ]; simpa only [one_mul] using ⟨hf, hb⟩
  exact ⟨hR_nz, by simp [R, witnessPerturbation_def], norm_eq_zero.mp <| le_antisymm
      (by simpa using (norm_fderiv_witnessPerturbation_le 0).1) (norm_nonneg _),
    hz₀_prop, lb_escapeTime_isBigO_and_tendsto (K := 3) (ν := 2) one_pos zero_le_one (by norm_num)
      one_pos (by norm_num) one_pos isOpen_univ isOpen_univ isOpen_univ
      (by simpa [φ, witnessFlow_def] using (TauCeti.contDiff_flowOfLipschitz 0 _
        lipschitzWith_witness_vf (A.contDiff.add contDiff_witnessPerturbation)).contDiffOn)
      contDiff_witnessPerturbation.contDiffOn (fun y _ ↦ by simp [φ, witnessFlow_def]) hlin hA_bd
      (fun z _ ↦ (norm_fderiv_witnessPerturbation_le z).1.trans_eq
        (by rw [← Real.rpow_two])) hloc⟩

end NonvacuityWitness
end Papers.arxiv_2609_14378
