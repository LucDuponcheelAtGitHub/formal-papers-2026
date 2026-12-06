module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiya Sakabe, "Nesterov's accelerated
   gradient for unbounded convex functions finds the minimum-norm point in the dual space",
   arXiv:2602.08618, https://arxiv.org/abs/2602.08618v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_08618.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primal-Based Continuous-Time Analysis of the NAG ODE

Formalizes Section 4.3 of Keiya Sakabe, *"Nesterov's
Accelerated Gradient for Unbounded Convex Functions Finds the Minimum-Norm Point in the Dual
Space"* (`arXiv:2602.08618`), under standard Lean axioms.

## Main declarations

* `hasDerivWithinAt_nag_right_zero`, `hasDerivWithinAt_nagPrimalEnergy`,
  `contDiffOn_nagPrimalEnergy`, `hasDerivWithinAt_nagPrimalEnergy_le`,
  `antitoneOn_nagPrimalEnergy`: `C^1([0, ∞))` regularity, time derivative, and monotonicity of
  `nagPrimalEnergy` for `r = 2`.
* `shiftedObj_nag_le`, `tendsto_shiftedObj_nag`, `tendsto_shiftedObj_nag_atBot`,
  `tendsto_shiftedObj_nag_ereal`, `tendsto_grad_nag_of_hasMinNormPoint`: `O(t^{-2})` shifted
  objective convergence and gradient convergence corollary.
* `nag_two_sq_x_eq_integral`, `nagVelDual_eq_integral`, `nagVelDual_mem_dualDomain_of_r_two`,
  `norm_nag_z_add_sq_le`, `norm_nagVelDual_sub_minNormPoint_sq_le`,
  `norm_nagVelDual_sq_sub_minNormPoint_sq_le`: weak primal-based convergence bounds for `p(t)`
  when `r = 2` (`\label{prop:weak}` (a)–(c)).
* `norm_nagDispDual_sub_minNormPoint_sq_le_two`: improved `128 D_f(x_0, p⋆) / (9 t^2)` rate for
  `q(t)` when `r = 2`.

## Source correspondence

* `main.tex`: Section 4.3 (`\label{subsec:continuous-analog}`,
  L890–L1054).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace intervalIntegral

namespace Papers.arxiv_2602_08618

/-! ### Continuous Primal Energy Lemma (`dfn:Lyapunov_continuous`, `lem:energy_continuous`) -/

section ContinuousPrimalEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At `t = 0`, any `C^1([0, ∞))` solution `(x, z)` to the NAG ODE satisfies right-derivative
`z'_+(0) = 0` and `(d/dt)|_{t=0^+} ((t^2 / 2)(g(x(t)) - g(w))) = 0`. -/
theorem hasDerivWithinAt_nag_right_zero {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f r x₀ x z) (w : E) :
    HasDerivWithinAt z 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ (t ^ 2 / 2) * (shiftedObj f (x t) - shiftedObj f w))
        0 (Ici 0) 0 := by
  rcases isNagSol_iff.mp hsol with ⟨hx_cd, hz_cd, _, _, _, hzd⟩
  have hz_diff : DifferentiableOn ℝ z (Ici 0) := hz_cd.differentiableOn (by simp)
  have hz'_cont : ContinuousOn (derivWithin z (Ici 0)) (Ici 0) :=
    hz_cd.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  let gz : ℝ → E := fun s ↦ -(s / r) • gradient f (x s)
  have hgz_cont : ContinuousOn gz (Ici 0) :=
    ((continuousOn_id.div_const r).neg).smul
      (hf.continuous_grad.comp_continuousOn hx_cd.continuousOn)
  have hlim_z' : Tendsto (derivWithin z (Ici 0)) (𝓝[>] 0) (𝓝 (derivWithin z (Ici 0) 0)) :=
    (hz'_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlim_gz : Tendsto gz (𝓝[>] 0) (𝓝 (gz 0)) :=
    (hgz_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have heq_Ioi : (derivWithin z (Ici 0)) =ᶠ[𝓝[>] 0] gz := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    exact (hzd s hs_pos).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) s hs_pos.le)
  have hz0_eq : derivWithin z (Ici 0) 0 = 0 := by
    have h := tendsto_nhds_unique (hlim_z'.congr' heq_Ioi) hlim_gz
    simpa [gz] using h
  have hz_deriv0 : HasDerivWithinAt z 0 (Ici 0) 0 := by
    simpa [hz0_eq] using (hz_diff 0 self_mem_Ici).hasDerivWithinAt
  have hval_deriv0 :
      HasDerivWithinAt (fun t ↦ (t ^ 2 / 2) * (shiftedObj f (x t) - shiftedObj f w))
        0 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hIci_diff : (Ici (0 : ℝ) \ {0}) = Ioi 0 := by
      ext t
      simp [lt_iff_le_and_ne, ne_comm]
    rw [hIci_diff]
    let q : ℝ → ℝ := fun t ↦ (t / 2) * (shiftedObj f (x t) - shiftedObj f w)
    have hq_cont : ContinuousWithinAt q (Ioi 0) 0 := by
      have hg_cont : ContinuousWithinAt (fun t ↦ shiftedObj f (x t) - shiftedObj f w)
          (Ici 0) 0 :=
        ((hf.shiftedObj_isSmoothConvex.continuous.comp_continuousOn hx_cd.continuousOn)
          0 self_mem_Ici).sub continuousWithinAt_const
      have hmul : ContinuousWithinAt q (Ici 0) 0 :=
        ((continuousOn_id.div_const 2) 0 self_mem_Ici).mul hg_cont
      exact hmul.mono Ioi_subset_Ici_self
    have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 0) := by
      simpa [q] using hq_cont.tendsto
    refine hq_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    rw [slope_def_field]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_mul, q]
    field_simp
  exact ⟨hz_deriv0, hval_deriv0⟩

private def nagEnergyDeriv (f : E → ℝ) (x : ℝ → E) (w : E) (t : ℝ) : ℝ :=
  t * (shiftedObj f (x t) - shiftedObj f w +
      ⟪gradient (shiftedObj f) (x t), w - x t⟫_ℝ) -
    (t ^ 3 / 4) * ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ

private lemma nagEnergyDeriv_continuousOn {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (w : E) :
    ContinuousOn (nagEnergyDeriv f x w) (Ici 0) := by
  have hx_cont : ContinuousOn x (Ici 0) := (isNagSol_iff.mp hsol).1.continuousOn
  have hg_cont : ContinuousOn (fun t ↦ shiftedObj f (x t)) (Ici 0) :=
    hf.shiftedObj_isSmoothConvex.continuous.comp_continuousOn hx_cont
  have hgrad_cont : ContinuousOn (fun t ↦ gradient (shiftedObj f) (x t)) (Ici 0) :=
    hf.shiftedObj_isSmoothConvex.continuous_grad.comp_continuousOn hx_cont
  have h1 : ContinuousOn (fun t ↦ shiftedObj f (x t) - shiftedObj f w +
      ⟪gradient (shiftedObj f) (x t), w - x t⟫_ℝ) (Ici 0) :=
    (hg_cont.sub continuousOn_const).add (hgrad_cont.inner (continuousOn_const.sub hx_cont))
  have h2 : ContinuousOn (fun t : ℝ ↦ (t ^ 3 / 4) *
      ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ) (Ici 0) :=
    ((continuousOn_id.pow 3).div_const 4).mul (hgrad_cont.inner continuousOn_const)
  exact (continuousOn_id.mul h1).sub h2

/-- **Time derivative of the primal continuous energy**:
for all `w : E` and `t ≥ 0` (including `t = 0`),
`𝒱_w'(t) = t (g(x(t)) - g(w) + ⟪∇g(x(t)), w - x(t)⟫) - (t^3 / 4) ⟪∇g(x(t)), p⋆⟫`. -/
theorem hasDerivWithinAt_nagPrimalEnergy {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (w : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (nagPrimalEnergy f x z w)
      (t * (shiftedObj f (x t) - shiftedObj f w +
          ⟪gradient (shiftedObj f) (x t), w - x t⟫_ℝ) -
        (t ^ 3 / 4) * ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ)
      (Ici 0) t := by
  rcases isNagSol_iff.mp hsol with ⟨_, _, _, _, hxd, hzd⟩
  obtain ⟨hz_deriv0, hval_deriv0⟩ := hasDerivWithinAt_nag_right_zero hf hsol w
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hq_deriv0 :
        HasDerivWithinAt (fun s : ℝ ↦ (s ^ 2 / 4) • minNormPoint f) 0 (Ici 0) 0 := by
      have hd := ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4).smul_const (minNormPoint f)
      exact (hd.congr_deriv (by simp)).hasDerivWithinAt
    have hu_deriv0 :
        HasDerivWithinAt (fun s : ℝ ↦ z s + (s ^ 2 / 4) • minNormPoint f - w) 0 (Ici 0) 0 := by
      simpa using (hz_deriv0.add hq_deriv0).sub_const w
    have hnorm0 :
        HasDerivWithinAt (fun s : ℝ ↦ ‖z s + (s ^ 2 / 4) • minNormPoint f - w‖ ^ 2)
          0 (Ici 0) 0 := by
      have hinn :
          HasDerivWithinAt
            (fun s : ℝ ↦ ⟪z s + (s ^ 2 / 4) • minNormPoint f - w,
              z s + (s ^ 2 / 4) • minNormPoint f - w⟫_ℝ)
            0 (Ici 0) 0 :=
        (hu_deriv0.inner ℝ hu_deriv0).congr_deriv (by simp)
      exact hinn.congr (fun s _ ↦ (real_inner_self_eq_norm_sq _).symm)
        (real_inner_self_eq_norm_sq _).symm
    have hsum := hval_deriv0.add hnorm0
    refine (hsum.congr (fun s _ ↦ nagPrimalEnergy_def f x z w s)
      (nagPrimalEnergy_def f x z w 0)).congr_deriv ?_
    simp
  · have hxd_t := hxd t ht_pos
    have hzd_t := hzd t ht_pos
    have hgx_d : HasDerivAt (fun s ↦ shiftedObj f (x s) - shiftedObj f w)
        ((2 / t) * ⟪gradient (shiftedObj f) (x t), z t - x t⟫_ℝ) t := by
      have hd :=
        ((hf.shiftedObj_isSmoothConvex.hasFDerivAt (x t)).comp_hasDerivAt t hxd_t).sub_const
          (shiftedObj f w)
      simpa [real_inner_smul_right] using hd
    have hpow_d : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have hd := (hasDerivAt_pow 2 t).div_const 2
      exact hd.congr_deriv (by ring)
    have hval_d : HasDerivAt (fun s ↦ (s ^ 2 / 2) * (shiftedObj f (x s) - shiftedObj f w))
        (t * (shiftedObj f (x t) - shiftedObj f w) +
          (t ^ 2 / 2) * ((2 / t) * ⟪gradient (shiftedObj f) (x t), z t - x t⟫_ℝ)) t :=
      hpow_d.mul hgx_d
    have hq_d : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 4) • minNormPoint f)
        ((t / 2) • minNormPoint f) t := by
      have hd := ((hasDerivAt_pow 2 t).div_const 4).smul_const (minNormPoint f)
      exact hd.congr_deriv (by ring_nf)
    have hu_d : HasDerivAt (fun s : ℝ ↦ z s + (s ^ 2 / 4) • minNormPoint f - w)
        (-(t / 2) • gradient (shiftedObj f) (x t)) t := by
      have hd := (hzd_t.add hq_d).sub_const w
      refine hd.congr_deriv ?_
      rw [hf.gradient_shiftedObj (x t)]
      simp only [neg_smul, smul_sub]
      abel
    have hnorm_d :
        HasDerivAt (fun s : ℝ ↦ ‖z s + (s ^ 2 / 4) • minNormPoint f - w‖ ^ 2)
          (2 * ⟪z t + (t ^ 2 / 4) • minNormPoint f - w,
            -(t / 2) • gradient (shiftedObj f) (x t)⟫_ℝ) t := by
      have hinn :
          HasDerivAt
            (fun s : ℝ ↦ ⟪z s + (s ^ 2 / 4) • minNormPoint f - w,
              z s + (s ^ 2 / 4) • minNormPoint f - w⟫_ℝ)
            (2 * ⟪z t + (t ^ 2 / 4) • minNormPoint f - w,
              -(t / 2) • gradient (shiftedObj f) (x t)⟫_ℝ) t :=
        (hu_d.inner ℝ hu_d).congr_deriv (by
          rw [real_inner_comm (-(t / 2) • gradient (shiftedObj f) (x t))]
          ring)
      exact hinn.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq _).symm)
    have hsum := (hval_d.add hnorm_d).hasDerivWithinAt (s := Ici 0)
    refine (hsum.congr (fun s _ ↦ nagPrimalEnergy_def f x z w s)
      (nagPrimalEnergy_def f x z w t)).congr_deriv ?_
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have h1 : (t ^ 2 / 2) * ((2 / t) * ⟪gradient (shiftedObj f) (x t), z t - x t⟫_ℝ) =
        t * ⟪gradient (shiftedObj f) (x t), z t - x t⟫_ℝ := by
      field_simp
    have h2 : 2 * ⟪z t + (t ^ 2 / 4) • minNormPoint f - w,
          -(t / 2) • gradient (shiftedObj f) (x t)⟫_ℝ =
        -t * ⟪gradient (shiftedObj f) (x t), z t - w⟫_ℝ -
          (t ^ 3 / 4) * ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ := by
      rw [real_inner_smul_right]
      rw [real_inner_comm]
      have hsplit : z t + (t ^ 2 / 4) • minNormPoint f - w =
          (z t - w) + (t ^ 2 / 4) • minNormPoint f := by abel
      rw [hsplit, inner_add_right, real_inner_smul_right]
      ring
    have h3 : ⟪gradient (shiftedObj f) (x t), z t - x t⟫_ℝ -
        ⟪gradient (shiftedObj f) (x t), z t - w⟫_ℝ =
        ⟪gradient (shiftedObj f) (x t), w - x t⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [h1, h2]
    linear_combination t * h3

/-- **Continuous differentiability of the primal energy**:
`nagPrimalEnergy f x z w` is `C^1([0, ∞))`. -/
theorem contDiffOn_nagPrimalEnergy {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {x₀ : E}
    {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (w : E) :
    ContDiffOn ℝ 1 (nagPrimalEnergy f x z w) (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hasDerivWithinAt_nagPrimalEnergy hf hsol w ht).differentiableWithinAt,
    (nagEnergyDeriv_continuousOn hf hsol w).congr fun t ht ↦ ?_⟩
  exact (hasDerivWithinAt_nagPrimalEnergy hf hsol w ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)

private lemma nagEnergyDeriv_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (x : ℝ → E) (w : E) {t : ℝ} (ht : 0 ≤ t) :
    nagEnergyDeriv f x w t ≤
        -(t ^ 3 / 4) * ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ ∧
      -(t ^ 3 / 4) * ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ ≤ 0 := by
  have hconv : shiftedObj f (x t) - shiftedObj f w +
      ⟪gradient (shiftedObj f) (x t), w - x t⟫_ℝ ≤ 0 := by
    linarith [hf.shiftedObj_isSmoothConvex.add_inner_le (x t) w]
  have h1 : t * (shiftedObj f (x t) - shiftedObj f w +
      ⟪gradient (shiftedObj f) (x t), w - x t⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht hconv
  have h2 : -(t ^ 3 / 4) * ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ ≤ 0 := by
    have hgrad := hf.inner_grad_shiftedObj_minNormPoint_nonneg (x t)
    have ht3 : 0 ≤ t ^ 3 / 4 := by positivity
    nlinarith
  dsimp only [nagEnergyDeriv]
  exact ⟨by linarith, h2⟩

/-- **Derivative upper bound for the primal energy**:
`𝒱_w'(t) ≤ -(t^3 / 4) ⟪∇g(x(t)), p⋆⟫ ≤ 0` for all `t ≥ 0`. -/
theorem hasDerivWithinAt_nagPrimalEnergy_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (w : E) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (nagPrimalEnergy f x z w) (Ici 0) t ≤
        -(t ^ 3 / 4) * ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ ∧
      -(t ^ 3 / 4) * ⟪gradient (shiftedObj f) (x t), minNormPoint f⟫_ℝ ≤ 0 := by
  rw [(hasDerivWithinAt_nagPrimalEnergy hf hsol w ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)]
  exact nagEnergyDeriv_le hf x w ht

/-- **Monotonicity of the primal energy**:
`nagPrimalEnergy f x z w` is antitone on `[0, ∞)` for every `w : E`. -/
theorem antitoneOn_nagPrimalEnergy {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {x₀ : E}
    {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (w : E) :
    AntitoneOn (nagPrimalEnergy f x z w) (Ici 0) := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (nagPrimalEnergy f x z w) (nagEnergyDeriv f x w t) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_nagPrimalEnergy hf hsol w ht
  have hcont : ContinuousOn (nagPrimalEnergy f x z w) (Ici 0) := fun t ht ↦
    (hderiv t ht).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (f' := nagEnergyDeriv f x w) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hderiv t ht.le).mono interior_subset
  · rw [interior_Ici] at ht
    have hle := nagEnergyDeriv_le hf x w ht.le
    exact hle.1.trans hle.2

end ContinuousPrimalEnergy

/-! ### Value and Gradient Convergence (`prop:NAG_value_continuous`) -/

section ContinuousPrimalValue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Shifted-objective convergence rate**:
`g(x(t)) ≤ g(w) + 2 ‖w - x₀‖^2 / t^2` for all `w : E` and `t > 0`. -/
theorem shiftedObj_nag_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {x₀ : E}
    {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (w : E) {t : ℝ} (ht : 0 < t) :
    shiftedObj f (x t) ≤ shiftedObj f w + 2 * ‖w - x₀‖ ^ 2 / t ^ 2 := by
  have hanti := antitoneOn_nagPrimalEnergy hf hsol w self_mem_Ici ht.le ht.le
  have h0 : nagPrimalEnergy f x z w 0 = ‖w - x₀‖ ^ 2 := by
    rw [nagPrimalEnergy_def, (isNagSol_iff.mp hsol).2.2.2.1]
    simp [norm_sub_rev]
  rw [nagPrimalEnergy_def, h0] at hanti
  have hmul : (t ^ 2 / 2) * (shiftedObj f (x t) - shiftedObj f w) ≤ ‖w - x₀‖ ^ 2 := by
    linarith [sq_nonneg ‖z t + (t ^ 2 / 4) • minNormPoint f - w‖]
  have ht2_pos : 0 < t ^ 2 / 2 := by positivity
  have ht2_ne : t ^ 2 ≠ 0 := (sq_pos_of_pos ht).ne'
  have hdiv := (le_div_iff₀' ht2_pos).mpr hmul
  have heq : ‖w - x₀‖ ^ 2 / (t ^ 2 / 2) = 2 * ‖w - x₀‖ ^ 2 / t ^ 2 := by field_simp
  linarith [hdiv, heq]

/-- **Finite value convergence**: when `g` is bounded
below, `g(x(t)) → ⨅ v, g(v)` as `t → ∞`. -/
theorem tendsto_shiftedObj_nag {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {x₀ : E}
    {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (hbdd : BddBelow (Set.range (shiftedObj f))) :
    Tendsto (fun t ↦ shiftedObj f (x t)) atTop (𝓝 (⨅ v, shiftedObj f v)) := by
  let m : ℝ := ⨅ v, shiftedObj f v
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨w, rfl⟩, hwy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (shiftedObj f))
    (lt_add_of_pos_right m (half_pos hε))
  have hinv : Tendsto (fun t : ℝ ↦ 2 * ‖w - x₀‖ ^ 2 / t ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.const_mul (2 * ‖w - x₀‖ ^ 2)
    rw [mul_zero] at h1
    simpa [div_eq_mul_inv] using h1
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    (hinv.eventually (Iio_mem_nhds (half_pos hε))))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hinv_lt⟩ := hT t ht
  have hlow : m ≤ shiftedObj f (x t) := ciInf_le hbdd (x t)
  have hupp := shiftedObj_nag_le hf hsol w ht_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lower-unbounded divergence**: when `g` is not
bounded below, `g(x(t)) → -∞` as `t → ∞`. -/
theorem tendsto_shiftedObj_nag_atBot {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {x₀ : E}
    {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z)
    (hunbdd : ¬ BddBelow (Set.range (shiftedObj f))) :
    Tendsto (fun t ↦ shiftedObj f (x t)) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  rw [not_bddBelow_iff] at hunbdd
  obtain ⟨_, ⟨w, rfl⟩, hw_lt⟩ := hunbdd (M - 1)
  have hinv : Tendsto (fun t : ℝ ↦ 2 * ‖w - x₀‖ ^ 2 / t ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.const_mul (2 * ‖w - x₀‖ ^ 2)
    rw [mul_zero] at h1
    simpa [div_eq_mul_inv] using h1
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    (hinv.eventually (Iio_mem_nhds zero_lt_one)))
  rw [eventually_atTop]
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hinv_lt⟩ := hT t ht
  have hupp := shiftedObj_nag_le hf hsol w ht_pos
  linarith

/-- **Unified `EReal` value convergence**:
`g(x(t)) → ⨅ v, (g(v) : EReal)` in `EReal` unconditionally. -/
theorem tendsto_shiftedObj_nag_ereal {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {x₀ : E}
    {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) :
    Tendsto (fun t ↦ (shiftedObj f (x t) : EReal)) atTop
      (𝓝 (⨅ v, (shiftedObj f v : EReal))) := by
  by_cases hbdd : BddBelow (Set.range (shiftedObj f))
  · have hlim := tendsto_shiftedObj_nag hf hsol hbdd
    have hinf_eq : (⨅ v, (shiftedObj f v : EReal)) =
        ((⨅ v, shiftedObj f v : ℝ) : EReal) := by
      have hne_bot : (⨅ v, (shiftedObj f v : EReal)) ≠ ⊥ := by
        obtain ⟨c, hc⟩ := hbdd
        exact ne_bot_of_gt ((EReal.bot_lt_coe c).trans_le
          (le_iInf fun v ↦ EReal.coe_le_coe_iff.mpr (hc ⟨v, rfl⟩)))
      have hne_top : (⨅ v, (shiftedObj f v : EReal)) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top (shiftedObj f 0))
          (iInf_le (fun v ↦ (shiftedObj f v : EReal)) 0)
      rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_eq_coe_iff]
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun v ↦ ?_
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
        exact iInf_le (fun u ↦ (shiftedObj f u : EReal)) v
      · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
        exact le_iInf fun v ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd v)
    rw [hinf_eq]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hlim
  · have hbot : (⨅ v, (shiftedObj f v : EReal)) = ⊥ := by
      by_contra hne_bot
      have hne_top : (⨅ v, (shiftedObj f v : EReal)) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top (shiftedObj f 0))
          (iInf_le (fun v ↦ (shiftedObj f v : EReal)) 0)
      obtain ⟨_, ⟨w, rfl⟩, hlt⟩ := (not_bddBelow_iff.mp hbdd)
        (⨅ v, (shiftedObj f v : EReal)).toReal
      have hle := iInf_le (fun v ↦ (shiftedObj f v : EReal)) w
      rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
      linarith
    rw [hbot]
    exact EReal.tendsto_coe_atBot.comp (tendsto_shiftedObj_nag_atBot hf hsol hbdd)

/-- **Corollary to `prop:NAG_value_continuous`**: if `dom f⋆` has a minimum-norm point `p⋆`,
then `∇f(x(t)) → p⋆` as `t → ∞`. -/
theorem tendsto_grad_nag_of_hasMinNormPoint {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (hmin : HasMinNormPoint f) :
    Tendsto (fun t ↦ gradient f (x t)) atTop (𝓝 (minNormPoint f)) :=
  hf.tendsto_grad_of_tendsto_shiftedObj hmin
    (tendsto_shiftedObj_nag hf hsol ((hasMinNormPoint_iff_bddBelow_shiftedObj f).mp hmin))

end ContinuousPrimalValue

/-! ### Weak Primal-Based Dual Convergence (`prop:weak`, `thm:NAG_continuous-q`) -/

section ContinuousPrimalDualRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Integral representation of `t^2 • x(t)` for `r = 2`**:
for all `t ≥ 0`, `t^2 • x(t) = (2 : ℝ) • ∫ s in 0..t, s • z(s)`. -/
theorem nag_two_sq_x_eq_integral {f : E → ℝ} {x₀ : E} {x z : ℝ → E}
    (hsol : IsNagSol f 2 x₀ x z) {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 • x t = (2 : ℝ) • ∫ s in (0 : ℝ)..t, s • z s := by
  rcases isNagSol_iff.mp hsol with ⟨hx_cd, hz_cd, _, _, hxd, _⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  let φ : ℝ → E := fun s ↦ s ^ 2 • x s
  have hφ_cont : ContinuousOn φ (uIcc 0 t) := by
    rw [uIcc_of_le ht_pos.le]
    exact (continuousOn_id.pow 2).smul (hx_cd.continuousOn.mono Icc_subset_Ici_self)
  have hφ_deriv : ∀ s ∈ Ioo (min 0 t) (max 0 t),
      HasDerivWithinAt φ ((2 * s) • z s) (Ioi s) s := fun s hs ↦ by
    rw [min_eq_left ht_pos.le, max_eq_right ht_pos.le] at hs
    have hs_pos : 0 < s := hs.1
    have hprod := (hasDerivAt_pow 2 s).smul (hxd s hs_pos)
    refine (hprod.congr_deriv ?_).hasDerivWithinAt
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hcoef : s ^ 2 * (2 / s) = 2 * s := by field_simp
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [smul_smul, hcoef, smul_sub]
    abel
  have hψ_cont : ContinuousOn (fun s ↦ (2 * s) • z s) (Icc 0 t) :=
    (continuousOn_const.mul continuousOn_id).smul (hz_cd.continuousOn.mono Icc_subset_Ici_self)
  have hint : IntervalIntegrable (fun s ↦ (2 * s) • z s) volume 0 t :=
    hψ_cont.intervalIntegrable_of_Icc ht_pos.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hφ_cont hφ_deriv hint
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero] at hftc
  have hsmul : ∫ s in (0 : ℝ)..t, (2 * s) • z s = (2 : ℝ) • ∫ s in (0 : ℝ)..t, s • z s := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun s _ ↦ (smul_smul 2 s (z s)).symm
  rw [← hsmul]
  exact hftc.symm

/-- **Weighted-average gradient representation of `p(t)` for `r = 2`**:
`nagVelDual x z 2 t = (4 / t^4) • ∫ τ in 0..t, τ^3 • ∇f(x(τ))` for `t > 0`. -/
theorem nagVelDual_eq_integral {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {x₀ : E}
    {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) {t : ℝ} (ht : 0 < t) :
    nagVelDual x z 2 t = (4 / t ^ 4) • ∫ τ in (0 : ℝ)..t, τ ^ 3 • gradient f (x τ) := by
  rcases isNagSol_iff.mp hsol with ⟨hx_cd, hz_cd, _, _, _, hzd⟩
  let φ : ℝ → E := fun s ↦ s ^ 2 • (z s - z t)
  let A : ℝ → E := fun s ↦ (2 * s) • (z s - z t)
  let B : ℝ → E := fun s ↦ (s ^ 3 / 2) • gradient f (x s)
  have hφ_cont : ContinuousOn φ (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    exact (continuousOn_id.pow 2).smul
      ((hz_cd.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const)
  have hA_cont : ContinuousOn A (Icc 0 t) :=
    (continuousOn_const.mul continuousOn_id).smul
      ((hz_cd.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const)
  have hB_cont : ContinuousOn B (Icc 0 t) :=
    ((continuousOn_id.pow 3).div_const 2).smul
      (hf.continuous_grad.comp_continuousOn (hx_cd.continuousOn.mono Icc_subset_Ici_self))
  have hA_int : IntervalIntegrable A volume 0 t := hA_cont.intervalIntegrable_of_Icc ht.le
  have hB_int : IntervalIntegrable B volume 0 t := hB_cont.intervalIntegrable_of_Icc ht.le
  have hφ_deriv : ∀ s ∈ Ioo (min 0 t) (max 0 t),
      HasDerivWithinAt φ (A s - B s) (Ioi s) s := fun s hs ↦ by
    rw [min_eq_left ht.le, max_eq_right ht.le] at hs
    have hzd_s := (hzd s hs.1).sub_const (z t)
    have hprod := (hasDerivAt_pow 2 s).smul hzd_s
    refine (hprod.congr_deriv ?_).hasDerivWithinAt
    dsimp only [A, B]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_smul]
    rw [show s ^ 2 * -(s / 2) = -(s ^ 3 / 2) by ring, neg_smul]
    abel
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hφ_cont hφ_deriv (hA_int.sub hB_int)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφt : φ t = 0 := by simp [φ]
  rw [hφt, hφ0, sub_zero, intervalIntegral.integral_sub hA_int hB_int] at hftc
  have hAB : ∫ s in (0 : ℝ)..t, A s = ∫ s in (0 : ℝ)..t, B s := sub_eq_zero.mp hftc
  have hA_eq : ∫ s in (0 : ℝ)..t, A s = t ^ 2 • (x t - z t) := by
    have hz_int : IntervalIntegrable (fun s : ℝ ↦ (2 * s) • z s) volume 0 t :=
      ((continuousOn_const.mul continuousOn_id).smul
        (hz_cd.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.le
    have hzt_int : IntervalIntegrable (fun s : ℝ ↦ (2 * s) • z t) volume 0 t :=
      ((continuousOn_const.mul continuousOn_id).smul continuousOn_const).intervalIntegrable_of_Icc
        ht.le
    have hsplit : ∫ s in (0 : ℝ)..t, A s =
        (∫ s in (0 : ℝ)..t, (2 * s) • z s) - ∫ s in (0 : ℝ)..t, (2 * s) • z t := by
      rw [← intervalIntegral.integral_sub hz_int hzt_int]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [A, smul_sub]
    have h1 : ∫ s in (0 : ℝ)..t, (2 * s) • z s = t ^ 2 • x t := by
      rw [nag_two_sq_x_eq_integral hsol ht.le, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun s _ ↦ (smul_smul 2 s (z s)).symm
    have h2 : ∫ s in (0 : ℝ)..t, (2 * s) • z t = t ^ 2 • z t := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
        integral_id]
      congr 1
      ring
    rw [hsplit, h1, h2, smul_sub]
  have hB_eq : ∫ s in (0 : ℝ)..t, B s =
      (1 / 2 : ℝ) • ∫ τ in (0 : ℝ)..t, τ ^ 3 • gradient f (x τ) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [B]
    rw [smul_smul]
    congr 1
    ring
  have hrel : t ^ 2 • (x t - z t) =
      (1 / 2 : ℝ) • ∫ τ in (0 : ℝ)..t, τ ^ 3 • gradient f (x τ) := by
    rw [← hA_eq, ← hB_eq, hAB]
  have ht_ne : t ≠ 0 := ht.ne'
  rw [nagVelDual_def]
  calc ((2 : ℝ) * (2 + 2) / t ^ 2) • (x t - z t)
      = (8 / t ^ 4) • (t ^ 2 • (x t - z t)) := by
        rw [smul_smul]
        congr 1
        field_simp
        ring
    _ = (8 / t ^ 4) • ((1 / 2 : ℝ) • ∫ τ in (0 : ℝ)..t, τ ^ 3 • gradient f (x τ)) := by
        rw [hrel]
    _ = (4 / t ^ 4) • ∫ τ in (0 : ℝ)..t, τ ^ 3 • gradient f (x τ) := by
        rw [smul_smul]
        congr 1
        ring

/-- **Dual domain membership of `p(t)` for `r = 2`** (`\label{prop:weak}` (a)):
`nagVelDual x z 2 t ∈ dualDomain f` for every `t > 0`. -/
theorem nagVelDual_mem_dualDomain_of_r_two {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) {t : ℝ} (ht : 0 < t) :
    nagVelDual x z 2 t ∈ dualDomain f := by
  have hx_cont : ContinuousOn x (Icc 0 t) :=
    (isNagSol_iff.mp hsol).1.continuousOn.mono Icc_subset_Ici_self
  let φ : ℝ → ℝ := fun τ ↦ ⟪gradient f (x τ), x τ⟫_ℝ - f (x τ)
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    ((hf.continuous_grad.comp_continuousOn hx_cont).inner hx_cont).sub
      (hf.continuous.comp_continuousOn hx_cont)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hφ_cont
  have hgrad_cont : ContinuousOn (fun τ ↦ τ ^ 3 • gradient f (x τ)) (Icc 0 t) :=
    (continuousOn_id.pow 3).smul (hf.continuous_grad.comp_continuousOn hx_cont)
  have hgrad_int : IntervalIntegrable (fun τ ↦ τ ^ 3 • gradient f (x τ)) volume 0 t :=
    hgrad_cont.intervalIntegrable_of_Icc ht.le
  have ht_ne : t ≠ 0 := ht.ne'
  have hw_int : ∫ τ in (0 : ℝ)..t, (4 / t ^ 4) * τ ^ 3 = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    exact ht_ne
  rw [mem_dualDomain_iff]
  intro htop
  have hbound : TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (f u : EReal))
      (nagVelDual x z 2 t) ≤ (M : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
    rw [innerₗ_apply_apply, EReal.coe_sub_le_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hinner_int : ⟪y, nagVelDual x z 2 t⟫_ℝ =
        ∫ τ in (0 : ℝ)..t, ((4 / t ^ 4) * τ ^ 3) * ⟪y, gradient f (x τ)⟫_ℝ := by
      have hcomm := ((innerSL ℝ y).intervalIntegral_comp_comm hgrad_int).symm
      simp only [innerSL_apply_apply] at hcomm
      rw [nagVelDual_eq_integral hf hsol ht, real_inner_smul_right, hcomm,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [real_inner_smul_right]
      ring
    have hfy_int : f y = ∫ τ in (0 : ℝ)..t, ((4 / t ^ 4) * τ ^ 3) * f y := by
      rw [intervalIntegral.integral_mul_const, hw_int, one_mul]
    have hsub_int : ⟪y, nagVelDual x z 2 t⟫_ℝ - f y =
        ∫ τ in (0 : ℝ)..t, ((4 / t ^ 4) * τ ^ 3) * (⟪y, gradient f (x τ)⟫_ℝ - f y) := by
      have hi1 : IntervalIntegrable
          (fun τ ↦ ((4 / t ^ 4) * τ ^ 3) * ⟪y, gradient f (x τ)⟫_ℝ) volume 0 t :=
        (((continuousOn_const.mul (continuousOn_id.pow 3)).mul
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ y) _).inner
            (hf.continuous_grad.comp_continuousOn hx_cont)))).intervalIntegrable_of_Icc ht.le
      have hi2 : IntervalIntegrable (fun τ ↦ ((4 / t ^ 4) * τ ^ 3) * f y) volume 0 t :=
        ((continuousOn_const.mul (continuousOn_id.pow 3)).mul
          continuousOn_const).intervalIntegrable_of_Icc ht.le
      rw [hinner_int]
      nth_rw 1 [hfy_int]
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    have hM_int : ∫ τ in (0 : ℝ)..t, ((4 / t ^ 4) * τ ^ 3) * M = M := by
      rw [intervalIntegral.integral_mul_const, hw_int, one_mul]
    have hmono : ∫ τ in (0 : ℝ)..t, ((4 / t ^ 4) * τ ^ 3) * (⟪y, gradient f (x τ)⟫_ℝ - f y) ≤
        ∫ τ in (0 : ℝ)..t, ((4 / t ^ 4) * τ ^ 3) * M := by
      refine intervalIntegral.integral_mono_on ht.le ?_ ?_ fun τ hτ ↦ ?_
      · exact (((continuousOn_const.mul (continuousOn_id.pow 3)).mul
          (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ y) _).inner
            (hf.continuous_grad.comp_continuousOn hx_cont)).sub
            continuousOn_const))).intervalIntegrable_of_Icc ht.le
      · exact ((continuousOn_const.mul (continuousOn_id.pow 3)).mul
          continuousOn_const).intervalIntegrable_of_Icc ht.le
      · have hw_nn : 0 ≤ (4 / t ^ 4) * τ ^ 3 :=
          mul_nonneg (by positivity) (pow_nonneg hτ.1 3)
        have htan := hf.add_inner_le (x τ) y
        rw [inner_sub_right, real_inner_comm y] at htan
        have hφ_le : φ τ ≤ M := hM (mem_image_of_mem φ hτ)
        dsimp only [φ] at hφ_le
        exact mul_le_mul_of_nonneg_left (by linarith) hw_nn
    linarith [hsub_int, hM_int, hmono]
  rw [htop] at hbound
  exact (EReal.coe_lt_top M).not_ge hbound

/-- **Trajectory norm bound from primal energy**:
for all `t ≥ 0`, `‖z(t) - x₀ + (t^2 / 4) • p⋆‖^2 ≤ t^2 D_f(x₀, p⋆) / 2`. -/
theorem norm_nag_z_add_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {x₀ : E}
    {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (hmin : HasMinNormPoint f) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖z t - x₀ + (t ^ 2 / 4) • minNormPoint f‖ ^ 2 ≤
      t ^ 2 * dualDivReal f x₀ (minNormPoint f) / 2 := by
  have hanti := antitoneOn_nagPrimalEnergy hf hsol x₀ self_mem_Ici ht ht
  have h0 : nagPrimalEnergy f x z x₀ 0 = 0 := by
    rw [nagPrimalEnergy_def, (isNagSol_iff.mp hsol).2.2.2.1]
    simp
  rw [nagPrimalEnergy_def, h0] at hanti
  have hnorm_eq : z t + (t ^ 2 / 4) • minNormPoint f - x₀ =
      z t - x₀ + (t ^ 2 / 4) • minNormPoint f := by abel
  rw [hnorm_eq] at hanti
  have hgap := shiftedObj_sub_le_dualDivReal hmin x₀ (x t)
  have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ t ^ 2 / 2)
  linarith

private lemma integral_s_norm_nag_z_add_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (hmin : HasMinNormPoint f) {t : ℝ}
    (ht : 0 ≤ t) (w : ℝ → E) (hw_cont : ContinuousOn w (Icc 0 t))
    (hw_norm : ∀ s, 0 ≤ s → ‖w s‖ ≤ ‖z s - x₀ + (s ^ 2 / 4) • minNormPoint f‖) :
    ‖∫ s in (0 : ℝ)..t, s • w s‖ ≤
      (t ^ 3 / 3) * Real.sqrt (dualDivReal f x₀ (minNormPoint f) / 2) := by
  let D : ℝ := dualDivReal f x₀ (minNormPoint f)
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ s * ‖w s‖) volume 0 t :=
    (continuousOn_id.mul hw_cont.norm).intervalIntegrable_of_Icc ht
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * Real.sqrt (D / 2)) volume 0 t :=
    ((continuousOn_id.pow 2).mul continuousOn_const).intervalIntegrable_of_Icc ht
  calc ‖∫ s in (0 : ℝ)..t, s • w s‖
      ≤ ∫ s in (0 : ℝ)..t, ‖s • w s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ = ∫ s in (0 : ℝ)..t, s * ‖w s‖ := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs
        rw [norm_smul, Real.norm_of_nonneg hs.1]
    _ ≤ ∫ s in (0 : ℝ)..t, s ^ 2 * Real.sqrt (D / 2) := by
        refine intervalIntegral.integral_mono_on ht hint1 hint2 fun s hs ↦ ?_
        have hsq := Real.le_sqrt_of_sq_le (norm_nag_z_add_sq_le hf hsol hmin hs.1)
        have hrt : Real.sqrt (s ^ 2 * D / 2) = s * Real.sqrt (D / 2) := by
          rw [show s ^ 2 * D / 2 = s ^ 2 * (D / 2) by ring, Real.sqrt_mul (sq_nonneg s),
            Real.sqrt_sq hs.1]
        have hw_le : ‖w s‖ ≤ s * Real.sqrt (D / 2) := (hw_norm s hs.1).trans (hsq.trans_eq hrt)
        calc s * ‖w s‖ ≤ s * (s * Real.sqrt (D / 2)) :=
              mul_le_mul_of_nonneg_left hw_le hs.1
          _ = s ^ 2 * Real.sqrt (D / 2) := by ring
    _ = (t ^ 3 / 3) * Real.sqrt (D / 2) := by
        rw [intervalIntegral.integral_mul_const, integral_pow]
        norm_num

/-- **Weak convergence rate of `p(t)` for `r = 2`** (`\label{prop:weak}` (b)):
`‖p(t) - p⋆‖^2 ≤ 800 D_f(x₀, p⋆) / (9 t^2)` for all `t > 0`. -/
theorem norm_nagVelDual_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (hmin : HasMinNormPoint f) {t : ℝ}
    (ht : 0 < t) :
    ‖nagVelDual x z 2 t - minNormPoint f‖ ^ 2 ≤
      800 * dualDivReal f x₀ (minNormPoint f) / (9 * t ^ 2) := by
  let pStar := minNormPoint f
  let D : ℝ := dualDivReal f x₀ pStar
  have hD_nn : 0 ≤ D := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  let u : ℝ → E := fun s ↦ z s - x₀ + (s ^ 2 / 4) • pStar
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    (isNagSol_iff.mp hsol).2.1.continuousOn.mono Icc_subset_Ici_self
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (hz_cont.sub continuousOn_const).add
      (((continuousOn_id.pow 2).div_const 4).smul continuousOn_const)
  have hsz_int : IntervalIntegrable (fun s ↦ s • z s) volume 0 t :=
    (continuousOn_id.smul hz_cont).intervalIntegrable_of_Icc ht.le
  have hsx0_int : IntervalIntegrable (fun s : ℝ ↦ s • x₀) volume 0 t :=
    (continuousOn_id.smul continuousOn_const).intervalIntegrable_of_Icc ht.le
  have hsp_int : IntervalIntegrable (fun s : ℝ ↦ s • ((s ^ 2 / 4) • pStar)) volume 0 t :=
    (continuousOn_id.smul (((continuousOn_id.pow 2).div_const 4).smul
      continuousOn_const)).intervalIntegrable_of_Icc ht.le
  have hu_split : ∫ s in (0 : ℝ)..t, s • u s =
      (∫ s in (0 : ℝ)..t, s • z s) - (∫ s in (0 : ℝ)..t, s • x₀) +
        ∫ s in (0 : ℝ)..t, s • ((s ^ 2 / 4) • pStar) := by
    rw [← intervalIntegral.integral_sub hsz_int hsx0_int,
      ← intervalIntegral.integral_add (hsz_int.sub hsx0_int) hsp_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [u]
    rw [smul_add, smul_sub]
  have hx0_eval : ∫ s in (0 : ℝ)..t, s • x₀ = (t ^ 2 / 2) • x₀ := by
    rw [intervalIntegral.integral_smul_const, integral_id]
    simp
  have hp_eval : ∫ s in (0 : ℝ)..t, s • ((s ^ 2 / 4) • pStar) = (t ^ 4 / 16) • pStar := by
    have heq : (fun s : ℝ ↦ s • ((s ^ 2 / 4) • pStar)) =
        fun s : ℝ ↦ ((1 / 4 : ℝ) * s ^ 3) • pStar := by
      ext s; rw [smul_smul]; congr 1; ring
    rw [heq, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      integral_pow]
    norm_num
    congr 1
    ring
  have hdiff_eq : nagVelDual x z 2 t - pStar =
      (8 / t ^ 4) • (-(t ^ 2 • u t) + (2 : ℝ) • ∫ s in (0 : ℝ)..t, s • u s) := by
    have hz_int : ∫ s in (0 : ℝ)..t, s • z s = (1 / 2 : ℝ) • (t ^ 2 • x t) := by
      rw [nag_two_sq_x_eq_integral hsol ht.le, smul_smul]
      norm_num
    rw [hu_split, hx0_eval, hp_eval, hz_int, nagVelDual_def]
    have ht_ne : t ≠ 0 := ht.ne'
    dsimp only [u]
    simp only [smul_add, smul_sub, smul_neg, smul_smul]
    have c1 : (8 / t ^ 4) * (t ^ 2 * (t ^ 2 / 4)) = 2 := by field_simp; ring
    have c2 : (8 / t ^ 4) * ((2 : ℝ) * (1 / 2 * t ^ 2)) = 2 * (2 + 2) / t ^ 2 := by
      field_simp; ring
    have c3 : (8 / t ^ 4) * ((2 : ℝ) * (t ^ 2 / 2)) = 8 / t ^ 2 := by field_simp
    have c4 : (8 / t ^ 4) * ((2 : ℝ) * (t ^ 4 / 16)) = 1 := by field_simp; ring
    have c5 : (8 / t ^ 4) * t ^ 2 = 2 * (2 + 2) / t ^ 2 := by field_simp; ring
    rw [c1, c2, c3, c4, c5]
    module
  have hint_bound : ‖∫ s in (0 : ℝ)..t, s • u s‖ ≤ (t ^ 3 / 3) * Real.sqrt (D / 2) :=
    integral_s_norm_nag_z_add_le hf hsol hmin ht.le u hu_cont fun _ _ ↦ le_rfl
  have hnorm_le : ‖nagVelDual x z 2 t - pStar‖ ≤ (40 / (3 * t)) * Real.sqrt (D / 2) := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hut : ‖u t‖ ≤ t * Real.sqrt (D / 2) := by
      have hsq := Real.le_sqrt_of_sq_le (norm_nag_z_add_sq_le hf hsol hmin ht.le)
      have hrt : Real.sqrt (t ^ 2 * D / 2) = t * Real.sqrt (D / 2) := by
        rw [show t ^ 2 * D / 2 = t ^ 2 * (D / 2) by ring, Real.sqrt_mul (sq_nonneg t),
          Real.sqrt_sq ht.le]
      exact hsq.trans_eq hrt
    have htri : ‖-(t ^ 2 • u t) + (2 : ℝ) • ∫ s in (0 : ℝ)..t, s • u s‖ ≤
        ((5 / 3 : ℝ) * t ^ 3) * Real.sqrt (D / 2) := by
      calc ‖-(t ^ 2 • u t) + (2 : ℝ) • ∫ s in (0 : ℝ)..t, s • u s‖
          ≤ ‖-(t ^ 2 • u t)‖ + ‖(2 : ℝ) • ∫ s in (0 : ℝ)..t, s • u s‖ := norm_add_le _ _
        _ = t ^ 2 * ‖u t‖ + 2 * ‖∫ s in (0 : ℝ)..t, s • u s‖ := by
            rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg t),
              Real.norm_of_nonneg zero_le_two]
        _ ≤ t ^ 2 * (t * Real.sqrt (D / 2)) + 2 * ((t ^ 3 / 3) * Real.sqrt (D / 2)) := by
            gcongr
        _ = ((5 / 3 : ℝ) * t ^ 3) * Real.sqrt (D / 2) := by ring
    have ht_ne : t ≠ 0 := ht.ne'
    calc (8 / t ^ 4) * ‖-(t ^ 2 • u t) + (2 : ℝ) • ∫ s in (0 : ℝ)..t, s • u s‖
        ≤ (8 / t ^ 4) * (((5 / 3 : ℝ) * t ^ 3) * Real.sqrt (D / 2)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (40 / (3 * t)) * Real.sqrt (D / 2) := by
          field_simp
          ring
  have hsq := sq_le_sq' (by linarith [norm_nonneg (nagVelDual x z 2 t - pStar)]) hnorm_le
  have hrhs : ((40 / (3 * t)) * Real.sqrt (D / 2)) ^ 2 = 800 * D / (9 * t ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hD_nn zero_le_two)]
    ring
  exact hsq.trans_eq hrhs

/-- **Weak norm-gap rate of `p(t)` for `r = 2`** (`\label{prop:weak}` (c)):
when `p⋆ ≠ 0`, `‖p(t)‖^2 - ‖p⋆‖^2 ≤ 944 D_f(x₀, p⋆) / (9 t^2) + 64 D_f(x₀, p⋆)^2 / (‖p⋆‖^2 t^4)`
for all `t > 0`. -/
theorem norm_nagVelDual_sq_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (hmin : HasMinNormPoint f)
    (hp : minNormPoint f ≠ 0) {t : ℝ} (ht : 0 < t) :
    ‖nagVelDual x z 2 t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      944 * dualDivReal f x₀ (minNormPoint f) / (9 * t ^ 2) +
        64 * dualDivReal f x₀ (minNormPoint f) ^ 2 / (‖minNormPoint f‖ ^ 2 * t ^ 4) := by
  let p := nagVelDual x z 2 t
  let pStar := minNormPoint f
  let D : ℝ := dualDivReal f x₀ pStar
  have hD_nn : 0 ≤ D := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  have hp_norm_ne : ‖pStar‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hp_pos : 0 < ‖pStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  have hp_ne : ‖pStar‖ ^ 2 ≠ 0 := hp_pos.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  let α : ℝ := ⟪p, pStar⟫_ℝ / ‖pStar‖ ^ 2
  let pPerp : E := p - α • pStar
  have horth : ⟪pPerp, pStar⟫_ℝ = 0 := by
    dsimp only [pPerp, α]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hp_ne,
      sub_self]
  have hp_sq : ‖p‖ ^ 2 = α ^ 2 * ‖pStar‖ ^ 2 + ‖pPerp‖ ^ 2 := by
    have hdecomp : p = α • pStar + pPerp := by simp [pPerp]
    have hcross : ⟪α • pStar, pPerp⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_comm, horth, mul_zero]
    rw [hdecomp, norm_add_sq_real, hcross, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hdiff_sq : ‖p - pStar‖ ^ 2 = (α - 1) ^ 2 * ‖pStar‖ ^ 2 + ‖pPerp‖ ^ 2 := by
    have hdecomp : p - pStar = (α - 1) • pStar + pPerp := by
      dsimp only [pPerp]
      rw [sub_smul, one_smul]
      abel
    have hcross : ⟪(α - 1) • pStar, pPerp⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_comm, horth, mul_zero]
    rw [hdecomp, norm_add_sq_real, hcross, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hp_mem : p ∈ dualDomain f := nagVelDual_mem_dualDomain_of_r_two hf hsol ht
  have hinner_nn : 0 ≤ ⟪p - pStar, pStar⟫_ℝ :=
    hf.inner_sub_minNormPoint_nonneg (subset_closure hp_mem)
  have hα_ge : 0 ≤ α - 1 := by
    have heq : (α - 1) * ‖pStar‖ ^ 2 = ⟪p - pStar, pStar⟫_ℝ := by
      dsimp only [α]
      rw [sub_mul, div_mul_cancel₀ _ hp_ne, one_mul, inner_sub_left, real_inner_self_eq_norm_sq]
    exact nonneg_of_mul_nonneg_left (heq ▸ hinner_nn) hp_pos
  have hx_cont : ContinuousOn x (Icc 0 t) :=
    (isNagSol_iff.mp hsol).1.continuousOn.mono Icc_subset_Ici_self
  have hgrad_cont : ContinuousOn (fun s ↦ s ^ 3 • gradient f (x s)) (Icc 0 t) :=
    (continuousOn_id.pow 3).smul (hf.continuous_grad.comp_continuousOn hx_cont)
  have hgrad_int : IntervalIntegrable (fun s ↦ s ^ 3 • gradient f (x s)) volume 0 t :=
    hgrad_cont.intervalIntegrable_of_Icc ht.le
  have hα_int_eq : α - 1 = (16 / (‖pStar‖ ^ 2 * t ^ 4)) *
      ∫ s in (0 : ℝ)..t, (s ^ 3 / 4) * ⟪gradient (shiftedObj f) (x s), pStar⟫_ℝ := by
    have hinner_p : ⟪p, pStar⟫_ℝ =
        (4 / t ^ 4) * ∫ s in (0 : ℝ)..t, s ^ 3 * ⟪gradient f (x s), pStar⟫_ℝ := by
      dsimp only [p]
      have hcomm := ((innerSL ℝ pStar).intervalIntegral_comp_comm hgrad_int).symm
      simp only [innerSL_apply_apply] at hcomm
      rw [nagVelDual_eq_integral hf hsol ht, real_inner_smul_left]
      rw [real_inner_comm, hcomm]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm]
    have h1_int : (1 : ℝ) = (4 / (‖pStar‖ ^ 2 * t ^ 4)) *
        ∫ s in (0 : ℝ)..t, s ^ 3 * ‖pStar‖ ^ 2 := by
      have hw : ∫ s in (0 : ℝ)..t, s ^ 3 = t ^ 4 / 4 := by rw [integral_pow]; norm_num
      rw [intervalIntegral.integral_mul_const, hw]
      calc (1 : ℝ) = (4 * ‖pStar‖ ^ 2 * t ^ 4) / (4 * ‖pStar‖ ^ 2 * t ^ 4) :=
            (div_self (by positivity)).symm
        _ = (4 / (‖pStar‖ ^ 2 * t ^ 4)) * ((t ^ 4 / 4) * ‖pStar‖ ^ 2) := by ring
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ 3 * ⟪gradient f (x s), pStar⟫_ℝ) volume 0 t :=
      ((continuousOn_id.pow 3).mul ((hf.continuous_grad.comp_continuousOn hx_cont).inner
        continuousOn_const)).intervalIntegrable_of_Icc ht.le
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 3 * ‖pStar‖ ^ 2) volume 0 t :=
      ((continuousOn_id.pow 3).mul continuousOn_const).intervalIntegrable_of_Icc ht.le
    calc α - 1 = (4 / (‖pStar‖ ^ 2 * t ^ 4)) *
            (∫ s in (0 : ℝ)..t, s ^ 3 * ⟪gradient f (x s), pStar⟫_ℝ) - 1 := by
          dsimp only [α]
          rw [hinner_p]
          ring
      _ = (4 / (‖pStar‖ ^ 2 * t ^ 4)) *
            ((∫ s in (0 : ℝ)..t, s ^ 3 * ⟪gradient f (x s), pStar⟫_ℝ) -
              ∫ s in (0 : ℝ)..t, s ^ 3 * ‖pStar‖ ^ 2) := by
          nth_rw 1 [h1_int]
          ring
      _ = (4 / (‖pStar‖ ^ 2 * t ^ 4)) *
            ∫ s in (0 : ℝ)..t, s ^ 3 * ⟪gradient (shiftedObj f) (x s), pStar⟫_ℝ := by
          rw [← intervalIntegral.integral_sub hi1 hi2]
          congr 1
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [hf.gradient_shiftedObj (x s), inner_sub_left, real_inner_self_eq_norm_sq]
          ring
      _ = (16 / (‖pStar‖ ^ 2 * t ^ 4)) *
            ∫ s in (0 : ℝ)..t, (s ^ 3 / 4) * ⟪gradient (shiftedObj f) (x s), pStar⟫_ℝ := by
          have heq : (fun s : ℝ ↦ (s ^ 3 / 4) * ⟪gradient (shiftedObj f) (x s), pStar⟫_ℝ) =
              fun s : ℝ ↦ (1 / 4 : ℝ) * (s ^ 3 * ⟪gradient (shiftedObj f) (x s), pStar⟫_ℝ) := by
            ext s; ring
          rw [heq, intervalIntegral.integral_const_mul]
          ring
  have hftc_V : ∫ s in (0 : ℝ)..t, nagEnergyDeriv f x x₀ s = nagPrimalEnergy f x z x₀ t := by
    have hcont : ContinuousOn (nagPrimalEnergy f x z x₀) (uIcc 0 t) := by
      rw [uIcc_of_le ht.le]
      exact (contDiffOn_nagPrimalEnergy hf hsol x₀).continuousOn.mono Icc_subset_Ici_self
    have hderiv : ∀ s ∈ Ioo (min 0 t) (max 0 t),
        HasDerivWithinAt (nagPrimalEnergy f x z x₀) (nagEnergyDeriv f x x₀ s) (Ioi s) s :=
      fun s hs ↦ by
        rw [min_eq_left ht.le, max_eq_right ht.le] at hs
        exact (hasDerivWithinAt_nagPrimalEnergy hf hsol x₀ hs.1.le).mono
          (Ioi_subset_Ici hs.1.le)
    have hint : IntervalIntegrable (nagEnergyDeriv f x x₀) volume 0 t :=
      ((nagEnergyDeriv_continuousOn hf hsol x₀).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
        ht.le
    have h0 : nagPrimalEnergy f x z x₀ 0 = 0 := by
      rw [nagPrimalEnergy_def, (isNagSol_iff.mp hsol).2.2.2.1]
      simp
    have hres := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hint
    rwa [h0, sub_zero] at hres
  have hint_le_V : ∫ s in (0 : ℝ)..t,
      (s ^ 3 / 4) * ⟪gradient (shiftedObj f) (x s), pStar⟫_ℝ ≤
      -nagPrimalEnergy f x z x₀ t := by
    have hi_lhs : IntervalIntegrable
        (fun s : ℝ ↦ (s ^ 3 / 4) * ⟪gradient (shiftedObj f) (x s), pStar⟫_ℝ) volume 0 t :=
      (((continuousOn_id.pow 3).div_const 4).mul
        ((hf.shiftedObj_isSmoothConvex.continuous_grad.comp_continuousOn hx_cont).inner
          continuousOn_const)).intervalIntegrable_of_Icc ht.le
    have hi_rhs : IntervalIntegrable (fun s : ℝ ↦ -nagEnergyDeriv f x x₀ s) volume 0 t :=
      (((nagEnergyDeriv_continuousOn hf hsol x₀).mono
        Icc_subset_Ici_self).neg).intervalIntegrable_of_Icc ht.le
    have hmono : ∫ s in (0 : ℝ)..t,
        (s ^ 3 / 4) * ⟪gradient (shiftedObj f) (x s), pStar⟫_ℝ ≤
        ∫ s in (0 : ℝ)..t, -nagEnergyDeriv f x x₀ s := by
      refine intervalIntegral.integral_mono_on ht.le hi_lhs hi_rhs fun s hs ↦ ?_
      have hle := (nagEnergyDeriv_le hf x x₀ hs.1).1
      dsimp only [pStar]
      linarith
    rwa [intervalIntegral.integral_neg, hftc_V] at hmono
  have hnegV_le : -nagPrimalEnergy f x z x₀ t ≤ t ^ 2 * D / 2 := by
    have hgap := shiftedObj_sub_le_dualDivReal hmin x₀ (x t)
    have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ t ^ 2 / 2)
    rw [nagPrimalEnergy_def]
    have hsq_nn : 0 ≤ ‖z t + (t ^ 2 / 4) • pStar - x₀‖ ^ 2 := sq_nonneg _
    linarith
  have hα_le : α - 1 ≤ 8 * D / (‖pStar‖ ^ 2 * t ^ 2) := by
    rw [hα_int_eq]
    have h1 := mul_le_mul_of_nonneg_left (hint_le_V.trans hnegV_le)
      (by positivity : 0 ≤ 16 / (‖pStar‖ ^ 2 * t ^ 4))
    have heq : (16 / (‖pStar‖ ^ 2 * t ^ 4)) * (t ^ 2 * D / 2) =
        8 * D / (‖pStar‖ ^ 2 * t ^ 2) := by
      field_simp
      ring
    exact h1.trans_eq heq
  have hα_sq_le : (α - 1) ^ 2 ≤ (8 * D / (‖pStar‖ ^ 2 * t ^ 2)) ^ 2 :=
    sq_le_sq' (by linarith) hα_le
  have hperp_le : ‖pPerp‖ ^ 2 ≤ 800 * D / (9 * t ^ 2) := by
    have h1 : ‖pPerp‖ ^ 2 ≤ ‖p - pStar‖ ^ 2 := by
      rw [hdiff_sq]
      linarith [mul_nonneg (sq_nonneg (α - 1)) hp_pos.le]
    exact h1.trans (norm_nagVelDual_sub_minNormPoint_sq_le hf hsol hmin ht)
  have hquad : ‖p‖ ^ 2 - ‖pStar‖ ^ 2 = ((α - 1) ^ 2 + 2 * (α - 1)) * ‖pStar‖ ^ 2 + ‖pPerp‖ ^ 2 := by
    rw [hp_sq]
    ring
  have hmain_coef : ((α - 1) ^ 2 + 2 * (α - 1)) * ‖pStar‖ ^ 2 ≤
      64 * D ^ 2 / (‖pStar‖ ^ 2 * t ^ 4) + 16 * D / t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (α - 1) ^ 2 + 2 * (α - 1) ≤
      (8 * D / (‖pStar‖ ^ 2 * t ^ 2)) ^ 2 + 2 * (8 * D / (‖pStar‖ ^ 2 * t ^ 2))) hp_pos.le
    have heq : ((8 * D / (‖pStar‖ ^ 2 * t ^ 2)) ^ 2 +
          2 * (8 * D / (‖pStar‖ ^ 2 * t ^ 2))) * ‖pStar‖ ^ 2 =
        64 * D ^ 2 / (‖pStar‖ ^ 2 * t ^ 4) + 16 * D / t ^ 2 := by
      field_simp
      ring
    exact h1.trans_eq heq
  rw [hquad]
  have hcomb : 16 * D / t ^ 2 + 800 * D / (9 * t ^ 2) = 944 * D / (9 * t ^ 2) := by
    field_simp
    ring
  linarith

/-- **Improved displacement convergence rate for `r = 2`**:
`‖q(t) - p⋆‖^2 ≤ 128 D_f(x₀, p⋆) / (9 t^2)` for all `t > 0`. -/
theorem norm_nagDispDual_sub_minNormPoint_sq_le_two {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {x₀ : E} {x z : ℝ → E} (hsol : IsNagSol f 2 x₀ x z) (hmin : HasMinNormPoint f) {t : ℝ}
    (ht : 0 < t) :
    ‖nagDispDual x x₀ 2 t - minNormPoint f‖ ^ 2 ≤
      128 * dualDivReal f x₀ (minNormPoint f) / (9 * t ^ 2) := by
  let pStar := minNormPoint f
  let D : ℝ := dualDivReal f x₀ pStar
  have hD_nn : 0 ≤ D := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  let v : ℝ → E := fun s ↦ x₀ - z s - (s ^ 2 / 4) • pStar
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    (isNagSol_iff.mp hsol).2.1.continuousOn.mono Icc_subset_Ici_self
  have hv_cont : ContinuousOn v (Icc 0 t) :=
    (continuousOn_const.sub hz_cont).sub
      (((continuousOn_id.pow 2).div_const 4).smul continuousOn_const)
  have hsx0_int : IntervalIntegrable (fun s : ℝ ↦ s • x₀) volume 0 t :=
    (continuousOn_id.smul continuousOn_const).intervalIntegrable_of_Icc ht.le
  have hsz_int : IntervalIntegrable (fun s ↦ s • z s) volume 0 t :=
    (continuousOn_id.smul hz_cont).intervalIntegrable_of_Icc ht.le
  have hsp_int : IntervalIntegrable (fun s : ℝ ↦ s • ((s ^ 2 / 4) • pStar)) volume 0 t :=
    (continuousOn_id.smul (((continuousOn_id.pow 2).div_const 4).smul
      continuousOn_const)).intervalIntegrable_of_Icc ht.le
  have hv_split : ∫ s in (0 : ℝ)..t, s • v s =
      (∫ s in (0 : ℝ)..t, s • x₀) - (∫ s in (0 : ℝ)..t, s • z s) -
        ∫ s in (0 : ℝ)..t, s • ((s ^ 2 / 4) • pStar) := by
    rw [← intervalIntegral.integral_sub hsx0_int hsz_int,
      ← intervalIntegral.integral_sub (hsx0_int.sub hsz_int) hsp_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [v]
    rw [smul_sub, smul_sub]
  have hx0_eval : ∫ s in (0 : ℝ)..t, s • x₀ = (t ^ 2 / 2) • x₀ := by
    rw [intervalIntegral.integral_smul_const, integral_id]
    simp
  have hp_eval : ∫ s in (0 : ℝ)..t, s • ((s ^ 2 / 4) • pStar) = (t ^ 4 / 16) • pStar := by
    have heq : (fun s : ℝ ↦ s • ((s ^ 2 / 4) • pStar)) =
        fun s : ℝ ↦ ((1 / 4 : ℝ) * s ^ 3) • pStar := by
      ext s; rw [smul_smul]; congr 1; ring
    rw [heq, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      integral_pow]
    norm_num
    congr 1
    ring
  have hdiff_eq : nagDispDual x x₀ 2 t - pStar =
      (16 / t ^ 4) • ∫ s in (0 : ℝ)..t, s • v s := by
    have hx_int : ∫ s in (0 : ℝ)..t, s • z s = (1 / 2 : ℝ) • (t ^ 2 • x t) := by
      rw [nag_two_sq_x_eq_integral hsol ht.le]
      module
    rw [hv_split, hx0_eval, hp_eval, hx_int, nagDispDual_def]
    have ht_ne : t ≠ 0 := ht.ne'
    simp only [smul_sub, smul_smul]
    have c1 : (16 / t ^ 4) * (t ^ 2 / 2) = 2 * (2 + 2) / t ^ 2 := by field_simp; ring
    have c2 : (16 / t ^ 4) * ((1 / 2 : ℝ) * t ^ 2) = 2 * (2 + 2) / t ^ 2 := by field_simp; ring
    have c3 : (16 / t ^ 4) * (t ^ 4 / 16) = 1 := by field_simp
    rw [c1, c2, c3]
    module
  have hint_bound : ‖∫ s in (0 : ℝ)..t, s • v s‖ ≤ (t ^ 3 / 3) * Real.sqrt (D / 2) :=
    integral_s_norm_nag_z_add_le hf hsol hmin ht.le v hv_cont fun s _ ↦ by
      rw [show v s = -(z s - x₀ + (s ^ 2 / 4) • pStar) by dsimp only [v]; abel, norm_neg]
  have hnorm_le : ‖nagDispDual x x₀ 2 t - pStar‖ ≤ (16 / (3 * t)) * Real.sqrt (D / 2) := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have ht_ne : t ≠ 0 := ht.ne'
    calc (16 / t ^ 4) * ‖∫ s in (0 : ℝ)..t, s • v s‖
        ≤ (16 / t ^ 4) * ((t ^ 3 / 3) * Real.sqrt (D / 2)) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
      _ = (16 / (3 * t)) * Real.sqrt (D / 2) := by field_simp
  have hsq := sq_le_sq' (by linarith [norm_nonneg (nagDispDual x x₀ 2 t - pStar)]) hnorm_le
  have hrhs : ((16 / (3 * t)) * Real.sqrt (D / 2)) ^ 2 = 128 * D / (9 * t ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hD_nn zero_le_two)]
    ring
  exact hsq.trans_eq hrhs

end ContinuousPrimalDualRates

end Papers.arxiv_2602_08618

end
