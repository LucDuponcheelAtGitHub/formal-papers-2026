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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2602_08618.AmdOde

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primal-Dual Correspondence and Convergence of the NAG ODE

Formalizes Section 4.2 of Keiya Sakabe, *"Nesterov's
Accelerated Gradient for Unbounded Convex Functions Finds the Minimum-Norm Point in the Dual
Space"* (`arXiv:2602.08618`), under standard Lean axioms.

## Main declarations

* `nag_amd_correspondence`, `nag_amd_correspondence_inv`, `nagVelDual_eq_neg_smul_deriv`:
  exact equivalence between the NAG ODE with parameter `r > 0` and the
  norm-minimization AMD ODE with `ψ⋆ = f` and `R = r + 2`.
* `nagVelDual_mem_dualDomain`, `norm_nagVelDual_sub_minNormPoint_sq_le_of_pos`: dual-domain
  membership and `O(t^{-2})` velocity convergence.
* `nagDispDual_eq_integral`, `nagDispDual_mem_dualDomain`,
  `norm_nagDispDual_sub_minNormPoint_sq_le`, `norm_nagDispDual_sq_sub_minNormPoint_sq_le`:
  integral representation, dual-domain membership, `O(t^{-2})`
  displacement convergence, and `O(\log t / t^2)` norm-gap bound.
* `tightFun`, `tightFun_isSmoothConvex`, `dualDomain_tightFun`, `minNormPoint_tightFun`,
  `hasMinNormPoint_tightFun`, `tightFun_nagVelDual_ge`, `tightFun_nagDispDual_ge`:
  1D tightness counterexample achieving `Ω(t^{-2(1+α)})` norm gap.

## Source correspondence

* `main.tex`: Section 4.2 (`\label{subsec:correspondence}`,
  L720–L888).

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace intervalIntegral

namespace Papers.arxiv_2602_08618

/-! ### Private Half-Squared-Norm Helpers -/

section HalfNormSqHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isSmoothConvex_half_norm_sq_aux :
    IsSmoothConvex (1 : ℝ) (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  have hfd : ∀ x : E, HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x :=
    fun x ↦ ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by ring)
  rw [isSmoothConvex_iff]
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simpa using TauCeti.convexOn_half_mul_norm_sq (H := E) (L := 1) zero_le_one
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [gradient_half_norm_sq_apply]; exact hfd x
    · rw [gradient_half_norm_sq_apply, gradient_half_norm_sq_apply, one_mul]

private lemma isMirrorSmoothOn_half_norm_sq_aux (f : E → ℝ) :
    IsMirrorSmoothOn 1 (dualDomain f) (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
  have h := isSmoothConvex_half_norm_sq_aux (E := E)
  rw [isMirrorSmoothOn_iff]
  exact ⟨h.pos, univ, isOpen_univ, subset_univ _,
    h.convexOn.subset (subset_univ _) (convex_dualDomain f),
    fun x _ ↦ h.differentiable x, fun x _ y _ ↦ h.lipschitz x y⟩

end HalfNormSqHelpers

/-! ### Primal-Dual Correspondence (`thm:correspondence`) -/

section Correspondence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Primal-dual ODE correspondence (`\label{thm:correspondence}`, forward map)**:
for `f ∈ IsSmoothConvex L`, `r > 0`, a NAG ODE solution `(x, z)` with parameter `r`, and an AMD
ODE solution `(X, Z)` with `ψ⋆ = f`, `F(p) = (1 / 2) ‖p‖^2`, `R = r + 2`, and `Z(0) = x₀`,
for all `t ≥ 0` we have `x(t) = Z(t)` and `z(t) = Z(t) - (t^2 / (r (r + 2))) • X(t)`. -/
theorem nag_amd_correspondence {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (hr : 0 < r)
    (x₀ : E) {x z X Z : ℝ → E} (hnag : IsNagSol f r x₀ x z)
    (hamd : IsAmdSol f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀ X Z)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = Z t ∧ z t = Z t - (t ^ 2 / (r * (r + 2))) • X t := by
  rcases isAmdSol_iff.mp hamd with ⟨hX_cd, hZ_cd, hZ0, _, _, hXd, hZd⟩
  let xTilde : ℝ → E := Z
  let zTilde : ℝ → E := fun s ↦ Z s - (s ^ 2 / (r * (r + 2))) • X s
  have hzTilde_cd : ContDiffOn ℝ 1 zTilde (Ici 0) :=
    hZ_cd.sub (((contDiffOn_id.pow 2).div_const (r * (r + 2))).smul hX_cd)
  have hr_ne : r ≠ 0 := hr.ne'
  have hr2_ne : r + 2 ≠ 0 := by linarith
  have htilde : IsNagSol f r x₀ xTilde zTilde := by
    rw [isNagSol_iff]
    refine ⟨hZ_cd, hzTilde_cd, hZ0, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · simp [zTilde, hZ0]
    · have hs_ne : s ≠ 0 := hs.ne'
      have hds := hZd s hs
      rw [gradient_half_norm_sq_apply] at hds
      refine hds.congr_deriv ?_
      dsimp only [xTilde, zTilde]
      rw [sub_sub_cancel_left, smul_neg, smul_smul, neg_smul]
      congr 2
      field_simp
    · have hZs := hZd s hs
      rw [gradient_half_norm_sq_apply] at hZs
      have hXs := hXd s hs
      have hcoef_d : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (r * (r + 2)))
          (2 * s / (r * (r + 2))) s := by
        have hd := (hasDerivAt_pow 2 s).div_const (r * (r + 2))
        refine hd.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      have hsub_d := hZs.sub (hcoef_d.smul hXs)
      refine hsub_d.congr_deriv ?_
      have hs_ne : s ≠ 0 := hs.ne'
      have h1 : (s ^ 2 / (r * (r + 2))) • (((r + 2) / s) • (gradient f (Z s) - X s)) =
          (s / r) • gradient f (Z s) - (s / r) • X s := by
        rw [smul_smul, smul_sub]
        have hc : s ^ 2 / (r * (r + 2)) * ((r + 2) / s) = s / r := by field_simp
        rw [hc]
      have h2 : -(s / (r + 2)) - 2 * s / (r * (r + 2)) + s / r = 0 := by
        field_simp
        ring
      dsimp only [xTilde]
      rw [h1]
      calc -(s / (r + 2)) • X s -
            (((s / r) • gradient f (Z s) - (s / r) • X s) +
              (2 * s / (r * (r + 2))) • X s)
          = (-(s / (r + 2)) - 2 * s / (r * (r + 2)) + s / r) • X s -
              (s / r) • gradient f (Z s) := by module
        _ = -(s / r) • gradient f (Z s) := by rw [h2, zero_smul, zero_sub, neg_smul]
  obtain ⟨hx_eq, hz_eq⟩ := eqOn_of_isNagSol hf hr hnag htilde
  exact ⟨hx_eq ht, hz_eq ht⟩

/-- **Primal-dual ODE correspondence (`\label{thm:correspondence}`, inverse map)**:
for all `t > 0`, `X(t) = nagVelDual x z r t`, `Z(t) = x(t)`, and
`HasDerivAt x (-(t / (r + 2)) • X t) t`. -/
theorem nag_amd_correspondence_inv {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (hr : 0 < r)
    (x₀ : E) {x z X Z : ℝ → E} (hnag : IsNagSol f r x₀ x z)
    (hamd : IsAmdSol f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀ X Z)
    {t : ℝ} (ht : 0 < t) :
    X t = nagVelDual x z r t ∧ Z t = x t ∧ HasDerivAt x (-(t / (r + 2)) • X t) t := by
  obtain ⟨hx_eq, hz_eq⟩ := nag_amd_correspondence hf hr x₀ hnag hamd ht.le
  have hr_ne : r ≠ 0 := hr.ne'
  have hr2_ne : r + 2 ≠ 0 := by linarith
  have ht_ne : t ≠ 0 := ht.ne'
  have hX : X t = nagVelDual x z r t := by
    rw [nagVelDual_def, hx_eq, hz_eq, sub_sub_cancel, smul_smul]
    have hc : r * (r + 2) / t ^ 2 * (t ^ 2 / (r * (r + 2))) = 1 := by field_simp
    rw [hc, one_smul]
  have hZ : Z t = x t := hx_eq.symm
  have hx_deriv : HasDerivAt x (-(t / (r + 2)) • X t) t := by
    have hxd := (isNagSol_iff.mp hnag).2.2.2.2.1 t ht
    refine hxd.congr_deriv ?_
    rw [hX, nagVelDual_def, smul_smul]
    have hc : -(t / (r + 2)) * (r * (r + 2) / t ^ 2) = -(r / t) := by field_simp
    rw [hc, neg_smul, ← smul_neg, neg_sub]
  exact ⟨hX, hZ, hx_deriv⟩

/-- Derivative identity for the normalized negative velocity:
for any `IsNagSol f r x₀ x z` with `r > 0` and `t > 0`,
`HasDerivAt x (-(t / (r + 2)) • nagVelDual x z r t) t` and
`nagVelDual x z r t = -((r + 2) / t) • deriv x t`. -/
theorem nagVelDual_eq_neg_smul_deriv {r : ℝ} (hr : 0 < r) {f : E → ℝ} {x₀ : E} {x z : ℝ → E}
    (hnag : IsNagSol f r x₀ x z) {t : ℝ} (ht : 0 < t) :
    nagVelDual x z r t = -((r + 2) / t) • deriv x t ∧
      HasDerivAt x (-(t / (r + 2)) • nagVelDual x z r t) t := by
  have hxd := (isNagSol_iff.mp hnag).2.2.2.2.1 t ht
  have hr_ne : r ≠ 0 := hr.ne'
  have hr2_ne : r + 2 ≠ 0 := by linarith
  have ht_ne : t ≠ 0 := ht.ne'
  have heq : nagVelDual x z r t = -((r + 2) / t) • deriv x t := by
    rw [hxd.deriv, nagVelDual_def, neg_smul, smul_smul, ← smul_neg, neg_sub]
    congr 1
    field_simp
  have hd : HasDerivAt x (-(t / (r + 2)) • nagVelDual x z r t) t := by
    refine hxd.congr_deriv ?_
    rw [nagVelDual_def, smul_smul]
    have hc : -(t / (r + 2)) * (r * (r + 2) / t ^ 2) = -(r / t) := by field_simp
    rw [hc, neg_smul, ← smul_neg, neg_sub]
  exact ⟨heq, hd⟩

end Correspondence

/-! ### Velocity Convergence (`thm:correspondence-p`) -/

section VelocityConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Dual-domain membership of velocity (`\label{thm:correspondence-p}` (a))**:
`nagVelDual x z r t ∈ dualDomain f` for all `t > 0`. -/
theorem nagVelDual_mem_dualDomain {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (hr : 0 < r)
    {x₀ : E} {x z : ℝ → E} (hnag : IsNagSol f r x₀ x z) {t : ℝ} (ht : 0 < t) :
    nagVelDual x z r t ∈ dualDomain f := by
  have hamd := isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux f) (by linarith : 0 < r + 2) x₀
  have hX := (nag_amd_correspondence_inv hf hr x₀ hnag hamd ht).1
  rw [← hX]
  exact (isAmdSol_iff.mp hamd).2.2.2.2.1 t ht.le

/-- **Velocity convergence rate (`\label{thm:correspondence-p}` (b))**:
under `HasMinNormPoint f`, for all `t > 0`,
`‖p(t) - p⋆‖^2 ≤ ‖p(t)‖^2 - ‖p⋆‖^2 ≤ 2 (r + 2)^2 D_f(x₀, p⋆) / t^2`. -/
theorem norm_nagVelDual_sub_minNormPoint_sq_le_of_pos {L r : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hr : 0 < r) {x₀ : E} {x z : ℝ → E}
    (hnag : IsNagSol f r x₀ x z) (hmin : HasMinNormPoint f) {t : ℝ} (ht : 0 < t) :
    ‖nagVelDual x z r t - minNormPoint f‖ ^ 2 ≤
        ‖nagVelDual x z r t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ∧
      ‖nagVelDual x z r t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
        2 * (r + 2) ^ 2 * dualDivReal f x₀ (minNormPoint f) / t ^ 2 := by
  have hmem : nagVelDual x z r t ∈ dualDomain f := nagVelDual_mem_dualDomain hf hr hnag ht
  have h1 : ‖nagVelDual x z r t - minNormPoint f‖ ^ 2 ≤
      ‖nagVelDual x z r t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 :=
    hf.norm_sub_minNormPoint_sq_le (subset_closure hmem)
  have hamd := isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux f) (by linarith : 0 < r + 2) x₀
  have hX := (nag_amd_correspondence_inv hf hr x₀ hnag hamd ht).1
  have hF_min : IsMinOn (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (dualDomain f) (minNormPoint f) := by
    intro q hq
    have hnorm := hf.norm_minNormPoint_le_of_mem hq
    have hsq : ‖minNormPoint f‖ ^ 2 ≤ ‖q‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    change (1 / 2 : ℝ) * ‖minNormPoint f‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q‖ ^ 2
    linarith
  have hsub := amd_suboptimal_le hf (isMirrorSmoothOn_half_norm_sq_aux f)
    (by linarith : 2 ≤ r + 2) hamd (hasMinNormPoint_iff.mp hmin) hF_min ht
  rw [hX] at hsub
  have hmul : ‖nagVelDual x z r t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 =
      2 * ((1 / 2 : ℝ) * ‖nagVelDual x z r t‖ ^ 2 - (1 / 2 : ℝ) * ‖minNormPoint f‖ ^ 2) := by
    ring
  have hrhs : 2 * ((r + 2) ^ 2 * dualDivReal f x₀ (minNormPoint f) / t ^ 2) =
      2 * (r + 2) ^ 2 * dualDivReal f x₀ (minNormPoint f) / t ^ 2 := by
    ring
  have h2 : ‖nagVelDual x z r t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      2 * (r + 2) ^ 2 * dualDivReal f x₀ (minNormPoint f) / t ^ 2 := by
    linarith
  exact ⟨h1, h2⟩

end VelocityConvergence

/-! ### Displacement Convergence (`thm:correspondence-q`) -/

section DisplacementConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Integral representation of displacement** via the continuous
AMD trajectory `pCont s := amdX f (fun p ↦ (1/2) ‖p‖^2) (r + 2) x₀ s`. -/
theorem nagDispDual_eq_integral {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (hr : 0 < r)
    {x₀ : E} {x z : ℝ → E} (hnag : IsNagSol f r x₀ x z) {t : ℝ} (ht : 0 < t) :
    nagDispDual x x₀ r t =
      (2 / t ^ 2) • ∫ s in (0 : ℝ)..t,
        s • amdX f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀ s := by
  let X := amdX f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀
  let Z := amdZ f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀
  have hamd := isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux f) (by linarith : 0 < r + 2) x₀
  have hZx := (nag_amd_correspondence hf hr x₀ hnag hamd ht.le).1
  have hZ_int := hamd.z_eq_integral (isMirrorSmoothOn_half_norm_sq_aux f) ht.le
  rw [← hZx] at hZ_int
  have hx_sub : x t - x₀ = -∫ s in (0 : ℝ)..t, (s / (r + 2)) • X s := by
    rw [hZ_int, sub_sub_cancel_left]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [gradient_half_norm_sq_apply]
  have hint_pull :
      (r + 2) • ∫ s in (0 : ℝ)..t, (s / (r + 2)) • X s = ∫ s in (0 : ℝ)..t, s • X s := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_smul]
    have hr2_ne : r + 2 ≠ 0 := by linarith
    have hc : (r + 2) * (s / (r + 2)) = s := by field_simp
    rw [hc]
  rw [nagDispDual_def, hx_sub, smul_neg, neg_smul, neg_neg, ← hint_pull, smul_smul]
  congr 1
  ring

/-- **Integral representation of displacement in terms of `nagVelDual`** for `t > 0`. -/
theorem nagDispDual_eq_integral_velDual {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hr : 0 < r) {x₀ : E} {x z : ℝ → E} (hnag : IsNagSol f r x₀ x z) {t : ℝ} (ht : 0 < t) :
    nagDispDual x x₀ r t = (2 / t ^ 2) • ∫ s in (0 : ℝ)..t, s • nagVelDual x z r s := by
  rw [nagDispDual_eq_integral hf hr hnag ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.le] at hs
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simp
  · have hamd :=
      isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux f) (by linarith : 0 < r + 2) x₀
    rw [(nag_amd_correspondence_inv hf hr x₀ hnag hamd hs_pos).1]

/-- **Dual-domain membership of displacement (`\label{thm:correspondence-q}` (a))**:
`nagDispDual x x₀ r t ∈ dualDomain f` for all `t > 0`. -/
theorem nagDispDual_mem_dualDomain {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) (hr : 0 < r)
    {x₀ : E} {x z : ℝ → E} (hnag : IsNagSol f r x₀ x z) {t : ℝ} (ht : 0 < t) :
    nagDispDual x x₀ r t ∈ dualDomain f := by
  let X := amdX f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀
  let Z := amdZ f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀
  have hamd := isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux f) (by linarith : 0 < r + 2) x₀
  rcases isAmdSol_iff.mp hamd with ⟨hX_cd, hZ_cd, _, _, _, _, _⟩
  have hX_cont : ContinuousOn X (Icc 0 t) := hX_cd.continuousOn.mono Icc_subset_Ici_self
  have hZ_cont : ContinuousOn Z (Icc 0 t) := hZ_cd.continuousOn.mono Icc_subset_Ici_self
  let φ : ℝ → ℝ := fun τ ↦ ⟪gradient f (Z τ), Z τ⟫_ℝ - f (Z τ)
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    ((hf.continuous_grad.comp_continuousOn hZ_cont).inner hZ_cont).sub
      (hf.continuous.comp_continuousOn hZ_cont)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hφ_cont
  have hsX_int : IntervalIntegrable (fun s : ℝ ↦ s • X s) volume 0 t :=
    (continuousOn_id.smul hX_cont).intervalIntegrable_of_Icc ht.le
  have ht_ne : t ≠ 0 := ht.ne'
  have hw_int : ∫ s in (0 : ℝ)..t, (2 / t ^ 2) * s = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
  rw [mem_dualDomain_iff]
  intro htop
  have hbound : TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (f u : EReal))
      (nagDispDual x x₀ r t) ≤ (M : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
    rw [innerₗ_apply_apply, EReal.coe_sub_le_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hinner_int : ⟪y, nagDispDual x x₀ r t⟫_ℝ =
        ∫ s in (0 : ℝ)..t, ((2 / t ^ 2) * s) * ⟪y, X s⟫_ℝ := by
      have hcomm := ((innerSL ℝ y).intervalIntegral_comp_comm hsX_int).symm
      simp only [innerSL_apply_apply] at hcomm
      rw [nagDispDual_eq_integral hf hr hnag ht, real_inner_smul_right, hcomm,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [real_inner_smul_right]
      ring
    have hfy_int : f y = ∫ s in (0 : ℝ)..t, ((2 / t ^ 2) * s) * f y := by
      rw [intervalIntegral.integral_mul_const, hw_int, one_mul]
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ ((2 / t ^ 2) * s) * ⟪y, X s⟫_ℝ) volume 0 t :=
      ((continuousOn_const.mul continuousOn_id).mul
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ y) _).inner
          hX_cont)).intervalIntegrable_of_Icc ht.le
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ ((2 / t ^ 2) * s) * f y) volume 0 t :=
      ((continuousOn_const.mul continuousOn_id).mul
        continuousOn_const).intervalIntegrable_of_Icc ht.le
    have hsub_int : ⟪y, nagDispDual x x₀ r t⟫_ℝ - f y =
        ∫ s in (0 : ℝ)..t, ((2 / t ^ 2) * s) * (⟪y, X s⟫_ℝ - f y) := by
      rw [hinner_int]
      nth_rw 1 [hfy_int]
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hM_int : ∫ s in (0 : ℝ)..t, ((2 / t ^ 2) * s) * M = M := by
      rw [intervalIntegral.integral_mul_const, hw_int, one_mul]
    have hR : 0 < r + 2 := by linarith
    have hunit_le : ∀ s ∈ Icc (0 : ℝ) t, ⟪y, X s⟫_ℝ - f y ≤ M := fun s hs ↦ by
      have hX_unit : X s =
          ∫ v in (0 : ℝ)..1, gradient f (Z (s * v ^ (1 / (r + 2)))) :=
        hamd.x_eq_integral_unit hf hR hs.1
      have hunit_cont :
          ContinuousOn (fun v : ℝ ↦ gradient f (Z (s * v ^ (1 / (r + 2))))) (Icc 0 1) := by
        refine hf.continuous_grad.comp_continuousOn (hZ_cont.comp ?_ fun v hv ↦ ?_)
        · exact (continuous_const.mul
            (continuous_id.rpow_const (fun _ ↦ Or.inr (one_div_pos.mpr hR).le))).continuousOn
        · exact ⟨mul_nonneg hs.1 (Real.rpow_nonneg hv.1 _),
            (mul_le_of_le_one_right hs.1
              (Real.rpow_le_one hv.1 hv.2 (one_div_pos.mpr hR).le)).trans hs.2⟩
      have hint_u :
          IntervalIntegrable (fun v : ℝ ↦ gradient f (Z (s * v ^ (1 / (r + 2))))) volume 0 1 :=
        hunit_cont.intervalIntegrable_of_Icc zero_le_one
      have hinner_u : ⟪y, X s⟫_ℝ =
          ∫ v in (0 : ℝ)..1, ⟪y, gradient f (Z (s * v ^ (1 / (r + 2))))⟫_ℝ := by
        have hc := ((innerSL ℝ y).intervalIntegral_comp_comm hint_u).symm
        simpa [innerSL_apply_apply, hX_unit] using hc
      have hfy_u : f y = ∫ _ in (0 : ℝ)..1, f y := by simp
      have hsub_u : ⟪y, X s⟫_ℝ - f y =
          ∫ v in (0 : ℝ)..1, (⟪y, gradient f (Z (s * v ^ (1 / (r + 2))))⟫_ℝ - f y) := by
        rw [hinner_u]
        nth_rw 1 [hfy_u]
        exact (intervalIntegral.integral_sub
          ((continuousOn_const.inner hunit_cont).intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const).symm
      rw [hsub_u]
      have hmono_u : ∫ v in (0 : ℝ)..1, (⟪y, gradient f (Z (s * v ^ (1 / (r + 2))))⟫_ℝ - f y) ≤
          ∫ _ in (0 : ℝ)..1, M := by
        have hi_unit :
            IntervalIntegrable
              (fun v : ℝ ↦ ⟪y, gradient f (Z (s * v ^ (1 / (r + 2))))⟫_ℝ - f y)
              volume 0 1 :=
          ((continuousOn_const.inner hunit_cont).sub
            continuousOn_const).intervalIntegrable_of_Icc zero_le_one
        refine intervalIntegral.integral_mono_on zero_le_one hi_unit intervalIntegrable_const
          fun v hv ↦ ?_
        have hmem : s * v ^ (1 / (r + 2)) ∈ Icc 0 t :=
          ⟨mul_nonneg hs.1 (Real.rpow_nonneg hv.1 _),
            (mul_le_of_le_one_right hs.1
              (Real.rpow_le_one hv.1 hv.2 (one_div_pos.mpr hR).le)).trans hs.2⟩
        have htan := hf.add_inner_le (Z (s * v ^ (1 / (r + 2)))) y
        rw [inner_sub_right, real_inner_comm y] at htan
        have hφ_le : φ (s * v ^ (1 / (r + 2))) ≤ M := hM (mem_image_of_mem φ hmem)
        dsimp only [φ] at hφ_le
        linarith
      simpa using hmono_u
    have hi_lhs :
        IntervalIntegrable (fun s : ℝ ↦ ((2 / t ^ 2) * s) * (⟪y, X s⟫_ℝ - f y)) volume 0 t :=
      ((continuousOn_const.mul continuousOn_id).mul
        (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ y) _).inner hX_cont).sub
          continuousOn_const)).intervalIntegrable_of_Icc ht.le
    have hi_rhs :
        IntervalIntegrable (fun s : ℝ ↦ ((2 / t ^ 2) * s) * M) volume 0 t :=
      ((continuousOn_const.mul continuousOn_id).mul
        continuousOn_const).intervalIntegrable_of_Icc ht.le
    have hmono : ∫ s in (0 : ℝ)..t, ((2 / t ^ 2) * s) * (⟪y, X s⟫_ℝ - f y) ≤
        ∫ s in (0 : ℝ)..t, ((2 / t ^ 2) * s) * M :=
      intervalIntegral.integral_mono_on ht.le hi_lhs hi_rhs
        fun s hs ↦ mul_le_mul_of_nonneg_left (hunit_le s hs) (mul_nonneg (by positivity) hs.1)
    linarith [hsub_int, hM_int, hmono]
  rw [htop] at hbound
  exact (EReal.coe_lt_top M).not_ge hbound

/-- **Displacement convergence rate (`\label{thm:correspondence-q}` (b))**:
under `HasMinNormPoint f`, for all `t > 0`,
`‖q(t) - p⋆‖^2 ≤ 8 (r + 2)^2 D_f(x₀, p⋆) / t^2`. -/
theorem norm_nagDispDual_sub_minNormPoint_sq_le {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hr : 0 < r) {x₀ : E} {x z : ℝ → E} (hnag : IsNagSol f r x₀ x z)
    (hmin : HasMinNormPoint f) {t : ℝ} (ht : 0 < t) :
    ‖nagDispDual x x₀ r t - minNormPoint f‖ ^ 2 ≤
      8 * (r + 2) ^ 2 * dualDivReal f x₀ (minNormPoint f) / t ^ 2 := by
  let pStar := minNormPoint f
  let D : ℝ := dualDivReal f x₀ pStar
  let X := amdX f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀
  have hD_nn : 0 ≤ D := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  have hamd := isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux f) (by linarith : 0 < r + 2) x₀
  have hX_cont : ContinuousOn X (Icc 0 t) :=
    (isAmdSol_iff.mp hamd).1.continuousOn.mono Icc_subset_Ici_self
  have hsX_int : IntervalIntegrable (fun s : ℝ ↦ s • X s) volume 0 t :=
    (continuousOn_id.smul hX_cont).intervalIntegrable_of_Icc ht.le
  have hsp_int : IntervalIntegrable (fun s : ℝ ↦ s • pStar) volume 0 t :=
    (continuousOn_id.smul continuousOn_const).intervalIntegrable_of_Icc ht.le
  have ht_ne : t ≠ 0 := ht.ne'
  have hp_eval : (2 / t ^ 2) • ∫ s in (0 : ℝ)..t, s • pStar = pStar := by
    rw [intervalIntegral.integral_smul_const, integral_id, smul_smul]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hc : (2 / t ^ 2) * (t ^ 2 / 2) = 1 := by field_simp
    rw [hc, one_smul]
  have hdiff_eq : nagDispDual x x₀ r t - pStar =
      (2 / t ^ 2) • ∫ s in (0 : ℝ)..t, s • (X s - pStar) := by
    rw [nagDispDual_eq_integral hf hr hnag ht]
    change ((2 / t ^ 2) • ∫ s in (0 : ℝ)..t, s • X s) - pStar = _
    nth_rw 1 [← hp_eval]
    rw [← smul_sub, ← intervalIntegral.integral_sub hsX_int hsp_int]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ (smul_sub s (X s) pStar).symm
  have hsnorm_int : IntervalIntegrable (fun s : ℝ ↦ s * ‖X s - pStar‖) volume 0 t :=
    (continuousOn_id.mul (hX_cont.sub continuousOn_const).norm).intervalIntegrable_of_Icc ht.le
  have hnorm_le : ‖nagDispDual x x₀ r t - pStar‖ ≤
      2 * (r + 2) * Real.sqrt (2 * D) / t := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : ‖∫ s in (0 : ℝ)..t, s • (X s - pStar)‖ ≤
        ∫ s in (0 : ℝ)..t, (r + 2) * Real.sqrt (2 * D) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans ?_
      have heq_int : ∫ s in (0 : ℝ)..t, ‖s • (X s - pStar)‖ =
          ∫ s in (0 : ℝ)..t, s * ‖X s - pStar‖ := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.le] at hs
        rw [norm_smul, Real.norm_of_nonneg hs.1]
      rw [heq_int]
      refine intervalIntegral.integral_mono_on ht.le hsnorm_int intervalIntegrable_const
        fun s hs ↦ ?_
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · rw [zero_mul]; positivity
      · have hX_s := (nag_amd_correspondence_inv hf hr x₀ hnag hamd hs_pos).1
        have hrate := (norm_nagVelDual_sub_minNormPoint_sq_le_of_pos hf hr hnag hmin hs_pos).2
        have h1 := (norm_nagVelDual_sub_minNormPoint_sq_le_of_pos hf hr hnag hmin hs_pos).1
        rw [← hX_s] at h1 hrate
        have hsq : ‖X s - pStar‖ ^ 2 ≤ 2 * (r + 2) ^ 2 * D / s ^ 2 := h1.trans hrate
        have hsqrt := Real.le_sqrt_of_sq_le hsq
        have hrt : Real.sqrt (2 * (r + 2) ^ 2 * D / s ^ 2) =
            (r + 2) * Real.sqrt (2 * D) / s := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hs_pos.le,
            show 2 * (r + 2) ^ 2 * D = (r + 2) ^ 2 * (2 * D) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        rw [hrt] at hsqrt
        have hmul := mul_le_mul_of_nonneg_left hsqrt hs_pos.le
        rwa [mul_div_cancel₀ _ hs_pos.ne'] at hmul
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at htri
    calc (2 / t ^ 2) * ‖∫ s in (0 : ℝ)..t, s • (X s - pStar)‖
        ≤ (2 / t ^ 2) * (t * ((r + 2) * Real.sqrt (2 * D))) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = 2 * (r + 2) * Real.sqrt (2 * D) / t := by
          field_simp
  have hsq := sq_le_sq' (by linarith [norm_nonneg (nagDispDual x x₀ r t - pStar)]) hnorm_le
  have hrhs : (2 * (r + 2) * Real.sqrt (2 * D) / t) ^ 2 = 8 * (r + 2) ^ 2 * D / t ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  exact hsq.trans_eq hrhs

omit [CompleteSpace E] in
private lemma weighted_sq_integral_le {t : ℝ} (ht : 0 < t) {w : ℝ → E}
    (hw : ContinuousOn w (Icc 0 t)) :
    ‖∫ s in (0 : ℝ)..t, s • w s‖ ^ 2 ≤
      (t ^ 2 / 2) * ∫ s in (0 : ℝ)..t, s * ‖w s‖ ^ 2 := by
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ s * ‖w s‖) volume 0 t :=
    (continuousOn_id.mul hw.norm).intervalIntegrable_of_Icc ht.le
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ s * ‖w s‖ ^ 2) volume 0 t :=
    (continuousOn_id.mul (hw.norm.pow 2)).intervalIntegrable_of_Icc ht.le
  have hints : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 t :=
    continuousOn_id.intervalIntegrable_of_Icc ht.le
  let I1 : ℝ := t ^ 2 / 2
  let J : ℝ := ∫ s in (0 : ℝ)..t, s * ‖w s‖
  let I2 : ℝ := ∫ s in (0 : ℝ)..t, s * ‖w s‖ ^ 2
  have hI1_pos : 0 < I1 := by dsimp [I1]; positivity
  have hI1_eq : ∫ s in (0 : ℝ)..t, s = I1 := by simp [I1, integral_id]
  let α : ℝ := J / I1
  have hquad_nn : 0 ≤ ∫ s in (0 : ℝ)..t, s * (‖w s‖ - α) ^ 2 := by
    refine intervalIntegral.integral_nonneg ht.le fun s hs ↦ ?_
    exact mul_nonneg hs.1 (sq_nonneg _)
  have hexp : ∫ s in (0 : ℝ)..t, s * (‖w s‖ - α) ^ 2 = I2 - 2 * α * J + α ^ 2 * I1 := by
    have hsplit : (fun s : ℝ ↦ s * (‖w s‖ - α) ^ 2) =
        fun s : ℝ ↦ (s * ‖w s‖ ^ 2 - (2 * α) * (s * ‖w s‖)) + α ^ 2 * s := by
      ext s; ring
    rw [hsplit, intervalIntegral.integral_add ((hint2.sub (hint1.const_mul (2 * α))))
        (hints.const_mul (α ^ 2)),
      intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * α)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI1_eq]
  rw [hexp] at hquad_nn
  have hJ_sq : J ^ 2 ≤ I1 * I2 := by
    have h1 : I2 - 2 * (J / I1) * J + (J / I1) ^ 2 * I1 = I2 - J ^ 2 / I1 := by
      have hI1_ne : I1 ≠ 0 := hI1_pos.ne'
      field_simp
      ring
    dsimp only [α] at hquad_nn
    rw [h1] at hquad_nn
    have hle : J ^ 2 / I1 ≤ I2 := by linarith
    exact (div_le_iff₀ hI1_pos).mp hle |>.trans_eq (mul_comm _ _)
  have hnorm_le : ‖∫ s in (0 : ℝ)..t, s • w s‖ ≤ J := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans_eq ?_
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.le] at hs
    rw [norm_smul, Real.norm_of_nonneg hs.1]
  have hnorm_sq : ‖∫ s in (0 : ℝ)..t, s • w s‖ ^ 2 ≤ J ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∫ s in (0 : ℝ)..t, s • w s)]) hnorm_le
  exact hnorm_sq.trans hJ_sq

/-- **Cleared-denominator norm-gap rate for `q(t)` (`\label{thm:correspondence-q}` (c))**:
for `C' := 2 * ∫ s in 0..1, s * (‖pCont s‖^2 - ‖p⋆‖^2)` and all `t ≥ 1`,
`‖q(t)‖^2 - ‖p⋆‖^2 ≤ C' / t^2 + 4 (r + 2)^2 D_f(x₀, p⋆) * (Real.log t / t^2)`. -/
theorem norm_nagDispDual_sq_sub_minNormPoint_sq_le_cleared {L r : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hr : 0 < r) {x₀ : E} {x z : ℝ → E}
    (hnag : IsNagSol f r x₀ x z) (hmin : HasMinNormPoint f) {t : ℝ} (ht : 1 ≤ t) :
    ‖nagDispDual x x₀ r t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      (2 * ∫ s in (0 : ℝ)..1, s *
        (‖amdX f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀ s‖ ^ 2 -
          ‖minNormPoint f‖ ^ 2)) / t ^ 2 +
        4 * (r + 2) ^ 2 * dualDivReal f x₀ (minNormPoint f) * (Real.log t / t ^ 2) := by
  let pStar := minNormPoint f
  let D : ℝ := dualDivReal f x₀ pStar
  let X := amdX f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hamd := isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux f) (by linarith : 0 < r + 2) x₀
  have hX_cont : ContinuousOn X (Icc 0 t) :=
    (isAmdSol_iff.mp hamd).1.continuousOn.mono Icc_subset_Ici_self
  have hcs := weighted_sq_integral_le ht_pos hX_cont
  have hq_norm_sq : ‖nagDispDual x x₀ r t‖ ^ 2 ≤
      (2 / t ^ 2) * ∫ s in (0 : ℝ)..t, s * ‖X s‖ ^ 2 := by
    rw [nagDispDual_eq_integral hf hr hnag ht_pos, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (2 / t ^ 2))
    have hc : (2 / t ^ 2) ^ 2 * ((t ^ 2 / 2) * ∫ s in (0 : ℝ)..t, s * ‖X s‖ ^ 2) =
        (2 / t ^ 2) * ∫ s in (0 : ℝ)..t, s * ‖X s‖ ^ 2 := by
      field_simp
    exact hmul.trans_eq hc
  have hp_int : (2 / t ^ 2) * ∫ s in (0 : ℝ)..t, s * ‖pStar‖ ^ 2 = ‖pStar‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
  have hint_x : IntervalIntegrable (fun s : ℝ ↦ s * ‖X s‖ ^ 2) volume 0 t :=
    (continuousOn_id.mul (hX_cont.norm.pow 2)).intervalIntegrable_of_Icc ht_pos.le
  have hint_p : IntervalIntegrable (fun s : ℝ ↦ s * ‖pStar‖ ^ 2) volume 0 t :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc ht_pos.le
  have hsub_int : ‖nagDispDual x x₀ r t‖ ^ 2 - ‖pStar‖ ^ 2 ≤
      (2 / t ^ 2) * ∫ s in (0 : ℝ)..t, s * (‖X s‖ ^ 2 - ‖pStar‖ ^ 2) := by
    have h1 := sub_le_sub_right hq_norm_sq (‖pStar‖ ^ 2)
    nth_rw 2 [← hp_int] at h1
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_x hint_p] at h1
    refine h1.trans_eq ?_
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  let g : ℝ → ℝ := fun s ↦ s * (‖X s‖ ^ 2 - ‖pStar‖ ^ 2)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    continuousOn_id.mul ((hX_cont.norm.pow 2).sub continuousOn_const)
  have hg_01 : IntervalIntegrable g volume 0 1 :=
    (hg_cont.mono (Icc_subset_Icc_right ht)).intervalIntegrable_of_Icc zero_le_one
  have hg_1t : IntervalIntegrable g volume 1 t :=
    (hg_cont.mono (Icc_subset_Icc_left zero_le_one)).intervalIntegrable_of_Icc ht
  have hsplit : ∫ s in (0 : ℝ)..t, g s =
      (∫ s in (0 : ℝ)..1, g s) + ∫ s in (1 : ℝ)..t, g s :=
    (intervalIntegral.integral_add_adjacent_intervals hg_01 hg_1t).symm
  have htail : ∫ s in (1 : ℝ)..t, g s ≤ 2 * (r + 2) ^ 2 * D * Real.log t := by
    have hinv_cont : ContinuousOn (fun s : ℝ ↦ (2 * (r + 2) ^ 2 * D) * s⁻¹) (Icc 1 t) :=
      continuousOn_const.mul
        (continuousOn_id.inv₀ fun s hs ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))
    have hinv_int : IntervalIntegrable (fun s : ℝ ↦ (2 * (r + 2) ^ 2 * D) * s⁻¹) volume 1 t :=
      hinv_cont.intervalIntegrable_of_Icc ht
    have hmono : ∫ s in (1 : ℝ)..t, g s ≤
        ∫ s in (1 : ℝ)..t, (2 * (r + 2) ^ 2 * D) * s⁻¹ := by
      refine intervalIntegral.integral_mono_on ht hg_1t hinv_int fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
      have hX_s := (nag_amd_correspondence_inv hf hr x₀ hnag hamd hs_pos).1
      have hrate := (norm_nagVelDual_sub_minNormPoint_sq_le_of_pos hf hr hnag hmin hs_pos).2
      rw [← hX_s] at hrate
      have hmul := mul_le_mul_of_nonneg_left hrate hs_pos.le
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hrhs : s * (2 * (r + 2) ^ 2 * D / s ^ 2) = (2 * (r + 2) ^ 2 * D) * s⁻¹ := by
        field_simp
      exact hmul.trans_eq hrhs
    have hlog_eval : ∫ s in (1 : ℝ)..t, (2 * (r + 2) ^ 2 * D) * s⁻¹ =
        2 * (r + 2) ^ 2 * D * Real.log t := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one ht_pos, div_one]
    exact hmono.trans_eq hlog_eval
  have hcomb : (2 / t ^ 2) * ∫ s in (0 : ℝ)..t, g s ≤
      (2 * ∫ s in (0 : ℝ)..1, g s) / t ^ 2 + 4 * (r + 2) ^ 2 * D * (Real.log t / t ^ 2) := by
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right htail (∫ s in (0 : ℝ)..1, g s))
      (by positivity : 0 ≤ 2 / t ^ 2)
    refine hmul.trans_eq ?_
    ring
  exact hsub_int.trans hcomb

/-- **Log-corrected norm-gap convergence rate for `q(t)` (`\label{thm:correspondence-q}` (c))**:
under `HasMinNormPoint f`, there exists `C : ℝ` independent of `t` such that for all `t ≥ 1`,
`‖q(t)‖^2 - ‖p⋆‖^2 ≤ 4 (r + 2)^2 D_f(x₀, p⋆) ((C + Real.log t) / t^2)`. -/
theorem norm_nagDispDual_sq_sub_minNormPoint_sq_le {L r : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hr : 0 < r) {x₀ : E} {x z : ℝ → E} (hnag : IsNagSol f r x₀ x z)
    (hmin : HasMinNormPoint f) :
    ∃ C : ℝ, ∀ t ≥ 1,
      ‖nagDispDual x x₀ r t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
        4 * (r + 2) ^ 2 * dualDivReal f x₀ (minNormPoint f) * ((C + Real.log t) / t ^ 2) := by
  let D : ℝ := dualDivReal f x₀ (minNormPoint f)
  have hD_nn : 0 ≤ D := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · refine ⟨0, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hq_sq := norm_nagDispDual_sub_minNormPoint_sq_le hf hr hnag hmin ht_pos
    change ‖nagDispDual x x₀ r t - minNormPoint f‖ ^ 2 ≤ 8 * (r + 2) ^ 2 * D / t ^ 2 at hq_sq
    rw [← hD0, mul_zero, zero_div] at hq_sq
    have hq_eq : nagDispDual x x₀ r t = minNormPoint f :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hq_sq (sq_nonneg _))))
    change ‖nagDispDual x x₀ r t‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      4 * (r + 2) ^ 2 * D * ((0 + Real.log t) / t ^ 2)
    rw [hq_eq, sub_self, ← hD0, mul_zero, zero_mul]
  · let C' : ℝ := 2 * ∫ s in (0 : ℝ)..1, s *
      (‖amdX f (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) x₀ s‖ ^ 2 - ‖minNormPoint f‖ ^ 2)
    have hdenom_pos : 0 < 4 * (r + 2) ^ 2 * D := by positivity
    refine ⟨C' / (4 * (r + 2) ^ 2 * D), fun t ht ↦ ?_⟩
    have hcl := norm_nagDispDual_sq_sub_minNormPoint_sq_le_cleared hf hr hnag hmin ht
    have hdenom_ne : 4 * (r + 2) ^ 2 * D ≠ 0 := hdenom_pos.ne'
    have heq : 4 * (r + 2) ^ 2 * D * ((C' / (4 * (r + 2) ^ 2 * D) + Real.log t) / t ^ 2) =
        C' / t ^ 2 + 4 * (r + 2) ^ 2 * D * (Real.log t / t ^ 2) := by
      field_simp
    exact hcl.trans_eq heq.symm

end DisplacementConvergence

/-! ### Tightness Counterexample (`eg:tight`) -/

section TightnessExample

/-- 1D tightness counterexample potential for `α > 0`:
`tightFun α x = (x + 1)^{-α} - x - 1` for `x ≥ 0` and `-(1 + α) x` for `x < 0`. -/
def tightFun (α x : ℝ) : ℝ :=
  if 0 ≤ x then (x + 1) ^ (-α) - x - 1 else -(1 + α) * x

/-- Defining formula for `tightFun`. -/
theorem tightFun_def (α x : ℝ) :
    tightFun α x = if 0 ≤ x then (x + 1) ^ (-α) - x - 1 else -(1 + α) * x := by
  rfl

/-- Evaluation of `tightFun α` on `x ≥ 0`. -/
@[simp]
theorem tightFun_apply_nonneg {α x : ℝ} (hx : 0 ≤ x) :
    tightFun α x = (x + 1) ^ (-α) - x - 1 := by
  rw [tightFun_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `tightFun α` on `x < 0`. -/
@[simp]
theorem tightFun_apply_neg {α x : ℝ} (hx : x < 0) :
    tightFun α x = -(1 + α) * x := by
  rw [tightFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]

private def tightFunDeriv (α x : ℝ) : ℝ :=
  if 0 ≤ x then -α * (x + 1) ^ (-α - 1) - 1 else -(1 + α)

private lemma hasDerivAt_tightFun_nonneg_aux (α x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun y : ℝ ↦ (y + 1) ^ (-α) - y - 1) (-α * (x + 1) ^ (-α - 1) - 1) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hpow := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx1)).comp x h1
  have h2 := (hpow.sub (hasDerivAt_id x)).sub_const 1
  refine h2.congr_deriv ?_
  simp only [mul_one]

/-- Exact derivative `HasDerivAt (tightFun α) ... x` everywhere on `ℝ`. -/
theorem hasDerivAt_tightFun {α : ℝ} (x : ℝ) :
    HasDerivAt (tightFun α)
      (if 0 ≤ x then -α * (x + 1) ^ (-α - 1) - 1 else -(1 + α)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hlin : HasDerivAt (fun y : ℝ ↦ -(1 + α) * y) (-(1 + α)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(1 + α))
    have hev : (fun y : ℝ ↦ -(1 + α) * y) =ᶠ[𝓝 x] tightFun α := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      rw [tightFun_apply_neg hy]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]
    exact hlin.congr_of_eventuallyEq hev.symm
  · have hr_within :
        HasDerivWithinAt (tightFun α) (-(1 + α)) (Ici 0) 0 := by
      have h0 := (hasDerivAt_tightFun_nonneg_aux α 0 (by norm_num)).hasDerivWithinAt
        (s := Ici 0)
      have heq : EqOn (tightFun α) (fun y : ℝ ↦ (y + 1) ^ (-α) - y - 1) (Ici 0) :=
        fun y hy ↦ tightFun_apply_nonneg hy
      refine (h0.congr heq (tightFun_apply_nonneg le_rfl)).congr_deriv ?_
      simp [zero_add, Real.one_rpow]
      ring
    have hl_within :
        HasDerivWithinAt (tightFun α) (-(1 + α)) (Iic 0) 0 := by
      have hlin : HasDerivWithinAt (fun y : ℝ ↦ -(1 + α) * y) (-(1 + α)) (Iic 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(1 + α))).hasDerivWithinAt
      refine hlin.congr (fun y hy ↦ ?_) (by simp)
      rcases (mem_Iic.mp hy).eq_or_lt with rfl | hy_neg
      · simp
      · rw [tightFun_apply_neg hy_neg]
    have hunion := hl_within.union hr_within
    rw [Iic_union_Ici] at hunion
    refine (hunion.hasDerivAt Filter.univ_mem).congr_deriv ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, zero_add, Real.one_rpow]
    ring
  · have haux := hasDerivAt_tightFun_nonneg_aux α x (by linarith)
    have hev : (fun y : ℝ ↦ (y + 1) ^ (-α) - y - 1) =ᶠ[𝓝 x] tightFun α := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [tightFun_apply_nonneg (mem_Ioi.mp hy).le]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    exact haux.congr_of_eventuallyEq hev.symm

/-- Exact pointwise gradient `gradient (tightFun α) x` on `ℝ`. -/
theorem gradient_tightFun (α x : ℝ) :
    gradient (tightFun α) x =
      if 0 ≤ x then -α * (x + 1) ^ (-α - 1) - 1 else -(1 + α) :=
  (hasGradientAt_real_iff_hasDerivAt.mpr (hasDerivAt_tightFun x)).gradient

private lemma tightFunDeriv_monotone {α : ℝ} (hα : 0 < α) : Monotone (tightFunDeriv α) := by
  intro x y hxy
  dsimp only [tightFunDeriv]
  split_ifs with hx hy hy
  · have hx1 : 0 < x + 1 := by linarith
    have hpow : (y + 1) ^ (-α - 1) ≤ (x + 1) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hx1 (by linarith) (by linarith)
    nlinarith
  · exfalso; linarith
  · have hy1 : 1 ≤ y + 1 := by linarith
    have hpow : (y + 1) ^ (-α - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
    nlinarith
  · rfl

private lemma tightFunDeriv_bounds {α : ℝ} (hα : 0 < α) (x : ℝ) :
    -(1 + α) ≤ tightFunDeriv α x ∧ tightFunDeriv α x < -1 := by
  dsimp only [tightFunDeriv]
  split_ifs with hx
  · have hx1 : 1 ≤ x + 1 := by linarith
    have hpow_pos : 0 < (x + 1) ^ (-α - 1) := Real.rpow_pos_of_pos (by linarith) _
    have hpow_le : (x + 1) ^ (-α - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    constructor <;> nlinarith
  · constructor <;> linarith

private lemma abs_tightFunDeriv_sub_le {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    |tightFunDeriv α x - tightFunDeriv α y| ≤ α * (α + 1) * |x - y| := by
  let g : ℝ → ℝ := fun z ↦ -α * (z + 1) ^ (-α - 1) - 1
  have hg_lip : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |g u - g v| ≤ α * (α + 1) * |u - v| := by
    intro u v hu hv
    wlog huv : u ≤ v generalizing u v
    · simpa [abs_sub_comm] using this v u hv hu (le_of_not_ge huv)
    have hderiv : ∀ z ∈ Icc u v,
        HasDerivAt g (α * (α + 1) * (z + 1) ^ (-α - 2)) z := fun z hz ↦ by
      have hz1 : z + 1 ≠ 0 := by linarith [hu, hz.1]
      have h1 : HasDerivAt (fun w : ℝ ↦ w + 1) 1 z := (hasDerivAt_id z).add_const 1
      have hpow := (Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl hz1)).comp z h1
      have hd := (hpow.const_mul (-α)).sub_const 1
      refine hd.congr_deriv ?_
      have hexp : -α - 1 - 1 = -α - 2 := by ring
      rw [hexp]
      ring
    have hnorm : ∀ z ∈ Icc u v, ‖α * (α + 1) * (z + 1) ^ (-α - 2)‖ ≤ α * (α + 1) := by
      intro z hz
      have hz1 : 1 ≤ z + 1 := by linarith [hu, hz.1]
      have hpow_pos : 0 ≤ (z + 1) ^ (-α - 2) := Real.rpow_nonneg (by linarith) _
      have hpow_le : (z + 1) ^ (-α - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith)
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_pos hα (by linarith : 0 < α + 1)]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun z ↦ α * (α + 1) * (z + 1) ^ (-α - 2))
      (fun z hz ↦ (hderiv z hz).hasDerivWithinAt) hnorm (convex_Icc u v)
      (right_mem_Icc.mpr huv) (left_mem_Icc.mpr huv)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
  have hg0 : tightFunDeriv α 0 = -(1 + α) := by
    simp [tightFunDeriv, zero_add, Real.one_rpow]; ring
  dsimp only [tightFunDeriv]
  split_ifs with hx hy hy
  · exact hg_lip x y hx hy
  · have hy_neg : y < 0 := not_le.mp hy
    have h1 := hg_lip x 0 hx le_rfl
    have hg0' : g 0 = -(1 + α) := by simp [g]; ring
    rw [hg0'] at h1
    have hdist : |x - 0| ≤ |x - y| := by
      rw [sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  · have hx_neg : x < 0 := not_le.mp hx
    have h1 := hg_lip 0 y le_rfl hy
    have hg0' : g 0 = -(1 + α) := by simp [g]; ring
    rw [hg0'] at h1
    have hdist : |0 - y| ≤ |x - y| := by
      rw [zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  · simp [mul_nonneg (by positivity : 0 ≤ α * (α + 1)) (abs_nonneg _)]

/-- **Smooth convexity of the 1D tightness example**:
for `α > 0`, `tightFun α ∈ IsSmoothConvex (α * (α + 1))`. -/
theorem tightFun_isSmoothConvex {α : ℝ} (hα : 0 < α) :
    IsSmoothConvex (α * (α + 1)) (tightFun α) := by
  have hconv : ConvexOn ℝ univ (tightFun α) := by
    have hsc := (strongConvexOn_iff_monotoneOn_deriv_sub
      (f := tightFun α) (g := tightFunDeriv α) convex_univ (m := 0)
      (fun x _ ↦ hasDerivAt_tightFun x)).mpr ?_
    · exact strongConvexOn_zero.mp hsc
    · simpa [sub_zero] using (tightFunDeriv_monotone hα).monotoneOn univ
  rw [isSmoothConvex_iff]
  refine ⟨by positivity, hconv, by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_tightFun]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_real_iff_hasDerivAt.mpr (hasDerivAt_tightFun x))
  · rw [gradient_tightFun, gradient_tightFun, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_tightFunDeriv_sub_le hα x y

/-- **Dual domain of `tightFun α`**:
for `α > 0`, `dualDomain (tightFun α) = Set.Icc (-(1 + α)) (-1)`. -/
theorem dualDomain_tightFun {α : ℝ} (hα : 0 < α) :
    dualDomain (tightFun α) = Icc (-(1 + α)) (-1) := by
  ext p
  rw [mem_dualDomain_iff, mem_Icc]
  constructor
  · intro hne
    by_contra! hp
    let M : ℝ := (TauCeti.fenchelConjugate (innerₗ ℝ)
      (fun z : ℝ ↦ (tightFun α z : EReal)) p).toReal
    rcases lt_or_ge p (-(1 + α)) with hlow | hlow
    · have hden : p + 1 + α < 0 := by linarith
      let x : ℝ := min (-1 : ℝ) ((M + 1) / (p + 1 + α))
      have hx_neg : x < 0 := (min_le_left _ _).trans_lt (by norm_num)
      have hx_le : x ≤ (M + 1) / (p + 1 + α) := min_le_right _ _
      have hmul : M + 1 ≤ x * (p + 1 + α) := by
        have h1 := mul_le_mul_of_nonpos_right hx_le hden.le
        rwa [div_mul_cancel₀ _ hden.ne] at h1
      have hfy := TauCeti.inner_le_add_toReal_fenchelConjugate hne x
      rw [Real.inner_apply, tightFun_apply_neg hx_neg] at hfy
      change x * p ≤ -(1 + α) * x + M at hfy
      linarith
    · have hhigh : -1 < p := hp hlow
      have hden : 0 < p + 1 := by linarith
      let x : ℝ := max (0 : ℝ) ((M + 1) / (p + 1))
      have hx_nn : 0 ≤ x := le_max_left _ _
      have hx_ge : (M + 1) / (p + 1) ≤ x := le_max_right _ _
      have hmul : M + 1 ≤ x * (p + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hx_ge hden.le
        rwa [div_mul_cancel₀ _ hden.ne'] at h1
      have hpow : (x + 1) ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hfy := TauCeti.inner_le_add_toReal_fenchelConjugate hne x
      rw [Real.inner_apply, tightFun_apply_nonneg hx_nn] at hfy
      change x * p ≤ (x + 1) ^ (-α) - x - 1 + M at hfy
      linarith
  · rintro ⟨hp1, hp2⟩
    intro htop
    have hbound : TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun z : ℝ ↦ (tightFun α z : EReal)) p ≤ (1 : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      rw [innerₗ_apply_apply, Real.inner_apply, ← EReal.coe_sub, ← EReal.coe_one,
        EReal.coe_le_coe_iff]
      rcases lt_or_ge x 0 with hx | hx
      · rw [tightFun_apply_neg hx]
        have hmul : x * (p + 1 + α) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le (by linarith)
        linarith
      · rw [tightFun_apply_nonneg hx]
        have hmul : x * (p + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
        have hpow : 0 ≤ (x + 1) ^ (-α) := Real.rpow_nonneg (by linarith) _
        linarith
    rw [htop] at hbound
    exact (EReal.coe_lt_top 1).not_ge hbound

/-- **Minimum-norm point of `tightFun α`**:
`minNormPoint (tightFun α) = -1` and `HasMinNormPoint (tightFun α)` for `α > 0`. -/
theorem minNormPoint_tightFun {α : ℝ} (hα : 0 < α) :
    minNormPoint (tightFun α) = -1 := by
  have hf := tightFun_isSmoothConvex hα
  have hdom := dualDomain_tightFun hα
  have hcl : closure (dualDomain (tightFun α)) = Icc (-(1 + α)) (-1) := by
    rw [hdom, isClosed_Icc.closure_eq]
  have hmem : (-1 : ℝ) ∈ closure (dualDomain (tightFun α)) := by
    rw [hcl, mem_Icc]; constructor <;> linarith
  have hmin : ∀ q ∈ closure (dualDomain (tightFun α)), ‖(-1 : ℝ)‖ ≤ ‖q‖ := fun q hq ↦ by
    rw [hcl, mem_Icc] at hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by norm_num), abs_of_neg (by linarith)]
    linarith
  exact (hf.eq_minNormPoint_of_isMinOn hmem hmin).symm

/-- **Attainment of the minimum-norm point for `tightFun α`**:
`HasMinNormPoint (tightFun α)` holds for `α > 0`. -/
theorem hasMinNormPoint_tightFun {α : ℝ} (hα : 0 < α) :
    HasMinNormPoint (tightFun α) := by
  rw [hasMinNormPoint_iff, minNormPoint_tightFun hα, dualDomain_tightFun hα, mem_Icc]
  constructor <;> linarith

/-- **Upper bound on `z(t)` for `tightFun α`**:
for `α > 0`, `r > 0`, and `IsNagSol (tightFun α) r 0 x z`,
`z t ≤ (1 + α) / (2 * r) * t ^ 2` for all `t ≥ 0`. -/
theorem tightFun_nag_z_le {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {x z : ℝ → ℝ}
    (hnag : IsNagSol (tightFun α) r 0 x z) {t : ℝ} (ht : 0 ≤ t) :
    z t ≤ (1 + α) / (2 * r) * t ^ 2 := by
  rcases isNagSol_iff.mp hnag with ⟨_, hz_cd, _, hz0, _, hzd⟩
  let φ : ℝ → ℝ := fun s ↦ z s - (1 + α) / (2 * r) * s ^ 2
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    hz_cd.continuousOn.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have hφ_diff : DifferentiableOn ℝ φ (Ioi 0) := fun s hs ↦ by
    have hzs := hzd s (mem_Ioi.mp hs)
    have hp := (hasDerivAt_pow 2 s).const_mul ((1 + α) / (2 * r))
    exact (hzs.sub hp).differentiableAt.differentiableWithinAt
  have hφ_nonpos : ∀ s ∈ Ioi (0 : ℝ), deriv φ s ≤ 0 := fun s hs ↦ by
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hzs := hzd s hs_pos
    have hp : HasDerivAt (fun u : ℝ ↦ (1 + α) / (2 * r) * u ^ 2) ((1 + α) / r * s) s := by
      have hd := (hasDerivAt_pow 2 s).const_mul ((1 + α) / (2 * r))
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp
    have hφd := hzs.sub hp
    rw [show (z - fun u : ℝ ↦ (1 + α) / (2 * r) * u ^ 2) = φ from rfl] at hφd
    rw [hφd.deriv, smul_eq_mul, gradient_tightFun]
    have hbd := (tightFunDeriv_bounds hα (x s)).1
    change -(1 + α) ≤ (if 0 ≤ x s then -α * (x s + 1) ^ (-α - 1) - 1 else -(1 + α)) at hbd
    have hmul : -(s / r) * (if 0 ≤ x s then -α * (x s + 1) ^ (-α - 1) - 1 else -(1 + α)) ≤
        -(s / r) * (-(1 + α)) :=
      mul_le_mul_of_nonpos_left hbd (by linarith [div_nonneg hs_pos.le hr.le])
    have heq : -(s / r) * (-(1 + α)) = (1 + α) / r * s := by ring
    linarith
  have hanti : AntitoneOn φ (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hφ_cont
      (by rwa [interior_Ici]) (by rwa [interior_Ici])
  have hle := hanti self_mem_Ici ht ht
  dsimp only [φ] at hle
  rw [hz0] at hle
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hle
  linarith

/-- **Upper bound on `x(t)` for `tightFun α`**:
for `α > 0`, `r > 0`, and `IsNagSol (tightFun α) r 0 x z`,
`x t ≤ (1 + α) / (2 * (r + 2)) * t ^ 2` for all `t ≥ 0`. -/
theorem tightFun_nag_x_le {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {x z : ℝ → ℝ}
    (hnag : IsNagSol (tightFun α) r 0 x z) {t : ℝ} (ht : 0 ≤ t) :
    x t ≤ (1 + α) / (2 * (r + 2)) * t ^ 2 := by
  rcases isNagSol_iff.mp hnag with ⟨hx_cd, _, hx0, _, hxd, _⟩
  let c : ℝ := (1 + α) / (2 * (r + 2))
  let ψ : ℝ → ℝ := fun s ↦ s ^ r * (x s - c * s ^ 2)
  have hr_cont : Continuous (fun s : ℝ ↦ s ^ r) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hr.le
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    hr_cont.continuousOn.mul
      (hx_cd.continuousOn.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
  have hψ_diff : DifferentiableOn ℝ ψ (Ioi 0) := fun s hs ↦ by
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ r) (r * s ^ (r - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    have hxs := hxd s hs_pos
    have hquad := (hasDerivAt_pow 2 s).const_mul c
    exact (hpow.mul (hxs.sub hquad)).differentiableAt.differentiableWithinAt
  have hψ_nonpos : ∀ s ∈ Ioi (0 : ℝ), deriv ψ s ≤ 0 := fun s hs ↦ by
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ r) (r * s ^ (r - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    have hxs := hxd s hs_pos
    have hquad : HasDerivAt (fun u : ℝ ↦ c * u ^ 2) (2 * c * s) s := by
      have hd := (hasDerivAt_pow 2 s).const_mul c
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have hψd := hpow.mul (hxs.sub hquad)
    rw [show ((fun u : ℝ ↦ u ^ r) * (x - fun u : ℝ ↦ c * u ^ 2)) = ψ from rfl] at hψd
    rw [hψd.deriv, smul_eq_mul]
    dsimp only [Pi.sub_apply]
    have hsub : s ^ r = s * s ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add hs_pos, Real.rpow_one]
    have hsr : s ^ r * (r / s) = r * s ^ (r - 1) := by
      rw [hsub]
      have hs_ne : s ≠ 0 := hs_pos.ne'
      field_simp
    have hsr2 : s ^ r * (2 * c * s) = s ^ (r - 1) * (2 * c * s ^ 2) := by
      rw [hsub]
      ring
    have hsplit : (r * s ^ (r - 1)) * (x s - c * s ^ 2) +
        s ^ r * ((r / s) * (z s - x s) - 2 * c * s) =
        r * s ^ (r - 1) * (z s - (1 + α) / (2 * r) * s ^ 2) := by
      have hc_eq : r * c + 2 * c = (1 + α) / 2 := by
        dsimp only [c]
        have hr2_ne : r + 2 ≠ 0 := by linarith
        field_simp
      have hr_ne : r ≠ 0 := hr.ne'
      calc (r * s ^ (r - 1)) * (x s - c * s ^ 2) +
            s ^ r * ((r / s) * (z s - x s) - 2 * c * s)
          = (r * s ^ (r - 1)) * (x s - c * s ^ 2) +
              (s ^ r * (r / s) * (z s - x s) - s ^ r * (2 * c * s)) := by ring
        _ = r * s ^ (r - 1) * (x s - c * s ^ 2) +
              (r * s ^ (r - 1) * (z s - x s) - s ^ (r - 1) * (2 * c * s ^ 2)) := by
            rw [hsr, hsr2]
        _ = s ^ (r - 1) * (r * z s - (r * c + 2 * c) * s ^ 2) := by ring
        _ = r * s ^ (r - 1) * (z s - (1 + α) / (2 * r) * s ^ 2) := by
            rw [hc_eq]; field_simp
    rw [hsplit]
    have hz_le := tightFun_nag_z_le hα hr hnag hs_pos.le
    have hcoeff_nn : 0 ≤ r * s ^ (r - 1) :=
      mul_nonneg hr.le (Real.rpow_nonneg hs_pos.le _)
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn (sub_nonpos.mpr hz_le)
  have hanti : AntitoneOn ψ (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ_cont
      (by rwa [interior_Ici]) (by rwa [interior_Ici])
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hx0]
  · have hle := hanti self_mem_Ici ht ht
    have h0 : ψ 0 = 0 := by simp [ψ, Real.zero_rpow hr.ne']
    rw [h0] at hle
    have htr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht_pos r
    have hsub_le : x t - c * t ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle htr_pos
    linarith

private lemma neg_grad_tightFun_nag_ge {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {x z : ℝ → ℝ}
    (hnag : IsNagSol (tightFun α) r 0 x z) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤
      -gradient (tightFun α) (x s) := by
  let ξ : ℝ → ℝ := fun u ↦ (1 + α) / (2 * (r + 2)) * u ^ 2
  have hξ_nn : 0 ≤ ξ s := by dsimp [ξ]; positivity
  have hξ_le : ξ s ≤ ξ t := by
    dsimp [ξ]
    have hsq : s ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) hst
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hx_le : x s ≤ ξ s := tightFun_nag_x_le hα hr hnag hs
  have hmono := tightFunDeriv_monotone hα hx_le
  have hgrad_x : gradient (tightFun α) (x s) = tightFunDeriv α (x s) := gradient_tightFun α (x s)
  have hgrad_ξ : tightFunDeriv α (ξ s) = -(1 + α * (1 + ξ s) ^ (-(1 + α))) := by
    simp only [tightFunDeriv, ite_eq_left_iff.mpr fun h ↦ absurd hξ_nn h]
    rw [show ξ s + 1 = 1 + ξ s by ring, show -α - 1 = -(1 + α) by ring]
    ring
  have hpow_le : (1 + ξ t) ^ (-(1 + α)) ≤ (1 + ξ s) ^ (-(1 + α)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [hgrad_x]
  have h1 : 1 + α * (1 + ξ t) ^ (-(1 + α)) ≤ 1 + α * (1 + ξ s) ^ (-(1 + α)) := by nlinarith
  linarith [hmono, hgrad_ξ]

private lemma tightFun_neg_nagVelDual_ge {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {x z : ℝ → ℝ}
    (hnag : IsNagSol (tightFun α) r 0 x z) {t : ℝ} (ht : 0 < t) :
    1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤ -nagVelDual x z r t := by
  let hf := tightFun_isSmoothConvex hα
  let Z := amdZ (tightFun α) (fun p : ℝ ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) 0
  have hR : 0 < r + 2 := by linarith
  have hamd := isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux (tightFun α)) hR 0
  have hX_t := (nag_amd_correspondence_inv hf hr 0 hnag hamd ht).1
  have hX_int :
      amdX (tightFun α) (fun p : ℝ ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) 0 t =
        ((r + 2) / t ^ (r + 2)) *
          ∫ s in (0 : ℝ)..t, s ^ (r + 1) * gradient (tightFun α) (Z s) := by
    rw [hamd.x_eq_integral hf hR ht, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_eq_mul, show r + 2 - 1 = r + 1 by ring]
  have hZ_cont : ContinuousOn Z (Icc 0 t) :=
    (isAmdSol_iff.mp hamd).2.1.continuousOn.mono Icc_subset_Ici_self
  let L_lb : ℝ := 1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α))
  have hw_int : ∫ s in (0 : ℝ)..t, ((r + 2) / t ^ (r + 2)) * s ^ (r + 1) = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith), sub_zero, show r + 1 + 1 = r + 2 by ring]
    have hr2_ne : r + 2 ≠ 0 := hR.ne'
    have htr_ne : t ^ (r + 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp
  rw [← hX_t, hX_int, ← mul_neg, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  have hconst_int : ∫ s in (0 : ℝ)..t, ((r + 2) / t ^ (r + 2)) * s ^ (r + 1) * L_lb = L_lb := by
    rw [intervalIntegral.integral_mul_const, hw_int, one_mul]
  change L_lb ≤ _
  rw [← hconst_int]
  have hcont1 : ContinuousOn
      (fun s : ℝ ↦ ((r + 2) / t ^ (r + 2)) * s ^ (r + 1) * L_lb) (Icc 0 t) :=
    (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))).mul continuousOn_const
  have hcont2 : ContinuousOn
      (fun s : ℝ ↦ ((r + 2) / t ^ (r + 2)) * -(s ^ (r + 1) * gradient (tightFun α) (Z s)))
      (Icc 0 t) :=
    continuousOn_const.mul
      (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        (hf.continuous_grad.comp_continuousOn hZ_cont)).neg)
  refine intervalIntegral.integral_mono_on ht.le
    (hcont1.intervalIntegrable_of_Icc ht.le)
    (hcont2.intervalIntegrable_of_Icc ht.le) fun s hs ↦ ?_
  have hZx : Z s = x s := (nag_amd_correspondence hf hr 0 hnag hamd hs.1).1.symm
  have hlb := neg_grad_tightFun_nag_ge hα hr hnag hs.1 hs.2
  have hcoeff_nn : 0 ≤ (r + 2) / t ^ (r + 2) * s ^ (r + 1) :=
    mul_nonneg (div_nonneg hR.le (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg hs.1 _)
  have hmul := mul_le_mul_of_nonneg_left hlb hcoeff_nn
  refine hmul.trans_eq ?_
  change ((r + 2) / t ^ (r + 2)) * s ^ (r + 1) * _ =
    ((r + 2) / t ^ (r + 2)) * -(s ^ (r + 1) * gradient (tightFun α) (Z s))
  rw [hZx]
  ring

/-- **Tightness lower bound for velocity `p(t)`**:
for `α > 0`, `r > 0`, `IsNagSol (tightFun α) r 0 x z`, and `t > 0`,
`1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤ ‖nagVelDual x z r t‖` and
`2 * α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤ ‖nagVelDual x z r t‖ ^ 2 - 1`. -/
theorem tightFun_nagVelDual_ge {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {x z : ℝ → ℝ}
    (hnag : IsNagSol (tightFun α) r 0 x z) {t : ℝ} (ht : 0 < t) :
    1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤
        ‖nagVelDual x z r t‖ ∧
      2 * α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤
        ‖nagVelDual x z r t‖ ^ 2 - 1 := by
  let L_lb : ℝ := 1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α))
  have hp_neg_ge : L_lb ≤ -nagVelDual x z r t := tightFun_neg_nagVelDual_ge hα hr hnag ht
  have hnorm_ge : L_lb ≤ ‖nagVelDual x z r t‖ := by
    rw [Real.norm_eq_abs]
    exact hp_neg_ge.trans (neg_le_abs _)
  have hsq_ge : 2 * α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤
      ‖nagVelDual x z r t‖ ^ 2 - 1 := by
    have hL_lb_nn : 0 ≤ L_lb := by
      dsimp [L_lb]
      have : 0 ≤ α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) :=
        mul_nonneg hα.le (Real.rpow_nonneg (by positivity) _)
      linarith
    have h1 : L_lb ^ 2 ≤ ‖nagVelDual x z r t‖ ^ 2 :=
      sq_le_sq' (by linarith) hnorm_ge
    have h2 : L_lb ^ 2 - 1 = 2 * α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) +
        (α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α))) ^ 2 := by
      dsimp [L_lb]; ring
    nlinarith [sq_nonneg (α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)))]
  exact ⟨hnorm_ge, hsq_ge⟩

/-- **Tightness lower bound for displacement `q(t)`**:
for `α > 0`, `r > 0`, `IsNagSol (tightFun α) r 0 x z`, and `t > 0`,
`1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤ ‖nagDispDual x 0 r t‖` and
`2 * α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤ ‖nagDispDual x 0 r t‖ ^ 2 - 1`. -/
theorem tightFun_nagDispDual_ge {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {x z : ℝ → ℝ}
    (hnag : IsNagSol (tightFun α) r 0 x z) {t : ℝ} (ht : 0 < t) :
    1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤
        ‖nagDispDual x 0 r t‖ ∧
      2 * α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤
        ‖nagDispDual x 0 r t‖ ^ 2 - 1 := by
  let hf := tightFun_isSmoothConvex hα
  let X := amdX (tightFun α) (fun p : ℝ ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) 0
  have hR : 0 < r + 2 := by linarith
  have hamd := isAmdSol_amd hf (isMirrorSmoothOn_half_norm_sq_aux (tightFun α)) hR 0
  have hX_cont : ContinuousOn X (Icc 0 t) :=
    (isAmdSol_iff.mp hamd).1.continuousOn.mono Icc_subset_Ici_self
  let L_lb : ℝ := 1 + α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α))
  have ht_ne : t ≠ 0 := ht.ne'
  have hw_int : ∫ s in (0 : ℝ)..t, (2 / t ^ 2) * s = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
  have hq_neg_ge : L_lb ≤ -nagDispDual x 0 r t := by
    rw [nagDispDual_eq_integral hf hr hnag ht, smul_eq_mul, ← mul_neg,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    have hconst_int : ∫ s in (0 : ℝ)..t, ((2 / t ^ 2) * s) * L_lb = L_lb := by
      rw [intervalIntegral.integral_mul_const, hw_int, one_mul]
    rw [← hconst_int]
    have hcont1 : ContinuousOn (fun s : ℝ ↦ ((2 / t ^ 2) * s) * L_lb) (Icc 0 t) :=
      (continuousOn_const.mul continuousOn_id).mul continuousOn_const
    have hcont2 : ContinuousOn (fun s : ℝ ↦ (2 / t ^ 2) * -(s * X s)) (Icc 0 t) :=
      continuousOn_const.mul (continuousOn_id.mul hX_cont).neg
    refine intervalIntegral.integral_mono_on ht.le
      (hcont1.intervalIntegrable_of_Icc ht.le)
      (hcont2.intervalIntegrable_of_Icc ht.le) fun s hs ↦ ?_
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp
    · have hX_s := (nag_amd_correspondence_inv hf hr 0 hnag hamd hs_pos).1
      have hp_s := tightFun_neg_nagVelDual_ge hα hr hnag hs_pos
      have hpow_le : (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤
          (1 + (1 + α) / (2 * (r + 2)) * s ^ 2) ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by
            have hsq : s ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) hs.2
            have hc_nn : 0 ≤ (1 + α) / (2 * (r + 2)) := by positivity
            linarith [mul_le_mul_of_nonneg_left hsq hc_nn])
          (by linarith)
      have hneg_s : L_lb ≤ -X s := by
        change L_lb ≤ -amdX (tightFun α) (fun p : ℝ ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (r + 2) 0 s
        rw [hX_s]
        dsimp only [L_lb]
        nlinarith
      have hcoeff_nn : 0 ≤ (2 / t ^ 2) * s := by positivity
      have hmul := mul_le_mul_of_nonneg_left hneg_s hcoeff_nn
      refine hmul.trans_eq ?_
      ring
  have hnorm_ge : L_lb ≤ ‖nagDispDual x 0 r t‖ := by
    rw [Real.norm_eq_abs]
    exact hq_neg_ge.trans (neg_le_abs _)
  have hsq_ge : 2 * α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) ≤
      ‖nagDispDual x 0 r t‖ ^ 2 - 1 := by
    have hL_lb_nn : 0 ≤ L_lb := by
      dsimp [L_lb]
      have : 0 ≤ α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) :=
        mul_nonneg hα.le (Real.rpow_nonneg (by positivity) _)
      linarith
    have h1 : L_lb ^ 2 ≤ ‖nagDispDual x 0 r t‖ ^ 2 :=
      sq_le_sq' (by linarith) hnorm_ge
    have h2 : L_lb ^ 2 - 1 = 2 * α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)) +
        (α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α))) ^ 2 := by
      dsimp [L_lb]; ring
    nlinarith [sq_nonneg (α * (1 + (1 + α) / (2 * (r + 2)) * t ^ 2) ^ (-(1 + α)))]
  exact ⟨hnorm_ge, hsq_ge⟩

/-- **Asymptotic tightness (`\label{eg:tight}`, `Ω(t^{-2(1+α)})`)**:
for `α > 0`, `r > 0`, and `IsNagSol (tightFun α) r 0 x z`,
`‖p(t)‖ - 1`, `‖q(t)‖ - 1`, `‖p(t)‖^2 - 1`, and `‖q(t)‖^2 - 1` are `Ω(t^{-2(1+α)})` as
`t → ∞`. -/
theorem tightFun_nag_isBigO {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {x z : ℝ → ℝ}
    (hnag : IsNagSol (tightFun α) r 0 x z) :
    (fun t : ℝ ↦ t ^ (-2 * (1 + α))) =O[atTop] (fun t ↦ ‖nagVelDual x z r t‖ - 1) ∧
      (fun t : ℝ ↦ t ^ (-2 * (1 + α))) =O[atTop] (fun t ↦ ‖nagDispDual x 0 r t‖ - 1) ∧
      (fun t : ℝ ↦ t ^ (-2 * (1 + α))) =O[atTop] (fun t ↦ ‖nagVelDual x z r t‖ ^ 2 - 1) ∧
      (fun t : ℝ ↦ t ^ (-2 * (1 + α))) =O[atTop] (fun t ↦ ‖nagDispDual x 0 r t‖ ^ 2 - 1) := by
  let c : ℝ := (1 + α) / (2 * (r + 2))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let K : ℝ := α * (1 + c) ^ (-(1 + α))
  have hK_pos : 0 < K := mul_pos hα (Real.rpow_pos_of_pos (by linarith) _)
  have hpow_lb : ∀ t : ℝ, 1 ≤ t →
      K * t ^ (-2 * (1 + α)) ≤ α * (1 + c * t ^ 2) ^ (-(1 + α)) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h1 : 1 ≤ t ^ 2 := by nlinarith
    have h2 : 1 + c * t ^ 2 ≤ (1 + c) * t ^ 2 := by linarith
    have h3 : ((1 + c) * t ^ 2) ^ (-(1 + α)) ≤ (1 + c * t ^ 2) ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
    have h4 : ((1 + c) * t ^ 2) ^ (-(1 + α)) =
        (1 + c) ^ (-(1 + α)) * t ^ (-2 * (1 + α)) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg t)]
      congr 1
      rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ht_pos.le]
      congr 1
      ring
    rw [h4] at h3
    calc K * t ^ (-2 * (1 + α)) = α * ((1 + c) ^ (-(1 + α)) * t ^ (-2 * (1 + α))) := by
          dsimp [K]; ring
      _ ≤ α * (1 + c * t ^ 2) ^ (-(1 + α)) := mul_le_mul_of_nonneg_left h3 hα.le
  have hmk : ∀ (g : ℝ → ℝ),
      (∀ t : ℝ, 1 ≤ t → K * t ^ (-2 * (1 + α)) ≤ g t) →
      (fun t : ℝ ↦ t ^ (-2 * (1 + α))) =O[atTop] g := fun g hg ↦ by
    refine IsBigO.of_bound (K⁻¹) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hpow_nn : 0 ≤ t ^ (-2 * (1 + α)) := Real.rpow_nonneg ht_pos.le _
    have hg_nn : 0 ≤ g t := (mul_nonneg hK_pos.le hpow_nn).trans (hg t ht)
    rw [Real.norm_of_nonneg hpow_nn, Real.norm_of_nonneg hg_nn]
    calc t ^ (-2 * (1 + α)) = K⁻¹ * (K * t ^ (-2 * (1 + α))) := by
          field_simp [hK_pos.ne']
      _ ≤ K⁻¹ * g t := mul_le_mul_of_nonneg_left (hg t ht) (inv_nonneg.mpr hK_pos.le)
  refine ⟨hmk _ fun t ht ↦ ?_, hmk _ fun t ht ↦ ?_, hmk _ fun t ht ↦ ?_, hmk _ fun t ht ↦ ?_⟩
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    linarith [(tightFun_nagVelDual_ge hα hr hnag ht_pos).1, hpow_lb t ht]
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    linarith [(tightFun_nagDispDual_ge hα hr hnag ht_pos).1, hpow_lb t ht]
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h := (tightFun_nagVelDual_ge hα hr hnag ht_pos).2
    have hpow_nn : 0 ≤ (1 + c * t ^ 2) ^ (-(1 + α)) := Real.rpow_nonneg (by positivity) _
    nlinarith [hpow_lb t ht]
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h := (tightFun_nagDispDual_ge hα hr hnag ht_pos).2
    have hpow_nn : 0 ≤ (1 + c * t ^ 2) ^ (-(1 + α)) := Real.rpow_nonneg (by positivity) _
    nlinarith [hpow_lb t ht]

end TightnessExample

end Papers.arxiv_2602_08618

end
