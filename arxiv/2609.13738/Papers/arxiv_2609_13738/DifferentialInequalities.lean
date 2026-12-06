/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "Gradient
   estimates and Liouville-type theorems for the semilinear elliptic equation involving the
   nonlinear gradient source", arXiv:2609.13738 (v1), https://arxiv.org/abs/2609.13738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13738.RegularityAndMaxPrinciple
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import PaperLib.Analysis.StokesOseenExterior.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Transformed Equations, Bochner Identity, and `lem:L(wueta)` (`arXiv:2609.13738` v1)

This module formalizes Section 2 (`sec:2`) of Liang–Zhang (`arXiv:2609.13738` v1, `CC BY 4.0`)
up to Lemma `lem:L(wueta)`:

1. `Papers.arxiv_2609_13738.hessNorm`: the Hilbert–Schmidt norm `‖D²v(x)‖_HS`.
2. `Papers.arxiv_2609_13738.driftVec` and `ellipticOp`: the drift field `H_α` (`defin-H`) and
   linear elliptic operator `L_α(z) = -Δz + ⟪H_α, ∇z⟫` (`Lalpha-2`).
3. `Papers.arxiv_2609_13738.laplacian_norm_sq_gradient_eq`: Bochner identity
   `Δ (‖∇v‖²) = 2 ⟪∇(Δv), ∇v⟫ + 2 ‖D²v‖_HS²`.
4. `Papers.arxiv_2609_13738.neg_laplacian_transformed_eq` (`v-w`) and
   `neg_laplacian_w_eq` (`eq_w`).
5. `Papers.arxiv_2609_13738.lem_L_wueta`: general differential inequality (`lem:L(wueta)`).

The orthogonal-frame differential inequality `lem:e1` lives in
`Papers/arxiv_2609_13738/OrthogonalFrameIneq.lean`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section Definitions

/-- Hilbert–Schmidt norm `‖D²v(x)‖_HS = (∑_{i,j} (v_{ij}(x))²)^{1/2}`. -/
@[expose]
def hessNorm {N : ℕ} (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (fderiv ℝ (∇ v) x).hilbertSchmidtNorm

/-- Drift vector field `H_α` from `(defin-H)` (TeX line 559):
`H_α = (q M |f'| ^ q / f' * w ^ ((q - 2) / 2) - 2 f'' / f' + 2 α f' / f) ∇v`. -/
@[expose]
def driftVec {N : ℕ} (M q α : ℝ) (f : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (q * M * |deriv f (v x)| ^ q / deriv f (v x) * (‖∇ v x‖ ^ 2) ^ ((q - 2) / 2) -
    2 * deriv (deriv f) (v x) / deriv f (v x) + 2 * α * deriv f (v x) / f (v x)) • ∇ v x

/-- Linear differential operator `L_H(z) = -Δz + ⟪H, ∇z⟫` (`Lalpha-2`). -/
@[expose]
def ellipticOp {N : ℕ} (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -Δ z x + ⟪H x, ∇ z x⟫_ℝ

end Definitions

section BochnerAndTransformedPDE

private lemma contDiffAt_deriv_of_contDiffAt {k : ℕ} {f : ℝ → ℝ} {s₀ : ℝ}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f s₀) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (deriv f) s₀ := by
  have heq : deriv f = fun s ↦ fderiv ℝ f s 1 := funext fun s ↦ by simp
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp _
    (hf.fderiv_right (m := k) (by norm_cast))

/-- Square of `hessNorm v x` equals `∑ i, ‖fderiv ℝ (∇ v) x (b i)‖²` for any orthonormal basis
`b`. -/
theorem hessNorm_sq_eq_sum_basis {N : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ι' : Type*} [Fintype ι']
    (b : OrthonormalBasis ι' ℝ (EuclideanSpace ℝ (Fin N))) :
    hessNorm v x ^ 2 = ∑ i : ι', ‖fderiv ℝ (∇ v) x (b i)‖ ^ 2 := by
  let T := fderiv ℝ (∇ v) x
  change T.hilbertSchmidtNorm ^ 2 = _
  rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis, T.hilbertSchmidtEnergy_def b.toHilbertBasis,
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.pow_ne_top (by simp))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [T, b.coe_toHilbertBasis, ENNReal.toReal_pow]

/-- **Bochner identity**: for `v ∈ C³` at `x`,
`Δ (‖∇v‖²) x = 2 ⟪∇ (Δv) x, ∇v x⟫ + 2 ‖D²v(x)‖_HS²`. -/
theorem laplacian_norm_sq_gradient_eq {N : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hv : ContDiffAt ℝ 3 v x) :
    Δ (fun y ↦ ‖∇ v y‖ ^ 2) x = 2 * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ + 2 * hessNorm v x ^ 2 := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  have hgrad_c2 : ContDiffAt ℝ 2 (∇ v) x := hv.gradient_right (by norm_num)
  rw [hgrad_c2.laplacian_norm_sq b, ← hessNorm_sq_eq_sum_basis b,
    TauCeti.PDE.laplacian_gradient_of_contDiffAt hv, real_inner_comm (∇ v x) (∇ (Δ v) x)]
  ring

private lemma gradient_mul_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  have hgrad : HasGradientAt (fun y ↦ f y * g y) (f x • ∇ g x + g x • ∇ f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hf.hasFDerivAt.mul hg.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [toDual_gradient]
  exact hgrad.gradient

private lemma gradient_rpow_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0)
    (a : ℝ) : ∇ (fun y ↦ g y ^ a) x = (a * g x ^ (a - 1)) • ∇ g x :=
  ((Real.hasDerivAt_rpow_const (Or.inl hg0)).comp_hasGradientAt hg.hasGradientAt).gradient

/-- Transformed equation `(v-w)` (TeX line 541). -/
theorem neg_laplacian_transformed_eq {N : ℕ} {M p q : ℝ}
    {f : ℝ → ℝ} {u v : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf_c2 : ContDiffAt ℝ 2 f (v x)) (hf'_ne : deriv f (v x) ≠ 0)
    (hv_c2 : ContDiffAt ℝ 2 v x) (huv : u =ᶠ[𝓝 x] fun y ↦ -f (v y))
    (hpde : -Δ u x = u x ^ p + M * ‖∇ u x‖ ^ q) :
    -Δ v x = -((-f (v x)) ^ p / deriv f (v x)) -
      M * (|deriv f (v x)| ^ q / deriv f (v x)) * (‖∇ v x‖ ^ 2) ^ (q / 2) +
      (deriv (deriv f) (v x) / deriv f (v x)) * ‖∇ v x‖ ^ 2 := by
  have huv_x : u x = -f (v x) := huv.eq_of_nhds
  have hF_c2 : ContDiffAt ℝ 2 (fun s ↦ -f s) (v x) := hf_c2.neg
  have hΔ_eq : Δ u x = Δ (fun y ↦ -f (v y)) x := (laplacian_congr_nhds huv).eq_of_nhds
  have hΔ_comp : Δ (fun y ↦ -f (v y)) x =
      deriv (deriv (fun s ↦ -f s)) (v x) * ‖∇ v x‖ ^ 2 +
        deriv (fun s ↦ -f s) (v x) * Δ v x :=
    hF_c2.laplacian_comp hv_c2
  have hd1 : deriv (fun s ↦ -f s) (v x) = -deriv f (v x) := by
    change deriv (-f) (v x) = -deriv f (v x); rw [deriv.neg]
  have hd2 : deriv (deriv (fun s ↦ -f s)) (v x) = -deriv (deriv f) (v x) := by
    have hfun : deriv (fun s ↦ -f s) = fun s ↦ -deriv f s := funext fun s ↦ by
      change deriv (-f) s = -deriv f s; rw [deriv.neg]
    rw [hfun]; change deriv (-deriv f) (v x) = -deriv (deriv f) (v x); rw [deriv.neg]
  have hgrad_u : ∇ u x = (-deriv f (v x)) • ∇ v x := by
    have h1 : ∇ u x = ∇ (fun y ↦ -f (v y)) x := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u x) =
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ -f (v y)) x)
      rw [huv.fderiv_eq]
    have hfd : HasDerivAt (fun s ↦ -f s) (-deriv f (v x)) (v x) :=
      (hf_c2.differentiableAt (by norm_num)).hasDerivAt.neg
    have hcomp := hfd.comp_hasGradientAt (hv_c2.differentiableAt (by norm_num)).hasGradientAt
    rw [h1]; exact hcomp.gradient
  have hnorm_u : ‖∇ u x‖ ^ q = |deriv f (v x)| ^ q * (‖∇ v x‖ ^ 2) ^ (q / 2) := by
    rw [hgrad_u, norm_smul, Real.norm_eq_abs, abs_neg,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
      ← Real.rpow_natCast ‖∇ v x‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (q / 2) = q from by push_cast; ring]
  have hpde' : deriv (deriv f) (v x) * ‖∇ v x‖ ^ 2 + deriv f (v x) * Δ v x =
      (-f (v x)) ^ p + M * (|deriv f (v x)| ^ q * (‖∇ v x‖ ^ 2) ^ (q / 2)) := by
    rw [← hnorm_u, ← huv_x, ← hpde, hΔ_eq, hΔ_comp, hd1, hd2]; ring
  field_simp [hf'_ne]
  linarith

private lemma hasDerivAt_abs_rpow_div_self {f : ℝ → ℝ} {s₀ : ℝ}
    (hf_c2 : ContDiffAt ℝ 2 f s₀) (hf'_ne : deriv f s₀ ≠ 0) (q : ℝ) :
    HasDerivAt (fun s ↦ |deriv f s| ^ q / deriv f s)
      ((q - 1) * |deriv f s₀| ^ (q - 2) * deriv (deriv f) s₀) s₀ := by
  have hf'_c1 : ContDiffAt ℝ 1 (deriv f) s₀ :=
    contDiffAt_deriv_of_contDiffAt (k := 1) hf_c2
  have hf'_diff : DifferentiableAt ℝ (deriv f) s₀ := hf'_c1.differentiableAt one_ne_zero
  have hf'_cont : ContinuousAt (deriv f) s₀ := hf'_diff.continuousAt
  rcases lt_or_gt_of_ne hf'_ne with hneg | hpos
  · have hev : (fun s ↦ |deriv f s| ^ q / deriv f s) =ᶠ[𝓝 s₀]
        fun s ↦ -((-deriv f s) ^ (q - 1)) := by
      filter_upwards [hf'_cont.eventually (gt_mem_nhds hneg)] with s hs
      have hpos_neg : 0 < -deriv f s := neg_pos.2 hs
      rw [abs_of_neg hs, div_eq_mul_inv, show (deriv f s)⁻¹ = -(-deriv f s)⁻¹ by ring, mul_neg,
        ← Real.rpow_neg_one (-deriv f s), ← Real.rpow_add hpos_neg, sub_eq_add_neg]
    have hd : HasDerivAt (fun s ↦ -((-deriv f s) ^ (q - 1)))
        ((q - 1) * |deriv f s₀| ^ (q - 2) * deriv (deriv f) s₀) s₀ := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := q - 1)
        (Or.inl (neg_pos.2 hneg).ne')).comp s₀ hf'_diff.hasDerivAt.neg).neg
      refine h1.congr_deriv ?_
      rw [abs_of_neg hneg, show q - 1 - 1 = q - 2 by ring]; ring
    exact hd.congr_of_eventuallyEq hev
  · have hev : (fun s ↦ |deriv f s| ^ q / deriv f s) =ᶠ[𝓝 s₀]
        fun s ↦ deriv f s ^ (q - 1) := by
      filter_upwards [hf'_cont.eventually (lt_mem_nhds hpos)] with s hs
      rw [abs_of_pos hs, div_eq_mul_inv, ← Real.rpow_neg_one (deriv f s), ← Real.rpow_add hs,
        sub_eq_add_neg]
    have hd : HasDerivAt (fun s ↦ deriv f s ^ (q - 1))
        ((q - 1) * |deriv f s₀| ^ (q - 2) * deriv (deriv f) s₀) s₀ := by
      have h1 := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hpos.ne')).comp s₀
        hf'_diff.hasDerivAt
      refine h1.congr_deriv ?_
      rw [abs_of_pos hpos, show q - 1 - 1 = q - 2 by ring]
    exact hd.congr_of_eventuallyEq hev

/-- Pointwise equation `(eq_w)` (TeX line 550) for `w = ‖∇v‖²` at `x` where `w x > 0`. -/
theorem neg_laplacian_w_eq {N : ℕ} {M p q : ℝ}
    {f : ℝ → ℝ} {u v : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu_pos : 0 < u x) (hf_c3 : ContDiffAt ℝ 3 f (v x)) (hf'_ne : deriv f (v x) ≠ 0)
    (hv_c3 : ContDiffAt ℝ 3 v x) (huv : u =ᶠ[𝓝 x] fun y ↦ -f (v y))
    (hpde : ∀ᶠ y in 𝓝 x, -Δ u y = u y ^ p + M * ‖∇ u y‖ ^ q) (hw_pos : 0 < ‖∇ v x‖ ^ 2) :
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2;
    -Δ w x =
      2 * p * (-f (v x)) ^ (p - 1) * w x +
      2 * (deriv (deriv f) (v x) / deriv f (v x) ^ 2) * (-f (v x)) ^ p * w x +
      2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2 +
      2 * (deriv (deriv f) (v x) / deriv f (v x)) * ⟪∇ w x, ∇ v x⟫_ℝ -
      2 * M * (q - 1) * |deriv f (v x)| ^ (q - 2) * deriv (deriv f) (v x) *
        w x ^ ((q + 2) / 2) -
      M * q * (|deriv f (v x)| ^ q / deriv f (v x)) * w x ^ ((q - 2) / 2) *
        ⟪∇ w x, ∇ v x⟫_ℝ -
      2 * hessNorm v x ^ 2 := by
  intro w
  have hu_c3 : ContDiffAt ℝ 3 u x := (hf_c3.neg.comp x hv_c3).congr_of_eventuallyEq huv
  have hw_c2 : ContDiffAt ℝ 2 w x := by
    have hgrad : ContDiffAt ℝ 2 (∇ v) x := hv_c3.gradient_right (by norm_num)
    have heq : w = fun y ↦ ⟪∇ v y, ∇ v y⟫_ℝ := funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]; exact ContDiffAt.inner ℝ hgrad hgrad
  have hf_c2_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (v y) :=
    hv_c3.continuousAt.eventually ((hf_c3.of_le (by norm_num)).eventually (by simp))
  have hf'_ne_nhds : ∀ᶠ y in 𝓝 x, deriv f (v y) ≠ 0 :=
    ((contDiffAt_deriv_of_contDiffAt (k := 2) hf_c3).continuousAt.comp
      hv_c3.continuousAt).eventually (isOpen_ne.mem_nhds hf'_ne)
  have hv_c2_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 v y :=
    (hv_c3.of_le (by norm_num)).eventually (by simp)
  let rhs : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    -((-f (v y)) ^ p / deriv f (v y)) -
      M * (|deriv f (v y)| ^ q / deriv f (v y)) * w y ^ (q / 2) +
      (deriv (deriv f) (v y) / deriv f (v y)) * w y
  have hneg_Δv_nhds : (fun y ↦ -Δ v y) =ᶠ[𝓝 x] rhs := by
    filter_upwards [hf_c2_nhds, hf'_ne_nhds, hv_c2_nhds,
      huv.eventuallyEq_nhds, hpde] with y hy_f hy_f' hy_v hy_uv hy_pde
    exact neg_laplacian_transformed_eq hy_f hy_f' hy_v hy_uv hy_pde
  have hv_grad_at : HasGradientAt v (∇ v x) x :=
    (hv_c3.differentiableAt (by norm_num)).hasGradientAt
  have hw_grad_at : HasGradientAt w (∇ w x) x :=
    (hw_c2.differentiableAt (by norm_num)).hasGradientAt
  have hneg_fx_pos : 0 < -f (v x) := by rwa [← huv.eq_of_nhds]
  have hf'_c2 : ContDiffAt ℝ 2 (deriv f) (v x) := contDiffAt_deriv_of_contDiffAt (k := 2) hf_c3
  have hf'_diff : DifferentiableAt ℝ (deriv f) (v x) := hf'_c2.differentiableAt (by norm_num)
  have hf''_diff : DifferentiableAt ℝ (deriv (deriv f)) (v x) :=
    (contDiffAt_deriv_of_contDiffAt (k := 1) hf'_c2).differentiableAt one_ne_zero
  have hw_ne : w x ≠ 0 := hw_pos.ne'
  have hg1 : HasDerivAt (fun s ↦ -((-f s) ^ p / deriv f s))
      (p * (-f (v x)) ^ (p - 1) +
        (deriv (deriv f) (v x) / deriv f (v x) ^ 2) * (-f (v x)) ^ p) (v x) := by
    have hneg : HasDerivAt (fun s ↦ -f s) (-deriv f (v x)) (v x) :=
      (hf_c3.differentiableAt (by norm_num)).hasDerivAt.neg
    have hnum : HasDerivAt (fun s ↦ (-f s) ^ p)
        (p * (-f (v x)) ^ (p - 1) * (-deriv f (v x))) (v x) := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p) (Or.inl hneg_fx_pos.ne')).comp (v x) hneg
    refine (hnum.div hf'_diff.hasDerivAt hf'_ne).neg.congr_deriv ?_
    field_simp [hf'_ne]; ring
  have hg2_f : HasDerivAt (fun s ↦ |deriv f s| ^ q / deriv f s)
      ((q - 1) * |deriv f (v x)| ^ (q - 2) * deriv (deriv f) (v x)) (v x) :=
    hasDerivAt_abs_rpow_div_self (hf_c3.of_le (by norm_num)) hf'_ne q
  have hw_q2 : HasGradientAt (fun y ↦ w y ^ (q / 2))
      ((q / 2 * w x ^ (q / 2 - 1)) • ∇ w x) x :=
    (Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl hw_ne)).comp_hasGradientAt hw_grad_at
  have hg2 : HasGradientAt (fun y ↦ M * (|deriv f (v y)| ^ q / deriv f (v y)) * w y ^ (q / 2))
      ((M * ((q - 1) * |deriv f (v x)| ^ (q - 2) * deriv (deriv f) (v x)) * w x ^ (q / 2)) •
          ∇ v x +
        (M * (|deriv f (v x)| ^ q / deriv f (v x)) *
          (q / 2 * w x ^ (q / 2 - 1))) • ∇ w x) x := by
    have hmul1 : HasGradientAt (fun y ↦ M * (|deriv f (v y)| ^ q / deriv f (v y)))
        ((M * ((q - 1) * |deriv f (v x)| ^ (q - 2) * deriv (deriv f) (v x))) • ∇ v x) x := by
      have h1 := (hg2_f.const_mul M).comp_hasGradientAt hv_grad_at
      rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp [mul_assoc])
    have hmul2 := hmul1.hasFDerivAt.mul hw_q2.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hmul2.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [add_apply, smul_apply, toDual_apply_apply,
      inner_add_left, inner_smul_left, smul_eq_mul, RCLike.conj_to_real]
    ring
  have hg3_deriv : DifferentiableAt ℝ (fun s ↦ deriv (deriv f) s / deriv f s) (v x) :=
    hf''_diff.div hf'_diff hf'_ne
  have hg3 : HasGradientAt (fun y ↦ (deriv (deriv f) (v y) / deriv f (v y)) * w y)
      ((deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x) • ∇ v x +
        (deriv (deriv f) (v x) / deriv f (v x)) • ∇ w x) x := by
    have h1 := (hg3_deriv.hasDerivAt.comp_hasGradientAt hv_grad_at).hasFDerivAt.mul
      hw_grad_at.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [add_apply, smul_apply, toDual_apply_apply, Function.comp_apply,
      inner_add_left, inner_smul_left, smul_eq_mul, RCLike.conj_to_real]
    ring
  have hrhs_grad : HasGradientAt rhs
      ((p * (-f (v x)) ^ (p - 1) +
          (deriv (deriv f) (v x) / deriv f (v x) ^ 2) * (-f (v x)) ^ p -
          M * ((q - 1) * |deriv f (v x)| ^ (q - 2) * deriv (deriv f) (v x)) * w x ^ (q / 2) +
          deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x) • ∇ v x +
        (deriv (deriv f) (v x) / deriv f (v x) -
          M * (|deriv f (v x)| ^ q / deriv f (v x)) * (q / 2 * w x ^ (q / 2 - 1))) • ∇ w x)
      x := by
    have h12 := ((hg1.comp_hasGradientAt hv_grad_at).hasFDerivAt.sub hg2.hasFDerivAt).add
      hg3.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h12.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [add_apply, sub_apply, toDual_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hgrad_neg : ∇ (fun y ↦ -Δ v y) x = ∇ rhs x := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ -Δ v y) x) =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ rhs x)
    rw [hneg_Δv_nhds.fderiv_eq]
  have hboch := laplacian_norm_sq_gradient_eq hv_c3
  have hneg_Δw : -Δ w x = 2 * ⟪∇ (fun y ↦ -Δ v y) x, ∇ v x⟫_ℝ - 2 * hessNorm v x ^ 2 := by
    have hΔ_neg : ∇ (fun y ↦ -Δ v y) x = -∇ (Δ v) x := TauCeti.gradient_neg
    rw [hΔ_neg, inner_neg_left, hboch]; ring
  rw [hneg_Δw, hgrad_neg, hrhs_grad.gradient, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, show ⟪∇ v x, ∇ v x⟫_ℝ = w x from real_inner_self_eq_norm_sq _]
  have hw_q2_1 : w x ^ (q / 2) * w x = w x ^ ((q + 2) / 2) := by
    rw [show (q + 2) / 2 = q / 2 + 1 by ring, Real.rpow_add hw_pos, Real.rpow_one]
  have hw_q2_2 : w x ^ (q / 2 - 1) = w x ^ ((q - 2) / 2) := by congr 1; ring
  rw [hw_q2_2]
  linear_combination (norm := ring) (-2 * (M * ((q - 1) * |deriv f (v x)| ^ (q - 2) *
    deriv (deriv f) (v x)))) * hw_q2_1

end BochnerAndTransformedPDE

section GeneralDifferentialInequality

/-- **Lemma `lem:L(wueta)`** (TeX lines 572–581): general local differential inequality for
`L_α(u^α w^γ η)` when `M ≥ 0`, `γ ≥ 1`, `0 ≤ η x`, and `w x > 0`. -/
theorem lem_L_wueta {N : ℕ} {M p q α γ : ℝ} (hM : 0 ≤ M) (hγ : 1 ≤ γ)
    {f : ℝ → ℝ} {u v η : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu_pos : 0 < u x) (hf_c3 : ContDiffAt ℝ 3 f (v x)) (hf'_ne : deriv f (v x) ≠ 0)
    (hv_c3 : ContDiffAt ℝ 3 v x) (huv : u =ᶠ[𝓝 x] fun y ↦ -f (v y))
    (hpde : ∀ᶠ y in 𝓝 x, -Δ u y = u y ^ p + M * ‖∇ u y‖ ^ q)
    (hη_c2 : ContDiffAt ℝ 2 η x) (_hη_nn : 0 ≤ η x) (hw_pos : 0 < ‖∇ v x‖ ^ 2) :
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2;
    let f' := deriv f (v x);
    let f'' := deriv (deriv f) (v x);
    u x ^ (1 - α) * w x ^ (1 - γ) *
        ellipticOp (driftVec M q α f v) (fun y ↦ u y ^ α * w y ^ γ * η y) x ≤
      γ * u x * (-((γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2) - 2 * hessNorm v x ^ 2 +
        (2 * p + 2 * (f'' * u x / f' ^ 2) + α / γ) * u x ^ (p - 1) * w x +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
      γ * M * (q - 1) * (2 * |f'| ^ (q - 2) * f'' * u x + (α / γ) * |f'| ^ q) *
        w x ^ ((q + 2) / 2) * η x +
      (α * (α + 1) * (u x)⁻¹ * f' ^ 2 + 2 * α * f'') * w x ^ 2 * η x -
      2 * γ * u x * ⟪∇ w x, ∇ η x⟫_ℝ +
      u x * w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2) +
        2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ +
      √(N : ℝ) * u x * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
  intro w f' f''
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hw_ne : w x ≠ 0 := hw_pos.ne'
  have hu_c3 : ContDiffAt ℝ 3 u x := (hf_c3.neg.comp x hv_c3).congr_of_eventuallyEq huv
  have hu_c2 : ContDiffAt ℝ 2 u x := hu_c3.of_le (by norm_num)
  have hw_c2 : ContDiffAt ℝ 2 w x := by
    have hgrad : ContDiffAt ℝ 2 (∇ v) x := hv_c3.gradient_right (by norm_num)
    have heq : w = fun y ↦ ⟪∇ v y, ∇ v y⟫_ℝ := funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]; exact ContDiffAt.inner ℝ hgrad hgrad
  have hualpha_c2 : ContDiffAt ℝ 2 (fun y ↦ u y ^ α) x :=
    (Real.contDiffAt_rpow_const_of_ne (p := α) hu_pos.ne').comp x hu_c2
  have hwgamma_c2 : ContDiffAt ℝ 2 (fun y ↦ w y ^ γ) x :=
    (Real.contDiffAt_rpow_const_of_ne (p := γ) hw_ne).comp x hw_c2
  have huv_x : f (v x) = -u x := by linarith [huv.eq_of_nhds]
  have hgrad_u : ∇ u x = (-f') • ∇ v x := by
    have h1 : ∇ u x = ∇ (fun y ↦ -f (v y)) x := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u x) =
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ -f (v y)) x)
      rw [huv.fderiv_eq]
    have hfd : HasDerivAt (fun s ↦ -f s) (-f') (v x) :=
      (hf_c3.differentiableAt (by norm_num)).hasDerivAt.neg
    have hcomp := hfd.comp_hasGradientAt (hv_c3.differentiableAt (by norm_num)).hasGradientAt
    rw [h1]; exact hcomp.gradient
  have hgrad_ualpha : ∇ (fun y ↦ u y ^ α) x = (α * u x ^ (α - 1)) • ∇ u x :=
    gradient_rpow_at (hu_c2.differentiableAt (by norm_num)) hu_pos.ne' α
  have hgrad_wgamma : ∇ (fun y ↦ w y ^ γ) x = (γ * w x ^ (γ - 1)) • ∇ w x :=
    gradient_rpow_at (hw_c2.differentiableAt (by norm_num)) hw_ne γ
  have hgrad_prod : ∇ (fun y ↦ u y ^ α * w y ^ γ) x =
      u x ^ α • ∇ (fun y ↦ w y ^ γ) x + w x ^ γ • ∇ (fun y ↦ u y ^ α) x :=
    gradient_mul_at (hualpha_c2.differentiableAt (by norm_num))
      (hwgamma_c2.differentiableAt (by norm_num))
  have hgrad_all : ∇ (fun y ↦ u y ^ α * w y ^ γ * η y) x =
      (u x ^ α * w x ^ γ) • ∇ η x + η x • ∇ (fun y ↦ u y ^ α * w y ^ γ) x :=
    gradient_mul_at ((hualpha_c2.mul hwgamma_c2).differentiableAt (by norm_num))
      (hη_c2.differentiableAt (by norm_num))
  have hnorm_u_sq : ‖∇ u x‖ ^ 2 = f' ^ 2 * w x := by
    rw [hgrad_u, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  have hnorm_u_q : ‖∇ u x‖ ^ q = |f'| ^ q * w x ^ (q / 2) := by
    rw [hgrad_u, norm_smul, Real.norm_eq_abs, abs_neg,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    change |f'| ^ q * ‖∇ v x‖ ^ q = |f'| ^ q * (‖∇ v x‖ ^ 2) ^ (q / 2)
    rw [← Real.rpow_natCast ‖∇ v x‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (q / 2) = q from by push_cast; ring]
  have hΔ_ualpha : Δ (fun y ↦ u y ^ α) x =
      α * (α - 1) * u x ^ (α - 2) * f' ^ 2 * w x -
        α * u x ^ (α - 1) * (u x ^ p + M * |f'| ^ q * w x ^ (q / 2)) := by
    have hcomp := (Real.contDiffAt_rpow_const_of_ne (p := α) (n := 2) hu_pos.ne').laplacian_comp
      hu_c2
    change Δ (fun y ↦ u y ^ α) x = _ at hcomp
    have hderiv1 : deriv (fun r : ℝ ↦ r ^ α) (u x) = α * u x ^ (α - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).deriv
    have hderiv2 : deriv (deriv (fun r : ℝ ↦ r ^ α)) (u x) = α * (α - 1) * u x ^ (α - 2) := by
      have hev : deriv (fun r : ℝ ↦ r ^ α) =ᶠ[𝓝 (u x)] fun r ↦ α * r ^ (α - 1) := by
        filter_upwards [lt_mem_nhds hu_pos] with r hr
        exact (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv
      rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).const_mul α).deriv,
        show α - 1 - 1 = α - 2 by ring]
      ring
    have hΔu : Δ u x = -(u x ^ p + M * ‖∇ u x‖ ^ q) := by linarith [hpde.self_of_nhds]
    rw [hcomp, hderiv1, hderiv2, hnorm_u_sq, hΔu, hnorm_u_q]; ring
  have hΔ_wgamma : Δ (fun y ↦ w y ^ γ) x =
      γ * (γ - 1) * w x ^ (γ - 2) * ‖∇ w x‖ ^ 2 + γ * w x ^ (γ - 1) * Δ w x := by
    have hcomp := (Real.contDiffAt_rpow_const_of_ne (p := γ) (n := 2) hw_ne).laplacian_comp
      hw_c2
    change Δ (fun y ↦ w y ^ γ) x = _ at hcomp
    have hderiv1 : deriv (fun r : ℝ ↦ r ^ γ) (w x) = γ * w x ^ (γ - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hw_ne)).deriv
    have hderiv2 : deriv (deriv (fun r : ℝ ↦ r ^ γ)) (w x) = γ * (γ - 1) * w x ^ (γ - 2) := by
      have hev : deriv (fun r : ℝ ↦ r ^ γ) =ᶠ[𝓝 (w x)] fun r ↦ γ * r ^ (γ - 1) := by
        filter_upwards [lt_mem_nhds hw_pos] with r hr
        exact (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv
      rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hw_ne)).const_mul γ).deriv,
        show γ - 1 - 1 = γ - 2 by ring]
      ring
    rw [hcomp, hderiv1, hderiv2]
  have hΔ_all : Δ (fun y ↦ u y ^ α * w y ^ γ * η y) x =
      (u x ^ α * w x ^ γ) * Δ η x + 2 * ⟪∇ (fun y ↦ u y ^ α * w y ^ γ) x, ∇ η x⟫_ℝ +
        η x * (u x ^ α * Δ (fun y ↦ w y ^ γ) x +
          2 * ⟪∇ (fun y ↦ u y ^ α) x, ∇ (fun y ↦ w y ^ γ) x⟫_ℝ +
          w x ^ γ * Δ (fun y ↦ u y ^ α) x) := by
    rw [(hualpha_c2.mul hwgamma_c2).laplacian_fun_mul hη_c2,
      hualpha_c2.laplacian_fun_mul hwgamma_c2]
  have hu_id : u x ^ (1 - α) * u x ^ α = u x := by
    rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
  have hu_inv : u x ^ (1 - α) * u x ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hu_pos, show 1 - α + (α - 1) = 0 from by ring, Real.rpow_zero]
  have hu_inv2 : u x ^ (1 - α) * u x ^ (α - 2) = (u x)⁻¹ := by
    rw [← Real.rpow_add hu_pos, show 1 - α + (α - 2) = -1 from by ring, Real.rpow_neg_one]
  have hw_id : w x ^ (1 - γ) * w x ^ γ = w x := by
    rw [← Real.rpow_add hw_pos, sub_add_cancel, Real.rpow_one]
  have hw_inv : w x ^ (1 - γ) * w x ^ (γ - 1) = 1 := by
    rw [← Real.rpow_add hw_pos, show 1 - γ + (γ - 1) = 0 from by ring, Real.rpow_zero]
  have hw_inv2 : w x ^ (1 - γ) * w x ^ (γ - 2) = (w x)⁻¹ := by
    rw [← Real.rpow_add hw_pos, show 1 - γ + (γ - 2) = -1 from by ring, Real.rpow_neg_one]
  have hw_q_half : w x ^ (q / 2) * w x = w x ^ ((q + 2) / 2) := by
    rw [show (q + 2) / 2 = q / 2 + 1 by ring, Real.rpow_add hw_pos, Real.rpow_one]
  have hw_q_m2 : w x ^ ((q - 2) / 2) * w x ^ ((1 : ℝ) / 2) = w x ^ ((q - 1) / 2) := by
    rw [← Real.rpow_add hw_pos]; congr 1; ring
  have hw_q_m2_sq : w x ^ ((q - 2) / 2) * w x ^ 2 = w x ^ ((q + 2) / 2) := by
    rw [← Real.rpow_natCast (w x) 2, ← Real.rpow_add hw_pos]; congr 1; push_cast; ring
  have hup_eq : u x ^ p = u x * u x ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu_pos, Real.rpow_one]
  have hfp_eq : (-f (v x)) ^ p = u x * u x ^ (p - 1) := by
    rw [← huv.eq_of_nhds]; exact hup_eq
  have hf_pm1 : (-f (v x)) ^ (p - 1) = u x ^ (p - 1) := by rw [← huv.eq_of_nhds]
  have hcs1 : u x * w x * ((q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f') *
      ⟪∇ v x, ∇ η x⟫_ℝ) ≤
      u x * w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2) +
        2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ := by
    have hnorm_v : ‖∇ v x‖ = w x ^ ((1 : ℝ) / 2) := by
      change ‖∇ v x‖ = (‖∇ v x‖ ^ 2) ^ ((1 : ℝ) / 2)
      rw [← Real.rpow_natCast ‖∇ v x‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 from by push_cast; ring, Real.rpow_one]
    have hinner_le : |⟪∇ v x, ∇ η x⟫_ℝ| ≤ w x ^ ((1 : ℝ) / 2) * ‖∇ η x‖ := by
      rw [← hnorm_v]; exact abs_real_inner_le_norm _ _
    have hcoeff_le : |q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f'| ≤
        |q| * M * |f'| ^ (q - 1) * w x ^ ((q - 2) / 2) + 2 * |f'' / f'| := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg hM,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg hw_pos.le _), mul_div_assoc,
          show |f'| ^ q / |f'| = |f'| ^ (q - 1) by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one |f'|, ← Real.rpow_add (abs_pos.2 hf'_ne),
              sub_eq_add_neg]]
      · rw [mul_div_assoc, abs_mul, abs_of_nonneg zero_le_two]
    have hprod_le : (q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f') *
        ⟪∇ v x, ∇ η x⟫_ℝ ≤
        (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2) +
          2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ := by
      calc (q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f') * ⟪∇ v x, ∇ η x⟫_ℝ
          ≤ |q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f'| *
              |⟪∇ v x, ∇ η x⟫_ℝ| := (le_abs_self _).trans (abs_mul _ _).le
        _ ≤ (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 2) / 2) + 2 * |f'' / f'|) *
              (w x ^ ((1 : ℝ) / 2) * ‖∇ η x‖) :=
            mul_le_mul hcoeff_le hinner_le (abs_nonneg _) (by positivity)
        _ = _ := by rw [← hw_q_m2]; ring
    calc u x * w x * ((q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f') *
            ⟪∇ v x, ∇ η x⟫_ℝ)
        ≤ u x * w x * ((|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2) +
            2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖) :=
          mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hu_pos.le hw_pos.le)
      _ = _ := by ring
  have hcs2 : -(u x * w x * Δ η x) ≤
      √(N : ℝ) * u x * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
    have hΔ := (neg_le_abs (Δ η x)).trans (abs_laplacian_le_sqrt_mul_hilbertSchmidtNorm hη_c2)
    have h1 := mul_le_mul_of_nonneg_left hΔ (mul_nonneg hu_pos.le hw_pos.le)
    linarith
  have hpiece_eq : u x ^ (1 - α) * w x ^ (1 - γ) *
        ellipticOp (driftVec M q α f v) (fun y ↦ u y ^ α * w y ^ γ * η y) x =
      (γ * u x * (-((γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2) - 2 * hessNorm v x ^ 2 +
          (2 * p + 2 * (f'' * u x / f' ^ 2) + α / γ) * u x ^ (p - 1) * w x +
          2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
        γ * M * (q - 1) * (2 * |f'| ^ (q - 2) * f'' * u x + (α / γ) * |f'| ^ q) *
          w x ^ ((q + 2) / 2) * η x +
        (α * (α + 1) * (u x)⁻¹ * f' ^ 2 + 2 * α * f'') * w x ^ 2 * η x -
        2 * γ * u x * ⟪∇ w x, ∇ η x⟫_ℝ) +
      u x * w x * ((q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f') *
        ⟪∇ v x, ∇ η x⟫_ℝ) - u x * w x * Δ η x := by
    have hΔw_eq := neg_laplacian_w_eq hu_pos hf_c3 hf'_ne hv_c3 huv hpde hw_pos
    have hΔw_eq' : -Δ w x =
        2 * p * (-f (v x)) ^ (p - 1) * w x +
        2 * (f'' / f' ^ 2) * (-f (v x)) ^ p * w x +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2 +
        2 * (f'' / f') * ⟪∇ w x, ∇ v x⟫_ℝ -
        2 * M * (q - 1) * |f'| ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) -
        M * q * (|f'| ^ q / f') * w x ^ ((q - 2) / 2) * ⟪∇ w x, ∇ v x⟫_ℝ -
        2 * hessNorm v x ^ 2 := hΔw_eq
    have hvw_sq : ⟪∇ v x, ∇ v x⟫_ℝ = w x := real_inner_self_eq_norm_sq _
    have hinner_vw : ⟪∇ v x, ∇ w x⟫_ℝ = ⟪∇ w x, ∇ v x⟫_ℝ := real_inner_comm _ _
    have hterm1 : u x ^ (1 - α) * w x ^ (1 - γ) *
          (-(w x ^ γ * Δ (fun y ↦ u y ^ α) x * η x)) =
        (-α * (α - 1) * (u x)⁻¹ * f' ^ 2 * w x ^ 2 + α * u x ^ p * w x +
          α * M * |f'| ^ q * w x ^ ((q + 2) / 2)) * η x := by
      rw [hΔ_ualpha]
      calc u x ^ (1 - α) * w x ^ (1 - γ) *
            (-(w x ^ γ * (α * (α - 1) * u x ^ (α - 2) * f' ^ 2 * w x -
              α * u x ^ (α - 1) * (u x ^ p + M * |f'| ^ q * w x ^ (q / 2))) * η x))
          = (-(α * (α - 1) * (u x ^ (1 - α) * u x ^ (α - 2)) * (w x ^ (1 - γ) * w x ^ γ) *
                f' ^ 2 * w x) +
              α * (u x ^ (1 - α) * u x ^ (α - 1)) * (w x ^ (1 - γ) * w x ^ γ) *
                (u x ^ p + M * |f'| ^ q * w x ^ (q / 2))) * η x := by ring
        _ = _ := by
            rw [hu_inv2, hu_inv, hw_id]
            linear_combination (norm := ring) α * M * |f'| ^ q * η x * hw_q_half
    have hterm2 : u x ^ (1 - α) * w x ^ (1 - γ) *
          (-(u x ^ α * Δ (fun y ↦ w y ^ γ) x * η x)) =
        γ * u x * (-((γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2) + (-Δ w x)) * η x := by
      rw [hΔ_wgamma]
      calc u x ^ (1 - α) * w x ^ (1 - γ) *
            (-(u x ^ α * (γ * (γ - 1) * w x ^ (γ - 2) * ‖∇ w x‖ ^ 2 +
              γ * w x ^ (γ - 1) * Δ w x) * η x))
          = γ * (u x ^ (1 - α) * u x ^ α) *
              (-((γ - 1) * (w x ^ (1 - γ) * w x ^ (γ - 2)) * ‖∇ w x‖ ^ 2) +
                (w x ^ (1 - γ) * w x ^ (γ - 1)) * (-Δ w x)) * η x := by ring
        _ = _ := by rw [hu_id, hw_inv2, hw_inv, one_mul]
    have hterm3 : u x ^ (1 - α) * w x ^ (1 - γ) *
          (-(2 * ⟪∇ (fun y ↦ u y ^ α) x, ∇ (fun y ↦ w y ^ γ) x⟫_ℝ * η x)) =
        2 * α * γ * f' * ⟪∇ w x, ∇ v x⟫_ℝ * η x := by
      rw [hgrad_ualpha, hgrad_wgamma, hgrad_u, smul_smul, real_inner_smul_left,
        real_inner_smul_right, hinner_vw]
      calc u x ^ (1 - α) * w x ^ (1 - γ) *
            (-(2 * (α * u x ^ (α - 1) * -f' *
              (γ * w x ^ (γ - 1) * ⟪∇ w x, ∇ v x⟫_ℝ)) * η x))
          = 2 * α * γ * f' * (u x ^ (1 - α) * u x ^ (α - 1)) *
              (w x ^ (1 - γ) * w x ^ (γ - 1)) * ⟪∇ w x, ∇ v x⟫_ℝ * η x := by ring
        _ = _ := by rw [hu_inv, hw_inv]; ring
    have hterm4 : u x ^ (1 - α) * w x ^ (1 - γ) *
          (-(2 * ⟪∇ (fun y ↦ u y ^ α * w y ^ γ) x, ∇ η x⟫_ℝ) - u x ^ α * w x ^ γ * Δ η x) =
        -2 * γ * u x * ⟪∇ w x, ∇ η x⟫_ℝ + 2 * α * f' * w x * ⟪∇ v x, ∇ η x⟫_ℝ -
          u x * w x * Δ η x := by
      rw [hgrad_prod, hgrad_ualpha, hgrad_wgamma, hgrad_u, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]
      calc u x ^ (1 - α) * w x ^ (1 - γ) *
            (-(2 * (u x ^ α * (γ * w x ^ (γ - 1) * ⟪∇ w x, ∇ η x⟫_ℝ) +
              w x ^ γ * (α * u x ^ (α - 1) * (-f' * ⟪∇ v x, ∇ η x⟫_ℝ)))) -
              u x ^ α * w x ^ γ * Δ η x)
          = -2 * γ * (u x ^ (1 - α) * u x ^ α) * (w x ^ (1 - γ) * w x ^ (γ - 1)) *
                ⟪∇ w x, ∇ η x⟫_ℝ +
              2 * α * f' * (u x ^ (1 - α) * u x ^ (α - 1)) * (w x ^ (1 - γ) * w x ^ γ) *
                ⟪∇ v x, ∇ η x⟫_ℝ -
              (u x ^ (1 - α) * u x ^ α) * (w x ^ (1 - γ) * w x ^ γ) * Δ η x := by ring
        _ = _ := by rw [hu_id, hu_inv, hw_id, hw_inv]; ring
    have hterm5 : u x ^ (1 - α) * w x ^ (1 - γ) *
          ⟪driftVec M q α f v x, ∇ (fun y ↦ u y ^ α * w y ^ γ * η y) x⟫_ℝ =
        u x * w x * ((q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f') *
          ⟪∇ v x, ∇ η x⟫_ℝ) - 2 * α * f' * w x * ⟪∇ v x, ∇ η x⟫_ℝ +
        γ * u x * ((q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f') *
          ⟪∇ w x, ∇ v x⟫_ℝ) * η x -
        2 * α * γ * f' * ⟪∇ w x, ∇ v x⟫_ℝ * η x -
        α * q * M * |f'| ^ q * w x ^ ((q + 2) / 2) * η x +
        2 * α * f'' * w x ^ 2 * η x +
        2 * α ^ 2 * (u x)⁻¹ * f' ^ 2 * w x ^ 2 * η x := by
      dsimp only [driftVec]
      rw [hgrad_all, hgrad_prod, hgrad_ualpha, hgrad_wgamma, hgrad_u, huv_x]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hvw_sq, hinner_vw]
      set c₀ := q * M * |f'| ^ q / f' * w x ^ ((q - 2) / 2) - 2 * f'' / f'
      have hexp_all : u x ^ (1 - α) * w x ^ (1 - γ) *
            (u x ^ α * w x ^ γ * ((c₀ + 2 * α * f' / -u x) * ⟪∇ v x, ∇ η x⟫_ℝ) +
              η x * (u x ^ α * (γ * w x ^ (γ - 1) * ((c₀ + 2 * α * f' / -u x) *
                  ⟪∇ w x, ∇ v x⟫_ℝ)) +
                w x ^ γ * (α * u x ^ (α - 1) * (-f' * ((c₀ + 2 * α * f' / -u x) * w x))))) =
          (c₀ + 2 * α * f' / -u x) *
            ((u x ^ (1 - α) * u x ^ α) * (w x ^ (1 - γ) * w x ^ γ) * ⟪∇ v x, ∇ η x⟫_ℝ +
              η x * ((u x ^ (1 - α) * u x ^ α) * (w x ^ (1 - γ) * w x ^ (γ - 1)) * γ *
                  ⟪∇ w x, ∇ v x⟫_ℝ -
                (u x ^ (1 - α) * u x ^ (α - 1)) * (w x ^ (1 - γ) * w x ^ γ) *
                  α * f' * w x)) := by ring
      rw [hexp_all, hu_id, hu_inv, hw_id, hw_inv]
      have hsub1 : (c₀ + 2 * α * f' / -u x) * (u x * w x * ⟪∇ v x, ∇ η x⟫_ℝ) =
          u x * w x * (c₀ * ⟪∇ v x, ∇ η x⟫_ℝ) - 2 * α * f' * w x * ⟪∇ v x, ∇ η x⟫_ℝ := by
        field_simp [hu_pos.ne']; ring
      have hsub2 : (c₀ + 2 * α * f' / -u x) * (η x * (u x * 1 * γ * ⟪∇ w x, ∇ v x⟫_ℝ)) =
          γ * u x * (c₀ * ⟪∇ w x, ∇ v x⟫_ℝ) * η x - 2 * α * γ * f' * ⟪∇ w x, ∇ v x⟫_ℝ * η x := by
        field_simp [hu_pos.ne']; ring
      have hsub3 : (c₀ + 2 * α * f' / -u x) * (η x * (-(1 * w x * α * f' * w x))) =
          -α * q * M * |f'| ^ q * w x ^ ((q + 2) / 2) * η x + 2 * α * f'' * w x ^ 2 * η x +
            2 * α ^ 2 * (u x)⁻¹ * f' ^ 2 * w x ^ 2 * η x := by
        have hstep : (c₀ + 2 * α * f' / -u x) * (η x * (-(1 * w x * α * f' * w x))) =
            -α * q * M * (|f'| ^ q / f' * f') * (w x ^ ((q - 2) / 2) * w x ^ 2) * η x +
              2 * α * (f'' / f' * f') * w x ^ 2 * η x +
              2 * α ^ 2 * (u x)⁻¹ * f' ^ 2 * w x ^ 2 * η x := by
          dsimp only [c₀]
          field_simp [hu_pos.ne', hf'_ne]; ring
        rw [hstep, div_mul_cancel₀ _ hf'_ne, div_mul_cancel₀ _ hf'_ne, hw_q_m2_sq]
      linear_combination hsub1 + hsub2 + hsub3
    have hsplit_op : u x ^ (1 - α) * w x ^ (1 - γ) *
          ellipticOp (driftVec M q α f v) (fun y ↦ u y ^ α * w y ^ γ * η y) x =
        u x ^ (1 - α) * w x ^ (1 - γ) * (-(w x ^ γ * Δ (fun y ↦ u y ^ α) x * η x)) +
        u x ^ (1 - α) * w x ^ (1 - γ) * (-(u x ^ α * Δ (fun y ↦ w y ^ γ) x * η x)) +
        u x ^ (1 - α) * w x ^ (1 - γ) *
          (-(2 * ⟪∇ (fun y ↦ u y ^ α) x, ∇ (fun y ↦ w y ^ γ) x⟫_ℝ * η x)) +
        u x ^ (1 - α) * w x ^ (1 - γ) *
          (-(2 * ⟪∇ (fun y ↦ u y ^ α * w y ^ γ) x, ∇ η x⟫_ℝ) - u x ^ α * w x ^ γ * Δ η x) +
        u x ^ (1 - α) * w x ^ (1 - γ) *
          ⟪driftVec M q α f v x, ∇ (fun y ↦ u y ^ α * w y ^ γ * η y) x⟫_ℝ := by
      dsimp only [ellipticOp]; rw [hΔ_all]; ring
    have hγα : γ * (α / γ) = α := mul_div_cancel₀ α hγ_pos.ne'
    rw [hsplit_op, hterm1, hterm2, hterm3, hterm4, hterm5, hΔw_eq', hf_pm1, hfp_eq, hup_eq]
    linear_combination (norm := ring)
      (M * (q - 1) * |f'| ^ q * w x ^ ((q + 2) / 2) * η x -
        u x * u x ^ (p - 1) * w x * η x) * hγα
  linarith [hpiece_eq, hcs1, hcs2]

/-- Pointwise bound `‖∇ (‖∇ v‖²) x‖ ≤ 2 * hessNorm v x * ‖∇ v x‖` for `v ∈ C²` at `x`. -/
theorem norm_gradient_norm_sq_le {N : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hv : ContDiffAt ℝ 2 v x) :
    ‖∇ (fun y ↦ ‖∇ v y‖ ^ 2) x‖ ≤ 2 * hessNorm v x * ‖∇ v x‖ := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  let T := fderiv ℝ (∇ v) x
  have hT_fin : T.hilbertSchmidtEnergy b.toHilbertBasis ≠ ⊤ := by
    rw [T.hilbertSchmidtEnergy_def b.toHilbertBasis, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.pow_ne_top (by simp)
  have hT_le : ‖T‖ ≤ hessNorm v x := T.norm_le_hilbertSchmidtNorm b.toHilbertBasis hT_fin
  have hgrad_diff : DifferentiableAt ℝ (∇ v) x :=
    (hv.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
  have hfd_w : fderiv ℝ w x = 2 • ((innerSL ℝ (∇ v x)).comp T) :=
    (hgrad_diff.hasFDerivAt.norm_sq).fderiv
  have hsq : ‖∇ w x‖ ^ 2 ≤ (2 * hessNorm v x * ‖∇ v x‖) * ‖∇ w x‖ := by
    calc ‖∇ w x‖ ^ 2 = ⟪∇ w x, ∇ w x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = fderiv ℝ w x (∇ w x) := inner_gradient_left
      _ = 2 * ⟪∇ v x, T (∇ w x)⟫_ℝ := by simp [hfd_w, nsmul_eq_mul]
      _ ≤ 2 * (‖∇ v x‖ * ‖T (∇ w x)‖) := by
          gcongr; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ 2 * (‖∇ v x‖ * (‖T‖ * ‖∇ w x‖)) := by gcongr; exact T.le_opNorm _
      _ ≤ 2 * (‖∇ v x‖ * (hessNorm v x * ‖∇ w x‖)) := by gcongr
      _ = (2 * hessNorm v x * ‖∇ v x‖) * ‖∇ w x‖ := by ring
  by_cases hw0 : ‖∇ w x‖ = 0
  · rw [hw0]; exact mul_nonneg (mul_nonneg zero_le_two (hessNorm v x |> fun r ↦
      ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) (norm_nonneg _)
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0))

/-- For `v ∈ C²` at `x ∈ ℝ^N`, `(Δ v x)² ≤ N * hessNorm v x ^ 2`. -/
theorem sq_laplacian_le_finrank_mul_hessNorm_sq {N : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hv : ContDiffAt ℝ 2 v x) :
    (Δ v x) ^ 2 ≤ (N : ℝ) * hessNorm v x ^ 2 := by
  have habs := abs_laplacian_le_sqrt_mul_hilbertSchmidtNorm hv
  calc (Δ v x) ^ 2 = |Δ v x| ^ 2 := (sq_abs _).symm
    _ ≤ (√(N : ℝ) * hessNorm v x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (N : ℝ) * hessNorm v x ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Combined `(1/N) (Δv)^2` and Young absorption bound used in `G₁`, `G₂`, `G₄`, and `G₆`:
`-2 * ‖D²v‖_HS² η - 2 ⟪∇w, ∇η⟫ ≤ -(N : ℝ)⁻¹ (-Δv)² η + 4 w η⁻¹ ‖∇η‖²`. -/
theorem neg_two_hessNorm_sub_two_inner_le {N : ℕ} (hN : 0 < N)
    {v η : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hv : ContDiffAt ℝ 2 v x) (hη : 0 < η x) :
    let w := fun y ↦ ‖∇ v y‖ ^ 2;
    -2 * hessNorm v x ^ 2 * η x - 2 * ⟪∇ w x, ∇ η x⟫_ℝ ≤
      -((N : ℝ))⁻¹ * (-Δ v x) ^ 2 * η x + 4 * w x * (η x)⁻¹ * ‖∇ η x‖ ^ 2 := by
  intro w
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hlap : -hessNorm v x ^ 2 * η x ≤ -((N : ℝ))⁻¹ * (-Δ v x) ^ 2 * η x := by
    have h1 := sq_laplacian_le_finrank_mul_hessNorm_sq hv
    have h2 : (N : ℝ)⁻¹ * (-Δ v x) ^ 2 ≤ hessNorm v x ^ 2 := by
      rw [neg_sq]
      exact (inv_mul_le_iff₀ hN_pos).2 (by simpa only [mul_comm] using h1)
    have h3 := mul_le_mul_of_nonneg_right h2 hη.le
    linarith
  have hinner : -hessNorm v x ^ 2 * η x - 2 * ⟪∇ w x, ∇ η x⟫_ℝ ≤
      4 * w x * (η x)⁻¹ * ‖∇ η x‖ ^ 2 := by
    have hgw := norm_gradient_norm_sq_le hv
    have hcs : -2 * ⟪∇ w x, ∇ η x⟫_ℝ ≤ 4 * hessNorm v x * ‖∇ v x‖ * ‖∇ η x‖ := by
      calc -2 * ⟪∇ w x, ∇ η x⟫_ℝ ≤ 2 * |⟪∇ w x, ∇ η x⟫_ℝ| := by
            have := neg_le_abs ⟪∇ w x, ∇ η x⟫_ℝ; linarith
        _ ≤ 2 * (‖∇ w x‖ * ‖∇ η x‖) := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ 2 * (2 * hessNorm v x * ‖∇ v x‖ * ‖∇ η x‖) := by gcongr
        _ = _ := by ring
    have h0 : 0 ≤ (hessNorm v x * √(η x) - 2 * ‖∇ v x‖ * (√(η x))⁻¹ * ‖∇ η x‖) ^ 2 := sq_nonneg _
    have hsq : (√(η x)) ^ 2 = η x := Real.sq_sqrt hη.le
    have hsqrt_ne : √(η x) ≠ 0 := (Real.sqrt_pos.2 hη).ne'
    have hmul : hessNorm v x * √(η x) * (2 * ‖∇ v x‖ * (√(η x))⁻¹ * ‖∇ η x‖) =
        2 * hessNorm v x * ‖∇ v x‖ * ‖∇ η x‖ := by
      field_simp [hsqrt_ne]
    have hinv2 : ((√(η x))⁻¹) ^ 2 = (η x)⁻¹ := by rw [inv_pow, hsq]
    have hexp : (hessNorm v x * √(η x) - 2 * ‖∇ v x‖ * (√(η x))⁻¹ * ‖∇ η x‖) ^ 2 =
        hessNorm v x ^ 2 * (√(η x)) ^ 2 -
          2 * (hessNorm v x * √(η x) * (2 * ‖∇ v x‖ * (√(η x))⁻¹ * ‖∇ η x‖)) +
          4 * ‖∇ v x‖ ^ 2 * ((√(η x))⁻¹) ^ 2 * ‖∇ η x‖ ^ 2 := by ring
    rw [hexp, hsq, hmul, hinv2] at h0
    change -hessNorm v x ^ 2 * η x - 2 * ⟪∇ w x, ∇ η x⟫_ℝ ≤
      4 * ‖∇ v x‖ ^ 2 * (η x)⁻¹ * ‖∇ η x‖ ^ 2
    linarith
  linarith

end GeneralDifferentialInequality

end Papers.arxiv_2609_13738
