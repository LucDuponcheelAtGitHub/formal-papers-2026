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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Smooth Cut-Off Function and Hessian Decay Estimates (`arXiv:2609.13738` v1)

This module defines the polynomial cut-off `η` (`dfi-eta` in Section 2 of Liang–Zhang,
`arXiv:2609.13738` v1, `CC BY 4.0`) and proves its pointwise bounds, `C^∞` interior regularity on
`B_{3R/4}(x₀)`, the Hilbert–Schmidt vs. operator norm bound in `ℝ^N`, and the gradient/Hessian
decay estimates (`η^{-1} |∇η|^2`, `|∇η|`, `|D²η|_HS ≤ C R^{-2} η^a`).

Note on `dfi-eta` (TeX line 526 vs. 533): the explicit formula `η(x) = ρ(x)^k` with
`ρ(x) = (1 - (3R/4)^{-2} ‖x - x₀‖^2)_+` satisfies `η(x₀) = 1` and `η ≥ (5/9)^k` on
`closedBall x₀ (R / 2)` (rather than `η ≡ 1` on `B_{R/2}`), which suffices for all estimates
throughout the paper; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section Cutoff

/-- Smooth-interior polynomial cut-off `η(x) = max (1 - (3R/4)⁻² ‖x - x₀‖²) 0 ^ k` (`dfi-eta`). -/
@[expose]
def etaCutoff {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (max (1 - ((3 * R / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2) 0) ^ k

lemma etaCutoff_nonneg {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ etaCutoff x₀ R k x :=
  pow_nonneg (le_max_right _ _) k

lemma etaCutoff_le_one {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : etaCutoff x₀ R k x ≤ 1 := by
  refine pow_le_one₀ (le_max_right _ _) (max_le ?_ zero_le_one)
  have hsq : 0 ≤ ((3 * R / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2 := by positivity
  linarith

lemma etaCutoff_self {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (k : ℕ) :
    etaCutoff x₀ R k x₀ = 1 := by
  simp [etaCutoff]

private lemma inv_radius_sq_mul_norm_sq_lt_one {N : ℕ} {x₀ y : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hR : 0 < R) (hy : y ∈ ball x₀ (3 * R / 4)) :
    ((3 * R / 4)⁻¹) ^ 2 * ‖y - x₀‖ ^ 2 < 1 := by
  have hR' : 0 < 3 * R / 4 := by positivity
  have hdist : ‖y - x₀‖ < 3 * R / 4 := by simpa [mem_ball, dist_eq_norm] using hy
  have h1 : (3 * R / 4)⁻¹ * ‖y - x₀‖ < 1 := by
    rw [inv_mul_lt_iff₀ hR', mul_one]
    exact hdist
  have h2 : ((3 * R / 4)⁻¹ * ‖y - x₀‖) ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [mul_pow, one_pow] at h2
  exact h2

lemma etaCutoff_pos_of_mem_ball {N : ℕ} {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (k : ℕ) (hx : x ∈ ball x₀ (3 * R / 4)) : 0 < etaCutoff x₀ R k x :=
  pow_pos (lt_max_of_lt_left (sub_pos.2 (inv_radius_sq_mul_norm_sq_lt_one hR hx))) k

lemma etaCutoff_eq_zero_of_le_dist {N : ℕ} {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 1 ≤ k) (hx : 3 * R / 4 ≤ dist x x₀) : etaCutoff x₀ R k x = 0 := by
  have hR' : 0 < 3 * R / 4 := by positivity
  have hdist : 3 * R / 4 ≤ ‖x - x₀‖ := by simpa [dist_eq_norm] using hx
  have hge1 : 1 ≤ ((3 * R / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2 := by
    have h1 : 1 ≤ (3 * R / 4)⁻¹ * ‖x - x₀‖ := by rwa [le_inv_mul_iff₀ hR', mul_one]
    have h2 : 1 ≤ ((3 * R / 4)⁻¹ * ‖x - x₀‖) ^ 2 := one_le_pow₀ h1
    simpa [mul_pow] using h2
  rw [etaCutoff, max_eq_right (sub_nonpos.2 hge1), zero_pow (Nat.pos_iff_ne_zero.1 hk)]

lemma etaCutoff_ge_of_mem_closedBall {N : ℕ} {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (k : ℕ) (hx : x ∈ closedBall x₀ (R / 2)) : (5 / 9 : ℝ) ^ k ≤ etaCutoff x₀ R k x := by
  have hR' : 0 < 3 * R / 4 := by positivity
  have hdist : ‖x - x₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hle : ((3 * R / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2 ≤ 4 / 9 := by
    have h1 : (3 * R / 4)⁻¹ * ‖x - x₀‖ ≤ 2 / 3 := by
      calc (3 * R / 4)⁻¹ * ‖x - x₀‖ ≤ (3 * R / 4)⁻¹ * (R / 2) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 2 / 3 := by field_simp [hR.ne']; norm_num
    have h2 : ((3 * R / 4)⁻¹ * ‖x - x₀‖) ^ 2 ≤ (2 / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (2 / 3 : ℝ) ^ 2 = 4 / 9 := by norm_num
    have h4 : ((3 * R / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2 = ((3 * R / 4)⁻¹ * ‖x - x₀‖) ^ 2 := by ring
    rw [h4]
    exact h2.trans_eq h3
  exact pow_le_pow_left₀ (by norm_num) (le_max_of_le_left (by linarith)) k

lemma continuous_etaCutoff {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (k : ℕ) :
    Continuous (etaCutoff x₀ R k) := by
  unfold etaCutoff
  fun_prop

/-- Smooth polynomial representative of `etaCutoff` on `ball x₀ (3 * R / 4)`. -/
private def etaPoly {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 - ((3 * R / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2) ^ k

private lemma etaCutoff_eventuallyEq_etaPoly {N : ℕ} {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hR : 0 < R) (k : ℕ) (hx : x ∈ ball x₀ (3 * R / 4)) :
    etaCutoff x₀ R k =ᶠ[𝓝 x] etaPoly x₀ R k := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have h2 : ((3 * R / 4)⁻¹) ^ 2 * ‖y - x₀‖ ^ 2 < 1 := inv_radius_sq_mul_norm_sq_lt_one hR hy
  have hmax : max (1 - ((3 * R / 4)⁻¹) ^ 2 * ‖y - x₀‖ ^ 2) 0 =
      1 - ((3 * R / 4)⁻¹) ^ 2 * ‖y - x₀‖ ^ 2 := max_eq_left (sub_nonneg.2 h2.le)
  simp only [etaCutoff, etaPoly, hmax]

lemma contDiffOn_etaCutoff {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ContDiffOn ℝ ∞ (etaCutoff x₀ R k) (ball x₀ (3 * R / 4)) := by
  have hcd : ContDiff ℝ ∞ (etaPoly x₀ R k) := by
    unfold etaPoly
    have hid : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ x - x₀) :=
      contDiff_id.sub contDiff_const
    have hnsq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) := by
      have : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) =
          fun x ↦ ⟪x - x₀, x - x₀⟫_ℝ := funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
      rw [this]
      exact ContDiff.inner ℝ hid hid
    exact (contDiff_const.sub (contDiff_const.mul hnsq)).pow k
  intro x hx
  exact (hcd.contDiffAt.congr_of_eventuallyEq
    (etaCutoff_eventuallyEq_etaPoly hR k hx)).contDiffWithinAt

/-- Hilbert–Schmidt norm of a continuous linear endomorphism of `ℝ^N` is bounded by `√N ‖T‖`. -/
theorem hilbertSchmidtNorm_le_sqrt_mul_opNorm {N : ℕ}
    (T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    T.hilbertSchmidtNorm ≤ √(N : ℝ) * ‖T‖ := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  have hsq : T.hilbertSchmidtNorm ^ 2 ≤ (√(N : ℝ) * ‖T‖) ^ 2 := by
    rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis,
      T.hilbertSchmidtEnergy_def b.toHilbertBasis, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.pow_ne_top (by simp))]
    calc ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))),
            (‖T (b.toHilbertBasis i)‖ₑ ^ 2).toReal
        = ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))), ‖T (b i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [b.coe_toHilbertBasis, ENNReal.toReal_pow]
      _ ≤ ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))), (‖T‖ * ‖b i‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact sq_le_sq' (by linarith [norm_nonneg (T (b i)), T.le_opNorm (b i)])
              (T.le_opNorm (b i))
      _ = (N : ℝ) * ‖T‖ ^ 2 := by
            simp [b.orthonormal.norm_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (√(N : ℝ) * ‖T‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Explicit gradient and Hessian decay bounds `(dfi-eta)` for `etaCutoff x₀ R k` on
`ball x₀ (3 * R / 4)`, whenever `0 ≤ a` and `2 ≤ (1 - a) * k` (which forces `a < 1` and `k ≥ 2`). -/
theorem etaCutoff_bounds {N : ℕ} {a : ℝ} (ha0 : 0 ≤ a) {k : ℕ}
    (hk : 2 ≤ (1 - a) * (k : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (_ : 0 < R)
      {x : EuclideanSpace ℝ (Fin N)}, x ∈ ball x₀ (3 * R / 4) →
      let η := etaCutoff x₀ R k
      ‖∇ η x‖ ≤ C * R⁻¹ * η x ^ a ∧
      (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ≤ C * R⁻¹ ^ 2 * η x ^ a ∧
      (η x)⁻¹ * ‖∇ η x‖ ^ 2 ≤ C * R⁻¹ ^ 2 * η x ^ a := by
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by
      have : (1 - a) * (k : ℝ) ≤ 1 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
      linarith
    exact_mod_cast this
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  let C₀ : ℝ := max (8 * (k : ℝ) / 3)
    ((√(N : ℝ) + 1) * (64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 64 * (k : ℝ) ^ 2 / 9 +
      32 * (k : ℝ) / 9) + 1)
  refine ⟨C₀, by positivity, fun x₀ R hR x hx ↦ ?_⟩
  have hR' : 0 < 3 * R / 4 := by positivity
  let c : ℝ := ((3 * R / 4)⁻¹) ^ 2
  let ρ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ 1 - c * ‖y - x₀‖ ^ 2
  have hc_pos : 0 < c := by positivity
  have hρ_pos : 0 < ρ x := sub_pos.2 (inv_radius_sq_mul_norm_sq_lt_one hR hx)
  have hρ_le1 : ρ x ≤ 1 := by
    have : 0 ≤ c * ‖x - x₀‖ ^ 2 := by positivity
    dsimp [ρ]; linarith
  have hη_val : etaCutoff x₀ R k x = ρ x ^ k := by
    have hmax : max (1 - ((3 * R / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2) 0 =
        1 - c * ‖x - x₀‖ ^ 2 := max_eq_left hρ_pos.le
    simp only [etaCutoff, hmax]
    rfl
  have hka : (k : ℝ) * a ≤ (k : ℝ) - 2 := by linarith
  have hka1 : (k : ℝ) * a ≤ (k : ℝ) - 1 := by linarith
  have hpow_k1 : ρ x ^ ((k : ℕ) - 1) ≤ etaCutoff x₀ R k x ^ a := by
    rw [hη_val, ← Real.rpow_natCast (ρ x) (k - 1), ← Real.rpow_natCast (ρ x) k,
      ← Real.rpow_mul hρ_pos.le, Nat.cast_sub (by omega), Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 hka1
  have hpow_k2 : ρ x ^ ((k : ℕ) - 2) ≤ etaCutoff x₀ R k x ^ a := by
    rw [hη_val, ← Real.rpow_natCast (ρ x) (k - 2), ← Real.rpow_natCast (ρ x) k,
      ← Real.rpow_mul hρ_pos.le, Nat.cast_sub hk2, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 hka
  have hev : etaCutoff x₀ R k =ᶠ[𝓝 x] fun y ↦ ρ y ^ k :=
    (etaCutoff_eventuallyEq_etaPoly hR k hx).trans (Eventually.of_forall fun y ↦ by
      dsimp only [etaPoly, c, ρ])
  have hρ_fderiv : ∀ y : EuclideanSpace ℝ (Fin N),
      HasFDerivAt ρ ((-2 * c) • innerSL ℝ (y - x₀)) y := by
    intro y
    have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const x₀
    have hinner : HasFDerivAt (fun z ↦ ⟪z - x₀, z - x₀⟫_ℝ) (2 • innerSL ℝ (y - x₀)) y := by
      refine (hid.inner ℝ hid).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, add_apply,
        innerSL_apply_apply, two_smul]
      rw [real_inner_comm v]
    have hsq : HasFDerivAt (fun z ↦ ‖z - x₀‖ ^ 2) (2 • innerSL ℝ (y - x₀)) y := by
      simpa only [real_inner_self_eq_norm_sq] using hinner
    have hmul : HasFDerivAt (fun z ↦ c * ‖z - x₀‖ ^ 2) ((2 * c) • innerSL ℝ (y - x₀)) y :=
      (hsq.const_mul c).congr_fderiv (by ext v; simp; ring)
    simpa only [neg_smul, neg_mul] using hmul.const_sub 1
  have hgrad_poly : ∀ y : EuclideanSpace ℝ (Fin N),
      ∇ (fun z ↦ ρ z ^ k) y = ((-2 * (k : ℝ) * c) * ρ y ^ (k - 1)) • (y - x₀) := by
    intro y
    have hpow : HasFDerivAt (fun z ↦ ρ z ^ k)
        (((k : ℝ) * ρ y ^ (k - 1)) • ((-2 * c) • innerSL ℝ (y - x₀))) y :=
      (hasDerivAt_pow k (ρ y)).comp_hasFDerivAt y (hρ_fderiv y)
    refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
    refine hpow.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_smul_left]
    ring
  have hev_grad : ∇ (etaCutoff x₀ R k) =ᶠ[𝓝 x]
      fun y ↦ ((-2 * (k : ℝ) * c) * ρ y ^ (k - 1)) • (y - x₀) := by
    filter_upwards [hev.eventuallyEq_nhds] with y hy
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (etaCutoff x₀ R k) y) = _
    rw [hy.fderiv_eq]
    change ∇ (fun z ↦ ρ z ^ k) y = _
    exact hgrad_poly y
  have hgrad_x : ∇ (etaCutoff x₀ R k) x = ((-2 * (k : ℝ) * c) * ρ x ^ (k - 1)) • (x - x₀) :=
    hev_grad.eq_of_nhds
  have hx_lt : ‖x - x₀‖ < 3 * R / 4 := by simpa [mem_ball, dist_eq_norm] using hx
  have hc_val : c * (3 * R / 4) = (3 * R / 4)⁻¹ := by
    dsimp [c]; field_simp [hR'.ne']
  have hc_R : c = (16 / 9 : ℝ) * R⁻¹ ^ 2 := by
    dsimp [c]; field_simp [hR.ne']; ring
  have hnorm_grad_le_k1 :
      ‖∇ (etaCutoff x₀ R k) x‖ ≤ (8 * (k : ℝ) / 3) * R⁻¹ * ρ x ^ (k - 1) := by
    rw [hgrad_x, norm_smul, Real.norm_eq_abs,
      show -2 * (k : ℝ) * c * ρ x ^ (k - 1) = -(2 * (k : ℝ) * c * ρ x ^ (k - 1)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    calc 2 * (k : ℝ) * c * ρ x ^ (k - 1) * ‖x - x₀‖
        ≤ 2 * (k : ℝ) * c * ρ x ^ (k - 1) * (3 * R / 4) := by gcongr
      _ = 2 * (k : ℝ) * (c * (3 * R / 4)) * ρ x ^ (k - 1) := by ring
      _ = (8 * (k : ℝ) / 3) * R⁻¹ * ρ x ^ (k - 1) := by
          rw [hc_val]; field_simp [hR.ne']; ring
  have hbound1 : ‖∇ (etaCutoff x₀ R k) x‖ ≤ C₀ * R⁻¹ * etaCutoff x₀ R k x ^ a := by
    calc ‖∇ (etaCutoff x₀ R k) x‖
        ≤ (8 * (k : ℝ) / 3) * R⁻¹ * ρ x ^ (k - 1) := hnorm_grad_le_k1
      _ ≤ C₀ * R⁻¹ * etaCutoff x₀ R k x ^ a := by
          gcongr
          exact le_max_left _ _
  have hbound3 : (etaCutoff x₀ R k x)⁻¹ * ‖∇ (etaCutoff x₀ R k) x‖ ^ 2 ≤
      C₀ * R⁻¹ ^ 2 * etaCutoff x₀ R k x ^ a := by
    have hsq : ‖∇ (etaCutoff x₀ R k) x‖ ^ 2 ≤
        (64 * (k : ℝ) ^ 2 / 9) * R⁻¹ ^ 2 * (ρ x ^ (k - 1)) ^ 2 := by
      calc ‖∇ (etaCutoff x₀ R k) x‖ ^ 2
          ≤ ((8 * (k : ℝ) / 3) * R⁻¹ * ρ x ^ (k - 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_grad_le_k1 2
        _ = (64 * (k : ℝ) ^ 2 / 9) * R⁻¹ ^ 2 * (ρ x ^ (k - 1)) ^ 2 := by ring
    have hdiv : (etaCutoff x₀ R k x)⁻¹ * (ρ x ^ (k - 1)) ^ 2 = ρ x ^ (k - 2) := by
      have h1 : (ρ x ^ (k - 1)) ^ 2 = ρ x ^ (k - 2) * ρ x ^ k := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [hη_val, h1, ← mul_assoc, mul_comm _ (ρ x ^ (k - 2)), mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero k hρ_pos.ne'), mul_one]
    have hη_inv_nn : 0 ≤ (etaCutoff x₀ R k x)⁻¹ :=
      inv_nonneg.2 (etaCutoff_nonneg x₀ R k x)
    have hC0 : 64 * (k : ℝ) ^ 2 / 9 ≤ C₀ := by
      have hsqrt0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
      have h1 : 64 * (k : ℝ) ^ 2 / 9 ≤
          (√(N : ℝ) + 1) * (64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 64 * (k : ℝ) ^ 2 / 9 +
            32 * (k : ℝ) / 9) + 1 := by
        nlinarith [show 0 ≤ 64 * (k : ℝ) * ((k : ℝ) - 1) / 9 by positivity,
          show 0 ≤ 32 * (k : ℝ) / 9 by positivity,
          show 0 ≤ 64 * (k : ℝ) ^ 2 / 9 by positivity]
      exact h1.trans (le_max_right _ _)
    calc (etaCutoff x₀ R k x)⁻¹ * ‖∇ (etaCutoff x₀ R k) x‖ ^ 2
        ≤ (etaCutoff x₀ R k x)⁻¹ *
            ((64 * (k : ℝ) ^ 2 / 9) * R⁻¹ ^ 2 * (ρ x ^ (k - 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hη_inv_nn
      _ = (64 * (k : ℝ) ^ 2 / 9) * R⁻¹ ^ 2 *
            ((etaCutoff x₀ R k x)⁻¹ * (ρ x ^ (k - 1)) ^ 2) := by ring
      _ = (64 * (k : ℝ) ^ 2 / 9) * R⁻¹ ^ 2 * ρ x ^ (k - 2) := by rw [hdiv]
      _ ≤ C₀ * R⁻¹ ^ 2 * etaCutoff x₀ R k x ^ a := by
          gcongr
  have hbound2 : (fderiv ℝ (∇ (etaCutoff x₀ R k)) x).hilbertSchmidtNorm ≤
      C₀ * R⁻¹ ^ 2 * etaCutoff x₀ R k x ^ a := by
    have hpow_fd : HasFDerivAt (fun y ↦ (-2 * (k : ℝ) * c) * ρ y ^ (k - 1))
        ((-2 * (k : ℝ) * c) •
          ((((k - 1 : ℕ) : ℝ) * ρ x ^ (k - 2)) • ((-2 * c) • innerSL ℝ (x - x₀)))) x := by
      have h1 := ((hasDerivAt_pow (k - 1) (ρ x)).comp_hasFDerivAt x (hρ_fderiv x)).const_mul
        (-2 * (k : ℝ) * c)
      refine h1.congr_fderiv ?_
      rw [show k - 1 - 1 = k - 2 by omega]
    have hsub_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y - x₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
    have hfull := (hpow_fd.smul hsub_fd).congr_fderiv (by rw [add_comm])
    change HasFDerivAt (fun y ↦ ((-2 * (k : ℝ) * c) * ρ y ^ (k - 1)) • (y - x₀)) _ x at hfull
    have hfd_eq : fderiv ℝ (∇ (etaCutoff x₀ R k)) x =
        fderiv ℝ (fun y ↦ ((-2 * (k : ℝ) * c) * ρ y ^ (k - 1)) • (y - x₀)) x :=
      hev_grad.fderiv_eq
    change (fderiv ℝ (∇ (etaCutoff x₀ R k)) x).hilbertSchmidtNorm ≤ _
    rw [hfd_eq, hfull.fderiv]
    have hop : ‖((-2 * (k : ℝ) * c) •
        ((((k - 1 : ℕ) : ℝ) * ρ x ^ (k - 2)) • ((-2 * c) • innerSL ℝ (x - x₀)))).smulRight
          (x - x₀) +
        ((-2 * (k : ℝ) * c) * ρ x ^ (k - 1)) • ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin N))‖ ≤
        (64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 32 * (k : ℝ) / 9) * R⁻¹ ^ 2 * ρ x ^ (k - 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, ContinuousLinearMap.coe_id',
        id_eq, smul_eq_mul]
      have h1 : ‖((-2 * (k : ℝ) * c * (((k - 1 : ℕ) : ℝ) * ρ x ^ (k - 2) *
          (-2 * c * ⟪x - x₀, v⟫_ℝ))) • (x - x₀))‖ ≤
          (64 * (k : ℝ) * ((k : ℝ) - 1) / 9) * R⁻¹ ^ 2 * ρ x ^ (k - 2) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |-2 * (k : ℝ) * c * (((k - 1 : ℕ) : ℝ) * ρ x ^ (k - 2) *
            (-2 * c * ⟪x - x₀, v⟫_ℝ))| =
            4 * (k : ℝ) * ((k : ℝ) - 1) * c ^ 2 * ρ x ^ (k - 2) * |⟪x - x₀, v⟫_ℝ| := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hnn1 : 0 ≤ 4 * (k : ℝ) * ((k : ℝ) - 1) * c ^ 2 * ρ x ^ (k - 2) := by positivity
          calc |-2 * (k : ℝ) * c * (((k - 1) * ρ x ^ (k - 2) * (-2 * c * ⟪x - x₀, v⟫_ℝ)))|
              = |(4 * (k : ℝ) * ((k : ℝ) - 1) * c ^ 2 * ρ x ^ (k - 2)) * ⟪x - x₀, v⟫_ℝ| := by
                congr 1; ring
            _ = (4 * (k : ℝ) * ((k : ℝ) - 1) * c ^ 2 * ρ x ^ (k - 2)) * |⟪x - x₀, v⟫_ℝ| := by
                rw [abs_mul, abs_of_nonneg hnn1]
        rw [habs]
        have hcs : |⟪x - x₀, v⟫_ℝ| ≤ ‖x - x₀‖ * ‖v‖ := abs_real_inner_le_norm _ _
        calc 4 * (k : ℝ) * ((k : ℝ) - 1) * c ^ 2 * ρ x ^ (k - 2) * |⟪x - x₀, v⟫_ℝ| * ‖x - x₀‖
            ≤ 4 * (k : ℝ) * ((k : ℝ) - 1) * c ^ 2 * ρ x ^ (k - 2) * (‖x - x₀‖ * ‖v‖) *
                ‖x - x₀‖ := by gcongr
          _ = 4 * (k : ℝ) * ((k : ℝ) - 1) * c * (c * ‖x - x₀‖ ^ 2) * ρ x ^ (k - 2) * ‖v‖ := by
                ring
          _ ≤ 4 * (k : ℝ) * ((k : ℝ) - 1) * c * 1 * ρ x ^ (k - 2) * ‖v‖ := by
                have hcx1 : c * ‖x - x₀‖ ^ 2 ≤ 1 := by dsimp [ρ] at hρ_pos; linarith
                gcongr
          _ = (64 * (k : ℝ) * ((k : ℝ) - 1) / 9) * R⁻¹ ^ 2 * ρ x ^ (k - 2) * ‖v‖ := by
                rw [hc_R]; ring
      have h2 : ‖((-2 * (k : ℝ) * c * ρ x ^ (k - 1)) • v)‖ ≤
          (32 * (k : ℝ) / 9) * R⁻¹ ^ 2 * ρ x ^ (k - 2) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |-2 * (k : ℝ) * c * ρ x ^ (k - 1)| = 2 * (k : ℝ) * c * ρ x ^ (k - 1) := by
          rw [show -2 * (k : ℝ) * c * ρ x ^ (k - 1) = -(2 * (k : ℝ) * c * ρ x ^ (k - 1)) by ring,
            abs_neg, abs_of_nonneg (by positivity)]
        rw [habs]
        have hρ_pow : ρ x ^ (k - 1) ≤ ρ x ^ (k - 2) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hρ_pos.le _) hρ_le1
        calc 2 * (k : ℝ) * c * ρ x ^ (k - 1) * ‖v‖
            ≤ 2 * (k : ℝ) * c * ρ x ^ (k - 2) * ‖v‖ := by gcongr
          _ = (32 * (k : ℝ) / 9) * R⁻¹ ^ 2 * ρ x ^ (k - 2) * ‖v‖ := by rw [hc_R]; ring
      calc ‖((-2 * (k : ℝ) * c * (((k - 1 : ℕ) : ℝ) * ρ x ^ (k - 2) *
              (-2 * c * ⟪x - x₀, v⟫_ℝ))) • (x - x₀)) +
            ((-2 * (k : ℝ) * c * ρ x ^ (k - 1)) • v)‖
          ≤ ‖((-2 * (k : ℝ) * c * (((k - 1 : ℕ) : ℝ) * ρ x ^ (k - 2) *
              (-2 * c * ⟪x - x₀, v⟫_ℝ))) • (x - x₀))‖ +
            ‖((-2 * (k : ℝ) * c * ρ x ^ (k - 1)) • v)‖ := norm_add_le _ _
        _ ≤ (64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 32 * (k : ℝ) / 9) *
              R⁻¹ ^ 2 * ρ x ^ (k - 2) * ‖v‖ := by
            linarith
    have hC0' : √(N : ℝ) * (64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 32 * (k : ℝ) / 9) ≤ C₀ := by
      have hsqrt0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
      have h1 : √(N : ℝ) * (64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 32 * (k : ℝ) / 9) ≤
          (√(N : ℝ) + 1) * (64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 64 * (k : ℝ) ^ 2 / 9 +
            32 * (k : ℝ) / 9) + 1 := by
        nlinarith [show 0 ≤ 64 * (k : ℝ) * ((k : ℝ) - 1) / 9 by positivity,
          show 0 ≤ 32 * (k : ℝ) / 9 by positivity,
          show 0 ≤ 64 * (k : ℝ) ^ 2 / 9 by positivity]
      exact h1.trans (le_max_right _ _)
    calc ((_ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))).hilbertSchmidtNorm
        ≤ √(N : ℝ) * _ := hilbertSchmidtNorm_le_sqrt_mul_opNorm _
      _ ≤ √(N : ℝ) *
            ((64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 32 * (k : ℝ) / 9) * R⁻¹ ^ 2 *
              ρ x ^ (k - 2)) :=
          mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
      _ = (√(N : ℝ) * (64 * (k : ℝ) * ((k : ℝ) - 1) / 9 + 32 * (k : ℝ) / 9)) *
            R⁻¹ ^ 2 * ρ x ^ (k - 2) := by ring
      _ ≤ C₀ * R⁻¹ ^ 2 * etaCutoff x₀ R k x ^ a := by
          gcongr
  exact ⟨hbound1, hbound2, hbound3⟩

end Cutoff

end Papers.arxiv_2609_13738
