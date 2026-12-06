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

public import Papers.arxiv_2609_13738.DifferentialInequalities

import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2609_13738.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Critical Gradient Estimates and Bounded Liouville Theorem in `G_6` (`arXiv:2609.13738` v1)

This module formalizes Proposition `pro:q=criti`, Corollary `corol-u-bound`, and part (ii) of
Theorem `them:uni-esti` of Liang–Zhang (`arXiv:2609.13738` v1, `CC BY 4.0`), covering the
scale-invariant critical parameter regime `G_6 = {(p, q) | p > 1, q = 2p / (p + 1)}` for
`M ≥ critM0 N p`:

## Main declarations

* `Papers.arxiv_2609_13738.prop_G6_criti_ball`: uniform local gradient estimate
  `‖∇ u x‖ ≤ C(N, p) m R⁻¹` on `closedBall x₀ (R / 2)` for positive weak solutions satisfying
  `u ≤ m` on `ball x₀ (3 * R / 4)`.
* `Papers.arxiv_2609_13738.theorem_uni_esti_ii`: interior gradient estimate
  `‖∇ u x‖ ≤ C(N, p) m dist(x, ∂Ω)⁻¹` for bounded positive weak solutions (`u ≤ m`) on
  proper open domains `Ω ≠ ⊤`.
* `Papers.arxiv_2609_13738.cor_G6_liouville_bounded`: nonexistence of bounded positive weak
  solutions on `ℝ^N` when `M ≥ critM0 N p`.

## Source correspondence

* Compiled TeX (`Sum-LiangZhang.tex`, `arXiv:2609.13738` v1):
  `pro:q=criti` (lines 1267–1377), `corol-u-bound` (lines 1381–1383), and `them:uni-esti` (ii)
  (lines 465–482).

## Formalization notes

* Because `prop_G6_criti_ball` assumes `ball x₀ (3 * R / 4) ⊆ Ω` (without continuity on
  `sphere x₀ (3 * R / 4)`), the proof applies the superlevel maximum principle on
  `closedBall x₀ (2 * R / 3) ⊂ ball x₀ (3 * R / 4)` with cut-off `etaCutoff x₀ (8 * R / 9) 4`,
  which satisfies `(7 / 16)^4 ≤ etaCutoff x₀ (8 * R / 9) 4 x` on `closedBall x₀ (R / 2)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section CutoffAndAux

private lemma etaCutoff_eight_ninths_ge {N : ℕ} {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ closedBall x₀ (R / 2)) :
    (7 / 16 : ℝ) ^ 4 ≤ etaCutoff x₀ (8 * R / 9) 4 x := by
  have hR1 : 0 < 3 * (8 * R / 9) / 4 := by positivity
  have hdist : ‖x - x₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hle : ((3 * (8 * R / 9) / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2 ≤ 9 / 16 := by
    have h1 : (3 * (8 * R / 9) / 4)⁻¹ * ‖x - x₀‖ ≤ 3 / 4 := by
      calc (3 * (8 * R / 9) / 4)⁻¹ * ‖x - x₀‖
          ≤ (3 * (8 * R / 9) / 4)⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 3 / 4 := by field_simp [hR.ne']; norm_num
    have h2 : ((3 * (8 * R / 9) / 4)⁻¹ * ‖x - x₀‖) ^ 2 ≤ (3 / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((3 * (8 * R / 9) / 4)⁻¹) ^ 2 * ‖x - x₀‖ ^ 2 =
        ((3 * (8 * R / 9) / 4)⁻¹ * ‖x - x₀‖) ^ 2 := by ring
    rw [h3]
    exact h2.trans_eq (by norm_num)
  exact pow_le_pow_left₀ (by norm_num) (le_max_of_le_left (by linarith)) 4

private lemma inG6_params {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG6 p q) :
    (0 : ℝ) < N ∧ 1 < p ∧ 1 < q ∧ q < 2 ∧ 0 < q - 1 ∧
      q - 1 = (p - 1) / (p + 1) ∧ q / 2 = p / (p + 1) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  rcases hpq with ⟨hp1, rfl⟩
  have hpp1 : 0 < p + 1 := by linarith
  have hq1 : 1 < 2 * p / (p + 1) := (lt_div_iff₀ hpp1).2 (by linarith)
  have hq2 : 2 * p / (p + 1) < 2 := (div_lt_iff₀ hpp1).2 (by linarith)
  have hqm1 : 2 * p / (p + 1) - 1 = (p - 1) / (p + 1) := by field_simp [hpp1.ne']; ring
  have hq2' : 2 * p / (p + 1) / 2 = p / (p + 1) := by field_simp [hpp1.ne']
  exact ⟨hN_pos, hp1, hq1, hq2, sub_pos.2 hq1, hqm1, hq2'⟩

private lemma critG6_f_derivs {N : ℕ} (hN : 2 ≤ N) {m s u₀ : ℝ}
    (hm : 0 < m) (hu₀ : 0 < u₀) (hu_le : u₀ ≤ m) (hs_ge : 1 ≤ s + 1)
    (hs_le : s + 1 ≤ 2 ^ (((N : ℝ) + 2) / 2)⁻¹) :
    let β := ((N : ℝ) + 2) / 2;
    let f : ℝ → ℝ := fun t ↦ m * (t + 1) ^ β - 2 * m;
    ContDiffAt ℝ 3 f s ∧
      m ≤ deriv f s ∧ deriv f s ≤ ((N : ℝ) + 2) * m ∧ 0 < deriv (deriv f) s ∧
      (N : ℝ) / 4 ≤ deriv (deriv f) s / deriv f s ∧
      deriv (deriv f) s / deriv f s ≤ (N : ℝ) / 2 ∧
      deriv (deriv f) s * u₀ / deriv f s ^ 2 ≤ 1 ∧
      deriv (fun t ↦ deriv (deriv f) t / deriv f t) s +
        (2 / (N : ℝ)) * (deriv (deriv f) s / deriv f s) ^ 2 = 0 := by
  intro β f
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hβ_ge2 : 2 ≤ β := by dsimp [β]; linarith
  have hβ_gt1 : 1 < β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ1_eq : β - 1 = (N : ℝ) / 2 := by dsimp [β]; ring
  have hβ1_pos : 0 < β - 1 := by linarith
  have hs_pos : 0 < s + 1 := lt_of_lt_of_le zero_lt_one hs_ge
  have hnhds : ∀ᶠ t in 𝓝 s, 0 < t + 1 :=
    (isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hs_pos
  have hcd : ContDiffAt ℝ 3 f s := by
    have hpow : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t + 1) ^ β) s :=
      (Real.contDiffAt_rpow_const_of_ne (p := β) hs_pos.ne').comp s
        (contDiff_id.add contDiff_const).contDiffAt
    exact ((contDiffAt_const.mul hpow).sub contDiffAt_const).of_le (by simp)
  have hd1_eq : deriv f =ᶠ[𝓝 s] fun t ↦ m * β * (t + 1) ^ (β - 1) := by
    filter_upwards [hnhds] with t ht
    have h1 : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ β) (β * (t + 1) ^ (β - 1)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasDerivAt_rpow_const (p := β) (Or.inl ht.ne')).comp t
          ((hasDerivAt_id t).add_const (1 : ℝ))
    rw [((h1.const_mul m).sub_const (2 * m)).deriv, mul_assoc]
  have hd1_s : deriv f s = m * β * (s + 1) ^ (β - 1) := hd1_eq.self_of_nhds
  have hd1_ge : m ≤ deriv f s := by
    rw [hd1_s]
    have h1 : m * 1 ≤ m * β := mul_le_mul_of_nonneg_left (by linarith) hm.le
    have h2 : 1 ≤ (s + 1) ^ (β - 1) := Real.one_le_rpow hs_ge hβ1_pos.le
    calc m = m * 1 * 1 := by ring
      _ ≤ (m * β) * (s + 1) ^ (β - 1) := mul_le_mul h1 h2 zero_le_one (by positivity)
  have hd1_le : deriv f s ≤ ((N : ℝ) + 2) * m := by
    rw [hd1_s]
    have hpow_le : (s + 1) ^ (β - 1) ≤ 2 := by
      calc (s + 1) ^ (β - 1) ≤ (2 ^ β⁻¹) ^ (β - 1) :=
            Real.rpow_le_rpow hs_pos.le hs_le hβ1_pos.le
        _ = 2 ^ (β⁻¹ * (β - 1)) := by rw [← Real.rpow_mul zero_le_two]
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by rw [inv_mul_le_iff₀ hβ_pos]; linarith)
        _ = 2 := Real.rpow_one 2
    calc m * β * (s + 1) ^ (β - 1) ≤ m * β * 2 := by gcongr
      _ = ((N : ℝ) + 2) * m := by dsimp [β]; ring
  have hd2_eq : deriv (deriv f) =ᶠ[𝓝 s] fun t ↦ m * β * (β - 1) * (t + 1) ^ (β - 2) := by
    filter_upwards [hd1_eq.eventuallyEq_nhds, hnhds] with t ht_eq ht
    have h1 : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ (β - 1)) ((β - 1) * (t + 1) ^ (β - 2)) t := by
      have h0 : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ (β - 1))
          ((β - 1) * (t + 1) ^ (β - 1 - 1)) t := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl ht.ne')).comp t
            ((hasDerivAt_id t).add_const (1 : ℝ))
      exact h0.congr_deriv (by rw [show β - 1 - 1 = β - 2 by ring])
    rw [ht_eq.deriv_eq, (h1.const_mul (m * β)).deriv]; ring
  have hd2_s : deriv (deriv f) s = m * β * (β - 1) * (s + 1) ^ (β - 2) := hd2_eq.self_of_nhds
  have hd2_pos : 0 < deriv (deriv f) s := by rw [hd2_s]; positivity
  have hratio_eq : (fun t ↦ deriv (deriv f) t / deriv f t) =ᶠ[𝓝 s]
      fun t ↦ ((N : ℝ) / 2) * (t + 1)⁻¹ := by
    filter_upwards [hd1_eq, hd2_eq, hnhds] with t ht1 ht2 ht
    rw [ht1, ht2]
    have hsub : (t + 1) ^ (β - 2) / (t + 1) ^ (β - 1) = (t + 1)⁻¹ := by
      rw [← Real.rpow_sub ht, show β - 2 - (β - 1) = -1 by ring, Real.rpow_neg_one]
    calc m * β * (β - 1) * (t + 1) ^ (β - 2) / (m * β * (t + 1) ^ (β - 1))
        = (β - 1) * ((t + 1) ^ (β - 2) / (t + 1) ^ (β - 1)) := by
          field_simp [hm.ne', hβ_pos.ne']
      _ = ((N : ℝ) / 2) * (t + 1)⁻¹ := by rw [hsub, hβ1_eq]
  have hratio_s : deriv (deriv f) s / deriv f s = ((N : ℝ) / 2) * (s + 1)⁻¹ :=
    hratio_eq.self_of_nhds
  have hs_le2 : s + 1 ≤ 2 := hs_le.trans
    ((Real.rpow_le_rpow_of_exponent_le one_le_two (inv_le_one_of_one_le₀ hβ_gt1.le)).trans_eq
      (Real.rpow_one 2))
  have hratio_ge : (N : ℝ) / 4 ≤ deriv (deriv f) s / deriv f s := by
    rw [hratio_s]
    have hinv_ge : (2 : ℝ)⁻¹ ≤ (s + 1)⁻¹ := (inv_le_inv₀ zero_lt_two hs_pos).2 hs_le2
    calc (N : ℝ) / 4 = ((N : ℝ) / 2) * 2⁻¹ := by ring
      _ ≤ ((N : ℝ) / 2) * (s + 1)⁻¹ := by gcongr
  have hratio_le : deriv (deriv f) s / deriv f s ≤ (N : ℝ) / 2 := by
    rw [hratio_s]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hs_ge)
  have hf''u : deriv (deriv f) s * u₀ / deriv f s ^ 2 ≤ 1 := by
    have hpow_div : (s + 1) ^ (β - 2) / (s + 1) ^ (2 * (β - 1)) = ((s + 1) ^ β)⁻¹ := by
      rw [← Real.rpow_sub hs_pos, show β - 2 - 2 * (β - 1) = -β by ring, Real.rpow_neg hs_pos.le]
    have hpow_sq : ((s + 1) ^ (β - 1)) ^ 2 = (s + 1) ^ (2 * (β - 1)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le]; push_cast; ring_nf
    have hratio2 : deriv (deriv f) s * u₀ / deriv f s ^ 2 =
        ((β - 1) / β) * (u₀ / (m * (s + 1) ^ β)) := by
      rw [hd2_s, hd1_s, mul_pow, mul_pow, hpow_sq]
      calc m * β * (β - 1) * (s + 1) ^ (β - 2) * u₀ /
            (m ^ 2 * β ^ 2 * (s + 1) ^ (2 * (β - 1)))
          = ((β - 1) / β) * (u₀ / m) * ((s + 1) ^ (β - 2) / (s + 1) ^ (2 * (β - 1))) := by
            field_simp [hm.ne', hβ_pos.ne']
        _ = ((β - 1) / β) * (u₀ / (m * (s + 1) ^ β)) := by
            rw [hpow_div]; field_simp [hm.ne']
    have h1 : (β - 1) / β ≤ 1 := (div_le_one hβ_pos).2 (by linarith)
    have h2 : u₀ / (m * (s + 1) ^ β) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hu_le.trans (le_mul_of_one_le_right hm.le (Real.one_le_rpow hs_ge hβ_pos.le))
    rw [hratio2]
    calc ((β - 1) / β) * (u₀ / (m * (s + 1) ^ β)) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hode : deriv (fun t ↦ deriv (deriv f) t / deriv f t) s +
      (2 / (N : ℝ)) * (deriv (deriv f) s / deriv f s) ^ 2 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1)⁻¹) (-((s + 1)⁻¹ ^ 2)) s := by
      simpa only [Function.comp_def, id_eq, mul_one, inv_pow] using
        (hasDerivAt_inv hs_pos.ne').comp s ((hasDerivAt_id s).add_const (1 : ℝ))
    have hderiv_s : deriv (fun t ↦ deriv (deriv f) t / deriv f t) s =
        -((N : ℝ) / 2) * (s + 1)⁻¹ ^ 2 := by
      rw [hratio_eq.deriv_eq, (h1.const_mul ((N : ℝ) / 2)).deriv]; ring
    rw [hderiv_s, hratio_s]
    field_simp [hN_pos.ne']
    ring
  exact ⟨hcd, hd1_ge, hd1_le, hd2_pos, hratio_ge, hratio_le, hf''u, hode⟩

private lemma critG6_v_bounds {N : ℕ} {m β : ℝ} (hm : 0 < m) (hβ : 1 < β)
    {U : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u U) (hu_pos : ∀ y ∈ (U : Set _), 0 < u y)
    (hu_le : ∀ y ∈ (U : Set _), u y ≤ m) :
    let f : ℝ → ℝ := fun s ↦ m * (s + 1) ^ β - 2 * m;
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (2 - u y / m) ^ (β⁻¹) - 1;
    ContDiffOn ℝ 1 v U ∧
      (∀ y ∈ (U : Set _), 1 ≤ v y + 1 ∧ v y + 1 ≤ 2 ^ (β⁻¹) ∧ -f (v y) = u y) ∧
      (∀ y ∈ (U : Set _), ∇ u y = (-deriv f (v y)) • ∇ v y) := by
  intro f v
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have h2u_ge : ∀ y ∈ (U : Set _), 1 ≤ 2 - u y / m := fun y hy ↦ by
    linarith [(div_le_one hm).2 (hu_le y hy)]
  have hv_c1 : ContDiffOn ℝ 1 v U := fun y hy ↦ by
    have h2u_at : ContDiffAt ℝ 1 (fun z ↦ 2 - u z / m) y :=
      contDiffAt_const.sub ((hu_c1.contDiffAt (U.isOpen.mem_nhds hy)).div_const m)
    exact (((Real.contDiffAt_rpow_const_of_ne (p := β⁻¹)
      (by linarith [h2u_ge y hy])).comp y h2u_at).sub contDiffAt_const).contDiffWithinAt
  have hv_vals : ∀ y ∈ (U : Set _), 1 ≤ v y + 1 ∧ v y + 1 ≤ 2 ^ (β⁻¹) ∧ -f (v y) = u y := by
    intro y hy
    have hge1 : 1 ≤ 2 - u y / m := h2u_ge y hy
    have hle2 : 2 - u y / m ≤ 2 := by linarith [div_pos (hu_pos y hy) hm]
    have hpos : 0 < 2 - u y / m := lt_of_lt_of_le zero_lt_one hge1
    have hv1 : v y + 1 = (2 - u y / m) ^ (β⁻¹) := by simp [v]
    refine ⟨?_, ?_, ?_⟩
    · rw [hv1]; exact Real.one_le_rpow hge1 (inv_nonneg.2 hβ_pos.le)
    · rw [hv1]; exact Real.rpow_le_rpow hpos.le hle2 (inv_nonneg.2 hβ_pos.le)
    · simp only [f, hv1, ← Real.rpow_mul hpos.le, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one]
      field_simp [hm.ne']; ring
  have hgrad_rel : ∀ y ∈ (U : Set _), ∇ u y = (-deriv f (v y)) • ∇ v y := by
    intro y hy
    have huv : u =ᶠ[𝓝 y] fun z ↦ -f (v z) := by
      filter_upwards [U.isOpen.mem_nhds hy] with z hz
      exact (hv_vals z hz).2.2.symm
    have h1 : ∇ u y = ∇ (fun z ↦ -f (v z)) y := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u y) =
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun z ↦ -f (v z)) y)
      rw [huv.fderiv_eq]
    have hvy_pos : 0 < v y + 1 := lt_of_lt_of_le zero_lt_one (hv_vals y hy).1
    have hf_diff : DifferentiableAt ℝ (fun s ↦ -f s) (v y) := by
      have hpow : ContDiffAt ℝ 1 (fun s : ℝ ↦ (s + 1) ^ β) (v y) :=
        (Real.contDiffAt_rpow_const_of_ne (p := β) hvy_pos.ne').comp (v y)
          (contDiff_id.add contDiff_const).contDiffAt
      exact ((contDiffAt_const.mul hpow).sub contDiffAt_const).neg.differentiableAt one_ne_zero
    have hfd : HasDerivAt (fun s ↦ -f s) (-deriv f (v y)) (v y) := by
      simpa using hf_diff.hasDerivAt
    have hv_diff : DifferentiableAt ℝ v y :=
      (hv_c1.differentiableOn one_ne_zero).differentiableAt (U.isOpen.mem_nhds hy)
    have h2 := (hfd.comp_hasGradientAt hv_diff.hasGradientAt).gradient
    simpa only [Function.comp_def] using h1.trans h2
  exact ⟨hv_c1, hv_vals, hgrad_rel⟩

private lemma critG6_v_contDiffAt_three {N : ℕ} {m β : ℝ} (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu_c3 : ContDiffAt ℝ 3 u x) (hu_le : u x ≤ m) :
    ContDiffAt ℝ 3 (fun y ↦ (2 - u y / m) ^ (β⁻¹) - 1) x := by
  have h2u_pos : 0 < 2 - u x / m := by linarith [(div_le_one hm).2 hu_le]
  exact ((Real.contDiffAt_rpow_const_of_ne (p := β⁻¹) h2u_pos.ne').comp x
    (contDiffAt_const.sub (hu_c3.div_const m))).sub contDiffAt_const

end CutoffAndAux

section YoungShortcutAndIneq

private lemma critG6_young_absorption {N : ℕ} (hN : 2 ≤ N) {M p q m u₀ w₀ : ℝ}
    (hpq : inG6 p q) (hM : critM0 N p ≤ M) (hm : 0 < m) (hu : 0 < u₀) (hw : 0 < w₀) :
    6 * p * u₀ ^ (p - 1) * w₀ ≤
      (4 * (N : ℝ))⁻¹ *
        (u₀ ^ p / ((((N : ℝ) + 2) / 2) * m) + M * m ^ (q - 1) * w₀ ^ (q / 2)) ^ 2 := by
  obtain ⟨hN_pos, hp1, hq1, _, _, hqm1, hq2⟩ := inG6_params hN hpq
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1
  have hpp1 : 0 < p + 1 := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by linarith
  let r : ℝ := 2 * p / (p + 1)
  let r' : ℝ := 2 * p / (p - 1)
  have hr_conj : r.HolderConjugate r' := (Real.holderConjugate_iff).2
    ⟨by dsimp [r]; rwa [← hpq.2],
     by dsimp [r, r']; field_simp [hp_pos.ne', hpm1.ne', hpp1.ne']; ring⟩
  let s4N : ℝ := (4 * (N : ℝ)) ^ (-((1 : ℝ) / 2))
  let A₀ : ℝ := s4N * (u₀ ^ p / ((((N : ℝ) + 2) / 2) * m))
  let B₀ : ℝ := s4N * (M * m ^ (q - 1) * w₀ ^ (q / 2))
  let B₁ : ℝ := s4N * (critM0 N p * m ^ (q - 1) * w₀ ^ (q / 2))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr'_pos : 0 < r' := by dsimp [r']; positivity
  have hM0_pos : 0 < critM0 N p := critM0_pos hN hp1
  have hM_pos : 0 < M := lt_of_lt_of_le hM0_pos hM
  have hs4N_pos : 0 < s4N := by dsimp [s4N]; positivity
  have hA0_pos : 0 < A₀ := by dsimp [A₀]; positivity
  have hB0_pos : 0 < B₀ := by dsimp [B₀]; positivity
  have hB1_pos : 0 < B₁ := by dsimp [B₁]; positivity
  let a : ℝ := (r * B₀) ^ r⁻¹
  let b : ℝ := (r' * A₀) ^ (r')⁻¹
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (mul_pos hr_pos hB0_pos) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (mul_pos hr'_pos hA0_pos) _
  have hy := Real.young_inequality_of_nonneg (a := a) (b := b) ha_pos.le hb_pos.le hr_conj
  have ha_pow : a ^ r / r = B₀ := by
    dsimp [a]
    rw [← Real.rpow_mul (mul_pos hr_pos hB0_pos).le, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one,
      mul_div_cancel_left₀ _ hr_pos.ne']
  have hb_pow : b ^ r' / r' = A₀ := by
    dsimp [b]
    rw [← Real.rpow_mul (mul_pos hr'_pos hA0_pos).le, inv_mul_cancel₀ hr'_pos.ne', Real.rpow_one,
      mul_div_cancel_left₀ _ hr'_pos.ne']
  rw [ha_pow, hb_pow] at hy
  have hB1_le_B0 : B₁ ≤ B₀ := by dsimp [B₁, B₀]; gcongr
  have ha1_le_a : (r * B₁) ^ r⁻¹ ≤ a :=
    Real.rpow_le_rpow (mul_pos hr_pos hB1_pos).le (by gcongr) (by positivity)
  have hprod_eq : (r * B₁) ^ r⁻¹ * b =
      √(6 * p) * u₀ ^ ((p - 1) / 2) * w₀ ^ ((1 : ℝ) / 2) := by
    refine Real.log_injOn_pos
      (mul_pos (Real.rpow_pos_of_pos (mul_pos hr_pos hB1_pos) _) hb_pos)
      (mul_pos (mul_pos (Real.sqrt_pos.2 (mul_pos (by norm_num) hp_pos))
        (Real.rpow_pos_of_pos hu _)) (Real.rpow_pos_of_pos hw _)) ?_
    have hlog4 : Real.log (4 * (N : ℝ)) = 2 * Real.log 2 + Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) hN_pos.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_pow, Nat.cast_ofNat]
    have hlog6N : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hN_pos.ne'
    have hlog6p : Real.log (6 * p) = Real.log 6 + Real.log p :=
      Real.log_mul (by norm_num) hp_pos.ne'
    have hlogM0 : Real.log (critM0 N p) =
        -((p - 1) / (p + 1)) * Real.log 2 + (p / (p + 1)) * (Real.log 6 + Real.log (N : ℝ)) +
        ((p - 1) / (p + 1)) * Real.log ((N : ℝ) + 2) +
        ((p - 1) / (p + 1)) * Real.log (p - 1) + -(p / (p + 1)) * Real.log p +
        Real.log (p + 1) := by
      have hM0_eq : critM0 N p =
          (2 : ℝ) ^ (-((p - 1) / (p + 1))) * (6 * (N : ℝ)) ^ (p / (p + 1)) *
            ((N : ℝ) + 2) ^ ((p - 1) / (p + 1)) * (p - 1) ^ ((p - 1) / (p + 1)) *
            p ^ (-(p / (p + 1))) * (p + 1) := rfl
      rw [hM0_eq, Real.log_mul (by positivity) hpp1.ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hp_pos _).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hpm1 _).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hN2_pos _).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow zero_lt_two, Real.log_rpow (by positivity), Real.log_rpow hN2_pos,
        Real.log_rpow hpm1, Real.log_rpow hp_pos, hlog6N]
    have hlog_rB1 : Real.log (r * B₁) = Real.log 2 + Real.log p - Real.log (p + 1) +
        (-(1 / 2 : ℝ) * (2 * Real.log 2 + Real.log (N : ℝ)) +
        (Real.log (critM0 N p) + (q - 1) * Real.log m + (q / 2) * Real.log w₀)) := by
      dsimp [r, B₁, s4N]
      rw [Real.log_mul (by positivity) hB1_pos.ne',
        Real.log_div (by positivity) hpp1.ne', Real.log_mul two_ne_zero hp_pos.ne',
        Real.log_mul hs4N_pos.ne' (by positivity),
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hw _).ne',
        Real.log_mul hM0_pos.ne' (Real.rpow_pos_of_pos hm _).ne',
        Real.log_rpow (by positivity), Real.log_rpow hm, Real.log_rpow hw, hlog4]
    have hlog_rA0 : Real.log (r' * A₀) = Real.log 2 + Real.log p - Real.log (p - 1) +
        (-(1 / 2 : ℝ) * (2 * Real.log 2 + Real.log (N : ℝ)) +
        (p * Real.log u₀ - (Real.log ((N : ℝ) + 2) - Real.log 2 + Real.log m))) := by
      dsimp [r', A₀, s4N]
      rw [Real.log_mul (by positivity) hA0_pos.ne',
        Real.log_div (by positivity) hpm1.ne', Real.log_mul two_ne_zero hp_pos.ne',
        Real.log_mul hs4N_pos.ne' (by positivity),
        Real.log_div (Real.rpow_pos_of_pos hu _).ne' (by positivity),
        Real.log_mul (by positivity) hm.ne', Real.log_div hN2_pos.ne' two_ne_zero,
        Real.log_rpow (by positivity), Real.log_rpow hu, hlog4]
    rw [Real.log_mul (by positivity) (by dsimp [b]; positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), hlog_rB1, hlog_rA0, hlogM0, hqm1, hq2,
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hw _).ne',
      Real.log_mul (Real.sqrt_pos.2 (by positivity)).ne' (Real.rpow_pos_of_pos hu _).ne',
      Real.log_sqrt (by positivity), Real.log_rpow hu, Real.log_rpow hw, hlog6p]
    dsimp [r, r']
    field_simp [hp_pos.ne', hpm1.ne', hpp1.ne']
    ring
  have hle_root : √(6 * p) * u₀ ^ ((p - 1) / 2) * w₀ ^ ((1 : ℝ) / 2) ≤ A₀ + B₀ := by
    calc √(6 * p) * u₀ ^ ((p - 1) / 2) * w₀ ^ ((1 : ℝ) / 2)
        = (r * B₁) ^ r⁻¹ * b := hprod_eq.symm
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha1_le_a (by dsimp [b]; positivity)
      _ ≤ A₀ + B₀ := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hle_root 2
  have hlhs_sq : (√(6 * p) * u₀ ^ ((p - 1) / 2) * w₀ ^ ((1 : ℝ) / 2)) ^ 2 =
      6 * p * u₀ ^ (p - 1) * w₀ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (u₀ ^ ((p - 1) / 2)) 2, ← Real.rpow_mul hu.le,
      ← Real.rpow_natCast (w₀ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hw.le]
    push_cast
    rw [show (p - 1) / 2 * 2 = p - 1 by ring, show (1 : ℝ) / 2 * 2 = 1 by ring, Real.rpow_one]
  have hrhs_sq : (A₀ + B₀) ^ 2 =
      (4 * (N : ℝ))⁻¹ *
        (u₀ ^ p / ((((N : ℝ) + 2) / 2) * m) + M * m ^ (q - 1) * w₀ ^ (q / 2)) ^ 2 := by
    have hs4N_sq : s4N ^ 2 = (4 * (N : ℝ))⁻¹ := by
      dsimp [s4N]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      push_cast
      rw [show -((1 : ℝ) / 2) * 2 = (-1 : ℝ) by ring, Real.rpow_neg_one]
    calc (A₀ + B₀) ^ 2 = (s4N * (u₀ ^ p / ((((N : ℝ) + 2) / 2) * m) +
          M * m ^ (q - 1) * w₀ ^ (q / 2))) ^ 2 := by dsimp [A₀, B₀]; ring
      _ = s4N ^ 2 * (u₀ ^ p / ((((N : ℝ) + 2) / 2) * m) +
            M * m ^ (q - 1) * w₀ ^ (q / 2)) ^ 2 := mul_pow _ _ 2
      _ = _ := by rw [hs4N_sq]
  linarith

private lemma critG6_pointwise_ineq {N : ℕ} (hN : 2 ≤ N) {M p q m R₁ : ℝ}
    (hpq : inG6 p q) (hM : critM0 N p ≤ M) (hm : 0 < m) (hR₁ : 0 < R₁)
    {U : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (huU : IsWeakSolutionEq1 N M p q U u) (hu_le : ∀ z ∈ (U : Set _), u z ≤ m)
    (hsub : ball x₀ (3 * R₁ / 4) ⊆ (U : Set _)) (hy : y ∈ ball x₀ (3 * R₁ / 4))
    (hw_pos : 0 < ‖∇ (fun z ↦ (2 - u z / m) ^ (((N : ℝ) + 2) / 2)⁻¹ - 1) y‖ ^ 2) :
    let β := ((N : ℝ) + 2) / 2;
    let f : ℝ → ℝ := fun s ↦ m * (s + 1) ^ β - 2 * m;
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ (2 - u z / m) ^ β⁻¹ - 1;
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ ‖∇ v z‖ ^ 2;
    let η := etaCutoff x₀ R₁ 4;
    ellipticOp (driftVec M q 0 f v) (fun z ↦ w z * η z) y ≤
      -((N : ℝ) / 16) * w y ^ 2 * η y -
      (2 * (q - 1) * ((N : ℝ) / 4)) * M * m ^ (q - 1) * w y ^ ((q + 2) / 2) * η y +
      (N : ℝ) * w y ^ ((3 : ℝ) / 2) * ‖∇ η y‖ +
      4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2 +
      √(N : ℝ) * w y * (fderiv ℝ (∇ η) y).hilbertSchmidtNorm +
      (q * ((N : ℝ) + 2) ^ (q - 1)) * M * m ^ (q - 1) * w y ^ ((q + 1) / 2) * ‖∇ η y‖ := by
  intro β f v w η
  obtain ⟨hN_pos, hp1, hq1, _, hqm1_pos, _, _⟩ := inG6_params hN hpq
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ_gt1 : 1 < β := by dsimp [β]; linarith
  have hyU : y ∈ (U : Set _) := hsub hy
  have hu_pos : 0 < u y := huU.pos y hyU
  have hv_all := critG6_v_bounds hm hβ_gt1 huU.contDiffOn huU.pos hu_le
  have hf_d := critG6_f_derivs hN hm hu_pos (hu_le y hyU)
    (hv_all.2.1 y hyU).1 (hv_all.2.1 y hyU).2.1
  let f' := deriv f (v y)
  let f'' := deriv (deriv f) (v y)
  have hf'_pos : 0 < f' := lt_of_lt_of_le hm hf_d.2.1
  have hgrad_u_nz : ∇ u y ≠ 0 := fun h0 ↦ by
    have hrel := hv_all.2.2 y hyU
    rw [h0, eq_comm, smul_eq_zero] at hrel
    have hrv : ∇ v y = 0 := hrel.resolve_left (neg_ne_zero.2 hf'_pos.ne')
    have hw0 : ‖∇ v y‖ ^ 2 = 0 := by rw [hrv, norm_zero, zero_pow two_ne_zero]
    exact hw_pos.ne' hw0
  have hx_compl : y ∈ (openComplementGradZero u huU.contDiffOn : Set _) := ⟨hyU, hgrad_u_nz⟩
  have hreg := contDiffOn_three_compl_gradZero huU
  have hcompl_open := (openComplementGradZero u huU.contDiffOn).isOpen.mem_nhds hx_compl
  have hu_c3 : ContDiffAt ℝ 3 u y := hreg.1.contDiffAt hcompl_open
  have hv_c3 : ContDiffAt ℝ 3 v y := critG6_v_contDiffAt_three hm hu_c3 (hu_le y hyU)
  have huv_nhds : u =ᶠ[𝓝 y] fun z ↦ -f (v z) := by
    filter_upwards [U.isOpen.mem_nhds hyU] with z hz
    exact (hv_all.2.1 z hz).2.2.symm
  have hpde_nhds : ∀ᶠ z in 𝓝 y, -Δ u z = u z ^ p + M * ‖∇ u z‖ ^ q :=
    eventually_of_mem hcompl_open fun z hz ↦ hreg.2 z hz
  have hη_pos : 0 < η y := etaCutoff_pos_of_mem_ball hR₁ 4 hy
  have hη_c2 : ContDiffAt ℝ 2 η y :=
    ((contDiffOn_etaCutoff hR₁ 4).contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
  have hL := lem_L_wueta huU.M_pos.le le_rfl (α := 0) (γ := 1) (f := f) hu_pos
    hf_d.1 hf'_pos.ne' hv_c3 huv_nhds hpde_nhds hη_c2 hη_pos.le hw_pos
  dsimp only at hL
  rw [show (fun z ↦ u z ^ (0 : ℝ) * w z ^ (1 : ℝ) * η z) = fun z ↦ w z * η z from by
    ext z; rw [Real.rpow_zero, Real.rpow_one, one_mul]] at hL
  simp only [sub_zero, sub_self, Real.rpow_one, Real.rpow_zero, mul_one, zero_div, add_zero,
    neg_zero, zero_sub, zero_mul, zero_add, one_mul] at hL
  have hL_div : ellipticOp (driftVec M q 0 f v) (fun z ↦ w z * η z) y ≤
      (-2 * hessNorm v y ^ 2 * η y - 2 * ⟪∇ w y, ∇ η y⟫_ℝ) +
        (2 * p + 2 * (f'' * u y / f' ^ 2)) * u y ^ (p - 1) * w y * η y +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y -
        2 * M * (q - 1) * |f'| ^ (q - 2) * f'' * w y ^ ((q + 2) / 2) * η y +
        w y * (|q| * M * |f'| ^ (q - 1) * w y ^ ((q - 1) / 2) +
          2 * |f'' / f'| * w y ^ ((1 : ℝ) / 2)) * ‖∇ η y‖ +
        √(N : ℝ) * w y * (fderiv ℝ (∇ η) y).hilbertSchmidtNorm := by
    refine (mul_le_mul_iff_of_pos_left hu_pos).1 (hL.trans_eq ?_)
    dsimp only [w, f', f'']; ring
  have hneg2 := neg_two_hessNorm_sub_two_inner_le (by omega : 0 < N)
    (hv_c3.of_le (by norm_num)) hη_pos
  have hΔv := neg_laplacian_transformed_eq (hf_d.1.of_le (by norm_num)) hf'_pos.ne'
    (hv_c3.of_le (by norm_num)) huv_nhds (hreg.2 y hx_compl)
  rw [(hv_all.2.1 y hyU).2.2, abs_of_pos hf'_pos] at hΔv
  let S₀ : ℝ := u y ^ p / f'
  let D₀ : ℝ := (M / 2) * (f' ^ q / f') * w y ^ (q / 2)
  let T₀ : ℝ := (f'' / f') * w y
  have hΔv_eq : -Δ v y = -(S₀ + 2 * D₀ - T₀) := by dsimp [S₀, D₀, T₀]; linarith
  have hΔv_sq_ge : (S₀ + D₀) ^ 2 - 3 * T₀ ^ 2 - 2 * S₀ * T₀ ≤ (-Δ v y) ^ 2 := by
    rw [hΔv_eq, neg_sq]
    have hid : (S₀ + 2 * D₀ - T₀) ^ 2 =
        (S₀ + D₀) ^ 2 - 3 * T₀ ^ 2 - 2 * S₀ * T₀ +
          (2 * S₀ * D₀ + 2 * D₀ ^ 2 + (D₀ - 2 * T₀) ^ 2) := by ring
    have hnn : 0 ≤ 2 * S₀ * D₀ + 2 * D₀ ^ 2 + (D₀ - 2 * T₀) ^ 2 := by
      have hM_pos : 0 < M := huU.M_pos
      have hS0 : 0 ≤ S₀ := by dsimp [S₀]; positivity
      have hD0 : 0 ≤ D₀ := by dsimp [D₀]; positivity
      have hsq : 0 ≤ (D₀ - 2 * T₀) ^ 2 := sq_nonneg _
      positivity
    linarith
  have hST : S₀ * T₀ = (f'' * u y / f' ^ 2) * u y ^ (p - 1) * w y := by
    have hu_split : u y ^ p = u y * u y ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu_pos, Real.rpow_one]
    dsimp [S₀, T₀]
    rw [hu_split]
    field_simp [hf'_pos.ne']
  have hlap_bound : -(N : ℝ)⁻¹ * (-Δ v y) ^ 2 * η y ≤
      -(N : ℝ)⁻¹ * (S₀ + D₀) ^ 2 * η y + (3 / (N : ℝ)) * (f'' / f') ^ 2 * w y ^ 2 * η y +
        (2 / (N : ℝ)) * (f'' * u y / f' ^ 2) * u y ^ (p - 1) * w y * η y := by
    have hmul := mul_le_mul_of_nonneg_left hΔv_sq_ge (by positivity : 0 ≤ (N : ℝ)⁻¹ * η y)
    have hT0_sq : T₀ ^ 2 = (f'' / f') ^ 2 * w y ^ 2 := by dsimp [T₀]; ring
    rw [mul_assoc 2 S₀ T₀, hST, hT0_sq] at hmul
    have hneg_hmul := neg_le_neg hmul
    calc -(N : ℝ)⁻¹ * (-Δ v y) ^ 2 * η y
        = -((N : ℝ)⁻¹ * η y * (-Δ v y) ^ 2) := by ring
      _ ≤ -((N : ℝ)⁻¹ * η y * ((S₀ + D₀) ^ 2 - 3 * ((f'' / f') ^ 2 * w y ^ 2) -
            2 * ((f'' * u y / f' ^ 2) * u y ^ (p - 1) * w y))) := hneg_hmul
      _ = _ := by ring
  have hode_term : (3 / (N : ℝ)) * (f'' / f') ^ 2 * w y ^ 2 * η y +
      2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y =
      -(N : ℝ)⁻¹ * (f'' / f') ^ 2 * w y ^ 2 * η y := by
    have hode := hf_d.2.2.2.2.2.2.2
    change deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) +
      2 / (N : ℝ) * (f'' / f') ^ 2 = 0 at hode
    calc (3 / (N : ℝ)) * (f'' / f') ^ 2 * w y ^ 2 * η y +
          2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y
        = (2 * (deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) +
            2 / (N : ℝ) * (f'' / f') ^ 2) - (N : ℝ)⁻¹ * (f'' / f') ^ 2) *
            w y ^ 2 * η y := by field_simp [hN_pos.ne']; ring
      _ = -(N : ℝ)⁻¹ * (f'' / f') ^ 2 * w y ^ 2 * η y := by rw [hode]; ring
  have hf''f'_sq : -(N : ℝ)⁻¹ * (f'' / f') ^ 2 * w y ^ 2 * η y ≤
      -((N : ℝ) / 16) * w y ^ 2 * η y := by
    have hge := hf_d.2.2.2.2.1
    change (N : ℝ) / 4 ≤ f'' / f' at hge
    have hsq : ((N : ℝ) / 4) ^ 2 ≤ (f'' / f') ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (N : ℝ)⁻¹ * w y ^ 2 * η y)
    have hid : (N : ℝ)⁻¹ * w y ^ 2 * η y * ((N : ℝ) / 4) ^ 2 = ((N : ℝ) / 16) * w y ^ 2 * η y := by
      field_simp [hN_pos.ne']; ring
    calc -(N : ℝ)⁻¹ * (f'' / f') ^ 2 * w y ^ 2 * η y
        = -((N : ℝ)⁻¹ * w y ^ 2 * η y * (f'' / f') ^ 2) := by ring
      _ ≤ -((N : ℝ)⁻¹ * w y ^ 2 * η y * ((N : ℝ) / 4) ^ 2) := neg_le_neg hmul
      _ = -((N : ℝ) / 16) * w y ^ 2 * η y := by rw [hid]; ring
  have hup_coeff : (2 * p + 2 * (f'' * u y / f' ^ 2) +
      (2 / (N : ℝ)) * (f'' * u y / f' ^ 2)) * u y ^ (p - 1) * w y * η y ≤
      6 * p * u y ^ (p - 1) * w y * η y := by
    have hf''u : f'' * u y / f' ^ 2 ≤ 1 := hf_d.2.2.2.2.2.2.1
    have hNinv : (N : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact (inv_le_inv₀ hN_pos zero_lt_two).2 hN2
    have hN1 : 2 + 2 / (N : ℝ) ≤ 3 := by rw [div_eq_mul_inv]; linarith
    have hnn_f : 0 ≤ f'' * u y / f' ^ 2 := by have := hf_d.2.2.2.1; positivity
    have hprod_le : (2 + 2 / (N : ℝ)) * (f'' * u y / f' ^ 2) ≤ 3 :=
      (mul_le_mul hN1 hf''u hnn_f (by norm_num)).trans_eq (mul_one 3)
    have hcoeff : 2 * p + (2 + 2 / (N : ℝ)) * (f'' * u y / f' ^ 2) ≤ 6 * p := by linarith
    calc (2 * p + 2 * (f'' * u y / f' ^ 2) + (2 / (N : ℝ)) * (f'' * u y / f' ^ 2)) *
          u y ^ (p - 1) * w y * η y
        = (2 * p + (2 + 2 / (N : ℝ)) * (f'' * u y / f' ^ 2)) *
            (u y ^ (p - 1) * w y * η y) := by ring
      _ ≤ 6 * p * (u y ^ (p - 1) * w y * η y) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 6 * p * u y ^ (p - 1) * w y * η y := by ring
  have hSD_lower : (1 / 2 : ℝ) * (u y ^ p / (β * m) + M * m ^ (q - 1) * w y ^ (q / 2)) ≤
      S₀ + D₀ := by
    have hS0 : (1 / 2 : ℝ) * (u y ^ p / (β * m)) ≤ S₀ := by
      dsimp [S₀]
      have hf'_le : f' ≤ 2 * (β * m) := by
        have := hf_d.2.2.1; dsimp [β] at *; linarith
      rw [show (1 / 2 : ℝ) * (u y ^ p / (β * m)) = u y ^ p / (2 * (β * m)) by field_simp]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hf'_pos hf'_le
    have hD0 : (1 / 2 : ℝ) * (M * m ^ (q - 1) * w y ^ (q / 2)) ≤ D₀ := by
      dsimp [D₀]
      have hf'q : m ^ (q - 1) ≤ f' ^ q / f' := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one f', ← Real.rpow_add hf'_pos, sub_eq_add_neg]
        exact Real.rpow_le_rpow hm.le hf_d.2.1 hqm1_pos.le
      have hM_pos : 0 < M := huU.M_pos
      calc (1 / 2 : ℝ) * (M * m ^ (q - 1) * w y ^ (q / 2))
          = (M / 2) * m ^ (q - 1) * w y ^ (q / 2) := by ring
        _ ≤ (M / 2) * (f' ^ q / f') * w y ^ (q / 2) := by gcongr
    rw [mul_add]
    exact add_le_add hS0 hD0
  have hSD_sq : -(N : ℝ)⁻¹ * (S₀ + D₀) ^ 2 * η y ≤
      -(4 * (N : ℝ))⁻¹ * (u y ^ p / (β * m) + M * m ^ (q - 1) * w y ^ (q / 2)) ^ 2 * η y := by
    have hM_pos : 0 < M := huU.M_pos
    have hsq := pow_le_pow_left₀ (by positivity) hSD_lower 2
    rw [mul_pow, show ((1 / 2 : ℝ)) ^ 2 = (1 / 4 : ℝ) by norm_num] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (N : ℝ)⁻¹ * η y)
    have hid : (N : ℝ)⁻¹ * η y * ((1 / 4 : ℝ) * (u y ^ p / (β * m) +
          M * m ^ (q - 1) * w y ^ (q / 2)) ^ 2) =
        (4 * (N : ℝ))⁻¹ * (u y ^ p / (β * m) + M * m ^ (q - 1) * w y ^ (q / 2)) ^ 2 * η y := by
      field_simp [hN_pos.ne']
    linarith
  have hyoung := mul_le_mul_of_nonneg_right
    (critG6_young_absorption hN hpq hM hm hu_pos hw_pos) hη_pos.le
  have hq_good : -(2 * M * (q - 1) * |f'| ^ (q - 2) * f'' * w y ^ ((q + 2) / 2) * η y) ≤
      -(2 * (q - 1) * ((N : ℝ) / 4)) * M * m ^ (q - 1) * w y ^ ((q + 2) / 2) * η y := by
    have hprod_ge : ((N : ℝ) / 4) * m ^ (q - 1) ≤ |f'| ^ (q - 2) * f'' := by
      rw [abs_of_pos hf'_pos]
      have h1 : f' ^ (q - 2) * f'' = f' ^ (q - 1) * (f'' / f') := by
        conv_lhs => rw [show f'' = f' * (f'' / f') from (mul_div_cancel₀ _ hf'_pos.ne').symm]
        rw [← mul_assoc, show f' ^ (q - 2) * f' = f' ^ (q - 1) by
          conv_rhs => rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hf'_pos,
            Real.rpow_one]]
      rw [h1, mul_comm ((N : ℝ) / 4) _]
      exact mul_le_mul (Real.rpow_le_rpow hm.le hf_d.2.1 hqm1_pos.le) hf_d.2.2.2.2.1
        (by positivity) (by positivity)
    have hM_pos : 0 < M := huU.M_pos
    have hmul := mul_le_mul_of_nonneg_left hprod_ge
      (by positivity : 0 ≤ 2 * M * (q - 1) * w y ^ ((q + 2) / 2) * η y)
    linarith
  have hgrad_cut : w y * (|q| * M * |f'| ^ (q - 1) * w y ^ ((q - 1) / 2) +
        2 * |f'' / f'| * w y ^ ((1 : ℝ) / 2)) * ‖∇ η y‖ ≤
      (q * ((N : ℝ) + 2) ^ (q - 1)) * M * m ^ (q - 1) * w y ^ ((q + 1) / 2) * ‖∇ η y‖ +
        (N : ℝ) * w y ^ ((3 : ℝ) / 2) * ‖∇ η y‖ := by
    have hq_abs : |q| = q := abs_of_pos (lt_trans zero_lt_one hq1)
    have hf'_abs : |f'| = f' := abs_of_pos hf'_pos
    have hratio_abs : |f'' / f'| = f'' / f' :=
      abs_of_pos (div_pos hf_d.2.2.2.1 hf'_pos)
    have hf'_pow : f' ^ (q - 1) ≤ ((N : ℝ) + 2) ^ (q - 1) * m ^ (q - 1) := by
      calc f' ^ (q - 1) ≤ (((N : ℝ) + 2) * m) ^ (q - 1) :=
            Real.rpow_le_rpow hf'_pos.le hf_d.2.2.1 hqm1_pos.le
        _ = ((N : ℝ) + 2) ^ (q - 1) * m ^ (q - 1) := Real.mul_rpow (by positivity) hm.le
    have hw_q : w y * w y ^ ((q - 1) / 2) = w y ^ ((q + 1) / 2) := by
      rw [show (q + 1) / 2 = 1 + (q - 1) / 2 by ring, Real.rpow_add hw_pos, Real.rpow_one]
    have hw_3 : w y * w y ^ ((1 : ℝ) / 2) = w y ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hw_pos, Real.rpow_one]
    have h1 : w y * (|q| * M * |f'| ^ (q - 1) * w y ^ ((q - 1) / 2)) * ‖∇ η y‖ ≤
        (q * ((N : ℝ) + 2) ^ (q - 1)) * M * m ^ (q - 1) * w y ^ ((q + 1) / 2) * ‖∇ η y‖ := by
      rw [hq_abs, hf'_abs,
        show w y * (q * M * f' ^ (q - 1) * w y ^ ((q - 1) / 2)) * ‖∇ η y‖ =
          q * M * f' ^ (q - 1) * (w y * w y ^ ((q - 1) / 2)) * ‖∇ η y‖ by ring,
        hw_q]
      have hM_pos : 0 < M := huU.M_pos
      have hmul := mul_le_mul_of_nonneg_left hf'_pow
        (by positivity : 0 ≤ q * M * w y ^ ((q + 1) / 2) * ‖∇ η y‖)
      linarith
    have h2 : w y * (2 * |f'' / f'| * w y ^ ((1 : ℝ) / 2)) * ‖∇ η y‖ ≤
        (N : ℝ) * w y ^ ((3 : ℝ) / 2) * ‖∇ η y‖ := by
      rw [hratio_abs,
        show w y * (2 * (f'' / f') * w y ^ ((1 : ℝ) / 2)) * ‖∇ η y‖ =
          2 * (f'' / f') * (w y * w y ^ ((1 : ℝ) / 2)) * ‖∇ η y‖ by ring,
        hw_3]
      have h2r : 2 * (f'' / f') ≤ (N : ℝ) := by linarith [hf_d.2.2.2.2.2.1]
      gcongr
    have hsplit : w y * (|q| * M * |f'| ^ (q - 1) * w y ^ ((q - 1) / 2) +
          2 * |f'' / f'| * w y ^ ((1 : ℝ) / 2)) * ‖∇ η y‖ =
        w y * (|q| * M * |f'| ^ (q - 1) * w y ^ ((q - 1) / 2)) * ‖∇ η y‖ +
          w y * (2 * |f'' / f'| * w y ^ ((1 : ℝ) / 2)) * ‖∇ η y‖ := by ring
    exact hsplit ▸ add_le_add h1 h2
  have hyoung_sum : 6 * p * u y ^ (p - 1) * w y * η y -
      (4 * (N : ℝ))⁻¹ * (u y ^ p / (β * m) + M * m ^ (q - 1) * w y ^ (q / 2)) ^ 2 * η y ≤ 0 := by
    dsimp [β]
    linarith [hyoung]
  have hcomb1 : (-2 * hessNorm v y ^ 2 * η y - 2 * ⟪∇ w y, ∇ η y⟫_ℝ) +
        (2 * p + 2 * (f'' * u y / f' ^ 2)) * u y ^ (p - 1) * w y * η y +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y ≤
      -((N : ℝ) / 16) * w y ^ 2 * η y + 4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2 := by
    calc (-2 * hessNorm v y ^ 2 * η y - 2 * ⟪∇ w y, ∇ η y⟫_ℝ) +
          (2 * p + 2 * (f'' * u y / f' ^ 2)) * u y ^ (p - 1) * w y * η y +
          2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y
        ≤ (-(N : ℝ)⁻¹ * (-Δ v y) ^ 2 * η y + 4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2) +
            (2 * p + 2 * (f'' * u y / f' ^ 2)) * u y ^ (p - 1) * w y * η y +
            2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y := by
          exact add_le_add (add_le_add hneg2 le_rfl) le_rfl
      _ ≤ (-(N : ℝ)⁻¹ * (S₀ + D₀) ^ 2 * η y + (3 / (N : ℝ)) * (f'' / f') ^ 2 * w y ^ 2 * η y +
            (2 / (N : ℝ)) * (f'' * u y / f' ^ 2) * u y ^ (p - 1) * w y * η y) +
            4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2 +
            (2 * p + 2 * (f'' * u y / f' ^ 2)) * u y ^ (p - 1) * w y * η y +
            2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y := by
          exact add_le_add (add_le_add (add_le_add hlap_bound le_rfl) le_rfl) le_rfl
      _ = (-(N : ℝ)⁻¹ * (S₀ + D₀) ^ 2 * η y +
            (2 * p + 2 * (f'' * u y / f' ^ 2) +
              (2 / (N : ℝ)) * (f'' * u y / f' ^ 2)) * u y ^ (p - 1) * w y * η y) +
            ((3 / (N : ℝ)) * (f'' / f') ^ 2 * w y ^ 2 * η y +
              2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y) +
            4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2 := by ring
      _ ≤ (-(4 * (N : ℝ))⁻¹ * (u y ^ p / (β * m) + M * m ^ (q - 1) * w y ^ (q / 2)) ^ 2 * η y +
            6 * p * u y ^ (p - 1) * w y * η y) +
            (-(N : ℝ)⁻¹ * (f'' / f') ^ 2 * w y ^ 2 * η y) +
            4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2 := by
          rw [hode_term]
          exact add_le_add (add_le_add (add_le_add hSD_sq hup_coeff) le_rfl) le_rfl
      _ ≤ 0 + (-((N : ℝ) / 16) * w y ^ 2 * η y) + 4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2 := by
          exact add_le_add (add_le_add (by linarith [hyoung_sum]) hf''f'_sq) le_rfl
      _ = -((N : ℝ) / 16) * w y ^ 2 * η y + 4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2 := by
          rw [zero_add]
  calc ellipticOp (driftVec M q 0 f v) (fun z ↦ w z * η z) y
      ≤ ((-2 * hessNorm v y ^ 2 * η y - 2 * ⟪∇ w y, ∇ η y⟫_ℝ) +
          (2 * p + 2 * (f'' * u y / f' ^ 2)) * u y ^ (p - 1) * w y * η y +
          2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v y) * w y ^ 2 * η y) +
          -(2 * M * (q - 1) * |f'| ^ (q - 2) * f'' * w y ^ ((q + 2) / 2) * η y) +
          w y * (|q| * M * |f'| ^ (q - 1) * w y ^ ((q - 1) / 2) +
            2 * |f'' / f'| * w y ^ ((1 : ℝ) / 2)) * ‖∇ η y‖ +
          √(N : ℝ) * w y * (fderiv ℝ (∇ η) y).hilbertSchmidtNorm := by
        exact hL_div.trans_eq (by ring)
    _ ≤ (-((N : ℝ) / 16) * w y ^ 2 * η y + 4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2) +
          -(2 * (q - 1) * ((N : ℝ) / 4)) * M * m ^ (q - 1) * w y ^ ((q + 2) / 2) * η y +
          ((q * ((N : ℝ) + 2) ^ (q - 1)) * M * m ^ (q - 1) * w y ^ ((q + 1) / 2) * ‖∇ η y‖ +
            (N : ℝ) * w y ^ ((3 : ℝ) / 2) * ‖∇ η y‖) +
          √(N : ℝ) * w y * (fderiv ℝ (∇ η) y).hilbertSchmidtNorm := by
        exact add_le_add (add_le_add (add_le_add hcomb1 hq_good) hgrad_cut) le_rfl
    _ = _ := by ring

private lemma critG6_superlevel_neg {C₁ C₂ C₃ C₄ C_η R₁ M m q w₀ η₀ gη d2η qη N_rt : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hC_η : 0 < C_η)
    (hR₁ : 0 < R₁) (hM : 0 < M) (hm : 0 < m) (hw₀ : 0 < w₀) (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1)
    (hN_rt : 0 < N_rt)
    (hb1 : gη ≤ C_η * R₁⁻¹ * η₀ ^ ((1 : ℝ) / 2))
    (hb2 : d2η ≤ C_η * R₁⁻¹ ^ 2 * η₀ ^ ((1 : ℝ) / 2))
    (hb3 : qη ≤ C_η * R₁⁻¹ ^ 2 * η₀ ^ ((1 : ℝ) / 2))
    (hz_gt : max ((4 * C₃ * C_η / C₂) ^ 2)
        (max (16 * C_η / C₂) (max (4 * N_rt * C_η / C₂) ((C₄ * C_η / C₁) ^ 2))) *
        R₁⁻¹ ^ 2 < w₀ * η₀) :
    -C₂ * w₀ ^ 2 * η₀ - C₁ * M * m ^ (q - 1) * w₀ ^ ((q + 2) / 2) * η₀ +
      C₃ * w₀ ^ ((3 : ℝ) / 2) * gη + 4 * w₀ * qη + N_rt * w₀ * d2η +
      C₄ * M * m ^ (q - 1) * w₀ ^ ((q + 1) / 2) * gη < 0 := by
  have h1 : (4 * C₃ * C_η / C₂) ^ 2 * R₁⁻¹ ^ 2 < w₀ * η₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hz_gt
  have h2 : (16 * C_η / C₂) * R₁⁻¹ ^ 2 < w₀ * η₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)) hz_gt
  have h3 : (4 * N_rt * C_η / C₂) * R₁⁻¹ ^ 2 < w₀ * η₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity))
      hz_gt
  have h4 : (C₄ * C_η / C₁) ^ 2 * R₁⁻¹ ^ 2 < w₀ * η₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity))
      hz_gt
  have hη_half_le : η₀ ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hη₀.le hη₁ (by norm_num)
  have hqη_lt : 4 * w₀ * qη < (C₂ / 4) * w₀ ^ 2 * η₀ := by
    have hbd : qη ≤ C_η * R₁⁻¹ ^ 2 :=
      hb3.trans (mul_le_of_le_one_right (by positivity) hη_half_le)
    have hmul : 4 * C_η * R₁⁻¹ ^ 2 < (C₂ / 4) * (w₀ * η₀) := by
      have := mul_lt_mul_of_pos_left h2 (by positivity : 0 < C₂ / 4)
      rwa [show C₂ / 4 * (16 * C_η / C₂ * R₁⁻¹ ^ 2) = 4 * C_η * R₁⁻¹ ^ 2 by
        field_simp [hC₂.ne']; ring] at this
    calc 4 * w₀ * qη ≤ 4 * w₀ * (C_η * R₁⁻¹ ^ 2) := by gcongr
      _ = w₀ * (4 * C_η * R₁⁻¹ ^ 2) := by ring
      _ < w₀ * ((C₂ / 4) * (w₀ * η₀)) := mul_lt_mul_of_pos_left hmul hw₀
      _ = (C₂ / 4) * w₀ ^ 2 * η₀ := by ring
  have hd2η_lt : N_rt * w₀ * d2η < (C₂ / 4) * w₀ ^ 2 * η₀ := by
    have hbd : d2η ≤ C_η * R₁⁻¹ ^ 2 :=
      hb2.trans (mul_le_of_le_one_right (by positivity) hη_half_le)
    have hmul : N_rt * C_η * R₁⁻¹ ^ 2 < (C₂ / 4) * (w₀ * η₀) := by
      have := mul_lt_mul_of_pos_left h3 (by positivity : 0 < C₂ / 4)
      rwa [show C₂ / 4 * (4 * N_rt * C_η / C₂ * R₁⁻¹ ^ 2) = N_rt * C_η * R₁⁻¹ ^ 2 by
        field_simp [hC₂.ne']] at this
    calc N_rt * w₀ * d2η ≤ N_rt * w₀ * (C_η * R₁⁻¹ ^ 2) := by gcongr
      _ = w₀ * (N_rt * C_η * R₁⁻¹ ^ 2) := by ring
      _ < w₀ * ((C₂ / 4) * (w₀ * η₀)) := mul_lt_mul_of_pos_left hmul hw₀
      _ = (C₂ / 4) * w₀ ^ 2 * η₀ := by ring
  have hw_half : (w₀ ^ ((1 : ℝ) / 2)) ^ 2 = w₀ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw₀.le]; push_cast
    rw [show (1 : ℝ) / 2 * 2 = 1 by norm_num, Real.rpow_one]
  have hη_half : (η₀ ^ ((1 : ℝ) / 2)) ^ 2 = η₀ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hη₀.le]; push_cast
    rw [show (1 : ℝ) / 2 * 2 = 1 by norm_num, Real.rpow_one]
  have hsq_rhs : (w₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2)) ^ 2 = w₀ * η₀ := by
    rw [mul_pow, hw_half, hη_half]
  have hgη1_lt : C₃ * w₀ ^ ((3 : ℝ) / 2) * gη < (C₂ / 4) * w₀ ^ 2 * η₀ := by
    have hrt : (4 * C₃ * C_η / C₂) * R₁⁻¹ < w₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, hsq_rhs]
      exact h1
    have hw_3 : w₀ ^ ((3 : ℝ) / 2) * w₀ ^ ((1 : ℝ) / 2) = w₀ ^ 2 := by
      rw [← Real.rpow_add hw₀, show (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hη_1 : η₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2) = η₀ := by
      rw [← Real.rpow_add hη₀, add_halves, Real.rpow_one]
    have hmul := mul_lt_mul_of_pos_left hrt
      (by positivity : 0 < (C₂ / 4) * w₀ ^ ((3 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2))
    rw [show (C₂ / 4) * w₀ ^ ((3 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2) *
        ((4 * C₃ * C_η / C₂) * R₁⁻¹) =
        C₃ * w₀ ^ ((3 : ℝ) / 2) * (C_η * R₁⁻¹ * η₀ ^ ((1 : ℝ) / 2)) by
      field_simp [hC₂.ne'],
      show (C₂ / 4) * w₀ ^ ((3 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2) *
        (w₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2)) =
        (C₂ / 4) * (w₀ ^ ((3 : ℝ) / 2) * w₀ ^ ((1 : ℝ) / 2)) *
          (η₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2)) by ring,
      hw_3, hη_1] at hmul
    exact (by gcongr : C₃ * w₀ ^ ((3 : ℝ) / 2) * gη ≤
      C₃ * w₀ ^ ((3 : ℝ) / 2) * (C_η * R₁⁻¹ * η₀ ^ ((1 : ℝ) / 2))).trans_lt hmul
  have hgη2_lt : C₄ * M * m ^ (q - 1) * w₀ ^ ((q + 1) / 2) * gη <
      C₁ * M * m ^ (q - 1) * w₀ ^ ((q + 2) / 2) * η₀ := by
    have hrt : (C₄ * C_η / C₁) * R₁⁻¹ < w₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, hsq_rhs]
      exact h4
    have hw_q : w₀ ^ ((q + 1) / 2) * w₀ ^ ((1 : ℝ) / 2) = w₀ ^ ((q + 2) / 2) := by
      rw [← Real.rpow_add hw₀]; congr 1; ring
    have hη_1 : η₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2) = η₀ := by
      rw [← Real.rpow_add hη₀, add_halves, Real.rpow_one]
    have hmul := mul_lt_mul_of_pos_left hrt
      (by positivity : 0 < C₁ * M * m ^ (q - 1) * w₀ ^ ((q + 1) / 2) * η₀ ^ ((1 : ℝ) / 2))
    rw [show C₁ * M * m ^ (q - 1) * w₀ ^ ((q + 1) / 2) * η₀ ^ ((1 : ℝ) / 2) *
        ((C₄ * C_η / C₁) * R₁⁻¹) =
        C₄ * M * m ^ (q - 1) * w₀ ^ ((q + 1) / 2) * (C_η * R₁⁻¹ * η₀ ^ ((1 : ℝ) / 2)) by
      field_simp [hC₁.ne'],
      show C₁ * M * m ^ (q - 1) * w₀ ^ ((q + 1) / 2) * η₀ ^ ((1 : ℝ) / 2) *
        (w₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2)) =
        C₁ * M * m ^ (q - 1) * (w₀ ^ ((q + 1) / 2) * w₀ ^ ((1 : ℝ) / 2)) *
          (η₀ ^ ((1 : ℝ) / 2) * η₀ ^ ((1 : ℝ) / 2)) by ring,
      hw_q, hη_1] at hmul
    exact (by gcongr : C₄ * M * m ^ (q - 1) * w₀ ^ ((q + 1) / 2) * gη ≤
      C₄ * M * m ^ (q - 1) * w₀ ^ ((q + 1) / 2) *
        (C_η * R₁⁻¹ * η₀ ^ ((1 : ℝ) / 2))).trans_lt hmul
  have hpos_C2 : 0 < (C₂ / 4) * w₀ ^ 2 * η₀ := by positivity
  linarith

end YoungShortcutAndIneq

section MainTheorems

/-- **Proposition `pro:q=criti`** (TeX lines 1267–1377): for `(p, q) ∈ G_6` (`p > 1`,
`q = 2p / (p + 1)`), there exists `C = C(N, p) > 0` (independent of `M`, `m`, `Ω`, `u`, `x₀`,
and `R`) such that whenever `M ≥ critM0 N p`, `m > 0`, `R > 0`, `ball x₀ (3 * R / 4) ⊆ Ω`,
and `u` is a positive weak solution of `-Δu = u^p + M |∇u|^q` on `Ω` with `u ≤ m` on
`ball x₀ (3 * R / 4)`, we have `‖∇ u x‖ ≤ C * m * R⁻¹` for all `x ∈ closedBall x₀ (R / 2)`. -/
theorem prop_G6_criti_ball {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG6 p q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M m R : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)},
        critM0 N p ≤ M → 0 < m → 0 < R →
        ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
        IsWeakSolutionEq1 N M p q Ω u →
        (∀ x ∈ ball x₀ (3 * R / 4), u x ≤ m) →
        ∀ x ∈ closedBall x₀ (R / 2), ‖∇ u x‖ ≤ C * m * R⁻¹ := by
  obtain ⟨hN_pos, _, hq1, _, hqm1_pos, _, _⟩ := inG6_params hN hpq
  obtain ⟨C_η, hC_η, hη_bounds⟩ :=
    etaCutoff_bounds (N := N) (a := (1 : ℝ) / 2) (k := 4) (by norm_num) (by norm_num)
  let C₁ : ℝ := 2 * (q - 1) * ((N : ℝ) / 4)
  let C₂ : ℝ := (N : ℝ) / 16
  let C₃ : ℝ := (N : ℝ)
  let C₄ : ℝ := q * ((N : ℝ) + 2) ^ (q - 1)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 < C₃ := by dsimp [C₃]; positivity
  have hC₄ : 0 < C₄ := by dsimp [C₄]; positivity
  have hN_rt : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN_pos
  let B : ℝ := max ((4 * C₃ * C_η / C₂) ^ 2)
    (max (16 * C_η / C₂) (max (4 * √(N : ℝ) * C_η / C₂) ((C₄ * C_η / C₁) ^ 2)))
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_right _ _))
  let C_est : ℝ := ((N : ℝ) + 2) * (16 / 7) ^ 2 * (9 / 8) * √B
  have hC_est_pos : 0 < C_est := by
    have : 0 < √B := Real.sqrt_pos.2 hB_pos
    dsimp [C_est]; positivity
  refine ⟨C_est, hC_est_pos, fun {M m R Ω u x₀} hM hm hR hsub hu hu_le x hx ↦ ?_⟩
  let R₁ : ℝ := 8 * R / 9
  have hR₁ : 0 < R₁ := by dsimp [R₁]; positivity
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ (3 * R / 4), isOpen_ball⟩
  have huU : IsWeakSolutionEq1 N M p q U u := hu.mono hsub
  have hcb_sub_U : closedBall x₀ (3 * R₁ / 4) ⊆ (U : Set _) :=
    closedBall_subset_ball (by dsimp [R₁]; linarith)
  have hball_sub_U : ball x₀ (3 * R₁ / 4) ⊆ (U : Set _) := ball_subset_closedBall.trans hcb_sub_U
  let β : ℝ := ((N : ℝ) + 2) / 2
  have hβ_gt1 : 1 < β := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [β]; linarith
  let f : ℝ → ℝ := fun s ↦ m * (s + 1) ^ β - 2 * m
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (2 - u y / m) ^ β⁻¹ - 1
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
  let η := etaCutoff x₀ R₁ 4
  let z : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ w y * η y
  let A : ℝ := B * R₁⁻¹ ^ 2
  have hA_pos : 0 < A := by positivity
  have hv_all := critG6_v_bounds hm hβ_gt1 huU.contDiffOn huU.pos hu_le
  have hz_cont : ContinuousOn z (closedBall x₀ (3 * R₁ / 4)) := by
    have hgrad_v_cont : ContinuousOn (∇ v) U :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
        (hv_all.1.continuousOn_fderiv_of_isOpen U.isOpen le_rfl)
    exact ((hgrad_v_cont.norm.pow 2).mono hcb_sub_U).mul
      (continuous_etaCutoff x₀ R₁ 4).continuousOn
  have hz_bdry : ∀ y ∈ sphere x₀ (3 * R₁ / 4), z y ≤ A := fun y hy ↦ by
    have hη0 : η y = 0 := etaCutoff_eq_zero_of_le_dist hR₁ (by norm_num : 1 ≤ 4)
      (by rw [mem_sphere.1 hy])
    simp [z, hη0, hA_pos.le]
  have hz_c2 : ∀ y ∈ ball x₀ (3 * R₁ / 4), A < z y → ContDiffAt ℝ 2 z y := fun y hy hzy ↦ by
    have hyU : y ∈ (U : Set _) := hball_sub_U hy
    have hη_pos : 0 < η y := etaCutoff_pos_of_mem_ball hR₁ 4 hy
    have hw_pos : 0 < w y := pos_of_mul_pos_left (lt_trans hA_pos hzy) hη_pos.le
    have hf_d := critG6_f_derivs hN hm (huU.pos y hyU) (hu_le y hyU)
      (hv_all.2.1 y hyU).1 (hv_all.2.1 y hyU).2.1
    have hf'_pos : 0 < deriv f (v y) := lt_of_lt_of_le hm hf_d.2.1
    have hgrad_u_nz : ∇ u y ≠ 0 := fun h0 ↦ by
      have hrel := hv_all.2.2 y hyU
      rw [h0, eq_comm, smul_eq_zero] at hrel
      have hrv : ∇ v y = 0 := hrel.resolve_left (neg_ne_zero.2 hf'_pos.ne')
      simp [w, hrv] at hw_pos
    have hu_c3 : ContDiffAt ℝ 3 u y := (contDiffOn_three_compl_gradZero huU).1.contDiffAt
      ((openComplementGradZero u huU.contDiffOn).isOpen.mem_nhds ⟨hyU, hgrad_u_nz⟩)
    have hv_c3 : ContDiffAt ℝ 3 v y := critG6_v_contDiffAt_three hm hu_c3 (hu_le y hyU)
    have hw_c2 : ContDiffAt ℝ 2 w y := by
      have heq : w = fun t ↦ ⟪∇ v t, ∇ v t⟫_ℝ := funext fun t ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact (hv_c3.gradient_right (by norm_num)).inner ℝ (hv_c3.gradient_right (by norm_num))
    exact hw_c2.mul
      (((contDiffOn_etaCutoff hR₁ 4).contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp))
  have hz_pde : ∀ y ∈ ball x₀ (3 * R₁ / 4), A < z y →
      -Δ z y + ⟪driftVec M q 0 f v y, ∇ z y⟫_ℝ < 0 := fun y hy hzy ↦ by
    have hη_pos : 0 < η y := etaCutoff_pos_of_mem_ball hR₁ 4 hy
    have hw_pos : 0 < w y := pos_of_mul_pos_left (lt_trans hA_pos hzy) hη_pos.le
    have hineq := critG6_pointwise_ineq hN hpq hM hm hR₁ huU hu_le hball_sub_U hy hw_pos
    have hηb := hη_bounds x₀ hR₁ hy
    dsimp only at hηb
    have hneg := critG6_superlevel_neg (q := q) hC₁ hC₂ hC₃ hC₄ hC_η hR₁ huU.M_pos hm hw_pos
      hη_pos (etaCutoff_le_one x₀ R₁ 4 y) hN_rt hηb.1 hηb.2.1 hηb.2.2 hzy
    calc -Δ z y + ⟪driftVec M q 0 f v y, ∇ z y⟫_ℝ
        ≤ -((N : ℝ) / 16) * w y ^ 2 * η y -
            (2 * (q - 1) * ((N : ℝ) / 4)) * M * m ^ (q - 1) * w y ^ ((q + 2) / 2) * η y +
            (N : ℝ) * w y ^ ((3 : ℝ) / 2) * ‖∇ η y‖ +
            4 * w y * (η y)⁻¹ * ‖∇ η y‖ ^ 2 +
            √(N : ℝ) * w y * (fderiv ℝ (∇ η) y).hilbertSchmidtNorm +
            (q * ((N : ℝ) + 2) ^ (q - 1)) * M * m ^ (q - 1) * w y ^ ((q + 1) / 2) * ‖∇ η y‖ :=
          hineq
      _ = -C₂ * w y ^ 2 * η y - C₁ * M * m ^ (q - 1) * w y ^ ((q + 2) / 2) * η y +
            C₃ * w y ^ ((3 : ℝ) / 2) * ‖∇ η y‖ +
            4 * w y * ((η y)⁻¹ * ‖∇ η y‖ ^ 2) +
            √(N : ℝ) * w y * (fderiv ℝ (∇ η) y).hilbertSchmidtNorm +
            C₄ * M * m ^ (q - 1) * w y ^ ((q + 1) / 2) * ‖∇ η y‖ := by
          dsimp only [C₁, C₂, C₃, C₄, w, v, β, η]
          ring
      _ < 0 := hneg
  have hz_le : z x ≤ A := max_principle_superlevel (by positivity : 0 < 3 * R₁ / 4)
    hz_cont hz_bdry hz_c2 hz_pde x (mem_closedBall.2 (by
      have := mem_closedBall.1 hx
      dsimp [R₁]; linarith))
  have hx_U : x ∈ (U : Set _) := hcb_sub_U (mem_closedBall.2 (by
    have := mem_closedBall.1 hx
    dsimp [R₁]; linarith))
  have hη_ge : (7 / 16 : ℝ) ^ 4 ≤ η x := etaCutoff_eight_ninths_ge hR hx
  have hw_le : w x ≤ (16 / 7 : ℝ) ^ 4 * (9 / 8) ^ 2 * B * R⁻¹ ^ 2 := by
    have h1 : (7 / 16 : ℝ) ^ 4 * w x ≤ z x := by
      dsimp [z]
      rw [mul_comm (w x) (η x)]
      exact mul_le_mul_of_nonneg_right hη_ge (sq_nonneg _)
    have h2 : z x ≤ (9 / 8 : ℝ) ^ 2 * B * R⁻¹ ^ 2 := by
      refine hz_le.trans_eq ?_
      dsimp [A, R₁]; ring
    calc w x = (16 / 7 : ℝ) ^ 4 * ((7 / 16 : ℝ) ^ 4 * w x) := by ring
      _ ≤ (16 / 7 : ℝ) ^ 4 * z x := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (16 / 7 : ℝ) ^ 4 * ((9 / 8 : ℝ) ^ 2 * B * R⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hv_norm_le : ‖∇ v x‖ ≤ (16 / 7 : ℝ) ^ 2 * (9 / 8) * √B * R⁻¹ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ‖∇ v x‖ ^ 2 = w x := rfl
      _ ≤ (16 / 7 : ℝ) ^ 4 * (9 / 8) ^ 2 * B * R⁻¹ ^ 2 := hw_le
      _ = ((16 / 7 : ℝ) ^ 2 * (9 / 8) * √B * R⁻¹) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hB_pos.le]; ring
  have hf_d := critG6_f_derivs hN hm (huU.pos x hx_U) (hu_le x hx_U)
    (hv_all.2.1 x hx_U).1 (hv_all.2.1 x hx_U).2.1
  have hf'_pos : 0 < deriv f (v x) := lt_of_lt_of_le hm hf_d.2.1
  rw [hv_all.2.2 x hx_U, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hf'_pos]
  calc deriv f (v x) * ‖∇ v x‖
      ≤ (((N : ℝ) + 2) * m) * ((16 / 7 : ℝ) ^ 2 * (9 / 8) * √B * R⁻¹) :=
        mul_le_mul hf_d.2.2.1 hv_norm_le (norm_nonneg _) (by positivity)
    _ = C_est * m * R⁻¹ := by dsimp [C_est]; ring

/-- **Theorem `them:uni-esti` (ii)** (TeX lines 465–482): for `(p, q) ∈ G_6`, there exists
`C = C(N, p) > 0` such that any positive weak solution `u` of `-Δu = u^p + M |∇u|^q` on a
proper open domain `Ω ≠ ⊤` with `M ≥ critM0 N p` and `u ≤ m` on `Ω` satisfies
`‖∇ u x‖ ≤ C * m * infDist x Ωᶜ ^ (-1 : ℝ)` for every `x ∈ Ω`. -/
theorem theorem_uni_esti_ii {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG6 p q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M m : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        critM0 N p ≤ M → 0 < m → Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), u x ≤ m) →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ‖∇ u x‖ ≤ C * m * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-1 : ℝ) := by
  obtain ⟨C, hC_pos, hball⟩ := prop_G6_criti_ball hN hpq
  refine ⟨C, hC_pos, fun {M m Ω u} hM hm hΩ hu hu_le x₀ hx₀ ↦ ?_⟩
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ Set.univ := fun h ↦ hΩ (Opens.ext h)
  let R := infDist x₀ (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ
  have hR_pos : 0 < R := EuclideanGeometry.infDist_compl_pos_of_isOpen Ω.isOpen hΩ_ne hx₀
  have hsub : ball x₀ (3 * R / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (ball_subset_ball (by linarith)).trans
      ((EuclideanGeometry.ball_subset_iff_le_infDist_compl hΩ_ne x₀ R).2 le_rfl)
  have hbd := hball hM hm hR_pos hsub hu (fun y hy ↦ hu_le y (hsub hy))
    x₀ (mem_closedBall_self (by positivity))
  rwa [Real.rpow_neg_one]

/-- **Corollary `corol-u-bound`** (TeX lines 1381–1383): for `(p, q) ∈ G_6` and
`M ≥ critM0 N p`, `-Δu = u^p + M |∇u|^q` admits no positive bounded weak solution on `ℝ^N`. -/
theorem cor_G6_liouville_bounded {N : ℕ} (hN : 2 ≤ N) {M p q : ℝ} (hpq : inG6 p q)
    (hM : critM0 N p ≤ M) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWeakSolutionEq1 N M p q ⊤ u)
    (hu_bdd : ∃ m : ℝ, ∀ x, u x ≤ m) : False := by
  obtain ⟨m, hm_le⟩ := hu_bdd
  have hm_pos : 0 < m := lt_of_lt_of_le (hu.pos 0 trivial) (hm_le 0)
  obtain ⟨C, _, hball⟩ := prop_G6_criti_ball hN hpq
  refine not_isWeakSolutionEq1_of_grad_eq_zero hu fun x₀ ↦ ?_
  have ht : Tendsto (fun R : ℝ ↦ C * m * R⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0))
  have hle : ‖∇ u x₀‖ ≤ 0 := ge_of_tendsto ht
    (eventually_atTop.2 ⟨1, fun R hR ↦
      hball hM hm_pos (lt_of_lt_of_le zero_lt_one hR) (subset_univ _) hu (fun x _ ↦ hm_le x)
        x₀ (mem_closedBall_self (by positivity))⟩)
  exact norm_le_zero_iff.1 hle

end MainTheorems

end Papers.arxiv_2609_13738
