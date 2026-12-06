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

public import Papers.arxiv_2609_13738.Cutoff
public import Papers.arxiv_2609_13738.OrthogonalFrameIneq

import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradient Estimates and Liouville Theorems in Regions `G_2` and `G_3` (`arXiv:2609.13738` v1)

This module formalizes Sections 3.1.2 and 3.2 of Liang–Zhang (`arXiv:2609.13738` v1, `CC BY 4.0`):

1. `Papers.arxiv_2609_13738.g2CrossConst` and `g2LargeConst`: explicit constants `C₁(N, p, q)`
   and `c(N, p, q) > 0` for `G_2`, both independent of `M`.
2. `Papers.arxiv_2609_13738.lem_G2_ineq` (`lem:q>2p/(p+1)`): differential inequality on `G_2`
   with `f(s) = -s` and `α = 0`, `γ = 1`.
3. `Papers.arxiv_2609_13738.theorem_G2` and `theorem_G2_per_pq` (`them:p>,q>`): interior gradient
   estimate (with `C(N, M, q)` independent of `p` and `c = g2LargeConst N p q` independent of
   `M`) and Liouville theorem on `G_2` under `u ≥ c M^{2/(2p - (p+1)q)}`.
4. `Papers.arxiv_2609_13738.lem_G3_ineq` (`lem:ieqp<`): uniform orthogonal-frame inequality
   for `f(s) = -exp(s)` and `γ ≥ (4(N - 1) + 4)^2`.
5. `Papers.arxiv_2609_13738.theorem_G3` (`them:p,q<n+3,n+1`): universal interior `|∇u|/u`
   gradient estimate (with constant independent of `M`) and Liouville theorem on `G_3`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section GeneralHelpers

private lemma one_le_dim_sub_one {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) ≤ (N : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

private lemma sq_rpow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm]

private lemma rpow_sq_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ ((1 : ℝ) / 2) = x := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

private lemma mul_rpow_mul {c x a b : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    (c * x ^ a) ^ b = c ^ b * x ^ (a * b) := by
  rw [Real.mul_rpow hc (Real.rpow_nonneg hx _), ← Real.rpow_mul hx]

private lemma inv_rpow_le_of_le {a b d M C₀ x R : ℝ} (hb : 0 < b) (hd : 0 < d) (hM : 0 < M)
    (hR : 0 < R) (hC₀ : (d / M ^ 2) ^ (1 / b) ≤ C₀) (hx : C₀ * R ^ (-a) < x) :
    x ^ (-b) ≤ M ^ 2 / d * R ^ (a * b) := by
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀
  have h1 := (Real.rpow_le_rpow_of_nonpos (by positivity) hx.le (neg_nonpos.2 hb.le)).trans_eq
    (by rw [mul_rpow_mul hC₀_pos.le hR.le, neg_mul_neg])
  have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) (1 / b)) hC₀
    (neg_nonpos.2 hb.le)
  rw [← Real.rpow_mul (by positivity), show 1 / b * -b = -1 by field_simp [hb.ne'],
    Real.rpow_neg_one, inv_div] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR.le _))

private lemma G2_cutoff_piece {w₀ η₀ q r s K B T_bd : ℝ} (hw₀ : 0 < w₀) (hη₀ : 0 < η₀)
    (hη₁ : η₀ ≤ 1) (hs : 0 ≤ s) (hK : 0 ≤ K) (hB : K * B ≤ T_bd)
    (hz : (w₀ * η₀) ^ (-r) ≤ B) :
    K * (w₀ ^ (q - r) * η₀ ^ (1 - r + s)) ≤ T_bd * (w₀ ^ q * η₀) := by
  have hid : w₀ ^ (q - r) * η₀ ^ (1 - r + s) = (w₀ ^ q * η₀) * (w₀ * η₀) ^ (-r) * η₀ ^ s := by
    rw [Real.mul_rpow hw₀.le hη₀.le]
    simp only [sub_eq_add_neg, Real.rpow_add hw₀, Real.rpow_add hη₀, Real.rpow_one]; ring
  have h1 : K * ((w₀ * η₀) ^ (-r) * η₀ ^ s) ≤ T_bd := (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hη₀.le hη₁ hs)).trans hz) hK).trans
    hB
  rw [show K * (w₀ ^ (q - r) * η₀ ^ (1 - r + s)) =
      (K * ((w₀ * η₀) ^ (-r) * η₀ ^ s)) * (w₀ ^ q * η₀) by rw [hid]; ring]
  gcongr

private lemma weighted_young {p q ε C₀ X Y : ℝ} (hpq : p.HolderConjugate q)
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    C₀ * X * Y ≤ ε * X ^ p + ((C₀ * (ε * p) ^ (-p⁻¹)) ^ q / q) * Y ^ q := by
  have hp : 0 < p := lt_trans zero_lt_one (Real.holderConjugate_iff.1 hpq).1
  have hεp : 0 < ε * p := mul_pos hε hp
  let a : ℝ := (ε * p) ^ p⁻¹ * X; let b : ℝ := C₀ * (ε * p) ^ (-p⁻¹) * Y
  have hy := Real.young_inequality_of_nonneg (a := a) (b := b) (by positivity) (by positivity) hpq
  rwa [show a * b = ((ε * p) ^ p⁻¹ * (ε * p) ^ (-p⁻¹)) * (C₀ * X * Y) by dsimp [a, b]; ring,
    ← Real.rpow_add hεp, add_neg_cancel, Real.rpow_zero, one_mul,
    show a ^ p / p = ε * X ^ p by dsimp [a]; rw [Real.mul_rpow (by positivity) hX,
      ← Real.rpow_mul hεp.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]; field_simp [hp.ne'],
    show b ^ q / q = ((C₀ * (ε * p) ^ (-p⁻¹)) ^ q / q) * Y ^ q by
      dsimp [b]; rw [Real.mul_rpow (by positivity) hY]; ring] at hy

private lemma ball_of_infDist_pos {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Ω ≠ ⊤) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ (Ω : Set _)) :
    let R := infDist x₀ (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ;
    0 < R ∧ ball x₀ (3 * R / 4) ⊆ Ω ∧ closedBall x₀ (3 * R / 4) ⊆ Ω := by
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ Set.univ := fun h ↦ hΩ (Opens.ext h)
  have hR := EuclideanGeometry.infDist_compl_pos_of_isOpen Ω.isOpen hΩ_ne hx₀
  have hball := (EuclideanGeometry.ball_subset_iff_le_infDist_compl hΩ_ne x₀ _).2 le_rfl
  exact ⟨hR, (ball_subset_ball (by linarith)).trans hball,
    (closedBall_subset_ball (by linarith)).trans hball⟩

private lemma grad_log_eq_and_c1 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hpos : ∀ x ∈ (Ω : Set _), 0 < u x) :
    ContDiffOn ℝ 1 (fun y ↦ Real.log (u y)) Ω ∧
      ∀ x ∈ (Ω : Set _), ∇ (fun y ↦ Real.log (u y)) x = (u x)⁻¹ • ∇ u x ∧
        ‖∇ (fun y ↦ Real.log (u y)) x‖ = ‖∇ u x‖ / u x := by
  refine ⟨fun y hy ↦ ((Real.contDiffAt_log.2 (hpos y hy).ne').comp y
    (hu.contDiffAt (Ω.isOpen.mem_nhds hy))).contDiffWithinAt, fun x hx ↦ ?_⟩
  have hgr : ∇ (fun y ↦ Real.log (u y)) x = (u x)⁻¹ • ∇ u x := ((Real.hasDerivAt_log
    (hpos x hx).ne').comp_hasGradientAt ((hu.differentiableOn one_ne_zero).differentiableAt
    (Ω.isOpen.mem_nhds hx)).hasGradientAt).gradient
  exact ⟨hgr, by rw [hgr, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos x hx).le),
    inv_mul_eq_div]⟩

private lemma ball_superlevel_bound {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Ω ≠ ⊤) {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_c1 : ContDiffOn ℝ 1 v Ω)
    (hv_c3 : ∀ y ∈ (Ω : Set _), ∇ v y ≠ 0 → ContDiffAt ℝ 3 v y)
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {γ A : ℝ} (hγ : 0 < γ) (hA : 0 < A) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ (Ω : Set _))
    {k : ℕ} (hk : 1 ≤ k)
    (hpde : ∀ y ∈ ball x₀ (3 * infDist x₀ (Ω : Set _)ᶜ / 4),
      let R := infDist x₀ (Ω : Set _)ᶜ; let η := etaCutoff x₀ R k;
      let w := fun t ↦ ‖∇ v t‖ ^ 2;
      0 < w y → A < w y ^ γ * η y → ellipticOp H (fun t ↦ w t ^ γ * η t) y < 0) :
    ‖∇ v x₀‖ ≤ A ^ (2 * γ)⁻¹ := by
  obtain ⟨hR, hsub34, hcb34⟩ := ball_of_infDist_pos hΩ hx₀
  let R := infDist x₀ (Ω : Set _)ᶜ; let η := etaCutoff x₀ R k
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
  let z : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ w y ^ γ * η y
  have hz_cont : ContinuousOn z (closedBall x₀ (3 * R / 4)) :=
    ((((((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
      (hv_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)).mono hcb34).norm).pow 2).rpow_const
        (fun _ _ ↦ Or.inr hγ.le)).mul (continuous_etaCutoff x₀ R k).continuousOn
  have hz_bdry : ∀ y ∈ sphere x₀ (3 * R / 4), z y ≤ A := fun y hy ↦ by
    dsimp only [z, η]
    rw [etaCutoff_eq_zero_of_le_dist hR hk (mem_sphere.1 hy).ge, mul_zero]
    exact hA.le
  have hw_of : ∀ {y}, A < z y → 0 < w y := fun {y} hzy ↦ by
    by_contra! hw0; simp only [z, le_antisymm hw0 (sq_nonneg _), Real.zero_rpow hγ.ne',
      zero_mul] at hzy; linarith
  have hz_c2 : ∀ y ∈ ball x₀ (3 * R / 4), A < z y → ContDiffAt ℝ 2 z y := fun y hy hzy ↦ by
    have hw_pos := hw_of hzy
    have hgrad : ContDiffAt ℝ 2 (∇ v) y :=
      (hv_c3 y (hsub34 hy) (fun h0 ↦ by simp [w, h0] at hw_pos)).gradient_right (by norm_num)
    exact ((Real.contDiffAt_rpow_const_of_ne (p := γ) hw_pos.ne').comp y ((ContDiffAt.inner ℝ
      hgrad hgrad).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        (real_inner_self_eq_norm_sq _).symm))).mul
      (((contDiffOn_etaCutoff hR k).contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp))
  have hz_max : w x₀ ^ γ ≤ A := by
    simpa [z, w, η, etaCutoff_self] using max_principle_superlevel (by positivity) hz_cont
      hz_bdry hz_c2 (fun y hy hzy ↦ hpde y hy (hw_of hzy) hzy) x₀
      (mem_closedBall_self (by positivity))
  have h1 := Real.rpow_le_rpow (by positivity) hz_max (by positivity : 0 ≤ (2 * γ)⁻¹)
  dsimp only [w] at h1
  rwa [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
    show (2 : ℝ) * γ * (2 * γ)⁻¹ = 1 by field_simp [hγ.ne'], Real.rpow_one] at h1

private lemma hk_bound_of_lt_one {a : ℝ} (ha : a < 1) :
    let k : ℕ := Nat.ceil (2 / (1 - a)) + 1
    1 ≤ k ∧ 2 ≤ (1 - a) * (k : ℝ) := by
  intro k; have h1a : 0 < 1 - a := sub_pos.2 ha
  have h1 : 2 / (1 - a) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by dsimp [k]; norm_cast; omega)
  exact ⟨by dsimp [k]; omega, (by field_simp [h1a.ne'] : 2 = (1 - a) * (2 / (1 - a))).trans_le
    (by gcongr)⟩

private lemma liouville_of_inv_rpow {N : ℕ} (hN : 2 ≤ N) {M p q γ : ℝ} (hγ : 0 < γ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakSolutionEq1 N M p q ⊤ u)
    (hbd : ∀ x₀, ∃ B : ℝ, 0 < B ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}, Ω ≠ ⊤ → x₀ ∈ (Ω : Set _) →
        ‖∇ u x₀‖ ≤ B * infDist x₀ (Ω : Set _)ᶜ ^ (-γ)) : False := by
  refine not_isWeakSolutionEq1_of_grad_eq_zero hu fun x₀ ↦ by
    by_contra! h0; have hpos : 0 < ‖∇ u x₀‖ := norm_pos_iff.2 h0; obtain ⟨B, hB, hle⟩ := hbd x₀
    let R : ℝ := (2 * B / ‖∇ u x₀‖) ^ γ⁻¹; have hR : 0 < R := by positivity
    have hb := hle (ball_opens_ne_top (by omega) x₀ hR) (mem_ball_self hR)
    rw [Opens.coe_mk, infDist_ball_compl (by omega) x₀ hR, show B * R ^ (-γ) = ‖∇ u x₀‖ / 2 by
      dsimp [R]; rw [← Real.rpow_mul (by positivity), show γ⁻¹ * -γ = -1 by field_simp [hγ.ne'],
        Real.rpow_neg_one, inv_div]; field_simp [hB.ne']] at hb; linarith

end GeneralHelpers

section RegionG2

private lemma one_lt_of_inG2 {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG2 N p q) :
    1 < p ∧ 1 < q := by
  have hN1 : 0 < (N : ℝ) - 1 := lt_of_lt_of_le zero_lt_one (one_le_dim_sub_one hN)
  have hp : 1 < p := lt_of_lt_of_le ((lt_div_iff₀ hN1).2 (by linarith)) hpq.1
  exact ⟨hp, lt_trans ((lt_div_iff₀ (by linarith : 0 < p + 1)).2 (by linarith)) hpq.2⟩

/-- Explicit Young cross-term constant `C₁(N, p, q) > 0` in `G_2`, independent of `M`. -/
@[expose]
def g2CrossConst (N : ℕ) (p q : ℝ) : ℝ :=
  let p₁ := 2 * p / (p - 1); let q₁ := 2 * p / (p + 1)
  let K₁ := (2 * p * ((2 * (N : ℝ))⁻¹ * p₁) ^ (-p₁⁻¹)) ^ q₁ / q₁
  let p₂ := (p + 1) * q / (2 * p); let q₂ := (p + 1) * q / ((p + 1) * q - 2 * p)
  (K₁ * ((2 * (N : ℝ))⁻¹ * p₂) ^ (-p₂⁻¹)) ^ q₂ / q₂

lemma g2CrossConst_pos {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG2 N p q) :
    0 < g2CrossConst N p q := by
  obtain ⟨hp1, hq1⟩ := one_lt_of_inG2 hN hpq
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  have hp_pos : 0 < p := zero_lt_one.trans hp1; have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hpp1 : 0 < p + 1 := by linarith
  have hden : 0 < (p + 1) * q - 2 * p := by linarith [(div_lt_iff₀ hpp1).1 hpq.2]
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1
  unfold g2CrossConst; positivity

/-- Explicit threshold constant `c(N, p, q) > 0` for `u ≥ c M^{2/(2p - (p+1)q)}` in `G_2`,
independent of `M`. -/
@[expose]
def g2LargeConst (N : ℕ) (p q : ℝ) : ℝ :=
  (2 * (N : ℝ) * g2CrossConst N p q + 1) ^ ((2 * p)⁻¹)

theorem g2LargeConst_pos {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG2 N p q) :
    0 < g2LargeConst N p q := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  have hC₁ : 0 < g2CrossConst N p q := g2CrossConst_pos hN hpq
  unfold g2LargeConst; positivity

private lemma young_G2_cross {N : ℕ} (hN : 2 ≤ N) {M p q : ℝ} (hM : 0 < M) (hpq : inG2 N p q)
    {u₀ w₀ : ℝ} (hu₀ : 0 < u₀) (hw₀ : 0 < w₀) :
    2 * p * u₀ ^ (p - 1) * w₀ ≤ (2 * (N : ℝ))⁻¹ * u₀ ^ (2 * p) +
      M ^ 2 / (2 * (N : ℝ)) * w₀ ^ q +
      g2CrossConst N p q * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) := by
  obtain ⟨hp1, hq1⟩ := one_lt_of_inG2 hN hpq
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  have hp_pos : 0 < p := zero_lt_one.trans hp1; have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hpm1 : 0 < p - 1 := sub_pos.2 hp1; have hpp1 : 0 < p + 1 := by linarith
  have hden : 0 < (p + 1) * q - 2 * p := by linarith [(div_lt_iff₀ hpp1).1 hpq.2]
  let p₁ := 2 * p / (p - 1); let q₁ := 2 * p / (p + 1)
  have hp₁ : p₁.HolderConjugate q₁ := (Real.holderConjugate_iff).2 ⟨(lt_div_iff₀ hpm1).2
    (by linarith), by dsimp [p₁, q₁]; field_simp [hp_pos.ne', hpm1.ne', hpp1.ne']; ring⟩
  let K₁ := (2 * p * ((2 * (N : ℝ))⁻¹ * p₁) ^ (-p₁⁻¹)) ^ q₁ / q₁
  let p₂ := (p + 1) * q / (2 * p); let q₂ := (p + 1) * q / ((p + 1) * q - 2 * p)
  have hp₂ : p₂.HolderConjugate q₂ := (Real.holderConjugate_iff).2 ⟨(lt_div_iff₀ (by positivity)).2
    (by linarith), by dsimp [p₂, q₂]; field_simp [hp_pos.ne', hpp1.ne', hq_pos.ne', hden.ne']; ring⟩
  have hp₂_pos : 0 < p₂ := div_pos (by positivity) (by positivity)
  let C₁ := (K₁ * ((2 * (N : ℝ))⁻¹ * p₂) ^ (-p₂⁻¹)) ^ q₂ / q₂
  have hC₁_eq : C₁ = g2CrossConst N p q := by unfold g2CrossConst; rfl
  have hy1 := weighted_young hp₁ (inv_pos.2 (by positivity : 0 < 2 * (N : ℝ))) (by positivity)
    (Real.rpow_nonneg hu₀.le _) hw₀.le (C₀ := 2 * p) (X := u₀ ^ (p - 1)) (Y := w₀)
  rw [← Real.rpow_mul hu₀.le, show (p - 1) * p₁ = 2 * p by dsimp [p₁]; field_simp [hpm1.ne']]
    at hy1
  have hy2 := weighted_young hp₂ (inv_pos.2 (by positivity : 0 < 2 * (N : ℝ))) (by positivity)
    (by positivity) (Real.rpow_nonneg hM.le _) (C₀ := K₁)
    (X := M ^ (2 / p₂) * w₀ ^ q₁) (Y := M ^ (-(2 / p₂)))
  rw [show K₁ * (M ^ (2 / p₂) * w₀ ^ q₁) * M ^ (-(2 / p₂)) = K₁ * w₀ ^ q₁ * (M ^ (2 / p₂) *
      M ^ (-(2 / p₂))) by ring, ← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, mul_one,
    mul_rpow_mul (by positivity) hw₀.le, ← Real.rpow_mul hM.le, div_mul_cancel₀ 2 hp₂_pos.ne',
    Real.rpow_two, show q₁ * p₂ = q by dsimp [q₁, p₂]; field_simp [hp_pos.ne', hpp1.ne'],
    ← Real.rpow_mul hM.le, show -(2 / p₂) * q₂ = -(4 * p / ((p + 1) * q - 2 * p)) by
      dsimp [p₂, q₂]; field_simp [hp_pos.ne', hpp1.ne', hq_pos.ne', hden.ne']; ring] at hy2
  rw [← hC₁_eq]; dsimp [C₁]; linarith [hy1, hy2,
    show (2 * (N : ℝ))⁻¹ * (M ^ 2 * w₀ ^ q) = M ^ 2 / (2 * (N : ℝ)) * w₀ ^ q by ring]

private lemma lem_G2_ineq_aux {N : ℕ} (hN : 2 ≤ N) {M q : ℝ} (hM : 0 < M) (hq : 1 < q) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {p : ℝ}, inG2 N p q →
    ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
      {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} {k : ℕ},
      IsWeakSolutionEq1 N M p q Ω u → 0 < R → ball x₀ (3 * R / 4) ⊆ Ω → 1 ≤ k →
      x ∈ ball x₀ (3 * R / 4) → 0 < ‖∇ u x‖ ^ 2 →
      let w := fun y ↦ ‖∇ u y‖ ^ 2; let η := etaCutoff x₀ R k;
      ellipticOp (driftVec M q 0 (fun s ↦ -s) u) (fun y ↦ w y * η y) x ≤
        -(M ^ 2 / (2 * (N : ℝ))) * w x ^ q * η x - (2 * (N : ℝ))⁻¹ * u x ^ (2 * p) * η x +
          g2CrossConst N p q * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) * η x +
          C₂ * (w x * (η x)⁻¹ * ‖∇ η x‖ ^ 2 + w x ^ ((q + 1) / 2) * ‖∇ η x‖ +
            w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm) := by
  let C₂ : ℝ := max 4 (max (M * q) √(N : ℝ)) + 1
  refine ⟨C₂, by positivity, fun {p} hpq ↦ ?_⟩
  intro Ω u x₀ x R k hu hR hsub hk hx hw_pos w η
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  have hu_pos : 0 < u x := hu.pos x (hsub hx)
  have hx_compl : x ∈ (openComplementGradZero u hu.contDiffOn : Set _) :=
    ⟨hsub hx, fun h0 ↦ by simp [h0] at hw_pos⟩
  have hreg := contDiffOn_three_compl_gradZero hu
  have hcompl_open := (openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds hx_compl
  have hu_c3 := hreg.1.contDiffAt hcompl_open
  have hf_d1 : ∀ s : ℝ, deriv (fun t : ℝ ↦ -t) s = -1 := fun s ↦ (hasDerivAt_id s).neg.deriv
  have hf_d2 : ∀ s : ℝ, deriv (deriv (fun t : ℝ ↦ -t)) s = 0 := fun s ↦ by
    rw [show deriv (fun t : ℝ ↦ -t) = fun _ ↦ -1 from funext hf_d1, deriv_const]
  have hf_d12 : deriv (fun s ↦ deriv (deriv (fun t : ℝ ↦ -t)) s /
      deriv (fun t : ℝ ↦ -t) s) (u x) = 0 := by simp [hf_d1]
  have hη_pos := etaCutoff_pos_of_mem_ball hR k hx
  have hL := lem_L_wueta hM.le le_rfl (α := 0) (γ := 1) (f := fun s ↦ -s) hu_pos
    contDiff_id.neg.contDiffAt (by rw [hf_d1]; norm_num) hu_c3
    (Eventually.of_forall fun y ↦ by ring) (eventually_of_mem hcompl_open fun y hy ↦ hreg.2 y hy)
    (((contDiffOn_etaCutoff hR k).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))
    hη_pos.le hw_pos
  dsimp only at hL; rw [show (fun y ↦ u y ^ (0 : ℝ) * w y ^ (1 : ℝ) * η y) = fun y ↦ w y * η y
    from by ext y; simp, sub_zero, sub_self, Real.rpow_one, Real.rpow_zero, mul_one, hf_d1,
    hf_d2, hf_d12] at hL
  simp only [abs_neg, abs_one, Real.one_rpow, zero_div, add_zero, sub_zero, mul_zero, zero_mul,
    zero_add, mul_one, one_mul, abs_zero, abs_of_pos (lt_trans zero_lt_one hq)] at hL
  have hL_div : ellipticOp (driftVec M q 0 (fun s ↦ -s) u) (fun y ↦ w y * η y) x ≤
      (-2 * hessNorm u x ^ 2 * η x - 2 * ⟪∇ w x, ∇ η x⟫_ℝ) +
        2 * p * u x ^ (p - 1) * w x * η x + M * q * w x ^ ((q + 1) / 2) * ‖∇ η x‖ +
        √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
    refine (mul_le_mul_iff_of_pos_left hu_pos).1 ?_
    rw [show u x * ‖∇ u x‖ ^ 2 * (q * M * (‖∇ u x‖ ^ 2) ^ ((q - 1) / 2)) * ‖∇ η x‖ =
        u x * (M * q * (‖∇ u x‖ ^ 2 * (‖∇ u x‖ ^ 2) ^ ((q - 1) / 2)) * ‖∇ η x‖) by ring,
      show ‖∇ u x‖ ^ 2 * (‖∇ u x‖ ^ 2) ^ ((q - 1) / 2) = (‖∇ u x‖ ^ 2) ^ ((q + 1) / 2) by
        rw [show (q + 1) / 2 = 1 + (q - 1) / 2 by ring, Real.rpow_add hw_pos, Real.rpow_one]] at hL
    dsimp only [w]; linarith [hL]
  have hneg2 := neg_two_hessNorm_sub_two_inner_le (by omega : 0 < N)
    (hu_c3.of_le (by norm_num)) hη_pos
  have hlap_sq : -(N : ℝ)⁻¹ * (-Δ u x) ^ 2 * η x ≤
      -(N : ℝ)⁻¹ * u x ^ (2 * p) * η x - M ^ 2 / (N : ℝ) * w x ^ q * η x := by
    have hpde_sq : u x ^ (2 * p) + M ^ 2 * w x ^ q ≤ (-Δ u x) ^ 2 := by
      have hnorm_q : ‖∇ u x‖ ^ q = w x ^ (q / 2) := by
        dsimp [w]
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ two_ne_zero]
      rw [hreg.2 x hx_compl, hnorm_q, add_sq, sq_rpow hu_pos.le, mul_pow, sq_rpow hw_pos.le,
        mul_div_cancel₀ _ two_ne_zero]
      linarith [show 0 ≤ 2 * u x ^ p * (M * w x ^ (q / 2)) by positivity]
    have h1 := mul_le_mul_of_nonneg_left hpde_sq (by positivity : 0 ≤ (N : ℝ)⁻¹ * η x)
    linarith [show (N : ℝ)⁻¹ * (M ^ 2 * w x ^ q) * η x = M ^ 2 / (N : ℝ) * w x ^ q * η x by ring]
  have hy_eta := mul_le_mul_of_nonneg_right (young_G2_cross hN hM hpq hu_pos hw_pos) hη_pos.le
  have hcut : 4 * (w x * (η x)⁻¹ * ‖∇ η x‖ ^ 2) + M * q * (w x ^ ((q + 1) / 2) * ‖∇ η x‖) +
      √(N : ℝ) * (w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm) ≤ C₂ * (w x * (η x)⁻¹ *
        ‖∇ η x‖ ^ 2 + w x ^ ((q + 1) / 2) * ‖∇ η x‖ +
        w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm) := by
    have hhs := ContinuousLinearMap.hilbertSchmidtNorm_nonneg (fderiv ℝ (∇ η) x)
    rw [mul_add, mul_add]
    gcongr <;> dsimp [C₂] <;> linarith [le_max_left 4 (max (M * q) √(N : ℝ)),
      le_max_right 4 (max (M * q) √(N : ℝ)), le_max_left (M * q) √(N : ℝ),
      le_max_right (M * q) √(N : ℝ)]
  linarith [hL_div, hneg2, hlap_sq, hy_eta, hcut,
    show ((2 * (N : ℝ))⁻¹ - (N : ℝ)⁻¹) * u x ^ (2 * p) * η x =
        -(2 * (N : ℝ))⁻¹ * u x ^ (2 * p) * η x by field_simp [hN_pos.ne']; ring,
    show (M ^ 2 / (2 * (N : ℝ)) - M ^ 2 / (N : ℝ)) * w x ^ q * η x =
        -(M ^ 2 / (2 * (N : ℝ))) * w x ^ q * η x by field_simp [hN_pos.ne']; ring]

/-- **Lemma `lem:q>2p/(p+1)`** (TeX lines 1016–1049): differential inequality on `G_2` with
`α = 0`, `γ = 1`, `f(s) = -s`, and cutoff `η = etaCutoff x₀ R k`. Here `C₁ = g2CrossConst N p q`
is independent of `M` and `C₂ = C₂(N, M, q)` is independent of `p`. -/
theorem lem_G2_ineq {N : ℕ} (hN : 2 ≤ N) {M q : ℝ} (hM : 0 < M) (hq : 1 < q) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {p : ℝ}, inG2 N p q →
    ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
      {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} {k : ℕ},
      IsWeakSolutionEq1 N M p q Ω u → 0 < R → ball x₀ (3 * R / 4) ⊆ Ω → 1 ≤ k →
      x ∈ ball x₀ (3 * R / 4) → 0 < ‖∇ u x‖ ^ 2 →
      (let w := fun y ↦ ‖∇ u y‖ ^ 2;
      let η := etaCutoff x₀ R k;
      ellipticOp (driftVec M q 0 (fun s ↦ -s) u) (fun y ↦ w y * η y) x ≤
        -(M ^ 2 / (2 * (N : ℝ))) * w x ^ q * η x - (2 * (N : ℝ))⁻¹ * u x ^ (2 * p) * η x +
          g2CrossConst N p q * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) * η x +
          C₂ * (w x * (η x)⁻¹ * ‖∇ η x‖ ^ 2 + w x ^ ((q + 1) / 2) * ‖∇ η x‖ +
            w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm)) :=
  lem_G2_ineq_aux hN hM hq

private lemma G2_neg_rhs_of_gt {N : ℕ} (hN : 2 ≤ N) {M p q R C₁ C₂ Cη C₀ : ℝ}
    {w₀ η₀ gη d2η u₀ : ℝ} (hM : 0 < M) (hq : 1 < q) (hpq : inG2 N p q) (hR : 0 < R)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCη : 0 < Cη) (hw₀ : 0 < w₀) (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1)
    (_hgη : 0 ≤ gη) (_hd2η : 0 ≤ d2η)
    (hbd1 : gη ≤ Cη * R⁻¹ * η₀ ^ (max (0 : ℝ) ((3 - q) / 2)))
    (hbd2 : d2η ≤ Cη * R⁻¹ ^ 2 * η₀ ^ (max (0 : ℝ) ((3 - q) / 2)))
    (hbd3 : η₀⁻¹ * gη ^ 2 ≤ Cη * R⁻¹ ^ 2 * η₀ ^ (max (0 : ℝ) ((3 - q) / 2)))
    (hC₀_1 : (16 * (N : ℝ) * (C₂ * Cη) / M ^ 2) ^ (1 / (q - 1)) ≤ C₀)
    (hC₀_2 : (8 * (N : ℝ) * (C₂ * Cη) / M ^ 2) ^ (2 / (q - 1)) ≤ C₀)
    (hz_gt : C₀ * R ^ (-(2 / (q - 1))) < w₀ * η₀)
    (hu_low : (2 * (N : ℝ) * C₁ + 1) ^ ((2 * p)⁻¹) * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u₀) :
    -(M ^ 2 / (2 * (N : ℝ))) * w₀ ^ q * η₀ - (2 * (N : ℝ))⁻¹ * u₀ ^ (2 * p) * η₀ +
      C₁ * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) * η₀ +
      C₂ * (w₀ * η₀⁻¹ * gη ^ 2 + w₀ ^ ((q + 1) / 2) * gη + w₀ * d2η) < 0 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  have hq1 : 0 < q - 1 := sub_pos.2 hq; have hp1 : 1 < p := (one_lt_of_inG2 hN hpq).1
  have hden : 0 < (p + 1) * q - 2 * p := by
    linarith [(div_lt_iff₀ (by linarith : 0 < p + 1)).1 hpq.2]
  set T := w₀ ^ q * η₀; let a : ℝ := max 0 ((3 - q) / 2)
  have hz_e1 : (w₀ * η₀) ^ (-(q - 1)) ≤ M ^ 2 / (16 * (N : ℝ) * (C₂ * Cη)) * R ^ 2 := by
    simpa [show 2 / (q - 1) * (q - 1) = (2 : ℝ) by field_simp [hq1.ne'], Real.rpow_two] using
      inv_rpow_le_of_le (a := 2 / (q - 1)) (d := 16 * (N : ℝ) * (C₂ * Cη)) hq1 (by positivity)
        hM hR hC₀_1 hz_gt
  have hz_e2 : (w₀ * η₀) ^ (-((q - 1) / 2)) ≤ M ^ 2 / (8 * (N : ℝ) * (C₂ * Cη)) * R := by
    simpa [show 2 / (q - 1) * ((q - 1) / 2) = (1 : ℝ) by field_simp [hq1.ne'], Real.rpow_one] using
      inv_rpow_le_of_le (a := 2 / (q - 1)) (b := (q - 1) / 2) (d := 8 * (N : ℝ) * (C₂ * Cη))
        (by positivity) (by positivity) hM hR
        (by rwa [show (1 : ℝ) / ((q - 1) / 2) = 2 / (q - 1) by field_simp]) hz_gt
  have h13 : C₂ * (w₀ * η₀⁻¹ * gη ^ 2 + w₀ * d2η) ≤ M ^ 2 / (8 * (N : ℝ)) * T := by
    have hp := G2_cutoff_piece (q := q) (r := q - 1) (s := a + q - 2)
      (K := 2 * C₂ * Cη * R⁻¹ ^ 2) (B := M ^ 2 / (16 * (N : ℝ) * (C₂ * Cη)) * R ^ 2)
      (T_bd := M ^ 2 / (8 * (N : ℝ))) hw₀ hη₀ hη₁
      (by linarith [le_max_right (0 : ℝ) ((3 - q) / 2)]) (by positivity)
      (le_of_eq (by field_simp [hR.ne', hN_pos.ne', hC₂.ne', hCη.ne']; ring)) hz_e1
    rw [show q - (q - 1) = 1 by ring, Real.rpow_one,
      show 1 - (q - 1) + (a + q - 2) = a by ring] at hp
    exact ((le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add hbd3 hbd2) hw₀.le) hC₂.le)).trans_eq (by ring)).trans hp
  have h2_term : C₂ * (w₀ ^ ((q + 1) / 2) * gη) ≤ M ^ 2 / (8 * (N : ℝ)) * T := by
    have hp := G2_cutoff_piece (q := q) (r := (q - 1) / 2) (s := a + (q - 3) / 2)
      (K := C₂ * Cη * R⁻¹) (B := M ^ 2 / (8 * (N : ℝ) * (C₂ * Cη)) * R)
      (T_bd := M ^ 2 / (8 * (N : ℝ))) hw₀ hη₀ hη₁
      (by linarith [le_max_right (0 : ℝ) ((3 - q) / 2)]) (by positivity)
      (le_of_eq (by field_simp [hR.ne', hN_pos.ne', hC₂.ne', hCη.ne'])) hz_e2
    rw [show q - (q - 1) / 2 = (q + 1) / 2 by ring,
      show 1 - (q - 1) / 2 + (a + (q - 3) / 2) = a by ring] at hp
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd1 (by positivity))
      hC₂.le).trans_eq (by ring)).trans hp
  have hu_neg : -(2 * (N : ℝ))⁻¹ * u₀ ^ (2 * p) * η₀ +
      C₁ * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) * η₀ ≤ 0 := by
    have h1 := Real.rpow_le_rpow (by positivity) hu_low (by linarith : 0 ≤ 2 * p)
    rw [mul_rpow_mul (by positivity) hM.le, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ (by linarith : 2 * p ≠ 0), Real.rpow_one,
      show 2 / (2 * p - (p + 1) * q) * (2 * p) = -(4 * p / ((p + 1) * q - 2 * p)) by
        field_simp [hden.ne', show 2 * p - (p + 1) * q ≠ 0 by linarith]; ring] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * (N : ℝ))⁻¹ * η₀)
    rw [show (2 * (N : ℝ))⁻¹ * η₀ * ((2 * (N : ℝ) * C₁ + 1) *
          M ^ (-(4 * p / ((p + 1) * q - 2 * p)))) =
        (C₁ + (2 * (N : ℝ))⁻¹) * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) * η₀ by
      field_simp [hN_pos.ne']] at h2
    linarith [show 0 ≤ (2 * (N : ℝ))⁻¹ * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) * η₀ by positivity]
  linarith [(by positivity : 0 < M ^ 2 / (4 * (N : ℝ)) * T),
    show -(M ^ 2 / (2 * (N : ℝ))) * w₀ ^ q * η₀ +
      (M ^ 2 / (8 * (N : ℝ)) * T + M ^ 2 / (8 * (N : ℝ)) * T) = -(M ^ 2 / (4 * (N : ℝ))) * T by
      dsimp [T]; ring]

/-- **Theorem `them:p>,q>`** (TeX lines 405–415, 1051–1071): interior gradient estimate
`|∇u(x)| ≤ C(N, M, q) dist(x, ∂Ω)^{-1/(q-1)}` and Liouville nonexistence on `ℝ^N` for positive
weak solutions in `G_2` satisfying `u ≥ c M^{2/(2p - (p+1)q)}`, where `c = g2LargeConst N p q`
is independent of `M` in both parts and `C(N, M, q)` is independent of `p`. Note
`a = max 0 ((3 - q)/2) < 1` fixes the negative-exponent oversight for `1 < q < 2`. -/
theorem theorem_G2 {N : ℕ} (hN : 2 ≤ N) :
    (∀ {M q : ℝ}, 0 < M → 1 < q → ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℝ}, inG2 N p q →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
          (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            g2LargeConst N p q * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖∇ u x‖ ≤ C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(1 / (q - 1)))) ∧
    (∀ {p q : ℝ}, inG2 N p q → ∃ c : ℝ, 0 < c ∧
      ∀ {M : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}, IsWeakSolutionEq1 N M p q ⊤ u →
        (∀ x, c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) → False) := by
  have hpart1 : ∀ {M q : ℝ}, 0 < M → 1 < q → ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℝ}, inG2 N p q →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
          (∀ x ∈ (Ω : Set _), g2LargeConst N p q * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) →
          ∀ x ∈ (Ω : Set _), ‖∇ u x‖ ≤ C * infDist x (Ω : Set _)ᶜ ^ (-(1 / (q - 1))) := by
    intro M q hM hq; obtain ⟨C₂, hC₂, hineq⟩ := lem_G2_ineq_aux hN hM hq
    let a : ℝ := max 0 ((3 - q) / 2); let k : ℕ := Nat.ceil (2 / (1 - a)) + 1
    obtain ⟨hk1, hk_bound⟩ := hk_bound_of_lt_one (a := a) (max_lt zero_lt_one (by linarith))
    obtain ⟨Cη, hCη, hη_bounds⟩ := etaCutoff_bounds (N := N) (le_max_left 0 _) hk_bound
    let A₁ := (16 * (N : ℝ) * (C₂ * Cη) / M ^ 2) ^ (1 / (q - 1))
    let A₂ := (8 * (N : ℝ) * (C₂ * Cη) / M ^ 2) ^ (2 / (q - 1)); let C₀ : ℝ := max A₁ A₂ + 1
    have hC₀_1 : A₁ ≤ C₀ := (le_max_left A₁ A₂).trans (le_add_of_nonneg_right zero_le_one)
    have hC₀_2 : A₂ ≤ C₀ := (le_max_right A₁ A₂).trans (le_add_of_nonneg_right zero_le_one)
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀_1
    refine ⟨√C₀, Real.sqrt_pos.2 hC₀_pos, fun {p} hpq {Ω u} hΩ hu hu_low x₀ hx₀ ↦ ?_⟩
    obtain ⟨hR, hsub34, _⟩ := ball_of_infDist_pos hΩ hx₀
    let R := infDist x₀ (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ; let A := C₀ * R ^ (-(2 / (q - 1)))
    have hreg := contDiffOn_three_compl_gradZero hu
    have hbd := ball_superlevel_bound hΩ hu.contDiffOn (fun y hy hne ↦ hreg.1.contDiffAt
      ((openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds ⟨hy, hne⟩))
      (H := driftVec M q 0 (fun s ↦ -s) u) zero_lt_one (by positivity : 0 < A) hx₀ hk1
      (fun y hy hw_pos hzy ↦ by
        simp only [Real.rpow_one] at hzy ⊢
        obtain ⟨hb1, hb2, hb3⟩ := hη_bounds x₀ hR hy
        exact (hineq hpq hu hR hsub34 hk1 hy hw_pos).trans_lt (G2_neg_rhs_of_gt hN hM hq hpq hR
          (g2CrossConst_pos hN hpq) hC₂ hCη hw_pos (etaCutoff_pos_of_mem_ball hR k hy)
          (etaCutoff_le_one x₀ R k y) (norm_nonneg _)
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hb1 hb2 hb3 hC₀_1 hC₀_2 hzy
          (hu_low y (hsub34 hy))))
    rwa [show A ^ (2 * (1 : ℝ))⁻¹ = √C₀ * R ^ (-(1 / (q - 1))) by
      dsimp [A]; rw [mul_rpow_mul hC₀_pos.le hR.le, Real.sqrt_eq_rpow]; congr 2 <;> ring] at hbd
  refine ⟨@hpart1, fun {p q} hpq ↦
    ⟨g2LargeConst N p q, g2LargeConst_pos hN hpq, fun {M u} hu hlow ↦ ?_⟩⟩
  obtain ⟨_, hq1⟩ := one_lt_of_inG2 hN hpq
  obtain ⟨C, hC_pos, hC⟩ := hpart1 hu.M_pos hq1
  exact liouville_of_inv_rpow hN (by positivity : 0 < 1 / (q - 1)) hu fun x₀ ↦
    ⟨C, hC_pos, fun hΩ hx₀ ↦ hC hpq hΩ (hu.mono le_top) (fun y _ ↦ hlow y) x₀ hx₀⟩

/-- Per-`(p, q)` projection of **Theorem `them:p>,q>`** quantifying `∃ c(N, p, q) > 0` outside
`∀ M > 0` for both the interior gradient estimate and Liouville nonexistence on `ℝ^N`. -/
theorem theorem_G2_per_pq {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG2 N p q) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {M : ℝ}, 0 < M → ∃ C : ℝ, 0 < C ∧
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
          (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖∇ u x‖ ≤ C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(1 / (q - 1)))) ∧
      (∀ {M : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}, IsWeakSolutionEq1 N M p q ⊤ u →
        (∀ x, c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) → False) := by
  obtain ⟨_, hq1⟩ := one_lt_of_inG2 hN hpq
  obtain ⟨h1, _⟩ := theorem_G2 hN
  refine ⟨g2LargeConst N p q, g2LargeConst_pos hN hpq,
    fun hM ↦ let ⟨C, hC, hbd⟩ := h1 hM hq1; ⟨C, hC, @hbd p hpq⟩, fun {M u} hu hlow ↦ ?_⟩
  obtain ⟨C, hC_pos, hbd⟩ := h1 hu.M_pos hq1
  exact liouville_of_inv_rpow hN (by positivity : 0 < 1 / (q - 1)) hu fun x₀ ↦
    ⟨C, hC_pos, fun hΩ hx₀ ↦ hbd hpq hΩ (hu.mono le_top) (fun y _ ↦ hlow y) x₀ hx₀⟩

end RegionG2

section RegionG3

private lemma G3_gamma_bounds {N : ℕ} (hN : 2 ≤ N) {γ : ℝ}
    (hγ : (4 * ((N : ℝ) - 1) + 4) ^ 2 ≤ γ) :
    let t := γ ^ (-((1 : ℝ) / 2));
    1 < γ ∧ 0 < t ∧ t ≤ 1 / 8 ∧ 2 * ((N : ℝ) - 1) * t ≤ 1 / 2 ∧ t ^ 2 = γ⁻¹ ∧
      -2 * (γ - 1) + 2 * (1 - (N : ℝ) + 3 * γ ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1) ≤ 0 ∧
      (1 : ℝ) / 2 ≤ 1 - 2 * t := by
  intro t; have hN1_ge1 := one_le_dim_sub_one hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hγ_ge64 : 64 ≤ γ := by nlinarith
  have hγ_pos : 0 < γ := by linarith
  have hhalf_ge : 4 * ((N : ℝ) - 1) + 4 ≤ γ ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) hγ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [rpow_sq_half (by linarith)] at h1
  have hmul_id : t * γ ^ ((1 : ℝ) / 2) = 1 := by
    dsimp [t]; rw [← Real.rpow_add hγ_pos, neg_add_cancel, Real.rpow_zero]
  have ht_le8 : t ≤ 1 / 8 := by
    rw [show t = (γ ^ ((1 : ℝ) / 2))⁻¹ from Real.rpow_neg hγ_pos.le _,
      show (1 : ℝ) / 8 = 8⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (by linarith)
  have hNt : 2 * ((N : ℝ) - 1) * t ≤ 1 / 2 := by
    have h2 : 4 * ((N : ℝ) - 1) * t ≤ 1 := calc
      4 * ((N : ℝ) - 1) * t ≤ γ ^ ((1 : ℝ) / 2) * t := by gcongr; linarith
      _ = 1 := by rw [mul_comm, hmul_id]
    linarith
  have hv11_neg :
      -2 * (γ - 1) + 2 * (1 - (N : ℝ) + 3 * γ ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1) ≤ 0 := by
    have h3 : 3 * γ ^ ((1 : ℝ) / 2) ≤ γ * ((N : ℝ) - 1) := calc
      3 * γ ^ ((1 : ℝ) / 2) ≤ γ ^ ((1 : ℝ) / 2) * γ ^ ((1 : ℝ) / 2) := by gcongr; linarith
      _ = γ := by rw [← Real.rpow_add hγ_pos, add_halves, Real.rpow_one]
      _ ≤ γ * ((N : ℝ) - 1) := le_mul_of_one_le_right hγ_pos.le hN1_ge1
    exact nonpos_of_mul_nonpos_left (by
      rw [show (-2 * (γ - 1) + 2 * (1 - (N : ℝ) + 3 * γ ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1)) *
          ((N : ℝ) - 1) = 2 * (3 * γ ^ ((1 : ℝ) / 2) - γ * ((N : ℝ) - 1)) by
        field_simp [hN1_pos.ne']; ring]; linarith) hN1_pos
  exact ⟨by linarith, Real.rpow_pos_of_pos hγ_pos _, ht_le8, hNt,
    by dsimp [t]; rw [sq_rpow hγ_pos.le, show 2 * -((1 : ℝ) / 2) = -1 by ring, Real.rpow_neg_one],
    hv11_neg, by linarith⟩

private lemma G3_absorb_w2_u2p2 {N : ℕ} (hN : 2 ≤ N) {t w₀ u₀ : ℝ}
    (ht_pos : 0 < t) (ht_le8 : t ≤ 1 / 8) (hNt : 2 * ((N : ℝ) - 1) * t ≤ 1 / 2)
    (hw₀ : 0 ≤ w₀) (hu₀ : 0 ≤ u₀) :
    2 * (1 - (3 / 2 : ℝ) * t) * u₀ * w₀ ≤
      (1 - t - 2 * ((N : ℝ) - 1) * t ^ 2) * w₀ ^ 2 + (1 - t) * u₀ ^ 2 := by
  let A := 1 - t - 2 * ((N : ℝ) - 1) * t ^ 2; let B := 1 - t
  have hA_pos : 0 < A := by
    have h1 := mul_le_mul hNt ht_le8 ht_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith [show 2 * ((N : ℝ) - 1) * t * t = 2 * ((N : ℝ) - 1) * t ^ 2 by ring]
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hpoly : (1 - (3 / 2 : ℝ) * t) ^ 2 ≤ A * B := by
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := le_trans zero_le_one (one_le_dim_sub_one hN)
    rw [show A * B = (1 - (3 / 2 : ℝ) * t) ^ 2 + t * (1 - (5 / 4 : ℝ) * t -
        2 * ((N : ℝ) - 1) * t + 2 * ((N : ℝ) - 1) * t ^ 2) by dsimp [A, B]; ring]
    linarith [mul_nonneg ht_pos.le (show 0 ≤ 1 - (5 / 4 : ℝ) * t - 2 * ((N : ℝ) - 1) * t +
      2 * ((N : ℝ) - 1) * t ^ 2 by linarith [show 0 ≤ 2 * ((N : ℝ) - 1) * t ^ 2 by positivity])]
  have hsqrt := Real.le_sqrt_of_sq_le hpoly
  have hsq : 0 ≤ (√A * w₀ - √B * u₀) ^ 2 := sq_nonneg _
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le,
    show 2 * (√A * w₀) * (√B * u₀) = 2 * (√A * √B) * u₀ * w₀ by ring,
    ← Real.sqrt_mul hA_pos.le B] at hsq
  exact (by gcongr : 2 * (1 - (3 / 2 : ℝ) * t) * u₀ * w₀ ≤ 2 * √(A * B) * u₀ * w₀).trans
    (by linarith)

/-- **Lemma `lem:ieqp<`** (TeX lines 1076–1126): uniform orthogonal-frame differential inequality
for `f(s) = -exp(s)` and `γ ≥ (4(N - 1) + 4)^2`. -/
theorem lem_G3_ineq {N : ℕ} (hN : 2 ≤ N) {p q γ : ℝ}
    (hγ : (4 * ((N : ℝ) - 1) + 4) ^ 2 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {M : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
      {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} {k : ℕ},
      IsWeakSolutionEq1 N M p q Ω u → 0 < R → ball x₀ (3 * R / 4) ⊆ Ω → 1 ≤ k →
      x ∈ ball x₀ (3 * R / 4) → 0 < ‖∇ (fun y ↦ Real.log (u y)) x‖ ^ 2 →
      (let f : ℝ → ℝ := fun s ↦ -Real.exp s;
      let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.log (u y);
      let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2;
      let η := etaCutoff x₀ R k;
      w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
        2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * u x ^ (q - 1) * w x ^ ((q + 2) / 2) *
            η x +
          2 * γ * (p - ((N : ℝ) + 3) / ((N : ℝ) - 1) +
            3 / ((N : ℝ) - 1) * γ ^ (-((1 : ℝ) / 2))) * u x ^ (p - 1) * w x * η x -
          w x ^ 2 * η x -
          γ * M ^ 2 / (2 * ((N : ℝ) - 1)) * u x ^ (2 * q - 2) * w x ^ q * η x +
          2 * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
          C * ((η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 +
            (η x) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2)) := by
  obtain ⟨hγ_gt1, ht_pos, ht_le8, hNt, ht2, hv11_neg, hhalf_t⟩ := G3_gamma_bounds hN hγ
  obtain ⟨C, hC_pos, he1⟩ := lem_e1 hN (q := q) hγ_gt1.le
  refine ⟨C, hC_pos, ?_⟩; intro M Ω u x₀ x R k hu hR hsub hk hx hw_pos f v w η
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := lt_of_lt_of_le zero_lt_one (one_le_dim_sub_one hN)
  have hxΩ := hsub hx; have hu_pos : 0 < u x := hu.pos x hxΩ
  have hv_grad_eq := ((grad_log_eq_and_c1 hu.contDiffOn hu.pos).2 x hxΩ).1
  have hx_compl : x ∈ (openComplementGradZero u hu.contDiffOn : Set _) := ⟨hxΩ, fun h0 ↦ by
    rw [hv_grad_eq, h0, smul_zero, norm_zero] at hw_pos
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]⟩
  have hreg := contDiffOn_three_compl_gradZero hu
  have hcompl_open := (openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds hx_compl
  have hv_c3 : ContDiffAt ℝ 3 v x :=
    (Real.contDiffAt_log.2 hu_pos.ne').comp x (hreg.1.contDiffAt hcompl_open)
  have huv_nhds : u =ᶠ[𝓝 x] fun y ↦ -f (v y) := eventually_of_mem (Ω.isOpen.mem_nhds hxΩ)
    fun y hy ↦ by dsimp [f, v]; rw [neg_neg, Real.exp_log (hu.pos y hy)]
  have hf_d1 : deriv f = f := funext fun s ↦ (Real.hasDerivAt_exp s).neg.deriv
  have hf_d2 : deriv (deriv f) = f := by rw [hf_d1, hf_d1]
  have hf_d12 : deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) = 0 := by
    rw [show (fun s ↦ deriv (deriv f) s / deriv f s) = fun _ ↦ (1 : ℝ) from funext fun s ↦ by
      rw [hf_d2, hf_d1, div_self (neg_ne_zero.2 (Real.exp_pos s).ne')], deriv_const]
  have hnegf : -f (v x) = u x := by dsimp [f, v]; rw [neg_neg, Real.exp_log hu_pos]
  have hf'_val : deriv f (v x) = -u x := by rw [hf_d1]; linarith [hnegf]
  have hf''_val : deriv (deriv f) (v x) = -u x := by rw [hf_d2, ← hf_d1, hf'_val]
  have hη_pos := etaCutoff_pos_of_mem_ball hR k hx
  have hbase := he1 hu.M_pos.le hu_pos Real.contDiff_exp.neg.contDiffAt
    (by rw [hf'_val]; linarith) hv_c3 huv_nhds
    (eventually_of_mem hcompl_open fun y hy ↦ hreg.2 y hy)
    (((contDiffOn_etaCutoff hR k).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))
    hη_pos hw_pos
  dsimp only at hbase
  have habsf' : |deriv f (v x)| = u x := by rw [hf'_val, abs_neg, abs_of_pos hu_pos]
  have hr13 : deriv (deriv f) (v x) * u x / deriv f (v x) ^ 2 = -1 ∧
      deriv (deriv f) (v x) / deriv f (v x) = 1 :=
    ⟨by rw [hf'_val, hf''_val]; field_simp [hu_pos.ne'],
      by rw [hf'_val, hf''_val, div_self (by linarith)]⟩
  have hr2 : |deriv f (v x)| ^ (q - 2) * deriv (deriv f) (v x) = -(u x ^ (q - 1)) := by
    rw [habsf', hf''_val, mul_neg, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hu_pos,
      Real.rpow_one]
  have hr4 : (-f (v x)) ^ (2 * p) / deriv f (v x) ^ 2 = u x ^ (2 * p - 2) := by
    rw [hnegf, hf'_val, neg_sq, ← Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le,
      ← Real.rpow_add hu_pos]; congr 1
  change (‖∇ v x‖ ^ 2) ^ (1 - γ) * ellipticOp (driftVec M q 0 f v)
      (fun y ↦ (‖∇ v y‖ ^ 2) ^ γ * η y) x ≤ _ at hbase
  rw [hf_d12, hr13.1, hr13.2, hr4, mul_assoc _ (|deriv f (v x)| ^ (q - 2)) (deriv (deriv f) (v x)),
    hr2, habsf'] at hbase
  let t := γ ^ (-((1 : ℝ) / 2))
  have hv11_drop : γ * (-2 * (γ - 1) + 2 * (1 - (N : ℝ) + 3 * γ ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1)) *
      ⟪fderiv ℝ (∇ v) x (‖∇ v x‖⁻¹ • ∇ v x), ‖∇ v x‖⁻¹ • ∇ v x⟫_ℝ ^ 2 * η x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) hv11_neg) (sq_nonneg _)) hη_pos.le
  have hM2_bound : -(γ * (1 - 2 * t) / ((N : ℝ) - 1) * M ^ 2 * u x ^ (2 * q - 2) * w x ^ q *
        η x) ≤ -(γ * M ^ 2 / (2 * ((N : ℝ) - 1)) * u x ^ (2 * q - 2) * w x ^ q * η x) := by
    have h1 : γ * M ^ 2 / (2 * ((N : ℝ) - 1)) ≤ γ * (1 - 2 * t) / ((N : ℝ) - 1) * M ^ 2 := by
      rw [show γ * M ^ 2 / (2 * ((N : ℝ) - 1)) = γ * (1 / 2 : ℝ) / ((N : ℝ) - 1) * M ^ 2 by
        field_simp [hN1_pos.ne']]
      gcongr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) hη_pos.le)
  have habs_w : 2 * (1 - (3 / 2 : ℝ) * t) * u x ^ (p - 1) * w x ≤
      (1 - t - 2 * ((N : ℝ) - 1) * t ^ 2) * w x ^ 2 + (1 - t) * u x ^ (2 * p - 2) := by
    rw [← show (u x ^ (p - 1)) ^ 2 = u x ^ (2 * p - 2) by rw [sq_rpow hu_pos.le]; congr 1; ring]
    exact G3_absorb_w2_u2p2 hN ht_pos ht_le8 hNt hw_pos.le (Real.rpow_nonneg hu_pos.le _)
  have habs_sc := mul_le_mul_of_nonneg_left habs_w (by positivity : 0 ≤ 2 * γ / ((N : ℝ) - 1) * η x)
  have hlhs_eq : (-(2 * γ * (1 - t) / ((N : ℝ) - 1)) + 3) * w x ^ 2 * η x -
        2 * γ * (1 - t) / ((N : ℝ) - 1) * u x ^ (2 * p - 2) * η x =
      -w x ^ 2 * η x - (2 * γ / ((N : ℝ) - 1) * η x) *
        ((1 - t - 2 * ((N : ℝ) - 1) * t ^ 2) * w x ^ 2 + (1 - t) * u x ^ (2 * p - 2)) := by
    rw [ht2]; field_simp [hN1_pos.ne', hγ_gt1.ne']; ring
  have hup_eq : 2 * γ * (p + ((N : ℝ) + 1) / ((N : ℝ) - 1) * -1) * u x ^ (p - 1) * w x * η x -
        (2 * γ / ((N : ℝ) - 1) * η x) * (2 * (1 - (3 / 2 : ℝ) * t) * u x ^ (p - 1) * w x) =
      2 * γ * (p - ((N : ℝ) + 3) / ((N : ℝ) - 1) + 3 / ((N : ℝ) - 1) * t) *
        u x ^ (p - 1) * w x * η x := by field_simp [hN1_pos.ne']; ring
  change w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤ _
  simp only [mul_zero, zero_mul, add_zero, one_pow, abs_one, mul_one] at hbase
  linarith [hbase, hv11_drop, hM2_bound, habs_sc, hlhs_eq, hup_eq,
    show -(2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * -(u x ^ (q - 1)) *
        w x ^ ((q + 2) / 2) * η x) =
      2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * u x ^ (q - 1) *
        w x ^ ((q + 2) / 2) * η x by ring]

private lemma rpow_prod_eq {w₀ η₀ A B P C : ℝ} (hw₀ : 0 < w₀) (hη₀ : 0 < η₀)
    (hA : A * P = C) (hB : B * P = 1) : (w₀ ^ A * η₀ ^ B) ^ P = w₀ ^ C * η₀ := by
  rw [mul_rpow_mul (by positivity) hη₀.le, ← Real.rpow_mul hw₀.le, hA, hB, Real.rpow_one]

private lemma G3_neg_rhs_of_gt {γ C₁ Cη : ℝ} (hγ : 1 < γ) (hC₁ : 0 < C₁) (hCη : 0 < Cη) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R w₀ η₀ gη d2η : ℝ},
      0 < R → 0 < w₀ → 0 < η₀ → η₀ ≤ 1 → 0 ≤ gη → 0 ≤ d2η →
      gη ≤ Cη * R⁻¹ * η₀ ^ ((2 * γ + 1) / (2 * γ + 2)) →
      d2η ≤ Cη * R⁻¹ ^ 2 * η₀ ^ ((2 * γ + 1) / (2 * γ + 2)) →
      (4 * K) ^ (γ / (γ + 1)) * R ^ (-2 * γ) < w₀ ^ γ * η₀ →
      -w₀ ^ (γ + 1) * η₀ + 2 * w₀ ^ (γ + 1 / 2) * gη +
        C₁ * w₀ ^ (γ - 1) * (η₀ ^ (-3 : ℝ) * gη ^ 4 + η₀ ^ (-1 : ℝ) * d2η ^ 2) < 0 := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ; have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  have hpos : 0 < 2 * γ + 1 ∧ 0 < 2 * γ + 2 ∧ 0 < γ + 1 := ⟨by linarith, by linarith, by linarith⟩
  let a := (2 * γ + 1) / (2 * γ + 2); let p₁ := (2 * γ + 2) / (2 * γ + 1); let q₁ := 2 * γ + 2
  have hp₁ : p₁.HolderConjugate q₁ := (Real.holderConjugate_iff).2 ⟨(lt_div_iff₀ hpos.1).2
    (by linarith), by dsimp [p₁, q₁]; field_simp [hpos.1.ne', hpos.2.1.ne']; ring⟩
  let K₁ := (2 * Cη * ((1 / 4 : ℝ) * p₁) ^ (-p₁⁻¹)) ^ q₁ / q₁
  let p₂ := (γ + 1) / (γ - 1); let q₂ := (γ + 1) / 2
  have hp₂ : p₂.HolderConjugate q₂ := (Real.holderConjugate_iff).2 ⟨(lt_div_iff₀ hγ1_pos).2
    (by linarith), by dsimp [p₂, q₂]; field_simp [hγ1_pos.ne', hpos.2.2.ne']; ring⟩
  let K₂ := (C₁ * (Cη ^ 4 + Cη ^ 2) * ((1 / 4 : ℝ) * p₂) ^ (-p₂⁻¹)) ^ q₂ / q₂
  let K := K₁ + K₂
  refine ⟨K, add_pos (by positivity) (by positivity), fun {R w₀ η₀ gη d2η}
      hR hw₀ hη₀ hη₁ hgη hd2η hbd1 hbd2 hz_gt ↦ ?_⟩
  have hy1 := weighted_young hp₁ (by norm_num : (0 : ℝ) < 1 / 4) (by positivity) (by positivity)
    (inv_nonneg.2 hR.le) (C₀ := 2 * Cη) (X := w₀ ^ (γ + 1 / 2) * η₀ ^ a) (Y := R⁻¹)
  rw [rpow_prod_eq (C := γ + 1) hw₀ hη₀ (by dsimp [p₁]; field_simp [hpos.1.ne'])
      (by dsimp [a, p₁]; field_simp [hpos.1.ne', hpos.2.1.ne']),
    show (R⁻¹) ^ q₁ = R ^ (-(2 * γ + 2)) by rw [← Real.rpow_neg_one R, ← Real.rpow_mul hR.le,
      show (-1 : ℝ) * q₁ = -(2 * γ + 2) by dsimp [q₁]; ring]] at hy1
  have ht1 : 2 * w₀ ^ (γ + 1 / 2) * gη ≤
      (1 / 4 : ℝ) * (w₀ ^ (γ + 1) * η₀) + K₁ * R ^ (-(2 * γ + 2)) := by
    have hmul : 2 * w₀ ^ (γ + 1 / 2) * gη ≤ 2 * w₀ ^ (γ + 1 / 2) * (Cη * R⁻¹ * η₀ ^ a) := by
      gcongr
    dsimp [K₁]; linarith
  have hy2 := weighted_young hp₂ (by norm_num : (0 : ℝ) < 1 / 4) (by positivity) (by positivity)
    (pow_nonneg (inv_nonneg.2 hR.le) 4) (C₀ := C₁ * (Cη ^ 4 + Cη ^ 2))
    (X := w₀ ^ (γ - 1) * η₀ ^ ((γ - 1) / (γ + 1))) (Y := R⁻¹ ^ 4)
  rw [rpow_prod_eq (C := γ + 1) hw₀ hη₀ (by dsimp [p₂]; field_simp [hγ1_pos.ne'])
      (by dsimp [p₂]; field_simp [hγ1_pos.ne', hpos.2.2.ne']),
    show (R⁻¹ ^ 4) ^ q₂ = R ^ (-(2 * γ + 2)) by rw [← Real.rpow_natCast R⁻¹ 4,
      ← Real.rpow_neg_one R, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le,
      show (-1 : ℝ) * ((4 : ℕ) : ℝ) * q₂ = -(2 * γ + 2) by dsimp [q₂]; ring]] at hy2
  have hgη4 : η₀ ^ (-3 : ℝ) * gη ^ 4 ≤ Cη ^ 4 * R⁻¹ ^ 4 * η₀ ^ ((γ - 1) / (γ + 1)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgη hbd1 4) (by positivity)).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (η₀ ^ a) 4, ← Real.rpow_mul hη₀.le,
      mul_left_comm (η₀ ^ (-3 : ℝ)), ← Real.rpow_add hη₀]
    congr 2; push_cast; dsimp [a]; field_simp [hpos.2.1.ne', hpos.2.2.ne']; ring
  have hd2η2 : η₀ ^ (-1 : ℝ) * d2η ^ 2 ≤ Cη ^ 2 * R⁻¹ ^ 4 * η₀ ^ ((γ - 1) / (γ + 1)) := by
    have h2 : η₀ ^ (-1 + 2 * a) ≤ η₀ ^ ((γ - 1) / (γ + 1)) := by
      refine Real.rpow_le_rpow_of_exponent_ge hη₀ hη₁ ?_
      rw [show -1 + 2 * a = γ / (γ + 1) by
          dsimp [a]; field_simp [hpos.2.1.ne', hpos.2.2.ne']; ring,
        div_le_div_iff_of_pos_right hpos.2.2]; linarith
    refine ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd2η hbd2 2) (by positivity)).trans_eq
      ?_).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [mul_pow, mul_pow, ← pow_mul, sq_rpow hη₀.le, mul_left_comm (η₀ ^ (-1 : ℝ)),
      ← Real.rpow_add hη₀]
  have ht2 : C₁ * w₀ ^ (γ - 1) * (η₀ ^ (-3 : ℝ) * gη ^ 4 + η₀ ^ (-1 : ℝ) * d2η ^ 2) ≤
      (1 / 4 : ℝ) * (w₀ ^ (γ + 1) * η₀) + K₂ * R ^ (-(2 * γ + 2)) := by
    have hsum : C₁ * w₀ ^ (γ - 1) * (η₀ ^ (-3 : ℝ) * gη ^ 4 + η₀ ^ (-1 : ℝ) * d2η ^ 2) ≤
        C₁ * (Cη ^ 4 + Cη ^ 2) * (w₀ ^ (γ - 1) * η₀ ^ ((γ - 1) / (γ + 1))) * R⁻¹ ^ 4 :=
      (mul_le_mul_of_nonneg_left (add_le_add hgη4 hd2η2) (by positivity)).trans_eq (by ring)
    dsimp [K₂]; linarith
  have hz_pow : (4 * K) * R ^ (-(2 * γ + 2)) < w₀ ^ (γ + 1) * η₀ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hz_gt (by positivity : 0 < (γ + 1) / γ)
    rw [mul_rpow_mul (by positivity) hR.le, ← Real.rpow_mul (by positivity),
      show γ / (γ + 1) * ((γ + 1) / γ) = 1 by field_simp [hγ_pos.ne', hpos.2.2.ne'],
      Real.rpow_one, show -2 * γ * ((γ + 1) / γ) = -(2 * γ + 2) by
        field_simp [hγ_pos.ne']] at h1
    have hη_pow : η₀ ^ ((γ + 1) / γ) ≤ η₀ := (Real.rpow_le_rpow_of_exponent_ge hη₀ hη₁
      ((le_div_iff₀ hγ_pos).2 (by linarith))).trans_eq (Real.rpow_one η₀)
    have hz_le : (w₀ ^ γ * η₀) ^ ((γ + 1) / γ) ≤ w₀ ^ (γ + 1) * η₀ := by
      rw [Real.mul_rpow (by positivity) hη₀.le, ← Real.rpow_mul hw₀.le,
        mul_div_cancel₀ _ hγ_pos.ne']; gcongr
    linarith
  dsimp [K] at hz_pow; linarith [(by positivity : 0 < K * R ^ (-(2 * γ + 2)))]

/-- **Theorem `them:p,q<n+3,n+1`** (TeX lines 419–425, 1128–1167): universal interior
gradient estimate `|∇u(x)| / u(x) ≤ C(N, p, q) dist(x, ∂Ω)^{-1}` (with `C` independent of `M`)
and Liouville nonexistence on `ℝ^N` for positive weak solutions in `G_3`. -/
theorem theorem_G3 {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG3 N p q) :
    (∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ‖∇ u x‖ / u x ≤ C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-1 : ℝ)) ∧
    (∀ {M : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}, IsWeakSolutionEq1 N M p q ⊤ u → False) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := lt_of_lt_of_le zero_lt_one (one_le_dim_sub_one hN)
  let δ := ((N : ℝ) + 3) / ((N : ℝ) - 1) - p; have hδ : 0 < δ := sub_pos.2 hpq.1
  let γ : ℝ := max ((4 * ((N : ℝ) - 1) + 4) ^ 2) ((3 / (((N : ℝ) - 1) * δ)) ^ 2)
  have hγ_ge0 : (4 * ((N : ℝ) - 1) + 4) ^ 2 ≤ γ := le_max_left _ _
  have hγ_gt1 := (G3_gamma_bounds hN hγ_ge0).1; have hγ_pos := zero_lt_one.trans hγ_gt1
  have hp_neg : p - ((N : ℝ) + 3) / ((N : ℝ) - 1) +
      3 / ((N : ℝ) - 1) * γ ^ (-((1 : ℝ) / 2)) ≤ 0 := by
    have hhalf := Real.rpow_le_rpow (sq_nonneg _) (le_max_right _ _ : _ ≤ γ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2); rw [rpow_sq_half (by positivity)] at hhalf
    have hinv : γ ^ (-((1 : ℝ) / 2)) ≤ (((N : ℝ) - 1) * δ) / 3 := (Real.rpow_neg hγ_pos.le
      _).trans_le ((inv_anti₀ (by positivity) hhalf).trans_eq (inv_div 3 _))
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 3 / ((N : ℝ) - 1))
    rw [show 3 / ((N : ℝ) - 1) * (((N : ℝ) - 1) * δ / 3) = δ by field_simp [hN1_pos.ne']] at hmul
    linarith
  have hq_neg : q - ((N : ℝ) + 1) / ((N : ℝ) - 1) < 0 := sub_neg.2 hpq.2
  obtain ⟨C₁, hC₁, hineq⟩ := lem_G3_ineq hN (p := p) (q := q) hγ_ge0
  let a := (2 * γ + 1) / (2 * γ + 2); let k : ℕ := Nat.ceil (2 / (1 - a)) + 1
  obtain ⟨hk1, hk_bound⟩ := hk_bound_of_lt_one (a := a) ((div_lt_one (by linarith)).2 (by linarith))
  obtain ⟨Cη, hCη, hη_bounds⟩ := etaCutoff_bounds (N := N) (by positivity : 0 ≤ a) hk_bound
  obtain ⟨K, hK_pos, hK_neg⟩ := G3_neg_rhs_of_gt hγ_gt1 hC₁ hCη
  let C : ℝ := (4 * K) ^ (1 / (2 * γ + 2)); have hC_pos : 0 < C := by positivity
  have hp_c : 2 * γ * (p - ((N : ℝ) + 3) / ((N : ℝ) - 1) +
      3 / ((N : ℝ) - 1) * γ ^ (-((1 : ℝ) / 2))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hp_neg
  have hpart1 : ∀ {M : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
      {u : EuclideanSpace ℝ (Fin N) → ℝ}, Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
      ∀ x ∈ (Ω : Set _), ‖∇ u x‖ / u x ≤ C * infDist x (Ω : Set _)ᶜ ^ (-1 : ℝ) := by
    intro M Ω u hΩ hu x₀ hx₀
    obtain ⟨hR, hsub34, _⟩ := ball_of_infDist_pos hΩ hx₀
    let R := infDist x₀ (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ
    let f : ℝ → ℝ := fun s ↦ -Real.exp s
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.log (u y)
    let A : ℝ := (4 * K) ^ (γ / (γ + 1)) * R ^ (-2 * γ)
    obtain ⟨hv_c1, hv_prop⟩ := grad_log_eq_and_c1 hu.contDiffOn hu.pos
    have hreg := contDiffOn_three_compl_gradZero hu
    have hbd := ball_superlevel_bound hΩ hv_c1 (fun y hy hne ↦ by
      have hne_u : ∇ u y ≠ 0 := fun h0 ↦ hne (by rw [(hv_prop y hy).1, h0, smul_zero])
      exact (Real.contDiffAt_log.2 (hu.pos y hy).ne').comp y (hreg.1.contDiffAt
        ((openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds ⟨hy, hne_u⟩)))
      (H := driftVec M q 0 f v) hγ_pos (by positivity : 0 < A) hx₀ hk1
      (fun y hy hw_pos hzy ↦ by
        let w : EuclideanSpace ℝ (Fin N) → ℝ := fun t ↦ ‖∇ v t‖ ^ 2; let η := etaCutoff x₀ R k
        let tail := (η y) ^ (-3 : ℝ) * ‖∇ η y‖ ^ 4 +
          (η y) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) y).hilbertSchmidtNorm ^ 2
        have hη_pos := etaCutoff_pos_of_mem_ball hR k hy
        have hu_pos_y := hu.pos y (hsub34 hy); have hM_nn : 0 ≤ M := hu.M_pos.le
        have ht_q : 2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * u y ^ (q - 1) *
            w y ^ ((q + 2) / 2) * η y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq_neg.le) (by positivity))
            (by positivity)) hη_pos.le
        have ht_p : 2 * γ * (p - ((N : ℝ) + 3) / ((N : ℝ) - 1) +
            3 / ((N : ℝ) - 1) * γ ^ (-((1 : ℝ) / 2))) * u y ^ (p - 1) * w y * η y ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hp_c (by positivity)) hw_pos.le) hη_pos.le
        have hdiv : w y ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun t ↦ w t ^ γ * η t) y ≤
            -w y ^ 2 * η y + 2 * w y ^ ((3 : ℝ) / 2) * ‖∇ η y‖ + C₁ * tail := by
          linarith [hineq hu hR hsub34 hk1 hy hw_pos, ht_q, ht_p, show 0 ≤ γ * M ^ 2 /
            (2 * ((N : ℝ) - 1)) * u y ^ (2 * q - 2) * w y ^ q * η y by positivity]
        have hm := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hw_pos.le (γ - 1))
        rw [← mul_assoc, ← Real.rpow_add hw_pos, show γ - 1 + (1 - γ) = 0 by ring,
          Real.rpow_zero, one_mul] at hm
        have hop_le : ellipticOp (driftVec M q 0 f v) (fun t ↦ w t ^ γ * η t) y ≤
            -w y ^ (γ + 1) * η y + 2 * w y ^ (γ + 1 / 2) * ‖∇ η y‖ + C₁ * w y ^ (γ - 1) * tail := by
          have h2 : w y ^ (γ - 1) * w y ^ 2 = w y ^ (γ + 1) := by
            rw [← Real.rpow_two, ← Real.rpow_add hw_pos]; congr 1; ring
          have h3 : w y ^ (γ - 1) * w y ^ ((3 : ℝ) / 2) = w y ^ (γ + 1 / 2) := by
            rw [← Real.rpow_add hw_pos]; congr 1; ring
          linarith [hm, show w y ^ (γ - 1) * (-w y ^ 2 * η y + 2 * w y ^ ((3 : ℝ) / 2) * ‖∇ η y‖ +
              C₁ * tail) = -w y ^ (γ + 1) * η y + 2 * w y ^ (γ + 1 / 2) * ‖∇ η y‖ +
              C₁ * w y ^ (γ - 1) * tail by rw [← h2, ← h3]; ring]
        obtain ⟨hb1, hb2, _⟩ := hη_bounds x₀ hR hy
        exact hop_le.trans_lt (hK_neg hR hw_pos hη_pos (etaCutoff_le_one x₀ R k y) (norm_nonneg _)
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hb1 hb2 hzy))
    have hA_eq : A ^ (2 * γ)⁻¹ = C * R ^ (-1 : ℝ) := by
      dsimp [A, C]; rw [mul_rpow_mul (by positivity) hR.le, ← Real.rpow_mul (by positivity),
        show γ / (γ + 1) * (2 * γ)⁻¹ = 1 / (2 * γ + 2) from by
          field_simp [hγ_pos.ne', show γ + 1 ≠ 0 by linarith],
        show -2 * γ * (2 * γ)⁻¹ = (-1 : ℝ) from by field_simp [hγ_pos.ne']]
    rw [hA_eq] at hbd; rwa [(hv_prop x₀ hx₀).2] at hbd
  refine ⟨⟨C, hC_pos, @hpart1⟩, fun {M u} hu ↦ liouville_of_inv_rpow hN zero_lt_one hu fun x₀ ↦ ?_⟩
  have hu_pos0 : 0 < u x₀ := hu.pos x₀ trivial
  refine ⟨C * u x₀, by positivity, fun hΩ hx₀ ↦ ?_⟩
  have hb := mul_le_mul_of_nonneg_right (hpart1 hΩ (hu.mono le_top) x₀ hx₀) hu_pos0.le
  rwa [div_mul_cancel₀ _ hu_pos0.ne', mul_assoc, mul_comm _ (u x₀), ← mul_assoc] at hb

end RegionG3

end Papers.arxiv_2609_13738
