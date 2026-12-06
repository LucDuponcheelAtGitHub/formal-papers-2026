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

public import Papers.arxiv_2609_13738.Defs

import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2609_13738.Cutoff
import Papers.arxiv_2609_13738.DifferentialInequalities
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradient Estimates and Liouville Theorem in Region `G_4` (`arXiv:2609.13738` v1)

This module formalizes Section 3.3 (Proof of Theorem `them:p<=0,q>`, TeX lines 435–441 and
1169–1203) of Liang–Zhang (`arXiv:2609.13738` v1, `CC BY 4.0`), covering the parameter region
`G_4 = {(p, q) | p ≤ 0, q ≥ (N + 1) / (N - 1)}`:

## Main declarations

* `Papers.arxiv_2609_13738.theorem_G4_estimate`: universal interior gradient estimate
  `‖∇u(x)‖ ≤ C(N, M, q) dist(x, ∂Ω)^{-1/(q-1)}` (independent of `p ≤ 0`) on proper open
  domains `Ω ≠ ⊤`.
* `Papers.arxiv_2609_13738.theorem_G4_liouville`: nonexistence of positive weak solutions of
  `-Δu = u^p + M |∇u|^q` on `ℝ^N` for `(p, q) ∈ G_4`.
* `Papers.arxiv_2609_13738.theorem_G4`: combined statement matching `them:p<=0,q>`.

## Source correspondence & formalization notes

* Corresponds to `them:p<=0,q>` (TeX lines 435–441, proof at lines 1169–1203).
* In TeX line 1190, `a = max 0 (2 - q)` produces a negative exponent `(q - 3) / 2 + a = (1 - q) / 2`
  when `1 < q < 2` (which occurs in `G_4` for `N ≥ 4`); we use `a = max 0 ((3 - q) / 2) < 1`
  instead, ensuring `(q - 3) / 2 + a ≥ 0` and `q - 2 + a ≥ (q - 1) / 2 > 0`.
* Boundary control on `sphere x₀ (3 * R / 4)` uses `max_principle_superlevel` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section ParameterAndDomainHelpers

private lemma one_lt_of_le_crit_G4 {N : ℕ} (hN : 2 ≤ N) {q : ℝ}
    (hq : ((N : ℝ) + 1) / ((N : ℝ) - 1) ≤ q) :
    1 < q := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcrit : (1 : ℝ) < ((N : ℝ) + 1) / ((N : ℝ) - 1) := by
    rw [lt_div_iff₀ hN1]
    linarith
  exact lt_of_lt_of_le hcrit hq

private lemma ball_of_infDist_pos {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Ω ≠ ⊤) {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    let R := infDist x₀ (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ;
    0 < R ∧ ball x₀ (3 * R / 4) ⊆ Ω ∧ closedBall x₀ (3 * R / 4) ⊆ Ω := by
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ Set.univ := fun h ↦ hΩ (Opens.ext h)
  have hR := EuclideanGeometry.infDist_compl_pos_of_isOpen Ω.isOpen hΩ_ne hx₀
  have hball := (EuclideanGeometry.ball_subset_iff_le_infDist_compl hΩ_ne x₀ _).2 le_rfl
  exact ⟨hR, (ball_subset_ball (by linarith)).trans hball,
    (closedBall_subset_ball (by linarith)).trans hball⟩

private lemma hk_bound_of_lt_one {a : ℝ} (ha : a < 1) :
    let k : ℕ := Nat.ceil (2 / (1 - a)) + 2
    1 ≤ k ∧ 2 ≤ (1 - a) * (k : ℝ) := by
  intro k
  have h1a : 0 < 1 - a := sub_pos.2 ha
  have h1 : 2 / (1 - a) ≤ (k : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    dsimp [k]
    norm_cast
    omega
  refine ⟨by dsimp [k]; omega, ?_⟩
  calc 2 = (1 - a) * (2 / (1 - a)) := by field_simp [h1a.ne']
    _ ≤ (1 - a) * (k : ℝ) := by gcongr

private lemma inv_rpow_le_of_lt {b e B C_A z R : ℝ} (hb : 0 < b) (hB : 0 < B) (hR : 0 < R)
    (hCA : B ^ (1 / b) ≤ C_A) (hz : C_A * R ^ (-e) < z) :
    z ^ (-b) ≤ B⁻¹ * R ^ (e * b) := by
  have hCA_pos : 0 < C_A := lt_of_lt_of_le (by positivity) hCA
  have h1 : z ^ (-b) ≤ C_A ^ (-b) * R ^ (e * b) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hCA_pos (Real.rpow_pos_of_pos hR (-e)))
      hz.le (neg_nonpos.2 hb.le)
    rwa [Real.mul_rpow hCA_pos.le (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul hR.le, neg_mul_neg] at hpow
  have h2 : C_A ^ (-b) ≤ B⁻¹ := by
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hB (1 / b)) hCA
      (neg_nonpos.2 hb.le)
    rwa [← Real.rpow_mul hB.le, show 1 / b * -b = (-1 : ℝ) from by field_simp [hb.ne'],
      Real.rpow_neg_one] at hpow
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR.le _))

private lemma cutoff_absorb_piece {w₀ η₀ q r s K B T_bd : ℝ} (hw₀ : 0 < w₀) (hη₀ : 0 < η₀)
    (hη₁ : η₀ ≤ 1) (hs : 0 ≤ s) (hK : 0 ≤ K) (hB : K * B ≤ T_bd)
    (hz : (w₀ * η₀) ^ (-r) ≤ B) :
    K * (w₀ ^ (q - r) * η₀ ^ (1 - r + s)) ≤ T_bd * (w₀ ^ q * η₀) := by
  have hηs : η₀ ^ s ≤ 1 := Real.rpow_le_one hη₀.le hη₁ hs
  have hid : w₀ ^ (q - r) * η₀ ^ (1 - r + s) =
      (w₀ ^ q * η₀) * (w₀ * η₀) ^ (-r) * η₀ ^ s := by
    rw [Real.mul_rpow hw₀.le hη₀.le,
      show (w₀ ^ q * η₀) * (w₀ ^ (-r) * η₀ ^ (-r)) * η₀ ^ s =
        (w₀ ^ q * w₀ ^ (-r)) * (η₀ ^ (1 : ℝ) * η₀ ^ (-r) * η₀ ^ s) by
        rw [Real.rpow_one]; ring,
      ← Real.rpow_add hw₀, ← Real.rpow_add hη₀, ← Real.rpow_add hη₀]
    simp only [sub_eq_add_neg, add_assoc]
  rw [hid]
  calc K * ((w₀ ^ q * η₀) * (w₀ * η₀) ^ (-r) * η₀ ^ s)
      ≤ K * ((w₀ ^ q * η₀) * (w₀ * η₀) ^ (-r) * 1) := by gcongr
    _ = (K * (w₀ * η₀) ^ (-r)) * (w₀ ^ q * η₀) := by ring
    _ ≤ (K * B) * (w₀ ^ q * η₀) := by gcongr
    _ ≤ T_bd * (w₀ ^ q * η₀) := by gcongr

end ParameterAndDomainHelpers

section DifferentialInequality

private lemma g4_diff_ineq {N : ℕ} (hN : 2 ≤ N) {M p q : ℝ} (hM : 0 < M)
    (hpq : inG4 N p q) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakSolutionEq1 N M p q Ω u)
    {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} {k : ℕ}
    (hR : 0 < R) (hsub : ball x₀ (3 * R / 4) ⊆ Ω) (hx : x ∈ ball x₀ (3 * R / 4))
    (hw_pos : 0 < ‖∇ u x‖ ^ 2) :
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ u y‖ ^ 2
    let η : EuclideanSpace ℝ (Fin N) → ℝ := etaCutoff x₀ R k
    ellipticOp (driftVec M q 0 (fun s ↦ -s) u) (fun y ↦ w y * η y) x ≤
      -(M ^ 2 / (N : ℝ)) * w x ^ q * η x +
      4 * w x * (η x)⁻¹ * ‖∇ η x‖ ^ 2 +
      M * q * w x ^ ((q + 1) / 2) * ‖∇ η x‖ +
      √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
  intro w η
  have hq1 : 1 < q := one_lt_of_le_crit_G4 hN hpq.2
  have hq_pos : 0 < q := lt_trans zero_lt_one hq1
  have hp0 : p ≤ 0 := hpq.1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  have hu_pos : 0 < u x := hu.pos x (hsub hx)
  have hx_compl : x ∈ (openComplementGradZero u hu.contDiffOn : Set _) :=
    ⟨hsub hx, fun h0 ↦ by simp [h0] at hw_pos⟩
  have hreg := contDiffOn_three_compl_gradZero hu
  have hcompl_open := (openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds hx_compl
  have hu_c3 : ContDiffAt ℝ 3 u x := hreg.1.contDiffAt hcompl_open
  have hf_d1 : ∀ s : ℝ, deriv (fun t : ℝ ↦ -t) s = -1 := fun s ↦ (hasDerivAt_id s).neg.deriv
  have hf_d2 : ∀ s : ℝ, deriv (deriv (fun t : ℝ ↦ -t)) s = 0 := fun s ↦ by
    rw [show deriv (fun t : ℝ ↦ -t) = fun _ ↦ -1 from funext hf_d1, deriv_const]
  have hf_d12 : deriv (fun s ↦ deriv (deriv (fun t : ℝ ↦ -t)) s /
      deriv (fun t : ℝ ↦ -t) s) (u x) = 0 := by simp [hf_d1]
  have hη_pos : 0 < η x := etaCutoff_pos_of_mem_ball hR k hx
  have hL := lem_L_wueta hM.le le_rfl (α := 0) (γ := 1) (f := fun s ↦ -s) hu_pos
    contDiff_id.neg.contDiffAt (by rw [hf_d1]; norm_num) hu_c3
    (Eventually.of_forall fun y ↦ by ring) (eventually_of_mem hcompl_open fun y hy ↦ hreg.2 y hy)
    (((contDiffOn_etaCutoff hR k).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))
    hη_pos.le hw_pos
  dsimp only at hL
  rw [show (fun y ↦ u y ^ (0 : ℝ) * (‖∇ u y‖ ^ 2) ^ (1 : ℝ) * etaCutoff x₀ R k y) =
      fun y ↦ w y * η y from by
      ext y; rw [Real.rpow_zero, Real.rpow_one, one_mul],
    sub_zero, sub_self, Real.rpow_one, Real.rpow_zero, mul_one, hf_d1, hf_d2, hf_d12] at hL
  simp only [abs_neg, abs_one, Real.one_rpow, zero_div, add_zero, sub_zero, mul_zero, zero_mul,
    zero_add, mul_one, one_mul, abs_zero, abs_of_pos hq_pos] at hL
  have hL_div : ellipticOp (driftVec M q 0 (fun s ↦ -s) u) (fun y ↦ w y * η y) x ≤
      (-2 * hessNorm u x ^ 2 * η x - 2 * ⟪∇ w x, ∇ η x⟫_ℝ) +
      2 * p * u x ^ (p - 1) * w x * η x + M * q * w x ^ ((q + 1) / 2) * ‖∇ η x‖ +
      √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
    refine (mul_le_mul_iff_of_pos_left hu_pos).1 ?_
    have hw_pow : w x * w x ^ ((q - 1) / 2) = w x ^ ((q + 1) / 2) := by
      rw [show (q + 1) / 2 = 1 + (q - 1) / 2 by ring, Real.rpow_add hw_pos, Real.rpow_one]
    have hmul_eq : u x * ‖∇ u x‖ ^ 2 * (q * M * (‖∇ u x‖ ^ 2) ^ ((q - 1) / 2)) * ‖∇ η x‖ =
        u x * (M * q * w x ^ ((q + 1) / 2) * ‖∇ η x‖) := by
      rw [← hw_pow]
      dsimp only [w]
      ring
    rw [hmul_eq] at hL
    dsimp only [w, η] at hL ⊢
    linarith [hL]
  have hneg2 := neg_two_hessNorm_sub_two_inner_le (by omega : 0 < N)
    (hu_c3.of_le (by norm_num)) hη_pos
  have hp_le : 2 * p * u x ^ (p - 1) * w x * η x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hp0)
        (Real.rpow_nonneg hu_pos.le _)) hw_pos.le) hη_pos.le
  have hlap_sq : -(N : ℝ)⁻¹ * (-Δ u x) ^ 2 * η x ≤ -(M ^ 2 / (N : ℝ)) * w x ^ q * η x := by
    have hnorm_q : ‖∇ u x‖ ^ q = w x ^ (q / 2) := by
      dsimp only [w]
      rw [← Real.rpow_natCast ‖∇ u x‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (q / 2) = q from by push_cast; ring]
    have hsq_ge : M ^ 2 * w x ^ q ≤ (-Δ u x) ^ 2 := by
      rw [hreg.2 x hx_compl, hnorm_q]
      have h1 : M * w x ^ (q / 2) ≤ u x ^ p + M * w x ^ (q / 2) :=
        le_add_of_nonneg_left (Real.rpow_pos_of_pos hu_pos p).le
      have h2 := sq_le_sq' (by linarith [(by positivity : 0 ≤ M * w x ^ (q / 2)),
        (by positivity : 0 < u x ^ p)]) h1
      rwa [mul_pow, ← Real.rpow_natCast (w x ^ (q / 2)) 2, ← Real.rpow_mul hw_pos.le,
        show (q / 2) * ((2 : ℕ) : ℝ) = q from by push_cast; ring] at h2
    have h3 := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ (N : ℝ)⁻¹ * η x)
    linarith [show (N : ℝ)⁻¹ * η x * (M ^ 2 * w x ^ q) = M ^ 2 / (N : ℝ) * w x ^ q * η x by ring,
      show (N : ℝ)⁻¹ * η x * (-Δ u x) ^ 2 = (N : ℝ)⁻¹ * (-Δ u x) ^ 2 * η x by ring]
  dsimp only [w, η] at hneg2 hlap_sq ⊢
  linarith [hL_div, hneg2, hp_le, hlap_sq]

private lemma g4_neg_rhs_of_gt {N : ℕ} (hN : 2 ≤ N) {M q R Cη C_A w₀ η₀ gη d2η : ℝ}
    (hM : 0 < M) (hq : 1 < q) (hR : 0 < R) (hCη : 0 < Cη)
    (hw₀ : 0 < w₀) (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1)
    (hbd1 : gη ≤ Cη * R⁻¹ * η₀ ^ (max (0 : ℝ) ((3 - q) / 2)))
    (hbd2 : d2η ≤ Cη * R⁻¹ ^ 2 * η₀ ^ (max (0 : ℝ) ((3 - q) / 2)))
    (hbd3 : η₀⁻¹ * gη ^ 2 ≤ Cη * R⁻¹ ^ 2 * η₀ ^ (max (0 : ℝ) ((3 - q) / 2)))
    (hCA_1 : (4 * (N : ℝ) * (4 + √(N : ℝ)) * Cη / M ^ 2) ^ (1 / (q - 1)) ≤ C_A)
    (hCA_2 : (4 * (N : ℝ) * q * Cη / M) ^ (2 / (q - 1)) ≤ C_A)
    (hz_gt : C_A * R ^ (-(2 / (q - 1))) < w₀ * η₀) :
    -(M ^ 2 / (N : ℝ)) * w₀ ^ q * η₀ + 4 * w₀ * η₀⁻¹ * gη ^ 2 +
      M * q * w₀ ^ ((q + 1) / 2) * gη + √(N : ℝ) * w₀ * d2η < 0 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have h4N_pos : 0 < 4 + √(N : ℝ) := by positivity
  set a : ℝ := max 0 ((3 - q) / 2)
  set T : ℝ := w₀ ^ q * η₀
  have hz_e1 : (w₀ * η₀) ^ (-(q - 1)) ≤
      (M ^ 2 / (4 * (N : ℝ) * (4 + √(N : ℝ)) * Cη)) * R ^ 2 := by
    have h1 := inv_rpow_le_of_lt (b := q - 1) (e := 2 / (q - 1))
      (B := 4 * (N : ℝ) * (4 + √(N : ℝ)) * Cη / M ^ 2) hq1 (by positivity) hR hCA_1 hz_gt
    rwa [show 2 / (q - 1) * (q - 1) = (2 : ℝ) from by field_simp [hq1.ne'], Real.rpow_two,
      inv_div] at h1
  have hz_e2 : (w₀ * η₀) ^ (-((q - 1) / 2)) ≤ (M / (4 * (N : ℝ) * q * Cη)) * R := by
    have h1 := inv_rpow_le_of_lt (b := (q - 1) / 2) (e := 2 / (q - 1))
      (B := 4 * (N : ℝ) * q * Cη / M) (by positivity) (by positivity) hR
      (by rwa [show (1 : ℝ) / ((q - 1) / 2) = 2 / (q - 1) by field_simp]) hz_gt
    rwa [show 2 / (q - 1) * ((q - 1) / 2) = (1 : ℝ) from by field_simp [hq1.ne'],
      Real.rpow_one, inv_div] at h1
  have h13 : 4 * w₀ * η₀⁻¹ * gη ^ 2 + √(N : ℝ) * w₀ * d2η ≤ M ^ 2 / (4 * (N : ℝ)) * T := by
    have hp := cutoff_absorb_piece (q := q) (r := q - 1) (s := a + q - 2)
      (K := (4 + √(N : ℝ)) * Cη * R⁻¹ ^ 2)
      (B := (M ^ 2 / (4 * (N : ℝ) * (4 + √(N : ℝ)) * Cη)) * R ^ 2)
      (T_bd := M ^ 2 / (4 * (N : ℝ))) hw₀ hη₀ hη₁
      (by linarith [le_max_right (0 : ℝ) ((3 - q) / 2)]) (by positivity)
      (le_of_eq (by field_simp [hR.ne', hN_pos.ne', h4N_pos.ne', hCη.ne'])) hz_e1
    rw [show q - (q - 1) = 1 by ring, Real.rpow_one,
      show 1 - (q - 1) + (a + q - 2) = a by ring] at hp
    have hterm1 : 4 * w₀ * η₀⁻¹ * gη ^ 2 ≤ 4 * Cη * R⁻¹ ^ 2 * (w₀ * η₀ ^ a) := by
      calc 4 * w₀ * η₀⁻¹ * gη ^ 2 = 4 * w₀ * (η₀⁻¹ * gη ^ 2) := by ring
        _ ≤ 4 * w₀ * (Cη * R⁻¹ ^ 2 * η₀ ^ a) := by gcongr
        _ = 4 * Cη * R⁻¹ ^ 2 * (w₀ * η₀ ^ a) := by ring
    have hterm3 : √(N : ℝ) * w₀ * d2η ≤ √(N : ℝ) * Cη * R⁻¹ ^ 2 * (w₀ * η₀ ^ a) := by
      calc √(N : ℝ) * w₀ * d2η ≤ √(N : ℝ) * w₀ * (Cη * R⁻¹ ^ 2 * η₀ ^ a) := by gcongr
        _ = √(N : ℝ) * Cη * R⁻¹ ^ 2 * (w₀ * η₀ ^ a) := by ring
    calc 4 * w₀ * η₀⁻¹ * gη ^ 2 + √(N : ℝ) * w₀ * d2η
        ≤ 4 * Cη * R⁻¹ ^ 2 * (w₀ * η₀ ^ a) + √(N : ℝ) * Cη * R⁻¹ ^ 2 * (w₀ * η₀ ^ a) :=
          add_le_add hterm1 hterm3
      _ = ((4 + √(N : ℝ)) * Cη * R⁻¹ ^ 2) * (w₀ * η₀ ^ a) := by ring
      _ ≤ M ^ 2 / (4 * (N : ℝ)) * T := hp
  have h2_term : M * q * w₀ ^ ((q + 1) / 2) * gη ≤ M ^ 2 / (4 * (N : ℝ)) * T := by
    have hp := cutoff_absorb_piece (q := q) (r := (q - 1) / 2) (s := a + (q - 3) / 2)
      (K := M * q * Cη * R⁻¹) (B := (M / (4 * (N : ℝ) * q * Cη)) * R)
      (T_bd := M ^ 2 / (4 * (N : ℝ))) hw₀ hη₀ hη₁
      (by linarith [le_max_right (0 : ℝ) ((3 - q) / 2)]) (by positivity)
      (le_of_eq (by field_simp [hR.ne', hN_pos.ne', hq_pos.ne', hCη.ne'])) hz_e2
    rw [show q - (q - 1) / 2 = (q + 1) / 2 by ring,
      show 1 - (q - 1) / 2 + (a + (q - 3) / 2) = a by ring] at hp
    calc M * q * w₀ ^ ((q + 1) / 2) * gη
        ≤ M * q * w₀ ^ ((q + 1) / 2) * (Cη * R⁻¹ * η₀ ^ a) := by gcongr
      _ = (M * q * Cη * R⁻¹) * (w₀ ^ ((q + 1) / 2) * η₀ ^ a) := by ring
      _ ≤ M ^ 2 / (4 * (N : ℝ)) * T := hp
  have hw_pos_term : 0 < (M ^ 2 / (2 * (N : ℝ))) * T := by positivity
  linarith [show -(M ^ 2 / (N : ℝ)) * w₀ ^ q * η₀ +
      (M ^ 2 / (4 * (N : ℝ)) * T + M ^ 2 / (4 * (N : ℝ)) * T) =
      -(M ^ 2 / (2 * (N : ℝ))) * T by dsimp [T]; ring]

end DifferentialInequality

section MainTheorems

/-- Interior gradient estimate part of **Theorem `them:p<=0,q>`** (TeX lines 435–441,
1169–1203) in `G_4`: for `N ≥ 2`, `M > 0`, and `q ≥ (N + 1) / (N - 1)`, there exists
`C = C(N, M, q) > 0` (independent of `p ≤ 0`, `Ω`, `u`, and `x`) such that every positive weak
solution `u` of `-Δu = u^p + M |∇u|^q` on a proper open set `Ω ≠ ⊤` satisfies
`‖∇u(x)‖ ≤ C dist(x, ∂Ω)^{-1/(q-1)}` for all `x ∈ Ω`. -/
theorem theorem_G4_estimate {N : ℕ} (hN : 2 ≤ N) {M q : ℝ} (hM : 0 < M)
    (hq : ((N : ℝ) + 1) / ((N : ℝ) - 1) ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, inG4 N p q →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ‖∇ u x‖ ≤ C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(1 / (q - 1))) := by
  have hq1 : 1 < q := one_lt_of_le_crit_G4 hN hq
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hN
  let a : ℝ := max 0 ((3 - q) / 2)
  obtain ⟨hk1, hk_bound⟩ := hk_bound_of_lt_one (a := a) (max_lt zero_lt_one (by linarith))
  let k : ℕ := Nat.ceil (2 / (1 - a)) + 2
  obtain ⟨Cη, hCη, hη_bounds⟩ := etaCutoff_bounds (N := N) (le_max_left 0 _) hk_bound
  let B₁ : ℝ := 4 * (N : ℝ) * (4 + √(N : ℝ)) * Cη / M ^ 2
  let B₂ : ℝ := 4 * (N : ℝ) * q * Cη / M
  let C_A : ℝ := max (B₁ ^ (1 / (q - 1))) (B₂ ^ (2 / (q - 1)))
  have hCA_1 : B₁ ^ (1 / (q - 1)) ≤ C_A := le_max_left _ _
  have hCA_2 : B₂ ^ (2 / (q - 1)) ≤ C_A := le_max_right _ _
  have hCA_pos : 0 < C_A := lt_of_lt_of_le (by positivity) hCA_1
  refine ⟨√C_A, Real.sqrt_pos.2 hCA_pos, fun {p} hpq {Ω u} hΩ hu x₀ hx₀ ↦ ?_⟩
  obtain ⟨hR, hsub34, hcb34⟩ := ball_of_infDist_pos hΩ hx₀
  let R : ℝ := infDist x₀ (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ
  let A : ℝ := C_A * R ^ (-(2 / (q - 1)))
  let η : EuclideanSpace ℝ (Fin N) → ℝ := etaCutoff x₀ R k
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ u y‖ ^ 2
  let z : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ w y * η y
  have hA_pos : 0 < A := by positivity
  have hz_cont : ContinuousOn z (closedBall x₀ (3 * R / 4)) := by
    have hgrad_cont : ContinuousOn (∇ u) Ω :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
        (hu.contDiffOn.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
    exact (((hgrad_cont.norm.pow 2).mono hcb34)).mul
      (continuous_etaCutoff x₀ R k).continuousOn
  have hz_bdry : ∀ y ∈ sphere x₀ (3 * R / 4), z y ≤ A := fun y hy ↦ by
    have hη0 : η y = 0 := etaCutoff_eq_zero_of_le_dist hR hk1 (mem_sphere.1 hy).ge
    simp [z, hη0, hA_pos.le]
  have hreg := contDiffOn_three_compl_gradZero hu
  have hw_of : ∀ {y}, A < z y → 0 < w y := fun {y} hzy ↦ by
    by_contra! hw0
    have heq : w y = 0 := le_antisymm hw0 (sq_nonneg _)
    simp only [z, heq, zero_mul] at hzy
    linarith
  have hz_c2 : ∀ y ∈ ball x₀ (3 * R / 4), A < z y → ContDiffAt ℝ 2 z y := fun y hy hzy ↦ by
    have hw_pos := hw_of hzy
    have hne : ∇ u y ≠ 0 := fun h0 ↦ by simp [w, h0] at hw_pos
    have hu_c3 : ContDiffAt ℝ 3 u y := hreg.1.contDiffAt
      ((openComplementGradZero u hu.contDiffOn).isOpen.mem_nhds ⟨hsub34 hy, hne⟩)
    have hgrad : ContDiffAt ℝ 2 (∇ u) y := hu_c3.gradient_right (by norm_num)
    have hw_c2 : ContDiffAt ℝ 2 w y :=
      (ContDiffAt.inner ℝ hgrad hgrad).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (real_inner_self_eq_norm_sq _).symm)
    exact hw_c2.mul (((contDiffOn_etaCutoff hR k).contDiffAt (isOpen_ball.mem_nhds hy)).of_le
      (by simp))
  have hz_pde : ∀ y ∈ ball x₀ (3 * R / 4), A < z y →
      -Δ z y + ⟪driftVec M q 0 (fun s ↦ -s) u y, ∇ z y⟫_ℝ < 0 := fun y hy hzy ↦ by
    have hw_pos := hw_of hzy
    obtain ⟨hb1, hb2, hb3⟩ := hη_bounds x₀ hR hy
    exact (g4_diff_ineq hN hM hpq hu hR hsub34 hy hw_pos).trans_lt
      (g4_neg_rhs_of_gt hN hM hq1 hR hCη hw_pos (etaCutoff_pos_of_mem_ball hR k hy)
        (etaCutoff_le_one x₀ R k y) hb1 hb2 hb3 hCA_1 hCA_2 hzy)
  have hz_x₀ : w x₀ ≤ A := by
    simpa [z, w, η, etaCutoff_self] using max_principle_superlevel (by positivity)
      hz_cont hz_bdry hz_c2 hz_pde x₀ (mem_closedBall_self (by positivity))
  have hsq : ‖∇ u x₀‖ ^ 2 ≤ (√C_A * R ^ (-(1 / (q - 1)))) ^ 2 := by
    calc ‖∇ u x₀‖ ^ 2 = w x₀ := rfl
      _ ≤ A := hz_x₀
      _ = C_A * R ^ (-(2 / (q - 1))) := rfl
      _ = (√C_A) ^ 2 * (R ^ (-(1 / (q - 1)))) ^ 2 := by
          rw [Real.sq_sqrt hCA_pos.le, ← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hR.le]
          congr 2
          push_cast
          ring
      _ = (√C_A * R ^ (-(1 / (q - 1)))) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Liouville nonexistence part of **Theorem `them:p<=0,q>`** (TeX lines 435–441, 1169–1203):
for `N ≥ 2` and `(p, q) ∈ G_4`, there is no positive weak solution of `-Δu = u^p + M |∇u|^q`
on all of `ℝ^N`. -/
theorem theorem_G4_liouville {N : ℕ} (hN : 2 ≤ N) {M p q : ℝ} (hpq : inG4 N p q)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsWeakSolutionEq1 N M p q ⊤ u) : False := by
  have hq1 : 1 < q := one_lt_of_le_crit_G4 hN hpq.2
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq1
  obtain ⟨C, _, hEst⟩ := theorem_G4_estimate hN hu.M_pos hpq.2
  refine not_isWeakSolutionEq1_of_grad_eq_zero hu fun x₀ ↦ ?_
  have hbound : ∀ R : ℝ, 0 < R → ‖∇ u x₀‖ ≤ C * R ^ (-(1 / (q - 1))) := fun R hR ↦ by
    have hbd := hEst hpq (ball_opens_ne_top (by omega : 0 < N) x₀ hR) (hu.mono le_top)
      x₀ (mem_ball_self hR)
    simpa only [Opens.coe_mk, infDist_ball_compl (by omega : 0 < N) x₀ hR] using hbd
  have ht_rhs : Tendsto (fun R : ℝ ↦ C * R ^ (-(1 / (q - 1)))) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (div_pos zero_lt_one hq1_pos))
  rw [mul_zero] at ht_rhs
  have hnorm_le : ‖∇ u x₀‖ ≤ 0 := ge_of_tendsto ht_rhs
    (eventually_atTop.2 ⟨1, fun R hR1 ↦ hbound R (lt_of_lt_of_le zero_lt_one hR1)⟩)
  exact norm_le_zero_iff.1 hnorm_le

/-- **Theorem `them:p<=0,q>`** (TeX lines 435–441, 1169–1203): for `N ≥ 2`, `M > 0`, and
`(p, q) ∈ G_4` (`p ≤ 0`, `q ≥ (N + 1) / (N - 1)`), any positive weak solution `u` of
`-Δu = u^p + M |∇u|^q` on a proper open domain `Ω ≠ ⊤` satisfies
`‖∇u(x)‖ ≤ C(N, M, q) dist(x, ∂Ω)^{-1/(q-1)}` with `C` independent of `p`, and no positive
weak solution exists on `ℝ^N`. -/
theorem theorem_G4 {N : ℕ} (hN : 2 ≤ N) :
    (∀ {M q : ℝ}, 0 < M → ((N : ℝ) + 1) / ((N : ℝ) - 1) ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, inG4 N p q →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖∇ u x‖ ≤
              C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-(1 / (q - 1)))) ∧
    (∀ {M p q : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ},
      inG4 N p q → IsWeakSolutionEq1 N M p q ⊤ u → False) :=
  ⟨fun hM hq ↦ theorem_G4_estimate hN hM hq,
   fun hpq hu ↦ theorem_G4_liouville hN hpq hu⟩

end MainTheorems

end Papers.arxiv_2609_13738
