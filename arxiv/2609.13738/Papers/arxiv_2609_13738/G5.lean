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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2609_13738.Cutoff
import Papers.arxiv_2609_13738.DifferentialInequalities
import Papers.arxiv_2609_13738.G2G3
import Papers.arxiv_2609_13738.RegularityAndMaxPrinciple
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradient Estimates and Liouville Theorem in Region `G_5` (`arXiv:2609.13738` v1)

This module formalizes Section 3.4 (Proof of Theorem `them:0<p<,q>`, TeX lines 445–459 and
1205–1261 of `Sum-LiangZhang.tex`, `arXiv:2609.13738` v1, `CC BY 4.0`), covering the parameter
region `G_5 = {(p, q) | 0 < p < (N + 3) / (N - 1), q ≥ (N + 1) / (N - 1)}` for `N ≥ 2`:

## Main declarations

* `Papers.arxiv_2609_13738.theorem_G5_estimate`: interior logarithmic gradient estimate
  `‖∇u(x)‖ / u(x) ≤ C(N, p, q) dist(x, ∂Ω)^{-1}` (with `c, C` independent of `M`) on proper
  open domains `Ω ≠ ⊤`, under `u ≤ c M^{2/(2p - (p+1)q)}` for `q ≤ 2` or
  `u ≥ c M^{2/(2p - (p+1)q)}` for `q > 2`.
* `Papers.arxiv_2609_13738.theorem_G5_liouville`: nonexistence of positive weak solutions of
  `-Δu = u^p + M |∇u|^q` on `ℝ^N` satisfying the corresponding threshold bound in `G_5`.
* `Papers.arxiv_2609_13738.theorem_G5`: combined estimate and Liouville statement matching
  `them:0<p<,q>`.

## Source correspondence & formalization notes

* Corresponds to `them:0<p<,q>` (TeX lines 445–459, proof at lines 1205–1261).
* In TeX line 1214 (`(N + 1) / (N - 1) ≤ q < 2`), the Young factor inside `[...]^{2/q}` is `w^q`
  (giving `w^2` after raising to `2 / q`), matching `(w^1)^((2-q)/2) * (w^2)^(q/2) = w^((q+2)/2)`.
* Boundary control on `sphere x₀ (3 * R / 4)` uses `max_principle_superlevel` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section AlgebraicAndGammaHelpers

private lemma weighted_young {p q ε C₀ X Y : ℝ} (hpq : p.HolderConjugate q)
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    C₀ * X * Y ≤ ε * X ^ p + ((C₀ * (ε * p) ^ (-p⁻¹)) ^ q / q) * Y ^ q := by
  have hp : 0 < p := lt_trans zero_lt_one (Real.holderConjugate_iff.1 hpq).1
  have hεp : 0 < ε * p := mul_pos hε hp
  let a : ℝ := (ε * p) ^ p⁻¹ * X
  let b : ℝ := C₀ * (ε * p) ^ (-p⁻¹) * Y
  have hy := Real.young_inequality_of_nonneg (a := a) (b := b)
    (by positivity) (by positivity) hpq
  rwa [show a * b = ((ε * p) ^ p⁻¹ * (ε * p) ^ (-p⁻¹)) * (C₀ * X * Y) by dsimp [a, b]; ring,
    ← Real.rpow_add hεp, add_neg_cancel, Real.rpow_zero, one_mul,
    show a ^ p / p = ε * X ^ p by
      dsimp [a]
      rw [Real.mul_rpow (by positivity) hX, ← Real.rpow_mul hεp.le,
        inv_mul_cancel₀ hp.ne', Real.rpow_one]
      field_simp [hp.ne'],
    show b ^ q / q = ((C₀ * (ε * p) ^ (-p⁻¹)) ^ q / q) * Y ^ q by
      dsimp [b]
      rw [Real.mul_rpow (by positivity) hY]
      ring] at hy

private lemma rpow_prod_eq {w₀ η₀ A B P C : ℝ} (hw₀ : 0 < w₀) (hη₀ : 0 < η₀)
    (hA : A * P = C) (hB : B * P = 1) : (w₀ ^ A * η₀ ^ B) ^ P = w₀ ^ C * η₀ := by
  rw [Real.mul_rpow (Real.rpow_nonneg hw₀.le A) (Real.rpow_nonneg hη₀.le B),
    ← Real.rpow_mul hw₀.le, ← Real.rpow_mul hη₀.le, hA, hB, Real.rpow_one]

private lemma G5_param_ineqs {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG5 N p q) :
    0 < (N : ℝ) - 1 ∧ 1 < ((N : ℝ) + 1) / ((N : ℝ) - 1) ∧ 1 < q ∧
      0 < (p + 1) * q - 2 * p := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcrit : (1 : ℝ) < ((N : ℝ) + 1) / ((N : ℝ) - 1) :=
    (one_lt_div hN1).2 (by linarith)
  have hq1 : 1 < q := lt_of_lt_of_le hcrit hpq.2.2
  have hlt : 2 * p / (p + 1) < ((N : ℝ) + 1) / ((N : ℝ) - 1) :=
    two_mul_div_add_one_lt_of_lt_crit hN (by linarith [hpq.1]) hpq.2.1
  have hp1 : 0 < p + 1 := by linarith [hpq.1]
  have h2p : 2 * p < (p + 1) * q := by
    linarith [(div_lt_iff₀ hp1).1 (lt_of_lt_of_le hlt hpq.2.2)]
  exact ⟨hN1, hcrit, hq1, sub_pos.2 h2p⟩

private lemma G5_gamma_bounds {N : ℕ} (hN : 2 ≤ N) {p : ℝ}
    (hp : p < ((N : ℝ) + 3) / ((N : ℝ) - 1)) :
    let δ : ℝ := ((N : ℝ) + 3) / ((N : ℝ) - 1) - p;
    let γ : ℝ := max ((4 * ((N : ℝ) - 1) + 4) ^ 2)
      (((3 / ((N : ℝ) - 1) + 1 / 4) / δ) ^ 2);
    (4 * ((N : ℝ) - 1) + 4) ^ 2 ≤ γ ∧ 1 < γ ∧
      ∀ {u₀ w₀ η₀ : ℝ}, 0 < u₀ → 0 ≤ w₀ → 0 ≤ η₀ →
        2 * γ * (p - ((N : ℝ) + 3) / ((N : ℝ) - 1) +
          3 / ((N : ℝ) - 1) * γ ^ (-((1 : ℝ) / 2))) * u₀ ^ (p - 1) * w₀ * η₀ +
          1 / 2 * γ ^ ((1 : ℝ) / 2) * u₀ ^ (p - 1) * w₀ * η₀ ≤ 0 := by
  intro δ γ
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hδ : 0 < δ := sub_pos.2 hp
  have hγ0 : (4 * ((N : ℝ) - 1) + 4) ^ 2 ≤ γ := le_max_left _ _
  have hγ64 : 64 ≤ γ := by nlinarith
  have hγ_pos : 0 < γ := by linarith
  have hA_pos : 0 < (3 / ((N : ℝ) - 1) + 1 / 4) / δ := by positivity
  have hhalf : (3 / ((N : ℝ) - 1) + 1 / 4) / δ ≤ γ ^ ((1 : ℝ) / 2) := by
    have hle : ((3 / ((N : ℝ) - 1) + 1 / 4) / δ) ^ 2 ≤ γ := le_max_right _ _
    have h1 := Real.rpow_le_rpow (sq_nonneg _) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_two, ← Real.rpow_mul hA_pos.le,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h1
  have hinv : γ ^ (-((1 : ℝ) / 2)) ≤ δ / (3 / ((N : ℝ) - 1) + 1 / 4) := by
    rw [Real.rpow_neg hγ_pos.le]
    exact (inv_anti₀ hA_pos hhalf).trans_eq (inv_div _ _)
  have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 3 / ((N : ℝ) - 1) + 1 / 4)
  rw [mul_div_cancel₀ _ (by positivity)] at hmul
  have hcoeff : p - ((N : ℝ) + 3) / ((N : ℝ) - 1) +
      3 / ((N : ℝ) - 1) * γ ^ (-((1 : ℝ) / 2)) + 1 / 4 * γ ^ (-((1 : ℝ) / 2)) ≤ 0 := by
    dsimp [δ] at hmul
    linarith
  refine ⟨hγ0, by linarith, fun {u₀ w₀ η₀} hu₀ hw₀ hη₀ ↦ ?_⟩
  have hgam_half : 1 / 2 * γ ^ ((1 : ℝ) / 2) = 2 * γ * (1 / 4 * γ ^ (-((1 : ℝ) / 2))) := by
    have h1 : γ ^ (-((1 : ℝ) / 2)) * γ = γ ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hγ_pos.ne']
      congr 1
      norm_num
    calc 1 / 2 * γ ^ ((1 : ℝ) / 2)
        = 1 / 2 * (γ ^ (-((1 : ℝ) / 2)) * γ) := by rw [h1]
      _ = 2 * γ * (1 / 4 * γ ^ (-((1 : ℝ) / 2))) := by ring
  have hsum :
      2 * γ * (p - ((N : ℝ) + 3) / ((N : ℝ) - 1) +
        3 / ((N : ℝ) - 1) * γ ^ (-((1 : ℝ) / 2))) * u₀ ^ (p - 1) * w₀ * η₀ +
        1 / 2 * γ ^ ((1 : ℝ) / 2) * u₀ ^ (p - 1) * w₀ * η₀ =
      (p - ((N : ℝ) + 3) / ((N : ℝ) - 1) + 3 / ((N : ℝ) - 1) * γ ^ (-((1 : ℝ) / 2)) +
        1 / 4 * γ ^ (-((1 : ℝ) / 2))) * (2 * γ * u₀ ^ (p - 1) * w₀ * η₀) := by
    rw [hgam_half]
    ring
  rw [hsum]
  exact mul_nonpos_of_nonpos_of_nonneg hcoeff (by positivity)

private lemma G5_absorb_q_lt_two {N : ℕ} (hN : 2 ≤ N) {p q γ : ℝ} (hpq : inG5 N p q)
    (hγ : 1 < γ) (hq2 : q < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {M u₀ w₀ : ℝ}, 0 < M → 0 < u₀ → 0 < w₀ →
      u₀ ≤ c * M ^ (2 / (2 * p - (p + 1) * q)) →
      2 * γ * M * q * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) ≤
        1 / 2 * γ ^ ((1 : ℝ) / 2) * u₀ ^ (p - 1) * w₀ + 1 / 2 * w₀ ^ 2 := by
  obtain ⟨_, _, hq1, hD⟩ := G5_param_ineqs hN hpq
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have h2q : 0 < 2 - q := sub_pos.2 hq2
  let D : ℝ := (p + 1) * q - 2 * p
  let p₁ : ℝ := 2 / (2 - q)
  let q₁ : ℝ := 2 / q
  have hp₁ : p₁.HolderConjugate q₁ := (Real.holderConjugate_iff).2
    ⟨(lt_div_iff₀ h2q).2 (by linarith),
      by dsimp [p₁, q₁]; field_simp [h2q.ne', hq_pos.ne']; ring⟩
  let ε₁ : ℝ := (2 - q) / 2 * γ ^ ((1 : ℝ) / 2)
  have hε₁ : 0 < ε₁ := by positivity
  let C₁ : ℝ := (2 * γ * q * (ε₁ * p₁) ^ (-p₁⁻¹)) ^ q₁ / q₁
  have hC₁ : 0 < C₁ := by positivity
  let c : ℝ := (2 * C₁) ^ (-(q / D))
  refine ⟨c, by positivity, fun {M u₀ w₀} hM hu₀ hw₀ hu_le ↦ ?_⟩
  have hyoung := weighted_young hp₁ hε₁ (by positivity) (by positivity) (by positivity)
    (C₀ := 2 * γ * q) (X := (u₀ ^ (p - 1) * w₀) ^ ((2 - q) / 2))
    (Y := M * u₀ ^ (D / 2) * w₀ ^ q)
  have hCXY :
      2 * γ * q * (u₀ ^ (p - 1) * w₀) ^ ((2 - q) / 2) * (M * u₀ ^ (D / 2) * w₀ ^ q) =
        2 * γ * M * q * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hu₀.le _) hw₀.le, ← Real.rpow_mul hu₀.le]
    have hu_exp : u₀ ^ ((p - 1) * ((2 - q) / 2)) * u₀ ^ (D / 2) = u₀ ^ (q - 1) := by
      rw [← Real.rpow_add hu₀]
      congr 1
      dsimp [D]
      ring
    have hw_exp : w₀ ^ ((2 - q) / 2) * w₀ ^ q = w₀ ^ ((q + 2) / 2) := by
      rw [← Real.rpow_add hw₀]
      congr 1
      ring
    calc 2 * γ * q * (u₀ ^ ((p - 1) * ((2 - q) / 2)) * w₀ ^ ((2 - q) / 2)) *
            (M * u₀ ^ (D / 2) * w₀ ^ q)
        = 2 * γ * M * q * (u₀ ^ ((p - 1) * ((2 - q) / 2)) * u₀ ^ (D / 2)) *
            (w₀ ^ ((2 - q) / 2) * w₀ ^ q) := by ring
      _ = 2 * γ * M * q * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) := by rw [hu_exp, hw_exp]
  have hXp : ((u₀ ^ (p - 1) * w₀) ^ ((2 - q) / 2)) ^ p₁ = u₀ ^ (p - 1) * w₀ := by
    rw [← Real.rpow_mul (by positivity),
      show ((2 - q) / 2) * p₁ = 1 by dsimp [p₁]; field_simp [h2q.ne'],
      Real.rpow_one]
  have hterm1 : ε₁ * ((u₀ ^ (p - 1) * w₀) ^ ((2 - q) / 2)) ^ p₁ ≤
      1 / 2 * γ ^ ((1 : ℝ) / 2) * u₀ ^ (p - 1) * w₀ := by
    rw [hXp]
    dsimp [ε₁]
    have hle : (2 - q) / 2 ≤ 1 / 2 := by linarith
    have hmul : (2 - q) / 2 * γ ^ ((1 : ℝ) / 2) * (u₀ ^ (p - 1) * w₀) ≤
        1 / 2 * γ ^ ((1 : ℝ) / 2) * (u₀ ^ (p - 1) * w₀) := by gcongr
    linarith
  have hYq : (M * u₀ ^ (D / 2) * w₀ ^ q) ^ q₁ = M ^ (2 / q) * u₀ ^ (D / q) * w₀ ^ 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hM.le (by positivity), ← Real.rpow_mul hu₀.le, ← Real.rpow_mul hw₀.le]
    dsimp [q₁]
    rw [show D / 2 * (2 / q) = D / q by ring,
      show q * (2 / q) = 2 by field_simp [hq_pos.ne'], Real.rpow_two]
  have hu_pow : u₀ ^ (D / q) ≤ (2 * C₁)⁻¹ * M ^ (-(2 / q)) := by
    have hpow := Real.rpow_le_rpow hu₀.le hu_le (by positivity : 0 ≤ D / q)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le] at hpow
    have hc_pow : c ^ (D / q) = (2 * C₁)⁻¹ := by
      have hD_ne : D ≠ 0 := hD.ne'
      dsimp [c]
      rw [← Real.rpow_mul (by positivity),
        show -(q / D) * (D / q) = -1 by field_simp [hq_pos.ne', hD_ne],
        Real.rpow_neg_one]
    have hM_pow : 2 / (2 * p - (p + 1) * q) * (D / q) = -(2 / q) := by
      dsimp [D]
      field_simp [hq_pos.ne', hD.ne', show 2 * p - (p + 1) * q ≠ 0 by linarith]
      ring
    rwa [hc_pow, hM_pow] at hpow
  have hterm2 : C₁ * (M * u₀ ^ (D / 2) * w₀ ^ q) ^ q₁ ≤ 1 / 2 * w₀ ^ 2 := by
    rw [hYq]
    calc C₁ * (M ^ (2 / q) * u₀ ^ (D / q) * w₀ ^ 2)
        ≤ C₁ * (M ^ (2 / q) * ((2 * C₁)⁻¹ * M ^ (-(2 / q))) * w₀ ^ 2) := by gcongr
      _ = C₁ * (2 * C₁)⁻¹ * (M ^ (2 / q) * M ^ (-(2 / q))) * w₀ ^ 2 := by ring
      _ = 1 / 2 * w₀ ^ 2 := by
          rw [← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, mul_one]
          field_simp [hC₁.ne']
  dsimp [C₁] at hyoung hterm2
  linarith

private lemma G5_absorb_q_gt_two {N : ℕ} (hN : 2 ≤ N) {p q γ : ℝ} (hpq : inG5 N p q)
    (hγ : 1 < γ) (hq2 : 2 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ {M u₀ w₀ : ℝ}, 0 < M → 0 < u₀ → 0 < w₀ →
      c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u₀ →
      2 * γ * M * q * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) ≤
        1 / 2 * γ ^ ((1 : ℝ) / 2) * u₀ ^ (p - 1) * w₀ +
          γ * M ^ 2 / (2 * ((N : ℝ) - 1)) * u₀ ^ (2 * q - 2) * w₀ ^ q := by
  obtain ⟨hN1_pos, _, hq1, hD⟩ := G5_param_ineqs hN hpq
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq1
  have hq2_pos : 0 < q - 2 := sub_pos.2 hq2
  let D : ℝ := (p + 1) * q - 2 * p
  let p₂ : ℝ := 2 * (q - 1) / (q - 2)
  let q₂ : ℝ := 2 * (q - 1) / q
  have hp₂ : p₂.HolderConjugate q₂ := (Real.holderConjugate_iff).2
    ⟨(lt_div_iff₀ hq2_pos).2 (by linarith),
      by dsimp [p₂, q₂]; field_simp [hq1_pos.ne', hq2_pos.ne', hq_pos.ne']; ring⟩
  let ε₂ : ℝ := (q - 2) / (2 * (q - 1)) * γ ^ ((1 : ℝ) / 2)
  have hε₂ : 0 < ε₂ := by positivity
  let C₂ : ℝ := (2 * γ * q * (ε₂ * p₂) ^ (-p₂⁻¹)) ^ q₂ / q₂
  have hC₂ : 0 < C₂ := by positivity
  let c : ℝ := (2 * ((N : ℝ) - 1) * C₂ / γ) ^ (q / D)
  refine ⟨c, by positivity, fun {M u₀ w₀} hM hu₀ hw₀ hu_ge ↦ ?_⟩
  have hyoung := weighted_young hp₂ hε₂ (by positivity) (by positivity) (by positivity)
    (C₀ := 2 * γ * q) (X := (u₀ ^ (p - 1) * w₀) ^ ((q - 2) / (2 * (q - 1))))
    (Y := M * u₀ ^ (q - 1 - (p - 1) * (q - 2) / (2 * (q - 1))) *
      w₀ ^ (q ^ 2 / (2 * (q - 1))))
  have hCXY :
      2 * γ * q * (u₀ ^ (p - 1) * w₀) ^ ((q - 2) / (2 * (q - 1))) *
        (M * u₀ ^ (q - 1 - (p - 1) * (q - 2) / (2 * (q - 1))) *
          w₀ ^ (q ^ 2 / (2 * (q - 1)))) =
        2 * γ * M * q * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hu₀.le _) hw₀.le, ← Real.rpow_mul hu₀.le]
    have hu_exp : u₀ ^ ((p - 1) * ((q - 2) / (2 * (q - 1)))) *
        u₀ ^ (q - 1 - (p - 1) * (q - 2) / (2 * (q - 1))) = u₀ ^ (q - 1) := by
      rw [← Real.rpow_add hu₀]
      congr 1
      ring
    have hw_exp : w₀ ^ ((q - 2) / (2 * (q - 1))) * w₀ ^ (q ^ 2 / (2 * (q - 1))) =
        w₀ ^ ((q + 2) / 2) := by
      rw [← Real.rpow_add hw₀]
      congr 1
      field_simp [hq1_pos.ne']
      ring
    calc 2 * γ * q * (u₀ ^ ((p - 1) * ((q - 2) / (2 * (q - 1)))) *
            w₀ ^ ((q - 2) / (2 * (q - 1)))) *
            (M * u₀ ^ (q - 1 - (p - 1) * (q - 2) / (2 * (q - 1))) *
              w₀ ^ (q ^ 2 / (2 * (q - 1))))
        = 2 * γ * M * q * (u₀ ^ ((p - 1) * ((q - 2) / (2 * (q - 1)))) *
            u₀ ^ (q - 1 - (p - 1) * (q - 2) / (2 * (q - 1)))) *
            (w₀ ^ ((q - 2) / (2 * (q - 1))) * w₀ ^ (q ^ 2 / (2 * (q - 1)))) := by ring
      _ = 2 * γ * M * q * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) := by rw [hu_exp, hw_exp]
  have hXp : ((u₀ ^ (p - 1) * w₀) ^ ((q - 2) / (2 * (q - 1)))) ^ p₂ = u₀ ^ (p - 1) * w₀ := by
    rw [← Real.rpow_mul (by positivity),
      show ((q - 2) / (2 * (q - 1))) * p₂ = 1 by
        dsimp [p₂]; field_simp [hq1_pos.ne', hq2_pos.ne'],
      Real.rpow_one]
  have hterm1 : ε₂ * ((u₀ ^ (p - 1) * w₀) ^ ((q - 2) / (2 * (q - 1)))) ^ p₂ ≤
      1 / 2 * γ ^ ((1 : ℝ) / 2) * u₀ ^ (p - 1) * w₀ := by
    rw [hXp]
    dsimp [ε₂]
    have hle : (q - 2) / (2 * (q - 1)) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
    have hmul : (q - 2) / (2 * (q - 1)) * γ ^ ((1 : ℝ) / 2) * (u₀ ^ (p - 1) * w₀) ≤
        1 / 2 * γ ^ ((1 : ℝ) / 2) * (u₀ ^ (p - 1) * w₀) := by gcongr
    linarith
  have hYq : (M * u₀ ^ (q - 1 - (p - 1) * (q - 2) / (2 * (q - 1))) *
      w₀ ^ (q ^ 2 / (2 * (q - 1)))) ^ q₂ =
      (M ^ 2 * M ^ (-(2 / q))) * (u₀ ^ (2 * q - 2) * u₀ ^ (-(D / q))) * w₀ ^ q := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hM.le (by positivity), ← Real.rpow_mul hu₀.le, ← Real.rpow_mul hw₀.le]
    have hMq : M ^ q₂ = M ^ 2 * M ^ (-(2 / q)) := by
      dsimp [q₂]
      rw [show 2 * (q - 1) / q = 2 + -(2 / q) by field_simp [hq_pos.ne']; ring,
        Real.rpow_add hM, Real.rpow_two]
    have huq : u₀ ^ ((q - 1 - (p - 1) * (q - 2) / (2 * (q - 1))) * q₂) =
        u₀ ^ (2 * q - 2) * u₀ ^ (-(D / q)) := by
      dsimp [q₂]
      rw [show (q - 1 - (p - 1) * (q - 2) / (2 * (q - 1))) * (2 * (q - 1) / q) =
          (2 * q - 2) + -(D / q) by
        dsimp [D]; field_simp [hq_pos.ne', hq1_pos.ne']; ring, Real.rpow_add hu₀]
    have hwq : w₀ ^ (q ^ 2 / (2 * (q - 1)) * q₂) = w₀ ^ q := by
      dsimp [q₂]
      rw [show q ^ 2 / (2 * (q - 1)) * (2 * (q - 1) / q) = q by
        field_simp [hq_pos.ne', hq1_pos.ne']]
    rw [hMq, huq, hwq]
  have hu_pow : u₀ ^ (-(D / q)) ≤ γ / (2 * ((N : ℝ) - 1) * C₂) * M ^ (2 / q) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge
      (neg_nonpos.2 (div_nonneg hD.le hq_pos.le))
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le] at hpow
    have hc_pow : c ^ (-(D / q)) = γ / (2 * ((N : ℝ) - 1) * C₂) := by
      have hD_ne : D ≠ 0 := hD.ne'
      dsimp [c]
      rw [← Real.rpow_mul (by positivity),
        show (q / D) * -(D / q) = -1 by field_simp [hq_pos.ne', hD_ne],
        Real.rpow_neg_one, inv_div]
    have hM_pow : 2 / (2 * p - (p + 1) * q) * -(D / q) = 2 / q := by
      dsimp [D]
      field_simp [hq_pos.ne', hD.ne', show 2 * p - (p + 1) * q ≠ 0 by linarith]
      ring
    rwa [hc_pow, hM_pow] at hpow
  have hterm2 : C₂ * (M * u₀ ^ (q - 1 - (p - 1) * (q - 2) / (2 * (q - 1))) *
      w₀ ^ (q ^ 2 / (2 * (q - 1)))) ^ q₂ ≤
      γ * M ^ 2 / (2 * ((N : ℝ) - 1)) * u₀ ^ (2 * q - 2) * w₀ ^ q := by
    rw [hYq]
    calc C₂ * ((M ^ 2 * M ^ (-(2 / q))) * (u₀ ^ (2 * q - 2) * u₀ ^ (-(D / q))) * w₀ ^ q)
        = C₂ * (M ^ (-(2 / q)) * u₀ ^ (-(D / q))) * M ^ 2 * u₀ ^ (2 * q - 2) * w₀ ^ q := by
          ring
      _ ≤ C₂ * (M ^ (-(2 / q)) * (γ / (2 * ((N : ℝ) - 1) * C₂) * M ^ (2 / q))) * M ^ 2 *
            u₀ ^ (2 * q - 2) * w₀ ^ q := by gcongr
      _ = C₂ * (γ / (2 * ((N : ℝ) - 1) * C₂)) * (M ^ (-(2 / q)) * M ^ (2 / q)) * M ^ 2 *
            u₀ ^ (2 * q - 2) * w₀ ^ q := by ring
      _ = γ * M ^ 2 / (2 * ((N : ℝ) - 1)) * u₀ ^ (2 * q - 2) * w₀ ^ q := by
          rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero, mul_one]
          field_simp [hN1_pos.ne', hC₂.ne']
  dsimp [C₂] at hyoung hterm2
  linarith

private lemma G5_absorb_q_term {N : ℕ} (hN : 2 ≤ N) {p q γ : ℝ} (hpq : inG5 N p q)
    (hγ : 1 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {M u₀ w₀ : ℝ}, 0 < M → 0 < u₀ → 0 < w₀ →
      (if q ≤ 2 then u₀ ≤ c * M ^ (2 / (2 * p - (p + 1) * q))
       else c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u₀) →
      2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) -
        γ * M ^ 2 / (2 * ((N : ℝ) - 1)) * u₀ ^ (2 * q - 2) * w₀ ^ q ≤
        1 / 2 * γ ^ ((1 : ℝ) / 2) * u₀ ^ (p - 1) * w₀ + 1 / 2 * w₀ ^ 2 := by
  obtain ⟨hN1_pos, hcrit, _, _⟩ := G5_param_ineqs hN hpq
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hq_sub : 0 ≤ q - ((N : ℝ) + 1) / ((N : ℝ) - 1) := sub_nonneg.2 hpq.2.2
  have hq_le : q - ((N : ℝ) + 1) / ((N : ℝ) - 1) ≤ q := by linarith
  have hmono : ∀ {M u₀ w₀ : ℝ}, 0 < M → 0 < u₀ → 0 < w₀ →
      2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) ≤
        2 * γ * M * q * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) := fun hM hu₀ hw₀ ↦ by gcongr
  rcases lt_trichotomy q 2 with hq_lt | hq_eq | hq_gt
  · obtain ⟨c, hc_pos, hbd⟩ := G5_absorb_q_lt_two hN hpq hγ hq_lt
    refine ⟨c, hc_pos, fun {M u₀ w₀} hM hu₀ hw₀ hu_cond ↦ ?_⟩
    have hu_le : u₀ ≤ c * M ^ (2 / (2 * p - (p + 1) * q)) := by
      split_ifs at hu_cond
      · exact hu_cond
      · linarith
    have hdrop : 0 ≤ γ * M ^ 2 / (2 * ((N : ℝ) - 1)) * u₀ ^ (2 * q - 2) * w₀ ^ q := by
      positivity
    linarith [hmono hM hu₀ hw₀, hbd hM hu₀ hw₀ hu_le]
  · refine ⟨(8 * γ)⁻¹, by positivity, fun {M u₀ w₀} hM hu₀ hw₀ hu_cond ↦ ?_⟩
    have hu_le : u₀ ≤ (8 * γ)⁻¹ * M ^ (2 / (2 * p - (p + 1) * q)) := by
      split_ifs at hu_cond
      · exact hu_cond
      · linarith
    have hexp : 2 / (2 * p - (p + 1) * q) = -1 := by rw [hq_eq]; ring
    rw [hexp, Real.rpow_neg_one] at hu_le
    have hprod : 4 * γ * M * u₀ ≤ 1 / 2 := by
      calc 4 * γ * M * u₀ ≤ 4 * γ * M * ((8 * γ)⁻¹ * M⁻¹) := by gcongr
        _ = 1 / 2 := by field_simp [hγ_pos.ne', hM.ne']; norm_num
    have hmain : 2 * γ * M * q * u₀ ^ (q - 1) * w₀ ^ ((q + 2) / 2) ≤ 1 / 2 * w₀ ^ 2 := by
      rw [hq_eq, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show ((2 : ℝ) + 2) / 2 = 2 by norm_num, Real.rpow_two]
      calc 2 * γ * M * 2 * u₀ * w₀ ^ 2 = (4 * γ * M * u₀) * w₀ ^ 2 := by ring
        _ ≤ 1 / 2 * w₀ ^ 2 := by gcongr
    have hdrop1 : 0 ≤ γ * M ^ 2 / (2 * ((N : ℝ) - 1)) * u₀ ^ (2 * q - 2) * w₀ ^ q := by
      positivity
    have hdrop2 : 0 ≤ 1 / 2 * γ ^ ((1 : ℝ) / 2) * u₀ ^ (p - 1) * w₀ := by positivity
    linarith [hmono hM hu₀ hw₀]
  · obtain ⟨c, hc_pos, hbd⟩ := G5_absorb_q_gt_two hN hpq hγ hq_gt
    refine ⟨c, hc_pos, fun {M u₀ w₀} hM hu₀ hw₀ hu_cond ↦ ?_⟩
    have hu_ge : c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u₀ := by
      split_ifs at hu_cond
      · linarith
      · exact hu_cond
    have hdrop : 0 ≤ 1 / 2 * w₀ ^ 2 := by positivity
    linarith [hmono hM hu₀ hw₀, hbd hM hu₀ hw₀ hu_ge]

end AlgebraicAndGammaHelpers

section DifferentialAndMaxPrinciple

private lemma G5_diff_ineq {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG5 N p q) :
    let δ : ℝ := ((N : ℝ) + 3) / ((N : ℝ) - 1) - p;
    let γ : ℝ := max ((4 * ((N : ℝ) - 1) + 4) ^ 2)
      (((3 / ((N : ℝ) - 1) + 1 / 4) / δ) ^ 2);
    1 < γ ∧ ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧
      ∀ {M : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
        {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} {k : ℕ},
        0 < M → IsWeakSolutionEq1 N M p q Ω u → 0 < R → ball x₀ (3 * R / 4) ⊆ Ω → 1 ≤ k →
        x ∈ ball x₀ (3 * R / 4) → 0 < ‖∇ (fun y ↦ Real.log (u y)) x‖ ^ 2 →
        (if q ≤ 2 then u x ≤ c * M ^ (2 / (2 * p - (p + 1) * q))
         else c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) →
        let f : ℝ → ℝ := fun s ↦ -Real.exp s;
        let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.log (u y);
        let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2;
        let η := etaCutoff x₀ R k;
        ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
          -(1 / 2 : ℝ) * w x ^ (γ + 1) * η x + 2 * w x ^ (γ + 1 / 2) * ‖∇ η x‖ +
            C₁ * w x ^ (γ - 1) * ((η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 +
              (η x) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2) := by
  intro δ γ
  obtain ⟨hγ0, hγ1, hup⟩ := G5_gamma_bounds hN hpq.2.1
  obtain ⟨c, hc_pos, hq_abs⟩ := G5_absorb_q_term hN hpq hγ1
  obtain ⟨C₁, hC₁_pos, hg3⟩ := lem_G3_ineq hN (p := p) (q := q) hγ0
  refine ⟨hγ1, c, C₁, hc_pos, hC₁_pos, ?_⟩
  intro M Ω u x₀ x R k hM hu hR hsub hk hx hw_pos hu_bd f v w η
  have hu_pos : 0 < u x := hu.pos x (hsub hx)
  have hη_pos : 0 < η x := etaCutoff_pos_of_mem_ball hR k hx
  have hineq := hg3 hu hR hsub hk hx hw_pos
  have hq_scaled := mul_le_mul_of_nonneg_right (hq_abs hM hu_pos hw_pos hu_bd) hη_pos.le
  have hp_scaled := hup hu_pos hw_pos.le hη_pos.le
  have hdiv : w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
      -(1 / 2 : ℝ) * w x ^ 2 * η x + 2 * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
        C₁ * ((η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 +
          (η x) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2) := by
    dsimp only [f, v, w, η] at hineq ⊢
    linarith [hineq, hq_scaled, hp_scaled]
  have hm := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hw_pos.le (γ - 1))
  rw [← mul_assoc, ← Real.rpow_add hw_pos, show γ - 1 + (1 - γ) = 0 by ring,
    Real.rpow_zero, one_mul] at hm
  have h2 : w x ^ (γ - 1) * w x ^ 2 = w x ^ (γ + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_add hw_pos]
    congr 1
    ring
  have h3 : w x ^ (γ - 1) * w x ^ ((3 : ℝ) / 2) = w x ^ (γ + 1 / 2) := by
    rw [← Real.rpow_add hw_pos]
    congr 1
    ring
  linarith [hm, show w x ^ (γ - 1) * (-(1 / 2 : ℝ) * w x ^ 2 * η x +
      2 * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
      C₁ * ((η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 +
        (η x) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2)) =
      -(1 / 2 : ℝ) * w x ^ (γ + 1) * η x + 2 * w x ^ (γ + 1 / 2) * ‖∇ η x‖ +
        C₁ * w x ^ (γ - 1) * ((η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 +
          (η x) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2) by
    rw [← h2, ← h3]; ring]

private lemma G5_neg_rhs_of_gt {γ C₁ Cη : ℝ} (hγ : 1 < γ) (hC₁ : 0 < C₁) (hCη : 0 < Cη) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R w₀ η₀ gη d2η : ℝ},
      0 < R → 0 < w₀ → 0 < η₀ → η₀ ≤ 1 → 0 ≤ gη → 0 ≤ d2η →
      gη ≤ Cη * R⁻¹ * η₀ ^ ((2 * γ + 1) / (2 * γ + 2)) →
      d2η ≤ Cη * R⁻¹ ^ 2 * η₀ ^ ((2 * γ + 1) / (2 * γ + 2)) →
      (4 * K) ^ (γ / (γ + 1)) * R ^ (-2 * γ) < w₀ ^ γ * η₀ →
      -(1 / 2 : ℝ) * w₀ ^ (γ + 1) * η₀ + 2 * w₀ ^ (γ + 1 / 2) * gη +
        C₁ * w₀ ^ (γ - 1) * (η₀ ^ (-3 : ℝ) * gη ^ 4 + η₀ ^ (-1 : ℝ) * d2η ^ 2) < 0 := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  have hpos : 0 < 2 * γ + 1 ∧ 0 < 2 * γ + 2 ∧ 0 < γ + 1 :=
    ⟨by linarith, by linarith, by linarith⟩
  let a := (2 * γ + 1) / (2 * γ + 2)
  let p₁ := (2 * γ + 2) / (2 * γ + 1)
  let q₁ := 2 * γ + 2
  have hp₁ : p₁.HolderConjugate q₁ := (Real.holderConjugate_iff).2
    ⟨(lt_div_iff₀ hpos.1).2 (by linarith),
      by dsimp [p₁, q₁]; field_simp [hpos.1.ne', hpos.2.1.ne']; ring⟩
  let K₁ := (2 * Cη * ((1 / 8 : ℝ) * p₁) ^ (-p₁⁻¹)) ^ q₁ / q₁
  let p₂ := (γ + 1) / (γ - 1)
  let q₂ := (γ + 1) / 2
  have hp₂ : p₂.HolderConjugate q₂ := (Real.holderConjugate_iff).2
    ⟨(lt_div_iff₀ hγ1_pos).2 (by linarith),
      by dsimp [p₂, q₂]; field_simp [hγ1_pos.ne', hpos.2.2.ne']; ring⟩
  let K₂ := (C₁ * (Cη ^ 4 + Cη ^ 2) * ((1 / 8 : ℝ) * p₂) ^ (-p₂⁻¹)) ^ q₂ / q₂
  let K := K₁ + K₂
  refine ⟨K, add_pos (by positivity) (by positivity),
    fun {R w₀ η₀ gη d2η} hR hw₀ hη₀ hη₁ hgη hd2η hbd1 hbd2 hz_gt ↦ ?_⟩
  have hy1 := weighted_young hp₁ (by norm_num : (0 : ℝ) < 1 / 8) (by positivity) (by positivity)
    (inv_nonneg.2 hR.le) (C₀ := 2 * Cη) (X := w₀ ^ (γ + 1 / 2) * η₀ ^ a) (Y := R⁻¹)
  rw [rpow_prod_eq (C := γ + 1) hw₀ hη₀ (by dsimp [p₁]; field_simp [hpos.1.ne'])
      (by dsimp [a, p₁]; field_simp [hpos.1.ne', hpos.2.1.ne']),
    show (R⁻¹) ^ q₁ = R ^ (-(2 * γ + 2)) by
      rw [← Real.rpow_neg_one R, ← Real.rpow_mul hR.le,
        show (-1 : ℝ) * q₁ = -(2 * γ + 2) by dsimp [q₁]; ring]] at hy1
  have ht1 : 2 * w₀ ^ (γ + 1 / 2) * gη ≤
      (1 / 8 : ℝ) * (w₀ ^ (γ + 1) * η₀) + K₁ * R ^ (-(2 * γ + 2)) := by
    have hmul : 2 * w₀ ^ (γ + 1 / 2) * gη ≤ 2 * w₀ ^ (γ + 1 / 2) * (Cη * R⁻¹ * η₀ ^ a) := by
      gcongr
    dsimp [K₁]
    linarith
  have hy2 := weighted_young hp₂ (by norm_num : (0 : ℝ) < 1 / 8) (by positivity) (by positivity)
    (pow_nonneg (inv_nonneg.2 hR.le) 4) (C₀ := C₁ * (Cη ^ 4 + Cη ^ 2))
    (X := w₀ ^ (γ - 1) * η₀ ^ ((γ - 1) / (γ + 1))) (Y := R⁻¹ ^ 4)
  rw [rpow_prod_eq (C := γ + 1) hw₀ hη₀ (by dsimp [p₂]; field_simp [hγ1_pos.ne'])
      (by dsimp [p₂]; field_simp [hγ1_pos.ne', hpos.2.2.ne']),
    show (R⁻¹ ^ 4) ^ q₂ = R ^ (-(2 * γ + 2)) by
      rw [← Real.rpow_natCast R⁻¹ 4, ← Real.rpow_neg_one R, ← Real.rpow_mul hR.le,
        ← Real.rpow_mul hR.le, show (-1 : ℝ) * ((4 : ℕ) : ℝ) * q₂ = -(2 * γ + 2) by
          dsimp [q₂]; ring]] at hy2
  have hgη4 : η₀ ^ (-3 : ℝ) * gη ^ 4 ≤ Cη ^ 4 * R⁻¹ ^ 4 * η₀ ^ ((γ - 1) / (γ + 1)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgη hbd1 4) (by positivity)).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (η₀ ^ a) 4, ← Real.rpow_mul hη₀.le,
      mul_left_comm (η₀ ^ (-3 : ℝ)), ← Real.rpow_add hη₀]
    congr 2
    push_cast
    dsimp [a]
    field_simp [hpos.2.1.ne', hpos.2.2.ne']
    ring
  have hd2η2 : η₀ ^ (-1 : ℝ) * d2η ^ 2 ≤ Cη ^ 2 * R⁻¹ ^ 4 * η₀ ^ ((γ - 1) / (γ + 1)) := by
    have h2 : η₀ ^ (-1 + 2 * a) ≤ η₀ ^ ((γ - 1) / (γ + 1)) := by
      refine Real.rpow_le_rpow_of_exponent_ge hη₀ hη₁ ?_
      rw [show -1 + 2 * a = γ / (γ + 1) by
          dsimp [a]; field_simp [hpos.2.1.ne', hpos.2.2.ne']; ring,
        div_le_div_iff_of_pos_right hpos.2.2]
      linarith
    refine ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd2η hbd2 2)
      (by positivity)).trans_eq ?_).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hpow_eta : (η₀ ^ a) ^ 2 = η₀ ^ (2 * a) := by
      rw [← Real.rpow_natCast (η₀ ^ a) 2, ← Real.rpow_mul hη₀.le, mul_comm, Nat.cast_ofNat]
    rw [mul_pow, mul_pow, ← pow_mul, hpow_eta, mul_left_comm (η₀ ^ (-1 : ℝ)), ← Real.rpow_add hη₀]
  have ht2 : C₁ * w₀ ^ (γ - 1) * (η₀ ^ (-3 : ℝ) * gη ^ 4 + η₀ ^ (-1 : ℝ) * d2η ^ 2) ≤
      (1 / 8 : ℝ) * (w₀ ^ (γ + 1) * η₀) + K₂ * R ^ (-(2 * γ + 2)) := by
    have hsum : C₁ * w₀ ^ (γ - 1) * (η₀ ^ (-3 : ℝ) * gη ^ 4 + η₀ ^ (-1 : ℝ) * d2η ^ 2) ≤
        C₁ * (Cη ^ 4 + Cη ^ 2) * (w₀ ^ (γ - 1) * η₀ ^ ((γ - 1) / (γ + 1))) * R⁻¹ ^ 4 :=
      (mul_le_mul_of_nonneg_left (add_le_add hgη4 hd2η2) (by positivity)).trans_eq (by ring)
    dsimp [K₂]
    linarith
  have hz_pow : (4 * K) * R ^ (-(2 * γ + 2)) < w₀ ^ (γ + 1) * η₀ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hz_gt (by positivity : 0 < (γ + 1) / γ)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hR.le,
      show γ / (γ + 1) * ((γ + 1) / γ) = 1 by field_simp [hγ_pos.ne', hpos.2.2.ne'],
      Real.rpow_one, show -2 * γ * ((γ + 1) / γ) = -(2 * γ + 2) by
        field_simp [hγ_pos.ne']] at h1
    have hη_pow : η₀ ^ ((γ + 1) / γ) ≤ η₀ := (Real.rpow_le_rpow_of_exponent_ge hη₀ hη₁
      ((le_div_iff₀ hγ_pos).2 (by linarith))).trans_eq (Real.rpow_one η₀)
    have hz_le : (w₀ ^ γ * η₀) ^ ((γ + 1) / γ) ≤ w₀ ^ (γ + 1) * η₀ := by
      rw [Real.mul_rpow (by positivity) hη₀.le, ← Real.rpow_mul hw₀.le,
        mul_div_cancel₀ _ hγ_pos.ne']
      gcongr
    linarith
  dsimp [K] at hz_pow
  linarith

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
  let R := infDist x₀ (Ω : Set _)ᶜ
  let η := etaCutoff x₀ R k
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
    by_contra! hw0
    simp only [z, le_antisymm hw0 (sq_nonneg _), Real.zero_rpow hγ.ne', zero_mul] at hzy
    linarith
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

end DifferentialAndMaxPrinciple

section MainTheorems

/-- Interior gradient estimate part of **Theorem `them:0<p<,q>`** (TeX lines 445–459,
1205–1261) in `G_5`: for `N ≥ 2` and `(p, q) ∈ G_5`, there exist `c = c(N, p, q) > 0` and
`C = C(N, p, q) > 0` (independent of `M`, `Ω`, `u`, and `x`) such that any positive weak
solution `u` of `-Δu = u^p + M |∇u|^q` on a proper open domain `Ω ≠ ⊤` satisfying
`u ≤ c M^{2/(2p - (p+1)q)}` (when `q ≤ 2`) or `c M^{2/(2p - (p+1)q)} ≤ u` (when `q > 2`)
obeys `‖∇u(x)‖ / u(x) ≤ C dist(x, ∂Ω)^{-1}` for all `x ∈ Ω`. -/
theorem theorem_G5_estimate {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG5 N p q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {M : ℝ}, 0 < M →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
          (if q ≤ 2 then
            ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
              u x ≤ c * M ^ (2 / (2 * p - (p + 1) * q))
          else
            ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
              c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖∇ u x‖ / u x ≤ C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-1 : ℝ) := by
  let δ : ℝ := ((N : ℝ) + 3) / ((N : ℝ) - 1) - p
  let γ : ℝ := max ((4 * ((N : ℝ) - 1) + 4) ^ 2) (((3 / ((N : ℝ) - 1) + 1 / 4) / δ) ^ 2)
  obtain ⟨hγ_gt1, c, C₁, hc_pos, hC₁_pos, hineq⟩ := G5_diff_ineq hN hpq
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  let a : ℝ := (2 * γ + 1) / (2 * γ + 2)
  let k : ℕ := Nat.ceil (4 * γ + 4) + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_bound : 2 ≤ (1 - a) * (k : ℝ) := by
    have ha_pos : 0 < 1 - a := by
      dsimp [a]
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have hk_ge : 4 * γ + 4 ≤ (k : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      dsimp [k]
      norm_cast
      omega
    have h2eq : (2 : ℝ) = (1 - a) * (4 * γ + 4) := by
      dsimp [a]
      field_simp [show 2 * γ + 2 ≠ 0 by linarith]
      ring
    exact h2eq.trans_le (mul_le_mul_of_nonneg_left hk_ge ha_pos.le)
  obtain ⟨Cη, hCη, hη_bounds⟩ := etaCutoff_bounds (N := N) (by positivity : 0 ≤ a) hk_bound
  obtain ⟨K, hK_pos, hK_neg⟩ := G5_neg_rhs_of_gt hγ_gt1 hC₁_pos hCη
  let C : ℝ := (4 * K) ^ (1 / (2 * γ + 2))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨c, C, hc_pos, hC_pos, fun {M} hM {Ω u} hΩ hu hu_bd x₀ hx₀ ↦ ?_⟩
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
      have hu_y_bd : if q ≤ 2 then u y ≤ c * M ^ (2 / (2 * p - (p + 1) * q))
          else c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u y := by
        split_ifs at hu_bd ⊢ <;> exact hu_bd y (hsub34 hy)
      obtain ⟨hb1, hb2, _⟩ := hη_bounds x₀ hR hy
      exact (hineq hM hu hR hsub34 hk1 hy hw_pos hu_y_bd).trans_lt
        (hK_neg hR hw_pos (etaCutoff_pos_of_mem_ball hR k hy) (etaCutoff_le_one x₀ R k y)
          (norm_nonneg _) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hb1 hb2 hzy))
  have hA_eq : A ^ (2 * γ)⁻¹ = C * R ^ (-1 : ℝ) := by
    dsimp [A, C]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hR.le,
      show γ / (γ + 1) * (2 * γ)⁻¹ = 1 / (2 * γ + 2) from by
        field_simp [hγ_pos.ne', show γ + 1 ≠ 0 by linarith],
      show -2 * γ * (2 * γ)⁻¹ = (-1 : ℝ) from by field_simp [hγ_pos.ne']]
  rw [hA_eq] at hbd
  rwa [(hv_prop x₀ hx₀).2] at hbd

/-- **Theorem `them:0<p<,q>`** (TeX lines 445–459, 1205–1261): for `N ≥ 2` and
`(p, q) ∈ G_5` (`0 < p < (N + 3) / (N - 1)`, `q ≥ (N + 1) / (N - 1)`), there exist
`c, C > 0` (independent of `M`) such that every positive weak solution `u` of
`-Δu = u^p + M |∇u|^q` on a proper open domain `Ω ≠ ⊤` satisfying `u ≤ c M^{2/(2p - (p+1)q)}`
(for `q ≤ 2`) or `u ≥ c M^{2/(2p - (p+1)q)}` (for `q > 2`) obeys
`‖∇u(x)‖ / u(x) ≤ C dist(x, ∂Ω)^{-1}`, and no such positive weak solution exists on `ℝ^N`. -/
theorem theorem_G5 {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG5 N p q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ {M : ℝ}, 0 < M →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ},
          Ω ≠ ⊤ → IsWeakSolutionEq1 N M p q Ω u →
          (if q ≤ 2 then
            ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
              u x ≤ c * M ^ (2 / (2 * p - (p + 1) * q))
          else
            ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
              c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖∇ u x‖ / u x ≤ C * infDist x (Ω : Set (EuclideanSpace ℝ (Fin N)))ᶜ ^ (-1 : ℝ)) ∧
      (∀ {M : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        IsWeakSolutionEq1 N M p q ⊤ u →
        (if q ≤ 2 then ∀ x, u x ≤ c * M ^ (2 / (2 * p - (p + 1) * q))
         else ∀ x, c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) → False) := by
  obtain ⟨c, C, hc_pos, hC_pos, hEst⟩ := theorem_G5_estimate hN hpq
  refine ⟨c, C, hc_pos, hC_pos, @hEst, fun {M u} hu hu_bd ↦ ?_⟩
  refine not_isWeakSolutionEq1_of_grad_eq_zero hu fun x₀ ↦ ?_
  have hu_pos0 : 0 < u x₀ := hu.pos x₀ trivial
  have hbound : ∀ R : ℝ, 0 < R → ‖∇ u x₀‖ ≤ C * u x₀ * R⁻¹ := fun R hR ↦ by
    have hbd_dom : if q ≤ 2 then
        ∀ x ∈ ((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin N))) : Set _),
          u x ≤ c * M ^ (2 / (2 * p - (p + 1) * q))
      else
        ∀ x ∈ ((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin N))) : Set _),
          c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x := by
      split_ifs at hu_bd ⊢ <;> exact fun x _ ↦ hu_bd x
    have h1 := hEst hu.M_pos (ball_opens_ne_top (by omega : 0 < N) x₀ hR) (hu.mono le_top)
      hbd_dom x₀ (mem_ball_self hR)
    simp only [Opens.coe_mk, infDist_ball_compl (by omega : 0 < N) x₀ hR, Real.rpow_neg_one]
      at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hu_pos0.le
    rw [div_mul_cancel₀ _ hu_pos0.ne'] at h2
    linarith
  have ht_rhs : Tendsto (fun R : ℝ ↦ C * u x₀ * R⁻¹) atTop (𝓝 (C * u x₀ * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  rw [mul_zero] at ht_rhs
  have hnorm_le : ‖∇ u x₀‖ ≤ 0 := ge_of_tendsto ht_rhs
    (eventually_atTop.2 ⟨1, fun R hR1 ↦ hbound R (lt_of_lt_of_le zero_lt_one hR1)⟩)
  exact norm_le_zero_iff.1 hnorm_le

/-- Liouville nonexistence part of **Theorem `them:0<p<,q>`** (TeX lines 445–459, 1205–1261):
for `N ≥ 2` and `(p, q) ∈ G_5`, there exists `c = c(N, p, q) > 0` such that `-Δu = u^p + M |∇u|^q`
admits no positive weak solution on `ℝ^N` satisfying `u ≤ c M^{2/(2p - (p+1)q)}` (for `q ≤ 2`)
or `u ≥ c M^{2/(2p - (p+1)q)}` (for `q > 2`). -/
theorem theorem_G5_liouville {N : ℕ} (hN : 2 ≤ N) {p q : ℝ} (hpq : inG5 N p q) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {M : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ},
        IsWeakSolutionEq1 N M p q ⊤ u →
        (if q ≤ 2 then ∀ x, u x ≤ c * M ^ (2 / (2 * p - (p + 1) * q))
         else ∀ x, c * M ^ (2 / (2 * p - (p + 1) * q)) ≤ u x) → False := by
  obtain ⟨c, _, hc_pos, _, _, hLiouv⟩ := theorem_G5 hN hpq
  exact ⟨c, hc_pos, hLiouv⟩

end MainTheorems

end Papers.arxiv_2609_13738
