module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Moses Charikar, Prasanna Ramakrishnan, Kangning Wang,
   "An Exposition of Five Candidates Suffice for a Majority",
   arXiv:2606.14666 (v2), https://arxiv.org/abs/2606.14666.
   Original paper copyright (c) 2026 Moses Charikar, Prasanna Ramakrishnan, Kangning Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_14666.StabilityRecurrence

/-!
# Polynomial Inequalities for the Stability Recurrence Lower Bound (`arXiv:2606.14666`)

Technical degree-4 and degree-5 polynomial enclosure inequalities comparing
$(1 + 1/\ell + 1/\ell^2) \exp(y)$ against $\ell / ((u^* - 1) (r + 8)^2)$ in the proof of the
analytical lower bound `alphaRecLower_le_alphaRec` (`RecurrenceLowerBound.lean`).

## Main declarations

- `Papers.arxiv_2606_14666.poly4_ineq_neg_y`: degree-4 Taylor denominator bound for $y \le 0$.
- `Papers.arxiv_2606_14666.poly5_ineq_pos_y`: degree-5 Taylor denominator bound for $y > 0$.

## Source correspondence

- Supporting analytic estimates for the recurrence optimality bound in Section 3 (`main.tex`,
  line 414) of `arXiv:2606.14666v2`.
-/

@[expose] public section

namespace Papers.arxiv_2606_14666

section PolynomialBounds

private lemma uStar_lower_p : (351286 / 100000 : ℝ) ≤ uStar := uStar_mem_Icc.1
private lemma uStar_upper_p : uStar ≤ (351287 / 100000 : ℝ) := uStar_mem_Icc.2
private lemma uStar_sub_one_pos_p : 0 < uStar - 1 := by linarith [uStar_lower_p]
private lemma optimalStabilityConst_pos_p : 0 < optimalStabilityConst :=
  lt_trans (by norm_num) optimalStabilityConst_gt

private lemma poly4_high_z_of_bounds {u z0 : ℝ} (hu_lo : 351286 / 100000 ≤ u)
    (hu_hi : u ≤ 351287 / 100000) (hz0_pos : 0 < z0) (hz0_hi : 83 / 100 ≤ z0)
    (hz0_le : z0 ≤ u) :
    (u ^ 2 - (u - 1) * z0) / z0 ≤
      1 + (u - z0) + (u - z0) ^ 2 / 2 + (u - z0) ^ 3 / 6 + (u - z0) ^ 4 / 24 := by
  rw [div_le_iff₀ hz0_pos]
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = u - z0 := ⟨u - z0, rfl⟩
  have ht_nn : 0 ≤ t := by linarith
  have ht_eq : z0 = u - t := by linarith
  rw [show u - z0 = t from ht_def.symm, ht_eq]
  have hid :
      (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) * (u - t) - (u ^ 2 - (u - 1) * (u - t)) =
        t ^ 2 * ((u / 2 - 1) + (u / 6 - 1 / 2) * t + (u / 24 - 1 / 6) * t ^ 2 - t ^ 3 / 24) := by
    ring
  rw [← sub_nonneg, hid]
  refine mul_nonneg (sq_nonneg t) ?_
  have hc0 : (351286 / 200000 - 1 : ℝ) ≤ u / 2 - 1 := by linarith
  have hc1 : (351286 / 600000 - 1 / 2 : ℝ) * t ≤ (u / 6 - 1 / 2) * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht_nn
  have hc2 : (351286 / 2400000 - 1 / 6 : ℝ) * t ^ 2 ≤ (u / 24 - 1 / 6) * t ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  suffices hnum :
      0 ≤ (351286 / 200000 - 1 : ℝ) + (351286 / 600000 - 1 / 2 : ℝ) * t +
        (351286 / 2400000 - 1 / 6 : ℝ) * t ^ 2 - t ^ 3 / 24 by
    linarith
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = 27 / 10 - t := ⟨27 / 10 - t, rfl⟩
  have hh_nonneg : 0 ≤ h := by linarith
  rw [show t = 27 / 10 - h by linarith]
  have hsos : 0 ≤ (19 / 1000 : ℝ) + h * (16 / 100 + (h - 43 / 10) ^ 2 / 24) := by
    have hsq : 0 ≤ (h - 43 / 10) ^ 2 / 24 := by positivity
    nlinarith
  nlinarith [sq_nonneg h, mul_nonneg hh_nonneg (sq_nonneg h)]

private lemma poly4_mid_h_pure {h : ℝ} (hh_lo : 0 ≤ h) (hh_hi : h ≤ 3 / 10) :
    0 ≤ (1 / 10 : ℝ) + 5 * h - (72 / 10) * h ^ 2 - (31 / 10) * h ^ 3 -
      (6 / 10) * h ^ 4 - h ^ 5 / 24 := by
  have hh2 : h ^ 2 ≤ (3 / 10 : ℝ) * h := by nlinarith
  have hh3 : h ^ 3 ≤ (9 / 100 : ℝ) * h := by nlinarith [sq_nonneg h]
  have hh4 : h ^ 4 ≤ (27 / 1000 : ℝ) * h := by
    have h3_nn : 0 ≤ h ^ 3 := pow_nonneg hh_lo 3
    nlinarith
  have hh5 : h ^ 5 ≤ (81 / 10000 : ℝ) * h := by
    have h4_nn : 0 ≤ h ^ 4 := pow_nonneg hh_lo 4
    nlinarith
  linarith

private lemma poly4_mid_z_of_bounds {u c z0 : ℝ} (hu_lo : 351286 / 100000 ≤ u)
    (hu_hi : u ≤ 351287 / 100000) (hc_lo : 49108 / 10000 ≤ c) (hc_hi : c ≤ 491085 / 100000)
    (hz0_lo : 58 / 100 ≤ z0) (hz0_hi : z0 ≤ 85 / 100) :
    (u ^ 2 - (u - 1) * z0) / z0 - (65 / 35 : ℝ) * (c / z0 - c - 1) ≤
      1 + (u - z0) + (u - z0) ^ 2 / 2 + (u - z0) ^ 3 / 6 + (u - z0) ^ 4 / 24 := by
  have hz0_pos : 0 < z0 := by linarith
  rw [← sub_nonneg]
  suffices hmul :
      0 ≤ z0 *
        ((1 + (u - z0) + (u - z0) ^ 2 / 2 + (u - z0) ^ 3 / 6 + (u - z0) ^ 4 / 24) -
          ((u ^ 2 - (u - 1) * z0) / z0 - (65 / 35 : ℝ) * (c / z0 - c - 1))) from
    nonneg_of_mul_nonneg_right hmul hz0_pos
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = u - z0 := ⟨u - z0, rfl⟩
  have ht_eq : z0 = u - t := by linarith
  rw [show u - z0 = t from ht_def.symm, ht_eq]
  have hid :
      (u - t) *
        ((1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) -
          ((u ^ 2 - (u - 1) * (u - t)) / (u - t) -
            (65 / 35 : ℝ) * (c / (u - t) - c - 1))) =
        (u - t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) -
          (u ^ 2 - (u - 1) * (u - t)) + (65 / 35 : ℝ) * (c - (c + 1) * (u - t)) := by
    have hne : u - t ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hid]
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = t - 265 / 100 := ⟨t - 265 / 100, rfl⟩
  have hh_lo : 0 ≤ h := by linarith
  have hh_hi : h ≤ 3 / 10 := by linarith
  rw [show t = 265 / 100 + h by linarith]
  set d : ℝ := u - 265 / 100
  set P0 : ℝ := 1 + 265 / 100 + (265 / 100 : ℝ) ^ 2 / 2 + (265 / 100 : ℝ) ^ 3 / 6 +
    (265 / 100 : ℝ) ^ 4 / 24
  set P1 : ℝ := 1 + 265 / 100 + (265 / 100 : ℝ) ^ 2 / 2 + (265 / 100 : ℝ) ^ 3 / 6
  set P2 : ℝ := 1 / 2 + 265 / 200 + (265 / 100 : ℝ) ^ 2 / 4
  set P3 : ℝ := 1 / 6 + 265 / 600
  set A0 : ℝ := d * P0 - (u ^ 2 - (u - 1) * d) + (65 / 35 : ℝ) * (c - (c + 1) * d)
  set A1 : ℝ := d * P1 - P0 - (u - 1) + (65 / 35 : ℝ) * (c + 1)
  set A2 : ℝ := d * P2 - P1
  set A3 : ℝ := d * P3 - P2
  set A4 : ℝ := d / 24 - P3
  have hpoly_expand :
      (u - (265 / 100 + h)) *
          (1 + (265 / 100 + h) + (265 / 100 + h) ^ 2 / 2 +
            (265 / 100 + h) ^ 3 / 6 + (265 / 100 + h) ^ 4 / 24) -
        (u ^ 2 - (u - 1) * (u - (265 / 100 + h))) +
        (65 / 35 : ℝ) * (c - (c + 1) * (u - (265 / 100 + h))) =
        A0 + A1 * h + A2 * h ^ 2 + A3 * h ^ 3 + A4 * h ^ 4 - h ^ 5 / 24 := by
    dsimp [A0, A1, A2, A3, A4, P0, P1, P2, P3, d]
    ring
  rw [hpoly_expand]
  have hP3 : P3 = 73 / 120 := by dsimp [P3]; norm_num
  have hP2 : P2 = 5729 / 1600 := by dsimp [P2]; norm_num
  have hP1 : P1 = 492617 / 48000 := by dsimp [P1]; norm_num
  have hP0 : P0 = 47299841 / 3840000 := by dsimp [P0]; norm_num
  have hd_lo : 351286 / 100000 - 265 / 100 ≤ d := by dsimp [d]; linarith
  have hd_hi : d ≤ 351287 / 100000 - 265 / 100 := by dsimp [d]; linarith
  have hcu : (c + 1) * d ≤ (491085 / 100000 + 1) * (351287 / 100000 - 265 / 100) :=
    mul_le_mul (by linarith) hd_hi (by linarith) (by norm_num)
  have hud : (351286 / 100000 - 1 : ℝ) * (351286 / 100000 - 265 / 100) ≤ (u - 1) * d :=
    mul_le_mul (by linarith) hd_lo (by norm_num) (by linarith)
  have hu_sq_ub : u ^ 2 ≤ (351287 / 100000 : ℝ) ^ 2 := by nlinarith
  have hc0 : (1 / 10 : ℝ) ≤ A0 := by dsimp [A0]; rw [hP0]; linarith
  have hc1 : 5 * h ≤ A1 * h :=
    mul_le_mul_of_nonneg_right (by dsimp [A1]; rw [hP1, hP0]; linarith) hh_lo
  have hc2 : -(72 / 10 : ℝ) * h ^ 2 ≤ A2 * h ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp [A2]; rw [hP2, hP1]; linarith) (sq_nonneg h)
  have hc3 : -(31 / 10 : ℝ) * h ^ 3 ≤ A3 * h ^ 3 :=
    mul_le_mul_of_nonneg_right (by dsimp [A3]; rw [hP3, hP2]; linarith) (pow_nonneg hh_lo 3)
  have hc4 : -(6 / 10 : ℝ) * h ^ 4 ≤ A4 * h ^ 4 :=
    mul_le_mul_of_nonneg_right (by dsimp [A4]; rw [hP3]; linarith) (pow_nonneg hh_lo 4)
  have hpure := poly4_mid_h_pure hh_lo hh_hi
  linarith

private lemma q5_lower_of_bounds {u y : ℝ} (hu_lo : 351286 / 100000 ≤ u)
    (hu_hi : u ≤ 351287 / 100000) (hy0 : 0 < y) (hy_ub : y < 7 / 5) :
    (u - (u - 1) * y) / (u + y) ≤
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 := by
  have huy_pos : 0 < u + y := by linarith
  rw [div_le_iff₀ huy_pos, ← sub_nonneg]
  have hid_q5 :
      (1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120) * (u + y) -
        (u - (u - 1) * y) =
        y ^ 2 * ((u / 2 - 1) - (u / 6 - 1 / 2) * y +
          (u / 24 - 1 / 6) * y ^ 2 + (1 / 24 - u / 120) * y ^ 3 - y ^ 4 / 120) := by
    ring
  rw [hid_q5]
  refine mul_nonneg (sq_nonneg y) ?_
  have ht1 : (63 / 100 : ℝ) ≤ (u / 2 - 1) - (u / 6 - 1 / 2) * y := by
    have hcoef : u / 6 - 1 / 2 ≤ 351287 / 600000 - 1 / 2 := by linarith
    have hmul : (u / 6 - 1 / 2) * y ≤ (351287 / 600000 - 1 / 2) * (7 / 5) :=
      mul_le_mul hcoef hy_ub.le hy0.le (by norm_num)
    linarith
  have ht2 : -(21 / 1000 : ℝ) * (49 / 25) ≤ (u / 24 - 1 / 6) * y ^ 2 := by
    have hcoef : -(21 / 1000 : ℝ) ≤ u / 24 - 1 / 6 := by linarith
    have hy2 : y ^ 2 ≤ 49 / 25 := by nlinarith
    nlinarith [sq_nonneg y]
  have ht3 : 0 ≤ (1 / 24 - u / 120) * y ^ 3 :=
    mul_nonneg (by linarith) (pow_nonneg hy0.le 3)
  have ht4 : -(2401 / 625 : ℝ) / 120 ≤ -y ^ 4 / 120 := by
    have hy4 : y ^ 4 ≤ (7 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hy0.le hy_ub.le 4
    linarith
  linarith

private lemma poly4_ineq_neg_y_low_z0 {u c R z0 x : ℝ} {ℓ : ℕ}
    (hu_lo : 351286 / 100000 ≤ u) (hu_hi : u ≤ 351287 / 100000) (hc_eq : c = u ^ 2 / (u - 1))
    (hc_gt : 49108 / 10000 < c) (hc_lt : c < 491085 / 100000)
    (hR_ge64 : 64 ≤ R) (hR : R < c * ℓ) (hℓ_ge13 : 13 ≤ ℓ)
    (hz0_def : z0 = ℓ * c / (R + ℓ + 35)) (hz0_le : z0 ≤ u) (ht_lt_x : u - z0 < x) :
    (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) ≤
      (ℓ / ((u - 1) * R)) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) := by
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hu_ne : u ≠ 0 := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hM_pos : 0 < R + ℓ + 35 := by positivity
  have hc_pos : 0 < c := by linarith
  obtain ⟨W, hW_def⟩ : ∃ W : ℝ, W = (u - 1) * R / ℓ := ⟨(u - 1) * R / ℓ, rfl⟩
  have hW_pos : 0 < W := by rw [hW_def]; positivity
  have hW_eq : ℓ / ((u - 1) * R) = W⁻¹ := by rw [hW_def, inv_div]
  rw [hW_eq, le_inv_mul_iff₀ hW_pos]
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = (u ^ 2 - (u - 1) * z0) / z0 :=
    ⟨(u ^ 2 - (u - 1) * z0) / z0, rfl⟩
  have hz0_pos : 0 < z0 := by rw [hz0_def]; positivity
  have hA_eq2 : A = (u - 1) * (R + 35) / ℓ := by
    rw [hA_def, hz0_def, hc_eq]
    field_simp [hu_ne, hu1_pos.ne', hℓ_pos.ne', hM_pos.ne']
    ring
  have hW_sub : W = A - 35 * (u - 1) / ℓ := by rw [hW_def, hA_eq2]; ring
  have hA_ub : A < u ^ 2 + 35 * (u - 1) / 13 := by
    rw [hA_eq2]
    have hR_lt : (u - 1) * R / ℓ < u ^ 2 := by
      have hR' : R < (u ^ 2 / (u - 1)) * ℓ := by rw [← hc_eq]; exact hR
      rw [div_lt_iff₀ hℓ_pos]
      have hmul := mul_lt_mul_of_pos_left hR' hu1_pos
      field_simp [hu1_pos.ne'] at hmul
      linarith
    have h35_le : 35 * (u - 1) / ℓ ≤ 35 * (u - 1) / 13 := by
      gcongr
      exact_mod_cast hℓ_ge13
    have hsplit : (u - 1) * (R + 35) / ℓ = (u - 1) * R / ℓ + 35 * (u - 1) / ℓ := by ring
    linarith
  have h65 : (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) * (A - 35 * (u - 1) / ℓ) ≤
      A - 65 / (ℓ : ℝ) := by
    have hid_mul :
        (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) * (A - 35 * (u - 1) / ℓ) - (A - 65 / (ℓ : ℝ)) =
          (1 / (ℓ : ℝ)) * ((1 + 1 / (ℓ : ℝ)) * A -
            35 * (u - 1) * (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) + 65) := by
      ring
    rw [← sub_nonpos, hid_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have hℓ_ge : (13 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_ge13
    have h1u_le : 1 + 1 / (ℓ : ℝ) ≤ 14 / 13 := by
      have : 1 / (ℓ : ℝ) ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) hℓ_ge
      linarith
    have hu_sq_ub : u ^ 2 ≤ (351287 / 100000 : ℝ) ^ 2 := by nlinarith
    have hA_num : A < 192 / 10 := by linarith
    have hprod_A : (1 + 1 / (ℓ : ℝ)) * A ≤ (14 / 13) * (192 / 10) := by
      have hA_pos : 0 < A := by rw [hA_eq2]; positivity
      exact mul_le_mul h1u_le hA_num.le hA_pos.le (by norm_num)
    have h35_lb : 35 * (u - 1) * (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) ≥ 35 * (u - 1) := by
      have h1_le : 1 ≤ 1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2 := by
        have : 0 ≤ 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2 := by positivity
        linarith
      exact le_mul_of_one_le_right (by linarith) h1_le
    linarith
  have ht_nonneg : 0 ≤ u - z0 := sub_nonneg.mpr hz0_le
  have hp4_mono :
      1 + (u - z0) + (u - z0) ^ 2 / 2 + (u - z0) ^ 3 / 6 + (u - z0) ^ 4 / 24 ≤
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    gcongr
  rw [hW_sub, mul_comm (A - 35 * (u - 1) / ℓ)]
  rcases le_or_gt (83 / 100 : ℝ) z0 with hz0_high | hz0_low
  · have hA_le : A - 65 / (ℓ : ℝ) ≤ A := by
      have : 0 ≤ 65 / (ℓ : ℝ) := by positivity
      linarith
    have hhigh := poly4_high_z_of_bounds hu_lo hu_hi hz0_pos hz0_high hz0_le
    rw [← hA_def] at hhigh
    exact h65.trans (hA_le.trans (hhigh.trans hp4_mono))
  · have hz0_lb : (58 / 100 : ℝ) ≤ z0 := by
      have hℓ_ge14 : 14 ≤ ℓ := by
        by_contra hlt
        have h13 : (ℓ : ℝ) ≤ 13 := by exact_mod_cast (by omega : ℓ ≤ 13)
        have hcℓ_lt : c * ℓ ≤ (491085 / 100000 : ℝ) * 13 :=
          mul_le_mul hc_lt.le h13 (by positivity) (by norm_num)
        linarith
      have hM_ub : R + ℓ + 35 < (c + 1) * ℓ + 35 := by linarith
      have h1 : ℓ * c / ((c + 1) * ℓ + 35) < z0 := by
        rw [hz0_def]
        exact div_lt_div_of_pos_left (mul_pos hℓ_pos hc_pos) hM_pos hM_ub
      have h2 : (58 / 100 : ℝ) ≤ ℓ * c / ((c + 1) * ℓ + 35) := by
        rw [le_div_iff₀ (by positivity)]
        have hℓ_ge : (14 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_ge14
        have hmul_c : ((58 / 100 : ℝ) * (c + 1) + 203 / 140) * ℓ ≤ c * ℓ := by
          have hc_ineq : (58 / 100 : ℝ) * (c + 1) + 203 / 140 ≤ c := by linarith
          exact mul_le_mul_of_nonneg_right hc_ineq hℓ_pos.le
        have h35_le : (58 / 100 : ℝ) * 35 ≤ (203 / 140 : ℝ) * ℓ := by linarith
        linarith
      exact h2.trans h1.le
    have h65_lb : (65 / 35 : ℝ) * (c / z0 - c - 1) < 65 / (ℓ : ℝ) := by
      have h35_lt : c - (c + 1) * z0 < 35 * z0 / ℓ := by
        have h1 : ℓ * c = z0 * (R + ℓ + 35) := by rw [hz0_def]; field_simp [hM_pos.ne']
        have h2 : z0 * (R + ℓ + 35) < z0 * ((c + 1) * ℓ + 35) :=
          mul_lt_mul_of_pos_left (by linarith) hz0_pos
        rw [← sub_pos]
        have hdiff : 35 * z0 / ℓ - (c - (c + 1) * z0) =
            (z0 * ((c + 1) * ℓ + 35) - ℓ * c) / ℓ := by
          field_simp [hℓ_pos.ne']
          ring
        rw [hdiff]
        exact div_pos (by linarith) hℓ_pos
      have hdiv_z0 : c / z0 - c - 1 < 35 / (ℓ : ℝ) := by
        have hmul := div_lt_div_of_pos_right h35_lt hz0_pos
        have hL : (c - (c + 1) * z0) / z0 = c / z0 - c - 1 := by
          field_simp [hz0_pos.ne']
          ring
        have hR_eq : 35 * z0 / ℓ / z0 = 35 / (ℓ : ℝ) := by
          field_simp [hz0_pos.ne', hℓ_pos.ne']
        linarith
      have hmul65 := mul_lt_mul_of_pos_left hdiv_z0 (by norm_num : (0 : ℝ) < 65 / 35)
      have h65_eq : (65 / 35 : ℝ) * (35 / (ℓ : ℝ)) = 65 / (ℓ : ℝ) := by ring
      linarith
    have hA_le : A - 65 / (ℓ : ℝ) ≤ A - (65 / 35 : ℝ) * (c / z0 - c - 1) := by linarith
    have hmid := poly4_mid_z_of_bounds hu_lo hu_hi hc_gt.le hc_lt.le hz0_lb (by linarith)
    rw [← hA_def] at hmid
    exact h65.trans (hA_le.trans (hmid.trans hp4_mono))

private lemma poly4_ineq_neg_y_of_bounds {u c r s : ℝ} {ℓ : ℕ}
    (hu_lo : 351286 / 100000 ≤ u) (hu_hi : u ≤ 351287 / 100000) (hc_eq : c = u ^ 2 / (u - 1))
    (hc_gt : 49108 / 10000 < c) (hc_lt : c < 491085 / 100000)
    (hr : 0 ≤ r) (hs : 0 < s) (hsr : s ^ 2 = r ^ 2 + ℓ) (hR : (r + 8) ^ 2 < c * ℓ)
    (hy : ℓ * c / (s ^ 2 + 16 * s + 59) - u ≤ 0) :
    let x := -(ℓ * c / (s ^ 2 + 16 * s + 59) - u)
    (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) ≤
      (ℓ / ((u - 1) * (r + 8) ^ 2)) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) := by
  intro x
  have hc_lt5 : c < 5 := by linarith
  have hc_pos : 0 < c := by linarith
  have hℓ_ge13 : 13 ≤ ℓ := by
    have h64 : (64 : ℝ) ≤ (r + 8) ^ 2 := by nlinarith
    have h5ℓ : (64 : ℝ) < 5 * ℓ := by nlinarith [show (0 : ℝ) ≤ ℓ from Nat.cast_nonneg ℓ]
    by_contra hlt
    have h12 : (ℓ : ℝ) ≤ 12 := by exact_mod_cast (by omega : ℓ ≤ 12)
    have h64_60 : (64 : ℝ) < 5 * 12 :=
      lt_of_lt_of_le h5ℓ (mul_le_mul_of_nonneg_left h12 (by norm_num))
    norm_num at h64_60
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hR_lt5 : (r + 8) ^ 2 < 5 * ℓ := by nlinarith
  have hs_gt : r + 5 / 2 < s := by
    have hsq : (r + 5 / 2) ^ 2 < r ^ 2 + (ℓ : ℝ) := by nlinarith [sq_nonneg (r - 9 / 2)]
    nlinarith [show (r + 5 / 2) ^ 2 < s ^ 2 by linarith]
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = (r + 8) ^ 2 := ⟨(r + 8) ^ 2, rfl⟩
  have hR_ge64 : 64 ≤ R := by rw [hR_def]; nlinarith
  have hD_gt : R + ℓ + 35 < s ^ 2 + 16 * s + 59 := by rw [hR_def]; linarith
  have hD_pos : 0 < s ^ 2 + 16 * s + 59 := by positivity
  have hM_pos : 0 < R + ℓ + 35 := by positivity
  obtain ⟨z0, hz0_def⟩ : ∃ z0 : ℝ, z0 = ℓ * c / (R + ℓ + 35) := ⟨ℓ * c / (R + ℓ + 35), rfl⟩
  have hu1_pos : 0 < u - 1 := by linarith
  rcases lt_or_ge u z0 with hz0_gt | hz0_le
  · have hstep1 : (u - 1) * (R + 35) < ℓ := by
      have hmul : u * (R + ℓ + 35) < ℓ * c := (lt_div_iff₀ hM_pos).mp (hz0_def ▸ hz0_gt)
      rw [hc_eq, mul_div_assoc'] at hmul
      have hmul2 : u * (R + ℓ + 35) * (u - 1) < ℓ * u ^ 2 := (lt_div_iff₀ hu1_pos).mp hmul
      nlinarith
    have hratio1 : 1 + 35 / R < ℓ / ((u - 1) * R) := by
      rw [← sub_pos]
      have hdiff : ℓ / ((u - 1) * R) - (1 + 35 / R) =
          (ℓ - (u - 1) * (R + 35)) / ((u - 1) * R) := by
        field_simp [hu1_pos.ne', (by linarith : R ≠ 0)]
      rw [hdiff]
      exact div_pos (sub_pos.mpr hstep1) (by positivity)
    have hratio2 : 1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2 ≤ 1 + 35 / R := by
      have h35 : 7 / (ℓ : ℝ) ≤ 35 / R := by rw [div_le_div_iff₀ hℓ_pos (by linarith)]; linarith
      have h12 : 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2 ≤ 7 / (ℓ : ℝ) := by
        have hℓ_ge : (13 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_ge13
        rw [← sub_nonneg]
        have hdiff : 7 / (ℓ : ℝ) - (1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) =
            (6 * ℓ - 1) / (ℓ : ℝ) ^ 2 := by field_simp [hℓ_pos.ne']; ring
        rw [hdiff]
        exact div_nonneg (by linarith) (by positivity)
      linarith
    have hx_nonneg : 0 ≤ x := neg_nonneg.mpr hy
    have hp4_ge1 : 1 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      have : 0 ≤ x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
      linarith
    rw [← hR_def]
    calc
      1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2 ≤ ℓ / ((u - 1) * R) := hratio2.trans hratio1.le
      _ = (ℓ / ((u - 1) * R)) * 1 := (mul_one _).symm
      _ ≤ (ℓ / ((u - 1) * R)) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) :=
        mul_le_mul_of_nonneg_left hp4_ge1 (by positivity)
  · have hz_lt_z0 : ℓ * c / (s ^ 2 + 16 * s + 59) < z0 := by
      rw [hz0_def]; exact div_lt_div_of_pos_left (mul_pos hℓ_pos hc_pos) hM_pos hD_gt
    have ht_lt_x : u - z0 < x := by dsimp [x]; linarith
    have hR' : R < c * ℓ := by rw [hR_def]; exact hR
    rw [← hR_def]
    exact poly4_ineq_neg_y_low_z0 hu_lo hu_hi hc_eq hc_gt hc_lt hR_ge64 hR' hℓ_ge13
      hz0_def hz0_le ht_lt_x

/-- Degree-4 Taylor denominator estimate for `alphaRecLower_le_alphaRec` in the regime
$y \le 0$. -/
lemma poly4_ineq_neg_y {r s : ℝ} {ℓ : ℕ} (hr : 0 ≤ r) (hs : 0 < s)
    (hsr : s ^ 2 = r ^ 2 + ℓ) (hR : (r + 8) ^ 2 < optimalStabilityConst * ℓ)
    (hy : ℓ * optimalStabilityConst / (s ^ 2 + 16 * s + 59) - uStar ≤ 0) :
    let x := -(ℓ * optimalStabilityConst / (s ^ 2 + 16 * s + 59) - uStar)
    (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) ≤
      (ℓ / ((uStar - 1) * (r + 8) ^ 2)) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) :=
  poly4_ineq_neg_y_of_bounds uStar_lower_p uStar_upper_p rfl
    optimalStabilityConst_gt optimalStabilityConst_lt hr hs hsr hR hy

/-- Degree-5 Taylor denominator estimate for `alphaRecLower_le_alphaRec` in the regime
$y > 0$. -/
lemma poly5_ineq_pos_y {r s : ℝ} {ℓ : ℕ} (hr : 0 ≤ r) (hs : 0 < s)
    (hsr : s ^ 2 = r ^ 2 + ℓ)
    (hy : 0 < ℓ * optimalStabilityConst / (s ^ 2 + 16 * s + 59) - uStar) :
    let y := ℓ * optimalStabilityConst / (s ^ 2 + 16 * s + 59) - uStar
    0 < 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ∧
      (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) ≤
        (ℓ / ((uStar - 1) * (r + 8) ^ 2)) *
          (1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120) := by
  intro y
  have hℓ_pos : (0 : ℝ) < ℓ := by
    by_contra hle
    have hℓ0 : ℓ = 0 := Nat.eq_zero_of_not_pos (by exact_mod_cast hle)
    rw [hℓ0] at hy
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_sub, neg_pos] at hy
    linarith [uStar_lower_p]
  have hD_pos : 0 < s ^ 2 + 16 * s + 59 := by positivity
  have hu1_pos : 0 < uStar - 1 := uStar_sub_one_pos_p
  have hℓ_gt : (uStar - 1) * (r ^ 2 + 16 * s + 59) < ℓ := by
    have hmul : uStar * (s ^ 2 + 16 * s + 59) < ℓ * optimalStabilityConst :=
      (lt_div_iff₀ hD_pos).mp (sub_pos.mp hy)
    have hc_eq : optimalStabilityConst = uStar ^ 2 / (uStar - 1) := rfl
    rw [hc_eq, mul_div_assoc'] at hmul
    have hmul2 : uStar * (s ^ 2 + 16 * s + 59) * (uStar - 1) < ℓ * uStar ^ 2 :=
      (lt_div_iff₀ hu1_pos).mp hmul
    have hu_pos : 0 < uStar := by linarith [uStar_lower_p]
    have hmul3 : (s ^ 2 + 16 * s + 59) * (uStar - 1) < ℓ * uStar := by nlinarith
    rw [hsr] at hmul3
    linarith
  have hℓ_ge188 : 188 ≤ ℓ := by
    have hmul1 : (251 / 100 : ℝ) * (r ^ 2 + 16 * s + 59) < (uStar - 1) * (r ^ 2 + 16 * s + 59) :=
      mul_lt_mul_of_pos_right (by linarith [uStar_lower_p]) (by positivity)
    have h187 : (187 : ℝ) < ℓ := by nlinarith [sq_nonneg r]
    exact Nat.succ_le_of_lt (by exact_mod_cast h187)
  have hs_gt : r + 85 / 16 < s := by
    have hmul1 : (25 / 10 : ℝ) * (r ^ 2 + 16 * s + 59) < (uStar - 1) * (r ^ 2 + 16 * s + 59) :=
      mul_lt_mul_of_pos_right (by linarith [uStar_lower_p]) (by positivity)
    have hsq : (r + 85 / 16) ^ 2 < s ^ 2 := by nlinarith [sq_nonneg (r - 2)]
    nlinarith
  have hR_le : (r + 8) ^ 2 ≤ r ^ 2 + 16 * s - 21 := by nlinarith
  have hD_sub : r ^ 2 + 16 * s + 59 = ℓ * (optimalStabilityConst / (uStar + y) - 1) := by
    dsimp [y]
    rw [show uStar + (ℓ * optimalStabilityConst / (s ^ 2 + 16 * s + 59) - uStar) =
      ℓ * optimalStabilityConst / (s ^ 2 + 16 * s + 59) by ring]
    field_simp [hD_pos.ne', hℓ_pos.ne', optimalStabilityConst_pos_p.ne']
    linarith [hsr]
  have hR_ub : (r + 8) ^ 2 ≤ ℓ * (optimalStabilityConst / (uStar + y) - 1) - 80 := by linarith
  let W : ℝ := (uStar - 1) * (r + 8) ^ 2 / ℓ
  let V : ℝ := (uStar - (uStar - 1) * y) / (uStar + y)
  have huy_pos : 0 < uStar + y := by linarith [uStar_lower_p]
  have hW_pos : 0 < W := by positivity
  have hW_le : W ≤ V - 200 / (ℓ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hR_ub hu1_pos.le
    have h2 : (uStar - 1) * (ℓ * (optimalStabilityConst / (uStar + y) - 1) - 80) =
        ℓ * V - 80 * (uStar - 1) := by
      dsimp [V]
      have hc_eq : optimalStabilityConst = uStar ^ 2 / (uStar - 1) := rfl
      rw [hc_eq]
      field_simp [hu1_pos.ne', huy_pos.ne']
      ring
    have h80 : (200 : ℝ) ≤ 80 * (uStar - 1) := by linarith [uStar_lower_p]
    have h4 := div_le_div_of_nonneg_right (by linarith : (uStar - 1) * (r + 8) ^ 2 ≤ ℓ * V - 200)
      hℓ_pos.le
    have h4_eq : (ℓ * V - 200) / ℓ = V - 200 / (ℓ : ℝ) := by field_simp [hℓ_pos.ne']
    dsimp [W]
    linarith
  have hV_lt1 : V < 1 := by dsimp [V]; rw [div_lt_one huy_pos]; nlinarith
  have hprod_le_V : (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) * W ≤ V := by
    have hℓ_ge : (188 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_ge188
    have h12 : 1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2 ≤ 1 + 2 / (ℓ : ℝ) := by
      have hinv2 := one_div_le_one_div_of_le hℓ_pos (by nlinarith : (ℓ : ℝ) ≤ ℓ ^ 2)
      have hadd := add_le_add_right hinv2 (1 + 1 / (ℓ : ℝ))
      linarith [show 1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) = 1 + 2 / (ℓ : ℝ) by ring]
    have hmul1 := mul_le_mul h12 hW_le hW_pos.le (by positivity)
    have hid_v : (1 + 2 / (ℓ : ℝ)) * (V - 200 / (ℓ : ℝ)) - V =
        (2 * V - 200) / (ℓ : ℝ) - 400 / (ℓ : ℝ) ^ 2 := by ring
    have hneg : (2 * V - 200) / (ℓ : ℝ) - 400 / (ℓ : ℝ) ^ 2 ≤ 0 := by
      have ht1 : (2 * V - 200) / (ℓ : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hℓ_pos.le
      have ht2 : 0 ≤ 400 / (ℓ : ℝ) ^ 2 := by positivity
      linarith
    linarith
  have hlt_c : uStar + y < optimalStabilityConst := by
    dsimp [y]
    have hlt_D : (ℓ : ℝ) < s ^ 2 + 16 * s + 59 := by nlinarith
    rw [show uStar + (ℓ * optimalStabilityConst / (s ^ 2 + 16 * s + 59) - uStar) =
      ℓ * optimalStabilityConst / (s ^ 2 + 16 * s + 59) by ring,
      div_lt_iff₀ hD_pos, mul_comm optimalStabilityConst]
    exact mul_lt_mul_of_pos_right hlt_D optimalStabilityConst_pos_p
  have hy_ub : y < 7 / 5 := by linarith [uStar_lower_p, optimalStabilityConst_lt]
  have hV_pos : 0 < V := by
    dsimp [V]
    refine div_pos ?_ huy_pos
    have hc_eq : optimalStabilityConst = uStar ^ 2 / (uStar - 1) := rfl
    rw [hc_eq] at hlt_c
    have hmul := (lt_div_iff₀ hu1_pos).mp hlt_c
    nlinarith
  have hV_le_q5 := q5_lower_of_bounds uStar_lower_p uStar_upper_p hy hy_ub
  have hq5_pos : 0 < 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 :=
    lt_of_lt_of_le hV_pos hV_le_q5
  have hfinal_mul :
      W * (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) ≤
        1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 := by
    rw [mul_comm]
    exact hprod_le_V.trans hV_le_q5
  have hW_eq : ℓ / ((uStar - 1) * (r + 8) ^ 2) = W⁻¹ := by dsimp [W]; rw [inv_div]
  rw [hW_eq, le_inv_mul_iff₀ hW_pos]
  exact ⟨hq5_pos, hfinal_mul⟩

end PolynomialBounds

end Papers.arxiv_2606_14666
