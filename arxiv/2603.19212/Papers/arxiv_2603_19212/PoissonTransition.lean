module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2603_19212.PoissonRegimes

/-!
# Phase Transitions for the Weighted Poisson Sum (Proposition 1.5)

Assembly of Proposition 1.5 and the supercritical Stirling conversion in the proof of Theorem 1.2
of Jeremy Schlitt, *Multiplication tables for integers with restricted prime factors*
(`arXiv:2603.19212v2`), combining the five asymptotic regimes `(i)`–`(v)` proved in
`PoissonRegimes.lean`.

## Main declarations

- `Papers.arxiv_2603_19212.poissonWeightedSum_asymp`: Proposition 1.5.
- `Papers.arxiv_2603_19212.poisson_supercritical_term_asymp` and
  `Papers.arxiv_2603_19212.poissonWeightedSum_transition_asymp`: Stirling conversion connecting
  Proposition 1.5 to `transitionExp` and `transitionFactor` in Theorem 1.2.

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Section 1: `poissonWeightedSum_asymp`,
  `poisson_supercritical_term_asymp`, `poissonWeightedSum_transition_asymp`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

/-! ### Local Logarithm Helpers -/

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring

private lemma inv_log_four_bounds :
    (71 / 100 : ℝ) < 1 / Real.log 4 ∧ 1 / Real.log 4 < (73 / 100 : ℝ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h4pos : 0 < Real.log 4 := by linarith [log_four_eq]
  exact ⟨(lt_div_iff₀ h4pos).mpr (by linarith [log_four_eq]),
    (div_lt_iff₀ h4pos).mpr (by linarith [log_four_eq])⟩

private lemma log_log_gt {a y : ℝ} (hy : Real.exp (Real.exp a) < y) :
    a < Real.log (Real.log y) := by
  have h1 : Real.exp a < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos _) hy; rwa [Real.log_exp] at this
  have h2 := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2

/-! ### Proposition 1.5 and Stirling Conversion for Theorem 1.2 -/

/-- **Proposition 1.5**: uniform two-sided asymptotic for the weighted
Poisson sum `poissonWeightedSum (poissonParam δ y) (thresholdIdx y)` across the entire range
`δ ∈ [c, 1]` and `y > y₀`, obtained by assembling regimes `(i)`–`(v)`. -/
theorem poissonWeightedSum_asymp {c : ℝ} (hc : 0 < c) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {y δ : ℝ}, y₀ < y → c ≤ δ → δ ≤ 1 →
        let lam := poissonParam δ y
        let v := thresholdIdx y
        let rhs :=
          if δ ≤ 1 / Real.log 4 then
            Real.exp lam * max (1 / Real.log 4 - δ) (1 / Real.sqrt (Real.log (Real.log y)))
          else
            (lam ^ v / (v.factorial : ℝ)) /
              max ((δ - 1 / Real.log 4) ^ 2 * Real.log (Real.log y)) 1
        C₁ * rhs ≤ poissonWeightedSum lam v ∧ poissonWeightedSum lam v ≤ C₂ * rhs := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo := Real.log_two_gt_d9; have hlog2_hi := Real.log_two_lt_d9
  have ⟨h4lo, h4hi⟩ := inv_log_four_bounds
  set c' : ℝ := min c (1 / 10)
  have hc'_pos : 0 < c' := lt_min hc (by norm_num)
  obtain ⟨y₁, A₁, B₁, _, hA₁, hB₁, hreg1⟩ :=
    poissonWeightedSum_regime_i hc'_pos (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨y₂, A₂, B₂, _, hA₂, hB₂, hreg2⟩ :=
    poissonWeightedSum_regime_ii (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨Λ₃, A₃, B₃, _, hA₃, hB₃, hreg3⟩ := poissonWeightedSum_regime_iii
  obtain ⟨Λ₄, A₄, B₄, _, hA₄, hB₄, hreg4⟩ := poissonWeightedSum_regime_iv
  obtain ⟨Λ₅, A₅, B₅, _, hA₅, hB₅, hreg5⟩ := poissonWeightedSum_regime_v
  set c_st1 := Real.exp (-(61 / 12 : ℝ)) / Real.sqrt (12 * Real.pi / 5)
  set c_st2 := Real.exp 5 / Real.sqrt (8 * Real.pi / 5)
  have hc_st1_pos : 0 < c_st1 := by positivity
  have hc_st2_pos : 0 < c_st2 := by positivity
  let L_thr := max (max ((10 : ℝ) ^ 4) Λ₃) (max Λ₄ Λ₅)
  let y₀ := max (max y₁ y₂) (Real.exp (Real.exp L_thr))
  have hy₀_gt : Real.exp (Real.exp 1) < y₀ := by
    have h104 : ((10 : ℝ) ^ 4) ≤ L_thr := (le_max_left _ _).trans (le_max_left _ _)
    exact (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith))).trans_le (le_max_right _ _)
  let C₁ := min (min A₁ (A₂ / 20000))
    (min (min (A₃ / Real.sqrt 2) (A₃ / c_st2)) (min (A₄ / 4) (A₅ / 100)))
  let C₂ := max (max (100 * B₁) (2 * B₂))
    (max (max B₃ (B₃ / c_st1)) (max (2 * B₄) (40 * B₅)))
  have hC₁_pos : 0 < C₁ := lt_min (lt_min hA₁ (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity : 0 < 100 * B₁)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨y₀, C₁, C₂, hy₀_gt, hC₁_pos, hC₂_pos, fun {y δ} hy hcδ hδ1 ↦ ?_⟩
  have hy₁ : y₁ < y := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hy
  have hy₂ : y₂ < y := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hy
  set L := Real.log (Real.log y)
  have hL_gt : L_thr < L := log_log_gt (lt_of_le_of_lt (le_max_right _ _) hy)
  have hL4 : (10 ^ 4 : ℝ) ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_gt.le
  have hL_pos : 0 < L := by linarith only [hL4]
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqL100 : 100 ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_le_sqrt (by linarith only [hL4])
  set lam := poissonParam δ y; set v := thresholdIdx y
  have hlam_eq : lam = 2 * δ * L := poissonParam_def δ y
  have hv_le : (v : ℝ) ≤ L / Real.log 2 := by
    dsimp only [v]; rw [thresholdIdx_def]; exact Nat.floor_le (by positivity)
  have hv_gt : L / Real.log 2 - 1 < (v : ℝ) := by
    dsimp only [v]; rw [thresholdIdx_def]; linarith [Nat.lt_floor_add_one (L / Real.log 2)]
  have hlam_sub_v_eq : lam - (v : ℝ) =
      2 * (δ - 1 / Real.log 4) * L + (L / Real.log 2 - (v : ℝ)) := by
    have h4 : 2 * (1 / Real.log 4) * L = L / Real.log 2 := by
      rw [log_four_eq]; field_simp [hlog2.ne']
    rw [hlam_eq]; linarith only [h4]
  split_ifs with hδ_crit
  · by_cases hfar : δ ≤ 1 / Real.log 4 - 1 / 100
    · have ⟨hlo, hhi⟩ := hreg1 hy₁ ((min_le_left c (1 / 10)).trans hcδ) hfar
      have hmax_lo : (1 / 100 : ℝ) ≤ max (1 / Real.log 4 - δ) (1 / Real.sqrt L) :=
        (by linarith only [hfar] : (1 / 100 : ℝ) ≤ 1 / Real.log 4 - δ).trans (le_max_left _ _)
      have hmax_hi : max (1 / Real.log 4 - δ) (1 / Real.sqrt L) ≤ 1 := max_le
        (by linarith only [hc, hcδ, h4hi]) (by rw [div_le_one hsqL_pos]; linarith only [hsqL100])
      have hC₁_le : C₁ ≤ A₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hC₂_ge : 100 * B₁ ≤ C₂ := (le_max_left _ _).trans (le_max_left _ _)
      exact ⟨(mul_le_mul hC₁_le (mul_le_mul_of_nonneg_left hmax_hi (Real.exp_pos _).le)
          (by positivity) hA₁.le).trans (by linarith only [hlo]),
        hhi.trans ((by ring : B₁ * Real.exp lam = (100 * B₁) * (Real.exp lam * (1 / 100))).trans_le
          (mul_le_mul hC₂_ge (mul_le_mul_of_nonneg_left hmax_lo (Real.exp_pos _).le)
            (by positivity) hC₂_pos.le))⟩
    · push Not at hfar
      have hlam_ge_L : L ≤ lam := by rw [hlam_eq]; nlinarith only [hfar, h4lo, hL_pos]
      have hlam_le_2L : lam ≤ 2 * L := by rw [hlam_eq]; nlinarith only [hδ1, hL_pos]
      have hsq_ge : Real.sqrt L ≤ Real.sqrt lam := Real.sqrt_le_sqrt hlam_ge_L
      have hsq_le : Real.sqrt lam ≤ Real.sqrt 2 * Real.sqrt L := by
        rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hlam_le_2L
      have hlam_pos : 0 < lam := by linarith only [hL_pos, hlam_ge_L]
      have hband : |lam - (v : ℝ)| ≤ (1 / 20) * lam := by
        rw [hlam_sub_v_eq, abs_le]; constructor <;>
          nlinarith only [hfar, hδ_crit, h4lo, hv_le, hv_gt, hL4, hlam_ge_L]
      by_cases hwin : |lam - (v : ℝ)| ≤ Real.sqrt lam
      · have ⟨hlo, hhi⟩ := hreg3 ((((le_max_right _ _).trans (le_max_left _ _)).trans
          hL_gt.le).trans hlam_ge_L) hwin
        have hd_le : 1 / Real.log 4 - δ ≤ 1 / Real.sqrt L := by
          have h1 : 2 * (1 / Real.log 4 - δ) * L ≤ Real.sqrt lam + 1 := by
            linarith only [(abs_le.mp hwin).1, hlam_sub_v_eq, hv_gt]
          have h2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          rw [le_div_iff₀ hsqL_pos]
          nlinarith only [h1, h2, hsq_le, hsqL100, Real.sq_sqrt hL_pos.le]
        rw [max_eq_right hd_le]
        have hC₁_le : C₁ ≤ A₃ / Real.sqrt 2 :=
          ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        have hC₂_ge : B₃ ≤ C₂ :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
        exact ⟨((mul_le_mul_of_nonneg_right hC₁_le (by positivity)).trans_eq (by ring)).trans
            ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
              (Real.sqrt_pos.mpr hlam_pos) hsq_le) hA₃.le).trans hlo),
          hhi.trans ((mul_le_mul hC₂_ge (div_le_div_of_nonneg_left (Real.exp_pos _).le hsqL_pos
            hsq_ge) (by positivity) hC₂_pos.le).trans_eq (by ring))⟩
      · push Not at hwin
        have hneg : lam - (v : ℝ) ≤ -Real.sqrt lam := by
          have hle1 : lam - (v : ℝ) ≤ 1 := by
            nlinarith only [hlam_sub_v_eq, hδ_crit, hv_gt, hL_pos]
          rcases lt_or_ge (lam - (v : ℝ)) 0 with hlt | hge
          · rw [abs_of_neg hlt] at hwin; linarith only [hwin]
          · rw [abs_of_nonneg hge] at hwin; linarith only [hwin, hle1, hsq_ge, hsqL100]
        have ⟨hlo, hhi⟩ := hreg4 ((((le_max_left _ _).trans (le_max_right _ _)).trans
          hL_gt.le).trans hlam_ge_L) hneg hband
        rw [show |lam - (v : ℝ)| = (v : ℝ) - lam by
          rw [abs_of_neg (by linarith only [hneg, hsq_ge, hsqL100])]; ring] at hlo hhi
        have hmax_lo : ((v : ℝ) - lam) / lam ≤ 2 * max (1 / Real.log 4 - δ) (1 / Real.sqrt L) :=
          ((div_le_iff₀ hlam_pos).mpr
            (by nlinarith only [hlam_sub_v_eq, hv_le, hlam_ge_L, hδ_crit, hL_pos])).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
        have hmax_hi : max (1 / Real.log 4 - δ) (1 / Real.sqrt L) ≤
            4 * (((v : ℝ) - lam) / lam) := by
          refine max_le ?_ ?_
          · rw [mul_div_assoc', le_div_iff₀ hlam_pos]
            have h2L : (1 / Real.log 4 - δ) * (2 * L) =
                -(2 * (δ - 1 / Real.log 4) * L) := by ring
            calc (1 / Real.log 4 - δ) * lam ≤ (1 / Real.log 4 - δ) * (2 * L) :=
                  mul_le_mul_of_nonneg_left hlam_le_2L (by linarith only [hδ_crit])
              _ ≤ 4 * ((v : ℝ) - lam) := by
                  linarith only [hlam_sub_v_eq, hv_gt, hneg, hsq_ge, hsqL100, h2L]
          · rw [mul_div_assoc', div_le_div_iff₀ hsqL_pos hlam_pos]
            have h1 : Real.sqrt L ≤ (v : ℝ) - lam := by linarith only [hneg, hsq_ge]
            calc 1 * lam ≤ 2 * L := by linarith only [hlam_le_2L]
              _ = 2 * (Real.sqrt L * Real.sqrt L) := by rw [Real.mul_self_sqrt hL_pos.le]
              _ ≤ 4 * ((v : ℝ) - lam) * Real.sqrt L := by
                  nlinarith only [h1, hsqL_pos]
        have hC₁_le : C₁ ≤ A₄ / 4 :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        have hC₂_ge : 2 * B₄ ≤ C₂ :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        exact ⟨((mul_le_mul hC₁_le (mul_le_mul_of_nonneg_left hmax_hi (Real.exp_pos _).le)
            (by positivity) (by positivity)).trans_eq (by ring)).trans hlo,
          hhi.trans ((by ring : B₄ * (((v : ℝ) - lam) * Real.exp lam / lam) =
            B₄ * (Real.exp lam * (((v : ℝ) - lam) / lam))).trans_le
            (((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax_lo (Real.exp_pos _).le)
              hB₄.le).trans_eq (by ring)).trans
              (mul_le_mul_of_nonneg_right hC₂_ge (by positivity))))⟩
  · push Not at hδ_crit
    by_cases hfar : 1 / Real.log 4 + 1 / 100 ≤ δ
    · have ⟨hlo, hhi⟩ := hreg2 hy₂ hfar hδ1
      rw [show lam ^ v / ((v + 1).factorial : ℝ) = (lam ^ v / (v.factorial : ℝ)) / ((v : ℝ) + 1) by
        rw [Nat.factorial_succ]; push_cast
        field_simp [(by positivity : (v.factorial : ℝ) ≠ 0),
          (by positivity : ((v : ℝ) + 1) ≠ 0)]] at hlo hhi
      have hmax_lo : (1 / 10000) * L ≤ max ((δ - 1 / Real.log 4) ^ 2 * L) 1 :=
        (by nlinarith only [hfar, hL_pos, sq_nonneg (δ - 1 / Real.log 4 - 1 / 100)] :
          (1 / 10000 : ℝ) * L ≤ (δ - 1 / Real.log 4) ^ 2 * L).trans (le_max_left _ _)
      have hmax_hi : max ((δ - 1 / Real.log 4) ^ 2 * L) 1 ≤ L := by
        have hd_sq : (δ - 1 / Real.log 4) ^ 2 ≤ 1 := by nlinarith only [hδ_crit, hδ1, h4lo]
        exact max_le (by nlinarith only [hd_sq, hL_pos]) (by linarith only [hL4])
      have hv1_lo : L ≤ (v : ℝ) + 1 := by
        have : L ≤ L / Real.log 2 := (le_div_iff₀ hlog2).mpr (by nlinarith only [hlog2_hi, hL_pos])
        linarith only [this, hv_gt]
      have hv1_hi : (v : ℝ) + 1 ≤ 2 * L := by
        have : L / Real.log 2 ≤ (3 / 2) * L :=
          (div_le_iff₀ hlog2).mpr (by nlinarith only [hlog2_lo, hL_pos])
        linarith only [this, hv_le, hL4]
      have hC₁_le : C₁ ≤ A₂ / 20000 := (min_le_left _ _).trans (min_le_right _ _)
      have hC₂_ge : 2 * B₂ ≤ C₂ := (le_max_right _ _).trans (le_max_left _ _)
      have hterm_nn : 0 ≤ lam ^ v / (v.factorial : ℝ) := by
        rw [hlam_eq]
        have hδ_nn : 0 ≤ δ := by linarith only [hδ_crit, h4lo]
        positivity
      exact ⟨((mul_le_mul hC₁_le (div_le_div_of_nonneg_left hterm_nn (by positivity) hmax_lo)
          (by positivity) (by positivity)).trans_eq (by ring)).trans
          ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hterm_nn (by positivity) hv1_hi)
            hA₂.le).trans hlo),
        hhi.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hterm_nn hL_pos hv1_lo)
          hB₂.le).trans ((mul_le_mul (by linarith only [hB₂, hC₂_ge] : B₂ ≤ C₂)
          (div_le_div_of_nonneg_left hterm_nn (by positivity) hmax_hi)
          (by positivity) hC₂_pos.le)))⟩
    · push Not at hfar
      have hlam_ge_L : L ≤ lam := by rw [hlam_eq]; nlinarith only [hδ_crit, h4lo, hL_pos]
      have hlam_le_2L : lam ≤ 2 * L := by rw [hlam_eq]; nlinarith only [hδ1, hL_pos]
      have hlam_pos : 0 < lam := by linarith only [hL_pos, hlam_ge_L]
      have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
      have hdiff_nn : 0 ≤ lam - (v : ℝ) := by nlinarith only [hlam_sub_v_eq, hδ_crit, hv_le, hL_pos]
      have hband : |lam - (v : ℝ)| ≤ (1 / 20) * lam := by
        rw [abs_of_nonneg hdiff_nn, hlam_sub_v_eq]; nlinarith only [hfar, hv_gt, hL4, hlam_ge_L]
      by_cases hwin : lam - (v : ℝ) ≤ Real.sqrt lam
      · have habs_win : |lam - (v : ℝ)| ≤ Real.sqrt lam := by rwa [abs_of_nonneg hdiff_nn]
        have ⟨hlo, hhi⟩ := hreg3 ((((le_max_right _ _).trans (le_max_left _ _)).trans
          hL_gt.le).trans hlam_ge_L) habs_win
        have ⟨hst_lo, hst_hi⟩ := poisson_term_critical_window_asymp
          (by linarith only [hL4, hlam_ge_L]) (habs_win.trans (by linarith only [hsq_pos]))
        have hd_sq : (δ - 1 / Real.log 4) ^ 2 * L ≤ 1 := by
          have h1 : 2 * (δ - 1 / Real.log 4) * L ≤ Real.sqrt lam := by
            linarith only [hlam_sub_v_eq, hv_le, hwin]
          have h2 := pow_le_pow_left₀ (by nlinarith only [hδ_crit, hL_pos]) h1 2
          rw [Real.sq_sqrt hlam_pos.le] at h2; nlinarith only [h2, hlam_le_2L, hL_pos]
        rw [max_eq_right hd_sq]
        change C₁ * (lam ^ v / (v.factorial : ℝ) / 1) ≤ poissonWeightedSum lam v ∧
          poissonWeightedSum lam v ≤ C₂ * (lam ^ v / (v.factorial : ℝ) / 1)
        rw [div_one]
        have hC₁_le : C₁ ≤ A₃ / c_st2 :=
          ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        have hC₂_ge : B₃ / c_st1 ≤ C₂ :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
        have hlo_st : (A₃ / c_st2) * (lam ^ v / (v.factorial : ℝ)) ≤
            A₃ * (Real.exp lam / Real.sqrt lam) := by
          calc (A₃ / c_st2) * (lam ^ v / (v.factorial : ℝ))
              ≤ (A₃ / c_st2) * (c_st2 * (Real.exp lam / Real.sqrt lam)) :=
                mul_le_mul_of_nonneg_left hst_hi (by positivity)
            _ = A₃ * (Real.exp lam / Real.sqrt lam) := by
                dsimp only [c_st2]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
        have hhi_st : B₃ * (Real.exp lam / Real.sqrt lam) ≤
            (B₃ / c_st1) * (lam ^ v / (v.factorial : ℝ)) := by
          calc B₃ * (Real.exp lam / Real.sqrt lam)
              = (B₃ / c_st1) * (c_st1 * (Real.exp lam / Real.sqrt lam)) := by
                dsimp only [c_st1]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
            _ ≤ (B₃ / c_st1) * (lam ^ v / (v.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hst_lo (by positivity)
        exact ⟨(mul_le_mul_of_nonneg_right hC₁_le (by positivity)).trans (hlo_st.trans hlo),
          hhi.trans (hhi_st.trans (mul_le_mul_of_nonneg_right hC₂_ge (by positivity)))⟩
      · push Not at hwin
        have ⟨hlo, hhi⟩ := hreg5 ((((le_max_right _ _).trans (le_max_right _ _)).trans
          hL_gt.le).trans hlam_ge_L) hwin.le hband
        have hdiff_ge2 : 2 ≤ lam - (v : ℝ) := by
          linarith only [hwin, hsqL100.trans (Real.sqrt_le_sqrt hlam_ge_L)]
        have hv_lo_L : L ≤ (v : ℝ) := by
          have : (4 / 3) * L ≤ L / Real.log 2 :=
            (le_div_iff₀ hlog2).mpr (by nlinarith only [hlog2_hi, hL_pos])
          linarith only [this, hv_gt, hL4]
        have hv_hi_L : (v : ℝ) ≤ 2 * L := by
          have : L / Real.log 2 ≤ 2 * L :=
            (div_le_iff₀ hlog2).mpr (by nlinarith only [hlog2_lo, hL_pos])
          linarith only [this, hv_le]
        have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith only [hL_pos, hv_lo_L]
        have hmax_ge : (1 / 100) * ((lam - (v : ℝ)) ^ 2 / (v : ℝ)) ≤
            max ((δ - 1 / Real.log 4) ^ 2 * L) 1 := by
          have h1 := pow_le_pow_left₀ (by linarith only [hdiff_ge2] : 0 ≤ (1 / 2) * (lam - (v : ℝ)))
            (by linarith only [hlam_sub_v_eq, hv_gt, hdiff_ge2] :
              (1 / 2) * (lam - (v : ℝ)) ≤ 2 * (δ - 1 / Real.log 4) * L) 2
          exact ((mul_div_assoc' _ _ _).trans_le ((div_le_iff₀ hv_pos).mpr
            (by nlinarith only [h1, hv_lo_L, hL_pos]))).trans (le_max_left _ _)
        have hmax_le : max ((δ - 1 / Real.log 4) ^ 2 * L) 1 ≤
            40 * ((lam - (v : ℝ)) ^ 2 / (v : ℝ)) := max_le
          (by rw [mul_div_assoc', le_div_iff₀ hv_pos]
              have h1 := pow_le_pow_left₀ (by nlinarith only [hδ_crit, hL_pos])
                (by linarith only [hlam_sub_v_eq, hv_le] :
                  2 * (δ - 1 / Real.log 4) * L ≤ lam - (v : ℝ)) 2
              nlinarith only [h1, hv_hi_L, hL_pos])
          (by rw [mul_div_assoc', one_le_div hv_pos]
              have h1 := pow_le_pow_left₀ hsq_pos.le hwin.le 2
              rw [Real.sq_sqrt hlam_pos.le] at h1; nlinarith only [h1, hv_hi_L, hlam_ge_L])
        have hC₁_le : C₁ ≤ A₅ / 100 :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        have hC₂_ge : 40 * B₅ ≤ C₂ :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        set D := (lam - (v : ℝ)) ^ 2 / (v : ℝ)
        have hD_pos : 0 < D := div_pos (pow_pos (by linarith only [hdiff_ge2]) 2) hv_pos
        have hinv_eq : (lam ^ v / (v.factorial : ℝ)) * ((v : ℝ) / (lam - (v : ℝ)) ^ 2) =
            (lam ^ v / (v.factorial : ℝ)) / D := by
          dsimp only [D]; field_simp [hv_pos.ne', (by positivity : (lam - (v : ℝ)) ^ 2 ≠ 0)]
        rw [hinv_eq] at hlo hhi
        have hlo1 : (A₅ / 100) * ((lam ^ v / (v.factorial : ℝ)) /
            max ((δ - 1 / Real.log 4) ^ 2 * L) 1) ≤ A₅ * ((lam ^ v / (v.factorial : ℝ)) / D) := by
          calc (A₅ / 100) * ((lam ^ v / (v.factorial : ℝ)) / max ((δ - 1 / Real.log 4) ^ 2 * L) 1)
              ≤ (A₅ / 100) * ((lam ^ v / (v.factorial : ℝ)) / ((1 / 100) * D)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hmax_ge)
                  (by positivity)
            _ = A₅ * ((lam ^ v / (v.factorial : ℝ)) / D) := by field_simp [hD_pos.ne']
        have hhi1 : B₅ * ((lam ^ v / (v.factorial : ℝ)) / D) ≤
            (40 * B₅) * ((lam ^ v / (v.factorial : ℝ)) / max ((δ - 1 / Real.log 4) ^ 2 * L) 1) := by
          calc B₅ * ((lam ^ v / (v.factorial : ℝ)) / D)
              = (40 * B₅) * ((lam ^ v / (v.factorial : ℝ)) / (40 * D)) := by
                field_simp [hD_pos.ne']
            _ ≤ (40 * B₅) * ((lam ^ v / (v.factorial : ℝ)) /
                  max ((δ - 1 / Real.log 4) ^ 2 * L) 1) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hmax_le)
                  (by positivity)
        exact ⟨(mul_le_mul_of_nonneg_right hC₁_le (by positivity)).trans (hlo1.trans hlo),
          hhi.trans (hhi1.trans (mul_le_mul_of_nonneg_right hC₂_ge (by positivity)))⟩

/-- Stirling conversion in the supercritical range `1 / log 4 < δ ≤ 1` (Proof of Theorem 1.2):
`λ^v / v! ≍ (log y)^{1 + δ - G(δ)} / √(log log y)`. -/
theorem poisson_supercritical_term_asymp :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {y δ : ℝ}, y₀ < y → δ ≤ 1 → 1 / Real.log 4 < δ →
        let rhs := (Real.log y) ^ (1 + δ - transitionExp δ) / Real.sqrt (Real.log (Real.log y))
        C₁ * rhs ≤ (poissonParam δ y) ^ (thresholdIdx y) / ((thresholdIdx y).factorial : ℝ) ∧
          (poissonParam δ y) ^ (thresholdIdx y) / ((thresholdIdx y).factorial : ℝ) ≤ C₂ * rhs := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo := Real.log_two_gt_d9; have hlog2_hi := Real.log_two_lt_d9
  let C₁ := Real.exp (-(25 / 12 : ℝ)) / Real.sqrt (2 * Real.pi / Real.log 2)
  let C₂ := Real.exp 1 / Real.sqrt (Real.pi / Real.log 2)
  refine ⟨Real.exp (Real.exp 4), C₁, C₂,
    Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num)), by positivity, by positivity,
    fun {y δ} hy hδ1 hδ_crit ↦ ?_⟩
  have hlogy_gt : Real.exp 4 < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos _) hy; rwa [Real.log_exp] at this
  have hlogy_pos : 0 < Real.log y := lt_trans (Real.exp_pos 4) hlogy_gt
  set L := Real.log (Real.log y)
  have hL_gt : (4 : ℝ) < L := log_log_gt hy; have hL_pos : 0 < L := by linarith
  set lam := poissonParam δ y; set v := thresholdIdx y; set v₀ := L / Real.log 2
  have hv₀_pos : 0 < v₀ := by positivity
  have hv₀_ge2 : 2 ≤ v₀ := (le_div_iff₀ hlog2).mpr (by linarith)
  have hv_le : (v : ℝ) ≤ v₀ := by
    dsimp only [v, v₀]; rw [thresholdIdx_def]; exact Nat.floor_le hv₀_pos.le
  have hv_gt : v₀ - 1 < (v : ℝ) := by
    dsimp only [v, v₀]; rw [thresholdIdx_def]; linarith [Nat.lt_floor_add_one (L / Real.log 2)]
  have hv_ge_half : v₀ / 2 ≤ (v : ℝ) := by linarith
  have hv1 : 1 ≤ v := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (v : ℝ))
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_trans (div_pos one_pos (Real.log_pos (by norm_num))) hδ_crit
  have hlam_eq : lam = 2 * δ * L := poissonParam_def δ y
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  have hratio_v₀ : lam / v₀ = 2 * δ * Real.log 2 := by
    rw [hlam_eq]; dsimp only [v₀]; field_simp [hlog2.ne', hL_pos.ne']
  have hratio_ge1 : 1 < lam / v₀ := by
    rw [hratio_v₀]; have h1 := (div_lt_iff₀ (by linarith [log_four_eq] : 0 < Real.log 4)).mp hδ_crit
    rw [log_four_eq] at h1; linarith
  have hratio_le2 : lam / v₀ ≤ 2 := by rw [hratio_v₀]; nlinarith
  have hexp_target : Real.exp (v₀ + v₀ * Real.log (lam / v₀)) =
      (Real.log y) ^ (1 + δ - transitionExp δ) := by
    have hG : transitionExp δ = δ - (1 + Real.log (δ * Real.log 2)) / Real.log 2 := by
      rw [transitionExp_def]; split_ifs with h
      · exact absurd h (not_le.mpr hδ_crit)
      · rfl
    rw [hG, Real.rpow_def_of_pos hlogy_pos]; congr 1
    rw [hratio_v₀, show 2 * δ * Real.log 2 = 2 * (δ * Real.log 2) by ring,
      Real.log_mul two_ne_zero (mul_pos hδ_pos hlog2).ne']
    change L / Real.log 2 + L / Real.log 2 * (Real.log 2 + Real.log (δ * Real.log 2)) =
      L * (1 + δ - (δ - (1 + Real.log (δ * Real.log 2)) / Real.log 2))
    field_simp [hlog2.ne']; ring
  set r := v₀ - (v : ℝ)
  have hdiff_eq : ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) -
      (v₀ + v₀ * Real.log (lam / v₀)) =
      -r * (1 + Real.log (lam / v₀)) + (v : ℝ) * Real.log (v₀ / (v : ℝ)) := by
    have hlog_split : Real.log (lam / (v : ℝ)) = Real.log (lam / v₀) + Real.log (v₀ / (v : ℝ)) := by
      rw [← Real.log_mul (div_pos hlam_pos hv₀_pos).ne' (div_pos hv₀_pos hv_pos).ne']
      congr 1; field_simp [hv₀_pos.ne', hv_pos.ne']
    rw [hlog_split]; dsimp only [r]; ring
  have hvlog_lo : 0 ≤ (v : ℝ) * Real.log (v₀ / (v : ℝ)) :=
    mul_nonneg hv_pos.le (Real.log_nonneg ((one_le_div hv_pos).mpr hv_le))
  have hvlog_hi : (v : ℝ) * Real.log (v₀ / (v : ℝ)) ≤ r := by
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv₀_pos hv_pos))
      hv_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hv_pos.ne', mul_one] at h2; dsimp only [r]; linarith
  have h1log_lo : 1 ≤ 1 + Real.log (lam / v₀) := by linarith [Real.log_nonneg hratio_ge1.le]
  have h1log_hi : 1 + Real.log (lam / v₀) ≤ 2 := by
    linarith [Real.log_le_log (by linarith) hratio_le2]
  have hdiff_lo : -2 ≤ ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) -
      (v₀ + v₀ * Real.log (lam / v₀)) := by rw [hdiff_eq]; nlinarith
  have hdiff_hi : ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) -
      (v₀ + v₀ * Real.log (lam / v₀)) ≤ 1 := by rw [hdiff_eq]; nlinarith
  have ⟨hst_lo, hst_hi⟩ := poisson_term_stirling_bounds hlam_pos hv1
  constructor
  · have hsq_hi : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤
        Real.sqrt (2 * Real.pi / Real.log 2) * Real.sqrt L := by
      rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_sqrt ?_
      have h1 := mul_le_mul_of_nonneg_left hv_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rwa [show 2 * Real.pi * v₀ = 2 * Real.pi / Real.log 2 * L by dsimp only [v₀]; ring] at h1
    calc C₁ * ((Real.log y) ^ (1 + δ - transitionExp δ) / Real.sqrt L)
        = (Real.exp (-(1 / 12 : ℝ)) / (Real.sqrt (2 * Real.pi / Real.log 2) * Real.sqrt L)) *
            Real.exp (v₀ + v₀ * Real.log (lam / v₀) - 2) := by
          dsimp only [C₁]
          rw [show v₀ + v₀ * Real.log (lam / v₀) - 2 = (v₀ + v₀ * Real.log (lam / v₀)) + -2 by ring,
            Real.exp_add, hexp_target, show -(25 / 12 : ℝ) = -(1 / 12 : ℝ) + -2 by ring,
            Real.exp_add]; ring
      _ ≤ (Real.exp (-(1 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (v : ℝ))) *
            Real.exp ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) :=
          mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le
            (Real.sqrt_pos.mpr (by positivity)) hsq_hi)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ ≤ lam ^ v / (v.factorial : ℝ) := hst_lo
  · have hsq_lo : Real.sqrt (Real.pi / Real.log 2) * Real.sqrt L ≤
        Real.sqrt (2 * Real.pi * (v : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_sqrt ?_
      have h1 := mul_le_mul_of_nonneg_left hv_ge_half (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rwa [show 2 * Real.pi * (v₀ / 2) = Real.pi / Real.log 2 * L by dsimp only [v₀]; ring] at h1
    calc lam ^ v / (v.factorial : ℝ)
        ≤ (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) *
            Real.exp ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) := hst_hi
      _ ≤ (1 / (Real.sqrt (Real.pi / Real.log 2) * Real.sqrt L)) *
            Real.exp (v₀ + v₀ * Real.log (lam / v₀) + 1) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one
            (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hL_pos)) hsq_lo)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = C₂ * ((Real.log y) ^ (1 + δ - transitionExp δ) / Real.sqrt L) := by
          rw [Real.exp_add, hexp_target]; dsimp only [C₂]; ring

/-- Combined transition estimate for Theorem 1.2 (Proposition 1.5 + Stirling conversion):
uniformly for `y > y₀` and `δ ∈ [c, 1]`,
`poissonWeightedSum (poissonParam δ y) (thresholdIdx y) ≍_c (log y)^{1 + δ - G(δ)} * E(y; δ)`. -/
theorem poissonWeightedSum_transition_asymp {c : ℝ} (hc : 0 < c) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {y δ : ℝ}, y₀ < y → c ≤ δ → δ ≤ 1 →
        let rhs := (Real.log y) ^ (1 + δ - transitionExp δ) * transitionFactor y δ
        C₁ * rhs ≤ poissonWeightedSum (poissonParam δ y) (thresholdIdx y) ∧
          poissonWeightedSum (poissonParam δ y) (thresholdIdx y) ≤ C₂ * rhs := by
  obtain ⟨y₁, A₁, B₁, hy₁, hA₁, hB₁, hprop⟩ := poissonWeightedSum_asymp hc
  obtain ⟨y₂, A₂, B₂, _, hA₂, hB₂, hstir⟩ := poisson_supercritical_term_asymp
  refine ⟨max y₁ y₂, min A₁ (A₁ * A₂), max B₁ (B₁ * B₂), lt_of_lt_of_le hy₁ (le_max_left _ _),
    lt_min hA₁ (mul_pos hA₁ hA₂), lt_of_lt_of_le hB₁ (le_max_left _ _),
    fun {y δ} hy hcδ hδ1 ↦ ?_⟩
  have hy_1 : y₁ < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hy_2 : y₂ < y := lt_of_le_of_lt (le_max_right _ _) hy
  have hlogy_pos : 0 < Real.log y := lt_trans (Real.exp_pos 1)
    (by have := Real.log_lt_log (Real.exp_pos _) (lt_trans hy₁ hy_1); rwa [Real.log_exp] at this)
  set L := Real.log (Real.log y)
  have hL_pos : 0 < L := lt_trans zero_lt_one (log_log_gt (lt_trans hy₁ hy_1))
  have ⟨hlo, hhi⟩ := hprop hy_1 hcδ hδ1
  by_cases hδ_crit : δ ≤ 1 / Real.log 4
  · simp only [hδ_crit, ↓reduceIte] at hlo hhi
    rw [show (Real.log y) ^ (1 + δ - transitionExp δ) * transitionFactor y δ =
      Real.exp (poissonParam δ y) * max (1 / Real.log 4 - δ) (1 / Real.sqrt L) by
      rw [transitionExp_def, transitionFactor_def, poissonParam_def]
      simp only [hδ_crit, ↓reduceIte]; rw [Real.rpow_def_of_pos hlogy_pos]; congr 2; ring]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · have hδ_gt : 1 / Real.log 4 < δ := not_le.mp hδ_crit
    simp only [hδ_crit, ↓reduceIte] at hlo hhi
    have ⟨hst_lo, hst_hi⟩ := hstir hy_2 hδ1 hδ_gt
    have hE_eq : transitionFactor y δ =
        (1 / Real.sqrt L) / max ((δ - 1 / Real.log 4) ^ 2 * L) 1 := by
      rw [transitionFactor_def]; simp only [hδ_crit, ↓reduceIte]
      have hL32 : L ^ ((3 : ℝ) / 2) = Real.sqrt L * L := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hL_pos.ne']; congr 1; norm_num
      rw [hL32, mul_assoc, mul_max_of_nonneg _ _ hL_pos.le,
        mul_comm L ((δ - 1 / Real.log 4) ^ 2), mul_one_div_cancel hL_pos.ne', div_div]
    rw [show (Real.log y) ^ (1 + δ - transitionExp δ) * transitionFactor y δ =
      ((Real.log y) ^ (1 + δ - transitionExp δ) / Real.sqrt L) /
        max ((δ - 1 / Real.log 4) ^ 2 * L) 1 by rw [hE_eq]; ring]
    have hden_pos : 0 < max ((δ - 1 / Real.log 4) ^ 2 * L) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        ((by ring : (A₁ * A₂) * _ = A₁ * ((A₂ * _) / _)).trans_le
          ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hst_lo hden_pos.le)
            hA₁.le).trans hlo)),
      hhi.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hst_hi hden_pos.le)
        hB₁.le).trans ((by ring : B₁ * ((B₂ * _) / _) = (B₁ * B₂) * _).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))⟩

end Papers.arxiv_2603_19212
