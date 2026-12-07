module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.Covering

/-!
# Encoder Scaling and Random-Coding Distortion Perturbation Bounds

This module re-exports `Papers.arxiv_2602_05790.Covering` and formalizes the perturbation
estimates from Appendix C.2 and Appendix E of `arXiv:2602.05790v2` under standard Lean axioms:

* Perturbation bounds for the implicit random-coding parameter $T_{\mathrm{rc}}$ and optimal
  encoder scaling $\tau$ (`abs_rcParamOfRate_sub_le`, `abs_tauVec_sub_left_le_norm`,
  `abs_tauVec_sub_left_le`, `tauPerturbConst`, `abs_tauVec_sub_right_le`, `abs_tauVec_sub_le`,
  `abs_tauMatrix_sub_le`).
* Lipschitz perturbation of the Gaussian random-coding distortion-rate curve `rcDistortion`
  (`abs_mul_rcDistortion_sub_le`, `abs_rcDistortion_sub_le`).

## Main declarations

* `Papers.arxiv_2602_05790.abs_rcParamOfRate_sub_le`
* `Papers.arxiv_2602_05790.abs_tauVec_sub_left_le_norm`
* `Papers.arxiv_2602_05790.abs_tauVec_sub_left_le`
* `Papers.arxiv_2602_05790.tauPerturbConst`
* `Papers.arxiv_2602_05790.abs_tauVec_sub_right_le`
* `Papers.arxiv_2602_05790.abs_tauVec_sub_le`
* `Papers.arxiv_2602_05790.abs_tauMatrix_sub_le`
* `Papers.arxiv_2602_05790.abs_mul_rcDistortion_sub_le`
* `Papers.arxiv_2602_05790.abs_rcDistortion_sub_le`

## Source correspondence

* `proofs.tex` (`\label{lem:tau_perturb_union}`, lines 2–95).
* `random_coding_gaussian.tex` (lines 253–259 and 301–308).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open Matrix Real BigOperators

/-! ### Lemma E.1: Perturbation of $T_{\mathrm{rc}}$ and $\tau$ -/

private lemma abs_log_sub_le_abs_sub {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| := by
  have haux : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → Real.log v - Real.log u ≤ v - u := by
    intro u v hu huv
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    calc
      Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv_pos.ne' hu_pos.ne').symm
      _ ≤ v / u - 1 := by linarith [Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)]
      _ = (v - u) / u := by field_simp [hu_pos.ne']
      _ ≤ v - u := div_le_self (sub_nonneg.mpr huv) hu
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le zero_lt_one ha) hab)),
      abs_sub_comm (a := a), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact haux ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le zero_lt_one hb) hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact haux hb hba

private lemma abs_div_one_add_mul_sub_le {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T) :
    |a / (1 + a * T) - b / (1 + b * T)| ≤ |a - b| := by
  have h1 : 1 ≤ 1 + a * T := by nlinarith
  have h2 : 1 ≤ 1 + b * T := by nlinarith
  have hd : 1 ≤ (1 + a * T) * (1 + b * T) := one_le_mul_of_one_le_of_one_le h1 h2
  have hsub : a / (1 + a * T) - b / (1 + b * T) =
      (a - b) / ((1 + a * T) * (1 + b * T)) := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    congr 1; ring
  rw [hsub, abs_div,
    abs_of_pos (mul_pos (lt_of_lt_of_le zero_lt_one h1) (lt_of_lt_of_le zero_lt_one h2))]
  exact div_le_self (abs_nonneg _) hd

private lemma sum_abs_le_sqrt_card_mul_sqrt_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ∑ j : Fin n, |v j| ≤ √(n : ℝ) * √(∑ j : Fin n, (v j) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun j ↦ |v j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt hcs)

private lemma abs_sqrt_sum_sq_sub_le {n : ℕ} (u v : Fin n → ℝ) :
    |√(∑ j : Fin n, (u j) ^ 2) - √(∑ j : Fin n, (v j) ^ 2)| ≤
      √(∑ j : Fin n, (u j - v j) ^ 2) := by
  let eu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let ev : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hnorm : ∀ w : Fin n → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ =
      √(∑ j : Fin n, (w j) ^ 2) := fun w ↦ by
    simp [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hsub : eu - ev = WithLp.toLp 2 (fun j ↦ u j - v j) := rfl
  simpa [eu, ev, hsub, hnorm] using abs_norm_sub_norm_le eu ev

private lemma sqrt_sum_sq_triangle {n : ℕ} (u v w : Fin n → ℝ) :
    √(∑ j : Fin n, (u j - w j) ^ 2) ≤
      √(∑ j : Fin n, (u j - v j) ^ 2) + √(∑ j : Fin n, (v j - w j) ^ 2) := by
  let eu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let ev : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let ew : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hdist : ∀ a b : Fin n → ℝ,
      dist (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 b) =
        √(∑ j : Fin n, (a j - b j) ^ 2) := fun a b ↦ by
    rw [dist_eq_norm]
    simp [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs]
  simpa [eu, ev, ew, hdist] using dist_triangle eu ev ew

private lemma sum_log_rcParamOfRate_eq {n : ℕ} (hn : 0 < n) {Rstar : ℝ} (hR : 0 < Rstar)
    {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (hpos : 0 < ∑ j, s j) :
    ∑ j : Fin n, Real.log (1 + s j * rcParamOfRate s Rstar) =
      2 * (n : ℝ) * Rstar * Real.log 2 := by
  have hReq := rcRateParam_rcParamOfRate hn hs hpos hR
  rw [rcRateParam_apply] at hReq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlogb : (∑ j : Fin n, Real.logb 2 (1 + s j * rcParamOfRate s Rstar)) =
      (∑ j : Fin n, Real.log (1 + s j * rcParamOfRate s Rstar)) / Real.log 2 := by
    simp [Real.logb, ← Finset.sum_div]
  rw [hlogb] at hReq
  field_simp [hn_ne, hlog2.ne'] at hReq
  linarith

private lemma exists_coord_ge_one_of_sum_eq_n {n : ℕ} (hn : 0 < n) {s : Fin n → ℝ}
    (hsum : ∑ j : Fin n, s j = (n : ℝ)) : ∃ j₀ : Fin n, 1 ≤ s j₀ := by
  by_contra! hall
  have hlt : ∑ j : Fin n, s j < ∑ _j : Fin n, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j _ ↦ hall j
  simp [hsum] at hlt

private lemma rcParamOfRate_sub_le_mul_of_le {n : ℕ} (hn : 0 < n) {Rstar γ₂ : ℝ} (hR : 0 < Rstar)
    {s sh : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (hsh : ∀ j, 0 ≤ sh j)
    (hsum_s : ∑ j, s j = (n : ℝ)) (hsum_sh : ∑ j, sh j = (n : ℝ))
    (hds : √(∑ j, (s j - sh j) ^ 2) ≤ γ₂ * √(n : ℝ))
    (hT_le : rcParamOfRate s Rstar ≤ rcParamOfRate sh Rstar) :
    rcParamOfRate sh Rstar - rcParamOfRate s Rstar ≤
      γ₂ * (n : ℝ) * rcParamOfRate s Rstar * (1 + rcParamOfRate sh Rstar) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos_s : 0 < ∑ j, s j := by rw [hsum_s]; exact hn_pos
  have hpos_sh : 0 < ∑ j, sh j := by rw [hsum_sh]; exact hn_pos
  set T := rcParamOfRate s Rstar
  set Th := rcParamOfRate sh Rstar
  have hT_pos : 0 < T := rcParamOfRate_pos hn hs hpos_s hR
  have hTh_pos : 0 < Th := rcParamOfRate_pos hn hsh hpos_sh hR
  obtain ⟨j₀, hj₀⟩ := exists_coord_ge_one_of_sum_eq_n hn hsum_sh
  have hterm_nn : ∀ j : Fin n, 0 ≤ Real.log (1 + sh j * Th) - Real.log (1 + sh j * T) := fun j ↦
    sub_nonneg.mpr (Real.log_le_log (by nlinarith [hsh j])
      (by nlinarith [hsh j] : 1 + sh j * T ≤ 1 + sh j * Th))
  have hlb : (Th - T) / (1 + Th) ≤
      ∑ j : Fin n, (Real.log (1 + sh j * Th) - Real.log (1 + sh j * T)) := by
    refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ j₀))
    set u := 1 + sh j₀ * T
    set v := 1 + sh j₀ * Th
    have hu_pos : 0 < u := by nlinarith
    have hv_pos : 0 < v := by nlinarith
    have hlog_lb : (v - u) / v ≤ Real.log v - Real.log u := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
      rw [Real.log_div hu_pos.ne' hv_pos.ne'] at h1
      have h2 : (v - u) / v = 1 - u / v := by field_simp [hv_pos.ne']
      linarith
    have hrat : (Th - T) / (1 + Th) ≤ (v - u) / v := by
      rw [div_le_div_iff₀ (by positivity) hv_pos]
      have hvu : v - u = sh j₀ * (Th - T) := by simp [u, v]; ring
      rw [hvu]; nlinarith [sub_nonneg.mpr hT_le, sub_nonneg.mpr hj₀]
    exact hrat.trans hlog_lb
  have hub : ∑ j : Fin n, (Real.log (1 + sh j * Th) - Real.log (1 + sh j * T)) ≤
      γ₂ * (n : ℝ) * T := by
    rw [Finset.sum_sub_distrib, sum_log_rcParamOfRate_eq hn hR hsh hpos_sh,
      ← sum_log_rcParamOfRate_eq hn hR hs hpos_s, ← Finset.sum_sub_distrib]
    calc
      ∑ j : Fin n, (Real.log (1 + s j * T) - Real.log (1 + sh j * T))
        ≤ ∑ j : Fin n, |Real.log (1 + s j * T) - Real.log (1 + sh j * T)| :=
          Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ j : Fin n, |(1 + s j * T) - (1 + sh j * T)| :=
          Finset.sum_le_sum fun j _ ↦
            abs_log_sub_le_abs_sub (by nlinarith [hs j]) (by nlinarith [hsh j])
      _ = T * ∑ j : Fin n, |s j - sh j| := by
          have hrew : ∀ j : Fin n, |(1 + s j * T) - (1 + sh j * T)| = T * |s j - sh j| := fun j ↦ by
            rw [show (1 + s j * T) - (1 + sh j * T) = T * (s j - sh j) by ring, abs_mul,
              abs_of_pos hT_pos]
          simp_rw [hrew, ← Finset.mul_sum]
      _ ≤ T * (√(n : ℝ) * √(∑ j : Fin n, (s j - sh j) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_card_mul_sqrt_sum_sq _) hT_pos.le
      _ ≤ T * (√(n : ℝ) * (γ₂ * √(n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hds (Real.sqrt_nonneg _)) hT_pos.le
      _ = T * γ₂ * (√(n : ℝ) * √(n : ℝ)) := by ring
      _ = γ₂ * (n : ℝ) * T := by rw [Real.mul_self_sqrt hn_pos.le]; ring
  exact (div_le_iff₀ (by positivity)).mp (hlb.trans hub)

/-- Step 1 of Lemma E.1 (`\label{eq:T_bound}`, `proofs.tex`, lines 23–37): perturbation bound on
the implicit random-coding parameter $|T(s) - T(\hat{s})| \le \gamma_2 n \cdot 2^{4 n R^\star}$. -/
theorem abs_rcParamOfRate_sub_le {n : ℕ} (hn : 0 < n) {Rstar γ₂ : ℝ} (hR : 0 < Rstar)
    {s sh : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (hsh : ∀ j, 0 ≤ sh j)
    (hsum_s : ∑ j, s j = (n : ℝ)) (hsum_sh : ∑ j, sh j = (n : ℝ))
    (hds : √(∑ j, (s j - sh j) ^ 2) ≤ γ₂ * √(n : ℝ)) :
    |rcParamOfRate s Rstar - rcParamOfRate sh Rstar| ≤
      γ₂ * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hγ₂_nn : 0 ≤ γ₂ := nonneg_of_mul_nonneg_left
    ((Real.sqrt_nonneg _).trans hds) (Real.sqrt_pos.mpr hn_pos)
  set T := rcParamOfRate s Rstar
  set Th := rcParamOfRate sh Rstar
  have hb_s := (rcParamOfRate_bounds_of_sum_eq_n hn hs hsum_s hR).2
  have hb_sh := (rcParamOfRate_bounds_of_sum_eq_n hn hsh hsum_sh hR).2
  have hT_nn : 0 ≤ T := rcParamOfRate_nonneg s Rstar
  have hTh_nn : 0 ≤ Th := rcParamOfRate_nonneg sh Rstar
  have hrpow_sq : (2 : ℝ) ^ (2 * (n : ℝ) * Rstar) * (2 : ℝ) ^ (2 * (n : ℝ) * Rstar) =
      (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hds_symm : √(∑ j, (sh j - s j) ^ 2) ≤ γ₂ * √(n : ℝ) := by simpa [sub_sq_comm] using hds
  rcases le_total T Th with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hstep := rcParamOfRate_sub_le_mul_of_le hn hR hs hsh hsum_s hsum_sh hds hle
    have hprod : T * (1 + Th) ≤ (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
      rw [← hrpow_sq]; exact mul_le_mul (by linarith) hb_sh (by positivity) (by positivity)
    exact (by linarith : Th - T ≤ (γ₂ * (n : ℝ)) * (T * (1 + Th))).trans
      ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring))
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hstep := rcParamOfRate_sub_le_mul_of_le hn hR hsh hs hsum_sh hsum_s hds_symm hle
    have hprod : Th * (1 + T) ≤ (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
      rw [← hrpow_sq]; exact mul_le_mul (by linarith) hb_s (by positivity) (by positivity)
    exact (by linarith : T - Th ≤ (γ₂ * (n : ℝ)) * (Th * (1 + T))).trans
      ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring))

/-- Exact $\ell_\infty$-Lipschitz bound in the vector argument of `tauVec`:
$|\tau(W, s) - \tau(\widehat{W}, s)| \le \|W - \widehat{W}\|_\infty$. -/
theorem abs_tauVec_sub_left_le_norm {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j)
    (W Wh : Fin n → ℝ) (Rstar : ℝ) :
    |tauVec s W Rstar - tauVec s Wh Rstar| ≤ ‖W - Wh‖ := by
  set T := rcParamOfRate s Rstar with hT_def
  have hT_nn : 0 ≤ T := rcParamOfRate_nonneg s Rstar
  rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
  · rw [tauVec_def, tauVec_def, ← hT_def, ← hT0]; simp
  let d : Fin n → ℝ := fun j ↦ s j / (1 + s j * T)
  let B : ℝ := ∑ j : Fin n, d j
  have hd_nn : ∀ j : Fin n, 0 ≤ d j := fun j ↦ div_nonneg (hs j) (by nlinarith [hs j])
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hd_nn j
  have hrew0 : ∀ V : Fin n → ℝ, tauVec s V Rstar =
      √(T * ∑ j : Fin n, V j ^ 2 * s j ^ 2 / (1 + s j * T) ^ 2) / √B := fun _ ↦ by
    rw [tauVec_def]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · rw [hrew0 W, hrew0 Wh, ← hB0]; simp
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr hB_pos
  have hrew : ∀ V : Fin n → ℝ, tauVec s V Rstar =
      (√T / √B) * √(∑ j : Fin n, (V j * d j) ^ 2) := by
    intro V
    rw [hrew0 V]
    have hsum : ∑ j : Fin n, V j ^ 2 * s j ^ 2 / (1 + s j * T) ^ 2 =
        ∑ j : Fin n, (V j * d j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [d, div_pow, mul_pow, mul_div_assoc]
    rw [hsum, Real.sqrt_mul hT_nn, div_mul_eq_mul_div]
  rw [hrew W, hrew Wh, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hrt := abs_sqrt_sum_sq_sub_le (fun j ↦ W j * d j) (fun j ↦ Wh j * d j)
  have hdiff_sq : T * ∑ j : Fin n, (W j * d j - Wh j * d j) ^ 2 ≤ ‖W - Wh‖ ^ 2 * B := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw : (W j - Wh j) ^ 2 ≤ ‖W - Wh‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (W - Wh) j) 2
    have hTd : T * d j ^ 2 ≤ d j := by
      have hden_pos : 0 < 1 + s j * T := by nlinarith [hs j]
      have hle1 : T * d j ≤ 1 := by
        dsimp only [d]; rw [← mul_div_assoc]; exact (div_le_one hden_pos).mpr (by linarith)
      nlinarith [hd_nn j]
    exact (show T * (W j * d j - Wh j * d j) ^ 2 = (W j - Wh j) ^ 2 * (T * d j ^ 2) by
      ring).trans_le (mul_le_mul hw hTd (mul_nonneg hT_nn (sq_nonneg _)) (sq_nonneg _))
  calc
    (√T / √B) * |√(∑ j, (W j * d j) ^ 2) - √(∑ j, (Wh j * d j) ^ 2)|
      ≤ (√T / √B) * √(∑ j, (W j * d j - Wh j * d j) ^ 2) :=
        mul_le_mul_of_nonneg_left hrt (by positivity)
    _ = √(T * ∑ j, (W j * d j - Wh j * d j) ^ 2) / √B := by
        rw [Real.sqrt_mul hT_nn, div_mul_eq_mul_div]
    _ ≤ √(‖W - Wh‖ ^ 2 * B) / √B :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hdiff_sq) hsqrtB_pos.le
    _ = ‖W - Wh‖ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
          mul_div_cancel_right₀ _ hsqrtB_pos.ne']

/-- Step 2 of Lemma E.1 (`\label{eq:W_bound}`, `proofs.tex`, lines 39–48):
$|\tau(W, s) - \tau(\widehat{W}, s)| \le \gamma_1 C_W$ whenever
$\|W - \widehat{W}\|_\infty \le \gamma_1 C_W$. -/
theorem abs_tauVec_sub_left_le {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j)
    {W Wh : Fin n → ℝ} {γ₁ C_W : ℝ} (hdW : ‖W - Wh‖ ≤ γ₁ * C_W) (Rstar : ℝ) :
    |tauVec s W Rstar - tauVec s Wh Rstar| ≤ γ₁ * C_W :=
  (abs_tauVec_sub_left_le_norm hs W Wh Rstar).trans hdW

private lemma tauVec_le_pi_norm {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j)
    (W : Fin n → ℝ) (Rstar : ℝ) :
    tauVec s W Rstar ≤ ‖W‖ := by
  have h := abs_tauVec_sub_left_le_norm hs W 0 Rstar
  have h0 : tauVec s 0 Rstar = 0 := by simp [tauVec_def]
  rw [h0, sub_zero, sub_zero, abs_of_nonneg (tauVec_nonneg s W Rstar)] at h
  exact h

/-- Explicit rate-dependent constant $c(R^\star) = 5 + \frac{1}{R^\star \ln 2} > 0$ in Lemma E.1
(`\label{lem:tau_perturb_union}`, `proofs.tex`, line 18). -/
noncomputable def tauPerturbConst (Rstar : ℝ) : ℝ :=
  5 + 1 / (Rstar * Real.log 2)

theorem tauPerturbConst_def (Rstar : ℝ) :
    tauPerturbConst Rstar = 5 + 1 / (Rstar * Real.log 2) := by
  rfl

@[simp]
theorem tauPerturbConst_apply (Rstar : ℝ) :
    tauPerturbConst Rstar = 5 + 1 / (Rstar * Real.log 2) := by
  rfl

theorem tauPerturbConst_pos {Rstar : ℝ} (hR : 0 < Rstar) : 0 < tauPerturbConst Rstar := by
  rw [tauPerturbConst_apply]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma resolventDiag_l2_sub_le {n : ℕ} (hn : 0 < n) {T Th T₀ γ₂ : ℝ}
    {s sh : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (hsh : ∀ j, 0 ≤ sh j)
    (hT_pos : 0 < T) (hT_le : T ≤ Th) (hT₀_pos : 0 < T₀) (hTh_lb : T₀ ≤ Th)
    (hγ₂_nn : 0 ≤ γ₂) (hds : √(∑ j, (s j - sh j) ^ 2) ≤ γ₂ * √(n : ℝ))
    (hstep1 : Th - T ≤ γ₂ * (n : ℝ) * T * (1 + Th)) :
    √(∑ j : Fin n, (s j / (1 + s j * T) - sh j / (1 + sh j * Th)) ^ 2) ≤
      (2 + 1 / T₀) * γ₂ * (n : ℝ) * √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hTh_pos : 0 < Th := lt_of_lt_of_le hT_pos hT_le
  have hT_prod : (Th - T) / (T * Th) ≤ γ₂ * (n : ℝ) * (1 + 1 / T₀) := by
    rw [div_le_iff₀ (mul_pos hT_pos hTh_pos)]
    have h1 : 1 / Th ≤ 1 / T₀ := one_div_le_one_div_of_le hT₀_pos hTh_lb
    have h2 : 1 + Th ≤ (1 + 1 / T₀) * Th := by
      have hmul := mul_le_mul_of_nonneg_right h1 hTh_pos.le
      rw [one_div_mul_cancel hTh_pos.ne'] at hmul; linarith
    exact hstep1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  let d : Fin n → ℝ := fun j ↦ s j / (1 + s j * T)
  let dm : Fin n → ℝ := fun j ↦ sh j / (1 + sh j * T)
  let dh : Fin n → ℝ := fun j ↦ sh j / (1 + sh j * Th)
  have hd_dm : √(∑ j : Fin n, (d j - dm j) ^ 2) ≤ γ₂ * √(n : ℝ) := by
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)).trans hds
    have habs := abs_div_one_add_mul_sub_le (hs j) (hsh j) hT_pos.le
    simpa [d, dm, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  let K : ℝ := γ₂ * (n : ℝ) * (1 + 1 / T₀)
  have hK_nn : 0 ≤ K := by positivity
  have hdm_dh : √(∑ j : Fin n, (dm j - dh j) ^ 2) ≤ √(n : ℝ) * K := by
    have hcoord : ∀ j : Fin n, |dm j - dh j| ≤ K := by
      intro j
      have hdenT : 0 < 1 + sh j * T := by nlinarith [hsh j]
      have hdenTh : 0 < 1 + sh j * Th := by nlinarith [hsh j]
      have hsub : dm j - dh j =
          sh j ^ 2 * (Th - T) / ((1 + sh j * T) * (1 + sh j * Th)) := by
        dsimp only [dm, dh]; rw [div_sub_div _ _ hdenT.ne' hdenTh.ne']; congr 1; ring
      rw [hsub, abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
      refine ((div_le_div_iff₀ (mul_pos hdenT hdenTh) (mul_pos hT_pos hTh_pos)).mpr ?_).trans
        hT_prod
      have h1 : (sh j * T) * (sh j * Th) ≤ (1 + sh j * T) * (1 + sh j * Th) :=
        mul_le_mul (by linarith) (by linarith) (mul_nonneg (hsh j) hTh_pos.le) hdenT.le
      exact (show sh j ^ 2 * (Th - T) * (T * Th) = (sh j * T) * (sh j * Th) * (Th - T) by
        ring).trans_le ((mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hT_le)).trans_eq (by ring))
    have hsq : ∑ j : Fin n, (dm j - dh j) ^ 2 ≤ (√(n : ℝ) * K) ^ 2 := calc
      ∑ j : Fin n, (dm j - dh j) ^ 2 ≤ ∑ _j : Fin n, K ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _ = (√(n : ℝ) * K) ^ 2 := by simp [mul_pow, Real.sq_sqrt hn_pos.le]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have h1n : γ₂ * √(n : ℝ) ≤ γ₂ * (n : ℝ) * √(n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hn_ge1 (mul_nonneg hγ₂_nn (Real.sqrt_nonneg (n : ℝ)))
    linarith
  calc
    √(∑ j : Fin n, (d j - dh j) ^ 2)
      ≤ √(∑ j : Fin n, (d j - dm j) ^ 2) + √(∑ j : Fin n, (dm j - dh j) ^ 2) :=
        sqrt_sum_sq_triangle d dm dh
    _ ≤ γ₂ * √(n : ℝ) + √(n : ℝ) * K := add_le_add hd_dm hdm_dh
    _ ≤ γ₂ * (n : ℝ) * √(n : ℝ) + √(n : ℝ) * (γ₂ * (n : ℝ) * (1 + 1 / T₀)) := by
        dsimp only [K]; linarith
    _ = (2 + 1 / T₀) * γ₂ * (n : ℝ) * √(n : ℝ) := by ring

private lemma abs_tauRatio_sub_le {T Th A Ah B Bh E₂ C_W N_ddh sqrtn ΔT : ℝ}
    (hT_pos : 0 < T) (hT_le : T ≤ Th) (hB_pos : 0 < B) (hBh_pos : 0 < Bh)
    (hE₂_pos : 0 < E₂) (hCW_nn : 0 ≤ C_W) (hN_nn : 0 ≤ N_ddh) (hsqrtn : 1 ≤ sqrtn)
    (hB_lb : 1 / E₂ ≤ B) (hT_ub : T ≤ E₂) (htau_sh_le : √Th * √Ah / √Bh ≤ C_W)
    (hsqrtA : |√A - √Ah| ≤ C_W * N_ddh) (hdiff_B : |Bh - B| ≤ sqrtn * N_ddh)
    (hΔT : (Th - T) / Th ≤ ΔT) :
    |√T * √A / √B - √Th * √Ah / √Bh| ≤ 2 * C_W * E₂ * sqrtn * N_ddh + C_W * ΔT := by
  have hTh_pos : 0 < Th := lt_of_lt_of_le hT_pos hT_le
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr hB_pos
  have hsqrtBh_pos : 0 < √Bh := Real.sqrt_pos.mpr hBh_pos
  have hsqrtTh_pos : 0 < √Th := Real.sqrt_pos.mpr hTh_pos
  have h1B : 1 / B ≤ E₂ := by
    have := one_div_le_one_div_of_le (by positivity) hB_lb
    rwa [one_div_one_div] at this
  have hsqrtTB_le : √T / √B ≤ E₂ := by
    have h2 : T / B ≤ E₂ * E₂ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul hT_ub h1B (by positivity) hE₂_pos.le
    exact ((Real.sqrt_div hT_pos.le B).symm.trans_le (Real.sqrt_le_sqrt h2)).trans_eq
      (Real.sqrt_mul_self hE₂_pos.le)
  have hsqrtB_diff : |√Bh - √B| / √B ≤ E₂ * sqrtn * N_ddh := by
    have hprod_B : Bh - B = (√Bh - √B) * (√Bh + √B) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hBh_pos.le, Real.sq_sqrt hB_pos.le]
    have hId : |√Bh - √B| / √B = |Bh - B| / ((√Bh + √B) * √B) := by
      rw [hprod_B, abs_mul, abs_of_pos (add_pos hsqrtBh_pos hsqrtB_pos)]
      field_simp [(add_pos hsqrtBh_pos hsqrtB_pos).ne', hsqrtB_pos.ne']
    have h1 : |√Bh - √B| / √B ≤ |Bh - B| / B := by
      rw [hId]
      refine div_le_div_of_nonneg_left (abs_nonneg _) hB_pos ?_
      have := mul_le_mul_of_nonneg_right (by linarith : √B ≤ √Bh + √B) hsqrtB_pos.le
      rwa [Real.mul_self_sqrt hB_pos.le] at this
    calc
      |√Bh - √B| / √B ≤ (1 / B) * |Bh - B| := by
        have : |Bh - B| / B = (1 / B) * |Bh - B| := by ring
        linarith
      _ ≤ E₂ * (sqrtn * N_ddh) := mul_le_mul h1B hdiff_B (abs_nonneg _) hE₂_pos.le
      _ = E₂ * sqrtn * N_ddh := by ring
  have hdecomp : √T * √A / √B - √Th * √Ah / √Bh =
      (√T / √B) * (√A - √Ah) +
        (√T / √Th) * (√Th * √Ah / √Bh) * ((√Bh - √B) / √B) +
        ((√T - √Th) / √Th) * (√Th * √Ah / √Bh) := by
    field_simp [hsqrtB_pos.ne', hsqrtBh_pos.ne', hsqrtTh_pos.ne']; ring
  have ht1 : |(√T / √B) * (√A - √Ah)| ≤ C_W * E₂ * N_ddh := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hsqrtTB_le hsqrtA (abs_nonneg _) hE₂_pos.le).trans_eq (by ring)
  have ht2 : |(√T / √Th) * (√Th * √Ah / √Bh) * ((√Bh - √B) / √B)| ≤
      C_W * E₂ * sqrtn * N_ddh := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      abs_div, abs_of_pos hsqrtB_pos]
    have hrat_T : √T / √Th ≤ 1 := (div_le_one hsqrtTh_pos).mpr (Real.sqrt_le_sqrt hT_le)
    exact (mul_le_mul (mul_le_mul hrat_T htau_sh_le (by positivity) zero_le_one) hsqrtB_diff
      (by positivity) (by linarith)).trans_eq (by ring)
  have ht3 : |((√T - √Th) / √Th) * (√Th * √Ah / √Bh)| ≤ C_W * ΔT := by
    have h2_nn : 0 ≤ √Th * √Ah / √Bh := by positivity
    rw [abs_mul, abs_of_nonneg h2_nn, abs_div, abs_of_pos hsqrtTh_pos]
    have hprod_T : Th - T = (√Th - √T) * (√Th + √T) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hTh_pos.le, Real.sq_sqrt hT_pos.le]
    have hsqrt_diff : |√T - √Th| / √Th ≤ (Th - T) / Th := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hT_le)),
        show (√Th - √T) / √Th = (Th - T) / ((√Th + √T) * √Th) by
          rw [hprod_T]; field_simp [(add_pos hsqrtTh_pos (Real.sqrt_pos.mpr hT_pos)).ne',
            hsqrtTh_pos.ne']]
      refine div_le_div_of_nonneg_left (sub_nonneg.mpr hT_le) hTh_pos ?_
      have := mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg T] : √Th ≤ √Th + √T)
        hsqrtTh_pos.le
      rwa [Real.mul_self_sqrt hTh_pos.le] at this
    exact ((mul_le_mul hsqrt_diff htau_sh_le (by positivity)
      (div_nonneg (sub_nonneg.mpr hT_le) hTh_pos.le)).trans
      (mul_le_mul_of_nonneg_right hΔT hCW_nn)).trans_eq (mul_comm _ _)
  have h1le : C_W * E₂ * N_ddh ≤ C_W * E₂ * sqrtn * N_ddh := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrtn (mul_nonneg hCW_nn hE₂_pos.le)) hN_nn
    linarith
  calc
    |√T * √A / √B - √Th * √Ah / √Bh|
      ≤ (|(√T / √B) * (√A - √Ah)| +
          |(√T / √Th) * (√Th * √Ah / √Bh) * ((√Bh - √B) / √B)|) +
        |((√T - √Th) / √Th) * (√Th * √Ah / √Bh)| := by
        rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (C_W * E₂ * N_ddh + C_W * E₂ * sqrtn * N_ddh) + C_W * ΔT :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ ≤ 2 * C_W * E₂ * sqrtn * N_ddh + C_W * ΔT := by linarith

private lemma abs_tauVec_sub_right_le_of_le {n : ℕ} (hn : 0 < n) {Rstar C_W γ₂ : ℝ}
    (hR : 0 < Rstar) {W s sh : Fin n → ℝ} (hW : ‖W‖ ≤ C_W)
    (hs : ∀ j, 0 ≤ s j) (hsh : ∀ j, 0 ≤ sh j)
    (hsum_s : ∑ j, s j = (n : ℝ)) (hsum_sh : ∑ j, sh j = (n : ℝ))
    (hds : √(∑ j, (s j - sh j) ^ 2) ≤ γ₂ * √(n : ℝ))
    (hT_le : rcParamOfRate s Rstar ≤ rcParamOfRate sh Rstar) :
    |tauVec s W Rstar - tauVec sh W Rstar| ≤
      tauPerturbConst Rstar * C_W * γ₂ * (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrtn_ge1 : 1 ≤ √(n : ℝ) := by simpa using Real.sqrt_le_sqrt hn_ge1
  have hCW_nn : 0 ≤ C_W := (norm_nonneg W).trans hW
  have hγ₂_nn : 0 ≤ γ₂ := nonneg_of_mul_nonneg_left
    ((Real.sqrt_nonneg _).trans hds) (Real.sqrt_pos.mpr hn_pos)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T₀ : ℝ := 2 * Real.log 2 * Rstar
  have hT₀_pos : 0 < T₀ := by positivity
  let E₂ : ℝ := (2 : ℝ) ^ (2 * (n : ℝ) * Rstar)
  let E₄ : ℝ := (2 : ℝ) ^ (4 * (n : ℝ) * Rstar)
  have hE₂_ge1 : 1 ≤ E₂ := Real.one_le_rpow (by norm_num) (by positivity)
  have hE₂_le_E₄ : E₂ ≤ E₄ := by
    have hsq : E₂ * E₂ = E₄ := by
      dsimp only [E₂, E₄]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    nlinarith
  let T := rcParamOfRate s Rstar
  let Th := rcParamOfRate sh Rstar
  obtain ⟨hT_lb, hT_ub⟩ := rcParamOfRate_bounds_of_sum_eq_n hn hs hsum_s hR
  obtain ⟨hTh_lb, hTh_ub⟩ := rcParamOfRate_bounds_of_sum_eq_n hn hsh hsum_sh hR
  have hT_pos : 0 < T := lt_of_lt_of_le hT₀_pos hT_lb
  have hTh_pos : 0 < Th := lt_of_lt_of_le hT₀_pos hTh_lb
  have hstep1 := rcParamOfRate_sub_le_mul_of_le hn hR hs hsh hsum_s hsum_sh hds hT_le
  let d : Fin n → ℝ := fun j ↦ s j / (1 + s j * T)
  let dh : Fin n → ℝ := fun j ↦ sh j / (1 + sh j * Th)
  let N_ddh : ℝ := √(∑ j : Fin n, (d j - dh j) ^ 2)
  have hN_ddh_le : N_ddh ≤ (2 + 1 / T₀) * γ₂ * (n : ℝ) * √(n : ℝ) :=
    resolventDiag_l2_sub_le hn hs hsh hT_pos hT_le hT₀_pos hTh_lb hγ₂_nn hds hstep1
  let B : ℝ := ∑ j : Fin n, d j
  let Bh : ℝ := ∑ j : Fin n, dh j
  have hB_lb : 1 / E₂ ≤ B := by
    obtain ⟨j₀, hj₀⟩ := exists_coord_ge_one_of_sum_eq_n hn hsum_s
    have h1 : 1 / E₂ ≤ 1 / (1 + T) := one_div_le_one_div_of_le (by positivity) hT_ub
    have h2 : 1 / (1 + T) ≤ d j₀ := by
      dsimp only [d]; rw [div_le_div_iff₀ (by positivity) (by nlinarith [hs j₀])]; nlinarith
    exact h1.trans (h2.trans (Finset.single_le_sum (f := d)
      (fun j _ ↦ div_nonneg (hs j) (by nlinarith [hs j])) (Finset.mem_univ j₀)))
  have hBh_pos : 0 < Bh := by
    obtain ⟨j₀, hj₀⟩ := exists_coord_ge_one_of_sum_eq_n hn hsum_sh
    exact lt_of_lt_of_le (div_pos (by linarith) (by nlinarith [hsh j₀]))
      (Finset.single_le_sum (f := dh) (fun j _ ↦ div_nonneg (hsh j) (by nlinarith [hsh j]))
        (Finset.mem_univ j₀))
  let A : ℝ := ∑ j : Fin n, (W j * d j) ^ 2
  let Ah : ℝ := ∑ j : Fin n, (W j * dh j) ^ 2
  have htau_s : tauVec s W Rstar = √T * √A / √B := by
    have hA_eq : ∑ j : Fin n, W j ^ 2 * s j ^ 2 / (1 + s j * T) ^ 2 = A :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; simp only [div_pow, mul_pow, mul_div_assoc]
    rw [tauVec_def, show rcParamOfRate s Rstar = T from rfl, hA_eq, Real.sqrt_mul hT_pos.le]
  have htau_sh : tauVec sh W Rstar = √Th * √Ah / √Bh := by
    have hAh_eq : ∑ j : Fin n, W j ^ 2 * sh j ^ 2 / (1 + sh j * Th) ^ 2 = Ah :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [dh]; simp only [div_pow, mul_pow, mul_div_assoc]
    rw [tauVec_def, show rcParamOfRate sh Rstar = Th from rfl, hAh_eq, Real.sqrt_mul hTh_pos.le]
  have hsqrtA : |√A - √Ah| ≤ C_W * N_ddh := by
    have hrt := abs_sqrt_sum_sq_sub_le (fun j ↦ W j * d j) (fun j ↦ W j * dh j)
    have hsq : ∑ j, (W j * d j - W j * dh j) ^ 2 ≤ C_W ^ 2 * ∑ j, (d j - dh j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hw : W j ^ 2 ≤ C_W ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm W j).trans hW) 2
      exact (show (W j * d j - W j * dh j) ^ 2 = W j ^ 2 * (d j - dh j) ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
    exact hrt.trans ((Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCW_nn]))
  have hdiff_B : |Bh - B| ≤ √(n : ℝ) * N_ddh := calc
    |Bh - B| = |∑ j : Fin n, (dh j - d j)| := by dsimp only [B, Bh]; rw [Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin n, |dh j - d j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |d j - dh j| := Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
    _ ≤ √(n : ℝ) * N_ddh := sum_abs_le_sqrt_card_mul_sqrt_sum_sq _
  have hΔT : (Th - T) / Th ≤ γ₂ * (n : ℝ) * E₂ := by
    rw [div_le_iff₀ hTh_pos]
    exact (by linarith : Th - T ≤ (γ₂ * (n : ℝ)) * (T * (1 + Th))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul hT_le hTh_ub (by positivity) hTh_pos.le)
        (by positivity)).trans_eq (by ring))
  have hrat := abs_tauRatio_sub_le hT_pos hT_le (lt_of_lt_of_le (by positivity) hB_lb) hBh_pos
    (lt_of_lt_of_le zero_lt_one hE₂_ge1) hCW_nn (Real.sqrt_nonneg _) hsqrtn_ge1 hB_lb
    (by linarith) (htau_sh.symm.trans_le ((tauVec_le_pi_norm hsh W Rstar).trans hW))
    hsqrtA hdiff_B hΔT
  have hn_pow2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn_ge1 (by norm_num)
  have hn_pow1 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    simpa using pow_le_pow_right₀ hn_ge1 (by norm_num : 1 ≤ 4)
  have hconst_eq : 5 + 2 / T₀ = tauPerturbConst Rstar := by
    rw [tauPerturbConst_apply]; dsimp only [T₀]; field_simp [hR.ne', hlog2.ne']
  rw [htau_s, htau_sh]
  calc
    |√T * √A / √B - √Th * √Ah / √Bh|
      ≤ (2 * C_W * E₂ * √(n : ℝ)) * N_ddh + C_W * (γ₂ * (n : ℝ) * E₂) := by linarith [hrat]
    _ ≤ (2 * C_W * E₂ * √(n : ℝ)) * ((2 + 1 / T₀) * γ₂ * (n : ℝ) * √(n : ℝ)) +
          C_W * γ₂ * ((n : ℝ) * E₂) := by
        have hm := mul_le_mul_of_nonneg_left hN_ddh_le
          (show 0 ≤ 2 * C_W * E₂ * √(n : ℝ) by positivity)
        linarith
    _ = (4 + 2 / T₀) * C_W * γ₂ * ((n : ℝ) * (√(n : ℝ) * √(n : ℝ)) * E₂) +
          C_W * γ₂ * ((n : ℝ) * E₂) := by ring
    _ = (4 + 2 / T₀) * C_W * γ₂ * ((n : ℝ) ^ 2 * E₂) + C_W * γ₂ * ((n : ℝ) * E₂) := by
        rw [Real.mul_self_sqrt hn_pos.le]; ring
    _ ≤ (4 + 2 / T₀) * C_W * γ₂ * ((n : ℝ) ^ 4 * E₄) + C_W * γ₂ * ((n : ℝ) ^ 4 * E₄) := by
        have hp1 := mul_le_mul hn_pow2 hE₂_le_E₄ (by positivity) (by positivity)
        have hp2 := mul_le_mul hn_pow1 hE₂_le_E₄ (by positivity) (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity))
          (mul_le_mul_of_nonneg_left hp2 (by positivity))
    _ = tauPerturbConst Rstar * C_W * γ₂ * (n : ℝ) ^ 4 * E₄ := by rw [← hconst_eq]; ring

/-- Step 3 of Lemma E.1 (`proofs.tex`, lines 49–86): spectrum perturbation of `tauVec` at fixed
input vector $W$ with $\|W\|_\infty \le C_W$. -/
theorem abs_tauVec_sub_right_le {n : ℕ} (hn : 0 < n) {Rstar C_W γ₂ : ℝ} (hR : 0 < Rstar)
    {W s sh : Fin n → ℝ} (hW : ‖W‖ ≤ C_W) (hs : ∀ j, 0 ≤ s j) (hsh : ∀ j, 0 ≤ sh j)
    (hsum_s : ∑ j, s j = (n : ℝ)) (hsum_sh : ∑ j, sh j = (n : ℝ))
    (hds : √(∑ j, (s j - sh j) ^ 2) ≤ γ₂ * √(n : ℝ)) :
    |tauVec s W Rstar - tauVec sh W Rstar| ≤
      tauPerturbConst Rstar * C_W * γ₂ * (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
  rcases le_total (rcParamOfRate s Rstar) (rcParamOfRate sh Rstar) with hle | hle
  · exact abs_tauVec_sub_right_le_of_le hn hR hW hs hsh hsum_s hsum_sh hds hle
  · rw [abs_sub_comm]
    have hds_symm : √(∑ j, (sh j - s j) ^ 2) ≤ γ₂ * √(n : ℝ) := by simpa [sub_sq_comm] using hds
    exact abs_tauVec_sub_right_le_of_le hn hR hW hsh hs hsum_sh hsum_s hds_symm hle

/-- Lemma E.1 (`\label{lem:tau_perturb_union}`, `proofs.tex`, lines 4–19 and 88–94): joint
perturbation of $\tau(W, s)$ under $\ell_\infty$ perturbation of $W$ and $\ell_2$ perturbation of
$s$, valid for every $n \ge 1$ with explicit constant `tauPerturbConst Rstar`. Because Step 2
(`abs_tauVec_sub_left_le`) requires only $\|W - \widehat{W}\|_\infty \le \gamma_1 C_W$, only
$\|\widehat{W}\|_\infty \le C_W$ is needed in Step 4. -/
theorem abs_tauVec_sub_le {n : ℕ} (hn : 0 < n) {Rstar C_W γ₁ γ₂ : ℝ} (hR : 0 < Rstar)
    {W Wh s sh : Fin n → ℝ} (hWh : ‖Wh‖ ≤ C_W)
    (hs : ∀ j, 0 ≤ s j) (hsh : ∀ j, 0 ≤ sh j)
    (hsum_s : ∑ j, s j = (n : ℝ)) (hsum_sh : ∑ j, sh j = (n : ℝ))
    (hdW : ‖W - Wh‖ ≤ γ₁ * C_W) (hds : √(∑ j, (s j - sh j) ^ 2) ≤ γ₂ * √(n : ℝ)) :
    |tauVec s W Rstar - tauVec sh Wh Rstar| ≤
      γ₁ * C_W +
        tauPerturbConst Rstar * C_W * γ₂ * (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
  calc
    |tauVec s W Rstar - tauVec sh Wh Rstar|
      = |(tauVec s W Rstar - tauVec s Wh Rstar) + (tauVec s Wh Rstar - tauVec sh Wh Rstar)| := by
        ring_nf
    _ ≤ |tauVec s W Rstar - tauVec s Wh Rstar| + |tauVec s Wh Rstar - tauVec sh Wh Rstar| :=
        abs_add_le _ _
    _ ≤ γ₁ * C_W +
          tauPerturbConst Rstar * C_W * γ₂ * (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) :=
        add_le_add (abs_tauVec_sub_left_le hs hdW Rstar)
          (abs_tauVec_sub_right_le hn hR hWh hs hsh hsum_s hsum_sh hds)

/-- Basis-independent matrix form of Lemma E.1 (`random_coding_gaussian.tex`, lines 301–308):
perturbation of `tauMatrix W (U * diagonal s * Uᵀ) Rstar` across two orthogonal spectral
decompositions. -/
theorem abs_tauMatrix_sub_le {n : ℕ} (hn : 0 < n) {Rstar C_W γ₁ γ₂ : ℝ} (hR : 0 < Rstar)
    (W : EuclideanSpace ℝ (Fin n)) {U Ut : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hUt : Ut ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {s sh : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (hsh : ∀ j, 0 ≤ sh j)
    (hsum_s : ∑ j, s j = (n : ℝ)) (hsum_sh : ∑ j, sh j = (n : ℝ))
    (hUtW : ‖Utᵀ *ᵥ W.ofLp‖ ≤ C_W)
    (hdUW : ‖Uᵀ *ᵥ W.ofLp - Utᵀ *ᵥ W.ofLp‖ ≤ γ₁ * C_W)
    (hds : √(∑ j, (s j - sh j) ^ 2) ≤ γ₂ * √(n : ℝ)) :
    |tauMatrix W (U * Matrix.diagonal s * Uᵀ) Rstar -
        tauMatrix W (Ut * Matrix.diagonal sh * Utᵀ) Rstar| ≤
      γ₁ * C_W +
        tauPerturbConst Rstar * C_W * γ₂ * (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
  rw [tauMatrix_eq_tauVec_of_orthogonal_diagonal W hU hs Rstar,
    tauMatrix_eq_tauVec_of_orthogonal_diagonal W hUt hsh Rstar]
  exact abs_tauVec_sub_le hn hR hUtW hs hsh hsum_s hsum_sh hdUW hds

/-! ### Perturbation of `rcDistortion` (`random_coding_gaussian.tex`, lines 253–258) -/

private lemma mul_rcDistortion_sub_le_of_le {n : ℕ} (hn : 0 < n) {Rstar : ℝ} (hR : 0 < Rstar)
    {lam s : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hs : ∀ j, 0 ≤ s j)
    (hpos_lam : 0 < ∑ j, lam j) (hpos_s : 0 < ∑ j, s j)
    (hT_le : rcParamOfRate lam Rstar ≤ rcParamOfRate s Rstar) :
    |(n : ℝ) * rcDistortion lam Rstar - (n : ℝ) * rcDistortion s Rstar| ≤
      2 * ∑ j : Fin n, |lam j - s j| := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set T₁ := rcParamOfRate lam Rstar
  set T₂ := rcParamOfRate s Rstar
  have hT₁_pos : 0 < T₁ := rcParamOfRate_pos hn hlam hpos_lam hR
  have hrew : ∀ μ : Fin n → ℝ,
      (n : ℝ) * rcDistortion μ Rstar =
        ∑ i : Fin n, μ i / (1 + μ i * rcParamOfRate μ Rstar) := fun μ ↦ by
    rw [rcDistortion_def, rcDistortionParam_apply, ← mul_assoc, mul_one_div_cancel hn_ne, one_mul]
  rw [hrew lam, hrew s]
  set g₁ := ∑ i : Fin n, lam i / (1 + lam i * T₁)
  set gm := ∑ i : Fin n, s i / (1 + s i * T₁)
  set g₂ := ∑ i : Fin n, s i / (1 + s i * T₂)
  have hpart1 : |g₁ - gm| ≤ ∑ i : Fin n, |lam i - s i| := calc
    |g₁ - gm| = |∑ i : Fin n, (lam i / (1 + lam i * T₁) - s i / (1 + s i * T₁))| := by
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, |lam i / (1 + lam i * T₁) - s i / (1 + s i * T₁)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, |lam i - s i| :=
      Finset.sum_le_sum fun i _ ↦ abs_div_one_add_mul_sub_le (hlam i) (hs i) hT₁_pos.le
  have hpart2_nn : 0 ≤ gm - g₂ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr ?_
    exact div_le_div_of_nonneg_left (hs i) (by nlinarith [hs i]) (by nlinarith [hs i])
  have hpart2 : |gm - g₂| ≤ ∑ i : Fin n, |lam i - s i| := by
    rw [abs_of_nonneg hpart2_nn, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        s i / (1 + s i * T₁) - s i / (1 + s i * T₂) ≤
          (1 / T₁) * (Real.log (1 + s i * T₂) - Real.log (1 + s i * T₁)) := by
      intro i
      set a := 1 + s i * T₁
      set b := 1 + s i * T₂
      have ha_pos : 0 < a := by nlinarith [hs i]
      have hb_pos : 0 < b := by nlinarith [hs i]
      have hab : a ≤ b := by nlinarith [hs i]
      have hfac : s i / a - s i / b = (s i / a) * ((b - a) / b) := by
        field_simp [ha_pos.ne', hb_pos.ne']
      have hf1 : s i / a ≤ 1 / T₁ := by
        rw [div_le_div_iff₀ ha_pos hT₁_pos]; simp only [a]; linarith
      have hf2 : (b - a) / b ≤ Real.log b - Real.log a := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
        rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h1
        have h2 : (b - a) / b = 1 - a / b := by field_simp [hb_pos.ne']
        linarith
      rw [hfac]
      exact mul_le_mul hf1 hf2 (div_nonneg (sub_nonneg.mpr hab) hb_pos.le) (by positivity)
    calc
      ∑ i : Fin n, (s i / (1 + s i * T₁) - s i / (1 + s i * T₂))
        ≤ ∑ i : Fin n, (1 / T₁) * (Real.log (1 + s i * T₂) - Real.log (1 + s i * T₁)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (1 / T₁) * (∑ i : Fin n, Real.log (1 + s i * T₂) -
            ∑ i : Fin n, Real.log (1 + s i * T₁)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = (1 / T₁) * ∑ i : Fin n, (Real.log (1 + lam i * T₁) - Real.log (1 + s i * T₁)) := by
          rw [sum_log_rcParamOfRate_eq hn hR hs hpos_s,
            ← sum_log_rcParamOfRate_eq hn hR hlam hpos_lam, ← Finset.sum_sub_distrib]
      _ ≤ (1 / T₁) * ∑ i : Fin n, |Real.log (1 + lam i * T₁) - Real.log (1 + s i * T₁)| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ le_abs_self _) (by positivity)
      _ ≤ (1 / T₁) * ∑ i : Fin n, |(1 + lam i * T₁) - (1 + s i * T₁)| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            abs_log_sub_le_abs_sub (by nlinarith [hlam i]) (by nlinarith [hs i])) (by positivity)
      _ = ∑ i : Fin n, |lam i - s i| := by
          have hrew2 : ∀ i : Fin n, |(1 + lam i * T₁) - (1 + s i * T₁)| = T₁ * |lam i - s i| :=
            fun i ↦ by
              rw [show (1 + lam i * T₁) - (1 + s i * T₁) = T₁ * (lam i - s i) by ring, abs_mul,
                abs_of_pos hT₁_pos]
          simp_rw [hrew2, ← Finset.mul_sum]
          field_simp [hT₁_pos.ne']
  calc
    |g₁ - g₂| = |(g₁ - gm) + (gm - g₂)| := by ring_nf
    _ ≤ |g₁ - gm| + |gm - g₂| := abs_add_le _ _
    _ ≤ ∑ i, |lam i - s i| + ∑ i, |lam i - s i| := add_le_add hpart1 hpart2
    _ = 2 * ∑ i, |lam i - s i| := (two_mul _).symm

/-- Unnormalized $\ell_1$-Lipschitz bound on $n \mathbf{D}_{\mathrm{rc}}(\lambda, R^\star)$
(`random_coding_gaussian.tex`, lines 253–258):
$|n \mathbf{D}_{\mathrm{rc}}(\lambda, R^\star) - n \mathbf{D}_{\mathrm{rc}}(s, R^\star)| \le
2 \sum_{j=1}^n |\lambda_j - s_j|$. -/
theorem abs_mul_rcDistortion_sub_le {n : ℕ} (hn : 0 < n) {Rstar : ℝ} (hR : 0 < Rstar)
    {lam s : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hs : ∀ j, 0 ≤ s j)
    (hpos_lam : 0 < ∑ j, lam j) (hpos_s : 0 < ∑ j, s j) :
    |(n : ℝ) * rcDistortion lam Rstar - (n : ℝ) * rcDistortion s Rstar| ≤
      2 * ∑ j : Fin n, |lam j - s j| := by
  rcases le_total (rcParamOfRate lam Rstar) (rcParamOfRate s Rstar) with hle | hle
  · exact mul_rcDistortion_sub_le_of_le hn hR hlam hs hpos_lam hpos_s hle
  · rw [abs_sub_comm]
    have hsymm : ∑ j : Fin n, |s j - lam j| = ∑ j : Fin n, |lam j - s j| :=
      Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
    rw [← hsymm]
    exact mul_rcDistortion_sub_le_of_le hn hR hs hlam hpos_s hpos_lam hle

/-- Euclidean Lipschitz perturbation of `rcDistortion` (`random_coding_gaussian.tex`, lines
253–258):
$|\mathbf{D}_{\mathrm{rc}}(\lambda, R^\star) - \mathbf{D}_{\mathrm{rc}}(s, R^\star)| \le
\frac{2}{\sqrt{n}} \|\lambda - s\|_2$. -/
theorem abs_rcDistortion_sub_le {n : ℕ} (hn : 0 < n) {Rstar : ℝ} (hR : 0 < Rstar)
    {lam s : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hs : ∀ j, 0 ≤ s j)
    (hpos_lam : 0 < ∑ j, lam j) (hpos_s : 0 < ∑ j, s j) :
    |rcDistortion lam Rstar - rcDistortion s Rstar| ≤
      (2 / √(n : ℝ)) * √(∑ j : Fin n, (lam j - s j) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul := abs_mul_rcDistortion_sub_le hn hR hlam hs hpos_lam hpos_s
  rw [← mul_sub, abs_mul, abs_of_pos hn_pos] at hmul
  have hcs := sum_abs_le_sqrt_card_mul_sqrt_sum_sq (fun j ↦ lam j - s j)
  have h1 : (n : ℝ) * |rcDistortion lam Rstar - rcDistortion s Rstar| ≤
      2 * (√(n : ℝ) * √(∑ j : Fin n, (lam j - s j) ^ 2)) :=
    hmul.trans (mul_le_mul_of_nonneg_left hcs zero_le_two)
  rw [mul_comm, ← le_div_iff₀ hn_pos] at h1
  refine h1.trans_eq ?_
  refine (div_eq_iff hn_pos.ne').mpr ?_
  calc
    2 * (√(n : ℝ) * √(∑ j, (lam j - s j) ^ 2))
      = (2 / √(n : ℝ)) * √(∑ j, (lam j - s j) ^ 2) * (√(n : ℝ) * √(n : ℝ)) := by
        field_simp [hsqrtn_pos.ne']
    _ = (2 / √(n : ℝ)) * √(∑ j, (lam j - s j) ^ 2) * (n : ℝ) := by
        rw [Real.mul_self_sqrt hn_pos.le]

end Papers.arxiv_2602_05790
