module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11011.MasterIdentityAnalytic

/-!
# Interval-Restricted Weighted Partitions: False Theta Formula and Parity Rule

Proof of Theorem 1 (Conjecture 1) and Corollary 1 from Section 4.1 of Andrews, El Bachraoui,
Dhar, Goswami, and Li (arXiv:2606.11011), obtained by specializing the closed form for
$z \mathcal{A}(z, q)$ at $z = -1$ and evaluating $F(-1, q)$ via the Rogers--Fine identity,
under standard Lean axioms.

## Main declarations

* **Auxiliary $z = -1$ evaluation and false theta identity**: `calAEval_neg_one_eq_sub_seriesF`,
  `summable_chi_mul_pow_tri`, `seriesF_neg_one_eq_alternating`, `seriesF_neg_one_eq_falseTheta`.
* **Theorem 1 (analytic and formal power series forms)**: `thm_main1_analytic`, `thm_main1_formal`,
  `thm_main1_formal_inv`, `thm_main1_formal_reduced`.
* **Corollary 1 (parity rule on triangular intervals)**: `a2Signed_add_pred_eq`,
  `cor_a2Signed_eq_beta_pos`, `cor_a2Signed_eq_beta`, `cor_a2Signed_even_interval`,
  `cor_a2Signed_odd_interval`.

## Source correspondence

* Section 4.1 (Eqs. (4.1) and (4.3), Theorem 1, Conjecture 1, Corollary 1 of arXiv:2606.11011):
  `calAEval_neg_one_eq_sub_seriesF`, `seriesF_neg_one_eq_alternating`,
  `seriesF_neg_one_eq_falseTheta`, `thm_main1_analytic`, `thm_main1_formal`,
  `thm_main1_formal_inv`, `thm_main1_formal_reduced`, `a2Signed_add_pred_eq`,
  `cor_a2Signed_eq_beta_pos`, `cor_a2Signed_eq_beta`, `cor_a2Signed_even_interval`,
  `cor_a2Signed_odd_interval`.

-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Auxiliary $z = -1$ closed form and false theta evaluation of $F(-1, q)$ -/

section AnalyticFalseTheta

private def blockEquiv (k : ℕ) (hk : 0 < k) : ℕ × Fin k ≃ ℕ where
  toFun p := k * p.1 + p.2.1
  invFun m := (m / k, ⟨m % k, Nat.mod_lt m hk⟩)
  left_inv p := by
    rcases p with ⟨n, ⟨a, ha⟩⟩
    ext
    · dsimp; rw [Nat.mul_add_div hk, Nat.div_eq_of_lt ha, add_zero]
    · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  right_inv m := Nat.div_add_mod m k

private lemma tsum_nat_block {𝕜 : Type*} [NormedField 𝕜]
    {g : ℕ → 𝕜} (k : ℕ) (hk : 0 < k) (hg : Summable g) :
    (∑' s : ℕ, g s) = ∑' n : ℕ, ∑ a : Fin k, g (k * n + a.1) := by
  let e := blockEquiv k hk
  have hge : Summable (fun p : ℕ × Fin k ↦ g (e p)) := e.summable_iff.mpr hg
  calc (∑' s : ℕ, g s) = ∑' p : ℕ × Fin k, g (e p) := (e.tsum_eq g).symm
    _ = ∑' n : ℕ, ∑' a : Fin k, g (e (n, a)) := hge.tsum_prod' fun _ ↦ Summable.of_finite
    _ = ∑' n : ℕ, ∑ a : Fin k, g (k * n + a.1) :=
        tsum_congr fun n ↦ tsum_fintype fun a : Fin k ↦ g (e (n, a))

private lemma tri_four_mul (n : ℕ) : tri (4 * n) = 8 * n ^ 2 + 2 * n := by
  rw [tri_eq_mul_div, show 4 * n * (4 * n + 1) = 2 * (8 * n ^ 2 + 2 * n) by ring,
    Nat.mul_div_right _ two_pos]

private lemma tri_four_mul_add_one (n : ℕ) : tri (4 * n + 1) = 8 * n ^ 2 + 6 * n + 1 := by
  rw [tri_succ, tri_four_mul]; ring

private lemma tri_four_mul_add_two (n : ℕ) : tri (4 * n + 2) = 8 * n ^ 2 + 10 * n + 3 := by
  rw [show 4 * n + 2 = (4 * n + 1) + 1 by ring, tri_succ, tri_four_mul_add_one]; ring

private lemma tri_four_mul_add_three (n : ℕ) : tri (4 * n + 3) = 8 * n ^ 2 + 14 * n + 6 := by
  rw [show 4 * n + 3 = (4 * n + 2) + 1 by ring, tri_succ, tri_four_mul_add_two]; ring

private lemma chi_four_mul (n : ℕ) : chi (4 * n) = -1 := by
  rw [chi_mod_four, Nat.mul_mod_right]; exact chi_zero

private lemma chi_four_mul_add_one (n : ℕ) : chi (4 * n + 1) = -1 := by
  rw [chi_mod_four, show 4 * n + 1 = 1 + 4 * n by ring, Nat.add_mul_mod_self_left]; exact chi_one

private lemma chi_four_mul_add_two (n : ℕ) : chi (4 * n + 2) = 1 := by
  rw [chi_mod_four, show 4 * n + 2 = 2 + 4 * n by ring, Nat.add_mul_mod_self_left]; exact chi_two

private lemma chi_four_mul_add_three (n : ℕ) : chi (4 * n + 3) = 1 := by
  rw [chi_mod_four, show 4 * n + 3 = 3 + 4 * n by ring, Nat.add_mul_mod_self_left]; exact chi_three

section NormedComplete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Specialization of the closed form for $z \mathcal{A}(z, q)$ at $z = -1$
(`eq A-from-F`): for $\lVert q \rVert < 1$,
$A(q) = \frac{q}{1 - q^2} - \frac{q}{1 + q} F(-1, q)$. -/
theorem calAEval_neg_one_eq_sub_seriesF {q : 𝕜} (hq : ‖q‖ < 1) :
    calAEval (-1 : 𝕜) q = q / (1 - q ^ 2) - q / (1 + q) * seriesF (-1 : 𝕜) q := by
  have h := mainTheorem_calA (z := (-1 : 𝕜)) hq (by simpa using hq)
  rw [neg_one_mul] at h
  linear_combination -h

/-- Summability of the false theta series $\sum_{s \ge 0} \chi(s) q^{T_s}$ for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_chi_mul_pow_tri {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun s : ℕ ↦ (chi s : 𝕜) * q ^ tri s := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun s ↦ ?_
  have hchi : ‖(chi s : 𝕜)‖ = 1 := by
    rw [chi_def]
    split_ifs <;> simp
  rw [norm_mul, hchi, one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_tri s)

private lemma summable_alternating_seriesF {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ (-1 : 𝕜) ^ m * q ^ (2 * m ^ 2 + m) * (1 + q ^ (2 * m + 1)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2) fun m ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have h1 : ‖q‖ ^ (2 * m ^ 2 + m) ≤ ‖q‖ ^ m :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have h2 : ‖1 + q ^ (2 * m + 1)‖ ≤ 2 := by
    refine (norm_add_le (1 : 𝕜) (q ^ (2 * m + 1))).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * m + 1)]
  calc ‖q‖ ^ (2 * m ^ 2 + m) * ‖1 + q ^ (2 * m + 1)‖
      ≤ ‖q‖ ^ m * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 2 * ‖q‖ ^ m := mul_comm _ _

/-- Alternating series evaluation of $F(-1, q)$ obtained via the Rogers--Fine identity:
for $\lVert q \rVert < 1$,
$F(-1, q) = \sum_{m \ge 0} (-1)^m q^{2m^2 + m} (1 + q^{2m + 1})$. -/
theorem seriesF_neg_one_eq_alternating {q : 𝕜} (hq : ‖q‖ < 1) :
    seriesF (-1 : 𝕜) q =
      ∑' m : ℕ, (-1 : 𝕜) ^ m * q ^ (2 * m ^ 2 + m) * (1 + q ^ (2 * m + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [seriesF_def]
    have hL : (∑' n : ℕ, TauCeti.qPochhammer (-(-1 : 𝕜) * 0) (0 ^ 2) n * (0 : 𝕜) ^ n /
        TauCeti.qPochhammer ((-1 : 𝕜) * 0 ^ 2) (0 ^ 2) n) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow hn]
    have hR : (∑' m : ℕ, (-1 : 𝕜) ^ m * (0 : 𝕜) ^ (2 * m ^ 2 + m) *
        (1 + (0 : 𝕜) ^ (2 * m + 1))) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro m hm; simp [zero_pow (show 2 * m ^ 2 + m ≠ 0 by positivity)]
    rw [hL, hR]
  have hq2_lt : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hβ0 : -(q ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hq0)
  have hβ : ∀ k : ℕ, -(q ^ 2) * (q ^ 2) ^ k ≠ 1 := fun k hk ↦ by
    have hlt : ‖-(q ^ 2) * (q ^ 2) ^ k‖ < 1 := by
      rw [norm_mul, norm_neg, norm_pow (q ^ 2) k]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq2_lt.le)).trans_lt hq2_lt
    rw [hk, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hq_ne : ∀ k : ℕ, q * (q ^ 2) ^ k ≠ 1 := fun k hk ↦ by
    have hlt : ‖q * (q ^ 2) ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg q)
        (pow_le_one₀ (norm_nonneg _) hq2_lt.le)).trans_lt hq
    rw [hk, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hrf := QCalculus.tsum_rogersFine (𝕜 := 𝕜) q (β := -(q ^ 2)) (τ := q) (q := q ^ 2)
    hq2_lt hq hβ0 hβ
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hparam : q * q * q ^ 2 / -(q ^ 2) = -(q ^ 2) := by
    field_simp [hq2_ne]
  have hL_eq : seriesF (-1 : 𝕜) q =
      ∑' n : ℕ, TauCeti.qPochhammer q (q ^ 2) n /
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * q ^ n := by
    rw [seriesF_def]
    refine tsum_congr fun n ↦ ?_
    rw [show -(-1 : 𝕜) * q = q by ring, show (-1 : 𝕜) * q ^ 2 = -(q ^ 2) by ring,
      div_mul_eq_mul_div]
  rw [hL_eq, ← hrf]
  refine tsum_congr fun n ↦ ?_
  have hPq : TauCeti.qPochhammer q (q ^ 2) n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]; exact fun j _ ↦ hq_ne j
  have hPβ : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]; exact fun j _ ↦ hβ j
  have h1q_odd : 1 - q ^ (2 * n + 1) ≠ 0 := by
    rw [show q ^ (2 * n + 1) = q * (q ^ 2) ^ n by rw [← pow_mul, ← pow_succ']]
    exact sub_ne_zero.mpr (hq_ne n).symm
  have h_succ : TauCeti.qPochhammer q (q ^ 2) (n + 1) =
      TauCeti.qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_succ']
  have h_diff : 1 - q * q * (q ^ 2) ^ (2 * n) =
      (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) := by
    rw [← pow_mul, show q * q * q ^ (2 * (2 * n)) = (q ^ (2 * n + 1)) ^ 2 by
      rw [← pow_mul]; ring_nf]
    ring
  have h_pow : (-(q ^ 2)) ^ n * q ^ n * (q ^ 2) ^ (n ^ 2 - n) =
      (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + n) := by
    have hle : n ≤ n ^ 2 := by nlinarith
    rw [neg_pow, ← pow_mul, ← pow_mul,
      show (-1 : 𝕜) ^ n * q ^ (2 * n) * q ^ n * q ^ (2 * (n ^ 2 - n)) =
        (-1 : 𝕜) ^ n * (q ^ (2 * n) * q ^ n * q ^ (2 * (n ^ 2 - n))) by ring,
      ← pow_add, ← pow_add, show 2 * n + n + 2 * (n ^ 2 - n) = 2 * n ^ 2 + n by omega]
  rw [hparam, h_succ, h_diff]
  calc TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n *
          ((1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1))) * (-(q ^ 2)) ^ n * q ^ n *
          (q ^ 2) ^ (n ^ 2 - n) /
        (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n *
          (TauCeti.qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1))))
      = (-(q ^ 2)) ^ n * q ^ n * (q ^ 2) ^ (n ^ 2 - n) * (1 + q ^ (2 * n + 1)) := by
          field_simp [hPq, hPβ, h1q_odd]
    _ = (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + n) * (1 + q ^ (2 * n + 1)) := by
          rw [h_pow]

/-- False theta series evaluation of $F(-1, q)$ (`eq a-false-theta`, eq. (4.3)):
for $\lVert q \rVert < 1$,
$F(-1, q) = -\sum_{s \ge 0} \chi(s) q^{T_s}$. -/
theorem seriesF_neg_one_eq_falseTheta {q : 𝕜} (hq : ‖q‖ < 1) :
    seriesF (-1 : 𝕜) q = -∑' s : ℕ, (chi s : 𝕜) * q ^ tri s := by
  rw [seriesF_neg_one_eq_alternating hq,
    tsum_nat_block 2 two_pos (summable_alternating_seriesF hq),
    ← tsum_neg, tsum_nat_block 4 (by decide) ((summable_chi_mul_pow_tri hq).neg)]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  have hfin3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have he : (-1 : 𝕜) ^ (2 * n) = 1 := by rw [pow_mul]; simp
  have ho : (-1 : 𝕜) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; simp
  have hp1 : q ^ (2 * (2 * n) ^ 2 + 2 * n) = q ^ tri (4 * n) := by rw [tri_four_mul]; congr 1; ring
  have hp2 : q ^ (2 * (2 * n) ^ 2 + 2 * n) * q ^ (2 * (2 * n) + 1) = q ^ tri (4 * n + 1) := by
    rw [← pow_add, tri_four_mul_add_one]; congr 1; ring
  have hp3 : q ^ (2 * (2 * n + 1) ^ 2 + (2 * n + 1)) = q ^ tri (4 * n + 2) := by
    rw [tri_four_mul_add_two]; congr 1; ring
  have hp4 : q ^ (2 * (2 * n + 1) ^ 2 + (2 * n + 1)) * q ^ (2 * (2 * n + 1) + 1) =
      q ^ tri (4 * n + 3) := by
    rw [← pow_add, tri_four_mul_add_three]; congr 1; ring
  rw [hfin3, he, ho, one_mul, neg_one_mul, mul_add, mul_one, mul_add, mul_one, neg_mul,
    hp2, hp1, hp4, hp3, chi_four_mul, chi_four_mul_add_one, chi_four_mul_add_two,
    chi_four_mul_add_three]
  norm_num
  ring

/-- Theorem 1 (`thm main-1`, analytic form over any complete normed field `𝕜`):
for $\lVert q \rVert < 1$,
$A(q) = \frac{q}{1 - q^2} + \frac{1}{1 + q} \sum_{s \ge 0} \chi(s) q^{T_s + 1}$. -/
theorem thm_main1_analytic {q : 𝕜} (hq : ‖q‖ < 1) :
    calAEval (-1 : 𝕜) q =
      q / (1 - q ^ 2) + (1 / (1 + q)) * ∑' s : ℕ, (chi s : 𝕜) * q ^ (tri s + 1) := by
  rw [calAEval_neg_one_eq_sub_seriesF hq, seriesF_neg_one_eq_falseTheta hq]
  have hmul : q * ∑' s : ℕ, (chi s : 𝕜) * q ^ tri s =
      ∑' s : ℕ, (chi s : 𝕜) * q ^ (tri s + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun s ↦ by rw [pow_succ']; ring
  rw [← hmul]; ring

end NormedComplete

end AnalyticFalseTheta

/-! ### Formal power series forms of Theorem 1 and Corollary 1 -/

section FormalAndCorollary

private lemma coeff_X_mul_succ (f : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X * f) = PowerSeries.coeff m f := by
  rw [show PowerSeries.X * f = PowerSeries.X ^ 1 * f by rw [pow_one], PowerSeries.coeff_X_pow_mul]

private lemma coeff_X_mul_zero (f : PowerSeries ℤ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [show PowerSeries.X * f = PowerSeries.X ^ 1 * f by rw [pow_one],
    PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]

private lemma summable_norm_coeff_X_mul (f : PowerSeries ℤ) {r : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (PowerSeries.X * f) : ℤ) : ℝ)‖ * r ^ n := by
  have hshift : Summable fun m : ℕ ↦ ‖((PowerSeries.coeff m f : ℤ) : ℝ)‖ * r ^ (m + 1) := by
    simpa [pow_add, mul_assoc, mul_comm r] using hf.mul_left r
  exact (summable_nat_add_iff 1).mp (hshift.congr fun m ↦ by rw [coeff_X_mul_succ])

private lemma summable_norm_coeff_add {f g : PowerSeries ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (f + g) : ℤ) : ℝ)‖ * r ^ n :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
    rw [map_add, Int.cast_add]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _)
      (pow_nonneg hr n)).trans_eq (add_mul _ _ _)) (hf.add hg)

private lemma summable_norm_coeff_sub {f g : PowerSeries ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (f - g) : ℤ) : ℝ)‖ * r ^ n :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
    rw [map_sub, Int.cast_sub]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (pow_nonneg hr n)).trans_eq (add_mul _ _ _)) (hf.add hg)

private lemma summable_eval_of_norm {f : PowerSeries ℤ} {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) :
    Summable fun n : ℕ ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n :=
  Summable.of_norm_bounded hf fun n ↦ by
    rw [norm_mul, Real.norm_eq_abs (q ^ n), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg q) hq.le n) (norm_nonneg _)

private lemma tsum_X_mul_int (f : PowerSeries ℤ) {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) :
    (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.X * f) : ℤ) : ℝ) * q ^ n) =
      q * ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n := by
  have hfq := summable_eval_of_norm hq hf
  refine HasSum.tsum_eq ?_
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, coeff_X_mul_zero, Int.cast_zero, zero_mul,
    sub_zero]
  refine (hfq.hasSum.mul_left q).congr_fun fun m ↦ ?_
  rw [coeff_X_mul_succ, pow_succ']; ring

private lemma tsum_add_int {f g : PowerSeries ℤ} {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
    (∑' n : ℕ, ((PowerSeries.coeff n (f + g) : ℤ) : ℝ) * q ^ n) =
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n) +
      (∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n) := by
  rw [show (fun n : ℕ ↦ ((PowerSeries.coeff n (f + g) : ℤ) : ℝ) * q ^ n) =
      fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n +
        ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n from
    funext fun n ↦ by rw [map_add, Int.cast_add, add_mul],
    (summable_eval_of_norm hq hf).tsum_add (summable_eval_of_norm hq hg)]

private lemma tsum_sub_int {f g : PowerSeries ℤ} {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
    (∑' n : ℕ, ((PowerSeries.coeff n (f - g) : ℤ) : ℝ) * q ^ n) =
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n) -
      (∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n) := by
  rw [show (fun n : ℕ ↦ ((PowerSeries.coeff n (f - g) : ℤ) : ℝ) * q ^ n) =
      fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n -
        ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n from
    funext fun n ↦ by rw [map_sub, Int.cast_sub, sub_mul],
    (summable_eval_of_norm hq hf).tsum_sub (summable_eval_of_norm hq hg)]

private lemma tsum_falseThetaSeries_real {q : ℝ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ) * q ^ n) =
      ∑' s : ℕ, (chi s : ℝ) * q ^ tri s := by
  have hs : Summable fun s : ℕ ↦ (chi s : ℝ) * q ^ tri s := summable_chi_mul_pow_tri hq
  have hrange : ∀ n ∉ Set.range tri,
      ((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ) * q ^ n = 0 := fun n hn ↦ by
    rw [coeff_falseThetaSeries_of_ne_tri (fun k hk ↦ hn ⟨k, hk⟩)]; simp
  have hhas : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ) * q ^ n)
      (∑' s : ℕ, (chi s : ℝ) * q ^ tri s) := by
    rw [← tri_strictMono.injective.hasSum_iff hrange]
    exact hs.hasSum.congr_fun fun s ↦ by simp [coeff_falseThetaSeries_tri]
  exact hhas.tsum_eq

/-- Reduced formal power series identity for Theorem 1 after canceling $(1 + q)$:
$(1 - q)\big((1 + q) A(q) - q \sum_{n \ge 0} \chi(n) q^{T_n}\big) = q$. -/
theorem thm_main1_formal_reduced :
    (1 - PowerSeries.X) * ((1 + PowerSeries.X) * genA2Signed -
      PowerSeries.X * falseThetaSeries) = PowerSeries.X := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hcoeff_A : ∀ n : ℕ, ((PowerSeries.coeff n genA2Signed : ℤ) : ℝ) =
      Polynomial.aeval (-1 : ℝ) (PowerSeries.coeff n calA) := fun n ↦ by
    have hc : Polynomial.eval (-1 : ℤ) (PowerSeries.coeff n calA) =
        PowerSeries.coeff n genA2Signed := by
      simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] using
        congrArg (PowerSeries.coeff n) map_eval_neg_one_calA
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Polynomial.aeval_def,
      ← eq_intCast (algebraMap ℤ ℝ) (-1 : ℤ), Polynomial.eval₂_hom, eq_intCast, hc]
  have hsA : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n genA2Signed : ℤ) : ℝ)‖ * r ^ n := by
    have hnorm := summable_norm_calAEval (z := (-1 : ℝ)) (q := r)
      (by rw [Real.norm_of_nonneg hr.le]; exact hr1) (by norm_num [r])
    exact hnorm.congr fun n ↦ by rw [hcoeff_A, norm_mul, norm_pow, Real.norm_of_nonneg hr.le]
  have hsFT : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ)‖ * r ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hr.le hr1)
    have hbd : ‖((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ)‖ ≤ 1 := by
      by_cases h : ∃ k : ℕ, tri k = n
      · obtain ⟨k, rfl⟩ := h; rw [coeff_falseThetaSeries_tri, chi_def]; split_ifs <;> norm_num
      · push Not at h; rw [coeff_falseThetaSeries_of_ne_tri h]; simp
    exact mul_le_of_le_one_left (pow_nonneg hr.le n) hbd
  have hsA1 : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 + PowerSeries.X) * genA2Signed) : ℤ) : ℝ)‖ * r ^ n := by
    rw [add_mul, one_mul]
    exact summable_norm_coeff_add hr.le hsA (summable_norm_coeff_X_mul genA2Signed hsA)
  have hsXFT : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.X * falseThetaSeries) : ℤ) : ℝ)‖ * r ^ n :=
    summable_norm_coeff_X_mul falseThetaSeries hsFT
  set S : PowerSeries ℤ := (1 + PowerSeries.X) * genA2Signed - PowerSeries.X * falseThetaSeries
  have hsS : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n S : ℤ) : ℝ)‖ * r ^ n :=
    summable_norm_coeff_sub hr.le hsA1 hsXFT
  have hsL : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 - PowerSeries.X) * S) : ℤ) : ℝ)‖ * r ^ n := by
    rw [sub_mul, one_mul]
    exact summable_norm_coeff_sub hr.le hsS (summable_norm_coeff_X_mul S hsS)
  have hsR : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.X : PowerSeries ℤ) : ℤ) : ℝ)‖ * r ^ n :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      simp [PowerSeries.coeff_X, Finset.notMem_singleton.mp hn]
  refine powerSeries_int_eq_of_tsum_eq hr hsL hsR fun q hq ↦ ?_
  have hq1 : ‖q‖ < 1 := by rw [Real.norm_eq_abs]; exact hq.trans hr1
  have hA_sum : (∑' n : ℕ, ((PowerSeries.coeff n genA2Signed : ℤ) : ℝ) * q ^ n) =
      calAEval (-1 : ℝ) q := by
    rw [calAEval_neg_one]; exact tsum_congr fun n ↦ by simp
  have hL : (∑' n : ℕ, ((PowerSeries.coeff n ((1 - PowerSeries.X) * S) : ℤ) : ℝ) * q ^ n) =
      (1 - q) * ((1 + q) * calAEval (-1 : ℝ) q - q * ∑' s : ℕ, (chi s : ℝ) * q ^ tri s) := by
    have hS_sum : (∑' n : ℕ, ((PowerSeries.coeff n S : ℤ) : ℝ) * q ^ n) =
        (1 + q) * calAEval (-1 : ℝ) q - q * ∑' s : ℕ, (chi s : ℝ) * q ^ tri s := by
      dsimp only [S]
      rw [tsum_sub_int hq hsA1 hsXFT, add_mul, one_mul,
        tsum_add_int hq hsA (summable_norm_coeff_X_mul genA2Signed hsA),
        tsum_X_mul_int genA2Signed hq hsA, tsum_X_mul_int falseThetaSeries hq hsFT, hA_sum,
        tsum_falseThetaSeries_real hq1]
      ring
    rw [sub_mul, one_mul, tsum_sub_int hq hsS (summable_norm_coeff_X_mul S hsS),
      tsum_X_mul_int S hq hsS, hS_sum]
    ring
  have hR : (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.X : PowerSeries ℤ) : ℤ) : ℝ) *
      q ^ n) = q := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [PowerSeries.coeff_X, hn]
  have h1q : 1 + q ≠ 0 := by linarith [abs_lt.mp hq]
  have hq2_lt : q ^ 2 < 1 := by nlinarith [abs_lt.mp hq]
  have h1q2 : 1 - q ^ 2 ≠ 0 := by linarith
  have hFT_shift : q * ∑' s : ℕ, (chi s : ℝ) * q ^ tri s =
      ∑' s : ℕ, (chi s : ℝ) * q ^ (tri s + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun s ↦ by rw [pow_succ']; ring
  rw [hL, hR, thm_main1_analytic hq1, mul_sub, hFT_shift]
  field_simp [h1q, h1q2]
  ring

/-- Theorem 1 (`thm main-1`, cleared-denominator formal power series form in
$\mathbb{Z}\llbracket q \rrbracket$):
$(1 + q)(1 - q^2) A(q) = (1 + q) q + (1 - q^2) q \sum_{n \ge 0} \chi(n) q^{T_n}$. -/
theorem thm_main1_formal :
    (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) * genA2Signed =
      (1 + PowerSeries.X) * PowerSeries.X +
        (1 - PowerSeries.X ^ 2) * PowerSeries.X * falseThetaSeries := by
  have h := congrArg (fun p ↦ (1 + PowerSeries.X) * p) thm_main1_formal_reduced
  have hfac : (1 + PowerSeries.X) * (1 - PowerSeries.X : PowerSeries ℤ) =
      1 - PowerSeries.X ^ 2 := by ring
  rw [← mul_assoc, hfac] at h
  linear_combination h

/-- Theorem 1 (`thm main-1`, unit-inverse formal power series form in
$\mathbb{Z}\llbracket q \rrbracket$):
$A(q) = q (1 - q^2)^{-1} + q \Big(\sum_{n \ge 0} \chi(n) q^{T_n}\Big) (1 + q)^{-1}$. -/
theorem thm_main1_formal_inv :
    genA2Signed = PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1 +
      PowerSeries.X * falseThetaSeries * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 := by
  have hinv1 := PowerSeries.invOfUnit_mul (1 + PowerSeries.X : PowerSeries ℤ) 1 (by simp)
  have hinv2 := PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) 1 (by simp)
  set u₁ : PowerSeries ℤ := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  set u₂ : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1
  have h := congrArg (fun p ↦ u₁ * u₂ * p) thm_main1_formal
  calc genA2Signed
      = (u₁ * (1 + PowerSeries.X)) * (u₂ * (1 - PowerSeries.X ^ 2)) * genA2Signed := by
          rw [hinv1, hinv2, one_mul, one_mul]
    _ = u₁ * u₂ * ((1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) * genA2Signed) := by ring
    _ = u₁ * u₂ * ((1 + PowerSeries.X) * PowerSeries.X +
          (1 - PowerSeries.X ^ 2) * PowerSeries.X * falseThetaSeries) := h
    _ = (u₁ * (1 + PowerSeries.X)) * PowerSeries.X * u₂ +
          (u₂ * (1 - PowerSeries.X ^ 2)) * (PowerSeries.X * falseThetaSeries * u₁) := by ring
    _ = PowerSeries.X * u₂ + PowerSeries.X * falseThetaSeries * u₁ := by
          rw [hinv1, hinv2, one_mul, one_mul]

/-- Coefficient recurrence implied by Theorem 1: for every $n \ge 1$,
$a_2''(n) + a_2''(n - 1) = 1 + [q^n]\big(q \sum_{k \ge 0} \chi(k) q^{T_k}\big)$. -/
theorem a2Signed_add_pred_eq {n : ℕ} (hn : 1 ≤ n) :
    a2Signed n + a2Signed (n - 1) =
      1 + PowerSeries.coeff n (PowerSeries.X * falseThetaSeries) := by
  set S : PowerSeries ℤ := (1 + PowerSeries.X) * genA2Signed - PowerSeries.X * falseThetaSeries
  have hS : (1 - PowerSeries.X) * S = PowerSeries.X := thm_main1_formal_reduced
  have h0 : PowerSeries.coeff 0 S = 0 := by
    have hc := congrArg (PowerSeries.coeff 0) hS
    rwa [sub_mul, one_mul, map_sub, coeff_X_mul_zero, sub_zero, PowerSeries.coeff_zero_X] at hc
  have hsucc : ∀ k : ℕ, PowerSeries.coeff (k + 1) S = 1 := fun k ↦ by
    induction k with
    | zero =>
      have hc := congrArg (PowerSeries.coeff 1) hS
      rwa [sub_mul, one_mul, map_sub, show (1 : ℕ) = 0 + 1 by rfl, coeff_X_mul_succ, h0,
        sub_zero, PowerSeries.coeff_one_X] at hc
    | succ k ih =>
      have hc := congrArg (PowerSeries.coeff (k + 2)) hS
      rw [sub_mul, one_mul, map_sub, show k + 2 = (k + 1) + 1 by ring, coeff_X_mul_succ,
        PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hc
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hSn : PowerSeries.coeff (m + 1) S = 1 := hsucc m
  have hcoeffS : PowerSeries.coeff (m + 1) S = a2Signed (m + 1) + a2Signed m -
      PowerSeries.coeff (m + 1) (PowerSeries.X * falseThetaSeries) := by
    dsimp only [S]
    rw [map_sub, add_mul, one_mul, map_add, coeff_genA2Signed, coeff_X_mul_succ, coeff_genA2Signed]
  rw [Nat.add_sub_cancel]
  omega

private lemma tri_mod_two (s : ℕ) : tri s % 2 = if s % 4 < 2 then s % 2 else 1 - s % 2 := by
  have hq : s = 4 * (s / 4) + s % 4 := (Nat.div_add_mod s 4).symm
  have hmul : s * (s + 1) = 2 * (2 * (4 * (s / 4) ^ 2 + (s / 4) * (2 * (s % 4) + 1))) +
      (s % 4) * (s % 4 + 1) := by
    conv_lhs => rw [hq]
    ring
  rw [tri_eq_mul_div, hmul, Nat.mul_add_div two_pos, Nat.add_mod, Nat.mul_mod_right,
    zero_add, Nat.mod_mod]
  have hmod : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  have h2 : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hmod with h | h | h | h <;> rcases h2 with hs | hs <;> simp [h, hs] <;> omega

private lemma beta_add_pred_eq (m : ℕ) :
    beta (m + 1) + beta m =
      1 + PowerSeries.coeff (m + 1) (PowerSeries.X * falseThetaSeries) := by
  rw [coeff_X_mul_succ]
  set s := triIndex (m + 1)
  have hlt : tri s < m + 1 := tri_triIndex_lt (Nat.succ_pos m)
  have hle : m + 1 ≤ tri (s + 1) := le_tri_triIndex_succ (m + 1)
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hm_gt | hm_eq
  · have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm_gt
    have hidx_m : triIndex m = s := triIndex_eq_of_lt_le hm_gt (by omega)
    have hne : ∀ k : ℕ, tri k ≠ m := fun k hk ↦ by
      rcases le_or_gt k s with hks | hks
      · have := tri_strictMono.monotone hks; omega
      · have := tri_strictMono.monotone (show s + 1 ≤ k by omega); omega
    have hb1 : beta (m + 1) = if (m + 1) % 2 = s % 2 then 1 else 0 := by
      rw [beta_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    have hb0 : beta m = if m % 2 = s % 2 then 1 else 0 := by
      rw [beta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm_pos.ne', hidx_m]
    rw [coeff_falseThetaSeries_of_ne_tri hne, add_zero, hb1, hb0]
    have hp : (m + 1) % 2 = 0 ∧ m % 2 = 1 ∨ (m + 1) % 2 = 1 ∧ m % 2 = 0 := by omega
    have hs : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs with h3 | h3 <;> simp [h1, h2, h3]
  · rw [← hm_eq, coeff_falseThetaSeries_tri]
    by_cases hs0 : s = 0
    · simp [hs0, tri_zero, chi_zero]
    · have hm_pos : 0 < tri s := by
        calc 0 = tri 0 := tri_zero.symm
          _ < tri s := tri_strictMono (Nat.pos_of_ne_zero hs0)
      have hidx_m : triIndex (tri s) = s - 1 := triIndex_eq_of_lt_le
        (tri_strictMono (by omega : s - 1 < s))
        (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)])
      have hb1 : beta (tri s + 1) = if (tri s + 1) % 2 = s % 2 then 1 else 0 := by
        rw [beta_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _), hm_eq]
      have hb0 : beta (tri s) = if tri s % 2 = (s - 1) % 2 then 1 else 0 := by
        rw [beta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm_pos.ne', hidx_m]
      rw [hb1, hb0, chi_def]
      have htm := tri_mod_two s
      have hmod : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
      have hs2 : s % 2 = 0 ∨ s % 2 = 1 := by omega
      have hpred : (s - 1) % 2 = 1 - s % 2 := by omega
      have htris : (tri s + 1) % 2 = 1 - tri s % 2 := by omega
      rcases hmod with h | h | h | h <;> rcases hs2 with h2 | h2 <;>
        first | omega | simp [htm, h, h2, hpred, htris]

/-- Corollary 1 (`cor a2-0,1`): for every positive integer $n \ge 1$, $a_2''(n) = \beta(n)$. -/
theorem cor_a2Signed_eq_beta_pos {n : ℕ} (hn : 1 ≤ n) : a2Signed n = beta n := by
  induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih =>
    rcases m with _ | m'
    · exact a2Signed_one.trans beta_one.symm
    · have hA := a2Signed_add_pred_eq (Nat.succ_pos (m' + 1))
      have hB := beta_add_pred_eq (m' + 1)
      have ihm := ih (Nat.succ_pos m')
      rw [Nat.succ_sub_one] at hA
      linarith

/-- Parity rule `a₂''(n) = β(n)` extended to all $n \in \mathbb{N}$
(with $a_2''(0) = \beta(0) = 0$). -/
theorem cor_a2Signed_eq_beta (n : ℕ) : a2Signed n = beta n := by
  cases n with
  | zero => simp
  | succ m => exact cor_a2Signed_eq_beta_pos (Nat.succ_pos m)

/-- Corollary 1(a) (`cor a2-0,1`): on $\binom{2k}{2} < n \le \binom{2k+1}{2}$,
$a_2''(n) = 1$ if $n$ is odd and $0$ if $n$ is even. -/
theorem cor_a2Signed_even_interval {k n : ℕ} (h1 : (2 * k).choose 2 < n)
    (h2 : n ≤ (2 * k + 1).choose 2) : a2Signed n = if Odd n then 1 else 0 :=
  (cor_a2Signed_eq_beta n).trans (beta_of_even_interval h1 h2)

/-- Corollary 1(b) (`cor a2-0,1`): on $\binom{2k+1}{2} < n \le \binom{2k+2}{2}$,
$a_2''(n) = 1$ if $n$ is even and $0$ if $n$ is odd. -/
theorem cor_a2Signed_odd_interval {k n : ℕ} (h1 : (2 * k + 1).choose 2 < n)
    (h2 : n ≤ (2 * k + 2).choose 2) : a2Signed n = if Even n then 1 else 0 :=
  (cor_a2Signed_eq_beta n).trans (beta_of_odd_interval h1 h2)

end FormalAndCorollary

end Papers.arxiv_2606_11011
