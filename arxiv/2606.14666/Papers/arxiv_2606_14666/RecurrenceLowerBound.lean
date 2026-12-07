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
public import Papers.arxiv_2606_14666.StabilityPolynomials

import Mathlib.Analysis.MeanInequalities

/-!
# Analytical Lower Bound and Exact Supremum for the Stability Recurrence (`arXiv:2606.14666`)

Formalization under standard Lean axioms of the lower bound
$c^* / (\sqrt{k} + 8)^2 \le \alpha_{\mathrm{rec}}(k)$, the exact supremum
$\sup_{k \ge 1} k \cdot \alpha_{\mathrm{rec}}(k) = c^*$, and the refutation of
$k \cdot \alpha_{\mathrm{rec}}(k) \le 4.9108$ at $k = 10^{14}$ for the Section 3 recurrence
(`main.tex`, line 414) of Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang,
*An Exposition of Five Candidates Suffice for a Majority* (`arXiv:2606.14666v2`).

## Main declarations

- `Papers.arxiv_2606_14666.alphaRecLower`,
  `Papers.arxiv_2606_14666.alphaRecLower_le_alphaRec`: analytical lower bound
  $c^* / (\sqrt{k} + 8)^2 \le \alpha_{\mathrm{rec}}(k)$ for all $k \ge 1$.
- `Papers.arxiv_2606_14666.not_forall_nat_mul_alphaRec_le`,
  `Papers.arxiv_2606_14666.not_forall_nat_mul_alphaRec_le_491`,
  `Papers.arxiv_2606_14666.iSup_pnat_mul_alphaRec_eq`: formalization note on the truncated
  Section 3 proof-sketch inequality $\sup_k k \cdot \alpha_{\mathrm{rec}}(k) \le 4.9108$
  (witnessed at $k = 10^{14}$) and exact supremum $\sup_{k \ge 1} k \cdot \alpha_{\mathrm{rec}}(k)
  = c^*$.

## Source correspondence

- Section 3 (`main.tex`, lines 409–414 — optimality of $c^*$ for the recurrence sequence
  $\alpha_{\mathrm{rec}}$): `Papers.arxiv_2606_14666.alphaRecLower`,
  `Papers.arxiv_2606_14666.alphaRecLower_le_alphaRec`,
  `Papers.arxiv_2606_14666.not_forall_nat_mul_alphaRec_le`,
  `Papers.arxiv_2606_14666.not_forall_nat_mul_alphaRec_le_491`,
  `Papers.arxiv_2606_14666.iSup_pnat_mul_alphaRec_eq`.

## Formalization notes

- **Truncated constant in the recurrence supremum (Section 3 proof sketch, line 414)**:
  `main.tex` (v1, line 414) states $\sup_k \alpha(k) \cdot k \le
  4.9108$ using the recurrence of line 410. For the recurrence sequence $\alpha_{\mathrm{rec}}$
  defined by equality in line 410, the exact supremum over $k \ge 1$ is
  $c^* = (u^*)^2 / (u^* - 1) = 4.91081496\ldots > 4.9108$, so
  `Papers.arxiv_2606_14666.not_forall_nat_mul_alphaRec_le` shows that
  $k \cdot \alpha_{\mathrm{rec}}(k) \le 4.9108$ does not hold for all $k \ge 1$ (for example at
  $k = 10^{14}$), while `Papers.arxiv_2606_14666.iSup_pnat_mul_alphaRec_eq` establishes the exact
  supremum $c^*$.
-/

@[expose] public section

namespace Papers.arxiv_2606_14666

section LowerBoundAndCounterexample

private lemma uStar_lower_r : (351286 / 100000 : ℝ) ≤ uStar := uStar_mem_Icc.1
private lemma uStar_sub_one_pos_r : 0 < uStar - 1 := by linarith [uStar_lower_r]
private lemma optimalStabilityConst_pos_r : 0 < optimalStabilityConst :=
  lt_trans (by norm_num) optimalStabilityConst_gt
private lemma optimalStabilityConst_lt_five_r : optimalStabilityConst < 5 :=
  lt_trans optimalStabilityConst_lt (by norm_num)

private lemma sq_div_sub_one_mono_r {u v : ℝ} (hv : 3 ≤ v) (hvu : v ≤ u) :
    v ^ 2 / (v - 1) ≤ u ^ 2 / (u - 1) := by
  have hv1 : 0 < v - 1 := by linarith
  have hu1 : 0 < u - 1 := by linarith
  rw [div_le_div_iff₀ hv1 hu1]
  have hprod : 0 ≤ (u - v) * ((u - 1) * (v - 1) - 1) :=
    mul_nonneg (sub_nonneg.mpr hvu) (by nlinarith)
  linarith

/-- Analytical lower-bound sequence $L(0) = 1$, $L(k) = c^* / (\sqrt{k} + 8)^2$ for $k \ge 1$. -/
noncomputable def alphaRecLower (k : ℕ) : ℝ :=
  if k = 0 then 1 else optimalStabilityConst / (Real.sqrt k + 8) ^ 2

private lemma alphaRecLower_zero : alphaRecLower 0 = 1 := by simp [alphaRecLower]

private lemma alphaRecLower_pos_eq {k : ℕ} (hk : 1 ≤ k) :
    alphaRecLower k = optimalStabilityConst / (Real.sqrt k + 8) ^ 2 := by
  have hne : k ≠ 0 := by omega
  simp [alphaRecLower, hne]

private lemma alphaRecLower_pos (k : ℕ) : 0 < alphaRecLower k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [alphaRecLower]
  · rw [alphaRecLower_pos_eq (Nat.pos_of_ne_zero hk)]
    exact div_pos optimalStabilityConst_pos_r (by positivity)

private lemma alphaRecLower_lt_one {k : ℕ} (hk : 1 ≤ k) : alphaRecLower k < 1 := by
  rw [alphaRecLower_pos_eq hk, div_lt_one (by positivity)]
  have hs : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  nlinarith [optimalStabilityConst_lt_five_r]

private lemma alphaRecLower_antitone : Antitone alphaRecLower := by
  intro m n hmn
  rcases eq_or_ne m 0 with rfl | hm
  · rw [alphaRecLower_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [alphaRecLower_zero]
    · exact (alphaRecLower_lt_one (Nat.pos_of_ne_zero hn)).le
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hn1 : 1 ≤ n := hm1.trans hmn
    rw [alphaRecLower_pos_eq hm1, alphaRecLower_pos_eq hn1]
    have hsqrt : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
    have hsm : 0 < Real.sqrt m + 8 := by positivity
    have hsq : (Real.sqrt m + 8) ^ 2 ≤ (Real.sqrt n + 8) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left optimalStabilityConst_pos_r.le (by positivity) hsq

private lemma one_sub_pow_le_mul_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ℓ : ℕ) :
    1 - t ^ ℓ ≤ ℓ * (1 - t) := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    have htm : t ^ m ≤ 1 := pow_le_one₀ ht0 ht1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hstep : 1 - t ^ (m + 1) = (1 - t ^ m) + t ^ m * (1 - t) := by ring
    have hmul : t ^ m * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right htm h1t
    push_cast
    linarith

private lemma young_step_lower {a t : ℝ} {ℓ : ℕ} (ha : 0 < a) (ht : 0 ≤ t) (hℓ : 2 ≤ ℓ) :
    1 - ((ℓ - 1 : ℝ) / ℓ) * (a * ℓ) ^ ((-1 : ℝ) / (ℓ - 1)) ≤ 1 - t + a * t ^ ℓ := by
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hal_pos : 0 < a * ℓ := mul_pos ha hℓ_pos
  let p : ℝ := ℓ
  let q : ℝ := (ℓ : ℝ) / ((ℓ : ℝ) - 1)
  have hpq : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp [p]; exact_mod_cast (show 1 < ℓ by omega), ?_⟩
    dsimp [p, q]
    field_simp [hℓ_pos.ne', hℓ1_pos.ne']
    ring
  let A : ℝ := (a * ℓ) ^ ((1 : ℝ) / ℓ) * t
  let B : ℝ := (a * ℓ) ^ ((-1 : ℝ) / ℓ)
  have hyoung := Real.young_inequality_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hal_pos.le ((1 : ℝ) / ℓ)) ht)
    (Real.rpow_nonneg hal_pos.le ((-1 : ℝ) / ℓ)) hpq
  have hAB : A * B = t := by
    dsimp [A, B]
    have hsum0 : (1 : ℝ) / ℓ + (-1 : ℝ) / ℓ = 0 := by ring
    rw [mul_assoc, mul_comm t, ← mul_assoc, ← Real.rpow_add hal_pos, hsum0, Real.rpow_zero, one_mul]
  have hAp : A ^ p / p = a * t ^ ℓ := by
    dsimp [A, p]
    rw [Real.mul_rpow (Real.rpow_nonneg hal_pos.le _) ht, ← Real.rpow_mul hal_pos.le,
      one_div_mul_cancel hℓ_pos.ne', Real.rpow_one, Real.rpow_natCast]
    field_simp [hℓ_pos.ne']
  have hBq : B ^ q / q = ((ℓ - 1 : ℝ) / ℓ) * (a * ℓ) ^ ((-1 : ℝ) / (ℓ - 1)) := by
    dsimp [B, q]
    rw [← Real.rpow_mul hal_pos.le]
    have hexp : ((-1 : ℝ) / ℓ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) = (-1 : ℝ) / (ℓ - 1) := by
      field_simp [hℓ_pos.ne', hℓ1_pos.ne']
    rw [hexp, div_div_eq_mul_div]
    ring
  rw [hAB, hAp, hBq] at hyoung
  linarith

private lemma exp_step_reduction {a L : ℝ} {ℓ : ℕ} (hL0 : 0 < L) (hL1 : L < 1) (hℓ : 2 ≤ ℓ)
    (hexp : Real.exp (1 / ℓ) * Real.exp (-1 + (ℓ - 1 : ℝ) * L / (1 - L)) ≤ a * ℓ) :
    L ≤ 1 - ((ℓ - 1 : ℝ) / ℓ) * (a * ℓ) ^ ((-1 : ℝ) / (ℓ - 1)) := by
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have h1L_pos : 0 < 1 - L := sub_pos.mpr hL1
  have hfac1 : 1 - 1 / (ℓ : ℝ) ≤ Real.exp (-(1 / (ℓ : ℝ))) := Real.one_sub_le_exp_neg (1 / ℓ)
  have hfac2 : 1 + L / (1 - L) ≤ Real.exp (L / (1 - L)) := by
    rw [add_comm]
    exact Real.add_one_le_exp (L / (1 - L))
  have hfac1_nonneg : 0 ≤ 1 - 1 / (ℓ : ℝ) := by
    rw [sub_nonneg, div_le_one hℓ_pos]
    exact_mod_cast (show 1 ≤ ℓ by omega)
  have hfac2_nonneg : 0 ≤ 1 + L / (1 - L) := by positivity
  have hpow1 := pow_le_pow_left₀ hfac1_nonneg hfac1 (ℓ - 1)
  have hpow2 := pow_le_pow_left₀ hfac2_nonneg hfac2 (ℓ - 1)
  have hcast_m1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ ℓ by omega)
  have hexp1 : Real.exp (-(1 / (ℓ : ℝ))) ^ (ℓ - 1) = Real.exp (1 / ℓ) * Real.exp (-1) := by
    rw [← Real.exp_nat_mul, hcast_m1, ← Real.exp_add]
    congr 1
    field_simp [hℓ_pos.ne']
    ring
  have hexp2 : Real.exp (L / (1 - L)) ^ (ℓ - 1) = Real.exp ((ℓ - 1 : ℝ) * L / (1 - L)) := by
    rw [← Real.exp_nat_mul, hcast_m1]
    congr 1
    ring
  have hbase_eq :
      (ℓ - 1 : ℝ) / (ℓ * (1 - L)) = (1 - 1 / (ℓ : ℝ)) * (1 + L / (1 - L)) := by
    field_simp [hℓ_pos.ne', h1L_pos.ne']
    ring
  have hpow_bound : ((ℓ - 1 : ℝ) / (ℓ * (1 - L))) ^ (ℓ - 1) ≤ a * ℓ := by
    calc
      ((ℓ - 1 : ℝ) / (ℓ * (1 - L))) ^ (ℓ - 1)
          = (1 - 1 / (ℓ : ℝ)) ^ (ℓ - 1) * (1 + L / (1 - L)) ^ (ℓ - 1) := by
            rw [hbase_eq, mul_pow]
      _ ≤ Real.exp (-(1 / (ℓ : ℝ))) ^ (ℓ - 1) * Real.exp (L / (1 - L)) ^ (ℓ - 1) :=
            mul_le_mul hpow1 hpow2 (pow_nonneg hfac2_nonneg _)
              (pow_nonneg (Real.exp_pos _).le (ℓ - 1))
      _ = Real.exp (1 / ℓ) * (Real.exp (-1) * Real.exp ((ℓ - 1 : ℝ) * L / (1 - L))) := by
            rw [hexp1, hexp2, mul_assoc]
      _ = Real.exp (1 / ℓ) * Real.exp (-1 + (ℓ - 1 : ℝ) * L / (1 - L)) := by
            rw [← Real.exp_add]
      _ ≤ a * ℓ := hexp
  have hbase_nn : 0 ≤ (ℓ - 1 : ℝ) / (ℓ * (1 - L)) := by positivity
  have hal_pos : 0 < a * ℓ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hexp
  have hrpow_le : (ℓ - 1 : ℝ) / (ℓ * (1 - L)) ≤ (a * ℓ) ^ ((1 : ℝ) / (ℓ - 1)) := by
    rw [← Real.rpow_natCast ((ℓ - 1 : ℝ) / (ℓ * (1 - L))) (ℓ - 1), hcast_m1] at hpow_bound
    have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hpow_bound
      (inv_nonneg.mpr hℓ1_pos.le)
    rw [← Real.rpow_mul hbase_nn, mul_inv_cancel₀ hℓ1_pos.ne', Real.rpow_one] at hinv
    rw [one_div]
    exact hinv
  have hneg_rpow : (a * ℓ) ^ ((-1 : ℝ) / (ℓ - 1)) ≤ ℓ * (1 - L) / (ℓ - 1 : ℝ) := by
    have hneg_eq : (a * ℓ) ^ ((-1 : ℝ) / (ℓ - 1)) = ((a * ℓ) ^ ((1 : ℝ) / (ℓ - 1)))⁻¹ := by
      rw [← Real.rpow_neg hal_pos.le, neg_div]
    rw [hneg_eq, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hal_pos _) hℓ1_pos]
    have hmul := mul_le_mul_of_nonneg_right hrpow_le (mul_pos hℓ_pos h1L_pos).le
    have hsimp : (ℓ - 1 : ℝ) / (ℓ * (1 - L)) * (ℓ * (1 - L)) = (ℓ - 1 : ℝ) := by
      field_simp [hℓ_pos.ne', h1L_pos.ne']
    linarith
  have hfinal : ((ℓ - 1 : ℝ) / ℓ) * (a * ℓ) ^ ((-1 : ℝ) / (ℓ - 1)) ≤ 1 - L := by
    calc
      ((ℓ - 1 : ℝ) / ℓ) * (a * ℓ) ^ ((-1 : ℝ) / (ℓ - 1))
          ≤ ((ℓ - 1 : ℝ) / ℓ) * (ℓ * (1 - L) / (ℓ - 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hneg_rpow (by positivity)
      _ = 1 - L := by field_simp [hℓ_pos.ne', hℓ1_pos.ne']
  linarith

private lemma inv_mul_cancel_bound {A B P Q : ℝ} (hA : 0 ≤ A) (hQ : 0 < Q)
    (h1 : B ≤ 1 / Q) (h2 : A ≤ P * Q) : A * B ≤ P := by
  calc
    A * B ≤ A * (1 / Q) := mul_le_mul_of_nonneg_left h1 hA
    _ ≤ (P * Q) * (1 / Q) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = P := by rw [mul_assoc, mul_one_div_cancel hQ.ne', mul_one]

private lemma lower_step_case_two_full {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ14 : ℓ < 14) :
    Real.exp (1 / ℓ) *
        Real.exp (-1 + (ℓ - 1 : ℝ) * alphaRecLower ℓ / (1 - alphaRecLower ℓ)) ≤
      alphaRecLower (ℓ - ℓ) * ℓ := by
  have hk : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  set L := alphaRecLower ℓ
  have ha1 : alphaRecLower (ℓ - ℓ) = 1 := by simp [alphaRecLower]
  rw [ha1, one_mul, ← Real.exp_add]
  have hL_ub : L ≤ 5 / ((ℓ : ℝ) + 64) := by
    dsimp [L]
    rw [alphaRecLower_pos_eq hk]
    have hs : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg ℓ
    have hsq : (ℓ : ℝ) + 64 ≤ (Real.sqrt ℓ + 8) ^ 2 := by
      have hsq_eq : Real.sqrt ℓ ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg ℓ)
      nlinarith
    exact div_le_div₀ (by norm_num) optimalStabilityConst_lt_five_r.le (by positivity) hsq
  have hL_ratio : L / (1 - L) ≤ 5 / ((ℓ : ℝ) + 59) := by
    have h1L_lb : ((ℓ : ℝ) + 59) / ((ℓ : ℝ) + 64) ≤ 1 - L := by
      have h1 : 1 - 5 / ((ℓ : ℝ) + 64) = ((ℓ : ℝ) + 59) / ((ℓ : ℝ) + 64) := by field_simp; ring
      linarith
    have hdiv1 : L / (1 - L) ≤ (5 / ((ℓ : ℝ) + 64)) / (((ℓ : ℝ) + 59) / ((ℓ : ℝ) + 64)) :=
      div_le_div₀ (by positivity) hL_ub (by positivity) h1L_lb
    have hdiv2 :
        (5 / ((ℓ : ℝ) + 64)) / (((ℓ : ℝ) + 59) / ((ℓ : ℝ) + 64)) = 5 / ((ℓ : ℝ) + 59) := by
      field_simp
    linarith
  have hexp_le0 : 1 / (ℓ : ℝ) + (-1 + (ℓ - 1 : ℝ) * L / (1 - L)) ≤ 0 := by
    have hmul : (ℓ - 1 : ℝ) * L / (1 - L) ≤ (ℓ - 1 : ℝ) * (5 / ((ℓ : ℝ) + 59)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hL_ratio
        (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ ℓ by omega)))
    have hpoly_le : 1 / (ℓ : ℝ) + (-1 + (ℓ - 1 : ℝ) * (5 / ((ℓ : ℝ) + 59))) ≤ 0 := by
      have hℓ_lo : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
      have hℓ_hi : (ℓ : ℝ) ≤ 13 := by exact_mod_cast (show ℓ ≤ 13 by omega)
      have hdiff :
          1 / (ℓ : ℝ) + (-1 + (ℓ - 1 : ℝ) * (5 / ((ℓ : ℝ) + 59))) =
            (4 * (ℓ : ℝ) ^ 2 - 63 * (ℓ : ℝ) + 59) / ((ℓ : ℝ) * ((ℓ : ℝ) + 59)) := by
        field_simp [hℓ_pos.ne']; ring
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith
  have hexp_le1 : Real.exp (1 / (ℓ : ℝ) + (-1 + (ℓ - 1 : ℝ) * L / (1 - L))) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexp_le0
  have h1_le : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
  linarith

private lemma lower_step_case_two_tail {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hfull : ¬ (ℓ = k ∧ k < 14)) (h_al : 1 < alphaRecLower (k - ℓ) * ℓ) :
    Real.exp (1 / ℓ) *
        Real.exp (-1 + (ℓ - 1 : ℝ) * alphaRecLower k / (1 - alphaRecLower k)) ≤
      alphaRecLower (k - ℓ) * ℓ := by
  set L := alphaRecLower k
  set a := alphaRecLower (k - ℓ)
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt (k : ℝ) := ⟨Real.sqrt (k : ℝ), rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = Real.sqrt ((k - ℓ : ℕ) : ℝ) :=
    ⟨Real.sqrt ((k - ℓ : ℕ) : ℝ), rfl⟩
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; exact Real.sqrt_nonneg _
  have hs_pos : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = k := by rw [hs_def]; exact Real.sq_sqrt (Nat.cast_nonneg k)
  have hr_sq : r ^ 2 = ((k - ℓ : ℕ) : ℝ) := by
    rw [hr_def]; exact Real.sq_sqrt (Nat.cast_nonneg (k - ℓ))
  have hcast_sub : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓk
  have hsr : s ^ 2 = r ^ 2 + ℓ := by linarith
  have ha_ge : optimalStabilityConst / (r + 8) ^ 2 ≤ a := by
    rcases eq_or_ne (k - ℓ) 0 with h0 | hpos
    · have hk14 : 14 ≤ k := by omega
      have ha1 : a = 1 := by simp [a, alphaRecLower, h0]
      have hr0 : r = 0 := by rw [hr_def, h0]; simp
      rw [ha1, hr0]; norm_num; linarith [optimalStabilityConst_lt_five_r]
    · dsimp [a]; rw [alphaRecLower_pos_eq (Nat.pos_of_ne_zero hpos), ← hr_def]
  have hR_lt : (r + 8) ^ 2 < optimalStabilityConst * ℓ := by
    rcases eq_or_ne (k - ℓ) 0 with h0 | hpos
    · have hk14 : 14 ≤ k := by omega
      have hr0 : r = 0 := by rw [hr_def, h0]; simp
      rw [hr0]
      have hℓ_ge : (14 : ℝ) ≤ ℓ := by exact_mod_cast (show 14 ≤ ℓ by omega)
      nlinarith [optimalStabilityConst_gt]
    · have ha_eq : a = optimalStabilityConst / (r + 8) ^ 2 := by
        dsimp [a]; rw [alphaRecLower_pos_eq (Nat.pos_of_ne_zero hpos), ← hr_def]
      rw [ha_eq] at h_al
      have h_al' : 1 < optimalStabilityConst * ℓ / (r + 8) ^ 2 := by
        rw [← div_mul_eq_mul_div]; exact h_al
      exact (one_lt_div (by positivity : 0 < (r + 8) ^ 2)).mp h_al'
  have hℓ_ge13 : 13 ≤ ℓ := by
    have h64 : (64 : ℝ) ≤ (r + 8) ^ 2 := by nlinarith
    have h5ℓ : (64 : ℝ) < 5 * ℓ := by nlinarith [optimalStabilityConst_lt_five_r]
    have h5ℓ_nat : 64 < 5 * ℓ := by exact_mod_cast h5ℓ
    omega
  have hexp_inv_ell : Real.exp (1 / (ℓ : ℝ)) ≤ 1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2 := by
    simpa [one_div_pow] using exp_le_one_add_add_sq (z := 1 / (ℓ : ℝ)) (by positivity)
      (by rw [div_le_one hℓ_pos]; exact_mod_cast (show 1 ≤ ℓ by omega))
  let D : ℝ := s ^ 2 + 16 * s + 59
  have hD_pos : 0 < D := by positivity
  have hL_ratio : (ℓ - 1 : ℝ) * L / (1 - L) ≤ ℓ * optimalStabilityConst / D := by
    dsimp [L]
    rw [alphaRecLower_pos_eq hk, ← hs_def]
    have h1L_lb : D / (s + 8) ^ 2 ≤ 1 - optimalStabilityConst / (s + 8) ^ 2 := by
      have h5 : optimalStabilityConst < 5 := optimalStabilityConst_lt_five_r
      have hsub : 1 - optimalStabilityConst / (s + 8) ^ 2 =
          ((s + 8) ^ 2 - optimalStabilityConst) / (s + 8) ^ 2 := by field_simp
      rw [hsub]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp [D]
      nlinarith
    have hdiv1 :
        (optimalStabilityConst / (s + 8) ^ 2) / (1 - optimalStabilityConst / (s + 8) ^ 2) ≤
          (optimalStabilityConst / (s + 8) ^ 2) / (D / (s + 8) ^ 2) :=
      div_le_div₀ (div_nonneg optimalStabilityConst_pos_r.le (by positivity)) le_rfl
        (div_pos hD_pos (by positivity)) h1L_lb
    have hdiv2 : (optimalStabilityConst / (s + 8) ^ 2) / (D / (s + 8) ^ 2) =
        optimalStabilityConst / D := by field_simp
    have hmul : (ℓ - 1 : ℝ) * (optimalStabilityConst / D) ≤ ℓ * (optimalStabilityConst / D) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg optimalStabilityConst_pos_r.le hD_pos.le)
    have hℓ1_nonneg : 0 ≤ (ℓ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
      linarith
    calc
      (ℓ - 1 : ℝ) * (optimalStabilityConst / (s + 8) ^ 2) /
          (1 - optimalStabilityConst / (s + 8) ^ 2)
          = (ℓ - 1 : ℝ) * ((optimalStabilityConst / (s + 8) ^ 2) /
              (1 - optimalStabilityConst / (s + 8) ^ 2)) := by ring
      _ ≤ (ℓ - 1 : ℝ) * (optimalStabilityConst / D) :=
            mul_le_mul_of_nonneg_left (hdiv1.trans hdiv2.le) hℓ1_nonneg
      _ ≤ ℓ * optimalStabilityConst / D := by simpa [mul_div_assoc] using hmul
  let y : ℝ := ℓ * optimalStabilityConst / D - uStar
  have hexp_second : Real.exp (-1 + (ℓ - 1 : ℝ) * L / (1 - L)) ≤ uStar ^ 2 * Real.exp y := by
    have harg : -1 + (ℓ - 1 : ℝ) * L / (1 - L) ≤ (uStar - 1) + y := by dsimp [y]; linarith
    have hmono := Real.exp_le_exp.mpr harg
    rw [Real.exp_add, Real.exp_add, exp_uStar_sub_one] at hmono
    rw [Real.exp_add]
    exact hmono
  have ha_ell_ge : uStar ^ 2 * (ℓ / ((uStar - 1) * (r + 8) ^ 2)) ≤ a * ℓ := by
    have hmul := mul_le_mul_of_nonneg_right ha_ge hℓ_pos.le
    have heq : optimalStabilityConst / (r + 8) ^ 2 * ℓ =
        uStar ^ 2 * (ℓ / ((uStar - 1) * (r + 8) ^ 2)) := by
      rw [optimalStabilityConst_def]
      field_simp [uStar_sub_one_pos_r.ne', (by positivity : (r + 8) ^ 2 ≠ 0)]
    linarith
  have htarget :
      (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) * Real.exp y ≤ ℓ / ((uStar - 1) * (r + 8) ^ 2) := by
    rcases le_or_gt y 0 with hy_le | hy_gt
    · set x := -y
      have hx_nn : 0 ≤ x := neg_nonneg.mpr hy_le
      have hexp_x : Real.exp y ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) := by
        rw [show y = -x by ring]
        exact exp_neg_le_inv_poly4 hx_nn
      exact inv_mul_cancel_bound (by positivity) (by positivity) hexp_x
        (poly4_ineq_neg_y hr_nonneg hs_pos hsr hR_lt hy_le)
    · obtain ⟨hq5_pos, hpoly5⟩ := poly5_ineq_pos_y hr_nonneg hs_pos hsr hy_gt
      have hexp_y :
          Real.exp y ≤ 1 / (1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120) := by
        have h5 := poly5_le_exp_neg hy_gt.le
        rw [Real.exp_neg] at h5
        simpa [one_div] using inv_anti₀ hq5_pos h5
      exact inv_mul_cancel_bound (by positivity) hq5_pos hexp_y hpoly5
  calc
    Real.exp (1 / ℓ) * Real.exp (-1 + (ℓ - 1 : ℝ) * L / (1 - L))
        ≤ (1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) * (uStar ^ 2 * Real.exp y) :=
          mul_le_mul hexp_inv_ell hexp_second (Real.exp_pos _).le (by positivity)
    _ = uStar ^ 2 * ((1 + 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2) * Real.exp y) := by ring
    _ ≤ uStar ^ 2 * (ℓ / ((uStar - 1) * (r + 8) ^ 2)) :=
          mul_le_mul_of_nonneg_left htarget (sq_nonneg uStar)
    _ ≤ a * ℓ := ha_ell_ge

private lemma lower_step_case_two {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (h_al : 1 < alphaRecLower (k - ℓ) * ℓ) :
    alphaRecLower k ≤
      1 - ((ℓ - 1 : ℝ) / ℓ) * (alphaRecLower (k - ℓ) * ℓ) ^ ((-1 : ℝ) / (ℓ - 1)) := by
  refine exp_step_reduction (alphaRecLower_pos k) (alphaRecLower_lt_one hk) hℓ2 ?_
  by_cases hfull : ℓ = k ∧ k < 14
  · obtain ⟨rfl, hk14⟩ := hfull
    exact lower_step_case_two_full hℓ2 hk14
  · exact lower_step_case_two_tail hk hℓ2 hℓk hfull h_al

/-- Analytical lower bound $\alpha_{\mathrm{recLower}}(k) \le \alpha_{\mathrm{rec}}(k)$ for all
$k \in \mathbb{N}$. -/
theorem alphaRecLower_le_alphaRec (k : ℕ) : alphaRecLower k ≤ alphaRec k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [alphaRecLower]
    | succ m =>
      have hk : 1 ≤ m + 1 := Nat.succ_pos m
      rw [alphaRec_succ]
      refine le_csInf ?_ ?_
      · exact ⟨1, 1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · rintro x ⟨ℓ, hℓ, t, ht, rfl⟩
        obtain ⟨hℓ1, hℓk⟩ := Finset.mem_Icc.mp hℓ
        have hIH := ih (m + 1 - ℓ) (by omega)
        set a := alphaRecLower (m + 1 - ℓ)
        have hterm : 1 - t + a * t ^ ℓ ≤ 1 - t + alphaRec (m + 1 - ℓ) * t ^ ℓ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hIH (pow_nonneg ht.1 ℓ)) (1 - t)
        refine le_trans ?_ hterm
        by_cases hcase1 : ℓ = 1 ∨ a * ℓ ≤ 1
        · have ha_le : alphaRecLower (m + 1) ≤ a := alphaRecLower_antitone (by omega)
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have ha_nonneg : 0 ≤ a := (alphaRecLower_pos _).le
          have ha_le1 : a ≤ 1 := by
            rcases eq_or_ne (m + 1 - ℓ) 0 with h0 | hpos
            · simp [a, alphaRecLower, h0]
            · exact (alphaRecLower_lt_one (Nat.pos_of_ne_zero hpos)).le
          rcases hcase1 with rfl | hal_le1
          · exact ha_le.trans (by nlinarith)
          · have hpow : 1 - t ^ ℓ ≤ ℓ * (1 - t) := one_sub_pow_le_mul_one_sub ht.1 ht.2 ℓ
            have hmul : a * (1 - t ^ ℓ) ≤ a * (ℓ * (1 - t)) :=
              mul_le_mul_of_nonneg_left hpow ha_nonneg
            exact ha_le.trans (by nlinarith)
        · push Not at hcase1
          obtain ⟨hℓ_ne1, hal_gt1⟩ := hcase1
          have hℓ2 : 2 ≤ ℓ := by omega
          exact (lower_step_case_two hk hℓ2 hℓk hal_gt1).trans
            (young_step_lower (alphaRecLower_pos _) ht.1 hℓ2)

/-- Witness showing that the Section 3 proof-sketch bound $k \cdot \alpha_{\mathrm{rec}}(k) \le
4.9108$ does not hold for all $k \ge 1$ (specifically at $k = 10^{14}$). -/
theorem not_forall_nat_mul_alphaRec_le :
    ¬ ∀ k : ℕ, 1 ≤ k → (k : ℝ) * alphaRec k ≤ 49108 / 10000 := by
  intro h
  have h14 := h (10 ^ 14) (by norm_num)
  rw [show ((10 ^ 14 : ℕ) : ℝ) = (10 ^ 14 : ℝ) by norm_num] at h14
  have hlow := alphaRecLower_le_alphaRec (10 ^ 14)
  have hsqrt : Real.sqrt ((10 ^ 14 : ℕ) : ℝ) = 10 ^ 7 := by
    rw [show ((10 ^ 14 : ℕ) : ℝ) = (10 ^ 7 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlow_eq : alphaRecLower (10 ^ 14) = optimalStabilityConst / (10 ^ 7 + 8 : ℝ) ^ 2 := by
    rw [alphaRecLower_pos_eq (by norm_num), hsqrt]
  have hnum :
      (49108 / 10000 : ℝ) < (10 ^ 14 : ℝ) * (optimalStabilityConst / (10 ^ 7 + 8 : ℝ) ^ 2) := by
    have hc_lb : (351286 / 100000 : ℝ) ^ 2 / (351286 / 100000 - 1) ≤ optimalStabilityConst :=
      sq_div_sub_one_mono_r (by norm_num) uStar_lower_r
    have hq : (49108 / 10000 : ℝ) <
        (10 ^ 14 : ℝ) * (((351286 / 100000 : ℝ) ^ 2 / (351286 / 100000 - 1)) /
          (10 ^ 7 + 8 : ℝ) ^ 2) := by norm_num
    have hmul_le :
        (10 ^ 14 : ℝ) * (((351286 / 100000 : ℝ) ^ 2 / (351286 / 100000 - 1)) /
          (10 ^ 7 + 8 : ℝ) ^ 2) ≤
          (10 ^ 14 : ℝ) * (optimalStabilityConst / (10 ^ 7 + 8 : ℝ) ^ 2) := by gcongr
    linarith
  have hmul_low :
      (10 ^ 14 : ℝ) * alphaRecLower (10 ^ 14) ≤ (10 ^ 14 : ℝ) * alphaRec (10 ^ 14) :=
    mul_le_mul_of_nonneg_left hlow (by norm_num)
  rw [hlow_eq] at hmul_low
  linarith

/-- Witness showing that the coarser bound $k \cdot \alpha_{\mathrm{rec}}(k) \le 4.91$ does not
hold for all $k \ge 1$. -/
theorem not_forall_nat_mul_alphaRec_le_491 :
    ¬ ∀ k : ℕ, 1 ≤ k → (k : ℝ) * alphaRec k ≤ 491 / 100 :=
  fun h ↦ not_forall_nat_mul_alphaRec_le fun k hk ↦ (h k hk).trans (by norm_num)

/-- Exact supremum $\sup_{k \ge 1} k \cdot \alpha_{\mathrm{rec}}(k) = c^*$. -/
theorem iSup_pnat_mul_alphaRec_eq :
    (⨆ k : ℕ+, (k : ℝ) * alphaRec k) = optimalStabilityConst := by
  refine le_antisymm (ciSup_le fun k ↦ nat_mul_alphaRec_le k k.pos) ?_
  by_contra! hlt
  set S : ℝ := ⨆ k : ℕ+, (k : ℝ) * alphaRec k
  have hdiff_pos : 0 < optimalStabilityConst - S := sub_pos.mpr hlt
  have hratio_nn : 0 ≤ 24 * optimalStabilityConst / (optimalStabilityConst - S) :=
    div_nonneg (mul_nonneg (by norm_num) optimalStabilityConst_pos_r.le) hdiff_pos.le
  obtain ⟨N, hN⟩ := exists_nat_gt ((24 * optimalStabilityConst / (optimalStabilityConst - S)) ^ 2)
  let M : ℕ := max N 64
  have hM_pos : (0 : ℝ) < M := by positivity
  have hsqrt_ge8 : 8 ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast le_max_right N 64)
  have hsqrt_gt : 24 * optimalStabilityConst / (optimalStabilityConst - S) < Real.sqrt M := by
    rw [← Real.sqrt_sq hratio_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 64))
  have hsqrt_pos : 0 < Real.sqrt M := by linarith
  have hM_low :
      optimalStabilityConst - (M : ℝ) * alphaRecLower M < optimalStabilityConst - S := by
    rw [alphaRecLower_pos_eq (by omega)]
    have hsq : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
    have hsub_sq : (Real.sqrt M + 8) ^ 2 - (M : ℝ) = 16 * Real.sqrt M + 64 := by
      linear_combination hsq
    have hdiff_eq :
        optimalStabilityConst - (M : ℝ) * (optimalStabilityConst / (Real.sqrt M + 8) ^ 2) =
          optimalStabilityConst * (16 * Real.sqrt M + 64) / (Real.sqrt M + 8) ^ 2 := by
      have hne : Real.sqrt M + 8 ≠ 0 := by positivity
      field_simp [hne]
      linear_combination optimalStabilityConst * hsub_sq
    rw [hdiff_eq]
    have hbound1 :
        optimalStabilityConst * (16 * Real.sqrt M + 64) / (Real.sqrt M + 8) ^ 2 ≤
          optimalStabilityConst * (24 * Real.sqrt M) / M :=
      div_le_div₀ (mul_nonneg optimalStabilityConst_pos_r.le (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith) optimalStabilityConst_pos_r.le)
        hM_pos (by nlinarith)
    have hbound2 :
        optimalStabilityConst * (24 * Real.sqrt M) / M =
          24 * optimalStabilityConst / Real.sqrt M := by
      have hsq' : Real.sqrt M * Real.sqrt M = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      calc
        optimalStabilityConst * (24 * Real.sqrt M) / (M : ℝ)
            = optimalStabilityConst * (24 * Real.sqrt M) / (Real.sqrt M * Real.sqrt M) := by
              rw [hsq']
        _ = 24 * optimalStabilityConst / Real.sqrt M := by field_simp [hsqrt_pos.ne']
    have hbound3 : 24 * optimalStabilityConst / Real.sqrt M < optimalStabilityConst - S := by
      rw [div_lt_iff₀ hsqrt_pos]
      have hmul := (div_lt_iff₀ hdiff_pos).mp hsqrt_gt
      linarith
    linarith
  have hS_lt_low : S < (M : ℝ) * alphaRecLower M := by linarith
  have hlow_le_rec : (M : ℝ) * alphaRecLower M ≤ (M : ℝ) * alphaRec M :=
    mul_le_mul_of_nonneg_left (alphaRecLower_le_alphaRec M) hM_pos.le
  have hbdd : BddAbove (Set.range fun k : ℕ+ ↦ (k : ℝ) * alphaRec k) :=
    ⟨optimalStabilityConst, Set.forall_mem_range.mpr fun k ↦ nat_mul_alphaRec_le k k.pos⟩
  have hrec_le_S : (M : ℝ) * alphaRec M ≤ S := le_ciSup hbdd ⟨M, by omega⟩
  linarith

end LowerBoundAndCounterexample

end Papers.arxiv_2606_14666
