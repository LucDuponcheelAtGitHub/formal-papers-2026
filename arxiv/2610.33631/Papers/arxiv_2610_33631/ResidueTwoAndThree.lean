module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kumar Jha, R. Thangadurai, "On
   Lehmer's Problem", arXiv:2610.33631, https://arxiv.org/abs/2610.33631. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Height.CongruenceMahler
public import Papers.arxiv_2610_33631.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Single-Residue Mahler-Measure Bounds for $r = 2$ and $r = 3$

This module formalizes Sections 4 and 5 of Piyush Kumar Jha and R. Thangadurai, "On Lehmer's
Problem" (`arXiv:2610.33631v1`), establishing explicit Mahler-measure lower bounds for monic
reciprocal polynomials whose interior coefficients lie in the residue classes $2 \pmod m$ or
$3 \pmod m$, proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_33631.resultant_X_pow_mul_sub_one_ge_of_mod_eq_two`:
  Lemma 4.1, $|\mathrm{Res}(P, X^{j d} - 1)| \ge m^{d - 1}$ for every
  $j \ge 1$ when $a_k \equiv 2 \pmod m$ ($1 \le k \le d - 1$) and $P$ has no cyclotomic factors.
* `Papers.arxiv_2610_33631.log_mahlerMeasure_ge_of_mod_eq_two`:
  Theorem 4.1, Fejér-weighted logarithmic Mahler-measure lower bound
  parameterized by $J \ge 1$ for $r = 2$.
* `Papers.arxiv_2610_33631.mahlerMeasure_ge_exp_of_mod_eq_two`,
  `Papers.arxiv_2610_33631.exp_bound_mod_eq_two_gt`,
  `Papers.arxiv_2610_33631.mahlerMeasure_gt_decimal_of_mod_eq_two`:
  Corollary 4.1 and Theorem 1.2 ($r = 2$), giving the uniform bound at
  $J = 17$ and its strict 10-decimal lower bound $1.0248275855$.
* `Papers.arxiv_2610_33631.mahlerMeasure_ge_div_four_rpow_of_mod_eq_two`,
  `Papers.arxiv_2610_33631.mahlerMeasure_ge_div_four_two_thirds_of_mod_eq_two`:
  Corollary 4.2, giving
  $M(P) \ge (m / 4)^{d / (d + 1)} \ge (m / 4)^{2 / 3}$ for $m \ge 5$.
* `Papers.arxiv_2610_33631.auxPoly3A`, `Papers.arxiv_2610_33631.auxPoly3B`,
  `Papers.arxiv_2610_33631.circleSupNorm_auxPoly3A_mul_auxPoly3B_le`,
  `Papers.arxiv_2610_33631.resultant_auxPoly3B_ne_zero`:
  Lemma 5.1 and Claim 1 of Theorem 5.1, establishing
  $\|A_d B_d\|_{\mathbb{T}} \le 25 / 2$ and $\mathrm{Res}(P, B_d) \ne 0$.
* `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_five_eq_three`,
  `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_five_eq_three_deg_ge_six`:
  Theorem 5.1, proving $M(P) \ge 2^{3 / 7}$ for $r = 3, m = 5$ and
  $M(P) \ge 2^{d / (2 d + 2)}$ for $d \ge 6$.
* `Papers.arxiv_2610_33631.mahlerMeasure_ge_min_of_mod_eq_three`,
  `Papers.arxiv_2610_33631.mahlerMeasure_ge_of_mod_ge_seven_eq_three`:
  Theorem 5.2, proving
  $M(P) \ge \min\{2, (m / 6)^{d / (d + 1)}\} \ge \min\{2, (m / 6)^{2 / 3}\}$ for $r = 3, m \ge 7$.

## Source correspondence

* `Piyush-Thanga-corrected.tex`, Theorem 1.2 (lines 183–200, rows 1 and 3–6), Section 4
  (Lemma 4.1, Theorem 4.1, Corollary 4.1, Corollary 4.2; lines 976–1153), and Section 5
  (Lemma 5.1, Theorem 5.1, Theorem 5.2; lines 1155–1315).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_33631

open Polynomial

/-! ### Shared Resultant and Congruence Helpers -/

private lemma exists_C_mul_of_forall_dvd_coeff {P : ℤ[X]} {m : ℤ}
    (h : ∀ k : ℕ, m ∣ P.coeff k) : ∃ S : ℤ[X], P = C m * S := by
  refine ⟨∑ k ∈ P.support, monomial k (P.coeff k / m), ?_⟩
  ext k; rw [coeff_C_mul, finsetSum_coeff]; simp_rw [coeff_monomial_apply]; rw [Finset.sum_ite_eq']
  by_cases hk : k ∈ P.support
  · simp only [hk, ↓reduceIte]; exact (Int.mul_ediv_cancel' (h k)).symm
  · simp [hk, notMem_support_iff.mp hk]

private lemma int_le_abs_of_dvd_ne_zero {a b : ℤ} (hdvd : a ∣ b) (hne : b ≠ 0) : a ≤ |b| := by
  have habs : a.natAbs ≤ b.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
  exact Int.le_natAbs.trans (Int.natCast_natAbs b ▸ Int.ofNat_le.mpr habs)

private lemma norm_resultant_map_int_eq_abs (P G : ℤ[X]) :
    ‖(P.map (Int.castRingHom ℂ)).resultant (G.map (Int.castRingHom ℂ))‖ =
      |(P.resultant G : ℝ)| := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hP_deg : (P.map φ).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int φ) P
  have hG_deg : (G.map φ).natDegree = G.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int φ) G
  rw [resultant_map_of_natDegree_eq φ hP_deg hG_deg, Int.coe_castRingHom, Complex.norm_intCast]

private lemma dvd_of_monic_irreducible_resultant_eq_zero {P G : ℤ[X]} (hP : P.Monic)
    (hirr : Irreducible P) (hres : P.resultant G = 0) : P ∣ G := by
  rcases eq_or_ne G 0 with rfl | hG0
  · exact dvd_zero P
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hP_deg : (P.map φ).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int φ) P
  have hG_deg : (G.map φ).natDegree = G.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int φ) G
  have hres_rat : (P.map φ).resultant (G.map φ) = 0 := by
    rw [resultant_map_of_natDegree_eq φ hP_deg hG_deg, hres, map_zero]
  have hnot_cop : ¬ IsCoprime (P.map φ) (G.map φ) :=
    ((Polynomial.resultant_eq_zero_iff.mp hres_rat)).2
  have hirr_rat : Irreducible (P.map φ) := (monic_irreducible_int_iff_irreducible_rat hP).mp hirr
  have hdvd_rat : P.map φ ∣ G.map φ :=
    not_not.mp fun hndvd ↦ hnot_cop (hirr_rat.coprime_iff_not_dvd.mpr hndvd)
  exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P G hP.isPrimitive).mpr hdvd_rat

private lemma natDegree_X_pow_sub_one_int (k : ℕ) : (X ^ k - 1 : ℤ[X]).natDegree = k := by
  rw [← C_1 (R := ℤ)]; exact natDegree_X_pow_sub_C (a := (1 : ℤ))

private lemma natDegree_X_pow_add_one_int (k : ℕ) : (X ^ k + 1 : ℤ[X]).natDegree = k := by
  rw [← sub_neg_eq_add, ← C_1 (R := ℤ), ← C_neg]; exact natDegree_X_pow_sub_C (a := (-1 : ℤ))

private lemma mod_two_eq_X_add_one_mul_geomSeriesPoly_add {m d : ℕ} (hd : 1 ≤ d) {P : ℤ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = d) (hc0 : P.coeff 0 = 1)
    (hcong : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → P.coeff k ≡ 2 [ZMOD (m : ℤ)]) :
    ∃ B : ℤ[X], P = (X + 1) * geomSeriesPoly d + C (m : ℤ) * B := by
  have hdvd : ∀ k : ℕ, (m : ℤ) ∣ (P - (X + 1) * geomSeriesPoly d).coeff k := fun k ↦ by
    have hG_coeff : ((X + 1 : ℤ[X]) * geomSeriesPoly d).coeff k =
        (if 1 ≤ k ∧ k - 1 < d then 1 else 0) + (if k < d then 1 else 0) := by
      rw [add_mul, one_mul, coeff_add, coeff_geomSeriesPoly]
      rcases k with _ | k'
      · simp
      · simp [coeff_X_mul, coeff_geomSeriesPoly]
    rw [coeff_sub, hG_coeff]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [hc0]; split_ifs <;> first | omega | norm_num
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · split_ifs
      all_goals try omega
      rw [show (1 : ℤ) + 1 = 2 by norm_num]
      exact (hcong k (by omega) (by omega)).symm.dvd
    · rw [← hdeg, hmon.coeff_natDegree]
      split_ifs <;> first | omega | simp
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]
      split_ifs <;> first | omega | simp
  obtain ⟨B, hB⟩ := exists_C_mul_of_forall_dvd_coeff hdvd
  exact ⟨B, by linear_combination hB⟩

/-! ### Section 4: Proof of Theorem 1.2 for $r = 2$ -/

/-- **Lemma 4.1**: if $d \ge 2$, $j \ge 1$, and
$P(X) = X^d + a_{d-1} X^{d-1} + \dots + a_1 X + 1 \in \mathbb{Z}[X]$ satisfies
$a_k \equiv 2 \pmod m$ for $1 \le k \le d - 1$ and has no cyclotomic factors, then
$|\mathrm{Res}(P, X^{j d} - 1)| \ge m^{d - 1}$. -/
theorem resultant_X_pow_mul_sub_one_ge_of_mod_eq_two {m d j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j)
    {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = d) (hc0 : P.coeff 0 = 1)
    (hcong : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → P.coeff k ≡ 2 [ZMOD (m : ℤ)])
    (hnocyc : HasNoCyclotomicFactors P) :
    (m : ℤ) ^ (d - 1) ≤ |P.resultant (X ^ (j * d) - 1)| := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  obtain ⟨B, hB⟩ := mod_two_eq_X_add_one_mul_geomSeriesPoly_add hd1 hmon hdeg hc0 hcong
  let G : ℤ[X] := geomSeriesPoly d
  have hG_mon : G.Monic := monic_geomSeriesPoly hd1
  have hG_deg : G.natDegree = d - 1 := natDegree_geomSeriesPoly d
  have hdvd_GP : (m : ℤ) ^ (d - 1) ∣ G.resultant P := by
    rw [← hG_deg]
    exact pow_dvd_resultant_of_sub_eq_mul hG_mon (m : ℤ) hB
  let Sj : ℤ[X] := expand ℤ d (geomSeriesPoly j)
  let Rj : ℤ[X] := (X - 1) * Sj
  have hfac : G * Rj = (X ^ (j * d) - 1 : ℤ[X]) := by
    have hSj_eq : Sj = ∑ r ∈ Finset.range j, (X ^ d : ℤ[X]) ^ r := by
      simp [Sj, geomSeriesPoly_def, map_sum, expand_X]
    calc
      G * ((X - 1 : ℤ[X]) * Sj) = (G * (X - 1)) * Sj := by ring
      _ = (X ^ d - 1 : ℤ[X]) * Sj := by rw [geomSeriesPoly_mul_X_sub_one]
      _ = (X ^ d : ℤ[X]) ^ j - 1 := by rw [hSj_eq]; exact mul_geom_sum (X ^ d : ℤ[X]) j
      _ = X ^ (j * d) - 1 := by rw [← pow_mul, mul_comm d j]
  have hSj_mon : Sj.Monic := (monic_geomSeriesPoly hj).expand (by omega : 0 < d)
  have hSj_deg : Sj.natDegree = (j - 1) * d := by
    simp [Sj, natDegree_expand, natDegree_geomSeriesPoly, mul_comm]
  have hX1_mon : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_pow_sub_one_int 1
  have hRj_deg : Rj.natDegree = 1 + (j - 1) * d := by
    dsimp [Rj]; rw [hX1_mon.natDegree_mul hSj_mon, hX1_deg, hSj_deg]
  have hXjd_deg : (X ^ (j * d) - 1 : ℤ[X]).natDegree = G.natDegree + Rj.natDegree := by
    rw [natDegree_X_pow_sub_one_int, hG_deg, hRj_deg]
    have hmul : (j - 1) * d + d = j * d := by
      calc (j - 1) * d + d = (j - 1 + 1) * d := by ring
        _ = j * d := by rw [Nat.sub_add_cancel hj]
    omega
  have hmul_left : (X ^ (j * d) - 1 : ℤ[X]).resultant P = G.resultant P * Rj.resultant P := by
    have hr := resultant_mul_left G Rj P P.natDegree le_rfl
    rw [hfac, ← hXjd_deg] at hr; exact hr
  have hdvd_res : G.resultant P ∣ P.resultant (X ^ (j * d) - 1) := by
    rw [resultant_comm P (X ^ (j * d) - 1) P.natDegree (X ^ (j * d) - 1 : ℤ[X]).natDegree,
      hmul_left]
    exact ⟨(-1 : ℤ) ^ (P.natDegree * (X ^ (j * d) - 1 : ℤ[X]).natDegree) * Rj.resultant P,
      by ring⟩
  have hjd_pos : 0 < j * d := Nat.mul_pos hj (by omega)
  have hne : P.resultant (X ^ (j * d) - 1) ≠ 0 :=
    resultant_X_pow_sub_one_ne_zero hmon (hasNoCyclotomicFactors_iff.mp hnocyc) hjd_pos
  exact int_le_abs_of_dvd_ne_zero (hdvd_GP.trans hdvd_res) hne

private lemma two_mul_sum_Icc_sub_eq (J : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 J, (J + 1 - j) = J * (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : ∑ j ∈ Finset.Icc 1 (J + 1), (J + 1 + 1 - j) =
        (∑ j ∈ Finset.Icc 1 J, (J + 1 - j)) + (J + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1)]
      have hcongr : ∑ j ∈ Finset.Icc 1 J, (J + 1 + 1 - j) =
          ∑ j ∈ Finset.Icc 1 J, ((J + 1 - j) + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      omega
    rw [hsplit, mul_add, ih]; ring

private lemma two_mul_sum_Icc_id_eq (n : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]; ring

private lemma six_mul_sum_Icc_mul_sub_eq (J : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j) = J * (J + 1) * (J + 2) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : ∑ j ∈ Finset.Icc 1 (J + 1), j * (J + 1 + 1 - j) =
        (∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j)) + ∑ j ∈ Finset.Icc 1 (J + 1), j := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1),
        show J + 1 + 1 - (J + 1) = 1 by omega, mul_one]
      have hcongr : ∑ j ∈ Finset.Icc 1 J, j * (J + 1 + 1 - j) =
          (∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j)) + ∑ j ∈ Finset.Icc 1 J, j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [show J + 1 + 1 - j = (J + 1 - j) + 1 by omega, mul_add, mul_one]
      omega
    have h3 : 6 * ∑ j ∈ Finset.Icc 1 (J + 1), j = 3 * ((J + 1) * (J + 2)) := by
      linarith [two_mul_sum_Icc_id_eq (J + 1)]
    rw [hsplit, mul_add, ih, h3]; ring

private lemma sum_fejer_weights_eq (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1 - (j : ℝ) / ((J : ℝ) + 1)) = (J : ℝ) / 2 := by
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hcongr : ∑ j ∈ Finset.Icc 1 J, (1 - (j : ℝ) / ((J : ℝ) + 1)) =
      (∑ j ∈ Finset.Icc 1 J, ((J + 1 - j : ℕ) : ℝ)) / ((J : ℝ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    field_simp [hJ1.ne']
  have hsum : (2 : ℝ) * ∑ j ∈ Finset.Icc 1 J, ((J + 1 - j : ℕ) : ℝ) =
      (J : ℝ) * ((J : ℝ) + 1) := by
    exact_mod_cast two_mul_sum_Icc_sub_eq J
  rw [hcongr, div_eq_div_iff hJ1.ne' two_ne_zero]; linarith

private lemma sum_mul_fejer_weights_eq (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (j : ℝ) * (1 - (j : ℝ) / ((J : ℝ) + 1)) =
      (J : ℝ) * ((J : ℝ) + 2) / 6 := by
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hcongr : ∑ j ∈ Finset.Icc 1 J, (j : ℝ) * (1 - (j : ℝ) / ((J : ℝ) + 1)) =
      (∑ j ∈ Finset.Icc 1 J, ((j * (J + 1 - j) : ℕ) : ℝ)) / ((J : ℝ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    field_simp [hJ1.ne']
  have hsum : (6 : ℝ) * ∑ j ∈ Finset.Icc 1 J, ((j * (J + 1 - j) : ℕ) : ℝ) =
      (J : ℝ) * ((J : ℝ) + 1) * ((J : ℝ) + 2) := by
    exact_mod_cast six_mul_sum_Icc_mul_sub_eq J
  rw [hcongr, div_eq_div_iff hJ1.ne' (by norm_num)]; linarith

private lemma log_norm_pow_sub_one_decomp {α : ℂ} {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hnoroot : ∀ k : ℕ, 0 < k → α ^ k ≠ 1) :
    let z : ℂ := if ‖α‖ ≤ 1 then α ^ d else (α⁻¹) ^ d
    ‖z‖ ≤ 1 ∧ z ^ j ≠ 1 ∧
      Real.log ‖α ^ (j * d) - 1‖ =
        (j : ℝ) * (d : ℝ) * Real.log (max 1 ‖α‖) + Real.log ‖1 - z ^ j‖ := by
  intro z
  have hjd_pos : 0 < j * d := Nat.mul_pos hj hd
  have hdj_pos : 0 < d * j := Nat.mul_pos hd hj
  have hz_norm : ‖z‖ ≤ 1 := by
    dsimp [z]; split_ifs with hα
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg α) hα
    · push Not at hα; rw [norm_pow, norm_inv]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hα.le)
  have hzj_ne : z ^ j ≠ 1 := by
    dsimp [z]; split_ifs with hα
    · rw [← pow_mul]; exact hnoroot (d * j) hdj_pos
    · rw [← pow_mul, inv_pow]
      exact inv_ne_one.mpr (hnoroot (d * j) hdj_pos)
  refine ⟨hz_norm, hzj_ne, ?_⟩
  have hnorm_id : ‖α ^ (j * d) - 1‖ = max 1 ‖α‖ ^ (j * d) * ‖1 - z ^ j‖ := by
    rw [norm_sub_rev]
    dsimp [z]; split_ifs with hα
    · simp [hα, ← pow_mul, mul_comm d j]
    · push Not at hα
      have hpow0 : α ^ (j * d) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by linarith))
      rw [max_eq_right hα.le, ← pow_mul, mul_comm d j, inv_pow]
      have hid : (1 : ℂ) - α ^ (j * d) = -α ^ (j * d) * (1 - (α ^ (j * d))⁻¹) := by
        rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ hpow0]; ring
      rw [hid, norm_mul, norm_neg, norm_pow]
  have hmax_pos : 0 < max 1 ‖α‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖α‖)
  have h1z_pos : 0 < ‖1 - z ^ j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzj_ne.symm)
  rw [hnorm_id, Real.log_mul (pow_pos hmax_pos _).ne' h1z_pos.ne', Real.log_pow, Nat.cast_mul]

private lemma finset_sum_multiset_map_comm {α : Type*} (s : Multiset α) {ι : Type*}
    (t : Finset ι) (f : ι → α → ℝ) :
    ∑ i ∈ t, (s.map (f i)).sum = (s.map fun a ↦ ∑ i ∈ t, f i a).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp_rw [Multiset.map_cons, Multiset.sum_cons]; rw [Finset.sum_add_distrib, ih]

/-- **Theorem 4.1**: if $m \ge 2$, $d \ge 2$, $J \ge 1$, and
$P \in \mathbb{Z}[X]$ is a monic reciprocal polynomial of degree $d$ with $a_k \equiv 2 \pmod m$
($1 \le k \le d - 1$) and no cyclotomic factors, then
$\log M(P) \ge \frac{3}{J + 2}\left(\frac{d - 1}{d} \log m -
  \frac{\log(J / 2 + 1) + 1}{J}\right)$. -/
theorem log_mahlerMeasure_ge_of_mod_eq_two {m d J : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (hJ : 1 ≤ J)
    {P : ℤ[X]} (hmon : P.Monic) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hcong : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → P.coeff k ≡ 2 [ZMOD (m : ℤ)])
    (hnocyc : HasNoCyclotomicFactors P) :
    (3 / ((J : ℝ) + 2)) *
        ((((d : ℝ) - 1) / (d : ℝ)) * Real.log (m : ℝ) -
          (Real.log ((J : ℝ) / 2 + 1) + 1) / (J : ℝ)) ≤
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  let Pc : ℂ[X] := P.map φ
  have hPc_mon : Pc.Monic := hmon.map φ
  have hPc_deg : Pc.natDegree = d := (hmon.natDegree_map φ).trans hdeg
  have hcard : Multiset.card Pc.roots = d :=
    (IsAlgClosed.splits Pc).natDegree_eq_card_roots.symm.trans hPc_deg
  have hc0 : P.coeff 0 = 1 := hrec.coeff_zero_eq_one hmon
  have hd1 : 1 ≤ d := by omega
  have hmR_pos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_two (by exact_mod_cast hm)
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hJR_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hnoroot : ∀ α ∈ Pc.roots, ∀ k : ℕ, 0 < k → α ^ k ≠ 1 := fun α hα ↦
    (hasNoCyclotomicFactors_iff_no_rootOfUnity hmon).mp hnocyc α
      (by simpa [aroots_def, Pc] using hα)
  have hlogM_eq : Real.log Pc.mahlerMeasure =
      (Pc.roots.map fun α ↦ Real.log (max 1 ‖α‖)).sum := by
    have hm_prod : Pc.mahlerMeasure = (Pc.roots.map fun α ↦ max 1 ‖α‖).prod := by
      simp [Pc.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hPc_mon.leadingCoeff]
    have hne : ∀ x ∈ Pc.roots.map (fun α ↦ max 1 ‖α‖), x ≠ 0 := by
      intro x hx; rw [Multiset.mem_map] at hx; obtain ⟨α, _, rfl⟩ := hx
      exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖α‖)).ne'
    rw [hm_prod, Real.log_multiset_prod hne, Multiset.map_map]; rfl
  let zOf : ℂ → ℂ := fun α ↦ if ‖α‖ ≤ 1 then α ^ d else (α⁻¹) ^ d
  have hj_bound : ∀ j : ℕ, 1 ≤ j →
      ((d : ℝ) - 1) * Real.log (m : ℝ) ≤
        (j : ℝ) * (d : ℝ) * Real.log Pc.mahlerMeasure +
          (Pc.roots.map fun α ↦ Real.log ‖1 - (zOf α) ^ j‖).sum := fun j hj ↦ by
    have hres_int := resultant_X_pow_mul_sub_one_ge_of_mod_eq_two hd hj hmon hdeg hc0 hcong hnocyc
    have hres_real : (m : ℝ) ^ (d - 1) ≤ ‖Pc.resultant (X ^ (j * d) - 1)‖ := by
      have hcast : ((m : ℝ) ^ (d - 1)) ≤ |(P.resultant (X ^ (j * d) - 1) : ℝ)| := by
        exact_mod_cast hres_int
      have hmap_X : (X ^ (j * d) - 1 : ℤ[X]).map φ = (X ^ (j * d) - 1 : ℂ[X]) := by simp [φ]
      rwa [← norm_resultant_map_int_eq_abs P (X ^ (j * d) - 1), hmap_X] at hcast
    have hres_prod : Pc.resultant (X ^ (j * d) - 1) =
        (Pc.roots.map fun α ↦ α ^ (j * d) - 1).prod := by
      have hr := resultant_eq_prod_eval Pc (X ^ (j * d) - 1 : ℂ[X])
        (X ^ (j * d) - 1 : ℂ[X]).natDegree le_rfl (IsAlgClosed.splits Pc)
      rw [hPc_mon.leadingCoeff, one_pow, one_mul] at hr
      exact hr.trans (congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ by simp))
    have hlog_le := Real.log_le_log (pow_pos hmR_pos _) hres_real
    have hne_factors : ∀ x ∈ Pc.roots.map (fun α ↦ ‖α ^ (j * d) - 1‖), x ≠ 0 := by
      intro x hx; rw [Multiset.mem_map] at hx; obtain ⟨α, hα, rfl⟩ := hx
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hnoroot α hα (j * d) (Nat.mul_pos hj hd1)))
    rw [Real.log_pow, Nat.cast_sub hd1, Nat.cast_one, hres_prod, Multiset.norm_prod_map,
      Real.log_multiset_prod hne_factors, Multiset.map_map] at hlog_le
    have hsum_eq : (Pc.roots.map (Real.log ∘ fun α ↦ ‖α ^ (j * d) - 1‖)).sum =
        (j : ℝ) * (d : ℝ) * Real.log Pc.mahlerMeasure +
          (Pc.roots.map fun α ↦ Real.log ‖1 - (zOf α) ^ j‖).sum := by
      have hcongr : Pc.roots.map (Real.log ∘ fun α ↦ ‖α ^ (j * d) - 1‖) =
          Pc.roots.map fun α ↦
            (j : ℝ) * (d : ℝ) * Real.log (max 1 ‖α‖) + Real.log ‖1 - (zOf α) ^ j‖ :=
        Multiset.map_congr rfl fun α hα ↦ (log_norm_pow_sub_one_decomp hd1 hj (hnoroot α hα)).2.2
      rw [hcongr, Multiset.sum_map_add, hlogM_eq, ← Multiset.sum_map_mul_left]
    linarith
  let w : ℕ → ℝ := fun j ↦ 1 - (j : ℝ) / ((J : ℝ) + 1)
  have hw_nonneg : ∀ j ∈ Finset.Icc 1 J, 0 ≤ w j := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hjR : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.2
    dsimp [w]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hsum_w := Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left (hj_bound j (Finset.mem_Icc.mp hj).1) (hw_nonneg j hj)
  have hlhs_w : ∑ j ∈ Finset.Icc 1 J, w j * (((d : ℝ) - 1) * Real.log (m : ℝ)) =
      ((J : ℝ) / 2) * ((d : ℝ) - 1) * Real.log (m : ℝ) := by
    rw [← Finset.sum_mul, sum_fejer_weights_eq J]; ring
  have hrhs_w1 : ∑ j ∈ Finset.Icc 1 J, w j * ((j : ℝ) * (d : ℝ) * Real.log Pc.mahlerMeasure) =
      ((d : ℝ) * (J : ℝ) * ((J : ℝ) + 2) / 6) * Real.log Pc.mahlerMeasure := by
    have hrew : ∑ j ∈ Finset.Icc 1 J, w j * ((j : ℝ) * (d : ℝ) * Real.log Pc.mahlerMeasure) =
        (∑ j ∈ Finset.Icc 1 J, (j : ℝ) * w j) * ((d : ℝ) * Real.log Pc.mahlerMeasure) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, sum_mul_fejer_weights_eq J]; ring
  have hrhs_w2 :
      ∑ j ∈ Finset.Icc 1 J, w j * (Pc.roots.map fun α ↦ Real.log ‖1 - (zOf α) ^ j‖).sum ≤
        ((d : ℝ) / 2) * (Real.log ((J : ℝ) / 2 + 1) + 1) := by
    have hcomm :
        ∑ j ∈ Finset.Icc 1 J, w j * (Pc.roots.map fun α ↦ Real.log ‖1 - (zOf α) ^ j‖).sum =
          (Pc.roots.map fun α ↦ ∑ j ∈ Finset.Icc 1 J, w j * Real.log ‖1 - (zOf α) ^ j‖).sum := by
      simp_rw [← Multiset.sum_map_mul_left]
      exact finset_sum_multiset_map_comm Pc.roots (Finset.Icc 1 J) _
    rw [hcomm]
    have hroot_bound : ∀ α ∈ Pc.roots,
        ∑ j ∈ Finset.Icc 1 J, w j * Real.log ‖1 - (zOf α) ^ j‖ ≤
          (1 / 2 : ℝ) * Real.log ((J : ℝ) / 2 + 1) + 1 / 2 := fun α hα ↦ by
      have hz_norm : ‖zOf α‖ ≤ 1 :=
        (log_norm_pow_sub_one_decomp hd1 le_rfl (hnoroot α hα)).1
      have hz_ne : ∀ j ∈ Finset.Icc 1 J, (zOf α) ^ j ≠ 1 := fun j hj ↦
        (log_norm_pow_sub_one_decomp hd1 (Finset.mem_Icc.mp hj).1 (hnoroot α hα)).2.1
      exact silverman_weighted_log_one_sub_pow_le hz_norm hz_ne
    calc
      (Pc.roots.map fun α ↦ ∑ j ∈ Finset.Icc 1 J, w j * Real.log ‖1 - (zOf α) ^ j‖).sum
          ≤ (Pc.roots.map fun _ ↦ (1 / 2 : ℝ) * Real.log ((J : ℝ) / 2 + 1) + 1 / 2).sum :=
            Multiset.sum_map_le_sum_map _ _ hroot_bound
      _ = ((d : ℝ) / 2) * (Real.log ((J : ℝ) / 2 + 1) + 1) := by
            rw [Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul]; ring
  simp_rw [mul_add] at hsum_w
  rw [Finset.sum_add_distrib, hlhs_w, hrhs_w1] at hsum_w
  have hcomb : ((J : ℝ) / 2) * ((d : ℝ) - 1) * Real.log (m : ℝ) ≤
      ((d : ℝ) * (J : ℝ) * ((J : ℝ) + 2) / 6) * Real.log Pc.mahlerMeasure +
        ((d : ℝ) / 2) * (Real.log ((J : ℝ) / 2 + 1) + 1) := by linarith
  have hden_pos : 0 < (d : ℝ) * (J : ℝ) * ((J : ℝ) + 2) / 6 := by positivity
  have htarget_mul :
      ((d : ℝ) * (J : ℝ) * ((J : ℝ) + 2) / 6) *
        ((3 / ((J : ℝ) + 2)) *
          ((((d : ℝ) - 1) / (d : ℝ)) * Real.log (m : ℝ) -
            (Real.log ((J : ℝ) / 2 + 1) + 1) / (J : ℝ))) =
      ((J : ℝ) / 2) * ((d : ℝ) - 1) * Real.log (m : ℝ) -
        ((d : ℝ) / 2) * (Real.log ((J : ℝ) / 2 + 1) + 1) := by
    have hJ2_ne : (J : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hdR_pos.ne', hJR_pos.ne', hJ2_ne]; ring
  exact le_of_mul_le_mul_left (by linarith) hden_pos

/-- **Corollary 4.1**: under the hypotheses of Theorem 4.1, specializing
$J = 17$ gives
$M(P) \ge \exp\left(\frac{3}{19}\left(\frac{\log 2}{2} -
  \frac{\log(19 / 2) + 1}{17}\right)\right)$. -/
theorem mahlerMeasure_ge_exp_of_mod_eq_two {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) {P : ℤ[X]}
    (hmon : P.Monic) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hcong : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → P.coeff k ≡ 2 [ZMOD (m : ℤ)])
    (hnocyc : HasNoCyclotomicFactors P) :
    Real.exp ((3 / 19 : ℝ) * (Real.log 2 / 2 - (Real.log (19 / 2) + 1) / 17)) ≤
      (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h17 := log_mahlerMeasure_ge_of_mod_eq_two hm hd (by decide : 1 ≤ 17) hmon hrec hdeg
    hcong hnocyc
  have hd_half : (1 / 2 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [le_div_iff₀ (by positivity)]; linarith
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hm)
  have hprod : Real.log 2 / 2 ≤ (((d : ℝ) - 1) / (d : ℝ)) * Real.log (m : ℝ) := by
    have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    calc
      Real.log 2 / 2 = (1 / 2 : ℝ) * Real.log 2 := by ring
      _ ≤ (((d : ℝ) - 1) / (d : ℝ)) * Real.log (m : ℝ) :=
        mul_le_mul hd_half hlogm hlog2_pos (by positivity)
  have hlog_bound :
      (3 / 19 : ℝ) * (Real.log 2 / 2 - (Real.log (19 / 2) + 1) / 17) ≤
        Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
    have hcast : ((17 : ℕ) : ℝ) + 2 = 19 ∧ ((17 : ℕ) : ℝ) / 2 + 1 = 19 / 2 ∧
        ((17 : ℕ) : ℝ) = 17 := by norm_num
    rw [hcast.1, hcast.2.1, hcast.2.2] at h17
    linarith
  have hM_pos : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    mahlerMeasure_pos_of_ne_zero (hmon.map (Int.castRingHom ℂ)).ne_zero
  exact (Real.exp_le_exp.mpr hlog_bound).trans_eq (Real.exp_log hM_pos)

/-- Sharp 10-decimal numerical lower bound from Theorem 1.2 (row 1) and Corollary 4.1:
$1.0248275855 <
  \exp\left(\frac{3}{19}\left(\frac{\log 2}{2} - \frac{\log(19 / 2) + 1}{17}\right)\right)$. -/
theorem exp_bound_mod_eq_two_gt :
    (10248275855 : ℝ) / 10000000000 <
      Real.exp ((3 / 19 : ℝ) * (Real.log 2 / 2 - (Real.log (19 / 2) + 1) / 17)) := by
  have hlog2_lo : (693147180559 : ℝ) / 1000000000000 ≤ Real.log 2 := by
    have hhs := Real.hasSum_log_one_add_inv one_pos
    rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num,
      show (2 : ℝ) * 1 + 1 = 3 by norm_num] at hhs
    have hsum := sum_le_hasSum (Finset.range 12) (fun k _ ↦ by positivity) hhs
    exact le_trans (by norm_num [Finset.sum_range_succ]) hsum
  have hlog19_16_hi : Real.log (19 / 16 : ℝ) ≤ (171850256928 : ℝ) / 1000000000000 := by
    have habs := Real.abs_log_sub_add_sum_range_le (x := (3 / 19 : ℝ)) (by norm_num) 14
    have h1 : (1 : ℝ) - 3 / 19 = (19 / 16 : ℝ)⁻¹ := by norm_num
    rw [h1, Real.log_inv, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 19)] at habs
    have hupper := (abs_le.mp habs).1
    have hle : Real.log (19 / 16 : ℝ) ≤
        (∑ i ∈ Finset.range 14, (3 / 19 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) +
          (3 / 19 : ℝ) ^ 15 / (1 - 3 / 19) := by linarith
    exact hle.trans (by norm_num [Finset.sum_range_succ])
  have hlog19_2 : Real.log (19 / 2 : ℝ) = 3 * Real.log 2 + Real.log (19 / 16 : ℝ) := by
    have hsplit : (19 / 2 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (19 / 16 : ℝ) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  set L : ℝ := (3 / 19 : ℝ) * (Real.log 2 / 2 - (Real.log (19 / 2) + 1) / 17)
  have hL_eq : L = (3 / 19 : ℝ) * ((11 / 34 : ℝ) * Real.log 2 -
      (Real.log (19 / 16 : ℝ) + 1) / 17) := by
    dsimp [L]; rw [hlog19_2]; ring
  have hL_lo : (245243891902 : ℝ) / 10000000000000 ≤ L := by
    rw [hL_eq]; linarith
  let q : ℝ := (245243891902 : ℝ) / 10000000000000
  have hexp_q : (10248275855 : ℝ) / 10000000000 < Real.exp q :=
    lt_of_lt_of_le (by norm_num [q, Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ q) 6)
  exact lt_of_lt_of_le hexp_q (Real.exp_le_exp.mpr hL_lo)

/-- Combined numerical corollary of Corollary 4.1: under the hypotheses of
Theorem 4.1, $1.0248275855 < M(P)$. -/
theorem mahlerMeasure_gt_decimal_of_mod_eq_two {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) {P : ℤ[X]}
    (hmon : P.Monic) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hcong : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → P.coeff k ≡ 2 [ZMOD (m : ℤ)])
    (hnocyc : HasNoCyclotomicFactors P) :
    (10248275855 : ℝ) / 10000000000 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
  lt_of_lt_of_le exp_bound_mod_eq_two_gt
    (mahlerMeasure_ge_exp_of_mod_eq_two hm hd hmon hrec hdeg hcong hnocyc)

/-- **Corollary 4.2, part 1**: for $d \ge 2$ and any monic reciprocal
polynomial $P \in \mathbb{Z}[X]$ of degree $d$ with $a_k \equiv 2 \pmod m$ ($1 \le k \le d - 1$)
and no cyclotomic factors, $M(P) \ge (m / 4)^{d / (d + 1)}$. -/
theorem mahlerMeasure_ge_div_four_rpow_of_mod_eq_two {m d : ℕ} (hd : 2 ≤ d) {P : ℤ[X]}
    (hmon : P.Monic) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hcong : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → P.coeff k ≡ 2 [ZMOD (m : ℤ)])
    (hnocyc : HasNoCyclotomicFactors P) :
    ((m : ℝ) / 4) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨B, hB⟩ := mod_two_eq_X_add_one_mul_geomSeriesPoly_add hd1 hmon hdeg
    (hrec.coeff_zero_eq_one hmon) hcong
  let H_Z : ℤ[X] := (1 + X) * (1 - X ^ d)
  have hH_cong : H_Z = (1 - X) * P + C (m : ℤ) * ((X - 1) * B) := by
    have hmul := congrArg (fun Q : ℤ[X] ↦ (1 - X) * Q) hB
    have hgeom : (1 - X : ℤ[X]) * ((X + 1) * geomSeriesPoly d) = H_Z := by
      have h1 : (1 - X : ℤ[X]) * ((X + 1) * geomSeriesPoly d) =
          -(X + 1) * ((X - 1) * geomSeriesPoly d) := by ring
      rw [h1, X_sub_one_mul_geomSeriesPoly]; dsimp [H_Z]; ring
    rw [mul_add, hgeom] at hmul
    linear_combination -hmul
  have hm_dvd : (m : ℤ) ^ d ∣ P.resultant H_Z := by
    rw [← hdeg]
    exact pow_dvd_resultant_of_sub_eq_mul hmon (m : ℤ) hH_cong
  have hH_ne : P.resultant H_Z ≠ 0 := by
    let K_Z : ℤ[X] := (X + 1) * (X ^ d - 1)
    have hHK : H_Z = C (-1 : ℤ) * K_Z := by dsimp [H_Z, K_Z]; simp; ring
    have hX1_mon : (X + 1 : ℤ[X]).Monic := by
      simpa [sub_neg_eq_add] using monic_X_pow_sub_C (-1 : ℤ) one_ne_zero
    have hXd_mon : (X ^ d - 1 : ℤ[X]).Monic := by
      simpa using monic_X_pow_sub_C (1 : ℤ) (by omega : d ≠ 0)
    have hK_mon : K_Z.Monic := hX1_mon.mul hXd_mon
    have hK_deg : K_Z.natDegree = 1 + d := by
      dsimp [K_Z]; rw [hX1_mon.natDegree_mul hXd_mon,
        show (X + 1 : ℤ[X]).natDegree = 1 by simp, natDegree_X_pow_sub_one_int]
    have hHZ_deg : H_Z.natDegree = K_Z.natDegree := by
      have : H_Z = -K_Z := by dsimp [H_Z, K_Z]; ring
      rw [this, natDegree_neg]
    have hres_neg : P.resultant H_Z = (-1 : ℤ) ^ P.natDegree * P.resultant K_Z := by
      change P.resultant H_Z P.natDegree H_Z.natDegree =
        (-1 : ℤ) ^ P.natDegree * P.resultant K_Z P.natDegree K_Z.natDegree
      rw [hHZ_deg, hHK, resultant_C_mul_right]
    have hres_K : P.resultant K_Z = P.resultant (X + 1) * P.resultant (X ^ d - 1) := by
      have hr := resultant_mul_right P (X + 1) (X ^ d - 1) P.natDegree le_rfl
      have hdeg_sum : (X + 1 : ℤ[X]).natDegree + (X ^ d - 1 : ℤ[X]).natDegree =
          K_Z.natDegree := by
        rw [hK_deg, show (X + 1 : ℤ[X]).natDegree = 1 by simp, natDegree_X_pow_sub_one_int]
      dsimp [K_Z] at hr ⊢; rwa [hdeg_sum] at hr
    have hne1 : P.resultant (X + 1) ≠ 0 := by
      have h := resultant_X_pow_add_one_ne_zero hmon
        (hasNoCyclotomicFactors_iff.mp hnocyc) one_pos
      rwa [pow_one] at h
    have hne2 : P.resultant (X ^ d - 1) ≠ 0 :=
      resultant_X_pow_sub_one_ne_zero hmon (hasNoCyclotomicFactors_iff.mp hnocyc) hd1
    rw [hres_neg, hres_K]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hne1 hne2)
  have hres_ge_int : (m : ℤ) ^ d ≤ |P.resultant H_Z| :=
    int_le_abs_of_dvd_ne_zero hm_dvd hH_ne
  let H : ℂ[X] := (1 + X) * (1 - X ^ d)
  have hmap_H : H_Z.map (Int.castRingHom ℂ) = H := by simp [H_Z, H]
  have hres_ge : (m : ℝ) ^ d ≤ ‖(P.map (Int.castRingHom ℂ)).resultant H‖ := by
    rw [← hmap_H, norm_resultant_map_int_eq_abs]
    exact_mod_cast hres_ge_int
  have hH_sup : H.circleSupNorm ≤ 4 := by
    refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    simp only [H, eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_pow, norm_mul]
    have h1 : ‖(1 : ℂ) + z‖ ≤ 2 := (norm_add_le 1 z).trans (by rw [norm_one, hz]; norm_num)
    have h2 : ‖(1 : ℂ) - z ^ d‖ ≤ 2 :=
      (norm_sub_le 1 (z ^ d)).trans (by rw [norm_one, norm_pow, hz, one_pow]; norm_num)
    nlinarith [norm_nonneg ((1 : ℂ) + z), norm_nonneg ((1 : ℂ) - z ^ d)]
  have hH_deg : H.natDegree ≤ d + 1 := by
    have hd1_le : (1 + X : ℂ[X]).natDegree ≤ 1 := (natDegree_add_le 1 X).trans (by simp)
    have hd2_le : (1 - X ^ d : ℂ[X]).natDegree ≤ d := (natDegree_sub_le 1 (X ^ d)).trans (by simp)
    exact natDegree_mul_le.trans (by omega)
  let M : ℝ := (P.map (Int.castRingHom ℂ)).mahlerMeasure
  have hM_ge1 : 1 ≤ M := one_le_mahlerMeasure_of_ne_zero hmon.ne_zero
  have hpow_ineq : ((m : ℝ) / 4) ^ d ≤ M ^ (d + 1) := by
    have hbound : (m : ℝ) ^ d ≤ 4 ^ d * M ^ (d + 1) := by
      calc
        (m : ℝ) ^ d ≤ ‖(P.map (Int.castRingHom ℂ)).resultant H‖ := hres_ge
        _ ≤ H.circleSupNorm ^ P.natDegree * M ^ H.natDegree :=
          norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow hmon H
        _ ≤ 4 ^ d * M ^ (d + 1) := by
          rw [hdeg]
          exact mul_le_mul (pow_le_pow_left₀ H.circleSupNorm_nonneg hH_sup d)
            (pow_le_pow_right₀ hM_ge1 hH_deg) (pow_nonneg (by positivity) _) (by positivity)
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_ineq (one_div_nonneg.mpr hd1_pos.le)
  rw [← Real.rpow_natCast ((m : ℝ) / 4) d, ← Real.rpow_mul (by positivity), mul_one_div,
    ← Real.rpow_natCast M (d + 1), ← Real.rpow_mul (by linarith), Nat.cast_add, Nat.cast_one,
    mul_one_div_cancel hd1_pos.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- **Corollary 4.2, part 2**: if $m \ge 5$, $d \ge 2$, and
$P \in \mathbb{Z}[X]$ is monic, reciprocal, of degree $d$, with $a_k \equiv 2 \pmod m$
($1 \le k \le d - 1$) and no cyclotomic factors, then $M(P) \ge (m / 4)^{2 / 3}$. -/
theorem mahlerMeasure_ge_div_four_two_thirds_of_mod_eq_two {m d : ℕ} (hm : 5 ≤ m) (hd : 2 ≤ d)
    {P : ℤ[X]} (hmon : P.Monic) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hcong : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → P.coeff k ≡ 2 [ZMOD (m : ℤ)])
    (hnocyc : HasNoCyclotomicFactors P) :
    ((m : ℝ) / 4) ^ (2 / 3 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hm4 : (1 : ℝ) ≤ (m : ℝ) / 4 := by
    have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hexp : (2 / 3 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [le_div_iff₀ (by positivity)]; linarith
  exact (Real.rpow_le_rpow_of_exponent_le hm4 hexp).trans
    (mahlerMeasure_ge_div_four_rpow_of_mod_eq_two hd hmon hrec hdeg hcong hnocyc)

/-! ### Section 5: Proof of Theorem 1.2 for $r = 3$ -/

/-- Auxiliary polynomial $A_d(z) = 1 + 2 z - 2 z^d - z^{d + 1} \in \mathbb{C}[X]$ of Section 5. -/
noncomputable def auxPoly3A (d : ℕ) : ℂ[X] :=
  1 + 2 * X - 2 * X ^ d - X ^ (d + 1)

/-- Unfolding equation for `auxPoly3A`. -/
theorem auxPoly3A_def (d : ℕ) : auxPoly3A d = 1 + 2 * X - 2 * X ^ d - X ^ (d + 1) := by
  rfl

/-- Auxiliary polynomial $B_d(z) = 2 - z + z^d - 2 z^{d + 1} \in \mathbb{C}[X]$ of Section 5. -/
noncomputable def auxPoly3B (d : ℕ) : ℂ[X] :=
  2 - X + X ^ d - 2 * X ^ (d + 1)

/-- Unfolding equation for `auxPoly3B`. -/
theorem auxPoly3B_def (d : ℕ) : auxPoly3B d = 2 - X + X ^ d - 2 * X ^ (d + 1) := by
  rfl

/-- **Lemma 5.1**: for every $d \in \mathbb{N}$,
$\|A_d B_d\|_{\mathbb{T}} \le 25 / 2$. -/
theorem circleSupNorm_auxPoly3A_mul_auxPoly3B_le (d : ℕ) :
    (auxPoly3A d * auxPoly3B d).circleSupNorm ≤ 25 / 2 := by
  refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
  let u : ℂ := z ^ d
  have hu : ‖u‖ = 1 := by simp [u, hz]
  let c : ℝ := z.re
  let s : ℝ := z.im
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [Complex.normSq_apply] at hns
    dsimp [c, s]; nlinarith
  have hzz : z * star z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
  have huu : u * star u = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
  have hz_add : z + star z = 2 * (c : ℂ) := by
    apply Complex.ext
    · simp [c]; ring
    · simp
  have hz_sub : star z - z = -2 * (s : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp [s]; ring
  have heval : (auxPoly3A d * auxPoly3B d).eval z =
      (1 + 2 * z - 2 * u - z * u) * (2 - z + u - 2 * z * u) := by
    rw [auxPoly3A_def, auxPoly3B_def]
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_one, eval_ofNat, eval_X]
    dsimp [u]; rw [pow_succ]; ring
  have hshift : ((auxPoly3A d * auxPoly3B d).eval z) * star z * star u =
      (3 - 4 * (s : ℂ) * Complex.I) * star u - 6 * (c : ℂ) +
        (3 + 4 * (s : ℂ) * Complex.I) * u := by
    rw [heval]
    have hpoly : ((1 + 2 * z - 2 * u - z * u) * (2 - z + u - 2 * z * u)) * star z * star u =
        (2 * star z + 3 * (z * star z) - 2 * z * (z * star z)) * star u -
          3 * (star z + z * (z * star z)) * (u * star u) +
          (2 * z * (z * star z) + 3 * (z * star z) - 2 * star z) * (u * (u * star u)) := by ring
    have h1sub : 2 * star z + 3 * (1 : ℂ) - 2 * z * 1 = 3 + 2 * (star z - z) := by ring
    have h2sub : 2 * z * (1 : ℂ) + 3 * 1 - 2 * star z = 3 - 2 * (star z - z) := by ring
    rw [hpoly, hzz, huu, h1sub, h2sub, hz_sub, show star z + z * 1 = z + star z by ring, hz_add]
    ring
  have hnorm_eq : ‖(auxPoly3A d * auxPoly3B d).eval z‖ =
      ‖(3 - 4 * (s : ℂ) * Complex.I) * star u - 6 * (c : ℂ) +
        (3 + 4 * (s : ℂ) * Complex.I) * u‖ := by
    rw [← hshift, norm_mul, norm_mul, norm_star, norm_star, hz, hu, mul_one, mul_one]
  have hnorm_conj1 : ‖(3 : ℂ) - 4 * (s : ℂ) * Complex.I‖ = Real.sqrt (9 + 16 * s ^ 2) := by
    have hre : ((3 : ℂ) - 4 * (s : ℂ) * Complex.I).re = 3 := by simp
    have him : ((3 : ℂ) - 4 * (s : ℂ) * Complex.I).im = -4 * s := by simp
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    congr 1; ring
  have hnorm_conj2 : ‖(3 : ℂ) + 4 * (s : ℂ) * Complex.I‖ = Real.sqrt (9 + 16 * s ^ 2) := by
    have hre : ((3 : ℂ) + 4 * (s : ℂ) * Complex.I).re = 3 := by simp
    have him : ((3 : ℂ) + 4 * (s : ℂ) * Complex.I).im = 4 * s := by simp
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    congr 1; ring
  let Xr : ℝ := Real.sqrt (25 - 16 * c ^ 2)
  let Yr : ℝ := 4 * |c|
  have htri : ‖(auxPoly3A d * auxPoly3B d).eval z‖ ≤ 2 * Xr + (3 / 2 : ℝ) * Yr := by
    have h9_25 : 9 + 16 * s ^ 2 = 25 - 16 * c ^ 2 := by linarith
    calc
      ‖(auxPoly3A d * auxPoly3B d).eval z‖
          = ‖(3 - 4 * (s : ℂ) * Complex.I) * star u - 6 * (c : ℂ) +
              (3 + 4 * (s : ℂ) * Complex.I) * u‖ := hnorm_eq
      _ ≤ ‖(3 - 4 * (s : ℂ) * Complex.I) * star u - 6 * (c : ℂ)‖ +
            ‖(3 + 4 * (s : ℂ) * Complex.I) * u‖ := norm_add_le _ _
      _ ≤ (‖(3 - 4 * (s : ℂ) * Complex.I) * star u‖ + ‖(6 : ℂ) * (c : ℂ)‖) +
            ‖(3 + 4 * (s : ℂ) * Complex.I) * u‖ := by gcongr; exact norm_sub_le _ _
      _ = (Real.sqrt (9 + 16 * s ^ 2) + 6 * |c|) + Real.sqrt (9 + 16 * s ^ 2) := by
            rw [norm_mul, norm_star, hu, mul_one, hnorm_conj1, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_eq_abs, norm_mul, hu, mul_one, hnorm_conj2]
      _ = 2 * Xr + (3 / 2 : ℝ) * Yr := by dsimp [Xr, Yr]; rw [h9_25]; ring
  have hXY_sq : Xr ^ 2 + Yr ^ 2 = 25 := by
    have h25_nonneg : 0 ≤ 25 - 16 * c ^ 2 := by nlinarith [sq_nonneg s]
    dsimp [Xr, Yr]
    rw [Real.sq_sqrt h25_nonneg, mul_pow, sq_abs]; ring
  have hcs_bound : 2 * Xr + (3 / 2 : ℝ) * Yr ≤ 25 / 2 := by
    have hnonneg : 0 ≤ 2 * Xr + (3 / 2 : ℝ) * Yr := by dsimp [Xr, Yr]; positivity
    have hsq_le : (2 * Xr + (3 / 2 : ℝ) * Yr) ^ 2 ≤ (25 / 2 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((3 / 2 : ℝ) * Xr - 2 * Yr), hXY_sq]
    exact (sq_le_sq₀ hnonneg (by norm_num)).mp hsq_le
  exact htri.trans hcs_bound

/-- Uniform circle norm bound $\|A_d\|_{\mathbb{T}} \le 6$ from Section 5.2 (line 1308). -/
theorem circleSupNorm_auxPoly3A_le (d : ℕ) : (auxPoly3A d).circleSupNorm ≤ 6 := by
  refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
  rw [auxPoly3A_def]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_one, eval_ofNat, eval_X]
  have h1 := norm_sub_le (1 + 2 * z - 2 * z ^ d) (z ^ (d + 1))
  have h2 := norm_sub_le (1 + 2 * z) (2 * z ^ d)
  have h3 := norm_add_le (1 : ℂ) (2 * z)
  simp only [norm_one, norm_mul, Complex.norm_ofNat, norm_pow, hz, one_pow, mul_one] at h1 h2 h3
  linarith

private lemma natDegree_auxPoly3A_le (d : ℕ) : (auxPoly3A d).natDegree ≤ d + 1 := by
  rw [auxPoly3A_def]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le 2 X).trans (by simp)
  · exact (natDegree_C_mul_le 2 (X ^ d)).trans (by simp)

private lemma natDegree_auxPoly3B_le (d : ℕ) : (auxPoly3B d).natDegree ≤ d + 1 := by
  rw [auxPoly3B_def]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  · exact (natDegree_C_mul_le 2 (X ^ (d + 1))).trans (by simp)

/-- **Claim 1 of Theorem 5.1** (lines 1204–1213): for every integer $d \ge 2$
and every monic irreducible reciprocal polynomial $P \in \mathbb{Z}[X]$ of degree $d$,
$\mathrm{Res}(P, 2 - X + X^d - 2 X^{d + 1}) \ne 0$. -/
theorem resultant_auxPoly3B_ne_zero {d : ℕ} (hd : 2 ≤ d) {P : ℤ[X]} (hmon : P.Monic)
    (hirr : Irreducible P) (hrec : IsReciprocal P) (hdeg : P.natDegree = d) :
    P.resultant (2 - X + X ^ d - 2 * X ^ (d + 1)) ≠ 0 := by
  intro hres
  let B_Z : ℤ[X] := 2 - X + X ^ d - 2 * X ^ (d + 1)
  obtain ⟨L, hBL⟩ := dvd_of_monic_irreducible_resultant_eq_zero hmon hirr hres
  change B_Z = P * L at hBL
  have hB_coeff : ∀ k : ℕ, B_Z.coeff k =
      (if k = 0 then 2 else 0) - (if k = 1 then 1 else 0) + (if k = d then 1 else 0) -
        2 * (if k = d + 1 then 1 else 0) := fun k ↦ by
    have hB : B_Z = C 2 - X + X ^ d - C 2 * X ^ (d + 1) := by simp [B_Z]
    rw [hB, coeff_sub, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_X_pow, coeff_C_mul,
      coeff_X_pow]
    split_ifs <;> omega
  have hB_c0 : B_Z.coeff 0 = 2 := by
    rw [hB_coeff]; split_ifs <;> first | omega | norm_num at *
  have hB_c1 : B_Z.coeff 1 = -1 := by
    rw [hB_coeff]; split_ifs <;> first | omega | norm_num at *
  have hB_cd1 : B_Z.coeff (d + 1) = -2 := by
    rw [hB_coeff]; split_ifs <;> first | omega | norm_num at *
  have hB_deg : B_Z.natDegree = d + 1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hB_cd1]; norm_num))
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    · exact (natDegree_C_mul_le (2 : ℤ) (X ^ (d + 1))).trans (by simp)
  have hL_ne : L ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hBL; rw [hBL] at hB_c0; norm_num at hB_c0
  have hL_deg : L.natDegree = 1 := by
    have hmul_deg : (P * L).natDegree = P.natDegree + L.natDegree :=
      natDegree_mul hmon.ne_zero hL_ne
    rw [← hBL, hB_deg, hdeg] at hmul_deg; omega
  have hP0 : P.coeff 0 = 1 := hrec.coeff_zero_eq_one hmon
  have hL0 : L.coeff 0 = 2 := by
    have hc0 := congrArg (fun q : ℤ[X] ↦ q.coeff 0) hBL
    rw [hB_c0, mul_coeff_zero, hP0, one_mul] at hc0; exact hc0.symm
  have hL1 : L.coeff 1 = -2 := by
    have hlc := congrArg leadingCoeff hBL
    have hB_lc : B_Z.leadingCoeff = -2 := by rw [leadingCoeff, hB_deg, hB_cd1]
    rw [hB_lc, leadingCoeff_mul, hmon.leadingCoeff, one_mul, leadingCoeff, hL_deg] at hlc
    exact hlc.symm
  have hL_eq : L = C 2 - C 2 * X := by
    ext k
    simp only [coeff_sub, coeff_C, coeff_C_mul, coeff_X]
    rcases k with _ | _ | k
    · simp [hL0]
    · simp [hL1]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < k + 2)]; simp
  have hB_c1_mul : B_Z.coeff 1 = 2 * P.coeff 1 - 2 * P.coeff 0 := by
    have hexp : B_Z = C 2 * P - C 2 * (X * P) := by rw [hBL, hL_eq]; ring
    rw [hexp, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul]
  rw [hB_c1, hP0] at hB_c1_mul
  omega

private lemma mod_three_auxPoly3A_cong {m d : ℕ} (hd : 2 ≤ d) {P : ℤ[X]} (hmon : P.Monic)
    (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ 3 [ZMOD (m : ℤ)]) :
    ∃ B : ℤ[X],
      (1 + 2 * X - 2 * X ^ d - X ^ (d + 1) : ℤ[X]) = (1 - X) * P + C (m : ℤ) * ((X - 1) * B) := by
  have hc0 : P.coeff 0 = 1 := hrec.coeff_zero_eq_one hmon
  have hdvd : ∀ k : ℕ, (m : ℤ) ∣ (P - singleClassFamilyPoly d 3).coeff k := fun k ↦ by
    rw [coeff_sub, singleClassFamilyPoly_def]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, finsetSum_coeff, coeff_one]
    have hsum : (∑ j ∈ Finset.Icc 1 (d - 1), (if k = j then (1 : ℤ) else 0)) =
        if 1 ≤ k ∧ k ≤ d - 1 then 1 else 0 := by
      rw [Finset.sum_ite_eq]; simp [Finset.mem_Icc]
    rw [hsum]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [hc0]; split_ifs <;> first | omega | norm_num
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · split_ifs
      all_goals try omega
      rw [zero_add, add_zero, mul_one]
      exact (hcong k (by omega) (by omega)).symm.dvd
    · rw [← hdeg, hmon.coeff_natDegree]
      split_ifs <;> first | omega | simp
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]
      split_ifs <;> first | omega | simp
  obtain ⟨B, hB⟩ := exists_C_mul_of_forall_dvd_coeff hdvd
  have hP_eq : P = singleClassFamilyPoly d 3 + C (m : ℤ) * B := by linear_combination hB
  refine ⟨B, ?_⟩
  have hid := mul_X_sub_one_singleClassFamilyPoly (by omega : 1 ≤ d) 3
  rw [show (3 : ℤ) - 1 = 2 by norm_num, map_ofNat C 2] at hid
  calc
    (1 + 2 * X - 2 * X ^ d - X ^ (d + 1) : ℤ[X])
        = -((X - 1) * singleClassFamilyPoly d 3) := by rw [hid]; ring
    _ = (1 - X) * (P - C (m : ℤ) * B) := by rw [hP_eq]; ring
    _ = (1 - X) * P + C (m : ℤ) * ((X - 1) * B) := by ring

private lemma two_le_mahlerMeasure_of_resultant_auxPoly3A_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (heven : Even d) {P : ℤ[X]} (hmon : P.Monic) (hirr : Irreducible P) (hrec : IsReciprocal P)
    (hdeg : P.natDegree = d) (hres : P.resultant (1 + 2 * X - 2 * X ^ d - X ^ (d + 1)) = 0) :
    2 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let A_Z : ℤ[X] := 1 + 2 * X - 2 * X ^ d - X ^ (d + 1)
  obtain ⟨L, hAL⟩ := dvd_of_monic_irreducible_resultant_eq_zero hmon hirr hres
  change A_Z = P * L at hAL
  have hA_coeff : ∀ k : ℕ, A_Z.coeff k =
      (if k = 0 then 1 else 0) + 2 * (if k = 1 then 1 else 0) - 2 * (if k = d then 1 else 0) -
        (if k = d + 1 then 1 else 0) := fun k ↦ by
    have hA : A_Z = 1 + C 2 * X - C 2 * X ^ d - X ^ (d + 1) := by simp [A_Z]
    rw [hA, coeff_sub, coeff_sub, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_C_mul,
      coeff_X_pow, coeff_X_pow]
    split_ifs <;> omega
  have hA_c0 : A_Z.coeff 0 = 1 := by
    rw [hA_coeff]; split_ifs <;> first | omega | norm_num at *
  have hA_cd1 : A_Z.coeff (d + 1) = -1 := by
    rw [hA_coeff]; split_ifs <;> first | omega | norm_num at *
  have hA_deg : A_Z.natDegree = d + 1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hA_cd1]; norm_num))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le (2 : ℤ) X).trans (by simp)
    · exact (natDegree_C_mul_le (2 : ℤ) (X ^ d)).trans (by simp)
  have hL_ne : L ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hAL; rw [hAL] at hA_c0; norm_num at hA_c0
  have hL_deg : L.natDegree = 1 := by
    have hmul_deg := natDegree_mul hmon.ne_zero hL_ne
    rw [← hAL, hA_deg, hdeg] at hmul_deg; omega
  have hL0 : L.coeff 0 = 1 := by
    have hc0 := congrArg (fun q : ℤ[X] ↦ q.coeff 0) hAL
    rw [hA_c0, mul_coeff_zero, hrec.coeff_zero_eq_one hmon, one_mul] at hc0; exact hc0.symm
  have hL1 : L.coeff 1 = -1 := by
    have hlc := congrArg leadingCoeff hAL
    have hA_lc : A_Z.leadingCoeff = -1 := by rw [leadingCoeff, hA_deg, hA_cd1]
    rw [hA_lc, leadingCoeff_mul, hmon.leadingCoeff, one_mul, leadingCoeff, hL_deg] at hlc
    exact hlc.symm
  have hL_eq : L = 1 - X := by
    ext k
    rcases k with _ | _ | k
    · simp [hL0]
    · simp [coeff_one, coeff_X, hL1]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < k + 2)]
      simp [coeff_one, coeff_X]
  rw [hL_eq] at hAL
  let Pr : ℝ[X] := P.map (Int.castRingHom ℝ)
  have heval_rel : ∀ x : ℝ, (1 - x) * Pr.eval x = 1 + 2 * x - 2 * x ^ d - x ^ (d + 1) :=
    fun x ↦ by
      have hmap := congrArg (fun q : ℤ[X] ↦ (q.map (Int.castRingHom ℝ)).eval x) hAL
      dsimp [A_Z] at hmap
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_one, Polynomial.map_ofNat, map_X, eval_sub, eval_add, eval_mul, eval_pow,
        eval_one, eval_ofNat, eval_X] at hmap
      dsimp [Pr]; linarith
  have hP_neg2 : Pr.eval (-2) < 0 := by
    have h2 := heval_rel (-2)
    rw [pow_succ, heven.neg_pow] at h2
    linarith
  have hP_neg3 : 0 < Pr.eval (-3) := by
    have h3 := heval_rel (-3)
    rw [pow_succ, heven.neg_pow] at h3
    have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ d :=
      calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
        _ ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (Pr.eval (-2)) (Pr.eval (-3)) := ⟨hP_neg2.le, hP_neg3.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ -2)
    Pr.continuous.continuousOn hmem
  dsimp only at hx₀_root
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hmon.map (Int.castRingHom ℂ)
  have hx₀_c : Pc.eval (x₀ : ℂ) = 0 := by
    have hcomp : Pc = Pr.map Complex.ofRealHom := by
      dsimp [Pc, Pr]; rw [Polynomial.map_map]; congr 1
    rw [hcomp]
    change (Pr.map Complex.ofRealHom).eval (Complex.ofRealHom x₀) = 0
    rw [eval_map_apply, hx₀_root, map_zero]
  have hx₀_in_roots : (x₀ : ℂ) ∈ Pc.roots := (mem_roots hPc_mon.ne_zero).mpr hx₀_c
  obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem hx₀_in_roots
  have hprod_ge : 2 ≤ (Pc.roots.map fun z ↦ max 1 ‖z‖).prod := by
    rw [hs', Multiset.map_cons, Multiset.prod_cons]
    have htail : 1 ≤ (s'.map fun z ↦ max 1 ‖z‖).prod :=
      Multiset.one_le_prod fun y hy ↦ by
        rw [Multiset.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; exact le_max_left 1 ‖z‖
    have hhead : 2 ≤ max 1 ‖(x₀ : ℂ)‖ := by
      refine le_trans ?_ (le_max_right 1 ‖(x₀ : ℂ)‖)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hx₀_mem.2])]
      linarith [hx₀_mem.2]
    nlinarith
  rw [Pc.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hPc_mon.leadingCoeff, norm_one, one_mul]
  exact hprod_ge

/-- **Theorem 5.1, degree $\ge 6$ estimate** (lines 1190–1230): for $d \ge 6$
and any monic irreducible reciprocal polynomial $P \in \mathbb{Z}[X]$ of degree $d$ with no
cyclotomic factors and $a_j \equiv 3 \pmod 5$ ($1 \le j \le d - 1$),
$M(P) \ge 2^{d / (2 d + 2)}$. -/
theorem mahlerMeasure_ge_of_mod_five_eq_three_deg_ge_six {d : ℕ} (hd : 6 ≤ d) {P : ℤ[X]}
    (hmon : P.Monic) (hirr : Irreducible P) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ 3 [ZMOD 5]) :
    (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2)) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hd2 : 2 ≤ d := by omega
  have heven : Even d :=
    hdeg ▸ even_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec hnocyc
  let A_Z : ℤ[X] := 1 + 2 * X - 2 * X ^ d - X ^ (d + 1)
  let B_Z : ℤ[X] := 2 - X + X ^ d - 2 * X ^ (d + 1)
  by_cases hresA : P.resultant A_Z = 0
  · have hM_ge2 :=
      two_le_mahlerMeasure_of_resultant_auxPoly3A_eq_zero hd2 heven hmon hirr hrec hdeg hresA
    have hexp_le1 : (d : ℝ) / (2 * (d : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hpow_le2 : (2 : ℝ) ^ ((d : ℝ) / (2 * (d : ℝ) + 2)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le1).trans_eq (Real.rpow_one 2)
    exact hpow_le2.trans hM_ge2
  · obtain ⟨B, hA_eq⟩ := mod_three_auxPoly3A_cong (m := 5) hd2 hmon hrec hdeg hcong
    change A_Z = (1 - X) * P + C (5 : ℤ) * ((X - 1) * B) at hA_eq
    have hB_eq : B_Z = (2 * (1 - X)) * P + C (5 : ℤ) * (2 * (X - 1) * B + (X ^ d - X)) := by
      have hdiff : B_Z = 2 * A_Z + C (5 : ℤ) * (X ^ d - X) := by
        dsimp [A_Z, B_Z]; simp only [map_ofNat]; ring
      rw [hdiff, hA_eq]; simp only [map_ofNat]; ring
    have h5A : (5 : ℤ) ^ d ∣ P.resultant A_Z := by
      rw [← hdeg]; exact pow_dvd_resultant_of_sub_eq_mul hmon 5 hA_eq
    have h5B : (5 : ℤ) ^ d ∣ P.resultant B_Z := by
      rw [← hdeg]; exact pow_dvd_resultant_of_sub_eq_mul hmon 5 hB_eq
    have hresB : P.resultant B_Z ≠ 0 := resultant_auxPoly3B_ne_zero hd2 hmon hirr hrec hdeg
    have hgeA : (5 : ℝ) ^ d ≤ ‖(P.map (Int.castRingHom ℂ)).resultant (auxPoly3A d)‖ := by
      have hmap : A_Z.map (Int.castRingHom ℂ) = auxPoly3A d := by simp [A_Z, auxPoly3A]
      rw [← hmap, norm_resultant_map_int_eq_abs]
      exact_mod_cast int_le_abs_of_dvd_ne_zero h5A hresA
    have hgeB : (5 : ℝ) ^ d ≤ ‖(P.map (Int.castRingHom ℂ)).resultant (auxPoly3B d)‖ := by
      have hmap : B_Z.map (Int.castRingHom ℂ) = auxPoly3B d := by simp [B_Z, auxPoly3B]
      rw [← hmap, norm_resultant_map_int_eq_abs]
      exact_mod_cast int_le_abs_of_dvd_ne_zero h5B hresB
    let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
    have hPc_mon : Pc.Monic := hmon.map (Int.castRingHom ℂ)
    have hres_mul : ‖Pc.resultant (auxPoly3A d * auxPoly3B d)‖ =
        ‖Pc.resultant (auxPoly3A d)‖ * ‖Pc.resultant (auxPoly3B d)‖ := by
      have hprod : ∀ g : ℂ[X], ‖Pc.resultant g‖ = (Pc.roots.map fun z ↦ ‖g.eval z‖).prod :=
        fun g ↦ by
          have hr : Pc.resultant g = (Pc.roots.map g.eval).prod := by
            simpa [hPc_mon.leadingCoeff] using
              resultant_eq_prod_eval Pc g g.natDegree le_rfl (IsAlgClosed.splits Pc)
          rw [hr, Multiset.norm_prod_map]
      rw [hprod, hprod, hprod, ← Multiset.prod_map_mul]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ ↦ by simp)
    have hAB_deg : (auxPoly3A d * auxPoly3B d).natDegree ≤ 2 * d + 2 :=
      natDegree_mul_le.trans (by linarith [natDegree_auxPoly3A_le d, natDegree_auxPoly3B_le d])
    let M : ℝ := Pc.mahlerMeasure
    have hM_ge1 : 1 ≤ M := one_le_mahlerMeasure_of_ne_zero hmon.ne_zero
    have h25_bound : (25 : ℝ) ^ d ≤ (25 / 2 : ℝ) ^ d * M ^ (2 * d + 2) := by
      calc
        (25 : ℝ) ^ d = (5 : ℝ) ^ d * (5 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        _ ≤ ‖Pc.resultant (auxPoly3A d)‖ * ‖Pc.resultant (auxPoly3B d)‖ := by gcongr
        _ = ‖Pc.resultant (auxPoly3A d * auxPoly3B d)‖ := hres_mul.symm
        _ ≤ (auxPoly3A d * auxPoly3B d).circleSupNorm ^ P.natDegree *
              M ^ (auxPoly3A d * auxPoly3B d).natDegree :=
          norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow hmon _
        _ ≤ (25 / 2 : ℝ) ^ d * M ^ (2 * d + 2) := by
          rw [hdeg]
          exact mul_le_mul (pow_le_pow_left₀ (circleSupNorm_nonneg _)
            (circleSupNorm_auxPoly3A_mul_auxPoly3B_le d) d)
            (pow_le_pow_right₀ hM_ge1 hAB_deg) (pow_nonneg (by positivity) _) (by positivity)
    have h2_pow : (2 : ℝ) ^ d ≤ M ^ (2 * d + 2) := by
      have hmul : (25 : ℝ) ^ d * (2 : ℝ) ^ d ≤ (25 : ℝ) ^ d * M ^ (2 * d + 2) := by
        calc
          (25 : ℝ) ^ d * (2 : ℝ) ^ d ≤ ((25 / 2 : ℝ) ^ d * M ^ (2 * d + 2)) * (2 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right h25_bound (by positivity)
          _ = (25 : ℝ) ^ d * M ^ (2 * d + 2) := by
            rw [div_pow]; field_simp [pow_ne_zero d (two_ne_zero' ℝ)]
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hden_pos : (0 : ℝ) < 2 * (d : ℝ) + 2 := by positivity
    have hrpow := Real.rpow_le_rpow (by positivity) h2_pow (one_div_nonneg.mpr hden_pos.le)
    have hcast : ((2 * d + 2 : ℕ) : ℝ) = 2 * (d : ℝ) + 2 := by push_cast; ring
    rw [← Real.rpow_natCast 2 d, ← Real.rpow_mul zero_le_two, mul_one_div,
      ← Real.rpow_natCast M (2 * d + 2), ← Real.rpow_mul (by linarith), hcast,
      mul_one_div_cancel hden_pos.ne', Real.rpow_one] at hrpow
    exact hrpow

private lemma norm_le_mahlerMeasure_add_inv_quadratic (β : ℂ) :
    1 ≤ (X ^ 2 + C β * X + 1 : ℂ[X]).mahlerMeasure ∧
      ‖β‖ ≤ (X ^ 2 + C β * X + 1 : ℂ[X]).mahlerMeasure +
        ((X ^ 2 + C β * X + 1 : ℂ[X]).mahlerMeasure)⁻¹ := by
  let q : ℂ[X] := X ^ 2 + C β * X + 1
  have hq_mon : q.Monic := by dsimp [q]; monicity!
  have hq_deg : q.natDegree = 2 := by
    dsimp [q]; compute_degree!
  have h1_le : 1 ≤ q.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by simp [hq_mon.leadingCoeff])
  refine ⟨h1_le, ?_⟩
  have hcard : Multiset.card q.roots = 2 :=
    (IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans hq_deg
  obtain ⟨r₁, hr₁_mem⟩ :=
    Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card q.roots)
  obtain ⟨s₁, hr₁⟩ := Multiset.exists_cons_of_mem hr₁_mem
  have hs₁_card : Multiset.card s₁ = 1 := by rw [hr₁, Multiset.card_cons] at hcard; omega
  obtain ⟨r₂, rfl⟩ := Multiset.card_eq_one.mp hs₁_card
  have hq_fac : q = (X - C r₁) * (X - C r₂) := by
    have hprod := (IsAlgClosed.splits q).eq_prod_roots_of_monic hq_mon
    rw [hr₁] at hprod; simpa using hprod
  have hfac_exp : q = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
    rw [hq_fac]; simp only [map_add, map_mul]; ring
  have hmul1 : r₁ * r₂ = 1 := by
    have hc0 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hfac_exp
    have hqc0 : q.coeff 0 = 1 := by simp [q]
    rw [hqc0] at hc0
    simp only [coeff_add, coeff_sub, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, coeff_C_mul,
      coeff_X_zero, mul_zero, sub_zero, zero_add, coeff_C_zero] at hc0
    exact hc0.symm
  have hsum : r₁ + r₂ = -β := by
    have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hfac_exp
    have hqc1 : q.coeff 1 = β := by
      dsimp [q]; simp [coeff_X_pow, coeff_one]
    rw [hqc1] at hc1
    simp only [coeff_add, coeff_sub, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, coeff_C_mul,
      coeff_X_one, mul_one, zero_sub, coeff_C_of_ne_zero one_ne_zero, add_zero] at hc1
    linear_combination hc1
  have hM_eq : q.mahlerMeasure = max 1 ‖r₁‖ * max 1 ‖r₂‖ := by
    rw [hq_fac, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]
  have hnorm_mul : ‖r₁‖ * ‖r₂‖ = 1 := by rw [← norm_mul, hmul1, norm_one]
  have hβ_le : ‖β‖ ≤ ‖r₁‖ + ‖r₂‖ := by
    have : β = -(r₁ + r₂) := by linear_combination hsum
    rw [this, norm_neg]; exact norm_add_le r₁ r₂
  rcases le_or_gt ‖r₁‖ 1 with hr₁_le | hr₁_gt
  · have hr₂_ge1 : 1 ≤ ‖r₂‖ := by nlinarith [norm_nonneg r₂]
    have hr₂_pos : 0 < ‖r₂‖ := lt_of_lt_of_le zero_lt_one hr₂_ge1
    have hM_r₂ : q.mahlerMeasure = ‖r₂‖ := by
      rw [hM_eq, max_eq_left hr₁_le, max_eq_right hr₂_ge1, one_mul]
    have hr₁_inv : ‖r₁‖ = ‖r₂‖⁻¹ := eq_inv_of_mul_eq_one_left hnorm_mul
    rw [hM_r₂]; linarith
  · have hr₂_le1 : ‖r₂‖ ≤ 1 := by nlinarith [norm_nonneg r₂]
    have hM_r₁ : q.mahlerMeasure = ‖r₁‖ := by
      rw [hM_eq, max_eq_right hr₁_gt.le, max_eq_left hr₂_le1, mul_one]
    have hr₂_inv : ‖r₂‖ = ‖r₁‖⁻¹ := eq_inv_of_mul_eq_one_left (mul_comm ‖r₁‖ ‖r₂‖ ▸ hnorm_mul)
    rw [hM_r₁]; linarith

private lemma quartic_joukowsky_mahler_ge_two {a b : ℤ}
    (ha : a = -2 ∨ a = 3) (hb : b = -7 ∨ b = -2 ∨ b = 3 ∨ b = 8)
    (hnocyc : HasNoCyclotomicFactors (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C a * X + 1)) :
    2 ≤ ((X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C a * X + 1 : ℤ[X]).map
      (Int.castRingHom ℂ)).mahlerMeasure := by
  let P4 : ℤ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C a * X + 1
  have hnot_cyc6 : ¬ ((X ^ 2 - X + 1 : ℤ[X]) ∣ P4) := fun hdvd ↦ by
    have hnc_q : HasNoCyclotomicFactors (X ^ 2 + C (-1 : ℤ) * X + 1) := by
      have heq : (X ^ 2 + C (-1 : ℤ) * X + 1 : ℤ[X]) = X ^ 2 - X + 1 := by simp; ring
      rw [heq, hasNoCyclotomicFactors_iff]
      exact fun n hn hd ↦ (hasNoCyclotomicFactors_iff.mp hnocyc) n hn (hd.trans hdvd)
    have h3 := three_le_abs_of_quadratic_hasNoCyclotomicFactors hnc_q
    norm_num at h3
  have hfac_jouk : ∀ β₁ β₂ : ℂ, β₁ + β₂ = (a : ℂ) → β₁ * β₂ = ((b : ℂ) - 2) →
      (P4.map (Int.castRingHom ℂ)).mahlerMeasure =
        (X ^ 2 + C β₁ * X + 1 : ℂ[X]).mahlerMeasure *
          (X ^ 2 + C β₂ * X + 1 : ℂ[X]).mahlerMeasure := fun β₁ β₂ hs hp ↦ by
    have hmap_eq : P4.map (Int.castRingHom ℂ) =
        (X ^ 2 + C β₁ * X + 1) * (X ^ 2 + C β₂ * X + 1) := by
      simp only [P4, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
        Polynomial.map_one, Int.coe_castRingHom]
      have hb_eq : (b : ℂ) = β₁ * β₂ + 2 := by linear_combination -hp
      rw [← hs, hb_eq]; simp only [map_add, map_mul, map_ofNat]; ring
    rw [hmap_eq, mahlerMeasure_mul]
  have hreal_case :
      ∀ (ha_disc : 5 < |(a : ℝ)| + Real.sqrt ((a : ℝ) ^ 2 - 4 * ((b : ℝ) - 2)))
        (hdisc : 0 ≤ (a : ℝ) ^ 2 - 4 * ((b : ℝ) - 2)),
        2 ≤ (P4.map (Int.castRingHom ℂ)).mahlerMeasure := fun ha_disc hdisc ↦ by
    let s : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * ((b : ℝ) - 2))
    let β₁r : ℝ := if 0 ≤ (a : ℝ) then ((a : ℝ) + s) / 2 else ((a : ℝ) - s) / 2
    let β₂r : ℝ := (a : ℝ) - β₁r
    have hs_sq : s ^ 2 = (a : ℝ) ^ 2 - 4 * ((b : ℝ) - 2) := Real.sq_sqrt hdisc
    have hprod_r : β₁r * β₂r = (b : ℝ) - 2 := by
      dsimp [β₁r, β₂r]; split_ifs <;> nlinarith [hs_sq]
    have habs_β₁ : (5 / 2 : ℝ) ≤ |β₁r| := by
      have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
      have heq_abs : |β₁r| = (|(a : ℝ)| + s) / 2 := by
        dsimp [β₁r]; split_ifs with ha0
        · rw [abs_of_nonneg ha0, abs_of_nonneg (by positivity)]
        · push Not at ha0
          rw [abs_of_neg ha0, abs_of_neg (by linarith)]; ring
      rw [heq_abs]; linarith
    rw [hfac_jouk (β₁r : ℂ) (β₂r : ℂ) (by push_cast [β₂r]; ring)
      (by exact_mod_cast hprod_r)]
    obtain ⟨hM1_ge1, hM1_inv⟩ := norm_le_mahlerMeasure_add_inv_quadratic (β₁r : ℂ)
    obtain ⟨hM2_ge1, -⟩ := norm_le_mahlerMeasure_add_inv_quadratic (β₂r : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hM1_inv
    set M₁ := (X ^ 2 + C (β₁r : ℂ) * X + 1 : ℂ[X]).mahlerMeasure
    have hM1_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM1_ge1
    have h52 : (5 / 2 : ℝ) * M₁ ≤ (M₁ + M₁⁻¹) * M₁ :=
      mul_le_mul_of_nonneg_right (habs_β₁.trans hM1_inv) hM1_pos.le
    rw [add_mul, inv_mul_cancel₀ hM1_pos.ne'] at h52
    have hM1_ge2 : 2 ≤ M₁ := by nlinarith
    nlinarith
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · refine hreal_case ?_ (by norm_num)
    have h6 : (6 : ℝ) <
        Real.sqrt (((-2 : ℤ) : ℝ) ^ 2 - 4 * (((-7 : ℤ) : ℝ) - 2)) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have habs2 : |((-2 : ℤ) : ℝ)| = 2 := by norm_num
    rw [habs2]; linarith
  · refine hreal_case ?_ (by norm_num)
    have h4 : (4 : ℝ) <
        Real.sqrt (((-2 : ℤ) : ℝ) ^ 2 - 4 * (((-2 : ℤ) : ℝ) - 2)) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have habs2 : |((-2 : ℤ) : ℝ)| = 2 := by norm_num
    rw [habs2]; linarith
  · exfalso; refine hnot_cyc6 ⟨X ^ 2 - X + 1, ?_⟩
    dsimp [P4]; simp only [map_neg, map_ofNat]; ring
  · let t : ℝ := Real.sqrt 20
    let β₁ : ℂ := (-2 + Complex.I * t) / 2
    let β₂ : ℂ := (-2 - Complex.I * t) / 2
    have ht_sq : (t : ℂ) ^ 2 = 20 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [hfac_jouk β₁ β₂ (by dsimp [β₁, β₂]; push_cast; ring) (by
      dsimp [β₁, β₂]; calc ((-2 + Complex.I * t) / 2) * ((-2 - Complex.I * t) / 2)
          = (4 - Complex.I ^ 2 * (t : ℂ) ^ 2) / 4 := by ring
        _ = ((8 : ℤ) : ℂ) - 2 := by rw [Complex.I_sq, ht_sq]; norm_num)]
    have hnorm_sq : ∀ β ∈ ({β₁, β₂} : Set ℂ), ‖β‖ ^ 2 = 6 := by
      have hts : t ^ 2 = 20 := Real.sq_sqrt (by norm_num)
      rintro β (rfl | rfl)
      · have h2 : ‖(2 : ℂ) * β₁‖ ^ 2 = 24 := by
          have heq : (2 : ℂ) * β₁ = -2 + Complex.I * t := by dsimp [β₁]; ring
          rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp; nlinarith [hts]
        rw [norm_mul, Complex.norm_ofNat] at h2; nlinarith
      · have h2 : ‖(2 : ℂ) * β₂‖ ^ 2 = 24 := by
          have heq : (2 : ℂ) * β₂ = -2 - Complex.I * t := by dsimp [β₂]; ring
          rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp; nlinarith [hts]
        rw [norm_mul, Complex.norm_ofNat] at h2; nlinarith
    have hquad_ge : ∀ β ∈ ({β₁, β₂} : Set ℂ),
        Real.sqrt 2 ≤ (X ^ 2 + C β * X + 1 : ℂ[X]).mahlerMeasure := fun β hβ ↦ by
      obtain ⟨hM_ge1, hM_inv⟩ := norm_le_mahlerMeasure_add_inv_quadratic β
      set M := (X ^ 2 + C β * X + 1 : ℂ[X]).mahlerMeasure
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
      have hsq6 : 6 ≤ (M + M⁻¹) ^ 2 := by
        rw [← hnorm_sq β hβ]; exact pow_le_pow_left₀ (norm_nonneg β) hM_inv 2
      have hmul_sq : 6 * M ^ 2 ≤ (M ^ 2 + 1) ^ 2 := by
        have h1 : (M + M⁻¹) * M = M ^ 2 + 1 := by field_simp [hM_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_right hsq6 (sq_nonneg M), h1]
      have hM_sq_ge2 : 2 ≤ M ^ 2 := by
        by_contra! hlt
        nlinarith [sq_nonneg (M ^ 2 - 2)]
      exact (Real.sqrt_le_sqrt hM_sq_ge2).trans_eq (Real.sqrt_sq hM_pos.le)
    have h1 := hquad_ge β₁ (Set.mem_insert _ _)
    have h2 := hquad_ge β₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    calc
      (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
      _ ≤ _ := mul_le_mul h1 h2 (Real.sqrt_nonneg 2) (le_trans (Real.sqrt_nonneg 2) h1)
  · refine hreal_case ?_ (by norm_num)
    have h6 : (6 : ℝ) <
        Real.sqrt (((3 : ℤ) : ℝ) ^ 2 - 4 * (((-7 : ℤ) : ℝ) - 2)) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have habs3 : |((3 : ℤ) : ℝ)| = 3 := by norm_num
    rw [habs3]; linarith
  · exfalso; refine hnot_cyc6 ⟨X ^ 2 + 4 * X + 1, ?_⟩
    dsimp [P4]; simp only [map_neg, map_ofNat]; ring
  · refine hreal_case ?_ (by norm_num)
    have h2 : (2 : ℝ) <
        Real.sqrt (((3 : ℤ) : ℝ) ^ 2 - 4 * (((3 : ℤ) : ℝ) - 2)) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have habs3 : |((3 : ℤ) : ℝ)| = 3 := by norm_num
    rw [habs3]; linarith
  · let t : ℝ := Real.sqrt 15
    let β₁ : ℂ := (3 + Complex.I * t) / 2
    let β₂ : ℂ := (3 - Complex.I * t) / 2
    have ht_sq : (t : ℂ) ^ 2 = 15 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [hfac_jouk β₁ β₂ (by dsimp [β₁, β₂]; push_cast; ring) (by
      dsimp [β₁, β₂]; calc ((3 + Complex.I * t) / 2) * ((3 - Complex.I * t) / 2)
          = (9 - Complex.I ^ 2 * (t : ℂ) ^ 2) / 4 := by ring
        _ = ((8 : ℤ) : ℂ) - 2 := by rw [Complex.I_sq, ht_sq]; norm_num)]
    have hnorm_sq : ∀ β ∈ ({β₁, β₂} : Set ℂ), ‖β‖ ^ 2 = 6 := by
      have hts : t ^ 2 = 15 := Real.sq_sqrt (by norm_num)
      rintro β (rfl | rfl)
      · have h2 : ‖(2 : ℂ) * β₁‖ ^ 2 = 24 := by
          have heq : (2 : ℂ) * β₁ = 3 + Complex.I * t := by dsimp [β₁]; ring
          rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp; nlinarith [hts]
        rw [norm_mul, Complex.norm_ofNat] at h2; nlinarith
      · have h2 : ‖(2 : ℂ) * β₂‖ ^ 2 = 24 := by
          have heq : (2 : ℂ) * β₂ = 3 - Complex.I * t := by dsimp [β₂]; ring
          rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp; nlinarith [hts]
        rw [norm_mul, Complex.norm_ofNat] at h2; nlinarith
    have hquad_ge : ∀ β ∈ ({β₁, β₂} : Set ℂ),
        Real.sqrt 2 ≤ (X ^ 2 + C β * X + 1 : ℂ[X]).mahlerMeasure := fun β hβ ↦ by
      obtain ⟨hM_ge1, hM_inv⟩ := norm_le_mahlerMeasure_add_inv_quadratic β
      set M := (X ^ 2 + C β * X + 1 : ℂ[X]).mahlerMeasure
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
      have hsq6 : 6 ≤ (M + M⁻¹) ^ 2 := by
        rw [← hnorm_sq β hβ]; exact pow_le_pow_left₀ (norm_nonneg β) hM_inv 2
      have hmul_sq : 6 * M ^ 2 ≤ (M ^ 2 + 1) ^ 2 := by
        have h1 : (M + M⁻¹) * M = M ^ 2 + 1 := by field_simp [hM_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_right hsq6 (sq_nonneg M), h1]
      have hM_sq_ge2 : 2 ≤ M ^ 2 := by
        by_contra! hlt
        nlinarith [sq_nonneg (M ^ 2 - 2)]
      exact (Real.sqrt_le_sqrt hM_sq_ge2).trans_eq (Real.sqrt_sq hM_pos.le)
    have h1 := hquad_ge β₁ (Set.mem_insert _ _)
    have h2 := hquad_ge β₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    calc
      (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
      _ ≤ _ := mul_le_mul h1 h2 (Real.sqrt_nonneg 2) (le_trans (Real.sqrt_nonneg 2) h1)

/-- **Theorem 5.1**: for $d \ge 2$ and any monic irreducible reciprocal
polynomial $P \in \mathbb{Z}[X]$ of degree $d$ with no cyclotomic factors and
$a_j \equiv 3 \pmod 5$ ($1 \le j \le d - 1$), $M(P) \ge 2^{3 / 7}$. -/
theorem mahlerMeasure_ge_of_mod_five_eq_three {d : ℕ} (hd : 2 ≤ d) {P : ℤ[X]} (hmon : P.Monic)
    (hirr : Irreducible P) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ 3 [ZMOD 5]) :
    (2 : ℝ) ^ (3 / 7 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have heven : Even d :=
    hdeg ▸ even_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec hnocyc
  have h2_37_lt_2 : (2 : ℝ) ^ (3 / 7 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  rcases le_or_gt 6 d with hd6 | hd_lt6
  · have hexp : (3 / 7 : ℝ) ≤ (d : ℝ) / (2 * (d : ℝ) + 2) := by
      have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd6
      rw [le_div_iff₀ (by positivity)]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans
      (mahlerMeasure_ge_of_mod_five_eq_three_deg_ge_six hd6 hmon hirr hrec hdeg hnocyc hcong)
  · obtain ⟨k, rfl⟩ := heven
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have hdeg2 : P.natDegree = 2 := hdeg
      have hP_quad := eq_quadratic_of_monic_reciprocal_natDegree_two hmon hrec hdeg2
      have hnc_quad : HasNoCyclotomicFactors (X ^ 2 + C (P.coeff 1) * X + 1) := hP_quad ▸ hnocyc
      have hquad := three_add_sqrt_five_div_two_le_mahlerMeasure_quadratic hnc_quad
      rw [← hP_quad] at hquad
      have hsqrt5_gt1 : 1 < Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    · have hdeg4 : P.natDegree = 4 := hdeg
      let a : ℤ := P.coeff 1
      let b : ℤ := P.coeff 2
      have hP_quart : P = X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C a * X + 1 := by
        have hc0 : P.coeff 0 = 1 := hrec.coeff_zero_eq_one hmon
        have hc3 : P.coeff 3 = a := by
          have hs := hrec.coeff_symm (j := 3) (by omega); rw [hdeg4] at hs; exact hs
        have hc4 : P.coeff 4 = 1 := by rw [← hdeg4, hmon.coeff_natDegree]
        ext n
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
        rcases n with _ | _ | _ | _ | _ | n
        · rw [hc0]; simp
        · simp [a]
        · simp [b]
        · rw [hc3]; simp
        · rw [hc4]; simp
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 5)]; simp
      by_contra! hlt
      have h2_37_lt_32 : (2 : ℝ) ^ (3 / 7 : ℝ) < 3 / 2 := by
        have hp7 : ((2 : ℝ) ^ (3 / 7 : ℝ)) ^ (7 : ℕ) < (3 / 2 : ℝ) ^ (7 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
          norm_num
        by_contra! hge
        exact not_le_of_gt hp7 (pow_le_pow_left₀ (by norm_num) hge 7)
      have hM_lt_32 : (P.map (Int.castRingHom ℂ)).mahlerMeasure < 3 / 2 := hlt.trans h2_37_lt_32
      let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
      have hPc_deg : Pc.natDegree = 4 := (hmon.natDegree_map (Int.castRingHom ℂ)).trans hdeg4
      have ha_abs : |(a : ℝ)| < 6 := by
        have hm1 := Pc.norm_coeff_le_choose_mul_mahlerMeasure 1
        have hc1 : ‖Pc.coeff 1‖ = |(a : ℝ)| := by
          dsimp [Pc, a]; rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
        rw [hc1, hPc_deg] at hm1; norm_num [Nat.choose] at hm1; linarith
      have hb_abs : |(b : ℝ)| < 9 := by
        have hm2 := Pc.norm_coeff_le_choose_mul_mahlerMeasure 2
        have hc2 : ‖Pc.coeff 2‖ = |(b : ℝ)| := by
          dsimp [Pc, b]; rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
        rw [hc2, hPc_deg] at hm2; norm_num [Nat.choose] at hm2; linarith
      have ha_int : -5 ≤ a ∧ a ≤ 5 := by
        obtain ⟨h1, h2⟩ := abs_lt.mp ha_abs
        have h1z : (-6 : ℤ) < a := by exact_mod_cast h1
        have h2z : a < 6 := by exact_mod_cast h2
        omega
      have hb_int : -8 ≤ b ∧ b ≤ 8 := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hb_abs
        have h1z : (-9 : ℤ) < b := by exact_mod_cast h1
        have h2z : b < 9 := by exact_mod_cast h2
        omega
      have ha_mod : a % 5 = 3 % 5 := hcong 1 le_rfl (by decide)
      have hb_mod : b % 5 = 3 % 5 := hcong 2 (by decide) (by decide)
      have ha_cases : a = -2 ∨ a = 3 := by omega
      have hb_cases : b = -7 ∨ b = -2 ∨ b = 3 ∨ b = 8 := by omega
      have hge2 := quartic_joukowsky_mahler_ge_two ha_cases hb_cases (hP_quart ▸ hnocyc)
      rw [← hP_quart] at hge2
      linarith

/-- **Theorem 5.2, degree-dependent form** (lines 1284–1315): for $d \ge 2$ and
any monic irreducible reciprocal polynomial $P \in \mathbb{Z}[X]$ of degree $d$ with no cyclotomic
factors and $a_j \equiv 3 \pmod m$ ($1 \le j \le d - 1$),
$M(P) \ge \min\{2, (m / 6)^{d / (d + 1)}\}$. -/
theorem mahlerMeasure_ge_min_of_mod_eq_three {m d : ℕ} (hd : 2 ≤ d) {P : ℤ[X]} (hmon : P.Monic)
    (hirr : Irreducible P) (hrec : IsReciprocal P) (hdeg : P.natDegree = d)
    (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ 3 [ZMOD (m : ℤ)]) :
    min 2 (((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1))) ≤
      (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have heven : Even d :=
    hdeg ▸ even_natDegree_of_monic_reciprocal_hasNoCyclotomicFactors hmon hrec hnocyc
  let A_Z : ℤ[X] := 1 + 2 * X - 2 * X ^ d - X ^ (d + 1)
  by_cases hresA : P.resultant A_Z = 0
  · exact (min_le_left _ _).trans
      (two_le_mahlerMeasure_of_resultant_auxPoly3A_eq_zero hd heven hmon hirr hrec hdeg hresA)
  · refine (min_le_right _ _).trans ?_
    obtain ⟨B, hA_eq⟩ := mod_three_auxPoly3A_cong hd hmon hrec hdeg hcong
    change A_Z = (1 - X) * P + C (m : ℤ) * ((X - 1) * B) at hA_eq
    have hm_dvd : (m : ℤ) ^ d ∣ P.resultant A_Z := by
      rw [← hdeg]; exact pow_dvd_resultant_of_sub_eq_mul hmon (m : ℤ) hA_eq
    have hgeA : (m : ℝ) ^ d ≤ ‖(P.map (Int.castRingHom ℂ)).resultant (auxPoly3A d)‖ := by
      have hmap : A_Z.map (Int.castRingHom ℂ) = auxPoly3A d := by simp [A_Z, auxPoly3A]
      rw [← hmap, norm_resultant_map_int_eq_abs]
      exact_mod_cast int_le_abs_of_dvd_ne_zero hm_dvd hresA
    let M : ℝ := (P.map (Int.castRingHom ℂ)).mahlerMeasure
    have hM_ge1 : 1 ≤ M := one_le_mahlerMeasure_of_ne_zero hmon.ne_zero
    have hpow_ineq : ((m : ℝ) / 6) ^ d ≤ M ^ (d + 1) := by
      have hbound : (m : ℝ) ^ d ≤ 6 ^ d * M ^ (d + 1) := by
        calc
          (m : ℝ) ^ d ≤ ‖(P.map (Int.castRingHom ℂ)).resultant (auxPoly3A d)‖ := hgeA
          _ ≤ (auxPoly3A d).circleSupNorm ^ P.natDegree * M ^ (auxPoly3A d).natDegree :=
            norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow hmon (auxPoly3A d)
          _ ≤ 6 ^ d * M ^ (d + 1) := by
            rw [hdeg]
            exact mul_le_mul (pow_le_pow_left₀ (circleSupNorm_nonneg _)
              (circleSupNorm_auxPoly3A_le d) d)
              (pow_le_pow_right₀ hM_ge1 (natDegree_auxPoly3A_le d))
              (pow_nonneg (by positivity) _) (by positivity)
      rw [div_pow, div_le_iff₀ (by positivity)]; linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_ineq (one_div_nonneg.mpr hd1_pos.le)
    rw [← Real.rpow_natCast ((m : ℝ) / 6) d, ← Real.rpow_mul (by positivity), mul_one_div,
      ← Real.rpow_natCast M (d + 1), ← Real.rpow_mul (by linarith), Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel hd1_pos.ne', Real.rpow_one] at hrpow
    exact hrpow

/-- Monotonicity comparison from Theorem 5.2 (line 1287): for $m \ge 7$ and
$d \ge 2$, $\min\{2, (m / 6)^{2 / 3}\} \le \min\{2, (m / 6)^{d / (d + 1)}\}$. -/
theorem min_two_div_six_two_thirds_le {m d : ℕ} (hm : 7 ≤ m) (hd : 2 ≤ d) :
    min (2 : ℝ) (((m : ℝ) / 6) ^ (2 / 3 : ℝ)) ≤
      min 2 (((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1))) := by
  refine min_le_min_left 2 ?_
  have hm6 : (1 : ℝ) ≤ (m : ℝ) / 6 := by
    have hmR : (7 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hexp : (2 / 3 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [le_div_iff₀ (by positivity)]; linarith
  exact Real.rpow_le_rpow_of_exponent_le hm6 hexp

/-- **Theorem 5.2** (lines 1284–1289): for $m \ge 7$, $d \ge 2$, and any monic
irreducible reciprocal polynomial $P \in \mathbb{Z}[X]$ of degree $d$ with no cyclotomic factors
and $a_j \equiv 3 \pmod m$ ($1 \le j \le d - 1$),
$\min\{2, (m / 6)^{2 / 3}\} \le \min\{2, (m / 6)^{d / (d + 1)}\} \le M(P)$. -/
theorem mahlerMeasure_ge_of_mod_ge_seven_eq_three {m d : ℕ} (hm : 7 ≤ m) (hd : 2 ≤ d)
    {P : ℤ[X]} (hmon : P.Monic) (hirr : Irreducible P) (hrec : IsReciprocal P)
    (hdeg : P.natDegree = d) (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → P.coeff j ≡ 3 [ZMOD (m : ℤ)]) :
    min (2 : ℝ) (((m : ℝ) / 6) ^ (2 / 3 : ℝ)) ≤
        min 2 (((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1))) ∧
      min 2 (((m : ℝ) / 6) ^ ((d : ℝ) / ((d : ℝ) + 1))) ≤
        (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
  ⟨min_two_div_six_two_thirds_le hm hd,
    mahlerMeasure_ge_min_of_mod_eq_three hd hmon hirr hrec hdeg hnocyc hcong⟩

/-! ### Packaged `singleResidueClass` Interfaces for Theorem 1.2 -/

/-- Uniform $r = 2$ bound on $\mathscr{P}_{m, 2}$ (`singleResidueClass m 2`) for $m \ge 2$. -/
theorem singleResidueClass_two_mahlerMeasure_ge {m : ℕ} (hm : 2 ≤ m) {P : ℤ[X]}
    (hP : P ∈ singleResidueClass m 2) :
    Real.exp ((3 / 19 : ℝ) * (Real.log 2 / 2 - (Real.log (19 / 2) + 1) / 17)) ≤
      intMahlerMeasure P := by
  rw [intMahlerMeasure_eq]
  rcases mem_singleResidueClass_iff.mp hP with ⟨hcP, hcong⟩
  have hnc := hasNoCyclotomicFactors_of_mem_classP hcP
  rcases mem_classP_iff.mp hcP with ⟨hmon, -, hrec, -, hd⟩
  exact mahlerMeasure_ge_exp_of_mod_eq_two hm hd hmon hrec rfl hcong hnc

/-- Degree-dependent and uniform $r = 2$ bounds on $\mathscr{P}_{m, 2}$ for $m \ge 5$. -/
theorem singleResidueClass_two_mahlerMeasure_ge_div_four {m : ℕ} (hm : 5 ≤ m) {P : ℤ[X]}
    (hP : P ∈ singleResidueClass m 2) :
    ((m : ℝ) / 4) ^ (2 / 3 : ℝ) ≤
        ((m : ℝ) / 4) ^ ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) ∧
      ((m : ℝ) / 4) ^ ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) ≤ intMahlerMeasure P := by
  rw [intMahlerMeasure_eq]
  rcases mem_singleResidueClass_iff.mp hP with ⟨hcP, hcong⟩
  have hnc := hasNoCyclotomicFactors_of_mem_classP hcP
  rcases mem_classP_iff.mp hcP with ⟨hmon, -, hrec, -, hd⟩
  have hm4 : (1 : ℝ) ≤ (m : ℝ) / 4 := by
    have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hexp : (2 / 3 : ℝ) ≤ (P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1) := by
    have hdR : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    rw [le_div_iff₀ (by positivity)]; linarith
  exact ⟨Real.rpow_le_rpow_of_exponent_le hm4 hexp,
    mahlerMeasure_ge_div_four_rpow_of_mod_eq_two hd hmon hrec rfl hcong hnc⟩

/-- Uniform $r = 3, m = 5$ bound $2^{3 / 7} \le M(P)$ on $\mathscr{P}_{5, 3}$. -/
theorem singleResidueClass_five_three_mahlerMeasure_ge {P : ℤ[X]}
    (hP : P ∈ singleResidueClass 5 3) :
    (2 : ℝ) ^ (3 / 7 : ℝ) ≤ intMahlerMeasure P := by
  rw [intMahlerMeasure_eq]
  rcases mem_singleResidueClass_iff.mp hP with ⟨hcP, hcong⟩
  have hnc := hasNoCyclotomicFactors_of_mem_classP hcP
  rcases mem_classP_iff.mp hcP with ⟨hmon, hirr, hrec, -, hd⟩
  exact mahlerMeasure_ge_of_mod_five_eq_three hd hmon hirr hrec rfl hnc hcong

/-- Degree-dependent and uniform $r = 3, m \ge 7$ bounds on $\mathscr{P}_{m, 3}$. -/
theorem singleResidueClass_three_mahlerMeasure_ge {m : ℕ} (hm : 7 ≤ m) {P : ℤ[X]}
    (hP : P ∈ singleResidueClass m 3) :
    min (2 : ℝ) (((m : ℝ) / 6) ^ (2 / 3 : ℝ)) ≤
        min 2 (((m : ℝ) / 6) ^ ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1))) ∧
      min 2 (((m : ℝ) / 6) ^ ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1))) ≤
        intMahlerMeasure P := by
  rw [intMahlerMeasure_eq]
  rcases mem_singleResidueClass_iff.mp hP with ⟨hcP, hcong⟩
  have hnc := hasNoCyclotomicFactors_of_mem_classP hcP
  rcases mem_classP_iff.mp hcP with ⟨hmon, hirr, hrec, -, hd⟩
  exact mahlerMeasure_ge_of_mod_ge_seven_eq_three hm hd hmon hirr hrec rfl hnc hcong

end Papers.arxiv_2610_33631
