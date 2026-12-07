module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Kumar Rathie, Feng Qi, Dongkyu Lim,
   "Extensions of several famous combinatorial identities via hypergeometric functions",
   arXiv:2608.05192 (v2), https://arxiv.org/abs/2608.05192. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05192.KummerRelatives

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Section 1.4 Four Classical Combinatorial Identities

This module formalizes the four classical combinatorial identities reviewed in Section 1.4 of
Rathie, Qi, and Lim (`arXiv:2608.05192v2`):

1. **Knuth's old sum / Reed–Dawson identity `(1.18)`** (`knuth_old_sum_even`, `knuth_old_sum_odd`,
   `knuth_old_sum`).
2. **Riordan's combinatorial identity `(1.19)`** (`riordan_identity_even`, `riordan_identity_odd`,
   `riordan_identity`).
3. **Gould's combinatorial identity `(1.20)`** (`gould_identity`).
4. **Touchard's combinatorial identity `(1.21)`** (`touchard_identity`).
-/

@[expose] public section

namespace Papers.arxiv_2608_05192

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology Real

/-! ### 1. Knuth's Old Sum (`(1.18)`) -/

/-- **Knuth's old sum (even case)** `(1.18)`:
`∑_{k=0}^{2ν} (-1)^k / 2^k * C(2ν, k) * C(2k, k) = 1 / 2^{2ν} * C(2ν, ν) = (1/2)_ν / (1)_ν`. -/
theorem knuth_old_sum_even (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) =
      (ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1 := by
  have ha : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk := terminating_2F1_two_even ha ν
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, show 2 * (1 / 2 : ℂ) = 1 by norm_num,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν) ![1] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at hk
  rw [← hk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [choose_eq_ascPochhammer (2 * ν) k, centralBinom_eq_ascPochhammer k, ascPochhammer_eval_one]
  push_cast
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [← pow_add, show k + k = 2 * k by omega]
  rw [hpow2]
  field_simp [hk_ne, hpow_ne]
  rw [← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

/-- **Knuth's old sum (odd case)** `(1.18)`:
`∑_{k=0}^{2ν + 1} (-1)^k / 2^k * C(2ν + 1, k) * C(2k, k) = 0`. -/
theorem knuth_old_sum_odd (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) = 0 := by
  have ha : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk := terminating_2F1_two_odd ha ν
  rw [show 2 * (1 / 2 : ℂ) = 1 by norm_num,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν + 1) ![1] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at hk
  rw [← hk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [choose_eq_ascPochhammer (2 * ν + 1) k, centralBinom_eq_ascPochhammer k,
    ascPochhammer_eval_one]
  push_cast
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [← pow_add, show k + k = 2 * k by omega]
  rw [hpow2]
  field_simp [hk_ne, hpow_ne]
  rw [← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

/-- **Knuth's old sum** `(1.18)` for arbitrary `n : ℕ`. -/
theorem knuth_old_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (n.choose k : ℂ) * ((2 * k).choose k : ℂ) =
      if Even n then
        (ascPochhammer ℂ (n / 2)).eval (1 / 2) / (ascPochhammer ℂ (n / 2)).eval 1
      else 0 := by
  by_cases he : Even n
  · obtain ⟨ν, rfl⟩ := he
    have hev : Even (2 * ν) := Even.mul_right even_two ν
    rw [← two_mul]
    simp only [hev, ↓reduceIte, Nat.mul_div_right ν (by omega : 0 < 2)]
    exact knuth_old_sum_even ν
  · obtain ⟨ν, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hnot : ¬ Even (2 * ν + 1) := Nat.not_even_two_mul_add_one ν
    simp only [hnot, ↓reduceIte]
    exact knuth_old_sum_odd ν

/-! ### 2. Riordan's Combinatorial Identity (`(1.19)`) -/

/-- **Riordan's combinatorial identity (even case)** `(1.19)`:
`∑_{k=0}^{2ν} (-1)^k / 2^k * C(2ν + 1, k + 1) * C(2k, k) = (3/2)_ν / (1)_ν`. -/
theorem riordan_identity_even (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν + 1).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      (ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1 := by
  have ha : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + 1 + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr := rathie_nagar_2F1_plus_one_even ha ν
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, show 2 * (1 / 2 : ℂ) + 1 = 2 by norm_num,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν) ![2] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at hr
  have hpoch_32 : (ascPochhammer ℂ ν).eval (3 / 2) =
      (2 * (ν : ℂ) + 1) * (ascPochhammer ℂ ν).eval (1 / 2) := by
    have h1 := Hypergeometric.ascPochhammer_eval_succ_left ν (1 / 2 : ℂ)
    have h2 := ascPochhammer_succ_eval ν (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h1
    linear_combination 2 * h2 - 2 * h1
  rw [hpoch_32, mul_div_assoc, ← hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [choose_succ_eq_ascPochhammer (2 * ν) k, centralBinom_eq_ascPochhammer k,
    ascPochhammer_eval_one, ascPochhammer_eval_two]
  push_cast
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [← pow_add, show k + k = 2 * k by omega]
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [hpow2]
  field_simp [hk_ne, hk1_ne, hpow_ne]
  rw [hsign, one_mul]

/-- **Riordan's combinatorial identity (odd case)** `(1.19)`:
`∑_{k=0}^{2ν + 1} (-1)^k / 2^k * C(2ν + 2, k + 1) * C(2k, k) = (3/2)_ν / (1)_ν`. -/
theorem riordan_identity_odd (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν + 2).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      (ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1 := by
  have ha : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + 1 + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr := rathie_nagar_2F1_plus_one_odd ha ν
  rw [show (1 / 2 : ℂ) + 3 / 2 = 2 by norm_num, show 2 * (1 / 2 : ℂ) + 1 = 2 by norm_num,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν + 1) ![2] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at hr
  have hpoch_2 : (ascPochhammer ℂ ν).eval 2 = ((ν : ℂ) + 1) * (ascPochhammer ℂ ν).eval 1 := by
    rw [ascPochhammer_eval_two, ascPochhammer_eval_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
  rw [hpoch_2] at hr
  have hvn1 : (ν : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ν
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hr' : (ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1 =
      (2 * (ν : ℂ) + 2) *
        ∑ x ∈ range (2 * ν + 1 + 1), Hypergeometric.generalizedCoeff
          ![-(2 * (ν : ℂ) + 1), 1 / 2] ![2] 2 x := by
    rw [hr]
    field_simp [hvn1, h2_ne]
  rw [hr', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show 2 * ν + 2 = (2 * ν + 1) + 1 by omega, choose_succ_eq_ascPochhammer (2 * ν + 1) k,
    centralBinom_eq_ascPochhammer k, ascPochhammer_eval_one, ascPochhammer_eval_two]
  push_cast
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [← pow_add, show k + k = 2 * k by omega]
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [hpow2]
  field_simp [hk_ne, hk1_ne, hpow_ne]
  rw [hsign]
  ring

/-- **Riordan's combinatorial identity** `(1.19)` for arbitrary `n : ℕ`. -/
theorem riordan_identity (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((n + 1).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      (ascPochhammer ℂ (n / 2)).eval (3 / 2) / (ascPochhammer ℂ (n / 2)).eval 1 := by
  by_cases he : Even n
  · obtain ⟨ν, rfl⟩ := he
    rw [← two_mul, Nat.mul_div_right ν (by omega : 0 < 2)]
    exact riordan_identity_even ν
  · obtain ⟨ν, rfl⟩ := Nat.not_even_iff_odd.mp he
    rw [show (2 * ν + 1) / 2 = ν by omega]
    exact riordan_identity_odd ν

/-! ### 3. Gould's and Touchard's Combinatorial Identities (`(1.20)`–`(1.21)`) -/

private lemma complex_gamma_one_half_eq_sqrt_pi :
    Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

/-- **Gould's combinatorial identity** `(1.20)`: for `n : ℕ`,
`∑_{k=0}^{⌊n/2⌋} 1 / 2^{2k} * C(n, 2k) * C(2k, k) = 1 / 2^n * C(2n, n) = 2^n * (1/2)_n / (1)_n`. -/
theorem gould_identity (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) =
      (2 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval 1) := by
  have hc : ∀ m : ℕ, (1 : ℂ) + m ≠ 0 := fun m heq ↦
    Nat.succ_ne_zero m (by exact_mod_cast (show (m : ℂ) + 1 = 0 by linear_combination heq))
  have hcab : 0 < ((1 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2)).re := by
    have h1 : (1 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) + 1 / 2 := by ring
    rw [h1]
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg := gauss_first_summation_generalized hc hcab
  rw [show (1 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) + 1 / 2 by ring,
    show (1 : ℂ) - (-((n : ℂ) / 2)) = (n : ℂ) / 2 + 1 by ring,
    show (1 : ℂ) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) / 2 + 1 / 2 by ring,
    Complex.Gamma_one, one_mul] at hg
  have h_eq : Hypergeometric.generalized ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2] ![1] 1 =
      ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) := by
    have hzero : ∀ k : ℕ, n / 2 < k →
        Hypergeometric.generalizedCoeff ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2] ![1] 1 k = 0 := by
      intro k hk
      simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
      have hdup := ascPochhammer_duplication (-((n : ℂ) / 2)) k
      rw [show (2 : ℂ) * (-((n : ℂ) / 2)) = -(n : ℂ) by ring] at hdup
      have hpow_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hprod : (ascPochhammer ℂ k).eval (-((n : ℂ) / 2)) *
          (ascPochhammer ℂ k).eval (-((n : ℂ) / 2) + 1 / 2) =
          (ascPochhammer ℂ (2 * k)).eval (-(n : ℂ)) / (2 : ℂ) ^ (2 * k) := by
        rw [eq_div_iff hpow_ne]; linear_combination hdup
      rw [hprod]
      have h0 : (ascPochhammer ℂ (2 * k)).eval (-(n : ℂ)) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]
        refine ⟨n, by omega, ?_⟩
        ring
      simp [h0]
    rw [Hypergeometric.generalized_def,
      tsum_eq_sum (s := range (n / 2 + 1)) (fun k hk ↦ hzero k (by simp at hk; omega))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    rw [choose_two_mul_eq_ascPochhammer n k, centralBinom_eq_ascPochhammer k,
      ascPochhammer_eval_one]
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hpow_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hhalf_ne : (ascPochhammer ℂ k).eval (1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    field_simp [hk_ne, hpow_ne, hhalf_ne]
  have hGn : ∀ m : ℕ, Complex.Gamma ((m : ℂ) + 1 / 2) =
      (ascPochhammer ℂ m).eval (1 / 2) * Complex.Gamma (1 / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, show (m : ℂ) + 1 + 1 / 2 = ((m : ℂ) + 1 / 2) + 1 by ring,
        Complex.Gamma_add_one _ (fun h0 ↦ by
          have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]),
        ih, ascPochhammer_succ_eval]
      ring
  rw [← h_eq, hg]
  have hleg : Complex.Gamma ((n : ℂ) / 2 + 1 / 2) * Complex.Gamma ((n : ℂ) / 2 + 1) =
      Complex.Gamma ((n : ℂ) + 1) * (2 : ℂ) ^ (-(n : ℂ)) * Real.sqrt Real.pi := by
    have h := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) / 2 + 1 / 2)
    rw [show (n : ℂ) / 2 + 1 / 2 + 1 / 2 = (n : ℂ) / 2 + 1 by ring,
      show 2 * ((n : ℂ) / 2 + 1 / 2) = (n : ℂ) + 1 by ring,
      show 1 - ((n : ℂ) + 1) = -(n : ℂ) by ring] at h
    exact h
  have hGn1 : Complex.Gamma ((n : ℂ) + 1) = (n ! : ℂ) := Complex.Gamma_nat_eq_factorial n
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hcpow : (2 : ℂ) ^ (-(n : ℂ)) = ((2 : ℂ) ^ n)⁻¹ := by
    rw [Complex.cpow_neg, Complex.cpow_natCast]
  have hpow_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hGn n, complex_gamma_one_half_eq_sqrt_pi, mul_comm (Complex.Gamma ((n : ℂ) / 2 + 1)),
    hleg, hGn1, hcpow, ascPochhammer_eval_one]
  field_simp [hsqrt_ne, hn_ne, hpow_ne]

/-- **Touchard's combinatorial identity** `(1.21)`: for `n : ℕ`,
`∑_{k=0}^{⌊n/2⌋} C(n, 2k) * C_k / 2^{2k} = C_{n+1} / 2^n = 2^n * (3/2)_n / (3)_n`. -/
theorem touchard_identity (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * ((catalan k : ℂ) / (2 : ℂ) ^ (2 * k)) =
      (2 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval 3) := by
  have hc : ∀ m : ℕ, (2 : ℂ) + m ≠ 0 := fun m heq ↦
    Nat.succ_ne_zero (m + 1) (by
      exact_mod_cast (show (m : ℂ) + 2 = 0 by linear_combination heq))
  have hcab : 0 < ((2 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2)).re := by
    have h1 : (2 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) + 3 / 2 := by ring
    rw [h1]
    simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg := gauss_first_summation_generalized hc hcab
  rw [show (2 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) + 3 / 2 by ring,
    show (2 : ℂ) - (-((n : ℂ) / 2)) = (n : ℂ) / 2 + 2 by ring,
    show (2 : ℂ) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) / 2 + 3 / 2 by ring] at hg
  have h_eq : Hypergeometric.generalized ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2] ![2] 1 =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * ((catalan k : ℂ) / (2 : ℂ) ^ (2 * k)) := by
    have hzero : ∀ k : ℕ, n / 2 < k →
        Hypergeometric.generalizedCoeff ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2] ![2] 1 k = 0 := by
      intro k hk
      simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
      have hdup := ascPochhammer_duplication (-((n : ℂ) / 2)) k
      rw [show (2 : ℂ) * (-((n : ℂ) / 2)) = -(n : ℂ) by ring] at hdup
      have hpow_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hprod : (ascPochhammer ℂ k).eval (-((n : ℂ) / 2)) *
          (ascPochhammer ℂ k).eval (-((n : ℂ) / 2) + 1 / 2) =
          (ascPochhammer ℂ (2 * k)).eval (-(n : ℂ)) / (2 : ℂ) ^ (2 * k) := by
        rw [eq_div_iff hpow_ne]; linear_combination hdup
      rw [hprod]
      have h0 : (ascPochhammer ℂ (2 * k)).eval (-(n : ℂ)) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]; refine ⟨n, by omega, ?_⟩; ring
      simp [h0]
    rw [Hypergeometric.generalized_def,
      tsum_eq_sum (s := range (n / 2 + 1)) (fun k hk ↦ hzero k (by simp at hk; omega))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    rw [choose_two_mul_eq_ascPochhammer n k, catalan_eq_ascPochhammer k, ascPochhammer_eval_one,
      ascPochhammer_eval_two]
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_ne : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hpow_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hhalf_ne : (ascPochhammer ℂ k).eval (1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    field_simp [hk_ne, hk1_ne, hpow_ne, hhalf_ne]
  have hGn : ∀ m : ℕ, Complex.Gamma ((m : ℂ) + 3 / 2) =
      (ascPochhammer ℂ m).eval (3 / 2) * Complex.Gamma (3 / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, show (m : ℂ) + 1 + 3 / 2 = ((m : ℂ) + 3 / 2) + 1 by ring,
        Complex.Gamma_add_one _ (fun h0 ↦ by
          have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]),
        ih, ascPochhammer_succ_eval]
      ring
  rw [← h_eq, hg]
  have hG2 : Complex.Gamma 2 = 1 := by norm_num
  have hG32 : Complex.Gamma (3 / 2) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      complex_gamma_one_half_eq_sqrt_pi]
  have hleg : Complex.Gamma ((n : ℂ) / 2 + 3 / 2) * Complex.Gamma ((n : ℂ) / 2 + 2) =
      Complex.Gamma ((n : ℂ) + 3) * (2 : ℂ) ^ (-((n : ℂ) + 2)) * Real.sqrt Real.pi := by
    have h := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) / 2 + 3 / 2)
    rw [show (n : ℂ) / 2 + 3 / 2 + 1 / 2 = (n : ℂ) / 2 + 2 by ring,
      show 2 * ((n : ℂ) / 2 + 3 / 2) = (n : ℂ) + 3 by ring,
      show 1 - ((n : ℂ) + 3) = -((n : ℂ) + 2) by ring] at h
    exact h
  have hGn3 : Complex.Gamma ((n : ℂ) + 3) = ((n + 2)! : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial (n + 2)
    rw [show ((n + 2 : ℕ) : ℂ) + 1 = (n : ℂ) + 3 by push_cast; ring] at h
    exact h
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hn2_ne : ((n + 2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero
  have hcpow : (2 : ℂ) ^ (-((n : ℂ) + 2)) = ((2 : ℂ) ^ (n + 2))⁻¹ := by
    rw [Complex.cpow_neg, ← Nat.cast_ofNat (n := 2), ← Nat.cast_add, Complex.cpow_natCast]
  have hpow2 : (2 : ℂ) ^ (n + 2) = (2 : ℂ) ^ n * 4 := by rw [pow_add]; norm_num
  have hpow_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hG2, hGn, hG32, mul_comm (Complex.Gamma ((n : ℂ) / 2 + 2)), hleg, hGn3, hcpow,
    hpow2, ascPochhammer_eval_three]
  field_simp [hsqrt_ne, hn2_ne, hpow_ne]
  ring

end

end Papers.arxiv_2608_05192
