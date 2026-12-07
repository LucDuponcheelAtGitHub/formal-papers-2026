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

public import Papers.arxiv_2608_05192.KummerExtension

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Section 4: Extensions of Four Famous Combinatorial Identities

This module formalizes Section 4 (Subsections 4.1–4.4) of Rathie, Qi, and Lim
(`arXiv:2608.05192v2`):

1. **Theorem 4.1 (`extended_knuth_sum`, Eq. `(4.1)`)** and **Remark 4.1**: Extension of Knuth's old
   sum `(1.18)` with parameter `d ∉ ℤ_0^-`, together with its `d → ∞` limit and `d = 1` case.
2. **Theorem 4.2 (`extended_riordan_identity`, Eq. `(4.2)`)** and **Remarks 4.2–4.3**: Extension
   of Riordan's combinatorial identity `(1.19)`, together with its `d = 1` and `d = 2` cases.
3. **Theorem 4.3 (`extended_gould_identity`, Eq. `(4.3)`)** and **Remark 4.4**: Extension of
   Gould's combinatorial identity `(1.20)`, together with its `d → ∞` limit and `d = 1` case.
4. **Theorem 4.4 (`extended_touchard_identity`, Eq. `(4.4)`)** and **Remark 4.5**: Extension of
   Touchard's combinatorial identity `(1.21)`, together with its `d = 1` case.
-/

@[expose] public section

namespace Papers.arxiv_2608_05192

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology Real

/-! ### 1. Section 4.1: Extension of Knuth's Old Sum (`(4.1)` and Remark 4.1) -/

private lemma tendsto_inv_ofReal_atTop' :
    Tendsto (fun d : ℝ ↦ ((d : ℂ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℝ ↦ ((d⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  simpa using h

private lemma ringChoose_ratio_eq_ascPochhammer_div {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (k : ℕ) :
    Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k =
      (ascPochhammer ℂ k).eval (d + 1) / (ascPochhammer ℂ k).eval d := by
  rw [ringChoose_add_eq_ascPochhammer d k, ringChoose_add_sub_one_eq_ascPochhammer d k,
    ascPochhammer_eval_one]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact hd m (by linear_combination hm)
  field_simp [hk_ne, hdk]

/-- **Theorem 4.1 (even case, Eq. `(4.1)`)**: For `d ∉ ℤ_0^-` and `ν : ℕ`,
`∑_{k=0}^{2ν} (-1)^k / 2^k * C(2ν, k) * C(2k, k) * (C(k + d, k) / C(k + d - 1, k))`
`= ((1/2)_ν / (1)_ν) * (1 + 2ν / d)`. -/
theorem extended_knuth_sum_even {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      ((ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1) *
        (1 + 2 * (ν : ℂ) / d) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hsum_eq : ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      Hypergeometric.generalized ![-(2 * ν : ℂ), 1 / 2, d + 1] ![1, d] 2 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν) ![1, d] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [choose_eq_ascPochhammer (2 * ν) k, centralBinom_eq_ascPochhammer k,
      ringChoose_ratio_eq_ascPochhammer_div hd k, ascPochhammer_eval_one]
    push_cast
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hd m (by linear_combination hm)
    have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow2 : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
      rw [← pow_add, show k + k = 2 * k by omega]
    rw [hpow2]
    field_simp [hk_ne, hdk, hpow_ne]
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]
  rw [hsum_eq]
  have ha_half : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have ht := terminating_3F2_two_even ha_half hd ν
  rw [show 2 * (1 / 2 : ℂ) = 1 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num] at ht
  rw [ht]
  have hd_half : ∀ m : ℕ, (d / 2) + m ≠ 0 := fun m heq ↦ by
    apply hd (2 * m); push_cast; linear_combination 2 * heq
  have hdiv := ascPochhammer_succ_div hd_half ν
  rw [show d / 2 + 1 = 1 + d / 2 by ring] at hdiv
  rw [hdiv]
  have hcoeff : 1 + (ν : ℂ) / (d / 2) = 1 + 2 * (ν : ℂ) / d := by
    field_simp [hd0]
  rw [hcoeff]

/-- **Theorem 4.1 (odd case, Eq. `(4.1)`)**: For `d ∉ ℤ_0^-` and `ν : ℕ`,
`∑_{k=0}^{2ν + 1} (-1)^k / 2^k * C(2ν + 1, k) * C(2k, k) * (C(k + d, k) / C(k + d - 1, k))`
`= -(1 / d) * ((3/2)_ν / (1)_ν)`. -/
theorem extended_knuth_sum_odd {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      -(1 / d) * ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1) := by
  have ha_half : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have ht := terminating_3F2_two_odd ha_half hd ν
  rw [show 2 * (1 / 2 : ℂ) = 1 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν + 1) ![1, d] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [choose_eq_ascPochhammer (2 * ν + 1) k, centralBinom_eq_ascPochhammer k,
    ringChoose_ratio_eq_ascPochhammer_div hd k, ascPochhammer_eval_one]
  push_cast
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact hd m (by linear_combination hm)
  have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [← pow_add, show k + k = 2 * k by omega]
  rw [hpow2]
  field_simp [hk_ne, hdk, hpow_ne]
  rw [← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

/-- **Theorem 4.1 (combined form, Eq. `(4.1)`)**: For `d ∉ ℤ_0^-` and `n : ℕ`,
evaluates `∑_{k=0}^{n} (-1)^k / 2^k * C(n, k) * C(2k, k) * (C(k + d, k) / C(k + d - 1, k))`
according to the parity of `n`. -/
theorem extended_knuth_sum {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (n.choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      if Even n then
        ((ascPochhammer ℂ (n / 2)).eval (1 / 2) / (ascPochhammer ℂ (n / 2)).eval 1) *
          (1 + 2 * ((n / 2 : ℕ) : ℂ) / d)
      else
        -(1 / d) *
          ((ascPochhammer ℂ (n / 2)).eval (3 / 2) / (ascPochhammer ℂ (n / 2)).eval 1) := by
  by_cases he : Even n
  · obtain ⟨ν, rfl⟩ := he
    have hev : Even (2 * ν) := Even.mul_right even_two ν
    rw [← two_mul]
    simp only [hev, ↓reduceIte, Nat.mul_div_right ν (by omega : 0 < 2)]
    exact extended_knuth_sum_even hd ν
  · obtain ⟨ν, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hnot : ¬ Even (2 * ν + 1) := Nat.not_even_two_mul_add_one ν
    simp only [hnot, ↓reduceIte, Nat.mul_add_div (by omega : 0 < 2),
      Nat.div_eq_of_lt (by omega : 1 < 2), add_zero]
    exact extended_knuth_sum_odd hd ν

/-- **Remark 4.1 (limit `d → ∞`, even case)**: Recovers Knuth's old sum `(1.18)`. -/
theorem tendsto_extended_knuth_sum_even_atTop (ν : ℕ) :
    Tendsto (fun d : ℝ ↦
        ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
          ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) *
          (Ring.choose ((k : ℂ) + (d : ℂ)) k / Ring.choose ((k : ℂ) + (d : ℂ) - 1) k))
      atTop (𝓝 ((ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1)) := by
  have hlim : Tendsto (fun d : ℝ ↦
      ((ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1) *
        (1 + 2 * (ν : ℂ) * ((d : ℂ))⁻¹))
      atTop (𝓝 ((ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1)) := by
    have h1 : Tendsto (fun d : ℝ ↦ 2 * (ν : ℂ) * ((d : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := 2 * (ν : ℂ))).mul tendsto_inv_ofReal_atTop'
    have h2 : Tendsto (fun d : ℝ ↦ 1 + 2 * (ν : ℂ) * ((d : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add h1
    have h3 := (tendsto_const_nhds
      (x := (ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1)).mul h2
    rw [mul_one] at h3
    exact h3
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ m : ℕ, (d : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [extended_knuth_sum_even hd ν]
  simp [div_eq_mul_inv]

/-- **Remark 4.1 (limit `d → ∞`, odd case)**: Recovers Knuth's old sum `(1.18)`. -/
theorem tendsto_extended_knuth_sum_odd_atTop (ν : ℕ) :
    Tendsto (fun d : ℝ ↦
        ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
          ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) *
          (Ring.choose ((k : ℂ) + (d : ℂ)) k / Ring.choose ((k : ℂ) + (d : ℂ) - 1) k))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℝ ↦
      -((d : ℂ))⁻¹ * ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1))
      atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using tendsto_inv_ofReal_atTop'.neg.mul_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ m : ℕ, (d : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [extended_knuth_sum_odd hd ν]
  ring

private lemma ringChoose_ratio_one (k : ℕ) :
    Ring.choose ((k : ℂ) + 1) k / Ring.choose ((k : ℂ) + 1 - 1) k = (k : ℂ) + 1 := by
  have hd : ∀ m : ℕ, (1 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [ringChoose_ratio_eq_ascPochhammer_div hd k, show (1 : ℂ) + 1 = 2 by norm_num,
    ascPochhammer_eval_two, ascPochhammer_eval_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk_ne]

/-- **Remark 4.1 (`d = 1`, even case)**:
`∑_{k=0}^{2ν} (-1)^k (k + 1) / 2^k * C(2ν, k) * C(2k, k) = (3/2)_ν / (1)_ν`. -/
theorem extended_knuth_sum_one_even (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k * ((k : ℂ) + 1) / (2 : ℂ) ^ k *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) =
      (ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1 := by
  have hd : ∀ m : ℕ, (1 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := extended_knuth_sum_even hd ν
  have hpoch_32 : (ascPochhammer ℂ ν).eval (3 / 2) =
      (2 * (ν : ℂ) + 1) * (ascPochhammer ℂ ν).eval (1 / 2) := by
    have h1 := Hypergeometric.ascPochhammer_eval_succ_left ν (1 / 2 : ℂ)
    have h2 := ascPochhammer_succ_eval ν (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h1
    linear_combination 2 * h2 - 2 * h1
  rw [div_one, mul_comm _ (1 + 2 * (ν : ℂ)),
    show 1 + 2 * (ν : ℂ) = 2 * (ν : ℂ) + 1 by ring, ← mul_div_assoc, ← hpoch_32] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ringChoose_ratio_one k]
  ring

/-- **Remark 4.1 (`d = 1`, odd case)**:
`∑_{k=0}^{2ν + 1} (-1)^k (k + 1) / 2^k * C(2ν + 1, k) * C(2k, k) = -(3/2)_ν / (1)_ν`. -/
theorem extended_knuth_sum_one_odd (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k * ((k : ℂ) + 1) / (2 : ℂ) ^ k *
        ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) =
      -((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1) := by
  have hd : ∀ m : ℕ, (1 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := extended_knuth_sum_odd hd ν
  rw [div_one, neg_one_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ringChoose_ratio_one k]
  ring

/-! ### 2. Section 4.2: Extension of Riordan's Combinatorial Identity (`(4.2)` and Remarks 4.2–4.3)
-/

private lemma riordan_term_to_3F2_coeff {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n k : ℕ) :
    (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((n + 1).choose (k + 1) : ℂ) / Ring.choose ((k : ℂ) + d) (k + 1)) *
        (Ring.choose ((k : ℂ) + d + 1) (k + 1) / (((k + 2).choose (k + 1) : ℂ))) *
        ((2 * k).choose k : ℂ) =
      ((n : ℂ) + 1) * (d + 1) / (2 * d) *
        Hypergeometric.generalizedCoeff ![-(n : ℂ), 1 / 2, d + 2] ![3, d + 1] 2 k := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hd1 : d + 1 ≠ 0 := by simpa using hd 1
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hch_k2 : (((k + 2).choose (k + 1) : ℕ) : ℂ) = (k : ℂ) + 2 := by
    have h1 : (k + 2).choose (k + 1) = k + 2 := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_self_right]
    exact_mod_cast h1
  rw [show (k : ℂ) + d + 1 = (k : ℂ) + (d + 1) by ring,
    choose_succ_eq_ascPochhammer n k, ringChoose_add_succ_eq_ascPochhammer d k,
    ringChoose_add_succ_eq_ascPochhammer (d + 1) k, hch_k2, centralBinom_eq_ascPochhammer k,
    ascPochhammer_eval_one, ascPochhammer_eval_two, ascPochhammer_eval_three]
  rw [show d + 1 + 1 = d + 2 by ring]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hk2_lin : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  have hdk1 : (ascPochhammer ℂ k).eval (d + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    apply hd (m + 1); push_cast; linear_combination hm
  have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [← pow_add, show k + k = 2 * k by omega]
  have hfac2 : (((k + 2)! : ℕ) : ℂ) = ((k + 1)! : ℂ) * ((k : ℂ) + 2) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hpow2, hfac2]
  field_simp [hd0, hd1, hk_ne, hk1_ne, hk2_lin, hdk1, hpow_ne]
  have hneg : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hneg, one_mul]

/-- **Theorem 4.2 (even case, Eq. `(4.2)`)**: For `d ∉ ℤ_0^-` and `ν : ℕ`,
evaluates the extended Riordan sum at `n = 2ν`. -/
theorem extended_riordan_identity_even {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((2 * ν + 1).choose (k + 1) : ℂ) / Ring.choose ((k : ℂ) + d) (k + 1)) *
        (Ring.choose ((k : ℂ) + d + 1) (k + 1) / (((k + 2).choose (k + 1) : ℂ))) *
        ((2 * k).choose k : ℂ) =
      ((2 * (ν : ℂ) + 1) * (d + 1) / (2 * d)) *
        (1 + 2 * (ν : ℂ) / 3 * ((2 * d + 1) / (d + 1))) *
        ((ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 2) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hd1 : ∀ m : ℕ, (d + 1) + m ≠ 0 := fun m heq ↦ by
    apply hd (m + 1); push_cast; linear_combination heq
  have ha : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + 2 + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have haw := awad_3F2_even ha hd1 ν
  rw [show 2 * (1 / 2 : ℂ) + 2 = 3 by norm_num, show (1 / 2 : ℂ) + 3 / 2 = 2 by norm_num,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, show (d + 1) + 1 = d + 2 by ring,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν) ![3, d + 1] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at haw
  have hsum : ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((2 * ν + 1).choose (k + 1) : ℂ) / Ring.choose ((k : ℂ) + d) (k + 1)) *
        (Ring.choose ((k : ℂ) + d + 1) (k + 1) / (((k + 2).choose (k + 1) : ℂ))) *
        ((2 * k).choose k : ℂ) =
      (2 * (ν : ℂ) + 1) * (d + 1) / (2 * d) *
        Hypergeometric.generalized ![-(2 * ν : ℂ), 1 / 2, d + 2] ![3, d + 1] 2 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν) ![3, d + 1] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [Nat.cast_mul, Nat.cast_ofNat] using riordan_term_to_3F2_coeff hd (2 * ν) k
  rw [hsum, ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν) ![3, d + 1] 2
    (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def, haw]
  have hd1_ne : d + 1 ≠ 0 := by simpa using hd 1
  have h3_ne : (3 : ℂ) ≠ 0 := by norm_num
  have hsimp : 1 + 2 * (ν : ℂ) * (1 - 1 / 2 / (d + 1)) / (3 / 2) =
      1 + 2 * (ν : ℂ) / 3 * ((2 * d + 1) / (d + 1)) := by
    field_simp [hd1_ne, h3_ne]; ring
  rw [hsimp]
  ring

/-- **Theorem 4.2 (odd case, Eq. `(4.2)`)**: For `d ∉ ℤ_0^-` and `ν : ℕ`,
evaluates the extended Riordan sum at `n = 2ν + 1`. -/
theorem extended_riordan_identity_odd {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((2 * ν + 2).choose (k + 1) : ℂ) / Ring.choose ((k : ℂ) + d) (k + 1)) *
        (Ring.choose ((k : ℂ) + d + 1) (k + 1) / (((k + 2).choose (k + 1) : ℂ))) *
        ((2 * k).choose k : ℂ) =
      (((ν : ℂ) + 1) * (2 * d + 1) / (3 * d)) *
        ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 2) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hd1 : ∀ m : ℕ, (d + 1) + m ≠ 0 := fun m heq ↦ by
    apply hd (m + 1); push_cast; linear_combination heq
  have ha : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + 2 + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have haw := awad_3F2_odd ha hd1 ν
  rw [show 2 * (1 / 2 : ℂ) + 2 = 3 by norm_num, show (1 / 2 : ℂ) + 3 / 2 = 2 by norm_num,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, show (d + 1) + 1 = d + 2 by ring,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν + 1) ![3, d + 1] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at haw
  have hsum : ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((2 * ν + 2).choose (k + 1) : ℂ) / Ring.choose ((k : ℂ) + d) (k + 1)) *
        (Ring.choose ((k : ℂ) + d + 1) (k + 1) / (((k + 2).choose (k + 1) : ℂ))) *
        ((2 * k).choose k : ℂ) =
      (2 * (ν : ℂ) + 2) * (d + 1) / (2 * d) *
        Hypergeometric.generalized ![-(2 * ν + 1 : ℂ), 1 / 2, d + 2] ![3, d + 1] 2 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν + 1) ![3, d + 1] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := riordan_term_to_3F2_coeff hd (2 * ν + 1) k
    rw [show (2 * ν + 1) + 1 = 2 * ν + 2 by omega] at h1
    push_cast at h1
    convert h1 using 2; ring
  rw [hsum, ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν + 1) ![3, d + 1] 2
    (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def, haw]
  have hd1_ne : d + 1 ≠ 0 := by simpa using hd 1
  have h3_ne : (3 : ℂ) ≠ 0 := by norm_num
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [hd0, hd1_ne, h3_ne, h2_ne]
  ring

/-- **Theorem 4.2 (combined form, Eq. `(4.2)`)**: For `d ∉ ℤ_0^-` and `n : ℕ`,
evaluates the extended Riordan sum according to the parity of `n`. -/
theorem extended_riordan_identity {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((n + 1).choose (k + 1) : ℂ) / Ring.choose ((k : ℂ) + d) (k + 1)) *
        (Ring.choose ((k : ℂ) + d + 1) (k + 1) / (((k + 2).choose (k + 1) : ℂ))) *
        ((2 * k).choose k : ℂ) =
      if Even n then
        ((2 * ((n / 2 : ℕ) : ℂ) + 1) * (d + 1) / (2 * d)) *
          (1 + 2 * ((n / 2 : ℕ) : ℂ) / 3 * ((2 * d + 1) / (d + 1))) *
          ((ascPochhammer ℂ (n / 2)).eval (1 / 2) / (ascPochhammer ℂ (n / 2)).eval 2)
      else
        ((((n / 2 : ℕ) : ℂ) + 1) * (2 * d + 1) / (3 * d)) *
          ((ascPochhammer ℂ (n / 2)).eval (3 / 2) / (ascPochhammer ℂ (n / 2)).eval 2) := by
  by_cases he : Even n
  · obtain ⟨ν, rfl⟩ := he
    have hev : Even (2 * ν) := Even.mul_right even_two ν
    rw [← two_mul]
    simp only [hev, ↓reduceIte, Nat.mul_div_right ν (by omega : 0 < 2)]
    exact extended_riordan_identity_even hd ν
  · obtain ⟨ν, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hnot : ¬ Even (2 * ν + 1) := Nat.not_even_two_mul_add_one ν
    simp only [hnot, ↓reduceIte, Nat.mul_add_div (by omega : 0 < 2),
      Nat.div_eq_of_lt (by omega : 1 < 2), add_zero]
    exact extended_riordan_identity_odd hd ν

/-- **Remark 4.2 (`d = 1`, even case)**: Setting `d = 1` in `(4.2)` recovers Riordan's
combinatorial identity `(1.19)`. -/
theorem extended_riordan_identity_one_even (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν + 1).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      (ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1 :=
  riordan_identity_even ν

/-- **Remark 4.2 (`d = 1`, odd case)**: Setting `d = 1` in `(4.2)` recovers Riordan's
combinatorial identity `(1.19)`. -/
theorem extended_riordan_identity_odd_one (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        ((2 * ν + 2).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      (ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1 :=
  riordan_identity_odd ν

/-- **Remark 4.3 (`d = 2`, even case)**:
`∑_{k=0}^{2ν} (-1)^k / 2^k * ((k + 3) / (k + 2)) * C(2ν + 1, k + 1) * C(2k, k)`
`= (2ν + 1)(10ν + 9)/6 * (1/2)_ν / (2)_ν`. -/
theorem extended_riordan_identity_two_even (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((k : ℂ) + 3) / ((k : ℂ) + 2)) *
        ((2 * ν + 1).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      ((2 * (ν : ℂ) + 1) * (10 * (ν : ℂ) + 9) / 6) *
        ((ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 2) := by
  have hd : ∀ m : ℕ, (2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := extended_riordan_identity_even hd ν
  have hsum : ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((k : ℂ) + 3) / ((k : ℂ) + 2)) *
        ((2 * ν + 1).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      2 * ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((2 * ν + 1).choose (k + 1) : ℂ) / Ring.choose ((k : ℂ) + 2) (k + 1)) *
        (Ring.choose ((k : ℂ) + 2 + 1) (k + 1) / (((k + 2).choose (k + 1) : ℂ))) *
        ((2 * k).choose k : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch_k2 : (((k + 2).choose (k + 1) : ℕ) : ℂ) = (k : ℂ) + 2 := by
      have h1 : (k + 2).choose (k + 1) = k + 2 := by
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_self_right]
      exact_mod_cast h1
    have hpoch_rel : 3 * (ascPochhammer ℂ k).eval ((2 : ℂ) + 1 + 1) =
        (ascPochhammer ℂ k).eval ((2 : ℂ) + 1) * ((k : ℂ) + 3) := by
      have h41 := Hypergeometric.ascPochhammer_eval_succ_left k (3 : ℂ)
      have h42 := ascPochhammer_succ_eval k (3 : ℂ)
      rw [show (3 : ℂ) + 1 = (2 : ℂ) + 1 + 1 by ring] at h41
      rw [show (3 : ℂ) = (2 : ℂ) + 1 by ring] at h41 h42
      linear_combination h42 - h41
    rw [show (k : ℂ) + 2 + 1 = (k : ℂ) + ((2 : ℂ) + 1) by ring,
      ringChoose_add_succ_eq_ascPochhammer (2 : ℂ) k,
      ringChoose_add_succ_eq_ascPochhammer ((2 : ℂ) + 1) k, hch_k2]
    have hk1_ne : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hk2_lin : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    have hpoch2_ne : (ascPochhammer ℂ k).eval 2 ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hd m (by linear_combination hm)
    have hpoch21_ne : (ascPochhammer ℂ k).eval ((2 : ℂ) + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hd (m + 1) (by push_cast; linear_combination hm)
    have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hk1_ne, hk2_lin, hpoch2_ne, hpoch21_ne, hpow_ne]
    linear_combination -(((2 * ν + 1).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) * hpoch_rel)
  rw [hsum, h]
  ring

/-- **Remark 4.3 (`d = 2`, odd case)**:
`∑_{k=0}^{2ν + 1} (-1)^k / 2^k * ((k + 3) / (k + 2)) * C(2ν + 2, k + 1) * C(2k, k)`
`= (5 / 3) * (3/2)_ν / (1)_ν`. -/
theorem extended_riordan_identity_two_odd (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((k : ℂ) + 3) / ((k : ℂ) + 2)) *
        ((2 * ν + 2).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      (5 / 3 : ℂ) * ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1) := by
  have hd : ∀ m : ℕ, (2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := extended_riordan_identity_odd hd ν
  have hsum : ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((k : ℂ) + 3) / ((k : ℂ) + 2)) *
        ((2 * ν + 2).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) =
      2 * ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / (2 : ℂ) ^ k *
        (((2 * ν + 2).choose (k + 1) : ℂ) / Ring.choose ((k : ℂ) + 2) (k + 1)) *
        (Ring.choose ((k : ℂ) + 2 + 1) (k + 1) / (((k + 2).choose (k + 1) : ℂ))) *
        ((2 * k).choose k : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch_k2 : (((k + 2).choose (k + 1) : ℕ) : ℂ) = (k : ℂ) + 2 := by
      have h1 : (k + 2).choose (k + 1) = k + 2 := by
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_self_right]
      exact_mod_cast h1
    have hpoch_rel : 3 * (ascPochhammer ℂ k).eval ((2 : ℂ) + 1 + 1) =
        (ascPochhammer ℂ k).eval ((2 : ℂ) + 1) * ((k : ℂ) + 3) := by
      have h41 := Hypergeometric.ascPochhammer_eval_succ_left k (3 : ℂ)
      have h42 := ascPochhammer_succ_eval k (3 : ℂ)
      rw [show (3 : ℂ) + 1 = (2 : ℂ) + 1 + 1 by ring] at h41
      rw [show (3 : ℂ) = (2 : ℂ) + 1 by ring] at h41 h42
      linear_combination h42 - h41
    rw [show (k : ℂ) + 2 + 1 = (k : ℂ) + ((2 : ℂ) + 1) by ring,
      ringChoose_add_succ_eq_ascPochhammer (2 : ℂ) k,
      ringChoose_add_succ_eq_ascPochhammer ((2 : ℂ) + 1) k, hch_k2]
    have hk1_ne : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hk2_lin : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    have hpoch2_ne : (ascPochhammer ℂ k).eval 2 ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hd m (by linear_combination hm)
    have hpoch21_ne : (ascPochhammer ℂ k).eval ((2 : ℂ) + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hd (m + 1) (by push_cast; linear_combination hm)
    have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hk1_ne, hk2_lin, hpoch2_ne, hpoch21_ne, hpow_ne]
    linear_combination -(((2 * ν + 2).choose (k + 1) : ℂ) * ((2 * k).choose k : ℂ) * hpoch_rel)
  rw [hsum, h, ascPochhammer_eval_two, ascPochhammer_eval_one, Nat.factorial_succ]
  have hvn_ne : (ν ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ν.factorial_ne_zero
  have hvn1_ne : (ν : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ν
  push_cast
  field_simp [hvn_ne, hvn1_ne]
  ring

/-! ### 3. Section 4.3: Extension of Gould's Combinatorial Identity (`(4.3)` and Remark 4.4) -/

private lemma complex_gamma_one_half_eq_sqrt_pi' :
    Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

/-- **Theorem 4.3 (`extended_gould_identity`, Eq. `(4.3)`)**: For `d ∉ ℤ_0^-` and `n : ℕ`,
`∑_{k=0}^{⌊n/2⌋} 1 / 2^{2k} * C(n, 2k) * C(2k, k) * (C(k + d, k) / C(k + d - 1, k))`
`= (n(n - 1) / (4d) + n - 1/2) * (2^n Γ(n - 1/2) / (√π Γ(n + 1)))`. -/
theorem extended_gould_identity {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      ((n : ℂ) * ((n : ℂ) - 1) / (4 * d) + (n : ℂ) - 1 / 2) *
        ((2 : ℂ) ^ n * Complex.Gamma ((n : ℂ) - 1 / 2) /
          (Real.sqrt Real.pi * Complex.Gamma ((n : ℂ) + 1))) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  cases n with
  | zero =>
    simp only [Nat.zero_div, zero_add, range_one, sum_singleton, mul_zero, pow_zero, div_one,
      Nat.choose_self, Nat.cast_one, mul_one, Ring.choose_zero_right, CharP.cast_eq_zero,
      zero_sub, add_zero, Complex.Gamma_one]
    have hGh : Complex.Gamma (1 / 2 : ℂ) = (-1 / 2 : ℂ) * Complex.Gamma (-1 / 2 : ℂ) := by
      have h := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
      rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at h
      exact h
    rw [complex_gamma_one_half_eq_sqrt_pi'] at hGh
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hGnh : Complex.Gamma (-1 / 2 : ℂ) ≠ 0 :=
      right_ne_zero_of_mul (hGh ▸ hsqrt_ne)
    rw [hGh]
    field_simp [hGnh]
    have hGnh' : Complex.Gamma (-(1 / 2 : ℂ)) ≠ 0 := by simpa only [neg_div] using hGnh
    rw [mul_div_cancel_right₀ _ hGnh']
    ring
  | succ m =>
    let n : ℕ := m + 1
    have hc : ∀ j : ℕ, (0 : ℂ) + 1 + j ≠ 0 := fun j heq ↦ by
      have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hcab : 0 < ((0 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2)).re := by
      have h1 : (0 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) - 1 / 2 := by ring
      rw [h1]
      simp only [Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    have heg := extended_gauss_summation hc hd hcab
    rw [zero_add, Complex.Gamma_one, one_mul,
      show (0 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) - 1 / 2 by ring,
      show (0 : ℂ) - (-((n : ℂ) / 2)) + 1 = (n : ℂ) / 2 + 1 by ring,
      show (0 : ℂ) - (-((n : ℂ) / 2) + 1 / 2) + 1 = (n : ℂ) / 2 + 1 / 2 by ring] at heg
    have h_eq : Hypergeometric.generalized ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2, d + 1]
          ![1, d] 1 =
        ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
          (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
          (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) := by
      have hzero : ∀ k : ℕ, n / 2 < k →
          Hypergeometric.generalizedCoeff
            ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2, d + 1] ![1, d] 1 k = 0 := by
        intro k hk
        simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_pow, mul_one]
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
      simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      rw [choose_two_mul_eq_ascPochhammer n k, centralBinom_eq_ascPochhammer k,
        ringChoose_ratio_eq_ascPochhammer_div hd k, ascPochhammer_eval_one]
      have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact hd j (by linear_combination hj)
      have hpow_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hhalf_ne : (ascPochhammer ℂ k).eval (1 / 2) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        have hre := congrArg Complex.re hj; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
      field_simp [hk_ne, hdk, hpow_ne, hhalf_ne]
    rw [← h_eq, heg]
    have hleg : Complex.Gamma ((n : ℂ) / 2 + 1 / 2) * Complex.Gamma ((n : ℂ) / 2 + 1) =
        Complex.Gamma ((n : ℂ) + 1) * (2 : ℂ) ^ (-(n : ℂ)) * Real.sqrt Real.pi := by
      have h := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) / 2 + 1 / 2)
      rw [show (n : ℂ) / 2 + 1 / 2 + 1 / 2 = (n : ℂ) / 2 + 1 by ring,
        show 2 * ((n : ℂ) / 2 + 1 / 2) = (n : ℂ) + 1 by ring,
        show 1 - ((n : ℂ) + 1) = -(n : ℂ) by ring] at h
      exact h
    have hcoeff : (n : ℂ) - 1 / 2 + -((n : ℂ) / 2) * (-((n : ℂ) / 2) + 1 / 2) / d =
        (n : ℂ) * ((n : ℂ) - 1) / (4 * d) + (n : ℂ) - 1 / 2 := by
      field_simp [hd0]; ring
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hGn1_ne : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
      rw [Complex.Gamma_nat_eq_factorial]
      exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hcpow : (2 : ℂ) ^ (-(n : ℂ)) = ((2 : ℂ) ^ n)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
    have hpow_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hcoeff, mul_comm (Complex.Gamma ((n : ℂ) / 2 + 1)), hleg, hcpow]
    dsimp only [n] at hGn1_ne hpow_ne ⊢
    field_simp [hd0, hsqrt_ne, hGn1_ne, hpow_ne]

/-- **Remark 4.4 (limit `d → ∞`)**: Letting `d → ∞` in `(4.3)` recovers Gould's combinatorial
identity `(1.20)`. -/
theorem tendsto_extended_gould_identity_atTop (n : ℕ) :
    Tendsto (fun d : ℝ ↦
        ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
          (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
          (Ring.choose ((k : ℂ) + (d : ℂ)) k / Ring.choose ((k : ℂ) + (d : ℂ) - 1) k))
      atTop (𝓝 ((2 : ℂ) ^ n *
        ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval 1))) := by
  have hGamma_bridge : ((n : ℂ) - 1 / 2) *
      ((2 : ℂ) ^ n * Complex.Gamma ((n : ℂ) - 1 / 2) /
        (Real.sqrt Real.pi * Complex.Gamma ((n : ℂ) + 1))) =
      (2 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval 1) := by
    have hG_step : Complex.Gamma ((n : ℂ) + 1 / 2) =
        ((n : ℂ) - 1 / 2) * Complex.Gamma ((n : ℂ) - 1 / 2) := by
      have h := Complex.Gamma_add_one ((n : ℂ) - 1 / 2) (fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.zero_re] at hre
        have : (n : ℝ) = 1 / 2 := by linarith
        have : 2 * (n : ℝ) = 1 := by linarith
        exact absurd (by exact_mod_cast this : 2 * n = 1) (by omega))
      rw [show (n : ℂ) - 1 / 2 + 1 = (n : ℂ) + 1 / 2 by ring] at h
      exact h
    have hGn : ∀ m : ℕ, Complex.Gamma ((m : ℂ) + 1 / 2) =
        (ascPochhammer ℂ m).eval (1 / 2) * (Real.sqrt Real.pi : ℂ) := by
      intro m
      rw [← complex_gamma_one_half_eq_sqrt_pi']
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, show (m : ℂ) + 1 + 1 / 2 = ((m : ℂ) + 1 / 2) + 1 by ring,
          Complex.Gamma_add_one _ (fun h0 ↦ by
            have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]),
          ih, ascPochhammer_succ_eval]
        ring
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [Complex.Gamma_nat_eq_factorial, ascPochhammer_eval_one]
    have hmul : ((n : ℂ) - 1 / 2) *
        ((2 : ℂ) ^ n * Complex.Gamma ((n : ℂ) - 1 / 2) / (Real.sqrt Real.pi * (n ! : ℂ))) =
        (2 : ℂ) ^ n * (((n : ℂ) - 1 / 2) * Complex.Gamma ((n : ℂ) - 1 / 2)) /
          (Real.sqrt Real.pi * (n ! : ℂ)) := by ring
    rw [hmul, ← hG_step, hGn n]
    field_simp [hsqrt_ne, hn_ne]
  have hlim : Tendsto (fun d : ℝ ↦
      ((n : ℂ) * ((n : ℂ) - 1) / 4 * ((d : ℂ))⁻¹ + ((n : ℂ) - 1 / 2)) *
        ((2 : ℂ) ^ n * Complex.Gamma ((n : ℂ) - 1 / 2) /
          (Real.sqrt Real.pi * Complex.Gamma ((n : ℂ) + 1))))
      atTop (𝓝 (((n : ℂ) - 1 / 2) *
        ((2 : ℂ) ^ n * Complex.Gamma ((n : ℂ) - 1 / 2) /
          (Real.sqrt Real.pi * Complex.Gamma ((n : ℂ) + 1))))) := by
    have h1 : Tendsto (fun d : ℝ ↦ (n : ℂ) * ((n : ℂ) - 1) / 4 * ((d : ℂ))⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := (n : ℂ) * ((n : ℂ) - 1) / 4)).mul tendsto_inv_ofReal_atTop'
    have h2 : Tendsto (fun d : ℝ ↦
        (n : ℂ) * ((n : ℂ) - 1) / 4 * ((d : ℂ))⁻¹ + ((n : ℂ) - 1 / 2))
        atTop (𝓝 ((n : ℂ) - 1 / 2)) := by
      simpa only [zero_add] using h1.add (tendsto_const_nhds (x := (n : ℂ) - 1 / 2))
    exact h2.mul_const _
  rw [hGamma_bridge] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ m : ℕ, (d : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [extended_gould_identity hd n]
  congr 1
  ring

/-- **Remark 4.4 (`d = 1`)**:
`∑_{k=0}^{⌊n/2⌋} (k + 1) / 2^{2k} * C(n, 2k) * C(2k, k)`
`= 2^{n - 2} (n^2 + 3n - 2) Γ(n - 1/2) / (√π Γ(n + 1))`. -/
theorem extended_gould_identity_one (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (((k : ℂ) + 1) / (2 : ℂ) ^ (2 * k)) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) =
      (2 : ℂ) ^ ((n : ℂ) - 2) * ((n : ℂ) ^ 2 + 3 * (n : ℂ) - 2) *
        (Complex.Gamma ((n : ℂ) - 1 / 2) /
          (Real.sqrt Real.pi * Complex.Gamma ((n : ℂ) + 1))) := by
  have hd : ∀ m : ℕ, (1 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := extended_gould_identity hd n
  have hsum : ∑ k ∈ range (n / 2 + 1), (((k : ℂ) + 1) / (2 : ℂ) ^ (2 * k)) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) =
      ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + 1) k / Ring.choose ((k : ℂ) + 1 - 1) k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ringChoose_ratio_one k]
    ring
  rw [hsum, h]
  have hcpow : (2 : ℂ) ^ ((n : ℂ) - 2) = (2 : ℂ) ^ n / 4 := by
    rw [Complex.cpow_sub _ _ (by norm_num), Complex.cpow_natCast,
      show (2 : ℂ) ^ (2 : ℂ) = (2 : ℂ) ^ (2 : ℕ) by norm_cast]
    norm_num
  rw [hcpow]
  ring

/-! ### 4. Section 4.4: Extension of Touchard's Combinatorial Identity (`(4.4)` and Remark 4.5)
-/

/-- **Theorem 4.4 (`extended_touchard_identity`, Eq. `(4.4)`)**: For `d ∉ ℤ_0^-` and `n : ℕ`,
`∑_{k=0}^{⌊n/2⌋} 1 / 2^{2k} * (C(k + d + 1, k) / C(k + d, k)) * (C(2k, k) / C(k + 2, k)) * C(n, 2k)`
`= 2^{n + 1} / (d + 1) * (n^2 + n(4d + 3) + 6(d + 1)) / ((n + 3)(n + 4)) * ((3/2)_n / (3)_n)`. -/
theorem extended_touchard_identity {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
        (Ring.choose ((k : ℂ) + d + 1) k / Ring.choose ((k : ℂ) + d) k) *
        (((2 * k).choose k : ℂ) / (((k + 2).choose k : ℂ))) *
        (n.choose (2 * k) : ℂ) =
      (2 : ℂ) ^ (n + 1) / (d + 1) *
        (((n : ℂ) ^ 2 + (n : ℂ) * (4 * d + 3) + 6 * (d + 1)) /
          (((n : ℂ) + 3) * ((n : ℂ) + 4))) *
        ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval 3) := by
  have hd1 : ∀ m : ℕ, (d + 1) + m ≠ 0 := fun m heq ↦ by
    apply hd (m + 1); push_cast; linear_combination heq
  have hd1_ne : d + 1 ≠ 0 := by simpa using hd 1
  have hc : ∀ m : ℕ, (2 : ℂ) + 1 + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcab : 0 < ((2 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2)).re := by
    have h1 : (2 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) + 3 / 2 := by ring
    rw [h1]
    simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heg := extended_gauss_summation hc hd1 hcab
  rw [show (2 : ℂ) + 1 = 3 by norm_num, show (d + 1) + 1 = d + 2 by ring,
    show (2 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) + 3 / 2 by ring,
    show (2 : ℂ) - (-((n : ℂ) / 2)) + 1 = (n : ℂ) / 2 + 3 by ring,
    show (2 : ℂ) - (-((n : ℂ) / 2) + 1 / 2) + 1 = (n : ℂ) / 2 + 5 / 2 by ring] at heg
  have h_eq : Hypergeometric.generalized ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2, d + 2]
        ![3, d + 1] 1 =
      ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
        (Ring.choose ((k : ℂ) + d + 1) k / Ring.choose ((k : ℂ) + d) k) *
        (((2 * k).choose k : ℂ) / (((k + 2).choose k : ℂ))) *
        (n.choose (2 * k) : ℂ) := by
    have hzero : ∀ k : ℕ, n / 2 < k →
        Hypergeometric.generalizedCoeff
          ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2, d + 2] ![3, d + 1] 1 k = 0 := by
      intro k hk
      simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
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
    simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    have hratio : Ring.choose ((k : ℂ) + d + 1) k / Ring.choose ((k : ℂ) + d) k =
        (ascPochhammer ℂ k).eval (d + 2) / (ascPochhammer ℂ k).eval (d + 1) := by
      have h1 := ringChoose_ratio_eq_ascPochhammer_div hd1 k
      rw [show (k : ℂ) + (d + 1) = (k : ℂ) + d + 1 by ring,
        show d + 1 + 1 = d + 2 by ring] at h1
      simpa only [add_sub_cancel_right] using h1
    have hch_k2 : (((k + 2).choose k : ℕ) : ℂ) =
        (ascPochhammer ℂ k).eval 3 / (k ! : ℂ) := by
      have h1 := choose_add_eq_ascPochhammer 2 k
      norm_num at h1
      exact h1
    rw [choose_two_mul_eq_ascPochhammer n k, centralBinom_eq_ascPochhammer k, hratio, hch_k2,
      ascPochhammer_eval_one, ascPochhammer_eval_three]
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk2_ne : ((k + 2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 2).factorial_ne_zero
    have hdk1 : (ascPochhammer ℂ k).eval (d + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hd1 j (by linear_combination hj)
    have hpow_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hhalf_ne : (ascPochhammer ℂ k).eval (1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      have hre := congrArg Complex.re hj; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
    field_simp [hk_ne, hk2_ne, hdk1, hpow_ne, hhalf_ne]
  rw [← h_eq, heg]
  have hG3 : Complex.Gamma 3 = 2 := by norm_num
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
  have hG32 : Complex.Gamma (3 / 2) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      complex_gamma_one_half_eq_sqrt_pi']
  have hleg : Complex.Gamma ((n : ℂ) / 2 + 5 / 2) * Complex.Gamma ((n : ℂ) / 2 + 3) =
      Complex.Gamma ((n : ℂ) + 5) * (2 : ℂ) ^ (-((n : ℂ) + 4)) * Real.sqrt Real.pi := by
    have h := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) / 2 + 5 / 2)
    rw [show (n : ℂ) / 2 + 5 / 2 + 1 / 2 = (n : ℂ) / 2 + 3 by ring,
      show 2 * ((n : ℂ) / 2 + 5 / 2) = (n : ℂ) + 5 by ring,
      show 1 - ((n : ℂ) + 5) = -((n : ℂ) + 4) by ring] at h
    exact h
  have hGn5 : Complex.Gamma ((n : ℂ) + 5) = ((n + 4)! : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial (n + 4)
    rw [show ((n + 4 : ℕ) : ℂ) + 1 = (n : ℂ) + 5 by push_cast; ring] at h
    exact h
  have hfac4 : (((n + 4)! : ℕ) : ℂ) = ((n + 2)! : ℂ) * ((n : ℂ) + 3) * ((n : ℂ) + 4) := by
    have h1 : (n + 4)! = (n + 2)! * (n + 3) * (n + 4) := by
      rw [show n + 4 = (n + 3) + 1 by omega, Nat.factorial_succ,
        show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ]
      ring
    exact_mod_cast h1
  have hcoeff : (n : ℂ) + 3 / 2 + -((n : ℂ) / 2) * (-((n : ℂ) / 2) + 1 / 2) / (d + 1) =
      ((n : ℂ) ^ 2 + (n : ℂ) * (4 * d + 3) + 6 * (d + 1)) / (4 * (d + 1)) := by
    field_simp [hd1_ne]; ring
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hn2_ne : ((n + 2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero
  have hn3_ne : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 2)
  have hn4_ne : (n : ℂ) + 4 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 3)
  have hcpow : (2 : ℂ) ^ (-((n : ℂ) + 4)) = ((2 : ℂ) ^ (n + 4))⁻¹ := by
    rw [Complex.cpow_neg, ← Nat.cast_ofNat (n := 4), ← Nat.cast_add, Complex.cpow_natCast]
  have hpow4 : (2 : ℂ) ^ (n + 4) = (2 : ℂ) ^ (n + 1) * 8 := by
    rw [show n + 4 = (n + 1) + 3 by omega, pow_add]; norm_num
  have hpow_ne : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hcoeff, hG3, hGn n, hG32, mul_comm (Complex.Gamma ((n : ℂ) / 2 + 3)), hleg, hGn5, hfac4,
    hcpow, hpow4, ascPochhammer_eval_three]
  field_simp [hd1_ne, hsqrt_ne, hn2_ne, hn3_ne, hn4_ne, hpow_ne]
  ring

/-- **Remark 4.5 (`d = 1`)**: Setting `d = 1` in `(4.4)` recovers Touchard's combinatorial
identity `(1.21)`. -/
theorem extended_touchard_identity_one (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (1 / (2 : ℂ) ^ (2 * k)) *
        (Ring.choose ((k : ℂ) + 1 + 1) k / Ring.choose ((k : ℂ) + 1) k) *
        (((2 * k).choose k : ℂ) / (((k + 2).choose k : ℂ))) *
        (n.choose (2 * k) : ℂ) =
      (2 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval 3) := by
  have hd : ∀ m : ℕ, (1 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [extended_touchard_identity hd n, pow_succ]
  have hn3_ne : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 2)
  have hn4_ne : (n : ℂ) + 4 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 3)
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hnum : (n : ℂ) ^ 2 + (n : ℂ) * (4 * 1 + 3) + 6 * (1 + 1) =
      ((n : ℂ) + 3) * ((n : ℂ) + 4) := by ring
  rw [hnum]
  field_simp [hn3_ne, hn4_ne, h2_ne]
  ring

end

end Papers.arxiv_2608_05192
