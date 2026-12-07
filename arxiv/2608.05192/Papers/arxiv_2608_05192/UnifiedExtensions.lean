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

public import Papers.arxiv_2608_05192.CombinatorialExtensions

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Section 5: Unified Extensions of the Four Classical Combinatorial Identities

This module formalizes Section 5 (Subsections 5.1 and 5.2) of Rathie, Qi, and Lim
(`arXiv:2608.05192v2`), together with concrete intended-domain evaluations:

1. **Theorem 5.1 (`unified_knuth_riordan`, Eq. `(5.1)`)** and **Remarks 5.1–5.3**:
   Unified extension interpolating between Knuth's old sum `(1.18)` (at `d = 1`) and Riordan's
   combinatorial identity `(1.19)` (in the `d → ∞` limit, scaled by `n + 1`), along with its
   `d`-independence in the even case `n = 2ν` (`unified_knuth_riordan_even_indep_d`) and its
   `d = 1/2` specialization (`unified_knuth_riordan_half_even`, `unified_knuth_riordan_half_odd`).
2. **Theorem 5.2 (`unified_gould_touchard`, Eq. `(5.2)`)** and **Remark 5.4**:
   Unified extension interpolating between Gould's combinatorial identity `(1.20)` (at `d = 1`)
   and Touchard's combinatorial identity `(1.21)` (as `d → ∞`).
3. **Intended-domain evaluations**: Non-degenerate rational parameter specializations (`d = 3`,
   `n = 2`, `n = 3`) verifying joint non-resonance hypotheses and exact identity values.
-/

@[expose] public section

namespace Papers.arxiv_2608_05192

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology Real

/-! ### 1. Section 5.1: Unified Extension of Knuth's Sum and Riordan's Identity (`(5.1)`) -/

private lemma ringChoose_ratio_eq_poch_div {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (k : ℕ) :
    Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k =
      (ascPochhammer ℂ k).eval (d + 1) / (ascPochhammer ℂ k).eval d := by
  rw [ringChoose_add_eq_ascPochhammer d k, ringChoose_add_sub_one_eq_ascPochhammer d k,
    ascPochhammer_eval_one]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact hd m (by linear_combination hm)
  field_simp [hk_ne, hdk]

private lemma unified_knuth_riordan_term_eq {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n k : ℕ) :
    (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        (n.choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      Hypergeometric.generalizedCoeff ![-(n : ℂ), 1 / 2, d + 1] ![2, d] 2 k := by
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [choose_eq_ascPochhammer n k, centralBinom_eq_ascPochhammer k,
    ringChoose_ratio_eq_poch_div hd k, ascPochhammer_eval_one, ascPochhammer_eval_two]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_lin : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact hd m (by linear_combination hm)
  have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [← pow_add, show k + k = 2 * k by omega]
  have hfac1 : (((k + 1)! : ℕ) : ℂ) = (k ! : ℂ) * ((k : ℂ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  rw [hpow2, hfac1]
  field_simp [hk_ne, hk1_lin, hdk, hpow_ne]
  have hneg : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hneg, one_mul]

/-- **Theorem 5.1 (even case, Eq. `(5.1)`)**: For `d ∉ ℤ_0^-` and `ν : ℕ`,
`∑_{k=0}^{2ν} (-1)^k / (2^k (k + 1)) * C(2ν, k) * C(2k, k) * (C(k + d, k) / C(k + d - 1, k))`
`= (1/2)_ν / (1)_ν`. -/
theorem unified_knuth_riordan_even {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      (ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1 := by
  have ha : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + 1 + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hkc := kim_choi_rathie_3F2_even ha hd ν
  rw [show 2 * (1 / 2 : ℂ) + 1 = 2 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν) ![2, d] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at hkc
  rw [← hkc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [Nat.cast_mul, Nat.cast_ofNat] using unified_knuth_riordan_term_eq hd (2 * ν) k

/-- **Theorem 5.1 (odd case, Eq. `(5.1)`)**: For `d ∉ ℤ_0^-` and `ν : ℕ`,
`∑_{k=0}^{2ν + 1} (-1)^k / (2^k (k + 1)) * C(2ν + 1, k) * C(2k, k)`
`* (C(k + d, k) / C(k + d - 1, k)) = (1/2) * (1 - 1 / d) * ((3/2)_ν / (2)_ν)`. -/
theorem unified_knuth_riordan_odd {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2),
        (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
          ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) *
          (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      (1 / 2 : ℂ) * (1 - 1 / d) *
        ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 2) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha : ∀ m : ℕ, 2 * (1 / 2 : ℂ) + 1 + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hkc := kim_choi_rathie_3F2_odd ha hd ν
  rw [show 2 * (1 / 2 : ℂ) + 1 = 2 by norm_num, show (1 / 2 : ℂ) + 3 / 2 = 2 by norm_num,
    show 2 * (1 / 2 : ℂ) = 1 by norm_num,
    ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * ν + 1) ![2, d] 2
      (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def] at hkc
  have hsum : ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      ∑ x ∈ range (2 * ν + 1 + 1),
        Hypergeometric.generalizedCoeff ![-(2 * (ν : ℂ) + 1), 1 / 2, d + 1] ![2, d] 2 x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      unified_knuth_riordan_term_eq hd (2 * ν + 1) k
  rw [hsum, hkc]
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [hd0, h2_ne]

/-- **Theorem 5.1 (combined form, Eq. `(5.1)`)**: For `d ∉ ℤ_0^-` and `n : ℕ`,
evaluates the unified Knuth–Riordan sum according to the parity of `n`. -/
theorem unified_knuth_riordan {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        (n.choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      if Even n then
        (ascPochhammer ℂ (n / 2)).eval (1 / 2) / (ascPochhammer ℂ (n / 2)).eval 1
      else
        (1 / 2 : ℂ) * (1 - 1 / d) *
          ((ascPochhammer ℂ (n / 2)).eval (3 / 2) / (ascPochhammer ℂ (n / 2)).eval 2) := by
  by_cases he : Even n
  · obtain ⟨ν, rfl⟩ := he
    have hev : Even (2 * ν) := Even.mul_right even_two ν
    rw [← two_mul]
    simp only [hev, ↓reduceIte, Nat.mul_div_right ν (by omega : 0 < 2)]
    exact unified_knuth_riordan_even hd ν
  · obtain ⟨ν, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hnot : ¬ Even (2 * ν + 1) := Nat.not_even_two_mul_add_one ν
    simp only [hnot, ↓reduceIte, Nat.mul_add_div (by omega : 0 < 2),
      Nat.div_eq_of_lt (by omega : 1 < 2), add_zero]
    exact unified_knuth_riordan_odd hd ν

/-- **Remark 5.1**: In the even case `n = 2ν`, Theorem 5.1 `(5.1)` is completely independent
of the parameter `d`. -/
theorem unified_knuth_riordan_even_indep_d {d₁ d₂ : ℂ} (hd₁ : ∀ m : ℕ, d₁ + m ≠ 0)
    (hd₂ : ∀ m : ℕ, d₂ + m ≠ 0) (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d₁) k / Ring.choose ((k : ℂ) + d₁ - 1) k) =
      ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d₂) k / Ring.choose ((k : ℂ) + d₂ - 1) k) := by
  rw [unified_knuth_riordan_even hd₁ ν, unified_knuth_riordan_even hd₂ ν]

/-- **Remark 5.2 (`d = 1`, even case)**: Setting `d = 1` in `(5.1)` recovers Knuth's old
sum `(1.18)`. -/
theorem unified_knuth_riordan_one_even (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + 1) k / Ring.choose ((k : ℂ) + 1 - 1) k) =
      (ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1 :=
  unified_knuth_riordan_even (fun m heq ↦ Nat.succ_ne_zero m
    (by exact_mod_cast (show (m : ℂ) + 1 = 0 by linear_combination heq))) ν

/-- **Remark 5.2 (`d = 1`, odd case)**: Setting `d = 1` in `(5.1)` gives `0`, recovering
Knuth's old sum `(1.18)`. -/
theorem unified_knuth_riordan_one_odd (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + 1) k / Ring.choose ((k : ℂ) + 1 - 1) k) = 0 := by
  have hd : ∀ m : ℕ, (1 : ℂ) + m ≠ 0 := fun m heq ↦
    Nat.succ_ne_zero m (by exact_mod_cast (show (m : ℂ) + 1 = 0 by linear_combination heq))
  rw [unified_knuth_riordan_odd hd ν]
  norm_num

/-- **Remark 5.2 (limit `d → ∞`, even case)**: Multiplying the `d → ∞` limit of `(5.1)` at
`n = 2ν` by `2ν + 1` yields Riordan's combinatorial identity `(1.19)`. -/
theorem tendsto_unified_knuth_riordan_even_atTop (ν : ℕ) :
    Tendsto (fun d : ℝ ↦
        (2 * (ν : ℂ) + 1) *
          ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
            ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) *
            (Ring.choose ((k : ℂ) + (d : ℂ)) k / Ring.choose ((k : ℂ) + (d : ℂ) - 1) k))
      atTop (𝓝 ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1)) := by
  have hpoch_32 : (ascPochhammer ℂ ν).eval (3 / 2) =
      (2 * (ν : ℂ) + 1) * (ascPochhammer ℂ ν).eval (1 / 2) := by
    have h1 := Hypergeometric.ascPochhammer_eval_succ_left ν (1 / 2 : ℂ)
    have h2 := ascPochhammer_succ_eval ν (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h1
    linear_combination 2 * h2 - 2 * h1
  rw [hpoch_32, mul_div_assoc]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ m : ℕ, (d : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [unified_knuth_riordan_even hd ν]

/-- **Remark 5.2 (limit `d → ∞`, odd case)**: Multiplying the `d → ∞` limit of `(5.1)` at
`n = 2ν + 1` by `2ν + 2` yields Riordan's combinatorial identity `(1.19)`. -/
theorem tendsto_unified_knuth_riordan_odd_atTop (ν : ℕ) :
    Tendsto (fun d : ℝ ↦
        (2 * (ν : ℂ) + 2) *
          ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
            ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) *
            (Ring.choose ((k : ℂ) + (d : ℂ)) k / Ring.choose ((k : ℂ) + (d : ℂ) - 1) k))
      atTop (𝓝 ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1)) := by
  have hinv : Tendsto (fun d : ℝ ↦ ((d : ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hlim : Tendsto (fun d : ℝ ↦
      (2 * (ν : ℂ) + 2) * ((1 / 2 : ℂ) * (1 - ((d : ℂ))⁻¹) *
        ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 2)))
      atTop (𝓝 ((2 * (ν : ℂ) + 2) * ((1 / 2 : ℂ) * (1 - 0) *
        ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 2)))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)).mul_const _)
  have htarget : (2 * (ν : ℂ) + 2) * ((1 / 2 : ℂ) * (1 - 0) *
      ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 2)) =
      (ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 1 := by
    rw [ascPochhammer_eval_two, ascPochhammer_eval_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hvn_ne : (ν ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ν.factorial_ne_zero
    have hvn1_ne : (ν : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ν
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [hvn_ne, hvn1_ne, h2_ne]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ m : ℕ, (d : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  simp only [unified_knuth_riordan_odd hd ν, one_div]

private lemma ringChoose_ratio_half (k : ℕ) :
    Ring.choose ((k : ℂ) + 1 / 2) k / Ring.choose ((k : ℂ) + 1 / 2 - 1) k = 2 * (k : ℂ) + 1 := by
  have hd : ∀ m : ℕ, (1 / 2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [ringChoose_ratio_eq_poch_div hd k, ascPochhammer_succ_div hd k]
  field_simp
  ring

/-- **Remark 5.3 (`d = 1/2`, even case)**:
`∑_{k=0}^{2ν} (-1)^k * (2k + 1) / (2^k (k + 1)) * C(2ν, k) * C(2k, k) = (1/2)_ν / (1)_ν`. -/
theorem unified_knuth_riordan_half_even (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 1), (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) /
        ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2 * ν).choose k : ℂ) * ((2 * k).choose k : ℂ) =
      (ascPochhammer ℂ ν).eval (1 / 2) / (ascPochhammer ℂ ν).eval 1 := by
  have hd : ∀ m : ℕ, (1 / 2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← unified_knuth_riordan_even hd ν]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ringChoose_ratio_half k]
  ring

/-- **Remark 5.3 (`d = 1/2`, odd case)**:
`∑_{k=0}^{2ν + 1} (-1)^k * (2k + 1) / (2^k (k + 1)) * C(2ν + 1, k) * C(2k, k)`
`= -(1/2) * ((3/2)_ν / (2)_ν)`. -/
theorem unified_knuth_riordan_half_odd (ν : ℕ) :
    ∑ k ∈ range (2 * ν + 2), (-1 : ℂ) ^ k * (2 * (k : ℂ) + 1) /
        ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2 * ν + 1).choose k : ℂ) * ((2 * k).choose k : ℂ) =
      -(1 / 2 : ℂ) * ((ascPochhammer ℂ ν).eval (3 / 2) / (ascPochhammer ℂ ν).eval 2) := by
  have hd : ∀ m : ℕ, (1 / 2 : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := unified_knuth_riordan_odd hd ν
  rw [show (1 / 2 : ℂ) * (1 - 1 / (1 / 2 : ℂ)) = -(1 / 2 : ℂ) by norm_num] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ringChoose_ratio_half k]
  ring

/-! ### 2. Section 5.2: Unified Extension of Gould's and Touchard's Identities (`(5.2)`) -/

/-- **Theorem 5.2 (truncated at `⌊n/2⌋`, Eq. `(5.2)`)**: For `d ∉ ℤ_0^-` and `n : ℕ`,
`∑_{k=0}^{⌊n/2⌋} 1 / (2^{2k} (k + 1)) * C(n, 2k) * C(2k, k) * (C(k + d, k) / C(k + d - 1, k))`
`= (1 / d) * (n(n - 1) + 2d(2n + 1)) / (2^n (n + 1)(n + 2)) * C(2n, n)`. -/
theorem unified_gould_touchard_floor {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (1 / ((2 : ℂ) ^ (2 * k) * ((k : ℂ) + 1))) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      (1 / d) *
        (((n : ℂ) * ((n : ℂ) - 1) + 2 * d * (2 * (n : ℂ) + 1)) /
          ((2 : ℂ) ^ n * ((n : ℂ) + 1) * ((n : ℂ) + 2))) *
        ((2 * n).choose n : ℂ) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hc : ∀ m : ℕ, (1 : ℂ) + 1 + m ≠ 0 := fun m heq ↦
    Nat.succ_ne_zero (m + 1) (by
      exact_mod_cast (show (m : ℂ) + 2 = 0 by linear_combination heq))
  have hcab : 0 < ((1 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2)).re := by
    have h1 : (1 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) + 1 / 2 := by ring
    rw [h1]
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heg := extended_gauss_summation hc hd hcab
  rw [show (1 : ℂ) + 1 = 2 by norm_num,
    show (1 : ℂ) - (-((n : ℂ) / 2)) - (-((n : ℂ) / 2) + 1 / 2) = (n : ℂ) + 1 / 2 by ring,
    show (1 : ℂ) - (-((n : ℂ) / 2)) + 1 = (n : ℂ) / 2 + 2 by ring,
    show (1 : ℂ) - (-((n : ℂ) / 2) + 1 / 2) + 1 = (n : ℂ) / 2 + 3 / 2 by ring] at heg
  have h_eq : Hypergeometric.generalized ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2, d + 1]
        ![2, d] 1 =
      ∑ k ∈ range (n / 2 + 1), (1 / ((2 : ℂ) ^ (2 * k) * ((k : ℂ) + 1))) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) := by
    have hzero : ∀ k : ℕ, n / 2 < k →
        Hypergeometric.generalizedCoeff
          ![-((n : ℂ) / 2), -((n : ℂ) / 2) + 1 / 2, d + 1] ![2, d] 1 k = 0 := by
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
      ringChoose_ratio_eq_poch_div hd k, ascPochhammer_eval_one, ascPochhammer_eval_two]
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_lin : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hd j (by linear_combination hj)
    have hpow_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hhalf_ne : (ascPochhammer ℂ k).eval (1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      have hre := congrArg Complex.re hj; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hfac1 : (((k + 1)! : ℕ) : ℂ) = (k ! : ℂ) * ((k : ℂ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    rw [hfac1]
    field_simp [hk_ne, hk1_lin, hdk, hpow_ne, hhalf_ne]
  have hGn_all : ∀ m : ℕ, Complex.Gamma ((m : ℂ) + 1 / 2) =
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
  have hGn := hGn_all n
  rw [← h_eq, heg]
  have hG2 : Complex.Gamma 2 = 1 := by simp
  have hGhalf : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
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
  have hfac2 : (((n + 2)! : ℕ) : ℂ) = (n ! : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) := by
    have h1 : (n + 2)! = n ! * (n + 1) * (n + 2) := by
      rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast h1
  have hcoeff : (n : ℂ) + 1 / 2 + -((n : ℂ) / 2) * (-((n : ℂ) / 2) + 1 / 2) / d =
      ((n : ℂ) * ((n : ℂ) - 1) + 2 * d * (2 * (n : ℂ) + 1)) / (4 * d) := by
    field_simp [hd0]; ring
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2_ne : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hcpow : (2 : ℂ) ^ (-((n : ℂ) + 2)) = ((2 : ℂ) ^ (n + 2))⁻¹ := by
    rw [Complex.cpow_neg, ← Nat.cast_ofNat (n := 2), ← Nat.cast_add, Complex.cpow_natCast]
  have hpow2 : (2 : ℂ) ^ (n + 2) = (2 : ℂ) ^ n * 4 := by rw [pow_add]; norm_num
  have hpow_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hcoeff, hG2, hGn, hGhalf, mul_comm (Complex.Gamma ((n : ℂ) / 2 + 2)), hleg, hGn3, hfac2,
    hcpow, hpow2, centralBinom_eq_ascPochhammer n, ascPochhammer_eval_one]
  have hpow2n : (2 : ℂ) ^ (2 * n) = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
    rw [← pow_add, show n + n = 2 * n by omega]
  rw [hpow2n]
  field_simp [hd0, hsqrt_ne, hn_ne, hn1_ne, hn2_ne, hpow_ne]

/-- **Theorem 5.2 (`unified_gould_touchard`, Eq. `(5.2)`)**: For `d ∉ ℤ_0^-` and `n : ℕ`,
`∑_{k=0}^{n} 1 / (2^{2k} (k + 1)) * C(n, 2k) * C(2k, k) * (C(k + d, k) / C(k + d - 1, k))`
`= (1 / d) * (n(n - 1) + 2d(2n + 1)) / (2^n (n + 1)(n + 2)) * C(2n, n)`. -/
theorem unified_gould_touchard {d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (1 / ((2 : ℂ) ^ (2 * k) * ((k : ℂ) + 1))) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      (1 / d) *
        (((n : ℂ) * ((n : ℂ) - 1) + 2 * d * (2 * (n : ℂ) + 1)) /
          ((2 : ℂ) ^ n * ((n : ℂ) + 1) * ((n : ℂ) + 2))) *
        ((2 * n).choose n : ℂ) := by
  have hsub : range (n / 2 + 1) ⊆ range (n + 1) := range_mono (by omega)
  have hsum_eq : ∑ k ∈ range (n + 1), (1 / ((2 : ℂ) ^ (2 * k) * ((k : ℂ) + 1))) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) =
      ∑ k ∈ range (n / 2 + 1), (1 / ((2 : ℂ) ^ (2 * k) * ((k : ℂ) + 1))) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + d) k / Ring.choose ((k : ℂ) + d - 1) k) := by
    symm
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    have hlt : n < 2 * k := by simp at hk; omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hsum_eq, unified_gould_touchard_floor hd n]

/-- **Remark 5.4 (`d = 1`)**: Setting `d = 1` in `(5.2)` recovers Gould's combinatorial
identity `(1.20)`. -/
theorem unified_gould_touchard_one (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1), (1 / ((2 : ℂ) ^ (2 * k) * ((k : ℂ) + 1))) *
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + 1) k / Ring.choose ((k : ℂ) + 1 - 1) k) =
      (2 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval 1) := by
  have hd : ∀ m : ℕ, (1 : ℂ) + m ≠ 0 := fun m heq ↦
    Nat.succ_ne_zero m (by exact_mod_cast (show (m : ℂ) + 1 = 0 by linear_combination heq))
  rw [unified_gould_touchard_floor hd n, centralBinom_eq_ascPochhammer n]
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2_ne : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hpow_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2n : (2 : ℂ) ^ (2 * n) = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
    rw [← pow_add, show n + n = 2 * n by omega]
  have hnum : (n : ℂ) * ((n : ℂ) - 1) + 2 * 1 * (2 * (n : ℂ) + 1) =
      ((n : ℂ) + 1) * ((n : ℂ) + 2) := by ring
  rw [hpow2n, hnum]
  field_simp [hn1_ne, hn2_ne, hpow_ne]

/-- **Remark 5.4 (limit `d → ∞`)**: Letting `d → ∞` in `(5.2)` yields Touchard's combinatorial
identity `(1.21)`. -/
theorem tendsto_unified_gould_touchard_atTop (n : ℕ) :
    Tendsto (fun d : ℝ ↦
        ∑ k ∈ range (n + 1), (1 / ((2 : ℂ) ^ (2 * k) * ((k : ℂ) + 1))) *
          (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
          (Ring.choose ((k : ℂ) + (d : ℂ)) k / Ring.choose ((k : ℂ) + (d : ℂ) - 1) k))
      atTop
      (𝓝 ((2 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval 3))) := by
  have hinv : Tendsto (fun d : ℝ ↦ ((d : ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hlim : Tendsto (fun d : ℝ ↦
      (((n : ℂ) * ((n : ℂ) - 1) * ((d : ℂ))⁻¹ + 2 * (2 * (n : ℂ) + 1)) /
        ((2 : ℂ) ^ n * ((n : ℂ) + 1) * ((n : ℂ) + 2))) * ((2 * n).choose n : ℂ))
      atTop (𝓝 (((0 + 2 * (2 * (n : ℂ) + 1)) /
        ((2 : ℂ) ^ n * ((n : ℂ) + 1) * ((n : ℂ) + 2))) * ((2 * n).choose n : ℂ))) := by
    simpa using
      ((((tendsto_const_nhds (x := (n : ℂ) * ((n : ℂ) - 1))).mul hinv).add
        (tendsto_const_nhds (x := 2 * (2 * (n : ℂ) + 1)))).div_const _).mul_const _
  have htarget : ((0 + 2 * (2 * (n : ℂ) + 1)) /
      ((2 : ℂ) ^ n * ((n : ℂ) + 1) * ((n : ℂ) + 2))) * ((2 * n).choose n : ℂ) =
      (2 : ℂ) ^ n * ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval 3) := by
    have hpoch_32 : (ascPochhammer ℂ n).eval (3 / 2) =
        (2 * (n : ℂ) + 1) * (ascPochhammer ℂ n).eval (1 / 2) := by
      have h1 := Hypergeometric.ascPochhammer_eval_succ_left n (1 / 2 : ℂ)
      have h2 := ascPochhammer_succ_eval n (1 / 2 : ℂ)
      rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h1
      linear_combination 2 * h2 - 2 * h1
    rw [centralBinom_eq_ascPochhammer n, hpoch_32, ascPochhammer_eval_one,
      ascPochhammer_eval_three]
    have hfac2 : (((n + 2)! : ℕ) : ℂ) = (n ! : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) := by
      have h1 : (n + 2)! = n ! * (n + 1) * (n + 2) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      exact_mod_cast h1
    have hpow2n : (2 : ℂ) ^ (2 * n) = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
      rw [← pow_add, show n + n = 2 * n by omega]
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2_ne : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have hpow_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    rw [hfac2, hpow2n]
    field_simp [hn_ne, hn1_ne, hn2_ne, hpow_ne, h2_ne]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ m : ℕ, (d : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd_ne : (d : ℂ) ≠ 0 := by simpa using hd 0
  rw [unified_gould_touchard hd n]
  congr 1
  field_simp [hd_ne]

/-! ### 3. Concrete Intended-Domain Evaluations (Non-Vacuity Witnesses) -/

/-- Concrete intended-domain evaluation of Theorem 5.1 `(5.1)` at `d = 3`, `n = 2` (`ν = 1`). -/
theorem unified_knuth_riordan_witness_even :
    ∑ k ∈ range 3, (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((2).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + 3) k / Ring.choose ((k : ℂ) + 3 - 1) k) = 1 / 2 := by
  have hd : ∀ m : ℕ, (3 : ℂ) + m ≠ 0 := fun m heq ↦
    Nat.succ_ne_zero (m + 2) (by
      exact_mod_cast (show (m : ℂ) + 3 = 0 by linear_combination heq))
  have h := unified_knuth_riordan_even hd 1
  norm_num [ascPochhammer_succ_eval] at h
  exact h

/-- Concrete intended-domain evaluation of Theorem 5.1 `(5.1)` at `d = 3`, `n = 3` (`ν = 1`). -/
theorem unified_knuth_riordan_witness_odd :
    ∑ k ∈ range 4, (-1 : ℂ) ^ k / ((2 : ℂ) ^ k * ((k : ℂ) + 1)) *
        ((3).choose k : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + 3) k / Ring.choose ((k : ℂ) + 3 - 1) k) = 1 / 4 := by
  have hd : ∀ m : ℕ, (3 : ℂ) + m ≠ 0 := fun m heq ↦
    Nat.succ_ne_zero (m + 2) (by
      exact_mod_cast (show (m : ℂ) + 3 = 0 by linear_combination heq))
  have h := unified_knuth_riordan_odd hd 1
  norm_num [ascPochhammer_succ_eval] at h
  exact h

/-- Concrete intended-domain evaluation of Theorem 5.2 `(5.2)` at `d = 3`, `n = 2`. -/
theorem unified_gould_touchard_witness :
    ∑ k ∈ range 3, (1 / ((2 : ℂ) ^ (2 * k) * ((k : ℂ) + 1))) *
        ((2).choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) *
        (Ring.choose ((k : ℂ) + 3) k / Ring.choose ((k : ℂ) + 3 - 1) k) = 4 / 3 := by
  have hd : ∀ m : ℕ, (3 : ℂ) + m ≠ 0 := fun m heq ↦
    Nat.succ_ne_zero (m + 2) (by
      exact_mod_cast (show (m : ℂ) + 3 = 0 by linear_combination heq))
  rw [unified_gould_touchard hd 2]
  norm_num [Nat.choose]

end

end Papers.arxiv_2608_05192
