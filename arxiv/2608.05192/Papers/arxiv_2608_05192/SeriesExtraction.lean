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

public import Papers.arxiv_2608_05192.Background

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform

/-!
# Power-Series Coefficient Extraction and Contiguous `₂F₂` / `₁F₂` Decompositions

This module provides the analytic power-series Cauchy-product machinery and contiguous
hypergeometric decompositions used throughout Rathie, Qi, and Lim (`arXiv:2608.05192v2`):

1. Power-series coefficient uniqueness (`powerSeries_coeff_eq_of_hasSum`), Cauchy-product expansion
   of `exp (-x / 2) * ∑' m, c m * x ^ m / m!` (`hasSum_exp_neg_half_mul_series`), and even/odd
   terminating `_{p+1}F_q(2)` extraction (`exp_neg_half_mul_generalized_even_coeff`,
   `exp_neg_half_mul_generalized_odd_coeff`).
2. `HasSum` expansions for `₀F₁(; b; w ^ 2 / 16)` and its `w`- and `w ^ 2`-weighted combinations
   (`hasSum_zeroF1_sq_div_sixteen`, `hasSum_zeroF1_add_mul_zeroF1`,
   `hasSum_sq_mul_zeroF1_sq_div_sixteen`).
3. Universal contiguous decompositions `₂F₂(a, d + 1; b, d; x)`
   (`generalized_two_two_succ_div_eq`) and `₁F₂(c + 1; b, c; z)`
   (`generalized_one_two_succ_div_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2608_05192

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology Real

/-! ### 1. Power-Series Uniqueness and Cauchy-Product Coefficient Extraction -/

/-- Uniqueness of power-series coefficients on the unit disk. -/
theorem powerSeries_coeff_eq_of_hasSum {c₁ c₂ : ℕ → ℂ} {g : ℂ → ℂ}
    (h₁ : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun k : ℕ ↦ c₁ k * w ^ k) (g w))
    (h₂ : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun k : ℕ ↦ c₂ k * w ^ k) (g w)) (n : ℕ) :
    c₁ n = c₂ n := by
  have hd₁ := Complex.iteratedDeriv_powerSeries zero_lt_one n h₁ (z := 0) (by simp)
  have hd₂ := Complex.iteratedDeriv_powerSeries zero_lt_one n h₂ (z := 0) (by simp)
  have heval : ∀ c : ℕ → ℂ,
      (∑' k : ℕ, ((k + n).descFactorial n : ℂ) * c (k + n) * (0 : ℂ) ^ k) =
        (n ! : ℂ) * c n := fun c ↦ by
    rw [tsum_eq_single 0]
    · simp [Nat.descFactorial_self]
    · intro k hk; simp [hk]
  rw [heval c₁] at hd₁
  rw [heval c₂] at hd₂
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (hd₁.symm.trans hd₂)

/-- Cauchy-product expansion of `exp (-x / 2) * ∑' m, c m * x ^ m / m!`. -/
theorem hasSum_exp_neg_half_mul_series {c : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, HasSum (fun m : ℕ ↦ c m * z ^ m / (m ! : ℂ)) (F z))
    (hF_norm : ∀ z : ℂ, Summable (fun m : ℕ ↦ ‖c m * z ^ m / (m ! : ℂ)‖)) (x : ℂ) :
    HasSum (fun N : ℕ ↦
        ((-1 : ℂ) ^ N / ((2 : ℂ) ^ N * (N ! : ℂ)) *
          ∑ m ∈ range (N + 1), (ascPochhammer ℂ m).eval (-(N : ℂ)) * c m *
            (2 : ℂ) ^ m / (m ! : ℂ)) * x ^ N)
      (Complex.exp (-x / 2) * F x) := by
  have hexp : HasSum (fun j : ℕ ↦ ((-1 / 2 : ℂ) ^ j / (j ! : ℂ)) * x ^ j)
      (Complex.exp (-x / 2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-x / 2)
    refine h.congr_fun fun j ↦ ?_
    rw [show -x / 2 = (-1 / 2 : ℂ) * x by ring, mul_pow]
    ring
  have hF' : HasSum (fun m : ℕ ↦ (c m / (m ! : ℂ)) * x ^ m) (F x) :=
    (hF x).congr_fun fun m ↦ by ring
  have hF'_norm : Summable (fun m : ℕ ↦ ‖(c m / (m ! : ℂ)) * x ^ m‖) :=
    (hF_norm x).congr fun m ↦ by congr 1; ring
  have hexp_norm : Summable (fun j : ℕ ↦ ‖((-1 / 2 : ℂ) ^ j / (j ! : ℂ)) * x ^ j‖) := by
    have hsumm : Summable (fun j : ℕ ↦ ‖(-1 / 2 : ℂ) * x‖ ^ j / (j ! : ℝ)) :=
      NormedSpace.expSeries_div_summable (𝔸 := ℝ) (‖(-1 / 2 : ℂ) * x‖)
    refine hsumm.congr fun j ↦ ?_
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    ring
  have hprod := hasSum_sum_range_mul_of_summable_norm hexp_norm hF'_norm
  rw [hexp.tsum_eq, hF'.tsum_eq] at hprod
  refine hprod.congr_fun fun N ↦ ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun k ↦ ((-1 / 2 : ℂ) ^ k / (k ! : ℂ)) * x ^ k *
      (c (N - k) / ((N - k)! : ℂ) * x ^ (N - k))) (N + 1)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hsub1 : N + 1 - 1 - m = N - m := by omega
  have hsub2 : N - (N - m) = m := Nat.sub_sub_self hmN
  rw [hsub1, hsub2]
  have hchoose : ((N.choose m * m ! * (N - m)! : ℕ) : ℂ) = (N ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmN
  have hpoch := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) N m
  have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hNm_ne : ((N - m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (N - m).factorial_ne_zero
  have hN_ne : (N ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hc_ne : (N.choose m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmN).ne'
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hpowN : (2 : ℂ) ^ N = (2 : ℂ) ^ (N - m) * (2 : ℂ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmN]
  have hnegN : (-1 : ℂ) ^ N = (-1 : ℂ) ^ (N - m) * (-1 : ℂ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmN]
  have hxN : x ^ N = x ^ (N - m) * x ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmN]
  rw [div_eq_iff hm_ne] at hpoch
  push_cast at hchoose
  rw [show (-1 / 2 : ℂ) = (-1 : ℂ) / 2 by ring, div_pow, hpowN, hnegN, hxN, ← hchoose, hpoch]
  field_simp [hm_ne, hNm_ne, hN_ne, hc_ne, h2_ne]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  simp [sq, hsign]

/-- Even-index coefficient extraction for
`exp (-x / 2) * ∑' m, c m * x ^ m / m! = ∑' N, g N * x ^ N`. -/
theorem exp_neg_half_mul_series_even_coeff {c g : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, HasSum (fun m : ℕ ↦ c m * z ^ m / (m ! : ℂ)) (F z))
    (hF_norm : ∀ z : ℂ, Summable (fun m : ℕ ↦ ‖c m * z ^ m / (m ! : ℂ)‖))
    (hg : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun N : ℕ ↦ g N * w ^ N) (Complex.exp (-w / 2) * F w))
    (n : ℕ) :
    ∑ m ∈ range (2 * n + 1), (ascPochhammer ℂ m).eval (-(2 * n : ℂ)) * c m *
        (2 : ℂ) ^ m / (m ! : ℂ) =
      (2 : ℂ) ^ (4 * n) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (1 / 2) * g (2 * n) := by
  have hcoeff := powerSeries_coeff_eq_of_hasSum
    (fun w _ ↦ hasSum_exp_neg_half_mul_series hF hF_norm w) hg (2 * n)
  have h2n := factorial_two_mul_eq n
  have h2n_ne : ((2 * n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
  have hpow_ne : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hone : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [hone, one_div, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hpow_ne h2n_ne)] at hcoeff
  push_cast at hcoeff
  rw [hcoeff, h2n, show 4 * n = 2 * n + 2 * n by omega, pow_add]
  ring

/-- Odd-index coefficient extraction for
`exp (-x / 2) * ∑' m, c m * x ^ m / m! = ∑' N, g N * x ^ N`. -/
theorem exp_neg_half_mul_series_odd_coeff {c g : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, HasSum (fun m : ℕ ↦ c m * z ^ m / (m ! : ℂ)) (F z))
    (hF_norm : ∀ z : ℂ, Summable (fun m : ℕ ↦ ‖c m * z ^ m / (m ! : ℂ)‖))
    (hg : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun N : ℕ ↦ g N * w ^ N) (Complex.exp (-w / 2) * F w))
    (n : ℕ) :
    ∑ m ∈ range (2 * n + 2), (ascPochhammer ℂ m).eval (-(2 * n + 1 : ℂ)) * c m *
        (2 : ℂ) ^ m / (m ! : ℂ) =
      -(2 : ℂ) ^ (4 * n + 1) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (3 / 2) * g (2 * n + 1) := by
  have hcoeff := powerSeries_coeff_eq_of_hasSum
    (fun w _ ↦ hasSum_exp_neg_half_mul_series hF hF_norm w) hg (2 * n + 1)
  have h2n1 := factorial_two_mul_add_one_eq n
  have h2n1_ne : ((2 * n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n + 1).factorial_ne_zero
  have hpow_ne : (2 : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hneg : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hneg, neg_div, one_div, neg_mul, neg_eq_iff_eq_neg,
    inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hpow_ne h2n1_ne)] at hcoeff
  push_cast at hcoeff
  rw [hcoeff, h2n1, show 4 * n + 1 = (2 * n + 1) + 2 * n by omega, pow_add]
  ring

/-- Even-index terminating `_{p+1}F_q(2)` extraction from `exp (-w / 2) * ₚF_q(a; b; w)`. -/
theorem exp_neg_half_mul_generalized_even_coeff {p q : ℕ} (hpq : p < q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ) (hb : ∀ j : Fin q, ∀ m : ℕ, b j + m ≠ 0)
    {g : ℕ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun N : ℕ ↦ g N * w ^ N) (Complex.exp (-w / 2) * Hypergeometric.generalized a b w))
    (n : ℕ) :
    Hypergeometric.generalized (Fin.cons (-(2 * n : ℂ)) a) b 2 =
      (2 : ℂ) ^ (4 * n) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (1 / 2) * g (2 * n) := by
  let c : ℕ → ℂ := fun m ↦
    (∏ i : Fin p, (ascPochhammer ℂ m).eval (a i)) /
      (∏ j : Fin q, (ascPochhammer ℂ m).eval (b j))
  have hF : ∀ z : ℂ, HasSum (fun m : ℕ ↦ c m * z ^ m / (m ! : ℂ))
      (Hypergeometric.generalized a b z) := fun z ↦ by
    refine (Hypergeometric.hasSum_generalized_of_lt hpq a
      (fun j m ↦ hb j m) z).congr_fun fun m ↦ ?_
    simp [c, Hypergeometric.generalizedCoeff_def]; ring
  have hF_norm : ∀ z : ℂ, Summable (fun m : ℕ ↦ ‖c m * z ^ m / (m ! : ℂ)‖) := fun z ↦ by
    refine ((Hypergeometric.summable_generalizedCoeff_of_lt hpq a
      (fun j m ↦ hb j m) z).norm).congr fun m ↦ ?_
    congr 1; simp [c, Hypergeometric.generalizedCoeff_def]; ring
  have hev := exp_neg_half_mul_series_even_coeff hF hF_norm hg n
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * n) b 2
    (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def]
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  have hsum : (∑ x ∈ range (2 * n + 1),
      (ascPochhammer ℂ x).eval (-(2 * (n : ℂ))) *
        (∏ i : Fin p, (ascPochhammer ℂ x).eval (a i)) * (2 : ℂ) ^ x /
        ((x ! : ℂ) * ∏ j : Fin q, (ascPochhammer ℂ x).eval (b j))) =
      ∑ m ∈ range (2 * n + 1),
        (ascPochhammer ℂ m).eval (-(2 * (n : ℂ))) * c m * (2 : ℂ) ^ m / (m ! : ℂ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [c]; ring
  rw [hsum, hev]

/-- Odd-index terminating `_{p+1}F_q(2)` extraction from `exp (-w / 2) * ₚF_q(a; b; w)`. -/
theorem exp_neg_half_mul_generalized_odd_coeff {p q : ℕ} (hpq : p < q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ) (hb : ∀ j : Fin q, ∀ m : ℕ, b j + m ≠ 0)
    {g : ℕ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun N : ℕ ↦ g N * w ^ N) (Complex.exp (-w / 2) * Hypergeometric.generalized a b w))
    (n : ℕ) :
    Hypergeometric.generalized (Fin.cons (-(2 * n + 1 : ℂ)) a) b 2 =
      -(2 : ℂ) ^ (4 * n + 1) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (3 / 2) * g (2 * n + 1) := by
  let c : ℕ → ℂ := fun m ↦
    (∏ i : Fin p, (ascPochhammer ℂ m).eval (a i)) /
      (∏ j : Fin q, (ascPochhammer ℂ m).eval (b j))
  have hF : ∀ z : ℂ, HasSum (fun m : ℕ ↦ c m * z ^ m / (m ! : ℂ))
      (Hypergeometric.generalized a b z) := fun z ↦ by
    refine (Hypergeometric.hasSum_generalized_of_lt hpq a
      (fun j m ↦ hb j m) z).congr_fun fun m ↦ ?_
    simp [c, Hypergeometric.generalizedCoeff_def]; ring
  have hF_norm : ∀ z : ℂ, Summable (fun m : ℕ ↦ ‖c m * z ^ m / (m ! : ℂ)‖) := fun z ↦ by
    refine ((Hypergeometric.summable_generalizedCoeff_of_lt hpq a
      (fun j m ↦ hb j m) z).norm).congr fun m ↦ ?_
    congr 1; simp [c, Hypergeometric.generalizedCoeff_def]; ring
  have hodd := exp_neg_half_mul_series_odd_coeff hF hF_norm hg n
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * n + 1) b 2
    (i₀ := 0) (by simp), Hypergeometric.terminatingGeneralized_def]
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  have hsum : (∑ x ∈ range (2 * n + 1 + 1),
      (ascPochhammer ℂ x).eval (-(2 * (n : ℂ) + 1)) *
        (∏ i : Fin p, (ascPochhammer ℂ x).eval (a i)) * (2 : ℂ) ^ x /
        ((x ! : ℂ) * ∏ j : Fin q, (ascPochhammer ℂ x).eval (b j))) =
      ∑ m ∈ range (2 * n + 2),
        (ascPochhammer ℂ m).eval (-(2 * (n : ℂ) + 1)) * c m * (2 : ℂ) ^ m / (m ! : ℂ) := by
    rw [Nat.add_assoc (2 * n) 1 1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [c]; ring
  rw [hsum, hodd]

/-! ### 2. `HasSum` Expansions for `₀F₁(; b; w ^ 2 / 16)` Combinations -/

/-- Helper `HasSum` for `₀F₁(; b; w ^ 2 / 16)` expanded in even powers `w ^ (2 * k)`. -/
theorem hasSum_zeroF1_sq_div_sixteen {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (w : ℂ) :
    HasSum (fun N : ℕ ↦
        (if Even N then
          ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
            (ascPochhammer ℂ (N / 2)).eval b)⁻¹
        else 0) * w ^ N)
      (Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b] (w ^ 2 / 16)) := by
  have hs := Hypergeometric.hasSum_generalized_of_lt (by omega : 0 < 1 + 1)
    (![] : Fin 0 → ℂ) (b := ![b]) (fun j n ↦ by fin_cases j; exact hb n) (w ^ 2 / 16)
  have hcomp : HasSum (fun N : ℕ ↦
      if Even N then
        Hypergeometric.generalizedCoeff (![] : Fin 0 → ℂ) ![b] 1 (N / 2) *
          (w ^ 2 / 16) ^ (N / 2)
      else 0)
      (Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b] (w ^ 2 / 16)) := by
    rw [← Function.Injective.hasSum_iff (g := fun k : ℕ ↦ 2 * k)
      (fun _ _ h ↦ by dsimp at h; omega)]
    · refine hs.congr_fun fun k ↦ ?_
      simp [Nat.mul_div_right k (by omega : 0 < 2)]
    · intro N hN
      by_cases he : Even N
      · rcases he with ⟨k, rfl⟩
        exact absurd ⟨k, two_mul k⟩ hN
      · simp [he]
  refine hcomp.congr_fun fun N ↦ ?_
  by_cases he : Even N
  · rcases he with ⟨k, rfl⟩
    rw [← two_mul]
    have he2 : Even (2 * k) := Even.mul_right even_two k
    have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by omega : 0 < 2)
    simp only [he2, ↓reduceIte, hdiv, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero,
      Fin.prod_univ_one, Matrix.cons_val_zero, one_pow, mul_one, div_pow, pow_mul]
    rw [show (16 : ℂ) = 2 ^ 4 by norm_num]
    field_simp
  · simp [he]

/-- Helper `HasSum` for `w * ₀F₁(; b; w ^ 2 / 16)` expanded in odd powers `w ^ (2 * k + 1)`. -/
theorem hasSum_mul_zeroF1_sq_div_sixteen {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (w : ℂ) :
    HasSum (fun N : ℕ ↦
        (if Odd N then
          ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
            (ascPochhammer ℂ (N / 2)).eval b)⁻¹
        else 0) * w ^ N)
      (w * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b] (w ^ 2 / 16)) := by
  have hs := (hasSum_zeroF1_sq_div_sixteen hb w).mul_left w
  have hshift : HasSum (fun N : ℕ ↦ if N = 0 then (0 : ℂ) else
      w * ((if Even (N - 1) then
        ((2 : ℂ) ^ (4 * ((N - 1) / 2)) * (((N - 1) / 2)! : ℂ) *
          (ascPochhammer ℂ ((N - 1) / 2)).eval b)⁻¹
      else 0) * w ^ (N - 1)))
      (w * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b] (w ^ 2 / 16)) := by
    rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
    simpa only [↓reduceIte, sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel] using hs
  refine hshift.congr_fun fun N ↦ ?_
  cases N with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases he : Even m
    · have hodd : Odd (m + 1) := he.add_one
      have hdiv : (m + 1) / 2 = m / 2 := by obtain ⟨k, rfl⟩ := he; omega
      simp only [he, ↓reduceIte, hodd, hdiv, pow_succ]
      ring
    · have hnot : ¬ Odd (m + 1) := fun ho ↦
        he (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho))
      simp [he, hnot]

/-- Helper `HasSum` for `₀F₁(; b₀; w ^ 2 / 16) + c₁ * w * ₀F₁(; b₁; w ^ 2 / 16)`. -/
theorem hasSum_zeroF1_add_mul_zeroF1 {b₀ b₁ : ℂ} (hb₀ : ∀ n : ℕ, b₀ + n ≠ 0)
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (c₁ w : ℂ) :
    HasSum (fun N : ℕ ↦
        (if Even N then
          ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
            (ascPochhammer ℂ (N / 2)).eval b₀)⁻¹
        else
          c₁ * ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
            (ascPochhammer ℂ (N / 2)).eval b₁)⁻¹) * w ^ N)
      (Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b₀] (w ^ 2 / 16) +
        c₁ * w * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b₁] (w ^ 2 / 16)) := by
  have hs := (hasSum_zeroF1_sq_div_sixteen hb₀ w).add
    ((hasSum_mul_zeroF1_sq_div_sixteen hb₁ w).mul_left c₁)
  rw [← mul_assoc] at hs
  refine hs.congr_fun fun N ↦ ?_
  by_cases he : Even N
  · have hnot : ¬ Odd N := Nat.not_odd_iff_even.mpr he
    simp [he, hnot]
  · have hodd : Odd N := Nat.not_even_iff_odd.mp he
    simp [he, hodd]; ring

/-- Helper `HasSum` for `w ^ 2 * ₀F₁(; b; w ^ 2 / 16)`. -/
theorem hasSum_sq_mul_zeroF1_sq_div_sixteen {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (w : ℂ) :
    HasSum (fun N : ℕ ↦
        (if Even N ∧ 2 ≤ N then
          ((2 : ℂ) ^ (4 * ((N - 2) / 2)) * (((N - 2) / 2)! : ℂ) *
            (ascPochhammer ℂ ((N - 2) / 2)).eval b)⁻¹
        else 0) * w ^ N)
      (w ^ 2 * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b] (w ^ 2 / 16)) := by
  have hs := (hasSum_zeroF1_sq_div_sixteen hb w).mul_left (w ^ 2)
  have hshift : HasSum (fun N : ℕ ↦ if N < 2 then (0 : ℂ) else
      w ^ 2 * ((if Even (N - 2) then
        ((2 : ℂ) ^ (4 * ((N - 2) / 2)) * (((N - 2) / 2)! : ℂ) *
          (ascPochhammer ℂ ((N - 2) / 2)).eval b)⁻¹
      else 0) * w ^ (N - 2)))
      (w ^ 2 * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b] (w ^ 2 / 16)) := by
    rw [← hasSum_nat_add_iff' 2, sum_range_succ, range_one, sum_singleton]
    have h0 : (0 : ℕ) < 2 := by decide
    have h1 : (1 : ℕ) < 2 := by decide
    simp only [h0, h1, ↓reduceIte, add_zero, sub_zero,
      show ∀ m : ℕ, ¬ (m + 2 < 2) by intro m; omega, Nat.add_sub_cancel]
    exact hs
  refine hshift.congr_fun fun N ↦ ?_
  by_cases hN2 : N < 2
  · have hnot : ¬ (Even N ∧ 2 ≤ N) := fun h ↦ by omega
    simp [hN2, hnot]
  · have hle : 2 ≤ N := by omega
    have heiff : Even (N - 2) ↔ Even N := by
      simp [Nat.even_sub hle]
    simp only [hN2, ↓reduceIte, hle, and_true]
    by_cases he : Even N
    · have he' : Even (N - 2) := heiff.mpr he
      simp only [he, he', ↓reduceIte]
      have hpow : w ^ N = w ^ 2 * w ^ (N - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow]; ring
    · have he' : ¬ Even (N - 2) := fun h ↦ he (heiff.mp h)
      simp [he, he']

/-! ### 3. Universal `₂F₂` and `₁F₂` Contiguous Decompositions -/

/-- Universal decomposition
`₂F₂(a, d + 1; b, d; x) = ₁F₁(a; b; x) + (a * x / (d * b)) * ₁F₁(a + 1; b + 1; x)`. -/
theorem generalized_two_two_succ_div_eq {a b d : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (x : ℂ) :
    Hypergeometric.generalized ![a, d + 1] ![b, d] x =
      Hypergeometric.generalized ![a] ![b] x +
        a * x / (d * b) * Hypergeometric.generalized ![a + 1] ![b + 1] x := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1 : ∀ n : ℕ, (b + 1) + n ≠ 0 := fun n heq ↦ by
    apply hb (n + 1); push_cast; linear_combination heq
  have hs0 := Hypergeometric.hasSum_generalized_of_lt (by omega : 2 < 2 + 1)
    ![a, d + 1] (b := ![b, d]) (fun j n ↦ by fin_cases j <;> simp [hb n, hd n]) x
  have hs1 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
    ![a] (b := ![b]) (fun j n ↦ by fin_cases j; exact hb n) x
  have hs2 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
    ![a + 1] (b := ![b + 1]) (fun j n ↦ by fin_cases j; exact hb1 n) x
  have hs2_shift : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
      a * x / (d * b) * Hypergeometric.generalizedCoeff ![a + 1] ![b + 1] 1 (k - 1) * x ^ (k - 1))
      (a * x / (d * b) * Hypergeometric.generalized ![a + 1] ![b + 1] x) := by
    rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
    simpa only [↓reduceIte, sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel, mul_assoc] using
      hs2.mul_left (a * x / (d * b))
  rw [← hs0.tsum_eq, ← (hs1.add hs2_shift).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    have hds := ascPochhammer_succ_div hd (m + 1)
    have ha1 := Hypergeometric.ascPochhammer_eval_succ_left m a
    have hb_succ := Hypergeometric.ascPochhammer_eval_succ_left m b
    have hdk : (ascPochhammer ℂ (m + 1)).eval d ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hd j (by linear_combination hj)
    have hbk : (ascPochhammer ℂ (m + 1)).eval b ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hb j (by linear_combination hj)
    have hbm : (ascPochhammer ℂ m).eval (b + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hb1 j (by linear_combination hj)
    have hm1_ne : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [div_eq_iff hdk] at hds
    rw [hds, ha1, hb_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ']
    field_simp [hd0, hb0, hdk, hbm, hm1_ne, hm_ne]

/-- Universal decomposition
`₁F₂(c + 1; b, c; z) = ₀F₁(; b; z) + (z / (c * b)) * ₀F₁(; b + 1; z)`. -/
theorem generalized_one_two_succ_div_eq {b c : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (hc : ∀ n : ℕ, c + n ≠ 0) (z : ℂ) :
    Hypergeometric.generalized ![c + 1] ![b, c] z =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b] z +
        z / (c * b) * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b + 1] z := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1 : ∀ n : ℕ, (b + 1) + n ≠ 0 := fun n heq ↦ by
    apply hb (n + 1); push_cast; linear_combination heq
  have hs0 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 2 + 1)
    ![c + 1] (b := ![b, c]) (fun j n ↦ by fin_cases j <;> simp [hb n, hc n]) z
  have hs1 := Hypergeometric.hasSum_generalized_of_lt (by omega : 0 < 1 + 1)
    (![] : Fin 0 → ℂ) (b := ![b]) (fun j n ↦ by fin_cases j; exact hb n) z
  have hs2 := Hypergeometric.hasSum_generalized_of_lt (by omega : 0 < 1 + 1)
    (![] : Fin 0 → ℂ) (b := ![b + 1]) (fun j n ↦ by fin_cases j; exact hb1 n) z
  have hs2_shift : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
      z / (c * b) * Hypergeometric.generalizedCoeff (![] : Fin 0 → ℂ) ![b + 1] 1 (k - 1) *
        z ^ (k - 1))
      (z / (c * b) * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![b + 1] z) := by
    rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
    simpa only [↓reduceIte, sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel, mul_assoc] using
      hs2.mul_left (z / (c * b))
  rw [← hs0.tsum_eq, ← (hs1.add hs2_shift).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    have hcs := ascPochhammer_succ_div hc (m + 1)
    have hb_succ := Hypergeometric.ascPochhammer_eval_succ_left m b
    have hck : (ascPochhammer ℂ (m + 1)).eval c ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hc j (by linear_combination hj)
    have hbk : (ascPochhammer ℂ (m + 1)).eval b ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hb j (by linear_combination hj)
    have hbm : (ascPochhammer ℂ m).eval (b + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hb1 j (by linear_combination hj)
    have hm1_ne : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [div_eq_iff hck] at hcs
    rw [hcs, hb_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
    field_simp [hc0, hb0, hck, hbk, hbm, hm1_ne, hm_ne]

end

end Papers.arxiv_2608_05192
