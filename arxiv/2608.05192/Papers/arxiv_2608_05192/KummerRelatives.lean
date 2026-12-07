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

public import Papers.arxiv_2608_05192.SeriesExtraction

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial

/-!
# Section 1.3 Classical Kummer Identities and Contiguous `₂F₂` / `₃F₂(2)` Relatives

This module formalizes the Section 1.3 cited hypergeometric identities of Rathie, Qi, and Lim
(`arXiv:2608.05192v2`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Kummer's second theorem `(1.4)`** (`kummer_second_theorem`) and terminating `₂F₁(2)` formulas
   `(1.5)`–`(1.6)` (`terminating_2F1_two_even`, `terminating_2F1_two_odd`).
2. **Rathie–Nagar contiguous Kummer identities `(1.7)`–`(1.10)`** (`rathie_nagar_kummer_plus_one`,
   `rathie_nagar_2F1_plus_one_even`, `rathie_nagar_2F1_plus_one_odd`,
   `rathie_nagar_kummer_minus_one`, `rathie_nagar_2F1_minus_one_even`,
   `rathie_nagar_2F1_minus_one_odd`).
3. **Rathie–Pogány `(1.11)`** (`rathie_pogany_2F2`) and **Kim–Choi–Rathie `(1.13)`–`(1.14)`**
   (`kim_choi_rathie_3F2_even`, `kim_choi_rathie_3F2_odd`).
4. **Kim–Rakha–Rathie `(1.12)`** (`kim_rakha_rathie_kummer_plus_two`) and **Awad et al.
   `(1.15)`–`(1.17)`** (`awad_2F2`, `awad_3F2_even`, `awad_3F2_odd`).
-/

@[expose] public section

namespace Papers.arxiv_2608_05192

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology Real

/-! ### 1. Kummer's Second Theorem and Terminating `₂F₁(2)` Formulas (`(1.4)`–`(1.6)`) -/

/-- **Kummer's second theorem** `(1.4)`: for `2a ∉ ℤ_0^-`,
`exp (-x / 2) * ₁F₁(a; 2a; x) = ₀F₁(; a + 1/2; x^2 / 16)`. -/
theorem kummer_second_theorem {a : ℂ} (ha : ∀ n : ℕ, 2 * a + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a] ![2 * a] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) := by
  rw [Hypergeometric.generalized_one_one_eq_kummerM]
  have ha_half : ∀ n : ℕ, (a + 1 / 2) + n ≠ 0 := fun n heq ↦ by
    apply ha (2 * n + 1); push_cast; linear_combination 2 * heq
  have hkb := Complex.kummerM_half_eq_exp_mul_regularizedHGFun ha (-Complex.I * x / 2)
  have h2a : (2 * a) / 2 = a := by ring
  have hw : 2 * Complex.I * (-Complex.I * x / 2) = x := by
    calc 2 * Complex.I * (-Complex.I * x / 2) = -(Complex.I * Complex.I) * x := by ring
      _ = x := by rw [Complex.I_mul_I]; ring
  have hIw : Complex.I * (-Complex.I * x / 2) = x / 2 := by
    calc Complex.I * (-Complex.I * x / 2) = -(Complex.I * Complex.I) * (x / 2) := by ring
      _ = x / 2 := by rw [Complex.I_mul_I]; ring
  have hw2 : -((-Complex.I * x / 2) / 2) ^ 2 = x ^ 2 / 16 := by
    calc -((-Complex.I * x / 2) / 2) ^ 2 = -(Complex.I * Complex.I) * (x ^ 2 / 16) := by ring
      _ = x ^ 2 / 16 := by rw [Complex.I_mul_I]; ring
  rw [h2a, hw, hIw, hw2, show (2 * a + 1) / 2 = a + 1 / 2 by ring] at hkb
  rw [hkb, Hypergeometric.generalized_eq_gamma_prod_mul_regularizedHGFun (![] : Fin 0 → ℂ)
    (b := ![a + 1 / 2]) (fun j n ↦ by fin_cases j; exact ha_half n)]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, List.ofFn_zero, Multiset.coe_nil,
    List.ofFn_succ, List.ofFn_zero, Multiset.coe_singleton, ← mul_assoc, ← Complex.exp_add]
  ring_nf
  simp

private lemma exp_neg_half_mul_generalized_even_of_cons {p q : ℕ} (hpq : p < q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ) (hb : ∀ (j : Fin q) (m : ℕ), b j + m ≠ 0)
    (b₀ : ℂ) {g : ℕ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun N : ℕ ↦ g N * w ^ N) (Complex.exp (-w / 2) * Hypergeometric.generalized a b w))
    (hg_even : ∀ n : ℕ, g (2 * n) =
      ((2 : ℂ) ^ (4 * n) * (n ! : ℂ) * (ascPochhammer ℂ n).eval b₀)⁻¹)
    (n : ℕ) :
    Hypergeometric.generalized (Fin.cons (-(2 * n : ℂ)) a) b 2 =
      (ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval b₀ := by
  have hev := exp_neg_half_mul_generalized_even_coeff hpq a b hb hg n
  have hneg : -(2 * (n : ℂ)) = -(2 * n : ℂ) := by ring
  rw [hneg] at hev
  rw [hev, hg_even n, ← div_eq_mul_inv,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : ℂ) ≠ 0))]

/-- Terminating Kummer specialization `(1.5)`: for `2a ∉ ℤ_0^-` and `n : ℕ`,
`₂F₁(-2n, a; 2a; 2) = (1/2)_n / (a + 1/2)_n`. -/
theorem terminating_2F1_two_even {a : ℂ} (ha : ∀ m : ℕ, 2 * a + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n : ℂ), a] ![2 * a] 2 =
      (ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2) := by
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 1); push_cast; linear_combination 2 * heq
  have hev := exp_neg_half_mul_generalized_even_of_cons (by omega : 1 < 1 + 1) ![a] ![2 * a]
    (fun j m ↦ by fin_cases j; exact ha m) (a + 1 / 2)
    (fun w _ ↦ kummer_second_theorem ha w ▸ hasSum_zeroF1_sq_div_sixteen ha_half w)
    (fun k ↦ by simp [Even.mul_right even_two k, Nat.mul_div_right k (by omega : 0 < 2)]) n
  have hcons : (Fin.cons (-(2 * n : ℂ)) ![a] : Fin 2 → ℂ) = ![-(2 * n : ℂ), a] := by
    ext i; fin_cases i <;> simp
  rwa [hcons] at hev

/-- Terminating Kummer specialization `(1.6)`: for `2a ∉ ℤ_0^-` and `n : ℕ`,
`₂F₁(-2n - 1, a; 2a; 2) = 0`. -/
theorem terminating_2F1_two_odd {a : ℂ} (ha : ∀ m : ℕ, 2 * a + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n + 1 : ℂ), a] ![2 * a] 2 = 0 := by
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 1); push_cast; linear_combination 2 * heq
  have hodd := exp_neg_half_mul_generalized_odd_coeff (by omega : 1 < 1 + 1) ![a] ![2 * a]
    (fun j m ↦ by fin_cases j; exact ha m)
    (fun w _ ↦ kummer_second_theorem ha w ▸ hasSum_zeroF1_sq_div_sixteen ha_half w) n
  have hcons : (Fin.cons (-(2 * (n : ℂ) + 1)) ![a] : Fin 2 → ℂ) = ![-(2 * n + 1 : ℂ), a] := by
    ext i; fin_cases i <;> simp
  rw [hcons] at hodd
  have hnot : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  rw [hodd]
  simp [hnot]

/-! ### 2. Contiguous Kummer Relatives and `₂F₂` / `₃F₂(2)` Formulas (`(1.7)`–`(1.17)`) -/

private lemma rathie_nagar_kummer_plus_one_of_ne_zero {a : ℂ} (ha0' : a ≠ 0)
    (ha : ∀ n : ℕ, 2 * a + 1 + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a] ![2 * a + 1] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) -
        x / (2 * (2 * a + 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) := by
  have ha0 : 2 * a + 1 ≠ 0 := by simpa using ha 0
  have ha2 : ∀ n : ℕ, 2 * a + n ≠ 0 := fun n ↦ by
    cases n with
    | zero => simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha0'
    | succ m =>
      have hm := ha m
      intro heq
      apply hm
      push_cast at heq ⊢
      linear_combination heq
  have ha_plus1 : ∀ n : ℕ, 2 * (a + 1) + n ≠ 0 := fun n heq ↦ by
    apply ha (n + 1); push_cast; linear_combination heq
  have hrel : Hypergeometric.generalized ![a] ![2 * a] x -
      Hypergeometric.generalized ![a] ![2 * a + 1] x =
      x / (2 * (2 * a + 1)) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1)] x := by
    have hs1 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a] (b := ![2 * a]) (fun j m ↦ by fin_cases j; exact ha2 m) x
    have hs2 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a] (b := ![2 * a + 1]) (fun j m ↦ by fin_cases j; exact ha m) x
    have hs3 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a + 1] (b := ![2 * (a + 1)]) (fun j m ↦ by fin_cases j; exact ha_plus1 m) x
    have hs3_shift : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
        x / (2 * (2 * a + 1)) *
          Hypergeometric.generalizedCoeff ![a + 1] ![2 * (a + 1)] 1 (k - 1) * x ^ (k - 1))
        (x / (2 * (2 * a + 1)) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1)] x) := by
      rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
      simpa only [↓reduceIte, sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel, mul_assoc] using
        hs3.mul_left (x / (2 * (2 * a + 1)))
    rw [← (hs1.sub hs2).tsum_eq, ← hs3_shift.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Matrix.cons_val_zero, one_pow,
        mul_one]
      have ha_succ := Hypergeometric.ascPochhammer_eval_succ_left m a
      have h2a_succ := Hypergeometric.ascPochhammer_eval_succ_left m (2 * a)
      have h2a1_left := Hypergeometric.ascPochhammer_eval_succ_left m (2 * a + 1)
      have h2a1_right := ascPochhammer_succ_eval m (2 * a + 1)
      have h2a1_rel : (2 * a + 1) * (ascPochhammer ℂ m).eval ((2 * a + 1) + 1) =
          (ascPochhammer ℂ m).eval (2 * a + 1) * (2 * a + 1 + (m : ℂ)) :=
        h2a1_left.symm.trans h2a1_right
      have h2a1m : (ascPochhammer ℂ m).eval (2 * a + 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact ha j (by linear_combination hj)
      have h2a2m : (ascPochhammer ℂ m).eval (2 * (a + 1)) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact ha_plus1 j (by linear_combination hj)
      have h2a1m_ne : 2 * a + 1 + (m : ℂ) ≠ 0 := by
        simpa [add_assoc] using ha m
      have hm1_ne : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [show 2 * (a + 1) = (2 * a + 1) + 1 by ring] at h2a2m ⊢
      rw [ha_succ, h2a_succ, h2a1_right, ← h2a1_rel, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ']
      have h_rhs : x / (2 * (2 * a + 1)) *
          ((ascPochhammer ℂ m).eval (a + 1) /
            ((m ! : ℂ) * (ascPochhammer ℂ m).eval (2 * a + 1 + 1))) *
          x ^ m =
          (x * (ascPochhammer ℂ m).eval (a + 1) * x ^ m) /
          (2 * (m ! : ℂ) * ((2 * a + 1) * (ascPochhammer ℂ m).eval (2 * a + 1 + 1))) := by
        rw [div_mul_div_comm, div_mul_eq_mul_div]
        congr 1; ring
      rw [h_rhs, div_mul_eq_mul_div, div_mul_eq_mul_div, h2a1_rel]
      have hm1c : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      have hd1 : ((m : ℂ) + 1) * (m ! : ℂ) * (2 * a * (ascPochhammer ℂ m).eval (2 * a + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hm1c hm_ne) (mul_ne_zero (mul_ne_zero two_ne_zero ha0') h2a1m)
      have hd2 : ((m : ℂ) + 1) * (m ! : ℂ) *
          ((ascPochhammer ℂ m).eval (2 * a + 1) * (2 * a + 1 + (m : ℂ))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hm1c hm_ne) (mul_ne_zero h2a1m h2a1m_ne)
      have hd3 : 2 * (m ! : ℂ) *
          ((ascPochhammer ℂ m).eval (2 * a + 1) * (2 * a + 1 + (m : ℂ))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hm_ne) (mul_ne_zero h2a1m h2a1m_ne)
      rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
      ring
  have hmul := congrArg (Complex.exp (-x / 2) * ·) hrel
  rw [mul_sub, kummer_second_theorem ha2 x] at hmul
  have hk2 := kummer_second_theorem ha_plus1 x
  rw [show (a + 1) + 1 / 2 = a + 3 / 2 by ring] at hk2
  have hterm2 : Complex.exp (-x / 2) *
      (x / (2 * (2 * a + 1)) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1)] x) =
      x / (2 * (2 * a + 1)) *
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) := by
    calc Complex.exp (-x / 2) *
          (x / (2 * (2 * a + 1)) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1)] x) =
        x / (2 * (2 * a + 1)) *
          (Complex.exp (-x / 2) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1)] x) := by ring
      _ = _ := by rw [hk2]
  rw [hterm2] at hmul
  linear_combination -hmul

/-- Rathie–Nagar identity `(1.7)`: for `2a + 1 ∉ ℤ_0^-`,
`exp (-x / 2) * ₁F₁(a; 2a + 1; x)`
`= ₀F₁(; a + 1/2; x^2 / 16) - x / (2(2a + 1)) * ₀F₁(; a + 3/2; x^2 / 16)`. -/
theorem rathie_nagar_kummer_plus_one {a : ℂ} (ha : ∀ n : ℕ, 2 * a + 1 + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a] ![2 * a + 1] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) -
        x / (2 * (2 * a + 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hlhs : Hypergeometric.generalized ![(0 : ℂ)] ![2 * (0 : ℂ) + 1] x = 1 :=
      Hypergeometric.generalized_eq_one_of_upper_zero (![2 * (0 : ℂ) + 1]) x (i₀ := 0) rfl
    rw [hlhs, mul_one, zero_add, zero_add, mul_zero, zero_add, mul_one]
    have ha_half : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := fun n heq ↦ by
      apply ha (2 * n); push_cast; linear_combination 2 * heq
    have ha_three_half : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := fun n heq ↦ by
      apply ha (2 * n + 2); push_cast; linear_combination 2 * heq
    have hs := hasSum_zeroF1_add_mul_zeroF1 ha_half ha_three_half (-1 / 2 : ℂ) x
    have hexp : HasSum (fun N : ℕ ↦ ((-1 / 2 : ℂ) ^ N / (N ! : ℂ)) * x ^ N)
        (Complex.exp (-x / 2)) := by
      rw [Complex.exp_eq_exp_ℂ]
      have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-x / 2)
      refine h.congr_fun fun N ↦ ?_
      rw [show -x / 2 = (-1 / 2 : ℂ) * x by ring, mul_pow]; ring
    have heq : Complex.exp (-x / 2) =
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![1 / 2] (x ^ 2 / 16) +
          (-1 / 2 : ℂ) * x *
            Hypergeometric.generalized (![] : Fin 0 → ℂ) ![3 / 2] (x ^ 2 / 16) := by
      rw [← hexp.tsum_eq, ← hs.tsum_eq]
      refine tsum_congr fun N ↦ ?_
      by_cases he : Even N
      · rcases he with ⟨k, rfl⟩
        rw [← two_mul]
        have he2 : Even (2 * k) := Even.mul_right even_two k
        have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by omega : 0 < 2)
        simp only [he2, ↓reduceIte, hdiv]
        have h2k := factorial_two_mul_eq k
        have hone : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
        have hpow : (2 : ℂ) ^ (4 * k) = (2 : ℂ) ^ (2 * k) * (2 : ℂ) ^ (2 * k) := by
          rw [← pow_add, show 2 * k + 2 * k = 4 * k by omega]
        rw [show (-1 / 2 : ℂ) = (-1 : ℂ) / 2 by ring, div_pow, hone, h2k, hpow]
        field_simp
      · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
        have hnot : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [hnot, ↓reduceIte, hdiv]
        have h2k1 := factorial_two_mul_add_one_eq k
        have hneg : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        have hpow : (2 : ℂ) ^ (2 * k + 1) = (2 : ℂ) ^ (2 * k) * 2 := by rw [pow_succ]
        have hpow4 : (2 : ℂ) ^ (4 * k) = (2 : ℂ) ^ (2 * k) * (2 : ℂ) ^ (2 * k) := by
          rw [← pow_add, show 2 * k + 2 * k = 4 * k by omega]
        rw [show (-1 / 2 : ℂ) = (-1 : ℂ) / 2 by ring, div_pow, hneg, h2k1, hpow, hpow4]
        field_simp
    rw [heq]
    ring
  · exact rathie_nagar_kummer_plus_one_of_ne_zero ha0 ha x

/-- Terminating Rathie–Nagar specialization `(1.9)`: for `2a + 1 ∉ ℤ_0^-` and `n : ℕ`,
`₂F₁(-2n, a; 2a + 1; 2) = (1/2)_n / (a + 1/2)_n`. -/
theorem rathie_nagar_2F1_plus_one_even {a : ℂ} (ha : ∀ m : ℕ, 2 * a + 1 + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n : ℂ), a] ![2 * a + 1] 2 =
      (ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2) := by
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m); push_cast; linear_combination 2 * heq
  have ha_three_half : ∀ m : ℕ, (a + 3 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 2); push_cast; linear_combination 2 * heq
  have hev := exp_neg_half_mul_generalized_even_of_cons (by omega : 1 < 1 + 1) ![a] ![2 * a + 1]
    (fun j m ↦ by fin_cases j; exact ha m) (a + 1 / 2)
    (fun w _ ↦ by
      rw [rathie_nagar_kummer_plus_one ha w]
      convert hasSum_zeroF1_add_mul_zeroF1 ha_half ha_three_half (-(1 / (2 * (2 * a + 1)))) w
        using 2
      ring)
    (fun k ↦ by simp [Even.mul_right even_two k, Nat.mul_div_right k (by omega : 0 < 2)]) n
  have hcons : (Fin.cons (-(2 * n : ℂ)) ![a] : Fin 2 → ℂ) = ![-(2 * n : ℂ), a] := by
    ext i; fin_cases i <;> simp
  rwa [hcons] at hev

private lemma exp_neg_half_mul_generalized_odd_of_cons {p q : ℕ} (hpq : p < q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ) (hb : ∀ (j : Fin q) (m : ℕ), b j + m ≠ 0)
    (c₁ b₁ : ℂ) (hb₁ : ∀ m : ℕ, b₁ + m ≠ 0) {g : ℕ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun N : ℕ ↦ g N * w ^ N) (Complex.exp (-w / 2) * Hypergeometric.generalized a b w))
    (hg_odd : ∀ n : ℕ, g (2 * n + 1) =
      c₁ * ((2 : ℂ) ^ (4 * n) * (n ! : ℂ) * (ascPochhammer ℂ n).eval b₁)⁻¹)
    (n : ℕ) :
    Hypergeometric.generalized (Fin.cons (-(2 * n + 1 : ℂ)) a) b 2 =
      -(2 * c₁) * ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval b₁) := by
  have hodd := exp_neg_half_mul_generalized_odd_coeff hpq a b hb hg n
  have hneg : -(2 * (n : ℂ) + 1) = -(2 * n + 1 : ℂ) := by ring
  rw [hneg] at hodd
  have h2 : (2 : ℂ) ^ (4 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpoch : (ascPochhammer ℂ n).eval b₁ ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact hb₁ m (by linear_combination hm)
  rw [hodd, hg_odd n, pow_succ]
  simp only [mul_inv]
  field_simp [h2, hfac, hpoch]

/-- Terminating Rathie–Nagar specialization `(1.10)`: for `2a + 1 ∉ ℤ_0^-` and `n : ℕ`,
`₂F₁(-2n - 1, a; 2a + 1; 2) = (3/2)_n / ((2a + 1) * (a + 3/2)_n)`. -/
theorem rathie_nagar_2F1_plus_one_odd {a : ℂ} (ha : ∀ m : ℕ, 2 * a + 1 + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n + 1 : ℂ), a] ![2 * a + 1] 2 =
      (ascPochhammer ℂ n).eval (3 / 2) / ((2 * a + 1) * (ascPochhammer ℂ n).eval (a + 3 / 2)) := by
  have ha0 : 2 * a + 1 ≠ 0 := by simpa using ha 0
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m); push_cast; linear_combination 2 * heq
  have ha_three_half : ∀ m : ℕ, (a + 3 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 2); push_cast; linear_combination 2 * heq
  have hodd := exp_neg_half_mul_generalized_odd_of_cons (by omega : 1 < 1 + 1) ![a] ![2 * a + 1]
    (fun j m ↦ by fin_cases j; exact ha m)
    (-(1 / (2 * (2 * a + 1)))) (a + 3 / 2) ha_three_half
    (fun w _ ↦ by
      rw [rathie_nagar_kummer_plus_one ha w]
      convert hasSum_zeroF1_add_mul_zeroF1 ha_half ha_three_half (-(1 / (2 * (2 * a + 1)))) w
        using 2
      ring)
    (fun k ↦ by
      simp only [Nat.not_even_two_mul_add_one, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]) n
  have hcons : (Fin.cons (-(2 * n + 1 : ℂ)) ![a] : Fin 2 → ℂ) = ![-(2 * n + 1 : ℂ), a] := by
    ext i; fin_cases i <;> simp
  rw [hcons] at hodd
  rw [hodd]
  field_simp [ha0]

/-- Rathie–Nagar identity `(1.8)`: for `2a - 1 ∉ ℤ_0^-`,
`exp (-x / 2) * ₁F₁(a; 2a - 1; x)`
`= ₀F₁(; a - 1/2; x^2 / 16) + x / (2(2a - 1)) * ₀F₁(; a + 1/2; x^2 / 16)`. -/
theorem rathie_nagar_kummer_minus_one {a : ℂ} (ha : ∀ n : ℕ, 2 * a - 1 + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a] ![2 * a - 1] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a - 1 / 2] (x ^ 2 / 16) +
        x / (2 * (2 * a - 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) := by
  have ha0 : 2 * a - 1 ≠ 0 := by simpa using ha 0
  have ha2 : ∀ n : ℕ, 2 * a + n ≠ 0 := fun n heq ↦ by
    apply ha (n + 1); push_cast; linear_combination heq
  have ha_sub1 : ∀ n : ℕ, 2 * (a - 1) + 1 + n ≠ 0 := fun n heq ↦ by
    apply ha n; linear_combination heq
  have hrel : Hypergeometric.generalized ![a] ![2 * a - 1] x =
      Hypergeometric.generalized ![a - 1] ![2 * a - 1] x +
        x / (2 * a - 1) * Hypergeometric.generalized ![a] ![2 * a] x := by
    have hs1 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a] (b := ![2 * a - 1]) (fun j m ↦ by fin_cases j; exact ha m) x
    have hs2 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a - 1] (b := ![2 * a - 1]) (fun j m ↦ by fin_cases j; exact ha m) x
    have hs3 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a] (b := ![2 * a]) (fun j m ↦ by fin_cases j; exact ha2 m) x
    have hs3_shift : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
        x / (2 * a - 1) * Hypergeometric.generalizedCoeff ![a] ![2 * a] 1 (k - 1) * x ^ (k - 1))
        (x / (2 * a - 1) * Hypergeometric.generalized ![a] ![2 * a] x) := by
      rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
      simpa only [↓reduceIte, sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel, mul_assoc] using
        hs3.mul_left (x / (2 * a - 1))
    rw [← hs1.tsum_eq, ← (hs2.add hs3_shift).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Matrix.cons_val_zero, one_pow,
        mul_one]
      have ha_sub_succ := Hypergeometric.ascPochhammer_eval_succ_left m (a - 1)
      have h2a_succ := Hypergeometric.ascPochhammer_eval_succ_left m (2 * a - 1)
      have h2a_eq : 2 * a = (2 * a - 1) + 1 := by ring
      have h2a1k : (ascPochhammer ℂ (m + 1)).eval (2 * a - 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact ha j (by linear_combination hj)
      have h2am : (ascPochhammer ℂ m).eval (2 * a) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact ha2 j (by linear_combination hj)
      have hm1_ne : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [sub_add_cancel] at ha_sub_succ
      rw [← h2a_eq] at h2a_succ
      rw [ascPochhammer_succ_eval, ha_sub_succ, h2a_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ']
      field_simp [ha0, h2am, hm_ne]
      ring
  have hmul := congrArg (Complex.exp (-x / 2) * ·) hrel
  have hk1 := rathie_nagar_kummer_plus_one ha_sub1 x
  rw [show 2 * (a - 1) + 1 = 2 * a - 1 by ring, show a - 1 + 1 / 2 = a - 1 / 2 by ring,
    show a - 1 + 3 / 2 = a + 1 / 2 by ring] at hk1
  have hk2 := kummer_second_theorem ha2 x
  have hterm2 : Complex.exp (-x / 2) *
      (x / (2 * a - 1) * Hypergeometric.generalized ![a] ![2 * a] x) =
      x / (2 * a - 1) *
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) := by
    calc Complex.exp (-x / 2) *
          (x / (2 * a - 1) * Hypergeometric.generalized ![a] ![2 * a] x) =
        x / (2 * a - 1) *
          (Complex.exp (-x / 2) * Hypergeometric.generalized ![a] ![2 * a] x) := by ring
      _ = _ := by rw [hk2]
  rw [mul_add, hk1, hterm2] at hmul
  rw [hmul]
  field_simp [ha0]
  ring

/-- Terminating Rathie–Nagar `2a - 1` even formula: for `2a - 1 ∉ ℤ_0^-` and `n : ℕ`,
`₂F₁(-2n, a; 2a - 1; 2) = (1/2)_n / (a - 1/2)_n`. -/
theorem rathie_nagar_2F1_minus_one_even {a : ℂ} (ha : ∀ m : ℕ, 2 * a - 1 + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n : ℂ), a] ![2 * a - 1] 2 =
      (ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a - 1 / 2) := by
  have ha_sub : ∀ m : ℕ, (a - 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m); push_cast; linear_combination 2 * heq
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 2); push_cast; linear_combination 2 * heq
  have hev := exp_neg_half_mul_generalized_even_of_cons (by omega : 1 < 1 + 1) ![a] ![2 * a - 1]
    (fun j m ↦ by fin_cases j; exact ha m) (a - 1 / 2)
    (fun w _ ↦ by
      rw [rathie_nagar_kummer_minus_one ha w,
        show w / (2 * (2 * a - 1)) = 1 / (2 * (2 * a - 1)) * w by ring]
      exact hasSum_zeroF1_add_mul_zeroF1 ha_sub ha_half (1 / (2 * (2 * a - 1))) w)
    (fun k ↦ by simp [Even.mul_right even_two k, Nat.mul_div_right k (by omega : 0 < 2)]) n
  have hcons : (Fin.cons (-(2 * n : ℂ)) ![a] : Fin 2 → ℂ) = ![-(2 * n : ℂ), a] := by
    ext i; fin_cases i <;> simp
  rwa [hcons] at hev

/-- Terminating Rathie–Nagar `2a - 1` odd formula: for `2a - 1 ∉ ℤ_0^-` and `n : ℕ`,
`₂F₁(-2n - 1, a; 2a - 1; 2) = -(1 / (2a - 1)) * ((3/2)_n / (a + 1/2)_n)`. -/
theorem rathie_nagar_2F1_minus_one_odd {a : ℂ} (ha : ∀ m : ℕ, 2 * a - 1 + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n + 1 : ℂ), a] ![2 * a - 1] 2 =
      -(1 / (2 * a - 1)) *
        ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2)) := by
  have ha0 : 2 * a - 1 ≠ 0 := by simpa using ha 0
  have ha_sub : ∀ m : ℕ, (a - 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m); push_cast; linear_combination 2 * heq
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 2); push_cast; linear_combination 2 * heq
  have hodd := exp_neg_half_mul_generalized_odd_of_cons (by omega : 1 < 1 + 1) ![a] ![2 * a - 1]
    (fun j m ↦ by fin_cases j; exact ha m)
    (1 / (2 * (2 * a - 1))) (a + 1 / 2) ha_half
    (fun w _ ↦ by
      rw [rathie_nagar_kummer_minus_one ha w,
        show w / (2 * (2 * a - 1)) = 1 / (2 * (2 * a - 1)) * w by ring]
      exact hasSum_zeroF1_add_mul_zeroF1 ha_sub ha_half (1 / (2 * (2 * a - 1))) w)
    (fun k ↦ by
      simp only [Nat.not_even_two_mul_add_one, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]) n
  have hcons : (Fin.cons (-(2 * n + 1 : ℂ)) ![a] : Fin 2 → ℂ) = ![-(2 * n + 1 : ℂ), a] := by
    ext i; fin_cases i <;> simp
  rw [hcons] at hodd
  rw [hodd]
  field_simp [ha0]

/-- Rathie–Pogány extension `(1.11)`: for `2a + 1, d ∉ ℤ_0^-`,
`exp (-x / 2) * ₂F₂(a, d + 1; 2a + 1, d; x)`
`= ₀F₁(; a + 1/2; x^2 / 16) + x(2a - d) / (2d(2a + 1)) * ₀F₁(; a + 3/2; x^2 / 16)`. -/
theorem rathie_pogany_2F2 {a d : ℂ} (ha : ∀ n : ℕ, 2 * a + 1 + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a, d + 1] ![2 * a + 1, d] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) +
        x * (2 * a - d) / (2 * d * (2 * a + 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha0 : 2 * a + 1 ≠ 0 := by simpa using ha 0
  have ha_plus1 : ∀ n : ℕ, 2 * (a + 1) + n ≠ 0 := fun n heq ↦ by
    apply ha (n + 1); push_cast; linear_combination heq
  rw [generalized_two_two_succ_div_eq ha hd x, mul_add, rathie_nagar_kummer_plus_one ha x]
  have hk2 := kummer_second_theorem ha_plus1 x
  rw [show (a + 1) + 1 / 2 = a + 3 / 2 by ring,
    show 2 * (a + 1) = (2 * a + 1) + 1 by ring] at hk2
  have hterm2 : Complex.exp (-x / 2) *
      (a * x / (d * (2 * a + 1)) * Hypergeometric.generalized ![a + 1] ![(2 * a + 1) + 1] x) =
      a * x / (d * (2 * a + 1)) *
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) := by
    calc Complex.exp (-x / 2) *
          (a * x / (d * (2 * a + 1)) * Hypergeometric.generalized ![a + 1] ![(2 * a + 1) + 1] x) =
        a * x / (d * (2 * a + 1)) *
          (Complex.exp (-x / 2) * Hypergeometric.generalized ![a + 1] ![(2 * a + 1) + 1] x) := by
          ring
      _ = _ := by rw [hk2]
  rw [hterm2]
  have hcoeff : -x / (2 * (2 * a + 1)) + a * x / (d * (2 * a + 1)) =
      x * (2 * a - d) / (2 * d * (2 * a + 1)) := by
    field_simp [hd0, ha0]; ring
  linear_combination hcoeff *
    Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16)

/-- Kim–Choi–Rathie formula `(1.13)`: for `2a + 1, d ∉ ℤ_0^-` and `n : ℕ`,
`₃F₂(-2n, a, d + 1; 2a + 1, d; 2) = (1/2)_n / (a + 1/2)_n`. -/
theorem kim_choi_rathie_3F2_even {a d : ℂ} (ha : ∀ m : ℕ, 2 * a + 1 + m ≠ 0)
    (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n : ℂ), a, d + 1] ![2 * a + 1, d] 2 =
      (ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2) := by
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m); push_cast; linear_combination 2 * heq
  have ha_three_half : ∀ m : ℕ, (a + 3 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 2); push_cast; linear_combination 2 * heq
  have hev := exp_neg_half_mul_generalized_even_of_cons (by omega : 2 < 2 + 1)
    ![a, d + 1] ![2 * a + 1, d]
    (fun j m ↦ by fin_cases j <;> simp [ha m, hd m]) (a + 1 / 2)
    (fun w _ ↦ by
      rw [rathie_pogany_2F2 ha hd w,
        show w * (2 * a - d) / (2 * d * (2 * a + 1)) =
          (2 * a - d) / (2 * d * (2 * a + 1)) * w by ring]
      exact hasSum_zeroF1_add_mul_zeroF1 ha_half ha_three_half
        ((2 * a - d) / (2 * d * (2 * a + 1))) w)
    (fun k ↦ by simp [Even.mul_right even_two k, Nat.mul_div_right k (by omega : 0 < 2)]) n
  have hcons : (Fin.cons (-(2 * n : ℂ)) ![a, d + 1] : Fin 3 → ℂ) =
      ![-(2 * n : ℂ), a, d + 1] := by
    ext i; fin_cases i <;> simp
  rwa [hcons] at hev

/-- Kim–Choi–Rathie formula `(1.14)`: for `2a + 1, d ∉ ℤ_0^-` and `n : ℕ`,
`₃F₂(-2n - 1, a, d + 1; 2a + 1, d; 2) = (1 - 2a / d) * (3/2)_n / ((2a + 1) * (a + 3/2)_n)`. -/
theorem kim_choi_rathie_3F2_odd {a d : ℂ} (ha : ∀ m : ℕ, 2 * a + 1 + m ≠ 0)
    (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n + 1 : ℂ), a, d + 1] ![2 * a + 1, d] 2 =
      (1 - 2 * a / d) * (ascPochhammer ℂ n).eval (3 / 2) /
        ((2 * a + 1) * (ascPochhammer ℂ n).eval (a + 3 / 2)) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha0 : 2 * a + 1 ≠ 0 := by simpa using ha 0
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m); push_cast; linear_combination 2 * heq
  have ha_three_half : ∀ m : ℕ, (a + 3 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 2); push_cast; linear_combination 2 * heq
  have hodd := exp_neg_half_mul_generalized_odd_of_cons (by omega : 2 < 2 + 1)
    ![a, d + 1] ![2 * a + 1, d]
    (fun j m ↦ by fin_cases j <;> simp [ha m, hd m])
    ((2 * a - d) / (2 * d * (2 * a + 1))) (a + 3 / 2) ha_three_half
    (fun w _ ↦ by
      rw [rathie_pogany_2F2 ha hd w,
        show w * (2 * a - d) / (2 * d * (2 * a + 1)) =
          (2 * a - d) / (2 * d * (2 * a + 1)) * w by ring]
      exact hasSum_zeroF1_add_mul_zeroF1 ha_half ha_three_half
        ((2 * a - d) / (2 * d * (2 * a + 1))) w)
    (fun k ↦ by
      simp only [Nat.not_even_two_mul_add_one, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]) n
  have hcons : (Fin.cons (-(2 * n + 1 : ℂ)) ![a, d + 1] : Fin 3 → ℂ) =
      ![-(2 * n + 1 : ℂ), a, d + 1] := by
    ext i; fin_cases i <;> simp
  rw [hcons] at hodd
  rw [hodd]
  field_simp [hd0, ha0]
  ring

/-- Kim–Rakha–Rathie identity `(1.12)`: for `2a + 2 ∉ ℤ_0^-`,
`exp (-x / 2) * ₁F₁(a; 2a + 2; x) = (1 - x / (2(a + 1))) * ₀F₁(; a + 3/2; x^2 / 16)`
`+ x^2 / (4(a + 1)(2a + 3)) * ₀F₁(; a + 5/2; x^2 / 16)`. -/
theorem kim_rakha_rathie_kummer_plus_two {a : ℂ} (ha : ∀ n : ℕ, 2 * a + 2 + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a] ![2 * a + 2] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) -
        x / (2 * (a + 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) +
        x ^ 2 / (4 * (a + 1) * (2 * a + 3)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 5 / 2] (x ^ 2 / 16) := by
  have ha0 : 2 * a + 2 ≠ 0 := by simpa using ha 0
  have ha1 : a + 1 ≠ 0 := fun h1 ↦ ha0 (by linear_combination 2 * h1)
  have ha3 : 2 * a + 3 ≠ 0 := fun h3 ↦ ha 1 (by push_cast; linear_combination h3)
  have ha2a1 : ∀ n : ℕ, 2 * (a + 1) + n ≠ 0 := fun n heq ↦ by
    apply ha n; linear_combination heq
  have ha_plus1 : ∀ n : ℕ, 2 * (a + 1) + 1 + n ≠ 0 := fun n heq ↦ by
    apply ha (n + 1); push_cast; linear_combination heq
  have hrel : Hypergeometric.generalized ![a] ![2 * a + 2] x =
      Hypergeometric.generalized ![a + 1] ![2 * (a + 1)] x -
        x / (2 * (a + 1)) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1) + 1] x := by
    have hs1 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a] (b := ![2 * a + 2]) (fun j m ↦ by fin_cases j; exact ha m) x
    have hs2 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a + 1] (b := ![2 * (a + 1)]) (fun j m ↦ by fin_cases j; exact ha2a1 m) x
    have hs3 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 1 + 1)
      ![a + 1] (b := ![2 * (a + 1) + 1]) (fun j m ↦ by fin_cases j; exact ha_plus1 m) x
    have hs3_shift : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
        x / (2 * (a + 1)) *
          Hypergeometric.generalizedCoeff ![a + 1] ![2 * (a + 1) + 1] 1 (k - 1) * x ^ (k - 1))
        (x / (2 * (a + 1)) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1) + 1] x) := by
      rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
      simpa only [↓reduceIte, sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel, mul_assoc] using
        hs3.mul_left (x / (2 * (a + 1)))
    rw [← hs1.tsum_eq, ← (hs2.sub hs3_shift).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Matrix.cons_val_zero, one_pow,
        mul_one]
      have ha_succ := Hypergeometric.ascPochhammer_eval_succ_left m a
      have h2a_succ := Hypergeometric.ascPochhammer_eval_succ_left m (2 * a + 2)
      have h2a_eq : 2 * (a + 1) + 1 = (2 * a + 2) + 1 := by ring
      have h2a2k : (ascPochhammer ℂ (m + 1)).eval (2 * a + 2) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact ha j (by linear_combination hj)
      have h2a3m : (ascPochhammer ℂ m).eval (2 * (a + 1) + 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact ha_plus1 j (by linear_combination hj)
      have hm1_ne : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [h2a_eq] at h2a3m ⊢
      rw [show 2 * (a + 1) = 2 * a + 2 by ring]
      rw [ascPochhammer_succ_eval] at ha_succ
      rw [h2a_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
      field_simp [ha1, h2a2k, h2a3m, hm1_ne, hm_ne]
      rw [ascPochhammer_succ_eval m a, ha_succ, ascPochhammer_succ_eval m (a + 1)]
      ring
  have hmul := congrArg (Complex.exp (-x / 2) * ·) hrel
  have hk1 := kummer_second_theorem (a := a + 1) ha2a1 x
  rw [show (a + 1) + 1 / 2 = a + 3 / 2 by ring] at hk1
  have hk2 := rathie_nagar_kummer_plus_one ha_plus1 x
  rw [show (a + 1) + 1 / 2 = a + 3 / 2 by ring,
    show (a + 1) + 3 / 2 = a + 5 / 2 by ring] at hk2
  have hterm2 : Complex.exp (-x / 2) *
      (x / (2 * (a + 1)) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1) + 1] x) =
      x / (2 * (a + 1)) *
        (Complex.exp (-x / 2) * Hypergeometric.generalized ![a + 1] ![2 * (a + 1) + 1] x) := by
    ring
  rw [mul_sub, hk1, hterm2, hk2] at hmul
  rw [hmul]
  field_simp [ha1, ha3]
  ring

/-- Awad et al. extension `(1.15)`: for `2a + 2, d ∉ ℤ_0^-`,
`exp (-x / 2) * ₂F₂(a, d + 1; 2a + 2, d; x)`
`= (1 + x(a / d - 1) / (2(a + 1))) * ₀F₁(; a + 3/2; x^2 / 16)`
`+ x^2 (1 - a / d) / (4(a + 1)(2a + 3)) * ₀F₁(; a + 5/2; x^2 / 16)`. -/
theorem awad_2F2 {a d : ℂ} (ha : ∀ n : ℕ, 2 * a + 2 + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a, d + 1] ![2 * a + 2, d] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) +
        x * (a / d - 1) / (2 * (a + 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) +
        x ^ 2 * (1 - a / d) / (4 * (a + 1) * (2 * a + 3)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 5 / 2] (x ^ 2 / 16) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha0 : 2 * a + 2 ≠ 0 := by simpa using ha 0
  have ha1 : a + 1 ≠ 0 := fun h1 ↦ ha0 (by linear_combination 2 * h1)
  have ha3 : 2 * a + 3 ≠ 0 := fun h3 ↦ ha 1 (by push_cast; linear_combination h3)
  have ha_plus1 : ∀ n : ℕ, 2 * (a + 1) + 1 + n ≠ 0 := fun n heq ↦ by
    apply ha (n + 1); push_cast; linear_combination heq
  rw [generalized_two_two_succ_div_eq ha hd x, mul_add, kim_rakha_rathie_kummer_plus_two ha x]
  have hk2 := rathie_nagar_kummer_plus_one ha_plus1 x
  rw [show (a + 1) + 1 / 2 = a + 3 / 2 by ring,
    show (a + 1) + 3 / 2 = a + 5 / 2 by ring,
    show 2 * (a + 1) + 1 = 2 * a + 3 by ring] at hk2
  rw [show (2 * a + 2) + 1 = 2 * a + 3 by ring]
  have hterm2 : Complex.exp (-x / 2) *
      (a * x / (d * (2 * a + 2)) * Hypergeometric.generalized ![a + 1] ![2 * a + 3] x) =
      a * x / (d * (2 * a + 2)) *
        (Complex.exp (-x / 2) * Hypergeometric.generalized ![a + 1] ![2 * a + 3] x) := by ring
  rw [hterm2, hk2]
  have hc1 : -x / (2 * (a + 1)) + a * x / (d * (2 * a + 2)) =
      x * (a / d - 1) / (2 * (a + 1)) := by
    field_simp [hd0, ha1]; ring
  have hc2 : x ^ 2 / (4 * (a + 1) * (2 * a + 3)) -
      a * x / (d * (2 * a + 2)) * (x / (2 * (2 * a + 3))) =
      x ^ 2 * (1 - a / d) / (4 * (a + 1) * (2 * a + 3)) := by
    field_simp [hd0, ha1, ha3]; ring
  linear_combination hc1 *
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) +
    hc2 * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 5 / 2] (x ^ 2 / 16)

/-- Awad et al. formula `(1.16)`: for `2a + 2, d ∉ ℤ_0^-` and `n : ℕ`,
`₃F₂(-2n, a, d + 1; 2a + 2, d; 2) = (1/2)_n / (a + 3/2)_n * (1 + 2n(1 - a / d) / (a + 1))`. -/
theorem awad_3F2_even {a d : ℂ} (ha : ∀ m : ℕ, 2 * a + 2 + m ≠ 0)
    (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n : ℂ), a, d + 1] ![2 * a + 2, d] 2 =
      (ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 3 / 2) *
        (1 + 2 * (n : ℂ) * (1 - a / d) / (a + 1)) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha0 : 2 * a + 2 ≠ 0 := by simpa using ha 0
  have ha1 : a + 1 ≠ 0 := fun h1 ↦ ha0 (by linear_combination 2 * h1)
  have ha3 : 2 * a + 3 ≠ 0 := fun h3 ↦ ha 1 (by push_cast; linear_combination h3)
  have ha_three_half : ∀ m : ℕ, (a + 3 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 1); push_cast; linear_combination 2 * heq
  have ha_five_half : ∀ m : ℕ, (a + 5 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 3); push_cast; linear_combination 2 * heq
  let c₁ : ℂ := (a / d - 1) / (2 * (a + 1))
  let c₂ : ℂ := (1 - a / d) / (4 * (a + 1) * (2 * a + 3))
  let g : ℕ → ℂ := fun N ↦
    (if Even N then
      ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
        (ascPochhammer ℂ (N / 2)).eval (a + 3 / 2))⁻¹
    else
      c₁ * ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
        (ascPochhammer ℂ (N / 2)).eval (a + 3 / 2))⁻¹) +
    c₂ * (if Even N ∧ 2 ≤ N then
      ((2 : ℂ) ^ (4 * ((N - 2) / 2)) * (((N - 2) / 2)! : ℂ) *
        (ascPochhammer ℂ ((N - 2) / 2)).eval (a + 5 / 2))⁻¹
    else 0)
  have hg : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun N : ℕ ↦ g N * w ^ N)
      (Complex.exp (-w / 2) * Hypergeometric.generalized ![a, d + 1] ![2 * a + 2, d] w) := by
    intro w _
    rw [awad_2F2 ha hd w]
    have hs1 := hasSum_zeroF1_add_mul_zeroF1 ha_three_half ha_three_half c₁ w
    have hs2 := (hasSum_sq_mul_zeroF1_sq_div_sixteen ha_five_half w).mul_left c₂
    have hadd := hs1.add hs2
    have hrhs : Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (w ^ 2 / 16) +
          c₁ * w * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (w ^ 2 / 16) +
        c₂ * (w ^ 2 * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 5 / 2] (w ^ 2 / 16)) =
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (w ^ 2 / 16) +
          w * (a / d - 1) / (2 * (a + 1)) *
            Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (w ^ 2 / 16) +
          w ^ 2 * (1 - a / d) / (4 * (a + 1) * (2 * a + 3)) *
            Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 5 / 2] (w ^ 2 / 16) := by
      dsimp only [c₁, c₂]; ring
    rw [hrhs] at hadd
    refine hadd.congr_fun fun N ↦ ?_
    dsimp only [g, c₁, c₂]; ring
  have hev := exp_neg_half_mul_generalized_even_coeff (by omega : 2 < 2 + 1)
    ![a, d + 1] ![2 * a + 2, d]
    (fun j m ↦ by fin_cases j <;> simp [ha m, hd m]) hg n
  have hcons : (Fin.cons (-(2 * (n : ℂ))) ![a, d + 1] : Fin 3 → ℂ) =
      ![-(2 * n : ℂ), a, d + 1] := by
    ext i; fin_cases i <;> simp
  rw [hcons] at hev
  rw [hev]
  have hne : (2 : ℂ) ^ (4 * n) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (a + 3 / 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) ?_
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact ha_three_half m (by linear_combination hm)
  cases n with
  | zero =>
    simp [g, Even.zero]
  | succ m =>
    have he2 : Even (2 * (m + 1)) := Even.mul_right even_two (m + 1)
    have hge2 : 2 ≤ 2 * (m + 1) := by omega
    have hdiv1 : (2 * (m + 1)) / 2 = m + 1 := Nat.mul_div_right (m + 1) (by omega)
    have hdiv2 : (2 * (m + 1) - 2) / 2 = m := by omega
    dsimp only [g, c₁, c₂]
    simp only [he2, hge2, and_self, ↓reduceIte, hdiv1, hdiv2]
    have hpoch_a := Hypergeometric.ascPochhammer_eval_succ_left m (a + 3 / 2)
    rw [show (a + 3 / 2) + 1 = a + 5 / 2 by ring] at hpoch_a
    have hfac : (((m + 1)! : ℕ) : ℂ) = ((m : ℂ) + 1) * (m ! : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow : (2 : ℂ) ^ (4 * (m + 1)) = (2 : ℂ) ^ (4 * m) * 16 := by
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]; norm_num
    have hpm_ne : (ascPochhammer ℂ m).eval (a + 5 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact ha_five_half j (by linear_combination hj)
    have hne_m : (2 : ℂ) ^ (4 * m) * (m ! : ℂ) * (ascPochhammer ℂ m).eval (a + 5 / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr m.factorial_ne_zero)) hpm_ne
    rw [hpoch_a, hfac, hpow]
    field_simp [hd0, ha1, ha3, hne_m]
    rw [mul_assoc (m ! : ℂ),
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m ! : ℂ) ≠ 0)]
    push_cast
    ring

/-- Awad et al. formula `(1.17)`: for `2a + 2, d ∉ ℤ_0^-` and `n : ℕ`,
`₃F₂(-2n - 1, a, d + 1; 2a + 2, d; 2) = (1 - a / d) * (3/2)_n / ((a + 1) * (a + 3/2)_n)`. -/
theorem awad_3F2_odd {a d : ℂ} (ha : ∀ m : ℕ, 2 * a + 2 + m ≠ 0)
    (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n + 1 : ℂ), a, d + 1] ![2 * a + 2, d] 2 =
      (1 - a / d) * (ascPochhammer ℂ n).eval (3 / 2) /
        ((a + 1) * (ascPochhammer ℂ n).eval (a + 3 / 2)) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha0 : 2 * a + 2 ≠ 0 := by simpa using ha 0
  have ha1 : a + 1 ≠ 0 := fun h1 ↦ ha0 (by linear_combination 2 * h1)
  have ha_three_half : ∀ m : ℕ, (a + 3 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 1); push_cast; linear_combination 2 * heq
  have ha_five_half : ∀ m : ℕ, (a + 5 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 3); push_cast; linear_combination 2 * heq
  let c₁ : ℂ := (a / d - 1) / (2 * (a + 1))
  let c₂ : ℂ := (1 - a / d) / (4 * (a + 1) * (2 * a + 3))
  let g : ℕ → ℂ := fun N ↦
    (if Even N then
      ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
        (ascPochhammer ℂ (N / 2)).eval (a + 3 / 2))⁻¹
    else
      c₁ * ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
        (ascPochhammer ℂ (N / 2)).eval (a + 3 / 2))⁻¹) +
    c₂ * (if Even N ∧ 2 ≤ N then
      ((2 : ℂ) ^ (4 * ((N - 2) / 2)) * (((N - 2) / 2)! : ℂ) *
        (ascPochhammer ℂ ((N - 2) / 2)).eval (a + 5 / 2))⁻¹
    else 0)
  have hg : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun N : ℕ ↦ g N * w ^ N)
      (Complex.exp (-w / 2) * Hypergeometric.generalized ![a, d + 1] ![2 * a + 2, d] w) := by
    intro w _
    rw [awad_2F2 ha hd w]
    have hs1 := hasSum_zeroF1_add_mul_zeroF1 ha_three_half ha_three_half c₁ w
    have hs2 := (hasSum_sq_mul_zeroF1_sq_div_sixteen ha_five_half w).mul_left c₂
    have hadd := hs1.add hs2
    have hrhs : Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (w ^ 2 / 16) +
          c₁ * w * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (w ^ 2 / 16) +
        c₂ * (w ^ 2 * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 5 / 2] (w ^ 2 / 16)) =
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (w ^ 2 / 16) +
          w * (a / d - 1) / (2 * (a + 1)) *
            Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (w ^ 2 / 16) +
          w ^ 2 * (1 - a / d) / (4 * (a + 1) * (2 * a + 3)) *
            Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 5 / 2] (w ^ 2 / 16) := by
      dsimp only [c₁, c₂]; ring
    rw [hrhs] at hadd
    refine hadd.congr_fun fun N ↦ ?_
    dsimp only [g, c₁, c₂]; ring
  have hodd := exp_neg_half_mul_generalized_odd_coeff (by omega : 2 < 2 + 1)
    ![a, d + 1] ![2 * a + 2, d]
    (fun j m ↦ by fin_cases j <;> simp [ha m, hd m]) hg n
  have hcons : (Fin.cons (-(2 * (n : ℂ) + 1)) ![a, d + 1] : Fin 3 → ℂ) =
      ![-(2 * n + 1 : ℂ), a, d + 1] := by
    ext i; fin_cases i <;> simp
  rw [hcons] at hodd
  have hnot : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  rw [hodd]
  dsimp only [g, c₁, c₂]
  simp only [hnot, false_and, ↓reduceIte, Nat.mul_add_div (by omega : 0 < 2),
    Nat.div_eq_of_lt (by omega : 1 < 2), mul_zero, add_zero]
  have hpn_ne : (ascPochhammer ℂ n).eval (a + 3 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact ha_three_half m (by linear_combination hm)
  have hne : (2 : ℂ) ^ (4 * n) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (a + 3 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) hpn_ne
  rw [pow_succ]
  field_simp [hd0, ha1, hne]
  rw [mul_assoc (n ! : ℂ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : ℂ) ≠ 0)]
  ring

end

end Papers.arxiv_2608_05192
