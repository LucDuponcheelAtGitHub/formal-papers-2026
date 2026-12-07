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

public import Papers.arxiv_2608_05192.ClassicalIdentities

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform

/-!
# Sections 2 and 3: Extension of Kummer's Second Theorem and Terminating `₃F₂(2)` Formulas

This module formalizes Sections 2 and 3 of Rathie, Qi, and Lim (`arXiv:2608.05192v2`):

1. **Theorem 2.1 (`kummer_second_extension`, Eq. `(2.1)`)**:
   For `2a, d ∉ ℤ_0^-`,
   `exp (-x / 2) * ₂F₂(a, d + 1; 2a, d; x)`
   `= ₁F₂(1 + d/2; a + 1/2, d/2; x^2 / 16) + (x / (2d)) * ₀F₁(; a + 1/2; x^2 / 16)`,
   proved via the contiguous decomposition `(2.2)` (`twoF2_contiguous_decomp`), the intermediate
   expansion `(2.3)` (`exp_neg_half_mul_twoF2_expand`), and the `₁F₂` reduction
   `zeroF1_comb_eq_oneF2`.
2. **Remarks 2.1–2.2**: The limiting specialization `d → ∞` recovering Kummer's second theorem
   `(1.4)` (`tendsto_kummer_second_extension_atTop`) and the specialization `d = 2a - 1`
   recovering Rathie–Nagar's identity `(1.8)` (`kummer_second_extension_two_mul_sub_one`).
3. **Theorem 3.1 (`terminating_3F2_two_even`, `terminating_3F2_two_odd`, Eqs. `(3.1)`–`(3.2)`)**:
   Terminating `₃F₂(-2n, a, d + 1; 2a, d; 2)` and `₃F₂(-2n - 1, a, d + 1; 2a, d; 2)` formulas,
   together with Remarks 3.1–3.2 (`d → ∞` and `d = a`, `a ↦ a - 1`).
-/

@[expose] public section

namespace Papers.arxiv_2608_05192

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology Real

/-! ### 1. Section 2: Extension of Kummer's Second Theorem (`(2.1)`–`(2.3)`) -/

/-- Contiguous decomposition `(2.2)`: for `2a, d ∉ ℤ_0^-`,
`₂F₂(a, d + 1; 2a, d; x) = ₁F₁(a; 2a; x) + (x / (2d)) * ₁F₁(a + 1; 2a + 1; x)`. -/
theorem twoF2_contiguous_decomp {a d : ℂ} (ha : ∀ n : ℕ, 2 * a + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (x : ℂ) :
    Hypergeometric.generalized ![a, d + 1] ![2 * a, d] x =
      Hypergeometric.generalized ![a] ![2 * a] x +
        x / (2 * d) * Hypergeometric.generalized ![a + 1] ![2 * a + 1] x := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha0 : a ≠ 0 := fun h0 ↦ ha 0 (by simp [h0])
  rw [generalized_two_two_succ_div_eq ha hd x]
  congr 1
  have hcoeff : a * x / (d * (2 * a)) = x / (2 * d) := by
    field_simp [hd0, ha0]
  rw [hcoeff]

/-- Intermediate expansion `(2.3)` in the proof of Theorem 2.1:
`exp (-x / 2) * ₂F₂(a, d + 1; 2a, d; x)` equals
`₀F₁(; a + 1/2; x^2 / 16) + x^2 / (4d(2a + 1)) * ₀F₁(; a + 3/2; x^2 / 16)`
`+ x / (2d) * ₀F₁(; a + 1/2; x^2 / 16)`. -/
theorem exp_neg_half_mul_twoF2_expand {a d : ℂ} (ha : ∀ n : ℕ, 2 * a + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a, d + 1] ![2 * a, d] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) +
        x ^ 2 / (4 * d * (2 * a + 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) +
        x / (2 * d) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha1 : 2 * a + 1 ≠ 0 := by simpa [add_assoc] using ha 1
  rw [twoF2_contiguous_decomp ha hd x, mul_add, kummer_second_theorem ha x]
  have ha_step : ∀ n : ℕ, 2 * (a + 1) - 1 + n ≠ 0 := fun n heq ↦ by
    apply ha (n + 1); push_cast; linear_combination heq
  have hk_minus := rathie_nagar_kummer_minus_one ha_step x
  rw [show 2 * (a + 1) - 1 = 2 * a + 1 by ring,
    show (a + 1) - 1 / 2 = a + 1 / 2 by ring,
    show (a + 1) + 1 / 2 = a + 3 / 2 by ring] at hk_minus
  have hterm2 : Complex.exp (-x / 2) *
      (x / (2 * d) * Hypergeometric.generalized ![a + 1] ![2 * a + 1] x) =
      x / (2 * d) *
        (Complex.exp (-x / 2) * Hypergeometric.generalized ![a + 1] ![2 * a + 1] x) := by ring
  rw [hterm2, hk_minus]
  have hcoeff : x / (2 * d) * (x / (2 * (2 * a + 1))) = x ^ 2 / (4 * d * (2 * a + 1)) := by
    field_simp [hd0, ha1]; ring
  calc Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) +
        x / (2 * d) *
          (Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) +
            x / (2 * (2 * a + 1)) *
              Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16))
      = Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) +
          x / (2 * d) * (x / (2 * (2 * a + 1))) *
            Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) +
          x / (2 * d) *
            Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) := by ring
    _ = _ := by rw [hcoeff]

/-- Combination of `₀F₁` functions into `₁F₂` in Theorem 2.1:
`₀F₁(; a + 1/2; x^2 / 16) + x^2 / (4d(2a + 1)) * ₀F₁(; a + 3/2; x^2 / 16)`
`= ₁F₂(1 + d/2; a + 1/2, d/2; x^2 / 16)`. -/
theorem zeroF1_comb_eq_oneF2 {a d : ℂ} (ha : ∀ n : ℕ, 2 * a + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (x : ℂ) :
    Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) +
        x ^ 2 / (4 * d * (2 * a + 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) =
      Hypergeometric.generalized ![1 + d / 2] ![a + 1 / 2, d / 2] (x ^ 2 / 16) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha1 : 2 * a + 1 ≠ 0 := by simpa [add_assoc] using ha 1
  have ha_half : ∀ n : ℕ, (a + 1 / 2) + n ≠ 0 := fun n heq ↦ by
    apply ha (2 * n + 1); push_cast; linear_combination 2 * heq
  have hd_half : ∀ n : ℕ, (d / 2) + n ≠ 0 := fun n heq ↦ by
    apply hd (2 * n); push_cast; linear_combination 2 * heq
  have h12 := generalized_one_two_succ_div_eq ha_half hd_half (x ^ 2 / 16)
  rw [show (d / 2) + 1 = 1 + d / 2 by ring,
    show (a + 1 / 2) + 1 = a + 3 / 2 by ring] at h12
  have hcoeff : x ^ 2 / 16 / (d / 2 * (a + 1 / 2)) = x ^ 2 / (4 * d * (2 * a + 1)) := by
    field_simp [hd0, ha1]; ring
  rw [hcoeff] at h12
  exact h12.symm

/-- **Theorem 2.1 (`kummer_second_extension`, Eq. `(2.1)`)**:
For `2a, d ∉ ℤ_0^-`,
`exp (-x / 2) * ₂F₂(a, d + 1; 2a, d; x)`
`= ₁F₂(1 + d/2; a + 1/2, d/2; x^2 / 16) + (x / (2d)) * ₀F₁(; a + 1/2; x^2 / 16)`. -/
theorem kummer_second_extension {a d : ℂ} (ha : ∀ n : ℕ, 2 * a + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a, d + 1] ![2 * a, d] x =
      Hypergeometric.generalized ![1 + d / 2] ![a + 1 / 2, d / 2] (x ^ 2 / 16) +
        x / (2 * d) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) := by
  rw [exp_neg_half_mul_twoF2_expand ha hd x, zeroF1_comb_eq_oneF2 ha hd x]

private lemma tendsto_inv_ofReal_atTop :
    Tendsto (fun d : ℝ ↦ ((d : ℂ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℝ ↦ ((d⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  simpa using h

/-- **Remark 2.1**: Letting `d → ∞` in Theorem 2.1 `(2.1)` recovers Kummer's second theorem
`(1.4)`: `exp (-x / 2) * ₂F₂(a, d + 1; 2a, d; x) → ₀F₁(; a + 1/2; x^2 / 16)`. -/
theorem tendsto_kummer_second_extension_atTop {a : ℂ} (ha : ∀ n : ℕ, 2 * a + n ≠ 0) (x : ℂ) :
    Tendsto (fun d : ℝ ↦
        Complex.exp (-x / 2) * Hypergeometric.generalized ![a, (d : ℂ) + 1] ![2 * a, (d : ℂ)] x)
      atTop (𝓝 (Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16))) := by
  have ht1 : Tendsto (fun d : ℝ ↦
      x ^ 2 / (4 * (d : ℂ) * (2 * a + 1)) *
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16))
      atTop (𝓝 0) := by
    have h1 := tendsto_inv_ofReal_atTop.mul_const
      (x ^ 2 / (4 * (2 * a + 1)) *
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16))
    rw [zero_mul] at h1
    refine h1.congr fun d ↦ ?_
    field_simp
  have ht2 : Tendsto (fun d : ℝ ↦
      x / (2 * (d : ℂ)) *
        Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16))
      atTop (𝓝 0) := by
    have h2 := tendsto_inv_ofReal_atTop.mul_const
      (x / 2 * Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16))
    rw [zero_mul] at h2
    refine h2.congr fun d ↦ ?_
    field_simp
  have hlim : Tendsto (fun d : ℝ ↦
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) +
        x ^ 2 / (4 * (d : ℂ) * (2 * a + 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 3 / 2] (x ^ 2 / 16) +
        x / (2 * (d : ℂ)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16))
      atTop (𝓝 (Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add ht1).add ht2
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ n : ℕ, (d : ℂ) + n ≠ 0 := fun n heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (exp_neg_half_mul_twoF2_expand ha hd x).symm

/-- **Remark 2.2**: Setting `d = 2a - 1` in Theorem 2.1 `(2.1)` immediately recovers
Rathie–Nagar's identity `(1.8)`. -/
theorem kummer_second_extension_two_mul_sub_one {a : ℂ} (ha : ∀ n : ℕ, 2 * a - 1 + n ≠ 0)
    (x : ℂ) :
    Complex.exp (-x / 2) * Hypergeometric.generalized ![a, (2 * a - 1) + 1] ![2 * a, 2 * a - 1] x =
      Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a - 1 / 2] (x ^ 2 / 16) +
        x / (2 * (2 * a - 1)) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (x ^ 2 / 16) := by
  have ha2 : ∀ n : ℕ, 2 * a + n ≠ 0 := fun n heq ↦ by
    apply ha (n + 1); push_cast; linear_combination heq
  rw [kummer_second_extension ha2 ha x]
  have ha_sub : ∀ n : ℕ, (a - 1 / 2) + n ≠ 0 := fun n heq ↦ by
    apply ha (2 * n); push_cast; linear_combination 2 * heq
  have ha_half : ∀ n : ℕ, (a + 1 / 2) + n ≠ 0 := fun n heq ↦ by
    apply ha (2 * n + 2); push_cast; linear_combination 2 * heq
  have hs1 := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 2 + 1)
    ![1 + (2 * a - 1) / 2] (b := ![a + 1 / 2, (2 * a - 1) / 2])
    (fun j n ↦ by
      fin_cases j
      · exact ha_half n
      · dsimp; rw [show (2 * a - 1) / 2 = a - 1 / 2 by ring]; exact ha_sub n)
    (x ^ 2 / 16)
  have hs0 := Hypergeometric.hasSum_generalized_of_lt (by omega : 0 < 1 + 1)
    (![] : Fin 0 → ℂ) (b := ![a - 1 / 2]) (fun j n ↦ by fin_cases j; exact ha_sub n)
    (x ^ 2 / 16)
  congr 1
  rw [← hs1.tsum_eq, ← hs0.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  rw [show 1 + (2 * a - 1) / 2 = a + 1 / 2 by ring,
    show (2 * a - 1) / 2 = a - 1 / 2 by ring]
  have hne : (ascPochhammer ℂ k).eval (a + 1 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact ha_half m (by linear_combination hm)
  rw [mul_left_comm (k ! : ℂ), mul_div_mul_left _ _ hne]

/-! ### 2. Section 3: Two New Formulas for Terminating `₃F₂(2)` (`(3.1)`–`(3.2)`) -/

private lemma hasSum_kummer_extension_rhs {a d : ℂ} (ha : ∀ m : ℕ, 2 * a + m ≠ 0)
    (hd : ∀ m : ℕ, d + m ≠ 0) (w : ℂ) :
    HasSum (fun N : ℕ ↦
        (if Even N then
          (ascPochhammer ℂ (N / 2)).eval (1 + d / 2) *
            ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
              (ascPochhammer ℂ (N / 2)).eval (a + 1 / 2) *
              (ascPochhammer ℂ (N / 2)).eval (d / 2))⁻¹
        else
          (1 / (2 * d)) *
            ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
              (ascPochhammer ℂ (N / 2)).eval (a + 1 / 2))⁻¹) * w ^ N)
      (Hypergeometric.generalized ![1 + d / 2] ![a + 1 / 2, d / 2] (w ^ 2 / 16) +
        w / (2 * d) *
          Hypergeometric.generalized (![] : Fin 0 → ℂ) ![a + 1 / 2] (w ^ 2 / 16)) := by
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 1); push_cast; linear_combination 2 * heq
  have hd_half : ∀ m : ℕ, (d / 2) + m ≠ 0 := fun m heq ↦ by
    apply hd (2 * m); push_cast; linear_combination 2 * heq
  have hs1_raw := Hypergeometric.hasSum_generalized_of_lt (by omega : 1 < 2 + 1)
    ![1 + d / 2] (b := ![a + 1 / 2, d / 2])
    (fun j m ↦ by
      fin_cases j
      · exact ha_half m
      · exact hd_half m) (w ^ 2 / 16)
  have hs1_even : HasSum (fun N : ℕ ↦
      (if Even N then
        (ascPochhammer ℂ (N / 2)).eval (1 + d / 2) *
          ((2 : ℂ) ^ (4 * (N / 2)) * ((N / 2)! : ℂ) *
            (ascPochhammer ℂ (N / 2)).eval (a + 1 / 2) *
            (ascPochhammer ℂ (N / 2)).eval (d / 2))⁻¹
      else 0) * w ^ N)
      (Hypergeometric.generalized ![1 + d / 2] ![a + 1 / 2, d / 2] (w ^ 2 / 16)) := by
    have hcomp : HasSum (fun N : ℕ ↦
        if Even N then
          Hypergeometric.generalizedCoeff ![1 + d / 2] ![a + 1 / 2, d / 2] 1 (N / 2) *
            (w ^ 2 / 16) ^ (N / 2)
        else 0)
        (Hypergeometric.generalized ![1 + d / 2] ![a + 1 / 2, d / 2] (w ^ 2 / 16)) := by
      refine (Function.Injective.hasSum_iff
        (f := fun N : ℕ ↦
          if Even N then
            Hypergeometric.generalizedCoeff ![1 + d / 2] ![a + 1 / 2, d / 2] 1 (N / 2) *
              (w ^ 2 / 16) ^ (N / 2)
          else 0)
        (g := fun k : ℕ ↦ 2 * k)
        (fun x y h ↦ by dsimp at h; omega) ?_).mp ?_
      · intro N hN
        by_cases he : Even N
        · obtain ⟨k, rfl⟩ := he
          exact absurd ⟨k, by dsimp; omega⟩ hN
        · simp [he]
      · refine hs1_raw.congr_fun fun k ↦ ?_
        have he2 : Even (2 * k) := Even.mul_right even_two k
        simp [he2, Nat.mul_div_right k (by omega : 0 < 2)]
    refine hcomp.congr_fun fun N ↦ ?_
    by_cases he : Even N
    · obtain ⟨k, rfl⟩ := he
      have he2 : Even (2 * k) := Even.mul_right even_two k
      rw [← two_mul]
      simp only [he2, ↓reduceIte, Nat.mul_div_right k (by omega : 0 < 2),
        Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, div_pow, pow_mul]
      rw [show (16 : ℂ) = (2 : ℂ) ^ 4 by norm_num]
      field_simp
    · simp [he]
  have hs2 := (hasSum_mul_zeroF1_sq_div_sixteen ha_half w).mul_left (1 / (2 * d))
  rw [← mul_assoc] at hs2
  convert (hs1_even.add hs2).congr_fun fun N ↦ ?_ using 1
  · ring
  · by_cases he : Even N
    · have hnot : ¬ Odd N := Nat.not_odd_iff_even.mpr he
      simp [he, hnot]
    · have hodd : Odd N := Nat.not_even_iff_odd.mp he
      simp only [he, hodd, ↓reduceIte, zero_mul, zero_add]
      ring

/-- **Theorem 3.1 (even case, Eq. `(3.1)`)**: For `2a, d ∉ ℤ_0^-` and `n : ℕ`,
`₃F₂(-2n, a, d + 1; 2a, d; 2) = ((1/2)_n / (a + 1/2)_n) * ((1 + d/2)_n / (d/2)_n)`. -/
theorem terminating_3F2_two_even {a d : ℂ} (ha : ∀ m : ℕ, 2 * a + m ≠ 0)
    (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n : ℂ), a, d + 1] ![2 * a, d] 2 =
      ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2)) *
        ((ascPochhammer ℂ n).eval (1 + d / 2) / (ascPochhammer ℂ n).eval (d / 2)) := by
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 1); push_cast; linear_combination 2 * heq
  have hd_half : ∀ m : ℕ, (d / 2) + m ≠ 0 := fun m heq ↦ by
    apply hd (2 * m); push_cast; linear_combination 2 * heq
  have hev := exp_neg_half_mul_generalized_even_coeff (by omega : 2 < 2 + 1)
    ![a, d + 1] ![2 * a, d]
    (fun j m ↦ by fin_cases j <;> simp [ha m, hd m])
    (fun w _ ↦ by
      rw [kummer_second_extension ha hd w]
      exact hasSum_kummer_extension_rhs ha hd w) n
  have hcons : (Fin.cons (-(2 * (n : ℂ))) ![a, d + 1] : Fin 3 → ℂ) =
      ![-(2 * n : ℂ), a, d + 1] := by
    ext i; fin_cases i <;> simp
  rw [hcons] at hev
  rw [hev]
  have he2 : Even (2 * n) := Even.mul_right even_two n
  simp only [he2, ↓reduceIte, Nat.mul_div_right n (by omega : 0 < 2)]
  have hpow_ne : (2 : ℂ) ^ (4 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have ha_ne : (ascPochhammer ℂ n).eval (a + 1 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact ha_half m (by linear_combination hm)
  have hd_ne : (ascPochhammer ℂ n).eval (d / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact hd_half m (by linear_combination hm)
  field_simp [hpow_ne, hfac_ne, ha_ne, hd_ne]

/-- **Theorem 3.1 (odd case, Eq. `(3.2)`)**: For `2a, d ∉ ℤ_0^-` and `n : ℕ`,
`₃F₂(-2n - 1, a, d + 1; 2a, d; 2) = -(1 / d) * ((3/2)_n / (a + 1/2)_n)`. -/
theorem terminating_3F2_two_odd {a d : ℂ} (ha : ∀ m : ℕ, 2 * a + m ≠ 0)
    (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n + 1 : ℂ), a, d + 1] ![2 * a, d] 2 =
      -(1 / d) * ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2)) := by
  have hd0 : d ≠ 0 := by simpa using hd 0
  have ha_half : ∀ m : ℕ, (a + 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 1); push_cast; linear_combination 2 * heq
  have hodd := exp_neg_half_mul_generalized_odd_coeff (by omega : 2 < 2 + 1)
    ![a, d + 1] ![2 * a, d]
    (fun j m ↦ by fin_cases j <;> simp [ha m, hd m])
    (fun w _ ↦ by
      rw [kummer_second_extension ha hd w]
      exact hasSum_kummer_extension_rhs ha hd w) n
  have hcons : (Fin.cons (-(2 * (n : ℂ) + 1)) ![a, d + 1] : Fin 3 → ℂ) =
      ![-(2 * n + 1 : ℂ), a, d + 1] := by
    ext i; fin_cases i <;> simp
  rw [hcons] at hodd
  have hnot : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  rw [hodd]
  simp only [hnot, ↓reduceIte, Nat.mul_add_div (by omega : 0 < 2),
    Nat.div_eq_of_lt (by omega : 1 < 2), add_zero]
  have hpow_ne : (2 : ℂ) ^ (4 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have ha_ne : (ascPochhammer ℂ n).eval (a + 1 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact ha_half m (by linear_combination hm)
  rw [pow_succ]
  field_simp [hd0, hpow_ne, hfac_ne, ha_ne]

/-- **Remark 3.1 (even case)**: Letting `d → ∞` in `(3.1)` recovers `(1.5)`:
`₃F₂(-2n, a, d + 1; 2a, d; 2) → (1/2)_n / (a + 1/2)_n`. -/
theorem tendsto_terminating_3F2_two_even_atTop {a : ℂ} (ha : ∀ m : ℕ, 2 * a + m ≠ 0) (n : ℕ) :
    Tendsto (fun d : ℝ ↦
        Hypergeometric.generalized ![-(2 * n : ℂ), a, (d : ℂ) + 1] ![2 * a, (d : ℂ)] 2)
      atTop (𝓝 ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2))) := by
  have hlim : Tendsto (fun d : ℝ ↦
      ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2)) *
        (1 + 2 * (n : ℂ) * ((d : ℂ))⁻¹))
      atTop (𝓝 ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2))) := by
    have h1 : Tendsto (fun d : ℝ ↦ 2 * (n : ℂ) * ((d : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := 2 * (n : ℂ))).mul tendsto_inv_ofReal_atTop
    have h2 : Tendsto (fun d : ℝ ↦ 1 + 2 * (n : ℂ) * ((d : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add h1
    have h3 := (tendsto_const_nhds
      (x := (ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2))).mul h2
    rw [mul_one] at h3
    exact h3
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ m : ℕ, (d : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd_half : ∀ m : ℕ, ((d : ℂ) / 2) + m ≠ 0 := fun m heq ↦ by
    apply hd (2 * m); push_cast; linear_combination 2 * heq
  rw [terminating_3F2_two_even ha hd n]
  have hdiv := ascPochhammer_succ_div hd_half n
  rw [show (d : ℂ) / 2 + 1 = 1 + (d : ℂ) / 2 by ring] at hdiv
  rw [hdiv]
  have hd_ne : (d : ℂ) ≠ 0 := by simpa using hd 0
  have hcoeff : 1 + (n : ℂ) / ((d : ℂ) / 2) = 1 + 2 * (n : ℂ) * ((d : ℂ))⁻¹ := by
    field_simp [hd_ne]
  rw [hcoeff]

/-- **Remark 3.1 (odd case)**: Letting `d → ∞` in `(3.2)` recovers `(1.6)`:
`₃F₂(-2n - 1, a, d + 1; 2a, d; 2) → 0`. -/
theorem tendsto_terminating_3F2_two_odd_atTop {a : ℂ} (ha : ∀ m : ℕ, 2 * a + m ≠ 0) (n : ℕ) :
    Tendsto (fun d : ℝ ↦
        Hypergeometric.generalized ![-(2 * n + 1 : ℂ), a, (d : ℂ) + 1] ![2 * a, (d : ℂ)] 2)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℝ ↦
      -((d : ℂ))⁻¹ * ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval (a + 1 / 2)))
      atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using tendsto_inv_ofReal_atTop.neg.mul_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd0
  have hd : ∀ m : ℕ, (d : ℂ) + m ≠ 0 := fun m heq ↦ by
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [terminating_3F2_two_odd ha hd n]
  ring

private lemma generalized_cancel_second_of_eq {u a b d : ℂ} (hd : ∀ m : ℕ, d + m ≠ 0) (z : ℂ) :
    Hypergeometric.generalized ![u, d, a] ![b, d] z =
      Hypergeometric.generalized ![u, a] ![b] z := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  refine tsum_congr fun k ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
    Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hdk : (ascPochhammer ℂ k).eval d ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    exact hd m (by linear_combination hm)
  field_simp [hdk]

/-- **Remark 3.2 (even case)**: Setting `d = a` and replacing `a` by `a - 1` in `(3.1)` yields
`₂F₁(-2n, a; 2a - 2; 2) = ((1/2)_n / (a - 1/2)_n) * ((a - 1 + 2n) / (a - 1))`. -/
theorem terminating_2F1_two_sub_two_even {a : ℂ} (ha : ∀ m : ℕ, 2 * a - 2 + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n : ℂ), a] ![2 * a - 2] 2 =
      ((ascPochhammer ℂ n).eval (1 / 2) / (ascPochhammer ℂ n).eval (a - 1 / 2)) *
        ((a - 1 + 2 * n) / (a - 1)) := by
  have ha1_ne : a - 1 ≠ 0 := fun h1 ↦ ha 0 (by linear_combination 2 * h1)
  have ha1 : ∀ m : ℕ, (a - 1) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m); push_cast; linear_combination 2 * heq
  have ha_sub : ∀ m : ℕ, (a - 1 / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m + 1); push_cast; linear_combination 2 * heq
  have h3 := terminating_3F2_two_even (a := a - 1) (d := a - 1)
    (fun m heq ↦ ha m (by linear_combination heq)) ha1 n
  rw [show (a - 1) + 1 = a by ring, show 2 * (a - 1) = 2 * a - 2 by ring,
    show (a - 1) + 1 / 2 = a - 1 / 2 by ring,
    generalized_cancel_second_of_eq ha1 2] at h3
  have ha1_half : ∀ m : ℕ, ((a - 1) / 2) + m ≠ 0 := fun m heq ↦ by
    apply ha (4 * m); push_cast; linear_combination 4 * heq
  have hdiv := ascPochhammer_succ_div ha1_half n
  rw [show (a - 1) / 2 + 1 = 1 + (a - 1) / 2 by ring] at hdiv
  rw [h3, hdiv]
  have hcoeff : 1 + (n : ℂ) / ((a - 1) / 2) = (a - 1 + 2 * n) / (a - 1) := by
    field_simp [ha1_ne]
  rw [hcoeff]

/-- **Remark 3.2 (odd case)**: Setting `d = a` and replacing `a` by `a - 1` in `(3.2)` yields
`₂F₁(-2n - 1, a; 2a - 2; 2) = -(1 / (a - 1)) * ((3/2)_n / (a - 1/2)_n)`. -/
theorem terminating_2F1_two_sub_two_odd {a : ℂ} (ha : ∀ m : ℕ, 2 * a - 2 + m ≠ 0) (n : ℕ) :
    Hypergeometric.generalized ![-(2 * n + 1 : ℂ), a] ![2 * a - 2] 2 =
      -(1 / (a - 1)) *
        ((ascPochhammer ℂ n).eval (3 / 2) / (ascPochhammer ℂ n).eval (a - 1 / 2)) := by
  have ha1 : ∀ m : ℕ, (a - 1) + m ≠ 0 := fun m heq ↦ by
    apply ha (2 * m); push_cast; linear_combination 2 * heq
  have h3 := terminating_3F2_two_odd (a := a - 1) (d := a - 1)
    (fun m heq ↦ ha m (by linear_combination heq)) ha1 n
  rw [show (a - 1) + 1 = a by ring, show 2 * (a - 1) = 2 * a - 2 by ring,
    show (a - 1) + 1 / 2 = a - 1 / 2 by ring,
    generalized_cancel_second_of_eq ha1 2] at h3
  exact h3

end

end Papers.arxiv_2608_05192
