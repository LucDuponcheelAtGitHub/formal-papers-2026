module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07198.FractionalDivisor

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2608_07198.DivisorTools

/-!
# Heath--Brown Identities for Fractional Powers of $\zeta$

This module formalizes the algebraic Heath--Brown identities of Section 3 of Nicolas Robles,
"Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).

## Main declarations

- `Papers.arxiv_2608_07198.truncArith`: truncation of an arithmetic function to $[1, V]$, with
  support-vanishing lemmas (`mul_apply_eq_zero_of_support_gt`, `pow_apply_eq_zero_of_support_gt`,
  `mul_apply_eq_of_eq_on_le`).
- `Papers.arxiv_2608_07198.hbBinomCoeff`, `Papers.arxiv_2608_07198.hbLambdaDepth`,
  `Papers.arxiv_2608_07198.hbLambda`, `Papers.arxiv_2608_07198.hbCollected_poly`: binomial
  coefficients $c_{b,j}$, collected coefficients $\lambda_{b,m}^{(\kappa)}$ and $\lambda_{b,m}$,
  polynomial collection identity, and explicit values for $b = 1, 2, 3$.
- `Papers.arxiv_2608_07198.evalFormalSeries`, `Papers.arxiv_2608_07198.cauchyProd`,
  `Papers.arxiv_2608_07198.cauchyPow`: formal power series substitution into
  `ArithmeticFunction ℂ` for elements vanishing at $n = 1$, with ring-homomorphism properties and
  the inverse-$b$-th-root relation `(1 - H) * B ^ b = 1`.
- `Papers.arxiv_2608_07198.heathBrown_negative_identity_depth`,
  `Papers.arxiv_2608_07198.prop_negative_identity`: general-depth (`rem:depth`) and fifth-order
  (`prop:negative-identity`) Heath--Brown identities for $d_{-h/b}$.
- `Papers.arxiv_2608_07198.heathBrown_moebius_identity`,
  `Papers.arxiv_2608_07198.heathBrown_positive_identity`: endpoint Möbius identity
  (`eq:mu-identity`) and positive rational identity (`eq:positive-identity`).
- `Papers.arxiv_2608_07198.heathBrown_minus_half_identity`,
  `Papers.arxiv_2608_07198.heathBrown_plus_half_identity`,
  `Papers.arxiv_2608_07198.heathBrown_minus_third_identity`,
  `Papers.arxiv_2608_07198.heathBrown_plus_third_identity`: concrete identities for $\pm 1/2$
  and $\pm 1/3$.

## Source correspondence

`main_HB_fractional.tex` (`arXiv:2608.07198`):
- Eqs. (3.1), (3.2) (`eq:d-minus-half-example`, `eq:d-plus-half-example`):
  `heathBrown_minus_half_identity`, `heathBrown_plus_half_identity`.
- Eqs. (3.3), (3.5), (3.6) (`eq:c-b-j-def`, `eq:lambda-bm`, `eq:collected-polynomial`):
  `hbBinomCoeff`, `hbLambdaDepth`, `hbLambda`, `hbCollected_poly`.
- Proposition 3.1 (`prop:negative-identity`, `eq:negative-identity`): `prop_negative_identity`.
- Remark 3.2 (`rem:depth`): `heathBrown_negative_identity_depth`.
- Eq. (3.11) (`eq:d-minus-third-example`): `heathBrown_minus_third_identity`.
- Eq. (3.13) (`eq:mu-identity`): `heathBrown_moebius_identity`.
- Eqs. (3.16), (3.17) (`eq:positive-identity`, `eq:d-plus-third-example`):
  `heathBrown_positive_identity`, `heathBrown_plus_third_identity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07198

open Finset

private lemma arith_sub_apply (f g : ArithmeticFunction ℂ) (n : ℕ) : (f - g) n = f n - g n := rfl

private lemma arith_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Truncation and support-vanishing in `ArithmeticFunction ℂ` -/

/-- Truncation of an arithmetic function $f$ to the initial segment $[1, V]$, returning $f(n)$ for
$n \le V$ and $0$ for $n > V$. -/
noncomputable def truncArith (f : ArithmeticFunction ℂ) (V : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if (n : ℝ) ≤ V then f n else 0, by simp⟩

/-- Definitional equality for `truncArith`. -/
theorem truncArith_def (f : ArithmeticFunction ℂ) (V : ℝ) (n : ℕ) :
    truncArith f V n = if (n : ℝ) ≤ V then f n else 0 := by rfl

/-- Evaluation formula for `truncArith`. -/
theorem truncArith_apply (f : ArithmeticFunction ℂ) (V : ℝ) (n : ℕ) :
    truncArith f V n = if (n : ℝ) ≤ V then f n else 0 := by rfl

/-- Value of `truncArith f V` on integers $n \le V$. -/
theorem truncArith_apply_of_le (f : ArithmeticFunction ℂ) {V : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ V) :
    truncArith f V n = f n := by simp [truncArith_def, hn]

/-- Vanishing of `truncArith f V` on integers $n > V$. -/
theorem truncArith_apply_of_gt (f : ArithmeticFunction ℂ) {V : ℝ} {n : ℕ} (hn : V < (n : ℝ)) :
    truncArith f V n = 0 := by simp [truncArith_def, not_le.mpr hn]

/-- Evaluation of `truncArith f V` at $n = 1$ whenever $V \ge 1$. -/
theorem truncArith_apply_one (f : ArithmeticFunction ℂ) {V : ℝ} (hV : 1 ≤ V) :
    truncArith f V 1 = f 1 := truncArith_apply_of_le f (by simpa using hV)

/-- If $f$ vanishes on $[1, X]$, then so does $f * g$ for every arithmetic function $g$. -/
theorem mul_apply_eq_zero_of_support_gt {f g : ArithmeticFunction ℂ} {X : ℝ}
    (hf : ∀ n : ℕ, (n : ℝ) ≤ X → f n = 0) {n : ℕ} (hn : (n : ℝ) ≤ X) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hn0⟩
  have hx2 : 1 ≤ x.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hprod.symm ▸ hn0))
  have hx1_le : x.1 ≤ n := by
    calc x.1 = x.1 * 1 := (mul_one x.1).symm
      _ ≤ x.1 * x.2 := Nat.mul_le_mul_left x.1 hx2
      _ = n := hprod
  rw [hf x.1 ((Nat.cast_le.mpr hx1_le).trans hn), zero_mul]

private lemma mul_apply_eq_zero_of_support_gt_mul {f g : ArithmeticFunction ℂ} {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hf : ∀ n : ℕ, (n : ℝ) ≤ X → f n = 0) (hg : ∀ n : ℕ, (n : ℝ) ≤ Y → g n = 0)
    {n : ℕ} (hn : (n : ℝ) ≤ X * Y) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, _⟩
  by_cases h1 : (x.1 : ℝ) ≤ X
  · rw [hf x.1 h1, zero_mul]
  · push Not at h1
    have h2 : (x.2 : ℝ) ≤ Y := by
      by_contra! hgt
      have hmul : X * Y < (x.1 : ℝ) * (x.2 : ℝ) := mul_lt_mul'' h1 hgt hX hY
      have hcast : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by exact_mod_cast hprod
      linarith
    rw [hg x.2 h2, mul_zero]

/-- If $H$ vanishes on $[1, V]$ ($V \ge 1$) and $k \ge 1$, then $H^{*k}$ vanishes on $[1, V^k]$. -/
theorem pow_apply_eq_zero_of_support_gt {H : ArithmeticFunction ℂ} {V : ℝ}
    (hV : 1 ≤ V) (hH : ∀ n : ℕ, (n : ℝ) ≤ V → H n = 0) {k : ℕ} (hk : 1 ≤ k)
    {n : ℕ} (hn : (n : ℝ) ≤ V ^ k) :
    (H ^ k) n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r generalizing n with
  | zero => simpa using hH n (by simpa using hn)
  | succ r ih =>
    rw [pow_succ]
    refine mul_apply_eq_zero_of_support_gt_mul (by positivity) (by linarith)
      (fun _ hm ↦ ih hm) hH (by rwa [← pow_succ])

/-- Multiplication by any arithmetic function $T$ preserves equality of coefficients on $[1, X]$. -/
theorem mul_apply_eq_of_eq_on_le {U W T : ArithmeticFunction ℂ} {X : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ≤ X → U n = W n) {n : ℕ} (hn : (n : ℝ) ≤ X) :
    (T * U) n = (T * W) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hn0⟩
  have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hprod.symm ▸ hn0))
  have hx2_le : x.2 ≤ n := by
    calc x.2 = 1 * x.2 := (one_mul x.2).symm
      _ ≤ x.1 * x.2 := Nat.mul_le_mul_right x.2 hx1
      _ = n := hprod
  rw [h x.2 ((Nat.cast_le.mpr hx2_le).trans hn)]

/-! ### Binomial and collected Heath--Brown coefficients -/

/-- Newton binomial coefficient $c_{b,j} = g_j(1/b)$ for $(1 - Z)^{-1/b}$ (`eq:c-b-j-def`). -/
noncomputable def hbBinomCoeff (b j : ℕ) : ℝ := binomCoeff j (1 / (b : ℝ))

/-- Definitional equality for `hbBinomCoeff`. -/
theorem hbBinomCoeff_def (b j : ℕ) : hbBinomCoeff b j = binomCoeff j (1 / (b : ℝ)) := by rfl

/-- Evaluation $c_{b,0} = 1$. -/
@[simp] theorem hbBinomCoeff_zero (b : ℕ) : hbBinomCoeff b 0 = 1 := by simp [hbBinomCoeff_def]

/-- Evaluation $c_{b,1} = 1/b$. -/
@[simp] theorem hbBinomCoeff_one (b : ℕ) : hbBinomCoeff b 1 = 1 / (b : ℝ) := by
  simp [hbBinomCoeff_def]

/-- Evaluation $c_{b,2} = (b + 1)/(2 b^2)$ for $b \ge 1$. -/
theorem hbBinomCoeff_two {b : ℕ} (hb : 1 ≤ b) :
    hbBinomCoeff b 2 = ((b : ℝ) + 1) / (2 * (b : ℝ) ^ 2) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hbBinomCoeff_def, binomCoeff_def, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num [Nat.factorial]; field_simp [hb0]; ring

/-- Evaluation $c_{b,3} = (b + 1)(2b + 1)/(6 b^3)$ for $b \ge 1$. -/
theorem hbBinomCoeff_three {b : ℕ} (hb : 1 ≤ b) :
    hbBinomCoeff b 3 = ((b : ℝ) + 1) * (2 * (b : ℝ) + 1) / (6 * (b : ℝ) ^ 3) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hbBinomCoeff_def, binomCoeff_succ, ← hbBinomCoeff_def, hbBinomCoeff_two hb]
  norm_num; field_simp [hb0]; ring

/-- Evaluation $c_{b,4} = (b + 1)(2b + 1)(3b + 1)/(24 b^4)$ for $b \ge 1$. -/
theorem hbBinomCoeff_four {b : ℕ} (hb : 1 ≤ b) :
    hbBinomCoeff b 4 =
      ((b : ℝ) + 1) * (2 * (b : ℝ) + 1) * (3 * (b : ℝ) + 1) / (24 * (b : ℝ) ^ 4) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hbBinomCoeff_def, binomCoeff_succ, ← hbBinomCoeff_def, hbBinomCoeff_three hb]
  norm_num; field_simp [hb0]; ring

/-- Endpoint evaluation $c_{1, j} = 1$ for all $j \ge 0$. -/
@[simp]
theorem hbBinomCoeff_one_left (j : ℕ) : hbBinomCoeff 1 j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hbBinomCoeff_def, binomCoeff_succ, ← hbBinomCoeff_def, ih]
    simp only [Nat.cast_one, div_one, one_mul, Nat.cast_add]
    rw [add_comm (1 : ℝ) (j : ℝ), div_self (by positivity)]

/-- Collected depth-$\kappa$ Heath--Brown coefficient
$\lambda_{b, m}^{(\kappa)} = (-1)^m \sum_{j = m}^{\kappa - 1} c_{b, j} \binom{j}{m}$
(`rem:depth`). -/
noncomputable def hbLambdaDepth (κ b m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * ∑ j ∈ Finset.Icc m (κ - 1), hbBinomCoeff b j * (Nat.choose j m : ℝ)

/-- Definitional equality for `hbLambdaDepth`. -/
theorem hbLambdaDepth_def (κ b m : ℕ) :
    hbLambdaDepth κ b m =
      (-1 : ℝ) ^ m * ∑ j ∈ Finset.Icc m (κ - 1), hbBinomCoeff b j * (Nat.choose j m : ℝ) := by rfl

/-- Fifth-order collected Heath--Brown coefficient $\lambda_{b, m} = \lambda_{b, m}^{(5)}$
(`eq:lambda-bm`). -/
noncomputable def hbLambda (b m : ℕ) : ℝ := hbLambdaDepth 5 b m

/-- Definitional equality for `hbLambda`. -/
theorem hbLambda_def (b m : ℕ) : hbLambda b m = hbLambdaDepth 5 b m := by rfl

/-- Collected polynomial identity (`eq:collected-polynomial`, generalized to depth $\kappa \ge 1$):
$\sum_{j = 0}^{\kappa - 1} c_{b, j} (1 - P)^j = \sum_{m = 0}^{\kappa - 1} \lambda_{b, m}^{(\kappa)}
P^m$. -/
theorem hbCollected_poly (κ b : ℕ) (hκ : 1 ≤ κ) (P : ArithmeticFunction ℂ) :
    ∑ j ∈ Finset.range κ, (hbBinomCoeff b j : ℂ) • (1 - P) ^ j =
      ∑ m ∈ Finset.range κ, (hbLambdaDepth κ b m : ℂ) • P ^ m := by
  have hexpand : ∀ j ∈ Finset.range κ,
      (hbBinomCoeff b j : ℂ) • (1 - P) ^ j =
        ∑ m ∈ Finset.range κ,
          if m ≤ j then
            ((hbBinomCoeff b j * (Nat.choose j m : ℝ) * (-1 : ℝ) ^ m : ℝ) : ℂ) • P ^ m
          else 0 := by
    intro j hj
    have hj_lt : j < κ := Finset.mem_range.mp hj
    have hpow : (1 - P) ^ j =
        ∑ m ∈ Finset.range (j + 1), ((-1 : ℂ) ^ m * (Nat.choose j m : ℂ)) • P ^ m := by
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast,
        neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hpow, Finset.smul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range κ).filter (· ≤ j) = Finset.range (j + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < κ := Finset.mem_range.mp hm
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range κ).filter (m ≤ ·) = Finset.Icc m (κ - 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt, ← Finset.sum_smul]
  congr 1; rw [hbLambdaDepth_def]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_Icc_four (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 0 4, f j = f 0 + f 1 + f 2 + f 3 + f 4) ∧
    (∑ j ∈ Finset.Icc 1 4, f j = f 1 + f 2 + f 3 + f 4) ∧
    (∑ j ∈ Finset.Icc 2 4, f j = f 2 + f 3 + f 4) ∧
    (∑ j ∈ Finset.Icc 3 4, f j = f 3 + f 4) ∧
    (∑ j ∈ Finset.Icc 4 4, f j = f 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_Icc_succ_top]
  · simp [Finset.sum_Icc_succ_top]
  · simp [Finset.sum_Icc_succ_top]
  · simp [Finset.sum_Icc_succ_top]
  · simp

/-- Explicit fifth-order Heath--Brown coefficients for $b = 1$: $(5, -10, 10, -5, 1)$. -/
theorem hbLambda_one_values :
    hbLambda 1 0 = 5 ∧ hbLambda 1 1 = -10 ∧ hbLambda 1 2 = 10 ∧
      hbLambda 1 3 = -5 ∧ hbLambda 1 4 = 1 := by
  simp only [hbLambda_def, hbLambdaDepth_def, show 5 - 1 = 4 from rfl,
    (sum_Icc_four _).1, (sum_Icc_four _).2.1, (sum_Icc_four _).2.2.1,
    (sum_Icc_four _).2.2.2.1, (sum_Icc_four _).2.2.2.2, hbBinomCoeff_one_left]
  norm_num [Nat.choose]

/-- Explicit fifth-order Heath--Brown coefficients for $b = 2$:
$(315/128, -105/32, 189/64, -45/32, 35/128)$. -/
theorem hbLambda_two_values :
    hbLambda 2 0 = 315 / 128 ∧ hbLambda 2 1 = -(105 / 32) ∧ hbLambda 2 2 = 189 / 64 ∧
      hbLambda 2 3 = -(45 / 32) ∧ hbLambda 2 4 = 35 / 128 := by
  have h2 : hbBinomCoeff 2 2 = 3 / 8 := by rw [hbBinomCoeff_two (by omega)]; norm_num
  have h3 : hbBinomCoeff 2 3 = 5 / 16 := by rw [hbBinomCoeff_three (by omega)]; norm_num
  have h4 : hbBinomCoeff 2 4 = 35 / 128 := by rw [hbBinomCoeff_four (by omega)]; norm_num
  simp only [hbLambda_def, hbLambdaDepth_def, show 5 - 1 = 4 from rfl,
    (sum_Icc_four _).1, (sum_Icc_four _).2.1, (sum_Icc_four _).2.2.1,
    (sum_Icc_four _).2.2.2.1, (sum_Icc_four _).2.2.2.2,
    hbBinomCoeff_zero, hbBinomCoeff_one, h2, h3, h4]
  norm_num [Nat.choose]

/-- Explicit fifth-order Heath--Brown coefficients for $b = 3$:
$(455/243, -455/243, 130/81, -182/243, 35/243)$. -/
theorem hbLambda_three_values :
    hbLambda 3 0 = 455 / 243 ∧ hbLambda 3 1 = -(455 / 243) ∧ hbLambda 3 2 = 130 / 81 ∧
      hbLambda 3 3 = -(182 / 243) ∧ hbLambda 3 4 = 35 / 243 := by
  have h2 : hbBinomCoeff 3 2 = 2 / 9 := by rw [hbBinomCoeff_two (by omega)]; norm_num
  have h3 : hbBinomCoeff 3 3 = 14 / 81 := by rw [hbBinomCoeff_three (by omega)]; norm_num
  have h4 : hbBinomCoeff 3 4 = 35 / 243 := by rw [hbBinomCoeff_four (by omega)]; norm_num
  simp only [hbLambda_def, hbLambdaDepth_def, show 5 - 1 = 4 from rfl,
    (sum_Icc_four _).1, (sum_Icc_four _).2.1, (sum_Icc_four _).2.2.1,
    (sum_Icc_four _).2.2.2.1, (sum_Icc_four _).2.2.2.2,
    hbBinomCoeff_zero, hbBinomCoeff_one, h2, h3, h4]
  norm_num [Nat.choose]

/-! ### Formal power series substitution in `ArithmeticFunction ℂ` -/

/-- If $H(1) = 0$, then $H^{*j}(n) = 0$ for every $n < 2^j$. -/
theorem pow_apply_eq_zero_of_apply_one_zero {H : ArithmeticFunction ℂ} (hH1 : H 1 = 0)
    {j n : ℕ} (hn : n < 2 ^ j) : (H ^ j) n = 0 := by
  induction j generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp
  | succ j ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hn0⟩
    have hx2 : 1 ≤ x.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hprod.symm ▸ hn0))
    by_cases h1 : x.2 = 1
    · rw [h1, hH1, mul_zero]
    · have hx1_lt : x.1 < 2 ^ j := by
        have hmul : x.1 * 2 ≤ n := hprod ▸ Nat.mul_le_mul_left x.1 (by omega)
        rw [pow_succ] at hn; omega
      rw [ih hx1_lt, zero_mul]

/-- Formal power series substitution $C(H) = \sum_{j \ge 0} c_j H^{*j}$ into `ArithmeticFunction ℂ`,
evaluated at $n$ by truncating at $j \le n$. -/
noncomputable def evalFormalSeries (c : ℕ → ℂ) (H : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ ∑ j ∈ Finset.range (n + 1), c j * (H ^ j) n, by simp⟩

/-- Definitional equality for `evalFormalSeries`. -/
theorem evalFormalSeries_def (c : ℕ → ℂ) (H : ArithmeticFunction ℂ) (n : ℕ) :
    evalFormalSeries c H n = ∑ j ∈ Finset.range (n + 1), c j * (H ^ j) n := by rfl

/-- Cauchy product of formal power series coefficient sequences. -/
def cauchyProd (c d : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), c i * d (k - i)

/-- Definitional equality for `cauchyProd`. -/
theorem cauchyProd_def (c d : ℕ → ℂ) (k : ℕ) :
    cauchyProd c d k = ∑ i ∈ Finset.range (k + 1), c i * d (k - i) := by rfl

/-- Iterated Cauchy power of a formal power series coefficient sequence. -/
def cauchyPow (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun k ↦ if k = 0 then 1 else 0
  | b + 1 => cauchyProd (cauchyPow c b) c

/-- Zero-th Cauchy power is the delta sequence. -/
@[simp]
theorem cauchyPow_zero (c : ℕ → ℂ) (k : ℕ) : cauchyPow c 0 k = if k = 0 then 1 else 0 := by rfl

/-- Successor recurrence for `cauchyPow`. -/
@[simp]
theorem cauchyPow_succ (c : ℕ → ℂ) (b : ℕ) :
    cauchyPow c (b + 1) = cauchyProd (cauchyPow c b) c := by rfl

/-- When $H(1) = 0$, `evalFormalSeries c H n` agrees with the partial sum up to any $M$ satisfying
$n < 2^M$. -/
theorem evalFormalSeries_apply_eq_sum_range (c : ℕ → ℂ) {H : ArithmeticFunction ℂ}
    (hH1 : H 1 = 0) {M n : ℕ} (hn : n < 2 ^ M) :
    evalFormalSeries c H n = ∑ j ∈ Finset.range M, c j * (H ^ j) n := by
  set K := max (n + 1) M
  have h1 : ∑ j ∈ Finset.range (n + 1), c j * (H ^ j) n =
      ∑ j ∈ Finset.range K, c j * (H ^ j) n := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hnot ↦ ?_
    have hj : n + 1 ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
    have hlt : n < 2 ^ j := (Nat.lt_succ_self n).trans
      ((Nat.lt_two_pow_self (n := n + 1)).trans_le (Nat.pow_le_pow_right two_pos hj))
    rw [pow_apply_eq_zero_of_apply_one_zero hH1 hlt, mul_zero]
  have h2 : ∑ j ∈ Finset.range M, c j * (H ^ j) n =
      ∑ j ∈ Finset.range K, c j * (H ^ j) n := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hnot ↦ ?_
    have hj : M ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
    rw [pow_apply_eq_zero_of_apply_one_zero hH1 (hn.trans_le (Nat.pow_le_pow_right two_pos hj)),
      mul_zero]
  rw [evalFormalSeries_def, h1, h2]

private lemma evalFormalSeries_delta (H : ArithmeticFunction ℂ) :
    evalFormalSeries (fun k ↦ if k = 0 then 1 else 0) H = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [evalFormalSeries_def, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- Multiplicativity of formal power series substitution when $H(1) = 0$:
$C(H) * D(H) = (C \cdot D)(H)$. -/
theorem evalFormalSeries_mul (c d : ℕ → ℂ) {H : ArithmeticFunction ℂ} (hH1 : H 1 = 0) :
    evalFormalSeries c H * evalFormalSeries d H = evalFormalSeries (cauchyProd c d) H := by
  ext n
  set M := n + 1
  have hnM : n < 2 ^ M := (Nat.lt_succ_self n).trans (Nat.lt_two_pow_self (n := n + 1))
  let Pc : ArithmeticFunction ℂ := ∑ i ∈ Finset.range M, c i • H ^ i
  let Pd : ArithmeticFunction ℂ := ∑ j ∈ Finset.range M, d j • H ^ j
  have hPc : ∀ k : ℕ, (k : ℝ) ≤ (n : ℝ) → evalFormalSeries c H k = Pc k := fun k hk ↦ by
    rw [evalFormalSeries_apply_eq_sum_range c hH1 (M := M) ((Nat.cast_le.mp hk).trans_lt hnM),
      arith_sum_apply]
    simp
  have hPd : ∀ k : ℕ, (k : ℝ) ≤ (n : ℝ) → evalFormalSeries d H k = Pd k := fun k hk ↦ by
    rw [evalFormalSeries_apply_eq_sum_range d hH1 (M := M) ((Nat.cast_le.mp hk).trans_lt hnM),
      arith_sum_apply]
    simp
  have hmul_eq : (evalFormalSeries c H * evalFormalSeries d H) n = (Pc * Pd) n := by
    calc (evalFormalSeries c H * evalFormalSeries d H) n
        = (evalFormalSeries c H * Pd) n := mul_apply_eq_of_eq_on_le hPd le_rfl
      _ = (Pd * evalFormalSeries c H) n := by rw [mul_comm]
      _ = (Pd * Pc) n := mul_apply_eq_of_eq_on_le hPc le_rfl
      _ = (Pc * Pd) n := by rw [mul_comm]
  rw [hmul_eq, evalFormalSeries_apply_eq_sum_range (cauchyProd c d) hH1 hnM]
  have hprod : Pc * Pd = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (c i * d j) • H ^ (i + j) := by
    simp only [Pc, Pd, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, pow_add]
  rw [hprod, arith_sum_apply]
  simp_rw [arith_sum_apply, smul_apply, smul_eq_mul]
  rw [← Finset.sum_product']
  have hfilt : ∑ p ∈ Finset.range M ×ˢ Finset.range M, c p.1 * d p.2 * (H ^ (p.1 + p.2)) n =
      ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ p.1 + p.2 < M),
        c p.1 * d p.2 * (H ^ (p.1 + p.2)) n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    have hge : M ≤ p.1 + p.2 := Nat.le_of_not_lt (fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩))
    rw [pow_apply_eq_zero_of_apply_one_zero hH1 (hnM.trans_le (Nat.pow_le_pow_right two_pos hge)),
      mul_zero]
  rw [hfilt]
  have hrhs : ∑ k ∈ Finset.range M, cauchyProd c d k * (H ^ k) n =
      ∑ q ∈ (Finset.range M).sigma (fun k ↦ Finset.range (k + 1)),
        c q.2 * d (q.1 - q.2) * (H ^ q.1) n := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [cauchyProd_def, Finset.sum_mul]
  rw [hrhs]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
    (fun _ _ ↦ by simp)
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hp ⊢
    omega
  · rintro ⟨k, i⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hq ⊢
    omega
  · rintro ⟨i, j⟩ _; ext <;> simp
  · rintro ⟨k, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq; ext <;> simp; omega

/-- Power compatibility of formal power series substitution when $H(1) = 0$. -/
theorem evalFormalSeries_pow (c : ℕ → ℂ) {H : ArithmeticFunction ℂ} (hH1 : H 1 = 0) (b : ℕ) :
    evalFormalSeries c H ^ b = evalFormalSeries (cauchyPow c b) H := by
  induction b with
  | zero => exact (evalFormalSeries_delta H).symm
  | succ b ih => rw [pow_succ, ih, evalFormalSeries_mul _ _ hH1, cauchyPow_succ]

private lemma binomCoeffC_zero_param (k : ℕ) :
    binomCoeffC k 0 = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ite_eq_right hk, binomCoeffC_def]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk)) (by simp), zero_div]

private lemma binomCoeffC_one_param (k : ℕ) : binomCoeffC k 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [binomCoeffC_succ, ih, one_mul, add_comm (1 : ℂ), ← Nat.cast_succ,
      div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]

private lemma cauchyPow_binomCoeffC (z : ℂ) (m : ℕ) :
    cauchyPow (fun j ↦ binomCoeffC j z) m = fun k ↦ binomCoeffC k ((m : ℂ) * z) := by
  induction m with
  | zero => funext k; simp [binomCoeffC_zero_param]
  | succ m ih =>
    funext k; rw [cauchyPow_succ, cauchyProd_def, ih, sum_binomCoeffC_mul_binomCoeffC]
    congr 1; push_cast; ring

/-- Formal inverse $b$-th root relation $(1 - H) * C_b(H)^{*b} = 1$ in `ArithmeticFunction ℂ`
whenever $b \ge 1$ and $H(1) = 0$. -/
theorem evalFormalSeries_one_sub_X_mul_pow {b : ℕ} (hb : 1 ≤ b)
    {H : ArithmeticFunction ℂ} (hH1 : H 1 = 0) :
    (1 - H) * evalFormalSeries (fun j ↦ (hbBinomCoeff b j : ℂ)) H ^ b = 1 := by
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : (fun j ↦ (hbBinomCoeff b j : ℂ)) = fun j ↦ binomCoeffC j (1 / (b : ℂ)) := by
    funext j; rw [hbBinomCoeff_def, ← binomCoeffC_ofReal]; push_cast; rfl
  have hpow : evalFormalSeries (fun j ↦ (hbBinomCoeff b j : ℂ)) H ^ b =
      evalFormalSeries (fun _ ↦ 1) H := by
    rw [evalFormalSeries_pow _ hH1, hcoeff, cauchyPow_binomCoeffC]
    congr 1; funext k; rw [mul_one_div_cancel hb0, binomCoeffC_one_param]
  let d : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0
  have h1sub : (1 - H : ArithmeticFunction ℂ) = evalFormalSeries d H := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have h2 : n < 2 ^ max 2 (n + 1) :=
        (Nat.lt_succ_self n).trans ((Nat.lt_two_pow_self (n := n + 1)).trans_le
          (Nat.pow_le_pow_right two_pos (le_max_right _ _)))
      rw [evalFormalSeries_apply_eq_sum_range d hH1 h2]
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left 2 (n + 1))) (fun j _ hnot ↦ by
        have hj : 2 ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
        have h0 : j ≠ 0 := by omega
        have h1 : j ≠ 1 := by omega
        simp [d, h0, h1])]
      simp [d, Finset.sum_range_succ, sub_eq_add_neg]
  rw [hpow, h1sub, evalFormalSeries_mul d _ hH1]
  have hprod : cauchyProd d (fun _ ↦ 1) = fun k ↦ if k = 0 then 1 else 0 := by
    funext k; rw [cauchyProd_def]
    rcases k with _ | k
    · simp [d]
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 ≤ k + 2)) (fun i _ hnot ↦ by
        have hi : 2 ≤ i := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
        have h0 : i ≠ 0 := by omega
        have h1 : i ≠ 1 := by omega
        simp [d, h0, h1])]
      simp [d, Finset.sum_range_succ]
  rw [hprod, evalFormalSeries_delta H]

/-! ### General-depth, fifth-order, Möbius, and positive Heath--Brown identities -/

private lemma evalFormalSeries_apply_eq_sum_of_support_gt (c : ℕ → ℂ)
    {H : ArithmeticFunction ℂ} {V : ℝ} (hV : 1 ≤ V)
    (hH : ∀ n : ℕ, (n : ℝ) ≤ V → H n = 0) {κ : ℕ} (hκ : 1 ≤ κ)
    {n : ℕ} (hn : (n : ℝ) ≤ V ^ κ) :
    evalFormalSeries c H n = (∑ j ∈ Finset.range κ, c j • H ^ j) n := by
  have hH1 : H 1 = 0 := hH 1 (by simpa using hV)
  have hnM : n < 2 ^ max κ (n + 1) := (Nat.lt_succ_self n).trans
    ((Nat.lt_two_pow_self (n := n + 1)).trans_le (Nat.pow_le_pow_right two_pos (le_max_right _ _)))
  rw [evalFormalSeries_apply_eq_sum_range c hH1 hnM, arith_sum_apply]
  simp only [smul_apply, smul_eq_mul]
  symm
  refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hnot ↦ ?_
  have hj : κ ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
  rw [pow_apply_eq_zero_of_support_gt hV hH (hκ.trans hj) (hn.trans (pow_le_pow_right₀ hV hj)),
    mul_zero]

/-- General-depth Heath--Brown identity (`rem:depth`): for any depth $\kappa \ge 1$, integers
$1 \le h \le b$, threshold $V \ge 1$, and $n \le V^\kappa$,
$d_{-h/b}(n) = \sum_{m=0}^{\kappa-1} \lambda_{b,m}^{(\kappa)}
(\zeta^{*hm} * F^{*(bm+1)})(n)$ where $F = \mathrm{truncArith}(d_{-h/b}, V)$. -/
theorem heathBrown_negative_identity_depth {κ h b : ℕ} (hκ : 1 ≤ κ) (hh : 1 ≤ h) (hhb : h ≤ b)
    {V : ℝ} (hV : 1 ≤ V) {n : ℕ} (hn : (n : ℝ) ≤ V ^ κ) :
    generalizedDivisor ((-(h : ℝ) / (b : ℝ) : ℝ) : ℂ) n =
      (∑ m ∈ Finset.range κ, (hbLambdaDepth κ b m : ℂ) •
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (h * m) *
          (truncArith (generalizedDivisor ((-(h : ℝ) / (b : ℝ) : ℝ) : ℂ)) V) ^ (b * m + 1))) n := by
  have hb : 1 ≤ b := hh.trans hhb
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A : ArithmeticFunction ℂ := generalizedDivisor ((-(h : ℝ) / (b : ℝ) : ℝ) : ℂ)
  let ζ : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  let F : ArithmeticFunction ℂ := truncArith A V
  let P : ArithmeticFunction ℂ := ζ ^ h * F ^ b
  let H : ArithmeticFunction ℂ := 1 - P
  let E : ArithmeticFunction ℂ := A - F
  have hAζ : A ^ b * ζ ^ h = 1 := by
    have hAb : A ^ b = generalizedDivisor (-(h : ℂ)) := by
      dsimp only [A]; rw [generalizedDivisor_pow_eq]
      congr 1; rw [show (b : ℝ) * (-(h : ℝ) / (b : ℝ)) = -(h : ℝ) by field_simp [hbR]]
      push_cast; rfl
    have hζh : ζ ^ h = generalizedDivisor (h : ℂ) := by
      dsimp only [ζ]; rw [← generalizedDivisor_one, generalizedDivisor_pow_eqC, mul_one]
    rw [hAb, hζh, mul_comm, generalizedDivisor_mul_negC]
  have hE : ∀ k : ℕ, (k : ℝ) ≤ V → E k = 0 := fun k hk ↦ by
    dsimp only [E, F]; rw [arith_sub_apply, truncArith_apply_of_le A hk, sub_self]
  have hH_supp : ∀ k : ℕ, (k : ℝ) ≤ V → H k = 0 := by
    have hH_fac : H = E * (ζ ^ h * ∑ u ∈ Finset.range b, A ^ u * F ^ (b - 1 - u)) := by
      have hgeom : (A - F) * ∑ u ∈ Finset.range b, A ^ u * F ^ (b - 1 - u) = A ^ b - F ^ b := by
        simpa [mul_comm] using geom_sum₂_mul A F b
      dsimp only [H, P, E]
      calc 1 - ζ ^ h * F ^ b = ζ ^ h * A ^ b - ζ ^ h * F ^ b := by rw [← hAζ, mul_comm]
        _ = ζ ^ h * (A ^ b - F ^ b) := by rw [mul_sub]
        _ = ζ ^ h * ((A - F) * ∑ u ∈ Finset.range b, A ^ u * F ^ (b - 1 - u)) := by rw [hgeom]
        _ = (A - F) * (ζ ^ h * ∑ u ∈ Finset.range b, A ^ u * F ^ (b - 1 - u)) := by ring
    intro k hk; rw [hH_fac]; exact mul_apply_eq_zero_of_support_gt hE hk
  have hH1 : H 1 = 0 := hH_supp 1 (by simpa using hV)
  let c : ℕ → ℂ := fun j ↦ (hbBinomCoeff b j : ℂ)
  let B : ArithmeticFunction ℂ := evalFormalSeries c H
  have hHB : (1 - H) * B ^ b = 1 := evalFormalSeries_one_sub_X_mul_pow hb hH1
  have hFB_pow : (F * B) ^ b = A ^ b := by
    have hζ_ne : ζ ^ h ≠ 0 := fun h0 ↦ by
      have h1 : (ζ ^ h) 1 = 0 := by rw [h0]; rfl
      have hζ1 : (ζ ^ h) 1 = 1 := by
        dsimp only [ζ]
        rw [← generalizedDivisor_one, generalizedDivisor_pow_eqC, mul_one,
          generalizedDivisor_apply_one]
      exact one_ne_zero (hζ1.symm.trans h1)
    apply arithmeticFunction_mul_left_cancel hζ_ne
    calc ζ ^ h * (F * B) ^ b = (ζ ^ h * F ^ b) * B ^ b := by rw [mul_pow]; ring
      _ = (1 - H) * B ^ b := by rw [show 1 - H = ζ ^ h * F ^ b by dsimp only [H, P]; ring]
      _ = 1 := hHB
      _ = ζ ^ h * A ^ b := by rw [mul_comm, hAζ]
  have hA1 : A 1 = 1 := generalizedDivisor_apply_one _
  have hFB1 : (F * B) 1 = 1 := by
    rw [ArithmeticFunction.mul_apply_one, truncArith_apply_one A hV, hA1, one_mul]
    rw [evalFormalSeries_apply_eq_sum_range c hH1 (M := 1) (by norm_num)]
    simp [c]
  have hFB_eq : F * B = A := eq_of_pow_eq_of_apply_one_eq_one hb hFB_pow hFB1 hA1
  have hB_trunc : ∀ k : ℕ, (k : ℝ) ≤ V ^ κ →
      B k = (∑ j ∈ Finset.range κ, (hbBinomCoeff b j : ℂ) • H ^ j) k :=
    fun k hk ↦ evalFormalSeries_apply_eq_sum_of_support_gt c hV hH_supp hκ hk
  have hcol : F * (∑ j ∈ Finset.range κ, (hbBinomCoeff b j : ℂ) • H ^ j) =
      ∑ m ∈ Finset.range κ, (hbLambdaDepth κ b m : ℂ) • (ζ ^ (h * m) * F ^ (b * m + 1)) := by
    rw [show H = 1 - P from rfl, hbCollected_poly κ b hκ P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm]; congr 1; dsimp only [P]
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ]; ring
  change A n = (∑ m ∈ Finset.range κ, (hbLambdaDepth κ b m : ℂ) • (ζ ^ (h * m) * F ^ (b * m + 1))) n
  rw [← hFB_eq, mul_apply_eq_of_eq_on_le hB_trunc hn, hcol]

/-- Fifth-order Heath--Brown identity (`prop:negative-identity`, `eq:negative-identity`):
for $1 \le h \le b$ (in particular for reduced fractions $h/b$), $V \ge 1$, and $n \le V^5$,
$d_{-h/b}(n) = \sum_{m=0}^{4} \lambda_{b, m} (\zeta^{*hm} * F^{*(bm+1)})(n)$. -/
theorem prop_negative_identity {h b : ℕ} (hh : 1 ≤ h) (hhb : h ≤ b) {V : ℝ} (hV : 1 ≤ V)
    {n : ℕ} (hn : (n : ℝ) ≤ V ^ 5) :
    generalizedDivisor ((-(h : ℝ) / (b : ℝ) : ℝ) : ℂ) n =
      (∑ m ∈ Finset.range 5, (hbLambda b m : ℂ) •
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (h * m) *
          (truncArith (generalizedDivisor ((-(h : ℝ) / (b : ℝ) : ℝ) : ℂ)) V) ^ (b * m + 1))) n :=
  heathBrown_negative_identity_depth (by omega) hh hhb hV hn

/-- Fifth-order Heath--Brown identity for positive rational exponents (`eq:positive-identity`):
for $1 \le h < b$, $V \ge 1$, and $n \le V^5$,
$d_{h/b}(n) = \sum_{m=0}^{4} \lambda_{b,m} (\zeta^{*(1 + (b-h)m)} * G^{*(bm+1)})(n)$
where $G = \mathrm{truncArith}(d_{-(b-h)/b}, V)$. -/
theorem heathBrown_positive_identity {h b : ℕ} (hh : 1 ≤ h) (hhb : h < b) {V : ℝ}
    (hV : 1 ≤ V) {n : ℕ} (hn : (n : ℝ) ≤ V ^ 5) :
    generalizedDivisor (((h : ℝ) / (b : ℝ) : ℝ) : ℂ) n =
      (∑ m ∈ Finset.range 5, (hbLambda b m : ℂ) •
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (1 + (b - h) * m) *
          (truncArith (generalizedDivisor ((-((b - h : ℕ) : ℝ) / (b : ℝ) : ℝ) : ℂ)) V) ^
            (b * m + 1))) n := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  let G : ArithmeticFunction ℂ :=
    truncArith (generalizedDivisor ((-((b - h : ℕ) : ℝ) / (b : ℝ) : ℝ) : ℂ)) V
  have hfac : generalizedDivisor (((h : ℝ) / (b : ℝ) : ℝ) : ℂ) =
      ζ * generalizedDivisor ((-((b - h : ℕ) : ℝ) / (b : ℝ) : ℝ) : ℂ) := by
    dsimp only [ζ]
    rw [← generalizedDivisor_one, ← Complex.ofReal_one,
      generalizedDivisor_mul_generalizedDivisor]
    congr 2; rw [Nat.cast_sub hhb.le]; field_simp [hb0]; ring
  have hneg : ∀ k : ℕ, (k : ℝ) ≤ V ^ 5 →
      generalizedDivisor ((-((b - h : ℕ) : ℝ) / (b : ℝ) : ℝ) : ℂ) k =
        (∑ m ∈ Finset.range 5, (hbLambda b m : ℂ) • (ζ ^ ((b - h) * m) * G ^ (b * m + 1))) k :=
    fun k hk ↦ prop_negative_identity (by omega) (Nat.sub_le b h) hV hk
  have hdist : ζ * ∑ m ∈ Finset.range 5,
        (hbLambda b m : ℂ) • (ζ ^ ((b - h) * m) * G ^ (b * m + 1)) =
      ∑ m ∈ Finset.range 5,
        (hbLambda b m : ℂ) • (ζ ^ (1 + (b - h) * m) * G ^ (b * m + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm]; congr 1; rw [pow_add ζ 1 ((b - h) * m), pow_one, mul_assoc]
  rw [hfac, mul_apply_eq_of_eq_on_le hneg hn, hdist]

private lemma sum_range_five_eq (f : ℕ → ArithmeticFunction ℂ) :
    ∑ m ∈ Finset.range 5, f m = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Finset.sum_range_succ]

/-- Fifth-order Heath--Brown identity for the Möbius function (`eq:mu-identity`):
$\mu(n) = (5 F_\mu - 10 \zeta F_\mu^2 + 10 \zeta^2 F_\mu^3 - 5 \zeta^3 F_\mu^4 +
\zeta^4 F_\mu^5)(n)$ for $n \le V^5$. -/
theorem heathBrown_moebius_identity {V : ℝ} (hV : 1 ≤ V) {n : ℕ} (hn : (n : ℝ) ≤ V ^ 5) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℂ) n =
      (let F := truncArith (ArithmeticFunction.moebius : ArithmeticFunction ℂ) V
       let ζ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
       (5 : ℂ) • F - (10 : ℂ) • (ζ * F ^ 2) + (10 : ℂ) • (ζ ^ 2 * F ^ 3) -
         (5 : ℂ) • (ζ ^ 3 * F ^ 4) + ζ ^ 4 * F ^ 5) n := by
  have h := prop_negative_identity (h := 1) (b := 1) le_rfl le_rfl hV hn
  have hdiv : generalizedDivisor ((-(1 : ℕ) / (1 : ℕ) : ℝ) : ℂ) =
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by norm_num
  rw [hdiv, sum_range_five_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := hbLambda_one_values
  rw [h]; congr 1; ext k
  simp only [h0, h1, h2, h3, h4, add_apply, arith_sub_apply, smul_apply, smul_eq_mul,
    mul_zero, zero_add, mul_one, pow_zero, pow_one, one_mul]
  norm_num; ring

/-! ### Concrete identities for $\pm 1/2$ and $\pm 1/3$ -/

/-- Explicit fifth-order identity for $d_{-1/2}$ (`eq:d-minus-half-example`). -/
theorem heathBrown_minus_half_identity {V : ℝ} (hV : 1 ≤ V) {n : ℕ} (hn : (n : ℝ) ≤ V ^ 5) :
    generalizedDivisor ((-(1 / 2) : ℝ) : ℂ) n =
      (let F := truncArith (generalizedDivisor ((-(1 / 2) : ℝ) : ℂ)) V
       let ζ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
       ((315 / 128 : ℝ) : ℂ) • F - ((105 / 32 : ℝ) : ℂ) • (ζ * F ^ 3) +
         ((189 / 64 : ℝ) : ℂ) • (ζ ^ 2 * F ^ 5) - ((45 / 32 : ℝ) : ℂ) • (ζ ^ 3 * F ^ 7) +
         ((35 / 128 : ℝ) : ℂ) • (ζ ^ 4 * F ^ 9)) n := by
  have h := prop_negative_identity (h := 1) (b := 2) (by omega) (by omega) hV hn
  rw [show ((-(1 : ℕ) / (2 : ℕ) : ℝ) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
    sum_range_five_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := hbLambda_two_values
  rw [h]; congr 1; ext k
  simp only [h0, h1, h2, h3, h4, add_apply, arith_sub_apply, smul_apply, smul_eq_mul,
    mul_zero, zero_add, mul_one, pow_zero, pow_one, one_mul]
  norm_num; ring

/-- Explicit fifth-order identity for $d_{1/2}$ (`eq:d-plus-half-example`). -/
theorem heathBrown_plus_half_identity {V : ℝ} (hV : 1 ≤ V) {n : ℕ} (hn : (n : ℝ) ≤ V ^ 5) :
    generalizedDivisor ((1 / 2 : ℝ) : ℂ) n =
      (let F := truncArith (generalizedDivisor ((-(1 / 2) : ℝ) : ℂ)) V
       let ζ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
       ((315 / 128 : ℝ) : ℂ) • (ζ * F) - ((105 / 32 : ℝ) : ℂ) • (ζ ^ 2 * F ^ 3) +
         ((189 / 64 : ℝ) : ℂ) • (ζ ^ 3 * F ^ 5) - ((45 / 32 : ℝ) : ℂ) • (ζ ^ 4 * F ^ 7) +
         ((35 / 128 : ℝ) : ℂ) • (ζ ^ 5 * F ^ 9)) n := by
  have h := heathBrown_positive_identity (h := 1) (b := 2) (by omega) (by omega) hV hn
  rw [show (((1 : ℕ) / (2 : ℕ) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show ((-((2 - 1 : ℕ) : ℝ) / (2 : ℕ) : ℝ) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
    sum_range_five_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := hbLambda_two_values
  rw [h]; congr 1; ext k
  simp only [h0, h1, h2, h3, h4, add_apply, arith_sub_apply, smul_apply, smul_eq_mul,
    mul_zero, zero_add, mul_one, pow_one]
  norm_num; ring

/-- Explicit fifth-order identity for $d_{-1/3}$ (`eq:d-minus-third-example`). -/
theorem heathBrown_minus_third_identity {V : ℝ} (hV : 1 ≤ V) {n : ℕ} (hn : (n : ℝ) ≤ V ^ 5) :
    generalizedDivisor ((-(1 / 3) : ℝ) : ℂ) n =
      (let F := truncArith (generalizedDivisor ((-(1 / 3) : ℝ) : ℂ)) V
       let ζ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
       ((455 / 243 : ℝ) : ℂ) • F - ((455 / 243 : ℝ) : ℂ) • (ζ * F ^ 4) +
         ((130 / 81 : ℝ) : ℂ) • (ζ ^ 2 * F ^ 7) - ((182 / 243 : ℝ) : ℂ) • (ζ ^ 3 * F ^ 10) +
         ((35 / 243 : ℝ) : ℂ) • (ζ ^ 4 * F ^ 13)) n := by
  have h := prop_negative_identity (h := 1) (b := 3) (by omega) (by omega) hV hn
  rw [show ((-(1 : ℕ) / (3 : ℕ) : ℝ) : ℂ) = ((-(1 / 3) : ℝ) : ℂ) by norm_num,
    sum_range_five_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := hbLambda_three_values
  rw [h]; congr 1; ext k
  simp only [h0, h1, h2, h3, h4, add_apply, arith_sub_apply, smul_apply, smul_eq_mul,
    mul_zero, zero_add, mul_one, pow_zero, pow_one, one_mul]
  norm_num; ring

/-- Explicit fifth-order identity for $d_{1/3}$ (`eq:d-plus-third-example`). -/
theorem heathBrown_plus_third_identity {V : ℝ} (hV : 1 ≤ V) {n : ℕ} (hn : (n : ℝ) ≤ V ^ 5) :
    generalizedDivisor ((1 / 3 : ℝ) : ℂ) n =
      (let G := truncArith (generalizedDivisor ((-(2 / 3) : ℝ) : ℂ)) V
       let ζ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
       ((455 / 243 : ℝ) : ℂ) • (ζ * G) - ((455 / 243 : ℝ) : ℂ) • (ζ ^ 3 * G ^ 4) +
         ((130 / 81 : ℝ) : ℂ) • (ζ ^ 5 * G ^ 7) - ((182 / 243 : ℝ) : ℂ) • (ζ ^ 7 * G ^ 10) +
         ((35 / 243 : ℝ) : ℂ) • (ζ ^ 9 * G ^ 13)) n := by
  have h := heathBrown_positive_identity (h := 1) (b := 3) (by omega) (by omega) hV hn
  rw [show (((1 : ℕ) / (3 : ℕ) : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
    show ((-((3 - 1 : ℕ) : ℝ) / (3 : ℕ) : ℝ) : ℂ) = ((-(2 / 3) : ℝ) : ℂ) by norm_num,
    sum_range_five_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := hbLambda_three_values
  rw [h]; congr 1; ext k
  simp only [h0, h1, h2, h3, h4, add_apply, arith_sub_apply, smul_apply, smul_eq_mul,
    mul_zero, zero_add, mul_one, pow_one]
  norm_num; ring

end Papers.arxiv_2608_07198
