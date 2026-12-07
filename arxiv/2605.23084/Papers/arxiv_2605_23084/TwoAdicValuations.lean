module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Eric F. Bravo, Florian Luca,
   "Cullen and Woodall numbers in Padovan and Perrin sequences", arXiv:2605.23084v1,
   https://arxiv.org/abs/2605.23084v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.RingTheory.Multiplicity
public import Papers.arxiv_2605_23084.Sequences

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2-Adic Valuations and Dyadic Shift Congruences (`arXiv:2605.23084v1`)

Complete self-contained proofs under standard Lean axioms of the 2-adic valuation formulas and
dyadic shift congruences for the bilateral Padovan and Perrin sequences used in Herbert Batte,
Eric F. Bravo, and Florian Luca, *Cullen and Woodall numbers in Padovan and Perrin sequences*
(`arXiv:2605.23084v1`, 2026-05-21).

## Main declarations

- `Papers.arxiv_2605_23084.padovanMatrix_pow_three`,
  `Papers.arxiv_2605_23084.padovanMatrix_pow_seven`,
  `Papers.arxiv_2605_23084.padovanMatrix_pow_fourteen`,
  `Papers.arxiv_2605_23084.padovanMatrix_pow_twenty_eight`,
  `Papers.arxiv_2605_23084.padovanMatrix_pow_fifty_six`,
  `Papers.arxiv_2605_23084.padovanMatrix_pow_one_hundred_twelve`: companion matrix dyadic power
  identities.
- `Papers.arxiv_2605_23084.recSeq_shift_14_dvd`,
  `Papers.arxiv_2605_23084.recSeq_shift_28_dvd`,
  `Papers.arxiv_2605_23084.recSeq_shift_112_dvd`: bilateral dyadic shift divisibility laws for
  any recurrence triple.
- `Papers.arxiv_2605_23084.padovan_shift_mod_pow_two`,
  `Papers.arxiv_2605_23084.perrin_shift_mod_pow_two`: dyadic shift congruences modulo
  $2^{t+2}$.
- `Papers.arxiv_2605_23084.padicValNat_padovan`,
  `Papers.arxiv_2605_23084.padicValNat_perrin`,
  `Papers.arxiv_2605_23084.emultiplicity_two_perrin`,
  `Papers.arxiv_2605_23084.even_padovan_iff`,
  `Papers.arxiv_2605_23084.even_perrin_iff`: exact 2-adic valuations and parity
  characterizations of Padovan and Perrin numbers.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (§2.1, Lemmas 2.6–2.9, and §2.2, Equation (2.2)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

/-! ### Commutative Dyadic Power Expansion -/

private theorem one_add_two_pow_mul_pow_two_pow {R : Type*} [CommRing R] (b : R) {a : ℕ}
    (ha : 1 ≤ a) (t : ℕ) :
    ∃ c : R, (1 + (2 : R) ^ a * b) ^ (2 ^ t) =
      1 + (2 : R) ^ (t + a) * b + (2 : R) ^ (t + 2 * a - 1) * c := by
  obtain ⟨a₀, rfl⟩ : ∃ a₀, a = a₀ + 1 := ⟨a - 1, by omega⟩
  induction t with
  | zero =>
    exact ⟨0, by simp⟩
  | succ t ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨c + (2 : R) ^ t * b ^ 2 + 2 * (2 : R) ^ t * (2 : R) ^ a₀ * b * c +
      (2 : R) ^ t * ((2 : R) ^ a₀) ^ 2 * c ^ 2, ?_⟩
    have hpow : (1 + (2 : R) ^ (a₀ + 1) * b) ^ (2 ^ (t + 1)) =
        ((1 + (2 : R) ^ (a₀ + 1) * b) ^ (2 ^ t)) ^ 2 := by
      rw [pow_succ 2 t, pow_mul]
    have he1 : t + 2 * (a₀ + 1) - 1 = t + a₀ + a₀ + 1 := by omega
    have he2 : t + 1 + 2 * (a₀ + 1) - 1 = t + a₀ + a₀ + 2 := by omega
    have he3 : t + (a₀ + 1) = t + a₀ + 1 := by omega
    have he4 : t + 1 + (a₀ + 1) = t + a₀ + 2 := by omega
    rw [hpow, hc, he1, he2, he3, he4]
    simp only [pow_add, pow_one, sq]
    ring

private theorem one_add_two_pow_mul_pow {R : Type*} [CommRing R] (b : R) {a : ℕ}
    (ha : 1 ≤ a) (t k : ℕ) :
    ∃ c : R, (1 + (2 : R) ^ a * b) ^ (2 ^ t * k) =
      1 + (2 : R) ^ (t + a) * (k : R) * b + (2 : R) ^ (t + 2 * a - 1) * c := by
  obtain ⟨a₀, rfl⟩ : ∃ a₀, a = a₀ + 1 := ⟨a - 1, by omega⟩
  induction k with
  | zero =>
    exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨d, hd⟩
    rcases one_add_two_pow_mul_pow_two_pow b ha t with ⟨c, hc⟩
    refine ⟨c + d + 2 * (2 : R) ^ t * (k : R) * b ^ 2 +
      2 * (2 : R) ^ t * (2 : R) ^ a₀ * (k : R) * b * c +
      2 * (2 : R) ^ t * (2 : R) ^ a₀ * b * d +
      2 * (2 : R) ^ t * ((2 : R) ^ a₀) ^ 2 * d * c, ?_⟩
    have hmul : 2 ^ t * (k + 1) = 2 ^ t * k + 2 ^ t := by ring
    have he1 : t + 2 * (a₀ + 1) - 1 = t + a₀ + a₀ + 1 := by omega
    have he2 : t + (a₀ + 1) = t + a₀ + 1 := by omega
    rw [hmul, pow_add, hd, hc, he1, he2, Nat.cast_add, Nat.cast_one]
    simp only [pow_add, pow_one, sq]
    ring

/-! ### Companion Matrix Dyadic Power Identities -/

/-- Characteristic matrix identity $M_{\mathrm{pad}}^3 = M_{\mathrm{pad}} + I$. -/
theorem padovanMatrix_pow_three : padovanMatrix ^ 3 = padovanMatrix + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Seventh power identity $M_{\mathrm{pad}}^7 = I + 2(M_{\mathrm{pad}}^2 + M_{\mathrm{pad}})$. -/
theorem padovanMatrix_pow_seven :
    padovanMatrix ^ 7 = 1 + 2 • (padovanMatrix ^ 2 + padovanMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def padovanQuad (x y z : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  x • padovanMatrix ^ 2 + y • padovanMatrix + z • 1

private def evalPadovan : Polynomial ℤ →+* Matrix (Fin 3) (Fin 3) ℤ :=
  Polynomial.eval₂RingHom' (Int.castRingHom (Matrix (Fin 3) (Fin 3) ℤ)) padovanMatrix
    (fun a ↦ (Int.commute_cast padovanMatrix a).symm)

private theorem evalPadovan_X : evalPadovan Polynomial.X = padovanMatrix := by
  simp [evalPadovan]

private theorem evalPadovan_quad (x y z : ℤ) :
    evalPadovan ((x : Polynomial ℤ) * Polynomial.X ^ 2 +
      (y : Polynomial ℤ) * Polynomial.X + (z : Polynomial ℤ)) = padovanQuad x y z := by
  simp only [map_add, map_mul, map_pow, map_intCast, evalPadovan_X, padovanQuad,
    zsmul_eq_mul, mul_one]

private theorem evalPadovan_charPoly :
    evalPadovan (Polynomial.X ^ 3 - Polynomial.X - 1) = 0 := by
  simp only [map_sub, map_pow, map_one, evalPadovan_X, padovanMatrix_pow_three]
  abel

private theorem one_add_two_mul_smul_padovanQuad_sq (d x y z : ℤ) :
    (1 + (2 * d) • padovanQuad x y z) ^ 2 =
      1 + (4 * d) • padovanQuad
        (x + d * (x ^ 2 + y ^ 2 + 2 * x * z))
        (y + d * (x ^ 2 + 2 * x * y + 2 * y * z))
        (z + d * (2 * x * y + z ^ 2)) := by
  set X : Polynomial ℤ := Polynomial.X
  set q1 : Polynomial ℤ :=
    (x : Polynomial ℤ) * X ^ 2 + (y : Polynomial ℤ) * X + (z : Polynomial ℤ)
  set x' : ℤ := x + d * (x ^ 2 + y ^ 2 + 2 * x * z)
  set y' : ℤ := y + d * (x ^ 2 + 2 * x * y + 2 * y * z)
  set z' : ℤ := z + d * (2 * x * y + z ^ 2)
  set q2 : Polynomial ℤ :=
    (x' : Polynomial ℤ) * X ^ 2 + (y' : Polynomial ℤ) * X + (z' : Polynomial ℤ)
  have hpoly : (1 + ((2 * d : ℤ) : Polynomial ℤ) * q1) ^ 2 -
      (1 + ((4 * d : ℤ) : Polynomial ℤ) * q2) =
      4 * (d : Polynomial ℤ) ^ 2 * ((x : Polynomial ℤ) ^ 2 * X + 2 * x * y) *
        (X ^ 3 - X - 1) := by
    simp only [q1, q2, x', y', z']
    push_cast
    ring
  have heval := congrArg evalPadovan hpoly
  rw [map_sub, map_mul, evalPadovan_charPoly, mul_zero, sub_eq_zero] at heval
  have hq1 : evalPadovan q1 = padovanQuad x y z := evalPadovan_quad x y z
  have hq2 : evalPadovan q2 = padovanQuad x' y' z' := evalPadovan_quad x' y' z'
  simp only [map_pow, map_add, map_one, map_mul, map_intCast, hq1, hq2] at heval
  simpa only [← zsmul_eq_mul] using heval

/-- Fourteenth power identity
$M_{\mathrm{pad}}^{14} = I + 4(3 M_{\mathrm{pad}}^2 + 4 M_{\mathrm{pad}} + 2 I)$. -/
theorem padovanMatrix_pow_fourteen :
    padovanMatrix ^ 14 = 1 + 4 • (3 • padovanMatrix ^ 2 + 4 • padovanMatrix + 2 • 1) := by
  have h7 : padovanMatrix ^ 7 = 1 + (2 * 1 : ℤ) • padovanQuad 1 1 0 := by
    rw [padovanMatrix_pow_seven]
    simp [padovanQuad]
  have h14 : padovanMatrix ^ 14 = (padovanMatrix ^ 7) ^ 2 := by rw [← pow_mul]
  rw [h14, h7, one_add_two_mul_smul_padovanQuad_sq]
  norm_num [padovanQuad, ofNat_zsmul]

/-- Twenty-eighth power identity
$M_{\mathrm{pad}}^{28} = I + 8(77 M_{\mathrm{pad}}^2 + 102 M_{\mathrm{pad}} + 58 I)$. -/
theorem padovanMatrix_pow_twenty_eight :
    padovanMatrix ^ 28 =
      1 + 8 • (77 • padovanMatrix ^ 2 + 102 • padovanMatrix + 58 • 1) := by
  have h14 : padovanMatrix ^ 14 = 1 + (2 * 2 : ℤ) • padovanQuad 3 4 2 := by
    rw [padovanMatrix_pow_fourteen]
    norm_num [padovanQuad, ofNat_zsmul]
  have h28 : padovanMatrix ^ 28 = (padovanMatrix ^ 14) ^ 2 := by rw [← pow_mul]
  rw [h28, h14, one_add_two_mul_smul_padovanQuad_sq]
  norm_num [padovanQuad, ofNat_zsmul]

/-- Fifty-sixth power identity
$M_{\mathrm{pad}}^{56} = I + 16(101137 M_{\mathrm{pad}}^2 + 133978 M_{\mathrm{pad}} +
76346 I)$. -/
theorem padovanMatrix_pow_fifty_six :
    padovanMatrix ^ 56 =
      1 + 16 • (101137 • padovanMatrix ^ 2 + 133978 • padovanMatrix + 76346 • 1) := by
  have h28 : padovanMatrix ^ 28 = 1 + (2 * 4 : ℤ) • padovanQuad 77 102 58 := by
    rw [padovanMatrix_pow_twenty_eight]
    norm_num [padovanQuad, ofNat_zsmul]
  have h56 : padovanMatrix ^ 56 = (padovanMatrix ^ 28) ^ 2 := by rw [← pow_mul]
  rw [h56, h28, one_add_two_mul_smul_padovanQuad_sq]
  norm_num [padovanQuad, ofNat_zsmul]

/-- One-hundred-twelfth power identity for $M_{\mathrm{pad}}^{112}$. -/
theorem padovanMatrix_pow_one_hundred_twelve :
    padovanMatrix ^ 112 =
      1 + 32 • (348972965593 • padovanMatrix ^ 2 + 462290754114 • padovanMatrix +
        263431897850 • 1) := by
  have h56 : padovanMatrix ^ 56 = 1 + (2 * 8 : ℤ) • padovanQuad 101137 133978 76346 := by
    rw [padovanMatrix_pow_fifty_six]
    norm_num [padovanQuad, ofNat_zsmul]
  have h112 : padovanMatrix ^ 112 = (padovanMatrix ^ 56) ^ 2 := by rw [← pow_mul]
  rw [h112, h56, one_add_two_mul_smul_padovanQuad_sq]
  norm_num [padovanQuad, ofNat_zsmul]

/-! ### Bilateral Shift Divisibility Laws -/

private theorem zsmul_mulVec_zero (s : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    (s • M).mulVec v 0 = s * M.mulVec v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem intCast_mul_mulVec_zero (s : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    ((s : Matrix (Fin 3) (Fin 3) ℤ) * M).mulVec v 0 = s * M.mulVec v 0 := by
  rw [← zsmul_eq_mul, zsmul_mulVec_zero]

private theorem padovanQuad_mulVec_shift_zero (x y z : ℤ) (init : ℤ × ℤ × ℤ) (j : ℤ) :
    (padovanQuad x y z).mulVec ![recSeq init j, recSeq init (j + 1), recSeq init (j + 2)] 0 =
      x * recSeq init (j + 2) + y * recSeq init (j + 1) + z * recSeq init j := by
  have h1 := congrFun (padovanMatrix_pow_mulVec_shift init j 1) 0
  have h2 := congrFun (padovanMatrix_pow_mulVec_shift init j 2) 0
  simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, Matrix.cons_val_zero] at h1 h2
  simp only [padovanQuad, Matrix.add_mulVec, Pi.add_apply, zsmul_mulVec_zero,
    Matrix.one_mulVec, Matrix.cons_val_zero]
  rw [h2, h1]

private theorem recSeq_shift_dvd_of_matrix_pow {m a : ℕ} {x y z : ℤ} (ha : 1 ≤ a)
    (hm : padovanMatrix ^ m = 1 + (2 ^ a : ℕ) • padovanQuad x y z)
    (init : ℤ × ℤ × ℤ) (j : ℤ) (t k : ℕ) :
    (2 : ℤ) ^ (t + 2 * a - 1) ∣
      (recSeq init (j + (m : ℤ) * (2 : ℤ) ^ t * k) - recSeq init j -
        (2 : ℤ) ^ (t + a) * k *
          (x * recSeq init (j + 2) + y * recSeq init (j + 1) + z * recSeq init j)) := by
  let p : Polynomial ℤ :=
    (x : Polynomial ℤ) * Polynomial.X ^ 2 + (y : Polynomial ℤ) * Polynomial.X +
      (z : Polynomial ℤ)
  have hφp : evalPadovan p = padovanQuad x y z := evalPadovan_quad x y z
  have hm' : padovanMatrix ^ m = 1 + (2 : Matrix (Fin 3) (Fin 3) ℤ) ^ a * evalPadovan p := by
    rw [hm, hφp, ← natCast_zsmul, zsmul_eq_mul]
    push_cast
    rfl
  rcases one_add_two_pow_mul_pow p ha t k with ⟨c, hc⟩
  have hmat := congrArg evalPadovan hc
  simp only [map_pow, map_add, map_one, map_mul, map_ofNat, map_natCast] at hmat
  rw [← hm', ← pow_mul] at hmat
  set v : Fin 3 → ℤ := ![recSeq init j, recSeq init (j + 1), recSeq init (j + 2)]
  have hvec := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M.mulVec v 0) hmat
  have hlhs : (padovanMatrix ^ (m * (2 ^ t * k))).mulVec v 0 =
      recSeq init (j + (m : ℤ) * (2 : ℤ) ^ t * k) := by
    have hsh := congrFun (padovanMatrix_pow_mulVec_shift init j (m * (2 ^ t * k))) 0
    simp only [Matrix.cons_val_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hsh
    simpa [v, mul_assoc] using hsh
  rw [hlhs, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.add_apply] at hvec
  have ht1 : ((2 : Matrix (Fin 3) (Fin 3) ℤ) ^ (t + a) *
      (k : Matrix (Fin 3) (Fin 3) ℤ) * evalPadovan p).mulVec v 0 =
      (2 : ℤ) ^ (t + a) * k *
        (x * recSeq init (j + 2) + y * recSeq init (j + 1) + z * recSeq init j) := by
    have hcast : (2 : Matrix (Fin 3) (Fin 3) ℤ) ^ (t + a) * (k : Matrix (Fin 3) (Fin 3) ℤ) =
        (((2 : ℤ) ^ (t + a) * k : ℤ) : Matrix (Fin 3) (Fin 3) ℤ) := by push_cast; rfl
    rw [hcast, intCast_mul_mulVec_zero, hφp, padovanQuad_mulVec_shift_zero]
  have ht2 : ((2 : Matrix (Fin 3) (Fin 3) ℤ) ^ (t + 2 * a - 1) * evalPadovan c).mulVec v 0 =
      (2 : ℤ) ^ (t + 2 * a - 1) * (evalPadovan c).mulVec v 0 := by
    have hcast : (2 : Matrix (Fin 3) (Fin 3) ℤ) ^ (t + 2 * a - 1) =
        (((2 : ℤ) ^ (t + 2 * a - 1) : ℤ) : Matrix (Fin 3) (Fin 3) ℤ) := by push_cast; rfl
    rw [hcast, intCast_mul_mulVec_zero]
  have hv0 : v 0 = recSeq init j := rfl
  rw [hv0, ht1, ht2] at hvec
  exact ⟨(evalPadovan c).mulVec v 0, by linarith⟩

/-- Bilateral shift divisibility modulo $2^{t+3}$ for step $14 \cdot 2^t k$. -/
theorem recSeq_shift_14_dvd (init : ℤ × ℤ × ℤ) (j : ℤ) (t k : ℕ) :
    (2 : ℤ) ^ (t + 3) ∣
      (recSeq init (j + 14 * (2 : ℤ) ^ t * k) - recSeq init j -
        (2 : ℤ) ^ (t + 2) * k *
          (3 * recSeq init (j + 2) + 4 * recSeq init (j + 1) + 2 * recSeq init j)) := by
  have hm : padovanMatrix ^ 14 = 1 + (2 ^ 2 : ℕ) • padovanQuad 3 4 2 := by
    rw [padovanMatrix_pow_fourteen]
    norm_num [padovanQuad, ofNat_zsmul]
  simpa using recSeq_shift_dvd_of_matrix_pow (a := 2) (by decide) hm init j t k

/-- Bilateral shift divisibility modulo $2^{t+5}$ for step $28 \cdot 2^t k$. -/
theorem recSeq_shift_28_dvd (init : ℤ × ℤ × ℤ) (j : ℤ) (t k : ℕ) :
    (2 : ℤ) ^ (t + 5) ∣
      (recSeq init (j + 28 * (2 : ℤ) ^ t * k) - recSeq init j -
        (2 : ℤ) ^ (t + 3) * k *
          (77 * recSeq init (j + 2) + 102 * recSeq init (j + 1) + 58 * recSeq init j)) := by
  have hm : padovanMatrix ^ 28 = 1 + (2 ^ 3 : ℕ) • padovanQuad 77 102 58 := by
    rw [padovanMatrix_pow_twenty_eight]
    norm_num [padovanQuad, ofNat_zsmul]
  simpa using recSeq_shift_dvd_of_matrix_pow (a := 3) (by decide) hm init j t k

/-- Bilateral shift divisibility modulo $2^{t+9}$ for step $112 \cdot 2^t k$. -/
theorem recSeq_shift_112_dvd (init : ℤ × ℤ × ℤ) (j : ℤ) (t k : ℕ) :
    (2 : ℤ) ^ (t + 9) ∣
      (recSeq init (j + 112 * (2 : ℤ) ^ t * k) - recSeq init j -
        (2 : ℤ) ^ (t + 5) * k *
          (348972965593 * recSeq init (j + 2) + 462290754114 * recSeq init (j + 1) +
            263431897850 * recSeq init j)) := by
  have hm : padovanMatrix ^ 112 =
      1 + (2 ^ 5 : ℕ) • padovanQuad 348972965593 462290754114 263431897850 := by
    rw [padovanMatrix_pow_one_hundred_twelve]
    norm_num [padovanQuad, ofNat_zsmul]
  simpa using recSeq_shift_dvd_of_matrix_pow (a := 5) (by decide) hm init j t k

/-! ### Modular Periodicity Modulo Small Powers of 2 -/

private theorem recSeq_periodic_of_matrix_pow {m : ℕ} {M : ℤ} {x y z : ℤ}
    (hm : padovanMatrix ^ m = 1 + M • padovanQuad x y z)
    (init : ℤ × ℤ × ℤ) (j : ℤ) :
    recSeq init (j + m) ≡ recSeq init j [ZMOD M] := by
  have hsh := congrFun (padovanMatrix_pow_mulVec_shift init j m) 0
  rw [hm, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, zsmul_mulVec_zero] at hsh
  simp only [Matrix.cons_val_zero] at hsh
  rw [Int.modEq_iff_dvd]
  exact ⟨-(padovanQuad x y z).mulVec
    ![recSeq init j, recSeq init (j + 1), recSeq init (j + 2)] 0, by linarith⟩

/-- Periodicity of `padovan` modulo $2$ with period $7$. -/
theorem padovan_mod_two_periodic (j : ℤ) : padovan (j + 7) ≡ padovan j [ZMOD 2] := by
  have hm : padovanMatrix ^ 7 = 1 + (2 : ℤ) • padovanQuad 1 1 0 := by
    rw [padovanMatrix_pow_seven]
    simp [padovanQuad]
  exact recSeq_periodic_of_matrix_pow hm (1, 1, 1) j

/-- Periodicity of `perrin` modulo $2$ with period $7$. -/
theorem perrin_mod_two_periodic (j : ℤ) : perrin (j + 7) ≡ perrin j [ZMOD 2] := by
  have hm : padovanMatrix ^ 7 = 1 + (2 : ℤ) • padovanQuad 1 1 0 := by
    rw [padovanMatrix_pow_seven]
    simp [padovanQuad]
  exact recSeq_periodic_of_matrix_pow hm (3, 0, 2) j

/-- Periodicity of `padovan` modulo $4$ with period $14$. -/
theorem padovan_mod_four_periodic (j : ℤ) : padovan (j + 14) ≡ padovan j [ZMOD 4] := by
  have hm : padovanMatrix ^ 14 = 1 + (4 : ℤ) • padovanQuad 3 4 2 := by
    rw [padovanMatrix_pow_fourteen]
    norm_num [padovanQuad, ofNat_zsmul]
  exact recSeq_periodic_of_matrix_pow hm (1, 1, 1) j

/-- Periodicity of `perrin` modulo $4$ with period $14$. -/
theorem perrin_mod_four_periodic (j : ℤ) : perrin (j + 14) ≡ perrin j [ZMOD 4] := by
  have hm : padovanMatrix ^ 14 = 1 + (4 : ℤ) • padovanQuad 3 4 2 := by
    rw [padovanMatrix_pow_fourteen]
    norm_num [padovanQuad, ofNat_zsmul]
  exact recSeq_periodic_of_matrix_pow hm (3, 0, 2) j

/-- Periodicity of `padovan` modulo $8$ with period $28$. -/
theorem padovan_mod_eight_periodic (j : ℤ) : padovan (j + 28) ≡ padovan j [ZMOD 8] := by
  have hm : padovanMatrix ^ 28 = 1 + (8 : ℤ) • padovanQuad 77 102 58 := by
    rw [padovanMatrix_pow_twenty_eight]
    norm_num [padovanQuad, ofNat_zsmul]
  exact recSeq_periodic_of_matrix_pow hm (1, 1, 1) j

/-- Periodicity of `perrin` modulo $8$ with period $28$. -/
theorem perrin_mod_eight_periodic (j : ℤ) : perrin (j + 28) ≡ perrin j [ZMOD 8] := by
  have hm : padovanMatrix ^ 28 = 1 + (8 : ℤ) • padovanQuad 77 102 58 := by
    rw [padovanMatrix_pow_twenty_eight]
    norm_num [padovanQuad, ofNat_zsmul]
  exact recSeq_periodic_of_matrix_pow hm (3, 0, 2) j

/-- Periodicity of `padovan` modulo $16$ with period $56$. -/
theorem padovan_mod_sixteen_periodic (j : ℤ) : padovan (j + 56) ≡ padovan j [ZMOD 16] := by
  have hm : padovanMatrix ^ 56 = 1 + (16 : ℤ) • padovanQuad 101137 133978 76346 := by
    rw [padovanMatrix_pow_fifty_six]
    norm_num [padovanQuad, ofNat_zsmul]
  exact recSeq_periodic_of_matrix_pow hm (1, 1, 1) j

/-- Periodicity of `perrin` modulo $16$ with period $56$. -/
theorem perrin_mod_sixteen_periodic (j : ℤ) : perrin (j + 56) ≡ perrin j [ZMOD 16] := by
  have hm : padovanMatrix ^ 56 = 1 + (16 : ℤ) • padovanQuad 101137 133978 76346 := by
    rw [padovanMatrix_pow_fifty_six]
    norm_num [padovanQuad, ofNat_zsmul]
  exact recSeq_periodic_of_matrix_pow hm (3, 0, 2) j

private theorem periodic_modEq_emod {f : ℤ → ℤ} {p M : ℤ}
    (hp : p = 7 ∨ p = 14 ∨ p = 28)
    (hper : ∀ j : ℤ, f (j + p) ≡ f j [ZMOD M]) (j : ℤ) :
    f j ≡ f (j % p) [ZMOD M] := by
  have hnat : ∀ (r : ℤ) (q : ℕ), f (r + p * q) ≡ f r [ZMOD M] := by
    intro r q
    induction q with
    | zero => simp [Int.ModEq.refl]
    | succ q ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      exact (hper (r + p * q)).trans ih
  have hint : ∀ (r q : ℤ), f (r + p * q) ≡ f r [ZMOD M] := by
    intro r q
    rcases le_or_gt 0 q with hq | hq
    · lift q to ℕ using hq
      exact hnat r q
    · lift (-q) to ℕ using (by omega) with m hm
      have hqm : q = -(m : ℤ) := by omega
      rw [hqm]
      have hback := hnat (r + p * -(m : ℤ)) m
      rw [show r + p * -(m : ℤ) + p * (m : ℤ) = r by ring] at hback
      exact hback.symm
  have hdiv : j % p + p * (j / p) = j := by
    rcases hp with rfl | rfl | rfl <;> omega
  simpa [hdiv] using hint (j % p) (j / p)

/-! ### Dyadic Shift Congruences Modulo $2^{t+2}$ -/

private theorem recSeq_shift_mod_pow_two_aux (init : ℤ × ℤ × ℤ) (P : ℤ → Prop) [DecidablePred P]
    (hmod7 : ∀ r : ℤ, P (r % 7) ↔ P r)
    (hper2 : ∀ r : ℤ, recSeq init (r + 7) ≡ recSeq init r [ZMOD 2])
    (hrem2 : ∀ r : ℤ, 0 ≤ r → r < 7 →
      recSeq init (r + 2) ≡ (if P r then 0 else 1) [ZMOD 2])
    (j : ℤ) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    recSeq init (7 * (2 : ℤ) ^ t * k + j) ≡
      (if P j then recSeq init j
       else recSeq init j + (k : ℤ) * (2 : ℤ) ^ (t + 1)) [ZMOD (2 : ℤ) ^ (t + 2)] := by
  have hstep : ∀ r : ℤ, recSeq init (7 * (2 : ℤ) ^ t + r) ≡
      (if P r then recSeq init r
       else recSeq init r + (2 : ℤ) ^ (t + 1)) [ZMOD (2 : ℤ) ^ (t + 2)] := by
    intro r
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hdvd := recSeq_shift_14_dvd init r u 1
    have hidx : r + 14 * (2 : ℤ) ^ u * (1 : ℕ) = 7 * (2 : ℤ) ^ (u + 1) + r := by
      push_cast; ring
    rw [hidx] at hdvd
    simp only [Nat.cast_one, mul_one] at hdvd
    have hmod1 : recSeq init (7 * (2 : ℤ) ^ (u + 1) + r) ≡
        recSeq init r + (2 : ℤ) ^ (u + 2) *
          (3 * recSeq init (r + 2) + 4 * recSeq init (r + 1) + 2 * recSeq init r)
          [ZMOD (2 : ℤ) ^ (u + 3)] := by
      rw [Int.modEq_iff_dvd]
      rcases hdvd with ⟨q, hq⟩
      exact ⟨-q, by linarith⟩
    have hlin : 3 * recSeq init (r + 2) + 4 * recSeq init (r + 1) + 2 * recSeq init r ≡
        recSeq init (r + 2) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(recSeq init (r + 2) + 2 * recSeq init (r + 1) + recSeq init r), by ring⟩
    have hper : recSeq init (r + 2) ≡ recSeq init (r % 7 + 2) [ZMOD 2] := by
      have h1 := periodic_modEq_emod (Or.inl rfl) hper2 (r + 2)
      have h2 := periodic_modEq_emod (Or.inl rfl) hper2 (r % 7 + 2)
      have heq : (r + 2) % 7 = (r % 7 + 2) % 7 := by omega
      rw [heq] at h1
      exact h1.trans h2.symm
    have hval : (3 * recSeq init (r + 2) + 4 * recSeq init (r + 1) + 2 * recSeq init r) ≡
        (if P r then 0 else 1) [ZMOD 2] := by
      have hr0 : 0 ≤ r % 7 := by omega
      have hr7 : r % 7 < 7 := by omega
      have hbase := hrem2 (r % 7) hr0 hr7
      have hpiff : P (r % 7) ↔ P r := hmod7 r
      simpa [hpiff] using (hlin.trans hper).trans hbase
    rw [Int.modEq_iff_dvd] at hval
    rcases hval with ⟨q, hq⟩
    have hmod2 : recSeq init r + (2 : ℤ) ^ (u + 2) *
        (3 * recSeq init (r + 2) + 4 * recSeq init (r + 1) + 2 * recSeq init r) ≡
        (if P r then recSeq init r
         else recSeq init r + (2 : ℤ) ^ (u + 2)) [ZMOD (2 : ℤ) ^ (u + 3)] := by
      rw [Int.modEq_iff_dvd]
      split_ifs at hq ⊢
      · refine ⟨q, ?_⟩
        calc recSeq init r - (recSeq init r + (2 : ℤ) ^ (u + 2) *
              (3 * recSeq init (r + 2) + 4 * recSeq init (r + 1) + 2 * recSeq init r))
            = (2 : ℤ) ^ (u + 2) *
              (0 - (3 * recSeq init (r + 2) + 4 * recSeq init (r + 1) + 2 * recSeq init r)) := by
                ring
          _ = (2 : ℤ) ^ (u + 2) * (2 * q) := by rw [hq]
          _ = (2 : ℤ) ^ (u + 3) * q := by ring
      · refine ⟨q, ?_⟩
        calc recSeq init r + (2 : ℤ) ^ (u + 2) - (recSeq init r + (2 : ℤ) ^ (u + 2) *
              (3 * recSeq init (r + 2) + 4 * recSeq init (r + 1) + 2 * recSeq init r))
            = (2 : ℤ) ^ (u + 2) *
              (1 - (3 * recSeq init (r + 2) + 4 * recSeq init (r + 1) + 2 * recSeq init r)) := by
                ring
          _ = (2 : ℤ) ^ (u + 2) * (2 * q) := by rw [hq]
          _ = (2 : ℤ) ^ (u + 3) * q := by ring
    exact hmod1.trans hmod2
  induction k, hk using Nat.le_induction with
  | base => simpa using hstep j
  | succ m _ ih =>
    have hsplit : 7 * (2 : ℤ) ^ t * ((m + 1 : ℕ) : ℤ) + j =
        7 * (2 : ℤ) ^ t + (7 * (2 : ℤ) ^ t * m + j) := by push_cast; ring
    have hp_shift : P (7 * (2 : ℤ) ^ t * m + j) ↔ P j := by
      have hm1 := (hmod7 (7 * (2 : ℤ) ^ t * m + j)).symm
      have hm2 := hmod7 j
      have heq : (7 * (2 : ℤ) ^ t * m + j) % 7 = j % 7 := by
        rw [show 7 * (2 : ℤ) ^ t * m + j = j + 7 * ((2 : ℤ) ^ t * m) by ring]
        exact Int.add_mul_emod_self_left j 7 ((2 : ℤ) ^ t * m)
      rw [heq] at hm1
      exact hm1.trans hm2
    rw [hsplit]
    have hs := hstep (7 * (2 : ℤ) ^ t * m + j)
    simp only [hp_shift] at hs
    split_ifs at hs ih ⊢
    · exact hs.trans ih
    · refine hs.trans ?_
      have hadd := ih.add_right ((2 : ℤ) ^ (t + 1))
      convert hadd using 1
      push_cast
      ring

/-- Dyadic shift congruence for `padovan` modulo $2^{t+2}$. -/
theorem padovan_shift_mod_pow_two (j : ℤ) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    padovan (7 * (2 : ℤ) ^ t * k + j) ≡
      (if j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 4 then padovan j
       else padovan j + (k : ℤ) * (2 : ℤ) ^ (t + 1)) [ZMOD (2 : ℤ) ^ (t + 2)] := by
  refine recSeq_shift_mod_pow_two_aux (1, 1, 1)
    (fun r ↦ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4)
    (fun r ↦ by omega) padovan_mod_two_periodic (fun r hr0 hr7 ↦ ?_) j hk ht
  have hrem : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hrem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Dyadic shift congruence for `perrin` modulo $2^{t+2}$. -/
theorem perrin_shift_mod_pow_two (j : ℤ) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    perrin (7 * (2 : ℤ) ^ t * k + j) ≡
      (if j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 6 then perrin j
       else perrin j + (k : ℤ) * (2 : ℤ) ^ (t + 1)) [ZMOD (2 : ℤ) ^ (t + 2)] := by
  refine recSeq_shift_mod_pow_two_aux (3, 0, 2)
    (fun r ↦ r % 7 = 0 ∨ r % 7 = 2 ∨ r % 7 = 6)
    (fun r ↦ by omega) perrin_mod_two_periodic (fun r hr0 hr7 ↦ ?_) j hk ht
  have hrem : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hrem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Exact 2-Adic Valuations of Padovan and Perrin Numbers -/

private theorem padicValNat_two_of_dvd_not_dvd {n e : ℕ} (hdvd : 2 ^ e ∣ n)
    (hndvd : ¬ 2 ^ (e + 1) ∣ n) : padicValNat 2 n = e := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd hdvd hndvd

private theorem padicValNat_two_natAbs_of_modEq {m k : ℤ} {e : ℕ} (hk : Odd k)
    (h : m ≡ k * (2 : ℤ) ^ e [ZMOD (2 : ℤ) ^ (e + 1)]) :
    padicValNat 2 m.natAbs = e := by
  rw [Int.modEq_iff_dvd] at h
  rcases h with ⟨q, hq⟩
  have hm : m = (2 : ℤ) ^ e * (k - 2 * q) := by
    calc m = k * (2 : ℤ) ^ e - (k * (2 : ℤ) ^ e - m) := by ring
      _ = k * (2 : ℤ) ^ e - (2 : ℤ) ^ (e + 1) * q := by rw [hq]
      _ = (2 : ℤ) ^ e * (k - 2 * q) := by ring
  have hdvd_int : ((2 ^ e : ℕ) : ℤ) ∣ m := ⟨k - 2 * q, by simpa using hm⟩
  have hdvd : 2 ^ e ∣ m.natAbs := Int.ofNat_dvd_left.mp hdvd_int
  have hndvd : ¬ 2 ^ (e + 1) ∣ m.natAbs := by
    intro h2
    have h2_int : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ m := Int.ofNat_dvd_left.mpr h2
    rcases h2_int with ⟨r, hr⟩
    have hpe : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero e (by decide)
    have heq : (2 : ℤ) ^ e * (k - 2 * q) = (2 : ℤ) ^ e * (2 * r) := by
      calc (2 : ℤ) ^ e * (k - 2 * q) = m := hm.symm
        _ = ((2 ^ (e + 1) : ℕ) : ℤ) * r := hr
        _ = (2 : ℤ) ^ e * (2 * r) := by push_cast; ring
    have hk_eq : k = 2 * (q + r) := by
      have hc := mul_left_cancel₀ hpe heq
      linarith
    rcases hk with ⟨s, hs⟩
    omega
  exact padicValNat_two_of_dvd_not_dvd hdvd hndvd

private theorem exists_eq_two_pow_mul_odd {m : ℕ} (hm : m ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ Odd k ∧ m = 2 ^ padicValNat 2 m * k := by
  refine ⟨m.divMaxPow 2, ?_, ?_, ?_⟩
  · have hmul := Nat.divMaxPow_mul_pow_padicValNat 2 m
    by_contra h0
    have hk0 : m.divMaxPow 2 = 0 := by omega
    rw [hk0, zero_mul] at hmul
    exact hm hmul.symm
  · have hndvd := Nat.not_dvd_divMaxPow (p := 2) (n := m) (by decide) hm
    rw [Nat.odd_iff]
    omega
  · rw [mul_comm]
    exact (Nat.divMaxPow_mul_pow_padicValNat 2 m).symm

private theorem padicValNat_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_mul (p := 2) ha hb

private theorem padicValNat_two_eq_zero_of_odd {a : ℕ} (ha : Odd a) :
    padicValNat 2 a = 0 := by
  apply padicValNat_two_of_dvd_not_dvd (one_dvd a)
  rw [pow_one]
  rcases ha with ⟨k, rfl⟩
  omega

private theorem padicValNat_two_seven_mul (m : ℕ) :
    padicValNat 2 (7 * m) = padicValNat 2 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Nat.padicValNat_def]
  · rw [padicValNat_two_mul (by decide) hm]
    have h7 : padicValNat 2 7 = 0 := padicValNat_two_of_dvd_not_dvd (by decide) (by decide)
    omega

private theorem padicValNat_two_twenty_eight_mul {m : ℕ} (hm : m ≠ 0) :
    padicValNat 2 (28 * m) = padicValNat 2 m + 2 := by
  rw [padicValNat_two_mul (by decide) hm]
  have h28 : padicValNat 2 28 = 2 := padicValNat_two_of_dvd_not_dvd (by decide) (by decide)
  omega

/-- Complete 2-adic valuation formula for Padovan numbers $P_n$ ($n \in \mathbb{N}$). -/
theorem padicValNat_padovan (n : ℕ) :
    padicValNat 2 (padovan n).natAbs =
      if n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 5 then 0
      else if n % 7 = 3 then padicValNat 2 (n + 4) + 1
      else if n % 7 = 4 then padicValNat 2 ((n + 3) * (n + 17)) + 1
      else padicValNat 2 ((n + 1) * (n + 8)) + 1 := by
  have hrem7 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hrem7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Or.inl h7)).elim]
    have hp := periodic_modEq_emod (Or.inl rfl) padovan_mod_two_periodic n
    have hm : (n : ℤ) % 7 = 0 := by omega
    rw [hm] at hp
    exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inl h7))).elim]
    have hp := periodic_modEq_emod (Or.inl rfl) padovan_mod_two_periodic n
    have hm : (n : ℤ) % 7 = 1 := by omega
    rw [hm] at hp
    exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inr (Or.inl h7)))).elim]
    have hp := periodic_modEq_emod (Or.inl rfl) padovan_mod_two_periodic n
    have hm : (n : ℤ) % 7 = 2 := by omega
    rw [hm] at hp
    exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
  · have hcond1 : ¬(n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 5) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h7).elim]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 4 = 7 * m := ⟨(n + 4) / 7, by omega⟩
    have hm0 : m ≠ 0 := by omega
    rw [hm, padicValNat_two_seven_mul]
    rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, hk1, hkodd, hmk⟩
    set t := padicValNat 2 m
    rcases eq_or_ne t 0 with ht0 | ht0
    · rw [ht0] at hmk ⊢
      rcases hkodd with ⟨s, rfl⟩
      have hn14 : (n : ℤ) % 14 = 3 := by omega
      have hp := periodic_modEq_emod (Or.inr (Or.inl rfl)) padovan_mod_four_periodic n
      rw [hn14] at hp
      exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
    · have ht1 : 1 ≤ t := by omega
      have hn_eq : (n : ℤ) = 7 * (2 : ℤ) ^ t * k + (-4) := by
        have h1 : (n : ℤ) + 4 = 7 * (m : ℤ) := by exact_mod_cast hm
        rw [hmk] at h1
        push_cast at h1
        linarith
      have hsh := padovan_shift_mod_pow_two (-4) hk1 ht1
      rw [← hn_eq] at hsh
      have hpad_m4 : padovan (-4) = 0 := by decide
      have hm4_7 : ¬((-4 : ℤ) % 7 = 1 ∨ (-4 : ℤ) % 7 = 2 ∨ (-4 : ℤ) % 7 = 4) := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ (hm4_7 h).elim, hpad_m4, zero_add] at hsh
      have hkodd_int : Odd (k : ℤ) := by exact_mod_cast hkodd
      exact padicValNat_two_natAbs_of_modEq hkodd_int hsh
  · have hcond1 : ¬(n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 5) := by omega
    have hcond2 : ¬(n % 7 = 3) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hcond2 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h h7).elim]
    have h28 : n % 14 = 4 ∨ n % 28 = 11 ∨ n % 28 = 25 := by omega
    rcases h28 with h14 | h11 | h25
    · have hodd : Odd ((n + 3) * (n + 17)) := by
        refine Odd.mul ?_ ?_
        · rw [Nat.odd_iff]; omega
        · rw [Nat.odd_iff]; omega
      rw [padicValNat_two_eq_zero_of_odd hodd]
      have hn14 : (n : ℤ) % 14 = 4 := by omega
      have hp := periodic_modEq_emod (Or.inr (Or.inl rfl)) padovan_mod_four_periodic n
      rw [hn14] at hp
      exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 17 = 28 * m := ⟨(n + 17) / 28, by omega⟩
      have hm0 : m ≠ 0 := by omega
      have hv3 : padicValNat 2 (n + 3) = 1 := by
        apply padicValNat_two_of_dvd_not_dvd <;> omega
      rw [padicValNat_two_mul (by omega) (by omega), hv3, hm,
        padicValNat_two_twenty_eight_mul hm0]
      rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, _, hkodd, hmk⟩
      set u := padicValNat 2 m
      have hrhs : 1 + (u + 2) + 1 = u + 4 := by omega
      rw [hrhs]
      have hdvd := recSeq_shift_28_dvd (1, 1, 1) (-17) u k
      have hn_eq : (-17 : ℤ) + 28 * (2 : ℤ) ^ u * k = n := by
        have h1 : (n : ℤ) + 17 = 28 * (m : ℤ) := by exact_mod_cast hm
        rw [hmk] at h1
        push_cast at h1
        linarith
      rw [hn_eq] at hdvd
      have hp17 : recSeq (1, 1, 1) (-17) = 0 := by decide
      have hlin17 : 77 * recSeq (1, 1, 1) (-17 + 2) + 102 * recSeq (1, 1, 1) (-17 + 1) +
          58 * recSeq (1, 1, 1) (-17) = 2 := by decide
      rw [hlin17, hp17, ← padovan_def] at hdvd
      rcases hdvd with ⟨q, hq⟩
      have hmod : padovan n ≡ (k : ℤ) * (2 : ℤ) ^ (u + 4) [ZMOD (2 : ℤ) ^ (u + 5)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-q, ?_⟩
        calc (k : ℤ) * (2 : ℤ) ^ (u + 4) - padovan n
            = -(padovan n - 0 - (2 : ℤ) ^ (u + 3) * k * 2) := by ring
          _ = -((2 : ℤ) ^ (u + 5) * q) := by rw [hq]
          _ = (2 : ℤ) ^ (u + 5) * (-q) := by ring
      have hkodd_int : Odd (k : ℤ) := by exact_mod_cast hkodd
      exact padicValNat_two_natAbs_of_modEq hkodd_int hmod
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 3 = 28 * m := ⟨(n + 3) / 28, by omega⟩
      have hm0 : m ≠ 0 := by omega
      have hv17 : padicValNat 2 (n + 17) = 1 := by
        apply padicValNat_two_of_dvd_not_dvd <;> omega
      rw [padicValNat_two_mul (by omega) (by omega), hv17, hm,
        padicValNat_two_twenty_eight_mul hm0]
      rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, _, hkodd, hmk⟩
      set u := padicValNat 2 m
      have hrhs : u + 2 + 1 + 1 = u + 4 := by omega
      rw [hrhs]
      have hdvd := recSeq_shift_28_dvd (1, 1, 1) (-3) u k
      have hn_eq : (-3 : ℤ) + 28 * (2 : ℤ) ^ u * k = n := by
        have h1 : (n : ℤ) + 3 = 28 * (m : ℤ) := by exact_mod_cast hm
        rw [hmk] at h1
        push_cast at h1
        linarith
      rw [hn_eq] at hdvd
      have hp3 : recSeq (1, 1, 1) (-3) = 0 := by decide
      have hlin3 : 77 * recSeq (1, 1, 1) (-3 + 2) + 102 * recSeq (1, 1, 1) (-3 + 1) +
          58 * recSeq (1, 1, 1) (-3) = 102 := by decide
      rw [hlin3, hp3, ← padovan_def] at hdvd
      rcases hdvd with ⟨q, hq⟩
      have hmod : padovan n ≡ (51 * (k : ℤ)) * (2 : ℤ) ^ (u + 4) [ZMOD (2 : ℤ) ^ (u + 5)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-q, ?_⟩
        calc (51 * (k : ℤ)) * (2 : ℤ) ^ (u + 4) - padovan n
            = -(padovan n - 0 - (2 : ℤ) ^ (u + 3) * k * 102) := by ring
          _ = -((2 : ℤ) ^ (u + 5) * q) := by rw [hq]
          _ = (2 : ℤ) ^ (u + 5) * (-q) := by ring
      have hkodd_int : Odd (51 * (k : ℤ)) := Odd.mul (by decide) (by exact_mod_cast hkodd)
      exact padicValNat_two_natAbs_of_modEq hkodd_int hmod
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inr (Or.inr h7)))).elim]
    have hp := periodic_modEq_emod (Or.inl rfl) padovan_mod_two_periodic n
    have hm : (n : ℤ) % 7 = 5 := by omega
    rw [hm] at hp
    exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
  · have hcond1 : ¬(n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 5) := by omega
    have hcond2 : ¬(n % 7 = 3) := by omega
    have hcond3 : ¬(n % 7 = 4) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hcond2 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hcond3 h).elim]
    have h14 : n % 14 = 6 ∨ n % 14 = 13 := by omega
    rcases h14 with h6 | h13
    · have hv1 : padicValNat 2 (n + 1) = 0 :=
        padicValNat_two_eq_zero_of_odd (Nat.odd_iff.mpr (by omega))
      obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 8 = 7 * m := ⟨(n + 8) / 7, by omega⟩
      have hm0 : m ≠ 0 := by omega
      rw [padicValNat_two_mul (by omega) (by omega), hv1, zero_add, hm, padicValNat_two_seven_mul]
      rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, hk1, hkodd, hmk⟩
      set t := padicValNat 2 m
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have htz : t = 0 := by omega
        rw [htz] at hmk
        rcases hkodd with ⟨s, rfl⟩
        omega
      have hn_eq : (n : ℤ) = 7 * (2 : ℤ) ^ t * k + (-8) := by
        have h1 : (n : ℤ) + 8 = 7 * (m : ℤ) := by exact_mod_cast hm
        rw [hmk] at h1
        push_cast at h1
        linarith
      have hsh := padovan_shift_mod_pow_two (-8) hk1 ht1
      rw [← hn_eq] at hsh
      have hpad_m8 : padovan (-8) = 0 := by decide
      have hm8_7 : ¬((-8 : ℤ) % 7 = 1 ∨ (-8 : ℤ) % 7 = 2 ∨ (-8 : ℤ) % 7 = 4) := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ (hm8_7 h).elim, hpad_m8, zero_add] at hsh
      have hkodd_int : Odd (k : ℤ) := by exact_mod_cast hkodd
      exact padicValNat_two_natAbs_of_modEq hkodd_int hsh
    · have hv8 : padicValNat 2 (n + 8) = 0 :=
        padicValNat_two_eq_zero_of_odd (Nat.odd_iff.mpr (by omega))
      obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 1 = 7 * m := ⟨(n + 1) / 7, by omega⟩
      have hm0 : m ≠ 0 := by omega
      rw [padicValNat_two_mul (by omega) (by omega), hv8, add_zero, hm, padicValNat_two_seven_mul]
      rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, hk1, hkodd, hmk⟩
      set t := padicValNat 2 m
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have htz : t = 0 := by omega
        rw [htz] at hmk
        rcases hkodd with ⟨s, rfl⟩
        omega
      have hn_eq : (n : ℤ) = 7 * (2 : ℤ) ^ t * k + (-1) := by
        have h1 : (n : ℤ) + 1 = 7 * (m : ℤ) := by exact_mod_cast hm
        rw [hmk] at h1
        push_cast at h1
        linarith
      have hsh := padovan_shift_mod_pow_two (-1) hk1 ht1
      rw [← hn_eq] at hsh
      have hpad_m1 : padovan (-1) = 0 := by decide
      have hm1_7 : ¬((-1 : ℤ) % 7 = 1 ∨ (-1 : ℤ) % 7 = 2 ∨ (-1 : ℤ) % 7 = 4) := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ (hm1_7 h).elim, hpad_m1, zero_add] at hsh
      have hkodd_int : Odd (k : ℤ) := by exact_mod_cast hkodd
      exact padicValNat_two_natAbs_of_modEq hkodd_int hsh

/-- Complete 2-adic valuation formula for Perrin numbers $R_n$ ($n \in \mathbb{N}$, $n \ne 1$). -/
theorem padicValNat_perrin {n : ℕ} (hn : n ≠ 1) :
    padicValNat 2 (perrin n).natAbs =
      if n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 then 0
      else if n % 14 = 2 ∨ n % 14 = 4 ∨ n % 14 = 11 then 1
      else if n % 14 = 9 then 2
      else padicValNat 2 (n - 1) + 1 := by
  by_cases hodd7 : n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hodd7).elim]
    have hp := periodic_modEq_emod (Or.inl rfl) perrin_mod_two_periodic n
    rcases hodd7 with h | h | h | h
    · rw [show (n : ℤ) % 7 = 0 by omega] at hp
      exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
    · rw [show (n : ℤ) % 7 = 3 by omega] at hp
      exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
    · rw [show (n : ℤ) % 7 = 5 by omega] at hp
      exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
    · rw [show (n : ℤ) % 7 = 6 by omega] at hp
      exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
  · rw [ite_eq_right_iff.mpr fun h ↦ (hodd7 h).elim]
    by_cases h14 : n % 14 = 2 ∨ n % 14 = 4 ∨ n % 14 = 11
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h14).elim]
      have hp := periodic_modEq_emod (Or.inr (Or.inl rfl)) perrin_mod_four_periodic n
      rcases h14 with h | h | h
      · rw [show (n : ℤ) % 14 = 2 by omega] at hp
        exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
      · rw [show (n : ℤ) % 14 = 4 by omega] at hp
        exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
      · rw [show (n : ℤ) % 14 = 11 by omega] at hp
        exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
    · rw [ite_eq_right_iff.mpr fun h ↦ (h14 h).elim]
      by_cases h9 : n % 14 = 9
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h9).elim]
        have hp := periodic_modEq_emod (Or.inr (Or.inr rfl)) perrin_mod_eight_periodic n
        rcases (show (n : ℤ) % 28 = 9 ∨ (n : ℤ) % 28 = 23 by omega) with h | h <;>
          (rw [h] at hp; exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide)))
      · rw [ite_eq_right_iff.mpr fun h ↦ (h9 h).elim]
        obtain ⟨m, hm⟩ : ∃ m : ℕ, n - 1 = 7 * m := ⟨(n - 1) / 7, by omega⟩
        have hm0 : m ≠ 0 := by omega
        rw [hm, padicValNat_two_seven_mul]
        rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, hk1, hkodd, hmk⟩
        set t := padicValNat 2 m
        rcases eq_or_ne t 0 with ht0 | ht0
        · rw [ht0] at hmk ⊢
          rcases hkodd with ⟨s, rfl⟩
          have hp := periodic_modEq_emod (Or.inr (Or.inl rfl)) perrin_mod_four_periodic n
          rw [show (n : ℤ) % 14 = 8 by omega] at hp
          exact padicValNat_two_natAbs_of_modEq odd_one (hp.trans (by decide))
        · have ht1 : 1 ≤ t := by omega
          have hn_eq : (n : ℤ) = 7 * (2 : ℤ) ^ t * k + 1 := by
            have h1 : (n : ℤ) - 1 = 7 * (m : ℤ) := by omega
            rw [hmk] at h1
            push_cast at h1
            linarith
          have hsh := perrin_shift_mod_pow_two 1 hk1 ht1
          rw [← hn_eq] at hsh
          have hm1_7 : ¬((1 : ℤ) % 7 = 0 ∨ (1 : ℤ) % 7 = 2 ∨ (1 : ℤ) % 7 = 6) := by decide
          rw [ite_eq_right_iff.mpr fun h ↦ (hm1_7 h).elim, perrin_one, zero_add] at hsh
          have hkodd_int : Odd (k : ℤ) := by exact_mod_cast hkodd
          exact padicValNat_two_natAbs_of_modEq hkodd_int hsh

private theorem emultiplicity_two_eq_padicValNat {x : ℕ} (hx : x ≠ 0) :
    emultiplicity 2 x = (padicValNat 2 x : ℕ∞) := by
  rcases exists_eq_two_pow_mul_odd hx with ⟨k, _, hkodd, hxk⟩
  set e := padicValNat 2 x
  rw [emultiplicity_eq_coe]
  refine ⟨⟨k, hxk⟩, ?_⟩
  rintro ⟨q, hq⟩
  have hpe : 2 ^ e ≠ 0 := pow_ne_zero e (by decide)
  have heq : 2 ^ e * k = 2 ^ e * (2 * q) := by
    calc 2 ^ e * k = x := hxk.symm
      _ = 2 ^ (e + 1) * q := hq
      _ = 2 ^ e * (2 * q) := by ring
  have hk_eq : k = 2 * q := mul_left_cancel₀ hpe heq
  rcases hkodd with ⟨s, rfl⟩
  omega

/-- Universal extended 2-adic multiplicity formula for Perrin numbers $R_n$ ($n \in \mathbb{N}$),
including $R_1 = 0$. -/
theorem emultiplicity_two_perrin (n : ℕ) :
    emultiplicity 2 (perrin n).natAbs =
      if n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 then 0
      else if n % 14 = 2 ∨ n % 14 = 4 ∨ n % 14 = 11 then 1
      else if n % 14 = 9 then 2
      else emultiplicity 2 (n - 1) + 1 := by
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · have hp_ne : (perrin n).natAbs ≠ 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · decide
      · have hpos := perrin_pos_of_two_le (n := n) (by omega)
        omega
    rw [emultiplicity_two_eq_padicValNat hp_ne, padicValNat_perrin hn]
    split_ifs with h1 h2 h3
    · simp
    · simp
    · simp
    · rw [emultiplicity_two_eq_padicValNat (by omega)]
      simp

/-! ### Parity Characterizations -/

/-- Parity characterization of Padovan numbers $P_n$ ($n \in \mathbb{N}$). -/
theorem even_padovan_iff (n : ℕ) :
    Even (padovan n) ↔ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 6 := by
  have hp := periodic_modEq_emod (Or.inl rfl) padovan_mod_two_periodic n
  rw [Int.even_iff]
  rw [Int.ModEq] at hp
  have hr : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  have hcast : (n : ℤ) % 7 = (n % 7 : ℕ) := by omega
  rw [hcast] at hp
  rcases hr with h | h | h | h | h | h | h <;> (rw [h] at hp ⊢; rw [hp]; decide)

/-- Parity characterization of Perrin numbers $R_n$ ($n \in \mathbb{N}$). -/
theorem even_perrin_iff (n : ℕ) :
    Even (perrin n) ↔ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
  have hp := periodic_modEq_emod (Or.inl rfl) perrin_mod_two_periodic n
  rw [Int.even_iff]
  rw [Int.ModEq] at hp
  have hr : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  have hcast : (n : ℤ) % 7 = (n % 7 : ℕ) := by omega
  rw [hcast] at hp
  rcases hr with h | h | h | h | h | h | h <;> (rw [h] at hp ⊢; rw [hp]; decide)

end Papers.arxiv_2605_23084
