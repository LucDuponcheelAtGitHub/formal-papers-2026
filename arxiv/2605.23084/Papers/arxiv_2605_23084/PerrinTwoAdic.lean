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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2605_23084.Sequences

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_23084.BinetAndShifts
import Papers.arxiv_2605_23084.TwoAdicValuations

/-!
# 2-Adic Valuation of Shifted Perrin Numbers (`arXiv:2605.23084v1`)

Exact 2-adic valuation formulas and exceptional-class bounds for the shifted Perrin sequence
$\{R_n - 1\}_{n \ge 0}$, together with modular verification of 2-adic zero approximations modulo
$2^{99}$, for Herbert Batte, Eric F. Bravo, and Florian Luca, *Cullen and Woodall numbers in
Padovan and Perrin sequences* (`arXiv:2605.23084v1`, 2026-05-21), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_23084.padicValNat_perrin_sub_one`: exact closed-form 2-adic valuation of
  $R_n - 1$ for all $n \in \mathbb{N}$ with $n \not\equiv 5, 10 \pmod{14}$.
- `Papers.arxiv_2605_23084.perrin_shift_14_val_of_mod_5_or_10`: exact dyadic shift valuation law
  $\nu_2(R_{j + 14 \cdot 2^t k} - R_j) = t + 2$ for odd $k$ and $j \equiv 5, 10 \pmod{14}$.
- `Papers.arxiv_2605_23084.padicValNat_perrin_sub_one_opt_5`,
  `Papers.arxiv_2605_23084.padicValNat_perrin_sub_one_opt_10`: exact extremal valuations
  $\nu_2(R_{1085137218429451} - 1) = 49$ and $\nu_2(R_{683114118940578} - 1) = 51$.
- `Papers.arxiv_2605_23084.padicValNat_perrin_sub_one_le_of_mod_5_or_10_nat`,
  `Papers.arxiv_2605_23084.padicValNat_perrin_sub_one_le_of_mod_5_or_10`: upper bound
  $\nu_2(R_n - 1) \le 51$ for all $n < 2.2 \times 10^{15}$ with $n \equiv 5, 10 \pmod{14}$.
- `Papers.arxiv_2605_23084.perrin_twoAdicZero_approx_5_mod`,
  `Papers.arxiv_2605_23084.perrin_twoAdicZero_approx_10_mod`: modular verification
  $R_{n_0} - 1 \equiv 0 \pmod{2^{99}}$ for the 2-adic zero approximations in the residue classes
  $5$ and $10$ modulo $14$.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (§2.2, Proposition 2.14 `\label{prop:Rn}` and Remark 2.15 `\label{rem:2adic-k-perrin}`, lines
  786–955): 2-adic valuation of $R_n - 1$ in non-exceptional and exceptional residue classes modulo
  $14$, and $2^{99}$-adic approximations to the non-rational 2-adic zeros of $\{R_n - 1\}_{n \ge
  0}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

/-! ### Internal 2-Adic Valuation and Modular Exponentiation Helpers -/

private theorem padicValNat_two_of_dvd_not_dvd {n e : ℕ} (hdvd : 2 ^ e ∣ n)
    (hndvd : ¬ 2 ^ (e + 1) ∣ n) : padicValNat 2 n = e := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd hdvd hndvd

private theorem pow_padicValNat_two_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 n

private theorem padicValNat_two_le_of_not_dvd {n e : ℕ} (hndvd : ¬ 2 ^ (e + 1) ∣ n) :
    padicValNat 2 n ≤ e := by
  by_contra hlt
  have hle : e + 1 ≤ padicValNat 2 n := by omega
  exact hndvd ((Nat.pow_dvd_pow 2 hle).trans (pow_padicValNat_two_dvd n))

private theorem padicValNat_two_natAbs_of_modEq {m k : ℤ} {e : ℕ} (hk : Odd k)
    (h : m ≡ k * (2 : ℤ) ^ e [ZMOD (2 : ℤ) ^ (e + 1)]) :
    padicValNat 2 m.natAbs = e := by
  rw [Int.modEq_iff_dvd] at h
  rcases h with ⟨q, hq⟩
  have hm : m = (2 : ℤ) ^ e * (k - 2 * q) := by
    calc m = k * (2 : ℤ) ^ e - (k * (2 : ℤ) ^ e - m) := by ring
      _ = k * (2 : ℤ) ^ e - (2 : ℤ) ^ (e + 1) * q := by rw [hq]
      _ = (2 : ℤ) ^ e * (k - 2 * q) := by ring
  have hdvd_int : ((2 ^ e : ℕ) : ℤ) ∣ m :=
    ⟨k - 2 * q, by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm⟩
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

private theorem padicValNat_two_seven_mul (m : ℕ) :
    padicValNat 2 (7 * m) = padicValNat 2 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Nat.padicValNat_def]
  · rw [Nat.padicValNat_def, Nat.padicValNat_def,
      Nat.multiplicity_mul (p := 2) (by decide) hm]
    have h7 : multiplicity 2 7 = 0 := multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    omega

private def fastMatPowModFuel (M : ℕ) :
    ℕ → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ →
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, _, _ => (1 % M, 0, 0, 0, 1 % M, 0, 0, 0, 1 % M)
  | fuel + 1, A, n =>
    if n = 0 then (1 % M, 0, 0, 0, 1 % M, 0, 0, 0, 1 % M)
    else
      let half := fastMatPowModFuel M fuel (mat3MulMod M A A) (n / 2)
      if n % 2 = 0 then half else mat3MulMod M A half

private theorem toZModMatrix_fastMatPowModFuel (M fuel : ℕ)
    (A : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) (hn : n < 2 ^ fuel) :
    toZModMatrix M (fastMatPowModFuel M fuel A n) = toZModMatrix M A ^ n := by
  have hid : toZModMatrix M (1 % M, 0, 0, 0, 1 % M, 0, 0, 0, 1 % M) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact (ZMod.natCast_mod 1 M).trans Nat.cast_one
      | exact Nat.cast_zero
  induction fuel generalizing A n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rw [fastMatPowModFuel, pow_zero, hid]
  | succ fuel ih =>
    rw [fastMatPowModFuel]
    dsimp only
    split_ifs with hn0 hn2
    · subst hn0
      rw [pow_zero, hid]
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hn
        omega
      rw [ih (mat3MulMod M A A) (n / 2) hlt, toZModMatrix_mat3MulMod,
        ← pow_two, ← pow_mul, mul_comm 2, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn2)]
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hn
        omega
      rw [toZModMatrix_mat3MulMod, ih (mat3MulMod M A A) (n / 2) hlt,
        toZModMatrix_mat3MulMod, ← pow_two, ← pow_mul, ← pow_succ']
      congr 1
      omega

private def padovanTuple : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (0, 1, 0, 0, 0, 1, 1, 1, 0)

private theorem toZModMatrix_tuple_00 (M : ℕ)
    (X : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    toZModMatrix M X 0 0 = (X.1 : ZMod M) := by
  rcases X with ⟨x00, x01, x02, x10, x11, x12, x20, x21, x22⟩
  rfl

private theorem toZModMatrix_tuple_02 (M : ℕ)
    (X : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    toZModMatrix M X 0 2 = (X.2.2.1 : ZMod M) := by
  rcases X with ⟨x00, x01, x02, x10, x11, x12, x20, x21, x22⟩
  rfl

private theorem perrin_sub_one_zmod_eq_of_toZModMatrix (M n r : ℕ)
    (res : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hM : 1 ≤ M)
    (hmat : toZModMatrix M res = toZModMatrix M padovanTuple ^ n)
    (h : (3 * res.1 + 2 * res.2.2.1 + M - 1) % M = r % M) :
    (perrin n - 1 : ZMod M) = (r : ZMod M) := by
  have htup : padovanTuple = (0, 1, 0, 0, 0, 1, 1, 1, 0) := rfl
  rw [← toZModMatrix_fastMatPowMod M padovanTuple n, htup] at hmat
  have he00 := congrFun (congrFun hmat 0) 0
  have he02 := congrFun (congrFun hmat 0) 2
  rw [toZModMatrix_tuple_00, toZModMatrix_tuple_00] at he00
  rw [toZModMatrix_tuple_02, toZModMatrix_tuple_02] at he02
  rw [perrin_zmod_eq_fastMatPowMod M n]
  rcases hT : fastMatPowMod M (0, 1, 0, 0, 0, 1, 1, 1, 0) n with
    ⟨t00, t01, t02, t10, t11, t12, t20, t21, t22⟩
  rw [hT] at he00 he02
  dsimp only at he00 he02 ⊢
  have hper : ((3 * t00 + 2 * t02 : ℕ) : ZMod M) =
      ((3 * res.1 + 2 * res.2.2.1 : ℕ) : ZMod M) := by
    push_cast
    rw [he00, he02]
  rw [hper]
  have h1 : 1 ≤ 3 * res.1 + 2 * res.2.2.1 + M := by omega
  have hcast := congrArg (Nat.cast (R := ZMod M)) h
  rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub h1, Nat.cast_add,
    ZMod.natCast_self, add_zero, Nat.cast_one] at hcast
  exact hcast

private theorem perrin_sub_one_modEq_of_fuel (M fuel n r : ℕ) (hM : 1 ≤ M)
    (hn : n < 2 ^ fuel)
    (h : (let res := fastMatPowModFuel M fuel padovanTuple n
          (3 * res.1 + 2 * res.2.2.1 + M - 1) % M) = r % M) :
    perrin n - 1 ≡ (r : ℤ) [ZMOD (M : ℤ)] := by
  have hzmod := perrin_sub_one_zmod_eq_of_toZModMatrix M n r
    (fastMatPowModFuel M fuel padovanTuple n) hM
    (toZModMatrix_fastMatPowModFuel M fuel padovanTuple n hn) h
  have hcast : (((perrin n - 1 : ℤ) : ZMod M)) = (((r : ℤ) : ZMod M)) := by
    rw [Int.cast_sub, Int.cast_one, Int.cast_natCast]
    exact hzmod
  exact (ZMod.intCast_eq_intCast_iff (perrin n - 1) (r : ℤ) M).mp hcast

private theorem tuple9_ext {A B : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (h : A.1 = B.1 ∧ A.2.1 = B.2.1 ∧ A.2.2.1 = B.2.2.1 ∧ A.2.2.2.1 = B.2.2.2.1 ∧
      A.2.2.2.2.1 = B.2.2.2.2.1 ∧ A.2.2.2.2.2.1 = B.2.2.2.2.2.1 ∧
      A.2.2.2.2.2.2.1 = B.2.2.2.2.2.2.1 ∧ A.2.2.2.2.2.2.2.1 = B.2.2.2.2.2.2.2.1 ∧
      A.2.2.2.2.2.2.2.2 = B.2.2.2.2.2.2.2.2) : A = B := by
  rcases A with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases B with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private def padovanTuplePow34 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ( 484464236389171174022003957456,
    488589858731154814169162575996,
    325602170152642674143226823157,
    325602170152642674143226823157,
    176241106427699147416879177925,
    488589858731154814169162575996,
    488589858731154814169162575996,
    180366728769682787564037796465,
    176241106427699147416879177925 )

private def padovanTuplePow68 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ( 441654331369435639732267429464,
    45739183783541599866535867217,
    256063780315521709256434461353,
    256063780315521709256434461353,
    63892811570842648240350288129,
    45739183783541599866535867217,
    45739183783541599866535867217,
    301802964099063309122970328570,
    63892811570842648240350288129 )

private theorem fastMatPowModFuel_two_pow_34 :
    fastMatPowModFuel (2 ^ 99) 35 padovanTuple (2 ^ 34) = padovanTuplePow34 := by
  apply tuple9_ext
  decide

private theorem fastMatPowModFuel_two_pow_68 :
    fastMatPowModFuel (2 ^ 99) 35 padovanTuplePow34 (2 ^ 34) = padovanTuplePow68 := by
  apply tuple9_ext
  decide

private def fastMatPowMod99 (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  mat3MulMod (2 ^ 99)
    (mat3MulMod (2 ^ 99)
      (fastMatPowModFuel (2 ^ 99) 34 padovanTuplePow68 (n / 2 ^ 68))
      (fastMatPowModFuel (2 ^ 99) 34 padovanTuplePow34 ((n / 2 ^ 34) % 2 ^ 34)))
    (fastMatPowModFuel (2 ^ 99) 34 padovanTuple (n % 2 ^ 34))

private theorem toZModMatrix_fastMatPowMod99 (n : ℕ) (hn : n < 2 ^ 102) :
    toZModMatrix (2 ^ 99) (fastMatPowMod99 n) =
      toZModMatrix (2 ^ 99) padovanTuple ^ n := by
  have h35 : 2 ^ 34 < 2 ^ 35 := by decide
  have hc2 : n / 2 ^ 68 < 2 ^ 34 :=
    Nat.div_lt_of_lt_mul (by simpa only [← pow_add] using hn)
  have hc1 : (n / 2 ^ 34) % 2 ^ 34 < 2 ^ 34 := Nat.mod_lt _ (by decide)
  have hc0 : n % 2 ^ 34 < 2 ^ 34 := Nat.mod_lt _ (by decide)
  have hdecomp : 2 ^ 68 * (n / 2 ^ 68) + 2 ^ 34 * ((n / 2 ^ 34) % 2 ^ 34) + n % 2 ^ 34 = n := by
    have hd1 : (n / 2 ^ 34) / 2 ^ 34 = n / 2 ^ 68 := by
      rw [Nat.div_div_eq_div_mul, show 2 ^ 34 * 2 ^ 34 = 2 ^ 68 by decide]
    have hd2 := Nat.div_add_mod (n / 2 ^ 34) (2 ^ 34)
    have hd3 := Nat.div_add_mod n (2 ^ 34)
    rw [hd1] at hd2
    calc 2 ^ 68 * (n / 2 ^ 68) + 2 ^ 34 * ((n / 2 ^ 34) % 2 ^ 34) + n % 2 ^ 34
        = 2 ^ 34 * (2 ^ 34 * (n / 2 ^ 68) + (n / 2 ^ 34) % 2 ^ 34) + n % 2 ^ 34 := by ring
      _ = 2 ^ 34 * (n / 2 ^ 34) + n % 2 ^ 34 := by rw [hd2]
      _ = n := hd3
  dsimp only [fastMatPowMod99]
  rw [toZModMatrix_mat3MulMod, toZModMatrix_mat3MulMod,
    toZModMatrix_fastMatPowModFuel (2 ^ 99) 34 _ _ hc2,
    ← fastMatPowModFuel_two_pow_68,
    toZModMatrix_fastMatPowModFuel (2 ^ 99) 35 _ _ h35,
    toZModMatrix_fastMatPowModFuel (2 ^ 99) 34 _ _ hc1,
    ← fastMatPowModFuel_two_pow_34,
    toZModMatrix_fastMatPowModFuel (2 ^ 99) 35 _ _ h35,
    toZModMatrix_fastMatPowModFuel (2 ^ 99) 34 _ _ hc0,
    ← pow_mul, ← pow_mul, ← mul_assoc, show 2 ^ 34 * 2 ^ 34 = 2 ^ 68 by decide, ← pow_mul,
    ← pow_add, ← pow_add, hdecomp]

private theorem perrin_sub_one_zmod99_eq_zero (n : ℕ) (hn : n < 2 ^ 102)
    (h : (let res := fastMatPowMod99 n
          (3 * res.1 + 2 * res.2.2.1 + 2 ^ 99 - 1) % 2 ^ 99) = 0) :
    (perrin n - 1 : ZMod (2 ^ 99)) = 0 := by
  have hzmod := perrin_sub_one_zmod_eq_of_toZModMatrix (2 ^ 99) n 0
    (fastMatPowMod99 n) (by decide) (toZModMatrix_fastMatPowMod99 n hn)
    (by simpa only [Nat.zero_mod] using h)
  simpa only [Nat.cast_zero] using hzmod

/-! ### Non-Exceptional Residue Classes Modulo 14 -/

private theorem perrin_seven_mul_mod_four (k : ℕ) :
    perrin (7 * k : ℕ) ≡ 3 [ZMOD 4] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := perrin_add_eq (r := (7 * (k : ℤ) + 3)) (s := 4) (by omega) (by omega)
    have hidx : (7 * (k : ℤ) + 3) + 4 = ((7 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    have hr1 : 7 * (k : ℤ) + 3 - 1 = ((7 * k + 2 : ℕ) : ℤ) := by push_cast; ring
    have hr2 : 7 * (k : ℤ) + 3 - 2 = ((7 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hr3 : 7 * (k : ℤ) + 3 - 3 = ((7 * k : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, hr1, hr2, hr3] at hadd
    have hp2 : padovan (4 - 2) = 1 := by decide
    have hp3 : padovan (4 - 1) = 2 := by decide
    have hp4 : padovan 4 = 2 := by decide
    rw [hp2, hp3, hp4] at hadd
    have he1 : Even (perrin (7 * k + 1 : ℕ)) :=
      (even_perrin_iff (7 * k + 1)).mpr (Or.inl (by omega))
    have he2 : Even (perrin (7 * k + 2 : ℕ)) :=
      (even_perrin_iff (7 * k + 2)).mpr (Or.inr (Or.inl (by omega)))
    rcases he1 with ⟨a, ha⟩
    rcases he2 with ⟨b, hb⟩
    have hmod : perrin (7 * (k + 1) : ℕ) ≡ perrin (7 * k : ℕ) [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(a + b), by linarith⟩
    exact hmod.trans ih

private theorem perrin_fourteen_mul_add_three_mod_four (k : ℕ) :
    perrin (14 * k + 3 : ℕ) ≡ 3 [ZMOD 4] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hidx : ((14 * (k + 1) + 3 : ℕ) : ℤ) = ((14 * k + 3 : ℕ) : ℤ) + 14 := by
      push_cast; ring
    rw [hidx]
    exact (perrin_mod_four_periodic (14 * k + 3 : ℕ)).trans ih

private theorem perrin_fourteen_mul_add_thirteen_mod_four (k : ℕ) :
    perrin (14 * k + 13 : ℕ) ≡ 3 [ZMOD 4] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := perrin_add_eq (r := (14 * (k : ℤ) + 14)) (s := 13) (by omega) (by omega)
    have hidx : (14 * (k : ℤ) + 14) + 13 = ((14 * (k + 1) + 13 : ℕ) : ℤ) := by push_cast; ring
    have hr1 : 14 * (k : ℤ) + 14 - 1 = ((14 * k + 13 : ℕ) : ℤ) := by push_cast; ring
    have hr2 : 14 * (k : ℤ) + 14 - 2 = 14 * (k : ℤ) + 12 := by ring
    have hr3 : 14 * (k : ℤ) + 14 - 3 = 14 * (k : ℤ) + 11 := by ring
    rw [hidx, hr1, hr2, hr3] at hadd
    have hp11 : padovan (13 - 2) = 16 := by decide
    have hp12 : padovan (13 - 1) = 21 := by decide
    have hp13 : padovan 13 = 28 := by decide
    rw [hp11, hp12, hp13] at hadd
    have hmod : perrin (14 * (k + 1) + 13 : ℕ) ≡ perrin (14 * k + 13 : ℕ) [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(5 * perrin (14 * k + 13 : ℕ) + 7 * perrin (14 * (k : ℤ) + 12) +
        4 * perrin (14 * (k : ℤ) + 11)), ?_⟩
      linarith
    exact hmod.trans ih

private theorem perrin_fourteen_mul_add_six_mod_eight (k : ℕ) :
    perrin (14 * k + 6 : ℕ) ≡ 5 [ZMOD 8] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := perrin_add_eq (r := (14 * (k : ℤ) + 7)) (s := 13) (by omega) (by omega)
    have hidx : (14 * (k : ℤ) + 7) + 13 = ((14 * (k + 1) + 6 : ℕ) : ℤ) := by push_cast; ring
    have hr1 : 14 * (k : ℤ) + 7 - 1 = ((14 * k + 6 : ℕ) : ℤ) := by push_cast; ring
    have hr2 : 14 * (k : ℤ) + 7 - 2 = ((14 * k + 5 : ℕ) : ℤ) := by push_cast; ring
    have hr3 : 14 * (k : ℤ) + 7 - 3 = 14 * (k : ℤ) + 4 := by ring
    rw [hidx, hr1, hr2, hr3] at hadd
    have hp11 : padovan (13 - 2) = 16 := by decide
    have hp12 : padovan (13 - 1) = 21 := by decide
    have hp13 : padovan 13 = 28 := by decide
    rw [hp11, hp12, hp13] at hadd
    have hneven : ¬ Even (perrin (14 * k + 5 : ℕ)) := by
      rw [even_perrin_iff]
      omega
    rcases Int.not_even_iff_odd.mp hneven with ⟨q, hq⟩
    rw [Int.modEq_iff_dvd] at ih ⊢
    rcases ih with ⟨c, hc⟩
    refine ⟨21 * c - 7 * q - 2 * perrin (14 * (k : ℤ) + 4) - 16, ?_⟩
    linarith

/-- Exact closed-form 2-adic valuation of $R_n - 1$ for all $n \in \mathbb{N}$ outside the two
exceptional residue classes $n \equiv 5, 10 \pmod{14}$. -/
theorem padicValNat_perrin_sub_one {n : ℕ} (hn5 : n % 14 ≠ 5) (hn10 : n % 14 ≠ 10) :
    padicValNat 2 (perrin n - 1).natAbs =
      if n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 then 0
      else if n % 14 = 0 ∨ n % 14 = 3 ∨ n % 14 = 7 ∨ n % 14 = 13 then 1
      else if n % 14 = 6 then 2
      else padicValNat 2 (n + 2) + 1 := by
  by_cases h1 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
    rcases (even_perrin_iff n).mpr h1 with ⟨r, hr⟩
    have hmod : perrin n - 1 ≡ 1 * (2 : ℤ) ^ 0 [ZMOD (2 : ℤ) ^ (0 + 1)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨1 - r, ?_⟩
      rw [hr]
      ring
    exact padicValNat_two_natAbs_of_modEq odd_one hmod
  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    by_cases h2 : n % 14 = 0 ∨ n % 14 = 3 ∨ n % 14 = 7 ∨ n % 14 = 13
    · rw [ite_eq_left_iff.mpr fun h ↦ (h2 |> h).elim]
      have hmod4 : perrin n ≡ 3 [ZMOD 4] := by
        rcases h2 with h0 | h3 | h7 | h13
        · have hn : n = 7 * (n / 7) := by omega
          rw [hn]
          exact perrin_seven_mul_mod_four (n / 7)
        · have hn : n = 14 * (n / 14) + 3 := by omega
          rw [hn]
          exact perrin_fourteen_mul_add_three_mod_four (n / 14)
        · have hn : n = 7 * (n / 7) := by omega
          rw [hn]
          exact perrin_seven_mul_mod_four (n / 7)
        · have hn : n = 14 * (n / 14) + 13 := by omega
          rw [hn]
          exact perrin_fourteen_mul_add_thirteen_mod_four (n / 14)
      have hsub : perrin n - 1 ≡ 1 * (2 : ℤ) ^ 1 [ZMOD (2 : ℤ) ^ (1 + 1)] := by
        rw [Int.modEq_iff_dvd] at hmod4 ⊢
        rcases hmod4 with ⟨q, hq⟩
        exact ⟨q, by norm_num; linarith⟩
      exact padicValNat_two_natAbs_of_modEq odd_one hsub
    · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
      by_cases h3 : n % 14 = 6
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h3).elim]
        have hn : n = 14 * (n / 14) + 6 := by omega
        have hmod8 : perrin n ≡ 5 [ZMOD 8] := by
          rw [hn]
          exact perrin_fourteen_mul_add_six_mod_eight (n / 14)
        have hsub : perrin n - 1 ≡ 1 * (2 : ℤ) ^ 2 [ZMOD (2 : ℤ) ^ (2 + 1)] := by
          rw [Int.modEq_iff_dvd] at hmod8 ⊢
          rcases hmod8 with ⟨q, hq⟩
          exact ⟨q, by norm_num; linarith⟩
        exact padicValNat_two_natAbs_of_modEq odd_one hsub
      · rw [ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
        have h12 : n % 14 = 12 := by omega
        obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 2 = 7 * m := ⟨(n + 2) / 7, by omega⟩
        have hm0 : m ≠ 0 := by omega
        rw [hm, padicValNat_two_seven_mul]
        rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, hk1, hkodd, hmk⟩
        set t := padicValNat 2 m
        have ht1 : 1 ≤ t := by
          by_contra ht0
          have htz : t = 0 := by omega
          rw [htz] at hmk
          rcases hkodd with ⟨s, rfl⟩
          omega
        have hn_eq : (n : ℤ) = 7 * (2 : ℤ) ^ t * k + (-2) := by
          have h1 : (n : ℤ) + 2 = 7 * (m : ℤ) := by exact_mod_cast hm
          rw [hmk] at h1
          push_cast at h1
          linarith
        have hsh := perrin_shift_mod_pow_two (-2) hk1 ht1
        rw [← hn_eq] at hsh
        have hper_m2 : perrin (-2) = 1 := by decide
        have hm2_7 : ¬((-2 : ℤ) % 7 = 0 ∨ (-2 : ℤ) % 7 = 2 ∨ (-2 : ℤ) % 7 = 6) := by decide
        rw [ite_eq_right_iff.mpr fun h ↦ (hm2_7 h).elim, hper_m2] at hsh
        have hsub : perrin n - 1 ≡ (k : ℤ) * (2 : ℤ) ^ (t + 1) [ZMOD (2 : ℤ) ^ (t + 2)] := by
          simpa only [add_sub_cancel_left] using hsh.sub_right 1
        have hkodd_int : Odd (k : ℤ) := by exact_mod_cast hkodd
        exact padicValNat_two_natAbs_of_modEq hkodd_int hsub

/-! ### Exceptional Residue Classes Modulo 14 -/

/-- Exact dyadic shift valuation law $\nu_2(R_{j + 14 \cdot 2^t k} - R_j) = t + 2$ for odd $k$ and
$j \equiv 5, 10 \pmod{14}$. -/
theorem perrin_shift_14_val_of_mod_5_or_10 {j : ℕ} (hj : j % 14 = 5 ∨ j % 14 = 10)
    (t : ℕ) {k : ℕ} (hk : Odd k) :
    padicValNat 2 (perrin (j + 14 * 2 ^ t * k : ℕ) - perrin j).natAbs = t + 2 := by
  have hdvd := recSeq_shift_14_dvd (3, 0, 2) (j : ℤ) t k
  have hidx : (j : ℤ) + 14 * (2 : ℤ) ^ t * k = ((j + 14 * 2 ^ t * k : ℕ) : ℤ) := by
    push_cast; ring
  rw [hidx, ← perrin_def, ← perrin_def, ← perrin_def, ← perrin_def] at hdvd
  set M : ℤ := 3 * perrin ((j : ℤ) + 2) + 4 * perrin ((j : ℤ) + 1) + 2 * perrin j
  have hmod : perrin (j + 14 * 2 ^ t * k : ℕ) - perrin j ≡
      ((k : ℤ) * M) * (2 : ℤ) ^ (t + 2) [ZMOD (2 : ℤ) ^ (t + 3)] := by
    rw [Int.modEq_iff_dvd]
    rcases hdvd with ⟨q, hq⟩
    exact ⟨-q, by linarith⟩
  have hneven : ¬ Even (perrin (j + 2 : ℕ)) := by
    rw [even_perrin_iff]
    omega
  rcases Int.not_even_iff_odd.mp hneven with ⟨r, hr⟩
  have hj2 : (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) := by push_cast; ring
  have hM_odd : Odd M := by
    refine ⟨3 * r + 1 + 2 * perrin ((j : ℤ) + 1) + perrin j, ?_⟩
    dsimp only [M]
    rw [hj2, hr]
    ring
  have hk_int : Odd (k : ℤ) := by exact_mod_cast hk
  exact padicValNat_two_natAbs_of_modEq (Odd.mul hk_int hM_odd) hmod

private theorem not_two_pow_fifty_dvd_perrin_diff {a b : ℕ}
    (ha : a % 14 = 5 ∨ a % 14 = 10) (hab_lt : a < b) (hdvd14 : 14 ∣ b - a)
    (hndvd : ¬ 3940649673949184 ∣ b - a) :
    ¬ (2 : ℤ) ^ 50 ∣ (perrin b - perrin a) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b - a = 14 * m := hdvd14
  have hm0 : m ≠ 0 := by omega
  rcases exists_eq_two_pow_mul_odd hm0 with ⟨k, _, hkodd, hmk⟩
  set t := padicValNat 2 m
  have ht_le : t ≤ 47 := by
    by_contra ht
    have h48 : 48 ≤ t := by omega
    have hdvd_m : 2 ^ 48 ∣ m := hmk ▸ (Nat.pow_dvd_pow 2 h48).trans (dvd_mul_right _ _)
    have hmul : 14 * 2 ^ 48 = 3940649673949184 := by decide
    exact hndvd (hmul ▸ hm ▸ mul_dvd_mul_left 14 hdvd_m)
  have hb_eq : b = a + 14 * 2 ^ t * k := by
    have h1 : b - a = 14 * 2 ^ t * k := by
      calc b - a = 14 * m := hm
        _ = 14 * (2 ^ t * k) := by rw [hmk]
        _ = 14 * 2 ^ t * k := by ring
    omega
  have hval : padicValNat 2 (perrin b - perrin a).natAbs = t + 2 := by
    rw [hb_eq]
    exact perrin_shift_14_val_of_mod_5_or_10 ha t hkodd
  have hne : (perrin b - perrin a).natAbs ≠ 0 := by
    intro h0
    rw [h0] at hval
    have hv0 : padicValNat 2 0 = 0 := by simp [Nat.padicValNat_def]
    omega
  intro hdvd50
  have hdvd_nat : 2 ^ 50 ∣ (perrin b - perrin a).natAbs :=
    Int.ofNat_dvd_left.mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdvd50)
  rcases exists_eq_two_pow_mul_odd hne with ⟨u, _, hu_odd, hu_eq⟩
  rw [hval] at hu_eq
  have hdvd_step : 2 ^ (t + 3) ∣ 2 ^ (t + 2) * u :=
    hu_eq ▸ (Nat.pow_dvd_pow 2 (by omega : t + 3 ≤ 50)).trans hdvd_nat
  rcases hdvd_step with ⟨q, hq⟩
  have hpe : 2 ^ (t + 2) ≠ 0 := pow_ne_zero (t + 2) (by decide)
  have hu_even : u = 2 * q := by
    apply mul_left_cancel₀ hpe
    calc 2 ^ (t + 2) * u = 2 ^ (t + 3) * q := hq
      _ = 2 ^ (t + 2) * (2 * q) := by ring
  rcases hu_odd with ⟨s, hs⟩
  omega

/-- Exact 2-adic valuation $\nu_2(R_{683114118940578} - 1) = 51$ at the extremal index in the
residue class $10 \pmod{14}$ below $2.2 \times 10^{15}$. -/
theorem padicValNat_perrin_sub_one_opt_10 :
    padicValNat 2 (perrin 683114118940578 - 1).natAbs = 51 := by
  have hmod := perrin_sub_one_modEq_of_fuel (2 ^ 52) 50 683114118940578 (2 ^ 51)
    (by decide) (by decide) (by decide)
  have hmod' : perrin 683114118940578 - 1 ≡ 1 * (2 : ℤ) ^ 51 [ZMOD (2 : ℤ) ^ (51 + 1)] := by
    simpa only [Nat.cast_ofNat, Nat.cast_pow, one_mul] using hmod
  exact padicValNat_two_natAbs_of_modEq odd_one hmod'

/-- Exact 2-adic valuation $\nu_2(R_{1085137218429451} - 1) = 49$ at the extremal index in the
residue class $5 \pmod{14}$ below $2.2 \times 10^{15}$. -/
theorem padicValNat_perrin_sub_one_opt_5 :
    padicValNat 2 (perrin 1085137218429451 - 1).natAbs = 49 := by
  have hmod := perrin_sub_one_modEq_of_fuel (2 ^ 50) 50 1085137218429451 (2 ^ 49)
    (by decide) (by decide) (by decide)
  have hmod' : perrin 1085137218429451 - 1 ≡ 1 * (2 : ℤ) ^ 49 [ZMOD (2 : ℤ) ^ (49 + 1)] := by
    simpa only [Nat.cast_ofNat, Nat.cast_pow, one_mul] using hmod
  exact padicValNat_two_natAbs_of_modEq odd_one hmod'

private theorem two_pow_fifty_two_dvd_perrin_lift_5 :
    (2 : ℤ) ^ 52 ∣ (perrin 14877411077251595 - 1) := by
  have hmod := perrin_sub_one_modEq_of_fuel (2 ^ 52) 54 14877411077251595 0
    (by decide) (by decide) (by decide)
  have hmod' : perrin 14877411077251595 - 1 ≡ 0 [ZMOD (2 : ℤ) ^ 52] := by
    simpa only [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_zero] using hmod
  exact Int.modEq_zero_iff_dvd.mp hmod'

private theorem dvd_sub_of_dvd_sub_one {d x y : ℤ} (hx : d ∣ x - 1) (hy : d ∣ y - 1) :
    d ∣ x - y := by
  convert dvd_sub hx hy using 1
  ring

private theorem padicValNat_perrin_sub_one_le_of_mod_5_nat {n : ℕ}
    (hn5 : n % 14 = 5) (hn_lt : n < 2200000000000000) :
    padicValNat 2 (perrin n - 1).natAbs ≤ 49 := by
  set N5 : ℕ := 14877411077251595
  have hlt : n < N5 := by omega
  have hdvd14 : 14 ∣ N5 - n := by omega
  have hndvd48 : ¬ 3940649673949184 ∣ N5 - n := by
    rintro ⟨q, hq⟩
    omega
  have hndiff := not_two_pow_fifty_dvd_perrin_diff (Or.inl hn5) hlt hdvd14 hndvd48
  have hdvd_N5 : (2 : ℤ) ^ 50 ∣ (perrin N5 - 1) :=
    (pow_dvd_pow (2 : ℤ) (by decide : 50 ≤ 52)).trans two_pow_fifty_two_dvd_perrin_lift_5
  have hndvd_n : ¬ 2 ^ 50 ∣ (perrin n - 1).natAbs := by
    intro hdvd_nat
    have hdvd_int : (2 : ℤ) ^ 50 ∣ (perrin n - 1) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using Int.ofNat_dvd_left.mpr hdvd_nat
    exact hndiff (dvd_sub_of_dvd_sub_one hdvd_N5 hdvd_int)
  exact padicValNat_two_le_of_not_dvd hndvd_n

private theorem padicValNat_perrin_sub_one_le_of_mod_10_nat {n : ℕ}
    (hn10 : n % 14 = 10) (hn_lt : n < 2200000000000000) :
    padicValNat 2 (perrin n - 1).natAbs ≤ 51 := by
  set N10 : ℕ := 683114118940578
  rcases eq_or_ne n N10 with rfl | hne
  · exact padicValNat_perrin_sub_one_opt_10.le
  · have hdvd_N10 : (2 : ℤ) ^ 50 ∣ (perrin N10 - 1) := by
      have hdvd51_nat : 2 ^ 51 ∣ (perrin N10 - 1).natAbs := by
        have h := pow_padicValNat_two_dvd (perrin N10 - 1).natAbs
        have hopt : padicValNat 2 (perrin N10 - 1).natAbs = 51 :=
          padicValNat_perrin_sub_one_opt_10
        rwa [hopt] at h
      have hdvd51_int : (2 : ℤ) ^ 51 ∣ (perrin N10 - 1) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using Int.ofNat_dvd_left.mpr hdvd51_nat
      exact (pow_dvd_pow (2 : ℤ) (by decide : 50 ≤ 51)).trans hdvd51_int
    suffices hle49 : padicValNat 2 (perrin n - 1).natAbs ≤ 49 by omega
    apply padicValNat_two_le_of_not_dvd
    intro hdvd_nat
    have hdvd_n : (2 : ℤ) ^ 50 ∣ (perrin n - 1) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using Int.ofNat_dvd_left.mpr hdvd_nat
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hndvd48 : ¬ 3940649673949184 ∣ N10 - n := by
        rintro ⟨q, hq⟩
        omega
      have hndiff := not_two_pow_fifty_dvd_perrin_diff (Or.inr hn10) hlt (by omega) hndvd48
      exact hndiff (dvd_sub_of_dvd_sub_one hdvd_N10 hdvd_n)
    · have hN10_mod : N10 % 14 = 10 := by decide
      have hndvd48 : ¬ 3940649673949184 ∣ n - N10 := by
        rintro ⟨q, hq⟩
        omega
      have hndiff := not_two_pow_fifty_dvd_perrin_diff (Or.inr hN10_mod) hgt (by omega) hndvd48
      exact hndiff (dvd_sub_of_dvd_sub_one hdvd_n hdvd_N10)

/-- Upper bound $\nu_2(R_n - 1) \le 51$ for all natural numbers $n < 2.2 \times 10^{15}$ in the
exceptional residue classes $n \equiv 5, 10 \pmod{14}$. -/
theorem padicValNat_perrin_sub_one_le_of_mod_5_or_10_nat {n : ℕ}
    (hn_mod : n % 14 = 5 ∨ n % 14 = 10) (hn_lt : n < 2200000000000000) :
    padicValNat 2 (perrin n - 1).natAbs ≤ 51 := by
  rcases hn_mod with hn5 | hn10
  · exact (padicValNat_perrin_sub_one_le_of_mod_5_nat hn5 hn_lt).trans (by decide)
  · exact padicValNat_perrin_sub_one_le_of_mod_10_nat hn10 hn_lt

/-- Real-bound formulation of $\nu_2(R_n - 1) \le 51$ for all $n \in \mathbb{N}$ satisfying
$n \equiv 5, 10 \pmod{14}$ and $n < 2.2 \times 10^{15}$. -/
theorem padicValNat_perrin_sub_one_le_of_mod_5_or_10 {n : ℕ}
    (hn_mod : n % 14 = 5 ∨ n % 14 = 10) (hn_lt : (n : ℝ) < 2.2 * (10 : ℝ) ^ 15) :
    padicValNat 2 (perrin n - 1).natAbs ≤ 51 := by
  have hn_nat : n < 2200000000000000 := by
    have hval : (2.2 : ℝ) * (10 : ℝ) ^ 15 = ((2200000000000000 : ℕ) : ℝ) := by norm_num
    exact Nat.cast_lt.mp (hn_lt.trans_eq hval)
  exact padicValNat_perrin_sub_one_le_of_mod_5_or_10_nat hn_mod hn_nat

/-! ### Approximations to Non-Rational 2-Adic Zeros -/

/-- Modular verification $R_{n_0} - 1 \equiv 0 \pmod{2^{99}}$ for the 2-adic zero approximation
$n_0 = 750499750559160345422598234635$ in the residue class $5 \pmod{14}$. -/
theorem perrin_twoAdicZero_approx_5_mod :
    (perrin 750499750559160345422598234635 - 1 : ZMod (2 ^ 99)) = 0 := by
  have hzmod := perrin_sub_one_zmod99_eq_zero
    750499750559160345422598234635 (by decide) (by decide)
  simpa only [Nat.cast_ofNat] using hzmod

/-- Modular verification $R_{n_0} - 1 \equiv 0 \pmod{2^{99}}$ for the 2-adic zero approximation
$n_0 = 318905476321112724563678365602$ in the residue class $10 \pmod{14}$. -/
theorem perrin_twoAdicZero_approx_10_mod :
    (perrin 318905476321112724563678365602 - 1 : ZMod (2 ^ 99)) = 0 := by
  have hzmod := perrin_sub_one_zmod99_eq_zero
    318905476321112724563678365602 (by decide) (by decide)
  simpa only [Nat.cast_ofNat] using hzmod

end Papers.arxiv_2605_23084
