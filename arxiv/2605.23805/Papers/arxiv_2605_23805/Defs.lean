module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Discrete ODE Function Algebras (`arXiv:2605.23805`)

This module defines the basic arithmetic functions, discrete `λ`-ODEs and `ℓ`-ODEs,
`sg`-polynomial expressions and their degrees, bounded recursion on notation (`CRN`, `k`-`BRN`),
the discrete ODE schemas (`ℓ-ODE₁`, `ℓ-ODE₂↑`, `ℓ-pODE`, `ℓ-b₀ODE`, `ℓ-bODE`, `ℓ-2ODE`, `ℓ-3ODE`,
`ℓ-nODE`, `ℓ-nODE*`, non-strict `ℓ-nODE`, `ℓ-0ODE`), and the resulting function algebras from
Sections 2 and 3 of `arXiv:2605.23805` (`ArXiv_ICALP.tex`).

## Main definitions

* Basic functions: `len`, `bit`, `smash`, `pad`, `msp`, `sg`, `cosg`, `sgNat`, `cosgNat`, `alpha`,
  `s0`, `s1`.
* Discrete ODEs: `IsLambdaODE`, `IsLengthODE`, `SgPolyExpr`, `SgPolyExpr.eval`, `SgPolyExpr.deg`,
  `IsLinearLambdaODE`.
* Recursion and ODE schemas: `IsCRN`, `IsKBRN`, `IsLengthODE1`, `IsLengthODEUp`, `IsLengthPODE`,
  `IsLengthB0ODE`, `IsLengthBODE`, `IsLength2ODE`, `IsLength3ODE`, `IsLengthNODE`,
  `IsLengthNODEStar`, `IsLengthNODENonStrict`, `IsLength0ODE`, `IsLength0ODEGen`.
* Function algebras: `InACDL`, `InAlg2ODE`, `InAlg3ODE`, `InAlgNODE`, `InAlgNODEStar`,
  `InAlgNODENonStrict`, `InAlg0ODE`, `InAlg0ODEGen`, `InAlgWithOracles`.

## Main results

* `lengthODE_eq_alpha_len` and `lengthODE_eq_sum`: closed-form sum characterization of `ℓ`-ODE
  solutions (Appendix A.1, `ArXiv_ICALP.tex:307-336`).
* `linearLengthODE_closed_form`: closed-form product-sum formula for linear `ℓ`-ODE solutions
  (`ArXiv_ICALP.tex:402-409`).
* `isLengthODE1_closed_form`, `isLengthODEUp_closed_form`, `isLengthNODE_closed_form`,
  `isLength0ODE_closed_form`: exact closed-form solutions for each strict `ℓ`-ODE schema.
* `isLength2ODE_iff_isLengthNODE_two`, `isLength3ODE_iff_isLengthNODE_three`,
  `isLengthNODEStar_iff_isLengthNODE`, `isLengthNODENonStrict_iff_isLengthNODE`: exact
  equivalences among the modulo-counting ODE schemas.
-/

public section

namespace Papers.arxiv_2605_23805

/-! ### Basic arithmetic functions (Section 2, Notation) -/

/-- Binary successor `s₀(x) = 2x`. -/
@[expose] def s0 (x : ℕ) : ℕ := 2 * x

/-- Binary successor `s₁(x) = 2x + 1`. -/
@[expose] def s1 (x : ℕ) : ℕ := 2 * x + 1

/-- Binary length function `ℓ(x) = ⌈log₂(x + 1)⌉` for `x > 0` and `ℓ(0) = 0`, matching `Nat.size`.
-/
@[expose] def len (x : ℕ) : ℕ := x.size

/-- The `i`-th bit `BIT(i, x) = ⌊x / 2^i⌋ mod 2` in the binary representation of `x`. -/
@[expose] def bit (i x : ℕ) : ℕ := (x.testBit i).toNat

/-- Buss's smash function `x # y = 2^(ℓ(x) * ℓ(y))` (matching `ax13`–`ax18` in Section 4.1). -/
@[expose] def smash (x y : ℕ) : ℕ := 2 ^ (len x * len y)

/-- Left-padding function `pad(x, y) = 2^(ℓ(y)) * x`. -/
@[expose] def pad (x y : ℕ) : ℕ := 2 ^ len y * x

/-- Most-significant-part function `msp(x, y) = ⌊x / 2^y⌋`. -/
@[expose] def msp (x y : ℕ) : ℕ := x / 2 ^ y

/-- Integer sign function `sg(x) = 1` if `x > 0` and `0` otherwise. -/
@[expose] def sg (x : ℤ) : ℤ := if 0 < x then 1 else 0

/-- Complementary integer sign function `cosg(x) = 1 - sg(x)`. -/
@[expose] def cosg (x : ℤ) : ℤ := 1 - sg x

/-- Natural-number sign function `sgNat(x) = 1` if `x > 0` and `0` otherwise. -/
@[expose] def sgNat (x : ℕ) : ℕ := if 0 < x then 1 else 0

/-- Natural-number complementary sign function `cosgNat(x) = 1 - sgNat(x)`. -/
@[expose] def cosgNat (x : ℕ) : ℕ := 1 - sgNat x

/-- Greatest integer `α(k) = 2^k - 1` of binary length `k`. -/
@[expose] def alpha (k : ℕ) : ℕ := 2 ^ k - 1

/-- Prepend a head coordinate `x` to a `p`-tuple `y : Fin p → ℕ`. -/
abbrev consArg {p : ℕ} (x : ℕ) (y : Fin p → ℕ) : Fin (p + 1) → ℕ :=
  Fin.cons x y

/-! ### Basic arithmetic API lemmas -/

/-- `len 0 = 0`. -/
@[simp] theorem len_zero : len 0 = 0 := Nat.size_zero

/-- `len 1 = 1`. -/
@[simp] theorem len_one : len 1 = 1 := by decide

/-- `len x = 0` iff `x = 0`. -/
theorem len_eq_zero_iff {x : ℕ} : len x = 0 ↔ x = 0 := Nat.size_eq_zero

/-- `x < 2 ^ len x`. -/
theorem lt_two_pow_len (x : ℕ) : x < 2 ^ len x := Nat.lt_size_self x

/-- `len x ≤ k ↔ x < 2 ^ k`. -/
theorem len_le_iff_lt_two_pow {x k : ℕ} : len x ≤ k ↔ x < 2 ^ k := Nat.size_le

/-- `k < len x ↔ 2 ^ k ≤ x`. -/
theorem lt_len_iff_two_pow_le {x k : ℕ} : k < len x ↔ 2 ^ k ≤ x := Nat.lt_size

/-- For `x > 0`, `2 ^ (len x - 1) ≤ x`. -/
theorem two_pow_len_sub_one_le {x : ℕ} (hx : 0 < x) : 2 ^ (len x - 1) ≤ x := by
  have hpos : 0 < len x := Nat.pos_of_ne_zero (mt len_eq_zero_iff.mp hx.ne')
  exact lt_len_iff_two_pow_le.mp (by omega)

/-- `len` is monotone. -/
theorem len_mono {a b : ℕ} (h : a ≤ b) : len a ≤ len b := Nat.size_le_size h

/-- `len (2 ^ k) = k + 1`. -/
@[simp] theorem len_two_pow (k : ℕ) : len (2 ^ k) = k + 1 := by
  apply le_antisymm
  · rw [len_le_iff_lt_two_pow, Nat.pow_succ]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  · have h : k < len (2 ^ k) := lt_len_iff_two_pow_le.mpr le_rfl
    omega

/-- `len (alpha k) = k`. -/
@[simp] theorem len_alpha (k : ℕ) : len (alpha k) = k := by
  cases k with
  | zero => simp [alpha]
  | succ k =>
    apply le_antisymm
    · rw [len_le_iff_lt_two_pow]
      have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      simp only [alpha]
      omega
    · have h : k < len (alpha (k + 1)) := by
        rw [lt_len_iff_two_pow_le, alpha, Nat.pow_succ]
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        omega
      omega

/-- `alpha 0 = 0`. -/
@[simp] theorem alpha_zero : alpha 0 = 0 := by simp [alpha]

/-- `0 < len x` whenever `x ≠ 0`. -/
theorem len_pos_of_ne_zero {x : ℕ} (hx : x ≠ 0) : 0 < len x :=
  Nat.pos_of_ne_zero (mt len_eq_zero_iff.mp hx)

/-- The most significant bit `len x - 1` of any nonzero `x` is `true`. -/
theorem testBit_len_sub_one {x : ℕ} (hx : x ≠ 0) : x.testBit (len x - 1) = true := by
  have h1 : 2 ^ (len x - 1) ≤ x := two_pow_len_sub_one_le (Nat.pos_of_ne_zero hx)
  have h2 : x < 2 ^ len x := lt_two_pow_len x
  have hpos := len_pos_of_ne_zero hx
  have hpow : 2 ^ len x = 2 * 2 ^ (len x - 1) := by
    conv_lhs => rw [show len x = (len x - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x / 2 ^ (len x - 1) = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  simp [hdiv]

/-- `alpha (k + 1) = 2 * alpha k + 1`. -/
theorem alpha_succ (k : ℕ) : alpha (k + 1) = 2 * alpha k + 1 := by
  simp only [alpha, Nat.pow_succ]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

/-- `alpha k + 1 = 2 ^ k`. -/
theorem alpha_add_one (k : ℕ) : alpha k + 1 = 2 ^ k := by
  simp only [alpha]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

/-- For `x > 0`, `len (2 * x) = len x + 1`. -/
theorem len_two_mul {x : ℕ} (hx : x ≠ 0) : len (2 * x) = len x + 1 := by
  have hpos : 0 < x := Nat.pos_of_ne_zero hx
  apply le_antisymm
  · rw [len_le_iff_lt_two_pow, Nat.pow_succ]
    have := lt_two_pow_len x
    omega
  · have h1 := two_pow_len_sub_one_le hpos
    have hlen : 0 < len x := Nat.pos_of_ne_zero (mt len_eq_zero_iff.mp hx)
    have h2 : len x < len (2 * x) := by
      rw [lt_len_iff_two_pow_le]
      have : 2 ^ len x = 2 * 2 ^ (len x - 1) := by
        conv_lhs => rw [show len x = (len x - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    omega

/-- For `x > 0`, `len (2 * x + 1) = len x + 1`. -/
theorem len_two_mul_add_one {x : ℕ} (hx : x ≠ 0) : len (2 * x + 1) = len x + 1 := by
  have hpos : 0 < x := Nat.pos_of_ne_zero hx
  apply le_antisymm
  · rw [len_le_iff_lt_two_pow, Nat.pow_succ]
    have := lt_two_pow_len x
    omega
  · have h1 := len_two_mul hx
    have h2 : len (2 * x) ≤ len (2 * x + 1) := len_mono (by omega)
    omega

/-- For `x > 0`, `len x = len (x / 2) + 1`. -/
theorem len_eq_len_div_two_add_one {x : ℕ} (hx : x ≠ 0) : len x = len (x / 2) + 1 := by
  rcases eq_or_ne (x / 2) 0 with h | h
  · have hx1 : x = 1 := by omega
    subst hx1
    simp
  · rcases Nat.mod_two_eq_zero_or_one x with hm | hm
    · have hx2 : x = 2 * (x / 2) := by omega
      conv_lhs => rw [hx2]
      exact len_two_mul h
    · have hx2 : x = 2 * (x / 2) + 1 := by omega
      conv_lhs => rw [hx2]
      exact len_two_mul_add_one h

/-- Step difference of `len`: `len (x + 1) - len x = 1` iff `x = alpha k` for some `k`,
and `0` otherwise. -/
theorem len_succ_eq_ite (x : ℕ) :
    len (x + 1) = if x = alpha (len x) then len x + 1 else len x := by
  split_ifs with h
  · conv_lhs => rw [h]
    rw [alpha_add_one, len_two_pow]
  · apply le_antisymm
    · rw [len_le_iff_lt_two_pow]
      have hlt : x < 2 ^ len x := lt_two_pow_len x
      have hne : x ≠ 2 ^ len x - 1 := h
      omega
    · exact len_mono (Nat.le_succ x)

/-- Integer difference `(len (x + 1) : ℤ) - len x` equals `1` at `x = alpha (len x)` and `0`
otherwise. -/
theorem len_succ_sub_int (x : ℕ) :
    (len (x + 1) : ℤ) - (len x : ℤ) = if x = alpha (len x) then 1 else 0 := by
  rw [len_succ_eq_ite]
  split_ifs <;> push_cast <;> ring

/-- `bit i x ≤ 1`. -/
theorem bit_le_one (i x : ℕ) : bit i x ≤ 1 := by
  simp only [bit]
  cases x.testBit i <;> decide

/-- `bit i x = 0` or `bit i x = 1`. -/
theorem bit_eq_zero_or_one (i x : ℕ) : bit i x = 0 ∨ bit i x = 1 := by
  have := bit_le_one i x
  omega

/-- `bit i x = (x / 2 ^ i) % 2`. -/
theorem bit_eq_div_mod (i x : ℕ) : bit i x = (x / 2 ^ i) % 2 := by
  simp only [bit, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

/-- `bit i x = 1 ↔ x.testBit i = true`. -/
theorem bit_eq_one_iff {i x : ℕ} : bit i x = 1 ↔ x.testBit i = true := by
  simp only [bit]
  cases x.testBit i <;> simp

/-- `bit i x = 0 ↔ x.testBit i = false`. -/
theorem bit_eq_zero_iff {i x : ℕ} : bit i x = 0 ↔ x.testBit i = false := by
  simp only [bit]
  cases x.testBit i <;> simp

/-- `bit i x = 0` whenever `len x ≤ i`. -/
theorem bit_eq_zero_of_len_le {i x : ℕ} (h : len x ≤ i) : bit i x = 0 := by
  rw [bit_eq_div_mod]
  have hlt : x < 2 ^ i := len_le_iff_lt_two_pow.mp h
  rw [Nat.div_eq_of_lt hlt]

/-- `bit i (alpha k) = if i < k then 1 else 0`. -/
theorem bit_alpha (i k : ℕ) : bit i (alpha k) = if i < k then 1 else 0 := by
  rw [bit_eq_div_mod, alpha]
  split_ifs with h
  · have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' h.le]
    have hpos : 0 < 2 ^ (k - i) := Nat.two_pow_pos (k - i)
    have h2 : 2 ^ (k - i) ≥ 2 := by
      have : 1 ≤ k - i := by omega
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (k - i) := Nat.pow_le_pow_right (by omega) this
    have hdiv : (2 ^ k - 1) / 2 ^ i = 2 ^ (k - i) - 1 := by
      rw [hk]
      have hi : 0 < 2 ^ i := Nat.two_pow_pos i
      have hle : 2 ^ i ≤ 2 ^ i * 2 ^ (k - i) := Nat.le_mul_of_pos_right _ hpos
      have hmul : 2 ^ i * 2 ^ (k - i) - 1 = 2 ^ i * (2 ^ (k - i) - 1) + (2 ^ i - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      rw [hmul, Nat.mul_add_div hi, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv]
    have heven : 2 ∣ 2 ^ (k - i) := by
      have : k - i = (k - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact dvd_mul_left 2 _
    omega
  · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [Nat.div_eq_of_lt (by omega)]

/-- `(alpha k).testBit i = decide (i < k)`. -/
theorem testBit_alpha (i k : ℕ) : (alpha k).testBit i = decide (i < k) := by
  have h := bit_alpha i k
  rw [Bool.eq_iff_iff, ← bit_eq_one_iff, h, decide_eq_true_iff]
  split_ifs with hlt <;> simp [hlt]

/-- `smash 0 a = 1`. -/
@[simp] theorem smash_zero_left (a : ℕ) : smash 0 a = 1 := by simp [smash]

/-- `smash a 0 = 1`. -/
@[simp] theorem smash_zero_right (a : ℕ) : smash a 0 = 1 := by simp [smash]

/-- `smash a b = smash b a`. -/
theorem smash_comm (a b : ℕ) : smash a b = smash b a := by
  simp only [smash, Nat.mul_comm]

/-- `len (smash a b) = len a * len b + 1`. -/
@[simp] theorem len_smash (a b : ℕ) : len (smash a b) = len a * len b + 1 := by
  simp [smash]

/-- `smash 1 a = 2 ^ len a`. -/
@[simp] theorem smash_one_left (a : ℕ) : smash 1 a = 2 ^ len a := by
  simp [smash]

/-- `pad a 0 = a`. -/
@[simp] theorem pad_zero_right (a : ℕ) : pad a 0 = a := by simp [pad]

/-- `msp a 0 = a`. -/
@[simp] theorem msp_zero_right (a : ℕ) : msp a 0 = a := by simp [msp]

/-- `msp a (i + 1) = msp a i / 2`. -/
theorem msp_succ (a i : ℕ) : msp a (i + 1) = msp a i / 2 := by
  simp only [msp, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- `sgNat x ≤ 1`. -/
theorem sgNat_le_one (x : ℕ) : sgNat x ≤ 1 := by
  simp only [sgNat]; split_ifs <;> omega

/-- `cosgNat x ≤ 1`. -/
theorem cosgNat_le_one (x : ℕ) : cosgNat x ≤ 1 := by
  simp only [cosgNat, sgNat]; split_ifs <;> omega

/-! ### Discrete `λ`-ODEs and `ℓ`-ODEs (Section 2.1, Appendix A.1) -/

/-- A function `f : (Fin (p + 1) → ℕ) → ℤ` satisfies the `λ`-ODE
`∂f(x, y) / ∂λ = h(x, y, f(x, y))` (`ArXiv_ICALP.tex:273-293`). -/
@[expose] def IsLambdaODE {p : ℕ} (f lam : (Fin (p + 1) → ℕ) → ℤ)
    (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) : Prop :=
  ∀ (x : ℕ) (y : Fin p → ℕ),
    f (consArg (x + 1) y) =
      f (consArg x y) +
        (lam (consArg (x + 1) y) - lam (consArg x y)) * h (consArg x y) (f (consArg x y))

/-- A function `f : (Fin (p + 1) → ℕ) → ℤ` satisfies the length-ODE (`ℓ`-ODE)
`∂f(x, y) / ∂ℓ = h(x, y, f(x, y))` (`ArXiv_ICALP.tex:292`). -/
@[expose] def IsLengthODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℤ)
    (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) : Prop :=
  IsLambdaODE f (fun args => (len (args 0) : ℤ)) h

/-- Uniqueness of solutions to an `ℓ`-ODE initial value problem. -/
theorem isLengthODE_unique {p : ℕ} {f₁ f₂ : (Fin (p + 1) → ℕ) → ℤ}
    {h : (Fin (p + 1) → ℕ) → ℤ → ℤ}
    (hf₁ : IsLengthODE f₁ h) (hf₂ : IsLengthODE f₂ h)
    (h0 : ∀ y : Fin p → ℕ, f₁ (consArg 0 y) = f₂ (consArg 0 y)) :
    f₁ = f₂ := by
  funext args
  have hargs : args = consArg (args 0) (fun i => args i.succ) := by
    funext j
    refine Fin.cases rfl (fun _ => rfl) j
  rw [hargs]
  generalize args 0 = x
  generalize (fun i : Fin p => args i.succ) = y
  induction x with
  | zero => exact h0 y
  | succ x ih =>
    rw [hf₁ x y, hf₂ x y, ih]

/-- Existence and uniqueness of solutions to any `ℓ`-ODE initial value problem on `ℤ`. -/
@[expose] def lengthODESol {p : ℕ} (g : (Fin p → ℕ) → ℤ) (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) :
    (Fin (p + 1) → ℕ) → ℤ :=
  fun args =>
    let y : Fin p → ℕ := fun i => args i.succ
    Nat.rec (g y)
      (fun x prev => prev + ((len (x + 1) : ℤ) - (len x : ℤ)) * h (consArg x y) prev)
      (args 0)

/-- `lengthODESol g h` satisfies the initial condition `f(0, y) = g(y)`. -/
@[simp] theorem lengthODESol_zero {p : ℕ} (g : (Fin p → ℕ) → ℤ)
    (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) (y : Fin p → ℕ) :
    lengthODESol g h (consArg 0 y) = g y := by
  simp [lengthODESol, consArg]

/-- `lengthODESol g h` satisfies the `ℓ`-ODE. -/
theorem isLengthODE_lengthODESol {p : ℕ} (g : (Fin p → ℕ) → ℤ)
    (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) :
    IsLengthODE (lengthODESol g h) h := by
  intro x y
  simp [lengthODESol, consArg]

/-- An `ℓ`-ODE solution depends on `x` only through `len x`: `f(x, y) = f(α(ℓ(x)), y)`
(Appendix A.1, `ArXiv_ICALP.tex:324`). -/
theorem lengthODE_eq_alpha_len {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℤ}
    {h : (Fin (p + 1) → ℕ) → ℤ → ℤ} (hf : IsLengthODE f h) (x : ℕ) (y : Fin p → ℕ) :
    f (consArg x y) = f (consArg (alpha (len x)) y) := by
  have hstep : ∀ d, x + d ≤ alpha (len x) → f (consArg (x + d) y) = f (consArg x y) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hd' : x + d ≤ alpha (len x) := by omega
      have hlen_eq : len (x + d) = len x := by
        apply le_antisymm
        · exact (len_mono hd').trans_eq (len_alpha (len x))
        · exact len_mono (by omega)
      have hne : x + d ≠ alpha (len (x + d)) := by
        rw [hlen_eq]
        omega
      rw [show x + (d + 1) = (x + d) + 1 by omega, hf (x + d) y]
      change f (consArg (x + d) y) +
          ((len ((x + d) + 1) : ℤ) - (len (x + d) : ℤ)) * _ = _
      rw [len_succ_sub_int]
      simp only [hne, ↓reduceIte, zero_mul, add_zero, ih hd']
  have hle : x ≤ alpha (len x) := by
    have hlt := lt_two_pow_len x
    simp only [alpha]
    omega
  have := hstep (alpha (len x) - x) (by omega)
  rw [Nat.add_sub_cancel' hle] at this
  exact this.symm

/-- Step recurrence of an `ℓ`-ODE along `α(k)`:
`f(α(k + 1), y) = f(α(k), y) + h(α(k), y, f(α(k), y))`. -/
theorem lengthODE_alpha_succ {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℤ}
    {h : (Fin (p + 1) → ℕ) → ℤ → ℤ} (hf : IsLengthODE f h) (k : ℕ) (y : Fin p → ℕ) :
    f (consArg (alpha (k + 1)) y) =
      f (consArg (alpha k) y) + h (consArg (alpha k) y) (f (consArg (alpha k) y)) := by
  have h2pow : f (consArg (2 ^ k) y) = f (consArg (alpha (k + 1)) y) := by
    have := lengthODE_eq_alpha_len hf (2 ^ k) y
    simp only [len_two_pow] at this
    exact this
  rw [← h2pow, ← alpha_add_one k, hf (alpha k) y]
  change f (consArg (alpha k) y) +
      ((len (alpha k + 1) : ℤ) - (len (alpha k) : ℤ)) * _ = _
  rw [len_succ_sub_int, len_alpha]
  simp only [↓reduceIte, one_mul]

/-- Sum formula for an `ℓ`-ODE solution (Appendix A.1, `ArXiv_ICALP.tex:309,335`):
`f(x, y) = f(0, y) + ∑_{u=0}^{ℓ(x)-1} h(α(u), y, f(α(u), y))`. -/
theorem lengthODE_eq_sum {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℤ}
    {h : (Fin (p + 1) → ℕ) → ℤ → ℤ} (hf : IsLengthODE f h) (x : ℕ) (y : Fin p → ℕ) :
    f (consArg x y) =
      f (consArg 0 y) +
        ∑ u ∈ Finset.range (len x), h (consArg (alpha u) y) (f (consArg (alpha u) y)) := by
  rw [lengthODE_eq_alpha_len hf x y]
  generalize len x = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lengthODE_alpha_succ hf k y, Finset.sum_range_succ, ← add_assoc, ← ih]

/-- Closed-form product-sum formula for linear `ℓ`-ODEs (`ArXiv_ICALP.tex:402-409`):
if `∂f/∂ℓ = A(x, y, f(x, y)) * f(x, y) + B(x, y, f(x, y))`, then
`f(x, y) = (∏_{t=0}^{ℓ(x)-1} (1 + a t)) * f(0, y) +`
`∑_{u=0}^{ℓ(x)-1} (∏_{t=u+1}^{ℓ(x)-1} (1 + a t)) * b u`.
-/
theorem linearLengthODE_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℤ}
    {A B : (Fin (p + 1) → ℕ) → ℤ → ℤ}
    (hf : IsLengthODE f (fun args v => A args v * v + B args v)) (x : ℕ) (y : Fin p → ℕ) :
    let a : ℕ → ℤ := fun t => A (consArg (alpha t) y) (f (consArg (alpha t) y))
    let b : ℕ → ℤ := fun u => B (consArg (alpha u) y) (f (consArg (alpha u) y))
    f (consArg x y) =
      (∏ t ∈ Finset.range (len x), (1 + a t)) * f (consArg 0 y) +
        ∑ u ∈ Finset.range (len x),
          (∏ t ∈ Finset.Ico (u + 1) (len x), (1 + a t)) * b u := by
  intro a b
  rw [lengthODE_eq_alpha_len hf x y]
  generalize len x = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lengthODE_alpha_succ hf k y]
    have hstep : f (consArg (alpha k) y) + (a k * f (consArg (alpha k) y) + b k) =
        (1 + a k) * f (consArg (alpha k) y) + b k := by ring
    change f (consArg (alpha k) y) + (a k * f (consArg (alpha k) y) + b k) = _
    rw [hstep, ih, mul_add, Finset.mul_sum, Finset.prod_range_succ, Finset.sum_range_succ]
    have hlast : (∏ t ∈ Finset.Ico (k + 1) (k + 1), (1 + a t)) * b k = b k := by simp
    rw [hlast, ← mul_assoc, mul_comm (1 + a k), mul_assoc, add_assoc]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have huk : u + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hu)
    rw [Finset.prod_Ico_succ_top huk]
    ring

/-! ### `sg`-polynomial expressions and degree (Section 2.1, Appendix A.1) -/

/-- Expressions over `{+, -, ÷ 2, ×, sg}` on variables `Fin m` and integer constants
(`ArXiv_ICALP.tex:360-362`). -/
inductive SgPolyExpr (m : ℕ) where
  | const (c : ℤ)
  | var (i : Fin m)
  | add (e₁ e₂ : SgPolyExpr m)
  | sub (e₁ e₂ : SgPolyExpr m)
  | mul (e₁ e₂ : SgPolyExpr m)
  | div2 (e : SgPolyExpr m)
  | sgApp (e : SgPolyExpr m)

/-- Evaluation of a `sg`-polynomial expression on an integer assignment. -/
@[expose] def SgPolyExpr.eval {m : ℕ} (v : Fin m → ℤ) : SgPolyExpr m → ℤ
  | .const c => c
  | .var i => v i
  | .add e₁ e₂ => e₁.eval v + e₂.eval v
  | .sub e₁ e₂ => e₁.eval v - e₂.eval v
  | .mul e₁ e₂ => e₁.eval v * e₂.eval v
  | .div2 e => e.eval v / 2
  | .sgApp e => sg (e.eval v)

/-- Whether a `sg`-polynomial expression is limited (uses no multiplication `×`). -/
@[expose] def SgPolyExpr.IsLimited {m : ℕ} : SgPolyExpr m → Prop
  | .const _ => True
  | .var _ => True
  | .add e₁ e₂ => e₁.IsLimited ∧ e₂.IsLimited
  | .sub e₁ e₂ => e₁.IsLimited ∧ e₂.IsLimited
  | .mul _ _ => False
  | .div2 e => e.IsLimited
  | .sgApp e => e.IsLimited

/-- Degree `deg(S, P)` of a `sg`-polynomial expression `P` with respect to a set of variables `S`
(`ArXiv_ICALP.tex:369-382`). -/
@[expose] def SgPolyExpr.deg {m : ℕ} (S : Finset (Fin m)) : SgPolyExpr m → ℕ
  | .const _ => 0
  | .var i => if i ∈ S then 1 else 0
  | .sgApp _ => 0
  | .div2 e => e.deg S
  | .add e₁ e₂ => max (e₁.deg S) (e₂.deg S)
  | .sub e₁ e₂ => max (e₁.deg S) (e₂.deg S)
  | .mul e₁ e₂ => e₁.deg S + e₂.deg S

/-- Whether `P` is essentially constant in variable set `S` (`deg(S, P) = 0`). -/
@[expose] def SgPolyExpr.IsEssentiallyConst {m : ℕ} (S : Finset (Fin m))
    (P : SgPolyExpr m) : Prop :=
  P.deg S = 0

/-- Whether `P` is essentially linear in variable set `S` (`deg(S, P) = 1`). -/
@[expose] def SgPolyExpr.IsEssentiallyLinear {m : ℕ} (S : Finset (Fin m))
    (P : SgPolyExpr m) : Prop :=
  P.deg S = 1

/-- Linear `λ`-ODE definability (Definition `def:ODE`, `ArXiv_ICALP.tex:391-399`). -/
@[expose] def IsLinearLambdaODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℤ)
    (g : (Fin p → ℕ) → ℕ) (h lam : (Fin (p + 1) → ℕ) → ℤ)
    (P : SgPolyExpr (p + 3)) : Prop :=
  P.IsEssentiallyLinear {⟨p + 1, by omega⟩} ∧
    (∀ y : Fin p → ℕ, f (consArg 0 y) = (g y : ℤ)) ∧
    IsLambdaODE f lam (fun args v =>
      P.eval (fun j : Fin (p + 3) =>
        if hj : j.val < p + 1 then (args ⟨j.val, hj⟩ : ℤ)
        else if j.val = p + 1 then v
        else h args))

/-! ### Bounded recursion on notation (Section 2.3, `ArXiv_ICALP.tex:503-512`) -/

/-- Concatenation Recursion on Notation (`CRN`, `ArXiv_ICALP.tex:507-508`). -/
@[expose] def IsCRN {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ) (g : (Fin p → ℕ) → ℕ)
    (h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ args, h₀ args ≤ 1 ∧ h₁ args ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    (∀ x y, x ≠ 0 → f (consArg (s0 x) y) = 2 * f (consArg x y) + h₀ (consArg x y)) ∧
    (∀ x y, f (consArg (s1 x) y) = 2 * f (consArg x y) + h₁ (consArg x y))

/-- `k`-Bounded Recursion on Notation (`k`-`BRN`, `ArXiv_ICALP.tex:509`). -/
@[expose] def IsKBRN {p : ℕ} (bound : ℕ) (f : (Fin (p + 1) → ℕ) → ℕ) (g : (Fin p → ℕ) → ℕ)
    (h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ → ℕ) : Prop :=
  (∀ args, f args ≤ bound) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    (∀ x y, x ≠ 0 → f (consArg (s0 x) y) = h₀ (consArg x y) (f (consArg x y))) ∧
    (∀ x y, f (consArg (s1 x) y) = h₁ (consArg x y) (f (consArg x y)))

/-! ### Discrete `ℓ`-ODE schemas (Sections 2.3 and 3) -/

/-- Schema `ℓ-ODE₁` (`ArXiv_ICALP.tex:670-674`):
`f(0, y) = g(y)` and `∂f/∂ℓ = f(x, y) + k(x, y)` with `k : ℕ^(p+1) → {0, 1}`. -/
@[expose] def IsLengthODE1 {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ args, k args ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ)) (fun args v => v + (k args : ℤ))

/-- Schema `ℓ-ODE₂↑` (Definition `df:upODE`, `ArXiv_ICALP.tex:774-780`):
`f(0, y) = g(y)` and `∂f/∂ℓ = (2^ℓ(h(y)) - 1) * f(x, y) + h'(x, y)` with
`h(y) ≥ 1` and `ℓ(h'(x, y)) ≤ ℓ(h(y))`. -/
@[expose] def IsLengthODEUp {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g h : (Fin p → ℕ) → ℕ) (h' : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, 1 ≤ h y) ∧
    (∀ x y, len (h' (consArg x y)) ≤ len (h y)) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ))
      (fun args v => (((2 ^ len (h (fun i => args i.succ)) : ℕ) : ℤ) - 1) * v + (h' args : ℤ))

/-- Schema `ℓ-pODE` (`ArXiv_ICALP.tex:842-845`):
`f(0, y) = g(y)` and `∂f/∂ℓ = A(x, y, h(x, y)) * f + B(x, y, h(x, y))` with `A, B ≥ 1`. -/
@[expose] def IsLengthPODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ)
    (A B : SgPolyExpr (p + 2)) : Prop :=
  let evalAB := fun (E : SgPolyExpr (p + 2)) (args : Fin (p + 1) → ℕ) =>
    E.eval (fun j : Fin (p + 2) =>
      if hj : j.val < p + 1 then (args ⟨j.val, hj⟩ : ℤ) else (h args : ℤ))
  (∀ args, 1 ≤ evalAB A args ∧ 1 ≤ evalAB B args) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ)) (fun args v => evalAB A args * v + evalAB B args)

/-- Schema `ℓ-b₀ODE` (`ArXiv_ICALP.tex:848-852`):
`f(0, y) = g(y)` and `∂f/∂ℓ = -f(x, y) + K(x, y, h(x, y), sg(f(x, y)))` with `K ∈ {0, 1}`. -/
@[expose] def IsLengthB0ODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ)
    (K : (Fin (p + 1) → ℕ) → ℕ → ℤ → ℤ) : Prop :=
  (∀ args hv s, 0 ≤ K args hv s ∧ K args hv s ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ)) (fun args v => -v + K args (h args) (sg v))

/-- Schema `ℓ-bODE` (`ArXiv_ICALP.tex:856-862`):
`f(0, y) = g(y)` and `∂f/∂ℓ = -f(x, y) + B(x, y, h(x, y), f(x, y))` with `B ≥ 0`
depending on `f` only via `sg(f - c)` for finitely many constants `c`. -/
@[expose] def IsLengthBODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ)
    (m : ℕ) (cs : Fin m → ℤ) (B : (Fin (p + 1) → ℕ) → ℕ → (Fin m → ℤ) → ℤ) : Prop :=
  (∀ args hv s, 0 ≤ B args hv s) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ))
      (fun args v => -v + B args (h args) (fun j => sg (v - cs j)))

/-- Schema `ℓ-2ODE` (Definition `df:tODE`, `ArXiv_ICALP.tex:1009-1014`):
`f(0, y) = g(y)` and `∂f/∂ℓ = -2 * k(x, y) * f(x, y) + k(x, y)` with `g, k ∈ {0, 1}`. -/
@[expose] def IsLength2ODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, g y ≤ 1) ∧
    (∀ args, k args ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ))
      (fun args v => -2 * (k args : ℤ) * v + (k args : ℤ))

/-- Schema `ℓ-3ODE` (`ArXiv_ICALP.tex:1450-1455`):
`f(0, y) = g(y)` and `∂f/∂ℓ = -3 * k(x, y) * ⌊f(x, y) / 2⌋ + k(x, y)`
with `g ∈ {0, 1, 2}` and `k ∈ {0, 1}`. -/
@[expose] def IsLength3ODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, g y ≤ 2) ∧
    (∀ args, k args ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ))
      (fun args v => -3 * (k args : ℤ) * (v / 2) + (k args : ℤ))

/-- Schema `ℓ-nODE` (Definition `def:nODE`, `ArXiv_ICALP.tex:1556-1561`):
for `n > 1`, `g : ℕ^p → {0, ..., n-1}`, `k : ℕ^(p+1) → {0, 1}`,
`f(0, y) = g(y)` and `∂f/∂ℓ = -n * k(x, y) * ⌊f(x, y) / (n - 1)⌋ + k(x, y)`. -/
@[expose] def IsLengthNODE (n : ℕ) {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  1 < n ∧
    (∀ y, g y < n) ∧
    (∀ args, k args ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ))
      (fun args v => -(n : ℤ) * (k args : ℤ) * (v / ((n - 1 : ℕ) : ℤ)) + (k args : ℤ))

/-- Schema `ℓ-nODE*` (`ArXiv_ICALP.tex:1730-1739`):
for `n > 0`, `g : ℕ^p → {0, ..., n-1}`, `k : ℕ^(p+1) → {0, 1}`,
`f(0, y) = g(y)` and `∂f/∂ℓ = -n * ⌊(f(x, y) + k(x, y)) / n⌋ + k(x, y)`. -/
@[expose] def IsLengthNODEStar (n : ℕ) {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  0 < n ∧
    (∀ y, g y < n) ∧
    (∀ args, k args ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ))
      (fun args v => -(n : ℤ) * ((v + (k args : ℤ)) / (n : ℤ)) + (k args : ℤ))

/-- Non-strict counterpart of `ℓ-nODE` (Remark `remark:nonstrict`, `ArXiv_ICALP.tex:1712-1718`,
with `k : ℕ^(p+1) → {0, 1}`):
`f(0, y) = g(y)` and `∂f/∂ℓ = -n * sg(f(x, y) - (n - 2)) * k(x, y) + k(x, y)`. -/
@[expose] def IsLengthNODENonStrict (n : ℕ) {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  1 < n ∧
    (∀ y, g y < n) ∧
    (∀ args, k args ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ))
      (fun args v => -(n : ℤ) * sg (v - ((n - 2 : ℕ) : ℤ)) * (k args : ℤ) + (k args : ℤ))

/-- Schema `ℓ-0ODE` (`ArXiv_ICALP.tex:1849-1853`):
`g : ℕ^p → {0, 1}`, `k : ℕ^(p+1) → {0, 1}`, `f(0, y) = g(y)` and `∂f/∂ℓ = k(x, y)`. -/
@[expose] def IsLength0ODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, g y ≤ 1) ∧
    (∀ args, k args ≤ 1) ∧
    (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ)) (fun args _ => (k args : ℤ))

/-- Generalized `ℓ-0ODE` schema (Remark `remark:ODEzgen`, `ArXiv_ICALP.tex:1931-1933`):
`g : ℕ^p → ℕ`, `k : ℕ^(p+1) → ℕ`, `f(0, y) = g(y)` and `∂f/∂ℓ = k(x, y)`. -/
@[expose] def IsLength0ODEGen {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, f (consArg 0 y) = g y) ∧
    IsLengthODE (fun args => (f args : ℤ)) (fun args _ => (k args : ℤ))

/-! ### Closed-form solutions and schema equivalences -/

/-- Closed-form solution of `ℓ-ODE₁`:
`f(x, y) = 2^(ℓ(x)) * g(y) + ∑_{u=0}^{ℓ(x)-1} 2^(ℓ(x) - 1 - u) * k(α(u), y)`. -/
theorem isLengthODE1_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLengthODE1 f g k) (x : ℕ) (y : Fin p → ℕ) :
    f (consArg x y) =
      2 ^ len x * g y +
        ∑ u ∈ Finset.range (len x), 2 ^ (len x - 1 - u) * k (consArg (alpha u) y) := by
  have h1 := lengthODE_eq_alpha_len hf.2.2 x y
  have hf_eq : f (consArg x y) = f (consArg (alpha (len x)) y) := Int.ofNat.inj h1
  rw [hf_eq]
  generalize len x = m
  induction m with
  | zero => simp [hf.2.1]
  | succ m ih =>
    have hstep := lengthODE_alpha_succ hf.2.2 m y
    have hstep_nat : f (consArg (alpha (m + 1)) y) =
        2 * f (consArg (alpha m) y) + k (consArg (alpha m) y) := by omega
    rw [hstep_nat, ih, Finset.sum_range_succ, Nat.pow_succ]
    have hsum : 2 * ∑ u ∈ Finset.range m, 2 ^ (m - 1 - u) * k (consArg (alpha u) y) =
        ∑ u ∈ Finset.range m, 2 ^ (m - u) * k (consArg (alpha u) y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hum : u < m := Finset.mem_range.mp hu
      have he : m - u = (m - 1 - u) + 1 := by omega
      rw [he, Nat.pow_succ]
      ring
    have hsub : m + 1 - 1 - m = 0 := by omega
    have hcongr : ∑ u ∈ Finset.range m, 2 ^ (m + 1 - 1 - u) * k (consArg (alpha u) y) =
        ∑ u ∈ Finset.range m, 2 ^ (m - u) * k (consArg (alpha u) y) := by
      refine Finset.sum_congr rfl fun u _ => by simp
    rw [hcongr, hsub, Nat.pow_zero, one_mul, Nat.mul_add, hsum]
    ring

/-- Closed-form solution of `ℓ-ODE₂↑`:
`f(x, y) = 2^(ℓ(h(y)) * ℓ(x)) * g(y) + ∑_{u=0}^{ℓ(x)-1} 2^(ℓ(h(y)) * (ℓ(x) - 1 - u)) * h'(α(u), y)`.
-/
theorem isLengthODEUp_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g h : (Fin p → ℕ) → ℕ} {h' : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLengthODEUp f g h h') (x : ℕ) (y : Fin p → ℕ) :
    f (consArg x y) =
      2 ^ (len (h y) * len x) * g y +
        ∑ u ∈ Finset.range (len x),
          2 ^ (len (h y) * (len x - 1 - u)) * h' (consArg (alpha u) y) := by
  have h1 := lengthODE_eq_alpha_len hf.2.2.2 x y
  have hf_eq : f (consArg x y) = f (consArg (alpha (len x)) y) := Int.ofNat.inj h1
  rw [hf_eq]
  generalize len x = m
  induction m with
  | zero => simp [hf.2.2.1]
  | succ m ih =>
    have hstep := lengthODE_alpha_succ hf.2.2.2 m y
    have harg : (fun i : Fin p => consArg (alpha m) y i.succ) = y := rfl
    simp only [harg] at hstep
    have hstep_nat : f (consArg (alpha (m + 1)) y) =
        2 ^ len (h y) * f (consArg (alpha m) y) + h' (consArg (alpha m) y) := by
      have : ((f (consArg (alpha (m + 1)) y) : ℤ)) =
          ((2 ^ len (h y) : ℕ) : ℤ) * (f (consArg (alpha m) y) : ℤ) +
            (h' (consArg (alpha m) y) : ℤ) := by linarith
      exact_mod_cast this
    rw [hstep_nat, ih, Finset.sum_range_succ, Nat.mul_add]
    have hpow1 : 2 ^ len (h y) * (2 ^ (len (h y) * m) * g y) =
        2 ^ (len (h y) * (m + 1)) * g y := by
      rw [← mul_assoc, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    have hsum : 2 ^ len (h y) *
          ∑ u ∈ Finset.range m, 2 ^ (len (h y) * (m - 1 - u)) * h' (consArg (alpha u) y) =
        ∑ u ∈ Finset.range m, 2 ^ (len (h y) * (m + 1 - 1 - u)) * h' (consArg (alpha u) y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hum : u < m := Finset.mem_range.mp hu
      have he : len (h y) + len (h y) * (m - 1 - u) = len (h y) * (m + 1 - 1 - u) := by
        have : m + 1 - 1 - u = (m - 1 - u) + 1 := by omega
        rw [this, Nat.mul_succ, Nat.add_comm]
      rw [← mul_assoc, ← Nat.pow_add, he]
    rw [hpow1, hsum, show m + 1 - 1 - m = 0 by omega, Nat.mul_zero, Nat.pow_zero, one_mul,
      add_assoc]

/-- Exact modular step identity for `ℓ-nODE`: for `n > 1`, `v < n`, `b ≤ 1`,
`v - n * b * (v / (n - 1)) + b = (v + b) % n`. -/
theorem nODE_step_eq_mod {n v b : ℕ} (hn : 1 < n) (hv : v < n) (hb : b ≤ 1) :
    (v : ℤ) + (-(n : ℤ) * (b : ℤ) * ((v : ℤ) / ((n - 1 : ℕ) : ℤ)) + (b : ℤ)) =
      (((v + b) % n : ℕ) : ℤ) := by
  have hdiv : ((v : ℤ) / ((n - 1 : ℕ) : ℤ)) = if v = n - 1 then 1 else 0 := by
    have hnat : ((v : ℤ) / ((n - 1 : ℕ) : ℤ)) = ((v / (n - 1) : ℕ) : ℤ) := rfl
    rw [hnat]
    split_ifs with h
    · subst h
      rw [Nat.div_self (by omega)]
      rfl
    · rw [Nat.div_eq_of_lt (by omega)]
      rfl
  rw [hdiv]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · split_ifs <;> simp [Nat.mod_eq_of_lt hv]
  · split_ifs with h
    · subst h
      have hsum : n - 1 + 1 = n := by omega
      rw [hsum, Nat.mod_self]
      push_cast
      omega
    · have hlt : v + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      push_cast
      ring

/-- Closed-form solution of `ℓ-nODE` (`ArXiv_ICALP.tex:1606-1611`):
`f(x, y) = (g(y) + ∑_{u=0}^{ℓ(x)-1} k(α(u), y)) % n`. -/
theorem isLengthNODE_closed_form {n p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLengthNODE n f g k) (x : ℕ) (y : Fin p → ℕ) :
    f (consArg x y) = (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % n := by
  rcases hf with ⟨hn, hg, hk, h0, hode⟩
  have h1 := lengthODE_eq_alpha_len hode x y
  have hf_eq : f (consArg x y) = f (consArg (alpha (len x)) y) := Int.ofNat.inj h1
  rw [hf_eq]
  generalize len x = m
  induction m with
  | zero =>
    simp only [alpha_zero, h0, Finset.range_zero, Finset.sum_empty, add_zero]
    exact (Nat.mod_eq_of_lt (hg y)).symm
  | succ m ih =>
    have hstep := lengthODE_alpha_succ hode m y
    have hlt : f (consArg (alpha m) y) < n := by
      rw [ih]
      exact Nat.mod_lt _ (by omega)
    have hmod := nODE_step_eq_mod hn hlt (hk (consArg (alpha m) y))
    have hstep_nat : f (consArg (alpha (m + 1)) y) =
        (f (consArg (alpha m) y) + k (consArg (alpha m) y)) % n :=
      Int.ofNat.inj (hstep.trans hmod)
    rw [hstep_nat, ih, Finset.sum_range_succ, ← add_assoc, Nat.mod_add_mod]

/-- Range bound of `ℓ-nODE`: `f(x, y) < n` (`ArXiv_ICALP.tex:1606`). -/
theorem isLengthNODE_lt {n p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLengthNODE n f g k) (args : Fin (p + 1) → ℕ) : f args < n := by
  have hargs : args = consArg (args 0) (fun i => args i.succ) := by
    funext j; refine Fin.cases rfl (fun _ => rfl) j
  rw [hargs, isLengthNODE_closed_form hf]
  exact Nat.mod_lt _ (by have := hf.1; omega)

/-- Closed-form solution of `ℓ-0ODE` and generalized `ℓ-0ODE` (`ArXiv_ICALP.tex:1926`):
`f(x, y) = g(y) + ∑_{u=0}^{ℓ(x)-1} k(α(u), y)`. -/
theorem isLength0ODEGen_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLength0ODEGen f g k) (x : ℕ) (y : Fin p → ℕ) :
    f (consArg x y) = g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y) := by
  have hsum := lengthODE_eq_sum hf.2 x y
  change (f (consArg x y) : ℤ) = (f (consArg 0 y) : ℤ) +
    ∑ u ∈ Finset.range (len x), (k (consArg (alpha u) y) : ℤ) at hsum
  rw [hf.1] at hsum
  exact_mod_cast hsum

/-- Closed-form solution of `ℓ-0ODE`. -/
theorem isLength0ODE_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLength0ODE f g k) (x : ℕ) (y : Fin p → ℕ) :
    f (consArg x y) = g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y) :=
  isLength0ODEGen_closed_form ⟨hf.2.2.1, hf.2.2.2⟩ x y

/-- Remark `remark:ntODE` (`ArXiv_ICALP.tex:1675-1678`): `ℓ-2ODE` is the `n = 2` special case of
`ℓ-nODE`. -/
theorem isLength2ODE_iff_isLengthNODE_two {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ} :
    IsLength2ODE f g k ↔ IsLengthNODE 2 f g k := by
  constructor
  · rintro ⟨hg, hk, h0, hode⟩
    refine ⟨by omega, fun y => by have := hg y; omega, hk, h0, ?_⟩
    intro x y
    have h := hode x y
    simpa [Int.ediv_one] using h
  · rintro ⟨_, hg, hk, h0, hode⟩
    refine ⟨fun y => by have := hg y; omega, hk, h0, ?_⟩
    intro x y
    have h := hode x y
    simpa [Int.ediv_one] using h

/-- `ℓ-3ODE` is the `n = 3` special case of `ℓ-nODE`. -/
theorem isLength3ODE_iff_isLengthNODE_three {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ} :
    IsLength3ODE f g k ↔ IsLengthNODE 3 f g k := by
  constructor
  · rintro ⟨hg, hk, h0, hode⟩
    exact ⟨by omega, fun y => by have := hg y; omega, hk, h0, hode⟩
  · rintro ⟨_, hg, hk, h0, hode⟩
    exact ⟨fun y => by have := hg y; omega, hk, h0, hode⟩

/-- Equivalence of `ℓ-nODE*` and `ℓ-nODE` for every `n > 1` (`ArXiv_ICALP.tex:1763-1765`). -/
theorem isLengthNODEStar_iff_isLengthNODE {n p : ℕ} (hn : 1 < n) {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ} :
    IsLengthNODEStar n f g k ↔ IsLengthNODE n f g k := by
  have hstep_star : ∀ {v b : ℕ}, v < n → b ≤ 1 →
      (v : ℤ) + (-(n : ℤ) * (((v : ℤ) + (b : ℤ)) / (n : ℤ)) + (b : ℤ)) =
        (((v + b) % n : ℕ) : ℤ) := by
    intro v b hv hb
    have hdiv : (((v : ℤ) + (b : ℤ)) / (n : ℤ)) = (((v + b) / n : ℕ) : ℤ) := by
      norm_cast
    rw [hdiv]
    have hdm : (n : ℤ) * (((v + b) / n : ℕ) : ℤ) + (((v + b) % n : ℕ) : ℤ) =
        (v : ℤ) + (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod (v + b) n
    linarith
  constructor
  · rintro ⟨_, hg, hk, h0, hode⟩
    have hclosed : ∀ x y, f (consArg x y) =
        (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % n := by
      intro x y
      have h1 := lengthODE_eq_alpha_len hode x y
      rw [Int.ofNat.inj h1]
      generalize len x = m
      induction m with
      | zero =>
        simp only [alpha_zero, h0, Finset.range_zero, Finset.sum_empty, add_zero]
        exact (Nat.mod_eq_of_lt (hg y)).symm
      | succ m ih =>
        have hlt : f (consArg (alpha m) y) < n := by rw [ih]; exact Nat.mod_lt _ (by omega)
        have hst := lengthODE_alpha_succ hode m y
        have hm := hstep_star hlt (hk (consArg (alpha m) y))
        have hnat : f (consArg (alpha (m + 1)) y) =
            (f (consArg (alpha m) y) + k (consArg (alpha m) y)) % n := Int.ofNat.inj (hst.trans hm)
        rw [hnat, ih, Finset.sum_range_succ, ← add_assoc, Nat.mod_add_mod]
    refine ⟨hn, hg, hk, h0, ?_⟩
    intro x y
    have hlt : f (consArg x y) < n := by
      rw [hclosed x y]; exact Nat.mod_lt _ (by omega)
    have heq := hode x y
    have hdiff : ((len (x + 1) : ℤ) - (len x : ℤ)) = if x = alpha (len x) then 1 else 0 :=
      len_succ_sub_int x
    change (f (consArg (x + 1) y) : ℤ) = (f (consArg x y) : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) * _ at heq ⊢
    rw [hdiff] at heq ⊢
    split_ifs at heq ⊢
    · rw [one_mul] at heq ⊢
      rw [heq, hstep_star hlt (hk (consArg x y)), ← nODE_step_eq_mod hn hlt (hk (consArg x y))]
    · simpa using heq
  · intro hf
    rcases hf with ⟨_, hg, hk, h0, hode⟩
    refine ⟨by omega, hg, hk, h0, ?_⟩
    intro x y
    have hlt : f (consArg x y) < n := isLengthNODE_lt ⟨hn, hg, hk, h0, hode⟩ (consArg x y)
    have heq := hode x y
    have hdiff := len_succ_sub_int x
    change (f (consArg (x + 1) y) : ℤ) = (f (consArg x y) : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) * _ at heq ⊢
    rw [hdiff] at heq ⊢
    split_ifs at heq ⊢
    · rw [one_mul] at heq ⊢
      rw [heq, nODE_step_eq_mod hn hlt (hk (consArg x y)), ← hstep_star hlt (hk (consArg x y))]
    · simpa using heq

/-- Remark `remark:nonstrict` (`ArXiv_ICALP.tex:1712-1718`): for `n > 1` and `k : ℕ^(p+1) → {0, 1}`,
the non-strict schema with `c = n - 2` computes the exact same function as `ℓ-nODE`. -/
theorem isLengthNODENonStrict_iff_isLengthNODE {n p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ} :
    IsLengthNODENonStrict n f g k ↔ IsLengthNODE n f g k := by
  have hstep_ns : ∀ {v b : ℕ}, 1 < n → v < n → b ≤ 1 →
      (v : ℤ) + (-(n : ℤ) * sg ((v : ℤ) - ((n - 2 : ℕ) : ℤ)) * (b : ℤ) + (b : ℤ)) =
        (((v + b) % n : ℕ) : ℤ) := by
    intro v b hn hv hb
    have hsg : sg ((v : ℤ) - ((n - 2 : ℕ) : ℤ)) = if v = n - 1 then 1 else 0 := by
      simp only [sg]
      split_ifs with h1 h2 h2 <;> omega
    rw [hsg]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · split_ifs <;> simp [Nat.mod_eq_of_lt hv]
    · split_ifs with h
      · subst h
        have hsum : n - 1 + 1 = n := by omega
        rw [hsum, Nat.mod_self]
        push_cast
        omega
      · have hlt : v + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt]
        push_cast
        ring
  constructor
  · rintro ⟨hn, hg, hk, h0, hode⟩
    have hclosed : ∀ x y, f (consArg x y) =
        (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % n := by
      intro x y
      rw [Int.ofNat.inj (lengthODE_eq_alpha_len hode x y)]
      generalize len x = m
      induction m with
      | zero =>
        simp only [alpha_zero, h0, Finset.range_zero, Finset.sum_empty, add_zero]
        exact (Nat.mod_eq_of_lt (hg y)).symm
      | succ m ih =>
        have hlt : f (consArg (alpha m) y) < n := by rw [ih]; exact Nat.mod_lt _ (by omega)
        have hst := lengthODE_alpha_succ hode m y
        have hm := hstep_ns hn hlt (hk (consArg (alpha m) y))
        have hnat : f (consArg (alpha (m + 1)) y) =
            (f (consArg (alpha m) y) + k (consArg (alpha m) y)) % n := Int.ofNat.inj (hst.trans hm)
        rw [hnat, ih, Finset.sum_range_succ, ← add_assoc, Nat.mod_add_mod]
    refine ⟨hn, hg, hk, h0, ?_⟩
    intro x y
    have hlt : f (consArg x y) < n := by rw [hclosed x y]; exact Nat.mod_lt _ (by omega)
    have heq := hode x y
    have hdiff := len_succ_sub_int x
    change (f (consArg (x + 1) y) : ℤ) = (f (consArg x y) : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) * _ at heq ⊢
    rw [hdiff] at heq ⊢
    split_ifs at heq ⊢
    · rw [one_mul] at heq ⊢
      rw [heq, hstep_ns hn hlt (hk (consArg x y)), ← nODE_step_eq_mod hn hlt (hk (consArg x y))]
    · simpa using heq
  · rintro ⟨hn, hg, hk, h0, hode⟩
    refine ⟨hn, hg, hk, h0, ?_⟩
    intro x y
    have hlt : f (consArg x y) < n := isLengthNODE_lt ⟨hn, hg, hk, h0, hode⟩ (consArg x y)
    have heq := hode x y
    have hdiff := len_succ_sub_int x
    change (f (consArg (x + 1) y) : ℤ) = (f (consArg x y) : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) * _ at heq ⊢
    rw [hdiff] at heq ⊢
    split_ifs at heq ⊢
    · rw [one_mul] at heq ⊢
      rw [heq, nODE_step_eq_mod hn hlt (hk (consArg x y)), ← hstep_ns hn hlt (hk (consArg x y))]
    · simpa using heq

/-! ### Basic function set `ℬ₀` and ODE function algebras -/

/-- The set `ℬ₀` of basic functions `0, 1, sg, ℓ, +, -, ÷ 2, #, BIT, π^p_i`
(`ArXiv_ICALP.tex:653-660`). -/
inductive IsBasicB0 : ∀ {p : ℕ}, ((Fin p → ℕ) → ℕ) → Prop
  | zero (p : ℕ) : IsBasicB0 (p := p) (fun _ => 0)
  | one (p : ℕ) : IsBasicB0 (p := p) (fun _ => 1)
  | proj {p : ℕ} (i : Fin p) : IsBasicB0 (fun x => x i)
  | sg : IsBasicB0 (p := 1) (fun x => sgNat (x 0))
  | len : IsBasicB0 (p := 1) (fun x => len (x 0))
  | add : IsBasicB0 (p := 2) (fun x => x 0 + x 1)
  | sub : IsBasicB0 (p := 2) (fun x => x 0 - x 1)
  | div2 : IsBasicB0 (p := 1) (fun x => x 0 / 2)
  | smash : IsBasicB0 (p := 2) (fun x => smash (x 0) (x 1))
  | bit : IsBasicB0 (p := 2) (fun x => bit (x 0) (x 1))

/-- Available extra recursion/ODE schemas beyond `ℬ₀`, composition, and `ℓ-ODE₁`. -/
inductive ExtraSchema where
  /-- No extra schema (defines `ACDL`). -/
  | none
  /-- `ℓ-nODE` for a fixed modulus `n > 1`. -/
  | nODE (n : ℕ)
  /-- `ℓ-nODE*` for a fixed modulus `n > 1`. -/
  | nODEStar (n : ℕ)
  /-- Non-strict `ℓ-nODE` for a fixed modulus `n > 1` (Remark `remark:nonstrict`). -/
  | nODENonStrict (n : ℕ)
  /-- `ℓ-0ODE` with `{0, 1}`-valued `g, k`. -/
  | zeroODE
  /-- Generalized `ℓ-0ODE` with arbitrary `ℕ`-valued `g, k` (Remark `remark:ODEzgen`). -/
  | zeroODEGen
  /-- `1`-`BRN` (Clote–Takeuti). -/
  | oneBRN
  /-- `ℓ-b₀ODE` (non-strict schema for `FAC⁰[2]`). -/
  | b0ODE

/-- Closure of `ℬ₀` (plus optional extra oracle functions `O`) under composition, `ℓ-ODE₁`, and an
optional extra schema `S`. -/
inductive InODEAlg (O : ∀ p, Set ((Fin p → ℕ) → ℕ)) (S : ExtraSchema) :
    ∀ {p : ℕ}, ((Fin p → ℕ) → ℕ) → Prop
  | basic {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : IsBasicB0 f) : InODEAlg O S f
  | oracle {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : f ∈ O p) : InODEAlg O S f
  | comp {p q : ℕ} {g : (Fin q → ℕ) → ℕ} {hs : Fin q → (Fin p → ℕ) → ℕ}
      (hg : InODEAlg O S g) (hhs : ∀ j, InODEAlg O S (hs j)) :
      InODEAlg O S (fun x => g (fun j => hs j x))
  | ode1 {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
      {k : (Fin (p + 1) → ℕ) → ℕ}
      (hg : InODEAlg O S g) (hk : InODEAlg O S k) (hf : IsLengthODE1 f g k) :
      InODEAlg O S f
  | extraNODE {n p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
      {k : (Fin (p + 1) → ℕ) → ℕ}
      (hS : S = .nODE n) (hg : InODEAlg O S g) (hk : InODEAlg O S k)
      (hf : IsLengthNODE n f g k) :
      InODEAlg O S f
  | extraNODEStar {n p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
      {k : (Fin (p + 1) → ℕ) → ℕ}
      (hS : S = .nODEStar n) (hg : InODEAlg O S g) (hk : InODEAlg O S k)
      (hf : IsLengthNODEStar n f g k) :
      InODEAlg O S f
  | extraNODENonStrict {n p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
      {k : (Fin (p + 1) → ℕ) → ℕ}
      (hS : S = .nODENonStrict n) (hg : InODEAlg O S g) (hk : InODEAlg O S k)
      (hf : IsLengthNODENonStrict n f g k) :
      InODEAlg O S f
  | extra0ODE {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
      {k : (Fin (p + 1) → ℕ) → ℕ}
      (hS : S = .zeroODE) (hg : InODEAlg O S g) (hk : InODEAlg O S k)
      (hf : IsLength0ODE f g k) :
      InODEAlg O S f
  | extra0ODEGen {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
      {k : (Fin (p + 1) → ℕ) → ℕ}
      (hS : S = .zeroODEGen) (hg : InODEAlg O S g) (hk : InODEAlg O S k)
      (hf : IsLength0ODEGen f g k) :
      InODEAlg O S f

/-- Empty oracle family (uniform setting). -/
abbrev noOracles : ∀ p, Set ((Fin p → ℕ) → ℕ) := fun _ => ∅

/-- Function algebra `ACDL = [ℬ₀; ∘, ℓ-ODE₁]` (`ArXiv_ICALP.tex:680`). -/
abbrev InACDL {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg noOracles .none f

/-- Function algebra `[ℬ₀; ∘, ℓ-ODE₁, ℓ-2ODE]` (Theorem `theorem:ACCt`, `ArXiv_ICALP.tex:1122`). -/
abbrev InAlg2ODE {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg noOracles (.nODE 2) f

/-- Function algebra `[ℬ₀; ∘, ℓ-ODE₁, ℓ-3ODE]` (Lemma `lemma:3ODE`, `ArXiv_ICALP.tex:1517`). -/
abbrev InAlg3ODE {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg noOracles (.nODE 3) f

/-- Function algebra `[ℬ₀; ∘, ℓ-ODE₁, ℓ-nODE]` (Theorem `th:FACCn`, `ArXiv_ICALP.tex:1658`). -/
abbrev InAlgNODE (n : ℕ) {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg noOracles (.nODE n) f

/-- Function algebra `[ℬ₀; ∘, ℓ-ODE₁, ℓ-nODE*]` (Corollary `cor:nODE`, `ArXiv_ICALP.tex:1769`). -/
abbrev InAlgNODEStar (n : ℕ) {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg noOracles (.nODEStar n) f

/-- Function algebra closed under `ℬ₀`, composition, `ℓ-ODE₁`, and the non-strict modulo-`n`
schema (Corollary, `ArXiv_ICALP.tex:1800-1802`). -/
abbrev InAlgNODENonStrict (n : ℕ) {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg noOracles (.nODENonStrict n) f

/-- Function algebra `[ℬ₀; ∘, ℓ-ODE₁, ℓ-0ODE]` (Theorem `th:TC`, `ArXiv_ICALP.tex:1864`). -/
abbrev InAlg0ODE {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg noOracles .zeroODE f

/-- Function algebra `[ℬ₀; ∘, ℓ-ODE₁, generalized ℓ-0ODE]` (`ArXiv_ICALP.tex:1963`). -/
abbrev InAlg0ODEGen {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg noOracles .zeroODEGen f

/-- Monotonicity of `InODEAlg` when upgrading from `.none` (`ACDL`) to any schema `S` and any
oracle family `O`. -/
theorem InODEAlg.of_acdl {O : ∀ p, Set ((Fin p → ℕ) → ℕ)} {S : ExtraSchema}
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL f) : InODEAlg O S f := by
  induction hf with
  | basic hb => exact .basic hb
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact .comp ihg ihh
  | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
  | extraNODE hS => cases hS
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODE hS => cases hS
  | extra0ODEGen hS => cases hS

/-- Direct equivalence `InAlgNODEStar n f ↔ InAlgNODE n f` for `n > 1`
(part of Corollary `cor:nODE`, `ArXiv_ICALP.tex:1768-1770`). -/
theorem inAlgNODEStar_iff_inAlgNODE {n p : ℕ} (hn : 1 < n) {f : (Fin p → ℕ) → ℕ} :
    InAlgNODEStar n f ↔ InAlgNODE n f := by
  constructor
  · intro hf
    induction hf with
    | basic hb => exact .basic hb
    | oracle ho => exact False.elim ho
    | comp _ _ ihg ihh => exact .comp ihg ihh
    | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
    | extraNODEStar hS _ _ hode ihg ihk =>
      cases hS
      exact .extraNODE rfl ihg ihk ((isLengthNODEStar_iff_isLengthNODE hn).mp hode)
    | extraNODE hS => cases hS
    | extraNODENonStrict hS => cases hS
    | extra0ODE hS => cases hS
    | extra0ODEGen hS => cases hS
  · intro hf
    induction hf with
    | basic hb => exact .basic hb
    | oracle ho => exact False.elim ho
    | comp _ _ ihg ihh => exact .comp ihg ihh
    | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
    | extraNODE hS _ _ hode ihg ihk =>
      cases hS
      exact .extraNODEStar rfl ihg ihk ((isLengthNODEStar_iff_isLengthNODE hn).mpr hode)
    | extraNODEStar hS => cases hS
    | extraNODENonStrict hS => cases hS
    | extra0ODE hS => cases hS
    | extra0ODEGen hS => cases hS

/-- Direct equivalence `InAlgNODENonStrict n f ↔ InAlgNODE n f` for `n > 1`
(part of Corollary, `ArXiv_ICALP.tex:1800-1802`). -/
theorem inAlgNODENonStrict_iff_inAlgNODE {n p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    InAlgNODENonStrict n f ↔ InAlgNODE n f := by
  constructor
  · intro hf
    induction hf with
    | basic hb => exact .basic hb
    | oracle ho => exact False.elim ho
    | comp _ _ ihg ihh => exact .comp ihg ihh
    | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
    | extraNODENonStrict hS _ _ hode ihg ihk =>
      cases hS
      exact .extraNODE rfl ihg ihk (isLengthNODENonStrict_iff_isLengthNODE.mp hode)
    | extraNODE hS => cases hS
    | extraNODEStar hS => cases hS
    | extra0ODE hS => cases hS
    | extra0ODEGen hS => cases hS
  · intro hf
    induction hf with
    | basic hb => exact .basic hb
    | oracle ho => exact False.elim ho
    | comp _ _ ihg ihh => exact .comp ihg ihh
    | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
    | extraNODE hS _ _ hode ihg ihk =>
      cases hS
      exact .extraNODENonStrict rfl ihg ihk (isLengthNODENonStrict_iff_isLengthNODE.mpr hode)
    | extraNODEStar hS => cases hS
    | extraNODENonStrict hS => cases hS
    | extra0ODE hS => cases hS
    | extra0ODEGen hS => cases hS

/-- Counting bits modulo `n` (`cmodn(x, y)`), the canonical `ℓ-nODE` function with `g = 0` and
`k(x, y) = BIT(ℓ(x), y)` (`ArXiv_ICALP.tex:1089-1096, 1489-1507, 1663`). -/
@[expose] def cmodn (n : ℕ) (x y : ℕ) : ℕ :=
  (∑ u ∈ Finset.range (len x), bit u y) % n

/-- `cmodn n` satisfies `ℓ-nODE` from `g = 0` and `k(x, y) = BIT(ℓ(x), y)` for `n > 1`. -/
theorem isLengthNODE_cmodn {n : ℕ} (hn : 1 < n) :
    IsLengthNODE n (fun args : Fin 2 → ℕ => cmodn n (args 0) (args 1))
      (fun _ : Fin 1 → ℕ => 0) (fun args : Fin 2 → ℕ => bit (len (args 0)) (args 1)) := by
  refine ⟨hn, fun _ => by dsimp only; omega, fun args => bit_le_one _ _, fun y => by
    simp [cmodn, consArg], ?_⟩
  intro x y
  change (cmodn n (x + 1) (y 0) : ℤ) = (cmodn n x (y 0) : ℤ) +
    ((len (x + 1) : ℤ) - (len x : ℤ)) * _
  rw [len_succ_sub_int]
  split_ifs with h
  · rw [one_mul, cmodn, len_succ_eq_ite, ite_eq_left h, Finset.sum_range_succ]
    simp only [consArg, Fin.cons_zero, Fin.cons_one]
    have hlt : cmodn n x (y 0) < n := Nat.mod_lt _ (by omega)
    have hmod := nODE_step_eq_mod hn hlt (bit_le_one (len x) (y 0))
    rw [hmod]
    simp only [cmodn, Nat.mod_add_mod]
  · rw [zero_mul, add_zero, cmodn, cmodn, len_succ_eq_ite, ite_eq_right h]

/-- `cmodn n x x` equals the Hamming weight (popcount) of `x` modulo `n`. -/
theorem cmodn_diag (n x : ℕ) :
    cmodn n x x = (∑ u ∈ Finset.range (len x), bit u x) % n := by
  unfold cmodn; rfl

/-- `cmodn n` belongs to `InAlgNODE n` for every `n > 1`. -/
theorem cmodn_inAlgNODE {n : ℕ} (hn : 1 < n) :
    InAlgNODE n (fun args : Fin 2 → ℕ => cmodn n (args 0) (args 1)) := by
  have hg : InAlgNODE n (fun _ : Fin 1 → ℕ => 0) := .basic (.zero 1)
  have hk : InAlgNODE n (fun args : Fin 2 → ℕ => bit (len (args 0)) (args 1)) := by
    have h1 : InAlgNODE n (fun args : Fin 2 → ℕ => len (args 0)) :=
      .comp (.basic .len) (fun _ => .basic (.proj 0))
    have h2 : InAlgNODE n (fun args : Fin 2 → ℕ => args 1) := .basic (.proj 1)
    have hc := InODEAlg.comp (.basic .bit) (hs := ![fun args : Fin 2 → ℕ => len (args 0),
      fun args : Fin 2 → ℕ => args 1]) (fun j => Fin.cases h1 (fun j' => by
        rw [Subsingleton.elim j' 0]; exact h2) j)
    simpa using hc
  exact .extraNODE rfl hg hk (isLengthNODE_cmodn hn)

/-- Unary `cmodnDiag n x = cmodn n x x` belongs to `InAlgNODE n` for every `n > 1`. -/
theorem cmodn_diag_inAlgNODE {n : ℕ} (hn : 1 < n) :
    InAlgNODE n (fun args : Fin 1 → ℕ => cmodn n (args 0) (args 0)) := by
  have hc := InODEAlg.comp (cmodn_inAlgNODE hn)
    (hs := fun _ : Fin 2 => fun args : Fin 1 → ℕ => args 0) (fun _ => .basic (.proj 0))
  simpa using hc

/-- Bit-counting function `bcount(x, y) = ∑_{u=0}^{ℓ(x)-1} BIT(u, y)` (`ArXiv_ICALP.tex:1884`). -/
@[expose] def bcount (x y : ℕ) : ℕ := ∑ u ∈ Finset.range (len x), bit u y

/-- `bcount` satisfies `ℓ-0ODE` from `g = 0` and `k(x, y) = BIT(ℓ(x), y)`. -/
theorem isLength0ODE_bcount :
    IsLength0ODE (fun args : Fin 2 → ℕ => bcount (args 0) (args 1))
      (fun _ : Fin 1 → ℕ => 0) (fun args : Fin 2 → ℕ => bit (len (args 0)) (args 1)) := by
  refine ⟨fun _ => by dsimp only; omega, fun args => bit_le_one _ _, fun y => by
    simp [bcount, consArg], ?_⟩
  intro x y
  change (bcount (x + 1) (y 0) : ℤ) = (bcount x (y 0) : ℤ) +
    ((len (x + 1) : ℤ) - (len x : ℤ)) * _
  rw [len_succ_sub_int]
  split_ifs with h
  · rw [one_mul, bcount, len_succ_eq_ite, ite_eq_left h, Finset.sum_range_succ, bcount]
    simp only [consArg, Fin.cons_zero, Fin.cons_one]
    push_cast
    rfl
  · rw [zero_mul, add_zero, bcount, bcount, len_succ_eq_ite, ite_eq_right h]

/-- `bcount` belongs to `InAlg0ODE`. -/
theorem bcount_inAlg0ODE :
    InAlg0ODE (fun args : Fin 2 → ℕ => bcount (args 0) (args 1)) := by
  have hg : InAlg0ODE (fun _ : Fin 1 → ℕ => 0) := .basic (.zero 1)
  have hk : InAlg0ODE (fun args : Fin 2 → ℕ => bit (len (args 0)) (args 1)) := by
    have h1 : InAlg0ODE (fun args : Fin 2 → ℕ => len (args 0)) :=
      .comp (.basic .len) (fun _ => .basic (.proj 0))
    have h2 : InAlg0ODE (fun args : Fin 2 → ℕ => args 1) := .basic (.proj 1)
    have hc := InODEAlg.comp (.basic .bit) (hs := ![fun args : Fin 2 → ℕ => len (args 0),
      fun args : Fin 2 → ℕ => args 1]) (fun j => Fin.cases h1 (fun j' => by
        rw [Subsingleton.elim j' 0]; exact h2) j)
    simpa using hc
  exact .extra0ODE rfl hg hk isLength0ODE_bcount

/-- Example (`ArXiv_ICALP.tex:1099-1115`): for `z < 4`, `cmod2(2, z)` computes `z₀ ⊕ z₁`. -/
theorem cmod2_example (z : ℕ) :
    cmodn 2 2 z = if bit 0 z = bit 1 z then 0 else 1 := by
  have hlen2 : len 2 = 2 := by decide
  simp only [cmodn, hlen2, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rcases bit_eq_zero_or_one 0 z with h0 | h0 <;>
    rcases bit_eq_zero_or_one 1 z with h1 | h1 <;>
    simp [h0, h1]

/-- Remark `remark:2ODEbODE` (`ArXiv_ICALP.tex:1149-1151`): every `ℓ-2ODE` instance is a special
case of `ℓ-b₀ODE` with `K(x, y, h_k, s) = (1 - s) * h_k + s * (1 - h_k)`. -/
theorem isLengthB0ODE_of_isLength2ODE {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLength2ODE f g k) :
    IsLengthB0ODE f g k (fun _ hv s =>
      let b : ℤ := if hv = 0 then 0 else 1
      let s' : ℤ := if s ≤ 0 then 0 else 1
      (1 - s') * b + s' * (1 - b)) := by
  refine ⟨fun _ hv s => ?_, hf.2.2.1, ?_⟩
  · dsimp only
    split_ifs <;> omega
  · intro x y
    have hlt : f (consArg x y) < 2 :=
      isLengthNODE_lt (isLength2ODE_iff_isLengthNODE_two.mp hf) (consArg x y)
    have hk := hf.2.1 (consArg x y)
    have hode := hf.2.2.2 x y
    change (f (consArg (x + 1) y) : ℤ) = (f (consArg x y) : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) * _ at hode ⊢
    rw [hode]
    congr 2
    rcases (by omega : f (consArg x y) = 0 ∨ f (consArg x y) = 1) with hv | hv <;>
      rcases (by omega : k (consArg x y) = 0 ∨ k (consArg x y) = 1) with hk0 | hk0 <;>
      simp [hv, hk0, sg]

/-! ### Semantic Characterization Equations for Core Arithmetic Functions -/

/-- `consArg x y` is `Fin.cons x y`. -/
theorem consArg_eq_finCons {p : ℕ} (x : ℕ) (y : Fin p → ℕ) :
    consArg x y = Fin.cons x y := rfl

/-- `pad x y = 2 ^ len y * x`. -/
theorem pad_eq_mul (x y : ℕ) : pad x y = 2 ^ len y * x := rfl

/-- `msp x y = x / 2 ^ y`. -/
theorem msp_eq_div (x y : ℕ) : msp x y = x / 2 ^ y := rfl

/-- `sgNat x = if 0 < x then 1 else 0`. -/
theorem sgNat_eq_ite (x : ℕ) : sgNat x = if 0 < x then 1 else 0 := rfl

/-- `cosgNat x = 1 - sgNat x`. -/
theorem cosgNat_eq_sub (x : ℕ) : cosgNat x = 1 - sgNat x := rfl

/-- `smash x y = 2 ^ (len x * len y)`. -/
theorem smash_eq_pow (x y : ℕ) : smash x y = 2 ^ (len x * len y) := rfl

/-- `s0 x = 2 * x`. -/
theorem s0_eq_mul (x : ℕ) : s0 x = 2 * x := rfl

/-- `s1 x = 2 * x + 1`. -/
theorem s1_eq_mul_add (x : ℕ) : s1 x = 2 * x + 1 := rfl

/-- `alpha k = 2 ^ k - 1`. -/
theorem alpha_eq_pow_sub (k : ℕ) : alpha k = 2 ^ k - 1 := rfl

/-- `bcount x y = ∑ u ∈ Finset.range (len x), bit u y`. -/
theorem bcount_eq_sum (x y : ℕ) : bcount x y = ∑ u ∈ Finset.range (len x), bit u y := rfl

/-- `cmodn n x y = (∑ u ∈ Finset.range (len x), bit u y) % n`. -/
theorem cmodn_eq_sum_mod (n x y : ℕ) :
    cmodn n x y = (∑ u ∈ Finset.range (len x), bit u y) % n := rfl

/-- `bit i x = (x.testBit i).toNat`. -/
theorem bit_eq_testBit (i x : ℕ) : bit i x = (x.testBit i).toNat := rfl

end Papers.arxiv_2605_23805
