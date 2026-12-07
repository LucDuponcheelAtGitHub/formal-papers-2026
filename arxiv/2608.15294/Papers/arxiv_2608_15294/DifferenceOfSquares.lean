module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Vesco, "Why Is Nicomachus'
   Identity Special?", arXiv:2608.15294 (v2), https://arxiv.org/abs/2608.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15294.OddTriangular

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference-of-Squares Route and the Special Role of Cubes

This module formalizes Section 3 of Guglielmo Vesco, *"Why Is Nicomachus' Identity Special?"*
(`arXiv:2608.15294v2`), analyzing representations of a power $n^p$ as a difference of two squares
$b^2 - a^2$ and hence as a sum of $b - a$ consecutive positive odd integers. Requiring $b - a = n$
shows that every power $n^p$ ($p \ge 2$) is a sum of $n$ consecutive odd integers, while cubes
($p = 3$) are uniquely characterized among $n > 1$ by the emergence of consecutive triangular
numbers $(a, b) = (T_{n-1}, T_n)$ whose odd blocks concatenate without gaps or overlaps.

## Main declarations

- `Papers.«arxiv-2608.15294».diffSq_to_sameParity_factor` and
  `Papers.«arxiv-2608.15294».sameParity_factor_to_diffSq`: equivalence between difference-of-squares
  representations $n^p = b^2 - a^2$ and same-parity factorizations $n^p = \ell m$.
- `Papers.«arxiv-2608.15294».powerOddLower` and `Papers.«arxiv-2608.15294».powerOddUpper`:
  the square roots $a = (n^{p-r} - n^r)/2$ and $b = (n^{p-r} + n^r)/2$ representing $n^p$ as
  $n^r$ consecutive odd integers.
- `Papers.«arxiv-2608.15294».power_eq_diff_sq_general`,
  `Papers.«arxiv-2608.15294».power_eq_oddBlockSum_general`, and
  `Papers.«arxiv-2608.15294».power_diff_sq_unique_general`: existence and uniqueness of the
  $n^r$-term consecutive-odd representation of $n^p$.
- `Papers.«arxiv-2608.15294».three_pow_five_three_odds` and
  `Papers.«arxiv-2608.15294».three_pow_five_nine_odds`: concrete representations of $3^5$ as $3$
  and $9$ consecutive odd integers.
- `Papers.«arxiv-2608.15294».power_eq_diff_sq`,
  `Papers.«arxiv-2608.15294».power_eq_oddBlockSum`, and
  `Papers.«arxiv-2608.15294».power_diff_sq_unique`: specialization $r = 1$ giving $n$ consecutive
  odd integers for every $n^p$ ($p \ge 2$).
- `Papers.«arxiv-2608.15294».cube_powerOddLower_eq_triangular_pred`,
  `Papers.«arxiv-2608.15294».cube_powerOddUpper_eq_triangular`, and
  `Papers.«arxiv-2608.15294».cube_iff_consecutive_triangular`: emergence of $(T_{n-1}, T_n)$ at
  $p = 3$ and uniqueness of $p = 3$ for $n > 1$.
- `Papers.«arxiv-2608.15294».nicomachus_blocks_contiguous`: contiguity of consecutive cubic odd
  blocks from $2T_{n-1} + 1$ to $2T_n - 1$ followed by $2T_n + 1$.

## Source correspondence

- `final_version_arxiv2.tex`, Section 3 (lines 270–536), Equations (3) and (14)–(46).
-/

namespace Papers.arxiv_2608_15294

open Finset

public section

/-! ### Difference-of-Squares and Same-Parity Factorizations (Equations (14)–(17)) -/

/-- A difference-of-squares representation $n^p = b^2 - a^2$ ($0 \le a < b$) yields a same-parity
factorization $n^p = \ell m$ with $\ell = b - a$, $m = b + a$, and $0 < \ell \le m$, with $\ell < m$
whenever $0 < a$ (Equations (14)–(16)). -/
theorem diffSq_to_sameParity_factor {n p a b : ℕ} (hab : a < b) (hsq : b ^ 2 - a ^ 2 = n ^ p) :
    0 < b - a ∧ b - a ≤ b + a ∧ (b - a) % 2 = (b + a) % 2 ∧ (b - a) * (b + a) = n ^ p := by
  have hlt : 0 < b - a := by omega
  have hle_sum : b - a ≤ b + a := by omega
  have hsum : b + a = (b - a) + 2 * a := by omega
  have hpar : (b - a) % 2 = (b + a) % 2 := by
    rw [hsum]
    omega
  have hle : a ≤ b := Nat.le_of_lt hab
  have hsq_le : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hle 2
  have hprod : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
    zify [hle, hsq_le]
    ring
  refine ⟨hlt, hle_sum, hpar, ?_⟩
  rw [hprod, hsq]

/-- Conversely, a factorization $n^p = \ell m$ with $0 < \ell \le m$ and $\ell \equiv m \pmod 2$
produces $a = (m - \ell)/2$ and $b = (m + \ell)/2$ satisfying $b - a = \ell$, $b + a = m$, and
$b^2 - a^2 = n^p$ (Equation (17)). -/
theorem sameParity_factor_to_diffSq {n p ℓ m : ℕ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hpar : ℓ % 2 = m % 2) (hprod : ℓ * m = n ^ p) :
    (m - ℓ) / 2 ≤ (m + ℓ) / 2 ∧
      (m + ℓ) / 2 - (m - ℓ) / 2 = ℓ ∧
      (m + ℓ) / 2 + (m - ℓ) / 2 = m ∧
      ((m + ℓ) / 2) ^ 2 - ((m - ℓ) / 2) ^ 2 = n ^ p := by
  have hpos : 0 < m + ℓ := by omega
  have hab : (m - ℓ) / 2 ≤ (m + ℓ) / 2 := by omega
  have hsub : (m + ℓ) / 2 - (m - ℓ) / 2 = ℓ := by omega
  have hadd : (m + ℓ) / 2 + (m - ℓ) / 2 = m := by omega
  have hsq_le : ((m - ℓ) / 2) ^ 2 ≤ ((m + ℓ) / 2) ^ 2 := Nat.pow_le_pow_left hab 2
  have hdiff : ((m + ℓ) / 2) ^ 2 - ((m - ℓ) / 2) ^ 2 =
      ((m + ℓ) / 2 - (m - ℓ) / 2) * ((m + ℓ) / 2 + (m - ℓ) / 2) := by
    zify [hab, hsq_le]
    ring
  refine ⟨hab, hsub, hadd, ?_⟩
  rw [hdiff, hsub, hadd, hprod]

/-- Strict inequality $a < b$ in the same-parity factorization correspondence when $\ell < m$
(Equations (14) and (17)). -/
theorem sameParity_factor_to_diffSq_strict {n p ℓ m : ℕ} (hℓ : 0 < ℓ) (hℓm : ℓ < m)
    (hpar : ℓ % 2 = m % 2) (hprod : ℓ * m = n ^ p) :
    (m - ℓ) / 2 < (m + ℓ) / 2 ∧
      ((m + ℓ) / 2) ^ 2 - ((m - ℓ) / 2) ^ 2 = n ^ p := by
  have h := sameParity_factor_to_diffSq hℓ (Nat.le_of_lt hℓm) hpar hprod
  exact ⟨by omega, h.2.2.2⟩

/-! ### General $n^r$-Term Consecutive-Odd Representation of $n^p$ (Equations (38)–(46)) -/

/-- Lower square root $a = (n^{p - r} - n^r) / 2$ for representing $n^p$ as $n^r$ consecutive
odd integers (Equation (41)). -/
@[expose] def powerOddLower (n p r : ℕ) : ℕ := (n ^ (p - r) - n ^ r) / 2

/-- Upper square root $b = (n^{p - r} + n^r) / 2$ for representing $n^p$ as $n^r$ consecutive
odd integers (Equation (41)). -/
@[expose] def powerOddUpper (n p r : ℕ) : ℕ := (n ^ (p - r) + n ^ r) / 2

/-- Unfolding lemma for `powerOddLower`. -/
theorem powerOddLower_def (n p r : ℕ) :
    powerOddLower n p r = (n ^ (p - r) - n ^ r) / 2 := rfl

/-- Unfolding lemma for `powerOddUpper`. -/
theorem powerOddUpper_def (n p r : ℕ) :
    powerOddUpper n p r = (n ^ (p - r) + n ^ r) / 2 := rfl

private theorem pow_mod_two {n k : ℕ} (hk : 1 ≤ k) : n ^ k % 2 = n % 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih (by omega)
    have hmod : (n ^ (m + 1) * n) % 2 = ((n ^ (m + 1) % 2) * (n % 2)) % 2 :=
      Nat.mul_mod (n ^ (m + 1)) n 2
    rw [pow_succ, hmod, hih]
    rcases Nat.even_or_odd n with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have h1 : (c + c) % 2 = 0 := by omega
      rw [h1]
    · have h1 : (2 * c + 1) % 2 = 1 := by omega
      rw [h1]

/-- For $1 \le r \le \lfloor p / 2 \rfloor$, $n^{p-r} - n^r$ is even. -/
theorem two_dvd_pow_sub_pow {n p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p / 2) :
    2 ∣ n ^ (p - r) - n ^ r := by
  have h1 := pow_mod_two (n := n) hr
  have h2 := pow_mod_two (n := n) (k := p - r) (by omega)
  omega

/-- For $1 \le r \le \lfloor p / 2 \rfloor$, $n^{p-r} + n^r$ is even. -/
theorem two_dvd_pow_add_pow {n p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p / 2) :
    2 ∣ n ^ (p - r) + n ^ r := by
  have h1 := pow_mod_two (n := n) hr
  have h2 := pow_mod_two (n := n) (k := p - r) (by omega)
  omega

/-- For $n \ge 1$ and $1 \le r \le \lfloor p / 2 \rfloor$, `powerOddLower n p r` is strictly
less than `powerOddUpper n p r`. -/
theorem powerOddLower_lt_powerOddUpper {n p r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrp : r ≤ p / 2) :
    powerOddLower n p r < powerOddUpper n p r := by
  have hle : n ^ r ≤ n ^ (p - r) := Nat.pow_le_pow_right hn (by omega)
  have hpos : 0 < n ^ r := Nat.pow_pos (by omega)
  have hsub := two_dvd_pow_sub_pow (n := n) hr hrp
  have hadd := two_dvd_pow_add_pow (n := n) hr hrp
  rw [powerOddLower_def, powerOddUpper_def]
  omega

/-- The difference `powerOddUpper n p r - powerOddLower n p r` equals $n^r$ (Equation (38)). -/
theorem powerOddUpper_sub_lower {n p r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrp : r ≤ p / 2) :
    powerOddUpper n p r - powerOddLower n p r = n ^ r := by
  have hle : n ^ r ≤ n ^ (p - r) := Nat.pow_le_pow_right hn (by omega)
  have hsub := two_dvd_pow_sub_pow (n := n) hr hrp
  have hadd := two_dvd_pow_add_pow (n := n) hr hrp
  rw [powerOddUpper_def, powerOddLower_def]
  omega

/-- The sum `powerOddUpper n p r + powerOddLower n p r` equals $n^{p - r}$ (Equation (40)). -/
theorem powerOddUpper_add_lower {n p r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrp : r ≤ p / 2) :
    powerOddUpper n p r + powerOddLower n p r = n ^ (p - r) := by
  have hle : n ^ r ≤ n ^ (p - r) := Nat.pow_le_pow_right hn (by omega)
  have hsub := two_dvd_pow_sub_pow (n := n) hr hrp
  have hadd := two_dvd_pow_add_pow (n := n) hr hrp
  rw [powerOddUpper_def, powerOddLower_def]
  omega

private theorem pow_eq_pow_mul_pow_sub {n p r : ℕ} (hrp : r ≤ p) :
    n ^ p = n ^ r * n ^ (p - r) := by
  rw [← pow_add, Nat.add_sub_of_le hrp]

/-- Difference-of-squares representation $n^p = b^2 - a^2$ with $n^r$ consecutive odd integers
for $n \ge 1$ and $1 \le r \le \lfloor p / 2 \rfloor$ (Equation (42)). -/
theorem power_eq_diff_sq_general {n p r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrp : r ≤ p / 2) :
    (powerOddUpper n p r) ^ 2 - (powerOddLower n p r) ^ 2 = n ^ p := by
  have hle : powerOddLower n p r ≤ powerOddUpper n p r :=
    Nat.le_of_lt (powerOddLower_lt_powerOddUpper hn hr hrp)
  have hsq_le : (powerOddLower n p r) ^ 2 ≤ (powerOddUpper n p r) ^ 2 :=
    Nat.pow_le_pow_left hle 2
  have hdiff : (powerOddUpper n p r) ^ 2 - (powerOddLower n p r) ^ 2 =
      (powerOddUpper n p r - powerOddLower n p r) *
        (powerOddUpper n p r + powerOddLower n p r) := by
    zify [hle, hsq_le]
    ring
  rw [hdiff, powerOddUpper_sub_lower hn hr hrp, powerOddUpper_add_lower hn hr hrp,
    ← pow_eq_pow_mul_pow_sub (by omega)]

/-- Every power $n^p$ ($n \ge 1$, $1 \le r \le \lfloor p / 2 \rfloor$) is the sum of $n^r$
consecutive positive odd integers (Equation (43)). -/
theorem power_eq_oddBlockSum_general {n p r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrp : r ≤ p / 2) :
    oddBlockSum (powerOddLower n p r) (powerOddUpper n p r) = n ^ p ∧
      (Icc (powerOddLower n p r + 1) (powerOddUpper n p r)).card = n ^ r := by
  have hle : powerOddLower n p r ≤ powerOddUpper n p r :=
    Nat.le_of_lt (powerOddLower_lt_powerOddUpper hn hr hrp)
  refine ⟨?_, ?_⟩
  · rw [oddBlockSum_eq_sub_sq hle, power_eq_diff_sq_general hn hr hrp]
  · rw [oddBlockSum_card hle, powerOddUpper_sub_lower hn hr hrp]

/-- Uniqueness of the difference-of-squares pair $(a, b)$ satisfying $b^2 - a^2 = n^p$ and
$b - a = n^r$ (Equations (38)–(41)). -/
theorem power_diff_sq_unique_general {n p r a b : ℕ} (hn : 1 ≤ n) (hrp : r ≤ p)
    (hab : a < b) (hsq : b ^ 2 - a ^ 2 = n ^ p) (hdiff : b - a = n ^ r) :
    a = powerOddLower n p r ∧ b = powerOddUpper n p r := by
  have hle : a ≤ b := Nat.le_of_lt hab
  have hsq_le : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hle 2
  have hprod : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
    zify [hle, hsq_le]
    ring
  have hmul : n ^ r * (b + a) = n ^ r * n ^ (p - r) := by
    calc
      n ^ r * (b + a) = (b - a) * (b + a) := by rw [hdiff]
      _ = b ^ 2 - a ^ 2 := hprod
      _ = n ^ p := hsq
      _ = n ^ r * n ^ (p - r) := pow_eq_pow_mul_pow_sub hrp
  have hpos : 0 < n ^ r := Nat.pow_pos (by omega)
  have hsum : b + a = n ^ (p - r) := Nat.mul_left_cancel hpos hmul
  rw [powerOddLower_def, powerOddUpper_def]
  omega

/-- Concrete representation $3^5 = 79 + 81 + 83$ using $3 = 3^1$ consecutive odd integers
(Equation (45)). -/
theorem three_pow_five_three_odds :
    oddBlockSum (powerOddLower 3 5 1) (powerOddUpper 3 5 1) = 3 ^ 5 ∧
      powerOddLower 3 5 1 = 39 ∧ powerOddUpper 3 5 1 = 42 := by
  decide

/-- Concrete representation $3^5 = 19 + 21 + 23 + 25 + 27 + 29 + 31 + 33 + 35$ using $9 = 3^2$
consecutive odd integers (Equation (46)). -/
theorem three_pow_five_nine_odds :
    oddBlockSum (powerOddLower 3 5 2) (powerOddUpper 3 5 2) = 3 ^ 5 ∧
      powerOddLower 3 5 2 = 9 ∧ powerOddUpper 3 5 2 = 18 := by
  decide

/-! ### Specialization $r = 1$ and Characterization of Cubes (Equations (3), (21)–(37)) -/

/-- Closed form of the lower square root for $r = 1$: $a = (n^{p-1} - n)/2$ (Equation (23)). -/
theorem powerOddLower_one (n p : ℕ) :
    powerOddLower n p 1 = (n ^ (p - 1) - n) / 2 := by
  rw [powerOddLower_def, pow_one]

/-- Closed form of the upper square root for $r = 1$: $b = (n^{p-1} + n)/2$ (Equation (23)). -/
theorem powerOddUpper_one (n p : ℕ) :
    powerOddUpper n p 1 = (n ^ (p - 1) + n) / 2 := by
  rw [powerOddUpper_def, pow_one]

/-- Every power $n^p$ ($n \ge 1$, $p \ge 2$) is a difference of two squares whose roots differ by
$n$ (Equation (24)). -/
theorem power_eq_diff_sq {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    (powerOddUpper n p 1) ^ 2 - (powerOddLower n p 1) ^ 2 = n ^ p :=
  power_eq_diff_sq_general hn le_rfl (by omega)

/-- Every power $n^p$ ($n \ge 1$, $p \ge 2$) is the sum of $n$ consecutive positive odd integers
(Equation (25)). -/
theorem power_eq_oddBlockSum {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    oddBlockSum (powerOddLower n p 1) (powerOddUpper n p 1) = n ^ p ∧
      powerOddUpper n p 1 - powerOddLower n p 1 = n := by
  refine ⟨(power_eq_oddBlockSum_general hn le_rfl (by omega)).1, ?_⟩
  simpa using powerOddUpper_sub_lower hn le_rfl (by omega)

/-- Uniqueness of the difference-of-squares pair $(a, b)$ satisfying $b^2 - a^2 = n^p$ and
$b - a = n$ (Equations (21)–(23)). -/
theorem power_diff_sq_unique {n p a b : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hab : a < b) (hsq : b ^ 2 - a ^ 2 = n ^ p) (hdiff : b - a = n) :
    a = powerOddLower n p 1 ∧ b = powerOddUpper n p 1 :=
  power_diff_sq_unique_general hn hp hab hsq (by simpa using hdiff)

/-- At $p = 3$, the lower square root $(n^2 - n)/2$ equals $T_{n-1}$ (Equation (26)). -/
theorem cube_powerOddLower_eq_triangular_pred (n : ℕ) :
    powerOddLower n 3 1 = triangular (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [powerOddLower_def, triangular_def]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h : (k + 1) ^ (3 - 1) - (k + 1) ^ 1 = (k + 1 - 1) * ((k + 1 - 1) + 1) := by
      have hsq : (k + 1) ^ 2 = k * (k + 1) + (k + 1) := by ring
      simp [hsq]
    rw [powerOddLower_def, triangular_def, h]

/-- At $p = 3$, the upper square root $(n^2 + n)/2$ equals $T_n$ (Equation (27)). -/
theorem cube_powerOddUpper_eq_triangular (n : ℕ) :
    powerOddUpper n 3 1 = triangular n := by
  have h : n ^ (3 - 1) + n ^ 1 = n * (n + 1) := by
    simp
    ring
  rw [powerOddUpper_def, triangular_def, h]

/-- Emergence of $n^3 = T_n^2 - T_{n-1}^2$ from the $r = 1$ difference-of-squares construction
(Equations (3) and (28)). -/
theorem cube_eq_triangular_diff_sq (n : ℕ) :
    n ^ 3 = (triangular n) ^ 2 - (triangular (n - 1)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← cube_powerOddUpper_eq_triangular, ← cube_powerOddLower_eq_triangular_pred,
      power_eq_diff_sq hn (by omega)]

/-- For $n > 1$ and $p \ge 2$, the upper square root `powerOddUpper n p 1` equals $T_n$ if and
only if $p = 3$ (Equations (31)–(34)). -/
theorem powerOddUpper_eq_triangular_iff {n p : ℕ} (hn : 1 < n) (hp : 2 ≤ p) :
    powerOddUpper n p 1 = triangular n ↔ p = 3 := by
  constructor
  · intro h
    have hdvd : 2 ∣ n ^ (p - 1) + n := by
      simpa using two_dvd_pow_add_pow (n := n) (p := p) (r := 1) le_rfl (by omega)
    have htri := two_mul_triangular n
    rw [powerOddUpper_def, pow_one] at h
    have hpow_eq : n ^ (p - 1) = n ^ 2 := by
      have hmul2 : n ^ (p - 1) + n = n * (n + 1) := by omega
      have hsq : n * (n + 1) = n ^ 2 + n := by ring
      omega
    have hexp : p - 1 = 2 := Nat.pow_right_injective hn hpow_eq
    omega
  · rintro rfl
    exact cube_powerOddUpper_eq_triangular n

/-- Characterization of cubes: for $n > 1$ and $p \ge 2$, the $n$-term difference-of-squares
construction yields consecutive triangular numbers $(a, b) = (T_{n-1}, T_n)$ if and only if
$p = 3$ (Equations (29)–(34)). -/
theorem cube_iff_consecutive_triangular {n p : ℕ} (hn : 1 < n) (hp : 2 ≤ p) :
    (powerOddLower n p 1 = triangular (n - 1) ∧ powerOddUpper n p 1 = triangular n) ↔ p = 3 := by
  constructor
  · intro ⟨_, hU⟩
    exact (powerOddUpper_eq_triangular_iff hn hp).mp hU
  · rintro rfl
    exact ⟨cube_powerOddLower_eq_triangular_pred n, cube_powerOddUpper_eq_triangular n⟩

/-- Contiguity of Nicomachus' cubic odd blocks: at $p = 3$ and $n \ge 1$, the odd block for $n^3$
coincides with `nicomachusOddBlock n`, starts at $2T_{n-1} + 1$, ends at $2T_n - 1$, and is
immediately followed by the first term $2T_n + 1$ of block $n + 1$ without gaps or overlaps
(Equations (35)–(37)). -/
theorem nicomachus_blocks_contiguous {n : ℕ} (hn : 1 ≤ n) :
    oddBlockSum (powerOddLower n 3 1) (powerOddUpper n 3 1) = nicomachusOddBlock n ∧
      2 * (powerOddLower n 3 1 + 1) - 1 = 2 * triangular (n - 1) + 1 ∧
      2 * (powerOddUpper n 3 1) - 1 = 2 * triangular n - 1 ∧
      2 * (powerOddLower (n + 1) 3 1 + 1) - 1 = 2 * triangular n + 1 ∧
      2 * (powerOddLower (n + 1) 3 1 + 1) - 1 = (2 * (powerOddUpper n 3 1) - 1) + 2 := by
  have htri_pos : 1 ≤ triangular n := by
    have h1 : triangular 1 ≤ triangular n := triangular_mono hn
    simpa using h1
  rw [cube_powerOddLower_eq_triangular_pred, cube_powerOddUpper_eq_triangular,
    cube_powerOddLower_eq_triangular_pred, Nat.add_sub_cancel_right, nicomachusOddBlock_def]
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩ <;> omega

end

end Papers.arxiv_2608_15294
