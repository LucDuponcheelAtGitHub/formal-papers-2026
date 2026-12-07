module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liubomir Chiriac and Andrei Jorza,
"Lacunary recurrences and 2-adic properties of Eisenstein series", arXiv:2605.09738
(2026-06-02), https://arxiv.org/abs/2605.09738v2. Original paper copyright (c) 2026 Liubomir
Chiriac and Andrei Jorza, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended 2-Adic Valuation and Binary Digit-Sum Lemmas

This module develops the extended $2$-adic valuation
$v_2 : \mathbb{Q} \to \mathbb{Z} \cup \{\infty\}$ (`WithTop ℤ`), power-of-two characterization
in terms of the canonical binary digit sum `Nat.popcount` ($s(n)$), successor difference
$s(n) - s(n - 1) = 1 - v_2(n)$, and the two specialized binary inequalities used throughout the
paper:
1. $s(x) + s(y) \ge 1 + v_2(N)$ whenever $N = 2x + y + 1$ is not a power of $2$;
2. $2 s(n) \ge v_2(3n + 1) + 2$ whenever $n \ge 1$ and $3n + 1$ is not a power of $2$.

## Main declarations

- `v2`, `v2_def`, `v2_zero`, `v2_of_ne_zero`, `v2_mul`, `v2_div`, `min_v2_le_v2_add`,
  `v2_add_eq_min_of_lt`, `v2_sum_ge`, `v2_sum_eq_of_unique_min`: extended $2$-adic valuation on
  $\mathbb{Q}$ taking values in `WithTop ℤ`.
- `IsPowerOfTwo`, `popcount_eq_one_iff_isPowerOfTwo`, `two_le_popcount_of_not_isPowerOfTwo`,
  `popcount_sub_one_eq`, `multiplicity_two_add_eq_min`, `multiplicity_two_lt_of_lt_two_pow`:
  power-of-two characterization and binary valuation helpers on `Nat.popcount`.
- `popcount_add_ge_one_add_multiplicity`, `alternating_binary_bound`: carry and
  alternating-binary valuation bounds.

## Source correspondence

- `EisenRecCoefv3.tex`:
  - Section 1 (line 67) & Section 2 (line 110): $2$-adic valuation $v_2$ and binary digit sum
    $s(n)$.
  - Section 3 (lines 153–158, 166, 175–178, 188, 260, 287, 312): $v_2(m!) = m - s(m)$,
    $s(m) - s(m - 1) = 1 - v_2(m)$, $s(x) + s(y) \ge 1 + v_2(2x + y + 1)$, and the
    alternating-binary estimate $2 s(n) \ge v_2(3n + 1) + 2$.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_09738

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Extended 2-Adic Valuation on $\mathbb{Q}$ -/

/-- Extended $2$-adic valuation $v_2 : \mathbb{Q} \to \mathbb{Z} \cup \{\infty\}$, sending
$0 \mapsto \top$ and nonzero $q \in \mathbb{Q}$ to `padicValRat 2 q`. -/
def v2 (q : ℚ) : WithTop ℤ :=
  if q = 0 then ⊤ else (padicValRat 2 q : WithTop ℤ)

theorem v2_def (q : ℚ) :
    v2 q = if q = 0 then ⊤ else (padicValRat 2 q : WithTop ℤ) := by
  rw [v2]

@[simp]
theorem v2_zero : v2 0 = ⊤ := by simp [v2_def]

@[simp]
theorem v2_of_ne_zero {q : ℚ} (hq : q ≠ 0) : v2 q = (padicValRat 2 q : WithTop ℤ) := by
  simp [v2_def, hq]

/-- Characterization of `v2 q = n` for an integer `n`. -/
theorem v2_eq_coe_iff {q : ℚ} {n : ℤ} : v2 q = (n : WithTop ℤ) ↔ q ≠ 0 ∧ padicValRat 2 q = n := by
  rw [v2_def]; split_ifs with hq
  · simp [hq]
  · simp [hq]

/-- Characterization of `(n : WithTop ℤ) ≤ v2 q`. -/
theorem coe_le_v2_iff {q : ℚ} {n : ℤ} : (n : WithTop ℤ) ≤ v2 q ↔ q = 0 ∨ n ≤ padicValRat 2 q := by
  rw [v2_def]; split_ifs with hq
  · simp [hq]
  · simp [hq]

/-- Characterization of `(n : WithTop ℤ) < v2 q`. -/
theorem coe_lt_v2_iff {q : ℚ} {n : ℤ} : (n : WithTop ℤ) < v2 q ↔ q = 0 ∨ n < padicValRat 2 q := by
  rw [v2_def]; split_ifs with hq
  · simp [hq]
  · simp [hq]

theorem v2_one : v2 1 = 0 := by simp

theorem v2_two : v2 2 = 1 := by
  rw [v2_of_ne_zero two_ne_zero, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.self one_lt_two]; rfl

@[simp]
theorem v2_neg (q : ℚ) : v2 (-q) = v2 q := by
  by_cases hq : q = 0
  · simp [hq]
  · simp [v2_of_ne_zero, hq, neg_ne_zero.mpr hq]

/-- Multiplicativity $v_2(x y) = v_2(x) + v_2(y)$ for all $x, y \in \mathbb{Q}$. -/
theorem v2_mul (x y : ℚ) : v2 (x * y) = v2 x + v2 y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [v2_of_ne_zero hx, v2_of_ne_zero hy, v2_of_ne_zero hxy,
    padicValRat.mul hx hy, WithTop.coe_add]

/-- Division formula for $v_2(x / y)$ when $y \neq 0$. -/
theorem v2_div (x : ℚ) {y : ℚ} (hy : y ≠ 0) :
    v2 (x / y) = v2 x + ((-padicValRat 2 y : ℤ) : WithTop ℤ) := by
  by_cases hx : x = 0
  · simp [hx]
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [v2_of_ne_zero hxy, v2_of_ne_zero hx, padicValRat.div hx hy, ← WithTop.coe_add, sub_eq_add_neg]

/-- Division formula for $v_2(x / y)$ when both $x \neq 0$ and $y \neq 0$. -/
theorem v2_div_of_ne_zero {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    v2 (x / y) = ((padicValRat 2 x - padicValRat 2 y : ℤ) : WithTop ℤ) := by
  rw [v2_of_ne_zero (div_ne_zero hx hy), padicValRat.div hx hy]

/-- Natural-number cast formula for $v_2(n)$ when $n \neq 0$. -/
theorem v2_natCast {n : ℕ} (hn : n ≠ 0) : v2 (n : ℚ) = ((multiplicity 2 n : ℤ) : WithTop ℤ) := by
  rw [v2_of_ne_zero (Nat.cast_ne_zero.mpr hn), padicValRat.of_nat]

/-- Integer cast formula for $v_2(z)$ when $z \neq 0$. -/
theorem v2_intCast {z : ℤ} (hz : z ≠ 0) :
    v2 (z : ℚ) = ((multiplicity 2 z.natAbs : ℤ) : WithTop ℤ) := by
  have hz' : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  rcases Int.natAbs_eq z with h | h
  · have hq : (z : ℚ) = ((z.natAbs : ℕ) : ℚ) := by
      conv_lhs => rw [h]
      simp
    rw [hq]; exact v2_natCast hz'
  · have hq : (z : ℚ) = -((z.natAbs : ℕ) : ℚ) := by
      conv_lhs => rw [h]
      simp
    rw [hq, v2_neg]; exact v2_natCast hz'

/-- Power formula for $v_2(x^n)$ when $x \neq 0$. -/
theorem v2_pow_of_ne_zero {x : ℚ} (hx : x ≠ 0) (n : ℕ) :
    v2 (x ^ n) = (((n : ℤ) * padicValRat 2 x : ℤ) : WithTop ℤ) := by
  rw [v2_of_ne_zero (pow_ne_zero n hx), padicValRat.pow]

/-- Power lower bound when $v_2(x) \ge m$. -/
theorem le_v2_pow {x : ℚ} {m : ℤ} (hx : (m : WithTop ℤ) ≤ v2 x) (n : ℕ) :
    (((n : ℤ) * m : ℤ) : WithTop ℤ) ≤ v2 (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, v2_mul]
    have hstep : (((n + 1 : ℕ) : ℤ) * m : ℤ) = (n : ℤ) * m + m := by push_cast; ring
    rw [hstep, WithTop.coe_add]
    exact add_le_add ih hx

/-- Ultrametric inequality $\min(v_2(x), v_2(y)) \le v_2(x + y)$ for all $x, y \in \mathbb{Q}$. -/
theorem min_v2_le_v2_add (x y : ℚ) : min (v2 x) (v2 y) ≤ v2 (x + y) := by
  by_cases hxy : x + y = 0
  · simp [hxy]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  simp only [v2_of_ne_zero hx, v2_of_ne_zero hy, v2_of_ne_zero hxy,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  exact padicValRat.min_le_padicValRat_add (p := 2) hxy

/-- Strict ultrametric triangle equality: if $v_2(x) < v_2(y)$, then $v_2(x + y) = v_2(x)$. -/
theorem v2_add_eq_min_of_lt {x y : ℚ} (h : v2 x < v2 y) : v2 (x + y) = v2 x := by
  have hx : x ≠ 0 := by intro hx0; simp [hx0] at h
  have hxy : x + y ≠ 0 := by
    intro hxy0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right hxy0
    rw [hyx, v2_neg] at h
    exact lt_irrefl _ h
  have hle1 : v2 x ≤ v2 (x + y) := by
    have hm := min_v2_le_v2_add x y
    rwa [min_eq_left h.le] at hm
  have hle2 : v2 (x + y) ≤ v2 x := by
    have h1 := min_v2_le_v2_add (x + y) (-y)
    rw [add_neg_cancel_right, v2_neg] at h1
    rcases le_total (v2 (x + y)) (v2 y) with hle | hge
    · rwa [min_eq_left hle] at h1
    · rw [min_eq_right hge] at h1
      exact absurd (lt_of_lt_of_le h h1) (lt_irrefl _)
  exact le_antisymm hle2 hle1

/-- Finite sum lower bound: if $v_2(f(i)) \ge m$ for all $i \in s$, then
$v_2(\sum_{i \in s} f(i)) \ge m$. -/
theorem v2_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℚ) {m : ℤ}
    (h : ∀ i ∈ s, (m : WithTop ℤ) ≤ v2 (f i)) :
    (m : WithTop ℤ) ≤ v2 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (le_min (h a (Finset.mem_insert_self a s)) ?_) (min_v2_le_v2_add _ _)
    exact ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)

/-- Unique-minimum sum valuation: if $i_0 \in s$ has $v_2(f(i_0)) = m$ and every other $i \in s$ has
$v_2(f(i)) > m$, then $v_2(\sum_{i \in s} f(i)) = m$. -/
theorem v2_sum_eq_of_unique_min {ι : Type*} (s : Finset ι) (f : ι → ℚ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    {m : ℤ} (hm : v2 (f i₀) = (m : WithTop ℤ))
    (hother : ∀ i ∈ s, i ≠ i₀ → (m : WithTop ℤ) < v2 (f i)) :
    v2 (∑ i ∈ s, f i) = (m : WithTop ℤ) := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  have hrest : (m : WithTop ℤ) < v2 (∑ i ∈ s.erase i₀, f i) := by
    have hge := v2_sum_ge (s.erase i₀) f (m := m + 1) fun i hi ↦ by
      have hi' := Finset.mem_erase.mp hi
      have hlt := hother i hi'.2 hi'.1
      rw [coe_lt_v2_iff] at hlt
      rw [coe_le_v2_iff]
      rcases hlt with h0 | hlt
      · exact Or.inl h0
      · exact Or.inr (by omega)
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hge
  rw [v2_add_eq_min_of_lt (hm ▸ hrest), hm]

/-! ### 2. Powers of Two and Binary Digit-Sum (`Nat.popcount`) Helpers -/

/-- Predicate asserting that $n \in \mathbb{N}$ is a power of $2$. -/
def IsPowerOfTwo (n : ℕ) : Prop :=
  ∃ m : ℕ, n = 2 ^ m

theorem isPowerOfTwo_def (n : ℕ) : IsPowerOfTwo n = ∃ m : ℕ, n = 2 ^ m := by
  rw [IsPowerOfTwo]

theorem IsPowerOfTwo.pos {n : ℕ} (h : IsPowerOfTwo n) : 1 ≤ n := by
  rcases h with ⟨m, rfl⟩; exact Nat.one_le_pow m 2 (by decide)

theorem IsPowerOfTwo.ne_zero {n : ℕ} (h : IsPowerOfTwo n) : n ≠ 0 :=
  Nat.pos_iff_ne_zero.mp h.pos

@[simp]
theorem isPowerOfTwo_two_pow (m : ℕ) : IsPowerOfTwo (2 ^ m) := ⟨m, rfl⟩

@[simp]
theorem not_isPowerOfTwo_zero : ¬ IsPowerOfTwo 0 := fun h ↦ h.ne_zero rfl

theorem IsPowerOfTwo.popcount_eq_one {n : ℕ} (h : IsPowerOfTwo n) : n.popcount = 1 :=
  Nat.popcount_eq_one_iff.mpr h

/-- For $n \in \mathbb{N}$, $s(n) = 1$ if and only if $n$ is a power of $2$. -/
theorem popcount_eq_one_iff_isPowerOfTwo {n : ℕ} : n.popcount = 1 ↔ IsPowerOfTwo n :=
  Nat.popcount_eq_one_iff

/-- Doubling preserves `IsPowerOfTwo`: $2n$ is a power of $2$ iff $n$ is a power of $2$. -/
theorem isPowerOfTwo_two_mul_iff {n : ℕ} : IsPowerOfTwo (2 * n) ↔ IsPowerOfTwo n := by
  simp only [← popcount_eq_one_iff_isPowerOfTwo, Nat.popcount_two_mul]

/-- If $n \ge 1$ is not a power of $2$, then $s(n) \ge 2$. -/
theorem two_le_popcount_of_not_isPowerOfTwo {n : ℕ} (hn : 1 ≤ n) (h2 : ¬ IsPowerOfTwo n) :
    2 ≤ n.popcount := by
  have h1 : 1 ≤ n.popcount := Nat.popcount_pos_iff.mpr hn
  have hne : n.popcount ≠ 1 := fun h ↦ h2 (popcount_eq_one_iff_isPowerOfTwo.mp h)
  omega

/-- Successor difference $s(n) - s(n - 1) = 1 - v_2(n)$ for $n \ge 1$. -/
theorem popcount_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    (n.popcount : ℤ) - ((n - 1).popcount : ℤ) = 1 - (multiplicity 2 n : ℤ) := by
  have hne0 : n ≠ 0 := by omega
  have hfac : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred hne0).symm
  have hv : multiplicity 2 n.factorial = multiplicity 2 n + multiplicity 2 (n - 1).factorial := by
    have hcast : ((multiplicity 2 n.factorial : ℤ) : WithTop ℤ) =
        (((multiplicity 2 n + multiplicity 2 (n - 1).factorial : ℕ) : ℤ) : WithTop ℤ) := by
      rw [← v2_natCast (Nat.factorial_ne_zero n), hfac, Nat.cast_mul, v2_mul,
        v2_natCast hne0, v2_natCast (Nat.factorial_ne_zero (n - 1))]
      push_cast; rfl
    exact Int.ofNat.inj (WithTop.coe_inj.mp hcast)
  have hleg1 := Nat.multiplicity_two_factorial_add_popcount n
  have hleg2 := Nat.multiplicity_two_factorial_add_popcount (n - 1)
  have h1 : multiplicity 2 n.factorial + n.popcount = n := hleg1
  have h2 : multiplicity 2 (n - 1).factorial + (n - 1).popcount = n - 1 := hleg2
  omega

/-- Ultrametric equality for `multiplicity 2 (a + b)` when $v_2(a) \neq v_2(b)$. -/
theorem multiplicity_two_add_eq_min {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hne : multiplicity 2 a ≠ multiplicity 2 b) :
    multiplicity 2 (a + b) = min (multiplicity 2 a) (multiplicity 2 b) := by
  have hcast : ((multiplicity 2 (a + b) : ℤ) : WithTop ℤ) =
      ((min (multiplicity 2 a) (multiplicity 2 b) : ℕ) : WithTop ℤ) := by
    rw [← v2_natCast (by omega : a + b ≠ 0), Nat.cast_add]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hvlt : v2 (a : ℚ) < v2 (b : ℚ) := by
        rw [v2_natCast (by omega), v2_natCast (by omega)]
        exact WithTop.coe_lt_coe.mpr (by exact_mod_cast hlt)
      rw [v2_add_eq_min_of_lt hvlt, v2_natCast (by omega), min_eq_left hlt.le]
      rfl
    · have hvgt : v2 (b : ℚ) < v2 (a : ℚ) := by
        rw [v2_natCast (by omega), v2_natCast (by omega)]
        exact WithTop.coe_lt_coe.mpr (by exact_mod_cast hgt)
      rw [add_comm, v2_add_eq_min_of_lt hvgt, v2_natCast (by omega), min_eq_right hgt.le]
      rfl
  exact Int.ofNat.inj (WithTop.coe_inj.mp hcast)

/-- Multiplicity of $2$ in $2 n$ when $1 \le n$. -/
theorem multiplicity_two_two_mul {n : ℕ} (hn : 1 ≤ n) :
    multiplicity 2 (2 * n) = multiplicity 2 n + 1 := by
  have hcast : ((multiplicity 2 (2 * n) : ℤ) : WithTop ℤ) =
      (((multiplicity 2 n + 1 : ℕ) : ℤ) : WithTop ℤ) := by
    rw [← v2_natCast (by omega : 2 * n ≠ 0), Nat.cast_mul, Nat.cast_two, v2_mul, v2_two,
      v2_natCast (by omega)]
    push_cast; rw [add_comm]
  exact Int.ofNat.inj (WithTop.coe_inj.mp hcast)

/-- Multiplicity of $2$ in $2 ^ r$ is $r$. -/
theorem multiplicity_two_two_pow (r : ℕ) : multiplicity 2 (2 ^ r) = r := by
  have hcast : ((multiplicity 2 (2 ^ r) : ℤ) : WithTop ℤ) = ((r : ℤ) : WithTop ℤ) := by
    rw [← v2_natCast (Nat.two_pow_pos r).ne', Nat.cast_pow, Nat.cast_two,
      v2_pow_of_ne_zero two_ne_zero, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      padicValRat.self one_lt_two, mul_one]
  exact Int.ofNat.inj (WithTop.coe_inj.mp hcast)

/-- If $1 \le b < 2^{r + 1}$ and $b$ is not a power of $2$, then $v_2(b) < r$. -/
theorem multiplicity_two_lt_of_lt_two_pow {b r : ℕ} (hb : 1 ≤ b) (hblt : b < 2 ^ (r + 1))
    (hb2 : ¬ IsPowerOfTwo b) :
    multiplicity 2 b < r := by
  by_contra hge
  push Not at hge
  have hdvd : 2 ^ r ∣ b := (multiplicity_dvd_iff_le (by omega : b ≠ 0)).mpr hge
  rcases hdvd with ⟨q, rfl⟩
  have hq0 : q ≠ 0 := by intro hq; simp [hq] at hb
  have hq_lt : q < 2 := by
    have hpow : 0 < 2 ^ r := Nat.two_pow_pos r
    rw [pow_succ] at hblt
    nlinarith
  have hq1 : q = 1 := by omega
  subst hq1
  exact hb2 ⟨r, by ring⟩

/-- Carry inequality: whenever $N = 2x + y + 1$ is not a power of $2$,
$s(x) + s(y) \ge 1 + v_2(N)$. -/
theorem popcount_add_ge_one_add_multiplicity {x y N : ℕ} (hN : N = 2 * x + y + 1)
    (h2 : ¬ IsPowerOfTwo N) :
    1 + multiplicity 2 N ≤ x.popcount + y.popcount := by
  have hN1 : 1 ≤ N := by omega
  have hsN : 2 ≤ N.popcount := two_le_popcount_of_not_isPowerOfTwo hN1 h2
  have hsub := popcount_sub_one_eq hN1
  have hNm1 : N - 1 = 2 * x + y := by omega
  rw [hNm1] at hsub
  have hle : (2 * x + y).popcount ≤ x.popcount + y.popcount := by
    simpa [Nat.popcount_two_mul] using Nat.popcount_add_le (2 * x) y
  omega

private lemma three_dvd_two_pow_even_sub_one (u : ℕ) : 3 ∣ 2 ^ (2 * u) - 1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 : 1 ≤ 2 ^ (2 * u) := Nat.one_le_pow _ 2 (by decide)
    have h4 : 2 ^ (2 * (u + 1)) - 1 = 4 * (2 ^ (2 * u) - 1) + 3 := by
      rw [show 2 * (u + 1) = 2 * u + 2 by omega, pow_add]; omega
    omega

private lemma three_dvd_two_pow_odd_sub_one (u : ℕ) : 3 ∣ 2 ^ (2 * u + 2) - 1 := by
  induction u with
  | zero => decide
  | succ u ih =>
    have h1 : 1 ≤ 2 ^ (2 * u + 2) := Nat.one_le_pow _ 2 (by decide)
    have h4 : 2 ^ (2 * (u + 1) + 2) - 1 = 4 * (2 ^ (2 * u + 2) - 1) + 3 := by
      rw [show 2 * (u + 1) + 2 = (2 * u + 2) + 2 by omega, pow_add]; omega
    omega

private lemma popcount_even_alt_div_three (u : ℕ) :
    ((2 ^ (2 * u) - 1) / 3).popcount = u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 : 1 ≤ 2 ^ (2 * u) := Nat.one_le_pow _ 2 (by decide)
    have h3 := three_dvd_two_pow_even_sub_one u
    have hpow : 2 ^ (2 * (u + 1)) - 1 = 4 * (2 ^ (2 * u) - 1) + 3 := by
      rw [show 2 * (u + 1) = 2 * u + 2 by omega, pow_add]; omega
    have hdiv : (2 ^ (2 * (u + 1)) - 1) / 3 = 4 * ((2 ^ (2 * u) - 1) / 3) + 1 := by omega
    rw [hdiv, show 4 * ((2 ^ (2 * u) - 1) / 3) + 1 =
      2 * (2 * ((2 ^ (2 * u) - 1) / 3)) + 1 by ring,
      Nat.popcount_two_mul_add_one, Nat.popcount_two_mul, ih]

private lemma popcount_odd_alt_div_three (u : ℕ) :
    ((2 ^ (2 * u + 2) - 1) / 3).popcount = u + 1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 : 1 ≤ 2 ^ (2 * u + 2) := Nat.one_le_pow _ 2 (by decide)
    have h3 := three_dvd_two_pow_odd_sub_one u
    have hpow : 2 ^ (2 * (u + 1) + 2) - 1 = 4 * (2 ^ (2 * u + 2) - 1) + 3 := by
      rw [show 2 * (u + 1) + 2 = (2 * u + 2) + 2 by omega, pow_add]; omega
    have hdiv : (2 ^ (2 * (u + 1) + 2) - 1) / 3 = 4 * ((2 ^ (2 * u + 2) - 1) / 3) + 1 := by omega
    rw [hdiv, show 4 * ((2 ^ (2 * u + 2) - 1) / 3) + 1 =
      2 * (2 * ((2 ^ (2 * u + 2) - 1) / 3)) + 1 by ring,
      Nat.popcount_two_mul_add_one, Nat.popcount_two_mul, ih]

/-- Base-$2$ block splitting of `Nat.popcount`: if `b < 2 ^ m`, then
`(2 ^ m * a + b).popcount = a.popcount + b.popcount`. -/
theorem popcount_two_pow_mul_add (m a b : ℕ) (hb : b < 2 ^ m) :
    (2 ^ m * a + b).popcount = a.popcount + b.popcount := by
  induction m generalizing a b with
  | zero =>
    have hb0 : b = 0 := Nat.lt_one_iff.mp (by simpa using hb)
    subst hb0; simp
  | succ m ih =>
    rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul] at hb ⊢
      rw [show 2 ^ (m + 1) * a + 2 * k = 2 * (2 ^ m * a + k) by rw [pow_succ']; ring,
        Nat.popcount_two_mul, Nat.popcount_two_mul]
      exact ih a k (by rw [pow_succ'] at hb; omega)
    · rw [show 2 ^ (m + 1) * a + (2 * k + 1) = 2 * (2 ^ m * a + k) + 1 by rw [pow_succ']; ring,
        Nat.popcount_two_mul_add_one, Nat.popcount_two_mul_add_one]
      have := ih a k (by rw [pow_succ'] at hb; omega)
      omega

/-- Alternating-binary valuation bound: for $n \ge 1$, if $3n + 1$ is not a power of $2$, then
$2 s(n) \ge v_2(3n + 1) + 2$. -/
theorem alternating_binary_bound {n : ℕ} (hn : 1 ≤ n) (h2 : ¬ IsPowerOfTwo (3 * n + 1)) :
    2 + multiplicity 2 (3 * n + 1) ≤ 2 * n.popcount := by
  set t : ℕ := multiplicity 2 (3 * n + 1)
  have hdvd : 2 ^ t ∣ 3 * n + 1 :=
    (multiplicity_dvd_iff_le (by omega : 3 * n + 1 ≠ 0)).mpr le_rfl
  let r : ℕ := if Even t then (2 ^ t - 1) / 3 else (2 ^ (t + 1) - 1) / 3
  have hr_spec : r < 2 ^ t ∧ 3 * r + 1 = if Even t then 2 ^ t else 2 ^ (t + 1) := by
    dsimp [r]
    split_ifs with hev
    · rcases hev with ⟨u, hu⟩
      have htu : t = 2 * u := by omega
      rw [htu]
      have h1 : 1 ≤ 2 ^ (2 * u) := Nat.one_le_pow _ 2 (by decide)
      have h3 := three_dvd_two_pow_even_sub_one u
      omega
    · rcases Nat.not_even_iff_odd.mp hev with ⟨u, hu⟩
      have htu : t = 2 * u + 1 := hu
      rw [htu, show 2 * u + 1 + 1 = 2 * u + 2 by omega]
      have h1 : 1 ≤ 2 ^ (2 * u + 2) := Nat.one_le_pow _ 2 (by decide)
      have h3 := three_dvd_two_pow_odd_sub_one u
      have hpow2 : 2 ^ (2 * u + 2) = 2 * 2 ^ (2 * u + 1) := by rw [pow_succ']
      omega
  have hr_popcount : t ≤ 2 * r.popcount := by
    dsimp [r]
    split_ifs with hev
    · rcases hev with ⟨u, hu⟩
      have htu : t = 2 * u := by omega
      rw [htu, popcount_even_alt_div_three]
    · rcases Nat.not_even_iff_odd.mp hev with ⟨u, hu⟩
      have htu : t = 2 * u + 1 := hu
      rw [htu, show 2 * u + 1 + 1 = 2 * u + 2 by omega, popcount_odd_alt_div_three]; omega
  have hcop : Nat.Coprime (2 ^ t) 3 := Nat.Coprime.pow_left t (by decide)
  have hd2 : 2 ^ t ∣ 3 * r + 1 := by
    rw [hr_spec.2]; split_ifs
    · exact dvd_rfl
    · exact ⟨2, by rw [pow_succ', mul_comm]⟩
  have hnr_eq : n % 2 ^ t = r := by
    rcases le_total r n with hle | hge
    · have hsub : 3 * n + 1 - (3 * r + 1) = 3 * (n - r) := by omega
      have hd3 : 2 ^ t ∣ 3 * (n - r) := hsub ▸ Nat.dvd_sub hdvd hd2
      rcases hcop.dvd_of_dvd_mul_left hd3 with ⟨q, hq⟩
      have hnr : n = 2 ^ t * q + r := by omega
      rw [hnr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_spec.1]
    · have hsub : 3 * r + 1 - (3 * n + 1) = 3 * (r - n) := by omega
      have hd3 : 2 ^ t ∣ 3 * (r - n) := hsub ▸ Nat.dvd_sub hd2 hdvd
      have hd := hcop.dvd_of_dvd_mul_left hd3
      have hrn0 : r - n = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      have hnr : n = r := by omega
      rw [hnr, Nat.mod_eq_of_lt hr_spec.1]
  have hdm := Nat.div_add_mod n (2 ^ t)
  rw [hnr_eq] at hdm
  set q : ℕ := n / 2 ^ t with hq_def
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq_eq, mul_zero, zero_add] at hdm
    rw [← hdm] at h2
    apply h2
    rw [hr_spec.2]
    split_ifs
    · exact ⟨t, rfl⟩
    · exact ⟨t + 1, rfl⟩
  have hbsn : n.popcount = q.popcount + r.popcount := by
    rw [← hdm]; exact popcount_two_pow_mul_add t q r hr_spec.1
  have hq1 : 1 ≤ q.popcount := Nat.popcount_pos_iff.mpr hq_pos
  omega

end Papers.arxiv_2605_09738

end
