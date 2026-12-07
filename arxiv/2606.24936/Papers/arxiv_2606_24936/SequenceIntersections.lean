module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "A
   Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number
   Sequences", arXiv:2606.24936 (v1), https://arxiv.org/abs/2606.24936v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24936.Sequences

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Pairwise Intersections of Fibonacci, Lucas, Leonardo, and Jacobsthal Sequences

This module formalizes Section 2 of Karagöz and Özgür (`arXiv:2606.24936v1`), proving
Theorems 2.1--2.5 and Corollary 2.1 over the standard Lean axioms:
- `Papers.arxiv_2606_24936.leonardo_ne_fib` (Theorem 2.1): $\mathcal{L}_k \ne F_n$
  ($k > 3$, $n > 5$).
- `Papers.arxiv_2606_24936.leonardo_ne_lucas` (Theorem 2.2): $\mathcal{L}_k \ne L_m$ ($k, m > 2$).
- `Papers.arxiv_2606_24936.leonardo_eq_jacobsthal_iff` (Theorem 2.3): $\mathcal{L}_n = J_m$
  ($n, m \ge 2$).
- `Papers.arxiv_2606_24936.fib_eq_jacobsthal_iff` (Theorem 2.4): $F_k = J_r$ in $\mathbb{N}$.
- `Papers.arxiv_2606_24936.lucas_eq_jacobsthal_iff` (Theorem 2.5): $L_k = J_r$ in $\mathbb{N}$.
- `Papers.arxiv_2606_24936.fib_ne_lucas_of_ge` and
  `Papers.arxiv_2606_24936.sequences_pairwise_distinct` (Corollary 2.1).

## Source correspondence

`Karagoz-Ozgur.tex`: Theorems 2.1--2.5 and Corollary 2.1 (Eq. (2.1)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24936

/-! ### Modular recurrence evaluators and Pisano periodicity -/

private def stepModIter (M : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n + 1, p => stepModIter M n (p.2, (p.1 + p.2) % M)

private lemma stepModIter_succ_right (M n : ℕ) (p : ℕ × ℕ) :
    stepModIter M (n + 1) p =
      ((stepModIter M n p).2, ((stepModIter M n p).1 + (stepModIter M n p).2) % M) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih (p.2, (p.1 + p.2) % M)

private lemma stepModIter_add (M a b : ℕ) (p : ℕ × ℕ) :
    stepModIter M (a + b) p = stepModIter M a (stepModIter M b p) := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    exact ih (p.2, (p.1 + p.2) % M)

private lemma stepModIter_periodic {M P : ℕ} (p : ℕ × ℕ)
    (hP : stepModIter M P p = p) (k : ℕ) :
    stepModIter M k p = stepModIter M (k % P) p := by
  have hmul : ∀ q : ℕ, stepModIter M (P * q) p = p := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Nat.add_comm, stepModIter_add, ih, hP]
  conv_lhs => rw [← Nat.mod_add_div k P]
  rw [stepModIter_add, hmul]

private def stepMaskIter (mask : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n + 1, p => stepMaskIter mask n (p.2, (p.1 + p.2) &&& mask)

private lemma stepMaskIter_add (mask a b : ℕ) (p : ℕ × ℕ) :
    stepMaskIter mask (a + b) p = stepMaskIter mask a (stepMaskIter mask b p) := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    exact ih (p.2, (p.1 + p.2) &&& mask)

private def stepMask16Iter (mask : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | q + 1, p => stepMask16Iter mask q (stepMaskIter mask 16 p)

private lemma stepMask16Iter_eq (mask q : ℕ) (p : ℕ × ℕ) :
    stepMask16Iter mask q p = stepMaskIter mask (16 * q) p := by
  induction q generalizing p with
  | zero => rfl
  | succ q ih =>
    rw [stepMask16Iter, ih (stepMaskIter mask 16 p), ← stepMaskIter_add,
      show 16 * q + 16 = 16 * (q + 1) by omega]

private def fastMaskMod (mask n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  stepMask16Iter mask (n / 16) (stepMaskIter mask (n % 16) p)

private lemma fastMaskMod_eq_stepModIter (k n : ℕ) (p : ℕ × ℕ) :
    fastMaskMod (2 ^ k - 1) n p = stepModIter (2 ^ k) n p := by
  have hdecomp : 16 * (n / 16) + n % 16 = n := by omega
  rw [fastMaskMod, stepMask16Iter_eq, ← stepMaskIter_add, hdecomp]
  clear hdecomp
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [stepMaskIter, stepModIter, Nat.and_two_pow_sub_one_eq_mod]
    exact ih (p.2, (p.1 + p.2) % 2 ^ k)

private def pow2Mod (M : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | n + 1 => (2 * pow2Mod M n) % M

private lemma pow2Mod_eq (M n : ℕ) : pow2Mod M n = 2 ^ n % M := by
  induction n with
  | zero => simp [pow2Mod]
  | succ n ih => simp only [pow2Mod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod]

private def pow2Mod32Iter (M : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | q + 1, acc => pow2Mod32Iter M q ((acc * pow2Mod M 32) % M)

private lemma pow2Mod32Iter_eq (M q acc : ℕ) :
    pow2Mod32Iter M q (acc % M) = (acc * (2 ^ 32) ^ q) % M := by
  induction q generalizing acc with
  | zero => simp [pow2Mod32Iter]
  | succ q ih =>
    have hstep : ((acc % M) * pow2Mod M 32) % M = (acc * 2 ^ 32) % M := by
      rw [pow2Mod_eq, ← Nat.mul_mod]
    calc pow2Mod32Iter M (q + 1) (acc % M)
        = pow2Mod32Iter M q ((acc * 2 ^ 32) % M) := by rw [pow2Mod32Iter, hstep]
      _ = ((acc * 2 ^ 32) * (2 ^ 32) ^ q) % M := ih (acc * 2 ^ 32)
      _ = (acc * (2 ^ 32) ^ (q + 1)) % M := by rw [pow_succ' (2 ^ 32), ← mul_assoc]

private def fastPow2Mod (M n : ℕ) : ℕ :=
  pow2Mod32Iter M (n / 32) (pow2Mod M (n % 32))

private lemma fastPow2Mod_eq (M n : ℕ) : fastPow2Mod M n = 2 ^ n % M := by
  have hdecomp : n % 32 + 32 * (n / 32) = n := by omega
  have hmod : pow2Mod M (n % 32) % M = pow2Mod M (n % 32) := by
    rw [pow2Mod_eq, Nat.mod_mod]
  rw [fastPow2Mod, ← hmod, pow2Mod32Iter_eq, pow2Mod_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    ← pow_mul, ← pow_add, hdecomp]

private lemma fib_mod_eq {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    Nat.fib k % M = (stepModIter M k (0, 1)).1 := by
  have h : ∀ n : ℕ, (Nat.fib n % M, Nat.fib (n + 1) % M) = stepModIter M n (0, 1) := by
    intro n
    induction n with
    | zero =>
      have h1 : Nat.fib 1 = 1 := rfl
      rw [Nat.fib_zero, h1, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]
      rfl
    | succ n ih =>
      rw [stepModIter_succ_right, ← ih]
      ext
      · rfl
      · dsimp only
        rw [Nat.fib_add_two, Nat.add_mod]
  exact congrArg Prod.fst (h k)

private lemma lucas_mod_eq {M : ℕ} (hM : 3 ≤ M) (k : ℕ) :
    Nat.lucas k % M = (stepModIter M k (2, 1)).1 := by
  have h : ∀ n : ℕ, (Nat.lucas n % M, Nat.lucas (n + 1) % M) = stepModIter M n (2, 1) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.lucas_zero, Nat.lucas_one,
        Nat.mod_eq_of_lt (by omega : 2 < M), Nat.mod_eq_of_lt (by omega : 1 < M)]
      rfl
    | succ n ih =>
      rw [stepModIter_succ_right, ← ih]
      ext
      · rfl
      · dsimp only
        rw [Nat.lucas_add_two, Nat.add_mod]
  exact congrArg Prod.fst (h k)

private lemma fib_mod_periodic {M P : ℕ} (hM : 2 ≤ M)
    (hP : stepModIter M P (0, 1) = (0, 1)) (k : ℕ) :
    Nat.fib k % M = (stepModIter M (k % P) (0, 1)).1 := by
  rw [fib_mod_eq hM, stepModIter_periodic (0, 1) hP]

private lemma fib_pow2_periodic {e P : ℕ} (he : 1 ≤ e)
    (hP : fastMaskMod (2 ^ e - 1) P (0, 1) = (0, 1)) (k : ℕ) :
    Nat.fib k % 2 ^ e = (fastMaskMod (2 ^ e - 1) (k % P) (0, 1)).1 := by
  have h2 : 2 ≤ 2 ^ e := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
    omega
  rw [fastMaskMod_eq_stepModIter] at hP ⊢
  exact fib_mod_periodic h2 hP k

private lemma lucas_mod_periodic {M P : ℕ} (hM : 3 ≤ M)
    (hP : stepModIter M P (2, 1) = (2, 1)) (k : ℕ) :
    Nat.lucas k % M = (stepModIter M (k % P) (2, 1)).1 := by
  rw [lucas_mod_eq hM, stepModIter_periodic (2, 1) hP]

private lemma lucas_pow2_periodic {e P : ℕ} (he : 2 ≤ e)
    (hP : fastMaskMod (2 ^ e - 1) P (2, 1) = (2, 1)) (k : ℕ) :
    Nat.lucas k % 2 ^ e = (fastMaskMod (2 ^ e - 1) (k % P) (2, 1)).1 := by
  have h3 : 3 ≤ 2 ^ e := by
    have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
    omega
  rw [fastMaskMod_eq_stepModIter] at hP ⊢
  exact lucas_mod_periodic h3 hP k

private lemma two_pow_mod_eq_zero {d m : ℕ} (hm : d ≤ m) : 2 ^ m % 2 ^ d = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_add, Nat.mul_mod_left]

private lemma two_pow_mod_periodic {M P : ℕ} (hM : 2 ≤ M) (hP : 2 ^ P % M = 1) (m : ℕ) :
    2 ^ m % M = 2 ^ (m % P) % M := by
  conv_lhs => rw [← Nat.mod_add_div m P]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ P) (m / P) M, hP, one_pow,
    Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mul_one, Nat.mod_mod]

private lemma fib_le_of_le {a b : ℕ} (hab : a ≤ b) : Nat.fib a ≤ Nat.fib b :=
  Nat.fib_mono hab

/-! ### Pure modular arithmetic helpers -/

private lemma mod_16_of_mod_48 {n : ℕ} (h : n % 48 % 16 = 0 ∨ n % 48 % 16 = 8) :
    n % 16 = 0 ∨ n % 16 = 8 := by rcases h with h | h <;> omega
private lemma mod_16_of_mod_48_3_13 {k : ℕ} (h : k % 48 % 16 = 3 ∨ k % 48 % 16 = 13) :
    k % 16 = 3 ∨ k % 16 = 13 := by rcases h with h | h <;> omega
private lemma mod_16_of_mod_48_8 {n : ℕ} (h : n % 48 % 16 = 8) : n % 16 = 8 := by omega
private lemma mod_8_of_mod_24_3 {k : ℕ} (h : k % 24 % 8 = 3) : k % 8 = 3 := by omega
private lemma mod_16_8_of_mod_8_3 {k : ℕ} (h : k % 8 = 3) : k % 16 % 8 = 3 := by omega
private lemma mod_48_of_mod_96_8 {k : ℕ} (h : k % 48 = 8) : k % 96 % 48 = 8 := by omega
private lemma mod_64_of_mod_192 {k : ℕ} (h : k % 192 = 104) : k % 64 = 40 := by omega

/-! ### Theorem 2.1: Leonardo vs. Fibonacci -/

private lemma fib_add_two_lt_leonardo_lt_fib_add_three {k : ℕ} (hk : 4 ≤ k) :
    Nat.fib (k + 2) < leonardo k ∧ leonardo k < Nat.fib (k + 3) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [leonardo_eq_two_mul_fib_succ_sub_one]
  change Nat.fib (j + 6) < 2 * Nat.fib (j + 5) - 1 ∧ 2 * Nat.fib (j + 5) - 1 < Nat.fib (j + 7)
  have hF3 : 2 ≤ Nat.fib (j + 3) := fib_le_of_le (by omega : 3 ≤ j + 3)
  have hF5 : Nat.fib (j + 5) = Nat.fib (j + 3) + Nat.fib (j + 4) :=
    Nat.fib_add_two (n := j + 3)
  have hF6 : Nat.fib (j + 6) = Nat.fib (j + 4) + Nat.fib (j + 5) :=
    Nat.fib_add_two (n := j + 4)
  have hF7 : Nat.fib (j + 7) = Nat.fib (j + 5) + Nat.fib (j + 6) :=
    Nat.fib_add_two (n := j + 5)
  omega

/-- **Theorem 2.1**: For integers $k > 3$ and $n > 5$, $\mathcal{L}_k \ne F_n$. -/
theorem leonardo_ne_fib {k n : ℕ} (hk : 3 < k) (_hn : 5 < n) :
    leonardo k ≠ Nat.fib n := by
  obtain ⟨hlo, hhi⟩ := fib_add_two_lt_leonardo_lt_fib_add_three (by omega : 4 ≤ k)
  intro heq
  rcases le_or_gt n (k + 2) with hle | hgt
  · have hmono := fib_le_of_le hle
    omega
  · have hmono := fib_le_of_le (by omega : k + 3 ≤ n)
    omega

/-! ### Theorem 2.2: Leonardo vs. Lucas -/

private lemma lucas_lt_leonardo_lt_lucas_succ {k : ℕ} (hk : 3 ≤ k) :
    Nat.lucas k < leonardo k ∧ leonardo k < Nat.lucas (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [leonardo_eq_two_mul_fib_succ_sub_one]
  change Nat.lucas (j + 3) < 2 * Nat.fib (j + 4) - 1 ∧
    2 * Nat.fib (j + 4) - 1 < Nat.lucas (j + 4)
  have hLk : Nat.lucas (j + 3) = Nat.fib (j + 2) + Nat.fib (j + 4) :=
    PaperLib.Nat.lucas_succ_eq_fib_add_fib (j + 2)
  have hLk1 : Nat.lucas (j + 4) = Nat.fib (j + 3) + Nat.fib (j + 5) :=
    PaperLib.Nat.lucas_succ_eq_fib_add_fib (j + 3)
  have hF3_ge : 2 ≤ Nat.fib (j + 3) := fib_le_of_le (by omega : 3 ≤ j + 3)
  have hF3 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) :=
    Nat.fib_add_two (n := j + 1)
  have hF4 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) :=
    Nat.fib_add_two (n := j + 2)
  have hF5 : Nat.fib (j + 5) = Nat.fib (j + 3) + Nat.fib (j + 4) :=
    Nat.fib_add_two (n := j + 3)
  omega

/-- **Theorem 2.2**: For integers $k, m > 2$, $\mathcal{L}_k \ne L_m$. -/
theorem leonardo_ne_lucas {k m : ℕ} (hk : 2 < k) (hm : 2 < m) :
    leonardo k ≠ Nat.lucas m := by
  obtain ⟨hlo, hhi⟩ := lucas_lt_leonardo_lt_lucas_succ (by omega : 3 ≤ k)
  intro heq
  rcases le_or_gt m k with hle | hgt
  · have hmono : Nat.lucas m ≤ Nat.lucas k := PaperLib.Nat.lucas_le_lucas (by omega) hle
    omega
  · have hmono : Nat.lucas (k + 1) ≤ Nat.lucas m :=
      PaperLib.Nat.lucas_le_lucas (by omega) (by omega)
    omega

/-! ### Theorem 2.3: Leonardo vs. Jacobsthal -/

private lemma fib_period_32 : fastMaskMod 31 48 (0, 1) = (0, 1) := by decide
private lemma fib_period_7 : stepModIter 7 16 (0, 1) = (0, 1) := by decide

private lemma mod32_leo_even :
    ∀ r : Fin 48, 6 * (fastMaskMod 31 r.1 (0, 1)).1 % 32 = 2 →
      r.1 % 16 = 0 ∨ r.1 % 16 = 8 := by decide

private lemma mod32_leo_odd :
    ∀ r : Fin 48, 6 * (fastMaskMod 31 r.1 (0, 1)).1 % 32 ≠ 4 := by decide

private lemma mod7_pow2_ne_five :
    ∀ s : Fin 3, 2 ^ s.1 % 7 ≠ 5 := by decide

private lemma leonardo_eq_jacobsthal_large_impossible {n m : ℕ} (hm : 6 ≤ m) :
    leonardo n ≠ Nat.jacobsthal m := by
  intro h
  have h3 : (3 : ℤ) * leonardo n = (3 : ℤ) * Nat.jacobsthal m := by
    exact_mod_cast congrArg (3 * ·) h
  rw [leonardo_intCast_eq, Nat.three_mul_cast_jacobsthal_eq ℤ] at h3
  have hlin : 6 * (Nat.fib (n + 1) : ℤ) - 3 = (2 : ℤ) ^ m - (-1 : ℤ) ^ m := by linarith
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hneg : (-1 : ℤ) ^ (t + t) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hneg] at hlin
    have hnat : 6 * Nat.fib (n + 1) = 2 ^ (t + t) + 2 := by
      zify
      linarith
    have hmod32 : 6 * (Nat.fib (n + 1) % 32) % 32 = 2 := by
      have h1 := congrArg (· % 32) hnat
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.add_mod,
        two_pow_mod_eq_zero (by omega : 5 ≤ t + t), Nat.mul_mod] at h1
      omega
    rw [show Nat.fib (n + 1) % 32 = Nat.fib (n + 1) % 2 ^ 5 from rfl,
      fib_pow2_periodic (e := 5) (by omega) fib_period_32] at hmod32
    have h16 := mod32_leo_even ⟨(n + 1) % 48, Nat.mod_lt _ (by decide)⟩ hmod32
    have hn16 : (n + 1) % 16 = 0 ∨ (n + 1) % 16 = 8 := mod_16_of_mod_48 h16
    have hfib7 : Nat.fib (n + 1) % 7 = 0 := by
      rw [fib_mod_periodic (by omega) fib_period_7]
      rcases hn16 with h0 | h8
      · rw [h0]; decide
      · rw [h8]; decide
    have hmod7 : 2 ^ (t + t) % 7 = 5 := by
      have h1 := congrArg (· % 7) hnat
      rw [Nat.mul_mod, hfib7, Nat.add_mod] at h1
      omega
    rw [two_pow_mod_periodic (by omega) (by decide : 2 ^ 3 % 7 = 1)] at hmod7
    exact mod7_pow2_ne_five ⟨(t + t) % 3, Nat.mod_lt _ (by decide)⟩ hmod7
  · have hneg : (-1 : ℤ) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hneg] at hlin
    have hnat : 6 * Nat.fib (n + 1) = 2 ^ (2 * t + 1) + 4 := by
      zify
      linarith
    have hmod32 : 6 * (Nat.fib (n + 1) % 32) % 32 = 4 := by
      have h1 := congrArg (· % 32) hnat
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.add_mod,
        two_pow_mod_eq_zero (by omega : 5 ≤ 2 * t + 1), Nat.mul_mod] at h1
      omega
    rw [show Nat.fib (n + 1) % 32 = Nat.fib (n + 1) % 2 ^ 5 from rfl,
      fib_pow2_periodic (e := 5) (by omega) fib_period_32] at hmod32
    exact mod32_leo_odd ⟨(n + 1) % 48, Nat.mod_lt _ (by decide)⟩ hmod32

/-- **Theorem 2.3**: For non-negative integers $n \ge 2$ and $m \ge 2$,
$\mathcal{L}_n = J_m \iff (n, m) \in \{(2, 3), (3, 4)\}$. -/
theorem leonardo_eq_jacobsthal_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    leonardo n = Nat.jacobsthal m ↔ (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 4) := by
  constructor
  · intro h
    by_cases hm6 : 6 ≤ m
    · exact absurd h (leonardo_eq_jacobsthal_large_impossible hm6)
    · interval_cases m
      · have hle : 3 ≤ leonardo n := by
          simpa [leonardo_two] using leonardo_le_leonardo (by omega) hn
        rw [h, Nat.jacobsthal_two] at hle
        omega
      · rw [Nat.jacobsthal_three, ← leonardo_two] at h
        left
        refine ⟨?_, rfl⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · omega
        · have := (leonardo_lt_leonardo_iff (by omega) (by omega)).mpr hgt
          omega
      · rw [show Nat.jacobsthal 4 = 5 from rfl, ← leonardo_three] at h
        right
        refine ⟨?_, rfl⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := (leonardo_lt_leonardo_iff (by omega) (by omega)).mpr hlt
          omega
        · have := (leonardo_lt_leonardo_iff (by omega) (by omega)).mpr hgt
          omega
      · rw [show Nat.jacobsthal 5 = 11 from rfl] at h
        rcases le_or_gt n 4 with hle4 | hgt4
        · have hle9 : leonardo n ≤ 9 := by
            simpa [leonardo_four] using leonardo_le_leonardo (by omega) hle4
          omega
        · have hge15 : 15 ≤ leonardo n := by
            simpa [leonardo_five] using leonardo_le_leonardo (by omega) (by omega : 5 ≤ n)
          omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-! ### Theorem 2.4: Fibonacci vs. Jacobsthal -/

private lemma fib_period_64 : fastMaskMod 63 96 (0, 1) = (0, 1) := by decide

private lemma fib_period_128 : fastMaskMod 127 192 (0, 1) = (0, 1) := by
  have h1 : stepModIter 128 64 (0, 1) = (59, 29) := by decide
  have h2 : stepModIter 128 64 (59, 29) = (69, 98) := by decide
  have h3 : stepModIter 128 64 (69, 98) = (0, 1) := by decide
  rw [show (127 : ℕ) = 2 ^ 7 - 1 from rfl, fastMaskMod_eq_stepModIter,
    show (2 : ℕ) ^ 7 = 128 from rfl, show (192 : ℕ) = 64 + (64 + 64) from rfl,
    stepModIter_add, stepModIter_add, h1, h2, h3]

private lemma fib_period_2207 : stepModIter 2207 64 (0, 1) = (0, 1) := by decide

private lemma mod32_fib_odd :
    ∀ a : Fin 48, 3 * (fastMaskMod 31 a.1 (0, 1)).1 % 32 = 1 → a.1 % 16 = 8 := by decide

private lemma mod32_fib_even :
    ∀ a : Fin 48, 3 * (fastMaskMod 31 a.1 (0, 1)).1 % 32 = 31 →
      a.1 % 16 = 3 ∨ a.1 % 16 = 13 ∨ a.1 = 8 := by decide

private lemma mod64_fib_even :
    ∀ a : Fin 96, 3 * (fastMaskMod 63 a.1 (0, 1)).1 % 64 = 63 →
      a.1 % 48 = 8 → a.1 = 8 := by decide

private lemma mod128_fib_even_8 : 3 * (fastMaskMod 127 8 (0, 1)).1 % 128 ≠ 127 := by decide

private lemma mod2207_fib_even :
    ∀ (q : Fin 35) (r : Fin 32),
      (3 * (stepModIter 2207 40 (0, 1)).1 + 1) % 2207 ≠
        fastPow2Mod 2207 (32 * q.1 + r.1) := by decide

private lemma mod7_pow2_ne_zero : ∀ s : Fin 3, 2 ^ s.1 % 7 ≠ 0 := by decide
private lemma mod7_pow2_ne_six : ∀ s : Fin 3, 2 ^ s.1 % 7 ≠ 6 := by decide

private lemma mod_192_of_mod_96_8 {k : ℕ} (h : k % 96 = 8) :
    k % 192 = 8 ∨ k % 192 = 104 := by omega

private lemma fib_eq_jacobsthal_even_branch {k t : ℕ}
    (hr : 8 ≤ t + t)
    (hnat : 3 * Nat.fib k + 1 = 2 ^ (t + t))
    (hk48 : k % 48 = 8) : False := by
  have hmod64 : 3 * (Nat.fib k % 64) % 64 = 63 := by
    have h1 := congrArg (· % 64) hnat
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, two_pow_mod_eq_zero (by omega : 6 ≤ t + t),
      Nat.add_mod, Nat.mul_mod] at h1
    omega
  rw [show Nat.fib k % 64 = Nat.fib k % 2 ^ 6 from rfl,
    fib_pow2_periodic (e := 6) (by omega) fib_period_64] at hmod64
  have hk96 : k % 96 = 8 :=
    mod64_fib_even ⟨k % 96, Nat.mod_lt _ (by decide)⟩ hmod64 (mod_48_of_mod_96_8 hk48)
  have hmod128 : 3 * (Nat.fib k % 128) % 128 = 127 := by
    have h1 := congrArg (· % 128) hnat
    rw [show (128 : ℕ) = 2 ^ 7 from rfl, two_pow_mod_eq_zero (by omega : 7 ≤ t + t),
      Nat.add_mod, Nat.mul_mod] at h1
    omega
  rw [show Nat.fib k % 128 = Nat.fib k % 2 ^ 7 from rfl,
    fib_pow2_periodic (e := 7) (by omega) fib_period_128] at hmod128
  have hk192 : k % 192 = 104 := by
    rcases mod_192_of_mod_96_8 hk96 with h8 | h104
    · rw [h8] at hmod128; exact absurd hmod128 mod128_fib_even_8
    · exact h104
  have hp2207 : 2 ^ 1103 % 2207 = 1 := by
    rw [← fastPow2Mod_eq]; decide
  have hmod2207 :
      (3 * (stepModIter 2207 40 (0, 1)).1 + 1) % 2207 = fastPow2Mod 2207 ((t + t) % 1103) := by
    have h1 := congrArg (· % 2207) hnat
    rw [Nat.add_mod, Nat.mul_mod, show 3 % 2207 = 3 by decide,
      fib_mod_periodic (by omega) fib_period_2207, mod_64_of_mod_192 hk192,
      two_pow_mod_periodic (by omega) hp2207, ← fastPow2Mod_eq] at h1
    rw [Nat.add_mod]
    exact h1
  set s := (t + t) % 1103
  have hs_lt : s < 1103 := Nat.mod_lt _ (by decide)
  have hs_decomp : 32 * (s / 32) + s % 32 = s := by omega
  rw [← hs_decomp] at hmod2207
  exact mod2207_fib_even ⟨s / 32, by omega⟩ ⟨s % 32, by omega⟩ hmod2207

private lemma mod7_fib_even_false {k t : ℕ}
    (hnat : 3 * Nat.fib k + 1 = 2 ^ (t + t))
    (hk16 : k % 16 = 3 ∨ k % 16 = 13) : False := by
  have hfib7 : 3 * Nat.fib k % 7 = 6 := by
    rw [Nat.mul_mod, fib_mod_periodic (by omega) fib_period_7]
    rcases hk16 with h' | h' <;> simp [h', stepModIter]
  have hmod7 : 2 ^ (t + t) % 7 = 0 := by
    have h1 := congrArg (· % 7) hnat
    rw [Nat.add_mod, hfib7] at h1; omega
  rw [two_pow_mod_periodic (by omega) (by decide : 2 ^ 3 % 7 = 1)] at hmod7
  exact mod7_pow2_ne_zero ⟨(t + t) % 3, Nat.mod_lt _ (by decide)⟩ hmod7

private lemma fib_eq_jacobsthal_large_impossible {k r : ℕ} (hr : 8 ≤ r) :
    Nat.fib k ≠ Nat.jacobsthal r := by
  intro h
  have h3 : (3 : ℤ) * Nat.fib k = (3 : ℤ) * Nat.jacobsthal r := by
    exact_mod_cast congrArg (3 * ·) h
  rw [Nat.three_mul_cast_jacobsthal_eq ℤ] at h3
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hneg : (-1 : ℤ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hneg] at h3
    have hnat : 3 * Nat.fib k + 1 = 2 ^ (t + t) := by zify; linarith
    have hmod32 : 3 * (Nat.fib k % 32) % 32 = 31 := by
      have h1 := congrArg (· % 32) hnat
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, two_pow_mod_eq_zero (by omega : 5 ≤ t + t),
        Nat.add_mod, Nat.mul_mod] at h1
      omega
    rw [show Nat.fib k % 32 = Nat.fib k % 2 ^ 5 from rfl,
      fib_pow2_periodic (e := 5) (by omega) fib_period_32] at hmod32
    rcases mod32_fib_even ⟨k % 48, Nat.mod_lt _ (by decide)⟩ hmod32 with hm3 | hm13 | hk48
    · exact mod7_fib_even_false hnat (mod_16_of_mod_48_3_13 (Or.inl hm3))
    · exact mod7_fib_even_false hnat (mod_16_of_mod_48_3_13 (Or.inr hm13))
    · exact fib_eq_jacobsthal_even_branch hr hnat hk48
  · have hneg : (-1 : ℤ) ^ (2 * t + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hneg] at h3
    have hnat : 3 * Nat.fib k = 2 ^ (2 * t + 1) + 1 := by zify; linarith
    have hmod32 : 3 * (Nat.fib k % 32) % 32 = 1 := by
      have h1 := congrArg (· % 32) hnat
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.add_mod,
        two_pow_mod_eq_zero (by omega : 5 ≤ 2 * t + 1), Nat.mul_mod] at h1
      omega
    rw [show Nat.fib k % 32 = Nat.fib k % 2 ^ 5 from rfl,
      fib_pow2_periodic (e := 5) (by omega) fib_period_32] at hmod32
    have hk16 : k % 16 = 8 :=
      mod_16_of_mod_48_8 (mod32_fib_odd ⟨k % 48, Nat.mod_lt _ (by decide)⟩ hmod32)
    have hfib7 : Nat.fib k % 7 = 0 := by
      rw [fib_mod_periodic (by omega) fib_period_7, hk16]; decide
    have hmod7 : 2 ^ (2 * t + 1) % 7 = 6 := by
      have h1 := congrArg (· % 7) hnat
      rw [Nat.mul_mod, hfib7, Nat.add_mod] at h1; omega
    rw [two_pow_mod_periodic (by omega) (by decide : 2 ^ 3 % 7 = 1)] at hmod7
    exact mod7_pow2_ne_six ⟨(2 * t + 1) % 3, Nat.mod_lt _ (by decide)⟩ hmod7

/-- **Theorem 2.4**: The common terms of the Fibonacci and Jacobsthal sequences are precisely
$F_0 = J_0 = 0$, $F_1 = F_2 = J_1 = J_2 = 1$, $F_4 = J_3 = 3$, $F_5 = J_4 = 5$, and
$F_8 = J_6 = 21$. -/
theorem fib_eq_jacobsthal_iff (k r : ℕ) :
    Nat.fib k = Nat.jacobsthal r ↔
      (k = 0 ∧ r = 0) ∨ (k = 1 ∧ r = 1) ∨ (k = 1 ∧ r = 2) ∨
      (k = 2 ∧ r = 1) ∨ (k = 2 ∧ r = 2) ∨ (k = 4 ∧ r = 3) ∨
      (k = 5 ∧ r = 4) ∨ (k = 8 ∧ r = 6) := by
  constructor
  · intro h
    by_cases hr8 : 8 ≤ r
    · exact absurd h (fib_eq_jacobsthal_large_impossible hr8)
    · have hk : k ≤ 9 := by
        by_contra hgt
        have hge : 55 ≤ Nat.fib k := fib_le_of_le (by omega : 10 ≤ k)
        interval_cases r <;> simp_all
      interval_cases r <;> interval_cases k <;> simp_all [Nat.fib_add_two]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-! ### Theorem 2.5: Lucas vs. Jacobsthal -/

private lemma lucas_period_16 : fastMaskMod 15 24 (2, 1) = (2, 1) := by decide
private lemma lucas_period_64 : fastMaskMod 63 96 (2, 1) = (2, 1) := by decide
private lemma lucas_period_7 : stepModIter 7 16 (2, 1) = (2, 1) := by decide
private lemma lucas_period_23 : stepModIter 23 48 (2, 1) = (2, 1) := by decide
private lemma lucas_period_47 : stepModIter 47 32 (2, 1) = (2, 1) := by decide

private lemma mod16_lucas_even :
    ∀ a : Fin 24, 3 * (fastMaskMod 15 a.1 (2, 1)).1 % 16 = 15 → a.1 % 8 = 3 := by decide

private lemma mod7_lucas_even_ne :
    ∀ (b : Fin 16) (s : Fin 3),
      b.1 % 8 = 3 → (3 * (stepModIter 7 b.1 (2, 1)).1 + 1) % 7 ≠ 2 ^ s.1 % 7 := by decide

private lemma mod16_lucas_odd :
    ∀ a : Fin 24, 3 * (fastMaskMod 15 a.1 (2, 1)).1 % 16 = 1 →
      a.1 = 5 ∨ a.1 = 10 ∨ a.1 = 14 := by decide

private lemma mod64_lucas_odd :
    ∀ r : Fin 96,
      3 * (fastMaskMod 63 r.1 (2, 1)).1 % 64 = 1 →
      (r.1 % 24 = 5 ∨ r.1 % 24 = 10 ∨ r.1 % 24 = 14) →
      r.1 = 34 ∨ r.1 = 53 ∨ r.1 = 62 := by decide

private lemma mod23_lucas_odd :
    ∀ s : Fin 11,
      (3 * (stepModIter 23 34 (2, 1)).1 + 22) % 23 ≠ pow2Mod 23 s.1 ∧
      (3 * (stepModIter 23 14 (2, 1)).1 + 22) % 23 ≠ pow2Mod 23 s.1 := by decide

private lemma mod47_lucas_odd :
    ∀ s : Fin 23, (3 * (stepModIter 47 21 (2, 1)).1 + 46) % 47 ≠ pow2Mod 47 s.1 := by decide

private lemma mod_96_24 {k : ℕ} : k % 96 % 24 = k % 24 := by omega
private lemma mod_48_of_mod_96_34 {k : ℕ} (h : k % 96 = 34) : k % 48 = 34 := by omega
private lemma mod_48_of_mod_96_62 {k : ℕ} (h : k % 96 = 62) : k % 48 = 14 := by omega
private lemma mod_32_of_mod_96_53 {k : ℕ} (h : k % 96 = 53) : k % 32 = 21 := by omega
private lemma mod_23_sub_one {x y : ℕ} (hy : y < 23) (h : 3 * x % 23 = (y + 1) % 23) :
    (3 * x + 22) % 23 = y := by omega
private lemma mod_47_sub_one {x y : ℕ} (hy : y < 47) (h : 3 * x % 47 = (y + 1) % 47) :
    (3 * x + 46) % 47 = y := by omega

private lemma lucas_eq_jacobsthal_large_impossible {k r : ℕ} (hr : 9 ≤ r) :
    Nat.lucas k ≠ Nat.jacobsthal r := by
  intro h
  have h3 : (3 : ℤ) * Nat.lucas k = (3 : ℤ) * Nat.jacobsthal r := by
    exact_mod_cast congrArg (3 * ·) h
  rw [Nat.three_mul_cast_jacobsthal_eq ℤ] at h3
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hneg : (-1 : ℤ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hneg] at h3
    have hnat : 3 * Nat.lucas k + 1 = 2 ^ (t + t) := by zify; linarith
    have hmod16 : 3 * (Nat.lucas k % 16) % 16 = 15 := by
      have h1 := congrArg (· % 16) hnat
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, two_pow_mod_eq_zero (by omega : 4 ≤ t + t),
        Nat.add_mod, Nat.mul_mod] at h1
      omega
    rw [show Nat.lucas k % 16 = Nat.lucas k % 2 ^ 4 from rfl,
      lucas_pow2_periodic (e := 4) (by omega) lucas_period_16] at hmod16
    have hk8 : k % 8 = 3 :=
      mod_8_of_mod_24_3 (mod16_lucas_even ⟨k % 24, Nat.mod_lt _ (by decide)⟩ hmod16)
    have hmod7 : (3 * (Nat.lucas k % 7) + 1) % 7 = 2 ^ (t + t) % 7 := by
      have h1 := congrArg (· % 7) hnat
      rw [Nat.add_mod, Nat.mul_mod, show 3 % 7 = 3 by decide] at h1
      simpa [Nat.add_mod] using h1
    rw [lucas_mod_periodic (by omega) lucas_period_7,
      two_pow_mod_periodic (by omega) (by decide : 2 ^ 3 % 7 = 1)] at hmod7
    exact mod7_lucas_even_ne ⟨k % 16, Nat.mod_lt _ (by decide)⟩
      ⟨(t + t) % 3, Nat.mod_lt _ (by decide)⟩ (mod_16_8_of_mod_8_3 hk8) hmod7
  · have hneg : (-1 : ℤ) ^ (2 * t + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hneg] at h3
    have hnat : 3 * Nat.lucas k = 2 ^ (2 * t + 1) + 1 := by zify; linarith
    have hmod16 : 3 * (Nat.lucas k % 16) % 16 = 1 := by
      have h1 := congrArg (· % 16) hnat
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.add_mod,
        two_pow_mod_eq_zero (by omega : 4 ≤ 2 * t + 1), Nat.mul_mod] at h1
      omega
    rw [show Nat.lucas k % 16 = Nat.lucas k % 2 ^ 4 from rfl,
      lucas_pow2_periodic (e := 4) (by omega) lucas_period_16] at hmod16
    have hk24 := mod16_lucas_odd ⟨k % 24, Nat.mod_lt _ (by decide)⟩ hmod16
    change k % 24 = 5 ∨ k % 24 = 10 ∨ k % 24 = 14 at hk24
    have hmod64 : 3 * (Nat.lucas k % 64) % 64 = 1 := by
      have h1 := congrArg (· % 64) hnat
      rw [show (64 : ℕ) = 2 ^ 6 from rfl, Nat.add_mod,
        two_pow_mod_eq_zero (by omega : 6 ≤ 2 * t + 1), Nat.mul_mod] at h1
      omega
    rw [show Nat.lucas k % 64 = Nat.lucas k % 2 ^ 6 from rfl,
      lucas_pow2_periodic (e := 6) (by omega) lucas_period_64] at hmod64
    have hk96 := mod64_lucas_odd ⟨k % 96, Nat.mod_lt _ (by decide)⟩ hmod64
      (by dsimp only; rw [mod_96_24]; exact hk24)
    change k % 96 = 34 ∨ k % 96 = 53 ∨ k % 96 = 62 at hk96
    have hmod23_prep :
        k % 48 = 34 ∨ k % 48 = 14 → False := by
      intro h48
      have hmod23 : (3 * (Nat.lucas k % 23) + 22) % 23 = pow2Mod 23 ((2 * t + 1) % 11) := by
        have h0 := congrArg (· % 23) hnat
        rw [Nat.mul_mod, show 3 % 23 = 3 by decide, Nat.add_mod, show (1 : ℕ) % 23 = 1 from rfl,
          two_pow_mod_periodic (by omega) (by decide : 2 ^ 11 % 23 = 1), ← pow2Mod_eq] at h0
        exact mod_23_sub_one (by rw [pow2Mod_eq]; exact Nat.mod_lt _ (by decide)) h0
      rw [lucas_mod_periodic (by omega) lucas_period_23] at hmod23
      have hne23 := mod23_lucas_odd ⟨(2 * t + 1) % 11, Nat.mod_lt _ (by decide)⟩
      rcases h48 with h34 | h14
      · rw [h34] at hmod23; exact hne23.1 hmod23
      · rw [h14] at hmod23; exact hne23.2 hmod23
    rcases hk96 with h34 | h53 | h62
    · exact hmod23_prep (Or.inl (mod_48_of_mod_96_34 h34))
    · have hmod47 : (3 * (Nat.lucas k % 47) + 46) % 47 = pow2Mod 47 ((2 * t + 1) % 23) := by
        have h0 := congrArg (· % 47) hnat
        rw [Nat.mul_mod, show 3 % 47 = 3 by decide, Nat.add_mod, show (1 : ℕ) % 47 = 1 from rfl,
          two_pow_mod_periodic (by omega) (by decide : 2 ^ 23 % 47 = 1), ← pow2Mod_eq] at h0
        exact mod_47_sub_one (by rw [pow2Mod_eq]; exact Nat.mod_lt _ (by decide)) h0
      rw [lucas_mod_periodic (by omega) lucas_period_47, mod_32_of_mod_96_53 h53] at hmod47
      exact mod47_lucas_odd ⟨(2 * t + 1) % 23, Nat.mod_lt _ (by decide)⟩ hmod47
    · exact hmod23_prep (Or.inr (mod_48_of_mod_96_62 h62))

/-- **Theorem 2.5**: The common terms of the Lucas and Jacobsthal sequences are precisely
$L_1 = J_1 = J_2 = 1$, $L_2 = J_3 = 3$, and $L_5 = J_5 = 11$. -/
theorem lucas_eq_jacobsthal_iff (k r : ℕ) :
    Nat.lucas k = Nat.jacobsthal r ↔
      (k = 1 ∧ r = 1) ∨ (k = 1 ∧ r = 2) ∨ (k = 2 ∧ r = 3) ∨ (k = 5 ∧ r = 5) := by
  have hL5 : Nat.lucas 5 = 11 := by simp [Nat.lucas_zero, Nat.lucas_one, Nat.lucas_add_two]
  have hL11 : Nat.lucas 11 = 199 := by simp [Nat.lucas_zero, Nat.lucas_one, Nat.lucas_add_two]
  constructor
  · intro h
    by_cases hr9 : 9 ≤ r
    · exact absurd h (lucas_eq_jacobsthal_large_impossible hr9)
    · have hk : k ≤ 10 := by
        by_contra hgt
        have hge : 199 ≤ Nat.lucas k := by
          simpa [hL11] using PaperLib.Nat.lucas_le_lucas (by omega) (by omega : 11 ≤ k)
        interval_cases r <;> simp_all
      interval_cases r <;> interval_cases k <;> simp_all [Nat.lucas_zero, Nat.lucas_one]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [Nat.lucas_one, Nat.jacobsthal_one]
    · rw [Nat.lucas_one, Nat.jacobsthal_two]
    · rw [Nat.lucas_two, Nat.jacobsthal_three]
    · rw [hL5, show Nat.jacobsthal 5 = 11 from rfl]

/-! ### Fibonacci vs. Lucas and Corollary 2.1 -/

/-- For integers $m \ge 6$ and $n \ge 5$, $L_m \ne F_n$ because $F_{m+1} < L_m < F_{m+2}$. -/
theorem fib_ne_lucas_of_ge {m n : ℕ} (hm : 6 ≤ m) (_hn : 5 ≤ n) :
    Nat.lucas m ≠ Nat.fib n := by
  have hlo : Nat.fib (m + 1) < Nat.lucas m := PaperLib.Nat.fib_succ_lt_lucas (by omega)
  have hhi : Nat.lucas m < Nat.fib (m + 2) := PaperLib.Nat.lucas_lt_fib_add_two (by omega)
  intro heq
  rcases le_or_gt n (m + 1) with hle | hgt
  · have hmono := fib_le_of_le hle; omega
  · have hmono := fib_le_of_le (by omega : m + 2 ≤ n); omega

/-- **Corollary 2.1**: For integers $k \ge 5$, $m \ge 6$, $n \ge 5$, and $r \ge 7$, the four values
$\mathcal{L}_k$, $L_m$, $F_n$, and $J_r$ are pairwise distinct. -/
theorem sequences_pairwise_distinct {k m n r : ℕ}
    (hk : 5 ≤ k) (hm : 6 ≤ m) (hn : 5 ≤ n) (hr : 7 ≤ r) :
    leonardo k ≠ Nat.lucas m ∧
      Nat.lucas m ≠ Nat.fib n ∧
      leonardo k ≠ Nat.fib n ∧
      leonardo k ≠ Nat.jacobsthal r ∧
      Nat.lucas m ≠ Nat.jacobsthal r ∧
      Nat.fib n ≠ Nat.jacobsthal r := by
  refine ⟨leonardo_ne_lucas (by omega) (by omega), fib_ne_lucas_of_ge hm hn, ?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hn with rfl | hgt5
    · have hge15 : 15 ≤ leonardo k := by
        simpa [leonardo_five] using leonardo_le_leonardo (by omega) hk
      have hF5 : Nat.fib 5 = 5 := rfl; omega
    · exact leonardo_ne_fib (by omega) hgt5
  · intro heq; have hsol := (leonardo_eq_jacobsthal_iff (by omega) (by omega)).mp heq; omega
  · intro heq; have hsol := (lucas_eq_jacobsthal_iff m r).mp heq; omega
  · intro heq; have hsol := (fib_eq_jacobsthal_iff n r).mp heq; omega

end Papers.arxiv_2606_24936
