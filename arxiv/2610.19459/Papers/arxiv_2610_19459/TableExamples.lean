module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Roxana Smarandache, David G.
   M. Mitchell, "Quantum LDPC Codes from Polynomial Minors", arXiv:2610.19459 (v1),
   https://arxiv.org/abs/2610.19459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19459.BitmaskVerification

import Mathlib.Algebra.Field.ZMod

/-!
# Constructed Quantum LDPC Codes in Tables I and II (Examples 1–11)

This module formalizes the eleven constructed quantum LDPC codes in Tables I and II of Nourozi,
Smarandache, and Mitchell,
*Quantum LDPC Codes from Polynomial Minors* (`arXiv:2610.19459v1`), together with the
nonconstant multipliers `q₃, q₄, q₁₀, q₁₁`.

## Main declarations

* `Papers.arxiv_2610_19459.CodeSpec`: reusable bitmask certificate specification for a
  `(2 × 3)` shifted polynomial-minor quantum LDPC code and its multiplier `q(x)`.
* `Papers.arxiv_2610_19459.CodeSpec.holds` &
  `Papers.arxiv_2610_19459.CodeSpec.table_summary`: sound reduction from decidable bitmask
  identities to exact polynomial gcds, invariant factors, matrix ranks, CSS dimension, row
  weights, multiplier coprimality, and parity-check invariance.
* `Papers.arxiv_2610_19459.ex3Q`, `Papers.arxiv_2610_19459.ex4Q`,
  `Papers.arxiv_2610_19459.ex10Q`, & `Papers.arxiv_2610_19459.ex11Q`: nonconstant
  multipliers in Table II.
* `Papers.arxiv_2610_19459.table_examples_1_to_11`: exact verification of `(deg g, deg g₁, K,
  w_X, w_Z)` for Examples 1–11 in Tables I and II and parity-check invariance under `q`.

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Section IV,
  Table I (lines 438–463) and Table II (lines 465–499).

## Formalization Notes

None.
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. Reusable bitmask certificate specification -/

/-- Bitmask certificate bundling the defining polynomials `(a, b, c)`, cyclic shift `t`,
multiplier `q`, greatest common divisors `(g, g₁)`, minor determinants `(d₁, d₂, d₃)`,
multiplied minors `(qd₁, qd₂, qd₃)`, minor gcds `(γ₁, γ₂)`, and Bézout witnesses of a `2 × 3`
shifted polynomial-minor quantum LDPC code. -/
structure CodeSpec where
  /-- Circulant block size `N`. -/
  N : ℕ
  /-- Cyclic shift exponent `t` (`0 ≤ t < N`). -/
  t : ℕ
  /-- Bitmask of `a(x)`. -/
  a : ℕ
  /-- Bitmask of `b(x)`. -/
  b : ℕ
  /-- Bitmask of `c(x)`. -/
  c : ℕ
  /-- Bitmask of `x^t c(x) mod (x^N + 1)`. -/
  ct : ℕ
  /-- Bitmask of the multiplier `q(x)`. -/
  q : ℕ
  /-- Bitmask of `g(x) = gcd(a, b, c, x^N + 1)`. -/
  g : ℕ
  /-- Bitmask of `g₁(x) = gcd(Δ₁, Δ₂, Δ₃, x^N + 1)`. -/
  g₁ : ℕ
  /-- Unreduced bitmask of `Δ₁ = b^2 + a c`. -/
  d1Raw : ℕ
  /-- Unreduced bitmask of `Δ₂ = a b + x^t c^2`. -/
  d2Raw : ℕ
  /-- Unreduced bitmask of `Δ₃ = a^2 + x^t b c`. -/
  d3Raw : ℕ
  /-- Unreduced bitmask of `q Δ₁`. -/
  qd1Raw : ℕ
  /-- Unreduced bitmask of `q Δ₂`. -/
  qd2Raw : ℕ
  /-- Unreduced bitmask of `q Δ₃`. -/
  qd3Raw : ℕ
  /-- Bitmask of `Δ₁ mod (x^N + 1)`. -/
  d₁ : ℕ
  /-- Bitmask of `Δ₂ mod (x^N + 1)`. -/
  d₂ : ℕ
  /-- Bitmask of `Δ₃ mod (x^N + 1)`. -/
  d₃ : ℕ
  /-- Bitmask of `q Δ₁ mod (x^N + 1)`. -/
  qd₁ : ℕ
  /-- Bitmask of `q Δ₂ mod (x^N + 1)`. -/
  qd₂ : ℕ
  /-- Bitmask of `q Δ₃ mod (x^N + 1)`. -/
  qd₃ : ℕ
  /-- Bitmask of the first minor gcd `γ₁(M_X)`. -/
  γ₁ : ℕ
  /-- Bitmask of the second minor gcd `γ₂(M_X)`. -/
  γ₂ : ℕ
  /-- Bitmask of `γ₂ / γ₁`. -/
  q₂ : ℕ
  /-- Bitmask of `(x^N + 1) / g₁`. -/
  QQuot : ℕ
  /-- Exact quotients of `(a, b, c, x^N + 1)` by `g`. -/
  gQuots : ℕ × ℕ × ℕ × ℕ
  /-- Bézout multipliers expressing `g` as a combination of `(a, b, c, x^N + 1)`. -/
  gBez : ℕ × ℕ × ℕ × ℕ
  /-- Exact quotients of `(Δ₁, Δ₂, Δ₃, x^N + 1)` by `g₁`. -/
  g1Quots : ℕ × ℕ × ℕ × ℕ
  /-- Bézout multipliers expressing `g₁` as a combination of `(Δ₁, Δ₂, Δ₃, x^N + 1)`. -/
  g1Bez : ℕ × ℕ × ℕ × ℕ
  /-- Exact quotients of `(qd₁, qd₂, qd₃, x^N + 1)` by `g₁`. -/
  g1qQuots : ℕ × ℕ × ℕ × ℕ
  /-- Bézout multipliers expressing `g₁` as a combination of `(qd₁, qd₂, qd₃, x^N + 1)`. -/
  g1qBez : ℕ × ℕ × ℕ × ℕ
  /-- Exact quotients of `(a, b, c)` by `γ₁`. -/
  γ₁Quots : ℕ × ℕ × ℕ
  /-- Bézout multipliers expressing `γ₁` as a combination of `(a, b, c)`. -/
  γ₁Bez : ℕ × ℕ × ℕ
  /-- Exact quotients of `(Δ₁, Δ₂, Δ₃)` by `γ₂`. -/
  γ₂Quots : ℕ × ℕ × ℕ
  /-- Bézout multipliers expressing `γ₂` as a combination of `(Δ₁, Δ₂, Δ₃)`. -/
  γ₂Bez : ℕ × ℕ × ℕ
  /-- Exact quotients of `(q₂, x^N + 1)` by `g₁`. -/
  q2Quots : ℕ × ℕ
  /-- Bézout multipliers expressing `g₁` as a combination of `(q₂, x^N + 1)`. -/
  q2Bez : ℕ × ℕ
  /-- Bézout multipliers witnessing `IsCoprime q ((x^N + 1) / g₁)`. -/
  copBez : ℕ × ℕ

/-- Tail-recursive accumulator carryless multiplication of bitmasks over `𝔽₂`. -/
@[expose] def bmulAcc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | k + 1, shift, a, b, acc =>
    bmulAcc k (shift + 1) (a / 2) b (if a % 2 = 1 then acc ^^^ (b <<< shift) else acc)

/-- Tail-recursive accumulator `k`-bit population count. -/
@[expose] def bpopCountAcc : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, m, acc => bpopCountAcc k (m / 2) (acc + m % 2)

/-- Single-bit step of carryless multiplication accumulator. -/
@[expose] def bmulStep (shift a b acc : ℕ) : ℕ :=
  if a % 2 = 1 then acc ^^^ (b <<< shift) else acc

/-- Eight-bit unrolled step of carryless multiplication accumulator. -/
@[expose] def bmulStep8 (shift a b acc : ℕ) : ℕ :=
  let acc0 := bmulStep shift a b acc
  let acc1 := bmulStep (shift + 1) (a / 2) b acc0
  let acc2 := bmulStep (shift + 2) (a / 4) b acc1
  let acc3 := bmulStep (shift + 3) (a / 8) b acc2
  let acc4 := bmulStep (shift + 4) (a / 16) b acc3
  let acc5 := bmulStep (shift + 5) (a / 32) b acc4
  let acc6 := bmulStep (shift + 6) (a / 64) b acc5
  bmulStep (shift + 7) (a / 128) b acc6

/-- Tail-recursive `8`-bit-chunked carryless multiplication of bitmasks over `𝔽₂`. -/
@[expose] def bmulAcc8 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | k + 1, shift, a, b, acc =>
    bmulAcc8 k (shift + 8) (a / 256) b (bmulStep8 shift a b acc)

/-- Eight-bit unrolled step of population count accumulator. -/
@[expose] def bpopCountStep8 (m acc : ℕ) : ℕ :=
  acc + m % 2 + (m / 2) % 2 + (m / 4) % 2 + (m / 8) % 2 +
    (m / 16) % 2 + (m / 32) % 2 + (m / 64) % 2 + (m / 128) % 2

/-- Tail-recursive `8`-bit-chunked population count accumulator. -/
@[expose] def bpopCountAcc8 : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, m, acc => bpopCountAcc8 k (m / 256) (bpopCountStep8 m acc)

/-- Eight-bit unrolled reduction step modulo `X^N + 1`. -/
@[expose] def bremStep8 (N acc k : ℕ) : ℕ :=
  let a7 := bremBit N acc (k + 7)
  let a6 := bremBit N a7 (k + 6)
  let a5 := bremBit N a6 (k + 5)
  let a4 := bremBit N a5 (k + 4)
  let a3 := bremBit N a4 (k + 3)
  let a2 := bremBit N a3 (k + 2)
  let a1 := bremBit N a2 (k + 1)
  bremBit N a1 k

/-- Eight-bit unrolled iterative reduction modulo `X^N + 1`. -/
@[expose] def bremAux8 (N : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => bremStep8 N acc 0
  | k + 1, acc => bremAux8 N k (bremStep8 N acc (8 * (k + 1)))

/-- Fast `8`-bit-chunked reduction of a bitmask `m` modulo `X^N + 1` in `PolyQuotRing N`
(with `8 * ((2 * N) / 8 + 1)`-bit fuel, covering shifted products `x^t * c^2` for `t < N`). -/
@[expose] def bremModN8 (N m : ℕ) : ℕ := bremAux8 N ((2 * N) / 8) m

private lemma polyQuotMk_bremStep8 (N acc k : ℕ) :
    polyQuotMk N (bpoly (bremStep8 N acc k)) = polyQuotMk N (bpoly acc) := by
  unfold bremStep8
  have h1 : ∀ a j, polyQuotMk N (bpoly (bremBit N a j)) = polyQuotMk N (bpoly a) := fun a j ↦ by
    rw [bremBit_def]
    split_ifs with hbit
    · rw [bpoly_xor, bpoly_xor, bpoly_one_shiftLeft, bpoly_one_shiftLeft, map_add, map_add]
      have hmod : polyQuotMk N (X ^ (j + N) + X ^ j) = 0 := by
        rw [← map_zero (polyQuotMk N), polyQuotMk_eq_iff, sub_zero]
        exact ⟨X ^ j, by rw [polyModulus_def, pow_add]; ring⟩
      rw [add_assoc (polyQuotMk N (bpoly a)), ← map_add, hmod, add_zero]
    · rfl
  rw [h1, h1, h1, h1, h1, h1, h1, h1]

private lemma polyQuotMk_bremAux8 (N : ℕ) :
    ∀ k acc : ℕ, polyQuotMk N (bpoly (bremAux8 N k acc)) = polyQuotMk N (bpoly acc)
  | 0, acc => polyQuotMk_bremStep8 N acc 0
  | k + 1, acc => by rw [bremAux8, polyQuotMk_bremAux8 N k, polyQuotMk_bremStep8]

/-- `8`-bit-chunked reduction `bremModN8 N m` defines the same element in `PolyQuotRing N`
as `m`. -/
theorem polyQuotMk_bremModN8 (N m : ℕ) :
    polyQuotMk N (bpoly (bremModN8 N m)) = polyQuotMk N (bpoly m) :=
  polyQuotMk_bremAux8 N ((2 * N) / 8) m

private lemma bmulAcc_eight (m shift a b acc : ℕ) :
    bmulAcc (m + 8) shift a b acc =
      bmulAcc m (shift + 8) (a / 256) b (bmulStep8 shift a b acc) := by
  simp only [bmulAcc, bmulStep8, bmulStep, Nat.div_div_eq_div_mul]

private lemma bmulAcc8_eq_bmulAcc :
    ∀ (k shift a b acc : ℕ), bmulAcc8 k shift a b acc = bmulAcc (8 * k) shift a b acc
  | 0, _, _, _, _ => rfl
  | k + 1, shift, a, b, acc => by
    rw [bmulAcc8, bmulAcc8_eq_bmulAcc k, show 8 * (k + 1) = 8 * k + 8 by omega, bmulAcc_eight]

private lemma bpopCountAcc_eight (m x acc : ℕ) :
    bpopCountAcc (m + 8) x acc = bpopCountAcc m (x / 256) (bpopCountStep8 x acc) := by
  simp only [bpopCountAcc, bpopCountStep8, Nat.div_div_eq_div_mul]

private lemma bpopCountAcc8_eq_bpopCountAcc :
    ∀ (k x acc : ℕ), bpopCountAcc8 k x acc = bpopCountAcc (8 * k) x acc
  | 0, _, _ => rfl
  | k + 1, x, acc => by
    rw [bpopCountAcc8, bpopCountAcc8_eq_bpopCountAcc k, show 8 * (k + 1) = 8 * k + 8 by omega,
      bpopCountAcc_eight]

/-- Unreduced bitmask of `Δ₁ = b^2 + a c` computed with `8 * (N / 8 + 1)`-bit fuel. -/
@[expose] def CodeSpec.delta1Raw (s : CodeSpec) : ℕ :=
  bmulAcc8 (s.N / 8 + 1) 0 s.b s.b 0 ^^^ bmulAcc8 (s.N / 8 + 1) 0 s.a s.c 0

/-- Unreduced bitmask of `Δ₂ = a b + x^t c^2` computed with `8 * (N / 8 + 1)`-bit fuel. -/
@[expose] def CodeSpec.delta2Raw (s : CodeSpec) : ℕ :=
  bmulAcc8 (s.N / 8 + 1) 0 s.a s.b 0 ^^^ (bmulAcc8 (s.N / 8 + 1) 0 s.c s.c 0 <<< s.t)

/-- Unreduced bitmask of `Δ₃ = a^2 + x^t b c` computed with `8 * (N / 8 + 1)`-bit fuel. -/
@[expose] def CodeSpec.delta3Raw (s : CodeSpec) : ℕ :=
  bmulAcc8 (s.N / 8 + 1) 0 s.a s.a 0 ^^^ (bmulAcc8 (s.N / 8 + 1) 0 s.b s.c 0 <<< s.t)

private lemma bpoly_bmulAcc : ∀ (k shift a b acc : ℕ), a < 2 ^ k →
    bpoly (bmulAcc k shift a b acc) = bpoly acc + X ^ shift * (bpoly a * bpoly b)
  | 0, shift, a, b, acc, ha => by
    have ha0 : a = 0 := by omega
    subst ha0
    simp [bmulAcc, bpoly_zero]
  | k + 1, shift, a, b, acc, ha => by
    simp only [bmulAcc]
    have ha2 : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    rw [bpoly_bmulAcc k (shift + 1) (a / 2) b _ ha2]
    have hacc : bpoly (if a % 2 = 1 then acc ^^^ (b <<< shift) else acc) =
        bpoly acc + (if a % 2 = 1 then (1 : (ZMod 2)[X]) else 0) * (X ^ shift * bpoly b) := by
      split_ifs <;> simp [bpoly_xor, bpoly_shiftLeft]
    rw [hacc]
    have hsplit : bpoly a = (if a % 2 = 1 then (1 : (ZMod 2)[X]) else 0) + X * bpoly (a / 2) := by
      rcases eq_or_ne a 0 with rfl | ha0
      · simp [bpoly_zero]
      · exact bpoly_step ha0
    conv_rhs => rw [hsplit]
    rw [pow_succ']
    ring

private lemma bmulAcc_eq_bmul {k a b : ℕ} (ha : a < 2 ^ k) : bmulAcc k 0 a b 0 = bmul a b := by
  rw [← bpoly_eq_iff, bpoly_bmulAcc k 0 a b 0 ha, bpoly_zero, pow_zero, zero_add, one_mul,
    bpoly_mul]

private lemma bmulAcc_lt_aux : ∀ (k shift a b m acc : ℕ),
    b < 2 ^ m → acc < 2 ^ (k + shift + m) → bmulAcc k shift a b acc < 2 ^ (k + shift + m)
  | 0, _, _, _, _, _, _, hacc => hacc
  | k + 1, shift, a, b, m, acc, hb, hacc => by
    simp only [bmulAcc]
    have hsh : b <<< shift < 2 ^ (k + 1 + shift + m) := by
      rw [Nat.shiftLeft_eq]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos shift))
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hacc' :
        (if a % 2 = 1 then acc ^^^ (b <<< shift) else acc) < 2 ^ (k + (shift + 1) + m) := by
      split_ifs
      · rw [show k + (shift + 1) + m = k + 1 + shift + m by omega]
        exact Nat.xor_lt_two_pow hacc hsh
      · rw [show k + (shift + 1) + m = k + 1 + shift + m by omega]
        exact hacc
    convert bmulAcc_lt_aux k (shift + 1) (a / 2) b m _ hb hacc' using 2; omega

private lemma bmulAcc_lt (k a b m : ℕ) (hb : b < 2 ^ m) : bmulAcc k 0 a b 0 < 2 ^ (k + m) := by
  have h := bmulAcc_lt_aux k 0 a b m 0 hb (Nat.two_pow_pos _)
  simpa using h

private lemma bpopCountAcc_eq : ∀ (k m acc : ℕ),
    bpopCountAcc k m acc = acc + (Finset.univ.filter fun i : Fin k ↦ m.testBit (i : ℕ) = true).card
  | 0, _, acc => by simp [bpopCountAcc]
  | k + 1, m, acc => by
    simp only [bpopCountAcc]
    rw [bpopCountAcc_eq k (m / 2)]
    have hsplit : (Finset.univ.filter fun i : Fin (k + 1) ↦ m.testBit (i : ℕ) = true).card =
        (if m.testBit 0 = true then 1 else 0) +
          (Finset.univ.filter fun i : Fin k ↦ (m / 2).testBit (i : ℕ) = true).card := by
      rw [Fin.card_filter_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
      split_ifs <;> omega
    have hmod : (if m.testBit 0 = true then 1 else 0) = m % 2 := by
      rw [Nat.testBit_zero]
      have hlt2 : m % 2 < 2 := Nat.mod_lt m (by decide)
      by_cases h0 : m % 2 = 0
      · simp [h0]
      · have h1 : m % 2 = 1 := by omega
        simp [h1]
    omega

private lemma bpopCountAcc_eq_bpopCount {N m : ℕ} (hm : m < 2 ^ N) :
    bpopCountAcc N m 0 = bpopCount m := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [pow_zero, Nat.lt_one_iff] at hm; subst hm
    rw [← hammingNorm_polyToCodeword_bpoly (by decide : (0 : ℕ) < 2 ^ 1)]
    simp [bpopCountAcc, bpoly_zero]
  · have : NeZero N := ⟨hN0⟩
    rw [bpopCountAcc_eq N m 0, zero_add]
    have hbij : (Finset.univ.filter fun i : Fin N ↦ m.testBit (i : ℕ) = true).card =
        ((Finset.range N).filter fun i ↦ m.testBit i = true).card := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun d hd ↦ ⟨⟨d, Finset.mem_range.mp (Finset.mem_filter.mp hd).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, rfl⟩)
    rw [hbij]
    have hcard_poly : ((Finset.range N).filter fun i ↦ m.testBit i = true).card =
        hammingNorm (TauCeti.polyToCodeword N (bpoly m)) := by
      rw [hammingNorm]
      refine Finset.card_bij (fun d hd ↦ ⟨d, Finset.mem_range.mp (Finset.mem_filter.mp hd).1⟩)
        (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun c hc ↦ ⟨(c : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c.2, ?_⟩, Fin.ext rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.polyToCodeword_apply,
          bpoly_coeff] at hd ⊢
        rw [hd.2]; decide
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.polyToCodeword_apply,
          bpoly_coeff] at hc
        cases htb : m.testBit (c : ℕ)
        · rw [htb] at hc; exact absurd rfl hc
        · rfl
    rw [hcard_poly]
    exact hammingNorm_polyToCodeword_bpoly hm

/-- `8`-bit-chunked carryless product `bmulAcc8 k 0 a b 0` equals `bmul a b` for
`a < 2 ^ (8 * k)`. -/
theorem bmulAcc8_eq_bmul {k a b : ℕ} (ha : a < 2 ^ (8 * k)) : bmulAcc8 k 0 a b 0 = bmul a b := by
  rw [bmulAcc8_eq_bmulAcc, bmulAcc_eq_bmul ha]

/-- `8`-bit-chunked population count `bpopCountAcc8 k m 0` equals `bpopCount m` for
`m < 2 ^ (8 * k)`. -/
theorem bpopCountAcc8_eq_bpopCount {k m : ℕ} (hm : m < 2 ^ (8 * k)) :
    bpopCountAcc8 k m 0 = bpopCount m := by
  rw [bpopCountAcc8_eq_bpopCountAcc, bpopCountAcc_eq_bpopCount hm]

/-- Part 1 of certificate check: bounds and shift invariance. -/
@[expose] def CodeSpec.CheckBounds (s : CodeSpec) : Prop :=
  let f1 := s.N / 8 + 1
  0 < s.N ∧ s.t < s.N ∧
  s.a < 2 ^ s.N ∧ s.b < 2 ^ s.N ∧ s.c < 2 ^ s.N ∧ s.ct < 2 ^ s.N ∧ s.q < 2 ^ s.N ∧
  bremModN8 s.N (s.c <<< s.t) = s.ct ∧ bpopCountAcc8 f1 s.ct 0 = bpopCountAcc8 f1 s.c 0 ∧
  s.g ≠ 0 ∧ s.g < 2 ^ s.N ∧ s.g₁ ≠ 0 ∧ s.g₁ < 2 ^ s.N ∧
  s.d₁ < 2 ^ s.N ∧ s.d₂ < 2 ^ s.N ∧ s.d₃ < 2 ^ s.N ∧
  s.qd₁ < 2 ^ s.N ∧ s.qd₂ < 2 ^ s.N ∧ s.qd₃ < 2 ^ s.N ∧
  s.γ₁ ≠ 0 ∧ s.γ₁ < 2 ^ (2 * s.N + 1) ∧
  s.γ₂ ≠ 0 ∧ s.γ₂ < 2 ^ (2 * s.N + 1) ∧ s.q₂ ≠ 0

/-- Part 2 of certificate check: minor remainders and `g` divisibility/Bézout identities. -/
@[expose] def CodeSpec.CheckG (s : CodeSpec) : Prop :=
  let f1 := s.N / 8 + 1
  s.delta1Raw = s.d1Raw ∧
  s.delta2Raw = s.d2Raw ∧
  s.delta3Raw = s.d3Raw ∧
  bmulAcc8 f1 0 s.q s.d₁ 0 = s.qd1Raw ∧
  bmulAcc8 f1 0 s.q s.d₂ 0 = s.qd2Raw ∧
  bmulAcc8 f1 0 s.q s.d₃ 0 = s.qd3Raw ∧
  bremModN8 s.N s.d1Raw = s.d₁ ∧
  bremModN8 s.N s.d2Raw = s.d₂ ∧
  bremModN8 s.N s.d3Raw = s.d₃ ∧
  bremModN8 s.N s.qd1Raw = s.qd₁ ∧
  bremModN8 s.N s.qd2Raw = s.qd₂ ∧
  bremModN8 s.N s.qd3Raw = s.qd₃ ∧
  bmulAcc8 f1 0 s.g s.gQuots.1 0 = s.a ∧
  bmulAcc8 f1 0 s.g s.gQuots.2.1 0 = s.b ∧
  bmulAcc8 f1 0 s.g s.gQuots.2.2.1 0 = s.c ∧
  bmulAcc8 f1 0 s.g s.gQuots.2.2.2 0 = ((1 <<< s.N) ^^^ 1) ∧
  bmulAcc8 f1 0 s.a s.gBez.1 0 ^^^ bmulAcc8 f1 0 s.b s.gBez.2.1 0 ^^^
    bmulAcc8 f1 0 s.c s.gBez.2.2.1 0 ^^^
    bmulAcc8 f1 0 ((1 <<< s.N) ^^^ 1) s.gBez.2.2.2 0 = s.g

/-- Part 3 of certificate check: `g₁` divisibility/Bézout identities for `(Δᵢ)` and `(q Δᵢ)`. -/
@[expose] def CodeSpec.CheckG1 (s : CodeSpec) : Prop :=
  let f1 := s.N / 8 + 1
  let f3 := (3 * s.N + 1) / 8 + 2
  bmulAcc8 f1 0 s.g₁ s.g1Quots.1 0 = s.d1Raw ∧
  bmulAcc8 f1 0 s.g₁ s.g1Quots.2.1 0 = s.d2Raw ∧
  bmulAcc8 f1 0 s.g₁ s.g1Quots.2.2.1 0 = s.d3Raw ∧
  bmulAcc8 f1 0 s.g₁ s.g1Quots.2.2.2 0 = ((1 <<< s.N) ^^^ 1) ∧
  bmulAcc8 f3 0 s.d1Raw s.g1Bez.1 0 ^^^
    bmulAcc8 f3 0 s.d2Raw s.g1Bez.2.1 0 ^^^
    bmulAcc8 f3 0 s.d3Raw s.g1Bez.2.2.1 0 ^^^
    bmulAcc8 f1 0 ((1 <<< s.N) ^^^ 1) s.g1Bez.2.2.2 0 = s.g₁ ∧
  bmulAcc8 f1 0 s.g₁ s.g1qQuots.1 0 = s.qd₁ ∧
  bmulAcc8 f1 0 s.g₁ s.g1qQuots.2.1 0 = s.qd₂ ∧
  bmulAcc8 f1 0 s.g₁ s.g1qQuots.2.2.1 0 = s.qd₃ ∧
  bmulAcc8 f1 0 s.g₁ s.g1qQuots.2.2.2 0 = ((1 <<< s.N) ^^^ 1) ∧
  bmulAcc8 f1 0 s.qd₁ s.g1qBez.1 0 ^^^ bmulAcc8 f1 0 s.qd₂ s.g1qBez.2.1 0 ^^^
    bmulAcc8 f1 0 s.qd₃ s.g1qBez.2.2.1 0 ^^^
    bmulAcc8 f1 0 ((1 <<< s.N) ^^^ 1) s.g1qBez.2.2.2 0 = s.g₁

/-- Part 4 of certificate check: minor gcds `(γ₁, γ₂)`, quotient `q₂`, and multiplier
coprimality. -/
@[expose] def CodeSpec.CheckGamma (s : CodeSpec) : Prop :=
  let f1 := s.N / 8 + 1
  let f2 := (2 * s.N + 1) / 8 + 1
  let f3 := (3 * s.N + 1) / 8 + 2
  bmulAcc8 f2 0 s.γ₁ s.γ₁Quots.1 0 = s.a ∧
  bmulAcc8 f2 0 s.γ₁ s.γ₁Quots.2.1 0 = s.b ∧
  bmulAcc8 f2 0 s.γ₁ s.γ₁Quots.2.2 0 = s.c ∧
  bmulAcc8 f1 0 s.a s.γ₁Bez.1 0 ^^^ bmulAcc8 f1 0 s.b s.γ₁Bez.2.1 0 ^^^
    bmulAcc8 f1 0 s.c s.γ₁Bez.2.2 0 = s.γ₁ ∧
  bmulAcc8 f2 0 s.γ₂ s.γ₂Quots.1 0 = s.d1Raw ∧
  bmulAcc8 f2 0 s.γ₂ s.γ₂Quots.2.1 0 = s.d2Raw ∧
  bmulAcc8 f2 0 s.γ₂ s.γ₂Quots.2.2 0 = s.d3Raw ∧
  bmulAcc8 f3 0 s.d1Raw s.γ₂Bez.1 0 ^^^
    bmulAcc8 f3 0 s.d2Raw s.γ₂Bez.2.1 0 ^^^
    bmulAcc8 f3 0 s.d3Raw s.γ₂Bez.2.2 0 = s.γ₂ ∧
  bmulAcc8 f2 0 s.γ₁ s.q₂ 0 = s.γ₂ ∧
  bmulAcc8 f1 0 s.g₁ s.q2Quots.1 0 = s.q₂ ∧
  bmulAcc8 f1 0 s.g₁ s.q2Quots.2 0 = ((1 <<< s.N) ^^^ 1) ∧
  bmulAcc8 f2 0 s.q₂ s.q2Bez.1 0 ^^^
    bmulAcc8 f1 0 ((1 <<< s.N) ^^^ 1) s.q2Bez.2 0 = s.g₁ ∧
  bmulAcc8 f1 0 s.g₁ s.QQuot 0 = ((1 <<< s.N) ^^^ 1) ∧
  bmulAcc8 f1 0 s.q s.copBez.1 0 ^^^ bmulAcc8 f1 0 s.QQuot s.copBez.2 0 = 1

/-- Decidable certificate predicate verifying all polynomial divisibility, remainder, Bézout,
and weight identities in `s : CodeSpec`. -/
@[expose] def CodeSpec.Check (s : CodeSpec) : Prop :=
  s.CheckBounds ∧ s.CheckG ∧ s.CheckG1 ∧ s.CheckGamma

/-- Boolean checker equivalent to `CodeSpec.CheckBounds` (avoids deep `Decidable` recursion). -/
@[expose] def CodeSpec.checkBoundsBool (s : CodeSpec) : Bool :=
  let f1 := s.N / 8 + 1
  decide (0 < s.N) && decide (s.t < s.N) &&
  decide (s.a < 2 ^ s.N) && decide (s.b < 2 ^ s.N) && decide (s.c < 2 ^ s.N) &&
  decide (s.ct < 2 ^ s.N) && decide (s.q < 2 ^ s.N) &&
  (bremModN8 s.N (s.c <<< s.t) == s.ct) &&
  (bpopCountAcc8 f1 s.ct 0 == bpopCountAcc8 f1 s.c 0) &&
  decide (s.g ≠ 0) && decide (s.g < 2 ^ s.N) &&
  decide (s.g₁ ≠ 0) && decide (s.g₁ < 2 ^ s.N) &&
  decide (s.d₁ < 2 ^ s.N) && decide (s.d₂ < 2 ^ s.N) && decide (s.d₃ < 2 ^ s.N) &&
  decide (s.qd₁ < 2 ^ s.N) && decide (s.qd₂ < 2 ^ s.N) && decide (s.qd₃ < 2 ^ s.N) &&
  decide (s.γ₁ ≠ 0) && decide (s.γ₁ < 2 ^ (2 * s.N + 1)) &&
  decide (s.γ₂ ≠ 0) && decide (s.γ₂ < 2 ^ (2 * s.N + 1)) && decide (s.q₂ ≠ 0)

/-- Boolean checker equivalent to `CodeSpec.CheckG`. -/
@[expose] def CodeSpec.checkGBool (s : CodeSpec) : Bool :=
  let f1 := s.N / 8 + 1
  (s.delta1Raw == s.d1Raw) && (s.delta2Raw == s.d2Raw) && (s.delta3Raw == s.d3Raw) &&
  (bmulAcc8 f1 0 s.q s.d₁ 0 == s.qd1Raw) &&
  (bmulAcc8 f1 0 s.q s.d₂ 0 == s.qd2Raw) &&
  (bmulAcc8 f1 0 s.q s.d₃ 0 == s.qd3Raw) &&
  (bremModN8 s.N s.d1Raw == s.d₁) &&
  (bremModN8 s.N s.d2Raw == s.d₂) &&
  (bremModN8 s.N s.d3Raw == s.d₃) &&
  (bremModN8 s.N s.qd1Raw == s.qd₁) &&
  (bremModN8 s.N s.qd2Raw == s.qd₂) &&
  (bremModN8 s.N s.qd3Raw == s.qd₃) &&
  (bmulAcc8 f1 0 s.g s.gQuots.1 0 == s.a) &&
  (bmulAcc8 f1 0 s.g s.gQuots.2.1 0 == s.b) &&
  (bmulAcc8 f1 0 s.g s.gQuots.2.2.1 0 == s.c) &&
  (bmulAcc8 f1 0 s.g s.gQuots.2.2.2 0 == ((1 <<< s.N) ^^^ 1)) &&
  ((bmulAcc8 f1 0 s.a s.gBez.1 0 ^^^ bmulAcc8 f1 0 s.b s.gBez.2.1 0 ^^^
    bmulAcc8 f1 0 s.c s.gBez.2.2.1 0 ^^^
    bmulAcc8 f1 0 ((1 <<< s.N) ^^^ 1) s.gBez.2.2.2 0) == s.g)

/-- Boolean checker equivalent to `CodeSpec.CheckG1`. -/
@[expose] def CodeSpec.checkG1Bool (s : CodeSpec) : Bool :=
  let f1 := s.N / 8 + 1
  let f3 := (3 * s.N + 1) / 8 + 2
  (bmulAcc8 f1 0 s.g₁ s.g1Quots.1 0 == s.d1Raw) &&
  (bmulAcc8 f1 0 s.g₁ s.g1Quots.2.1 0 == s.d2Raw) &&
  (bmulAcc8 f1 0 s.g₁ s.g1Quots.2.2.1 0 == s.d3Raw) &&
  (bmulAcc8 f1 0 s.g₁ s.g1Quots.2.2.2 0 == ((1 <<< s.N) ^^^ 1)) &&
  ((bmulAcc8 f3 0 s.d1Raw s.g1Bez.1 0 ^^^
    bmulAcc8 f3 0 s.d2Raw s.g1Bez.2.1 0 ^^^
    bmulAcc8 f3 0 s.d3Raw s.g1Bez.2.2.1 0 ^^^
    bmulAcc8 f1 0 ((1 <<< s.N) ^^^ 1) s.g1Bez.2.2.2 0) == s.g₁) &&
  (bmulAcc8 f1 0 s.g₁ s.g1qQuots.1 0 == s.qd₁) &&
  (bmulAcc8 f1 0 s.g₁ s.g1qQuots.2.1 0 == s.qd₂) &&
  (bmulAcc8 f1 0 s.g₁ s.g1qQuots.2.2.1 0 == s.qd₃) &&
  (bmulAcc8 f1 0 s.g₁ s.g1qQuots.2.2.2 0 == ((1 <<< s.N) ^^^ 1)) &&
  ((bmulAcc8 f1 0 s.qd₁ s.g1qBez.1 0 ^^^ bmulAcc8 f1 0 s.qd₂ s.g1qBez.2.1 0 ^^^
    bmulAcc8 f1 0 s.qd₃ s.g1qBez.2.2.1 0 ^^^
    bmulAcc8 f1 0 ((1 <<< s.N) ^^^ 1) s.g1qBez.2.2.2 0) == s.g₁)

/-- Boolean checker equivalent to `CodeSpec.CheckGamma`. -/
@[expose] def CodeSpec.checkGammaBool (s : CodeSpec) : Bool :=
  let f1 := s.N / 8 + 1
  let f2 := (2 * s.N + 1) / 8 + 1
  let f3 := (3 * s.N + 1) / 8 + 2
  (bmulAcc8 f2 0 s.γ₁ s.γ₁Quots.1 0 == s.a) &&
  (bmulAcc8 f2 0 s.γ₁ s.γ₁Quots.2.1 0 == s.b) &&
  (bmulAcc8 f2 0 s.γ₁ s.γ₁Quots.2.2 0 == s.c) &&
  ((bmulAcc8 f1 0 s.a s.γ₁Bez.1 0 ^^^ bmulAcc8 f1 0 s.b s.γ₁Bez.2.1 0 ^^^
    bmulAcc8 f1 0 s.c s.γ₁Bez.2.2 0) == s.γ₁) &&
  (bmulAcc8 f2 0 s.γ₂ s.γ₂Quots.1 0 == s.d1Raw) &&
  (bmulAcc8 f2 0 s.γ₂ s.γ₂Quots.2.1 0 == s.d2Raw) &&
  (bmulAcc8 f2 0 s.γ₂ s.γ₂Quots.2.2 0 == s.d3Raw) &&
  ((bmulAcc8 f3 0 s.d1Raw s.γ₂Bez.1 0 ^^^
    bmulAcc8 f3 0 s.d2Raw s.γ₂Bez.2.1 0 ^^^
    bmulAcc8 f3 0 s.d3Raw s.γ₂Bez.2.2 0) == s.γ₂) &&
  (bmulAcc8 f2 0 s.γ₁ s.q₂ 0 == s.γ₂) &&
  (bmulAcc8 f1 0 s.g₁ s.q2Quots.1 0 == s.q₂) &&
  (bmulAcc8 f1 0 s.g₁ s.q2Quots.2 0 == ((1 <<< s.N) ^^^ 1)) &&
  ((bmulAcc8 f2 0 s.q₂ s.q2Bez.1 0 ^^^
    bmulAcc8 f1 0 ((1 <<< s.N) ^^^ 1) s.q2Bez.2 0) == s.g₁) &&
  (bmulAcc8 f1 0 s.g₁ s.QQuot 0 == ((1 <<< s.N) ^^^ 1)) &&
  ((bmulAcc8 f1 0 s.q s.copBez.1 0 ^^^ bmulAcc8 f1 0 s.QQuot s.copBez.2 0) == 1)

/-- Combined boolean certificate check equivalent to `CodeSpec.Check`. -/
@[expose] def CodeSpec.checkBool (s : CodeSpec) : Bool :=
  s.checkBoundsBool && s.checkGBool && s.checkG1Bool && s.checkGammaBool

/-- Soundness and completeness of `CodeSpec.checkBool` with respect to `CodeSpec.Check`. -/
theorem CodeSpec.checkBool_iff (s : CodeSpec) : s.checkBool = true ↔ s.Check := by
  simp [CodeSpec.checkBool, CodeSpec.checkBoundsBool, CodeSpec.checkGBool,
    CodeSpec.checkG1Bool, CodeSpec.checkGammaBool, CodeSpec.Check,
    CodeSpec.CheckBounds, CodeSpec.CheckG, CodeSpec.CheckG1, CodeSpec.CheckGamma,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

private lemma lt_two_pow_log2_succ' (m : ℕ) : m < 2 ^ (m.log2 + 1) := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split_ifs with h2
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have ih' := ih (n / 2) hlt
      rw [pow_succ']
      omega
    · rw [zero_add, pow_one]
      omega

private lemma lt_two_pow_of_bmul_eq {a b c k : ℕ} (hk : 0 < k) (hc0 : c ≠ 0) (hc : c < 2 ^ k)
    (hmul : bmul a b = c) : b < 2 ^ k := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : bpoly c = 0 := by rw [← hmul, bpoly_mul, bpoly_zero, mul_zero]
    exact hc0 ((bpoly_eq_zero_iff c).mp this)
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : bpoly c = 0 := by rw [← hmul, bpoly_mul, bpoly_zero, zero_mul]
    exact hc0 ((bpoly_eq_zero_iff c).mp this)
  have hdeg_c : c.log2 < k := by
    have h := natDegree_bpoly_lt_of_lt hk hc
    rwa [natDegree_bpoly hc0] at h
  have hdeg_mul : (bpoly a * bpoly b).natDegree = (bpoly a).natDegree + (bpoly b).natDegree :=
    Polynomial.natDegree_mul ((bpoly_eq_zero_iff a).not.mpr ha0)
      ((bpoly_eq_zero_iff b).not.mpr hb0)
  rw [← bpoly_mul, hmul, natDegree_bpoly hc0, natDegree_bpoly hb0] at hdeg_mul
  exact lt_of_lt_of_le (lt_two_pow_log2_succ' b) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Soundness of `CodeSpec.Check`: any `s : CodeSpec` satisfying `s.Check` has exact polynomial
gcds `g` and `g₁`, exact ranks `2 N - deg g - deg g₁` and `N - deg g₁`, CSS dimension
`deg g + 2 deg g₁`, row weights `w_X` and `w_Z`, `IsCoprime q ((x^N + 1) / g₁)`, and parity-check
invariance `(blockCirculant N HZ).checkedBy = (blockCirculant N HZ0).checkedBy`. -/
theorem CodeSpec.holds (s : CodeSpec) (hs : s.Check) :
    let _ : NeZero s.N := ⟨Nat.ne_of_gt hs.1.1⟩
    let pa := bpoly s.a; let pb := bpoly s.b; let pc := bpoly s.c
    let pq := bpoly s.q; let pg := bpoly s.g; let pg₁ := bpoly s.g₁
    let HX := shiftedTwoByThreeHX s.N s.t pa pb pc
    let HZ := shiftedTwoByThreeHZ s.N s.t pq pa pb pc
    let HZ0 := shiftedTwoByThreeHZ s.N s.t 1 pa pb pc
    EuclideanDomain.gcd pa (EuclideanDomain.gcd pb (EuclideanDomain.gcd pc (polyModulus s.N))) =
      pg ∧
    pg.natDegree = s.g.log2 ∧
    EuclideanDomain.gcd (shiftMinor1 pa pb pc)
      (EuclideanDomain.gcd (shiftMinor2 s.t pa pb pc)
        (EuclideanDomain.gcd (shiftMinor3 s.t pa pb pc) (polyModulus s.N))) = pg₁ ∧
    pg₁.natDegree = s.g₁.log2 ∧
    (blockCirculant s.N HX).rank = 2 * s.N - s.g.log2 - s.g₁.log2 ∧
    (blockCirculant s.N HZ).rank = s.N - s.g₁.log2 ∧
    cssDimension s.N HX HZ = s.g.log2 + 2 * s.g₁.log2 ∧
    (∀ r, hammingNorm ((blockCirculant s.N HX).row r) =
      bpopCount s.a + bpopCount s.b + bpopCount s.c) ∧
    (∀ r, hammingNorm ((blockCirculant s.N HZ).row r) =
      bpopCount s.qd₁ + bpopCount s.qd₂ + bpopCount s.qd₃) ∧
    IsCoprime pq (polyModulus s.N / pg₁) ∧
    (blockCirculant s.N HZ).checkedBy = (blockCirculant s.N HZ0).checkedBy := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
  unfold CodeSpec.CheckBounds at hs1
  unfold CodeSpec.CheckG at hs2
  unfold CodeSpec.CheckG1 at hs3
  unfold CodeSpec.CheckGamma at hs4
  dsimp only at hs1 hs2 hs3 hs4
  simp only [bmulAcc8_eq_bmulAcc, bpopCountAcc8_eq_bpopCountAcc] at hs1 hs2 hs3 hs4
  obtain ⟨hN, htN, haN, hbN, hcN, hctN, hqN, hrct, hpopct,
    hg0, hgN, hg10, hg1N, hd1N, hd2N, hd3N, hqd1N, hqd2N, hqd3N, hγ10, hγ1N, hγ20, hγ2N, _⟩ := hs1
  obtain ⟨hd1raw, hd2raw, hd3raw, hqd1raw, hqd2raw, hqd3raw,
    hrd1, hrd2, hrd3, hrqd1, hrqd2, hrqd3, hgqa, hgqb, hgqc, hgqm, hgbez⟩ := hs2
  obtain ⟨hg1qd1, hg1qd2, hg1qd3, hg1qm, hg1bez, hg1qqd1, hg1qqd2, hg1qqd3, hg1qqm, hg1qbez⟩ := hs3
  obtain ⟨hγ1qa, hγ1qb, hγ1qc, hγ1bez, hγ2qd1, hγ2qd2, hγ2qd3, hγ2bez,
    hq2mul, hq2q1, hq2q2, hq2bez, hQmul, hcopbez⟩ := hs4
  rw [← hd1raw] at hrd1 hg1qd1 hg1bez hγ2qd1 hγ2bez
  rw [← hd2raw] at hrd2 hg1qd2 hg1bez hγ2qd2 hγ2bez
  rw [← hd3raw] at hrd3 hg1qd3 hg1bez hγ2qd3 hγ2bez
  rw [← hqd1raw] at hrqd1
  rw [← hqd2raw] at hrqd2
  rw [← hqd3raw] at hrqd3
  let _ : NeZero s.N := ⟨Nat.ne_of_gt hN⟩
  dsimp only
  have hlt1 : ∀ m : ℕ, m < 2 ^ s.N → m < 2 ^ (8 * (s.N / 8 + 1)) := fun m hm ↦
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  have hmN1 : ((1 <<< s.N) ^^^ 1) < 2 ^ (8 * (s.N / 8 + 1)) := by
    rw [Nat.one_shiftLeft]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) (by omega))
      (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hmN0 : ((1 <<< s.N) ^^^ 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x ↦ x.testBit 0) h0
    rw [Nat.testBit_xor] at h1
    simp [Nat.ne_of_gt hN] at h1
  have hlt2 : ∀ m : ℕ, m < 2 ^ (2 * s.N + 1) → m < 2 ^ (8 * ((2 * s.N + 1) / 8 + 1)) := fun m hm ↦
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  have hd1_raw_lt3 : s.delta1Raw < 2 ^ (8 * ((3 * s.N + 1) / 8 + 2)) := by
    simp only [CodeSpec.delta1Raw, bmulAcc8_eq_bmulAcc]
    exact Nat.xor_lt_two_pow
      (lt_of_lt_of_le (bmulAcc_lt (8 * (s.N / 8 + 1)) s.b s.b s.N hbN)
        (Nat.pow_le_pow_right (by decide) (by omega)))
      (lt_of_lt_of_le (bmulAcc_lt (8 * (s.N / 8 + 1)) s.a s.c s.N hcN)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have hd2_raw_lt3 : s.delta2Raw < 2 ^ (8 * ((3 * s.N + 1) / 8 + 2)) := by
    simp only [CodeSpec.delta2Raw, bmulAcc8_eq_bmulAcc]
    refine Nat.xor_lt_two_pow
      (lt_of_lt_of_le (bmulAcc_lt (8 * (s.N / 8 + 1)) s.a s.b s.N hbN)
        (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    rw [Nat.shiftLeft_eq]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (bmulAcc_lt (8 * (s.N / 8 + 1)) s.c s.c s.N hcN)
        (Nat.two_pow_pos s.t))
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hd3_raw_lt3 : s.delta3Raw < 2 ^ (8 * ((3 * s.N + 1) / 8 + 2)) := by
    simp only [CodeSpec.delta3Raw, bmulAcc8_eq_bmulAcc]
    refine Nat.xor_lt_two_pow
      (lt_of_lt_of_le (bmulAcc_lt (8 * (s.N / 8 + 1)) s.a s.a s.N haN)
        (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    rw [Nat.shiftLeft_eq]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (bmulAcc_lt (8 * (s.N / 8 + 1)) s.b s.c s.N hcN)
        (Nat.two_pow_pos s.t))
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  rw [bmulAcc_eq_bmul (hlt1 s.q hqN)] at hrqd1 hrqd2 hrqd3 hcopbez
  rw [bmulAcc_eq_bmul (hlt1 s.g hgN)] at hgqa hgqb hgqc hgqm
  rw [bmulAcc_eq_bmul (hlt1 s.a haN), bmulAcc_eq_bmul (hlt1 s.b hbN),
    bmulAcc_eq_bmul (hlt1 s.c hcN), bmulAcc_eq_bmul hmN1] at hgbez
  rw [bmulAcc_eq_bmul (hlt1 s.g₁ hg1N)] at hg1qd1 hg1qd2 hg1qd3 hg1qm hg1qqd1 hg1qqd2 hg1qqd3
  rw [bmulAcc_eq_bmul (hlt1 s.g₁ hg1N)] at hg1qqm hq2q1 hq2q2 hQmul
  rw [bmulAcc_eq_bmul hd1_raw_lt3, bmulAcc_eq_bmul hd2_raw_lt3, bmulAcc_eq_bmul hd3_raw_lt3,
    bmulAcc_eq_bmul hmN1] at hg1bez
  rw [bmulAcc_eq_bmul (hlt1 s.qd₁ hqd1N), bmulAcc_eq_bmul (hlt1 s.qd₂ hqd2N),
    bmulAcc_eq_bmul (hlt1 s.qd₃ hqd3N), bmulAcc_eq_bmul hmN1] at hg1qbez
  rw [bmulAcc_eq_bmul (hlt2 s.γ₁ hγ1N)] at hγ1qa hγ1qb hγ1qc hq2mul
  rw [bmulAcc_eq_bmul (hlt1 s.a haN), bmulAcc_eq_bmul (hlt1 s.b hbN),
    bmulAcc_eq_bmul (hlt1 s.c hcN)] at hγ1bez
  rw [bmulAcc_eq_bmul (hlt2 s.γ₂ hγ2N)] at hγ2qd1 hγ2qd2 hγ2qd3
  rw [bmulAcc_eq_bmul hd1_raw_lt3, bmulAcc_eq_bmul hd2_raw_lt3,
    bmulAcc_eq_bmul hd3_raw_lt3] at hγ2bez
  have hq2_lt : s.q₂ < 2 ^ (8 * ((2 * s.N + 1) / 8 + 1)) :=
    lt_two_pow_of_bmul_eq (by omega) hγ20 (hlt2 s.γ₂ hγ2N) hq2mul
  have hQQuot_lt : s.QQuot < 2 ^ (8 * (s.N / 8 + 1)) :=
    lt_two_pow_of_bmul_eq (by omega) hmN0 hmN1 hQmul
  rw [bmulAcc_eq_bmul hq2_lt, bmulAcc_eq_bmul hmN1] at hq2bez
  rw [bmulAcc_eq_bmul hQQuot_lt] at hcopbez
  have hd1_eq : bpoly s.delta1Raw = shiftMinor1 (bpoly s.a) (bpoly s.b) (bpoly s.c) := by
    simp only [CodeSpec.delta1Raw, bmulAcc8_eq_bmulAcc, bmulAcc_eq_bmul (hlt1 s.b hbN),
      bmulAcc_eq_bmul (hlt1 s.a haN), bpoly_xor, bpoly_mul, shiftMinor1_def, sq]
  have hd2_eq : bpoly s.delta2Raw = shiftMinor2 s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) := by
    simp only [CodeSpec.delta2Raw, bmulAcc8_eq_bmulAcc, bmulAcc_eq_bmul (hlt1 s.a haN),
      bmulAcc_eq_bmul (hlt1 s.c hcN), bpoly_xor, bpoly_shiftLeft, bpoly_mul, shiftMinor2_def, sq]
  have hd3_eq : bpoly s.delta3Raw = shiftMinor3 s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) := by
    simp only [CodeSpec.delta3Raw, bmulAcc8_eq_bmulAcc, bmulAcc_eq_bmul (hlt1 s.a haN),
      bmulAcc_eq_bmul (hlt1 s.b hbN), bpoly_xor, bpoly_shiftLeft, bpoly_mul, shiftMinor3_def, sq]
    ring
  have hbez_swap : ∀ a u : ℕ, bmul u a = bmul a u := fun a u ↦ by
    rw [← bpoly_eq_iff, bpoly_mul, bpoly_mul, mul_comm]
  have hpopct' : bpopCount s.ct = bpopCount s.c := by
    have hct1 : s.ct < 2 ^ (8 * (s.N / 8 + 1)) := hlt1 s.ct hctN
    have hc1 : s.c < 2 ^ (8 * (s.N / 8 + 1)) := hlt1 s.c hcN
    rw [← bpopCountAcc_eq_bpopCount hct1, ← bpopCountAcc_eq_bpopCount hc1, hpopct]
  have hgcd_g : EuclideanDomain.gcd (bpoly s.a)
      (EuclideanDomain.gcd (bpoly s.b) (EuclideanDomain.gcd (bpoly s.c) (polyModulus s.N))) =
      bpoly s.g := by
    have hbez0 : bmul s.gBez.1 s.a ^^^ bmul s.gBez.2.1 s.b ^^^
        bmul s.gBez.2.2.1 s.c ^^^ bmul s.gBez.2.2.2 ((1 <<< s.N) ^^^ 1) = s.g := by
      rwa [hbez_swap s.a, hbez_swap s.b, hbez_swap s.c, hbez_swap ((1 <<< s.N) ^^^ 1)]
    rw [← bpoly_polyModulus s.N]
    exact gcd4_eq_bpoly hgqa hgqb hgqc hgqm hbez0
  have hgcd_g1 : EuclideanDomain.gcd (shiftMinor1 (bpoly s.a) (bpoly s.b) (bpoly s.c))
      (EuclideanDomain.gcd (shiftMinor2 s.t (bpoly s.a) (bpoly s.b) (bpoly s.c))
        (EuclideanDomain.gcd (shiftMinor3 s.t (bpoly s.a) (bpoly s.b) (bpoly s.c))
          (polyModulus s.N))) = bpoly s.g₁ := by
    have hbez1 : bmul s.g1Bez.1 s.delta1Raw ^^^ bmul s.g1Bez.2.1 s.delta2Raw ^^^
        bmul s.g1Bez.2.2.1 s.delta3Raw ^^^
        bmul s.g1Bez.2.2.2 ((1 <<< s.N) ^^^ 1) = s.g₁ := by
      rwa [hbez_swap s.delta1Raw, hbez_swap s.delta2Raw, hbez_swap s.delta3Raw,
        hbez_swap ((1 <<< s.N) ^^^ 1)]
    rw [← hd1_eq, ← hd2_eq, ← hd3_eq, ← bpoly_polyModulus s.N]
    exact gcd4_eq_bpoly hg1qd1 hg1qd2 hg1qd3 hg1qm hbez1
  let MX : Matrix (Fin 2) (Fin 3) (ZMod 2)[X] :=
    !![bpoly s.a, bpoly s.b, bpoly s.c; X ^ s.t * bpoly s.c, bpoly s.a, bpoly s.b]
  have hHX_tr : (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c)).map
      (polyTranspose s.N) = MX.map (polyQuotMk s.N) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.map_apply, Matrix.map_apply, shiftedTwoByThreeHX_apply]
        dsimp [MX]
        exact polyTranspose_involutive s.N _
  have hgamX1 : gammaMinor MX 1 = bpoly s.γ₁ := by
    have hγ1bez' : bmul s.γ₁Bez.1 s.a ^^^ bmul s.γ₁Bez.2.1 s.b ^^^ bmul s.γ₁Bez.2.2 s.c = s.γ₁ := by
      rwa [hbez_swap s.a, hbez_swap s.b, hbez_swap s.c]
    rw [← gcd3_eq_bpoly hγ1qa hγ1qb hγ1qc hγ1bez']
    refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
    · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_)
      · have h0 := gammaMinor_dvd_minorDet MX (I := ({0} : Finset (Fin 2)))
          (K := ({0} : Finset (Fin 3)))
          (by decide : ({0} : Finset (Fin 2)).card = 1)
          (by decide : ({0} : Finset (Fin 3)).card = 1)
        rwa [minorDet_singleton] at h0
      · have h1 := gammaMinor_dvd_minorDet MX (I := ({0} : Finset (Fin 2)))
          (K := ({1} : Finset (Fin 3)))
          (by decide : ({0} : Finset (Fin 2)).card = 1)
          (by decide : ({1} : Finset (Fin 3)).card = 1)
        rwa [minorDet_singleton] at h1
      · have h2 := gammaMinor_dvd_minorDet MX (I := ({0} : Finset (Fin 2)))
          (K := ({2} : Finset (Fin 3)))
          (by decide : ({0} : Finset (Fin 2)).card = 1)
          (by decide : ({2} : Finset (Fin 3)).card = 1)
        rwa [minorDet_singleton] at h2
    · refine dvd_gammaMinor MX fun I K hI hK ↦ ?_
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hI; obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hK
      rw [minorDet_singleton]
      have ha :=
        EuclideanDomain.gcd_dvd_left (bpoly s.a) (EuclideanDomain.gcd (bpoly s.b) (bpoly s.c))
      have hb := dvd_trans (EuclideanDomain.gcd_dvd_right (bpoly s.a) _)
        (EuclideanDomain.gcd_dvd_left (bpoly s.b) (bpoly s.c))
      have hc := dvd_trans (EuclideanDomain.gcd_dvd_right (bpoly s.a) _)
        (EuclideanDomain.gcd_dvd_right (bpoly s.b) (bpoly s.c))
      fin_cases r <;> fin_cases c <;> simp only [MX, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      · exact ha
      · exact hb
      · exact hc
      · exact dvd_mul_of_dvd_right hc _
      · exact ha
      · exact hb
  have hgamX2 : gammaMinor MX 2 = bpoly s.γ₂ := by
    have hγ2bez' : bmul s.γ₂Bez.1 s.delta1Raw ^^^ bmul s.γ₂Bez.2.1 s.delta2Raw ^^^
        bmul s.γ₂Bez.2.2 s.delta3Raw = s.γ₂ := by
      rwa [hbez_swap s.delta1Raw, hbez_swap s.delta2Raw, hbez_swap s.delta3Raw]
    rw [← gcd3_eq_bpoly hγ2qd1 hγ2qd2 hγ2qd3 hγ2bez', hd1_eq, hd2_eq, hd3_eq]
    have hminor : ∀ (c₁ c₂ : Fin 3) (hc : c₁ < c₂),
        minorDet MX Finset.univ ({c₁, c₂} : Finset (Fin 3)) (by simp)
          (Finset.card_pair (ne_of_lt hc)) = MX 0 c₁ * MX 1 c₂ + MX 0 c₂ * MX 1 c₁ := by
      intro c₁ c₂ hc
      obtain ⟨hc0, hc1⟩ := orderEmb_pair_eq hc (Finset.card_pair (ne_of_lt hc))
      have hcard2 : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
      set er := (Finset.univ : Finset (Fin 2)).orderEmbOfFin hcard2
      have hlt : (er 0).1 < (er 1).1 := er.strictMono (by decide : (0 : Fin 2) < 1)
      have hb0 : (er 0).1 < 2 := (er 0).2
      have hb1 : (er 1).1 < 2 := (er 1).2
      have hr0 : er 0 = 0 := Fin.ext (by omega)
      have hr1 : er 1 = 1 := Fin.ext (by omega)
      have hmat : MX.submatrix er
          (({c₁, c₂} : Finset (Fin 3)).orderEmbOfFin (Finset.card_pair (ne_of_lt hc))) =
          !![MX 0 c₁, MX 0 c₂; MX 1 c₁, MX 1 c₂] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hr0, hr1, hc0, hc1]
      change (MX.submatrix _ _).det = _; rw [hmat, det2_zmod2]
    have hcard12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    have hcard02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    have hcard01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hm12 : minorDet MX Finset.univ ({1, 2} : Finset (Fin 3)) (by simp) hcard12 =
        shiftMinor1 (bpoly s.a) (bpoly s.b) (bpoly s.c) := by
      rw [hminor 1 2 (by decide)]; simp [MX, shiftMinor1_def, sq, mul_comm (bpoly s.c)]
    have hm02 : minorDet MX Finset.univ ({0, 2} : Finset (Fin 3)) (by simp) hcard02 =
        shiftMinor2 s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) := by
      rw [hminor 0 2 (by decide)]; simp [MX, shiftMinor2_def]; ring
    have hm01 : minorDet MX Finset.univ ({0, 1} : Finset (Fin 3)) (by simp) hcard01 =
        shiftMinor3 s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) := by
      rw [hminor 0 1 (by decide)]; simp [MX, shiftMinor3_def]; ring
    refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
    · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_)
      · rw [← hm12]; exact gammaMinor_dvd_minorDet MX _ _
      · rw [← hm02]; exact gammaMinor_dvd_minorDet MX _ _
      · rw [← hm01]; exact gammaMinor_dvd_minorDet MX _ _
    · refine dvd_gammaMinor MX fun I K hI hK ↦ ?_
      have hI_eq : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
      subst hI_eq
      have hK_cases : K = {1, 2} ∨ K = {0, 2} ∨ K = {0, 1} := by
        have hsub : K ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK⟩
        fin_cases K <;>
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hsub <;>
          first | exact absurd hsub (by decide) | decide
      rcases hK_cases with rfl | rfl | rfl
      · rw [hm12]; exact EuclideanDomain.gcd_dvd_left _ _
      · rw [hm02]
        exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
      · rw [hm01]
        exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hinvX1 : invariantFactor s.N MX 1 = bpoly s.g := by
    have hγ1bez' : bmul s.γ₁Bez.1 s.a ^^^ bmul s.γ₁Bez.2.1 s.b ^^^ bmul s.γ₁Bez.2.2 s.c = s.γ₁ := by
      rwa [hbez_swap s.a, hbez_swap s.b, hbez_swap s.c]
    rw [invariantFactor_def, Nat.sub_self, gammaMinor_zero, hgamX1, EuclideanDomain.div_one,
      ← gcd3_eq_bpoly hγ1qa hγ1qb hγ1qc hγ1bez']
    refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
    · rw [← hgcd_g]
      refine EuclideanDomain.dvd_gcd ?_
        (EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_))
      · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
      · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
      · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
      · exact EuclideanDomain.gcd_dvd_right _ _
    · rw [← hgcd_g]
      refine EuclideanDomain.dvd_gcd
        (EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_)) ?_
      · exact EuclideanDomain.gcd_dvd_left _ _
      · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
      · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
      · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hinvX2 : invariantFactor s.N MX 2 = bpoly s.g₁ := by
    have hdiv : bpoly s.γ₂ / bpoly s.γ₁ = bpoly s.q₂ := by
      have hne : bpoly s.γ₁ ≠ 0 := by rw [ne_eq, bpoly_eq_zero_iff]; exact hγ10
      rw [show bpoly s.γ₂ = bpoly s.γ₁ * bpoly s.q₂ by rw [← bpoly_mul, hq2mul],
        mul_div_cancel_left₀ _ hne]
    have hq2bez' : bmul s.q2Bez.1 s.q₂ ^^^ bmul s.q2Bez.2 ((1 <<< s.N) ^^^ 1) = s.g₁ := by
      rwa [hbez_swap s.q₂, hbez_swap ((1 <<< s.N) ^^^ 1)]
    rw [invariantFactor_def, show 2 - 1 = 1 by decide, hgamX1, hgamX2, hdiv,
      ← bpoly_polyModulus s.N]
    exact gcd2_eq_bpoly hq2q1 hq2q2 hq2bez'
  have hrkX : (blockCirculant s.N
      (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c))).rank =
      2 * s.N - s.g.log2 - s.g₁.log2 := by
    rw [← rank_blockCirculant_map_polyTranspose, hHX_tr, rank_blockCirculant_eq s.N MX]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide), hinvX1, hinvX2,
      natDegree_bpoly hg0, natDegree_bpoly hg10]
    omega
  let MZ : Matrix (Fin 1) (Fin 3) (ZMod 2)[X] :=
    Matrix.of fun _ j ↦ match j with | 0 => bpoly s.qd₁ | 1 => bpoly s.qd₂ | 2 => bpoly s.qd₃
  have hHZ_map : shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c) =
      MZ.map (polyQuotMk s.N) := by
    ext _ j; fin_cases j
    · simp only [shiftedTwoByThreeHZ_apply, MZ, Matrix.of_apply, Matrix.map_apply]
      rw [← hd1_eq, ← polyQuotMk_bremModN8 s.N s.delta1Raw, hrd1,
        ← map_mul, ← bpoly_mul, ← polyQuotMk_bremModN8 s.N (bmul s.q s.d₁), hrqd1]
    · simp only [shiftedTwoByThreeHZ_apply, MZ, Matrix.of_apply, Matrix.map_apply]
      rw [← hd2_eq, ← polyQuotMk_bremModN8 s.N s.delta2Raw, hrd2,
        ← map_mul, ← bpoly_mul, ← polyQuotMk_bremModN8 s.N (bmul s.q s.d₂), hrqd2]
    · simp only [shiftedTwoByThreeHZ_apply, MZ, Matrix.of_apply, Matrix.map_apply]
      rw [← hd3_eq, ← polyQuotMk_bremModN8 s.N s.delta3Raw, hrd3,
        ← map_mul, ← bpoly_mul, ← polyQuotMk_bremModN8 s.N (bmul s.q s.d₃), hrqd3]
  have hgamZ1 : gammaMinor MZ 1 =
      EuclideanDomain.gcd (bpoly s.qd₁) (EuclideanDomain.gcd (bpoly s.qd₂) (bpoly s.qd₃)) := by
    refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
    · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.dvd_gcd ?_ ?_)
      · have h0 := gammaMinor_dvd_minorDet MZ (I := ({0} : Finset (Fin 1)))
          (K := ({0} : Finset (Fin 3)))
          (by decide : ({0} : Finset (Fin 1)).card = 1)
          (by decide : ({0} : Finset (Fin 3)).card = 1)
        rwa [minorDet_singleton] at h0
      · have h1 := gammaMinor_dvd_minorDet MZ (I := ({0} : Finset (Fin 1)))
          (K := ({1} : Finset (Fin 3)))
          (by decide : ({0} : Finset (Fin 1)).card = 1)
          (by decide : ({1} : Finset (Fin 3)).card = 1)
        rwa [minorDet_singleton] at h1
      · have h2 := gammaMinor_dvd_minorDet MZ (I := ({0} : Finset (Fin 1)))
          (K := ({2} : Finset (Fin 3)))
          (by decide : ({0} : Finset (Fin 1)).card = 1)
          (by decide : ({2} : Finset (Fin 3)).card = 1)
        rwa [minorDet_singleton] at h2
    · refine dvd_gammaMinor MZ fun I K hI hK ↦ ?_
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hI; obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hK
      have hr0 : r = 0 := Subsingleton.elim r 0; subst hr0; rw [minorDet_singleton]
      fin_cases c <;> simp only [MZ, Matrix.of_apply]
      · exact EuclideanDomain.gcd_dvd_left _ _
      · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
      · exact dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hinvZ1 : invariantFactor s.N MZ 1 = bpoly s.g₁ := by
    rw [invariantFactor_def, Nat.sub_self, gammaMinor_zero, hgamZ1, EuclideanDomain.div_one,
      ← bpoly_polyModulus s.N]
    have hassoc : EuclideanDomain.gcd
        (EuclideanDomain.gcd (bpoly s.qd₁) (EuclideanDomain.gcd (bpoly s.qd₂) (bpoly s.qd₃)))
        (bpoly ((1 <<< s.N) ^^^ 1)) =
        EuclideanDomain.gcd (bpoly s.qd₁)
          (EuclideanDomain.gcd (bpoly s.qd₂)
            (EuclideanDomain.gcd (bpoly s.qd₃) (bpoly ((1 <<< s.N) ^^^ 1)))) := by
      refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
      · refine EuclideanDomain.dvd_gcd
          (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
          (EuclideanDomain.dvd_gcd
            (dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
              (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)))
            (EuclideanDomain.dvd_gcd
              (dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
                (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
              (EuclideanDomain.gcd_dvd_right _ _)))
      · refine EuclideanDomain.dvd_gcd
          (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
            (EuclideanDomain.dvd_gcd
              (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
              (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
                (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
                  (EuclideanDomain.gcd_dvd_left _ _)))))
          (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
            (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hbez1q : bmul s.g1qBez.1 s.qd₁ ^^^ bmul s.g1qBez.2.1 s.qd₂ ^^^
        bmul s.g1qBez.2.2.1 s.qd₃ ^^^
        bmul s.g1qBez.2.2.2 ((1 <<< s.N) ^^^ 1) = s.g₁ := by
      rwa [hbez_swap s.qd₁, hbez_swap s.qd₂, hbez_swap s.qd₃, hbez_swap ((1 <<< s.N) ^^^ 1)]
    rw [hassoc]
    exact gcd4_eq_bpoly hg1qqd1 hg1qqd2 hg1qqd3 hg1qqm hbez1q
  have hrkZ : (blockCirculant s.N
      (shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c))).rank =
      s.N - s.g₁.log2 := by
    rw [hHZ_map, rank_blockCirculant_eq s.N MZ, Finset.Icc_self, Finset.sum_singleton, hinvZ1,
      natDegree_bpoly hg10, one_mul]
  have hdim : cssDimension s.N
      (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c))
      (shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c)) =
      s.g.log2 + 2 * s.g₁.log2 := by
    have hg_le : s.g.log2 ≤ s.N := by
      have h := natDegree_bpoly_lt_of_lt hN hgN; rw [natDegree_bpoly hg0] at h; omega
    have hg1_le : s.g₁.log2 ≤ s.N := by
      have h := natDegree_bpoly_lt_of_lt hN hg1N; rw [natDegree_bpoly hg10] at h; omega
    rw [cssDimension_eq_sub_rank, Fintype.card_fin, hrkX, hrkZ]; omega
  have hrow_wt : ∀ (z0 z1 z2 : PolyQuotRing s.N) (m0 m1 m2 : ℕ),
      m0 < 2 ^ s.N → m1 < 2 ^ s.N → m2 < 2 ^ s.N →
      z0 = polyQuotMk s.N (bpoly m0) → z1 = polyQuotMk s.N (bpoly m1) →
      z2 = polyQuotMk s.N (bpoly m2) →
      ∀ r : Fin s.N,
        hammingNorm (fun jc : Fin 3 × Fin s.N ↦
          polyCirculant s.N (match jc.1 with | 0 => z0 | 1 => z1 | 2 => z2) r jc.2) =
          bpopCount m0 + bpopCount m1 + bpopCount m2 := by
    intro z0 z1 z2 m0 m1 m2 hm0 hm1 hm2 hz0 hz1 hz2 r
    have hsplit : ∀ f : Fin 3 × Fin s.N → ZMod 2,
        hammingNorm f = hammingNorm (fun c ↦ f (0, c)) + hammingNorm (fun c ↦ f (1, c)) +
          hammingNorm (fun c ↦ f (2, c)) := by
      intro f
      simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    rw [hsplit]
    have hblock : ∀ (z : PolyQuotRing s.N) (m : ℕ),
        m < 2 ^ s.N → z = polyQuotMk s.N (bpoly m) →
        hammingNorm (fun c : Fin s.N ↦ polyCirculant s.N z r c) = bpopCount m := by
      intro z m hm hz; subst hz
      have hbij : hammingNorm (fun c : Fin s.N ↦ polyCirculant s.N (polyQuotMk s.N (bpoly m)) r c) =
          hammingNorm (TauCeti.polyToCodeword s.N (bpoly m)) := by
        rw [hammingNorm, hammingNorm]
        refine Finset.card_bij (fun c _ ↦ c - r) (fun c hc ↦ ?_)
          (fun _ _ _ _ h ↦ sub_left_inj.mp h) (fun d hd ↦ ⟨d + r, ?_, add_sub_cancel_right d r⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyCirculant_apply,
            polyRep_mk_bpoly hm, TauCeti.polyToCodeword_apply] at hc ⊢; exact hc
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyCirculant_apply,
            polyRep_mk_bpoly hm, TauCeti.polyToCodeword_apply, add_sub_cancel_right] at hd ⊢
          exact hd
      rw [hbij, hammingNorm_polyToCodeword_bpoly hm]
    simp only; rw [hblock z0 m0 hm0 hz0, hblock z1 m1 hm1 hz1, hblock z2 m2 hm2 hz2]
  have hbtr_lt : ∀ m : ℕ, m < 2 ^ s.N → btranspose s.N m < 2 ^ s.N := by
    intro m _
    have hstep : ∀ (L : List ℕ) (acc : ℕ), acc < 2 ^ s.N → (∀ x ∈ L, x < s.N) →
        L.foldl (btransposeStep s.N m) acc < 2 ^ s.N := by
      intro L; induction L with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hL; simp only [List.foldl_cons]
        refine ih _ ?_ (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
        rw [btransposeStep_def]; split_ifs
        · refine Nat.xor_lt_two_pow hacc ?_
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hN)
        · exact hacc
    exact hstep (List.range s.N) 0 (Nat.two_pow_pos s.N) (fun x hx ↦ List.mem_range.mp hx)
  have htr_pop : ∀ m : ℕ, m < 2 ^ s.N → bpopCount (btranspose s.N m) = bpopCount m := by
    intro m hm
    rw [← hammingNorm_polyToCodeword_bpoly (hbtr_lt m hm), ← hammingNorm_polyToCodeword_bpoly hm,
      hammingNorm, hammingNorm]
    have hcoeff : ∀ c : Fin s.N,
        (bpoly (btranspose s.N m)).coeff (c : ℕ) = (bpoly m).coeff ((-c : Fin s.N) : ℕ) := by
      intro c
      have h1 : (bpoly (btranspose s.N m)).coeff (c : ℕ) =
          polyCirculant s.N (polyQuotMk s.N (bpoly (btranspose s.N m))) 0 c := by
        rw [polyCirculant_apply, polyRep_mk_bpoly (hbtr_lt m hm), sub_zero]
      rw [h1, ← polyTranspose_mk_bpoly hm, polyCirculant_polyTranspose, Matrix.transpose_apply,
        polyCirculant_apply, polyRep_mk_bpoly hm, zero_sub]
    refine Finset.card_bij (fun c _ ↦ -c) (fun c hc ↦ ?_)
      (fun _ _ _ _ h ↦ neg_inj.mp h) (fun d hd ↦ ⟨-d, ?_, neg_neg d⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.polyToCodeword_apply,
        ← hcoeff] at hc ⊢; exact hc
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.polyToCodeword_apply,
        hcoeff, neg_neg] at hd ⊢; exact hd
  have hwtX : ∀ r : Fin 2 × Fin s.N,
      hammingNorm ((blockCirculant s.N
        (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c))).row r) =
      bpopCount s.a + bpopCount s.b + bpopCount s.c := by
    intro ⟨i, r⟩; fin_cases i
    · have hrow_eq : (blockCirculant s.N
          (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c))).row
            ((fun i ↦ i) ⟨0, by decide⟩, r) =
          fun jc : Fin 3 × Fin s.N ↦
            polyCirculant s.N
              (match jc.1 with
              | 0 => (polyTranspose s.N) ((polyQuotMk s.N) (bpoly s.a))
              | 1 => (polyTranspose s.N) ((polyQuotMk s.N) (bpoly s.b))
              | 2 => (polyTranspose s.N) ((polyQuotMk s.N) (bpoly s.c))) r jc.2 := by
        ext ⟨j, c⟩; fin_cases j <;> rfl
      rw [hrow_eq]
      have hrow0 := hrow_wt
        (polyTranspose s.N (polyQuotMk s.N (bpoly s.a)))
        (polyTranspose s.N (polyQuotMk s.N (bpoly s.b)))
        (polyTranspose s.N (polyQuotMk s.N (bpoly s.c)))
        (btranspose s.N s.a) (btranspose s.N s.b) (btranspose s.N s.c)
        (hbtr_lt s.a haN) (hbtr_lt s.b hbN) (hbtr_lt s.c hcN)
        (polyTranspose_mk_bpoly haN) (polyTranspose_mk_bpoly hbN) (polyTranspose_mk_bpoly hcN) r
      rw [htr_pop s.a haN, htr_pop s.b hbN, htr_pop s.c hcN] at hrow0; exact hrow0
    · have hrow_eq : (blockCirculant s.N
          (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c))).row
            ((fun i ↦ i) ⟨1, by decide⟩, r) =
          fun jc : Fin 3 × Fin s.N ↦
            polyCirculant s.N
              (match jc.1 with
              | 0 => shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 0
              | 1 => shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 1
              | 2 => shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 2)
              r jc.2 := by
        ext ⟨j, c⟩; fin_cases j <;> rfl
      rw [hrow_eq]
      have hct_eq : polyQuotMk s.N (X ^ s.t * bpoly s.c) = polyQuotMk s.N (bpoly s.ct) := by
        rw [← bpoly_shiftLeft, ← hrct, polyQuotMk_bremModN8 s.N (s.c <<< s.t)]
      have hz10 : shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 0 =
          polyQuotMk s.N (bpoly (btranspose s.N s.ct)) := by
        simp only [shiftedTwoByThreeHX_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
        rw [hct_eq, polyTranspose_mk_bpoly hctN]
      have hz11 : shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 1 =
          polyQuotMk s.N (bpoly (btranspose s.N s.a)) := by
        simp only [shiftedTwoByThreeHX_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
        exact polyTranspose_mk_bpoly haN
      have hz12 : shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 2 =
          polyQuotMk s.N (bpoly (btranspose s.N s.b)) := by
        simp only [shiftedTwoByThreeHX_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
        exact polyTranspose_mk_bpoly hbN
      have hrow1 := hrow_wt
        (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 0)
        (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 1)
        (shiftedTwoByThreeHX s.N s.t (bpoly s.a) (bpoly s.b) (bpoly s.c) 1 2)
        (btranspose s.N s.ct) (btranspose s.N s.a) (btranspose s.N s.b)
        (hbtr_lt s.ct hctN) (hbtr_lt s.a haN) (hbtr_lt s.b hbN) hz10 hz11 hz12 r
      rw [htr_pop s.ct hctN, hpopct', htr_pop s.a haN, htr_pop s.b hbN] at hrow1
      rw [hrow1]; ac_rfl
  have hwtZ : ∀ r : Fin 1 × Fin s.N,
      hammingNorm ((blockCirculant s.N
        (shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c))).row r) =
      bpopCount s.qd₁ + bpopCount s.qd₂ + bpopCount s.qd₃ := by
    intro ⟨i, r⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hrow_eq : (blockCirculant s.N
        (shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c))).row (0, r) =
        fun jc : Fin 3 × Fin s.N ↦
          polyCirculant s.N (match jc.1 with
            | 0 => shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c) 0 0
            | 1 => shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c) 0 1
            | 2 => shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c) 0 2)
          r jc.2 := by
      ext ⟨j, c⟩; fin_cases j <;> rfl
    rw [hrow_eq]
    exact hrow_wt
      (shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c) 0 0)
      (shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c) 0 1)
      (shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c) 0 2)
      s.qd₁ s.qd₂ s.qd₃ hqd1N hqd2N hqd3N
      (congrFun (congrFun hHZ_map 0) 0) (congrFun (congrFun hHZ_map 0) 1)
      (congrFun (congrFun hHZ_map 0) 2) r
  have hQ_eq : polyModulus s.N / bpoly s.g₁ = bpoly s.QQuot := by
    have hne : bpoly s.g₁ ≠ 0 := by rw [ne_eq, bpoly_eq_zero_iff]; exact hg10
    rw [show polyModulus s.N = bpoly s.g₁ * bpoly s.QQuot by
      rw [← bpoly_polyModulus s.N, ← bpoly_mul, hQmul], mul_div_cancel_left₀ _ hne]
  have hcop : IsCoprime (bpoly s.q) (polyModulus s.N / bpoly s.g₁) := by
    rw [hQ_eq]; refine ⟨bpoly s.copBez.1, bpoly s.copBez.2, ?_⟩
    rw [← bpoly_mul, ← bpoly_mul, ← bpoly_xor, hbez_swap s.q, hbez_swap s.QQuot, hcopbez,
      bpoly_one]
  have hchk_eq : (blockCirculant s.N
      (shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c))).checkedBy =
      (blockCirculant s.N
        (shiftedTwoByThreeHZ s.N s.t 1 (bpoly s.a) (bpoly s.b) (bpoly s.c))).checkedBy := by
    let z : Fin 3 → PolyQuotRing s.N := fun j ↦ polyQuotMk s.N (match j with
      | 0 => shiftMinor1 (bpoly s.a) (bpoly s.b) (bpoly s.c)
      | 1 => shiftMinor2 s.t (bpoly s.a) (bpoly s.b) (bpoly s.c)
      | 2 => shiftMinor3 s.t (bpoly s.a) (bpoly s.b) (bpoly s.c))
    have hZ_eq : shiftedTwoByThreeHZ s.N s.t (bpoly s.q) (bpoly s.a) (bpoly s.b) (bpoly s.c) =
        Matrix.of fun (_ : Fin 1) j ↦ polyQuotMk s.N (bpoly s.q) * z j := by ext _ j; rfl
    have hZ0_eq : shiftedTwoByThreeHZ s.N s.t 1 (bpoly s.a) (bpoly s.b) (bpoly s.c) =
        Matrix.of fun (_ : Fin 1) j ↦ z j := by
      ext _ j; fin_cases j <;> simp [shiftedTwoByThreeHZ_apply, z]
    have hmgcd : minorGcdModulus s.N z = bpoly s.g₁ := by
      rw [minorGcdModulus_def, ← hgcd_g1]
      dsimp only [z]
      rw [polyRep_mk, polyRep_mk, polyRep_mk]
      have hgcd_mod : ∀ (x g : (ZMod 2)[X]), g ∣ polyModulus s.N →
          EuclideanDomain.gcd (x %ₘ polyModulus s.N) g = EuclideanDomain.gcd x g := fun x g hg ↦ by
        refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
        · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
          have hdiv : x = x %ₘ polyModulus s.N + polyModulus s.N * (x /ₘ polyModulus s.N) :=
            (Polynomial.modByMonic_add_div x (polyModulus s.N)).symm
          conv_rhs => rw [hdiv]
          exact dvd_add (EuclideanDomain.gcd_dvd_left _ _)
            (dvd_mul_of_dvd_left (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) hg) _)
        · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
          have hsub : x %ₘ polyModulus s.N = x - polyModulus s.N * (x /ₘ polyModulus s.N) :=
            eq_sub_of_add_eq (Polynomial.modByMonic_add_div x (polyModulus s.N))
          rw [hsub]
          exact dvd_sub (EuclideanDomain.gcd_dvd_left _ _)
            (dvd_mul_of_dvd_left (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) hg) _)
      rw [hgcd_mod _ _ (dvd_refl _),
        hgcd_mod _ _ (EuclideanDomain.gcd_dvd_right _ _),
        hgcd_mod _ _ (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
          (EuclideanDomain.gcd_dvd_right _ _))]
    rw [hZ_eq, hZ0_eq, blockCirculant_smul_checkedBy_eq_iff, hmgcd]; exact hcop
  exact ⟨hgcd_g, natDegree_bpoly hg0, hgcd_g1, natDegree_bpoly hg10, hrkX, hrkZ, hdim,
    hwtX, hwtZ, hcop, hchk_eq⟩

/-- Projected table-parameter summary derived from `CodeSpec.holds`. -/
theorem CodeSpec.table_summary (s : CodeSpec) (hs : s.Check) :
    let _ : NeZero s.N := ⟨Nat.ne_of_gt hs.1.1⟩
    let pa := bpoly s.a; let pb := bpoly s.b; let pc := bpoly s.c; let pq := bpoly s.q
    let HX := shiftedTwoByThreeHX s.N s.t pa pb pc
    let HZ := shiftedTwoByThreeHZ s.N s.t pq pa pb pc
    let HZ0 := shiftedTwoByThreeHZ s.N s.t 1 pa pb pc
    (EuclideanDomain.gcd pa
      (EuclideanDomain.gcd pb (EuclideanDomain.gcd pc (polyModulus s.N)))).natDegree =
      s.g.log2 ∧
    (EuclideanDomain.gcd (shiftMinor1 pa pb pc)
      (EuclideanDomain.gcd (shiftMinor2 s.t pa pb pc)
        (EuclideanDomain.gcd (shiftMinor3 s.t pa pb pc) (polyModulus s.N)))).natDegree =
      s.g₁.log2 ∧
    cssDimension s.N HX HZ = s.g.log2 + 2 * s.g₁.log2 ∧
    (∀ r, hammingNorm ((blockCirculant s.N HX).row r) =
      bpopCountAcc8 (s.N / 8 + 1) s.a 0 + bpopCountAcc8 (s.N / 8 + 1) s.b 0 +
        bpopCountAcc8 (s.N / 8 + 1) s.c 0) ∧
    (∀ r, hammingNorm ((blockCirculant s.N HZ).row r) =
      bpopCountAcc8 (s.N / 8 + 1) s.qd₁ 0 + bpopCountAcc8 (s.N / 8 + 1) s.qd₂ 0 +
        bpopCountAcc8 (s.N / 8 + 1) s.qd₃ 0) ∧
    IsCoprime pq (polyModulus s.N /
      EuclideanDomain.gcd (shiftMinor1 pa pb pc)
        (EuclideanDomain.gcd (shiftMinor2 s.t pa pb pc)
          (EuclideanDomain.gcd (shiftMinor3 s.t pa pb pc) (polyModulus s.N)))) ∧
    (blockCirculant s.N HZ).checkedBy = (blockCirculant s.N HZ0).checkedBy := by
  have h := s.holds hs
  obtain ⟨_, _, haN, hbN, hcN, _, _, _, _, _, _, _, _, _, _, _, hqd1N, hqd2N, hqd3N, _⟩ := hs.1
  have hlt1 : ∀ m : ℕ, m < 2 ^ s.N → m < 2 ^ (8 * (s.N / 8 + 1)) := fun m hm ↦
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [bpopCountAcc8_eq_bpopCountAcc]
  refine ⟨?_, ?_, h.2.2.2.2.2.2.1, ?_, ?_, ?_, h.2.2.2.2.2.2.2.2.2.2⟩
  · rw [h.1]; exact h.2.1
  · rw [h.2.2.1]; exact h.2.2.2.1
  · intro r
    rw [h.2.2.2.2.2.2.2.1 r, bpopCountAcc_eq_bpopCount (hlt1 s.a haN),
      bpopCountAcc_eq_bpopCount (hlt1 s.b hbN), bpopCountAcc_eq_bpopCount (hlt1 s.c hcN)]
  · intro r
    rw [h.2.2.2.2.2.2.2.2.1 r, bpopCountAcc_eq_bpopCount (hlt1 s.qd₁ hqd1N),
      bpopCountAcc_eq_bpopCount (hlt1 s.qd₂ hqd2N), bpopCountAcc_eq_bpopCount (hlt1 s.qd₃ hqd3N)]
  · rw [h.2.2.1]; exact h.2.2.2.2.2.2.2.2.2.1

/-! ### 2. Tables I & II: Constructed Codes -/

/-- Nonconstant multiplier `q₃(x) = 1 + X^7 + X^8` of Example 3. -/
noncomputable def ex3Q : (ZMod 2)[X] := bpoly 385

/-- Nonconstant multiplier `q₄(x)` of Example 4. -/
noncomputable def ex4Q : (ZMod 2)[X] := bpoly 1585461

/-- Nonconstant multiplier `q₁₀(x)` of Example 10. -/
noncomputable def ex10Q : (ZMod 2)[X] := bpoly 5070724208

/-- Nonconstant multiplier `q₁₁(x)` of Example 11. -/
noncomputable def ex11Q : (ZMod 2)[X] := bpoly 678775176

/-- Bitmask certificate data for Table I & II Example 1 (`[[27, 4, 4]]`). -/
def ex1Spec : CodeSpec where
  N := 9; t := 0; a := 11; b := 3; c := 100; ct := 100; q := 1; g := 1; g₁ := 7
  d1Raw := 905; d2Raw := 5133; d3Raw := 233; qd1Raw := 392; qd2Raw := 7; qd3Raw := 233
  d₁ := 392; d₂ := 7; d₃ := 233; qd₁ := 392; qd₂ := 7; qd₃ := 233
  γ₁ := 1; γ₂ := 7; q₂ := 7; QQuot := 219
  gQuots := (11, 3, 100, 513); gBez := (0, 0, 419, 45)
  g1Quots := (131, 1903, 35, 219); g1Bez := (0, 0, 13, 2)
  g1qQuots := (88, 1, 35, 219); g1qBez := (0, 0, 13, 2)
  γ₁Quots := (11, 3, 100); γ₁Bez := (0, 35, 1)
  γ₂Quots := (131, 1903, 35); γ₂Bez := (0, 25, 610)
  q2Quots := (1, 219); q2Bez := (1, 0); copBez := (1, 0)

/-- Bitmask certificate data for Table I & II Example 2 (`[[45, 16, 4]]`). -/
def ex2Spec : CodeSpec where
  N := 15; t := 0; a := 16393; b := 18624; c := 10256; ct := 10256; q := 1; g := 19; g₁ := 121
  d1Raw := 440744080; d2Raw := 376573888; d3Raw := 458918977
  qd1Raw := 3098; qd2Raw := 8996; qd3Raw := 15092
  d₁ := 3098; d₂ := 8996; d₃ := 15092; qd₁ := 3098; qd₂ := 8996; qd₃ := 15092
  γ₁ := 19; γ₂ := 5441; q₂ := 367; QQuot := 825
  gQuots := (1239, 1088, 752, 2479); gBez := (0, 0, 782, 243)
  g1Quots := (5887760, 7550400, 6283641, 825); g1Bez := (0, 0, 167, 1903902)
  g1qQuots := (42, 196, 148, 825); g1qBez := (0, 0, 167, 53)
  γ₁Quots := (1239, 1088, 752); γ₁Bez := (11, 1988, 3380)
  γ₂Quots := (117904, 81856, 121089); γ₂Bez := (0, 14355, 9537)
  q2Quots := (7, 825); q2Bez := (381, 2); copBez := (1, 0)

/-- Bitmask certificate data for Table I & II Example 3 (`[[63, 15, 6]]`). -/
def ex3Spec : CodeSpec where
  N := 21; t := 0; a := 67604; b := 401408; c := 1568; ct := 1568; q := 385; g := 49; g₁ := 49
  d1Raw := 85934045824; d2Raw := 26062259200; d3Raw := 4634968336
  qd1Raw := 421921424; qd2Raw := 165706251; qd3Raw := 101278386
  d₁ := 1170064; d₂ := 963723; d₃ := 264626; qd₁ := 393817; qd₂ := 31300; qd₃ := 615042
  γ₁ := 196; γ₂ := 110704; q₂ := 604; QQuot := 128305
  gQuots := (4052, 8192, 32, 128305); gBez := (0, 0, 62769, 17)
  g1Quots := (3290497664, 553796608, 258892304, 128305); g1Bez := (0, 0, 52732, 101786609)
  g1qQuots := (8681, 644, 28898, 128305); g1qBez := (0, 0, 44574, 12045)
  γ₁Quots := (1013, 2048, 8); γ₁Bez := (5, 0, 388)
  γ₂Quots := (1796408, 298688, 121963); γ₂Bez := (0, 11108, 62839)
  q2Quots := (28, 128305); q2Bez := (52585, 13); copBez := (21667, 66)

/-- Bitmask certificate data for Table I & II Example 4 (`[[93, 15, 8]]`). -/
def ex4Spec : CodeSpec where
  N := 31; t := 0; a := 151027776; b := 270536704; c := 393232; ct := 393232; q := 1585461
  g := 37; g₁ := 37
  d1Raw := 72112584929051648; d2Raw := 40858470563709184; d3Raw := 18402256101642240
  qd1Raw := 492225314912139; qd2Raw := 30100091713184; qd3Raw := 908744213028330
  d₁ := 310927367; d₂ := 19288096; d₃ := 579064194
  qd₁ := 587729105; qd₂ := 960888928; qd₃ := 272661
  γ₁ := 592; γ₂ := 266496; q₂ := 592; QQuot := 78898037
  gQuots := (4349248, 9916416, 14160, 78898037); gBez := (0, 0, 49154, 5)
  g1Quots := (2645900621370368, 1176044693845248, 655195503742976, 78898037)
  g1Bez := (0, 0, 19083776, 161660440412197)
  g1qQuots := (20388837, 33207264, 9457, 78898037); g1qBez := (0, 0, 65653512, 8077)
  γ₁Quots := (271828, 619776, 885); γ₁Bez := (0, 373, 431397)
  γ₂Quots := (279586298948, 158113812753, 69193842704)
  γ₂Bez := (1, 1022508677322590402885, 1809842803632904887877)
  q2Quots := (16, 78898037); q2Bez := (23578346, 5); copBez := (42163201, 954212)

/-- Bitmask certificate data for Table I & II Example 5 (`[[93, 17, 7]]`). -/
def ex5Spec : CodeSpec where
  N := 31; t := 0; a := 1073774848; b := 19398656; c := 1241513984; ct := 1241513984
  q := 1; g := 37; g₁ := 111
  d1Raw := 1333383291511767040; d2Raw := 1156862794902011904; d3Raw := 1171234971352891392
  qd1Raw := 620904980; qd2Raw := 136053034; qd3Raw := 1619206144
  d₁ := 620904980; d₂ := 136053034; d₃ := 1619206144
  qd₁ := 620904980; qd₂ := 136053034; qd₃ := 1619206144
  γ₁ := 9472; γ₂ := 204668928; q₂ := 28416; QQuot := 59858643
  gQuots := (39449856, 524288, 33554432, 78898037); gBez := (0, 0, 64, 37)
  g1Quots := (36020267213914112, 32088164390666240, 32620472551276544, 59858643)
  g1Bez := (0, 0, 6939007, 3667977794682991)
  g1qQuots := (16773244, 3752542, 19881984, 59858643); g1qBez := (0, 0, 6939007, 3072111)
  γ₁Quots := (154101, 2048, 131072); γ₁Bez := (677, 48098, 0)
  γ₂Quots := (15324282880, 16940439552, 17167233807); γ₂Bez := (0, 4234060703, 4293973043)
  q2Quots := (256, 59858643); q2Bez := (8388608, 111); copBez := (1, 0)

/-- Bitmask certificate data for Table I & II Example 6 (`[[135, 14, 9]]`). -/
def ex6Spec : CodeSpec where
  N := 45; t := 0; a := 67108904; b := 641; c := 2748779200512; ct := 2748779200512
  q := 1; g := 19; g₁ := 53
  d1Raw := 184467524299984748545; d2Raw := 5137934733362234189169704; d3Raw := 5702617141478464
  qd1Raw := 13194139811843; qd2Raw := 189045687336; qd3Raw := 2748863087842
  d₁ := 13194139811843; d₂ := 189045687336; d₃ := 2748863087842
  qd₁ := 13194139811843; qd₂ := 189045687336; qd₃ := 2748863087842
  γ₁ := 19; γ₂ := 783; q₂ := 53; QQuot := 2032655304549
  gQuots := (5077144, 47, 202188390400, 2661887216047); gBez := (0, 0, 536871232, 41943059)
  g1Quots := (7765565262122698597, 267310702675339981620104, 233241847418176, 2032655304549)
  g1Bez := (0, 9, 1967876716722954771875142080590276, 313613518023961723820482557092365405)
  g1qQuots := (332735891887, 6777996168, 115712466346, 2032655304549)
  g1qBez := (0, 9, 65895596520125952452, 3994231782709017941)
  γ₁Quots := (5077144, 47, 202188390400); γ₁Bez := (0, 4306169747, 1)
  γ₂Quots := (440903901551524915, 17948610787266196040696, 13204681507008)
  γ₂Bez := (7, 148195637534528234499429598269, 142969502150997680657468691702690804245)
  q2Quots := (1, 2032655304549); q2Bez := (1, 0); copBez := (1, 0)

/-- Bitmask certificate data for Table I & II Example 7 (`[[135, 22, 8]]`). -/
def ex7Spec : CodeSpec where
  N := 45; t := 0; a := 2550136832; b := 550833750016; c := 4299165696; ct := 4299165696
  q := 1; g := 19; g₁ := 627
  d1Raw := 302241265460533113389056; d2Raw := 1423148195890394562560
  d3Raw := 2363567919444927709184
  qd1Raw := 28046136721712; qd2Raw := 17592243269936; qd3Raw := 22007479601344
  d₁ := 28046136721712; d₂ := 17592243269936; d₃ := 22007479601344
  qd₁ := 28046136721712; qd₂ := 17592243269936; qd₃ := 22007479601344
  γ₁ := 77824; γ₂ := 144502161408; q₂ := 2568192; QQuot := 84828192847
  gQuots := (134217728, 41536192512, 324726784, 2661887216047)
  gBez := (0, 31, 147428989673577280256, 17979351055204371)
  g1Quots := (728647763651794567168, 2415855196212035584, 5698123611135541248, 84828192847)
  g1Bez := (0, 0, 24396366648, 1638479995644936819)
  g1qQuots := (59058389520, 42414002704, 49835494464, 84828192847)
  g1qBez := (0, 0, 24396366648, 10240430195)
  γ₁Quots := (32768, 10140672, 79279); γ₁Bez := (0, 44173, 5666835)
  γ₂Quots := (2314743545856, 10491140853, 18068001792); γ₂Bez := (0, 6455737765, 3610254759)
  q2Quots := (4096, 84828192847); q2Bez := (8589934592, 627); copBez := (1, 0)

/-- Bitmask certificate data for Table I & II Example 8 (`[[135, 14, 9]]`, `t = 42`). -/
def ex8Spec : CodeSpec where
  N := 45; t := 42; a := 8589983744; b := 8388613; c := 2147500160; ct := 268437520
  q := 1; g := 19; g₁ := 53
  d1Raw := 18446921095893221393; d2Raw := 20282409604832262045119929368576
  d3Raw := 79228818997355535490365784064
  qd1Raw := 1100323749908; qd2Raw := 455300317184; qd3Raw := 17316194320
  d₁ := 1100323749908; d₂ := 455300317184; d₃ := 17316194320
  qd₁ := 1100323749908; qd₂ := 455300317184; qd₃ := 17316194320
  γ₁ := 19; γ₂ := 783; q₂ := 53; QQuot := 2032655304549
  gQuots := (649871360, 634643, 162469760, 2661887216047); gBez := (0, 0, 955826002782, 58339091)
  g1Quots := (1065694115028201781, 1171746005986803151462539247616,
    4577118664722733133973159936, 2032655304549)
  g1Bez := (0, 0, 552641201883, 1244428324984147504929964085)
  g1qQuots := (63538097092, 8591867904, 996146768, 2032655304549)
  g1qBez := (0, 0, 552641201883, 271963525)
  γ₁Quots := (649871360, 634643, 162469760); γ₁Bez := (0, 85029551, 332144)
  γ₂Quots := (71196320377667331, 78281328104560734615440998400, 305786006077761824583843840)
  γ₂Bez := (3327, 12538783021831212449992775102166093013, 3209947284429713210901078081154265023673)
  q2Quots := (1, 2032655304549); q2Bez := (1, 0); copBez := (1, 0)

/-- Bitmask certificate data for Table I & II Example 9 (`[[135, 14, 10]]`, `t = 1`). -/
def ex9Spec : CodeSpec where
  N := 45; t := 1; a := 4398584430592; b := 17600775979009
  c := 8796093022273; ct := 17592186044546
  q := 1; g := 19; g₁ := 53
  d1Raw := 348175441426130311641563137
  d2Raw := 232161004098279187971842050
  d3Raw := 328978938953165933870317698
  qd1Raw := 14328752504841; qd2Raw := 2200904016130; qd3Raw := 26959509725379
  d₁ := 14328752504841; d₂ := 2200904016130; d₃ := 26959509725379
  qd₁ := 14328752504841; qd₂ := 2200904016130; qd₃ := 26959509725379
  γ₁ := 19; γ₂ := 783; q₂ := 53; QQuot := 2032655304549
  gQuots := (332775030784, 1330447354287, 665471804015, 2661887216047)
  gBez := (0, 0, 1121277182996, 280319295751)
  g1Quots := (18225103051520098401683301, 5855188439672238997352138,
    17110997965303104359808074, 2032655304549)
  g1Bez := (0, 0, 882119180148, 7317000385113258661725405)
  g1qQuots := (291072293965, 127083006922, 677025235567, 2032655304549)
  g1qBez := (0, 0, 882119180148, 372653713065)
  γ₁Quots := (332775030784, 1330447354287, 665471804015); γ₁Bez := (0, 404384998394, 808963475881)
  γ₂Quots := (1074009431648065050065971, 308176757309356168976486, 1148132185844682214892006)
  γ₂Bez := (1, 31765351519067701667753591644462823049709821291,
    20453410753454210791238235671243556485044787180)
  q2Quots := (1, 2032655304549); q2Bez := (1, 0); copBez := (1, 0)

/-- Bitmask certificate data for Table I & II Example 10 (`[[135, 32, 9]]`). -/
def ex10Spec : CodeSpec where
  N := 45; t := 0; a := 144618584; b := 590021288240; c := 1144124928; ct := 1144124928
  q := 5070724208; g := 1099; g₁ := 3293
  d1Raw := 303432079734678620493056; d2Raw := 74945903350254704256
  d3Raw := 597542055658046075200
  qd1Raw := 13821793275494648383200; qd2Raw := 94515220442740584052064
  qd3Raw := 112463481194029466932128
  d₁ := 2901277467938; d₂ := 24207552419370; d₃ := 23867662046526
  qd₁ := 9965166410160; qd₂ := 6124801754116; qd₃ := 996445196544
  γ₁ := 8792; γ₂ := 1549624000; q₂ := 182792; QQuot := 32386983501
  gQuots := (131592, 536871056, 1057280, 37023017687)
  gBez := (0, 2, 2258959067872867115, 67386650504235)
  g1Quots := (278718641416755276032, 68270281834420352, 541024290435706432, 32386983501)
  g1Bez := (0, 0, 6911517167, 115242195180587037)
  g1qQuots := (8003313392, 3498814772, 391486720, 32386983501)
  g1qBez := (0, 0, 3551954114, 34533085)
  γ₁Quots := (16449, 67108882, 132160); γ₁Bez := (1, 134816032, 69527159872)
  γ₂Quots := (390075374134252, 96143673894, 756305101835); γ₂Bez := (0, 483993666685, 61167519549)
  q2Quots := (104, 32386983501); q2Bez := (11374543199, 37); copBez := (2918789239, 998831693)

/-- Bitmask certificate data for Table I & II Example 11 (`[[153, 51, 8]]`). -/
def ex11Spec : CodeSpec where
  N := 51; t := 0; a := 2336480034952; b := 1126174920147968; c := 1130299161640960
  ct := 1130299161640960; q := 678775176; g := 192477; g₁ := 192477
  d1Raw := 1270291597210465953639640334336
  d2Raw := 1270301228258398052186649141248
  d3Raw := 1272916702023641719897289932864
  qd1Raw := 833053251353847211301128
  qd2Raw := 412729417814376337659424
  qd3Raw := 1057106702298350685354512
  d₁ := 1307745871702289; d₂ := 615877239639556; d₃ := 2034485550746402
  qd₁ := 352981891802112; qd₂ := 87961634903369; qd₃ := 339751559381440
  γ₁ := 1539816; γ₂ := 1190063789120; q₂ := 1539816; QQuot := 23981405517
  gQuots := (24317160, 11989365760, 11953307648, 23981405517)
  gBez := (0, 0, 2080627545, 1044377565)
  g1Quots := (13520275785469850975469568, 13520304664983349133287424,
    13455585494897012957385536, 23981405517)
  g1Bez := (0, 0, 7979081241, 4479802013391211383171485)
  g1qQuots := (2662355968, 662824293, 2913728704, 23981405517)
  g1qBez := (0, 0, 1325409545, 141320221)
  γ₁Quots := (3039645, 1498670720, 1494163456); γ₁Bez := (13, 198418174174, 198077743416)
  γ₂Quots := (1245583582905032704, 1245573310798422144, 1247849217214464337)
  γ₂Bez := (0, 658131406664715495, 661828608121375697)
  q2Quots := (8, 23981405517); q2Bez := (10605263887, 5); copBez := (16023873823, 512819205)

/-- Certificate verification for Example 1 (`[[27, 4, 4]]`). -/
theorem ex1Spec_check : ex1Spec.Check := (CodeSpec.checkBool_iff ex1Spec).mp (by decide +kernel)

/-- Certificate verification for Example 2 (`[[45, 16, 4]]`). -/
theorem ex2Spec_check : ex2Spec.Check := (CodeSpec.checkBool_iff ex2Spec).mp (by decide +kernel)

/-- Certificate verification for Example 3 (`[[63, 15, 6]]`). -/
theorem ex3Spec_check : ex3Spec.Check := (CodeSpec.checkBool_iff ex3Spec).mp (by decide +kernel)

/-- Certificate verification for Example 4 (`[[93, 15, 8]]`). -/
theorem ex4Spec_check : ex4Spec.Check := (CodeSpec.checkBool_iff ex4Spec).mp (by decide +kernel)

/-- Certificate verification for Example 5 (`[[93, 17, 7]]`). -/
theorem ex5Spec_check : ex5Spec.Check := (CodeSpec.checkBool_iff ex5Spec).mp (by decide +kernel)

/-- Certificate verification for Example 6 (`[[135, 14, 9]]`). -/
theorem ex6Spec_check : ex6Spec.Check := (CodeSpec.checkBool_iff ex6Spec).mp (by decide +kernel)

/-- Certificate verification for Example 7 (`[[135, 22, 8]]`). -/
theorem ex7Spec_check : ex7Spec.Check := (CodeSpec.checkBool_iff ex7Spec).mp (by decide +kernel)

/-- Certificate verification for Example 8 (`[[135, 14, 9]]`, `t = 42`). -/
theorem ex8Spec_check : ex8Spec.Check := (CodeSpec.checkBool_iff ex8Spec).mp (by decide +kernel)

/-- Certificate verification for Example 9 (`[[135, 14, 10]]`, `t = 1`). -/
theorem ex9Spec_check : ex9Spec.Check := (CodeSpec.checkBool_iff ex9Spec).mp (by decide +kernel)

/-- Certificate verification for Example 10 (`[[135, 32, 9]]`). -/
theorem ex10Spec_check : ex10Spec.Check := (CodeSpec.checkBool_iff ex10Spec).mp (by decide +kernel)

/-- Certificate verification for Example 11 (`[[153, 51, 8]]`). -/
theorem ex11Spec_check : ex11Spec.Check := (CodeSpec.checkBool_iff ex11Spec).mp (by decide +kernel)

/-- Table I & II parameters `(deg g, deg g₁, K, w_X, w_Z)` for Examples 1–11, plus multiplier
coprimality and
parity-check invariance for `q₃, q₄, q₁₀, q₁₁`. -/
theorem table_examples_1_to_11 :
    let checkEntry (s : CodeSpec) (hs : s.Check) (dg dg1 dim wX wZ : ℕ) : Prop :=
      let _ : NeZero s.N := ⟨Nat.ne_of_gt hs.1.1⟩
      let pa := bpoly s.a; let pb := bpoly s.b; let pc := bpoly s.c; let pq := bpoly s.q
      let HX := shiftedTwoByThreeHX s.N s.t pa pb pc
      let HZ := shiftedTwoByThreeHZ s.N s.t pq pa pb pc
      let HZ0 := shiftedTwoByThreeHZ s.N s.t 1 pa pb pc
      (EuclideanDomain.gcd pa
        (EuclideanDomain.gcd pb (EuclideanDomain.gcd pc (polyModulus s.N)))).natDegree = dg ∧
      (EuclideanDomain.gcd (shiftMinor1 pa pb pc)
        (EuclideanDomain.gcd (shiftMinor2 s.t pa pb pc)
          (EuclideanDomain.gcd (shiftMinor3 s.t pa pb pc) (polyModulus s.N)))).natDegree = dg1 ∧
      cssDimension s.N HX HZ = dim ∧
      (∀ r, hammingNorm ((blockCirculant s.N HX).row r) = wX) ∧
      (∀ r, hammingNorm ((blockCirculant s.N HZ).row r) = wZ) ∧
      IsCoprime pq (polyModulus s.N /
        EuclideanDomain.gcd (shiftMinor1 pa pb pc)
          (EuclideanDomain.gcd (shiftMinor2 s.t pa pb pc)
            (EuclideanDomain.gcd (shiftMinor3 s.t pa pb pc) (polyModulus s.N)))) ∧
      (blockCirculant s.N HZ).checkedBy = (blockCirculant s.N HZ0).checkedBy
    checkEntry ex1Spec ex1Spec_check 0 2 4 8 11 ∧
    checkEntry ex2Spec ex2Spec_check 4 6 16 10 19 ∧
    checkEntry ex3Spec ex3Spec_check 5 5 15 10 21 ∧
    checkEntry ex4Spec ex4Spec_check 5 5 15 10 25 ∧
    checkEntry ex5Spec ex5Spec_check 5 6 17 9 22 ∧
    checkEntry ex6Spec ex6Spec_check 4 5 14 9 24 ∧
    checkEntry ex7Spec ex7Spec_check 4 9 22 9 30 ∧
    checkEntry ex8Spec ex8Spec_check 4 5 14 9 22 ∧
    checkEntry ex9Spec ex9Spec_check 4 5 14 9 32 ∧
    checkEntry ex10Spec ex10Spec_check 10 11 32 35 38 ∧
    checkEntry ex11Spec ex11Spec_check 17 17 51 18 38 := by
  dsimp only
  exact ⟨ex1Spec.table_summary ex1Spec_check, ex2Spec.table_summary ex2Spec_check,
    ex3Spec.table_summary ex3Spec_check, ex4Spec.table_summary ex4Spec_check,
    ex5Spec.table_summary ex5Spec_check, ex6Spec.table_summary ex6Spec_check,
    ex7Spec.table_summary ex7Spec_check, ex8Spec.table_summary ex8Spec_check,
    ex9Spec.table_summary ex9Spec_check, ex10Spec.table_summary ex10Spec_check,
    ex11Spec.table_summary ex11Spec_check⟩
end Papers.arxiv_2610_19459
