module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07707.CongruenceTop

/-!
# Section 4 (Part 2b): Bottom-Row Entries and Main Matrix Congruence $W_n(x) = (2n+4) Q_n(x) J_9$

This module verifies the four independent bottom-row entries $W_n(x)[6, 0]$, $W_n(x)[6, 1]$,
$W_n(x)[6, 5]$, and $W_n(x)[6, 6]$ (`1`-indexed rows `7` and columns `1, 2, 6, 7`) and completes
the proof of the quadratic matrix congruence
$A_n(x)^2 + 3 A_n(x) = (2n + 4) Q_n(x) J_9$ in $M_9(\mathbb{Z}[X]/(X^{2n+3} - 1))$
(`byzovPushkarevCompactMatrix_sq_add_three_smul`) for all `n ≥ 2`.

## Main declarations

- `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_six_zero`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_six_one`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_six_five`,
  `Papers.arxiv_2603_07707.byzovPushkarevMatrixW_six_six`
- `Papers.arxiv_2603_07707.byzovPushkarevCompactMatrix_sq_add_three_smul`

## Source correspondence

- `article.tex` (`\label{sec:sequence}`,
  equations (21)–(23) and row/column shift arguments at `lines 366–390`): bottom-row entries and
  full quadratic congruence $W_n(x) = (2n+4) Q_n(x) J_9$.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators Polynomial

namespace Papers.arxiv_2603_07707

/-! ### 1. Bottom-Row Entries `W_n(x)[6, c]` and Main Quadratic Congruence -/

section BottomRowAndCongruence

private lemma root_mul_pow (n a : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ a =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (a + 1) :=
  (pow_succ' _ a).symm

private lemma root_pow_mul_self (n a : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ a *
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (a + 1) :=
  (pow_succ _ a).symm

private lemma root_pow_mul_pow (n a b : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ a *
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ b =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (a + b) :=
  (pow_add _ a b).symm

private lemma root_pow_mod_eq (n b : ℕ) {a : ℕ} (h : a = 2 * n + 3 + b) :
    AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ a =
      AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ b := by
  rw [h, ← root_pow_mul_pow, root_pow_two_mul_add_three, one_mul]

/-- Entry `W_n(x)[6, 0] = (2n + 4) Q(x)` (Equation (21) in `\label{th:main}`). -/
theorem byzovPushkarevMatrixW_six_zero (n : ℕ) :
    byzovPushkarevMatrixW n 6 0 = (2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n := by
  rw [byzovPushkarevMatrixW_six_eq, byzovPushkarevCompactRowZero_zero,
    byzovPushkarevCompactRowSix_zero]
  simp only [mul_zero, add_zero, zero_add]
  have hSQ : byzovPushkarevPolyS n * byzovPushkarevPolyQ n =
      (2 * (n : ℤ) - 1) • byzovPushkarevPolyQ n := by
    rw [mul_byzovPushkarevPolyQ, adjoinRootEvalOneHom_byzovPushkarevPolyS]
  rw [hSQ, root_pow_mul_byzovPushkarevPolyQ n 2, root_mul_byzovPushkarevPolyQ]
  module

/-- Entry `W_n(x)[6, 1] = (2n + 4) Q(x)` for `n ≥ 2` (Equations (22)–(23) in `\label{th:main}`). -/
theorem byzovPushkarevMatrixW_six_one {n : ℕ} (hn : 2 ≤ n) :
    byzovPushkarevMatrixW n 6 1 = (2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n := by
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  set P := byzovPushkarevPolyP n
  set Q := byzovPushkarevPolyQ n
  set R := byzovPushkarevPolyR n
  set S := byzovPushkarevPolyS n
  have hx_cyc : x ^ (2 * n + 3) = 1 := root_pow_two_mul_add_three n
  have h1xP : (1 - x) * P = 1 - x ^ (n + 1) := one_sub_root_mul_byzovPushkarevPolyP n
  have hPQ : P * Q = ((n : ℤ) + 1) • Q := byzovPushkarevPolyP_mul_polyQ n
  rw [byzovPushkarevMatrixW_six_eq]
  simp only [byzovPushkarevCompactRowZero_one, byzovPushkarevCompactRowSix_one, one_mul, mul_one]
  have hQP : Q * P = ((n : ℤ) + 1) • Q := by rw [mul_comm Q P, hPQ]
  have hx3 : x ^ (n - 1) * (x ^ 3 * P) = x ^ (n + 2) * P := by
    rw [← mul_assoc, root_pow_mul_pow, show n - 1 + 3 = n + 2 by omega]
  have hx4 : x ^ (n - 2) * (x ^ 4 * P) = x ^ (n + 2) * P := by
    rw [← mul_assoc, root_pow_mul_pow, show n - 2 + 4 = n + 2 by omega]
  have hRP : R * (x ^ 5 * P) = ((n : ℤ) + 1) • Q - x ^ (n + 4) * P - x ^ 3 * P := by
    dsimp only [R]
    rw [byzovPushkarevPolyR_def]
    have ha : x ^ (n - 1) * x ^ 5 = x ^ (n + 4) := by
      rw [root_pow_mul_pow, show n - 1 + 5 = n + 4 by omega]
    have hb : x ^ (2 * n + 1) * x ^ 5 = x ^ 3 := by
      rw [root_pow_mul_pow, root_pow_mod_eq n 3 (by omega)]
    calc (Q - x ^ (n - 1) - x ^ (2 * n + 1)) * (x ^ 5 * P)
        = P * (x ^ 5 * Q) - (x ^ (n - 1) * x ^ 5) * P - (x ^ (2 * n + 1) * x ^ 5) * P := by ring
      _ = P * Q - x ^ (n + 4) * P - x ^ 3 * P := by
          rw [root_pow_mul_byzovPushkarevPolyQ n 5, ha, hb]
      _ = ((n : ℤ) + 1) • Q - x ^ (n + 4) * P - x ^ 3 * P := by rw [hPQ]
  have hpart : x ^ (n + 2) * P + x * P + 1 = Q := root_pow_succ_succ_mul_polyP_add n
  calc Q * P + x * P + x * (x ^ 2 * P) + x ^ (n - 1) * (x ^ 3 * P) +
          x ^ (n - 2) * (x ^ 4 * P) + R * (x ^ 5 * P) + S + x ^ 2 + x +
          (3 : ℤ) • (1 : AdjoinRoot _)
      = ((n : ℤ) + 1) • Q + x * P + x ^ 3 * P + x ^ (n + 2) * P + x ^ (n + 2) * P +
          (((n : ℤ) + 1) • Q - x ^ (n + 4) * P - x ^ 3 * P) +
          (Q - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3)) + x ^ 2 + x + 3 := by
        dsimp only [S]
        rw [hQP, hx3, hx4, hRP, byzovPushkarevPolyS_def, zsmul_eq_mul]; push_cast; ring
    _ = (2 * (n : ℤ) + 3) • Q + (x ^ (n + 2) * P + x * P + 1) +
          ((x ^ (n + 3) + x ^ (n + 2)) * ((1 - x) * P) - x ^ (n + 2) - x ^ (n + 3) + x + 1) := by
        have hm1 : x ^ (n + 3) * x = x ^ (n + 4) := by rw [root_pow_mul_self]
        have hm2 : x ^ (n + 2) * x = x ^ (n + 3) := by rw [root_pow_mul_self]
        rw [zsmul_eq_mul, zsmul_eq_mul]
        push_cast
        linear_combination -P * hm1 - P * hm2
    _ = (2 * (n : ℤ) + 3) • Q + Q +
          ((x ^ (n + 3) + x ^ (n + 2)) * (1 - x ^ (n + 1)) - x ^ (n + 2) - x ^ (n + 3) +
            x + 1) := by rw [hpart, h1xP]
    _ = (2 * (n : ℤ) + 4) • Q +
          ((x ^ (n + 3) + x ^ (n + 2)) * (1 - x ^ (n + 1)) - x ^ (n + 2) - x ^ (n + 3) +
            x + 1) := by rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
    _ = (2 * (n : ℤ) + 4) • Q := by
        have hk1 : x ^ (n + 3) * x ^ (n + 1) = x := by
          rw [root_pow_mul_pow, root_pow_mod_eq n 1 (by omega), pow_one]
        have hk2 : x ^ (n + 2) * x ^ (n + 1) = 1 := by
          rw [root_pow_mul_pow, show n + 2 + (n + 1) = 2 * n + 3 by omega, hx_cyc]
        linear_combination -hk1 - hk2

/-- Entry `W_n(x)[6, 5] = (2n + 4) Q(x)` for `n ≥ 2`. -/
theorem byzovPushkarevMatrixW_six_five {n : ℕ} (hn : 2 ≤ n) :
    byzovPushkarevMatrixW n 6 5 = (2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n := by
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  set Q := byzovPushkarevPolyQ n
  set R := byzovPushkarevPolyR n
  set S := byzovPushkarevPolyS n
  have hx_cyc : x ^ (2 * n + 3) = 1 := root_pow_two_mul_add_three n
  have hQQ : Q ^ 2 = (2 * (n : ℤ) + 3) • Q := byzovPushkarevPolyQ_sq n
  rw [byzovPushkarevMatrixW_six_eq, byzovPushkarevCompactRowZero_five,
    byzovPushkarevCompactRowSix_five, one_mul]
  have hQx2n : Q * x ^ (2 * n) = Q := by
    rw [mul_comm Q (x ^ (2 * n)), root_pow_mul_byzovPushkarevPolyQ n (2 * n)]
  have h1 : x * x ^ (2 * n) = x ^ (2 * n + 1) := by rw [root_mul_pow]
  have h2 : x * (x ^ 2 * x ^ (2 * n)) = 1 := by
    calc x * (x ^ 2 * x ^ (2 * n)) = x ^ 3 * x ^ (2 * n) := by ring
      _ = 1 := by rw [root_pow_mul_pow, show 3 + 2 * n = 2 * n + 3 by omega, hx_cyc]
  have h3 : x ^ (n - 1) * (x ^ 3 * x ^ (2 * n)) = x ^ (n - 1) := by
    rw [root_pow_mul_pow, show 3 + 2 * n = 2 * n + 3 by omega, hx_cyc, mul_one]
  have h4 : x ^ (n - 2) * (x ^ 4 * x ^ (2 * n)) = x ^ (n - 1) := by
    rw [root_pow_mul_pow, root_pow_mul_pow, root_pow_mod_eq n (n - 1) (by omega)]
  have h5 : R * (x ^ 5 * x ^ (2 * n)) = Q - x ^ (n + 1) - 1 := by
    have ha : x ^ 5 * x ^ (2 * n) = x ^ 2 := by
      rw [root_pow_mul_pow, root_pow_mod_eq n 2 (by omega)]
    rw [ha, mul_comm R (x ^ 2)]
    exact root_sq_mul_polyR (by omega)
  have hSR : S * R = (2 * (n : ℤ) - 3) • Q + x ^ (n - 1) + x ^ (2 * n + 1) +
      x ^ (n + 1) + 1 + x ^ (2 * n + 1) + x ^ n + x ^ (2 * n + 2) + x ^ (n + 1) := by
    dsimp only [S, R]
    rw [byzovPushkarevPolyS_def, byzovPushkarevPolyR_def]
    have ha1 : x ^ 2 * x ^ (n - 1) = x ^ (n + 1) := by
      rw [root_pow_mul_pow, show 2 + (n - 1) = n + 1 by omega]
    have ha2 : x ^ 2 * x ^ (2 * n + 1) = 1 := by
      rw [root_pow_mul_pow, show 2 + (2 * n + 1) = 2 * n + 3 by omega, hx_cyc]
    have hb1 : x ^ (n + 2) * x ^ (n - 1) = x ^ (2 * n + 1) := by
      rw [root_pow_mul_pow, show n + 2 + (n - 1) = 2 * n + 1 by omega]
    have hb2 : x ^ (n + 2) * x ^ (2 * n + 1) = x ^ n := by
      rw [root_pow_mul_pow, root_pow_mod_eq n n (by omega)]
    have hc1 : x ^ (n + 3) * x ^ (n - 1) = x ^ (2 * n + 2) := by
      rw [root_pow_mul_pow, show n + 3 + (n - 1) = 2 * n + 2 by omega]
    have hc2 : x ^ (n + 3) * x ^ (2 * n + 1) = x ^ (n + 1) := by
      rw [root_pow_mul_pow, root_pow_mod_eq n (n + 1) (by omega)]
    calc (Q - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3)) * (Q - x ^ (n - 1) - x ^ (2 * n + 1))
        = Q ^ 2 - Q - (x ^ 2 * Q + x ^ (n + 2) * Q + x ^ (n + 3) * Q) -
            (x ^ (n - 1) * Q + x ^ (2 * n + 1) * Q) +
            (x ^ (n - 1) + x ^ (2 * n + 1)) +
            (x ^ 2 * x ^ (n - 1) + x ^ 2 * x ^ (2 * n + 1)) +
            (x ^ (n + 2) * x ^ (n - 1) + x ^ (n + 2) * x ^ (2 * n + 1)) +
            (x ^ (n + 3) * x ^ (n - 1) + x ^ (n + 3) * x ^ (2 * n + 1)) := by ring
      _ = (2 * (n : ℤ) - 3) • Q + x ^ (n - 1) + x ^ (2 * n + 1) +
            x ^ (n + 1) + 1 + x ^ (2 * n + 1) + x ^ n + x ^ (2 * n + 2) + x ^ (n + 1) := by
          rw [hQQ, root_pow_mul_byzovPushkarevPolyQ n 2,
            root_pow_mul_byzovPushkarevPolyQ n (n + 2),
            root_pow_mul_byzovPushkarevPolyQ n (n + 3),
            root_pow_mul_byzovPushkarevPolyQ n (n - 1),
            root_pow_mul_byzovPushkarevPolyQ n (2 * n + 1),
            ha1, ha2, hb1, hb2, hc1, hc2, zsmul_eq_mul, zsmul_eq_mul]
          push_cast
          ring
  have h78 : x ^ 2 * R + x * R = 2 * Q - x ^ (n + 1) - 1 - x ^ n - x ^ (2 * n + 2) := by
    rw [root_sq_mul_polyR (by omega), root_mul_polyR (by omega)]; ring
  rw [hQx2n, h1, h2, h3, h4, h5, hSR]
  calc Q + x ^ (2 * n + 1) + 1 + x ^ (n - 1) + x ^ (n - 1) + (Q - x ^ (n + 1) - 1) +
          ((2 * (n : ℤ) - 3) • Q + x ^ (n - 1) + x ^ (2 * n + 1) + x ^ (n + 1) + 1 +
            x ^ (2 * n + 1) + x ^ n + x ^ (2 * n + 2) + x ^ (n + 1)) +
          x ^ 2 * R + x * R + (3 : ℤ) • R
      = 2 * Q + (2 * (n : ℤ) - 3) • Q + 3 * x ^ (n - 1) + 3 * x ^ (2 * n + 1) +
          x ^ (n + 1) + 1 + x ^ n + x ^ (2 * n + 2) + (x ^ 2 * R + x * R) + 3 * R := by
        rw [zsmul_eq_mul]; ring
    _ = 4 * Q + (2 * (n : ℤ) - 3) • Q + 3 * x ^ (n - 1) + 3 * x ^ (2 * n + 1) +
          3 * (Q - x ^ (n - 1) - x ^ (2 * n + 1)) := by
        dsimp only [R]
        rw [h78, byzovPushkarevPolyR_def]; ring
    _ = (2 * (n : ℤ) + 4) • Q := by
        rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring

private lemma byzovPushkarevPolyS_mul_self (n : ℕ) :
    let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
    let Q := byzovPushkarevPolyQ n
    let S := byzovPushkarevPolyS n
    S * S = (2 * (n : ℤ) - 5) • Q +
      1 + 2 * x ^ 2 + 2 * x ^ (n + 2) + 2 * x ^ (n + 3) +
      x ^ 4 + 2 * x ^ (n + 4) + 2 * x ^ (n + 5) + x + 2 * x ^ 2 + x ^ 3 := by
  intro x Q S
  have hQQ : Q ^ 2 = (2 * (n : ℤ) + 3) • Q := byzovPushkarevPolyQ_sq n
  dsimp only [S]
  rw [byzovPushkarevPolyS_def]
  have ha1 : x ^ 2 * x ^ (n + 2) = x ^ (n + 4) := by
    rw [root_pow_mul_pow, show 2 + (n + 2) = n + 4 by omega]
  have ha2 : x ^ 2 * x ^ (n + 3) = x ^ (n + 5) := by
    rw [root_pow_mul_pow, show 2 + (n + 3) = n + 5 by omega]
  have hb1 : x ^ (n + 2) * x ^ (n + 2) = x := by
    rw [root_pow_mul_pow, root_pow_mod_eq n 1 (by omega), pow_one]
  have hb2 : x ^ (n + 2) * x ^ (n + 3) = x ^ 2 := by
    rw [root_pow_mul_pow, root_pow_mod_eq n 2 (by omega)]
  have hc1 : x ^ (n + 3) * x ^ (n + 3) = x ^ 3 := by
    rw [root_pow_mul_pow, root_pow_mod_eq n 3 (by omega)]
  calc (Q - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3)) * (Q - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3))
      = Q ^ 2 - 2 * Q - 2 * (x ^ 2 * Q + x ^ (n + 2) * Q + x ^ (n + 3) * Q) +
          1 + 2 * x ^ 2 + 2 * x ^ (n + 2) + 2 * x ^ (n + 3) + x ^ 4 +
          2 * (x ^ 2 * x ^ (n + 2)) + 2 * (x ^ 2 * x ^ (n + 3)) +
          x ^ (n + 2) * x ^ (n + 2) + 2 * (x ^ (n + 2) * x ^ (n + 3)) +
          x ^ (n + 3) * x ^ (n + 3) := by ring
    _ = (2 * (n : ℤ) - 5) • Q +
          1 + 2 * x ^ 2 + 2 * x ^ (n + 2) + 2 * x ^ (n + 3) +
          x ^ 4 + 2 * x ^ (n + 4) + 2 * x ^ (n + 5) + x + 2 * x ^ 2 + x ^ 3 := by
        rw [hQQ, root_pow_mul_byzovPushkarevPolyQ n 2,
          root_pow_mul_byzovPushkarevPolyQ n (n + 2),
          root_pow_mul_byzovPushkarevPolyQ n (n + 3),
          ha1, ha2, hb1, hb2, hc1, zsmul_eq_mul, zsmul_eq_mul]
        push_cast
        ring

/-- Entry `W_n(x)[6, 6] = (2n + 4) Q(x)` for `n ≥ 2`. -/
theorem byzovPushkarevMatrixW_six_six {n : ℕ} (hn : 2 ≤ n) :
    byzovPushkarevMatrixW n 6 6 = (2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n := by
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  set Q := byzovPushkarevPolyQ n
  set R := byzovPushkarevPolyR n
  set S := byzovPushkarevPolyS n
  have hx_cyc : x ^ (2 * n + 3) = 1 := root_pow_two_mul_add_three n
  rw [byzovPushkarevMatrixW_six_eq, byzovPushkarevCompactRowZero_six,
    byzovPushkarevCompactRowSix_six, one_mul]
  have h0 : Q * (x * (1 + x ^ n)) = 2 * Q := by
    calc Q * (x * (1 + x ^ n)) = x * Q + (x * x ^ n) * Q := by ring
      _ = x * Q + x ^ (n + 1) * Q := by rw [root_mul_pow]
      _ = 2 * Q := by
          rw [root_mul_byzovPushkarevPolyQ, root_pow_mul_byzovPushkarevPolyQ n (n + 1)]; ring
  have h1 : x * (x * (1 + x ^ n)) = x ^ 2 + x ^ (n + 2) := by
    have ha : x ^ 2 * x ^ n = x ^ (n + 2) := by
      rw [root_pow_mul_pow, show 2 + n = n + 2 by omega]
    linear_combination ha
  have h2 : x * (x ^ 2 * (x * (1 + x ^ n))) = x ^ 4 + x ^ (n + 4) := by
    have ha : x ^ 4 * x ^ n = x ^ (n + 4) := by
      rw [root_pow_mul_pow, show 4 + n = n + 4 by omega]
    linear_combination ha
  have h3 : x ^ (n - 1) * (x ^ 3 * (x * (1 + x ^ n))) = x ^ (n + 3) + 1 := by
    have ha : x ^ (n - 1) * (x ^ 3 * x) = x ^ (n + 3) := by
      rw [root_pow_mul_self, root_pow_mul_pow, show n - 1 + (3 + 1) = n + 3 by omega]
    have hb : x ^ (n + 3) * x ^ n = 1 := by
      rw [root_pow_mul_pow, show n + 3 + n = 2 * n + 3 by omega, hx_cyc]
    calc x ^ (n - 1) * (x ^ 3 * (x * (1 + x ^ n)))
        = (x ^ (n - 1) * (x ^ 3 * x)) * (1 + x ^ n) := by ring
      _ = x ^ (n + 3) + x ^ (n + 3) * x ^ n := by rw [ha]; ring
      _ = x ^ (n + 3) + 1 := by rw [hb]
  have h4 : x ^ (n - 2) * (x ^ 4 * (x * (1 + x ^ n))) = x ^ (n + 3) + 1 := by
    have ha : x ^ (n - 2) * (x ^ 4 * x) = x ^ (n + 3) := by
      rw [root_pow_mul_self, root_pow_mul_pow, show n - 2 + (4 + 1) = n + 3 by omega]
    have hb : x ^ (n + 3) * x ^ n = 1 := by
      rw [root_pow_mul_pow, show n + 3 + n = 2 * n + 3 by omega, hx_cyc]
    calc x ^ (n - 2) * (x ^ 4 * (x * (1 + x ^ n)))
        = (x ^ (n - 2) * (x ^ 4 * x)) * (1 + x ^ n) := by ring
      _ = x ^ (n + 3) + x ^ (n + 3) * x ^ n := by rw [ha]; ring
      _ = x ^ (n + 3) + 1 := by rw [hb]
  have h5 : R * (x ^ 5 * (x * (1 + x ^ n))) =
      2 * Q - x ^ (n + 5) - x ^ 4 - x ^ 2 - x ^ (n + 4) := by
    have ha : x ^ 5 * (x * (1 + x ^ n)) = x ^ 6 + x ^ (n + 6) := by
      have h' : x ^ 6 * x ^ n = x ^ (n + 6) := by
        rw [root_pow_mul_pow, show 6 + n = n + 6 by omega]
      linear_combination h'
    dsimp only [R]
    rw [ha, byzovPushkarevPolyR_def]
    have hb1 : x ^ (n - 1) * x ^ 6 = x ^ (n + 5) := by
      rw [root_pow_mul_pow, show n - 1 + 6 = n + 5 by omega]
    have hc1 : x ^ (2 * n + 1) * x ^ 6 = x ^ 4 := by
      rw [root_pow_mul_pow, root_pow_mod_eq n 4 (by omega)]
    have hb2 : x ^ (n - 1) * x ^ (n + 6) = x ^ 2 := by
      rw [root_pow_mul_pow, root_pow_mod_eq n 2 (by omega)]
    have hc2 : x ^ (2 * n + 1) * x ^ (n + 6) = x ^ (n + 4) := by
      rw [root_pow_mul_pow, root_pow_mod_eq n (n + 4) (by omega)]
    calc (Q - x ^ (n - 1) - x ^ (2 * n + 1)) * (x ^ 6 + x ^ (n + 6))
        = x ^ 6 * Q + x ^ (n + 6) * Q - x ^ (n - 1) * x ^ 6 - x ^ (2 * n + 1) * x ^ 6 -
            x ^ (n - 1) * x ^ (n + 6) - x ^ (2 * n + 1) * x ^ (n + 6) := by ring
      _ = 2 * Q - x ^ (n + 5) - x ^ 4 - x ^ 2 - x ^ (n + 4) := by
          rw [root_pow_mul_byzovPushkarevPolyQ n 6, root_pow_mul_byzovPushkarevPolyQ n (n + 6),
            hb1, hc1, hb2, hc2]; ring
  have h78 : x ^ 2 * S + x * S =
      2 * Q - x ^ 2 - x ^ 4 - x ^ (n + 4) - x ^ (n + 5) -
        x - x ^ 3 - x ^ (n + 3) - x ^ (n + 4) := by
    rw [root_sq_mul_polyS, root_mul_polyS]; ring
  rw [h0, h1, h2, h3, h4, h5, byzovPushkarevPolyS_mul_self n]
  calc 2 * Q + (x ^ 2 + x ^ (n + 2)) + (x ^ 4 + x ^ (n + 4)) + (x ^ (n + 3) + 1) +
          (x ^ (n + 3) + 1) + (2 * Q - x ^ (n + 5) - x ^ 4 - x ^ 2 - x ^ (n + 4)) +
          ((2 * (n : ℤ) - 5) • Q + 1 + 2 * x ^ 2 + 2 * x ^ (n + 2) + 2 * x ^ (n + 3) +
            x ^ 4 + 2 * x ^ (n + 4) + 2 * x ^ (n + 5) + x + 2 * x ^ 2 + x ^ 3) +
          x ^ 2 * S + x * S + (3 : ℤ) • S
      = 4 * Q + (2 * (n : ℤ) - 5) • Q + 3 + 4 * x ^ 2 + 3 * x ^ (n + 2) + 4 * x ^ (n + 3) +
          x ^ 4 + 2 * x ^ (n + 4) + x ^ (n + 5) + x + x ^ 3 + (x ^ 2 * S + x * S) + 3 * S := by
        rw [zsmul_eq_mul]; ring
    _ = 6 * Q + (2 * (n : ℤ) - 5) • Q + 3 + 3 * x ^ 2 + 3 * x ^ (n + 2) + 3 * x ^ (n + 3) +
          3 * (Q - 1 - x ^ 2 - x ^ (n + 2) - x ^ (n + 3)) := by
        dsimp only [S]
        rw [h78, byzovPushkarevPolyS_def]; ring
    _ = (2 * (n : ℤ) + 4) • Q := by
        rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring

/-- Core quadratic matrix congruence in `\label{th:main}`: for every `n ≥ 2`,
`A_n(x)^2 + 3 A_n(x) = (2n + 4) Q_n(x) J_9` in `M_9(ℤ[X] / (X^{2n+3} - 1))`. -/
theorem byzovPushkarevCompactMatrix_sq_add_three_smul {n : ℕ} (hn : 2 ≤ n) :
    byzovPushkarevCompactMatrix n ^ 2 + (3 : ℤ) • byzovPushkarevCompactMatrix n =
      ((2 * (n : ℤ) + 4) • byzovPushkarevPolyQ n) • allOnes (Fin 9) _ := by
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  set Q := byzovPushkarevPolyQ n
  rw [← byzovPushkarevMatrixW_def]
  have hrow_top : ∀ (r : Fin 9), (r : ℕ) < 6 → ∀ c : Fin 9,
      byzovPushkarevMatrixW n r c = x ^ (r : ℕ) * byzovPushkarevMatrixW n 0 c := by
    intro r hr c
    have hBr : ∀ k : Fin 9, byzovPushkarevCompactMatrix n r k =
        x ^ (r : ℕ) * byzovPushkarevCompactMatrix n 0 k := fun k ↦ by
      rw [byzovPushkarevCompactMatrix_apply_top hr, byzovPushkarevCompactMatrix_zero_apply]
    simp only [byzovPushkarevMatrixW_apply, hBr, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    · exact (mul_smul_comm _ _ _).symm
  have hrow_bot : ∀ (r : Fin 9), ¬ (r : ℕ) < 6 → ∀ c : Fin 9,
      byzovPushkarevMatrixW n r c = byzovPushkarevMatrixW n 6 c := by
    intro r hr c
    have hBr : ∀ k : Fin 9,
        byzovPushkarevCompactMatrix n r k = byzovPushkarevCompactMatrix n 6 k := fun k ↦ by
      rw [byzovPushkarevCompactMatrix_apply_bot hr, byzovPushkarevCompactMatrix_six_apply]
    simp only [byzovPushkarevMatrixW_apply, hBr]
  have hcol_shift : ∀ (c : Fin 9) (s : ℕ),
      (∀ k : Fin 9, byzovPushkarevCompactMatrix n k c =
        x ^ s * byzovPushkarevCompactMatrix n k 1) →
      ∀ r : Fin 9, byzovPushkarevMatrixW n r c = x ^ s * byzovPushkarevMatrixW n r 1 := by
    intro c s hBc r
    simp only [byzovPushkarevMatrixW_apply, hBc, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · exact (mul_smul_comm _ _ _).symm
  have hB_col2 : ∀ k : Fin 9,
      byzovPushkarevCompactMatrix n k 2 = x ^ 1 * byzovPushkarevCompactMatrix n k 1 := fun k ↦ by
    simpa [pow_one] using byzovPushkarevCompactMatrix_col_two n k
  have hB_col3 : ∀ k : Fin 9,
      byzovPushkarevCompactMatrix n k 3 = x ^ (n - 1) * byzovPushkarevCompactMatrix n k 1 :=
    byzovPushkarevCompactMatrix_col_three n
  have hB_col4 : ∀ k : Fin 9,
      byzovPushkarevCompactMatrix n k 4 = x ^ (n - 2) * byzovPushkarevCompactMatrix n k 1 :=
    byzovPushkarevCompactMatrix_col_four n
  have hB_col7 : ∀ k : Fin 9,
      byzovPushkarevCompactMatrix n k 7 = x ^ 2 * byzovPushkarevCompactMatrix n k 1 :=
    byzovPushkarevCompactMatrix_col_seven n
  have hB_col8 : ∀ k : Fin 9,
      byzovPushkarevCompactMatrix n k 8 = x ^ 1 * byzovPushkarevCompactMatrix n k 1 := fun k ↦ by
    simpa [pow_one] using byzovPushkarevCompactMatrix_col_eight n k
  have hshift_Q : ∀ s : ℕ, x ^ s * ((2 * (n : ℤ) + 4) • Q) = (2 * (n : ℤ) + 4) • Q := fun s ↦ by
    rw [mul_smul_comm, root_pow_mul_byzovPushkarevPolyQ]
  have hW0_c : ∀ (c : Fin 9) (s : ℕ),
      (∀ k : Fin 9, byzovPushkarevCompactMatrix n k c =
        x ^ s * byzovPushkarevCompactMatrix n k 1) →
      byzovPushkarevMatrixW n 0 c = (2 * (n : ℤ) + 4) • Q := fun c s hBc ↦ by
    rw [hcol_shift c s hBc 0, byzovPushkarevMatrixW_zero_one hn, hshift_Q]
  have hW6_c : ∀ (c : Fin 9) (s : ℕ),
      (∀ k : Fin 9, byzovPushkarevCompactMatrix n k c =
        x ^ s * byzovPushkarevCompactMatrix n k 1) →
      byzovPushkarevMatrixW n 6 c = (2 * (n : ℤ) + 4) • Q := fun c s hBc ↦ by
    rw [hcol_shift c s hBc 6, byzovPushkarevMatrixW_six_one hn, hshift_Q]
  have hW0 : ∀ c : Fin 9, byzovPushkarevMatrixW n 0 c = (2 * (n : ℤ) + 4) • Q := by
    intro c
    fin_cases c
    · exact byzovPushkarevMatrixW_zero_zero n
    · exact byzovPushkarevMatrixW_zero_one hn
    · exact hW0_c 2 1 hB_col2
    · exact hW0_c 3 (n - 1) hB_col3
    · exact hW0_c 4 (n - 2) hB_col4
    · exact byzovPushkarevMatrixW_zero_five hn
    · exact byzovPushkarevMatrixW_zero_six hn
    · exact hW0_c 7 2 hB_col7
    · exact hW0_c 8 1 hB_col8
  have hW6 : ∀ c : Fin 9, byzovPushkarevMatrixW n 6 c = (2 * (n : ℤ) + 4) • Q := by
    intro c
    fin_cases c
    · exact byzovPushkarevMatrixW_six_zero n
    · exact byzovPushkarevMatrixW_six_one hn
    · exact hW6_c 2 1 hB_col2
    · exact hW6_c 3 (n - 1) hB_col3
    · exact hW6_c 4 (n - 2) hB_col4
    · exact byzovPushkarevMatrixW_six_five hn
    · exact byzovPushkarevMatrixW_six_six hn
    · exact hW6_c 7 2 hB_col7
    · exact hW6_c 8 1 hB_col8
  ext r c
  rw [Matrix.smul_apply, allOnes_apply, smul_eq_mul, mul_one]
  by_cases hr : (r : ℕ) < 6
  · rw [hrow_top r hr c, hW0 c, hshift_Q]
  · rw [hrow_bot r hr c, hW6 c]

end BottomRowAndCongruence

end Papers.arxiv_2603_07707
