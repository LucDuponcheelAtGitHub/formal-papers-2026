module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anjelin Mariya Johnson and S. N. Fathima,
"On Congruences modulo powers of 3 for Simultaneously l-Regular and t-Distinct Partitions in
k-Colors", arXiv:2607.11499v3, https://arxiv.org/abs/2607.11499.
Original paper copyright (c) 2026 Anjelin Mariya Johnson and S. N. Fathima, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Multiplicity

/-!
# Huffing Matrices, Coefficient Vectors, and $3$-Adic Valuation Bounds

This module formalizes the $1$-indexed Huffing matrix $M = (m_{i,j})_{i,j \ge 1}$, the transition
matrices $A = (a_{i,j})_{i,j \ge 1}$ and $B = (b_{i,j})_{i,j \ge 1}$, the recursive coefficient
row vectors $x_k$ and $y_k$, and the $3$-adic valuation lower bounds and power-of-$3$ divisibility
properties from Anjelin Mariya Johnson and S. N. Fathima, *On Congruences modulo powers of 3 for
Simultaneously $l$-Regular and $t$-Distinct Partitions in $k$-Colors* (`arXiv:2607.11499v3`). All
declarations live in `namespace Papers.arxiv_2607_11499`.

To model $\nu(0) = \infty$ faithfully alongside $\nu(n) = v_3(n)$ for $n \ne 0$, the $3$-adic
valuation `threeAdicVal` takes values in `WithTop ℤ` via `emultiplicity (3 : ℤ) n`.

## Main declarations

* `threeAdicVal`, `threeAdicVal_def`, `threeAdicVal_zero`, `threeAdicVal_one`,
  `threeAdicVal_eq_padicValInt_of_ne_zero`, `coe_le_threeAdicVal_iff`, `le_threeAdicVal_add`,
  `le_threeAdicVal_sum`, `le_threeAdicVal_finsum`, `add_le_threeAdicVal_mul`, `floor_rat_div_two`:
  extended $3$-adic valuation on $\mathbb{Z}$ and rational half-integer floor bridge.
* `huffingMatrixM`, `huffingMatrixM_rec`, `huffingMatrixM_eq_zero_of_lt`,
  `huffingMatrixM_eq_zero_of_three_mul_lt`: the $1$-indexed Huffing matrix $M$, its three-term
  recurrence for $i \ge 4$, and its band-support vanishing bounds $m_{i,j} = 0$ for $i < j$ or
  $3j < i$.
* `huffingMatrixA`, `huffingMatrixB`, `seqMatMul`: transition matrices $a_{i,j} = m_{4i-2, i+j-1}$
  and $b_{i,j} = m_{4i-3, i+j-1}$, their row/column support bounds, and infinite
  row-vector-by-matrix multiplication.
* `coeffVecX`, `coeffVecY`, `coeffVecX_eq_zero_of_gt`, `coeffVecX_succ_eq_sum_Icc`,
  `coeffVecY_three_eq_sum_Icc`, `coeffVecY_eq_zero_of_gt`, `coeffVecY_succ_eq_sum_Icc`: recursive
  coefficient vectors $x_k$ and $y_k$ and their finite support intervals.
* `le_threeAdicVal_huffingMatrixM`, `le_threeAdicVal_huffingMatrixA`,
  `le_threeAdicVal_coeffVecX`, `three_pow_dvd_coeffVecX`, `le_threeAdicVal_coeffVecY`,
  `three_pow_dvd_coeffVecY`: $3$-adic valuation lower bounds on $M$, $A$, $x_{k+1,j}$, and
  $y_{k+1,j}$, together with $3^{k+1} \mid x_{k,j}$ for $k \ge 1$ and $3^{k+1} \mid y_{k,j}$ for
  $k \ge 3$.

## Source correspondence

* Section 1 (Theorem 1.1, Eqs. (1.2)–(1.3), Theorem 1.5): definitions of $x_k$, $y_k$, $A$, $B$,
  and initial rows of $M$.
* Section 2 (Eq. (2.9), lines 413–443): recurrence, concrete entries, and vanishing bounds
  $m_{i,j} = 0$ for $j > i$ or $i > 3j$.
* Section 4 (Eqs. (4.1)–(4.2), lines 586–611): Tang's valuation bound on $m_{i,j}$, induced bound
  on $a_{i,j}$, inductive valuation bounds Eq. (4.1) ($k \ge 0$) and Eq. (4.2) (in the standing
  $k + 1 \ge 3$, i.e. $k \ge 2$, regime of Theorem 1.5 and Corollary 1.6, alongside the benchmark
  evaluation `threeAdicVal_coeffVecY_two_one` at $k = 1$), and divisibility by $3^{k+1}$.
-/

public section

namespace Papers.arxiv_2607_11499

section ThreeAdicVal

/-- Extended $3$-adic valuation $\nu_3 : \mathbb{Z} \to \mathbb{Z} \cup \{\infty\}$ sending $0$ to
$\top$ and a nonzero integer $n$ to the largest $k \ge 0$ with $3^k \mid n$. -/
noncomputable def threeAdicVal (n : ℤ) : WithTop ℤ :=
  (emultiplicity (3 : ℤ) n).map Nat.cast

/-- Unfolding identity for `threeAdicVal`. -/
theorem threeAdicVal_def (n : ℤ) :
    threeAdicVal n = (emultiplicity (3 : ℤ) n).map Nat.cast := by rfl

@[simp, grind =]
theorem threeAdicVal_zero : threeAdicVal 0 = ⊤ := by
  simp [threeAdicVal_def]

@[simp, grind =]
theorem threeAdicVal_one : threeAdicVal 1 = 0 := by
  have h1 : emultiplicity (3 : ℤ) 1 = 0 :=
    emultiplicity_eq_zero.mpr (by norm_num)
  rw [threeAdicVal_def, h1]
  rfl

/-- An integer lower bound $b \le \nu_3(n)$ holds in `WithTop ℤ` if and only if
$3^{\max(b, 0)} \mid n$; this equivalence holds unconditionally for all $b, n \in \mathbb{Z}$,
including $b < 0$ and $n = 0$. -/
@[simp, grind =]
theorem coe_le_threeAdicVal_iff (b : ℤ) (n : ℤ) :
    (b : WithTop ℤ) ≤ threeAdicVal n ↔ (3 : ℤ) ^ b.toNat ∣ n := by
  rw [threeAdicVal_def]
  obtain hb | hb := lt_or_ge b 0
  · rw [Int.toNat_of_nonpos hb.le, pow_zero]
    simp only [one_dvd, iff_true]
    cases he : emultiplicity (3 : ℤ) n with
    | top => exact le_top
    | coe k =>
      rw [ENat.map_natCast, WithTop.coe_le_coe]
      omega
  · rw [pow_dvd_iff_le_emultiplicity]
    cases he : emultiplicity (3 : ℤ) n with
    | top => simp [ENat.map_top]
    | coe k =>
      rw [ENat.map_natCast, WithTop.coe_le_coe, Nat.cast_le]
      omega

/-- For any nonzero integer $n$, `threeAdicVal n` agrees with `padicValInt 3 n`. -/
theorem threeAdicVal_eq_padicValInt_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    threeAdicVal n = ((padicValInt 3 n : ℤ) : WithTop ℤ) := by
  have hdvd : (3 : ℤ) ^ padicValInt 3 n ∣ n := padicValInt_dvd n
  have hndvd : ¬ (3 : ℤ) ^ (padicValInt 3 n + 1) ∣ n := by
    change ¬ ((3 : ℕ) : ℤ) ^ (padicValInt 3 n + 1) ∣ n
    rw [padicValInt_dvd_iff_of_ne_one (p := 3) (by decide)]
    omega
  have hle : (((padicValInt 3 n : ℕ) : ℤ) : WithTop ℤ) ≤ threeAdicVal n := by
    rw [coe_le_threeAdicVal_iff, Int.toNat_natCast]
    exact hdvd
  have hnle : ¬ (((padicValInt 3 n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ threeAdicVal n := by
    rw [coe_le_threeAdicVal_iff, Int.toNat_natCast]
    exact hndvd
  rw [threeAdicVal_def] at hle hnle ⊢
  cases he : emultiplicity (3 : ℤ) n with
  | top =>
    rw [he, ENat.map_top] at hnle
    exact False.elim (hnle le_top)
  | coe m =>
    rw [he, ENat.map_natCast] at hle hnle
    rw [ENat.map_natCast]
    rw [WithTop.coe_le_coe] at hle hnle
    congr 1
    omega

/-- Ultrametric inequality for lower bounds on `threeAdicVal` under addition. -/
theorem le_threeAdicVal_add {b : ℤ} {x y : ℤ}
    (hx : (b : WithTop ℤ) ≤ threeAdicVal x) (hy : (b : WithTop ℤ) ≤ threeAdicVal y) :
    (b : WithTop ℤ) ≤ threeAdicVal (x + y) := by
  rw [coe_le_threeAdicVal_iff] at hx hy ⊢
  exact dvd_add hx hy

/-- Ultrametric inequality for lower bounds on `threeAdicVal` over a finite sum. -/
theorem le_threeAdicVal_sum {ι : Type*} {s : Finset ι} {f : ι → ℤ} {b : ℤ}
    (hf : ∀ i ∈ s, (b : WithTop ℤ) ≤ threeAdicVal (f i)) :
    (b : WithTop ℤ) ≤ threeAdicVal (∑ i ∈ s, f i) := by
  rw [coe_le_threeAdicVal_iff]
  exact Finset.dvd_sum fun i hi ↦ (coe_le_threeAdicVal_iff b (f i)).mp (hf i hi)

/-- Ultrametric inequality for lower bounds on `threeAdicVal` over a finitely supported sum
`∑ᶠ i, f i`. -/
theorem le_threeAdicVal_finsum {ι : Type*} {f : ι → ℤ} {b : ℤ}
    (hf : ∀ i, (b : WithTop ℤ) ≤ threeAdicVal (f i)) :
    (b : WithTop ℤ) ≤ threeAdicVal (∑ᶠ i, f i) := by
  by_cases hfin : (Function.support f).Finite
  · rw [finsum_eq_sum f hfin]
    exact le_threeAdicVal_sum fun i _ ↦ hf i
  · rw [finsum_of_infinite_support hfin, threeAdicVal_zero]
    exact le_top

/-- Superadditivity of lower bounds on `threeAdicVal` under multiplication when the first lower
bound $a$ is nonnegative. -/
theorem add_le_threeAdicVal_mul {a b : ℤ} {x y : ℤ} (ha : 0 ≤ a)
    (hx : (a : WithTop ℤ) ≤ threeAdicVal x) (hy : (b : WithTop ℤ) ≤ threeAdicVal y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ threeAdicVal (x * y) := by
  rw [coe_le_threeAdicVal_iff] at hx hy ⊢
  obtain hb | hb := lt_or_ge b 0
  · have hpow : (3 : ℤ) ^ (a + b).toNat ∣ (3 : ℤ) ^ a.toNat :=
      pow_dvd_pow 3 (by omega)
    exact dvd_mul_of_dvd_left (dvd_trans hpow hx) y
  · rw [Int.toNat_add ha hb, pow_add]
    exact mul_dvd_mul hx hy

/-- For any integer $a$, the rational floor $\lfloor a / 2 \rfloor$ equals the Euclidean integer
quotient $a / 2$. -/
theorem floor_rat_div_two (a : ℤ) : ⌊(a : ℚ) / 2⌋ = a / 2 := by
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast (by omega : (a / 2) * 2 ≤ a)
  · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast (by omega : a < (a / 2 + 1) * 2)

end ThreeAdicVal

section HuffingMatrices

/-- The $1$-indexed Huffing matrix $M = (m_{i,j})_{i,j \ge 1}$ padded by $0$ along row $0$ and
column $0$, satisfying $m_{1,1} = 9$, $(m_{2,1}, m_{2,2}) = (6, 243)$,
$(m_{3,1}, m_{3,2}, m_{3,3}) = (1, 243, 6561)$, and
$m_{i,j} = 27 m_{i-1,j-1} + 9 m_{i-2,j-1} + m_{i-3,j-1}$ for $i \ge 4$ and $j \ge 1$. -/
def huffingMatrixM : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, 1 => 9
  | 1, _ => 0
  | 2, 1 => 6
  | 2, 2 => 243
  | 2, _ => 0
  | 3, 1 => 1
  | 3, 2 => 243
  | 3, 3 => 6561
  | 3, _ => 0
  | _ + 4, 0 => 0
  | m + 4, l + 1 =>
      27 * huffingMatrixM (m + 3) l + 9 * huffingMatrixM (m + 2) l +
        huffingMatrixM (m + 1) l

/-- Defining match equation for `huffingMatrixM`. -/
theorem huffingMatrixM_def (i j : ℕ) :
    huffingMatrixM i j =
      match i, j with
      | 0, _ => 0
      | 1, 1 => 9
      | 1, _ => 0
      | 2, 1 => 6
      | 2, 2 => 243
      | 2, _ => 0
      | 3, 1 => 1
      | 3, 2 => 243
      | 3, 3 => 6561
      | 3, _ => 0
      | _ + 4, 0 => 0
      | m + 4, l + 1 =>
          27 * huffingMatrixM (m + 3) l + 9 * huffingMatrixM (m + 2) l +
            huffingMatrixM (m + 1) l := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rcases j with _ | _ | j <;> rfl
    | succ i =>
      cases i with
      | zero => rcases j with _ | _ | _ | j <;> rfl
      | succ i =>
        cases i with
        | zero => rcases j with _ | _ | _ | _ | j <;> rfl
        | succ m => cases j <;> rfl

@[simp, grind =]
theorem huffingMatrixM_zero_left (j : ℕ) : huffingMatrixM 0 j = 0 := by rfl

@[simp, grind =]
theorem huffingMatrixM_zero_right (i : ℕ) : huffingMatrixM i 0 = 0 := by
  rcases i with _ | _ | _ | _ | m <;> rfl

@[simp, grind =]
theorem huffingMatrixM_one_one : huffingMatrixM 1 1 = 9 := by rfl

@[simp, grind =]
theorem huffingMatrixM_one_add_two (j : ℕ) : huffingMatrixM 1 (j + 2) = 0 := by rfl

/-- Off-diagonal vanishing $m_{1,j} = 0$ for $j \ne 1$. -/
theorem huffingMatrixM_one_of_ne_one {j : ℕ} (hj : j ≠ 1) : huffingMatrixM 1 j = 0 := by
  rcases j with _ | _ | j
  · rfl
  · exact absurd rfl hj
  · rfl

@[simp, grind =]
theorem huffingMatrixM_two_one : huffingMatrixM 2 1 = 6 := by rfl

@[simp, grind =]
theorem huffingMatrixM_two_two : huffingMatrixM 2 2 = 243 := by rfl

@[simp, grind =]
theorem huffingMatrixM_two_add_three (j : ℕ) : huffingMatrixM 2 (j + 3) = 0 := by rfl

/-- Row-2 vanishing $m_{2,j} = 0$ for $j \notin \{1, 2\}$. -/
theorem huffingMatrixM_two_of_ne {j : ℕ} (hj1 : j ≠ 1) (hj2 : j ≠ 2) :
    huffingMatrixM 2 j = 0 := by
  rcases j with _ | _ | _ | j
  · rfl
  · exact absurd rfl hj1
  · exact absurd rfl hj2
  · rfl

@[simp, grind =]
theorem huffingMatrixM_three_one : huffingMatrixM 3 1 = 1 := by rfl

@[simp, grind =]
theorem huffingMatrixM_three_two : huffingMatrixM 3 2 = 243 := by rfl

@[simp, grind =]
theorem huffingMatrixM_three_three : huffingMatrixM 3 3 = 6561 := by rfl

@[simp, grind =]
theorem huffingMatrixM_three_add_four (j : ℕ) : huffingMatrixM 3 (j + 4) = 0 := by rfl

/-- Row-3 vanishing $m_{3,j} = 0$ for $j \notin \{1, 2, 3\}$. -/
theorem huffingMatrixM_three_of_ne {j : ℕ} (hj1 : j ≠ 1) (hj2 : j ≠ 2) (hj3 : j ≠ 3) :
    huffingMatrixM 3 j = 0 := by
  rcases j with _ | _ | _ | _ | j
  · rfl
  · exact absurd rfl hj1
  · exact absurd rfl hj2
  · exact absurd rfl hj3
  · rfl

/-- Three-term recurrence $m_{i,j} = 27 m_{i-1,j-1} + 9 m_{i-2,j-1} + m_{i-3,j-1}$ for $i \ge 4$
and $j \ge 1$. -/
theorem huffingMatrixM_rec {i j : ℕ} (hi : 4 ≤ i) (hj : 1 ≤ j) :
    huffingMatrixM i j =
      27 * huffingMatrixM (i - 1) (j - 1) + 9 * huffingMatrixM (i - 2) (j - 1) +
        huffingMatrixM (i - 3) (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 4 := ⟨i - 4, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  rfl

/-- Concrete row-4 entries $(m_{4,2}, m_{4,3}, m_{4,4}) = (90, 8748, 177147)$ of the Huffing
matrix $M$. -/
theorem huffingMatrixM_row_four :
    huffingMatrixM 4 2 = 90 ∧ huffingMatrixM 4 3 = 8748 ∧ huffingMatrixM 4 4 = 177147 := by
  decide

/-- Concrete row-5 entries $(m_{5,2}, m_{5,3}, m_{5,4}, m_{5,5}) = (15, 4860, 295245, 4782969)$
of the Huffing matrix $M$. -/
theorem huffingMatrixM_row_five :
    huffingMatrixM 5 2 = 15 ∧ huffingMatrixM 5 3 = 4860 ∧
      huffingMatrixM 5 4 = 295245 ∧ huffingMatrixM 5 5 = 4782969 := by
  decide

/-- Upper-triangular vanishing $m_{i,j} = 0$ whenever $i < j$. -/
theorem huffingMatrixM_eq_zero_of_lt {i j : ℕ} (h : i < j) : huffingMatrixM i j = 0 := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rcases i with _ | _ | _ | _ | m
    · rfl
    · exact huffingMatrixM_one_of_ne_one (by omega)
    · exact huffingMatrixM_two_of_ne (by omega) (by omega)
    · exact huffingMatrixM_three_of_ne (by omega) (by omega) (by omega)
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      change 27 * huffingMatrixM (m + 3) l + 9 * huffingMatrixM (m + 2) l +
        huffingMatrixM (m + 1) l = 0
      rw [ih (m + 3) (by omega) (by omega),
        ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega)]
      ring

/-- Sub-band vanishing $m_{i,j} = 0$ whenever $3j < i$. -/
theorem huffingMatrixM_eq_zero_of_three_mul_lt {i j : ℕ} (h : 3 * j < i) :
    huffingMatrixM i j = 0 := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rcases j with _ | l
    · exact huffingMatrixM_zero_right i
    · have hi4 : 4 ≤ i := by omega
      rw [huffingMatrixM_rec hi4 (by omega),
        ih (i - 1) (by omega) (by omega),
        ih (i - 2) (by omega) (by omega),
        ih (i - 3) (by omega) (by omega)]
      ring

/-- The $1$-indexed transition matrix $A = (a_{i,j})_{i,j \ge 1}$ with $a_{i,j} = m_{4i-2, i+j-1}$,
extended by $0$ along row $0$ and column $0$. -/
def huffingMatrixA (i j : ℕ) : ℤ :=
  if 1 ≤ i ∧ 1 ≤ j then huffingMatrixM (4 * i - 2) (i + j - 1) else 0

/-- Unfolding identity for `huffingMatrixA`. -/
theorem huffingMatrixA_def (i j : ℕ) :
    huffingMatrixA i j =
      if 1 ≤ i ∧ 1 ≤ j then huffingMatrixM (4 * i - 2) (i + j - 1) else 0 := by rfl

@[simp, grind =]
theorem huffingMatrixA_zero_left (j : ℕ) : huffingMatrixA 0 j = 0 := by
  simp [huffingMatrixA_def]

@[simp, grind =]
theorem huffingMatrixA_zero_right (i : ℕ) : huffingMatrixA i 0 = 0 := by
  simp [huffingMatrixA_def]

/-- Evaluation of `huffingMatrixA` on $1$-based indices $i, j \ge 1$. -/
theorem huffingMatrixA_of_one_le {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    huffingMatrixA i j = huffingMatrixM (4 * i - 2) (i + j - 1) := by
  simp [huffingMatrixA_def, hi, hj]

/-- Row-support upper bound $a_{i,j} = 0$ for $i \ge 1$ and $j > 3i - 1$. -/
theorem huffingMatrixA_eq_zero_of_gt {i j : ℕ} (hi : 1 ≤ i) (hj : 3 * i - 1 < j) :
    huffingMatrixA i j = 0 := by
  rw [huffingMatrixA_of_one_le hi (by omega)]
  exact huffingMatrixM_eq_zero_of_lt (by omega)

/-- Sub-band vanishing $a_{i,j} = 0$ whenever $3j < i + 1$. -/
theorem huffingMatrixA_eq_zero_of_three_mul_lt {i j : ℕ} (hj : 3 * j < i + 1) :
    huffingMatrixA i j = 0 := by
  rw [huffingMatrixA_def]
  split_ifs with h
  · exact huffingMatrixM_eq_zero_of_three_mul_lt (by omega)
  · rfl

/-- The $1$-indexed transition matrix $B = (b_{i,j})_{i,j \ge 1}$ with $b_{i,j} = m_{4i-3, i+j-1}$,
extended by $0$ along row $0$ and column $0$. -/
def huffingMatrixB (i j : ℕ) : ℤ :=
  if 1 ≤ i ∧ 1 ≤ j then huffingMatrixM (4 * i - 3) (i + j - 1) else 0

/-- Unfolding identity for `huffingMatrixB`. -/
theorem huffingMatrixB_def (i j : ℕ) :
    huffingMatrixB i j =
      if 1 ≤ i ∧ 1 ≤ j then huffingMatrixM (4 * i - 3) (i + j - 1) else 0 := by rfl

@[simp, grind =]
theorem huffingMatrixB_zero_left (j : ℕ) : huffingMatrixB 0 j = 0 := by
  simp [huffingMatrixB_def]

@[simp, grind =]
theorem huffingMatrixB_zero_right (i : ℕ) : huffingMatrixB i 0 = 0 := by
  simp [huffingMatrixB_def]

/-- Evaluation of `huffingMatrixB` on $1$-based indices $i, j \ge 1$. -/
theorem huffingMatrixB_of_one_le {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    huffingMatrixB i j = huffingMatrixM (4 * i - 3) (i + j - 1) := by
  simp [huffingMatrixB_def, hi, hj]

/-- Row-support upper bound $b_{i,j} = 0$ for $i \ge 1$ and $j > 3i - 2$. -/
theorem huffingMatrixB_eq_zero_of_gt {i j : ℕ} (hi : 1 ≤ i) (hj : 3 * i - 2 < j) :
    huffingMatrixB i j = 0 := by
  rw [huffingMatrixB_of_one_le hi (by omega)]
  exact huffingMatrixM_eq_zero_of_lt (by omega)

/-- Sub-band vanishing $b_{i,j} = 0$ whenever $3j < i$. -/
theorem huffingMatrixB_eq_zero_of_three_mul_lt {i j : ℕ} (hj : 3 * j < i) :
    huffingMatrixB i j = 0 := by
  rw [huffingMatrixB_def]
  split_ifs with h
  · exact huffingMatrixM_eq_zero_of_three_mul_lt (by omega)
  · rfl

/-- Infinite row-vector-by-matrix product $(v \cdot P)_j = \sum_{i \in \mathbb{N}} v_i P_{i,j}$. -/
noncomputable def seqMatMul (v : ℕ → ℤ) (P : ℕ → ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ᶠ i : ℕ, v i * P i j

/-- Unfolding identity for `seqMatMul`. -/
theorem seqMatMul_def (v : ℕ → ℤ) (P : ℕ → ℕ → ℤ) (j : ℕ) :
    seqMatMul v P j = ∑ᶠ i : ℕ, v i * P i j := by rfl

/-- When $v$ vanishes at $0$ and strictly above $N$, `seqMatMul v P j` reduces to the
finite sum $\sum_{i=1}^N v_i P_{i,j}$. -/
theorem seqMatMul_eq_sum_Icc {v : ℕ → ℤ} {P : ℕ → ℕ → ℤ} {N : ℕ}
    (hv : ∀ i, i = 0 ∨ N < i → v i = 0) (j : ℕ) :
    seqMatMul v P j = ∑ i ∈ Finset.Icc 1 N, v i * P i j := by
  rw [seqMatMul_def]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  rw [Function.mem_support] at hi
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hbounds
  apply hi
  have hv0 : v i = 0 := hv i (by omega)
  rw [hv0, zero_mul]

/-- Recursive coefficient row vectors $x_k = (x_{k,i})_{i \ge 1}$ for the $(3, 3)$ partition
family, initialized at $x_1 = (9, 0, 0, \ldots)$ with $x_{k+1} = x_k \cdot A$ for $k \ge 1$. -/
noncomputable def coeffVecX : ℕ → ℕ → ℤ
  | 0 => fun _ ↦ 0
  | 1 => fun i ↦ if i = 1 then 9 else 0
  | k + 2 => seqMatMul (coeffVecX (k + 1)) huffingMatrixA

/-- Defining match equation for `coeffVecX`. -/
theorem coeffVecX_def (k i : ℕ) :
    coeffVecX k i =
      match k with
      | 0 => 0
      | 1 => if i = 1 then 9 else 0
      | m + 2 => seqMatMul (coeffVecX (m + 1)) huffingMatrixA i := by
  rcases k with _ | _ | m <;> rfl

@[simp, grind =]
theorem coeffVecX_zero_left (i : ℕ) : coeffVecX 0 i = 0 := by rfl

@[simp, grind =]
theorem coeffVecX_zero_right (k : ℕ) : coeffVecX k 0 = 0 := by
  rcases k with _ | _ | m
  · rfl
  · rfl
  · simp [coeffVecX, seqMatMul_def]

@[simp, grind =]
theorem coeffVecX_one_one : coeffVecX 1 1 = 9 := by rfl

@[simp, grind =]
theorem coeffVecX_one_add_two (i : ℕ) : coeffVecX 1 (i + 2) = 0 := by rfl

/-- Initial vector vanishing $x_{1,i} = 0$ for $i \ne 1$. -/
theorem coeffVecX_one_of_ne_one {i : ℕ} (hi : i ≠ 1) : coeffVecX 1 i = 0 := by
  simp [coeffVecX, hi]

/-- Transition identity $x_{k+1} = x_k \cdot A$ for $k \ge 1$. -/
theorem coeffVecX_succ {k : ℕ} (hk : 1 ≤ k) :
    coeffVecX (k + 1) = seqMatMul (coeffVecX k) huffingMatrixA := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rfl

private lemma two_mul_three_pow_add_one_div_two (m : ℕ) :
    2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
    omega

/-- Support bound $x_{k,i} = 0$ for $k \ge 1$ and $i > (3^{k-1} + 1) / 2$. -/
theorem coeffVecX_eq_zero_of_gt {k i : ℕ} (hk : 1 ≤ k) (hi : (3 ^ (k - 1) + 1) / 2 < i) :
    coeffVecX k i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing i with
  | zero =>
    have hi1 : 1 < i := hi
    exact coeffVecX_one_of_ne_one (by omega)
  | succ m ih =>
    have hi' : (3 ^ (m + 1) + 1) / 2 < i := hi
    rw [coeffVecX_succ (by omega), seqMatMul_def]
    have hterm : ∀ r : ℕ, coeffVecX (m + 1) r * huffingMatrixA r i = 0 := by
      intro r
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · by_cases hr : (3 ^ m + 1) / 2 < r
        · rw [ih hr, zero_mul]
        · have h2m := two_mul_three_pow_add_one_div_two m
          have h2m1 := two_mul_three_pow_add_one_div_two (m + 1)
          have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
          rw [huffingMatrixA_eq_zero_of_gt (by omega) (by omega), mul_zero]
    simp [hterm]

/-- Finite-sum formula $x_{k+1,j} = \sum_{i=1}^{(3^{k-1}+1)/2} x_{k,i} a_{i,j}$ for $k \ge 1$. -/
theorem coeffVecX_succ_eq_sum_Icc {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    coeffVecX (k + 1) j =
      ∑ i ∈ Finset.Icc 1 ((3 ^ (k - 1) + 1) / 2), coeffVecX k i * huffingMatrixA i j := by
  rw [coeffVecX_succ hk]
  apply seqMatMul_eq_sum_Icc
  rintro i (rfl | hi)
  · exact coeffVecX_zero_right k
  · exact coeffVecX_eq_zero_of_gt hk hi

/-- Concrete evaluation $x_{2,1} = 54$. -/
theorem coeffVecX_two_one : coeffVecX 2 1 = 54 := by
  rw [coeffVecX_succ_eq_sum_Icc (le_refl 1) 1]
  simp [huffingMatrixA_of_one_le]

/-- Concrete evaluation $x_{2,2} = 2187$. -/
theorem coeffVecX_two_two : coeffVecX 2 2 = 2187 := by
  rw [coeffVecX_succ_eq_sum_Icc (le_refl 1) 2]
  simp [huffingMatrixA_of_one_le]

/-- Recursive coefficient row vectors $y_k = (y_{k,i})_{i \ge 1}$ for the $(3, 27)$ partition
family, with $y_1 = (9, 0, \ldots)$, $y_2 = (3^2, 3^7, 3^{10}, 0, \ldots)$, $y_3 = y_2 \cdot B$,
and $y_{k+1} = y_k \cdot A$ for $k \ge 3$. -/
noncomputable def coeffVecY : ℕ → ℕ → ℤ
  | 0 => fun _ ↦ 0
  | 1 => fun i ↦ if i = 1 then 9 else 0
  | 2 => fun i ↦ match i with | 1 => 3 ^ 2 | 2 => 3 ^ 7 | 3 => 3 ^ 10 | _ => 0
  | 3 => seqMatMul (coeffVecY 2) huffingMatrixB
  | k + 4 => seqMatMul (coeffVecY (k + 3)) huffingMatrixA

/-- Defining match equation for `coeffVecY`. -/
theorem coeffVecY_def (k i : ℕ) :
    coeffVecY k i =
      match k with
      | 0 => 0
      | 1 => if i = 1 then 9 else 0
      | 2 => match i with | 1 => 3 ^ 2 | 2 => 3 ^ 7 | 3 => 3 ^ 10 | _ => 0
      | 3 => seqMatMul (coeffVecY 2) huffingMatrixB i
      | m + 4 => seqMatMul (coeffVecY (m + 3)) huffingMatrixA i := by
  rcases k with _ | _ | _ | _ | m <;> rfl

@[simp, grind =]
theorem coeffVecY_zero_left (i : ℕ) : coeffVecY 0 i = 0 := by rfl

@[simp, grind =]
theorem coeffVecY_zero_right (k : ℕ) : coeffVecY k 0 = 0 := by
  rcases k with _ | _ | _ | _ | m
  · rfl
  · rfl
  · rfl
  · simp [coeffVecY, seqMatMul_def]
  · simp [coeffVecY, seqMatMul_def]

@[simp, grind =]
theorem coeffVecY_one_one : coeffVecY 1 1 = 9 := by rfl

/-- Initial vector vanishing $y_{1,i} = 0$ for $i \ne 1$. -/
theorem coeffVecY_one_of_ne_one {i : ℕ} (hi : i ≠ 1) : coeffVecY 1 i = 0 := by
  simp [coeffVecY, hi]

@[simp, grind =]
theorem coeffVecY_two_one : coeffVecY 2 1 = 3 ^ 2 := by rfl

@[simp, grind =]
theorem coeffVecY_two_two : coeffVecY 2 2 = 3 ^ 7 := by rfl

@[simp, grind =]
theorem coeffVecY_two_three : coeffVecY 2 3 = 3 ^ 10 := by rfl

@[simp, grind =]
theorem coeffVecY_two_add_four (i : ℕ) : coeffVecY 2 (i + 4) = 0 := by rfl

/-- Support bound $y_{2,i} = 0$ for $i > 3$. -/
theorem coeffVecY_two_of_gt {i : ℕ} (hi : 3 < i) : coeffVecY 2 i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 4 := ⟨i - 4, by omega⟩
  rfl

/-- Finite-sum formula $y_{3,j} = \sum_{i=1}^3 y_{2,i} b_{i,j}$ for $y_3 = y_2 \cdot B$. -/
theorem coeffVecY_three_eq_sum_Icc (j : ℕ) :
    coeffVecY 3 j = ∑ i ∈ Finset.Icc 1 3, coeffVecY 2 i * huffingMatrixB i j := by
  change seqMatMul (coeffVecY 2) huffingMatrixB j = _
  apply seqMatMul_eq_sum_Icc
  rintro i (rfl | hi)
  · rfl
  · exact coeffVecY_two_of_gt hi

/-- Transition identity $y_{k+1} = y_k \cdot A$ for $k \ge 3$. -/
theorem coeffVecY_succ {k : ℕ} (hk : 3 ≤ k) :
    coeffVecY (k + 1) = seqMatMul (coeffVecY k) huffingMatrixA := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rfl

private lemma two_mul_three_pow_mul_thirteen_add_one_div_two (m : ℕ) :
    2 * ((3 ^ m * 13 + 1) / 2) = 3 ^ m * 13 + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpow : 3 ^ (m + 1) * 13 = 3 * (3 ^ m * 13) := by ring
    omega

/-- Support bound $y_{k,i} = 0$ for $k \ge 3$ and $i > (3^{k-3} \cdot 13 + 1) / 2$. -/
theorem coeffVecY_eq_zero_of_gt {k i : ℕ} (hk : 3 ≤ k)
    (hi : (3 ^ (k - 3) * 13 + 1) / 2 < i) :
    coeffVecY k i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  clear hk
  induction m generalizing i with
  | zero =>
    rw [coeffVecY_three_eq_sum_Icc]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hi7 : 7 < i := hi
    rw [huffingMatrixB_eq_zero_of_gt hr.1 (by omega), mul_zero]
  | succ m ih =>
    have hi' : (3 ^ (m + 1) * 13 + 1) / 2 < i := hi
    rw [coeffVecY_succ (by omega), seqMatMul_def]
    have hterm : ∀ r : ℕ, coeffVecY (m + 3) r * huffingMatrixA r i = 0 := by
      intro r
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · by_cases hr : (3 ^ m * 13 + 1) / 2 < r
        · rw [ih hr, zero_mul]
        · have h2m := two_mul_three_pow_mul_thirteen_add_one_div_two m
          have h2m1 := two_mul_three_pow_mul_thirteen_add_one_div_two (m + 1)
          have hpow : 3 ^ (m + 1) * 13 = 3 * (3 ^ m * 13) := by ring
          rw [huffingMatrixA_eq_zero_of_gt (by omega) (by omega), mul_zero]
    simp [hterm]

/-- Finite-sum formula $y_{k+1,j} = \sum_{i=1}^{(3^{k-3} \cdot 13 + 1)/2} y_{k,i} a_{i,j}$ for
$k \ge 3$. -/
theorem coeffVecY_succ_eq_sum_Icc {k : ℕ} (hk : 3 ≤ k) (j : ℕ) :
    coeffVecY (k + 1) j =
      ∑ i ∈ Finset.Icc 1 ((3 ^ (k - 3) * 13 + 1) / 2), coeffVecY k i * huffingMatrixA i j := by
  rw [coeffVecY_succ hk]
  apply seqMatMul_eq_sum_Icc
  rintro i (rfl | hi)
  · exact coeffVecY_zero_right k
  · exact coeffVecY_eq_zero_of_gt hk hi

/-- Concrete evaluation $y_{3,1} = 91935$. -/
theorem coeffVecY_three_one : coeffVecY 3 1 = 91935 := by
  rw [coeffVecY_three_eq_sum_Icc 1]
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  rw [huffingMatrixB_of_one_le (by omega) (by omega),
    huffingMatrixB_of_one_le (by omega) (by omega),
    huffingMatrixB_of_one_le (by omega) (by omega)]
  decide

private lemma rat_floor_linear_eq_ediv (a b c : ℤ) :
    ⌊((a : ℚ) - (b : ℚ) - (c : ℚ)) / 2⌋ = (a - b - c) / 2 := by
  have hcast : ((a : ℚ) - (b : ℚ) - (c : ℚ)) = ((a - b - c : ℤ) : ℚ) := by push_cast; ring
  rw [hcast, floor_rat_div_two]

private lemma le_threeAdicVal_huffingMatrixM_ediv :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      (((9 * (j : ℤ) - 3 * (i : ℤ) - 1) / 2 : ℤ) : WithTop ℤ) ≤
        threeAdicVal (huffingMatrixM i j) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro j hi hj
    by_cases hij : i < j
    · rw [huffingMatrixM_eq_zero_of_lt hij, threeAdicVal_zero]
      exact le_top
    rcases i with _ | _ | _ | _ | m
    · omega
    · obtain rfl : j = 1 := by omega
      rw [coe_le_threeAdicVal_iff]
      decide
    · have hj12 : j = 1 ∨ j = 2 := by omega
      rcases hj12 with rfl | rfl <;> rw [coe_le_threeAdicVal_iff] <;> decide
    · have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj123 with rfl | rfl | rfl <;> rw [coe_le_threeAdicVal_iff] <;> decide
    · rcases j with _ | _ | l
      · omega
      · rw [huffingMatrixM_eq_zero_of_three_mul_lt (by omega), threeAdicVal_zero]
        exact le_top
      · rw [huffingMatrixM_rec (by omega) (by omega)]
        have h1 := ih (m + 3) (by omega) (l + 1) (by omega) (Nat.succ_pos l)
        have h2 := ih (m + 2) (by omega) (l + 1) (by omega) (Nat.succ_pos l)
        have h3 := ih (m + 1) (by omega) (l + 1) (by omega) (Nat.succ_pos l)
        have hv27 : ((3 : ℤ) : WithTop ℤ) ≤ threeAdicVal 27 := by
          rw [coe_le_threeAdicVal_iff]; decide
        have hv9 : ((2 : ℤ) : WithTop ℤ) ≤ threeAdicVal 9 := by
          rw [coe_le_threeAdicVal_iff]; decide
        have ht1 : (((9 * ((l + 2 : ℕ) : ℤ) - 3 * ((m + 4 : ℕ) : ℤ) - 1) / 2 : ℤ) : WithTop ℤ) ≤
            threeAdicVal (27 * huffingMatrixM (m + 3) (l + 1)) := by
          refine le_trans ?_ (add_le_threeAdicVal_mul (by omega) hv27 h1)
          exact WithTop.coe_le_coe.mpr (by omega)
        have ht2 : (((9 * ((l + 2 : ℕ) : ℤ) - 3 * ((m + 4 : ℕ) : ℤ) - 1) / 2 : ℤ) : WithTop ℤ) ≤
            threeAdicVal (9 * huffingMatrixM (m + 2) (l + 1)) := by
          refine le_trans ?_ (add_le_threeAdicVal_mul (by omega) hv9 h2)
          exact WithTop.coe_le_coe.mpr (by omega)
        have ht3 : (((9 * ((l + 2 : ℕ) : ℤ) - 3 * ((m + 4 : ℕ) : ℤ) - 1) / 2 : ℤ) : WithTop ℤ) ≤
            threeAdicVal (huffingMatrixM (m + 1) (l + 1)) := by
          refine le_trans ?_ h3
          exact WithTop.coe_le_coe.mpr (by omega)
        exact le_threeAdicVal_add (le_threeAdicVal_add ht1 ht2) ht3

/-- Tang's $3$-adic valuation bound $\nu_3(m_{i,j}) \ge \lfloor (9j - 3i - 1)/2 \rfloor$ for all
$i, j \ge 1$. -/
theorem le_threeAdicVal_huffingMatrixM {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ((⌊(9 * (j : ℚ) - 3 * (i : ℚ) - 1) / 2⌋ : ℤ) : WithTop ℤ) ≤
      threeAdicVal (huffingMatrixM i j) := by
  have hfl : ⌊(9 * (j : ℚ) - 3 * (i : ℚ) - 1) / 2⌋ = (9 * (j : ℤ) - 3 * (i : ℤ) - 1) / 2 := by
    rw [show (9 * (j : ℚ) - 3 * (i : ℚ) - 1) =
        ((9 * (j : ℤ) - 3 * (i : ℤ) - 1 : ℤ) : ℚ) by push_cast; ring,
      floor_rat_div_two]
  rw [hfl]
  exact le_threeAdicVal_huffingMatrixM_ediv i j hi hj

/-- $3$-adic valuation bound $\nu_3(a_{i,j}) \ge \lfloor (9j - 3i - 4)/2 \rfloor$ for all
$i, j \ge 1$. -/
theorem le_threeAdicVal_huffingMatrixA {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ((⌊(9 * (j : ℚ) - 3 * (i : ℚ) - 4) / 2⌋ : ℤ) : WithTop ℤ) ≤
      threeAdicVal (huffingMatrixA i j) := by
  rw [huffingMatrixA_of_one_le hi hj]
  have harg : (9 * (j : ℚ) - 3 * (i : ℚ) - 4) / 2 =
      (9 * ((i + j - 1 : ℕ) : ℚ) - 3 * ((4 * i - 2 : ℕ) : ℚ) - 1) / 2 := by
    have hiQ : ((4 * i - 2 : ℕ) : ℚ) = 4 * (i : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hjQ : ((i + j - 1 : ℕ) : ℚ) = (i : ℚ) + (j : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hiQ, hjQ]
    ring
  rw [harg]
  exact le_threeAdicVal_huffingMatrixM (by omega) (by omega)

private lemma floor_nine_mul_sub_nine (j : ℕ) :
    ⌊(9 * (j : ℚ) - 9) / 2⌋ = (9 * (j : ℤ) - 9) / 2 := by
  have hcast : 9 * (j : ℚ) - 9 = ((9 * (j : ℤ) - 9 : ℤ) : ℚ) := by push_cast; ring
  rw [hcast, floor_rat_div_two]

private lemma le_threeAdicVal_seqMatMul_huffingMatrixA {v : ℕ → ℤ} {c : ℤ} (hc : 2 ≤ c)
    (hv0 : v 0 = 0)
    (hv : ∀ {i : ℕ}, 1 ≤ i →
      ((c + (9 * (i : ℤ) - 9) / 2 : ℤ) : WithTop ℤ) ≤ threeAdicVal (v i))
    {j : ℕ} (hj : 1 ≤ j) :
    ((c + 1 + (9 * (j : ℤ) - 9) / 2 : ℤ) : WithTop ℤ) ≤
      threeAdicVal (seqMatMul v huffingMatrixA j) := by
  rw [seqMatMul_def]
  apply le_threeAdicVal_finsum
  intro i
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [hv0, zero_mul, threeAdicVal_zero]
    exact le_top
  · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hvi := hv hi
    have hai : (((9 * (j : ℤ) - 3 * (i : ℤ) - 4) / 2 : ℤ) : WithTop ℤ) ≤
        threeAdicVal (huffingMatrixA i j) := by
      have hfl : ⌊(9 * (j : ℚ) - 3 * (i : ℚ) - 4) / 2⌋ =
          (9 * (j : ℤ) - 3 * (i : ℤ) - 4) / 2 := by
        rw [show (9 * (j : ℚ) - 3 * (i : ℚ) - 4) =
            ((9 * (j : ℤ) - 3 * (i : ℤ) - 4 : ℤ) : ℚ) by push_cast; ring,
          floor_rat_div_two]
      have hA := le_threeAdicVal_huffingMatrixA hi hj
      rwa [hfl] at hA
    refine le_trans ?_ (add_le_threeAdicVal_mul (by omega) hvi hai)
    apply WithTop.coe_le_coe.mpr
    rcases eq_or_ne i 1 with rfl | hi1 <;> omega

/-- Valuation lower bound $\nu_3(x_{k+1,j}) \ge k + 2 + \lfloor (9j - 9)/2 \rfloor$ for all
$k \ge 0$ and $j \ge 1$. -/
theorem le_threeAdicVal_coeffVecX (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (((k : ℤ) + 2 + ⌊(9 * (j : ℚ) - 9) / 2⌋ : ℤ) : WithTop ℤ) ≤
      threeAdicVal (coeffVecX (k + 1) j) := by
  simp only [floor_nine_mul_sub_nine]
  induction k generalizing j with
  | zero =>
    rcases eq_or_ne j 1 with rfl | hj1
    · rw [coe_le_threeAdicVal_iff]
      decide
    · rw [coeffVecX_one_of_ne_one hj1, threeAdicVal_zero]
      exact le_top
  | succ k ih =>
    rw [coeffVecX_succ (Nat.succ_pos k)]
    have hstep := le_threeAdicVal_seqMatMul_huffingMatrixA (c := (k : ℤ) + 2) (by omega)
      (coeffVecX_zero_right (k + 1)) (fun hi ↦ ih hi) hj
    refine le_trans ?_ hstep
    exact WithTop.coe_le_coe.mpr (by omega)

/-- Power-of-$3$ divisibility $3^{k+1} \mid x_{k,j}$ for all $k \ge 1$ and $j \ge 1$. -/
theorem three_pow_dvd_coeffVecX {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (3 : ℤ) ^ (k + 1) ∣ coeffVecX k j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hval := le_threeAdicVal_coeffVecX m hj
  rw [floor_nine_mul_sub_nine] at hval
  have hle : (((m + 1 + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ threeAdicVal (coeffVecX (m + 1) j) :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) hval
  rw [coe_le_threeAdicVal_iff, Int.toNat_natCast] at hle
  exact hle

/-- Exact valuation $\nu_3(y_{2,1}) = 2$, strictly below $1 + 2 + \lfloor (9 \cdot 1 - 9)/2 \rfloor
= 3$. -/
theorem threeAdicVal_coeffVecY_two_one :
    threeAdicVal (coeffVecY 2 1) = ((2 : ℤ) : WithTop ℤ) := by
  rw [coeffVecY_two_one, show (3 ^ 2 : ℤ) = 9 by norm_num,
    threeAdicVal_eq_padicValInt_of_ne_zero (by norm_num)]
  set v := padicValInt 3 (9 : ℤ)
  have hpadic : v = 2 := by
    apply le_antisymm
    · by_contra hlt
      have hd : ((3 : ℕ) : ℤ) ^ 3 ∣ (9 : ℤ) :=
        (padicValInt_dvd_iff_of_ne_one (p := 3) (by decide) 3 9).mpr (Or.inr (by omega))
      norm_num at hd
    · have hd : ((3 : ℕ) : ℤ) ^ 2 ∣ (9 : ℤ) := by norm_num
      rcases (padicValInt_dvd_iff_of_ne_one (p := 3) (by decide) 2 9).mp hd with h0 | hle
      · norm_num at h0
      · exact hle
  rw [hpadic]
  rfl

/-- Valuation lower bound $\nu_3(y_{k+1,j}) \ge k + 2 + \lfloor (9j - 9)/2 \rfloor$ for all
$k \ge 2$ and $j \ge 1$. -/
theorem le_threeAdicVal_coeffVecY {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) :
    (((k : ℤ) + 2 + ⌊(9 * (j : ℚ) - 9) / 2⌋ : ℤ) : WithTop ℤ) ≤
      threeAdicVal (coeffVecY (k + 1) j) := by
  simp only [floor_nine_mul_sub_nine]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction d generalizing j with
  | zero =>
    rw [coeffVecY_three_eq_sum_Icc]
    apply le_threeAdicVal_sum
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi123 : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi123 with rfl | rfl | rfl
    · rcases eq_or_ne j 1 with rfl | hj1
      · rw [coeffVecY_two_one, huffingMatrixB_of_one_le (le_refl 1) (le_refl 1),
          huffingMatrixM_one_one, coe_le_threeAdicVal_iff]
        decide
      · rw [huffingMatrixB_eq_zero_of_gt (le_refl 1) (by omega), mul_zero,
          threeAdicVal_zero]
        exact le_top
    · rw [huffingMatrixB_of_one_le (by omega) hj]
      have hj2 : 2 + j - 1 = j + 1 := by omega
      rw [hj2]
      have hv2 : ((7 : ℤ) : WithTop ℤ) ≤ threeAdicVal (coeffVecY 2 2) := by
        rw [coeffVecY_two_two, coe_le_threeAdicVal_iff]
        decide
      have hm5 := le_threeAdicVal_huffingMatrixM_ediv 5 (j + 1) (by omega) (by omega)
      refine le_trans ?_ (add_le_threeAdicVal_mul (by omega) hv2 hm5)
      exact WithTop.coe_le_coe.mpr (by omega)
    · rw [huffingMatrixB_of_one_le (by omega) hj]
      have hj3 : 3 + j - 1 = j + 2 := by omega
      rw [hj3]
      have hv3 : ((10 : ℤ) : WithTop ℤ) ≤ threeAdicVal (coeffVecY 2 3) := by
        rw [coeffVecY_two_three, coe_le_threeAdicVal_iff]
        decide
      have hm9 := le_threeAdicVal_huffingMatrixM_ediv 9 (j + 2) (by omega) (by omega)
      refine le_trans ?_ (add_le_threeAdicVal_mul (by omega) hv3 hm9)
      exact WithTop.coe_le_coe.mpr (by omega)
  | succ d ih =>
    rw [coeffVecY_succ (by omega)]
    have hstep := le_threeAdicVal_seqMatMul_huffingMatrixA (c := ((d + 2 : ℕ) : ℤ) + 2) (by omega)
      (coeffVecY_zero_right (d + 3)) (fun hi ↦ ih hi) hj
    refine le_trans ?_ hstep
    exact WithTop.coe_le_coe.mpr (by omega)

/-- Power-of-$3$ divisibility $3^{k+1} \mid y_{k,j}$ for all $k \ge 3$ and $j \ge 1$. -/
theorem three_pow_dvd_coeffVecY {k j : ℕ} (hk : 3 ≤ k) (hj : 1 ≤ j) :
    (3 : ℤ) ^ (k + 1) ∣ coeffVecY k j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hval := le_threeAdicVal_coeffVecY (by omega : 2 ≤ m) hj
  rw [floor_nine_mul_sub_nine] at hval
  have hle : (((m + 1 + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ threeAdicVal (coeffVecY (m + 1) j) :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) hval
  rw [coe_le_threeAdicVal_iff, Int.toNat_natCast] at hle
  exact hle

end HuffingMatrices

end Papers.arxiv_2607_11499
