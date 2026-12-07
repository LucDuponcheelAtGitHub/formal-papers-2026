module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miroslav Jerković, "Character recurrences and level one formulas for B₂⁽¹⁾", arXiv:2610.08251
(v1), https://arxiv.org/abs/2610.08251. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Finite $q$-Pochhammer Symbols and Base-$q^2$ Gaussian Binomial Identities in $\mathbb{Z}[[q]]$

Formalizes the $q$-series infrastructure in `PowerSeries ℤ` ($\mathbb{Z}[[q]]$) needed for the
explicit level-one character formulas for $B_2^{(1)}$ in
`Character_recurrences_and_level_one_formulas_for_B2.tex`
(`arXiv:2610.08251v1`, Section 5): the finite $q$-Pochhammer symbol $(q)_n$ and its inverse
$1/(q)_n$, Euler's finite $q$-identity, the Gaussian binomial coefficient $\binom{r}{s}_{q^2}$ for
integers $r, s \in \mathbb{Z}$, its product characterization, and the three Gaussian binomial
recurrence identities.

## Main declarations

- `Papers.arxiv_2610_08251.qPochhammerX`, `Papers.arxiv_2610_08251.qPochhammerXInv`: $(q)_n =
  \prod_{j=1}^n (1-q^j)$ and its multiplicative inverse $1/(q)_n$ in `PowerSeries ℤ`.
- `Papers.arxiv_2610_08251.euler_sum_qPochhammerXInv`: Euler's finite $q$-identity $\sum_{m=0}^n
  q^m / (q)_m = 1 / (q)_n$.
- `Papers.arxiv_2610_08251.q2Binom`, `Papers.arxiv_2610_08251.q2Binom_mul_prod_one_sub`: the
  Gaussian binomial coefficient $\binom{r}{s}_{q^2}$ and its product characterization for $0 \le s
  \le r$.
- `Papers.arxiv_2610_08251.oneAddXPowInv`: the multiplicative inverse $(1 + q^m)^{-1}$ in
  `PowerSeries ℤ` for $m > 0$.
- `Papers.arxiv_2610_08251.q2Binom_rel1_cleared`,
  `Papers.arxiv_2610_08251.q2Binom_rel2_cleared`,
  `Papers.arxiv_2610_08251.q2Binom_rel3_cleared`, `Papers.arxiv_2610_08251.q2Binom_rel1`,
  `Papers.arxiv_2610_08251.q2Binom_rel2`, `Papers.arxiv_2610_08251.q2Binom_rel3`: cleared and
  ratio forms of the three Gaussian binomial recurrence identities.

## Source correspondence

- `Character_recurrences_and_level_one_formulas_for_B2.tex`
  (`arXiv:2610.08251v1`, Section 5):
  - Finite $q$-Pochhammer symbols $(q)_m$: `qPochhammerX`, `qPochhammerX_eq_prod_Icc`,
    `qPochhammerXInv`.
  - Base-$q^2$ Gaussian binomial coefficients $\binom{r}{s}_{q^2}$: `q2Binom`,
    `q2Binom_of_neg`, `q2Binom_of_gt`, `q2Binom_mul_prod_one_sub`.
  - Euler's finite $q$-identity: `euler_sum_qPochhammerXInv`.
  - Equation (5.11): `q2Binom_rel1_cleared`, `q2Binom_rel1`, `q2Binom_rel1_inv`.
  - Equation (5.12): `q2Binom_rel2_cleared`, `q2Binom_rel2`, `q2Binom_rel2_inv`.
  - Equation (5.13): `q2Binom_rel3_cleared`, `q2Binom_rel3`, `q2Binom_rel3_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08251

section QPochhammerX

/-- The finite $q$-Pochhammer symbol $(q)_n = \prod_{j = 1}^n (1 - q^j)$ in `PowerSeries ℤ`. -/
@[expose] noncomputable def qPochhammerX (n : ℕ) : PowerSeries ℤ :=
  QAnalogue.qPochhammer (PowerSeries.X : PowerSeries ℤ) PowerSeries.X n

/-- Explicit unfolding of `qPochhammerX` in terms of `QAnalogue.qPochhammer`. -/
lemma qPochhammerX_def (n : ℕ) :
    qPochhammerX n = QAnalogue.qPochhammer (PowerSeries.X : PowerSeries ℤ) PowerSeries.X n :=
  rfl

/-- Base case $(q)_0 = 1$ in `PowerSeries ℤ`. -/
@[simp, grind =] lemma qPochhammerX_zero : qPochhammerX 0 = 1 :=
  QAnalogue.qPochhammer_zero _ _

/-- Step recurrence $(q)_{n + 1} = (q)_n (1 - q^{n + 1})$ in `PowerSeries ℤ`. -/
@[grind =] lemma qPochhammerX_succ (n : ℕ) :
    qPochhammerX (n + 1) = qPochhammerX n * (1 - PowerSeries.X ^ (n + 1)) := by
  rw [qPochhammerX_def, QAnalogue.qPochhammer_succ_right, ← pow_succ', ← qPochhammerX_def]

/-- Product representation $(q)_n = \prod_{j = 1}^n (1 - q^j)$ over `Finset.Icc 1 n`. -/
lemma qPochhammerX_eq_prod_Icc (n : ℕ) :
    qPochhammerX n = ∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.X ^ j) :=
  QAnalogue.qPochhammer_self_eq_prod_Icc _ n

/-- Constant coefficient of $(q)_n$ in `PowerSeries ℤ` is $1$. -/
@[simp, grind =] lemma constantCoeff_qPochhammerX (n : ℕ) :
    PowerSeries.constantCoeff (qPochhammerX n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammerX_succ, map_mul, ih, map_sub, map_one, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero n), sub_zero, mul_one]

/-- Every finite $q$-Pochhammer product $(q)_n$ is a unit in `PowerSeries ℤ`. -/
lemma isUnit_qPochhammerX (n : ℕ) : IsUnit (qPochhammerX n) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qPochhammerX]; exact isUnit_one)

/-- Every finite $q$-Pochhammer product $(q)_n$ is a regular element of `PowerSeries ℤ`. -/
lemma isRegular_qPochhammerX (n : ℕ) : IsRegular (qPochhammerX n) :=
  (isUnit_qPochhammerX n).isRegular

/-- The multiplicative inverse $1 / (q)_n$ of the finite $q$-Pochhammer product $(q)_n$ in
`PowerSeries ℤ`. -/
@[expose] noncomputable def qPochhammerXInv (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (qPochhammerX n) 1

/-- Explicit unfolding of `qPochhammerXInv` in terms of `PowerSeries.invOfUnit`. -/
lemma qPochhammerXInv_def (n : ℕ) :
    qPochhammerXInv n = PowerSeries.invOfUnit (qPochhammerX n) 1 :=
  rfl

/-- Right inverse identity $(q)_n \cdot (1 / (q)_n) = 1$ in `PowerSeries ℤ`. -/
@[simp] lemma qPochhammerX_mul_qPochhammerXInv (n : ℕ) :
    qPochhammerX n * qPochhammerXInv n = 1 :=
  PowerSeries.mul_invOfUnit (qPochhammerX n) 1 (constantCoeff_qPochhammerX n)

/-- Left inverse identity $(1 / (q)_n) \cdot (q)_n = 1$ in `PowerSeries ℤ`. -/
@[simp] lemma qPochhammerXInv_mul_qPochhammerX (n : ℕ) :
    qPochhammerXInv n * qPochhammerX n = 1 :=
  PowerSeries.invOfUnit_mul (qPochhammerX n) 1 (constantCoeff_qPochhammerX n)

/-- Base case $1 / (q)_0 = 1$ in `PowerSeries ℤ`. -/
@[simp] lemma qPochhammerXInv_zero : qPochhammerXInv 0 = 1 := by
  simpa using qPochhammerXInv_mul_qPochhammerX 0

/-- Recurrence $(1 / (q)_{n + 1}) (1 - q^{n + 1}) = 1 / (q)_n$ in `PowerSeries ℤ`. -/
@[simp] lemma qPochhammerXInv_succ (n : ℕ) :
    qPochhammerXInv (n + 1) * (1 - PowerSeries.X ^ (n + 1)) = qPochhammerXInv n := by
  calc
    qPochhammerXInv (n + 1) * (1 - PowerSeries.X ^ (n + 1))
      = qPochhammerXInv (n + 1) * (1 - PowerSeries.X ^ (n + 1)) *
          (qPochhammerX n * qPochhammerXInv n) := by
        rw [qPochhammerX_mul_qPochhammerXInv, mul_one]
    _ = (qPochhammerXInv (n + 1) * qPochhammerX (n + 1)) * qPochhammerXInv n := by
        rw [qPochhammerX_succ]
        ring
    _ = qPochhammerXInv n := by rw [qPochhammerXInv_mul_qPochhammerX, one_mul]

/-- Commuted recurrence $(1 - q^{n + 1}) (1 / (q)_{n + 1}) = 1 / (q)_n$ in `PowerSeries ℤ`. -/
@[simp] lemma one_sub_X_pow_mul_qPochhammerXInv_succ (n : ℕ) :
    (1 - PowerSeries.X ^ (n + 1)) * qPochhammerXInv (n + 1) = qPochhammerXInv n := by
  rw [mul_comm, qPochhammerXInv_succ]

/-- Cancellation identity $(1 / (q)_n) (q)_{n + 1} = 1 - q^{n + 1}$ in `PowerSeries ℤ`. -/
@[simp] lemma qPochhammerXInv_mul_qPochhammerX_succ (n : ℕ) :
    qPochhammerXInv n * qPochhammerX (n + 1) = 1 - PowerSeries.X ^ (n + 1) := by
  rw [qPochhammerX_succ, ← mul_assoc, qPochhammerXInv_mul_qPochhammerX, one_mul]

/-- Cancellation identity $(q)_{n + 1} (1 / (q)_n) = 1 - q^{n + 1}$ in `PowerSeries ℤ`. -/
@[simp] lemma qPochhammerX_succ_mul_qPochhammerXInv (n : ℕ) :
    qPochhammerX (n + 1) * qPochhammerXInv n = 1 - PowerSeries.X ^ (n + 1) := by
  rw [mul_comm, qPochhammerXInv_mul_qPochhammerX_succ]

/-- Constant coefficient of $1 / (q)_n$ in `PowerSeries ℤ` is $1$. -/
@[simp, grind =] lemma constantCoeff_qPochhammerXInv (n : ℕ) :
    PowerSeries.constantCoeff (qPochhammerXInv n) = 1 := by
  simp [qPochhammerXInv_def]

/-- Every inverse $q$-Pochhammer product $1 / (q)_n$ is a unit in `PowerSeries ℤ`. -/
lemma isUnit_qPochhammerXInv (n : ℕ) : IsUnit (qPochhammerXInv n) :=
  ⟨⟨qPochhammerXInv n, qPochhammerX n, qPochhammerXInv_mul_qPochhammerX n,
    qPochhammerX_mul_qPochhammerXInv n⟩, rfl⟩

/-- Euler's finite $q$-identity $\sum_{m = 0}^n \frac{q^m}{(q)_m} = \frac{1}{(q)_n}$ in
`PowerSeries ℤ`. -/
theorem euler_sum_qPochhammerXInv (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), PowerSeries.X ^ m * qPochhammerXInv m = qPochhammerXInv n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← qPochhammerXInv_succ n]
    ring

end QPochhammerX

section Q2Binom

/-- The Gaussian binomial coefficient $\binom{r}{s}_{q^2}$ in `PowerSeries ℤ`, defined as
`QAnalogue.qBinom (PowerSeries.X ^ 2) r.toNat s.toNat` for $0 \le s \le r$ and $0$ otherwise. -/
@[expose] noncomputable def q2Binom (r s : ℤ) : PowerSeries ℤ :=
  if 0 ≤ s ∧ s ≤ r then
    QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) r.toNat s.toNat
  else 0

/-- Explicit unfolding of `q2Binom`. -/
lemma q2Binom_def (r s : ℤ) :
    q2Binom r s =
      if 0 ≤ s ∧ s ≤ r then
        QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) r.toNat s.toNat
      else 0 :=
  rfl

/-- Vanishing of $\binom{r}{s}_{q^2}$ when $s < 0$. -/
@[simp] lemma q2Binom_of_neg (r : ℤ) {s : ℤ} (hs : s < 0) : q2Binom r s = 0 := by
  rw [q2Binom_def, ite_eq_right (by omega)]

/-- Vanishing of $\binom{r}{s}_{q^2}$ when $r < s$. -/
@[simp] lemma q2Binom_of_gt {r s : ℤ} (h : r < s) : q2Binom r s = 0 := by
  rw [q2Binom_def, ite_eq_right (by omega)]

/-- On natural numbers $r, s \in \mathbb{N}$, `q2Binom r s` agrees with
`QAnalogue.qBinom (PowerSeries.X ^ 2) r s`. -/
lemma q2Binom_natCast (r s : ℕ) :
    q2Binom (r : ℤ) (s : ℤ) = QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) r s := by
  by_cases h : s ≤ r
  · rw [q2Binom_def, ite_eq_left ⟨Int.natCast_nonneg s, Int.ofNat_le.mpr h⟩,
      Int.toNat_natCast, Int.toNat_natCast]
  · have hlt : r < s := Nat.lt_of_not_le h
    rw [q2Binom_of_gt (Int.ofNat_lt.mpr hlt), QAnalogue.qBinom_eq_zero_of_lt _ hlt]

/-- Right-zero boundary value $\binom{r}{0}_{q^2} = 1$ for $0 \le r$. -/
@[simp] lemma q2Binom_zero_right {r : ℤ} (hr : 0 ≤ r) : q2Binom r 0 = 1 := by
  rw [q2Binom_def, ite_eq_left ⟨le_rfl, hr⟩, Int.toNat_zero, QAnalogue.qBinom_zero_right]

/-- Diagonal evaluation $\binom{r}{r}_{q^2} = 1$ for $0 \le r$. -/
@[simp] lemma q2Binom_self {r : ℤ} (hr : 0 ≤ r) : q2Binom r r = 1 := by
  rw [q2Binom_def, ite_eq_left ⟨hr, le_rfl⟩, QAnalogue.qBinom_self]

private lemma constantCoeff_qBinom_X_sq (n k : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) n k) =
      if k ≤ n then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, map_add, map_mul, map_pow, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by decide : 2 ≠ 0),
        zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add, ih k]
      simp

/-- Constant coefficient of $\binom{r}{s}_{q^2}$ is $1$ for $0 \le s \le r$. -/
@[simp] lemma constantCoeff_q2Binom {r s : ℤ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    PowerSeries.constantCoeff (q2Binom r s) = 1 := by
  rw [q2Binom_def, ite_eq_left ⟨hs, hsr⟩, constantCoeff_qBinom_X_sq]
  have hle : s.toNat ≤ r.toNat := by omega
  rw [ite_eq_left hle]

/-- Complete characterization of the constant coefficient of `q2Binom r s` for all integers
$r, s \in \mathbb{Z}$. -/
lemma constantCoeff_q2Binom_eq_ite (r s : ℤ) :
    PowerSeries.constantCoeff (q2Binom r s) = if 0 ≤ s ∧ s ≤ r then 1 else 0 := by
  by_cases h : 0 ≤ s ∧ s ≤ r
  · rw [ite_eq_left h, constantCoeff_q2Binom h.1 h.2]
  · rw [ite_eq_right h, q2Binom_def, ite_eq_right h, map_zero]

/-- For $0 \le s \le r$, $\binom{r}{s}_{q^2}$ is a unit in `PowerSeries ℤ`. -/
lemma isUnit_q2Binom {r s : ℤ} (hs : 0 ≤ s) (hsr : s ≤ r) : IsUnit (q2Binom r s) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_q2Binom hs hsr]; exact isUnit_one)

private lemma qBinom_succ_mul_one_sub (q : PowerSeries ℤ) (d k : ℕ) :
    QAnalogue.qBinom q (d + 1) (k + 1) * (1 - q ^ (k + 1)) =
      (1 - q ^ (d + 1)) * QAnalogue.qBinom q d k := by
  rw [← QAnalogue.one_sub_mul_qInt q (k + 1), ← QAnalogue.one_sub_mul_qInt q (d + 1)]
  calc
    QAnalogue.qBinom q (d + 1) (k + 1) * ((1 - q) * QAnalogue.qInt q (k + 1))
      = (1 - q) * (QAnalogue.qBinom q (d + 1) (k + 1) * QAnalogue.qInt q (k + 1)) := by ring
    _ = (1 - q) * (QAnalogue.qInt q (d + 1) * QAnalogue.qBinom q d k) := by
        rw [QAnalogue.qBinom_succ_mul_qInt]
    _ = (1 - q) * QAnalogue.qInt q (d + 1) * QAnalogue.qBinom q d k := by ring

private lemma qBinom_mul_one_sub_sub (q : PowerSeries ℤ) (d k : ℕ) :
    QAnalogue.qBinom q (d + 1) k * (1 - q ^ (d + 1 - k)) =
      (1 - q ^ (d + 1)) * QAnalogue.qBinom q d k := by
  rw [← QAnalogue.one_sub_mul_qInt q (d + 1 - k), ← QAnalogue.one_sub_mul_qInt q (d + 1)]
  calc
    QAnalogue.qBinom q (d + 1) k * ((1 - q) * QAnalogue.qInt q (d + 1 - k))
      = (1 - q) * (QAnalogue.qBinom q (d + 1) k * QAnalogue.qInt q (d + 1 - k)) := by ring
    _ = (1 - q) * (QAnalogue.qInt q (d + 1) * QAnalogue.qBinom q d k) := by
        rw [QAnalogue.qBinom_mul_qInt_sub]
    _ = (1 - q) * QAnalogue.qInt q (d + 1) * QAnalogue.qBinom q d k := by ring

/-- Product characterization of the base-$q^2$ Gaussian binomial coefficient: for $s \le r$,
$\binom{r}{s}_{q^2} \prod_{j=1}^s (1 - q^{2j}) = \prod_{j=1}^s (1 - q^{2(r - s + j)})$. -/
theorem q2Binom_mul_prod_one_sub (r s : ℕ) (hs : s ≤ r) :
    q2Binom r s * ∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.X ^ (2 * j)) =
      ∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.X ^ (2 * (r - s + j))) := by
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
    have hsd : s ≤ d := Nat.succ_le_succ_iff.mp hs
    have hsub1 : ∀ j, d + 1 - (s + 1) + j = d - s + j := fun j ↦ by omega
    have hsub2 : d + 1 - (s + 1) + (s + 1) = d + 1 := by omega
    calc
      q2Binom (d + 1 : ℕ) (s + 1 : ℕ) * ∏ j ∈ Finset.Icc 1 (s + 1), (1 - PowerSeries.X ^ (2 * j))
        = (q2Binom (d + 1 : ℕ) (s + 1 : ℕ) * (1 - PowerSeries.X ^ (2 * (s + 1)))) *
            ∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.X ^ (2 * j)) := by
          rw [Finset.prod_Icc_succ_top (Nat.succ_pos s)]
          ring
      _ = (QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (d + 1) (s + 1) *
            (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (s + 1))) *
            ∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.X ^ (2 * j)) := by
          rw [q2Binom_natCast, pow_mul]
      _ = (1 - PowerSeries.X ^ (2 * (d + 1))) *
            (q2Binom d s * ∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.X ^ (2 * j))) := by
          rw [qBinom_succ_mul_one_sub, ← pow_mul, ← q2Binom_natCast]
          ring
      _ = (1 - PowerSeries.X ^ (2 * (d + 1))) *
            ∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.X ^ (2 * (d - s + j))) := by
          rw [ih d hsd]
      _ = (∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.X ^ (2 * (d + 1 - (s + 1) + j)))) *
            (1 - PowerSeries.X ^ (2 * (d + 1 - (s + 1) + (s + 1)))) := by
          rw [hsub2, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hsub1]
      _ = ∏ j ∈ Finset.Icc 1 (s + 1), (1 - PowerSeries.X ^ (2 * (d + 1 - (s + 1) + j))) := by
          rw [← Finset.prod_Icc_succ_top (Nat.succ_pos s)]

end Q2Binom

section GaussianBinomialRelations

private lemma constantCoeff_one_add_X_pow {m : ℕ} (hm : 0 < m) :
    PowerSeries.constantCoeff (1 + PowerSeries.X ^ m : PowerSeries ℤ) = 1 := by
  rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hm.ne', add_zero]

/-- Multiplicative inverse $(1 + q^m)^{-1}$ in `PowerSeries ℤ` for $m > 0$. -/
@[expose] noncomputable def oneAddXPowInv (m : ℕ) (hm : 0 < m) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (1 + PowerSeries.X ^ m)
    ⟨PowerSeries.constantCoeff (1 + PowerSeries.X ^ m : PowerSeries ℤ), 1,
      by rw [constantCoeff_one_add_X_pow hm, mul_one],
      by rw [constantCoeff_one_add_X_pow hm, one_mul]⟩

/-- Explicit unfolding of `oneAddXPowInv`. -/
lemma oneAddXPowInv_def (m : ℕ) (hm : 0 < m) :
    oneAddXPowInv m hm = PowerSeries.invOfUnit (1 + PowerSeries.X ^ m) 1 := by
  have hu : (⟨PowerSeries.constantCoeff (1 + PowerSeries.X ^ m : PowerSeries ℤ), 1,
      by rw [constantCoeff_one_add_X_pow hm, mul_one],
      by rw [constantCoeff_one_add_X_pow hm, one_mul]⟩ : ℤˣ) = 1 :=
    Units.ext (constantCoeff_one_add_X_pow hm)
  simp only [oneAddXPowInv, hu]

/-- Right inverse identity $(1 + q^m) (1 + q^m)^{-1} = 1$ in `PowerSeries ℤ` for $m > 0$. -/
@[simp] lemma one_add_X_pow_mul_oneAddXPowInv (m : ℕ) (hm : 0 < m) :
    (1 + PowerSeries.X ^ m) * oneAddXPowInv m hm = 1 := by
  rw [oneAddXPowInv_def, PowerSeries.mul_invOfUnit _ 1 (constantCoeff_one_add_X_pow hm)]

/-- Left inverse identity $(1 + q^m)^{-1} (1 + q^m) = 1$ in `PowerSeries ℤ` for $m > 0$. -/
@[simp] lemma oneAddXPowInv_mul_one_add_X_pow (m : ℕ) (hm : 0 < m) :
    oneAddXPowInv m hm * (1 + PowerSeries.X ^ m) = 1 := by
  rw [oneAddXPowInv_def, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_one_add_X_pow hm)]

/-- Constant coefficient of $(1 + q^m)^{-1}$ is $1$ for $m > 0$. -/
@[simp] lemma constantCoeff_oneAddXPowInv (m : ℕ) (hm : 0 < m) :
    PowerSeries.constantCoeff (oneAddXPowInv m hm) = 1 := by
  simp [oneAddXPowInv_def]

private lemma one_add_mul_one_sub_X_pow (m : ℕ) :
    (1 + PowerSeries.X ^ m : PowerSeries ℤ) * (1 - PowerSeries.X ^ m) =
      1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ m := by
  rw [← pow_mul, mul_comm 2 m, pow_mul]
  ring

/-- Cleared form of the first Gaussian binomial recurrence: for $n_1 > 0$,
$(1 + q^{n_1 + n_3}) \frac{(q)_{n_1 + n_3}}{(q)_{n_1 + n_3 - 1}}
\binom{n_1 + n_3 - 1}{n_1 - 1}_{q^2} = (1 - q^{2 n_1}) \binom{n_1 + n_3}{n_1}_{q^2}$. -/
theorem q2Binom_rel1_cleared {n₁ n₃ : ℕ} (h₁ : 0 < n₁) :
    (1 + PowerSeries.X ^ (n₁ + n₃)) *
        (qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
          q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ - 1 : ℕ)) =
      (1 - PowerSeries.X ^ (2 * n₁)) * q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 1 := ⟨n₁ - 1, by omega⟩
  have hsum : k + 1 + n₃ = k + n₃ + 1 := by omega
  have hsub1 : k + n₃ + 1 - 1 = k + n₃ := by omega
  have hsubk : k + 1 - 1 = k := by omega
  rw [hsum, hsub1, hsubk, q2Binom_natCast, q2Binom_natCast]
  calc
    (1 + PowerSeries.X ^ (k + n₃ + 1)) *
        (qPochhammerX (k + n₃ + 1) * qPochhammerXInv (k + n₃) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k + n₃) k)
      = ((1 + PowerSeries.X ^ (k + n₃ + 1)) *
          (qPochhammerX (k + n₃ + 1) * qPochhammerXInv (k + n₃))) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k + n₃) k := by ring
    _ = (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k + n₃ + 1)) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k + n₃) k := by
        rw [qPochhammerX_succ_mul_qPochhammerXInv, one_add_mul_one_sub_X_pow]
    _ = QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k + n₃ + 1) (k + 1) *
          (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k + 1)) := by
        rw [← qBinom_succ_mul_one_sub]
    _ = (1 - PowerSeries.X ^ (2 * (k + 1))) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k + n₃ + 1) (k + 1) := by
        rw [← pow_mul]
        ring

/-- Cleared form of the second Gaussian binomial recurrence: for $n_3 > 0$,
$(1 + q^{n_1 + n_3}) \frac{(q)_{n_1 + n_3}}{(q)_{n_1 + n_3 - 1}} \binom{n_1 + n_3 - 1}{n_1}_{q^2}
= (1 - q^{2 n_3}) \binom{n_1 + n_3}{n_1}_{q^2}$. -/
theorem q2Binom_rel2_cleared {n₁ n₃ : ℕ} (h₃ : 0 < n₃) :
    (1 + PowerSeries.X ^ (n₁ + n₃)) *
        (qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
          q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ : ℕ)) =
      (1 - PowerSeries.X ^ (2 * n₃)) * q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n₃ = k + 1 := ⟨n₃ - 1, by omega⟩
  have hsum : n₁ + (k + 1) = n₁ + k + 1 := by omega
  have hsub1 : n₁ + k + 1 - 1 = n₁ + k := by omega
  have hdiff : n₁ + k + 1 - n₁ = k + 1 := by omega
  rw [hsum, hsub1, q2Binom_natCast, q2Binom_natCast]
  calc
    (1 + PowerSeries.X ^ (n₁ + k + 1)) *
        (qPochhammerX (n₁ + k + 1) * qPochhammerXInv (n₁ + k) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (n₁ + k) n₁)
      = ((1 + PowerSeries.X ^ (n₁ + k + 1)) *
          (qPochhammerX (n₁ + k + 1) * qPochhammerXInv (n₁ + k))) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (n₁ + k) n₁ := by ring
    _ = (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (n₁ + k + 1)) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (n₁ + k) n₁ := by
        rw [qPochhammerX_succ_mul_qPochhammerXInv, one_add_mul_one_sub_X_pow]
    _ = QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (n₁ + k + 1) n₁ *
          (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (n₁ + k + 1 - n₁)) := by
        rw [← qBinom_mul_one_sub_sub]
    _ = (1 - PowerSeries.X ^ (2 * (k + 1))) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (n₁ + k + 1) n₁ := by
        rw [hdiff, ← pow_mul]
        ring

/-- Cleared form of the third Gaussian binomial recurrence: for $n_1, n_3 > 0$,
$(1 + q^{n_1 + n_3}) (1 + q^{n_1 + n_3 - 1}) \frac{(q)_{n_1 + n_3}}{(q)_{n_1 + n_3 - 2}}
\binom{n_1 + n_3 - 2}{n_1 - 1}_{q^2} = (1 - q^{2 n_1})(1 - q^{2 n_3})
\binom{n_1 + n_3}{n_1}_{q^2}$. -/
theorem q2Binom_rel3_cleared {n₁ n₃ : ℕ} (h₁ : 0 < n₁) (h₃ : 0 < n₃) :
    (1 + PowerSeries.X ^ (n₁ + n₃)) *
        ((1 + PowerSeries.X ^ (n₁ + n₃ - 1)) * qPochhammerX (n₁ + n₃) *
          qPochhammerXInv (n₁ + n₃ - 2) * q2Binom (n₁ + n₃ - 2 : ℕ) (n₁ - 1 : ℕ)) =
      (1 - PowerSeries.X ^ (2 * n₁)) * (1 - PowerSeries.X ^ (2 * n₃)) *
        q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by
  obtain ⟨k₁, rfl⟩ : ∃ k₁, n₁ = k₁ + 1 := ⟨n₁ - 1, by omega⟩
  obtain ⟨k₃, rfl⟩ : ∃ k₃, n₃ = k₃ + 1 := ⟨n₃ - 1, by omega⟩
  have hsum : k₁ + 1 + (k₃ + 1) = k₁ + k₃ + 2 := by omega
  have hsub1 : k₁ + k₃ + 2 - 1 = k₁ + k₃ + 1 := by omega
  have hsub2 : k₁ + k₃ + 2 - 2 = k₁ + k₃ := by omega
  have hsubk1 : k₁ + 1 - 1 = k₁ := by omega
  have hdiff : k₁ + k₃ + 2 - (k₁ + 1) = k₃ + 1 := by omega
  rw [hsum, hsub1, hsub2, hsubk1, q2Binom_natCast, q2Binom_natCast]
  have hpoch : qPochhammerX (k₁ + k₃ + 2) * qPochhammerXInv (k₁ + k₃) =
      (1 - PowerSeries.X ^ (k₁ + k₃ + 1)) * (1 - PowerSeries.X ^ (k₁ + k₃ + 2)) := by
    calc
      qPochhammerX (k₁ + k₃ + 2) * qPochhammerXInv (k₁ + k₃)
        = (qPochhammerX (k₁ + k₃ + 1) * qPochhammerXInv (k₁ + k₃)) *
            (1 - PowerSeries.X ^ (k₁ + k₃ + 2)) := by
          rw [qPochhammerX_succ (k₁ + k₃ + 1)]
          ring
      _ = (1 - PowerSeries.X ^ (k₁ + k₃ + 1)) * (1 - PowerSeries.X ^ (k₁ + k₃ + 2)) := by
          rw [qPochhammerX_succ_mul_qPochhammerXInv]
  calc
    (1 + PowerSeries.X ^ (k₁ + k₃ + 2)) *
        ((1 + PowerSeries.X ^ (k₁ + k₃ + 1)) * qPochhammerX (k₁ + k₃ + 2) *
          qPochhammerXInv (k₁ + k₃) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k₁ + k₃) k₁)
      = ((1 + PowerSeries.X ^ (k₁ + k₃ + 1)) *
          (1 + PowerSeries.X ^ (k₁ + k₃ + 2)) *
          (qPochhammerX (k₁ + k₃ + 2) * qPochhammerXInv (k₁ + k₃))) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k₁ + k₃) k₁ := by ring
    _ = (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k₁ + k₃ + 2)) *
          ((1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k₁ + k₃ + 1)) *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k₁ + k₃) k₁) := by
        rw [hpoch, ← one_add_mul_one_sub_X_pow (k₁ + k₃ + 2),
          ← one_add_mul_one_sub_X_pow (k₁ + k₃ + 1)]
        ring
    _ = ((1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k₁ + k₃ + 2)) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k₁ + k₃ + 1) (k₁ + 1)) *
          (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k₁ + 1)) := by
        rw [← qBinom_succ_mul_one_sub]
        ring
    _ = (QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k₁ + k₃ + 2) (k₁ + 1) *
          (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k₁ + k₃ + 2 - (k₁ + 1)))) *
          (1 - (PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k₁ + 1)) := by
        rw [← qBinom_mul_one_sub_sub]
    _ = (1 - PowerSeries.X ^ (2 * (k₁ + 1))) * (1 - PowerSeries.X ^ (2 * (k₃ + 1))) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : PowerSeries ℤ) (k₁ + k₃ + 2) (k₁ + 1) := by
        rw [hdiff, ← pow_mul, ← pow_mul]
        ring

/-- First Gaussian binomial recurrence in `PowerSeries ℤ`: for $n_1 > 0$,
$\frac{(q)_{n_1 + n_3}}{(q)_{n_1 + n_3 - 1}} \binom{n_1 + n_3 - 1}{n_1 - 1}_{q^2}
= \frac{1 - q^{2 n_1}}{1 + q^{n_1 + n_3}} \binom{n_1 + n_3}{n_1}_{q^2}$. -/
theorem q2Binom_rel1 {n₁ n₃ : ℕ} (h₁ : 0 < n₁) :
    qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
        q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ - 1 : ℕ) =
      (1 - PowerSeries.X ^ (2 * n₁)) * oneAddXPowInv (n₁ + n₃) (Nat.add_pos_left h₁ n₃) *
        q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by
  have hm : 0 < n₁ + n₃ := Nat.add_pos_left h₁ n₃
  calc
    qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
        q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ - 1 : ℕ)
      = oneAddXPowInv (n₁ + n₃) hm *
          ((1 + PowerSeries.X ^ (n₁ + n₃)) *
            (qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
              q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ - 1 : ℕ))) := by
        rw [← mul_assoc, oneAddXPowInv_mul_one_add_X_pow, one_mul]
    _ = oneAddXPowInv (n₁ + n₃) hm *
          ((1 - PowerSeries.X ^ (2 * n₁)) * q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ)) := by
        rw [q2Binom_rel1_cleared h₁]
    _ = (1 - PowerSeries.X ^ (2 * n₁)) * oneAddXPowInv (n₁ + n₃) hm *
          q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by ring

/-- Second Gaussian binomial recurrence in `PowerSeries ℤ`: for $n_3 > 0$,
$\frac{(q)_{n_1 + n_3}}{(q)_{n_1 + n_3 - 1}} \binom{n_1 + n_3 - 1}{n_1}_{q^2}
= \frac{1 - q^{2 n_3}}{1 + q^{n_1 + n_3}} \binom{n_1 + n_3}{n_1}_{q^2}$. -/
theorem q2Binom_rel2 {n₁ n₃ : ℕ} (h₃ : 0 < n₃) :
    qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
        q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ : ℕ) =
      (1 - PowerSeries.X ^ (2 * n₃)) * oneAddXPowInv (n₁ + n₃) (Nat.add_pos_right n₁ h₃) *
        q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by
  have hm : 0 < n₁ + n₃ := Nat.add_pos_right n₁ h₃
  calc
    qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
        q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ : ℕ)
      = oneAddXPowInv (n₁ + n₃) hm *
          ((1 + PowerSeries.X ^ (n₁ + n₃)) *
            (qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
              q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ : ℕ))) := by
        rw [← mul_assoc, oneAddXPowInv_mul_one_add_X_pow, one_mul]
    _ = oneAddXPowInv (n₁ + n₃) hm *
          ((1 - PowerSeries.X ^ (2 * n₃)) * q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ)) := by
        rw [q2Binom_rel2_cleared h₃]
    _ = (1 - PowerSeries.X ^ (2 * n₃)) * oneAddXPowInv (n₁ + n₃) hm *
          q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by ring

/-- Third Gaussian binomial recurrence in `PowerSeries ℤ`: for $n_1, n_3 > 0$,
$(1 + q^{n_1 + n_3 - 1}) \frac{(q)_{n_1 + n_3}}{(q)_{n_1 + n_3 - 2}}
\binom{n_1 + n_3 - 2}{n_1 - 1}_{q^2}
= \frac{(1 - q^{2 n_1})(1 - q^{2 n_3})}{1 + q^{n_1 + n_3}} \binom{n_1 + n_3}{n_1}_{q^2}$. -/
theorem q2Binom_rel3 {n₁ n₃ : ℕ} (h₁ : 0 < n₁) (h₃ : 0 < n₃) :
    (1 + PowerSeries.X ^ (n₁ + n₃ - 1)) * qPochhammerX (n₁ + n₃) *
        qPochhammerXInv (n₁ + n₃ - 2) * q2Binom (n₁ + n₃ - 2 : ℕ) (n₁ - 1 : ℕ) =
      (1 - PowerSeries.X ^ (2 * n₁)) * (1 - PowerSeries.X ^ (2 * n₃)) *
        oneAddXPowInv (n₁ + n₃) (Nat.add_pos_left h₁ n₃) *
        q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by
  have hm : 0 < n₁ + n₃ := Nat.add_pos_left h₁ n₃
  calc
    (1 + PowerSeries.X ^ (n₁ + n₃ - 1)) * qPochhammerX (n₁ + n₃) *
        qPochhammerXInv (n₁ + n₃ - 2) * q2Binom (n₁ + n₃ - 2 : ℕ) (n₁ - 1 : ℕ)
      = oneAddXPowInv (n₁ + n₃) hm *
          ((1 + PowerSeries.X ^ (n₁ + n₃)) *
            ((1 + PowerSeries.X ^ (n₁ + n₃ - 1)) * qPochhammerX (n₁ + n₃) *
              qPochhammerXInv (n₁ + n₃ - 2) * q2Binom (n₁ + n₃ - 2 : ℕ) (n₁ - 1 : ℕ))) := by
        rw [← mul_assoc, oneAddXPowInv_mul_one_add_X_pow, one_mul]
    _ = oneAddXPowInv (n₁ + n₃) hm *
          ((1 - PowerSeries.X ^ (2 * n₁)) * (1 - PowerSeries.X ^ (2 * n₃)) *
            q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ)) := by
        rw [q2Binom_rel3_cleared h₁ h₃]
    _ = (1 - PowerSeries.X ^ (2 * n₁)) * (1 - PowerSeries.X ^ (2 * n₃)) *
          oneAddXPowInv (n₁ + n₃) hm * q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ) := by ring

/-- Quotient form of the first Gaussian binomial recurrence using the inverse of
$\binom{n_1 + n_3}{n_1}_{q^2}$ in `PowerSeries ℤ`. -/
theorem q2Binom_rel1_inv {n₁ n₃ : ℕ} (h₁ : 0 < n₁) :
    qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
        q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ - 1 : ℕ) *
        PowerSeries.invOfUnit (q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ)) 1 =
      (1 - PowerSeries.X ^ (2 * n₁)) * oneAddXPowInv (n₁ + n₃) (Nat.add_pos_left h₁ n₃) := by
  rw [q2Binom_rel1 h₁, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_q2Binom (by positivity) (by omega)), mul_one]

/-- Quotient form of the second Gaussian binomial recurrence using the inverse of
$\binom{n_1 + n_3}{n_1}_{q^2}$ in `PowerSeries ℤ`. -/
theorem q2Binom_rel2_inv {n₁ n₃ : ℕ} (h₃ : 0 < n₃) :
    qPochhammerX (n₁ + n₃) * qPochhammerXInv (n₁ + n₃ - 1) *
        q2Binom (n₁ + n₃ - 1 : ℕ) (n₁ : ℕ) *
        PowerSeries.invOfUnit (q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ)) 1 =
      (1 - PowerSeries.X ^ (2 * n₃)) * oneAddXPowInv (n₁ + n₃) (Nat.add_pos_right n₁ h₃) := by
  rw [q2Binom_rel2 h₃, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_q2Binom (by positivity) (by omega)), mul_one]

/-- Quotient form of the third Gaussian binomial recurrence using the inverse of
$\binom{n_1 + n_3}{n_1}_{q^2}$ in `PowerSeries ℤ`. -/
theorem q2Binom_rel3_inv {n₁ n₃ : ℕ} (h₁ : 0 < n₁) (h₃ : 0 < n₃) :
    (1 + PowerSeries.X ^ (n₁ + n₃ - 1)) * qPochhammerX (n₁ + n₃) *
        qPochhammerXInv (n₁ + n₃ - 2) * q2Binom (n₁ + n₃ - 2 : ℕ) (n₁ - 1 : ℕ) *
        PowerSeries.invOfUnit (q2Binom (n₁ + n₃ : ℕ) (n₁ : ℕ)) 1 =
      (1 - PowerSeries.X ^ (2 * n₁)) * (1 - PowerSeries.X ^ (2 * n₃)) *
        oneAddXPowInv (n₁ + n₃) (Nat.add_pos_left h₁ n₃) := by
  rw [q2Binom_rel3 h₁ h₃, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_q2Binom (by positivity) (by omega)), mul_one]

end GaussianBinomialRelations

end Papers.arxiv_2610_08251
