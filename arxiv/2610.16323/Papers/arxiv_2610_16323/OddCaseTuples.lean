module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.Conjectures
public import Papers.arxiv_2610_16323.VWPair

/-!
# Odd-Arity Tuple Construction, Coprimality, and Factor Avoidance

This module formalizes the first half of Section 4.1 of Jeremy Tan, *A Lean
formalisation of the disproof of Ramaekers's conjecture* (`arXiv:2610.16323v1`): the odd-arity
$(n + 5)$-tuple family `Papers.arxiv_2610_16323.OddCase.tup` built from `primeChain`, `VWPair.of`,
and the degree-$5$ polynomial identity $(x - 1)^5 + 10(x^2 + 1)^2 - (x + 1)^5 = 8$, its a priori
bounds, pairwise coprimality for even `n`, and avoidance of forbidden divisors `F` disjoint from
`{0, 1, 2, 5, 10}`.

## Main declarations

* `Papers.arxiv_2610_16323.OddCase.U`, `Papers.arxiv_2610_16323.OddCase.VW`,
  `Papers.arxiv_2610_16323.OddCase.tup`, `Papers.arxiv_2610_16323.OddCase.sum_tup`,
  `Papers.arxiv_2610_16323.OddCase.Y`: the $(n + 5)$-tuple parameters and zero-sum family.
* `Papers.arxiv_2610_16323.OddCase.eleven_le_primeChain`,
  `Papers.arxiv_2610_16323.OddCase.eight_le_U`, `Papers.arxiv_2610_16323.OddCase.nine_le_v`,
  `Papers.arxiv_2610_16323.OddCase.seventeen_le_w`, `Papers.arxiv_2610_16323.OddCase.le_Y`:
  a priori lower bounds on the constant coordinates and evaluation modulus `Y n F ≥ 1530`.
* `Papers.arxiv_2610_16323.OddCase.pairwiseCoprime_tup`,
  `Papers.arxiv_2610_16323.OddCase.not_dvd_tup`: pairwise coprimality for even `n` and
  forbidden-factor avoidance along multiples of `Y n F`.

## Source correspondence

* Section 4.1 (`\label{oddcase}`, lines 416–466 of `main.tex`,
  `arXiv:2610.16323v1`):
  * Definitions of `U`, `VW`, `tup`, `Y`, and a priori bounds (lines 423–458):
    `Papers.arxiv_2610_16323.OddCase.U`, `Papers.arxiv_2610_16323.OddCase.VW`,
    `Papers.arxiv_2610_16323.OddCase.tup`, `Papers.arxiv_2610_16323.OddCase.sum_tup`,
    `Papers.arxiv_2610_16323.OddCase.Y`, `Papers.arxiv_2610_16323.OddCase.eleven_le_primeChain`,
    `Papers.arxiv_2610_16323.OddCase.eight_le_U`, `Papers.arxiv_2610_16323.OddCase.nine_le_v`,
    `Papers.arxiv_2610_16323.OddCase.seventeen_le_w`, `Papers.arxiv_2610_16323.OddCase.le_Y`.
  * Pairwise coprimality and forbidden factors (lines 460–466):
    `Papers.arxiv_2610_16323.OddCase.pairwiseCoprime_tup`,
    `Papers.arxiv_2610_16323.OddCase.not_dvd_tup`.

## Formalization Notes

None.
-/

public section

open DiophantineQuality UniqueFactorizationMonoid

namespace Papers.arxiv_2610_16323

namespace OddCase

/-! ### 1. Tuple Construction and A Priori Bounds -/

/-- The parameter $u = 8 + \sum_{i < n} p_i$ passed to `VWPair.of` in the odd-arity construction,
where $p_i$ is `primeChain (max 8 (F.sup id)) i`. -/
def U (n : ℕ) (F : Finset ℕ) : ℕ :=
  8 + ∑ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i

/-- Definitional expansion of `Papers.arxiv_2610_16323.OddCase.U`. -/
theorem U_def (n : ℕ) (F : Finset ℕ) :
    U n F = 8 + ∑ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i := by
  rfl

/-- The Chinese-remainder splitting pair `(v, w)` associated with `U n F` and
`max (U n F) (F.sup id)`. -/
def VW (n : ℕ) (F : Finset ℕ) : VWPair (U n F) (max (U n F) (F.sup id)) :=
  VWPair.of _ _

/-- Definitional expansion of `Papers.arxiv_2610_16323.OddCase.VW`. -/
theorem VW_def (n : ℕ) (F : Finset ℕ) :
    VW n F = VWPair.of (U n F) (max (U n F) (F.sup id)) := by
  rfl

/-- The $(n + 5)$-tuple family for the odd-arity construction, combining the first $n$ primes of
`primeChain (max 8 (F.sup id))`, `(VW n F).v`, `-(VW n F).w`, and the degree-$5$ polynomial triple
`((x - 1)^5, 10(x^2 + 1)^2, -(x + 1)^5)` summing to $8$. -/
def tup (n : ℕ) (F : Finset ℕ) (x : ℤ) (i : Fin (n + 5)) : ℤ :=
  i.addCases (fun j ↦ (primeChain (max 8 (F.sup id)) j.1 : ℤ)) fun
    | 0 => (VW n F).v
    | 1 => -((VW n F).w : ℤ)
    | 2 => (x - 1) ^ 5
    | 3 => 10 * (x ^ 2 + 1) ^ 2
    | 4 => -(x + 1) ^ 5

/-- Definitional expansion of `Papers.arxiv_2610_16323.OddCase.tup`. -/
theorem tup_def (n : ℕ) (F : Finset ℕ) (x : ℤ) (i : Fin (n + 5)) :
    tup n F x i =
      i.addCases (fun j ↦ (primeChain (max 8 (F.sup id)) j.1 : ℤ)) fun
        | 0 => (VW n F).v
        | 1 => -((VW n F).w : ℤ)
        | 2 => (x - 1) ^ 5
        | 3 => 10 * (x ^ 2 + 1) ^ 2
        | 4 => -(x + 1) ^ 5 := by
  rfl

@[simp]
theorem tup_castAdd (n : ℕ) (F : Finset ℕ) (x : ℤ) (j : Fin n) :
    tup n F x (Fin.castAdd 5 j) = (primeChain (max 8 (F.sup id)) j.1 : ℤ) := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_zero (n : ℕ) (F : Finset ℕ) (x : ℤ) :
    tup n F x (Fin.natAdd n 0) = (VW n F).v := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_one (n : ℕ) (F : Finset ℕ) (x : ℤ) :
    tup n F x (Fin.natAdd n 1) = -((VW n F).w : ℤ) := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_two (n : ℕ) (F : Finset ℕ) (x : ℤ) :
    tup n F x (Fin.natAdd n 2) = (x - 1) ^ 5 := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_three (n : ℕ) (F : Finset ℕ) (x : ℤ) :
    tup n F x (Fin.natAdd n 3) = 10 * (x ^ 2 + 1) ^ 2 := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_four (n : ℕ) (F : Finset ℕ) (x : ℤ) :
    tup n F x (Fin.natAdd n 4) = -(x + 1) ^ 5 := by
  simp [tup_def]

/-- For every `n`, `F`, and `x`, the coordinates of `tup n F x` sum to `0`. -/
@[simp]
theorem sum_tup (n : ℕ) (F : Finset ℕ) (x : ℤ) : ∑ i, tup n F x i = 0 := by
  rw [Fin.sum_univ_add]
  have h5 : ∑ r : Fin 5, tup n F x (Fin.natAdd n r) =
      ((VW n F).v : ℤ) - (VW n F).w + ((x - 1) ^ 5 + 10 * (x ^ 2 + 1) ^ 2 - (x + 1) ^ 5) := by
    simp only [Fin.sum_univ_five, tup_natAdd_zero, tup_natAdd_one, tup_natAdd_two,
      tup_natAdd_three, tup_natAdd_four]
    ring
  have hpoly : (x - 1) ^ 5 + 10 * (x ^ 2 + 1) ^ 2 - (x + 1) ^ 5 = 8 := by ring
  have hvw := (VW n F).sub_eq
  have hU_eq : (U n F : ℤ) = 8 + ∑ k ∈ Finset.range n, (primeChain (max 8 (F.sup id)) k : ℤ) := by
    rw [U_def]
    push_cast
    rfl
  simp only [tup_castAdd, h5, hpoly]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (primeChain (max 8 (F.sup id)) k : ℤ)) n]
  linarith

/-- The modulus $Y = 10 \cdot (\prod_{f \in F \setminus \{0\}} f) \cdot (\prod_{i < n} p_i) \cdot
v \cdot w$ of which evaluation points `x` in `tup n F x` are chosen as multiples. -/
def Y (n : ℕ) (F : Finset ℕ) : ℕ :=
  10 * (F.erase 0).prod id * (∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) *
    (VW n F).v * (VW n F).w

/-- Definitional expansion of `Papers.arxiv_2610_16323.OddCase.Y`. -/
theorem Y_def (n : ℕ) (F : Finset ℕ) :
    Y n F = 10 * (F.erase 0).prod id * (∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) *
      (VW n F).v * (VW n F).w := by
  rfl

/-- Every prime in `primeChain (max 8 (F.sup id))` is at least $11$. -/
theorem eleven_le_primeChain (F : Finset ℕ) (i : ℕ) :
    11 ≤ primeChain (max 8 (F.sup id)) i := by
  set p := primeChain (max 8 (F.sup id)) i
  have hp : p.Prime := prime_primeChain _ i
  have hgt : 8 < p := lt_of_le_of_lt (le_max_left 8 _) (lt_primeChain _ i)
  by_contra hlt
  have h910 : p = 9 ∨ p = 10 := by omega
  rcases h910 with hp9 | hp10
  · exact absurd (hp9 ▸ hp) (by decide)
  · exact absurd (hp10 ▸ hp) (by decide)

/-- A priori lower bound $8 \le U(n, F)$. -/
theorem eight_le_U (n : ℕ) (F : Finset ℕ) : 8 ≤ U n F := by
  rw [U_def]
  omega

/-- A priori lower bound $9 \le v$. -/
theorem nine_le_v (n : ℕ) (F : Finset ℕ) : 9 ≤ (VW n F).v := by
  have hU := eight_le_U n F
  have hm : U n F ≤ max (U n F) (F.sup id) := le_max_left _ _
  have hv := (VW n F).m_lt_v
  omega

/-- A priori lower bound $17 \le w$. -/
theorem seventeen_le_w (n : ℕ) (F : Finset ℕ) : 17 ≤ (VW n F).w := by
  have hU := eight_le_U n F
  have hv := nine_le_v n F
  have hw := (VW n F).eq_add
  omega

/-- A priori lower bound $1530 \le Y(n, F)$. -/
theorem le_Y (n : ℕ) (F : Finset ℕ) : 1530 ≤ Y n F := by
  rw [Y_def]
  have hF1 : 1 ≤ (F.erase 0).prod id :=
    Finset.one_le_prod fun f hf ↦ Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hf)
  have hP1 : 1 ≤ ∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i :=
    Finset.one_le_prod fun i _ ↦ primeChain_pos _ i
  have hv := nine_le_v n F
  have hw := seventeen_le_w n F
  have h10F : 10 ≤ 10 * (F.erase 0).prod id := by omega
  have h10FP : 10 ≤ 10 * (F.erase 0).prod id *
      (∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) := by nlinarith
  have h10FPv : 90 ≤ 10 * (F.erase 0).prod id *
      (∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) * (VW n F).v := by nlinarith
  nlinarith

/-! ### 2. Pairwise Coprimality and Forbidden-Factor Avoidance -/

private lemma even_U_of_even {n : ℕ} (hn : Even n) (F : Finset ℕ) : Even (U n F) := by
  rw [U_def]
  rcases hn with ⟨k, rfl⟩
  refine Even.add (by decide) ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : k + 1 + (k + 1) = (k + k) + 1 + 1 := by omega
    rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have ho1 : Odd (primeChain (max 8 (F.sup id)) (k + k)) :=
      odd_primeChain (le_trans (by decide : 2 ≤ 8) (le_max_left _ _)) _
    have ho2 : Odd (primeChain (max 8 (F.sup id)) (k + k + 1)) :=
      odd_primeChain (le_trans (by decide : 2 ≤ 8) (le_max_left _ _)) _
    exact ih.add (ho1.add_odd ho2)

private lemma nat_coprime_ten_of_odd_of_not_five_dvd {m : ℕ} (hodd : Odd m) (h5 : ¬5 ∣ m) :
    Nat.Coprime 10 m := by
  have h2m : Nat.Coprime 2 m := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨k, rfl⟩ := hodd
    omega
  have h5m : Nat.Coprime 5 m := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5
  simpa using h2m.mul_left h5m

private lemma isCoprime_ten_mul_sq_add_one_sq_of_dvd {z x : ℤ} (hzx : z ∣ x)
    (hz10 : IsCoprime z 10) : IsCoprime z (10 * (x ^ 2 + 1) ^ 2) := by
  have hzx2 : z ∣ x ^ 2 := by
    rw [sq]
    exact dvd_mul_of_dvd_left hzx x
  have hz_sq1 : IsCoprime z ((x ^ 2 + 1) ^ 2) :=
    (IsCoprime.add_one_right_of_dvd hzx2).pow_right
  exact hz10.mul_right hz_sq1

/-- When `n` is even and `Y n F` divides `x`, all entries of `tup n F x` are pairwise coprime. -/
theorem pairwiseCoprime_tup {n : ℕ} {F : Finset ℕ} {x : ℤ} (hn : Even n)
    (hdvd : (Y n F : ℤ) ∣ x) : PairwiseCoprime (tup n F x) := by
  have h10_Y : (10 : ℤ) ∣ (Y n F : ℤ) := by
    rw [Y_def]
    exact Int.natCast_dvd_natCast.mpr
      ⟨(F.erase 0).prod id * (∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) *
        (VW n F).v * (VW n F).w, by ring⟩
  have h10_x : (10 : ℤ) ∣ x := dvd_trans h10_Y hdvd
  have h2_x : (2 : ℤ) ∣ x := dvd_trans (by decide : (2 : ℤ) ∣ 10) h10_x
  have hp_x : ∀ j : Fin n, (primeChain (max 8 (F.sup id)) j.1 : ℤ) ∣ x := fun j ↦ by
    refine dvd_trans ?_ hdvd
    rw [Y_def, Int.natCast_dvd_natCast]
    have hmem : primeChain (max 8 (F.sup id)) j.1 ∣
        ∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr j.isLt)
    exact dvd_trans hmem ⟨10 * (F.erase 0).prod id * (VW n F).v * (VW n F).w, by ring⟩
  have hv_x : ((VW n F).v : ℤ) ∣ x := by
    refine dvd_trans ?_ hdvd
    rw [Y_def, Int.natCast_dvd_natCast]
    exact ⟨10 * (F.erase 0).prod id * (∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) *
      (VW n F).w, by ring⟩
  have hw_x : ((VW n F).w : ℤ) ∣ x := by
    refine dvd_trans ?_ hdvd
    rw [Y_def, Int.natCast_dvd_natCast]
    exact ⟨10 * (F.erase 0).prod id * (∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) *
      (VW n F).v, by ring⟩
  have hU8 : 8 ≤ U n F := eight_le_U n F
  have hU_pos : 0 < U n F := by omega
  have hU_le_m : U n F ≤ max (U n F) (F.sup id) := le_max_left _ _
  have h5_le_m : 5 ≤ max (U n F) (F.sup id) := le_trans (by omega : 5 ≤ U n F) hU_le_m
  have hv_odd : Odd (VW n F).v := (VW n F).v_odd_of_even (even_U_of_even hn F)
  have hw_odd : Odd (VW n F).w := (VW n F).w_odd
  have hv_10 : IsCoprime ((VW n F).v : ℤ) 10 :=
    (nat_coprime_ten_of_odd_of_not_five_dvd hv_odd
      ((VW n F).not_dvd_v (by decide) h5_le_m)).symm.isCoprime
  have hw_10 : IsCoprime (-((VW n F).w : ℤ)) 10 :=
    (nat_coprime_ten_of_odd_of_not_five_dvd hw_odd
      ((VW n F).not_dvd_w (by decide) h5_le_m)).symm.isCoprime.neg_left
  have hp_10 : ∀ j : Fin n, IsCoprime (primeChain (max 8 (F.sup id)) j.1 : ℤ) 10 := fun j ↦ by
    have hcop_nat : (primeChain (max 8 (F.sup id)) j.1).Coprime 10 := by
      rw [(prime_primeChain _ j.1).coprime_iff_not_dvd]
      have h11 := eleven_le_primeChain F j.1
      intro hd
      have hle : primeChain (max 8 (F.sup id)) j.1 ≤ 10 := Nat.le_of_dvd (by decide) hd
      omega
    exact hcop_nat.isCoprime
  have hp_vw : ∀ j : Fin n,
      IsCoprime (primeChain (max 8 (F.sup id)) j.1 : ℤ) ((VW n F).v : ℤ) ∧
        IsCoprime (primeChain (max 8 (F.sup id)) j.1 : ℤ) (-((VW n F).w : ℤ)) := fun j ↦ by
    set pj := primeChain (max 8 (F.sup id)) j.1
    have hpj_prime : pj.Prime := prime_primeChain _ j.1
    have hpj3 : 3 ≤ pj := le_trans (by decide) (eleven_le_primeChain F j.1)
    have hpj_le_U : pj ≤ U n F := by
      rw [U_def]
      have hle_sum : pj ≤ ∑ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
      omega
    have hpj_le_m : pj ≤ max (U n F) (F.sup id) := le_trans hpj_le_U hU_le_m
    have hcv : pj.Coprime (VW n F).v :=
      hpj_prime.coprime_iff_not_dvd.mpr ((VW n F).not_dvd_v hpj3 hpj_le_m)
    have hcw : pj.Coprime (VW n F).w :=
      hpj_prime.coprime_iff_not_dvd.mpr ((VW n F).not_dvd_w hpj3 hpj_le_m)
    exact ⟨hcv.isCoprime, hcw.isCoprime.neg_right⟩
  have hcop_2_xm1 : IsCoprime (2 : ℤ) (x - 1) := by
    obtain ⟨k, rfl⟩ := h2_x
    exact (Odd.isCoprime_two ⟨k - 1, by ring⟩).symm
  have hcop_2_xp1 : IsCoprime (2 : ℤ) (x + 1) := by
    obtain ⟨k, rfl⟩ := h2_x
    exact (Odd.isCoprime_two ⟨k, rfl⟩).symm
  have hcop_sq1_xm1 : IsCoprime (x ^ 2 + 1) (x - 1) := by
    have heq : x ^ 2 + 1 = 2 + (x - 1) * (x + 1) := by ring
    rw [heq]
    exact hcop_2_xm1.add_mul_left_left (x + 1)
  have hcop_sq1_xp1 : IsCoprime (x ^ 2 + 1) (x + 1) := by
    have heq : x ^ 2 + 1 = 2 + (x + 1) * (x - 1) := by ring
    rw [heq]
    exact hcop_2_xp1.add_mul_left_left (x - 1)
  have hcop_tail : ∀ r s : Fin 5, r < s →
      IsCoprime (tup n F x (Fin.natAdd n r)) (tup n F x (Fin.natAdd n s)) := by
    intro r s hrs
    obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
      fin_cases r <;> simp
    all_goals
      obtain rfl | rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
        fin_cases s <;> simp
    all_goals try exact absurd hrs (by decide)
    · rw [tup_natAdd_zero, tup_natAdd_one]
      exact (VW n F).isCoprime_int hU_pos hU_le_m
    · rw [tup_natAdd_zero, tup_natAdd_two]
      exact (IsCoprime.sub_one_right_of_dvd hv_x).pow_right
    · rw [tup_natAdd_zero, tup_natAdd_three]
      exact isCoprime_ten_mul_sq_add_one_sq_of_dvd hv_x hv_10
    · rw [tup_natAdd_zero, tup_natAdd_four]
      exact (IsCoprime.add_one_right_of_dvd hv_x).pow_right.neg_right
    · rw [tup_natAdd_one, tup_natAdd_two]
      exact (IsCoprime.sub_one_right_of_dvd hw_x).neg_left.pow_right
    · rw [tup_natAdd_one, tup_natAdd_three]
      exact isCoprime_ten_mul_sq_add_one_sq_of_dvd hw_x.neg_left hw_10
    · rw [tup_natAdd_one, tup_natAdd_four]
      exact (IsCoprime.add_one_right_of_dvd hw_x).neg_left.pow_right.neg_right
    · rw [tup_natAdd_two, tup_natAdd_three]
      exact ((IsCoprime.sub_one_left_of_dvd h10_x).pow_left).mul_right
        (hcop_sq1_xm1.symm.pow_left.pow_right)
    · rw [tup_natAdd_two, tup_natAdd_four]
      exact (IsCoprime.add_one_sub_one_of_two_dvd h2_x).symm.pow_left.pow_right.neg_right
    · rw [tup_natAdd_three, tup_natAdd_four]
      exact ((IsCoprime.add_one_right_of_dvd h10_x).mul_left
        hcop_sq1_xp1.pow_left).pow_right.neg_right
  have hlt : ∀ i j : Fin (n + 5), i < j → IsCoprime (tup n F x i) (tup n F x j) := by
    intro i j
    refine Fin.addCases (fun j₁ ↦ ?_) (fun r₁ ↦ ?_) i
    · refine Fin.addCases (fun j₂ ↦ ?_) (fun r₂ ↦ ?_) j
      · intro hlt_idx
        have hne : j₁.1 ≠ j₂.1 := by
          have hv : (Fin.castAdd 5 j₁).1 < (Fin.castAdd 5 j₂).1 := hlt_idx
          simp only [Fin.val_castAdd] at hv
          omega
        simpa using isCoprime_primeChain hne
      · intro _
        rw [tup_castAdd]
        obtain rfl | rfl | rfl | rfl | rfl : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 := by
          fin_cases r₂ <;> simp
        · rw [tup_natAdd_zero]
          exact (hp_vw j₁).1
        · rw [tup_natAdd_one]
          exact (hp_vw j₁).2
        · rw [tup_natAdd_two]
          exact (IsCoprime.sub_one_right_of_dvd (hp_x j₁)).pow_right
        · rw [tup_natAdd_three]
          exact isCoprime_ten_mul_sq_add_one_sq_of_dvd (hp_x j₁) (hp_10 j₁)
        · rw [tup_natAdd_four]
          exact (IsCoprime.add_one_right_of_dvd (hp_x j₁)).pow_right.neg_right
    · refine Fin.addCases (fun j₂ ↦ ?_) (fun r₂ ↦ ?_) j
      · intro hlt_idx
        have hv : (Fin.natAdd n r₁).1 < (Fin.castAdd 5 j₂).1 := hlt_idx
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      · intro hlt_idx
        have hrs : r₁ < r₂ := by
          have hv : (Fin.natAdd n r₁).1 < (Fin.natAdd n r₂).1 := hlt_idx
          simp only [Fin.val_natAdd] at hv
          exact Fin.lt_def.mpr (by omega)
        exact hcop_tail r₁ r₂ hrs
  rw [pairwiseCoprime_def]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

/-- When `F` is disjoint from `{0, 1, 2, 5, 10}` and `Y n F` divides `x`, no element of `F`
divides any coordinate of `tup n F x`. -/
theorem not_dvd_tup {n : ℕ} {F : Finset ℕ} {x : ℤ} (hF : Disjoint F {0, 1, 2, 5, 10})
    (hdvd : (Y n F : ℤ) ∣ x) {f : ℕ} (hf : f ∈ F) (i : Fin (n + 5)) :
    ¬(f : ℤ) ∣ tup n F x i := by
  have hf_not : f ∉ ({0, 1, 2, 5, 10} : Finset ℕ) := Finset.disjoint_left.mp hF hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf_not
  obtain ⟨hf0, hf1, hf2, hf5, hf10⟩ := hf_not
  have hf3 : 3 ≤ f := by omega
  have hf_sup : f ≤ F.sup id := Finset.le_sup (f := id) hf
  have hf_x : (f : ℤ) ∣ x := by
    refine dvd_trans ?_ hdvd
    rw [Y_def, Int.natCast_dvd_natCast]
    have hmem : f ∣ (F.erase 0).prod id :=
      Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hf0, hf⟩)
    exact dvd_trans hmem ⟨10 * (∏ j ∈ Finset.range n, primeChain (max 8 (F.sup id)) j) *
      (VW n F).v * (VW n F).w, by ring⟩
  have hf_not_unit : ¬IsUnit (f : ℤ) := by
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast]
    omega
  refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) i
  · rw [tup_castAdd, Int.natCast_dvd_natCast]
    intro hfp
    have hlt : f < primeChain (max 8 (F.sup id)) j.1 :=
      lt_of_le_of_lt (le_trans hf_sup (le_max_right 8 _)) (lt_primeChain _ j.1)
    rcases (prime_primeChain _ j.1).eq_one_or_self_of_dvd f hfp with rfl | rfl <;> omega
  · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
      fin_cases r <;> simp
    · rw [tup_natAdd_zero]
      exact (VW n F).not_dvd_int_v hf3 (le_trans hf_sup (le_max_right _ _))
    · rw [tup_natAdd_one]
      exact (VW n F).not_dvd_int_neg_w hf3 (le_trans hf_sup (le_max_right _ _))
    · rw [tup_natAdd_two]
      intro hd
      exact hf_not_unit (((IsCoprime.sub_one_right_of_dvd hf_x).pow_right).isUnit_of_dvd hd)
    · rw [tup_natAdd_three]
      intro hd
      have hfx2 : (f : ℤ) ∣ x ^ 2 := by
        rw [sq]
        exact dvd_mul_of_dvd_left hf_x x
      have hcop : IsCoprime (f : ℤ) ((x ^ 2 + 1) ^ 2) :=
        (IsCoprime.add_one_right_of_dvd hfx2).pow_right
      have hd10 : (f : ℤ) ∣ 10 := hcop.dvd_of_dvd_mul_left (mul_comm (10 : ℤ) _ ▸ hd)
      have hfn10 : f ∣ 10 := Int.natCast_dvd_natCast.mp hd10
      have hle10 : f ≤ 10 := Nat.le_of_dvd (by decide) hfn10
      have h346789 : f = 3 ∨ f = 4 ∨ f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9 := by omega
      rcases h346789 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hfn10 (by decide)
    · rw [tup_natAdd_four]
      intro hd
      exact hf_not_unit
        (((IsCoprime.add_one_right_of_dvd hf_x).pow_right.neg_right).isUnit_of_dvd hd)

end OddCase

end Papers.arxiv_2610_16323
