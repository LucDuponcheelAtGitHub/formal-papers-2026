module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindsay Dever, Eva G. Goedhart, Gregory S.
   Heilbrunn, Tony W. H. Wong, "Atoms in the Semigroup of Non-Negative Integer Matrices",
   arXiv:2606.14914, https://arxiv.org/abs/2606.14914. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14914.Basic

import Papers.arxiv_2606_14914.Preliminary
import Papers.arxiv_2606_14914.Bisymmetric
import Papers.arxiv_2606_14914.UpperBounds
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factor Search Algorithm and Classification of Small Bisymmetric Atoms

This module formalizes Section 7 (including Theorem 7.1, `Atoms_in_Matrix_Semigroups.tex:472-513`)
and Appendix A (Tables 1 and 2 for `1 ≤ x ≤ 42`, `Atoms_in_Matrix_Semigroups.tex:519-608`) from
*Atoms in the Semigroup of Non-Negative Integer Matrices* by Lindsay Dever, Eva G. Goedhart,
Gregory S. Heilbrunn, and Tony W. H. Wong (`arXiv:2606.14914`, under standard Lean axioms).

## Main declarations

- `hasBisymFactorization`, `hasBisymFactorizationHalf`, `bisymSearchList`: decidable factor
  search over partitions `x = ac + bd` with `a ∣ ac` and `b ∣ bd`, together with the half-split
  equivalence `hasBisymFactorizationHalf_eq`.
- `hasBisymFactorization_iff_not_irreducible`, `bisymSearchList_iff_not_irreducible`,
  `thm_algorithm`: exact equivalence between non-irreducibility of a non-unit matrix in
  `bisymStarSet` and detection by the factor-search algorithm.
- `bisymM2_swap_isAssociate`, `bisymM2_1_2_3_irreducible`, `bisymM2_6_irreducible`: associate
  symmetry and atomicity for `x ∈ {1, 2, 3, 6}`.
- `erratum_algorithm_min_zero_units`, `erratum_algorithm_pseudocode_sign`: formal witnesses for
  the missing `1 ≤ min x y` unit guard and the Section 7 pseudocode sign typo.
- `nonAtomsTable1`, `table1Factorizations`, `table1_factorizations`, `nonAtomsTable2`,
  `nonAtomsTable`, `appendix_classification_bisymStar`: complete sound and exhaustive
  verification of all bisymmetric non-atoms and atoms in `bisymStarSet` with `1 ≤ min x y ≤ 42`.

## Source correspondence

- Section 7 (Theorem 7.1, `Atoms_in_Matrix_Semigroups.tex:472-510`): `hasBisymFactorization`,
  `hasBisymFactorizationHalf`, `bisymSearchList`, `bisymM2_swap_isAssociate`,
  `bisymM2_1_2_3_irreducible`, `thm_algorithm`.
- Appendix A (Tables 1 and 2, `Atoms_in_Matrix_Semigroups.tex:519-608`): `nonAtomsTable1`,
  `table1_factorizations`, `nonAtomsTable2`, `nonAtomsTable`, `appendix_classification_bisymStar`.

## Formalization Notes

- Section 7 (Theorem 7.1 in `arXiv:2606.14914`) states that every matrix `X ∈ ℬ*` with
  `min(x, y) ≤ 4000` not appearing (up to associates) in the non-atom tables is an atom,
  omitting the guard `1 ≤ min(x, y)` (equivalently `¬IsUnit X`). The two units `1 = bisymM2 1 0`
  and `exchangeMatrix = bisymM2 0 1` lie in `ℬ*`, satisfy `min(x, y) = 0 ≤ 4000`, do not appear
  in the non-atom search or tables, and are units rather than atoms
  (`erratum_algorithm_min_zero_units`).
- Section 7 pseudocode (`arXiv:2606.14914`) writes `DEFINE y=a*d-b*c` instead of `y=a*d+b*c`.
  For `x = 4`, `(a : ℤ) * d - (b : ℤ) * c < 4` for every positive solution to `a * c + b * d = 4`,
  so the loop as written fails to detect `bisymM2 4 5 = bisymM2 1 2 * bisymM2 2 1`
  (`erratum_algorithm_pseudocode_sign`).
-/

public section

namespace Papers.arxiv_2606_14914

/-! ### Exact Decidable Factor-Search Algorithm -/

/-- Decidable factor-search predicate for a bisymmetric matrix `bisymMatrix x y`: returns `true`
iff there exist `ac ∈ {1, ..., x - 1}` and divisors `a ∣ ac`, `b ∣ (x - ac)` such that
`a * ((x - ac) / b) + b * (ac / a) = y`. -/
@[expose, nolint defsWithUnderscore]
def hasBisymFactorization (x y : ℕ) : Bool :=
  (List.range' 1 (x - 1)).any fun ac =>
    let bd := x - ac
    (List.range' 1 ac).any fun a =>
      if ac % a == 0 then
        let c := ac / a
        (List.range' 1 bd).any fun b =>
          if bd % b == 0 then
            let d := bd / b
            a * d + b * c == y
          else false
      else false

/-- Half-split optimization of `hasBisymFactorization`, restricting `ac` to `1 ≤ ac ≤ x / 2` by
symmetry between `(a, b, c, d)` and `(b, a, d, c)`. -/
@[expose, nolint defsWithUnderscore]
def hasBisymFactorizationHalf (x y : ℕ) : Bool :=
  (List.range' 1 (x / 2)).any fun ac =>
    let bd := x - ac
    (List.range' 1 ac).any fun a =>
      if ac % a == 0 then
        let c := ac / a
        (List.range' 1 bd).any fun b =>
          if bd % b == 0 then
            let d := bd / b
            a * d + b * c == y
          else false
      else false

/-- Explicit list of tuples `(y, a, b, c, d)` produced by the Section 7 search algorithm for fixed
`x`, recording non-unit bisymmetric factorizations `bisymM2 x y = bisymM2 a b * bisymM2 c d` with
`x < y` and `Nat.Coprime x y`. -/
@[expose, nolint defsWithUnderscore]
def bisymSearchList (x : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range' 1 (x - 1)).flatMap fun ac =>
    let bd := x - ac
    (List.range' 1 ac).flatMap fun a =>
      if ac % a == 0 then
        let c := ac / a
        (List.range' 1 bd).filterMap fun b =>
          if bd % b == 0 then
            let d := bd / b
            let y := a * d + b * c
            if x < y && Nat.gcd x y == 1 then some (y, a, b, c, d) else none
          else none
      else []

private theorem mem_range'_iff {a s n : ℕ} :
    a ∈ List.range' s n ↔ s ≤ a ∧ a < s + n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, hlt⟩
    exact ⟨a - s, by omega, by omega⟩

private theorem bisymStar_nonunit_pos {A : M2NatNz} (hA : A ∈ bisymStarSet) (hnu : ¬IsUnit A) :
    1 ≤ A.1 0 0 ∧ 1 ≤ A.1 0 1 := by
  rw [mem_bisymStarSet_iff, bisym_def] at hA
  rcases hA with ⟨⟨h00, h01⟩, hcop⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have ha0 : A.1 0 0 = 0 := by omega
    have hb1 : A.1 0 1 = 1 := by simpa [ha0] using hcop
    apply hnu
    rw [isUnit_m2NatNz_iff]
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha0, hb1, ← h00, ← h01]
  · by_contra hlt
    have hb0 : A.1 0 1 = 0 := by omega
    have ha1 : A.1 0 0 = 1 := by simpa [hb0] using hcop
    apply hnu
    rw [isUnit_m2NatNz_iff]
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha1, hb0, ← h00, ← h01]

private theorem bisymM2_mem_bisymStarSet_iff (x y : ℕ) (h : x ≠ y) :
    bisymM2 x y h ∈ bisymStarSet ↔ Nat.Coprime x y := by
  rw [mem_bisymStarSet_iff]
  constructor
  · intro hmem
    simpa using hmem.2
  · intro hcop
    exact ⟨bisym_bisymMatrix x y, by simpa using hcop⟩

/-- `hasBisymFactorization x y = true` holds iff there exist positive integers `a, b, c, d ≥ 1`
satisfying `a * c + b * d = x` and `a * d + b * c = y`. -/
theorem hasBisymFactorization_eq_true_iff (x y : ℕ) :
    hasBisymFactorization x y = true ↔
      ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ a * c + b * d = x ∧ a * d + b * c = y := by
  constructor
  · intro h
    simp only [hasBisymFactorization, List.any_eq_true, mem_range'_iff] at h
    rcases h with ⟨ac, ⟨hac1, hac_lt⟩, a, ⟨ha1, ha_lt⟩, ha_body⟩
    split_ifs at ha_body with hmod_a
    simp only [List.any_eq_true, mem_range'_iff] at ha_body
    rcases ha_body with ⟨b, ⟨hb1, hb_lt⟩, hb_body⟩
    split_ifs at hb_body with hmod_b
    have hmod_a' : ac % a = 0 := beq_iff_eq.mp hmod_a
    have hmod_b' : (x - ac) % b = 0 := beq_iff_eq.mp hmod_b
    have hy_eq : a * ((x - ac) / b) + b * (ac / a) = y := beq_iff_eq.mp hb_body
    have hac_eq : a * (ac / a) = ac := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_a')
    have hbd_eq : b * ((x - ac) / b) = x - ac :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_b')
    have hc1 : 1 ≤ ac / a := by
      rcases Nat.eq_zero_or_pos (ac / a) with hc0 | hc_pos
      · rw [hc0, mul_zero] at hac_eq
        omega
      · exact hc_pos
    have hd1 : 1 ≤ (x - ac) / b := by
      rcases Nat.eq_zero_or_pos ((x - ac) / b) with hd0 | hd_pos
      · rw [hd0, mul_zero] at hbd_eq
        omega
      · exact hd_pos
    refine ⟨a, b, ac / a, (x - ac) / b, ha1, hb1, hc1, hd1, ?_, hy_eq⟩
    rw [hac_eq, hbd_eq]
    omega
  · rintro ⟨a, b, c, d, ha1, hb1, hc1, hd1, hsum_x, hsum_y⟩
    have hac_pos : 1 ≤ a * c := Nat.mul_pos ha1 hc1
    have hbd_pos : 1 ≤ b * d := Nat.mul_pos hb1 hd1
    have hsub : x - a * c = b * d := by omega
    have hmod_a : ((a * c) % a == 0) = true := beq_iff_eq.mpr (Nat.mul_mod_right a c)
    have hmod_b : ((x - a * c) % b == 0) = true := by
      rw [hsub]
      exact beq_iff_eq.mpr (Nat.mul_mod_right b d)
    simp only [hasBisymFactorization, List.any_eq_true, mem_range'_iff]
    refine ⟨a * c, ⟨hac_pos, by omega⟩, a, ⟨ha1, by nlinarith⟩, ?_⟩
    simp only [hmod_a, ↓reduceIte, List.any_eq_true, mem_range'_iff]
    refine ⟨b, ⟨hb1, by rw [hsub]; nlinarith⟩, ?_⟩
    simp only [hmod_b, ↓reduceIte]
    have hc_eq : a * c / a = c := Nat.mul_div_cancel_left c ha1
    have hd_eq : (x - a * c) / b = d := by
      rw [hsub]
      exact Nat.mul_div_cancel_left d hb1
    rw [hc_eq, hd_eq]
    exact beq_iff_eq.mpr hsum_y

/-- The half-split search `hasBisymFactorizationHalf` agrees with `hasBisymFactorization` for all
natural numbers `x` and `y`. -/
theorem hasBisymFactorizationHalf_eq (x y : ℕ) :
    hasBisymFactorizationHalf x y = hasBisymFactorization x y := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [hasBisymFactorization_eq_true_iff]
    simp only [hasBisymFactorizationHalf, List.any_eq_true, mem_range'_iff] at h
    rcases h with ⟨ac, ⟨hac1, hac_lt⟩, a, ⟨ha1, ha_lt⟩, ha_body⟩
    split_ifs at ha_body with hmod_a
    simp only [List.any_eq_true, mem_range'_iff] at ha_body
    rcases ha_body with ⟨b, ⟨hb1, hb_lt⟩, hb_body⟩
    split_ifs at hb_body with hmod_b
    have hmod_a' : ac % a = 0 := beq_iff_eq.mp hmod_a
    have hmod_b' : (x - ac) % b = 0 := beq_iff_eq.mp hmod_b
    have hy_eq : a * ((x - ac) / b) + b * (ac / a) = y := beq_iff_eq.mp hb_body
    have hac_lt_x : ac < x := by omega
    have hac_eq : a * (ac / a) = ac := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_a')
    have hbd_eq : b * ((x - ac) / b) = x - ac :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_b')
    have hc1 : 1 ≤ ac / a := by
      rcases Nat.eq_zero_or_pos (ac / a) with hc0 | hc_pos
      · rw [hc0, mul_zero] at hac_eq
        omega
      · exact hc_pos
    have hd1 : 1 ≤ (x - ac) / b := by
      rcases Nat.eq_zero_or_pos ((x - ac) / b) with hd0 | hd_pos
      · rw [hd0, mul_zero] at hbd_eq
        omega
      · exact hd_pos
    refine ⟨a, b, ac / a, (x - ac) / b, ha1, hb1, hc1, hd1, ?_, hy_eq⟩
    rw [hac_eq, hbd_eq]
    omega
  · intro h
    rw [hasBisymFactorization_eq_true_iff] at h
    rcases h with ⟨a, b, c, d, ha1, hb1, hc1, hd1, hsum_x, hsum_y⟩
    have check_half :
        ∀ p q r s : ℕ, 1 ≤ p → 1 ≤ q → 1 ≤ r → 1 ≤ s →
          p * r + q * s = x → p * s + q * r = y → p * r ≤ x / 2 →
          hasBisymFactorizationHalf x y = true := by
      intro p q r s hp1 hq1 hr1 hs1 hpx hpy hhalf
      have hpr1 : 1 ≤ p * r := Nat.mul_pos hp1 hr1
      have hqs1 : 1 ≤ q * s := Nat.mul_pos hq1 hs1
      have hsub : x - p * r = q * s := by omega
      have hmod_p : ((p * r) % p == 0) = true := beq_iff_eq.mpr (Nat.mul_mod_right p r)
      have hmod_q : ((x - p * r) % q == 0) = true := by
        rw [hsub]
        exact beq_iff_eq.mpr (Nat.mul_mod_right q s)
      simp only [hasBisymFactorizationHalf, List.any_eq_true, mem_range'_iff]
      refine ⟨p * r, ⟨hpr1, by omega⟩, p, ⟨hp1, by nlinarith⟩, ?_⟩
      simp only [hmod_p, ↓reduceIte, List.any_eq_true, mem_range'_iff]
      refine ⟨q, ⟨hq1, by rw [hsub]; nlinarith⟩, ?_⟩
      simp only [hmod_q, ↓reduceIte]
      rw [Nat.mul_div_cancel_left r hp1, hsub, Nat.mul_div_cancel_left s hq1]
      exact beq_iff_eq.mpr hpy
    by_cases hle : a * c ≤ x / 2
    · exact check_half a b c d ha1 hb1 hc1 hd1 hsum_x hsum_y hle
    · have hbd_le : b * d ≤ x / 2 := by omega
      exact check_half b a d c hb1 ha1 hd1 hc1 (by omega) (by omega) hbd_le

/-- Membership characterization for `bisymSearchList x`. -/
theorem mem_bisymSearchList_iff (x y a b c d : ℕ) :
    (y, a, b, c, d) ∈ bisymSearchList x ↔
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ a * c + b * d = x ∧ a * d + b * c = y ∧
        x < y ∧ Nat.Coprime x y := by
  constructor
  · intro hmem
    simp only [bisymSearchList, List.mem_flatMap, mem_range'_iff] at hmem
    rcases hmem with ⟨ac, ⟨hac1, hac_lt⟩, a', ⟨ha'1, ha'_lt⟩, hbody⟩
    split_ifs at hbody with hmod_a
    · rw [List.mem_filterMap] at hbody
      rcases hbody with ⟨b', hb'_mem, hb_body⟩
      rw [mem_range'_iff] at hb'_mem
      split_ifs at hb_body with hmod_b hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hb_body
      rcases hb_body with ⟨hy_eq, ha_eq, hb_eq, hc_eq, hd_eq⟩
      have hmod_a' : ac % a' = 0 := beq_iff_eq.mp hmod_a
      have hmod_b' : (x - ac) % b' = 0 := beq_iff_eq.mp hmod_b
      have hcond' : x < a' * ((x - ac) / b') + b' * (ac / a') ∧
          Nat.gcd x (a' * ((x - ac) / b') + b' * (ac / a')) = 1 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hcond
      have hac_lt_x : ac < x := by omega
      have hac_eq : a' * (ac / a') = ac := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_a')
      have hbd_eq : b' * ((x - ac) / b') = x - ac :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_b')
      have hc1 : 1 ≤ ac / a' := by
        rcases Nat.eq_zero_or_pos (ac / a') with hc0 | hc_pos
        · rw [hc0, mul_zero] at hac_eq
          omega
        · exact hc_pos
      have hd1 : 1 ≤ (x - ac) / b' := by
        rcases Nat.eq_zero_or_pos ((x - ac) / b') with hd0 | hd_pos
        · rw [hd0, mul_zero] at hbd_eq
          omega
        · exact hd_pos
      refine ⟨ha_eq ▸ ha'1, hb_eq ▸ hb'_mem.1, hc_eq ▸ hc1, hd_eq ▸ hd1, ?_, ?_, ?_, ?_⟩
      · rw [← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq, hac_eq, hbd_eq]
        omega
      · rw [← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq]
        exact hy_eq
      · exact hy_eq ▸ hcond'.1
      · exact hy_eq ▸ Nat.coprime_iff_gcd_eq_one.mpr hcond'.2
    · simp at hbody
  · rintro ⟨ha1, hb1, hc1, hd1, hsum_x, hsum_y, hxy, hcop⟩
    have hac_pos : 1 ≤ a * c := Nat.mul_pos ha1 hc1
    have hbd_pos : 1 ≤ b * d := Nat.mul_pos hb1 hd1
    have hsub : x - a * c = b * d := by omega
    have hmod_a : ((a * c) % a == 0) = true := beq_iff_eq.mpr (Nat.mul_mod_right a c)
    have hmod_b : ((x - a * c) % b == 0) = true := by
      rw [hsub]
      exact beq_iff_eq.mpr (Nat.mul_mod_right b d)
    simp only [bisymSearchList, List.mem_flatMap, mem_range'_iff]
    refine ⟨a * c, ⟨hac_pos, by omega⟩, a, ⟨ha1, by nlinarith⟩, ?_⟩
    simp only [hmod_a, ↓reduceIte, List.mem_filterMap, mem_range'_iff]
    refine ⟨b, ⟨hb1, by rw [hsub]; nlinarith⟩, ?_⟩
    have hc_eq : a * c / a = c := Nat.mul_div_cancel_left c ha1
    have hd_eq : (x - a * c) / b = d := by
      rw [hsub]
      exact Nat.mul_div_cancel_left d hb1
    have hcond : (decide (x < y) && (Nat.gcd x y == 1)) = true := by
      simp [hxy, Nat.coprime_iff_gcd_eq_one.mp hcop]
    simp [hmod_b, hc_eq, hd_eq, hsum_y, hcond]

/-- `bisymSearchList x` detects `y` iff `x < y`, `Nat.Coprime x y`, and `hasBisymFactorization x y`.
-/
theorem exists_mem_bisymSearchList_iff (x y : ℕ) :
    (∃ a b c d : ℕ, (y, a, b, c, d) ∈ bisymSearchList x) ↔
      x < y ∧ Nat.Coprime x y ∧ hasBisymFactorization x y = true := by
  constructor
  · rintro ⟨a, b, c, d, hmem⟩
    obtain ⟨ha, hb, hc, hd, hsum_x, hsum_y, hxy, hcop⟩ :=
      (mem_bisymSearchList_iff x y a b c d).mp hmem
    refine ⟨hxy, hcop, (hasBisymFactorization_eq_true_iff x y).mpr ⟨a, b, c, d, ha, hb, hc, hd,
      hsum_x, hsum_y⟩⟩
  · rintro ⟨hxy, hcop, hfac⟩
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum_x, hsum_y⟩ :=
      (hasBisymFactorization_eq_true_iff x y).mp hfac
    exact ⟨a, b, c, d,
      (mem_bisymSearchList_iff x y a b c d).mpr ⟨ha, hb, hc, hd, hsum_x, hsum_y, hxy, hcop⟩⟩

/-- Multiplying `bisymM2 x y h` on the left by `exchangeMatrix` swaps `x` and `y`. -/
theorem exchange_mul_bisymM2 (x y : ℕ) (h : x ≠ y) :
    exchangeMatrix * bisymM2 x y h = bisymM2 y x h.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Multiplying `bisymM2 x y h` on the right by `exchangeMatrix` swaps `x` and `y`. -/
theorem bisymM2_mul_exchange (x y : ℕ) (h : x ≠ y) :
    bisymM2 x y h * exchangeMatrix = bisymM2 y x h.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Swapping the entries of `bisymM2 x y` yields an associate in `M2NatNz`. -/
theorem bisymM2_swap_isAssociate (x y : ℕ) (h : x ≠ y) :
    IsAssociate (bisymM2 x y h) (bisymM2 y x h.symm) :=
  Or.inr (Or.inl (exchange_mul_bisymM2 x y h).symm)

/-- A bisymmetric matrix `bisymM2 x y` is irreducible iff its associate `bisymM2 y x` is
irreducible. -/
theorem bisymM2_swap_irreducible_iff (x y : ℕ) (h : x ≠ y) :
    Irreducible (bisymM2 x y h) ↔ Irreducible (bisymM2 y x h.symm) :=
  (bisymM2_swap_isAssociate x y h).irreducible_iff

/-- Every bisymmetric matrix `bisymM2 x y` with `x ∈ {1, 2, 3}`, `x < y`, and `Nat.Coprime x y`
is irreducible in `M2NatNz`. -/
theorem bisymM2_1_2_3_irreducible {x y : ℕ} (hx : x = 1 ∨ x = 2 ∨ x = 3) (hxy : x < y)
    (hcop : Nat.Coprime x y) :
    Irreducible (bisymM2 x y (Nat.ne_of_lt hxy)) := by
  have hcop2 : Nat.Coprime (x * x) (y * y) := (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
  have hbaeth := (theoremBaethAtoms_part3 hx hcop2 le_rfl hxy hxy).1
  have heq : bisymM2 x y (Nat.ne_of_lt hxy) = mk2 x y y x (by
      intro h0
      have hsq : (x : ℤ) ^ 2 = (y : ℤ) ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> omega) :=
    Subtype.ext rfl
  rw [heq]
  exact hbaeth

/-- An element `X ∈ bisymStarSet` is a non-unit iff both of its entries are at least `1`. -/
theorem bisymStar_not_isUnit_iff_one_le_min {X : M2NatNz} (hX : X ∈ bisymStarSet) :
    ¬IsUnit X ↔ 1 ≤ min (X.1 0 0) (X.1 0 1) := by
  constructor
  · intro hnu
    obtain ⟨h0, h1⟩ := bisymStar_nonunit_pos hX hnu
    exact le_min h0 h1
  · intro hmin
    have hbisym : Bisym X.1 := ((mem_bisymStarSet_iff X).mp hX).1
    have hpos : ∀ i j, 0 < X.1 i j := by
      intro i j
      fin_cases i <;> fin_cases j
      · change 0 < X.1 0 0
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hmin (min_le_left _ _))
      · change 0 < X.1 0 1
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hmin (min_le_right _ _))
      · change 0 < X.1 1 0
        rw [← hbisym.2]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hmin (min_le_right _ _))
      · change 0 < X.1 1 1
        rw [← hbisym.1]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hmin (min_le_left _ _))
    exact not_isUnit_of_all_pos hpos

private theorem bisymM2_mul_bisymM2 {a b c d x y : ℕ} (hab : a ≠ b) (hcd : c ≠ d) (hxy : x ≠ y)
    (hx : a * c + b * d = x) (hy : a * d + b * c = y) :
    bisymM2 x y hxy = bisymM2 a b hab * bisymM2 c d hcd := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, add_comm]

/-- For any `x, y ≥ 1` with `x ≠ y` and `Nat.Coprime x y`, `bisymM2 x y` fails to be irreducible
iff `hasBisymFactorization x y = true`. -/
theorem hasBisymFactorization_iff_not_irreducible_of_ne {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hne : x ≠ y) (hcop : Nat.Coprime x y) :
    ¬Irreducible (bisymM2 x y hne) ↔ hasBisymFactorization x y = true := by
  have hX_mem : bisymM2 x y hne ∈ bisymStarSet := (bisymM2_mem_bisymStarSet_iff x y hne).mpr hcop
  have hX_nu : ¬IsUnit (bisymM2 x y hne) :=
    (bisymStar_not_isUnit_iff_one_le_min hX_mem).mpr (le_min hx hy)
  constructor
  · intro hnirr
    rw [irreducible_in_bisymStarSet_iff hX_mem] at hnirr
    push Not at hnirr
    obtain ⟨A, hA, B, hB, hAB, hAu, hBu⟩ := hnirr hX_nu
    obtain ⟨ha1, hb1⟩ := bisymStar_nonunit_pos hA hAu
    obtain ⟨hc1, hd1⟩ := bisymStar_nonunit_pos hB hBu
    have hB_bisym : Bisym B.1 := ((mem_bisymStarSet_iff B).mp hB).1
    have h00 : x = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 0 1 := by
      have h := congrArg (fun M : M2NatNz => M.1 0 0) hAB
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hB_bisym.2] using h
    have h01 : y = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 0 0 := by
      have h := congrArg (fun M : M2NatNz => M.1 0 1) hAB
      simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hB_bisym.1] using h
    exact (hasBisymFactorization_eq_true_iff x y).mpr
      ⟨A.1 0 0, A.1 0 1, B.1 0 0, B.1 0 1, ha1, hb1, hc1, hd1, h00.symm, h01.symm⟩
  · intro hfac
    obtain ⟨a, b, c, d, ha1, hb1, hc1, hd1, hsum_x, hsum_y⟩ :=
      (hasBisymFactorization_eq_true_iff x y).mp hfac
    have hab : a ≠ b := by
      intro heq
      subst heq
      apply hne
      simp [← hsum_x, ← hsum_y, add_comm]
    have hcd : c ≠ d := by
      intro heq
      subst heq
      apply hne
      simp [← hsum_x, ← hsum_y]
    let A := bisymM2 a b hab
    let B := bisymM2 c d hcd
    have hmul : bisymM2 x y hne = A * B := bisymM2_mul_bisymM2 hab hcd hne hsum_x hsum_y
    have hAu : ¬IsUnit A := not_isUnit_of_all_pos fun i j => by
      fin_cases i <;> fin_cases j <;> simp [A] <;> omega
    have hBu : ¬IsUnit B := not_isUnit_of_all_pos fun i j => by
      fin_cases i <;> fin_cases j <;> simp [B] <;> omega
    intro hirr
    rcases (irreducible_iff.mp hirr).2 hmul with h | h
    · exact hAu h
    · exact hBu h

/-- For any `x, y` with `1 ≤ x`, `x < y`, and `Nat.Coprime x y`, `bisymM2 x y` fails to be
irreducible iff `hasBisymFactorization x y = true`. -/
theorem hasBisymFactorization_iff_not_irreducible {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (hcop : Nat.Coprime x y) :
    ¬Irreducible (bisymM2 x y (Nat.ne_of_lt hxy)) ↔ hasBisymFactorization x y = true :=
  hasBisymFactorization_iff_not_irreducible_of_ne hx (by omega) (Nat.ne_of_lt hxy) hcop

/-- For `1 ≤ x < y` with `Nat.Coprime x y`, `bisymM2 x y` fails to be irreducible iff `y` appears
in `bisymSearchList x`. -/
theorem bisymSearchList_iff_not_irreducible {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (hcop : Nat.Coprime x y) :
    ¬Irreducible (bisymM2 x y (Nat.ne_of_lt hxy)) ↔
      ∃ a b c d : ℕ, (y, a, b, c, d) ∈ bisymSearchList x := by
  rw [hasBisymFactorization_iff_not_irreducible hx hxy hcop, exists_mem_bisymSearchList_iff]
  exact ⟨fun h => ⟨hxy, hcop, h⟩, fun h => h.2.2⟩

private theorem bisymStar_min_lt_max {X : M2NatNz} (hX : X ∈ bisymStarSet) :
    min (X.1 0 0) (X.1 0 1) < max (X.1 0 0) (X.1 0 1) ∧
      Nat.Coprime (min (X.1 0 0) (X.1 0 1)) (max (X.1 0 0) (X.1 0 1)) := by
  rw [mem_bisymStarSet_iff, bisym_def] at hX
  rcases hX with ⟨⟨h00, h01⟩, hcop⟩
  have hne : X.1 0 0 ≠ X.1 0 1 := by
    intro heq
    apply X.2
    rw [intDet_def, ← h00, ← h01, heq]
    ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨hlt, hcop⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    exact ⟨hgt, hcop.symm⟩

private theorem bisymStar_isAssociate_min_max {X : M2NatNz} (hX : X ∈ bisymStarSet) :
    let m := min (X.1 0 0) (X.1 0 1)
    let M := max (X.1 0 0) (X.1 0 1)
    IsAssociate X (bisymM2 m M (Nat.ne_of_lt (bisymStar_min_lt_max hX).1)) := by
  intro m M
  have hlt := (bisymStar_min_lt_max hX).1
  have hbisym : Bisym X.1 := ((mem_bisymStarSet_iff X).mp hX).1
  have hne : X.1 0 0 ≠ X.1 0 1 := by
    intro heq
    exact hlt.ne (by simp [heq])
  rcases lt_or_gt_of_ne hne with h01 | h10
  · have hX_eq : bisymM2 m M (Nat.ne_of_lt hlt) = X := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [m, min_eq_left h01.le]
      · simp [M, max_eq_right h01.le]
      · simp [M, max_eq_right h01.le, ← hbisym.2]
      · simp [m, min_eq_left h01.le, ← hbisym.1]
    exact Or.inl hX_eq
  · have hJX : bisymM2 m M (Nat.ne_of_lt hlt) = exchangeMatrix * X := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [m, M, min_eq_right h10.le, max_eq_left h10.le, ← hbisym.1, ← hbisym.2,
          Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact Or.inr (Or.inl hJX)

/-- Exact classification of non-unit matrices in `bisymStarSet`: `X` fails to be irreducible iff
`max (X.1 0 0) (X.1 0 1)` is detected by `bisymSearchList (min (X.1 0 0) (X.1 0 1))`, and
equivalently `X` is irreducible iff `hasBisymFactorization` returns `false` on `(min, max)`. -/
theorem thm_algorithm {X : M2NatNz} (hX : X ∈ bisymStarSet)
    (hmin : 1 ≤ min (X.1 0 0) (X.1 0 1)) :
    (¬Irreducible X ↔
      ∃ a b c d : ℕ, (max (X.1 0 0) (X.1 0 1), a, b, c, d) ∈
        bisymSearchList (min (X.1 0 0) (X.1 0 1))) ∧
    (Irreducible X ↔
      hasBisymFactorization (min (X.1 0 0) (X.1 0 1)) (max (X.1 0 0) (X.1 0 1)) = false) := by
  obtain ⟨hlt, hcop⟩ := bisymStar_min_lt_max hX
  have hassoc := bisymStar_isAssociate_min_max hX
  have hirr_iff : Irreducible X ↔
      Irreducible (bisymM2 (min (X.1 0 0) (X.1 0 1)) (max (X.1 0 0) (X.1 0 1))
        (Nat.ne_of_lt hlt)) :=
    hassoc.irreducible_iff
  have hsearch := bisymSearchList_iff_not_irreducible hmin hlt hcop
  have hbool := hasBisymFactorization_iff_not_irreducible hmin hlt hcop
  refine ⟨?_, ?_⟩
  · rw [hirr_iff]
    exact hsearch
  · rw [hirr_iff, ← Bool.not_eq_true, ← hbool, not_not]

/-! ### Section 7 Errata: Unit Guard at `min = 0` and Pseudocode Sign Typo -/

/-- Counterexample for omitting `1 ≤ min(x, y)` in the Section 7 classification theorem:
`1 = bisymM2 1 0` and `exchangeMatrix = bisymM2 0 1` belong to `bisymStarSet`, have
`min(x, y) = 0`, yield no factorizations in `bisymSearchList`, yet are units (hence not atoms). -/
theorem erratum_algorithm_min_zero_units :
    let I := bisymM2 1 0 (by decide)
    let J := bisymM2 0 1 (by decide)
    I = 1 ∧ J = exchangeMatrix ∧ I ∈ bisymStarSet ∧ J ∈ bisymStarSet ∧
      min (I.1 0 0) (I.1 0 1) = 0 ∧ min (J.1 0 0) (J.1 0 1) = 0 ∧
      bisymSearchList 0 = [] ∧ bisymSearchList 1 = [] ∧
      IsUnit I ∧ IsUnit J ∧ ¬Irreducible I ∧ ¬Irreducible J := by
  let I := bisymM2 1 0 (by decide)
  let J := bisymM2 0 1 (by decide)
  have hI1 : I = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hJJ : J = exchangeMatrix := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hImem : I ∈ bisymStarSet := by
    rw [mem_bisymStarSet_iff]
    exact ⟨bisym_bisymMatrix 1 0, by decide⟩
  have hJmem : J ∈ bisymStarSet := by
    rw [mem_bisymStarSet_iff]
    exact ⟨bisym_bisymMatrix 0 1, by decide⟩
  have hIu : IsUnit I := hI1 ▸ isUnit_one
  have hJu : IsUnit J := hJJ ▸ isUnit_exchangeMatrix
  exact ⟨hI1, hJJ, hImem, hJmem, by decide, by decide, by decide, by decide,
    hIu, hJu, fun h => h.not_isUnit hIu, fun h => h.not_isUnit hJu⟩

/-- Counterexample for the Section 7 pseudocode sign typo (`y = a * d - b * c` instead of
`y = a * d + b * c`): `bisymM2 4 5` lies in `bisymStarSet` and factors as
`bisymM2 1 2 * bisymM2 2 1` (so it is not irreducible), whereas `(a : ℤ) * d - (b : ℤ) * c < 4`
for every positive solution `(a, b, c, d)` to `a * c + b * d = 4`. -/
theorem erratum_algorithm_pseudocode_sign :
    let X := bisymM2 4 5 (by decide)
    X ∈ bisymStarSet ∧
      X = bisymM2 1 2 (by decide) * bisymM2 2 1 (by decide) ∧
      ¬Irreducible X ∧
      ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → a * c + b * d = 4 →
        (a : ℤ) * d - (b : ℤ) * c < 4 := by
  let X := bisymM2 4 5 (by decide)
  have hXmem : X ∈ bisymStarSet := (bisymM2_mem_bisymStarSet_iff 4 5 (by decide)).mpr (by decide)
  have hmul : X = bisymM2 1 2 (by decide) * bisymM2 2 1 (by decide) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hnirr : ¬Irreducible X := by
    intro hirr
    have hAu : ¬IsUnit (bisymM2 1 2 (by decide)) :=
      not_isUnit_of_all_pos fun i j => by fin_cases i <;> fin_cases j <;> decide
    have hBu : ¬IsUnit (bisymM2 2 1 (by decide)) :=
      not_isUnit_of_all_pos fun i j => by fin_cases i <;> fin_cases j <;> decide
    rcases (irreducible_iff.mp hirr).2 hmul with h | h
    · exact hAu h
    · exact hBu h
  refine ⟨hXmem, hmul, hnirr, ?_⟩
  intro a b c d ha hb hc hd hsum
  have ha3 : a ≤ 3 := by nlinarith
  have hb3 : b ≤ 3 := by nlinarith
  have hc3 : c ≤ 3 := by nlinarith
  have hd3 : d ≤ 3 := by nlinarith
  have hac_pos : 1 ≤ a * c := Nat.mul_pos ha hc
  have hbd_pos : 1 ≤ b * d := Nat.mul_pos hb hd
  have hcase : (a * c = 1 ∧ b * d = 3) ∨ (a * c = 2 ∧ b * d = 2) ∨ (a * c = 3 ∧ b * d = 1) := by
    omega
  rcases hcase with ⟨hac, hbd⟩ | ⟨hac, hbd⟩ | ⟨hac, hbd⟩
  · have ha1 : a = 1 := by nlinarith
    rw [ha1]
    have : d ≤ 3 := hd3
    have : 1 ≤ b * c := Nat.mul_pos hb hc
    omega
  · have ha2 : a ≤ 2 := by nlinarith
    have hd2 : d ≤ 2 := by nlinarith
    have had4 : (a : ℤ) * d ≤ 4 := by
      have : a * d ≤ 4 := Nat.mul_le_mul ha2 hd2
      exact_mod_cast this
    have hbc1 : (1 : ℤ) ≤ b * c := by exact_mod_cast Nat.mul_pos hb hc
    omega
  · have hd1 : d = 1 := by nlinarith
    rw [hd1]
    have : 1 ≤ b * c := Nat.mul_pos hb hc
    omega

/-! ### Appendix A Tables (`x ≤ 12` and `13 ≤ x ≤ 42`) -/

/-- Appendix A (Table 1) list of bisymmetric non-atoms `bisymMatrix x y` (`4 ≤ x ≤ 12`,
`x < y`, `Nat.Coprime x y`). -/
@[expose, nolint defsWithUnderscore]
def nonAtomsTable1 : List (ℕ × List ℕ) :=
  [ (4, [5])
  , (5, [7])
  , (6, [])
  , (7, [8, 11, 13])
  , (8, [13, 17])
  , (9, [11, 19])
  , (10, [11, 17])
  , (11, [13, 14, 16, 17, 19, 25, 29, 31])
  , (12, [13, 37]) ]

/-- All 21 explicit factorizations `(x, y, a, b, c, d)` listed in Appendix A (Table 1) for
`4 ≤ x ≤ 12`. -/
@[expose, nolint defsWithUnderscore]
def table1Factorizations : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (4, 5, 1, 2, 2, 1)
  , (5, 7, 1, 2, 3, 1)
  , (7, 8, 1, 2, 3, 2)
  , (7, 11, 1, 2, 5, 1)
  , (7, 13, 1, 3, 4, 1)
  , (8, 13, 1, 2, 6, 1)
  , (8, 17, 1, 4, 4, 1)
  , (9, 11, 1, 3, 3, 2)
  , (9, 19, 1, 3, 6, 1)
  , (10, 11, 1, 2, 4, 3)
  , (10, 17, 1, 2, 8, 1)
  , (11, 13, 1, 2, 5, 3)
  , (11, 14, 1, 4, 3, 2)
  , (11, 16, 1, 2, 7, 2)
  , (11, 17, 1, 3, 5, 2)
  , (11, 19, 1, 2, 9, 1)
  , (11, 25, 1, 3, 8, 1)
  , (11, 29, 1, 4, 7, 1)
  , (11, 31, 1, 5, 6, 1)
  , (12, 13, 2, 3, 3, 2)
  , (12, 37, 1, 6, 6, 1) ]

/-- Appendix A (Table 2) list of bisymmetric non-atoms `bisymMatrix x y`
(`13 ≤ x ≤ 42`, `x < y`, `Nat.Coprime x y`). -/
@[expose, nolint defsWithUnderscore]
def nonAtomsTable2 : List (ℕ × List ℕ) :=
  [
    (13, [14, 15, 17, 20, 22, 23, 31, 37, 41, 43]),
    (14, [19, 25, 41]),
    (15, [29, 37]),
    (16, [17, 19, 23, 29, 49, 61, 65]),
    (17, [18, 19, 22, 23, 25, 27, 28, 31, 32, 35, 37, 38, 43, 53, 61, 67, 71, 73]),
    (18, [73]),
    (19, [20, 21, 23, 25, 26, 29, 31, 32, 33, 35, 37, 41, 44, 46, 47, 49, 61, 71, 79, 85, 89,
          91]),
    (20, [29, 31, 37, 97, 101]),
    (21, [23, 29, 31, 47, 55, 109]),
    (22, [23, 27, 29, 35, 41, 43, 73, 97, 113]),
    (23, [25, 26, 27, 28, 29, 31, 32, 33, 34, 37, 40, 43, 45, 47, 53, 58, 61, 62, 65, 67, 68,
          77, 91, 103, 113, 121, 127, 131, 133]),
    (24, [25, 31, 109, 145]),
    (25, [26, 27, 29, 31, 32, 38, 41, 43, 44, 47, 51, 52, 53, 59, 67, 74, 77, 79, 101, 127,
          137, 151, 157]),
    (26, [29, 31, 37, 43, 49, 51, 59, 89, 121, 145, 161]),
    (27, [28, 29, 38, 41, 49, 65, 73, 83, 92, 127, 163, 181]),
    (28, [29, 37, 41, 47, 53, 67, 97, 181, 193, 197]),
    (29, [31, 34, 36, 37, 39, 40, 41, 43, 46, 47, 49, 52, 55, 56, 59, 62, 63, 69, 71, 73, 79,
          86, 92, 97, 101, 104, 106, 107, 121, 139, 155, 169, 181, 191, 199, 205, 209, 211]),
    (30, [217]),
    (31, [32, 34, 35, 37, 38, 39, 41, 44, 45, 46, 47, 49, 50, 53, 56, 59, 61, 64, 67, 69, 73,
          77, 79, 81, 83, 85, 86, 94, 101, 107, 109, 112, 116, 119, 121, 122, 131, 151, 169,
          185, 199, 211, 221, 229, 235, 239, 241]),
    (32, [33, 37, 43, 49, 53, 55, 59, 61, 67, 83, 87, 113, 157, 193, 221, 241, 253, 257]),
    (33, [35, 37, 43, 47, 58, 59, 67, 83, 91, 128, 137, 163, 217, 271]),
    (34, [35, 41, 43, 47, 53, 59, 61, 65, 83, 91, 99, 121, 169, 209, 241, 265, 281]),
    (35, [37, 41, 43, 46, 52, 53, 57, 58, 61, 64, 67, 73, 79, 81, 89, 97, 101, 103, 127, 134,
          149, 151, 152, 197, 251, 277, 307]),
    (36, [41, 49, 85, 181, 289, 325]),
    (37, [38, 39, 40, 41, 43, 44, 47, 48, 50, 51, 53, 55, 56, 58, 59, 61, 62, 63, 65, 67, 68,
          71, 73, 79, 82, 87, 88, 89, 93, 95, 103, 107, 113, 115, 117, 118, 128, 133, 137, 145,
          152, 158, 161, 163, 167, 170, 172, 173, 187, 211, 233, 253, 271, 287, 301, 313, 323,
          331, 337, 341, 343]),
    (38, [39, 43, 47, 49, 53, 55, 61, 67, 73, 77, 83, 107, 115, 123, 137, 193, 241, 281, 313,
          337, 353]),
    (39, [41, 46, 49, 53, 56, 59, 61, 77, 85, 94, 101, 109, 137, 164, 191, 199, 271, 361, 379]),
    (40, [41, 47, 51, 53, 59, 71, 77, 79, 103, 131, 257, 301, 337, 397, 401]),
    (41, [43, 44, 46, 47, 49, 50, 51, 52, 54, 55, 58, 59, 61, 63, 64, 67, 69, 70, 71, 73, 74,
          75, 76, 79, 83, 85, 89, 91, 92, 95, 99, 104, 106, 107, 109, 113, 115, 119, 121, 129,
          133, 134, 139, 141, 143, 146, 149, 157, 167, 176, 181, 184, 191, 197, 202, 206, 209,
          211, 212, 239, 265, 289, 311, 331, 349, 365, 379, 391, 401, 409, 415, 419, 421]),
    (42, [43, 53, 361, 433])
  ]

/-- Combined Appendix A lookup returning the list of `y > x` with `Nat.Coprime x y` such that
`bisymM2 x y` is non-atomic (for `1 ≤ x ≤ 42`). -/
@[expose, nolint defsWithUnderscore]
def nonAtomsTable (x : ℕ) : List ℕ :=
  match (nonAtomsTable1 ++ nonAtomsTable2).find? (fun p => p.1 == x) with
  | some p => p.2
  | none => []

private theorem table1Factorizations_valid :
    table1Factorizations.all (fun t =>
      let x := t.1
      let y := t.2.1
      let a := t.2.2.1
      let b := t.2.2.2.1
      let c := t.2.2.2.2.1
      let d := t.2.2.2.2.2
      decide (x < y ∧ Nat.Coprime x y ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
        a * c + b * d = x ∧ a * d + b * c = y ∧
        (min a b = 1 ∨ min a b = 2 ∨ min a b = 3) ∧
        (min c d = 1 ∨ min c d = 2 ∨ min c d = 3) ∧
        Nat.Coprime a b ∧ Nat.Coprime c d)) = true := by
  decide

private theorem table1_factorizations_match_table1 :
    (List.range' 1 12).all (fun x =>
      (nonAtomsTable x).all (fun y =>
        table1Factorizations.any (fun t => decide (t.1 = x ∧ t.2.1 = y))) &&
      (table1Factorizations.filter (fun t => t.1 == x)).all (fun t =>
        decide (t.2.1 ∈ nonAtomsTable x))) = true := by
  decide

/-- Every factorization `(x, y, a, b, c, d)` in Appendix A (Table 1) yields a valid
factorization `bisymM2 x y = bisymM2 a b * bisymM2 c d` in `bisymStarSet` into two irreducible
bisymmetric matrices, and the listed `(x, y)` pairs coincide with `nonAtomsTable` for `x ≤ 12`. -/
theorem table1_factorizations :
    (∀ x y a b c d : ℕ, (x, y, a, b, c, d) ∈ table1Factorizations →
      ∃ (hxy : x ≠ y) (hab : a ≠ b) (hcd : c ≠ d),
        bisymM2 x y hxy ∈ bisymStarSet ∧
        bisymM2 x y hxy = bisymM2 a b hab * bisymM2 c d hcd ∧
        Irreducible (bisymM2 a b hab) ∧ Irreducible (bisymM2 c d hcd) ∧
        ¬Irreducible (bisymM2 x y hxy)) ∧
    (∀ x y : ℕ, x ≤ 12 →
      (y ∈ nonAtomsTable x ↔ ∃ a b c d : ℕ, (x, y, a, b, c, d) ∈ table1Factorizations)) := by
  have irr_of_min_123 : ∀ {u v : ℕ} (huv : u ≠ v),
      (min u v = 1 ∨ min u v = 2 ∨ min u v = 3) → Nat.Coprime u v →
      Irreducible (bisymM2 u v huv) := by
    intro u v huv hmin hcop
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hu : u = 1 ∨ u = 2 ∨ u = 3 := by simpa [min_eq_left hlt.le] using hmin
      exact bisymM2_1_2_3_irreducible hu hlt hcop
    · have hv : v = 1 ∨ v = 2 ∨ v = 3 := by simpa [min_eq_right hgt.le] using hmin
      rw [bisymM2_swap_irreducible_iff u v huv]
      exact bisymM2_1_2_3_irreducible hv hgt hcop.symm
  constructor
  · intro x y a b c d hmem
    have hval := List.all_eq_true.mp table1Factorizations_valid _ hmem
    simp only [decide_eq_true_eq] at hval
    rcases hval with ⟨hxy, hcop, ha1, hb1, hc1, hd1, hsum_x, hsum_y, hmin_ab, hmin_cd,
      hcop_ab, hcop_cd⟩
    have hx1 : 1 ≤ x := by
      have := Nat.mul_pos ha1 hc1
      omega
    have hne_xy : x ≠ y := Nat.ne_of_lt hxy
    have hab : a ≠ b := by
      intro heq
      subst heq
      apply hne_xy
      simp [← hsum_x, ← hsum_y, add_comm]
    have hcd : c ≠ d := by
      intro heq
      subst heq
      apply hne_xy
      simp [← hsum_x, ← hsum_y]
    refine ⟨hne_xy, hab, hcd, (bisymM2_mem_bisymStarSet_iff x y hne_xy).mpr hcop,
      bisymM2_mul_bisymM2 hab hcd hne_xy hsum_x hsum_y,
      irr_of_min_123 hab hmin_ab hcop_ab, irr_of_min_123 hcd hmin_cd hcop_cd, ?_⟩
    rw [hasBisymFactorization_iff_not_irreducible hx1 hxy hcop,
      hasBisymFactorization_eq_true_iff]
    exact ⟨a, b, c, d, ha1, hb1, hc1, hd1, hsum_x, hsum_y⟩
  · intro x y hx12
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · constructor
      · intro hy
        simp [nonAtomsTable, nonAtomsTable1, nonAtomsTable2] at hy
      · rintro ⟨a, b, c, d, hmem⟩
        have hval := List.all_eq_true.mp table1Factorizations_valid _ hmem
        simp only [decide_eq_true_eq] at hval
        rcases hval with ⟨_, _, ha1, hb1, hc1, hd1, hsum_x, _⟩
        have : 1 ≤ a * c := Nat.mul_pos ha1 hc1
        omega
    · have hmatch := List.all_eq_true.mp table1_factorizations_match_table1 x
        (mem_range'_iff.mpr ⟨hx_pos, by omega⟩)
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_filter,
        decide_eq_true_eq, beq_iff_eq] at hmatch
      constructor
      · intro hy
        obtain ⟨⟨x', y', a, b, c, d⟩, hmem, hx_eq, hy_eq⟩ := hmatch.1 y hy
        subst hx_eq hy_eq
        exact ⟨a, b, c, d, hmem⟩
      · rintro ⟨a, b, c, d, hmem⟩
        exact hmatch.2 (x, y, a, b, c, d) ⟨hmem, rfl⟩

/-! ### Complete Verification of Appendix A (`1 ≤ min x y ≤ 42`) -/

/-- Precomputed table of positive divisor pairs `(a, c)` with `a * c = n` indexed by `n ≤ 41`. -/
@[expose, nolint defsWithUnderscore]
def divisorPairsVec : List (List (ℕ × ℕ)) :=
  [ []
  , [(1, 1)]
  , [(1, 2), (2, 1)]
  , [(1, 3), (3, 1)]
  , [(1, 4), (2, 2), (4, 1)]
  , [(1, 5), (5, 1)]
  , [(1, 6), (2, 3), (3, 2), (6, 1)]
  , [(1, 7), (7, 1)]
  , [(1, 8), (2, 4), (4, 2), (8, 1)]
  , [(1, 9), (3, 3), (9, 1)]
  , [(1, 10), (2, 5), (5, 2), (10, 1)]
  , [(1, 11), (11, 1)]
  , [(1, 12), (2, 6), (3, 4), (4, 3), (6, 2), (12, 1)]
  , [(1, 13), (13, 1)]
  , [(1, 14), (2, 7), (7, 2), (14, 1)]
  , [(1, 15), (3, 5), (5, 3), (15, 1)]
  , [(1, 16), (2, 8), (4, 4), (8, 2), (16, 1)]
  , [(1, 17), (17, 1)]
  , [(1, 18), (2, 9), (3, 6), (6, 3), (9, 2), (18, 1)]
  , [(1, 19), (19, 1)]
  , [(1, 20), (2, 10), (4, 5), (5, 4), (10, 2), (20, 1)]
  , [(1, 21), (3, 7), (7, 3), (21, 1)]
  , [(1, 22), (2, 11), (11, 2), (22, 1)]
  , [(1, 23), (23, 1)]
  , [(1, 24), (2, 12), (3, 8), (4, 6), (6, 4), (8, 3), (12, 2), (24, 1)]
  , [(1, 25), (5, 5), (25, 1)]
  , [(1, 26), (2, 13), (13, 2), (26, 1)]
  , [(1, 27), (3, 9), (9, 3), (27, 1)]
  , [(1, 28), (2, 14), (4, 7), (7, 4), (14, 2), (28, 1)]
  , [(1, 29), (29, 1)]
  , [(1, 30), (2, 15), (3, 10), (5, 6), (6, 5), (10, 3), (15, 2), (30, 1)]
  , [(1, 31), (31, 1)]
  , [(1, 32), (2, 16), (4, 8), (8, 4), (16, 2), (32, 1)]
  , [(1, 33), (3, 11), (11, 3), (33, 1)]
  , [(1, 34), (2, 17), (17, 2), (34, 1)]
  , [(1, 35), (5, 7), (7, 5), (35, 1)]
  , [(1, 36), (2, 18), (3, 12), (4, 9), (6, 6), (9, 4), (12, 3), (18, 2), (36, 1)]
  , [(1, 37), (37, 1)]
  , [(1, 38), (2, 19), (19, 2), (38, 1)]
  , [(1, 39), (3, 13), (13, 3), (39, 1)]
  , [(1, 40), (2, 20), (4, 10), (5, 8), (8, 5), (10, 4), (20, 2), (40, 1)]
  , [(1, 41), (41, 1)]
  ]

/-- Precomputed positive divisor pairs `(a, c)` with `a * c = n` for `1 ≤ n ≤ 41`. -/
@[expose, nolint defsWithUnderscore]
def divisorPairsTab (n : ℕ) : List (ℕ × ℕ) :=
  divisorPairsVec.getD n []

/-- Fast half-split generator of all `y > x` with `Nat.Coprime x y` such that `bisymM2 x y`
factors, using `divisorPairsTab` for `1 ≤ ac ≤ x / 2` and `bd = x - ac`. -/
@[expose, nolint defsWithUnderscore]
def factorYsFromHalf (x : ℕ) : List ℕ :=
  (List.range' 1 (x / 2)).flatMap fun ac =>
    let bd := x - ac
    (divisorPairsTab ac).flatMap fun p =>
      (divisorPairsTab bd).filterMap fun q =>
        let y := p.1 * q.2 + q.1 * p.2
        if x < y && Nat.gcd x y == 1 then some y else none

private theorem divisorPairsTab_spec_bool :
    (List.range' 1 41).all (fun n =>
      (divisorPairsTab n).all fun p => decide (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 = n)) = true := by
  decide

private theorem divisorPairsTab_complete_bool :
    (List.range' 1 41).all (fun n =>
      (List.range' 1 n).all fun a =>
        !decide (n % a = 0) || decide ((a, n / a) ∈ divisorPairsTab n)) = true := by
  decide

/-- For `1 ≤ n ≤ 41`, `divisorPairsTab n` enumerates exactly the positive pairs `(a, c)` with
`a * c = n`. -/
theorem mem_divisorPairsTab_iff {n a c : ℕ} (hn1 : 1 ≤ n) (hn41 : n ≤ 41) :
    (a, c) ∈ divisorPairsTab n ↔ 1 ≤ a ∧ 1 ≤ c ∧ a * c = n := by
  constructor
  · intro hmem
    have h1 := List.all_eq_true.mp divisorPairsTab_spec_bool n (mem_range'_iff.mpr ⟨hn1, by omega⟩)
    have h2 := List.all_eq_true.mp h1 (a, c) hmem
    simpa [decide_eq_true_eq] using h2
  · rintro ⟨ha1, hc1, hac⟩
    have h1 := List.all_eq_true.mp divisorPairsTab_complete_bool n
      (mem_range'_iff.mpr ⟨hn1, by omega⟩)
    have ha_le : a ≤ n := by rw [← hac]; exact Nat.le_mul_of_pos_right a hc1
    have h2 := List.all_eq_true.mp h1 a (mem_range'_iff.mpr ⟨ha1, by omega⟩)
    have hmod : n % a = 0 := by rw [← hac]; exact Nat.mul_mod_right a c
    have hdiv : n / a = c := by rw [← hac]; exact Nat.mul_div_cancel_left c ha1
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h2
    rcases h2 with hne | hmem
    · exact absurd hmod hne
    · simpa [hdiv] using hmem

private theorem mem_factorYsFromHalf_iff {x y : ℕ} (hx : x ≤ 42) :
    y ∈ factorYsFromHalf x ↔ x < y ∧ Nat.Coprime x y ∧ hasBisymFactorization x y = true := by
  rw [← hasBisymFactorizationHalf_eq x y]
  constructor
  · intro hmem
    simp only [factorYsFromHalf, List.mem_flatMap, List.mem_filterMap, mem_range'_iff] at hmem
    rcases hmem with ⟨ac, ⟨hac1, hac_lt⟩, ⟨a, c⟩, hac_mem, ⟨b, d⟩, hbd_mem, hopt⟩
    split_ifs at hopt with hcond
    simp only [Option.some.injEq] at hopt
    subst hopt
    have hac41 : ac ≤ 41 := by omega
    have hbd1 : 1 ≤ x - ac := by omega
    have hbd41 : x - ac ≤ 41 := by omega
    obtain ⟨ha1, hc1, hac_eq⟩ := (mem_divisorPairsTab_iff hac1 hac41).mp hac_mem
    obtain ⟨hb1, hd1, hbd_eq⟩ := (mem_divisorPairsTab_iff hbd1 hbd41).mp hbd_mem
    have hcond' : x < a * d + b * c ∧ Nat.gcd x (a * d + b * c) = 1 := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hcond
    refine ⟨hcond'.1, Nat.coprime_iff_gcd_eq_one.mpr hcond'.2, ?_⟩
    rw [hasBisymFactorizationHalf_eq, hasBisymFactorization_eq_true_iff]
    exact ⟨a, b, c, d, ha1, hb1, hc1, hd1, by omega, rfl⟩
  · rintro ⟨hxy, hcop, hfac⟩
    rw [hasBisymFactorizationHalf_eq, hasBisymFactorization_eq_true_iff] at hfac
    rcases hfac with ⟨a, b, c, d, ha1, hb1, hc1, hd1, hsum_x, hsum_y⟩
    have push_half :
        ∀ p q r s : ℕ, 1 ≤ p → 1 ≤ q → 1 ≤ r → 1 ≤ s →
          p * r + q * s = x → p * s + q * r = y → p * r ≤ x / 2 →
          y ∈ factorYsFromHalf x := by
      intro p q r s hp1 hq1 hr1 hs1 hpx hpy hhalf
      have hpr1 : 1 ≤ p * r := Nat.mul_pos hp1 hr1
      have hqs1 : 1 ≤ q * s := Nat.mul_pos hq1 hs1
      have hpr41 : p * r ≤ 41 := by omega
      have hbd1 : 1 ≤ x - p * r := by omega
      have hbd41 : x - p * r ≤ 41 := by omega
      have hbd_eq : q * s = x - p * r := by omega
      simp only [factorYsFromHalf, List.mem_flatMap, List.mem_filterMap, mem_range'_iff]
      refine ⟨p * r, ⟨hpr1, by omega⟩, (p, r),
        (mem_divisorPairsTab_iff hpr1 hpr41).mpr ⟨hp1, hr1, rfl⟩,
        (q, s), (mem_divisorPairsTab_iff hbd1 hbd41).mpr ⟨hq1, hs1, hbd_eq⟩, ?_⟩
      have hcond : (decide (x < p * s + q * r) && (Nat.gcd x (p * s + q * r) == 1)) = true := by
        rw [hpy]
        simp [hxy, Nat.coprime_iff_gcd_eq_one.mp hcop]
      simp only [hcond, ↓reduceIte, Option.some.injEq]
      exact hpy
    by_cases hle : a * c ≤ x / 2
    · exact push_half a b c d ha1 hb1 hc1 hd1 hsum_x hsum_y hle
    · have hbd_le : b * d ≤ x / 2 := by omega
      exact push_half b a d c hb1 ha1 hd1 hc1 (by omega) (by omega) hbd_le

private theorem factorYs_sub_table_1_20 :
    (List.range' 1 20).all (fun x =>
      let tab := nonAtomsTable x
      (factorYsFromHalf x).all fun y => tab.contains y) = true := by
  decide

private theorem factorYs_sub_table_21_32 :
    (List.range' 21 12).all (fun x =>
      let tab := nonAtomsTable x
      (factorYsFromHalf x).all fun y => tab.contains y) = true := by
  decide

private theorem factorYs_sub_table_33_42 :
    (List.range' 33 10).all (fun x =>
      let tab := nonAtomsTable x
      (factorYsFromHalf x).all fun y => tab.contains y) = true := by
  decide

private theorem table_sub_factorYs_1_25 :
    (List.range' 1 25).all (fun x =>
      let ys := factorYsFromHalf x
      (nonAtomsTable x).all fun y => ys.contains y) = true := by
  decide

private theorem table_sub_factorYs_26_42 :
    (List.range' 26 17).all (fun x =>
      let ys := factorYsFromHalf x
      (nonAtomsTable x).all fun y => ys.contains y) = true := by
  decide

/-- For all `x ≤ 42`, `nonAtomsTable x` contains the exact same elements as `factorYsFromHalf x`.
-/
theorem nonAtomsTable_iff_mem_factorYsFromHalf {x y : ℕ} (hx : x ≤ 42) :
    y ∈ nonAtomsTable x ↔ y ∈ factorYsFromHalf x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · simp [nonAtomsTable, nonAtomsTable1, nonAtomsTable2, factorYsFromHalf]
  · constructor
    · intro hy
      by_cases h25 : x ≤ 25
      · have h := List.all_eq_true.mp table_sub_factorYs_1_25 x
          (mem_range'_iff.mpr ⟨hx_pos, by omega⟩)
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h y hy)
      · have h := List.all_eq_true.mp table_sub_factorYs_26_42 x
          (mem_range'_iff.mpr ⟨by omega, by omega⟩)
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h y hy)
    · intro hy
      by_cases h20 : x ≤ 20
      · have h := List.all_eq_true.mp factorYs_sub_table_1_20 x
          (mem_range'_iff.mpr ⟨hx_pos, by omega⟩)
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h y hy)
      · by_cases h32 : x ≤ 32
        · have h := List.all_eq_true.mp factorYs_sub_table_21_32 x
            (mem_range'_iff.mpr ⟨by omega, by omega⟩)
          exact List.contains_iff_mem.mp (List.all_eq_true.mp h y hy)
        · have h := List.all_eq_true.mp factorYs_sub_table_33_42 x
            (mem_range'_iff.mpr ⟨by omega, by omega⟩)
          exact List.contains_iff_mem.mp (List.all_eq_true.mp h y hy)

/-- Complete verification of Appendix A (Tables 1 and 2) for `bisymM2 x y`:
whenever `1 ≤ x ≤ 42`, `x < y`, and `Nat.Coprime x y`, `bisymM2 x y` is non-atomic iff `y` appears
in `nonAtomsTable x`. -/
theorem appendix_classification_bisymM2 {x y : ℕ} (hx1 : 1 ≤ x) (hx42 : x ≤ 42) (hxy : x < y)
    (hcop : Nat.Coprime x y) :
    ¬Irreducible (bisymM2 x y (Nat.ne_of_lt hxy)) ↔ y ∈ nonAtomsTable x := by
  rw [hasBisymFactorization_iff_not_irreducible hx1 hxy hcop,
    nonAtomsTable_iff_mem_factorYsFromHalf hx42, mem_factorYsFromHalf_iff hx42]
  exact ⟨fun h => ⟨hxy, hcop, h⟩, fun h => h.2.2⟩

/-- Complete classification of all bisymmetric matrices `X ∈ bisymStarSet` with
`1 ≤ min (X.1 0 0) (X.1 0 1) ≤ 42`: `X` is non-atomic iff `max (X.1 0 0) (X.1 0 1)` belongs to
`nonAtomsTable (min (X.1 0 0) (X.1 0 1))`, and `X` is an atom iff it does not. -/
theorem appendix_classification_bisymStar {X : M2NatNz} (hX : X ∈ bisymStarSet)
    (hmin1 : 1 ≤ min (X.1 0 0) (X.1 0 1)) (hmin42 : min (X.1 0 0) (X.1 0 1) ≤ 42) :
    (¬Irreducible X ↔
      max (X.1 0 0) (X.1 0 1) ∈ nonAtomsTable (min (X.1 0 0) (X.1 0 1))) ∧
    (Irreducible X ↔
      max (X.1 0 0) (X.1 0 1) ∉ nonAtomsTable (min (X.1 0 0) (X.1 0 1))) := by
  obtain ⟨hlt, hcop⟩ := bisymStar_min_lt_max hX
  have hassoc := bisymStar_isAssociate_min_max hX
  have hirr_iff : Irreducible X ↔
      Irreducible (bisymM2 (min (X.1 0 0) (X.1 0 1)) (max (X.1 0 0) (X.1 0 1))
        (Nat.ne_of_lt hlt)) :=
    hassoc.irreducible_iff
  have hcls := appendix_classification_bisymM2 hmin1 hmin42 hlt hcop
  rw [hirr_iff]
  exact ⟨hcls, by rw [← hcls, not_not]⟩

/-- Every bisymmetric matrix `bisymM2 6 y` with `6 < y` and `Nat.Coprime 6 y` is irreducible in
`M2NatNz`, confirming the empty row `x = 6` in Appendix A (Table 1). -/
theorem bisymM2_6_irreducible {y : ℕ} (h6y : 6 < y) (hcop : Nat.Coprime 6 y) :
    Irreducible (bisymM2 6 y (Nat.ne_of_lt h6y)) := by
  by_contra hnirr
  have hy := (appendix_classification_bisymM2 (by decide) (by decide) h6y hcop).mp hnirr
  simp [nonAtomsTable, nonAtomsTable1, nonAtomsTable2] at hy

end Papers.arxiv_2606_14914
