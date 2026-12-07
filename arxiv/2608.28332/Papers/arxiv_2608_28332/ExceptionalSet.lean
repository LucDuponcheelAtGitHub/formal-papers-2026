module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Papers.arxiv_2608_28332.Asymptotics
public import Papers.arxiv_2608_28332.TamePrimes

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Arithmetic Structure, Finiteness, and Radical Degrees for the Exceptional Set `E_d`

Arithmetic constraints on the exceptional side-length set
`E_d = {n ≥ 1 : a_d(n) = κ_d^{n^d}}`, including common-prime divisibility, pairwise
non-coprimality, finiteness and cardinality bounds for powers of tame primes, exact degrees of
prime-power radicals over `ℚ`, and prime-power constraints on the algebraic degree `[ℚ(κ_d) : ℚ]`
(`arXiv:2608.28332v2`), verified under standard Lean axioms.

## Main declarations

- **Non-integrality of `κ_d` and `1 ∉ E_d`**: `hardCoreConst_lt_two`,
  `intCast_ne_hardCoreConst`, `not_exists_intCast_eq_hardCoreConst`,
  `one_notMem_exceptionalSet`, `two_le_of_mem_exceptionalSet`,
  `isIntegral_hardCoreConst_of_nonempty_exceptionalSet`,
  `isAlgebraic_hardCoreConst_of_nonempty_exceptionalSet`,
  `ratCast_ne_hardCoreConst_of_isIntegral`.
- **Common prime factor and pairwise non-coprimality**:
  `one_lt_finset_gcd_of_subset_exceptionalSet`, `exists_prime_dvd_forall_mem_exceptionalSet`,
  `exists_one_lt_dvd_forall_mem_exceptionalSet`, `one_lt_sSup_common_divisors_exceptionalSet`,
  `one_lt_gcd_of_mem_exceptionalSet`, `not_coprime_of_mem_exceptionalSet`,
  `prime_pow_notMem_exceptionalSet_of_ne`.
- **Finiteness of tame prime powers in `E_d`**:
  `setOf_pow_mem_exceptionalSet_eq`, `le_sub_one_of_lt_of_prime_pow_mem_exceptionalSet`,
  `finite_setOf_prime_pow_mem_exceptionalSet_of_odd`,
  `ncard_setOf_prime_pow_mem_exceptionalSet_le_of_odd`,
  `subsingleton_setOf_two_pow_mem_exceptionalSet`,
  `ncard_setOf_two_pow_mem_exceptionalSet_le_one`,
  `finite_setOf_prime_pow_mem_exceptionalSet`, `ncard_setOf_prime_pow_mem_exceptionalSet_le`,
  `finite_range_prime_pow_inter_exceptionalSet`,
  `finite_image_Ici_prime_pow_inter_exceptionalSet`,
  `finite_range_two_pow_inter_exceptionalSet`,
  `finite_image_Ici_two_pow_inter_exceptionalSet`.
- **Exact degrees of prime-power radicals**:
  `exists_int_pow_eq_natCast_iff`, `maxPrimePowerRootExp`, `isGreatest_maxPrimePowerRootExp`,
  `natDegree_minpoly_rpow_inv_prime_pow`, `finrank_adjoin_rpow_inv_prime_pow`,
  `natDegree_minpoly_torusRoot_prime_pow`, `finrank_adjoin_torusRoot_prime_pow`.
- **Radical degrees at `p = 2, 3` and odd tame primes**:
  `indepCountTorus_two_pow_modEq`, `not_exists_sq_eq_indepCountTorus_two_pow`,
  `not_exists_cube_eq_indepCountTorus_three_pow`,
  `natDegree_minpoly_torusRoot_two_pow`, `finrank_adjoin_torusRoot_two_pow`,
  `natDegree_minpoly_torusRoot_three_pow`, `finrank_adjoin_torusRoot_three_pow`,
  `maxPrimePowerRootExp_indepCountTorus_add_one_le`,
  `pow_le_natDegree_minpoly_torusRoot_of_isTamePrime_of_odd`,
  `pow_le_finrank_adjoin_torusRoot_of_isTamePrime_of_odd`,
  `zpow_le_natDegree_minpoly_torusRoot_of_isTamePrime_of_odd`,
  `zpow_le_finrank_adjoin_torusRoot_of_isTamePrime_of_odd`,
  `natDegree_minpoly_torusRoot_eq_pow_of_padicValInt_eq_one`,
  `finrank_adjoin_torusRoot_eq_pow_of_padicValInt_eq_one`.
- **Algebraic degree of `κ_d` at exceptional prime powers**:
  `exists_natDegree_minpoly_hardCoreConst_eq_prime_pow`,
  `exists_finrank_adjoin_hardCoreConst_eq_prime_pow`,
  `isPrimePow_natDegree_minpoly_hardCoreConst`,
  `isPrimePow_finrank_adjoin_hardCoreConst`,
  `exists_natDegree_minpoly_hardCoreConst_bounds_of_isTamePrime_of_odd`,
  `exists_finrank_adjoin_hardCoreConst_bounds_of_isTamePrime_of_odd`,
  `ncard_setOf_pow_mem_exceptionalSet_le_div_add_one`,
  `natCast_ncard_setOf_pow_mem_exceptionalSet_le_floor_add_one`,
  `natDegree_minpoly_hardCoreConst_eq_pow_of_two_or_three`,
  `finrank_adjoin_hardCoreConst_eq_pow_of_two_or_three`,
  `setOf_pow_mem_exceptionalSet_eq_singleton_of_two_or_three`,
  `subsingleton_setOf_pow_mem_exceptionalSet_of_two_or_three`,
  `subsingleton_range_pow_inter_exceptionalSet_of_two_or_three`,
  `ncard_setOf_pow_mem_exceptionalSet_le_one_of_two_or_three`,
  `prime_pow_notMem_exceptionalSet_of_not_isPrimePow_natDegree`,
  `not_isPrimePow_of_mem_exceptionalSet_of_not_isPrimePow_natDegree`,
  `prime_pow_notMem_exceptionalSet_of_not_isPrimePow_finrank`,
  `not_isPrimePow_of_mem_exceptionalSet_of_not_isPrimePow_finrank`.

## Source correspondence

Corresponds to `v6.tex` (lines 1240–1364; `exceptionalSet` is
defined in `Defs.lean` corresponding to `\label{def:Ed}`):
- `\label{lem:1notin}` (`v6.tex:1250–1252`): `hardCoreConst_lt_two` through
  `ratCast_ne_hardCoreConst_of_isIntegral`.
- `\label{thm:coprimality}` (`v6.tex:1256–1265`): `one_lt_finset_gcd_of_subset_exceptionalSet`
  through `one_lt_sSup_common_divisors_exceptionalSet`.
- `\label{cor:pairwise}` (`v6.tex:1269–1271`): `one_lt_gcd_of_mem_exceptionalSet`,
  `not_coprime_of_mem_exceptionalSet`, `prime_pow_notMem_exceptionalSet_of_ne`.
- `\label{thm:finiteexp}` (`v6.tex:1283–1305`): `setOf_pow_mem_exceptionalSet_eq` through
  `finite_image_Ici_two_pow_inter_exceptionalSet`.
- `\label{lem:radical-degree}` (`v6.tex:1310–1319`): `exists_int_pow_eq_natCast_iff` through
  `finrank_adjoin_torusRoot_prime_pow`.
- `\label{cor:degree-23}` (`v6.tex:1321–1328`): `indepCountTorus_two_pow_modEq` through
  `finrank_adjoin_torusRoot_three_pow`.
- `\label{cor:tame-degree}` (`v6.tex:1330–1337`): `maxPrimePowerRootExp_indepCountTorus_add_one_le`
  through `finrank_adjoin_torusRoot_eq_pow_of_padicValInt_eq_one`.
- `\label{thm:radical-degree}` (`v6.tex:1339–1355`) and unlabelled corollary (`v6.tex:1357–1363`):
  `exists_natDegree_minpoly_hardCoreConst_eq_prime_pow` through
  `not_isPrimePow_of_mem_exceptionalSet_of_not_isPrimePow_finrank`.
-/

public section

namespace Papers.arxiv_2608_28332

open IntermediateField Polynomial

/-! ### 1. Non-Integrality of `κ_d` and Exclusion of `1` from `E_d` -/

/-- Every hard-core entropy constant `κ_d` (`d ≥ 1`) is strictly less than `2`. -/
theorem hardCoreConst_lt_two {d : ℕ} (hd : 1 ≤ d) : hardCoreConst d < 2 :=
  (hardCoreConst_le_sqrt_three hd).trans_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))

/-- For `d ≥ 1`, `κ_d` lies strictly between `1` and `2`, so no integer equals `κ_d`. -/
theorem intCast_ne_hardCoreConst {d : ℕ} (hd : 1 ≤ d) (m : ℤ) :
    (m : ℝ) ≠ hardCoreConst d := by
  have h1 := one_lt_hardCoreConst hd
  have h2 := hardCoreConst_lt_two hd
  intro heq
  rcases le_or_gt m 1 with hm | hm
  · linarith [show (m : ℝ) ≤ 1 by exact_mod_cast hm]
  · linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]

/-- Existential negation form: for `d ≥ 1`, `κ_d` is not in the image of `ℤ → ℝ`. -/
theorem not_exists_intCast_eq_hardCoreConst {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ m : ℤ, (m : ℝ) = hardCoreConst d := by
  rintro ⟨m, hm⟩
  exact intCast_ne_hardCoreConst hd m hm

/-- For `d ≥ 1`, `1` never belongs to `exceptionalSet d` since `a_d(1) = 2 ≠ κ_d`. -/
theorem one_notMem_exceptionalSet {d : ℕ} (hd : 1 ≤ d) : 1 ∉ exceptionalSet d := by
  rw [mem_exceptionalSet_iff]
  rintro ⟨_, heq⟩
  rw [indepCountTorus_one_right, one_pow, pow_one] at heq
  exact (hardCoreConst_lt_two hd).ne heq.symm

/-- Every side length `n ∈ exceptionalSet d` (`d ≥ 1`) satisfies `2 ≤ n`. -/
theorem two_le_of_mem_exceptionalSet {d n : ℕ} (hd : 1 ≤ d) (hn : n ∈ exceptionalSet d) :
    2 ≤ n := by
  have hn1 : 1 ≤ n := (mem_exceptionalSet_iff.mp hn).1
  have hne1 : n ≠ 1 := fun h1 ↦ one_notMem_exceptionalSet hd (h1 ▸ hn)
  omega

private theorem isIntegral_hardCoreConst_of_mem {d n : ℕ} (hn : n ∈ exceptionalSet d) :
    IsIntegral ℤ (hardCoreConst d) := by
  rcases mem_exceptionalSet_iff.mp hn with ⟨hn1, heq⟩
  refine ⟨X ^ (n ^ d) - C (indepCountTorus d n : ℤ),
    monic_X_pow_sub_C _ (pow_pos hn1 d).ne', ?_⟩
  simp [heq.symm]

/-- If `exceptionalSet d` is nonempty, then `hardCoreConst d` is an algebraic integer. -/
theorem isIntegral_hardCoreConst_of_nonempty_exceptionalSet {d : ℕ}
    (hne : (exceptionalSet d).Nonempty) : IsIntegral ℤ (hardCoreConst d) := by
  rcases hne with ⟨n, hn⟩
  exact isIntegral_hardCoreConst_of_mem hn

/-- If `exceptionalSet d` is nonempty, then `hardCoreConst d` is algebraic over `ℚ`. -/
theorem isAlgebraic_hardCoreConst_of_nonempty_exceptionalSet {d : ℕ}
    (hne : (exceptionalSet d).Nonempty) : IsAlgebraic ℚ (hardCoreConst d) :=
  (isIntegral_hardCoreConst_of_nonempty_exceptionalSet hne).tower_top.isAlgebraic

/-- When `1 ≤ d` and `hardCoreConst d` is an algebraic integer, `hardCoreConst d` is irrational
(no rational number equals `hardCoreConst d`). -/
theorem ratCast_ne_hardCoreConst_of_isIntegral {d : ℕ} (hd : 1 ≤ d)
    (hint : IsIntegral ℤ (hardCoreConst d)) (q : ℚ) :
    (q : ℝ) ≠ hardCoreConst d := by
  intro hq
  have hq_real : IsIntegral ℤ (algebraMap ℚ ℝ q) := by simpa [hq] using hint
  have hcomp : (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ := RingHom.ext_int _ _
  have hq_int : IsIntegral ℤ q := by
    rcases hq_real with ⟨P, hPm, hP⟩
    refine ⟨P, hPm, (algebraMap ℚ ℝ).injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, hcomp]; exact hP
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  exact intCast_ne_hardCoreConst hd m (by simpa using hq)

/-! ### 2. Common Prime Factor and Pairwise Non-Coprimality of `E_d` -/

private theorem exists_finset_bezout {α : Type*} (F : Finset α) (f : α → ℕ) :
    ∃ u : α → ℤ, ((F.gcd f : ℕ) : ℤ) = ∑ x ∈ F, u x * (f x : ℤ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨fun x ↦ if x = a then Nat.gcdA (f a) (s.gcd f) else Nat.gcdB (f a) (s.gcd f) * u x,
      ?_⟩
    rw [Finset.gcd_insert, show GCDMonoid.gcd (f a) (s.gcd f) = Nat.gcd (f a) (s.gcd f) from rfl,
      Nat.gcd_eq_gcd_ab, Finset.sum_insert ha]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ s,
        (if x = a then Nat.gcdA (f a) (s.gcd f) else Nat.gcdB (f a) (s.gcd f) * u x) *
          (f x : ℤ) =
        Nat.gcdB (f a) (s.gcd f) * ∑ x ∈ s, u x * (f x : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
      simp [hne, mul_assoc]
    rw [hrest, ← hu]; ring

private theorem zpow_sum_eq_prod {α : Type*} {x : ℝ} (hx : x ≠ 0)
    (s : Finset α) (g : α → ℤ) : x ^ (∑ i ∈ s, g i) = ∏ i ∈ s, x ^ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, zpow_add₀ hx, Finset.prod_insert ha, ih]

/-- Every nonempty finite subset `F ⊆ exceptionalSet d` (`d ≥ 1`) has greatest common divisor
strictly greater than `1`. -/
theorem one_lt_finset_gcd_of_subset_exceptionalSet {d : ℕ} {F : Finset ℕ} (hd : 1 ≤ d)
    (hF : F.Nonempty) (hsub : (F : Set ℕ) ⊆ exceptionalSet d) :
    1 < F.gcd id := by
  classical
  obtain ⟨n₀, hn₀F⟩ := hF
  have hn₀_mem : n₀ ∈ exceptionalSet d := hsub hn₀F
  have hn₀_ge2 : 2 ≤ n₀ := two_le_of_mem_exceptionalSet hd hn₀_mem
  have hgcd_pos : 0 < F.gcd id := Nat.pos_of_ne_zero fun h0 ↦ by
    have hdvd : F.gcd id ∣ n₀ := Finset.gcd_dvd hn₀F; rw [h0, zero_dvd_iff] at hdvd; omega
  by_contra hle1
  have hgcd1 : F.gcd id = 1 := by omega
  have hgcd_pow : F.gcd (fun n ↦ n ^ d) = 1 := by
    by_contra hne
    have hpow_pos : 0 < F.gcd (fun n ↦ n ^ d) := Nat.pos_of_ne_zero fun h0 ↦ by
      have hdvd : F.gcd (fun n ↦ n ^ d) ∣ n₀ ^ d := Finset.gcd_dvd hn₀F
      rw [h0, zero_dvd_iff] at hdvd; exact (pow_pos (by omega : 0 < n₀) d).ne' hdvd
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_gcd : p ∣ F.gcd id := Finset.dvd_gcd fun n hn ↦
      hp.dvd_of_dvd_pow (dvd_trans hpdvd (Finset.gcd_dvd hn))
    rw [hgcd1] at hp_gcd; exact hp.not_dvd_one hp_gcd
  obtain ⟨u, hu⟩ := exists_finset_bezout F (fun n ↦ n ^ d)
  rw [hgcd_pow, Nat.cast_one] at hu
  have hκ_ne : hardCoreConst d ≠ 0 := (hardCoreConst_pos hd).ne'
  let q : ℚ := ∏ n ∈ F, (indepCountTorus d n : ℚ) ^ (u n)
  have hq_eq : (q : ℝ) = hardCoreConst d := by
    have hprod : ∏ n ∈ F, (indepCountTorus d n : ℝ) ^ (u n) =
        hardCoreConst d ^ (∑ n ∈ F, u n * ((n ^ d : ℕ) : ℤ)) := by
      rw [zpow_sum_eq_prod hκ_ne]
      refine Finset.prod_congr rfl fun n hn ↦ ?_
      rw [(mem_exceptionalSet_iff.mp (hsub hn)).2, ← zpow_natCast (hardCoreConst d) (n ^ d),
        ← zpow_mul, mul_comm]
    calc (q : ℝ) = ∏ n ∈ F, (indepCountTorus d n : ℝ) ^ (u n) := by dsimp [q]; push_cast; rfl
      _ = hardCoreConst d ^ (∑ n ∈ F, u n * ((n ^ d : ℕ) : ℤ)) := hprod
      _ = hardCoreConst d ^ (1 : ℤ) := by rw [← hu]
      _ = hardCoreConst d := zpow_one _
  exact ratCast_ne_hardCoreConst_of_isIntegral hd (isIntegral_hardCoreConst_of_mem hn₀_mem) q hq_eq

/-- If `d ≥ 1` and `exceptionalSet d` is nonempty, then there is a fixed prime `p` dividing every
element of `exceptionalSet d`. -/
theorem exists_prime_dvd_forall_mem_exceptionalSet {d : ℕ} (hd : 1 ≤ d)
    (hne : (exceptionalSet d).Nonempty) :
    ∃ p : ℕ, p.Prime ∧ ∀ n ∈ exceptionalSet d, p ∣ n := by
  classical
  let Sub := {F : Finset ℕ // F.Nonempty ∧ (F : Set ℕ) ⊆ exceptionalSet d}
  obtain ⟨n₀, hn₀⟩ := hne
  let F₀ : Sub := ⟨{n₀}, Finset.singleton_nonempty n₀, by simp [hn₀]⟩
  let G : Set ℕ := Set.range fun F : Sub ↦ F.1.gcd id
  have hG_ne : G.Nonempty := ⟨F₀.1.gcd id, F₀, rfl⟩
  obtain ⟨Fmin, hFmin⟩ := Nat.sInf_mem hG_ne
  let g := Fmin.1.gcd id
  have hg_gt1 : 1 < g := one_lt_finset_gcd_of_subset_exceptionalSet hd Fmin.2.1 Fmin.2.2
  have hg_dvd_all : ∀ n ∈ exceptionalSet d, g ∣ n := by
    intro n hn
    let F' : Sub := ⟨insert n Fmin.1, Finset.insert_nonempty n Fmin.1, by
      rw [Finset.coe_insert]
      exact Set.insert_subset hn Fmin.2.2⟩
    have hle : g ≤ F'.1.gcd id := by
      dsimp only [g] at hFmin ⊢
      rw [hFmin]
      exact Nat.sInf_le ⟨F', rfl⟩
    have hinsert : F'.1.gcd id = Nat.gcd n g := Finset.gcd_insert
    rw [hinsert] at hle
    have hdvd_le : Nat.gcd n g ≤ g := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n g)
    have heq : Nat.gcd n g = g := le_antisymm hdvd_le hle
    exact heq ▸ Nat.gcd_dvd_left n g
  exact ⟨g.minFac, Nat.minFac_prime (by omega),
    fun n hn ↦ dvd_trans (Nat.minFac_dvd g) (hg_dvd_all n hn)⟩

/-- If `d ≥ 1` and `exceptionalSet d` is nonempty, some integer `g > 1` divides every element of
`exceptionalSet d`. -/
theorem exists_one_lt_dvd_forall_mem_exceptionalSet {d : ℕ} (hd : 1 ≤ d)
    (hne : (exceptionalSet d).Nonempty) :
    ∃ g : ℕ, 1 < g ∧ ∀ n ∈ exceptionalSet d, g ∣ n := by
  obtain ⟨p, hp, hdvd⟩ := exists_prime_dvd_forall_mem_exceptionalSet hd hne
  exact ⟨p, hp.one_lt, hdvd⟩

/-- Greatest-common-divisor formulation: when `d ≥ 1` and `exceptionalSet d` is nonempty, the
largest common divisor `sSup {g : ℕ | ∀ n ∈ exceptionalSet d, g ∣ n}` is strictly greater than
`1`. -/
theorem one_lt_sSup_common_divisors_exceptionalSet {d : ℕ} (hd : 1 ≤ d)
    (hne : (exceptionalSet d).Nonempty) :
    1 < sSup {g : ℕ | ∀ n ∈ exceptionalSet d, g ∣ n} := by
  obtain ⟨n₀, hn₀⟩ := hne
  have hn₀_pos : 0 < n₀ := (mem_exceptionalSet_iff.mp hn₀).1
  obtain ⟨p, hp, hdvd⟩ := exists_prime_dvd_forall_mem_exceptionalSet hd ⟨n₀, hn₀⟩
  have hbdd : BddAbove {g : ℕ | ∀ n ∈ exceptionalSet d, g ∣ n} :=
    ⟨n₀, fun g hg ↦ Nat.le_of_dvd hn₀_pos (hg n₀ hn₀)⟩
  exact hp.one_lt.trans_le (le_csSup hbdd hdvd)

/-- Any two elements of `exceptionalSet d` (`d ≥ 1`) share a common divisor strictly greater than
`1`. -/
theorem one_lt_gcd_of_mem_exceptionalSet {d m n : ℕ} (hd : 1 ≤ d)
    (hm : m ∈ exceptionalSet d) (hn : n ∈ exceptionalSet d) :
    1 < Nat.gcd m n := by
  obtain ⟨p, hp, hdvd⟩ := exists_prime_dvd_forall_mem_exceptionalSet hd ⟨m, hm⟩
  have hm_pos : 0 < m := (mem_exceptionalSet_iff.mp hm).1
  have hgcd_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm_pos
  exact hp.one_lt.trans_le
    (Nat.le_of_dvd hgcd_pos (Nat.dvd_gcd (hdvd m hm) (hdvd n hn)))

/-- No two elements of `exceptionalSet d` (`d ≥ 1`) are coprime. -/
theorem not_coprime_of_mem_exceptionalSet {d m n : ℕ} (hd : 1 ≤ d)
    (hm : m ∈ exceptionalSet d) (hn : n ∈ exceptionalSet d) :
    ¬ Nat.Coprime m n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact (one_lt_gcd_of_mem_exceptionalSet hd hm hn).ne'

/-- If `p^k ∈ exceptionalSet d` (`d ≥ 1`) for a prime `p`, then `q^l ∉ exceptionalSet d` for
every distinct prime `q ≠ p` and every `l : ℕ`. -/
theorem prime_pow_notMem_exceptionalSet_of_ne {d p q k l : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpk : p ^ k ∈ exceptionalSet d) :
    q ^ l ∉ exceptionalSet d := by
  intro hql
  exact not_coprime_of_mem_exceptionalSet hd hpk hql
    (((Nat.coprime_primes hp hq).mpr hne).pow k l)

/-! ### 3. Finiteness and Cardinality Bounds for Tame Prime Powers in `E_d` -/

/-- Because `1 = p^0 ∉ exceptionalSet d` (`d ≥ 1`), the exponent set `{k | p^k ∈ exceptionalSet d}`
coincides with `{k | 1 ≤ k ∧ p^k ∈ exceptionalSet d}`. -/
theorem setOf_pow_mem_exceptionalSet_eq {d : ℕ} (hd : 1 ≤ d) (p : ℕ) :
    {k : ℕ | p ^ k ∈ exceptionalSet d} = {k : ℕ | 1 ≤ k ∧ p ^ k ∈ exceptionalSet d} := by
  ext k
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hk ↦ ⟨?_, hk⟩, fun hk ↦ hk.2⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact False.elim (one_notMem_exceptionalSet hd (by simpa using hk))
  · omega

private theorem pow_dvd_iff_le_multiplicity {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn

private theorem dvd_iff_one_le_padicValNat {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ n ↔ 1 ≤ padicValNat p n := by
  rw [← pow_dvd_iff_le_multiplicity hp hn, pow_one]

private theorem padicValNat_pow_eq {p : ℕ} (hp : p.Prime) (a n : ℕ) :
    padicValNat p (a ^ n) = n * padicValNat p a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_pow a n

private theorem padicValNat_mul_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private theorem padicValNat_self_eq {p : ℕ} (hp : p.Prime) : padicValNat p p = 1 := by
  rw [Nat.padicValNat_def]
  exact Nat.multiplicity_self hp.one_lt

private theorem ncard_le_one_of_set_subsingleton {α : Type*} {s : Set α}
    (hs : s.Subsingleton) : s.ncard ≤ 1 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp

private theorem indepCountTorus_prime_pow_eq_pow_of_mem_exceptionalSet {d p k₁ k₂ : ℕ}
    (hk₁ : p ^ k₁ ∈ exceptionalSet d) (hk₂ : p ^ k₂ ∈ exceptionalSet d) (hle : k₁ ≤ k₂) :
    indepCountTorus d (p ^ k₂) = indepCountTorus d (p ^ k₁) ^ (p ^ ((k₂ - k₁) * d)) := by
  have heq₁ : (indepCountTorus d (p ^ k₁) : ℝ) = hardCoreConst d ^ (p ^ (k₁ * d)) := by
    simpa [pow_mul] using (mem_exceptionalSet_iff.mp hk₁).2
  have heq₂ : (indepCountTorus d (p ^ k₂) : ℝ) = hardCoreConst d ^ (p ^ (k₂ * d)) := by
    simpa [pow_mul] using (mem_exceptionalSet_iff.mp hk₂).2
  have hmul : k₂ * d = k₁ * d + (k₂ - k₁) * d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  have hreal : (indepCountTorus d (p ^ k₂) : ℝ) =
      ((indepCountTorus d (p ^ k₁) ^ (p ^ ((k₂ - k₁) * d)) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, heq₁, heq₂, hmul, pow_add, pow_mul]
  exact Nat.cast_injective hreal

private theorem prime_pow_succ_dvd_indepCountTorus_sub {d p k₁ k₂ : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    ((p : ℤ) ^ (k₁ + 1)) ∣
      ((indepCountTorus d (p ^ k₂) : ℤ) - indepCountTorus d (p ^ k₁)) := by
  have hle : k₁ + 1 ≤ k₂ := hlt
  clear hlt
  induction k₂, hle using Nat.le_induction with
  | base =>
    have hstep := indepCountTorus_prime_pow_modEq hd hp (by omega : 2 ≤ k₁ + 1)
    rw [Nat.add_sub_cancel] at hstep; exact Int.modEq_iff_dvd.mp hstep.symm
  | succ m hm ih =>
    have hstep := indepCountTorus_prime_pow_modEq hd hp (by omega : 2 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hstep
    have hdvd_step : ((p : ℤ) ^ (k₁ + 1)) ∣
        ((indepCountTorus d (p ^ (m + 1)) : ℤ) - indepCountTorus d (p ^ m)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega : k₁ + 1 ≤ m + 1))
        (Int.modEq_iff_dvd.mp hstep.symm)
    have hsplit : ((indepCountTorus d (p ^ (m + 1)) : ℤ) - indepCountTorus d (p ^ k₁)) =
        ((indepCountTorus d (p ^ (m + 1)) : ℤ) - indepCountTorus d (p ^ m)) +
        ((indepCountTorus d (p ^ m) : ℤ) - indepCountTorus d (p ^ k₁)) := by ring
    rw [hsplit]; exact dvd_add hdvd_step ih

private theorem padicValNat_sub_self_eq_of_lt {p A N m : ℕ} (hp : p.Prime) (hA : 2 ≤ A)
    (hN : 2 ≤ N) (hm : padicValNat p (A - 1) = m)
    (hgt : m < padicValNat p (A ^ N - 1)) :
    padicValNat p (A ^ N - A) = m := by
  have hAN_gt : A < A ^ N :=
    (pow_one A).symm.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hsub_ne : A ^ N - A ≠ 0 := by omega
  have hA1_ne : A - 1 ≠ 0 := by omega
  have hAN1_ne : A ^ N - 1 ≠ 0 := by omega
  have hsplit : A ^ N - 1 = (A ^ N - A) + (A - 1) := by omega
  have hdvd_A1 : p ^ m ∣ A - 1 := (pow_dvd_iff_le_multiplicity hp hA1_ne).mpr hm.ge
  have hdvd_AN1_succ : p ^ (m + 1) ∣ A ^ N - 1 :=
    (pow_dvd_iff_le_multiplicity hp hAN1_ne).mpr (by omega)
  have hdvd_AN1 : p ^ m ∣ A ^ N - 1 :=
    dvd_trans (pow_dvd_pow p (Nat.le_succ m)) hdvd_AN1_succ
  have hdvd_diff : p ^ m ∣ A ^ N - A := by
    have hadd : A ^ N - A + (A - 1) = A ^ N - 1 := by omega
    exact (Nat.dvd_add_iff_left hdvd_A1).mpr (hadd ▸ hdvd_AN1)
  have hle : m ≤ padicValNat p (A ^ N - A) :=
    (pow_dvd_iff_le_multiplicity hp hsub_ne).mp hdvd_diff
  have hnot_succ : ¬ (m + 1 ≤ padicValNat p (A ^ N - A)) := fun hge ↦ by
    have hdvd_diff_succ : p ^ (m + 1) ∣ A ^ N - A :=
      (pow_dvd_iff_le_multiplicity hp hsub_ne).mpr hge
    have hdvd_A1_succ : p ^ (m + 1) ∣ A - 1 :=
      (Nat.dvd_add_iff_right hdvd_diff_succ).mpr (hsplit ▸ hdvd_AN1_succ)
    have hbad : m + 1 ≤ padicValNat p (A - 1) :=
      (pow_dvd_iff_le_multiplicity hp hA1_ne).mp hdvd_A1_succ
    omega
  omega

private theorem padicValNat_add_eq_of_pow_succ_dvd {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hdvd : p ^ (padicValNat p x + 1) ∣ y) :
    padicValNat p (x + y) = padicValNat p x := by
  let v := padicValNat p x
  have hv_x : p ^ v ∣ x := (pow_dvd_iff_le_multiplicity hp hx).mpr le_rfl
  have hv_sum : p ^ v ∣ x + y :=
    dvd_add hv_x (dvd_trans (pow_dvd_pow p (Nat.le_succ v)) hdvd)
  have hle : v ≤ padicValNat p (x + y) :=
    (pow_dvd_iff_le_multiplicity hp (by omega : x + y ≠ 0)).mp hv_sum
  have hnot_succ : ¬ (v + 1 ≤ padicValNat p (x + y)) := fun hge ↦ by
    have hsum_succ : p ^ (v + 1) ∣ x + y :=
      (pow_dvd_iff_le_multiplicity hp (by omega : x + y ≠ 0)).mpr hge
    have hx_succ : p ^ (v + 1) ∣ x := (Nat.dvd_add_iff_left hdvd).mpr hsum_succ
    have hbad : v + 1 ≤ v := (pow_dvd_iff_le_multiplicity hp hx).mp hx_succ
    omega
  omega

private theorem padicValNat_pow_prime_sub_one_of_odd {p B : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hB : 2 ≤ B) (hdvd : p ∣ B - 1) :
    padicValNat p (B ^ p - 1) = padicValNat p (B - 1) + 1 := by
  have hp3 : 3 ≤ p := by
    rcases eq_or_lt_of_le hp.two_le with rfl | hgt
    · exact False.elim (Nat.not_odd_iff_even.mpr even_two hodd)
    · omega
  let k := B - 1
  have hk_ne : k ≠ 0 := by omega
  have hB_eq : B = k + 1 := by omega
  let e := padicValNat p k
  have he1 : 1 ≤ e := (dvd_iff_one_le_padicValNat hp hk_ne).mp (by simpa [k] using hdvd)
  have hpe_dvd : p ^ e ∣ k := (pow_dvd_iff_le_multiplicity hp hk_ne).mpr le_rfl
  have hbinom : B ^ p - 1 = p * k + ∑ i ∈ Finset.Ico 2 (p + 1), k ^ i * p.choose i := by
    have hexp := add_pow k 1 p
    simp only [one_pow, mul_one, Nat.cast_id] at hexp
    have hsplit : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hB_eq, hexp, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right]
    rw [mul_comm k p]; omega
  have hdvd_tail : p ^ (e + 2) ∣ ∑ i ∈ Finset.Ico 2 (p + 1), k ^ i * p.choose i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rcases eq_or_lt_of_le (by omega : i ≤ p) with hi_eq | hilt
    · subst i; rw [Nat.choose_self, mul_one]
      exact dvd_trans (pow_dvd_pow p (by nlinarith : e + 2 ≤ e * p))
        (pow_mul p e p ▸ pow_dvd_pow_of_dvd hpe_dvd p)
    · have hp_ch : p ∣ p.choose i := by
        have hnot_fac : ∀ m < p, ¬ p ∣ m.factorial := fun m ↦ by
          induction m with
          | zero => exact fun _ ↦ hp.not_dvd_one
          | succ m ih =>
            intro hlt hd; rw [Nat.factorial_succ] at hd
            exact (hp.dvd_mul.mp hd).elim (Nat.not_dvd_of_pos_of_lt (by omega) hlt) (ih (by omega))
        have hfac : p ∣ p.choose i * i.factorial * (p - i).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hilt.le]
          exact Nat.dvd_factorial hp.pos le_rfl
        exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hfac).resolve_right (hnot_fac _ (by omega)))
          ).resolve_right (hnot_fac _ hilt)
      have hki : p ^ (e * i) ∣ k ^ i := pow_mul p e i ▸ pow_dvd_pow_of_dvd hpe_dvd i
      have hprod : p ^ (e * i + 1) ∣ k ^ i * p.choose i := by
        rw [pow_succ]; exact mul_dvd_mul hki hp_ch
      exact dvd_trans (pow_dvd_pow p (by nlinarith : e + 2 ≤ e * i + 1)) hprod
  have hv_pk : padicValNat p (p * k) = e + 1 := by
    rw [padicValNat_mul_eq hp hp.ne_zero hk_ne, padicValNat_self_eq hp, add_comm]
  rw [hbinom, padicValNat_add_eq_of_pow_succ_dvd hp (mul_ne_zero hp.ne_zero hk_ne)
    (by rwa [hv_pk]), hv_pk]

private theorem padicValNat_pow_prime_pow_sub_one_of_odd {p B : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hB : 2 ≤ B) (hdvd : p ∣ B - 1) (s : ℕ) :
    padicValNat p (B ^ (p ^ s) - 1) = padicValNat p (B - 1) + s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hBs2 : 2 ≤ B ^ (p ^ s) :=
      le_trans hB (Nat.le_self_pow (pow_pos hp.pos s).ne' B)
    have hdvd_s : p ∣ B ^ (p ^ s) - 1 := by
      have hv1 : 1 ≤ padicValNat p (B - 1) :=
        (dvd_iff_one_le_padicValNat hp (by omega : B - 1 ≠ 0)).mp hdvd
      exact (dvd_iff_one_le_padicValNat hp (by omega : B ^ (p ^ s) - 1 ≠ 0)).mpr
        (by rw [ih]; omega)
    rw [pow_succ, pow_mul, padicValNat_pow_prime_sub_one_of_odd hp hodd hBs2 hdvd_s, ih,
      add_assoc]

private theorem padicValNat_pow_prime_pow_sub_self_of_odd {p A r m : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hA : 2 ≤ A) (hr : 1 ≤ r) (hm1 : 1 ≤ m)
    (hm : padicValNat p (A - 1) = m) :
    padicValNat p (A ^ (p ^ r) - A) = m := by
  have hdvd_A1 : p ∣ A - 1 :=
    (dvd_iff_one_le_padicValNat hp (by omega : A - 1 ≠ 0)).mpr (by omega)
  have hlte_eq : padicValNat p (A ^ (p ^ r) - 1) = m + r := by
    rw [padicValNat_pow_prime_pow_sub_one_of_odd hp hodd hA hdvd_A1 r, hm]
  have hN2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  exact padicValNat_sub_self_eq_of_lt hp hA hN2 hm (by rw [hlte_eq]; omega)

private theorem mod_four_eq_three_of_padicValNat_two_sub_one_eq_one {A : ℕ} (hA : 2 ≤ A)
    (hv : padicValNat 2 (A - 1) = 1) : A % 4 = 3 := by
  have hA1_ne : A - 1 ≠ 0 := by omega
  have hdvd2 : 2 ∣ A - 1 := (dvd_iff_one_le_padicValNat Nat.prime_two hA1_ne).mpr hv.ge
  have hndvd4 : ¬ (4 ∣ A - 1) := by
    intro h4
    have h4' : 2 ^ 2 ∣ A - 1 := h4
    have h2 : 2 ≤ padicValNat 2 (A - 1) :=
      (pow_dvd_iff_le_multiplicity Nat.prime_two hA1_ne).mp h4'
    omega
  omega

private theorem padicValNat_pow_two_pow_sub_self {A r : ℕ} (hA : 2 ≤ A) (hr : 1 ≤ r)
    (hv : padicValNat 2 (A - 1) = 1) :
    padicValNat 2 (A ^ (2 ^ r) - A) = 1 := by
  have hmod : A % 4 = 3 := mod_four_eq_three_of_padicValNat_two_sub_one_eq_one hA hv
  have hsq_mod : A ^ 2 ≡ 1 [MOD 4] := by
    change A ^ 2 % 4 = 1 % 4
    rw [sq, Nat.mul_mod, hmod]
  have hpow_mod : A ^ (2 ^ r) ≡ 1 [MOD 4] := by
    rw [← Nat.sub_add_cancel hr, pow_succ', pow_mul]
    simpa using hsq_mod.pow (2 ^ (r - 1))
  have hN2 : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  have hAN_gt : 1 ≤ A ^ (2 ^ r) := Nat.one_le_pow _ A (by omega)
  have h4_dvd : 2 ^ 2 ∣ A ^ (2 ^ r) - 1 :=
    (Nat.modEq_iff_dvd' hAN_gt).mp hpow_mod.symm
  have hv_gt : 2 ≤ padicValNat 2 (A ^ (2 ^ r) - 1) :=
    (pow_dvd_iff_le_multiplicity Nat.prime_two (by
      have : A < A ^ (2 ^ r) := (pow_one A).symm.trans_lt (Nat.pow_lt_pow_right (by omega) hN2)
      omega)).mp h4_dvd
  exact padicValNat_sub_self_eq_of_lt Nat.prime_two hA hN2 hv (by omega)

private theorem le_sub_one_of_lt_of_odd_tame {d p k₁ k₂ : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) (hodd : Odd p) (hlt : k₁ < k₂)
    (hk₁ : p ^ k₁ ∈ exceptionalSet d) (hk₂ : p ^ k₂ ∈ exceptionalSet d) :
    k₁ ≤ padicValNat p (indepCountTorus d p - 1) - 1 := by
  have hp : p.Prime := htame.prime
  have hk₁_pos : 1 ≤ k₁ := ((setOf_pow_mem_exceptionalSet_eq hd p).subset hk₁).1
  let A := indepCountTorus d (p ^ k₁)
  let r := (k₂ - k₁) * d
  let m := padicValNat p (indepCountTorus d p - 1)
  have hm1 : 1 ≤ m := by
    dsimp [m]
    rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos]
    exact one_le_padicValInt_indepCountTorus_prime_sub_one hd hp
  have hA2 : 2 ≤ A := two_le_indepCountTorus (Nat.one_le_pow k₁ p hp.pos)
  have hr1 : 1 ≤ r := Nat.mul_pos (by omega) hd
  have hmA : padicValNat p (A - 1) = m :=
    (isTamePrime_iff_padicValNat.mp htame).2 k₁ hk₁_pos
  have heq_pow : indepCountTorus d (p ^ k₂) = A ^ (p ^ r) :=
    indepCountTorus_prime_pow_eq_pow_of_mem_exceptionalSet hk₁ hk₂ hlt.le
  have hdvd_int := prime_pow_succ_dvd_indepCountTorus_sub hd hp hk₁_pos hlt
  rw [heq_pow] at hdvd_int
  have hAN_gt : A < A ^ (p ^ r) :=
    (pow_one A).symm.trans_lt
      (Nat.pow_lt_pow_right (by omega) (le_trans hp.two_le (Nat.le_self_pow (by omega) p)))
  have hdvd_nat : p ^ (k₁ + 1) ∣ A ^ (p ^ r) - A := by
    have hcast : ((A ^ (p ^ r) : ℕ) : ℤ) - (A : ℤ) = ((A ^ (p ^ r) - A : ℕ) : ℤ) := by omega
    rw [hcast] at hdvd_int
    exact_mod_cast hdvd_int
  have hk₁_le : k₁ + 1 ≤ padicValNat p (A ^ (p ^ r) - A) :=
    (pow_dvd_iff_le_multiplicity hp (by omega : A ^ (p ^ r) - A ≠ 0)).mp hdvd_nat
  rw [padicValNat_pow_prime_pow_sub_self_of_odd hp hodd hA2 hr1 hm1 hmA] at hk₁_le
  omega

private theorem false_of_lt_of_two_pow_mem_exceptionalSet {d k₁ k₂ : ℕ} (hd : 1 ≤ d)
    (hlt : k₁ < k₂) (hk₁ : 2 ^ k₁ ∈ exceptionalSet d) (hk₂ : 2 ^ k₂ ∈ exceptionalSet d) :
    False := by
  have hk₁_pos : 1 ≤ k₁ := ((setOf_pow_mem_exceptionalSet_eq hd 2).subset hk₁).1
  let A := indepCountTorus d (2 ^ k₁)
  let r := (k₂ - k₁) * d
  have hA2 : 2 ≤ A := two_le_indepCountTorus (Nat.one_le_pow k₁ 2 zero_lt_two)
  have hr1 : 1 ≤ r := Nat.mul_pos (by omega) hd
  have hv2 : padicValNat 2 (indepCountTorus d 2 - 1) = 1 := by
    rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat 2 (by decide),
      padicValInt_indepCountTorus_two_sub_one hd]
  have hvA : padicValNat 2 (A - 1) = 1 :=
    ((isTamePrime_iff_padicValNat.mp (isTamePrime_two hd)).2 k₁ hk₁_pos).trans hv2
  have heq_pow : indepCountTorus d (2 ^ k₂) = A ^ (2 ^ r) :=
    indepCountTorus_prime_pow_eq_pow_of_mem_exceptionalSet hk₁ hk₂ hlt.le
  have hdvd_int := prime_pow_succ_dvd_indepCountTorus_sub hd Nat.prime_two hk₁_pos hlt
  rw [heq_pow] at hdvd_int
  have hAN_gt : A < A ^ (2 ^ r) :=
    (pow_one A).symm.trans_lt
      (Nat.pow_lt_pow_right (by omega) (Nat.le_self_pow (by omega) 2))
  have hdvd_nat : 2 ^ (k₁ + 1) ∣ A ^ (2 ^ r) - A := by
    have hcast : ((A ^ (2 ^ r) : ℕ) : ℤ) - (A : ℤ) = ((A ^ (2 ^ r) - A : ℕ) : ℤ) := by omega
    rw [hcast] at hdvd_int
    exact_mod_cast hdvd_int
  have hk₁_le : k₁ + 1 ≤ padicValNat 2 (A ^ (2 ^ r) - A) :=
    (pow_dvd_iff_le_multiplicity Nat.prime_two (by omega : A ^ (2 ^ r) - A ≠ 0)).mp hdvd_nat
  rw [padicValNat_pow_two_pow_sub_self hA2 hr1 hvA] at hk₁_le
  omega

/-- For any tame prime `p` in dimension `d ≥ 1`, if `k₁ < k₂` and `p^{k₁}, p^{k₂} ∈ E_d`, then
`k₁ ≤ ν_p(a_d(p) - 1) - 1`. -/
theorem le_sub_one_of_lt_of_prime_pow_mem_exceptionalSet {d p k₁ k₂ : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) (hlt : k₁ < k₂)
    (hk₁ : p ^ k₁ ∈ exceptionalSet d) (hk₂ : p ^ k₂ ∈ exceptionalSet d) :
    k₁ ≤ padicValNat p (indepCountTorus d p - 1) - 1 := by
  rcases htame.prime.eq_two_or_odd' with rfl | hodd
  · exact False.elim (false_of_lt_of_two_pow_mem_exceptionalSet hd hlt hk₁ hk₂)
  · exact le_sub_one_of_lt_of_odd_tame hd htame hodd hlt hk₁ hk₂

private theorem finite_and_ncard_le_of_lt_bound (S : Set ℕ) {m : ℕ} (hm1 : 1 ≤ m)
    (hpos : ∀ k ∈ S, 1 ≤ k) (hbound : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ < k₂ → k₁ ≤ m - 1) :
    S.Finite ∧ S.ncard ≤ m := by
  let S₁ : Set ℕ := S ∩ Set.Icc 1 (m - 1)
  let S₂ : Set ℕ := {k ∈ S | m ≤ k}
  have hunion : S = S₁ ∪ S₂ := by
    ext k
    simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · intro hk
      have hk1 := hpos k hk
      by_cases h : k ≤ m - 1
      · exact Or.inl ⟨hk, hk1, h⟩
      · exact Or.inr ⟨hk, by omega⟩
    · exact fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1)
  have hS₁_sub : S₁ ⊆ (Finset.Icc 1 (m - 1) : Set ℕ) := by
    intro k hk
    simpa [S₁] using hk.2
  have hS₁_fin : S₁.Finite := (Finset.finite_toSet _).subset hS₁_sub
  have hS₁_card : S₁.ncard ≤ m - 1 := by
    calc S₁.ncard ≤ (Finset.Icc 1 (m - 1) : Set ℕ).ncard := Set.ncard_le_ncard hS₁_sub
      _ = (Finset.Icc 1 (m - 1)).card := Set.ncard_coe_finset _
      _ = m - 1 := by rw [Nat.card_Icc]; omega
  have hS₂_sub : S₂.Subsingleton := by
    intro a ha b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hbound a ha.1 b hb.1 hlt
      have := ha.2
      omega
    · have := hbound b hb.1 a ha.1 hgt
      have := hb.2
      omega
  have hS₂_fin : S₂.Finite := hS₂_sub.finite
  have hS₂_card : S₂.ncard ≤ 1 := ncard_le_one_of_set_subsingleton hS₂_sub
  have hS_fin : S.Finite := by rw [hunion]; exact hS₁_fin.union hS₂_fin
  refine ⟨hS_fin, ?_⟩
  rw [hunion]
  calc (S₁ ∪ S₂).ncard ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
    _ ≤ (m - 1) + 1 := Nat.add_le_add hS₁_card hS₂_card
    _ = m := by omega

/-- For an odd tame prime `p` (`d ≥ 1`), `{k ≥ 1 | p^k ∈ E_d}` is finite. -/
theorem finite_setOf_prime_pow_mem_exceptionalSet_of_odd {d p : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) (hodd : Odd p) :
    {k : ℕ | 1 ≤ k ∧ p ^ k ∈ exceptionalSet d}.Finite := by
  have hp : p.Prime := htame.prime
  have hm1 : 1 ≤ padicValNat p (indepCountTorus d p - 1) := by
    rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos]
    exact one_le_padicValInt_indepCountTorus_prime_sub_one hd hp
  exact (finite_and_ncard_le_of_lt_bound {k : ℕ | 1 ≤ k ∧ p ^ k ∈ exceptionalSet d} hm1
    (fun _ hk ↦ hk.1)
    (fun _ hk₁ _ hk₂ hlt ↦ le_sub_one_of_lt_of_odd_tame hd htame hodd hlt hk₁.2 hk₂.2)).1

/-- For an odd tame prime `p` (`d ≥ 1`), `{k ≥ 1 | p^k ∈ E_d}` has cardinality at most
`ν_p(a_d(p) - 1)`. -/
theorem ncard_setOf_prime_pow_mem_exceptionalSet_le_of_odd {d p : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) (hodd : Odd p) :
    Set.ncard {k : ℕ | 1 ≤ k ∧ p ^ k ∈ exceptionalSet d} ≤
      padicValNat p (indepCountTorus d p - 1) := by
  have hp : p.Prime := htame.prime
  have hm1 : 1 ≤ padicValNat p (indepCountTorus d p - 1) := by
    rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos]
    exact one_le_padicValInt_indepCountTorus_prime_sub_one hd hp
  exact (finite_and_ncard_le_of_lt_bound {k : ℕ | 1 ≤ k ∧ p ^ k ∈ exceptionalSet d} hm1
    (fun _ hk ↦ hk.1)
    (fun _ hk₁ _ hk₂ hlt ↦ le_sub_one_of_lt_of_odd_tame hd htame hodd hlt hk₁.2 hk₂.2)).2

/-- For every `d ≥ 1`, `{k ≥ 1 | 2^k ∈ E_d}` has at most one element (`Set.Subsingleton`). -/
theorem subsingleton_setOf_two_pow_mem_exceptionalSet {d : ℕ} (hd : 1 ≤ d) :
    {k : ℕ | 1 ≤ k ∧ 2 ^ k ∈ exceptionalSet d}.Subsingleton := by
  intro k₁ hk₁ k₂ hk₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact false_of_lt_of_two_pow_mem_exceptionalSet hd hlt hk₁.2 hk₂.2
  · exact false_of_lt_of_two_pow_mem_exceptionalSet hd hgt hk₂.2 hk₁.2

/-- For every `d ≥ 1`, `Set.ncard {k ≥ 1 | 2^k ∈ E_d} ≤ 1`. -/
theorem ncard_setOf_two_pow_mem_exceptionalSet_le_one {d : ℕ} (hd : 1 ≤ d) :
    Set.ncard {k : ℕ | 1 ≤ k ∧ 2 ^ k ∈ exceptionalSet d} ≤ 1 :=
  ncard_le_one_of_set_subsingleton (subsingleton_setOf_two_pow_mem_exceptionalSet hd)

/-- Unified tameness finiteness: for every tame prime `p` (`d ≥ 1`), `{k ≥ 1 | p^k ∈ E_d}` is
finite. -/
theorem finite_setOf_prime_pow_mem_exceptionalSet {d p : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) :
    {k : ℕ | 1 ≤ k ∧ p ^ k ∈ exceptionalSet d}.Finite := by
  rcases htame.prime.eq_two_or_odd' with rfl | hodd
  · exact (subsingleton_setOf_two_pow_mem_exceptionalSet hd).finite
  · exact finite_setOf_prime_pow_mem_exceptionalSet_of_odd hd htame hodd

/-- Unified tameness cardinality bound: for every tame prime `p` (`d ≥ 1`),
`Set.ncard {k ≥ 1 | p^k ∈ E_d} ≤ ν_p(a_d(p) - 1)`. -/
theorem ncard_setOf_prime_pow_mem_exceptionalSet_le {d p : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) :
    Set.ncard {k : ℕ | 1 ≤ k ∧ p ^ k ∈ exceptionalSet d} ≤
      padicValNat p (indepCountTorus d p - 1) := by
  rcases htame.prime.eq_two_or_odd' with rfl | hodd
  · have hv2 : 1 ≤ padicValNat 2 (indepCountTorus d 2 - 1) := by
      rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat 2 (by decide)]
      exact one_le_padicValInt_indepCountTorus_prime_sub_one hd Nat.prime_two
    exact (ncard_setOf_two_pow_mem_exceptionalSet_le_one hd).trans hv2
  · exact ncard_setOf_prime_pow_mem_exceptionalSet_le_of_odd hd htame hodd

/-- For every tame prime `p` (`d ≥ 1`), the set of powers of `p` in `exceptionalSet d` is finite.
-/
theorem finite_range_prime_pow_inter_exceptionalSet {d p : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) :
    (Set.range (fun j : ℕ ↦ p ^ j) ∩ exceptionalSet d).Finite := by
  have heq : Set.range (fun j : ℕ ↦ p ^ j) ∩ exceptionalSet d =
      (fun j : ℕ ↦ p ^ j) '' {k : ℕ | 1 ≤ k ∧ p ^ k ∈ exceptionalSet d} := by
    rw [← setOf_pow_mem_exceptionalSet_eq hd p]
    ext n
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨k, rfl⟩, hn⟩
      exact ⟨k, hn, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, hk⟩
  rw [heq]
  exact (finite_setOf_prime_pow_mem_exceptionalSet hd htame).image _

/-- Positive-exponent image finiteness: for every tame prime `p` (`d ≥ 1`),
`((fun j ↦ p^j) '' Set.Ici 1 ∩ exceptionalSet d)` is finite. -/
theorem finite_image_Ici_prime_pow_inter_exceptionalSet {d p : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) :
    ((fun j : ℕ ↦ p ^ j) '' Set.Ici 1 ∩ exceptionalSet d).Finite :=
  (finite_range_prime_pow_inter_exceptionalSet hd htame).subset fun _ hn ↦
    ⟨Set.image_subset_range _ _ hn.1, hn.2⟩

/-- For every `d ≥ 1`, only finitely many powers of `2` belong to `exceptionalSet d`. -/
theorem finite_range_two_pow_inter_exceptionalSet {d : ℕ} (hd : 1 ≤ d) :
    (Set.range (fun j : ℕ ↦ 2 ^ j) ∩ exceptionalSet d).Finite :=
  finite_range_prime_pow_inter_exceptionalSet hd (isTamePrime_two hd)

/-- For every `d ≥ 1`, `((fun j ↦ 2^j) '' Set.Ici 1 ∩ exceptionalSet d)` is finite. -/
theorem finite_image_Ici_two_pow_inter_exceptionalSet {d : ℕ} (hd : 1 ≤ d) :
    ((fun j : ℕ ↦ 2 ^ j) '' Set.Ici 1 ∩ exceptionalSet d).Finite :=
  finite_image_Ici_prime_pow_inter_exceptionalSet hd (isTamePrime_two hd)

/-! ### 4. Exact Degrees of Prime-Power Radicals over `ℚ` -/

/-- A natural number `A` is an `m`-th power in `ℤ` if and only if it is an `m`-th power in `ℕ`. -/
theorem exists_int_pow_eq_natCast_iff (A m : ℕ) :
    (∃ B : ℤ, B ^ m = (A : ℤ)) ↔ ∃ B : ℕ, B ^ m = A := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B.natAbs, ?_⟩, fun ⟨B, hB⟩ ↦ ⟨B, by exact_mod_cast hB⟩⟩
  rw [← Int.natAbs_pow, hB, Int.natAbs_natCast]

/-- Largest exponent `s` with `0 ≤ s ≤ r` such that `A` is a `p^s`-th power in `ℤ` (equivalently
in `ℕ`). -/
noncomputable def maxPrimePowerRootExp (A p r : ℕ) : ℕ :=
  sSup {s : ℕ | s ≤ r ∧ ∃ B : ℕ, B ^ (p ^ s) = A}

/-- Explicit `sSup` unfolding of `maxPrimePowerRootExp`. -/
theorem maxPrimePowerRootExp_def (A p r : ℕ) :
    maxPrimePowerRootExp A p r = sSup {s : ℕ | s ≤ r ∧ ∃ B : ℕ, B ^ (p ^ s) = A} := by
  unfold maxPrimePowerRootExp; rfl

private theorem maxPrimePowerRootExp_mem (A p r : ℕ) :
    maxPrimePowerRootExp A p r ∈ {s : ℕ | s ≤ r ∧ ∃ B : ℕ, B ^ (p ^ s) = A} :=
  Nat.sSup_mem ⟨0, Nat.zero_le r, A, by simp⟩ ⟨r, fun _ hs ↦ hs.1⟩

/-- Upper bound `maxPrimePowerRootExp A p r ≤ r`. -/
theorem maxPrimePowerRootExp_le (A p r : ℕ) : maxPrimePowerRootExp A p r ≤ r :=
  (maxPrimePowerRootExp_mem A p r).1

/-- Existence of a natural `p^s`-th root `B` with `B ^ (p ^ maxPrimePowerRootExp A p r) = A`. -/
theorem exists_pow_prime_pow_maxPrimePowerRootExp (A p r : ℕ) :
    ∃ B : ℕ, B ^ (p ^ maxPrimePowerRootExp A p r) = A :=
  (maxPrimePowerRootExp_mem A p r).2

/-- Existence of an integer `p^s`-th root `B` with `B ^ (p ^ maxPrimePowerRootExp A p r) = A`. -/
theorem exists_int_pow_prime_pow_maxPrimePowerRootExp (A p r : ℕ) :
    ∃ B : ℤ, B ^ (p ^ maxPrimePowerRootExp A p r) = (A : ℤ) :=
  (exists_int_pow_eq_natCast_iff A _).mpr (exists_pow_prime_pow_maxPrimePowerRootExp A p r)

/-- Maximality of `maxPrimePowerRootExp A p r` among `s ≤ r` with `∃ B : ℕ, B ^ (p ^ s) = A`. -/
theorem le_maxPrimePowerRootExp_of_exists_pow {A p r s : ℕ} (hs : s ≤ r)
    (hpow : ∃ B : ℕ, B ^ (p ^ s) = A) : s ≤ maxPrimePowerRootExp A p r :=
  le_csSup ⟨r, fun _ h ↦ h.1⟩ ⟨hs, hpow⟩

/-- Maximality of `maxPrimePowerRootExp A p r` among `s ≤ r` with `∃ B : ℤ, B ^ (p ^ s) = A`. -/
theorem le_maxPrimePowerRootExp_of_exists_int_pow {A p r s : ℕ} (hs : s ≤ r)
    (hpow : ∃ B : ℤ, B ^ (p ^ s) = (A : ℤ)) : s ≤ maxPrimePowerRootExp A p r :=
  le_maxPrimePowerRootExp_of_exists_pow hs ((exists_int_pow_eq_natCast_iff A _).mp hpow)

/-- `maxPrimePowerRootExp A p r` is the greatest element of
`{s : ℕ | s ≤ r ∧ ∃ B : ℤ, B ^ (p ^ s) = (A : ℤ)}`. -/
theorem isGreatest_maxPrimePowerRootExp (A p r : ℕ) :
    IsGreatest {s : ℕ | s ≤ r ∧ ∃ B : ℤ, B ^ (p ^ s) = (A : ℤ)}
      (maxPrimePowerRootExp A p r) :=
  ⟨⟨maxPrimePowerRootExp_le A p r, exists_int_pow_prime_pow_maxPrimePowerRootExp A p r⟩,
    fun _ hs ↦ le_maxPrimePowerRootExp_of_exists_int_pow hs.1 hs.2⟩

/-- When `maxPrimePowerRootExp A p r < r` and `B ^ (p ^ maxPrimePowerRootExp A p r) = A`, `B` is
not a `p`-th power in `ℕ`. -/
theorem forall_pow_ne_of_lt_maxPrimePowerRootExp {A p r B : ℕ}
    (hlt : maxPrimePowerRootExp A p r < r)
    (hB : B ^ (p ^ maxPrimePowerRootExp A p r) = A) (C : ℕ) : C ^ p ≠ B := fun hC ↦ by
  let s := maxPrimePowerRootExp A p r
  have hpow : C ^ (p ^ (s + 1)) = A := by rw [pow_succ', pow_mul, hC, hB]
  have hle : s + 1 ≤ s := le_maxPrimePowerRootExp_of_exists_pow (by omega : s + 1 ≤ r) ⟨C, hpow⟩
  omega

/-- If `A` is not a `p`-th power in `ℕ`, then `maxPrimePowerRootExp A p r = 0`. -/
theorem maxPrimePowerRootExp_eq_zero_of_forall_pow_ne {A p r : ℕ}
    (hnot : ∀ C : ℕ, C ^ p ≠ A) : maxPrimePowerRootExp A p r = 0 := by
  by_contra hne
  have hs1 : 1 ≤ maxPrimePowerRootExp A p r := by omega
  obtain ⟨B, hB⟩ := exists_pow_prime_pow_maxPrimePowerRootExp A p r
  refine hnot (B ^ (p ^ (maxPrimePowerRootExp A p r - 1))) ?_
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hs1, hB]

private theorem exists_pow_eq_of_forall_prime_dvd_padicValNat {p : ℕ} (hp : p.Prime) :
    ∀ B : ℕ, 1 ≤ B → (∀ ℓ : ℕ, ℓ.Prime → p ∣ padicValNat ℓ B) → ∃ C : ℕ, C ^ p = B := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro hB1 hval
    rcases eq_or_lt_of_le hB1 with rfl | hB2
    · exact ⟨1, one_pow p⟩
    · let ℓ := B.minFac
      have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
      have hv_pos : 1 ≤ padicValNat ℓ B :=
        (dvd_iff_one_le_padicValNat hℓ (by omega : B ≠ 0)).mp (Nat.minFac_dvd B)
      obtain ⟨k, hk⟩ := hval ℓ hℓ
      have hk_pos : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [mul_zero] at hk; omega
        · omega
      have hp_le : p ≤ padicValNat ℓ B := hk ▸ Nat.le_mul_of_pos_right p hk_pos
      obtain ⟨B', hB'⟩ := (pow_dvd_iff_le_multiplicity hℓ (by omega : B ≠ 0)).mpr hp_le
      have hB'_pos : 1 ≤ B' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hB'; omega
      have hB'_lt : B' < B := hB' ▸ lt_mul_of_one_lt_left hB'_pos (one_lt_pow₀ hℓ.one_lt hp.ne_zero)
      have hval' : ∀ q : ℕ, q.Prime → p ∣ padicValNat q B' := fun q hq ↦ by
        have hmul : padicValNat q B = p * padicValNat q ℓ + padicValNat q B' := by
          rw [hB', padicValNat_mul_eq hq (pow_ne_zero p hℓ.ne_zero) (by omega),
            padicValNat_pow_eq hq ℓ p]
        exact (Nat.dvd_add_right (dvd_mul_right p _)).mp (hmul ▸ hval q hq)
      obtain ⟨C', hC'⟩ := ih B' hB'_lt hB'_pos hval'
      exact ⟨ℓ * C', by rw [mul_pow, hC', ← hB']⟩

private theorem exists_prime_not_dvd_padicValNat_of_forall_pow_ne {p B : ℕ} (hp : p.Prime)
    (hB : 2 ≤ B) (hnot : ∀ C : ℕ, C ^ p ≠ B) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ (p ∣ padicValNat ℓ B) := by
  by_contra hall; push Not at hall
  obtain ⟨C, hC⟩ := exists_pow_eq_of_forall_prime_dvd_padicValNat hp B (by omega) hall
  exact hnot C hC

private theorem natDegree_minpoly_rpow_inv_prime_pow_of_forall_pow_ne {B p t : ℕ}
    (hB : 2 ≤ B) (hp : p.Prime) (hnot : ∀ C : ℕ, C ^ p ≠ B) :
    (minpoly ℚ ((B : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ t)))).natDegree = p ^ t := by
  let N := p ^ t
  have hN_pos : 0 < N := pow_pos hp.pos t
  let α : ℝ := (B : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ t))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hα_pow : α ^ N = (B : ℝ) := by
    dsimp [α, N]; rw [one_div, ← Nat.cast_pow]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg B) hN_pos.ne'
  have hint : IsIntegral ℤ α :=
    ⟨X ^ N - C (B : ℤ), monic_X_pow_sub_C _ hN_pos.ne', by simp [hα_pow]⟩
  have hintℚ : IsIntegral ℚ α := hint.tower_top
  let g : ℤ[X] := minpoly ℤ α
  let P : ℚ[X] := minpoly ℚ α
  let m : ℕ := P.natDegree
  have hP_map : P = g.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hm_pos : 0 < m := minpoly.natDegree_pos hintℚ
  have hP_dvd : P ∣ X ^ N - C (B : ℚ) := minpoly.dvd ℚ α (by simp [hα_pow])
  have hm_le : m ≤ N := by
    have hmonic : (X ^ N - C (B : ℚ)).Monic := monic_X_pow_sub_C _ hN_pos.ne'
    calc m ≤ (X ^ N - C (B : ℚ)).natDegree :=
          Polynomial.natDegree_le_of_dvd hP_dvd hmonic.ne_zero
      _ = N := Polynomial.natDegree_X_pow_sub_C (a := (B : ℚ))
  let f : ℂ[X] := P.map (algebraMap ℚ ℂ)
  have hf_monic : f.Monic := (minpoly.monic hintℚ).map (algebraMap ℚ ℂ)
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hf_card : f.roots.card = m := by
    rw [← hsplits.natDegree_eq_card_roots, Polynomial.natDegree_map]
  have hroot_norm : ∀ z ∈ f.roots, ‖z‖ = α := fun z hz ↦ by
    have hz_aroots : z ∈ P.aroots ℂ := by rwa [Polynomial.aroots_def]
    have hz_eval : Polynomial.aeval z (X ^ N - C (B : ℚ)) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hP_dvd (Polynomial.mem_aroots.mp hz_aroots).2
    have hz_pow : z ^ N = (B : ℂ) := by simpa [sub_eq_zero] using hz_eval
    have hnorm_pow : ‖z‖ ^ N = α ^ N := by
      rw [← norm_pow, hz_pow, Complex.norm_natCast, hα_pow]
    exact (pow_left_inj₀ (norm_nonneg z) hα_pos.le hN_pos.ne').mp hnorm_pow
  have hprod_norm : (f.roots.map norm).prod = α ^ m := by
    rw [Multiset.map_congr rfl hroot_norm, Multiset.map_const', hf_card, Multiset.prod_replicate]
  have hc0_norm : ‖f.coeff 0‖ = ((g.coeff 0).natAbs : ℝ) := by
    have hc0_eq : f.coeff 0 = ((g.coeff 0 : ℤ) : ℂ) := by
      dsimp [f]; rw [hP_map, Polynomial.map_map]; simp
    rw [hc0_eq, Complex.norm_intCast]
    rcases Int.natAbs_eq (g.coeff 0) with h | h <;>
      { have hR : ((g.coeff 0 : ℤ) : ℝ) = _ := congr_arg (Int.cast (R := ℝ)) h
        rw [hR]; simp }
  have hc0_eq_prod : ((g.coeff 0).natAbs : ℝ) = α ^ m := by
    rw [← hc0_norm, hsplits.coeff_zero_eq_prod_roots_of_monic hf_monic, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, Multiset.norm_prod, hprod_norm]
  have hc0_pow : (g.coeff 0).natAbs ^ N = B ^ m := by
    apply Nat.cast_injective (R := ℝ)
    calc (((g.coeff 0).natAbs ^ N : ℕ) : ℝ)
        = ((g.coeff 0).natAbs : ℝ) ^ N := by push_cast; rfl
      _ = (α ^ m) ^ N := by rw [hc0_eq_prod]
      _ = (α ^ N) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (B : ℝ) ^ m := by rw [hα_pow]
      _ = ((B ^ m : ℕ) : ℝ) := by push_cast; rfl
  obtain ⟨ℓ, hℓ, hnot_dvd⟩ := exists_prime_not_dvd_padicValNat_of_forall_pow_ne hp hB hnot
  have hval_eq : N * padicValNat ℓ (g.coeff 0).natAbs = m * padicValNat ℓ B := by
    rw [← padicValNat_pow_eq hℓ (g.coeff 0).natAbs N, hc0_pow, padicValNat_pow_eq hℓ B m]
  have hdvd_mul : N ∣ padicValNat ℓ B * m := ⟨padicValNat ℓ (g.coeff 0).natAbs, by linarith⟩
  have hcop : N.Coprime (padicValNat ℓ B) :=
    (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left t
  exact le_antisymm hm_le (Nat.le_of_dvd hm_pos (hcop.dvd_of_dvd_mul_left hdvd_mul))

/-- Exact radical degree over `ℚ`: for an integer `A ≥ 2`, prime `p`, and `r : ℕ`, if `s` is
`maxPrimePowerRootExp A p r`, then `(minpoly ℚ (A^{1 / p^r})).natDegree = p ^ (r - s)`. -/
theorem natDegree_minpoly_rpow_inv_prime_pow {A p : ℕ} (hA : 2 ≤ A) (hp : p.Prime) (r : ℕ) :
    (minpoly ℚ ((A : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ r)))).natDegree =
      p ^ (r - maxPrimePowerRootExp A p r) := by
  let s := maxPrimePowerRootExp A p r
  have hs_le : s ≤ r := maxPrimePowerRootExp_le A p r
  obtain ⟨B, hB⟩ := exists_pow_prime_pow_maxPrimePowerRootExp A p r
  have hB2 : 2 ≤ B := by
    by_contra hlt2; interval_cases B
    · rw [zero_pow (pow_pos hp.pos s).ne'] at hB; omega
    · rw [one_pow] at hB; omega
  have hrpow_eq : (A : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ r)) =
      (B : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ (r - s))) := by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [← hB, Nat.cast_pow, ← Real.rpow_natCast (B : ℝ) (p ^ s),
      ← Real.rpow_mul (Nat.cast_nonneg B), Nat.cast_pow]
    congr 1
    have hsplit : (p : ℝ) ^ r = (p : ℝ) ^ s * (p : ℝ) ^ (r - s) := by
      rw [← pow_add, Nat.add_sub_of_le hs_le]
    rw [hsplit]
    field_simp [pow_ne_zero s hp_ne, pow_ne_zero (r - s) hp_ne]
  change (minpoly ℚ ((A : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ r)))).natDegree = p ^ (r - s)
  rw [hrpow_eq]
  rcases eq_or_lt_of_le hs_le with hsr | hlt
  · rw [hsr, Nat.sub_self, pow_zero, one_div, inv_one, Real.rpow_one]
    have halg : ((B : ℝ)) = algebraMap ℚ ℝ (B : ℚ) := by simp
    rw [halg, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C, pow_zero]
  · exact natDegree_minpoly_rpow_inv_prime_pow_of_forall_pow_ne hB2 hp
      (forall_pow_ne_of_lt_maxPrimePowerRootExp hlt hB)

/-- Field-extension formulation of the prime-power radical degree formula:
`[ℚ(A^{1 / p^r}) : ℚ] = p ^ (r - maxPrimePowerRootExp A p r)` for `A ≥ 2` and `p` prime. -/
theorem finrank_adjoin_rpow_inv_prime_pow {A p : ℕ} (hA : 2 ≤ A) (hp : p.Prime) (r : ℕ) :
    Module.finrank ℚ ℚ⟮(A : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ r))⟯ =
      p ^ (r - maxPrimePowerRootExp A p r) := by
  let α : ℝ := (A : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ r))
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hint : IsIntegral ℚ α := by
    refine ⟨X ^ (p ^ r) - C (A : ℚ), monic_X_pow_sub_C _ hpr_pos.ne', ?_⟩
    have hpow : α ^ (p ^ r) = (A : ℝ) := by
      dsimp [α]
      rw [one_div, ← Nat.cast_pow]
      exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg A) hpr_pos.ne'
    simp [hpow]
  rw [IntermediateField.adjoin.finrank hint]
  exact natDegree_minpoly_rpow_inv_prime_pow hA hp r

/-- Specialization to normalized torus roots `γ_{p^k} = a_d(p^k)^{1 / p^{kd}}`:
`deg_ℚ(γ_{p^k}) = p ^ (k * d - maxPrimePowerRootExp (a_d(p^k)) p (k * d))`. -/
theorem natDegree_minpoly_torusRoot_prime_pow (d : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (minpoly ℚ (torusRoot d (p ^ k))).natDegree =
      p ^ (k * d - maxPrimePowerRootExp (indepCountTorus d (p ^ k)) p (k * d)) := by
  have hA : 2 ≤ indepCountTorus d (p ^ k) :=
    two_le_indepCountTorus (Nat.one_le_pow k p hp.pos)
  have hroot : torusRoot d (p ^ k) =
      (indepCountTorus d (p ^ k) : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ (k * d))) := by
    rw [torusRoot_def, Nat.cast_pow, ← pow_mul]
  rw [hroot]
  exact natDegree_minpoly_rpow_inv_prime_pow hA hp (k * d)

/-- Field-extension formulation for normalized torus roots `γ_{p^k}`:
`[ℚ(γ_{p^k}) : ℚ] = p ^ (k * d - maxPrimePowerRootExp (a_d(p^k)) p (k * d))`. -/
theorem finrank_adjoin_torusRoot_prime_pow (d : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Module.finrank ℚ ℚ⟮torusRoot d (p ^ k)⟯ =
      p ^ (k * d - maxPrimePowerRootExp (indepCountTorus d (p ^ k)) p (k * d)) := by
  have hA : 2 ≤ indepCountTorus d (p ^ k) :=
    two_le_indepCountTorus (Nat.one_le_pow k p hp.pos)
  have hroot : torusRoot d (p ^ k) =
      (indepCountTorus d (p ^ k) : ℝ) ^ ((1 : ℝ) / ((p : ℝ) ^ (k * d))) := by
    rw [torusRoot_def, Nat.cast_pow, ← pow_mul]
  rw [hroot]
  exact finrank_adjoin_rpow_inv_prime_pow hA hp (k * d)

/-! ### 5. Radical Degrees at `p = 2, 3` and Odd Tame Primes -/

/-- For every `d ≥ 1` and `k ≥ 1`, `a_d(2^k) ≡ 3 (mod 4)`. -/
theorem indepCountTorus_two_pow_modEq {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    indepCountTorus d (2 ^ k) ≡ 3 [MOD 4] := by
  have hA2 : 2 ≤ indepCountTorus d (2 ^ k) :=
    two_le_indepCountTorus (Nat.one_le_pow k 2 zero_lt_two)
  have hv2 : padicValNat 2 (indepCountTorus d 2 - 1) = 1 := by
    rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat 2 (by decide),
      padicValInt_indepCountTorus_two_sub_one hd]
  have hv : padicValNat 2 (indepCountTorus d (2 ^ k) - 1) = 1 :=
    ((isTamePrime_iff_padicValNat.mp (isTamePrime_two hd)).2 k hk).trans hv2
  exact mod_four_eq_three_of_padicValNat_two_sub_one_eq_one hA2 hv

/-- For every `d ≥ 1` and `k ≥ 1`, `a_d(2^k)` is not a square in `ℕ`. -/
theorem not_exists_sq_eq_indepCountTorus_two_pow {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (B : ℕ) :
    B ^ 2 ≠ indepCountTorus d (2 ^ k) := by
  intro hB
  have hmod : indepCountTorus d (2 ^ k) % 4 = 3 := indepCountTorus_two_pow_modEq hd hk
  rw [← hB] at hmod
  rcases Nat.even_or_odd B with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    { ring_nf at hmod; omega }

/-- For an odd tame prime `p` (`d ≥ 1`, `k ≥ 1`), the maximal `p^s`-power root exponent of
`a_d(p^k)` satisfies `s + 1 ≤ ν_p(a_d(p) - 1)`. -/
theorem maxPrimePowerRootExp_indepCountTorus_add_one_le {d p k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (htame : IsTamePrime d p) (hodd : Odd p) :
    maxPrimePowerRootExp (indepCountTorus d (p ^ k)) p (k * d) + 1 ≤
      padicValNat p (indepCountTorus d p - 1) := by
  have hp : p.Prime := htame.prime
  have : Fact p.Prime := ⟨hp⟩
  let A := indepCountTorus d (p ^ k)
  let s := maxPrimePowerRootExp A p (k * d)
  obtain ⟨B, hB⟩ := exists_pow_prime_pow_maxPrimePowerRootExp A p (k * d)
  have hA2 : 2 ≤ A := two_le_indepCountTorus (Nat.one_le_pow k p hp.pos)
  have hB2 : 2 ≤ B := by
    by_contra hlt2
    interval_cases B
    · rw [zero_pow (pow_pos hp.pos s).ne'] at hB; omega
    · rw [one_pow] at hB; omega
  have hA_mod : A ≡ 1 [MOD p] := indepCountTorus_prime_pow_modEq_one hd hp hk
  have hpow_zmod : ∀ j : ℕ, (B : ZMod p) ^ (p ^ j) = (B : ZMod p) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_mul, ZMod.pow_card, ih]
  have hA_zmod : (A : ZMod p) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff A 1 p).mpr hA_mod
  have hB_zmod : (B : ZMod p) = 1 := by
    calc (B : ZMod p) = (B : ZMod p) ^ (p ^ s) := (hpow_zmod s).symm
      _ = ((B ^ (p ^ s) : ℕ) : ZMod p) := by push_cast; rfl
      _ = (A : ZMod p) := by rw [hB]
      _ = 1 := hA_zmod
  have hB_mod : B ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff B 1 p).mp (by simpa using hB_zmod)
  have hdvd_B1 : p ∣ B - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ B)).mp hB_mod.symm
  have hlte_eq : padicValNat p (A - 1) = padicValNat p (B - 1) + s := by
    rw [← hB, padicValNat_pow_prime_pow_sub_one_of_odd hp hodd hB2 hdvd_B1 s]
  have hvB1 : 1 ≤ padicValNat p (B - 1) :=
    (dvd_iff_one_le_padicValNat hp (by omega : B - 1 ≠ 0)).mp hdvd_B1
  have htame_eq : padicValNat p (A - 1) = padicValNat p (indepCountTorus d p - 1) :=
    (isTamePrime_iff_padicValNat.mp htame).2 k hk
  change s + 1 ≤ padicValNat p (indepCountTorus d p - 1)
  omega

/-- For every `d ≥ 1` and `k ≥ 1`, `a_d(3^k)` is not a cube in `ℕ`. -/
theorem not_exists_cube_eq_indepCountTorus_three_pow {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (B : ℕ) : B ^ 3 ≠ indepCountTorus d (3 ^ k) := by
  intro hB
  have hs_le := maxPrimePowerRootExp_indepCountTorus_add_one_le hd hk (isTamePrime_three hd)
    (by decide)
  have hv3 : padicValNat 3 (indepCountTorus d 3 - 1) = 1 := by
    rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat 3 (by decide),
      padicValInt_indepCountTorus_three_sub_one hd]
  rw [hv3] at hs_le
  have hkd1 : 1 ≤ k * d := Nat.mul_pos hk hd
  have h1_le_s : 1 ≤ maxPrimePowerRootExp (indepCountTorus d (3 ^ k)) 3 (k * d) :=
    le_maxPrimePowerRootExp_of_exists_pow hkd1 ⟨B, by simpa using hB⟩
  omega

/-- For every `d, k ≥ 1`, `deg_ℚ(γ_{2^k}) = 2^{kd}`. -/
theorem natDegree_minpoly_torusRoot_two_pow {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (minpoly ℚ (torusRoot d (2 ^ k))).natDegree = 2 ^ (k * d) := by
  rw [natDegree_minpoly_torusRoot_prime_pow d Nat.prime_two k,
    maxPrimePowerRootExp_eq_zero_of_forall_pow_ne
      (not_exists_sq_eq_indepCountTorus_two_pow hd hk),
    Nat.sub_zero]

/-- For every `d, k ≥ 1`, `[ℚ(γ_{2^k}) : ℚ] = 2^{kd}`. -/
theorem finrank_adjoin_torusRoot_two_pow {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    Module.finrank ℚ ℚ⟮torusRoot d (2 ^ k)⟯ = 2 ^ (k * d) := by
  rw [finrank_adjoin_torusRoot_prime_pow d Nat.prime_two k,
    maxPrimePowerRootExp_eq_zero_of_forall_pow_ne
      (not_exists_sq_eq_indepCountTorus_two_pow hd hk),
    Nat.sub_zero]

/-- For every `d, k ≥ 1`, `deg_ℚ(γ_{3^k}) = 3^{kd}`. -/
theorem natDegree_minpoly_torusRoot_three_pow {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (minpoly ℚ (torusRoot d (3 ^ k))).natDegree = 3 ^ (k * d) := by
  rw [natDegree_minpoly_torusRoot_prime_pow d Nat.prime_three k,
    maxPrimePowerRootExp_eq_zero_of_forall_pow_ne
      (not_exists_cube_eq_indepCountTorus_three_pow hd hk),
    Nat.sub_zero]

/-- For every `d, k ≥ 1`, `[ℚ(γ_{3^k}) : ℚ] = 3^{kd}`. -/
theorem finrank_adjoin_torusRoot_three_pow {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    Module.finrank ℚ ℚ⟮torusRoot d (3 ^ k)⟯ = 3 ^ (k * d) := by
  rw [finrank_adjoin_torusRoot_prime_pow d Nat.prime_three k,
    maxPrimePowerRootExp_eq_zero_of_forall_pow_ne
      (not_exists_cube_eq_indepCountTorus_three_pow hd hk),
    Nat.sub_zero]

/-- For an odd tame prime `p` (`d, k ≥ 1`),
`p ^ (k * d + 1 - ν_p(a_d(p) - 1)) ≤ deg_ℚ(γ_{p^k})`. -/
theorem pow_le_natDegree_minpoly_torusRoot_of_isTamePrime_of_odd {d p k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (htame : IsTamePrime d p) (hodd : Odd p) :
    p ^ (k * d + 1 - padicValNat p (indepCountTorus d p - 1)) ≤
      (minpoly ℚ (torusRoot d (p ^ k))).natDegree := by
  rw [natDegree_minpoly_torusRoot_prime_pow d htame.prime k]
  have hs := maxPrimePowerRootExp_indepCountTorus_add_one_le hd hk htame hodd
  exact Nat.pow_le_pow_right htame.prime.pos (by omega)

/-- Field-extension formulation of the odd-tame radical degree lower bound:
`p ^ (k * d + 1 - ν_p(a_d(p) - 1)) ≤ [ℚ(γ_{p^k}) : ℚ]`. -/
theorem pow_le_finrank_adjoin_torusRoot_of_isTamePrime_of_odd {d p k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (htame : IsTamePrime d p) (hodd : Odd p) :
    p ^ (k * d + 1 - padicValNat p (indepCountTorus d p - 1)) ≤
      Module.finrank ℚ ℚ⟮torusRoot d (p ^ k)⟯ := by
  rw [finrank_adjoin_torusRoot_prime_pow d htame.prime k]
  have hs := maxPrimePowerRootExp_indepCountTorus_add_one_le hd hk htame hodd
  exact Nat.pow_le_pow_right htame.prime.pos (by omega)

/-- Signed-exponent (`zpow` in `ℝ`, avoiding `ℕ`-subtraction truncation) lower bound: for an odd
tame prime `p` (`d, k ≥ 1`), `p ^ (kd + 1 - ν_p(a_d(p) - 1)) ≤ deg_ℚ(γ_{p^k})`. -/
theorem zpow_le_natDegree_minpoly_torusRoot_of_isTamePrime_of_odd {d p k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (htame : IsTamePrime d p) (hodd : Odd p) :
    (p : ℝ) ^ ((k * d + 1 : ℤ) - padicValInt p ((indepCountTorus d p : ℤ) - 1)) ≤
      ((minpoly ℚ (torusRoot d (p ^ k))).natDegree : ℝ) := by
  have hp : p.Prime := htame.prime
  rw [natDegree_minpoly_torusRoot_prime_pow d hp k,
    padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos]
  let s := maxPrimePowerRootExp (indepCountTorus d (p ^ k)) p (k * d)
  have hs_le : s ≤ k * d := maxPrimePowerRootExp_le _ p (k * d)
  have hs_val := maxPrimePowerRootExp_indepCountTorus_add_one_le hd hk htame hodd
  have hexp : (k * d + 1 : ℤ) - (padicValNat p (indepCountTorus d p - 1) : ℤ) ≤
      ((k * d - s : ℕ) : ℤ) := by
    omega
  calc (p : ℝ) ^ ((k * d + 1 : ℤ) - (padicValNat p (indepCountTorus d p - 1) : ℤ))
      ≤ (p : ℝ) ^ (((k * d - s : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) hexp
    _ = ((p ^ (k * d - s) : ℕ) : ℝ) := by rw [zpow_natCast, Nat.cast_pow]

/-- Signed-exponent (`zpow` in `ℝ`) lower bound on `[ℚ(γ_{p^k}) : ℚ]` for an odd tame prime `p`
(`d, k ≥ 1`). -/
theorem zpow_le_finrank_adjoin_torusRoot_of_isTamePrime_of_odd {d p k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (htame : IsTamePrime d p) (hodd : Odd p) :
    (p : ℝ) ^ ((k * d + 1 : ℤ) - padicValInt p ((indepCountTorus d p : ℤ) - 1)) ≤
      (Module.finrank ℚ ℚ⟮torusRoot d (p ^ k)⟯ : ℝ) := by
  rw [finrank_adjoin_torusRoot_prime_pow d htame.prime k,
    ← natDegree_minpoly_torusRoot_prime_pow d htame.prime k]
  exact zpow_le_natDegree_minpoly_torusRoot_of_isTamePrime_of_odd hd hk htame hodd

/-- When `p` is an odd prime with `ν_p(a_d(p) - 1) = 1` (`d, k ≥ 1`), the radical degree is
maximal: `deg_ℚ(γ_{p^k}) = p^{kd}`. -/
theorem natDegree_minpoly_torusRoot_eq_pow_of_padicValInt_eq_one {d p k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hp : p.Prime) (hodd : Odd p)
    (hv : padicValInt p ((indepCountTorus d p : ℤ) - 1) = 1) :
    (minpoly ℚ (torusRoot d (p ^ k))).natDegree = p ^ (k * d) := by
  have htame : IsTamePrime d p :=
    mem_tamePrimes_iff.mp (isTamePrime_of_padicValInt_eq_one hd hp hv)
  have hs := maxPrimePowerRootExp_indepCountTorus_add_one_le hd hk htame hodd
  have hv_nat : padicValNat p (indepCountTorus d p - 1) = 1 := by
    rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos, hv]
  rw [hv_nat] at hs
  have hs0 : maxPrimePowerRootExp (indepCountTorus d (p ^ k)) p (k * d) = 0 := by omega
  rw [natDegree_minpoly_torusRoot_prime_pow d hp k, hs0, Nat.sub_zero]

/-- Field-extension formulation of maximal radical degree when `ν_p(a_d(p) - 1) = 1`:
`[ℚ(γ_{p^k}) : ℚ] = p^{kd}`. -/
theorem finrank_adjoin_torusRoot_eq_pow_of_padicValInt_eq_one {d p k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hp : p.Prime) (hodd : Odd p)
    (hv : padicValInt p ((indepCountTorus d p : ℤ) - 1) = 1) :
    Module.finrank ℚ ℚ⟮torusRoot d (p ^ k)⟯ = p ^ (k * d) := by
  rw [finrank_adjoin_torusRoot_prime_pow d hp k,
    ← natDegree_minpoly_torusRoot_prime_pow d hp k]
  exact natDegree_minpoly_torusRoot_eq_pow_of_padicValInt_eq_one hd hk hp hodd hv

/-! ### 6. Algebraic Degree of `κ_d` at Exceptional Prime Powers -/

private theorem two_le_natDegree_minpoly_hardCoreConst_of_isIntegral {d : ℕ} (hd : 1 ≤ d)
    (hint : IsIntegral ℤ (hardCoreConst d)) :
    2 ≤ (minpoly ℚ (hardCoreConst d)).natDegree := by
  have hpos : 0 < (minpoly ℚ (hardCoreConst d)).natDegree :=
    minpoly.natDegree_pos hint.tower_top
  by_contra hlt
  have hdeg1 : (minpoly ℚ (hardCoreConst d)).natDegree = 1 := by omega
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp hdeg1
  exact ratCast_ne_hardCoreConst_of_isIntegral hd hint q (by simpa using hq)

private theorem finrank_adjoin_hardCoreConst_eq_natDegree {d : ℕ}
    (hint : IsIntegral ℤ (hardCoreConst d)) :
    Module.finrank ℚ ℚ⟮hardCoreConst d⟯ = (minpoly ℚ (hardCoreConst d)).natDegree :=
  IntermediateField.adjoin.finrank hint.tower_top

/-- Part 1 (`natDegree` form): if `d ≥ 1`, `p` is prime, and `p^k ∈ E_d`, then
`deg_ℚ(κ_d) = p^r` for some `r ≥ 1`. -/
theorem exists_natDegree_minpoly_hardCoreConst_eq_prime_pow {d p k : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hmem : p ^ k ∈ exceptionalSet d) :
    ∃ r : ℕ, 1 ≤ r ∧ (minpoly ℚ (hardCoreConst d)).natDegree = p ^ r := by
  have hroot : torusRoot d (p ^ k) = hardCoreConst d :=
    ((mem_exceptionalSet_iff_torusRoot_eq hd).mp hmem).2
  have hint : IsIntegral ℤ (hardCoreConst d) := isIntegral_hardCoreConst_of_mem hmem
  have hge2 : 2 ≤ (minpoly ℚ (hardCoreConst d)).natDegree :=
    two_le_natDegree_minpoly_hardCoreConst_of_isIntegral hd hint
  let r := k * d - maxPrimePowerRootExp (indepCountTorus d (p ^ k)) p (k * d)
  have hdeg : (minpoly ℚ (hardCoreConst d)).natDegree = p ^ r := by
    rw [← hroot]
    exact natDegree_minpoly_torusRoot_prime_pow d hp k
  refine ⟨r, ?_, hdeg⟩
  rcases eq_or_ne r 0 with hr0 | hr_pos
  · rw [hr0, pow_zero] at hdeg; omega
  · omega

/-- Part 1 (`finrank` form): if `d ≥ 1`, `p` is prime, and `p^k ∈ E_d`, then
`[ℚ(κ_d) : ℚ] = p^r` for some `r ≥ 1`. -/
theorem exists_finrank_adjoin_hardCoreConst_eq_prime_pow {d p k : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hmem : p ^ k ∈ exceptionalSet d) :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℚ ℚ⟮hardCoreConst d⟯ = p ^ r := by
  rw [finrank_adjoin_hardCoreConst_eq_natDegree (isIntegral_hardCoreConst_of_mem hmem)]
  exact exists_natDegree_minpoly_hardCoreConst_eq_prime_pow hd hp hmem

/-- If `d ≥ 1`, `p` is prime, and `p^k ∈ E_d`, then `deg_ℚ(κ_d)` is a prime power. -/
theorem isPrimePow_natDegree_minpoly_hardCoreConst {d p k : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hmem : p ^ k ∈ exceptionalSet d) :
    IsPrimePow (minpoly ℚ (hardCoreConst d)).natDegree := by
  obtain ⟨r, hr, hdeg⟩ := exists_natDegree_minpoly_hardCoreConst_eq_prime_pow hd hp hmem
  rw [hdeg]
  exact hp.isPrimePow.pow (by omega)

/-- If `d ≥ 1`, `p` is prime, and `p^k ∈ E_d`, then `[ℚ(κ_d) : ℚ]` is a prime power. -/
theorem isPrimePow_finrank_adjoin_hardCoreConst {d p k : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hmem : p ^ k ∈ exceptionalSet d) :
    IsPrimePow (Module.finrank ℚ ℚ⟮hardCoreConst d⟯) := by
  rw [finrank_adjoin_hardCoreConst_eq_natDegree (isIntegral_hardCoreConst_of_mem hmem)]
  exact isPrimePow_natDegree_minpoly_hardCoreConst hd hp hmem

/-- Part 2 (`natDegree` form): if `d ≥ 1`, `p` is an odd tame prime, and `p^k ∈ E_d`, then
`deg_ℚ(κ_d) = p^r` for some `r ≥ 1` satisfying `r ≤ kd ≤ r + ν_p(a_d(p) - 1) - 1`. -/
theorem exists_natDegree_minpoly_hardCoreConst_bounds_of_isTamePrime_of_odd {d p k : ℕ}
    (hd : 1 ≤ d) (htame : IsTamePrime d p) (hodd : Odd p)
    (hmem : p ^ k ∈ exceptionalSet d) :
    ∃ r : ℕ, 1 ≤ r ∧ (minpoly ℚ (hardCoreConst d)).natDegree = p ^ r ∧
      r ≤ k * d ∧ k * d ≤ r + padicValNat p (indepCountTorus d p - 1) - 1 := by
  have hp : p.Prime := htame.prime
  have hk : 1 ≤ k := ((setOf_pow_mem_exceptionalSet_eq hd p).subset hmem).1
  have hroot : torusRoot d (p ^ k) = hardCoreConst d :=
    ((mem_exceptionalSet_iff_torusRoot_eq hd).mp hmem).2
  have hint : IsIntegral ℤ (hardCoreConst d) := isIntegral_hardCoreConst_of_mem hmem
  have hge2 : 2 ≤ (minpoly ℚ (hardCoreConst d)).natDegree :=
    two_le_natDegree_minpoly_hardCoreConst_of_isIntegral hd hint
  let s := maxPrimePowerRootExp (indepCountTorus d (p ^ k)) p (k * d)
  have hs_le : s ≤ k * d := maxPrimePowerRootExp_le _ p (k * d)
  have hs_val := maxPrimePowerRootExp_indepCountTorus_add_one_le hd hk htame hodd
  let r := k * d - s
  have hdeg : (minpoly ℚ (hardCoreConst d)).natDegree = p ^ r := by
    rw [← hroot]
    exact natDegree_minpoly_torusRoot_prime_pow d hp k
  have hr1 : 1 ≤ r := by
    rcases eq_or_ne r 0 with hr0 | hr_pos
    · rw [hr0, pow_zero] at hdeg; omega
    · omega
  refine ⟨r, hr1, hdeg, Nat.sub_le _ _, ?_⟩
  change k * d ≤ (k * d - s) + padicValNat p (indepCountTorus d p - 1) - 1
  omega

/-- Part 2 (`finrank` form): if `d ≥ 1`, `p` is an odd tame prime, and `p^k ∈ E_d`, then
`[ℚ(κ_d) : ℚ] = p^r` for some `r ≥ 1` satisfying `r ≤ kd ≤ r + ν_p(a_d(p) - 1) - 1`. -/
theorem exists_finrank_adjoin_hardCoreConst_bounds_of_isTamePrime_of_odd {d p k : ℕ}
    (hd : 1 ≤ d) (htame : IsTamePrime d p) (hodd : Odd p)
    (hmem : p ^ k ∈ exceptionalSet d) :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℚ ℚ⟮hardCoreConst d⟯ = p ^ r ∧
      r ≤ k * d ∧ k * d ≤ r + padicValNat p (indepCountTorus d p - 1) - 1 := by
  rw [finrank_adjoin_hardCoreConst_eq_natDegree (isIntegral_hardCoreConst_of_mem hmem)]
  exact exists_natDegree_minpoly_hardCoreConst_bounds_of_isTamePrime_of_odd hd htame hodd hmem

/-- Strengthened cardinality bound for odd tame primes (`d ≥ 1`):
`|{j : ℕ | p^j ∈ E_d}| ≤ ⌊(ν_p(a_d(p) - 1) - 1) / d⌋ + 1`. -/
theorem ncard_setOf_pow_mem_exceptionalSet_le_div_add_one {d p : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) (hodd : Odd p) :
    Set.ncard {j : ℕ | p ^ j ∈ exceptionalSet d} ≤
      (padicValNat p (indepCountTorus d p - 1) - 1) / d + 1 := by
  let S := {j : ℕ | p ^ j ∈ exceptionalSet d}
  rcases S.eq_empty_or_nonempty with h0 | hne
  · change S.ncard ≤ _
    rw [h0, Set.ncard_empty]
    exact Nat.zero_le _
  · have hp : p.Prime := htame.prime
    let k₀ := sInf S
    have hk₀_mem : k₀ ∈ S := Nat.sInf_mem hne
    obtain ⟨r, _, hdeg₀, hr_le₀, _⟩ :=
      exists_natDegree_minpoly_hardCoreConst_bounds_of_isTamePrime_of_odd hd htame hodd hk₀_mem
    let m := padicValNat p (indepCountTorus d p - 1)
    let q := (m - 1) / d
    have hsub : S ⊆ (Finset.Icc k₀ (k₀ + q) : Set ℕ) := by
      intro j hj
      have hj_ge : k₀ ≤ j := Nat.sInf_le hj
      obtain ⟨r', _, hdeg', _, hkd_le'⟩ :=
        exists_natDegree_minpoly_hardCoreConst_bounds_of_isTamePrime_of_odd hd htame hodd hj
      have hr_eq : r' = r :=
        Nat.pow_right_injective hp.two_le (hdeg'.symm.trans hdeg₀)
      rw [hr_eq] at hkd_le'
      have hdiff_mul : (j - k₀) * d ≤ m - 1 := by
        rw [Nat.sub_mul]
        change j * d ≤ r + m - 1 at hkd_le'
        omega
      have hdiff_le : j - k₀ ≤ q := (Nat.le_div_iff_mul_le hd).mpr hdiff_mul
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨hj_ge, by omega⟩
    calc S.ncard ≤ (Finset.Icc k₀ (k₀ + q) : Set ℕ).ncard := Set.ncard_le_ncard hsub
      _ = (Finset.Icc k₀ (k₀ + q)).card := Set.ncard_coe_finset _
      _ = q + 1 := by rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left]

/-- Rational-floor formulation of the odd-tame cardinality bound (`d ≥ 1`):
`(Set.ncard {j : ℕ | p^j ∈ E_d} : ℤ) ≤ ⌊((ν_p(a_d(p) - 1) - 1 : ℚ) / d)⌋ + 1`. -/
theorem natCast_ncard_setOf_pow_mem_exceptionalSet_le_floor_add_one {d p : ℕ} (hd : 1 ≤ d)
    (htame : IsTamePrime d p) (hodd : Odd p) :
    (Set.ncard {j : ℕ | p ^ j ∈ exceptionalSet d} : ℤ) ≤
      ⌊((padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℚ) - 1) / (d : ℚ)⌋ + 1 := by
  have hp : p.Prime := htame.prime
  have hm1 : 1 ≤ padicValNat p (indepCountTorus d p - 1) := by
    rw [← padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos]
    exact one_le_padicValInt_indepCountTorus_prime_sub_one hd hp
  have hnat := ncard_setOf_pow_mem_exceptionalSet_le_div_add_one hd htame hodd
  rw [padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos]
  let a : ℕ := padicValNat p (indepCountTorus d p - 1) - 1
  have hsub : ((padicValNat p (indepCountTorus d p - 1) : ℚ) - 1) = (a : ℚ) := by
    dsimp [a]
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hsub, Rat.floor_natCast_div_natCast]
  exact_mod_cast hnat

/-- Part 3 (`natDegree` form): if `d ≥ 1`, `p = 2` or `p = 3`, and `p^k ∈ E_d`, then
`deg_ℚ(κ_d) = p^{kd}`. -/
theorem natDegree_minpoly_hardCoreConst_eq_pow_of_two_or_three {d p k : ℕ} (hd : 1 ≤ d)
    (hp23 : p = 2 ∨ p = 3) (hmem : p ^ k ∈ exceptionalSet d) :
    (minpoly ℚ (hardCoreConst d)).natDegree = p ^ (k * d) := by
  have hk : 1 ≤ k := ((setOf_pow_mem_exceptionalSet_eq hd p).subset hmem).1
  have hroot : torusRoot d (p ^ k) = hardCoreConst d :=
    ((mem_exceptionalSet_iff_torusRoot_eq hd).mp hmem).2
  rw [← hroot]
  rcases hp23 with rfl | rfl
  · exact natDegree_minpoly_torusRoot_two_pow hd hk
  · exact natDegree_minpoly_torusRoot_three_pow hd hk

/-- Part 3 (`finrank` form): if `d ≥ 1`, `p = 2` or `p = 3`, and `p^k ∈ E_d`, then
`[ℚ(κ_d) : ℚ] = p^{kd}`. -/
theorem finrank_adjoin_hardCoreConst_eq_pow_of_two_or_three {d p k : ℕ} (hd : 1 ≤ d)
    (hp23 : p = 2 ∨ p = 3) (hmem : p ^ k ∈ exceptionalSet d) :
    Module.finrank ℚ ℚ⟮hardCoreConst d⟯ = p ^ (k * d) := by
  rw [finrank_adjoin_hardCoreConst_eq_natDegree (isIntegral_hardCoreConst_of_mem hmem)]
  exact natDegree_minpoly_hardCoreConst_eq_pow_of_two_or_three hd hp23 hmem

/-- Part 3 uniqueness: if `d ≥ 1`, `p = 2` or `p = 3`, and `p^k ∈ E_d`, then `{j | p^j ∈ E_d}`
is the singleton `{k}`. -/
theorem setOf_pow_mem_exceptionalSet_eq_singleton_of_two_or_three {d p k : ℕ} (hd : 1 ≤ d)
    (hp23 : p = 2 ∨ p = 3) (hmem : p ^ k ∈ exceptionalSet d) :
    {j : ℕ | p ^ j ∈ exceptionalSet d} = {k} := by
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hj ↦ ?_, fun hjk ↦ hjk ▸ hmem⟩
  have hdeg_j := natDegree_minpoly_hardCoreConst_eq_pow_of_two_or_three hd hp23 hj
  have hdeg_k := natDegree_minpoly_hardCoreConst_eq_pow_of_two_or_three hd hp23 hmem
  have hp2 : 2 ≤ p := by rcases hp23 with rfl | rfl <;> omega
  have hmul : j * d = k * d := Nat.pow_right_injective hp2 (hdeg_j.symm.trans hdeg_k)
  exact Nat.eq_of_mul_eq_mul_right hd hmul

/-- For `d ≥ 1` and `p = 2` or `p = 3`, at most one exponent `j` satisfies `p^j ∈ E_d`. -/
theorem subsingleton_setOf_pow_mem_exceptionalSet_of_two_or_three {d p : ℕ} (hd : 1 ≤ d)
    (hp23 : p = 2 ∨ p = 3) :
    {j : ℕ | p ^ j ∈ exceptionalSet d}.Subsingleton := by
  intro j₁ hj₁ j₂ hj₂
  have hsing := setOf_pow_mem_exceptionalSet_eq_singleton_of_two_or_three hd hp23 hj₂
  exact Set.mem_singleton_iff.mp (hsing ▸ hj₁)

/-- For `d ≥ 1` and `p = 2` or `p = 3`, at most one power of `p` belongs to `exceptionalSet d`. -/
theorem subsingleton_range_pow_inter_exceptionalSet_of_two_or_three {d p : ℕ} (hd : 1 ≤ d)
    (hp23 : p = 2 ∨ p = 3) :
    (Set.range (fun j : ℕ ↦ p ^ j) ∩ exceptionalSet d).Subsingleton := by
  rintro _ ⟨⟨j₁, rfl⟩, hj₁⟩ _ ⟨⟨j₂, rfl⟩, hj₂⟩
  rw [subsingleton_setOf_pow_mem_exceptionalSet_of_two_or_three hd hp23 hj₁ hj₂]

/-- For `d ≥ 1` and `p = 2` or `p = 3`, `Set.ncard {j | p^j ∈ E_d} ≤ 1`. -/
theorem ncard_setOf_pow_mem_exceptionalSet_le_one_of_two_or_three {d p : ℕ} (hd : 1 ≤ d)
    (hp23 : p = 2 ∨ p = 3) :
    Set.ncard {j : ℕ | p ^ j ∈ exceptionalSet d} ≤ 1 :=
  ncard_le_one_of_set_subsingleton
    (subsingleton_setOf_pow_mem_exceptionalSet_of_two_or_three hd hp23)

/-- If `d ≥ 1` and `deg_ℚ(κ_d)` is not a prime power, then no prime power `p^k` belongs to `E_d`.
-/
theorem prime_pow_notMem_exceptionalSet_of_not_isPrimePow_natDegree {d p k : ℕ} (hd : 1 ≤ d)
    (hnot : ¬ IsPrimePow (minpoly ℚ (hardCoreConst d)).natDegree) (hp : p.Prime) :
    p ^ k ∉ exceptionalSet d :=
  fun hmem ↦ hnot (isPrimePow_natDegree_minpoly_hardCoreConst hd hp hmem)

/-- If `d ≥ 1` and `deg_ℚ(κ_d)` is not a prime power, then `exceptionalSet d` contains no prime
power (`∀ n ∈ E_d, ¬ IsPrimePow n`). -/
theorem not_isPrimePow_of_mem_exceptionalSet_of_not_isPrimePow_natDegree {d n : ℕ} (hd : 1 ≤ d)
    (hnot : ¬ IsPrimePow (minpoly ℚ (hardCoreConst d)).natDegree)
    (hn : n ∈ exceptionalSet d) :
    ¬ IsPrimePow n := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, k, hp, _, rfl⟩
  exact prime_pow_notMem_exceptionalSet_of_not_isPrimePow_natDegree hd hnot hp hn

/-- Field-extension formulation: if `d ≥ 1` and `[ℚ(κ_d) : ℚ]` is not a prime power, then no
prime power `p^k` belongs to `E_d`. -/
theorem prime_pow_notMem_exceptionalSet_of_not_isPrimePow_finrank {d p k : ℕ} (hd : 1 ≤ d)
    (hnot : ¬ IsPrimePow (Module.finrank ℚ ℚ⟮hardCoreConst d⟯)) (hp : p.Prime) :
    p ^ k ∉ exceptionalSet d :=
  fun hmem ↦ hnot (isPrimePow_finrank_adjoin_hardCoreConst hd hp hmem)

/-- Field-extension formulation: if `d ≥ 1` and `[ℚ(κ_d) : ℚ]` is not a prime power, then
`exceptionalSet d` contains no prime power (`∀ n ∈ E_d, ¬ IsPrimePow n`). -/
theorem not_isPrimePow_of_mem_exceptionalSet_of_not_isPrimePow_finrank {d n : ℕ} (hd : 1 ≤ d)
    (hnot : ¬ IsPrimePow (Module.finrank ℚ ℚ⟮hardCoreConst d⟯))
    (hn : n ∈ exceptionalSet d) :
    ¬ IsPrimePow n := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, k, hp, _, rfl⟩
  exact prime_pow_notMem_exceptionalSet_of_not_isPrimePow_finrank hd hnot hp hn

end Papers.arxiv_2608_28332
