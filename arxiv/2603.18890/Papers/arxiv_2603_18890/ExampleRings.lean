module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bennis, A. Bouziri, S. D. Kumar, T.
   Singh, "On the $S$-version of some special elements in commutative rings", arXiv:2603.18890v1,
   https://arxiv.org/abs/2603.18890. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases

/-!
# Concrete Ring Constructions and Preliminaries for `arXiv:2603.18890v1`

This module constructs the concrete rings, multiplicative subsets, and structural algebraic
lemmas underlying the separating counterexamples in D. Bennis, A. Bouziri, S. D. Kumar, and
T. Singh, *On the $S$-version of some special elements in commutative rings*
(`arXiv:2603.18890v1`).

## Main declarations

- `Papers.arxiv_2603_18890.trivSqZeroExtSubmonoid`,
  `Papers.arxiv_2603_18890.exists_mul_eq_zero_of_isNilpotent_of_isReduced_localization`,
  `Papers.arxiv_2603_18890.trivSqZeroExt_nilpotent_sAnnihilated`,
  `Papers.arxiv_2603_18890.trivSqZeroExt_not_uniform_nilpotent_sAnnihilated`:
  general localization and trivial square-zero extension lemmas for weakly $S$-reduced rings that
  are not uniformly $S$-reduced.
- `Papers.arxiv_2603_18890.intNonZeroSubmonoid`,
  `Papers.arxiv_2603_18890.isVonNeumannRegular_localization_intNonZero`,
  `Papers.arxiv_2603_18890.IntPowTwoTorsion`,
  `Papers.arxiv_2603_18890.intPowTwoTorsion_sTorsion`,
  `Papers.arxiv_2603_18890.intPowTwoTorsion_not_usTorsion`:
  explicit concrete witness over $\mathbb{Z}$ with $S = \mathbb{Z} \setminus \{0\}$ and
  $M = \bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2^{n+1}\mathbb{Z}$, yielding a trivial extension
  whose nilradical is $S$-torsion but not uniformly $S$-torsion.
- `Papers.arxiv_2603_18890.example33S`, `Papers.arxiv_2603_18890.example33_five_mul_nonidem`,
  `Papers.arxiv_2603_18890.example33_not_boolean`:
  setup for $\mathbb{Z}/6\mathbb{Z}$ with $S = \{\bar{1}, \bar{5}\}$.
- `Papers.arxiv_2603_18890.example34S`, `Papers.arxiv_2603_18890.example34_sIdempotent`,
  `Papers.arxiv_2603_18890.example34_not_uniform`:
  setup for $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ with
  $S = (\mathbb{Z}/3\mathbb{Z})^\times \times (\mathbb{Z}/3\mathbb{Z})^\times$.
- `Papers.arxiv_2603_18890.ZModTwoProd`, `Papers.arxiv_2603_18890.Example35Ring`,
  `Papers.arxiv_2603_18890.example35S`, `Papers.arxiv_2603_18890.example35Ring_sbar_mul_eq`,
  `Papers.arxiv_2603_18890.example35Ring_not_isVonNeumannRegular`,
  `Papers.arxiv_2603_18890.example35Ring_not_uniform_sIdempotent`:
  complete algebraic analysis of $(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})[X] /
  \langle (1, 0)X, X^2 \rangle$ with $S = \{1, \overline{(1, 0)}\}$.
- `Papers.arxiv_2603_18890.prodZeroSubsemigroup`,
  `Papers.arxiv_2603_18890.prodUnitsSubmonoid`,
  `Papers.arxiv_2603_18890.int_not_piRegular`,
  `Papers.arxiv_2603_18890.zmod_four_piRegular`,
  `Papers.arxiv_2603_18890.zmod_four_not_isVonNeumannRegular`:
  building blocks for product counterexamples separating uniformly $S$-$\pi$-regular rings from
  $\pi$-regular rings and uniformly $S$-von Neumann regular rings.

## Source correspondence

- `S-version_of_some_special_element.tex`:
  - Example 2.11 (`S-version_of_some_special_element.tex:491-498`):
    `trivSqZeroExtSubmonoid`, `trivSqZeroExt_nilpotent_sAnnihilated`,
    `trivSqZeroExt_not_uniform_nilpotent_sAnnihilated`, `intNonZeroSubmonoid`,
    `isVonNeumannRegular_localization_intNonZero`, `IntPowTwoTorsion`,
    `intPowTwoTorsion_sTorsion`, `intPowTwoTorsion_not_usTorsion`.
  - Example 3.3 (`S-version_of_some_special_element.tex:712-721`): `example33S`,
    `example33_idempotent_elems`, `example33_five_mul_nonidem`, `example33_not_boolean`.
  - Example 3.4 (`S-version_of_some_special_element.tex:725-753`): `example34S`,
    `example34_sIdempotent`, `example34_not_uniform`.
  - Example 3.5 (`S-version_of_some_special_element.tex:757-768`): `ZModTwoProd`,
    `zModTwoProdS`, `example35Ideal`, `Example35Ring`, `example35S`,
    `example35Ring_sbar_mul_eq`, `example35Ring_not_isVonNeumannRegular`,
    `example35Ring_not_uniform_sIdempotent`.
  - Example 3.7 (`S-version_of_some_special_element.tex:788-792`):
    `prodZeroSubsemigroup`, `int_not_piRegular`.
  - Example 3.8 (`S-version_of_some_special_element.tex:796-800`):
    `prodUnitsSubmonoid`, `zmod_four_piRegular`, `zmod_four_not_isVonNeumannRegular`.
-/

public section

namespace Papers.arxiv_2603_18890

/-! ### 1. Localization and Trivial Square-Zero Extension Preliminaries -/

section TrivSqZeroExtHelpers

/-- A von Neumann regular commutative ring is reduced. -/
theorem isReduced_of_isVonNeumannRegular {R : Type*} [CommRing R]
    (h : Ring.IsVonNeumannRegular R) : IsReduced R := by
  have hsq : ∀ x : R, x * x = 0 → x = 0 := fun x hx ↦ by
    obtain ⟨y, hy⟩ := h.exists_mul_self x
    calc
      x = x * y * x := hy.symm
      _ = x * x * y := by ring
      _ = 0 := by rw [hx, zero_mul]
  suffices hnil : ∀ n : ℕ, ∀ x : R, x ^ n = 0 → x = 0 from
    ⟨fun x ⟨n, hx⟩ ↦ hnil n x hx⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    rcases n with _ | _ | k
    · simp only [pow_zero] at hx
      rw [← mul_one x, hx, mul_zero]
    · simpa using hx
    · have hpow : x ^ (k + 1) * x ^ (k + 1) = 0 := by
        rw [← pow_add, show k + 1 + (k + 1) = (k + 2) + k by omega, pow_add, hx, zero_mul]
      exact ih (k + 1) (by omega) x (hsq _ hpow)

/-- If the localization `Localization S` is reduced (in particular, if it is von Neumann regular),
then every nilpotent element of `R` is annihilated by an element of `S`. -/
theorem exists_mul_eq_zero_of_isNilpotent_of_isReduced_localization
    {R : Type*} [CommRing R] (S : Submonoid R)
    (hred : IsReduced (Localization S)) {x : R} (hx : IsNilpotent x) :
    ∃ s ∈ S, s * x = 0 := by
  have hxloc : IsNilpotent (algebraMap R (Localization S) x) := hx.map (algebraMap R _)
  have hzero : algebraMap R (Localization S) x = 0 := hred.eq_zero _ hxloc
  rw [← map_zero (algebraMap R (Localization S))] at hzero
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp hzero
  refine ⟨s.1, s.2, ?_⟩
  simpa [mul_zero] using hs

/-- Corollary: when `Localization S` is von Neumann regular, every nilpotent element of `R` is
annihilated by an element of `S`. -/
theorem exists_mul_eq_zero_of_isNilpotent_of_isVonNeumannRegular_localization
    {R : Type*} [CommRing R] (S : Submonoid R)
    (hvnr : Ring.IsVonNeumannRegular (Localization S)) {x : R} (hx : IsNilpotent x) :
    ∃ s ∈ S, s * x = 0 :=
  exists_mul_eq_zero_of_isNilpotent_of_isReduced_localization S
    (isReduced_of_isVonNeumannRegular hvnr) hx

/-- The multiplicative submonoid `S × {0}` inside the trivial square-zero extension
`TrivSqZeroExt R M`. -/
@[nolint defsWithUnderscore]
def trivSqZeroExtSubmonoid (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] (S : Submonoid R) :
    Submonoid (TrivSqZeroExt R M) where
  carrier := {x : TrivSqZeroExt R M | x.fst ∈ S ∧ x.snd = 0}
  one_mem' := ⟨S.one_mem, rfl⟩
  mul_mem' {a b} ha hb := by
    refine ⟨S.mul_mem ha.1 hb.1, ?_⟩
    simp [TrivSqZeroExt.snd_mul, ha.2, hb.2]

/-- Membership characterization for `trivSqZeroExtSubmonoid`. -/
@[simp, grind =]
theorem mem_trivSqZeroExtSubmonoid_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] {S : Submonoid R}
    {x : TrivSqZeroExt R M} :
    x ∈ trivSqZeroExtSubmonoid R M S ↔ x.fst ∈ S ∧ x.snd = 0 :=
  Iff.rfl

/-- An element `TrivSqZeroExt.inl s` belongs to `trivSqZeroExtSubmonoid R M S` iff `s ∈ S`. -/
@[grind =]
theorem inl_mem_trivSqZeroExtSubmonoid_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] {S : Submonoid R} {s : R} :
    TrivSqZeroExt.inl s ∈ trivSqZeroExtSubmonoid R M S ↔ s ∈ S := by
  simp

/-- Multiplication by `TrivSqZeroExt.inl s` inside `TrivSqZeroExt R M`. -/
theorem inl_mul_eq_zero_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] (s : R) (x : TrivSqZeroExt R M) :
    TrivSqZeroExt.inl s * x = 0 ↔ s * x.fst = 0 ∧ s • x.snd = 0 := by
  rw [TrivSqZeroExt.ext_iff]
  simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]

/-- If every nilpotent of `R` is `S`-annihilated and `M` is `S`-torsion, then every nilpotent of
`TrivSqZeroExt R M` is annihilated by an element of `trivSqZeroExtSubmonoid R M S`. -/
theorem trivSqZeroExt_nilpotent_sAnnihilated {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (S : Submonoid R)
    (hR : ∀ r : R, IsNilpotent r → ∃ s ∈ S, s * r = 0)
    (hM : ∀ m : M, ∃ t ∈ S, t • m = 0)
    {x : TrivSqZeroExt R M} (hx : IsNilpotent x) :
    ∃ u ∈ trivSqZeroExtSubmonoid R M S, u * x = 0 := by
  have hfst : IsNilpotent x.fst := hx.map (TrivSqZeroExt.fstHom R R M)
  obtain ⟨s, hs, hsr⟩ := hR x.fst hfst
  obtain ⟨t, ht, htm⟩ := hM x.snd
  refine ⟨TrivSqZeroExt.inl (s * t), (inl_mem_trivSqZeroExtSubmonoid_iff).mpr (S.mul_mem hs ht), ?_⟩
  rw [inl_mul_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · calc
      s * t * x.fst = t * (s * x.fst) := by ring
      _ = 0 := by rw [hsr, mul_zero]
  · rw [mul_smul, htm, smul_zero]

/-- If `M` is not uniformly `S`-torsion, then no single element of `trivSqZeroExtSubmonoid R M S`
annihilates every nilpotent element of `TrivSqZeroExt R M`. -/
theorem trivSqZeroExt_not_uniform_nilpotent_sAnnihilated {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (S : Submonoid R)
    (hM : ¬ ∃ s ∈ S, ∀ m : M, s • m = 0) :
    ¬ ∃ u ∈ trivSqZeroExtSubmonoid R M S,
      ∀ x : TrivSqZeroExt R M, IsNilpotent x → u * x = 0 := by
  rintro ⟨u, hu, hux⟩
  rw [mem_trivSqZeroExtSubmonoid_iff] at hu
  refine hM ⟨u.fst, hu.1, fun m ↦ ?_⟩
  have hnil : IsNilpotent (TrivSqZeroExt.inr m : TrivSqZeroExt R M) :=
    ⟨2, by rw [sq, TrivSqZeroExt.inr_mul_inr]⟩
  have hmul : u * TrivSqZeroExt.inr m = 0 := hux _ hnil
  have hEq : u = TrivSqZeroExt.inl u.fst := by
    ext
    · rfl
    · exact hu.2
  rw [hEq, inl_mul_eq_zero_iff] at hmul
  simpa using hmul.2

end TrivSqZeroExtHelpers

/-! ### 2. Concrete Example over `ℤ`: `S = ℤ \ {0}` and `⨁ n, ZMod (2 ^ (n + 1))` -/

section ConcreteExample26

/-- The multiplicative submonoid `ℤ \ {0}` of nonzero integers. -/
@[nolint defsWithUnderscore]
abbrev intNonZeroSubmonoid : Submonoid ℤ :=
  nonZeroDivisors ℤ

/-- Membership in `intNonZeroSubmonoid` is equivalent to being nonzero. -/
theorem mem_intNonZeroSubmonoid_iff (n : ℤ) : n ∈ intNonZeroSubmonoid ↔ n ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero

/-- The localization of `ℤ` at `ℤ \ {0}` is von Neumann regular (since it is isomorphic to
`ℚ`). -/
theorem isVonNeumannRegular_localization_intNonZero :
    Ring.IsVonNeumannRegular (Localization intNonZeroSubmonoid) := by
  have heq : ℚ ≃+* Localization intNonZeroSubmonoid :=
    (IsLocalization.algEquiv intNonZeroSubmonoid ℚ
      (Localization intNonZeroSubmonoid)).toRingEquiv
  exact (RingEquiv.isVonNeumannRegular_iff heq).mp inferInstance

/-- The `ℤ`-module `⨁ n : ℕ, ZMod (2 ^ (n + 1))`, which is `S`-torsion for `S = ℤ \ {0}` but not
uniformly `S`-torsion. -/
@[nolint defsWithUnderscore]
abbrev IntPowTwoTorsion : Type :=
  DirectSum ℕ (fun n : ℕ ↦ ZMod (2 ^ (n + 1)))

/-- Scoped right `ℤ`-module instance on `IntPowTwoTorsion`, agreeing with the canonical left
`ℤ`-action so `TrivSqZeroExt ℤ IntPowTwoTorsion` forms a commutative ring. -/
@[nolint defsWithUnderscore]
scoped instance instModuleIntOpIntPowTwoTorsion : Module ℤᵐᵒᵖ IntPowTwoTorsion where
  smul r x := r.unop • x
  one_smul x := one_smul ℤ x
  mul_smul r s x := by
    change (s.unop * r.unop) • x = r.unop • s.unop • x
    rw [mul_comm, mul_smul]
  smul_zero r := smul_zero r.unop
  smul_add r x y := smul_add r.unop x y
  add_smul r s x := add_smul r.unop s.unop x
  zero_smul x := zero_smul ℤ x

/-- Centrality of the `ℤ`-action on `IntPowTwoTorsion`. -/
scoped instance instIsCentralScalarIntPowTwoTorsion : IsCentralScalar ℤ IntPowTwoTorsion where
  op_smul_eq_smul _ _ := rfl

private lemma intCast_two_pow_smul_zmod (j : ℕ) (y : ZMod (2 ^ (j + 1))) :
    ((2 : ℤ) ^ (j + 1)) • y = 0 := by
  rw [zsmul_eq_mul]
  have hpow : (((2 : ℤ) ^ (j + 1) : ℤ) : ZMod (2 ^ (j + 1))) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (j + 1))
  rw [hpow, zero_mul]

/-- Every element of `IntPowTwoTorsion` is annihilated by a nonzero integer. -/
theorem intPowTwoTorsion_sTorsion (x : IntPowTwoTorsion) :
    ∃ s : ℤ, s ≠ 0 ∧ s • x = 0 := by
  classical
  let s : ℤ := ∏ i ∈ x.support, ((2 : ℤ) ^ (i + 1))
  refine ⟨s, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (i + 1) (by decide)
  · ext j
    change s • x j = 0
    by_cases hj : j ∈ x.support
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i ↦ (2 : ℤ) ^ (i + 1)) hj
      change (∏ i ∈ x.support, (2 : ℤ) ^ (i + 1)) • x j = 0
      rw [hk, mul_comm, mul_smul, intCast_two_pow_smul_zmod, smul_zero]
    · have hxj : x j = 0 := DFinsupp.notMem_support_iff.mp hj
      rw [hxj, smul_zero]

/-- No single nonzero integer annihilates all elements of `IntPowTwoTorsion`. -/
theorem intPowTwoTorsion_not_usTorsion :
    ¬ ∃ s : ℤ, s ≠ 0 ∧ ∀ x : IntPowTwoTorsion, s • x = 0 := by
  rintro ⟨s, hs, hkill⟩
  let n : ℕ := s.natAbs
  let x : IntPowTwoTorsion := DirectSum.of (fun k : ℕ ↦ ZMod (2 ^ (k + 1))) n 1
  have hzero : (s • x) n = 0 := congrArg (fun f : IntPowTwoTorsion ↦ f n) (hkill x)
  have hx1 : x n = 1 := by
    dsimp [x]
    exact DirectSum.of_eq_same (β := fun k : ℕ ↦ ZMod (2 ^ (k + 1))) n 1
  have hs_zmod : (s : ZMod (2 ^ (n + 1))) = 0 := by
    change s • x n = 0 at hzero
    rwa [hx1, zsmul_eq_mul, mul_one] at hzero
  have hdvd : ((2 ^ (n + 1) : ℕ) : ℤ) ∣ s := (ZMod.intCast_zmod_eq_zero_iff_dvd s _).mp hs_zmod
  have hdvd_nat : 2 ^ (n + 1) ∣ s.natAbs := Int.natCast_dvd.mp hdvd
  have hpos : 0 < s.natAbs := Int.natAbs_pos.mpr hs
  have hle : 2 ^ (n + 1) ≤ s.natAbs := Nat.le_of_dvd hpos hdvd_nat
  have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  omega

/-- In the concrete trivial extension `TrivSqZeroExt ℤ IntPowTwoTorsion`, every nilpotent element
is annihilated by an element of `trivSqZeroExtSubmonoid ℤ IntPowTwoTorsion intNonZeroSubmonoid`. -/
theorem example26_nilpotent_sAnnihilated {x : TrivSqZeroExt ℤ IntPowTwoTorsion}
    (hx : IsNilpotent x) :
    ∃ u ∈ trivSqZeroExtSubmonoid ℤ IntPowTwoTorsion intNonZeroSubmonoid, u * x = 0 := by
  refine trivSqZeroExt_nilpotent_sAnnihilated intNonZeroSubmonoid ?_ ?_ hx
  · intro r hr
    exact exists_mul_eq_zero_of_isNilpotent_of_isVonNeumannRegular_localization
      intNonZeroSubmonoid isVonNeumannRegular_localization_intNonZero hr
  · intro m
    obtain ⟨s, hs, hsm⟩ := intPowTwoTorsion_sTorsion m
    exact ⟨s, (mem_intNonZeroSubmonoid_iff s).mpr hs, hsm⟩

/-- In the concrete trivial extension `TrivSqZeroExt ℤ IntPowTwoTorsion`, no single element of
`trivSqZeroExtSubmonoid ℤ IntPowTwoTorsion intNonZeroSubmonoid` annihilates all nilpotents. -/
theorem example26_not_uniform_nilpotent_sAnnihilated :
    ¬ ∃ u ∈ trivSqZeroExtSubmonoid ℤ IntPowTwoTorsion intNonZeroSubmonoid,
      ∀ x : TrivSqZeroExt ℤ IntPowTwoTorsion, IsNilpotent x → u * x = 0 := by
  refine trivSqZeroExt_not_uniform_nilpotent_sAnnihilated intNonZeroSubmonoid ?_
  rintro ⟨s, hs, hkill⟩
  exact intPowTwoTorsion_not_usTorsion ⟨s, (mem_intNonZeroSubmonoid_iff s).mp hs, hkill⟩

end ConcreteExample26

/-! ### 3. Concrete Setup for Examples in `ZMod 6` and `ZMod 3 × ZMod 3` -/

section ConcreteExamples33And34

/-- The multiplicative submonoid `{1, 5}` of `ZMod 6`. -/
@[expose, nolint defsWithUnderscore] def example33S : Submonoid (ZMod 6) where
  carrier := {1, 5}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Membership characterization for `example33S`. -/
@[simp, grind =]
theorem mem_example33S_iff (x : ZMod 6) : x ∈ example33S ↔ x = 1 ∨ x = 5 :=
  Iff.rfl

/-- Characterization of idempotent elements in `ZMod 6`. -/
theorem example33_idempotent_elems (a : ZMod 6) :
    a ^ 2 = a ↔ a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 := by
  revert a
  decide

/-- Every non-idempotent element of `ZMod 6` satisfies `5 * a = a ^ 2`. -/
theorem example33_five_mul_nonidem (a : ZMod 6) (ha : a ^ 2 ≠ a) :
    (5 : ZMod 6) * a = a ^ 2 := by
  revert a ha
  decide

/-- `ZMod 6` is not a Boolean ring, witnessed by `2 : ZMod 6`. -/
theorem example33_not_boolean : ¬ ∀ a : ZMod 6, a ^ 2 = a := by
  intro h
  have h2 := h 2
  revert h2
  decide

/-- The multiplicative submonoid `{(1, 1), (1, 2), (2, 1), (2, 2)}` of `ZMod 3 × ZMod 3`. -/
@[nolint defsWithUnderscore]
def example34S : Submonoid (ZMod 3 × ZMod 3) where
  carrier := {x : ZMod 3 × ZMod 3 | x.1 ≠ 0 ∧ x.2 ≠ 0}
  one_mem' := by decide
  mul_mem' {a b} ha hb := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    revert a₁ a₂ b₁ b₂ ha hb
    decide

/-- Membership characterization for `example34S`. -/
theorem mem_example34S_iff (x : ZMod 3 × ZMod 3) :
    x ∈ example34S ↔ x = (1, 1) ∨ x = (1, 2) ∨ x = (2, 1) ∨ x = (2, 2) := by
  change x.1 ≠ 0 ∧ x.2 ≠ 0 ↔ _
  rcases x with ⟨x₁, x₂⟩
  revert x₁ x₂
  decide

/-- Every element of `ZMod 3 × ZMod 3` is `S`-idempotent with respect to `example34S`. -/
theorem example34_sIdempotent (a : ZMod 3 × ZMod 3) :
    ∃ s ∈ example34S, s * a = a ^ 2 := by
  rcases a with ⟨a₁, a₂⟩
  fin_cases a₁ <;> fin_cases a₂
  · exact ⟨(1, 1), ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨(1, 1), ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨(1, 2), ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨(1, 1), ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨(1, 1), ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨(1, 2), ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨(2, 1), ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨(2, 1), ⟨by decide, by decide⟩, by decide⟩
  · exact ⟨(2, 2), ⟨by decide, by decide⟩, by decide⟩

/-- No single element of `example34S` witnesses `S`-idempotence for all non-idempotent elements of
`ZMod 3 × ZMod 3`. -/
theorem example34_not_uniform :
    ¬ ∃ s ∈ example34S, ∀ a : ZMod 3 × ZMod 3, a ^ 2 ≠ a → s * a = a ^ 2 := by
  rintro ⟨⟨s₁, s₂⟩, hs, h⟩
  change s₁ ≠ 0 ∧ s₂ ≠ 0 at hs
  have h1 := h (2, 0) (by decide)
  have h2 := h (0, 2) (by decide)
  revert s₁ s₂ hs h1 h2
  decide

end ConcreteExamples33And34

/-! ### 4. Concrete Ring `(ZMod 2 × ZMod 2)[X] / ⟨(1, 0)X, X^2⟩` -/

section ConcreteExample35

/-- The base ring `ℤ/2ℤ × ℤ/2ℤ`. -/
@[nolint defsWithUnderscore]
abbrev ZModTwoProd : Type := ZMod 2 × ZMod 2

/-- The distinguished idempotent `s = (1, 0) ∈ ℤ/2ℤ × ℤ/2ℤ`. -/
@[expose, nolint defsWithUnderscore] def zModTwoProdS : ZModTwoProd := (1, 0)

/-- The ideal `⟨(1, 0)X, X^2⟩` in `(ℤ/2ℤ × ℤ/2ℤ)[X]`. -/
@[nolint defsWithUnderscore]
noncomputable def example35Ideal : Ideal (Polynomial ZModTwoProd) :=
  Ideal.span {Polynomial.C zModTwoProdS * Polynomial.X, Polynomial.X ^ 2}

/-- The quotient ring `(ℤ/2ℤ × ℤ/2ℤ)[X] / ⟨(1, 0)X, X^2⟩`. -/
@[nolint defsWithUnderscore]
abbrev Example35Ring : Type := Polynomial ZModTwoProd ⧸ example35Ideal

/-- Canonical quotient homomorphism `(ℤ/2ℤ × ℤ/2ℤ)[X] →+* Example35Ring`. -/
@[nolint defsWithUnderscore]
noncomputable def example35Mk : Polynomial ZModTwoProd →+* Example35Ring :=
  Ideal.Quotient.mk example35Ideal

/-- Image of `s = (1, 0)` in `Example35Ring`. -/
@[nolint defsWithUnderscore]
noncomputable def example35SBar : Example35Ring :=
  algebraMap ZModTwoProd Example35Ring zModTwoProdS

/-- Image of the indeterminate `X` in `Example35Ring`. -/
@[nolint defsWithUnderscore]
noncomputable def example35X : Example35Ring :=
  example35Mk Polynomial.X

/-- Every element of `ZModTwoProd` is idempotent. -/
theorem zModTwoProd_sq (a : ZModTwoProd) : a ^ 2 = a := by
  rcases a with ⟨a₁, a₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> decide

/-- `ZModTwoProd` has characteristic `2`, i.e., `2 = 0`. -/
theorem zModTwoProd_two_eq_zero : (2 : ZModTwoProd) = 0 := by
  decide

/-- `Example35Ring` has `2 = 0`. -/
theorem example35Ring_two_eq_zero : (2 : Example35Ring) = 0 := by
  change algebraMap ZModTwoProd Example35Ring 2 = 0
  rw [zModTwoProd_two_eq_zero, map_zero]

/-- In `Example35Ring`, `(u + v) ^ 2 = u ^ 2 + v ^ 2`. -/
theorem example35Ring_add_sq (u v : Example35Ring) : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
  calc
    (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by ring
    _ = u ^ 2 + v ^ 2 := by rw [example35Ring_two_eq_zero, zero_mul, add_zero]

/-- `example35SBar` is idempotent in `Example35Ring`. -/
theorem example35SBar_sq : example35SBar ^ 2 = example35SBar := by
  rw [example35SBar, ← map_pow, zModTwoProd_sq]

/-- `example35SBar * example35X = 0` in `Example35Ring`. -/
theorem example35SBar_mul_x : example35SBar * example35X = 0 := by
  change example35Mk (Polynomial.C zModTwoProdS) * example35Mk Polynomial.X = 0
  rw [← map_mul, example35Mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

/-- `example35X ^ 2 = 0` in `Example35Ring`. -/
theorem example35X_sq : example35X ^ 2 = 0 := by
  change (example35Mk Polynomial.X) ^ 2 = 0
  rw [← map_pow, example35Mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The multiplicative submonoid `{1, example35SBar}` of `Example35Ring`. -/
@[nolint defsWithUnderscore]
noncomputable def example35S : Submonoid Example35Ring where
  carrier := {1, example35SBar}
  one_mem' := Or.inl rfl
  mul_mem' ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul example35SBar)
    · exact Or.inr (mul_one example35SBar)
    · exact Or.inr (by simpa [sq] using example35SBar_sq)

/-- Membership characterization for `example35S`. -/
@[simp, grind =]
theorem mem_example35S_iff (u : Example35Ring) :
    u ∈ example35S ↔ u = 1 ∨ u = example35SBar :=
  Iff.rfl

/-- Constant-term ring homomorphism `Example35Ring →+* ZModTwoProd` induced by evaluation at `0`. -/
@[nolint defsWithUnderscore]
noncomputable def example35EvalZero : Example35Ring →+* ZModTwoProd :=
  Ideal.Quotient.lift example35Ideal (Polynomial.evalRingHom 0) <| by
    intro p hp
    have hle : example35Ideal ≤ RingHom.ker (Polynomial.evalRingHom (0 : ZModTwoProd)) :=
      Ideal.span_le.mpr <| by
        rintro _ (rfl | rfl) <;> simp
    exact RingHom.mem_ker.mp (hle hp)

/-- Evaluating `example35EvalZero` on a polynomial quotient class gives `p.eval 0`. -/
@[simp]
theorem example35EvalZero_mk (p : Polynomial ZModTwoProd) :
    example35EvalZero (example35Mk p) = p.eval 0 := by
  unfold example35EvalZero example35Mk
  rfl

/-- `example35EvalZero` is left inverse to `algebraMap`. -/
@[simp]
theorem example35EvalZero_algebraMap (a : ZModTwoProd) :
    example35EvalZero (algebraMap ZModTwoProd Example35Ring a) = a := by
  change example35EvalZero (example35Mk (Polynomial.C a)) = a
  simp

/-- `example35EvalZero` maps `example35SBar` to `zModTwoProdS`. -/
@[simp]
theorem example35EvalZero_sBar : example35EvalZero example35SBar = zModTwoProdS :=
  example35EvalZero_algebraMap zModTwoProdS

/-- `example35EvalZero` maps `example35X` to `0`. -/
@[simp]
theorem example35EvalZero_x : example35EvalZero example35X = 0 := by
  change example35EvalZero (example35Mk Polynomial.X) = 0
  simp

/-- `example35SBar ≠ 1` in `Example35Ring`. -/
theorem example35SBar_ne_one : example35SBar ≠ 1 := by
  intro h
  have hev := congrArg example35EvalZero h
  simp [zModTwoProdS] at hev

/-- Second-coordinate projection `ZMod 2 × ZMod 2 →+* DualNumber (ZMod 2)`. -/
@[nolint defsWithUnderscore]
def zModTwoProdSndDual : ZModTwoProd →+* DualNumber (ZMod 2) :=
  (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2)).comp (RingHom.snd (ZMod 2) (ZMod 2))

/-- Ring homomorphism `Example35Ring →+* DualNumber (ZMod 2)` sending `(a₁, a₂) + (0, b)X` to
`a₂ + bε`, witnessing that `example35X ≠ 0` and `(1 + example35X)^2 ≠ 1 + example35X`. -/
@[nolint defsWithUnderscore]
noncomputable def example35ToDual : Example35Ring →+* DualNumber (ZMod 2) :=
  Ideal.Quotient.lift example35Ideal
    (Polynomial.eval₂RingHom zModTwoProdSndDual (DualNumber.eps : DualNumber (ZMod 2))) <| by
      intro p hp
      have hle : example35Ideal ≤
          RingHom.ker (Polynomial.eval₂RingHom zModTwoProdSndDual
            (DualNumber.eps : DualNumber (ZMod 2))) :=
        Ideal.span_le.mpr <| by
          rintro _ (rfl | rfl)
          · have hs : zModTwoProdSndDual zModTwoProdS = 0 := by
              simp [zModTwoProdSndDual, zModTwoProdS]
            simp [hs]
          · simp
      exact RingHom.mem_ker.mp (hle hp)

/-- `example35ToDual` maps `example35X` to `DualNumber.eps`. -/
@[simp]
theorem example35ToDual_x : example35ToDual example35X = DualNumber.eps := by
  change example35ToDual (example35Mk Polynomial.X) = DualNumber.eps
  rw [example35ToDual, example35Mk, Ideal.Quotient.lift_mk]
  simp

/-- `example35X ≠ 0` in `Example35Ring`. -/
theorem example35X_ne_zero : example35X ≠ 0 := by
  intro h
  have hev := congrArg example35ToDual h
  simp only [example35ToDual_x, map_zero] at hev
  have h1 : (1 : ZMod 2) = 0 := congrArg TrivSqZeroExt.snd hev
  revert h1
  decide

/-- Every element `r : Example35Ring` decomposes into its constant term plus a `example35X`
multiple. -/
theorem example35Ring_decomp (r : Example35Ring) :
    ∃ q : Example35Ring, r = algebraMap ZModTwoProd Example35Ring (example35EvalZero r) +
      example35X * q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  change ∃ q : Example35Ring, example35Mk p =
    example35Mk (Polynomial.C (p.eval 0)) + example35X * q
  refine ⟨example35Mk p.divX, ?_⟩
  have hpoly : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
    rw [add_comm]
    exact (Polynomial.X_mul_divX_add p).symm
  rw [Polynomial.coeff_zero_eq_eval_zero] at hpoly
  conv_lhs => rw [hpoly]
  simp [example35Mk, example35X]

/-- Normal form of elements in `Example35Ring`: every element is of the form
`algebraMap a + algebraMap (0, b) * example35X` with `a : ZMod 2 × ZMod 2` and `b : ZMod 2`. -/
theorem example35Ring_normal_form (r : Example35Ring) :
    ∃ (a : ZModTwoProd) (b : ZMod 2),
      r = algebraMap ZModTwoProd Example35Ring a +
        algebraMap ZModTwoProd Example35Ring (0, b) * example35X := by
  obtain ⟨q, hq⟩ := example35Ring_decomp r
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨example35EvalZero r, (p.eval 0).2, ?_⟩
  obtain ⟨q', hq'⟩ := example35Ring_decomp q
  have hsplit : p.eval 0 = zModTwoProdS * ((p.eval 0).1, 0) + (0, (p.eval 0).2) := by
    ext <;> simp [zModTwoProdS]
  have hxsq : example35X * example35X = 0 := by
    rw [← sq example35X, example35X_sq]
  have hp' : example35Mk p = q := hp
  have hsbar : algebraMap ZModTwoProd Example35Ring zModTwoProdS = example35SBar := rfl
  conv_lhs =>
    rw [hq, hq', mul_add, ← mul_assoc, hxsq, zero_mul, add_zero, ← hp',
      example35EvalZero_mk, hsplit, map_add, map_mul, hsbar, mul_add, ← mul_assoc,
      mul_comm example35X example35SBar, example35SBar_mul_x, zero_mul, zero_add,
      mul_comm example35X]

/-- Every element `r : Example35Ring` satisfies `r ^ 2 = algebraMap (example35EvalZero r)`. -/
theorem example35Ring_sq_eq (r : Example35Ring) :
    r ^ 2 = algebraMap ZModTwoProd Example35Ring (example35EvalZero r) := by
  obtain ⟨q, hq⟩ := example35Ring_decomp r
  conv_lhs => rw [hq]
  rw [example35Ring_add_sq, mul_pow, example35X_sq, zero_mul, add_zero,
    ← map_pow, zModTwoProd_sq]

/-- Every element `r : Example35Ring` satisfies `example35SBar * r = r ^ 2 * example35SBar`,
witnessing that `Example35Ring` is uniformly `example35S`-von Neumann regular. -/
theorem example35Ring_sbar_mul_eq (r : Example35Ring) :
    example35SBar * r = r ^ 2 * example35SBar := by
  obtain ⟨q, hq⟩ := example35Ring_decomp r
  rw [example35Ring_sq_eq r]
  conv_lhs => rw [hq]
  rw [mul_add, ← mul_assoc, example35SBar_mul_x, zero_mul, add_zero, mul_comm]

/-- `Example35Ring` is not von Neumann regular, witnessed by `example35X`. -/
theorem example35Ring_not_isVonNeumannRegular :
    ¬ Ring.IsVonNeumannRegular Example35Ring := by
  rw [Ring.isVonNeumannRegular_iff]
  intro h
  obtain ⟨y, hy⟩ := h example35X
  have hzero : example35X = 0 := by
    calc
      example35X = example35X * y * example35X := hy.symm
      _ = example35X ^ 2 * y := by ring
      _ = 0 := by rw [example35X_sq, zero_mul]
  exact example35X_ne_zero hzero

/-- `1 + example35X` is not idempotent in `Example35Ring`. -/
theorem example35_one_add_x_not_idem :
    (1 + example35X) ^ 2 ≠ 1 + example35X := by
  intro h
  have hsq : (1 + example35X) ^ 2 = 1 := by
    rw [example35Ring_add_sq, one_pow, example35X_sq, add_zero]
  rw [hsq] at h
  have hx0 : example35X = 0 := by
    have := congrArg (fun z ↦ z - 1) h.symm
    simpa using this
  exact example35X_ne_zero hx0

/-- No element `s ∈ example35S` satisfies `s * (1 + example35X) = (1 + example35X) ^ 2`; hence
`Example35Ring` is not uniformly `example35S`-Boolean. -/
theorem example35Ring_not_uniform_sIdempotent :
    ¬ ∃ s ∈ example35S, ∀ a : Example35Ring, a ^ 2 ≠ a → s * a = a ^ 2 := by
  rintro ⟨s, hs, h⟩
  have h1x := h (1 + example35X) example35_one_add_x_not_idem
  have hsq : (1 + example35X) ^ 2 = 1 := by
    rw [example35Ring_add_sq, one_pow, example35X_sq, add_zero]
  rw [hsq] at h1x
  rcases (mem_example35S_iff s).mp hs with rfl | rfl
  · rw [one_mul] at h1x
    have hx0 : example35X = 0 := by
      have := congrArg (fun z ↦ z - 1) h1x
      simpa using this
    exact example35X_ne_zero hx0
  · rw [mul_add, mul_one, example35SBar_mul_x, add_zero] at h1x
    exact example35SBar_ne_one h1x

end ConcreteExample35

/-! ### 5. Product Subsemigroups and `π`-Regularity Witnesses (`ℤ` and `ZMod 4`) -/

section ConcreteExamples37And38

/-- The multiplicative subsemigroup `S' × {0}` inside `R' × R''`. -/
@[nolint defsWithUnderscore]
def prodZeroSubsemigroup {R' R'' : Type*} [Monoid R'] [MonoidWithZero R'']
    (S' : Subsemigroup R') : Subsemigroup (R' × R'') where
  carrier := {x : R' × R'' | x.1 ∈ S' ∧ x.2 = 0}
  mul_mem' ha hb := ⟨S'.mul_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩

/-- Membership characterization for `prodZeroSubsemigroup`. -/
@[simp, grind =]
theorem mem_prodZeroSubsemigroup_iff {R' R'' : Type*} [Monoid R'] [MonoidWithZero R'']
    {S' : Subsemigroup R'} {x : R' × R''} :
    x ∈ prodZeroSubsemigroup S' ↔ x.1 ∈ S' ∧ x.2 = 0 :=
  Iff.rfl

/-- The multiplicative submonoid `S' × U(R'')` inside `R' × R''` for a submonoid `S' ≤ R'`. -/
@[nolint defsWithUnderscore]
def prodUnitsSubmonoid {R' R'' : Type*} [Monoid R'] [Monoid R'']
    (S' : Submonoid R') : Submonoid (R' × R'') where
  carrier := {x : R' × R'' | x.1 ∈ S' ∧ IsUnit x.2}
  one_mem' := ⟨S'.one_mem, isUnit_one⟩
  mul_mem' ha hb := ⟨S'.mul_mem ha.1 hb.1, ha.2.mul hb.2⟩

/-- Membership characterization for `prodUnitsSubmonoid`. -/
@[simp, grind =]
theorem mem_prodUnitsSubmonoid_iff {R' R'' : Type*} [Monoid R'] [Monoid R'']
    {S' : Submonoid R'} {x : R' × R''} :
    x ∈ prodUnitsSubmonoid S' ↔ x.1 ∈ S' ∧ IsUnit x.2 :=
  Iff.rfl

/-- The ring `ℤ` is not $\pi$-regular, witnessed at `(2 : ℤ)`. -/
theorem int_not_piRegular :
    ¬ ∀ a : ℤ, ∃ n ≥ 1, ∃ b : ℤ, a ^ n = a ^ (2 * n) * b := by
  intro h
  obtain ⟨n, hn, b, hb⟩ := h 2
  have hpow : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have h1 : (1 : ℤ) = (2 : ℤ) ^ n * b := mul_left_cancel₀ hpow <| by
    rw [mul_one]
    nth_rw 1 [hb]
    rw [Nat.two_mul, pow_add, mul_assoc]
  have hdvd : (2 : ℤ) ∣ 1 := by
    rw [h1]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b
  omega

/-- Every element of `ZMod 4` is $\pi$-regular. -/
theorem zmod_four_piRegular :
    ∀ a : ZMod 4, ∃ n ≥ 1, ∃ b : ZMod 4, a ^ n = a ^ (2 * n) * b := by
  intro a
  fin_cases a
  · exact ⟨1, le_rfl, 0, by decide⟩
  · exact ⟨1, le_rfl, 1, by decide⟩
  · exact ⟨2, by omega, 0, by decide⟩
  · exact ⟨1, le_rfl, 3, by decide⟩

/-- `ZMod 4` is strongly $\pi$-regular as a finite ring. -/
theorem zmod_four_isStronglyPiRegular : IsStronglyPiRegular (ZMod 4) :=
  inferInstance

/-- `ZMod 4` is not von Neumann regular, witnessed at `(2 : ZMod 4)`. -/
theorem zmod_four_not_isVonNeumannRegular :
    ¬ Ring.IsVonNeumannRegular (ZMod 4) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro h
  obtain ⟨x, hx⟩ := h 2
  fin_cases x <;> revert hx <;> decide

end ConcreteExamples37And38

end Papers.arxiv_2603_18890
