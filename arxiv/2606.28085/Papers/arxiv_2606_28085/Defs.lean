module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, Mishty Ray, "Average
   divisibility in character tables of $\mathrm{GL}_2(\mathbb{F}_q)$", arXiv:2606.28085 (v1),
   https://arxiv.org/abs/2606.28085v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import TauCeti.Algebra.Group.Conj
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses
public import TauCeti.RepresentationTheory.CharacterTable.Determined
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Table
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.CharacterTable.Values
public import TauCeti.RepresentationTheory.Simple.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Preliminaries, Root-of-Unity Divisibility, and Character Table Densities

This file formalizes the foundational definitions, root-of-unity divisibility criteria,
irreducible-representation bijections, character-table entry counts and densities, and angular
equidistribution quantities for `GL₂(𝔽_q)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_28085.IsOddPrimePow` (`isOddPrimePow_of_prime`, `IsOddPrimePow.three_le`)
  and `Papers.arxiv_2606_28085.OddPrimePow` (`OddPrimePow.three`, `OddPrimePow.five`,
  `OddPrimePow.nine`, `OddPrimePow.prime`, `OddPrimePow.exp`, `OddPrimePow.tendsto_val_atTop`,
  `OddPrimePow.tendsto_coe_real_atTop`), together with the canonical finite field
  `Papers.arxiv_2606_28085.Fq` and canonical degree-two extension
  `Papers.arxiv_2606_28085.QuadraticExt`.
* `Papers.arxiv_2606_28085.IsAlgIntDivisibleBy`: divisibility of a complex number by `n` in the
  ring of algebraic integers (`∃ w : ℂ, IsIntegral ℤ w ∧ z = n * w`), with equivalence to
  integrality of `z / n` over `ℤ`, invariance across intermediate fields `ℚ ≤ K ≤ ℂ`, stability
  under units/roots of unity, integrality of character-table entries, and prime-power monotonicity.
* `Papers.arxiv_2606_28085.eval_one_cyclotomic_one`,
  `Papers.arxiv_2606_28085.eval_one_cyclotomic_prime_pow_eq`,
  `Papers.arxiv_2606_28085.eval_one_cyclotomic_of_not_isPrimePow`, and
  `Papers.arxiv_2606_28085.eval_one_cyclotomic_eq`: evaluation of `Φ_n(1)` for `n ≥ 1`.
* `Papers.arxiv_2606_28085.isIntegral_one_add_div_prime_iff`,
  `Papers.arxiv_2606_28085.isAlgIntDivisibleBy_one_add_of_exists_pow_eq_one_iff`, and
  `Papers.arxiv_2606_28085.isAlgIntDivisibleBy_one_add_of_pow_eq_one_iff`: characterization of
  primes `ℓ` dividing `1 + ζ` in the ring of algebraic integers for a root of unity `ζ`.
* `Papers.arxiv_2606_28085.simpleClassChar`,
  `Papers.arxiv_2606_28085.simpleFDRepClassesEquivIrreducibleCharacters`, and
  `Papers.arxiv_2606_28085.simpleFDRepClassesEquivFin`: class characters on
  `TauCeti.SimpleFDRepClasses ℂ G` (`Irr(G)`) and their canonical bijections with
  `TauCeti.irreducibleCharacters ℂ G` and the row indices of `TauCeti.characterTable ℂ G`.
* `Papers.arxiv_2606_28085.nonDivEntryCount`, `Papers.arxiv_2606_28085.divEntryCount`,
  `Papers.arxiv_2606_28085.zeroEntryCount`, `Papers.arxiv_2606_28085.nonzeroEntryCount`, and
  their `GL₂(𝔽_q)` specializations `nEll`, `mZero`, `mZeroPrime`, `dEll`, `aEll`,
  `allEntryNonDivDensity`, and `nonzeroEntryNonDivDensity`.
* `Papers.arxiv_2606_28085.argTwoPi`, `Papers.arxiv_2606_28085.unitPhase`
  (`norm_coe_char_apply_eq_one`, `unitPhase_char_mul_zpow`),
  `Papers.arxiv_2606_28085.argIntervalProportion`, `Papers.arxiv_2606_28085.pArg`, and
  `Papers.arxiv_2606_28085.IsUniformBigO` (`IsUniformBigO.isBigO`): argument in `[0, 2π)`, unit
  phase `u(z)`, proportion `P_q(I)` of nonzero character values with argument in `I`, and uniform
  `O_ε` notation.

## Source correspondence

* Section 1 (`v3.tex`, lines 95–292, `arXiv:2606.28085v1`):
  definitions of `N_ℓ(q)`, `M_0(q)`, `M_0'(q)`, `𝔡_ℓ(q)`, `𝔞_ℓ(q)`, prime-power divisibility
  monotonicity, `arg(z) ∈ [0, 2π)`, and `P_q(I)`.
* Section 2.1–2.2 (`v3.tex`, lines 344–419): odd prime powers `q`, `𝔽_q`, `𝔽_{q^2}`, and
  isomorphism classes `Irr(G_q)`.
* Section 2.3, Lemma 2.1 (`\label{basic lemma 1}`, `v3.tex`, lines 420–514): algebraic integer
  divisibility and `Φ_n(1)`.
* Section 2.3, Lemma 2.2 (`\label{lem:root-unity}`, `v3.tex`, lines 517–578): integrality of
  `(1 + ζ) / ℓ` for roots of unity `ζ`.
* Section 4 (`v3.tex`, lines 991–995) and Section 5 (`v3.tex`, lines 1606–1653): `O_ε` notation
  and unit phase `u(z)` with twisting multiplicativity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_28085

open scoped BigOperators Polynomial
open CategoryTheory Polynomial

/-! ### Odd prime powers and canonical finite fields -/

/-- A natural number `q` is an odd prime power if it is a prime power and odd. -/
def IsOddPrimePow (q : ℕ) : Prop := IsPrimePow q ∧ Odd q

/-- Unfolding characterization of `IsOddPrimePow`. -/
theorem isOddPrimePow_def (q : ℕ) : IsOddPrimePow q ↔ IsPrimePow q ∧ Odd q := Iff.rfl

/-- Characterization of `IsOddPrimePow` as the conjunction of `IsPrimePow` and `Odd`. -/
@[simp]
theorem isOddPrimePow_iff (q : ℕ) : IsOddPrimePow q ↔ IsPrimePow q ∧ Odd q := Iff.rfl

/-- An odd prime is an odd prime power. -/
theorem isOddPrimePow_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : IsOddPrimePow p :=
  ⟨hp.prime.isPrimePow, hp.odd_of_ne_two hp2⟩

/-- Any odd prime power is at least `3`. -/
theorem IsOddPrimePow.three_le {q : ℕ} (hq : IsOddPrimePow q) : 3 ≤ q := by
  have h1 : 1 < q := hq.1.one_lt
  rcases hq.2 with ⟨k, hk⟩
  omega

/-- The subtype of odd prime powers `q = p ^ r` (`p` an odd prime, `r ≥ 1`). -/
abbrev OddPrimePow : Type := {q : ℕ // IsOddPrimePow q}

namespace OddPrimePow

/-- The odd prime power `3`. -/
def three : OddPrimePow := ⟨3, isOddPrimePow_of_prime Nat.prime_three (by decide)⟩

/-- Unfolding equation for `OddPrimePow.three`. -/
theorem three_def : three = ⟨3, isOddPrimePow_of_prime Nat.prime_three (by decide)⟩ := (rfl)

/-- The underlying natural number of `OddPrimePow.three` is `3`. -/
@[simp] theorem val_three : (three : ℕ) = 3 := (rfl)

/-- The odd prime power `5`. -/
def five : OddPrimePow := ⟨5, isOddPrimePow_of_prime Nat.prime_five (by decide)⟩

/-- Unfolding equation for `OddPrimePow.five`. -/
theorem five_def : five = ⟨5, isOddPrimePow_of_prime Nat.prime_five (by decide)⟩ := (rfl)

/-- The underlying natural number of `OddPrimePow.five` is `5`. -/
@[simp] theorem val_five : (five : ℕ) = 5 := (rfl)

/-- Proof that `9 = 3 ^ 2` is an odd prime power. -/
theorem isOddPrimePow_nine : IsOddPrimePow 9 :=
  (isOddPrimePow_iff 9).mpr
    ⟨⟨3, 2, Nat.prime_three.prime, by decide, by norm_num⟩, ⟨4, by norm_num⟩⟩

/-- The odd prime power `9 = 3 ^ 2`. -/
def nine : OddPrimePow := ⟨9, isOddPrimePow_nine⟩

/-- Unfolding equation for `OddPrimePow.nine`. -/
theorem nine_def : nine = ⟨9, isOddPrimePow_nine⟩ := (rfl)

/-- The underlying natural number of `OddPrimePow.nine` is `9`. -/
@[simp] theorem val_nine : (nine : ℕ) = 9 := (rfl)

instance instInhabited : Inhabited OddPrimePow := ⟨three⟩

instance instCountable : Countable OddPrimePow := Subtype.countable

/-- Every odd prime power is at least `3`. -/
theorem three_le_val (q : OddPrimePow) : 3 ≤ q.1 := q.2.three_le

/-- Every odd prime power is strictly greater than `2`. -/
theorem two_lt_val (q : OddPrimePow) : 2 < q.1 := q.three_le_val

/-- Every odd prime power is strictly greater than `1`. -/
theorem one_lt_val (q : OddPrimePow) : 1 < q.1 :=
  Nat.lt_of_lt_of_le (by decide : 1 < 3) q.three_le_val

/-- Every odd prime power is positive. -/
theorem pos_val (q : OddPrimePow) : 0 < q.1 :=
  Nat.lt_of_lt_of_le (by decide : 0 < 3) q.three_le_val

/-- Every odd prime power is nonzero. -/
theorem ne_zero_val (q : OddPrimePow) : q.1 ≠ 0 := q.pos_val.ne'

/-- Every odd prime power is distinct from `1`. -/
theorem ne_one_val (q : OddPrimePow) : q.1 ≠ 1 := q.one_lt_val.ne'

/-- For every natural number `n`, there exists an odd prime power strictly greater than `n`. -/
theorem exists_gt_nat (n : ℕ) : ∃ q : OddPrimePow, n < q.1 := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (n + 1) 3)
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hp_gt : n < p := Nat.lt_of_succ_le (le_trans (le_max_left _ _) hp_ge)
  exact ⟨⟨p, isOddPrimePow_of_prime hp_prime (by omega)⟩, hp_gt⟩

instance instNoMaxOrder : NoMaxOrder OddPrimePow where
  exists_gt q := exists_gt_nat q.1

instance instInfinite : Infinite OddPrimePow := NoMaxOrder.infinite

instance instAtTopNeBot : (Filter.atTop : Filter OddPrimePow).NeBot := Filter.atTop_neBot

/-- Coercion from `OddPrimePow` to `ℕ` tends to `atTop` along `atTop`. -/
theorem tendsto_val_atTop : Filter.Tendsto (fun q : OddPrimePow => q.1) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b =>
    let ⟨q₀, hq₀⟩ := exists_gt_nat b
    ⟨q₀, fun _ hq => le_trans hq₀.le hq⟩

/-- Real cast `(q.1 : ℝ)` tends to `atTop` along `atTop` on `OddPrimePow`. -/
theorem tendsto_coe_real_atTop :
    Filter.Tendsto (fun q : OddPrimePow => (q.1 : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_val_atTop

/-- The unique prime base `p` of an odd prime power `q = p ^ r`, via `Nat.minFac`. -/
def prime (q : OddPrimePow) : ℕ := q.1.minFac

/-- Unfolding equation for `OddPrimePow.prime`. -/
theorem prime_def (q : OddPrimePow) : q.prime = q.1.minFac := (rfl)

/-- Evaluation of `OddPrimePow.prime` as `q.1.minFac`. -/
theorem prime_eq_minFac (q : OddPrimePow) : q.prime = q.1.minFac := (rfl)

/-- The exponent `r ≥ 1` of an odd prime power `q = p ^ r`, via `Nat.factorization`. -/
noncomputable def exp (q : OddPrimePow) : ℕ := q.1.factorization q.prime

/-- Unfolding equation for `OddPrimePow.exp`. -/
theorem exp_def (q : OddPrimePow) : q.exp = q.1.factorization q.prime := (rfl)

/-- The canonical base `q.prime` of an odd prime power is prime. -/
theorem prime_prime (q : OddPrimePow) : q.prime.Prime := Nat.minFac_prime q.ne_one_val

instance instFactPrime (q : OddPrimePow) : Fact q.prime.Prime := ⟨q.prime_prime⟩

/-- Canonical prime-power factorization `q.prime ^ q.exp = q.1`. -/
@[simp] theorem prime_pow_exp (q : OddPrimePow) : q.prime ^ q.exp = q.1 :=
  q.2.1.minFac_pow_factorization_eq

/-- The canonical exponent `q.exp` is positive. -/
theorem exp_pos (q : OddPrimePow) : 0 < q.exp := by
  rw [exp_def, prime_def]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (Nat.mem_primeFactors.mpr ⟨q.prime_prime, Nat.minFac_dvd q.1, q.ne_zero_val⟩))

/-- The canonical exponent `q.exp` is nonzero. -/
theorem exp_ne_zero (q : OddPrimePow) : q.exp ≠ 0 := q.exp_pos.ne'

instance instNeZeroExp (q : OddPrimePow) : NeZero q.exp := ⟨q.exp_ne_zero⟩

/-- The canonical prime base `q.prime` is odd. -/
theorem odd_prime (q : OddPrimePow) : Odd q.prime := by
  have hodd : Odd (q.prime ^ q.exp) := q.prime_pow_exp.symm ▸ q.2.2
  by_contra hnot
  exact (Nat.not_even_iff_odd.mpr hodd)
    ((Nat.not_odd_iff_even.mp hnot).pow_of_ne_zero q.exp_ne_zero)

/-- The canonical prime base `q.prime` is not `2`. -/
theorem prime_ne_two (q : OddPrimePow) : q.prime ≠ 2 := by
  intro h; rcases q.odd_prime with ⟨k, hk⟩; omega

/-- The canonical prime base `q.prime` is at least `3`. -/
theorem three_le_prime (q : OddPrimePow) : 3 ≤ q.prime := by
  have h2 := q.prime_prime.two_le; have hne := q.prime_ne_two; omega

end OddPrimePow

/-- The canonical finite field `𝔽_q` of order `q` for an odd prime power `q`, realized as
`GaloisField q.prime q.exp`. -/
def Fq (q : OddPrimePow) : Type := GaloisField q.prime q.exp

/-- Unfolding equation for `Fq`. -/
theorem Fq_def (q : OddPrimePow) : Fq q = GaloisField q.prime q.exp := (rfl)

noncomputable instance instFieldFq (q : OddPrimePow) : Field (Fq q) :=
  inferInstanceAs (Field (GaloisField q.prime q.exp))

instance instFiniteFq (q : OddPrimePow) : Finite (Fq q) :=
  inferInstanceAs (Finite (GaloisField q.prime q.exp))

noncomputable instance instFintypeFq (q : OddPrimePow) : Fintype (Fq q) := Fintype.ofFinite (Fq q)

instance instCharPFq (q : OddPrimePow) : CharP (Fq q) q.prime :=
  inferInstanceAs (CharP (GaloisField q.prime q.exp) q.prime)

/-- `Nat.card` of the canonical finite field `Fq q` equals `q`. -/
theorem natCard_Fq (q : OddPrimePow) : Nat.card (Fq q) = q.1 := by
  rw [Fq_def, GaloisField.card q.prime q.exp q.exp_ne_zero, q.prime_pow_exp]

/-- `Fintype.card` of the canonical finite field `Fq q` equals `q`. -/
@[simp] theorem card_Fq (q : OddPrimePow) : Fintype.card (Fq q) = q.1 := by
  rw [← Nat.card_eq_fintype_card, natCard_Fq]

/-- The ring characteristic of `Fq q` is `q.prime`. -/
@[simp] theorem ringChar_Fq (q : OddPrimePow) : ringChar (Fq q) = q.prime :=
  ringChar.eq (Fq q) q.prime

/-- The ring characteristic of `Fq q` is not `2`. -/
theorem ringChar_Fq_ne_two (q : OddPrimePow) : ringChar (Fq q) ≠ 2 :=
  ringChar_Fq q ▸ q.prime_ne_two

/-- The canonical degree-two extension `𝔽_{q^2}` of a finite field `F`, defined as
`FiniteField.Extension F (ringChar F) 2`. -/
def QuadraticExt (F : Type) [Field F] [Finite F] : Type :=
  let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  FiniteField.Extension F (ringChar F) 2

/-- Unfolding equation for `QuadraticExt`. -/
theorem QuadraticExt_def (F : Type) [Field F] [Finite F] :
    QuadraticExt F =
      (let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
       FiniteField.Extension F (ringChar F) 2) := (rfl)

noncomputable instance instFieldQuadraticExt (F : Type) [Field F] [Finite F] :
    Field (QuadraticExt F) :=
  let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  inferInstanceAs (Field (FiniteField.Extension F (ringChar F) 2))

instance instFiniteQuadraticExt (F : Type) [Field F] [Finite F] : Finite (QuadraticExt F) :=
  let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  inferInstanceAs (Finite (FiniteField.Extension F (ringChar F) 2))

noncomputable instance instFintypeQuadraticExt (F : Type) [Field F] [Fintype F] :
    Fintype (QuadraticExt F) := Fintype.ofFinite (QuadraticExt F)

noncomputable instance instAlgebraQuadraticExt (F : Type) [Field F] [Finite F] :
    Algebra F (QuadraticExt F) :=
  let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  inferInstanceAs (Algebra F (FiniteField.Extension F (ringChar F) 2))

/-- The degree of `QuadraticExt F` over `F` is `2`. -/
@[simp]
theorem finrank_quadraticExt (F : Type) [Field F] [Finite F] :
    Module.finrank F (QuadraticExt F) = 2 :=
  let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  FiniteField.finrank_extension F (ringChar F) 2

instance instIsQuadraticExtensionQuadraticExt (F : Type) [Field F] [Finite F] :
    Algebra.IsQuadraticExtension F (QuadraticExt F) where
  finrank_eq_two' := finrank_quadraticExt F

/-- `Nat.card` of `QuadraticExt F` is `Nat.card F ^ 2`. -/
@[simp]
theorem natCard_quadraticExt (F : Type) [Field F] [Finite F] :
    Nat.card (QuadraticExt F) = Nat.card F ^ 2 :=
  let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  FiniteField.natCard_extension F (ringChar F) 2

/-- `Fintype.card` of `QuadraticExt F` is `Fintype.card F ^ 2`. -/
@[simp]
theorem card_quadraticExt (F : Type) [Field F] [Fintype F] :
    Fintype.card (QuadraticExt F) = Fintype.card F ^ 2 := by
  rw [← Nat.card_eq_fintype_card, natCard_quadraticExt, Nat.card_eq_fintype_card]

/-! ### Divisibility in the ring of algebraic integers and cyclotomic evaluations -/

/-- A complex number `z` is divisible by `n : ℕ` in the ring of algebraic integers if `z = n * w`
for some `w : ℂ` integral over `ℤ`. -/
def IsAlgIntDivisibleBy (n : ℕ) (z : ℂ) : Prop := ∃ w : ℂ, IsIntegral ℤ w ∧ z = (n : ℂ) * w

/-- Unfolding characterization of `IsAlgIntDivisibleBy`. -/
theorem isAlgIntDivisibleBy_def (n : ℕ) (z : ℂ) :
    IsAlgIntDivisibleBy n z ↔ ∃ w : ℂ, IsIntegral ℤ w ∧ z = (n : ℂ) * w := Iff.rfl

/-- Every algebraic integer divisibility witness implies `z` itself is integral over `ℤ`. -/
theorem IsAlgIntDivisibleBy.isIntegral {n : ℕ} {z : ℂ} (h : IsAlgIntDivisibleBy n z) :
    IsIntegral ℤ z := by
  rcases h with ⟨w, hw, rfl⟩
  have hn : IsIntegral ℤ (n : ℂ) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (n : ℤ)))
  exact hn.mul hw

/-- For `n ≠ 0`, `z` is divisible by `n` as an algebraic integer iff `z / (n : ℂ)` is integral. -/
@[simp]
theorem isAlgIntDivisibleBy_iff_div_isIntegral {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    IsAlgIntDivisibleBy n z ↔ IsIntegral ℤ (z / (n : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact ⟨fun ⟨w, hw, hz⟩ => by rwa [hz, mul_div_cancel_left₀ w hnC],
    fun hdiv => ⟨z / (n : ℂ), hdiv, (mul_div_cancel₀ z hnC).symm⟩⟩

/-- Zero is divisible by every natural number in the ring of algebraic integers. -/
@[simp]
theorem isAlgIntDivisibleBy_zero (n : ℕ) : IsAlgIntDivisibleBy n 0 :=
  ⟨0, isIntegral_zero, (mul_zero _).symm⟩

/-- Every algebraic integer is divisible by `1` in the ring of algebraic integers. -/
theorem isAlgIntDivisibleBy_one_iff (z : ℂ) : IsAlgIntDivisibleBy 1 z ↔ IsIntegral ℤ z := by
  rw [isAlgIntDivisibleBy_def]; simp

/-- Invariance of algebraic-integer divisibility under restricting to any intermediate field
`K` between `ℚ` and `ℂ`: for `x : K` and `n ≠ 0`, `n` divides `(x : ℂ)` in the ring of algebraic
integers of `ℂ` if and only if `x = n * y` for some `y : K` integral over `ℤ`. -/
theorem isAlgIntDivisibleBy_coe_intermediateField_iff (K : IntermediateField ℚ ℂ) {n : ℕ}
    (hn : n ≠ 0) (x : K) :
    IsAlgIntDivisibleBy n (x : ℂ) ↔ ∃ y : K, IsIntegral ℤ y ∧ x = (n : K) * y := by
  rw [isAlgIntDivisibleBy_iff_div_isIntegral hn]
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcast : ((x : ℂ) / (n : ℂ)) = algebraMap K ℂ (x / (n : K)) := by simp
  rw [hcast, isIntegral_algebraMap_iff (A := K) (B := ℂ)]
  exact ⟨fun hdiv => ⟨x / (n : K), hdiv, (mul_div_cancel₀ x hnK).symm⟩,
    fun ⟨y, hy, hx⟩ => by rwa [hx, mul_div_cancel_left₀ y hnK]⟩

/-- Negation preserves divisibility in the ring of algebraic integers. -/
@[simp]
theorem isAlgIntDivisibleBy_neg_iff (n : ℕ) (z : ℂ) :
    IsAlgIntDivisibleBy n (-z) ↔ IsAlgIntDivisibleBy n z :=
  ⟨fun ⟨w, hw, hz⟩ => ⟨-w, hw.neg, by linear_combination -hz⟩,
   fun ⟨w, hw, hz⟩ => ⟨-w, hw.neg, by linear_combination -hz⟩⟩

/-- Addition of elements divisible by `n` in the ring of algebraic integers is divisible by `n`. -/
theorem IsAlgIntDivisibleBy.add {n : ℕ} {z₁ z₂ : ℂ} (h₁ : IsAlgIntDivisibleBy n z₁)
    (h₂ : IsAlgIntDivisibleBy n z₂) : IsAlgIntDivisibleBy n (z₁ + z₂) := by
  rcases h₁ with ⟨w₁, hw₁, rfl⟩; rcases h₂ with ⟨w₂, hw₂, rfl⟩
  exact ⟨w₁ + w₂, hw₁.add hw₂, (mul_add _ _ _).symm⟩

/-- Multiplication by any algebraic integer preserves divisibility by `n`. -/
theorem IsAlgIntDivisibleBy.mul_of_isIntegral_left {n : ℕ} {u z : ℂ} (hu : IsIntegral ℤ u)
    (hz : IsAlgIntDivisibleBy n z) : IsAlgIntDivisibleBy n (u * z) := by
  rcases hz with ⟨w, hw, rfl⟩; exact ⟨u * w, hu.mul hw, by ring⟩

/-- Multiplication on the right by any algebraic integer preserves divisibility by `n`. -/
theorem IsAlgIntDivisibleBy.mul_of_isIntegral_right {n : ℕ} {z u : ℂ}
    (hz : IsAlgIntDivisibleBy n z) (hu : IsIntegral ℤ u) : IsAlgIntDivisibleBy n (z * u) :=
  mul_comm z u ▸ hz.mul_of_isIntegral_left hu

/-- Multiplying on the left by an algebraic unit `u` (where both `u` and `u⁻¹` are integral over
`ℤ`) leaves algebraic-integer divisibility unchanged. -/
theorem isAlgIntDivisibleBy_mul_unit_left_iff {n : ℕ} {u : ℂ} (hu : u ≠ 0)
    (hu_int : IsIntegral ℤ u) (hu_inv_int : IsIntegral ℤ u⁻¹) (z : ℂ) :
    IsAlgIntDivisibleBy n (u * z) ↔ IsAlgIntDivisibleBy n z := by
  refine ⟨fun h => ?_, fun h => h.mul_of_isIntegral_left hu_int⟩
  have h' := h.mul_of_isIntegral_left hu_inv_int
  rwa [← mul_assoc, inv_mul_cancel₀ hu, one_mul] at h'

/-- Multiplying on the right by an algebraic unit `u` leaves algebraic-integer divisibility
unchanged. -/
theorem isAlgIntDivisibleBy_mul_unit_right_iff {n : ℕ} {u : ℂ} (hu : u ≠ 0)
    (hu_int : IsIntegral ℤ u) (hu_inv_int : IsIntegral ℤ u⁻¹) (z : ℂ) :
    IsAlgIntDivisibleBy n (z * u) ↔ IsAlgIntDivisibleBy n z :=
  mul_comm z u ▸ isAlgIntDivisibleBy_mul_unit_left_iff hu hu_int hu_inv_int z

/-- Any root of unity `ζ : ℂ` (`ζ ^ m = 1` with `m ≠ 0`) is an algebraic unit: both `ζ` and `ζ⁻¹`
are integral over `ℤ`. -/
private theorem isIntegral_and_inv_of_pow_eq_one {ζ : ℂ} {m : ℕ} (hm : m ≠ 0) (hζ : ζ ^ m = 1) :
    ζ ≠ 0 ∧ IsIntegral ℤ ζ ∧ IsIntegral ℤ ζ⁻¹ := by
  have hne : ζ ≠ 0 := fun h0 => zero_ne_one ((zero_pow hm).symm.trans (h0 ▸ hζ))
  have hmonic : (X ^ m - C 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hm
  have hinv_pow : ζ⁻¹ ^ m = 1 := by rw [inv_pow, hζ, inv_one]
  exact ⟨hne, ⟨X ^ m - C 1, hmonic, by simp [hζ]⟩, ⟨X ^ m - C 1, hmonic, by simp [hinv_pow]⟩⟩

/-- Multiplying on the left by a root of unity preserves and reflects algebraic-integer
divisibility. -/
theorem isAlgIntDivisibleBy_mul_of_pow_eq_one_left {n m : ℕ} {ζ : ℂ} (hm : m ≠ 0)
    (hζ : ζ ^ m = 1) (z : ℂ) : IsAlgIntDivisibleBy n (ζ * z) ↔ IsAlgIntDivisibleBy n z := by
  obtain ⟨hne, hint, hint_inv⟩ := isIntegral_and_inv_of_pow_eq_one hm hζ
  exact isAlgIntDivisibleBy_mul_unit_left_iff hne hint hint_inv z

/-- Multiplying on the right by a root of unity preserves and reflects algebraic-integer
divisibility. -/
theorem isAlgIntDivisibleBy_mul_of_pow_eq_one_right {n m : ℕ} {ζ : ℂ} (hm : m ≠ 0)
    (hζ : ζ ^ m = 1) (z : ℂ) : IsAlgIntDivisibleBy n (z * ζ) ↔ IsAlgIntDivisibleBy n z :=
  mul_comm z ζ ▸ isAlgIntDivisibleBy_mul_of_pow_eq_one_left hm hζ z

/-- If `m ∣ n` and `n` divides `z` in the ring of algebraic integers, then `m` divides `z`. -/
theorem IsAlgIntDivisibleBy.of_dvd {m n : ℕ} (hmn : m ∣ n) {z : ℂ}
    (hz : IsAlgIntDivisibleBy n z) : IsAlgIntDivisibleBy m z := by
  rcases hmn with ⟨k, rfl⟩; rcases hz with ⟨w, hw, rfl⟩
  have hk : IsIntegral ℤ (k : ℂ) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (k : ℤ)))
  exact ⟨(k : ℂ) * w, hk.mul hw, by push_cast; ring⟩

/-- Monotonicity in the exponent: `1 ≤ r` implies divisibility by `n` from `n ^ r`. -/
theorem IsAlgIntDivisibleBy.of_pow {n r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : IsAlgIntDivisibleBy (n ^ r) z) : IsAlgIntDivisibleBy n z :=
  hz.of_dvd (dvd_pow_self n (by omega))

/-- Contrapositive power monotonicity: non-divisibility by `n` implies non-divisibility by `n ^ r`.
-/
theorem not_isAlgIntDivisibleBy_pow {n r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : ¬ IsAlgIntDivisibleBy n z) : ¬ IsAlgIntDivisibleBy (n ^ r) z :=
  fun h => hz (h.of_pow hr)

/-- Evaluation of the cyclotomic polynomial `Φ_n(1)` at `1` for `n = 1`. -/
theorem eval_one_cyclotomic_one : (Polynomial.cyclotomic 1 ℤ).eval 1 = 0 := by
  simp [Polynomial.cyclotomic_one]

/-- Evaluation of the cyclotomic polynomial `Φ_{p^r}(1) = p` for any prime `p` and `1 ≤ r`. -/
theorem eval_one_cyclotomic_prime_pow_eq {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (Polynomial.cyclotomic (p ^ r) ℤ).eval 1 = (p : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm 1 k]; exact Polynomial.eval_one_cyclotomic_prime_pow k

/-- Evaluation of `Φ_n(1) = 1` when `1 < n` and `n` is not a prime power. -/
theorem eval_one_cyclotomic_of_not_isPrimePow {n : ℕ} (hn1 : 1 < n) (hnp : ¬ IsPrimePow n) :
    (Polynomial.cyclotomic n ℤ).eval 1 = 1 := by
  refine Polynomial.eval_one_cyclotomic_not_prime_pow fun {p} hp k hk => ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero] at hk; omega
  · exact hnp ⟨p, k, hp.prime, Nat.pos_of_ne_zero hk0, hk⟩

/-- Complete three-case formula for `Φ_n(1)` (`n ≥ 1`): `0` for `n = 1`, `n.minFac` when `n` is a
prime power, and `1` otherwise. -/
theorem eval_one_cyclotomic_eq {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.cyclotomic n ℤ).eval 1 =
      if n = 1 then 0 else if IsPrimePow n then (n.minFac : ℤ) else 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp
  · rw [ite_eq_right hn1.ne']
    by_cases hpp : IsPrimePow n
    · rw [ite_eq_left hpp]
      have hfac := hpp.minFac_pow_factorization_eq
      have hp : n.minFac.Prime := Nat.minFac_prime hn1.ne'
      have hexp : 1 ≤ n.factorization n.minFac :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩))
      conv_lhs => rw [← hfac]
      exact eval_one_cyclotomic_prime_pow_eq hp hexp
    · rw [ite_eq_right hpp]
      exact eval_one_cyclotomic_of_not_isPrimePow hn1 hpp

/-- Alternating geometric sum `∑_{i=0}^{2k} (-1)^i = 1`. -/
private theorem sum_range_odd_neg_one_pow (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Finset.sum_range_add, ih]
    simp [Finset.sum_range_succ, pow_add]

/-- Evaluation of `|Φ_m(-1)| = 1` for odd `m ≥ 3`. -/
private theorem eval_neg_one_cyclotomic_odd {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) :
    ((Polynomial.cyclotomic m ℤ).eval (-1)).natAbs = 1 := by
  have hm_pos : 0 < m := by omega
  have hprod :=
    congrArg (Polynomial.eval (-1 : ℤ)) (Polynomial.prod_cyclotomic_eq_geom_sum hm_pos ℤ)
  rw [Polynomial.eval_prod, Polynomial.eval_geom_sum] at hprod
  have hgeom : (∑ i ∈ Finset.range m, (-1 : ℤ) ^ i) = 1 := by
    rcases hodd with ⟨k, rfl⟩; exact sum_range_odd_neg_one_pow k
  rw [hgeom] at hprod
  have hmem : m ∈ m.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩⟩
  have hdvd_prod : (Polynomial.cyclotomic m ℤ).eval (-1) ∣
      ∏ j ∈ m.divisors.erase 1, (Polynomial.cyclotomic j ℤ).eval (-1) :=
    Finset.dvd_prod_of_mem (fun j => (Polynomial.cyclotomic j ℤ).eval (-1)) hmem
  have hdvd1 : (Polynomial.cyclotomic m ℤ).eval (-1) ∣ 1 := by rwa [hprod] at hdvd_prod
  exact Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hdvd1)

/-- Evaluation of `|Φ_{2n}(-1)| = |Φ_n(1)|` for odd `n ≥ 3`. -/
private theorem natAbs_eval_neg_one_cyclotomic_two_mul_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    ((Polynomial.cyclotomic (2 * n) ℤ).eval (-1)).natAbs =
      ((Polynomial.cyclotomic n ℤ).eval 1).natAbs := by
  have hndvd : ¬ 2 ∣ n := fun hdvd => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  have heval := congrArg (Polynomial.eval (-1 : ℤ))
    (Polynomial.cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hndvd ℤ)
  rw [Polynomial.expand_eval, neg_one_sq, Polynomial.eval_mul, mul_comm n 2] at heval
  have hnat := congrArg Int.natAbs heval
  rw [Int.natAbs_mul, eval_neg_one_cyclotomic_odd hn3 hodd, mul_one] at hnat
  exact hnat.symm

/-- Neither `1` nor a prime `p` is divisible by the square of a prime `ℓ`. -/
private theorem not_prime_sq_dvd_eval_one_cyclotomic {n ℓ : ℕ} (hn2 : 2 ≤ n) (hℓ : ℓ.Prime) :
    ¬ ℓ ^ 2 ∣ ((Polynomial.cyclotomic n ℤ).eval 1).natAbs := by
  rw [eval_one_cyclotomic_eq (by omega : 1 ≤ n), ite_eq_right (by omega : n ≠ 1)]
  by_cases hpp : IsPrimePow n
  · rw [ite_eq_left hpp, Int.natAbs_natCast]
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    intro hdvd
    have hℓ_dvd : ℓ ∣ n.minFac := dvd_trans (dvd_pow_self ℓ (by decide : 2 ≠ 0)) hdvd
    have hℓ_eq : n.minFac = ℓ := (hp.dvd_iff_eq hℓ.ne_one).mp hℓ_dvd
    rw [← hℓ_eq] at hdvd
    have hle := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  · rw [ite_eq_right hpp, Int.natAbs_one]
    intro hdvd
    have hge : 4 ≤ ℓ ^ 2 := by nlinarith [hℓ.two_le]
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdvd
    omega

/-- For every `m ≥ 3`, the integer `|Φ_m(-1)|` is never divisible by the square of a prime `ℓ`. -/
private theorem not_prime_sq_dvd_natAbs_eval_neg_one_cyclotomic {m ℓ : ℕ} (hm : 3 ≤ m)
    (hℓ : ℓ.Prime) : ¬ ℓ ^ 2 ∣ ((Polynomial.cyclotomic m ℤ).eval (-1)).natAbs := by
  by_cases hodd : Odd m
  · rw [eval_neg_one_cyclotomic_odd hm hodd]
    intro hdvd
    have hge : 4 ≤ ℓ ^ 2 := by nlinarith [hℓ.two_le]
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdvd
    omega
  · have heven : Even m := Nat.not_odd_iff_even.mp hodd
    obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n :=
      ⟨m / 2, (Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)).symm⟩
    by_cases hn_odd : Odd n
    · have hn3 : 3 ≤ n := by rcases hn_odd with ⟨k, rfl⟩; omega
      rw [natAbs_eval_neg_one_cyclotomic_two_mul_odd hn3 hn_odd]
      exact not_prime_sq_dvd_eval_one_cyclotomic (by omega) hℓ
    · have h2dvd : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn_odd)
      have heval := congrArg (Polynomial.eval (-1 : ℤ))
        (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two h2dvd ℤ)
      rw [Polynomial.expand_eval, neg_one_sq, mul_comm n 2] at heval
      have hn2 : 2 ≤ n := by rcases h2dvd with ⟨t, rfl⟩; omega
      rw [← heval]
      exact not_prime_sq_dvd_eval_one_cyclotomic hn2 hℓ

/-- For a primitive `m`-th root of unity `ζ : ℂ` with `3 ≤ m` and a prime `ℓ`, `(1 + ζ) / ℓ` is
never integral over `ℤ`. -/
private theorem not_isIntegral_one_add_div_prime_of_three_le {ζ : ℂ} {m ℓ : ℕ}
    (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ m) (hℓ : ℓ.Prime) :
    ¬ IsIntegral ℤ ((1 + ζ) / (ℓ : ℂ)) := by
  intro ⟨P, hP_monic, hP_eval⟩
  have hm_pos : 0 < m := by omega
  let Q : ℚ[X] := (P.map (algebraMap ℤ ℚ)).comp ((1 + X) * C (ℓ : ℚ)⁻¹)
  have haeval_Q : ∀ η : ℂ, Polynomial.aeval η Q =
      Polynomial.eval₂ (algebraMap ℤ ℂ) ((1 + η) / (ℓ : ℂ)) P := fun η => by
    rw [← Polynomial.aeval_def, Polynomial.aeval_comp, Polynomial.aeval_map_algebraMap]
    congr 1; simp [div_eq_mul_inv]
  have hdvd : Polynomial.cyclotomic m ℚ ∣ Q := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hm_pos]
    exact minpoly.dvd ℚ ζ ((haeval_Q ζ).trans hP_eval)
  have hall_int : ∀ η ∈ primitiveRoots m ℂ, IsIntegral ℤ ((1 + η) / (ℓ : ℂ)) := by
    intro η hη
    refine ⟨P, hP_monic, ?_⟩
    rw [← haeval_Q]
    rcases hdvd with ⟨R, hR⟩
    have hr := ((mem_primitiveRoots hm_pos).mp hη).isRoot_cyclotomic hm_pos
    have hη_cyc : Polynomial.aeval η (Polynomial.cyclotomic m ℚ) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact hr
    rw [hR, map_mul, hη_cyc, zero_mul]
  have hprod_int : IsIntegral ℤ (∏ η ∈ primitiveRoots m ℂ, ((1 + η) / (ℓ : ℂ))) :=
    Subalgebra.prod_mem (integralClosure ℤ ℂ) hall_int
  have hcard : (primitiveRoots m ℂ).card = m.totient := hζ.card_primitiveRoots
  have heven_tot : Even m.totient := Nat.totient_even (by omega : 2 < m)
  have hprod_num : (∏ η ∈ primitiveRoots m ℂ, (1 + η)) =
      (((Polynomial.cyclotomic m ℤ).eval (-1) : ℤ) : ℂ) := by
    have hcyc := congrArg (Polynomial.eval (-1 : ℂ))
      (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [Polynomial.eval_prod] at hcyc
    have hfactor : (∏ η ∈ primitiveRoots m ℂ, Polynomial.eval (-1 : ℂ) (X - C η)) =
        (-1 : ℂ) ^ (primitiveRoots m ℂ).card * ∏ η ∈ primitiveRoots m ℂ, (1 + η) := by
      have hterm : ∀ η : ℂ, Polynomial.eval (-1 : ℂ) (X - C η) = (-1 : ℂ) * (1 + η) := fun η => by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hcard, heven_tot.neg_one_pow, one_mul] at hfactor
    have hmap : Polynomial.eval (-1 : ℂ) (Polynomial.cyclotomic m ℂ) =
        (((Polynomial.cyclotomic m ℤ).eval (-1) : ℤ) : ℂ) := by
      simpa using (Polynomial.cyclotomic.eval_apply (-1 : ℤ) m (Int.castRingHom ℂ))
    rw [← hfactor, ← hcyc, hmap]
  have hprod_eq : (∏ η ∈ primitiveRoots m ℂ, ((1 + η) / (ℓ : ℂ))) =
      algebraMap ℚ ℂ
        ((((Polynomial.cyclotomic m ℤ).eval (-1) : ℤ) : ℚ) / ((ℓ ^ m.totient : ℕ) : ℚ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard, hprod_num]; simp
  rw [hprod_eq, isIntegral_algebraMap_iff (A := ℚ) (B := ℂ),
    IsIntegrallyClosed.isIntegral_iff] at hprod_int
  obtain ⟨z, hz⟩ := hprod_int
  have hℓpow_ne : ((ℓ ^ m.totient : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hℓ.ne_zero)
  have hz_rat : (z : ℚ) = (((Polynomial.cyclotomic m ℤ).eval (-1) : ℤ) : ℚ) /
      ((ℓ ^ m.totient : ℕ) : ℚ) := by simpa using hz
  have hz' : (z : ℚ) * ((ℓ ^ m.totient : ℕ) : ℚ) =
      (((Polynomial.cyclotomic m ℤ).eval (-1) : ℤ) : ℚ) := (eq_div_iff hℓpow_ne).mp hz_rat
  have hz_int : ((ℓ ^ m.totient : ℕ) : ℤ) * z = (Polynomial.cyclotomic m ℤ).eval (-1) := by
    have h1 : z * ((ℓ ^ m.totient : ℕ) : ℤ) = (Polynomial.cyclotomic m ℤ).eval (-1) := by
      exact_mod_cast hz'
    rw [mul_comm]; exact h1
  have hdvd_nat : ℓ ^ m.totient ∣ ((Polynomial.cyclotomic m ℤ).eval (-1)).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ⟨z, hz_int.symm⟩
  have htot_ge2 : 2 ≤ m.totient := by
    have hpos : 0 < m.totient := Nat.totient_pos.mpr hm_pos
    rcases heven_tot with ⟨t, ht⟩; omega
  exact not_prime_sq_dvd_natAbs_eval_neg_one_cyclotomic hm hℓ
    (dvd_trans (pow_dvd_pow ℓ htot_ge2) hdvd_nat)

/-- For any root of unity `ζ : ℂ` (`ζ ^ k = 1` for some `k > 0`) and prime `ℓ`, `(1 + ζ) / ℓ` is
integral over `ℤ` if and only if either `ζ = -1`, or `ℓ = 2` and `ζ = 1`. -/
theorem isIntegral_one_add_div_prime_iff {ζ : ℂ} {ℓ : ℕ} (hζ : ∃ k : ℕ, 0 < k ∧ ζ ^ k = 1)
    (hℓ : ℓ.Prime) :
    IsIntegral ℤ ((1 + ζ) / (ℓ : ℂ)) ↔ ζ = -1 ∨ ℓ = 2 ∧ ζ = 1 := by
  constructor
  · intro hint
    obtain ⟨k, hk_pos, hk_pow⟩ := hζ
    have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, hk_pow⟩
    have hm_pos : 0 < orderOf ζ := hfin.orderOf_pos
    have hprim : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
    by_cases hm3 : 3 ≤ orderOf ζ
    · exact False.elim (not_isIntegral_one_add_div_prime_of_three_le hm3 hprim hℓ hint)
    · rcases (by omega : orderOf ζ = 1 ∨ orderOf ζ = 2) with hm1 | hm2
      · have hζ1 : ζ = 1 := orderOf_eq_one_iff.mp hm1
        subst hζ1
        have hrat : ((1 + (1 : ℂ)) / (ℓ : ℂ)) = algebraMap ℚ ℂ ((2 : ℚ) / (ℓ : ℚ)) := by norm_num
        rw [hrat, isIntegral_algebraMap_iff (A := ℚ) (B := ℂ),
          IsIntegrallyClosed.isIntegral_iff] at hint
        obtain ⟨z, hz⟩ := hint
        have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hz_rat : (z : ℚ) = (2 : ℚ) / (ℓ : ℚ) := by simpa using hz
        have hz_int : (ℓ : ℤ) * z = 2 := by
          have h1 : z * (ℓ : ℤ) = 2 := by exact_mod_cast (eq_div_iff hℓQ).mp hz_rat
          rw [mul_comm]; exact h1
        have hdvd2 : ℓ ∣ 2 := Int.ofNat_dvd.mp ⟨z, hz_int.symm⟩
        exact Or.inr ⟨((Nat.prime_two.dvd_iff_eq hℓ.ne_one).mp hdvd2).symm, rfl⟩
      · have hsq : ζ ^ 2 = 1 := hm2 ▸ pow_orderOf_eq_one ζ
        have hne1 : ζ ≠ 1 := fun h1 => by rw [orderOf_eq_one_iff.mpr h1] at hm2; omega
        exact Or.inl ((sq_eq_one_iff.mp hsq).resolve_left hne1)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp [isIntegral_zero]
    · norm_num; exact isIntegral_one

/-- Reformulation of the root-of-unity divisibility lemma in terms of `IsAlgIntDivisibleBy`: for
any root of unity `ζ : ℂ` (`ζ ^ k = 1` with `0 < k`) and prime `ℓ`, `ℓ` divides `1 + ζ` in the
ring of algebraic integers if and only if `ζ = -1` or (`ℓ = 2` and `ζ = 1`). -/
theorem isAlgIntDivisibleBy_one_add_of_exists_pow_eq_one_iff {ζ : ℂ} {ℓ : ℕ}
    (hζ : ∃ k : ℕ, 0 < k ∧ ζ ^ k = 1) (hℓ : ℓ.Prime) :
    IsAlgIntDivisibleBy ℓ (1 + ζ) ↔ ζ = -1 ∨ ℓ = 2 ∧ ζ = 1 := by
  rw [isAlgIntDivisibleBy_iff_div_isIntegral hℓ.ne_zero]
  exact isIntegral_one_add_div_prime_iff hζ hℓ

/-- Root-of-unity divisibility criterion for a fixed exponent `m > 0` with `ζ ^ m = 1`. -/
theorem isAlgIntDivisibleBy_one_add_of_pow_eq_one_iff {ζ : ℂ} {m ℓ : ℕ} (hm : 0 < m)
    (hζ : ζ ^ m = 1) (hℓ : ℓ.Prime) :
    IsAlgIntDivisibleBy ℓ (1 + ζ) ↔ ζ = -1 ∨ ℓ = 2 ∧ ζ = 1 :=
  isAlgIntDivisibleBy_one_add_of_exists_pow_eq_one_iff ⟨m, hm, hζ⟩ hℓ

/-! ### Irreducible representations, character tables, and entry densities -/

/-- The class character `χ_π : ConjClasses G → ℂ` of an isomorphism class
`π : TauCeti.SimpleFDRepClasses ℂ G` of complex irreducible representations of `G`. -/
noncomputable def simpleClassChar {G : Type*} [Group G]
    (π : TauCeti.SimpleFDRepClasses ℂ G) : ConjClasses G → ℂ :=
  TauCeti.SimpleFDRepClasses.lift
    (fun X _ => TauCeti.ClassFunction.toConjClasses (TauCeti.ClassFunction.ofFDRep X))
    (fun _ _ _ _ ⟨e⟩ => by
      ext C; obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
      simp [congrFun (FDRep.char_iso e) g]) π

/-- Unfolding characterization of `simpleClassChar` via `SimpleFDRepClasses.lift`. -/
theorem simpleClassChar_def {G : Type*} [Group G] (π : TauCeti.SimpleFDRepClasses ℂ G) :
    simpleClassChar π =
      TauCeti.SimpleFDRepClasses.lift
        (fun X _ => TauCeti.ClassFunction.toConjClasses (TauCeti.ClassFunction.ofFDRep X))
        (fun _ _ _ _ ⟨e⟩ => by
          ext C; obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
          simp [congrFun (FDRep.char_iso e) g]) π := (rfl)

/-- Evaluating `simpleClassChar` on the isomorphism class of a simple object `X` and the conjugacy
class of `g` yields `X.character g`. -/
@[simp]
theorem simpleClassChar_mk {G : Type*} [Group G] (X : FDRep ℂ G) [Simple X] (g : G) :
    simpleClassChar (TauCeti.SimpleFDRepClasses.mk X) (ConjClasses.mk g) = X.character g := by
  rw [simpleClassChar_def, TauCeti.SimpleFDRepClasses.lift_mk,
    TauCeti.ClassFunction.toConjClasses_mk, TauCeti.ClassFunction.ofFDRep_apply]

/-- Every entry of `TauCeti.characterTable ℂ G` for a finite group `G` is an algebraic integer. -/
theorem isIntegral_characterTable_entry {G : Type*} [Group G] [Finite G]
    [Invertible (Nat.card G : ℂ)] (i : Fin (Nat.card (ConjClasses G))) (C : ConjClasses G) :
    IsIntegral ℤ (TauCeti.characterTable ℂ G i C) := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [TauCeti.characterTable_apply, ← TauCeti.character_irreducibleRepresentation ℂ i]
  exact Representation.isIntegral_char _ (isOfFinOrder_of_finite g).orderOf_pos.ne'
    (pow_orderOf_eq_one g)

/-- Every value of `simpleClassChar` on a finite group `G` is an algebraic integer. -/
theorem isIntegral_simpleClassChar {G : Type*} [Group G] [Finite G]
    (π : TauCeti.SimpleFDRepClasses ℂ G) (C : ConjClasses G) :
    IsIntegral ℤ (simpleClassChar π C) := by
  induction π using TauCeti.SimpleFDRepClasses.ind with
  | h X hX =>
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [simpleClassChar_mk]
    exact Representation.isIntegral_char X.ρ (isOfFinOrder_of_finite g).orderOf_pos.ne'
      (pow_orderOf_eq_one g)

/-- Well-defined map from `SimpleFDRepClasses ℂ G` to `irreducibleCharacters ℂ G`. -/
private noncomputable def simpleFDRepClassesToIrreducibleCharacters (G : Type*) [Group G] :
    TauCeti.SimpleFDRepClasses ℂ G → TauCeti.irreducibleCharacters ℂ G :=
  TauCeti.SimpleFDRepClasses.lift
    (fun X _ => ⟨X.character, FDRep.character_mem_irreducibleCharacters X⟩)
    (fun _ _ _ _ ⟨e⟩ => Subtype.ext (FDRep.char_iso e))

/-- Canonical bijection between isomorphism classes of simple `FDRep ℂ G` objects (`Irr(G)`) and
`TauCeti.irreducibleCharacters ℂ G` for any finite group `G`. -/
noncomputable def simpleFDRepClassesEquivIrreducibleCharacters (G : Type*) [Group G] [Finite G] :
    TauCeti.SimpleFDRepClasses ℂ G ≃ TauCeti.irreducibleCharacters ℂ G :=
  Equiv.ofBijective (simpleFDRepClassesToIrreducibleCharacters G)
    ⟨fun π₁ π₂ h => by
      induction π₁ using TauCeti.SimpleFDRepClasses.ind with
      | h X hX =>
        induction π₂ using TauCeti.SimpleFDRepClasses.ind with
        | h Y hY =>
          have hchar : X.character = Y.character := by
            simpa [simpleFDRepClassesToIrreducibleCharacters] using congrArg Subtype.val h
          exact (TauCeti.SimpleFDRepClasses.mk_eq_mk_iff X Y).mpr
            (FDRep.nonempty_iso_of_character_eq X Y hchar),
     fun f => by
      rcases TauCeti.mem_irreducibleCharacters_iff.mp f.2 with ⟨n, ρ, hρ, hchar⟩
      have hsimple : Simple (FDRep.of ρ) :=
        (FDRep.simple_iff_isIrreducible (FDRep.of ρ)).mpr hρ
      refine ⟨@TauCeti.SimpleFDRepClasses.mk ℂ G _ _ (FDRep.of ρ) hsimple, Subtype.ext ?_⟩
      simpa [simpleFDRepClassesToIrreducibleCharacters] using hchar⟩

/-- Unfolding characterization of `simpleFDRepClassesEquivIrreducibleCharacters` on a simple object
representative. -/
@[simp]
theorem coe_simpleFDRepClassesEquivIrreducibleCharacters_mk {G : Type*} [Group G] [Finite G]
    (X : FDRep ℂ G) [Simple X] :
    ((simpleFDRepClassesEquivIrreducibleCharacters G (TauCeti.SimpleFDRepClasses.mk X)) : G → ℂ) =
      X.character := by
  simp [simpleFDRepClassesEquivIrreducibleCharacters, simpleFDRepClassesToIrreducibleCharacters]

/-- Unfolding equation for `simpleFDRepClassesEquivIrreducibleCharacters` evaluated at `g : G`. -/
theorem simpleFDRepClassesEquivIrreducibleCharacters_def {G : Type*} [Group G] [Finite G]
    (π : TauCeti.SimpleFDRepClasses ℂ G) (g : G) :
    ((simpleFDRepClassesEquivIrreducibleCharacters G π) : G → ℂ) g =
      simpleClassChar π (ConjClasses.mk g) := by
  induction π using TauCeti.SimpleFDRepClasses.ind with
  | h X hX => simp

scoped instance instFiniteSimpleFDRepClasses (G : Type*) [Group G] [Finite G] :
    Finite (TauCeti.SimpleFDRepClasses ℂ G) := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact Finite.of_equiv _ (simpleFDRepClassesEquivIrreducibleCharacters G).symm

/-- The number of isomorphism classes of complex irreducible representations of a finite group `G`
equals `Nat.card (ConjClasses G)`. -/
@[scoped simp]
theorem natCard_simpleFDRepClasses (G : Type*) [Group G] [Finite G] :
    Nat.card (TauCeti.SimpleFDRepClasses ℂ G) = Nat.card (ConjClasses G) := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [Nat.card_congr (simpleFDRepClassesEquivIrreducibleCharacters G),
    TauCeti.card_irreducibleCharacters]

/-- Canonical bijection between `TauCeti.SimpleFDRepClasses ℂ G` and the row index type
`Fin (Nat.card (ConjClasses G))` of `TauCeti.characterTable ℂ G`. -/
noncomputable def simpleFDRepClassesEquivFin (G : Type*) [Group G] [Finite G] :
    TauCeti.SimpleFDRepClasses ℂ G ≃ Fin (Nat.card (ConjClasses G)) :=
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  (simpleFDRepClassesEquivIrreducibleCharacters G).trans
    (TauCeti.finEquivIrreducibleCharacters ℂ G).symm

/-- Unfolding equation for `simpleFDRepClassesEquivFin`. -/
theorem simpleFDRepClassesEquivFin_def (G : Type*) [Group G] [Finite G] :
    simpleFDRepClassesEquivFin G =
      (let _ : Invertible (Nat.card G : ℂ) :=
         invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
       (simpleFDRepClassesEquivIrreducibleCharacters G).trans
         (TauCeti.finEquivIrreducibleCharacters ℂ G).symm) := (rfl)

/-- `TauCeti.characterTable ℂ G` at row `simpleFDRepClassesEquivFin G π` and column `C` equals
`simpleClassChar π C`. -/
@[simp]
theorem characterTable_simpleFDRepClassesEquivFin {G : Type*} [Group G] [Finite G]
    [Invertible (Nat.card G : ℂ)] (π : TauCeti.SimpleFDRepClasses ℂ G) (C : ConjClasses G) :
    TauCeti.characterTable ℂ G (simpleFDRepClassesEquivFin G π) C = simpleClassChar π C := by
  have hInv : (‹Invertible (Nat.card G : ℂ)›) =
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') := Subsingleton.elim _ _
  subst hInv
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [TauCeti.characterTable_apply, simpleFDRepClassesEquivFin_def, Equiv.trans_apply,
    ← TauCeti.coe_finEquivIrreducibleCharacters_apply, Equiv.apply_symm_apply,
    simpleFDRepClassesEquivIrreducibleCharacters_def]

/-- Number of entries in `TauCeti.characterTable ℂ G` not divisible by `n` in the ring of
algebraic integers. -/
noncomputable def nonDivEntryCount (G : Type*) [Group G] [Finite G] (n : ℕ) : ℕ :=
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
    ¬ IsAlgIntDivisibleBy n (TauCeti.characterTable ℂ G p.1 p.2)}

/-- Unfolding equation for `nonDivEntryCount`. -/
theorem nonDivEntryCount_def (G : Type*) [Group G] [Finite G] (n : ℕ) :
    nonDivEntryCount G n =
      (let _ : Invertible (Nat.card G : ℂ) :=
         invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
       Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
         ¬ IsAlgIntDivisibleBy n (TauCeti.characterTable ℂ G p.1 p.2)}) := (rfl)

/-- Number of entries in `TauCeti.characterTable ℂ G` divisible by `n` as algebraic integers. -/
noncomputable def divEntryCount (G : Type*) [Group G] [Finite G] (n : ℕ) : ℕ :=
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
    IsAlgIntDivisibleBy n (TauCeti.characterTable ℂ G p.1 p.2)}

/-- Unfolding equation for `divEntryCount`. -/
theorem divEntryCount_def (G : Type*) [Group G] [Finite G] (n : ℕ) :
    divEntryCount G n =
      (let _ : Invertible (Nat.card G : ℂ) :=
         invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
       Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
         IsAlgIntDivisibleBy n (TauCeti.characterTable ℂ G p.1 p.2)}) := (rfl)

/-- Number of zero entries in `TauCeti.characterTable ℂ G`. -/
noncomputable def zeroEntryCount (G : Type*) [Group G] [Finite G] : ℕ :=
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
    TauCeti.characterTable ℂ G p.1 p.2 = 0}

/-- Unfolding equation for `zeroEntryCount`. -/
theorem zeroEntryCount_def (G : Type*) [Group G] [Finite G] :
    zeroEntryCount G =
      (let _ : Invertible (Nat.card G : ℂ) :=
         invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
       Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
         TauCeti.characterTable ℂ G p.1 p.2 = 0}) := (rfl)

/-- Number of nonzero entries in `TauCeti.characterTable ℂ G`. -/
noncomputable def nonzeroEntryCount (G : Type*) [Group G] [Finite G] : ℕ :=
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
    TauCeti.characterTable ℂ G p.1 p.2 ≠ 0}

/-- Unfolding equation for `nonzeroEntryCount`. -/
theorem nonzeroEntryCount_def (G : Type*) [Group G] [Finite G] :
    nonzeroEntryCount G =
      (let _ : Invertible (Nat.card G : ℂ) :=
         invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
       Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
         TauCeti.characterTable ℂ G p.1 p.2 ≠ 0}) := (rfl)

/-- Partition of a finite type `α` into `{x // ¬ P x}` and `{x // P x}`. -/
private theorem natCard_not_add_natCard {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // ¬ P x} + Nat.card {x : α // P x} = Nat.card α := by
  classical
  rw [← Nat.card_sum, Nat.card_congr ((Equiv.sumComm _ _).trans (Equiv.sumCompl P))]

/-- Monotonicity of `Nat.card` on subtypes when `P x → Q x`. -/
private theorem natCard_subtype_mono {α : Type*} [Finite α] {P Q : α → Prop}
    (hPQ : ∀ x, P x → Q x) : Nat.card {x : α // P x} ≤ Nat.card {x : α // Q x} :=
  Nat.card_le_card_of_injective (fun p => ⟨p.1, hPQ p.1 p.2⟩) fun p₁ p₂ h => by
    cases p₁; cases p₂; cases h; rfl

/-- The counts of entries not divisible by `n` and divisible by `n` sum to the table size. -/
theorem nonDivEntryCount_add_divEntryCount (G : Type*) [Group G] [Finite G] (n : ℕ) :
    nonDivEntryCount G n + divEntryCount G n = Nat.card (ConjClasses G) ^ 2 := by
  rw [nonDivEntryCount_def, divEntryCount_def, natCard_not_add_natCard, Nat.card_prod,
    Nat.card_fin, sq]

/-- The counts of zero and nonzero entries sum to `Nat.card (ConjClasses G) ^ 2`. -/
theorem zeroEntryCount_add_nonzeroEntryCount (G : Type*) [Group G] [Finite G] :
    zeroEntryCount G + nonzeroEntryCount G = Nat.card (ConjClasses G) ^ 2 := by
  rw [zeroEntryCount_def, nonzeroEntryCount_def, add_comm, natCard_not_add_natCard, Nat.card_prod,
    Nat.card_fin, sq]

/-- Every finite group has at least one nonzero entry in its character table. -/
theorem nonzeroEntryCount_pos (G : Type*) [Group G] [Finite G] : 0 < nonzeroEntryCount G := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [nonzeroEntryCount_def]
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one ℂ G
  have hne : TauCeti.characterTable ℂ G i₀ (ConjClasses.mk 1) ≠ 0 := by
    rw [TauCeti.characterTable_apply, hi₀]; exact one_ne_zero
  have : Nonempty {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
      TauCeti.characterTable ℂ G p.1 p.2 ≠ 0} := ⟨⟨(i₀, ConjClasses.mk 1), hne⟩⟩
  exact Nat.card_pos

/-- Every zero entry is divisible by `n`, so `nonDivEntryCount G n ≤ nonzeroEntryCount G`. -/
theorem nonDivEntryCount_le_nonzeroEntryCount (G : Type*) [Group G] [Finite G] (n : ℕ) :
    nonDivEntryCount G n ≤ nonzeroEntryCount G := by
  rw [nonDivEntryCount_def, nonzeroEntryCount_def]
  exact natCard_subtype_mono fun _ hp h0 => hp (by rw [h0]; exact isAlgIntDivisibleBy_zero n)

/-- Monotonicity of `nonDivEntryCount` under prime powers: `1 ≤ r` implies `≤` for `n ^ r`. -/
theorem nonDivEntryCount_le_pow (G : Type*) [Group G] [Finite G] (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    nonDivEntryCount G n ≤ nonDivEntryCount G (n ^ r) := by
  rw [nonDivEntryCount_def, nonDivEntryCount_def]
  exact natCard_subtype_mono fun _ hp => not_isAlgIntDivisibleBy_pow hr hp

/-- Reindexing lemma for `Nat.card` on `TauCeti.characterTable ℂ G` vs `simpleClassChar`. -/
private theorem natCard_characterTable_eq_simpleClassChar {G : Type*} [Group G] [Finite G]
    (P : ℂ → Prop) :
    (let _ : Invertible (Nat.card G : ℂ) :=
       invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
     Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
       P (TauCeti.characterTable ℂ G p.1 p.2)}) =
      Nat.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
        P (simpleClassChar p.1 p.2)} := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.prodCongr (simpleFDRepClassesEquivFin G) (Equiv.refl _)) fun p => by simp)).symm

/-- `nonDivEntryCount G n` rewritten over `Irr(G) × ConjClasses G` via `simpleClassChar`. -/
theorem nonDivEntryCount_eq_simpleClassChar (G : Type*) [Group G] [Finite G] (n : ℕ) :
    nonDivEntryCount G n = Nat.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      ¬ IsAlgIntDivisibleBy n (simpleClassChar p.1 p.2)} :=
  natCard_characterTable_eq_simpleClassChar (fun z => ¬ IsAlgIntDivisibleBy n z)

/-- `zeroEntryCount G` rewritten over `Irr(G) × ConjClasses G` via `simpleClassChar`. -/
theorem zeroEntryCount_eq_simpleClassChar (G : Type*) [Group G] [Finite G] :
    zeroEntryCount G = Nat.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 = 0} :=
  natCard_characterTable_eq_simpleClassChar (fun z => z = 0)

/-- `nonzeroEntryCount G` rewritten over `Irr(G) × ConjClasses G` via `simpleClassChar`. -/
theorem nonzeroEntryCount_eq_simpleClassChar (G : Type*) [Group G] [Finite G] :
    nonzeroEntryCount G = Nat.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0} :=
  natCard_characterTable_eq_simpleClassChar (fun z => z ≠ 0)

/-- Reindexing lemma for `Nat.card` on `TauCeti.characterTable ℂ (GL 2 F)` vs `GL2CharacterTable`.
-/
private theorem natCard_characterTable_GL2_eq_GL2CharacterTable (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (P : ℂ → Prop) :
    (let _ : Invertible (Nat.card (GL (Fin 2) F) : ℂ) :=
       invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
     Nat.card {p : Fin (Nat.card (ConjClasses (GL (Fin 2) F))) × ConjClasses (GL (Fin 2) F) //
       P (TauCeti.characterTable ℂ (GL (Fin 2) F) p.1 p.2)}) =
      Nat.card {p : TauCeti.GL2CharacterParam F E × ConjClasses (GL (Fin 2) F) //
        P (TauCeti.GL2CharacterTable F E p.1 p.2)} := by
  let _ : Invertible (Nat.card (GL (Fin 2) F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let σ : TauCeti.GL2CharacterParam F E ≃ Fin (Nat.card (ConjClasses (GL (Fin 2) F))) :=
    (TauCeti.GL2CharacterParam.equivIrreducibleCharacters F E).trans
      (TauCeti.finEquivIrreducibleCharacters ℂ (GL (Fin 2) F)).symm
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr σ (Equiv.refl _)) fun p => ?_)
  have hsub :=
    congrFun (congrFun (TauCeti.GL2CharacterTable_eq_submatrix_characterTable F E) p.1) p.2
  rw [hsub]; rfl

/-- On `GL (Fin 2) F`, `nonDivEntryCount` equals the corresponding count in `GL2CharacterTable`. -/
theorem nonDivEntryCount_GL2_eq_GL2CharacterTable (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (n : ℕ) :
    nonDivEntryCount (GL (Fin 2) F) n =
      Nat.card {p : TauCeti.GL2CharacterParam F E × ConjClasses (GL (Fin 2) F) //
        ¬ IsAlgIntDivisibleBy n (TauCeti.GL2CharacterTable F E p.1 p.2)} :=
  natCard_characterTable_GL2_eq_GL2CharacterTable F E (fun z => ¬ IsAlgIntDivisibleBy n z)

/-- On `GL (Fin 2) F`, `zeroEntryCount` equals the zero-entry count in `GL2CharacterTable`. -/
theorem zeroEntryCount_GL2_eq_GL2CharacterTable (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    zeroEntryCount (GL (Fin 2) F) =
      Nat.card {p : TauCeti.GL2CharacterParam F E × ConjClasses (GL (Fin 2) F) //
        TauCeti.GL2CharacterTable F E p.1 p.2 = 0} :=
  natCard_characterTable_GL2_eq_GL2CharacterTable F E (fun z => z = 0)

/-- On `GL (Fin 2) F`, `nonzeroEntryCount` equals the nonzero-entry count in `GL2CharacterTable`.
-/
theorem nonzeroEntryCount_GL2_eq_GL2CharacterTable (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    nonzeroEntryCount (GL (Fin 2) F) =
      Nat.card {p : TauCeti.GL2CharacterParam F E × ConjClasses (GL (Fin 2) F) //
        TauCeti.GL2CharacterTable F E p.1 p.2 ≠ 0} :=
  natCard_characterTable_GL2_eq_GL2CharacterTable F E (fun z => z ≠ 0)

/-- Total-entry identity `zeroEntryCount + nonzeroEntryCount = (|F| ^ 2 - 1) ^ 2` for `GL₂(F)`. -/
theorem zeroEntryCount_add_nonzeroEntryCount_GL2 (F : Type) [Field F] [Fintype F] :
    zeroEntryCount (GL (Fin 2) F) + nonzeroEntryCount (GL (Fin 2) F) =
      (Fintype.card F ^ 2 - 1) ^ 2 := by
  rw [zeroEntryCount_add_nonzeroEntryCount, TauCeti.card_conjClasses_GL2,
    Nat.card_eq_fintype_card]

/-- Transport of `irreducibleCharacters ℂ` along a multiplicative equivalence `e : G₁ ≃* G₂`. -/
private theorem precomp_mem_irreducibleCharacters {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {f : G₂ → ℂ} (hf : f ∈ TauCeti.irreducibleCharacters ℂ G₂) :
    (f ∘ e) ∈ TauCeti.irreducibleCharacters ℂ G₁ := by
  rcases TauCeti.mem_irreducibleCharacters_iff.mp hf with ⟨n, ρ, hρ, rfl⟩
  exact TauCeti.mem_irreducibleCharacters_iff.mpr
    ⟨n, ρ.comp e.toMonoidHom, (e.isIrreducible_comp_equiv_iff ρ).mpr hρ, funext fun _ => rfl⟩

/-- Equivalence between `irreducibleCharacters ℂ G₁` and `irreducibleCharacters ℂ G₂` induced by
`e : G₁ ≃* G₂`. -/
private def irreducibleCharactersEquivOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) :
    TauCeti.irreducibleCharacters ℂ G₁ ≃ TauCeti.irreducibleCharacters ℂ G₂ where
  toFun f := ⟨f.1 ∘ e.symm, precomp_mem_irreducibleCharacters e.symm f.2⟩
  invFun f := ⟨f.1 ∘ e, precomp_mem_irreducibleCharacters e f.2⟩
  left_inv f := Subtype.ext (funext fun g => by simp)
  right_inv f := Subtype.ext (funext fun g => by simp)

/-- General invariance of predicate-subtype counts on `TauCeti.characterTable ℂ G` along a
multiplicative equivalence `e : G₁ ≃* G₂`. -/
private theorem natCard_characterTable_congr_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] (e : G₁ ≃* G₂) (P : ℂ → Prop) :
    (let _ : Invertible (Nat.card G₁ : ℂ) :=
       invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
     Nat.card {p : Fin (Nat.card (ConjClasses G₁)) × ConjClasses G₁ //
       P (TauCeti.characterTable ℂ G₁ p.1 p.2)}) =
    (let _ : Invertible (Nat.card G₂ : ℂ) :=
       invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
     Nat.card {p : Fin (Nat.card (ConjClasses G₂)) × ConjClasses G₂ //
       P (TauCeti.characterTable ℂ G₂ p.1 p.2)}) := by
  let _ : Invertible (Nat.card G₁ : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card G₂ : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let rowEquiv : Fin (Nat.card (ConjClasses G₁)) ≃ Fin (Nat.card (ConjClasses G₂)) :=
    (TauCeti.finEquivIrreducibleCharacters ℂ G₁).trans
      ((irreducibleCharactersEquivOfMulEquiv e).trans
        (TauCeti.finEquivIrreducibleCharacters ℂ G₂).symm)
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr rowEquiv e.conjClassesEquiv) ?_)
  rintro ⟨i, C⟩; obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  have hval : TauCeti.characterTable ℂ G₂ (rowEquiv i) (e.conjClassesEquiv (ConjClasses.mk g)) =
      TauCeti.characterTable ℂ G₁ i (ConjClasses.mk g) := by
    rw [MulEquiv.conjClassesEquiv_mk, TauCeti.characterTable_apply, TauCeti.characterTable_apply]
    simp [rowEquiv, irreducibleCharactersEquivOfMulEquiv,
      ← TauCeti.coe_finEquivIrreducibleCharacters_apply]
  change P (TauCeti.characterTable ℂ G₁ i (ConjClasses.mk g)) ↔
    P (TauCeti.characterTable ℂ G₂ (rowEquiv i) (e.conjClassesEquiv (ConjClasses.mk g)))
  rw [hval]

/-- Transport of `nonDivEntryCount` along a multiplicative equivalence `G₁ ≃* G₂`. -/
theorem nonDivEntryCount_congr {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (n : ℕ) : nonDivEntryCount G₁ n = nonDivEntryCount G₂ n :=
  natCard_characterTable_congr_mulEquiv e (fun z => ¬ IsAlgIntDivisibleBy n z)

/-- Transport of `divEntryCount` along a multiplicative equivalence `G₁ ≃* G₂`. -/
theorem divEntryCount_congr {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (n : ℕ) : divEntryCount G₁ n = divEntryCount G₂ n :=
  natCard_characterTable_congr_mulEquiv e (fun z => IsAlgIntDivisibleBy n z)

/-- Transport of `zeroEntryCount` along a multiplicative equivalence `G₁ ≃* G₂`. -/
theorem zeroEntryCount_congr {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) : zeroEntryCount G₁ = zeroEntryCount G₂ :=
  natCard_characterTable_congr_mulEquiv e (fun z => z = 0)

/-- Transport of `nonzeroEntryCount` along a multiplicative equivalence `G₁ ≃* G₂`. -/
theorem nonzeroEntryCount_congr {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) : nonzeroEntryCount G₁ = nonzeroEntryCount G₂ :=
  natCard_characterTable_congr_mulEquiv e (fun z => z ≠ 0)

/-- Polymorphic density `N_ℓ(F) / (|F| ^ 2 - 1) ^ 2` of all entries in the character table of
`GL (Fin 2) F` not divisible by `ℓ`. -/
noncomputable def allEntryNonDivDensity (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) : ℝ :=
  (nonDivEntryCount (GL (Fin 2) F) ℓ : ℝ) / (((Fintype.card F : ℝ) ^ 2 - 1) ^ 2)

/-- Unfolding equation for `allEntryNonDivDensity`. -/
theorem allEntryNonDivDensity_def (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) :
    allEntryNonDivDensity F ℓ =
      (nonDivEntryCount (GL (Fin 2) F) ℓ : ℝ) / (((Fintype.card F : ℝ) ^ 2 - 1) ^ 2) := (rfl)

/-- Polymorphic density `N_ℓ(F) / M_0'(F)` of nonzero entries in the character table of
`GL (Fin 2) F` not divisible by `ℓ`. -/
noncomputable def nonzeroEntryNonDivDensity (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) : ℝ :=
  (nonDivEntryCount (GL (Fin 2) F) ℓ : ℝ) / (nonzeroEntryCount (GL (Fin 2) F) : ℝ)

/-- Unfolding equation for `nonzeroEntryNonDivDensity`. -/
theorem nonzeroEntryNonDivDensity_def (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) :
    nonzeroEntryNonDivDensity F ℓ =
      (nonDivEntryCount (GL (Fin 2) F) ℓ : ℝ) / (nonzeroEntryCount (GL (Fin 2) F) : ℝ) := (rfl)

/-- `N_ℓ(q)`: number of entries in the character table of `GL₂(𝔽_q)` not divisible by `ℓ`. -/
noncomputable def nEll (ℓ : ℕ) (q : OddPrimePow) : ℕ := nonDivEntryCount (GL (Fin 2) (Fq q)) ℓ

/-- Unfolding equation for `nEll`. -/
theorem nEll_def (ℓ : ℕ) (q : OddPrimePow) : nEll ℓ q = nonDivEntryCount (GL (Fin 2) (Fq q)) ℓ :=
  (rfl)

/-- `M_0(q)`: number of zero entries in the character table of `GL₂(𝔽_q)`. -/
noncomputable def mZero (q : OddPrimePow) : ℕ := zeroEntryCount (GL (Fin 2) (Fq q))

/-- Unfolding equation for `mZero`. -/
theorem mZero_def (q : OddPrimePow) : mZero q = zeroEntryCount (GL (Fin 2) (Fq q)) := (rfl)

/-- `M_0'(q)`: number of nonzero entries in the character table of `GL₂(𝔽_q)`. -/
noncomputable def mZeroPrime (q : OddPrimePow) : ℕ := nonzeroEntryCount (GL (Fin 2) (Fq q))

/-- Unfolding equation for `mZeroPrime`. -/
theorem mZeroPrime_def (q : OddPrimePow) : mZeroPrime q = nonzeroEntryCount (GL (Fin 2) (Fq q)) :=
  (rfl)

/-- `𝔡_ℓ(q) = N_ℓ(q) / (q ^ 2 - 1) ^ 2`: proportion of all entries not divisible by `ℓ`. -/
noncomputable def dEll (ℓ : ℕ) (q : OddPrimePow) : ℝ :=
  (nEll ℓ q : ℝ) / (((q.1 : ℝ) ^ 2 - 1) ^ 2)

/-- Unfolding equation for `dEll`. -/
theorem dEll_def (ℓ : ℕ) (q : OddPrimePow) :
    dEll ℓ q = (nEll ℓ q : ℝ) / (((q.1 : ℝ) ^ 2 - 1) ^ 2) := (rfl)

/-- `𝔞_ℓ(q) = N_ℓ(q) / M_0'(q)`: proportion of nonzero entries not divisible by `ℓ`. -/
noncomputable def aEll (ℓ : ℕ) (q : OddPrimePow) : ℝ := (nEll ℓ q : ℝ) / (mZeroPrime q : ℝ)

/-- Unfolding equation for `aEll`. -/
theorem aEll_def (ℓ : ℕ) (q : OddPrimePow) : aEll ℓ q = (nEll ℓ q : ℝ) / (mZeroPrime q : ℝ) :=
  (rfl)

/-- Total-entry identity `M_0(q) + M_0'(q) = (q ^ 2 - 1) ^ 2` for `GL₂(𝔽_q)`. -/
@[simp]
theorem mZero_add_mZeroPrime (q : OddPrimePow) : mZero q + mZeroPrime q = (q.1 ^ 2 - 1) ^ 2 := by
  rw [mZero_def, mZeroPrime_def, zeroEntryCount_add_nonzeroEntryCount_GL2, card_Fq]

/-- Positivity of the count `M_0'(q)` of nonzero entries in the character table of `GL₂(𝔽_q)`. -/
theorem mZeroPrime_pos (q : OddPrimePow) : 0 < mZeroPrime q :=
  mZeroPrime_def q ▸ nonzeroEntryCount_pos _

/-- Strict positivity of the total-entry denominator `((q : ℝ) ^ 2 - 1) ^ 2`. -/
theorem sq_sub_one_sq_pos (q : OddPrimePow) : 0 < (((q.1 : ℝ) ^ 2 - 1) ^ 2) := by
  have hq : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.three_le_val
  have hsub : 0 < (q.1 : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/-- Multiplicative equivalence `GL (Fin 2) F ≃* GL (Fin 2) (Fq q)` when `|F| = q`. -/
private noncomputable def gl2EquivFq {F : Type*} [Field F] [Fintype F] {q : OddPrimePow}
    (hF : Fintype.card F = q.1) : GL (Fin 2) F ≃* GL (Fin 2) (Fq q) :=
  Matrix.GeneralLinearGroup.mapEquiv (Fin 2)
    (FiniteField.ringEquivOfCardEq (hF.trans (card_Fq q).symm))

/-- For any finite field `F` of cardinality `q`, `nonDivEntryCount (GL (Fin 2) F) ℓ = nEll ℓ q`. -/
theorem nonDivEntryCount_GL2_eq_nEll {F : Type*} [Field F] [Fintype F] {q : OddPrimePow}
    (hF : Fintype.card F = q.1) (ℓ : ℕ) : nonDivEntryCount (GL (Fin 2) F) ℓ = nEll ℓ q :=
  nonDivEntryCount_congr (gl2EquivFq hF) ℓ

/-- For any finite field `F` of cardinality `q`, `zeroEntryCount (GL (Fin 2) F) = mZero q`. -/
theorem zeroEntryCount_GL2_eq_mZero {F : Type*} [Field F] [Fintype F] {q : OddPrimePow}
    (hF : Fintype.card F = q.1) : zeroEntryCount (GL (Fin 2) F) = mZero q :=
  zeroEntryCount_congr (gl2EquivFq hF)

/-- For any finite field `F` of cardinality `q`, `nonzeroEntryCount (GL (Fin 2) F) = mZeroPrime q`.
-/
theorem nonzeroEntryCount_GL2_eq_mZeroPrime {F : Type*} [Field F] [Fintype F] {q : OddPrimePow}
    (hF : Fintype.card F = q.1) : nonzeroEntryCount (GL (Fin 2) F) = mZeroPrime q :=
  nonzeroEntryCount_congr (gl2EquivFq hF)

/-- For any finite field `F` of cardinality `q`, `allEntryNonDivDensity F ℓ = dEll ℓ q`. -/
theorem allEntryNonDivDensity_eq_dEll {F : Type*} [Field F] [Fintype F] {q : OddPrimePow}
    (hF : Fintype.card F = q.1) (ℓ : ℕ) : allEntryNonDivDensity F ℓ = dEll ℓ q := by
  rw [allEntryNonDivDensity_def, dEll_def, nonDivEntryCount_GL2_eq_nEll hF, hF]

/-- For any finite field `F` of cardinality `q`, `nonzeroEntryNonDivDensity F ℓ = aEll ℓ q`. -/
theorem nonzeroEntryNonDivDensity_eq_aEll {F : Type*} [Field F] [Fintype F] {q : OddPrimePow}
    (hF : Fintype.card F = q.1) (ℓ : ℕ) : nonzeroEntryNonDivDensity F ℓ = aEll ℓ q := by
  rw [nonzeroEntryNonDivDensity_def, aEll_def, nonDivEntryCount_GL2_eq_nEll hF,
    nonzeroEntryCount_GL2_eq_mZeroPrime hF]

/-! ### Argument in `[0, 2π)`, unit phase `u(z)`, angular proportion `P_q(I)`, and `O_ε` -/

/-- The argument `arg(z) ∈ [0, 2π)` of a complex number `z`, shifting Mathlib's `Complex.arg z`
from `(-π, π]` onto `[0, 2π)`. -/
noncomputable def argTwoPi (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Unfolding equation for `argTwoPi`. -/
theorem argTwoPi_def (z : ℂ) :
    argTwoPi z = if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi := (rfl)

/-- `argTwoPi z` is always nonnegative. -/
theorem argTwoPi_nonneg (z : ℂ) : 0 ≤ argTwoPi z := by
  rw [argTwoPi_def]; split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

/-- `argTwoPi z` is strictly less than `2π`. -/
theorem argTwoPi_lt_two_pi (z : ℂ) : argTwoPi z < 2 * Real.pi := by
  rw [argTwoPi_def]; split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith

/-- `argTwoPi z` lies in the half-open interval `[0, 2π)`. -/
theorem argTwoPi_mem_Ico (z : ℂ) : argTwoPi z ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨argTwoPi_nonneg z, argTwoPi_lt_two_pi z⟩

/-- `argTwoPi z` lies in the closed interval `[0, 2π]`. -/
theorem argTwoPi_mem_Icc (z : ℂ) : argTwoPi z ∈ Set.Icc 0 (2 * Real.pi) :=
  ⟨argTwoPi_nonneg z, (argTwoPi_lt_two_pi z).le⟩

/-- `argTwoPi 0 = 0`. -/
@[simp] theorem argTwoPi_zero : argTwoPi 0 = 0 := by simp [argTwoPi_def]

/-- `argTwoPi 1 = 0`. -/
@[simp] theorem argTwoPi_one : argTwoPi 1 = 0 := by simp [argTwoPi_def]

/-- `argTwoPi (-1) = π`. -/
@[simp] theorem argTwoPi_neg_one : argTwoPi (-1) = Real.pi := by
  rw [argTwoPi_def, Complex.arg_neg_one, ite_eq_left Real.pi_pos.le]

/-- `argTwoPi i = π / 2`. -/
@[simp] theorem argTwoPi_I : argTwoPi Complex.I = Real.pi / 2 := by
  rw [argTwoPi_def, Complex.arg_I, ite_eq_left (by positivity)]

/-- `argTwoPi (-i) = 3π / 2`. -/
@[simp] theorem argTwoPi_neg_I : argTwoPi (-Complex.I) = 3 * Real.pi / 2 := by
  have hneg : ¬ 0 ≤ (-Complex.I).arg := by rw [Complex.arg_neg_I]; linarith [Real.pi_pos]
  rw [argTwoPi_def, ite_eq_right hneg, Complex.arg_neg_I]; ring

/-- Exponential identity `exp (i * argTwoPi z) = exp (i * z.arg)`. -/
theorem exp_I_mul_argTwoPi (z : ℂ) :
    Complex.exp (Complex.I * (argTwoPi z : ℂ)) = Complex.exp (Complex.I * (z.arg : ℂ)) := by
  rw [argTwoPi_def]; split_ifs with h
  · rfl
  · push_cast; rw [mul_add, Complex.exp_add]
    have hper : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨1, by push_cast; ring⟩
    rw [hper, mul_one]

/-- Polar decomposition `‖z‖ * exp (i * argTwoPi z) = z` for every complex number `z`. -/
@[simp]
theorem norm_mul_exp_I_mul_argTwoPi (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * (argTwoPi z : ℂ)) = z := by
  rw [exp_I_mul_argTwoPi, mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- For `z ≠ 0`, `exp (i * argTwoPi z) = z / ‖z‖`. -/
theorem exp_I_mul_argTwoPi_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * (argTwoPi z : ℂ)) = z / (‖z‖ : ℂ) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by simp [hz]
  exact eq_div_of_mul_eq hnorm (mul_comm _ (‖z‖ : ℂ) ▸ norm_mul_exp_I_mul_argTwoPi z)

/-- Uniqueness of the polar angle in `[0, 2π)`: for `z ≠ 0` and `θ ∈ [0, 2π)`,
`z = ‖z‖ * exp (i * θ)` if and only if `θ = argTwoPi z`. -/
theorem eq_norm_mul_exp_I_mul_iff {z : ℂ} (hz : z ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ↔ θ = argTwoPi z := by
  refine ⟨fun heq => ?_, fun h => h ▸ (norm_mul_exp_I_mul_argTwoPi z).symm⟩
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by simp [hz]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (argTwoPi z : ℂ)) :=
    mul_left_cancel₀ hnorm (heq.symm.trans (norm_mul_exp_I_mul_argTwoPi z).symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hkI : Complex.I * (θ : ℂ) =
      Complex.I * ((argTwoPi z + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; linear_combination hk
  have hreal : (θ : ℝ) = argTwoPi z + (k : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hkI)
  have harg := argTwoPi_mem_Ico z
  have hk_lt1 : (k : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) := by
    linarith [hθ.1, hθ.2, harg.1, harg.2]
  have hk_gt_neg1 : ((-1 : ℤ) : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
    push_cast; linarith [hθ.1, hθ.2, harg.1, harg.2]
  have hk1 : k < 1 :=
    Int.cast_lt.mp (by simpa using lt_of_mul_lt_mul_right hk_lt1 Real.two_pi_pos.le)
  have hk2 : -1 < k := Int.cast_lt.mp (lt_of_mul_lt_mul_right hk_gt_neg1 Real.two_pi_pos.le)
  have hk0 : k = 0 := by omega
  subst hk0; simpa using hreal

/-- The unit phase `u(z)` of a complex number `z`: `exp(i arg(z))` for `z ≠ 0`, and `0` for
`z = 0`. -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.I * (argTwoPi z : ℂ))

/-- Unfolding equation for `unitPhase`. -/
theorem unitPhase_def (z : ℂ) :
    unitPhase z = if z = 0 then 0 else Complex.exp (Complex.I * (argTwoPi z : ℂ)) := (rfl)

/-- `unitPhase 0 = 0`. -/
@[simp] theorem unitPhase_zero : unitPhase 0 = 0 := by simp [unitPhase_def]

/-- For `z ≠ 0`, `unitPhase z = exp (i * argTwoPi z)`. -/
theorem unitPhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    unitPhase z = Complex.exp (Complex.I * (argTwoPi z : ℂ)) := by
  rw [unitPhase_def, ite_eq_right hz]

/-- Algebraic formula `unitPhase z = z / ‖z‖`, valid for all `z : ℂ` (including `z = 0`). -/
theorem unitPhase_eq_div_norm (z : ℂ) : unitPhase z = z / (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [unitPhase_of_ne_zero hz, exp_I_mul_argTwoPi_eq_div_norm hz]

/-- For `z ≠ 0`, `‖unitPhase z‖ = 1`. -/
@[simp]
theorem norm_unitPhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖unitPhase z‖ = 1 := by
  rw [unitPhase_eq_div_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

/-- For every `z : ℂ`, `‖unitPhase z‖ ≤ 1`. -/
theorem norm_unitPhase_le_one (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [norm_unitPhase_of_ne_zero hz]

/-- Integer powers of `unitPhase z` have norm at most `1`. -/
theorem norm_unitPhase_zpow_le_one (z : ℂ) (n : ℤ) : ‖unitPhase z ^ n‖ ≤ 1 := by
  by_cases hz : z = 0
  · subst hz
    by_cases hn : n = 0
    · subst hn; simp
    · rw [unitPhase_zero, zero_zpow n hn, norm_zero]; exact zero_le_one
  · rw [norm_zpow, norm_unitPhase_of_ne_zero hz, one_zpow]

/-- For `n : ℤ` with `n ≠ 0`, `(unitPhase 0) ^ n = 0`. -/
theorem unitPhase_zero_zpow {n : ℤ} (hn : n ≠ 0) : unitPhase 0 ^ n = 0 := by
  rw [unitPhase_zero, zero_zpow n hn]

/-- Multiplicativity of `unitPhase` under scaling by any unit-norm complex number `ζ` (`‖ζ‖ = 1`).
-/
theorem unitPhase_mul_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : ℂ) :
    unitPhase (ζ * z) = ζ * unitPhase z := by
  rw [unitPhase_eq_div_norm, unitPhase_eq_div_norm, norm_mul, hζ, one_mul, mul_div_assoc]

/-- Twisting relation `(unitPhase (ζ * z)) ^ n = ζ ^ n * (unitPhase z) ^ n` for `‖ζ‖ = 1`. -/
theorem unitPhase_mul_zpow_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : ℂ) (n : ℤ) :
    unitPhase (ζ * z) ^ n = ζ ^ n * unitPhase z ^ n := by
  rw [unitPhase_mul_of_norm_eq_one hζ z, mul_zpow]

/-- Every value `(η x : ℂ)` of a finite-group character `η : H →* ℂˣ` has norm `1`. -/
theorem norm_coe_char_apply_eq_one {H : Type*} [Group H] [Finite H] (η : H →* ℂˣ) (x : H) :
    ‖(η x : ℂ)‖ = 1 := by
  have hpow : (η x : ℂ) ^ orderOf x = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow (isOfFinOrder_of_finite x).orderOf_pos.ne'

/-- Twisting relation specialized to finite-group characters `η : H →* ℂˣ`:
`unitPhase ((η x : ℂ) * z) ^ n = (η x : ℂ) ^ n * unitPhase z ^ n`. -/
theorem unitPhase_char_mul_zpow {H : Type*} [Group H] [Finite H] (η : H →* ℂˣ) (x : H) (z : ℂ)
    (n : ℤ) : unitPhase ((η x : ℂ) * z) ^ n = (η x : ℂ) ^ n * unitPhase z ^ n :=
  unitPhase_mul_zpow_of_norm_eq_one (norm_coe_char_apply_eq_one η x) z n

/-- Proportion of nonzero character-table entries of a group `G` whose argument in `[0, 2π)` lies
in `I : Set ℝ`, defined directly over `(π, C) ∈ Irr(G) × ConjClasses G`. -/
noncomputable def argIntervalProportion (G : Type*) [Group G] (I : Set ℝ) : ℝ :=
  (Nat.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0 ∧ argTwoPi (simpleClassChar p.1 p.2) ∈ I} : ℝ) /
    (Nat.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
      simpleClassChar p.1 p.2 ≠ 0} : ℝ)

/-- Unfolding equation for `argIntervalProportion`. -/
theorem argIntervalProportion_def (G : Type*) [Group G] (I : Set ℝ) :
    argIntervalProportion G I =
      (Nat.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
          simpleClassChar p.1 p.2 ≠ 0 ∧ argTwoPi (simpleClassChar p.1 p.2) ∈ I} : ℝ) /
        (Nat.card {p : TauCeti.SimpleFDRepClasses ℂ G × ConjClasses G //
          simpleClassChar p.1 p.2 ≠ 0} : ℝ) := (rfl)

/-- Equality between `argIntervalProportion G I` and the corresponding ratio computed on
`TauCeti.characterTable ℂ G`. -/
theorem argIntervalProportion_eq_characterTable (G : Type*) [Group G] [Finite G] (I : Set ℝ) :
    argIntervalProportion G I =
      (((let _ : Invertible (Nat.card G : ℂ) :=
           invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
         Nat.card {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
           TauCeti.characterTable ℂ G p.1 p.2 ≠ 0 ∧
             argTwoPi (TauCeti.characterTable ℂ G p.1 p.2) ∈ I}) : ℕ) : ℝ) /
        (nonzeroEntryCount G : ℝ) := by
  rw [argIntervalProportion_def, nonzeroEntryCount_eq_simpleClassChar]
  congr 2
  exact (natCard_characterTable_eq_simpleClassChar (fun z => z ≠ 0 ∧ argTwoPi z ∈ I)).symm

/-- Transport of `argIntervalProportion` along a multiplicative equivalence `G₁ ≃* G₂`. -/
theorem argIntervalProportion_congr {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (I : Set ℝ) :
    argIntervalProportion G₁ I = argIntervalProportion G₂ I := by
  rw [argIntervalProportion_eq_characterTable, argIntervalProportion_eq_characterTable,
    nonzeroEntryCount_congr e]
  have hnum := natCard_characterTable_congr_mulEquiv e (fun z => z ≠ 0 ∧ argTwoPi z ∈ I)
  rw [hnum]

/-- `P_q(I)`: proportion of nonzero entries in the character table of `GL₂(𝔽_q)` whose argument in
`[0, 2π)` lies in `I`. -/
noncomputable def pArg (q : OddPrimePow) (I : Set ℝ) : ℝ :=
  argIntervalProportion (GL (Fin 2) (Fq q)) I

/-- Unfolding equation for `pArg`. -/
theorem pArg_def (q : OddPrimePow) (I : Set ℝ) :
    pArg q I = argIntervalProportion (GL (Fin 2) (Fq q)) I := (rfl)

/-- For any finite field `F` of cardinality `q`, `argIntervalProportion (GL (Fin 2) F) I` equals
`pArg q I`. -/
theorem argIntervalProportion_GL2_eq_pArg {F : Type*} [Field F] [Fintype F] {q : OddPrimePow}
    (hF : Fintype.card F = q.1) (I : Set ℝ) :
    argIntervalProportion (GL (Fin 2) F) I = pArg q I :=
  argIntervalProportion_congr (gl2EquivFq hF) I

/-- Uniform `O`-relation `f(x) = O(g(x))` over all `x : α`: there exists `C > 0` such that
`|f x| / g x < C` for all `x`. For parameterized families `g_ε(q)`, `IsUniformBigO f (g ε)`
encodes `f(q) = O_ε(g_ε(q))` uniformly over all `q`. -/
def IsUniformBigO {α : Type*} (f g : α → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : α, |f x| / g x < C

/-- Unfolding characterization of `IsUniformBigO`. -/
theorem isUniformBigO_def {α : Type*} (f g : α → ℝ) :
    IsUniformBigO f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : α, |f x| / g x < C := Iff.rfl

/-- Simp characterization of `IsUniformBigO`. -/
@[simp]
theorem isUniformBigO_iff {α : Type*} (f g : α → ℝ) :
    IsUniformBigO f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : α, |f x| / g x < C := Iff.rfl

/-- When `g` is strictly positive everywhere, `IsUniformBigO f g` is equivalent to the existence
of `C > 0` such that `|f x| ≤ C * g x` for all `x`. -/
theorem isUniformBigO_iff_le_mul {α : Type*} {f g : α → ℝ} (hg : ∀ x, 0 < g x) :
    IsUniformBigO f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : α, |f x| ≤ C * g x := by
  refine ⟨fun ⟨C, hC, hlt⟩ => ⟨C, hC, fun x => ((div_lt_iff₀ (hg x)).mp (hlt x)).le⟩,
    fun ⟨C, hC, hle⟩ => ⟨C + 1, by linarith, fun x => ?_⟩⟩
  rw [div_lt_iff₀ (hg x)]
  linarith [hg x, hle x]

/-- When `g` is strictly positive everywhere, `IsUniformBigO f g` is equivalent to Mathlib's
principal-top Landau relation `f =O[⊤] g`. -/
theorem isUniformBigO_iff_isBigO_top {α : Type*} {f g : α → ℝ} (hg : ∀ x, 0 < g x) :
    IsUniformBigO f g ↔ f =O[⊤] g := by
  rw [isUniformBigO_iff_le_mul hg, Asymptotics.isBigO_iff']
  refine exists_congr fun C => and_congr_right fun _ => ?_
  simp only [Filter.eventually_top, Real.norm_eq_abs]
  exact forall_congr' fun x => by rw [abs_of_pos (hg x)]

/-- Any uniform big-`O` bound implies `f =O[l] g` along any filter `l` when `0 < g x` everywhere.
-/
theorem IsUniformBigO.isBigO {α : Type*} {f g : α → ℝ} (h : IsUniformBigO f g)
    (hg : ∀ x, 0 < g x) (l : Filter α) : f =O[l] g :=
  ((isUniformBigO_iff_isBigO_top hg).mp h).mono le_top

end Papers.arxiv_2606_28085
