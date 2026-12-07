module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
public import TauCeti.RingTheory.Norm.Units

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# Quadratic Finite-Field Norms, Unit-Circle Subgroup, and Coset Orders

This module develops the quadratic finite-field, norm/trace, and relative coset-order foundations
for `arXiv:2610.38472v3`:

1. **Proposition indicator `propInd`**: realizes the paper's `1[P]` indicator in any type with
   `0` and `1` without requiring `Decidable P` binders.
2. **Quadratic extensions, `𝕂¹`, and relative coset orders**: for a finite field `F` of
   cardinality `q` and a quadratic extension `K / F`, `unitCircleSubgroup F K` is
   `{z : Kˣ | z ^ (q + 1) = 1}` (`ker(N_{K/F})`) of order `q + 1`, paired with relative coset
   orders `cosetOrder F K z` (`o(z F*)`) and compatible cyclic generators `ω` of `Kˣ` and
   `ε = ω ^ (q + 1)` of `Fˣ` (`exists_compatible_gens`).

## Main declarations

* `Papers.arxiv_2610_38472.propInd`
* `Papers.arxiv_2610_38472.baseUnitsSubgroup`
* `Papers.arxiv_2610_38472.cosetOrder`
* `Papers.arxiv_2610_38472.unitCircleSubgroup`
* `Papers.arxiv_2610_38472.exists_compatible_gens`
* `Papers.arxiv_2610_38472.cosetOrder_pow_gen`

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 2.1 (lines 189–190) and Section 3 (line 250): `propInd`, `unitCircleSubgroup`,
  `cosetOrder`, `exists_compatible_gens`, `cosetOrder_pow_gen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_38472

/-! ### 1. Classical Proposition Indicator `1[P]` -/

/-- Classical indicator `1[P]` taking value `1 : R` when `P` holds and `0 : R` otherwise. -/
noncomputable def propInd (R : Type*) [Zero R] [One R] (P : Prop) : R :=
  @ite R P (Classical.propDecidable P) 1 0

/-- Definitional expansion of `propInd`. -/
theorem propInd_def (R : Type*) [Zero R] [One R] (P : Prop) :
    propInd R P = @ite R P (Classical.propDecidable P) 1 0 := by
  rw [propInd]

@[simp, grind =]
theorem propInd_of_true (R : Type*) [Zero R] [One R] {P : Prop} (h : P) :
    propInd R P = 1 := by
  rw [propInd_def]; exact ite_eq_left h

@[simp, grind =]
theorem propInd_of_false (R : Type*) [Zero R] [One R] {P : Prop} (h : ¬ P) :
    propInd R P = 0 := by
  rw [propInd_def]; exact ite_eq_right h

theorem propInd_iff {R : Type*} [Zero R] [One R] {P Q : Prop} (h : P ↔ Q) :
    propInd R P = propInd R Q := by
  by_cases hP : P
  · rw [propInd_of_true R hP, propInd_of_true R (h.mp hP)]
  · rw [propInd_of_false R hP, propInd_of_false R (mt h.mpr hP)]

@[simp]
theorem natCast_propInd (R : Type*) [AddMonoidWithOne R] (P : Prop) :
    ((propInd ℕ P : ℕ) : R) = propInd R P := by
  by_cases h : P <;> simp [h]

@[simp]
theorem ofReal_propInd (P : Prop) :
    ((propInd ℝ P : ℝ) : ℂ) = propInd ℂ P := by
  by_cases h : P <;> simp [h]

/-- `0 ≤ propInd ℝ P`. -/
theorem propInd_nonneg {P : Prop} : 0 ≤ propInd ℝ P := by
  by_cases h : P <;> simp [h]

/-- `propInd ℝ P ≤ 1`. -/
theorem propInd_le_one {P : Prop} : propInd ℝ P ≤ 1 := by
  by_cases h : P <;> simp [h]

/-! ### 2. Finite Quadratic Extensions, Unit-Circle Subgroup `𝕂¹`, and Coset Orders -/

/-- The subgroup of `Kˣ` consisting of units coming from `Fˣ` via `algebraMap F K`. -/
noncomputable def baseUnitsSubgroup (F K : Type*) [Field F] [Field K] [Algebra F K] : Subgroup Kˣ :=
  (Units.map (algebraMap F K : F →* K)).range

/-- `baseUnitsSubgroup F K` is normal in the commutative group `Kˣ`. -/
instance instNormalBaseUnitsSubgroup {F K : Type*} [Field F] [Field K] [Algebra F K] :
    (baseUnitsSubgroup F K).Normal :=
  ⟨fun _ hn _ ↦ by simpa [mul_comm, mul_left_comm] using hn⟩

/-- Relative coset order `o(z F*) := min {d ≥ 1 | z ^ d ∈ F*}` of `z : Kˣ` modulo `Fˣ`. -/
noncomputable def cosetOrder (F K : Type*) [Field F] [Field K] [Algebra F K] (z : Kˣ) : ℕ :=
  orderOf (QuotientGroup.mk z : Kˣ ⧸ baseUnitsSubgroup F K)

/-- The unit-circle subgroup `𝕂¹ := {z : Kˣ | z ^ (q + 1) = 1} = ker(N_{K/F})` of `Kˣ`. -/
noncomputable def unitCircleSubgroup (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Subgroup Kˣ :=
  (TauCeti.Algebra.normUnits F).ker

/-- Definitional expansion of `unitCircleSubgroup`. -/
theorem unitCircleSubgroup_def (F K : Type*) [Field F] [Field K] [Algebra F K] :
    unitCircleSubgroup F K = (TauCeti.Algebra.normUnits F).ker := by
  rw [unitCircleSubgroup]

/-- A quadratic extension `K / F` of a finite field `F` has `Nat.card K = Fintype.card F ^ 2`. -/
theorem natCard_quadratic_eq_sq (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] : Nat.card K = Fintype.card F ^ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := K),
    Algebra.IsQuadraticExtension.finrank_eq_two, Nat.card_eq_fintype_card]

section BaseUnitsAndCosetOrder

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Definitional expansion of `baseUnitsSubgroup`. -/
theorem baseUnitsSubgroup_def :
    baseUnitsSubgroup F K = (Units.map (algebraMap F K : F →* K)).range := by
  rw [baseUnitsSubgroup]

/-- Membership in `baseUnitsSubgroup F K` is `(z : K) ∈ Set.range (algebraMap F K)`. -/
@[simp, grind =]
theorem mem_baseUnitsSubgroup_iff {z : Kˣ} :
    z ∈ baseUnitsSubgroup F K ↔ (z : K) ∈ Set.range (algebraMap F K) := by
  rw [baseUnitsSubgroup_def]
  exact (TauCeti.mem_range_iff_exists_units_map_eq (algebraMap F K) z).symm

/-- Definitional expansion of `cosetOrder`. -/
theorem cosetOrder_def (z : Kˣ) :
    cosetOrder F K z = orderOf (QuotientGroup.mk z : Kˣ ⧸ baseUnitsSubgroup F K) := by
  rw [cosetOrder]

/-- `z ^ (cosetOrder F K z)` belongs to `baseUnitsSubgroup F K`. -/
theorem pow_cosetOrder_mem_baseUnitsSubgroup (z : Kˣ) :
    z ^ cosetOrder F K z ∈ baseUnitsSubgroup F K := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, cosetOrder_def, pow_orderOf_eq_one]

/-- `z ^ d ∈ baseUnitsSubgroup F K` holds if and only if `cosetOrder F K z ∣ d`. -/
theorem pow_mem_baseUnitsSubgroup_iff_cosetOrder_dvd (z : Kˣ) (d : ℕ) :
    z ^ d ∈ baseUnitsSubgroup F K ↔ cosetOrder F K z ∣ d := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, cosetOrder_def, orderOf_dvd_iff_pow_eq_one]

/-- `cosetOrder F K z` divides `orderOf z`. -/
theorem cosetOrder_dvd_orderOf (z : Kˣ) :
    cosetOrder F K z ∣ orderOf z := by
  rw [← pow_mem_baseUnitsSubgroup_iff_cosetOrder_dvd, pow_orderOf_eq_one]
  exact one_mem _

/-- `cosetOrder F K z = 1` holds if and only if `z` comes from `F`. -/
theorem cosetOrder_eq_one_iff (z : Kˣ) :
    cosetOrder F K z = 1 ↔ (z : K) ∈ Set.range (algebraMap F K) := by
  rw [← mem_baseUnitsSubgroup_iff]
  conv_lhs => rw [← Nat.dvd_one]
  exact (pow_mem_baseUnitsSubgroup_iff_cosetOrder_dvd z 1).symm.trans (by simp)

/-- Inversion preserves `cosetOrder`. -/
@[simp]
theorem cosetOrder_inv (z : Kˣ) : cosetOrder F K z⁻¹ = cosetOrder F K z := by
  simp [cosetOrder_def]

end BaseUnitsAndCosetOrder

section QuadraticBase

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

private lemma natCard_units_quadratic : Nat.card Kˣ = Fintype.card F ^ 2 - 1 := by
  rw [Nat.card_units, natCard_quadratic_eq_sq F K]

/-- In a quadratic extension `K / F` of a finite field `F` of cardinality `q`,
`algebraMap F K (Algebra.norm F z) = z ^ (q + 1)`. -/
theorem algebraMap_norm_eq_pow_succ (z : K) :
    algebraMap F K (Algebra.norm F z) = z ^ (Fintype.card F + 1) := by
  have : Finite K := Module.finite_of_finite F
  rw [FiniteField.algebraMap_norm_eq_pow, natCard_quadratic_eq_sq F K,
    Nat.card_eq_fintype_card (α := F)]
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hmul : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    zify [h1.le, show 1 ≤ Fintype.card F ^ 2 from Nat.one_le_pow 2 _ h1.pos]
    ring
  rw [← hmul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt h1)]

/-- In a quadratic extension `K / F` of a finite field `F` of cardinality `q`,
`algebraMap F K (Algebra.trace F K z) = z + z ^ q`. -/
theorem algebraMap_trace_eq_add_pow (z : K) :
    algebraMap F K (Algebra.trace F K z) = z + z ^ Fintype.card F := by
  have : Finite K := Module.finite_of_finite F
  rw [FiniteField.algebraMap_trace_eq_sum_pow, Algebra.IsQuadraticExtension.finrank_eq_two,
    Nat.card_eq_fintype_card (α := F)]
  simp [Finset.sum_range_succ]

/-- Frobenius-trace bilinear identity `x ^ q * y + x * y ^ q = algebraMap F K (Tr_{K/F}(x^q y))`. -/
theorem trace_frobenius_mul_add (x y : K) :
    x ^ Fintype.card F * y + x * y ^ Fintype.card F =
      algebraMap F K (Algebra.trace F K (x ^ Fintype.card F * y)) := by
  have hinv : x ^ Fintype.card F ^ 2 = x := by
    rw [pow_two, pow_mul, ← Nat.card_eq_fintype_card (α := F)]
    exact TauCeti.FiniteField.pow_natCard_pow_natCard (K := F) x
  rw [algebraMap_trace_eq_add_pow, mul_pow, ← pow_mul, ← pow_two, hinv]

/-- For `z : Kˣ`, `z ^ (q + 1) = 1` holds if and only if `TauCeti.Algebra.normUnits F z = 1`. -/
theorem pow_card_add_one_eq_one_iff_normUnits_eq_one (z : Kˣ) :
    z ^ (Fintype.card F + 1) = 1 ↔ TauCeti.Algebra.normUnits F z = 1 := by
  rw [Units.ext_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_one]
  constructor
  · intro hz
    apply (algebraMap F K).injective
    rw [map_one, TauCeti.Algebra.coe_normUnits, algebraMap_norm_eq_pow_succ, hz]
  · intro hz
    rw [← algebraMap_norm_eq_pow_succ, ← TauCeti.Algebra.coe_normUnits, hz, map_one]

/-- Membership in `unitCircleSubgroup F K` is equivalent to `z ^ (q + 1) = 1`. -/
@[simp, grind =]
theorem mem_unitCircleSubgroup_iff {z : Kˣ} :
    z ∈ unitCircleSubgroup F K ↔ z ^ (Fintype.card F + 1) = 1 := by
  rw [unitCircleSubgroup_def, MonoidHom.mem_ker, pow_card_add_one_eq_one_iff_normUnits_eq_one]

/-- `unitCircleSubgroup F K` has cardinality `q + 1`. -/
theorem natCard_unitCircleSubgroup :
    Nat.card (unitCircleSubgroup F K) = Fintype.card F + 1 := by
  have : Finite K := Module.finite_of_finite F
  have hsurj : Function.Surjective (TauCeti.Algebra.normUnits F : Kˣ →* Fˣ) := by
    intro a
    obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective F K a
    exact ⟨u, Units.ext (by rw [TauCeti.Algebra.coe_normUnits]; exact congrArg Units.val hu)⟩
  have hmul : Nat.card (unitCircleSubgroup F K) * (Fintype.card F - 1) =
      Fintype.card F ^ 2 - 1 := by
    have hidx := Subgroup.card_mul_index (TauCeti.Algebra.normUnits F : Kˣ →* Fˣ).ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_units, Nat.card_eq_fintype_card (α := F), natCard_units_quadratic (F := F)] at hidx
    exact hidx
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hq : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ h1
    zify [h1, h2]
    ring
  rw [← hq] at hmul
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Hilbert's Theorem 90 for `𝕂¹`: `z ∈ unitCircleSubgroup F K` iff `z = w ^ (q - 1)` for some
`w : Kˣ`. -/
theorem mem_unitCircleSubgroup_iff_exists_pow_sub_one (z : Kˣ) :
    z ∈ unitCircleSubgroup F K ↔ ∃ w : Kˣ, w ^ (Fintype.card F - 1) = z := by
  have : Finite K := Module.finite_of_finite F
  have hcyc := IsCyclic.mem_range_powMonoidHom_iff (Fintype.card F - 1) z
  rw [natCard_units_quadratic (F := F)] at hcyc
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have h2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ h1
  have hdvd : Fintype.card F - 1 ∣ Fintype.card F ^ 2 - 1 :=
    ⟨Fintype.card F + 1, by zify [h1, h2]; ring⟩
  have hgcd : (Fintype.card F ^ 2 - 1).gcd (Fintype.card F - 1) = Fintype.card F - 1 :=
    Nat.gcd_eq_right hdvd
  have hdiv : (Fintype.card F ^ 2 - 1) / (Fintype.card F - 1) = Fintype.card F + 1 := by
    have hmul : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
      zify [h1, h2]; ring
    rw [← hmul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt Fintype.one_lt_card)]
  rw [hgcd, hdiv] at hcyc
  rw [mem_unitCircleSubgroup_iff, ← hcyc, MonoidHom.mem_range]
  simp only [powMonoidHom_apply]

end QuadraticBase

section QuadraticFiniteBase

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- An element `z : Kˣ` lies in `𝕂¹ ∩ Fˣ` if and only if `z = 1` or `z = -1`. -/
theorem mem_unitCircleSubgroup_and_mem_range_iff {z : Kˣ} :
    (z ∈ unitCircleSubgroup F K ∧ (z : K) ∈ Set.range (algebraMap F K)) ↔ z = 1 ∨ z = -1 := by
  let _ := Fintype.ofFinite F
  constructor
  · rintro ⟨hz1, hzF⟩
    rw [mem_unitCircleSubgroup_iff] at hz1
    have hqK : (z : K) ^ Fintype.card F = (z : K) :=
      (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (z : K)).mpr hzF
    have hq : z ^ Fintype.card F = z :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val] using hqK)
    have hsq : z ^ 2 = 1 := by
      calc z ^ 2 = z * z := sq z
        _ = z ^ Fintype.card F * z := by rw [hq]
        _ = z ^ (Fintype.card F + 1) := (pow_succ z _).symm
        _ = 1 := hz1
    have hsqK : (z : K) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    rcases sq_eq_one_iff.mp hsqK with h1 | hm1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext hm1)
  · rintro (rfl | rfl)
    · exact ⟨by rw [mem_unitCircleSubgroup_iff, one_pow], ⟨1, map_one _⟩⟩
    · refine ⟨?_, ⟨-1, by simp⟩⟩
      rw [mem_unitCircleSubgroup_iff]
      by_cases hchar : ringChar F = 2
      · have h2F : (2 : F) = 0 := (ringChar.spec F 2).mpr (by rw [hchar])
        have h2K : (2 : K) = 0 := by rw [← map_ofNat (algebraMap F K) 2, h2F, map_zero]
        have hm1 : (-1 : Kˣ) = 1 := Units.ext <| by
          apply neg_eq_iff_add_eq_zero.mpr
          simpa [one_add_one_eq_two] using h2K
        rw [hm1, one_pow]
      · have hodd_mod : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
        have heven : 2 ∣ Fintype.card F + 1 := by omega
        obtain ⟨k, hk⟩ := heven
        rw [hk, pow_mul, neg_one_sq, one_pow]

/-- `cosetOrder F K z` is strictly positive. -/
theorem cosetOrder_pos (z : Kˣ) : 0 < cosetOrder F K z := by
  have : Finite K := Module.finite_of_finite F
  exact orderOf_pos _

/-- If `z : Kˣ` lies outside `F`, then `2 ≤ cosetOrder F K z`. -/
theorem two_le_cosetOrder_of_notMem {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    2 ≤ cosetOrder F K z := by
  have hpos := cosetOrder_pos (F := F) (K := K) z
  have hne1 : cosetOrder F K z ≠ 1 := mt (cosetOrder_eq_one_iff z).mp hz
  omega

end QuadraticFiniteBase

section CosetOrderFiniteBase

/-- `cosetOrder F K z` coincides with `orderOf (z ^ (q - 1))`. -/
theorem cosetOrder_eq_orderOf_pow_card_sub_one {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (z : Kˣ) :
    cosetOrder F K z = orderOf (z ^ (Fintype.card F - 1)) := by
  rw [cosetOrder_def]
  refine orderOf_eq_orderOf_iff.mpr fun d ↦ ?_
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_baseUnitsSubgroup_iff,
    ← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap,
    Units.val_pow_eq_pow_val, ← pow_mul]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  constructor
  · intro h
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one, ← pow_mul,
      mul_comm (Fintype.card F - 1) d]
    have hmul : (z : K) ^ (d * (Fintype.card F - 1)) * (z : K) ^ d =
        (z : K) ^ (d * Fintype.card F) := by
      rw [← pow_add, ← Nat.mul_add_one, Nat.sub_add_cancel hq]
    have hne : (z : K) ^ d ≠ 0 := (z ^ d).ne_zero
    calc (z : K) ^ (d * (Fintype.card F - 1))
        = (z : K) ^ (d * Fintype.card F) * ((z : K) ^ d)⁻¹ := by
          rw [← hmul, mul_inv_cancel_right₀ hne]
      _ = (z : K) ^ d * ((z : K) ^ d)⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel₀ hne
  · intro h
    have h1 : (z ^ d) ^ (Fintype.card F - 1) = 1 := by rwa [← pow_mul, mul_comm, pow_mul] at h
    have h1K : (z : K) ^ (d * (Fintype.card F - 1)) = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, pow_mul] using congrArg Units.val h1
    calc (z : K) ^ (d * Fintype.card F)
        = (z : K) ^ (d * (Fintype.card F - 1) + d) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
      _ = (z : K) ^ (d * (Fintype.card F - 1)) * (z : K) ^ d := pow_add _ _ _
      _ = (z : K) ^ d := by rw [h1K, one_mul]

end CosetOrderFiniteBase

section QuadraticCosetOrder

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- `cosetOrder F K z` divides `q + 1`. -/
theorem cosetOrder_dvd_card_add_one (z : Kˣ) :
    cosetOrder F K z ∣ Fintype.card F + 1 := by
  rw [← pow_mem_baseUnitsSubgroup_iff_cosetOrder_dvd, mem_baseUnitsSubgroup_iff,
    Units.val_pow_eq_pow_val, ← algebraMap_norm_eq_pow_succ]
  exact ⟨Algebra.norm F (z : K), rfl⟩

/-- Frobenius `z ↦ z ^ q` preserves `cosetOrder`. -/
@[simp]
theorem cosetOrder_pow_card (z : Kˣ) :
    cosetOrder F K (z ^ Fintype.card F) = cosetOrder F K z := by
  rw [cosetOrder_eq_orderOf_pow_card_sub_one, cosetOrder_eq_orderOf_pow_card_sub_one,
    ← pow_mul, mul_comm (Fintype.card F), pow_mul]
  have hgcd : Nat.Coprime (Fintype.card F) (orderOf (z ^ (Fintype.card F - 1))) := by
    have hdvd : orderOf (z ^ (Fintype.card F - 1)) ∣ Fintype.card F + 1 := by
      rw [← cosetOrder_eq_orderOf_pow_card_sub_one]
      exact cosetOrder_dvd_card_add_one z
    exact Nat.Coprime.coprime_dvd_right hdvd (by simp)
  rw [orderOf_pow' _ Fintype.card_ne_zero, Nat.gcd_comm, hgcd.gcd_eq_one, Nat.div_one]

/-- Existence of compatible cyclic generators `ω` of `Kˣ` and `ε` of `Fˣ` satisfying
`Units.map (algebraMap F K) ε = ω ^ (q + 1)`. -/
theorem exists_compatible_gens :
    ∃ (ω : Kˣ) (ε : Fˣ),
      (∀ z : Kˣ, z ∈ Subgroup.zpowers ω) ∧
      (∀ x : Fˣ, x ∈ Subgroup.zpowers ε) ∧
      Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1) := by
  have : Finite K := Module.finite_of_finite F
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hω_ord : orderOf ω = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, natCard_units_quadratic (F := F)]
  have hmem : ω ^ (Fintype.card F + 1) ∈ baseUnitsSubgroup F K := by
    rw [mem_baseUnitsSubgroup_iff, Units.val_pow_eq_pow_val, ← algebraMap_norm_eq_pow_succ]
    exact ⟨Algebra.norm F (ω : K), rfl⟩
  obtain ⟨ε, hε_eq⟩ := hmem
  refine ⟨ω, ε, hω, fun x ↦ ?_, hε_eq⟩
  have hord_ε : orderOf ε = Fintype.card F - 1 := by
    have hmap_ord : orderOf (Units.map (algebraMap F K : F →* K) ε) = orderOf ε :=
      orderOf_injective (Units.map (algebraMap F K : F →* K))
        (Units.map_injective (algebraMap F K).injective) ε
    rw [← hmap_ord, hε_eq, orderOf_pow' ω (by positivity), hω_ord]
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ h1
    have hprod : (Fintype.card F - 1) * (Fintype.card F + 1) = Fintype.card F ^ 2 - 1 := by
      zify [h1, h2]; ring
    rw [← hprod, Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have htop : Subgroup.zpowers ε = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, hord_ε, Nat.card_units, Nat.card_eq_fintype_card])
  rw [htop]
  exact Subgroup.mem_top x

/-- For a cyclic generator `ω` of `Kˣ`, `cosetOrder F K (ω ^ a) = (q + 1) / gcd(a, q + 1)`. -/
theorem cosetOrder_pow_gen {ω : Kˣ} (hω : ∀ z : Kˣ, z ∈ Subgroup.zpowers ω) (a : ℕ) :
    cosetOrder F K (ω ^ a) = (Fintype.card F + 1) / Nat.gcd a (Fintype.card F + 1) := by
  have : Finite K := Module.finite_of_finite F
  have hord_ω : orderOf ω = Fintype.card F ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, natCard_units_quadratic (F := F)]
  rw [cosetOrder_eq_orderOf_pow_card_sub_one, ← pow_mul]
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Nat.div_self (Nat.succ_pos _)]
  have hqm1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hmul_ne : a * (Fintype.card F - 1) ≠ 0 := mul_ne_zero ha hqm1.ne'
  rw [orderOf_pow' ω hmul_ne, hord_ω]
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have h2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ h1
  have hprod : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    zify [h1, h2]; ring
  rw [← hprod, Nat.gcd_mul_right, Nat.gcd_comm]
  exact Nat.mul_div_mul_right _ _ hqm1

end QuadraticCosetOrder

end Papers.arxiv_2610_38472
