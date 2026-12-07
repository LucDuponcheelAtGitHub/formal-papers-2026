module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Grinfeld, "Power sums of critical
   points of gap polynomials for symmetric and pseudo-symmetric numerical semigroups",
   arXiv:2609.03049, https://arxiv.org/abs/2609.03049v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_03049.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval

import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Critical Points, Monic Derivatives, and Newton's Identities

This module formalizes the critical-point multiset, `(F - 1)`-tuples of critical points, Vieta
relations, critical power sums, the monic derivative normalization, and Newton's identities for gap
polynomials from Pavel Grinfeld, *"Power sums of critical points of gap polynomials for symmetric
and pseudo-symmetric numerical semigroups"* (`arXiv:2609.03049v2`, `arXiv:2609.03049`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_03049.criticalPoints`, `Papers.arxiv_2609_03049.IsCriticalPointTuple`,
  `Papers.arxiv_2609_03049.criticalPowerSum`: critical points counted with multiplicity,
  `(F - 1)`-tuples, Vieta formulas, and power sums bridged to `MvPolynomial.psum`,
  `MvPolynomial.psumPart`, `MvPolynomial.esymm`, and `MvPolynomial.symmetricSubalgebra`.
- `Papers.arxiv_2609_03049.monicDerivCoeff`, `Papers.arxiv_2609_03049.monicDerivative`,
  `Papers.arxiv_2609_03049.IsGapPolynomial.monicDerivative_eq_sum_range`,
  `Papers.arxiv_2609_03049.IsGapPolynomial.esymm_criticalPoints_eq_monicDerivCoeff`: normalized
  derivative coefficients `C_n` and monic derivative `M(z)`.
- `Papers.arxiv_2609_03049.criticalPowerSum_eq_neg_sum_sub`,
  `Papers.arxiv_2609_03049.sum_pow_eq_neg_sum_sub`,
  `Papers.arxiv_2609_03049.criticalPowerSum_one_eq_neg_monicDerivCoeff`,
  `Papers.arxiv_2609_03049.criticalPowerSum_half_frobenius_eq_neg_sum_sub`: Newton's identities
  expressing `p_k` in terms of `p_1, …, p_{k-1}` and `C_{F - k + i}`.

## Source correspondence

Source file: `PowerSumsOfCriticalPoints.tex` (`arXiv:2609.03049v2`,
`arXiv:2609.03049`).

- Section 2 (lines 91–96): critical points counted with multiplicity (`criticalPoints`,
  `IsCriticalPointTuple`, `IsGapPolynomial.card_criticalPoints`,
  `IsGapPolynomial.exists_isCriticalPointTuple`) and power sums `p_k` (`criticalPowerSum`,
  `IsCriticalPointTuple.sum_pow_eq_criticalPowerSum`).
- Section 3, Eq. (9) (lines 111–125): monic derivative `M(z)` and normalized coefficients
  `C_n` (`monicDerivCoeff`, `monicDerivative`, `IsGapPolynomial.monic_monicDerivative`,
  `IsGapPolynomial.monicDerivative_eq_sum_range`).
- Section 3, Eq. (11) (lines 126–135, 158–162): Newton's identities for `M(z)`
  (`criticalPowerSum_eq_neg_sum_sub`, `sum_pow_eq_neg_sum_sub`), the base case `p_1 = -C_{F-1}`
  (`criticalPowerSum_one_eq_neg_monicDerivCoeff`), and the `k = F / 2` specialization
  (`criticalPowerSum_half_frobenius_eq_neg_sum_sub`).

## Formalization Notes

None in this module (see `Papers.arxiv_2609_03049.Defs` for the `i ≠ 0` hypothesis in the
pseudo-symmetric shift lemma).
-/

public section

open Polynomial

namespace Papers.arxiv_2609_03049

/-! ### Critical Points and Critical Power Sums -/

/-- The multiset of critical points of `P`, counted with multiplicity (`P.derivative.roots`). -/
@[nolint defsWithUnderscore]
noncomputable def criticalPoints {K : Type*} [CommRing K] [IsDomain K] (P : Polynomial K) :
    Multiset K := P.derivative.roots

/-- Definitional unfolding of `criticalPoints`. -/
theorem criticalPoints_def {K : Type*} [CommRing K] [IsDomain K] (P : Polynomial K) :
    criticalPoints P = P.derivative.roots := by rfl

@[simp, grind =]
theorem mem_criticalPoints_iff {K : Type*} [CommRing K] [IsDomain K] {P : Polynomial K} {z : K} :
    z ∈ criticalPoints P ↔ P.derivative ≠ 0 ∧ P.derivative.eval z = 0 := by
  rw [criticalPoints_def, Polynomial.mem_roots']; rfl

@[simp]
theorem criticalPoints_C {K : Type*} [CommRing K] [IsDomain K] (a : K) :
    criticalPoints (Polynomial.C a) = 0 := by simp [criticalPoints_def]

@[simp]
theorem criticalPoints_zero {K : Type*} [CommRing K] [IsDomain K] :
    criticalPoints (0 : Polynomial K) = 0 := by simp [criticalPoints_def]

/-- Multiplicity of `z` in `criticalPoints P` equals `P.derivative.rootMultiplicity z`. -/
theorem count_criticalPoints {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (P : Polynomial K) (z : K) :
    (criticalPoints P).count z = P.derivative.rootMultiplicity z := by
  rw [criticalPoints_def, Polynomial.count_roots]

/-- Over an algebraically closed field of characteristic zero, a gap polynomial `P` with Frobenius
number `F` has `F - 1` critical points counted with multiplicity. -/
theorem IsGapPolynomial.card_criticalPoints {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {S : AddSubmonoid ℕ} {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : (criticalPoints P).card = F - 1 := by
  rw [criticalPoints_def, IsAlgClosed.card_roots_eq_natDegree, hP.natDegree_derivative hF]

/-- An `m`-tuple `r : Fin m → K` is a *critical point tuple* of `P` if `P.derivative ≠ 0` and the
multiset of entries of `r` equals `criticalPoints P` (counting multiplicity). -/
@[nolint defsWithUnderscore]
def IsCriticalPointTuple {K : Type*} [CommRing K] [IsDomain K] (P : Polynomial K) {m : ℕ}
    (r : Fin m → K) : Prop := P.derivative ≠ 0 ∧ Finset.univ.val.map r = criticalPoints P

/-- Definitional unfolding of `IsCriticalPointTuple`. -/
theorem isCriticalPointTuple_def {K : Type*} [CommRing K] [IsDomain K] (P : Polynomial K) {m : ℕ}
    (r : Fin m → K) :
    IsCriticalPointTuple P r ↔ P.derivative ≠ 0 ∧ Finset.univ.val.map r = criticalPoints P := by
  rfl

@[simp, grind =]
theorem isCriticalPointTuple_iff {K : Type*} [CommRing K] [IsDomain K] (P : Polynomial K) {m : ℕ}
    (r : Fin m → K) :
    IsCriticalPointTuple P r ↔ P.derivative ≠ 0 ∧ Finset.univ.val.map r = criticalPoints P := by
  rfl

/-- If `r` is a critical point tuple of `P`, then `P.derivative ≠ 0`. -/
theorem IsCriticalPointTuple.derivative_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r) :
    P.derivative ≠ 0 := by exact hr.1

/-- Mapping a critical point tuple `r` over `Finset.univ.val` yields `criticalPoints P`. -/
theorem IsCriticalPointTuple.map_eq_criticalPoints {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r) :
    Finset.univ.val.map r = criticalPoints P := by exact hr.2

/-- Mapping a critical point tuple `r` over `Finset.univ.val` yields `P.derivative.roots`. -/
theorem IsCriticalPointTuple.map_eq_roots_derivative {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r) :
    Finset.univ.val.map r = P.derivative.roots := by rw [← criticalPoints_def]; exact hr.2

/-- If `r : Fin m → K` is a critical point tuple of `P`, then `(criticalPoints P).card = m`. -/
theorem IsCriticalPointTuple.card_criticalPoints {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r) :
    (criticalPoints P).card = m := by
  rw [← hr.map_eq_criticalPoints, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_fin]

/-- Over any characteristic-zero integral domain `K`, `r : Fin (F - 1) → K` is a critical point
tuple of a gap polynomial `P` iff `P.derivative = C ((F : K) * P.coeff F) * ∏ i, (X - C (r i))`. -/
theorem IsGapPolynomial.isCriticalPointTuple_iff_derivative_eq_prod {K : Type*}
    [CommRing K] [IsDomain K] [CharZero K] {S : AddSubmonoid ℕ} {P : Polynomial K}
    (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    (r : Fin (F - 1) → K) :
    IsCriticalPointTuple P r ↔ P.derivative = Polynomial.C ((F : K) * P.coeff F) *
      ∏ i : Fin (F - 1), (Polynomial.X - Polynomial.C (r i)) := by
  refine ⟨fun hr ↦ ?_, fun hfac ↦ ⟨hP.derivative_ne_zero, ?_⟩⟩
  · have hcard : P.derivative.roots.card = P.derivative.natDegree := by
      rw [← criticalPoints_def, hr.card_criticalPoints, hP.natDegree_derivative hF]
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    rw [hP.leadingCoeff_derivative hF, ← hr.map_eq_roots_derivative, Multiset.map_map,
      Function.comp_def, Finset.prod_eq_multiset_prod]
  · rw [criticalPoints_def, hfac, Polynomial.roots_C_mul _
      (hP.natCast_mul_coeff_frobenius_ne_zero hF), Finset.prod_eq_multiset_prod,
      ← Function.comp_def (f := fun a : K ↦ Polynomial.X - Polynomial.C a) (g := r),
      ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]

/-- Over an algebraically closed field of characteristic zero, every gap polynomial `P` with
Frobenius number `F` admits an `(F - 1)`-tuple of critical points. -/
theorem IsGapPolynomial.exists_isCriticalPointTuple {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] {S : AddSubmonoid ℕ} {P : Polynomial K}
    (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    ∃ r : Fin (F - 1) → K, IsCriticalPointTuple P r := by
  classical
  let e : Fin (F - 1) ≃ criticalPoints P :=
    (Fintype.equivFinOfCardEq (by rw [Multiset.card_coe, hP.card_criticalPoints hF])).symm
  refine ⟨fun i ↦ (e i : K), hP.derivative_ne_zero, ?_⟩
  have hmap := congrArg (Multiset.map fun x : criticalPoints P ↦ (x : K))
    (Multiset.map_univ_val_equiv e)
  rwa [Multiset.map_map, Multiset.map_univ_coe] at hmap

/-- Vieta's formula for the critical points of a gap polynomial `P` with Frobenius number `F`
admitting a critical point tuple `r : Fin (F - 1) → K` (`j ≤ F - 1`). -/
theorem IsGapPolynomial.mul_esymm_criticalPoints_eq {K : Type*}
    [CommRing K] [IsDomain K] [CharZero K] {S : AddSubmonoid ℕ} {P : Polynomial K}
    (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {j : ℕ} (hj : j ≤ F - 1) :
    ((F : K) * P.coeff F) * (criticalPoints P).esymm j =
      (-1) ^ j * (((F - j : ℕ) : K) * P.coeff (F - j)) := by
  have hpos : 1 ≤ F := pos_of_numericalFrobenius_eq_natCast hP.isNumericalSemigroup hF
  have hdeg : P.derivative.natDegree = F - 1 := hP.natDegree_derivative hF
  have hcard : P.derivative.roots.card = P.derivative.natDegree := by
    rw [← criticalPoints_def, hr.card_criticalPoints, hdeg]
  have hsub1 : P.derivative.natDegree - (F - 1 - j) = j := by omega
  have hsub2 : F - 1 - j + 1 = F - j := by omega
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hcard (k := F - 1 - j) (by omega)
  rw [hsub1, hP.leadingCoeff_derivative hF, ← criticalPoints_def,
    hP.coeff_derivative, hsub2] at hvieta
  have hsign : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    ((F : K) * P.coeff F) * (criticalPoints P).esymm j
      = ((-1 : K) ^ j * (-1 : K) ^ j) * (((F : K) * P.coeff F) * (criticalPoints P).esymm j) := by
          rw [hsign, one_mul]
    _ = (-1) ^ j * (((F : K) * P.coeff F) * (-1) ^ j * (criticalPoints P).esymm j) := by ring
    _ = (-1) ^ j * (((F - j : ℕ) : K) * P.coeff (F - j)) := by rw [← hvieta]

/-- Normalized Vieta formula over a characteristic-zero field (`j ≤ F - 1`). -/
theorem IsGapPolynomial.esymm_criticalPoints_eq_div {K : Type*} [Field K] [CharZero K]
    {S : AddSubmonoid ℕ} {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) {j : ℕ} (hj : j ≤ F - 1) :
    (-1) ^ j * (criticalPoints P).esymm j =
      (((F - j : ℕ) : K) * P.coeff (F - j)) / ((F : K) * P.coeff F) := by
  rw [eq_div_iff (hP.natCast_mul_coeff_frobenius_ne_zero hF)]
  have hmul := hP.mul_esymm_criticalPoints_eq hF hr hj
  have hsign : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (-1) ^ j * (criticalPoints P).esymm j * ((F : K) * P.coeff F)
      = (-1) ^ j * (((F : K) * P.coeff F) * (criticalPoints P).esymm j) := by ring
    _ = (-1) ^ j * ((-1) ^ j * (((F - j : ℕ) : K) * P.coeff (F - j))) := by rw [hmul]
    _ = ((-1) ^ j * (-1) ^ j) * (((F - j : ℕ) : K) * P.coeff (F - j)) := by ring
    _ = ((F - j : ℕ) : K) * P.coeff (F - j) := by rw [hsign, one_mul]

/-- The `k`-th power sum `p_k` of the critical points of `P`, counted with multiplicity. -/
@[nolint defsWithUnderscore]
noncomputable def criticalPowerSum {K : Type*} [CommRing K] [IsDomain K]
    (P : Polynomial K) (k : ℕ) : K := ((criticalPoints P).map (· ^ k)).sum

/-- Definitional unfolding of `criticalPowerSum`. -/
theorem criticalPowerSum_def {K : Type*} [CommRing K] [IsDomain K] (P : Polynomial K) (k : ℕ) :
    criticalPowerSum P k = ((criticalPoints P).map (· ^ k)).sum := by rfl

@[simp, grind =]
theorem criticalPowerSum_zero {K : Type*} [CommRing K] [IsDomain K] (P : Polynomial K) :
    criticalPowerSum P 0 = ((criticalPoints P).card : K) := by simp [criticalPowerSum_def]

/-- At exponent `1`, `criticalPowerSum P 1` equals the sum of `criticalPoints P`. -/
theorem criticalPowerSum_one {K : Type*} [CommRing K] [IsDomain K] (P : Polynomial K) :
    criticalPowerSum P 1 = (criticalPoints P).sum := by simp [criticalPowerSum_def]

@[simp]
theorem criticalPowerSum_C {K : Type*} [CommRing K] [IsDomain K] (a : K) (k : ℕ) :
    criticalPowerSum (Polynomial.C a) k = 0 := by simp [criticalPowerSum_def]

/-- For any critical point tuple `r : Fin m → K` of `P`, `∑ i, r i ^ k = criticalPowerSum P k`. -/
theorem IsCriticalPointTuple.sum_pow_eq_criticalPowerSum {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r) (k : ℕ) :
    ∑ i : Fin m, r i ^ k = criticalPowerSum P k := by
  rw [criticalPowerSum_def, ← hr.map_eq_criticalPoints, Multiset.map_map, Function.comp_def,
    Finset.sum_map_val]

/-- Evaluating `MvPolynomial.psum (Fin m) K k` at a critical point tuple `r` of `P` yields
`criticalPowerSum P k`. -/
theorem IsCriticalPointTuple.aeval_psum_eq {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r) (k : ℕ) :
    MvPolynomial.aeval r (MvPolynomial.psum (Fin m) K k) = criticalPowerSum P k := by
  rw [← hr.sum_pow_eq_criticalPowerSum]; simp [MvPolynomial.psum]

/-- Evaluating `MvPolynomial.psumPart (Fin m) K μ` at a critical point tuple `r` of `P` yields
`(μ.parts.map (criticalPowerSum P)).prod`. -/
theorem IsCriticalPointTuple.aeval_psumPart_eq {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m d : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r)
    (μ : d.Partition) : MvPolynomial.aeval r (MvPolynomial.psumPart (Fin m) K μ) =
      (μ.parts.map (criticalPowerSum P)).prod := by
  rw [MvPolynomial.psumPart, map_multiset_prod (MvPolynomial.aeval (R := K) r), Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ hr.aeval_psum_eq k)

/-- Evaluating `Q : MvPolynomial.symmetricSubalgebra (Fin m) K` at `criticalPoints P` coincides
with `MvPolynomial.aeval r Q.1` for any critical point tuple `r : Fin m → K` of `P`. -/
theorem IsCriticalPointTuple.aevalMultiset_eq_aeval {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r)
    (Q : MvPolynomial.symmetricSubalgebra (Fin m) K) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin m) K (criticalPoints P) Q =
      MvPolynomial.aeval r Q.1 := by
  rw [← hr.map_eq_criticalPoints, MvPolynomial.symmetricSubalgebra.aevalMultiset_map]

/-- Evaluating `MvPolynomial.esymm (Fin m) K k` at a critical point tuple `r` of `P` yields
`(criticalPoints P).esymm k`. -/
theorem IsCriticalPointTuple.esymm_criticalPoints_eq_aeval {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r) (k : ℕ) :
    (criticalPoints P).esymm k = MvPolynomial.aeval r (MvPolynomial.esymm (Fin m) K k) := by
  rw [← hr.map_eq_criticalPoints, ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin m) K k r]

/-- For any critical point tuple `r` of `P`, `∑ i, P.eval (r i)` equals
`((criticalPoints P).map P.eval).sum`. -/
theorem IsCriticalPointTuple.sum_eval_eq {K : Type*} [CommRing K] [IsDomain K]
    {P : Polynomial K} {m : ℕ} {r : Fin m → K} (hr : IsCriticalPointTuple P r) :
    ∑ i : Fin m, P.eval (r i) = ((criticalPoints P).map P.eval).sum := by
  rw [← hr.map_eq_criticalPoints, Multiset.map_map, Function.comp_def, Finset.sum_map_val]

/-! ### Monic Derivative and Newton's Identities -/

/-- Normalized coefficient `(n * c_n) / (F * c_F)` for `n ∈ S.numericalGaps`, and `0` for `n ∈ S`.
-/
@[nolint defsWithUnderscore]
noncomputable def monicDerivCoeff {K : Type*} [Field K] (S : AddSubmonoid ℕ)
    (P : Polynomial K) (F n : ℕ) : K :=
  @ite K (n ∈ S.numericalGaps) (Classical.propDecidable _)
    (((n : K) * P.coeff n) / ((F : K) * P.coeff F)) 0

/-- Definitional unfolding of `monicDerivCoeff`. -/
theorem monicDerivCoeff_def {K : Type*} [Field K] (S : AddSubmonoid ℕ) (P : Polynomial K)
    (F n : ℕ) :
    monicDerivCoeff S P F n =
      @ite K (n ∈ S.numericalGaps) (Classical.propDecidable _)
        (((n : K) * P.coeff n) / ((F : K) * P.coeff F)) 0 := by rfl

/-- Evaluation of `monicDerivCoeff` at a gap `n ∈ S.numericalGaps`. -/
theorem monicDerivCoeff_of_mem_numericalGaps {K : Type*} [Field K] {S : AddSubmonoid ℕ}
    (P : Polynomial K) (F : ℕ) {n : ℕ} (hn : n ∈ S.numericalGaps) :
    monicDerivCoeff S P F n = ((n : K) * P.coeff n) / ((F : K) * P.coeff F) := by
  rw [monicDerivCoeff_def, @ite_eq_left_iff _ _ (Classical.propDecidable _)]
  exact fun h ↦ (h hn).elim

/-- Evaluation of `monicDerivCoeff` at a semigroup element `n ∈ S` gives `0`. -/
theorem monicDerivCoeff_of_mem {K : Type*} [Field K] {S : AddSubmonoid ℕ} (P : Polynomial K)
    (F : ℕ) {n : ℕ} (hn : n ∈ S) : monicDerivCoeff S P F n = 0 := by
  rw [monicDerivCoeff_def, @ite_eq_right_iff _ _ (Classical.propDecidable _)]
  exact fun h ↦ (S.mem_numericalGaps.mp h hn).elim

@[simp, grind =]
theorem monicDerivCoeff_zero {K : Type*} [Field K] (S : AddSubmonoid ℕ) (P : Polynomial K)
    (F : ℕ) : monicDerivCoeff S P F 0 = 0 :=
  monicDerivCoeff_of_mem P F S.zero_mem

/-- Over any field, for a gap polynomial `P`, `monicDerivCoeff S P F n = (n * c_n) / (F * c_F)` at
all `n : ℕ`. -/
theorem IsGapPolynomial.monicDerivCoeff_eq_div {K : Type*} [Field K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) (F n : ℕ) :
    monicDerivCoeff S P F n = ((n : K) * P.coeff n) / ((F : K) * P.coeff F) := by
  by_cases hn : n ∈ S.numericalGaps
  · exact monicDerivCoeff_of_mem_numericalGaps P F hn
  · rw [monicDerivCoeff_def, (@ite_eq_right_iff _ _ (Classical.propDecidable _)).mpr
      fun h ↦ (hn h).elim]
    have hcoeff : P.coeff n = 0 := by
      by_contra hne; exact hn (hP.mem_numericalGaps_of_coeff_ne_zero hne)
    rw [hcoeff, mul_zero, zero_div]

/-- For a pseudo-gap polynomial `P` with Frobenius number `F`,
`monicDerivCoeff S P F (F / 2) = 0`. -/
theorem IsPseudoGapPolynomial.monicDerivCoeff_half_frobenius {K : Type*} [Field K]
    {S : AddSubmonoid ℕ} {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : monicDerivCoeff S P F (F / 2) = 0 := by
  rw [hP.isGapPolynomial.monicDerivCoeff_eq_div F (F / 2), hP.coeff_half_frobenius hF,
    mul_zero, zero_div]

/-- The monic normalization `(P.derivative.leadingCoeff)⁻¹ • P.derivative` of `P.derivative`. -/
@[nolint defsWithUnderscore]
noncomputable def monicDerivative {K : Type*} [Field K] (P : Polynomial K) : Polynomial K :=
  (P.derivative.leadingCoeff)⁻¹ • P.derivative

/-- Definitional unfolding of `monicDerivative`. -/
theorem monicDerivative_def {K : Type*} [Field K] (P : Polynomial K) :
    monicDerivative P = (P.derivative.leadingCoeff)⁻¹ • P.derivative := by rfl

@[simp, grind =] theorem monicDerivative_C {K : Type*} [Field K] (a : K) :
    monicDerivative (Polynomial.C a) = 0 := by simp [monicDerivative_def]

@[simp, grind =] theorem monicDerivative_zero {K : Type*} [Field K] :
    monicDerivative (0 : Polynomial K) = 0 := by simp [monicDerivative_def]

section CharZeroField

variable {K : Type*} [Field K] [CharZero K] {S : AddSubmonoid ℕ}

/-- At the Frobenius number `F`, `monicDerivCoeff S P F F = 1` for any gap polynomial `P`. -/
theorem IsGapPolynomial.monicDerivCoeff_frobenius {P : Polynomial K} (hP : IsGapPolynomial S P)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) : monicDerivCoeff S P F F = 1 := by
  rw [hP.monicDerivCoeff_eq_div F F, div_self (hP.natCast_mul_coeff_frobenius_ne_zero hF)]

/-- Over a characteristic-zero field, the monic derivative of any gap polynomial is monic. -/
theorem IsGapPolynomial.monic_monicDerivative {P : Polynomial K} (hP : IsGapPolynomial S P) :
    (monicDerivative P).Monic := by
  rw [Polynomial.Monic, monicDerivative_def, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, inv_mul_cancel₀ hP.leadingCoeff_derivative_ne_zero]

/-- The monic derivative of a gap polynomial with Frobenius number `F` has degree `F - 1`. -/
theorem IsGapPolynomial.natDegree_monicDerivative {P : Polynomial K} (hP : IsGapPolynomial S P)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) : (monicDerivative P).natDegree = F - 1 := by
  rw [monicDerivative_def, Polynomial.smul_eq_C_mul,
    Polynomial.natDegree_C_mul (inv_ne_zero hP.leadingCoeff_derivative_ne_zero),
    hP.natDegree_derivative hF]

/-- The roots of `monicDerivative P` coincide with `criticalPoints P`. -/
theorem IsGapPolynomial.roots_monicDerivative {P : Polynomial K} (hP : IsGapPolynomial S P) :
    (monicDerivative P).roots = criticalPoints P := by
  rw [monicDerivative_def, Polynomial.smul_eq_C_mul,
    Polynomial.roots_C_mul _ (inv_ne_zero hP.leadingCoeff_derivative_ne_zero), criticalPoints_def]

/-- Expansion of `monicDerivative P` over `{0, …, F - 1}` in terms of `monicDerivCoeff`. -/
theorem IsGapPolynomial.monicDerivative_eq_sum_range {P : Polynomial K} (hP : IsGapPolynomial S P)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    monicDerivative P = ∑ n ∈ Finset.range F,
      Polynomial.C (monicDerivCoeff S P F (n + 1)) * Polynomial.X ^ n := by
  rw [monicDerivative_def, hP.leadingCoeff_derivative hF, hP.derivative_eq_sum_range hF,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, inv_mul_eq_div,
    ← hP.monicDerivCoeff_eq_div F (n + 1)]

/-- Vieta's identity relating elementary symmetric functions of critical points to
`monicDerivCoeff` for every `j ≤ F`. -/
theorem IsGapPolynomial.esymm_criticalPoints_eq_monicDerivCoeff {P : Polynomial K}
    (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {j : ℕ} (hj : j ≤ F) :
    (-1) ^ j * (criticalPoints P).esymm j = monicDerivCoeff S P F (F - j) := by
  have hpos : 1 ≤ F := pos_of_numericalFrobenius_eq_natCast hP.isNumericalSemigroup hF
  rcases lt_or_eq_of_le hj with hlt | rfl
  · rw [hP.esymm_criticalPoints_eq_div hF hr (by omega), hP.monicDerivCoeff_eq_div F (F - j)]
  · have hcard : (criticalPoints P).card < j := by rw [hr.card_criticalPoints]; omega
    rw [Multiset.esymm_of_card_lt hcard, mul_zero, Nat.sub_self, monicDerivCoeff_zero]

/-- Newton's identity expressing the `k`-th critical power sum via lower critical power sums and
normalized derivative coefficients for `1 ≤ k ≤ F`. -/
theorem criticalPowerSum_eq_neg_sum_sub {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkF : k ≤ F) :
    criticalPowerSum P k =
      -(∑ i ∈ Finset.Icc 1 (k - 1),
        criticalPowerSum P i * monicDerivCoeff S P F (F - k + i)) -
        (k : K) * monicDerivCoeff S P F (F - k) := by
  have hNI := congrArg (MvPolynomial.aeval r)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin (F - 1)) K k (by omega))
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    hr.aeval_psum_eq, ← hr.esymm_criticalPoints_eq_aeval] at hNI
  have hlead : (-1 : K) ^ (k + 1) * (k : K) * (criticalPoints P).esymm k =
      -((k : K) * monicDerivCoeff S P F (F - k)) := by
    rw [← hP.esymm_criticalPoints_eq_monicDerivCoeff hF hr hkF, pow_succ]; ring
  have hsum : (∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
      (-1 : K) ^ a.1 * (criticalPoints P).esymm a.1 * criticalPowerSum P a.2) =
      ∑ i ∈ Finset.Icc 1 (k - 1),
        criticalPowerSum P i * monicDerivCoeff S P F (F - k + i) := by
    refine Finset.sum_nbij' (fun a ↦ a.2) (fun i ↦ (k - i, i))
      (fun a ha ↦ ?_) (fun i hi ↦ ?_) (fun a ha ↦ ?_) (fun _ _ ↦ rfl) (fun a ha ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo,
        Finset.mem_Icc] at ha ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo,
        Finset.mem_Icc] at hi ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha; exact Prod.ext (by omega) rfl
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
      rw [mul_comm _ (criticalPowerSum P a.2),
        hP.esymm_criticalPoints_eq_monicDerivCoeff hF hr (by omega),
        show F - a.1 = F - k + a.2 by omega]
  rw [hNI, hlead, hsum]; ring

/-- Tuple form of Newton's identity for `∑ j, r j ^ k` (`1 ≤ k ≤ F`). -/
theorem sum_pow_eq_neg_sum_sub {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkF : k ≤ F) :
    ∑ j : Fin (F - 1), r j ^ k =
      -(∑ i ∈ Finset.Icc 1 (k - 1),
        (∑ j : Fin (F - 1), r j ^ i) * monicDerivCoeff S P F (F - k + i)) -
        (k : K) * monicDerivCoeff S P F (F - k) := by
  simp only [hr.sum_pow_eq_criticalPowerSum]
  exact criticalPowerSum_eq_neg_sum_sub hP hF hr hk1 hkF

/-- Base case `k = 1` of Newton's identity: `p_1 = -C_{F - 1}`. -/
theorem criticalPowerSum_one_eq_neg_monicDerivCoeff {P : Polynomial K} (hP : IsGapPolynomial S P)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) :
    criticalPowerSum P 1 = -monicDerivCoeff S P F (F - 1) := by
  simpa using criticalPowerSum_eq_neg_sum_sub hP hF hr le_rfl
    (pos_of_numericalFrobenius_eq_natCast hP.isNumericalSemigroup hF)

/-- Specialization of Newton's identity at `k = F / 2` when `F` is even:
`p_{F/2} = -∑_{i=1}^{F/2 - 1} p_i C_{F/2 + i} - (F / 2) C_{F/2}`. -/
theorem criticalPowerSum_half_frobenius_eq_neg_sum_sub {P : Polynomial K}
    (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) (hEven : Even F)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    criticalPowerSum P (F / 2) =
      -(∑ i ∈ Finset.Icc 1 (F / 2 - 1),
        criticalPowerSum P i * monicDerivCoeff S P F (F / 2 + i)) -
        ((F / 2 : ℕ) : K) * monicDerivCoeff S P F (F / 2) := by
  have hpos : 1 ≤ F := pos_of_numericalFrobenius_eq_natCast hP.isNumericalSemigroup hF
  have hsub : F - F / 2 = F / 2 := by obtain ⟨m, rfl⟩ := hEven; omega
  have h2F : 1 ≤ F / 2 ∧ F / 2 ≤ F := by obtain ⟨m, rfl⟩ := hEven; omega
  simpa [hsub] using criticalPowerSum_eq_neg_sum_sub hP hF hr h2F.1 h2F.2

end CharZeroField

end Papers.arxiv_2609_03049
