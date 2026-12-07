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

public import Papers.arxiv_2609_03049.GapPowerSums
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis

/-!
# Symmetric-Polynomial and Critical-Value Corollaries

This module formalizes the Section 4 corollaries of Pavel Grinfeld, *"Power sums of critical points
of gap polynomials for symmetric and pseudo-symmetric numerical semigroups"* (`arXiv:2609.03049v2`,
`arXiv:2609.03049`), together with concrete complex instantiations on `⟨4, 5⟩` and `⟨4, 5, 7⟩`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_03049.aeval_prod_psum_eq_zero`,
  `Papers.arxiv_2609_03049.prod_sum_pow_eq_zero`,
  `Papers.arxiv_2609_03049.prod_criticalPowerSum_eq_zero`,
  `Papers.arxiv_2609_03049.aeval_psumPart_eq_zero`,
  `Papers.arxiv_2609_03049.aevalMultiset_psumPart_eq_zero` (and symmetric / pseudo-symmetric
  specializations): vanishing of power-sum products containing at least one gap factor.
- `Papers.arxiv_2609_03049.exists_mem_parts_mem_numericalGaps`,
  `Papers.arxiv_2609_03049.aeval_eq_zero_of_isHomogeneous`,
  `Papers.arxiv_2609_03049.aevalMultiset_eq_zero_of_isHomogeneous`,
  `Papers.arxiv_2609_03049.aeval_esymm_eq_zero`,
  `Papers.arxiv_2609_03049.esymm_criticalPoints_eq_zero` (and symmetric / pseudo-symmetric
  specializations): vanishing of homogeneous symmetric and elementary symmetric polynomials of gap
  degree at the critical points.
- `Papers.arxiv_2609_03049.sum_eval_eq_zero`,
  `Papers.arxiv_2609_03049.sum_map_eval_criticalPoints_eq_zero` (and symmetric / pseudo-symmetric
  specializations): vanishing of the sum of the critical values of a gap or pseudo-gap polynomial.

## Source correspondence

Source file: `PowerSumsOfCriticalPoints.tex` (`arXiv:2609.03049v2`,
`arXiv:2609.03049`).

- Section 4, Corollary 1 (lines 181–186): vanishing of power-sum products with a gap exponent
  (`aeval_prod_psum_eq_zero`, `prod_sum_pow_eq_zero`, `prod_criticalPowerSum_eq_zero`,
  `aeval_psumPart_eq_zero`, `aevalMultiset_psumPart_eq_zero`).
- Section 4, Corollary 2 (lines 188–207): partition gap-part lemma
  (`exists_mem_parts_mem_numericalGaps`), homogeneous symmetric polynomial vanishing via the
  power-sum basis (`aeval_eq_zero_of_isHomogeneous`, `aevalMultiset_eq_zero_of_isHomogeneous`), and
  elementary symmetric polynomial vanishing (`aeval_esymm_eq_zero`, `esymm_criticalPoints_eq_zero`).
- Section 4, Corollary 3 (lines 209–230): vanishing of the sum of the critical values by exchanging
  summation order (`sum_eval_eq_zero`, `sum_map_eval_criticalPoints_eq_zero`).

## Formalization Notes

None in this module (see `Papers.arxiv_2609_03049.Defs` for the `i ≠ 0` hypothesis in the
pseudo-symmetric shift lemma).
-/

public section

open Polynomial

namespace Papers.arxiv_2609_03049

private lemma isGapPolynomial_of_disj {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) : IsGapPolynomial S P := by
  rcases hSP with ⟨_, hP⟩ | ⟨_, hP⟩ <;> [exact hP; exact hP.isGapPolynomial]

/-! ### Power-Sum Products, Symmetric Polynomials, and Critical Values -/

section Corollaries

variable {K : Type*} [Field K] [CharZero K] {S : AddSubmonoid ℕ}

/-- Over a characteristic-zero field, any finite product of multivariate power sums in `F - 1`
variables vanishes at a critical point tuple `r` whenever at least one exponent is a gap of `S`,
under either a symmetric semigroup with gap polynomial or a pseudo-symmetric semigroup with
pseudo-gap polynomial. -/
theorem aeval_prod_psum_eq_zero {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) {l : ℕ} {lam : Fin l → ℕ}
    (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    MvPolynomial.aeval r (∏ j : Fin l, MvPolynomial.psum (Fin (F - 1)) K (lam j)) = 0 := by
  obtain ⟨j, hj⟩ := hlam; rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [hr.aeval_psum_eq, ← hr.sum_pow_eq_criticalPowerSum]
  exact sum_pow_eq_zero hF hSP hr hj

/-- Over a characteristic-zero field, for a symmetric numerical semigroup `S` with Frobenius number
`F` and a gap polynomial `P`, any product `∏ j, p_{lam j}` vanishes at a critical point tuple `r`
whenever at least one `lam j` is a gap of `S`. -/
theorem aeval_prod_psum_eq_zero_of_isSymmetricNumerical (hSym : S.IsSymmetricNumerical) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {l : ℕ} {lam : Fin l → ℕ}
    (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    MvPolynomial.aeval r (∏ j : Fin l, MvPolynomial.psum (Fin (F - 1)) K (lam j)) = 0 :=
  aeval_prod_psum_eq_zero hF (Or.inl ⟨hSym, hP⟩) hr hlam

/-- Over a characteristic-zero field, for a pseudo-symmetric numerical semigroup `S` with Frobenius
number `F` and a pseudo-gap polynomial `P`, any product `∏ j, p_{lam j}` vanishes at a critical
point tuple `r` whenever at least one `lam j` is a gap of `S`. -/
theorem aeval_prod_psum_eq_zero_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {l : ℕ} {lam : Fin l → ℕ}
    (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    MvPolynomial.aeval r (∏ j : Fin l, MvPolynomial.psum (Fin (F - 1)) K (lam j)) = 0 :=
  aeval_prod_psum_eq_zero hF (Or.inr ⟨hPS, hP⟩) hr hlam

/-- Over a characteristic-zero field, any scalar product `∏ j, ∑ i, r i ^ lam j` vanishes at a
critical point tuple `r` whenever at least one exponent `lam j` belongs to `S.numericalGaps`. -/
theorem prod_sum_pow_eq_zero {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) {l : ℕ} {lam : Fin l → ℕ}
    (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    ∏ j : Fin l, (∑ i : Fin (F - 1), r i ^ lam j) = 0 :=
  let ⟨j, hj⟩ := hlam
  Finset.prod_eq_zero (Finset.mem_univ j) (sum_pow_eq_zero hF hSP hr hj)

/-- Over a characteristic-zero field, for a symmetric numerical semigroup `S` with Frobenius number
`F` and gap polynomial `P`, `∏ j, ∑ i, r i ^ lam j = 0` whenever some `lam j ∈ S.numericalGaps`. -/
theorem prod_sum_pow_eq_zero_of_isSymmetricNumerical (hSym : S.IsSymmetricNumerical) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {l : ℕ} {lam : Fin l → ℕ}
    (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    ∏ j : Fin l, (∑ i : Fin (F - 1), r i ^ lam j) = 0 :=
  prod_sum_pow_eq_zero hF (Or.inl ⟨hSym, hP⟩) hr hlam

/-- Over a characteristic-zero field, for a pseudo-symmetric numerical semigroup `S` with Frobenius
number `F` and pseudo-gap polynomial `P`, `∏ j, ∑ i, r i ^ lam j = 0` whenever some
`lam j ∈ S.numericalGaps`. -/
theorem prod_sum_pow_eq_zero_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {l : ℕ} {lam : Fin l → ℕ}
    (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    ∏ j : Fin l, (∑ i : Fin (F - 1), r i ^ lam j) = 0 :=
  prod_sum_pow_eq_zero hF (Or.inr ⟨hPS, hP⟩) hr hlam

/-- Over an algebraically closed field of characteristic zero, `∏ j, criticalPowerSum P (lam j) = 0`
whenever at least one `lam j` is a gap of `S`, for symmetric gap or pseudo-symmetric pseudo-gap
polynomials. -/
theorem prod_criticalPowerSum_eq_zero [IsAlgClosed K] {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P))
    {l : ℕ} {lam : Fin l → ℕ} (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    ∏ j : Fin l, criticalPowerSum P (lam j) = 0 :=
  let ⟨j, hj⟩ := hlam
  Finset.prod_eq_zero (Finset.mem_univ j) (criticalPowerSum_eq_zero hSP hj)

/-- Over an algebraically closed field of characteristic zero, for a symmetric numerical semigroup
`S` and gap polynomial `P`, `∏ j, criticalPowerSum P (lam j) = 0` whenever some
`lam j ∈ S.numericalGaps`. -/
theorem prod_criticalPowerSum_eq_zero_of_isSymmetricNumerical [IsAlgClosed K]
    (hSym : S.IsSymmetricNumerical) {P : Polynomial K} (hP : IsGapPolynomial S P) {l : ℕ}
    {lam : Fin l → ℕ} (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    ∏ j : Fin l, criticalPowerSum P (lam j) = 0 :=
  prod_criticalPowerSum_eq_zero (Or.inl ⟨hSym, hP⟩) hlam

/-- Over an algebraically closed field of characteristic zero, for a pseudo-symmetric numerical
semigroup `S` and pseudo-gap polynomial `P`, `∏ j, criticalPowerSum P (lam j) = 0` whenever some
`lam j ∈ S.numericalGaps`. -/
theorem prod_criticalPowerSum_eq_zero_of_isPseudoSymmetric [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {l : ℕ}
    {lam : Fin l → ℕ} (hlam : ∃ j : Fin l, lam j ∈ S.numericalGaps) :
    ∏ j : Fin l, criticalPowerSum P (lam j) = 0 :=
  prod_criticalPowerSum_eq_zero (Or.inr ⟨hPS, hP⟩) hlam

/-- Over a characteristic-zero field, the partition power-sum polynomial `MvPolynomial.psumPart`
vanishes at a critical point tuple `r` whenever at least one part of `μ` belongs to
`S.numericalGaps`. -/
theorem aeval_psumPart_eq_zero {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) {d : ℕ} {μ : d.Partition}
    (hμ : ∃ k ∈ μ.parts, k ∈ S.numericalGaps) :
    MvPolynomial.aeval r (MvPolynomial.psumPart (Fin (F - 1)) K μ) = 0 := by
  obtain ⟨k, hk_mem, hk_gap⟩ := hμ
  rw [hr.aeval_psumPart_eq]
  refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨k, hk_mem, ?_⟩)
  rw [← hr.sum_pow_eq_criticalPowerSum]
  exact sum_pow_eq_zero hF hSP hr hk_gap

/-- Over a characteristic-zero field, for a symmetric numerical semigroup `S` with Frobenius number
`F` and gap polynomial `P`, `MvPolynomial.psumPart` vanishes at `r` whenever `μ` has a gap part. -/
theorem aeval_psumPart_eq_zero_of_isSymmetricNumerical (hSym : S.IsSymmetricNumerical) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {d : ℕ} {μ : d.Partition}
    (hμ : ∃ k ∈ μ.parts, k ∈ S.numericalGaps) :
    MvPolynomial.aeval r (MvPolynomial.psumPart (Fin (F - 1)) K μ) = 0 :=
  aeval_psumPart_eq_zero hF (Or.inl ⟨hSym, hP⟩) hr hμ

/-- Over a characteristic-zero field, for a pseudo-symmetric numerical semigroup `S` with Frobenius
number `F` and pseudo-gap polynomial `P`, `MvPolynomial.psumPart` vanishes at `r` whenever `μ` has
a gap part. -/
theorem aeval_psumPart_eq_zero_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {d : ℕ} {μ : d.Partition}
    (hμ : ∃ k ∈ μ.parts, k ∈ S.numericalGaps) :
    MvPolynomial.aeval r (MvPolynomial.psumPart (Fin (F - 1)) K μ) = 0 :=
  aeval_psumPart_eq_zero hF (Or.inr ⟨hPS, hP⟩) hr hμ

/-- Over an algebraically closed field of characteristic zero, `aevalMultiset` of
`MvPolynomial.psumPart (Fin (F - 1)) K μ` at `criticalPoints P` vanishes whenever `μ` has a part in
`S.numericalGaps`. -/
theorem aevalMultiset_psumPart_eq_zero [IsAlgClosed K] {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {d : ℕ} {μ : d.Partition}
    (hμ : ∃ k ∈ μ.parts, k ∈ S.numericalGaps) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin (F - 1)) K (criticalPoints P)
      ⟨MvPolynomial.psumPart (Fin (F - 1)) K μ,
        TauCeti.psumPart_isSymmetric (σ := Fin (F - 1)) K μ⟩ = 0 := by
  obtain ⟨r, hr⟩ := (isGapPolynomial_of_disj hSP).exists_isCriticalPointTuple hF
  rw [hr.aevalMultiset_eq_aeval]; exact aeval_psumPart_eq_zero hF hSP hr hμ

/-- Over an algebraically closed field of characteristic zero, for a symmetric numerical semigroup
`S` with Frobenius number `F` and gap polynomial `P`, `aevalMultiset` of `MvPolynomial.psumPart` at
`criticalPoints P` vanishes whenever `μ` has a part in `S.numericalGaps`. -/
theorem aevalMultiset_psumPart_eq_zero_of_isSymmetricNumerical [IsAlgClosed K]
    (hSym : S.IsSymmetricNumerical) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {P : Polynomial K} (hP : IsGapPolynomial S P) {d : ℕ} {μ : d.Partition}
    (hμ : ∃ k ∈ μ.parts, k ∈ S.numericalGaps) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin (F - 1)) K (criticalPoints P)
      ⟨MvPolynomial.psumPart (Fin (F - 1)) K μ,
        TauCeti.psumPart_isSymmetric (σ := Fin (F - 1)) K μ⟩ = 0 :=
  aevalMultiset_psumPart_eq_zero hF (Or.inl ⟨hSym, hP⟩) hμ

/-- Over an algebraically closed field of characteristic zero, for a pseudo-symmetric numerical
semigroup `S` with Frobenius number `F` and pseudo-gap polynomial `P`, `aevalMultiset` of
`MvPolynomial.psumPart` at `criticalPoints P` vanishes whenever `μ` has a part in
`S.numericalGaps`. -/
theorem aevalMultiset_psumPart_eq_zero_of_isPseudoSymmetric [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {d : ℕ} {μ : d.Partition}
    (hμ : ∃ k ∈ μ.parts, k ∈ S.numericalGaps) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin (F - 1)) K (criticalPoints P)
      ⟨MvPolynomial.psumPart (Fin (F - 1)) K μ,
        TauCeti.psumPart_isSymmetric (σ := Fin (F - 1)) K μ⟩ = 0 :=
  aevalMultiset_psumPart_eq_zero hF (Or.inr ⟨hPS, hP⟩) hμ

/-- Every integer partition `μ` of a gap `g ∈ S.numericalGaps` contains at least one part in
`S.numericalGaps`. -/
theorem exists_mem_parts_mem_numericalGaps {g : ℕ} (hg : g ∈ S.numericalGaps) (μ : g.Partition) :
    ∃ k ∈ μ.parts, k ∈ S.numericalGaps := by
  by_contra hnone
  have hgS : g ∈ S := by
    rw [← μ.parts_sum]
    exact Multiset.sum_induction _ _ (fun _ _ ↦ S.add_mem) S.zero_mem fun k hk ↦ by
      by_contra hk_not; exact hnone ⟨k, hk, S.mem_numericalGaps.mpr hk_not⟩
  exact S.mem_numericalGaps.mp hg hgS

/-- Over a characteristic-zero field, every homogeneous symmetric polynomial `Q` in `F - 1`
variables of gap degree `g ∈ S.numericalGaps` vanishes at any critical point tuple `r`. -/
theorem aeval_eq_zero_of_isHomogeneous {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {P : Polynomial K} (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps)
    {Q : MvPolynomial (Fin (F - 1)) K} (hQsymm : Q.IsSymmetric) (hQhom : Q.IsHomogeneous g) :
    MvPolynomial.aeval r Q = 0 := by
  have hmem : Q ∈ TauCeti.symmetricHomogeneousSubmodule (Fin (F - 1)) K g :=
    TauCeti.mem_symmetricHomogeneousSubmodule.mpr ⟨hQsymm, hQhom⟩
  rw [← TauCeti.span_psumPart_eq_symmetricHomogeneousSubmodule (Fin (F - 1)) K g] at hmem
  refine Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval r q = 0)
    (fun _ hq ↦ ?_) (map_zero _) (fun _ _ _ _ hx hy ↦ ?_) (fun a _ _ hx ↦ ?_) hmem
  · obtain ⟨μ, rfl⟩ := hq
    exact aeval_psumPart_eq_zero hF hSP hr (exists_mem_parts_mem_numericalGaps hg μ)
  · rw [map_add, hx, hy, add_zero]
  · rw [map_smul, hx, smul_zero]

/-- Over a characteristic-zero field, for a symmetric numerical semigroup `S` with Frobenius number
`F` and gap polynomial `P`, every homogeneous symmetric polynomial `Q` in `F - 1` variables of gap
degree `g ∈ S.numericalGaps` vanishes at any critical point tuple `r`. -/
theorem aeval_eq_zero_of_isHomogeneous_of_isSymmetricNumerical (hSym : S.IsSymmetricNumerical)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps)
    {Q : MvPolynomial (Fin (F - 1)) K} (hQsymm : Q.IsSymmetric) (hQhom : Q.IsHomogeneous g) :
    MvPolynomial.aeval r Q = 0 :=
  aeval_eq_zero_of_isHomogeneous hF (Or.inl ⟨hSym, hP⟩) hr hg hQsymm hQhom

/-- Over a characteristic-zero field, for a pseudo-symmetric numerical semigroup `S` with Frobenius
number `F` and pseudo-gap polynomial `P`, every homogeneous symmetric polynomial `Q` in `F - 1`
variables of gap degree `g ∈ S.numericalGaps` vanishes at any critical point tuple `r`. -/
theorem aeval_eq_zero_of_isHomogeneous_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps)
    {Q : MvPolynomial (Fin (F - 1)) K} (hQsymm : Q.IsSymmetric) (hQhom : Q.IsHomogeneous g) :
    MvPolynomial.aeval r Q = 0 :=
  aeval_eq_zero_of_isHomogeneous hF (Or.inr ⟨hPS, hP⟩) hr hg hQsymm hQhom

/-- Over an algebraically closed field of characteristic zero, `aevalMultiset` of any homogeneous
symmetric polynomial `Q` in `F - 1` variables of gap degree `g ∈ S.numericalGaps` at
`criticalPoints P` vanishes. -/
theorem aevalMultiset_eq_zero_of_isHomogeneous [IsAlgClosed K] {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {g : ℕ} (hg : g ∈ S.numericalGaps)
    {Q : MvPolynomial (Fin (F - 1)) K} (hQsymm : Q.IsSymmetric) (hQhom : Q.IsHomogeneous g) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin (F - 1)) K (criticalPoints P)
      ⟨Q, hQsymm⟩ = 0 := by
  obtain ⟨r, hr⟩ := (isGapPolynomial_of_disj hSP).exists_isCriticalPointTuple hF
  rw [hr.aevalMultiset_eq_aeval]; exact aeval_eq_zero_of_isHomogeneous hF hSP hr hg hQsymm hQhom

/-- Over an algebraically closed field of characteristic zero, for a symmetric numerical semigroup
`S` with Frobenius number `F` and gap polynomial `P`, `aevalMultiset` of any homogeneous symmetric
polynomial `Q` of gap degree `g ∈ S.numericalGaps` at `criticalPoints P` vanishes. -/
theorem aevalMultiset_eq_zero_of_isHomogeneous_of_isSymmetricNumerical [IsAlgClosed K]
    (hSym : S.IsSymmetricNumerical) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {P : Polynomial K} (hP : IsGapPolynomial S P) {g : ℕ} (hg : g ∈ S.numericalGaps)
    {Q : MvPolynomial (Fin (F - 1)) K} (hQsymm : Q.IsSymmetric) (hQhom : Q.IsHomogeneous g) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin (F - 1)) K (criticalPoints P)
      ⟨Q, hQsymm⟩ = 0 :=
  aevalMultiset_eq_zero_of_isHomogeneous hF (Or.inl ⟨hSym, hP⟩) hg hQsymm hQhom

/-- Over an algebraically closed field of characteristic zero, for a pseudo-symmetric numerical
semigroup `S` with Frobenius number `F` and pseudo-gap polynomial `P`, `aevalMultiset` of any
homogeneous symmetric polynomial `Q` of gap degree `g ∈ S.numericalGaps` at `criticalPoints P`
vanishes. -/
theorem aevalMultiset_eq_zero_of_isHomogeneous_of_isPseudoSymmetric [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {g : ℕ} (hg : g ∈ S.numericalGaps)
    {Q : MvPolynomial (Fin (F - 1)) K} (hQsymm : Q.IsSymmetric) (hQhom : Q.IsHomogeneous g) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin (F - 1)) K (criticalPoints P)
      ⟨Q, hQsymm⟩ = 0 :=
  aevalMultiset_eq_zero_of_isHomogeneous hF (Or.inr ⟨hPS, hP⟩) hg hQsymm hQhom

/-- Over a characteristic-zero field, every elementary symmetric polynomial `e_g` in `F - 1`
variables of gap degree `g ∈ S.numericalGaps` vanishes at any critical point tuple `r`. -/
theorem aeval_esymm_eq_zero {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    MvPolynomial.aeval r (MvPolynomial.esymm (Fin (F - 1)) K g) = 0 :=
  aeval_eq_zero_of_isHomogeneous hF hSP hr hg
    (MvPolynomial.esymm_isSymmetric (Fin (F - 1)) K g) (MvPolynomial.isHomogeneous_esymm g)

/-- Over a characteristic-zero field, for a symmetric numerical semigroup `S` with Frobenius number
`F` and gap polynomial `P`, `MvPolynomial.esymm (Fin (F - 1)) K g` vanishes at `r` for every gap
`g ∈ S.numericalGaps`. -/
theorem aeval_esymm_eq_zero_of_isSymmetricNumerical (hSym : S.IsSymmetricNumerical) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    MvPolynomial.aeval r (MvPolynomial.esymm (Fin (F - 1)) K g) = 0 :=
  aeval_esymm_eq_zero hF (Or.inl ⟨hSym, hP⟩) hr hg

/-- Over a characteristic-zero field, for a pseudo-symmetric numerical semigroup `S` with Frobenius
number `F` and pseudo-gap polynomial `P`, `MvPolynomial.esymm (Fin (F - 1)) K g` vanishes at `r`
for every gap `g ∈ S.numericalGaps`. -/
theorem aeval_esymm_eq_zero_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    MvPolynomial.aeval r (MvPolynomial.esymm (Fin (F - 1)) K g) = 0 :=
  aeval_esymm_eq_zero hF (Or.inr ⟨hPS, hP⟩) hr hg

/-- Over an algebraically closed field of characteristic zero, `(criticalPoints P).esymm g = 0`
for every gap `g ∈ S.numericalGaps`, for symmetric gap or pseudo-symmetric pseudo-gap polynomials.
-/
theorem esymm_criticalPoints_eq_zero [IsAlgClosed K] {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {g : ℕ} (hg : g ∈ S.numericalGaps) :
    (criticalPoints P).esymm g = 0 := by
  have hP := isGapPolynomial_of_disj hSP
  obtain ⟨F, hF, -⟩ := hP.exists_frobenius
  obtain ⟨r, hr⟩ := hP.exists_isCriticalPointTuple hF
  rw [hr.esymm_criticalPoints_eq_aeval g]; exact aeval_esymm_eq_zero hF hSP hr hg

/-- Over an algebraically closed field of characteristic zero, for a symmetric numerical semigroup
`S` and gap polynomial `P`, `(criticalPoints P).esymm g = 0` for every gap `g ∈ S.numericalGaps`.
-/
theorem esymm_criticalPoints_eq_zero_of_isSymmetricNumerical [IsAlgClosed K]
    (hSym : S.IsSymmetricNumerical) {P : Polynomial K} (hP : IsGapPolynomial S P) {g : ℕ}
    (hg : g ∈ S.numericalGaps) : (criticalPoints P).esymm g = 0 :=
  esymm_criticalPoints_eq_zero (Or.inl ⟨hSym, hP⟩) hg

/-- Over an algebraically closed field of characteristic zero, for a pseudo-symmetric numerical
semigroup `S` and pseudo-gap polynomial `P`, `(criticalPoints P).esymm g = 0` for every gap
`g ∈ S.numericalGaps`. -/
theorem esymm_criticalPoints_eq_zero_of_isPseudoSymmetric [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {g : ℕ}
    (hg : g ∈ S.numericalGaps) : (criticalPoints P).esymm g = 0 :=
  esymm_criticalPoints_eq_zero (Or.inr ⟨hPS, hP⟩) hg

/-- Over a characteristic-zero field, the sum of the critical values `∑ i, P.eval (r i)` vanishes
for any critical point tuple `r`, under either a symmetric semigroup with gap polynomial or a
pseudo-symmetric semigroup with pseudo-gap polynomial. -/
theorem sum_eval_eq_zero {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) {r : Fin (F - 1) → K}
    (hr : IsCriticalPointTuple P r) : ∑ i : Fin (F - 1), P.eval (r i) = 0 := by
  have hP := isGapPolynomial_of_disj hSP
  simp_rw [hP.eval_eq_sum_numericalGaps]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  rw [← Finset.mul_sum, sum_pow_eq_zero hF hSP hr ((Set.Finite.mem_toFinset _).mp hg),
    mul_zero]

/-- Over a characteristic-zero field, for a symmetric numerical semigroup `S` with Frobenius number
`F` and gap polynomial `P`, the sum of the critical values `∑ i, P.eval (r i)` vanishes. -/
theorem sum_eval_eq_zero_of_isSymmetricNumerical (hSym : S.IsSymmetricNumerical) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    ∑ i : Fin (F - 1), P.eval (r i) = 0 :=
  sum_eval_eq_zero hF (Or.inl ⟨hSym, hP⟩) hr

/-- Over a characteristic-zero field, for a pseudo-symmetric numerical semigroup `S` with Frobenius
number `F` and pseudo-gap polynomial `P`, the sum of the critical values `∑ i, P.eval (r i)`
vanishes. -/
theorem sum_eval_eq_zero_of_isPseudoSymmetric (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P)
    {r : Fin (F - 1) → K} (hr : IsCriticalPointTuple P r) :
    ∑ i : Fin (F - 1), P.eval (r i) = 0 :=
  sum_eval_eq_zero hF (Or.inr ⟨hPS, hP⟩) hr

/-- Over an algebraically closed field of characteristic zero, the sum of the critical values
`((criticalPoints P).map P.eval).sum` vanishes for symmetric gap or pseudo-symmetric pseudo-gap
polynomials. -/
theorem sum_map_eval_criticalPoints_eq_zero [IsAlgClosed K] {P : Polynomial K}
    (hSP : (S.IsSymmetricNumerical ∧ IsGapPolynomial S P) ∨
      (IsPseudoSymmetric S ∧ IsPseudoGapPolynomial S P)) :
    ((criticalPoints P).map P.eval).sum = 0 := by
  have hP := isGapPolynomial_of_disj hSP
  obtain ⟨F, hF, -⟩ := hP.exists_frobenius
  obtain ⟨r, hr⟩ := hP.exists_isCriticalPointTuple hF
  rw [← hr.sum_eval_eq]; exact sum_eval_eq_zero hF hSP hr

/-- Over an algebraically closed field of characteristic zero, for a symmetric numerical semigroup
`S` and gap polynomial `P`, `((criticalPoints P).map P.eval).sum = 0`. -/
theorem sum_map_eval_criticalPoints_eq_zero_of_isSymmetricNumerical [IsAlgClosed K]
    (hSym : S.IsSymmetricNumerical) {P : Polynomial K} (hP : IsGapPolynomial S P) :
    ((criticalPoints P).map P.eval).sum = 0 :=
  sum_map_eval_criticalPoints_eq_zero (Or.inl ⟨hSym, hP⟩)

/-- Over an algebraically closed field of characteristic zero, for a pseudo-symmetric numerical
semigroup `S` and pseudo-gap polynomial `P`, `((criticalPoints P).map P.eval).sum = 0`. -/
theorem sum_map_eval_criticalPoints_eq_zero_of_isPseudoSymmetric [IsAlgClosed K]
    (hPS : IsPseudoSymmetric S) {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) :
    ((criticalPoints P).map P.eval).sum = 0 :=
  sum_map_eval_criticalPoints_eq_zero (Or.inr ⟨hPS, hP⟩)

end Corollaries

/-! ### Concrete Intended-Domain Corollary Instantiations -/

/-- Power-sum products with a gap factor vanish at `exampleGapPolynomial` (`⟨4, 5⟩`). -/
theorem exampleGapPolynomial_prod_criticalPowerSum_eq_zero {l : ℕ} {lam : Fin l → ℕ}
    (hlam : ∃ j : Fin l, lam j ∈ exampleSymmetricSemigroup.numericalGaps) :
    ∏ j : Fin l, criticalPowerSum exampleGapPolynomial (lam j) = 0 :=
  prod_criticalPowerSum_eq_zero_of_isSymmetricNumerical
    isSymmetricNumerical_exampleSymmetricSemigroup isGapPolynomial_exampleGapPolynomial hlam

/-- Partition power-sum products with a gap part vanish at `exampleGapPolynomial` (`⟨4, 5⟩`). -/
theorem exampleGapPolynomial_aeval_psumPart_eq_zero {r : Fin 10 → ℂ}
    (hr : IsCriticalPointTuple exampleGapPolynomial r) {d : ℕ} {μ : d.Partition}
    (hμ : ∃ k ∈ μ.parts, k ∈ exampleSymmetricSemigroup.numericalGaps) :
    MvPolynomial.aeval r (MvPolynomial.psumPart (Fin 10) ℂ μ) = 0 :=
  aeval_psumPart_eq_zero_of_isSymmetricNumerical isSymmetricNumerical_exampleSymmetricSemigroup
    numericalFrobenius_exampleSymmetricSemigroup isGapPolynomial_exampleGapPolynomial hr hμ

/-- Homogeneous symmetric polynomials of gap degree vanish at `exampleGapPolynomial` (`⟨4, 5⟩`). -/
theorem exampleGapPolynomial_aeval_eq_zero_of_isHomogeneous {r : Fin 10 → ℂ}
    (hr : IsCriticalPointTuple exampleGapPolynomial r) {g : ℕ}
    (hg : g ∈ exampleSymmetricSemigroup.numericalGaps) {Q : MvPolynomial (Fin 10) ℂ}
    (hQsymm : Q.IsSymmetric) (hQhom : Q.IsHomogeneous g) : MvPolynomial.aeval r Q = 0 :=
  aeval_eq_zero_of_isHomogeneous_of_isSymmetricNumerical
    isSymmetricNumerical_exampleSymmetricSemigroup numericalFrobenius_exampleSymmetricSemigroup
    isGapPolynomial_exampleGapPolynomial hr hg hQsymm hQhom

/-- Elementary symmetric functions of critical points of `exampleGapPolynomial` vanish at gaps. -/
theorem exampleGapPolynomial_esymm_criticalPoints_eq_zero {g : ℕ}
    (hg : g ∈ exampleSymmetricSemigroup.numericalGaps) :
    (criticalPoints exampleGapPolynomial).esymm g = 0 :=
  esymm_criticalPoints_eq_zero_of_isSymmetricNumerical
    isSymmetricNumerical_exampleSymmetricSemigroup isGapPolynomial_exampleGapPolynomial hg

/-- The sum of the critical values of `z^11 + z^7 + z^3 + z` vanishes. -/
theorem exampleGapPolynomial_sum_map_eval_criticalPoints_eq_zero :
    ((criticalPoints exampleGapPolynomial).map exampleGapPolynomial.eval).sum = 0 :=
  sum_map_eval_criticalPoints_eq_zero_of_isSymmetricNumerical
    isSymmetricNumerical_exampleSymmetricSemigroup isGapPolynomial_exampleGapPolynomial

/-- Tuple critical-value sum for `z^11 + z^7 + z^3 + z` vanishes. -/
theorem exampleGapPolynomial_sum_eval_eq_zero {r : Fin 10 → ℂ}
    (hr : IsCriticalPointTuple exampleGapPolynomial r) :
    ∑ i : Fin 10, exampleGapPolynomial.eval (r i) = 0 :=
  sum_eval_eq_zero_of_isSymmetricNumerical isSymmetricNumerical_exampleSymmetricSemigroup
    numericalFrobenius_exampleSymmetricSemigroup isGapPolynomial_exampleGapPolynomial hr

/-- Power-sum products with a gap factor vanish at `examplePseudoGapPolynomial` (`⟨4, 5, 7⟩`). -/
theorem examplePseudoGapPolynomial_prod_criticalPowerSum_eq_zero {l : ℕ} {lam : Fin l → ℕ}
    (hlam : ∃ j : Fin l, lam j ∈ examplePseudoSymmetricSemigroup.numericalGaps) :
    ∏ j : Fin l, criticalPowerSum examplePseudoGapPolynomial (lam j) = 0 :=
  prod_criticalPowerSum_eq_zero_of_isPseudoSymmetric
    isPseudoSymmetric_examplePseudoSymmetricSemigroup
    isPseudoGapPolynomial_examplePseudoGapPolynomial hlam

/-- Partition power-sum products with a gap part vanish at `examplePseudoGapPolynomial`
(`⟨4, 5, 7⟩`). -/
theorem examplePseudoGapPolynomial_aeval_psumPart_eq_zero {r : Fin 5 → ℂ}
    (hr : IsCriticalPointTuple examplePseudoGapPolynomial r) {d : ℕ} {μ : d.Partition}
    (hμ : ∃ k ∈ μ.parts, k ∈ examplePseudoSymmetricSemigroup.numericalGaps) :
    MvPolynomial.aeval r (MvPolynomial.psumPart (Fin 5) ℂ μ) = 0 :=
  aeval_psumPart_eq_zero_of_isPseudoSymmetric isPseudoSymmetric_examplePseudoSymmetricSemigroup
    numericalFrobenius_examplePseudoSymmetricSemigroup
    isPseudoGapPolynomial_examplePseudoGapPolynomial hr hμ

/-- Homogeneous symmetric polynomials of gap degree vanish at `examplePseudoGapPolynomial`
(`⟨4, 5, 7⟩`). -/
theorem examplePseudoGapPolynomial_aeval_eq_zero_of_isHomogeneous {r : Fin 5 → ℂ}
    (hr : IsCriticalPointTuple examplePseudoGapPolynomial r) {g : ℕ}
    (hg : g ∈ examplePseudoSymmetricSemigroup.numericalGaps) {Q : MvPolynomial (Fin 5) ℂ}
    (hQsymm : Q.IsSymmetric) (hQhom : Q.IsHomogeneous g) : MvPolynomial.aeval r Q = 0 :=
  aeval_eq_zero_of_isHomogeneous_of_isPseudoSymmetric
    isPseudoSymmetric_examplePseudoSymmetricSemigroup
    numericalFrobenius_examplePseudoSymmetricSemigroup
    isPseudoGapPolynomial_examplePseudoGapPolynomial hr hg hQsymm hQhom

/-- Elementary symmetric functions of critical points of `examplePseudoGapPolynomial` vanish at
gaps. -/
theorem examplePseudoGapPolynomial_esymm_criticalPoints_eq_zero {g : ℕ}
    (hg : g ∈ examplePseudoSymmetricSemigroup.numericalGaps) :
    (criticalPoints examplePseudoGapPolynomial).esymm g = 0 :=
  esymm_criticalPoints_eq_zero_of_isPseudoSymmetric
    isPseudoSymmetric_examplePseudoSymmetricSemigroup
    isPseudoGapPolynomial_examplePseudoGapPolynomial hg

/-- The sum of the critical values of `z^6 + z^2 + z` vanishes. -/
theorem examplePseudoGapPolynomial_sum_map_eval_criticalPoints_eq_zero :
    ((criticalPoints examplePseudoGapPolynomial).map examplePseudoGapPolynomial.eval).sum = 0 :=
  sum_map_eval_criticalPoints_eq_zero_of_isPseudoSymmetric
    isPseudoSymmetric_examplePseudoSymmetricSemigroup
    isPseudoGapPolynomial_examplePseudoGapPolynomial

/-- Tuple critical-value sum for `z^6 + z^2 + z` vanishes. -/
theorem examplePseudoGapPolynomial_sum_eval_eq_zero {r : Fin 5 → ℂ}
    (hr : IsCriticalPointTuple examplePseudoGapPolynomial r) :
    ∑ i : Fin 5, examplePseudoGapPolynomial.eval (r i) = 0 :=
  sum_eval_eq_zero_of_isPseudoSymmetric isPseudoSymmetric_examplePseudoSymmetricSemigroup
    numericalFrobenius_examplePseudoSymmetricSemigroup
    isPseudoGapPolynomial_examplePseudoGapPolynomial hr

end Papers.arxiv_2609_03049
