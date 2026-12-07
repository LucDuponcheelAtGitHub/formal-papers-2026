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

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup

/-!
# Symmetric and Pseudo-Symmetric Semigroups and Gap Polynomials

This module formalizes the foundational semigroup definitions, characterizations, parity and shift
properties, and gap and pseudo-gap polynomial APIs for Pavel Grinfeld, *"Power sums of critical
points of gap polynomials for symmetric and pseudo-symmetric numerical semigroups"*
(`arXiv:2609.03049v2`, `arXiv:2609.03049`), building on
`TauCeti.NumberTheory.NumericalSemigroup.Basic` and
`PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_03049.isGreatest_numericalGaps_iff`,
  `Papers.arxiv_2609_03049.frobenius_mem_numericalGaps`,
  `Papers.arxiv_2609_03049.le_of_mem_numericalGaps`,
  `Papers.arxiv_2609_03049.pos_of_numericalFrobenius_eq_natCast`,
  `Papers.arxiv_2609_03049.numericalConductor_eq_add_one`: largest-gap, positivity, and conductor
  API for a natural Frobenius number `F`.
- `Papers.arxiv_2609_03049.isSymmetricNumerical_iff_sub_mem`,
  `Papers.arxiv_2609_03049.isSymmetricNumerical_iff_mem_iff_notMem`,
  `Papers.arxiv_2609_03049.half_frobenius_mem_numericalGaps`,
  `Papers.arxiv_2609_03049.not_isSymmetricNumerical_of_even_frobenius`,
  `Papers.arxiv_2609_03049.odd_of_isSymmetricNumerical`: gap-reflection characterizations of
  symmetric numerical semigroups and oddness of `F`.
- `Papers.arxiv_2609_03049.IsPseudoSymmetric`,
  `Papers.arxiv_2609_03049.half_frobenius_add_mem_of_isPseudoSymmetric`,
  `Papers.arxiv_2609_03049.zero_mem_and_half_frobenius_add_zero_notMem`: pseudo-symmetric
  numerical semigroups, the repaired `F / 2 + i ∈ S` shift (`i ≠ 0`), and its `i = 0` sharpness.
- `Papers.arxiv_2609_03049.IsGapPolynomial`, `Papers.arxiv_2609_03049.IsPseudoGapPolynomial`:
  gap and pseudo-gap polynomials with degree, leading-coefficient, gap-sum, and formal derivative
  APIs.

## Source correspondence

Source file: `PowerSumsOfCriticalPoints.tex` (`arXiv:2609.03049v2`,
`arXiv:2609.03049`).

- Abstract & Section 1 (lines 21–85): numerical semigroups, gaps, Frobenius number as largest gap
  (`isGreatest_numericalGaps_iff`), symmetric numerical semigroups
  (`isSymmetricNumerical_iff_sub_mem`, `isSymmetricNumerical_iff_mem_iff_notMem`), obstruction to
  symmetry for even `F` (`half_frobenius_mem_numericalGaps`,
  `not_isSymmetricNumerical_of_even_frobenius`), pseudo-symmetric numerical semigroups
  (`IsPseudoSymmetric`), and gap and pseudo-gap polynomials (`IsGapPolynomial`,
  `IsPseudoGapPolynomial`).
- Section 3 (lines 107–110, 150–157): formal derivative expansion
  (`IsGapPolynomial.derivative_eq_sum_range`) and the pseudo-symmetric shift lemma
  (`half_frobenius_add_mem_of_isPseudoSymmetric`).

## Formalization Notes

- Section 3, unnumbered Lemma (`PowerSumsOfCriticalPoints.tex`, line 154 of `arXiv:2609.03049v2`):
  the statement *"For a pseudo-symmetric semigroup `S`, if `i ∈ S` then `F / 2 + i ∈ S`"* omits
  the hypothesis `i ≠ 0`. Because `0 ∈ S` for every numerical semigroup while `F / 2` is a gap
  whenever `F` is even, taking `i = 0` gives `F / 2 + 0 = F / 2 ∉ S` (established for every
  pseudo-symmetric semigroup in `zero_mem_and_half_frobenius_add_zero_notMem` and instantiated on
  `S = ⟨4, 5, 7⟩` with `F = 6` in
  `not_forall_half_frobenius_add_mem_examplePseudoSymmetricSemigroup` in `GapPowerSums.lean`).
  The proof on line 156 applies pseudo-symmetry to a putative gap `F / 2 + i`, which requires
  `F / 2 + i ≠ F / 2`, i.e. `i ≠ 0` (`half_frobenius_add_mem_of_isPseudoSymmetric`). On lines
  161–167, the lemma is invoked only for `1 ≤ i ≤ F / 2 - 1`, so the main theorem is unaffected.
-/

public section

open Polynomial

namespace Papers.arxiv_2609_03049

/-! ### Frobenius Number and Largest-Gap API -/

/-- Any additive submonoid `S` of `ℕ` with natural Frobenius number `F` is a numerical semigroup. -/
theorem isNumericalSemigroup_of_numericalFrobenius_eq_natCast {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : S.IsNumericalSemigroup := by
  have h := (S.numericalFrobenius_eq_natCast_iff F).mp hF
  exact S.isNumericalSemigroup_iff_exists_bound.mpr ⟨F + 1, fun n hn ↦ h.2 n (by omega)⟩

/-- For a numerical semigroup `S`, `F` is the greatest element of `S.numericalGaps` if and only if
`S.numericalFrobenius = (F : ℤ)`. -/
theorem isGreatest_numericalGaps_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {F : ℕ} :
    IsGreatest S.numericalGaps F ↔ S.numericalFrobenius = (F : ℤ) := by
  rw [IsGreatest, upperBounds]
  simp only [AddSubmonoid.mem_numericalGaps, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hFnot, hmax⟩
    refine (S.numericalFrobenius_eq_natCast_iff F).mpr ⟨hFnot, fun k hk ↦ ?_⟩
    by_contra hkS; exact absurd (hmax hkS) (by omega)
  · intro hF
    have hne : S ≠ ⊤ := fun htop ↦ by
      rw [(S.numericalFrobenius_eq_neg_one_iff hS).mpr htop] at hF; omega
    have hnot : F ∉ S := by
      have hto : S.numericalFrobenius.toNat = F := by rw [hF]; rfl
      exact hto ▸ S.numericalFrobenius_toNat_notMem hS hne
    refine ⟨hnot, fun g hg ↦ ?_⟩
    by_contra hgt
    exact hg (S.mem_of_numericalFrobenius_lt hS (by omega))

/-- When `S.numericalFrobenius = (F : ℤ)`, `F` belongs to `S.numericalGaps`. -/
theorem frobenius_mem_numericalGaps {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : F ∈ S.numericalGaps :=
  ((isGreatest_numericalGaps_iff
    (isNumericalSemigroup_of_numericalFrobenius_eq_natCast hF)).mpr hF).1

/-- Every gap `g ∈ S.numericalGaps` satisfies `g ≤ F` when `S.numericalFrobenius = (F : ℤ)`. -/
theorem le_of_mem_numericalGaps {S : AddSubmonoid ℕ} {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {g : ℕ} (hg : g ∈ S.numericalGaps) : g ≤ F :=
  ((isGreatest_numericalGaps_iff
    (isNumericalSemigroup_of_numericalFrobenius_eq_natCast hF)).mpr hF).2 hg

/-- Every integer strictly larger than `F` belongs to `S` when `S.numericalFrobenius = (F : ℤ)`. -/
theorem mem_of_gt_frobenius {S : AddSubmonoid ℕ} {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {n : ℕ} (hn : F < n) : n ∈ S := ((S.numericalFrobenius_eq_natCast_iff F).mp hF).2 n hn

/-- Every gap of an additive submonoid `S` of `ℕ` is at least `1` because `0 ∈ S`. -/
theorem pos_of_mem_numericalGaps {S : AddSubmonoid ℕ} {g : ℕ} (hg : g ∈ S.numericalGaps) :
    1 ≤ g := by
  rcases eq_or_ne g 0 with rfl | hg0
  · exact (S.mem_numericalGaps.mp hg S.zero_mem).elim
  · omega

/-- A natural Frobenius number `F` of a numerical semigroup `S` satisfies `1 ≤ F`. -/
theorem pos_of_numericalFrobenius_eq_natCast {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) : 1 ≤ F :=
  pos_of_mem_numericalGaps (((isGreatest_numericalGaps_iff hS).mpr hF).1)

/-- Any additive submonoid `S` of `ℕ` with a natural Frobenius number `F` is proper (`S ≠ ⊤`). -/
theorem ne_top_of_numericalFrobenius_eq_natCast {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : S ≠ ⊤ := by
  rintro rfl; rw [AddSubmonoid.numericalFrobenius_top] at hF; omega

/-- For any proper additive submonoid `S ≠ ⊤` of `ℕ`, `1` is a gap of `S`. -/
theorem one_mem_numericalGaps_of_ne_top {S : AddSubmonoid ℕ} (hne : S ≠ ⊤) :
    1 ∈ S.numericalGaps := by
  rw [AddSubmonoid.mem_numericalGaps]
  exact fun h1 ↦ hne (top_unique fun n _ ↦ by simpa using S.nsmul_mem h1 n)

/-- When `S.numericalFrobenius = (F : ℤ)`, `1` is a gap of `S`. -/
theorem one_mem_numericalGaps_of_numericalFrobenius_eq_natCast {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : 1 ∈ S.numericalGaps :=
  one_mem_numericalGaps_of_ne_top (ne_top_of_numericalFrobenius_eq_natCast hF)

/-- When `S.numericalFrobenius = (F : ℤ)`, the conductor of `S` equals `F + 1`. -/
theorem numericalConductor_eq_add_one {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : S.numericalConductor = F + 1 := by
  have h := S.numericalFrobenius_add_one; omega

/-! ### Symmetric Numerical Semigroups and Parity of the Frobenius Number -/

/-- A numerical semigroup `S` with Frobenius number `F` is symmetric iff for every `i ≤ F`,
`i ∈ S ↔ F - i ∉ S`. -/
theorem isSymmetricNumerical_iff_mem_iff_notMem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    S.IsSymmetricNumerical ↔ ∀ i ≤ F, (i ∈ S ↔ F - i ∉ S) := by
  rw [S.isSymmetricNumerical_iff_forall_mem_iff_notMem hS, numericalConductor_eq_add_one hF]
  exact ⟨fun h i hi ↦ by simpa using h i (Nat.lt_succ_of_le hi),
    fun h i hi ↦ by simpa using h i (Nat.le_of_lt_succ hi)⟩

/-- A numerical semigroup `S` with Frobenius number `F` is symmetric iff `F - i ∈ S` for every gap
`i ∈ S.numericalGaps`. -/
theorem isSymmetricNumerical_iff_sub_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    S.IsSymmetricNumerical ↔ ∀ i ∈ S.numericalGaps, F - i ∈ S := by
  rw [isSymmetricNumerical_iff_mem_iff_notMem hS hF]
  refine ⟨fun h i hi ↦ ?_, fun h i hle ↦ ⟨fun hi hFi ↦ ?_, fun hFi ↦ ?_⟩⟩
  · by_contra hnot
    exact S.mem_numericalGaps.mp hi ((h i (le_of_mem_numericalGaps hF hi)).mpr hnot)
  · have hsum : i + (F - i) = F := Nat.add_sub_of_le hle
    exact S.mem_numericalGaps.mp (frobenius_mem_numericalGaps hF) (hsum ▸ S.add_mem hi hFi)
  · by_contra hi; exact hFi (h i (S.mem_numericalGaps.mpr hi))

/-- In a symmetric numerical semigroup `S` with Frobenius number `F`, `F - i ∈ S` for all gaps. -/
theorem sub_mem_of_isSymmetricNumerical {S : AddSubmonoid ℕ} (hSym : S.IsSymmetricNumerical)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {i : ℕ} (hi : i ∈ S.numericalGaps) :
    F - i ∈ S :=
  (isSymmetricNumerical_iff_sub_mem (S.isSymmetricNumerical_iff.mp hSym).1 hF).mp hSym i hi

/-- When `S` has an even Frobenius number `F`, `F / 2` is necessarily a gap of `S`. -/
theorem half_frobenius_mem_numericalGaps {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) (hEven : Even F) : F / 2 ∈ S.numericalGaps := by
  rw [AddSubmonoid.mem_numericalGaps]; intro hmem
  have hsum : F / 2 + F / 2 = F := by obtain ⟨k, rfl⟩ := hEven; omega
  exact S.mem_numericalGaps.mp (frobenius_mem_numericalGaps hF) (hsum ▸ S.add_mem hmem hmem)

/-- A numerical semigroup with an even natural Frobenius number cannot be symmetric. -/
theorem not_isSymmetricNumerical_of_even_frobenius {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) (hEven : Even F) : ¬ S.IsSymmetricNumerical := by
  intro hSym
  have hgap : F / 2 ∈ S.numericalGaps := half_frobenius_mem_numericalGaps hF hEven
  have hmem : F - F / 2 ∈ S := sub_mem_of_isSymmetricNumerical hSym hF hgap
  have hsub : F - F / 2 = F / 2 := by obtain ⟨k, rfl⟩ := hEven; omega
  exact S.mem_numericalGaps.mp hgap (hsub ▸ hmem)

/-- The Frobenius number `F` of any proper symmetric numerical semigroup is odd. -/
theorem odd_of_isSymmetricNumerical {S : AddSubmonoid ℕ} (hSym : S.IsSymmetricNumerical) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : Odd F :=
  Nat.not_even_iff_odd.mp fun hEven ↦ not_isSymmetricNumerical_of_even_frobenius hF hEven hSym

/-! ### Pseudo-Symmetric Numerical Semigroups -/

/-- A numerical semigroup `S` is *pseudo-symmetric* if it has an even natural Frobenius number `F`
and every gap `i ≠ F / 2` satisfies `F - i ∈ S`. -/
@[nolint defsWithUnderscore]
def IsPseudoSymmetric (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧ Even F ∧
    ∀ i ∈ S.numericalGaps, i ≠ F / 2 → F - i ∈ S

/-- Definitional unfolding of `IsPseudoSymmetric`. -/
theorem isPseudoSymmetric_def (S : AddSubmonoid ℕ) : IsPseudoSymmetric S ↔
    S.IsNumericalSemigroup ∧ ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧ Even F ∧
      ∀ i ∈ S.numericalGaps, i ≠ F / 2 → F - i ∈ S := by rfl

@[simp, grind =]
theorem isPseudoSymmetric_iff (S : AddSubmonoid ℕ) : IsPseudoSymmetric S ↔
    S.IsNumericalSemigroup ∧ ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧ Even F ∧
      ∀ i ∈ S.numericalGaps, i ≠ F / 2 → F - i ∈ S := by rfl

/-- Characterization of `IsPseudoSymmetric` when `S.numericalFrobenius = (F : ℤ)` is given. -/
theorem isPseudoSymmetric_iff_of_numericalFrobenius {S : AddSubmonoid ℕ} {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) :
    IsPseudoSymmetric S ↔ Even F ∧ ∀ i ∈ S.numericalGaps, i ≠ F / 2 → F - i ∈ S := by
  rw [isPseudoSymmetric_def]
  refine ⟨fun ⟨_, F', hF', hEven, hsub⟩ ↦ ?_, fun ⟨hEven, hsub⟩ ↦
    ⟨isNumericalSemigroup_of_numericalFrobenius_eq_natCast hF, F, hF, hEven, hsub⟩⟩
  obtain rfl : F' = F := Nat.cast_inj.mp (hF'.symm.trans hF); exact ⟨hEven, hsub⟩

/-- Every pseudo-symmetric semigroup is a numerical semigroup. -/
theorem IsPseudoSymmetric.isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hPS : IsPseudoSymmetric S) : S.IsNumericalSemigroup := by exact hPS.1

/-- Existence of the even natural Frobenius number of a pseudo-symmetric numerical semigroup. -/
theorem IsPseudoSymmetric.exists_frobenius {S : AddSubmonoid ℕ} (hPS : IsPseudoSymmetric S) :
    ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧ Even F ∧
      ∀ i ∈ S.numericalGaps, i ≠ F / 2 → F - i ∈ S := by exact hPS.2

/-- The Frobenius number `F` of a pseudo-symmetric numerical semigroup is even. -/
theorem IsPseudoSymmetric.even_frobenius {S : AddSubmonoid ℕ} (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : Even F :=
  ((isPseudoSymmetric_iff_of_numericalFrobenius hF).mp hPS).1

/-- The Frobenius number `F` of a pseudo-symmetric numerical semigroup satisfies `2 ≤ F`. -/
theorem IsPseudoSymmetric.two_le_frobenius {S : AddSubmonoid ℕ} (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : 2 ≤ F := by
  have hpos : 1 ≤ F := pos_of_numericalFrobenius_eq_natCast hPS.isNumericalSemigroup hF
  obtain ⟨k, rfl⟩ := hPS.even_frobenius hF; omega

/-- In a pseudo-symmetric semigroup `S` with Frobenius number `F`, every gap `i ≠ F / 2` satisfies
`F - i ∈ S`. -/
theorem IsPseudoSymmetric.sub_mem {S : AddSubmonoid ℕ} (hPS : IsPseudoSymmetric S) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {i : ℕ} (hi : i ∈ S.numericalGaps) (hne : i ≠ F / 2) :
    F - i ∈ S := ((isPseudoSymmetric_iff_of_numericalFrobenius hF).mp hPS).2 i hi hne

/-- No pseudo-symmetric numerical semigroup is symmetric. -/
theorem IsPseudoSymmetric.not_isSymmetricNumerical {S : AddSubmonoid ℕ}
    (hPS : IsPseudoSymmetric S) : ¬ S.IsSymmetricNumerical := by
  obtain ⟨F, hF, hEven, -⟩ := hPS.exists_frobenius
  exact not_isSymmetricNumerical_of_even_frobenius hF hEven

/-- Duality away from `F / 2` in a pseudo-symmetric semigroup: for `i ≤ F` with `i ≠ F / 2`,
`i ∈ S ↔ F - i ∉ S`. -/
theorem IsPseudoSymmetric.mem_iff_notMem_of_ne_half {S : AddSubmonoid ℕ} (hPS : IsPseudoSymmetric S)
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) {i : ℕ} (hle : i ≤ F) (hne : i ≠ F / 2) :
    i ∈ S ↔ F - i ∉ S := by
  refine ⟨fun hi hFi ↦ ?_, fun hFi ↦ ?_⟩
  · have hsum : i + (F - i) = F := Nat.add_sub_of_le hle
    exact S.mem_numericalGaps.mp (frobenius_mem_numericalGaps hF) (hsum ▸ S.add_mem hi hFi)
  · by_contra hi; exact hFi (hPS.sub_mem hF (S.mem_numericalGaps.mpr hi) hne)

/-- For a pseudo-symmetric numerical semigroup `S` with Frobenius number `F`, every nonzero element
`i ∈ S` satisfies `F / 2 + i ∈ S`. -/
theorem half_frobenius_add_mem_of_isPseudoSymmetric {S : AddSubmonoid ℕ}
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {i : ℕ} (hi : i ∈ S) (hi0 : i ≠ 0) : F / 2 + i ∈ S := by
  have hEven : Even F := hPS.even_frobenius hF
  by_cases hgt : F / 2 < i
  · exact mem_of_gt_frobenius hF (by obtain ⟨k, rfl⟩ := hEven; omega)
  · by_contra hnot
    have hsub : F - (F / 2 + i) ∈ S := hPS.sub_mem hF (S.mem_numericalGaps.mpr hnot) (by omega)
    have hsum : i + (F - (F / 2 + i)) = F / 2 := by obtain ⟨k, rfl⟩ := hEven; omega
    exact S.mem_numericalGaps.mp (half_frobenius_mem_numericalGaps hF hEven)
      (hsum ▸ S.add_mem hi hsub)

/-- For every pseudo-symmetric numerical semigroup `S` with Frobenius number `F`, `0 ∈ S` whereas
`F / 2 + 0 ∉ S`, showing that `i ≠ 0` in `half_frobenius_add_mem_of_isPseudoSymmetric` is sharp. -/
theorem zero_mem_and_half_frobenius_add_zero_notMem {S : AddSubmonoid ℕ}
    (hPS : IsPseudoSymmetric S) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    0 ∈ S ∧ F / 2 + 0 ∉ S :=
  ⟨S.zero_mem, by
    simpa using S.mem_numericalGaps.mp
      (half_frobenius_mem_numericalGaps hF (hPS.even_frobenius hF))⟩

/-! ### Gap Polynomials and Pseudo-Gap Polynomials -/

/-- A polynomial `P` over a semiring `K` is a *gap polynomial* of a numerical semigroup `S` with
natural Frobenius number `F` if every nonzero term of `P` is supported on `S.numericalGaps` and
`P.coeff F ≠ 0`. -/
@[nolint defsWithUnderscore]
def IsGapPolynomial {K : Type*} [Semiring K] (S : AddSubmonoid ℕ) (P : Polynomial K) : Prop :=
  S.IsNumericalSemigroup ∧ ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧
    (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps) ∧ P.coeff F ≠ 0

/-- Definitional unfolding of `IsGapPolynomial`. -/
theorem isGapPolynomial_def {K : Type*} [Semiring K] (S : AddSubmonoid ℕ) (P : Polynomial K) :
    IsGapPolynomial S P ↔ S.IsNumericalSemigroup ∧ ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧
      (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps) ∧ P.coeff F ≠ 0 := by rfl

@[simp, grind =]
theorem isGapPolynomial_iff {K : Type*} [Semiring K] (S : AddSubmonoid ℕ) (P : Polynomial K) :
    IsGapPolynomial S P ↔ S.IsNumericalSemigroup ∧ ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧
      (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps) ∧ P.coeff F ≠ 0 := by rfl

/-- Characterization of `IsGapPolynomial` when `S.numericalFrobenius = (F : ℤ)` is given. -/
theorem isGapPolynomial_iff_of_numericalFrobenius {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) (P : Polynomial K) :
    IsGapPolynomial S P ↔ (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps) ∧ P.coeff F ≠ 0 := by
  rw [isGapPolynomial_def]
  refine ⟨fun ⟨_, F', hF', hsupp, hcF⟩ ↦ ?_, fun ⟨hsupp, hcF⟩ ↦
    ⟨isNumericalSemigroup_of_numericalFrobenius_eq_natCast hF, F, hF, hsupp, hcF⟩⟩
  obtain rfl : F' = F := Nat.cast_inj.mp (hF'.symm.trans hF); exact ⟨hsupp, hcF⟩

/-- If `P` is a gap polynomial of `S`, then `S` is a numerical semigroup. -/
theorem IsGapPolynomial.isNumericalSemigroup {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) : S.IsNumericalSemigroup := by exact hP.1

/-- Existence of the natural Frobenius number `F` associated to a gap polynomial `P` of `S`. -/
theorem IsGapPolynomial.exists_frobenius {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) :
    ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧
      (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps) ∧ P.coeff F ≠ 0 := by exact hP.2

/-- Every exponent with nonzero coefficient in a gap polynomial belongs to `S.numericalGaps`. -/
theorem IsGapPolynomial.mem_numericalGaps_of_coeff_ne_zero {K : Type*} [Semiring K]
    {S : AddSubmonoid ℕ} {P : Polynomial K} (hP : IsGapPolynomial S P) {n : ℕ}
    (hn : P.coeff n ≠ 0) : n ∈ S.numericalGaps := by
  obtain ⟨_, _, hsupp, -⟩ := hP.exists_frobenius; exact hsupp n hn

/-- Every coefficient of a gap polynomial at an element `n ∈ S` vanishes. -/
theorem IsGapPolynomial.coeff_eq_zero_of_mem {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) {n : ℕ} (hn : n ∈ S) : P.coeff n = 0 := by
  by_contra hne; exact S.mem_numericalGaps.mp (hP.mem_numericalGaps_of_coeff_ne_zero hne) hn

/-- The constant term of any gap polynomial vanishes since `0 ∈ S`. -/
theorem IsGapPolynomial.coeff_zero {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) : P.coeff 0 = 0 :=
  hP.coeff_eq_zero_of_mem S.zero_mem

/-- Every coefficient of a gap polynomial above the Frobenius number `F` vanishes. -/
theorem IsGapPolynomial.coeff_eq_zero_of_gt {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ))
    {n : ℕ} (hn : F < n) : P.coeff n = 0 := hP.coeff_eq_zero_of_mem (mem_of_gt_frobenius hF hn)

/-- The degree-`F` coefficient of a gap polynomial is nonzero. -/
theorem IsGapPolynomial.coeff_frobenius_ne_zero {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    P.coeff F ≠ 0 := ((isGapPolynomial_iff_of_numericalFrobenius hF P).mp hP).2

/-- A gap polynomial is never the zero polynomial. -/
theorem IsGapPolynomial.ne_zero {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) : P ≠ 0 := by
  obtain ⟨F, _, _, hcF⟩ := hP.exists_frobenius; rintro rfl; exact hcF (Polynomial.coeff_zero F)

/-- A gap polynomial of `S` has degree equal to the Frobenius number `F`. -/
theorem IsGapPolynomial.natDegree_eq {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    P.natDegree = F :=
  le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ hP.coeff_eq_zero_of_gt hF hn)
    (Polynomial.le_natDegree_of_ne_zero (hP.coeff_frobenius_ne_zero hF))

/-- The leading coefficient of a gap polynomial `P` equals `P.coeff F`. -/
theorem IsGapPolynomial.leadingCoeff_eq {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    P.leadingCoeff = P.coeff F := by rw [Polynomial.leadingCoeff, hP.natDegree_eq hF]

/-- Expansion of a gap polynomial as a finite sum over `S.numericalGaps`. -/
theorem IsGapPolynomial.eq_sum_numericalGaps {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) :
    P = ∑ g ∈ hP.isNumericalSemigroup.finite_numericalGaps.toFinset,
      Polynomial.C (P.coeff g) * Polynomial.X ^ g := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  refine Finset.sum_subset (fun n hn ↦ ?_) (fun g _ hg ↦ ?_)
  · rw [Set.Finite.mem_toFinset]
    exact hP.mem_numericalGaps_of_coeff_ne_zero (Polynomial.mem_support_iff.mp hn)
  · rw [Polynomial.notMem_support_iff.mp hg, map_zero, zero_mul]

/-- Pointwise evaluation of a gap polynomial as a sum over `S.numericalGaps`. -/
theorem IsGapPolynomial.eval_eq_sum_numericalGaps {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) (z : K) :
    P.eval z = ∑ g ∈ hP.isNumericalSemigroup.finite_numericalGaps.toFinset, P.coeff g * z ^ g := by
  classical
  conv_lhs => rw [hP.eq_sum_numericalGaps]
  induction hP.isNumericalSemigroup.finite_numericalGaps.toFinset using Finset.induction_on with
  | empty => simp
  | insert g s hg ih =>
    rw [Finset.sum_insert hg, Finset.sum_insert hg, Polynomial.eval_add, Polynomial.eval_mul_X_pow,
      Polynomial.eval_C, ih]

/-- When `S` is a symmetric numerical semigroup, any gap polynomial `P` of `S` has odd degree. -/
theorem IsGapPolynomial.odd_of_isSymmetricNumerical {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) (hSym : S.IsSymmetricNumerical) :
    Odd P.natDegree := by
  obtain ⟨F, hF, -⟩ := hP.exists_frobenius
  exact hP.natDegree_eq hF ▸ Papers.arxiv_2609_03049.odd_of_isSymmetricNumerical hSym hF

/-- A polynomial `P` over a semiring `K` is a *pseudo-gap polynomial* of `S` if `S` has an even
natural Frobenius number `F`, every nonzero term of `P` is supported on
`S.numericalGaps \ {F / 2}`, and `P.coeff F ≠ 0`. -/
@[nolint defsWithUnderscore]
def IsPseudoGapPolynomial {K : Type*} [Semiring K] (S : AddSubmonoid ℕ) (P : Polynomial K) : Prop :=
  S.IsNumericalSemigroup ∧ ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧ Even F ∧
    (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps ∧ n ≠ F / 2) ∧ P.coeff F ≠ 0

/-- Definitional unfolding of `IsPseudoGapPolynomial`. -/
theorem isPseudoGapPolynomial_def {K : Type*} [Semiring K] (S : AddSubmonoid ℕ) (P : Polynomial K) :
    IsPseudoGapPolynomial S P ↔ S.IsNumericalSemigroup ∧ ∃ F : ℕ,
      S.numericalFrobenius = (F : ℤ) ∧ Even F ∧
        (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps ∧ n ≠ F / 2) ∧ P.coeff F ≠ 0 := by rfl

@[simp, grind =]
theorem isPseudoGapPolynomial_iff {K : Type*} [Semiring K] (S : AddSubmonoid ℕ) (P : Polynomial K) :
    IsPseudoGapPolynomial S P ↔ S.IsNumericalSemigroup ∧ ∃ F : ℕ,
      S.numericalFrobenius = (F : ℤ) ∧ Even F ∧
        (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps ∧ n ≠ F / 2) ∧ P.coeff F ≠ 0 := by rfl

/-- Characterization of `IsPseudoGapPolynomial` when `S.numericalFrobenius = (F : ℤ)` is given. -/
theorem isPseudoGapPolynomial_iff_of_numericalFrobenius {K : Type*} [Semiring K]
    {S : AddSubmonoid ℕ} {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) (P : Polynomial K) :
    IsPseudoGapPolynomial S P ↔
      Even F ∧ (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps ∧ n ≠ F / 2) ∧ P.coeff F ≠ 0 := by
  rw [isPseudoGapPolynomial_def]
  refine ⟨fun ⟨_, F', hF', hEven, hsupp, hcF⟩ ↦ ?_, fun ⟨hEven, hsupp, hcF⟩ ↦
    ⟨isNumericalSemigroup_of_numericalFrobenius_eq_natCast hF, F, hF, hEven, hsupp, hcF⟩⟩
  obtain rfl : F' = F := Nat.cast_inj.mp (hF'.symm.trans hF); exact ⟨hEven, hsupp, hcF⟩

/-- Every pseudo-gap polynomial is in particular a gap polynomial. -/
theorem IsPseudoGapPolynomial.isGapPolynomial {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) : IsGapPolynomial S P := by
  obtain ⟨hS, F, hF, _, hsupp, hcF⟩ := hP; exact ⟨hS, F, hF, fun n hn ↦ (hsupp n hn).1, hcF⟩

/-- If `P` is a pseudo-gap polynomial of `S`, then `S` is a numerical semigroup. -/
theorem IsPseudoGapPolynomial.isNumericalSemigroup {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) : S.IsNumericalSemigroup := by exact hP.1

/-- Existence of the even Frobenius number associated to a pseudo-gap polynomial `P` of `S`. -/
theorem IsPseudoGapPolynomial.exists_frobenius {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) :
    ∃ F : ℕ, S.numericalFrobenius = (F : ℤ) ∧ Even F ∧
      (∀ n : ℕ, P.coeff n ≠ 0 → n ∈ S.numericalGaps ∧ n ≠ F / 2) ∧ P.coeff F ≠ 0 := by exact hP.2

/-- When `P` is a pseudo-gap polynomial of `S` and `S.numericalFrobenius = (F : ℤ)`, `F` is even. -/
theorem IsPseudoGapPolynomial.even_frobenius {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : Even F :=
  ((isPseudoGapPolynomial_iff_of_numericalFrobenius hF P).mp hP).1

/-- In a pseudo-gap polynomial `P`, the `F / 2` coefficient vanishes. -/
theorem IsPseudoGapPolynomial.coeff_half_frobenius {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) : P.coeff (F / 2) = 0 := by
  by_contra hne
  exact (((isPseudoGapPolynomial_iff_of_numericalFrobenius hF P).mp hP).2.1 (F / 2) hne).2 rfl

/-- Expansion of a pseudo-gap polynomial over `S.numericalGaps` with `F / 2` erased. -/
theorem IsPseudoGapPolynomial.eq_sum_erase_half {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsPseudoGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) :
    P = ∑ g ∈ hP.isNumericalSemigroup.finite_numericalGaps.toFinset.erase (F / 2),
      Polynomial.C (P.coeff g) * Polynomial.X ^ g := by
  conv_lhs => rw [hP.isGapPolynomial.eq_sum_numericalGaps]
  symm; refine Finset.sum_erase _ ?_; rw [hP.coeff_half_frobenius hF, map_zero, zero_mul]

/-! ### Formal Derivative of a Gap Polynomial -/

private lemma coeff_derivative_eq_natCast_mul {K : Type*} [Semiring K] (P : Polynomial K) (n : ℕ) :
    P.derivative.coeff n = ((n + 1 : ℕ) : K) * P.coeff (n + 1) := by
  rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, (Nat.cast_commute (n + 1) _).eq]

/-- Coefficient formula `P.derivative.coeff n = ((n + 1 : ℕ) : K) * P.coeff (n + 1)` for a gap
polynomial `P` over a semiring `K`. -/
theorem IsGapPolynomial.coeff_derivative {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) (n : ℕ) :
    P.derivative.coeff n = ((n + 1 : ℕ) : K) * P.coeff (n + 1) := by
  obtain ⟨F, hF, -⟩ := hP.exists_frobenius
  by_cases hn : n < F
  · exact coeff_derivative_eq_natCast_mul P n
  · rw [hP.coeff_eq_zero_of_gt hF (by omega), mul_zero, Polynomial.coeff_derivative,
      hP.coeff_eq_zero_of_gt hF (by omega), zero_mul]

/-- For a gap polynomial `P`, `P.derivative.coeff n = 0` whenever `n + 1 ∈ S`. -/
theorem IsGapPolynomial.coeff_derivative_eq_zero_of_succ_mem {K : Type*} [Semiring K]
    {S : AddSubmonoid ℕ} {P : Polynomial K} (hP : IsGapPolynomial S P) {n : ℕ} (hn : n + 1 ∈ S) :
    P.derivative.coeff n = 0 := by
  rw [Polynomial.coeff_derivative, hP.coeff_eq_zero_of_mem hn, zero_mul]

/-- For a gap polynomial `P` with Frobenius number `F`, `P.derivative.coeff n = 0` for `n ≥ F`. -/
theorem IsGapPolynomial.coeff_derivative_eq_zero_of_ge {K : Type*} [Semiring K]
    {S : AddSubmonoid ℕ} {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ}
    (hF : S.numericalFrobenius = (F : ℤ)) {n : ℕ} (hn : F ≤ n) : P.derivative.coeff n = 0 :=
  hP.coeff_derivative_eq_zero_of_succ_mem (mem_of_gt_frobenius hF (Nat.lt_succ_of_le hn))

/-- Expansion of `P.derivative` over `{0, …, F - 1}`: `∑_{n=0}^{F-1} (n + 1) c_{n+1} z^n`. -/
theorem IsGapPolynomial.derivative_eq_sum_range {K : Type*} [Semiring K] {S : AddSubmonoid ℕ}
    {P : Polynomial K} (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    P.derivative = ∑ n ∈ Finset.range F,
      Polynomial.C (((n + 1 : ℕ) : K) * P.coeff (n + 1)) * Polynomial.X ^ n := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < F
  · rw [Finset.sum_eq_single m
      (fun b _ hbm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbm)
      (fun hnot ↦ (hnot (Finset.mem_range.mpr hm)).elim)]
    simp [hP.coeff_derivative]
  · rw [Finset.sum_eq_zero fun b hb ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hb; omega)]
    exact hP.coeff_derivative_eq_zero_of_ge hF (by omega)

/-- Over a characteristic-zero semiring without zero divisors, `(F : K) * P.coeff F ≠ 0`. -/
theorem IsGapPolynomial.natCast_mul_coeff_frobenius_ne_zero {K : Type*}
    [Semiring K] [NoZeroDivisors K] [CharZero K] {S : AddSubmonoid ℕ} {P : Polynomial K}
    (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    (F : K) * P.coeff F ≠ 0 := by
  have hpos : 1 ≤ F := pos_of_numericalFrobenius_eq_natCast hP.isNumericalSemigroup hF
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hP.coeff_frobenius_ne_zero hF)

/-- Over a characteristic-zero semiring without zero divisors, `P.derivative ≠ 0`. -/
theorem IsGapPolynomial.derivative_ne_zero {K : Type*} [Semiring K] [NoZeroDivisors K] [CharZero K]
    {S : AddSubmonoid ℕ} {P : Polynomial K} (hP : IsGapPolynomial S P) : P.derivative ≠ 0 := by
  obtain ⟨F, hF, -⟩ := hP.exists_frobenius
  have hpos : 1 ≤ F := pos_of_numericalFrobenius_eq_natCast hP.isNumericalSemigroup hF
  intro hzero; have hc : P.derivative.coeff (F - 1) = 0 := by rw [hzero, Polynomial.coeff_zero]
  rw [hP.coeff_derivative, Nat.sub_add_cancel hpos] at hc
  exact hP.natCast_mul_coeff_frobenius_ne_zero hF hc

/-- Over a characteristic-zero semiring without zero divisors, `P.derivative.natDegree = F - 1`. -/
theorem IsGapPolynomial.natDegree_derivative {K : Type*}
    [Semiring K] [NoZeroDivisors K] [CharZero K] {S : AddSubmonoid ℕ} {P : Polynomial K}
    (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    P.derivative.natDegree = F - 1 := by
  have hpos : 1 ≤ F := pos_of_numericalFrobenius_eq_natCast hP.isNumericalSemigroup hF
  refine le_antisymm (by simpa [hP.natDegree_eq hF] using Polynomial.natDegree_derivative_le P) ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [hP.coeff_derivative, Nat.sub_add_cancel hpos]
  exact hP.natCast_mul_coeff_frobenius_ne_zero hF

/-- Over a characteristic-zero semiring without zero divisors,
`P.derivative.leadingCoeff = (F : K) * P.coeff F`. -/
theorem IsGapPolynomial.leadingCoeff_derivative {K : Type*}
    [Semiring K] [NoZeroDivisors K] [CharZero K] {S : AddSubmonoid ℕ} {P : Polynomial K}
    (hP : IsGapPolynomial S P) {F : ℕ} (hF : S.numericalFrobenius = (F : ℤ)) :
    P.derivative.leadingCoeff = (F : K) * P.coeff F := by
  rw [Polynomial.leadingCoeff, hP.natDegree_derivative hF, hP.coeff_derivative,
    Nat.sub_add_cancel (pos_of_numericalFrobenius_eq_natCast hP.isNumericalSemigroup hF)]

/-- Over a characteristic-zero semiring without zero divisors, `P.derivative.leadingCoeff ≠ 0`. -/
theorem IsGapPolynomial.leadingCoeff_derivative_ne_zero {K : Type*}
    [Semiring K] [NoZeroDivisors K] [CharZero K] {S : AddSubmonoid ℕ} {P : Polynomial K}
    (hP : IsGapPolynomial S P) : P.derivative.leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr hP.derivative_ne_zero

end Papers.arxiv_2609_03049
