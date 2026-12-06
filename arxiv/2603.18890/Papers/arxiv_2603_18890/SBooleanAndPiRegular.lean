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

public import Mathlib.Algebra.Ring.BooleanRing
public import Papers.arxiv_2603_18890.ExampleRings
public import Papers.arxiv_2603_18890.ReducedAndClosure
public import Papers.arxiv_2603_18890.SpecialElements

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# (Uniformly) $S$-Boolean and Uniformly $S$-$\pi$-Regular Rings

This module formalizes the first part of Section 3 of D. Bennis, A. Bouziri, S. D. Kumar, and
T. Singh, *On the $S$-version of some special elements in commutative rings*
(`arXiv:2603.18890v1`), under standard Lean axioms:

1. **Boolean and $\pi$-regular rings, and localization characterizations**: `IsBooleanRing`,
   `IsPiRegularRing`, equivalence `isPiRegularRing_iff_isStronglyPiRegular` with
   `IsStronglyPiRegular`, and localization characterizations of pointwise $S$-von Neumann
   regularity and $S$-$\pi$-regularity over `Localization S`.
2. **($S$-, uniformly $S$-)Boolean, uniformly $S$-von Neumann regular, and uniformly
   $S$-$\pi$-regular rings**: `IsSBoolean`, `IsUniformlySBooleanWith`, `IsUniformlySBoolean`,
   `IsUniformlySVNRWith`, `IsUniformlySVNR`, `IsUniformlySPiRegularWith`, and
   `IsUniformlySPiRegular`, together with their relationships, unit-submonoid characterizations,
   and separating examples in $\mathbb{Z}/6\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z} \times
   \mathbb{Z}/3\mathbb{Z}$, and $(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})[X] /
   \langle (1, 0)X, X^2 \rangle$.
3. **Direct product characterizations and counterexamples**: exact product criteria
   `isSBoolean_pi_iff`, `isUniformlySBoolean_pi_iff`, `isUniformlySVNR_pi_iff`,
   `isUniformlySVNR_pi_iff_of_finite`, and `isUniformlySPiRegular_pi_iff_of_finite` over
   `piSubsemigroup`, along with counterexamples refuting the unrestricted product claims.
4. **Product counterexamples for uniformly $S$-$\pi$-regular rings and $S$-Artinian rings**:
   general and concrete constructions on $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$ and
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$, definitions `IsSArtinian`,
   `IsUniformlySArtinianWith`, and `IsUniformlySArtinian`, and their implications to
   $S$-$\pi$-regularity.

## Main declarations

* `IsBooleanRing`, `IsPiRegularRing`, `isPiRegularRing_iff_isStronglyPiRegular`,
  `forall_isSVNR_iff_isVonNeumannRegular_localization`,
  `forall_isSPiRegular_iff_isPiRegularRing_localization`.
* `IsSBoolean`, `IsUniformlySBooleanWith`, `IsUniformlySBoolean`, `IsUniformlySVNRWith`,
  `IsUniformlySVNR`, `IsUniformlySPiRegularWith`, `IsUniformlySPiRegular`,
  `isVonNeumannRegular_iff_isUniformlySVNR_units`,
  `isPiRegularRing_iff_isUniformlySPiRegular_units`.
* `localizationExample35EquivZModTwo`, `isBooleanRing_localization_example35`.
* `isSBoolean_pi_iff`, `isUniformlySBoolean_pi_iff`, `isUniformlySVNR_pi_iff`,
  `isUniformlySVNR_pi_iff_of_finite`, `isUniformlySPiRegular_pi_iff_of_finite`,
  `exists_forall_isUniformlySBoolean_not_prod`, `exists_forall_isSBoolean_not_prod_general_S`,
  `exists_forall_isUniformlySVNR_not_pi_infinite`.
* `IsSArtinian`, `IsUniformlySArtinianWith`, `IsUniformlySArtinian`,
  `IsSArtinian.forall_isSPiRegular`, `IsSArtinian.isPiRegularRing_localization`,
  `IsUniformlySArtinian.isUniformlySPiRegular`.

## Source correspondence

* Section 3 introduction (`S-version_of_some_special_element.tex:667-684`, localization
  equivalences): `forall_isSVNR_iff_isVonNeumannRegular_isLocalization`,
  `forall_isSVNR_iff_isVonNeumannRegular_localization`,
  `forall_isSPiRegular_iff_isPiRegularRing_isLocalization`,
  `forall_isSPiRegular_iff_isPiRegularRing_localization`.
* Definitions 3.1 (`S-version_of_some_special_element.tex:687-694`): `IsSBoolean`,
  `IsUniformlySBooleanWith`, `IsUniformlySBoolean`, `IsUniformlySVNRWith`, `IsUniformlySVNR`,
  `IsUniformlySPiRegularWith`, `IsUniformlySPiRegular`.
* Remarks 3.2 (`S-version_of_some_special_element.tex:697-707`):
  `IsUniformlySBooleanWith.one_of_booleanRing`, `IsUniformlySBoolean.of_booleanRing`,
  `IsUniformlySBoolean.isSBoolean`, `IsUniformlySBooleanWith.isUniformlySVNRWith`,
  `IsUniformlySBoolean.isUniformlySVNR`, `IsUniformlySVNRWith.isUniformlySPiRegularWith`,
  `IsUniformlySVNR.isUniformlySPiRegular`, `IsPiRegularRing.isUniformlySPiRegularWith`,
  `IsPiRegularRing.isUniformlySPiRegular`, `isVonNeumannRegular_iff_isUniformlySVNR_units`,
  `isPiRegularRing_iff_isUniformlySPiRegular_units`.
* Example 3.3 (`S-version_of_some_special_element.tex:712-721`):
  `example33_isUniformlySBooleanWith_five`, `example33_isUniformlySBoolean`,
  `example33_not_isBooleanRing`, `example33_isSBoolean`,
  `example33_not_isBooleanRing_localization`.
* Example 3.4 (`S-version_of_some_special_element.tex:725-753`): `example34_isSBoolean`,
  `example34_not_isUniformlySBoolean`.
* Example 3.5 (`S-version_of_some_special_element.tex:757-768`):
  `example35_isUniformlySVNRWith_sBar`, `example35_isUniformlySVNR`,
  `example35_not_isVonNeumannRegular`, `example35_not_isUniformlySBoolean`,
  `localizationExample35EquivZModTwo`, `isBooleanRing_localization_example35`.
* Proposition 3.6 (`S-version_of_some_special_element.tex:772-780`): `isSBoolean_pi_iff`,
  `isUniformlySBoolean_pi_iff`, `isUniformlySVNR_pi_iff`, `isUniformlySVNR_pi_iff_of_finite`,
  `isUniformlySPiRegular_pi_iff_of_finite`, `exists_forall_isUniformlySBoolean_not_prod`,
  `exists_forall_isSBoolean_not_prod_general_S`,
  `exists_forall_isUniformlySVNR_not_pi_infinite`.
* Example 3.7 (`S-version_of_some_special_element.tex:788-792`):
  `prodZeroSubsemigroup_isUniformlySPiRegularWith`, `prodZeroSubsemigroup_not_isPiRegularRing`,
  `exmp37_zmod2_prod_int`.
* Example 3.8 (`S-version_of_some_special_element.tex:796-800`):
  `prodUnitsSubmonoid_isUniformlySPiRegularWith`, `prodUnitsSubmonoid_not_isUniformlySVNR`,
  `exmp38_zmod2_prod_zmod4`.
* Proposition 3.9 (`S-version_of_some_special_element.tex:806-812`): `IsSArtinian`,
  `IsUniformlySArtinianWith`, `IsUniformlySArtinian`, `IsSArtinian.forall_isSPiRegular`,
  `IsSArtinian.isPiRegularRing_localization`, `IsUniformlySArtinian.isUniformlySPiRegular`,
  `exists_isUniformlySPiRegular_not_isSArtinian`.

## Formalization Notes

* In Example 3.4 (`S-version_of_some_special_element.tex:723-753`), the introductory prose
  describes a "uniformly $S$-Boolean ring which is not an $S$-Boolean ring", whereas the example
  exhibits an $S$-Boolean ring ($\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$) which is
  not uniformly $S$-Boolean (`example34_isSBoolean`, `example34_not_isUniformlySBoolean`).
* In Example 3.5 (`S-version_of_some_special_element.tex:757-768`), the concluding remark states
  that $R_S = R$ is not Boolean; in fact, inverting $s = (1, 0)$ in $R = (\mathbb{Z}/2\mathbb{Z}
  \times \mathbb{Z}/2\mathbb{Z})[X]/\langle sX, X^2 \rangle$ annihilates $(0, 1)$ and $X$, so
  $R_S \simeq \mathbb{Z}/2\mathbb{Z}$ is a Boolean ring and is not isomorphic to $R$
  (`localizationExample35EquivZModTwo`, `isBooleanRing_localization_example35`). Moreover,
  $R$ is not $S$-Boolean (`example35_not_isSBoolean`).
* In Proposition 3.6 (`S-version_of_some_special_element.tex:772-780`):
  (1) Uniform $S$-Booleanity fails on direct products even for $S = \prod S_i$ with $1 \in S_i$
  (`exists_forall_isUniformlySBoolean_not_prod`), and non-uniform $S$-Booleanity fails for
  general non-product subsemigroups $S$ (`exists_forall_isSBoolean_not_prod_general_S`).
  (2) Uniform $S$-von Neumann regularity fails on infinite products for general subsemigroups $S$
  (`exists_forall_isUniformlySVNR_not_pi_infinite`), requiring either $S = \prod S_i$
  (`isUniformlySVNR_pi_iff`) or `[Finite I]` (`isUniformlySVNR_pi_iff_of_finite`).
-/

public section

namespace Papers.arxiv_2603_18890

/-! ### 1. Classical Boolean and $\pi$-Regular Rings and Localization Characterizations -/

section ClassicalAndLocalization

/-- A commutative ring $R$ is *Boolean* (as a `Prop` predicate compatible with an existing
`CommRing R` instance) if every element of $R$ is idempotent. -/
@[expose, nolint defsWithUnderscore] def IsBooleanRing (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, IsIdempotentElem a

/-- Definitional unfolding of `IsBooleanRing`. -/
theorem isBooleanRing_def (R : Type*) [CommRing R] :
    IsBooleanRing R = (∀ a : R, IsIdempotentElem a) := rfl

@[grind =]
theorem isBooleanRing_iff {R : Type*} [CommRing R] :
    IsBooleanRing R ↔ ∀ a : R, IsIdempotentElem a := Iff.rfl

/-- Every `BooleanRing` instance satisfies `IsBooleanRing`. -/
theorem isBooleanRing_of_booleanRing {R : Type*} [BooleanRing R] : IsBooleanRing R :=
  BooleanRing.isIdempotentElem

/-- Package an `IsBooleanRing R` proof as a `BooleanRing R` extending the existing `CommRing R`
instance. -/
@[instance_reducible, nolint defsWithUnderscore]
def IsBooleanRing.toBooleanRing {R : Type*} [CommRing R] (h : IsBooleanRing R) :
    BooleanRing R :=
  { ‹CommRing R› with isIdempotentElem := fun a ↦ isBooleanRing_iff.mp h a }

/-- Ring isomorphisms preserve `IsBooleanRing`. -/
theorem ringEquiv_isBooleanRing_iff {R T : Type*} [CommRing R] [CommRing T] (e : R ≃+* T) :
    IsBooleanRing R ↔ IsBooleanRing T := by
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · rw [IsIdempotentElem, ← e.apply_symm_apply b, ← map_mul, (h (e.symm b)).eq]
  · rw [IsIdempotentElem, ← e.symm_apply_apply a, ← map_mul, (h (e a)).eq]

/-- A commutative ring $R$ is *$\pi$-regular* if every element of $R$ is $\pi$-regular:
`piRegularSet R = Set.univ`. -/
@[expose, nolint defsWithUnderscore] def IsPiRegularRing (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, a ∈ piRegularSet R

/-- Definitional unfolding of `IsPiRegularRing`. -/
theorem isPiRegularRing_def (R : Type*) [CommRing R] :
    IsPiRegularRing R = (∀ a : R, a ∈ piRegularSet R) := rfl

@[grind =]
theorem isPiRegularRing_iff {R : Type*} [CommRing R] :
    IsPiRegularRing R ↔ ∀ a : R, ∃ b : R, ∃ n ≥ 1, a ^ n = a ^ (2 * n) * b := by
  simp only [IsPiRegularRing, mem_piRegularSet_iff]

/-- `IsPiRegularRing R` holds if and only if `piRegularSet R = Set.univ`. -/
theorem isPiRegularRing_iff_piRegularSet_eq_univ {R : Type*} [CommRing R] :
    IsPiRegularRing R ↔ piRegularSet R = Set.univ :=
  Set.eq_univ_iff_forall.symm

/-- For commutative rings, `IsPiRegularRing` coincides with `IsStronglyPiRegular`. -/
theorem isPiRegularRing_iff_isStronglyPiRegular {R : Type*} [CommRing R] :
    IsPiRegularRing R ↔ IsStronglyPiRegular R := by
  rw [isPiRegularRing_iff, CommSemiring.isStronglyPiRegular_iff_isRightStronglyPiRegular,
    isRightStronglyPiRegular_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨b, n, hn, hb⟩ := h a
    refine ⟨n, hn, a ^ (n - 1) * b, ?_⟩
    rw [hb, ← mul_assoc, ← pow_add, show n + 1 + (n - 1) = 2 * n by omega]
  · obtain ⟨n, hn, b, hb⟩ := h a
    refine ⟨b ^ n, n, hn, ?_⟩
    simpa [two_mul] using pow_eq_pow_add_mul_pow hb n

/-- Ring isomorphisms preserve `IsPiRegularRing`. -/
theorem ringEquiv_isPiRegularRing_iff {R T : Type*} [CommRing R] [CommRing T] (e : R ≃+* T) :
    IsPiRegularRing R ↔ IsPiRegularRing T := by
  rw [isPiRegularRing_iff_isStronglyPiRegular, isPiRegularRing_iff_isStronglyPiRegular]
  exact e.toMulEquiv.isStronglyPiRegular_iff

/-- Every finite commutative ring is $\pi$-regular. -/
theorem IsPiRegularRing.of_finite {R : Type*} [CommRing R] [Finite R] : IsPiRegularRing R :=
  isPiRegularRing_iff_isStronglyPiRegular.mpr Finite.instIsStronglyPiRegular

/-- Every von Neumann regular commutative ring is $\pi$-regular. -/
theorem isPiRegularRing_of_isVonNeumannRegular {R : Type*} [CommRing R]
    (h : Ring.IsVonNeumannRegular R) : IsPiRegularRing R := by
  rw [isPiRegularRing_iff]
  intro a
  obtain ⟨x, hx⟩ := h.exists_mul_self a
  exact ⟨x, 1, le_rfl, by rw [pow_one, two_mul, one_add_one_eq_two, sq]; linear_combination -hx⟩

/-- Every Boolean ring is von Neumann regular. -/
theorem IsBooleanRing.isVonNeumannRegular {R : Type*} [CommRing R] (h : IsBooleanRing R) :
    Ring.IsVonNeumannRegular R :=
  ⟨fun a ↦ ⟨1, by rw [mul_one, (h a).eq]⟩⟩

/-- Every Boolean ring is $\pi$-regular. -/
theorem IsBooleanRing.isPiRegularRing {R : Type*} [CommRing R] (h : IsBooleanRing R) :
    IsPiRegularRing R :=
  isPiRegularRing_of_isVonNeumannRegular h.isVonNeumannRegular

section LocalizationChar

variable {R : Type*} [CommRing R] (S : Submonoid R)

/-- Any localization $L$ of $R$ at $S$ is von Neumann regular if and only if every element of $R$
is $S$-von Neumann regular. -/
theorem forall_isSVNR_iff_isVonNeumannRegular_isLocalization (L : Type*) [CommRing L]
    [Algebra R L] [IsLocalization S L] :
    (∀ a : R, IsSVNR S.toSubsemigroup a) ↔ Ring.IsVonNeumannRegular L := by
  rw [Ring.isVonNeumannRegular_iff]
  refine ⟨fun h z ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq S z
    obtain ⟨s, hs, b, hsb⟩ := h a
    refine ⟨IsLocalization.mk' L ((t : R) * b) ⟨s, hs⟩, ?_⟩
    rw [← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul]
    apply IsLocalization.mk'_eq_of_eq'
    have hmul : a * ((t : R) * b) * a = (t : R) * (s * a) := by linear_combination -t * hsb
    rw [hmul]
    simp only [Submonoid.coe_mul]
    ring
  · obtain ⟨y, hy⟩ := h (algebraMap R L a)
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq S y
    have heq : algebraMap R L ((t : R) * a) = algebraMap R L (a ^ 2 * b) := by
      calc
        algebraMap R L ((t : R) * a)
          = algebraMap R L t *
              (algebraMap R L a * IsLocalization.mk' L b t * algebraMap R L a) := by
            rw [hy, map_mul]
        _ = algebraMap R L a * (IsLocalization.mk' L b t * algebraMap R L t) *
              algebraMap R L a := by ring
        _ = algebraMap R L (a ^ 2 * b) := by
            rw [IsLocalization.mk'_spec, map_mul, map_pow]; ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S L).mp heq
    refine ⟨(c : R) * t, S.mul_mem c.2 t.2, (c : R) * b, ?_⟩
    linear_combination hc

/-- The localization `Localization S` is von Neumann regular if and only if every element of $R$ is
$S$-von Neumann regular. -/
theorem forall_isSVNR_iff_isVonNeumannRegular_localization :
    (∀ a : R, IsSVNR S.toSubsemigroup a) ↔ Ring.IsVonNeumannRegular (Localization S) :=
  forall_isSVNR_iff_isVonNeumannRegular_isLocalization S (Localization S)

/-- Any localization $L$ of $R$ at $S$ is $\pi$-regular if and only if every element of $R$ is
$S$-$\pi$-regular. -/
theorem forall_isSPiRegular_iff_isPiRegularRing_isLocalization (L : Type*) [CommRing L]
    [Algebra R L] [IsLocalization S L] :
    (∀ a : R, IsSPiRegular S.toSubsemigroup a) ↔ IsPiRegularRing L := by
  rw [isPiRegularRing_iff]
  refine ⟨fun h z ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq S z
    obtain ⟨s, hs, b, n, hn, hsb⟩ := h a
    refine ⟨IsLocalization.mk' L ((t : R) ^ n * b) ⟨s, hs⟩, n, hn, ?_⟩
    rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul]
    apply IsLocalization.mk'_eq_of_eq'
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
    calc
      a ^ (2 * n) * ((t : R) ^ n * b) * (t : R) ^ n
        = (t : R) ^ (2 * n) * (a ^ (2 * n) * b) := by rw [two_mul, pow_add]; ring
      _ = (t : R) ^ (2 * n) * (s * a ^ n) := by rw [← hsb]
      _ = a ^ n * ((t : R) ^ (2 * n) * s) := by ring
  · obtain ⟨w, n, hn, hw⟩ := h (algebraMap R L a)
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq S w
    have heq : algebraMap R L ((t : R) * a ^ n) = algebraMap R L (a ^ (2 * n) * b) := by
      calc
        algebraMap R L ((t : R) * a ^ n)
          = algebraMap R L t * (algebraMap R L a ^ (2 * n) * IsLocalization.mk' L b t) := by
            rw [map_mul, map_pow, ← hw]
        _ = algebraMap R L a ^ (2 * n) * (IsLocalization.mk' L b t * algebraMap R L t) := by ring
        _ = algebraMap R L (a ^ (2 * n) * b) := by
            rw [IsLocalization.mk'_spec, map_mul, map_pow]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S L).mp heq
    refine ⟨(c : R) * t, S.mul_mem c.2 t.2, (c : R) * b, n, hn, ?_⟩
    linear_combination hc

/-- The localization `Localization S` is $\pi$-regular if and only if every element of $R$ is
$S$-$\pi$-regular. -/
theorem forall_isSPiRegular_iff_isPiRegularRing_localization :
    (∀ a : R, IsSPiRegular S.toSubsemigroup a) ↔ IsPiRegularRing (Localization S) :=
  forall_isSPiRegular_iff_isPiRegularRing_isLocalization S (Localization S)

end LocalizationChar

end ClassicalAndLocalization

/-! ### 2. ($S$-, Uniformly $S$-)Boolean, VNR, and $\pi$-Regular Rings -/

section UniformSDefinitions

variable {R : Type*} [CommRing R]

variable (R) in
/-- A commutative ring $R$ is *$S$-Boolean* if every element of $R$ is $S$-idempotent. -/
@[expose, nolint defsWithUnderscore] def IsSBoolean (S : Subsemigroup R) : Prop :=
  ∀ a : R, IsSIdempotent S a

variable (R) in
/-- Definitional unfolding of `IsSBoolean`. -/
theorem isSBoolean_def (S : Subsemigroup R) :
    IsSBoolean R S = (∀ a : R, IsSIdempotent S a) := rfl

@[grind =]
theorem isSBoolean_iff {S : Subsemigroup R} :
    IsSBoolean R S ↔ ∀ a : R, IsSIdempotent S a := Iff.rfl

/-- `IsSBoolean R S` holds if and only if `sIdempotentSet R S = Set.univ`. -/
theorem isSBoolean_iff_sIdempotentSet_eq_univ {S : Subsemigroup R} :
    IsSBoolean R S ↔ sIdempotentSet R S = Set.univ := by
  rw [isSBoolean_iff, Set.eq_univ_iff_forall]
  simp only [mem_sIdempotentSet_iff]

variable (R) in
/-- A commutative ring $R$ is *uniformly $S$-Boolean with respect to $s$* if $s \in S$ and every
non-idempotent element of $R$ belongs to $s\text{-}\mathrm{idem}(R)$. -/
@[expose, nolint defsWithUnderscore]
def IsUniformlySBooleanWith (S : Subsemigroup R) (s : R) : Prop :=
  s ∈ S ∧ ∀ a : R, ¬ IsIdempotentElem a → a ∈ fixedSIdempotentSet R s

variable (R) in
/-- Definitional unfolding of `IsUniformlySBooleanWith`. -/
theorem isUniformlySBooleanWith_def (S : Subsemigroup R) (s : R) :
    IsUniformlySBooleanWith R S s =
      (s ∈ S ∧ ∀ a : R, ¬ IsIdempotentElem a → a ∈ fixedSIdempotentSet R s) := rfl

@[grind =]
theorem isUniformlySBooleanWith_iff {S : Subsemigroup R} {s : R} :
    IsUniformlySBooleanWith R S s ↔
      s ∈ S ∧ ∀ a : R, ¬ IsIdempotentElem a → a ∈ fixedSIdempotentSet R s := Iff.rfl

variable (R) in
/-- A commutative ring $R$ is *uniformly $S$-Boolean* if there exists $s \in S$ such that every
non-idempotent element of $R$ belongs to $s\text{-}\mathrm{idem}(R)$. -/
@[expose, nolint defsWithUnderscore] def IsUniformlySBoolean (S : Subsemigroup R) : Prop :=
  ∃ s ∈ S, ∀ a : R, ¬ IsIdempotentElem a → a ∈ fixedSIdempotentSet R s

variable (R) in
/-- Definitional unfolding of `IsUniformlySBoolean`. -/
theorem isUniformlySBoolean_def (S : Subsemigroup R) :
    IsUniformlySBoolean R S =
      (∃ s ∈ S, ∀ a : R, ¬ IsIdempotentElem a → a ∈ fixedSIdempotentSet R s) := rfl

@[grind =]
theorem isUniformlySBoolean_iff {S : Subsemigroup R} :
    IsUniformlySBoolean R S ↔
      ∃ s ∈ S, ∀ a : R, ¬ IsIdempotentElem a → a ∈ fixedSIdempotentSet R s := Iff.rfl

/-- Equivalence between `IsUniformlySBoolean R S` and `∃ s, IsUniformlySBooleanWith R S s`. -/
theorem isUniformlySBoolean_iff_exists_with {S : Subsemigroup R} :
    IsUniformlySBoolean R S ↔ ∃ s : R, IsUniformlySBooleanWith R S s := Iff.rfl

variable (R) in
/-- A commutative ring $R$ is *uniformly $S$-von Neumann regular with respect to $s$* if $s \in S$
and every element of $R$ belongs to $s\text{-}\mathrm{vnr}(R)$. -/
@[expose, nolint defsWithUnderscore]
def IsUniformlySVNRWith (S : Subsemigroup R) (s : R) : Prop :=
  s ∈ S ∧ ∀ a : R, a ∈ fixedSVNRSet R s

variable (R) in
/-- Definitional unfolding of `IsUniformlySVNRWith`. -/
theorem isUniformlySVNRWith_def (S : Subsemigroup R) (s : R) :
    IsUniformlySVNRWith R S s = (s ∈ S ∧ ∀ a : R, a ∈ fixedSVNRSet R s) := rfl

@[grind =]
theorem isUniformlySVNRWith_iff {S : Subsemigroup R} {s : R} :
    IsUniformlySVNRWith R S s ↔ s ∈ S ∧ ∀ a : R, a ∈ fixedSVNRSet R s := Iff.rfl

/-- Equational characterization of `IsUniformlySVNRWith`. -/
theorem isUniformlySVNRWith_iff_exists {S : Subsemigroup R} {s : R} :
    IsUniformlySVNRWith R S s ↔ s ∈ S ∧ ∀ a : R, ∃ b : R, s * a = a ^ 2 * b := by
  simp only [isUniformlySVNRWith_iff, mem_fixedSVNRSet_iff]

variable (R) in
/-- A commutative ring $R$ is *uniformly $S$-von Neumann regular* if there exists $s \in S$ such
that every element of $R$ belongs to $s\text{-}\mathrm{vnr}(R)$. -/
@[expose, nolint defsWithUnderscore] def IsUniformlySVNR (S : Subsemigroup R) : Prop :=
  ∃ s ∈ S, ∀ a : R, a ∈ fixedSVNRSet R s

variable (R) in
/-- Definitional unfolding of `IsUniformlySVNR`. -/
theorem isUniformlySVNR_def (S : Subsemigroup R) :
    IsUniformlySVNR R S = (∃ s ∈ S, ∀ a : R, a ∈ fixedSVNRSet R s) := rfl

@[grind =]
theorem isUniformlySVNR_iff {S : Subsemigroup R} :
    IsUniformlySVNR R S ↔ ∃ s ∈ S, ∀ a : R, a ∈ fixedSVNRSet R s := Iff.rfl

/-- Equivalence between `IsUniformlySVNR R S` and `∃ s, IsUniformlySVNRWith R S s`. -/
theorem isUniformlySVNR_iff_exists_with {S : Subsemigroup R} :
    IsUniformlySVNR R S ↔ ∃ s : R, IsUniformlySVNRWith R S s := Iff.rfl

variable (R) in
/-- A commutative ring $R$ is *uniformly $S$-$\pi$-regular with respect to $s$* if $s \in S$ and
every element of $R$ belongs to $s\text{-}\pi\text{-}\mathrm{reg}(R)$. -/
@[expose, nolint defsWithUnderscore]
def IsUniformlySPiRegularWith (S : Subsemigroup R) (s : R) : Prop :=
  s ∈ S ∧ ∀ a : R, a ∈ fixedSPiRegularSet R s

variable (R) in
/-- Definitional unfolding of `IsUniformlySPiRegularWith`. -/
theorem isUniformlySPiRegularWith_def (S : Subsemigroup R) (s : R) :
    IsUniformlySPiRegularWith R S s = (s ∈ S ∧ ∀ a : R, a ∈ fixedSPiRegularSet R s) := rfl

@[grind =]
theorem isUniformlySPiRegularWith_iff {S : Subsemigroup R} {s : R} :
    IsUniformlySPiRegularWith R S s ↔ s ∈ S ∧ ∀ a : R, a ∈ fixedSPiRegularSet R s := Iff.rfl

/-- Equational characterization of `IsUniformlySPiRegularWith`. -/
theorem isUniformlySPiRegularWith_iff_exists {S : Subsemigroup R} {s : R} :
    IsUniformlySPiRegularWith R S s ↔
      s ∈ S ∧ ∀ a : R, ∃ b : R, ∃ n ≥ 1, s * a ^ n = a ^ (2 * n) * b := by
  simp only [isUniformlySPiRegularWith_iff, mem_fixedSPiRegularSet_iff]

variable (R) in
/-- A commutative ring $R$ is *uniformly $S$-$\pi$-regular* if there exists $s \in S$ such that
every element of $R$ belongs to $s\text{-}\pi\text{-}\mathrm{reg}(R)$. -/
@[expose, nolint defsWithUnderscore] def IsUniformlySPiRegular (S : Subsemigroup R) : Prop :=
  ∃ s ∈ S, ∀ a : R, a ∈ fixedSPiRegularSet R s

variable (R) in
/-- Definitional unfolding of `IsUniformlySPiRegular`. -/
theorem isUniformlySPiRegular_def (S : Subsemigroup R) :
    IsUniformlySPiRegular R S = (∃ s ∈ S, ∀ a : R, a ∈ fixedSPiRegularSet R s) := rfl

@[grind =]
theorem isUniformlySPiRegular_iff {S : Subsemigroup R} :
    IsUniformlySPiRegular R S ↔ ∃ s ∈ S, ∀ a : R, a ∈ fixedSPiRegularSet R s := Iff.rfl

/-- Equivalence between `IsUniformlySPiRegular R S` and
`∃ s, IsUniformlySPiRegularWith R S s`. -/
theorem isUniformlySPiRegular_iff_exists_with {S : Subsemigroup R} :
    IsUniformlySPiRegular R S ↔ ∃ s : R, IsUniformlySPiRegularWith R S s := Iff.rfl

end UniformSDefinitions

/-! ### 3. Remarks on Uniformly $S$-Special Rings and Unit Characterizations -/

section RemarksOnDefn

variable {R : Type*} [CommRing R] {S : Subsemigroup R}

/-- Any ring satisfying `IsBooleanRing` is uniformly $S$-Boolean with respect to $1$ when
$1 \in S$. -/
theorem IsUniformlySBooleanWith.one_of_isBooleanRing (hB : IsBooleanRing R) (h1 : (1 : R) ∈ S) :
    IsUniformlySBooleanWith R S 1 :=
  ⟨h1, fun a ha ↦ False.elim (ha (hB a))⟩

/-- Any `BooleanRing` is uniformly $S$-Boolean with respect to $1$ whenever $1 \in S$. -/
theorem IsUniformlySBooleanWith.one_of_booleanRing {B : Type*} [BooleanRing B]
    {T : Subsemigroup B} (h1 : (1 : B) ∈ T) : IsUniformlySBooleanWith B T 1 :=
  IsUniformlySBooleanWith.one_of_isBooleanRing isBooleanRing_of_booleanRing h1

/-- Any ring satisfying `IsBooleanRing` is uniformly $S$-Boolean whenever $S$ is nonempty. -/
theorem IsUniformlySBoolean.of_isBooleanRing (hB : IsBooleanRing R) (hsne : (S : Set R).Nonempty) :
    IsUniformlySBoolean R S :=
  let ⟨s, hs⟩ := hsne
  ⟨s, hs, fun a ha ↦ False.elim (ha (hB a))⟩

/-- Any `BooleanRing` is uniformly $S$-Boolean whenever $S$ is nonempty. -/
theorem IsUniformlySBoolean.of_booleanRing {B : Type*} [BooleanRing B] {T : Subsemigroup B}
    (hsne : (T : Set B).Nonempty) : IsUniformlySBoolean B T :=
  IsUniformlySBoolean.of_isBooleanRing isBooleanRing_of_booleanRing hsne

/-- Any uniformly $S$-Boolean ring with $1 \in S$ is $S$-Boolean. -/
theorem IsUniformlySBooleanWith.isSBoolean {s : R} (h : IsUniformlySBooleanWith R S s)
    (h1 : (1 : R) ∈ S) : IsSBoolean R S := by
  intro a
  by_cases ha : IsIdempotentElem a
  · exact IsIdempotentElem.isSIdempotent ha h1
  · exact ⟨s, h.1, (mem_fixedSIdempotentSet_iff).mp (h.2 a ha)⟩

/-- Any uniformly $S$-Boolean ring with $1 \in S$ is $S$-Boolean. -/
theorem IsUniformlySBoolean.isSBoolean (h : IsUniformlySBoolean R S) (h1 : (1 : R) ∈ S) :
    IsSBoolean R S :=
  let ⟨_, hs⟩ := h
  IsUniformlySBooleanWith.isSBoolean hs h1

/-- Without $1 \in S$, a uniformly $S$-Boolean ring need not be $S$-Boolean: on
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with $S = \{(1, 0)\}$, the ring is Boolean
(hence uniformly $S$-Boolean) but $(0, 1)$ is not $S$-idempotent. -/
theorem exists_isUniformlySBoolean_not_isSBoolean_without_one :
    let S : Subsemigroup (ZMod 2 × ZMod 2) :=
      { carrier := {(1, 0)}
        mul_mem' := by rintro a b rfl rfl; decide }
    IsUniformlySBoolean (ZMod 2 × ZMod 2) S ∧ ¬ IsSBoolean (ZMod 2 × ZMod 2) S := by
  intro S
  refine ⟨⟨(1, 0), Set.mem_singleton _, fun a ha ↦ False.elim (ha ?_)⟩, fun h ↦ ?_⟩
  · rw [IsIdempotentElem]; rcases a with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
  · obtain ⟨s, hs, hsa⟩ := h (0, 1)
    rcases hs with rfl
    revert hsa; decide

/-- Any ring uniformly $S$-Boolean with respect to $s$ is uniformly $S$-von Neumann regular with
respect to $s$ (without requiring $1 \in S$). -/
theorem IsUniformlySBooleanWith.isUniformlySVNRWith {s : R}
    (h : IsUniformlySBooleanWith R S s) : IsUniformlySVNRWith R S s := by
  refine ⟨h.1, fun a ↦ ?_⟩
  rw [mem_fixedSVNRSet_iff]
  by_cases ha : IsIdempotentElem a
  · exact ⟨s, by rw [sq, ha.eq, mul_comm]⟩
  · exact ⟨1, by rw [mul_one]; exact (mem_fixedSIdempotentSet_iff).mp (h.2 a ha)⟩

/-- Any uniformly $S$-Boolean ring is uniformly $S$-von Neumann regular (without requiring
$1 \in S$). -/
theorem IsUniformlySBoolean.isUniformlySVNR (h : IsUniformlySBoolean R S) :
    IsUniformlySVNR R S :=
  let ⟨_, hs⟩ := h
  ⟨_, IsUniformlySBooleanWith.isUniformlySVNRWith hs⟩

/-- Any ring uniformly $S$-von Neumann regular with respect to $s$ is uniformly $S$-$\pi$-regular
with respect to $s$. -/
theorem IsUniformlySVNRWith.isUniformlySPiRegularWith {s : R}
    (h : IsUniformlySVNRWith R S s) : IsUniformlySPiRegularWith R S s := by
  refine ⟨h.1, fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := (mem_fixedSVNRSet_iff).mp (h.2 a)
  exact (mem_fixedSPiRegularSet_iff).mpr ⟨b, 1, le_rfl, by simpa using hb⟩

/-- Any uniformly $S$-von Neumann regular ring is uniformly $S$-$\pi$-regular. -/
theorem IsUniformlySVNR.isUniformlySPiRegular (h : IsUniformlySVNR R S) :
    IsUniformlySPiRegular R S :=
  let ⟨_, hs⟩ := h
  ⟨_, IsUniformlySVNRWith.isUniformlySPiRegularWith hs⟩

/-- Any uniformly $S$-Boolean ring is uniformly $S$-$\pi$-regular. -/
theorem IsUniformlySBoolean.isUniformlySPiRegular (h : IsUniformlySBoolean R S) :
    IsUniformlySPiRegular R S :=
  h.isUniformlySVNR.isUniformlySPiRegular

/-- Any $\pi$-regular commutative ring is uniformly $S$-$\pi$-regular with respect to any
$s \in S$. -/
theorem IsPiRegularRing.isUniformlySPiRegularWith (h : IsPiRegularRing R) {s : R} (hs : s ∈ S) :
    IsUniformlySPiRegularWith R S s := by
  refine ⟨hs, fun a ↦ ?_⟩
  obtain ⟨b, n, hn, hb⟩ := isPiRegularRing_iff.mp h a
  exact (mem_fixedSPiRegularSet_iff).mpr ⟨s * b, n, hn, by linear_combination s * hb⟩

/-- Any $\pi$-regular commutative ring is uniformly $S$-$\pi$-regular whenever $S$ is nonempty. -/
theorem IsPiRegularRing.isUniformlySPiRegular (h : IsPiRegularRing R)
    (hsne : (S : Set R).Nonempty) : IsUniformlySPiRegular R S :=
  let ⟨_, hs⟩ := hsne
  ⟨_, h.isUniformlySPiRegularWith hs⟩

/-- Any von Neumann regular commutative ring is uniformly $S$-von Neumann regular with respect to
any $s \in S$. -/
theorem isUniformlySVNRWith_of_isVonNeumannRegular (h : Ring.IsVonNeumannRegular R) {s : R}
    (hs : s ∈ S) : IsUniformlySVNRWith R S s := by
  refine ⟨hs, fun a ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.exists_mul_self a
  exact (mem_fixedSVNRSet_iff).mpr ⟨s * x, by rw [sq]; linear_combination -s * hx⟩

/-- Any von Neumann regular commutative ring is uniformly $S$-von Neumann regular whenever $S$ is
nonempty. -/
theorem isUniformlySVNR_of_isVonNeumannRegular (h : Ring.IsVonNeumannRegular R)
    (hsne : (S : Set R).Nonempty) : IsUniformlySVNR R S :=
  let ⟨_, hs⟩ := hsne
  ⟨_, isUniformlySVNRWith_of_isVonNeumannRegular h hs⟩

/-- In a uniformly $S$-von Neumann regular ring, every element is $S$-von Neumann regular. -/
theorem IsUniformlySVNR.forall_isSVNR (h : IsUniformlySVNR R S) : ∀ a : R, IsSVNR S a :=
  let ⟨s, hs, hfa⟩ := h
  fun a ↦ ⟨s, hs, (mem_fixedSVNRSet_iff).mp (hfa a)⟩

/-- In a uniformly $S$-$\pi$-regular ring, every element is $S$-$\pi$-regular. -/
theorem IsUniformlySPiRegular.forall_isSPiRegular (h : IsUniformlySPiRegular R S) :
    ∀ a : R, IsSPiRegular S a :=
  let ⟨s, hs, hfa⟩ := h
  fun a ↦ ⟨s, hs, (mem_fixedSPiRegularSet_iff).mp (hfa a)⟩

/-- A commutative ring $R$ is von Neumann regular if and only if it is uniformly
$\mathrm{u}(R)$-von Neumann regular. -/
theorem isVonNeumannRegular_iff_isUniformlySVNR_units :
    Ring.IsVonNeumannRegular R ↔ IsUniformlySVNR R (IsUnit.submonoid R).toSubsemigroup := by
  refine ⟨fun h ↦ isUniformlySVNR_of_isVonNeumannRegular h ⟨1, isUnit_one⟩,
    fun ⟨u₀, hu, ha⟩ ↦ ⟨fun a ↦ ?_⟩⟩
  obtain ⟨u, rfl⟩ := (hu : IsUnit u₀)
  obtain ⟨b, hb⟩ := (mem_fixedSVNRSet_iff).mp (ha a)
  refine ⟨b * ↑u⁻¹, ?_⟩
  calc
    a * (b * ↑u⁻¹) * a = a ^ 2 * b * ↑u⁻¹ := by ring
    _ = (↑u * a) * ↑u⁻¹ := by rw [← hb]
    _ = a := by simp [mul_comm]

/-- A commutative ring $R$ is $\pi$-regular if and only if it is uniformly
$\mathrm{u}(R)$-$\pi$-regular. -/
theorem isPiRegularRing_iff_isUniformlySPiRegular_units :
    IsPiRegularRing R ↔ IsUniformlySPiRegular R (IsUnit.submonoid R).toSubsemigroup := by
  refine ⟨fun h ↦ h.isUniformlySPiRegular ⟨1, isUnit_one⟩, fun ⟨u₀, hu, ha⟩ ↦ ?_⟩
  rw [isPiRegularRing_iff]
  intro a
  obtain ⟨u, rfl⟩ := (hu : IsUnit u₀)
  obtain ⟨b, n, hn, hb⟩ := (mem_fixedSPiRegularSet_iff).mp (ha a)
  refine ⟨b * ↑u⁻¹, n, hn, ?_⟩
  calc
    a ^ n = ↑u⁻¹ * (↑u * a ^ n) := by simp
    _ = ↑u⁻¹ * (a ^ (2 * n) * b) := by rw [hb]
    _ = a ^ (2 * n) * (b * ↑u⁻¹) := by ring

end RemarksOnDefn

/-! ### 4. Separating Examples in `ZMod 6`, `ZMod 3 × ZMod 3`, and `Example35Ring` -/

section SeparatingExamples

/-- Example on $\mathbb{Z}/6\mathbb{Z}$ with $S = \{\bar{1}, \bar{5}\}$: $\mathbb{Z}/6\mathbb{Z}$
is uniformly $S$-Boolean with respect to $\bar{5}$. -/
theorem example33_isUniformlySBooleanWith_five :
    IsUniformlySBooleanWith (ZMod 6) example33S.toSubsemigroup 5 := by
  refine ⟨(mem_example33S_iff 5).mpr (Or.inr rfl), fun a ha ↦ ?_⟩
  rw [mem_fixedSIdempotentSet_iff]
  exact example33_five_mul_nonidem a (fun hsq ↦ ha (by rw [IsIdempotentElem, ← sq]; exact hsq))

/-- $\mathbb{Z}/6\mathbb{Z}$ is uniformly `example33S`-Boolean. -/
theorem example33_isUniformlySBoolean :
    IsUniformlySBoolean (ZMod 6) example33S.toSubsemigroup :=
  ⟨5, example33_isUniformlySBooleanWith_five⟩

/-- $\mathbb{Z}/6\mathbb{Z}$ is not a Boolean ring. -/
theorem example33_not_isBooleanRing : ¬ IsBooleanRing (ZMod 6) :=
  fun h ↦ example33_not_boolean fun a ↦ by rw [sq]; exact (h a).eq

/-- $\mathbb{Z}/6\mathbb{Z}$ is `example33S`-Boolean. -/
theorem example33_isSBoolean : IsSBoolean (ZMod 6) example33S.toSubsemigroup :=
  example33_isUniformlySBoolean.isSBoolean (Or.inl rfl)

/-- The localization of $\mathbb{Z}/6\mathbb{Z}$ at `example33S` is not a Boolean ring, showing
that $S$-Booleanity does not imply that $R_S$ is Boolean. -/
theorem example33_not_isBooleanRing_localization :
    ¬ IsBooleanRing (Localization example33S) := by
  intro hB
  have h2 := (hB (algebraMap (ZMod 6) (Localization example33S) 2)).eq
  rw [← map_mul, ← sub_eq_zero, ← map_sub,
    ← map_zero (algebraMap (ZMod 6) (Localization example33S))] at h2
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists example33S (Localization example33S)).mp h2
  rcases (mem_example33S_iff s.1).mp s.2 with h1 | h5
  · rw [h1] at hs; revert hs; decide
  · rw [h5] at hs; revert hs; decide

/-- Example on $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ with
$S = \{(\bar{1}, \bar{1}), (\bar{1}, \bar{2}), (\bar{2}, \bar{1}), (\bar{2}, \bar{2})\}$: the ring
is $S$-Boolean. -/
theorem example34_isSBoolean :
    IsSBoolean (ZMod 3 × ZMod 3) example34S.toSubsemigroup :=
  fun a ↦ example34_sIdempotent a

/-- $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ is not uniformly `example34S`-Boolean.
-/
theorem example34_not_isUniformlySBoolean :
    ¬ IsUniformlySBoolean (ZMod 3 × ZMod 3) example34S.toSubsemigroup := by
  rintro ⟨s, hs, h⟩
  exact example34_not_uniform ⟨s, hs, fun a ha ↦
    (mem_fixedSIdempotentSet_iff).mp (h a (fun hi ↦ ha (by rw [sq]; exact hi.eq)))⟩

/-- Example on `Example35Ring` with `example35S`: the ring is uniformly `example35S`-von Neumann
regular with respect to `example35SBar`. -/
theorem example35_isUniformlySVNRWith_sBar :
    IsUniformlySVNRWith Example35Ring example35S.toSubsemigroup example35SBar :=
  ⟨(mem_example35S_iff example35SBar).mpr (Or.inr rfl),
    fun r ↦ (mem_fixedSVNRSet_iff).mpr ⟨example35SBar, example35Ring_sbar_mul_eq r⟩⟩

/-- `Example35Ring` is uniformly `example35S`-von Neumann regular. -/
theorem example35_isUniformlySVNR :
    IsUniformlySVNR Example35Ring example35S.toSubsemigroup :=
  ⟨example35SBar, example35_isUniformlySVNRWith_sBar⟩

/-- `Example35Ring` is not von Neumann regular. -/
theorem example35_not_isVonNeumannRegular : ¬ Ring.IsVonNeumannRegular Example35Ring :=
  example35Ring_not_isVonNeumannRegular

/-- `Example35Ring` is not uniformly `example35S`-Boolean. -/
theorem example35_not_isUniformlySBoolean :
    ¬ IsUniformlySBoolean Example35Ring example35S.toSubsemigroup := by
  rintro ⟨s, hs, h⟩
  exact example35Ring_not_uniform_sIdempotent ⟨s, hs, fun a ha ↦
    (mem_fixedSIdempotentSet_iff).mp (h a (fun hi ↦ ha (by rw [sq]; exact hi.eq)))⟩

/-- `Example35Ring` is in fact not `example35S`-Boolean, witnessed by `1 + example35X`. -/
theorem example35_not_isSBoolean :
    ¬ IsSBoolean Example35Ring example35S.toSubsemigroup := by
  intro h
  obtain ⟨s, hs, hsa⟩ := h (1 + example35X)
  have hsq : (1 + example35X) ^ 2 = 1 := by
    rw [example35Ring_add_sq, one_pow, example35X_sq, add_zero]
  rw [hsq] at hsa
  rcases (mem_example35S_iff s).mp hs with rfl | rfl
  · rw [one_mul] at hsa
    exact example35_one_add_x_not_idem (hsq.trans hsa.symm)
  · rw [mul_add, mul_one, example35SBar_mul_x, add_zero] at hsa
    exact example35SBar_ne_one hsa

/-- Canonical ring isomorphism `Localization example35S ≃+* ZMod 2`, showing that inverting
`example35S` collapses `Example35Ring` to `ZMod 2`. -/
@[nolint defsWithUnderscore]
noncomputable def localizationExample35EquivZModTwo :
    Localization example35S ≃+* ZMod 2 := by
  let φ : Example35Ring →+* ZMod 2 := (RingHom.fst (ZMod 2) (ZMod 2)).comp example35EvalZero
  have hz : zModTwoProdS = (1, 0) := rfl
  have hunit : ∀ s : example35S, IsUnit (φ s) := by
    intro s
    rcases (mem_example35S_iff s.1).mp s.2 with h1 | hs
    · rw [h1, map_one]; exact isUnit_one
    · rw [hs, RingHom.comp_apply, example35EvalZero_sBar, hz]; exact isUnit_one
  let f : Localization example35S →+* ZMod 2 := IsLocalization.lift hunit
  have hinj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hfz
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq example35S z
    have hfr : φ r = 0 := by simpa using (IsLocalization.lift_mk'_spec hunit r 0 s).mp hfz
    obtain ⟨a, b, hr⟩ := example35Ring_normal_form r
    have ha1 : a.1 = 0 := by
      have hev : example35EvalZero r = a := by
        rw [hr, map_add, map_mul, example35EvalZero_algebraMap, example35EvalZero_algebraMap,
          example35EvalZero_x, mul_zero, add_zero]
      simpa [φ, hev] using hfr
    have hprod : zModTwoProdS * a = 0 := by rw [hz]; ext <;> simp [ha1]
    have hsbar_eq : example35SBar = algebraMap ZModTwoProd Example35Ring zModTwoProdS := by
      rw [← example35SBar_sq, example35Ring_sq_eq example35SBar, example35EvalZero_sBar]
    have hsbar_mul : example35SBar * r = 0 := by
      calc
        example35SBar * r
          = example35SBar * algebraMap ZModTwoProd Example35Ring a +
            algebraMap ZModTwoProd Example35Ring (0, b) * (example35SBar * example35X) := by
              rw [hr, mul_add]; ring
        _ = algebraMap ZModTwoProd Example35Ring (zModTwoProdS * a) +
            algebraMap ZModTwoProd Example35Ring (0, b) * (example35SBar * example35X) := by
              rw [hsbar_eq, ← map_mul]
        _ = 0 := by rw [hprod, map_zero, example35SBar_mul_x, mul_zero, add_zero]
    exact (IsLocalization.mk'_eq_zero_iff r s).mpr
      ⟨⟨example35SBar, (mem_example35S_iff _).mpr (Or.inr rfl)⟩, hsbar_mul⟩
  exact RingEquiv.ofBijective f ⟨hinj, ZMod.ringHom_surjective f⟩

/-- Explicit `BooleanRing` structure on `Localization example35S` compatible with its canonical
commutative ring structure. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def localizationExample35BooleanRing :
    BooleanRing (Localization example35S) where
  __ := (inferInstance : CommRing (Localization example35S))
  isIdempotentElem x := by
    apply localizationExample35EquivZModTwo.injective
    rw [map_mul]
    have : ∀ u : ZMod 2, u * u = u := by decide
    exact this (localizationExample35EquivZModTwo x)

/-- Counterexample showing that `Localization example35S` is a Boolean ring (via
`Localization example35S ≃+* ZMod 2`) and is not ring-isomorphic to `Example35Ring`. -/
theorem isBooleanRing_localization_example35 :
    IsBooleanRing (Localization example35S) ∧
      ¬ Nonempty (Localization example35S ≃+* Example35Ring) := by
  have hB : IsBooleanRing (Localization example35S) := fun x ↦
    localizationExample35BooleanRing.isIdempotentElem x
  refine ⟨hB, ?_⟩
  rintro ⟨e⟩
  have hidem : e (e.symm (1 + example35X) * e.symm (1 + example35X)) =
      e (e.symm (1 + example35X)) := congrArg e (hB (e.symm (1 + example35X))).eq
  rw [map_mul, e.apply_symm_apply, ← sq] at hidem
  exact example35_one_add_x_not_idem hidem

/-- `Nonempty (BooleanRing (Localization example35S))` variant of
`isBooleanRing_localization_example35`. -/
theorem nonempty_booleanRing_localization_example35 :
    Nonempty (BooleanRing (Localization example35S)) ∧
      ¬ Nonempty (Localization example35S ≃+* Example35Ring) :=
  ⟨⟨localizationExample35BooleanRing⟩, isBooleanRing_localization_example35.2⟩

end SeparatingExamples

/-! ### 5. Direct Product Characterizations and Refutations -/

section DirectProducts

private lemma finset_prod_mem_of_nonempty {M : Type*} [CommMonoid M]
    (S : Subsemigroup M) {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {f : ι → M} (hf : ∀ i ∈ t, f i ∈ S) : (∏ i ∈ t, f i) ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at ht
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    by_cases hs : s.Nonempty
    · exact S.mul_mem (hf a (Finset.mem_insert_self a s))
        (ih hs fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hf a (Finset.mem_insert_self a ∅)

/-- A product ring $\prod_i R_i$ is $S$-Boolean with respect to $S = \prod_i S_i$ if and only if
each factor $R_i$ is $S_i$-Boolean. -/
theorem isSBoolean_pi_iff {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    (S : ∀ i, Subsemigroup (R i)) :
    IsSBoolean (∀ i, R i) (piSubsemigroup S) ↔ ∀ i, IsSBoolean (R i) (S i) := by
  classical
  refine ⟨fun h i x ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨s, hs, hsa⟩ := h (Function.update 0 i x)
    exact ⟨s i, (mem_piSubsemigroup_iff.mp hs) i,
      by simpa [Pi.pow_apply, Function.update_self] using congrFun hsa i⟩
  · choose s hs hsa using fun i ↦ h i (a i)
    exact ⟨s, mem_piSubsemigroup_iff.mpr hs,
      funext fun i ↦ by simpa [Pi.pow_apply] using hsa i⟩

private lemma isUniformlySBoolean_pi_fwd {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    (S : ∀ i, Subsemigroup (R i))
    (h : IsUniformlySBoolean (∀ i, R i) (piSubsemigroup S)) :
    (∀ i, IsBooleanRing (R i) ∧ (S i : Set (R i)).Nonempty) ∨
      (∃! i₀ : I, IsUniformlySBoolean (R i₀) (S i₀) ∧
        ∀ i ≠ i₀, IsBooleanRing (R i) ∧ (1 : R i) ∈ S i) := by
  classical
  obtain ⟨s, hs, hU⟩ := h
  have hs_mem : ∀ i, s i ∈ S i := mem_piSubsemigroup_iff.mp hs
  by_cases hAll : ∀ i, IsBooleanRing (R i)
  · exact Or.inl fun i ↦ ⟨hAll i, ⟨s i, hs_mem i⟩⟩
  · push Not at hAll
    obtain ⟨i₀, hi₀⟩ := hAll
    rw [isBooleanRing_iff] at hi₀
    push Not at hi₀
    obtain ⟨x, hx⟩ := hi₀
    have hBool_ne : ∀ j ≠ i₀, IsBooleanRing (R j) ∧ (1 : R j) ∈ S j := by
      intro j hji₀
      have hsj1 : s j = 1 := by
        let a₁ : ∀ k, R k := Function.update (Function.update 0 i₀ x) j 1
        have ha₁ : ¬ IsIdempotentElem a₁ := fun hid ↦ hx <| by
          have hi := congrFun hid.eq i₀
          rw [IsIdempotentElem]
          simpa [a₁, Function.update_of_ne hji₀.symm] using hi
        have heq := congrFun ((mem_fixedSIdempotentSet_iff).mp (hU a₁ ha₁)) j
        dsimp [a₁] at heq
        simpa [Pi.pow_apply, Function.update_self] using heq
      refine ⟨fun y ↦ ?_, hsj1 ▸ hs_mem j⟩
      let a₂ : ∀ k, R k := Function.update (Function.update 0 i₀ x) j y
      have ha₂ : ¬ IsIdempotentElem a₂ := fun hid ↦ hx <| by
        have hi := congrFun hid.eq i₀
        rw [IsIdempotentElem]
        simpa [a₂, Function.update_of_ne hji₀.symm] using hi
      have heq := congrFun ((mem_fixedSIdempotentSet_iff).mp (hU a₂ ha₂)) j
      dsimp [a₂] at heq
      rw [hsj1, one_mul, Function.update_self, sq] at heq
      exact heq.symm
    have hU_i0 : IsUniformlySBoolean (R i₀) (S i₀) := by
      refine ⟨s i₀, hs_mem i₀, fun y hy ↦ ?_⟩
      let a : ∀ k, R k := Function.update 0 i₀ y
      have ha : ¬ IsIdempotentElem a := fun hid ↦ hy <| by
        rw [IsIdempotentElem]
        simpa [a] using congrFun hid.eq i₀
      have heq := congrFun ((mem_fixedSIdempotentSet_iff).mp (hU a ha)) i₀
      dsimp [a] at heq
      simpa [mem_fixedSIdempotentSet_iff, Pi.pow_apply, Function.update_self] using heq
    refine Or.inr ⟨i₀, ⟨hU_i0, hBool_ne⟩, fun i₁ ⟨_, hrest⟩ ↦ ?_⟩
    by_contra hne
    exact hx ((hrest i₀ (Ne.symm hne)).1 x)

/-- Exact characterization of when a product ring $\prod_i R_i$ is uniformly $S$-Boolean for
$S = \prod_i S_i$ (without assuming $1 \in S_i$ everywhere). -/
theorem isUniformlySBoolean_pi_iff_general {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    (S : ∀ i, Subsemigroup (R i)) :
    IsUniformlySBoolean (∀ i, R i) (piSubsemigroup S) ↔
      (∀ i, IsBooleanRing (R i) ∧ (S i : Set (R i)).Nonempty) ∨
        (∃! i₀ : I, IsUniformlySBoolean (R i₀) (S i₀) ∧
          ∀ i ≠ i₀, IsBooleanRing (R i) ∧ (1 : R i) ∈ S i) := by
  classical
  refine ⟨isUniformlySBoolean_pi_fwd S, ?_⟩
  rintro (h | ⟨i₀, ⟨⟨s₀, hs₀, hU⟩, hrest⟩, _⟩)
  · choose s hs using fun i ↦ (h i).2
    exact ⟨s, mem_piSubsemigroup_iff.mpr hs,
      fun a ha ↦ False.elim (ha (funext fun i ↦ ((h i).1 (a i)).eq))⟩
  · let s : ∀ i, R i := Function.update (fun _ ↦ 1) i₀ s₀
    have hs : s ∈ piSubsemigroup S := mem_piSubsemigroup_iff.mpr fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · simpa [s] using hs₀
      · simpa [s, Function.update_of_ne hne] using (hrest i hne).2
    refine ⟨s, hs, fun a ha ↦ ?_⟩
    have ha0 : ¬ IsIdempotentElem (a i₀) := fun hi₀ ↦ ha <| funext fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · exact hi₀.eq
      · exact ((hrest i hne).1 (a i)).eq
    rw [mem_fixedSIdempotentSet_iff]
    ext i
    rcases eq_or_ne i i₀ with rfl | hne
    · simpa [s, Pi.pow_apply, Function.update_self] using
        (mem_fixedSIdempotentSet_iff).mp (hU (a i) ha0)
    · have hi := ((hrest i hne).1 (a i)).eq
      simpa [s, Pi.pow_apply, Function.update_of_ne hne, sq] using hi.symm

/-- Exact characterization of when a product ring $\prod_i R_i$ is uniformly $S$-Boolean for
$S = \prod_i S_i$ when $1 \in S_i$ for every $i$: either every $R_i$ is Boolean, or a unique
factor $R_{i_0}$ is uniformly $S_{i_0}$-Boolean while all other factors are Boolean. -/
theorem isUniformlySBoolean_pi_iff {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    (S : ∀ i, Subsemigroup (R i)) (h1 : ∀ i, (1 : R i) ∈ S i) :
    IsUniformlySBoolean (∀ i, R i) (piSubsemigroup S) ↔
      (∀ i, IsBooleanRing (R i)) ∨
        (∃! i₀ : I, IsUniformlySBoolean (R i₀) (S i₀) ∧
          ∀ i ≠ i₀, ∀ a : R i, IsIdempotentElem a) := by
  rw [isUniformlySBoolean_pi_iff_general S]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨i₀, ⟨hU, hrest⟩, huniq⟩)
    · exact Or.inl fun i ↦ (h i).1
    · refine Or.inr ⟨i₀, ⟨hU, fun i hi a ↦ (hrest i hi).1 a⟩, ?_⟩
      rintro i₁ ⟨hU₁, hrest₁⟩
      exact huniq i₁ ⟨hU₁, fun i hi ↦ ⟨hrest₁ i hi, h1 i⟩⟩
  · rintro (h | ⟨i₀, ⟨hU, hrest⟩, huniq⟩)
    · exact Or.inl fun i ↦ ⟨h i, ⟨1, h1 i⟩⟩
    · refine Or.inr ⟨i₀, ⟨hU, fun i hi ↦ ⟨hrest i hi, h1 i⟩⟩, ?_⟩
      rintro i₁ ⟨hU₁, hrest₁⟩
      exact huniq i₁ ⟨hU₁, fun i hi a ↦ (hrest₁ i hi).1 a⟩

/-- A product ring $\prod_i R_i$ is uniformly $S$-von Neumann regular for $S = \prod_i S_i$ if
and only if each factor $R_i$ is uniformly $S_i$-von Neumann regular. -/
theorem isUniformlySVNR_pi_iff {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    (S : ∀ i, Subsemigroup (R i)) :
    IsUniformlySVNR (∀ i, R i) (piSubsemigroup S) ↔
      ∀ i, IsUniformlySVNR (R i) (S i) := by
  classical
  refine ⟨fun ⟨s, hs, h⟩ i ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨s i, (mem_piSubsemigroup_iff.mp hs) i, fun x ↦ ?_⟩
    obtain ⟨b, hb⟩ := (mem_fixedSVNRSet_iff).mp (h (Function.update 0 i x))
    refine (mem_fixedSVNRSet_iff).mpr ⟨b i, ?_⟩
    simpa [Pi.pow_apply, Function.update_self] using congrFun hb i
  · choose s hs hU using h
    refine ⟨s, mem_piSubsemigroup_iff.mpr hs, fun a ↦ ?_⟩
    choose b hb using fun i ↦ (mem_fixedSVNRSet_iff).mp (hU i (a i))
    exact (mem_fixedSVNRSet_iff).mpr ⟨b, funext fun i ↦ by simpa [Pi.pow_apply] using hb i⟩

/-- For a finite index type $I$ and any nonempty multiplicative subsemigroup $S \le \prod_i R_i$,
$\prod_i R_i$ is uniformly $S$-von Neumann regular if and only if each $R_i$ is uniformly
$S_i$-von Neumann regular for $S_i = \pi_i(S)$. -/
theorem isUniformlySVNR_pi_iff_of_finite {I : Type*} [Finite I] {R : I → Type*}
    [∀ i, CommRing (R i)] (S : Subsemigroup (∀ i, R i))
    (hsne : (S : Set (∀ i, R i)).Nonempty) :
    IsUniformlySVNR (∀ i, R i) S ↔
      ∀ i, IsUniformlySVNR (R i) (S.map (Pi.evalMulHom R i)) := by
  classical
  refine ⟨fun ⟨s, hs, h⟩ i ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨s i, Subsemigroup.mem_map_of_mem _ hs, fun x ↦ ?_⟩
    obtain ⟨b, hb⟩ := (mem_fixedSVNRSet_iff).mp (h (Function.update 0 i x))
    exact (mem_fixedSVNRSet_iff).mpr ⟨b i, by simpa [Pi.pow_apply] using congrFun hb i⟩
  · rcases isEmpty_or_nonempty I with hEmp | hNe
    · obtain ⟨s, hs⟩ := hsne
      refine ⟨s, hs, fun a ↦ (mem_fixedSVNRSet_iff).mpr ⟨0, funext fun i ↦ isEmptyElim i⟩⟩
    · cases nonempty_fintype I
      have ht : ∀ i, ∃ t ∈ S, ∀ x : R i, x ∈ fixedSVNRSet (R i) (t i) := fun i ↦ by
        obtain ⟨si, hsi, hUi⟩ := h i
        obtain ⟨ti, hti, rfl⟩ := Subsemigroup.mem_map.mp hsi
        exact ⟨ti, hti, hUi⟩
      choose t ht hUt using ht
      let s : ∀ i, R i := ∏ i : I, t i
      have hs : s ∈ S :=
        finset_prod_mem_of_nonempty S Finset.univ_nonempty fun i _ ↦ ht i
      refine ⟨s, hs, fun a ↦ ?_⟩
      choose b hb using fun i ↦ (mem_fixedSVNRSet_iff).mp (hUt i (a i))
      refine (mem_fixedSVNRSet_iff).mpr ⟨fun i ↦ (∏ j ∈ Finset.univ.erase i, t j i) * b i,
        funext fun i ↦ ?_⟩
      have hprod : s i = t i i * ∏ j ∈ Finset.univ.erase i, t j i := by
        simpa [s, Finset.prod_apply] using
          (Finset.mul_prod_erase Finset.univ (fun j ↦ t j i) (Finset.mem_univ i)).symm
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [hprod]
      calc
        t i i * (∏ j ∈ Finset.univ.erase i, t j i) * a i
          = (∏ j ∈ Finset.univ.erase i, t j i) * (t i i * a i) := by ring
        _ = (∏ j ∈ Finset.univ.erase i, t j i) * (a i ^ 2 * b i) := by rw [hb i]
        _ = a i ^ 2 * ((∏ j ∈ Finset.univ.erase i, t j i) * b i) := by ring

private lemma pow_mul_eq_pow_add_mul_pow_of_sPiRegular {R : Type*} [CommRing R]
    {s a b : R} {n : ℕ} (h : s * a ^ n = a ^ (2 * n) * b) :
    ∀ k : ℕ, s ^ (k + 1) * a ^ n = a ^ ((k + 2) * n) * b ^ (k + 1)
  | 0 => by simpa using h
  | k + 1 => by
    calc
      s ^ (k + 2) * a ^ n = s * (s ^ (k + 1) * a ^ n) := by ring
      _ = s * (a ^ ((k + 2) * n) * b ^ (k + 1)) := by
          rw [pow_mul_eq_pow_add_mul_pow_of_sPiRegular h k]
      _ = (s * a ^ n) * a ^ ((k + 1) * n) * b ^ (k + 1) := by
          rw [show (k + 2) * n = n + (k + 1) * n by ring, pow_add]; ring
      _ = (a ^ (2 * n) * b) * a ^ ((k + 1) * n) * b ^ (k + 1) := by rw [h]
      _ = a ^ ((k + 3) * n) * b ^ (k + 2) := by
          rw [show (k + 3) * n = 2 * n + (k + 1) * n by ring, pow_add]; ring

private lemma exists_pow_eq_pow_succ_mul_of_forall_fixedSPiRegular {R : Type*} [CommRing R]
    {s : R} (h : ∀ x : R, x ∈ fixedSPiRegularSet R s) :
    ∃ k ≥ 1, ∃ d : R, s ^ k = s ^ (k + 1) * d := by
  obtain ⟨c, m, hm, hcm⟩ := (mem_fixedSPiRegularSet_iff).mp (h (s ^ 2))
  have h1 : s ^ (2 * m + 1) = s ^ (4 * m) * c := by
    calc
      s ^ (2 * m + 1) = s * (s ^ 2) ^ m := by rw [pow_succ', ← pow_mul, mul_comm 2 m]
      _ = (s ^ 2) ^ (2 * m) * c := hcm
      _ = s ^ (4 * m) * c := by rw [← pow_mul, show 2 * (2 * m) = 4 * m by ring]
  have hexp : 4 * m = (2 * m + 2) + (2 * m - 2) := by omega
  refine ⟨2 * m + 1, by omega, s ^ (2 * m - 2) * c, ?_⟩
  rw [h1, hexp, pow_add, mul_assoc]

private lemma eq_mul_pow_mul_self_of_pow_eq {R : Type*} [CommRing R] {s u u' d : R} {k : ℕ}
    (hk : s ^ k = s ^ (k + 1) * d) (hu : u = s ^ k * u') :
    ∀ m : ℕ, u = u * (s * d) ^ m
  | 0 => by simp
  | m + 1 => by
    have hbase : u = u * (s * d) := by
      calc
        u = s ^ k * u' := hu
        _ = (s ^ (k + 1) * d) * u' := by rw [← hk]
        _ = (s ^ k * u') * (s * d) := by rw [pow_succ]; ring
        _ = u * (s * d) := by rw [← hu]
    calc
      u = u * (s * d) ^ m := eq_mul_pow_mul_self_of_pow_eq hk hu m
      _ = (u * (s * d)) * (s * d) ^ m := by nth_rw 1 [hbase]
      _ = u * (s * d) ^ (m + 1) := by rw [pow_succ']; ring

private lemma pow_mem_subsemigroup_of_pos {M : Type*} [CommMonoid M] (S : Subsemigroup M)
    {x : M} (hx : x ∈ S) : ∀ {k : ℕ}, 1 ≤ k → x ^ k ∈ S
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => by simpa using hx
  | k + 2, _ => by rw [pow_succ]; exact S.mul_mem (pow_mem_subsemigroup_of_pos S hx (by omega)) hx

/-- For a finite index type $I$ and any nonempty multiplicative subsemigroup $S \le \prod_i R_i$,
$\prod_i R_i$ is uniformly $S$-$\pi$-regular if and only if each $R_i$ is uniformly
$S_i$-$\pi$-regular for $S_i = \pi_i(S)$. -/
theorem isUniformlySPiRegular_pi_iff_of_finite {I : Type*} [Finite I] {R : I → Type*}
    [∀ i, CommRing (R i)] (S : Subsemigroup (∀ i, R i))
    (hsne : (S : Set (∀ i, R i)).Nonempty) :
    IsUniformlySPiRegular (∀ i, R i) S ↔
      ∀ i, IsUniformlySPiRegular (R i) (S.map (Pi.evalMulHom R i)) := by
  classical
  refine ⟨fun ⟨s, hs, h⟩ i ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨s i, Subsemigroup.mem_map_of_mem _ hs, fun x ↦ ?_⟩
    obtain ⟨b, n, hn, hb⟩ := (mem_fixedSPiRegularSet_iff).mp (h (Function.update 0 i x))
    exact (mem_fixedSPiRegularSet_iff).mpr ⟨b i, n, hn, by simpa [Pi.pow_apply] using congrFun hb i⟩
  · rcases isEmpty_or_nonempty I with hEmp | hNe
    · obtain ⟨s, hs⟩ := hsne
      exact ⟨s, hs, fun a ↦ (mem_fixedSPiRegularSet_iff).mpr ⟨0, 1, le_rfl,
        funext fun i ↦ isEmptyElim i⟩⟩
    · cases nonempty_fintype I
      have ht : ∀ i, ∃ t ∈ S, ∀ x : R i, x ∈ fixedSPiRegularSet (R i) (t i) := fun i ↦ by
        obtain ⟨si, hsi, hUi⟩ := h i
        obtain ⟨ti, hti, rfl⟩ := Subsemigroup.mem_map.mp hsi
        exact ⟨ti, hti, hUi⟩
      choose t ht hUt using ht
      have hk : ∀ i, ∃ k ≥ 1, ∃ d : R i, (t i i) ^ k = (t i i) ^ (k + 1) * d :=
        fun i ↦ exists_pow_eq_pow_succ_mul_of_forall_fixedSPiRegular (hUt i)
      choose k hk_pos d hkd using hk
      let s : ∀ i, R i := ∏ i : I, (t i) ^ (k i)
      have hs : s ∈ S := finset_prod_mem_of_nonempty S Finset.univ_nonempty
        fun i _ ↦ pow_mem_subsemigroup_of_pos S (ht i) (hk_pos i)
      refine ⟨s, hs, fun a ↦ ?_⟩
      choose b n hn hbn using fun i ↦ (mem_fixedSPiRegularSet_iff).mp (hUt i (a i))
      let N : ℕ := Finset.univ.sup n
      have hN_ge : ∀ i : I, n i ≤ N := fun i ↦ Finset.le_sup (Finset.mem_univ i)
      obtain ⟨i₀⟩ := hNe
      have hN_pos : 1 ≤ N := le_trans (hn i₀) (hN_ge i₀)
      let c : ∀ i, R i := fun i ↦
        s i * d i ^ (N - n i + 1) * a i ^ ((N - n i) * (n i - 1)) * b i ^ (N - n i + 1)
      refine (mem_fixedSPiRegularSet_iff).mpr ⟨c, N, hN_pos, funext fun i ↦ ?_⟩
      have hprod : s i = (t i i) ^ (k i) * ∏ j ∈ Finset.univ.erase i, (t j i) ^ (k j) := by
        simpa [s, Finset.prod_apply, Pi.pow_apply] using
          (Finset.mul_prod_erase Finset.univ (fun j ↦ (t j i) ^ (k j)) (Finset.mem_univ i)).symm
      have hs_absorb := eq_mul_pow_mul_self_of_pow_eq (hkd i) hprod (N - n i + 1)
      have hpow_lift := pow_mul_eq_pow_add_mul_pow_of_sPiRegular (hbn i) (N - n i)
      have hN_eq : n i + (N - n i) = N := Nat.add_sub_of_le (hN_ge i)
      have hexp : ((N - n i + 2) * n i + (N - n i)) =
          2 * N + (N - n i) * (n i - 1) := by
        have hni : n i = (n i - 1) + 1 := (Nat.sub_add_cancel (hn i)).symm
        calc
          (N - n i + 2) * n i + (N - n i)
            = (N - n i) * ((n i - 1) + 1) + 2 * n i + (N - n i) := by rw [← hni]; ring
          _ = 2 * (n i + (N - n i)) + (N - n i) * (n i - 1) := by ring
          _ = 2 * N + (N - n i) * (n i - 1) := by rw [hN_eq]
      simp only [Pi.mul_apply, Pi.pow_apply]
      calc
        s i * a i ^ N
          = (s i * (t i i * d i) ^ (N - n i + 1)) * a i ^ (n i + (N - n i)) := by
              rw [← hs_absorb, hN_eq]
        _ = s i * d i ^ (N - n i + 1) * ((t i i) ^ (N - n i + 1) * a i ^ n i) *
              a i ^ (N - n i) := by
              rw [mul_pow, pow_add]; ring
        _ = s i * d i ^ (N - n i + 1) * (a i ^ ((N - n i + 2) * n i) * b i ^ (N - n i + 1)) *
              a i ^ (N - n i) := by rw [hpow_lift]
        _ = s i * d i ^ (N - n i + 1) *
              a i ^ ((N - n i + 2) * n i + (N - n i)) * b i ^ (N - n i + 1) := by
              rw [pow_add]; ring
        _ = a i ^ (2 * N) * c i := by
              rw [hexp, pow_add]; dsimp [c]; ring

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

private lemma zmod3_units_isUniformlySBoolean :
    IsUniformlySBoolean (ZMod 3) (IsUnit.submonoid (ZMod 3)).toSubsemigroup := by
  have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  refine ⟨2, hu2, fun a ha ↦ ?_⟩
  rw [mem_fixedSIdempotentSet_iff]
  rcases zmod3_cases a with rfl | rfl | rfl
  · exact False.elim (ha (by rw [isIdempotentElem_iff]; decide))
  · exact False.elim (ha (by rw [isIdempotentElem_iff]; decide))
  · decide

/-- Counterexample showing uniform $S$-Booleanity fails on direct products: both factors
$\mathbb{Z}/3\mathbb{Z}$ are uniformly $(\mathbb{Z}/3\mathbb{Z})^\times$-Boolean, yet their
product $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ is not uniformly
$S$-Boolean. -/
theorem exists_forall_isUniformlySBoolean_not_prod :
    ∃ (I : Type) (R : I → Type) (_ : ∀ i, CommRing (R i)) (S : ∀ i, Subsemigroup (R i)),
      (∀ i, (1 : R i) ∈ S i) ∧ (∀ i, IsUniformlySBoolean (R i) (S i)) ∧
        ¬ IsUniformlySBoolean (∀ i, R i) (piSubsemigroup S) := by
  let S₃ : Subsemigroup (ZMod 3) := (IsUnit.submonoid (ZMod 3)).toSubsemigroup
  refine ⟨Fin 2, fun _ ↦ ZMod 3, inferInstance, fun _ ↦ S₃, fun _ ↦ isUnit_one,
    fun _ ↦ zmod3_units_isUniformlySBoolean, ?_⟩
  rintro ⟨s, _, h⟩
  have h0 : s * ![2, 0] = (![2, 0] : Fin 2 → ZMod 3) ^ 2 :=
    (mem_fixedSIdempotentSet_iff).mp (h ![2, 0] fun hid ↦ by
      have := congrFun hid.eq 0
      revert this; decide)
  have h1 : s * ![0, 2] = (![0, 2] : Fin 2 → ZMod 3) ^ 2 :=
    (mem_fixedSIdempotentSet_iff).mp (h ![0, 2] fun hid ↦ by
      have := congrFun hid.eq 1
      revert this; decide)
  have hs0_eq : s 0 = 2 := by
    have hc := congrFun h0 0
    simp only [Pi.mul_apply, Pi.pow_apply] at hc
    change s 0 * 2 = 2 ^ 2 at hc
    rcases zmod3_cases (s 0) with hs0 | hs0 | hs0 <;> rw [hs0] at hc
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact hs0
  have hs1_eq : s 1 = 2 := by
    have hc := congrFun h1 1
    simp only [Pi.mul_apply, Pi.pow_apply] at hc
    change s 1 * 2 = 2 ^ 2 at hc
    rcases zmod3_cases (s 1) with hs1 | hs1 | hs1 <;> rw [hs1] at hc
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact hs1
  have h2 : s * ![2, 1] = (![2, 1] : Fin 2 → ZMod 3) ^ 2 :=
    (mem_fixedSIdempotentSet_iff).mp (h ![2, 1] fun hid ↦ by
      have := congrFun hid.eq 0
      revert this; decide)
  have hc := congrFun h2 1
  rw [Pi.mul_apply, Pi.pow_apply, hs1_eq] at hc
  revert hc; decide

private lemma zmod3_diag_proj_isSBoolean (i : Fin 2) :
    let S : Subsemigroup (Fin 2 → ZMod 3) :=
      { carrier := {s | s 0 = s 1 ∧ s 0 ≠ 0}
        mul_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], mul_ne_zero ha.2 hb.2⟩ }
    IsSBoolean (ZMod 3) (S.map (Pi.evalMulHom (fun _ : Fin 2 ↦ ZMod 3) i)) := by
  intro S a
  fin_cases a
  · exact ⟨1, Subsemigroup.mem_map.mpr ⟨fun _ ↦ 1, ⟨rfl, by decide⟩, rfl⟩, by decide⟩
  · exact ⟨1, Subsemigroup.mem_map.mpr ⟨fun _ ↦ 1, ⟨rfl, by decide⟩, rfl⟩, by decide⟩
  · exact ⟨2, Subsemigroup.mem_map.mpr ⟨fun _ ↦ 2, ⟨rfl, by decide⟩, rfl⟩, by decide⟩

/-- Counterexample showing non-uniform $S$-Booleanity fails on direct products for a general
subsemigroup $S$: on $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ with diagonal
$S = \{(1, 1), (2, 2)\}$, both projections $S_i = \{1, 2\}$ make $\mathbb{Z}/3\mathbb{Z}$
$S_i$-Boolean, yet $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ is not $S$-Boolean. -/
theorem exists_forall_isSBoolean_not_prod_general_S :
    ∃ (I : Type) (R : I → Type) (_ : ∀ i, CommRing (R i)) (S : Subsemigroup (∀ i, R i)),
      (1 : ∀ i, R i) ∈ S ∧ (0 : ∀ i, R i) ∉ S ∧
        (∀ i, IsSBoolean (R i) (S.map (Pi.evalMulHom R i))) ∧
          ¬ IsSBoolean (∀ i, R i) S := by
  let S : Subsemigroup (Fin 2 → ZMod 3) :=
    { carrier := {s | s 0 = s 1 ∧ s 0 ≠ 0}
      mul_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], mul_ne_zero ha.2 hb.2⟩ }
  refine ⟨Fin 2, fun _ ↦ ZMod 3, inferInstance, S, ⟨rfl, by decide⟩, fun h0 ↦ h0.2 rfl,
    zmod3_diag_proj_isSBoolean, fun h ↦ ?_⟩
  obtain ⟨s, hs, hsa⟩ := h ![1, 2]
  have h0 := congrFun hsa 0
  have h1 := congrFun hsa 1
  simp only [Pi.mul_apply, Pi.pow_apply] at h0 h1
  change s 0 * 1 = 1 ^ 2 at h0
  change s 1 * 2 = 2 ^ 2 at h1
  have h01 : s 0 = s 1 := hs.1
  rcases zmod3_cases (s 0) with hs0 | hs0 | hs0 <;>
    rcases zmod3_cases (s 1) with hs1 | hs1 | hs1 <;>
    simp only [hs0, hs1] at h0 h1 h01 <;>
    first
    | exact absurd h0 (by decide)
    | exact absurd h1 (by decide)
    | exact absurd h01 (by decide)

private lemma zmod4_cofinite_proj_isUniformlySVNR (i : ℕ) :
    let S : Subsemigroup (ℕ → ZMod 4) :=
      { carrier := {s | {k : ℕ | s k ≠ 1}.Finite}
        mul_mem' := fun {a b} ha hb ↦ (ha.union hb).subset fun k hk ↦ by
          by_contra hnot
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
          exact hk (by change a k * b k = 1; rw [hnot.1, hnot.2, mul_one]) }
    IsUniformlySVNR (ZMod 4) (S.map (Pi.evalMulHom (fun _ : ℕ ↦ ZMod 4) i)) := by
  intro S
  have h2S : (2 : ZMod 4) ∈ S.map (Pi.evalMulHom (fun _ : ℕ ↦ ZMod 4) i) := by
    refine Subsemigroup.mem_map.mpr ⟨Function.update 1 i 2, ?_, by simp⟩
    refine (Set.finite_singleton i).subset fun j hj ↦ ?_
    by_contra hji
    exact hj (by simp [Function.update_of_ne hji])
  refine ⟨2, h2S, fun a ↦ (mem_fixedSVNRSet_iff).mpr ?_⟩
  fin_cases a
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩

/-- Counterexample showing uniform $S$-von Neumann regularity fails on an infinite product
$I = \mathbb{N}$ with $R_i = \mathbb{Z}/4\mathbb{Z}$ for a general subsemigroup $S$: taking
$S = \{s : \mathbb{N} \to \mathbb{Z}/4\mathbb{Z} \mid \{i \mid s_i \neq 1\}\text{ finite}\}$,
each factor $\mathbb{Z}/4\mathbb{Z}$ is uniformly $S_i$-von Neumann regular, yet
$\prod_{i \in \mathbb{N}} \mathbb{Z}/4\mathbb{Z}$ is not uniformly $S$-von Neumann regular. -/
theorem exists_forall_isUniformlySVNR_not_pi_infinite :
    ∃ (R : ℕ → Type) (_ : ∀ i, CommRing (R i)) (S : Subsemigroup (∀ i, R i)),
      (1 : ∀ i, R i) ∈ S ∧ (0 : ∀ i, R i) ∉ S ∧
        (∀ i, IsUniformlySVNR (R i) (S.map (Pi.evalMulHom R i))) ∧
          ¬ IsUniformlySVNR (∀ i, R i) S := by
  let S : Subsemigroup (ℕ → ZMod 4) :=
    { carrier := {s | {i : ℕ | s i ≠ 1}.Finite}
      mul_mem' := fun {a b} ha hb ↦ (ha.union hb).subset fun i hi ↦ by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
        exact hi (by change a i * b i = 1; rw [hnot.1, hnot.2, mul_one]) }
  have h1S : (1 : ℕ → ZMod 4) ∈ S := by change {i : ℕ | (1 : ZMod 4) ≠ 1}.Finite; simp
  have h0S : (0 : ℕ → ZMod 4) ∉ S := fun h0 ↦
    Set.infinite_univ (h0.subset fun _ _ ↦ (by decide : (0 : ZMod 4) ≠ 1))
  refine ⟨fun _ ↦ ZMod 4, inferInstance, S, h1S, h0S, zmod4_cofinite_proj_isUniformlySVNR, ?_⟩
  rintro ⟨s, hs, h⟩
  obtain ⟨i₀, hi₀⟩ := (Set.infinite_univ.sdiff hs).nonempty
  have hs_eq : s i₀ = 1 := by by_contra hne; exact hi₀.2 hne
  obtain ⟨b, hb⟩ := (mem_fixedSVNRSet_iff).mp (h fun _ ↦ 2)
  have hc := congrFun hb i₀
  simp only [Pi.mul_apply, Pi.pow_apply] at hc
  rw [hs_eq, one_mul, show (2 : ZMod 4) ^ 2 = 0 by decide, zero_mul] at hc
  exact (by decide : (2 : ZMod 4) ≠ 0) hc

end DirectProducts

/-! ### 6. Uniformly $S$-$\pi$-Regular Product Examples and $S$-Artinian Rings -/

section ProductExamplesAndSArtinian

/-- General product construction: if $R'$ is $\pi$-regular and $1 \in S'$, then
$R' \times R''$ is uniformly $(S' \times \{0\})$-$\pi$-regular with respect to $(1, 0)$. -/
theorem prodZeroSubsemigroup_isUniformlySPiRegularWith {R' R'' : Type*}
    [CommRing R'] [CommRing R''] (hR' : IsPiRegularRing R')
    {S' : Subsemigroup R'} (h1 : (1 : R') ∈ S') :
    IsUniformlySPiRegularWith (R' × R'') (prodZeroSubsemigroup S') (1, 0) := by
  refine ⟨(mem_prodZeroSubsemigroup_iff).mpr ⟨h1, rfl⟩, fun ⟨a, b⟩ ↦ ?_⟩
  obtain ⟨x, n, hn, hx⟩ := isPiRegularRing_iff.mp hR' a
  refine (mem_fixedSPiRegularSet_iff).mpr ⟨(x, 0), n, hn, ?_⟩
  ext
  · simpa [Prod.pow_def] using hx
  · simp [Prod.pow_def]

/-- If $R''$ is not $\pi$-regular, then $R' \times R''$ is not $\pi$-regular. -/
theorem prodZeroSubsemigroup_not_isPiRegularRing {R' R'' : Type*}
    [CommRing R'] [CommRing R''] (hR'' : ¬ IsPiRegularRing R'') :
    ¬ IsPiRegularRing (R' × R'') := by
  rw [isPiRegularRing_iff] at hR'' ⊢
  intro h; apply hR''; intro b
  obtain ⟨c, n, hn, hc⟩ := h (0, b)
  exact ⟨c.2, n, hn, by simpa [Prod.pow_def] using congrArg Prod.snd hc⟩

/-- $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$ is uniformly $S$-$\pi$-regular with respect to
$(1, 0)$ for $S = (\mathbb{Z}/2\mathbb{Z}) \times \{0\}$, yet not $\pi$-regular. -/
theorem exmp37_zmod2_prod_int :
    let S := prodZeroSubsemigroup (⊤ : Submonoid (ZMod 2)).toSubsemigroup (R'' := ℤ)
    IsUniformlySPiRegularWith (ZMod 2 × ℤ) S (1, 0) ∧
      IsUniformlySPiRegular (ZMod 2 × ℤ) S ∧ ¬ IsPiRegularRing (ZMod 2 × ℤ) := by
  intro S
  have hZ2 : IsPiRegularRing (ZMod 2) := IsPiRegularRing.of_finite
  have hZ : ¬ IsPiRegularRing ℤ := by
    rw [isPiRegularRing_iff]
    exact fun h ↦ int_not_piRegular fun a ↦ let ⟨b, n, hn, hb⟩ := h a; ⟨n, hn, b, hb⟩
  have hW : IsUniformlySPiRegularWith (ZMod 2 × ℤ) S (1, 0) :=
    prodZeroSubsemigroup_isUniformlySPiRegularWith hZ2 (Submonoid.one_mem _)
  exact ⟨hW, ⟨(1, 0), hW⟩, prodZeroSubsemigroup_not_isPiRegularRing hZ⟩

/-- General product construction: if $R'$ and $R''$ are $\pi$-regular and $S' \le R'$ is a
submonoid, then $R' \times R''$ is uniformly $(S' \times \mathrm{u}(R''))$-$\pi$-regular with
respect to $(1, 1)$. -/
theorem prodUnitsSubmonoid_isUniformlySPiRegularWith {R' R'' : Type*}
    [CommRing R'] [CommRing R''] (hR' : IsPiRegularRing R') (hR'' : IsPiRegularRing R'')
    (S' : Submonoid R') :
    IsUniformlySPiRegularWith (R' × R'') (prodUnitsSubmonoid S').toSubsemigroup (1, 1) := by
  have hprod : IsPiRegularRing (R' × R'') := by
    rw [isPiRegularRing_iff_isStronglyPiRegular] at hR' hR'' ⊢
    exact Prod.instIsStronglyPiRegular
  exact hprod.isUniformlySPiRegularWith (prodUnitsSubmonoid S').one_mem

/-- If $R''$ is not von Neumann regular and $S' \le R'$ is a submonoid, then $R' \times R''$ is
not uniformly $(S' \times \mathrm{u}(R''))$-von Neumann regular. -/
theorem prodUnitsSubmonoid_not_isUniformlySVNR {R' R'' : Type*}
    [CommRing R'] [CommRing R''] (hvnr : ¬ Ring.IsVonNeumannRegular R'')
    (S' : Submonoid R') :
    ¬ IsUniformlySVNR (R' × R'') (prodUnitsSubmonoid S').toSubsemigroup := by
  rintro ⟨s, hs, h⟩
  obtain ⟨_, hu⟩ := (mem_prodUnitsSubmonoid_iff).mp hs
  obtain ⟨u, hu_eq⟩ := hu
  apply hvnr
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨b, hb⟩ := (mem_fixedSVNRSet_iff).mp (h (0, y))
  have hy : s.2 * y = y ^ 2 * b.2 := by simpa [Prod.pow_def] using congrArg Prod.snd hb
  rw [← hu_eq] at hy
  refine ⟨b.2 * ↑u⁻¹, ?_⟩
  calc
    y * (b.2 * ↑u⁻¹) * y = (y ^ 2 * b.2) * ↑u⁻¹ := by ring
    _ = (↑u * y) * ↑u⁻¹ := by rw [← hy]
    _ = y := by simp [mul_comm]

/-- $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ is uniformly $S$-$\pi$-regular with
respect to $(1, 1)$ for $S = (\mathbb{Z}/2\mathbb{Z}) \times \mathrm{u}(\mathbb{Z}/4\mathbb{Z})$,
yet not uniformly $S$-von Neumann regular. -/
theorem exmp38_zmod2_prod_zmod4 :
    let S := (prodUnitsSubmonoid (⊤ : Submonoid (ZMod 2)) (R'' := ZMod 4)).toSubsemigroup
    IsUniformlySPiRegularWith (ZMod 2 × ZMod 4) S (1, 1) ∧
      IsUniformlySPiRegular (ZMod 2 × ZMod 4) S ∧
      ¬ IsUniformlySVNR (ZMod 2 × ZMod 4) S := by
  intro S
  have hZ2 : IsPiRegularRing (ZMod 2) := IsPiRegularRing.of_finite
  have hZ4 : IsPiRegularRing (ZMod 4) := IsPiRegularRing.of_finite
  have hW : IsUniformlySPiRegularWith (ZMod 2 × ZMod 4) S (1, 1) :=
    prodUnitsSubmonoid_isUniformlySPiRegularWith hZ2 hZ4 ⊤
  exact ⟨hW, ⟨(1, 1), hW⟩,
    prodUnitsSubmonoid_not_isUniformlySVNR zmod_four_not_isVonNeumannRegular ⊤⟩

section SArtinian

variable {R : Type*} [CommRing R]

variable (R) in
/-- A commutative ring $R$ is *$S$-Artinian* if every descending sequence of ideals of $R$ is
$S$-stationary: there exist $k \ge 1$ and $s \in S$ such that $s I_k \subseteq I_n$ for all
$n \ge k$. -/
@[expose, nolint defsWithUnderscore] def IsSArtinian (S : Subsemigroup R) : Prop :=
  ∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∃ s ∈ S, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n

variable (R) in
/-- Definitional unfolding of `IsSArtinian`. -/
theorem isSArtinian_def (S : Subsemigroup R) :
    IsSArtinian R S =
      (∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∃ s ∈ S, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n) :=
  rfl

@[grind =]
theorem isSArtinian_iff {S : Subsemigroup R} :
    IsSArtinian R S ↔
      ∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∃ s ∈ S, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n :=
  Iff.rfl

variable (R) in
/-- A commutative ring $R$ is *uniformly $S$-Artinian with respect to $s$* if $s \in S$ and every
descending sequence of ideals of $R$ is $S$-stationary with respect to $s$. -/
@[expose, nolint defsWithUnderscore]
def IsUniformlySArtinianWith (S : Subsemigroup R) (s : R) : Prop :=
  s ∈ S ∧ ∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n

variable (R) in
/-- Definitional unfolding of `IsUniformlySArtinianWith`. -/
theorem isUniformlySArtinianWith_def (S : Subsemigroup R) (s : R) :
    IsUniformlySArtinianWith R S s =
      (s ∈ S ∧ ∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n) :=
  rfl

@[grind =]
theorem isUniformlySArtinianWith_iff {S : Subsemigroup R} {s : R} :
    IsUniformlySArtinianWith R S s ↔
      s ∈ S ∧ ∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n :=
  Iff.rfl

variable (R) in
/-- A commutative ring $R$ is *uniformly $S$-Artinian* if there exists $s \in S$ such that every
descending sequence of ideals of $R$ is $S$-stationary with respect to $s$. -/
@[expose, nolint defsWithUnderscore] def IsUniformlySArtinian (S : Subsemigroup R) : Prop :=
  ∃ s ∈ S, ∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n

variable (R) in
/-- Definitional unfolding of `IsUniformlySArtinian`. -/
theorem isUniformlySArtinian_def (S : Subsemigroup R) :
    IsUniformlySArtinian R S =
      (∃ s ∈ S, ∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n) :=
  rfl

@[grind =]
theorem isUniformlySArtinian_iff {S : Subsemigroup R} :
    IsUniformlySArtinian R S ↔
      ∃ s ∈ S, ∀ I : ℕ → Ideal R, Antitone I → ∃ k ≥ 1, ∀ n ≥ k, ∀ x ∈ I k, s * x ∈ I n :=
  Iff.rfl

/-- Every uniformly $S$-Artinian ring is $S$-Artinian. -/
theorem IsUniformlySArtinian.isSArtinian {S : Subsemigroup R}
    (h : IsUniformlySArtinian R S) : IsSArtinian R S :=
  let ⟨s, hs, hI⟩ := h
  fun I hAnti ↦ let ⟨k, hk, hstab⟩ := hI I hAnti; ⟨k, hk, s, hs, hstab⟩

private lemma antitone_ideal_span_pow (r : R) :
    Antitone (fun n : ℕ ↦ Ideal.span ({r ^ n} : Set R)) := by
  intro m n hmn
  rw [Ideal.span_singleton_le_iff_mem]
  have hpow : r ^ n = r ^ (n - m) * r ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
  rw [hpow]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- If $R$ is $S$-Artinian, then every element of $R$ is $S$-$\pi$-regular. -/
theorem IsSArtinian.forall_isSPiRegular {S : Subsemigroup R}
    (h : IsSArtinian R S) : ∀ r : R, IsSPiRegular S r := by
  intro r
  obtain ⟨k, hk, s, hs, hstab⟩ := h _ (antitone_ideal_span_pow r)
  have hmem : s * r ^ k ∈ Ideal.span ({r ^ (2 * k)} : Set R) :=
    hstab (2 * k) (by omega) (r ^ k) (Ideal.subset_span rfl)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨s, hs, b, k, hk, by rw [← hb, mul_comm]⟩

/-- If $R$ is $S$-Artinian for a submonoid $S \le R$, then the localization $R_S$ is $\pi$-regular.
-/
theorem IsSArtinian.isPiRegularRing_localization {S : Submonoid R}
    (h : IsSArtinian R S.toSubsemigroup) : IsPiRegularRing (Localization S) :=
  (forall_isSPiRegular_iff_isPiRegularRing_localization S).mp h.forall_isSPiRegular

/-- Any ring uniformly $S$-Artinian with respect to $s$ is uniformly $S$-$\pi$-regular with
respect to $s$. -/
theorem IsUniformlySArtinianWith.isUniformlySPiRegularWith {S : Subsemigroup R} {s : R}
    (h : IsUniformlySArtinianWith R S s) : IsUniformlySPiRegularWith R S s := by
  refine ⟨h.1, fun r ↦ ?_⟩
  obtain ⟨k, hk, hstab⟩ := h.2 _ (antitone_ideal_span_pow r)
  have hmem : s * r ^ k ∈ Ideal.span ({r ^ (2 * k)} : Set R) :=
    hstab (2 * k) (by omega) (r ^ k) (Ideal.subset_span rfl)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  exact (mem_fixedSPiRegularSet_iff).mpr ⟨b, k, hk, by rw [← hb, mul_comm]⟩

/-- Any uniformly $S$-Artinian ring is uniformly $S$-$\pi$-regular. -/
theorem IsUniformlySArtinian.isUniformlySPiRegular {S : Subsemigroup R}
    (h : IsUniformlySArtinian R S) : IsUniformlySPiRegular R S :=
  let ⟨_, hs⟩ := h
  ⟨_, IsUniformlySArtinianWith.isUniformlySPiRegularWith hs⟩

end SArtinian

/-- Counterexample showing that a uniformly $S$-$\pi$-regular ring need not be $S$-Artinian: the
infinite product $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$ with $S = \{1\}$ is Boolean (hence
uniformly $S$-$\pi$-regular), yet not $S$-Artinian (and hence not uniformly $S$-Artinian). -/
theorem exists_isUniformlySPiRegular_not_isSArtinian :
    let R := ℕ → ZMod 2
    let S : Subsemigroup R := (⊥ : Submonoid R).toSubsemigroup
    IsUniformlySPiRegular R S ∧ ¬ IsSArtinian R S ∧ ¬ IsUniformlySArtinian R S := by
  intro R S
  have hB : IsBooleanRing R := fun f ↦ funext fun n ↦ by
    change f n * f n = f n
    have : ∀ u : ZMod 2, u * u = u := by decide
    exact this (f n)
  have hSPi : IsUniformlySPiRegular R S :=
    (IsUniformlySBoolean.of_isBooleanRing hB ⟨1, Submonoid.one_mem _⟩).isUniformlySPiRegular
  have hNot : ¬ IsSArtinian R S := by
    intro hA
    let I : ℕ → Ideal R := fun n ↦
      { carrier := {f : R | ∀ m < n, f m = 0}
        add_mem' := fun {f g} hf hg m hm ↦ by
          change f m + g m = 0; rw [hf m hm, hg m hm, add_zero]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun r {f} hf m hm ↦ by
          change r m * f m = 0; rw [hf m hm, mul_zero] }
    have hAnti : Antitone I := fun m n hmn f hf k hk ↦ hf k (lt_of_lt_of_le hk hmn)
    obtain ⟨k, _, s, hs, hstab⟩ := hA I hAnti
    have hs1 : s = 1 := hs
    subst hs1
    let f : R := fun m ↦ if m < k then 0 else 1
    have hf : f ∈ I k := fun m hm ↦ by simp [f, hm]
    have hmem : (1 : R) * f ∈ I (k + 1) := hstab (k + 1) (Nat.le_succ k) f hf
    have hk0 : ((1 : R) * f) k = 0 := hmem k (Nat.lt_succ_self k)
    change (1 : ZMod 2) * f k = 0 at hk0
    simp only [one_mul, f, lt_self_iff_false, ↓reduceIte] at hk0
    revert hk0; decide
  exact ⟨hSPi, hNot, fun hU ↦ hNot hU.isSArtinian⟩

end ProductExamplesAndSArtinian

end Papers.arxiv_2603_18890
