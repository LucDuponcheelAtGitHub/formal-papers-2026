module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaehwan Kim, "Three-sign cancellation hypernumber systems and associator curvature",
arXiv:2602.21207 (v1), https://arxiv.org/abs/2602.21207. Original paper copyright (c) 2026
Jaehwan Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2602_21207.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Signs, Real Cancellation Mass, Hyperstructures, and the Sign Hyperfield

This module formalizes Section 2 (preliminaries and hyperstructure background) and the real
cancellation mass identities from Section 6.1 of Jaehwan Kim, *Three-sign cancellation hypernumber
systems and associator curvature* (`arXiv:2602.21207v1`).

## Main declarations

- **Sign alphabets (`def:basic-signs`)**:
  - `Papers.«arxiv-2602.21207».NonzeroSign.toSign4_def`,
    `Papers.«arxiv-2602.21207».NonzeroSign.toSign4_injective`: API lemmas for the canonical
    embedding of `{+, -, Λ}` into `Sign4`.
- **Real cancellation mass (`def:basic-C`, `lem:basic-C`, `def:cancellation-mass`, `lem:C-basic`,
  `lem:C-cocycle`)**:
  - `Papers.«arxiv-2602.21207».cancellationMass_def`,
    `Papers.«arxiv-2602.21207».cancellationMass_comm`,
    `Papers.«arxiv-2602.21207».cancellationMass_smul`,
    `Papers.«arxiv-2602.21207».cancellationMass_eq_zero_iff`,
    `Papers.«arxiv-2602.21207».cancellationMass_zero_left`,
    `Papers.«arxiv-2602.21207».cancellationMass_zero_right`,
    `Papers.«arxiv-2602.21207».cancellationMass_neg_right`,
    `Papers.«arxiv-2602.21207».cancellationMass_cocycle`.
- **Hyperoperations and canonical hypergroups (`def:hyperoperation`–`thm:group-hypergroup`)**:
  - `Papers.«arxiv-2602.21207».isAssocAt_def`, `Papers.«arxiv-2602.21207».isAssocAt_iff`,
    `Papers.«arxiv-2602.21207».isAssoc_iff_forall_isAssocAt`,
    `Papers.«arxiv-2602.21207».IsAssocAt.rev_iff`, `Papers.«arxiv-2602.21207».IsAssocAt.rev`.
  - `Papers.«arxiv-2602.21207».canonicalHypergroup_existsUnique_neg`,
    `Papers.«arxiv-2602.21207».canonicalHypergroup_mem_hadd_iff_rev`,
    `Papers.«arxiv-2602.21207».group_hypergroup_isCanonical`.
- **Hyperrings, hyperfields, and the sign hyperfield (`def:hyperfield`–`lem:sign-map`)**:
  - `Papers.«arxiv-2602.21207».IsHyperfield.toIsHyperring`,
    `Papers.«arxiv-2602.21207».instIsHyperfieldOfKrasnerHyperfield`,
    `Papers.«arxiv-2602.21207».instIsHyperfieldDiscreteHyper`,
    `Papers.«arxiv-2602.21207».exists_isHyperring_and_isHyperfield`.
  - Reuses canonical `SignHyperfield` from `PaperLib.Algebra.Hyperstructure.Multiring`, with
    normalization `Papers.«arxiv-2602.21207».SignHyperfield.negOne_eq` (`negOne_eq`),
    embedding `Papers.«arxiv-2602.21207».SignHyperfield.toSign4`, real sign maps
    `Papers.«arxiv-2602.21207».realSign` and `Papers.«arxiv-2602.21207».realSign4`,
    `Papers.«arxiv-2602.21207».realSign_add_mem`, and
    `Papers.«arxiv-2602.21207».realSignInclHom`.

## Source correspondence

Mapping against `main_submission_v2.tex`:

- `\label{def:basic-R}`: standard Mathlib `ℝ`, `0 < x`, `0 ≤ x`, and `abs` (`|·|`).
- `\label{def:basic-signs}`: `NonzeroSign`, `Sign4`, `NonzeroSign.toSign4`.
- `\label{def:basic-real-sign}`: `realSign`, `realSign4`.
- `\label{lem:basic-abs}`: standard Mathlib `abs_nonneg`, `abs_eq_zero`, `abs_mul`, and
  `abs_add_le`.
- `\label{def:basic-C}`, `\label{def:cancellation-mass}`: `cancellationMass`.
- `\label{lem:basic-C}`, `\label{lem:C-basic}`: `cancellationMass_nonneg`,
  `cancellationMass_comm`, `cancellationMass_smul`, `cancellationMass_eq_zero_iff`,
  `cancellationMass_neg_right`.
- `\label{lem:C-cocycle}`: `cancellationMass_cocycle`.
- `\label{def:hyperoperation}`, `\label{def:comm-hypermagma}`, `\label{def:neutral-inverse}`,
  `\label{def:canonical-hypergroup}`: `HyperAdd`, `Hyperop.IsTotal`, `Hyperop.IsComm`,
  `Hyperop.IsScalarId`, `AddCanonicalHypergroup`, `canonicalHypergroup_existsUnique_neg`,
  `canonicalHypergroup_mem_hadd_iff_rev`.
- `\label{def:assoc-hyper}`: `IsAssocAt`, `Hyperop.IsAssoc`, `isAssoc_iff_forall_isAssocAt`,
  `IsAssocAt.rev_iff`.
- `\label{thm:group-hypergroup}`: `group_hypergroup_isCanonical`.
- `\label{ex:sign-hyperfield}`, `\label{def:sign-hyperfield}`, `\label{prop:sign-hyperfield}`:
  `SignHyperfield`, `SignHyperfield.isHyperfield`.
- `\label{def:hyperfield}`, `\label{ex:field-as-hyperfield}`: `IsHyperring`, `IsHyperfield`,
  `instIsHyperfieldDiscreteHyper`, `exists_isHyperring_and_isHyperfield`.
- `\label{lem:sign-map}`: `realSign_add_mem`, `realSignInclHom`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_21207

/-! ### 1. Sign Alphabet Embedding API -/

namespace NonzeroSign

/-- Definitional characterization of `NonzeroSign.toSign4`. -/
lemma toSign4_def (σ : NonzeroSign) :
    σ.toSign4 = NonzeroSign.casesOn σ .pos .neg .lambda := by
  cases σ <;> rfl

/-- Evaluation of `toSign4` at `.pos`. -/
@[simp, grind =] theorem toSign4_pos : NonzeroSign.pos.toSign4 = .pos := rfl

/-- Evaluation of `toSign4` at `.neg`. -/
@[simp, grind =] theorem toSign4_neg : NonzeroSign.neg.toSign4 = .neg := rfl

/-- Evaluation of `toSign4` at `.lambda`. -/
@[simp, grind =] theorem toSign4_lambda : NonzeroSign.lambda.toSign4 = .lambda := rfl

/-- No nonzero sign maps to `Sign4.zero`. -/
@[simp] theorem toSign4_ne_zero (σ : NonzeroSign) : σ.toSign4 ≠ 0 := by
  cases σ <;> decide

/-- Injectivity of `NonzeroSign.toSign4`. -/
theorem toSign4_injective : Function.Injective toSign4 := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Equality characterization for `NonzeroSign.toSign4`. -/
@[simp, grind =] theorem toSign4_inj {a b : NonzeroSign} : a.toSign4 = b.toSign4 ↔ a = b :=
  toSign4_injective.eq_iff

end NonzeroSign

/-! ### 2. Real Cancellation Mass -/

/-- Definitional unfolding of `cancellationMass`. -/
lemma cancellationMass_def (r₁ r₂ : ℝ) :
    cancellationMass r₁ r₂ = |r₁| + |r₂| - |r₁ + r₂| := rfl

/-- Cancellation mass is symmetric in its two arguments. -/
theorem cancellationMass_comm (r₁ r₂ : ℝ) :
    cancellationMass r₁ r₂ = cancellationMass r₂ r₁ := by
  simp only [cancellationMass_def, add_comm]

/-- Cancellation mass is homogeneous with respect to scaling by `|t|`. -/
theorem cancellationMass_smul (t r₁ r₂ : ℝ) :
    cancellationMass (t * r₁) (t * r₂) = |t| * cancellationMass r₁ r₂ := by
  simp only [cancellationMass_def, ← mul_add, abs_mul]
  ring

/-- Cancellation mass vanishes when the first argument is zero. -/
@[simp, grind =] theorem cancellationMass_zero_left (r : ℝ) : cancellationMass 0 r = 0 := by
  simp [cancellationMass_def]

/-- Cancellation mass vanishes when the second argument is zero. -/
@[simp, grind =] theorem cancellationMass_zero_right (r : ℝ) : cancellationMass r 0 = 0 := by
  simp [cancellationMass_def]

/-- Cancellation mass of a real number with itself vanishes. -/
@[simp, grind =] theorem cancellationMass_self (r : ℝ) : cancellationMass r r = 0 := by
  simp only [cancellationMass_def, ← two_mul, abs_mul, Nat.abs_ofNat]
  ring

/-- Cancellation mass vanishes if and only if one summand is zero or both summands have the same
strict sign. -/
theorem cancellationMass_eq_zero_iff {r₁ r₂ : ℝ} :
    cancellationMass r₁ r₂ = 0 ↔
      r₁ = 0 ∨ r₂ = 0 ∨ (0 < r₁ ∧ 0 < r₂) ∨ (r₁ < 0 ∧ r₂ < 0) := by
  rw [cancellationMass_def, sub_eq_zero]
  rcases lt_trichotomy r₁ 0 with hr₁ | rfl | hr₁ <;>
    rcases lt_trichotomy r₂ 0 with hr₂ | rfl | hr₂
  · have hsum : r₁ + r₂ < 0 := add_neg hr₁ hr₂
    simp only [abs_of_neg hr₁, abs_of_neg hr₂, abs_of_neg hsum, hr₁, hr₂, and_self, or_true,
      iff_true]
    ring
  · simp
  · have hlt : r₁ < 0 := hr₁
    have hgt : 0 < r₂ := hr₂
    simp only [hlt.ne, hgt.ne', not_lt_of_gt hgt, and_false, not_lt_of_gt hlt,
      false_and, or_self, iff_false]
    intro h
    rcases le_total 0 (r₁ + r₂) with hsum | hsum
    · rw [abs_of_neg hlt, abs_of_pos hgt, abs_of_nonneg hsum] at h
      linarith
    · rw [abs_of_neg hlt, abs_of_pos hgt, abs_of_nonpos hsum] at h
      linarith
  · simp
  · simp
  · simp
  · have hgt : 0 < r₁ := hr₁
    have hlt : r₂ < 0 := hr₂
    simp only [hgt.ne', hlt.ne, not_lt_of_gt hgt, and_false, not_lt_of_gt hlt,
      false_and, or_self, iff_false]
    intro h
    rcases le_total 0 (r₁ + r₂) with hsum | hsum
    · rw [abs_of_pos hgt, abs_of_neg hlt, abs_of_nonneg hsum] at h
      linarith
    · rw [abs_of_pos hgt, abs_of_neg hlt, abs_of_nonpos hsum] at h
      linarith
  · simp
  · have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
    simp only [abs_of_pos hr₁, abs_of_pos hr₂, abs_of_pos hsum, hr₁, hr₂, and_self, true_or,
      or_true]

/-- Opposite-sign cancellation mass formulas for nonnegative `a` and `b`:
`C(a, -b) = a + b - |a - b| = 2 * min a b`. -/
theorem cancellationMass_neg_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cancellationMass a (-b) = a + b - |a - b| ∧ cancellationMass a (-b) = 2 * min a b := by
  have h1 : cancellationMass a (-b) = a + b - |a - b| := by
    rw [cancellationMass_def, abs_of_nonneg ha, abs_neg, abs_of_nonneg hb, ← sub_eq_add_neg]
  refine ⟨h1, ?_⟩
  rw [h1]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]
    ring

/-- Cocycle identity `C(x, y) + C(x + y, z) = C(y, z) + C(x, y + z)` for real cancellation
mass. -/
theorem cancellationMass_cocycle (x y z : ℝ) :
    cancellationMass x y + cancellationMass (x + y) z =
      cancellationMass y z + cancellationMass x (y + z) := by
  simp only [cancellationMass_def, add_assoc]
  ring

/-! ### 3. Hyperoperation Associativity at a Triple and Canonical Hypergroups -/

section Hypergroups

/-- Definitional unfolding of `IsAssocAt`. -/
lemma isAssocAt_def {H : Type*} [HyperAdd H] (x y z : H) :
    IsAssocAt x y z = (haddRight (HyperAdd.hadd x y) z = haddLeft x (HyperAdd.hadd y z)) := rfl

/-- Membership-free characterization of `IsAssocAt`. -/
@[simp, grind =] theorem isAssocAt_iff {H : Type*} [HyperAdd H] {x y z : H} :
    IsAssocAt x y z ↔ haddRight (HyperAdd.hadd x y) z = haddLeft x (HyperAdd.hadd y z) :=
  Iff.rfl

/-- Global hyperoperation associativity holds if and only if every triple is associative. -/
theorem isAssoc_iff_forall_isAssocAt {H : Type*} [HyperAdd H] :
    Hyperop.IsAssoc (HyperAdd.hadd (H := H)) ↔ ∀ x y z : H, IsAssocAt x y z := by
  simp only [Hyperop.isAssoc_iff, isAssocAt_iff, haddRight_def, haddLeft_def]

private lemma haddRight_eq_haddLeft_of_comm {H : Type*} [HyperAdd H]
    (hcomm : ∀ a b : H, HyperAdd.hadd a b = HyperAdd.hadd b a) (A : Set H) (x : H) :
    haddRight A x = haddLeft x A := by
  ext w
  simp only [mem_haddRight_iff, mem_haddLeft_iff]
  constructor
  · rintro ⟨a, ha, hwa⟩
    exact ⟨a, ha, hcomm a x ▸ hwa⟩
  · rintro ⟨a, ha, hwa⟩
    exact ⟨a, ha, hcomm x a ▸ hwa⟩

/-- Reversal symmetry of `IsAssocAt` under a commutative hyperaddition:
`IsAssocAt x y z ↔ IsAssocAt z y x`. -/
theorem IsAssocAt.rev_iff {H : Type*} [HyperAdd H]
    (hcomm : ∀ a b : H, HyperAdd.hadd a b = HyperAdd.hadd b a) {x y z : H} :
    IsAssocAt x y z ↔ IsAssocAt z y x := by
  simp only [isAssocAt_iff]
  rw [haddRight_eq_haddLeft_of_comm hcomm (HyperAdd.hadd x y) z, hcomm x y, hcomm y z,
    ← haddRight_eq_haddLeft_of_comm hcomm (HyperAdd.hadd z y) x]
  exact eq_comm

/-- Reversal of `IsAssocAt` under a commutative hyperaddition. -/
theorem IsAssocAt.rev {H : Type*} [HyperAdd H] {x y z : H} (h : IsAssocAt x y z)
    (hcomm : ∀ a b : H, HyperAdd.hadd a b = HyperAdd.hadd b a) : IsAssocAt z y x :=
  (IsAssocAt.rev_iff hcomm).mp h

/-- Every element in a canonical hypergroup has a unique additive inverse. -/
theorem canonicalHypergroup_existsUnique_neg {H : Type*} [AddCanonicalHypergroup H] :
    ∀ x : H, ∃! y : H, (0 : H) ∈ HyperAdd.hadd x y :=
  fun x ↦ ⟨-x, Polygroup.zero_mem_hadd_neg x, fun _ hy ↦ Polygroup.zero_mem_hadd_iff.mp hy⟩

/-- Reversibility in a canonical hypergroup: `x ∈ y + z ↔ z ∈ x + (-y)`. -/
theorem canonicalHypergroup_mem_hadd_iff_rev {H : Type*} [AddCanonicalHypergroup H]
    {x y z : H} : x ∈ HyperAdd.hadd y z ↔ z ∈ HyperAdd.hadd x (-y) := by
  constructor
  · intro h
    rw [AddCanonicalHypergroup.hadd_comm x (-y)]
    exact (Polygroup.mem_hadd_rev h).2
  · intro h
    rw [AddCanonicalHypergroup.hadd_comm y z]
    simpa only [neg_neg] using (Polygroup.mem_hadd_rev h).1

/-- Every abelian group `G` yields a canonical commutative hypergroup on `DiscreteHyper G` via
singleton hyperaddition. -/
theorem group_hypergroup_isCanonical (G : Type*) [AddCommGroup G] :
    Nonempty (AddCanonicalHypergroup (DiscreteHyper G)) :=
  ⟨DiscreteHyper.instCanonicalHypergroup⟩

end Hypergroups

/-! ### 4. Hyperrings, Hyperfields, and the Canonical Sign Hyperfield -/

/-- Every hyperfield is a hyperring. -/
instance (priority := 100) IsHyperfield.toIsHyperring {K : Type*} [IsHyperfield K] :
    IsHyperring K where
  mul_hadd_subset := IsHyperfield.mul_hadd_subset
  hadd_mul_subset := IsHyperfield.hadd_mul_subset

/-- Every Krasner hyperfield (strong distributivity) is a hyperfield (weak distributivity). -/
instance (priority := 100) instIsHyperfieldOfKrasnerHyperfield {K : Type*} [KrasnerHyperfield K] :
    IsHyperfield K where
  mul_hadd_subset a b c := (NonUnitalKrasnerHyperring.mul_hadd a b c).subset
  hadd_mul_subset a b c := (NonUnitalKrasnerHyperring.hadd_mul b c a).subset

/-- Every ordinary field `K` becomes a hyperfield on `DiscreteHyper K` with singleton
hyperaddition. -/
instance instIsHyperfieldDiscreteHyper {K : Type*} [Field K] :
    IsHyperfield (DiscreteHyper K) :=
  instIsHyperfieldOfKrasnerHyperfield

/-- Non-vacuity witness for `IsHyperring` and `IsHyperfield` on nontrivial carriers
(`SignHyperfield` and `DiscreteHyper ℚ`). -/
theorem exists_isHyperring_and_isHyperfield :
    ∃ (R : Type) (_ : IsHyperring R) (K : Type) (_ : IsHyperfield K),
      Nontrivial R ∧ Nontrivial K :=
  ⟨SignHyperfield, inferInstance, DiscreteHyper ℚ, inferInstance,
    inferInstance, ⟨⟨⟨0⟩, ⟨1⟩, by simp⟩⟩⟩

namespace SignHyperfield

/-- Non-vacuity witness that `SignHyperfield` satisfies `IsHyperfield`. -/
theorem isHyperfield : Nonempty (IsHyperfield SignHyperfield) :=
  ⟨inferInstance⟩

/-- Normalization of `SignHyperfield.zero` to `0`. -/
@[grind =] lemma zero_eq : SignHyperfield.zero = 0 := rfl

/-- Normalization of `SignHyperfield.one` to `1`. -/
@[grind =] lemma one_eq : SignHyperfield.one = 1 := rfl

/-- Normalization of `SignHyperfield.negOne` to `-1`. -/
lemma negOne_eq : SignHyperfield.negOne = -1 := rfl

/-- Negation of `1` in `SignHyperfield` is `.negOne`. -/
@[simp, grind =] lemma neg_one_eq : -(1 : SignHyperfield) = .negOne := rfl

/-- Negation of `.negOne` in `SignHyperfield` is `1`. -/
@[simp, grind =] lemma neg_negOne : -SignHyperfield.negOne = 1 := rfl

/-- Product of `.negOne` with itself in `SignHyperfield` is `1`. -/
@[simp, grind =] lemma negOne_mul_negOne :
    SignHyperfield.negOne * SignHyperfield.negOne = 1 := rfl

/-- Hyperaddition `1 + .negOne = Set.univ` in `SignHyperfield`. -/
@[simp, grind =] lemma hadd_one_negOne_univ :
    HyperAdd.hadd (1 : SignHyperfield) .negOne = Set.univ := by
  ext z
  cases z <;> simp [← neg_one_eq, SignHyperfield.hadd_one_negOne, zero_eq, one_eq]

/-- Hyperaddition `.negOne + 1 = Set.univ` in `SignHyperfield`. -/
@[simp, grind =] lemma hadd_negOne_one_univ :
    HyperAdd.hadd SignHyperfield.negOne 1 = Set.univ := by
  ext z
  cases z <;> simp [← neg_one_eq, SignHyperfield.hadd_negOne_one, zero_eq, one_eq]

/-- Canonical embedding of `SignHyperfield` into `Sign4`. -/
@[coe] def toSign4 : SignHyperfield → Sign4
  | .zero => .zero
  | .one => .pos
  | .negOne => .neg

/-- Coercion from `SignHyperfield` to `Sign4`. -/
instance instCoeSign4 : Coe SignHyperfield Sign4 := ⟨toSign4⟩

/-- Definitional characterization of `SignHyperfield.toSign4`. -/
lemma toSign4_def (s : SignHyperfield) :
    toSign4 s = SignHyperfield.casesOn s .neg .zero .pos := by
  cases s <;> rfl

/-- Evaluation of `SignHyperfield.toSign4` at `0`. -/
@[simp, grind =] theorem toSign4_zero : toSign4 (0 : SignHyperfield) = 0 := rfl

/-- Evaluation of `SignHyperfield.toSign4` at `1`. -/
@[simp, grind =] theorem toSign4_one : toSign4 (1 : SignHyperfield) = .pos := rfl

/-- Evaluation of `SignHyperfield.toSign4` at `.negOne`. -/
@[simp, grind =] theorem toSign4_negOne : toSign4 SignHyperfield.negOne = .neg := rfl

/-- No element of `SignHyperfield` maps to `Sign4.lambda`. -/
@[simp] theorem toSign4_ne_lambda (s : SignHyperfield) : toSign4 s ≠ .lambda := by
  cases s <;> decide

/-- Injectivity of `SignHyperfield.toSign4`. -/
theorem toSign4_injective : Function.Injective toSign4 := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSign4_def]

/-- Equality characterization for `SignHyperfield.toSign4`. -/
@[simp, grind =] theorem toSign4_inj {a b : SignHyperfield} :
    toSign4 a = toSign4 b ↔ a = b :=
  toSign4_injective.eq_iff

end SignHyperfield

/-- Real sign function mapping `x : ℝ` to `SignHyperfield`: `1` (`+`) for `x > 0`, `0` for
`x = 0`, and `.negOne` (`-`) for `x < 0`. -/
noncomputable def realSign (x : ℝ) : SignHyperfield :=
  if 0 < x then .one else if x < 0 then .negOne else .zero

/-- Definitional unfolding of `realSign`. -/
lemma realSign_def (x : ℝ) :
    realSign x = if 0 < x then .one else if x < 0 then .negOne else .zero := rfl

/-- Real sign function valued in `Sign4`, obtained by embedding `realSign`. -/
noncomputable def realSign4 (x : ℝ) : Sign4 := SignHyperfield.toSign4 (realSign x)

/-- Definitional unfolding of `realSign4`. -/
lemma realSign4_def (x : ℝ) : realSign4 x = SignHyperfield.toSign4 (realSign x) := rfl

/-- The sign of `0 : ℝ` is `0`. -/
@[simp, grind =] theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign_def, SignHyperfield.zero_eq]

/-- The sign of `1 : ℝ` is `1` (`+`). -/
@[grind =] theorem realSign_one : realSign 1 = 1 := by
  simp [realSign_def, SignHyperfield.one_eq]

/-- Positive real numbers have sign `1` (`+`). -/
@[simp, grind =] theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx, SignHyperfield.one_eq]

/-- Negative real numbers have sign `.negOne` (`-`). -/
@[simp, grind =] theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = .negOne := by
  simp [realSign_def, hx, not_lt_of_gt hx]

/-- `realSign` commutes with negation. -/
@[simp, grind =] theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, neg_pos.mpr hx]
  · simp
  · simp [hx, neg_lt_zero.mpr hx]

/-- `realSign` is multiplicative on `ℝ`. -/
@[simp, grind =] theorem realSign_mul (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
    simp [hx, hy, hxy]
  · simp
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    simp [hx, hy, hxy]
  · simp
  · simp
  · simp
  · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
    simp [hx, hy, hxy]
  · simp
  · have hxy : 0 < x * y := mul_pos hx hy
    simp [hx, hy, hxy]

/-- Characterization of `realSign x = 0`. -/
@[simp, grind =] theorem realSign_eq_zero_iff {x : ℝ} : realSign x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.ne]
  · simp
  · simp [hx, hx.ne']

/-- Characterization of `realSign x = 1`. -/
@[simp, grind =] theorem realSign_eq_one_iff {x : ℝ} : realSign x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, not_lt_of_gt hx]
  · simp
  · simp [hx]

/-- Characterization of `realSign x = .negOne`. -/
@[simp, grind =] theorem realSign_eq_negOne_iff {x : ℝ} : realSign x = .negOne ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx]
  · simp
  · simp [hx, not_lt_of_gt hx]

/-- The four-sign value of `0 : ℝ` is `0`. -/
@[simp, grind =] theorem realSign4_zero : realSign4 0 = 0 := by
  simp [realSign4_def]

/-- The four-sign value of `1 : ℝ` is `.pos`. -/
@[grind =] theorem realSign4_one : realSign4 1 = .pos := by
  simp [realSign4_def]

/-- Positive real numbers have `realSign4` equal to `.pos`. -/
@[simp, grind =] theorem realSign4_of_pos {x : ℝ} (hx : 0 < x) : realSign4 x = .pos := by
  simp [realSign4_def, hx]

/-- Negative real numbers have `realSign4` equal to `.neg`. -/
@[simp, grind =] theorem realSign4_of_neg {x : ℝ} (hx : x < 0) : realSign4 x = .neg := by
  simp [realSign4_def, hx]

/-- No real number has `realSign4` equal to `.lambda`. -/
@[simp] theorem realSign4_ne_lambda (x : ℝ) : realSign4 x ≠ .lambda := by
  simp [realSign4_def]

/-- Characterization of `realSign4 x = 0`. -/
@[simp, grind =] theorem realSign4_eq_zero_iff {x : ℝ} : realSign4 x = 0 ↔ x = 0 := by
  rw [realSign4_def, ← SignHyperfield.toSign4_zero, SignHyperfield.toSign4_inj,
    realSign_eq_zero_iff]

/-- Characterization of `realSign4 x = .pos`. -/
@[simp, grind =] theorem realSign4_eq_pos_iff {x : ℝ} : realSign4 x = .pos ↔ 0 < x := by
  rw [realSign4_def, ← SignHyperfield.toSign4_one, SignHyperfield.toSign4_inj,
    realSign_eq_one_iff]

/-- Characterization of `realSign4 x = .neg`. -/
@[simp, grind =] theorem realSign4_eq_neg_iff {x : ℝ} : realSign4 x = .neg ↔ x < 0 := by
  rw [realSign4_def, ← SignHyperfield.toSign4_negOne, SignHyperfield.toSign4_inj,
    realSign_eq_negOne_iff]

/-- The sign of a real sum lies in the sign-hyperfield hyper-sum of the signs of the summands. -/
theorem realSign_add_mem (x y : ℝ) :
    realSign (x + y) ∈ HyperAdd.hadd (realSign x) (realSign y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hxy : x + y < 0 := add_neg hx hy
    simp [hx, hy, hxy, ← SignHyperfield.neg_one_eq, SignHyperfield.hadd_negOne_negOne]
  · simp [hx]
  · simp [hx, hy]
  · simp
  · simp
  · simp
  · simp [hx, hy]
  · simp [hx]
  · have hxy : 0 < x + y := add_pos hx hy
    simp [hx, hy, hxy]

/-- The real sign map `DiscreteHyper ℝ → SignHyperfield` as a bundled Krasner inclusion
homomorphism. -/
noncomputable def realSignInclHom : KrasnerInclHom (DiscreteHyper ℝ) SignHyperfield where
  toFun x := realSign x.val
  map_zero' := by simp
  image_hadd_subset' x y := by
    rw [DiscreteHyper.hadd_def, Set.image_singleton, Set.singleton_subset_iff]
    exact realSign_add_mem x.val y.val
  map_mul' x y := by simp

/-- Definitional unfolding of `realSignInclHom`. -/
lemma realSignInclHom_def :
    (realSignInclHom : DiscreteHyper ℝ → SignHyperfield) = fun x ↦ realSign x.val := rfl

/-- Evaluation of `realSignInclHom`. -/
@[simp, grind =] theorem realSignInclHom_apply (x : DiscreteHyper ℝ) :
    realSignInclHom x = realSign x.val := rfl

/-- `realSignInclHom` sends `1` to `1`. -/
@[grind =] theorem realSignInclHom_one :
    realSignInclHom 1 = 1 := by
  simp

end Papers.arxiv_2602_21207

end
