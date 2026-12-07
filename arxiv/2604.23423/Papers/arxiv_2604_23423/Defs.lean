module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Kinyon, "Rings with Finitely Many Zero Divisors", arXiv:2604.23423 (v2),
https://arxiv.org/abs/2604.23423v2. Original paper copyright (c) 2026 Michael Kinyon, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring

import Mathlib.Algebra.Ring.Regular

/-!
# Zero-Divisor Definitions, Principal Left-Ideal Subrings, and Matrix Witnesses

Foundational definitions and supporting APIs for Michael Kinyon, *"Rings with Finitely Many Zero
Divisors"* (`Ganesan.tex`, lines 1--120):

1. **Zero-divisor predicates and sets (`Ring.IsLeftZeroDivisor`, `Ring.IsRightZeroDivisor`,
   `Ring.IsTwoSidedZeroDivisor`)**: exclusive convention (`0` is not a zero divisor) over arbitrary
   `[MulZeroClass R]`, with `_def` unfolding lemmas, `@[simp, grind =]` membership/zero APIs,
   `MulOpposite` duality (including `Set.Finite` and `Set.ncard` preservation), `RingEquiv`
   invariance (covering both non-unital and unital rings via Mathlib's `≃+*`), and the finite
   unital equivalence with nonzero non-units.
2. **Principal left-ideal subring (`Ring.rightMulSubring`)**: the non-unital subring
   `Ra = {x : R | ∃ y : R, y * a = x}` over `[NonUnitalRing R]`, its `rightMulSubring_eq_top`
   collapse on finite rings when `a` is right regular, and the explicit bijection
   `R ≃ ↥(Ring.rightMulSubring a)`.
3. **Canonical matrix subrings**: reuses `Matrix.upperTriangularSubring` from
   `PaperLib.LinearAlgebra.Matrix.TriangularSubring` (adding
   `Matrix.mem_upperTriangularSubring_iff`, `Matrix.upperTriangularSubringFinTwoEquiv`, and the
   order-`8` count over `ZMod 2`), and defines the non-unital first-column matrix subring
   `Matrix.firstColumnSubring` with its `R × R` equivalence and order-`4` count over `ZMod 2`.

## Main declarations

- `Ring.IsLeftZeroDivisor`, `Ring.IsRightZeroDivisor`, `Ring.IsTwoSidedZeroDivisor`,
  `Ring.leftZeroDivisors`, `Ring.rightZeroDivisors`, `Ring.twoSidedZeroDivisors`,
  `Ring.isLeftZeroDivisor_def`, `Ring.isRightZeroDivisor_def`, `Ring.isTwoSidedZeroDivisor_def`,
  `Ring.leftZeroDivisors_def`, `Ring.rightZeroDivisors_def`, `Ring.twoSidedZeroDivisors_def`,
  `Ring.mem_leftZeroDivisors_iff`, `Ring.mem_rightZeroDivisors_iff`,
  `Ring.mem_twoSidedZeroDivisors_iff`, `Ring.not_isLeftZeroDivisor_zero`,
  `Ring.not_isRightZeroDivisor_zero`, `Ring.not_isTwoSidedZeroDivisor_zero`,
  `Ring.zero_notMem_leftZeroDivisors`, `Ring.zero_notMem_rightZeroDivisors`,
  `Ring.zero_notMem_twoSidedZeroDivisors`, `Ring.IsLeftZeroDivisor.ne_zero`,
  `Ring.IsRightZeroDivisor.ne_zero`, `Ring.IsTwoSidedZeroDivisor.ne_zero`,
  `Ring.IsTwoSidedZeroDivisor.isLeftZeroDivisor`,
  `Ring.IsTwoSidedZeroDivisor.isRightZeroDivisor`, `Ring.IsTwoSidedZeroDivisor.of_left_of_right`,
  `Ring.twoSidedZeroDivisors_eq_inter`, `Ring.isLeftZeroDivisor_op_iff`,
  `Ring.isRightZeroDivisor_op_iff`, `Ring.isTwoSidedZeroDivisor_op_iff`,
  `Ring.leftZeroDivisors_op`, `Ring.rightZeroDivisors_op`, `Ring.twoSidedZeroDivisors_op`,
  `Ring.finite_leftZeroDivisors_op_iff`, `Ring.finite_rightZeroDivisors_op_iff`,
  `Ring.finite_twoSidedZeroDivisors_op_iff`, `Ring.ncard_leftZeroDivisors_op`,
  `Ring.ncard_rightZeroDivisors_op`, `Ring.ncard_twoSidedZeroDivisors_op`,
  `RingEquiv.isLeftZeroDivisor_map_iff`, `RingEquiv.isRightZeroDivisor_map_iff`,
  `RingEquiv.isTwoSidedZeroDivisor_map_iff`, `Ring.finite_twoSidedZeroDivisors_iff_of_ringEquiv`,
  `Ring.ncard_twoSidedZeroDivisors_eq_of_ringEquiv`,
  `Ring.isLeftZeroDivisor_iff_ne_zero_and_not_isUnit`,
  `Ring.isRightZeroDivisor_iff_ne_zero_and_not_isUnit`,
  `Ring.isTwoSidedZeroDivisor_iff_ne_zero_and_not_isUnit`,
  `Ring.twoSidedZeroDivisors_eq_leftZeroDivisors_of_finite`.
- `Ring.rightMulSubring`, `Ring.rightMulSubring_def`, `Ring.mem_rightMulSubring_iff`,
  `Ring.rightMulSubring_eq_top_of_isRightRegular_of_finite`,
  `Ring.rightMulSubringEquivOfIsRightRegular`,
  `Ring.rightMulSubringEquivOfIsRightRegular_apply`,
  `Ring.rightMulSubringEquivOfIsRightRegular_symm_apply`.
- `Matrix.mem_upperTriangularSubring_iff`, `Matrix.upperTriangularSubringFinTwoEquiv`,
  `Matrix.upperTriangularSubringFinTwoEquiv_apply`,
  `Matrix.upperTriangularSubringFinTwoEquiv_symm_apply`,
  `Matrix.card_upperTriangularSubring_fin_two_zmod_two`, `Matrix.firstColumnSubring`,
  `Matrix.firstColumnSubring_def`, `Matrix.mem_firstColumnSubring_iff`,
  `Matrix.firstColumnSubringEquiv`, `Matrix.firstColumnSubringEquiv_apply`,
  `Matrix.firstColumnSubringEquiv_symm_apply`, `Matrix.card_firstColumnSubring_zmod_two`.

## Source correspondence

- `Ganesan.tex`, lines 34--36 (exclusive zero-divisor conventions):
  `Ring.IsLeftZeroDivisor`, `Ring.IsRightZeroDivisor`, `Ring.IsTwoSidedZeroDivisor`,
  `Ring.leftZeroDivisors`, `Ring.rightZeroDivisors`, `Ring.twoSidedZeroDivisors`, and API.
- `Ganesan.tex`, line 69 (subring `Ra` and bijection `R → Ra`):
  `Ring.rightMulSubring`, `Ring.rightMulSubringEquivOfIsRightRegular`.
- `Ganesan.tex`, line 79 (`2 × 2` upper-triangular ring over `𝔽₂`):
  `Matrix.upperTriangularSubringFinTwoEquiv`, `Matrix.card_upperTriangularSubring_fin_two_zmod_two`
  (building on `Matrix.upperTriangularSubring` from
  `PaperLib.LinearAlgebra.Matrix.TriangularSubring`), plus non-unital witness
  `Matrix.firstColumnSubring`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_23423

namespace Ring

/-! ### 1. Zero-divisor predicates and sets -/

section ZeroDivisors

variable {R : Type*} [MulZeroClass R]

/-- A nonzero element `a : R` is a left zero divisor (exclusive convention) if there exists
`b ≠ 0` such that `a * b = 0`. -/
def IsLeftZeroDivisor (a : R) : Prop :=
  a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a * b = 0

/-- A nonzero element `a : R` is a right zero divisor (exclusive convention) if there exists
`b ≠ 0` such that `b * a = 0`. -/
def IsRightZeroDivisor (a : R) : Prop :=
  a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ b * a = 0

/-- An element `a : R` is a two-sided zero divisor if it is both a left zero divisor and a right
zero divisor. -/
def IsTwoSidedZeroDivisor (a : R) : Prop :=
  IsLeftZeroDivisor a ∧ IsRightZeroDivisor a

variable (R) in
/-- The set of left zero divisors of `R` under the exclusive convention (`0` excluded). -/
def leftZeroDivisors : Set R :=
  {a | IsLeftZeroDivisor a}

variable (R) in
/-- The set of right zero divisors of `R` under the exclusive convention (`0` excluded). -/
def rightZeroDivisors : Set R :=
  {a | IsRightZeroDivisor a}

variable (R) in
/-- The set of two-sided zero divisors of `R` under the exclusive convention (`0` excluded). -/
def twoSidedZeroDivisors : Set R :=
  {a | IsTwoSidedZeroDivisor a}

/-- Unfolding lemma for `Ring.IsLeftZeroDivisor`. -/
theorem isLeftZeroDivisor_def (a : R) :
    IsLeftZeroDivisor a ↔ a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a * b = 0 :=
  Iff.rfl

/-- Unfolding lemma for `Ring.IsRightZeroDivisor`. -/
theorem isRightZeroDivisor_def (a : R) :
    IsRightZeroDivisor a ↔ a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ b * a = 0 :=
  Iff.rfl

/-- Unfolding lemma for `Ring.IsTwoSidedZeroDivisor`. -/
theorem isTwoSidedZeroDivisor_def (a : R) :
    IsTwoSidedZeroDivisor a ↔ IsLeftZeroDivisor a ∧ IsRightZeroDivisor a :=
  Iff.rfl

variable (R) in
/-- Definitional unfolding of `Ring.leftZeroDivisors`. -/
theorem leftZeroDivisors_def : leftZeroDivisors R = {a | IsLeftZeroDivisor a} :=
  rfl

variable (R) in
/-- Definitional unfolding of `Ring.rightZeroDivisors`. -/
theorem rightZeroDivisors_def : rightZeroDivisors R = {a | IsRightZeroDivisor a} :=
  rfl

variable (R) in
/-- Definitional unfolding of `Ring.twoSidedZeroDivisors`. -/
theorem twoSidedZeroDivisors_def : twoSidedZeroDivisors R = {a | IsTwoSidedZeroDivisor a} :=
  rfl

@[simp, grind =]
theorem mem_leftZeroDivisors_iff {a : R} : a ∈ leftZeroDivisors R ↔ IsLeftZeroDivisor a :=
  Iff.rfl

@[simp, grind =]
theorem mem_rightZeroDivisors_iff {a : R} : a ∈ rightZeroDivisors R ↔ IsRightZeroDivisor a :=
  Iff.rfl

@[simp, grind =]
theorem mem_twoSidedZeroDivisors_iff {a : R} :
    a ∈ twoSidedZeroDivisors R ↔ IsTwoSidedZeroDivisor a :=
  Iff.rfl

/-- Every left zero divisor is nonzero. -/
theorem IsLeftZeroDivisor.ne_zero {a : R} (ha : IsLeftZeroDivisor a) : a ≠ 0 :=
  ha.1

/-- Every right zero divisor is nonzero. -/
theorem IsRightZeroDivisor.ne_zero {a : R} (ha : IsRightZeroDivisor a) : a ≠ 0 :=
  ha.1

/-- Every two-sided zero divisor is nonzero. -/
theorem IsTwoSidedZeroDivisor.ne_zero {a : R} (ha : IsTwoSidedZeroDivisor a) : a ≠ 0 :=
  ha.1.1

/-- A two-sided zero divisor is a left zero divisor. -/
theorem IsTwoSidedZeroDivisor.isLeftZeroDivisor {a : R} (ha : IsTwoSidedZeroDivisor a) :
    IsLeftZeroDivisor a :=
  ha.1

/-- A two-sided zero divisor is a right zero divisor. -/
theorem IsTwoSidedZeroDivisor.isRightZeroDivisor {a : R} (ha : IsTwoSidedZeroDivisor a) :
    IsRightZeroDivisor a :=
  ha.2

/-- Constructor for `Ring.IsTwoSidedZeroDivisor` from left and right zero-divisor proofs. -/
theorem IsTwoSidedZeroDivisor.of_left_of_right {a : R} (hl : IsLeftZeroDivisor a)
    (hr : IsRightZeroDivisor a) : IsTwoSidedZeroDivisor a :=
  ⟨hl, hr⟩

@[simp]
theorem not_isLeftZeroDivisor_zero : ¬IsLeftZeroDivisor (0 : R) :=
  fun h ↦ h.1 rfl

@[simp]
theorem not_isRightZeroDivisor_zero : ¬IsRightZeroDivisor (0 : R) :=
  fun h ↦ h.1 rfl

@[simp]
theorem not_isTwoSidedZeroDivisor_zero : ¬IsTwoSidedZeroDivisor (0 : R) :=
  fun h ↦ h.1.1 rfl

/-- Zero is not in `Ring.leftZeroDivisors R`. -/
theorem zero_notMem_leftZeroDivisors : (0 : R) ∉ leftZeroDivisors R :=
  not_isLeftZeroDivisor_zero

/-- Zero is not in `Ring.rightZeroDivisors R`. -/
theorem zero_notMem_rightZeroDivisors : (0 : R) ∉ rightZeroDivisors R :=
  not_isRightZeroDivisor_zero

/-- Zero is not in `Ring.twoSidedZeroDivisors R`. -/
theorem zero_notMem_twoSidedZeroDivisors : (0 : R) ∉ twoSidedZeroDivisors R :=
  not_isTwoSidedZeroDivisor_zero

variable (R) in
/-- The two-sided zero divisors equal the intersection of the left and right zero divisors. -/
theorem twoSidedZeroDivisors_eq_inter :
    twoSidedZeroDivisors R = leftZeroDivisors R ∩ rightZeroDivisors R := by
  ext a
  rfl

variable (R) in
/-- Every two-sided zero divisor belongs to `Ring.leftZeroDivisors R`. -/
theorem twoSidedZeroDivisors_subset_leftZeroDivisors :
    twoSidedZeroDivisors R ⊆ leftZeroDivisors R :=
  fun _ ha ↦ ha.1

variable (R) in
/-- Every two-sided zero divisor belongs to `Ring.rightZeroDivisors R`. -/
theorem twoSidedZeroDivisors_subset_rightZeroDivisors :
    twoSidedZeroDivisors R ⊆ rightZeroDivisors R :=
  fun _ ha ↦ ha.2

/-! #### Opposite duality -/

@[simp, grind =]
theorem isLeftZeroDivisor_op_iff {a : R} :
    IsLeftZeroDivisor (MulOpposite.op a) ↔ IsRightZeroDivisor a := by
  refine ⟨fun ⟨ha, b, hb, hab⟩ ↦ ?_, fun ⟨ha, b, hb, hab⟩ ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    refine ⟨fun h ↦ ha (congrArg MulOpposite.op h), b,
      fun h ↦ hb (congrArg MulOpposite.op h), ?_⟩
    rw [← MulOpposite.op_mul, ← MulOpposite.op_zero] at hab
    exact MulOpposite.op_injective hab
  · refine ⟨fun h ↦ ha (MulOpposite.op_injective (by simpa using h)), MulOpposite.op b,
      fun h ↦ hb (MulOpposite.op_injective (by simpa using h)), ?_⟩
    rw [← MulOpposite.op_mul, hab, MulOpposite.op_zero]

@[simp, grind =]
theorem isRightZeroDivisor_op_iff {a : R} :
    IsRightZeroDivisor (MulOpposite.op a) ↔ IsLeftZeroDivisor a := by
  refine ⟨fun ⟨ha, b, hb, hab⟩ ↦ ?_, fun ⟨ha, b, hb, hab⟩ ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    refine ⟨fun h ↦ ha (congrArg MulOpposite.op h), b,
      fun h ↦ hb (congrArg MulOpposite.op h), ?_⟩
    rw [← MulOpposite.op_mul, ← MulOpposite.op_zero] at hab
    exact MulOpposite.op_injective hab
  · refine ⟨fun h ↦ ha (MulOpposite.op_injective (by simpa using h)), MulOpposite.op b,
      fun h ↦ hb (MulOpposite.op_injective (by simpa using h)), ?_⟩
    rw [← MulOpposite.op_mul, hab, MulOpposite.op_zero]

@[simp, grind =]
theorem isTwoSidedZeroDivisor_op_iff {a : R} :
    IsTwoSidedZeroDivisor (MulOpposite.op a) ↔ IsTwoSidedZeroDivisor a := by
  simp only [isTwoSidedZeroDivisor_def, isLeftZeroDivisor_op_iff, isRightZeroDivisor_op_iff,
    and_comm]

@[simp, grind =]
theorem isLeftZeroDivisor_unop_iff {a : Rᵐᵒᵖ} :
    IsLeftZeroDivisor a.unop ↔ IsRightZeroDivisor a := by
  simpa using isRightZeroDivisor_op_iff (a := a.unop).symm

@[simp, grind =]
theorem isRightZeroDivisor_unop_iff {a : Rᵐᵒᵖ} :
    IsRightZeroDivisor a.unop ↔ IsLeftZeroDivisor a := by
  simpa using isLeftZeroDivisor_op_iff (a := a.unop).symm

@[simp, grind =]
theorem isTwoSidedZeroDivisor_unop_iff {a : Rᵐᵒᵖ} :
    IsTwoSidedZeroDivisor a.unop ↔ IsTwoSidedZeroDivisor a := by
  simpa using isTwoSidedZeroDivisor_op_iff (a := a.unop).symm

variable (R) in
/-- Left zero divisors of `Rᵐᵒᵖ` are the `MulOpposite.op` image of right zero divisors of `R`. -/
theorem leftZeroDivisors_op :
    leftZeroDivisors Rᵐᵒᵖ = MulOpposite.op '' rightZeroDivisors R := by
  ext x
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
  simp [MulOpposite.op_injective.eq_iff]

variable (R) in
/-- Right zero divisors of `Rᵐᵒᵖ` are the `MulOpposite.op` image of left zero divisors of `R`. -/
theorem rightZeroDivisors_op :
    rightZeroDivisors Rᵐᵒᵖ = MulOpposite.op '' leftZeroDivisors R := by
  ext x
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
  simp [MulOpposite.op_injective.eq_iff]

variable (R) in
/-- Two-sided zero divisors of `Rᵐᵒᵖ` are the `MulOpposite.op` image of two-sided zero divisors
of `R`. -/
theorem twoSidedZeroDivisors_op :
    twoSidedZeroDivisors Rᵐᵒᵖ = MulOpposite.op '' twoSidedZeroDivisors R := by
  ext x
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
  simp [MulOpposite.op_injective.eq_iff]

variable (R) in
/-- Finiteness of left zero divisors in `Rᵐᵒᵖ` is equivalent to finiteness of right zero divisors
in `R`. -/
theorem finite_leftZeroDivisors_op_iff :
    (leftZeroDivisors Rᵐᵒᵖ).Finite ↔ (rightZeroDivisors R).Finite := by
  rw [leftZeroDivisors_op, Set.finite_image_iff MulOpposite.op_injective.injOn]

variable (R) in
/-- Finiteness of right zero divisors in `Rᵐᵒᵖ` is equivalent to finiteness of left zero divisors
in `R`. -/
theorem finite_rightZeroDivisors_op_iff :
    (rightZeroDivisors Rᵐᵒᵖ).Finite ↔ (leftZeroDivisors R).Finite := by
  rw [rightZeroDivisors_op, Set.finite_image_iff MulOpposite.op_injective.injOn]

variable (R) in
/-- Finiteness of two-sided zero divisors in `Rᵐᵒᵖ` is equivalent to finiteness of two-sided
zero divisors in `R`. -/
theorem finite_twoSidedZeroDivisors_op_iff :
    (twoSidedZeroDivisors Rᵐᵒᵖ).Finite ↔ (twoSidedZeroDivisors R).Finite := by
  rw [twoSidedZeroDivisors_op, Set.finite_image_iff MulOpposite.op_injective.injOn]

variable (R) in
/-- Cardinality of left zero divisors in `Rᵐᵒᵖ` equals cardinality of right zero divisors in
`R`. -/
theorem ncard_leftZeroDivisors_op :
    (leftZeroDivisors Rᵐᵒᵖ).ncard = (rightZeroDivisors R).ncard := by
  rw [leftZeroDivisors_op, Set.ncard_image_of_injective _ MulOpposite.op_injective]

variable (R) in
/-- Cardinality of right zero divisors in `Rᵐᵒᵖ` equals cardinality of left zero divisors in
`R`. -/
theorem ncard_rightZeroDivisors_op :
    (rightZeroDivisors Rᵐᵒᵖ).ncard = (leftZeroDivisors R).ncard := by
  rw [rightZeroDivisors_op, Set.ncard_image_of_injective _ MulOpposite.op_injective]

variable (R) in
/-- Cardinality of two-sided zero divisors is invariant under passing to `Rᵐᵒᵖ`. -/
theorem ncard_twoSidedZeroDivisors_op :
    (twoSidedZeroDivisors Rᵐᵒᵖ).ncard = (twoSidedZeroDivisors R).ncard := by
  rw [twoSidedZeroDivisors_op, Set.ncard_image_of_injective _ MulOpposite.op_injective]

end ZeroDivisors

end Ring

/-! #### Ring-equivalence invariance -/

namespace RingEquiv

section Invariance

variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

private theorem isLeftZeroDivisor_map {e : R ≃+* S} {a : R}
    (ha : Ring.IsLeftZeroDivisor a) : Ring.IsLeftZeroDivisor (e a) := by
  obtain ⟨ha0, b, hb0, hab⟩ := ha
  refine ⟨e.map_ne_zero_iff.mpr ha0, e b, e.map_ne_zero_iff.mpr hb0, ?_⟩
  rw [← map_mul, hab, e.map_zero]

private theorem isRightZeroDivisor_map {e : R ≃+* S} {a : R}
    (ha : Ring.IsRightZeroDivisor a) : Ring.IsRightZeroDivisor (e a) := by
  obtain ⟨ha0, b, hb0, hab⟩ := ha
  refine ⟨e.map_ne_zero_iff.mpr ha0, e b, e.map_ne_zero_iff.mpr hb0, ?_⟩
  rw [← map_mul, hab, e.map_zero]

@[simp, grind =]
theorem isLeftZeroDivisor_map_iff (e : R ≃+* S) {a : R} :
    Ring.IsLeftZeroDivisor (e a) ↔ Ring.IsLeftZeroDivisor a :=
  ⟨fun h ↦ by simpa using isLeftZeroDivisor_map (e := e.symm) h, isLeftZeroDivisor_map⟩

@[simp, grind =]
theorem isRightZeroDivisor_map_iff (e : R ≃+* S) {a : R} :
    Ring.IsRightZeroDivisor (e a) ↔ Ring.IsRightZeroDivisor a :=
  ⟨fun h ↦ by simpa using isRightZeroDivisor_map (e := e.symm) h, isRightZeroDivisor_map⟩

@[simp, grind =]
theorem isTwoSidedZeroDivisor_map_iff (e : R ≃+* S) {a : R} :
    Ring.IsTwoSidedZeroDivisor (e a) ↔ Ring.IsTwoSidedZeroDivisor a := by
  simp only [Ring.isTwoSidedZeroDivisor_def, isLeftZeroDivisor_map_iff,
    isRightZeroDivisor_map_iff]

/-- The image of `Ring.leftZeroDivisors R` under a ring equivalence `e : R ≃+* S` equals
`Ring.leftZeroDivisors S`. -/
theorem image_leftZeroDivisors (e : R ≃+* S) :
    e '' Ring.leftZeroDivisors R = Ring.leftZeroDivisors S := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · simpa using hy

/-- The image of `Ring.rightZeroDivisors R` under a ring equivalence `e : R ≃+* S` equals
`Ring.rightZeroDivisors S`. -/
theorem image_rightZeroDivisors (e : R ≃+* S) :
    e '' Ring.rightZeroDivisors R = Ring.rightZeroDivisors S := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · simpa using hy

/-- The image of `Ring.twoSidedZeroDivisors R` under a ring equivalence `e : R ≃+* S` equals
`Ring.twoSidedZeroDivisors S`. -/
theorem image_twoSidedZeroDivisors (e : R ≃+* S) :
    e '' Ring.twoSidedZeroDivisors R = Ring.twoSidedZeroDivisors S := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · simpa using hy

end Invariance

end RingEquiv

namespace Ring

section RingEquivCards

variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- Finiteness of left zero divisors is invariant under ring equivalence. -/
theorem finite_leftZeroDivisors_iff_of_ringEquiv (e : R ≃+* S) :
    (leftZeroDivisors R).Finite ↔ (leftZeroDivisors S).Finite := by
  rw [← RingEquiv.image_leftZeroDivisors e, Set.finite_image_iff e.injective.injOn]

/-- Finiteness of right zero divisors is invariant under ring equivalence. -/
theorem finite_rightZeroDivisors_iff_of_ringEquiv (e : R ≃+* S) :
    (rightZeroDivisors R).Finite ↔ (rightZeroDivisors S).Finite := by
  rw [← RingEquiv.image_rightZeroDivisors e, Set.finite_image_iff e.injective.injOn]

/-- Finiteness of two-sided zero divisors is invariant under ring equivalence. -/
theorem finite_twoSidedZeroDivisors_iff_of_ringEquiv (e : R ≃+* S) :
    (twoSidedZeroDivisors R).Finite ↔ (twoSidedZeroDivisors S).Finite := by
  rw [← RingEquiv.image_twoSidedZeroDivisors e, Set.finite_image_iff e.injective.injOn]

/-- Cardinality of left zero divisors is invariant under ring equivalence. -/
theorem ncard_leftZeroDivisors_eq_of_ringEquiv (e : R ≃+* S) :
    (leftZeroDivisors R).ncard = (leftZeroDivisors S).ncard := by
  rw [← RingEquiv.image_leftZeroDivisors e, Set.ncard_image_of_injective _ e.injective]

/-- Cardinality of right zero divisors is invariant under ring equivalence. -/
theorem ncard_rightZeroDivisors_eq_of_ringEquiv (e : R ≃+* S) :
    (rightZeroDivisors R).ncard = (rightZeroDivisors S).ncard := by
  rw [← RingEquiv.image_rightZeroDivisors e, Set.ncard_image_of_injective _ e.injective]

/-- Cardinality of two-sided zero divisors is invariant under ring equivalence. -/
theorem ncard_twoSidedZeroDivisors_eq_of_ringEquiv (e : R ≃+* S) :
    (twoSidedZeroDivisors R).ncard = (twoSidedZeroDivisors S).ncard := by
  rw [← RingEquiv.image_twoSidedZeroDivisors e, Set.ncard_image_of_injective _ e.injective]

end RingEquivCards

/-! #### Finite unital bridge -/

section FiniteUnital

/-- No unit in a `MonoidWithZero` is a left zero divisor. -/
theorem IsLeftZeroDivisor.not_isUnit {R : Type*} [MonoidWithZero R] {a : R}
    (ha : IsLeftZeroDivisor a) : ¬IsUnit a := by
  intro hunit
  obtain ⟨_, b, hb, hab⟩ := ha
  exact hb (hunit.mul_right_eq_zero.mp hab)

/-- No unit in a `MonoidWithZero` is a right zero divisor. -/
theorem IsRightZeroDivisor.not_isUnit {R : Type*} [MonoidWithZero R] {a : R}
    (ha : IsRightZeroDivisor a) : ¬IsUnit a := by
  intro hunit
  obtain ⟨_, b, hb, hab⟩ := ha
  exact hb (hunit.mul_left_eq_zero.mp hab)

variable {R : Type*} [_root_.Ring R] [Finite R]

/-- In a finite unital ring, an element is a left zero divisor iff it is nonzero and not a
unit. -/
theorem isLeftZeroDivisor_iff_ne_zero_and_not_isUnit {a : R} :
    IsLeftZeroDivisor a ↔ a ≠ 0 ∧ ¬IsUnit a := by
  refine ⟨fun ha ↦ ⟨ha.ne_zero, ha.not_isUnit⟩, fun ⟨ha0, hnu⟩ ↦ ⟨ha0, ?_⟩⟩
  have hnotreg : ¬IsLeftRegular a := fun hreg ↦ hnu hreg.isUnit_of_finite
  by_contra hnone
  push Not at hnone
  exact hnotreg (isLeftRegular_of_non_zero_divisor a fun b hb ↦ by
    by_contra hb0
    exact hnone b hb0 hb)

/-- In a finite unital ring, an element is a right zero divisor iff it is nonzero and not a
unit. -/
theorem isRightZeroDivisor_iff_ne_zero_and_not_isUnit {a : R} :
    IsRightZeroDivisor a ↔ a ≠ 0 ∧ ¬IsUnit a := by
  refine ⟨fun ha ↦ ⟨ha.ne_zero, ha.not_isUnit⟩, fun ⟨ha0, hnu⟩ ↦ ⟨ha0, ?_⟩⟩
  have hnotreg : ¬IsRightRegular a := fun hreg ↦ hnu hreg.isUnit_of_finite
  by_contra hnone
  push Not at hnone
  exact hnotreg (isRightRegular_of_non_zero_divisor a fun b hb ↦ by
    by_contra hb0
    exact hnone b hb0 hb)

/-- In a finite unital ring, an element is a two-sided zero divisor iff it is nonzero and not a
unit. -/
theorem isTwoSidedZeroDivisor_iff_ne_zero_and_not_isUnit {a : R} :
    IsTwoSidedZeroDivisor a ↔ a ≠ 0 ∧ ¬IsUnit a := by
  simp only [isTwoSidedZeroDivisor_def, isLeftZeroDivisor_iff_ne_zero_and_not_isUnit,
    isRightZeroDivisor_iff_ne_zero_and_not_isUnit, and_self]

variable (R) in
/-- In a finite unital ring, the two-sided zero divisors coincide with the left zero
divisors. -/
theorem twoSidedZeroDivisors_eq_leftZeroDivisors_of_finite :
    twoSidedZeroDivisors R = leftZeroDivisors R := by
  ext a
  simp [isTwoSidedZeroDivisor_iff_ne_zero_and_not_isUnit,
    isLeftZeroDivisor_iff_ne_zero_and_not_isUnit]

variable (R) in
/-- In a finite unital ring, the two-sided zero divisors coincide with the right zero
divisors. -/
theorem twoSidedZeroDivisors_eq_rightZeroDivisors_of_finite :
    twoSidedZeroDivisors R = rightZeroDivisors R := by
  ext a
  simp [isTwoSidedZeroDivisor_iff_ne_zero_and_not_isUnit,
    isRightZeroDivisor_iff_ne_zero_and_not_isUnit]

end FiniteUnital

/-! ### 2. Principal left-ideal subring `Ra` -/

section RightMulSubring

variable {R : Type*} [NonUnitalRing R]

/-- The principal left-ideal subring `Ra = {x : R | ∃ y : R, y * a = x}` viewed as a
`NonUnitalSubring R`. -/
def rightMulSubring (a : R) : NonUnitalSubring R where
  carrier := {x : R | ∃ y : R, y * a = x}
  zero_mem' := ⟨0, zero_mul a⟩
  add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [add_mul, hy₁, hy₂]⟩
  neg_mem' := fun ⟨y, hy⟩ ↦ ⟨-y, by rw [neg_mul, hy]⟩
  mul_mem' := fun {x₁ _} _ ⟨y₂, hy₂⟩ ↦ ⟨x₁ * y₂, by rw [mul_assoc, hy₂]⟩

/-- Definitional unfolding of `Ring.rightMulSubring`. -/
theorem rightMulSubring_def (a : R) :
    (rightMulSubring a : Set R) = {x : R | ∃ y : R, y * a = x} :=
  rfl

@[simp, grind =]
theorem mem_rightMulSubring_iff {a x : R} : x ∈ rightMulSubring a ↔ ∃ y : R, y * a = x :=
  Iff.rfl

/-- On a finite ring, right multiplication by a right-regular element `a` fills the whole ring,
so `Ring.rightMulSubring a = ⊤`. -/
theorem rightMulSubring_eq_top_of_isRightRegular_of_finite [Finite R] {a : R}
    (ha : IsRightRegular a) : rightMulSubring a = ⊤ := by
  ext x
  simp only [mem_rightMulSubring_iff, NonUnitalSubring.mem_top, iff_true]
  exact Finite.surjective_of_injective ha x

/-- The canonical bijection `R ≃ ↥(Ring.rightMulSubring a)` given by `x ↦ x * a` whenever `a`
is right regular. -/
noncomputable def rightMulSubringEquivOfIsRightRegular {a : R} (ha : IsRightRegular a) :
    R ≃ ↥(rightMulSubring a) where
  toFun x := ⟨x * a, mem_rightMulSubring_iff.mpr ⟨x, rfl⟩⟩
  invFun z := z.2.choose
  left_inv x := ha (mem_rightMulSubring_iff.mp (⟨x * a, mem_rightMulSubring_iff.mpr ⟨x, rfl⟩⟩ :
    ↥(rightMulSubring a)).2).choose_spec
  right_inv z := Subtype.ext (mem_rightMulSubring_iff.mp z.2).choose_spec

@[simp, grind =]
theorem rightMulSubringEquivOfIsRightRegular_apply {a : R} (ha : IsRightRegular a) (x : R) :
    (rightMulSubringEquivOfIsRightRegular ha x : R) = x * a :=
  rfl

@[simp, grind =]
theorem rightMulSubringEquivOfIsRightRegular_symm_apply {a : R} (ha : IsRightRegular a) (x : R)
    (hx : x * a ∈ rightMulSubring a := mem_rightMulSubring_iff.mpr ⟨x, rfl⟩) :
    (rightMulSubringEquivOfIsRightRegular ha).symm ⟨x * a, hx⟩ = x := by
  exact ha (mem_rightMulSubring_iff.mp (⟨x * a, hx⟩ : ↥(rightMulSubring a)).2).choose_spec

/-- On `↥(Ring.rightMulSubring a)`, multiplying the inverse image of `z` on the right by `a`
recovers `(z : R)`. -/
theorem rightMulSubringEquivOfIsRightRegular_symm_apply_mul {a : R} (ha : IsRightRegular a)
    (z : ↥(rightMulSubring a)) :
    (rightMulSubringEquivOfIsRightRegular ha).symm z * a = z :=
  (mem_rightMulSubring_iff.mp z.2).choose_spec

/-- When `a` is right regular, `↥(Ring.rightMulSubring a)` has the same cardinality as `R`. -/
theorem card_rightMulSubring_of_isRightRegular {a : R} (ha : IsRightRegular a) :
    Nat.card ↥(rightMulSubring a) = Nat.card R :=
  Nat.card_congr (rightMulSubringEquivOfIsRightRegular ha).symm

end RightMulSubring

end Ring

/-! ### 3. Canonical matrix subrings -/

namespace Matrix

section UpperTriangularFinTwo

/-- Explicit universal characterization of membership in `_root_.Matrix.upperTriangularSubring`. -/
theorem mem_upperTriangularSubring_iff {n R : Type*} [Fintype n] [LinearOrder n] [_root_.Ring R]
    {M : _root_.Matrix n n R} :
    M ∈ _root_.Matrix.upperTriangularSubring n R ↔ ∀ ⦃i j : n⦄, j < i → M i j = 0 :=
  _root_.Matrix.mem_upperTriangularSubring

/-- Explicit bijection between `↥(_root_.Matrix.upperTriangularSubring (Fin 2) R)` and
`R × R × R`, mapping `[[a, b], [0, c]]` to `(a, b, c)`. -/
def upperTriangularSubringFinTwoEquiv (R : Type*) [_root_.Ring R] :
    ↥(_root_.Matrix.upperTriangularSubring (Fin 2) R) ≃ R × R × R where
  toFun M := (M.1 0 0, M.1 0 1, M.1 1 1)
  invFun p :=
    ⟨_root_.Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then p.1 else p.2.1) else (if j = 0 then 0 else p.2.2), by
      rw [mem_upperTriangularSubring_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    have h10 : M.1 1 0 = 0 := mem_upperTriangularSubring_iff.mp M.2 (by decide : (0 : Fin 2) < 1)
    fin_cases i <;> fin_cases j <;> simp [h10]
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

@[simp, grind =]
theorem upperTriangularSubringFinTwoEquiv_apply {R : Type*} [_root_.Ring R]
    (M : ↥(_root_.Matrix.upperTriangularSubring (Fin 2) R)) :
    upperTriangularSubringFinTwoEquiv R M = (M.1 0 0, M.1 0 1, M.1 1 1) :=
  rfl

@[simp, grind =]
theorem upperTriangularSubringFinTwoEquiv_symm_apply {R : Type*} [_root_.Ring R]
    (p : R × R × R) :
    ((upperTriangularSubringFinTwoEquiv R).symm p : _root_.Matrix (Fin 2) (Fin 2) R) =
      _root_.Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then p.1 else p.2.1) else (if j = 0 then 0 else p.2.2) :=
  rfl

/-- The `2 × 2` upper-triangular matrix ring over `ZMod 2` has cardinality `8`. -/
theorem card_upperTriangularSubring_fin_two_zmod_two :
    Nat.card ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) = 8 := by
  rw [Nat.card_congr (upperTriangularSubringFinTwoEquiv (ZMod 2)), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card]

end UpperTriangularFinTwo

section FirstColumnSubring

variable {R : Type*} [NonUnitalRing R]

variable (R) in
/-- The non-unital subring of `2 × 2` matrices over `R` whose second column vanishes, serving as
a non-unital, noncommutative witness with one two-sided zero divisor over `ZMod 2`. -/
def firstColumnSubring : NonUnitalSubring (_root_.Matrix (Fin 2) (Fin 2) R) where
  carrier := {M : _root_.Matrix (Fin 2) (Fin 2) R | ∀ i, M i 1 = 0}
  zero_mem' _ := rfl
  add_mem' hA hB i := by rw [_root_.Matrix.add_apply, hA i, hB i, add_zero]
  neg_mem' hA i := by rw [_root_.Matrix.neg_apply, hA i, neg_zero]
  mul_mem' {A B} _ hB i := by
    rw [_root_.Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hB k, mul_zero]

variable (R) in
/-- Definitional unfolding of `Matrix.firstColumnSubring`. -/
theorem firstColumnSubring_def :
    (firstColumnSubring R : Set (_root_.Matrix (Fin 2) (Fin 2) R)) = {M | ∀ i, M i 1 = 0} :=
  rfl

@[simp, grind =]
theorem mem_firstColumnSubring_iff {M : _root_.Matrix (Fin 2) (Fin 2) R} :
    M ∈ firstColumnSubring R ↔ ∀ i, M i 1 = 0 :=
  Iff.rfl

variable (R) in
/-- Explicit bijection between `↥(Matrix.firstColumnSubring R)` and `R × R`, mapping
`[[a, 0], [b, 0]]` to `(a, b)`. -/
def firstColumnSubringEquiv : ↥(firstColumnSubring R) ≃ R × R where
  toFun M := (M.1 0 0, M.1 1 0)
  invFun p :=
    ⟨_root_.Matrix.of fun i j : Fin 2 ↦ if j = 0 then (if i = 0 then p.1 else p.2) else 0, by
      intro i
      fin_cases i <;> rfl⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    have hcol : ∀ k, M.1 k 1 = 0 := M.2
    fin_cases i <;> fin_cases j <;> simp [hcol]
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

@[simp, grind =]
theorem firstColumnSubringEquiv_apply (M : ↥(firstColumnSubring R)) :
    firstColumnSubringEquiv R M = (M.1 0 0, M.1 1 0) :=
  rfl

@[simp, grind =]
theorem firstColumnSubringEquiv_symm_apply (p : R × R) :
    ((firstColumnSubringEquiv R).symm p : _root_.Matrix (Fin 2) (Fin 2) R) =
      _root_.Matrix.of fun i j : Fin 2 ↦ if j = 0 then (if i = 0 then p.1 else p.2) else 0 :=
  rfl

/-- The `2 × 2` first-column matrix subring over `ZMod 2` has cardinality `4`. -/
theorem card_firstColumnSubring_zmod_two :
    Nat.card ↥(firstColumnSubring (ZMod 2)) = 4 := by
  rw [Nat.card_congr (firstColumnSubringEquiv (ZMod 2)), Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card]

end FirstColumnSubring

end Matrix

end Papers.arxiv_2604_23423
