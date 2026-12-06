module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Michael Johnson, Richard
   Buckland, "Counting Votes with Multisets", arXiv:2606.05218 (v1),
   https://arxiv.org/abs/2606.05218v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Finsupp.Accumulation
public import PaperLib.Data.Finsupp.Mass
public import Mathlib.Data.Fintype.Sum

/-!
# Multisets and Accumulation (Sections 2 and 3)

This module formalizes Sections 2 and 3 of Bart Jacobs, Michael Johnson, and Richard Buckland,
"Counting Votes with Multisets" (`arXiv:2606.05218v1`), under standard Lean axioms. It sets up
natural-number-valued multisets `NatMlt X` via finitely supported functions `X →₀ ℕ`, ket
notation `ket n x`, total size `mltSize` and `mltSizeHom`, the universal property `natMltLift` of
`NatMlt X` as the free commutative additive monoid on `X`, the urn and preferendum examples, and
list accumulation `acc : Lst X → NatMlt X` with its monoid homomorphism properties.

## Main declarations

- `Papers.arxiv_2606_05218.NatMlt`, `Papers.arxiv_2606_05218.ket`,
  `Papers.arxiv_2606_05218.mltSize`, `Papers.arxiv_2606_05218.mltSizeHom`,
  `Papers.arxiv_2606_05218.natMltLift`: natural-number multisets, ket generators, size map, and
  free commutative additive monoid universal property.
- `Papers.arxiv_2606_05218.Colour`, `Papers.arxiv_2606_05218.Colour4`,
  `Papers.arxiv_2606_05218.urnChartExample`,
  `Papers.arxiv_2606_05218.urnChartExample_bar_heights`,
  `Papers.arxiv_2606_05218.urnChartExample_size`, `Papers.arxiv_2606_05218.mltConv_order`,
  `Papers.arxiv_2606_05218.mltConv_zero`, `Papers.arxiv_2606_05218.mltAddEqn`,
  `Papers.arxiv_2606_05218.urnLeft`, `Papers.arxiv_2606_05218.urnRight`,
  `Papers.arxiv_2606_05218.urnJoin_eq`, `Papers.arxiv_2606_05218.urnJoin_size`: urn
  illustrations and multiset arithmetic conventions.
- `Papers.arxiv_2606_05218.Cand4`, `Papers.arxiv_2606_05218.threeOptionBallot`,
  `Papers.arxiv_2606_05218.threeOptionVotes`,
  `Papers.arxiv_2606_05218.threeOptionVotes_allDistinct`,
  `Papers.arxiv_2606_05218.threeOptionTally`, `Papers.arxiv_2606_05218.threeOptionEx_eq`,
  `Papers.arxiv_2606_05218.threeOptionEx_winner`: four-candidate preferendum tally.
- `Papers.arxiv_2606_05218.Lst`, `Papers.arxiv_2606_05218.acc`,
  `Papers.arxiv_2606_05218.accMonoidHom`, `Papers.arxiv_2606_05218.YesNo`,
  `Papers.arxiv_2606_05218.accExEqn`, `Papers.arxiv_2606_05218.polling_three_boxes`: list
  accumulation, monoid homomorphism structure, yes/no referendum count, and multi-box ballot
  tallying.

## Source correspondence

- `multiset-counting.tex` (`arXiv:2606.05218v1`):
  - Section 2 (`multiset-counting.tex:206-565`) and Notation 2.2 (`multiset-counting.tex:486-512`):
    `NatMlt`, `ket`, `mltSize`, `mltSizeHom`, `natMltLift`, and their algebraic and
    universal-property identities.
  - Figure 1 (`multiset-counting.tex:215-278`, with `urn432.png`): `Colour`, `Colour4`,
    `urnChartExample`, `urnChartExample_bar_heights`, `urnChartExample_size`.
  - Convention 2.1 (`multiset-counting.tex:316-357`) and Equation (1)
    (`multiset-counting.tex:344-351`): `ket_add_comm`, `ket_zero_add`, `ket_add_ket`,
    `mltConv_order`, `mltConv_zero`, `mltAddEqn`.
  - Figure 2 (`multiset-counting.tex:361-465`): `urnLeft`, `urnRight`, `urnJoin_eq`, `urnJoin_size`.
  - Example 2.3 (`multiset-counting.tex:528-565`): `Cand4`, `threeOptionBallot`,
    `threeOptionVotes`, `threeOptionVotes_allDistinct`, `threeOptionTally`, `threeOptionEx_eq`,
    `threeOptionEx_winner`.
  - Section 3 (`multiset-counting.tex:569-680`), Notation 3.1 (`multiset-counting.tex:600-634`),
    and Equation (3) (`multiset-counting.tex:638-649`): `Lst`, `acc`, `acc_nil`, `acc_cons`,
    `acc_singleton`, `acc_append`, `acc_apply`, `mltSize_acc`, `accMonoidHom`,
    `polling_three_boxes`.
  - Equation (2) (`multiset-counting.tex:577-584`): `YesNo`, `accExEqn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05218

/-! ### Multisets, kets, size, and free commutative monoid structure -/

/-- The type `NatMlt X` of finite multisets over `X` with natural-number multiplicities,
represented as finitely supported functions `X →₀ ℕ`. -/
@[nolint defsWithUnderscore] abbrev NatMlt (X : Type*) := X →₀ ℕ

/-- The ket multiset `ket n x` assigning multiplicity `n : ℕ` to `x : X` and `0` to all other
elements. -/
@[expose, nolint defsWithUnderscore] noncomputable def ket {X : Type*} (n : ℕ) (x : X) :
    NatMlt X :=
  Finsupp.single x n

/-- Definitional unfolding of `ket`. -/
theorem ket_def {X : Type*} (n : ℕ) (x : X) : ket n x = Finsupp.single x n :=
  rfl

/-- Pointwise multiplicity of `ket n x` at `y : X`. -/
@[simp]
theorem ket_apply {X : Type*} [DecidableEq X] (n : ℕ) (x y : X) :
    ket n x y = if x = y then n else 0 :=
  Finsupp.single_apply

/-- A ket with zero multiplicity equals the empty multiset `0`. -/
@[simp]
theorem ket_zero {X : Type*} (x : X) : ket 0 x = 0 :=
  Finsupp.single_zero x

/-- Adding two kets with the same element adds their multiplicities. -/
@[simp]
theorem ket_add_ket {X : Type*} (m n : ℕ) (x : X) :
    ket m x + ket n x = ket (m + n) x :=
  (Finsupp.single_add x m n).symm

/-- Addition of kets is commutative. -/
theorem ket_add_comm {X : Type*} (m n : ℕ) (x y : X) :
    ket m x + ket n y = ket n y + ket m x :=
  add_comm _ _

/-- Adding a zero-multiplicity ket on the left leaves a multiset unchanged. -/
theorem ket_zero_add {X : Type*} (x : X) (φ : NatMlt X) :
    ket 0 x + φ = φ := by
  simp

/-- The total size `mltSize φ` of a multiset `φ : NatMlt X`, given by the sum of all its
multiplicities. -/
@[expose, nolint defsWithUnderscore] noncomputable def mltSize {X : Type*} (φ : NatMlt X) : ℕ :=
  Finsupp.totalMass φ

/-- Definitional unfolding of `mltSize`. -/
theorem mltSize_def {X : Type*} (φ : NatMlt X) :
    mltSize φ = Finsupp.totalMass φ :=
  rfl

/-- The empty multiset has size `0`. -/
@[simp]
theorem mltSize_zero {X : Type*} : mltSize (0 : NatMlt X) = 0 :=
  Finsupp.totalMass_zero

/-- The size of a sum of multisets equals the sum of their sizes. -/
@[simp]
theorem mltSize_add {X : Type*} (φ ψ : NatMlt X) :
    mltSize (φ + ψ) = mltSize φ + mltSize ψ :=
  Finsupp.totalMass_add φ ψ

/-- The size of a singleton ket `ket n x` is `n`. -/
@[simp]
theorem mltSize_ket {X : Type*} (n : ℕ) (x : X) :
    mltSize (ket n x) = n :=
  Finsupp.totalMass_single x n

/-- The multiset size map `NatMlt X →+ ℕ` as an additive monoid homomorphism. -/
@[expose, nolint defsWithUnderscore] noncomputable def mltSizeHom (X : Type*) : NatMlt X →+ ℕ :=
  Finsupp.totalMass

/-- Evaluating `mltSizeHom X` on a multiset `φ` yields `mltSize φ`. -/
@[simp]
theorem mltSizeHom_apply {X : Type*} (φ : NatMlt X) :
    mltSizeHom X φ = mltSize φ :=
  rfl

/-- The universal property of `NatMlt X` as the free commutative additive monoid on `X`: maps
`X → M` into an additive commutative monoid `M` correspond via an additive equivalence to
additive monoid homomorphisms `NatMlt X →+ M`. -/
@[expose, nolint defsWithUnderscore] noncomputable def natMltLift {X M : Type*} [AddCommMonoid M] :
    (X → M) ≃+ (NatMlt X →+ M) :=
  Finsupp.freeAddCommMonoidLift

/-- Evaluating `natMltLift g` on a unit ket `ket 1 x` returns `g x`. -/
@[simp]
theorem natMltLift_apply_ket {X M : Type*} [AddCommMonoid M] (g : X → M) (x : X) :
    natMltLift g (ket 1 x) = g x :=
  Finsupp.freeAddCommMonoidLift_apply_single g x

/-- Evaluating `natMltLift g` on `ket n x` returns `n • g x`. -/
theorem natMltLift_ket {X M : Type*} [AddCommMonoid M] (g : X → M) (n : ℕ) (x : X) :
    natMltLift g (ket n x) = n • g x :=
  Finsupp.freeAddCommMonoidLift_single g x n

/-- Evaluating the inverse of `natMltLift` on `f : NatMlt X →+ M` recovers
`fun x ↦ f (ket 1 x)`. -/
@[simp]
theorem natMltLift_symm_apply {X M : Type*} [AddCommMonoid M]
    (f : NatMlt X →+ M) (x : X) :
    natMltLift.symm f x = f (ket 1 x) :=
  rfl

/-- Uniqueness in the universal property of `NatMlt X`: any additive monoid homomorphism
`f : NatMlt X →+ M` agreeing with `g` on all unit kets `ket 1 x` equals `natMltLift g`. -/
theorem natMltLift_unique {X M : Type*} [AddCommMonoid M] {g : X → M}
    (f : NatMlt X →+ M) (hf : ∀ x, f (ket 1 x) = g x) :
    f = natMltLift g :=
  Finsupp.freeAddCommMonoidLift_unique f hf

/-! ### Urn illustrations and ket arithmetic conventions -/

/-- Three ball colours (or options) `R` (red), `B` (blue), and `G` (green). -/
inductive Colour
  /-- Red. -/
  | R
  /-- Blue. -/
  | B
  /-- Green. -/
  | G
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqColour

/-- `Fintype` instance for `Colour`. -/
@[nolint defsWithUnderscore] instance : Fintype Colour :=
  ⟨{.R, .B, .G}, fun c ↦ by cases c <;> simp⟩

/-- Four ball colours `R` (red), `B` (blue), `G` (green), and `Y` (yellow). -/
inductive Colour4
  /-- Red. -/
  | R
  /-- Blue. -/
  | B
  /-- Green. -/
  | G
  /-- Yellow. -/
  | Y
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqColour4

/-- `Fintype` instance for `Colour4`. -/
@[nolint defsWithUnderscore] instance : Fintype Colour4 :=
  ⟨{.R, .B, .G, .Y}, fun c ↦ by cases c <;> simp⟩

/-- The urn multiset `4|R⟩ + 3|B⟩ + 2|G⟩` with four red, three blue, and two green balls. -/
@[nolint defsWithUnderscore] noncomputable def urnChartExample : NatMlt Colour :=
  ket 4 .R + ket 3 .B + ket 2 .G

/-- Pointwise multiplicity of `c : Colour` in `urnChartExample`. -/
@[simp]
theorem urnChartExample_apply (c : Colour) :
    urnChartExample c = match c with | .R => 4 | .B => 3 | .G => 2 := by
  cases c <;> simp [urnChartExample]

/-- The bar heights for `urnChartExample` are `4` for `R`, `3` for `B`, and `2` for `G`. -/
theorem urnChartExample_bar_heights :
    urnChartExample .R = 4 ∧ urnChartExample .B = 3 ∧ urnChartExample .G = 2 := by
  simp

/-- The total number of balls in `urnChartExample` is `9`. -/
theorem urnChartExample_size : mltSize urnChartExample = 9 := by
  simp [urnChartExample]

/-- Order-independence of ket summation for the urn multiset `4|R⟩ + 3|B⟩ + 2|G⟩`. -/
theorem mltConv_order :
    ket 4 Colour.R + ket 3 .B + ket 2 .G = ket 2 .G + ket 3 .B + ket 4 .R ∧
      ket 2 Colour.G + ket 3 .B + ket 4 .R = ket 3 .B + ket 2 .G + ket 4 .R := by
  constructor <;> ac_rfl

/-- Omitting a zero-multiplicity ket `0|Y⟩` leaves the multiset unchanged. -/
theorem mltConv_zero :
    ket 0 Colour4.Y + ket 4 .R + ket 3 .B + ket 2 .G =
      ket 4 .R + ket 3 .B + ket 2 .G := by
  simp

/-- Combining kets with the same element: `2|R⟩ + 2|G⟩ + 3|B⟩ + 2|R⟩ = 4|R⟩ + 3|B⟩ + 2|G⟩`. -/
theorem mltAddEqn :
    ket 2 Colour.R + ket 2 .G + ket 3 .B + ket 2 .R =
      ket 4 .R + ket 3 .B + ket 2 .G := by
  ext c
  cases c <;> simp

/-- The left urn multiset `4|R⟩ + 3|B⟩ + 2|G⟩` in the urn-addition illustration. -/
@[nolint defsWithUnderscore] noncomputable def urnLeft : NatMlt Colour :=
  ket 4 .R + ket 3 .B + ket 2 .G

/-- Pointwise multiplicity of `c : Colour` in `urnLeft`. -/
@[simp]
theorem urnLeft_apply (c : Colour) :
    urnLeft c = match c with | .R => 4 | .B => 3 | .G => 2 := by
  cases c <;> simp [urnLeft]

/-- The right urn multiset `1|R⟩ + 2|B⟩ + 3|G⟩` in the urn-addition illustration. -/
@[nolint defsWithUnderscore] noncomputable def urnRight : NatMlt Colour :=
  ket 1 .R + ket 2 .B + ket 3 .G

/-- Pointwise multiplicity of `c : Colour` in `urnRight`. -/
@[simp]
theorem urnRight_apply (c : Colour) :
    urnRight c = match c with | .R => 1 | .B => 2 | .G => 3 := by
  cases c <;> simp [urnRight]

/-- Joining `urnLeft` and `urnRight` yields `5|R⟩ + 5|B⟩ + 5|G⟩`. -/
theorem urnJoin_eq :
    urnLeft + urnRight = ket 5 Colour.R + ket 5 .B + ket 5 .G := by
  ext c
  cases c <;> simp

/-- The joined urn `urnLeft + urnRight` contains `15` balls in total. -/
theorem urnJoin_size : mltSize (urnLeft + urnRight) = 15 := by
  simp [urnLeft, urnRight]

/-! ### Four-candidate preferendum example -/

/-- Four election options `a`, `b`, `c`, and `d`. -/
inductive Cand4
  /-- Option `a`. -/
  | a
  /-- Option `b`. -/
  | b
  /-- Option `c`. -/
  | c
  /-- Option `d`. -/
  | d
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqCand4

/-- `Fintype` instance for `Cand4`. -/
@[nolint defsWithUnderscore] instance : Fintype Cand4 :=
  ⟨{.a, .b, .c, .d}, fun x ↦ by cases x <;> simp⟩

/-- Weighted preferendum ballot `3|x⟩ + 2|y⟩ + 1|z⟩` giving weight `3` to first choice `x`,
weight `2` to second choice `y`, and weight `1` to third choice `z`. -/
@[nolint defsWithUnderscore] noncomputable def threeOptionBallot (x y z : Cand4) : NatMlt Cand4 :=
  ket 3 x + ket 2 y + ket 1 z

/-- Pointwise evaluation of `threeOptionBallot x y z` at candidate `w : Cand4`. -/
@[simp]
theorem threeOptionBallot_apply (x y z w : Cand4) :
    threeOptionBallot x y z w =
      (if x = w then 3 else 0) + (if y = w then 2 else 0) + (if z = w then 1 else 0) := by
  simp [threeOptionBallot]

/-- The list of seven preference triples `(d,a,c), (a,b,d), (c,a,b), (d,a,c), (c,b,a),
(a,b,c), (d,b,c)`. -/
@[expose, nolint defsWithUnderscore] def threeOptionVotes : List (Cand4 × Cand4 × Cand4) :=
  [(.d, .a, .c), (.a, .b, .d), (.c, .a, .b), (.d, .a, .c),
   (.c, .b, .a), (.a, .b, .c), (.d, .b, .c)]

/-- Length of `threeOptionVotes`. -/
@[simp]
theorem threeOptionVotes_length : threeOptionVotes.length = 7 :=
  rfl

/-- Every vote triple `(x, y, z)` in `threeOptionVotes` has pairwise distinct options. -/
theorem threeOptionVotes_allDistinct :
    ∀ v ∈ threeOptionVotes, v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.1 ≠ v.2.2 := by
  intro v hv
  simp only [threeOptionVotes, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Total tally multiset obtained by summing `threeOptionBallot` over `threeOptionVotes`. -/
@[nolint defsWithUnderscore] noncomputable def threeOptionTally : NatMlt Cand4 :=
  (threeOptionVotes.map fun v ↦ threeOptionBallot v.1 v.2.1 v.2.2).sum

/-- Pointwise tally of candidate `w : Cand4` in `threeOptionTally`. -/
@[simp]
theorem threeOptionTally_apply (w : Cand4) :
    threeOptionTally w = match w with | .a => 13 | .b => 9 | .c => 10 | .d => 10 := by
  cases w <;> simp [threeOptionTally, threeOptionVotes]

/-- The seven-vote preferendum evaluates to `13|a⟩ + 9|b⟩ + 10|c⟩ + 10|d⟩`. -/
theorem threeOptionEx_eq :
    threeOptionTally = ket 13 .a + ket 9 .b + ket 10 .c + ket 10 .d := by
  ext w
  cases w <;> simp

/-- Option `a` strictly outperforms every other option in `threeOptionTally`. -/
theorem threeOptionEx_winner :
    ∀ x : Cand4, x ≠ .a → threeOptionTally x < threeOptionTally .a := by
  intro x hx
  cases x
  · exact absurd rfl hx
  · simp
  · simp
  · simp

/-! ### List accumulation and ballot-box homomorphism -/

/-- The type `Lst X` of finite lists over `X`. -/
@[nolint defsWithUnderscore] abbrev Lst (X : Type*) := List X

/-- The accumulation function `acc : Lst X → NatMlt X` turning a list into a multiset by counting
occurrences of each element. -/
@[expose, nolint defsWithUnderscore] noncomputable def acc {X : Type*} (l : Lst X) : NatMlt X :=
  l.toFinsuppCount

/-- Definitional unfolding of `acc`. -/
theorem acc_def {X : Type*} (l : Lst X) : acc l = l.toFinsuppCount :=
  rfl

/-- Accumulating the empty list `[]` yields the empty multiset `0`. -/
@[simp]
theorem acc_nil {X : Type*} : acc ([] : Lst X) = 0 :=
  List.toFinsuppCount_nil

/-- Accumulating `x :: l` adds `ket 1 x` to `acc l`. -/
@[simp]
theorem acc_cons {X : Type*} (x : X) (l : Lst X) :
    acc (x :: l) = ket 1 x + acc l :=
  List.toFinsuppCount_cons x l

/-- Accumulating a singleton list `[x]` yields `ket 1 x`. -/
@[simp 1100]
theorem acc_singleton {X : Type*} (x : X) :
    acc [x] = ket 1 x :=
  List.toFinsuppCount_singleton x

/-- Accumulation maps list concatenation `l₁ ++ l₂` to multiset addition `acc l₁ + acc l₂`. -/
@[simp]
theorem acc_append {X : Type*} (l₁ l₂ : Lst X) :
    acc (l₁ ++ l₂) = acc l₁ + acc l₂ :=
  List.toFinsuppCount_append l₁ l₂

/-- Pointwise multiplicity of `x : X` in `acc l` equals `l.count x`. -/
theorem acc_apply {X : Type*} [DecidableEq X] (l : Lst X) (x : X) :
    acc l x = l.count x :=
  List.toFinsuppCount_apply l x

/-- The total size of `acc l` equals the list length `l.length`. -/
@[simp]
theorem mltSize_acc {X : Type*} (l : Lst X) :
    mltSize (acc l) = l.length :=
  List.totalMass_toFinsuppCount l

/-- Accumulation as a monoid homomorphism `FreeMonoid X →* Multiplicative (NatMlt X)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def accMonoidHom (X : Type*) :
    FreeMonoid X →* Multiplicative (NatMlt X) :=
  FreeMonoid.toFinsuppHom X

/-- Evaluating `accMonoidHom X` on a generator `FreeMonoid.of x` returns
`Multiplicative.ofAdd (ket 1 x)`. -/
@[simp]
theorem accMonoidHom_of {X : Type*} (x : X) :
    accMonoidHom X (FreeMonoid.of x) = Multiplicative.ofAdd (ket 1 x) :=
  rfl

/-- Evaluating `accMonoidHom X` on `FreeMonoid.ofList l` returns
`Multiplicative.ofAdd (acc l)`. -/
@[simp]
theorem accMonoidHom_ofList {X : Type*} (l : Lst X) :
    accMonoidHom X (FreeMonoid.ofList l) = Multiplicative.ofAdd (acc l) :=
  FreeMonoid.toFinsuppHom_ofList l

/-- Binary yes/no ballot options `Y` (yes) and `N` (no). -/
inductive YesNo
  /-- Yes. -/
  | Y
  /-- No. -/
  | N
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqYesNo

/-- `Fintype` instance for `YesNo`. -/
@[nolint defsWithUnderscore] instance : Fintype YesNo :=
  ⟨{.Y, .N}, fun b ↦ by cases b <;> simp⟩

/-- Accumulating the ten-ballot sequence `[Y, Y, N, Y, N, N, N, Y, Y, Y]` yields
`6|Y⟩ + 4|N⟩`. -/
theorem accExEqn :
    acc [YesNo.Y, .Y, .N, .Y, .N, .N, .N, .Y, .Y, .Y] = ket 6 .Y + ket 4 .N := by
  ext b
  cases b <;> simp

/-- Counting three ballot boxes `l₁`, `l₂`, `l₃` separately and summing the resulting multisets
agrees with concatenating the three lists first and accumulating once. -/
theorem polling_three_boxes {X : Type*} (l₁ l₂ l₃ : Lst X) :
    acc l₁ + acc l₂ + acc l₃ = acc (l₁ ++ l₂ ++ l₃) := by
  simp [add_assoc]

end Papers.arxiv_2606_05218
