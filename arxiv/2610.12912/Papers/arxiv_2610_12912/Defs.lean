module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Core Definitions for Product and Quotient Set Dominance in Finite Groups

Foundational definitions for Amit et al., *Product and Quotient Set Dominance in Finite Groups*
(`arXiv:2610.12912v1`), on Mathlib's `Finset`, `Group`/`AddGroup`, `Subgroup.center`, `orderOf`,
and `Digraph`: `prodSet`/`sumSet`, `quotSet`/`diffSet`, `IsMPTQ`/`IsMSTD`, `IsMQTP`/`IsMDTS`,
`IsBalancedProdQuot`/`IsBalancedSumDiff`, `prodQuotDiff`/`sumDiffDiff`, `MulEquiv`/`AddEquiv`
transfer, group counts, dominance, `momentSum`/`rawMoment`, `involutionCount`, `centerCard`,
`squareCentralCount`, `squareRootCount`, forbiddance digraphs, and concrete witnesses.

## Main declarations

- `prodSet`, `sumSet`, `quotSet`, `diffSet`, `IsMPTQ`,
  `IsMSTD`, `IsMQTP`, `IsMDTS`, `IsBalancedProdQuot`,
  `IsBalancedSumDiff`, `prodQuotDiff`, `sumDiffDiff`
- `mptqCount`, `mqtpCount`, `balancedCount`, `IsProductDominant`,
  `IsQuotientDominant`, `IsBalancedGroup`, `momentSum`, `rawMoment`,
  `involutionCount`, `centerCard`, `squareCentralCount`, `squareRootCount`
- `forbProdDigraph`, `forbQuotDigraph`, `forbPPDigraph`,
  `forbQQDigraph`, `forbPQDigraph`, `forbGenDigraph`

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`): Section 1.1 (`lines 150-180`),
Section 1.2, Section 3,
Section 4 (`lines 579-586`), and Section 8 (`lines 1256-1261`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12912

open scoped Finset

private lemma card_filter_bij {α β : Type*} [Fintype α] [Fintype β]
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (e : α ≃ β) (he : ∀ a, p a ↔ q (e a)) : #{a : α | p a} = #{b : β | q b} := by
  refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact (he a).mp ha
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (he (e.symm b)).mpr (by simpa)

private lemma exists_inter_of_two_mul_card_gt {G : Type*} [Fintype G] {A B : Finset G}
    (hcard : Fintype.card G < 2 * A.card) (hB : B.card = A.card) : ∃ x ∈ A, x ∈ B := by
  classical
  have hnot : ¬ Disjoint A B := fun hdisj ↦ by
    have hle : (A ∪ B).card ≤ Fintype.card G := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hB, ← two_mul] at hle; exact hcard.not_ge hle
  exact Finset.not_disjoint_iff.mp hnot


section Group
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The product set `AA := {x * y | x ∈ A, y ∈ A}` of a finite subset `A ⊆ G`. -/
@[expose, to_additive /-- The sumset `A + A := {x + y | x ∈ A, y ∈ A}` of `A ⊆ G`. -/]
noncomputable def prodSet (A : Finset G) : Finset G := by classical exact A * A
/-- Definitional characterization of `prodSet` as `A * A`. -/
@[to_additive /-- Definitional characterization of `sumSet` as `A + A`. -/]
lemma prodSet_def [DecidableEq G] (A : Finset G) : (prodSet A) = A * A := by
  ext g; simp [prodSet, Finset.mem_mul]
/-- Membership characterization for `prodSet`. -/
@[to_additive /-- Membership characterization for `sumSet`. -/, simp, grind =]
theorem mem_prodSet_iff {g : G} {A : Finset G} :
    g ∈ (prodSet A) ↔ ∃ x ∈ A, ∃ y ∈ A, x * y = g := by
  classical simpa [prodSet] using Finset.mem_mul

/-- The right quotient set `AA⁻¹ := {x * y⁻¹ | x ∈ A, y ∈ A}` of `A ⊆ G`. -/
@[expose, to_additive diffSet
  /-- The difference set `A - A := {x - y | x ∈ A, y ∈ A}` of `A ⊆ G`. -/]
noncomputable def quotSet (A : Finset G) : Finset G := by classical exact A / A
/-- Definitional characterization of `quotSet` as `A / A`. -/
@[to_additive diffSet_def /-- Definitional characterization of `diffSet` as `A - A`. -/]
lemma quotSet_def [DecidableEq G] (A : Finset G) : (quotSet A) = A / A := by
  ext g; simp [quotSet, Finset.mem_div]
@[to_additive]
private lemma mem_quotSet_div_iff {g : G} {A : Finset G} :
    g ∈ (quotSet A) ↔ ∃ x ∈ A, ∃ y ∈ A, x / y = g := by
  classical simpa [quotSet] using Finset.mem_div
/-- Membership characterization for `quotSet`. -/
@[simp, grind =] theorem mem_quotSet_iff {g : G} {A : Finset G} :
    g ∈ (quotSet A) ↔ ∃ x ∈ A, ∃ y ∈ A, x * y⁻¹ = g := by
  simpa [div_eq_mul_inv] using (mem_quotSet_div_iff (g := g) (A := A))
/-- Membership characterization for `diffSet`. -/
@[simp, grind =] theorem mem_diffSet_iff {A : Type*} [AddGroup A] {g : A} {S : Finset A} :
    g ∈ (diffSet S) ↔ ∃ x ∈ S, ∃ y ∈ S, x - y = g := by
  classical simpa [diffSet] using Finset.mem_sub

/-- The product set of `∅` is `∅`. -/
@[to_additive /-- The sumset of `∅` is `∅`. -/, simp]
theorem prodSet_empty : (prodSet (∅ : Finset G)) = ∅ := by classical simp [prodSet_def]
/-- The quotient set of `∅` is `∅`. -/
@[to_additive diffSet_empty /-- The difference set of `∅` is `∅`. -/, simp]
theorem quotSet_empty : (quotSet (∅ : Finset G)) = ∅ := by classical simp [quotSet_def]
/-- The product set of `{x}` is `{x * x}`. -/
@[to_additive /-- The sumset of `{x}` is `{x + x}`. -/, simp]
theorem prodSet_singleton (x : G) : (prodSet ({x} : Finset G)) = {x * x} := by
  classical simp [prodSet_def]
/-- The quotient set of `{x}` is `{1}`. -/
@[to_additive diffSet_singleton /-- The difference set of `{x}` is `{0}`. -/, simp]
theorem quotSet_singleton (x : G) : (quotSet ({x} : Finset G)) = {1} := by
  classical simp [quotSet_def]
/-- The product of any two elements of `A` belongs to `(prodSet A)`. -/
@[to_additive /-- The sum of any two elements of `A` belongs to `(sumSet A)`. -/]
theorem mul_mem_prodSet {A : Finset G} {x y : G} (hx : x ∈ A) (hy : y ∈ A) : x * y ∈ (prodSet A) :=
  mem_prodSet_iff.mpr ⟨x, hx, y, hy, rfl⟩

/-- A finite subset `A ⊆ G` is MPTQ if `#(AA⁻¹) < #(AA)`. -/
@[expose, to_additive IsMSTD /-- A finite subset `A ⊆ G` is MSTD if `#(A - A) < #(A + A)`. -/]
def IsMPTQ (A : Finset G) : Prop := (quotSet A).card < (prodSet A).card
/-- Definitional unfolding of `IsMPTQ`. -/
@[to_additive isMSTD_def /-- Definitional unfolding of `IsMSTD`. -/]
lemma isMPTQ_def (A : Finset G) : IsMPTQ A = ((quotSet A).card < (prodSet A).card) := rfl
/-- Characterization of `IsMPTQ`. -/
@[to_additive isMSTD_iff /-- Characterization of `IsMSTD`. -/, simp, grind =]
theorem isMPTQ_iff (A : Finset G) : IsMPTQ A ↔ (quotSet A).card < (prodSet A).card := .rfl

/-- A finite subset `A ⊆ G` is MQTP if `#(AA) < #(AA⁻¹)`. -/
@[expose, to_additive IsMDTS /-- A finite subset `A ⊆ G` is MDTS if `#(A + A) < #(A - A)`. -/]
def IsMQTP (A : Finset G) : Prop := (prodSet A).card < (quotSet A).card
/-- Definitional unfolding of `IsMQTP`. -/
@[to_additive isMDTS_def /-- Definitional unfolding of `IsMDTS`. -/]
lemma isMQTP_def (A : Finset G) : IsMQTP A = ((prodSet A).card < (quotSet A).card) := rfl
/-- Characterization of `IsMQTP`. -/
@[to_additive isMDTS_iff /-- Characterization of `IsMDTS`. -/, simp, grind =]
theorem isMQTP_iff (A : Finset G) : IsMQTP A ↔ (prodSet A).card < (quotSet A).card := .rfl

/-- A finite subset `A ⊆ G` is balanced if `#(AA) = #(AA⁻¹)`. -/
@[expose, to_additive IsBalancedSumDiff /-- `A ⊆ G` is balanced if `#(A + A) = #(A - A)`. -/]
def IsBalancedProdQuot (A : Finset G) : Prop := (prodSet A).card = (quotSet A).card
/-- Definitional unfolding of `IsBalancedProdQuot`. -/
@[to_additive isBalancedSumDiff_def /-- Definitional unfolding of `IsBalancedSumDiff`. -/]
lemma isBalancedProdQuot_def (A : Finset G) :
    IsBalancedProdQuot A = ((prodSet A).card = (quotSet A).card) := rfl
/-- Characterization of `IsBalancedProdQuot`. -/
@[to_additive isBalancedSumDiff_iff /-- Characterization of `IsBalancedSumDiff`. -/,
  simp, grind =]
theorem isBalancedProdQuot_iff (A : Finset G) :
    IsBalancedProdQuot A ↔ (prodSet A).card = (quotSet A).card := .rfl

/-- The signed size difference `d(A) := #(AA) - #(AA⁻¹)` of `A ⊆ G`. -/
@[expose, to_additive sumDiffDiff
  /-- The signed difference `d(A) := #(A + A) - #(A - A)` of `A`. -/]
noncomputable def prodQuotDiff (A : Finset G) : ℤ := ((prodSet A).card : ℤ) - ((quotSet A).card : ℤ)
/-- Definitional unfolding of `prodQuotDiff`. -/
@[to_additive sumDiffDiff_def /-- Definitional unfolding of `sumDiffDiff`. -/]
lemma prodQuotDiff_def (A : Finset G) :
    (prodQuotDiff A) = ((prodSet A).card : ℤ) - ((quotSet A).card : ℤ) := rfl
/-- `0 < (prodQuotDiff A)` holds if and only if `A` is MPTQ. -/
@[to_additive zero_lt_sumDiffDiff_iff /-- `0 < (sumDiffDiff A)` iff `A` is MSTD. -/]
theorem zero_lt_prodQuotDiff_iff (A : Finset G) : 0 < (prodQuotDiff A) ↔ IsMPTQ A := by
  rw [prodQuotDiff_def, isMPTQ_iff]; omega
/-- `(prodQuotDiff A) < 0` holds if and only if `A` is MQTP. -/
@[to_additive sumDiffDiff_lt_zero_iff /-- `(sumDiffDiff A) < 0` iff `A` is MDTS. -/]
theorem prodQuotDiff_lt_zero_iff (A : Finset G) : (prodQuotDiff A) < 0 ↔ IsMQTP A := by
  rw [prodQuotDiff_def, isMQTP_iff]; omega
/-- `(prodQuotDiff A) = 0` holds if and only if `A` is balanced. -/
@[to_additive sumDiffDiff_eq_zero_iff /-- `(sumDiffDiff A) = 0` iff `A` is balanced. -/]
theorem prodQuotDiff_eq_zero_iff (A : Finset G) :
    (prodQuotDiff A) = 0 ↔ IsBalancedProdQuot A := by
  rw [prodQuotDiff_def, isBalancedProdQuot_iff]; omega
/-- Every finite subset `A ⊆ G` is MPTQ, MQTP, or balanced. -/
@[to_additive isMSTD_or_isMDTS_or_isBalancedSumDiff
  /-- Every finite subset `A ⊆ G` is MSTD, MDTS, or balanced. -/]
theorem isMPTQ_or_isMQTP_or_isBalancedProdQuot (A : Finset G) :
    IsMPTQ A ∨ IsMQTP A ∨ IsBalancedProdQuot A := by
  rcases lt_trichotomy (quotSet A).card (prodSet A).card with h | h | h
  exacts [.inl h, .inr (.inr h.symm), .inr (.inl h)]
/-- An MPTQ subset is not MQTP. -/
@[to_additive IsMSTD.not_isMDTS /-- An MSTD subset is not MDTS. -/]
theorem IsMPTQ.not_isMQTP {A : Finset G} (h : IsMPTQ A) : ¬ IsMQTP A := by
  rw [isMPTQ_iff] at h; rw [isMQTP_iff]; omega
/-- An MPTQ subset is not balanced. -/
@[to_additive IsMSTD.not_isBalancedSumDiff /-- An MSTD subset is not balanced. -/]
theorem IsMPTQ.not_isBalancedProdQuot {A : Finset G} (h : IsMPTQ A) : ¬ IsBalancedProdQuot A := by
  rw [isMPTQ_iff] at h; rw [isBalancedProdQuot_iff]; omega
/-- An MQTP subset is not balanced. -/
@[to_additive IsMDTS.not_isBalancedSumDiff /-- An MDTS subset is not balanced. -/]
theorem IsMQTP.not_isBalancedProdQuot {A : Finset G} (h : IsMQTP A) : ¬ IsBalancedProdQuot A := by
  rw [isMQTP_iff] at h; rw [isBalancedProdQuot_iff]; omega

/-- Every subset of cardinality at most `1` is balanced. -/
@[to_additive isBalancedSumDiff_of_card_le_one /-- Every subset of cardinality ≤ `1` is balanced.
-/]
theorem isBalancedProdQuot_of_card_le_one {A : Finset G} (h : A.card ≤ 1) :
    IsBalancedProdQuot A := by
  rw [isBalancedProdQuot_iff]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · obtain rfl := Finset.card_eq_zero.mp h0; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simp
/-- If `∀ x : G, x⁻¹ = x`, then every subset has identical quotient and product sets. -/
@[to_additive diffSet_eq_sumSet_of_forall_neg_eq_self
  /-- If `∀ x : G, -x = x`, then every subset has identical difference and sumsets. -/]
theorem quotSet_eq_prodSet_of_forall_inv_eq_self (hinv : ∀ x : G, x⁻¹ = x) (A : Finset G) :
    (quotSet A) = (prodSet A) := by
  ext g; simp only [mem_quotSet_div_iff, mem_prodSet_iff, div_eq_mul_inv, hinv]
/-- If `∀ x : G, x⁻¹ = x`, then every subset is balanced. -/
@[to_additive isBalancedSumDiff_of_forall_neg_eq_self
  /-- If `∀ x : G, -x = x`, then every subset is balanced. -/]
theorem isBalancedProdQuot_of_forall_inv_eq_self (hinv : ∀ x : G, x⁻¹ = x) (A : Finset G) :
    IsBalancedProdQuot A := by
  rw [isBalancedProdQuot_iff, quotSet_eq_prodSet_of_forall_inv_eq_self hinv]

/-- Pigeonhole criterion: if `2 * A.card > Fintype.card G`, then `(prodSet A) = Finset.univ`. -/
@[to_additive sumSet_eq_univ_of_two_mul_card_gt
  /-- Pigeonhole criterion: if `2 * A.card > Fintype.card G`, then `(sumSet A) = Finset.univ`. -/]
theorem prodSet_eq_univ_of_two_mul_card_gt [Fintype G] {A : Finset G}
    (hcard : Fintype.card G < 2 * A.card) : (prodSet A) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro g
  let f : G ↪ G := ⟨fun y ↦ g * y⁻¹, fun _ _ hy ↦ inv_injective (mul_left_cancel hy)⟩
  obtain ⟨x, hxA, hxB⟩ := exists_inter_of_two_mul_card_gt hcard (Finset.card_map f)
  obtain ⟨y, hyA, hyx⟩ := Finset.mem_map.mp hxB
  exact (mul_inv_eq_iff_eq_mul.mp hyx).symm ▸ mul_mem_prodSet hxA hyA
/-- Pigeonhole criterion: if `2 * A.card > Fintype.card G`, then `(quotSet A) = Finset.univ`. -/
@[to_additive diffSet_eq_univ_of_two_mul_card_gt
  /-- Pigeonhole criterion: if `2 * A.card > Fintype.card G`, then `(diffSet A) = Finset.univ`. -/]
theorem quotSet_eq_univ_of_two_mul_card_gt [Fintype G] {A : Finset G}
    (hcard : Fintype.card G < 2 * A.card) : (quotSet A) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro g
  let f : G ↪ G := ⟨fun y ↦ g * y, mul_right_injective g⟩
  obtain ⟨x, hxA, hxB⟩ := exists_inter_of_two_mul_card_gt hcard (Finset.card_map f)
  obtain ⟨y, hyA, hyx⟩ := Finset.mem_map.mp hxB
  exact mem_quotSet_div_iff.mpr ⟨x, hxA, y, hyA, (eq_div_of_mul_eq' hyx).symm⟩
/-- Pigeonhole criterion: if `2 * A.card > Fintype.card G`, then both `(prodSet A)` and
`(quotSet A)` equal `Finset.univ`. -/
@[to_additive sumSet_and_diffSet_eq_univ_of_two_mul_card_gt
  /-- Pigeonhole criterion: if `2 * A.card > Fintype.card G`, then both `(sumSet A)` and
  `(diffSet A)` equal `Finset.univ`. -/]
theorem prodSet_and_quotSet_eq_univ_of_two_mul_card_gt [Fintype G] {A : Finset G}
    (hcard : Fintype.card G < 2 * A.card) : (prodSet A) = Finset.univ ∧ (quotSet A) = Finset.univ :=
  ⟨prodSet_eq_univ_of_two_mul_card_gt hcard, quotSet_eq_univ_of_two_mul_card_gt hcard⟩
/-- If `2 * A.card > Fintype.card G`, then `A` is balanced. -/
@[to_additive isBalancedSumDiff_of_two_mul_card_gt
  /-- If `2 * A.card > Fintype.card G`, then `A` is balanced. -/]
theorem isBalancedProdQuot_of_two_mul_card_gt [Fintype G] {A : Finset G}
    (hcard : Fintype.card G < 2 * A.card) : IsBalancedProdQuot A := by
  rw [isBalancedProdQuot_iff, prodSet_eq_univ_of_two_mul_card_gt hcard,
    quotSet_eq_univ_of_two_mul_card_gt hcard]


end Group

section CommGroup
open scoped Pointwise

variable {G : Type*} [CommGroup G]

/-- In a commutative group, replacing `A` by `A⁻¹` preserves `(prodSet A)` up to inversion. -/
@[to_additive /-- In an additive commutative group, `-A` has sumset `-((sumSet A))`. -/]
theorem prodSet_image_inv [DecidableEq G] (A : Finset G) :
    (prodSet (A.image Inv.inv)) = (prodSet A).image Inv.inv := by
  ext g; simp only [mem_prodSet_iff, Finset.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y * x, ⟨y, hy, x, hx, rfl⟩, h ▸ mul_inv_rev y x⟩,
    fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, x, hx, h ▸ (mul_inv_rev x y).symm⟩⟩
/-- In a commutative group, replacing `A` by `A⁻¹` preserves `(quotSet A)`. -/
@[to_additive diffSet_image_neg /-- In an additive commutative group, `-A` preserves `(diffSet A)`.
-/]
theorem quotSet_image_inv [DecidableEq G] (A : Finset G) :
    (quotSet (A.image Inv.inv)) = (quotSet A) := by
  ext g; simp only [mem_quotSet_div_iff, div_eq_mul_inv, Finset.mem_image,
    exists_exists_and_eq_and, inv_inv]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h ▸ mul_comm y x⁻¹⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h ▸ mul_comm y⁻¹ x⟩⟩
/-- In a commutative group, replacing `A` by `A⁻¹` preserves `(prodQuotDiff A)`. -/
@[to_additive sumDiffDiff_image_neg /-- In an additive commutative group, `-A` preserves
`(sumDiffDiff A)`. -/]
theorem prodQuotDiff_image_inv [DecidableEq G] (A : Finset G) :
    (prodQuotDiff (A.image Inv.inv)) = (prodQuotDiff A) := by
  rw [prodQuotDiff_def, prodQuotDiff_def, prodSet_image_inv, quotSet_image_inv,
    Finset.card_image_of_injective _ inv_injective]

/-- In a commutative group, every subset of cardinality at most `2` is balanced. -/
@[to_additive isBalancedSumDiff_of_card_le_two
  /-- In an additive commutative group, every subset of cardinality at most `2` is balanced. -/]
theorem isBalancedProdQuot_of_card_le_two {A : Finset G} (h : A.card ≤ 2) :
    IsBalancedProdQuot A := by
  classical
  rcases le_or_gt A.card 1 with hle1 | hgt1; · exact isBalancedProdQuot_of_card_le_one hle1
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : A.card = 2)
  have hp : (prodSet ({a, b} : Finset G)) = {a * a, a * b, b * b} := by
    ext g; simp only [mem_prodSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inl (mul_comm _ _)), .inr (.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨a, .inl rfl, a, .inl rfl, rfl⟩, ⟨a, .inl rfl, b, .inr rfl, rfl⟩,
        ⟨b, .inr rfl, b, .inr rfl, rfl⟩]
  have hq : (quotSet ({a, b} : Finset G)) = {1, a * b⁻¹, b * a⁻¹} := by
    ext g; simp only [mem_quotSet_div_iff, div_eq_mul_inv, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩
      exacts [.inl (mul_inv_cancel _), .inr (.inl rfl), .inr (.inr rfl), .inl (mul_inv_cancel _)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨a, .inl rfl, a, .inl rfl, mul_inv_cancel a⟩, ⟨a, .inl rfl, b, .inr rfl, rfl⟩,
        ⟨b, .inr rfl, a, .inl rfl, rfl⟩]
  rw [isBalancedProdQuot_iff, hp, hq]
  have h1 : a * a ≠ a * b := fun h' ↦ hab (mul_left_cancel h')
  have h2 : a * b ≠ b * b := fun h' ↦ hab (mul_right_cancel h')
  have h3 : (1 : G) ≠ a * b⁻¹ := fun h' ↦ hab (mul_inv_eq_one.mp h'.symm)
  have h4 : (1 : G) ≠ b * a⁻¹ := fun h' ↦ hab (mul_inv_eq_one.mp h'.symm).symm
  have hlhs : (a * b⁻¹) * (a * b) = a * a := by rw [mul_assoc, mul_comm a b, inv_mul_cancel_left]
  have hrhs : (b * a⁻¹) * (a * b) = b * b := by rw [mul_assoc, inv_mul_cancel_left]
  by_cases hsq : a * a = b * b
  · have hinv : a * b⁻¹ = b * a⁻¹ := by rw [← mul_left_inj (a * b), hlhs, hrhs, hsq]
    rw [hsq, Finset.insert_eq_of_mem (by simp), hinv, Finset.pair_eq_singleton,
      Finset.card_pair h2, Finset.card_pair h4]
  · have hinv : a * b⁻¹ ≠ b * a⁻¹ := fun heq ↦ hsq (by rw [← hlhs, ← hrhs, heq])
    rw [Finset.card_insert_of_notMem (by simp [h1, hsq]), Finset.card_pair h2,
      Finset.card_insert_of_notMem (by simp [h3, h4]), Finset.card_pair hinv]

/-- In an additive commutative group, translating `S` preserves `#(sumSet S)` and `#(diffSet S)`.
-/
theorem card_sumSet_and_diffSet_image_add_right {A : Type*} [AddCommGroup A] [DecidableEq A]
    (S : Finset A) (c : A) :
    (sumSet (S.image (· + c))).card = (sumSet S).card ∧
      (diffSet (S.image (· + c))).card = (diffSet S).card := by
  have hs : (sumSet (S.image (· + c))) = (sumSet S).image (· + (c + c)) := by
    ext g; simp only [mem_sumSet_iff, Finset.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x + y, ⟨x, hx, y, hy, rfl⟩, h ▸ add_add_add_comm x y c c⟩,
      fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦ ⟨x, hx, y, hy, h ▸ (add_add_add_comm x y c c).symm⟩⟩
  have hd : (diffSet (S.image (· + c))) = (diffSet S) := by
    ext g; simp only [mem_diffSet_iff, Finset.mem_image, exists_exists_and_eq_and,
      add_sub_add_right_eq_sub]
  rw [hs, hd, Finset.card_image_of_injective _ (add_left_injective (c + c))]; exact ⟨rfl, rfl⟩

end CommGroup



section MulEquivMap

variable {G H : Type*} [Group G] [Group H]

/-- Mapping a subset along a group isomorphism commutes with `prodSet`. -/
@[to_additive /-- Mapping along an additive isomorphism commutes with `sumSet`. -/]
theorem prodSet_map (e : G ≃* H) (A : Finset G) :
    (prodSet (A.map e.toEmbedding)) = (prodSet A).map e.toEmbedding := by
  ext h; simp only [mem_prodSet_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, heq⟩ ↦ ⟨x * y, ⟨x, hx, y, hy, rfl⟩,
    heq ▸ map_mul e x y⟩, fun ⟨_, ⟨x, hx, y, hy, rfl⟩, heq⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, e y,
    ⟨y, hy, rfl⟩, heq ▸ (map_mul e x y).symm⟩⟩
/-- Mapping a subset along a group isomorphism commutes with `quotSet`. -/
@[to_additive diffSet_map /-- Mapping along an additive isomorphism commutes with `diffSet`. -/]
theorem quotSet_map (e : G ≃* H) (A : Finset G) :
    (quotSet (A.map e.toEmbedding)) = (quotSet A).map e.toEmbedding := by
  ext h; simp only [mem_quotSet_div_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, heq⟩ ↦ ⟨x / y, ⟨x, hx, y, hy, rfl⟩,
    heq ▸ map_div e x y⟩, fun ⟨_, ⟨x, hx, y, hy, rfl⟩, heq⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, e y,
    ⟨y, hy, rfl⟩, heq ▸ (map_div e x y).symm⟩⟩
/-- Taking the image of `A` under a group isomorphism commutes with `prodSet`. -/
@[to_additive /-- Image under an additive isomorphism commutes with `sumSet`. -/, simp]
theorem prodSet_image [DecidableEq H] (e : G ≃* H) (A : Finset G) :
    prodSet (A.image e) = (prodSet A).image e := by
  simpa [Finset.map_eq_image] using prodSet_map e A
/-- Taking the image of `A` under a group isomorphism commutes with `quotSet`. -/
@[to_additive diffSet_image
  /-- Image under an additive isomorphism commutes with `diffSet`. -/, simp]
theorem quotSet_image [DecidableEq H] (e : G ≃* H) (A : Finset G) :
    quotSet (A.image e) = (quotSet A).image e := by
  simpa [Finset.map_eq_image] using quotSet_map e A
/-- Mapping a subset along a group isomorphism preserves `prodQuotDiff`. -/
@[to_additive sumDiffDiff_map /-- Mapping along an additive isomorphism preserves `sumDiffDiff`. -/]
theorem prodQuotDiff_map (e : G ≃* H) (A : Finset G) :
    (prodQuotDiff (A.map e.toEmbedding)) = (prodQuotDiff A) := by
  rw [prodQuotDiff_def, prodQuotDiff_def, prodSet_map, quotSet_map, Finset.card_map,
    Finset.card_map]
/-- Taking the image of `A` under a group isomorphism preserves `prodQuotDiff`. -/
@[to_additive sumDiffDiff_image
  /-- Image under an additive isomorphism preserves `sumDiffDiff`. -/, simp]
theorem prodQuotDiff_image [DecidableEq H] (e : G ≃* H) (A : Finset G) :
    (prodQuotDiff (A.image e)) = (prodQuotDiff A) := by
  simpa [Finset.map_eq_image] using prodQuotDiff_map e A
/-- Mapping a subset along a group isomorphism preserves `IsMPTQ`. -/
@[to_additive isMSTD_map_iff /-- Mapping along an additive isomorphism preserves `IsMSTD`. -/]
theorem isMPTQ_map_iff (e : G ≃* H) (A : Finset G) : IsMPTQ (A.map e.toEmbedding) ↔ IsMPTQ A := by
  rw [isMPTQ_iff, isMPTQ_iff, prodSet_map, quotSet_map, Finset.card_map,
    Finset.card_map]
/-- Taking the image of `A` under a group isomorphism preserves `IsMPTQ`. -/
@[to_additive isMSTD_image_iff /-- Image under an additive isomorphism preserves `IsMSTD`. -/]
theorem isMPTQ_image_iff [DecidableEq H] (e : G ≃* H) (A : Finset G) :
    IsMPTQ (A.image e) ↔ IsMPTQ A := by simpa [Finset.map_eq_image] using isMPTQ_map_iff e A
/-- Mapping a subset along a group isomorphism preserves `IsMQTP`. -/
@[to_additive isMDTS_map_iff /-- Mapping along an additive isomorphism preserves `IsMDTS`. -/]
theorem isMQTP_map_iff (e : G ≃* H) (A : Finset G) : IsMQTP (A.map e.toEmbedding) ↔ IsMQTP A := by
  rw [isMQTP_iff, isMQTP_iff, prodSet_map, quotSet_map, Finset.card_map,
    Finset.card_map]
/-- Taking the image of `A` under a group isomorphism preserves `IsMQTP`. -/
@[to_additive isMDTS_image_iff /-- Image under an additive isomorphism preserves `IsMDTS`. -/]
theorem isMQTP_image_iff [DecidableEq H] (e : G ≃* H) (A : Finset G) :
    IsMQTP (A.image e) ↔ IsMQTP A := by simpa [Finset.map_eq_image] using isMQTP_map_iff e A
/-- Mapping a subset along a group isomorphism preserves `IsBalancedProdQuot`. -/
@[to_additive isBalancedSumDiff_map_iff
  /-- Mapping along an additive isomorphism preserves `IsBalancedSumDiff`. -/]
theorem isBalancedProdQuot_map_iff (e : G ≃* H) (A : Finset G) :
    IsBalancedProdQuot (A.map e.toEmbedding) ↔ IsBalancedProdQuot A := by
  rw [isBalancedProdQuot_iff, isBalancedProdQuot_iff, prodSet_map, quotSet_map,
    Finset.card_map, Finset.card_map]
/-- Taking the image of `A` under a group isomorphism preserves `IsBalancedProdQuot`. -/
@[to_additive isBalancedSumDiff_image_iff
  /-- Image under an additive isomorphism preserves `IsBalancedSumDiff`. -/]
theorem isBalancedProdQuot_image_iff [DecidableEq H] (e : G ≃* H) (A : Finset G) :
    IsBalancedProdQuot (A.image e) ↔ IsBalancedProdQuot A := by
  simpa [Finset.map_eq_image] using isBalancedProdQuot_map_iff e A

end MulEquivMap

section CountsAndDominance

variable (G : Type*) [Group G] [Fintype G]

/-- The number of MPTQ subsets `A ⊆ G`. -/
@[expose, to_additive mstdCount /-- The number of MSTD subsets `A ⊆ G`. -/]
noncomputable def mptqCount : ℕ := by classical exact #{A : Finset G | IsMPTQ A}
/-- Definitional characterization of `mptqCount`. -/
@[to_additive mstdCount_def /-- Definitional unfolding of `mstdCount`. -/]
lemma mptqCount_def : mptqCount G = by classical exact #{A : Finset G | IsMPTQ A} := rfl

/-- The number of MQTP subsets `A ⊆ G`. -/
@[expose, to_additive mdtsCount /-- The number of MDTS subsets `A ⊆ G`. -/]
noncomputable def mqtpCount : ℕ := by classical exact #{A : Finset G | IsMQTP A}
/-- Definitional characterization of `mqtpCount`. -/
@[to_additive mdtsCount_def /-- Definitional unfolding of `mdtsCount`. -/]
lemma mqtpCount_def : mqtpCount G = by classical exact #{A : Finset G | IsMQTP A} := rfl

/-- The number `B(G)` of balanced subsets `A ⊆ G`. -/
@[expose, to_additive balancedSumDiffCount /-- The number `B(G)` of balanced subsets. -/]
noncomputable def balancedCount : ℕ := by classical exact #{A : Finset G | IsBalancedProdQuot A}
/-- Definitional characterization of `balancedCount`. -/
@[to_additive balancedSumDiffCount_def
  /-- Definitional unfolding of `balancedSumDiffCount`. -/]
lemma balancedCount_def :
    balancedCount G = by classical exact #{A : Finset G | IsBalancedProdQuot A} := rfl
/-- Characterization of `balancedCount` as `#{A | (prodQuotDiff A) = 0}`. -/
@[to_additive balancedSumDiffCount_eq_card_sumDiffDiff_eq_zero
  /-- Characterization of `balancedSumDiffCount` via `(sumDiffDiff A) = 0`. -/]
theorem balancedCount_eq_card_prodQuotDiff_eq_zero
    [DecidablePred (fun A : Finset G ↦ (prodQuotDiff A) = 0)] :
    balancedCount G = #{A : Finset G | (prodQuotDiff A) = 0} := by
  classical rw [balancedCount_def]; congr 1; ext A; simp [prodQuotDiff_eq_zero_iff]

/-- A finite group `G` is product-dominant if `mqtpCount G < mptqCount G`. -/
@[expose, to_additive IsSumDominant
  /-- A finite additive group `G` is sum-dominant if `mdtsCount G < mstdCount G`. -/]
def IsProductDominant : Prop := mqtpCount G < mptqCount G
/-- Definitional unfolding of `IsProductDominant`. -/
@[to_additive isSumDominant_def /-- Unfolding of `IsSumDominant`. -/]
lemma isProductDominant_def : IsProductDominant G = (mqtpCount G < mptqCount G) := rfl
/-- Characterization of `IsProductDominant`. -/
@[to_additive isSumDominant_iff /-- Characterization of `IsSumDominant`.
-/, simp, grind =]
theorem isProductDominant_iff : IsProductDominant G ↔ mqtpCount G < mptqCount G := .rfl

/-- A finite group `G` is quotient-dominant if `mptqCount G < mqtpCount G`. -/
@[expose, to_additive IsDiffDominant
  /-- A finite additive group `G` is difference-dominant if `mstdCount G < mdtsCount G`. -/]
def IsQuotientDominant : Prop := mptqCount G < mqtpCount G
/-- Definitional unfolding of `IsQuotientDominant`. -/
@[to_additive isDiffDominant_def /-- Unfolding of `IsDiffDominant`. -/]
lemma isQuotientDominant_def : IsQuotientDominant G = (mptqCount G < mqtpCount G) := rfl
/-- Characterization of `IsQuotientDominant`. -/
@[to_additive isDiffDominant_iff
  /-- Characterization of `IsDiffDominant`. -/, simp, grind =]
theorem isQuotientDominant_iff : IsQuotientDominant G ↔ mptqCount G < mqtpCount G := .rfl

/-- A finite group `G` is balanced if `mptqCount G = mqtpCount G`. -/
@[expose, to_additive
  /-- A finite additive group `G` is balanced if `mstdCount G = mdtsCount G`. -/]
def IsBalancedGroup : Prop := mptqCount G = mqtpCount G
/-- Definitional unfolding of `IsBalancedGroup`. -/
@[to_additive /-- Definitional unfolding of `IsBalancedAddGroup`. -/]
lemma isBalancedGroup_def : IsBalancedGroup G = (mptqCount G = mqtpCount G) := rfl
/-- Characterization of `IsBalancedGroup`. -/
@[to_additive /-- Characterization of `IsBalancedAddGroup`. -/, simp, grind =]
theorem isBalancedGroup_iff : IsBalancedGroup G ↔ mptqCount G = mqtpCount G := .rfl

/-- Partition identity: the MPTQ, MQTP, and balanced subset counts sum to `2 ^ Fintype.card G`. -/
@[to_additive mstdCount_add_mdtsCount_add_balancedSumDiffCount
  /-- Partition identity: the MSTD, MDTS, and balanced counts sum to `2 ^ Fintype.card G`. -/]
theorem mptqCount_add_mqtpCount_add_balancedCount :
    mptqCount G + mqtpCount G + balancedCount G = 2 ^ Fintype.card G := by
  classical
  let s1 := Finset.univ.filter (fun A : Finset G ↦ IsMPTQ A)
  let s2 := Finset.univ.filter (fun A : Finset G ↦ IsMQTP A)
  let s3 := Finset.univ.filter (fun A : Finset G ↦ IsBalancedProdQuot A)
  have h12 : Disjoint s1 s2 := Finset.disjoint_filter.mpr fun A _ h1 h2 ↦ h1.not_isMQTP h2
  have h12_3 : Disjoint (s1 ∪ s2) s3 := Finset.disjoint_left.mpr fun A h12 h3 ↦
    (Finset.mem_union.mp h12).elim (fun h1 ↦ (Finset.mem_filter.mp h1).2.not_isBalancedProdQuot
      (Finset.mem_filter.mp h3).2) fun h2 ↦ (Finset.mem_filter.mp h2).2.not_isBalancedProdQuot
      (Finset.mem_filter.mp h3).2
  have huniv : s1 ∪ s2 ∪ s3 = Finset.univ := by
    ext A; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s1,
      s2, s3]
    rcases (isMPTQ_or_isMQTP_or_isBalancedProdQuot A) with h | h | h
    exacts [.inl (.inl h), .inl (.inr h), .inr h]
  rw [mptqCount_def, mqtpCount_def, balancedCount_def]
  change s1.card + s2.card + s3.card = 2 ^ Fintype.card G
  rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h12_3, huniv,
    Finset.card_univ, Fintype.card_finset]
/-- Complement of balanced subsets: `2 ^ |G| - B(G)` equals `mptqCount G + mqtpCount G`. -/
@[to_additive two_pow_sub_balancedSumDiffCount_eq
  /-- Complement of balanced subsets: `2 ^ |G| - B(G)` equals `mstdCount G + mdtsCount G`. -/]
theorem two_pow_sub_balancedCount_eq :
    2 ^ Fintype.card G - balancedCount G = mptqCount G + mqtpCount G := by
  have h := mptqCount_add_mqtpCount_add_balancedCount G; omega
/-- If every subset of `G` is balanced, then `G` is balanced with zero MPTQ and MQTP counts. -/
@[to_additive isBalancedAddGroup_of_forall_isBalancedSumDiff
  /-- If every subset of `G` is balanced, then `G` is balanced with zero MSTD and MDTS counts. -/]
theorem isBalancedGroup_of_forall_isBalancedProdQuot (h : ∀ A : Finset G, IsBalancedProdQuot A) :
    mptqCount G = 0 ∧ mqtpCount G = 0 ∧ IsBalancedGroup G := by
  classical
  have hmptq : mptqCount G = 0 := by
    rw [mptqCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun A _ hA ↦ hA.not_isBalancedProdQuot (h A)
  have hmqtp : mqtpCount G = 0 := by
    rw [mqtpCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun A _ hA ↦ hA.not_isBalancedProdQuot (h A)
  exact ⟨hmptq, hmqtp, by rw [isBalancedGroup_iff, hmptq, hmqtp]⟩

/-- The `r`-th unnormalized moment `M_r(G) := ∑ A ⊆ G, d(A)^r`. -/
@[expose, to_additive addMomentSum
  /-- The `r`-th unnormalized moment `M_r(G) := ∑ A ⊆ G, d(A)^r`. -/]
noncomputable def momentSum (r : ℕ) : ℤ := ∑ A : Finset G, (prodQuotDiff A) ^ r
/-- Definitional unfolding of `momentSum`. -/
@[to_additive addMomentSum_def /-- Definitional unfolding of `momentSum`. -/]
lemma momentSum_def (r : ℕ) : momentSum G r = ∑ A : Finset G, (prodQuotDiff A) ^ r := rfl
/-- The `0`-th unnormalized moment `M_0(G)` equals `2 ^ Fintype.card G`. -/
@[to_additive addMomentSum_zero
  /-- The `0`-th unnormalized moment `M_0(G)` equals `2 ^ Fintype.card G`. -/,
  simp, grind =]
theorem momentSum_zero : momentSum G 0 = (2 : ℤ) ^ Fintype.card G := by simp [momentSum_def]
/-- The `r`-th raw moment `μ_r(G) := M_r(G) / 2 ^ |G|` of `d(A)`. -/
@[expose, to_additive addRawMoment
  /-- The `r`-th raw moment `μ_r(G) := M_r(G) / 2 ^ |G|` of `d(A)`. -/]
noncomputable def rawMoment (r : ℕ) : ℝ := (momentSum G r : ℝ) / (2 : ℝ) ^ Fintype.card G
/-- Definitional unfolding of `rawMoment`. -/
@[to_additive addRawMoment_def /-- Definitional unfolding of `rawMoment`. -/]
lemma rawMoment_def (r : ℕ) : rawMoment G r = (momentSum G r : ℝ) / (2 : ℝ) ^ Fintype.card G := rfl
/-- The `0`-th raw moment `μ_0(G)` equals `1`. -/
@[to_additive addRawMoment_zero /-- The `0`-th raw moment `μ_0(G)` equals `1`. -/, simp, grind =]
theorem rawMoment_zero : rawMoment G 0 = 1 := by
  rw [rawMoment_def, momentSum_zero]; push_cast; exact div_self (pow_ne_zero _ two_ne_zero)

end CountsAndDominance

section GroupStatistics

/-- The number `T(G) := #{g ∈ G | orderOf g = 2}` of involutions in a finite group `G`. -/
@[expose, to_additive addInvolutionCount
  /-- The number `T(G) := #{g ∈ G | addOrderOf g = 2}` of elements of order `2`. -/]
noncomputable def involutionCount (G : Type*) [Group G] [Fintype G] : ℕ := by
  classical exact #{g : G | orderOf g = 2}
/-- Definitional characterization of `involutionCount`. -/
@[to_additive addInvolutionCount_def /-- Definitional characterization of `involutionCount`. -/]
lemma involutionCount_def (G : Type*) [Group G] [Fintype G] :
    involutionCount G = by classical exact #{g : G | orderOf g = 2} := rfl
/-- Since `1` has order `1 ≠ 2`, `involutionCount G < Fintype.card G`. -/
@[to_additive addInvolutionCount_lt_card /-- Since `0` has additive order `1 ≠ 2`,
`involutionCount G < Fintype.card G`. -/]
theorem involutionCount_lt_card (G : Type*) [Group G] [Fintype G] :
    involutionCount G < Fintype.card G := by
  classical
  rw [involutionCount_def, ← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro h; have h1 : (1 : G) ∈ Finset.univ.filter (fun g : G ↦ orderOf g = 2) := by
    rw [h]; exact Finset.mem_univ 1
  simp at h1

/-- The cardinality `Z(G) := |Subgroup.center G|` of the center of a group `G`. -/
@[expose, to_additive addCenterCard
  /-- The cardinality `Z(G) := |AddSubgroup.center G|` of the center. -/]
noncomputable def centerCard (G : Type*) [Group G] : ℕ := Nat.card (Subgroup.center G)
/-- Definitional characterization of `centerCard`. -/
@[to_additive addCenterCard_def /-- Definitional characterization of `centerCard`. -/]
lemma centerCard_def (G : Type*) [Group G] :
    centerCard G = Nat.card (Subgroup.center G) := rfl
/-- Since `1 ∈ Subgroup.center G`, the center of a finite group has size at least `1`. -/
@[to_additive one_le_addCenterCard
  /-- Since `0 ∈ AddSubgroup.center G`, the center of a finite group has size `≥ 1`. -/]
theorem one_le_centerCard (G : Type*) [Group G] [Finite G] : 1 ≤ centerCard G := by
  rw [centerCard_def]; exact Nat.card_pos_iff.mpr ⟨⟨1, (Subgroup.center G).one_mem⟩, Subtype.finite⟩
/-- The center cardinality is at most `Fintype.card G`. -/
@[to_additive addCenterCard_le_card /-- The center cardinality is at most `Fintype.card G`. -/]
theorem centerCard_le_card (G : Type*) [Group G] [Fintype G] :
    centerCard G ≤ Fintype.card G := by
  rw [centerCard_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
/-- The count `R(G) := #{g ∈ G | g ^ 2 ∈ Subgroup.center G}` of elements with central square. -/
@[expose, to_additive addSquareCentralCount
  /-- The count `R(G) := #{g ∈ G | 2 • g ∈ AddSubgroup.center G}`. -/]
noncomputable def squareCentralCount (G : Type*) [Group G] : ℕ :=
  Nat.card {g : G // g ^ 2 ∈ Subgroup.center G}
/-- Definitional characterization of `squareCentralCount`. -/
@[to_additive addSquareCentralCount_def
  /-- Definitional characterization of `squareCentralCount`. -/]
lemma squareCentralCount_def (G : Type*) [Group G] :
    squareCentralCount G = Nat.card {g : G // g ^ 2 ∈ Subgroup.center G} := rfl
/-- Filter-cardinality characterization of `squareCentralCount`. -/
@[to_additive addSquareCentralCount_eq_card_filter
  /-- Filter-cardinality characterization of `squareCentralCount`. -/]
theorem squareCentralCount_eq_card_filter (G : Type*) [Group G] [Fintype G]
    [DecidablePred (fun g : G ↦ g ^ 2 ∈ Subgroup.center G)] :
    squareCentralCount G = #{g : G | g ^ 2 ∈ Subgroup.center G} := by
  rw [squareCentralCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
/-- Every central element has central square, so `centerCard G ≤ squareCentralCount G`.
-/
@[to_additive addCenterCard_le_addSquareCentralCount
  /-- Every central element has central double, so
`centerCard G ≤ squareCentralCount G`. -/]
theorem centerCard_le_squareCentralCount (G : Type*) [Group G] [Finite G] :
    centerCard G ≤ squareCentralCount G := by
  rw [centerCard_def, squareCentralCount_def]
  exact Nat.card_le_card_of_injective
    (fun g ↦ ⟨g.1, by rw [sq]; exact (Subgroup.center G).mul_mem g.2 g.2⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {g : G // g ^ 2 ∈ Subgroup.center G} ↦ z.1) h))
/-- The number `r(g) := #{x ∈ G | x ^ 2 = g}` of square roots of `g` in `G`. -/
@[expose, to_additive addSquareRootCount
  /-- The number `r(g) := #{x ∈ G | 2 • x = g}` of halves of `g` in `G`. -/]
noncomputable def squareRootCount (G : Type*) [Group G] [Fintype G] (g : G) : ℕ := by
  classical exact #{x : G | x ^ 2 = g}
/-- Definitional characterization of `squareRootCount`. -/
@[to_additive addSquareRootCount_def /-- Definitional characterization of `squareRootCount`. -/]
lemma squareRootCount_def (G : Type*) [Group G] [Fintype G] (g : G) :
    squareRootCount G g = by classical exact #{x : G | x ^ 2 = g} := rfl
/-- Summing `squareRootCount G g` over all `g ∈ Subgroup.center G` yields `squareCentralCount G`. -/
@[to_additive sum_addSquareRootCount_center
  /-- Summing `squareRootCount G g` over `AddSubgroup.center G` yields
`squareCentralCount G`. -/]
theorem sum_squareRootCount_center (G : Type*) [Group G] [Fintype G]
    [dp : DecidablePred (· ∈ Subgroup.center G)] :
    ∑ g ∈ Finset.univ.filter (· ∈ Subgroup.center G), squareRootCount G g =
      squareCentralCount G := by
  have hsq : squareCentralCount G = @Finset.card G (@Finset.filter G
      (fun g ↦ g ^ 2 ∈ Subgroup.center G) (fun g ↦ dp (g ^ 2)) Finset.univ) :=
    @squareCentralCount_eq_card_filter G _ _ (fun g ↦ dp (g ^ 2))
  rw [hsq, Finset.card_filter]; classical
  have hroot : ∀ g : G, squareRootCount G g = ∑ x : G, if x ^ 2 = g then 1 else 0 := fun g ↦ by
    rw [squareRootCount_def, Finset.card_filter]
  simp_rw [hroot]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hite : ∀ g : G, (if x ^ 2 = g then 1 else 0) = if g = x ^ 2 then 1 else 0 :=
    fun g ↦ by simp only [eq_comm]
  simp_rw [hite, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

end GroupStatistics

section ForbiddanceDigraphs

variable (G : Type*) [Group G]

/-- The single-product forbiddance digraph `F_P(g)` on `G`, with `x → y` iff `x * y = g`. -/
@[expose] def forbProdDigraph (g : G) : Digraph G where Adj x y := x * y = g
/-- Definitional unfolding of `forbProdDigraph`. -/
lemma forbProdDigraph_def (g : G) : forbProdDigraph G g = ⟨fun x y ↦ x * y = g⟩ := rfl
/-- Adjacency characterization for `forbProdDigraph`. -/
@[simp, grind =] theorem forbProdDigraph_adj (g x y : G) :
    (forbProdDigraph G g).Adj x y ↔ x * y = g := .rfl
/-- The single-quotient forbiddance digraph `F_Q(g)` on `G`, with `x → y` iff `x * y⁻¹ = g`. -/
@[expose] def forbQuotDigraph (g : G) : Digraph G where Adj x y := x * y⁻¹ = g
/-- Definitional unfolding of `forbQuotDigraph`. -/
lemma forbQuotDigraph_def (g : G) : forbQuotDigraph G g = ⟨fun x y ↦ x * y⁻¹ = g⟩ := rfl
/-- Adjacency characterization for `forbQuotDigraph`. -/
@[simp, grind =] theorem forbQuotDigraph_adj (g x y : G) :
    (forbQuotDigraph G g).Adj x y ↔ x * y⁻¹ = g := .rfl
/-- The double-product forbiddance digraph `F_{PP}(g, h)` on `G`, with `x * y = g ∨ x * y = h`. -/
@[expose] def forbPPDigraph (g h : G) : Digraph G where Adj x y := x * y = g ∨ x * y = h
/-- Definitional unfolding of `forbPPDigraph`. -/
lemma forbPPDigraph_def (g h : G) : forbPPDigraph G g h = ⟨fun x y ↦ x * y = g ∨ x * y = h⟩ := rfl
/-- Adjacency characterization for `forbPPDigraph`. -/
@[simp, grind =] theorem forbPPDigraph_adj (g h x y : G) :
    (forbPPDigraph G g h).Adj x y ↔ x * y = g ∨ x * y = h := .rfl
/-- The double-quotient forbiddance digraph `F_{QQ}(g, h)` on `G`, with
`x * y⁻¹ = g ∨ x * y⁻¹ = h`. -/
@[expose] def forbQQDigraph (g h : G) : Digraph G where Adj x y := x * y⁻¹ = g ∨ x * y⁻¹ = h
/-- Definitional unfolding of `forbQQDigraph`. -/
lemma forbQQDigraph_def (g h : G) :
    forbQQDigraph G g h = ⟨fun x y ↦ x * y⁻¹ = g ∨ x * y⁻¹ = h⟩ := rfl
/-- Adjacency characterization for `forbQQDigraph`. -/
@[simp, grind =] theorem forbQQDigraph_adj (g h x y : G) :
    (forbQQDigraph G g h).Adj x y ↔ x * y⁻¹ = g ∨ x * y⁻¹ = h := .rfl
/-- The mixed forbiddance digraph `F_{PQ}(g, h)` on `G`, with `x * y = g ∨ x * y⁻¹ = h`. -/
@[expose] def forbPQDigraph (g h : G) : Digraph G where Adj x y := x * y = g ∨ x * y⁻¹ = h
/-- Definitional unfolding of `forbPQDigraph`. -/
lemma forbPQDigraph_def (g h : G) :
    forbPQDigraph G g h = ⟨fun x y ↦ x * y = g ∨ x * y⁻¹ = h⟩ := rfl
/-- Adjacency characterization for `forbPQDigraph`. -/
@[simp, grind =] theorem forbPQDigraph_adj (g h x y : G) :
    (forbPQDigraph G g h).Adj x y ↔ x * y = g ∨ x * y⁻¹ = h := .rfl
/-- The generalized forbiddance digraph `F(U, V)` on `G`, with `x * y ∈ U ∨ x * y⁻¹ ∈ V`. -/
@[expose] def forbGenDigraph (U V : Set G) : Digraph G where Adj x y := x * y ∈ U ∨ x * y⁻¹ ∈ V
/-- Definitional unfolding of `forbGenDigraph`. -/
lemma forbGenDigraph_def (U V : Set G) :
    forbGenDigraph G U V = ⟨fun x y ↦ x * y ∈ U ∨ x * y⁻¹ ∈ V⟩ := rfl
/-- Adjacency characterization for `forbGenDigraph`. -/
@[simp, grind =] theorem forbGenDigraph_adj (U V : Set G) (x y : G) :
    (forbGenDigraph G U V).Adj x y ↔ x * y ∈ U ∨ x * y⁻¹ ∈ V := .rfl

/-- `forbGenDigraph G ∅ ∅` is the empty digraph `⊥`. -/
@[simp] theorem forbGenDigraph_empty_empty : forbGenDigraph G ∅ ∅ = ⊥ := by ext x y; simp
/-- `forbGenDigraph G {g} ∅` specializes to `forbProdDigraph G g`. -/
@[simp] theorem forbGenDigraph_singleton_empty (g : G) :
    forbGenDigraph G {g} ∅ = forbProdDigraph G g := by ext x y; simp
/-- `forbGenDigraph G ∅ {g}` specializes to `forbQuotDigraph G g`. -/
@[simp] theorem forbGenDigraph_empty_singleton (g : G) :
    forbGenDigraph G ∅ {g} = forbQuotDigraph G g := by ext x y; simp
/-- `forbGenDigraph G {g, h} ∅` specializes to `forbPPDigraph G g h`. -/
@[simp] theorem forbGenDigraph_pair_empty (g h : G) :
    forbGenDigraph G {g, h} ∅ = forbPPDigraph G g h := by ext x y; simp
/-- `forbGenDigraph G ∅ {g, h}` specializes to `forbQQDigraph G g h`. -/
@[simp] theorem forbGenDigraph_empty_pair (g h : G) :
    forbGenDigraph G ∅ {g, h} = forbQQDigraph G g h := by ext x y; simp
/-- `forbGenDigraph G {g} {h}` specializes to `forbPQDigraph G g h`. -/
@[simp] theorem forbGenDigraph_singleton_singleton (g h : G) :
    forbGenDigraph G {g} {h} = forbPQDigraph G g h := by ext x y; simp
/-- `forbPPDigraph G g h` is the supremum of `forbProdDigraph G g` and `forbProdDigraph G h`. -/
theorem forbPPDigraph_eq_sup (g h : G) :
    forbPPDigraph G g h = forbProdDigraph G g ⊔ forbProdDigraph G h := by ext x y; simp
/-- `forbQQDigraph G g h` is the supremum of `forbQuotDigraph G g` and `forbQuotDigraph G h`. -/
theorem forbQQDigraph_eq_sup (g h : G) :
    forbQQDigraph G g h = forbQuotDigraph G g ⊔ forbQuotDigraph G h := by ext x y; simp
/-- `forbPQDigraph G g h` is the supremum of `forbProdDigraph G g` and `forbQuotDigraph G h`. -/
theorem forbPQDigraph_eq_sup (g h : G) :
    forbPQDigraph G g h = forbProdDigraph G g ⊔ forbQuotDigraph G h := by ext x y; simp
/-- `forbGenDigraph` is monotone in both forbidden sets `U` and `V`. -/
@[gcongr, mono] theorem forbGenDigraph_mono {U₁ U₂ V₁ V₂ : Set G} (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    forbGenDigraph G U₁ V₁ ≤ forbGenDigraph G U₂ V₂ :=
  fun _ _ h ↦ h.imp (fun hx ↦ hU hx) (fun hx ↦ hV hx)

end ForbiddanceDigraphs



section IsomorphismInvariance

@[to_additive addFinsetEquiv]
private def finsetEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) : Finset G ≃ Finset H where
  toFun A := A.map e.toEmbedding
  invFun B := B.map e.symm.toEmbedding
  left_inv A := by ext g; simp
  right_inv B := by ext h; simp

/-- Group isomorphisms preserve the center cardinality. -/
@[to_additive addEquiv_addCenterCard_eq
  /-- Additive group isomorphisms preserve the center cardinality. -/]
theorem mulEquiv_centerCard_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    centerCard G = centerCard H := by
  rw [centerCard_def, centerCard_def]
  exact Nat.card_congr (Subgroup.centerCongr e).toEquiv

variable {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]

/-- Group isomorphisms preserve the MPTQ subset count. -/
@[to_additive addEquiv_mstdCount_eq /-- Additive group isomorphisms preserve `mstdCount`. -/]
theorem mulEquiv_mptqCount_eq (e : G ≃* H) : mptqCount G = mptqCount H := by
  classical
  rw [mptqCount_def, mptqCount_def]
  exact card_filter_bij (finsetEquiv e) fun A ↦ (isMPTQ_map_iff e A).symm
/-- Group isomorphisms preserve the MQTP subset count. -/
@[to_additive addEquiv_mdtsCount_eq /-- Additive group isomorphisms preserve `mdtsCount`. -/]
theorem mulEquiv_mqtpCount_eq (e : G ≃* H) : mqtpCount G = mqtpCount H := by
  classical
  rw [mqtpCount_def, mqtpCount_def]
  exact card_filter_bij (finsetEquiv e) fun A ↦ (isMQTP_map_iff e A).symm
/-- Group isomorphisms preserve the balanced subset count. -/
@[to_additive addEquiv_balancedSumDiffCount_eq
  /-- Additive group isomorphisms preserve `balancedSumDiffCount`. -/]
theorem mulEquiv_balancedCount_eq (e : G ≃* H) : balancedCount G = balancedCount H := by
  classical
  rw [balancedCount_def, balancedCount_def]
  exact card_filter_bij (finsetEquiv e) fun A ↦ (isBalancedProdQuot_map_iff e A).symm
/-- Product dominance is invariant under group isomorphism. -/
@[to_additive addEquiv_isSumDominant_iff
  /-- Sum dominance is invariant under additive group isomorphism. -/]
theorem mulEquiv_isProductDominant_iff (e : G ≃* H) :
    IsProductDominant G ↔ IsProductDominant H := by
  rw [isProductDominant_iff, isProductDominant_iff, mulEquiv_mptqCount_eq e,
    mulEquiv_mqtpCount_eq e]
/-- Quotient dominance is invariant under group isomorphism. -/
@[to_additive addEquiv_isDiffDominant_iff
  /-- Difference dominance is invariant under additive group isomorphism. -/]
theorem mulEquiv_isQuotientDominant_iff (e : G ≃* H) :
    IsQuotientDominant G ↔ IsQuotientDominant H := by
  rw [isQuotientDominant_iff, isQuotientDominant_iff, mulEquiv_mptqCount_eq e,
    mulEquiv_mqtpCount_eq e]
/-- Group balance is invariant under group isomorphism. -/
@[to_additive /-- Additive group balance is invariant under additive group isomorphism. -/]
theorem mulEquiv_isBalancedGroup_iff (e : G ≃* H) : IsBalancedGroup G ↔ IsBalancedGroup H := by
  rw [isBalancedGroup_iff, isBalancedGroup_iff, mulEquiv_mptqCount_eq e, mulEquiv_mqtpCount_eq e]
/-- Group isomorphisms preserve `momentSum`. -/
@[to_additive addEquiv_addMomentSum_eq /-- Additive group isomorphisms preserve `momentSum`. -/]
theorem mulEquiv_momentSum_eq (e : G ≃* H) (r : ℕ) : momentSum G r = momentSum H r := by
  rw [momentSum_def, momentSum_def]
  exact Fintype.sum_equiv (finsetEquiv e) _ _ fun A ↦ by
    change (prodQuotDiff A) ^ r = (prodQuotDiff (A.map e.toEmbedding)) ^ r; rw [prodQuotDiff_map e]
/-- Group isomorphisms preserve `rawMoment`. -/
@[to_additive addEquiv_addRawMoment_eq /-- Additive group isomorphisms preserve `rawMoment`. -/]
theorem mulEquiv_rawMoment_eq (e : G ≃* H) (r : ℕ) : rawMoment G r = rawMoment H r := by
  rw [rawMoment_def, rawMoment_def, mulEquiv_momentSum_eq e, Fintype.card_congr e.toEquiv]
/-- Group isomorphisms preserve the involution count. -/
@[to_additive addEquiv_addInvolutionCount_eq
  /-- Additive group isomorphisms preserve `involutionCount`. -/]
theorem mulEquiv_involutionCount_eq (e : G ≃* H) : involutionCount G = involutionCount H := by
  classical
  rw [involutionCount_def, involutionCount_def]
  exact card_filter_bij e.toEquiv fun g ↦ by simp [e.orderOf_eq]

end IsomorphismInvariance



section MultiplicativeBridge

variable (G : Type*) [AddGroup G]

private def mulFinsetEquiv : Finset G ≃ Finset (Multiplicative G) where
  toFun A := A.map Multiplicative.ofAdd.toEmbedding
  invFun B := B.map Multiplicative.toAdd.toEmbedding
  left_inv A := by ext g; simp
  right_inv B := by ext g; simp

private lemma prodSet_map_ofAdd (A : Finset G) :
    (prodSet (A.map Multiplicative.ofAdd.toEmbedding)) =
      (sumSet A).map Multiplicative.ofAdd.toEmbedding := by
  ext x; rcases x with g
  simp only [mem_prodSet_iff, Finset.mem_map, Equiv.coe_toEmbedding, mem_sumSet_iff]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x + y, ⟨x, hx, y, hy, rfl⟩, h⟩,
    fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩⟩

private lemma quotSet_map_ofAdd (A : Finset G) :
    (quotSet (A.map Multiplicative.ofAdd.toEmbedding)) =
      (diffSet A).map Multiplicative.ofAdd.toEmbedding := by
  ext x; rcases x with g
  simp only [mem_quotSet_iff, Finset.mem_map, Equiv.coe_toEmbedding, mem_diffSet_iff]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by simpa [sub_eq_add_neg] using h⟩,
    fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
      ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by simpa [sub_eq_add_neg] using h⟩⟩

variable [Fintype G]

/-- Under `Multiplicative`, `mstdCount G` equals `mptqCount (Multiplicative G)`. -/
theorem mstdCount_eq_multiplicative : mstdCount G = mptqCount (Multiplicative G) := by
  classical
  rw [mstdCount_def, mptqCount_def]
  exact card_filter_bij (mulFinsetEquiv G) fun A ↦ by
    change IsMSTD A ↔ IsMPTQ (A.map Multiplicative.ofAdd.toEmbedding)
    rw [isMSTD_iff, isMPTQ_iff, prodSet_map_ofAdd, quotSet_map_ofAdd,
      Finset.card_map, Finset.card_map]
/-- Under `Multiplicative`, `mdtsCount G` equals `mqtpCount (Multiplicative G)`. -/
theorem mdtsCount_eq_multiplicative : mdtsCount G = mqtpCount (Multiplicative G) := by
  classical
  rw [mdtsCount_def, mqtpCount_def]
  exact card_filter_bij (mulFinsetEquiv G) fun A ↦ by
    change IsMDTS A ↔ IsMQTP (A.map Multiplicative.ofAdd.toEmbedding)
    rw [isMDTS_iff, isMQTP_iff, prodSet_map_ofAdd, quotSet_map_ofAdd,
      Finset.card_map, Finset.card_map]
/-- `G` is difference-dominant if and only if `Multiplicative G` is quotient-dominant. -/
theorem isDiffDominant_iff_multiplicative :
    IsDiffDominant G ↔ IsQuotientDominant (Multiplicative G) := by
  rw [isDiffDominant_iff, isQuotientDominant_iff, mstdCount_eq_multiplicative,
    mdtsCount_eq_multiplicative]

end MultiplicativeBridge



/-- An additive equivalence `e : G ≃+ Additive H` identifies difference dominance of `G` with
quotient dominance of `H`. -/
theorem addEquiv_isDiffDominant_iff_isQuotientDominant_multiplicative
    {G H : Type*} [AddGroup G] [Fintype G] [Group H] [Fintype H] (e : G ≃+ Additive H) :
    IsDiffDominant G ↔ IsQuotientDominant H := by
  rw [isDiffDominant_iff_multiplicative]
  exact mulEquiv_isQuotientDominant_iff (AddEquiv.toMultiplicativeLeft e)



section Witnesses
open scoped Pointwise

/-- Every element of `DihedralGroup 1` is self-inverse, so `DihedralGroup 1` is balanced. -/
theorem dihedral_one_isBalancedGroup : mptqCount (DihedralGroup 1) = 0 ∧
    mqtpCount (DihedralGroup 1) = 0 ∧ IsBalancedGroup (DihedralGroup 1) :=
  isBalancedGroup_of_forall_isBalancedProdQuot _ <|
    isBalancedProdQuot_of_forall_inv_eq_self fun
      | .r i => congrArg DihedralGroup.r (Subsingleton.elim (-i) i)
      | .sr i => DihedralGroup.inv_sr i
/-- Every element of `DihedralGroup 2` is self-inverse, so `DihedralGroup 2` is balanced. -/
theorem dihedral_two_isBalancedGroup : mptqCount (DihedralGroup 2) = 0 ∧
    mqtpCount (DihedralGroup 2) = 0 ∧ IsBalancedGroup (DihedralGroup 2) :=
  isBalancedGroup_of_forall_isBalancedProdQuot _ <|
    isBalancedProdQuot_of_forall_inv_eq_self fun
      | .r i => by fin_cases i <;> rfl
      | .sr i => DihedralGroup.inv_sr i
/-- In `Multiplicative (ZMod 5)`, every subset is balanced (neither MPTQ nor MQTP), and hence
`Multiplicative (ZMod 5)` is a balanced group. -/
theorem multiplicative_zmod_five_isBalancedGroup :
    (∀ A : Finset (Multiplicative (ZMod 5)), ¬ IsMPTQ A ∧ ¬ IsMQTP A) ∧
      mptqCount (Multiplicative (ZMod 5)) = 0 ∧ mqtpCount (Multiplicative (ZMod 5)) = 0 ∧
        IsBalancedGroup (Multiplicative (ZMod 5)) := by
  have hbal : ∀ A : Finset (Multiplicative (ZMod 5)), IsBalancedProdQuot A := fun A ↦ by
    rcases le_or_gt A.card 2 with hle | hgt
    · exact isBalancedProdQuot_of_card_le_two hle
    · refine isBalancedProdQuot_of_two_mul_card_gt ?_
      rw [Fintype.card_multiplicative, ZMod.card]; omega
  exact ⟨fun A ↦ ⟨fun h ↦ h.not_isBalancedProdQuot (hbal A),
    fun h ↦ h.not_isBalancedProdQuot (hbal A)⟩,
    isBalancedGroup_of_forall_isBalancedProdQuot _ hbal⟩
/-- In `DihedralGroup 3`, the subset `{r 1, sr 0}` is a concrete MPTQ set (`|AA| = 4 > 2 = |AA⁻¹|`),
so `DihedralGroup 3` is product-dominant and not balanced. -/
theorem dihedral_three_witness_isProductDominant :
    let A : Finset (DihedralGroup 3) := {DihedralGroup.r 1, DihedralGroup.sr 0}
    (prodSet A).card = 4 ∧ (quotSet A).card = 2 ∧ IsMPTQ A ∧
      IsProductDominant (DihedralGroup 3) ∧ ¬ IsBalancedGroup (DihedralGroup 3) := by
  intro A
  have hprod : (prodSet A).card = 4 := by rw [prodSet_def]; decide
  have hquot : (quotSet A).card = 2 := by rw [quotSet_def]; decide
  have hA_mptq : IsMPTQ A := by rw [isMPTQ_iff, hprod, hquot]; decide
  have hmptq_pos : 0 < mptqCount (DihedralGroup 3) := by
    classical
    rw [mptqCount_def, Finset.card_pos]
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA_mptq⟩⟩
  have hno2 : ∀ C ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 2,
      (C / C).card ≤ (C * C).card := by decide
  have hno3 : ∀ C ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 3,
      (C / C).card ≤ (C * C).card := by decide
  have hmqtp_zero : mqtpCount (DihedralGroup 3) = 0 := by
    classical
    rw [mqtpCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ hB
    rcases Nat.lt_trichotomy B.card 2 with hlt2 | h2 | hgt2
    · exact hB.not_isBalancedProdQuot (isBalancedProdQuot_of_card_le_one (by omega))
    · have hle := hno2 B (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, h2⟩)
      rw [isMQTP_iff, prodSet_def, quotSet_def] at hB; omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with h3 | hgt3
      · have hle := hno3 B (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, h3.symm⟩)
        rw [isMQTP_iff, prodSet_def, quotSet_def] at hB; omega
      · refine hB.not_isBalancedProdQuot (isBalancedProdQuot_of_two_mul_card_gt ?_)
        rw [DihedralGroup.card]; omega
  exact ⟨hprod, hquot, hA_mptq, by rw [isProductDominant_iff, hmqtp_zero]; exact hmptq_pos,
    by rw [isBalancedGroup_iff, hmqtp_zero]; exact hmptq_pos.ne'⟩
/-- In `Multiplicative (ZMod 7)`, `{ofAdd 0, ofAdd 1, ofAdd 3}` is a concrete MQTP set
(`|AA| = 6 < 7 = |AA⁻¹|`), and `Multiplicative (ZMod 7)` is quotient-dominant. -/
theorem multiplicative_zmod_seven_witness_isQuotientDominant :
    let A : Finset (Multiplicative (ZMod 7)) :=
      {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 3}
    (prodSet A).card = 6 ∧ (quotSet A).card = 7 ∧ IsMQTP A ∧
      IsQuotientDominant (Multiplicative (ZMod 7)) ∧
      ¬ IsBalancedGroup (Multiplicative (ZMod 7)) := by
  intro A
  have hprod : (prodSet A).card = 6 := by rw [prodSet_def]; decide
  have hquot : (quotSet A).card = 7 := by rw [quotSet_def]; decide
  have hA_mqtp : IsMQTP A := by rw [isMQTP_iff, hprod, hquot]; decide
  have hmqtp_pos : 0 < mqtpCount (Multiplicative (ZMod 7)) := by
    classical
    rw [mqtpCount_def, Finset.card_pos]
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA_mqtp⟩⟩
  have hno_pair : ∀ b c : ZMod 7,
      ([0, b, c, b + b, b + c, c + c] : List (ZMod 7)).dedup.length ≤
        ([0, b, c, -b, -c, b - c, c - b] : List (ZMod 7)).dedup.length := by decide
  have hmstd_zero : mstdCount (ZMod 7) = 0 := by
    classical
    rw [mstdCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ hB
    rcases le_or_gt B.card 2 with hle2 | hgt2
    · exact hB.not_isBalancedSumDiff (isBalancedSumDiff_of_card_le_two hle2)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with h3 | hgt3
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        let B' : Finset (ZMod 7) := B.image (· + (-a))
        have h0 : (0 : ZMod 7) ∈ B' := Finset.mem_image.mpr ⟨a, ha, add_neg_cancel a⟩
        obtain ⟨b, c, _, hP_eq⟩ := Finset.card_eq_two.mp (by
          rw [Finset.card_erase_of_mem h0, Finset.card_image_of_injective _ (add_left_injective _),
            ← h3] : (B'.erase 0).card = 2)
        have hB'_eq : B' = {0, b, c} := by rw [← Finset.insert_erase h0, hP_eq]
        have hsum : (sumSet B') ⊆ ([0, b, c, b + b, b + c, c + c] : List (ZMod 7)).toFinset := by
          intro g hg; rw [hB'_eq, mem_sumSet_iff] at hg
          rcases hg with ⟨x, hx, y, hy, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> simp [hx, hy, add_comm]
        have hdiff : ([0, b, c, -b, -c, b - c, c - b] : List (ZMod 7)).toFinset ⊆ (diffSet B') := by
          intro g hg; rw [hB'_eq, mem_diffSet_iff]
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with hg | hg | hg | hg | hg | hg | hg
          exacts [⟨0, by simp, 0, by simp, by simp [hg]⟩, ⟨b, by simp, 0, by simp, by simp [hg]⟩,
            ⟨c, by simp, 0, by simp, by simp [hg]⟩, ⟨0, by simp, b, by simp, by simp [hg]⟩,
            ⟨0, by simp, c, by simp, by simp [hg]⟩, ⟨b, by simp, c, by simp, hg.symm⟩,
            ⟨c, by simp, b, by simp, hg.symm⟩]
        have hle := hno_pair b c; simp only [← List.card_toFinset] at hle
        have htr := card_sumSet_and_diffSet_image_add_right B (-a)
        rw [isMSTD_iff, ← htr.1, ← htr.2] at hB
        have : (sumSet B').card ≤ (diffSet B').card :=
          (Finset.card_le_card hsum).trans (hle.trans (Finset.card_le_card hdiff))
        change (diffSet B').card < (sumSet B').card at hB; omega
      · refine hB.not_isBalancedSumDiff (isBalancedSumDiff_of_two_mul_card_gt ?_)
        rw [ZMod.card]; omega
  have hmptq_zero : mptqCount (Multiplicative (ZMod 7)) = 0 := by
    rw [← mstdCount_eq_multiplicative, hmstd_zero]
  exact ⟨hprod, hquot, hA_mqtp, by rw [isQuotientDominant_iff, hmptq_zero]; exact hmqtp_pos,
    by rw [isBalancedGroup_iff, hmptq_zero]; exact hmqtp_pos.ne⟩

end Witnesses

end Papers.arxiv_2610_12912
