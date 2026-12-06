module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v1), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unordered Collisions and the Collision Identity

This module formalizes unordered additive representations, unordered collision excess, the
exact collision identity for finite sumsets $A + A$, the bound on collision excess when adjoining
zero, and the good/bad pair decomposition bound for unordered collision excess.

Given a subset $A$ of an additive commutative monoid $M$, unordered two-element multisets drawn
from $A$ are modeled as elements of `Sym2 M` whose entries lie in $A$
(`Papers.arxiv_2610_26737.unorderedPairs`). For each $t \in M$,
`Papers.arxiv_2610_26737.unorderedRepCount A t` counts the unordered pairs $\{a, b\} \subseteq A$
with $a + b = t$, and `Papers.arxiv_2610_26737.unorderedCollisionExcess A` sums $u_A(t) - 1$ over
all $t \in M$.

## Main declarations

* `Papers.arxiv_2610_26737.addSum`, `Papers.arxiv_2610_26737.addSum_def`,
  `Papers.arxiv_2610_26737.addSum_mk`: sum of an unordered pair in `Sym2 M`.
* `Papers.arxiv_2610_26737.unorderedPairs`, `Papers.arxiv_2610_26737.unorderedPairs_def`,
  `Papers.arxiv_2610_26737.mem_unorderedPairs_iff`,
  `Papers.arxiv_2610_26737.mk_mem_unorderedPairs_iff`,
  `Papers.arxiv_2610_26737.finite_unorderedPairs`, `Papers.arxiv_2610_26737.ncard_unorderedPairs`:
  unordered pairs drawn from $A$ and the identity $2\,|\mathrm{Sym}^2(A)| = |A|^2 + |A|$.
* `Papers.arxiv_2610_26737.unorderedRepSet`, `Papers.arxiv_2610_26737.unorderedRepCount`,
  `Papers.arxiv_2610_26737.unorderedCollisionExcess`: unordered representation fiber, representation
  count $u_A(t)$, and unordered collision excess $\mathrm{Col}_{\mathrm{un}}(A)$, together with `ℤ`-
  and `ℝ`-valued `max`-sum characterizations
  `Papers.arxiv_2610_26737.cast_int_unorderedCollisionExcess_eq_finsum_max` and
  `Papers.arxiv_2610_26737.cast_real_unorderedCollisionExcess_eq_finsum_max`.
* `Papers.arxiv_2610_26737.ncard_add_self_add_unorderedCollisionExcess`,
  `Papers.arxiv_2610_26737.two_mul_ncard_add_self_add_unorderedCollisionExcess`,
  `Papers.arxiv_2610_26737.ncard_add_self_eq_sub_unorderedCollisionExcess`,
  `Papers.arxiv_2610_26737.ncard_add_self_div_sq_eq`: exact `ℕ`- and `ℝ`-valued forms of the
  collision identity relating $|A + A|$, $|A|$, and $\mathrm{Col}_{\mathrm{un}}(A)$.
* `Papers.arxiv_2610_26737.unorderedCollisionExcess_insert_zero_le`,
  `Papers.arxiv_2610_26737.unorderedCollisionExcess_le_sdiff_zero`: upper bound
  $\mathrm{Col}_{\mathrm{un}}(A \cup \{0\}) \le \mathrm{Col}_{\mathrm{un}}(A) + |A| + 1$ when $0
  \notin A$ and its unconditional corollary for $A \setminus \{0\}$.
* `Papers.arxiv_2610_26737.unorderedCollisionExcess_le_ncard_filter_of_injOn_compl`:
  good/bad pair decomposition bound $\mathrm{Col}_{\mathrm{un}}(A) \le |\text{bad pairs}|$ whenever
  `Papers.arxiv_2610_26737.addSum` is injective on good pairs.
* `Papers.arxiv_2610_26737.unorderedCollisionExcess_one_two_four`,
  `Papers.arxiv_2610_26737.unorderedCollisionExcess_one_two_three`,
  `Papers.arxiv_2610_26737.unorderedCollisionExcess_zero_one_two_three`: concrete benchmark
  witnesses on `Set ℤ`.

## Source correspondence

Anchored to `arXiv:2610.26737v1` (`main.tex`):
* Section 3.1, Definition 3.2 (`\label{def:unrep}`): `Papers.arxiv_2610_26737.addSum`,
  `Papers.arxiv_2610_26737.unorderedPairs`, `Papers.arxiv_2610_26737.unorderedRepSet`,
  `Papers.arxiv_2610_26737.unorderedRepCount`, `Papers.arxiv_2610_26737.unorderedCollisionExcess`,
  `Papers.arxiv_2610_26737.cast_int_unorderedCollisionExcess_eq_finsum_max`,
  `Papers.arxiv_2610_26737.cast_real_unorderedCollisionExcess_eq_finsum_max`.
* Section 3.1, Lemma 3.3 (`\label{lem:collision-identity}`):
  `Papers.arxiv_2610_26737.two_mul_ncard_add_self_add_unorderedCollisionExcess`,
  `Papers.arxiv_2610_26737.ncard_add_self_eq_sub_unorderedCollisionExcess`,
  `Papers.arxiv_2610_26737.ncard_add_self_div_sq_eq`.
* Section 3.1, Lemma 3.4 (`\label{lem:adjoin-zero}`):
  `Papers.arxiv_2610_26737.unorderedCollisionExcess_insert_zero_le`,
  `Papers.arxiv_2610_26737.unorderedCollisionExcess_le_sdiff_zero`.
* Section 3.4, Proposition 3.8 (`\label{prop:collision-bound}`, good/bad pair decomposition):
  `Papers.arxiv_2610_26737.unorderedCollisionExcess_le_ncard_filter_of_injOn_compl`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_26737

open Set
open scoped Pointwise

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- The sum of the two entries of an unordered pair in an additive commutative monoid. -/
def addSum (p : Sym2 M) : M :=
  Sym2.lift ⟨(· + ·), add_comm⟩ p

/-- Definitional unfolding of `Papers.arxiv_2610_26737.addSum` via `Sym2.lift`. -/
lemma addSum_def (p : Sym2 M) : addSum p = Sym2.lift ⟨(· + ·), add_comm⟩ p := by
  rfl

@[simp, grind =]
lemma addSum_mk (a b : M) : addSum s(a, b) = a + b := by
  rfl

end AddCommMonoid


section UnorderedPairs

variable {M : Type*}

/-- The set of unordered pairs (two-element multisets, allowing repetition) whose entries belong
to `A`. -/
def unorderedPairs (A : Set M) : Set (Sym2 M) :=
  {p : Sym2 M | ∀ x ∈ p, x ∈ A}

/-- Definitional unfolding of `Papers.arxiv_2610_26737.unorderedPairs`. -/
lemma unorderedPairs_def (A : Set M) : (unorderedPairs A) = {p : Sym2 M | ∀ x ∈ p, x ∈ A} := by
  rfl

lemma mem_unorderedPairs_iff {A : Set M} {p : Sym2 M} :
    p ∈ (unorderedPairs A) ↔ ∀ x ∈ p, x ∈ A := by
  rfl

@[simp, grind =]
lemma mk_mem_unorderedPairs_iff {A : Set M} {a b : M} :
    s(a, b) ∈ (unorderedPairs A) ↔ a ∈ A ∧ b ∈ A := by
  simp [mem_unorderedPairs_iff]

@[simp]
lemma unorderedPairs_empty : unorderedPairs (∅ : Set M) = ∅ := by
  ext ⟨a, b⟩
  simp

/-- Monotonicity of `Papers.arxiv_2610_26737.unorderedPairs` with respect to set inclusion. -/
lemma unorderedPairs_mono {A B : Set M} (hAB : A ⊆ B) :
    (unorderedPairs A) ⊆ (unorderedPairs B) :=
  fun _ hp x hx ↦ hAB (hp x hx)

private lemma coe_sym2_toFinset_eq_unorderedPairs {A : Set M} (hA : A.Finite) :
    (hA.toFinset.sym2 : Set (Sym2 M)) = (unorderedPairs A) := by
  ext ⟨a, b⟩
  simp

private lemma two_mul_choose_succ_two (k : ℕ) : 2 * (k + 1).choose 2 = k ^ 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, mul_add]
    linarith

/-- If `A` is finite, then the set `(unorderedPairs A)` of unordered pairs drawn from `A` is
finite. -/
lemma finite_unorderedPairs {A : Set M} (hA : A.Finite) : (unorderedPairs A).Finite := by
  rw [← coe_sym2_toFinset_eq_unorderedPairs hA]
  exact Finset.finite_toSet _

/-- For a finite set `A`, twice the cardinality of `(unorderedPairs A)` equals `|A|^2 + |A|`. -/
lemma ncard_unorderedPairs {A : Set M} (hA : A.Finite) :
    2 * (unorderedPairs A).ncard = A.ncard ^ 2 + A.ncard := by
  classical
  rw [← coe_sym2_toFinset_eq_unorderedPairs hA, ncard_coe_finset, Finset.card_sym2,
    ncard_eq_toFinset_card A hA]
  exact two_mul_choose_succ_two hA.toFinset.card

end UnorderedPairs

section FiberSum

private lemma finsum_ncard_fibers {α β : Type*} {S : Set α} (hS : S.Finite) (f : α → β) :
    (∑ᶠ b : β, {x ∈ S | f x = b}.ncard) = S.ncard := by
  classical
  let s : Finset α := hS.toFinset
  have hcard : ∀ b : β, {x ∈ S | f x = b}.ncard = (s.filter fun x ↦ f x = b).card := by
    intro b
    have hEq : ((s.filter fun x ↦ f x = b : Finset α) : Set α) = {x ∈ S | f x = b} := by
      ext x
      simp [s]
    rw [← hEq, ncard_coe_finset]
  have hsupp : Function.support (fun b : β ↦ {x ∈ S | f x = b}.ncard) ⊆ ↑(s.image f) := by
    intro b hb
    rw [Function.mem_support, hcard, Finset.card_ne_zero] at hb
    obtain ⟨x, hx⟩ := hb
    rw [Finset.mem_filter] at hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx.1, hx.2⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc
    (∑ b ∈ s.image f, {x ∈ S | f x = b}.ncard)
        = ∑ b ∈ s.image f, (s.filter fun x ↦ f x = b).card := by
          refine Finset.sum_congr rfl fun b _ ↦ hcard b
    _ = s.card := (Finset.card_eq_sum_card_image f s).symm
    _ = S.ncard := (ncard_eq_toFinset_card S hS).symm

end FiberSum

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- The set of unordered pairs with entries in `A` whose sum equals `t`. -/
def unorderedRepSet (A : Set M) (t : M) : Set (Sym2 M) :=
  {p ∈ (unorderedPairs A) | addSum p = t}

/-- Definitional unfolding of `Papers.arxiv_2610_26737.unorderedRepSet`. -/
lemma unorderedRepSet_def (A : Set M) (t : M) :
    unorderedRepSet A t = {p ∈ (unorderedPairs A) | addSum p = t} := by
  rfl

@[simp, grind =]
lemma mem_unorderedRepSet_iff {A : Set M} {t : M} {p : Sym2 M} :
    p ∈ unorderedRepSet A t ↔ p ∈ (unorderedPairs A) ∧ addSum p = t := by
  rfl

@[simp]
lemma unorderedRepSet_empty (t : M) : unorderedRepSet (∅ : Set M) t = ∅ := by
  ext ⟨a, b⟩
  simp

/-- The unordered representation function $u_A(t)$, counting unordered pairs $\{a, b\} \subseteq A$
with $a + b = t$. -/
noncomputable def unorderedRepCount (A : Set M) (t : M) : ℕ :=
  (unorderedRepSet A t).ncard

/-- Definitional unfolding of `Papers.arxiv_2610_26737.unorderedRepCount`. -/
lemma unorderedRepCount_def (A : Set M) (t : M) :
    unorderedRepCount A t = (unorderedRepSet A t).ncard := by
  rfl

/-- The unordered collision excess $\mathrm{Col}_{\mathrm{un}}(A) = \sum_t (u_A(t) - 1)$,
where subtraction in `ℕ` truncates at zero so summands with $u_A(t) \le 1$ vanish. -/
noncomputable def unorderedCollisionExcess (A : Set M) : ℕ :=
  ∑ᶠ t : M, (unorderedRepCount A t - 1)

/-- Definitional unfolding of `Papers.arxiv_2610_26737.unorderedCollisionExcess`. -/
lemma unorderedCollisionExcess_def (A : Set M) :
    unorderedCollisionExcess A = ∑ᶠ t : M, (unorderedRepCount A t - 1) := by
  rfl

@[simp]
lemma unorderedRepCount_empty (t : M) : unorderedRepCount (∅ : Set M) t = 0 := by
  simp [unorderedRepCount_def]

@[simp]
lemma unorderedCollisionExcess_empty : unorderedCollisionExcess (∅ : Set M) = 0 := by
  simp [unorderedCollisionExcess_def]

/-- If `A` is finite, then the representation fiber `unorderedRepSet A t` is finite for each `t`. -/
lemma finite_unorderedRepSet {A : Set M} (hA : A.Finite) (t : M) :
    (unorderedRepSet A t).Finite :=
  (finite_unorderedPairs hA).subset fun _ hp ↦ hp.1

private lemma unorderedRepSet_nonempty_iff {A : Set M} {t : M} :
    (unorderedRepSet A t).Nonempty ↔ t ∈ A + A := by
  constructor
  · rintro ⟨⟨a, b⟩, hp⟩
    rw [mem_unorderedRepSet_iff, mk_mem_unorderedPairs_iff, addSum_mk] at hp
    exact ⟨a, hp.1.1, b, hp.1.2, hp.2⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨s(a, b), by simp [ha, hb]⟩

/-- For a finite subset `A`, an element `t` has at least one unordered representation by `A`
if and only if `t ∈ A + A`. -/
lemma one_le_unorderedRepCount_iff_mem_add_self {A : Set M} {t : M} (hA : A.Finite) :
    1 ≤ unorderedRepCount A t ↔ t ∈ A + A := by
  rw [unorderedRepCount_def, Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero,
    ncard_pos ((finite_unorderedRepSet hA t)), unorderedRepSet_nonempty_iff]

/-- For a finite subset `A`, `unorderedRepCount A t = 0` if and only if `t ∉ A + A`. -/
lemma unorderedRepCount_eq_zero_iff_notMem_add_self {A : Set M} {t : M} (hA : A.Finite) :
    unorderedRepCount A t = 0 ↔ t ∉ A + A := by
  rw [← not_iff_not, ← ne_eq, ← Nat.one_le_iff_ne_zero,
    one_le_unorderedRepCount_iff_mem_add_self hA, not_not]

private lemma support_unorderedRepCount_subset_add_self (A : Set M) :
    Function.support (unorderedRepCount A) ⊆ A + A := by
  intro t ht
  rw [Function.mem_support, unorderedRepCount_def] at ht
  exact unorderedRepSet_nonempty_iff.mp (nonempty_of_ncard_ne_zero ht)

/-- For a finite subset `A`, the unordered representation function `unorderedRepCount A` has
finite support (contained in `A + A`). -/
lemma hasFiniteSupport_unorderedRepCount {A : Set M} (hA : A.Finite) :
    Function.HasFiniteSupport (unorderedRepCount A) :=
  (hA.add hA).subset (support_unorderedRepCount_subset_add_self A)

private lemma hasFiniteSupport_unorderedRepCount_sub_one {A : Set M} (hA : A.Finite) :
    Function.HasFiniteSupport (fun t : M ↦ unorderedRepCount A t - 1) :=
  (hasFiniteSupport_unorderedRepCount hA).subset fun t ht ↦ by
    rw [Function.mem_support] at ht ⊢
    omega

private lemma finsum_unorderedRepCount_eq_ncard_unorderedPairs {A : Set M} (hA : A.Finite) :
    (∑ᶠ t : M, unorderedRepCount A t) = (unorderedPairs A).ncard :=
  finsum_ncard_fibers (finite_unorderedPairs hA) addSum

/-- Twice the sum of unordered representation counts over all `t` equals `|A|^2 + |A|`. -/
lemma finsum_unorderedRepCount_eq {A : Set M} (hA : A.Finite) :
    2 * (∑ᶠ t : M, unorderedRepCount A t) = A.ncard ^ 2 + A.ncard := by
  rw [finsum_unorderedRepCount_eq_ncard_unorderedPairs hA, ncard_unorderedPairs hA]

private lemma cast_int_sub_one_eq_max (n : ℕ) :
    ((n - 1 : ℕ) : ℤ) = max ((n : ℤ) - 1) 0 := by
  omega

private lemma cast_real_sub_one_eq_max (n : ℕ) :
    ((n - 1 : ℕ) : ℝ) = max ((n : ℝ) - 1) 0 := by
  cases n with
  | zero => norm_num
  | succ k => simp

/-- Characterization of `Papers.arxiv_2610_26737.unorderedCollisionExcess` in `ℤ` as the finite sum
of
`max (u_A(t) - 1) 0`. -/
lemma cast_int_unorderedCollisionExcess_eq_finsum_max {A : Set M} (hA : A.Finite) :
    (unorderedCollisionExcess A : ℤ) = ∑ᶠ t : M, max ((unorderedRepCount A t : ℤ) - 1) 0 := by
  classical
  let T : Finset M := (hA.add hA).toFinset
  have hsupp₁ : Function.support (fun t : M ↦ unorderedRepCount A t - 1) ⊆ ↑T := by
    intro t ht
    rw [Finset.mem_coe, Finite.mem_toFinset]
    exact support_unorderedRepCount_subset_add_self A (by
      rw [Function.mem_support] at ht ⊢
      omega)
  have hsupp₂ :
      Function.support (fun t : M ↦ max ((unorderedRepCount A t : ℤ) - 1) 0) ⊆ ↑T := by
    intro t ht
    apply hsupp₁
    rw [Function.mem_support, ← cast_int_sub_one_eq_max] at ht
    rw [Function.mem_support]
    exact fun h0 ↦ ht (by simp [h0])
  rw [unorderedCollisionExcess_def, finsum_eq_sum_of_support_subset _ hsupp₁,
    finsum_eq_sum_of_support_subset _ hsupp₂]
  change (Nat.castAddMonoidHom ℤ) (∑ t ∈ T, (unorderedRepCount A t - 1)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ cast_int_sub_one_eq_max (unorderedRepCount A t)

/-- Characterization of `Papers.arxiv_2610_26737.unorderedCollisionExcess` in `ℝ` as the finite sum
of
`max (u_A(t) - 1) 0`. -/
lemma cast_real_unorderedCollisionExcess_eq_finsum_max {A : Set M} (hA : A.Finite) :
    (unorderedCollisionExcess A : ℝ) = ∑ᶠ t : M, max ((unorderedRepCount A t : ℝ) - 1) 0 := by
  classical
  let T : Finset M := (hA.add hA).toFinset
  have hsupp₁ : Function.support (fun t : M ↦ unorderedRepCount A t - 1) ⊆ ↑T := by
    intro t ht
    rw [Finset.mem_coe, Finite.mem_toFinset]
    exact support_unorderedRepCount_subset_add_self A (by
      rw [Function.mem_support] at ht ⊢
      omega)
  have hsupp₂ :
      Function.support (fun t : M ↦ max ((unorderedRepCount A t : ℝ) - 1) 0) ⊆ ↑T := by
    intro t ht
    apply hsupp₁
    rw [Function.mem_support, ← cast_real_sub_one_eq_max] at ht
    rw [Function.mem_support]
    exact fun h0 ↦ ht (by simp [h0])
  rw [unorderedCollisionExcess_def, finsum_eq_sum_of_support_subset _ hsupp₁,
    finsum_eq_sum_of_support_subset _ hsupp₂]
  change (Nat.castAddMonoidHom ℝ) (∑ t ∈ T, (unorderedRepCount A t - 1)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ cast_real_sub_one_eq_max (unorderedRepCount A t)

/-- Exact `ℕ` partition identity: the sumset cardinality `|A + A|` plus the unordered collision
excess equals the number of unordered pairs drawn from `A`. -/
lemma ncard_add_self_add_unorderedCollisionExcess {A : Set M} (hA : A.Finite) :
    (A + A).ncard + unorderedCollisionExcess A = (unorderedPairs A).ncard := by
  classical
  let T : Finset M := (hA.add hA).toFinset
  have hTcard : (A + A).ncard = T.card := ncard_eq_toFinset_card (A + A) (hA.add hA)
  have hsupp₁ : Function.support (unorderedRepCount A) ⊆ ↑T := by
    intro t ht
    rw [Finset.mem_coe, Finite.mem_toFinset]
    exact support_unorderedRepCount_subset_add_self A ht
  have hsupp₂ : Function.support (fun t : M ↦ unorderedRepCount A t - 1) ⊆ ↑T := by
    intro t ht
    apply hsupp₁
    rw [Function.mem_support] at ht ⊢
    omega
  rw [← finsum_unorderedRepCount_eq_ncard_unorderedPairs hA,
    finsum_eq_sum_of_support_subset _ hsupp₁, unorderedCollisionExcess_def,
    finsum_eq_sum_of_support_subset _ hsupp₂, hTcard, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have h1 : 1 ≤ unorderedRepCount A t := by
    rw [one_le_unorderedRepCount_iff_mem_add_self hA]
    exact (Finite.mem_toFinset (hA.add hA)).mp ht
  omega

/-- Exact `ℕ` form of the collision identity:
`2 * (|A + A| + Col_un(A)) = |A|^2 + |A|` for any finite subset `A` of an additive commutative
monoid. -/
theorem two_mul_ncard_add_self_add_unorderedCollisionExcess {A : Set M} (hA : A.Finite) :
    2 * ((A + A).ncard + unorderedCollisionExcess A) = A.ncard ^ 2 + A.ncard := by
  rw [ncard_add_self_add_unorderedCollisionExcess hA, ncard_unorderedPairs hA]

/-- Real-valued collision identity expressing `|A + A|` in terms of `|A|` and the unordered
collision excess `unorderedCollisionExcess A`. -/
theorem ncard_add_self_eq_sub_unorderedCollisionExcess {A : Set M} (hA : A.Finite) :
    ((A + A).ncard : ℝ) =
      ((A.ncard : ℝ) ^ 2 + (A.ncard : ℝ)) / 2 - (unorderedCollisionExcess A : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_ncard_add_self_add_unorderedCollisionExcess hA)
  push_cast at h
  linarith

/-- Normalized real-valued collision identity for a finite nonempty subset `A` of an additive
commutative monoid:
`|A + A| / |A|^2 = 1 / 2 + 1 / (2 * |A|) - Col_un(A) / |A|^2`. -/
theorem ncard_add_self_div_sq_eq {A : Set M} (hA : A.Finite) (hne : A.Nonempty) :
    ((A + A).ncard : ℝ) / (A.ncard : ℝ) ^ 2 =
      1 / 2 + 1 / (2 * (A.ncard : ℝ)) -
        (unorderedCollisionExcess A : ℝ) / (A.ncard : ℝ) ^ 2 := by
  have hpos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.mpr ((ncard_pos hA).mpr hne)
  have hne_zero : (A.ncard : ℝ) ≠ 0 := hpos.ne'
  rw [ncard_add_self_eq_sub_unorderedCollisionExcess hA]
  field_simp

/-- Adjoining `0` to a finite subset `A` not containing `0` increases the unordered collision
excess by at most `|A| + 1`. -/
theorem unorderedCollisionExcess_insert_zero_le {A : Set M} (hA : A.Finite) (h0 : (0 : M) ∉ A) :
    unorderedCollisionExcess (insert (0 : M) A) ≤ unorderedCollisionExcess A + A.ncard + 1 := by
  set B : Set M := insert (0 : M) A
  have hB : B.Finite := hA.insert 0
  have hBcard : B.ncard = A.ncard + 1 := ncard_insert_of_notMem h0 hA
  have hsub : A + A ⊆ B + B := add_subset_add (subset_insert 0 A) (subset_insert 0 A)
  have hle : (A + A).ncard ≤ (B + B).ncard := ncard_le_ncard hsub (hB.add hB)
  have hIdA := two_mul_ncard_add_self_add_unorderedCollisionExcess hA
  have hIdB := two_mul_ncard_add_self_add_unorderedCollisionExcess hB
  rw [hBcard] at hIdB
  nlinarith

/-- For any finite subset `A` of an additive commutative monoid, the unordered collision excess of
`A` is bounded by that of `A \ {0}` plus `|A \ {0}| + 1`. -/
theorem unorderedCollisionExcess_le_sdiff_zero {A : Set M} (hA : A.Finite) :
    unorderedCollisionExcess A ≤ unorderedCollisionExcess (A \ {0}) + (A \ {0}).ncard + 1 := by
  by_cases h0 : (0 : M) ∈ A
  · have hEq : insert (0 : M) (A \ {0}) = A := by
      rw [insert_sdiff_singleton, insert_eq_of_mem h0]
    have hnotMem : (0 : M) ∉ A \ {0} := by simp
    simpa [hEq] using unorderedCollisionExcess_insert_zero_le hA.sdiff hnotMem
  · rw [sdiff_singleton_eq_self h0]
    omega

/-- Good/bad pair decomposition bound: if `Papers.arxiv_2610_26737.addSum` is injective on the
complement of `bad`
inside `(unorderedPairs A)`, then the unordered collision excess of `A` is at most the number of
unordered pairs in `(unorderedPairs A)` satisfying `bad`. -/
theorem unorderedCollisionExcess_le_ncard_filter_of_injOn_compl {A : Set M} (hA : A.Finite)
    (bad : Sym2 M → Prop) (hgood : Set.InjOn addSum {p ∈ (unorderedPairs A) | ¬bad p}) :
    unorderedCollisionExcess A ≤ {p ∈ (unorderedPairs A) | bad p}.ncard := by
  let fBad : M → ℕ := fun t ↦ {p ∈ unorderedRepSet A t | bad p}.ncard
  have hBadSetFin : {p ∈ (unorderedPairs A) | bad p}.Finite :=
    (finite_unorderedPairs hA).subset fun _ hp ↦ hp.1
  have hBadFiberEq : ∀ t : M,
      {p ∈ unorderedRepSet A t | bad p} =
        {p ∈ {q ∈ (unorderedPairs A) | bad q} | addSum p = t} := by
    intro t
    ext p
    change (p ∈ unorderedRepSet A t ∧ bad p) ↔
      ((p ∈ (unorderedPairs A) ∧ bad p) ∧ addSum p = t)
    rw [mem_unorderedRepSet_iff]
    tauto
  have hSumBad : (∑ᶠ t : M, fBad t) = {p ∈ (unorderedPairs A) | bad p}.ncard := by
    rw [← finsum_ncard_fibers hBadSetFin addSum]
    exact finsum_congr fun t ↦ by rw [← hBadFiberEq t]
  have hSuppBad : Function.HasFiniteSupport fBad := by
    refine (hasFiniteSupport_unorderedRepCount hA).subset fun t ht ↦ ?_
    rw [Function.mem_support] at ht ⊢
    intro h0
    apply ht
    have hle : fBad t ≤ unorderedRepCount A t :=
      ncard_le_ncard (fun _ hp ↦ hp.1) ((finite_unorderedRepSet hA t))
    omega
  have hPointwise : ∀ t : M, unorderedRepCount A t - 1 ≤ fBad t := by
    intro t
    have hUnion :
        unorderedRepSet A t =
          {p ∈ unorderedRepSet A t | bad p} ∪ {p ∈ unorderedRepSet A t | ¬bad p} := by
      ext p
      by_cases hb : bad p <;> simp [hb]
    have hGoodFin : {p ∈ unorderedRepSet A t | ¬bad p}.Finite :=
      ((finite_unorderedRepSet hA t)).subset fun _ hp ↦ hp.1
    have hGoodLeOne : {p ∈ unorderedRepSet A t | ¬bad p}.ncard ≤ 1 := by
      rw [Set.ncard_le_one hGoodFin]
      intro p hp q hq
      have hp' : p ∈ unorderedRepSet A t ∧ ¬bad p := hp
      have hq' : q ∈ unorderedRepSet A t ∧ ¬bad q := hq
      rw [mem_unorderedRepSet_iff] at hp' hq'
      exact hgood ⟨hp'.1.1, hp'.2⟩ ⟨hq'.1.1, hq'.2⟩ (hp'.1.2.trans hq'.1.2.symm)
    have hCountLe :
        unorderedRepCount A t ≤
          fBad t + {p ∈ unorderedRepSet A t | ¬bad p}.ncard :=
      calc
        unorderedRepCount A t
            = ({p ∈ unorderedRepSet A t | bad p} ∪
                {p ∈ unorderedRepSet A t | ¬bad p}).ncard := by
              rw [unorderedRepCount_def, ← hUnion]
        _ ≤ fBad t + {p ∈ unorderedRepSet A t | ¬bad p}.ncard :=
              ncard_union_le _ _
    omega
  rw [unorderedCollisionExcess_def, ← hSumBad]
  exact finsum_le_finsum (hasFiniteSupport_unorderedRepCount_sub_one hA) hSuppBad hPointwise

end AddCommMonoid

section Benchmarks

private lemma two_mul_card_add_unorderedCollisionExcess_coe_finset
    {M : Type*} [AddCommMonoid M] [DecidableEq M] (S : Finset M) :
    2 * ((S + S).card + unorderedCollisionExcess (S : Set M)) = S.card ^ 2 + S.card := by
  have hId := two_mul_ncard_add_self_add_unorderedCollisionExcess S.finite_toSet
  have hAdd : (S : Set M) + (S : Set M) = ↑(S + S) := (Finset.coe_add S S).symm
  rwa [hAdd, ncard_coe_finset, ncard_coe_finset] at hId

/-- Concrete Sidon benchmark witness: `{1, 2, 4} ⊆ ℤ` has zero unordered collision excess. -/
theorem unorderedCollisionExcess_one_two_four :
    unorderedCollisionExcess ({1, 2, 4} : Set ℤ) = 0 := by
  have h := two_mul_card_add_unorderedCollisionExcess_coe_finset ({1, 2, 4} : Finset ℤ)
  have hc₁ : ({1, 2, 4} : Finset ℤ).card = 3 := by decide
  have hc₂ : (({1, 2, 4} : Finset ℤ) + {1, 2, 4}).card = 6 := by decide
  simp only [Finset.coe_insert, Finset.coe_singleton, hc₁, hc₂] at h
  omega

/-- Concrete non-Sidon benchmark witness: `{1, 2, 3} ⊆ ℤ` has unordered collision excess `1`
(from `1 + 3 = 2 + 2 = 4`). -/
theorem unorderedCollisionExcess_one_two_three :
    unorderedCollisionExcess ({1, 2, 3} : Set ℤ) = 1 := by
  have h := two_mul_card_add_unorderedCollisionExcess_coe_finset ({1, 2, 3} : Finset ℤ)
  have hc₁ : ({1, 2, 3} : Finset ℤ).card = 3 := by decide
  have hc₂ : (({1, 2, 3} : Finset ℤ) + {1, 2, 3}).card = 5 := by decide
  simp only [Finset.coe_insert, Finset.coe_singleton, hc₁, hc₂] at h
  omega

/-- Concrete benchmark witness with `0` adjoined: `{0, 1, 2, 3} ⊆ ℤ` has unordered collision
excess `3`. -/
theorem unorderedCollisionExcess_zero_one_two_three :
    unorderedCollisionExcess ({0, 1, 2, 3} : Set ℤ) = 3 := by
  have h := two_mul_card_add_unorderedCollisionExcess_coe_finset ({0, 1, 2, 3} : Finset ℤ)
  have hc₁ : ({0, 1, 2, 3} : Finset ℤ).card = 4 := by decide
  have hc₂ : (({0, 1, 2, 3} : Finset ℤ) + {0, 1, 2, 3}).card = 7 := by decide
  simp only [Finset.coe_insert, Finset.coe_singleton, hc₁, hc₂] at h
  omega

end Benchmarks

end Papers.arxiv_2610_26737
