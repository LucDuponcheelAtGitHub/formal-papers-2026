module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Manuilov, "On ideals in the
   semilattice of coarse equivalence classes of metrics", arXiv:2606.27816v2,
   https://arxiv.org/abs/2606.27816v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Ideal
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Possibly-Empty Ideals in Join-Semilattices and Their Product Topology

This file formalizes Section 3 ("Ideals in semilattices") of Vladimir Manuilov,
*On ideals in the semilattice of coarse equivalence classes of metrics*, `arXiv:2606.27816v2`,
under standard Lean axioms.

Unlike `Order.Ideal L` in Mathlib (which requires every ideal to be nonempty), Section 3 of
`arXiv:2606.27816v2` works with the set `I(L)` of all downward-closed join-subsemilattices of a
join-semilattice `L`, explicitly including the empty ideal `∅ ∈ I(L)` so that `I(L)` forms a
closed subspace of `{0, 1}^L` and `∅` becomes an isolated point when `L` has a bottom element.
Restricting to nonempty ideals recovers `Order.Ideal L` up to canonical order isomorphism
(`Order.SemilatticeIdeal.nonemptyOrderIsoIdeal`).

## Main declarations

* `Order.SemilatticeIdeal L`: possibly-empty ideals of a join-semilattice `L` (`I(L)`), equipped
  with `SetLike`, inclusion `PartialOrder`, intersection `SemilatticeInf`, `OrderBot` (`⊥ = ∅`),
  and `OrderTop` (`⊤ = Set.univ`).
* `Order.SemilatticeIdeal.principal`, `Order.SemilatticeIdeal.principalOrderEmbedding`,
  `Order.SemilatticeIdeal.IsPrincipal`: principal ideals `F_a = {b ∈ L | b ≤ a}` and the order
  embedding `L ↪o SemilatticeIdeal L`.
* `Order.NonemptySemilatticeIdeal L`, `Order.SemilatticeIdeal.nonemptyOrderIsoIdeal`: the subtype
  `I(L) \ {∅}` of nonempty semilattice ideals and its canonical order isomorphism
  `NonemptySemilatticeIdeal L ≃o Order.Ideal L`.
* `Order.SemilatticeIdeal.charFun`, `Order.SemilatticeIdeal.instTopologicalSpace`: characteristic
  function `SemilatticeIdeal L → (L → Bool)` and the induced product topology on `I(L)`.
* `Order.SemilatticeIdeal.isClosed_range_charFun`,
  `Order.SemilatticeIdeal.isClosedEmbedding_charFun`: closedness of `I(L) ⊆ {0, 1}^L`.
* `Order.SemilatticeIdeal.instCompactSpace`, `Order.SemilatticeIdeal.instT2Space`: compact
  Hausdorff structure on `SemilatticeIdeal L`.
* `Order.SemilatticeIdeal.continuous_inf`: continuity of binary intersection on
  `SemilatticeIdeal L`.
* `Order.SemilatticeIdeal.isOpen_singleton_bot`, `Order.SemilatticeIdeal.nhds_bot_eq_pure`:
  when `L` has a bottom element, `⊥` (`∅`) is an isolated point of `SemilatticeIdeal L`.
* `Order.SemilatticeIdeal.subset_closure_range_principal`,
  `Order.SemilatticeIdeal.denseRange_principalNonempty`,
  `Order.SemilatticeIdeal.instCompactSpaceNonempty`,
  `Order.SemilatticeIdeal.compactification_nonemptySemilatticeIdeal`,
  `Order.SemilatticeIdeal.compactification_nonemptySemilatticeIdeal_of_lattice`: density of
  principal ideals in `I(L) \ {∅}` for any join-semilattice `L`, and compactification of `L` by
  `NonemptySemilatticeIdeal L` when `L` has a bottom element.
* `Order.SemilatticeIdeal.isSingleton_iff_eq_principal_bot`: characterization of `principal ⊥` as
  the unique singleton ideal of `L` when `L` has a bottom element.
* `Order.SemilatticeIdeal.not_principal_subset_of_lt`,
  `Order.SemilatticeIdeal.not_principal_subset_fin_two`: counterexample to the reversed inclusion
  remark for principal ideals.
* `Order.SemilatticeIdeal.not_isPrincipal_top_nat`,
  `Order.SemilatticeIdeal.top_nat_mem_closure_range_principal`: concrete non-principal corona
  witness on `ℕ`.
* `Order.SemilatticeIdeal.notMem_principal_inf_left`,
  `Order.SemilatticeIdeal.notMem_principal_inf_fin_two_prod`: counterexamples showing `a` need
  not belong to `principal (a ⊓ b)` when `¬ a ≤ b`.

## Source correspondence

* `corona-metrics.tex`, lines 285–295 (ideals `I(L)`, principal
  ideals `F_a`, binary intersections): `Order.SemilatticeIdeal`,
  `Order.SemilatticeIdeal.principal`, `Order.SemilatticeIdeal.instSemilatticeInf`.
* Lines 298–321 (Lemma 3.1): `Order.SemilatticeIdeal.charFun`,
  `Order.SemilatticeIdeal.isClosed_range_charFun`,
  `Order.SemilatticeIdeal.isClosedEmbedding_charFun`.
* Lines 323–326 (Corollary 3.2): `Order.SemilatticeIdeal.instCompactSpace`,
  `Order.SemilatticeIdeal.instT2Space`.
* Lines 329–335 (Lemma 3.3): `Order.SemilatticeIdeal.isOpen_singleton_bot`,
  `Order.SemilatticeIdeal.nhds_bot_eq_pure`.
* Lines 338–349 (Lemma 3.4): `Order.SemilatticeIdeal.subset_closure_range_principal`,
  `Order.SemilatticeIdeal.denseRange_principalNonempty`,
  `Order.SemilatticeIdeal.instCompactSpaceNonempty`,
  `Order.SemilatticeIdeal.compactification_nonemptySemilatticeIdeal`,
  `Order.SemilatticeIdeal.compactification_nonemptySemilatticeIdeal_of_lattice`.
* Line 354 (unique singleton ideal): `Order.SemilatticeIdeal.isSingleton_iff_eq_principal_bot`.

## Formalization notes

* In the proof of Lemma 3.4 (`corona-metrics.tex`, line 348, `arXiv:2606.27816v2`), for a basic
  open neighborhood `U_{α₁,...,αₙ; β₁,...,βₘ}(F)` with `αᵢ ∈ F` and `βⱼ ∉ F`, the witness `γ` is
  written as the meet `γ = α₁ ∧ ⋯ ∧ αₙ`, which ensures `γ ∈ F` by downward closure and
  `βⱼ ∉ F_γ`, but does not ensure `αᵢ ∈ F_γ` (`αᵢ ≤ γ`) when `n ≥ 2`: whenever `¬ a ≤ b` in a
  lattice `L`, `a ∉ principal (a ⊓ b)` (`Order.SemilatticeIdeal.notMem_principal_inf_left`,
  `Order.SemilatticeIdeal.notMem_principal_inf_fin_two_prod`). Taking the join `γ = α₁ ∨ ⋯ ∨ αₙ`
  instead yields `γ ∈ F` because `F` is a join-subsemilattice, gives `αᵢ ≤ γ` (`αᵢ ∈ F_γ`) for
  every `i`, and still prevents `βⱼ ≤ γ` (`βⱼ ∈ F_γ`) by downward closure of `F`. Consequently,
  density of principal ideals in `I(L) \ {∅}` holds for every join-semilattice `L` without
  requiring meets (`Order.SemilatticeIdeal.subset_closure_range_principal`).
* On line 352 (`corona-metrics.tex`, `arXiv:2606.27816v2`), the remark states "If `a ⪯ b` then
  `F_b ⊂ F_a`". Since `F_a = {c ∈ L : c ⪯ a}`, `a ≤ b` implies the forward inclusion `F_a ⊆ F_b`
  (`Order.SemilatticeIdeal.principal_le_principal_iff`), whereas `F_b ⊆ F_a` fails whenever `a < b`
  (`Order.SemilatticeIdeal.not_principal_subset_of_lt`,
  `Order.SemilatticeIdeal.not_principal_subset_fin_two`).
-/

public section

open Topology

namespace Papers.arxiv_2606_27816

namespace Order

/-- A possibly-empty ideal of a join-semilattice `L`: a downward-closed subset closed under binary
joins `⊔`. Unlike `Order.Ideal L`, the empty set is permitted as an ideal. -/
structure SemilatticeIdeal (L : Type*) [SemilatticeSup L] where
  /-- The underlying subset of `L`. -/
  carrier : Set L
  /-- The subset is downward closed (`b ≤ a` and `a ∈ carrier` imply `b ∈ carrier`). -/
  lower' : IsLowerSet carrier
  /-- The subset is closed under binary joins `⊔`. -/
  sup_mem' : ∀ ⦃a b : L⦄, a ∈ carrier → b ∈ carrier → a ⊔ b ∈ carrier

attribute [nolint defsWithUnderscore] SemilatticeIdeal.carrier

namespace SemilatticeIdeal

section Basic

variable {L : Type*} [SemilatticeSup L]

/-- Membership in a `SemilatticeIdeal` is membership in its underlying subset of `L`. -/
@[nolint defsWithUnderscore]
instance instSetLike : SetLike (SemilatticeIdeal L) L where
  coe F := F.carrier
  coe_injective F G h := by cases F; cases G; congr

/-- Two semilattice ideals are equal if and only if they have the same elements. -/
@[ext]
theorem ext {F G : SemilatticeIdeal L} (h : ∀ a, a ∈ F ↔ a ∈ G) : F = G := SetLike.ext h

/-- Coercion from `SemilatticeIdeal L` to `Set L` agrees with `carrier`. -/
@[simp, grind =]
theorem carrier_eq_coe (F : SemilatticeIdeal L) : F.carrier = F := rfl

/-- Membership in an explicitly constructed `SemilatticeIdeal`. -/
@[simp, grind =]
theorem mem_mk {s : Set L} (hlow : IsLowerSet s)
    (hsup : ∀ ⦃a b : L⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) {x : L} :
    x ∈ (⟨s, hlow, hsup⟩ : SemilatticeIdeal L) ↔ x ∈ s := Iff.rfl

/-- Coercion to `Set L` of an explicitly constructed `SemilatticeIdeal`. -/
@[simp, grind =]
theorem coe_mk {s : Set L} (hlow : IsLowerSet s)
    (hsup : ∀ ⦃a b : L⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) :
    ((⟨s, hlow, hsup⟩ : SemilatticeIdeal L) : Set L) = s := rfl

/-- The underlying set of a `SemilatticeIdeal` is downward closed. -/
protected theorem lower (F : SemilatticeIdeal L) : IsLowerSet (F : Set L) := F.lower'

/-- Downward closure of a `SemilatticeIdeal`: if `a ≤ b` and `b ∈ F`, then `a ∈ F`. -/
theorem mem_of_le {F : SemilatticeIdeal L} {a b : L} (hab : a ≤ b) (hb : b ∈ F) : a ∈ F :=
  F.lower' hab hb

/-- Closure of a `SemilatticeIdeal` under binary joins `⊔`. -/
theorem sup_mem {F : SemilatticeIdeal L} {a b : L} (ha : a ∈ F) (hb : b ∈ F) : a ⊔ b ∈ F :=
  F.sup_mem' ha hb

/-- A binary join `a ⊔ b` belongs to a `SemilatticeIdeal` iff both `a` and `b` belong to it. -/
@[simp, grind =]
theorem sup_mem_iff {F : SemilatticeIdeal L} {a b : L} :
    a ⊔ b ∈ F ↔ a ∈ F ∧ b ∈ F :=
  ⟨fun h ↦ ⟨F.lower le_sup_left h, F.lower le_sup_right h⟩, fun h ↦ F.sup_mem h.1 h.2⟩

/-- A nonempty finite join belongs to a `SemilatticeIdeal` iff every summand belongs to it. -/
@[simp, grind =]
theorem finsetSup'_mem_iff {F : SemilatticeIdeal L} {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → L} : s.sup' hs f ∈ F ↔ ∀ i ∈ s, f i ∈ F :=
  ⟨fun h _ hi ↦ F.lower (Finset.le_sup' f hi) h,
    fun h ↦ Finset.sup'_induction (p := (· ∈ F)) hs f (fun _ ha _ hb ↦ F.sup_mem ha hb) h⟩

/-- Every `SemilatticeIdeal` is upward directed under `≤`. -/
protected theorem directedOn (F : SemilatticeIdeal L) : DirectedOn (· ≤ ·) (F : Set L) :=
  fun a ha b hb ↦ ⟨a ⊔ b, F.sup_mem ha hb, le_sup_left, le_sup_right⟩

/-- Viewed as a subtype of `L`, any `SemilatticeIdeal` is upward directed. -/
instance instIsDirectedOrderElem (F : SemilatticeIdeal L) : IsDirectedOrder F where
  directed a b := ⟨⟨a.1 ⊔ b.1, F.sup_mem a.2 b.2⟩, le_sup_left, le_sup_right⟩

/-- Partial order on `SemilatticeIdeal L` given by set inclusion `F ≤ G ↔ (F : Set L) ⊆ G`. -/
@[nolint defsWithUnderscore]
instance instPartialOrder : PartialOrder (SemilatticeIdeal L) :=
  .ofSetLike (SemilatticeIdeal L)

/-- Inclusion characterization of `≤` on `SemilatticeIdeal L`. -/
theorem le_iff_subset {F G : SemilatticeIdeal L} : F ≤ G ↔ (F : Set L) ⊆ G := Iff.rfl

/-- Strict inclusion characterization of `<` on `SemilatticeIdeal L`. -/
theorem lt_iff_ssubset {F G : SemilatticeIdeal L} : F < G ↔ (F : Set L) ⊂ G := Iff.rfl

/-- Meet-semilattice structure on `SemilatticeIdeal L` given by binary set intersection. -/
@[nolint defsWithUnderscore]
instance instSemilatticeInf : SemilatticeInf (SemilatticeIdeal L) where
  toPartialOrder := instPartialOrder
  inf F G :=
    { carrier := (F : Set L) ∩ G
      lower' := F.lower.inter G.lower
      sup_mem' := fun _ _ ha hb ↦ ⟨F.sup_mem ha.1 hb.1, G.sup_mem ha.2 hb.2⟩ }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

/-- The underlying set of `F ⊓ G` is the intersection `(F : Set L) ∩ G`. -/
@[simp, grind =]
theorem coe_inf (F G : SemilatticeIdeal L) :
    ((F ⊓ G : SemilatticeIdeal L) : Set L) = (F : Set L) ∩ G := rfl

/-- An element belongs to `F ⊓ G` iff it belongs to both `F` and `G`. -/
@[simp, grind =]
theorem mem_inf {F G : SemilatticeIdeal L} {a : L} : a ∈ F ⊓ G ↔ a ∈ F ∧ a ∈ G := Iff.rfl

/-- The empty set is the least element of `SemilatticeIdeal L`. -/
@[nolint defsWithUnderscore]
instance instOrderBot : OrderBot (SemilatticeIdeal L) where
  bot :=
    { carrier := ∅
      lower' := isLowerSet_empty
      sup_mem' := fun _ _ ha _ ↦ False.elim ha }
  bot_le _ := Set.empty_subset _

/-- The underlying set of `⊥ : SemilatticeIdeal L` is `∅`. -/
@[simp, grind =]
theorem coe_bot : ((⊥ : SemilatticeIdeal L) : Set L) = ∅ := rfl

/-- No element of `L` belongs to the empty ideal `⊥`. -/
@[simp]
theorem notMem_bot (a : L) : a ∉ (⊥ : SemilatticeIdeal L) := Set.notMem_empty a

/-- A semilattice ideal equals `⊥` iff it contains no elements. -/
theorem eq_bot_iff_forall_notMem {F : SemilatticeIdeal L} : F = ⊥ ↔ ∀ a, a ∉ F :=
  ⟨fun h a ↦ h ▸ notMem_bot a, fun h ↦ ext fun a ↦ ⟨fun ha ↦ (h a ha).elim, False.elim⟩⟩

/-- A semilattice ideal has nonempty underlying set iff it is distinct from `⊥`. -/
theorem nonempty_iff_ne_bot {F : SemilatticeIdeal L} : (F : Set L).Nonempty ↔ F ≠ ⊥ :=
  ⟨fun ⟨a, ha⟩ h ↦ notMem_bot a (h ▸ ha),
    fun h ↦ Set.nonempty_iff_ne_empty.mpr fun he ↦ h (SetLike.coe_injective he)⟩

/-- The whole semilattice `Set.univ` is the greatest element of `SemilatticeIdeal L`. -/
@[nolint defsWithUnderscore]
instance instOrderTop : OrderTop (SemilatticeIdeal L) where
  top :=
    { carrier := Set.univ
      lower' := isLowerSet_univ
      sup_mem' := fun _ _ _ _ ↦ Set.mem_univ _ }
  le_top _ := Set.subset_univ _

/-- The underlying set of `⊤ : SemilatticeIdeal L` is `Set.univ`. -/
@[simp, grind =]
theorem coe_top : ((⊤ : SemilatticeIdeal L) : Set L) = Set.univ := rfl

/-- Every element of `L` belongs to the top ideal `⊤`. -/
@[simp]
theorem mem_top (a : L) : a ∈ (⊤ : SemilatticeIdeal L) := trivial

/-- `SemilatticeIdeal L` is inhabited by the empty ideal `⊥`. -/
@[nolint defsWithUnderscore]
instance instInhabited : Inhabited (SemilatticeIdeal L) := ⟨⊥⟩

/-- The union of a directed family of semilattice ideals is a semilattice ideal. -/
@[expose, nolint defsWithUnderscore]
def iUnionOfDirected {ι : Type*} (f : ι → SemilatticeIdeal L) (hf : Directed (· ≤ ·) f) :
    SemilatticeIdeal L where
  carrier := ⋃ i, (f i : Set L)
  lower' := isLowerSet_iUnion fun i ↦ (f i).lower
  sup_mem' a b ha hb := by
    rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
    rcases hf i j with ⟨k, hik, hjk⟩
    exact Set.mem_iUnion.mpr ⟨k, (f k).sup_mem (hik hi) (hjk hj)⟩

/-- Definitional unfolding of `iUnionOfDirected`. -/
theorem iUnionOfDirected_def {ι : Type*} (f : ι → SemilatticeIdeal L) (hf : Directed (· ≤ ·) f) :
    (iUnionOfDirected f hf : Set L) = ⋃ i, (f i : Set L) :=
  rfl

/-- Coercion to `Set L` of `iUnionOfDirected`. -/
@[simp, grind =]
theorem coe_iUnionOfDirected {ι : Type*} (f : ι → SemilatticeIdeal L) (hf : Directed (· ≤ ·) f) :
    (iUnionOfDirected f hf : Set L) = ⋃ i, (f i : Set L) :=
  rfl

/-- Membership in `iUnionOfDirected`. -/
@[simp, grind =]
theorem mem_iUnionOfDirected {ι : Type*} {f : ι → SemilatticeIdeal L} (hf : Directed (· ≤ ·) f)
    {a : L} : a ∈ iUnionOfDirected f hf ↔ ∃ i, a ∈ f i :=
  Set.mem_iUnion

/-- The principal semilattice ideal `F_a = {b ∈ L | b ≤ a}` generated by `a : L`. -/
@[expose, nolint defsWithUnderscore]
def principal (a : L) : SemilatticeIdeal L where
  carrier := Set.Iic a
  lower' := IsLowerSet.Iic a
  sup_mem' _ _ hb hc := sup_le hb hc

/-- Definitional unfolding of `principal`. -/
theorem principal_def (a : L) :
    principal a = ⟨Set.Iic a, IsLowerSet.Iic a, fun _ _ hb hc ↦ sup_le hb hc⟩ :=
  rfl

/-- The underlying set of `principal a` is `Set.Iic a`. -/
@[simp, grind =]
theorem coe_principal (a : L) : (principal a : Set L) = Set.Iic a := rfl

/-- An element `b` belongs to `principal a` iff `b ≤ a`. -/
@[simp, grind =]
theorem mem_principal {a b : L} : b ∈ principal a ↔ b ≤ a := Iff.rfl

/-- Every element belongs to the principal ideal it generates. -/
theorem mem_principal_self (a : L) : a ∈ principal a := le_rfl

/-- A principal ideal `principal a` is contained in `F` iff `a ∈ F`. -/
@[simp, grind =]
theorem principal_le_iff {a : L} {F : SemilatticeIdeal L} : principal a ≤ F ↔ a ∈ F :=
  ⟨fun h ↦ h le_rfl, fun ha _ hb ↦ F.lower hb ha⟩

/-- Inclusion between principal ideals reflects and preserves the order on `L`. -/
theorem principal_le_principal_iff {a b : L} : principal a ≤ principal b ↔ a ≤ b := by
  rw [principal_le_iff, mem_principal]

/-- The map `principal : L → SemilatticeIdeal L` is injective. -/
theorem principal_injective : Function.Injective (principal (L := L)) :=
  fun _ _ h ↦ le_antisymm (principal_le_principal_iff.mp h.le) (principal_le_principal_iff.mp h.ge)

/-- Two principal ideals are equal iff their generators are equal. -/
@[simp, grind =]
theorem principal_inj {a b : L} : principal a = principal b ↔ a = b := principal_injective.eq_iff

/-- Every principal ideal is nonempty and therefore distinct from `⊥`. -/
@[simp]
theorem principal_ne_bot (a : L) : principal a ≠ ⊥ :=
  fun h ↦ notMem_bot a (h ▸ mem_principal_self a)

/-- Canonical order embedding of `L` into `SemilatticeIdeal L` via principal ideals. -/
@[expose, nolint defsWithUnderscore]
def principalOrderEmbedding : L ↪o SemilatticeIdeal L :=
  OrderEmbedding.ofMapLEIff principal fun _ _ ↦ principal_le_principal_iff

/-- Definitional unfolding of `principalOrderEmbedding`. -/
theorem principalOrderEmbedding_def :
    (principalOrderEmbedding (L := L)) =
      OrderEmbedding.ofMapLEIff principal fun _ _ ↦ principal_le_principal_iff := rfl

/-- Evaluation of `principalOrderEmbedding` at `a : L`. -/
@[simp, grind =]
theorem principalOrderEmbedding_apply (a : L) : principalOrderEmbedding a = principal a := rfl

/-- A semilattice ideal `F` is principal if `F = principal a` for some `a : L`. -/
@[expose, nolint defsWithUnderscore]
def IsPrincipal (F : SemilatticeIdeal L) : Prop := ∃ a : L, F = principal a

/-- Unfolding characterization of `IsPrincipal`. -/
theorem isPrincipal_def (F : SemilatticeIdeal L) : F.IsPrincipal ↔ ∃ a : L, F = principal a :=
  (Iff.rfl : F.IsPrincipal ↔ ∃ a : L, F = principal a)

/-- Every ideal of the form `principal a` is principal. -/
@[simp]
theorem isPrincipal_principal (a : L) : (principal a).IsPrincipal := ⟨a, rfl⟩

/-- The empty ideal `⊥` is never principal. -/
@[simp]
theorem not_isPrincipal_bot : ¬ (⊥ : SemilatticeIdeal L).IsPrincipal :=
  fun ⟨a, ha⟩ ↦ principal_ne_bot a ha.symm

/-- Every principal ideal is nonempty. -/
theorem IsPrincipal.nonempty {F : SemilatticeIdeal L} (hF : F.IsPrincipal) :
    (F : Set L).Nonempty := by
  rcases hF with ⟨a, rfl⟩
  exact ⟨a, mem_principal_self a⟩

end Basic

end SemilatticeIdeal

/-- The subtype `I(L) \ {∅}` of nonempty ideals of a join-semilattice `L`. -/
@[nolint defsWithUnderscore]
abbrev NonemptySemilatticeIdeal (L : Type*) [SemilatticeSup L] : Type _ :=
  {F : SemilatticeIdeal L // (F : Set L).Nonempty}

namespace SemilatticeIdeal

section NonemptyIso

variable {L : Type*} [SemilatticeSup L]

/-- Canonical order isomorphism between nonempty semilattice ideals `NonemptySemilatticeIdeal L`
and Mathlib's `Order.Ideal L`. -/
@[expose, nolint defsWithUnderscore]
def nonemptyOrderIsoIdeal : NonemptySemilatticeIdeal L ≃o Order.Ideal L where
  toFun F :=
    { toLowerSet := ⟨F.1, F.1.lower⟩
      nonempty' := F.2
      directed' := F.1.directedOn }
  invFun I :=
    ⟨{ carrier := I
       lower' := I.lower
       sup_mem' := fun _ _ ha hb ↦ Order.Ideal.sup_mem ha hb }, I.nonempty⟩
  left_inv _ := Subtype.ext <| ext fun _ ↦ Iff.rfl
  right_inv _ := Order.Ideal.ext rfl
  map_rel_iff' := Iff.rfl

/-- Definitional characterization of `nonemptyOrderIsoIdeal` on underlying sets. -/
theorem nonemptyOrderIsoIdeal_def (F : NonemptySemilatticeIdeal L) :
    ((nonemptyOrderIsoIdeal F : Order.Ideal L) : Set L) = (F.1 : Set L) :=
  rfl

/-- Coercion to `Set L` of `nonemptyOrderIsoIdeal F`. -/
@[simp, grind =]
theorem coe_nonemptyOrderIsoIdeal_apply (F : NonemptySemilatticeIdeal L) :
    ((nonemptyOrderIsoIdeal F : Order.Ideal L) : Set L) = (F.1 : Set L) :=
  rfl

/-- Membership in `nonemptyOrderIsoIdeal F`. -/
@[simp, grind =]
theorem mem_nonemptyOrderIsoIdeal_apply {F : NonemptySemilatticeIdeal L} {a : L} :
    a ∈ nonemptyOrderIsoIdeal F ↔ a ∈ F.1 :=
  Iff.rfl

/-- Coercion to `Set L` of `nonemptyOrderIsoIdeal.symm I`. -/
@[simp, grind =]
theorem coe_nonemptyOrderIsoIdeal_symm_apply (I : Order.Ideal L) :
    (((nonemptyOrderIsoIdeal.symm I).1 : SemilatticeIdeal L) : Set L) = (I : Set L) :=
  rfl

/-- Membership in `(nonemptyOrderIsoIdeal.symm I).1`. -/
@[simp, grind =]
theorem mem_nonemptyOrderIsoIdeal_symm_apply {I : Order.Ideal L} {a : L} :
    a ∈ (nonemptyOrderIsoIdeal.symm I).1 ↔ a ∈ I :=
  Iff.rfl

end NonemptyIso

section Topology

variable {L : Type*} [SemilatticeSup L]

/-- Characteristic function `L → Bool` of a semilattice ideal `F ∈ I(L)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def charFun (F : SemilatticeIdeal L) : L → Bool :=
  fun a ↦ by classical exact decide (a ∈ F)

/-- Definitional unfolding of `charFun`. -/
theorem charFun_def (F : SemilatticeIdeal L) (a : L) :
    F.charFun a = (by classical exact decide (a ∈ F)) :=
  rfl

/-- `F.charFun a` evaluates to `true` iff `a ∈ F`. -/
@[simp, grind =]
theorem charFun_apply_eq_true {F : SemilatticeIdeal L} {a : L} :
    F.charFun a = true ↔ a ∈ F := by
  classical
  simp [charFun]

/-- `F.charFun a` evaluates to `false` iff `a ∉ F`. -/
@[simp, grind =]
theorem charFun_apply_eq_false {F : SemilatticeIdeal L} {a : L} :
    F.charFun a = false ↔ a ∉ F := by
  classical
  simp [charFun]

/-- The characteristic-function map `charFun : SemilatticeIdeal L → (L → Bool)` is injective. -/
theorem charFun_injective : Function.Injective (charFun (L := L)) := by
  intro F G h
  ext a
  rw [← charFun_apply_eq_true, ← charFun_apply_eq_true, h]

/-- Two semilattice ideals have equal characteristic functions iff they are equal. -/
@[simp, grind =]
theorem charFun_inj {F G : SemilatticeIdeal L} : F.charFun = G.charFun ↔ F = G :=
  charFun_injective.eq_iff

/-- Characteristic function of the empty ideal `⊥`. -/
@[simp, grind =]
theorem charFun_bot (a : L) : (⊥ : SemilatticeIdeal L).charFun a = false :=
  charFun_apply_eq_false.mpr (notMem_bot a)

/-- Characteristic function of the universal ideal `⊤`. -/
@[simp, grind =]
theorem charFun_top (a : L) : (⊤ : SemilatticeIdeal L).charFun a = true :=
  charFun_apply_eq_true.mpr (mem_top a)

/-- Characteristic function of an intersection `F ⊓ G` is pointwise Boolean conjunction. -/
@[simp, grind =]
theorem charFun_inf (F G : SemilatticeIdeal L) (a : L) :
    (F ⊓ G).charFun a = (F.charFun a && G.charFun a) := by
  cases hF : F.charFun a <;> cases hG : G.charFun a <;>
    simp_all [charFun_apply_eq_true, charFun_apply_eq_false]

/-- Characterization of Boolean functions `L → Bool` belonging to `Set.range charFun`. -/
theorem mem_range_charFun_iff {g : L → Bool} :
    g ∈ Set.range (charFun (L := L)) ↔
      (∀ ⦃a b : L⦄, b ≤ a → g a = true → g b = true) ∧
        ∀ ⦃a b : L⦄, g a = true → g b = true → g (a ⊔ b) = true := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨fun a b hba ha ↦ ?_, fun a b ha hb ↦ ?_⟩
    · exact charFun_apply_eq_true.mpr (F.lower hba (charFun_apply_eq_true.mp ha))
    · exact charFun_apply_eq_true.mpr
        (F.sup_mem (charFun_apply_eq_true.mp ha) (charFun_apply_eq_true.mp hb))
  · rintro ⟨hlow, hsup⟩
    have hlow' : IsLowerSet {a : L | g a = true} := fun _ _ hba ha ↦ hlow hba ha
    refine ⟨⟨{a : L | g a = true}, hlow', fun _ _ ha hb ↦ hsup ha hb⟩, ?_⟩
    ext a
    cases hg : g a
    · exact charFun_apply_eq_false.mpr fun ha : g a = true ↦ by simp [hg] at ha
    · exact charFun_apply_eq_true.mpr hg

/-- Subspace topology on `SemilatticeIdeal L` induced from the product topology on `L → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable instance instTopologicalSpace : TopologicalSpace (SemilatticeIdeal L) :=
  TopologicalSpace.induced charFun inferInstance

/-- `charFun` induces the topology on `SemilatticeIdeal L`. -/
theorem isInducing_charFun : IsInducing (charFun (L := L)) := ⟨rfl⟩

/-- `charFun` is a topological embedding of `SemilatticeIdeal L` into `L → Bool`. -/
theorem isEmbedding_charFun : IsEmbedding (charFun (L := L)) :=
  ⟨isInducing_charFun, charFun_injective⟩

/-- `charFun : SemilatticeIdeal L → (L → Bool)` is continuous. -/
theorem continuous_charFun : Continuous (charFun (L := L)) := isInducing_charFun.continuous

/-- Evaluation of `charFun` at any element `a : L` is continuous on `SemilatticeIdeal L`. -/
theorem continuous_charFun_apply (a : L) :
    Continuous (fun F : SemilatticeIdeal L ↦ F.charFun a) :=
  (continuous_apply a).comp continuous_charFun

/-- The cylinder `{F | a ∈ F}` is open in `SemilatticeIdeal L`. -/
theorem isOpen_mem (a : L) : IsOpen {F : SemilatticeIdeal L | a ∈ F} := by
  have heq : {F : SemilatticeIdeal L | a ∈ F} = (fun F ↦ F.charFun a) ⁻¹' {true} := by ext F; simp
  rw [heq]
  exact (isOpen_discrete {true}).preimage (continuous_charFun_apply a)

/-- The cylinder `{F | a ∈ F}` is closed in `SemilatticeIdeal L`. -/
theorem isClosed_mem (a : L) : IsClosed {F : SemilatticeIdeal L | a ∈ F} := by
  have heq : {F : SemilatticeIdeal L | a ∈ F} = (fun F ↦ F.charFun a) ⁻¹' {true} := by ext F; simp
  rw [heq]
  exact (isClosed_discrete {true}).preimage (continuous_charFun_apply a)

/-- The cylinder `{F | a ∉ F}` is open in `SemilatticeIdeal L`. -/
theorem isOpen_notMem (a : L) : IsOpen {F : SemilatticeIdeal L | a ∉ F} := by
  have heq : {F : SemilatticeIdeal L | a ∉ F} = (fun F ↦ F.charFun a) ⁻¹' {false} := by ext F; simp
  rw [heq]
  exact (isOpen_discrete {false}).preimage (continuous_charFun_apply a)

/-- The cylinder `{F | a ∉ F}` is closed in `SemilatticeIdeal L`. -/
theorem isClosed_notMem (a : L) : IsClosed {F : SemilatticeIdeal L | a ∉ F} := by
  have heq : {F : SemilatticeIdeal L | a ∉ F} = (fun F ↦ F.charFun a) ⁻¹' {false} := by ext F; simp
  rw [heq]
  exact (isClosed_discrete {false}).preimage (continuous_charFun_apply a)

/-- The image of `SemilatticeIdeal L` inside `L → Bool` is closed in the product topology. -/
theorem isClosed_range_charFun : IsClosed (Set.range (charFun (L := L))) := by
  have hrange :
      Set.range (charFun (L := L)) =
        (⋂ (a : L) (b : L), {g : L → Bool | b ≤ a → g a = true → g b = true}) ∩
          ⋂ (a : L) (b : L), {g : L → Bool | g a = true → g b = true → g (a ⊔ b) = true} := by
    ext g
    rw [mem_range_charFun_iff]
    simp
  rw [hrange]
  refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_)
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_)
  · by_cases hba : b ≤ a
    · have hset :
          {g : L → Bool | b ≤ a → g a = true → g b = true} =
            {g : L → Bool | g a = false} ∪ {g : L → Bool | g b = true} := by
        ext g
        cases hg : g a <;> simp [hba, hg]
      rw [hset]
      exact (isClosed_eq (continuous_apply a) continuous_const).union
        (isClosed_eq (continuous_apply b) continuous_const)
    · have hset : {g : L → Bool | b ≤ a → g a = true → g b = true} = Set.univ := by
        ext g
        simp [hba]
      rw [hset]
      exact isClosed_univ
  · have hset :
        {g : L → Bool | g a = true → g b = true → g (a ⊔ b) = true} =
          ({g : L → Bool | g a = false} ∪ {g : L → Bool | g b = false}) ∪
            {g : L → Bool | g (a ⊔ b) = true} := by
      ext g
      cases hga : g a <;> cases hgb : g b <;> simp [hga, hgb]
    rw [hset]
    exact ((isClosed_eq (continuous_apply a) continuous_const).union
      (isClosed_eq (continuous_apply b) continuous_const)).union
      (isClosed_eq (continuous_apply (a ⊔ b)) continuous_const)

/-- `charFun` is a closed embedding of `SemilatticeIdeal L` into `L → Bool`. -/
theorem isClosedEmbedding_charFun : IsClosedEmbedding (charFun (L := L)) :=
  ⟨isEmbedding_charFun, isClosed_range_charFun⟩

/-- `SemilatticeIdeal L` is compact under the subspace topology from `L → Bool`. -/
instance instCompactSpace : CompactSpace (SemilatticeIdeal L) :=
  isClosedEmbedding_charFun.compactSpace

/-- `SemilatticeIdeal L` is Hausdorff under the subspace topology from `L → Bool`. -/
instance instT2Space : T2Space (SemilatticeIdeal L) :=
  isEmbedding_charFun.t2Space

/-- Binary intersection `⊓` on `SemilatticeIdeal L` is continuous. -/
theorem continuous_inf :
    Continuous (fun p : SemilatticeIdeal L × SemilatticeIdeal L ↦ p.1 ⊓ p.2) := by
  rw [isInducing_charFun.continuous_iff, continuous_pi_iff]
  intro a
  change Continuous (fun p : SemilatticeIdeal L × SemilatticeIdeal L ↦ (p.1 ⊓ p.2).charFun a)
  simp_rw [charFun_inf]
  have hand : Continuous (fun q : Bool × Bool ↦ q.1 && q.2) := continuous_of_discreteTopology
  exact hand.comp
    (((continuous_charFun_apply a).comp continuous_fst).prodMk
      ((continuous_charFun_apply a).comp continuous_snd))

/-- Every nonempty semilattice ideal lies in the topological closure of the principal ideals. -/
theorem subset_closure_range_principal :
    {F : SemilatticeIdeal L | (F : Set L).Nonempty} ⊆
      closure (Set.range (principal (L := L))) := by
  classical
  rintro F ⟨a₀, ha₀⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [isInducing_charFun.nhds_eq_comap, Filter.mem_comap] at hU
  rcases hU with ⟨V, hV, hVU⟩
  rw [nhds_pi, Filter.mem_pi'] at hV
  rcases hV with ⟨I, t, ht, hIt⟩
  let S : Finset L := insert a₀ (I.filter fun a ↦ a ∈ F)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  let γ : L := S.sup' hS id
  have hγF : γ ∈ F := by
    rw [finsetSup'_mem_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha₀
    · exact (Finset.mem_filter.mp hx').2
  refine ⟨principal γ, ⟨hVU (hIt fun a haI ↦ ?_), γ, rfl⟩⟩
  have hchar : (principal γ).charFun a = F.charFun a := by
    by_cases haF : a ∈ F
    · have haS : a ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haI, haF⟩)
      have haγ : a ∈ principal γ := Finset.le_sup' (f := id) haS
      rw [charFun_apply_eq_true.mpr haγ, charFun_apply_eq_true.mpr haF]
    · have haγ : a ∉ principal γ := fun hle ↦ haF (F.lower hle hγF)
      rw [charFun_apply_eq_false.mpr haγ, charFun_apply_eq_false.mpr haF]
  rw [hchar]
  exact mem_of_mem_nhds (ht a)

/-- The principal ideal generated by `a : L`, viewed in `NonemptySemilatticeIdeal L`. -/
@[expose, nolint defsWithUnderscore]
def principalNonempty (a : L) : NonemptySemilatticeIdeal L :=
  ⟨principal a, ⟨a, le_rfl⟩⟩

/-- Definitional unfolding of `principalNonempty`. -/
theorem principalNonempty_def (a : L) : principalNonempty a = ⟨principal a, ⟨a, le_rfl⟩⟩ := rfl

/-- Underlying `SemilatticeIdeal L` of `principalNonempty a`. -/
@[simp, grind =]
theorem val_principalNonempty (a : L) : (principalNonempty a).1 = principal a := rfl

/-- `nonemptyOrderIsoIdeal` sends `principalNonempty a` to `Order.Ideal.principal a`. -/
@[simp]
theorem nonemptyOrderIsoIdeal_principalNonempty (a : L) :
    nonemptyOrderIsoIdeal (principalNonempty a) = Order.Ideal.principal a :=
  Order.Ideal.ext rfl

/-- `principalNonempty : L → NonemptySemilatticeIdeal L` is injective. -/
theorem principalNonempty_injective : Function.Injective (principalNonempty (L := L)) :=
  fun _ _ h ↦ principal_injective (congrArg Subtype.val h)

/-- Principal ideals have dense range in `NonemptySemilatticeIdeal L`. -/
theorem denseRange_principalNonempty : DenseRange (principalNonempty (L := L)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  rcases hU with ⟨V, hV, hVU⟩
  have hx : x.1 ∈ closure (Set.range (principal (L := L))) :=
    subset_closure_range_principal x.2
  rcases mem_closure_iff_nhds.mp hx V hV with ⟨_, ⟨hFV, a, rfl⟩⟩
  exact ⟨principalNonempty a, hVU hFV, a, rfl⟩

/-- `NonemptySemilatticeIdeal L` is Hausdorff under the subspace topology from
`SemilatticeIdeal L`. -/
instance instT2SpaceNonempty : T2Space (NonemptySemilatticeIdeal L) :=
  inferInstance

end Topology

section OrderBot

variable {L : Type*} [SemilatticeSup L] [OrderBot L]

/-- A semilattice ideal of a bounded-below join-semilattice contains `⊥` iff it is nonempty. -/
@[simp, grind =]
theorem bot_mem_iff_nonempty {F : SemilatticeIdeal L} : (⊥ : L) ∈ F ↔ (F : Set L).Nonempty :=
  ⟨fun h ↦ ⟨⊥, h⟩, fun ⟨_, ha⟩ ↦ F.lower bot_le ha⟩

/-- A semilattice ideal omits `⊥` iff it is the empty ideal `⊥`. -/
theorem bot_notMem_iff_eq_bot {F : SemilatticeIdeal L} : (⊥ : L) ∉ F ↔ F = ⊥ := by
  rw [bot_mem_iff_nonempty, nonempty_iff_ne_bot, not_not]

/-- The underlying set of `principal (⊥ : L)` is `{⊥}`. -/
@[grind =]
theorem coe_principal_bot : (principal (⊥ : L) : Set L) = {⊥} := by
  ext
  simp

/-- When `L` has a least element, the empty ideal `⊥` is an isolated point of
`SemilatticeIdeal L`. -/
theorem isOpen_singleton_bot : IsOpen ({⊥} : Set (SemilatticeIdeal L)) := by
  have heq : ({⊥} : Set (SemilatticeIdeal L)) = {F : SemilatticeIdeal L | (⊥ : L) ∉ F} := by
    ext F
    rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, bot_notMem_iff_eq_bot]
  rw [heq]
  exact isOpen_notMem (⊥ : L)

/-- When `L` has a least element, the neighborhood filter of `⊥ : SemilatticeIdeal L` is
`pure ⊥`. -/
theorem nhds_bot_eq_pure : nhds (⊥ : SemilatticeIdeal L) = pure ⊥ :=
  le_antisymm (Filter.le_pure_iff.mpr (isOpen_singleton_bot.mem_nhds rfl)) (pure_le_nhds ⊥)

/-- When `L` has a least element, the set of nonempty ideals is closed in `SemilatticeIdeal L`. -/
theorem isClosed_nonempty : IsClosed {F : SemilatticeIdeal L | (F : Set L).Nonempty} := by
  have heq :
      {F : SemilatticeIdeal L | (F : Set L).Nonempty} =
        {F : SemilatticeIdeal L | (⊥ : L) ∈ F} := by
    ext F
    simp
  rw [heq]
  exact isClosed_mem (⊥ : L)

/-- When `L` has a least element, the closure of the principal ideals in `SemilatticeIdeal L` is
precisely the set of nonempty ideals. -/
theorem closure_range_principal_eq_nonempty :
    closure (Set.range (principal (L := L))) = {F : SemilatticeIdeal L | (F : Set L).Nonempty} := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_nonempty) subset_closure_range_principal
  rintro _ ⟨a, rfl⟩
  exact ⟨a, mem_principal_self a⟩

/-- When `L` has a least element, `NonemptySemilatticeIdeal L` is compact. -/
instance instCompactSpaceNonempty : CompactSpace (NonemptySemilatticeIdeal L) :=
  isCompact_iff_compactSpace.mp isClosed_nonempty.isCompact

/-- When `L` is a join-semilattice with a least element, `NonemptySemilatticeIdeal L` forms a
compact Hausdorff compactification of `L` via `principalNonempty`. -/
theorem compactification_nonemptySemilatticeIdeal :
    CompactSpace (NonemptySemilatticeIdeal L) ∧
      T2Space (NonemptySemilatticeIdeal L) ∧
      Function.Injective (principalNonempty (L := L)) ∧
      DenseRange (principalNonempty (L := L)) :=
  ⟨inferInstance, inferInstance, principalNonempty_injective, denseRange_principalNonempty⟩

/-- In a join-semilattice with a least element, `principal ⊥` is the unique singleton ideal. -/
theorem isSingleton_iff_eq_principal_bot {F : SemilatticeIdeal L} :
    (∃ a : L, (F : Set L) = {a}) ↔ F = principal ⊥ := by
  constructor
  · rintro ⟨a, ha⟩
    have haF : a ∈ F := by
      change a ∈ (F : Set L)
      rw [ha]
      exact Set.mem_singleton a
    have hbotF : (⊥ : L) ∈ (F : Set L) := F.lower bot_le haF
    rw [ha, Set.mem_singleton_iff] at hbotF
    subst hbotF
    exact SetLike.coe_injective (ha.trans coe_principal_bot.symm)
  · rintro rfl
    exact ⟨⊥, coe_principal_bot⟩

end OrderBot

section Lattice

/-- When `L` is a lattice with a least element, `NonemptySemilatticeIdeal L` forms a compact
Hausdorff compactification of `L` via `principalNonempty`. -/
theorem compactification_nonemptySemilatticeIdeal_of_lattice (L : Type*) [Lattice L] [OrderBot L] :
    CompactSpace (NonemptySemilatticeIdeal L) ∧
      T2Space (NonemptySemilatticeIdeal L) ∧
      Function.Injective (principalNonempty (L := L)) ∧
      DenseRange (principalNonempty (L := L)) :=
  compactification_nonemptySemilatticeIdeal

end Lattice

section Witnesses

/-- Whenever `a < b` in a join-semilattice `L`, `principal b` is not contained in `principal a`
(refuting the reversed-inclusion typo `a ≤ b → F_b ⊆ F_a`). -/
theorem not_principal_subset_of_lt {L : Type*} [SemilatticeSup L] {a b : L} (h : a < b) :
    ¬ ((principal b : Set L) ⊆ principal a) :=
  fun hsub ↦ not_le_of_gt h (hsub (mem_principal_self b))

/-- Concrete two-element witness `0 < 1` in `Fin 2` showing `(principal 1 : Set (Fin 2))` is not a
subset of `principal 0`. -/
theorem not_principal_subset_fin_two :
    ¬ ((principal (1 : Fin 2) : Set (Fin 2)) ⊆ (principal (0 : Fin 2) : Set (Fin 2))) :=
  not_principal_subset_of_lt (by decide : (0 : Fin 2) < 1)

/-- The universal ideal `⊤ : SemilatticeIdeal ℕ` is not principal. -/
theorem not_isPrincipal_top_nat : ¬ (⊤ : SemilatticeIdeal ℕ).IsPrincipal := by
  rintro ⟨n, hn⟩
  have hmem : n + 1 ∈ (⊤ : SemilatticeIdeal ℕ) := mem_top (n + 1)
  rw [hn, mem_principal] at hmem
  exact Nat.not_succ_le_self n hmem

/-- The non-principal ideal `⊤ : SemilatticeIdeal ℕ` lies in the closure of the principal ideals of
`ℕ`. -/
theorem top_nat_mem_closure_range_principal :
    (⊤ : SemilatticeIdeal ℕ) ∈ closure (Set.range (principal (L := ℕ))) :=
  subset_closure_range_principal ⟨0, mem_top 0⟩

/-- Whenever `¬ a ≤ b` in a lattice `L`, `a` does not belong to `principal (a ⊓ b)` (showing the
meet `a ⊓ b` cannot serve as an upper bound for `a`). -/
theorem notMem_principal_inf_left {L : Type*} [Lattice L] {a b : L} (h : ¬ a ≤ b) :
    a ∉ principal (a ⊓ b) :=
  fun ha ↦ h (le_trans (mem_principal.mp ha) inf_le_right)

/-- Concrete witness in `Fin 2 × Fin 2` showing `(1, 0) ∉ principal ((1, 0) ⊓ (0, 1))`. -/
theorem notMem_principal_inf_fin_two_prod :
    ((1 : Fin 2), (0 : Fin 2)) ∉
      principal (((1 : Fin 2), (0 : Fin 2)) ⊓ ((0 : Fin 2), (1 : Fin 2))) :=
  notMem_principal_inf_left (fun h ↦ absurd h.1 (by decide))

end Witnesses

end SemilatticeIdeal

end Order

end Papers.arxiv_2606_27816
