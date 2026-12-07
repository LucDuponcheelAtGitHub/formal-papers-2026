module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import PaperLib.ModelTheory.Stability.DefinableClosure
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Chain

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset

/-!
# Tanović's L–U–I Partition, Chain Dichotomy, and Countability in Minimal Orders

This module formalizes Section 2 (lines 166–188) of Grzegorz Jagiella, *On canonicity of almost
linear minimal orders* (`arXiv:2609.36313v2`), presenting Predrag Tanović's foundational structure
theorems from `[Tan05]` for definable strict partial orders `R` on an infinite minimal
first-order structure `(M, L)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `lowerPart`, `upperPart`, `incompPart`: the lower (`L_R(M)`), upper (`U_R(M)`), and
  incomparable (`I_R(M)`) parts of `M` with respect to `R`.
- `lowerPart_union_upperPart_union_incompPart`, `disjoint_lowerPart_upperPart`,
  `disjoint_lowerPart_incompPart`, `disjoint_upperPart_incompPart`: partition and pairwise
  disjointness of `L_R(M)`, `U_R(M)`, and `I_R(M)` via minimality.
- `rel_of_mem_lowerPart_of_mem_upperPart`, `mem_lowerPart_of_rel`, `mem_upperPart_of_rel`,
  `exists_strict_ascending_chain_in_lowerPart`, `exists_strict_descending_chain_in_upperPart`:
  `L_R(M) < U_R(M)`, downward/upward closure, and infinite ascending/descending chains.
- `exists_infinite_chain_iff_forall_fin_chain`,
  `exists_nat_chain_iff_forall_fin_chain`: equivalence between having an infinite `R`-chain and
  having finite `R`-chains of arbitrary length.
- `countable_of_lowerPart_or_upperPart_infinite`, `countable_of_exists_infinite_chain`:
  Tanović's countability theorem (`[Tan05, Proposition 1.1]`): if `(M, R)` has an infinite chain,
  then `M` is countable.
- `incompPart_compl_finite_of_infinite_definable_antichain`,
  `lowerPart_finite_of_upperPart_finite_of_incompPart_infinite`,
  `upperPart_finite_of_lowerPart_finite_of_incompPart_infinite`,
  `incompPart_compl_finite_of_lowerPart_or_upperPart_finite`,
  `infinite_incompPart_upperCone_subset_upperPart`,
  `infinite_incompPart_lowerCone_subset_lowerPart`,
  `incompPart_compl_finite_of_infinite`: Tanović's `I_R(M)` cofinite dichotomy (`[Tan05]`):
  whenever `incompPart R` is infinite, `(incompPart R)ᶜ` is finite.

## Source correspondence

- Section 2 (`minimal2.tex:174-180`): `lowerPart`, `upperPart`, `incompPart`,
  `lowerPart_union_upperPart_union_incompPart`, `disjoint_lowerPart_upperPart`,
  `disjoint_lowerPart_incompPart`, `disjoint_upperPart_incompPart`,
  `rel_of_mem_lowerPart_of_mem_upperPart`, `mem_lowerPart_of_rel`, `mem_upperPart_of_rel`,
  `exists_strict_ascending_chain_in_lowerPart`, `exists_strict_descending_chain_in_upperPart`.
- Section 2 (`minimal2.tex:169`): `exists_infinite_chain_iff_forall_fin_chain`,
  `exists_nat_chain_iff_forall_fin_chain`.
- Section 2 (`minimal2.tex:170`, Tanović `[Tan05, Proposition 1.1]`):
  `countable_of_lowerPart_or_upperPart_infinite`, `countable_of_exists_infinite_chain`.
- Section 2 (`minimal2.tex:180`, `[Tan05]`):
  `incompPart_compl_finite_of_infinite_definable_antichain`,
  `lowerPart_finite_of_upperPart_finite_of_incompPart_infinite`,
  `upperPart_finite_of_lowerPart_finite_of_incompPart_infinite`,
  `incompPart_compl_finite_of_lowerPart_or_upperPart_finite`,
  `infinite_incompPart_upperCone_subset_upperPart`,
  `infinite_incompPart_lowerCone_subset_lowerPart`,
  `incompPart_compl_finite_of_infinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder

/-! ### 1. Lower, Upper, and Incomparable Parts -/

section PartsDefs

universe w

variable {M : Type w}

/-- The lower part `L_R(M)` of `M` with respect to `R`: elements whose upper cone `{x | R a x}`
is cofinite. -/
@[expose]
def lowerPart (R : M → M → Prop) : Set M := {a : M | {x : M | R a x}ᶜ.Finite}

/-- Definitional unfolding of `lowerPart`. -/
theorem lowerPart_def (R : M → M → Prop) : lowerPart R = {a : M | {x : M | R a x}ᶜ.Finite} := rfl

/-- Membership characterization for `lowerPart`. -/
@[simp, grind =]
theorem mem_lowerPart_iff {R : M → M → Prop} {a : M} :
    a ∈ lowerPart R ↔ {x : M | R a x}ᶜ.Finite := Iff.rfl

/-- The upper part `U_R(M)` of `M` with respect to `R`: elements whose lower cone `{x | R x a}`
is cofinite. -/
@[expose]
def upperPart (R : M → M → Prop) : Set M := {a : M | {x : M | R x a}ᶜ.Finite}

/-- Definitional unfolding of `upperPart`. -/
theorem upperPart_def (R : M → M → Prop) : upperPart R = {a : M | {x : M | R x a}ᶜ.Finite} := rfl

/-- Membership characterization for `upperPart`. -/
@[simp, grind =]
theorem mem_upperPart_iff {R : M → M → Prop} {a : M} :
    a ∈ upperPart R ↔ {x : M | R x a}ᶜ.Finite := Iff.rfl

/-- The incomparable part `I_R(M)` of `M` with respect to `R`: elements whose incomparable set
`{x | ¬ (R x a ∨ R a x)}` is cofinite. -/
@[expose]
def incompPart (R : M → M → Prop) : Set M := {a : M | {x : M | ¬ (R x a ∨ R a x)}ᶜ.Finite}

/-- Definitional unfolding of `incompPart`. -/
theorem incompPart_def (R : M → M → Prop) :
    incompPart R = {a : M | {x : M | ¬ (R x a ∨ R a x)}ᶜ.Finite} := rfl

/-- Membership characterization for `incompPart`. -/
@[simp, grind =]
theorem mem_incompPart_iff {R : M → M → Prop} {a : M} :
    a ∈ incompPart R ↔ {x : M | ¬ (R x a ∨ R a x)}ᶜ.Finite := Iff.rfl

end PartsDefs

/-! ### 2. Definability and Order Helpers -/

section Helpers

universe u v w

private lemma incompPart_flip {M : Type w} (R : M → M → Prop) :
    incompPart (_root_.flip R) = incompPart R := by
  ext a
  simp only [mem_incompPart_iff, _root_.flip]
  refine iff_of_eq (congr_arg Set.Finite (congr_arg compl (Set.ext fun x ↦ ?_)))
  simp only [Set.mem_ofPred_eq, not_iff_not]
  exact or_comm

private lemma injective_of_rel_lt {α : Type*} [LinearOrder α] {M : Type w}
    {R : M → M → Prop} [IsStrictOrder M R] {f : α → M}
    (hf : ∀ i j : α, i < j → R (f i) (f j)) : Function.Injective f := fun i j hij ↦ by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (irrefl (f j) (hij ▸ hf i j h)).elim
  · rfl
  · exact (irrefl (f j) (hij ▸ hf j i h)).elim

private lemma definable₁_upperCone {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (a : M) : (Set.univ : Set M).Definable₁ L {x : M | R a x} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hR
  let f : (↥(Set.univ : Set M) ⊕ Fin 2) → (↥(Set.univ : Set M) ⊕ Fin 1) :=
    Sum.elim Sum.inl fun i ↦ if i = 0 then Sum.inl ⟨a, trivial⟩ else Sum.inr 0
  refine ⟨φ.relabel f, Set.ext fun v ↦ ?_⟩
  have heq : Sum.elim (Subtype.val : ↥(Set.univ : Set M) → M) v ∘ f =
      Sum.elim (Subtype.val : ↥(Set.univ : Set M) → M) ![a, v 0] := by
    ext (p | i)
    · rfl
    · match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hmem := congr_arg (![a, v 0] ∈ ·) hφ
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hmem
  simp only [Set.mem_ofPred_eq, Language.Formula.realize_relabel, heq]
  exact hmem.to_iff

private lemma definable₂_swap {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2}) :
    (Set.univ : Set M).Definable₂ L {p : M × M | R p.2 p.1} := by
  rw [Set.Definable₂] at hR ⊢
  have heq : {x : Fin 2 → M | (x 0, x 1) ∈ {p : M × M | R p.2 p.1}} =
      (fun g : Fin 2 → M ↦ g ∘ ![1, 0]) ⁻¹'
        {x : Fin 2 → M | (x 0, x 1) ∈ {p : M × M | R p.1 p.2}} := by
    ext x; simp
  rw [heq]
  exact hR.preimage_comp ![1, 0]

private lemma definable₁_lowerCone {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (a : M) : (Set.univ : Set M).Definable₁ L {x : M | R x a} :=
  definable₁_upperCone (R := _root_.flip R) (definable₂_swap hR) a

private lemma definable₁_of_finite {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {S : Set M} (hS : S.Finite) : (Set.univ : Set M).Definable₁ L S := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact Set.definable_empty
  | @insert a t _ _ ih =>
    have hsing : (Set.univ : Set M).Definable₁ L {a} :=
      Set.Definable.singleton_of_mem L (Set.mem_univ a)
    have heq : {v : Fin 1 → M | v 0 ∈ insert a t} =
        {v : Fin 1 → M | v 0 ∈ ({a} : Set M)} ∪ {v : Fin 1 → M | v 0 ∈ t} := by
      ext v; simp
    rw [Set.Definable₁, heq]
    exact hsing.union ih

private lemma infinite_inter_of_compl_finite {M : Type w} [Infinite M] {A B : Set M}
    (hA : Aᶜ.Finite) (hB : Bᶜ.Finite) : (A ∩ B).Infinite := by
  have hc : (A ∩ B)ᶜ.Finite := by
    rw [Set.compl_inter]
    exact hA.union hB
  exact Set.infinite_of_finite_compl hc

private lemma finite_exists_maximal {M : Type w} {R : M → M → Prop} [IsStrictOrder M R]
    {S : Set M} (hS : S.Finite) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, ¬ R m y := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hne).elim
  | @insert a t _ _ ih =>
    rcases Set.eq_empty_or_nonempty t with rfl | htne
    · refine ⟨a, Set.mem_insert a ∅, fun y hy hay ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · exact irrefl y hay
      · exact (Set.notMem_empty y hy').elim
    · obtain ⟨m, hm, hmmax⟩ := ih htne
      by_cases hma : R m a
      · refine ⟨a, Set.mem_insert a t, fun y hy hay ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hy with rfl | hyt
        · exact irrefl y hay
        · exact hmmax y hyt (_root_.trans hma hay)
      · refine ⟨m, Set.mem_insert_of_mem a hm, fun y hy hmy ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hy with rfl | hyt
        · exact hma hmy
        · exact hmmax y hyt hmy

private lemma exists_fin_chain_of_finset {M : Type w} {R : M → M → Prop} [IsStrictOrder M R]
    {C : Set M} (hC : IsChain R C) :
    ∀ n : ℕ, ∀ s : Finset M, (s : Set M) ⊆ C → s.card = n →
      ∃ c : Fin n → M, (∀ i, c i ∈ s) ∧ ∀ i j : Fin n, i < j → R (c i) (c j)
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i _ _ ↦ Fin.elim0 i⟩
  | n + 1, s, hsC, hcard => by
    classical
    have hsne : (s : Set M).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, hcard]
      exact Nat.succ_pos n
    obtain ⟨m, hm, hmmax⟩ := finite_exists_maximal (R := R) s.finite_toSet hsne
    have hms : m ∈ s := Finset.mem_coe.mp hm
    have hcard' : (s.erase m).card = n := by
      rw [Finset.card_erase_of_mem hms, hcard, Nat.add_sub_cancel]
    have hsC' : ((s.erase m : Finset M) : Set M) ⊆ C := fun x hx ↦
      hsC (Finset.erase_subset m s hx)
    obtain ⟨c', hc'mem, hc'chain⟩ := exists_fin_chain_of_finset hC n (s.erase m) hsC' hcard'
    refine ⟨Fin.snoc c' m, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simpa only [Fin.snoc_last] using hms
      · simpa only [Fin.snoc_castSucc] using Finset.erase_subset m s (hc'mem k)
    · refine Fin.lastCases ?_ (fun j' hj' ↦ ?_) j hij
      · intro hik
        have hlt : i.1 < n := by simpa only [Fin.lt_def, Fin.val_last] using hik
        let k : Fin n := ⟨i.1, hlt⟩
        have hik_eq : i = k.castSucc := Fin.ext rfl
        rw [hik_eq, Fin.snoc_castSucc, Fin.snoc_last]
        have hk_erase := hc'mem k
        have hkne : c' k ≠ m := (Finset.mem_erase.mp hk_erase).1
        have hkC : c' k ∈ C := hsC (Finset.erase_subset m s hk_erase)
        rcases hC hkC (hsC hm) hkne with hkm | hmk
        · exact hkm
        · exact (hmmax (c' k) (Finset.erase_subset m s hk_erase) hmk).elim
      · have hilt : i.1 < j'.1 := by simpa only [Fin.lt_def, Fin.val_castSucc] using hj'
        let i' : Fin n := ⟨i.1, hilt.trans j'.isLt⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hc'chain i' j' hilt

end Helpers

/-! ### 3. Partition, Closure, and Chain Constructions -/

section PartitionAndChains

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Under minimality, `lowerPart R` and `upperPart R` are disjoint. -/
theorem disjoint_lowerPart_upperPart (R : M → M → Prop) [IsStrictOrder M R]
    (hmin : L.IsMinimal M) : Disjoint (lowerPart R) (upperPart R) := by
  have : Infinite M := hmin.1
  rw [Set.disjoint_left]
  intro a haL haU
  obtain ⟨x, hax, hxa⟩ := (infinite_inter_of_compl_finite haL haU).nonempty
  exact irrefl a (_root_.trans hax hxa)

/-- `lowerPart R` and `incompPart R` are disjoint when `M` is minimal. -/
theorem disjoint_lowerPart_incompPart (R : M → M → Prop) (hmin : L.IsMinimal M) :
    Disjoint (lowerPart R) (incompPart R) := by
  have : Infinite M := hmin.1
  rw [Set.disjoint_left]
  intro a haL haI
  obtain ⟨x, hax, hxinc⟩ := (infinite_inter_of_compl_finite haL haI).nonempty
  exact hxinc (Or.inr hax)

/-- `upperPart R` and `incompPart R` are disjoint when `M` is minimal. -/
theorem disjoint_upperPart_incompPart (R : M → M → Prop) (hmin : L.IsMinimal M) :
    Disjoint (upperPart R) (incompPart R) := by
  have : Infinite M := hmin.1
  rw [Set.disjoint_left]
  intro a haU haI
  obtain ⟨x, hxa, hxinc⟩ := (infinite_inter_of_compl_finite haU haI).nonempty
  exact hxinc (Or.inl hxa)

/-- For every `a : M` in a minimal structure with definable binary relation `R`, `a` lies in
`lowerPart R`, `upperPart R`, or `incompPart R`. -/
theorem mem_lowerPart_or_upperPart_or_incompPart {R : M → M → Prop} (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2}) (a : M) :
    a ∈ lowerPart R ∨ a ∈ upperPart R ∨ a ∈ incompPart R := by
  rcases hmin.2 {x : M | R a x} (definable₁_upperCone hR a) with hUfin | hUcfin
  · rcases hmin.2 {x : M | R x a} (definable₁_lowerCone hR a) with hLfin | hLcfin
    · right; right
      rw [mem_incompPart_iff]
      have heq : {x : M | ¬ (R x a ∨ R a x)}ᶜ = {x : M | R x a} ∪ {x : M | R a x} := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_union]
      rw [heq]; exact hLfin.union hUfin
    · exact Or.inr (Or.inl hLcfin)
  · exact Or.inl hUcfin

/-- In a minimal structure with definable binary relation `R`, `lowerPart R`, `upperPart R`, and
`incompPart R` cover `Set.univ`. -/
theorem lowerPart_union_upperPart_union_incompPart {R : M → M → Prop} (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2}) :
    lowerPart R ∪ upperPart R ∪ incompPart R = Set.univ := by
  ext a
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mem_lowerPart_or_upperPart_or_incompPart hmin hR a with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private lemma compl_incompPart_eq {R : M → M → Prop} (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2}) :
    (incompPart R)ᶜ = lowerPart R ∪ upperPart R := by
  ext a
  have hcov := mem_lowerPart_or_upperPart_or_incompPart hmin hR a
  have hLI := Set.disjoint_left.mp (disjoint_lowerPart_incompPart R hmin)
  have hUI := Set.disjoint_left.mp (disjoint_upperPart_incompPart R hmin)
  simp only [Set.mem_compl_iff, Set.mem_union]; tauto

/-- Every element of `lowerPart R` has finite lower cone. -/
theorem finite_lowerCone_of_mem_lowerPart {R : M → M → Prop} [IsStrictOrder M R] {a : M}
    (ha : a ∈ lowerPart R) : {x : M | R x a}.Finite :=
  ha.subset fun x (hxa : R x a) (hax : R a x) ↦ irrefl x (_root_.trans (a := x) (b := a) hxa hax)

/-- Every element of `lowerPart R` has finite incomparable set. -/
theorem finite_incomp_of_mem_lowerPart {R : M → M → Prop} {a : M}
    (ha : a ∈ lowerPart R) : {x : M | ¬ (R x a ∨ R a x)}.Finite :=
  ha.subset fun _ hinc hax ↦ hinc (Or.inr hax)

/-- Every element of `upperPart R` has finite upper cone. -/
theorem finite_upperCone_of_mem_upperPart {R : M → M → Prop} [IsStrictOrder M R] {a : M}
    (ha : a ∈ upperPart R) : {x : M | R a x}.Finite :=
  ha.subset fun x (hax : R a x) (hxa : R x a) ↦ irrefl a (_root_.trans (a := a) (b := x) hax hxa)

/-- Every element of `upperPart R` has finite incomparable set. -/
theorem finite_incomp_of_mem_upperPart {R : M → M → Prop} {a : M}
    (ha : a ∈ upperPart R) : {x : M | ¬ (R x a ∨ R a x)}.Finite :=
  ha.subset fun _ hinc hxa ↦ hinc (Or.inl hxa)

/-- Every element of `incompPart R` has finite upper cone. -/
theorem finite_upperCone_of_mem_incompPart {R : M → M → Prop} {a : M}
    (ha : a ∈ incompPart R) : {x : M | R a x}.Finite :=
  ha.subset fun _ hax hinc ↦ hinc (Or.inr hax)

/-- Every element of `incompPart R` has finite lower cone. -/
theorem finite_lowerCone_of_mem_incompPart {R : M → M → Prop} {a : M}
    (ha : a ∈ incompPart R) : {x : M | R x a}.Finite :=
  ha.subset fun _ hxa hinc ↦ hinc (Or.inl hxa)

/-- Every element of `lowerPart R` precedes every element of `upperPart R` under `R`. -/
theorem rel_of_mem_lowerPart_of_mem_upperPart {R : M → M → Prop} [IsStrictOrder M R]
    (hmin : L.IsMinimal M) {a b : M} (ha : a ∈ lowerPart R) (hb : b ∈ upperPart R) : R a b := by
  have : Infinite M := hmin.1
  obtain ⟨x, hax, hxb⟩ := (infinite_inter_of_compl_finite ha hb).nonempty
  exact _root_.trans hax hxb

/-- `lowerPart R` is downward closed under `R`. -/
theorem mem_lowerPart_of_rel {R : M → M → Prop} [IsStrictOrder M R] {a b : M}
    (ha : a ∈ lowerPart R) (hba : R b a) : b ∈ lowerPart R :=
  ha.subset fun _ hnbx hax ↦ hnbx (_root_.trans hba hax)

/-- `upperPart R` is upward closed under `R`. -/
theorem mem_upperPart_of_rel {R : M → M → Prop} [IsStrictOrder M R] {a b : M}
    (ha : a ∈ upperPart R) (hab : R a b) : b ∈ upperPart R :=
  ha.subset fun _ hnxb hxa ↦ hnxb (_root_.trans hxa hab)

/-- If `lowerPart R` is infinite, it contains an infinite strictly ascending `R`-chain. -/
theorem exists_strict_ascending_chain_in_lowerPart {R : M → M → Prop} [IsStrictOrder M R]
    (hL : (lowerPart R).Infinite) :
    ∃ f : ℕ → M, (∀ n, f n ∈ lowerPart R) ∧ (∀ n, R (f n) (f (n + 1))) ∧
      ∀ i j : ℕ, i < j → R (f i) (f j) := by
  classical
  have step : ∀ a ∈ lowerPart R, ∃ b ∈ lowerPart R, R a b := fun a ha ↦ by
    obtain ⟨b, hbL, hab⟩ := (hL.sdiff ha).nonempty
    exact ⟨b, hbL, Classical.not_not.mp hab⟩
  obtain ⟨a₀, ha₀⟩ := hL.nonempty
  let next : {a : M // a ∈ lowerPart R} → {a : M // a ∈ lowerPart R} := fun p ↦
    let h := step p.1 p.2
    ⟨h.choose, h.choose_spec.1⟩
  let g : ℕ → {a : M // a ∈ lowerPart R} := Nat.rec ⟨a₀, ha₀⟩ (fun _ p ↦ next p)
  have hstep : ∀ n, R (g n).1 (g (n + 1)).1 := fun n ↦ (step (g n).1 (g n).2).choose_spec.2
  have hlt : ∀ i j : ℕ, i < j → R (g i).1 (g j).1 := fun i j hij ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction k with
    | zero => simpa using hstep i
    | succ k ih =>
      have hk : i < i + k + 1 := Nat.lt_add_of_pos_right (Nat.succ_pos k)
      simpa only [Nat.add_assoc] using _root_.trans (ih hk) (hstep (i + k + 1))
  exact ⟨fun n ↦ (g n).1, fun n ↦ (g n).2, hstep, hlt⟩

/-- If `upperPart R` is infinite, it contains an infinite strictly descending `R`-chain. -/
theorem exists_strict_descending_chain_in_upperPart {R : M → M → Prop} [IsStrictOrder M R]
    (hU : (upperPart R).Infinite) :
    ∃ f : ℕ → M, (∀ n, f n ∈ upperPart R) ∧ (∀ n, R (f (n + 1)) (f n)) ∧
      ∀ i j : ℕ, i < j → R (f j) (f i) := by
  let _ : IsStrictOrder M (_root_.flip R) :=
    { irrefl := fun a ha ↦ irrefl (r := R) a ha
      trans := fun _ _ _ h1 h2 ↦ _root_.trans (r := R) h2 h1 }
  exact exists_strict_ascending_chain_in_lowerPart (R := _root_.flip R) hU

end PartitionAndChains

/-! ### 4. Definable Antichains, Finite-Part Cases, and Chain Equivalence -/

section AntichainsAndFiniteChains

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {R : M → M → Prop} [IsStrictOrder M R]

/-- Any infinite `M`-definable `R`-antichain is cofinite, lies inside `incompPart R`, and forces
`(incompPart R)ᶜ` to be finite. -/
theorem incompPart_compl_finite_of_infinite_definable_antichain (hmin : L.IsMinimal M)
    {S : Set M} (hS_def : (Set.univ : Set M).Definable₁ L S) (hS_inf : S.Infinite)
    (hS_anti : IsAntichain R S) :
    Sᶜ.Finite ∧ S ⊆ incompPart R ∧ (incompPart R)ᶜ.Finite := by
  have hSc : Sᶜ.Finite := (hmin.2 S hS_def).resolve_left hS_inf
  have hsub : S ⊆ incompPart R := fun x hx ↦ by
    rw [mem_incompPart_iff]
    refine hSc.subset fun y hy hyS ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hy
    rcases eq_or_ne x y with rfl | hne
    · rcases hy with hxx | hxx <;> exact irrefl x hxx
    · rcases hy with hyx | hxy
      · exact hS_anti hyS hx hne.symm hyx
      · exact hS_anti hx hyS hne hxy
  exact ⟨hSc, hsub, hSc.subset fun _ hx hxs ↦ hx (hsub hxs)⟩

omit [IsStrictOrder M R] in
private lemma definable₁_maxOfSubset
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    (Set.univ : Set M).Definable₁ L {x : M | x ∈ S ∧ ∀ y ∈ S, ¬ R x y} := by
  have hall : (Set.univ : Set M).Definable₁ L {x : M | ∀ y ∈ S, ¬ R x y} := by
    rw [Set.Definable₁]
    have heq : {v : Fin 1 → M | v 0 ∈ {x : M | ∀ y ∈ S, ¬ R x y}} =
        {v : Fin 1 → M | ∀ u : Fin 1 → M, Sum.elim v u ∈
          ((fun g : Fin 1 ⊕ Fin 1 → M ↦ g ∘ fun _ : Fin 1 ↦ Sum.inr 0) ⁻¹'
            {w : Fin 1 → M | w 0 ∈ S})ᶜ ∪
          ((fun g : Fin 1 ⊕ Fin 1 → M ↦ g ∘ ![Sum.inl 0, Sum.inr 0]) ⁻¹'
            {w : Fin 2 → M | (w 0, w 1) ∈ {p : M × M | R p.1 p.2}})ᶜ} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
        Function.comp_def, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Sum.elim_inl]
      exact ⟨fun h u ↦ Classical.or_iff_not_imp_left.mpr fun hn ↦ h (u 0) (Classical.not_not.mp hn),
        fun h y hyS hRy ↦ (h (fun _ ↦ y)).resolve_left (fun hnotS ↦ hnotS hyS) hRy⟩
    rw [heq]
    exact ((hS.preimage_comp (fun _ : Fin 1 ↦ Sum.inr 0)).compl.union
      (hR.preimage_comp ![Sum.inl 0, Sum.inr 0]).compl).forall_of_finite
  rw [Set.Definable₁]
  exact hS.inter hall

private lemma maxComplUpperPart_props (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hI : (incompPart R).Infinite) (hU : (upperPart R).Finite) :
    let MaxS := {x : M | x ∈ (upperPart R)ᶜ ∧ ∀ y ∈ (upperPart R)ᶜ, ¬ R x y}
    (Set.univ : Set M).Definable₁ L MaxS ∧ IsAntichain R MaxS ∧
      Disjoint MaxS (lowerPart R) ∧ MaxS.Infinite := by
  have : Infinite M := hmin.1
  let S : Set M := (upperPart R)ᶜ
  let MaxS : Set M := {x : M | x ∈ S ∧ ∀ y ∈ S, ¬ R x y}
  have hSc : Sᶜ.Finite := by simpa only [S, compl_compl] using hU
  have hMaxS_def : (Set.univ : Set M).Definable₁ L MaxS :=
    definable₁_maxOfSubset hR (definable₁_of_finite hU).compl
  have hMaxS_anti : IsAntichain R MaxS := fun _ hx _ hy _ hxy ↦ hx.2 _ hy.1 hxy
  have hMaxS_disj_L : Disjoint MaxS (lowerPart R) := by
    rw [Set.disjoint_left]
    intro a haMax haL
    obtain ⟨y, hay, hyS⟩ := (infinite_inter_of_compl_finite haL hSc).nonempty
    exact haMax.2 y hyS hay
  have hMaxS_sub_I : MaxS ⊆ incompPart R := fun a haMax ↦ by
    rcases mem_lowerPart_or_upperPart_or_incompPart hmin hR a with haL | haU | haI
    · exact (Set.disjoint_left.mp hMaxS_disj_L haMax haL).elim
    · exact (haMax.1 haU).elim
    · exact haI
  have hI_cov : incompPart R ⊆ MaxS ∪ ⋃ m ∈ MaxS, {y : M | R y m} := fun x hxI ↦ by
    let T : Set M := insert x ({y : M | R x y} ∩ S)
    have hT_fin : T.Finite :=
      ((finite_upperCone_of_mem_incompPart hxI).inter_of_left S).insert x
    obtain ⟨m, hmT, hmmax⟩ := finite_exists_maximal (R := R) hT_fin ⟨x, Set.mem_insert x _⟩
    have hmS : m ∈ S := by
      rcases Set.mem_insert_iff.mp hmT with rfl | hm'
      · exact Set.disjoint_right.mp (disjoint_upperPart_incompPart R hmin) hxI
      · exact hm'.2
    have hmMax : m ∈ MaxS := by
      refine ⟨hmS, fun z hzS hmz ↦ hmmax z ?_ hmz⟩
      apply Set.mem_insert_of_mem
      refine ⟨?_, hzS⟩
      rcases Set.mem_insert_iff.mp hmT with rfl | hm'
      · exact hmz
      · exact _root_.trans hm'.1 hmz
    rcases Set.mem_insert_iff.mp hmT with rfl | hm'
    · exact Or.inl hmMax
    · exact Or.inr (Set.mem_biUnion hmMax hm'.1)
  have hMaxS_inf : MaxS.Infinite := by
    intro hMaxS_fin
    have hcov_fin : (MaxS ∪ ⋃ m ∈ MaxS, {y : M | R y m}).Finite :=
      hMaxS_fin.union
        (hMaxS_fin.biUnion fun _ hm ↦ finite_lowerCone_of_mem_incompPart (hMaxS_sub_I hm))
    exact hI (hcov_fin.subset hI_cov)
  exact ⟨hMaxS_def, hMaxS_anti, hMaxS_disj_L, hMaxS_inf⟩

/-- If `incompPart R` is infinite and `upperPart R` is finite, then `lowerPart R` is finite
and `(incompPart R)ᶜ` is finite. -/
theorem lowerPart_finite_of_upperPart_finite_of_incompPart_infinite (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hI : (incompPart R).Infinite) (hU : (upperPart R).Finite) :
    (lowerPart R).Finite ∧ (incompPart R)ᶜ.Finite := by
  obtain ⟨hMaxS_def, hMaxS_anti, hMaxS_disj_L, hMaxS_inf⟩ :=
    maxComplUpperPart_props hmin hR hI hU
  have hMaxSc :=
    (incompPart_compl_finite_of_infinite_definable_antichain hmin hMaxS_def hMaxS_inf hMaxS_anti).1
  have hL_fin : (lowerPart R).Finite := hMaxSc.subset hMaxS_disj_L.symm.subset_compl_right
  have hIc_fin : (incompPart R)ᶜ.Finite := by
    rw [compl_incompPart_eq hmin hR]; exact hL_fin.union hU
  exact ⟨hL_fin, hIc_fin⟩

/-- Dual statement: if `incompPart R` is infinite and `lowerPart R` is finite, then
`upperPart R` is finite and `(incompPart R)ᶜ` is finite. -/
theorem upperPart_finite_of_lowerPart_finite_of_incompPart_infinite (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hI : (incompPart R).Infinite) (hL : (lowerPart R).Finite) :
    (upperPart R).Finite ∧ (incompPart R)ᶜ.Finite := by
  let _ : IsStrictOrder M (_root_.flip R) :=
    { irrefl := fun a ha ↦ irrefl (r := R) a ha
      trans := fun _ _ _ h1 h2 ↦ _root_.trans (r := R) h2 h1 }
  have hI_eq := incompPart_flip R
  exact hI_eq ▸ lowerPart_finite_of_upperPart_finite_of_incompPart_infinite (R := _root_.flip R)
    hmin (definable₂_swap hR) (hI_eq ▸ hI) hL

/-- If `incompPart R` is infinite and at least one of `lowerPart R` or `upperPart R` is
finite, then `(incompPart R)ᶜ` is finite. -/
theorem incompPart_compl_finite_of_lowerPart_or_upperPart_finite (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hI : (incompPart R).Infinite)
    (hfin : (lowerPart R).Finite ∨ (upperPart R).Finite) :
    (incompPart R)ᶜ.Finite := by
  rcases hfin with hL | hU
  · exact (upperPart_finite_of_lowerPart_finite_of_incompPart_infinite hmin hR hI hL).2
  · exact (lowerPart_finite_of_upperPart_finite_of_incompPart_infinite hmin hR hI hU).2

omit [IsStrictOrder M R] in
private lemma infinite_chain_subset_lower_or_upper (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    {C : Set M} (hCinf : C.Infinite) (hC : IsChain R C) :
    C ⊆ lowerPart R ∪ upperPart R := fun x hxC ↦ by
  have hCdiff : (C \ {x}).Infinite := hCinf.sdiff (Set.finite_singleton x)
  have hcov : C \ {x} ⊆ {y : M | R x y} ∪ {y : M | R y x} := fun y ⟨hyC, hyne⟩ ↦
    hC hxC hyC (Ne.symm hyne)
  by_cases hUx : {y : M | R x y}.Infinite
  · exact Or.inl ((hmin.2 {y : M | R x y} (definable₁_upperCone hR x)).resolve_left hUx)
  · have hLx : {y : M | R y x}.Infinite := fun hLfin ↦
      hCdiff (((Set.not_infinite.mp hUx).union hLfin).subset hcov)
    exact Or.inr ((hmin.2 {y : M | R y x} (definable₁_lowerCone hR x)).resolve_left hLx)

/-- Equivalence between having an infinite `R`-chain and having finite `R`-chains of arbitrary
length (`minimal2.tex:169`). -/
theorem exists_infinite_chain_iff_forall_fin_chain (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2}) :
    (∃ C : Set M, C.Infinite ∧ IsChain R C) ↔
      ∀ n : ℕ, ∃ c : Fin n → M, ∀ i j : Fin n, i < j → R (c i) (c j) := by
  constructor
  · rintro ⟨C, hCinf, hC⟩ n
    obtain ⟨s, hsC, hscard⟩ := hCinf.exists_subset_card_eq n
    obtain ⟨c, -, hc⟩ := exists_fin_chain_of_finset hC n s hsC hscard
    exact ⟨c, hc⟩
  · intro hfin
    by_cases hL : (lowerPart R).Infinite
    · obtain ⟨f, -, -, hflt⟩ := exists_strict_ascending_chain_in_lowerPart hL
      refine ⟨Set.range f, Set.infinite_range_of_injective (injective_of_rel_lt hflt), ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inl (hflt i j h)
      · exact (hne rfl).elim
      · exact Or.inr (hflt j i h)
    · by_cases hU : (upperPart R).Infinite
      · obtain ⟨f, -, -, hflt⟩ := exists_strict_descending_chain_in_upperPart hU
        let _ : IsStrictOrder M (_root_.flip R) :=
          { irrefl := fun a ha ↦ irrefl (r := R) a ha
            trans := fun _ _ _ h1 h2 ↦ _root_.trans (r := R) h2 h1 }
        have hinj := injective_of_rel_lt (R := _root_.flip R) hflt
        refine ⟨Set.range f, Set.infinite_range_of_injective hinj, ?_⟩
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inr (hflt i j h)
        · exact (hne rfl).elim
        · exact Or.inl (hflt j i h)
      · exfalso
        have hLfin : (lowerPart R).Finite := Set.not_infinite.mp hL
        have hUfin : (upperPart R).Finite := Set.not_infinite.mp hU
        have hI_inf : (incompPart R).Infinite := by
          have : Infinite M := hmin.1
          have hIc : (incompPart R)ᶜ.Finite := by
            rw [compl_incompPart_eq hmin hR]; exact hLfin.union hUfin
          exact Set.infinite_of_finite_compl hIc
        obtain ⟨hMaxS_def, hMaxS_anti, -, hMaxS_inf⟩ :=
          maxComplUpperPart_props hmin hR hI_inf hUfin
        let MaxS := {x : M | x ∈ (upperPart R)ᶜ ∧ ∀ y ∈ (upperPart R)ᶜ, ¬ R x y}
        have hMaxSc : MaxSᶜ.Finite := (hmin.2 MaxS hMaxS_def).resolve_left hMaxS_inf
        let K := hMaxSc.toFinset.card
        obtain ⟨c, hc⟩ := hfin (K + 2)
        have hc_inj := injective_of_rel_lt hc
        have h_at_most_one : ∀ i j : Fin (K + 2), c i ∈ MaxS → c j ∈ MaxS → i = j := by
          intro i j hi hj
          rcases lt_trichotomy i j with h | rfl | h
          · exact (hMaxS_anti hi hj (hc_inj.ne h.ne) (hc i j h)).elim
          · rfl
          · exact (hMaxS_anti hj hi (hc_inj.ne h.ne) (hc j i h)).elim
        classical
        let bad : Finset (Fin (K + 2)) := Finset.univ.filter fun i ↦ c i ∉ MaxS
        have hgood_card : (Finset.univ.filter fun i ↦ c i ∈ MaxS).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦
            h_at_most_one i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        have hsum :=
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (K + 2))))
            (fun i ↦ c i ∈ MaxS)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        have hbad_ge : K + 1 ≤ bad.card := by
          change K + 1 ≤ (Finset.univ.filter fun i ↦ c i ∉ MaxS).card; omega
        have hbad_le : bad.card ≤ K := by
          have himg : bad.image c ⊆ hMaxSc.toFinset := fun y hy ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
            exact hMaxSc.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
          calc
            bad.card = (bad.image c).card := (Finset.card_image_of_injective bad hc_inj).symm
            _ ≤ hMaxSc.toFinset.card := Finset.card_le_card himg
            _ = K := rfl
        exact (Nat.not_succ_le_self K (hbad_ge.trans hbad_le)).elim

/-- Sequence-level equivalence: `M` contains an infinite strictly monotone or antitone `ℕ`-chain
under `R` if and only if `M` contains finite `R`-chains of arbitrary length (`minimal2.tex:169`). -/
theorem exists_nat_chain_iff_forall_fin_chain (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2}) :
    (∃ f : ℕ → M, (∀ i j : ℕ, i < j → R (f i) (f j)) ∨
        (∀ i j : ℕ, i < j → R (f j) (f i))) ↔
      ∀ n : ℕ, ∃ c : Fin n → M, ∀ i j : Fin n, i < j → R (c i) (c j) := by
  constructor
  · rintro ⟨f, hf | hf⟩ n
    · exact ⟨fun i ↦ f i.1, fun i j hij ↦ hf i.1 j.1 hij⟩
    · refine ⟨fun i ↦ f (n - 1 - i.1), fun i j hij ↦ hf _ _ ?_⟩
      omega
  · intro hfin
    by_cases hL : (lowerPart R).Infinite
    · obtain ⟨f, -, -, hflt⟩ := exists_strict_ascending_chain_in_lowerPart hL
      exact ⟨f, Or.inl hflt⟩
    · by_cases hU : (upperPart R).Infinite
      · obtain ⟨f, -, -, hflt⟩ := exists_strict_descending_chain_in_upperPart hU
        exact ⟨f, Or.inr hflt⟩
      · exfalso
        obtain ⟨C, hCinf, hC⟩ := (exists_infinite_chain_iff_forall_fin_chain hmin hR).mpr hfin
        have hsub := infinite_chain_subset_lower_or_upper hmin hR hCinf hC
        exact hCinf (((Set.not_infinite.mp hL).union (Set.not_infinite.mp hU)).subset hsub)

end AntichainsAndFiniteChains

/-! ### 5. Countability and Cone-Bounded Incomparable Elements -/

section CountabilityAndClassification

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {R : M → M → Prop} [IsStrictOrder M R]

/-- If either `lowerPart R` or `upperPart R` is infinite, then `M` is countable. -/
theorem countable_of_lowerPart_or_upperPart_infinite (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hinf : (lowerPart R).Infinite ∨ (upperPart R).Infinite) : Countable M := by
  have hc_side : ∀ {R' : M → M → Prop} [IsStrictOrder M R'],
      (lowerPart R').Infinite → (lowerPart R' ∪ incompPart R').Countable := by
    intro R' _ hL'
    obtain ⟨f, hfL, -, hflt⟩ := exists_strict_ascending_chain_in_lowerPart hL'
    have hinj := injective_of_rel_lt hflt
    have hsub : lowerPart R' ∪ incompPart R' ⊆ ⋃ n : ℕ, {y : M | R' (f n) y}ᶜ := fun x hx ↦ by
      have hfin : {y : M | R' y x}.Finite :=
        hx.elim finite_lowerCone_of_mem_lowerPart finite_lowerCone_of_mem_incompPart
      have hnotall : ¬ ∀ n : ℕ, R' (f n) x := fun hall ↦
        (Set.infinite_range_of_injective hinj) (hfin.subset (Set.range_subset_iff.mpr hall))
      push Not at hnotall
      obtain ⟨n, hn⟩ := hnotall
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    exact (Set.countable_iUnion fun n ↦ (hfL n).countable).mono hsub
  have hcL : (lowerPart R).Infinite → (lowerPart R ∪ incompPart R).Countable := hc_side
  have hcU : (upperPart R).Infinite → (upperPart R ∪ incompPart R).Countable := by
    intro hU
    let _ : IsStrictOrder M (_root_.flip R) :=
      { irrefl := fun a ha ↦ irrefl (r := R) a ha
        trans := fun _ _ _ h1 h2 ↦ _root_.trans (r := R) h2 h1 }
    rw [← incompPart_flip R]
    exact hc_side (R' := _root_.flip R) hU
  have hMuniv : (Set.univ : Set M).Countable := by
    rw [← lowerPart_union_upperPart_union_incompPart hmin hR]
    have hsplit : lowerPart R ∪ upperPart R ∪ incompPart R =
        (lowerPart R ∪ incompPart R) ∪ (upperPart R ∪ incompPart R) := by
      ext x; simp only [Set.mem_union]; tauto
    rw [hsplit]
    have h1 : (lowerPart R ∪ incompPart R).Countable := by
      by_cases hL : (lowerPart R).Infinite
      · exact hcL hL
      · have hU : (upperPart R).Infinite := hinf.resolve_left hL
        exact ((Set.not_infinite.mp hL).countable).union
          ((hcU hU).mono Set.subset_union_right)
    have h2 : (upperPart R ∪ incompPart R).Countable := by
      by_cases hU : (upperPart R).Infinite
      · exact hcU hU
      · have hL : (lowerPart R).Infinite := hinf.resolve_right hU
        exact ((Set.not_infinite.mp hU).countable).union
          ((hcL hL).mono Set.subset_union_right)
    exact h1.union h2
  exact Set.countable_univ_iff.mp hMuniv

/-- Tanović's countability theorem (`[Tan05, Proposition 1.1]`, Fact 2.3(ii), `minimal2.tex:170`):
if a minimal structure `(M, R)` has an infinite `R`-chain, then `M` is countable. -/
theorem countable_of_exists_infinite_chain (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hchain : ∃ C : Set M, C.Infinite ∧ IsChain R C) : Countable M := by
  obtain ⟨C, hCinf, hC⟩ := hchain
  have hsub := infinite_chain_subset_lower_or_upper hmin hR hCinf hC
  refine countable_of_lowerPart_or_upperPart_infinite hmin hR ?_
  by_contra hnot
  push Not at hnot
  exact (hCinf.mono hsub) (hnot.1.union hnot.2)

/-- If `incompPart R` is infinite, then the sets of incomparable elements whose upper cones stay
inside `upperPart R` and whose lower cones stay inside `lowerPart R` are both infinite. -/
theorem infinite_incompPart_upperCone_subset_upperPart (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hI : (incompPart R).Infinite) :
    {a ∈ incompPart R | {x : M | R a x} ⊆ upperPart R}.Infinite := by
  let I₀ : Set M := {a ∈ incompPart R | {x : M | R a x} ⊆ upperPart R}
  intro hI₀_fin
  have hcov : incompPart R ⊆ I₀ ∪ ⋃ m ∈ I₀, {y : M | R y m} := fun a haI ↦ by
    let T : Set M := insert a ({y : M | R a y} ∩ incompPart R)
    have hT_fin : T.Finite :=
      ((finite_upperCone_of_mem_incompPart haI).inter_of_left (incompPart R)).insert a
    obtain ⟨m, hmT, hmmax⟩ := finite_exists_maximal (R := R) hT_fin ⟨a, Set.mem_insert a _⟩
    have hmI : m ∈ incompPart R :=
      (Set.mem_insert_iff.mp hmT).elim (fun h ↦ h ▸ haI) (fun h ↦ h.2)
    have hmU : {x : M | R m x} ⊆ upperPart R := fun y hmy ↦ by
      rcases mem_lowerPart_or_upperPart_or_incompPart hmin hR y with hyL | hyU | hyI
      · exact (Set.disjoint_left.mp (disjoint_lowerPart_incompPart R hmin)
          (mem_lowerPart_of_rel hyL hmy) hmI).elim
      · exact hyU
      · exfalso
        refine hmmax y (Set.mem_insert_of_mem _ ⟨?_, hyI⟩) hmy
        rcases Set.mem_insert_iff.mp hmT with rfl | hm'
        · exact hmy
        · exact _root_.trans hm'.1 hmy
    have hmI₀ : m ∈ I₀ := ⟨hmI, hmU⟩
    rcases Set.mem_insert_iff.mp hmT with rfl | hm'
    · exact Or.inl hmI₀
    · exact Or.inr (Set.mem_biUnion hmI₀ hm'.1)
  have hcov_fin : (I₀ ∪ ⋃ m ∈ I₀, {y : M | R y m}).Finite :=
    hI₀_fin.union (hI₀_fin.biUnion fun _ hm ↦ finite_lowerCone_of_mem_incompPart hm.1)
  exact hI (hcov_fin.subset hcov)

/-- Dual statement: if `incompPart R` is infinite, then `{a ∈ incompPart R | {x | R x a} ⊆
lowerPart R}` is infinite. -/
theorem infinite_incompPart_lowerCone_subset_lowerPart (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hI : (incompPart R).Infinite) :
    {a ∈ incompPart R | {x : M | R x a} ⊆ lowerPart R}.Infinite := by
  let _ : IsStrictOrder M (_root_.flip R) :=
    { irrefl := fun a ha ↦ irrefl (r := R) a ha
      trans := fun _ _ _ h1 h2 ↦ _root_.trans (r := R) h2 h1 }
  rw [← incompPart_flip R]
  exact infinite_incompPart_upperCone_subset_upperPart (R := _root_.flip R)
    hmin (definable₂_swap hR) (incompPart_flip R ▸ hI)

omit [IsStrictOrder M R] in
private lemma definable₂_subset_upperCone
    {P : M → M → Prop} (hP : (Set.univ : Set M).Definable₂ L {p : M × M | P p.1 p.2}) :
    (Set.univ : Set M).Definable₂ L {p : M × M | ∀ z : M, P p.1 z → P p.2 z} := by
  rw [Set.Definable₂] at hP ⊢
  have heq : {v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | ∀ z : M, P p.1 z → P p.2 z}} =
      {v : Fin 2 → M | ∀ u : Fin 1 → M, Sum.elim v u ∈
        ((fun g : Fin 2 ⊕ Fin 1 → M ↦ g ∘ ![Sum.inl 0, Sum.inr 0]) ⁻¹'
          {w : Fin 2 → M | (w 0, w 1) ∈ {p : M × M | P p.1 p.2}})ᶜ ∪
        ((fun g : Fin 2 ⊕ Fin 1 → M ↦ g ∘ ![Sum.inl 1, Sum.inr 0]) ⁻¹'
          {w : Fin 2 → M | (w 0, w 1) ∈ {p : M × M | P p.1 p.2}})} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
      Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h u ↦ Classical.or_iff_not_imp_left.mpr fun hn ↦ h (u 0) (Classical.not_not.mp hn),
      fun h z hpz ↦ (h (fun _ ↦ z)).resolve_left (fun hn ↦ hn hpz)⟩
  rw [heq]
  exact ((hP.preimage_comp ![Sum.inl 0, Sum.inr 0]).compl.union
    (hP.preimage_comp ![Sum.inl 1, Sum.inr 0])).forall_of_finite

omit [IsStrictOrder M R] in
private lemma definable₂_ssubset_upperCone
    {P : M → M → Prop} (hP : (Set.univ : Set M).Definable₂ L {p : M × M | P p.1 p.2}) :
    (Set.univ : Set M).Definable₂ L {p : M × M | {z : M | P p.1 z} ⊂ {z : M | P p.2 z}} := by
  have hsub := definable₂_subset_upperCone hP
  have hrev := definable₂_swap (R := fun a b ↦ ∀ z : M, P a z → P b z) hsub
  rw [Set.Definable₂] at hsub hrev ⊢
  have heq :
      {v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | {z : M | P p.1 z} ⊂ {z : M | P p.2 z}}} =
        {v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | ∀ z : M, P p.1 z → P p.2 z}} ∩
        ({v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | ∀ z : M, P p.2 z → P p.1 z}})ᶜ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.ssubset_def, Set.subset_def, Set.mem_inter_iff,
      Set.mem_compl_iff]
  rw [heq]
  exact hsub.inter hrev.compl

omit [IsStrictOrder M R] in
private lemma definable₁_exists_left
    {P : M → M → Prop} (hP : (Set.univ : Set M).Definable₂ L {p : M × M | P p.1 p.2}) :
    (Set.univ : Set M).Definable₁ L {x : M | ∃ y : M, P y x} := by
  rw [Set.Definable₂] at hP
  rw [Set.Definable₁]
  have heq : {v : Fin 1 → M | v 0 ∈ {x : M | ∃ y : M, P y x}} =
      {v : Fin 1 → M | ∃ u : Fin 1 → M, Sum.elim v u ∈
        (fun g : Fin 1 ⊕ Fin 1 → M ↦ g ∘ ![Sum.inr 0, Sum.inl 0]) ⁻¹'
          {w : Fin 2 → M | (w 0, w 1) ∈ {p : M × M | P p.1 p.2}}} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inr, Sum.elim_inl]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y, hy⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩⟩
  rw [heq]
  exact (hP.preimage_comp ![Sum.inr 0, Sum.inl 0]).exists_of_finite

omit [IsStrictOrder M R] in
private lemma definable₁_fiber_eq
    {P : M → M → Prop} (hP : (Set.univ : Set M).Definable₂ L {p : M × M | P p.1 p.2})
    {F : Set M} (hF : (Set.univ : Set M).Definable₁ L F) :
    (Set.univ : Set M).Definable₁ L {b : M | {y : M | P y b} = F} := by
  rw [Set.Definable₂] at hP
  rw [Set.Definable₁] at hF ⊢
  let SP : Set (Fin 1 ⊕ Fin 1 → M) :=
    (fun g : Fin 1 ⊕ Fin 1 → M ↦ g ∘ ![Sum.inr 0, Sum.inl 0]) ⁻¹'
      {w : Fin 2 → M | (w 0, w 1) ∈ {p : M × M | P p.1 p.2}}
  let SF : Set (Fin 1 ⊕ Fin 1 → M) :=
    (fun g : Fin 1 ⊕ Fin 1 → M ↦ g ∘ fun _ : Fin 1 ↦ Sum.inr 0) ⁻¹'
      {w : Fin 1 → M | w 0 ∈ F}
  have heq : {v : Fin 1 → M | v 0 ∈ {b : M | {y : M | P y b} = F}} =
      {v : Fin 1 → M | ∀ u : Fin 1 → M, Sum.elim v u ∈ (SP ∩ SF) ∪ (SPᶜ ∩ SFᶜ)} := by
    ext v
    simp only [SP, SF, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_preimage, Function.comp_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inr, Sum.elim_inl]
    refine ⟨fun h u ↦ ?_, fun h y ↦ ?_⟩
    · by_cases huF : u 0 ∈ F
      · exact Or.inl ⟨(h (u 0)).mpr huF, huF⟩
      · exact Or.inr ⟨fun hP' ↦ huF ((h (u 0)).mp hP'), huF⟩
    · rcases h (fun _ ↦ y) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · exact ⟨fun hP' ↦ (h1 hP').elim, fun hyF ↦ (h2 hyF).elim⟩
  rw [heq]
  have hSP : (Set.univ : Set M).Definable L SP := hP.preimage_comp ![Sum.inr 0, Sum.inl 0]
  have hSF : (Set.univ : Set M).Definable L SF := hF.preimage_comp fun _ : Fin 1 ↦ Sum.inr 0
  exact ((hSP.inter hSF).union (hSP.compl.inter hSF.compl)).forall_of_finite

/-- Tanović's dichotomy (`[Tan05]`, `minimal2.tex:180`): for any `M`-definable strict partial
order `R` on a minimal structure `(M, L)`, if `incompPart R` is infinite then `(incompPart R)ᶜ` is
finite. -/
theorem incompPart_compl_finite_of_infinite (hmin : L.IsMinimal M)
    (hR : (Set.univ : Set M).Definable₂ L {p : M × M | R p.1 p.2})
    (hI : (incompPart R).Infinite) : (incompPart R)ᶜ.Finite := by
  classical
  by_cases hL_fin : (lowerPart R).Finite
  · exact incompPart_compl_finite_of_lowerPart_or_upperPart_finite hmin hR hI (Or.inl hL_fin)
  by_cases hU_fin : (upperPart R).Finite
  · exact incompPart_compl_finite_of_lowerPart_or_upperPart_finite hmin hR hI (Or.inr hU_fin)
  have hL : (lowerPart R).Infinite := hL_fin
  have hU : (upperPart R).Infinite := hU_fin
  have : Infinite M := hmin.1
  exfalso
  let I₀ : Set M := {x ∈ incompPart R | {z : M | R x z} ⊆ upperPart R}
  have hI₀ : I₀.Infinite := infinite_incompPart_upperCone_subset_upperPart hmin hR hI
  let S : M → M → Prop := fun y x ↦
    (∀ z, R x z → R y z) ∧ (∃ z, R y z ∧ ¬ R x z) ∧ ¬ R y x
  have hS : (Set.univ : Set M).Definable₂ L {p : M × M | S p.1 p.2} := by
    have hss :=
      definable₂_swap (R := fun a b ↦ {z : M | R a z} ⊂ {z : M | R b z})
        (definable₂_ssubset_upperCone hR)
    have hR' := hR
    rw [Set.Definable₂] at hss hR' ⊢
    have heq : {v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | S p.1 p.2}} =
        {v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | {z : M | R p.2 z} ⊂ {z : M | R p.1 z}}} ∩
        ({v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | R p.1 p.2}})ᶜ := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Set.ssubset_def, Set.subset_def, not_forall, exists_prop,
        Set.mem_inter_iff, Set.mem_compl_iff, and_assoc]
    rw [heq]
    exact hss.inter hR'.compl
  have hClaim1 : ∀ y : M, {x : M | S y x}.Finite := fun y ↦ by
    rcases mem_lowerPart_or_upperPart_or_incompPart hmin hR y with hyL | hyUI
    · exact hyL.subset fun x hx ↦ hx.2.2
    · have hy_fin : {z : M | R y z}.Finite :=
        hyUI.elim finite_upperCone_of_mem_upperPart finite_upperCone_of_mem_incompPart
      have hdisj : lowerPart R ⊆ {x : M | S y x}ᶜ := fun x hxL hxS ↦
        Set.infinite_of_finite_compl hxL (hy_fin.subset hxS.1)
      exact (hmin.2 _ (definable₁_upperCone hS y)).resolve_right (hL.mono hdisj)
  let E : M → Set M := fun x ↦ {y : M | S y x}
  have hClaim2 : ∀ x ∈ I₀, (E x)ᶜ.Finite := fun x ⟨hxI, hxU⟩ ↦ by
    have hsub : lowerPart R \ {w : M | ¬ (R w x ∨ R x w)}ᶜ ⊆ E x := fun y ⟨hyL, hy_inc⟩ ↦ by
      have hinc : ¬ (R y x ∨ R x y) := not_not.mp hy_inc
      have hy_inf : {z : M | R y z}.Infinite := Set.infinite_of_finite_compl hyL
      obtain ⟨z, hyz, hnxz⟩ := (hy_inf.sdiff (finite_upperCone_of_mem_incompPart hxI)).nonempty
      exact ⟨fun w hxw ↦ rel_of_mem_lowerPart_of_mem_upperPart hmin hyL (hxU hxw),
        ⟨z, hyz, hnxz⟩, fun hyx ↦ hinc (Or.inl hyx)⟩
    exact (hmin.2 (E x) (definable₁_lowerCone hS x)).resolve_left ((hL.sdiff hxI).mono hsub)
  have hClaim3 : ∀ x ∈ lowerPart R, (E x).Finite := fun x hxL ↦ by
    have hdisj : upperPart R ⊆ (E x)ᶜ := fun y hyU hyS ↦
      Set.infinite_of_finite_compl hxL ((finite_upperCone_of_mem_upperPart hyU).subset hyS.1)
    exact (hmin.2 (E x) (definable₁_lowerCone hS x)).resolve_right (hU.mono hdisj)
  let N : Set M := {x : M | (E x).Nonempty}
  have hN_def : (Set.univ : Set M).Definable₁ L N := definable₁_exists_left hS
  have hNc_fin : Nᶜ.Finite := by
    have hI₀_sub : I₀ ⊆ N := fun x hx ↦ (Set.infinite_of_finite_compl (hClaim2 x hx)).nonempty
    exact (hmin.2 N hN_def).resolve_left (hI₀.mono hI₀_sub)
  let W : M → M → Prop := fun a b ↦ E a ⊂ E b
  let _ : IsStrictOrder M W :=
    { irrefl := fun _ h ↦ h.2 Subset.rfl
      trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun h₃ ↦ h₂.2 (h₃.trans h₁.1)⟩ }
  have hW : (Set.univ : Set M).Definable₂ L {p : M × M | W p.1 p.2} :=
    definable₂_ssubset_upperCone (P := fun a y ↦ S y a) (definable₂_swap (R := S) hS)
  have hFib : ∀ {F : Set M}, F.Finite → {b : M | E b = F}.Finite := fun {F} hF ↦ by
    have hdisj : I₀ ⊆ {b : M | E b = F}ᶜ := fun x hx heq ↦
      Set.infinite_of_finite_compl (hClaim2 x hx) (heq ▸ hF)
    exact (hmin.2 _ (definable₁_fiber_eq hS (definable₁_of_finite hF))).resolve_right
      (hI₀.mono hdisj)
  have hW_up_fin : ∀ {a : M}, a ∈ N → {c : M | W a c}.Finite := fun {a} ⟨y₀, hy₀⟩ ↦
    (hClaim1 y₀).subset fun _ hWac ↦ hWac.1 hy₀
  have hL_W : (lowerPart W).Finite :=
    hNc_fin.subset fun a haW haN ↦ Set.infinite_of_finite_compl haW (hW_up_fin haN)
  have hI_W : (incompPart W).Infinite := by
    have hLN_sub : lowerPart R \ Nᶜ ⊆ incompPart W := fun a ⟨haL, haNNc⟩ ↦ by
      have haN : a ∈ N := not_not.mp haNNc
      have hlow_fin : {b : M | W b a}.Finite :=
        ((hClaim3 a haL).finite_subsets.biUnion fun F hF ↦
          hFib ((hClaim3 a haL).subset hF)).subset fun b hb ↦ Set.mem_biUnion hb.1 rfl
      rw [mem_incompPart_iff]
      exact (hlow_fin.union (hW_up_fin haN)).subset fun c hc ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hc
        exact hc
    exact (hL.sdiff hNc_fin).mono hLN_sub
  have hU_W : (upperPart W).Infinite := by
    have hI₀_sub : I₀ ⊆ upperPart W := fun b hb ↦ by
      have hEbc : (E b)ᶜ.Finite := hClaim2 b hb
      let Kb : Set M := ⋃ y ∈ (E b)ᶜ, {a : M | S y a}
      have hKb_fin : Kb.Finite := hEbc.biUnion fun y _ ↦ hClaim1 y
      have hsub : lowerPart R \ Kb ⊆ {a : M | W a b} := fun a ⟨haL, haKb⟩ ↦
        ⟨fun y hyEa ↦ not_not.mp fun hyEbc ↦ haKb (Set.mem_biUnion hyEbc hyEa),
          fun hsub' ↦ Set.infinite_of_finite_compl hEbc ((hClaim3 a haL).subset hsub')⟩
      exact (hmin.2 _ (definable₁_lowerCone hW b)).resolve_left ((hL.sdiff hKb_fin).mono hsub)
    exact hI₀.mono hI₀_sub
  exact hU_W (upperPart_finite_of_lowerPart_finite_of_incompPart_infinite hmin hW hI_W hL_W).1

end CountabilityAndClassification

end Papers.arxiv_2609_36313
