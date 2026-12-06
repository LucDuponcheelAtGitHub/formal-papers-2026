module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Surace, "Reconstruction of finite
   Quasi-Probability and Probability from Principles: The Role of Syntactic Locality",
   arXiv:2602.12334 (v1), https://arxiv.org/abs/2602.12334v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.BooleanSubalgebra
public import PaperLib.Order.BooleanAlgebra.Atomic
public import PaperLib.Order.BooleanAlgebra.Quotient

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite Boolean Universes, Syntactic Sub-Universes, Relative Universes, and AB-Labelling

This module formalizes the Boolean-algebraic foundations of syntactic universes, sub-universes,
relative universes, rank/level structure, and the four-atom binary-experiment representation:

1. **Standard finite Boolean universes (`StdUniverse`)**: concrete `n`-atom Boolean algebras
   `Finset (ULift (Fin n))`, their singleton atoms `stdAtom`, and canonical level representatives
   `stdLevelElem n l` of cardinality `min l n`.
2. **Atom count and statement rank/level (`atomCount`, `rankOf`)**: cardinalities of the set of
   all atoms in a Boolean algebra and of the set of atoms below a statement `s`, together with
   additivity on disjoint joins, strict monotonicity, and evaluation on `StdUniverse`.
3. **Isomorphism classification and level transitivity**: invariance of `atomCount` and `rankOf`
   under order isomorphisms, classification of finite Boolean algebras by `atomCount` up to
   `OrderIso` with `StdUniverse`, alignment of any statement `s` with `stdLevelElem`, and
   transitivity of Boolean automorphisms on each rank/level.
4. **Syntactic sub-universes and relative universes (`SyntacticSubuniverse`, `relativeUniverse`)**:
   subsets `S ⊆ L` containing `⊥`, closed under `⊔` and `⊓`, admitting a local top `topElem ∈ S`
   and relative complements `topElem \ x = (topElemᶜ ⊔ x)ᶜ ∈ S`, equipped with their induced
   `BooleanAlgebra` structure, characterization theorem `exists_syntacticSubuniverse_iff`, and
   constructors from `BooleanSubalgebra`, principal ideals `↓ t`, disjoint pairs, and finite
   pairwise-disjoint families.
5. **Two-experiment four-atom universe (`ABUniverse`)**: `Finset (Fin 2 × Fin 2)` with atomic
   joint outcomes `abAtom i j` and marginal experiment events `eventA i`, `eventB j`.

## Main declarations

- `Papers.arxiv_2602_12334.StdUniverse`, `Papers.arxiv_2602_12334.stdAtom`,
  `Papers.arxiv_2602_12334.stdAtomEquiv`, `Papers.arxiv_2602_12334.stdLevelElem`
- `Papers.arxiv_2602_12334.atomCount`, `Papers.arxiv_2602_12334.rankOf`,
  `Papers.arxiv_2602_12334.rankOf_eq_card_atomsBelow`,
  `Papers.arxiv_2602_12334.rankOf_sup_of_disjoint`, `Papers.arxiv_2602_12334.rankOf_lt_of_lt`
- `Papers.arxiv_2602_12334.OrderIso.atomCount_eq`,
  `Papers.arxiv_2602_12334.OrderIso.rankOf_apply`,
  `Papers.arxiv_2602_12334.exists_orderIso_stdUniverse`,
  `Papers.arxiv_2602_12334.exists_orderIso_stdUniverse_map_stdLevelElem`,
  `Papers.arxiv_2602_12334.exists_orderIso_of_atomCount_eq`,
  `Papers.arxiv_2602_12334.exists_aut_map_of_rankOf_eq`
- `Papers.arxiv_2602_12334.SyntacticSubuniverse`,
  `Papers.arxiv_2602_12334.exists_syntacticSubuniverse_iff`,
  `Papers.arxiv_2602_12334.SyntacticSubuniverse.ofBooleanSubalgebra`,
  `Papers.arxiv_2602_12334.SyntacticSubuniverse.relativeUniverse`,
  `Papers.arxiv_2602_12334.SyntacticSubuniverse.relativeUniverseOrderIso`,
  `Papers.arxiv_2602_12334.SyntacticSubuniverse.ofPairDisjoint`,
  `Papers.arxiv_2602_12334.SyntacticSubuniverse.ofFinsetAtoms`
- `Papers.arxiv_2602_12334.ABUniverse`, `Papers.arxiv_2602_12334.abAtom`,
  `Papers.arxiv_2602_12334.eventA`, `Papers.arxiv_2602_12334.eventB`,
  `Papers.arxiv_2602_12334.atomCount_abUniverse`, `Papers.arxiv_2602_12334.eventA_inf_eventB`

## Source correspondence

- Jacopo Surace, *"Reconstruction of finite Quasi-Probability and Probability from Principles:
  The Role of Syntactic Locality"*, `arXiv:2602.12334v1`
  (`main.tex`):
  - Section IV (`Universes and sub-universes: the idea of Syntactic Locality`):
    - Definition 1 (`Syntactic universe`, $\mathcal{L}_n$): `StdUniverse`, `stdAtom`,
      `stdAtomEquiv`, `stdLevelElem`, `atomCount`, `rankOf`, `exists_orderIso_stdUniverse`,
      `exists_orderIso_of_atomCount_eq`.
    - Definition 2 (`Sub-universe`, syntactic sub-universe
      $\tilde{\mathcal{L}} \subseteq \mathcal{L}$): `SyntacticSubuniverse`,
      `SyntacticSubuniverse.instSetLike`, `SyntacticSubuniverse.instBooleanAlgebra`,
      `exists_syntacticSubuniverse_iff`, `SyntacticSubuniverse.ofBooleanSubalgebra`,
      `SyntacticSubuniverse.ofPairDisjoint`, `SyntacticSubuniverse.ofFinsetAtoms`.
    - Definition 3 (`Relative universe`, $\mathcal{L}_t = \downarrow t$ with
      $\neg_t s = \neg(\neg t \vee s)$): `SyntacticSubuniverse.relativeUniverse`,
      `SyntacticSubuniverse.relativeUniverseOrderIso`,
      `SyntacticSubuniverse.atomCount_relativeUniverse`, `relCompl_eq_compl_compl_sup`.
  - Section V.A.5 and Appendix B.1:
    - Rank/level structure and automorphism transitivity on levels: `rankOf_eq_card_atomsBelow`,
      `rankOf_sup_of_disjoint`, `rankOf_lt_of_lt`,
      `exists_orderIso_stdUniverse_map_stdLevelElem`, `exists_aut_map_of_rankOf_eq`.
  - Appendix C (`main.tex:2846–2960`):
    - Four-atom two-experiment universe: `ABUniverse`, `abAtom`, `eventA`, `eventB`,
      `atomCount_abUniverse`, `eventA_zero_eq`, `eventA_one_eq`, `eventB_zero_eq`,
      `eventB_one_eq`, `eventA_inf_eventB`, `disjoint_eventA`, `sup_eventA`,
      `disjoint_eventB`, `sup_eventB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12334

universe u v

/-! ### Standard finite Boolean universes -/

section StandardUniverses

/-- Standard finite Boolean universe `StdUniverse n` with `n` atomic statements, realized as
`Finset (ULift (Fin n))` in an arbitrary universe `u`. -/
abbrev StdUniverse (n : ℕ) : Type u := Finset (ULift.{u} (Fin n))

/-- The `i`-th singleton atom `{ULift.up i}` in the standard `n`-atom Boolean universe
`StdUniverse n`. -/
@[expose]
def stdAtom (n : ℕ) (i : Fin n) : StdUniverse.{u} n := {ULift.up i}

lemma stdAtom_def (n : ℕ) (i : Fin n) : stdAtom.{u} n i = {ULift.up i} := rfl

@[simp, grind =]
theorem mem_stdAtom (n : ℕ) (i : Fin n) (x : ULift.{u} (Fin n)) :
    x ∈ stdAtom.{u} n i ↔ x = ULift.up i :=
  Finset.mem_singleton

/-- Every `stdAtom n i` is an atom of `StdUniverse n`. -/
theorem isAtom_stdAtom (n : ℕ) (i : Fin n) : IsAtom (stdAtom.{u} n i) :=
  Finset.isAtom_singleton (ULift.up i)

/-- The indexing map `i ↦ stdAtom n i` is injective. -/
theorem stdAtom_injective (n : ℕ) : Function.Injective (stdAtom.{u} n) :=
  fun _ _ h ↦ ULift.up.inj (Finset.singleton_injective h)

@[simp, grind =]
theorem stdAtom_inj (n : ℕ) {i j : Fin n} : stdAtom.{u} n i = stdAtom.{u} n j ↔ i = j :=
  (stdAtom_injective.{u} n).eq_iff

/-- Distinct standard atoms are disjoint. -/
theorem disjoint_stdAtom_of_ne (n : ℕ) {i j : Fin n} (h : i ≠ j) :
    Disjoint (stdAtom.{u} n i) (stdAtom.{u} n j) :=
  (isAtom_stdAtom.{u} n i).disjoint_of_ne (isAtom_stdAtom.{u} n j)
    ((stdAtom_injective.{u} n).ne h)

/-- The supremum of all `n` standard atoms equals `⊤` in `StdUniverse n`. -/
@[simp, grind =]
theorem sup_univ_stdAtom (n : ℕ) : Finset.univ.sup (stdAtom.{u} n) = ⊤ := by
  ext x
  simp only [Finset.mem_sup, Finset.mem_univ, true_and, mem_stdAtom, Finset.top_eq_univ, iff_true]
  exact ⟨x.down, ULift.up_down x⟩

/-- Canonical equivalence between `Fin n` and the subtype of atoms of `StdUniverse n`. -/
@[expose]
noncomputable def stdAtomEquiv (n : ℕ) : Fin n ≃ {a : StdUniverse.{u} n // IsAtom a} where
  toFun i := ⟨stdAtom.{u} n i, isAtom_stdAtom.{u} n i⟩
  invFun a := ((Finset.isAtom_iff).mp a.2).choose.down
  left_inv i := by
    have h := ((Finset.isAtom_iff).mp (isAtom_stdAtom.{u} n i)).choose_spec
    exact congrArg ULift.down (Finset.singleton_injective h.symm)
  right_inv a := Subtype.ext ((Finset.isAtom_iff).mp a.2).choose_spec.symm

@[simp, grind =]
theorem stdAtomEquiv_apply (n : ℕ) (i : Fin n) :
    stdAtomEquiv.{u} n i = ⟨stdAtom.{u} n i, isAtom_stdAtom.{u} n i⟩ := rfl

@[simp, grind =]
theorem stdAtomEquiv_symm_stdAtom (n : ℕ) (i : Fin n) :
    (stdAtomEquiv.{u} n).symm ⟨stdAtom.{u} n i, isAtom_stdAtom.{u} n i⟩ = i :=
  (stdAtomEquiv.{u} n).left_inv i

/-- Canonical element of `StdUniverse n` at level `l`, consisting of the first `min l n`
atoms `{ULift.up i | i.1 < l}`. -/
@[expose]
def stdLevelElem (n l : ℕ) : StdUniverse.{u} n :=
  Finset.univ.filter fun i : ULift.{u} (Fin n) ↦ i.down.1 < l

lemma stdLevelElem_def (n l : ℕ) :
    stdLevelElem.{u} n l = Finset.univ.filter fun i : ULift.{u} (Fin n) ↦ i.down.1 < l := rfl

@[simp, grind =]
theorem mem_stdLevelElem (n l : ℕ) (i : ULift.{u} (Fin n)) :
    i ∈ stdLevelElem.{u} n l ↔ i.down.1 < l := by
  simp [stdLevelElem_def]

/-- The cardinality of `stdLevelElem n l` is `min l n`. -/
theorem card_stdLevelElem (n l : ℕ) : (stdLevelElem.{u} n l).card = min l n := by
  let f : Fin (min l n) ↪ ULift.{u} (Fin n) :=
    ⟨fun j ↦ ULift.up ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right l n)⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (ULift.up.inj h))⟩
  have hmap : stdLevelElem.{u} n l = Finset.univ.map f := by
    ext ⟨⟨k, hk⟩⟩
    simp only [mem_stdLevelElem, Finset.mem_map, Finset.mem_univ, true_and, f]
    refine ⟨fun hkl ↦ ⟨⟨k, lt_min hkl hk⟩, rfl⟩, ?_⟩
    rintro ⟨⟨j, hj⟩, heq⟩
    have hkj : j = k := Fin.mk.inj (ULift.up.inj heq)
    exact hkj ▸ lt_of_lt_of_le hj (Nat.min_le_left l n)
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- When `l ≤ n`, `stdLevelElem n l` has cardinality `l`. -/
@[simp, grind =]
theorem card_stdLevelElem_of_le (n l : ℕ) (hl : l ≤ n) : (stdLevelElem.{u} n l).card = l := by
  rw [card_stdLevelElem, Nat.min_eq_left hl]

/-- At level `0`, `stdLevelElem n 0` is `⊥`. -/
@[simp, grind =]
theorem stdLevelElem_zero (n : ℕ) : stdLevelElem.{u} n 0 = ⊥ := by
  ext i
  simp

/-- At level `n`, `stdLevelElem n n` is `⊤`. -/
@[simp, grind =]
theorem stdLevelElem_self (n : ℕ) : stdLevelElem.{u} n n = ⊤ := by
  ext i
  simp [i.down.2]

/-- For `n ≤ l`, `stdLevelElem n l` saturates to `⊤`. -/
theorem stdLevelElem_of_ge (n l : ℕ) (hl : n ≤ l) : stdLevelElem.{u} n l = ⊤ := by
  ext i
  simp [lt_of_lt_of_le i.down.2 hl]

/-- In `StdUniverse (n + 1)`, the level-`1` element equals the `0`-th standard atom. -/
@[simp, grind =]
theorem stdLevelElem_succ_one (n : ℕ) :
    stdLevelElem.{u} (n + 1) 1 = stdAtom.{u} (n + 1) 0 := by
  ext ⟨⟨k, hk⟩⟩
  simp only [mem_stdLevelElem, mem_stdAtom, ULift.up.injEq, Fin.ext_iff, Fin.val_zero]
  omega

/-- `stdLevelElem n` is monotone in the level `l`. -/
theorem stdLevelElem_mono (n : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    stdLevelElem.{u} n l₁ ≤ stdLevelElem.{u} n l₂ := by
  intro i hi
  rw [mem_stdLevelElem] at hi ⊢
  exact lt_of_lt_of_le hi h

/-- Advancing the level from `l` to `l + 1` (for `l < n`) joins the `l`-th standard atom. -/
theorem stdLevelElem_succ (n l : ℕ) (hl : l < n) :
    stdLevelElem.{u} n (l + 1) = stdLevelElem.{u} n l ⊔ stdAtom.{u} n ⟨l, hl⟩ := by
  ext ⟨⟨k, hk⟩⟩
  simp only [mem_stdLevelElem, Finset.mem_union, mem_stdAtom, ULift.up.injEq, Fin.ext_iff]
  omega

end StandardUniverses

/-! ### Atom count and statement rank/level -/

section AtomCountAndRank

/-- The number of atomic statements in a Boolean algebra `L`. -/
@[expose]
noncomputable def atomCount (L : Type u) [BooleanAlgebra L] : ℕ :=
  Nat.card {a : L // IsAtom a}

lemma atomCount_def (L : Type u) [BooleanAlgebra L] :
    atomCount L = Nat.card {a : L // IsAtom a} := rfl

/-- The rank (or level) of an element `s` in a Boolean algebra `L`, defined as the number of
atoms lying below `s`. -/
@[expose]
noncomputable def rankOf {L : Type u} [BooleanAlgebra L] (s : L) : ℕ :=
  Nat.card {a : L // IsAtom a ∧ a ≤ s}

lemma rankOf_def {L : Type u} [BooleanAlgebra L] (s : L) :
    rankOf s = Nat.card {a : L // IsAtom a ∧ a ≤ s} := rfl

/-- Under `WellFoundedLT`, `rankOf s` equals the cardinality of `BooleanAlgebra.atomsBelow s`. -/
theorem rankOf_eq_card_atomsBelow {L : Type u} [BooleanAlgebra L] [WellFoundedLT L] (s : L) :
    rankOf s = (BooleanAlgebra.atomsBelow s).card := by
  rw [rankOf_def, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, BooleanAlgebra.mem_atomsBelow.mpr a.2.2⟩
      invFun := fun a ↦ ⟨a.1.1, a.1.2, BooleanAlgebra.mem_atomsBelow.mp a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The bottom element has rank `0`. -/
@[simp, grind =]
theorem rankOf_bot {L : Type u} [BooleanAlgebra L] : rankOf (⊥ : L) = 0 := by
  rw [rankOf_def]
  have hempty : IsEmpty {a : L // IsAtom a ∧ a ≤ ⊥} :=
    ⟨fun a ↦ a.2.1.ne_bot (le_bot_iff.mp a.2.2)⟩
  exact Nat.card_of_isEmpty

/-- In a Boolean algebra with `WellFoundedLT` (in particular, any finite Boolean algebra), an
element has rank `0` if and only if it is `⊥`. -/
@[simp, grind =]
theorem rankOf_eq_zero_iff {L : Type u} [BooleanAlgebra L] [WellFoundedLT L] {s : L} :
    rankOf s = 0 ↔ s = ⊥ := by
  rw [rankOf_eq_card_atomsBelow, Finset.card_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ BooleanAlgebra.atomsBelow_bot⟩
  rw [← BooleanAlgebra.sup_atomsBelow s, h, Finset.sup_empty]

/-- In a Boolean algebra with `WellFoundedLT` (in particular, any finite Boolean algebra), an
element has rank `1` if and only if it is an atom. -/
theorem rankOf_eq_one_iff {L : Type u} [BooleanAlgebra L] [WellFoundedLT L] {s : L} :
    rankOf s = 1 ↔ IsAtom s := by
  rw [rankOf_eq_card_atomsBelow, Finset.card_eq_one]
  refine ⟨?_, fun hs ↦ ⟨⟨s, hs⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    have hs : s = a.1 := by
      rw [← BooleanAlgebra.sup_atomsBelow s, ha, Finset.sup_singleton]
    exact hs ▸ a.2
  · ext b
    simp only [BooleanAlgebra.mem_atomsBelow, Finset.mem_singleton]
    exact ⟨fun hbs ↦ Subtype.ext ((hs.le_iff_eq b.2.ne_bot).mp hbs), fun h ↦ h ▸ le_rfl⟩

/-- The rank of `⊤` equals `atomCount L`. -/
@[simp, grind =]
theorem rankOf_top {L : Type u} [BooleanAlgebra L] : rankOf (⊤ : L) = atomCount L := by
  rw [rankOf_def, atomCount_def]
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨a.1, a.2.1⟩
      invFun := fun a ↦ ⟨a.1, a.2, le_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Under `WellFoundedLT` (in particular, for finite `L`), the rank of any element is at most
`atomCount L`. -/
theorem rankOf_le_atomCount {L : Type u} [BooleanAlgebra L] [WellFoundedLT L] (s : L) :
    rankOf s ≤ atomCount L := by
  rw [rankOf_def, atomCount_def]
  exact Nat.card_le_card_of_injective
    (fun a : {a : L // IsAtom a ∧ a ≤ s} ↦ (⟨a.1, a.2.1⟩ : {a : L // IsAtom a}))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {a : L // IsAtom a} → L) h))

/-- Under `WellFoundedLT` (in particular, for finite `L`), an element has rank `atomCount L`
if and only if it equals `⊤`. -/
theorem rankOf_eq_atomCount_iff {L : Type u} [BooleanAlgebra L] [WellFoundedLT L] {s : L} :
    rankOf s = atomCount L ↔ s = ⊤ := by
  rw [← rankOf_top, rankOf_eq_card_atomsBelow, rankOf_eq_card_atomsBelow]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsub : BooleanAlgebra.atomsBelow s ⊆ BooleanAlgebra.atomsBelow (⊤ : L) :=
    fun a _ ↦ BooleanAlgebra.mem_atomsBelow.mpr le_top
  exact BooleanAlgebra.atomsBelow_inj.mp (Finset.eq_of_subset_of_card_le hsub h.ge)

/-- `rankOf` is additive on disjoint joins under `WellFoundedLT`. -/
theorem rankOf_sup_of_disjoint {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {s t : L} (h : Disjoint s t) :
    rankOf (s ⊔ t) = rankOf s + rankOf t := by
  classical
  rw [rankOf_eq_card_atomsBelow, rankOf_eq_card_atomsBelow, rankOf_eq_card_atomsBelow,
    BooleanAlgebra.atomsBelow_sup]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a has hat ↦ ?_)
  rw [BooleanAlgebra.mem_atomsBelow] at has hat
  have hle : a.1 ≤ s ⊓ t := le_inf has hat
  rw [h.eq_bot] at hle
  exact a.2.ne_bot (le_bot_iff.mp hle)

/-- `rankOf` is monotone under `WellFoundedLT`. -/
theorem rankOf_mono {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {s t : L} (h : s ≤ t) :
    rankOf s ≤ rankOf t := by
  rw [rankOf_eq_card_atomsBelow, rankOf_eq_card_atomsBelow]
  exact Finset.card_le_card (BooleanAlgebra.atomsBelow_le_atomsBelow_iff.mpr h)

/-- `rankOf` is strictly monotone under `WellFoundedLT`. -/
theorem rankOf_lt_of_lt {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {s t : L} (h : s < t) :
    rankOf s < rankOf t := by
  have hdisj : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hsup : s ⊔ t \ s = t := sup_sdiff_cancel_right h.le
  have hne : t \ s ≠ ⊥ := fun heq ↦ not_le_of_gt h (sdiff_eq_bot_iff.mp heq)
  have hpos : 0 < rankOf (t \ s) :=
    Nat.pos_of_ne_zero fun hz ↦ hne (rankOf_eq_zero_iff.mp hz)
  rw [← hsup, rankOf_sup_of_disjoint hdisj]
  omega

/-- The standard `n`-atom Boolean universe `StdUniverse n` has `atomCount` equal to `n`. -/
@[simp, grind =]
theorem atomCount_stdUniverse (n : ℕ) : atomCount (StdUniverse.{u} n) = n := by
  rw [atomCount_def, Nat.card_congr (stdAtomEquiv.{u} n).symm, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private theorem rankOf_finset {α : Type u} [Fintype α] [DecidableEq α] (s : Finset α) :
    rankOf s = s.card := by
  rw [rankOf_def, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨((Finset.isAtom_iff).mp a.2.1).choose, by
        have h := ((Finset.isAtom_iff).mp a.2.1).choose_spec
        exact Finset.singleton_subset_iff.mp (h ▸ a.2.2)⟩
      invFun := fun x ↦ ⟨{x.1}, Finset.isAtom_singleton x.1,
        Finset.singleton_subset_iff.mpr x.2⟩
      left_inv := fun a ↦ Subtype.ext ((Finset.isAtom_iff).mp a.2.1).choose_spec.symm
      right_inv := fun x ↦ Subtype.ext (Finset.singleton_injective
        ((Finset.isAtom_iff).mp (Finset.isAtom_singleton x.1)).choose_spec.symm) }

/-- In `StdUniverse n`, the rank of any element `s` equals its cardinality `s.card`. -/
@[simp, grind =]
theorem rankOf_stdUniverse (n : ℕ) (s : StdUniverse.{u} n) : rankOf s = s.card :=
  rankOf_finset s

/-- For `l ≤ n`, the level-`l` element `stdLevelElem n l` has rank `l`. -/
theorem rankOf_stdLevelElem (n l : ℕ) (hl : l ≤ n) :
    rankOf (stdLevelElem.{u} n l) = l := by
  rw [rankOf_stdUniverse, card_stdLevelElem_of_le n l hl]

end AtomCountAndRank

/-! ### Boolean lattice isomorphism classification and level transitivity -/

section ClassificationAndTransitivity

/-- Order-isomorphic Boolean algebras have equal `atomCount`. -/
theorem OrderIso.atomCount_eq {L₁ : Type u} {L₂ : Type v}
    [BooleanAlgebra L₁] [BooleanAlgebra L₂] (e : L₁ ≃o L₂) :
    atomCount L₁ = atomCount L₂ :=
  Nat.card_congr (BooleanAlgebra.orderIsoAtomEquiv e)

/-- Order isomorphisms preserve `rankOf`. -/
@[simp, grind =]
theorem OrderIso.rankOf_apply {L₁ : Type u} {L₂ : Type v}
    [BooleanAlgebra L₁] [BooleanAlgebra L₂] (e : L₁ ≃o L₂) (s : L₁) :
    rankOf (e s) = rankOf s := by
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨e.symm a.1, (e.symm.isAtom_iff a.1).mpr a.2.1,
        e.symm_apply_le.mpr a.2.2⟩
      invFun := fun a ↦ ⟨e a.1, (e.isAtom_iff a.1).mpr a.2.1,
        e.map_rel_iff.mpr a.2.2⟩
      left_inv := fun a ↦ Subtype.ext (e.apply_symm_apply a.1)
      right_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1) }

private def finsetOrderIsoOfEquiv {α : Type u} {β : Type v}
    (e : α ≃ β) : Finset α ≃o Finset β where
  toFun s := s.map e.toEmbedding
  invFun t := t.map e.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp
  map_rel_iff' := Finset.map_subset_map

/-- Any finite Boolean algebra `L` is order-isomorphic to `StdUniverse.{v} (atomCount L)` in any
target universe `v`. -/
theorem exists_orderIso_stdUniverse_ulift (L : Type u) [BooleanAlgebra L] [Finite L] :
    Nonempty (StdUniverse.{v} (atomCount L) ≃o L) := by
  classical
  let _ : Fintype {a : L // IsAtom a} := Fintype.ofFinite {a : L // IsAtom a}
  have hcard : Fintype.card {a : L // IsAtom a} = atomCount L :=
    Nat.card_eq_fintype_card.symm
  let eAtom : {a : L // IsAtom a} ≃ Fin (atomCount L) := Fintype.equivFinOfCardEq hcard
  let σ : ULift.{v} (Fin (atomCount L)) ≃ {a : L // IsAtom a} := Equiv.ulift.trans eAtom.symm
  exact ⟨(finsetOrderIsoOfEquiv σ).trans (BooleanAlgebra.finsetAtomOrderIso L).symm⟩

/-- Any finite Boolean algebra `L` is order-isomorphic to `StdUniverse.{0} (atomCount L)`. -/
theorem exists_orderIso_stdUniverse (L : Type u) [BooleanAlgebra L] [Finite L] :
    Nonempty (StdUniverse.{0} (atomCount L) ≃o L) :=
  exists_orderIso_stdUniverse_ulift.{u, 0} L

/-- Any finite Boolean algebra `L : Type u` is order-isomorphic to `StdUniverse.{u} (atomCount L)`
in the same universe. -/
theorem exists_orderIso_stdUniverse_same (L : Type u) [BooleanAlgebra L] [Finite L] :
    Nonempty (StdUniverse.{u} (atomCount L) ≃o L) :=
  exists_orderIso_stdUniverse_ulift.{u, u} L

/-- For any element `s` in a finite Boolean algebra `L`, there exists an order isomorphism
`e : StdUniverse.{v} (atomCount L) ≃o L` mapping `stdLevelElem (atomCount L) (rankOf s)` to `s`. -/
theorem exists_orderIso_stdUniverse_map_stdLevelElem_ulift {L : Type u} [BooleanAlgebra L]
    [Finite L] (s : L) :
    ∃ e : StdUniverse.{v} (atomCount L) ≃o L,
      e (stdLevelElem.{v} (atomCount L) (rankOf s)) = s := by
  classical
  let _ : Fintype {a : L // IsAtom a} := Fintype.ofFinite {a : L // IsAtom a}
  let A : Finset {a : L // IsAtom a} := BooleanAlgebra.atomsBelow s
  let B : Finset {a : L // IsAtom a} := Finset.univ \ A
  have hA : A.card = rankOf s := (rankOf_eq_card_atomsBelow s).symm
  have hln : rankOf s ≤ atomCount L := rankOf_le_atomCount s
  have hAB : A.card + B.card = atomCount L := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A), Finset.card_univ,
      ← Nat.card_eq_fintype_card, atomCount_def]
  have hB : B.card = atomCount L - rankOf s := by omega
  let eA : A ≃ Fin (rankOf s) := Fintype.equivFinOfCardEq (by simp [hA])
  let eB : B ≃ Fin (atomCount L - rankOf s) := Fintype.equivFinOfCardEq (by simp [hB])
  let toFin : {a : L // IsAtom a} → Fin (atomCount L) := fun a ↦
    if ha : a ∈ A then ⟨(eA ⟨a, ha⟩).1, lt_of_lt_of_le (eA ⟨a, ha⟩).2 hln⟩
    else ⟨rankOf s + (eB ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1, by
      have hj := (eB ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).2
      omega⟩
  let ofFin : Fin (atomCount L) → {a : L // IsAtom a} := fun k ↦
    if hk : k.1 < rankOf s then (eA.symm ⟨k.1, hk⟩).1
    else (eB.symm ⟨k.1 - rankOf s, by omega⟩).1
  have hleft : Function.LeftInverse ofFin toFin := fun a ↦ by
    dsimp only [toFin, ofFin]
    split_ifs with ha hk1 hk2
    · exact (congrArg (fun x ↦ (eA.symm x).1) (Fin.ext rfl)).trans
        (congrArg Subtype.val (eA.symm_apply_apply ⟨a, ha⟩))
    · exact False.elim (hk1 (eA ⟨a, ha⟩).2)
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) hk2)
    · have hsub : rankOf s + (eB ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1 -
          rankOf s = (eB ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1 :=
        Nat.add_sub_cancel_left (rankOf s) _
      have hfin : (⟨rankOf s + (eB ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1 -
          rankOf s, by omega⟩ : Fin (atomCount L - rankOf s)) =
          eB ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩ :=
        Fin.ext hsub
      exact (congrArg (fun x ↦ (eB.symm x).1) hfin).trans
        (congrArg Subtype.val (eB.symm_apply_apply _))
  have hright : Function.RightInverse ofFin toFin := fun k ↦ by
    dsimp only [toFin, ofFin]
    split_ifs with hk ha ha'
    · exact Fin.ext (by dsimp only; exact congrArg Fin.val (eA.apply_symm_apply ⟨k.1, hk⟩))
    · exact False.elim (ha (eA.symm ⟨k.1, hk⟩).2)
    · exact False.elim ((Finset.mem_sdiff.mp (eB.symm ⟨k.1 - rankOf s, by omega⟩).2).2 ha')
    · have hval : (eB ⟨(eB.symm ⟨k.1 - rankOf s, by omega⟩).1,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha'⟩⟩).1 = k.1 - rankOf s :=
        congrArg Fin.val (eB.apply_symm_apply ⟨k.1 - rankOf s, by omega⟩)
      exact Fin.ext (by dsimp only; rw [hval]; exact Nat.add_sub_of_le (Nat.not_lt.mp hk))
  let τ : {a : L // IsAtom a} ≃ Fin (atomCount L) := ⟨toFin, ofFin, hleft, hright⟩
  have hτ_lt : ∀ a : {a : L // IsAtom a}, (τ a).1 < rankOf s ↔ a ∈ A := fun a ↦ by
    dsimp only [τ, Equiv.coe_fn_mk, toFin]
    split_ifs with ha
    · exact ⟨fun _ ↦ ha, fun _ ↦ (eA ⟨a, ha⟩).2⟩
    · exact ⟨fun hlt ↦ False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) hlt),
        fun hmem ↦ False.elim (ha hmem)⟩
  let σ : ULift.{v} (Fin (atomCount L)) ≃ {a : L // IsAtom a} := Equiv.ulift.trans τ.symm
  let e : StdUniverse.{v} (atomCount L) ≃o L :=
    (finsetOrderIsoOfEquiv σ).trans (BooleanAlgebra.finsetAtomOrderIso L).symm
  refine ⟨e, ?_⟩
  have hmap : finsetOrderIsoOfEquiv σ (stdLevelElem.{v} (atomCount L) (rankOf s)) = A := by
    ext a
    change a ∈ (stdLevelElem.{v} (atomCount L) (rankOf s)).map σ.toEmbedding ↔ a ∈ A
    rw [Finset.mem_map_equiv, mem_stdLevelElem]
    have hdown : (σ.symm a).down = τ a := rfl
    rw [hdown, hτ_lt]
  change (BooleanAlgebra.finsetAtomOrderIso L).symm
    (finsetOrderIsoOfEquiv σ (stdLevelElem.{v} (atomCount L) (rankOf s))) = s
  rw [hmap, BooleanAlgebra.finsetAtomOrderIso_symm_apply, BooleanAlgebra.sup_atomsBelow]

/-- For any element `s` in a finite Boolean algebra `L`, there exists an order isomorphism
`e : StdUniverse.{0} (atomCount L) ≃o L` mapping `stdLevelElem (atomCount L) (rankOf s)` to `s`. -/
theorem exists_orderIso_stdUniverse_map_stdLevelElem {L : Type u} [BooleanAlgebra L]
    [Finite L] (s : L) :
    ∃ e : StdUniverse.{0} (atomCount L) ≃o L,
      e (stdLevelElem.{0} (atomCount L) (rankOf s)) = s :=
  exists_orderIso_stdUniverse_map_stdLevelElem_ulift.{u, 0} s

private def stdUniverseOrderIsoOfEq {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    StdUniverse.{v} n₁ ≃o StdUniverse.{v} n₂ := by
  subst h
  exact OrderIso.refl _

/-- Two finite Boolean algebras with the same `atomCount` are order-isomorphic. -/
theorem exists_orderIso_of_atomCount_eq {L₁ : Type u} {L₂ : Type v}
    [BooleanAlgebra L₁] [Finite L₁] [BooleanAlgebra L₂] [Finite L₂]
    (h : atomCount L₁ = atomCount L₂) : Nonempty (L₁ ≃o L₂) := by
  obtain ⟨e₁⟩ := exists_orderIso_stdUniverse L₁
  obtain ⟨e₂⟩ := exists_orderIso_stdUniverse L₂
  exact ⟨e₁.symm.trans ((stdUniverseOrderIsoOfEq.{0} h).trans e₂)⟩

/-- Any two elements of the same rank in a finite Boolean algebra `L` are mapped to one another
by a Boolean lattice automorphism `φ : L ≃o L`. -/
theorem exists_aut_map_of_rankOf_eq {L : Type u} [BooleanAlgebra L] [Finite L]
    {s₁ s₂ : L} (h : rankOf s₁ = rankOf s₂) :
    ∃ φ : L ≃o L, φ s₁ = s₂ := by
  obtain ⟨e₁, he₁⟩ := exists_orderIso_stdUniverse_map_stdLevelElem s₁
  obtain ⟨e₂, he₂⟩ := exists_orderIso_stdUniverse_map_stdLevelElem s₂
  refine ⟨e₁.symm.trans e₂, ?_⟩
  change e₂ (e₁.symm s₁) = s₂
  have h1 : e₁.symm s₁ = stdLevelElem.{0} (atomCount L) (rankOf s₁) :=
    e₁.symm_apply_eq.mpr he₁.symm
  rw [h1, h, he₂]

end ClassificationAndTransitivity

/-! ### Syntactic sub-universes and relative universes -/

section SyntacticSubuniverses

/-- A syntactic sub-universe of a Boolean algebra `L`: a subset `carrier ⊆ L` containing `⊥`,
closed under the ambient `⊔` and `⊓`, with a local top element `topElem ∈ carrier` bounding
`carrier` above and closed under relative complement `x ↦ topElem \ x`. -/
@[ext]
structure SyntacticSubuniverse (L : Type u) [BooleanAlgebra L] where
  /-- The underlying set of statements of the sub-universe. -/
  carrier : Set L
  /-- The bottom statement `⊥` belongs to the sub-universe. -/
  bot_mem' : ⊥ ∈ carrier
  /-- The sub-universe is closed under ambient disjunction `⊔`. -/
  sup_mem' : ∀ {x y : L}, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  /-- The sub-universe is closed under ambient conjunction `⊓`. -/
  inf_mem' : ∀ {x y : L}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier
  /-- The local top element of the sub-universe. -/
  topElem : L
  /-- The local top element belongs to the sub-universe. -/
  top_mem' : topElem ∈ carrier
  /-- Every element of the sub-universe lies below `topElem`. -/
  le_top' : ∀ {x : L}, x ∈ carrier → x ≤ topElem
  /-- The sub-universe is closed under relative complement `x ↦ topElem \ x`. -/
  relCompl_mem' : ∀ {x : L}, x ∈ carrier → topElem \ x ∈ carrier

/-- In any Boolean algebra `L`, the relative complement `t \ s` coincides with `(tᶜ ⊔ s)ᶜ`. -/
theorem relCompl_eq_compl_compl_sup {L : Type u} [BooleanAlgebra L] (t s : L) :
    t \ s = (tᶜ ⊔ s)ᶜ := by
  rw [compl_sup, compl_compl, sdiff_eq]

namespace SyntacticSubuniverse

variable {L : Type u} [BooleanAlgebra L]

/-- Two syntactic sub-universes with equal underlying sets are equal. -/
theorem ext_carrier {S₁ S₂ : SyntacticSubuniverse L} (h : S₁.carrier = S₂.carrier) :
    S₁ = S₂ := by
  have htop : S₁.topElem = S₂.topElem :=
    le_antisymm (S₂.le_top' (h ▸ S₁.top_mem')) (S₁.le_top' (h.symm ▸ S₂.top_mem'))
  exact SyntacticSubuniverse.ext h htop

instance instSetLike : SetLike (SyntacticSubuniverse L) L where
  coe := SyntacticSubuniverse.carrier
  coe_injective _ _ h := ext_carrier h

@[simp]
lemma mem_carrier {S : SyntacticSubuniverse L} {x : L} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

@[simp]
theorem bot_mem (S : SyntacticSubuniverse L) : ⊥ ∈ S := S.bot_mem'

@[simp]
theorem topElem_mem (S : SyntacticSubuniverse L) : S.topElem ∈ S := S.top_mem'

theorem sup_mem {S : SyntacticSubuniverse L} {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊔ y ∈ S :=
  S.sup_mem' hx hy

theorem inf_mem {S : SyntacticSubuniverse L} {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊓ y ∈ S :=
  S.inf_mem' hx hy

theorem le_topElem {S : SyntacticSubuniverse L} {x : L} (hx : x ∈ S) : x ≤ S.topElem :=
  S.le_top' hx

theorem relCompl_mem {S : SyntacticSubuniverse L} {x : L} (hx : x ∈ S) :
    S.topElem \ x ∈ S :=
  S.relCompl_mem' hx

theorem sdiff_mem {S : SyntacticSubuniverse L} {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    x \ y ∈ S := by
  have heq : x \ y = x ⊓ (S.topElem \ y) := by
    rw [sdiff_eq, sdiff_eq, ← inf_assoc, inf_eq_left.mpr (S.le_top' hx)]
  rw [heq]
  exact S.inf_mem' hx (S.relCompl_mem' hy)

theorem himp_mem {S : SyntacticSubuniverse L} {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    y ⊔ (S.topElem \ x) ∈ S :=
  S.sup_mem' hy (S.relCompl_mem' hx)

/-- Every syntactic sub-universe `S` of a Boolean algebra `L` carries a canonical `BooleanAlgebra`
structure with inherited `≤`, `⊔`, `⊓`, bottom `⊥`, top `S.topElem`, and complement
`x ↦ S.topElem \ x`. -/
instance instBooleanAlgebra (S : SyntacticSubuniverse L) : BooleanAlgebra S where
  le x y := (x : L) ≤ y
  lt x y := (x : L) < y
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.1 ⊔ y.1, S.sup_mem' x.2 y.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf x y := ⟨x.1 ⊓ y.1, S.inf_mem' x.2 y.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨S.topElem, S.top_mem'⟩
  le_top x := S.le_top' x.2
  bot := ⟨⊥, S.bot_mem'⟩
  bot_le _ := _root_.bot_le
  compl x := ⟨S.topElem \ x.1, S.relCompl_mem' x.2⟩
  sdiff x y := ⟨x.1 \ y.1, S.sdiff_mem x.2 y.2⟩
  himp x y := ⟨y.1 ⊔ (S.topElem \ x.1), S.himp_mem x.2 y.2⟩
  inf_compl_le_bot x := Subtype.mk_le_mk.mpr <| by
    have hx : S.topElem ⊓ x.1 = x.1 := inf_eq_right.mpr (S.le_top' x.2)
    exact (congrArg (· ⊓ (S.topElem \ x.1)) hx.symm).trans_le (inf_inf_sdiff S.topElem x.1).le
  top_le_sup_compl x := Subtype.mk_le_mk.mpr <| by
    have hx : S.topElem ⊓ x.1 = x.1 := inf_eq_right.mpr (S.le_top' x.2)
    exact (sup_inf_sdiff S.topElem x.1).symm.trans_le
      (congrArg (· ⊔ (S.topElem \ x.1)) hx).le
  sdiff_eq x y := Subtype.ext <| by
    change x.1 \ y.1 = x.1 ⊓ (S.topElem \ y.1)
    rw [sdiff_eq, sdiff_eq, ← inf_assoc, inf_eq_left.mpr (S.le_top' x.2)]
  himp_eq _ _ := rfl

@[simp, norm_cast]
theorem val_bot {S : SyntacticSubuniverse L} : ((⊥ : S) : L) = ⊥ := rfl

@[simp, norm_cast]
theorem val_top {S : SyntacticSubuniverse L} : ((⊤ : S) : L) = S.topElem := rfl

@[simp, norm_cast, grind =]
theorem val_sup {S : SyntacticSubuniverse L} (x y : S) : ((x ⊔ y : S) : L) = x.1 ⊔ y.1 := rfl

@[simp, norm_cast, grind =]
theorem val_inf {S : SyntacticSubuniverse L} (x y : S) : ((x ⊓ y : S) : L) = x.1 ⊓ y.1 := rfl

@[simp, norm_cast, grind =]
theorem val_compl {S : SyntacticSubuniverse L} (x : S) :
    ((xᶜ : S) : L) = S.topElem \ x.1 := rfl

@[simp, norm_cast, grind =]
theorem val_sdiff {S : SyntacticSubuniverse L} (x y : S) : ((x \ y : S) : L) = x.1 \ y.1 := rfl

@[simp, norm_cast, grind =]
theorem val_himp {S : SyntacticSubuniverse L} (x y : S) :
    ((x ⇨ y : S) : L) = y.1 ⊔ (S.topElem \ x.1) := rfl

/-- The relative complement in `S` agrees with the De Morgan formula `(S.topElemᶜ ⊔ x.1)ᶜ`. -/
theorem val_compl_eq_compl_compl_sup {S : SyntacticSubuniverse L} (x : S) :
    ((xᶜ : S) : L) = (S.topElemᶜ ⊔ x.1)ᶜ :=
  relCompl_eq_compl_compl_sup S.topElem x.1

theorem mk_le_mk {S : SyntacticSubuniverse L} {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ ↔ x ≤ y := Iff.rfl

theorem mk_lt_mk {S : SyntacticSubuniverse L} {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    (⟨x, hx⟩ : S) < ⟨y, hy⟩ ↔ x < y := Iff.rfl

instance instFinite [Finite L] (S : SyntacticSubuniverse L) : Finite S := Subtype.finite

end SyntacticSubuniverse

/-- A subset `S : Set L` is the carrier of a `SyntacticSubuniverse L` if and only if `⊥ ∈ S`,
`S` is closed under ambient `⊔` and `⊓`, and there exist `t ∈ S` and `neg : S → S` making `S` a
Boolean lattice with inherited `≤`, bottom `⟨⊥, _⟩`, top `⟨t, _⟩`, and complement `neg`. -/
theorem exists_syntacticSubuniverse_iff {L : Type u} [BooleanAlgebra L] (S : Set L) :
    (∃ U : SyntacticSubuniverse L, (U : Set L) = S) ↔
      ∃ (hbot : ⊥ ∈ S),
        (∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) ∧
        ∃ (t : L) (ht : t ∈ S) (neg : S → S) (inst : BooleanAlgebra S),
          (∀ x y : S, @LE.le S inst.toLE x y ↔ (x : L) ≤ y) ∧
          (@Bot.bot S inst.toBot) = ⟨⊥, hbot⟩ ∧
          (@Top.top S inst.toTop) = ⟨t, ht⟩ ∧
          (∀ x y : S, ((@Max.max S inst.toMax x y : S) : L) = (x : L) ⊔ y) ∧
          (∀ x y : S, ((@Min.min S inst.toMin x y : S) : L) = (x : L) ⊓ y) ∧
          (∀ x : S, (@Compl.compl S inst.toCompl x : S) = neg x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, rfl⟩
    exact ⟨U.bot_mem', fun _ hx _ hy ↦ U.sup_mem' hx hy, fun _ hx _ hy ↦ U.inf_mem' hx hy,
      U.topElem, U.top_mem', fun x : U ↦ (xᶜ : U), SyntacticSubuniverse.instBooleanAlgebra U,
      fun _ _ ↦ Iff.rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨hbot, hsup, hinf, t, ht, neg, instBA, hle, hbot_eq, htop_eq, hsup_eq, hinf_eq, _⟩
    refine ⟨{
      carrier := S
      bot_mem' := hbot
      sup_mem' := fun hx hy ↦ hsup _ hx _ hy
      inf_mem' := fun hx hy ↦ hinf _ hx _ hy
      topElem := t
      top_mem' := ht
      le_top' := fun {x} hx ↦
        ((hle ⟨x, hx⟩ (@Top.top S instBA.toTop)).mp (instBA.le_top ⟨x, hx⟩)).trans_eq
          (congrArg Subtype.val htop_eq)
      relCompl_mem' := fun {x} hx ↦ by
        let x' : S := ⟨x, hx⟩
        let y' : S := @Compl.compl S instBA.toCompl x'
        have hinf_bot : @Min.min S instBA.toMin x' y' = @Bot.bot S instBA.toBot :=
          instBA.le_antisymm _ _ (instBA.inf_compl_le_bot x') (instBA.bot_le _)
        have hsup_top : @Max.max S instBA.toMax x' y' = @Top.top S instBA.toTop :=
          instBA.le_antisymm _ _ (instBA.le_top _) (instBA.top_le_sup_compl x')
        have h1 : x ⊓ y'.1 = ⊥ :=
          (hinf_eq x' y').symm.trans
            ((congrArg Subtype.val hinf_bot).trans (congrArg Subtype.val hbot_eq))
        have h2 : x ⊔ y'.1 = t :=
          (hsup_eq x' y').symm.trans
            ((congrArg Subtype.val hsup_top).trans (congrArg Subtype.val htop_eq))
        have hdisj : Disjoint x y'.1 := disjoint_iff.mpr h1
        have hrel : t \ x = y'.1 := hdisj.sdiff_eq_of_sup_eq h2
        exact hrel ▸ y'.2
    }, rfl⟩

namespace SyntacticSubuniverse

variable {L : Type u} [BooleanAlgebra L]

/-- Every `BooleanSubalgebra L` defines a syntactic sub-universe with `topElem = ⊤`. -/
@[expose]
def ofBooleanSubalgebra (B : BooleanSubalgebra L) : SyntacticSubuniverse L where
  carrier := B
  bot_mem' := B.bot_mem
  sup_mem' hx hy := B.sup_mem hx hy
  inf_mem' hx hy := B.inf_mem hx hy
  topElem := ⊤
  top_mem' := B.top_mem
  le_top' _ := le_top
  relCompl_mem' hx := B.sdiff_mem B.top_mem hx

@[simp, grind =]
theorem coe_ofBooleanSubalgebra (B : BooleanSubalgebra L) :
    (ofBooleanSubalgebra B : Set L) = B := rfl

@[simp, grind =]
theorem topElem_ofBooleanSubalgebra (B : BooleanSubalgebra L) :
    (ofBooleanSubalgebra B).topElem = ⊤ := rfl

/-- The canonical order isomorphism between `ofBooleanSubalgebra B` and `B`. -/
@[expose]
def ofBooleanSubalgebraOrderIso (B : BooleanSubalgebra L) :
    ofBooleanSubalgebra B ≃o B where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The relative universe at `t : L`, given by the principal ideal `↓ t = {s : L | s ⊓ t = s}`
with top element `t` and relative complement `s ↦ t \ s`. -/
@[expose]
def relativeUniverse (t : L) : SyntacticSubuniverse L where
  carrier := {s : L | s ⊓ t = s}
  bot_mem' := by exact bot_inf_eq t
  sup_mem' {x y} hx hy := by
    change (x ⊔ y) ⊓ t = x ⊔ y
    rw [inf_sup_right, hx, hy]
  inf_mem' {x y} hx hy := by
    change (x ⊓ y) ⊓ t = x ⊓ y
    rw [inf_assoc, hy]
  topElem := t
  top_mem' := by exact inf_idem t
  le_top' {x} hx := by exact inf_eq_left.mp hx
  relCompl_mem' {x} _ := by
    change (t \ x) ⊓ t = t \ x
    exact inf_eq_left.mpr sdiff_le

lemma mem_relativeUniverse_iff (t s : L) : s ∈ relativeUniverse t ↔ s ⊓ t = s := Iff.rfl

@[simp, grind =]
theorem mem_relativeUniverse_iff_le (t s : L) : s ∈ relativeUniverse t ↔ s ≤ t := inf_eq_left

@[simp, grind =]
theorem coe_relativeUniverse (t : L) : (relativeUniverse t : Set L) = Set.Iic t := by
  ext s
  simp

@[simp, grind =]
theorem topElem_relativeUniverse (t : L) : (relativeUniverse t).topElem = t := rfl

/-- Canonical order isomorphism between `SyntacticSubuniverse.relativeUniverse t` and the
principal lower interval `Set.Iic t`. -/
@[expose]
def relativeUniverseOrderIso (t : L) : relativeUniverse t ≃o Set.Iic t where
  toFun x := ⟨x.1, inf_eq_left.mp x.2⟩
  invFun x := ⟨x.1, inf_eq_left.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem relativeUniverseOrderIso_apply (t : L) (x : relativeUniverse t) :
    relativeUniverseOrderIso t x = ⟨x.1, inf_eq_left.mp x.2⟩ := rfl

@[simp, grind =]
theorem relativeUniverseOrderIso_symm_apply (t : L) (x : Set.Iic t) :
    (relativeUniverseOrderIso t).symm x = ⟨x.1, inf_eq_left.mpr x.2⟩ := rfl

/-- An element of `relativeUniverse t` is an atom in `relativeUniverse t` if and only if its
underlying element is an atom in `L`. -/
theorem isAtom_coe_relativeUniverse {t : L} (a : relativeUniverse t) :
    IsAtom a ↔ IsAtom a.1 := by
  refine ⟨fun ha ↦ ⟨fun hbot ↦ ha.1 (Subtype.ext hbot), fun b hba ↦ ?_⟩,
    fun ha ↦ ⟨fun hbot ↦ ha.1 (congrArg Subtype.val hbot), fun b hba ↦ ?_⟩⟩
  · have hbt : b ≤ t := hba.le.trans (inf_eq_left.mp a.2)
    have hlt : (⟨b, inf_eq_left.mpr hbt⟩ : relativeUniverse t) < a := hba
    exact congrArg Subtype.val (ha.2 ⟨b, inf_eq_left.mpr hbt⟩ hlt)
  · exact Subtype.ext (ha.2 b.1 hba)

/-- The number of atoms in `relativeUniverse t` equals `rankOf t`. -/
@[simp]
theorem atomCount_relativeUniverse (t : L) : atomCount (relativeUniverse t) = rankOf t := by
  rw [atomCount_def, rankOf_def]
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨a.1.1, (isAtom_coe_relativeUniverse a.1).mp a.2, inf_eq_left.mp a.1.2⟩
      invFun := fun a ↦ ⟨⟨a.1, inf_eq_left.mpr a.2.2⟩,
        (isAtom_coe_relativeUniverse ⟨a.1, inf_eq_left.mpr a.2.2⟩).mpr a.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The four-element syntactic sub-universe `{⊥, a, b, a ⊔ b}` generated by a disjoint pair
`hab : Disjoint a b`. -/
@[expose]
def ofPairDisjoint {a b : L} (hab : Disjoint a b) : SyntacticSubuniverse L where
  carrier := {⊥, a, b, a ⊔ b}
  bot_mem' := by simp
  sup_mem' {x y} hx hy := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      rw [hx, hy] <;> simp [sup_comm]
  inf_mem' {x y} hx hy := by
    have hab' : a ⊓ b = ⊥ := hab.eq_bot
    have hba' : b ⊓ a = ⊥ := hab.symm.eq_bot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      rw [hx, hy] <;> simp [hab', hba']
  topElem := a ⊔ b
  top_mem' := by simp
  le_top' {x} hx := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx | hx
    · rw [hx]; exact bot_le
    · rw [hx]; exact le_sup_left
    · rw [hx]; exact le_sup_right
    · rw [hx]
  relCompl_mem' {x} hx := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · simp
    · rw [hab.sdiff_eq_of_sup_eq rfl]
      simp
    · rw [hab.symm.sdiff_eq_of_sup_eq (sup_comm b a)]
      simp
    · simp

@[simp, grind =]
theorem coe_ofPairDisjoint {a b : L} (hab : Disjoint a b) :
    (ofPairDisjoint hab : Set L) = {⊥, a, b, a ⊔ b} := rfl

@[simp, grind =]
theorem topElem_ofPairDisjoint {a b : L} (hab : Disjoint a b) :
    (ofPairDisjoint hab).topElem = a ⊔ b := rfl

@[simp]
theorem left_mem_ofPairDisjoint {a b : L} (hab : Disjoint a b) : a ∈ ofPairDisjoint hab := by
  change a ∈ ({⊥, a, b, a ⊔ b} : Set L)
  simp

@[simp]
theorem right_mem_ofPairDisjoint {a b : L} (hab : Disjoint a b) : b ∈ ofPairDisjoint hab := by
  change b ∈ ({⊥, a, b, a ⊔ b} : Set L)
  simp

@[simp]
theorem sup_mem_ofPairDisjoint {a b : L} (hab : Disjoint a b) :
    a ⊔ b ∈ ofPairDisjoint hab := by
  change a ⊔ b ∈ ({⊥, a, b, a ⊔ b} : Set L)
  simp

private theorem mem_sup_finset_iff_of_pairwise_disjoint {n : ℕ} {a : Fin n → L}
    (ha : ∀ i, a i ≠ ⊥) (hdisj : Pairwise (Function.onFun Disjoint a))
    (S : Finset (Fin n)) (i : Fin n) :
    a i ≤ S.sup a ↔ i ∈ S := by
  classical
  refine ⟨fun hle ↦ ?_, fun hi ↦ Finset.le_sup hi⟩
  by_contra hi
  have hbot : S.sup (fun j ↦ a i ⊓ a j) = ⊥ := by
    rw [Finset.sup_eq_bot_iff]
    intro j hj
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    exact (hdisj hij).eq_bot
  have hle' : a i = ⊥ := by
    calc
      a i = a i ⊓ S.sup a := (inf_eq_left.mpr hle).symm
      _ = S.sup (fun j ↦ a i ⊓ a j) := Finset.sup_inf_distrib_left S a (a i)
      _ = ⊥ := hbot
  exact ha i hle'

private theorem mem_range_sup_iff_of_pairwise_disjoint {n : ℕ} {a : Fin n → L}
    (ha : ∀ i, a i ≠ ⊥) (hdisj : Pairwise (Function.onFun Disjoint a)) (x : L) :
    x ∈ Set.range (fun S : Finset (Fin n) ↦ S.sup a) ↔
      ∃ S : Finset (Fin n), S.sup a = x ∧ ∀ i, a i ≤ x ↔ i ∈ S := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S, rfl, mem_sup_finset_iff_of_pairwise_disjoint ha hdisj S⟩
  · rintro ⟨S, hS, _⟩
    exact ⟨S, hS⟩

private theorem sup_finset_le_iff_of_pairwise_disjoint {n : ℕ} {a : Fin n → L}
    (ha : ∀ i, a i ≠ ⊥) (hdisj : Pairwise (Function.onFun Disjoint a))
    (S T : Finset (Fin n)) :
    S.sup a ≤ T.sup a ↔ S ⊆ T := by
  refine ⟨fun hle i hi ↦ ?_, fun hsub ↦ Finset.sup_mono hsub⟩
  exact (mem_sup_finset_iff_of_pairwise_disjoint ha hdisj T i).mp
    ((Finset.le_sup hi).trans hle)

private theorem sup_finset_injective_of_pairwise_disjoint {n : ℕ} {a : Fin n → L}
    (ha : ∀ i, a i ≠ ⊥) (hdisj : Pairwise (Function.onFun Disjoint a)) :
    Function.Injective (fun S : Finset (Fin n) ↦ S.sup a) :=
  fun _ _ h ↦ Finset.Subset.antisymm
    ((sup_finset_le_iff_of_pairwise_disjoint ha hdisj _ _).mp h.le)
    ((sup_finset_le_iff_of_pairwise_disjoint ha hdisj _ _).mp h.ge)

private theorem sup_finset_inter_of_pairwise_disjoint {n : ℕ} {a : Fin n → L}
    (hdisj : Pairwise (Function.onFun Disjoint a)) (S T : Finset (Fin n)) :
    (S ∩ T).sup a = S.sup a ⊓ T.sup a := by
  classical
  refine le_antisymm
    (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ?_
  rw [Finset.sup_inf_distrib_left]
  refine Finset.sup_le fun j hjT ↦ ?_
  rw [Finset.sup_inf_distrib_right]
  refine Finset.sup_le fun i hiS ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [inf_idem]
    exact Finset.le_sup (Finset.mem_inter.mpr ⟨hiS, hjT⟩)
  · exact ((hdisj hij).eq_bot).trans_le bot_le

/-- The syntactic sub-universe generated by a finite family `a : Fin n → L` of pairwise disjoint
non-bottom elements, with carrier `{S.sup a | S : Finset (Fin n)}` and top element
`Finset.univ.sup a`. -/
@[expose]
def ofFinsetAtoms {n : ℕ} (a : Fin n → L) (ha : ∀ i, a i ≠ ⊥)
    (hdisj : Pairwise (Function.onFun Disjoint a)) : SyntacticSubuniverse L where
  carrier := Set.range (fun S : Finset (Fin n) ↦ S.sup a)
  bot_mem' := by exact ⟨∅, Finset.sup_empty⟩
  sup_mem' {x y} hx hy := by
    classical
    rcases hx with ⟨S, rfl⟩
    rcases hy with ⟨T, rfl⟩
    exact ⟨S ∪ T, Finset.sup_union⟩
  inf_mem' {x y} hx hy := by
    rcases hx with ⟨S, rfl⟩
    rcases hy with ⟨T, rfl⟩
    exact ⟨S ∩ T, sup_finset_inter_of_pairwise_disjoint hdisj S T⟩
  topElem := Finset.univ.sup a
  top_mem' := by exact ⟨Finset.univ, rfl⟩
  le_top' {x} hx := by
    rcases hx with ⟨S, rfl⟩
    exact Finset.sup_mono (Finset.subset_univ S)
  relCompl_mem' {x} hx := by
    classical
    obtain ⟨S, rfl, _⟩ := (mem_range_sup_iff_of_pairwise_disjoint ha hdisj x).mp hx
    refine ⟨Finset.univ \ S, ?_⟩
    have hunion : S.sup a ⊔ (Finset.univ \ S).sup a = Finset.univ.sup a := by
      rw [← Finset.sup_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hdisjST : Disjoint (S.sup a) ((Finset.univ \ S).sup a) := by
      rw [disjoint_iff, ← sup_finset_inter_of_pairwise_disjoint hdisj,
        Finset.inter_sdiff_self, Finset.sup_empty]
    exact (hdisjST.sdiff_eq_of_sup_eq hunion).symm

@[simp, grind =]
theorem coe_ofFinsetAtoms {n : ℕ} (a : Fin n → L) (ha : ∀ i, a i ≠ ⊥)
    (hdisj : Pairwise (Function.onFun Disjoint a)) :
    (ofFinsetAtoms a ha hdisj : Set L) = Set.range (fun S : Finset (Fin n) ↦ S.sup a) := rfl

@[simp, grind =]
theorem topElem_ofFinsetAtoms {n : ℕ} (a : Fin n → L) (ha : ∀ i, a i ≠ ⊥)
    (hdisj : Pairwise (Function.onFun Disjoint a)) :
    (ofFinsetAtoms a ha hdisj).topElem = Finset.univ.sup a := rfl

/-- Explicit order isomorphism `StdUniverse.{0} n ≃o ofFinsetAtoms a ha hdisj` mapping each
subset `S : StdUniverse.{0} n` to the join of the corresponding elements `a i.down`. -/
@[expose]
noncomputable def ofFinsetAtomsOrderIso {n : ℕ} (a : Fin n → L) (ha : ∀ i, a i ≠ ⊥)
    (hdisj : Pairwise (Function.onFun Disjoint a)) :
    StdUniverse.{0} n ≃o ofFinsetAtoms a ha hdisj where
  toFun S := ⟨S.sup (fun i ↦ a i.down),
    ⟨S.map Equiv.ulift.toEmbedding, by dsimp only; rw [Finset.sup_map]; rfl⟩⟩
  invFun y :=
    have hy : ∃ S : Finset (Fin n), S.sup a = y.1 := y.2
    hy.choose.map Equiv.ulift.symm.toEmbedding
  left_inv S := by
    have hy : ∃ T : Finset (Fin n), T.sup a = S.sup (fun i ↦ a i.down) :=
      ⟨S.map Equiv.ulift.toEmbedding, by rw [Finset.sup_map]; rfl⟩
    have hspec : hy.choose.sup a = S.sup (fun i ↦ a i.down) := hy.choose_spec
    have hmap : S.sup (fun i ↦ a i.down) = (S.map Equiv.ulift.toEmbedding).sup a := by
      rw [Finset.sup_map]; rfl
    have heq := sup_finset_injective_of_pairwise_disjoint ha hdisj (hspec.trans hmap)
    ext ⟨i⟩
    simp [heq]
  right_inv y := Subtype.ext <| by
    have hy : ∃ T : Finset (Fin n), T.sup a = y.1 := y.2
    dsimp only
    rw [Finset.sup_map]
    exact hy.choose_spec
  map_rel_iff' {S₁ S₂} := by
    change S₁.sup (fun i ↦ a i.down) ≤ S₂.sup (fun i ↦ a i.down) ↔ S₁ ≤ S₂
    have h1 : S₁.sup (fun i ↦ a i.down) = (S₁.map Equiv.ulift.toEmbedding).sup a := by
      rw [Finset.sup_map]; rfl
    have h2 : S₂.sup (fun i ↦ a i.down) = (S₂.map Equiv.ulift.toEmbedding).sup a := by
      rw [Finset.sup_map]; rfl
    rw [h1, h2, sup_finset_le_iff_of_pairwise_disjoint ha hdisj]
    exact Finset.map_subset_map

@[simp, grind =]
theorem coe_ofFinsetAtomsOrderIso_apply {n : ℕ} (a : Fin n → L) (ha : ∀ i, a i ≠ ⊥)
    (hdisj : Pairwise (Function.onFun Disjoint a)) (S : StdUniverse.{0} n) :
    (ofFinsetAtomsOrderIso a ha hdisj S : L) = S.sup (fun i ↦ a i.down) := rfl

theorem coe_ofFinsetAtomsOrderIso_stdAtom {n : ℕ} (a : Fin n → L) (ha : ∀ i, a i ≠ ⊥)
    (hdisj : Pairwise (Function.onFun Disjoint a)) (i : Fin n) :
    (ofFinsetAtomsOrderIso a ha hdisj (stdAtom.{0} n i) : L) = a i := by
  simp [stdAtom_def]

/-- The syntactic sub-universe generated by `n` pairwise disjoint non-bottom elements has
`atomCount` equal to `n`. -/
@[simp]
theorem atomCount_ofFinsetAtoms {n : ℕ} (a : Fin n → L) (ha : ∀ i, a i ≠ ⊥)
    (hdisj : Pairwise (Function.onFun Disjoint a)) :
    atomCount (ofFinsetAtoms a ha hdisj) = n :=
  (OrderIso.atomCount_eq (ofFinsetAtomsOrderIso a ha hdisj)).symm.trans (atomCount_stdUniverse n)

/-- Explicit order isomorphism `StdUniverse.{0} 2 ≃o ofPairDisjoint hab` for two disjoint
non-bottom elements `a, b : L`, mapping `{0} ↦ a`, `{1} ↦ b`, and `{0, 1} ↦ a ⊔ b`. -/
@[expose]
noncomputable def ofPairDisjointOrderIso {a b : L} (hab : Disjoint a b)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) : StdUniverse.{0} 2 ≃o ofPairDisjoint hab :=
  (ofFinsetAtomsOrderIso (fun i : Fin 2 ↦ if i = 0 then a else b)
    (fun i ↦ by fin_cases i <;> simp [ha, hb])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · simpa [Function.onFun] using hab
      · simpa [Function.onFun] using hab.symm
      · exact False.elim (hij rfl))).trans
    { toFun := fun x ↦ ⟨x.1, by
        rcases x.2 with ⟨S, hS⟩
        dsimp only at hS
        rw [← hS]
        change S.sup (fun i : Fin 2 ↦ if i = 0 then a else b) ∈ ({⊥, a, b, a ⊔ b} : Set L)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
        · have hS' : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
          rw [hS']; simp
        · have hS' : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
          rw [hS']; simp
        · have hS' : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
          rw [hS']; simp
        · have hS' : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
          rw [hS']; simp⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ ({⊥, a, b, a ⊔ b} : Set L) := x.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx | hx
        · exact ⟨∅, by simp [hx]⟩
        · exact ⟨{0}, by simp [hx]⟩
        · exact ⟨{1}, by simp [hx]⟩
        · exact ⟨{0, 1}, by simp [hx]⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

@[simp, grind =]
theorem coe_ofPairDisjointOrderIso_apply {a b : L} (hab : Disjoint a b)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (S : StdUniverse.{0} 2) :
    (ofPairDisjointOrderIso hab ha hb S : L) =
      S.sup (fun i ↦ if i.down = 0 then a else b) := rfl

theorem coe_ofPairDisjointOrderIso_zero {a b : L} (hab : Disjoint a b)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (ofPairDisjointOrderIso hab ha hb (stdAtom.{0} 2 0) : L) = a := by
  rw [coe_ofPairDisjointOrderIso_apply, stdAtom_def, Finset.sup_singleton]
  rfl

theorem coe_ofPairDisjointOrderIso_one {a b : L} (hab : Disjoint a b)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (ofPairDisjointOrderIso hab ha hb (stdAtom.{0} 2 1) : L) = b := by
  rw [coe_ofPairDisjointOrderIso_apply, stdAtom_def, Finset.sup_singleton]
  rfl

theorem coe_ofPairDisjointOrderIso_sup {a b : L} (hab : Disjoint a b)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (ofPairDisjointOrderIso hab ha hb (stdAtom.{0} 2 0 ⊔ stdAtom.{0} 2 1) : L) = a ⊔ b := by
  rw [map_sup, val_sup, coe_ofPairDisjointOrderIso_zero, coe_ofPairDisjointOrderIso_one]

/-- The four-element syntactic sub-universe generated by two disjoint non-bottom elements has
`atomCount` equal to `2`. -/
@[simp]
theorem atomCount_ofPairDisjoint {a b : L} (hab : Disjoint a b) (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    atomCount (ofPairDisjoint hab) = 2 :=
  (OrderIso.atomCount_eq (ofPairDisjointOrderIso hab ha hb)).symm.trans (atomCount_stdUniverse 2)

/-- Pushforward of a syntactic sub-universe `U` of `S` along the subtype embedding `S → L`. -/
@[expose]
def mapSubtype {S : SyntacticSubuniverse L} (U : SyntacticSubuniverse S) :
    SyntacticSubuniverse L where
  carrier := Subtype.val '' (U : Set S)
  bot_mem' := ⟨⊥, U.bot_mem', rfl⟩
  sup_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x ⊔ y, U.sup_mem' hx hy, rfl⟩
  inf_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x ⊓ y, U.inf_mem' hx hy, rfl⟩
  topElem := U.topElem.1
  top_mem' := ⟨U.topElem, U.top_mem', rfl⟩
  le_top' := by
    rintro _ ⟨x, hx, rfl⟩
    exact U.le_top' hx
  relCompl_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨U.topElem \ x, U.relCompl_mem' hx, rfl⟩

/-- Canonical order isomorphism between `U : SyntacticSubuniverse S` and `mapSubtype U`. -/
@[expose]
noncomputable def mapSubtypeOrderIso {S : SyntacticSubuniverse L} (U : SyntacticSubuniverse S) :
    U ≃o mapSubtype U where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    have hy : ∃ x : S, x ∈ U ∧ x.1 = y.1 := y.2
    ⟨hy.choose, hy.choose_spec.1⟩
  left_inv x := Subtype.ext <| Subtype.ext <|
    (⟨x.1, x.2, rfl⟩ : ∃ z : S, z ∈ U ∧ z.1 = x.1.1).choose_spec.2
  right_inv y := Subtype.ext <|
    (y.2 : ∃ z : S, z ∈ U ∧ z.1 = y.1).choose_spec.2
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem coe_mapSubtypeOrderIso_apply {S : SyntacticSubuniverse L} (U : SyntacticSubuniverse S)
    (x : U) : (mapSubtypeOrderIso U x : L) = x.1.1 := rfl

end SyntacticSubuniverse

end SyntacticSubuniverses

/-! ### Four-atom two-experiment universe (`ABUniverse`) -/

section ABUniverseSection

/-- Four-atom Boolean universe `Finset (Fin 2 × Fin 2)` modelling two binary experiments
`A` and `B`. -/
abbrev ABUniverse : Type := Finset (Fin 2 × Fin 2)

/-- The atomic joint outcome `(A = i, B = j)` in `ABUniverse`. -/
@[expose]
def abAtom (i j : Fin 2) : ABUniverse := {(i, j)}

lemma abAtom_def (i j : Fin 2) : abAtom i j = {(i, j)} := rfl

@[simp, grind =]
theorem mem_abAtom (i j : Fin 2) (p : Fin 2 × Fin 2) : p ∈ abAtom i j ↔ p = (i, j) :=
  Finset.mem_singleton

/-- Every joint outcome `abAtom i j` is an atom of `ABUniverse`. -/
theorem isAtom_abAtom (i j : Fin 2) : IsAtom (abAtom i j) :=
  Finset.isAtom_singleton (i, j)

/-- The marginal event `(A = i)` in `ABUniverse`. -/
@[expose]
def eventA (i : Fin 2) : ABUniverse :=
  Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 = i

lemma eventA_def (i : Fin 2) :
    eventA i = Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 = i := rfl

@[simp, grind =]
theorem mem_eventA (i : Fin 2) (p : Fin 2 × Fin 2) : p ∈ eventA i ↔ p.1 = i := by
  simp [eventA_def]

/-- The marginal event `(B = j)` in `ABUniverse`. -/
@[expose]
def eventB (j : Fin 2) : ABUniverse :=
  Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.2 = j

lemma eventB_def (j : Fin 2) :
    eventB j = Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.2 = j := rfl

@[simp, grind =]
theorem mem_eventB (j : Fin 2) (p : Fin 2 × Fin 2) : p ∈ eventB j ↔ p.2 = j := by
  simp [eventB_def]

/-- Canonical equivalence between `Fin 2 × Fin 2` and the atoms of `ABUniverse`. -/
@[expose]
noncomputable def abAtomEquiv : Fin 2 × Fin 2 ≃ {x : ABUniverse // IsAtom x} where
  toFun p := ⟨abAtom p.1 p.2, isAtom_abAtom p.1 p.2⟩
  invFun x := ((Finset.isAtom_iff).mp x.2).choose
  left_inv p :=
    Finset.singleton_injective ((Finset.isAtom_iff).mp (isAtom_abAtom p.1 p.2)).choose_spec.symm
  right_inv x := Subtype.ext ((Finset.isAtom_iff).mp x.2).choose_spec.symm

/-- `ABUniverse` has `4` atomic statements. -/
@[simp, grind =]
theorem atomCount_abUniverse : atomCount ABUniverse = 4 := by
  rw [atomCount_def, Nat.card_congr abAtomEquiv.symm, Nat.card_eq_fintype_card]
  decide

/-- Decomposition `(A = i) = (A = i, B = 0) ⊔ (A = i, B = 1)`. -/
theorem eventA_eq_sup (i : Fin 2) : eventA i = abAtom i 0 ⊔ abAtom i 1 := by
  ext ⟨p₁, p₂⟩
  fin_cases i <;> fin_cases p₁ <;> fin_cases p₂ <;> decide

/-- Decomposition `(B = j) = (A = 0, B = j) ⊔ (A = 1, B = j)`. -/
theorem eventB_eq_sup (j : Fin 2) : eventB j = abAtom 0 j ⊔ abAtom 1 j := by
  ext ⟨p₁, p₂⟩
  fin_cases j <;> fin_cases p₁ <;> fin_cases p₂ <;> decide

/-- `(A = 0) = (A = 0, B = 0) ⊔ (A = 0, B = 1)`. -/
theorem eventA_zero_eq : eventA 0 = abAtom 0 0 ⊔ abAtom 0 1 := eventA_eq_sup 0

/-- `(A = 1) = (A = 1, B = 0) ⊔ (A = 1, B = 1)`. -/
theorem eventA_one_eq : eventA 1 = abAtom 1 0 ⊔ abAtom 1 1 := eventA_eq_sup 1

/-- `(B = 0) = (A = 0, B = 0) ⊔ (A = 1, B = 0)`. -/
theorem eventB_zero_eq : eventB 0 = abAtom 0 0 ⊔ abAtom 1 0 := eventB_eq_sup 0

/-- `(B = 1) = (A = 0, B = 1) ⊔ (A = 1, B = 1)`. -/
theorem eventB_one_eq : eventB 1 = abAtom 0 1 ⊔ abAtom 1 1 := eventB_eq_sup 1

/-- The conjunction of `(A = i)` and `(B = j)` is the joint atom `(A = i, B = j)`. -/
@[simp, grind =]
theorem eventA_inf_eventB (i j : Fin 2) : eventA i ⊓ eventB j = abAtom i j := by
  ext ⟨p₁, p₂⟩
  fin_cases i <;> fin_cases j <;> fin_cases p₁ <;> fin_cases p₂ <;> decide

/-- The events `(A = 0)` and `(A = 1)` are disjoint. -/
theorem disjoint_eventA : Disjoint (eventA 0) (eventA 1) := by decide

/-- Distinct outcomes of experiment `A` are disjoint. -/
theorem disjoint_eventA_of_ne {i j : Fin 2} (h : i ≠ j) : Disjoint (eventA i) (eventA j) := by
  fin_cases i <;> fin_cases j
  · exact False.elim (h rfl)
  · exact disjoint_eventA
  · exact disjoint_eventA.symm
  · exact False.elim (h rfl)

/-- The events `(A = 0)` and `(A = 1)` cover `⊤` in `ABUniverse`. -/
@[simp, grind =]
theorem sup_eventA : eventA 0 ⊔ eventA 1 = ⊤ := by decide

/-- `(A = 0)` and `(A = 1)` are complements in `ABUniverse`. -/
theorem isCompl_eventA : IsCompl (eventA 0) (eventA 1) :=
  ⟨disjoint_eventA, codisjoint_iff.mpr sup_eventA⟩

/-- The events `(B = 0)` and `(B = 1)` are disjoint. -/
theorem disjoint_eventB : Disjoint (eventB 0) (eventB 1) := by decide

/-- Distinct outcomes of experiment `B` are disjoint. -/
theorem disjoint_eventB_of_ne {i j : Fin 2} (h : i ≠ j) : Disjoint (eventB i) (eventB j) := by
  fin_cases i <;> fin_cases j
  · exact False.elim (h rfl)
  · exact disjoint_eventB
  · exact disjoint_eventB.symm
  · exact False.elim (h rfl)

/-- The events `(B = 0)` and `(B = 1)` cover `⊤` in `ABUniverse`. -/
@[simp, grind =]
theorem sup_eventB : eventB 0 ⊔ eventB 1 = ⊤ := by decide

/-- `(B = 0)` and `(B = 1)` are complements in `ABUniverse`. -/
theorem isCompl_eventB : IsCompl (eventB 0) (eventB 1) :=
  ⟨disjoint_eventB, codisjoint_iff.mpr sup_eventB⟩

/-- Each joint outcome `abAtom i j` has rank `1` in `ABUniverse`. -/
@[simp, grind =]
theorem rankOf_abAtom (i j : Fin 2) : rankOf (abAtom i j) = 1 := by
  rw [rankOf_finset]
  rfl

/-- Each marginal event `eventA i` has rank `2` in `ABUniverse`. -/
@[simp, grind =]
theorem rankOf_eventA (i : Fin 2) : rankOf (eventA i) = 2 := by
  rw [rankOf_finset]
  fin_cases i <;> decide

/-- Each marginal event `eventB j` has rank `2` in `ABUniverse`. -/
@[simp, grind =]
theorem rankOf_eventB (j : Fin 2) : rankOf (eventB j) = 2 := by
  rw [rankOf_finset]
  fin_cases j <;> decide

/-- The relative sub-universe `relativeUniverse (eventA i)` has `2` atoms. -/
theorem atomCount_relativeUniverse_eventA (i : Fin 2) :
    atomCount (SyntacticSubuniverse.relativeUniverse (eventA i)) = 2 := by
  rw [SyntacticSubuniverse.atomCount_relativeUniverse, rankOf_eventA]

/-- The relative sub-universe `relativeUniverse (eventB j)` has `2` atoms. -/
theorem atomCount_relativeUniverse_eventB (j : Fin 2) :
    atomCount (SyntacticSubuniverse.relativeUniverse (eventB j)) = 2 := by
  rw [SyntacticSubuniverse.atomCount_relativeUniverse, rankOf_eventB]

end ABUniverseSection

end Papers.arxiv_2602_12334
