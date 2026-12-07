module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Jónás, "A Canonical m-Atomic
   Decomposition of Bipartite Graphs via a Grid Model", arXiv:2608.20051,
   https://arxiv.org/abs/2608.20051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20051.CoreIntersections
public import Papers.arxiv_2608_20051.ExcessiveComponents

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise
import Mathlib.SetTheory.Cardinal.Finite
import Papers.arxiv_2608_20051.EmbeddedDigraphs

/-!
# Structural Classification into Eleven Classes and Concrete Realizability Witnesses

This module formalizes the structural classification of vertically oriented bipartite bricks into
eleven nonempty classes in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
To each excessive decomposition `(D, C₁, …, Cₖ, E)` are attached three discrete invariants:
imbalance class (`balanced` vs. `unbalanced`), characteristic type (`excessive`, `liminal`,
`deficient`), and $C$-block count class (`zero`, `one`, `many`). Two structural laws—excessive
irreducibility and the liminal-core lower bound—exclude exactly seven of the eighteen combinations,
and eleven concrete connected bipartite graphs on `Fin 4` through `Fin 11` witness realizability of
all remaining classes.

## Main declarations

- `Papers.arxiv_2608_20051.ImbalanceClass`, `Papers.arxiv_2608_20051.CharClass`,
  `Papers.arxiv_2608_20051.CCountClass`, `Papers.arxiv_2608_20051.imbalanceClass`,
  `Papers.arxiv_2608_20051.charClass`, `Papers.arxiv_2608_20051.cCountClassOf`,
  `Papers.arxiv_2608_20051.cCountClass`, `Papers.arxiv_2608_20051.structTriple`:
  the three structural invariants and the $2 \times 3 \times 3 = 18$ triple space.
- `Papers.arxiv_2608_20051.ExcessiveDecomp.block_presence_rules`,
  `Papers.arxiv_2608_20051.excessive_irreducible_of_balanced`,
  `Papers.arxiv_2608_20051.excessive_irreducible`,
  `liminal_core`: block presence rules, excessive irreducibility, and liminal core bounds.
- `Papers.arxiv_2608_20051.IsValidClass`,
  `Papers.arxiv_2608_20051.main_classification_valid`,
  `excluded_classes_obstructions`: the eleven-class classification and exact obstructions for
  the seven excluded classes.
- `Papers.arxiv_2608_20051.class_realizable`: concrete connected isolated-free ambient
  non-complete bipartite graph realizations on `Fin 4`..`Fin 11` for all eleven valid structural
  classes.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 4 (`Corollary 4.5`, Table `tab:block_composition`, lines 467--485).
- Section 7 (`Lemma 7.1`, `Lemma 7.2`, `Theorem 7.3`, `Remark 7.4`, and realizability examples,
  lines 1439--1517).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20051

section StructuralInvariants

/-- Imbalance class of a vertically oriented brick (`a = b` vs. `a < b`). -/
inductive ImbalanceClass
  | balanced
  | unbalanced
  deriving DecidableEq

/-- Characteristic type of a brick (`m > 0`, `m = 0`, or `m < 0`). -/
inductive CharClass
  | excessive
  | liminal
  | deficient
  deriving DecidableEq

/-- Coarsened count of $C$-blocks (`k = 0`, `k = 1`, or `k > 1`). -/
inductive CCountClass
  | zero
  | one
  | many
  deriving DecidableEq

instance : Fintype ImbalanceClass where
  elems := {.balanced, .unbalanced}
  complete x := by cases x <;> simp

instance : Fintype CharClass where
  elems := {.excessive, .liminal, .deficient}
  complete x := by cases x <;> simp

instance : Fintype CCountClass where
  elems := {.zero, .one, .many}
  complete x := by cases x <;> simp

/-- Total cardinality of the a priori invariant triple space `2 × 3 × 3 = 18`. -/
theorem card_structTriple_space : Fintype.card (ImbalanceClass × CharClass × CCountClass) = 18 := by
  decide

variable {V : Type*}

/-- Imbalance class assigned to a brick `T₀` (`.balanced` iff `T₀.IsBalanced`). -/
def imbalanceClass (T₀ : Brick V) : ImbalanceClass :=
  if T₀.col.card = T₀.row.card then .balanced else .unbalanced

/-- Definitional characterization of `imbalanceClass`. -/
theorem imbalanceClass_def (T₀ : Brick V) :
    imbalanceClass T₀ = if T₀.col.card = T₀.row.card then .balanced else .unbalanced := by
  dsimp only [imbalanceClass]

/-- `imbalanceClass T₀ = .balanced` iff `T₀.IsBalanced`. -/
@[simp] theorem imbalanceClass_eq_balanced_iff (T₀ : Brick V) :
    imbalanceClass T₀ = .balanced ↔ T₀.IsBalanced := by
  rw [imbalanceClass_def, Brick.isBalanced_iff]; split_ifs with h <;> simp [h]

/-- `imbalanceClass T₀ = .unbalanced` iff `¬ T₀.IsBalanced`. -/
@[simp] theorem imbalanceClass_eq_unbalanced_iff (T₀ : Brick V) :
    imbalanceClass T₀ = .unbalanced ↔ ¬ T₀.IsBalanced := by
  rw [imbalanceClass_def, Brick.isBalanced_iff]; split_ifs with h <;> simp [h]

/-- Constructor rule for `imbalanceClass T₀ = .balanced`. -/
theorem imbalanceClass_of_isBalanced {T₀ : Brick V} (h : T₀.IsBalanced) :
    imbalanceClass T₀ = .balanced := (imbalanceClass_eq_balanced_iff T₀).mpr h

/-- Constructor rule for `imbalanceClass T₀ = .unbalanced`. -/
theorem imbalanceClass_of_not_isBalanced {T₀ : Brick V} (h : ¬ T₀.IsBalanced) :
    imbalanceClass T₀ = .unbalanced := (imbalanceClass_eq_unbalanced_iff T₀).mpr h

/-- Characteristic type assigned to `(G, T₀)` (`.excessive`, `.liminal`, or `.deficient`). -/
noncomputable def charClass (G : SimpleGraph V) (T₀ : Brick V) : CharClass :=
  if 0 < characteristic G T₀ then .excessive
  else if characteristic G T₀ = 0 then .liminal
  else .deficient

/-- Definitional characterization of `charClass`. -/
theorem charClass_def (G : SimpleGraph V) (T₀ : Brick V) :
    charClass G T₀ =
      if 0 < characteristic G T₀ then .excessive
      else if characteristic G T₀ = 0 then .liminal else .deficient := by
  dsimp only [charClass]

/-- `charClass G T₀ = .excessive` iff `IsExcessive G T₀`. -/
@[simp] theorem charClass_eq_excessive_iff (G : SimpleGraph V) (T₀ : Brick V) :
    charClass G T₀ = .excessive ↔ IsExcessive G T₀ := by
  rw [charClass_def, isExcessive_iff]; split_ifs with h1 h2 <;> simp [h1]

/-- `charClass G T₀ = .liminal` iff `IsLiminal G T₀`. -/
@[simp] theorem charClass_eq_liminal_iff (G : SimpleGraph V) (T₀ : Brick V) :
    charClass G T₀ = .liminal ↔ IsLiminal G T₀ := by
  rw [charClass_def, isLiminal_iff]; split_ifs with h1 h2 <;> simp_all; omega

/-- `charClass G T₀ = .deficient` iff `IsDeficient G T₀`. -/
@[simp] theorem charClass_eq_deficient_iff (G : SimpleGraph V) (T₀ : Brick V) :
    charClass G T₀ = .deficient ↔ IsDeficient G T₀ := by
  rw [charClass_def, isDeficient_iff]; split_ifs with h1 h2 <;> simp <;> omega

/-- Constructor rule for `charClass G T₀ = .excessive`. -/
theorem charClass_of_isExcessive {G : SimpleGraph V} {T₀ : Brick V} (h : IsExcessive G T₀) :
    charClass G T₀ = .excessive := (charClass_eq_excessive_iff G T₀).mpr h

/-- Constructor rule for `charClass G T₀ = .liminal`. -/
theorem charClass_of_isLiminal {G : SimpleGraph V} {T₀ : Brick V} (h : IsLiminal G T₀) :
    charClass G T₀ = .liminal := (charClass_eq_liminal_iff G T₀).mpr h

/-- Constructor rule for `charClass G T₀ = .deficient`. -/
theorem charClass_of_isDeficient {G : SimpleGraph V} {T₀ : Brick V} (h : IsDeficient G T₀) :
    charClass G T₀ = .deficient := (charClass_eq_deficient_iff G T₀).mpr h

/-- Coarsened count class of a natural number `k` into `{0, 1, >1}`. -/
def cCountClassOf (k : ℕ) : CCountClass :=
  if k = 0 then .zero else if k = 1 then .one else .many

/-- Definitional characterization of `cCountClassOf`. -/
theorem cCountClassOf_def (k : ℕ) :
    cCountClassOf k = if k = 0 then .zero else if k = 1 then .one else .many := by
  dsimp only [cCountClassOf]

/-- Value of `cCountClassOf 0`. -/
theorem cCountClassOf_zero : cCountClassOf 0 = .zero := by rw [cCountClassOf_def]; simp

/-- Value of `cCountClassOf 1`. -/
theorem cCountClassOf_one : cCountClassOf 1 = .one := by rw [cCountClassOf_def]; simp

/-- `cCountClassOf k = .zero` iff `k = 0`. -/
@[simp] theorem cCountClassOf_eq_zero_iff (k : ℕ) : cCountClassOf k = .zero ↔ k = 0 := by
  rw [cCountClassOf_def]; split_ifs with h0 h1 <;> simp [h0]

/-- `cCountClassOf k = .one` iff `k = 1`. -/
@[simp] theorem cCountClassOf_eq_one_iff (k : ℕ) : cCountClassOf k = .one ↔ k = 1 := by
  rw [cCountClassOf_def]; split_ifs with h0 h1 <;> simp_all

/-- `cCountClassOf k = .many` iff `2 ≤ k`. -/
@[simp] theorem cCountClassOf_eq_many_iff (k : ℕ) : cCountClassOf k = .many ↔ 2 ≤ k := by
  rw [cCountClassOf_def]; split_ifs with h0 h1 <;> simp <;> omega

/-- Coarsened $C$-block count class of an excessive decomposition `dec`. -/
def cCountClass {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) : CCountClass :=
  cCountClassOf dec.cBlocks.length

/-- Definitional characterization of `cCountClass`. -/
theorem cCountClass_def {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) :
    cCountClass dec = cCountClassOf dec.cBlocks.length := by
  have _ := dec; dsimp only [cCountClass]

/-- `cCountClass dec = .zero` iff `dec.cBlocks.length = 0`. -/
@[simp] theorem cCountClass_eq_zero_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : cCountClass dec = .zero ↔ dec.cBlocks.length = 0 := by
  rw [cCountClass_def dec, cCountClassOf_eq_zero_iff]

/-- `cCountClass dec = .one` iff `dec.cBlocks.length = 1`. -/
@[simp] theorem cCountClass_eq_one_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : cCountClass dec = .one ↔ dec.cBlocks.length = 1 := by
  rw [cCountClass_def dec, cCountClassOf_eq_one_iff]

/-- `cCountClass dec = .many` iff `2 ≤ dec.cBlocks.length`. -/
@[simp] theorem cCountClass_eq_many_iff {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : cCountClass dec = .many ↔ 2 ≤ dec.cBlocks.length := by
  rw [cCountClass_def dec, cCountClassOf_eq_many_iff]

/-- Structural invariant triple `(imbalanceClass T₀, charClass G T₀, cCountClass dec)` attached to
an excessive decomposition `dec`. -/
noncomputable def structTriple {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) :
    ImbalanceClass × CharClass × CCountClass :=
  (imbalanceClass T₀, charClass G T₀, cCountClass dec)

/-- Definitional characterization of `structTriple`. -/
theorem structTriple_def {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) :
    structTriple dec = (imbalanceClass T₀, charClass G T₀, cCountClass dec) := by
  have _ := dec; dsimp only [structTriple]

/-- First coordinate of `structTriple dec`. -/
@[simp] theorem structTriple_fst {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) :
    (structTriple dec).1 = imbalanceClass T₀ := by rw [structTriple_def dec]

/-- Second coordinate of `structTriple dec`. -/
@[simp] theorem structTriple_snd_fst {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : (structTriple dec).2.1 = charClass G T₀ := by
  rw [structTriple_def dec]

/-- Third coordinate of `structTriple dec`. -/
@[simp] theorem structTriple_snd_snd {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) : (structTriple dec).2.2 = cCountClass dec := by
  rw [structTriple_def dec]

/-- Distinct invariant triples define disjoint classes of excessive decompositions. -/
theorem structTriple_disjoint {t₁ t₂ : ImbalanceClass × CharClass × CCountClass}
    (hne : t₁ ≠ t₂) {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀) :
    ¬ (structTriple dec = t₁ ∧ structTriple dec = t₂) := fun ⟨h₁, h₂⟩ ↦ hne (h₁.symm.trans h₂)

end StructuralInvariants

section PresenceAndObstructionLaws

variable {V : Type*}

/-- Block presence rules: `D` is present iff `T₀` is deficient, a `C`-block is present iff
`cCountClass ≠ .zero`, and `E` is present iff `T₀` is unbalanced or deficient. -/
theorem ExcessiveDecomp.block_presence_rules {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) :
    (dec.dBlock.isSome ↔ charClass G T₀ = .deficient) ∧
      (0 < dec.cBlocks.length ↔ cCountClass dec ≠ .zero) ∧
      (dec.eBlock.isSome ↔ imbalanceClass T₀ = .unbalanced ∨ charClass G T₀ = .deficient) := by
  refine ⟨dec.dBlock_isSome_iff.trans (charClass_eq_deficient_iff G T₀).symm, ?_, ?_⟩
  · rw [ne_eq, cCountClass_eq_zero_iff]; omega
  · rw [dec.eBlock_isSome_iff, imbalanceClass_eq_unbalanced_iff, charClass_eq_deficient_iff]

private lemma eq_of_isBrickSeqPartition_singleton {T₀ B : Brick V}
    (hp : IsBrickSeqPartition T₀ [B]) : B = T₀ := by
  apply IsSubBrick.antisymm (hp.isSubBrick List.mem_cons_self)
  refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨B', hB', hyB'⟩ := (hp.2.2.1 y).mp hy
    rwa [List.mem_singleton.mp hB'] at hyB'
  · obtain ⟨B', hB', hxB'⟩ := (hp.2.2.2 x).mp hx
    rwa [List.mem_singleton.mp hB'] at hxB'

/-- Excessive irreducibility on any balanced excessive brick: **every** `ExcessiveDecomp` has
`dBlock = none`, `cBlocks = [T₀]`, and `eBlock = none`. -/
theorem excessive_irreducible_of_balanced {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hexc : IsExcessive G T₀) (hbal : T₀.IsBalanced) :
    dec.dBlock = none ∧ dec.cBlocks = [T₀] ∧ dec.eBlock = none := by
  classical
  have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
    rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
  have hD : dec.dBlock = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun D hD ↦ hnd (dec.dBlock_isSome_iff.mp (by simp [hD]))
  have hE : dec.eBlock = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun E hE ↦
      (dec.eBlock_isSome_iff.mp (by simp [hE])).elim (fun h ↦ h hbal) hnd
  have hbtf : IsBTF G T₀ dec.cBlocks := by
    simpa only [ExcessiveDecomp.toList_def, hD, hE, Option.toList_none, List.nil_append,
      List.append_nil] using dec.isBTF
  have hlen1 : dec.cBlocks.length = 1 := by
    have hpos := hbtf.1.length_pos
    by_contra hne1
    have hge2 : 2 ≤ dec.cBlocks.length := by omega
    cases hc : dec.cBlocks with
    | nil => rw [hc] at hpos; exact Nat.lt_irrefl 0 hpos
    | cons C tl =>
      have htl_ne : tl ≠ [] := by
        intro htl; rw [hc, htl] at hge2; simp at hge2
      have hbtf' : IsBTF G T₀ ([C] ++ tl) := by simpa [hc] using hbtf
      obtain ⟨_, hR, hC, hhole⟩ := hbtf'.split_hole (List.cons_ne_nil C []) htl_ne
      let R₁ := ([C] : List (Brick V)).foldr (fun B acc ↦ B.row ∪ acc) ∅
      let C₁ := ([C] : List (Brick V)).foldr (fun B acc ↦ B.col ∪ acc) ∅
      have hR₁_eq : R₁ = C.row := by simp [R₁]
      have hC₁_eq : C₁ = C.col := by simp [C₁]
      have hdisj : Disjoint C₁ (T₀.row \ R₁) :=
        Finset.disjoint_left.mpr fun x hxC hxR ↦ by
          rw [hC₁_eq] at hxC
          exact T₀.notMem_row_of_mem_col
            ((hbtf'.1.isSubBrick (List.mem_append_left _ List.mem_cons_self)).2 hxC)
            (Finset.mem_sdiff.mp hxR).1
      have hV₀ := hhole hR hC hdisj
      have hCbal : C.IsBalanced := (dec.cBlocks_spec C (by simp [hc])).1
      have hCsub : C.row ⊆ T₀.row :=
        (hbtf'.1.isSubBrick (List.mem_append_left _ List.mem_cons_self)).1
      have hv_lt := (isExcessive_iff_forall_isHole_vcount_lt_long G T₀).mp hexc _ hV₀
      change (T₀.row \ R₁).card + C₁.card < T₀.long at hv_lt
      rw [hR₁_eq, hC₁_eq, Finset.card_sdiff_of_subset hCsub, (Brick.isBalanced_iff C).mp hCbal,
        T₀.long_of_le hbal.le] at hv_lt
      have := Finset.card_le_card hCsub
      omega
  obtain ⟨C, hC⟩ := List.length_eq_one_iff.mp hlen1
  have hpart : IsBrickSeqPartition T₀ [C] := by rw [hC] at hbtf; exact hbtf.1
  exact ⟨hD, hC.trans (congrArg (fun x ↦ [x]) (eq_of_isBrickSeqPartition_singleton hpart)), hE⟩

/-- Generalized excessive irreducibility for any `ExcessiveDecomp` realizing `btfDecompWith G 𝒜 T₀`
(covering both `excessiveDecompWith` and `excessiveDecomp`). -/
theorem excessive_irreducible_of_toList {G : SimpleGraph V} {T₀ : Brick V}
    (hexc : IsExcessive G T₀) (𝒜 : MaxHoleAlg G)
    (dec : ExcessiveDecomp G T₀) (hlist : dec.toList = btfDecompWith G 𝒜 T₀) :
    (dec.toList = [T₀] ∧ dec.dBlock = none) ∧
      (T₀.IsBalanced → dec.cBlocks = [T₀] ∧ dec.eBlock = none ∧ cCountClass dec = .one) ∧
      (¬ T₀.IsBalanced → dec.cBlocks = [] ∧ dec.eBlock = some T₀ ∧ cCountClass dec = .zero) := by
  have htoList : dec.toList = [T₀] := hlist.trans (btfDecompWith_of_isExcessive 𝒜 hexc)
  have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
    rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
  have hD : dec.dBlock = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun D hD ↦ hnd (dec.dBlock_isSome_iff.mp (by simp [hD]))
  refine ⟨⟨htoList, hD⟩, fun hbal ↦ ?_, fun hnbal ↦ ?_⟩
  · obtain ⟨_, hc, hE⟩ := excessive_irreducible_of_balanced dec hexc hbal
    exact ⟨hc, hE, (cCountClass_eq_one_iff dec).mpr (by simp [hc])⟩
  · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (dec.eBlock_isSome_iff.mpr (Or.inl hnbal))
    have hlist' : dec.cBlocks ++ [E] = [T₀] := by
      simpa only [ExcessiveDecomp.toList_def, hD, hE, Option.toList_none, Option.toList_some,
        List.nil_append] using htoList
    have hlen := congrArg List.length hlist'
    simp only [List.length_append, List.length_singleton] at hlen
    have hcnil : dec.cBlocks = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hcnil, List.nil_append, List.cons.injEq] at hlist'
    exact ⟨hcnil, hlist'.1 ▸ hE, (cCountClass_eq_zero_iff dec).mpr (by simp [hcnil])⟩

/-- Excessive irreducibility: for any vertically oriented excessive brick `T₀` and any oracle `𝒜`,
`dec := (excessiveDecompWith 𝒜 hle).1` is trivial (`dec.toList = [T₀]`, `dec.dBlock = none`),
producing a single `C`-block when `T₀` is balanced and a single `E`-block when `T₀` is
unbalanced. -/
theorem excessive_irreducible {G : SimpleGraph V} {T₀ : Brick V}
    (hexc : IsExcessive G T₀) (hle : T₀.col.card ≤ T₀.row.card) (𝒜 : MaxHoleAlg G) :
    let dec := (excessiveDecompWith 𝒜 hle).1
    (dec.toList = [T₀] ∧ dec.dBlock = none) ∧
      (T₀.IsBalanced → dec.cBlocks = [T₀] ∧ dec.eBlock = none ∧ cCountClass dec = .one) ∧
      (¬ T₀.IsBalanced → dec.cBlocks = [] ∧ dec.eBlock = some T₀ ∧ cCountClass dec = .zero) :=
  excessive_irreducible_of_toList hexc 𝒜 _ (excessiveDecompWith 𝒜 hle).2

/-- Liminal core lower bound: for any liminal brick `T₀` and any `ExcessiveDecomp G T₀`,
`1 ≤ dec.cBlocks.length`, and if `T₀` is balanced then `2 ≤ dec.cBlocks.length`. -/
theorem liminal_core {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hlim : IsLiminal G T₀) :
    1 ≤ dec.cBlocks.length ∧ (T₀.IsBalanced → 2 ≤ dec.cBlocks.length) := by
  have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
    rw [isLiminal_iff] at hlim; rw [isDeficient_iff] at hd; omega
  have hne : ¬ IsExcessive G T₀ := fun he ↦ by
    rw [isLiminal_iff] at hlim; rw [isExcessive_iff] at he; omega
  have hD : dec.dBlock = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun D hD ↦ hnd (dec.dBlock_isSome_iff.mp (by simp [hD]))
  have hge1 : 1 ≤ dec.cBlocks.length := by
    by_contra hlt
    have hc_nil : dec.cBlocks = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases hE : dec.eBlock with
    | none =>
      have hnil := dec.isBTF.1.ne_nil
      rw [hD, hc_nil, hE] at hnil
      simp only [Option.toList_none, List.append_nil] at hnil
      exact hnil rfl
    | some E =>
      have hpart : IsBrickSeqPartition T₀ [E] := by
        simpa only [ExcessiveDecomp.toList_def, hD, hc_nil, hE, Option.toList_none,
          Option.toList_some, List.nil_append] using dec.isBTF.1
      have hET : E = T₀ := eq_of_isBrickSeqPartition_singleton hpart
      exact hne (hET ▸ (dec.eBlock_spec E hE).2.1)
  refine ⟨hge1, fun hbal ↦ ?_⟩
  have hE : dec.eBlock = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun E hE ↦
      (dec.eBlock_isSome_iff.mp (by simp [hE])).elim (fun h ↦ h hbal) hnd
  by_contra hlt2
  have hlen1 : dec.cBlocks.length = 1 := by omega
  obtain ⟨C, hC⟩ := List.length_eq_one_iff.mp hlen1
  have hpart : IsBrickSeqPartition T₀ [C] := by
    simpa only [ExcessiveDecomp.toList_def, hD, hC, hE, Option.toList_none, List.nil_append,
      List.append_nil] using dec.isBTF.1
  have hCT : C = T₀ := eq_of_isBrickSeqPartition_singleton hpart
  exact hne (hCT ▸ (dec.cBlocks_spec C (by simp [hC])).2)

/-- Coarsened `cCountClass` consequence of `liminal_core`. -/
theorem liminal_core_cCountClass {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hlim : IsLiminal G T₀) :
    cCountClass dec ≠ .zero ∧ (T₀.IsBalanced → cCountClass dec = .many) := by
  obtain ⟨h1, h2⟩ := liminal_core dec hlim
  exact ⟨mt (cCountClass_eq_zero_iff dec).mp (by omega),
    fun hbal ↦ (cCountClass_eq_many_iff dec).mpr (h2 hbal)⟩

end PresenceAndObstructionLaws

section ClassificationTheorem

/-- The eleven valid structural invariant classes for vertically oriented bipartite bricks. -/
def IsValidClass (t : ImbalanceClass × CharClass × CCountClass) : Prop :=
  (t.2.1 = .excessive ∧ ((t.1 = .balanced ∧ t.2.2 = .one) ∨
      (t.1 = .unbalanced ∧ t.2.2 = .zero))) ∨
  (t.2.1 = .liminal ∧ ((t.1 = .balanced ∧ t.2.2 = .many) ∨
      (t.1 = .unbalanced ∧ (t.2.2 = .one ∨ t.2.2 = .many)))) ∨
  t.2.1 = .deficient

/-- Definitional unfolding of `IsValidClass`. -/
theorem isValidClass_def (t : ImbalanceClass × CharClass × CCountClass) :
    IsValidClass t ↔
      (t.2.1 = .excessive ∧ ((t.1 = .balanced ∧ t.2.2 = .one) ∨
          (t.1 = .unbalanced ∧ t.2.2 = .zero))) ∨
      (t.2.1 = .liminal ∧ ((t.1 = .balanced ∧ t.2.2 = .many) ∨
          (t.1 = .unbalanced ∧ (t.2.2 = .one ∨ t.2.2 = .many)))) ∨
      t.2.1 = .deficient := Iff.rfl

/-- `simp`-friendly unfolding of `IsValidClass`. -/
@[simp] theorem isValidClass_iff (t : ImbalanceClass × CharClass × CCountClass) :
    IsValidClass t ↔
      (t.2.1 = .excessive ∧ ((t.1 = .balanced ∧ t.2.2 = .one) ∨
          (t.1 = .unbalanced ∧ t.2.2 = .zero))) ∨
      (t.2.1 = .liminal ∧ ((t.1 = .balanced ∧ t.2.2 = .many) ∨
          (t.1 = .unbalanced ∧ (t.2.2 = .one ∨ t.2.2 = .many)))) ∨
      t.2.1 = .deficient := Iff.rfl

instance : DecidablePred IsValidClass := fun t ↦ decidable_of_iff _ (isValidClass_iff t).symm

/-- Exactly `11` of the `18` invariant triples belong to `IsValidClass`. -/
theorem card_validClass : Fintype.card {t // IsValidClass t} = 11 := by
  rw [Fintype.card_of_subtype (Finset.univ.filter IsValidClass) (fun _ ↦ by simp)]
  decide

/-- Exactly `7` of the `18` invariant triples are excluded (`¬ IsValidClass t`). -/
theorem card_invalidClass : Fintype.card {t // ¬ IsValidClass t} = 7 := by
  rw [Fintype.card_of_subtype (Finset.univ.filter fun t ↦ ¬ IsValidClass t) (fun _ ↦ by simp)]
  decide

variable {V : Type*}

/-- Validity of `structTriple dec` for any `ExcessiveDecomp` realizing `btfDecompWith G 𝒜 T₀`. -/
theorem main_classification_valid_of_toList {G : SimpleGraph V} {T₀ : Brick V}
    (𝒜 : MaxHoleAlg G) (dec : ExcessiveDecomp G T₀) (hlist : dec.toList = btfDecompWith G 𝒜 T₀) :
    IsValidClass (structTriple dec) := by
  rcases characteristic_trichotomy G T₀ with ⟨hexc, _, _⟩ | ⟨_, hlim, _⟩ | ⟨_, _, hdef⟩
  · refine Or.inl ⟨by simp [charClass_of_isExcessive hexc], ?_⟩
    obtain ⟨_, hbal_case, hunbal_case⟩ := excessive_irreducible_of_toList hexc 𝒜 dec hlist
    by_cases hbal : T₀.IsBalanced
    · exact Or.inl ⟨by simp [imbalanceClass_of_isBalanced hbal], by simp [(hbal_case hbal).2.2]⟩
    · exact Or.inr
        ⟨by simp [imbalanceClass_of_not_isBalanced hbal], by simp [(hunbal_case hbal).2.2]⟩
  · refine Or.inr (Or.inl ⟨by simp [charClass_of_isLiminal hlim], ?_⟩)
    obtain ⟨hge1, hge2⟩ := liminal_core_cCountClass dec hlim
    by_cases hbal : T₀.IsBalanced
    · exact Or.inl ⟨by simp [imbalanceClass_of_isBalanced hbal], by simp [hge2 hbal]⟩
    · refine Or.inr ⟨by simp [imbalanceClass_of_not_isBalanced hbal], ?_⟩
      cases hc : cCountClass dec with
      | zero => exact (hge1 hc).elim
      | one => exact Or.inl (by simp [hc])
      | many => exact Or.inr (by simp [hc])
  · exact Or.inr (Or.inr (by simp [charClass_of_isDeficient hdef]))

/-- Validity of the eleven-class structural classification: for every vertically oriented brick
`T₀` and oracle `𝒜`, `structTriple (excessiveDecompWith 𝒜 hle).1` lies in one of the eleven valid
classes. -/
theorem main_classification_valid {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (𝒜 : MaxHoleAlg G) :
    IsValidClass (structTriple (excessiveDecompWith 𝒜 hle).1) :=
  main_classification_valid_of_toList 𝒜 _ (excessiveDecompWith 𝒜 hle).2

/-- Explicit characterization of the seven excluded invariant triples (`¬ IsValidClass t`). -/
theorem not_isValidClass_iff (t : ImbalanceClass × CharClass × CCountClass) :
    ¬ IsValidClass t ↔
      t = (.balanced, .excessive, .zero) ∨
      t = (.balanced, .excessive, .many) ∨
      t = (.unbalanced, .excessive, .one) ∨
      t = (.unbalanced, .excessive, .many) ∨
      t = (.balanced, .liminal, .zero) ∨
      t = (.balanced, .liminal, .one) ∨
      t = (.unbalanced, .liminal, .zero) := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp

private lemma obs_exc_imp {a : ImbalanceClass} {c : CCountClass}
    (h : (a = .balanced ∧ c ≠ .one) ∨ (a = .unbalanced ∧ c ≠ .zero))
    {G : SimpleGraph V} {T₀ : Brick V} (hle : T₀.col.card ≤ T₀.row.card) (𝒜 : MaxHoleAlg G)
    (heq : structTriple (excessiveDecompWith 𝒜 hle).1 = (a, .excessive, c)) : False := by
  have hexc : IsExcessive _ _ :=
    (charClass_eq_excessive_iff _ _).mp (by simpa using congrArg (·.2.1) heq)
  have himb : imbalanceClass T₀ = a := by simpa using congrArg (·.1) heq
  have hcc : cCountClass (excessiveDecompWith 𝒜 hle).1 = c := by simpa using congrArg (·.2.2) heq
  rcases h with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · exact hc (hcc.symm.trans ((excessive_irreducible hexc hle 𝒜).2.1
      ((imbalanceClass_eq_balanced_iff _).mp himb)).2.2)
  · exact hc (hcc.symm.trans ((excessive_irreducible hexc hle 𝒜).2.2
      ((imbalanceClass_eq_unbalanced_iff _).mp himb)).2.2)

private lemma obs_lim_zero {a : ImbalanceClass}
    {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    (heq : structTriple dec = (a, .liminal, .zero)) : False :=
  (liminal_core_cCountClass dec ((charClass_eq_liminal_iff _ _).mp
    (by simpa using congrArg (·.2.1) heq))).1 (by simpa using congrArg (·.2.2) heq)

private lemma obs_lim_bal_one
    {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀)
    (heq : structTriple dec = (.balanced, .liminal, .one)) : False := by
  have hlim := (charClass_eq_liminal_iff _ _).mp (by simpa using congrArg (·.2.1) heq)
  have hbal := (imbalanceClass_eq_balanced_iff _).mp (by simpa using congrArg (·.1) heq)
  have h1 : cCountClass dec = .one := by simpa using congrArg (·.2.2) heq
  exact CCountClass.noConfusion (((liminal_core_cCountClass dec hlim).2 hbal).symm.trans h1)

/-- Explicit obstructions explaining why each of the seven excluded triples cannot occur: the four
excessive excluded triples violate `excessive_irreducible`, and the three liminal excluded triples
violate `liminal_core` (for every `ExcessiveDecomp`). -/
theorem excluded_classes_obstructions :
    ∀ (t : ImbalanceClass × CharClass × CCountClass), ¬ IsValidClass t →
      ((t = (.balanced, .excessive, .zero) ∨ t = (.balanced, .excessive, .many) ∨
          t = (.unbalanced, .excessive, .one) ∨ t = (.unbalanced, .excessive, .many)) ∧
        ∀ {V : Type*} {G : SimpleGraph V} {T₀ : Brick V}
          (hle : T₀.col.card ≤ T₀.row.card) (𝒜 : MaxHoleAlg G),
          structTriple (excessiveDecompWith 𝒜 hle).1 = t → False) ∨
      ((t = (.balanced, .liminal, .zero) ∨ t = (.balanced, .liminal, .one) ∨
          t = (.unbalanced, .liminal, .zero)) ∧
        ∀ {V : Type*} {G : SimpleGraph V} {T₀ : Brick V} (dec : ExcessiveDecomp G T₀),
          structTriple dec = t → False) := by
  intro t ht
  rcases (not_isValidClass_iff t).mp ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨Or.inl rfl, fun hle 𝒜 ↦ obs_exc_imp (Or.inl ⟨rfl, by decide⟩) hle 𝒜⟩
  · exact Or.inl ⟨Or.inr (Or.inl rfl), fun hle 𝒜 ↦ obs_exc_imp (Or.inl ⟨rfl, by decide⟩) hle 𝒜⟩
  · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)),
      fun hle 𝒜 ↦ obs_exc_imp (Or.inr ⟨rfl, by decide⟩) hle 𝒜⟩
  · exact Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)),
      fun hle 𝒜 ↦ obs_exc_imp (Or.inr ⟨rfl, by decide⟩) hle 𝒜⟩
  · exact Or.inr ⟨Or.inl rfl, fun dec ↦ obs_lim_zero dec⟩
  · exact Or.inr ⟨Or.inr (Or.inl rfl), fun dec ↦ obs_lim_bal_one dec⟩
  · exact Or.inr ⟨Or.inr (Or.inr rfl), fun dec ↦ obs_lim_zero dec⟩

end ClassificationTheorem

section ClassRealizability

section WitnessToolkit

variable {V : Type*}

private lemma card_inter_eq_sum_blocks [DecidableEq V] {blocks : List (Brick V)}
    (f : Brick V → Finset V) (hdisj : blocks.Pairwise fun B₁ B₂ ↦ Disjoint (f B₁) (f B₂))
    {S : Finset V} (hcov : ∀ v, v ∈ S → ∃ B ∈ blocks, v ∈ f B) :
    S.card = (blocks.map fun B ↦ (S ∩ f B).card).sum := by
  induction blocks generalizing S with
  | nil =>
    obtain rfl : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      let ⟨_, hm, _⟩ := hcov v hv; List.not_mem_nil hm
    simp
  | cons B tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hdisj
    have hcov_tl : ∀ v, v ∈ S \ f B → ∃ B' ∈ tl, v ∈ f B' := fun v hv ↦ by
      obtain ⟨hvS, hvnB⟩ := Finset.mem_sdiff.mp hv; obtain ⟨B', hB', hvB'⟩ := hcov v hvS
      exact (List.mem_cons.mp hB').elim (fun h ↦ (hvnB (h ▸ hvB')).elim) (⟨B', ·, hvB'⟩)
    have htl_eq : ∀ B' ∈ tl, ((S \ f B) ∩ f B').card = (S ∩ f B').card := fun B' hB' ↦ by
      congr 1; ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨h, hb⟩ ↦ ⟨h.1, hb⟩,
        fun ⟨hs, hb⟩ ↦ ⟨⟨hs, Finset.disjoint_right.mp (hd B' hB') hb⟩, hb⟩⟩
    rw [← Finset.card_inter_add_card_sdiff S (f B), List.map_cons, List.sum_cons,
      ih htl hcov_tl, List.map_congr_left htl_eq]

private lemma sum_map_le_sum_map_add {α : Type*} (f g h : α → ℕ) :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a + h a) →
      (l.map f).sum ≤ (l.map g).sum + (l.map h).sum
  | [], _ => by simp
  | a :: l, hle => by
    have ha := hle a List.mem_cons_self
    have ih := sum_map_le_sum_map_add f g h fun b hb ↦ hle b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; omega

private lemma alphaP_le_of_isBrickSeqPartition_complete {G : SimpleGraph V} {T₀ : Brick V}
    {blocks : List (Brick V)} (hpart : IsBrickSeqPartition T₀ blocks)
    (hcomp : ∀ B ∈ blocks, IsCompleteBipartiteBrick G B) :
    alphaP G T₀ ≤ T₀.row.card + (blocks.map fun B ↦ B.col.card - B.row.card).sum := by
  classical
  refine alphaP_le_iff.mpr fun V₀ hV₀ ↦ ?_
  have hX : V₀.col ⊆ T₀.col := hV₀.1.2.subset
  have hN_sum : V₀.col.card ≤
      (neighborsInRow G T₀ V₀.col).card +
        (blocks.map fun B : Brick V ↦ B.col.card - B.row.card).sum := by
    rw [card_inter_eq_sum_blocks Brick.col (hpart.2.1.imp fun h ↦ h.2)
        (fun x hx ↦ (hpart.2.2.2 x).mp (hX hx)),
      card_inter_eq_sum_blocks Brick.row (hpart.2.1.imp fun h ↦ h.1)
        (fun y hy ↦ (hpart.2.2.1 y).mp (neighborsInRow_subset G T₀ V₀.col hy))]
    refine sum_map_le_sum_map_add (fun B : Brick V ↦ (V₀.col ∩ B.col).card)
      (fun B : Brick V ↦ (neighborsInRow G T₀ V₀.col ∩ B.row).card)
      (fun B : Brick V ↦ B.col.card - B.row.card) fun B hB ↦ ?_
    by_cases hemp : V₀.col ∩ B.col = ∅
    · simp [hemp]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hxV, hxB⟩ := Finset.mem_inter.mp hx
      have hBrow : B.row ⊆ neighborsInRow G T₀ V₀.col ∩ B.row := fun y hy ↦
        Finset.mem_inter.mpr ⟨mem_neighborsInRow.mpr
          ⟨(hpart.isSubBrick hB).1 hy, x, hxV, hcomp B hB x hxB y hy⟩, hy⟩
      have h1 := Finset.card_le_card hBrow
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := V₀.col) (s₂ := B.col))
      omega
  have hdisj : Disjoint (neighborsInRow G T₀ V₀.col) V₀.row := Finset.disjoint_left.mpr
    fun y hyN hyR ↦ let ⟨_, x, hxC, hadj⟩ := mem_neighborsInRow.mp hyN; hV₀.2 x hxC y hyR hadj
  have hNtot : (neighborsInRow G T₀ V₀.col).card + V₀.row.card ≤ T₀.row.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (neighborsInRow_subset G T₀ V₀.col)
      hV₀.1.1.subset)
  rw [Brick.vcount_def]; omega

private lemma noIsolated_of_isBrickSeqPartition_complete {G : SimpleGraph V} {T₀ : Brick V}
    {blocks : List (Brick V)} (hpart : IsBrickSeqPartition T₀ blocks)
    (hcomp : ∀ B ∈ blocks, IsCompleteBipartiteBrick G B) : NoIsolated G T₀ := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨B, hB, hxB⟩ := (hpart.2.2.2 x).mp hx
    obtain ⟨y, hyB⟩ := B.row_nonempty
    exact ⟨y, (hpart.isSubBrick hB).1 hyB, hcomp B hB x hxB y hyB⟩
  · obtain ⟨B, hB, hyB⟩ := (hpart.2.2.1 y).mp hy
    obtain ⟨x, hxB⟩ := B.col_nonempty
    exact ⟨x, (hpart.isSubBrick hB).2 hxB, hcomp B hB x hxB y hyB⟩

private lemma connected_of_isAmbient_isBrickSeqPartition_chain {G : SimpleGraph V} {T₀ : Brick V}
    {blocks : List (Brick V)} (hamb : IsAmbientGraph G T₀) (hpart : IsBrickSeqPartition T₀ blocks)
    (hcomp : ∀ B ∈ blocks, IsCompleteBipartiteBrick G B)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < blocks.length),
      ∃ u ∈ blocks[i].verts, ∃ v ∈ blocks[i + 1].verts, G.Adj u v) :
    G.Connected := by
  have hreach_block : ∀ B ∈ blocks, ∀ u ∈ B.verts, ∀ v ∈ B.verts, G.Reachable u v := by
    intro B hB u hu v hv
    obtain ⟨x₀, hx₀⟩ := B.col_nonempty; obtain ⟨y₀, hy₀⟩ := B.row_nonempty
    have hux : ∀ w ∈ B.verts, G.Reachable w x₀ := fun w hw ↦ by
      rcases Brick.mem_verts.mp hw with hwC | hwR
      · exact (SimpleGraph.Adj.reachable (hcomp B hB w hwC y₀ hy₀)).trans
          (SimpleGraph.Adj.reachable (hcomp B hB x₀ hx₀ y₀ hy₀).symm)
      · exact SimpleGraph.Adj.reachable (hcomp B hB x₀ hx₀ w hwR).symm
    exact (hux u hu).trans (hux v hv).symm
  have hstep_le : ∀ d i j : ℕ, (hi : i < blocks.length) → (hj : j < blocks.length) →
      i + d = j → ∀ u ∈ blocks[i].verts, ∀ v ∈ blocks[j].verts, G.Reachable u v := by
    intro d
    induction d with
    | zero =>
      intro i j hi hj heq u hu v hv
      obtain rfl : i = j := by omega
      exact hreach_block blocks[i] (List.getElem_mem hi) u hu v hv
    | succ d ih =>
      intro i j hi hj heq u hu v hv
      have hi1 : i + 1 < blocks.length := by omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hadj⟩ := hchain i hi1
      exact ((hreach_block blocks[i] (List.getElem_mem hi) u hu w₁ hw₁).trans
        (SimpleGraph.Adj.reachable hadj)).trans
        (ih (i + 1) j hi1 hj (by omega) w₂ hw₂ v hv)
  have hpos := hpart.length_pos
  obtain ⟨x₀, hx₀⟩ := blocks[0].col_nonempty
  refine @SimpleGraph.Connected.mk V G (fun u v ↦ ?_) ⟨x₀⟩
  have huV : u ∈ T₀.verts := by
    rw [← Finset.mem_coe, hamb.2]; exact Set.mem_univ u
  have hvV : v ∈ T₀.verts := by
    rw [← Finset.mem_coe, hamb.2]; exact Set.mem_univ v
  obtain ⟨B₁, hB₁, huB₁⟩ := (hpart.verts_partition.2 u).mp huV
  obtain ⟨B₂, hB₂, hvB₂⟩ := (hpart.verts_partition.2 v).mp hvV
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB₂
  rcases le_total i j with hij | hji
  · exact hstep_le (j - i) i j hi hj (by omega) u huB₁ v hvB₂
  · exact (hstep_le (i - j) j i hj hi (by omega) v hvB₂ u huB₁).symm

private lemma card_fin_filter_Ico (n lo hi : ℕ) (hle : lo ≤ hi) (hn : hi ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ lo ≤ v.1 ∧ v.1 < hi).card = hi - lo := by
  have heq : (Finset.univ.filter fun v : Fin n ↦ lo ≤ v.1 ∧ v.1 < hi).card =
      (Finset.univ : Finset (Fin (hi - lo))).card :=
    Finset.card_bij (fun v hv ↦ ⟨v.1 - lo, by have h := (Finset.mem_filter.mp hv).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hv₁).2; have := (Finset.mem_filter.mp hv₂).2
        have := Fin.mk.inj h; omega))
      fun i _ ↦ ⟨⟨lo + i.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
  rw [heq, Finset.card_univ, Fintype.card_fin]

private def bipGraph (n a : ℕ) (edge : ℕ → ℕ → Bool) : SimpleGraph (Fin n) where
  Adj u v := (u.1 < a ∧ a ≤ v.1 ∧ edge u.1 v.1 = true) ∨
    (v.1 < a ∧ a ≤ u.1 ∧ edge v.1 u.1 = true)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

private def bipBrick (n a : ℕ) (ha : 0 < a) (hb : a < n) : Brick (Fin n) where
  row := Finset.univ.filter fun v : Fin n ↦ a ≤ v.1
  col := Finset.univ.filter fun v : Fin n ↦ v.1 < a
  row_nonempty := ⟨⟨a, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  col_nonempty := ⟨⟨0, ha.trans hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  disjoint := Finset.disjoint_left.mpr fun _ hc hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hr; omega

private lemma bipBrick_isAmbient (n a : ℕ) (edge : ℕ → ℕ → Bool) (ha : 0 < a) (hb : a < n) :
    IsAmbientGraph (bipGraph n a edge) (bipBrick n a ha hb) := by
  refine ⟨⟨Finset.disjoint_coe.mpr (bipBrick n a ha hb).disjoint, fun {u v} hadj ↦ ?_⟩,
    Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
  · rcases hadj with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩ <;> [left; right] <;>
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  · rw [Finset.mem_coe, Brick.mem_verts]
    by_cases h : v.1 < a
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)

private lemma bipBrick_col_card (n a : ℕ) (ha : 0 < a) (hb : a < n) :
    (bipBrick n a ha hb).col.card = a := by
  have heq : (bipBrick n a ha hb).col =
      Finset.univ.filter fun v : Fin n ↦ 0 ≤ v.1 ∧ v.1 < a := by ext v; simp [bipBrick]
  rw [heq, card_fin_filter_Ico n 0 a (Nat.zero_le a) hb.le, Nat.sub_zero]

private lemma bipBrick_row_card (n a : ℕ) (ha : 0 < a) (hb : a < n) :
    (bipBrick n a ha hb).row.card = n - a := by
  have heq : (bipBrick n a ha hb).row =
      Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < n := by ext v; simp [bipBrick]
  rw [heq, card_fin_filter_Ico n a n hb.le le_rfl]

private lemma cBlocks_length_le_sum_col_card {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) :
    dec.cBlocks.length ≤ (dec.cBlocks.map fun B ↦ B.col.card).sum := by
  induction dec.cBlocks with
  | nil => simp
  | cons C tl ih =>
    have := C.col_card_pos; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma dBlock_col_card_ge_two {G : SimpleGraph V} {T₀ D : Brick V}
    {dec : ExcessiveDecomp G T₀} (hdef : IsDeficient G T₀) (hD : dec.dBlock = some D) :
    2 ≤ D.col.card := by
  have hsp := (dec.dBlock_spec D hD).2.2.2
  have hdr : 1 ≤ D.row.card := D.row_card_pos
  have hdpos : 0 < deficit G T₀ := by rw [deficit_def, isDeficient_iff] at *; omega
  omega

private lemma cBlocks_length_eq_zero_of_three_cols {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hdef : IsDeficient G T₀) (hcol : T₀.col.card = 3) :
    dec.cBlocks.length = 0 := by
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp (dec.dBlock_isSome_iff.mpr hdef)
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (dec.eBlock_isSome_iff.mpr (Or.inr hdef))
  have hsum := dec.isBTF.1.sum_col_card
  rw [hD, hE, Option.toList_some, Option.toList_some,
    List.map_append, List.map_append, List.sum_append, List.sum_append] at hsum
  have hd2 := dBlock_col_card_ge_two hdef hD
  have he1 : 1 ≤ E.col.card := E.col_card_pos
  have hclen := cBlocks_length_le_sum_col_card dec
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  omega

private lemma cBlocks_length_eq_one_of_hall {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card) (hdef : IsDeficient G T₀)
    (hno : ∀ B ∈ dec.toList, NoIsolated G B) (hdef1 : deficit G T₀ = 1) (hcol : T₀.col.card = 4)
    {X_D X_E : Finset V} (hXD : X_D ⊆ T₀.col) (hXDc : X_D.card = 2)
    (hND : (neighborsInRow G T₀ X_D).card = 1)
    (hXE : X_E ⊆ T₀.col) (hXEc : X_E.card = 3)
    (hNE : (neighborsInRow G T₀ X_E).card = 2) :
    dec.cBlocks.length = 1 := by
  classical
  have hne : ¬ IsExcessive G T₀ := fun h ↦ by rw [isExcessive_iff, isDeficient_iff] at *; omega
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp (dec.dBlock_isSome_iff.mpr hdef)
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (dec.eBlock_isSome_iff.mpr (Or.inr hdef))
  have hoccD := dec.hall_deficiency_occurrences hle hne hno hXD (by omega)
  have hoccE := dec.hall_deficiency_occurrences hle hne hno hXE (by omega)
  have hDc_le : D.col.card ≤ 2 := hXDc ▸ Finset.card_le_card (hoccD.2.2.1 D hD)
  have hDc_ge : 2 ≤ D.col.card := dBlock_col_card_ge_two hdef hD
  have hEc_le : E.col.card ≤ 1 := by
    have hEsub : E.col ⊆ T₀.col \ X_E := Finset.subset_sdiff.mpr
      ⟨(dec.isBTF.1.isSubBrick (dec.eBlock_mem_toList hE)).2, (hoccE.1 E hE).symm⟩
    have hle' := Finset.card_le_card hEsub
    rw [Finset.card_sdiff_of_subset hXE, hcol, hXEc] at hle'; exact hle'
  have hEc_ge : 1 ≤ E.col.card := E.col_card_pos
  have hsum := dec.isBTF.1.sum_col_card
  rw [hD, hE, Option.toList_some, Option.toList_some,
    List.map_append, List.map_append, List.sum_append, List.sum_append] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  have hc_pos : dec.cBlocks ≠ [] := fun hnil ↦ by rw [hnil] at hsum; simp at hsum; omega
  have hclen := cBlocks_length_le_sum_col_card dec
  have h1 : 1 ≤ dec.cBlocks.length := List.length_pos_of_ne_nil hc_pos
  omega

private lemma cBlocks_length_ge_two_of_hall_split {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hne : ¬ IsExcessive G T₀) (hno : ∀ B ∈ dec.toList, NoIsolated G B)
    {X_C : Finset V} (hXC : X_C ⊆ T₀.col)
    (hdef : (X_C.card : ℤ) - ((neighborsInRow G T₀ X_C).card : ℤ) = deficit G T₀)
    {x₁ x₂ : V} (hx₁ : x₁ ∈ T₀.col) (hx₂ : x₂ ∈ T₀.col) (hx₁X : x₁ ∈ X_C) (hx₂X : x₂ ∉ X_C)
    (hnD₁ : ∀ D, dec.dBlock = some D → x₁ ∉ D.col)
    (hnD₂ : ∀ D, dec.dBlock = some D → x₂ ∉ D.col)
    (hnE₁ : ∀ E, dec.eBlock = some E → x₁ ∉ E.col)
    (hnE₂ : ∀ E, dec.eBlock = some E → x₂ ∉ E.col) :
    2 ≤ dec.cBlocks.length := by
  classical
  have hocc := dec.hall_deficiency_occurrences hle hne hno hXC hdef
  have hmemC : ∀ x ∈ T₀.col, (∀ D, dec.dBlock = some D → x ∉ D.col) →
      (∀ E, dec.eBlock = some E → x ∉ E.col) → ∃ C ∈ dec.cBlocks, x ∈ C.col :=
    fun x hx hnD hnE ↦ by
      obtain ⟨B, hB, hxB⟩ := (dec.isBTF.1.2.2.2 x).mp hx
      rcases (dec.mem_toList_iff B).mp hB with hD | ⟨i, rfl⟩ | hE
      · exact (hnD B hD hxB).elim
      · exact ⟨dec.cBlocks[i.1], List.getElem_mem i.2, hxB⟩
      · exact (hnE B hE hxB).elim
  obtain ⟨C₁, hC₁m, hx₁C⟩ := hmemC x₁ hx₁ hnD₁ hnE₁
  obtain ⟨C₂, hC₂m, hx₂C⟩ := hmemC x₂ hx₂ hnD₂ hnE₂
  by_contra hlt
  have hlen1 : dec.cBlocks.length = 1 := by
    have hpos : 0 < dec.cBlocks.length := List.length_pos_of_ne_nil (by rintro h; simp [h] at hC₁m)
    omega
  obtain ⟨C, hC⟩ := List.length_eq_one_iff.mp hlen1
  have hC₁ : C₁ = C := by rw [hC] at hC₁m; exact List.mem_singleton.mp hC₁m
  have hC₂ : C₂ = C := by rw [hC] at hC₂m; exact List.mem_singleton.mp hC₂m
  have hCeq : dec.cBlocks[(⟨0, by omega⟩ : Fin dec.cBlocks.length).1] = C := by simp [hC]
  rcases hocc.2.1 ⟨0, by omega⟩ with hemp | hsub
  · rw [hCeq] at hemp
    exact Finset.notMem_empty x₁ (hemp ▸ Finset.mem_inter.mpr ⟨hx₁X, hC₁ ▸ hx₁C⟩)
  · rw [hCeq] at hsub
    exact hx₂X (hsub (hC₂ ▸ hx₂C))

end WitnessToolkit

section ChainConstructions

private def chainEdge (d k x y : ℕ) : Bool :=
  let a := d + k + 2
  if x ≤ d then y == a
  else if x ≤ d + k then y == a + (x - d - 1) || y == a + (x - d)
  else a + k ≤ y

private lemma chainEdge_true_iff (d k x y : ℕ) :
    chainEdge d k x y = true ↔
      (x ≤ d ∧ y = d + k + 2) ∨
      (d < x ∧ x ≤ d + k ∧ (y = d + k + 2 + (x - d - 1) ∨ y = d + k + 2 + (x - d))) ∨
      (d + k < x ∧ d + k + 2 + k ≤ y) := by
  dsimp only [chainEdge]
  split_ifs with h1 h2
  · simp only [beq_iff_eq]
    constructor
    · intro h; exact Or.inl ⟨h1, h⟩
    · rintro (⟨_, h⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) <;> omega
  · simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨by omega, h2, h⟩)
    · rintro (⟨_, _⟩ | ⟨_, _, h⟩ | ⟨_, _⟩) <;> [omega; exact h; omega]
  · simp only [decide_eq_true_eq]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨by omega, h⟩)
    · rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, h⟩) <;> omega

private def chainGraph (d k e : ℕ) : SimpleGraph (Fin (d + 2 * k + e + 4)) :=
  bipGraph (d + 2 * k + e + 4) (d + k + 2) (chainEdge d k)

private def chainBrick (d k e : ℕ) : Brick (Fin (d + 2 * k + e + 4)) :=
  bipBrick (d + 2 * k + e + 4) (d + k + 2) (by omega) (by omega)

private lemma chainBrick_isAmbient (d k e : ℕ) :
    IsAmbientGraph (chainGraph d k e) (chainBrick d k e) :=
  bipBrick_isAmbient (d + 2 * k + e + 4) (d + k + 2) (chainEdge d k) (by omega) (by omega)

private lemma chainBrick_col_card (d k e : ℕ) : (chainBrick d k e).col.card = d + k + 2 :=
  bipBrick_col_card (d + 2 * k + e + 4) (d + k + 2) (by omega) (by omega)

private lemma chainBrick_row_card (d k e : ℕ) : (chainBrick d k e).row.card = k + e + 2 := by
  have h := bipBrick_row_card (d + 2 * k + e + 4) (d + k + 2) (by omega) (by omega)
  dsimp only [chainBrick]; omega

private lemma chainGraph_adj_of_lt {d k e : ℕ} {x y : Fin (d + 2 * k + e + 4)}
    (hx : x.1 < d + k + 2) (hy : d + k + 2 ≤ y.1) :
    (chainGraph d k e).Adj x y ↔ chainEdge d k x.1 y.1 = true := by
  dsimp only [chainGraph, bipGraph]
  exact ⟨fun h ↦ h.elim (fun h' ↦ h'.2.2) (fun h' ↦ by omega), fun h ↦ Or.inl ⟨hx, hy, h⟩⟩

private def chainDBlock (d k e : ℕ) : Brick (Fin (d + 2 * k + e + 4)) where
  row := {⟨d + k + 2, by omega⟩}
  col := Finset.univ.filter fun v : Fin (d + 2 * k + e + 4) ↦ v.1 ≤ d
  row_nonempty := ⟨_, Finset.mem_singleton_self _⟩
  col_nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le d⟩⟩
  disjoint := Finset.disjoint_left.mpr fun v hc hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hc hr
    have := congrArg Fin.val hr; dsimp at this; omega

private def chainCBlock (d k e i : ℕ) (hi : i < k) : Brick (Fin (d + 2 * k + e + 4)) where
  row := {⟨d + k + 2 + (i + 1), by omega⟩}
  col := {⟨d + (i + 1), by omega⟩}
  row_nonempty := ⟨_, Finset.mem_singleton_self _⟩
  col_nonempty := ⟨_, Finset.mem_singleton_self _⟩
  disjoint := Finset.disjoint_left.mpr fun v hc hr ↦ by
    simp only [Finset.mem_singleton] at hc hr
    have h1 := congrArg Fin.val hc; have h2 := congrArg Fin.val hr; dsimp at h1 h2; omega

private def chainEBlock (d k e : ℕ) : Brick (Fin (d + 2 * k + e + 4)) where
  row := Finset.univ.filter fun v : Fin (d + 2 * k + e + 4) ↦ d + 2 * k + 3 ≤ v.1
  col := {⟨d + k + 1, by omega⟩}
  row_nonempty := ⟨⟨d + 2 * k + 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  col_nonempty := ⟨_, Finset.mem_singleton_self _⟩
  disjoint := Finset.disjoint_left.mpr fun v hc hr ↦ by
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hc hr
    have := congrArg Fin.val hc; dsimp at this; omega

private def chainBlocks (d k e : ℕ) : List (Brick (Fin (d + 2 * k + e + 4))) :=
  chainDBlock d k e ::
    ((List.finRange k).map (fun i ↦ chainCBlock d k e i.1 i.2) ++ [chainEBlock d k e])

private lemma mem_chainBlocks_iff {d k e : ℕ} {B : Brick (Fin (d + 2 * k + e + 4))} :
    B ∈ chainBlocks d k e ↔
      B = chainDBlock d k e ∨ (∃ i : Fin k, chainCBlock d k e i.1 i.2 = B) ∨
        B = chainEBlock d k e := by
  simp [chainBlocks]

private lemma chainBlocks_isBrickSeqPartition (d k e : ℕ) :
    IsBrickSeqPartition (chainBrick d k e) (chainBlocks d k e) := by
  rw [isBrickSeqPartition_iff]
  refine ⟨fun B hB ↦ ?_, ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [isSubBrick_iff]; dsimp only [chainBrick, bipBrick]
    rcases mem_chainBlocks_iff.mp hB with rfl | ⟨i, rfl⟩ | rfl <;>
      refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · obtain rfl := Finset.mem_singleton.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    · simp only [chainDBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
    · obtain rfl := Finset.mem_singleton.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · simp only [chainEBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; omega
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · rw [chainBlocks, List.pairwise_cons, List.pairwise_append]
    refine ⟨fun B hB ↦ ?_, ?_, List.pairwise_singleton _ _, fun B₁ hB₁ B₂ hB₂ ↦ ?_⟩
    · rcases List.mem_append.mp hB with hC | hE
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
        exact ⟨Finset.disjoint_singleton.mpr (fun h ↦ by simp [Fin.ext_iff] at h),
          Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            obtain rfl := Finset.mem_singleton.mp hx₂
            simp only [chainDBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁; omega⟩
      · rw [List.mem_singleton.mp hE]
        exact ⟨Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
            obtain rfl := Finset.mem_singleton.mp hy₁
            simp only [chainEBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hy₂; omega,
          Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            obtain rfl := Finset.mem_singleton.mp hx₂
            simp only [chainDBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁; omega⟩
    · refine List.pairwise_map.mpr ((List.nodup_finRange k).imp fun {i j} hne ↦ ?_)
      have hv : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      exact ⟨Finset.disjoint_singleton.mpr (fun h ↦ by simp [Fin.ext_iff] at h; omega),
        Finset.disjoint_singleton.mpr (fun h ↦ by simp [Fin.ext_iff] at h; omega)⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB₁
      rw [List.mem_singleton.mp hB₂]
      exact ⟨Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
          obtain rfl := Finset.mem_singleton.mp hy₁
          simp only [chainEBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hy₂; omega,
        Finset.disjoint_singleton.mpr (fun h ↦ by simp [Fin.ext_iff] at h; omega)⟩
  · constructor
    · intro hy
      simp only [chainBrick, bipBrick, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_cases h0 : y.1 = d + k + 2
      · exact ⟨chainDBlock d k e, mem_chainBlocks_iff.mpr (Or.inl rfl),
          Finset.mem_singleton.mpr (Fin.ext h0)⟩
      · by_cases hk : y.1 < d + 2 * k + 3
        · refine ⟨chainCBlock d k e (y.1 - (d + k + 2) - 1) (by omega),
            mem_chainBlocks_iff.mpr (Or.inr (Or.inl ⟨⟨y.1 - (d + k + 2) - 1, by omega⟩, rfl⟩)),
            Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega))⟩
        · exact ⟨chainEBlock d k e, mem_chainBlocks_iff.mpr (Or.inr (Or.inr rfl)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    · rintro ⟨B, hB, hyB⟩
      simp only [chainBrick, bipBrick, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases mem_chainBlocks_iff.mp hB with rfl | ⟨i, rfl⟩ | rfl
      · obtain rfl := Finset.mem_singleton.mp hyB; dsimp; omega
      · obtain rfl := Finset.mem_singleton.mp hyB; dsimp; omega
      · simp only [chainEBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hyB; omega
  · constructor
    · intro hx
      simp only [chainBrick, bipBrick, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases h0 : x.1 ≤ d
      · exact ⟨chainDBlock d k e, mem_chainBlocks_iff.mpr (Or.inl rfl),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      · by_cases hk : x.1 < d + k + 1
        · refine ⟨chainCBlock d k e (x.1 - d - 1) (by omega),
            mem_chainBlocks_iff.mpr (Or.inr (Or.inl ⟨⟨x.1 - d - 1, by omega⟩, rfl⟩)),
            Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega))⟩
        · exact ⟨chainEBlock d k e, mem_chainBlocks_iff.mpr (Or.inr (Or.inr rfl)),
            Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega))⟩
    · rintro ⟨B, hB, hxB⟩
      simp only [chainBrick, bipBrick, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases mem_chainBlocks_iff.mp hB with rfl | ⟨i, rfl⟩ | rfl
      · simp only [chainDBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hxB; omega
      · obtain rfl := Finset.mem_singleton.mp hxB; dsimp; omega
      · obtain rfl := Finset.mem_singleton.mp hxB; dsimp; omega

private lemma chainBlocks_complete (d k e : ℕ) :
    ∀ B ∈ chainBlocks d k e, IsCompleteBipartiteBrick (chainGraph d k e) B := by
  intro B hB x hx y hy
  rcases mem_chainBlocks_iff.mp hB with rfl | ⟨i, rfl⟩ | rfl
  · simp only [chainDBlock, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx hy
    obtain rfl := hy
    exact (chainGraph_adj_of_lt (by omega) (by dsimp; omega)).mpr
      ((chainEdge_true_iff d k x.1 _).mpr (Or.inl ⟨hx, rfl⟩))
  · simp only [chainCBlock, Finset.mem_singleton] at hx hy
    obtain rfl := hx; obtain rfl := hy
    exact (chainGraph_adj_of_lt (by dsimp; omega) (by dsimp; omega)).mpr
      ((chainEdge_true_iff d k _ _).mpr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega,
        Or.inr (by dsimp; omega)⟩)))
  · simp only [chainEBlock, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy
    obtain rfl := hx
    exact (chainGraph_adj_of_lt (by dsimp; omega) (by omega)).mpr
      ((chainEdge_true_iff d k _ _).mpr (Or.inr (Or.inr ⟨by dsimp; omega, by omega⟩)))

private lemma chainBlocks_getElem_succ (d k e i : ℕ)
    (hi : i + 1 < (chainBlocks d k e).length)
    (hi' : i < ((List.finRange k).map (fun j : Fin k ↦ chainCBlock d k e j.1 j.2) ++
      [chainEBlock d k e]).length) :
    (chainBlocks d k e)[i + 1] =
      ((List.finRange k).map (fun j : Fin k ↦ chainCBlock d k e j.1 j.2) ++
        [chainEBlock d k e])[i]'hi' := rfl

private lemma chainGraph_connected (d k e : ℕ) : (chainGraph d k e).Connected := by
  refine connected_of_isAmbient_isBrickSeqPartition_chain (chainBrick_isAmbient d k e)
    (chainBlocks_isBrickSeqPartition d k e) (chainBlocks_complete d k e) fun i hi ↦ ?_
  have hlen : (chainBlocks d k e).length = k + 2 := by simp [chainBlocks]
  have hik : i ≤ k := by omega
  let u : Fin (d + 2 * k + e + 4) := ⟨d + k + 2 + i, by omega⟩
  let v : Fin (d + 2 * k + e + 4) := ⟨d + i + 1, by omega⟩
  have hu : u ∈ (chainBlocks d k e)[i].verts := by
    refine Brick.mem_verts.mpr (Or.inr ?_)
    cases i with
    | zero => simp [chainBlocks, chainDBlock, u]
    | succ m =>
      have hm : m < ((List.finRange k).map fun j : Fin k ↦ chainCBlock d k e j.1 j.2).length := by
        simp; omega
      have hm' : m < ((List.finRange k).map (fun j : Fin k ↦ chainCBlock d k e j.1 j.2) ++
          [chainEBlock d k e]).length := by simp; omega
      rw [chainBlocks_getElem_succ d k e m _ hm', List.getElem_append_left hm,
        List.getElem_map, List.getElem_finRange]
      simp [chainCBlock, u]
  have hv : v ∈ (chainBlocks d k e)[i + 1].verts := by
    refine Brick.mem_verts.mpr (Or.inl ?_)
    have hi'' : i < ((List.finRange k).map (fun j : Fin k ↦ chainCBlock d k e j.1 j.2) ++
        [chainEBlock d k e]).length := by simp; omega
    rw [chainBlocks_getElem_succ d k e i hi hi'']
    by_cases hlt : i < k
    · have hi' : i < ((List.finRange k).map fun j : Fin k ↦ chainCBlock d k e j.1 j.2).length := by
        simp; omega
      rw [List.getElem_append_left hi', List.getElem_map, List.getElem_finRange]
      simp [chainCBlock, v, Nat.add_assoc]
    · obtain rfl : k = i := by omega
      have hlk : ((List.finRange k).map fun j : Fin k ↦ chainCBlock d k e j.1 j.2).length ≤ k := by
        simp
      rw [List.getElem_append_right hlk]
      simp [chainEBlock, v]
  have hadj : (chainGraph d k e).Adj v u := by
    refine (chainGraph_adj_of_lt (by dsimp [v]; omega) (by dsimp [u]; omega)).mpr
      ((chainEdge_true_iff d k _ _).mpr ?_)
    by_cases hlt : i < k
    · exact Or.inr (Or.inl ⟨by dsimp [v]; omega, by dsimp [v]; omega,
        Or.inl (by dsimp [u, v]; omega)⟩)
    · exact Or.inr (Or.inr ⟨by dsimp [v]; omega, by dsimp [u]; omega⟩)
  exact ⟨u, hu, v, hv, hadj.symm⟩

private lemma chain_alphaP_eq (d k e : ℕ) :
    alphaP (chainGraph d k e) (chainBrick d k e) = k + e + 2 + d := by
  have hup := alphaP_le_of_isBrickSeqPartition_complete
    (chainBlocks_isBrickSeqPartition d k e) (chainBlocks_complete d k e)
  have hrow := chainBrick_row_card d k e
  have hDcol : (chainDBlock d k e).col.card = d + 1 := by
    have heq : (chainDBlock d k e).col =
        Finset.univ.filter fun v : Fin (d + 2 * k + e + 4) ↦ 0 ≤ v.1 ∧ v.1 < d + 1 := by
      ext v; simp [chainDBlock]
    rw [heq, card_fin_filter_Ico _ 0 (d + 1) (Nat.zero_le _) (by omega), Nat.sub_zero]
  have hDrow : (chainDBlock d k e).row.card = 1 := Finset.card_singleton _
  have hEcol : (chainEBlock d k e).col.card = 1 := Finset.card_singleton _
  have hErow : 1 ≤ (chainEBlock d k e).row.card := (chainEBlock d k e).row_card_pos
  have hCsum : (((List.finRange k).map fun i ↦ chainCBlock d k e i.1 i.2).map
      fun B ↦ B.col.card - B.row.card).sum = 0 :=
    List.sum_eq_zero fun x hx ↦ by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB; simp [chainCBlock]
  have hsum : ((chainBlocks d k e).map fun B ↦ B.col.card - B.row.card).sum = d := by
    rw [chainBlocks, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      hCsum, List.map_singleton, List.sum_singleton, hDcol, hDrow, hEcol]; omega
  rw [hrow, hsum] at hup
  let V₀ : Brick (Fin (d + 2 * k + e + 4)) :=
    { row := Finset.univ.filter fun v ↦ d + k + 3 ≤ v.1
      col := Finset.univ.filter fun v ↦ v.1 ≤ d
      row_nonempty := ⟨⟨d + k + 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      col_nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
      disjoint := Finset.disjoint_left.mpr fun v hc hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hr; omega }
  have hV₀ : IsHole (chainGraph d k e) (chainBrick d k e) V₀ := by
    rw [isHole_iff, isProperBrick_iff, isDotFree_iff]
    refine ⟨⟨⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩, ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩⟩,
      fun x hx y hy hadj ↦ ?_⟩
    · simp only [V₀, chainBrick, bipBrick, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      omega
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨d + k + 2, by omega⟩ : Fin _),
        by dsimp [chainBrick, bipBrick]; omega⟩)
      simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
    · simp only [V₀, chainBrick, bipBrick, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨d + k + 1, by omega⟩ : Fin _),
        by dsimp [chainBrick, bipBrick]; omega⟩)
      simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
    · simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have he := (chainEdge_true_iff d k x.1 y.1).mp
        ((chainGraph_adj_of_lt (by omega) (by omega)).mp hadj)
      omega
  have hV₀r : V₀.row.card = k + e + 1 := by
    have heq : V₀.row = Finset.univ.filter fun v : Fin (d + 2 * k + e + 4) ↦
        d + k + 3 ≤ v.1 ∧ v.1 < d + 2 * k + e + 4 := by ext v; simp [V₀]
    rw [heq, card_fin_filter_Ico _ (d + k + 3) (d + 2 * k + e + 4) (by omega) le_rfl]; omega
  have hV₀c : V₀.col.card = d + 1 := hDcol
  have hlo : k + e + 2 + d ≤ alphaP (chainGraph d k e) (chainBrick d k e) := by
    have hvc : V₀.vcount = k + e + 2 + d := by rw [Brick.vcount_def, hV₀r, hV₀c]; omega
    exact hvc ▸ hV₀.vcount_le_alphaP
  omega

private def chainColPrefix (d k e m : ℕ) : Finset (Fin (d + 2 * k + e + 4)) :=
  Finset.univ.filter fun v ↦ v.1 ≤ d + m

private lemma chainColPrefix_subset (d k e m : ℕ) (hm : m ≤ k) :
    chainColPrefix d k e m ⊆ (chainBrick d k e).col := fun v hv ↦ by
  simp only [chainColPrefix, chainBrick, bipBrick, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv ⊢
  omega

private lemma chainColPrefix_card (d k e m : ℕ) (hm : m ≤ k) :
    (chainColPrefix d k e m).card = d + m + 1 := by
  have heq : chainColPrefix d k e m =
      Finset.univ.filter fun v : Fin (d + 2 * k + e + 4) ↦ 0 ≤ v.1 ∧ v.1 < d + m + 1 := by
    ext v; simp [chainColPrefix]
  rw [heq, card_fin_filter_Ico _ 0 (d + m + 1) (Nat.zero_le _) (by omega), Nat.sub_zero]

private lemma chain_neighborsInRow_prefix_card (d k e m : ℕ) (hm : m ≤ k) :
    (neighborsInRow (chainGraph d k e) (chainBrick d k e) (chainColPrefix d k e m)).card =
      m + 1 := by
  let R := Finset.univ.filter fun v : Fin (d + 2 * k + e + 4) ↦
    d + k + 2 ≤ v.1 ∧ v.1 < d + k + 2 + (m + 1)
  have heq : neighborsInRow (chainGraph d k e) (chainBrick d k e) (chainColPrefix d k e m) = R := by
    ext y
    rw [mem_neighborsInRow]
    simp only [R, chainBrick, bipBrick, chainColPrefix, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hy, x, hx, hadj⟩
      have he := (chainEdge_true_iff d k x.1 y.1).mp
        ((chainGraph_adj_of_lt (by omega) hy).mp hadj)
      refine ⟨hy, ?_⟩
      rcases he with ⟨_, hy0⟩ | ⟨_, _, h | h⟩ | ⟨h1, _⟩ <;> omega
    · rintro ⟨hy1, hy2⟩
      refine ⟨hy1, ⟨d + (y.1 - (d + k + 2)), by omega⟩, by dsimp; omega,
        (chainGraph_adj_of_lt (by dsimp; omega) hy1).mpr ((chainEdge_true_iff d k _ _).mpr ?_)⟩
      by_cases hy0 : y.1 = d + k + 2
      · exact Or.inl ⟨by dsimp; omega, hy0⟩
      · exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp; omega)⟩)
  rw [heq, card_fin_filter_Ico _ (d + k + 2) (d + k + 2 + (m + 1)) (by omega) (by omega)]
  omega

private lemma chain_def_basic (k e : ℕ) (he : 1 ≤ e) :
    (chainBrick 1 k e).col.card ≤ (chainBrick 1 k e).row.card ∧
      NoIsolated (chainGraph 1 k e) (chainBrick 1 k e) ∧
      IsDeficient (chainGraph 1 k e) (chainBrick 1 k e) ∧
      ¬ IsExcessive (chainGraph 1 k e) (chainBrick 1 k e) ∧
      deficit (chainGraph 1 k e) (chainBrick 1 k e) = 1 ∧
      imbalanceClass (chainBrick 1 k e) = if e = 1 then .balanced else .unbalanced := by
  have hcol := chainBrick_col_card 1 k e
  have hrow := chainBrick_row_card 1 k e
  have hle : (chainBrick 1 k e).col.card ≤ (chainBrick 1 k e).row.card := by omega
  have hno := noIsolated_of_isBrickSeqPartition_complete
    (chainBlocks_isBrickSeqPartition 1 k e) (chainBlocks_complete 1 k e)
  have halpha := chain_alphaP_eq 1 k e
  have hdef : IsDeficient (chainGraph 1 k e) (chainBrick 1 k e) := by
    rw [isDeficient_iff, characteristic_of_le hle, hrow, halpha]; omega
  have hne : ¬ IsExcessive (chainGraph 1 k e) (chainBrick 1 k e) := fun h ↦ by
    rw [isExcessive_iff, isDeficient_iff] at *; omega
  have hdef1 : deficit (chainGraph 1 k e) (chainBrick 1 k e) = 1 := by
    rw [deficit_eq_sub, (chainBrick 1 k e).long_of_le hle, hrow, halpha]; omega
  refine ⟨hle, hno, hdef, hne, hdef1, ?_⟩
  split_ifs with he1
  · exact imbalanceClass_of_isBalanced (by rw [Brick.isBalanced_iff]; omega)
  · exact imbalanceClass_of_not_isBalanced (by rw [Brick.isBalanced_iff]; omega)

private lemma chainBrick_not_isCompleteBipartiteBrick (d k e : ℕ) :
    ¬ IsCompleteBipartiteBrick (chainGraph d k e) (chainBrick d k e) := by
  intro hcomp
  let x : Fin (d + 2 * k + e + 4) := ⟨0, by omega⟩
  let y : Fin (d + 2 * k + e + 4) := ⟨d + k + 3, by omega⟩
  have hx : x ∈ (chainBrick d k e).col :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [x]; omega⟩
  have hy : y ∈ (chainBrick d k e).row :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [y]; omega⟩
  have hadj := hcomp x hx y hy
  have he := (chainEdge_true_iff d k x.1 y.1).mp
    ((chainGraph_adj_of_lt (by dsimp [x]; omega) (by dsimp [y]; omega)).mp hadj)
  dsimp [x, y] at he
  omega

end ChainConstructions

section ElevenWitnesses

private abbrev RealizableTriple (t : ImbalanceClass × CharClass × CCountClass) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (T₀ : Brick (Fin n))
    (hle : T₀.col.card ≤ T₀.row.card),
    IsAmbientGraph G T₀ ∧ G.Connected ∧ NoIsolated G T₀ ∧
      ¬ IsCompleteBipartiteBrick G T₀ ∧
      structTriple (excessiveDecomp (G := G) hle).1 = t

private lemma balExcOne_witness : RealizableTriple (.balanced, .excessive, .one) := by
  obtain ⟨hamb, hno, hconn, hnc, hbal, hmexc, _⟩ := k33MinusEdge_embeddedDigraph_noninjective
  have hle : k33MinusEdgeBrick.col.card ≤ k33MinusEdgeBrick.row.card := hbal.le
  have hexc : IsExcessive k33MinusEdgeGraph k33MinusEdgeBrick :=
    (isExcessive_iff_exists_isMExcessive _ _).mpr ⟨1, hmexc⟩
  have hirr := excessive_irreducible_of_toList hexc (classicalMaxHoleAlg k33MinusEdgeGraph)
    (excessiveDecomp (G := k33MinusEdgeGraph) hle).1
    ((excessiveDecomp (G := k33MinusEdgeGraph) hle).2.trans (btfDecomp_def _ _))
  refine ⟨6, k33MinusEdgeGraph, k33MinusEdgeBrick, hle, hamb, hconn, hno, hnc, ?_⟩
  rw [structTriple_def]
  exact Prod.ext (imbalanceClass_of_isBalanced hbal)
    (Prod.ext (charClass_of_isExcessive hexc) (hirr.2.1 hbal).2.2)

private lemma unbalExcZero_witness : RealizableTriple (.unbalanced, .excessive, .zero) := by
  obtain ⟨hamb, hvert, hno, hconn, hnc, hmexc, _⟩ := threeExcessiveNonExpandingBrick_properties
  have hle : threeExcessiveNonExpandingBrick.col.card ≤ _ := hvert.le
  have hnb : ¬ threeExcessiveNonExpandingBrick.IsBalanced := fun h ↦ by
    rw [Brick.isVertical_iff] at hvert; rw [Brick.isBalanced_iff] at h; omega
  have hexc : IsExcessive threeExcessiveNonExpandingGraph threeExcessiveNonExpandingBrick :=
    (isExcessive_iff_exists_isMExcessive _ _).mpr ⟨3, hmexc⟩
  have hirr := excessive_irreducible_of_toList hexc
    (classicalMaxHoleAlg threeExcessiveNonExpandingGraph)
    (excessiveDecomp (G := threeExcessiveNonExpandingGraph) hle).1
    ((excessiveDecomp (G := threeExcessiveNonExpandingGraph) hle).2.trans (btfDecomp_def _ _))
  refine ⟨8, threeExcessiveNonExpandingGraph, threeExcessiveNonExpandingBrick,
    hle, hamb, hconn, hno, hnc, ?_⟩
  rw [structTriple_def]
  exact Prod.ext (imbalanceClass_of_not_isBalanced hnb)
    (Prod.ext (charClass_of_isExcessive hexc) (hirr.2.2 hnb).2.2)

private lemma p4_witness : RealizableTriple (.balanced, .liminal, .many) := by
  obtain ⟨hamb, hbal, _, hno, hnc, _, _, hlim, _, _⟩ := p4Brick_counterexample
  have hle : p4Brick.col.card ≤ p4Brick.row.card := hbal.le
  have hconn : p4Graph.Connected := ⟨fun u v ↦ by
    have hto0 : ∀ x : Fin 4, p4Graph.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact (SimpleGraph.Adj.reachable (by decide : p4Graph.Adj 1 3)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (hto0 u).trans (hto0 v).symm⟩
  refine ⟨4, p4Graph, p4Brick, hle, hamb, hconn, hno, hnc, ?_⟩
  rw [structTriple_def]
  exact Prod.ext (imbalanceClass_of_isBalanced hbal)
    (Prod.ext (charClass_of_isLiminal hlim) ((liminal_core_cCountClass _ hlim).2 hbal))

private lemma unbalLimOne_witness : RealizableTriple (.unbalanced, .liminal, .one) := by
  have hcol := chainBrick_col_card 0 0 1
  have hrow := chainBrick_row_card 0 0 1
  have hle : (chainBrick 0 0 1).col.card ≤ (chainBrick 0 0 1).row.card := by omega
  have hnb : ¬ (chainBrick 0 0 1).IsBalanced := by rw [Brick.isBalanced_iff]; omega
  have hno := noIsolated_of_isBrickSeqPartition_complete
    (chainBlocks_isBrickSeqPartition 0 0 1) (chainBlocks_complete 0 0 1)
  have hlim : IsLiminal (chainGraph 0 0 1) (chainBrick 0 0 1) := by
    rw [isLiminal_iff, characteristic_of_le hle, hrow, chain_alphaP_eq]; omega
  set dec := (excessiveDecomp (G := chainGraph 0 0 1) hle).1
  have h1 : 1 ≤ dec.cBlocks.length := (liminal_core dec hlim).1
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (dec.eBlock_isSome_iff.mpr (Or.inl hnb))
  have hsum := dec.isBTF.1.sum_col_card
  rw [hE, Option.toList_some, List.map_append, List.map_append,
    List.sum_append, List.sum_append] at hsum
  have hE1 : 1 ≤ E.col.card := E.col_card_pos
  have hclen := cBlocks_length_le_sum_col_card dec
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  refine ⟨5, chainGraph 0 0 1, chainBrick 0 0 1, hle, chainBrick_isAmbient 0 0 1,
    chainGraph_connected 0 0 1, hno, chainBrick_not_isCompleteBipartiteBrick 0 0 1, ?_⟩
  rw [structTriple_def]
  exact Prod.ext (imbalanceClass_of_not_isBalanced hnb)
    (Prod.ext (charClass_of_isLiminal hlim) ((cCountClass_eq_one_iff dec).mpr (by omega)))

private lemma unbalLimMany_witness : RealizableTriple (.unbalanced, .liminal, .many) := by
  have hcol := chainBrick_col_card 0 1 1
  have hrow := chainBrick_row_card 0 1 1
  have hle : (chainBrick 0 1 1).col.card ≤ (chainBrick 0 1 1).row.card := by omega
  have hnb : ¬ (chainBrick 0 1 1).IsBalanced := by rw [Brick.isBalanced_iff]; omega
  have hno := noIsolated_of_isBrickSeqPartition_complete
    (chainBlocks_isBrickSeqPartition 0 1 1) (chainBlocks_complete 0 1 1)
  have hlim : IsLiminal (chainGraph 0 1 1) (chainBrick 0 1 1) := by
    rw [isLiminal_iff, characteristic_of_le hle, hrow, chain_alphaP_eq]; omega
  have hne : ¬ IsExcessive (chainGraph 0 1 1) (chainBrick 0 1 1) := fun h ↦ by
    rw [isExcessive_iff, isLiminal_iff] at *; omega
  have hdef0 : deficit (chainGraph 0 1 1) (chainBrick 0 1 1) = 0 := by
    rw [deficit_def, isLiminal_iff.mp hlim, neg_zero]
  set dec := (excessiveDecomp (G := chainGraph 0 1 1) hle).1
  have hno_b := forall_noIsolated_excessiveDecomp hle hno
  have hoccE := dec.hall_deficiency_occurrences hle hne hno_b (chainColPrefix_subset 0 1 1 1 le_rfl)
    (by rw [chainColPrefix_card 0 1 1 1 le_rfl, chain_neighborsInRow_prefix_card 0 1 1 1 le_rfl,
      hdef0]; omega)
  have hnD : ∀ D, dec.dBlock = some D → ∀ x, x ∉ D.col := fun D hD x _ ↦ by
    have := dec.dBlock_isSome_iff.mp (by simp [hD]); rw [isDeficient_iff, isLiminal_iff] at *; omega
  have hnE : ∀ E, dec.eBlock = some E → (0 : Fin 7) ∉ E.col ∧ (1 : Fin 7) ∉ E.col :=
    fun E hE ↦ by
      have hd := Finset.disjoint_left.mp (hoccE.1 E hE)
      exact ⟨fun h ↦ hd (by simp [chainColPrefix]) h, fun h ↦ hd (by simp [chainColPrefix]) h⟩
  have hge2 := cBlocks_length_ge_two_of_hall_split dec hle hne hno_b
    (chainColPrefix_subset 0 1 1 0 (Nat.zero_le 1))
    (by rw [chainColPrefix_card 0 1 1 0 (Nat.zero_le 1),
      chain_neighborsInRow_prefix_card 0 1 1 0 (Nat.zero_le 1), hdef0]; omega)
    (x₁ := 0) (x₂ := 1)
    (chainColPrefix_subset 0 1 1 0 (Nat.zero_le 1) (by simp [chainColPrefix]))
    (chainColPrefix_subset 0 1 1 1 le_rfl (by simp [chainColPrefix]))
    (by simp [chainColPrefix]) (by simp [chainColPrefix])
    (fun D hD ↦ hnD D hD 0) (fun D hD ↦ hnD D hD 1)
    (fun E hE ↦ (hnE E hE).1) (fun E hE ↦ (hnE E hE).2)
  refine ⟨7, chainGraph 0 1 1, chainBrick 0 1 1, hle, chainBrick_isAmbient 0 1 1,
    chainGraph_connected 0 1 1, hno, chainBrick_not_isCompleteBipartiteBrick 0 1 1, ?_⟩
  rw [structTriple_def]
  exact Prod.ext (imbalanceClass_of_not_isBalanced hnb)
    (Prod.ext (charClass_of_isLiminal hlim) ((cCountClass_eq_many_iff dec).mpr hge2))

private lemma chainDefZero_witness {e : ℕ} (he : 1 ≤ e) {a : ImbalanceClass}
    (ha : a = if e = 1 then .balanced else .unbalanced) :
    RealizableTriple (a, .deficient, .zero) := by
  subst ha
  obtain ⟨hle, hno, hdef, _, _, himb⟩ := chain_def_basic 0 e he
  have hce := cBlocks_length_eq_zero_of_three_cols
    (excessiveDecomp (G := chainGraph 1 0 e) hle).1 hdef (chainBrick_col_card 1 0 e)
  refine ⟨_, chainGraph 1 0 e, chainBrick 1 0 e, hle, chainBrick_isAmbient 1 0 e,
    chainGraph_connected 1 0 e, hno, chainBrick_not_isCompleteBipartiteBrick 1 0 e, ?_⟩
  rw [structTriple_def]
  exact Prod.ext himb
    (Prod.ext (charClass_of_isDeficient hdef) ((cCountClass_eq_zero_iff _).mpr hce))

private lemma chainDefOne_witness {e : ℕ} (he : 1 ≤ e) {a : ImbalanceClass}
    (ha : a = if e = 1 then .balanced else .unbalanced) :
    RealizableTriple (a, .deficient, .one) := by
  subst ha
  obtain ⟨hle, hno, hdef, _, hdef1, himb⟩ := chain_def_basic 1 e he
  have hce := cBlocks_length_eq_one_of_hall (excessiveDecomp (G := chainGraph 1 1 e) hle).1 hle hdef
    (forall_noIsolated_excessiveDecomp hle hno) hdef1 (chainBrick_col_card 1 1 e)
    (chainColPrefix_subset 1 1 e 0 (Nat.zero_le 1))
    (chainColPrefix_card 1 1 e 0 (Nat.zero_le 1))
    (chain_neighborsInRow_prefix_card 1 1 e 0 (Nat.zero_le 1))
    (chainColPrefix_subset 1 1 e 1 le_rfl)
    (chainColPrefix_card 1 1 e 1 le_rfl)
    (chain_neighborsInRow_prefix_card 1 1 e 1 le_rfl)
  refine ⟨_, chainGraph 1 1 e, chainBrick 1 1 e, hle, chainBrick_isAmbient 1 1 e,
    chainGraph_connected 1 1 e, hno, chainBrick_not_isCompleteBipartiteBrick 1 1 e, ?_⟩
  rw [structTriple_def]
  exact Prod.ext himb
    (Prod.ext (charClass_of_isDeficient hdef) ((cCountClass_eq_one_iff _).mpr hce))

private lemma chainDefMany_witness {e : ℕ} (he : 1 ≤ e) {a : ImbalanceClass}
    (ha : a = if e = 1 then .balanced else .unbalanced) :
    RealizableTriple (a, .deficient, .many) := by
  subst ha
  obtain ⟨hle, hno, hdef, hne, hdef1, himb⟩ := chain_def_basic 2 e he
  set dec := (excessiveDecomp (G := chainGraph 1 2 e) hle).1
  have hno_b := forall_noIsolated_excessiveDecomp hle hno
  have hoccD := dec.hall_deficiency_occurrences hle hne hno_b
    (chainColPrefix_subset 1 2 e 0 (Nat.zero_le 2))
    (by rw [chainColPrefix_card 1 2 e 0 (Nat.zero_le 2),
      chain_neighborsInRow_prefix_card 1 2 e 0 (Nat.zero_le 2), hdef1]; omega)
  have hoccE := dec.hall_deficiency_occurrences hle hne hno_b
    (chainColPrefix_subset 1 2 e 2 le_rfl)
    (by rw [chainColPrefix_card 1 2 e 2 le_rfl,
      chain_neighborsInRow_prefix_card 1 2 e 2 le_rfl, hdef1]; omega)
  let x₂ : Fin (1 + 2 * 2 + e + 4) := ⟨2, by omega⟩
  let x₃ : Fin (1 + 2 * 2 + e + 4) := ⟨3, by omega⟩
  have hx₂ : x₂ ∈ chainColPrefix 1 2 e 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [x₂]; omega⟩
  have hx₃ : x₃ ∉ chainColPrefix 1 2 e 1 := fun h ↦ by
    have := (Finset.mem_filter.mp h).2; dsimp [x₃] at this; omega
  have hge2 := cBlocks_length_ge_two_of_hall_split dec hle hne hno_b
    (chainColPrefix_subset 1 2 e 1 (by omega))
    (by rw [chainColPrefix_card 1 2 e 1 (by omega),
      chain_neighborsInRow_prefix_card 1 2 e 1 (by omega), hdef1]; omega)
    (x₁ := x₂) (x₂ := x₃) (chainColPrefix_subset 1 2 e 1 (by omega) hx₂)
    (chainColPrefix_subset 1 2 e 2 le_rfl
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [x₃]; omega⟩)) hx₂ hx₃
    (fun D hD h ↦ by
      have := (Finset.mem_filter.mp (hoccD.2.2.1 D hD h)).2; dsimp [x₂] at this; omega)
    (fun D hD h ↦ by
      have := (Finset.mem_filter.mp (hoccD.2.2.1 D hD h)).2; dsimp [x₃] at this; omega)
    (fun E hE h ↦ Finset.disjoint_left.mp (hoccE.1 E hE)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [x₂]; omega⟩) h)
    (fun E hE h ↦ Finset.disjoint_left.mp (hoccE.1 E hE)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [x₃]; omega⟩) h)
  refine ⟨_, chainGraph 1 2 e, chainBrick 1 2 e, hle, chainBrick_isAmbient 1 2 e,
    chainGraph_connected 1 2 e, hno, chainBrick_not_isCompleteBipartiteBrick 1 2 e, ?_⟩
  rw [structTriple_def]
  exact Prod.ext himb
    (Prod.ext (charClass_of_isDeficient hdef) ((cCountClass_eq_many_iff dec).mpr hge2))

end ElevenWitnesses

/-- Realizability of all eleven valid structural classes by finite connected isolated-free ambient
non-complete bipartite graphs on `Fin n`. -/
theorem class_realizable :
    ∀ t : ImbalanceClass × CharClass × CCountClass, IsValidClass t →
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (T₀ : Brick (Fin n))
        (hle : T₀.col.card ≤ T₀.row.card),
        IsAmbientGraph G T₀ ∧ G.Connected ∧ NoIsolated G T₀ ∧
          ¬ IsCompleteBipartiteBrick G T₀ ∧
          structTriple (excessiveDecomp (G := G) hle).1 = t := by
  rintro ⟨a, b, c⟩ ht
  cases a <;> cases b <;> cases c <;>
    try exact absurd ht (by decide)
  · exact balExcOne_witness
  · exact p4_witness
  · exact chainDefZero_witness (e := 1) le_rfl (by decide)
  · exact chainDefOne_witness (e := 1) le_rfl (by decide)
  · exact chainDefMany_witness (e := 1) le_rfl (by decide)
  · exact unbalExcZero_witness
  · exact unbalLimOne_witness
  · exact unbalLimMany_witness
  · exact chainDefZero_witness (e := 2) (by omega) (by decide)
  · exact chainDefOne_witness (e := 2) (by omega) (by decide)
  · exact chainDefMany_witness (e := 2) (by omega) (by decide)

/-- Equivalence between `IsValidClass t` and realizability by a finite connected isolated-free
ambient non-complete bipartite brick. -/
theorem isValidClass_iff_realizable (t : ImbalanceClass × CharClass × CCountClass) :
    IsValidClass t ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (T₀ : Brick (Fin n))
        (hle : T₀.col.card ≤ T₀.row.card),
        IsAmbientGraph G T₀ ∧ G.Connected ∧ NoIsolated G T₀ ∧
          ¬ IsCompleteBipartiteBrick G T₀ ∧
          structTriple (excessiveDecomp (G := G) hle).1 = t :=
  ⟨class_realizable t, fun ⟨_, G, T₀, hle, _, _, _, _, hst⟩ ↦
    hst ▸ main_classification_valid_of_toList (classicalMaxHoleAlg G)
      (excessiveDecomp (G := G) hle).1
      ((excessiveDecomp (G := G) hle).2.trans (btfDecomp_def G T₀))⟩

end ClassRealizability

end Papers.arxiv_2608_20051
