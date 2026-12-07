module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Siejwa, "Closure operators on
   semilattice-ordered semigroups and spectrality of induced operations", arXiv:2607.25674 (v2),
   https://arxiv.org/abs/2607.25674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_25674.SemigroupClosures

import Mathlib.Data.Fintype.Basic

/-!
# Join-Bi-Ideals and the Join-Bi-Ideal Closure Operator

This module formalizes Section 5, Subsection 5.3 (*Join-bi-ideal closure*, `main.tex:618-705`) of
Damian Siejwa, *Closure operators on semilattice-ordered semigroups and spectrality of induced
operations* (`arXiv:2607.25674v2`):

1. Join-bi-ideals (`IsJoinBiIdeal`), stability under arbitrary intersections
   (`isJoinBiIdeal_sInter`, `isJoinBiIdeal_iInter`), and the join-bi-ideal closure operator
   (`joinBiIdealClosure`).
2. Comparison `√[∨] A ⊆ A^dj ⊆ ℬ(A)` (`join_radical_is_contained_in_bi_ideal`), absorption
   identities (`joinRadical_absorption`), and algebraicity (`join_bi_ideal_closure_is_algebraic`).
3. Distributive lattices under meet and join (`DistribLatticeInfSemigroup`,
   `isSpectralMap_inducedMap_distribLattice`), where join-bi-ideals coincide with lattice ideals
   and `⋆` is intersection (hence spectral).
4. Three-element counterexample (`ThreeElemSemigroup`, `isJoinBiIdeal_threeElemSemigroup_iff`,
   `join_bi_ideal_closure_is_not_multiplicative`) showing `joinBiIdealClosure` need not be
   multiplicative.

## Main declarations

- `Papers.«arxiv-2607.25674».IsJoinBiIdeal`
- `Papers.«arxiv-2607.25674».isJoinBiIdeal_sInter`
- `Papers.«arxiv-2607.25674».isJoinBiIdeal_iInter`
- `Papers.«arxiv-2607.25674».joinBiIdealClosure`
- `Papers.«arxiv-2607.25674».join_radical_is_contained_in_bi_ideal`
- `Papers.«arxiv-2607.25674».joinRadical_absorption`
- `Papers.«arxiv-2607.25674».join_bi_ideal_closure_is_algebraic`
- `Papers.«arxiv-2607.25674».DistribLatticeInfSemigroup`
- `Papers.«arxiv-2607.25674».isSpectralMap_inducedMap_distribLattice`
- `Papers.«arxiv-2607.25674».ThreeElemSemigroup`
- `Papers.«arxiv-2607.25674».isJoinBiIdeal_threeElemSemigroup_iff`
- `Papers.«arxiv-2607.25674».join_bi_ideal_closure_is_not_multiplicative`

## Source correspondence

- `main.tex` (`arXiv:2607.25674v2`), Subsection 5.3
  (`main.tex:618-705`):
  - Definition 5.10 (`main.tex:622-630`, `\label{definition_join_bi_ideal}`): `IsJoinBiIdeal`.
  - Proposition 5.11 (`main.tex:633-641`): `isJoinBiIdeal_sInter`, `isJoinBiIdeal_iInter`,
    `joinBiIdealClosure`.
  - Proposition 5.12 (`main.tex:642-647`, `\label{join_radical_is_contained_in_bi_ideal}`):
    `join_radical_is_contained_in_bi_ideal`.
  - Proposition 5.13 (`main.tex:649-659`): `joinRadical_absorption`.
  - Proposition 5.14 (`main.tex:661-670`, `\label{join_bi_ideal_closure_is_algebraic}`):
    `join_bi_ideal_closure_is_algebraic`.
  - Example 5.15 (`main.tex:671-691`): `DistribLatticeInfSemigroup`,
    `DistribLatticeInfSemigroup.joinBiIdealClosure_eq_downwardJoinClosure`,
    `DistribLatticeInfSemigroup.carrier_inducedOp`,
    `isSpectralMap_inducedMap_distribLattice`.
  - Example 5.16 (`main.tex:692-704`, `\label{join_bi_ideal_closure_is_not_multiplicative}`):
    `ThreeElemSemigroup`, `isJoinBiIdeal_threeElemSemigroup_iff`,
    `join_bi_ideal_closure_is_not_multiplicative`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25674

open Set
open scoped Pointwise

/-! ### Join-bi-ideals and the join-bi-ideal closure operator -/

/-- A *join-bi-ideal* of a semilattice-ordered semigroup `S` is a subset `B ⊆ S` that is downward
closed (`IsLowerSet B`), closed under finite joins (`SupClosed B`), closed under multiplication
(`B * B ⊆ B`), and satisfies the bi-ideal condition `B * univ * B ⊆ B`. -/
structure IsJoinBiIdeal {S : Type*} [Semigroup S] [SemilatticeSup S] (B : Set S) : Prop where
  /-- Downward closure condition `↓B = B`. -/
  isLowerSet : IsLowerSet B
  /-- Finite-join closure condition `B^∨ = B`. -/
  supClosed : SupClosed B
  /-- Subsemigroup condition `B * B ⊆ B`. -/
  mul_subset : B * B ⊆ B
  /-- Two-sided sandwich condition `B * S * B ⊆ B`. -/
  biIdeal_subset : B * (Set.univ : Set S) * B ⊆ B

/-- Equivalence of `IsJoinBiIdeal B` with the four closure-equation conditions `↓B = B`,
`B^∨ = B`, `B * B ⊆ B`, and `B * S * B ⊆ B`. -/
theorem isJoinBiIdeal_iff {S : Type*} [Semigroup S] [SemilatticeSup S] (B : Set S) :
    IsJoinBiIdeal B ↔
      downwardClosure B = B ∧ supClosure B = B ∧ B * B ⊆ B ∧ B * (Set.univ : Set S) * B ⊆ B := by
  have hdown : downwardClosure B = B ↔ IsLowerSet B :=
    ⟨fun h ↦ h ▸ downwardClosure.isClosed_closure B,
      fun h ↦ (downwardClosure_isClosed_iff.2 h).closure_eq⟩
  rw [hdown, supClosure_eq_self]
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The intersection of any set of join-bi-ideals is a join-bi-ideal. -/
theorem isJoinBiIdeal_sInter {S : Type*} [Semigroup S] [SemilatticeSup S]
    {ℬ : Set (Set S)} (hℬ : ∀ B ∈ ℬ, IsJoinBiIdeal B) :
    IsJoinBiIdeal (⋂₀ ℬ) where
  isLowerSet _ _ hxy hy B hB := (hℬ B hB).isLowerSet hxy (hy B hB)
  supClosed := supClosed_sInter fun B hB ↦ (hℬ B hB).supClosed
  mul_subset := by
    rintro _ ⟨u, hu, v, hv, rfl⟩ B hB
    exact (hℬ B hB).mul_subset (Set.mul_mem_mul (hu B hB) (hv B hB))
  biIdeal_subset := by
    rintro _ ⟨_, ⟨u, hu, s, hs, rfl⟩, v, hv, rfl⟩ B hB
    exact (hℬ B hB).biIdeal_subset (Set.mul_mem_mul (Set.mul_mem_mul (hu B hB) hs) (hv B hB))

/-- The indexed intersection of any family of join-bi-ideals is a join-bi-ideal. -/
theorem isJoinBiIdeal_iInter {S ι : Type*} [Semigroup S] [SemilatticeSup S]
    {F : ι → Set S} (hF : ∀ i, IsJoinBiIdeal (F i)) :
    IsJoinBiIdeal (⋂ i, F i) := by
  rw [← Set.sInter_range]
  exact isJoinBiIdeal_sInter (by rintro _ ⟨i, rfl⟩; exact hF i)

/-- Join-bi-ideal closure operator `A ↦ ℬ(A)`, sending each subset `A ⊆ S` to the smallest
join-bi-ideal containing `A`. -/
def joinBiIdealClosure {S : Type*} [Semigroup S] [SemilatticeSup S] :
    ClosureOperator (Set S) :=
  ClosureOperator.ofCompletePred IsJoinBiIdeal fun _ ↦ isJoinBiIdeal_sInter

@[simp]
theorem joinBiIdealClosure_isClosed_iff {S : Type*} [Semigroup S] [SemilatticeSup S]
    {B : Set S} : joinBiIdealClosure.IsClosed B ↔ IsJoinBiIdeal B :=
  Iff.rfl

theorem isJoinBiIdeal_joinBiIdealClosure {S : Type*} [Semigroup S] [SemilatticeSup S]
    (A : Set S) : IsJoinBiIdeal (joinBiIdealClosure A) :=
  joinBiIdealClosure.isClosed_closure A

/-- Explicit intersection description `ℬ(A) = ⋂₀ {B ⊆ S | IsJoinBiIdeal B ∧ A ⊆ B}`. -/
theorem joinBiIdealClosure_eq_sInter {S : Type*} [Semigroup S] [SemilatticeSup S] (A : Set S) :
    joinBiIdealClosure A = ⋂₀ {B : Set S | IsJoinBiIdeal B ∧ A ⊆ B} := by
  apply Set.Subset.antisymm
  · exact Set.subset_sInter fun B ⟨hB, hAB⟩ ↦ joinBiIdealClosure.closure_min hAB hB
  · exact Set.sInter_subset_of_mem
      ⟨isJoinBiIdeal_joinBiIdealClosure A, joinBiIdealClosure.le_closure A⟩

/-- For every subset `A ⊆ S` of a semilattice-ordered semigroup, `√[∨] A ⊆ A^dj ⊆ ℬ(A)`. -/
theorem join_radical_is_contained_in_bi_ideal {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (A : Set S) :
    joinRadicalClosure A ⊆ downwardJoinClosure A ∧
      downwardJoinClosure A ⊆ joinBiIdealClosure A := by
  have hdj_closed := downwardJoinClosure.isClosed_closure A
  obtain ⟨hdj_low, _⟩ := downwardJoinClosure_isClosed_iff.1 hdj_closed
  have h1 : joinRadicalClosure A ⊆ downwardJoinClosure A := by
    calc
      joinRadicalClosure A ⊆ joinRadicalClosure (downwardJoinClosure A) :=
        joinRadicalClosure.monotone (downwardJoinClosure.le_closure A)
      _ = downwardJoinClosure A := join_radical_doesnt_change_downsets hdj_low
  have hbi := isJoinBiIdeal_joinBiIdealClosure A
  have hbi_dj : downwardJoinClosure.IsClosed (joinBiIdealClosure A) :=
    downwardJoinClosure_isClosed_iff.2 ⟨hbi.isLowerSet, hbi.supClosed⟩
  have h2 : downwardJoinClosure A ⊆ joinBiIdealClosure A :=
    downwardJoinClosure.closure_min (joinBiIdealClosure.le_closure A) hbi_dj
  exact ⟨h1, h2⟩

/-- Absorption identities between `joinRadicalClosure`, `joinBiIdealClosure`, and
`downwardJoinClosure`:
1. `√[∨] ℬ(A) = ℬ(A) = ℬ(√[∨] A)`,
2. `√[∨] (A^dj) = A^dj = (√[∨] A)^dj`. -/
theorem joinRadical_absorption {S : Type*} [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (A : Set S) :
    (joinRadicalClosure (joinBiIdealClosure A) = joinBiIdealClosure A ∧
      joinBiIdealClosure (joinRadicalClosure A) = joinBiIdealClosure A) ∧
    (joinRadicalClosure (downwardJoinClosure A) = downwardJoinClosure A ∧
      downwardJoinClosure (joinRadicalClosure A) = downwardJoinClosure A) := by
  obtain ⟨hrad_dj, hdj_bi⟩ := join_radical_is_contained_in_bi_ideal A
  have hrad_bi : joinRadicalClosure A ⊆ joinBiIdealClosure A := hrad_dj.trans hdj_bi
  have hbi1 : joinRadicalClosure (joinBiIdealClosure A) = joinBiIdealClosure A :=
    join_radical_doesnt_change_downsets (isJoinBiIdeal_joinBiIdealClosure A).isLowerSet
  have hbi2 : joinBiIdealClosure (joinRadicalClosure A) = joinBiIdealClosure A :=
    Set.Subset.antisymm
      ((joinBiIdealClosure.monotone hrad_bi).trans (joinBiIdealClosure.idempotent A).le)
      (joinBiIdealClosure.monotone (joinRadicalClosure.le_closure A))
  have hdj_low : IsLowerSet (downwardJoinClosure A) :=
    (downwardJoinClosure_isClosed_iff.1 (downwardJoinClosure.isClosed_closure A)).1
  have hdj1 : joinRadicalClosure (downwardJoinClosure A) = downwardJoinClosure A :=
    join_radical_doesnt_change_downsets hdj_low
  have hdj2 : downwardJoinClosure (joinRadicalClosure A) = downwardJoinClosure A :=
    Set.Subset.antisymm
      ((downwardJoinClosure.monotone hrad_dj).trans (downwardJoinClosure.idempotent A).le)
      (downwardJoinClosure.monotone (joinRadicalClosure.le_closure A))
  exact ⟨⟨hbi1, hbi2⟩, ⟨hdj1, hdj2⟩⟩

/-- For any semigroup `S` equipped with a join-semilattice operation, the join-bi-ideal closure
operator `ℬ` is algebraic. -/
theorem join_bi_ideal_closure_is_algebraic (S : Type*) [Semigroup S] [SemilatticeSup S] :
    IsAlgebraicClosure (joinBiIdealClosure : ClosureOperator (Set S)) := by
  classical
  intro A
  let B : Set S := ⋃ (F : Finset S) (_ : (F : Set S) ⊆ A), joinBiIdealClosure (F : Set S)
  have hAB : A ⊆ B := by
    intro a ha
    refine Set.mem_iUnion₂.2 ⟨{a}, by simpa using ha, ?_⟩
    exact joinBiIdealClosure.le_closure _ (Finset.mem_coe.2 (Finset.mem_singleton_self a))
  have hB_bi : IsJoinBiIdeal B :=
    { isLowerSet := by
        intro x y hyx hxB
        obtain ⟨F, hFA, hxF⟩ := Set.mem_iUnion₂.1 hxB
        exact Set.mem_iUnion₂.2
          ⟨F, hFA, (isJoinBiIdeal_joinBiIdealClosure (F : Set S)).isLowerSet hyx hxF⟩
      supClosed := by
        intro z hz w hw
        obtain ⟨G, hGA, hzG⟩ := Set.mem_iUnion₂.1 hz
        obtain ⟨H, hHA, hwH⟩ := Set.mem_iUnion₂.1 hw
        let K : Finset S := G ∪ H
        have hKA : (K : Set S) ⊆ A := by
          rw [Finset.coe_union]
          exact Set.union_subset hGA hHA
        have hzK : z ∈ joinBiIdealClosure (K : Set S) :=
          joinBiIdealClosure.monotone (by simp [K]) hzG
        have hwK : w ∈ joinBiIdealClosure (K : Set S) :=
          joinBiIdealClosure.monotone (by simp [K]) hwH
        exact Set.mem_iUnion₂.2
          ⟨K, hKA, (isJoinBiIdeal_joinBiIdealClosure (K : Set S)).supClosed hzK hwK⟩
      mul_subset := by
        rintro _ ⟨z, hz, w, hw, rfl⟩
        obtain ⟨G, hGA, hzG⟩ := Set.mem_iUnion₂.1 hz
        obtain ⟨H, hHA, hwH⟩ := Set.mem_iUnion₂.1 hw
        let K : Finset S := G ∪ H
        have hKA : (K : Set S) ⊆ A := by
          rw [Finset.coe_union]
          exact Set.union_subset hGA hHA
        have hzK : z ∈ joinBiIdealClosure (K : Set S) :=
          joinBiIdealClosure.monotone (by simp [K]) hzG
        have hwK : w ∈ joinBiIdealClosure (K : Set S) :=
          joinBiIdealClosure.monotone (by simp [K]) hwH
        exact Set.mem_iUnion₂.2 ⟨K, hKA,
          (isJoinBiIdeal_joinBiIdealClosure (K : Set S)).mul_subset (Set.mul_mem_mul hzK hwK)⟩
      biIdeal_subset := by
        rintro _ ⟨_, ⟨z, hz, s, hs, rfl⟩, w, hw, rfl⟩
        obtain ⟨G, hGA, hzG⟩ := Set.mem_iUnion₂.1 hz
        obtain ⟨H, hHA, hwH⟩ := Set.mem_iUnion₂.1 hw
        let K : Finset S := G ∪ H
        have hKA : (K : Set S) ⊆ A := by
          rw [Finset.coe_union]
          exact Set.union_subset hGA hHA
        have hzK : z ∈ joinBiIdealClosure (K : Set S) :=
          joinBiIdealClosure.monotone (by simp [K]) hzG
        have hwK : w ∈ joinBiIdealClosure (K : Set S) :=
          joinBiIdealClosure.monotone (by simp [K]) hwH
        exact Set.mem_iUnion₂.2 ⟨K, hKA,
          (isJoinBiIdeal_joinBiIdealClosure (K : Set S)).biIdeal_subset
            (Set.mul_mem_mul (Set.mul_mem_mul hzK hs) hwK)⟩ }
  exact Set.Subset.antisymm
    (joinBiIdealClosure.closure_min hAB (joinBiIdealClosure_isClosed_iff.2 hB_bi))
    (Set.iUnion₂_subset fun F hFA ↦ joinBiIdealClosure.monotone hFA)

/-! ### Distributive lattices under meet and join, and three-element counterexample -/

/-- A distributive lattice `L` viewed as a semilattice-ordered semigroup with `x * y := x ⊓ y` and
join `x ⊔ y`. -/
@[ext]
structure DistribLatticeInfSemigroup (L : Type*) where
  /-- Underlying lattice element. -/
  val : L

namespace DistribLatticeInfSemigroup

variable {L : Type*} [DistribLattice L]

instance instSemigroup : Semigroup (DistribLatticeInfSemigroup L) where
  mul x y := ⟨x.val ⊓ y.val⟩
  mul_assoc x y z := DistribLatticeInfSemigroup.ext (inf_assoc x.val y.val z.val)

instance instSemilatticeSup : SemilatticeSup (DistribLatticeInfSemigroup L) where
  sup x y := ⟨x.val ⊔ y.val⟩
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := DistribLatticeInfSemigroup.ext (le_antisymm h1 h2)
  le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
  le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
  sup_le _ _ _ := sup_le

instance instIsSemilatticeOrderedSemigroup [Nonempty L] :
    IsSemilatticeOrderedSemigroup (DistribLatticeInfSemigroup L) where
  nonempty := Nonempty.map DistribLatticeInfSemigroup.mk ‹Nonempty L›
  mul_sup x y z := DistribLatticeInfSemigroup.ext (inf_sup_left x.val y.val z.val)
  sup_mul x y z := DistribLatticeInfSemigroup.ext (inf_sup_right x.val y.val z.val)

/-- In `DistribLatticeInfSemigroup L`, a subset is a join-bi-ideal if and only if it is a (possibly
empty) lattice ideal (`IsLowerSet B ∧ SupClosed B`). -/
theorem isJoinBiIdeal_iff_ideal (B : Set (DistribLatticeInfSemigroup L)) :
    IsJoinBiIdeal B ↔ IsLowerSet B ∧ SupClosed B := by
  constructor
  · exact fun h ↦ ⟨h.isLowerSet, h.supClosed⟩
  · rintro ⟨hlow, hsup⟩
    refine ⟨hlow, hsup, ?_, ?_⟩
    · rintro _ ⟨x, hx, y, _, rfl⟩
      exact hlow (inf_le_left (a := x.val) (b := y.val)) hx
    · rintro _ ⟨_, ⟨x, hx, s, _, rfl⟩, y, _, rfl⟩
      have hle : (x.val ⊓ s.val) ⊓ y.val ≤ x.val :=
        (inf_le_left (a := x.val ⊓ s.val) (b := y.val)).trans
          (inf_le_left (a := x.val) (b := s.val))
      exact hlow hle hx

/-- On `DistribLatticeInfSemigroup L`, `joinBiIdealClosure` coincides with `downwardJoinClosure`. -/
theorem joinBiIdealClosure_eq_downwardJoinClosure :
    (joinBiIdealClosure : ClosureOperator (Set (DistribLatticeInfSemigroup L))) =
      downwardJoinClosure := by
  ext A x
  have hclosed_eq : ∀ B : Set (DistribLatticeInfSemigroup L),
      joinBiIdealClosure.IsClosed B ↔ downwardJoinClosure.IsClosed B := by
    intro B
    rw [joinBiIdealClosure_isClosed_iff, isJoinBiIdeal_iff_ideal, downwardJoinClosure_isClosed_iff]
  have h1 : joinBiIdealClosure A ⊆ downwardJoinClosure A :=
    joinBiIdealClosure.closure_min (downwardJoinClosure.le_closure A)
      ((hclosed_eq _).2 (downwardJoinClosure.isClosed_closure A))
  have h2 : downwardJoinClosure A ⊆ joinBiIdealClosure A :=
    downwardJoinClosure.closure_min (joinBiIdealClosure.le_closure A)
      ((hclosed_eq _).1 (joinBiIdealClosure.isClosed_closure A))
  exact ⟨fun hx ↦ h1 hx, fun hx ↦ h2 hx⟩

/-- On `DistribLatticeInfSemigroup L`, the binary operation induced by `joinBiIdealClosure` is set
intersection: `(I ⋆ J).carrier = I.carrier ∩ J.carrier`. -/
theorem carrier_inducedOp (I J :
    ClosedSpace (joinBiIdealClosure : ClosureOperator (Set (DistribLatticeInfSemigroup L)))) :
    (inducedOp joinBiIdealClosure I J).carrier = I.carrier ∩ J.carrier := by
  have hI : IsLowerSet I.carrier ∧ SupClosed I.carrier :=
    (isJoinBiIdeal_iff_ideal I.carrier).1 (joinBiIdealClosure_isClosed_iff.1 I.2)
  have hJ : IsLowerSet J.carrier ∧ SupClosed J.carrier :=
    (isJoinBiIdeal_iff_ideal J.carrier).1 (joinBiIdealClosure_isClosed_iff.1 J.2)
  have hinter_closed : joinBiIdealClosure.IsClosed (I.carrier ∩ J.carrier) :=
    joinBiIdealClosure_isClosed_iff.2 ((isJoinBiIdeal_iff_ideal _).2
      ⟨hI.1.inter hJ.1, hI.2.inter hJ.2⟩)
  rw [Papers.arxiv_2607_25674.carrier_inducedOp]
  apply Set.Subset.antisymm
  · refine joinBiIdealClosure.closure_min ?_ hinter_closed
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨hI.1 (inf_le_left (a := x.val) (b := y.val)) hx,
      hJ.1 (inf_le_right (a := x.val) (b := y.val)) hy⟩
  · intro x ⟨hxI, hxJ⟩
    have hxmul : x ∈ I.carrier * J.carrier := by
      refine ⟨x, hxI, x, hxJ, ?_⟩
      exact DistribLatticeInfSemigroup.ext (inf_idem x.val)
    exact joinBiIdealClosure.le_closure _ hxmul

end DistribLatticeInfSemigroup

/-- For any distributive lattice `L`, the binary operation induced by `joinBiIdealClosure` on
`ClosedSpace joinBiIdealClosure` is spectral. -/
theorem isSpectralMap_inducedMap_distribLattice (L : Type*) [DistribLattice L] :
    IsSpectralMap
      (inducedMap (joinBiIdealClosure : ClosureOperator (Set (DistribLatticeInfSemigroup L)))) := by
  rw [criterion_for_joint_spectrality (join_bi_ideal_closure_is_algebraic _)]
  intro F
  refine ⟨{(F, F)}, fun I J ↦ ?_⟩
  rw [DistribLatticeInfSemigroup.carrier_inducedOp, Set.subset_inter_iff]
  simp

/-- The three-element semigroup `S = {0, 1, 2}` with `0 * y = 0`, `1 * y = y`, `2 * y = 2`, and
join `x ⊔ y := max(x, y)`. -/
inductive ThreeElemSemigroup : Type
  /-- Bottom left-zero element `0`. -/
  | zero : ThreeElemSemigroup
  /-- Left-identity middle element `1`. -/
  | one : ThreeElemSemigroup
  /-- Top left-zero element `2`. -/
  | two : ThreeElemSemigroup
  deriving DecidableEq

namespace ThreeElemSemigroup

/-- Multiplication on `ThreeElemSemigroup`: `0 * y = 0`, `1 * y = y`, `2 * y = 2`. -/
def mul : ThreeElemSemigroup → ThreeElemSemigroup → ThreeElemSemigroup
  | .zero, _ => .zero
  | .one, y => y
  | .two, _ => .two

/-- Order rank embedding `ThreeElemSemigroup → ℕ` sending `0, 1, 2` to `0, 1, 2`. -/
def rank : ThreeElemSemigroup → ℕ
  | .zero => 0
  | .one => 1
  | .two => 2

private lemma rank_injective : Function.Injective rank := by
  intro x y h
  cases x <;> cases y <;> simp [rank] at h <;> rfl

/-- Join operation `max` on `ThreeElemSemigroup`. -/
def sup : ThreeElemSemigroup → ThreeElemSemigroup → ThreeElemSemigroup
  | .zero, y => y
  | x, .zero => x
  | .one, y => y
  | x, .one => x
  | .two, .two => .two

private lemma rank_sup (x y : ThreeElemSemigroup) : rank (sup x y) = max (rank x) (rank y) := by
  cases x <;> cases y <;> rfl

instance instSemigroup : Semigroup ThreeElemSemigroup where
  mul := mul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

instance instSemilatticeSup : SemilatticeSup ThreeElemSemigroup where
  sup := sup
  le x y := rank x ≤ rank y
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := by exact rank_injective (le_antisymm h1 h2)
  le_sup_left x y := by rw [rank_sup]; exact le_max_left _ _
  le_sup_right x y := by rw [rank_sup]; exact le_max_right _ _
  sup_le _ _ _ hxz hyz := by rw [rank_sup]; exact max_le hxz hyz

instance instIsSemilatticeOrderedSemigroup : IsSemilatticeOrderedSemigroup ThreeElemSemigroup where
  nonempty := ⟨.zero⟩
  mul_sup x y z := by cases x <;> cases y <;> cases z <;> rfl
  sup_mul x y z := by cases x <;> cases y <;> cases z <;> rfl

end ThreeElemSemigroup

/-- Exact classification of join-bi-ideals of `ThreeElemSemigroup`: the only join-bi-ideals are
`∅`, `{0}`, and `univ`. -/
theorem isJoinBiIdeal_threeElemSemigroup_iff (B : Set ThreeElemSemigroup) :
    IsJoinBiIdeal B ↔ B = ∅ ∨ B = {.zero} ∨ B = Set.univ := by
  constructor
  · intro hB
    by_cases h2 : ThreeElemSemigroup.two ∈ B
    · refine Or.inr (Or.inr (Set.eq_univ_of_forall fun x ↦ ?_))
      have hle : x ≤ ThreeElemSemigroup.two := by cases x <;> decide
      exact hB.isLowerSet hle h2
    · by_cases h1 : ThreeElemSemigroup.one ∈ B
      · exfalso
        have hmem : ThreeElemSemigroup.two ∈ B * (Set.univ : Set ThreeElemSemigroup) * B := by
          refine ⟨ThreeElemSemigroup.one * ThreeElemSemigroup.two,
            ⟨ThreeElemSemigroup.one, h1, ThreeElemSemigroup.two, Set.mem_univ _, rfl⟩,
            ThreeElemSemigroup.one, h1, rfl⟩
        exact h2 (hB.biIdeal_subset hmem)
      · by_cases h0 : ThreeElemSemigroup.zero ∈ B
        · refine Or.inr (Or.inl (Set.Subset.antisymm (fun x hx ↦ ?_)
            (Set.singleton_subset_iff.2 h0)))
          cases x with
          | zero => exact Set.mem_singleton _
          | one => exact False.elim (h1 hx)
          | two => exact False.elim (h2 hx)
        · refine Or.inl (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
          cases x with
          | zero => exact h0 hx
          | one => exact h1 hx
          | two => exact h2 hx
  · rintro (rfl | rfl | rfl)
    · exact
        { isLowerSet := isLowerSet_empty
          supClosed := supClosed_empty
          mul_subset := by simp
          biIdeal_subset := by simp }
    · refine
        { isLowerSet := fun x y hxy hx ↦ ?_
          supClosed := supClosed_singleton
          mul_subset := ?_
          biIdeal_subset := ?_ }
      · obtain rfl : x = .zero := Set.mem_singleton_iff.1 hx
        cases y with
        | zero => exact Set.mem_singleton _
        | one => exfalso; exact absurd hxy (by decide)
        | two => exfalso; exact absurd hxy (by decide)
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        obtain rfl := Set.mem_singleton_iff.1 ha
        obtain rfl := Set.mem_singleton_iff.1 hb
        exact Set.mem_singleton _
      · rintro _ ⟨_, ⟨a, ha, _, _, rfl⟩, b, hb, rfl⟩
        obtain rfl := Set.mem_singleton_iff.1 ha
        obtain rfl := Set.mem_singleton_iff.1 hb
        exact Set.mem_singleton _
    · exact
        { isLowerSet := isLowerSet_univ
          supClosed := supClosed_univ
          mul_subset := Set.subset_univ _
          biIdeal_subset := Set.subset_univ _ }

/-- On `ThreeElemSemigroup`, for `A = {1}` and `B = {0}` we have `ℬ(A * B) = {0}` whereas
`ℬ(ℬ(A) * ℬ(B)) = univ`, so `joinBiIdealClosure` is not multiplicative. -/
theorem join_bi_ideal_closure_is_not_multiplicative :
    joinBiIdealClosure (({ThreeElemSemigroup.one} : Set ThreeElemSemigroup) * {.zero}) =
        {.zero} ∧
      joinBiIdealClosure (joinBiIdealClosure ({ThreeElemSemigroup.one} : Set ThreeElemSemigroup) *
        joinBiIdealClosure ({.zero} : Set ThreeElemSemigroup)) = Set.univ ∧
      ¬ IsMultiplicativeClosure
        (joinBiIdealClosure : ClosureOperator (Set ThreeElemSemigroup)) := by
  have hb0 : joinBiIdealClosure ({ThreeElemSemigroup.zero} : Set ThreeElemSemigroup) = {.zero} :=
    (joinBiIdealClosure_isClosed_iff.2
      ((isJoinBiIdeal_threeElemSemigroup_iff _).2 (Or.inr (Or.inl rfl)))).closure_eq
  have hb1 : joinBiIdealClosure ({ThreeElemSemigroup.one} : Set ThreeElemSemigroup) = Set.univ := by
    have hbi := isJoinBiIdeal_joinBiIdealClosure ({ThreeElemSemigroup.one} : Set ThreeElemSemigroup)
    have h1mem : ThreeElemSemigroup.one ∈
        joinBiIdealClosure ({ThreeElemSemigroup.one} : Set ThreeElemSemigroup) :=
      joinBiIdealClosure.le_closure _ (Set.mem_singleton _)
    rcases (isJoinBiIdeal_threeElemSemigroup_iff _).1 hbi with h0 | hz | huniv
    · rw [h0] at h1mem; exact False.elim h1mem
    · rw [hz] at h1mem; cases Set.mem_singleton_iff.1 h1mem
    · exact huniv
  have h1 : joinBiIdealClosure (({ThreeElemSemigroup.one} : Set ThreeElemSemigroup) * {.zero}) =
      {.zero} := by
    have hmul : ({ThreeElemSemigroup.one} : Set ThreeElemSemigroup) * {.zero} = {.zero} := by
      rw [Set.singleton_mul_singleton]
      rfl
    rw [hmul, hb0]
  have h2 : joinBiIdealClosure
      (joinBiIdealClosure ({ThreeElemSemigroup.one} : Set ThreeElemSemigroup) *
        joinBiIdealClosure ({.zero} : Set ThreeElemSemigroup)) = Set.univ := by
    rw [hb1, hb0]
    have htwo_mem : ThreeElemSemigroup.two ∈
        (Set.univ : Set ThreeElemSemigroup) * {ThreeElemSemigroup.zero} :=
      ⟨.two, Set.mem_univ _, .zero, Set.mem_singleton _, rfl⟩
    have htwo_cl : ThreeElemSemigroup.two ∈
        joinBiIdealClosure ((Set.univ : Set ThreeElemSemigroup) * {.zero}) :=
      joinBiIdealClosure.le_closure _ htwo_mem
    have hbi := isJoinBiIdeal_joinBiIdealClosure ((Set.univ : Set ThreeElemSemigroup) * {.zero})
    rcases (isJoinBiIdeal_threeElemSemigroup_iff _).1 hbi with h0 | hz | huniv
    · rw [h0] at htwo_cl; exact False.elim htwo_cl
    · rw [hz] at htwo_cl; cases Set.mem_singleton_iff.1 htwo_cl
    · exact huniv
  refine ⟨h1, h2, ?_⟩
  intro hmult
  have heq := hmult ({ThreeElemSemigroup.one} : Set ThreeElemSemigroup) {.zero}
  rw [h1, h2] at heq
  have hmem : ThreeElemSemigroup.two ∈ ({ThreeElemSemigroup.zero} : Set ThreeElemSemigroup) := by
    rw [heq]
    exact Set.mem_univ _
  cases Set.mem_singleton_iff.1 hmem

end Papers.arxiv_2607_25674
