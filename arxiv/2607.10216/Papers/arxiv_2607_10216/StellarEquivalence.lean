module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garett Cunningham, Daniel Zach, Stefan
   Friedl, "Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean",
   arXiv:2607.10216 (v1), https://arxiv.org/abs/2607.10216. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10216.JoinsAndCones
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Equivalence

import Mathlib.Logic.Relation

/-!
# Stellar Subdivisions, Stellar Welds, and Stellar Equivalence

This module formalizes Section 3 and Section 3.1 of Garett Cunningham, Daniel Zach, and Stefan
Friedl, *Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean*
(`arXiv:2607.10216v1`), under standard Lean axioms on TauCeti's
`PreAbstractSimplicialComplex.stellarSubdivision`, `IsStellarMove`, and `StellarEquivalent`.

## Main declarations

- `Papers.arxiv_2607_10216.simplicialJoinProj_link_simplexBoundary_eq`,
  `stellarSubdivision_eq_sup_joinProj`: join-projection characterization of the closed-star
  boundary and decomposition of `stellarSubdivision` as `deletion K s ⊔ ((link K s ⋆ ∂s) ⋆ {x})`.
- `Papers.arxiv_2607_10216.stellarWeld_faces`, `stellarWeld_faces_deletion`: explicit face
  characterizations of a stellar weld inverting `stellarSubdivision`.
- `Papers.arxiv_2607_10216.StellarMove`, `StellarMove.symm`, `StellarMove.refl`,
  `stellarMove_iff`: single stellar moves (subdivision, weld, simplicial isomorphism).
- `Papers.arxiv_2607_10216.StellarEquiv`, `StellarEquiv.equivalence`,
  `isStellarMove_to_stellarMove`, `stellarEquivalent_to_stellarEquiv`: reflexive-transitive closure
  of stellar moves, `calc` support, and bridges from TauCeti's `IsStellarMove` and
  `StellarEquivalent`.
- `Papers.arxiv_2607_10216.stellarSubdivision_injective_image`, `stellarMove_exists_iso`,
  `stellarEquiv_iso`: transport of stellar subdivisions, stellar moves, and stellar equivalence
  across simplicial isomorphisms when an ambient injection `f : E → F` exists.
- `Papers.arxiv_2607_10216.stellarCoe_stellarSubdivision`,
  `stellarCoe_stellarSubdivision_of_mem`: sharp repair of simplicial-coercion equivariance for
  stellar subdivisions under `(s : Set E) ⊆ K.vertices` and `φ.coe x ∉ φ.image.vertices`.

## Source correspondence

- `main.tex`, `arXiv:2607.10216v1` (Section 3 and Section 3.1, lines 593–683):
  - Lines 595–607: `simplicialJoinProj_link_simplexBoundary_eq`,
    `stellarSubdivision_eq_sup_joinProj`.
  - Lines 610–621 (`stellarWeld_faces`): `stellarWeld_faces`, `stellarWeld_faces_deletion`.
  - Lines 630–637: `StellarMove`, `StellarEquiv`, `instTransStellarEquiv`.
  - Lines 643–675 (`stellarEquiv_iso`, `stellarMove_exists_iso`,
    `stellarSubdivision_injective_image`): `stellarEquiv_iso`, `stellarMove_exists_iso`,
    `stellarSubdivision_injective_image`.
  - Lines 677–682 (`stellarCoe_stellarSubdivision`): sharp repaired forms
    `stellarCoe_stellarSubdivision` and `stellarCoe_stellarSubdivision_of_mem`.

## Formalization Notes

- Proposition 3.4 (`main.tex:677-682`) asserts `φ(σ_s K) = σ_{φ(s)} φ(K)` without requiring
  `(s : Set E) ⊆ K.vertices` or freshness `φ(x) ∉ V(φ(K))`. See
  `Papers/arxiv_2607_10216/ErrataCounterexamples.lean` (`erratum_stellarCoe_stellarSubdivision`)
  for a counterexample; `stellarCoe_stellarSubdivision` formalizes the sharp repaired statement.
-/

public section

namespace Papers.arxiv_2607_10216

open Finset PreAbstractSimplicialComplex Set

section SubdivisionAndWeld

variable (𝕜 : Type*) [DecidableEq 𝕜] [Semiring 𝕜] [Nontrivial 𝕜]

/-- The join projection of `link K s` and `simplexBoundary s` is the boundary of the closed star
`closedStar K s ⊓ deletion K s` for any face `s ∈ K`. -/
theorem simplicialJoinProj_link_simplexBoundary_eq {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) :
    simplicialJoinProj 𝕜 (link K s) (simplexBoundary s) = closedStar K s ⊓ deletion K s := by
  apply SetLike.ext
  intro ρ
  rw [simplicialJoinProj_mem, mem_closedStar_inf_deletion_iff_sdiff hs]
  constructor
  · rintro ⟨t, ht, u, hu, rfl, hne⟩
    have hρne : (t ∪ u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hdis : Disjoint t s := by
      rcases ht with htL | rfl
      · exact (mem_link.mp htL).2.1
      · exact Finset.disjoint_empty_left s
    have hu_sub : u ⊆ s := by
      rcases hu with huB | rfl
      · exact (mem_simplexBoundary.mp huB).2.subset
      · exact Finset.empty_subset s
    have hu_ssub : u ⊂ s := by
      rcases hu with huB | rfl
      · exact (mem_simplexBoundary.mp huB).2
      · exact Finset.empty_ssubset.mpr (K.isRelLowerSet_faces hs).1
    have hinter : (t ∪ u) ∩ s = u := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdis,
        Finset.empty_union, Finset.inter_eq_left.mpr hu_sub]
    have hsdiff : (t ∪ u) \ s = t := by
      rw [Finset.union_sdiff_distrib, hdis.sdiff_eq_left,
        Finset.sdiff_eq_empty_iff_subset.mpr hu_sub, Finset.union_empty]
    refine ⟨hρne, hinter.symm ▸ hu_ssub, ?_⟩
    rw [hsdiff]
    exact ht.symm
  · rintro ⟨hρne, hinter, hsdiff⟩
    refine ⟨ρ \ s, hsdiff.symm, ρ ∩ s, ?_, (Finset.sdiff_union_inter ρ s).symm, ?_⟩
    · by_cases hiu : ρ ∩ s = ∅
      · exact Or.inr hiu
      · exact Or.inl (mem_simplexBoundary.mpr ⟨Finset.nonempty_iff_ne_empty.mpr hiu, hinter⟩)
    · rw [Finset.sdiff_union_inter]
      exact hρne.ne_empty

/-- A stellar subdivision `stellarSubdivision K s x` at a face `s ∈ K` with fresh vertex
`x ∉ K.vertices` decomposes as the union of the deletion `deletion K s` and the join projection
of `link K s ⋆ ∂s` with `{x}`. -/
theorem stellarSubdivision_eq_sup_joinProj {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {x : E}
    (hx : x ∉ K.vertices) :
    stellarSubdivision K s x =
      deletion K s ⊔
        simplicialJoinProj 𝕜 (simplicialJoinProj 𝕜 (link K s) (simplexBoundary s))
          (simplex {x}) := by
  rw [simplicialJoinProj_link_simplexBoundary_eq 𝕜 hs]
  apply SetLike.ext
  intro τ
  change τ ∈ stellarSubdivision K s x ↔
    τ ∈ deletion K s ∨
      τ ∈ simplicialJoinProj 𝕜 (closedStar K s ⊓ deletion K s) (simplex {x})
  rw [mem_stellarSubdivision_iff, mem_deletion, simplicialJoinProj_mem]
  have hx_not_del : ∀ {a : Finset E}, a ∈ closedStar K s ⊓ deletion K s → x ∉ a := by
    intro a ha
    exact notMem_face_of_notMem_vertices hx (deletion_le (mem_inf.mp ha).2)
  have hu_simp : ∀ {u : Finset E}, (u ∈ simplex {x} ∨ u = ∅) ↔ u = {x} ∨ u = ∅ := by
    intro u
    constructor
    · rintro (hu | rfl)
      · exact Or.inl ((mem_simplex.mp hu).1.subset_singleton_iff.mp (mem_simplex.mp hu).2)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl (self_mem_simplex.mpr (Finset.singleton_nonempty x))
      · exact Or.inr rfl
  constructor
  · rintro (⟨hxt, htK, hst⟩ | ⟨hxt, hst, hK⟩)
    · exact Or.inl ⟨htK, hst⟩
    · refine Or.inr ⟨τ.erase x, ?_, {x}, Or.inl (self_mem_simplex.mpr
        (Finset.singleton_nonempty x)), ?_, ?_⟩
      · by_cases hne : τ.erase x = ∅
        · exact Or.inr hne
        · refine Or.inl (mem_inf.mpr ⟨mem_closedStar.mpr ⟨?_, hK⟩, mem_deletion.mpr ⟨?_, hst⟩⟩)
          · exact (K.isRelLowerSet_faces hK).2 Finset.subset_union_left
              (Finset.nonempty_iff_ne_empty.mpr hne)
          · exact (K.isRelLowerSet_faces hK).2 Finset.subset_union_left
              (Finset.nonempty_iff_ne_empty.mpr hne)
      · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hxt]
      · simp
  · rintro (⟨htK, hst⟩ | ⟨t, ht, u, hu, rfl, hne⟩)
    · exact Or.inl ⟨notMem_face_of_notMem_vertices hx htK, htK, hst⟩
    · have ht_not_x : x ∉ t := by
        rcases ht with htB | rfl
        · exact hx_not_del htB
        · exact Finset.notMem_empty x
      rcases hu_simp.mp hu with rfl | rfl
      · have hxtu : x ∈ t ∪ {x} := Finset.mem_union_right t (Finset.mem_singleton_self x)
        have herase : (t ∪ {x}).erase x = t := by
          rw [Finset.union_comm, ← Finset.insert_eq]
          exact Finset.erase_insert ht_not_x
        refine Or.inr ⟨hxtu, ?_, ?_⟩
        · rw [herase]
          rcases ht with htB | rfl
          · exact (mem_deletion.mp (mem_inf.mp htB).2).2
          · exact fun hsub ↦ (K.isRelLowerSet_faces hs).1.ne_empty (Finset.subset_empty.mp hsub)
        · rw [herase]
          rcases ht with htB | rfl
          · exact (mem_closedStar.mp (mem_inf.mp htB).1).2
          · rwa [Finset.empty_union]
      · rw [Finset.union_empty] at hne ⊢
        rcases ht with htB | rfl
        · exact Or.inl ⟨ht_not_x, deletion_le (mem_inf.mp htB).2,
            (mem_deletion.mp (mem_inf.mp htB).2).2⟩
        · exact (hne rfl).elim

/-- Face-set description of a stellar weld recovering `K` from `stellarSubdivision K s x` when
`s ∈ K` and `x ∉ K.vertices`. -/
theorem stellarWeld_faces {E : Type*} [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    {s : Finset E} (hs : s ∈ K) {x : E} (hx : x ∉ K.vertices) :
    K.faces =
      {t | t ∈ stellarSubdivision K s x ∧ x ∉ t} ∪
        {u | ∃ t ∈ stellarSubdivision K s x, x ∈ t ∧ u = s ∪ (t \ {x})} := by
  ext u
  change u ∈ K ↔
    (u ∈ stellarSubdivision K s x ∧ x ∉ u) ∨
      (∃ t ∈ stellarSubdivision K s x, x ∈ t ∧ u = s ∪ (t \ {x}))
  constructor
  · intro huK
    have hxu : x ∉ u := notMem_face_of_notMem_vertices hx huK
    by_cases hsu : s ⊆ u
    · refine Or.inr ⟨insert x (u \ s), ?_, Finset.mem_insert_self x (u \ s), ?_⟩
      · have hx_sdiff : x ∉ u \ s := fun hmem ↦ hxu (Finset.sdiff_subset hmem)
        refine (insert_mem_stellarSubdivision_iff hx_sdiff).mpr ⟨?_, ?_⟩
        · intro hsub
          obtain ⟨y, hys⟩ := (K.isRelLowerSet_faces hs).1
          exact (Finset.mem_sdiff.mp (hsub hys)).2 hys
        · rwa [Finset.sdiff_union_of_subset hsu]
      · have hx_sdiff : x ∉ u \ s := fun hmem ↦ hxu (Finset.sdiff_subset hmem)
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hx_sdiff,
          Finset.union_sdiff_of_subset hsu]
    · exact Or.inl ⟨(mem_stellarSubdivision_iff_of_notMem hxu).mpr ⟨huK, hsu⟩, hxu⟩
  · rintro (⟨hu, hxu⟩ | ⟨t, ht, hxt, rfl⟩)
    · exact ((mem_stellarSubdivision_iff_of_notMem hxu).mp hu).1
    · rcases mem_stellarSubdivision_iff.mp ht with ⟨hnt, -, -⟩ | ⟨-, -, htK⟩
      · exact (hnt hxt).elim
      · rwa [Finset.sdiff_singleton_eq_erase, Finset.union_comm]

/-- Deletion form of `stellarWeld_faces` expressing the faces not containing `x` via
`deletion (stellarSubdivision K s x) {x}`. -/
theorem stellarWeld_faces_deletion {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {x : E}
    (hx : x ∉ K.vertices) :
    K.faces =
      (deletion (stellarSubdivision K s x) {x}).faces ∪
        {u | ∃ t ∈ stellarSubdivision K s x, x ∈ t ∧ u = s ∪ (t \ {x})} := by
  have hdel :
      (deletion (stellarSubdivision K s x) {x}).faces =
        {t | t ∈ stellarSubdivision K s x ∧ x ∉ t} := by
    ext t
    change t ∈ deletion (stellarSubdivision K s x) {x} ↔
      t ∈ stellarSubdivision K s x ∧ x ∉ t
    simp [mem_deletion, Finset.singleton_subset_iff]
  rw [hdel]
  exact stellarWeld_faces hs hx

end SubdivisionAndWeld

section StellarMovesAndEquivalence

variable {E F : Type*}

/-- A single stellar move between abstract simplicial complexes over `E`: either a stellar
subdivision at a face `s ∈ K` with fresh vertex `x ∉ K.vertices`, the inverse stellar weld, or a
simplicial isomorphism. -/
inductive StellarMove [DecidableEq E] :
    PreAbstractSimplicialComplex E → PreAbstractSimplicialComplex E → Prop where
  /-- Subdividing `K` at a face `s ∈ K` using a fresh vertex `x ∉ K.vertices`. -/
  | subdiv {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {x : E}
      (hx : x ∉ K.vertices) : StellarMove K (stellarSubdivision K s x)
  /-- Welding `stellarSubdivision K s x` back to `K`. -/
  | weld {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {x : E}
      (hx : x ∉ K.vertices) : StellarMove (stellarSubdivision K s x) K
  /-- Applying a simplicial isomorphism. -/
  | iso {K L : PreAbstractSimplicialComplex E} (e : SimplicialIso K L) : StellarMove K L

/-- Witness characterization of `StellarMove K L`. -/
@[simp]
theorem stellarMove_iff [DecidableEq E] {K L : PreAbstractSimplicialComplex E} :
    StellarMove K L ↔
      (∃ s : Finset E, ∃ x : E, s ∈ K ∧ x ∉ K.vertices ∧ L = stellarSubdivision K s x) ∨
      (∃ s : Finset E, ∃ x : E, s ∈ L ∧ x ∉ L.vertices ∧ K = stellarSubdivision L s x) ∨
      Nonempty (SimplicialIso K L) := by
  constructor
  · intro h
    cases h with
    | subdiv hs hx => exact Or.inl ⟨_, _, hs, hx, rfl⟩
    | weld hs hx => exact Or.inr (Or.inl ⟨_, _, hs, hx, rfl⟩)
    | iso e => exact Or.inr (Or.inr ⟨e⟩)
  · rintro (⟨s, x, hs, hx, rfl⟩ | ⟨s, x, hs, hx, rfl⟩ | h)
    · exact StellarMove.subdiv hs hx
    · exact StellarMove.weld hs hx
    · obtain ⟨e⟩ := h
      exact StellarMove.iso e

namespace StellarMove

/-- Every abstract simplicial complex is related to itself by a stellar move via
`SimplicialIso.refl`. -/
@[refl]
theorem refl [DecidableEq E] (K : PreAbstractSimplicialComplex E) : StellarMove K K :=
  StellarMove.iso (SimplicialIso.refl K)

/-- Stellar moves are symmetric. -/
@[symm]
theorem symm [DecidableEq E] {K L : PreAbstractSimplicialComplex E} (h : StellarMove K L) :
    StellarMove L K := by
  cases h with
  | subdiv hs hx => exact StellarMove.weld hs hx
  | weld hs hx => exact StellarMove.subdiv hs hx
  | iso e => exact StellarMove.iso e.symm

end StellarMove

/-- Stellar equivalence on `PreAbstractSimplicialComplex E`, defined as the reflexive-transitive
closure of `StellarMove`. -/
def StellarEquiv [DecidableEq E] :
    PreAbstractSimplicialComplex E → PreAbstractSimplicialComplex E → Prop :=
  Relation.ReflTransGen StellarMove

/-- Definitional equation for `StellarEquiv`. -/
theorem stellarEquiv_def [DecidableEq E] :
    (StellarEquiv : PreAbstractSimplicialComplex E → PreAbstractSimplicialComplex E → Prop) =
      Relation.ReflTransGen StellarMove := by
  rfl

namespace StellarEquiv

/-- Every abstract simplicial complex is stellar equivalent to itself. -/
@[refl]
theorem refl [DecidableEq E] (K : PreAbstractSimplicialComplex E) : StellarEquiv K K :=
  Relation.ReflTransGen.refl

/-- Stellar equivalence is transitive. -/
@[trans]
theorem trans [DecidableEq E] {K L M : PreAbstractSimplicialComplex E}
    (h₁ : StellarEquiv K L) (h₂ : StellarEquiv L M) : StellarEquiv K M :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Stellar equivalence is symmetric. -/
@[symm]
theorem symm [DecidableEq E] {K L : PreAbstractSimplicialComplex E} (h : StellarEquiv K L) :
    StellarEquiv L K := by
  rw [stellarEquiv_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hmove ih => exact (Relation.ReflTransGen.single hmove.symm).trans ih

/-- `StellarEquiv` is an equivalence relation. -/
theorem equivalence [DecidableEq E] : Equivalence (StellarEquiv (E := E)) where
  refl := refl
  symm := symm
  trans := trans

/-- Simplicial isomorphisms yield stellar equivalences. -/
theorem of_simplicialIso [DecidableEq E] {K L : PreAbstractSimplicialComplex E}
    (e : SimplicialIso K L) : StellarEquiv K L :=
  Relation.ReflTransGen.single (StellarMove.iso e)

/-- A complex is stellar equivalent to its stellar subdivision at a face `s ∈ K` with fresh
vertex `x ∉ K.vertices`. -/
theorem stellarSubdivision [DecidableEq E] {K : PreAbstractSimplicialComplex E} {s : Finset E}
    (hs : s ∈ K) {x : E} (hx : x ∉ K.vertices) :
    StellarEquiv K (PreAbstractSimplicialComplex.stellarSubdivision K s x) :=
  Relation.ReflTransGen.single (StellarMove.subdiv hs hx)

/-- Induction principle for `StellarEquiv` fixing the left complex `K`. -/
theorem induction_on [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    {P : PreAbstractSimplicialComplex E → Prop}
    (refl_case : P K)
    (tail_case : ∀ {B C}, StellarEquiv K B → StellarMove B C → P B → P C)
    {L : PreAbstractSimplicialComplex E} (h : StellarEquiv K L) :
    P L := by
  rw [stellarEquiv_def] at h
  induction h with
  | refl => exact refl_case
  | tail hab hbc ih => exact tail_case hab hbc ih

end StellarEquiv

/-- A single stellar move gives a stellar equivalence. -/
theorem StellarMove.stellarEquiv [DecidableEq E] {K L : PreAbstractSimplicialComplex E}
    (h : StellarMove K L) : StellarEquiv K L :=
  Relation.ReflTransGen.single h

/-- Support `calc` chains with `StellarEquiv`. -/
scoped instance instTransStellarEquiv [DecidableEq E] :
    Trans (StellarEquiv (E := E)) (StellarEquiv (E := E)) (StellarEquiv (E := E)) where
  trans := StellarEquiv.trans

/-- TauCeti's `IsStellarMove` embeds into `StellarMove`. -/
theorem isStellarMove_to_stellarMove [DecidableEq E] {K L : PreAbstractSimplicialComplex E}
    (h : IsStellarMove K L) : StellarMove K L := by
  obtain ⟨s, x, hs, hx, rfl⟩ := isStellarMove_iff.mp h
  exact StellarMove.subdiv hs (fun hmem ↦ hx (mem_vertices.mp hmem))

/-- TauCeti's `StellarEquivalent` embeds into `StellarEquiv`. -/
theorem stellarEquivalent_to_stellarEquiv [DecidableEq E] {K L : PreAbstractSimplicialComplex E}
    (h : StellarEquivalent K L) : StellarEquiv K L :=
  h.induction_on (fun _ _ hmove ↦ (isStellarMove_to_stellarMove hmove).stellarEquiv)
    StellarEquiv.refl (fun _ _ ih ↦ ih.symm) (fun _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

end StellarMovesAndEquivalence

section RelabelingAndCoercions

variable {E F : Type*}

/-- Pushing a stellar subdivision forward along an injective map `f : E → F` yields the stellar
subdivision of the image complex at the image face and image vertex. -/
theorem stellarSubdivision_injective_image [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} {x : E} {f : E → F}
    (hf : Function.Injective f) :
    (stellarSubdivision K s x).map f = stellarSubdivision (K.map f) (s.image f) (f x) :=
  map_stellarSubdivision f hf

private theorem notMem_vertices_map_of_injective [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {x : E} {f : E → F} (hf : Function.Injective f)
    (hx : x ∉ K.vertices) : f x ∉ (K.map f).vertices := by
  rw [vertices_map]
  rintro ⟨y, hy, hyx⟩
  exact hx (hf hyx ▸ hy)

private noncomputable def simplicialIsoOfInjective [Nonempty E] [DecidableEq E] [DecidableEq F]
    (A : PreAbstractSimplicialComplex E) {f : E → F} (hf : Function.Injective f) :
    SimplicialIso A (A.map f) := by
  have h : (SimplicialCoe.ofInjective A hf).image = A.map f := by
    rw [SimplicialCoe.image_def, SimplicialCoe.coe_ofInjective]
  exact h ▸ (SimplicialCoe.ofInjective A hf).toSimplicialIsoImage

/-- Single-step isomorphism transport for `StellarMove` given an ambient injection `f : E → F`. -/
theorem stellarMove_exists_iso [DecidableEq E] [DecidableEq F]
    {K L : PreAbstractSimplicialComplex E} {Z : PreAbstractSimplicialComplex F}
    (eKZ : SimplicialIso K Z) {f : E → F} (hf : Function.Injective f)
    (hKL : StellarMove K L) :
    ∃ W : PreAbstractSimplicialComplex F, Nonempty (SimplicialIso L W) ∧ StellarEquiv Z W := by
  rw [stellarMove_iff] at hKL
  rcases hKL with ⟨s, x, hs, hx, rfl⟩ | ⟨s, x, hs, hx, rfl⟩ | h_iso
  · let _ : Nonempty E := ⟨x⟩
    let W := stellarSubdivision (K.map f) (s.image f) (f x)
    have hmap : (stellarSubdivision K s x).map f = W := stellarSubdivision_injective_image hf
    have eLW : SimplicialIso (stellarSubdivision K s x) W :=
      hmap ▸ simplicialIsoOfInjective (stellarSubdivision K s x) hf
    have eZmap : SimplicialIso Z (K.map f) := eKZ.symm.trans (simplicialIsoOfInjective K hf)
    have hmove : StellarMove (K.map f) W :=
      StellarMove.subdiv (mem_map_iff.mpr ⟨s, hs, rfl⟩)
        (notMem_vertices_map_of_injective hf hx)
    refine ⟨W, ⟨eLW⟩, ?_⟩
    calc
      StellarEquiv Z (K.map f) := StellarEquiv.of_simplicialIso eZmap
      StellarEquiv _ W := hmove.stellarEquiv
  · let _ : Nonempty E := ⟨x⟩
    let W := L.map f
    have eLW : SimplicialIso L W := simplicialIsoOfInjective L hf
    have hmap : (stellarSubdivision L s x).map f =
        stellarSubdivision W (s.image f) (f x) :=
      stellarSubdivision_injective_image hf
    have eZsub : SimplicialIso Z (stellarSubdivision W (s.image f) (f x)) :=
      hmap ▸ eKZ.symm.trans (simplicialIsoOfInjective (stellarSubdivision L s x) hf)
    have hmove : StellarMove (stellarSubdivision W (s.image f) (f x)) W :=
      StellarMove.weld (mem_map_iff.mpr ⟨s, hs, rfl⟩)
        (notMem_vertices_map_of_injective hf hx)
    refine ⟨W, ⟨eLW⟩, ?_⟩
    calc
      StellarEquiv Z (stellarSubdivision W (s.image f) (f x)) :=
        StellarEquiv.of_simplicialIso eZsub
      StellarEquiv _ W := hmove.stellarEquiv
  · obtain ⟨eKL⟩ := h_iso
    exact ⟨Z, ⟨eKL.symm.trans eKZ⟩, StellarEquiv.refl Z⟩

/-- Isomorphism invariance of stellar equivalence in the presence of an injection `f : E → F`
ensuring sufficiently many ambient vertices for barycentric subdivisions. -/
theorem stellarEquiv_iso [DecidableEq E] [DecidableEq F]
    {K L : PreAbstractSimplicialComplex E} {Z W : PreAbstractSimplicialComplex F}
    (eKZ : SimplicialIso K Z) (eLW : SimplicialIso L W)
    {f : E → F} (hf : Function.Injective f) (hKL : StellarEquiv K L) :
    StellarEquiv Z W := by
  have haux :
      ∃ W₀ : PreAbstractSimplicialComplex F,
        Nonempty (SimplicialIso L W₀) ∧ StellarEquiv Z W₀ := by
    refine hKL.induction_on
      (P := fun L ↦ ∃ W₀ : PreAbstractSimplicialComplex F,
        Nonempty (SimplicialIso L W₀) ∧ StellarEquiv Z W₀) ?_ ?_
    · exact ⟨Z, ⟨eKZ⟩, StellarEquiv.refl Z⟩
    · intro B C _ hBC ih
      obtain ⟨Z₁, ⟨eBZ₁⟩, hZZ₁⟩ := ih
      obtain ⟨W₀, ⟨eCW₀⟩, hZ₁W₀⟩ := stellarMove_exists_iso eBZ₁ hf hBC
      exact ⟨W₀, ⟨eCW₀⟩, hZZ₁.trans hZ₁W₀⟩
  obtain ⟨W₀, ⟨eLW₀⟩, hZW₀⟩ := haux
  exact hZW₀.trans (StellarEquiv.of_simplicialIso (eLW₀.symm.trans eLW))

/-- Sharp repaired equivariance of stellar subdivision under a simplicial coercion
`φ : SimplicialCoe K F`: provided `(s : Set E) ⊆ K.vertices` and the mapped barycenter `φ.coe x`
is fresh in `φ.image`, `(stellarSubdivision K s x).map φ.coe = stellarSubdivision φ.image
(s.image φ.coe) (φ.coe x)`. -/
theorem stellarCoe_stellarSubdivision {E F : Type*} [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) {s : Finset E}
    (hs : (s : Set E) ⊆ K.vertices) {x : E} (hfresh : φ.coe x ∉ φ.image.vertices) :
    (stellarSubdivision K s x).map φ.coe =
      stellarSubdivision φ.image (s.image φ.coe) (φ.coe x) := by
  have hx_ne : ∀ y ∈ K.vertices, φ.coe y ≠ φ.coe x := by
    intro y hy heq
    apply hfresh
    rw [SimplicialCoe.image_def, vertices_map]
    exact ⟨y, hy, heq⟩
  have hsub_of_image : ∀ {a b : Finset E}, (a : Set E) ⊆ K.vertices →
      (b : Set E) ⊆ K.vertices → a.image φ.coe ⊆ b.image φ.coe → a ⊆ b := by
    intro a b ha hb himg z hza
    obtain ⟨w, hwb, hwz⟩ := Finset.mem_image.mp (himg (Finset.mem_image_of_mem φ.coe hza))
    have hzw : w = z := φ.injOn (hb hwb) (ha hza) hwz
    exact hzw ▸ hwb
  ext ω
  change ω ∈ (stellarSubdivision K s x).map φ.coe ↔
    ω ∈ stellarSubdivision φ.image (s.image φ.coe) (φ.coe x)
  rw [mem_map_iff, mem_stellarSubdivision_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rcases mem_stellarSubdivision_iff.mp hτ with ⟨hxt, hτK, hst⟩ | ⟨hxt, hst, hK⟩
    · refine Or.inl ⟨fun hmem ↦ ?_, φ.mem_image_iff.mpr ⟨τ, hτK, rfl⟩, fun himg ↦ ?_⟩
      · obtain ⟨y, hyτ, hyx⟩ := Finset.mem_image.mp hmem
        exact hx_ne y (mem_vertices_of_mem hτK hyτ) hyx
      · exact hst (hsub_of_image hs (subset_vertices_of_mem hτK) himg)
    · let ρ := τ.erase x
      have hρ_sub : (ρ : Set E) ⊆ K.vertices :=
        (Finset.coe_subset.mpr Finset.subset_union_left).trans (subset_vertices_of_mem hK)
      have hφx_not_ρ : φ.coe x ∉ ρ.image φ.coe := by
        intro hmem
        obtain ⟨y, hyρ, hyx⟩ := Finset.mem_image.mp hmem
        exact hx_ne y (hρ_sub hyρ) hyx
      have herase : (τ.image φ.coe).erase (φ.coe x) = ρ.image φ.coe := by
        have hτ_eq : insert x ρ = τ := Finset.insert_erase hxt
        rw [← hτ_eq, Finset.image_insert, Finset.erase_insert hφx_not_ρ]
      refine Or.inr ⟨Finset.mem_image_of_mem φ.coe hxt, ?_, ?_⟩
      · rw [herase]
        exact fun himg ↦ hst (hsub_of_image hs hρ_sub himg)
      · rw [herase, ← Finset.image_union]
        exact φ.mem_image_iff.mpr ⟨ρ ∪ s, hK, rfl⟩
  · rintro (⟨hφxω, hωimg, hsω⟩ | ⟨hφxω, hsω, hωK⟩)
    · obtain ⟨τ, hτK, rfl⟩ := φ.mem_image_iff.mp hωimg
      refine ⟨τ, mem_stellarSubdivision_iff.mpr (Or.inl ⟨?_, hτK, ?_⟩), rfl⟩
      · exact fun hxt ↦ hφxω (Finset.mem_image_of_mem φ.coe hxt)
      · exact fun hst ↦ hsω (Finset.image_subset_image hst)
    · obtain ⟨η, hηK, hη_eq⟩ := φ.mem_image_iff.mp hωK
      have hsub_img : ω.erase (φ.coe x) ⊆ η.image φ.coe := hη_eq ▸ Finset.subset_union_left
      obtain ⟨ρ, hρη, hρω⟩ := Finset.subset_image_iff.mp hsub_img
      have hρ_sub : (ρ : Set E) ⊆ K.vertices :=
        (Finset.coe_subset.mpr hρη).trans (subset_vertices_of_mem hηK)
      have hxρ : x ∉ ρ := fun hx_mem ↦ hx_ne x (hρ_sub hx_mem) rfl
      have hst : ¬ s ⊆ ρ := fun hsub ↦ hsω (hρω ▸ Finset.image_subset_image hsub)
      have h_eq_img : (ρ ∪ s).image φ.coe = η.image φ.coe := by
        rw [Finset.image_union, hρω, hη_eq]
      have hρs_sub : ((ρ ∪ s : Finset E) : Set E) ⊆ K.vertices := by
        rw [Finset.coe_union]
        exact Set.union_subset hρ_sub hs
      have hρs_eq : ρ ∪ s = η :=
        (φ.image_eq_image_iff hρs_sub (subset_vertices_of_mem hηK)).mp h_eq_img
      have hρs_K : ρ ∪ s ∈ K := hρs_eq ▸ hηK
      refine ⟨insert x ρ, (insert_mem_stellarSubdivision_iff hxρ).mpr ⟨hst, hρs_K⟩, ?_⟩
      rw [Finset.image_insert, hρω, Finset.insert_erase hφxω]

/-- Face-membership variant of `stellarCoe_stellarSubdivision` assuming `hs : s ∈ K` and
`hfresh : φ.coe x ∉ φ.image.vertices`. -/
theorem stellarCoe_stellarSubdivision_of_mem {E F : Type*} [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) {s : Finset E} (hs : s ∈ K)
    {x : E} (hfresh : φ.coe x ∉ φ.image.vertices) :
    (stellarSubdivision K s x).map φ.coe =
      stellarSubdivision φ.image (s.image φ.coe) (φ.coe x) :=
  stellarCoe_stellarSubdivision φ (subset_vertices_of_mem hs) hfresh

end RelabelingAndCoercions

end Papers.arxiv_2607_10216

end
