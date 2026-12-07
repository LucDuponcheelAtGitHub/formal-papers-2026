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

public import Papers.arxiv_2607_10216.StellarEquivalence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Join
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link

import Papers.arxiv_2607_10216.Subcomplexes

/-!
# Operations on Stellar Subdivisions

This module formalizes Section 3.2 of Garett Cunningham, Daniel Zach, and Stefan Friedl,
*Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean* (`arXiv:2607.10216v1`),
under standard Lean axioms on `PreAbstractSimplicialComplex.stellarSubdivision`, `simplicialJoin`,
`simplicialJoinProj`, and `StellarEquiv`.

## Main declarations

- `Papers.arxiv_2607_10216.simplicialJoin_stellarSubdivision_left`,
  `simplicialJoin_stellarSubdivision_left_of_mem`, `simplicialJoin_stellarSubdivision_right`:
  commutation of stellar subdivision with simplicial joins in either factor.
- `Papers.arxiv_2607_10216.StellarMove.simplicialJoin_left`,
  `StellarEquiv.simplicialJoin_left`, `StellarEquiv.simplicialJoin_right`,
  `simplicialJoin_stellarEquiv`: invariance of stellar equivalence under simplicial joins.
- `Papers.arxiv_2607_10216.combinatorialSphere`,
  `combinatorialSphereSimplicialIsoStandardSuccSimplexBoundary`, `manifoldBoundaryFaces`,
  `mem_manifoldBoundaryFaces_iff`, `mem_manifoldBoundaryFaces_nat_iff`: combinatorial spheres
  and boundary faces of combinatorial manifolds.
- `Papers.arxiv_2607_10216.stellarSubdivision_link_of_starComplement`: invariance of links
  outside the closed star and its boundary.
- `Papers.arxiv_2607_10216.star_boundary_is_join`,
  `stellarSubdivision_link_of_barycenter`: characterization of the closed-star boundary and the
  link of the new barycenter.
- `Papers.arxiv_2607_10216.sdiff_mem_link_of_mem_starBoundary`, `notMem_vertices_link`,
  `stellarSubdivision_anticomm_link`: anticommutation of links and stellar subdivisions along the
  closed-star boundary.

## Source correspondence

- `main.tex`, `arXiv:2607.10216v1` (Section 3.2, lines 684–765):
  - Lines 687–691 (`simplicialJoin_stellarSubdivision_left`):
    `simplicialJoin_stellarSubdivision_left`, `simplicialJoin_stellarSubdivision_left_of_mem`,
    `simplicialJoin_stellarSubdivision_right`.
  - Lines 693–698 (`simplicialJoin_stellarEquiv`): `StellarMove.simplicialJoin_left`,
    `StellarEquiv.simplicialJoin_left`, `StellarEquiv.simplicialJoin_right`,
    `simplicialJoin_stellarEquiv`.
  - Lines 701–707: `combinatorialSphere`,
    `combinatorialSphereSimplicialIsoStandardSuccSimplexBoundary`, `manifoldBoundaryFaces`,
    `mem_manifoldBoundaryFaces_iff`, `mem_manifoldBoundaryFaces_nat_iff`.
  - Lines 711–716 (`stellarSubdivision_link_of_starComplement`):
    `stellarSubdivision_link_of_starComplement`.
  - Lines 720–724 (`stellarSubdivision_link_of_barycenter`, `star_boundary_is_join`):
    `star_boundary_is_join`, `stellarSubdivision_link_of_barycenter`.
  - Lines 735–765 (`stellarSubdivision_anticomm_link`):
    `sdiff_mem_link_of_mem_starBoundary`, `notMem_vertices_link`,
    `stellarSubdivision_anticomm_link`.

## Formalization Notes

- `simplicialJoin_stellarSubdivision_left` and `simplicialJoin_stellarSubdivision_left_of_mem`
  (Proposition 3.5, `main.tex:687-691`) make explicit `s.Nonempty` (respectively `s ∈ K`,
  matching the face-membership parameter of `σ_s K` at `main.tex:603`).
-/

public section

namespace Papers.arxiv_2607_10216

open Finset PreAbstractSimplicialComplex Set

section JoinAndStellarEquivalence

variable (𝕜 : Type*) [DecidableEq 𝕜] [Semiring 𝕜] [Nontrivial 𝕜]

private def joinEmbedding (E : Type*) : E ⊕ E → E × 𝕜 :=
  Sum.elim (fun x ↦ (x, 0)) (fun y ↦ (y, 1))

omit [DecidableEq 𝕜] in
private theorem joinEmbedding_injective (E : Type*) :
    Function.Injective (joinEmbedding 𝕜 E) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Prod.ext_iff.mp h).1
  · exact (zero_ne_one (Prod.ext_iff.mp h).2).elim
  · exact (one_ne_zero (Prod.ext_iff.mp h).2).elim
  · exact congrArg Sum.inr (Prod.ext_iff.mp h).1

omit [Nontrivial 𝕜] in
private theorem image_inl_joinEmbedding {E : Type*} [DecidableEq E] (s : Finset E) :
    (s.map (Function.Embedding.inl : E ↪ E ⊕ E)).image (joinEmbedding 𝕜 E) =
      faceDisjointUnion 𝕜 s ∅ := by
  ext ⟨a, c⟩
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.inl_apply,
    mem_faceDisjointUnion_iff, Finset.notMem_empty, false_and, or_false]
  constructor
  · rintro ⟨z, ⟨w, hws, rfl⟩, hz⟩
    simp only [joinEmbedding, Sum.elim_inl, Prod.mk.injEq] at hz
    exact ⟨hz.1 ▸ hws, hz.2.symm⟩
  · rintro ⟨has, rfl⟩
    exact ⟨Sum.inl a, ⟨a, has, rfl⟩, rfl⟩

omit [Nontrivial 𝕜] in
private theorem image_inr_joinEmbedding {E : Type*} [DecidableEq E] (s : Finset E) :
    (s.map (Function.Embedding.inr : E ↪ E ⊕ E)).image (joinEmbedding 𝕜 E) =
      faceDisjointUnion 𝕜 ∅ s := by
  ext ⟨a, c⟩
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.inr_apply,
    mem_faceDisjointUnion_iff, Finset.notMem_empty, false_and, false_or]
  constructor
  · rintro ⟨z, ⟨w, hws, rfl⟩, hz⟩
    simp only [joinEmbedding, Sum.elim_inr, Prod.mk.injEq] at hz
    exact ⟨hz.1 ▸ hws, hz.2.symm⟩
  · rintro ⟨has, rfl⟩
    exact ⟨Sum.inr a, ⟨a, has, rfl⟩, rfl⟩

/-- Starring a nonempty face in the left factor of a `simplicialJoin` commutes with the join. -/
theorem simplicialJoin_stellarSubdivision_left {E : Type*} [DecidableEq E]
    (K L : PreAbstractSimplicialComplex E) {s : Finset E} (hs : s.Nonempty) (x : E) :
    simplicialJoin 𝕜 (stellarSubdivision K s x) L =
      stellarSubdivision (simplicialJoin 𝕜 K L) (faceDisjointUnion 𝕜 s ∅) (x, 0) := by
  rw [simplicialJoin_eq_map_join, simplicialJoin_eq_map_join,
    ← PreAbstractSimplicialComplex.stellarSubdivision_join_inl hs x]
  change (PreAbstractSimplicialComplex.stellarSubdivision
      (PreAbstractSimplicialComplex.join K L)
      (s.map Function.Embedding.inl) (Sum.inl x)).map (joinEmbedding 𝕜 E) =
    stellarSubdivision ((PreAbstractSimplicialComplex.join K L).map (joinEmbedding 𝕜 E))
      (faceDisjointUnion 𝕜 s ∅) (x, 0)
  rw [map_stellarSubdivision _ (joinEmbedding_injective 𝕜 E), image_inl_joinEmbedding]
  rfl

/-- Face-membership variant of `simplicialJoin_stellarSubdivision_left` with `s ∈ K` (the
tagged join in `E × 𝕜` requires no freshness assumption on `x`). -/
theorem simplicialJoin_stellarSubdivision_left_of_mem {E : Type*} [DecidableEq E]
    (K L : PreAbstractSimplicialComplex E) {s : Finset E} (hs : s ∈ K) (x : E) :
    simplicialJoin 𝕜 (stellarSubdivision K s x) L =
      stellarSubdivision (simplicialJoin 𝕜 K L) (faceDisjointUnion 𝕜 s ∅) (x, 0) :=
  simplicialJoin_stellarSubdivision_left 𝕜 K L (K.isRelLowerSet_faces hs).1 x

/-- Starring a nonempty face in the right factor of a `simplicialJoin` commutes with the join. -/
theorem simplicialJoin_stellarSubdivision_right {E : Type*} [DecidableEq E]
    (K L : PreAbstractSimplicialComplex E) {s : Finset E} (hs : s.Nonempty) (x : E) :
    simplicialJoin 𝕜 K (stellarSubdivision L s x) =
      stellarSubdivision (simplicialJoin 𝕜 K L) (faceDisjointUnion 𝕜 ∅ s) (x, 1) := by
  rw [simplicialJoin_eq_map_join, simplicialJoin_eq_map_join,
    ← PreAbstractSimplicialComplex.stellarSubdivision_join_inr hs x]
  change (PreAbstractSimplicialComplex.stellarSubdivision
      (PreAbstractSimplicialComplex.join K L)
      (s.map Function.Embedding.inr) (Sum.inr x)).map (joinEmbedding 𝕜 E) =
    stellarSubdivision ((PreAbstractSimplicialComplex.join K L).map (joinEmbedding 𝕜 E))
      (faceDisjointUnion 𝕜 ∅ s) (x, 1)
  rw [map_stellarSubdivision _ (joinEmbedding_injective 𝕜 E), image_inr_joinEmbedding]
  rfl

/-- A single stellar move in the left factor induces a single stellar move on `simplicialJoin`. -/
theorem StellarMove.simplicialJoin_left {E : Type*} [DecidableEq E]
    {K L : PreAbstractSimplicialComplex E} (h : StellarMove K L)
    (Z : PreAbstractSimplicialComplex E) :
    StellarMove (simplicialJoin 𝕜 K Z) (simplicialJoin 𝕜 L Z) := by
  match h with
  | .subdiv (s := s) (x := x) hs hx =>
    have hsJ : faceDisjointUnion 𝕜 s ∅ ∈ simplicialJoin 𝕜 K Z :=
      (faceDisjointUnion_mem_simplicialJoin_iff 𝕜).mpr
        ⟨Or.inl hs, Or.inr rfl, Or.inl (K.isRelLowerSet_faces hs).1⟩
    have hxJ : (x, (0 : 𝕜)) ∉ (simplicialJoin 𝕜 K Z).vertices := by
      rw [mem_vertices_simplicialJoin_iff]
      rintro (⟨hxK, _⟩ | ⟨_, h01⟩)
      · exact hx hxK
      · exact zero_ne_one h01
    rw [simplicialJoin_stellarSubdivision_left 𝕜 K Z (K.isRelLowerSet_faces hs).1 x]
    exact StellarMove.subdiv hsJ hxJ
  | .weld (s := s) (x := x) hs hx =>
    have hsJ : faceDisjointUnion 𝕜 s ∅ ∈ simplicialJoin 𝕜 L Z :=
      (faceDisjointUnion_mem_simplicialJoin_iff 𝕜).mpr
        ⟨Or.inl hs, Or.inr rfl, Or.inl (L.isRelLowerSet_faces hs).1⟩
    have hxJ : (x, (0 : 𝕜)) ∉ (simplicialJoin 𝕜 L Z).vertices := by
      rw [mem_vertices_simplicialJoin_iff]
      rintro (⟨hxL, _⟩ | ⟨_, h01⟩)
      · exact hx hxL
      · exact zero_ne_one h01
    rw [simplicialJoin_stellarSubdivision_left 𝕜 L Z (L.isRelLowerSet_faces hs).1 x]
    exact StellarMove.weld hsJ hxJ
  | .iso e =>
    exact StellarMove.iso (simplicialJoinSimplicialIso 𝕜 e (SimplicialIso.refl Z))

/-- Stellar equivalence in the left factor induces stellar equivalence of joins. -/
theorem StellarEquiv.simplicialJoin_left {E : Type*} [DecidableEq E]
    {K L : PreAbstractSimplicialComplex E} (h : StellarEquiv K L)
    (Z : PreAbstractSimplicialComplex E) :
    StellarEquiv (simplicialJoin 𝕜 K Z) (simplicialJoin 𝕜 L Z) := by
  refine h.induction_on
    (P := fun L ↦ StellarEquiv (simplicialJoin 𝕜 K Z) (simplicialJoin 𝕜 L Z))
    (StellarEquiv.refl _) ?_
  intro B C _ hBC ih
  exact ih.trans (hBC.simplicialJoin_left 𝕜 Z).stellarEquiv

/-- Stellar equivalence in the right factor induces stellar equivalence of joins. -/
theorem StellarEquiv.simplicialJoin_right {E : Type*} [DecidableEq E]
    {Z W : PreAbstractSimplicialComplex E} (h : StellarEquiv Z W)
    (K : PreAbstractSimplicialComplex E) :
    StellarEquiv (simplicialJoin 𝕜 K Z) (simplicialJoin 𝕜 K W) := by
  calc
    StellarEquiv (simplicialJoin 𝕜 K Z) (simplicialJoin 𝕜 Z K) :=
      StellarEquiv.of_simplicialIso (simplicialJoinComm 𝕜 K Z)
    StellarEquiv _ (simplicialJoin 𝕜 W K) := h.simplicialJoin_left 𝕜 K
    StellarEquiv _ (simplicialJoin 𝕜 K W) :=
      StellarEquiv.of_simplicialIso (simplicialJoinComm 𝕜 W K)

/-- Stellar equivalence is preserved in both factors of `simplicialJoin`. -/
theorem simplicialJoin_stellarEquiv {E : Type*} [DecidableEq E]
    {K L Z W : PreAbstractSimplicialComplex E}
    (hKL : StellarEquiv K L) (hZW : StellarEquiv Z W) :
    StellarEquiv (simplicialJoin 𝕜 K Z) (simplicialJoin 𝕜 L W) :=
  (hKL.simplicialJoin_left 𝕜 Z).trans (hZW.simplicialJoin_right 𝕜 L)

end JoinAndStellarEquivalence

section CombinatorialSpheresAndBoundary

/-- The standard combinatorial `k`-sphere `S^k` over `ℕ`, defined as the simplex boundary on
`{0, ..., k + 1}`. -/
def combinatorialSphere (k : ℕ) : PreAbstractSimplicialComplex ℕ :=
  simplexBoundary (Finset.range (k + 2))

/-- Definitional equation for `combinatorialSphere`. -/
lemma combinatorialSphere_def (k : ℕ) :
    combinatorialSphere k = simplexBoundary (Finset.range (k + 2)) := by
  rfl

/-- Membership characterization for faces of `combinatorialSphere k`. -/
@[simp, grind =]
theorem mem_combinatorialSphere_iff {k : ℕ} {s : Finset ℕ} :
    s ∈ combinatorialSphere k ↔ s.Nonempty ∧ s ⊂ Finset.range (k + 2) := by
  rw [combinatorialSphere_def, mem_simplexBoundary]

/-- Canonical simplicial isomorphism between `combinatorialSphere k` over `ℕ` and TauCeti's
`AbstractSimplicialComplex.standardSuccSimplexBoundary k` over `Fin (k + 2)`. -/
def combinatorialSphereSimplicialIsoStandardSuccSimplexBoundary (k : ℕ) :
    SimplicialIso (combinatorialSphere k)
      (AbstractSimplicialComplex.standardSuccSimplexBoundary k).toPreAbstractSimplicialComplex
    where
  toFun :=
    { toFun := fun n ↦ if h : n < k + 2 then ⟨n, h⟩ else 0
      map_face' := fun s hs ↦ by
        obtain ⟨hne, hsub⟩ := mem_combinatorialSphere_iff.mp hs
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
        refine ⟨hne.image _, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩⟩
        obtain ⟨m, hm_range, hm_not⟩ := Finset.exists_of_ssubset hsub
        have hm_lt : m < k + 2 := Finset.mem_range.mp hm_range
        intro heq
        have hmem : (⟨m, hm_lt⟩ : Fin (k + 2)) ∈ s.image
            (fun n ↦ if h : n < k + 2 then (⟨n, h⟩ : Fin (k + 2)) else 0) :=
          heq ▸ Finset.mem_univ _
        obtain ⟨n, hns, hnm⟩ := Finset.mem_image.mp hmem
        have hn_lt : n < k + 2 := Finset.mem_range.mp (hsub.subset hns)
        simp only [hn_lt, ↓reduceDIte, Fin.mk.injEq] at hnm
        exact hm_not (hnm ▸ hns) }
  invFun :=
    { toFun := Fin.val
      map_face' := fun t ht ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff] at ht
        obtain ⟨hne, hsub⟩ := ht
        refine mem_combinatorialSphere_iff.mpr ⟨hne.image Fin.val, ?_⟩
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun n hn ↦ ?_, ?_⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_range.mpr i.isLt
        · obtain ⟨j, -, hj_not⟩ := Finset.exists_of_ssubset hsub
          intro heq
          have hmem : (j : ℕ) ∈ t.image Fin.val :=
            heq ▸ Finset.mem_range.mpr j.isLt
          obtain ⟨i, hit, hij⟩ := Finset.mem_image.mp hmem
          exact hj_not (Fin.val_injective hij ▸ hit) }
  left_inv := fun {n} hn ↦ by
    rw [mem_vertices, mem_combinatorialSphere_iff] at hn
    have hn_lt : n < k + 2 :=
      Finset.mem_range.mp (hn.2.subset (Finset.mem_singleton_self n))
    simp [hn_lt]
  right_inv := fun {i} _ ↦ by
    simp [i.isLt]

/-- The set of faces of `M` whose links are not stellar equivalent (up to simplicial isomorphism
into `ℕ`) to any combinatorial sphere `combinatorialSphere k`. -/
def manifoldBoundaryFaces {E : Type*} [DecidableEq E]
    (M : PreAbstractSimplicialComplex E) : Set (Finset E) :=
  {s ∈ M | ∀ k : ℕ, ¬ ∃ L : PreAbstractSimplicialComplex ℕ,
    Nonempty (SimplicialIso (link M s) L) ∧ StellarEquiv L (combinatorialSphere k)}

/-- Definitional equation for `manifoldBoundaryFaces`. -/
lemma manifoldBoundaryFaces_def {E : Type*} [DecidableEq E]
    (M : PreAbstractSimplicialComplex E) :
    manifoldBoundaryFaces M =
      {s ∈ M | ∀ k : ℕ, ¬ ∃ L : PreAbstractSimplicialComplex ℕ,
        Nonempty (SimplicialIso (link M s) L) ∧ StellarEquiv L (combinatorialSphere k)} := by
  rfl

/-- Membership characterization for `manifoldBoundaryFaces M`. -/
@[simp, grind =]
theorem mem_manifoldBoundaryFaces_iff {E : Type*} [DecidableEq E]
    {M : PreAbstractSimplicialComplex E} {s : Finset E} :
    s ∈ manifoldBoundaryFaces M ↔
      s ∈ M ∧ ∀ k : ℕ, ¬ ∃ L : PreAbstractSimplicialComplex ℕ,
        Nonempty (SimplicialIso (link M s) L) ∧ StellarEquiv L (combinatorialSphere k) := by
  rw [manifoldBoundaryFaces_def]
  rfl

/-- For complexes over `ℕ`, `manifoldBoundaryFaces M` reduces directly to non-stellar-equivalence
of `link M s` with every `combinatorialSphere k`. -/
theorem mem_manifoldBoundaryFaces_nat_iff {M : PreAbstractSimplicialComplex ℕ} {s : Finset ℕ} :
    s ∈ manifoldBoundaryFaces M ↔
      s ∈ M ∧ ∀ k : ℕ, ¬ StellarEquiv (link M s) (combinatorialSphere k) := by
  rw [mem_manifoldBoundaryFaces_iff]
  constructor
  · rintro ⟨hsM, h⟩
    exact ⟨hsM, fun k hk ↦ h k ⟨link M s, ⟨SimplicialIso.refl _⟩, hk⟩⟩
  · rintro ⟨hsM, h⟩
    refine ⟨hsM, fun k ⟨L, ⟨e⟩, hk⟩ ↦ ?_⟩
    exact h k (stellarEquiv_iso e.symm (SimplicialIso.refl _) Function.injective_id hk)

end CombinatorialSpheresAndBoundary

section StellarSubdivisionLinks

/-- Any fresh vertex `x ∉ K.vertices` remains outside the vertices of every link `link K t`. -/
theorem notMem_vertices_link {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {x : E} (hx : x ∉ K.vertices) (t : Finset E) :
    x ∉ (link K t).vertices :=
  fun h ↦ hx (vertices_mono link_le h)

variable (𝕜 : Type*) [DecidableEq 𝕜] [Semiring 𝕜] [Nontrivial 𝕜]

/-- For a face `t` in the star complement `deletion K s` that lies outside the closed-star
boundary `link K s ⋆ ∂s`, stellar subdivision at `s` leaves `link K t` unchanged. -/
theorem stellarSubdivision_link_of_starComplement {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {x : E}
    (hx : x ∉ K.vertices) {t : Finset E} (ht₁ : t ∈ deletion K s)
    (ht₂ : t ∉ simplicialJoinProj 𝕜 (link K s) (simplexBoundary s)) :
    link (stellarSubdivision K s x) t = link K t := by
  rw [simplicialJoinProj_link_simplexBoundary_eq 𝕜 hs] at ht₂
  have hxt : x ∉ t := notMem_face_of_notMem_vertices hx (deletion_le ht₁)
  rw [PreAbstractSimplicialComplex.link_stellarSubdivision_of_notMem hxt]
  have hx_link : ({x} : Finset E) ∉ link K t :=
    fun h ↦ hx (mem_vertices.mpr (link_le h))
  have hst_ne : (s \ t).Nonempty := Finset.sdiff_nonempty.mpr (mem_deletion.mp ht₁).2
  have hst_not_link : s \ t ∉ link K t := by
    intro h
    have htu : t ∪ s ∈ K := by
      rw [Finset.union_comm, ← Finset.sdiff_union_self_eq_union]
      exact (mem_link.mp h).2.2
    exact ht₂ (mem_inf.mpr ⟨mem_closedStar.mpr ⟨deletion_le ht₁, htu⟩, ht₁⟩)
  exact PreAbstractSimplicialComplex.stellarSubdivision_eq_self_of_notMem
    hx_link hst_ne hst_not_link

/-- Intersecting the star complement `deletion K s` with the cone `(link K s ⋆ ∂s) ⋆ {x}`
recovers the closed-star boundary `link K s ⋆ ∂s`. -/
theorem star_boundary_is_join {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {x : E}
    (hx : x ∉ K.vertices) :
    deletion K s ⊓
        simplicialJoinProj 𝕜 (simplicialJoinProj 𝕜 (link K s) (simplexBoundary s))
          (simplex {x}) =
      simplicialJoinProj 𝕜 (link K s) (simplexBoundary s) := by
  apply SetLike.ext
  intro τ
  change (τ ∈ deletion K s ∧
      τ ∈ simplicialJoinProj 𝕜 (simplicialJoinProj 𝕜 (link K s) (simplexBoundary s))
        (simplex {x})) ↔
    τ ∈ simplicialJoinProj 𝕜 (link K s) (simplexBoundary s)
  rw [simplicialJoinProj_mem]
  constructor
  · rintro ⟨hdel, t, ht, u, hu, rfl, hne⟩
    have hx_not : x ∉ t ∪ u := notMem_face_of_notMem_vertices hx (deletion_le hdel)
    have hu_empty : u = ∅ := by
      rcases hu with huS | rfl
      · obtain ⟨hne_u, husub⟩ := mem_simplex.mp huS
        rw [hne_u.subset_singleton_iff.mp husub] at hx_not
        exact (hx_not (Finset.mem_union_right t (Finset.mem_singleton_self x))).elim
      · rfl
    subst hu_empty
    rw [Finset.union_empty] at hne ⊢
    exact ht.resolve_right hne
  · intro hτ
    have hτ' : τ ∈ closedStar K s ⊓ deletion K s := by
      rwa [← simplicialJoinProj_link_simplexBoundary_eq 𝕜 hs]
    have hτ_del : τ ∈ deletion K s := (mem_inf.mp hτ').2
    have hτ_ne : τ ≠ ∅ := ((deletion K s).isRelLowerSet_faces hτ_del).1.ne_empty
    refine ⟨hτ_del, τ, Or.inl hτ, ∅, Or.inr rfl, ?_, ?_⟩ <;> simp [hτ_ne]

/-- The link of the new barycenter `{x}` in `stellarSubdivision K s x` equals the closed-star
boundary `link K s ⋆ ∂s`. -/
theorem stellarSubdivision_link_of_barycenter {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {x : E}
    (hx : x ∉ K.vertices) :
    link (stellarSubdivision K s x) {x} =
      simplicialJoinProj 𝕜 (link K s) (simplexBoundary s) := by
  rw [PreAbstractSimplicialComplex.link_stellarSubdivision_singleton
      (mem_vertices.not.mp hx),
    simplicialJoinProj_link_simplexBoundary_eq 𝕜 hs]

/-- For every face `t` in the closed-star boundary `link K s ⋆ ∂s`, the complement `s \ t` is a
face of `link K t`. -/
theorem sdiff_mem_link_of_mem_starBoundary {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {t : Finset E}
    (ht : t ∈ simplicialJoinProj 𝕜 (link K s) (simplexBoundary s)) :
    s \ t ∈ link K t := by
  rw [simplicialJoinProj_link_simplexBoundary_eq 𝕜 hs] at ht
  obtain ⟨ht_star, ht_del⟩ := mem_inf.mp ht
  refine mem_link_nonempty.mpr ⟨Finset.sdiff_nonempty.mpr (mem_deletion.mp ht_del).2,
    Finset.sdiff_disjoint, ?_⟩
  rw [Finset.sdiff_union_self_eq_union, Finset.union_comm]
  exact (mem_closedStar.mp ht_star).2

/-- Anticommutation of `link` and `stellarSubdivision`: for every face `t` in the closed-star
boundary `link K s ⋆ ∂s`, `link (stellarSubdivision K s x) t = stellarSubdivision (link K t)
(s \ t) x`. -/
theorem stellarSubdivision_anticomm_link {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} {s : Finset E} (hs : s ∈ K) {x : E}
    (hx : x ∉ K.vertices) {t : Finset E}
    (ht : t ∈ simplicialJoinProj 𝕜 (link K s) (simplexBoundary s)) :
    link (stellarSubdivision K s x) t = stellarSubdivision (link K t) (s \ t) x := by
  rw [simplicialJoinProj_link_simplexBoundary_eq 𝕜 hs] at ht
  have hxt : x ∉ t := notMem_face_of_notMem_vertices hx (deletion_le (mem_inf.mp ht).2)
  exact PreAbstractSimplicialComplex.link_stellarSubdivision_of_notMem hxt

end StellarSubdivisionLinks

section NonVacuity

private def IsSingletonComplex (K : PreAbstractSimplicialComplex ℕ) : Prop :=
  ∃ a : ℕ, K.faces = {{a}}

private theorem isSingletonComplex_of_simplicialIso
    {K L : PreAbstractSimplicialComplex ℕ} (e : SimplicialIso K L)
    (hK : IsSingletonComplex K) : IsSingletonComplex L := by
  obtain ⟨a, ha⟩ := hK
  refine ⟨e.toFun a, Set.ext fun t ↦ ?_⟩
  rw [Set.mem_singleton_iff]
  change t ∈ L ↔ t = {e.toFun a}
  constructor
  · intro htL
    have ht_inv : t.image e.invFun ∈ K.faces := e.invFun.map_face htL
    rw [ha, Set.mem_singleton_iff] at ht_inv
    have himg := congrArg (fun u : Finset ℕ ↦ u.image e.toFun) ht_inv
    rw [e.image_toFun_image_invFun (subset_vertices_of_mem htL), Finset.image_singleton] at himg
    exact himg
  · rintro rfl
    have haK : ({a} : Finset ℕ) ∈ K := by
      change ({a} : Finset ℕ) ∈ K.faces
      rw [ha]
      exact Set.mem_singleton _
    simpa using e.toFun.map_face haK

private theorem isSingletonComplex_stellarSubdivision
    {K : PreAbstractSimplicialComplex ℕ} {s : Finset ℕ} (hs : s ∈ K) {x : ℕ}
    (hK : IsSingletonComplex K) : IsSingletonComplex (stellarSubdivision K s x) := by
  obtain ⟨a, ha⟩ := hK
  have hs_eq : s = {a} := by
    change s ∈ K.faces at hs
    simpa [ha] using hs
  refine ⟨x, Set.ext fun τ ↦ ?_⟩
  rw [Set.mem_singleton_iff]
  change τ ∈ stellarSubdivision K s x ↔ τ = {x}
  constructor
  · intro hτ
    rcases mem_stellarSubdivision_iff.mp hτ with ⟨_, hτK, hst⟩ | ⟨hxτ, hst, hK'⟩
    · have hτ_eq : τ = {a} := by
        change τ ∈ K.faces at hτK
        simpa [ha] using hτK
      exact (hst (hs_eq ▸ hτ_eq ▸ Finset.Subset.rfl)).elim
    · have hu_eq : τ.erase x ∪ s = {a} := by
        change τ.erase x ∪ s ∈ K.faces at hK'
        simpa [ha] using hK'
      have her_sub : τ.erase x ⊆ {a} := hu_eq ▸ Finset.subset_union_left
      rcases Finset.subset_singleton_iff.mp her_sub with her | her
      · rw [← Finset.insert_erase hxτ, her, Finset.insert_empty]
      · exact (hst (hs_eq ▸ her.ge)).elim
  · rintro rfl
    exact singleton_mem_stellarSubdivision_iff.mpr hs

private theorem isSingletonComplex_of_stellarSubdivision
    {K : PreAbstractSimplicialComplex ℕ} {s : Finset ℕ} (hs : s ∈ K) {x : ℕ}
    (hx : x ∉ K.vertices) (hsub : IsSingletonComplex (stellarSubdivision K s x)) :
    IsSingletonComplex K := by
  obtain ⟨a, ha⟩ := hsub
  have hx_mem : ({x} : Finset ℕ) ∈ (stellarSubdivision K s x).faces :=
    singleton_mem_stellarSubdivision_iff.mpr hs
  rw [ha, Set.mem_singleton_iff] at hx_mem
  have ha_eq : a = x := Finset.singleton_injective hx_mem.symm
  subst a
  have hsub_all : ∀ ρ ∈ K, s ⊆ ρ := by
    intro ρ hρ
    by_contra hnot
    have hxρ : x ∉ ρ := notMem_face_of_notMem_vertices hx hρ
    have hρ_sub : ρ ∈ (stellarSubdivision K s x).faces :=
      (mem_stellarSubdivision_iff_of_notMem hxρ).mpr ⟨hρ, hnot⟩
    rw [ha, Set.mem_singleton_iff] at hρ_sub
    exact hxρ (hρ_sub ▸ Finset.mem_singleton_self x)
  obtain ⟨b, hbs⟩ := (K.isRelLowerSet_faces hs).1
  refine ⟨b, Set.ext fun τ ↦ ?_⟩
  rw [Set.mem_singleton_iff]
  change τ ∈ K ↔ τ = {b}
  constructor
  · intro hτ
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy ↦ ?_⟩
    · have hsub_τ : s ⊆ τ := hsub_all τ hτ
      exact hsub_τ hbs
    · have hsub_y : s ⊆ {y} := hsub_all {y} (singleton_mem_of_mem hτ hy)
      exact (Finset.mem_singleton.mp (hsub_y hbs)).symm
  · rintro rfl
    exact singleton_mem_of_mem hs hbs

private theorem isSingletonComplex_of_stellarEquiv
    {K L : PreAbstractSimplicialComplex ℕ} (h : StellarEquiv K L)
    (hK : IsSingletonComplex K) : IsSingletonComplex L := by
  refine h.induction_on (P := IsSingletonComplex) hK ?_
  intro B C _ hBC ih
  cases hBC with
  | subdiv hs _ => exact isSingletonComplex_stellarSubdivision hs ih
  | weld hs hx => exact isSingletonComplex_of_stellarSubdivision hs hx ih
  | iso e => exact isSingletonComplex_of_simplicialIso e ih

private theorem not_isSingletonComplex_combinatorialSphere (k : ℕ) :
    ¬ IsSingletonComplex (combinatorialSphere k) := by
  rintro ⟨a, ha⟩
  have h0 : ({0} : Finset ℕ) ∈ (combinatorialSphere k).faces := by
    change ({0} : Finset ℕ) ∈ combinatorialSphere k
    refine mem_combinatorialSphere_iff.mpr
      ⟨Finset.singleton_nonempty 0, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)), fun heq ↦ ?_⟩⟩
    have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) := heq ▸ Finset.mem_range.mpr (by omega)
    simp at h1
  have h1 : ({1} : Finset ℕ) ∈ (combinatorialSphere k).faces := by
    change ({1} : Finset ℕ) ∈ combinatorialSphere k
    refine mem_combinatorialSphere_iff.mpr
      ⟨Finset.singleton_nonempty 1, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)), fun heq ↦ ?_⟩⟩
    have h0' : (0 : ℕ) ∈ ({1} : Finset ℕ) := heq ▸ Finset.mem_range.mpr (by omega)
    simp at h0'
  rw [ha, Set.mem_singleton_iff] at h0 h1
  have h01 : (0 : ℕ) = 1 := Finset.singleton_injective (h0.trans h1.symm)
  exact zero_ne_one h01

private theorem sample_edge_mem :
    ({1, 2} : Finset ℕ) ∈
      (simplex ({0, 1, 2} : Finset ℕ) ⊔ simplex ({1, 2, 3} : Finset ℕ) ⊔
        simplex ({0, 5} : Finset ℕ)) :=
  Or.inl (Or.inl (mem_simplex.mpr ⟨by decide, by decide⟩))

private theorem sample_vertex_notMem :
    (4 : ℕ) ∉
      (simplex ({0, 1, 2} : Finset ℕ) ⊔ simplex ({1, 2, 3} : Finset ℕ) ⊔
        simplex ({0, 5} : Finset ℕ)).vertices := by
  simp only [vertices_sup, vertices_simplex, Set.mem_union, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Joint non-vacuity check witnessing `stellarSubdivision_anticomm_link` at the link face
`t = {0}` in `simplex {0, 1, 2} ⊔ simplex {1, 2, 3} ⊔ simplex {0, 5}` with `s = {1, 2}` and
`x = 4`, together with `sdiff_mem_link_of_mem_starBoundary` and `notMem_vertices_link`. -/
theorem nonvacuity_stellarSubdivision_anticomm_link_linkFace :
    let K : PreAbstractSimplicialComplex ℕ :=
      simplex {0, 1, 2} ⊔ simplex {1, 2, 3} ⊔ simplex {0, 5}
    let s : Finset ℕ := {1, 2}
    let t : Finset ℕ := {0}
    let x : ℕ := 4
    s ∈ K ∧ x ∉ K.vertices ∧
      t ∈ simplicialJoinProj ℤ (link K s) (simplexBoundary s) ∧ t ∈ link K s ∧
      s \ t ∈ link K t ∧ x ∉ (link K t).vertices ∧
      link (stellarSubdivision K s x) t = stellarSubdivision (link K t) (s \ t) x ∧
      ({1, 4} : Finset ℕ) ∈ link (stellarSubdivision K s x) t ∧
      ({1, 2} : Finset ℕ) ∉ link (stellarSubdivision K s x) t := by
  intro K s t x
  have hs : s ∈ K := sample_edge_mem
  have hx : x ∉ K.vertices := sample_vertex_notMem
  have ht_link : t ∈ link K s := by
    refine mem_link.mpr ⟨Or.inl (Or.inl (mem_simplex.mpr ⟨by decide, by decide⟩)),
      by decide, Or.inl (Or.inl (mem_simplex.mpr ⟨by decide, by decide⟩))⟩
  have ht_join : t ∈ simplicialJoinProj ℤ (link K s) (simplexBoundary s) :=
    (simplicialJoinProj_mem ℤ).mpr ⟨t, Or.inl ht_link, ∅, Or.inr rfl, by simp, by decide⟩
  have heq := stellarSubdivision_anticomm_link ℤ hs hx ht_join
  have h14 : ({1, 4} : Finset ℕ) ∈ link (stellarSubdivision K s x) t := by
    rw [heq]
    have hmem : insert 4 ({1} : Finset ℕ) ∈ stellarSubdivision (link K t) (s \ t) 4 := by
      refine (insert_mem_stellarSubdivision_iff (by decide)).mpr ⟨by decide, ?_⟩
      have hu : ({1} ∪ (s \ t) : Finset ℕ) = {1, 2} := by decide
      rw [hu]
      exact mem_link.mpr ⟨Or.inl (Or.inl (mem_simplex.mpr ⟨by decide, by decide⟩)),
        by decide, Or.inl (Or.inl (mem_simplex.mpr ⟨by decide, by decide⟩))⟩
    have h41 : insert 4 ({1} : Finset ℕ) = {1, 4} := by decide
    rwa [h41] at hmem
  have h12 : ({1, 2} : Finset ℕ) ∉ link (stellarSubdivision K s x) t := by
    rw [heq]
    have hs_eq : s \ t = {1, 2} := by decide
    rw [hs_eq]
    exact self_notMem_stellarSubdivision (by decide)
  exact ⟨hs, hx, ht_join, ht_link, sdiff_mem_link_of_mem_starBoundary ℤ hs ht_join,
    notMem_vertices_link hx t, heq, h14, h12⟩

/-- Joint non-vacuity check witnessing `stellarSubdivision_anticomm_link` at the boundary face
`t = {1}` in `simplex {0, 1, 2} ⊔ simplex {1, 2, 3} ⊔ simplex {0, 5}` with `s = {1, 2}` and
`x = 4`. -/
theorem nonvacuity_stellarSubdivision_anticomm_link_boundaryFace :
    let K : PreAbstractSimplicialComplex ℕ :=
      simplex {0, 1, 2} ⊔ simplex {1, 2, 3} ⊔ simplex {0, 5}
    let s : Finset ℕ := {1, 2}
    let t : Finset ℕ := {1}
    let x : ℕ := 4
    s ∈ K ∧ x ∉ K.vertices ∧
      t ∈ simplicialJoinProj ℤ (link K s) (simplexBoundary s) ∧ t ∈ simplexBoundary s ∧
      s \ t ∈ link K t ∧ x ∉ (link K t).vertices ∧
      link (stellarSubdivision K s x) t = stellarSubdivision (link K t) (s \ t) x ∧
      ({0, 4} : Finset ℕ) ∈ link (stellarSubdivision K s x) t ∧
      ({2} : Finset ℕ) ∉ link (stellarSubdivision K s x) t := by
  intro K s t x
  have hs : s ∈ K := sample_edge_mem
  have hx : x ∉ K.vertices := sample_vertex_notMem
  have ht_bnd : t ∈ simplexBoundary s :=
    mem_simplexBoundary.mpr ⟨by decide, by decide⟩
  have ht_join : t ∈ simplicialJoinProj ℤ (link K s) (simplexBoundary s) :=
    (simplicialJoinProj_mem ℤ).mpr ⟨∅, Or.inr rfl, t, Or.inl ht_bnd, by simp, by decide⟩
  have heq := stellarSubdivision_anticomm_link ℤ hs hx ht_join
  have h04 : ({0, 4} : Finset ℕ) ∈ link (stellarSubdivision K s x) t := by
    rw [heq]
    have hmem : insert 4 ({0} : Finset ℕ) ∈ stellarSubdivision (link K t) (s \ t) 4 := by
      refine (insert_mem_stellarSubdivision_iff (by decide)).mpr ⟨by decide, ?_⟩
      have hu : ({0} ∪ (s \ t) : Finset ℕ) = {0, 2} := by decide
      rw [hu]
      exact mem_link.mpr ⟨Or.inl (Or.inl (mem_simplex.mpr ⟨by decide, by decide⟩)),
        by decide, Or.inl (Or.inl (mem_simplex.mpr ⟨by decide, by decide⟩))⟩
    have h40 : insert 4 ({0} : Finset ℕ) = {0, 4} := by decide
    rwa [h40] at hmem
  have h2 : ({2} : Finset ℕ) ∉ link (stellarSubdivision K s x) t := by
    rw [heq]
    have hs_eq : s \ t = {2} := by decide
    rw [hs_eq]
    exact self_notMem_stellarSubdivision (by decide)
  exact ⟨hs, hx, ht_join, ht_bnd, sdiff_mem_link_of_mem_starBoundary ℤ hs ht_join,
    notMem_vertices_link hx t, heq, h04, h2⟩

/-- Joint non-vacuity check witnessing `stellarSubdivision_link_of_starComplement` at `t = {5}`,
`star_boundary_is_join`, and `stellarSubdivision_link_of_barycenter` on
`simplex {0, 1, 2} ⊔ simplex {1, 2, 3} ⊔ simplex {0, 5}` with `s = {1, 2}` and `x = 4`. -/
theorem nonvacuity_stellarSubdivision_link_of_starComplement :
    let K : PreAbstractSimplicialComplex ℕ :=
      simplex {0, 1, 2} ⊔ simplex {1, 2, 3} ⊔ simplex {0, 5}
    let s : Finset ℕ := {1, 2}
    let t : Finset ℕ := {5}
    let x : ℕ := 4
    s ∈ K ∧ x ∉ K.vertices ∧ t ∈ deletion K s ∧
      t ∉ simplicialJoinProj ℤ (link K s) (simplexBoundary s) ∧
      link (stellarSubdivision K s x) t = link K t ∧
      ({0} : Finset ℕ) ∈ link (stellarSubdivision K s x) t ∧
      deletion K s ⊓
          simplicialJoinProj ℤ (simplicialJoinProj ℤ (link K s) (simplexBoundary s))
            (simplex {x}) =
        simplicialJoinProj ℤ (link K s) (simplexBoundary s) ∧
      link (stellarSubdivision K s x) {x} =
        simplicialJoinProj ℤ (link K s) (simplexBoundary s) := by
  intro K s t x
  have hs : s ∈ K := sample_edge_mem
  have hx : x ∉ K.vertices := sample_vertex_notMem
  have ht_del : t ∈ deletion K s :=
    mem_deletion.mpr ⟨Or.inr (mem_simplex.mpr ⟨by decide, by decide⟩), by decide⟩
  have ht_not_bnd : t ∉ simplicialJoinProj ℤ (link K s) (simplexBoundary s) := by
    rw [simplicialJoinProj_link_simplexBoundary_eq ℤ hs, mem_inf, mem_closedStar]
    rintro ⟨⟨-, htu⟩, -⟩
    have htu_eq : t ∪ s = {1, 2, 5} := by decide
    rw [htu_eq] at htu
    rcases htu with (h | h) | h <;>
      · have hsub := (mem_simplex.mp h).2
        revert hsub
        decide
  have hlink_eq := stellarSubdivision_link_of_starComplement ℤ hs hx ht_del ht_not_bnd
  have h0_link : ({0} : Finset ℕ) ∈ link (stellarSubdivision K s x) t := by
    rw [hlink_eq]
    exact mem_link.mpr ⟨Or.inr (mem_simplex.mpr ⟨by decide, by decide⟩),
      by decide, Or.inr (mem_simplex.mpr ⟨by decide, by decide⟩)⟩
  exact ⟨hs, hx, ht_del, ht_not_bnd, hlink_eq, h0_link,
    star_boundary_is_join ℤ hs hx, stellarSubdivision_link_of_barycenter ℤ hs hx⟩

/-- Joint non-vacuity check witnessing `manifoldBoundaryFaces` on `combinatorialSphere 1` and
`simplex {0, 1, 2}`: `{0}` is an interior vertex of `combinatorialSphere 1`, whereas `{0, 1}` is a
boundary face of `simplex {0, 1, 2}`. -/
theorem nonvacuity_manifoldBoundaryFaces :
    ({0} : Finset ℕ) ∈ combinatorialSphere 1 ∧
      ({0} : Finset ℕ) ∉ manifoldBoundaryFaces (combinatorialSphere 1) ∧
      ({0, 1} : Finset ℕ) ∈ manifoldBoundaryFaces (simplex ({0, 1, 2} : Finset ℕ)) := by
  have h0_mem : ({0} : Finset ℕ) ∈ combinatorialSphere 1 := by
    refine mem_combinatorialSphere_iff.mpr
      ⟨Finset.singleton_nonempty 0, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)), fun heq ↦ ?_⟩⟩
    have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) := heq ▸ Finset.mem_range.mpr (by omega)
    simp at h1
  have h0_not_bnd : ({0} : Finset ℕ) ∉ manifoldBoundaryFaces (combinatorialSphere 1) := by
    rw [mem_manifoldBoundaryFaces_nat_iff]
    rintro ⟨-, hno⟩
    apply hno 0
    have hlink : link (combinatorialSphere 1) {0} = simplexBoundary {1, 2} := by
      have hr : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
      rw [combinatorialSphere_def, hr,
        PreAbstractSimplicialComplex.link_simplexBoundary (by decide)]
      have hd : ({0, 1, 2} : Finset ℕ) \ {0} = {1, 2} := by decide
      rw [hd]
    have hs0 : combinatorialSphere 0 = simplexBoundary {0, 1} := by
      have hr : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
      rw [combinatorialSphere_def, hr]
    rw [hlink, hs0]
    obtain ⟨e⟩ := faceBoundary_simplicialIso_of_card_eq (s := ({1, 2} : Finset ℕ))
      (t := ({0, 1} : Finset ℕ)) (by decide)
    exact StellarEquiv.of_simplicialIso e
  have h01_bnd : ({0, 1} : Finset ℕ) ∈ manifoldBoundaryFaces (simplex ({0, 1, 2} : Finset ℕ)) := by
    rw [mem_manifoldBoundaryFaces_nat_iff]
    refine ⟨mem_simplex.mpr ⟨by decide, by decide⟩, fun k hk ↦ ?_⟩
    have hlink : link (simplex ({0, 1, 2} : Finset ℕ)) {0, 1} = simplex {2} := by
      rw [PreAbstractSimplicialComplex.link_simplex (by decide)]
      have hd : ({0, 1, 2} : Finset ℕ) \ {0, 1} = {2} := by decide
      rw [hd]
    rw [hlink] at hk
    have hsing : IsSingletonComplex (simplex ({2} : Finset ℕ)) :=
      ⟨2, PreAbstractSimplicialComplex.faces_simplex_singleton 2⟩
    exact not_isSingletonComplex_combinatorialSphere k (isSingletonComplex_of_stellarEquiv hk hsing)
  exact ⟨h0_mem, h0_not_bnd, h01_bnd⟩

end NonVacuity

end Papers.arxiv_2607_10216

end
