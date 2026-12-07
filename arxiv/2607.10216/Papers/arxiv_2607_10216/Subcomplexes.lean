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

public import Papers.arxiv_2607_10216.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Link

/-!
# Subcomplexes: Links, Face Boundaries, Stars, and Star Complements

This module formalizes Section 2.2 of Garett Cunningham, Daniel Zach, and Stefan Friedl,
*Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean* (`arXiv:2607.10216v1`),
under standard Lean axioms on TauCeti's canonical `PreAbstractSimplicialComplex.link`,
`PreAbstractSimplicialComplex.simplexBoundary`, `PreAbstractSimplicialComplex.closedStar`,
`PreAbstractSimplicialComplex.deletion`, and `PreAbstractSimplicialComplex.simplex` constructions.

## Main declarations

- `Papers.arxiv_2607_10216.linkSimplicialIso`, `link_simplicialUnion`, `link_simplicialInter`,
  `link_simplicialCoe_image`, `link_simplicialCoe_restrict_image`, `link_of_face_complement`:
  preservation of links under simplicial isomorphisms and coercions, distributivity over
  unions and intersections, and iterated links over subface complements.
- `Papers.arxiv_2607_10216.faceBoundary_mem_iff_subset`, `faceBoundary_subface_subcomplex`,
  `faceBoundarySimplicialIso`, `faceBoundarySimplicialIsoOfEquiv`,
  `faceBoundary_simplicialIso_of_card_eq`, `faceBoundary_simplicialCoe_image`,
  `faceBoundary_map_simplicialCoe`, `faceBoundary_simplicialCoe_restrict_image`:
  characterization, monotonicity, isomorphism invariance, and coercion equivariance for simplex
  boundaries.
- `Papers.arxiv_2607_10216.starSimplicialIso`, `starComplementSimplicialIso`,
  `starComplement_simplicialCoe_image`, `starComplement_simplicialCoe_restrict_image`:
  invariance of closed stars and deletions (star complements) under simplicial isomorphisms and
  commutativity of deletions with simplicial coercions.

## Source correspondence

- `main.tex`, `arXiv:2607.10216v1` (Section 2.2, lines 326–444):
  - Lines 329–366: `linkSimplicialIso`, `link_simplicialUnion`, `link_simplicialInter`,
    `link_simplicialCoe_image`, `link_simplicialCoe_restrict_image`, `link_of_face_complement`.
  - Lines 375–402: `faceBoundary_mem_iff_subset`, `faceBoundary_subface_subcomplex`,
    `faceBoundarySimplicialIso`, `faceBoundarySimplicialIsoOfEquiv`,
    `faceBoundary_simplicialIso_of_card_eq`, `faceBoundary_simplicialCoe_image`,
    `faceBoundary_map_simplicialCoe`, `faceBoundary_simplicialCoe_restrict_image`.
  - Lines 403–444: `starSimplicialIso`, `starComplementSimplicialIso`,
    `starComplement_simplicialCoe_image`, `starComplement_simplicialCoe_restrict_image`.

## Formalization Notes

- `linkSimplicialIso` (Proposition 2.7, `main.tex:338`), `link_simplicialCoe_image`
  (Proposition 2.9, `main.tex:353`), `starSimplicialIso` (Proposition 2.15, `main.tex:415`),
  `starComplementSimplicialIso` (Proposition 2.16, `main.tex:431`), and
  `starComplement_simplicialCoe_image` (Proposition 2.17, `main.tex:438`) make explicit the
  tacit vertex-subset condition `(s : Set E) ⊆ K.vertices`, since `SimplicialIso` and
  `SimplicialCoe` only constrain maps on `K.vertices`.
-/

public section

namespace Papers.arxiv_2607_10216

open Finset PreAbstractSimplicialComplex Set

section Links

variable {E F : Type*}

/-- A simplicial isomorphism `e : SimplicialIso K L` restricts to a simplicial isomorphism between
`link K s` and `link L (s.image e.toFun)` whenever `s ⊆ K.vertices`. -/
def linkSimplicialIso [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) :
    SimplicialIso (link K s) (link L (s.image e.toFun)) where
  toFun :=
    { toFun := e.toFun
      map_face' := fun ρ hρ ↦ by
        obtain ⟨hρK, hdis, hρsK⟩ := mem_link.mp hρ
        refine mem_link.mpr ⟨e.toFun.map_face hρK, ?_, ?_⟩
        · refine Finset.disjoint_left.mpr fun y hyρ hys ↦ ?_
          obtain ⟨a, haρ, rfl⟩ := Finset.mem_image.mp hyρ
          obtain ⟨b, hbs, hab⟩ := Finset.mem_image.mp hys
          have hab_eq : a = b :=
            e.injOn_vertices (subset_vertices_of_mem hρK haρ) (hs hbs) hab.symm
          exact Finset.disjoint_left.mp hdis haρ (hab_eq ▸ hbs)
        · rw [← Finset.image_union]
          exact e.toFun.map_face hρsK }
  invFun :=
    { toFun := e.invFun
      map_face' := fun τ hτ ↦ by
        obtain ⟨hτL, hdis, hτsL⟩ := mem_link.mp hτ
        refine mem_link.mpr ⟨e.invFun.map_face hτL, ?_, ?_⟩
        · refine Finset.disjoint_right.mpr fun x hxs hxτ ↦ ?_
          obtain ⟨y, hyτ, rfl⟩ := Finset.mem_image.mp hxτ
          have hxy : e.toFun (e.invFun y) = y :=
            e.right_inv (mem_vertices_of_mem hτL hyτ)
          have hy_s : y ∈ s.image e.toFun := hxy ▸ Finset.mem_image_of_mem e.toFun hxs
          exact Finset.disjoint_left.mp hdis hyτ hy_s
        · have himg : (τ ∪ s.image e.toFun).image e.invFun = τ.image e.invFun ∪ s := by
            rw [Finset.image_union, e.image_invFun_image_toFun hs]
          rw [← himg]
          exact e.invFun.map_face hτsL }
  left_inv hx := e.left_inv (vertices_mono link_le hx)
  right_inv hy := e.right_inv (vertices_mono link_le hy)

/-- The forward underlying function of `linkSimplicialIso` agrees with `e.toFun`. -/
@[simp]
theorem toFun_link_simplicialIso_apply [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) (x : E) :
    (linkSimplicialIso e hs).toFun x = e.toFun x := by rfl

/-- The inverse underlying function of `linkSimplicialIso` agrees with `e.invFun`. -/
@[simp]
theorem invFun_link_simplicialIso_apply [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) (y : F) :
    (linkSimplicialIso e hs).invFun y = e.invFun y := by rfl

/-- Taking the link of a simplex distributes over the union of two simplicial complexes. -/
theorem link_simplicialUnion [DecidableEq E]
    (K L : PreAbstractSimplicialComplex E) (s : Finset E) :
    link (K ⊔ L) s = link K s ⊔ link L s := by
  apply SetLike.ext
  intro ρ
  change ρ ∈ link (K ⊔ L) s ↔ ρ ∈ link K s ∨ ρ ∈ link L s
  simp only [mem_link_nonempty]
  change (ρ.Nonempty ∧ Disjoint ρ s ∧ (ρ ∪ s ∈ K ∨ ρ ∪ s ∈ L)) ↔
    (ρ.Nonempty ∧ Disjoint ρ s ∧ ρ ∪ s ∈ K) ∨ (ρ.Nonempty ∧ Disjoint ρ s ∧ ρ ∪ s ∈ L)
  tauto

/-- Taking the link of a simplex distributes over the intersection of two simplicial complexes. -/
theorem link_simplicialInter [DecidableEq E]
    (K L : PreAbstractSimplicialComplex E) (s : Finset E) :
    link (K ⊓ L) s = link K s ⊓ link L s := by
  apply SetLike.ext
  intro ρ
  simp only [mem_inf, mem_link_nonempty]
  tauto

/-- A simplicial coercion `φ : SimplicialCoe K F` commutes with taking the link of any subset
`s ⊆ K.vertices`: `(link K s).map φ.coe = link φ.image (s.image φ.coe)`. -/
theorem link_simplicialCoe_image [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) {s : Finset E}
    (hs : (s : Set E) ⊆ K.vertices) :
    (link K s).map φ.coe = link φ.image (s.image φ.coe) := by
  apply SetLike.ext
  intro τ
  rw [mem_map_iff, mem_link]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρK, hdis, hρsK⟩ := mem_link.mp hρ
    refine ⟨φ.mem_image_iff.mpr ⟨ρ, hρK, rfl⟩, ?_, ?_⟩
    · refine Finset.disjoint_left.mpr fun y hyρ hys ↦ ?_
      obtain ⟨a, haρ, rfl⟩ := Finset.mem_image.mp hyρ
      obtain ⟨b, hbs, hab⟩ := Finset.mem_image.mp hys
      have hab_eq : a = b := φ.injOn (subset_vertices_of_mem hρK haρ) (hs hbs) hab.symm
      exact Finset.disjoint_left.mp hdis haρ (hab_eq ▸ hbs)
    · rw [← Finset.image_union]
      exact φ.mem_image_iff.mpr ⟨ρ ∪ s, hρsK, rfl⟩
  · rintro ⟨hτimg, hdis, hτsimg⟩
    obtain ⟨ρ, hρK, rfl⟩ := φ.mem_image_iff.mp hτimg
    obtain ⟨u, huK, hu_eq⟩ := φ.mem_image_iff.mp hτsimg
    have hρs_sub : ((ρ ∪ s : Finset E) : Set E) ⊆ K.vertices := by
      rw [Finset.coe_union]
      exact Set.union_subset (subset_vertices_of_mem hρK) hs
    have himg_eq : u.image φ.coe = (ρ ∪ s).image φ.coe := by
      rw [Finset.image_union]
      exact hu_eq
    have hu_eq' : u = ρ ∪ s :=
      (φ.image_eq_image_iff (subset_vertices_of_mem huK) hρs_sub).mp himg_eq
    have hρsK : ρ ∪ s ∈ K := hu_eq' ▸ huK
    have hdis' : Disjoint ρ s := by
      refine Finset.disjoint_left.mpr fun x hxρ hxs ↦ ?_
      exact Finset.disjoint_left.mp hdis
        (Finset.mem_image_of_mem φ.coe hxρ) (Finset.mem_image_of_mem φ.coe hxs)
    exact ⟨ρ, mem_link.mpr ⟨hρK, hdis', hρsK⟩, rfl⟩

/-- Bundled-restriction version of `link_simplicialCoe_image` expressed via `SimplicialCoe.image`.
-/
theorem link_simplicialCoe_restrict_image [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) {s : Finset E}
    (hs : (s : Set E) ⊆ K.vertices) :
    (φ.restrict (link_le (σ := s))).image = link φ.image (s.image φ.coe) := by
  rw [SimplicialCoe.image_def, SimplicialCoe.coe_restrict]
  exact link_simplicialCoe_image φ hs

/-- For any subface `t ⊆ s`, the link of `s` in `K` equals the link of `s \ t` inside `link K t`.
-/
theorem link_of_face_complement [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    {t s : Finset E} (hts : t ⊆ s) :
    link K s = link (link K t) (s \ t) := by
  rw [link_link disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hts]

end Links

section FaceBoundaries

variable {E F : Type*}

/-- Membership in the boundary of a simplex `s` is equivalent to being a nonempty proper subset
of `s`. -/
theorem faceBoundary_mem_iff_subset {s t : Finset E} :
    t ∈ simplexBoundary s ↔ t ⊂ s ∧ t ≠ ∅ := by
  rw [mem_simplexBoundary, Finset.nonempty_iff_ne_empty, and_comm]

/-- If `s ⊆ t`, then the boundary complex of `s` is a subcomplex of the boundary complex of `t`.
-/
theorem faceBoundary_subface_subcomplex {s t : Finset E} (h : s ⊆ t) :
    simplexBoundary s ≤ simplexBoundary t :=
  simplexBoundary_mono h

/-- Every simplicial isomorphism between two simplices `simplex s` and `simplex t` restricts to a
simplicial isomorphism between their boundaries `simplexBoundary s` and `simplexBoundary t`. -/
def faceBoundarySimplicialIso [DecidableEq E] [DecidableEq F]
    {s : Finset E} {t : Finset F} (e : SimplicialIso (simplex s) (simplex t)) :
    SimplicialIso (simplexBoundary s) (simplexBoundary t) where
  toFun :=
    { toFun := e.toFun
      map_face' := fun u hu ↦ by
        obtain ⟨hune, hus⟩ := mem_simplexBoundary.mp hu
        have hmap : simplex (s.image e.toFun) = simplex t := by
          rw [← map_simplex, e.map_toFun_eq]
        have hs_img : s.image e.toFun = t := by
          have hle : simplex (s.image e.toFun) ≤ simplex t := hmap.le
          have hge : simplex t ≤ simplex (s.image e.toFun) := hmap.ge
          exact Finset.Subset.antisymm
            (simplex_le_simplex_iff.mp hle) (simplex_le_simplex_iff.mp hge)
        have hu_sub_v : (u : Set E) ⊆ (simplex s).vertices := by
          rw [vertices_simplex]
          exact hus.subset
        have hs_sub_v : (s : Set E) ⊆ (simplex s).vertices := by
          rw [vertices_simplex]
        refine mem_simplexBoundary.mpr ⟨hune.image e.toFun, ?_⟩
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (Finset.image_subset_image hus.subset).trans hs_img.le
        · intro heq
          have heq' : u.image e.toFun = s.image e.toFun := heq.trans hs_img.symm
          have hu_eq_s : u = s := by
            have := congrArg (fun a : Finset F ↦ a.image e.invFun) heq'
            rwa [e.image_invFun_image_toFun hu_sub_v,
              e.image_invFun_image_toFun hs_sub_v] at this
          exact hus.ne hu_eq_s }
  invFun :=
    { toFun := e.invFun
      map_face' := fun v hv ↦ by
        obtain ⟨hvne, hvt⟩ := mem_simplexBoundary.mp hv
        have hmap : simplex (t.image e.invFun) = simplex s := by
          rw [← map_simplex, ← SimplicialIso.toFun_symm, e.symm.map_toFun_eq]
        have ht_img : t.image e.invFun = s := by
          have hle : simplex (t.image e.invFun) ≤ simplex s := hmap.le
          have hge : simplex s ≤ simplex (t.image e.invFun) := hmap.ge
          exact Finset.Subset.antisymm
            (simplex_le_simplex_iff.mp hle) (simplex_le_simplex_iff.mp hge)
        have hv_sub_v : (v : Set F) ⊆ (simplex t).vertices := by
          rw [vertices_simplex]
          exact hvt.subset
        have ht_sub_v : (t : Set F) ⊆ (simplex t).vertices := by
          rw [vertices_simplex]
        refine mem_simplexBoundary.mpr ⟨hvne.image e.invFun, ?_⟩
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (Finset.image_subset_image hvt.subset).trans ht_img.le
        · intro heq
          have heq' : v.image e.invFun = t.image e.invFun := heq.trans ht_img.symm
          have hv_eq_t : v = t := by
            have := congrArg (fun a : Finset E ↦ a.image e.toFun) heq'
            rwa [e.image_toFun_image_invFun hv_sub_v,
              e.image_toFun_image_invFun ht_sub_v] at this
          exact hvt.ne hv_eq_t }
  left_inv hx := e.left_inv (vertices_mono simplexBoundary_le_simplex hx)
  right_inv hy := e.right_inv (vertices_mono simplexBoundary_le_simplex hy)

/-- The forward underlying function of `faceBoundarySimplicialIso` agrees with `e.toFun`. -/
@[simp]
theorem toFun_faceBoundary_simplicialIso_apply [DecidableEq E] [DecidableEq F]
    {s : Finset E} {t : Finset F} (e : SimplicialIso (simplex s) (simplex t)) (x : E) :
    (faceBoundarySimplicialIso e).toFun x = e.toFun x := by rfl

/-- The inverse underlying function of `faceBoundarySimplicialIso` agrees with `e.invFun`. -/
@[simp]
theorem invFun_faceBoundary_simplicialIso_apply [DecidableEq E] [DecidableEq F]
    {s : Finset E} {t : Finset F} (e : SimplicialIso (simplex s) (simplex t)) (y : F) :
    (faceBoundarySimplicialIso e).invFun y = e.invFun y := by rfl

/-- Any bijection `s ≃ t` between vertex finsets (over nonempty ambient vertex types) induces a
simplicial isomorphism between their boundaries `simplexBoundary s` and `simplexBoundary t`. -/
noncomputable def faceBoundarySimplicialIsoOfEquiv [DecidableEq E] [DecidableEq F]
    [Nonempty E] [Nonempty F] {s : Finset E} {t : Finset F} (e : s ≃ t) :
    SimplicialIso (simplexBoundary s) (simplexBoundary t) :=
  faceBoundarySimplicialIso
    { toFun :=
        { toFun := fun x ↦ if hx : x ∈ s then (e ⟨x, hx⟩ : F) else Classical.arbitrary F
          map_face' := fun u hu ↦ by
            obtain ⟨hune, hus⟩ := mem_simplex.mp hu
            refine mem_simplex.mpr ⟨hune.image _, fun y hy ↦ ?_⟩
            obtain ⟨x, hxu, rfl⟩ := Finset.mem_image.mp hy
            have hxs : x ∈ s := hus hxu
            split_ifs
            exact (e ⟨x, hxs⟩).2 }
      invFun :=
        { toFun := fun y ↦ if hy : y ∈ t then (e.symm ⟨y, hy⟩ : E) else Classical.arbitrary E
          map_face' := fun v hv ↦ by
            obtain ⟨hvne, hvt⟩ := mem_simplex.mp hv
            refine mem_simplex.mpr ⟨hvne.image _, fun x hx ↦ ?_⟩
            obtain ⟨y, hyv, rfl⟩ := Finset.mem_image.mp hx
            have hyt : y ∈ t := hvt hyv
            split_ifs
            exact (e.symm ⟨y, hyt⟩).2 }
      left_inv := fun {x} hx ↦ by
        rw [vertices_simplex] at hx
        have hxs : x ∈ s := hx
        simp only [SimplicialMap.coe_mk, hxs, ↓reduceDIte, Finset.coe_mem]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hxs⟩)
      right_inv := fun {y} hy ↦ by
        rw [vertices_simplex] at hy
        have hyt : y ∈ t := hy
        simp only [SimplicialMap.coe_mk, hyt, ↓reduceDIte, Finset.coe_mem]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hyt⟩) }

/-- Equal-cardinality finsets (over nonempty ambient vertex types) have isomorphic simplex
boundaries. -/
theorem faceBoundary_simplicialIso_of_card_eq [DecidableEq E] [DecidableEq F]
    [Nonempty E] [Nonempty F] {s : Finset E} {t : Finset F} (hcard : s.card = t.card) :
    Nonempty (SimplicialIso (simplexBoundary s) (simplexBoundary t)) := by
  have he : Nonempty (s ≃ t) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa only [Fintype.card_coe] using hcard
  exact he.elim fun e ↦ ⟨faceBoundarySimplicialIsoOfEquiv e⟩

/-- Taking the image of a simplex boundary under a map injective on its vertex set yields the
boundary of the image simplex. -/
theorem faceBoundary_simplicialCoe_image [DecidableEq F]
    {s : Finset E} (φ : E → F) (hφ : Set.InjOn φ (s : Set E)) :
    (simplexBoundary s).map φ = simplexBoundary (s.image φ) := by
  apply SetLike.ext
  intro τ
  rw [mem_map_iff, mem_simplexBoundary]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hune, hus⟩ := mem_simplexBoundary.mp hu
    refine ⟨hune.image φ, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.image_subset_image hus.subset, fun heq ↦ ?_⟩⟩
    have hcard_u : (u.image φ).card = u.card :=
      Finset.card_image_of_injOn (hφ.mono hus.subset)
    have hcard_s : (s.image φ).card = s.card := Finset.card_image_of_injOn hφ
    have hlt : u.card < s.card := Finset.card_lt_card hus
    have hceq : (u.image φ).card = (s.image φ).card := congrArg Finset.card heq
    omega
  · rintro ⟨hτne, hτss⟩
    obtain ⟨u, hus, hu_eq⟩ := Finset.subset_image_iff.mp hτss.subset
    refine ⟨u, mem_simplexBoundary.mpr ⟨?_, ?_⟩, hu_eq⟩
    · exact Finset.image_nonempty.mp (hu_eq ▸ hτne)
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hus, fun heq ↦ ?_⟩
      apply hτss.ne
      rw [← hu_eq, heq]

/-- A simplicial coercion `φ : SimplicialCoe (simplex s) F` maps `simplexBoundary s` onto
`simplexBoundary (s.image φ.coe)`. -/
theorem faceBoundary_map_simplicialCoe [DecidableEq F]
    {s : Finset E} (φ : SimplicialCoe (simplex s) F) :
    (simplexBoundary s).map φ.coe = simplexBoundary (s.image φ.coe) :=
  faceBoundary_simplicialCoe_image φ.coe (by simpa [vertices_simplex] using φ.injOn)

/-- Bundled-restriction version of `faceBoundary_map_simplicialCoe` expressed via
`SimplicialCoe.image`. -/
theorem faceBoundary_simplicialCoe_restrict_image [DecidableEq F]
    {s : Finset E} (φ : SimplicialCoe (simplex s) F) :
    (φ.restrict simplexBoundary_le_simplex).image = simplexBoundary (s.image φ.coe) := by
  rw [SimplicialCoe.image_def, SimplicialCoe.coe_restrict]
  exact faceBoundary_map_simplicialCoe φ

end FaceBoundaries

section StarsAndDeletions

variable {E F : Type*}

/-- A simplicial isomorphism `e : SimplicialIso K L` restricts to a simplicial isomorphism between
`closedStar K s` and `closedStar L (s.image e.toFun)` whenever `s ⊆ K.vertices`. -/
def starSimplicialIso [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) :
    SimplicialIso (closedStar K s) (closedStar L (s.image e.toFun)) where
  toFun :=
    { toFun := e.toFun
      map_face' := fun ρ hρ ↦ by
        obtain ⟨hρK, hρsK⟩ := mem_closedStar.mp hρ
        refine mem_closedStar.mpr ⟨e.toFun.map_face hρK, ?_⟩
        rw [← Finset.image_union]
        exact e.toFun.map_face hρsK }
  invFun :=
    { toFun := e.invFun
      map_face' := fun τ hτ ↦ by
        obtain ⟨hτL, hτsL⟩ := mem_closedStar.mp hτ
        refine mem_closedStar.mpr ⟨e.invFun.map_face hτL, ?_⟩
        have himg : (τ ∪ s.image e.toFun).image e.invFun = τ.image e.invFun ∪ s := by
          rw [Finset.image_union, e.image_invFun_image_toFun hs]
        rw [← himg]
        exact e.invFun.map_face hτsL }
  left_inv hx := e.left_inv (vertices_mono closedStar_le hx)
  right_inv hy := e.right_inv (vertices_mono closedStar_le hy)

/-- The forward underlying function of `starSimplicialIso` agrees with `e.toFun`. -/
@[simp]
theorem toFun_star_simplicialIso_apply [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) (x : E) :
    (starSimplicialIso e hs).toFun x = e.toFun x := by rfl

/-- The inverse underlying function of `starSimplicialIso` agrees with `e.invFun`. -/
@[simp]
theorem invFun_star_simplicialIso_apply [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) (y : F) :
    (starSimplicialIso e hs).invFun y = e.invFun y := by rfl

/-- A simplicial isomorphism `e : SimplicialIso K L` restricts to a simplicial isomorphism between
the star complements `deletion K s` and `deletion L (s.image e.toFun)` whenever
`s ⊆ K.vertices`. -/
def starComplementSimplicialIso [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) :
    SimplicialIso (deletion K s) (deletion L (s.image e.toFun)) where
  toFun :=
    { toFun := e.toFun
      map_face' := fun ρ hρ ↦ by
        obtain ⟨hρK, hnot⟩ := mem_deletion.mp hρ
        refine mem_deletion.mpr ⟨e.toFun.map_face hρK, fun hsub ↦ hnot ?_⟩
        have himg : (s.image e.toFun).image e.invFun ⊆ (ρ.image e.toFun).image e.invFun :=
          Finset.image_subset_image hsub
        rwa [e.image_invFun_image_toFun hs,
          e.image_invFun_image_toFun (subset_vertices_of_mem hρK)] at himg }
  invFun :=
    { toFun := e.invFun
      map_face' := fun τ hτ ↦ by
        obtain ⟨hτL, hnot⟩ := mem_deletion.mp hτ
        refine mem_deletion.mpr ⟨e.invFun.map_face hτL, fun hsub ↦ hnot ?_⟩
        have himg : s.image e.toFun ⊆ (τ.image e.invFun).image e.toFun :=
          Finset.image_subset_image hsub
        rwa [e.image_toFun_image_invFun (subset_vertices_of_mem hτL)] at himg }
  left_inv hx := e.left_inv (vertices_mono deletion_le hx)
  right_inv hy := e.right_inv (vertices_mono deletion_le hy)

/-- The forward underlying function of `starComplementSimplicialIso` agrees with `e.toFun`. -/
@[simp]
theorem toFun_starComplement_simplicialIso_apply [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) (x : E) :
    (starComplementSimplicialIso e hs).toFun x = e.toFun x := by rfl

/-- The inverse underlying function of `starComplementSimplicialIso` agrees with `e.invFun`. -/
@[simp]
theorem invFun_starComplement_simplicialIso_apply [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) (y : F) :
    (starComplementSimplicialIso e hs).invFun y = e.invFun y := by rfl

/-- A simplicial coercion `φ : SimplicialCoe K F` commutes with taking the star complement
(deletion) of any subset `s ⊆ K.vertices`:
`(deletion K s).map φ.coe = deletion φ.image (s.image φ.coe)`. -/
theorem starComplement_simplicialCoe_image [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) {s : Finset E}
    (hs : (s : Set E) ⊆ K.vertices) :
    (deletion K s).map φ.coe = deletion φ.image (s.image φ.coe) := by
  apply SetLike.ext
  intro τ
  rw [mem_map_iff, mem_deletion]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρK, hnot⟩ := mem_deletion.mp hρ
    refine ⟨φ.mem_image_iff.mpr ⟨ρ, hρK, rfl⟩, fun hsub ↦ hnot fun x hxs ↦ ?_⟩
    obtain ⟨y, hyρ, hyx⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem φ.coe hxs))
    have hy_eq : y = x := φ.injOn (subset_vertices_of_mem hρK hyρ) (hs hxs) hyx
    exact hy_eq ▸ hyρ
  · rintro ⟨hτimg, hnot⟩
    obtain ⟨ρ, hρK, rfl⟩ := φ.mem_image_iff.mp hτimg
    refine ⟨ρ, mem_deletion.mpr ⟨hρK, fun hsub ↦ ?_⟩, rfl⟩
    exact hnot (Finset.image_subset_image hsub)

/-- Bundled-restriction version of `starComplement_simplicialCoe_image` expressed via
`SimplicialCoe.image`. -/
theorem starComplement_simplicialCoe_restrict_image [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) {s : Finset E}
    (hs : (s : Set E) ⊆ K.vertices) :
    (φ.restrict (deletion_le (σ := s))).image = deletion φ.image (s.image φ.coe) := by
  rw [SimplicialCoe.image_def, SimplicialCoe.coe_restrict]
  exact starComplement_simplicialCoe_image φ hs

end StarsAndDeletions

end Papers.arxiv_2607_10216

end
