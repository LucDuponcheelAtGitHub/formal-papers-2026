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
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

import Mathlib.Tactic.Linarith

/-!
# Joins and Cones of Abstract Simplicial Complexes

This module formalizes the disjoint-union join of faces, the simplicial join `simplicialJoin`,
the cone `cone`, the first-coordinate join projection `simplicialJoinProj`, and their algebraic,
isomorphism, dimension, link, and star-complement properties from Section 2 of Garett Cunningham,
Daniel Zach, and Stefan Friedl, *Formalizing Abstract Simplicial Complexes & Stellar Subdivisions
in Lean* (`arXiv:2607.10216v1`), under standard Lean axioms, bridged explicitly to TauCeti's
sum-type join `PreAbstractSimplicialComplex.join`.

## Main declarations

- `Papers.arxiv_2607_10216.faceDisjointUnion`: tagged disjoint union
  `s ×ˢ {0} ∪ t ×ˢ {1}` in `Finset (E × 𝕜)` over a semiring `𝕜`.
- `Papers.arxiv_2607_10216.simplicialJoin`: join `K ⋆ L` of two `PreAbstractSimplicialComplex`es
  over `E`, along with `simplicialJoinIsoTauCetiJoin` bridging to TauCeti's
  `PreAbstractSimplicialComplex.join K L`.
- `Papers.arxiv_2607_10216.cone`, `coneSimplicialIso`, `cone_dim`: cone over a complex at an
  apex `x`, isomorphism invariance, and dimension shift `dim K + 1`.
- `Papers.arxiv_2607_10216.simplicialJoinAssoc`, `simplicialJoinComm`,
  `simplicialJoinSimplicialIso`, `simplicialJoinBotRight`, `simplicialJoinBotLeft`:
  isomorphism laws for the join.
- `Papers.arxiv_2607_10216.simplicialJoin_simplicialUnion_left`,
  `simplicialJoin_simplicialUnion_right`, `simplicialJoin_simplicialInter_left`,
  `simplicialJoin_simplicialInter_right`, `simplicialJoin_subcomplex`, `dim_of_join`:
  distributivity over unions and intersections, monotonicity, and join dimension formula.
- `Papers.arxiv_2607_10216.simplicialJoinProj`, `simplicialCoeSimplicialJoinProj`,
  `simplicialJoinProj_mem`, `simplicialJoinProj_mem_vertices`: projection of a join onto `E` and
  its coercion certificate under disjoint vertex sets.
- `Papers.arxiv_2607_10216.simplicialJoin_link`, `simplicialJoin_starComplement_left`:
  interaction of joins with links and star complements (deletions).

## Source correspondence

- `main.tex`, `arXiv:2607.10216v1` (lines 445–591):
  - Lines 450–470 (`Cones`): `cone`, `coneSimplicialIso`, `cone_dim`.
  - Lines 485–503 (`Disjoint Unions & Joins`): `faceDisjointUnion`, `simplicialJoin`.
  - Lines 507–555: `simplicialJoinAssoc`, `simplicialJoinComm`, `simplicialJoinSimplicialIso`,
    `simplicialJoinBotRight`, `simplicialJoinBotLeft`, `simplicialJoin_simplicialUnion_left`,
    `simplicialJoin_simplicialUnion_right`, `simplicialJoin_simplicialInter_left`,
    `simplicialJoin_simplicialInter_right`, `simplicialJoin_subcomplex`, `dim_of_join`.
  - Lines 560–591: `simplicialJoinProj`, `simplicialJoinProj_mem`,
    `simplicialJoinProj_mem_vertices`, `simplicialJoin_link`, `simplicialJoin_starComplement_left`.

## Formalization Notes

- `cone`, `coneSimplicialIso`, and `cone_dim` (Proposition 2.18, `main.tex:450-470`) omit the
  redundant fresh-apex assumptions `x ∉ K.vertices` and `y ∉ L.vertices`, and `cone_dim` /
  `dim_of_join` (Proposition 2.26, `main.tex:552`) use `K.faces.Finite` (and `L.faces.Finite`)
  instead of `[Fintype K.faces]`.
- `simplicialJoinAssoc` (Proposition 2.20, `main.tex:507-515`) takes coercions of domain type
  `E × 𝕜 → E` rather than `main.tex:509`'s prose typo `E → E`.
- Proposition 2.23 (`main.tex:531`) prints `K ⋆ (L ∪ Z) = (K ⋆ Z) ∪ (L ⋆ Z)` instead of
  `(K ⋆ L) ∪ (K ⋆ Z)`; formalized here with the true right-hand side as
  `simplicialJoin_simplicialUnion_right`.
- Proposition 2.24 (`main.tex:538`) prints `K ⋆ (L ∩ Z) = (K ⋆ Z) ∩ (L ⋆ Z)` instead of
  `(K ⋆ L) ∩ (K ⋆ Z)`; formalized here with the true right-hand side as
  `simplicialJoin_simplicialInter_right`.
- `simplicialJoin_link` (Proposition 2.29, `main.tex:581`) makes explicit `s = ∅ ∨ s ∈ K` and
  `t = ∅ ∨ t ∈ L`; `simplicialJoin_starComplement_left` (Proposition 2.30, `main.tex:587`) makes
  explicit `s.Nonempty`.
-/

public section

namespace Papers.arxiv_2607_10216

open Finset PreAbstractSimplicialComplex Set

section FaceDisjointUnion

variable (𝕜 : Type*) {E : Type*} [DecidableEq 𝕜] [DecidableEq E] [Semiring 𝕜]

/-- Disjoint union of two finite sets `s` and `t` tagged into `E × 𝕜` via `0` and `1`. -/
def faceDisjointUnion (s t : Finset E) : Finset (E × 𝕜) :=
  s ×ˢ {0} ∪ t ×ˢ {1}

lemma faceDisjointUnion_def (s t : Finset E) :
    faceDisjointUnion 𝕜 s t = s ×ˢ {0} ∪ t ×ˢ {1} := by
  rfl

@[simp, grind =]
theorem mem_faceDisjointUnion_iff {s t : Finset E} {p : E × 𝕜} :
    p ∈ faceDisjointUnion 𝕜 s t ↔ (p.1 ∈ s ∧ p.2 = 0) ∨ (p.1 ∈ t ∧ p.2 = 1) := by
  rcases p with ⟨x, c⟩
  simp [faceDisjointUnion_def, eq_comm]

@[simp]
theorem faceDisjointUnion_empty_left (t : Finset E) :
    faceDisjointUnion 𝕜 ∅ t = t ×ˢ {1} := by
  simp [faceDisjointUnion_def]

@[simp]
theorem faceDisjointUnion_empty_right (s : Finset E) :
    faceDisjointUnion 𝕜 s ∅ = s ×ˢ {0} := by
  simp [faceDisjointUnion_def]

@[simp]
theorem faceDisjointUnion_eq_empty_iff {s t : Finset E} :
    faceDisjointUnion 𝕜 s t = ∅ ↔ s = ∅ ∧ t = ∅ := by
  simp only [faceDisjointUnion_def, Finset.union_eq_empty, Finset.product_eq_empty,
    Finset.singleton_ne_empty, or_false]

/-- A tagged disjoint union is nonempty iff at least one component is nonempty. -/
theorem faceDisjointUnion_nonempty_iff {s t : Finset E} :
    (faceDisjointUnion 𝕜 s t).Nonempty ↔ s.Nonempty ∨ t.Nonempty := by
  simp only [Finset.nonempty_iff_ne_empty, ne_eq, faceDisjointUnion_eq_empty_iff, not_and_or]

@[simp]
theorem image_fst_faceDisjointUnion (s t : Finset E) :
    (faceDisjointUnion 𝕜 s t).image Prod.fst = s ∪ t := by
  ext x
  simp only [Finset.mem_image, mem_faceDisjointUnion_iff, Finset.mem_union, Prod.exists]
  constructor
  · rintro ⟨a, c, (⟨ha, _⟩ | ⟨ha, _⟩), rfl⟩
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro (hx | hx)
    · exact ⟨x, 0, Or.inl ⟨hx, rfl⟩, rfl⟩
    · exact ⟨x, 1, Or.inr ⟨hx, rfl⟩, rfl⟩

section Nontrivial

variable [Nontrivial 𝕜]

omit [DecidableEq 𝕜] [DecidableEq E] in
private theorem disjoint_prod_zero_one (s t : Finset E) :
    Disjoint (s ×ˢ ({0} : Finset 𝕜)) (t ×ˢ ({1} : Finset 𝕜)) := by
  rw [Finset.disjoint_left]
  rintro ⟨x, c⟩ h₁ h₂
  simp only [Finset.mem_product, Finset.mem_singleton] at h₁ h₂
  exact zero_ne_one (h₁.2.symm.trans h₂.2)

@[simp]
theorem card_faceDisjointUnion (s t : Finset E) :
    (faceDisjointUnion 𝕜 s t).card = s.card + t.card := by
  rw [faceDisjointUnion_def, Finset.card_union_of_disjoint (disjoint_prod_zero_one 𝕜 s t)]
  simp

@[simp]
theorem faceDisjointUnion_subset_faceDisjointUnion_iff {s₁ s₂ t₁ t₂ : Finset E} :
    faceDisjointUnion 𝕜 s₁ t₁ ⊆ faceDisjointUnion 𝕜 s₂ t₂ ↔ s₁ ⊆ s₂ ∧ t₁ ⊆ t₂ := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hmem := (mem_faceDisjointUnion_iff 𝕜 (p := (x, (0 : 𝕜)))).mp
        (h ((mem_faceDisjointUnion_iff 𝕜 (p := (x, (0 : 𝕜)))).mpr (Or.inl ⟨hx, rfl⟩)))
      rcases hmem with ⟨hxs, _⟩ | ⟨_, h01⟩
      · exact hxs
      · exact (zero_ne_one h01).elim
    · have hmem := (mem_faceDisjointUnion_iff 𝕜 (p := (y, (1 : 𝕜)))).mp
        (h ((mem_faceDisjointUnion_iff 𝕜 (p := (y, (1 : 𝕜)))).mpr (Or.inr ⟨hy, rfl⟩)))
      rcases hmem with ⟨_, h10⟩ | ⟨hyt, _⟩
      · exact (one_ne_zero h10).elim
      · exact hyt
  · rintro ⟨hs, ht⟩ p hp
    rcases (mem_faceDisjointUnion_iff 𝕜).mp hp with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
    · exact (mem_faceDisjointUnion_iff 𝕜).mpr (Or.inl ⟨hs hp₁, hp₂⟩)
    · exact (mem_faceDisjointUnion_iff 𝕜).mpr (Or.inr ⟨ht hp₁, hp₂⟩)

@[simp]
theorem faceDisjointUnion_eq_faceDisjointUnion_iff {s₁ s₂ t₁ t₂ : Finset E} :
    faceDisjointUnion 𝕜 s₁ t₁ = faceDisjointUnion 𝕜 s₂ t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  simp only [Finset.Subset.antisymm_iff, faceDisjointUnion_subset_faceDisjointUnion_iff]
  tauto

end Nontrivial

end FaceDisjointUnion

section SimplicialJoinDefAndBridge

variable (𝕜 : Type*) {E : Type*} [DecidableEq 𝕜] [DecidableEq E] [Semiring 𝕜] [Nontrivial 𝕜]

/-- The simplicial join `K ⋆ L` in `E × 𝕜`, whose faces are the nonempty tagged disjoint unions
`faceDisjointUnion 𝕜 s t` with `s ∈ K ∨ s = ∅` and `t ∈ L ∨ t = ∅`. -/
def simplicialJoin (K L : PreAbstractSimplicialComplex E) :
    PreAbstractSimplicialComplex (E × 𝕜) where
  faces := {f | ∃ s, (s ∈ K ∨ s = ∅) ∧ ∃ t, (t ∈ L ∨ t = ∅) ∧
    f = faceDisjointUnion 𝕜 s t ∧ f ≠ ∅}
  isRelLowerSet_faces := by
    rintro f ⟨s, hs, t, ht, rfl, hne⟩
    refine ⟨Finset.nonempty_iff_ne_empty.mpr hne, fun {g} hgf hgne ↦ ?_⟩
    let s' : Finset E := (g.filter fun p : E × 𝕜 ↦ p.2 = 0).image Prod.fst
    let t' : Finset E := (g.filter fun p : E × 𝕜 ↦ p.2 = 1).image Prod.fst
    have hs'_sub : s' ⊆ s := by
      intro x hx
      obtain ⟨⟨a, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hgmem, hc⟩ := Finset.mem_filter.mp hmem
      rcases (mem_faceDisjointUnion_iff 𝕜).mp (hgf hgmem) with ⟨ha, _⟩ | ⟨_, h01⟩
      · exact ha
      · exact (zero_ne_one (hc.symm.trans h01)).elim
    have ht'_sub : t' ⊆ t := by
      intro y hy
      obtain ⟨⟨b, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hgmem, hc⟩ := Finset.mem_filter.mp hmem
      rcases (mem_faceDisjointUnion_iff 𝕜).mp (hgf hgmem) with ⟨_, h10⟩ | ⟨hb, _⟩
      · exact (one_ne_zero (hc.symm.trans h10)).elim
      · exact hb
    have hg_eq : g = faceDisjointUnion 𝕜 s' t' := by
      ext ⟨x, c⟩
      rw [mem_faceDisjointUnion_iff]
      constructor
      · intro hxc
        rcases (mem_faceDisjointUnion_iff 𝕜).mp (hgf hxc) with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl ⟨Finset.mem_image.mpr ⟨(x, 0), Finset.mem_filter.mpr ⟨hxc, rfl⟩, rfl⟩,
            rfl⟩
        · exact Or.inr ⟨Finset.mem_image.mpr ⟨(x, 1), Finset.mem_filter.mpr ⟨hxc, rfl⟩, rfl⟩,
            rfl⟩
      · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
        · obtain ⟨⟨a, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hgmem, hc⟩ := Finset.mem_filter.mp hmem
          exact hc ▸ hgmem
        · obtain ⟨⟨b, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hgmem, hc⟩ := Finset.mem_filter.mp hmem
          exact hc ▸ hgmem
    refine ⟨s', ?_, t', ?_, hg_eq, hgne.ne_empty⟩
    · by_cases hs' : s' = ∅
      · exact Or.inr hs'
      · refine Or.inl ?_
        rcases hs with hsK | rfl
        · exact (K.isRelLowerSet_faces hsK).2 hs'_sub (Finset.nonempty_iff_ne_empty.mpr hs')
        · exact (hs' (Finset.subset_empty.mp hs'_sub)).elim
    · by_cases ht' : t' = ∅
      · exact Or.inr ht'
      · refine Or.inl ?_
        rcases ht with htL | rfl
        · exact (L.isRelLowerSet_faces htL).2 ht'_sub (Finset.nonempty_iff_ne_empty.mpr ht')
        · exact (ht' (Finset.subset_empty.mp ht'_sub)).elim

lemma faces_simplicialJoin (K L : PreAbstractSimplicialComplex E) :
    (simplicialJoin 𝕜 K L).faces =
      {f | ∃ s, (s ∈ K ∨ s = ∅) ∧ ∃ t, (t ∈ L ∨ t = ∅) ∧
        f = faceDisjointUnion 𝕜 s t ∧ f ≠ ∅} := by
  rfl

@[simp, grind =]
theorem mem_simplicialJoin_iff {K L : PreAbstractSimplicialComplex E} {f : Finset (E × 𝕜)} :
    f ∈ simplicialJoin 𝕜 K L ↔
      ∃ s, (s ∈ K ∨ s = ∅) ∧ ∃ t, (t ∈ L ∨ t = ∅) ∧
        f = faceDisjointUnion 𝕜 s t ∧ f ≠ ∅ := by
  rfl

/-- Characterization of when a tagged disjoint union `faceDisjointUnion 𝕜 s t` is a face of
`simplicialJoin 𝕜 K L`. -/
theorem faceDisjointUnion_mem_simplicialJoin_iff {K L : PreAbstractSimplicialComplex E}
    {s t : Finset E} :
    faceDisjointUnion 𝕜 s t ∈ simplicialJoin 𝕜 K L ↔
      (s ∈ K ∨ s = ∅) ∧ (t ∈ L ∨ t = ∅) ∧ (s.Nonempty ∨ t.Nonempty) := by
  rw [mem_simplicialJoin_iff]
  constructor
  · rintro ⟨s', hs', t', ht', heq, hne⟩
    obtain ⟨rfl, rfl⟩ := (faceDisjointUnion_eq_faceDisjointUnion_iff 𝕜).mp heq
    exact ⟨hs', ht', (faceDisjointUnion_nonempty_iff 𝕜).mp (Finset.nonempty_iff_ne_empty.mpr hne)⟩
  · rintro ⟨hs, ht, hne⟩
    exact ⟨s, hs, t, ht, rfl, ((faceDisjointUnion_nonempty_iff 𝕜).mpr hne).ne_empty⟩

@[simp]
theorem vertices_simplicialJoin (K L : PreAbstractSimplicialComplex E) :
    (simplicialJoin 𝕜 K L).vertices =
      (fun x : E ↦ (x, (0 : 𝕜))) '' K.vertices ∪
        (fun y : E ↦ (y, (1 : 𝕜))) '' L.vertices := by
  ext ⟨x, c⟩
  simp only [mem_vertices, mem_simplicialJoin_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨s, hs, t, ht, heq, _⟩
    have hmem : (x, c) ∈ faceDisjointUnion 𝕜 s t := heq ▸ Finset.mem_singleton_self (x, c)
    rcases (mem_faceDisjointUnion_iff 𝕜).mp hmem with ⟨hxs, rfl⟩ | ⟨hxt, rfl⟩
    · refine Or.inl ⟨x, ?_, rfl⟩
      rcases hs with hsK | rfl
      · exact singleton_mem_of_mem hsK hxs
      · exact (Finset.notMem_empty x hxs).elim
    · refine Or.inr ⟨x, ?_, rfl⟩
      rcases ht with htL | rfl
      · exact singleton_mem_of_mem htL hxt
      · exact (Finset.notMem_empty x hxt).elim
  · rintro (⟨a, ha, hac⟩ | ⟨b, hb, hbc⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hac
      refine ⟨{a}, Or.inl ha, ∅, Or.inr rfl, ?_, Finset.singleton_ne_empty _⟩
      simp [faceDisjointUnion_empty_right]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
      refine ⟨∅, Or.inr rfl, {b}, Or.inl hb, ?_, Finset.singleton_ne_empty _⟩
      simp [faceDisjointUnion_empty_left]

/-- A point `(x, c)` is a vertex of `simplicialJoin 𝕜 K L` iff either `x ∈ K.vertices` and
`c = 0`, or `x ∈ L.vertices` and `c = 1`. -/
theorem mem_vertices_simplicialJoin_iff {K L : PreAbstractSimplicialComplex E} {p : E × 𝕜} :
    p ∈ (simplicialJoin 𝕜 K L).vertices ↔
      (p.1 ∈ K.vertices ∧ p.2 = 0) ∨ (p.1 ∈ L.vertices ∧ p.2 = 1) := by
  rw [vertices_simplicialJoin]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr ⟨hy, rfl⟩
  · rintro (⟨hp, hc⟩ | ⟨hp, hc⟩)
    · exact Or.inl ⟨p.1, hp, Prod.ext rfl hc.symm⟩
    · exact Or.inr ⟨p.1, hp, Prod.ext rfl hc.symm⟩

private def toSum (p : E × 𝕜) : E ⊕ E :=
  if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1

private def ofSum : E ⊕ E → E × 𝕜 :=
  Sum.elim (fun x ↦ (x, 0)) (fun y ↦ (y, 1))

omit [DecidableEq 𝕜] [DecidableEq E] in
private theorem ofSum_injective : Function.Injective (ofSum 𝕜 (E := E)) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Prod.ext_iff.mp h).1
  · exact (zero_ne_one (Prod.ext_iff.mp h).2).elim
  · exact (one_ne_zero (Prod.ext_iff.mp h).2).elim
  · exact congrArg Sum.inr (Prod.ext_iff.mp h).1

omit [DecidableEq E] in
private theorem toSum_ofSum (x : E ⊕ E) : toSum 𝕜 (ofSum 𝕜 x) = x := by
  cases x with
  | inl a => simp [toSum, ofSum]
  | inr b => simp [toSum, ofSum, one_ne_zero]

private theorem image_toSum_faceDisjointUnion (s t : Finset E) :
    (faceDisjointUnion 𝕜 s t).image (toSum 𝕜) = s.disjSum t := by
  ext (a | b)
  · simp only [Finset.mem_image, mem_faceDisjointUnion_iff, Finset.inl_mem_disjSum, toSum]
    constructor
    · rintro ⟨⟨x, c⟩, (⟨hx, rfl⟩ | ⟨_, rfl⟩), heq⟩
      · simp only [↓reduceIte, Sum.inl.injEq] at heq
        exact heq ▸ hx
      · simp [one_ne_zero] at heq
    · intro ha
      exact ⟨(a, 0), Or.inl ⟨ha, rfl⟩, by simp⟩
  · simp only [Finset.mem_image, mem_faceDisjointUnion_iff, Finset.inr_mem_disjSum, toSum]
    constructor
    · rintro ⟨⟨x, c⟩, (⟨_, rfl⟩ | ⟨hx, rfl⟩), heq⟩
      · simp at heq
      · simp only [one_ne_zero, ↓reduceIte, Sum.inr.injEq] at heq
        exact heq ▸ hx
    · intro hb
      exact ⟨(b, 1), Or.inr ⟨hb, rfl⟩, by simp [one_ne_zero]⟩

omit [Nontrivial 𝕜] in
private theorem image_ofSum_disjSum (s t : Finset E) :
    (s.disjSum t).image (ofSum 𝕜) = faceDisjointUnion 𝕜 s t := by
  ext ⟨x, c⟩
  simp only [Finset.mem_image, Finset.mem_disjSum, mem_faceDisjointUnion_iff]
  constructor
  · rintro ⟨z, (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), hz⟩
    · simp only [ofSum, Sum.elim_inl, Prod.mk.injEq] at hz
      exact Or.inl ⟨hz.1 ▸ ha, hz.2.symm⟩
    · simp only [ofSum, Sum.elim_inr, Prod.mk.injEq] at hz
      exact Or.inr ⟨hz.1 ▸ hb, hz.2.symm⟩
  · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩)
    · exact ⟨Sum.inl x, Or.inl ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨Sum.inr x, Or.inr ⟨x, hx, rfl⟩, rfl⟩

/-- Canonical equality identifying `simplicialJoin 𝕜 K L` with the tagged sum-embedding image of
TauCeti's sum-type join `PreAbstractSimplicialComplex.join K L`. -/
theorem simplicialJoin_eq_map_join (K L : PreAbstractSimplicialComplex E) :
    simplicialJoin 𝕜 K L =
      (PreAbstractSimplicialComplex.join K L).map
        (Sum.elim (fun x : E ↦ (x, (0 : 𝕜))) (fun y : E ↦ (y, (1 : 𝕜)))) := by
  change simplicialJoin 𝕜 K L = (PreAbstractSimplicialComplex.join K L).map (ofSum 𝕜)
  ext f
  change f ∈ simplicialJoin 𝕜 K L ↔ f ∈ (PreAbstractSimplicialComplex.join K L).map (ofSum 𝕜)
  rw [mem_simplicialJoin_iff, mem_map_iff]
  constructor
  · rintro ⟨s, hs, t, ht, rfl, hne⟩
    refine ⟨s.disjSum t, PreAbstractSimplicialComplex.disjSum_mem_join_iff.mpr ⟨?_, hs.symm,
      ht.symm⟩, image_ofSum_disjSum 𝕜 s t⟩
    exact (faceDisjointUnion_nonempty_iff 𝕜).mp (Finset.nonempty_iff_ne_empty.mpr hne)
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hne, hK, hL⟩ := PreAbstractSimplicialComplex.mem_join_iff.mp hσ
    have hσ_eq : σ = σ.toLeft.disjSum σ.toRight := Finset.toLeft_disjSum_toRight.symm
    refine ⟨σ.toLeft, hK.symm, σ.toRight, hL.symm, ?_, ?_⟩
    · conv_lhs => rw [hσ_eq, image_ofSum_disjSum]
    · exact (Finset.Nonempty.image hne (ofSum 𝕜)).ne_empty

/-- Canonical simplicial isomorphism between `simplicialJoin 𝕜 K L` and TauCeti's
`PreAbstractSimplicialComplex.join K L`. -/
def simplicialJoinIsoTauCetiJoin (K L : PreAbstractSimplicialComplex E) :
    SimplicialIso (simplicialJoin 𝕜 K L) (PreAbstractSimplicialComplex.join K L) where
  toFun :=
    { toFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      map_face' := fun f hf ↦ by
        obtain ⟨s, hs, t, ht, rfl, hne⟩ := (mem_simplicialJoin_iff 𝕜).mp hf
        change (faceDisjointUnion 𝕜 s t).image (toSum 𝕜) ∈ _
        rw [image_toSum_faceDisjointUnion]
        exact PreAbstractSimplicialComplex.disjSum_mem_join_iff.mpr
          ⟨(faceDisjointUnion_nonempty_iff 𝕜).mp (Finset.nonempty_iff_ne_empty.mpr hne),
            hs.symm, ht.symm⟩ }
  invFun :=
    { toFun := Sum.elim (fun x ↦ (x, 0)) (fun y ↦ (y, 1))
      map_face' := fun σ hσ ↦ by
        change σ.image (Sum.elim (fun x ↦ (x, (0 : 𝕜))) (fun y ↦ (y, (1 : 𝕜)))) ∈
          simplicialJoin 𝕜 K L
        rw [simplicialJoin_eq_map_join]
        exact mem_map_iff.mpr ⟨σ, hσ, rfl⟩ }
  left_inv := fun {p} hp ↦ by
    rcases (mem_vertices_simplicialJoin_iff 𝕜).mp hp with ⟨_, hc⟩ | ⟨_, hc⟩
    · simp only [SimplicialMap.coe_mk, hc, ↓reduceIte, Sum.elim_inl]
      exact Prod.ext rfl hc.symm
    · simp only [SimplicialMap.coe_mk, hc, one_ne_zero, ↓reduceIte, Sum.elim_inr]
      exact Prod.ext rfl hc.symm
  right_inv := fun {x} _ ↦ by
    simp only [SimplicialMap.coe_mk]
    exact toSum_ofSum 𝕜 x

@[simp]
theorem toFun_simplicialJoinIsoTauCetiJoin_apply (K L : PreAbstractSimplicialComplex E)
    (p : E × 𝕜) :
    (simplicialJoinIsoTauCetiJoin 𝕜 K L).toFun p =
      if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1 := by
  rfl

@[simp]
theorem invFun_simplicialJoinIsoTauCetiJoin_apply (K L : PreAbstractSimplicialComplex E)
    (x : E ⊕ E) :
    (simplicialJoinIsoTauCetiJoin 𝕜 K L).invFun x =
      Sum.elim (fun a ↦ (a, 0)) (fun b ↦ (b, 1)) x := by
  rfl

end SimplicialJoinDefAndBridge

section JoinProperties

variable (𝕜 : Type*) [DecidableEq 𝕜] [Semiring 𝕜] [Nontrivial 𝕜]

private theorem vertices_tauCetiJoin {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {v : α ⊕ β} :
    v ∈ (PreAbstractSimplicialComplex.join K L).vertices ↔
      (∃ a ∈ K.vertices, v = Sum.inl a) ∨ (∃ b ∈ L.vertices, v = Sum.inr b) := by
  rw [mem_vertices, PreAbstractSimplicialComplex.mem_join_iff]
  cases v with
  | inl a =>
    have hL : ({Sum.inl a} : Finset (α ⊕ β)).toLeft = {a} := by
      ext x
      simp
    have hR : ({Sum.inl a} : Finset (α ⊕ β)).toRight = ∅ := by
      ext y
      simp
    rw [hL, hR]
    simp only [Finset.singleton_nonempty, true_and, mem_vertices, Sum.inl.injEq, reduceCtorEq]
    constructor
    · rintro ⟨ha | ha, -⟩
      · exact (Finset.singleton_ne_empty a ha).elim
      · exact Or.inl ⟨a, ha, rfl⟩
    · rintro (⟨a', ha', hae⟩ | ⟨b, -, hb⟩)
      · exact ⟨Or.inr (hae ▸ ha'), Or.inl trivial⟩
      · exact hb.elim
  | inr b =>
    have hL : ({Sum.inr b} : Finset (α ⊕ β)).toLeft = ∅ := by
      ext x
      simp
    have hR : ({Sum.inr b} : Finset (α ⊕ β)).toRight = {b} := by
      ext y
      simp
    rw [hL, hR]
    simp only [Finset.singleton_nonempty, true_and, mem_vertices, Sum.inr.injEq, reduceCtorEq]
    constructor
    · rintro ⟨-, hb | hb⟩
      · exact (Finset.singleton_ne_empty b hb).elim
      · exact Or.inr ⟨b, hb, rfl⟩
    · rintro (⟨a, -, ha⟩ | ⟨b', hb', hbe⟩)
      · exact ha.elim
      · exact ⟨Or.inl trivial, Or.inr (hbe ▸ hb')⟩

private def tauCetiJoin_simplicialIso {A₁ A₂ B₁ B₂ : Type*}
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
    {K₁ : PreAbstractSimplicialComplex A₁} {K₂ : PreAbstractSimplicialComplex A₂}
    {L₁ : PreAbstractSimplicialComplex B₁} {L₂ : PreAbstractSimplicialComplex B₂}
    (e₁ : SimplicialIso K₁ K₂) (e₂ : SimplicialIso L₁ L₂) :
    SimplicialIso (PreAbstractSimplicialComplex.join K₁ L₁)
      (PreAbstractSimplicialComplex.join K₂ L₂) where
  toFun := SimplicialMap.ofMapLE (Sum.map e₁.toFun e₂.toFun) (by
    rw [PreAbstractSimplicialComplex.map_join, e₁.map_toFun_eq, e₂.map_toFun_eq])
  invFun := SimplicialMap.ofMapLE (Sum.map e₁.invFun e₂.invFun) (by
    have h₁ : K₂.map e₁.invFun = K₁ := by
      simpa [SimplicialIso.toFun_symm] using e₁.symm.map_toFun_eq
    have h₂ : L₂.map e₂.invFun = L₁ := by
      simpa [SimplicialIso.toFun_symm] using e₂.symm.map_toFun_eq
    rw [PreAbstractSimplicialComplex.map_join, h₁, h₂])
  left_inv := fun {v} hv ↦ by
    rcases vertices_tauCetiJoin.mp hv with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · simp [e₁.left_inv ha]
    · simp [e₂.left_inv hb]
  right_inv := fun {w} hw ↦ by
    rcases vertices_tauCetiJoin.mp hw with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · simp [e₁.right_inv ha]
    · simp [e₂.right_inv hb]

private def swapJoin {E : Type*} [DecidableEq E]
    (K L : PreAbstractSimplicialComplex E) :
    SimplicialIso (PreAbstractSimplicialComplex.join K L)
      (PreAbstractSimplicialComplex.join L K) where
  toFun := SimplicialMap.ofMapLE Sum.swap PreAbstractSimplicialComplex.map_join_swap.le
  invFun := SimplicialMap.ofMapLE Sum.swap PreAbstractSimplicialComplex.map_join_swap.le
  left_inv := fun {x} _ ↦ by simp [SimplicialMap.coe_ofMapLE]
  right_inv := fun {y} _ ↦ by simp [SimplicialMap.coe_ofMapLE]

private theorem mem_join_join_left_iff {E : Type*}
    {K L Z : PreAbstractSimplicialComplex E} {τ : Finset ((E ⊕ E) ⊕ E)} :
    τ ∈ PreAbstractSimplicialComplex.join (PreAbstractSimplicialComplex.join K L) Z ↔
      τ.Nonempty ∧ (τ.toLeft.toLeft = ∅ ∨ τ.toLeft.toLeft ∈ K) ∧
        (τ.toLeft.toRight = ∅ ∨ τ.toLeft.toRight ∈ L) ∧ (τ.toRight = ∅ ∨ τ.toRight ∈ Z) := by
  rw [PreAbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_join_iff]
  constructor
  · rintro ⟨hne, hKL, hZ⟩
    refine ⟨hne, ?_, ?_, hZ⟩
    · rcases hKL with h | ⟨_, hK, _⟩
      · exact Or.inl (by rw [h]; ext x; simp)
      · exact hK
    · rcases hKL with h | ⟨_, _, hL⟩
      · exact Or.inl (by rw [h]; ext x; simp)
      · exact hL
  · rintro ⟨hne, hK, hL, hZ⟩
    refine ⟨hne, ?_, hZ⟩
    by_cases htl : τ.toLeft = ∅
    · exact Or.inl htl
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr htl, hK, hL⟩

private theorem mem_join_join_right_iff {E : Type*}
    {K L Z : PreAbstractSimplicialComplex E} {σ : Finset (E ⊕ (E ⊕ E))} :
    σ ∈ PreAbstractSimplicialComplex.join K (PreAbstractSimplicialComplex.join L Z) ↔
      σ.Nonempty ∧ (σ.toLeft = ∅ ∨ σ.toLeft ∈ K) ∧
        (σ.toRight.toLeft = ∅ ∨ σ.toRight.toLeft ∈ L) ∧
          (σ.toRight.toRight = ∅ ∨ σ.toRight.toRight ∈ Z) := by
  rw [PreAbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_join_iff]
  constructor
  · rintro ⟨hne, hK, hLZ⟩
    refine ⟨hne, hK, ?_, ?_⟩
    · rcases hLZ with h | ⟨_, hL, _⟩
      · exact Or.inl (by rw [h]; ext x; simp)
      · exact hL
    · rcases hLZ with h | ⟨_, _, hZ⟩
      · exact Or.inl (by rw [h]; ext x; simp)
      · exact hZ
  · rintro ⟨hne, hK, hL, hZ⟩
    refine ⟨hne, hK, ?_⟩
    by_cases htr : σ.toRight = ∅
    · exact Or.inl htr
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr htr, hL, hZ⟩

private def tauCetiJoinAssoc {E : Type*} [DecidableEq E]
    (K L Z : PreAbstractSimplicialComplex E) :
    SimplicialIso (PreAbstractSimplicialComplex.join (PreAbstractSimplicialComplex.join K L) Z)
      (PreAbstractSimplicialComplex.join K (PreAbstractSimplicialComplex.join L Z)) where
  toFun :=
    { toFun := Equiv.sumAssoc E E E
      map_face' := fun τ hτ ↦ by
        obtain ⟨hne, hK, hL, hZ⟩ := mem_join_join_left_iff.mp hτ
        have h1 : (τ.image (Equiv.sumAssoc E E E)).toLeft = τ.toLeft.toLeft := by
          ext x
          simp [Equiv.sumAssoc]
        have h2 : (τ.image (Equiv.sumAssoc E E E)).toRight.toLeft = τ.toLeft.toRight := by
          ext x
          simp [Equiv.sumAssoc]
        have h3 : (τ.image (Equiv.sumAssoc E E E)).toRight.toRight = τ.toRight := by
          ext x
          simp [Equiv.sumAssoc]
        exact mem_join_join_right_iff.mpr
          ⟨hne.image _, h1 ▸ hK, h2 ▸ hL, h3 ▸ hZ⟩ }
  invFun :=
    { toFun := (Equiv.sumAssoc E E E).symm
      map_face' := fun σ hσ ↦ by
        obtain ⟨hne, hK, hL, hZ⟩ := mem_join_join_right_iff.mp hσ
        have h1 : (σ.image (Equiv.sumAssoc E E E).symm).toLeft.toLeft = σ.toLeft := by
          ext x
          simp [Equiv.sumAssoc]
        have h2 : (σ.image (Equiv.sumAssoc E E E).symm).toLeft.toRight = σ.toRight.toLeft := by
          ext x
          simp [Equiv.sumAssoc]
        have h3 : (σ.image (Equiv.sumAssoc E E E).symm).toRight = σ.toRight.toRight := by
          ext x
          simp [Equiv.sumAssoc]
        exact mem_join_join_left_iff.mpr
          ⟨hne.image _, h1 ▸ hK, h2 ▸ hL, h3 ▸ hZ⟩ }
  left_inv _ := Equiv.symm_apply_apply (Equiv.sumAssoc E E E) _
  right_inv _ := Equiv.apply_symm_apply (Equiv.sumAssoc E E E) _

/-- Commutativity of the simplicial join up to simplicial isomorphism. -/
def simplicialJoinComm {E : Type*} [DecidableEq E] (K L : PreAbstractSimplicialComplex E) :
    SimplicialIso (simplicialJoin 𝕜 K L) (simplicialJoin 𝕜 L K) :=
  (simplicialJoinIsoTauCetiJoin 𝕜 K L).trans
    ((swapJoin K L).trans (simplicialJoinIsoTauCetiJoin 𝕜 L K).symm)

/-- Simplicial joins preserve simplicial isomorphism type in both factors. -/
def simplicialJoinSimplicialIso {E F : Type*} [DecidableEq E] [DecidableEq F]
    {K Z : PreAbstractSimplicialComplex E} {L W : PreAbstractSimplicialComplex F}
    (e₁ : SimplicialIso K L) (e₂ : SimplicialIso Z W) :
    SimplicialIso (simplicialJoin 𝕜 K Z) (simplicialJoin 𝕜 L W) :=
  (simplicialJoinIsoTauCetiJoin 𝕜 K Z).trans
    ((tauCetiJoin_simplicialIso e₁ e₂).trans (simplicialJoinIsoTauCetiJoin 𝕜 L W).symm)

/-- The empty complex is a right identity for the simplicial join up to isomorphism. -/
def simplicialJoinBotRight {E : Type*} [DecidableEq E]
    (K : PreAbstractSimplicialComplex E) :
    SimplicialIso (simplicialJoin 𝕜 K ⊥) K where
  toFun :=
    { toFun := Prod.fst
      map_face' := fun f hf ↦ by
        obtain ⟨s, hs, t, ht, rfl, hne⟩ := (mem_simplicialJoin_iff 𝕜).mp hf
        have hte : t = ∅ := ht.resolve_left (fun h ↦ h)
        subst hte
        have hsne : s ≠ ∅ := fun hse ↦ hne (by simp [hse])
        have hsK : s ∈ K := hs.resolve_right hsne
        change (faceDisjointUnion 𝕜 s ∅).image Prod.fst ∈ K
        rw [image_fst_faceDisjointUnion, Finset.union_empty]
        exact hsK }
  invFun :=
    { toFun := fun x ↦ (x, 0)
      map_face' := fun s hs ↦ by
        have himg : s.image (fun x ↦ (x, (0 : 𝕜))) = faceDisjointUnion 𝕜 s ∅ := by
          ext ⟨x, c⟩
          simp only [Finset.mem_image, mem_faceDisjointUnion_iff, Finset.notMem_empty,
            false_and, or_false, Prod.mk.injEq]
          exact ⟨fun ⟨a, ha, hae, hce⟩ ↦ ⟨hae ▸ ha, hce.symm⟩,
            fun ⟨hx, hc⟩ ↦ ⟨x, hx, rfl, hc.symm⟩⟩
        rw [himg, faceDisjointUnion_mem_simplicialJoin_iff]
        exact ⟨Or.inl hs, Or.inr rfl, Or.inl (K.isRelLowerSet_faces hs).1⟩ }
  left_inv := fun {p} hp ↦ by
    rcases (mem_vertices_simplicialJoin_iff 𝕜).mp hp with ⟨_, hc⟩ | ⟨hbot, _⟩
    · exact Prod.ext rfl hc.symm
    · simp at hbot
  right_inv _ := rfl

/-- The empty complex is a left identity for the simplicial join up to isomorphism. -/
def simplicialJoinBotLeft {E : Type*} [DecidableEq E]
    (K : PreAbstractSimplicialComplex E) :
    SimplicialIso (simplicialJoin 𝕜 ⊥ K) K :=
  (simplicialJoinComm 𝕜 ⊥ K).trans (simplicialJoinBotRight 𝕜 K)

/-- Associativity of the simplicial join up to vertex-coerced simplicial isomorphism, without
requiring `Nonempty E`. -/
noncomputable def simplicialJoinAssoc {E : Type*} [DecidableEq E]
    {K L Z : PreAbstractSimplicialComplex E}
    (φ : SimplicialCoe (simplicialJoin 𝕜 K L) E)
    (ψ : SimplicialCoe (simplicialJoin 𝕜 L Z) E) :
    SimplicialIso (simplicialJoin 𝕜 φ.image Z) (simplicialJoin 𝕜 K ψ.image) := by
  classical
  by_cases hE : Nonempty E
  · exact (simplicialJoinIsoTauCetiJoin 𝕜 φ.image Z).trans
      ((tauCetiJoin_simplicialIso φ.toSimplicialIsoImage.symm (SimplicialIso.refl Z)).trans
      ((tauCetiJoin_simplicialIso (simplicialJoinIsoTauCetiJoin 𝕜 K L)
        (SimplicialIso.refl Z)).trans
      ((tauCetiJoinAssoc K L Z).trans
      ((tauCetiJoin_simplicialIso (SimplicialIso.refl K)
        (simplicialJoinIsoTauCetiJoin 𝕜 L Z).symm).trans
      ((tauCetiJoin_simplicialIso (SimplicialIso.refl K) ψ.toSimplicialIsoImage).trans
        (simplicialJoinIsoTauCetiJoin 𝕜 K ψ.image).symm)))))
  · refine
      { toFun :=
          { toFun := id
            map_face' := fun f hf ↦ by
              obtain ⟨p, _⟩ := (simplicialJoin 𝕜 φ.image Z).isRelLowerSet_faces hf |>.1
              exact (hE ⟨p.1⟩).elim }
        invFun :=
          { toFun := id
            map_face' := fun g hg ↦ by
              obtain ⟨p, _⟩ := (simplicialJoin 𝕜 K ψ.image).isRelLowerSet_faces hg |>.1
              exact (hE ⟨p.1⟩).elim }
        left_inv := fun {p} _ ↦ (hE ⟨p.1⟩).elim
        right_inv := fun {p} _ ↦ (hE ⟨p.1⟩).elim }

/-- Left distributivity of simplicial joins over complex union (`⊔`). -/
theorem simplicialJoin_simplicialUnion_left {E : Type*} [DecidableEq E]
    (K L Z : PreAbstractSimplicialComplex E) :
    simplicialJoin 𝕜 (K ⊔ L) Z = simplicialJoin 𝕜 K Z ⊔ simplicialJoin 𝕜 L Z := by
  ext f
  change f ∈ simplicialJoin 𝕜 (K ⊔ L) Z ↔
    f ∈ simplicialJoin 𝕜 K Z ∨ f ∈ simplicialJoin 𝕜 L Z
  rw [mem_simplicialJoin_iff, mem_simplicialJoin_iff, mem_simplicialJoin_iff]
  change (∃ s, ((s ∈ K ∨ s ∈ L) ∨ s = ∅) ∧ ∃ t, (t ∈ Z ∨ t = ∅) ∧
      f = faceDisjointUnion 𝕜 s t ∧ f ≠ ∅) ↔ _
  constructor
  · rintro ⟨s, (hsK | hsL) | rfl, t, ht, rfl, hne⟩
    · exact Or.inl ⟨s, Or.inl hsK, t, ht, rfl, hne⟩
    · exact Or.inr ⟨s, Or.inl hsL, t, ht, rfl, hne⟩
    · exact Or.inl ⟨∅, Or.inr rfl, t, ht, rfl, hne⟩
  · rintro (⟨s, hs, t, ht, rfl, hne⟩ | ⟨s, hs, t, ht, rfl, hne⟩)
    · exact ⟨s, hs.imp_left Or.inl, t, ht, rfl, hne⟩
    · exact ⟨s, hs.imp_left Or.inr, t, ht, rfl, hne⟩

/-- Right distributivity of simplicial joins over complex union (`⊔`). -/
theorem simplicialJoin_simplicialUnion_right {E : Type*} [DecidableEq E]
    (K L Z : PreAbstractSimplicialComplex E) :
    simplicialJoin 𝕜 K (L ⊔ Z) = simplicialJoin 𝕜 K L ⊔ simplicialJoin 𝕜 K Z := by
  ext f
  change f ∈ simplicialJoin 𝕜 K (L ⊔ Z) ↔
    f ∈ simplicialJoin 𝕜 K L ∨ f ∈ simplicialJoin 𝕜 K Z
  rw [mem_simplicialJoin_iff, mem_simplicialJoin_iff, mem_simplicialJoin_iff]
  change (∃ s, (s ∈ K ∨ s = ∅) ∧ ∃ t, ((t ∈ L ∨ t ∈ Z) ∨ t = ∅) ∧
      f = faceDisjointUnion 𝕜 s t ∧ f ≠ ∅) ↔ _
  constructor
  · rintro ⟨s, hs, t, (htL | htZ) | rfl, rfl, hne⟩
    · exact Or.inl ⟨s, hs, t, Or.inl htL, rfl, hne⟩
    · exact Or.inr ⟨s, hs, t, Or.inl htZ, rfl, hne⟩
    · exact Or.inl ⟨s, hs, ∅, Or.inr rfl, rfl, hne⟩
  · rintro (⟨s, hs, t, ht, rfl, hne⟩ | ⟨s, hs, t, ht, rfl, hne⟩)
    · exact ⟨s, hs, t, ht.imp_left Or.inl, rfl, hne⟩
    · exact ⟨s, hs, t, ht.imp_left Or.inr, rfl, hne⟩

/-- Left distributivity of simplicial joins over complex intersection (`⊓`). -/
theorem simplicialJoin_simplicialInter_left {E : Type*} [DecidableEq E]
    (K L Z : PreAbstractSimplicialComplex E) :
    simplicialJoin 𝕜 (K ⊓ L) Z = simplicialJoin 𝕜 K Z ⊓ simplicialJoin 𝕜 L Z := by
  ext f
  change f ∈ simplicialJoin 𝕜 (K ⊓ L) Z ↔
    f ∈ simplicialJoin 𝕜 K Z ∧ f ∈ simplicialJoin 𝕜 L Z
  rw [mem_simplicialJoin_iff, mem_simplicialJoin_iff, mem_simplicialJoin_iff]
  change (∃ s, ((s ∈ K ∧ s ∈ L) ∨ s = ∅) ∧ ∃ t, (t ∈ Z ∨ t = ∅) ∧
      f = faceDisjointUnion 𝕜 s t ∧ f ≠ ∅) ↔ _
  constructor
  · rintro ⟨s, hs, t, ht, rfl, hne⟩
    exact ⟨⟨s, hs.imp_left fun h ↦ h.1, t, ht, rfl, hne⟩,
      ⟨s, hs.imp_left fun h ↦ h.2, t, ht, rfl, hne⟩⟩
  · rintro ⟨⟨s₁, hs₁, t₁, ht₁, rfl, hne⟩, ⟨s₂, hs₂, t₂, ht₂, heq, _⟩⟩
    obtain ⟨rfl, rfl⟩ := (faceDisjointUnion_eq_faceDisjointUnion_iff 𝕜).mp heq
    refine ⟨s₁, ?_, t₁, ht₁, rfl, hne⟩
    rcases hs₁ with h₁ | hs₁ <;> rcases hs₂ with h₂ | hs₂
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr hs₂
    · exact Or.inr hs₁
    · exact Or.inr hs₁

/-- Right distributivity of simplicial joins over complex intersection (`⊓`). -/
theorem simplicialJoin_simplicialInter_right {E : Type*} [DecidableEq E]
    (K L Z : PreAbstractSimplicialComplex E) :
    simplicialJoin 𝕜 K (L ⊓ Z) = simplicialJoin 𝕜 K L ⊓ simplicialJoin 𝕜 K Z := by
  ext f
  change f ∈ simplicialJoin 𝕜 K (L ⊓ Z) ↔
    f ∈ simplicialJoin 𝕜 K L ∧ f ∈ simplicialJoin 𝕜 K Z
  rw [mem_simplicialJoin_iff, mem_simplicialJoin_iff, mem_simplicialJoin_iff]
  change (∃ s, (s ∈ K ∨ s = ∅) ∧ ∃ t, ((t ∈ L ∧ t ∈ Z) ∨ t = ∅) ∧
      f = faceDisjointUnion 𝕜 s t ∧ f ≠ ∅) ↔ _
  constructor
  · rintro ⟨s, hs, t, ht, rfl, hne⟩
    exact ⟨⟨s, hs, t, ht.imp_left fun h ↦ h.1, rfl, hne⟩,
      ⟨s, hs, t, ht.imp_left fun h ↦ h.2, rfl, hne⟩⟩
  · rintro ⟨⟨s₁, hs₁, t₁, ht₁, rfl, hne⟩, ⟨s₂, hs₂, t₂, ht₂, heq, _⟩⟩
    obtain ⟨rfl, rfl⟩ := (faceDisjointUnion_eq_faceDisjointUnion_iff 𝕜).mp heq
    refine ⟨s₁, hs₁, t₁, ?_, rfl, hne⟩
    rcases ht₁ with h₁ | ht₁ <;> rcases ht₂ with h₂ | ht₂
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ht₂
    · exact Or.inr ht₁
    · exact Or.inr ht₁

/-- Monotonicity of simplicial joins with respect to the subcomplex order. -/
theorem simplicialJoin_subcomplex {E : Type*} [DecidableEq E]
    {K L Z W : PreAbstractSimplicialComplex E} (hKL : K ≤ L) (hZW : Z ≤ W) :
    simplicialJoin 𝕜 K Z ≤ simplicialJoin 𝕜 L W := by
  intro f hf
  obtain ⟨s, hs, t, ht, rfl, hne⟩ := (mem_simplicialJoin_iff 𝕜).mp hf
  exact (mem_simplicialJoin_iff 𝕜).mpr ⟨s, hs.imp_left (fun h ↦ hKL h), t,
    ht.imp_left (fun h ↦ hZW h), rfl, hne⟩

/-- The simplicial join of two finite complexes has finitely many faces. -/
theorem finite_faces_simplicialJoin {E : Type*} [DecidableEq E]
    {K L : PreAbstractSimplicialComplex E} (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (simplicialJoin 𝕜 K L).faces.Finite := by
  have hprod : ((K.faces.insert ∅) ×ˢ (L.faces.insert ∅)).Finite :=
    (hK.insert ∅).prod (hL.insert ∅)
  refine (hprod.image (fun p : Finset E × Finset E ↦ faceDisjointUnion 𝕜 p.1 p.2)).subset ?_
  intro f hf
  obtain ⟨s, hs, t, ht, rfl, _⟩ := (mem_simplicialJoin_iff 𝕜).mp hf
  exact ⟨(s, t), ⟨hs.symm, ht.symm⟩, rfl⟩

/-- Dimension additivity for finite simplicial joins: `dim (K ⋆ L) = dim K + dim L + 1`. -/
theorem dim_of_join {E : Type*} [DecidableEq E]
    {K L : PreAbstractSimplicialComplex E} (hK : K.faces.Finite) (hL : L.faces.Finite) :
    dim (simplicialJoin 𝕜 K L) = dim K + dim L + 1 := by
  have hKL : (simplicialJoin 𝕜 K L).faces.Finite := finite_faces_simplicialJoin 𝕜 hK hL
  refine (dim_eq_iff hKL).mpr ⟨⟨?_, ?_⟩, ?_⟩
  · have := neg_one_le_dim K
    have := neg_one_le_dim L
    linarith
  · intro f hf
    obtain ⟨s, hs, t, ht, rfl, _⟩ := (mem_simplicialJoin_iff 𝕜).mp hf
    have hdim_s : faceDim s ≤ dim K :=
      hs.elim (faceDim_le_dim hK) (fun h ↦ h ▸ faceDim_empty ▸ neg_one_le_dim K)
    have hdim_t : faceDim t ≤ dim L :=
      ht.elim (faceDim_le_dim hL) (fun h ↦ h ▸ faceDim_empty ▸ neg_one_le_dim L)
    simp only [faceDim_apply, card_faceDisjointUnion, Nat.cast_add] at hdim_s hdim_t ⊢
    linarith
  · obtain ⟨-, hKw⟩ := (dim_eq_iff hK).mp rfl
    obtain ⟨-, hLw⟩ := (dim_eq_iff hL).mp rfl
    rcases hKw with hKd | ⟨s, hs, hKs⟩ <;> rcases hLw with hLd | ⟨t, ht, hLt⟩
    · exact Or.inl (by linarith)
    · refine Or.inr ⟨faceDisjointUnion 𝕜 ∅ t,
        (faceDisjointUnion_mem_simplicialJoin_iff 𝕜).mpr
          ⟨Or.inr rfl, Or.inl ht, Or.inr (L.isRelLowerSet_faces ht).1⟩, ?_⟩
      simp only [faceDim_apply, card_faceDisjointUnion, Finset.card_empty, zero_add] at hLt ⊢
      linarith
    · refine Or.inr ⟨faceDisjointUnion 𝕜 s ∅,
        (faceDisjointUnion_mem_simplicialJoin_iff 𝕜).mpr
          ⟨Or.inl hs, Or.inr rfl, Or.inl (K.isRelLowerSet_faces hs).1⟩, ?_⟩
      simp only [faceDim_apply, card_faceDisjointUnion, Finset.card_empty, add_zero] at hKs ⊢
      linarith
    · refine Or.inr ⟨faceDisjointUnion 𝕜 s t,
        (faceDisjointUnion_mem_simplicialJoin_iff 𝕜).mpr
          ⟨Or.inl hs, Or.inl ht, Or.inl (K.isRelLowerSet_faces hs).1⟩, ?_⟩
      simp only [faceDim_apply, card_faceDisjointUnion, Nat.cast_add] at hKs hLt ⊢
      linarith

end JoinProperties

section Cones

variable (𝕜 : Type*) [DecidableEq 𝕜] [Semiring 𝕜] [Nontrivial 𝕜]

/-- The cone over an abstract simplicial complex `K` with apex `x`, defined as the join
`(simplex {x}) ⋆ K` in `E × 𝕜` (the tagged join separates `{x}` from `K` without requiring
`x ∉ K.vertices`, generalizing the source's `x_nin_K` parameter). -/
def cone {E : Type*} [DecidableEq E] (K : PreAbstractSimplicialComplex E) (x : E) :
    PreAbstractSimplicialComplex (E × 𝕜) :=
  simplicialJoin 𝕜 (simplex {x}) K

lemma cone_def {E : Type*} [DecidableEq E] (K : PreAbstractSimplicialComplex E) (x : E) :
    cone 𝕜 K x = simplicialJoin 𝕜 (simplex {x}) K := by
  rfl

private def simplex_singleton_simplicialIso {E F : Type*} [DecidableEq E] [DecidableEq F]
    (x : E) (y : F) :
    SimplicialIso (simplex {x}) (simplex {y}) where
  toFun :=
    { toFun := fun _ ↦ y
      map_face' := fun s hs ↦ by
        obtain ⟨hne, hsub⟩ := mem_simplex.mp hs
        rw [hne.subset_singleton_iff.mp hsub, Finset.image_singleton]
        exact self_mem_simplex.mpr (Finset.singleton_nonempty y) }
  invFun :=
    { toFun := fun _ ↦ x
      map_face' := fun t ht ↦ by
        obtain ⟨hne, hsub⟩ := mem_simplex.mp ht
        rw [hne.subset_singleton_iff.mp hsub, Finset.image_singleton]
        exact self_mem_simplex.mpr (Finset.singleton_nonempty x) }
  left_inv := fun {a} ha ↦ by
    rw [vertices_simplex] at ha
    exact (Finset.mem_singleton.mp ha).symm
  right_inv := fun {b} hb ↦ by
    rw [vertices_simplex] at hb
    exact (Finset.mem_singleton.mp hb).symm

/-- Cones preserve simplicial isomorphism type (generalizing the source's fresh-apex
assumptions). -/
def coneSimplicialIso {E F : Type*} [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    (e : SimplicialIso K L) (x : E) (y : F) :
    SimplicialIso (cone 𝕜 K x) (cone 𝕜 L y) :=
  simplicialJoinSimplicialIso 𝕜 (simplex_singleton_simplicialIso x y) e

/-- Taking the cone increases the dimension of a finite simplicial complex by `1` (generalizing the
source's fresh-apex assumption). -/
theorem cone_dim {E : Type*} [DecidableEq E]
    {K : PreAbstractSimplicialComplex E} (hK : K.faces.Finite) (x : E) :
    dim (cone 𝕜 K x) = dim K + 1 := by
  rw [cone_def, dim_of_join 𝕜 (finite_faces_simplex {x}) hK, dim_simplex_singleton, zero_add]

end Cones

section JoinProjAndLocalOps

variable (𝕜 : Type*) {E : Type*} [DecidableEq 𝕜] [DecidableEq E] [Semiring 𝕜] [Nontrivial 𝕜]

/-- Projection of the simplicial join `K ⋆ L` onto `E` via the first coordinate `Prod.fst`. -/
def simplicialJoinProj (K L : PreAbstractSimplicialComplex E) :
    PreAbstractSimplicialComplex E :=
  (simplicialJoin 𝕜 K L).map Prod.fst

lemma simplicialJoinProj_def (K L : PreAbstractSimplicialComplex E) :
    simplicialJoinProj 𝕜 K L = (simplicialJoin 𝕜 K L).map Prod.fst := by
  rfl

/-- When `K` and `L` have disjoint vertex sets, `Prod.fst` is a `SimplicialCoe` on
`simplicialJoin 𝕜 K L`. -/
def simplicialCoeSimplicialJoinProj {K L : PreAbstractSimplicialComplex E}
    (hdisj : Disjoint (K.vertices) (L.vertices)) :
    SimplicialCoe (simplicialJoin 𝕜 K L) E where
  coe := Prod.fst
  injOn := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rcases (mem_vertices_simplicialJoin_iff 𝕜).mp hp₁ with ⟨h1K, h1c⟩ | ⟨h1L, h1c⟩ <;>
      rcases (mem_vertices_simplicialJoin_iff 𝕜).mp hp₂ with ⟨h2K, h2c⟩ | ⟨h2L, h2c⟩
    · exact Prod.ext heq (h1c.trans h2c.symm)
    · exact (Set.disjoint_left.mp hdisj h1K (heq ▸ h2L)).elim
    · exact (Set.disjoint_left.mp hdisj h2K (heq.symm ▸ h1L)).elim
    · exact Prod.ext heq (h1c.trans h2c.symm)

@[simp]
theorem coe_simplicialCoe_simplicialJoinProj {K L : PreAbstractSimplicialComplex E}
    (hdisj : Disjoint (K.vertices) (L.vertices)) :
    (simplicialCoeSimplicialJoinProj 𝕜 hdisj).coe = Prod.fst := by
  rfl

@[simp]
theorem image_simplicialCoe_simplicialJoinProj {K L : PreAbstractSimplicialComplex E}
    (hdisj : Disjoint (K.vertices) (L.vertices)) :
    (simplicialCoeSimplicialJoinProj 𝕜 hdisj).image = simplicialJoinProj 𝕜 K L := by
  rw [SimplicialCoe.image_def, coe_simplicialCoe_simplicialJoinProj, simplicialJoinProj_def]

@[simp, grind =]
theorem simplicialJoinProj_mem {K L : PreAbstractSimplicialComplex E} {s : Finset E} :
    s ∈ simplicialJoinProj 𝕜 K L ↔
      ∃ t, (t ∈ K ∨ t = ∅) ∧ ∃ u, (u ∈ L ∨ u = ∅) ∧ s = t ∪ u ∧ t ∪ u ≠ ∅ := by
  rw [simplicialJoinProj_def, mem_map_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨t, ht, u, hu, rfl, hne⟩ := (mem_simplicialJoin_iff 𝕜).mp hf
    refine ⟨t, ht, u, hu, image_fst_faceDisjointUnion 𝕜 t u, ?_⟩
    intro hun
    apply hne
    rw [faceDisjointUnion_eq_empty_iff]
    exact Finset.union_eq_empty.mp hun
  · rintro ⟨t, ht, u, hu, rfl, hne⟩
    refine ⟨faceDisjointUnion 𝕜 t u, (mem_simplicialJoin_iff 𝕜).mpr ⟨t, ht, u, hu, rfl, ?_⟩,
      image_fst_faceDisjointUnion 𝕜 t u⟩
    intro heq
    apply hne
    obtain ⟨rfl, rfl⟩ := (faceDisjointUnion_eq_empty_iff 𝕜).mp heq
    exact Finset.empty_union ∅

@[simp]
theorem vertices_simplicialJoinProj (K L : PreAbstractSimplicialComplex E) :
    (simplicialJoinProj 𝕜 K L).vertices = K.vertices ∪ L.vertices := by
  rw [simplicialJoinProj_def, vertices_map, vertices_simplicialJoin,
    Set.image_union, Set.image_image, Set.image_image]
  ext x
  simp

/-- A vertex belongs to `simplicialJoinProj 𝕜 K L` iff it belongs to `K.vertices` or
`L.vertices`. -/
theorem simplicialJoinProj_mem_vertices {K L : PreAbstractSimplicialComplex E} {x : E} :
    x ∈ (simplicialJoinProj 𝕜 K L).vertices ↔ x ∈ K.vertices ∨ x ∈ L.vertices := by
  rw [vertices_simplicialJoinProj]
  rfl

private theorem link_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (σ : Finset α) {f : α → β} (hf : Function.Injective f) :
    link (K.map f) (σ.image f) = (link K σ).map f := by
  ext τ
  change τ ∈ link (K.map f) (σ.image f) ↔ τ ∈ (link K σ).map f
  rw [mem_link, mem_map_iff, mem_map_iff]
  constructor
  · rintro ⟨⟨ρ, hρK, rfl⟩, hdis, hρσ⟩
    rw [← Finset.image_union] at hρσ
    obtain ⟨ω, hωK, hωeq⟩ := hρσ
    have hω : ω = ρ ∪ σ := Finset.image_injective hf hωeq
    refine ⟨ρ, mem_link.mpr ⟨hρK, (Finset.disjoint_image hf).mp hdis, hω ▸ hωK⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρK, hdis, hρσ⟩ := mem_link.mp hρ
    refine ⟨⟨ρ, hρK, rfl⟩, (Finset.disjoint_image hf).mpr hdis, ?_⟩
    rw [← Finset.image_union]
    exact mem_map_iff.mpr ⟨ρ ∪ σ, hρσ, rfl⟩

/-- Links distribute over simplicial joins:
`link (simplicialJoin 𝕜 K L) (faceDisjointUnion 𝕜 s t) = simplicialJoin 𝕜 (link K s) (link L t)`. -/
theorem simplicialJoin_link {K L : PreAbstractSimplicialComplex E} {s t : Finset E}
    (hs : s = ∅ ∨ s ∈ K) (ht : t = ∅ ∨ t ∈ L) :
    link (simplicialJoin 𝕜 K L) (faceDisjointUnion 𝕜 s t) =
      simplicialJoin 𝕜 (link K s) (link L t) := by
  rw [simplicialJoin_eq_map_join, simplicialJoin_eq_map_join]
  change link ((PreAbstractSimplicialComplex.join K L).map (ofSum 𝕜)) (faceDisjointUnion 𝕜 s t) =
    ((link K s).join (link L t)).map (ofSum 𝕜)
  rw [← image_ofSum_disjSum, link_map_of_injective _ _ (ofSum_injective 𝕜),
    PreAbstractSimplicialComplex.link_join hs ht]

/-- Star complements (deletions) on the left factor distribute over simplicial joins for nonempty
faces `s`. -/
theorem simplicialJoin_starComplement_left (K L : PreAbstractSimplicialComplex E) {s : Finset E}
    (hs : s.Nonempty) :
    simplicialJoin 𝕜 (deletion K s) L =
      deletion (simplicialJoin 𝕜 K L) (faceDisjointUnion 𝕜 s ∅) := by
  ext f
  change f ∈ simplicialJoin 𝕜 (deletion K s) L ↔
    f ∈ deletion (simplicialJoin 𝕜 K L) (faceDisjointUnion 𝕜 s ∅)
  rw [mem_deletion, mem_simplicialJoin_iff, mem_simplicialJoin_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, hne⟩
    have hna : ¬ s ⊆ a := by
      rcases ha with ha | rfl
      · exact (mem_deletion.mp ha).2
      · exact fun hsub ↦ hs.ne_empty (Finset.subset_empty.mp hsub)
    refine ⟨⟨a, ha.imp_left (fun h ↦ deletion_le h), b, hb, rfl, hne⟩, fun hsub ↦ hna ?_⟩
    exact ((faceDisjointUnion_subset_faceDisjointUnion_iff 𝕜).mp hsub).1
  · rintro ⟨⟨a, ha, b, hb, rfl, hne⟩, hnsub⟩
    refine ⟨a, ?_, b, hb, rfl, hne⟩
    rcases ha with ha | rfl
    · refine Or.inl (mem_deletion.mpr ⟨ha, fun hsa ↦ hnsub ?_⟩)
      exact (faceDisjointUnion_subset_faceDisjointUnion_iff 𝕜).mpr
        ⟨hsa, Finset.empty_subset b⟩
    · exact Or.inr rfl

end JoinProjAndLocalOps

end Papers.arxiv_2607_10216

end
