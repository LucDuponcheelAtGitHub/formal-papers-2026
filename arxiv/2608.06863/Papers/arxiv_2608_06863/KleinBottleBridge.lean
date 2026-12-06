module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On two conjectures on
   triangulations of 2-manifolds", arXiv:2608.06863, https://arxiv.org/abs/2608.06863. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06863.KleinBottleTriangulation
public import Papers.arxiv_2608_06863.TopologicalBridge

import Mathlib.Algebra.Homology.ShortComplex.Exact
import Papers.arxiv_2608_06863.KleinBottleRealization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

/-!
# Topological-to-Combinatorial Klein Bottle Triangulation Bridge

Shows that every finite simplicial complex `K` whose geometric realization is homeomorphic to the
Klein bottle quotient `[0, 1]^2 / ~` (`IsKleinBottleTriangulation K`) is a closed,
combinatorially non-orientable surface triangulation with $\chi(K) = 0$
(`IsCombinatorialKleinBottleTriangulation K`).

This proceeds via homology invariance: `kleinBottle8` has $H_2(|\text{kleinBottle8}|; \mathbb{Z}) =
0$ (since every integral $2$-cycle vanishes along its Möbius strip and spanning dual tree), whereas
any closed combinatorially orientable surface triangulation has an integral fundamental $2$-cycle
representing a nonzero class in $H_2(|K|; \mathbb{Z})$.

## Main declarations

- `Papers.arxiv_2608_06863.ker_orderedBoundary_kleinBottle8_eq_zero`: every integral ordered
  $2$-cycle on `kleinBottle8` is $0$.
- `Papers.arxiv_2608_06863.isZero_singularHomology_two_kleinBottle8`:
  $H_2(|\text{kleinBottle8}|; \mathbb{Z}) = 0$.
- `Papers.arxiv_2608_06863.IsKleinBottleTriangulation.toCombinatorial`: every topological
  Klein bottle triangulation satisfies `IsCombinatorialKleinBottleTriangulation`.
- `Papers.arxiv_2608_06863.isTriangulationOf_tauCetiKleinBottle_iff`: equivalence between
  `IsTriangulationOf TauCeti.KleinBottle K` and `IsKleinBottleTriangulation K`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06863

open AbstractSimplicialComplex PreAbstractSimplicialComplex CategoryTheory TauCeti

/-! ### 1. Vanishing of $H_2(\text{kleinBottle8}; \mathbb{Z})$ -/

section KleinBottleHomology

private lemma card_of_mem_kleinBottle8Faces {τ : Finset (Fin 8)}
    (hτ : τ ∈ kleinBottle8Faces) : τ.card = 3 := by
  simp only [kleinBottle8Faces_def, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp

private lemma mem_kleinBottle8_of_faces {σ : Finset (Fin 8)} (hσ : σ ∈ kleinBottle8Faces) :
    σ ∈ kleinBottle8 := by
  change σ ∈ kleinBottle8.faces
  rw [kleinBottle8_def]
  have hne : σ.Nonempty := Finset.card_pos.mp (by rw [card_of_mem_kleinBottle8Faces hσ]; omega)
  exact ⟨hne, σ, hσ, Finset.Subset.rfl⟩

private lemma mem_kleinBottle8Faces_of_cell (c : RealizationCell kleinBottle8 2) :
    c.1.1 ∈ kleinBottle8Faces := by
  have hmem : c.1.1 ∈ kleinBottle8.faces := c.1.2
  rw [kleinBottle8_def] at hmem
  obtain ⟨_, t, ht, hsub⟩ := hmem
  have hcard_t : t.card = 3 := card_of_mem_kleinBottle8Faces ht
  have heq : c.1.1 = t := Finset.eq_of_subset_of_card_le hsub (by rw [c.2, hcard_t])
  exact heq ▸ ht

private def mkCell (x y z : Fin 8) (hmem : ({x, y, z} : Finset (Fin 8)) ∈ kleinBottle8Faces)
    (hxy : x < y) (hyz : y < z) : RealizationCell kleinBottle8 2 :=
  ⟨⟨{x, y, z}, mem_kleinBottle8_of_faces hmem⟩, by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, (hxy.trans hyz).ne]),
      Finset.card_insert_of_notMem (by simp [hyz.ne]), Finset.card_singleton]⟩

private def mkEdge (u v : Fin 8) (huv : u < v)
    (hmem : ({u, v} : Finset (Fin 8)) ∈ kleinBottle8) :
    RealizationCell kleinBottle8 1 :=
  ⟨⟨{u, v}, hmem⟩, Finset.card_pair huv.ne⟩

private lemma vertexEmbedding_triple (c : RealizationCell kleinBottle8 2) {x y z : Fin 8}
    (hxy : x < y) (hyz : y < z) (hc : c.1.1 = {x, y, z}) :
    c.vertexEmbedding 0 = x ∧ c.vertexEmbedding 1 = y ∧ c.vertexEmbedding 2 = z := by
  have h01 : (c.vertexEmbedding 0).1 < (c.vertexEmbedding 1).1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have h12 : (c.vertexEmbedding 1).1 < (c.vertexEmbedding 2).1 :=
    c.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have hm0 : c.vertexEmbedding 0 ∈ ({x, y, z} : Finset (Fin 8)) :=
    hc ▸ c.vertexEmbedding_mem 0
  have hm1 : c.vertexEmbedding 1 ∈ ({x, y, z} : Finset (Fin 8)) :=
    hc ▸ c.vertexEmbedding_mem 1
  have hm2 : c.vertexEmbedding 2 ∈ ({x, y, z} : Finset (Fin 8)) :=
    hc ▸ c.vertexEmbedding_mem 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hxy' : x.1 < y.1 := hxy
  have hyz' : y.1 < z.1 := hyz
  rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;>
    rcases hm2 with h2 | h2 | h2 <;> simp_all <;> omega

private lemma face_val_of_triple (c : RealizationCell kleinBottle8 2) {x y z : Fin 8}
    (hxy : x < y) (hyz : y < z) (hc : c.1.1 = {x, y, z}) :
    (c.face 0).1.1 = {y, z} ∧ (c.face 1).1.1 = {x, z} ∧ (c.face 2).1.1 = {x, y} := by
  obtain ⟨h0, h1, h2⟩ := vertexEmbedding_triple c hxy hyz hc
  have hxz : x ≠ z := (hxy.trans hyz).ne
  refine ⟨?_, ?_, ?_⟩
  · rw [RealizationCell.face_val, h0, hc]
    ext w
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hwx, rfl | rfl | rfl⟩
      · exact absurd rfl hwx
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hxy.ne.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hxz.symm, Or.inr (Or.inr rfl)⟩
  · rw [RealizationCell.face_val, h1, hc]
    ext w
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hwy, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hwy
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hxy.ne, Or.inl rfl⟩
      · exact ⟨hyz.ne.symm, Or.inr (Or.inr rfl)⟩
  · rw [RealizationCell.face_val, h2, hc]
    ext w
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hwz, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hwz
    · rintro (rfl | rfl)
      · exact ⟨hxz, Or.inl rfl⟩
      · exact ⟨hyz.ne, Or.inr (Or.inl rfl)⟩

private lemma boundary_edge_rel (z : OrderedSimplicialChain kleinBottle8 ℤ 2)
    (hz : OrderedSimplicialChain.boundary ℤ 1 z = 0)
    (e : RealizationCell kleinBottle8 1)
    (c₁ c₂ : RealizationCell kleinBottle8 2) (hne : c₁.1.1 ≠ c₂.1.1)
    (j₁ j₂ : Fin 3) (hf₁ : (c₁.face j₁).1.1 = e.1.1) (hf₂ : (c₂.face j₂).1.1 = e.1.1) :
    (-1 : ℤ) ^ (j₁ : ℕ) * z c₁ + (-1 : ℤ) ^ (j₂ : ℕ) * z c₂ = 0 := by
  classical
  let _ : Fintype (RealizationCell kleinBottle8 2) := Fintype.ofFinite _
  have heval : (z.sum fun c a ↦ a •
      OrderedSimplicialChain.boundaryCell (K := kleinBottle8) ℤ c) e = 0 := by
    have hsum : z.sum (fun c a ↦ a • OrderedSimplicialChain.boundaryCell (K := kleinBottle8) ℤ c) =
        OrderedSimplicialChain.boundary ℤ 1 z := by
      conv_rhs => rw [← Finsupp.sum_single z]
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun c _ ↦ ?_
      have hs : Finsupp.single c (z c) = z c • Finsupp.single c (1 : ℤ) := by simp
      rw [hs, map_smul, OrderedSimplicialChain.boundary_single_one]
    rw [hsum, hz, Finsupp.zero_apply]
  rw [Finsupp.sum_apply,
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)] at heval
  have hwp : kleinBottle8.toPreAbstractSimplicialComplex.IsWeakPseudomanifold 2 :=
    AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
      (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
        (isClosedSurfaceTriangulation_iff_isClosedWeakPseudomanifold.mp
          isClosedSurfaceTriangulation_kleinBottle8).2).1
  have hinc2 := (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hwp).2
    (PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨e.1.2, e.2⟩)
  have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg (fun x ↦ x.1.1) h)
  have he1 : c₁.face j₁ = e := RealizationCell.ext hf₁
  have he2 : c₂.face j₂ = e := RealizationCell.ext hf₂
  have hsub1 : e.1.1 ⊆ c₁.1.1 := by
    rw [← hf₁, RealizationCell.face_val]; exact Finset.erase_subset _ _
  have hsub2 : e.1.1 ⊆ c₂.1.1 := by
    rw [← hf₂, RealizationCell.face_val]; exact Finset.erase_subset _ _
  have hzero : ∀ c : RealizationCell kleinBottle8 2, c ≠ c₁ → c ≠ c₂ →
      (z c • OrderedSimplicialChain.boundaryCell ℤ c) e = 0 := by
    intro c hc1 hc2
    have hnot : ¬ e.1.1 ⊆ c.1.1 := fun hsub ↦ by
      have hc1' : c.1.1 ≠ c₁.1.1 := fun h ↦ hc1 (RealizationCell.ext h)
      have hc2' : c.1.1 ≠ c₂.1.1 := fun h ↦ hc2 (RealizationCell.ext h)
      have hcard3 : ({c.1.1, c₁.1.1, c₂.1.1} : Set (Finset (Fin 8))).encard = 3 := by
        rw [Set.encard_insert_of_notMem (by simp [hc1', hc2']),
          Set.encard_insert_of_notMem (by simp [hne]), Set.encard_singleton]
        norm_num
      have hsub3 : ({c.1.1, c₁.1.1, c₂.1.1} : Set (Finset (Fin 8))) ⊆
          kleinBottle8.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1 := by
        rintro σ (rfl | rfl | rfl)
        · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨c.1.2, hsub, c.2⟩
        · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨c₁.1.2, hsub1, c₁.2⟩
        · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨c₂.1.2, hsub2, c₂.2⟩
      have h3 : (3 : ℕ∞) ≤ 2 := hcard3 ▸ (Set.encard_le_encard hsub3).trans hinc2
      exact absurd h3 (by decide)
    rw [Finsupp.smul_apply, smul_eq_mul,
      OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ c e hnot, mul_zero]
  rw [Finset.sum_eq_add c₁ c₂ hc_ne (fun c _ hne12 ↦ hzero c hne12.1 hne12.2)
    (by simp) (by simp)] at heval
  simp only [Finsupp.smul_apply, smul_eq_mul] at heval
  have hb1 : OrderedSimplicialChain.boundaryCell ℤ c₁ e = (-1 : ℤ) ^ (j₁ : ℕ) :=
    he1 ▸ OrderedSimplicialChain.boundaryCell_apply_face ℤ c₁ j₁
  have hb2 : OrderedSimplicialChain.boundaryCell ℤ c₂ e = (-1 : ℤ) ^ (j₂ : ℕ) :=
    he2 ▸ OrderedSimplicialChain.boundaryCell_apply_face ℤ c₂ j₂
  rw [hb1, hb2] at heval
  linarith

private lemma edge_step (z : OrderedSimplicialChain kleinBottle8 ℤ 2)
    (hz : OrderedSimplicialChain.boundary ℤ 1 z = 0)
    (u v : Fin 8) (huv : u < v)
    (c₁ c₂ : RealizationCell kleinBottle8 2)
    (j₁ j₂ : Fin 3)
    (h1 : (c₁.face j₁).1.1 = ({u, v} : Finset (Fin 8)))
    (h2 : (c₂.face j₂).1.1 = ({u, v} : Finset (Fin 8)))
    (hne : c₁.1.1 ≠ c₂.1.1) :
    (-1 : ℤ) ^ (j₁ : ℕ) * z c₁ + (-1 : ℤ) ^ (j₂ : ℕ) * z c₂ = 0 := by
  have hedge : ({u, v} : Finset (Fin 8)) ∈ kleinBottle8 :=
    kleinBottle8.isRelLowerSet_faces.mem_of_le c₁.1.2
      (h1 ▸ RealizationCell.face_val c₁ j₁ ▸ Finset.erase_subset _ _)
      (Finset.insert_nonempty u {v})
  exact boundary_edge_rel z hz (mkEdge u v huv hedge) c₁ c₂ hne j₁ j₂ h1 h2

/-- Every integral ordered $2$-cycle on `kleinBottle8` vanishes identically. -/
theorem ker_orderedBoundary_kleinBottle8_eq_zero
    (z : OrderedSimplicialChain kleinBottle8 ℤ 2)
    (hz : OrderedSimplicialChain.boundary ℤ 1 z = 0) : z = 0 := by
  let c012 := mkCell 0 1 2 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c013 := mkCell 0 1 3 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c024 := mkCell 0 2 4 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c035 := mkCell 0 3 5 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c045 := mkCell 0 4 5 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c125 := mkCell 1 2 5 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c134 := mkCell 1 3 4 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c146 := mkCell 1 4 6 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c157 := mkCell 1 5 7 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c167 := mkCell 1 6 7 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c234 := mkCell 2 3 4 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c237 := mkCell 2 3 7 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c256 := mkCell 2 5 6 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c267 := mkCell 2 6 7 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c357 := mkCell 3 5 7 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  let c456 := mkCell 4 5 6 (by rw [kleinBottle8Faces_def]; simp) (by decide) (by decide)
  have f012 := face_val_of_triple c012 (by decide) (by decide) rfl
  have f013 := face_val_of_triple c013 (by decide) (by decide) rfl
  have f024 := face_val_of_triple c024 (by decide) (by decide) rfl
  have f035 := face_val_of_triple c035 (by decide) (by decide) rfl
  have f045 := face_val_of_triple c045 (by decide) (by decide) rfl
  have f125 := face_val_of_triple c125 (by decide) (by decide) rfl
  have f134 := face_val_of_triple c134 (by decide) (by decide) rfl
  have f146 := face_val_of_triple c146 (by decide) (by decide) rfl
  have f157 := face_val_of_triple c157 (by decide) (by decide) rfl
  have f167 := face_val_of_triple c167 (by decide) (by decide) rfl
  have f234 := face_val_of_triple c234 (by decide) (by decide) rfl
  have f237 := face_val_of_triple c237 (by decide) (by decide) rfl
  have f256 := face_val_of_triple c256 (by decide) (by decide) rfl
  have f267 := face_val_of_triple c267 (by decide) (by decide) rfl
  have f357 := face_val_of_triple c357 (by decide) (by decide) rfl
  have f456 := face_val_of_triple c456 (by decide) (by decide) rfl
  have h13 := edge_step z hz 1 3 (by decide) c134 c013 2 0 f134.2.2 f013.1
    (by decide : ({1, 3, 4} : Finset (Fin 8)) ≠ {0, 1, 3})
  have h01 := edge_step z hz 0 1 (by decide) c013 c012 2 2 f013.2.2 f012.2.2
    (by decide : ({0, 1, 3} : Finset (Fin 8)) ≠ {0, 1, 2})
  have h02 := edge_step z hz 0 2 (by decide) c012 c024 1 2 f012.2.1 f024.2.2
    (by decide : ({0, 1, 2} : Finset (Fin 8)) ≠ {0, 2, 4})
  have h24 := edge_step z hz 2 4 (by decide) c024 c234 0 1 f024.1 f234.2.1
    (by decide : ({0, 2, 4} : Finset (Fin 8)) ≠ {2, 3, 4})
  have h34 := edge_step z hz 3 4 (by decide) c234 c134 0 0 f234.1 f134.1
    (by decide : ({2, 3, 4} : Finset (Fin 8)) ≠ {1, 3, 4})
  norm_num at h13 h01 h02 h24 h34
  have z134 : z c134 = 0 := by omega
  have z013 : z c013 = 0 := by omega
  have z012 : z c012 = 0 := by omega
  have z024 : z c024 = 0 := by omega
  have z234 : z c234 = 0 := by omega
  have h03 := edge_step z hz 0 3 (by decide) c013 c035 1 2 f013.2.1 f035.2.2
    (by decide : ({0, 1, 3} : Finset (Fin 8)) ≠ {0, 3, 5})
  have h04 := edge_step z hz 0 4 (by decide) c024 c045 1 2 f024.2.1 f045.2.2
    (by decide : ({0, 2, 4} : Finset (Fin 8)) ≠ {0, 4, 5})
  have h12 := edge_step z hz 1 2 (by decide) c012 c125 0 2 f012.1 f125.2.2
    (by decide : ({0, 1, 2} : Finset (Fin 8)) ≠ {1, 2, 5})
  have h14 := edge_step z hz 1 4 (by decide) c134 c146 1 2 f134.2.1 f146.2.2
    (by decide : ({1, 3, 4} : Finset (Fin 8)) ≠ {1, 4, 6})
  have h23 := edge_step z hz 2 3 (by decide) c234 c237 2 2 f234.2.2 f237.2.2
    (by decide : ({2, 3, 4} : Finset (Fin 8)) ≠ {2, 3, 7})
  norm_num at h03 h04 h12 h14 h23
  have z035 : z c035 = 0 := by omega
  have z045 : z c045 = 0 := by omega
  have z125 : z c125 = 0 := by omega
  have z146 : z c146 = 0 := by omega
  have z237 : z c237 = 0 := by omega
  have h15 := edge_step z hz 1 5 (by decide) c125 c157 1 2 f125.2.1 f157.2.2
    (by decide : ({1, 2, 5} : Finset (Fin 8)) ≠ {1, 5, 7})
  have h16 := edge_step z hz 1 6 (by decide) c146 c167 1 2 f146.2.1 f167.2.2
    (by decide : ({1, 4, 6} : Finset (Fin 8)) ≠ {1, 6, 7})
  have h25 := edge_step z hz 2 5 (by decide) c125 c256 0 2 f125.1 f256.2.2
    (by decide : ({1, 2, 5} : Finset (Fin 8)) ≠ {2, 5, 6})
  have h35 := edge_step z hz 3 5 (by decide) c035 c357 0 2 f035.1 f357.2.2
    (by decide : ({0, 3, 5} : Finset (Fin 8)) ≠ {3, 5, 7})
  have h45 := edge_step z hz 4 5 (by decide) c045 c456 0 2 f045.1 f456.2.2
    (by decide : ({0, 4, 5} : Finset (Fin 8)) ≠ {4, 5, 6})
  norm_num at h15 h16 h25 h35 h45
  have z157 : z c157 = 0 := by omega
  have z167 : z c167 = 0 := by omega
  have z256 : z c256 = 0 := by omega
  have z357 : z c357 = 0 := by omega
  have z456 : z c456 = 0 := by omega
  have h26 := edge_step z hz 2 6 (by decide) c256 c267 1 2 f256.2.1 f267.2.2
    (by decide : ({2, 5, 6} : Finset (Fin 8)) ≠ {2, 6, 7})
  norm_num at h26
  have z267 : z c267 = 0 := by omega
  ext c
  have hmem : c.1.1 ∈ kleinBottle8Faces := mem_kleinBottle8Faces_of_cell c
  simp only [kleinBottle8Faces_def, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hc : c = c012 := RealizationCell.ext h; rw [hc]; exact z012
  · have hc : c = c013 := RealizationCell.ext h; rw [hc]; exact z013
  · have hc : c = c024 := RealizationCell.ext h; rw [hc]; exact z024
  · have hc : c = c035 := RealizationCell.ext h; rw [hc]; exact z035
  · have hc : c = c045 := RealizationCell.ext h; rw [hc]; exact z045
  · have hc : c = c125 := RealizationCell.ext h; rw [hc]; exact z125
  · have hc : c = c134 := RealizationCell.ext h; rw [hc]; exact z134
  · have hc : c = c146 := RealizationCell.ext h; rw [hc]; exact z146
  · have hc : c = c157 := RealizationCell.ext h; rw [hc]; exact z157
  · have hc : c = c167 := RealizationCell.ext h; rw [hc]; exact z167
  · have hc : c = c234 := RealizationCell.ext h; rw [hc]; exact z234
  · have hc : c = c237 := RealizationCell.ext h; rw [hc]; exact z237
  · have hc : c = c256 := RealizationCell.ext h; rw [hc]; exact z256
  · have hc : c = c267 := RealizationCell.ext h; rw [hc]; exact z267
  · have hc : c = c357 := RealizationCell.ext h; rw [hc]; exact z357
  · have hc : c = c456 := RealizationCell.ext h; rw [hc]; exact z456

/-- The second integral singular homology of `|kleinBottle8|` vanishes. -/
theorem isZero_singularHomology_two_kleinBottle8 :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization kleinBottle8))) := by
  let C := orderedSimplicialChainComplex kleinBottle8 ℤ
  have hzero_simp : Limits.IsZero (C.homology 2) := by
    have hsub : Subsingleton (C.homology 2) := ⟨fun a b ↦ by
      suffices h0 : ∀ u : C.homology 2, u = 0 by rw [h0 a, h0 b]
      intro u
      obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (C.sc 2).homologyπ).mp inferInstance u
      let z₀ := (C.sc 2).moduleCatCyclesIso.hom y
      let z : OrderedSimplicialChain kleinBottle8 ℤ 2 :=
        eqToHom (orderedSimplicialChainComplex_X (K := kleinBottle8) ℤ 2) z₀.1
      have hnext : (ComplexShape.down ℕ).next 2 = 1 := (ComplexShape.down ℕ).next_eq' rfl
      have hg0 : C.d 2 ((ComplexShape.down ℕ).next 2) z₀.1 = 0 := z₀.2
      have h1 : C.d 2 1 = C.d 2 ((ComplexShape.down ℕ).next 2) ≫ (C.XIsoOfEq hnext).hom := by
        generalize hk : (ComplexShape.down ℕ).next 2 = k at hnext ⊢
        subst hnext; simp
      have hg1 : C.d 2 1 z₀.1 = 0 := by
        rw [h1]
        change (C.XIsoOfEq hnext).hom (C.d 2 ((ComplexShape.down ℕ).next 2) z₀.1) = 0
        rw [hg0, map_zero]
      have hbd : OrderedSimplicialChain.boundary (K := kleinBottle8) ℤ 1 z = 0 := by
        have hcomp : eqToHom (orderedSimplicialChainComplex_X (K := kleinBottle8) ℤ 2) ≫
            ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := kleinBottle8) ℤ 1) =
            C.d 2 1 ≫ eqToHom (orderedSimplicialChainComplex_X (K := kleinBottle8) ℤ 1) := by
          simp [C, orderedSimplicialChainComplex_d]
        calc
          OrderedSimplicialChain.boundary (K := kleinBottle8) ℤ 1 z
              = (eqToHom (orderedSimplicialChainComplex_X (K := kleinBottle8) ℤ 2) ≫
                  ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := kleinBottle8) ℤ 1))
                  z₀.1 := rfl
          _ = (C.d 2 1 ≫ eqToHom (orderedSimplicialChainComplex_X (K := kleinBottle8) ℤ 1))
                z₀.1 := by rw [hcomp]
          _ = eqToHom (orderedSimplicialChainComplex_X (K := kleinBottle8) ℤ 1)
                (C.d 2 1 z₀.1) := rfl
          _ = 0 := by rw [hg1, map_zero]
      have hz_eq : z = 0 := ker_orderedBoundary_kleinBottle8_eq_zero z hbd
      have hz0_val : z₀.1 = 0 := by
        apply (ModuleCat.mono_iff_injective
          (eqToHom (orderedSimplicialChainComplex_X (K := kleinBottle8) ℤ 2))).mp inferInstance
        simpa [z] using hz_eq
      have hz0_eq : z₀ = 0 := Subtype.ext hz0_val
      have hy_eq : y = 0 := (C.sc 2).moduleCatCyclesIso.toLinearEquiv.injective
        (hz0_eq.trans (map_zero _).symm)
      rw [hy_eq, map_zero]⟩
    exact (Limits.IsZero.iff_id_eq_zero _).mpr (ModuleCat.hom_ext (LinearMap.ext fun _ ↦
      Subsingleton.elim _ _))
  exact hzero_simp.of_iso (orderedSimplicialHomologyIsoSingularHomology kleinBottle8 ℤ 2).symm

end KleinBottleHomology

/-! ### 2. Topological-to-combinatorial bridge for the Klein bottle -/

section KleinBottleBridge

/-- No topological triangulation of `KleinBottleQuotient` can be combinatorially orientable. -/
theorem not_isCombinatoriallyOrientable_of_isKleinBottleTriangulation
    {ι : Type*} {K : AbstractSimplicialComplex ι} (hkb : IsKleinBottleTriangulation K) :
    ¬ K.IsCombinatoriallyOrientable := by
  classical
  obtain ⟨hfin, ⟨eK⟩⟩ := isKleinBottleTriangulation_iff.mp hkb
  have : Finite ι := hfin
  let _ : Fintype ι := Fintype.ofFinite ι
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Kfin : AbstractSimplicialComplex (Fin (Fintype.card ι)) :=
    { faces := Finset.map eqv.toEmbedding '' K.faces
      isRelLowerSet_faces := by
        rintro _ ⟨σ, hσ, rfl⟩
        refine ⟨Finset.map_nonempty.mpr (K.isRelLowerSet_faces hσ).1, fun {τ} hτσ hτ ↦ ?_⟩
        refine ⟨τ.map eqv.symm.toEmbedding,
          (K.isRelLowerSet_faces hσ).2 (fun x hx ↦ ?_) (Finset.map_nonempty.mpr hτ), ?_⟩
        · obtain ⟨y, hyτ, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨z, hzσ, hzy⟩ := Finset.mem_map.mp (hτσ hyτ)
          have hzx : eqv z = y := hzy
          have hxeq : z = eqv.symm y := by rw [← hzx, eqv.symm_apply_apply]
          simpa using hxeq ▸ hzσ
        · ext y; simp
      singleton_mem i := ⟨{eqv.symm i}, K.singleton_mem _, by simp⟩ }
  let seqv : K.toPreAbstractSimplicialComplex.SimplicialEquiv
      Kfin.toPreAbstractSimplicialComplex :=
    { toEquiv := eqv
      map_mem_iff' σ := by
        change σ.map eqv.toEmbedding ∈ Finset.map eqv.toEmbedding '' K.faces ↔ σ ∈ K.faces
        exact ⟨fun ⟨τ, hτ, heq⟩ ↦ (Finset.map_injective eqv.toEmbedding heq) ▸ hτ,
          fun hσ ↦ ⟨σ, hσ, rfl⟩⟩ }
  intro ho
  have ho_fin : Kfin.IsCombinatoriallyOrientable :=
    (isCombinatoriallyOrientable_iff_of_simplicialEquiv seqv).mpr ho
  have hclosed_K : K.IsClosedSurfaceTriangulation :=
    isClosedSurfaceTriangulation_of_isKleinBottleTriangulation hkb
  have hclosed_fin : Kfin.IsClosedSurfaceTriangulation :=
    (isClosedSurfaceTriangulation_iff_of_simplicialEquiv seqv).mpr hclosed_K
  have hop : Kfin.IsOrientablePseudomanifold 2 :=
    (isCombinatoriallyOrientable_iff_isOrientablePseudomanifold
      hclosed_fin.isSurfaceTriangulation).mp ho_fin
  rw [isOrientablePseudomanifold_iff] at hop
  obtain ⟨_, _, c, hc⟩ := hop
  have hwp : Kfin.IsClosedWeakPseudomanifold 2 :=
    (isClosedSurfaceTriangulation_iff_isClosedWeakPseudomanifold.mp hclosed_fin).2
  have hcyc : Kfin.outBoundary ℤ 2 c = 0 :=
    (isFundamentalChain_iff_outBoundary_eq_zero (by omega) hwp).mp hc |>.2
  have hpure : Kfin.toPreAbstractSimplicialComplex.IsPure 2 :=
    hclosed_fin.isSurfaceTriangulation.isPure_two
  obtain ⟨v₀⟩ := hclosed_fin.isSurfaceTriangulation.nonempty
  obtain ⟨σ₀, hσ₀, _, hcard₀⟩ := hpure.exists_coface (Kfin.singleton_mem v₀)
  have hne_cell : Nonempty (RealizationCell Kfin 2) := ⟨⟨⟨σ₀, hσ₀⟩, hcard₀⟩⟩
  have hc_ne : c ≠ 0 := hc.ne_zero
  have hclass_ne : Kfin.cycleHomologyClass 2 c hcyc ≠ 0 := by
    rw [ne_eq, cycleHomologyClass_eq_zero_iff_of_isPure hpure hcyc]
    exact hc_ne
  have hnonzero_simp : ¬ Limits.IsZero ((orderedSimplicialChainComplex Kfin ℤ).homology 2) := by
    intro hzero
    have : Subsingleton ((orderedSimplicialChainComplex Kfin ℤ).homology 2) :=
      ModuleCat.subsingleton_of_isZero hzero
    exact hclass_ne (Subsingleton.elim _ 0)
  let e_fin : Realization Kfin ≃ₜ Realization kleinBottle8 :=
    ((realizationHomeomorphOfSimplicialEquiv seqv).symm.trans eK).trans
      kleinBottle8RealizationHomeomorph
  have hiso : ((orderedSimplicialChainComplex Kfin ℤ).homology 2) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization kleinBottle8)) :=
    orderedSimplicialHomologyIsoSingularHomology Kfin ℤ 2 ≪≫
      e_fin.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) 2
  exact hnonzero_simp (isZero_singularHomology_two_kleinBottle8.of_iso hiso)

/-- Every topological Klein bottle triangulation (`IsKleinBottleTriangulation K`) satisfies the
combinatorial Klein bottle conditions (`IsCombinatorialKleinBottleTriangulation K`). -/
theorem IsKleinBottleTriangulation.toCombinatorial {ι : Type*} {K : AbstractSimplicialComplex ι}
    (hkb : IsKleinBottleTriangulation K) :
    IsCombinatorialKleinBottleTriangulation K := by
  obtain ⟨_, ⟨eK⟩⟩ := isKleinBottleTriangulation_iff.mp hkb
  have hclosed : K.IsClosedSurfaceTriangulation :=
    isClosedSurfaceTriangulation_of_isKleinBottleTriangulation hkb
  have hnonorient : ¬ K.IsCombinatoriallyOrientable :=
    not_isCombinatoriallyOrientable_of_isKleinBottleTriangulation hkb
  have hchi_eq : K.eulerChar = kleinBottle8.eulerChar := by
    rw [eulerChar_eq_topEulerChar_of_homeomorph eK,
      ← eulerChar_eq_topEulerChar_of_homeomorph kleinBottle8RealizationHomeomorph.symm]
  have hchi : K.eulerChar = 0 := hchi_eq.trans eulerChar_kleinBottle8
  exact isCombinatorialKleinBottleTriangulation_iff.mpr ⟨hclosed, hnonorient, hchi⟩

/-- `IsTriangulationOf TauCeti.KleinBottle K` is equivalent to `IsKleinBottleTriangulation K`. -/
theorem isTriangulationOf_tauCetiKleinBottle_iff {ι : Type*} {K : AbstractSimplicialComplex ι} :
    IsTriangulationOf TauCeti.KleinBottle K ↔ IsKleinBottleTriangulation K := by
  rw [isTriangulationOf_iff, isKleinBottleTriangulation_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨e⟩ ↦ ⟨e.trans kleinBottleQuotientHomeomorph.symm⟩,
     fun ⟨e⟩ ↦ ⟨e.trans kleinBottleQuotientHomeomorph⟩⟩

end KleinBottleBridge

end Papers.arxiv_2608_06863
