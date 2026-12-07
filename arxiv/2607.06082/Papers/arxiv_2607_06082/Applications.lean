module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2607_06082.Colorings
public import Papers.arxiv_2607_06082.UpperBound

import Papers.arxiv_2607_06082.ExtremalBounds

/-!
# Applications to Star and Acyclic Coloring of Hypergraphs

Formalization of Section 2 of Özkahya and Sarıyerli,
*"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`), deriving four upper bounds from
Theorem 1 (`submission_arxiv2026.tex:103-108`):

1. **Graph star coloring ($r = 2$)**: `IsStarColoring H c ↔ IsFamilyColoring H {pathGraphFour} c`,
   giving $\chi_s^2(d) \le \mathrm{generalUpperBound}\;2\;3\;4\;d$ ($d \ge 1$) and $O(d^{3/2})$.
2. **Linear hypergraphs (`H.IsLinear`)**: equivalence with `linearNonStarFamily r` and
   $\chi_s(H) \le \mathrm{generalUpperBound}\;r\;3\;(3r - 3)\;d$ ($r \ge 2, d \ge 1$; $\le 1$ if
   $d = 0$), with closed-form radical $\lceil (2^{9r - 11} 3^3 (r d)^3)^{1 / (3r - 5)} \rceil$ for
   $r \ge 3, d \ge 1$.
3. **General star coloring**: avoiding `nonSunflowerThreeFamily r`
   yields $\chi_s^r(d) \le \lceil (2^{3r+1} 3^3 (rd)^3)^{1/(r-1)} \rceil$.
4. **General acyclic coloring**: avoiding `cycleTripleFamily r`
   yields both `generalUpperBound r 3 ((3 * r + 1) / 2) d` and
   $\chi_a^r(d) \le 2^{9r / 2 - 2} 3^3 (rd)^{6 / (3r - 4)}$.

## Main declarations

- `Papers.arxiv_2607_06082.pathGraphFour`,
  `Papers.arxiv_2607_06082.isStarColoring_iff_isFamilyColoring_singleton_pathGraphFour`,
  `Papers.arxiv_2607_06082.maxStarChromaticNumber_two_le`,
  `Papers.arxiv_2607_06082.maxStarChromaticNumber_two_isBigO`: $r = 2$ star coloring via $P_4$.
- `Papers.arxiv_2607_06082.linearNonStarFamily`,
  `Papers.arxiv_2607_06082.isStarColoring_iff_isFamilyColoring_linearNonStarFamily`,
  `Papers.arxiv_2607_06082.starChromaticNumber_le_of_isLinear`,
  `Papers.arxiv_2607_06082.starChromaticNumber_le_ceil_of_isLinear`,
  `Papers.arxiv_2607_06082.starChromaticNumber_le_one_of_maxDegree_zero`: linear hypergraph
  star coloring.
- `Papers.arxiv_2607_06082.nonSunflowerThreeFamily`,
  `Papers.arxiv_2607_06082.isStarColoring_of_isFamilyColoring_nonSunflowerThreeFamily`,
  `Papers.arxiv_2607_06082.maxStarChromaticNumber_le_generalUpperBound`,
  `Papers.arxiv_2607_06082.maxStarChromaticNumber_le`: general star coloring upper bound.
- `Papers.arxiv_2607_06082.cycleTripleFamily`,
  `Papers.arxiv_2607_06082.isAcyclicColoring_of_isFamilyColoring_cycleTripleFamily`,
  `Papers.arxiv_2607_06082.maxAcyclicChromaticNumber_le_generalUpperBound`,
  `Papers.arxiv_2607_06082.maxAcyclicChromaticNumber_le`: general acyclic coloring upper bound.

## Source correspondence

- Section 2 (`submission_arxiv2026.tex:125-130`): `pathGraphFour`,
  `maxStarChromaticNumber_two_isBigO`, `linearNonStarFamily`, `starChromaticNumber_le_of_isLinear`,
  `starChromaticNumber_le_ceil_of_isLinear`.
- Corollary 3 (`submission_arxiv2026.tex:139-141`): `nonSunflowerThreeFamily`,
  `maxStarChromaticNumber_le`.
- Corollary 4 (`submission_arxiv2026.tex:146-148`): `cycleTripleFamily`,
  `maxAcyclicChromaticNumber_le_generalUpperBound`, `maxAcyclicChromaticNumber_le`.

## Formalization Notes

- `submission_arxiv2026.tex:127`: plugging $m = 3, a = 3r - 3$ into Theorem 1
  (`submission_arxiv2026.tex:103-108`) gives $2^{9r - 11}$, not $2^{3r - 8}$.
- `submission_arxiv2026.tex:127, 140, 147` require $d \ge 1$ (`generalUpperBound r m a 0 = 0 < 1`);
  `submission_arxiv2026.tex:147` omits the $(a - 2)$-th root/ceiling on $2^{3a - 2} 3^3$ and bounds
  $a - 2 = \lceil 3r / 2 \rceil - 2$ below by $(3r - 4) / 2$ (valid for $r \ge 3, d \ge 1$).
-/

public section

namespace Papers.arxiv_2607_06082
open Asymptotics Hypergraph
open scoped Finset

/-! ### 1. Shared hypergraph transport, isomorphism, and subhypergraph helpers -/

private lemma ncard_fin_Ico {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ({i : Fin N | a ≤ i.val ∧ i.val < b} : Set (Fin N)).ncard = b - a := by
  let e : Fin (b - a) ≃ {i : Fin N // a ≤ i.val ∧ i.val < b} :=
    { toFun := fun j ↦ ⟨⟨a + j.val, by omega⟩, by dsimp; omega⟩,
      invFun := fun i ↦ ⟨i.1.val - a, by omega⟩,
      left_inv := fun j ↦ by ext; dsimp; omega, right_inv := fun i ↦ by ext; dsimp; omega }
  rw [← Nat.card_coe_set_eq]; exact (Nat.card_congr e.symm).trans (Nat.card_fin _)
private lemma isConnected_sUnion {V : Type*} {H' : Hypergraph V} {r : ℕ}
    (hr : 1 ≤ r) (hconn : H'.IsConnected) (hu : H'.IsUniform r) (hsize : 2 ≤ H'.size) :
    E(H').Finite ∧ V(H') = ⋃₀ E(H') := by
  have hE : E(H').Finite := Set.finite_of_ncard_pos (by rw [← size_def]; omega)
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hE).mp (by rw [← size_def]; omega)
  refine ⟨hE, Set.Subset.antisymm (fun u huV ↦ ?_) H'.sUnion_edgeSet_subset_vertexSet⟩
  obtain ⟨x, hxV, hxu⟩ : ∃ x ∈ V(H'), x ≠ u := by
    by_contra! hall; refine hne (Eq.trans (b := {u}) ?_ ?_)
    · obtain ⟨y, hy⟩ := hu.hasNonemptyEdges hr _ he₁
      have hs : e₁ ⊆ {u} := fun z hz ↦ hall z (H'.mem_vertexSet_of_mem_edgeSet he₁ hz)
      exact Set.eq_singleton_iff_unique_mem.mpr ⟨(hs hy) ▸ hy, hs⟩
    · obtain ⟨y, hy⟩ := hu.hasNonemptyEdges hr _ he₂
      have hs : e₂ ⊆ {u} := fun z hz ↦ hall z (H'.mem_vertexSet_of_mem_edgeSet he₂ hz)
      exact (Set.eq_singleton_iff_unique_mem.mpr ⟨(hs hy) ▸ hy, hs⟩).symm
  rcases ((isConnected_def H').mp hconn).2 hxV huV |>.2.2 with _ | ⟨_, ⟨e, he, _, hue⟩⟩
  exacts [(hxu rfl).elim, ⟨e, he, hue⟩]
private lemma mapSet_inter_eq {V U : Type*} {G : Hypergraph V} {H : Hypergraph U}
    (e : V(G) ≃ V(H)) (s t : Set V) : mapSet e (s ∩ t) = mapSet e s ∩ mapSet e t := by
  ext y; simp only [mem_mapSet_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx.1, hy⟩, ⟨x, hx.2, hy⟩⟩, fun ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ ↦
    ⟨x₁, ⟨hx₁, e.injective (Subtype.ext (h₂.trans h₁.symm)) ▸ hx₂⟩, h₁⟩⟩
private lemma iso_iInter_eq_empty {V U : Type*} {G : Hypergraph V} {H : Hypergraph U}
    (φ : G.Iso H) (hE : E(G).Nonempty) (hG : (⋂ e ∈ E(G), e) = ∅) : (⋂ e ∈ E(H), e) = ∅ := by
  ext y; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  by_cases hyV : y ∈ V(H)
  · have hx : ¬ ∀ e ∈ E(G), (φ.toEquiv.symm ⟨y, hyV⟩).1 ∈ e := fun h ↦ by
      have hm := Set.mem_iInter₂.mpr h; rwa [hG] at hm
    push Not at hx; obtain ⟨e, he, hxe⟩ := hx
    exact ⟨mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he, fun hy ↦ hxe
      ((val_mem_mapSet_iff φ.toEquiv _).mp
        ((congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y, hyV⟩)).symm ▸ hy))⟩
  · obtain ⟨e₀, he₀⟩ := hE
    exact ⟨mapSet φ.toEquiv e₀, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he₀, fun hy ↦
      hyV (H.mem_vertexSet_of_mem_edgeSet (φ.map_edgeSet ▸ Set.mem_image_of_mem _ he₀) hy)⟩
private lemma iso_isStar {V U : Type*} {G : Hypergraph V} {H : Hypergraph U}
    (φ : G.Iso H) (hG : IsStar G) : IsStar H := by
  obtain ⟨hsize, hfin, hV, ⟨x, hx⟩⟩ := isStar_iff.mp hG
  obtain ⟨e₀, he₀⟩ := (Set.ncard_pos hfin).mp (by rw [← size_def]; omega)
  have hxV : x ∈ V(G) := G.mem_vertexSet_of_mem_edgeSet he₀ (Set.mem_iInter₂.mp hx e₀ he₀)
  refine isStar_iff.mpr ⟨φ.size_eq ▸ hsize, φ.map_edgeSet ▸ hfin.image _,
    Set.Subset.antisymm (fun y hy ↦ ?_) H.sUnion_edgeSet_subset_vertexSet,
    ⟨(φ.toEquiv ⟨x, hxV⟩).1, Set.mem_iInter₂.mpr fun e' he' ↦ ?_⟩⟩
  · obtain ⟨e, he, hmem⟩ : (φ.toEquiv.symm ⟨y, hy⟩).1 ∈ ⋃₀ E(G) := hV ▸ (φ.toEquiv.symm ⟨y, hy⟩).2
    have heq : (φ.toEquiv (φ.toEquiv.symm ⟨y, hy⟩)).1 = y :=
      congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y, hy⟩)
    exact ⟨mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he,
      heq ▸ (val_mem_mapSet_iff φ.toEquiv _).mpr hmem⟩
  · rw [← φ.map_edgeSet] at he'; obtain ⟨e, he, rfl⟩ := he'
    exact (val_mem_mapSet_iff φ.toEquiv ⟨x, hxV⟩).mpr (Set.mem_iInter₂.mp hx e he)
private lemma iso_isSunflower {V U : Type*} {G : Hypergraph V} {H : Hypergraph U}
    (φ : G.Iso H) (hG : IsSunflower G) : IsSunflower H := by
  obtain ⟨hsize, hfin, _, C, ⟨x, hxC⟩, hsun⟩ := isSunflower_iff.mp hG; have hCG : C ⊆ V(G) := by
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hfin).mp (by rw [← size_def]; omega)
    rw [← (PaperLib.Sunflower.isSunflowerWithCore_iff.mp hsun) he₁ he₂ hne]
    exact Set.inter_subset_left.trans (G.subset_vertexSet_of_mem_edgeSet he₁)
  obtain ⟨-, -, hVH, -⟩ := isStar_iff.mp (iso_isStar φ (IsSunflower.isStar hG))
  refine isSunflower_iff.mpr ⟨φ.size_eq ▸ hsize, φ.map_edgeSet ▸ hfin.image _, hVH,
    mapSet φ.toEquiv C, ⟨(φ.toEquiv ⟨x, hCG hxC⟩).1,
      (val_mem_mapSet_iff φ.toEquiv ⟨x, hCG hxC⟩).mpr hxC⟩,
    PaperLib.Sunflower.isSunflowerWithCore_iff.mpr ?_⟩
  rintro f₁ hf₁ f₂ hf₂ hne; rw [← φ.map_edgeSet] at hf₁ hf₂
  obtain ⟨e₁, he₁, rfl⟩ := hf₁; obtain ⟨e₂, he₂, rfl⟩ := hf₂
  rw [← mapSet_inter_eq, (PaperLib.Sunflower.isSunflowerWithCore_iff.mp hsun)
    he₁ he₂ fun h ↦ hne (congrArg (mapSet φ.toEquiv) h)]
private lemma iso_isLinear {V U : Type*} {G : Hypergraph V} {H : Hypergraph U}
    (φ : G.Iso H) (hG : G.IsLinear) : H.IsLinear := by
  rw [isLinear_def]; rintro f₁ hf₁ f₂ hf₂ hne; rw [← φ.map_edgeSet] at hf₁ hf₂
  obtain ⟨e₁, he₁, rfl⟩ := hf₁; obtain ⟨e₂, he₂, rfl⟩ := hf₂; rw [← mapSet_inter_eq]
  rintro x₁ hx₁ x₂ hx₂; obtain ⟨y₁, hy₁, rfl⟩ := (mem_mapSet_iff φ.toEquiv).mp hx₁
  obtain ⟨y₂, hy₂, rfl⟩ := (mem_mapSet_iff φ.toEquiv).mp hx₂
  exact congrArg (fun z : V(G) ↦ (φ.toEquiv z).1) (Subtype.ext
    (hG.inter_subsingleton he₁ he₂ (fun h ↦ hne (congrArg (mapSet φ.toEquiv) h)) hy₁ hy₂))
private def threeEdgeSub {V : Type*} (E₁ E₂ E₃ : Set V) : Hypergraph V where
  vertexSet := E₁ ∪ E₂ ∪ E₃; edgeSet := {E₁, E₂, E₃}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ (rfl | rfl | rfl); exacts [Set.subset_union_left.trans Set.subset_union_left,
      Set.subset_union_right.trans Set.subset_union_left, Set.subset_union_right]
private lemma threeEdgeSub_isSubhypergraph {V : Type*} {H : Hypergraph V} {E₁ E₂ E₃ : Set V}
    (h₁ : E₁ ∈ E(H)) (h₂ : E₂ ∈ E(H)) (h₃ : E₃ ∈ E(H)) :
    (threeEdgeSub E₁ E₂ E₃).IsSubhypergraph H :=
  isSubhypergraph_iff.mpr ⟨Set.union_subset (Set.union_subset (H.subset_vertexSet_of_mem_edgeSet h₁)
    (H.subset_vertexSet_of_mem_edgeSet h₂)) (H.subset_vertexSet_of_mem_edgeSet h₃),
    by rintro _ (rfl | rfl | rfl) <;> assumption⟩
private lemma subhypergraph_isUniform {V : Type*} {H H' : Hypergraph V} {r : ℕ}
    (hsub : H'.IsSubhypergraph H) (hu : H.IsUniform r) : H'.IsUniform r :=
  fun e he ↦ hu e ((isSubhypergraph_iff.mp hsub).2 he)
private lemma subhypergraph_bicolored {V C : Type*} {H H' G : Hypergraph V} {c : V → C}
    (hc : H.IsProperColoring c) (hsub : H'.IsSubhypergraph H) (hbi : IsBicolored H' c)
    (hGH' : G.IsSubhypergraph H') (hGne : E(G).Nonempty) : IsBicolored G c := by
  obtain ⟨hbfin, hbcard⟩ := isBicolored_iff.mp hbi
  have himg : c '' V(G) ⊆ c '' V(H') := Set.image_mono (isSubhypergraph_iff.mp hGH').1
  exact (IsProperColoring.isBicolored_iff_isAtMostBicolored hc (hGH'.trans hsub) hGne).mpr
    (isAtMostBicolored_iff.mpr ⟨hbfin.subset himg, (Set.ncard_le_ncard himg hbfin).trans_eq hbcard⟩)
private lemma exists_iso_fin {V : Type*} (H : Hypergraph V) (hV : V(H).Finite) {N : ℕ}
    (hN : H.order ≤ N) : ∃ F : Hypergraph (Fin N), Nonempty (H.Iso F) := by
  let e : V(H) ≃ Fin H.order :=
    hV.equivFin.trans (finCongr (by rw [Nat.card_coe_set_eq, order_def]))
  let ι : V(H) → Fin N := fun x ↦ Fin.castLE hN (e x)
  let eqv := Equiv.ofInjective ι fun x y h ↦
    e.injective (Fin.ext (by simpa [ι] using congrArg Fin.val h))
  exact ⟨⟨Set.range ι, (fun s : Set V ↦ ι '' (Subtype.val ⁻¹' s : Set V(H))) '' E(H),
      by rintro _ ⟨_, _, rfl⟩; exact Set.image_subset_range _ _⟩,
    ⟨⟨eqv, Set.image_congr fun s _ ↦ by
      change Subtype.val '' (eqv '' (Subtype.val ⁻¹' s : Set V(H))) = _
      rw [Set.image_image]; exact Set.image_congr fun _ _ ↦ rfl⟩⟩⟩
private lemma balancedTriangle_iso_fin {r : ℕ} (hr : 3 ≤ r) :
    ∃ F : Hypergraph (Fin (3 * r)), Nonempty ((balancedTriangle r).Iso F) :=
  exists_iso_fin (balancedTriangle r) (Set.toFinite _) (by rw [balancedTriangle_order]; omega)
private lemma not_bicolored_threeEdgeSub_mem_family {V C : Type*} {H H' : Hypergraph V}
    {r : ℕ} {ℱ : Set (Hypergraph (Fin (3 * r)))} {c : V → C}
    (hc : IsFamilyColoring H ℱ c) (hsub : H'.IsSubhypergraph H) (hu' : H'.IsUniform r)
    (hbi : IsBicolored H' c) {E₁ E₂ E₃ : Set V} (h₁ : E₁ ∈ E(H')) (h₂ : E₂ ∈ E(H'))
    (h₃ : E₃ ∈ E(H')) (h₁₂ : E₁ ≠ E₂) (h₁₃ : E₁ ≠ E₃) (h₂₃ : E₂ ≠ E₃)
    (hint₁₂ : (E₁ ∩ E₂).Nonempty) (hint₂₃ : (E₂ ∩ E₃).Nonempty)
    (hmem : ∀ {F : Hypergraph (Fin (3 * r))},
      (threeEdgeSub E₁ E₂ E₃).Iso F → F.IsConnected → F.IsUniform r → F.size = 3 →
      (threeEdgeSub E₁ E₂ E₃).order = F.order → F ∈ ℱ) : False := by
  let G := threeEdgeSub E₁ E₂ E₃; have hGle : G.order ≤ 3 * r := by
    have h12 := Set.ncard_union_le E₁ E₂; have h123 := Set.ncard_union_le (E₁ ∪ E₂) E₃
    rw [hu'.ncard_eq h₁, hu'.ncard_eq h₂] at h12; rw [hu'.ncard_eq h₃] at h123; rw [order_def]
    change (E₁ ∪ E₂ ∪ E₃).ncard ≤ 3 * r; omega
  obtain ⟨F, ⟨φ⟩⟩ := exists_iso_fin G
    (((hu'.finite_of_mem h₁).union (hu'.finite_of_mem h₂)).union (hu'.finite_of_mem h₃)) hGle
  obtain ⟨x, hx₁, hx₂⟩ := hint₁₂; obtain ⟨y, hy₂, hy₃⟩ := hint₂₃
  have hfrom : ∀ u ∈ V(G), G.VertReachable x u := fun u hu ↦ by
    rcases hu with (hu | hu) | hu; exacts [VertReachable.of_mem_edgeSet (Or.inl rfl) hx₁ hu,
      VertReachable.of_mem_edgeSet (Or.inr (Or.inl rfl)) hx₂ hu,
      (VertReachable.of_mem_edgeSet (Or.inr (Or.inl rfl)) hx₂ hy₂).trans
        (VertReachable.of_mem_edgeSet (Or.inr (Or.inr rfl)) hy₃ hu)]
  have hGu : G.IsUniform r := by
    rintro _ (rfl | rfl | rfl) <;> [exact hu' _ h₁; exact hu' _ h₂; exact hu' _ h₃]
  have hGsize : G.size = 3 := by
    rw [size_def, show E(G) = {E₁, E₂, E₃} from rfl,
      Set.ncard_insert_of_notMem (by simp [h₁₂, h₁₃]), Set.ncard_pair h₂₃]
  have hc' := (isFamilyColoring_def H ℱ c).mp hc; have hGH' := threeEdgeSub_isSubhypergraph h₁ h₂ h₃
  exact hc'.2 (hGH'.trans hsub) ⟨F, hmem φ (φ.isConnected
    ⟨⟨x, Or.inl (Or.inl hx₁)⟩, fun u hu v hv ↦ (hfrom u hu).symm.trans (hfrom v hv)⟩)
    (φ.isUniform hGu) (φ.size_eq.symm.trans hGsize) φ.order_eq, ⟨φ⟩⟩
    (subhypergraph_bicolored hc'.1 hsub hbi hGH' ⟨E₁, Or.inl rfl⟩)
private lemma walk_escape_edge {V : Type*} {H' : Hypergraph V} {v : V} {eStar : Set V}
    (heStar : eStar ∈ E(H')) (hv_not : v ∉ eStar) {b : V} (hb : b ∈ eStar) :
    ∀ {u : V}, H'.Walk u b → ∀ {eCur : Set V}, eCur ∈ E(H') → v ∈ eCur → u ∈ eCur →
      ∃ f₁ ∈ E(H'), ∃ f₂ ∈ E(H'), v ∈ f₁ ∧ v ∉ f₂ ∧ (f₁ ∩ f₂).Nonempty
  | _, .nil _, eCur, heCur, hvCur, huCur =>
    ⟨eCur, heCur, eStar, heStar, hvCur, hv_not, ⟨_, huCur, hb⟩⟩
  | u, .cons f hf huf hwf _ q, eCur, heCur, hvCur, huCur =>
    by_cases (fun hvf : v ∈ f ↦ walk_escape_edge heStar hv_not hb q hf hvf hwf)
      (fun hnvf ↦ ⟨eCur, heCur, f, hf, hvCur, hnvf, ⟨u, huCur, huf⟩⟩)
private lemma exists_intersecting_distinct_edges {V : Type*} {H' : Hypergraph V} {r : ℕ}
    (hr : 1 ≤ r) (hconn : H'.IsConnected) (hu : H'.IsUniform r) (hsize : 2 ≤ H'.size) :
    ∃ e₁ ∈ E(H'), ∃ e₂ ∈ E(H'), e₁ ≠ e₂ ∧ (e₁ ∩ e₂).Nonempty := by
  have hE : E(H').Finite := Set.finite_of_ncard_pos (by rw [← size_def]; omega)
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hE).mp (by rw [← size_def]; omega)
  obtain ⟨a₀, ha₀₁, ha₀₂⟩ := Set.not_subset.mp fun h12 ↦ hne (Set.eq_of_subset_of_ncard_le h12
    (by rw [hu.ncard_eq he₁, hu.ncard_eq he₂]) (hu.finite_of_mem he₂))
  obtain ⟨b, hb₂⟩ := hu.hasNonemptyEdges hr _ he₂
  obtain ⟨p, -⟩ := (isConnected_iff_exists_isPath.mp hconn).2
    (H'.mem_vertexSet_of_mem_edgeSet he₁ ha₀₁) (H'.mem_vertexSet_of_mem_edgeSet he₂ hb₂)
  obtain ⟨f₁, hf₁, f₂, hf₂, ha₀f₁, ha₀nf₂, hint⟩ := walk_escape_edge he₂ ha₀₂ hb₂ p he₁ ha₀₁ ha₀₁
  exact ⟨f₁, hf₁, f₂, hf₂, fun h ↦ ha₀nf₂ (h ▸ ha₀f₁), hint⟩
private lemma isFamilyColoring_of_isStarColoring {V U C : Type*} {H : Hypergraph V}
    {ℱ : Set (Hypergraph U)} {c : V → C}
    (hℱ : ∀ F ∈ ℱ, F.IsConnected ∧ 2 ≤ F.size ∧ ¬ IsStar F) (hc : IsStarColoring H c) :
    IsFamilyColoring H ℱ c := by
  rw [isStarColoring_def] at hc; rw [isFamilyColoring_def]
  refine ⟨hc.1, fun H' hsub ⟨F, hF, ⟨φ⟩⟩ hbi ↦ ?_⟩; obtain ⟨hconn, hs2, hnot⟩ := hℱ F hF
  exact hnot (iso_isStar φ (hc.2 hsub (φ.symm.isConnected hconn) (φ.size_eq ▸ hs2) hbi))
private lemma maxStarChromaticNumber_le_of_family {U : Type*} {r m a d : ℕ}
    {ℱ : Set (Hypergraph U)} (hr : 2 ≤ r) (hd : 1 ≤ d) (hℱ_ne : ℱ.Nonempty)
    (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected) (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r)
    (hm : 2 ≤ m) (hm_le : ∀ F ∈ ℱ, F.size ≤ m) (ha : r + 1 ≤ a) (ha_le : ∀ F ∈ ℱ, a ≤ F.order)
    (himp : ∀ ⦃n : ℕ⦄ {H : Hypergraph (Fin n)} {c : Fin n → ℕ},
      H.IsUniform r → IsFamilyColoring H ℱ c → IsStarColoring H c) :
    maxStarChromaticNumber r d ≤ generalUpperBound r m a d := by
  obtain ⟨n, H, hsub, hdeg, heq⟩ := exists_maxStarChromaticNumber_eq hr d
  obtain ⟨c, hlt, hc⟩ := (isKFamilyColorable_def H ℱ _).mp (isKFamilyColorable_generalUpperBound
    hr hd hsub hdeg.le hℱ_ne hℱ_conn hℱ_unif hm hm_le ha ha_le)
  exact heq ▸ starChromaticNumber_le ((isKStarColorable_def H _).mpr
    ⟨c, hlt, himp (isUniform_of_isSubhypergraph_completeUniform hsub) hc⟩)
/-! ### 2. Graph star coloring via `{P_4}` (`r = 2`) -/
/-- The `4`-vertex path graph $P_4$ viewed as a `2`-uniform hypergraph on `Fin 4`. -/
def pathGraphFour : Hypergraph (Fin 4) := (SimpleGraph.pathGraph 4).toUniformHypergraph.toHypergraph
lemma pathGraphFour_def :
    pathGraphFour = (SimpleGraph.pathGraph 4).toUniformHypergraph.toHypergraph := (rfl)
/-- The vertex set of `pathGraphFour` is `Set.univ`. -/
@[simp] theorem pathGraphFour_vertexSet : V(pathGraphFour) = Set.univ := by
  rw [pathGraphFour_def, TauCeti.UniformHypergraph.toHypergraph_vertexSet]
/-- The hyperedges of `pathGraphFour` are `{0, 1}`, `{1, 2}`, and `{2, 3}`. -/
theorem pathGraphFour_edgeSet : E(pathGraphFour) = {({0, 1} : Set (Fin 4)), {1, 2}, {2, 3}} := by
  rw [pathGraphFour_def, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩; obtain ⟨a, b, hab, rfl⟩ :=
      Finset.card_eq_two.mp ((SimpleGraph.pathGraph 4).toUniformHypergraph.edge_card f hf)
    rw [SimpleGraph.insert_mem_toUniformHypergraph_edges, SimpleGraph.pathGraph_adj] at hf
    simp only [Finset.coe_insert, Finset.coe_singleton]; fin_cases a <;> fin_cases b
    all_goals first | exact (hab rfl).elim | exact absurd hf (by decide) |
      exact Or.inl rfl | exact Or.inl (Set.pair_comm _ _) | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inl (Set.pair_comm _ _)) | exact Or.inr (Or.inr rfl) |
      exact Or.inr (Or.inr (Set.pair_comm _ _))
  · rintro (rfl | rfl | rfl)
    · exact ⟨{0, 1}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by decide), by simp⟩
    · exact ⟨{1, 2}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by decide), by simp⟩
    · exact ⟨{2, 3}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by decide), by simp⟩
/-- `pathGraphFour` is `2`-uniform. -/
theorem isUniform_pathGraphFour : pathGraphFour.IsUniform 2 :=
  TauCeti.UniformHypergraph.isUniform_toHypergraph _
/-- `pathGraphFour` has `3` hyperedges. -/
@[simp] theorem pathGraphFour_size : pathGraphFour.size = 3 := by
  rw [size_def, pathGraphFour_edgeSet]
  have hne : ∀ a b c d : Fin 4, a ≠ c → a ≠ d → ({a, b} : Set (Fin 4)) ≠ {c, d} :=
    fun a b c d hac had h ↦ by
      have hm : a ∈ ({c, d} : Set (Fin 4)) := h ▸ Or.inl rfl; simp [hac, had] at hm
  rw [Set.ncard_insert_of_notMem (by simp [hne 0 1 1 2 (by decide) (by decide),
    hne 0 1 2 3 (by decide) (by decide)]), Set.ncard_pair (hne 1 2 2 3 (by decide) (by decide))]
/-- `pathGraphFour` has order `4`. -/
@[simp] theorem pathGraphFour_order : pathGraphFour.order = 4 := by
  rw [order_def, pathGraphFour_vertexSet, Set.ncard_univ, Nat.card_fin]
/-- `pathGraphFour` is connected. -/
theorem isConnected_pathGraphFour : pathGraphFour.IsConnected := by
  have hadj : ∀ a b : Fin 4, ({a, b} : Set (Fin 4)) ∈ E(pathGraphFour) →
      pathGraphFour.VertReachable a b := fun a b h ↦
    VertReachable.of_mem_edgeSet h (by simp) (by simp)
  have h01 := hadj 0 1 (pathGraphFour_edgeSet ▸ Or.inl rfl)
  have h12 := hadj 1 2 (pathGraphFour_edgeSet ▸ Or.inr (Or.inl rfl))
  have h23 := hadj 2 3 (pathGraphFour_edgeSet ▸ Or.inr (Or.inr rfl))
  have hfrom : ∀ u ∈ V(pathGraphFour), pathGraphFour.VertReachable 0 u := fun u _ ↦ by
    fin_cases u; exacts [VertReachable.refl (pathGraphFour_vertexSet ▸ Set.mem_univ _),
      h01, h01.trans h12, (h01.trans h12).trans h23]
  exact ⟨⟨0, pathGraphFour_vertexSet ▸ Set.mem_univ _⟩,
    fun u hu v hv ↦ (hfrom u hu).symm.trans (hfrom v hv)⟩
/-- `pathGraphFour` is not a star hypergraph. -/
theorem not_isStar_pathGraphFour : ¬ IsStar pathGraphFour := by
  rw [isStar_def]; rintro ⟨-, -, -, ⟨x, hx⟩⟩
  have h01 := Set.mem_iInter₂.mp hx {0, 1} (pathGraphFour_edgeSet ▸ Or.inl rfl)
  have h23 := Set.mem_iInter₂.mp hx {2, 3} (pathGraphFour_edgeSet ▸ Or.inr (Or.inr rfl))
  fin_cases x <;> simp at h01 h23
private lemma two_uniform_eq_pair_of_ne {V : Type*} {H : Hypergraph V} (hu : H.IsUniform 2)
    {e : Set V} (he : e ∈ E(H)) {a b : V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) : e = {a, b} :=
  (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption)
    (by rw [hu.ncard_eq he, Set.ncard_pair hab]) (hu.finite_of_mem he)).symm
private lemma two_uniform_other_mem {V : Type*} {H : Hypergraph V} (hu : H.IsUniform 2)
    {e : Set V} (he : e ∈ E(H)) (a : V) (ha : a ∈ e) : ∃ b ∈ e, b ≠ a ∧ e = {a, b} := by
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (Set.one_lt_ncard (hu.finite_of_mem he)).mp (by rw [hu.ncard_eq he]; decide)
  exact by_cases (fun hxa : x = a ↦
      ⟨y, hy, hxa ▸ hxy.symm, two_uniform_eq_pair_of_ne hu he ha hy (hxa ▸ hxy)⟩)
    (fun hxa ↦ ⟨x, hx, hxa, two_uniform_eq_pair_of_ne hu he ha hx (Ne.symm hxa)⟩)
private lemma bicolored_two_uniform_no_triangle {V C : Type*} {H' : Hypergraph V} {c : V → C}
    (hprop : H'.IsProperColoring c) (hbi : IsBicolored H' c)
    {a b d : V} (hab : {a, b} ∈ E(H')) (hbd : {b, d} ∈ E(H')) (hda : {d, a} ∈ E(H')) : False := by
  have hca : ∀ {u v : V}, {u, v} ∈ E(H') → c u ≠ c v := fun {u v} huv ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := (isProperColoring_def H' c).mp hprop _ huv
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [Ne.symm]
  obtain ⟨hfin, hcard⟩ := isBicolored_iff.mp hbi
  have hsub : ({c a, c b, c d} : Set C) ⊆ c '' V(H') := by
    rintro _ (rfl | rfl | rfl); exacts [⟨a, H'.mem_vertexSet_of_mem_edgeSet hab (by simp), rfl⟩,
      ⟨b, H'.mem_vertexSet_of_mem_edgeSet hab (by simp), rfl⟩,
      ⟨d, H'.mem_vertexSet_of_mem_edgeSet hbd (by simp), rfl⟩]
  have hc3 : ({c a, c b, c d} : Set C).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hca hab, (hca hda).symm]), Set.ncard_pair (hca hbd)]
  have := hc3 ▸ Set.ncard_le_ncard hsub hfin; omega
/-- For any `2`-uniform hypergraph `H` and coloring `c`, `c` is a star coloring of `H` if and
only if `c` is a `{pathGraphFour}`-coloring of `H`. -/
theorem isStarColoring_iff_isFamilyColoring_singleton_pathGraphFour {V C : Type*}
    {H : Hypergraph V} (hu : H.IsUniform 2) {c : V → C} :
    IsStarColoring H c ↔ IsFamilyColoring H {pathGraphFour} c := by
  refine ⟨isFamilyColoring_of_isStarColoring fun _ h ↦ h.symm ▸
    ⟨isConnected_pathGraphFour, by simp, not_isStar_pathGraphFour⟩, fun hc ↦ ?_⟩
  rw [isFamilyColoring_def] at hc; rw [isStarColoring_def]
  refine ⟨hc.1, fun H' hsub hconn hsize hbi ↦ ?_⟩; by_contra hnot
  have hu' := subhypergraph_isUniform hsub hu
  obtain ⟨hEfin, hVeq⟩ := isConnected_sUnion (by decide) hconn hu' hsize
  obtain ⟨e₁, he₁, e₂, he₂, hne₁₂, ⟨v, hv₁, hv₂⟩⟩ :=
    exists_intersecting_distinct_edges (by decide) hconn hu' hsize
  obtain ⟨eStar, heStar, hv_not_star⟩ : ∃ e ∈ E(H'), v ∉ e := by
    by_contra! hall; exact hnot (isStar_iff.mpr ⟨hsize, hEfin, hVeq, ⟨v, Set.mem_iInter₂.mpr hall⟩⟩)
  obtain ⟨z, hz_star⟩ := hu'.hasNonemptyEdges (by decide) _ heStar
  obtain ⟨p, hp⟩ := (isConnected_iff_exists_isPath.mp hconn).2
    (H'.mem_vertexSet_of_mem_edgeSet he₁ hv₁) (H'.mem_vertexSet_of_mem_edgeSet heStar hz_star)
  obtain ⟨u₁, w, f₁, hf₁, hv_f₁, hu₁_f₁, hvu₁, f₂, hf₂, hu₁_f₂, hw_f₂, hu₁w, hv_not_f₂⟩ :
      ∃ (u₁ w : V) (f₁ : Set V), f₁ ∈ E(H') ∧ v ∈ f₁ ∧ u₁ ∈ f₁ ∧ v ≠ u₁ ∧
        ∃ f₂ ∈ E(H'), u₁ ∈ f₂ ∧ w ∈ f₂ ∧ u₁ ≠ w ∧ v ∉ f₂ := by
    rcases p with _ | @⟨_, u₁, _, f₁, hf₁, hv_f₁, hu₁_f₁, hvu₁, _ |
        @⟨_, w, _, f₂, hf₂, hu₁_f₂, hw_f₂, hu₁w, q'⟩⟩
    · exact (hv_not_star hz_star).elim
    · obtain ⟨w, hw_star, hwu₁, _⟩ := two_uniform_other_mem hu' heStar z hz_star
      exact ⟨z, w, f₁, hf₁, hv_f₁, hu₁_f₁, hvu₁, eStar, heStar, hz_star, hw_star,
        hwu₁.symm, hv_not_star⟩
    · have hnd := hp.1
      simp only [Walk.vertices_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      have hvw : v ≠ w := fun h ↦ hnd.1.2 (h ▸ q'.start_mem_vertices); have hvn : v ∉ f₂ := by
        rw [two_uniform_eq_pair_of_ne hu' hf₂ hu₁_f₂ hw_f₂ hu₁w]; simp [hvu₁, hvw]
      exact ⟨u₁, w, f₁, hf₁, hv_f₁, hu₁_f₁, hvu₁, f₂, hf₂, hu₁_f₂, hw_f₂, hu₁w, hvn⟩
  have hvw : v ≠ w := fun h ↦ hv_not_f₂ (h ▸ hw_f₂)
  obtain ⟨e₀, he₀, hv_e₀, he₀_ne⟩ : ∃ e₀ ∈ E(H'), v ∈ e₀ ∧ e₀ ≠ f₁ :=
    if h1 : e₁ = f₁ then ⟨e₂, he₂, hv₂, h1 ▸ hne₁₂.symm⟩ else ⟨e₁, he₁, hv₁, h1⟩
  obtain ⟨y, _, hy_ne_v, he₀_eq⟩ := two_uniform_other_mem hu' he₀ v hv_e₀
  have hf₁_eq := two_uniform_eq_pair_of_ne hu' hf₁ hv_f₁ hu₁_f₁ hvu₁
  have hf₂_eq := two_uniform_eq_pair_of_ne hu' hf₂ hu₁_f₂ hw_f₂ hu₁w
  have hy_ne_u₁ : y ≠ u₁ := fun h ↦ he₀_ne (by rw [he₀_eq, hf₁_eq, h])
  have he₀'' : ({y, v} : Set V) ∈ E(H') := by rwa [Set.pair_comm, ← he₀_eq]
  have hf₁'' : ({v, u₁} : Set V) ∈ E(H') := hf₁_eq ▸ hf₁
  have hf₂'' : ({u₁, w} : Set V) ∈ E(H') := hf₂_eq ▸ hf₂
  have hy_ne_w : y ≠ w := fun h ↦ bicolored_two_uniform_no_triangle
    (fun e he ↦ (isProperColoring_def H c).mp hc.1 e ((isSubhypergraph_iff.mp hsub).2 he))
    hbi he₀'' hf₁'' (h ▸ hf₂'')
  let G := threeEdgeSub ({y, v} : Set V) {v, u₁} {u₁, w}
  let q : Fin 4 → V := fun | 0 => y | 1 => v | 2 => u₁ | 3 => w
  have hq_inj : Function.Injective q := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [q] at hij
    all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  let f : V(pathGraphFour) → V(G) := fun ⟨i, _⟩ ↦
    ⟨q i, by fin_cases i <;> simp [G, threeEdgeSub, q]⟩
  let eqv := Equiv.ofBijective f
    ⟨fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ Subtype.ext (hq_inj (congrArg Subtype.val hij)), by
      rintro ⟨x, (hx | hx) | hx⟩ <;> rcases hx with rfl | rfl <;>
        first | exact ⟨⟨0, by simp⟩, rfl⟩ | exact ⟨⟨1, by simp⟩, rfl⟩ |
          exact ⟨⟨2, by simp⟩, rfl⟩ | exact ⟨⟨3, by simp⟩, rfl⟩⟩
  have hmap : ∀ a b : Fin 4, mapSet eqv {a, b} = {q a, q b} := fun a b ↦ by
    ext z; simp only [mem_mapSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, eqv, f]
    exact ⟨by rintro ⟨⟨x, _⟩, rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr rfl],
      by rintro (rfl | rfl); exacts [⟨⟨a, by simp⟩, Or.inl rfl, rfl⟩,
        ⟨⟨b, by simp⟩, Or.inr rfl, rfl⟩]⟩
  have hsubG := threeEdgeSub_isSubhypergraph he₀'' hf₁'' hf₂''
  exact hc.2 (hsubG.trans hsub) ⟨pathGraphFour, Set.mem_singleton _, ⟨Iso.symm ⟨eqv, by
    rw [pathGraphFour_edgeSet, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      hmap 0 1, hmap 1 2, hmap 2 3]; rfl⟩⟩⟩
    (subhypergraph_bicolored hc.1 hsub hbi hsubG ⟨{y, v}, Or.inl rfl⟩)
/-- For every `d ≥ 1`, `maxStarChromaticNumber 2 d ≤ generalUpperBound 2 3 4 d`. -/
theorem maxStarChromaticNumber_two_le {d : ℕ} (hd : 1 ≤ d) :
    maxStarChromaticNumber 2 d ≤ generalUpperBound 2 3 4 d :=
  maxStarChromaticNumber_le_of_family (by decide) hd ⟨pathGraphFour, Set.mem_singleton _⟩
    (by rintro _ rfl; exact isConnected_pathGraphFour)
    (by rintro _ rfl; exact isUniform_pathGraphFour) (by decide) (by rintro _ rfl; simp)
    (by decide) (by rintro _ rfl; simp)
    (fun _ _ _ hu hc ↦ (isStarColoring_iff_isFamilyColoring_singleton_pathGraphFour hu).mpr hc)
/-- Asymptotic Fertin et al. bound: $\chi_s^2(d) = O(d^{3/2})$ as $d \to \infty$. -/
theorem maxStarChromaticNumber_two_isBigO :
    (fun d : ℕ ↦ (maxStarChromaticNumber 2 d : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (3 / 2 : ℝ)) := by
  let C : ℝ := ((2 : ℝ) ^ 13 * 3 ^ 3) ^ (1 / 2 : ℝ) + 1
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpow_ge : (1 : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hd) (by norm_num)
  have hle : (maxStarChromaticNumber 2 d : ℝ) ≤ _ :=
    (Nat.cast_le.mpr (maxStarChromaticNumber_two_le hd)).trans_eq
      (congrArg (Nat.cast : ℕ → ℝ) (generalUpperBound_def 2 3 4 d))
  have hB : ((2 : ℝ) ^ (3 * 4 - 2) * ((3 : ℕ) : ℝ) ^ min 3 (4 - 1) * ((2 * d : ℕ) : ℝ) ^ 3) ^
      ((1 : ℝ) / (((4 : ℕ) : ℝ) - 2)) =
      ((2 : ℝ) ^ 13 * 3 ^ 3) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (2 : ℝ) ^ (3 * 4 - 2) * ((3 : ℕ) : ℝ) ^ min 3 (4 - 1) * ((2 * d : ℕ) : ℝ) ^ 3 =
        ((2 : ℝ) ^ 13 * 3 ^ 3) * ((d : ℝ) ^ (3 : ℕ)) := by
      simp only [show min 3 (4 - 1) = 3 from rfl]; push_cast; ring
    rw [h1, show (1 : ℝ) / (((4 : ℕ) : ℝ) - 2) = 1 / 2 by norm_num,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (d : ℝ) 3,
      ← Real.rpow_mul hd_pos.le]; norm_num
  rw [hB] at hle; have hceil := (Nat.ceil_lt_add_one (a := ((2 : ℝ) ^ 13 * 3 ^ 3) ^ (1 / 2 : ℝ) *
    (d : ℝ) ^ (3 / 2 : ℝ)) (by positivity)).le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
  exact (hle.trans hceil).trans (by dsimp [C]; nlinarith)
/-! ### 3. Linear hypergraphs (`H.IsLinear`) -/
/-- The family of connected `r`-uniform linear non-star hypergraphs on `Fin (3 * r)` with `3`
hyperedges and order at least `3 * r - 3`. -/
def linearNonStarFamily (r : ℕ) : Set (Hypergraph (Fin (3 * r))) :=
  {F | F.IsConnected ∧ F.IsUniform r ∧ F.IsLinear ∧ F.size = 3 ∧ 3 * r - 3 ≤ F.order ∧ ¬ IsStar F}
lemma linearNonStarFamily_def (r : ℕ) : linearNonStarFamily r = {F | F.IsConnected ∧
    F.IsUniform r ∧ F.IsLinear ∧ F.size = 3 ∧ 3 * r - 3 ≤ F.order ∧ ¬ IsStar F} := (rfl)
theorem mem_linearNonStarFamily_iff {r : ℕ} {F : Hypergraph (Fin (3 * r))} :
    F ∈ linearNonStarFamily r ↔ F.IsConnected ∧ F.IsUniform r ∧ F.IsLinear ∧
      F.size = 3 ∧ 3 * r - 3 ≤ F.order ∧ ¬ IsStar F := Iff.rfl
/-- For `2 ≤ r`, `linearNonStarFamily r` is nonempty (witnessed by the `3`-edge linear path). -/
theorem nonempty_linearNonStarFamily {r : ℕ} (hr : 2 ≤ r) : (linearNonStarFamily r).Nonempty := by
  let E₁ : Set (Fin (3 * r)) := {i | 0 ≤ i.val ∧ i.val < r}
  let E₂ : Set (Fin (3 * r)) := {i | r - 1 ≤ i.val ∧ i.val < 2 * r - 1}
  let E₃ : Set (Fin (3 * r)) := {i | 2 * r - 2 ≤ i.val ∧ i.val < 3 * r - 2}
  let L := threeEdgeSub E₁ E₂ E₃
  have hne : ∀ {x : Fin (3 * r)} {S T : Set (Fin (3 * r))}, x ∈ S → x ∉ T → S ≠ T :=
    fun hS hT heq ↦ hT (heq ▸ hS)
  have hne12 : E₁ ≠ E₂ := hne (x := ⟨0, by omega⟩) (by simp [E₁]; omega) (by simp [E₂]; omega)
  have hne13 : E₁ ≠ E₃ := hne (x := ⟨0, by omega⟩) (by simp [E₁]; omega) (by simp [E₃]; omega)
  have hne23 : E₂ ≠ E₃ := hne (x := ⟨r - 1, by omega⟩) (by simp [E₂]; omega) (by simp [E₃]; omega)
  let v₀ : Fin (3 * r) := ⟨r - 1, by omega⟩; let v₁ : Fin (3 * r) := ⟨2 * r - 2, by omega⟩
  have hv₀ : v₀ ∈ E₁ ∧ v₀ ∈ E₂ := ⟨by simp [v₀, E₁]; omega, by simp [v₀, E₂]; omega⟩
  have hv₁ : v₁ ∈ E₂ ∧ v₁ ∈ E₃ := ⟨by simp [v₁, E₂]; omega, by simp [v₁, E₃]; omega⟩
  have hfrom : ∀ u ∈ V(L), L.VertReachable v₀ u := fun u hu ↦ by
    rcases hu with (hu | hu) | hu; exacts [VertReachable.of_mem_edgeSet (Or.inl rfl) hv₀.1 hu,
      VertReachable.of_mem_edgeSet (Or.inr (Or.inl rfl)) hv₀.2 hu,
      (VertReachable.of_mem_edgeSet (Or.inr (Or.inl rfl)) hv₀.2 hv₁.1).trans
        (VertReachable.of_mem_edgeSet (Or.inr (Or.inr rfl)) hv₁.2 hu)]
  have hlinL : L.IsLinear := by
    rw [isLinear_def]; rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hne'
    all_goals first | exact (hne' rfl).elim |
      (intro x hx y hy; simp only [E₁, E₂, E₃, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy;
        ext; omega)
  have hV_eq : V(L) = {i : Fin (3 * r) | 0 ≤ i.val ∧ i.val < 3 * r - 2} := by
    ext i; simp only [L, threeEdgeSub, Set.mem_union, Set.mem_ofPred_eq, E₁, E₂, E₃]; omega
  have hnotL : ¬ IsStar L := by
    rw [isStar_def]; rintro ⟨-, -, -, ⟨x, hx⟩⟩; have h1 := Set.mem_iInter₂.mp hx E₁ (Or.inl rfl)
    have h3 := Set.mem_iInter₂.mp hx E₃ (Or.inr (Or.inr rfl))
    simp only [E₁, E₃, Set.mem_ofPred_eq] at h1 h3; omega
  exact ⟨L, ⟨⟨v₀, Or.inl (Or.inl hv₀.1)⟩, fun u hu v hv ↦ (hfrom u hu).symm.trans (hfrom v hv)⟩,
    by rintro _ (rfl | rfl | rfl) <;>
      exact ⟨Set.toFinite _, by rw [ncard_fin_Ico (by omega) (by omega)]; omega⟩, hlinL,
    by rw [size_def, show E(L) = {E₁, E₂, E₃} from rfl,
      Set.ncard_insert_of_notMem (by simp [hne12, hne13]), Set.ncard_pair hne23],
    by rw [order_def, hV_eq, ncard_fin_Ico (by omega) (by omega)]; omega, hnotL⟩
private lemma threeEdgeSub_order_ge_linear {V : Type*} {H' : Hypergraph V} {r : ℕ}
    (hu' : H'.IsUniform r) (hlin' : H'.IsLinear) {g f₁ f₂ : Set V}
    (hg : g ∈ E(H')) (hf₁ : f₁ ∈ E(H')) (hf₂ : f₂ ∈ E(H'))
    (hgf₁ : g ≠ f₁) (hgf₂ : g ≠ f₂) (hf₁₂ : f₁ ≠ f₂) :
    3 * r - 3 ≤ (threeEdgeSub g f₁ f₂).order := by
  have hfg := hu'.finite_of_mem hg; have hf1 := hu'.finite_of_mem hf₁
  have hf2 := hu'.finite_of_mem hf₂; have h12 := Set.ncard_union_add_ncard_inter g f₁ hfg hf1
  have h123 := Set.ncard_union_add_ncard_inter (g ∪ f₁) f₂ (hfg.union hf1) hf2
  have hs1 := (Set.ncard_le_one (hfg.inter_of_left f₁)).mpr (hlin'.inter_subsingleton hg hf₁ hgf₁)
  have hs2 := (Set.ncard_le_one (hfg.inter_of_left f₂)).mpr (hlin'.inter_subsingleton hg hf₂ hgf₂)
  have hs3 := (Set.ncard_le_one (hf1.inter_of_left f₂)).mpr (hlin'.inter_subsingleton hf₁ hf₂ hf₁₂)
  have hinter : ((g ∪ f₁) ∩ f₂).ncard ≤ 2 :=
    Set.union_inter_distrib_right g f₁ f₂ ▸ (Set.ncard_union_le (g ∩ f₂) (f₁ ∩ f₂)).trans (by omega)
  rw [hu'.ncard_eq hg, hu'.ncard_eq hf₁] at h12; rw [hu'.ncard_eq hf₂] at h123; rw [order_def]
  change 3 * r - 3 ≤ (g ∪ f₁ ∪ f₂).ncard; omega
/-- For any `r`-uniform linear hypergraph `H` (`2 ≤ r`) and coloring `c`, `c` is a star coloring of
`H` if and only if `c` is a `(linearNonStarFamily r)`-coloring of `H`. -/
theorem isStarColoring_iff_isFamilyColoring_linearNonStarFamily {V C : Type*} {r : ℕ}
    {H : Hypergraph V} (hr : 2 ≤ r) (hu : H.IsUniform r) (hlin : H.IsLinear) {c : V → C} :
    IsStarColoring H c ↔ IsFamilyColoring H (linearNonStarFamily r) c := by
  refine ⟨isFamilyColoring_of_isStarColoring (fun F hF ↦
    ⟨hF.1, by rw [hF.2.2.2.1]; decide, hF.2.2.2.2.2⟩), fun hc ↦ ?_⟩
  rw [isStarColoring_def]
  refine ⟨(isFamilyColoring_def H _ c).mp hc |>.1, fun H' hsub hconn hsize hbi ↦ ?_⟩; by_contra hnot
  have hu' := subhypergraph_isUniform hsub hu
  have hlin' : H'.IsLinear := isLinear_def.mpr fun _ ha _ hb ↦ hlin.inter_subsingleton
    ((isSubhypergraph_iff.mp hsub).2 ha) ((isSubhypergraph_iff.mp hsub).2 hb)
  obtain ⟨hEfin, hVeq⟩ := isConnected_sUnion (by omega) hconn hu' hsize
  obtain ⟨e₁, he₁, e₂, he₂, hne₁₂, ⟨v, hv₁, hv₂⟩⟩ :=
    exists_intersecting_distinct_edges (by omega) hconn hu' hsize
  obtain ⟨eStar, heStar, hv_not⟩ : ∃ e ∈ E(H'), v ∉ e := by
    by_contra! hall; exact hnot (isStar_iff.mpr ⟨hsize, hEfin, hVeq, ⟨v, Set.mem_iInter₂.mpr hall⟩⟩)
  obtain ⟨z, hz_star⟩ := hu'.hasNonemptyEdges (by omega) _ heStar
  obtain ⟨p, -⟩ := (isConnected_iff_exists_isPath.mp hconn).2
    (H'.mem_vertexSet_of_mem_edgeSet he₁ hv₁) (H'.mem_vertexSet_of_mem_edgeSet heStar hz_star)
  obtain ⟨f₁, hf₁, f₂, hf₂, hvf₁, hvnf₂, hf₁₂_int⟩ :=
    walk_escape_edge heStar hv_not hz_star p he₁ hv₁ hv₁
  obtain ⟨g, hg, hvg, hgf₁⟩ : ∃ g ∈ E(H'), v ∈ g ∧ g ≠ f₁ :=
    if h : e₁ = f₁ then ⟨e₂, he₂, hv₂, h ▸ hne₁₂.symm⟩ else ⟨e₁, he₁, hv₁, h⟩
  have hgf₂ : g ≠ f₂ := fun h ↦ hvnf₂ (h ▸ hvg); have hf₁₂ : f₁ ≠ f₂ := fun h ↦ hvnf₂ (h ▸ hvf₁)
  have hGnot : ¬ IsStar (threeEdgeSub g f₁ f₂) := by
    rw [isStar_def]; rintro ⟨-, -, -, ⟨w, hw⟩⟩
    exact hvnf₂ ((hlin'.inter_subsingleton hg hf₁ hgf₁
      ⟨Set.mem_iInter₂.mp hw g (Or.inl rfl), Set.mem_iInter₂.mp hw f₁ (Or.inr (Or.inl rfl))⟩
      ⟨hvg, hvf₁⟩) ▸ Set.mem_iInter₂.mp hw f₂ (Or.inr (Or.inr rfl)))
  exact not_bicolored_threeEdgeSub_mem_family hc hsub hu' hbi hg hf₁ hf₂ hgf₁ hgf₂ hf₁₂
    ⟨v, hvg, hvf₁⟩ hf₁₂_int fun φ hc' hu'' hs' ho' ↦ ⟨hc', hu'',
      iso_isLinear φ (isLinear_def.mpr fun _ ha' _ hb' ↦
        have hs := (isSubhypergraph_iff.mp (threeEdgeSub_isSubhypergraph hg hf₁ hf₂)).2
        hlin'.inter_subsingleton (hs ha') (hs hb')),
      hs', ho' ▸ threeEdgeSub_order_ge_linear hu' hlin' hg hf₁ hf₂ hgf₁ hgf₂ hf₁₂,
      fun h ↦ hGnot (iso_isStar φ.symm h)⟩
/-- For `2 ≤ r`, `1 ≤ d`, and any finite `r`-uniform linear hypergraph `H` with `H.maxDegree ≤ d`,
`starChromaticNumber H ≤ generalUpperBound r 3 (3 * r - 3) d`. -/
theorem starChromaticNumber_le_of_isLinear {V : Type*} {r d : ℕ} {H : Hypergraph V}
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hlin : H.IsLinear) (hV : V(H).Finite) (hu : H.IsUniform r)
    (hdeg : H.maxDegree ≤ d) : starChromaticNumber H ≤ generalUpperBound r 3 (3 * r - 3) d := by
  obtain ⟨c, hlt, hc⟩ := (isKFamilyColorable_def H (linearNonStarFamily r) _).mp
    (isKFamilyColorable_generalUpperBound_of_isUniform hr hd hV hu hdeg
      (nonempty_linearNonStarFamily hr) (fun _ h ↦ h.1) (fun _ h ↦ h.2.1) (by decide)
      (fun _ h ↦ h.2.2.2.1.le) (by omega) (fun _ h ↦ h.2.2.2.2.1))
  exact starChromaticNumber_le ((isKStarColorable_def H _).mpr
    ⟨c, hlt, (isStarColoring_iff_isFamilyColoring_linearNonStarFamily hr hu hlin).mpr hc⟩)
/-- Closed-form radical upper bound on the star chromatic number of a finite `r`-uniform linear
hypergraph `H` of maximum degree at most `d`: for `3 ≤ r` and `1 ≤ d`,
`starChromaticNumber H ≤ ⌈(2 ^ (9 * r - 11) * 3 ^ 3 * (r * d) ^ 3) ^ (1 / (3 * r - 5))⌉₊`. -/
theorem starChromaticNumber_le_ceil_of_isLinear {V : Type*} {r d : ℕ} {H : Hypergraph V}
    (hr : 3 ≤ r) (hd : 1 ≤ d) (hlin : H.IsLinear) (hV : V(H).Finite) (hu : H.IsUniform r)
    (hdeg : H.maxDegree ≤ d) :
    starChromaticNumber H ≤ Nat.ceil (((2 : ℝ) ^ (9 * r - 11) * 3 ^ 3 *
      ((r * d : ℕ) : ℝ) ^ 3) ^ ((1 : ℝ) / (3 * (r : ℝ) - 5))) := by
  refine (starChromaticNumber_le_of_isLinear (by omega) hd hlin hV hu hdeg).trans_eq ?_
  rw [generalUpperBound_def, show 3 * (3 * r - 3) - 2 = 9 * r - 11 by omega,
    show min 3 ((3 * r - 3) - 1) = 3 by omega,
    show ((3 * r - 3 : ℕ) : ℝ) - 2 = 3 * (r : ℝ) - 5 by
      rw [Nat.cast_sub (by omega : 3 ≤ 3 * r), Nat.cast_mul]; norm_num; ring]
  push_cast; ring_nf
/-- For `1 ≤ r` and any finite `r`-uniform hypergraph `H` with `H.maxDegree = 0`, `H` has no
hyperedges and `starChromaticNumber H ≤ 1`. -/
theorem starChromaticNumber_le_one_of_maxDegree_zero {V : Type*} {r : ℕ} {H : Hypergraph V}
    (hr : 1 ≤ r) (hV : V(H).Finite) (hu : H.IsUniform r) (hdeg : H.maxDegree = 0) :
    starChromaticNumber H ≤ 1 := by
  have hE : E(H) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    obtain ⟨v, hv⟩ := hu.hasNonemptyEdges hr e he
    have hdeg0 := (H.degree_le_maxDegree hV (H.mem_vertexSet_of_mem_edgeSet he hv)).trans_eq hdeg
    exact ((H.degree_eq_zero_iff_isIsolated ((H.finite_edgeSet_of_finite_vertexSet hV).subset
      (H.incEdges_subset_edgeSet v))).mp (by omega)) e he hv
  refine starChromaticNumber_le ((isKStarColorable_def H 1).mpr ⟨fun _ ↦ 0,
    fun _ _ ↦ Nat.zero_lt_one, (isStarColoring_def H _).mpr ⟨fun e he ↦ (hE ▸ he).elim, ?_⟩⟩)
  intro H' hsub _ hsize _
  have hE' : E(H') = ∅ := Set.subset_empty_iff.mp ((isSubhypergraph_iff.mp hsub).2.trans_eq hE)
  rw [size_def, hE', Set.ncard_empty] at hsize; omega
/-! ### 4. Corollary 3: general star coloring upper bound -/
/-- The family of connected `r`-uniform `3`-edge non-sunflower hypergraphs on `Fin (3 * r)` of
order at least `r + 1`. -/
def nonSunflowerThreeFamily (r : ℕ) : Set (Hypergraph (Fin (3 * r))) :=
  {F | F.IsConnected ∧ F.IsUniform r ∧ F.size = 3 ∧ r + 1 ≤ F.order ∧ ¬ IsSunflower F}
lemma nonSunflowerThreeFamily_def (r : ℕ) : nonSunflowerThreeFamily r = {F | F.IsConnected ∧
    F.IsUniform r ∧ F.size = 3 ∧ r + 1 ≤ F.order ∧ ¬ IsSunflower F} := (rfl)
theorem mem_nonSunflowerThreeFamily_iff {r : ℕ} {F : Hypergraph (Fin (3 * r))} :
    F ∈ nonSunflowerThreeFamily r ↔
      F.IsConnected ∧ F.IsUniform r ∧ F.size = 3 ∧ r + 1 ≤ F.order ∧ ¬ IsSunflower F := Iff.rfl
/-- For `3 ≤ r`, `nonSunflowerThreeFamily r` is nonempty (witnessed by `balancedTriangle r`). -/
theorem nonempty_nonSunflowerThreeFamily {r : ℕ} (hr : 3 ≤ r) :
    (nonSunflowerThreeFamily r).Nonempty := by
  obtain ⟨F, ⟨φ⟩⟩ := balancedTriangle_iso_fin hr
  exact ⟨F, φ.isConnected (isConnected_balancedTriangle (by omega)),
    φ.isUniform (isUniform_balancedTriangle (by omega)),
    φ.size_eq.symm.trans (balancedTriangle_size (by omega)),
    by rw [← φ.order_eq, balancedTriangle_order]; omega, fun h ↦
      ((isBalancedTriangle_balancedTriangle (by omega)).isCycleOfLength_three
        (by omega)).not_isStar (iso_isSunflower φ.symm h).isStar⟩
private lemma exists_lineGraphWalk_of_walk {V : Type*} {H' : Hypergraph V} :
    ∀ {x y : V}, H'.Walk x y → ∀ {a b : E(H')}, x ∈ a.1 → y ∈ b.1 →
      Nonempty (H'.lineGraph.Walk a b)
  | x, _, .nil _, a, b, hxa, hxb =>
    if hab : a = b then ⟨hab ▸ .nil⟩ else ⟨.cons (lineGraph_adj.mpr ⟨hab, x, hxa, hxb⟩) .nil⟩
  | x, _, .cons e he hxe hye _ q, a, b, hxa, hyb => by
    obtain ⟨w⟩ := exists_lineGraphWalk_of_walk q (a := ⟨e, he⟩) (b := b) hye hyb
    exact if hae : a = ⟨e, he⟩ then ⟨hae ▸ w⟩ else ⟨.cons (lineGraph_adj.mpr ⟨hae, x, hxa, hxe⟩) w⟩
private lemma shortest_lineGraph_triple {V : Type*} {H' : Hypergraph V} {a b : E(H')}
    (hreach : H'.lineGraph.Reachable a b) (hne : a ≠ b) (hnadj : ¬ H'.lineGraph.Adj a b) :
    ∃ e₁ e₂ : E(H'), a ≠ e₁ ∧ e₁ ≠ e₂ ∧ a ≠ e₂ ∧
      H'.lineGraph.Adj a e₁ ∧ H'.lineGraph.Adj e₁ e₂ ∧ ¬ H'.lineGraph.Adj a e₂ := by
  obtain ⟨w₀⟩ := hreach; obtain ⟨w, hw⟩ := Nat.sInf_mem
    (s := {l | ∃ w : H'.lineGraph.Walk a b, w.length = l}) ⟨w₀.length, w₀, rfl⟩
  have hmin : ∀ w' : H'.lineGraph.Walk a b, w.length ≤ w'.length :=
    fun w' ↦ hw ▸ Nat.sInf_le ⟨w', rfl⟩
  rcases w with _ | ⟨hadj01, _ | ⟨hadj12, q'⟩⟩; · exact (hne rfl).elim
  · exact (hnadj hadj01).elim
  · rename_i e₁ e₂; refine ⟨e₁, e₂, hadj01.ne, hadj12.ne, fun h ↦ ?_, hadj01, hadj12, fun h02 ↦ ?_⟩
    · subst h; have hle := hmin q'; simp only [SimpleGraph.Walk.length_cons] at hle; omega
    · have hle := hmin (.cons h02 q'); simp only [SimpleGraph.Walk.length_cons] at hle; omega
private lemma exists_three_edge_nonSunflower_of_not_isStar {V : Type*} {H' : Hypergraph V} {r : ℕ}
    (hr : 3 ≤ r) (hconn : H'.IsConnected) (hu' : H'.IsUniform r) (hsize : 2 ≤ H'.size)
    (hnot : ¬ IsStar H') : ∃ E₁ ∈ E(H'), ∃ E₂ ∈ E(H'), ∃ E₃ ∈ E(H'), E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧
      (E₁ ∩ E₂).Nonempty ∧ (E₂ ∩ E₃).Nonempty ∧ ¬ IsSunflower (threeEdgeSub E₁ E₂ E₃) := by
  obtain ⟨hEfin, hVeq⟩ := isConnected_sUnion (by omega) hconn hu' hsize
  by_cases hdisj : ∃ a ∈ E(H'), ∃ b ∈ E(H'), Disjoint a b
  · obtain ⟨a, ha, b, hb, hab_disj⟩ := hdisj
    obtain ⟨x, hx⟩ := hu'.hasNonemptyEdges (by omega) a ha
    obtain ⟨y, hy⟩ := hu'.hasNonemptyEdges (by omega) b hb
    obtain ⟨p, -⟩ := (isConnected_iff_exists_isPath.mp hconn).2
      (H'.mem_vertexSet_of_mem_edgeSet ha hx) (H'.mem_vertexSet_of_mem_edgeSet hb hy)
    have hne : (⟨a, ha⟩ : E(H')) ≠ ⟨b, hb⟩ := fun h ↦ by
      have hab_eq : a = b := congrArg Subtype.val h
      exact hab_disj.notMem_of_mem_left (hab_eq.symm ▸ hy) hy
    have hnadj : ¬ H'.lineGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun hadj ↦
      let ⟨_, hza, hzb⟩ := (lineGraph_adj.mp hadj).2; hab_disj.notMem_of_mem_left hza hzb
    obtain ⟨e₁, e₂, h01, h12, h02, hadj01, hadj12, hn02⟩ := shortest_lineGraph_triple
      (exists_lineGraphWalk_of_walk p hx hy (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)) hne hnadj
    refine ⟨a, ha, e₁.1, e₁.2, e₂.1, e₂.2, fun h ↦ h01 (Subtype.ext h),
      fun h ↦ h02 (Subtype.ext h), fun h ↦ h12 (Subtype.ext h),
      (lineGraph_adj.mp hadj01).2, (lineGraph_adj.mp hadj12).2, fun hsun ↦ ?_⟩
    obtain ⟨-, -, -, C, ⟨z, hzC⟩, hcore⟩ := isSunflower_iff.mp hsun
    have hz : z ∈ e₂.1 ∩ a := ((PaperLib.Sunflower.isSunflowerWithCore_iff.mp hcore)
      (Or.inr (Or.inr rfl)) (Or.inl rfl) fun h ↦ h02 (Subtype.ext h.symm)) ▸ hzC
    exact hn02 (lineGraph_adj.mpr ⟨h02, ⟨z, hz.2, hz.1⟩⟩)
  · push Not at hdisj; have hall : ∀ x ∈ E(H'), ∀ y ∈ E(H'), (x ∩ y).Nonempty :=
      fun x hx y hy ↦ Set.not_disjoint_iff_nonempty_inter.mp (hdisj x hx y hy)
    obtain ⟨e₁, he₁, e₂, he₂, hne₁₂⟩ := (Set.one_lt_ncard hEfin).mp (by rw [← size_def]; omega)
    let C := e₁ ∩ e₂
    have hnot_core : ¬ PaperLib.Sunflower.IsSunflowerWithCore C E(H') := fun hsun ↦ hnot
      (IsSunflower.isStar (isSunflower_iff.mpr ⟨hsize, hEfin, hVeq, C, hall e₁ he₁ e₂ he₂, hsun⟩))
    rw [PaperLib.Sunflower.isSunflowerWithCore_iff] at hnot_core; push Not at hnot_core
    obtain ⟨a, ha, b, hb, hab, hCab⟩ := hnot_core; dsimp [C] at hCab
    have htri : ∀ {X Y Z : Set V}, X ∈ E(H') → Y ∈ E(H') → Z ∈ E(H') →
        X ≠ Y → X ≠ Z → Y ≠ Z → X ∩ Y ≠ Y ∩ Z →
        ∃ E₁ ∈ E(H'), ∃ E₂ ∈ E(H'), ∃ E₃ ∈ E(H'), E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧
          (E₁ ∩ E₂).Nonempty ∧ (E₂ ∩ E₃).Nonempty ∧ ¬ IsSunflower (threeEdgeSub E₁ E₂ E₃) :=
      fun {X Y Z} hX hY hZ hXY hXZ hYZ hneq ↦ ⟨X, hX, Y, hY, Z, hZ, hXY, hXZ, hYZ, hall X hX Y hY,
        hall Y hY Z hZ, fun hsun ↦ by
          obtain ⟨-, -, -, C', -, hcore⟩ := isSunflower_iff.mp hsun
          exact hneq (((PaperLib.Sunflower.isSunflowerWithCore_iff.mp hcore) (Or.inl rfl)
            (Or.inr (Or.inl rfl)) hXY).trans ((PaperLib.Sunflower.isSunflowerWithCore_iff.mp hcore)
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hYZ).symm)⟩
    have hstep : ∀ {u v : Set V}, u ∈ E(H') → v ∈ E(H') → u ≠ v → u ≠ e₁ → u ≠ e₂ →
        u ∩ v ≠ e₁ ∩ e₂ → _ := fun {u v} hu hv huv hu1 hu2 huv_cap ↦
      by_cases (fun h1u : e₁ ∩ u = e₁ ∩ e₂ ↦ htri he₁ hu hv hu1.symm
          (fun h ↦ huv_cap (by rw [h.symm, Set.inter_comm, h1u])) huv
          (by rw [h1u]; exact huv_cap.symm))
        (fun h1u ↦ htri he₂ he₁ hu hne₁₂.symm hu2.symm hu1.symm
          (by rw [Set.inter_comm e₂ e₁]; exact Ne.symm h1u))
    exact by_cases (fun ha1 : a = e₁ ↦ hstep hb ha hab.symm (by rw [ha1] at hab; exact hab.symm)
        (fun h ↦ hCab (by rw [ha1, h])) (by rwa [Set.inter_comm]))
      (fun ha1 ↦ by_cases (fun ha2 : a = e₂ ↦ hstep hb ha hab.symm
        (fun h ↦ hCab (by rw [ha2, h, Set.inter_comm])) (by rw [ha2] at hab; exact hab.symm)
        (by rwa [Set.inter_comm])) (fun ha2 ↦ hstep ha hb hab ha1 ha2 hCab))
/-- For `r ≥ 3`, any `(nonSunflowerThreeFamily r)`-coloring of an `r`-uniform hypergraph `H` is a
star coloring of `H`. -/
theorem isStarColoring_of_isFamilyColoring_nonSunflowerThreeFamily {V C : Type*} {r : ℕ}
    {H : Hypergraph V} (hr : 3 ≤ r) (hu : H.IsUniform r) {c : V → C}
    (hc : IsFamilyColoring H (nonSunflowerThreeFamily r) c) : IsStarColoring H c := by
  rw [isStarColoring_def]
  refine ⟨(isFamilyColoring_def H _ c).mp hc |>.1, fun H' hsub hconn hsize hbi ↦ ?_⟩; by_contra hnot
  have hu' := subhypergraph_isUniform hsub hu
  obtain ⟨E₁, h₁, E₂, h₂, E₃, h₃, h₁₂, h₁₃, h₂₃, hint₁₂, hint₂₃, hnotSun⟩ :=
    exists_three_edge_nonSunflower_of_not_isStar hr hconn hu' hsize hnot
  obtain ⟨x, hx₂, hx₁⟩ := Set.not_subset.mp fun hs ↦ h₁₂ (Set.eq_of_subset_of_ncard_le hs
    (by rw [hu'.ncard_eq h₁, hu'.ncard_eq h₂]) (hu'.finite_of_mem h₁)).symm
  have hord : r + 1 ≤ (threeEdgeSub E₁ E₂ E₃).order := by
    have hle := Set.ncard_le_ncard (Set.insert_subset (Or.inl (Or.inr hx₂))
        (Set.subset_union_left.trans Set.subset_union_left) :
        insert x E₁ ⊆ V(threeEdgeSub E₁ E₂ E₃))
      (((hu'.finite_of_mem h₁).union (hu'.finite_of_mem h₂)).union (hu'.finite_of_mem h₃))
    rwa [Set.ncard_insert_of_notMem hx₁ (hu'.finite_of_mem h₁), hu'.ncard_eq h₁, ← order_def] at hle
  exact not_bicolored_threeEdgeSub_mem_family hc hsub hu' hbi h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hint₁₂ hint₂₃
    fun φ hc' hu'' hs' ho' ↦
      ⟨hc', hu'', hs', ho' ▸ hord, fun h ↦ hnotSun (iso_isSunflower φ.symm h)⟩
/-- For `3 ≤ r` and `1 ≤ d`, `maxStarChromaticNumber r d ≤ generalUpperBound r 3 (r + 1) d`. -/
theorem maxStarChromaticNumber_le_generalUpperBound {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) :
    maxStarChromaticNumber r d ≤ generalUpperBound r 3 (r + 1) d :=
  maxStarChromaticNumber_le_of_family (by omega) hd (nonempty_nonSunflowerThreeFamily hr)
    (fun _ h ↦ h.1) (fun _ h ↦ h.2.1) (by decide) (fun _ h ↦ h.2.2.1.le) le_rfl
    (fun _ h ↦ h.2.2.2.1) fun _ _ _ hu ↦
      isStarColoring_of_isFamilyColoring_nonSunflowerThreeFamily hr hu
/-- Upper bound on the extremal star chromatic number: for `3 ≤ r` and `1 ≤ d`,
$$\chi_s^r(d) \le \lceil (2^{3r + 1} 3^3 (rd)^3)^{1 / (r - 1)} \rceil.$$ -/
theorem maxStarChromaticNumber_le {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) :
    maxStarChromaticNumber r d ≤ Nat.ceil (((2 : ℝ) ^ (3 * r + 1) * 3 ^ 3 *
      ((r * d : ℕ) : ℝ) ^ 3) ^ ((1 : ℝ) / ((r : ℝ) - 1))) := by
  refine (maxStarChromaticNumber_le_generalUpperBound hr hd).trans_eq ?_
  rw [generalUpperBound_def, show 3 * (r + 1) - 2 = 3 * r + 1 by omega,
    show min 3 ((r + 1) - 1) = 3 by omega]; push_cast; ring_nf
/-! ### 5. Acyclic coloring upper bound -/
/-- The family of connected `r`-uniform `3`-edge hypergraphs on `Fin (3 * r)` with empty triple
intersection and order at least `(3 * r + 1) / 2`. -/
def cycleTripleFamily (r : ℕ) : Set (Hypergraph (Fin (3 * r))) :=
  {F | F.IsConnected ∧ F.IsUniform r ∧ F.size = 3 ∧ (3 * r + 1) / 2 ≤ F.order ∧ (⋂ e ∈ E(F), e) = ∅}
lemma cycleTripleFamily_def (r : ℕ) : cycleTripleFamily r = {F | F.IsConnected ∧
    F.IsUniform r ∧ F.size = 3 ∧ (3 * r + 1) / 2 ≤ F.order ∧ (⋂ e ∈ E(F), e) = ∅} := (rfl)
theorem mem_cycleTripleFamily_iff {r : ℕ} {F : Hypergraph (Fin (3 * r))} :
    F ∈ cycleTripleFamily r ↔ F.IsConnected ∧ F.IsUniform r ∧ F.size = 3 ∧
      (3 * r + 1) / 2 ≤ F.order ∧ (⋂ e ∈ E(F), e) = ∅ := Iff.rfl
/-- For `3 ≤ r`, `cycleTripleFamily r` is nonempty (witnessed by `balancedTriangle r`). -/
theorem nonempty_cycleTripleFamily {r : ℕ} (hr : 3 ≤ r) : (cycleTripleFamily r).Nonempty := by
  obtain ⟨F, ⟨φ⟩⟩ := balancedTriangle_iso_fin hr
  obtain ⟨E₁, E₂, E₃, -, -, -, -, -, -, -, -, -, -, hE, hcap, -⟩ :=
    isBalancedTriangle_iff.mp (isBalancedTriangle_balancedTriangle (by omega : 2 ≤ r))
  refine ⟨F, φ.isConnected (isConnected_balancedTriangle (by omega)),
    φ.isUniform (isUniform_balancedTriangle (by omega)),
    φ.size_eq.symm.trans (balancedTriangle_size (by omega)),
    by rw [← φ.order_eq, balancedTriangle_order],
    iso_iInter_eq_empty φ ⟨E₁, hE ▸ Or.inl rfl⟩ (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)⟩
  have hm : x ∈ E₁ ∩ E₂ ∩ E₃ := ⟨⟨Set.mem_iInter₂.mp hx E₁ (hE ▸ Or.inl rfl),
    Set.mem_iInter₂.mp hx E₂ (hE ▸ Or.inr (Or.inl rfl))⟩,
    Set.mem_iInter₂.mp hx E₃ (hE ▸ Or.inr (Or.inr rfl))⟩
  rwa [hcap] at hm
private lemma threeEdgeSub_order_ge_of_iInter_empty {V : Type*} {H' : Hypergraph V} {r : ℕ}
    (hu' : H'.IsUniform r) {E₁ E₂ E₃ : Set V} (h₁ : E₁ ∈ E(H')) (h₂ : E₂ ∈ E(H')) (h₃ : E₃ ∈ E(H'))
    (hcap : E₁ ∩ E₂ ∩ E₃ = ∅) : (3 * r + 1) / 2 ≤ (threeEdgeSub E₁ E₂ E₃).order := by
  have hf1 := hu'.finite_of_mem h₁; have hf2 := hu'.finite_of_mem h₂
  have hf3 := hu'.finite_of_mem h₃
  have hAB : Disjoint (E₁ ∩ E₂) (E₁ ∩ E₃) := Set.disjoint_left.mpr fun x ha hb ↦ by
    have : x ∈ E₁ ∩ E₂ ∩ E₃ := ⟨ha, hb.2⟩; rwa [hcap] at this
  have hAC : Disjoint (E₁ ∩ E₂) (E₂ ∩ E₃) := Set.disjoint_left.mpr fun x ha hc ↦ by
    have : x ∈ E₁ ∩ E₂ ∩ E₃ := ⟨ha, hc.2⟩; rwa [hcap] at this
  have hBC : Disjoint (E₁ ∩ E₃) (E₂ ∩ E₃) := Set.disjoint_left.mpr fun x hb hc ↦ by
    have : x ∈ E₁ ∩ E₂ ∩ E₃ := ⟨⟨hb.1, hc.1⟩, hb.2⟩; rwa [hcap] at this
  have hcard : ((E₁ ∩ E₂) ∪ (E₁ ∩ E₃) ∪ (E₂ ∩ E₃)).ncard =
      (E₁ ∩ E₂).ncard + (E₁ ∩ E₃).ncard + (E₂ ∩ E₃).ncard := by
    rw [Set.ncard_union_eq (Disjoint.union_left hAC hBC)
      ((hf1.inter_of_left _).union (hf1.inter_of_left _)) (hf2.inter_of_left _),
      Set.ncard_union_eq hAB (hf1.inter_of_left _) (hf1.inter_of_left _)]
  have hle_ord := hcard ▸ Set.ncard_le_ncard (by
    rintro x ((h | h) | h); exacts [Or.inl (Or.inl h.1), Or.inl (Or.inl h.1), Or.inr h.2] :
    (E₁ ∩ E₂) ∪ (E₁ ∩ E₃) ∪ (E₂ ∩ E₃) ⊆ E₁ ∪ E₂ ∪ E₃) ((hf1.union hf2).union hf3)
  have h12 := Set.ncard_union_add_ncard_inter E₁ E₂ hf1 hf2
  have h123 := Set.ncard_union_add_ncard_inter (E₁ ∪ E₂) E₃ (hf1.union hf2) hf3
  rw [Set.union_inter_distrib_right, Set.ncard_union_eq hBC (hf1.inter_of_left _)
    (hf2.inter_of_left _), hu'.ncard_eq h₃] at h123
  rw [hu'.ncard_eq h₁, hu'.ncard_eq h₂] at h12; rw [order_def]
  change (3 * r + 1) / 2 ≤ (E₁ ∪ E₂ ∪ E₃).ncard; omega
/-- For `r ≥ 3`, any `(cycleTripleFamily r)`-coloring of an `r`-uniform hypergraph `H` is an
acyclic coloring of `H`. -/
theorem isAcyclicColoring_of_isFamilyColoring_cycleTripleFamily {V C : Type*} {r : ℕ}
    {H : Hypergraph V} (hu : H.IsUniform r) {c : V → C}
    (hc : IsFamilyColoring H (cycleTripleFamily r) c) : IsAcyclicColoring H c := by
  rw [isAcyclicColoring_def]
  refine ⟨(isFamilyColoring_def H _ c).mp hc |>.1, fun H' m hsub hm hcyc hbi ↦ ?_⟩
  have hu' := subhypergraph_isUniform hsub hu
  obtain ⟨_, E, hinj, _, hE, hcond⟩ := isCycleOfLength_iff.mp hcyc; have : NeZero m := ⟨by omega⟩
  have hzmod : ∀ a b : ℕ, a < 3 → b < 3 → a ≠ b → (a : ZMod m) ≠ (b : ZMod m) :=
    fun a b ha hb hab h ↦ hab (by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv)
  have hE₀ := hE ▸ Set.mem_range_self (0 : ZMod m); have hE₁ := hE ▸ Set.mem_range_self (1 : ZMod m)
  have hE₂ := hE ▸ Set.mem_range_self (2 : ZMod m); have hcap : E 0 ∩ E 1 ∩ E 2 = ∅ := by
    simpa only [show (1 : ZMod m) - 1 = 0 by ring, show (1 : ZMod m) + 1 = 2 by ring] using
      (hcond 1).2
  exact not_bicolored_threeEdgeSub_mem_family hc hsub hu' hbi hE₀ hE₁ hE₂
    (hinj.ne (by simpa using hzmod 0 1 (by decide) (by decide) (by decide)))
    (hinj.ne (by simpa using hzmod 0 2 (by decide) (by decide) (by decide)))
    (hinj.ne (by simpa using hzmod 1 2 (by decide) (by decide) (by decide)))
    (by simpa only [zero_add] using (hcond 0).1)
    (by simpa only [show (1 : ZMod m) + 1 = 2 by ring] using (hcond 1).1)
    fun φ hc' hu'' hs' ho' ↦ ⟨hc', hu'', hs',
      ho' ▸ threeEdgeSub_order_ge_of_iInter_empty hu' hE₀ hE₁ hE₂ hcap,
      iso_iInter_eq_empty φ ⟨E 0, Or.inl rfl⟩ (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have hm : x ∈ E 0 ∩ E 1 ∩ E 2 := ⟨⟨Set.mem_iInter₂.mp hx (E 0) (Or.inl rfl),
          Set.mem_iInter₂.mp hx (E 1) (Or.inr (Or.inl rfl))⟩,
          Set.mem_iInter₂.mp hx (E 2) (Or.inr (Or.inr rfl))⟩
        rwa [hcap] at hm)⟩
/-- For `3 ≤ r` and `1 ≤ d`,
`maxAcyclicChromaticNumber r d ≤ generalUpperBound r 3 ((3 * r + 1) / 2) d`. -/
theorem maxAcyclicChromaticNumber_le_generalUpperBound {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) :
    maxAcyclicChromaticNumber r d ≤ generalUpperBound r 3 ((3 * r + 1) / 2) d := by
  obtain ⟨n, H, hsub, hdeg, heq⟩ := exists_maxAcyclicChromaticNumber_eq (by omega : 2 ≤ r) d
  obtain ⟨c, hlt, hc⟩ := (isKFamilyColorable_def H (cycleTripleFamily r) _).mp
    (isKFamilyColorable_generalUpperBound (by omega) hd hsub hdeg.le
      (nonempty_cycleTripleFamily hr) (fun _ h ↦ h.1) (fun _ h ↦ h.2.1) (by decide)
      (fun _ h ↦ h.2.2.1.le) (by omega) (fun _ h ↦ h.2.2.2.1))
  exact heq ▸ acyclicChromaticNumber_le ((isKAcyclicColorable_def H _).mpr
    ⟨c, hlt, isAcyclicColoring_of_isFamilyColoring_cycleTripleFamily
      (isUniform_of_isSubhypergraph_completeUniform hsub) hc⟩)
/-- Upper bound on the extremal acyclic chromatic number: for `3 ≤ r` and `1 ≤ d`,
$$\chi_a^r(d) \le 2^{9r / 2 - 2} 3^3 (r d)^{\frac{6}{3r - 4}}.$$ -/
theorem maxAcyclicChromaticNumber_le {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) :
    (maxAcyclicChromaticNumber r d : ℝ) ≤ (2 : ℝ) ^ (9 * (r : ℝ) / 2 - 2) * 3 ^ 3 *
      ((r * d : ℕ) : ℝ) ^ ((6 : ℝ) / (3 * (r : ℝ) - 4)) := by
  let a : ℕ := (3 * r + 1) / 2; have hr_ge : (3 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have ha_ge : (5 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr (by dsimp [a]; omega)
  have ha2_pos : (0 : ℝ) < (a : ℝ) - 2 := by linarith
  have hrd_ge : (1 : ℝ) ≤ ((r * d : ℕ) : ℝ) := Nat.one_le_cast.mpr (by nlinarith)
  have hle : (maxAcyclicChromaticNumber r d : ℝ) ≤ _ :=
    (Nat.cast_le.mpr (maxAcyclicChromaticNumber_le_generalUpperBound hr hd)).trans_eq
      (congrArg (Nat.cast : ℕ → ℝ) (generalUpperBound_def r 3 a d))
  set B : ℝ := (2 : ℝ) ^ (3 * a - 2) * ((3 : ℕ) : ℝ) ^ min 3 (a - 1) * ((r * d : ℕ) : ℝ) ^ 3
  have hX_ge : 1 ≤ B ^ ((1 : ℝ) / ((a : ℝ) - 2)) := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ hrd_ge)) (by positivity)
  have hceil := (Nat.ceil_lt_add_one (a := B ^ ((1 : ℝ) / ((a : ℝ) - 2))) (by positivity)).le.trans
    (by linarith : B ^ ((1 : ℝ) / ((a : ℝ) - 2)) + 1 ≤ 2 * B ^ ((1 : ℝ) / ((a : ℝ) - 2)))
  have hfac2 : 2 * ((2 : ℝ) ^ (3 * a - 2)) ^ ((1 : ℝ) / ((a : ℝ) - 2)) ≤
      (2 : ℝ) ^ (9 * (r : ℝ) / 2 - 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (3 * a - 2), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_one_add' (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : ((3 * a - 2 : ℕ) : ℝ) * ((1 : ℝ) / ((a : ℝ) - 2)) ≤ 13 / 3 := by
      rw [show ((3 * a - 2 : ℕ) : ℝ) = 3 * ((a : ℝ) - 2) + 4 by
          rw [Nat.cast_sub (by omega : 2 ≤ 3 * a), Nat.cast_mul]; push_cast; ring,
        mul_one_div, div_le_iff₀ ha2_pos]; linarith
    linarith
  have hfac3 : (((3 : ℕ) : ℝ) ^ 3) ^ ((1 : ℝ) / ((a : ℝ) - 2)) ≤ (3 : ℝ) ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((div_le_one ha2_pos).mpr (by linarith))).trans_eq (by norm_num)
  have hfac_rd : ((r * d : ℕ) : ℝ) ^ ((3 : ℝ) / ((a : ℝ) - 2)) ≤
      ((r * d : ℕ) : ℝ) ^ ((6 : ℝ) / (3 * (r : ℝ) - 4)) := by
    refine Real.rpow_le_rpow_of_exponent_le hrd_ge ((div_le_div_iff₀ ha2_pos (by linarith)).mpr ?_)
    have : 3 * (r : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (show 3 * r ≤ 2 * a by dsimp [a]; omega)
    linarith
  refine (hle.trans hceil).trans (Eq.trans_le ?_ (mul_le_mul
    (mul_le_mul hfac2 hfac3 (by positivity) (by positivity)) hfac_rd
    (by positivity) (by positivity)))
  dsimp [B]; rw [show min 3 (a - 1) = 3 by omega, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((r * d : ℕ) : ℝ) 3,
    ← Real.rpow_mul (by positivity)]; ring_nf
end Papers.arxiv_2607_06082
