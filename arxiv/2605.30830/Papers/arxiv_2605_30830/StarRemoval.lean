module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yui Asai, Taiki Yamada, "Ollivier Ricci
   curvature on graphs obtained by removing edges from complete graphs", arXiv:2605.30830 (v2),
   https://arxiv.org/abs/2605.30830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30830.Curvature

/-!
# Ollivier–Ricci Curvature After Removing Edges Incident to One Vertex

This module formalizes Definition 2.7, Lemma 4.4, Proposition 4.5, and Corollary 4.6 of Asai and
Yamada (`arXiv:2605.30830v2`, Sections 2 and 4.2), determining the Ollivier–Ricci curvature of
graphs `K_n - [m e]` obtained by deleting `m` edges incident to a single center vertex `u₀` from a
complete graph on canonical `SimpleGraph.incidenceSet`, `SimpleGraph.deleteEdges`,
`SimpleGraph.commonNeighborCount`, and `SimpleGraph.ollivierRicci` carriers:

1. **Star edge sets (`Definition 2.7`)**:
   sets `(F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀` of `m = F.card` edges incident
   to center `u₀`, vertex degrees in `(⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))` for
   center `u₀` (`n - m - 1`), deleted-star leaves `u_i` (`s(u₀, u_i) ∈ F`, degree `n - 2`), and
   unaffected vertices `v_i` (degree `n - 1`), and connectedness when `m + 2 ≤ |V|`.
2. **Common-neighbor / triangle counts (`Lemma 4.4`)**:
   `commonNeighborCount_star_full_full` (`#(v_i, v_j) = n - 2`),
   `commonNeighborCount_star_full_leaf` (`#(v_i, u_j) = n - 3`),
   `commonNeighborCount_star_leaf_leaf` (`#(u_i, u_j) = n - 3`), and
   `commonNeighborCount_star_full_center` (`#(v_i, u₀) = n - m - 2`).
3. **Ollivier–Ricci curvature (`Proposition 4.5` and `Corollary 4.6`)**:
   `ollivierRicci_star_full_full` (`(n - 2) / (n - 1)`),
   `ollivierRicci_star_full_leaf` (`(n - 3) / (n - 1)`),
   `ollivierRicci_star_leaf_leaf` (`(n - 3) / (n - 2)`),
   `ollivierRicci_star_full_center` (`(n - m - 2) / (n - 1)`),
   the unified piecewise theorem `ollivierRicci_completeGraph_delete_star`,
   nonnegativity `ollivierRicci_completeGraph_delete_star_nonneg`, and the extremal specialization
   `ollivierRicci_completeGraph_delete_star_max` (`K_n - [(n - 2)e]`), together with a concrete
   witness on `K_6 - [3e]`.

## Main declarations

- `Papers.arxiv_2605_30830.degree_completeGraph_delete_star_center`,
  `Papers.arxiv_2605_30830.degree_completeGraph_delete_star_leaf`,
  `Papers.arxiv_2605_30830.degree_completeGraph_delete_star_full`,
  `Papers.arxiv_2605_30830.connected_completeGraph_delete_star`.
- `Papers.arxiv_2605_30830.commonNeighborCount_star_full_full`,
  `Papers.arxiv_2605_30830.commonNeighborCount_star_full_leaf`,
  `Papers.arxiv_2605_30830.commonNeighborCount_star_leaf_leaf`,
  `Papers.arxiv_2605_30830.commonNeighborCount_star_full_center`.
- `Papers.arxiv_2605_30830.ollivierRicci_star_full_full`,
  `Papers.arxiv_2605_30830.ollivierRicci_star_full_leaf`,
  `Papers.arxiv_2605_30830.ollivierRicci_star_leaf_leaf`,
  `Papers.arxiv_2605_30830.ollivierRicci_star_full_center`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_star`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_star_nonneg`,
  `Papers.arxiv_2605_30830.ollivierRicci_completeGraph_delete_star_max`,
  `Papers.arxiv_2605_30830.witness_k6_delete_three_star`.

## Source correspondence

- `main__5_.tex` (`arXiv:2605.30830v2`, Sections 2 and 4.2):
  - Definition 2.7: `(F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀` with `F.card = m`.
  - Lemma 4.4:
    `commonNeighborCount_star_full_full`,
    `commonNeighborCount_star_full_leaf`,
    `commonNeighborCount_star_leaf_leaf`,
    `commonNeighborCount_star_full_center`.
  - Proposition 4.5: `ollivierRicci_star_full_full`,
    `ollivierRicci_star_full_leaf`,
    `ollivierRicci_star_leaf_leaf`,
    `ollivierRicci_star_full_center`,
    `ollivierRicci_completeGraph_delete_star`.
  - Corollary 4.6: `ollivierRicci_completeGraph_delete_star_max`.
  - Figure 2 (`s-edges.png`, `K_6 - [3e]`): `witness_k6_delete_three_star`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_30830

section StarStructure

variable {V : Type*}

private lemma notMem_star_of_ne_u₀ {u₀ : V} {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) {a b : V}
    (ha : a ≠ u₀) (hb : b ≠ u₀) :
    s(a, b) ∉ F := by
  intro hm
  have hu₀m : u₀ ∈ s(a, b) := (hF hm).2
  simp only [Sym2.mem_iff] at hu₀m
  rcases hu₀m with rfl | rfl
  · exact ha rfl
  · exact hb rfl

private noncomputable def rwWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x u : V) : ℝ :=
  if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0

private lemma rwWeight_of_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x u : V} (h : G.Adj x u) : rwWeight G x u = (G.degree x : ℝ)⁻¹ := by
  simp [rwWeight, h]

private lemma rwWeight_of_not_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x u : V} (h : ¬ G.Adj x u) : rwWeight G x u = 0 := by
  simp [rwWeight, h]

variable [Fintype V]

private noncomputable def starLeafFinset (u₀ : V) (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ s(u₀, u) ∈ F

private lemma mem_starLeafFinset_iff {u₀ : V} {F : Finset (Sym2 V)} {u : V} :
    u ∈ starLeafFinset u₀ F ↔ s(u₀, u) ∈ F := by
  classical
  simp [starLeafFinset]

private lemma starLeafFinset_card {u₀ : V} {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) :
    (starLeafFinset u₀ F).card = F.card := by
  classical
  have hbij : (starLeafFinset u₀ F).image (fun u ↦ s(u₀, u)) = F := by
    ext e
    simp only [Finset.mem_image, mem_starLeafFinset_iff]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩; exact hu
    · have hu₀e : u₀ ∈ e := (hF he).2
      induction e with
      | h a b =>
        simp only [Sym2.mem_iff] at hu₀e
        rcases hu₀e with rfl | rfl
        · exact ⟨b, he, rfl⟩
        · refine ⟨a, ?_, Sym2.eq_swap⟩
          rwa [Sym2.eq_swap]
  have hinj : Set.InjOn (fun u ↦ s(u₀, u)) (starLeafFinset u₀ F) := by
    intro a _ b _ hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  conv_rhs => rw [← hbij]
  rw [Finset.card_image_of_injOn hinj]

private lemma notMem_starLeafFinset_self {u₀ : V} {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) :
    u₀ ∉ starLeafFinset u₀ F := by
  rw [mem_starLeafFinset_iff]
  intro hm
  have hdiag := (hF hm).1
  simp at hdiag

private lemma starLeafFinset_subset_erase {u₀ : V} {F : Finset (Sym2 V)} [DecidableEq V]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) :
    starLeafFinset u₀ F ⊆ Finset.univ.erase u₀ := by
  intro u hu
  refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ u⟩
  rintro rfl
  exact notMem_starLeafFinset_self hF hu

/-- In `K_n - [m e]`, the center vertex `u₀` has degree `n - m - 1`. -/
theorem degree_completeGraph_delete_star_center {u₀ : V} {m : ℕ} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hFm : F.card = m) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree u₀ = Fintype.card V - m - 1 := by
  classical
  have hnbr : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).neighborFinset u₀ =
      (Finset.univ.erase u₀) \ starLeafFinset u₀ F := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
      Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_starLeafFinset_iff]
    tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_sdiff_of_subset (starLeafFinset_subset_erase hF),
    Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, starLeafFinset_card hF, hFm]
  omega

/-- In `K_n - [m e]`, every deleted-star leaf `u_i` (`s(u₀, u_i) ∈ F`) has degree `n - 2`. -/
theorem degree_completeGraph_delete_star_leaf {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀)
    {u : V} (hu : s(u₀, u) ∈ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree u = Fintype.card V - 2 := by
  classical
  have hu_ne : u ≠ u₀ := by
    rintro rfl
    exact notMem_starLeafFinset_self hF (mem_starLeafFinset_iff.2 hu)
  have hnbr : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).neighborFinset u =
      (Finset.univ.erase u).erase u₀ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨hwu, hnot⟩ ↦ ⟨?_, hwu.symm⟩, fun ⟨hwu₀, hwu⟩ ↦
      ⟨hwu.symm, notMem_star_of_ne_u₀ hF hu_ne hwu₀⟩⟩
    rintro rfl
    exact hnot (by rwa [Sym2.eq_swap])
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hu_ne.symm, Finset.mem_univ u₀⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- In `K_n - [m e]`, every unaffected vertex `v_i` (`v_i ≠ u₀`, `s(u₀, v_i) ∉ F`) has degree
`n - 1`. -/
theorem degree_completeGraph_delete_star_full {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) {v : V} (hv₀ : v ≠ u₀)
    (hvF : s(u₀, v) ∉ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree v = Fintype.card V - 1 := by
  classical
  have hnbr : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).neighborFinset v =
      Finset.univ.erase v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h ↦ h.1.symm, fun hne ↦ ⟨hne.symm, fun hm ↦ ?_⟩⟩
    have hu₀m : u₀ ∈ s(v, w) := (hF hm).2
    simp only [Sym2.mem_iff] at hu₀m
    rcases hu₀m with rfl | rfl
    · exact hv₀ rfl
    · exact hvF (by rwa [Sym2.eq_swap])
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Whenever `m + 2 ≤ |V|`, deleting an `m`-star edge set from `K_n` leaves a connected graph. -/
theorem connected_completeGraph_delete_star {u₀ : V} {m : ℕ} {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hFm : F.card = m)
    (hm : m + 2 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Connected := by
  classical
  let _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hsub_card : (insert u₀ (starLeafFinset u₀ F)).card = m + 1 := by
    rw [Finset.card_insert_of_notMem (notMem_starLeafFinset_self hF), starLeafFinset_card hF, hFm]
  have hex : ∃ v₁ : V, v₁ ∉ insert u₀ (starLeafFinset u₀ F) := by
    by_contra hall
    push Not at hall
    have huniv : (Finset.univ : Finset V) ⊆ insert u₀ (starLeafFinset u₀ F) := fun z _ ↦ hall z
    have := Finset.card_le_card huniv
    rw [Finset.card_univ, hsub_card] at this
    omega
  obtain ⟨v₁, hv₁⟩ := hex
  simp only [Finset.mem_insert, mem_starLeafFinset_iff, not_or] at hv₁
  have hv₁_adj :
      ∀ w : V, w ≠ v₁ → ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj v₁ w := by
    intro w hw
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, SetLike.mem_coe]
    refine ⟨hw.symm, fun hmem ↦ ?_⟩
    have hu₀m : u₀ ∈ s(v₁, w) := (hF hmem).2
    simp only [Sym2.mem_iff] at hu₀m
    rcases hu₀m with rfl | rfl
    · exact hv₁.1 rfl
    · exact hv₁.2 (by rwa [Sym2.eq_swap])
  refine ⟨fun x y ↦ ?_⟩
  have hx : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Reachable v₁ x := by
    by_cases hxv : x = v₁
    · rw [hxv]
    · exact (hv₁_adj x hxv).reachable
  have hy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Reachable v₁ y := by
    by_cases hyv : y = v₁
    · rw [hyv]
    · exact (hv₁_adj y hyv).reachable
  exact hx.symm.trans hy

/-- In `K_n - [m e]`, any two neighboring unaffected vertices `v_i, v_j` have `#(v_i, v_j) = n - 2`
common neighbors. -/
theorem commonNeighborCount_star_full_full {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx₀ : x ≠ u₀) (hxF : s(u₀, x) ∉ F) (hy₀ : y ≠ u₀) (hyF : s(u₀, y) ∉ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y =
      Fintype.card V - 2 := by
  classical
  have hxy_ne : x ≠ y := hxy.1
  have hset : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborFinset x y =
      (Finset.univ.erase x).erase y := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h ↦ ⟨h.2.1.symm, h.1.1.symm⟩, fun ⟨hzy, hzx⟩ ↦
      ⟨⟨hzx.symm, fun hm ↦ ?_⟩, ⟨hzy.symm, fun hm ↦ ?_⟩⟩⟩
    · have hu₀m : u₀ ∈ s(x, z) := (hF hm).2
      simp only [Sym2.mem_iff] at hu₀m
      rcases hu₀m with rfl | rfl
      · exact hx₀ rfl
      · exact hxF (by rwa [Sym2.eq_swap])
    · have hu₀m : u₀ ∈ s(y, z) := (hF hm).2
      simp only [Sym2.mem_iff] at hu₀m
      rcases hu₀m with rfl | rfl
      · exact hy₀ rfl
      · exact hyF (by rwa [Sym2.eq_swap])
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy_ne.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

/-- In `K_n - [m e]`, an unaffected vertex `v_i` and a neighboring deleted-star leaf `u_j` have
`#(v_i, u_j) = n - 3` common neighbors. -/
theorem commonNeighborCount_star_full_leaf {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx₀ : x ≠ u₀) (hxF : s(u₀, x) ∉ F) (hyF : s(u₀, y) ∈ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y =
      Fintype.card V - 3 := by
  classical
  have hy₀ : y ≠ u₀ := by
    rintro rfl
    exact notMem_starLeafFinset_self hF (mem_starLeafFinset_iff.2 hyF)
  have hxy_ne : x ≠ y := hxy.1
  have hset : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborFinset x y =
      ((Finset.univ.erase x).erase y).erase u₀ := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h ↦ ⟨?_, h.2.1.symm, h.1.1.symm⟩, fun ⟨hzu₀, hzy, hzx⟩ ↦
      ⟨⟨hzx.symm, fun hm ↦ ?_⟩, ⟨hzy.symm, notMem_star_of_ne_u₀ hF hy₀ hzu₀⟩⟩⟩
    · rintro rfl
      exact h.2.2 (by rwa [Sym2.eq_swap])
    · have hu₀m : u₀ ∈ s(x, z) := (hF hm).2
      simp only [Sym2.mem_iff] at hu₀m
      rcases hu₀m with rfl | rfl
      · exact hx₀ rfl
      · exact hxF (by rwa [Sym2.eq_swap])
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hy₀.symm,
      Finset.mem_erase.2 ⟨hx₀.symm, Finset.mem_univ u₀⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy_ne.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

/-- In `K_n - [m e]`, any two neighboring deleted-star leaves `u_i, u_j` have
`#(u_i, u_j) = n - 3` common neighbors. -/
theorem commonNeighborCount_star_leaf_leaf {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hxF : s(u₀, x) ∈ F) (hyF : s(u₀, y) ∈ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y =
      Fintype.card V - 3 := by
  classical
  have hx₀ : x ≠ u₀ := by
    rintro rfl
    exact notMem_starLeafFinset_self hF (mem_starLeafFinset_iff.2 hxF)
  have hy₀ : y ≠ u₀ := by
    rintro rfl
    exact notMem_starLeafFinset_self hF (mem_starLeafFinset_iff.2 hyF)
  have hxy_ne : x ≠ y := hxy.1
  have hset : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborFinset x y =
      ((Finset.univ.erase x).erase y).erase u₀ := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h ↦ ⟨?_, h.2.1.symm, h.1.1.symm⟩, fun ⟨hzu₀, hzy, hzx⟩ ↦
      ⟨⟨hzx.symm, notMem_star_of_ne_u₀ hF hx₀ hzu₀⟩,
       ⟨hzy.symm, notMem_star_of_ne_u₀ hF hy₀ hzu₀⟩⟩⟩
    rintro rfl
    exact h.1.2 (by rwa [Sym2.eq_swap])
  rw [SimpleGraph.commonNeighborCount_def, hset,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hy₀.symm,
      Finset.mem_erase.2 ⟨hx₀.symm, Finset.mem_univ u₀⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy_ne.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

/-- In `K_n - [m e]`, an unaffected vertex `v_i` and the center `u₀` have
`#(v_i, u₀) = n - m - 2` common neighbors. -/
theorem commonNeighborCount_star_full_center {u₀ : V} {m : ℕ} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hFm : F.card = m)
    {x : V} (hx₀ : x ≠ u₀) (hxF : s(u₀, x) ∉ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x u₀ =
      Fintype.card V - m - 2 := by
  classical
  have hset : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborFinset x u₀ =
      ((Finset.univ.erase x).erase u₀) \ starLeafFinset u₀ F := by
    ext z
    simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
      and_true, mem_starLeafFinset_iff]
    refine ⟨fun h ↦ ⟨⟨h.2.1.symm, h.1.1.symm⟩, fun hm ↦ h.2.2 hm⟩,
      fun ⟨⟨hzu₀, hzx⟩, hzF⟩ ↦
        ⟨⟨hzx.symm, fun hm ↦ ?_⟩, ⟨hzu₀.symm, fun hm ↦ hzF hm⟩⟩⟩
    have hu₀m : u₀ ∈ s(x, z) := (hF hm).2
    simp only [Sym2.mem_iff] at hu₀m
    rcases hu₀m with rfl | rfl
    · exact hx₀ rfl
    · exact hxF (by rwa [Sym2.eq_swap])
  have hsub : starLeafFinset u₀ F ⊆ (Finset.univ.erase x).erase u₀ := by
    intro z hz
    have hz₀ : z ≠ u₀ := by
      rintro rfl
      exact notMem_starLeafFinset_self hF hz
    have hzx : z ≠ x := by
      rintro rfl
      exact hxF (mem_starLeafFinset_iff.1 hz)
    exact Finset.mem_erase.2 ⟨hz₀, Finset.mem_erase.2 ⟨hzx, Finset.mem_univ z⟩⟩
  rw [SimpleGraph.commonNeighborCount_def, hset, Finset.card_sdiff_of_subset hsub,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hx₀.symm, Finset.mem_univ u₀⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, starLeafFinset_card hF, hFm]
  omega

/-- In `K_n - [m e]` (`n ≥ 4`), any two neighboring unaffected vertices `v_i, v_j` have
Ollivier–Ricci curvature `(n - 2) / (n - 1)`. -/
theorem ollivierRicci_star_full_full {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hn : 4 ≤ Fintype.card V)
    {x y : V} (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx₀ : x ≠ u₀) (hxF : s(u₀, x) ∉ F) (hy₀ : y ≠ u₀) (hyF : s(u₀, y) ∉ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) := by
  have hdx := degree_completeGraph_delete_star_full hF hx₀ hxF
  have hdy := degree_completeGraph_delete_star_full hF hy₀ hyF
  have hT := commonNeighborCount_star_full_full hF hxy hx₀ hxF hy₀ hyF
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR :
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) =
        (Fintype.card V : ℝ) - 2 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have htight : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 1)⁻¹ -
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ≤ 0 := by
    have hp : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 1)⁻¹ -
        ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) =
        (-1) / ((Fintype.card V : ℝ) - 1) := by
      field_simp [hp.ne']
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
  have heq := ollivierRicci_eq_of_jost_liu_tight
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))) hxy
    (by simpa [hdxR, hdyR, hTR] using htight) (by simpa [hdxR, hdyR, hTR] using htight)
  simpa [hdxR, hdyR, hTR] using heq

/-- In `K_n - [m e]` (`n ≥ 4`), an unaffected vertex `v_i` and a neighboring deleted-star leaf
`u_j` have Ollivier–Ricci curvature `(n - 3) / (n - 1)`. -/
theorem ollivierRicci_star_full_leaf {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hn : 4 ≤ Fintype.card V)
    {x y : V} (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hx₀ : x ≠ u₀) (hxF : s(u₀, x) ∉ F) (hyF : s(u₀, y) ∈ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1) := by
  have hdx := degree_completeGraph_delete_star_full hF hx₀ hxF
  have hdy := degree_completeGraph_delete_star_leaf hF hyF
  have hT := commonNeighborCount_star_full_leaf hF hxy hx₀ hxF hyF
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) =
      (Fintype.card V : ℝ) - 2 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR :
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) =
        (Fintype.card V : ℝ) - 3 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have hmin : min ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 2) =
      (Fintype.card V : ℝ) - 2 := min_eq_right (by linarith)
  have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 2) =
      (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
  have h1 : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
      ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) ≤ 0 := by
    have hp1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hp2 : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) =
        (2 - (Fintype.card V : ℝ)) /
          (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) := by
      field_simp [hp1.ne', hp2.ne']
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hp1.le hp2.le)
  have h2 : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
      ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1) ≤ 0 := by
    have hp1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hp2 : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 1)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1) =
        (-1) / (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)) := by
      field_simp [hp1.ne', hp2.ne']
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hp1.le hp2.le)
  have heq := ollivierRicci_eq_of_jost_liu_tight
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))) hxy
    (by simpa [hdxR, hdyR, hTR, hmin] using h1) (by simpa [hdxR, hdyR, hTR, hmax] using h2)
  simpa [hdxR, hdyR, hTR, hmax] using heq

/-- In `K_n - [m e]` (`n ≥ 4`), any two neighboring deleted-star leaves `u_i, u_j` have
Ollivier–Ricci curvature `(n - 3) / (n - 2)`. -/
theorem ollivierRicci_star_leaf_leaf {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hn : 4 ≤ Fintype.card V)
    {x y : V} (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y)
    (hxF : s(u₀, x) ∈ F) (hyF : s(u₀, y) ∈ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) := by
  have hdx := degree_completeGraph_delete_star_leaf hF hxF
  have hdy := degree_completeGraph_delete_star_leaf hF hyF
  have hT := commonNeighborCount_star_leaf_leaf hF hxy hxF hyF
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ) =
      (Fintype.card V : ℝ) - 2 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdyR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) =
      (Fintype.card V : ℝ) - 2 := by
    rw [hdy, Nat.cast_sub (by omega)]; simp
  have hTR :
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) =
        (Fintype.card V : ℝ) - 3 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have htight : 1 - ((Fintype.card V : ℝ) - 2)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
      ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) ≤ 0 := by
    have hp : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by linarith
    have heq : 1 - ((Fintype.card V : ℝ) - 2)⁻¹ - ((Fintype.card V : ℝ) - 2)⁻¹ -
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) =
        (-1) / ((Fintype.card V : ℝ) - 2) := by
      field_simp [hp.ne']
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
  have heq := ollivierRicci_eq_of_jost_liu_tight
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))) hxy
    (by simpa [hdxR, hdyR, hTR] using htight) (by simpa [hdxR, hdyR, hTR] using htight)
  simpa [hdxR, hdyR, hTR] using heq

private lemma ollivierRicci_star_full_center_coupling {u₀ : V} {m : ℕ}
    {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hFm : F.card = m)
    (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ Fintype.card V) {x : V}
    (hx₀ : x ≠ u₀) (hxF : s(u₀, x) ∉ F) :
    ((Fintype.card V : ℝ) - (m : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ≤
      ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x u₀ := by
  let G := (⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))
  classical
  have hxu₀ : G.Adj x u₀ := by
    simp [G, SimpleGraph.deleteEdges_adj, hx₀, Sym2.eq_swap, hxF]
  let nR : ℝ := (Fintype.card V : ℝ)
  let mR : ℝ := (m : ℝ)
  have hm_pos : 0 < mR := Nat.cast_pos.2 hm1
  have hn_sub_m1_pos : 0 < nR - mR - 1 := by
    have : (mR + 2 : ℝ) ≤ nR := by
      have hm2' : ((m + 2 : ℕ) : ℝ) ≤ nR := Nat.cast_le.2 hm2
      push_cast at hm2'
      exact hm2'
    linarith
  have hn1_pos : 0 < nR - 1 := by linarith
  have hm1_pos : 0 < mR + 1 := by linarith
  let C : Finset V := G.commonNeighborFinset x u₀
  let R : Finset V := insert u₀ (starLeafFinset u₀ F)
  have hC_card : (C.card : ℝ) = nR - mR - 2 := by
    have hc := commonNeighborCount_star_full_center hF hFm hx₀ hxF
    rw [SimpleGraph.commonNeighborCount_def] at hc
    rw [hc, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp [nR, mR]
  have hR_card : (R.card : ℝ) = mR + 1 := by
    dsimp only [R]
    rw [Finset.card_insert_of_notMem (notMem_starLeafFinset_self hF), starLeafFinset_card hF, hFm]
    simp [mR]
  have hx_not_R : x ∉ R := by
    simp [R, hx₀, mem_starLeafFinset_iff, hxF]
  have hx_not_C : x ∉ C := fun hx ↦ by
    rw [SimpleGraph.mem_commonNeighborFinset] at hx
    exact G.ne_of_adj hx.1 rfl
  have hR_disj_C : Disjoint R C := by
    rw [Finset.disjoint_left]
    intro u huR huC
    rw [SimpleGraph.mem_commonNeighborFinset] at huC
    simp only [R, Finset.mem_insert, mem_starLeafFinset_iff] at huR
    rcases huR with rfl | huF
    · exact G.ne_of_adj huC.2 rfl
    · exact (SimpleGraph.deleteEdges_adj.1 huC.2).2 huF
  let A : V → V → ℝ := fun u v ↦
    if u = v ∧ u ∈ C then (nR - 1)⁻¹
    else if u ∈ R ∧ v = x then ((mR + 1) * (nR - mR - 1))⁻¹
    else if u ∈ R ∧ v ∈ C then mR / ((mR + 1) * (nR - 1) * (nR - mR - 1))
    else 0
  have hA_nonneg : ∀ u v : V, 0 ≤ A u v := by
    intro u v
    dsimp only [A]
    split_ifs <;> positivity
  have hdx_eq : (G.degree x : ℝ) = nR - 1 := by
    rw [degree_completeGraph_delete_star_full hF hx₀ hxF, Nat.cast_sub (by omega)]
    simp [nR]
  have hdu₀_eq : (G.degree u₀ : ℝ) = nR - mR - 1 := by
    rw [degree_completeGraph_delete_star_center hF hFm,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp [nR, mR]
  have hA_row : ∀ u : V, ∑ v : V, A u v = rwWeight G x u := by
    intro u
    by_cases huC : u ∈ C
    · have huR : u ∉ R := Finset.disjoint_right.1 hR_disj_C huC
      have hxu : G.Adj x u := (SimpleGraph.mem_commonNeighborFinset.1 huC).1
      have hterm : ∀ v : V, A u v = if v = u then (nR - 1)⁻¹ else 0 := by
        intro v
        dsimp only [A]
        by_cases hvu : v = u
        · subst hvu; simp [huC]
        · have : ¬ (u = v ∧ u ∈ C) := fun h ↦ hvu h.1.symm
          simp [this, huR, hvu]
      simp_rw [hterm]
      simp [rwWeight_of_adj G hxu, hdx_eq]
    · by_cases huR : u ∈ R
      · have hux_ne : u ≠ x := fun h ↦ hx_not_R (h ▸ huR)
        have hxu : G.Adj x u := by
          simp only [R, Finset.mem_insert, mem_starLeafFinset_iff] at huR
          rcases huR with rfl | huF
          · exact hxu₀
          · refine SimpleGraph.deleteEdges_adj.2 ⟨hux_ne.symm, fun hm ↦ ?_⟩
            have hu₀m : u₀ ∈ s(x, u) := (hF hm).2
            simp only [Sym2.mem_iff] at hu₀m
            rcases hu₀m with rfl | rfl
            · exact hx₀ rfl
            · exact hxF (by rwa [Sym2.eq_swap])
        have hterm : ∀ v : V, A u v =
            (if v = x then ((mR + 1) * (nR - mR - 1))⁻¹ else 0) +
            (if v ∈ C then mR / ((mR + 1) * (nR - 1) * (nR - mR - 1)) else 0) := by
          intro v
          dsimp only [A]
          by_cases hvx : v = x
          · subst hvx; simp [huC, huR, hx_not_C]
          · by_cases hvC : v ∈ C
            · simp [huC, huR, hvx, hvC]
            · simp [huC, huR, hvx, hvC]
        simp_rw [hterm, Finset.sum_add_distrib]
        have h1 : ∑ v : V, (if v = x then ((mR + 1) * (nR - mR - 1))⁻¹ else 0) =
            ((mR + 1) * (nR - mR - 1))⁻¹ := by simp
        have h2 : ∑ v : V, (if v ∈ C then mR / ((mR + 1) * (nR - 1) * (nR - mR - 1)) else 0) =
            (nR - mR - 2) * (mR / ((mR + 1) * (nR - 1) * (nR - mR - 1))) := by
          simp [Finset.sum_ite_mem, hC_card]
        rw [h1, h2, rwWeight_of_adj G hxu, hdx_eq]
        field_simp [hm1_pos.ne', hn1_pos.ne', hn_sub_m1_pos.ne']
        ring
      · have hnxu : ¬ G.Adj x u := by
          intro hxu
          have hu₀_ne : u₀ ≠ u := fun h ↦ huR (h ▸ Finset.mem_insert_self u₀ _)
          have hu₀u : G.Adj u₀ u := by
            refine SimpleGraph.deleteEdges_adj.2 ⟨hu₀_ne, fun hm ↦ ?_⟩
            exact huR (Finset.mem_insert_of_mem (mem_starLeafFinset_iff.2 hm))
          exact huC (SimpleGraph.mem_commonNeighborFinset.2 ⟨hxu, hu₀u⟩)
        have hzero : ∀ v : V, A u v = 0 := fun v ↦ by simp [A, huC, huR]
        simp_rw [hzero]
        simp [rwWeight_of_not_adj G hnxu]
  have hA_col : ∀ v : V, ∑ u : V, A u v = rwWeight G u₀ v := by
    intro v
    by_cases hvx : v = x
    · rcases hvx with rfl
      have hterm : ∀ u : V, A u v = if u ∈ R then ((mR + 1) * (nR - mR - 1))⁻¹ else 0 := by
        intro u
        dsimp only [A]
        by_cases huR : u ∈ R
        · have hux : u ≠ v := fun h ↦ hx_not_R (h ▸ huR)
          simp [hux, huR]
        · by_cases hux : u = v
          · rcases hux with rfl; simp [hx_not_C, huR]
          · simp [hux, huR]
      simp_rw [hterm]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hR_card,
        rwWeight_of_adj G hxu₀.symm, hdu₀_eq]
      field_simp [hm1_pos.ne', hn_sub_m1_pos.ne']
    · by_cases hvC : v ∈ C
      · have hvR : v ∉ R := Finset.disjoint_right.1 hR_disj_C hvC
        have hu₀v : G.Adj u₀ v := (SimpleGraph.mem_commonNeighborFinset.1 hvC).2
        have hterm : ∀ u : V, A u v =
            (if u = v then (nR - 1)⁻¹ else 0) +
            (if u ∈ R then mR / ((mR + 1) * (nR - 1) * (nR - mR - 1)) else 0) := by
          intro u
          dsimp only [A]
          by_cases huv : u = v
          · subst huv; simp [hvC, hvR]
          · by_cases huR : u ∈ R
            · simp [huv, huR, hvx, hvC]
            · simp [huv, huR]
        simp_rw [hterm, Finset.sum_add_distrib]
        have h1 : ∑ u : V, (if u = v then (nR - 1)⁻¹ else 0) = (nR - 1)⁻¹ := by simp
        have h2 : ∑ u : V, (if u ∈ R then mR / ((mR + 1) * (nR - 1) * (nR - mR - 1)) else 0) =
            (mR + 1) * (mR / ((mR + 1) * (nR - 1) * (nR - mR - 1))) := by
          simp [Finset.sum_ite_mem, hR_card]
        rw [h1, h2, rwWeight_of_adj G hu₀v, hdu₀_eq]
        field_simp [hm1_pos.ne', hn1_pos.ne', hn_sub_m1_pos.ne']
        ring
      · have hnu₀v : ¬ G.Adj u₀ v := by
          intro hu₀v
          have hxv : G.Adj x v := by
            refine SimpleGraph.deleteEdges_adj.2 ⟨Ne.symm hvx, fun hm ↦ ?_⟩
            have hu₀m : u₀ ∈ s(x, v) := (hF hm).2
            simp only [Sym2.mem_iff] at hu₀m
            rcases hu₀m with rfl | rfl
            · exact hx₀ rfl
            · exact hxF (by rwa [Sym2.eq_swap])
          exact hvC (SimpleGraph.mem_commonNeighborFinset.2 ⟨hxv, hu₀v⟩)
        have hzero : ∀ u : V, A u v = 0 := by
          intro u
          dsimp only [A]
          by_cases huv : u = v
          · subst huv; simp [hvC, hvx]
          · simp [huv, hvx, hvC]
        simp_rw [hzero]
        simp [rwWeight_of_not_adj G hnu₀v]
  have hA_coup : MeasureTheory.IsDiscreteCoupling (rwWeight G x) (rwWeight G u₀) A :=
    ⟨hA_nonneg, hA_row, hA_col⟩
  have hcost_le : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * A u v ≤ (mR + 1) / (nR - 1) := by
    have hterm : ∀ u : V, ∑ v : V, (G.dist u v : ℝ) * A u v ≤
        if u ∈ R then (nR - 1)⁻¹ else 0 := by
      intro u
      by_cases huR : u ∈ R
      · have huC : u ∉ C := Finset.disjoint_left.1 hR_disj_C huR
        have hux : G.Adj u x := by
          simp only [R, Finset.mem_insert, mem_starLeafFinset_iff] at huR
          rcases huR with rfl | huF
          · exact hxu₀.symm
          · have hux_ne : u ≠ x := by rintro rfl; exact hxF huF
            refine SimpleGraph.deleteEdges_adj.2 ⟨hux_ne, fun hm ↦ ?_⟩
            have hu₀m : u₀ ∈ s(u, x) := (hF hm).2
            simp only [Sym2.mem_iff] at hu₀m
            rcases hu₀m with rfl | rfl
            · exact notMem_starLeafFinset_self hF (mem_starLeafFinset_iff.2 huF)
            · exact hx₀ rfl
        have hpair : ∀ v : V, (G.dist u v : ℝ) * A u v ≤ A u v := by
          intro v
          by_cases hvx : v = x
          · rcases hvx with rfl
            rw [SimpleGraph.dist_eq_one_iff_adj.2 hux]
            simp
          · by_cases hvC : v ∈ C
            · have hu₀v : G.Adj u₀ v := (SimpleGraph.mem_commonNeighborFinset.1 hvC).2
              have huv : G.Adj u v := by
                simp only [R, Finset.mem_insert, mem_starLeafFinset_iff] at huR
                rcases huR with rfl | huF
                · exact hu₀v
                · have huv_ne : u ≠ v := fun h ↦ huC (h ▸ hvC)
                  have hu₀_ne_u : u ≠ u₀ := by
                    rintro rfl
                    exact notMem_starLeafFinset_self hF (mem_starLeafFinset_iff.2 huF)
                  have hu₀_ne_v : v ≠ u₀ := hu₀v.ne.symm
                  refine SimpleGraph.deleteEdges_adj.2 ⟨huv_ne, fun hm ↦ ?_⟩
                  have hu₀m : u₀ ∈ s(u, v) := (hF hm).2
                  simp only [Sym2.mem_iff] at hu₀m
                  rcases hu₀m with rfl | rfl
                  · exact hu₀_ne_u rfl
                  · exact hu₀_ne_v rfl
              rw [SimpleGraph.dist_eq_one_iff_adj.2 huv]
              simp
            · have hA0 : A u v = 0 := by simp [A, huC, hvx, hvC]
              simp [hA0]
        refine (Finset.sum_le_sum fun v _ ↦ hpair v).trans_eq ?_
        rw [hA_row u, rwWeight_of_adj G hux.symm, hdx_eq]
        simp [huR]
      · have huC_or : ∀ v : V, (G.dist u v : ℝ) * A u v = 0 := by
          intro v
          dsimp only [A]
          split_ifs with h1 h2 h3
          · have huv : u = v := h1.1; subst huv; simp
          · exfalso; exact huR h2.1
          · exfalso; exact huR h3.1
          · simp
        simp_rw [huC_or]
        simp [huR]
    refine (Finset.sum_le_sum fun u _ ↦ hterm u).trans_eq ?_
    simp [Finset.sum_ite_mem, hR_card, div_eq_mul_inv]
  have hcurv : 1 - (mR + 1) / (nR - 1) ≤ G.ollivierRicci x u₀ :=
    (sub_le_sub_left hcost_le 1).trans (ollivierRicci_ge_of_isDiscreteCoupling G hxu₀ hA_coup)
  have hrew : 1 - (mR + 1) / (nR - 1) = (nR - mR - 2) / (nR - 1) := by
    field_simp [hn1_pos.ne']
    ring
  dsimp only [nR, mR] at hrew hcurv
  linarith

/-- In `K_n - [m e]` (`n ≥ 4`, `1 ≤ m ≤ n - 2`), an unaffected vertex `v_i` and the center `u₀`
have Ollivier–Ricci curvature `(n - m - 2) / (n - 1)`. -/
theorem ollivierRicci_star_full_center {u₀ : V} {m : ℕ} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hFm : F.card = m)
    (hn : 4 ≤ Fintype.card V) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ Fintype.card V) {x : V}
    (hx₀ : x ≠ u₀) (hxF : s(u₀, x) ∉ F) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x u₀ =
      ((Fintype.card V : ℝ) - (m : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) := by
  have hxu₀ : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x u₀ := by
    simp [SimpleGraph.deleteEdges_adj, hx₀, Sym2.eq_swap, hxF]
  have hdx := degree_completeGraph_delete_star_full hF hx₀ hxF
  have hdu₀ := degree_completeGraph_delete_star_center hF hFm
  have hT := commonNeighborCount_star_full_center hF hFm hx₀ hxF
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmR2 : (m : ℝ) + 2 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm2
  have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
    rw [hdx, Nat.cast_sub (by omega)]; simp
  have hdu₀R : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree u₀ : ℝ) =
      (Fintype.card V : ℝ) - (m : ℝ) - 1 := by
    rw [hdu₀, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hTR :
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x u₀ : ℝ) =
        (Fintype.card V : ℝ) - (m : ℝ) - 2 := by
    rw [hT, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - (m : ℝ) - 1) =
      (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
  have hup := ollivierRicci_le_commonNeighborCount_div_max
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))) hxu₀
  rw [hdxR, hdu₀R, hTR, hmax] at hup
  have hlow := ollivierRicci_star_full_center_coupling hF hFm hm1 hm2 hx₀ hxF
  linarith

/-- In `K_n - [m e]` (`n ≥ 4`, `1 ≤ m ≤ n - 2`), for every pair of neighboring vertices `x, y`,
`κ(x, y) = #(x, y) / max(d_x, d_y)` and takes the exact piecewise formula across the four
vertex-pair types. -/
theorem ollivierRicci_completeGraph_delete_star [DecidableEq V] {u₀ : V} {m : ℕ}
    {F : Finset (Sym2 V)} [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hFm : F.card = m)
    (hn : 4 ≤ Fintype.card V) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ Fintype.card V) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) /
        max (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ)
          (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) ∧
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      if x = u₀ ∨ y = u₀ then
        ((Fintype.card V : ℝ) - (m : ℝ) - 2) / ((Fintype.card V : ℝ) - 1)
      else if s(u₀, x) ∉ F ∧ s(u₀, y) ∉ F then
        ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1)
      else if s(u₀, x) ∉ F ∨ s(u₀, y) ∉ F then
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1)
      else
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) := by
  have hnR : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmR2 : (m : ℝ) + 2 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm2
  by_cases hxu₀ : x = u₀
  · subst x
    have hy₀ : y ≠ u₀ := (SimpleGraph.deleteEdges_adj.1 hxy).1.symm
    have hyF : s(u₀, y) ∉ F := (SimpleGraph.deleteEdges_adj.1 hxy).2
    have hcurv : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci u₀ y =
        ((Fintype.card V : ℝ) - (m : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) := by
      rw [SimpleGraph.ollivierRicci_comm]
      exact ollivierRicci_star_full_center hF hFm hn hm1 hm2 hy₀ hyF
    have hdx := degree_completeGraph_delete_star_center hF hFm
    have hdy := degree_completeGraph_delete_star_full hF hy₀ hyF
    have hT :
        ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount u₀ y =
          Fintype.card V - m - 2 := by
      rw [SimpleGraph.commonNeighborCount_symm]
      exact commonNeighborCount_star_full_center hF hFm hy₀ hyF
    have hmax : max ((Fintype.card V : ℝ) - (m : ℝ) - 1) ((Fintype.card V : ℝ) - 1) =
        (Fintype.card V : ℝ) - 1 := max_eq_right (by linarith)
    have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree u₀ : ℝ) =
        (Fintype.card V : ℝ) - (m : ℝ) - 1 := by
      rw [hdx, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have hdyR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) =
        (Fintype.card V : ℝ) - 1 := by
      rw [hdy, Nat.cast_sub (by omega)]; simp
    have hTR :
        (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount u₀ y : ℝ) =
          (Fintype.card V : ℝ) - (m : ℝ) - 2 := by
      rw [hT, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [hdxR, hdyR, hTR, hmax]
    simp [hcurv]
  · by_cases hyu₀ : y = u₀
    · subst y
      have hxF : s(u₀, x) ∉ F := by
        rw [Sym2.eq_swap]
        exact (SimpleGraph.deleteEdges_adj.1 hxy).2
      have hcurv := ollivierRicci_star_full_center hF hFm hn hm1 hm2 hxu₀ hxF
      have hdx := degree_completeGraph_delete_star_full hF hxu₀ hxF
      have hdy := degree_completeGraph_delete_star_center hF hFm
      have hT := commonNeighborCount_star_full_center hF hFm hxu₀ hxF
      have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - (m : ℝ) - 1) =
          (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
      have hdxR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ) =
          (Fintype.card V : ℝ) - 1 := by
        rw [hdx, Nat.cast_sub (by omega)]; simp
      have hdyR : (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree u₀ : ℝ) =
          (Fintype.card V : ℝ) - (m : ℝ) - 1 := by
        rw [hdy, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have hTR :
          (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x u₀ : ℝ) =
            (Fintype.card V : ℝ) - (m : ℝ) - 2 := by
        rw [hT, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hdxR, hdyR, hTR, hmax]
      simp [hcurv]
    · by_cases hxF : s(u₀, x) ∈ F <;> by_cases hyF : s(u₀, y) ∈ F
      · have hcurv := ollivierRicci_star_leaf_leaf hF hn hxy hxF hyF
        have hdx := degree_completeGraph_delete_star_leaf hF hxF
        have hdy := degree_completeGraph_delete_star_leaf hF hyF
        have hT := commonNeighborCount_star_leaf_leaf hF hxy hxF hyF
        rw [hdx, hdy, hT]
        simp only [hxu₀, hyu₀, or_self, ↓reduceIte, hxF, hyF, not_true_eq_false, and_self,
          or_self, hcurv, Nat.cast_sub (show 2 ≤ Fintype.card V by omega),
          Nat.cast_sub (show 3 ≤ Fintype.card V by omega), Nat.cast_ofNat, max_self, and_self]
      · have hcurv : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
            ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1) := by
          rw [SimpleGraph.ollivierRicci_comm]
          exact ollivierRicci_star_full_leaf hF hn hxy.symm hyu₀ hyF hxF
        have hdx := degree_completeGraph_delete_star_leaf hF hxF
        have hdy := degree_completeGraph_delete_star_full hF hyu₀ hyF
        have hT :
            ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y =
              Fintype.card V - 3 := by
          rw [SimpleGraph.commonNeighborCount_symm]
          exact commonNeighborCount_star_full_leaf hF hxy.symm hyu₀ hyF hxF
        have hmax : max ((Fintype.card V : ℝ) - 2) ((Fintype.card V : ℝ) - 1) =
            (Fintype.card V : ℝ) - 1 := max_eq_right (by linarith)
        rw [hdx, hdy, hT]
        simp only [hxu₀, hyu₀, or_self, ↓reduceIte, hxF, hyF, not_true_eq_false,
          not_false_eq_true, and_true, or_true, hcurv,
          Nat.cast_sub (show 2 ≤ Fintype.card V by omega),
          Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
          Nat.cast_sub (show 3 ≤ Fintype.card V by omega), Nat.cast_one, Nat.cast_ofNat, hmax,
          and_self]
      · have hcurv := ollivierRicci_star_full_leaf hF hn hxy hxu₀ hxF hyF
        have hdx := degree_completeGraph_delete_star_full hF hxu₀ hxF
        have hdy := degree_completeGraph_delete_star_leaf hF hyF
        have hT := commonNeighborCount_star_full_leaf hF hxy hxu₀ hxF hyF
        have hmax : max ((Fintype.card V : ℝ) - 1) ((Fintype.card V : ℝ) - 2) =
            (Fintype.card V : ℝ) - 1 := max_eq_left (by linarith)
        rw [hdx, hdy, hT]
        simp only [hxu₀, hyu₀, or_self, ↓reduceIte, hxF, hyF, not_false_eq_true,
          not_true_eq_false, and_false, true_or, hcurv,
          Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
          Nat.cast_sub (show 2 ≤ Fintype.card V by omega),
          Nat.cast_sub (show 3 ≤ Fintype.card V by omega), Nat.cast_one, Nat.cast_ofNat, hmax,
          and_self]
      · have hcurv := ollivierRicci_star_full_full hF hn hxy hxu₀ hxF hyu₀ hyF
        have hdx := degree_completeGraph_delete_star_full hF hxu₀ hxF
        have hdy := degree_completeGraph_delete_star_full hF hyu₀ hyF
        have hT := commonNeighborCount_star_full_full hF hxy hxu₀ hxF hyu₀ hyF
        rw [hdx, hdy, hT]
        simp only [hxu₀, hyu₀, or_self, ↓reduceIte, hxF, hyF, not_false_eq_true, and_self,
          hcurv, Nat.cast_sub (show 1 ≤ Fintype.card V by omega),
          Nat.cast_sub (show 2 ≤ Fintype.card V by omega), Nat.cast_one, Nat.cast_ofNat, max_self,
          and_self]

/-- Nonnegativity of Ollivier–Ricci curvature on `K_n - [m e]` (`n ≥ 4`, `1 ≤ m ≤ n - 2`). -/
theorem ollivierRicci_completeGraph_delete_star_nonneg {u₀ : V} {m : ℕ}
    {F : Finset (Sym2 V)} [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀) (hFm : F.card = m)
    (hn : 4 ≤ Fintype.card V) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ Fintype.card V) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y) :
    0 ≤ ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y := by
  classical
  rw [(ollivierRicci_completeGraph_delete_star hF hFm hn hm1 hm2 hxy).1]
  exact div_nonneg (Nat.cast_nonneg _) (le_max_of_le_left (Nat.cast_nonneg _))

/-- For `K_n - [(n - 2) e]` (`n ≥ 4`), for any pair of neighboring vertices `x, y`,
`κ(x, y) = #(x, y) / max(d_x, d_y)` equals `(n - 3) / (n - 1)` for `(v_1, u_i)`,
`(n - 3) / (n - 2)` for `(u_i, u_j)`, and `0` for `(v_1, u₀)`. -/
theorem ollivierRicci_completeGraph_delete_star_max [DecidableEq V] {u₀ : V} {F : Finset (Sym2 V)}
    [DecidableRel ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj]
    (hF : (F : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).incidenceSet u₀)
    (hFm : F.card = Fintype.card V - 2) (hn : 4 ≤ Fintype.card V) {x y : V}
    (hxy : ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).Adj x y) :
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).commonNeighborCount x y : ℝ) /
        max (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree x : ℝ)
          (((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).degree y : ℝ) ∧
    ((⊤ : SimpleGraph V).deleteEdges (F : Set (Sym2 V))).ollivierRicci x y =
      if x = u₀ ∨ y = u₀ then 0
      else if s(u₀, x) ∉ F ∨ s(u₀, y) ∉ F then
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 1)
      else
        ((Fintype.card V : ℝ) - 3) / ((Fintype.card V : ℝ) - 2) := by
  classical
  have hm1 : 1 ≤ Fintype.card V - 2 := by omega
  have hm2 : Fintype.card V - 2 + 2 ≤ Fintype.card V := by omega
  obtain ⟨h1, h2⟩ := ollivierRicci_completeGraph_delete_star hF hFm hn hm1 hm2 hxy
  refine ⟨h1, ?_⟩
  rw [h2]
  have hmR : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; simp
  by_cases hxu₀ : x = u₀
  · simp [hxu₀, hmR]
  · by_cases hyu₀ : y = u₀
    · simp [hyu₀, hmR]
    · by_cases hxF : s(u₀, x) ∈ F <;> by_cases hyF : s(u₀, y) ∈ F
      · simp [hxu₀, hyu₀, hxF, hyF]
      · simp [hxu₀, hyu₀, hxF, hyF]
      · simp [hxu₀, hyu₀, hxF, hyF]
      · exfalso
        have hsub : insert u₀ (insert x (insert y (starLeafFinset u₀ F))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, starLeafFinset_card hF, hFm, Finset.card_univ] at hle
        · omega
        · simp [mem_starLeafFinset_iff, hyF]
        · simp only [Finset.mem_insert, mem_starLeafFinset_iff, not_or]; exact ⟨hxy.1, hxF⟩
        · simp [Ne.symm hxu₀, Ne.symm hyu₀, notMem_starLeafFinset_self hF]

/-- Concrete witness on `K_6 - [3e]`: deleting the three star edges `{0, 1}`, `{0, 2}`, and
`{0, 3}` incident to `0` in `K_6` yields a connected graph on `Fin 6` where `κ(4, 5) = 4/5`,
`κ(4, 1) = 3/5`, `κ(1, 2) = 3/4`, and `κ(4, 0) = 1/5`. -/
theorem witness_k6_delete_three_star :
    let F : Finset (Sym2 (Fin 6)) := {s(0, 1), s(0, 2), s(0, 3)}
    (F : Set (Sym2 (Fin 6))) ⊆ (⊤ : SimpleGraph (Fin 6)).incidenceSet 0 ∧ F.card = 3 ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Connected ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).ollivierRicci 4 5 =
        4 / 5 ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).ollivierRicci 4 1 =
        3 / 5 ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).ollivierRicci 1 2 =
        3 / 4 ∧
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).ollivierRicci 4 0 =
        1 / 5 := by
  intro F
  have hF : (F : Set (Sym2 (Fin 6))) ⊆ (⊤ : SimpleGraph (Fin 6)).incidenceSet 0 := by
    intro e he
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  have hFm : F.card = 3 := by decide
  have hconn : ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Connected :=
    connected_completeGraph_delete_star hF hFm (by norm_num)
  have h40 : (4 : Fin 6) ≠ 0 := by decide
  have h50 : (5 : Fin 6) ≠ 0 := by decide
  have h4F : s((0 : Fin 6), 4) ∉ F := by decide
  have h5F : s((0 : Fin 6), 5) ∉ F := by decide
  have h1F : s((0 : Fin 6), 1) ∈ F := by decide
  have h2F : s((0 : Fin 6), 2) ∈ F := by decide
  have hadj45 : ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Adj 4 5 := by
    decide
  have hadj41 : ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Adj 4 1 := by
    decide
  have hadj12 : ((⊤ : SimpleGraph (Fin 6)).deleteEdges (F : Set (Sym2 (Fin 6)))).Adj 1 2 := by
    decide
  refine ⟨hF, hFm, hconn, ?_, ?_, ?_, ?_⟩
  · have h := ollivierRicci_star_full_full hF (by norm_num) hadj45 h40 h4F h50 h5F
    norm_num at h
    exact h
  · have h := ollivierRicci_star_full_leaf hF (by norm_num) hadj41 h40 h4F h1F
    norm_num at h
    exact h
  · have h := ollivierRicci_star_leaf_leaf hF (by norm_num) hadj12 h1F h2F
    norm_num at h
    exact h
  · have h := ollivierRicci_star_full_center hF hFm (by norm_num) (by norm_num) (by norm_num)
      h40 h4F
    norm_num at h
    exact h

end StarStructure

end Papers.arxiv_2605_30830
