module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.LowerBound
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Papers.arxiv_2609_16955.ColoredWalk

/-!
# Three-Branch Centroid Gluing of Cladograms

This module constructs the three-branch centroid gluing operation `threeBranchGlue` on unrooted
cladograms, proves that its maximum minor split size equals the largest branch cardinality when no
branch exceeds half the leaves (`maxMinorSplit_threeBranchGlue`), and establishes full injectivity
on strictly ordered branch partitions and rooted branch subtrees (`threeBranchGlue_injective`) under
standard Lean axioms.

## Main declarations

- `threeBranchGlue`: glues three rooted cladogram branches `T₁ : Cladogram (insert 0 A₁)`,
  `T₂ : Cladogram (insert 0 A₂)`, `T₃ : Cladogram (insert 0 A₃)` across a nonempty
  pairwise-disjoint three-partition `(A₁, A₂, A₃)` of `Finset.Icc 1 n` at a single degree-`3`
  central vertex via `graftCladogram`.
- `maxMinorSplit_threeBranchGlue`: evaluates `maxMinorSplit = #A₁` whenever `#A₃ ≤ #A₂ ≤ #A₁` and
  `2 * #A₁ < n`.
- `threeBranchGlue_injective`: proves injectivity of `threeBranchGlue` in both `(A₁, A₂, A₃)` and
  `(T₁, T₂, T₃)` whenever `#A₃ < #A₂ < #A₁` and `2 * #A₁ < n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`), Section 1.3
(Theorem 1.1 `\label{thm: main mixing time cladograms}` lower-bound half, lines 715–722) and
Section 3.4 (line 2363), providing the three-branch centroid gluing construction used to establish
the cited quadratic lower bound of `[Aldous2000MixingCladograms, Section 2]`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open Finset PhylogeneticTree SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Three-Branch Centroid Gluing via `graftCladogram` -/

section ThreeBranchGlue

private abbrev threeColors : Finset ℕ := {1, 2, 3}

private lemma three_le_card_threeColors : 3 ≤ #threeColors := by decide

private noncomputable def threeSkeleton : Cladogram threeColors :=
  Classical.choice (Cladogram.nonempty_of_two_le_card (L := threeColors) (by decide))

private def threeBranchSets (A₁ A₂ A₃ : Finset ℕ) (i : ℕ) : Finset ℕ :=
  if i = 1 then A₁ else if i = 2 then A₂ else A₃

private lemma threeBranchSets_nonempty {A₁ A₂ A₃ : Finset ℕ}
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hne₃ : A₃.Nonempty) :
    ∀ i ∈ threeColors, (threeBranchSets A₁ A₂ A₃ i).Nonempty := by
  intro i hi
  simp only [threeColors, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [threeBranchSets, hne₁, hne₂, hne₃]

private lemma pairwiseDisjoint_threeBranchSets {A₁ A₂ A₃ : Finset ℕ}
    (hd₁₂ : Disjoint A₁ A₂) (hd₁₃ : Disjoint A₁ A₃) (hd₂₃ : Disjoint A₂ A₃) :
    (threeColors : Set ℕ).PairwiseDisjoint (threeBranchSets A₁ A₂ A₃) := by
  intro i hi j hj hij
  simp only [Finset.mem_coe, threeColors, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact (hij rfl).elim | exact hd₁₂ | exact hd₁₂.symm | exact hd₁₃ | exact hd₁₃.symm |
      exact hd₂₃ | exact hd₂₃.symm

private lemma biUnion_threeBranchSets {L A₁ A₂ A₃ : Finset ℕ} (hunion : A₁ ∪ A₂ ∪ A₃ = L) :
    threeColors.biUnion (threeBranchSets A₁ A₂ A₃) = L := by
  rw [← hunion]; ext x; simp [threeColors, threeBranchSets]

private def threeBranchTree {A₁ A₂ A₃ : Finset ℕ}
    (T₁ : Cladogram (insert 0 A₁)) (T₂ : Cladogram (insert 0 A₂))
    (T₃ : Cladogram (insert 0 A₃)) (i : threeColors) :
    Cladogram (insert 0 (threeBranchSets A₁ A₂ A₃ i.1)) :=
  if h1 : i.1 = 1 then T₁.cast (by simp [threeBranchSets, h1])
  else if h2 : i.1 = 2 then T₂.cast (by simp [threeBranchSets, h2])
  else T₃.cast (by simp [threeBranchSets, h1, h2])

/-- Glue three rooted cladogram branches `T₁`, `T₂`, `T₃` across a nonempty pairwise-disjoint
three-partition `(A₁, A₂, A₃)` of `Finset.Icc 1 n` at a single central degree-`3` vertex. -/
noncomputable def threeBranchGlue {n : ℕ} {A₁ A₂ A₃ : Finset ℕ}
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hne₃ : A₃.Nonempty)
    (hd₁₂ : Disjoint A₁ A₂) (hd₁₃ : Disjoint A₁ A₃) (hd₂₃ : Disjoint A₂ A₃)
    (hunion : A₁ ∪ A₂ ∪ A₃ = Finset.Icc 1 n)
    (T₁ : Cladogram (insert 0 A₁)) (T₂ : Cladogram (insert 0 A₂))
    (T₃ : Cladogram (insert 0 A₃)) : CladogramN n :=
  graftCladogram (by simp) threeColors three_le_card_threeColors (threeBranchSets A₁ A₂ A₃)
    (threeBranchSets_nonempty hne₁ hne₂ hne₃)
    (pairwiseDisjoint_threeBranchSets hd₁₂ hd₁₃ hd₂₃)
    (biUnion_threeBranchSets hunion)
    (threeBranchTree T₁ T₂ T₃) threeSkeleton

private lemma mem_graphSideLeaves_iff' {L : Finset ℕ}
    (G : SimpleGraph (CladogramVert L)) (u v : CladogramVert L) (x : {a : ℕ // a ∈ L}) :
    x ∈ graphSideLeaves G u v ↔ G.dist (.inl x) u < G.dist (.inl x) v := by
  classical
  change x ∈ Finset.univ.filter (fun y ↦ G.dist (.inl y) u < G.dist (.inl y) v) ↔ _
  simp

private lemma graphEdgeSplitSize_mk' {L : Finset ℕ}
    (G : SimpleGraph (CladogramVert L)) {u v : CladogramVert L} (h : s(u, v) ∈ G.edgeSet) :
    graphEdgeSplitSize G ⟨s(u, v), h⟩ =
      min #(graphSideLeaves G u v) #(graphSideLeaves G v u) := rfl

private lemma graphSideLeaves_mapIso {L : Finset ℕ}
    {G₁ G₂ : SimpleGraph (CladogramVert L)} (iso : LeafFixingIso G₁ G₂)
    (u v : CladogramVert L) :
    graphSideLeaves G₂ (iso u) (iso v) = graphSideLeaves G₁ u v := by
  ext x
  rw [mem_graphSideLeaves_iff', mem_graphSideLeaves_iff']
  conv_lhs => rw [← iso.map_inl x]
  change G₂.dist (iso.1 (.inl x)) (iso.1 u) < G₂.dist (iso.1 (.inl x)) (iso.1 v) ↔ _
  rw [iso.1.dist_eq, iso.1.dist_eq]

private lemma card_graphSideLeaves_add_symm' {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hT : G.IsTree) {u v : CladogramVert L}
    (hadj : G.Adj u v) :
    #(graphSideLeaves G u v) + #(graphSideLeaves G v u) = #L := by
  have hdisj : Disjoint (graphSideLeaves G u v) (graphSideLeaves G v u) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm ((mem_graphSideLeaves_iff' G u v _).mp h1) ((mem_graphSideLeaves_iff' G v u _).mp h2)
  have hun : graphSideLeaves G u v ∪ graphSideLeaves G v u = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_graphSideLeaves_iff', Finset.mem_univ, iff_true]
    rcases hT.dist_eq_dist_add_one_of_adj (.inl x) hadj with h | h <;> omega
  rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_coe]

private lemma mem_graphSideLeaves_iff_notMem_support {L : Finset ℕ}
    {G : SimpleGraph (CladogramVert L)} (hT : G.IsTree) {u v : CladogramVert L}
    (hadj : G.Adj u v) (x : {a : ℕ // a ∈ L}) :
    x ∈ graphSideLeaves G u v ↔ v ∉ (hT.uniquePath u (.inl x)).support := by
  have hd : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
  have h1 : G.dist v (.inl x) = G.dist (.inl x) v := SimpleGraph.dist_comm
  have h2 : G.dist u (.inl x) = G.dist (.inl x) u := SimpleGraph.dist_comm
  rw [mem_graphSideLeaves_iff', ← hT.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq]
  simp only [hd, h1, h2]
  rcases hT.dist_eq_dist_add_one_of_adj (.inl x) hadj with h | h <;> omega

private lemma card_filter_mem_subset {L B : Finset ℕ} (hB : B ⊆ L) :
    #(Finset.univ.filter fun x : {a : ℕ // a ∈ L} ↦ x.1 ∈ B) = #B := by
  classical
  have hmap : (Finset.univ.filter fun x : {a : ℕ // a ∈ L} ↦ x.1 ∈ B).map
      (Function.Embedding.subtype _) = B := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨b, _, hbB, hba⟩ ↦ hba ▸ hbB, fun ha ↦ ⟨a, hB ha, ha, rfl⟩⟩
  exact (Finset.card_map _).symm.trans (congrArg Finset.card hmap)

private noncomputable abbrev threeGraftH {L : Finset ℕ} {A : ℕ → Finset ℕ}
    (hAbi : threeColors.biUnion A = L) (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1))) :=
  graftSimpleGraph threeColors three_le_card_threeColors A hAbi T threeSkeleton

private noncomputable abbrev threeGraftEquiv {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L) {A : ℕ → Finset ℕ}
    (hAne : ∀ i ∈ threeColors, (A i).Nonempty)
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L) :=
  graftVertEquiv h0L threeColors three_le_card_threeColors A hAne hAdisj hAbi

private noncomputable abbrev threeGraftG {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L) {A : ℕ → Finset ℕ}
    (hAne : ∀ i ∈ threeColors, (A i).Nonempty)
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1))) :=
  (threeGraftH hAbi T).map (threeGraftEquiv h0L hAne hAdisj hAbi).toEmbedding

private def inThreeBranch {L : Finset ℕ} (A : ℕ → Finset ℕ) (i : threeColors) :
    GraftVert (L := L) threeColors A → Prop
  | .inl _ => False
  | .inr (.inl ⟨j, _⟩) => j = i
  | .inr (.inr x) => x.1 ∈ A i.1

private lemma fin_threeColors_sub_two_eq (k : Fin (#threeColors - 2)) : k = ⟨0, by decide⟩ := by
  let m := k.1
  have hm : m < #threeColors - 2 := k.2
  rw [show #threeColors - 2 = 1 by decide] at hm
  ext
  change m = 0
  omega

private lemma inThreeBranch_uniq {L : Finset ℕ} {A : ℕ → Finset ℕ}
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A)
    {j₁ j₂ : threeColors} {v : GraftVert (L := L) threeColors A}
    (h1 : inThreeBranch A j₁ v) (h2 : inThreeBranch A j₂ v) : j₁ = j₂ := by
  rcases v with k | (⟨j, m⟩ | x)
  · cases h1
  · exact h1.symm.trans h2
  · by_contra hne
    exact Finset.disjoint_left.mp (hAdisj j₁.2 j₂.2 (fun h ↦ hne (Subtype.ext h))) h1 h2

private lemma embed_inl_ne_zero {L : Finset ℕ} {A : ℕ → Finset ℕ}
    (hAbi : threeColors.biUnion A = L) (i : threeColors) {a : ℕ}
    (ha : a ∈ insert 0 (A i.1)) (ha0 : a ≠ 0) :
    embedColoredVert threeColors three_le_card_threeColors A hAbi i (.inl ⟨a, ha⟩) =
      .inr (.inr ⟨a, hAbi ▸ Finset.mem_biUnion.mpr
        ⟨i.1, i.2, (Finset.mem_insert.mp ha).resolve_left ha0⟩⟩) := by
  change (if h : a = 0 then _ else _) = _
  exact dite_eq_right ha0

private lemma inThreeBranch_embed {L : Finset ℕ} {A : ℕ → Finset ℕ}
    (hAbi : threeColors.biUnion A = L) (i : threeColors)
    {w : CladogramVert (insert 0 (A i.1))} (hw : w ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩) :
    inThreeBranch A i (embedColoredVert threeColors three_le_card_threeColors A hAbi i w) := by
  rcases w with ⟨a, ha⟩ | m
  · have ha0 : a ≠ 0 := fun h0 ↦ hw (congrArg Sum.inl (Subtype.ext h0))
    rw [embed_inl_ne_zero hAbi i ha ha0]
    exact (Finset.mem_insert.mp ha).resolve_left ha0
  · exact rfl

private noncomputable def threeBranchEmb {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L) {A : ℕ → Finset ℕ}
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1))) (i : threeColors) :
    (T i).reprGraph ↪g threeGraftH hAbi T := by
  let H := threeGraftH hAbi T
  let hGT := fun j : threeColors ↦ (T j).isCladogramGraph_reprGraph
  let z0 : ∀ j : threeColors, {x : ℕ // x ∈ insert 0 (A j.1)} :=
    fun _ ↦ ⟨0, Finset.mem_insert_self 0 _⟩
  let rT : ∀ j : threeColors, CladogramVert (insert 0 (A j.1)) :=
    fun j ↦ ((hGT j).existsUnique_adj_inl (z0 j)).choose
  let emb := embedColoredVert threeColors three_le_card_threeColors A hAbi
  have hrT_adj : ∀ j : threeColors, (T j).reprGraph.Adj (.inl (z0 j)) (rT j) :=
    fun j ↦ ((hGT j).existsUnique_adj_inl (z0 j)).choose_spec.1
  have hrT_uniq : ∀ (j : threeColors) (w : CladogramVert (insert 0 (A j.1))),
      (T j).reprGraph.Adj (.inl (z0 j)) w ↔ w = rT j := fun j w ↦
    ⟨fun hw ↦ ((hGT j).existsUnique_adj_inl (z0 j)).choose_spec.2 w hw, fun hw ↦ hw ▸ hrT_adj j⟩
  have hemb_inj : Function.Injective (emb i) := by
    intro w₁ w₂ h
    rcases w₁ with ⟨a₁, ha₁⟩ | m₁ <;> rcases w₂ with ⟨a₂, ha₂⟩ | m₂
    · by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
      · exact congrArg Sum.inl (Subtype.ext (h1.trans h2.symm))
      · subst h1; dsimp only [emb] at h; rw [embed_inl_ne_zero hAbi i ha₂ h2] at h; cases h
      · subst h2; dsimp only [emb] at h; rw [embed_inl_ne_zero hAbi i ha₁ h1] at h; cases h
      · dsimp only [emb] at h
        rw [embed_inl_ne_zero hAbi i ha₁ h1, embed_inl_ne_zero hAbi i ha₂ h2] at h
        exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj (Sum.inr.inj (Sum.inr.inj h))))
    · by_cases h1 : a₁ = 0
      · subst h1; cases h
      · dsimp only [emb] at h; rw [embed_inl_ne_zero hAbi i ha₁ h1] at h; cases h
    · by_cases h2 : a₂ = 0
      · subst h2; cases h
      · dsimp only [emb] at h; rw [embed_inl_ne_zero hAbi i ha₂ h2] at h; cases h
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj h))).2)
  have hadj_z0 : ∀ {w : CladogramVert (insert 0 (A i.1))}, w ≠ .inl (z0 i) →
      (H.Adj (emb i (.inl (z0 i))) (emb i w) ↔ (T i).reprGraph.Adj (.inl (z0 i)) w) := by
    intro w hw
    have hc0 : emb i (.inl (z0 i)) = .inl ⟨0, by decide⟩ := rfl
    rw [hc0, hrT_uniq i w]
    rcases hw_eq : emb i w with k | z
    · exfalso
      rcases w with ⟨a, ha⟩ | m
      · have ha0 : a ≠ 0 := fun h0 ↦ hw (congrArg Sum.inl (Subtype.ext h0))
        dsimp only [emb] at hw_eq; rw [embed_inl_ne_zero hAbi i ha ha0] at hw_eq; cases hw_eq
      · cases hw_eq
    · change (∃ j : threeColors, _ = (⟨0, by decide⟩ : Fin (#threeColors - 2)) ∧
          emb j (rT j) = .inr z) ↔ w = rT i
      refine ⟨?_, fun h ↦ ⟨i, fin_threeColors_sub_two_eq _, h ▸ hw_eq⟩⟩
      rintro ⟨j, _, hj⟩
      have hrTj_ne : rT j ≠ .inl (z0 j) := fun h0 ↦
        (T j).reprGraph.loopless.irrefl _ (h0 ▸ hrT_adj j)
      have h1 : inThreeBranch A j (.inr z) := hj ▸ inThreeBranch_embed hAbi j hrTj_ne
      have h2 : inThreeBranch A i (.inr z) := hw_eq ▸ inThreeBranch_embed hAbi i hw
      obtain rfl : j = i := inThreeBranch_uniq hAdisj h1 h2
      exact hemb_inj (hw_eq.trans hj.symm)
  refine ⟨⟨emb i, hemb_inj⟩, fun {w₁ w₂} ↦ ?_⟩
  change H.Adj (emb i w₁) (emb i w₂) ↔ (T i).reprGraph.Adj w₁ w₂
  by_cases hw₁ : w₁ = .inl (z0 i)
  · subst hw₁
    by_cases hw₂ : w₂ = .inl (z0 i)
    · subst hw₂; exact iff_of_false (H.loopless.irrefl _) ((T i).reprGraph.loopless.irrefl _)
    · exact hadj_z0 hw₂
  · by_cases hw₂ : w₂ = .inl (z0 i)
    · subst hw₂; rw [H.adj_comm, (T i).reprGraph.adj_comm]; exact hadj_z0 hw₁
    · rcases w₁ with ⟨a₁, ha₁⟩ | m₁ <;> rcases w₂ with ⟨a₂, ha₂⟩ | m₂
      · have ha1 : a₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
        have ha2 : a₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
        have ha1A : a₁ ∈ A i.1 := (Finset.mem_insert.mp ha₁).resolve_left ha1
        have ha2A : a₂ ∈ A i.1 := (Finset.mem_insert.mp ha₂).resolve_left ha2
        dsimp only [emb]
        rw [embed_inl_ne_zero hAbi i ha₁ ha1, embed_inl_ne_zero hAbi i ha₂ ha2]
        refine iff_of_false id fun hadj ↦ ?_
        by_cases hle1 : #(A i.1) ≤ 1
        · obtain rfl : a₁ = a₂ := Finset.card_le_one.mp hle1 a₁ ha1A a₂ ha2A
          exact (T i).reprGraph.loopless.irrefl _ hadj
        · have h0not : (0 : ℕ) ∉ A i.1 := fun h0 ↦
            h0L (hAbi ▸ Finset.mem_biUnion.mpr ⟨i.1, i.2, h0⟩)
          exact (hGT i).not_adj_inl_inl
            (by rw [Finset.card_insert_of_notMem h0not]; omega) ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hadj
      · have ha1 : a₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
        dsimp only [emb]; rw [embed_inl_ne_zero hAbi i ha₁ ha1]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(Finset.mem_insert.mp ha₁).resolve_left ha1, h⟩⟩
      · have ha2 : a₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
        dsimp only [emb]; rw [embed_inl_ne_zero hAbi i ha₂ ha2]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(Finset.mem_insert.mp ha₂).resolve_left ha2, h⟩⟩
      · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

private lemma exists_branch_edge_of_adj {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L) {A : ℕ → Finset ℕ}
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1)))
    {v₁ v₂ : GraftVert (L := L) threeColors A} (hadj : (threeGraftH hAbi T).Adj v₁ v₂) :
    ∃ (i : threeColors) (w₁ w₂ : CladogramVert (insert 0 (A i.1))),
      (T i).reprGraph.Adj w₁ w₂ ∧
      threeBranchEmb h0L hAdisj hAbi T i w₁ = v₁ ∧
      threeBranchEmb h0L hAdisj hAbi T i w₂ = v₂ := by
  rcases v₁ with k₁ | u₁
  · rcases v₂ with k₂ | u₂
    · rw [fin_threeColors_sub_two_eq k₁, fin_threeColors_sub_two_eq k₂] at hadj
      exact (threeSkeleton.reprGraph.loopless.irrefl _ hadj).elim
    · obtain ⟨i, _, hi⟩ := hadj
      rw [fin_threeColors_sub_two_eq k₁]
      exact ⟨i, .inl ⟨0, Finset.mem_insert_self 0 _⟩, _,
        (((T i).isCladogramGraph_reprGraph).existsUnique_adj_inl _).choose_spec.1, rfl, hi⟩
  · rcases v₂ with k₂ | u₂
    · obtain ⟨i, _, hi⟩ := hadj
      rw [fin_threeColors_sub_two_eq k₂]
      exact ⟨i, _, .inl ⟨0, Finset.mem_insert_self 0 _⟩,
        (((T i).isCladogramGraph_reprGraph).existsUnique_adj_inl _).choose_spec.1.symm, hi, rfl⟩
    · rcases u₁ with ⟨i₁, m₁⟩ | x₁ <;> rcases u₂ with ⟨i₂, m₂⟩ | x₂
      · obtain ⟨rfl, h⟩ := hadj; exact ⟨i₁, .inr m₁, .inr m₂, h, rfl, rfl⟩
      · obtain ⟨hx, h⟩ := hadj
        have hx0 : x₂.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ x₂.2)
        exact ⟨i₁, .inr m₁, .inl ⟨x₂.1, Finset.mem_insert_of_mem hx⟩, h, rfl,
          embed_inl_ne_zero hAbi i₁ (Finset.mem_insert_of_mem hx) hx0⟩
      · obtain ⟨hx, h⟩ := hadj
        have hx0 : x₁.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ x₁.2)
        exact ⟨i₂, .inl ⟨x₁.1, Finset.mem_insert_of_mem hx⟩, .inr m₂, h,
          embed_inl_ne_zero hAbi i₂ (Finset.mem_insert_of_mem hx) hx0, rfl⟩
      · exact False.elim hadj

private lemma uniquePath_emb_threeBranch {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L) {A : ℕ → Finset ℕ}
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1))) (hH : (threeGraftH hAbi T).IsTree)
    (i : threeColors) (w₁ w₂ : CladogramVert (insert 0 (A i.1))) :
    hH.uniquePath (threeBranchEmb h0L hAdisj hAbi T i w₁) (threeBranchEmb h0L hAdisj hAbi T i w₂) =
      (((T i).isCladogramGraph_reprGraph.isTree).uniquePath w₁ w₂).map
        (threeBranchEmb h0L hAdisj hAbi T i).toHom :=
  (hH.uniquePath_eq_of_isPath
    (Walk.IsPath.map (f := (threeBranchEmb h0L hAdisj hAbi T i).toHom)
      (threeBranchEmb h0L hAdisj hAbi T i).injective
      (((T i).isCladogramGraph_reprGraph.isTree).uniquePath_isPath w₁ w₂))).symm

private lemma uniquePath_cross_threeBranch {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L) {A : ℕ → Finset ℕ}
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1))) (hH : (threeGraftH hAbi T).IsTree)
    {i j : threeColors} (hij : i ≠ j) {w : CladogramVert (insert 0 (A i.1))}
    {v : CladogramVert (insert 0 (A j.1))} :
    let emb := threeBranchEmb h0L hAdisj hAbi T
    let c₀ : GraftVert (L := L) threeColors A := .inl ⟨0, by decide⟩
    hH.uniquePath (emb i w) (emb j v) =
      (hH.uniquePath (emb i w) c₀).append (hH.uniquePath c₀ (emb j v)) := by
  intro emb c₀
  symm
  refine hH.uniquePath_eq_of_isPath ?_
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨(hH.uniquePath_isPath _ _).support_nodup,
    (hH.uniquePath_isPath _ _).support_nodup.tail, ?_⟩
  intro z hz₁ z' hz₂ hzz'
  subst hzz'
  have hnodup₂ := (hH.uniquePath_isPath c₀ (emb j v)).support_nodup
  have hzc₀ : z ≠ c₀ := fun h ↦ by
    rw [h] at hz₂
    generalize emb j v = y at hz₂ hnodup₂
    cases hp : hH.uniquePath c₀ y with
    | nil => simp at hz₂
    | cons _ _ =>
      rw [hp, Walk.support_cons, List.tail_cons] at hz₂
      rw [hp, Walk.support_cons, List.nodup_cons] at hnodup₂
      exact hnodup₂.1 hz₂
  have hc₀_i : c₀ = emb i (.inl ⟨0, Finset.mem_insert_self 0 _⟩) := rfl
  have hc₀_j : c₀ = emb j (.inl ⟨0, Finset.mem_insert_self 0 _⟩) := rfl
  have hzi : inThreeBranch A i z := by
    rw [hc₀_i, uniquePath_emb_threeBranch h0L hAdisj hAbi T hH, Walk.support_map,
      List.mem_map] at hz₁
    obtain ⟨u, _, rfl⟩ := hz₁
    exact inThreeBranch_embed hAbi i fun hu ↦ hzc₀ (hu ▸ rfl)
  have hzj : inThreeBranch A j z := by
    have hz₂' := List.mem_of_mem_tail hz₂
    rw [hc₀_j, uniquePath_emb_threeBranch h0L hAdisj hAbi T hH, Walk.support_map,
      List.mem_map] at hz₂'
    obtain ⟨u, _, rfl⟩ := hz₂'
    exact inThreeBranch_embed hAbi j fun hu ↦ hzc₀ (hu ▸ rfl)
  exact hij (inThreeBranch_uniq hAdisj hzi hzj)

private lemma sideLeaves_subset_of_mem_path_zero {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    {A : ℕ → Finset ℕ} (hAne : ∀ i ∈ threeColors, (A i).Nonempty)
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1)))
    (i : threeColors) {w₁ w₂ : CladogramVert (insert 0 (A i.1))}
    (hadj : (T i).reprGraph.Adj w₁ w₂)
    (hanc : w₂ ∈ (((T i).isCladogramGraph_reprGraph.isTree).uniquePath w₁
      (.inl ⟨0, Finset.mem_insert_self 0 _⟩)).support)
    {x : {a : ℕ // a ∈ L}}
    (hx : x ∈ graphSideLeaves (threeGraftG h0L hAne hAdisj hAbi T)
      (threeGraftEquiv h0L hAne hAdisj hAbi (threeBranchEmb h0L hAdisj hAbi T i w₁))
      (threeGraftEquiv h0L hAne hAdisj hAbi (threeBranchEmb h0L hAdisj hAbi T i w₂))) :
    x.1 ∈ A i.1 := by
  let eqv := threeGraftEquiv h0L hAne hAdisj hAbi
  let H := threeGraftH hAbi T
  let G := threeGraftG h0L hAne hAdisj hAbi T
  let hG := isCladogramGraph_graftSimpleGraph h0L threeColors three_le_card_threeColors
    A hAne hAdisj hAbi T threeSkeleton
  let iso : H ≃g G := Iso.map eqv H
  have hH : H.IsTree := iso.isTree_iff.mpr hG.isTree
  let emb := threeBranchEmb h0L hAdisj hAbi T
  have hadjG : G.Adj (eqv (emb i w₁)) (eqv (emb i w₂)) :=
    iso.map_adj_iff.mpr ((emb i).map_adj_iff.mpr hadj)
  rw [mem_graphSideLeaves_iff_notMem_support hG.isTree hadjG] at hx
  by_contra hx_not
  have hxbi : x.1 ∈ threeColors.biUnion A := by rw [hAbi]; exact x.2
  obtain ⟨j₀, hj₀, hxj⟩ := Finset.mem_biUnion.mp hxbi
  let j : threeColors := ⟨j₀, hj₀⟩
  have hij : i ≠ j := fun h ↦ hx_not (h ▸ hxj)
  have hx0 : x.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ x.2)
  let xLeaf : CladogramVert (insert 0 (A j.1)) := .inl ⟨x.1, Finset.mem_insert_of_mem hxj⟩
  have hiso_x : iso (emb j xLeaf) = .inl x := by
    change eqv (embedColoredVert threeColors three_le_card_threeColors A hAbi j xLeaf) = .inl x
    rw [embed_inl_ne_zero hAbi j (Finset.mem_insert_of_mem hxj) hx0]; rfl
  apply hx
  change iso (emb i w₂) ∈ (hG.isTree.uniquePath (iso (emb i w₁)) (.inl x)).support
  rw [← hiso_x]
  have hpathG : hG.isTree.uniquePath (iso (emb i w₁)) (iso (emb j xLeaf)) =
      (hH.uniquePath (emb i w₁) (emb j xLeaf)).map iso.toHom :=
    (hG.isTree.uniquePath_eq_of_isPath
      (Walk.IsPath.map (f := iso.toHom) iso.injective (hH.uniquePath_isPath _ _))).symm
  rw [hpathG, uniquePath_cross_threeBranch h0L hAdisj hAbi T hH hij, Walk.support_map, List.mem_map]
  refine ⟨emb i w₂, (Walk.mem_support_append_iff _ _).mpr (.inl ?_), rfl⟩
  have hc0 : (.inl ⟨0, by decide⟩ : GraftVert (L := L) threeColors A) =
      emb i (.inl ⟨0, Finset.mem_insert_self 0 _⟩) := rfl
  rw [hc0, uniquePath_emb_threeBranch h0L hAdisj hAbi T hH, Walk.support_map, List.mem_map]
  exact ⟨w₂, hanc, rfl⟩

private lemma sideLeaves_central_eq {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    {A : ℕ → Finset ℕ} (hAne : ∀ i ∈ threeColors, (A i).Nonempty)
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1))) (i : threeColors) :
    let eqv := threeGraftEquiv h0L hAne hAdisj hAbi
    let rT := (((T i).isCladogramGraph_reprGraph).existsUnique_adj_inl
      ⟨0, Finset.mem_insert_self 0 _⟩).choose
    graphSideLeaves (threeGraftG h0L hAne hAdisj hAbi T)
        (eqv (threeBranchEmb h0L hAdisj hAbi T i rT)) (eqv (.inl ⟨0, by decide⟩)) =
      Finset.univ.filter fun x : {a : ℕ // a ∈ L} ↦ x.1 ∈ A i.1 := by
  classical
  intro eqv rT
  let H := threeGraftH hAbi T
  let G := threeGraftG h0L hAne hAdisj hAbi T
  let hG := isCladogramGraph_graftSimpleGraph h0L threeColors three_le_card_threeColors
    A hAne hAdisj hAbi T threeSkeleton
  let iso : H ≃g G := Iso.map eqv H
  have hH : H.IsTree := iso.isTree_iff.mpr hG.isTree
  let z0 : {x : ℕ // x ∈ insert 0 (A i.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
  let hGT := (T i).isCladogramGraph_reprGraph
  have hrT_adj : (T i).reprGraph.Adj (.inl z0) rT := (hGT.existsUnique_adj_inl z0).choose_spec.1
  have hrT_uniq : ∀ w, (T i).reprGraph.Adj (.inl z0) w → w = rT :=
    (hGT.existsUnique_adj_inl z0).choose_spec.2
  let emb := threeBranchEmb h0L hAdisj hAbi T i
  have hc0 : (.inl ⟨0, by decide⟩ : GraftVert (L := L) threeColors A) = emb (.inl z0) := rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ sideLeaves_subset_of_mem_path_zero h0L hAne hAdisj hAbi T i hrT_adj.symm
    (Walk.end_mem_support _) (hc0 ▸ hx), fun hxA ↦ ?_⟩
  have hx0 : x.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ x.2)
  let xLeaf : {y : ℕ // y ∈ insert 0 (A i.1)} := ⟨x.1, Finset.mem_insert_of_mem hxA⟩
  have hiso_x : iso (emb (.inl xLeaf)) = .inl x := by
    change eqv (embedColoredVert threeColors three_le_card_threeColors A hAbi i (.inl xLeaf)) =
      .inl x
    rw [embed_inl_ne_zero hAbi i xLeaf.2 hx0]; rfl
  have hadjG : G.Adj (eqv (emb rT)) (eqv (emb (.inl z0))) :=
    iso.map_adj_iff.mpr (emb.map_adj_iff.mpr hrT_adj.symm)
  rw [hc0, mem_graphSideLeaves_iff_notMem_support hG.isTree hadjG]
  change iso (emb (.inl z0)) ∉ (hG.isTree.uniquePath (iso (emb rT)) (.inl x)).support
  rw [← hiso_x]
  have hpathG : hG.isTree.uniquePath (iso (emb rT)) (iso (emb (.inl xLeaf))) =
      (hH.uniquePath (emb rT) (emb (.inl xLeaf))).map iso.toHom :=
    (hG.isTree.uniquePath_eq_of_isPath
      (Walk.IsPath.map (f := iso.toHom) iso.injective (hH.uniquePath_isPath _ _))).symm
  rw [hpathG, uniquePath_emb_threeBranch h0L hAdisj hAbi T hH]
  simp only [Walk.support_map, List.mem_map]
  rintro ⟨_, ⟨u, hu, rfl⟩, hu_eq⟩
  obtain rfl : u = .inl z0 := emb.injective (iso.injective hu_eq)
  generalize hy : (.inl xLeaf : CladogramVert (insert 0 (A i.1))) = y at hu
  have hp_ne : (.inl z0 : CladogramVert (insert 0 (A i.1))) ≠ y :=
    hy ▸ fun h ↦ hx0 (Subtype.mk.inj (Sum.inl.inj h)).symm
  cases hq : hGT.isTree.uniquePath (.inl z0) y with
  | nil => exact hp_ne rfl
  | @cons _ w _ hadj_zw rest =>
    obtain rfl : w = rT := hrT_uniq w hadj_zw
    have hmem_zx : rT ∈ (hGT.isTree.uniquePath (.inl z0) y).support := by
      rw [hq, Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support
    have hd1 := hGT.isTree.dist_add_dist_eq_of_mem_uniquePath_support hu
    have hd2 := hGT.isTree.dist_add_dist_eq_of_mem_uniquePath_support hmem_zx
    have ha1 : (T i).reprGraph.dist (.inl z0) rT = 1 := dist_eq_one_iff_adj.mpr hrT_adj
    have ha2 : (T i).reprGraph.dist rT (.inl z0) = 1 := dist_eq_one_iff_adj.mpr hrT_adj.symm
    omega

/-- The maximum minor split size of `threeBranchGlue` across `(A₁, A₂, A₃)` with
`#A₃ ≤ #A₂ ≤ #A₁` and `2 * #A₁ < n` equals `#A₁`. -/
theorem maxMinorSplit_threeBranchGlue {n : ℕ} {A₁ A₂ A₃ : Finset ℕ}
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hne₃ : A₃.Nonempty)
    (hd₁₂ : Disjoint A₁ A₂) (hd₁₃ : Disjoint A₁ A₃) (hd₂₃ : Disjoint A₂ A₃)
    (hunion : A₁ ∪ A₂ ∪ A₃ = Finset.Icc 1 n)
    (h₃₂ : #A₃ ≤ #A₂) (h₂₁ : #A₂ ≤ #A₁) (hhalf : 2 * #A₁ < n)
    (T₁ : Cladogram (insert 0 A₁)) (T₂ : Cladogram (insert 0 A₂))
    (T₃ : Cladogram (insert 0 A₃)) :
    maxMinorSplit (threeBranchGlue hne₁ hne₂ hne₃ hd₁₂ hd₁₃ hd₂₃ hunion T₁ T₂ T₃) = #A₁ := by
  classical
  have h0L : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  let A := threeBranchSets A₁ A₂ A₃
  have hAne := threeBranchSets_nonempty hne₁ hne₂ hne₃
  have hAdisj := pairwiseDisjoint_threeBranchSets hd₁₂ hd₁₃ hd₂₃
  have hAbi := biUnion_threeBranchSets hunion
  let T := threeBranchTree T₁ T₂ T₃
  let eqv := threeGraftEquiv h0L hAne hAdisj hAbi
  let G := threeGraftG h0L hAne hAdisj hAbi T
  let hG := isCladogramGraph_graftSimpleGraph h0L threeColors three_le_card_threeColors
    A hAne hAdisj hAbi T threeSkeleton
  let iso : threeGraftH hAbi T ≃g G := Iso.map eqv _
  have hAi_sub : ∀ i : threeColors, A i.1 ⊆ Finset.Icc 1 n := fun i ↦
    hAbi ▸ Finset.subset_biUnion_of_mem A i.2
  have hAi_le : ∀ i : threeColors, #(A i.1) ≤ #A₁ := by
    rintro ⟨i, hi⟩
    simp only [threeColors, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> [exact le_rfl; exact h₂₁; exact h₃₂.trans h₂₁]
  have hside_le : ∀ (i : threeColors) {w₁ w₂ : CladogramVert (insert 0 (A i.1))},
      (T i).reprGraph.Adj w₁ w₂ →
      (T i).reprGraph.dist (.inl ⟨0, Finset.mem_insert_self 0 _⟩) w₁ =
        (T i).reprGraph.dist (.inl ⟨0, Finset.mem_insert_self 0 _⟩) w₂ + 1 →
      #(graphSideLeaves G (eqv (threeBranchEmb h0L hAdisj hAbi T i w₁))
        (eqv (threeBranchEmb h0L hAdisj hAbi T i w₂))) ≤ #A₁ := by
    intro i w₁ w₂ hadjT hd
    let hGT := (T i).isCladogramGraph_reprGraph
    have hanc : w₂ ∈ (hGT.isTree.uniquePath w₁
        (.inl ⟨0, Finset.mem_insert_self 0 _⟩)).support := by
      rw [← hGT.isTree.isAncestor_def, hGT.isTree.isAncestor_iff_dist_add_dist_eq,
        dist_eq_one_iff_adj.mpr hadjT, (T i).reprGraph.dist_comm (u := w₁),
        (T i).reprGraph.dist_comm (u := w₂)]
      omega
    have hsub : graphSideLeaves G (eqv (threeBranchEmb h0L hAdisj hAbi T i w₁))
        (eqv (threeBranchEmb h0L hAdisj hAbi T i w₂)) ⊆
        Finset.univ.filter (fun x : {a : ℕ // a ∈ Finset.Icc 1 n} ↦ x.1 ∈ A i.1) :=
      fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        sideLeaves_subset_of_mem_path_zero h0L hAne hAdisj hAbi T i hadjT hanc hx⟩
    exact (Finset.card_le_card hsub).trans
      ((card_filter_mem_subset (hAi_sub i)).trans_le (hAi_le i))
  change maxMinorSplit (Cladogram.mk G hG) = #A₁
  refine le_antisymm ?_ ?_
  · rw [maxMinorSplit_def, Finset.sup_le_iff]
    intro e _
    obtain ⟨⟨e₁, he₁⟩, rfl⟩ := (Cladogram.edgeEquivOfMk rfl).surjective e
    rw [edgeMinorSplitSize_edgeEquivOfMk]
    induction e₁ using Sym2.ind with
    | h u₁ u₂ =>
      rw [graphEdgeSplitSize_mk']
      obtain ⟨v₁, rfl⟩ := eqv.surjective u₁
      obtain ⟨v₂, rfl⟩ := eqv.surjective u₂
      obtain ⟨i, w₁, w₂, hadjT, rfl, rfl⟩ :=
        exists_branch_edge_of_adj h0L hAdisj hAbi T (iso.map_adj_iff.mp he₁)
      rcases ((T i).isCladogramGraph_reprGraph).isTree.dist_eq_dist_add_one_of_adj
        (.inl ⟨0, Finset.mem_insert_self 0 _⟩) hadjT with hd | hd
      · exact (min_le_left _ _).trans (hside_le i hadjT hd)
      · exact (min_le_right _ _).trans (hside_le i hadjT.symm hd)
  · let i₁ : threeColors := ⟨1, by decide⟩
    let rT₁ := (((T i₁).isCladogramGraph_reprGraph).existsUnique_adj_inl
      ⟨0, Finset.mem_insert_self 0 _⟩).choose
    have hrT₁_adj : (T i₁).reprGraph.Adj (.inl ⟨0, Finset.mem_insert_self 0 _⟩) rT₁ :=
      (((T i₁).isCladogramGraph_reprGraph).existsUnique_adj_inl _).choose_spec.1
    let emb₁ := threeBranchEmb h0L hAdisj hAbi T i₁
    have hadjG : G.Adj (eqv (emb₁ rT₁)) (eqv (.inl ⟨0, by decide⟩)) :=
      iso.map_adj_iff.mpr (emb₁.map_adj_iff.mpr hrT₁_adj.symm)
    let e₁ : G.edgeSet := ⟨s(eqv (emb₁ rT₁), eqv (.inl ⟨0, by decide⟩)), G.mem_edgeSet.mpr hadjG⟩
    have hle := Finset.le_sup (f := edgeMinorSplitSize (Cladogram.mk G hG))
      (Finset.mem_univ (Cladogram.edgeEquivOfMk rfl e₁))
    rw [edgeMinorSplitSize_edgeEquivOfMk, graphEdgeSplitSize_mk'] at hle
    have hc1 : #(graphSideLeaves G (eqv (emb₁ rT₁)) (eqv (.inl ⟨0, by decide⟩))) = #A₁ := by
      rw [sideLeaves_central_eq h0L hAne hAdisj hAbi T i₁, card_filter_mem_subset (hAi_sub i₁)]
      rfl
    have hsum := card_graphSideLeaves_add_symm' (G := G) hG.isTree hadjG
    have hcardL : #(Finset.Icc 1 n) = n := by simp
    rw [hc1, hcardL] at hsum
    rw [hc1] at hle
    exact (show #A₁ ≤ min #A₁ _ by omega).trans hle

private lemma centroid_iff_forall_sideLeaves_lt {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    {A : ℕ → Finset ℕ} (hAne : ∀ i ∈ threeColors, (A i).Nonempty)
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (hhalf : ∀ i : threeColors, 2 * #(A i.1) < #L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1))) (idx : Fin (#L - 2)) :
    (∀ z, (threeGraftG h0L hAne hAdisj hAbi T).Adj (.inr idx) z →
        2 * #(graphSideLeaves (threeGraftG h0L hAne hAdisj hAbi T) z (.inr idx)) < #L) ↔
      (.inr idx : CladogramVert L) =
        threeGraftEquiv h0L hAne hAdisj hAbi (.inl ⟨0, by decide⟩) := by
  classical
  let eqv := threeGraftEquiv h0L hAne hAdisj hAbi
  let G := threeGraftG h0L hAne hAdisj hAbi T
  let hG := isCladogramGraph_graftSimpleGraph h0L threeColors three_le_card_threeColors
    A hAne hAdisj hAbi T threeSkeleton
  let iso : threeGraftH hAbi T ≃g G := Iso.map eqv _
  have hAi_sub : ∀ i : threeColors, A i.1 ⊆ L := fun i ↦
    hAbi ▸ Finset.subset_biUnion_of_mem A i.2
  refine ⟨fun hsmall ↦ ?_, fun heq z hadj ↦ ?_⟩
  · obtain ⟨u, hu⟩ := eqv.surjective (.inr idx)
    rcases u with k | (⟨i, m⟩ | x)
    · rw [← hu, fin_threeColors_sub_two_eq k]
    · exfalso
      let z0 : {y : ℕ // y ∈ insert 0 (A i.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
      let hGT := (T i).isCladogramGraph_reprGraph
      cases hq : hGT.isTree.uniquePath (.inr m) (.inl z0) with
      | @cons _ wp _ hadj_mp rest =>
        have hanc : wp ∈ (hGT.isTree.uniquePath (.inr m) (.inl z0)).support := by
          rw [hq, Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support
        let emb := threeBranchEmb h0L hAdisj hAbi T i
        have hembu : emb (.inr m) = .inr (.inl ⟨i, m⟩) := rfl
        have hadjG : G.Adj (.inr idx) (eqv (emb wp)) := by
          rw [← hu, ← hembu]; exact iso.map_adj_iff.mpr (emb.map_adj_iff.mpr hadj_mp)
        have hsub : graphSideLeaves G (eqv (emb (.inr m))) (eqv (emb wp)) ⊆
            Finset.univ.filter (fun y : {a : ℕ // a ∈ L} ↦ y.1 ∈ A i.1) :=
          fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y,
            sideLeaves_subset_of_mem_path_zero h0L hAne hAdisj hAbi T i hadj_mp hanc hy⟩
        have hle : #(graphSideLeaves G (.inr idx) (eqv (emb wp))) ≤ #(A i.1) := by
          rw [← hu, ← hembu]
          exact (Finset.card_le_card hsub).trans_eq (card_filter_mem_subset (hAi_sub i))
        have hsum := card_graphSideLeaves_add_symm' (G := G) hG.isTree hadjG
        have hlt : 2 * #(graphSideLeaves G (eqv (emb wp)) (.inr idx)) < #L :=
          hsmall (eqv (emb wp)) hadjG
        have hhi := hhalf i
        omega
    · have hinl : eqv (.inr (.inr x)) = .inl x := rfl
      rw [hinl] at hu; cases hu
  · rw [heq] at hadj ⊢
    obtain ⟨v, rfl⟩ := eqv.surjective z
    have hadjH : (threeGraftH hAbi T).Adj (.inl ⟨0, by decide⟩) v := iso.map_adj_iff.mp hadj
    rcases v with k | w
    · rw [fin_threeColors_sub_two_eq k] at hadjH
      exact (threeSkeleton.reprGraph.loopless.irrefl _ hadjH).elim
    · obtain ⟨i, _, hi⟩ := hadjH
      have hbr : (.inr w : GraftVert (L := L) threeColors A) =
          threeBranchEmb h0L hAdisj hAbi T i
            ((((T i).isCladogramGraph_reprGraph).existsUnique_adj_inl
              ⟨0, Finset.mem_insert_self 0 _⟩).choose) := hi.symm
      rw [hbr, sideLeaves_central_eq h0L hAne hAdisj hAbi T i, card_filter_mem_subset (hAi_sub i)]
      exact hhalf i

private lemma walk_inThreeBranch_of_notMem_c0 {L : Finset ℕ} {A : ℕ → Finset ℕ}
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A) (hAbi : threeColors.biUnion A = L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1))) (i : threeColors)
    {u v : GraftVert (L := L) threeColors A} (p : (threeGraftH hAbi T).Walk u v)
    (hu : inThreeBranch A i u)
    (hnot : (.inl ⟨0, by decide⟩ : GraftVert threeColors A) ∉ p.support) :
    inThreeBranch A i v := by
  induction p with
  | nil => exact hu
  | @cons a b c hab rest ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hnot
    refine ih ?_ hnot.2
    rcases a with k₁ | (⟨i₁, m₁⟩ | x₁) <;> rcases b with k₂ | (⟨i₂, m₂⟩ | x₂)
    · cases hu
    · cases hu
    · cases hu
    · exact (hnot.2 (fin_threeColors_sub_two_eq k₂ ▸ rest.start_mem_support)).elim
    · obtain ⟨rfl, _⟩ := hab; exact hu
    · obtain ⟨hx, _⟩ := hab; subst hu; exact hx
    · exact (hnot.2 (fin_threeColors_sub_two_eq k₂ ▸ rest.start_mem_support)).elim
    · obtain ⟨hx, _⟩ := hab; exact inThreeBranch_uniq (v := .inr (.inr x₁)) hAdisj hx hu
    · cases hab

private lemma threeGraft_branch_eq_of_iso {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    {A : ℕ → Finset ℕ} (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A)
    (hAbi : threeColors.biUnion A = L)
    (T T' : ∀ i : threeColors, Cladogram (insert 0 (A i.1)))
    (ψ : threeGraftH hAbi T ≃g threeGraftH hAbi T')
    (hψ_c0 : ψ (.inl ⟨0, by decide⟩) = .inl ⟨0, by decide⟩)
    (hψ_leaf : ∀ x : {a : ℕ // a ∈ L}, ψ (.inr (.inr x)) = .inr (.inr x))
    (i : threeColors)
    (hψ_rT : ψ (threeBranchEmb h0L hAdisj hAbi T i
        ((((T i).isCladogramGraph_reprGraph).existsUnique_adj_inl
          ⟨0, Finset.mem_insert_self 0 _⟩).choose)) =
      threeBranchEmb h0L hAdisj hAbi T' i
        ((((T' i).isCladogramGraph_reprGraph).existsUnique_adj_inl
          ⟨0, Finset.mem_insert_self 0 _⟩).choose)) :
    T i = T' i := by
  let c₀ : GraftVert (L := L) threeColors A := .inl ⟨0, by decide⟩
  let z0 : {x : ℕ // x ∈ insert 0 (A i.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
  let hGT := (T i).isCladogramGraph_reprGraph
  let hGT' := (T' i).isCladogramGraph_reprGraph
  let rT := (hGT.existsUnique_adj_inl z0).choose
  let rT' := (hGT'.existsUnique_adj_inl z0).choose
  have hrT_adj : (T i).reprGraph.Adj (.inl z0) rT := (hGT.existsUnique_adj_inl z0).choose_spec.1
  have hrT'_adj : (T' i).reprGraph.Adj (.inl z0) rT' :=
    (hGT'.existsUnique_adj_inl z0).choose_spec.1
  have hrT_uniq : ∀ w, (T i).reprGraph.Adj (.inl z0) w → w = rT :=
    (hGT.existsUnique_adj_inl z0).choose_spec.2
  let emb := threeBranchEmb h0L hAdisj hAbi T i
  let emb' := threeBranchEmb h0L hAdisj hAbi T' i
  have hemb0 : emb (.inl z0) = c₀ := rfl
  have hemb'0 : emb' (.inl z0) = c₀ := rfl
  have hrange : ∀ w : CladogramVert (insert 0 (A i.1)),
      ∃ w' : CladogramVert (insert 0 (A i.1)), emb' w' = ψ (emb w) := by
    intro w
    by_cases hw0 : w = .inl z0
    · subst hw0
      exact ⟨.inl z0, by rw [hemb0, hemb'0, hψ_c0]⟩
    · have hnot_z0 : .inl z0 ∉ (hGT.isTree.uniquePath rT w).support := by
        intro hmem
        cases hq : hGT.isTree.uniquePath (.inl z0) w with
        | nil => exact hw0 rfl
        | @cons _ u _ hadj_zu rest =>
          obtain rfl : u = rT := hrT_uniq u hadj_zu
          have hmem_zw : rT ∈ (hGT.isTree.uniquePath (.inl z0) w).support := by
            rw [hq, Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support
          have hd1 := hGT.isTree.dist_add_dist_eq_of_mem_uniquePath_support hmem
          have hd2 := hGT.isTree.dist_add_dist_eq_of_mem_uniquePath_support hmem_zw
          have ha1 : (T i).reprGraph.dist (.inl z0) rT = 1 := dist_eq_one_iff_adj.mpr hrT_adj
          have ha2 : (T i).reprGraph.dist rT (.inl z0) = 1 := dist_eq_one_iff_adj.mpr hrT_adj.symm
          omega
      let pH' := ((hGT.isTree.uniquePath rT w).map emb.toHom).map ψ.toHom
      have hnot_c0 : c₀ ∉ pH'.support := by
        simp only [pH', Walk.support_map, List.mem_map]
        rintro ⟨_, ⟨u, hu, rfl⟩, hψu⟩
        have hu_eq : u = .inl z0 :=
          emb.injective (ψ.injective (hψu.trans (hψ_c0.symm.trans (congrArg ψ hemb0.symm))))
        exact hnot_z0 (hu_eq ▸ hu)
      have hrT'_ne : rT' ≠ .inl z0 :=
        fun h0 ↦ (T' i).reprGraph.loopless.irrefl _ (h0 ▸ hrT'_adj)
      have hin_start : inThreeBranch A i (ψ (emb rT)) := by
        have hin' : inThreeBranch A i (emb' rT') := inThreeBranch_embed hAbi i hrT'_ne
        rwa [← hψ_rT] at hin'
      have hinw : inThreeBranch A i (ψ (emb w)) :=
        walk_inThreeBranch_of_notMem_c0 hAdisj hAbi T' i pH' hin_start hnot_c0
      rcases hdest : ψ (emb w) with k | (⟨j, m⟩ | x)
      · rw [hdest] at hinw; cases hinw
      · rw [hdest] at hinw; subst hinw; exact ⟨.inr m, rfl⟩
      · rw [hdest] at hinw
        have hx0 : x.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ x.2)
        exact ⟨.inl ⟨x.1, Finset.mem_insert_of_mem hinw⟩,
          embed_inl_ne_zero hAbi i (Finset.mem_insert_of_mem hinw) hx0⟩
  let gFun : CladogramVert (insert 0 (A i.1)) → CladogramVert (insert 0 (A i.1)) :=
    fun w ↦ (hrange w).choose
  have hg_spec : ∀ w, emb' (gFun w) = ψ (emb w) := fun w ↦ (hrange w).choose_spec
  have hg_inj : Function.Injective gFun := fun w₁ w₂ h ↦
    emb.injective (ψ.injective ((hg_spec w₁).symm.trans ((congrArg emb' h).trans (hg_spec w₂))))
  let gEquiv := Equiv.ofBijective gFun
    ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hg_inj, rfl⟩)
  have hg_adj : ∀ {w₁ w₂}, (T' i).reprGraph.Adj (gEquiv w₁) (gEquiv w₂) ↔
      (T i).reprGraph.Adj w₁ w₂ := fun {w₁ w₂} ↦ by
    rw [← emb'.map_adj_iff]
    change (threeGraftH hAbi T').Adj (emb' (gFun w₁)) (emb' (gFun w₂)) ↔ _
    rw [hg_spec w₁, hg_spec w₂, ψ.map_adj_iff, emb.map_adj_iff]
  rw [← (T i).mk_reprGraph, ← (T' i).mk_reprGraph, Cladogram.mk_eq_mk_iff]
  refine ⟨⟨⟨gEquiv, hg_adj⟩, fun y ↦ emb'.injective ?_⟩⟩
  change emb' (gFun (.inl y)) = emb' (.inl y)
  rw [hg_spec]
  by_cases hy0 : y.1 = 0
  · rw [show y = z0 from Subtype.ext hy0, hemb0, hemb'0]
    exact hψ_c0
  · change ψ (embedColoredVert threeColors three_le_card_threeColors A hAbi i (.inl y)) =
      embedColoredVert threeColors three_le_card_threeColors A hAbi i (.inl y)
    rw [embed_inl_ne_zero hAbi i y.2 hy0]
    exact hψ_leaf _

private lemma threeGraft_iso_data {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    {A A' : ℕ → Finset ℕ}
    (hAne : ∀ i ∈ threeColors, (A i).Nonempty) (hAne' : ∀ i ∈ threeColors, (A' i).Nonempty)
    (hAdisj : (threeColors : Set ℕ).PairwiseDisjoint A)
    (hAdisj' : (threeColors : Set ℕ).PairwiseDisjoint A')
    (hAbi : threeColors.biUnion A = L) (hAbi' : threeColors.biUnion A' = L)
    (hhalfA : ∀ i : threeColors, 2 * #(A i.1) < #L)
    (hhalfA' : ∀ i : threeColors, 2 * #(A' i.1) < #L)
    (T : ∀ i : threeColors, Cladogram (insert 0 (A i.1)))
    (T' : ∀ i : threeColors, Cladogram (insert 0 (A' i.1)))
    (isoG : LeafFixingIso (threeGraftG h0L hAne hAdisj hAbi T)
      (threeGraftG h0L hAne' hAdisj' hAbi' T')) :
    threeGraftEquiv h0L hAne' hAdisj' hAbi' (.inl ⟨0, by decide⟩) =
      isoG (threeGraftEquiv h0L hAne hAdisj hAbi (.inl ⟨0, by decide⟩)) ∧
    ∃ σ : threeColors → threeColors, Function.Injective σ ∧
      (∀ i : threeColors, A i.1 = A' (σ i).1) ∧
      (∀ i : threeColors,
        isoG (threeGraftEquiv h0L hAne hAdisj hAbi
          (threeBranchEmb h0L hAdisj hAbi T i
            ((((T i).isCladogramGraph_reprGraph).existsUnique_adj_inl
              ⟨0, Finset.mem_insert_self 0 _⟩).choose))) =
        threeGraftEquiv h0L hAne' hAdisj' hAbi'
          (threeBranchEmb h0L hAdisj' hAbi' T' (σ i)
            ((((T' (σ i)).isCladogramGraph_reprGraph).existsUnique_adj_inl
              ⟨0, Finset.mem_insert_self 0 _⟩).choose))) := by
  let eqv := threeGraftEquiv h0L hAne hAdisj hAbi
  let eqv' := threeGraftEquiv h0L hAne' hAdisj' hAbi'
  let G := threeGraftG h0L hAne hAdisj hAbi T
  let G' := threeGraftG h0L hAne' hAdisj' hAbi' T'
  let iso : threeGraftH hAbi T ≃g G := Iso.map eqv _
  let iso' : threeGraftH hAbi' T' ≃g G' := Iso.map eqv' _
  have hAi_sub : ∀ i : threeColors, A i.1 ⊆ L := fun i ↦
    hAbi ▸ Finset.subset_biUnion_of_mem A i.2
  have hA'i_sub : ∀ i : threeColors, A' i.1 ⊆ L := fun i ↦
    hAbi' ▸ Finset.subset_biUnion_of_mem A' i.2
  let c₀ : GraftVert (L := L) threeColors A := .inl ⟨0, by decide⟩
  let c'₀ : GraftVert (L := L) threeColors A' := .inl ⟨0, by decide⟩
  obtain ⟨idx₀, hcG⟩ : ∃ idx, eqv c₀ = .inr idx := by
    rcases h : eqv c₀ with x | idx
    · exact nomatch eqv.injective (h.trans (rfl : eqv (.inr (.inr x)) = .inl x).symm)
    · exact ⟨idx, rfl⟩
  obtain ⟨idx'₀, hisoGcG⟩ := isoG.exists_inr_eq idx₀
  have hisoG_cent : eqv' c'₀ = isoG (eqv c₀) := by
    symm
    rw [hcG, hisoGcG, ← centroid_iff_forall_sideLeaves_lt h0L hAne' hAdisj' hAbi' hhalfA' T' idx'₀]
    intro z' hz'
    rw [← hisoGcG, ← hcG] at hz' ⊢
    have hadjG : G.Adj (eqv c₀) (isoG.symm z') := by
      have h1 := (isoG.map_adj_iff (eqv c₀) (isoG.symm z')).mp
      rw [isoG.apply_symm_apply] at h1
      exact h1 hz'
    have hmap := graphSideLeaves_mapIso (G₁ := G) (G₂ := G') isoG (isoG.symm z') (eqv c₀)
    rw [isoG.apply_symm_apply] at hmap
    rw [hmap]
    rw [hcG] at hadjG ⊢
    exact (centroid_iff_forall_sideLeaves_lt h0L hAne hAdisj hAbi hhalfA T idx₀).mpr hcG.symm
      (isoG.symm z') hadjG
  let rT : ∀ i : threeColors, CladogramVert (insert 0 (A i.1)) :=
    fun i ↦ (((T i).isCladogramGraph_reprGraph).existsUnique_adj_inl
      ⟨0, Finset.mem_insert_self 0 _⟩).choose
  let rT' : ∀ i : threeColors, CladogramVert (insert 0 (A' i.1)) :=
    fun i ↦ (((T' i).isCladogramGraph_reprGraph).existsUnique_adj_inl
      ⟨0, Finset.mem_insert_self 0 _⟩).choose
  let emb := threeBranchEmb h0L hAdisj hAbi T
  let emb' := threeBranchEmb h0L hAdisj' hAbi' T'
  have hrT_adj : ∀ i : threeColors,
      (T i).reprGraph.Adj (.inl ⟨0, Finset.mem_insert_self 0 _⟩) (rT i) :=
    fun i ↦ (((T i).isCladogramGraph_reprGraph).existsUnique_adj_inl _).choose_spec.1
  have hσ_ex : ∀ i : threeColors, ∃ j : threeColors,
      isoG (eqv (emb i (rT i))) = eqv' (emb' j (rT' j)) := by
    intro i
    have hadjG : G.Adj (eqv c₀) (eqv (emb i (rT i))) :=
      iso.map_adj_iff.mpr ((emb i).map_adj_iff.mpr (hrT_adj i))
    have hadjG' : G'.Adj (eqv' c'₀) (isoG (eqv (emb i (rT i)))) :=
      hisoG_cent.symm ▸ (isoG.map_adj_iff _ _).mpr hadjG
    obtain ⟨v', hv'⟩ := eqv'.surjective (isoG (eqv (emb i (rT i))))
    rw [← hv'] at hadjG'
    have hadjH' : (threeGraftH hAbi' T').Adj c'₀ v' := iso'.map_adj_iff.mp hadjG'
    rcases v' with k | w
    · rw [fin_threeColors_sub_two_eq k] at hadjH'
      exact (threeSkeleton.reprGraph.loopless.irrefl _ hadjH').elim
    · obtain ⟨j, _, hj⟩ := hadjH'; exact ⟨j, hv'.symm.trans (congrArg eqv' hj.symm)⟩
  let σ : threeColors → threeColors := fun i ↦ (hσ_ex i).choose
  have hσ_spec : ∀ i : threeColors, isoG (eqv (emb i (rT i))) = eqv' (emb' (σ i) (rT' (σ i))) :=
    fun i ↦ (hσ_ex i).choose_spec
  have hσ_inj : Function.Injective σ := by
    intro i₁ i₂ h12
    have hemb_eq : emb i₁ (rT i₁) = emb i₂ (rT i₂) :=
      eqv.injective (isoG.injective ((hσ_spec i₁).trans (h12 ▸ (hσ_spec i₂).symm)))
    have hne1 : rT i₁ ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ :=
      fun h0 ↦ (T i₁).reprGraph.loopless.irrefl _ (h0 ▸ hrT_adj i₁)
    have hne2 : rT i₂ ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ :=
      fun h0 ↦ (T i₂).reprGraph.loopless.irrefl _ (h0 ▸ hrT_adj i₂)
    have hin2 : inThreeBranch A i₂ (emb i₂ (rT i₂)) := inThreeBranch_embed hAbi i₂ hne2
    rw [← hemb_eq] at hin2
    exact inThreeBranch_uniq hAdisj (inThreeBranch_embed hAbi i₁ hne1) hin2
  have hside_eq : ∀ i : threeColors,
      (Finset.univ.filter fun x : {a : ℕ // a ∈ L} ↦ x.1 ∈ A i.1) =
        Finset.univ.filter fun x : {a : ℕ // a ∈ L} ↦ x.1 ∈ A' (σ i).1 := fun i ↦ by
    rw [← sideLeaves_central_eq h0L hAne hAdisj hAbi T i,
      ← graphSideLeaves_mapIso (G₁ := G) (G₂ := G') isoG (eqv (emb i (rT i))) (eqv c₀),
      hσ_spec i, ← hisoG_cent, sideLeaves_central_eq h0L hAne' hAdisj' hAbi' T' (σ i)]
  have hset_σ : ∀ i : threeColors, A i.1 = A' (σ i).1 := fun i ↦ by
    have hs := hside_eq i
    ext a
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hm : (⟨a, hAi_sub i ha⟩ : {x : ℕ // x ∈ L}) ∈
          Finset.univ.filter (fun x : {x : ℕ // x ∈ L} ↦ x.1 ∈ A i.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      rw [hs] at hm
      exact (Finset.mem_filter.mp hm).2
    · have hm : (⟨a, hA'i_sub (σ i) ha⟩ : {x : ℕ // x ∈ L}) ∈
          Finset.univ.filter (fun x : {x : ℕ // x ∈ L} ↦ x.1 ∈ A' (σ i).1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      rw [← hs] at hm
      exact (Finset.mem_filter.mp hm).2
  exact ⟨hisoG_cent, σ, hσ_inj, hset_σ, hσ_spec⟩

private lemma threeBranchTree_eq_iff {A₁ A₂ A₃ : Finset ℕ}
    (T₁ T'₁ : Cladogram (insert 0 A₁)) (T₂ T'₂ : Cladogram (insert 0 A₂))
    (T₃ T'₃ : Cladogram (insert 0 A₃))
    (h : ∀ i : threeColors, threeBranchTree T₁ T₂ T₃ i = threeBranchTree T'₁ T'₂ T'₃ i) :
    T₁ = T'₁ ∧ T₂ = T'₂ ∧ T₃ = T'₃ :=
  ⟨(Cladogram.cast _).injective (h ⟨1, by decide⟩),
    (Cladogram.cast _).injective (h ⟨2, by decide⟩),
    (Cladogram.cast _).injective (h ⟨3, by decide⟩)⟩

/-- Three-branch centroid gluing is injective on both the ordered partition `(A₁, A₂, A₃)` (when
`#A₃ < #A₂ < #A₁` and `2 * #A₁ < n`) and the three rooted branch cladograms `(T₁, T₂, T₃)`. -/
theorem threeBranchGlue_injective {n : ℕ}
    {A₁ A₂ A₃ A'₁ A'₂ A'₃ : Finset ℕ}
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hne₃ : A₃.Nonempty)
    (hd₁₂ : Disjoint A₁ A₂) (hd₁₃ : Disjoint A₁ A₃) (hd₂₃ : Disjoint A₂ A₃)
    (hunion : A₁ ∪ A₂ ∪ A₃ = Finset.Icc 1 n)
    (h₃₂ : #A₃ < #A₂) (h₂₁ : #A₂ < #A₁) (hhalf : 2 * #A₁ < n)
    (T₁ : Cladogram (insert 0 A₁)) (T₂ : Cladogram (insert 0 A₂))
    (T₃ : Cladogram (insert 0 A₃))
    (hne'₁ : A'₁.Nonempty) (hne'₂ : A'₂.Nonempty) (hne'₃ : A'₃.Nonempty)
    (hd'₁₂ : Disjoint A'₁ A'₂) (hd'₁₃ : Disjoint A'₁ A'₃) (hd'₂₃ : Disjoint A'₂ A'₃)
    (hunion' : A'₁ ∪ A'₂ ∪ A'₃ = Finset.Icc 1 n)
    (h'₃₂ : #A'₃ < #A'₂) (h'₂₁ : #A'₂ < #A'₁) (h'half : 2 * #A'₁ < n)
    (T'₁ : Cladogram (insert 0 A'₁)) (T'₂ : Cladogram (insert 0 A'₂))
    (T'₃ : Cladogram (insert 0 A'₃))
    (heq : threeBranchGlue hne₁ hne₂ hne₃ hd₁₂ hd₁₃ hd₂₃ hunion T₁ T₂ T₃ =
      threeBranchGlue hne'₁ hne'₂ hne'₃ hd'₁₂ hd'₁₃ hd'₂₃ hunion' T'₁ T'₂ T'₃) :
    A₁ = A'₁ ∧ A₂ = A'₂ ∧ A₃ = A'₃ ∧
      HEq T₁ T'₁ ∧ HEq T₂ T'₂ ∧ HEq T₃ T'₃ := by
  have h0L : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hcardL : #(Finset.Icc 1 n) = n := by simp
  have hhalfA : ∀ i : threeColors,
      2 * #(threeBranchSets A₁ A₂ A₃ i.1) < #(Finset.Icc 1 n) := by
    rw [hcardL]; rintro ⟨i, hi⟩
    simp only [threeColors, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;>
      simp only [threeBranchSets, ↓reduceIte, Nat.reduceEqDiff] <;> omega
  have hhalfA' : ∀ i : threeColors,
      2 * #(threeBranchSets A'₁ A'₂ A'₃ i.1) < #(Finset.Icc 1 n) := by
    rw [hcardL]; rintro ⟨i, hi⟩
    simp only [threeColors, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;>
      simp only [threeBranchSets, ↓reduceIte, Nat.reduceEqDiff] <;> omega
  obtain ⟨isoG₀⟩ := Cladogram.mk_eq_mk_iff.mp heq
  obtain ⟨hcent₀, σ₀, hσ₀_inj, hset_σ₀, hspec₀⟩ :=
    threeGraft_iso_data h0L
      (threeBranchSets_nonempty hne₁ hne₂ hne₃)
      (threeBranchSets_nonempty hne'₁ hne'₂ hne'₃)
      (pairwiseDisjoint_threeBranchSets hd₁₂ hd₁₃ hd₂₃)
      (pairwiseDisjoint_threeBranchSets hd'₁₂ hd'₁₃ hd'₂₃)
      (biUnion_threeBranchSets hunion) (biUnion_threeBranchSets hunion')
      hhalfA hhalfA' (threeBranchTree T₁ T₂ T₃) (threeBranchTree T'₁ T'₂ T'₃) isoG₀
  let c1 : threeColors := ⟨1, by decide⟩
  let c2 : threeColors := ⟨2, by decide⟩
  let c3 : threeColors := ⟨3, by decide⟩
  have hσ₀_id : ∀ i : threeColors, σ₀ i = i := by
    have hc1 := congrArg Finset.card (hset_σ₀ c1)
    have hc2 := congrArg Finset.card (hset_σ₀ c2)
    have hc3 := congrArg Finset.card (hset_σ₀ c3)
    have hne12 : (σ₀ c1).1 ≠ (σ₀ c2).1 := fun h ↦ absurd (hσ₀_inj (Subtype.ext h)) (by decide)
    have hne13 : (σ₀ c1).1 ≠ (σ₀ c3).1 := fun h ↦ absurd (hσ₀_inj (Subtype.ext h)) (by decide)
    have hne23 : (σ₀ c2).1 ≠ (σ₀ c3).1 := fun h ↦ absurd (hσ₀_inj (Subtype.ext h)) (by decide)
    have hm1 := (σ₀ c1).2; have hm2 := (σ₀ c2).2; have hm3 := (σ₀ c3).2
    simp only [threeColors, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
    have h123 : (σ₀ c1).1 = 1 ∧ (σ₀ c2).1 = 2 ∧ (σ₀ c3).1 = 3 := by
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
        rcases hm3 with h3 | h3 | h3 <;>
        simp only [c1, c2, c3, h1, h2, h3, threeBranchSets, ↓reduceIte,
          Nat.reduceEqDiff] at hc1 hc2 hc3 hne12 hne13 hne23 <;> omega
    rintro ⟨k, hk⟩
    simp only [threeColors, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> [exact Subtype.ext h123.1;
      exact Subtype.ext h123.2.1; exact Subtype.ext h123.2.2]
  have hA1 : A₁ = A'₁ := by have h := hset_σ₀ c1; rw [hσ₀_id c1] at h; exact h
  have hA2 : A₂ = A'₂ := by have h := hset_σ₀ c2; rw [hσ₀_id c2] at h; exact h
  have hA3 : A₃ = A'₃ := by have h := hset_σ₀ c3; rw [hσ₀_id c3] at h; exact h
  subst hA1 hA2 hA3
  clear hcent₀ hspec₀ isoG₀ σ₀ hσ₀_inj hset_σ₀ hσ₀_id hhalfA'
  have heq_same :
      graftCladogram h0L threeColors three_le_card_threeColors (threeBranchSets A₁ A₂ A₃)
        (threeBranchSets_nonempty hne₁ hne₂ hne₃)
        (pairwiseDisjoint_threeBranchSets hd₁₂ hd₁₃ hd₂₃)
        (biUnion_threeBranchSets hunion) (threeBranchTree T₁ T₂ T₃) threeSkeleton =
      graftCladogram h0L threeColors three_le_card_threeColors (threeBranchSets A₁ A₂ A₃)
        (threeBranchSets_nonempty hne₁ hne₂ hne₃)
        (pairwiseDisjoint_threeBranchSets hd₁₂ hd₁₃ hd₂₃)
        (biUnion_threeBranchSets hunion) (threeBranchTree T'₁ T'₂ T'₃) threeSkeleton := heq
  have hTi_eq : ∀ i : threeColors,
      threeBranchTree T₁ T₂ T₃ i = threeBranchTree T'₁ T'₂ T'₃ i := by
    generalize threeBranchTree T₁ T₂ T₃ = T, threeBranchTree T'₁ T'₂ T'₃ = T' at heq_same ⊢
    let A := threeBranchSets A₁ A₂ A₃
    have hAne := threeBranchSets_nonempty hne₁ hne₂ hne₃
    have hAdisj := pairwiseDisjoint_threeBranchSets hd₁₂ hd₁₃ hd₂₃
    have hAbi := biUnion_threeBranchSets hunion
    let eqv := threeGraftEquiv h0L hAne hAdisj hAbi
    obtain ⟨isoG⟩ := Cladogram.mk_eq_mk_iff.mp heq_same
    obtain ⟨hcent, σ, hσ_inj, hset_σ, hσ_spec⟩ :=
      threeGraft_iso_data h0L hAne hAne hAdisj hAdisj hAbi hAbi hhalfA hhalfA T T' isoG
    have hσ_id : ∀ i : threeColors, σ i = i := by
      have hc1 := congrArg Finset.card (hset_σ c1)
      have hc2 := congrArg Finset.card (hset_σ c2)
      have hc3 := congrArg Finset.card (hset_σ c3)
      have hne12 : (σ c1).1 ≠ (σ c2).1 := fun h ↦ absurd (hσ_inj (Subtype.ext h)) (by decide)
      have hne13 : (σ c1).1 ≠ (σ c3).1 := fun h ↦ absurd (hσ_inj (Subtype.ext h)) (by decide)
      have hne23 : (σ c2).1 ≠ (σ c3).1 := fun h ↦ absurd (hσ_inj (Subtype.ext h)) (by decide)
      have hm1 := (σ c1).2; have hm2 := (σ c2).2; have hm3 := (σ c3).2
      simp only [threeColors, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
      have h123 : (σ c1).1 = 1 ∧ (σ c2).1 = 2 ∧ (σ c3).1 = 3 := by
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
          rcases hm3 with h3 | h3 | h3 <;>
          simp only [c1, c2, c3, h1, h2, h3, threeBranchSets, ↓reduceIte,
            Nat.reduceEqDiff] at hc1 hc2 hc3 hne12 hne13 hne23 <;> omega
      rintro ⟨k, hk⟩
      simp only [threeColors, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> [exact Subtype.ext h123.1;
        exact Subtype.ext h123.2.1; exact Subtype.ext h123.2.2]
    let iso : threeGraftH hAbi T ≃g threeGraftG h0L hAne hAdisj hAbi T := Iso.map eqv _
    let iso' : threeGraftH hAbi T' ≃g threeGraftG h0L hAne hAdisj hAbi T' := Iso.map eqv _
    let ψ : threeGraftH hAbi T ≃g threeGraftH hAbi T' := iso.trans (isoG.1.trans iso'.symm)
    have hψ_c0 : ψ (.inl ⟨0, by decide⟩) = .inl ⟨0, by decide⟩ := by
      change eqv.symm (isoG (eqv (.inl ⟨0, by decide⟩))) = .inl ⟨0, by decide⟩
      rw [← hcent, eqv.symm_apply_apply]
    have hψ_leaf : ∀ x : {a : ℕ // a ∈ Finset.Icc 1 n}, ψ (.inr (.inr x)) = .inr (.inr x) := by
      intro x
      change eqv.symm (isoG (eqv (.inr (.inr x)))) = .inr (.inr x)
      have hinl : eqv (.inr (.inr x)) = .inl x := rfl
      rw [hinl, isoG.map_inl x, ← hinl, eqv.symm_apply_apply]
    intro i
    refine threeGraft_branch_eq_of_iso h0L hAdisj hAbi T T' ψ hψ_c0 hψ_leaf i ?_
    change eqv.symm (isoG (eqv _)) = _
    have hspec := hσ_spec i
    rw [hσ_id i] at hspec
    rw [hspec, eqv.symm_apply_apply]
  obtain ⟨rfl, rfl, rfl⟩ := threeBranchTree_eq_iff T₁ T'₁ T₂ T'₂ T₃ T'₃ hTi_eq
  exact ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end ThreeBranchGlue

end Papers.arxiv_2609_16955
