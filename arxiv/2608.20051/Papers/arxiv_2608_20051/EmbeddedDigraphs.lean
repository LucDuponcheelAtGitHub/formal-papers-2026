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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import Papers.arxiv_2608_20051.BlockTriangularForm
public import Papers.arxiv_2608_20051.ExcessiveAtomic

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic

/-!
# Embedded Directed Graphs, Strong Connectivity vs. Atomicity, and SCC--BTF Correspondence

Formalizes Section 5.6 (Remark 5.47, Definition 5.48, Proposition 5.49, Corollary 5.50,
lines 1220--1282) of `GridModelFinal_rev.tex` in Lean with standard Lean axioms:
`IsEmbeddingBrick`, `matchRow`/`matchCol`/`matchEquiv`, `embeddedDigraph`,
`orientedMatchingDigraph`, `embeddingGraph`/`embeddingBrick` (Proposition 5.49), SCC--BTF
correspondence (`exists_scc_btf_of_perfectMatching`, `mem_blocks_iff_exists_sccBrick`,
`mem_scc_iff_of_isBTF_balanced_atomic`, `isBTF_perm_iff_condensation`), sound Corollary 5.50,
and the $K_{3,3} - e$ counterexample (`k33MinusEdge_embeddedDigraph_noninjective`).

## Formalization Notes

- Section 5.6 (Remark 5.47, Corollary 5.50, `arXiv:2608.20051` lines 1236--1238, 1279--1281):
  claim distinct size-`n` matchings in an $n \times n$ excessive brick yield distinct embedded
  digraphs. On `k33MinusEdgeBrick` ($K_{3,3} - e$ on `Fin 6`, minus `(0, 3)`), flipping
  `{4, 5} × {0, 1}` gives `M₁ ≠ M₂` of size `3` with identical `embeddedDigraph`
  (`k33MinusEdge_embeddedDigraph_noninjective`). The sound part holds
  (`IsExcessive.isStronglyConnected_embeddedDigraph`).
-/

public section
namespace Papers.arxiv_2608_20051

section EmbeddingBrickAndMatchings
variable {V : Type*}

/-- An *embedding brick* is a balanced, non-deficient brick. -/
def IsEmbeddingBrick (G : SimpleGraph V) (T₀ : Brick V) : Prop :=
  T₀.IsBalanced ∧ ¬ IsDeficient G T₀
theorem isEmbeddingBrick_def (G : SimpleGraph V) (T₀ : Brick V) :
    IsEmbeddingBrick G T₀ ↔ T₀.IsBalanced ∧ ¬ IsDeficient G T₀ := Iff.rfl
@[simp, grind =] theorem isEmbeddingBrick_iff {G : SimpleGraph V} {T₀ : Brick V} :
    IsEmbeddingBrick G T₀ ↔ T₀.col.card = T₀.row.card ∧ ¬ IsDeficient G T₀ := by
  rw [isEmbeddingBrick_def, Brick.isBalanced_iff]

/-- Every isolated-free embedding brick admits a perfect grid matching of size `T₀.col.card`. -/
theorem IsEmbeddingBrick.exists_perfectGridMatching {G : SimpleGraph V} {T₀ : Brick V}
    (h : IsEmbeddingBrick G T₀) (hno : NoIsolated G T₀) :
    ∃ M : Finset (V × V), IsGridMatching G T₀ M ∧ M.card = T₀.col.card :=
  let ⟨M, hM, hc⟩ := (exists_isGridMatching_card_small_iff_satisfiesHoleCondition hno).mpr
    ((satisfiesHoleCondition_iff_not_isDeficient G T₀).mpr h.2)
  ⟨M, hM, hc.trans (T₀.small_of_le h.1.le)⟩

/-- A balanced brick admitting a grid matching of size `T₀.col.card` is an embedding brick. -/
theorem isEmbeddingBrick_of_isGridMatching_card_col {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) : IsEmbeddingBrick G T₀ :=
  ⟨hbal, (satisfiesHoleCondition_iff_not_isDeficient G T₀).mp
    ((exists_isGridMatching_card_small_iff_satisfiesHall G T₀).mp
      ⟨M, hM, hc.trans (T₀.small_of_le hbal.le).symm⟩).satisfiesHoleCondition⟩

/-- The row partner assigned to a column vertex `x` by `M` (returning `x` if unmatched). -/
noncomputable def matchRow (M : Finset (V × V)) (x : V) : V := by
  classical exact if h : ∃ y, (y, x) ∈ M then Classical.choose h else x
/-- The column partner assigned to a row vertex `y` by `M` (returning `y` if unmatched). -/
noncomputable def matchCol (M : Finset (V × V)) (y : V) : V := by
  classical exact if h : ∃ x, (y, x) ∈ M then Classical.choose h else y
theorem matchRow_def (M : Finset (V × V)) (x : V) : matchRow M x =
    @dite _ (∃ y, (y, x) ∈ M) (Classical.propDecidable _) (fun h ↦ Classical.choose h)
      (fun _ ↦ x) := by classical rfl
theorem matchCol_def (M : Finset (V × V)) (y : V) : matchCol M y =
    @dite _ (∃ x, (y, x) ∈ M) (Classical.propDecidable _) (fun h ↦ Classical.choose h)
      (fun _ ↦ y) := by classical rfl

theorem matchRow_eq_of_mem {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hM : IsGridMatching G T₀ M) {y x : V} (hyx : (y, x) ∈ M) : matchRow M x = y := by
  classical dsimp only [matchRow]; split_ifs with h
  exacts [congrArg Prod.fst (hM.injOn_snd (Classical.choose_spec h) hyx rfl), (h ⟨y, hyx⟩).elim]
theorem matchCol_eq_of_mem {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hM : IsGridMatching G T₀ M) {y x : V} (hyx : (y, x) ∈ M) : matchCol M y = x := by
  classical dsimp only [matchCol]; split_ifs with h
  exacts [congrArg Prod.snd (hM.injOn_fst (Classical.choose_spec h) hyx rfl), (h ⟨x, hyx⟩).elim]
theorem matchRow_spec {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) :
    ∀ x ∈ T₀.col, (matchRow M x, x) ∈ M := fun x hx ↦ by
  classical
  have himg := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun _ h ↦ (hM.1 _ h).2.1)
    (by rw [Finset.card_image_of_injOn hM.injOn_snd, hc])
  obtain ⟨_, hyx, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx); rwa [matchRow_eq_of_mem hM hyx]
theorem matchCol_spec {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) :
    ∀ y ∈ T₀.row, (y, matchCol M y) ∈ M := fun y hy ↦ by
  classical
  have himg := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun _ h ↦ (hM.1 _ h).1)
    (by rw [Finset.card_image_of_injOn hM.injOn_fst, hc, hbal])
  obtain ⟨_, hyx, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hy); rwa [matchCol_eq_of_mem hM hyx]
theorem matchRow_mem_row {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) {x : V} (hx : x ∈ T₀.col) :
    matchRow M x ∈ T₀.row := (hM.1 _ (matchRow_spec hM hc x hx)).1
theorem matchCol_mem_col {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    {y : V} (hy : y ∈ T₀.row) : matchCol M y ∈ T₀.col :=
  (hM.1 _ (matchCol_spec hbal hM hc y hy)).2.1
theorem matchRow_adj {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) {x : V} (hx : x ∈ T₀.col) :
    G.Adj (matchRow M x) x := (hM.1 _ (matchRow_spec hM hc x hx)).2.2.symm
theorem matchCol_matchRow {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) {x : V} (hx : x ∈ T₀.col) :
    matchCol M (matchRow M x) = x := matchCol_eq_of_mem hM (matchRow_spec hM hc x hx)
theorem matchRow_matchCol {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    {y : V} (hy : y ∈ T₀.row) : matchRow M (matchCol M y) = y :=
  matchRow_eq_of_mem hM (matchCol_spec hbal hM hc y hy)
theorem matchRow_injOn {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) :
    Set.InjOn (matchRow M) (T₀.col : Set V) := fun _ hx₁ _ hx₂ hEq ↦
  (matchCol_matchRow hM hc hx₁).symm.trans ((congrArg _ hEq).trans (matchCol_matchRow hM hc hx₂))

/-- A balanced brick admitting a grid matching of size `T₀.col.card` has no isolated vertices. -/
theorem noIsolated_of_isGridMatching_card_col {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) : NoIsolated G T₀ :=
  ⟨fun _ hx ↦ ⟨_, matchRow_mem_row hM hc hx, (matchRow_adj hM hc hx).symm⟩,
    fun y hy ↦ ⟨_, matchCol_mem_col hbal hM hc hy, (hM.1 _ (matchCol_spec hbal hM hc y hy)).2.2⟩⟩

/-- Bijection `T₀.col ≃ T₀.row` induced by a perfect grid matching `M`. -/
noncomputable def matchEquiv {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) :
    T₀.col ≃ T₀.row where
  toFun x := ⟨matchRow M x.1, matchRow_mem_row hM hc x.2⟩
  invFun y := ⟨matchCol M y.1, matchCol_mem_col hbal hM hc y.2⟩
  left_inv x := Subtype.ext (matchCol_matchRow hM hc x.2)
  right_inv y := Subtype.ext (matchRow_matchCol hbal hM hc y.2)
@[simp] theorem matchEquiv_apply {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (x : T₀.col) : (matchEquiv hbal hM hc x : V) = matchRow M x.1 := by rfl
@[simp] theorem matchEquiv_symm_apply {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (y : T₀.row) : ((matchEquiv hbal hM hc).symm y : V) = matchCol M y.1 := by rfl
end EmbeddingBrickAndMatchings

section EmbeddedDigraphDef
variable {V : Type*}

/-- The *embedded directed graph* of `T₀` with respect to `M`, on
`T₀.col` with arc `u → v` iff `u ≠ v` and `(matchRow M u.1, v.1)` is a dot. -/
noncomputable def embeddedDigraph (G : SimpleGraph V) (T₀ : Brick V) (M : Finset (V × V)) :
    Digraph T₀.col where Adj u v := u ≠ v ∧ G.Adj (matchRow M u.1) v.1
theorem embeddedDigraph_def (G : SimpleGraph V) (T₀ : Brick V) (M : Finset (V × V)) :
    embeddedDigraph G T₀ M = ⟨fun u v ↦ u ≠ v ∧ G.Adj (matchRow M u.1) v.1⟩ := by rfl
@[simp, grind =] theorem embeddedDigraph_adj (G : SimpleGraph V) (T₀ : Brick V)
    (M : Finset (V × V)) (u v : T₀.col) :
    (embeddedDigraph G T₀ M).Adj u v ↔ u ≠ v ∧ G.Adj (matchRow M u.1) v.1 := Iff.rfl
@[simp] theorem isLoopless_embeddedDigraph (G : SimpleGraph V) (T₀ : Brick V)
    (M : Finset (V × V)) : (embeddedDigraph G T₀ M).IsLoopless := fun _ h ↦ h.1 rfl

/-- The alternating orientation $H^*$ of `brickGraph G T₀` associated to `M`. -/
def orientedMatchingDigraph (G : SimpleGraph V) (T₀ : Brick V) (M : Finset (V × V)) :
    Digraph V where
  Adj u v := (u ∈ T₀.col ∧ v ∈ T₀.row ∧ G.Adj u v ∧ (v, u) ∈ M) ∨
    (u ∈ T₀.row ∧ v ∈ T₀.col ∧ G.Adj u v ∧ (u, v) ∉ M)
theorem orientedMatchingDigraph_def (G : SimpleGraph V) (T₀ : Brick V) (M : Finset (V × V)) :
    orientedMatchingDigraph G T₀ M =
      ⟨fun u v ↦ (u ∈ T₀.col ∧ v ∈ T₀.row ∧ G.Adj u v ∧ (v, u) ∈ M) ∨
        (u ∈ T₀.row ∧ v ∈ T₀.col ∧ G.Adj u v ∧ (u, v) ∉ M)⟩ := by rfl
@[simp, grind =] theorem orientedMatchingDigraph_adj (G : SimpleGraph V) (T₀ : Brick V)
    (M : Finset (V × V)) (u v : V) : (orientedMatchingDigraph G T₀ M).Adj u v ↔
      (u ∈ T₀.col ∧ v ∈ T₀.row ∧ G.Adj u v ∧ (v, u) ∈ M) ∨
        (u ∈ T₀.row ∧ v ∈ T₀.col ∧ G.Adj u v ∧ (u, v) ∉ M) := Iff.rfl

/-- `orientedMatchingDigraph G T₀ M` is a digraph orientation of `brickGraph G T₀`. -/
theorem orientedMatchingDigraph_isOrientationOf (G : SimpleGraph V) (T₀ : Brick V)
    (M : Finset (V × V)) :
    (orientedMatchingDigraph G T₀ M).IsOrientationOf (brickGraph G T₀) := by
  classical
  rw [Digraph.isOrientationOf_iff]; refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · rcases huv with ⟨_, _, _, hm⟩ | ⟨_, _, _, hnm⟩ <;>
      rcases hvu with ⟨_, _, _, _⟩ | ⟨_, _, _, hnm'⟩
    exacts [T₀.notMem_row_of_mem_col ‹_› ‹_›, hnm' hm, hnm ‹_›,
      T₀.notMem_row_of_mem_col ‹_› ‹_›]
  · ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      orientedMatchingDigraph_adj, brickGraph_adj]
    have hs := G.adj_comm u v
    exact ⟨fun ⟨_, h⟩ ↦ by rcases h with (h | h) | (h | h) <;> tauto,
      fun ⟨hadj, hp⟩ ↦ ⟨hadj.ne, by rcases hp with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto⟩⟩

/-- Under `IsAmbientGraph G T₀`, `orientedMatchingDigraph G T₀ M` is an orientation of `G`. -/
theorem orientedMatchingDigraph_isOrientationOf_of_isAmbientGraph {G : SimpleGraph V}
    {T₀ : Brick V} (hamb : IsAmbientGraph G T₀) (M : Finset (V × V)) :
    (orientedMatchingDigraph G T₀ M).IsOrientationOf G := by
  simpa only [brickGraph_eq_self_of_isBipartiteWith hamb.1] using
    orientedMatchingDigraph_isOrientationOf G T₀ M

/-- Contraction relation between `embeddedDigraph` and `orientedMatchingDigraph` (`H*`). -/
theorem embeddedDigraph_adj_iff_orientedMatchingDigraph {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (u v : T₀.col) : (embeddedDigraph G T₀ M).Adj u v ↔
      u ≠ v ∧ (orientedMatchingDigraph G T₀ M).Adj (matchRow M u.1) v.1 := by
  rw [embeddedDigraph_adj, orientedMatchingDigraph_adj]
  refine and_congr_right fun hne ↦ ⟨fun hadj ↦ .inr ⟨matchRow_mem_row hM hc u.2, v.2, hadj,
    fun hm ↦ hne (Subtype.ext (congrArg Prod.snd
      (hM.injOn_fst hm (matchRow_spec hM hc u.1 u.2) rfl).symm))⟩,
    fun h ↦ h.elim (fun ⟨hC, _⟩ ↦ (T₀.notMem_row_of_mem_col hC
      (matchRow_mem_row hM hc u.2)).elim) fun ⟨_, _, hadj, _⟩ ↦ hadj⟩

private lemma reflTransGen_orientedMatching_step {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) {u : T₀.col} {w : V}
    (hreach : Relation.ReflTransGen (orientedMatchingDigraph G T₀ M).Adj u.1 w) :
    (∀ hw : w ∈ T₀.col, Relation.ReflTransGen (embeddedDigraph G T₀ M).Adj u ⟨w, hw⟩) ∧
      (∀ hw : w ∈ T₀.row, Relation.ReflTransGen (embeddedDigraph G T₀ M).Adj u
        ⟨matchCol M w, matchCol_mem_col hbal hM hc hw⟩) := by
  induction hreach with
  | refl => exact ⟨fun _ ↦ .refl, fun huR ↦ (T₀.notMem_row_of_mem_col u.2 huR).elim⟩
  | @tail a b _ hab ih =>
    rcases (orientedMatchingDigraph_adj G T₀ M a b).mp hab with
      ⟨haC, hbR, _, hm⟩ | ⟨haR, hbC, hadj, hnm⟩
    · exact ⟨fun hbC ↦ (T₀.notMem_row_of_mem_col hbC hbR).elim,
        fun _ ↦ by simpa only [matchCol_eq_of_mem hM hm] using ih.1 haC⟩
    · exact ⟨fun _ ↦ (ih.2 haR).tail ((embeddedDigraph_adj G T₀ M _ ⟨b, hbC⟩).mpr
          ⟨fun hEq ↦ hnm (Subtype.mk.inj hEq ▸ matchCol_spec hbal hM hc a haR),
            (matchRow_matchCol hbal hM hc haR).symm ▸ hadj⟩),
        fun hbR ↦ (T₀.notMem_row_of_mem_col hbC hbR).elim⟩

/-- Directed reachability between column vertices agrees in `embeddedDigraph` and
`orientedMatchingDigraph`. -/
theorem reflTransGen_embeddedDigraph_iff_orientedMatchingDigraph {G : SimpleGraph V}
    {T₀ : Brick V} {M : Finset (V × V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) (u v : T₀.col) :
    Relation.ReflTransGen (embeddedDigraph G T₀ M).Adj u v ↔
      Relation.ReflTransGen (orientedMatchingDigraph G T₀ M).Adj u.1 v.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (reflTransGen_orientedMatching_step hbal hM hc h).1 v.2⟩
  induction h with
  | refl => exact .refl
  | @tail w z _ hwz ih =>
    exact (ih.tail ((orientedMatchingDigraph_adj G T₀ M w.1 _).mpr (.inl ⟨w.2,
      matchRow_mem_row hM hc w.2, (matchRow_adj hM hc w.2).symm,
      matchRow_spec hM hc w.1 w.2⟩))).tail
      ((embeddedDigraph_adj_iff_orientedMatchingDigraph hM hc w z).mp hwz).2
end EmbeddedDigraphDef

section CanonicalEmbeddingAndProp103
variable {ι : Type*}

/-- Bipartite simple graph on `ι ⊕ ι` encoding a digraph `D : Digraph ι`. -/
def embeddingGraph (D : Digraph ι) : SimpleGraph (ι ⊕ ι) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr y | Sum.inr y, Sum.inl x => y = x ∨ D.Adj y x | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with x | y <;> rcases v with x' | y' <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with x | y <;> exact h⟩
theorem embeddingGraph_def (D : Digraph ι) : embeddingGraph D =
    ⟨fun u v ↦ match u, v with
        | Sum.inl x, Sum.inr y | Sum.inr y, Sum.inl x => y = x ∨ D.Adj y x | _, _ => False,
      ⟨fun u v h ↦ by rcases u with x | y <;> rcases v with x' | y' <;> exact h⟩,
      ⟨fun u h ↦ by rcases u with x | y <;> exact h⟩⟩ := by
  ext u v; rcases u with x | y <;> rcases v with x' | y' <;> rfl
@[simp, grind =] theorem embeddingGraph_adj_inl_inr (D : Digraph ι) (x y : ι) :
    (embeddingGraph D).Adj (Sum.inl x) (Sum.inr y) ↔ y = x ∨ D.Adj y x := Iff.rfl
@[simp, grind =] theorem embeddingGraph_adj_inr_inl (D : Digraph ι) (y x : ι) :
    (embeddingGraph D).Adj (Sum.inr y) (Sum.inl x) ↔ y = x ∨ D.Adj y x := Iff.rfl
@[simp] theorem embeddingGraph_adj_inl_inl (D : Digraph ι) (x₁ x₂ : ι) :
    ¬ (embeddingGraph D).Adj (Sum.inl x₁) (Sum.inl x₂) := id
@[simp] theorem embeddingGraph_adj_inr_inr (D : Digraph ι) (y₁ y₂ : ι) :
    ¬ (embeddingGraph D).Adj (Sum.inr y₁) (Sum.inr y₂) := id

/-- Canonical balanced embedding brick on `ι ⊕ ι` with columns `Sum.inl` and rows `Sum.inr`. -/
def embeddingBrick (ι : Type*) [Fintype ι] [Nonempty ι] : Brick (ι ⊕ ι) where
  row := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  col := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  row_nonempty := Finset.Nonempty.map Finset.univ_nonempty
  col_nonempty := Finset.Nonempty.map Finset.univ_nonempty
  disjoint := Finset.disjoint_left.mpr fun _ hx hy ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy
    exact Sum.inl_ne_inr h.symm
@[simp] theorem mem_embeddingBrick_row (ι : Type*) [Fintype ι] [Nonempty ι] (y : ι) :
    Sum.inr y ∈ (embeddingBrick ι).row := by dsimp [embeddingBrick]; simp
@[simp] theorem mem_embeddingBrick_col (ι : Type*) [Fintype ι] [Nonempty ι] (x : ι) :
    Sum.inl x ∈ (embeddingBrick ι).col := by dsimp [embeddingBrick]; simp
theorem mem_embeddingBrick_row_iff (ι : Type*) [Fintype ι] [Nonempty ι] (v : ι ⊕ ι) :
    v ∈ (embeddingBrick ι).row ↔ ∃ y : ι, Sum.inr y = v := by dsimp [embeddingBrick]; simp
theorem mem_embeddingBrick_col_iff (ι : Type*) [Fintype ι] [Nonempty ι] (v : ι ⊕ ι) :
    v ∈ (embeddingBrick ι).col ↔ ∃ x : ι, Sum.inl x = v := by dsimp [embeddingBrick]; simp
@[simp] theorem embeddingBrick_row_card (ι : Type*) [Fintype ι] [Nonempty ι] :
    (embeddingBrick ι).row.card = Fintype.card ι := by dsimp [embeddingBrick]; simp
@[simp] theorem embeddingBrick_col_card (ι : Type*) [Fintype ι] [Nonempty ι] :
    (embeddingBrick ι).col.card = Fintype.card ι := by dsimp [embeddingBrick]; simp
theorem embeddingBrick_isBalanced (ι : Type*) [Fintype ι] [Nonempty ι] :
    (embeddingBrick ι).IsBalanced := by simp [Brick.isBalanced_iff]

theorem isAmbientGraph_embeddingGraph (ι : Type*) [Fintype ι] [Nonempty ι] (D : Digraph ι) :
    IsAmbientGraph (embeddingGraph D) (embeddingBrick ι) := by
  refine ⟨⟨Finset.disjoint_coe.mpr (embeddingBrick ι).disjoint, fun {u v} h ↦ ?_⟩, ?_⟩
  · rcases u with x | y <;> rcases v with x' | y'
    exacts [h.elim, .inl ⟨by simp, by simp⟩, .inr ⟨by simp, by simp⟩, h.elim]
  · ext v; rcases v with x | y <;> simp

theorem noIsolated_embeddingGraph (ι : Type*) [Fintype ι] [Nonempty ι] (D : Digraph ι) :
    NoIsolated (embeddingGraph D) (embeddingBrick ι) :=
  ⟨fun u hu ↦ let ⟨x, hx⟩ := (mem_embeddingBrick_col_iff ι u).mp hu
    ⟨Sum.inr x, mem_embeddingBrick_row ι x, hx ▸ .inl rfl⟩,
   fun v hv ↦ let ⟨y, hy⟩ := (mem_embeddingBrick_row_iff ι v).mp hv
    ⟨Sum.inl y, mem_embeddingBrick_col ι y, hy ▸ .inl rfl⟩⟩

/-- Canonical diagonal matching `{(Sum.inr i, Sum.inl i) | i : ι}` in `embeddingBrick ι`. -/
def embeddingDiagMatching (ι : Type*) [Fintype ι] : Finset ((ι ⊕ ι) × (ι ⊕ ι)) :=
  Finset.univ.map ⟨fun i ↦ (Sum.inr i, Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Prod.ext_iff.mp h).2⟩
@[simp] theorem mem_embeddingDiagMatching {ι : Type*} [Fintype ι] {c : (ι ⊕ ι) × (ι ⊕ ι)} :
    c ∈ embeddingDiagMatching ι ↔ ∃ i : ι, (Sum.inr i, Sum.inl i) = c := by
  simp only [embeddingDiagMatching, Finset.mem_map, Finset.mem_univ, true_and]; rfl
@[simp] theorem embeddingDiagMatching_card (ι : Type*) [Fintype ι] :
    (embeddingDiagMatching ι).card = Fintype.card ι := by dsimp [embeddingDiagMatching]; simp

theorem isGridMatching_embeddingDiagMatching (ι : Type*) [Fintype ι] [Nonempty ι]
    (D : Digraph ι) :
    IsGridMatching (embeddingGraph D) (embeddingBrick ι) (embeddingDiagMatching ι) := by
  refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_embeddingDiagMatching.mp hc; exact ⟨by simp, by simp, .inl rfl⟩
  · obtain ⟨i, rfl⟩ := mem_embeddingDiagMatching.mp hc₁
    obtain ⟨j, rfl⟩ := mem_embeddingDiagMatching.mp hc₂
    have hij : i ≠ j := fun h ↦ hne (congrArg (fun k ↦ (Sum.inr k, Sum.inl k)) h)
    exact ⟨fun h ↦ hij (Sum.inr.inj h), fun h ↦ hij (Sum.inl.inj h)⟩

/-- Isomorphism between `D.loopless` and the embedded digraph of `embeddingDiagMatching ι`. -/
noncomputable def embeddingEmbeddedDigraphIso {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : Digraph ι) : D.loopless.Iso
      (embeddedDigraph (embeddingGraph D) (embeddingBrick ι) (embeddingDiagMatching ι)) where
  toFun i := ⟨Sum.inl i, mem_embeddingBrick_col ι i⟩
  invFun
    | ⟨Sum.inl i, _⟩ => i
    | ⟨Sum.inr _, hu⟩ =>
      False.elim (let ⟨_, hx⟩ := (mem_embeddingBrick_col_iff ι _).mp hu; Sum.inl_ne_inr hx)
  left_inv _ := rfl
  right_inv := fun ⟨u, hu⟩ ↦ by obtain ⟨_, rfl⟩ := (mem_embeddingBrick_col_iff ι u).mp hu; rfl
  map_rel_iff' {i j} := by
    have hrow : matchRow (embeddingDiagMatching ι) (Sum.inl i) = Sum.inr i :=
      matchRow_eq_of_mem (isGridMatching_embeddingDiagMatching ι D)
        (mem_embeddingDiagMatching.mpr ⟨i, rfl⟩)
    simp only [embeddedDigraph_adj, Equiv.coe_fn_mk, hrow, embeddingGraph_adj_inr_inl,
      Digraph.loopless_adj, ne_eq, Subtype.ext_iff, Sum.inl.injEq]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨h.resolve_left hne, hne⟩, fun ⟨h, hne⟩ ↦ ⟨hne, .inr h⟩⟩
@[simp] theorem embeddingEmbeddedDigraphIso_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : Digraph ι) (i : ι) : (embeddingEmbeddedDigraphIso D i : ι ⊕ ι) = Sum.inl i := by rfl

private lemma iso_isStronglyConnected_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have h : E = D.mapEquiv φ.toEquiv := by
    ext u v; rw [Digraph.mapEquiv_adj]
    simpa only [← RelIso.coe_fn_toEquiv, Equiv.apply_symm_apply] using
      φ.map_rel_iff (a := φ.toEquiv.symm u) (b := φ.toEquiv.symm v)
  rw [h, Digraph.isStronglyConnected_mapEquiv_iff]

/-- **Proposition 5.49 (general brick form)**: a balanced brick `T₀` with perfect matching `M` is
atomic iff `embeddedDigraph G T₀ M` is strongly connected. -/
theorem isAtomic_iff_isStronglyConnected_embeddedDigraph {V : Type*} {G : SimpleGraph V}
    {T₀ : Brick V} {M : Finset (V × V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) :
    IsAtomic G T₀ ↔ (embeddedDigraph G T₀ M).IsStronglyConnected := by
  classical
  have hno := noIsolated_of_isGridMatching_card_col hbal hM hc
  let D := embeddedDigraph G T₀ M; constructor
  · intro hatom a b; by_contra hnr
    let S := Finset.univ.filter fun w : T₀.col ↦ Relation.ReflTransGen D.Adj a w
    have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, .refl⟩
    let C := S.image Subtype.val; let R := S.image fun w ↦ matchRow M w.1
    have hC_sub : C ⊆ T₀.col := Finset.image_subset_iff.mpr fun w _ ↦ w.2
    have hR_sub : R ⊆ T₀.row := Finset.image_subset_iff.mpr fun w _ ↦ matchRow_mem_row hM hc w.2
    have hC_card : C.card = S.card := Finset.card_image_of_injOn fun _ _ _ _ ↦ Subtype.ext
    have hR_card : R.card = S.card := Finset.card_image_of_injOn fun w₁ _ w₂ _ h ↦
      Subtype.ext (matchRow_injOn hM hc w₁.2 w₂.2 h)
    have hC_ss : C ⊂ T₀.col := Finset.ssubset_iff_subset_ne.mpr ⟨hC_sub, fun hEq ↦ by
      have hbC : b.1 ∈ C := by rw [hEq]; exact b.2
      obtain ⟨w, hw, hwEq⟩ := Finset.mem_image.mp hbC
      have hwb : w = b := Subtype.ext hwEq
      exact hnr (hwb ▸ (Finset.mem_filter.mp hw).2)⟩
    let T₁ : Brick V := ⟨R, C, ⟨_, Finset.mem_image_of_mem _ haS⟩,
      ⟨_, Finset.mem_image_of_mem _ haS⟩, T₀.disjoint.mono hC_sub hR_sub⟩
    have hT₁ : IsProperBrick T₁ T₀ := ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hR_sub, fun hEq ↦ by
      have := Finset.card_lt_card hC_ss; rw [Brick.isBalanced_iff, ← hEq, hR_card] at hbal; omega⟩,
      hC_ss⟩
    have hV₀_lt := (isExcessive_iff_forall_isHole_vcount_lt_long G T₀).mp hatom.2 _
      ⟨isProperBrick_horizAux T₀ T₁ hT₁, fun x hx y hy hadj ↦ by
        rw [horizAux_col] at hx; rw [horizAux_row] at hy
        obtain ⟨hxT, hxC⟩ := Finset.mem_sdiff.mp hx; obtain ⟨u, huS, huEq⟩ := Finset.mem_image.mp hy
        exact hxC (Finset.mem_image.mpr ⟨⟨x, hxT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp huS).2.tail ((embeddedDigraph_adj G T₀ M u ⟨x, hxT⟩).mpr
            ⟨fun hEq ↦ hxC (Finset.mem_image.mpr ⟨u, huS, congrArg Subtype.val hEq⟩),
              (huEq ▸ hadj).symm⟩)⟩, rfl⟩)⟩
    have := Finset.card_le_card hC_sub
    rw [horizAux_vcount, T₀.long_of_le hbal.le] at hV₀_lt; rw [Brick.isBalanced_iff] at hbal
    dsimp only [T₁] at hV₀_lt; omega
  · intro hconn; refine (IsExcessive.isAtomic_of_isBalanced hbal hno ?_).2
    by_contra hne; obtain ⟨V₀, hmh⟩ := exists_isMaxHole_of_not_isExcessive hne
    obtain ⟨x₀, hx₀T, hx₀V⟩ := Finset.exists_of_ssubset hmh.1.1.2
    obtain ⟨x₁, hx₁V⟩ := V₀.col_nonempty
    let S : Set T₀.col := {u : T₀.col | u.1 ∉ V₀.col}
    obtain ⟨u, huS, v, hvS, hadj⟩ := hconn.exists_adj_mem_notMem (S := S) ⟨⟨x₀, hx₀T⟩, hx₀V⟩
      fun hEq ↦ (by rw [hEq]; trivial : (⟨x₁, hmh.1.1.2.subset hx₁V⟩ : T₀.col) ∈ S) hx₁V
    exact (isForbiddenDot_of_mem_remoteMate hno hne hmh (cell := (matchRow M u.1, u.1))
      (by rw [remoteMate_row, Finset.mem_sdiff]; exact ⟨matchRow_mem_row hM hc u.2, fun hmR ↦
        hmh.1.2 v.1 (by_contra fun hn ↦ hvS hn) (matchRow M u.1) hmR
          ((embeddedDigraph_adj G T₀ M u v).mp hadj).2.symm⟩)
      (by rw [remoteMate_col, Finset.mem_sdiff]; exact ⟨u.2, huS⟩)
      (matchRow_adj hM hc u.2).symm).2 M hM (hc.trans (T₀.small_of_le hbal.le).symm)
      (matchRow_spec hM hc u.1 u.2)

/-- **Proposition 5.49 (canonical embedding brick)**: a finite nonempty digraph `D` is strongly
connected iff `embeddingBrick ι` is atomic with respect to `embeddingGraph D`.
-/
theorem isStronglyConnected_iff_isAtomic_embeddingBrick [Fintype ι] [Nonempty ι] (D : Digraph ι) :
    D.IsStronglyConnected ↔ IsAtomic (embeddingGraph D) (embeddingBrick ι) := by
  have hc : (embeddingDiagMatching ι).card = (embeddingBrick ι).col.card := by simp
  rw [isAtomic_iff_isStronglyConnected_embeddedDigraph (embeddingBrick_isBalanced ι)
      (isGridMatching_embeddingDiagMatching ι D) hc,
    ← iso_isStronglyConnected_iff (embeddingEmbeddedDigraphIso D)]
  refine ⟨fun h u v ↦ ?_, fun h ↦ h.mono D.loopless_le⟩
  induction h u v with
  | refl => exact .refl
  | @tail x y _ hxy ih => by_cases heq : x = y <;> [exact heq ▸ ih; exact ih.tail ⟨hxy, heq⟩]
end CanonicalEmbeddingAndProp103

section SCCAndBTFCorrespondence
variable {V : Type*}

private lemma isGridMatching_restrict [DecidableEq V] {G : SimpleGraph V} {T₀ B : Brick V}
    {M : Finset (V × V)} (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (hsub : IsSubBrick B T₀) (hcompat : ∀ x ∈ B.col, matchRow M x ∈ B.row) :
    let MB := M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col
    IsGridMatching G B MB ∧ MB.card = B.col.card ∧
      ∀ x ∈ B.col, matchRow MB x = matchRow M x := by
  intro MB
  have hMB : IsGridMatching G B MB := ⟨fun c h ↦ let ⟨h1, h2, h3⟩ := Finset.mem_filter.mp h
    ⟨h2, h3, (hM.1 c h1).2.2⟩, fun c₁ h₁ c₂ h₂ ↦
    hM.2 c₁ (Finset.filter_subset _ _ h₁) c₂ (Finset.filter_subset _ _ h₂)⟩
  have hm : ∀ x ∈ B.col, (matchRow M x, x) ∈ MB := fun x hx ↦
    Finset.mem_filter.mpr ⟨matchRow_spec hM hc x (hsub.2 hx), hcompat x hx, hx⟩
  have himg : MB.image Prod.snd = B.col := Finset.Subset.antisymm
    (Finset.image_subset_iff.mpr fun _ h ↦ (Finset.mem_filter.mp h).2.2)
    fun x hx ↦ Finset.mem_image.mpr ⟨_, hm x hx, rfl⟩
  exact ⟨hMB, himg ▸ (Finset.card_image_of_injOn hMB.injOn_snd).symm,
    fun x hx ↦ matchRow_eq_of_mem hMB (hm x hx)⟩

private lemma reflTransGen_embeddedDigraph_of_subBrick [DecidableEq V] {G : SimpleGraph V}
    {T₀ B : Brick V} {M : Finset (V × V)} (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) (hsub : IsSubBrick B T₀)
    (hcompat : ∀ x ∈ B.col, matchRow M x ∈ B.row) {a b : B.col}
    (hab : Relation.ReflTransGen
      (embeddedDigraph G B (M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col)).Adj a b) :
    Relation.ReflTransGen (embeddedDigraph G T₀ M).Adj ⟨a.1, hsub.2 a.2⟩ ⟨b.1, hsub.2 b.2⟩ := by
  have ⟨_, _, hrow⟩ := isGridMatching_restrict hM hc hsub hcompat
  induction hab with
  | refl => exact .refl
  | @tail x _ _ hxy ih => exact ih.tail ((embeddedDigraph_adj G T₀ M _ _).mpr
      ⟨fun hEq ↦ hxy.1 (Subtype.ext (congrArg (Subtype.val : T₀.col → V) hEq)),
        (hrow x.1 x.2).symm ▸ hxy.2⟩)

/-- Perfect-matching restriction across balanced BTF decompositions: no edge of `M` crosses
distinct blocks, and `M` restricts on each `B ∈ blocks` to a perfect grid matching. -/
theorem restrict_perfectMatching_of_isBTF_balanced [DecidableEq V] {G : SimpleGraph V}
    {T₀ : Brick V} {M : Finset (V × V)} {blocks : List (Brick V)}
    (_hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (hbtf : IsBTF G T₀ blocks) (hbals : ∀ B ∈ blocks, B.IsBalanced) :
    (∀ c ∈ M, ∃ B ∈ blocks, c.1 ∈ B.row ∧ c.2 ∈ B.col) ∧
      ∀ B ∈ blocks, (∀ c ∈ M, c.1 ∈ B.row ↔ c.2 ∈ B.col) ∧
        IsGridMatching G B (M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col) ∧
        (M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col).card = B.col.card := by
  have hpart := hbtf.1
  have hle_idx : ∀ {c : V × V}, c ∈ M → ∀ {i j : Fin blocks.length},
      c.1 ∈ blocks[i].row → c.2 ∈ blocks[j].col → i ≤ j := fun hcM i j hy hx ↦
    by_contra fun hlt ↦ hbtf.2 (lt_of_not_ge hlt) _ hx _ hy (hM.1 _ hcM).2.2
  have hcov : ∀ c ∈ M, ∃ B ∈ blocks, c.1 ∈ B.row ∧ c.2 ∈ B.col := fun c hcM ↦ by
    obtain ⟨B₁, hB₁, hc₁⟩ := (hpart.2.2.1 c.1).mp (hM.1 c hcM).1
    obtain ⟨B₂, hB₂, hc₂⟩ := (hpart.2.2.2 c.2).mp (hM.1 c hcM).2.1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB₁; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB₂
    suffices i = j by subst this; exact ⟨blocks[i], List.getElem_mem hi, hc₁, hc₂⟩
    refine congrArg Fin.val (le_antisymm (hle_idx hcM (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hc₁ hc₂)
      (by_contra fun hlt ↦ ?_))
    let I := Finset.Iic (⟨i, hi⟩ : Fin blocks.length)
    let C_p := I.biUnion fun k ↦ blocks[k].col; let R_p := I.biUnion fun k ↦ blocks[k].row
    let M_C := M.filter fun d ↦ d.2 ∈ C_p
    have himgC : M_C.image Prod.snd = C_p := Finset.Subset.antisymm
      (Finset.image_subset_iff.mpr fun _ h ↦ (Finset.mem_filter.mp h).2) fun x hx ↦
        Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨matchRow_spec hM hc x
          (Finset.biUnion_subset.mpr (fun k _ ↦ (hpart.isSubBrick (List.getElem_mem k.2)).2) hx),
          hx⟩, rfl⟩
    have himgR : M_C.image Prod.fst = R_p := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun d hd ↦ by
        obtain ⟨hdM, hdC⟩ := Finset.mem_filter.mp hd
        obtain ⟨k, hk, hdk⟩ := Finset.mem_biUnion.mp hdC
        obtain ⟨B', hB', hd'R⟩ := (hpart.2.2.1 d.1).mp (hM.1 d hdM).1
        obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hB'
        exact Finset.mem_biUnion.mpr ⟨⟨l, hl⟩, Finset.mem_Iic.mpr
          ((hle_idx hdM hd'R hdk).trans (Finset.mem_Iic.mp hk)), hd'R⟩)
      (by
        rw [Finset.card_image_of_injOn (hM.injOn_fst.mono (Finset.filter_subset _ _)),
          ← Finset.card_image_of_injOn (hM.injOn_snd.mono (Finset.filter_subset _ _)), himgC,
          Finset.card_biUnion (fun _ _ _ _ hne ↦ (hpart.disjoint_of_ne hne).2),
          Finset.card_biUnion (fun _ _ _ _ hne ↦ (hpart.disjoint_of_ne hne).1)]
        exact le_of_eq (Finset.sum_congr rfl fun k _ ↦
          ((Brick.isBalanced_iff _).mp (hbals blocks[k] (List.getElem_mem k.2))).symm))
    have hcy : c.1 ∈ R_p := Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_Iic.mpr le_rfl, hc₁⟩
    obtain ⟨d, hd, hdy⟩ := Finset.mem_image.mp (himgR ▸ hcy)
    obtain ⟨k, hk, hck⟩ := Finset.mem_biUnion.mp
      ((hM.injOn_fst (Finset.filter_subset _ _ hd) hcM hdy) ▸ (Finset.mem_filter.mp hd).2)
    have hk_le : k ≤ ⟨i, hi⟩ := Finset.mem_Iic.mp hk
    exact Finset.disjoint_left.mp
      (hpart.disjoint_of_ne (i := ⟨j, hj⟩) (j := k) fun h ↦ by
        rw [← h] at hk_le; exact hlt hk_le).2 hc₂ hck
  have hiff : ∀ B ∈ blocks, ∀ c ∈ M, c.1 ∈ B.row ↔ c.2 ∈ B.col := fun B hB c hcM ↦
    let ⟨B', hB', hr', hc'⟩ := hcov c hcM
    ⟨fun hr ↦ (hpart.eq_of_mem_row hB hB' hr hr').symm ▸ hc',
      fun hcB ↦ (hpart.eq_of_mem_col hB hB' hcB hc').symm ▸ hr'⟩
  refine ⟨hcov, fun B hB ↦ ?_⟩
  let hr := isGridMatching_restrict hM hc (hpart.isSubBrick hB)
    fun x hx ↦ (hiff B hB _ (matchRow_spec hM hc x ((hpart.isSubBrick hB).2 hx))).mpr hx
  exact ⟨hiff B hB, hr.1, hr.2.1⟩

/-- The column vertex `Finset` of an SCC `C` of `embeddedDigraph G T₀ M`. -/
noncomputable def sccCols (G : SimpleGraph V) (T₀ : Brick V) (M : Finset (V × V))
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    Finset V := by
  classical
  exact (Finset.univ.filter fun u : T₀.col ↦
    @Quiver.StronglyConnectedComponent.mk T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩ u = C).map
      ⟨Subtype.val, Subtype.val_injective⟩
@[simp] theorem mem_sccCols {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    {C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩} {x : V} :
    x ∈ sccCols G T₀ M C ↔ ∃ hx : x ∈ T₀.col,
      @Quiver.StronglyConnectedComponent.mk T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩
        ⟨x, hx⟩ = C := by
  classical
  simp only [sccCols, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨u, hu, hEq⟩ ↦ ⟨hEq ▸ u.2, by subst hEq; exact hu⟩,
    fun ⟨hx, hEq⟩ ↦ ⟨⟨x, hx⟩, hEq, rfl⟩⟩
theorem sccCols_subset {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    sccCols G T₀ M C ⊆ T₀.col := fun _ hx ↦ (mem_sccCols.mp hx).1
theorem sccCols_nonempty {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    (sccCols G T₀ M C).Nonempty :=
  let ⟨u, hu⟩ := @Quiver.StronglyConnectedComponent.mk_surjective T₀.col
    ⟨(embeddedDigraph G T₀ M).AdjHom⟩ C
  ⟨u.1, mem_sccCols.mpr ⟨u.2, hu⟩⟩

/-- The balanced sub-brick of `T₀` determined by an SCC `C` of `embeddedDigraph G T₀ M`. -/
noncomputable def sccBrick {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (_hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    Brick V where
  row := by classical exact (sccCols G T₀ M C).image (matchRow M)
  col := sccCols G T₀ M C
  row_nonempty := by classical exact (sccCols_nonempty C).image (matchRow M)
  col_nonempty := sccCols_nonempty C
  disjoint := by
    classical
    refine Finset.disjoint_left.mpr fun _ hxC hxR ↦ ?_
    obtain ⟨_, hx', h⟩ := Finset.mem_image.mp hxR
    exact T₀.notMem_row_of_mem_col (sccCols_subset C hxC)
      (h ▸ matchRow_mem_row hM hc (sccCols_subset C hx'))
@[simp] theorem sccBrick_col {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    (sccBrick hbal hM hc C).col = sccCols G T₀ M C := by rfl
theorem sccBrick_row_eq [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    (sccBrick hbal hM hc C).row = (sccCols G T₀ M C).image (matchRow M) := by
  dsimp only [sccBrick]; convert rfl
@[simp] theorem mem_sccBrick_row {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    {C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩} {y : V} :
    y ∈ (sccBrick hbal hM hc C).row ↔ ∃ x ∈ sccCols G T₀ M C, matchRow M x = y := by
  classical rw [sccBrick_row_eq, Finset.mem_image]
theorem sccBrick_isBalanced {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    (sccBrick hbal hM hc C).IsBalanced := by
  classical
  rw [Brick.isBalanced_iff, sccBrick_col, sccBrick_row_eq]
  exact (Finset.card_image_of_injOn ((matchRow_injOn hM hc).mono (sccCols_subset C))).symm
theorem sccBrick_injective {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) :
    Function.Injective (sccBrick hbal hM hc) := fun C₁ C₂ hEq ↦ by
  obtain ⟨x, hx⟩ := sccCols_nonempty C₁
  have hx₂ : x ∈ sccCols G T₀ M C₂ := sccBrick_col hbal hM hc C₂ ▸ hEq ▸ hx
  exact (mem_sccCols.mp hx).2.symm.trans (mem_sccCols.mp hx₂).2

private lemma sccBrick_isSubBrick {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    IsSubBrick (sccBrick hbal hM hc C) T₀ :=
  ⟨fun _ hy ↦ let ⟨_, hx, h⟩ := (mem_sccBrick_row hbal hM hc).mp hy
    h ▸ matchRow_mem_row hM hc (sccCols_subset C hx), sccCols_subset C⟩

private lemma isAtomic_sccBrick {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩) :
    IsAtomic G (sccBrick hbal hM hc C) := by
  classical
  let B := sccBrick hbal hM hc C; let MB := M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col
  obtain ⟨hMB, hMBc, hrow⟩ := isGridMatching_restrict hM hc (sccBrick_isSubBrick hbal hM hc C)
    fun x hx ↦ (mem_sccBrick_row hbal hM hc).mpr ⟨x, hx, rfl⟩
  rw [isAtomic_iff_isStronglyConnected_embeddedDigraph (sccBrick_isBalanced hbal hM hc C) hMB hMBc]
  intro u v; let D := embeddedDigraph G T₀ M
  have hw : ∀ {w₁ w₂ : T₀.col}, Relation.ReflTransGen D.Adj w₁ w₂ → w₁.1 ∈ B.col → w₂.1 ∈ B.col →
      ∃ h₁ h₂, Relation.ReflTransGen (embeddedDigraph G B MB).Adj ⟨w₁.1, h₁⟩ ⟨w₂.1, h₂⟩ := by
    intro w₁ w₂ hr; induction hr with
    | refl => exact fun h₁ _ ↦ ⟨h₁, h₁, .refl⟩
    | @tail a b hwa hab ih =>
      intro hw₁ hw₂
      have haB : a.1 ∈ B.col := mem_sccCols.mpr ⟨a.2, le_antisymm
        (((mem_sccCols (C := C)).mp hw₂).2 ▸
          Digraph.stronglyConnectedComponent_mk_le_mk_iff.mpr (.single hab))
        (((mem_sccCols (C := C)).mp hw₁).2 ▸
          Digraph.stronglyConnectedComponent_mk_le_mk_iff.mpr hwa)⟩
      obtain ⟨h₁, _, hr⟩ := ih hw₁ haB
      exact ⟨h₁, hw₂, hr.tail ((embeddedDigraph_adj G B MB _ _).mpr
        ⟨fun hEq ↦ hab.1 (Subtype.ext (congrArg (Subtype.val : B.col → V) hEq)),
          (hrow a.1 haB).symm ▸ hab.2⟩)⟩
  exact (hw (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp (((mem_sccCols (C := C)).mp
    u.2).2.trans ((mem_sccCols (C := C)).mp v.2).2.symm)).1 u.2 v.2).2.2

private lemma not_condensation_adj_iff_no_dots {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card)
    {C₁ C₂ : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩}
    (hne : C₁ ≠ C₂) :
    (∀ x ∈ (sccBrick hbal hM hc C₂).col, ∀ y ∈ (sccBrick hbal hM hc C₁).row, ¬ G.Adj x y) ↔
      ¬ (embeddedDigraph G T₀ M).condensation.Adj C₁ C₂ := by
  let D := embeddedDigraph G T₀ M
  rw [Digraph.condensation_adj]; simp only [sccBrick_col, mem_sccBrick_row, not_and, not_exists]
  refine ⟨fun hno _ u v hu hv hadj ↦ hno v.1 (mem_sccCols.mpr ⟨v.2, hv⟩) (matchRow M u.1)
      ⟨u.1, mem_sccCols.mpr ⟨u.2, hu⟩, rfl⟩ ((embeddedDigraph_adj G T₀ M u v).mp hadj).2.symm,
    fun hno x hx y ⟨x', hx', hrow⟩ hadj ↦ hno hne ⟨x', sccCols_subset C₁ hx'⟩
      ⟨x, sccCols_subset C₂ hx⟩ (mem_sccCols.mp hx').2 (mem_sccCols.mp hx).2
      ((embeddedDigraph_adj G T₀ M _ _).mpr ⟨fun hEq ↦ hne ((mem_sccCols.mp hx').2.symm.trans
        ((congrArg (@Quiver.StronglyConnectedComponent.mk T₀.col ⟨D.AdjHom⟩) hEq).trans
          (mem_sccCols.mp hx).2)), hrow.symm ▸ hadj.symm⟩)⟩

/-- **SCC-to-BTF theorem**: topologically ordering the SCCs of `embeddedDigraph G T₀ M` yields a
BTF decomposition `blocks` of `T₀` into balanced atomic sub-bricks `sccBrick hbal hM hc C`. -/
theorem exists_scc_btf_of_perfectMatching {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) :
    ∃ blocks : List (Brick V), IsBTF G T₀ blocks ∧
      (∀ B ∈ blocks, B.IsBalanced ∧ IsAtomic G B) ∧
      (∀ B : Brick V, B ∈ blocks ↔
        ∃ C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩,
          sccBrick hbal hM hc C = B) := by
  classical
  let D := embeddedDigraph G T₀ M; let Comp := @Quiver.StronglyConnectedComponent T₀.col ⟨D.AdjHom⟩
  let hft : Fintype Comp := Fintype.ofFinite Comp; let k := @Fintype.card Comp hft
  obtain ⟨σ, hσ⟩ := (@Digraph.isAcyclic_iff_exists_equiv_fin Comp hft D.condensation).mp
    D.isAcyclic_condensation
  let blocks := (List.finRange k).map fun i ↦ sccBrick hbal hM hc (σ.symm i)
  have hmem : ∀ B : Brick V, B ∈ blocks ↔ ∃ C : Comp, sccBrick hbal hM hc C = B := fun B ↦ by
    simp only [blocks, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, hi⟩, fun ⟨C, hC⟩ ↦ ⟨σ C, by simpa using hC⟩⟩
  have hpart : IsBrickSeqPartition T₀ blocks := by
    refine ⟨fun B hB ↦ let ⟨C, hC⟩ := (hmem B).mp hB; hC ▸ sccBrick_isSubBrick hbal hM hc C,
      List.pairwise_map.mpr ((List.nodup_finRange k).imp fun {i j} hne ↦ ?_),
      fun y ↦ ⟨fun hy ↦ ?_, fun ⟨B, hB, hy⟩ ↦ ?_⟩, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨B, hB, hx⟩ ↦ ?_⟩⟩
    · have hdisj : Disjoint (sccCols G T₀ M (σ.symm i)) (sccCols G T₀ M (σ.symm j)) :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
          hne (σ.symm.injective ((mem_sccCols.mp h₁).2.symm.trans (mem_sccCols.mp h₂).2))
      refine ⟨Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ ?_, hdisj⟩
      obtain ⟨x₁, hx₁, rfl⟩ := (mem_sccBrick_row hbal hM hc).mp h₁
      obtain ⟨x₂, hx₂, hEq⟩ := (mem_sccBrick_row hbal hM hc).mp h₂
      exact Finset.disjoint_left.mp hdisj hx₁
        (matchRow_injOn hM hc (sccCols_subset _ hx₂) (sccCols_subset _ hx₁) hEq ▸ hx₂)
    · have hxT := matchCol_mem_col hbal hM hc hy
      let C : Comp := @Quiver.StronglyConnectedComponent.mk T₀.col ⟨D.AdjHom⟩ ⟨matchCol M y, hxT⟩
      exact ⟨sccBrick hbal hM hc C, (hmem _).mpr ⟨C, rfl⟩, (mem_sccBrick_row hbal hM hc).mpr
        ⟨matchCol M y, mem_sccCols.mpr ⟨hxT, rfl⟩, matchRow_matchCol hbal hM hc hy⟩⟩
    · obtain ⟨C, rfl⟩ := (hmem B).mp hB; exact (sccBrick_isSubBrick hbal hM hc C).1 hy
    · let C : Comp := @Quiver.StronglyConnectedComponent.mk T₀.col ⟨D.AdjHom⟩ ⟨x, hx⟩
      exact ⟨sccBrick hbal hM hc C, (hmem _).mpr ⟨C, rfl⟩, mem_sccCols.mpr ⟨hx, rfl⟩⟩
    · obtain ⟨C, rfl⟩ := (hmem B).mp hB; exact sccCols_subset C hx
  refine ⟨blocks, ⟨hpart, fun {i j} hlt x hx y hy ↦ ?_⟩, fun B hB ↦
      let ⟨C, hC⟩ := (hmem B).mp hB
      hC ▸ ⟨sccBrick_isBalanced hbal hM hc C, isAtomic_sccBrick hbal hM hc C⟩, hmem⟩
  have hCne : σ.symm ⟨j.1, by simpa [blocks] using j.2⟩ ≠
      σ.symm ⟨i.1, by simpa [blocks] using i.2⟩ := fun hEq ↦
    (Fin.lt_def.mp hlt).ne (congrArg (Fin.val : Fin k → ℕ) (σ.symm.injective hEq)).symm
  refine (not_condensation_adj_iff_no_dots hbal hM hc hCne).mpr (fun hcond ↦ ?_)
    x (by simpa [blocks] using hx) y (by simpa [blocks] using hy)
  have hord := hσ hcond; simp only [Equiv.apply_symm_apply] at hord
  exact not_lt_of_gt (Fin.lt_def.mp hlt) (Fin.lt_def.mp hord)

private lemma same_scc_iff_of_isBTF_balanced_atomic {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} {blocks : List (Brick V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (hbtf : IsBTF G T₀ blocks) (hba : ∀ B ∈ blocks, B.IsBalanced ∧ IsAtomic G B) :
    ∀ u v : T₀.col,
      @Quiver.StronglyConnectedComponent.mk T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩ u =
        @Quiver.StronglyConnectedComponent.mk T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩ v ↔
        ∃ B ∈ blocks, u.1 ∈ B.col ∧ v.1 ∈ B.col := by
  classical
  let D := embeddedDigraph G T₀ M; have hpart := hbtf.1
  have hrest := restrict_perfectMatching_of_isBTF_balanced hbal hM hc hbtf (fun B hB ↦ (hba B hB).1)
  have hreach_le : ∀ {w₁ w₂ : T₀.col}, Relation.ReflTransGen D.Adj w₁ w₂ →
      ∀ {i j : Fin blocks.length}, w₁.1 ∈ blocks[i].col → w₂.1 ∈ blocks[j].col → i ≤ j := by
    intro w₁ w₂ hr; induction hr with
    | refl => exact fun {i j} h₁ h₂ ↦ by_contra fun hlt ↦
        Finset.disjoint_left.mp (hpart.disjoint_of_ne (fun h ↦ hlt (le_of_eq h))).2 h₁ h₂
    | @tail a b _ hab ih =>
      intro i j h₁ h₂; obtain ⟨B, hB, haB⟩ := (hpart.2.2.2 a.1).mp a.2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
      exact (ih (j := ⟨k, hk⟩) h₁ haB).trans (by_contra fun hlt ↦ hbtf.2 (lt_of_not_ge hlt) b.1 h₂
        (matchRow M a.1) (((hrest.2 blocks[k] hB).1 _ (matchRow_spec hM hc a.1 a.2)).mpr haB)
        ((embeddedDigraph_adj G T₀ M a b).mp hab).2.symm)
  intro u v; constructor
  · intro hEq; obtain ⟨huv, hvu⟩ := Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp hEq
    obtain ⟨B₁, hB₁, huB⟩ := (hpart.2.2.2 u.1).mp u.2
    obtain ⟨B₂, hB₂, hvB⟩ := (hpart.2.2.2 v.1).mp v.2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB₁; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB₂
    obtain rfl : i = j := congrArg Fin.val (le_antisymm
      (hreach_le huv (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) huB hvB)
      (hreach_le hvu (i := ⟨j, hj⟩) (j := ⟨i, hi⟩) hvB huB))
    exact ⟨blocks[i], List.getElem_mem hi, huB, hvB⟩
  · rintro ⟨B, hB, huB, hvB⟩; obtain ⟨hMB, hMBc⟩ := (hrest.2 B hB).2
    have hsc := (isAtomic_iff_isStronglyConnected_embeddedDigraph (hba B hB).1 hMB hMBc).mp
      (hba B hB).2
    have hcompat : ∀ x ∈ B.col, matchRow M x ∈ B.row := fun x hx ↦
      ((hrest.2 B hB).1 _ (matchRow_spec hM hc x ((hpart.isSubBrick hB).2 hx))).mpr hx
    exact Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr
      ⟨reflTransGen_embeddedDigraph_of_subBrick hM hc (hpart.isSubBrick hB) hcompat
          (hsc ⟨u.1, huB⟩ ⟨v.1, hvB⟩),
        reflTransGen_embeddedDigraph_of_subBrick hM hc (hpart.isSubBrick hB) hcompat
          (hsc ⟨v.1, hvB⟩ ⟨u.1, huB⟩)⟩

/-- Exact block-level SCC correspondence: for any balanced atomic BTF `blocks` of `T₀`, `B ∈ blocks`
iff `B = sccBrick hbal hM hc C` for some SCC `C` of `embeddedDigraph G T₀ M`. -/
theorem mem_blocks_iff_exists_sccBrick {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    {blocks : List (Brick V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) (hbtf : IsBTF G T₀ blocks)
    (hba : ∀ B ∈ blocks, B.IsBalanced ∧ IsAtomic G B) (B : Brick V) : B ∈ blocks ↔
      ∃ C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩,
        sccBrick hbal hM hc C = B := by
  classical
  have hsame := same_scc_iff_of_isBTF_balanced_atomic hbal hM hc hbtf hba
  have hrest := restrict_perfectMatching_of_isBTF_balanced hbal hM hc hbtf (fun B hB ↦ (hba B hB).1)
  have hpart := hbtf.1
  have hblk_eq : ∀ B' ∈ blocks, ∀ u₀ : T₀.col, u₀.1 ∈ B'.col → sccBrick hbal hM hc
      (@Quiver.StronglyConnectedComponent.mk T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩ u₀) =
      B' := fun B' hB' u₀ hu₀ ↦ by
    let C := @Quiver.StronglyConnectedComponent.mk T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩ u₀
    have hcol : sccCols G T₀ M C = B'.col := Finset.Subset.antisymm
      (fun x hx ↦ let ⟨hxT, hEq⟩ := mem_sccCols.mp hx
        let ⟨B'', hB'', hxB'', hu₀B''⟩ := (hsame ⟨x, hxT⟩ u₀).mp hEq
        hpart.eq_of_mem_col hB' hB'' hu₀ hu₀B'' ▸ hxB'')
      fun x hxB ↦ mem_sccCols.mpr
        ⟨(hpart.isSubBrick hB').2 hxB, (hsame ⟨x, _⟩ u₀).mpr ⟨B', hB', hxB, hu₀⟩⟩
    refine Brick.ext (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_sccBrick_row hbal hM hc).mp hy
      exact ((hrest.2 B' hB').1 _ (matchRow_spec hM hc x ((hpart.isSubBrick hB').2
        (hcol ▸ hx)))).mpr (hcol ▸ hx)) ?_) hcol
    rw [← (sccBrick_isBalanced hbal hM hc C), sccBrick_col, hcol, (hba B' hB').1]
  refine ⟨fun hB ↦ let ⟨x₀, hx₀⟩ := B.col_nonempty
      ⟨_, hblk_eq B hB ⟨x₀, (hpart.isSubBrick hB).2 hx₀⟩ hx₀⟩, ?_⟩
  rintro ⟨C, rfl⟩
  obtain ⟨u₀, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective T₀.col
    ⟨(embeddedDigraph G T₀ M).AdjHom⟩ C
  obtain ⟨B', hB', hu₀B⟩ := (hpart.2.2.2 u₀.1).mp u₀.2; exact (hblk_eq B' hB' u₀ hu₀B) ▸ hB'

/-- **BTF-to-SCC correspondence**: for ANY balanced atomic BTF `blocks` of `T₀`,
`blocks.map Brick.col` coincides with the SCCs of `embeddedDigraph G T₀ M`. -/
theorem mem_scc_iff_of_isBTF_balanced_atomic {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} {blocks : List (Brick V)}
    (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (hbtf : IsBTF G T₀ blocks) (hba : ∀ B ∈ blocks, B.IsBalanced ∧ IsAtomic G B) :
    ∀ S : Finset V, S ∈ blocks.map Brick.col ↔
      ∃ C : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩,
        sccCols G T₀ M C = S := fun S ↦ by
  simp only [List.mem_map, mem_blocks_iff_exists_sccBrick hbal hM hc hbtf hba]
  exact ⟨fun ⟨_, ⟨C, rfl⟩, hS⟩ ↦ ⟨C, hS⟩, fun ⟨C, hS⟩ ↦ ⟨_, ⟨C, rfl⟩, hS⟩⟩

/-- Permutation characterization of BTFs: a permutation `blocks'` of a balanced atomic BTF `blocks`
is a BTF iff `blocks'` respects the condensation order of `embeddedDigraph G T₀ M`. -/
theorem isBTF_perm_iff_condensation {G : SimpleGraph V} {T₀ : Brick V} {M : Finset (V × V)}
    {blocks blocks' : List (Brick V)} (hbal : T₀.IsBalanced) (hM : IsGridMatching G T₀ M)
    (hc : M.card = T₀.col.card) (hbtf : IsBTF G T₀ blocks)
    (hba : ∀ B ∈ blocks, B.IsBalanced ∧ IsAtomic G B) (hp : blocks.Perm blocks') :
    IsBTF G T₀ blocks' ↔ ∀ ⦃i j : Fin blocks'.length⦄, i < j →
        ∀ C₁ C₂ : @Quiver.StronglyConnectedComponent T₀.col ⟨(embeddedDigraph G T₀ M).AdjHom⟩,
          sccBrick hbal hM hc C₁ = blocks'[i] →
          sccBrick hbal hM hc C₂ = blocks'[j] → ¬ C₂ ≤ C₁ := by
  classical
  let D := embeddedDigraph G T₀ M; let Comp := @Quiver.StronglyConnectedComponent T₀.col ⟨D.AdjHom⟩
  have hpart' := hbtf.1.perm hp
  have hmem' : ∀ B : Brick V, B ∈ blocks' ↔ ∃ C : Comp, sccBrick hbal hM hc C = B :=
    fun B ↦ hp.mem_iff.symm.trans (mem_blocks_iff_exists_sccBrick hbal hM hc hbtf hba B)
  have hinj : ∀ {A B : Comp} {a b : Fin blocks'.length}, sccBrick hbal hM hc A = blocks'[a] →
      sccBrick hbal hM hc B = blocks'[b] → A = B → a = b := fun hA hB hAB ↦
    Fin.ext (hpart'.nodup.getElem_inj_iff.mp (hA.symm.trans ((congrArg _ hAB).trans hB)))
  constructor
  · intro hbtf' i j hij C₁ C₂ hC₁ hC₂ hle
    have hle_idx : ∀ {A B : Comp}, Relation.ReflTransGen D.condensation.Adj A B →
        ∀ {a b : Fin blocks'.length},
        sccBrick hbal hM hc A = blocks'[a] → sccBrick hbal hM hc B = blocks'[b] → a ≤ b := by
      intro A B h; induction h with
      | refl => intro a b hA hB; exact le_of_eq (hinj hA hB rfl)
      | @tail M₁ M₂ _ hM₁₂ ih =>
        intro a b hA hB; obtain ⟨k, hk, hM₁k⟩ := List.getElem_of_mem ((hmem' _).mpr ⟨M₁, rfl⟩)
        let kf : Fin blocks'.length := ⟨k, hk⟩
        refine (ih hA (b := kf) hM₁k.symm).trans (lt_of_not_ge fun hle' ↦ ?_).le
        rcases lt_or_eq_of_le hle' with hlt | rfl
        · have hno := hbtf'.2 hlt
          change ∀ x ∈ blocks'[b].col, ∀ y ∈ blocks'[k].row, ¬ G.Adj x y at hno
          rw [← hB, hM₁k] at hno
          exact (not_condensation_adj_iff_no_dots hbal hM hc hM₁₂.1).mp hno hM₁₂
        · exact hM₁₂.1 (sccBrick_injective hbal hM hc (hM₁k.symm.trans hB.symm))
    exact absurd (hle_idx (Digraph.reflTransGen_condensation_iff_le.mpr hle) hC₂ hC₁)
      (not_le_of_gt hij)
  · intro hord; refine ⟨hpart', fun {i j} hij x hx y hy ↦ ?_⟩
    obtain ⟨C₁, hC₁⟩ := (hmem' blocks'[i]).mp (List.getElem_mem i.2)
    obtain ⟨C₂, hC₂⟩ := (hmem' blocks'[j]).mp (List.getElem_mem j.2)
    have hne : C₂ ≠ C₁ := fun hEq ↦ (Fin.ne_of_lt hij) (hinj hC₁ hC₂ hEq.symm)
    exact (not_condensation_adj_iff_no_dots hbal hM hc hne).mpr (fun hcond ↦ hord hij C₁ C₂
      hC₁ hC₂ (Digraph.reflTransGen_condensation_iff_le.mp (.single hcond)))
      x (hC₁ ▸ hx) y (hC₂ ▸ hy)
end SCCAndBTFCorrespondence

section ExcessiveSCCAndCounterexample
variable {V : Type*}

/-- Sound part of Corollary 5.50 (`GridModelFinal_rev.tex:1279-1281`): in a balanced excessive
brick `T₀`, every grid matching `M` of size `T₀.col.card` produces a strongly connected
`embeddedDigraph G T₀ M`. -/
theorem IsExcessive.isStronglyConnected_embeddedDigraph {G : SimpleGraph V} {T₀ : Brick V}
    {M : Finset (V × V)} (hbal : T₀.IsBalanced) (hexc : IsExcessive G T₀)
    (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card) :
    (embeddedDigraph G T₀ M).IsStronglyConnected :=
  (isAtomic_iff_isStronglyConnected_embeddedDigraph hbal hM hc).mp
    (hexc.isAtomic_of_isBalanced hbal (noIsolated_of_isGridMatching_card_col hbal hM hc)).2

/-- Any digraph isomorphic to `embeddedDigraph G T₀ M` for a balanced excessive brick `T₀` is
strongly connected and loopless. -/
theorem IsExcessive.isStronglyConnected_of_iso_embeddedDigraph {ι : Type*} {G : SimpleGraph V}
    {T₀ : Brick V} {M : Finset (V × V)} {D : Digraph ι} (hbal : T₀.IsBalanced)
    (hexc : IsExcessive G T₀) (hM : IsGridMatching G T₀ M) (hc : M.card = T₀.col.card)
    (φ : D.Iso (embeddedDigraph G T₀ M)) : D.IsStronglyConnected ∧ D.IsLoopless :=
  ⟨(iso_isStronglyConnected_iff φ).mpr (hexc.isStronglyConnected_embeddedDigraph hbal hM hc),
    φ.isLoopless_iff.mpr (isLoopless_embeddedDigraph G T₀ M)⟩

/-- Every isolated-free balanced excessive brick admits a perfect grid matching whose embedded
digraph is strongly connected. -/
theorem IsExcessive.exists_perfectGridMatching_isStronglyConnected {G : SimpleGraph V}
    {T₀ : Brick V} (hbal : T₀.IsBalanced) (hno : NoIsolated G T₀) (hexc : IsExcessive G T₀) :
    ∃ M : Finset (V × V), IsGridMatching G T₀ M ∧ M.card = T₀.col.card ∧
      (embeddedDigraph G T₀ M).IsStronglyConnected := by
  have hnd : ¬ IsDeficient G T₀ := fun hd ↦ by
    rw [isExcessive_iff] at hexc; rw [isDeficient_iff] at hd; omega
  obtain ⟨M, hM, hc⟩ := IsEmbeddingBrick.exists_perfectGridMatching ⟨hbal, hnd⟩ hno
  exact ⟨M, hM, hc, hexc.isStronglyConnected_embeddedDigraph hbal hM hc⟩

/-- Bipartite graph $K_{3,3} - e$ on `Fin 6` (columns `{0,1,2}`, rows `{3,4,5}`, minus `(0,3)`). -/
def k33MinusEdgeGraph : SimpleGraph (Fin 6) where
  Adj u v := (u.1 < 3 ∧ 3 ≤ v.1 ∧ ¬ (u = 0 ∧ v = 3)) ∨ (v.1 < 3 ∧ 3 ≤ u.1 ∧ ¬ (v = 0 ∧ u = 3))
  symm := ⟨fun _ _ h ↦ h.symm⟩; loopless := ⟨by decide⟩
theorem k33MinusEdgeGraph_adj (u v : Fin 6) : k33MinusEdgeGraph.Adj u v ↔
    (u.1 < 3 ∧ 3 ≤ v.1 ∧ ¬ (u = 0 ∧ v = 3)) ∨ (v.1 < 3 ∧ 3 ≤ u.1 ∧ ¬ (v = 0 ∧ u = 3)) := Iff.rfl

/-- Balanced $3 \times 3$ brick on `Fin 6` with columns `{0, 1, 2}` and rows `{3, 4, 5}`. -/
def k33MinusEdgeBrick : Brick (Fin 6) := ⟨{3, 4, 5}, {0, 1, 2}, by decide, by decide, by decide⟩
@[simp] theorem k33MinusEdgeBrick_row : k33MinusEdgeBrick.row = {3, 4, 5} := by rfl
@[simp] theorem k33MinusEdgeBrick_col : k33MinusEdgeBrick.col = {0, 1, 2} := by rfl

/-- Counterexample to injectivity in Remark 5.47 and Corollary 5.50
(`GridModelFinal_rev.tex:1236-1238, 1279-1281`): `k33MinusEdgeBrick` ($K_{3,3} - e$ on `Fin 6`)
admits distinct size-`3` maximum matchings `M₁ ≠ M₂` with identical embedded digraphs. -/
theorem k33MinusEdge_embeddedDigraph_noninjective :
    IsAmbientGraph k33MinusEdgeGraph k33MinusEdgeBrick ∧
      NoIsolated k33MinusEdgeGraph k33MinusEdgeBrick ∧ k33MinusEdgeGraph.Connected ∧
      ¬ IsCompleteBipartiteBrick k33MinusEdgeGraph k33MinusEdgeBrick ∧
      k33MinusEdgeBrick.IsBalanced ∧ IsMExcessive k33MinusEdgeGraph k33MinusEdgeBrick 1 ∧
      ∃ M₁ M₂ : Finset (Fin 6 × Fin 6), M₁ ≠ M₂ ∧
        IsMaxGridMatching k33MinusEdgeGraph k33MinusEdgeBrick M₁ ∧
        IsMaxGridMatching k33MinusEdgeGraph k33MinusEdgeBrick M₂ ∧ M₁.card = 3 ∧ M₂.card = 3 ∧
        embeddedDigraph k33MinusEdgeGraph k33MinusEdgeBrick M₁ =
          embeddedDigraph k33MinusEdgeGraph k33MinusEdgeBrick M₂ := by
  let G := k33MinusEdgeGraph; let T₀ := k33MinusEdgeBrick
  have hamb : IsAmbientGraph G T₀ := ⟨⟨Finset.disjoint_coe.mpr (by decide), by
    simp only [Finset.mem_coe, G, T₀, k33MinusEdgeBrick_row, k33MinusEdgeBrick_col,
      k33MinusEdgeGraph_adj]; decide⟩, by ext v; simp [T₀]; omega⟩
  have hno : NoIsolated G T₀ := by simp [noIsolated_def, G, T₀, k33MinusEdgeGraph_adj]
  have hconn : G.Connected := ⟨fun u v ↦ by
    have e {x y : Fin 6} (h : G.Adj x y) := h.reachable
    have hto1 : ∀ x : Fin 6, G.Reachable x 1 := fun x ↦ by
      fin_cases x <;> first
        | exact .refl 1
        | exact e ((k33MinusEdgeGraph_adj _ _).mpr (by decide))
        | exact (e (y := 4) ((k33MinusEdgeGraph_adj _ _).mpr (by decide))).trans
            (e ((k33MinusEdgeGraph_adj _ _).mpr (by decide)))
    exact (hto1 u).trans (hto1 v).symm⟩
  have hnc : ¬ IsCompleteBipartiteBrick G T₀ := by
    simp [isCompleteBipartiteBrick_def, G, T₀, k33MinusEdgeGraph_adj]
  have hbal : T₀.IsBalanced := by rw [Brick.isBalanced_iff]; decide
  have halpha_le : alphaP G T₀ ≤ 2 := alphaP_le_iff.mpr fun V₀ hV₀ ↦ by
    have hpt : ∀ x ∈ V₀.col, ∀ y ∈ V₀.row, x = 0 ∧ y = 3 := fun x hx y hy ↦ by
      have hx₀ := hV₀.1.2.subset hx; have hy₀ := hV₀.1.1.subset hy; have hn := hV₀.2 x hx y hy
      simp only [G, T₀, k33MinusEdgeBrick_col, k33MinusEdgeBrick_row, k33MinusEdgeGraph_adj]
        at hx₀ hy₀ hn; revert hx₀ hy₀ hn; fin_cases x <;> fin_cases y <;> decide
    obtain ⟨y₀, hy₀⟩ := V₀.row_nonempty; obtain ⟨x₀, hx₀⟩ := V₀.col_nonempty
    have := Finset.card_le_one.mpr fun x₁ h₁ x₂ h₂ ↦
      (hpt x₁ h₁ y₀ hy₀).1.trans (hpt x₂ h₂ y₀ hy₀).1.symm
    have := Finset.card_le_one.mpr fun y₁ h₁ y₂ h₂ ↦
      (hpt x₀ hx₀ y₁ h₁).2.trans (hpt x₀ hx₀ y₂ h₂).2.symm
    rw [Brick.vcount_def]; omega
  have hmexc : IsMExcessive G T₀ 1 := by
    have hge :=
      two_le_alphaP_of_exists_hole ((exists_hole_iff_not_isCompleteBipartiteBrick hno).mpr hnc)
    have hlong : T₀.long = 3 := by rw [Brick.long_def]; decide
    rw [isMExcessive_iff, characteristic_def, hlong, Nat.le_antisymm halpha_le hge]; decide
  let M₁ : Finset (Fin 6 × Fin 6) := {(4, 0), (5, 1), (3, 2)}
  let M₂ : Finset (Fin 6 × Fin 6) := {(5, 0), (4, 1), (3, 2)}
  have hM₁ : IsGridMatching G T₀ M₁ := ⟨by simp [M₁, G, T₀, k33MinusEdgeGraph_adj], by
    simp only [M₁, Finset.mem_insert, Finset.mem_singleton]
    rintro c₁ (rfl | rfl | rfl) c₂ (rfl | rfl | rfl) h <;> simp_all [doNotSee_iff]⟩
  have hM₂ : IsGridMatching G T₀ M₂ := ⟨by simp [M₂, G, T₀, k33MinusEdgeGraph_adj], by
    simp only [M₂, Finset.mem_insert, Finset.mem_singleton]
    rintro c₁ (rfl | rfl | rfl) c₂ (rfl | rfl | rfl) h <;> simp_all [doNotSee_iff]⟩
  have hsmall : T₀.small = 3 := by rw [Brick.small_def]; decide
  have hdig : embeddedDigraph G T₀ M₁ = embeddedDigraph G T₀ M₂ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [embeddedDigraph_adj]; refine and_congr_right fun _ ↦ ?_
    have hr₁ : matchRow M₁ 0 = 4 ∧ matchRow M₁ 1 = 5 ∧ matchRow M₁ 2 = 3 :=
      ⟨matchRow_eq_of_mem hM₁ (by simp [M₁]), matchRow_eq_of_mem hM₁ (by simp [M₁]),
        matchRow_eq_of_mem hM₁ (by simp [M₁])⟩
    have hr₂ : matchRow M₂ 0 = 5 ∧ matchRow M₂ 1 = 4 ∧ matchRow M₂ 2 = 3 :=
      ⟨matchRow_eq_of_mem hM₂ (by simp [M₂]), matchRow_eq_of_mem hM₂ (by simp [M₂]),
        matchRow_eq_of_mem hM₂ (by simp [M₂])⟩
    rw [k33MinusEdgeBrick_col] at hu hv; fin_cases hu <;> fin_cases hv <;> simp [G,
      k33MinusEdgeGraph_adj, hr₁.1, hr₁.2.1, hr₁.2.2, hr₂.1, hr₂.2.1, hr₂.2.2]
  exact ⟨hamb, hno, hconn, hnc, hbal, hmexc, M₁, M₂, by decide,
    ⟨hM₁, fun _ hM' ↦ hM'.card_le_small.trans (by rw [hsmall]; decide)⟩,
    ⟨hM₂, fun _ hM' ↦ hM'.card_le_small.trans (by rw [hsmall]; decide)⟩,
    by decide, by decide, hdig⟩
end ExcessiveSCCAndCounterexample
end Papers.arxiv_2608_20051
