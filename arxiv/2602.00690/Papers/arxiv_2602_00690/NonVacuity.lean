module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00690.CoGemFreeAlgorithm
public import Papers.arxiv_2602_00690.CographAlgorithm
public import Papers.arxiv_2602_00690.Equivalence
public import Papers.arxiv_2602_00690.Hardness
import Papers.arxiv_2602_00690.CanonicalOptPlan

/-!
# Non-Vacuity Witnesses (`arXiv:2602.00690v1`)

This module supplies concrete, non-degenerate joint-hypothesis witnesses confirming that every
major graph-class predicate, structural hypothesis, equivalence theorem, polynomial-time algorithm,
and `NP`-completeness target in `Papers.arxiv_2602_00690` is jointly inhabited on genuine
multi-vertex, multi-color graphs:

* `nonVacuity_coGemFree_nonCograph_P5`: `P₅` with a 3-color template is connected, co-gem-free,
  not a cograph, contains an induced `P₄`, and admits an optimal maximal 12-canonical painting
  plan (Lemma 9, Observation 11, Lemmas 10/12/13, Theorem 14).
* `nonVacuity_equivalence_P3`: `P₃` with a 3-color template satisfies the joint hypotheses and
  conclusions of Lemma 5 and Theorem 6 (`CanPaintIn 3`, `CanFloodIn 2`, recursive `3`-stroke plan).
* `nonVacuity_decision_cograph`, `nonVacuity_decision_coGemFree_nonCograph`: concrete YES-instances
  for Theorems 8 and 14.
* `nonVacuity_decision_split`, `nonVacuity_decision_coComp_atFree_tree`,
  `nonVacuity_decision_grid`: concrete non-degenerate YES-instances (`≥ 4` vertices, `3` colors)
  for all five graph classes of Corollary 7.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity

/-- `P₅` is co-gem-free: every vertex of `P₅` has a neighbor, so no `5`-vertex induced subgraph can
contain an isolated vertex alongside a `P₄`. -/
private theorem isCoGemFree_pathGraph_five : IsCoGemFree (SimpleGraph.pathGraph 5) := by
  rw [isCoGemFree_iff_forall_five]
  intro a b c d x ⟨hab, hbc, hcd, hac, had, hbd, hax, hbx, hcx, hdx, hnax, hnbx, hncx, hndx⟩
  have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab.ne
  have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc.ne
  have hcd' : c.1 ≠ d.1 := Fin.val_ne_of_ne hcd.ne
  have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne fun h ↦ had (h ▸ hcd)
  have hbd' : b.1 ≠ d.1 := Fin.val_ne_of_ne fun h ↦ had (h ▸ hab)
  have had' : a.1 ≠ d.1 := Fin.val_ne_of_ne fun h ↦ hac (h ▸ hcd.symm)
  have hax' : x.1 ≠ a.1 := Fin.val_ne_of_ne hax
  have hbx' : x.1 ≠ b.1 := Fin.val_ne_of_ne hbx
  have hcx' : x.1 ≠ c.1 := Fin.val_ne_of_ne hcx
  have hdx' : x.1 ≠ d.1 := Fin.val_ne_of_ne hdx
  have hnbr : ∃ y : Fin 5, (SimpleGraph.pathGraph 5).Adj x y := by
    by_cases hx0 : x.1 = 0
    · exact ⟨1, by simp [SimpleGraph.pathGraph_adj, hx0]⟩
    · exact ⟨⟨x.1 - 1, by omega⟩, by simp [SimpleGraph.pathGraph_adj]; omega⟩
  obtain ⟨y, hxy⟩ := hnbr
  have hyx' : y.1 ≠ x.1 := Fin.val_ne_of_ne hxy.ne.symm
  have hcases : y.1 = a.1 ∨ y.1 = b.1 ∨ y.1 = c.1 ∨ y.1 = d.1 := by omega
  rcases hcases with h | h | h | h
  · exact hnax ((Fin.ext h) ▸ hxy.symm)
  · exact hnbx ((Fin.ext h) ▸ hxy.symm)
  · exact hncx ((Fin.ext h) ▸ hxy.symm)
  · exact hndx ((Fin.ext h) ▸ hxy.symm)

/-- Helper: a 4-vertex graph on `[0, 1, 2, 3]` with edges `{0, 1}`, `{2, 3}`, and either `{0, 2}`
or `{1, 2}` is connected. -/
private theorem connected_four_of_adj (G : Graph) (hverts : G.vertices = [0, 1, 2, 3])
    (h01 : G.toSimpleGraph.Adj 0 1) (h23 : G.toSimpleGraph.Adj 2 3)
    (hmid : G.toSimpleGraph.Adj 0 2 ∨ G.toSimpleGraph.Adj 1 2) :
    G.induced.Connected := by
  let v0 : {v // v ∈ G.vertices} := ⟨0, by simp [hverts]⟩
  let v1 : {v // v ∈ G.vertices} := ⟨1, by simp [hverts]⟩
  let v2 : {v // v ∈ G.vertices} := ⟨2, by simp [hverts]⟩
  let v3 : {v // v ∈ G.vertices} := ⟨3, by simp [hverts]⟩
  have hr01 : G.induced.Reachable v0 v1 := SimpleGraph.Adj.reachable h01
  have hr23 : G.induced.Reachable v2 v3 := SimpleGraph.Adj.reachable h23
  have hr02 : G.induced.Reachable v0 v2 := by
    rcases hmid with h | h
    · exact SimpleGraph.Adj.reachable h
    · exact hr01.trans (SimpleGraph.Adj.reachable h)
  have : Nonempty {v // v ∈ G.vertices} := ⟨v0⟩
  refine ⟨fun a b ↦ ?_⟩
  have hreach0 : ∀ u : {v // v ∈ G.vertices}, G.induced.Reachable v0 u := fun u ↦ by
    have hu : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := by
      have h : u.1 ∈ [0, 1, 2, 3] := hverts ▸ u.2
      simpa using h
    rcases hu with h | h | h | h
    · have : u = v0 := Subtype.ext h; subst this; exact SimpleGraph.Reachable.refl _
    · have : u = v1 := Subtype.ext h; subst this; exact hr01
    · have : u = v2 := Subtype.ext h; subst this; exact hr02
    · have : u = v3 := Subtype.ext h; subst this; exact hr02.trans hr23
  exact (hreach0 a).symm.trans (hreach0 b)

/-- Helper: any 4-vertex connected graph on `[0, 1, 2, 3]` with template `[0, 1, 2, 0]` is
paintable in `3` strokes (`Set.univ` with color `0`, `{1}` with `1`, `{2}` with `2`). -/
private theorem canPaintInLe_four_0120 (G : Graph) (hverts : G.vertices = [0, 1, 2, 3])
    (hconn : G.induced.Connected) :
    let inst : PaintingInstance := ⟨G, [0, 1, 2, 0]⟩
    CanPaintInLe G.induced inst.template 3 := by
  dsimp only
  let inst : PaintingInstance := ⟨G, [0, 1, 2, 0]⟩
  have h1 : (1 : ℕ) ∈ G.vertices := by simp [hverts]
  have h2 : (2 : ℕ) ∈ G.vertices := by simp [hverts]
  let v1 : {v // v ∈ G.vertices} := ⟨1, h1⟩
  let v2 : {v // v ∈ G.vertices} := ⟨2, h2⟩
  refine canPaintInLe_iff.mpr
    ⟨[⟨Set.univ, 0⟩, ⟨{v1}, 1⟩, ⟨{v2}, 2⟩], isPaintingPlan_iff.mpr ⟨by simp, ?_, ?_⟩, le_rfl⟩
  · intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact isPaintingArea_univ hconn
    · exact isPaintingArea_singleton G.induced v1
    · exact isPaintingArea_singleton G.induced v2
  · funext v
    have hnd : G.vertices.Nodup := by rw [hverts]; decide
    have hdv : G.distinctVertices = [0, 1, 2, 3] := by
      rw [distinctVertices_eq_of_nodup G hnd, hverts]
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by
      have h : v.1 ∈ [0, 1, 2, 3] := hverts ▸ v.2; simpa using h
    rw [applyPlan_cons, applyPlan_cons, applyPlan_cons, applyPlan_nil,
      totalPainting_apply, PaintingInstance.template_eq_getD, hdv]
    rcases hv with h0 | h1' | h2' | h3
    · have hne1 : v ≠ v1 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v1] at this; omega
      have hne2 : v ≠ v2 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v2] at this; omega
      rw [applyStroke_of_notMem (by simpa using hne2), applyStroke_of_notMem (by simpa using hne1),
        applyStroke_of_mem (Set.mem_univ v), h0]; rfl
    · have heq1 : v = v1 := Subtype.ext h1'
      have hne2 : v ≠ v2 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v2] at this; omega
      rw [applyStroke_of_notMem (by simpa using hne2), applyStroke_of_mem (by simpa using heq1),
        h1']; rfl
    · have heq2 : v = v2 := Subtype.ext h2'
      rw [applyStroke_of_mem (by simpa using heq2), h2']; rfl
    · have hne1 : v ≠ v1 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v1] at this; omega
      have hne2 : v ≠ v2 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v2] at this; omega
      rw [applyStroke_of_notMem (by simpa using hne2), applyStroke_of_notMem (by simpa using hne1),
        applyStroke_of_mem (Set.mem_univ v), h3]; rfl

/-- Helper: any 4-vertex instance on `[0, 1, 2, 3]` with colors `[0, 1, 2, 0]` uses at most `3`
colors. -/
private theorem atMostThreeColors_four_0120 (G : Graph) (hverts : G.vertices = [0, 1, 2, 3]) :
    AtMostThreeColors ⟨G, [0, 1, 2, 0]⟩ := by
  rw [atMostThreeColors_iff]
  have hnd : G.vertices.Nodup := by rw [hverts]; decide
  have hdv : G.distinctVertices = [0, 1, 2, 3] := by
    rw [distinctVertices_eq_of_nodup G hnd, hverts]
  have hsub : Finset.univ.image (PaintingInstance.template ⟨G, [0, 1, 2, 0]⟩) ⊆
      ({0, 1, 2} : Finset ℕ) := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
    rw [PaintingInstance.template_eq_getD]
    dsimp only
    rw [hdv]
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by
      have h : v.1 ∈ [0, 1, 2, 3] := hverts ▸ v.2; simpa using h
    rcases hv with h | h | h | h <;> simp [h]
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Joint non-vacuity witness for Lemma 9, Observation 11, and Theorem 14: `P₅` with template
`[0, 1, 2, 1, 0]` is connected, co-gem-free, not a cograph, has an induced `P₄`, and admits an
optimal maximal 12-canonical painting plan. -/
theorem nonVacuity_coGemFree_nonCograph_P5 :
    let G := SimpleGraph.pathGraph 5
    let t : Fin 5 → ℕ := ![0, 1, 2, 1, 0]
    G.Connected ∧ IsCoGemFree G ∧ ¬ G.IsCograph ∧
      IsInducedP4 G {0, 1, 2, 3} ∧
      ∃ P, IsOptimalPlan G t P ∧ IsMaximalTwelveCanonical G t (· < ·) P := by
  dsimp only
  have hconn : (SimpleGraph.pathGraph 5).Connected := SimpleGraph.connected_pathGraph_add_one 4
  have hcg : IsCoGemFree (SimpleGraph.pathGraph 5) := isCoGemFree_pathGraph_five
  have hp4 : IsInducedP4 (SimpleGraph.pathGraph 5) ({0, 1, 2, 3} : Set (Fin 5)) := by
    rw [isInducedP4_iff]
    refine ⟨⟨{
      toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by fin_cases i <;> simp⟩
      invFun := fun v ↦ ⟨v.1.1, by
        have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := v.2
        rcases hv with h | h | h | h <;> rw [h] <;> decide⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun v ↦ Subtype.ext (Fin.ext rfl)
    }, ?_⟩⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj]
  have hnot_cog : ¬ (SimpleGraph.pathGraph 5).IsCograph :=
    not_isCograph_iff_exists_isInducedP4.mpr ⟨{0, 1, 2, 3}, hp4⟩
  exact ⟨hconn, hcg, hnot_cog, hp4,
    exists_isMaximalTwelveCanonical_optimal hcg ⟨{0, 1, 2, 3}, hp4⟩ ![0, 1, 2, 1, 0]⟩

/-- Joint non-vacuity witness for Lemma 5 and Theorem 6: `P₃` with template `[0, 1, 2]` is
connected and simultaneously admits a `3`-stroke painting plan, a `2`-move flooding sequence, and a
recursive `3`-stroke painting plan. -/
theorem nonVacuity_equivalence_P3 :
    let G := SimpleGraph.pathGraph 3
    let t : Fin 3 → ℕ := ![0, 1, 2]
    G.Connected ∧ CanPaintIn G t 3 ∧ CanFloodIn G t 2 ∧
      ∃ P, IsRecursivePlan G t P ∧ P.length = 3 := by
  dsimp only
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hpaint : CanPaintIn (SimpleGraph.pathGraph 3) ![0, 1, 2] 3 := by
    refine canPaintIn_iff.mpr
      ⟨[⟨Set.univ, 0⟩, ⟨{1, 2}, 1⟩, ⟨{2}, 2⟩], isPaintingPlan_iff.mpr ⟨by simp, ?_, ?_⟩, rfl⟩
    · intro σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact isPaintingArea_univ hconn
      · refine isPaintingArea_iff.mpr ⟨⟨1, by simp⟩, ?_⟩
        intro a b
        have ha : a.1 = 1 ∨ a.1 = 2 := a.2
        have hb : b.1 = 1 ∨ b.1 = 2 := b.2
        have h12 : ((SimpleGraph.pathGraph 3).induce ({1, 2} : Set (Fin 3))).Adj
            ⟨1, by simp⟩ ⟨2, by simp⟩ := by simp [SimpleGraph.pathGraph_adj]
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · have : a = b := Subtype.ext (ha.trans hb.symm)
          subst this; exact SimpleGraph.Reachable.refl _
        · have ha' : a = ⟨1, by simp⟩ := Subtype.ext ha
          have hb' : b = ⟨2, by simp⟩ := Subtype.ext hb
          rw [ha', hb']; exact h12.reachable
        · have ha' : a = ⟨2, by simp⟩ := Subtype.ext ha
          have hb' : b = ⟨1, by simp⟩ := Subtype.ext hb
          rw [ha', hb']; exact h12.symm.reachable
        · have : a = b := Subtype.ext (ha.trans hb.symm)
          subst this; exact SimpleGraph.Reachable.refl _
      · exact isPaintingArea_singleton _ 2
    · funext v
      fin_cases v
      · simp [applyPlan_cons, applyPlan_nil, applyStroke_of_notMem, applyStroke_of_mem]
      · simp [applyPlan_cons, applyPlan_nil, applyStroke_of_notMem, applyStroke_of_mem]
      · simp [applyPlan_cons, applyPlan_nil, applyStroke_of_mem]
  have hflood : CanFloodIn (SimpleGraph.pathGraph 3) ![0, 1, 2] 2 :=
    (canPaintIn_succ_iff_canFloodIn hconn 2 ![0, 1, 2]).mp hpaint
  have hrec : ∃ P, IsRecursivePlan (SimpleGraph.pathGraph 3) ![0, 1, 2] P ∧ P.length = 3 :=
    (lma_recursive_painting hconn ![0, 1, 2] 3).mp hpaint
  exact ⟨hconn, hpaint, hflood, hrec⟩

/-- Non-degenerate YES-instance witness for Theorem 8 (cographs): `P₃` with `3` colors and budget
`3`. -/
theorem nonVacuity_decision_cograph :
    ∃ x : PaintingDecisionInstance,
      3 ≤ x.inst.graph.distinctVertices.length ∧
      x ∈ MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsCograph) := by
  let G : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  let inst : PaintingInstance := ⟨G, [0, 1, 2]⟩
  have hnd : G.vertices.Nodup := by decide
  have hdv : G.distinctVertices = [0, 1, 2] := distinctVertices_eq_of_nodup G hnd
  refine ⟨⟨inst, 3⟩, by dsimp [inst]; rw [hdv]; decide, ?_⟩
  rw [mem_miniaturePaintingLang_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isCograph_iff_forall_four]
    intro a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
    have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 := by simpa [inst, G] using a.2
    have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by simpa [inst, G] using b.2
    have hc : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 := by simpa [inst, G] using c.2
    have hd : d.1 = 0 ∨ d.1 = 1 ∨ d.1 = 2 := by simpa [inst, G] using d.2
    have hab' : a.1 ≠ b.1 := fun h ↦ hab.ne (Subtype.ext h)
    have hbc' : b.1 ≠ c.1 := fun h ↦ hbc.ne (Subtype.ext h)
    have hcd' : c.1 ≠ d.1 := fun h ↦ hcd.ne (Subtype.ext h)
    have hac' : a.1 ≠ c.1 := fun h ↦ had (Subtype.ext h ▸ hcd)
    have hbd' : b.1 ≠ d.1 := fun h ↦ had (Subtype.ext h ▸ hab)
    have had' : a.1 ≠ d.1 := fun h ↦ hac (Subtype.ext h ▸ hcd.symm)
    omega
  · let v0 : {v // v ∈ G.vertices} := ⟨0, by simp [G]⟩
    let v1 : {v // v ∈ G.vertices} := ⟨1, by simp [G]⟩
    let v2 : {v // v ∈ G.vertices} := ⟨2, by simp [G]⟩
    have h01 : G.induced.Adj v0 v1 := (G.adjBool_eq_true_iff 0 1).mp (by decide)
    have h12 : G.induced.Adj v1 v2 := (G.adjBool_eq_true_iff 1 2).mp (by decide)
    have hconn : G.induced.Connected := by
      have : Nonempty {v // v ∈ G.vertices} := ⟨v0⟩
      refine ⟨fun a b ↦ ?_⟩
      have hreach0 : ∀ u : {v // v ∈ G.vertices}, G.induced.Reachable v0 u := fun u ↦ by
        have hu : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by simpa [G] using u.2
        rcases hu with h | h | h
        · have : u = v0 := Subtype.ext h; subst this; exact SimpleGraph.Reachable.refl _
        · have : u = v1 := Subtype.ext h; subst this; exact h01.reachable
        · have : u = v2 := Subtype.ext h; subst this; exact h01.reachable.trans h12.reachable
      exact (hreach0 a).symm.trans (hreach0 b)
    refine canPaintInLe_iff.mpr
      ⟨[⟨Set.univ, 0⟩, ⟨{v1}, 1⟩, ⟨{v2}, 2⟩], isPaintingPlan_iff.mpr ⟨by simp, ?_, ?_⟩, le_rfl⟩
    · intro σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact isPaintingArea_univ hconn
      · exact isPaintingArea_singleton G.induced v1
      · exact isPaintingArea_singleton G.induced v2
    · funext v
      have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by simpa [inst, G] using v.2
      rw [applyPlan_cons, applyPlan_cons, applyPlan_cons, applyPlan_nil,
        totalPainting_apply, PaintingInstance.template_eq_getD]
      dsimp only [inst]
      rw [hdv]
      rcases hv with h0 | h1' | h2'
      · have hne1 : v ≠ v1 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v1] at this; omega
        have hne2 : v ≠ v2 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v2] at this; omega
        rw [applyStroke_of_notMem (by simpa using hne2),
          applyStroke_of_notMem (by simpa using hne1),
          applyStroke_of_mem (Set.mem_univ v), h0]; rfl
      · have heq1 : v = v1 := Subtype.ext h1'
        have hne2 : v ≠ v2 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v2] at this; omega
        rw [applyStroke_of_notMem (by simpa using hne2),
          applyStroke_of_mem (by simpa using heq1), h1']; rfl
      · have heq2 : v = v2 := Subtype.ext h2'
        rw [applyStroke_of_mem (by simpa using heq2), h2']; rfl

/-- Non-degenerate YES-instance witness for Theorem 14 (co-gem-free graphs strictly outside
cographs): `P₅` with `3` colors and budget `3`. -/
theorem nonVacuity_decision_coGemFree_nonCograph :
    ∃ x : PaintingDecisionInstance,
      5 ≤ x.inst.graph.distinctVertices.length ∧
      ¬ x.inst.graph.induced.IsCograph ∧
      x ∈ MiniaturePaintingLang (fun inst ↦ IsCoGemFree inst.graph.induced) := by
  let G : Graph := ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 3), (3, 4)]⟩
  let inst : PaintingInstance := ⟨G, [0, 1, 2, 1, 0]⟩
  have hnd : G.vertices.Nodup := by decide
  have hdv : G.distinctVertices = [0, 1, 2, 3, 4] := distinctVertices_eq_of_nodup G hnd
  let iso : G.induced ≃g SimpleGraph.pathGraph 5 := {
    toFun := fun v ↦ ⟨v.1, by
      have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4 := by simpa [G] using v.2
      omega⟩
    invFun := fun i ↦ ⟨i.1, by fin_cases i <;> simp [G]⟩
    left_inv := fun v ↦ Subtype.ext rfl
    right_inv := fun i ↦ Fin.ext rfl
    map_rel_iff' := by
      intro a b
      change (SimpleGraph.pathGraph 5).Adj _ _ ↔ G.toSimpleGraph.Adj a.1 b.1
      rw [← G.adjBool_eq_true_iff a.1 b.1]
      have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 := by simpa [G] using a.2
      have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 ∨ b.1 = 4 := by simpa [G] using b.2
      rcases ha with h1 | h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 | h2 <;>
        simp [SimpleGraph.pathGraph_adj, G, Graph.adjBool, h1, h2]
  }
  have hnot_cog : ¬ G.induced.IsCograph := by
    intro hcog
    have hp5 : (SimpleGraph.pathGraph 5).IsCograph := (SimpleGraph.Iso.isCograph_iff iso).mp hcog
    exact nonVacuity_coGemFree_nonCograph_P5.2.2.1 hp5
  have hcg : IsCoGemFree G.induced := (isCoGemFree_congr iso).mpr isCoGemFree_pathGraph_five
  refine ⟨⟨inst, 3⟩, by dsimp [inst]; rw [hdv]; decide, hnot_cog, ?_⟩
  rw [mem_miniaturePaintingLang_iff]
  refine ⟨hcg, ?_⟩
  have hconn : G.induced.Connected := by
    have : Nonempty {v // v ∈ G.vertices} := ⟨iso.symm 0⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨w⟩ := (SimpleGraph.connected_pathGraph_add_one 4).preconnected (iso a) (iso b)
    have hmap : G.induced.Reachable (iso.symm (iso a)) (iso.symm (iso b)) :=
      ⟨w.map iso.symm.toHom⟩
    simpa using hmap
  let S1 : Set {v // v ∈ G.vertices} := {v | v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3}
  let v2 : {v // v ∈ G.vertices} := ⟨2, by simp [G]⟩
  refine canPaintInLe_iff.mpr
    ⟨[⟨Set.univ, 0⟩, ⟨S1, 1⟩, ⟨{v2}, 2⟩], isPaintingPlan_iff.mpr ⟨by simp, ?_, ?_⟩, le_rfl⟩
  · intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact isPaintingArea_univ hconn
    · refine isPaintingArea_iff.mpr ⟨⟨v2, Or.inr (Or.inl rfl)⟩, ?_⟩
      let u1 : S1 := ⟨⟨1, by simp [G]⟩, Or.inl rfl⟩
      let u2 : S1 := ⟨v2, Or.inr (Or.inl rfl)⟩
      let u3 : S1 := ⟨⟨3, by simp [G]⟩, Or.inr (Or.inr rfl)⟩
      have h12 : (G.induced.induce S1).Adj u1 u2 := (G.adjBool_eq_true_iff 1 2).mp (by decide)
      have h23 : (G.induced.induce S1).Adj u2 u3 := (G.adjBool_eq_true_iff 2 3).mp (by decide)
      intro a b
      have hreach2 : ∀ u : S1, (G.induced.induce S1).Reachable u2 u := fun u ↦ by
        rcases u.2 with h | h | h
        · have : u = u1 := Subtype.ext (Subtype.ext h); subst this; exact h12.symm.reachable
        · have : u = u2 := Subtype.ext (Subtype.ext h); subst this
          exact SimpleGraph.Reachable.refl _
        · have : u = u3 := Subtype.ext (Subtype.ext h); subst this; exact h23.reachable
      exact (hreach2 a).symm.trans (hreach2 b)
    · exact isPaintingArea_singleton G.induced v2
  · funext v
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4 := by simpa [inst, G] using v.2
    rw [applyPlan_cons, applyPlan_cons, applyPlan_cons, applyPlan_nil,
      totalPainting_apply, PaintingInstance.template_eq_getD]
    dsimp only [inst]
    rw [hdv]
    rcases hv with h | h | h | h | h
    · have hne2 : v ≠ v2 := fun e ↦ by have := congrArg Subtype.val e; dsimp [v2] at this; omega
      have hnotS : v ∉ S1 := fun hS ↦ by rcases hS with hS | hS | hS <;> omega
      rw [applyStroke_of_notMem (by simpa using hne2), applyStroke_of_notMem hnotS,
        applyStroke_of_mem (Set.mem_univ v), h]; rfl
    · have hne2 : v ≠ v2 := fun e ↦ by have := congrArg Subtype.val e; dsimp [v2] at this; omega
      have hinS : v ∈ S1 := Or.inl h
      rw [applyStroke_of_notMem (by simpa using hne2), applyStroke_of_mem hinS, h]; rfl
    · have heq2 : v = v2 := Subtype.ext h
      rw [applyStroke_of_mem (by simpa using heq2), h]; rfl
    · have hne2 : v ≠ v2 := fun e ↦ by have := congrArg Subtype.val e; dsimp [v2] at this; omega
      have hinS : v ∈ S1 := Or.inr (Or.inr h)
      rw [applyStroke_of_notMem (by simpa using hne2), applyStroke_of_mem hinS, h]; rfl
    · have hne2 : v ≠ v2 := fun e ↦ by have := congrArg Subtype.val e; dsimp [v2] at this; omega
      have hnotS : v ∉ S1 := fun hS ↦ by rcases hS with hS | hS | hS <;> omega
      rw [applyStroke_of_notMem (by simpa using hne2), applyStroke_of_notMem hnotS,
        applyStroke_of_mem (Set.mem_univ v), h]; rfl

/-- Non-degenerate YES-instance witness for Corollary 7 (split graphs): `K₃` with a pendant leaf
(`4` vertices, `3` colors, budget `3`). -/
theorem nonVacuity_decision_split :
    ∃ x : PaintingDecisionInstance,
      4 ≤ x.inst.graph.distinctVertices.length ∧
      x ∈ MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsSplit) := by
  let G : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (1, 2), (2, 3)]⟩
  let inst : PaintingInstance := ⟨G, [0, 1, 2, 0]⟩
  have hnd : G.vertices.Nodup := by decide
  have hdv : G.distinctVertices = [0, 1, 2, 3] := distinctVertices_eq_of_nodup G hnd
  refine ⟨⟨inst, 3⟩, by dsimp [inst]; rw [hdv]; decide, ?_⟩
  rw [mem_miniaturePaintingLang_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isSplit_iff_exists_isClique_isIndepSet_compl]
    refine ⟨{v | v.1 ≠ 3}, ?_, ?_⟩
    · intro u hu v hv hne
      have hu' : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by
        have hmem : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := by simpa [inst, G] using u.2
        have hne3 : u.1 ≠ 3 := hu; omega
      have hv' : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by
        have hmem : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by simpa [inst, G] using v.2
        have hne3 : v.1 ≠ 3 := hv; omega
      have hne' : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
      change G.toSimpleGraph.Adj u.1 v.1
      rw [← G.adjBool_eq_true_iff u.1 v.1]
      rcases hu' with h1 | h1 | h1 <;> rcases hv' with h2 | h2 | h2 <;>
        simp [G, Graph.adjBool, h1, h2] at hne' ⊢
    · intro u hu v hv hne _
      have hu3 : u.1 = 3 := by simpa using hu
      have hv3 : v.1 = 3 := by simpa using hv
      exact hne (Subtype.ext (hu3.trans hv3.symm))
  · have hconn : G.induced.Connected :=
      connected_four_of_adj G rfl ((G.adjBool_eq_true_iff 0 1).mp (by decide))
        ((G.adjBool_eq_true_iff 2 3).mp (by decide))
        (Or.inl ((G.adjBool_eq_true_iff 0 2).mp (by decide)))
    exact canPaintInLe_four_0120 G rfl hconn

/-- Non-degenerate YES-instance witness for Corollary 7 (co-comparability graphs, AT-free graphs,
and 3-color trees): `P₄` (`4` vertices, `3` colors, budget `3`). -/
theorem nonVacuity_decision_coComp_atFree_tree :
    ∃ x : PaintingDecisionInstance,
      4 ≤ x.inst.graph.distinctVertices.length ∧
      x ∈ MiniaturePaintingLang (fun inst ↦ IsCoComparabilityGraph inst.graph.induced) ∧
      x ∈ MiniaturePaintingLang (fun inst ↦ IsATFree inst.graph.induced) ∧
      x ∈ MiniaturePaintingLang
        (fun inst ↦ inst.graph.induced.IsTree ∧ AtMostThreeColors inst) := by
  let G : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩
  let inst : PaintingInstance := ⟨G, [0, 1, 2, 0]⟩
  have hnd : G.vertices.Nodup := by decide
  have hdv : G.distinctVertices = [0, 1, 2, 3] := distinctVertices_eq_of_nodup G hnd
  have hcoComp : IsCoComparabilityGraph G.induced := by
    rw [isCoComparabilityGraph_iff]
    let rel (a b : {v // v ∈ G.vertices}) : Prop :=
      (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 0 ∧ b.1 = 3) ∨ (a.1 = 1 ∧ b.1 = 3)
    refine ⟨{
      le := fun a b ↦ a = b ∨ rel a b
      lt := rel
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun a b c h1 h2 ↦ by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · dsimp only [rel] at h1 h2; omega
      le_antisymm := fun a b h1 h2 ↦ by
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · dsimp only [rel] at h1 h2; omega
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          · dsimp only [rel] at h; omega
          · dsimp only [rel] at h h'; omega
        · rintro ⟨rfl | h, hng⟩
          · exact (hng (Or.inl rfl)).elim
          · exact h
    }, fun u v ↦ ?_⟩
    have hu : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := by simpa [G] using u.2
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by simpa [G] using v.2
    change (u ≠ v ∧ ¬ G.toSimpleGraph.Adj u.1 v.1) ↔ rel u v ∨ rel v u
    rw [← G.adjBool_eq_true_iff u.1 v.1]
    have hne_iff : u ≠ v ↔ u.1 ≠ v.1 :=
      ⟨fun h hEq ↦ h (Subtype.ext hEq), fun h hEq ↦ h (congrArg Subtype.val hEq)⟩
    rw [hne_iff]
    rcases hu with h1 | h1 | h1 | h1 <;> rcases hv with h2 | h2 | h2 | h2 <;>
      simp [rel, G, Graph.adjBool, h1, h2]
  let v0 : {v // v ∈ G.vertices} := ⟨0, by simp [G]⟩
  let v1 : {v // v ∈ G.vertices} := ⟨1, by simp [G]⟩
  let v2 : {v // v ∈ G.vertices} := ⟨2, by simp [G]⟩
  let v3 : {v // v ∈ G.vertices} := ⟨3, by simp [G]⟩
  have hconn : G.induced.Connected :=
    connected_four_of_adj G rfl ((G.adjBool_eq_true_iff 0 1).mp (by decide))
      ((G.adjBool_eq_true_iff 2 3).mp (by decide))
      (Or.inr ((G.adjBool_eq_true_iff 1 2).mp (by decide)))
  have htree3 : G.induced.IsTree ∧ AtMostThreeColors inst := by
    refine ⟨?_, atMostThreeColors_four_0120 G rfl⟩
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hcardV : Nat.card {v // v ∈ G.vertices} = 4 := by
      have heq : {v // v ∈ G.vertices} ≃ Fin 4 := {
        toFun := fun v ↦ ⟨v.1, by
          have h : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by simpa [G] using v.2
          omega⟩
        invFun := fun i ↦ ⟨i.1, by fin_cases i <;> simp [G]⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Fin.ext rfl
      }
      rw [Nat.card_congr heq, Nat.card_fin]
    have hcardE : Nat.card G.induced.edgeSet = 3 := by
      have hedge_set : G.induced.edgeFinset = ({s(v0, v1), s(v1, v2), s(v2, v3)} : Finset _) := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
            Finset.mem_singleton, Sym2.eq_iff, Subtype.ext_iff]
          change G.toSimpleGraph.Adj a.1 b.1 ↔ _
          rw [← G.adjBool_eq_true_iff a.1 b.1]
          have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by simpa [G] using a.2
          have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := by simpa [G] using b.2
          rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
            simp [G, Graph.adjBool, v0, v1, v2, v3, h1, h2]
      have hcard_f : G.induced.edgeFinset.card = 3 := by
        rw [hedge_set, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [Subtype.ext_iff, v1, v2, v3]
        · simp [Subtype.ext_iff, v0, v1, v2, v3]
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      exact hcard_f
    rw [hcardE, hcardV]
  have hpaint : CanPaintInLe G.induced inst.template 3 := canPaintInLe_four_0120 G rfl hconn
  exact ⟨⟨inst, 3⟩, by dsimp [inst]; rw [hdv]; decide,
    mem_miniaturePaintingLang_iff.mpr ⟨hcoComp, hpaint⟩,
    mem_miniaturePaintingLang_iff.mpr ⟨isATFree_of_isCoComparability hcoComp, hpaint⟩,
    mem_miniaturePaintingLang_iff.mpr ⟨htree3, hpaint⟩⟩

/-- Non-degenerate YES-instance witness for Corollary 7 (3-color grid graphs): the `2 × 2` grid
(`4` vertices, `4` edges, `3` colors, budget `3`). -/
theorem nonVacuity_decision_grid :
    ∃ x : PaintingDecisionInstance,
      4 ≤ x.inst.graph.distinctVertices.length ∧
      x ∈ MiniaturePaintingLang (fun inst ↦ IsGridGraph inst.graph.induced ∧
        AtMostThreeColors inst) := by
  let G : Graph := ⟨[0, 1, 2, 3], [(0, 1), (2, 3), (0, 2), (1, 3)]⟩
  let inst : PaintingInstance := ⟨G, [0, 1, 2, 0]⟩
  have hnd : G.vertices.Nodup := by decide
  have hdv : G.distinctVertices = [0, 1, 2, 3] := distinctVertices_eq_of_nodup G hnd
  refine ⟨⟨inst, 3⟩, by dsimp [inst]; rw [hdv]; decide, ?_⟩
  rw [mem_miniaturePaintingLang_iff]
  refine ⟨⟨?_, atMostThreeColors_four_0120 G rfl⟩, ?_⟩
  · refine isGridGraph_of_iso_gridGraph (m := 2) (n := 2) ⟨{
      toFun := fun v ↦
        (⟨v.1 / 2, by
            have h : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by simpa [inst, G] using v.2
            omega⟩,
         ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩)
      invFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by fin_cases p <;> simp [inst, G]⟩
      left_inv := fun v ↦ Subtype.ext (by dsimp; omega)
      right_inv := fun p ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    }, ?_⟩
    intro u v
    change (gridGraph 2 2).Adj _ _ ↔ G.toSimpleGraph.Adj u.1 v.1
    rw [gridGraph_adj, ← G.adjBool_eq_true_iff u.1 v.1]
    have hu : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := by simpa [inst, G] using u.2
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by simpa [inst, G] using v.2
    rcases hu with h1 | h1 | h1 | h1 <;> rcases hv with h2 | h2 | h2 | h2 <;>
      simp [G, Graph.adjBool, h1, h2]
  · have hconn : G.induced.Connected :=
      connected_four_of_adj G rfl ((G.adjBool_eq_true_iff 0 1).mp (by decide))
        ((G.adjBool_eq_true_iff 2 3).mp (by decide))
        (Or.inl ((G.adjBool_eq_true_iff 0 2).mp (by decide)))
    exact canPaintInLe_four_0120 G rfl hconn

end Papers.arxiv_2602_00690
