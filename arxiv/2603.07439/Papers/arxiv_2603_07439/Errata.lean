module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import Papers.arxiv_2603_07439.Defs

/-!
# Counterexample Witnesses for Statement Discrepancies (`arXiv:2603.07439v3`)

This module constructs compiling counterexamples on canonical `Mathlib` and `PaperLib`
`SimpleGraph` carriers witnessing the five statement discrepancies in `arXiv:2603.07439v3`
(*2-switch: transition and stability on forests and pseudoforests* by Victor N. Schvöllner,
Adrián Pastine, and Daniel A. Jaume) documented in `README.md#formalization-notes`.

## Main declarations

- **Forest transition distance**: the nontrivial 8-vertex tree pair
  `errataTree1`, `errataTree2` with degree sequence `errataTreeDegSeq` (`errataTree1_isTree`,
  `errataTree2_isTree`, `errataTree_sdiff_ncard`, `errataTree_fswitch_inter_le_four`,
  `errataTree_fswitch_sdiff_ge_three`, `errataTree_dist_eq_three`,
  `errata_transbosques_nontrivial_trees`), where `|E(T₂) \ E(T₁)| = 3` yet the exact distance in
  `forestRealizationGraph errataTreeDegSeq` is `3 > 3 - 1`.
- **Two-unicyclic p-switch characterization (`\label{pswitchcaract}` (2))**:
  `errataUnicyclicLeft`, `errataUnicyclicRight`, `errataPSwitchGraph`, `errataPSwitch`, and
  `errata_pswitchcaract_part2` exhibit a p-switch between forest edges of two distinct unicyclic
  components on `Fin 8` where the components of `G - ab - cd` containing `b` and `c` are cycles
  ($K_3$), not trees.
- **Same-component p-switch characterization (`\label{pswitchcaract}` (3))**:
  `errataSameForGraph`, `errataSameForSwitch`, and `errata_pswitchcaract_part3_same_for_component`
  exhibit a valid 2-switch on a unicyclic graph on `Fin 7` whose removed edges `s(3, 4)` and
  `s(5, 6)` lie in the same component of `\mathrm{For}(U)` yet fail to yield a pseudoforest.
- **Forest reduction with isolated vertices**: `errataK3PlusIsolate`,
  `errataK3PlusIsolateDegSeq`, and `errata_pseudo_to_forest_isolated` show `K_3 ⊔ K_1` on `Fin 4`
  has `cycleCount = 1 < 2 = componentCount`, yet its degree sequence `![2, 2, 2, 0]` has no
  acyclic realization.
- **Edge covers and Gallai's identity with isolated vertices**:
  `errataSingleEdgeFin4` and `errata_edgecover_isolated` show that a single edge plus two isolated
  vertices on `Fin 4` has `edgeCoverFinsets = ∅` and violates
  `edgeCoverNumber G + G.maxMatchingSize = |V|`.

## Source correspondence

Corresponds to statement discrepancies in the compiled TeX source of `arXiv:2603.07439v3`:
- Section 3 (`\label{transbosques}`, L503–530).
- Section 5 (`\label{pswitchcaract}`, L680–684).
- Section 6 (`\label{pseudo>>>forest}`, L763–767).
- Section 8.1 (`\label{edgecover_stable}`, L1288–1299).

## Formalization Notes

Provides the compiling counterexample witnesses referenced by `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. Nontrivial `F ≠ F'` Counterexample to `\label{transbosques}` on `Fin 8` -/

/-- First 8-vertex tree (`P_8` along `[0, 3, 1, 2, 7, 4, 6, 5]`) for the nontrivial counterexample
to `\label{transbosques}`: edge set `{(0,3),(1,2),(1,3),(2,7),(4,6),(4,7),(5,6)}`. -/
def errataTree1 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 3), s(1, 2), s(1, 3), s(2, 7), s(4, 6), s(4, 7), s(5, 6)}

/-- Second 8-vertex tree (`P_8` along `[0, 7, 4, 6, 3, 1, 2, 5]`) for the nontrivial
counterexample to `\label{transbosques}`: edge set
`{(0,7),(1,2),(1,3),(2,5),(3,6),(4,6),(4,7)}`. -/
def errataTree2 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 7), s(1, 2), s(1, 3), s(2, 5), s(3, 6), s(4, 6), s(4, 7)}

/-- Shared degree sequence `![1, 2, 2, 2, 2, 1, 2, 2]` of `errataTree1` and `errataTree2`. -/
def errataTreeDegSeq : Fin 8 → ℕ := ![1, 2, 2, 2, 2, 1, 2, 2]

private instance instDecidableRelErrataTree1 : DecidableRel errataTree1.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 7) ∨
      s(u, v) = s(4, 6) ∨ s(u, v) = s(4, 7) ∨ s(u, v) = s(5, 6)) ∧ u ≠ v)
    (by simp [errataTree1, or_assoc])

private instance instDecidableRelErrataTree2 : DecidableRel errataTree2.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 7) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 5) ∨
      s(u, v) = s(3, 6) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(4, 7)) ∧ u ≠ v)
    (by simp [errataTree2, or_assoc])

private def errataPath8Equiv (f g : Fin 8 → Fin 8)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) : Fin 8 ≃ Fin 8 where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf

private lemma isTree_of_path8_iso {G : SimpleGraph (Fin 8)}
    (f g : Fin 8 → Fin 8) (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i)
    (hrel : ∀ u v : Fin 8, G.Adj (f u) (f v) ↔ (pathGraph 8).Adj u v) : G.IsTree := by
  let e : pathGraph 8 ≃g G :=
    { toEquiv := errataPath8Equiv f g hfg hgf
      map_rel_iff' := fun {u v} ↦ hrel u v }
  exact e.isTree_iff.mp (isTree_pathGraph_add_one 7)

/-- `errataTree1` is a tree on `Fin 8`. -/
theorem errataTree1_isTree : errataTree1.IsTree := by
  refine isTree_of_path8_iso ![0, 3, 1, 2, 7, 4, 6, 5] ![0, 2, 3, 1, 5, 7, 6, 4]
    (by decide) (by decide) ?_
  decide

/-- `errataTree2` is a tree on `Fin 8`. -/
theorem errataTree2_isTree : errataTree2.IsTree := by
  refine isTree_of_path8_iso ![0, 7, 4, 6, 3, 1, 2, 5] ![0, 5, 6, 4, 2, 7, 3, 1]
    (by decide) (by decide) ?_
  decide

/-- `errataTree1` realizes `errataTreeDegSeq`. -/
theorem errataTree1_hasDegreeSeq : HasDegreeSeq errataTreeDegSeq errataTree1 := by
  rw [hasDegreeSeq_iff_degree]
  intro v
  fin_cases v <;> decide

/-- `errataTree2` realizes `errataTreeDegSeq`. -/
theorem errataTree2_hasDegreeSeq : HasDegreeSeq errataTreeDegSeq errataTree2 := by
  rw [hasDegreeSeq_iff_degree]
  intro v
  fin_cases v <;> decide

/-- `errataTree1` and `errataTree2` are distinct graphs on `Fin 8`. -/
theorem errataTree1_ne_errataTree2 : errataTree1 ≠ errataTree2 := by
  intro heq
  have hadj : errataTree1.Adj 0 3 := by decide
  rw [heq] at hadj
  exact absurd hadj (by decide)

private lemma errataTree2_edgeFinset_card : errataTree2.edgeFinset.card = 7 := by decide

/-- `errataTree2` has exactly `3` edges not in `errataTree1` (`{(0,7), (2,5), (3,6)}`). -/
theorem errataTree_sdiff_ncard : (errataTree2.edgeSet \ errataTree1.edgeSet).ncard = 3 := by
  have heq : errataTree2.edgeSet \ errataTree1.edgeSet =
      ((errataTree2.edgeFinset \ errataTree1.edgeFinset : Finset (Sym2 (Fin 8))) :
        Set (Sym2 (Fin 8))) := by
    simp [Finset.coe_sdiff]
  rw [heq, Set.ncard_coe_finset]
  decide

private def isValidErrataTree1Bool (a b c d : Fin 8) : Bool :=
  decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    errataTree1.Adj a b ∧ errataTree1.Adj c d ∧
    ¬ errataTree1.Adj a c ∧ ¬ errataTree1.Adj b d)

private def switchedEdgeFinset1 (a b c d : Fin 8) : Finset (Sym2 (Fin 8)) :=
  (errataTree1.edgeFinset \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)}

private lemma coe_switchedEdgeFinset1 {τ : TwoSwitch (Fin 8)} (hv : τ.IsValid errataTree1) :
    ((switchedEdgeFinset1 τ.a τ.b τ.c τ.d : Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8))) =
      (τ.apply errataTree1).edgeSet := by
  rw [τ.edgeSet_apply_of_isValid hv]
  simp [switchedEdgeFinset1, Finset.coe_sdiff]

private lemma valid_switch_errataTree1_inter_gt_four_cases :
    ∀ a b c d : Fin 8,
      isValidErrataTree1Bool a b c d = true →
      4 < (switchedEdgeFinset1 a b c d ∩ errataTree2.edgeFinset).card →
      ({s(1, 2), s(2, 3), s(1, 3)} : Finset (Sym2 (Fin 8))) ⊆ switchedEdgeFinset1 a b c d ∨
        ({s(4, 6), s(6, 7), s(4, 7)} : Finset (Sym2 (Fin 8))) ⊆ switchedEdgeFinset1 a b c d ∨
        ({s(1, 2), s(2, 7), s(4, 7), s(4, 6), s(3, 6), s(1, 3)} : Finset (Sym2 (Fin 8))) ⊆
          switchedEdgeFinset1 a b c d := by
  decide

private lemma not_isAcyclic_of_triangle_verts {W : Type*} {G : SimpleGraph W} {u v w : W}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (euv : G.Adj u v) (evw : G.Adj v w) (ewu : G.Adj w u) : ¬ G.IsAcyclic := by
  intro hacyc
  let c : G.Walk u u := Walk.cons euv (Walk.cons evw (Walk.cons ewu Walk.nil))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.nil, by simp [hwu]⟩
      · simp [hvw, huv.symm]
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvw h2
        · exact hwu h1.symm
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hwu h1.symm
        · exact hvw h2
  exact hacyc c hc

private lemma not_isAcyclic_of_six_cycle_127463 {G : SimpleGraph (Fin 8)}
    (h12 : G.Adj 1 2) (h27 : G.Adj 2 7) (h74 : G.Adj 7 4)
    (h46 : G.Adj 4 6) (h63 : G.Adj 6 3) (h31 : G.Adj 3 1) : ¬ G.IsAcyclic := by
  intro hacyc
  let c : G.Walk 1 1 :=
    Walk.cons h12 (Walk.cons h27 (Walk.cons h74 (Walk.cons h46 (Walk.cons h63
      (Walk.cons h31 Walk.nil)))))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]
      refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]
      refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]
      refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simp⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      decide
  exact hacyc c hc

/-- Refutation of the key claim at Section 3, L503 of `arXiv:2603.07439v3`: for **every** f-switch
`τ` on `errataTree1`, `τ.apply errataTree1` shares at most `4` edges with `errataTree2` (the same
`4` edges `errataTree1` itself already shares with `errataTree2`), because every valid 2-switch on
`errataTree1` that increases `|E(τ(T₁)) ∩ E(T₂)|` to `5` creates either a triangle (`{1,2,3}` or
`{4,6,7}`) or the 6-cycle `1-2-7-4-6-3-1`. -/
theorem errataTree_fswitch_inter_le_four (τ : TwoSwitch (Fin 8))
    (hτ : IsFSwitch τ errataTree1) :
    ((τ.apply errataTree1).edgeSet ∩ errataTree2.edgeSet).ncard ≤ 4 := by
  obtain ⟨_, hval, hacyc⟩ := (isFSwitch_iff τ errataTree1).mp hτ
  have hcoe : (τ.apply errataTree1).edgeSet ∩ errataTree2.edgeSet =
      (((switchedEdgeFinset1 τ.a τ.b τ.c τ.d ∩ errataTree2.edgeFinset :
        Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8)))) := by
    rw [Finset.coe_inter, coe_switchedEdgeFinset1 hval, errataTree2.coe_edgeFinset]
  rw [hcoe, Set.ncard_coe_finset]
  by_contra hgt
  push Not at hgt
  have hbool : isValidErrataTree1Bool τ.a τ.b τ.c τ.d = true := by
    simp only [isValidErrataTree1Bool, decide_eq_true_eq]
    exact (τ.isValid_iff errataTree1).mp hval
  have hmem_adj : ∀ {x y : Fin 8},
      s(x, y) ∈ switchedEdgeFinset1 τ.a τ.b τ.c τ.d → (τ.apply errataTree1).Adj x y := by
    intro x y hmem
    have hx : s(x, y) ∈ (τ.apply errataTree1).edgeSet := by
      rw [← coe_switchedEdgeFinset1 hval]
      exact hmem
    exact hx
  rcases valid_switch_errataTree1_inter_gt_four_cases τ.a τ.b τ.c τ.d hbool hgt with
    htri1 | htri2 | hhex
  · exact not_isAcyclic_of_triangle_verts (u := (1 : Fin 8)) (v := 2) (w := 3)
      (by decide) (by decide) (by decide)
      (hmem_adj (htri1 (by decide)))
      (hmem_adj (htri1 (by decide)))
      (hmem_adj (by have hs : (s(3, 1) : Sym2 (Fin 8)) = s(1, 3) := Sym2.eq_swap
                    rw [hs]; exact htri1 (by decide)))
      hacyc
  · exact not_isAcyclic_of_triangle_verts (u := (4 : Fin 8)) (v := 6) (w := 7)
      (by decide) (by decide) (by decide)
      (hmem_adj (htri2 (by decide)))
      (hmem_adj (htri2 (by decide)))
      (hmem_adj (by have hs : (s(7, 4) : Sym2 (Fin 8)) = s(4, 7) := Sym2.eq_swap
                    rw [hs]; exact htri2 (by decide)))
      hacyc
  · exact not_isAcyclic_of_six_cycle_127463
      (hmem_adj (hhex (by decide)))
      (hmem_adj (hhex (by decide)))
      (hmem_adj (by have hs : (s(7, 4) : Sym2 (Fin 8)) = s(4, 7) := Sym2.eq_swap
                    rw [hs]; exact hhex (by decide)))
      (hmem_adj (hhex (by decide)))
      (hmem_adj (by have hs : (s(6, 3) : Sym2 (Fin 8)) = s(3, 6) := Sym2.eq_swap
                    rw [hs]; exact hhex (by decide)))
      (hmem_adj (by have hs : (s(3, 1) : Sym2 (Fin 8)) = s(1, 3) := Sym2.eq_swap
                    rw [hs]; exact hhex (by decide)))
      hacyc

/-- Every f-switch `τ` on `errataTree1` leaves at least `3` edges of `errataTree2` outside
`τ.apply errataTree1`. -/
theorem errataTree_fswitch_sdiff_ge_three (τ : TwoSwitch (Fin 8))
    (hτ : IsFSwitch τ errataTree1) :
    3 ≤ (errataTree2.edgeSet \ (τ.apply errataTree1).edgeSet).ncard := by
  classical
  have hle := errataTree_fswitch_inter_le_four τ hτ
  let E₁ := (τ.apply errataTree1).edgeFinset
  let E₂ := errataTree2.edgeFinset
  have hsdiff : (errataTree2.edgeSet \ (τ.apply errataTree1).edgeSet).ncard = (E₂ \ E₁).card := by
    have heq : errataTree2.edgeSet \ (τ.apply errataTree1).edgeSet =
        ((E₂ \ E₁ : Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8))) := by
      simp [E₁, E₂, Finset.coe_sdiff]
    rw [heq, Set.ncard_coe_finset]
  have hinter : ((τ.apply errataTree1).edgeSet ∩ errataTree2.edgeSet).ncard =
      (E₂ ∩ E₁).card := by
    have heq : (τ.apply errataTree1).edgeSet ∩ errataTree2.edgeSet =
        ((E₂ ∩ E₁ : Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8))) := by
      simp [E₁, E₂, Finset.coe_inter, Set.inter_comm]
    rw [heq, Set.ncard_coe_finset]
  have hpart : (E₂ \ E₁).card + (E₂ ∩ E₁).card = E₂.card :=
    Finset.card_sdiff_add_card_inter E₂ E₁
  have hcard2 : E₂.card = 7 := errataTree2_edgeFinset_card
  omega

private lemma sdiff_ncard_le_two_of_adjByTwoSwitch {G H : SimpleGraph (Fin 8)}
    (hadj : AdjByTwoSwitch G H) : (H.edgeSet \ G.edgeSet).ncard ≤ 2 := by
  obtain ⟨τ, hval, rfl⟩ := (adjByTwoSwitch_iff G H).mp hadj
  have hsub : (τ.apply G).edgeSet \ G.edgeSet ⊆ {s(τ.a, τ.c), s(τ.b, τ.d)} := by
    intro e he
    rw [τ.edgeSet_apply_of_isValid hval] at he
    rcases he.1 with h1 | h2
    · exact absurd h1.1 he.2
    · exact h2
  have hfin : ({s(τ.a, τ.c), s(τ.b, τ.d)} : Set (Sym2 (Fin 8))).Finite := Set.toFinite _
  calc ((τ.apply G).edgeSet \ G.edgeSet).ncard
      ≤ ({s(τ.a, τ.c), s(τ.b, τ.d)} : Set (Sym2 (Fin 8))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ 2 := by
        rw [← Finset.coe_pair, Set.ncard_coe_finset]
        exact Finset.card_le_two

/-- Vertex `errataTree1` in `forestRealizationGraph errataTreeDegSeq`. -/
def errataForestVert1 : ConstrainedRealization errataTreeDegSeq (fun G ↦ G.IsAcyclic) :=
  ⟨⟨errataTree1, errataTree1_hasDegreeSeq⟩, errataTree1_isTree.isAcyclic⟩

/-- Vertex `errataTree2` in `forestRealizationGraph errataTreeDegSeq`. -/
def errataForestVert2 : ConstrainedRealization errataTreeDegSeq (fun G ↦ G.IsAcyclic) :=
  ⟨⟨errataTree2, errataTree2_hasDegreeSeq⟩, errataTree2_isTree.isAcyclic⟩

private def errataMidGraph1 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 3), s(2, 3), s(2, 7), s(4, 6), s(4, 7), s(5, 6)}

private def errataMidGraph2 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 3), s(2, 5), s(2, 7), s(3, 6), s(4, 6), s(4, 7)}

private instance instDecidableRelErrataMidGraph1 : DecidableRel errataMidGraph1.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 7) ∨
      s(u, v) = s(4, 6) ∨ s(u, v) = s(4, 7) ∨ s(u, v) = s(5, 6)) ∧ u ≠ v)
    (by simp [errataMidGraph1, or_assoc])

private instance instDecidableRelErrataMidGraph2 : DecidableRel errataMidGraph2.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 5) ∨ s(u, v) = s(2, 7) ∨
      s(u, v) = s(3, 6) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(4, 7)) ∧ u ≠ v)
    (by simp [errataMidGraph2, or_assoc])

private lemma errataMidGraph1_isTree : errataMidGraph1.IsTree := by
  refine isTree_of_path8_iso ![0, 1, 3, 2, 7, 4, 6, 5] ![0, 1, 3, 2, 5, 7, 6, 4]
    (by decide) (by decide) ?_
  decide

private lemma errataMidGraph2_isTree : errataMidGraph2.IsTree := by
  refine isTree_of_path8_iso ![0, 1, 3, 6, 4, 7, 2, 5] ![0, 1, 6, 2, 4, 7, 3, 5]
    (by decide) (by decide) ?_
  decide

private lemma errataMidGraph1_hasDegreeSeq : HasDegreeSeq errataTreeDegSeq errataMidGraph1 := by
  rw [hasDegreeSeq_iff_degree]
  intro v
  fin_cases v <;> decide

private lemma errataMidGraph2_hasDegreeSeq : HasDegreeSeq errataTreeDegSeq errataMidGraph2 := by
  rw [hasDegreeSeq_iff_degree]
  intro v
  fin_cases v <;> decide

private lemma errataStep1_adj : AdjByTwoSwitch errataTree1 errataMidGraph1 := by
  rw [adjByTwoSwitch_iff]
  let τ : TwoSwitch (Fin 8) := ⟨0, 3, 1, 2⟩
  have hval : τ.IsValid errataTree1 := by
    rw [TwoSwitch.isValid_iff]
    decide
  refine ⟨τ, hval, ?_⟩
  ext u v
  rw [τ.adj_apply_of_isValid hval]
  revert u v
  decide

private lemma errataStep2_adj : AdjByTwoSwitch errataMidGraph1 errataMidGraph2 := by
  rw [adjByTwoSwitch_iff]
  let τ : TwoSwitch (Fin 8) := ⟨2, 3, 5, 6⟩
  have hval : τ.IsValid errataMidGraph1 := by
    rw [TwoSwitch.isValid_iff]
    decide
  refine ⟨τ, hval, ?_⟩
  ext u v
  rw [τ.adj_apply_of_isValid hval]
  revert u v
  decide

private lemma errataStep3_adj : AdjByTwoSwitch errataMidGraph2 errataTree2 := by
  rw [adjByTwoSwitch_iff]
  let τ : TwoSwitch (Fin 8) := ⟨0, 1, 7, 2⟩
  have hval : τ.IsValid errataMidGraph2 := by
    rw [TwoSwitch.isValid_iff]
    decide
  refine ⟨τ, hval, ?_⟩
  ext u v
  rw [τ.adj_apply_of_isValid hval]
  revert u v
  decide

private lemma walk_length_ge_three_errataTrees :
    ∀ {U : ConstrainedRealization errataTreeDegSeq (fun G ↦ G.IsAcyclic)}
      (q : (forestRealizationGraph errataTreeDegSeq).Walk U errataForestVert2),
      U = errataForestVert1 → 3 ≤ q.length
  | _, .nil, hU =>
    absurd (congrArg (fun X ↦ X.1.1) hU).symm errataTree1_ne_errataTree2
  | _, .cons h1 .nil, hU => by
    subst hU
    have hadj : AdjByTwoSwitch errataTree1 errataTree2 :=
      (constrainedRealizationGraph_adj _ _ errataForestVert1 errataForestVert2).mp h1
    have hsdiff := sdiff_ncard_le_two_of_adjByTwoSwitch hadj
    have h3 := errataTree_sdiff_ncard
    omega
  | _, .cons (v := W₁) h1 (.cons h2 .nil), hU => by
    subst hU
    have hadj1 : AdjByTwoSwitch errataTree1 W₁.1.1 :=
      (constrainedRealizationGraph_adj _ _ errataForestVert1 W₁).mp h1
    have hadj2 : AdjByTwoSwitch W₁.1.1 errataTree2 :=
      (constrainedRealizationGraph_adj _ _ W₁ errataForestVert2).mp h2
    obtain ⟨τ, hval, hW⟩ := (adjByTwoSwitch_iff errataTree1 W₁.1.1).mp hadj1
    have hfsw : IsFSwitch τ errataTree1 :=
      (isFSwitch_iff τ errataTree1).mpr
        ⟨errataTree1_isTree.isAcyclic, hval, hW.symm ▸ W₁.2⟩
    have h3 := errataTree_fswitch_sdiff_ge_three τ hfsw
    rw [hW] at h3
    have h2le := sdiff_ncard_le_two_of_adjByTwoSwitch hadj2
    omega
  | _, .cons _ (.cons _ (.cons _ _)), _ => by
    simp

/-- The exact distance between `errataTree1` and `errataTree2` in
`forestRealizationGraph errataTreeDegSeq` is `3`. -/
theorem errataTree_dist_eq_three :
    (forestRealizationGraph errataTreeDegSeq).dist errataForestVert1 errataForestVert2 = 3 := by
  let M₁ : ConstrainedRealization errataTreeDegSeq (fun G ↦ G.IsAcyclic) :=
    ⟨⟨errataMidGraph1, errataMidGraph1_hasDegreeSeq⟩, errataMidGraph1_isTree.isAcyclic⟩
  let M₂ : ConstrainedRealization errataTreeDegSeq (fun G ↦ G.IsAcyclic) :=
    ⟨⟨errataMidGraph2, errataMidGraph2_hasDegreeSeq⟩, errataMidGraph2_isTree.isAcyclic⟩
  have hadj1 : (forestRealizationGraph errataTreeDegSeq).Adj errataForestVert1 M₁ :=
    (constrainedRealizationGraph_adj _ _ errataForestVert1 M₁).mpr errataStep1_adj
  have hadj2 : (forestRealizationGraph errataTreeDegSeq).Adj M₁ M₂ :=
    (constrainedRealizationGraph_adj _ _ M₁ M₂).mpr errataStep2_adj
  have hadj3 : (forestRealizationGraph errataTreeDegSeq).Adj M₂ errataForestVert2 :=
    (constrainedRealizationGraph_adj _ _ M₂ errataForestVert2).mpr errataStep3_adj
  let p3 : (forestRealizationGraph errataTreeDegSeq).Walk errataForestVert1 errataForestVert2 :=
    Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 Walk.nil))
  have hle3 :
      (forestRealizationGraph errataTreeDegSeq).dist errataForestVert1 errataForestVert2 ≤ 3 :=
    (forestRealizationGraph errataTreeDegSeq).dist_le p3
  obtain ⟨q, hq⟩ := p3.reachable.exists_walk_length_eq_dist
  have hge3 := walk_length_ge_three_errataTrees q rfl
  omega

/-- Complete nontrivial counterexample to `\label{transbosques}` (Section 3, L525–530 of
`arXiv:2603.07439v3`) on 8-vertex trees: `errataTree1 ≠ errataTree2` are trees with the same
degree sequence `errataTreeDegSeq` and `|E(T₂) \ E(T₁)| = 3`, yet their exact distance in
`forestRealizationGraph errataTreeDegSeq` is `3 > 3 - 1 = 2`. -/
theorem errata_transbosques_nontrivial_trees :
    errataTree1.IsTree ∧ errataTree2.IsTree ∧ errataTree1 ≠ errataTree2 ∧
      HasDegreeSeq errataTreeDegSeq errataTree1 ∧
      HasDegreeSeq errataTreeDegSeq errataTree2 ∧
      (errataTree2.edgeSet \ errataTree1.edgeSet).ncard = 3 ∧
      (forestRealizationGraph errataTreeDegSeq).dist errataForestVert1 errataForestVert2 = 3 ∧
      (errataTree2.edgeSet \ errataTree1.edgeSet).ncard - 1 <
        (forestRealizationGraph errataTreeDegSeq).dist errataForestVert1 errataForestVert2 := by
  refine ⟨errataTree1_isTree, errataTree2_isTree, errataTree1_ne_errataTree2,
    errataTree1_hasDegreeSeq, errataTree2_hasDegreeSeq, errataTree_sdiff_ncard,
    errataTree_dist_eq_three, ?_⟩
  rw [errataTree_sdiff_ncard, errataTree_dist_eq_three]
  decide

/-! ### 2. `\label{pswitchcaract}` (2) on Two Unicyclic Components (`Fin 8`) -/

/-- Unicyclic component $U$ on `{0, 1, 2, 3}` embedded in `Fin 8`: triangle `{0, 1, 2}` plus
pendant edge `(2, 3)`. -/
def errataUnicyclicLeft : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(2, 3)}

/-- Unicyclic component $U'$ on `{4, 5, 6, 7}` embedded in `Fin 8`: triangle `{4, 5, 6}` plus
pendant edge `(6, 7)`. -/
def errataUnicyclicRight : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet {s(4, 5), s(5, 6), s(4, 6), s(6, 7)}

/-- Disjoint union $G = U \sqcup U'$ on `Fin 8`. -/
def errataPSwitchGraph : SimpleGraph (Fin 8) :=
  errataUnicyclicLeft ⊔ errataUnicyclicRight

/-- The 2-switch $\tau = \binom{3\ 2}{6\ 7}$ (`a = 3, b = 2, c = 6, d = 7`) swapping the two
pendant forest edges `(3, 2)` and `(6, 7)`. -/
def errataPSwitch : TwoSwitch (Fin 8) := ⟨3, 2, 6, 7⟩

private instance instDecidableRelErrataPSwitchGraph : DecidableRel errataPSwitchGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(2, 3)) ∧ u ≠ v) ∨
      ((s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(6, 7)) ∧ u ≠ v))
    (by simp [errataPSwitchGraph, errataUnicyclicLeft, errataUnicyclicRight, or_assoc])

private def errataPSwitchResult : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(0, 2), s(2, 7), s(4, 5), s(5, 6), s(4, 6), s(3, 6)}

private instance instDecidableRelErrataPSwitchResult : DecidableRel errataPSwitchResult.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(2, 7) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(3, 6)) ∧ u ≠ v)
    (by simp [errataPSwitchResult, or_assoc])

private def errataPawFin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(2, 3)}

private instance instDecidableRelErrataPawFin4 : DecidableRel errataPawFin4.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(2, 3)) ∧ u ≠ v)
    (by simp [errataPawFin4, or_assoc])

private lemma errataPawFin4_card_edgeFinset : errataPawFin4.edgeFinset.card = 4 := by decide

private lemma degree_one_not_mem_cycleVerts {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    {v : Fin 8} (hdeg : G.degree v = 1) (hmem : v ∈ cycleVerts G) : False := by
  obtain ⟨u, c, hc, hv⟩ := (mem_cycleVerts G v).mp hmem
  have h2 := two_le_degree_of_mem_cycle_support hc hv
  omega

private lemma isPseudoforest_of_outNeighbor_map {G : SimpleGraph (Fin 8)}
    (next : Fin 8 → Fin 8)
    (hnext : ∀ u v : Fin 8, G.Adj u v → v = next u ∨ u = next v) : G.IsPseudoforest := by
  rw [isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le]
  intro S
  classical
  let H := G.induce (S : Set (Fin 8))
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  let tail : H.edgeFinset → S := fun e ↦
    if e.1.out.2.1 = next e.1.out.1.1 then e.1.out.1 else e.1.out.2
  have hinj : Function.Injective tail := by
    intro e₁ e₂ heq
    have hadj : ∀ e : H.edgeFinset, G.Adj e.1.out.1.1 e.1.out.2.1 := fun e ↦ by
      have h' : H.Adj e.1.out.1 e.1.out.2 := by
        rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
        exact mem_edgeFinset.mp e.2
      exact h'
    let head : H.edgeFinset → S := fun e ↦
      if e.1.out.2.1 = next e.1.out.1.1 then e.1.out.2 else e.1.out.1
    have hhead_eq : ∀ e : H.edgeFinset, (head e).1 = next (tail e).1 := fun e ↦ by
      dsimp only [tail, head]
      split_ifs with h
      · exact h
      · exact (hnext _ _ (hadj e)).resolve_left h
    have hsym_eq : ∀ e : H.edgeFinset, s(tail e, head e) = e.1 := fun e ↦ by
      dsimp only [tail, head]
      split_ifs
      · exact Sym2.mk_fst_out_snd_out e.1
      · rw [Sym2.eq_swap]
        exact Sym2.mk_fst_out_snd_out e.1
    have hh : head e₁ = head e₂ := Subtype.ext <| by
      rw [hhead_eq e₁, hhead_eq e₂, congrArg Subtype.val heq]
    exact Subtype.ext ((hsym_eq e₁).symm.trans (by rw [heq, hh]; exact hsym_eq e₂))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tail hinj

private lemma errataPSwitchGraph_isPseudoforest : errataPSwitchGraph.IsPseudoforest := by
  refine isPseudoforest_of_outNeighbor_map ![1, 2, 0, 2, 5, 6, 4, 6] ?_
  decide

private lemma errataPSwitchResult_isPseudoforest : errataPSwitchResult.IsPseudoforest := by
  refine isPseudoforest_of_outNeighbor_map ![1, 2, 0, 6, 5, 6, 4, 2] ?_
  decide

private lemma errataPSwitchGraph_stay_lt4 {x y : Fin 8}
    (p : errataPSwitchGraph.Walk x y) (hx : x.val < 4) : y.val < 4 := by
  induction p with
  | nil => exact hx
  | @cons a b _ hab _ ih =>
    apply ih
    have hstep : ∀ u v : Fin 8, errataPSwitchGraph.Adj u v → u.val < 4 → v.val < 4 := by decide
    exact hstep a b hab hx

private lemma errataPSwitchGraph_mem_comp0_iff (v : Fin 8) :
    v ∈ (errataPSwitchGraph.connectedComponentMk 0).supp ↔ v.val < 4 := by
  rw [ConnectedComponent.mem_supp_iff]
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨p⟩ := ConnectedComponent.exact h.symm
    exact errataPSwitchGraph_stay_lt4 p (by decide)
  · symm
    apply ConnectedComponent.sound
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : errataPSwitchGraph.Adj 0 2)).trans
        (Adj.reachable (by decide : errataPSwitchGraph.Adj 2 3))
    · exfalso; exact absurd hv (by decide)
    · exfalso; exact absurd hv (by decide)
    · exfalso; exact absurd hv (by decide)
    · exfalso; exact absurd hv (by decide)

private lemma errataPSwitchGraph_mem_comp4_iff (v : Fin 8) :
    v ∈ (errataPSwitchGraph.connectedComponentMk 4).supp ↔ 4 ≤ v.val := by
  rw [ConnectedComponent.mem_supp_iff]
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨p⟩ := ConnectedComponent.exact h
    by_contra hlt
    push Not at hlt
    have h4 := errataPSwitchGraph_stay_lt4 p hlt
    omega
  · symm
    apply ConnectedComponent.sound
    fin_cases v
    · exfalso; exact absurd hv (by decide)
    · exfalso; exact absurd hv (by decide)
    · exfalso; exact absurd hv (by decide)
    · exfalso; exact absurd hv (by decide)
    · exact Reachable.refl 4
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : errataPSwitchGraph.Adj 4 6)).trans
        (Adj.reachable (by decide : errataPSwitchGraph.Adj 6 7))

private lemma errataPSwitch_isPSwitch : IsPSwitch errataPSwitch errataPSwitchGraph := by
  have hval : errataPSwitch.IsValid errataPSwitchGraph := by
    rw [TwoSwitch.isValid_iff]
    decide
  have happly : errataPSwitch.apply errataPSwitchGraph = errataPSwitchResult := by
    ext u v
    rw [errataPSwitch.adj_apply_of_isValid hval]
    revert u v
    decide
  exact (isPSwitch_iff errataPSwitch errataPSwitchGraph).mpr
    ⟨errataPSwitchGraph_isPseudoforest, hval, happly ▸ errataPSwitchResult_isPseudoforest⟩

/-- Predicate asserting that the subgraph of a finite graph `G` induced by a connected component
`C` is unicyclic (`SimpleGraph.IsUnicyclic`). -/
def CompIsUnicyclic {V : Type*} [Fintype V] (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  by classical exact (G.induce C.supp).IsUnicyclic

lemma compIsUnicyclic_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (C : G.ConnectedComponent)
    [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj] :
    CompIsUnicyclic G C ↔ (G.induce C.supp).IsUnicyclic := by
  dsimp only [CompIsUnicyclic]
  simp only [isUnicyclic_iff, ← Set.ncard_coe_finset, coe_edgeFinset, ← Nat.card_eq_fintype_card]

private lemma errataPSwitchGraph_comp0_isUnicyclic :
    CompIsUnicyclic errataPSwitchGraph (errataPSwitchGraph.connectedComponentMk 0) := by
  classical
  let C₁ := errataPSwitchGraph.connectedComponentMk 0
  rw [compIsUnicyclic_iff, isUnicyclic_iff]
  refine ⟨C₁.connected_toSimpleGraph, ?_⟩
  let emb : Fin 4 ≃ C₁.supp :=
    { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, (errataPSwitchGraph_mem_comp0_iff _).mpr i.isLt⟩
      invFun := fun x ↦ ⟨x.1.val, (errataPSwitchGraph_mem_comp0_iff x.1).mp x.2⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun x ↦ by ext; rfl }
  let iso1 : errataPawFin4 ≃g errataPSwitchGraph.induce C₁.supp :=
    { toEquiv := emb
      map_rel_iff' := fun {u v} ↦ by
        change errataPSwitchGraph.Adj ⟨u.val, _⟩ ⟨v.val, _⟩ ↔ errataPawFin4.Adj u v
        fin_cases u <;> fin_cases v <;> decide }
  rw [← iso1.card_edgeFinset_eq, ← Fintype.card_congr emb, errataPawFin4_card_edgeFinset,
    Fintype.card_fin]

private lemma errataPSwitchGraph_comp4_isUnicyclic :
    CompIsUnicyclic errataPSwitchGraph (errataPSwitchGraph.connectedComponentMk 4) := by
  classical
  let C₂ := errataPSwitchGraph.connectedComponentMk 4
  rw [compIsUnicyclic_iff, isUnicyclic_iff]
  refine ⟨C₂.connected_toSimpleGraph, ?_⟩
  let emb : Fin 4 ≃ C₂.supp :=
    { toFun := fun i ↦ ⟨⟨i.val + 4, by omega⟩,
        (errataPSwitchGraph_mem_comp4_iff _).mpr (by dsimp; omega)⟩
      invFun := fun x ↦ ⟨x.1.val - 4, by
        have hx := (errataPSwitchGraph_mem_comp4_iff x.1).mp x.2
        have hlt := x.1.isLt
        omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun x ↦ by
        have hx := (errataPSwitchGraph_mem_comp4_iff x.1).mp x.2
        ext; dsimp; omega }
  let iso2 : errataPawFin4 ≃g errataPSwitchGraph.induce C₂.supp :=
    { toEquiv := emb
      map_rel_iff' := fun {u v} ↦ by
        change errataPSwitchGraph.Adj ⟨u.val + 4, _⟩ ⟨v.val + 4, _⟩ ↔ errataPawFin4.Adj u v
        fin_cases u <;> fin_cases v <;> decide }
  rw [← iso2.card_edgeFinset_eq, ← Fintype.card_congr emb, errataPawFin4_card_edgeFinset,
    Fintype.card_fin]

private lemma errataPSwitch_forest_edges :
    s(errataPSwitch.a, errataPSwitch.b) ∈ (forestSubgraph errataPSwitchGraph).edgeSet ∧
      s(errataPSwitch.c, errataPSwitch.d) ∈ (forestSubgraph errataPSwitchGraph).edgeSet := by
  refine ⟨?_, ?_⟩
  · rw [mem_edgeSet, forestSubgraph_adj]
    exact ⟨by decide, fun h ↦ degree_one_not_mem_cycleVerts (v := 3) (by decide) h.1⟩
  · rw [mem_edgeSet, forestSubgraph_adj]
    exact ⟨by decide, fun h ↦ degree_one_not_mem_cycleVerts (v := 7) (by decide) h.2⟩

/-- The residual graph `errataPSwitchGraph - ab - cd` after removing the two forest edges of
`errataPSwitch`. -/
def errataPSwitchResidual : SimpleGraph (Fin 8) :=
  errataPSwitchGraph.deleteEdges
    {s(errataPSwitch.a, errataPSwitch.b), s(errataPSwitch.c, errataPSwitch.d)}

lemma errataPSwitchResidual_def :
    errataPSwitchResidual =
      errataPSwitchGraph.deleteEdges
        {s(errataPSwitch.a, errataPSwitch.b), s(errataPSwitch.c, errataPSwitch.d)} := by rfl

private lemma errataPSwitchDeletedGraph_adj_01 : errataPSwitchResidual.Adj 0 1 := by
  rw [errataPSwitchResidual_def, deleteEdges_adj]
  exact ⟨by decide, by decide⟩

private lemma errataPSwitchDeletedGraph_adj_12 : errataPSwitchResidual.Adj 1 2 := by
  rw [errataPSwitchResidual_def, deleteEdges_adj]
  exact ⟨by decide, by decide⟩

private lemma errataPSwitchDeletedGraph_adj_20 : errataPSwitchResidual.Adj 2 0 := by
  rw [errataPSwitchResidual_def, deleteEdges_adj]
  exact ⟨by decide, by decide⟩

private lemma errataPSwitchDeletedGraph_adj_45 : errataPSwitchResidual.Adj 4 5 := by
  rw [errataPSwitchResidual_def, deleteEdges_adj]
  exact ⟨by decide, by decide⟩

private lemma errataPSwitchDeletedGraph_adj_56 : errataPSwitchResidual.Adj 5 6 := by
  rw [errataPSwitchResidual_def, deleteEdges_adj]
  exact ⟨by decide, by decide⟩

private lemma errataPSwitchDeletedGraph_adj_64 : errataPSwitchResidual.Adj 6 4 := by
  rw [errataPSwitchResidual_def, deleteEdges_adj]
  exact ⟨by decide, by decide⟩

private lemma subtype_mk_ne {α : Type*} {p : α → Prop} {x y : α} {hx : p x} {hy : p y}
    (h : x ≠ y) : (⟨x, hx⟩ : Subtype p) ≠ ⟨y, hy⟩ :=
  fun heq ↦ h (congrArg Subtype.val heq)

private lemma errataPSwitch_deleted_comp_b_not_isAcyclic :
    ¬ (errataPSwitchResidual.induce
      (errataPSwitchResidual.connectedComponentMk errataPSwitch.b).supp).IsAcyclic := by
  have hm2 : (2 : Fin 8) ∈
      (errataPSwitchResidual.connectedComponentMk errataPSwitch.b).supp :=
    ConnectedComponent.connectedComponentMk_mem
  have hm1 : (1 : Fin 8) ∈
      (errataPSwitchResidual.connectedComponentMk errataPSwitch.b).supp :=
    ConnectedComponent.sound errataPSwitchDeletedGraph_adj_12.reachable
  have hm0 : (0 : Fin 8) ∈
      (errataPSwitchResidual.connectedComponentMk errataPSwitch.b).supp :=
    ConnectedComponent.sound errataPSwitchDeletedGraph_adj_20.symm.reachable
  exact not_isAcyclic_of_triangle_verts
    (u := (⟨0, hm0⟩ : (errataPSwitchResidual.connectedComponentMk errataPSwitch.b).supp))
    (v := ⟨1, hm1⟩) (w := ⟨2, hm2⟩)
    (subtype_mk_ne (by decide))
    (subtype_mk_ne (by decide))
    (subtype_mk_ne (by decide))
    errataPSwitchDeletedGraph_adj_01
    errataPSwitchDeletedGraph_adj_12
    errataPSwitchDeletedGraph_adj_20

private lemma errataPSwitch_deleted_comp_c_not_isAcyclic :
    ¬ (errataPSwitchResidual.induce
      (errataPSwitchResidual.connectedComponentMk errataPSwitch.c).supp).IsAcyclic := by
  have hm6 : (6 : Fin 8) ∈
      (errataPSwitchResidual.connectedComponentMk errataPSwitch.c).supp :=
    ConnectedComponent.connectedComponentMk_mem
  have hm5 : (5 : Fin 8) ∈
      (errataPSwitchResidual.connectedComponentMk errataPSwitch.c).supp :=
    ConnectedComponent.sound errataPSwitchDeletedGraph_adj_56.reachable
  have hm4 : (4 : Fin 8) ∈
      (errataPSwitchResidual.connectedComponentMk errataPSwitch.c).supp :=
    ConnectedComponent.sound errataPSwitchDeletedGraph_adj_64.symm.reachable
  exact not_isAcyclic_of_triangle_verts
    (u := (⟨4, hm4⟩ : (errataPSwitchResidual.connectedComponentMk errataPSwitch.c).supp))
    (v := ⟨5, hm5⟩) (w := ⟨6, hm6⟩)
    (subtype_mk_ne (by decide))
    (subtype_mk_ne (by decide))
    (subtype_mk_ne (by decide))
    errataPSwitchDeletedGraph_adj_45
    errataPSwitchDeletedGraph_adj_56
    errataPSwitchDeletedGraph_adj_64

private lemma errataPSwitchGraph_comp0_ne_comp4 :
    errataPSwitchGraph.connectedComponentMk 0 ≠ errataPSwitchGraph.connectedComponentMk 4 := by
  intro heq
  have hmem : (4 : Fin 8) ∈ (errataPSwitchGraph.connectedComponentMk 0).supp := by
    rw [ConnectedComponent.mem_supp_iff, heq]
  exact absurd ((errataPSwitchGraph_mem_comp0_iff 4).mp hmem) (by decide)

/-- Counterexample to `\label{pswitchcaract}` (2) (Section 5, L680–683 of `arXiv:2603.07439v3`):
on `Fin 8`, `errataPSwitchGraph` has two distinct unicyclic components $U$ (`{0, 1, 2, 3}`) and
$U'$ (`{4, 5, 6, 7}`), `errataPSwitch = ⟨3, 2, 6, 7⟩` removes the forest edges `s(3, 2)` and
`s(6, 7)` and satisfies `IsPSwitch errataPSwitch errataPSwitchGraph`, yet in
`errataPSwitchResidual` the components containing `b = 2` and `c = 6` are triangles ($K_3$), hence
neither acyclic nor trees. -/
theorem errata_pswitchcaract_part2 :
    errataPSwitchGraph.IsPseudoforest ∧
      errataPSwitchGraph.connectedComponentMk 0 ≠ errataPSwitchGraph.connectedComponentMk 4 ∧
      CompIsUnicyclic errataPSwitchGraph (errataPSwitchGraph.connectedComponentMk 0) ∧
      CompIsUnicyclic errataPSwitchGraph (errataPSwitchGraph.connectedComponentMk 4) ∧
      s(errataPSwitch.a, errataPSwitch.b) ∈ (forestSubgraph errataPSwitchGraph).edgeSet ∧
      s(errataPSwitch.c, errataPSwitch.d) ∈ (forestSubgraph errataPSwitchGraph).edgeSet ∧
      errataPSwitch.a ∈ (errataPSwitchGraph.connectedComponentMk 0).supp ∧
      errataPSwitch.b ∈ (errataPSwitchGraph.connectedComponentMk 0).supp ∧
      errataPSwitch.c ∈ (errataPSwitchGraph.connectedComponentMk 4).supp ∧
      errataPSwitch.d ∈ (errataPSwitchGraph.connectedComponentMk 4).supp ∧
      IsPSwitch errataPSwitch errataPSwitchGraph ∧
      ¬ (errataPSwitchResidual.induce
        (errataPSwitchResidual.connectedComponentMk errataPSwitch.b).supp).IsAcyclic ∧
      ¬ (errataPSwitchResidual.induce
        (errataPSwitchResidual.connectedComponentMk errataPSwitch.c).supp).IsAcyclic := by
  have ha0 : errataPSwitch.a ∈ (errataPSwitchGraph.connectedComponentMk 0).supp :=
    (errataPSwitchGraph_mem_comp0_iff 3).mpr (by decide)
  have hb0 : errataPSwitch.b ∈ (errataPSwitchGraph.connectedComponentMk 0).supp :=
    (errataPSwitchGraph_mem_comp0_iff 2).mpr (by decide)
  have hc4 : errataPSwitch.c ∈ (errataPSwitchGraph.connectedComponentMk 4).supp :=
    (errataPSwitchGraph_mem_comp4_iff 6).mpr (by decide)
  have hd4 : errataPSwitch.d ∈ (errataPSwitchGraph.connectedComponentMk 4).supp :=
    (errataPSwitchGraph_mem_comp4_iff 7).mpr (by decide)
  exact ⟨errataPSwitchGraph_isPseudoforest,
    errataPSwitchGraph_comp0_ne_comp4,
    errataPSwitchGraph_comp0_isUnicyclic,
    errataPSwitchGraph_comp4_isUnicyclic,
    errataPSwitch_forest_edges.1,
    errataPSwitch_forest_edges.2,
    ha0, hb0, hc4, hd4,
    errataPSwitch_isPSwitch,
    errataPSwitch_deleted_comp_b_not_isAcyclic,
    errataPSwitch_deleted_comp_c_not_isAcyclic⟩

/-! ### 3. `\label{pseudo>>>forest}` Without `IsIsolateFree` -/

/-- The pseudoforest $K_3 \sqcup K_1$ on `Fin 4`: a triangle on `{0, 1, 2}` together with the
isolated vertex `3`. -/
def errataK3PlusIsolate : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2)}

private instance instDecidableRelErrataK3PlusIsolate : DecidableRel errataK3PlusIsolate.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2)) ∧ u ≠ v)
    (by simp [errataK3PlusIsolate])

/-- The degree sequence `![2, 2, 2, 0]` of `errataK3PlusIsolate`. -/
def errataK3PlusIsolateDegSeq : Fin 4 → ℕ := ![2, 2, 2, 0]

/-- Counterexample to `\label{pseudo>>>forest}` (Section 6, L763–767 of `arXiv:2603.07439v3`) when
isolated vertices are permitted (`¬ G.IsIsolateFree`): on `Fin 4`, `G = errataK3PlusIsolate` is a
pseudoforest realizing `d = ![2, 2, 2, 0]` with `cycleCount G = 1 < 2 = componentCount G`, yet no
acyclic graph on `Fin 4` realizes `d` (so no 2-switch sequence transforms `G` into a forest). -/
theorem errata_pseudo_to_forest_isolated :
    errataK3PlusIsolate.IsPseudoforest ∧
      HasDegreeSeq errataK3PlusIsolateDegSeq errataK3PlusIsolate ∧
      ¬ errataK3PlusIsolate.IsIsolateFree ∧
      cycleCount errataK3PlusIsolate = 1 ∧
      componentCount errataK3PlusIsolate = 2 ∧
      cycleCount errataK3PlusIsolate < componentCount errataK3PlusIsolate ∧
      ¬ ∃ F : SimpleGraph (Fin 4), F.IsAcyclic ∧ HasDegreeSeq errataK3PlusIsolateDegSeq F := by
  have hdeg : HasDegreeSeq errataK3PlusIsolateDegSeq errataK3PlusIsolate := by
    rw [hasDegreeSeq_iff_degree]
    intro v
    fin_cases v <;> decide
  have hniso : ¬ errataK3PlusIsolate.IsIsolateFree := by
    rw [isIsolateFree_iff]
    push Not
    refine ⟨3, fun w ↦ ?_⟩
    fin_cases w <;> decide
  have hpf : errataK3PlusIsolate.IsPseudoforest := by
    rw [isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le]
    intro S
    classical
    rw [← (errataK3PlusIsolate.induce (S : Set (Fin 4))).coe_edgeFinset, Set.ncard_coe_finset]
    revert S
    decide
  have hcomp : componentCount errataK3PlusIsolate = 2 := by
    rw [componentCount_def]
    have h01 : errataK3PlusIsolate.Adj 0 1 := by decide
    have h12 : errataK3PlusIsolate.Adj 1 2 := by decide
    have hc1 : errataK3PlusIsolate.connectedComponentMk 1 =
        errataK3PlusIsolate.connectedComponentMk 0 :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj h01).symm
    have hc2 : errataK3PlusIsolate.connectedComponentMk 2 =
        errataK3PlusIsolate.connectedComponentMk 0 :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj h12).symm.trans hc1
    have hne03 : errataK3PlusIsolate.connectedComponentMk 0 ≠
        errataK3PlusIsolate.connectedComponentMk 3 := by
      intro heq
      obtain ⟨p⟩ := ConnectedComponent.exact heq
      cases p with
      | @cons _ w _ hadj q =>
        have hreach3 : ∀ {x y : Fin 4}, errataK3PlusIsolate.Walk x y → y = 3 → x = 3 := by
          intro x y r
          induction r with
          | nil => exact id
          | @cons a b _ hab rest ih =>
            intro hy
            have hb3 : b = 3 := ih hy
            subst hb3
            fin_cases a <;> exact absurd hab (by decide)
        have hw3 : w = 3 := hreach3 q rfl
        subst hw3
        exact absurd hadj (by decide)
    let f : Fin 2 → errataK3PlusIsolate.ConnectedComponent :=
      ![errataK3PlusIsolate.connectedComponentMk 0, errataK3PlusIsolate.connectedComponentMk 3]
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne03
        · exact absurd hij hne03.symm
        · rfl
      · obtain ⟨v, rfl⟩ := C.exists_rep
        fin_cases v
        · exact ⟨0, rfl⟩
        · exact ⟨0, hc1.symm⟩
        · exact ⟨0, hc2.symm⟩
        · exact ⟨1, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
  have hcyc : cycleCount errataK3PlusIsolate = 1 := by
    rw [cycleCount_def, Finset.card_eq_one]
    have h01 : errataK3PlusIsolate.Adj 0 1 := by decide
    have h12 : errataK3PlusIsolate.Adj 1 2 := by decide
    have h20 : errataK3PlusIsolate.Adj 2 0 := by decide
    let w : errataK3PlusIsolate.Walk 0 0 := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
    have hw : w.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]
      refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simp⟩
    refine ⟨SimpleCycle.ofWalk w hw, ?_⟩
    ext γ
    simp only [mem_allSimpleCycles, Finset.mem_singleton, true_iff]
    apply SimpleCycle.ext
    have hsub : γ.edges ⊆ {s(0, 1), s(1, 2), s(0, 2)} := by
      intro e he
      have hedge := γ.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : errataK3PlusIsolate.Adj a b := hedge
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hadj (by decide) | simp [Sym2.eq_swap]
    have h3 : 3 ≤ γ.edges.card := γ.three_le_length
    have hcard_top : ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
    have heq1 : γ.edges = {s(0, 1), s(1, 2), s(0, 2)} :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have heq2 : (SimpleCycle.ofWalk w hw).edges = {s(0, 1), s(1, 2), s(0, 2)} := by
      ext e
      simp only [SimpleCycle.mem_edges_ofWalk_iff, w, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      have hs : (s(2, 0) : Sym2 (Fin 4)) = s(0, 2) := Sym2.eq_swap
      rw [hs]
    exact heq1.trans heq2.symm
  refine ⟨hpf, hdeg, hniso, hcyc, hcomp, by omega, ?_⟩
  rintro ⟨F, hFacyc, hFdeg⟩
  classical
  have hFdeg' := (hasDegreeSeq_iff_degree errataK3PlusIsolateDegSeq F).mp hFdeg
  have hsum : ∑ v : Fin 4, F.degree v = 6 := by
    calc ∑ v : Fin 4, F.degree v
        = ∑ v : Fin 4, errataK3PlusIsolateDegSeq v := Finset.sum_congr rfl fun v _ ↦ hFdeg' v
      _ = 6 := by decide
  have hcardsum := F.sum_degrees_eq_twice_card_edges
  have hedge3 : F.edgeFinset.card = 3 := by omega
  let S : Set (Fin 4) := {0, 1, 2}
  have h3not : ∀ v : Fin 4, ¬ F.Adj v 3 := by
    intro v hv3
    have hpos : 0 < F.degree 3 := by
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (F.mem_neighborFinset 3 v).mpr hv3.symm⟩
    have h0 : F.degree 3 = 0 := hFdeg' 3
    omega
  have hind_edges : (F.induce S).edgeSet.ncard = 3 := by
    rw [← (F.induce S).coe_edgeFinset, Set.ncard_coe_finset]
    refine Eq.trans ?_ hedge3
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : F.Adj a.1 b.1 := (F.induce_adj).mp (mem_edgeFinset.mp he)
        exact F.mem_edgeFinset.mpr hadj
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : F.Adj a b := F.mem_edgeFinset.mp he
        have ha3 : a ≠ 3 := fun h ↦ by subst h; exact h3not b hab.symm
        have hb3 : b ≠ 3 := fun h ↦ by subst h; exact h3not a hab
        have haS : a ∈ S := by fin_cases a <;> simp_all [S]
        have hbS : b ∈ S := by fin_cases b <;> simp_all [S]
        exact ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), (F.induce S).mem_edgeFinset.mpr hab, rfl⟩
  have hneS : Nonempty S := ⟨⟨0, by simp [S]⟩⟩
  have hbd := (hFacyc.induce S).ncard_edgeSet_add_one_le_card
  have hcardS : Nat.card S = 3 := by
    have heqS : S = ((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))) := by simp [S]
    rw [heqS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  omega

/-! ### 4. `\label{edgecover_stable}` and Gallai's Identity With Isolated Vertices -/

/-- Graph on `Fin 4` consisting of the single edge `(0, 1)` and two isolated vertices `2, 3`. -/
def errataSingleEdgeFin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.edge 0 1

/-- Counterexample to `\label{edgecover_stable}` and the unguarded Gallai edge-cover identity
$\epsilon(G) = |G| - \mu(G)$ (Section 8.1, L1288–1299 of `arXiv:2603.07439v3`) when isolated
vertices are present: `G = errataSingleEdgeFin4` on `Fin 4` has `G.edgeCoverFinsets = ∅`,
`edgeCoverNumber G = 0`, and `G.maxMatchingSize = 1`, so
`edgeCoverNumber G + G.maxMatchingSize ≠ Fintype.card (Fin 4)`. -/
theorem errata_edgecover_isolated :
    ¬ errataSingleEdgeFin4.IsIsolateFree ∧
      errataSingleEdgeFin4.edgeCoverFinsets = ∅ ∧
      edgeCoverNumber errataSingleEdgeFin4 = 0 ∧
      errataSingleEdgeFin4.maxMatchingSize = 1 ∧
      edgeCoverNumber errataSingleEdgeFin4 + errataSingleEdgeFin4.maxMatchingSize ≠
        Fintype.card (Fin 4) := by
  have hniso : ¬ errataSingleEdgeFin4.IsIsolateFree := by
    rw [isIsolateFree_iff]
    push Not
    refine ⟨2, fun w ↦ ?_⟩
    fin_cases w <;> simp [errataSingleEdgeFin4, edge_adj]
  have hemp : errataSingleEdgeFin4.edgeCoverFinsets = ∅ := by
    ext F
    dsimp only [SimpleGraph.edgeCoverFinsets]
    simp only [PaperLib.SimpleGraph.mem_edgeCoverFinsets, PaperLib.SimpleGraph.isEdgeCover_iff,
      Finset.notMem_empty, iff_false, not_and]
    intro hsub hcov
    obtain ⟨e, heF, h2e⟩ := hcov 2
    have hedge := hsub heF
    induction e using Sym2.ind with
    | _ a b =>
      simp only [errataSingleEdgeFin4, mem_edgeSet, edge_adj] at hedge
      simp only [Sym2.mem_iff] at h2e
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hec0 : edgeCoverNumber errataSingleEdgeFin4 = 0 := by
    rw [edgeCoverNumber_def]
    have hset : {k : ℕ | ∃ F ∈ errataSingleEdgeFin4.edgeCoverFinsets, F.card = k} = ∅ := by
      ext k
      simp [hemp]
    rw [hset, Nat.sInf_empty]
  have hmatch1 : errataSingleEdgeFin4.maxMatchingSize = 1 := by
    rw [SimpleGraph.maxMatchingSize_def]
    apply le_antisymm
    · refine Finset.sup_le fun M hM ↦ ?_
      have hM' := (errataSingleEdgeFin4.mem_matchingFinsets M).mp hM
      have hsub : M ⊆ {s(0, 1)} := by
        intro e he
        have hedge := hM'.1 he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [errataSingleEdgeFin4, mem_edgeSet, edge_adj] at hedge
          rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hmem : ({s(0, 1)} : Finset (Sym2 (Fin 4))) ∈ errataSingleEdgeFin4.matchingFinsets := by
        rw [mem_matchingFinsets, Finset.coe_singleton, isMatchingSet_singleton_iff]
        simp [errataSingleEdgeFin4]
      simpa using Finset.le_sup (f := Finset.card) hmem
  refine ⟨hniso, hemp, hec0, hmatch1, ?_⟩
  rw [hec0, hmatch1, Fintype.card_fin]
  decide

/-! ### 5. `\label{pswitchcaract}` (3) in the Same Component of `For(U)` (`Fin 7`) -/

/-- Unicyclic graph `U` on `Fin 7`: triangle `{0, 1, 2}` with two paths `2-3-4` and `2-5-6`
sharing the cycle vertex `2`. -/
def errataSameForGraph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(2, 5), s(5, 6)}

/-- The 2-switch $\tau = \binom{3\ 4}{5\ 6}$ on `errataSameForGraph`. -/
def errataSameForSwitch : TwoSwitch (Fin 7) := ⟨3, 4, 5, 6⟩

private instance instDecidableRelErrataSameForGraph : DecidableRel errataSameForGraph.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(2, 5) ∨ s(u, v) = s(5, 6)) ∧ u ≠ v)
    (by simp [errataSameForGraph, or_assoc])

private def errataSameForResult : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(2, 5), s(3, 5), s(4, 6)}

private instance instDecidableRelErrataSameForResult : DecidableRel errataSameForResult.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(2, 5) ∨ s(u, v) = s(3, 5) ∨ s(u, v) = s(4, 6)) ∧ u ≠ v)
    (by simp [errataSameForResult, or_assoc])

private lemma errataSameForGraph_isPseudoforest : errataSameForGraph.IsPseudoforest := by
  rw [isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le]
  intro S
  classical
  let H := errataSameForGraph.induce (S : Set (Fin 7))
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  let next : Fin 7 → Fin 7 := ![1, 2, 0, 2, 3, 2, 5]
  have hnext : ∀ u v : Fin 7, errataSameForGraph.Adj u v → v = next u ∨ u = next v := by decide
  let tail : H.edgeFinset → S := fun e ↦
    if e.1.out.2.1 = next e.1.out.1.1 then e.1.out.1 else e.1.out.2
  have hinj : Function.Injective tail := by
    intro e₁ e₂ heq
    have hadj : ∀ e : H.edgeFinset, errataSameForGraph.Adj e.1.out.1.1 e.1.out.2.1 := fun e ↦ by
      have h' : H.Adj e.1.out.1 e.1.out.2 := by
        rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
        exact mem_edgeFinset.mp e.2
      exact h'
    let head : H.edgeFinset → S := fun e ↦
      if e.1.out.2.1 = next e.1.out.1.1 then e.1.out.2 else e.1.out.1
    have hhead_eq : ∀ e : H.edgeFinset, (head e).1 = next (tail e).1 := fun e ↦ by
      dsimp only [tail, head]
      split_ifs with h
      · exact h
      · exact (hnext _ _ (hadj e)).resolve_left h
    have hsym_eq : ∀ e : H.edgeFinset, s(tail e, head e) = e.1 := fun e ↦ by
      dsimp only [tail, head]
      split_ifs
      · exact Sym2.mk_fst_out_snd_out e.1
      · rw [Sym2.eq_swap]
        exact Sym2.mk_fst_out_snd_out e.1
    have hh : head e₁ = head e₂ := Subtype.ext <| by
      rw [hhead_eq e₁, hhead_eq e₂, congrArg Subtype.val heq]
    exact Subtype.ext ((hsym_eq e₁).symm.trans (by rw [heq, hh]; exact hsym_eq e₂))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tail hinj

private lemma errataSameForGraph_isUnicyclic : errataSameForGraph.IsUnicyclic := by
  rw [isUnicyclic_iff]
  refine ⟨⟨fun u v ↦ ?_⟩, by decide⟩
  have hto0 : ∀ x : Fin 7, errataSameForGraph.Reachable x 0 := fun x ↦ by
    fin_cases x
    · exact .rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : errataSameForGraph.Adj 3 2)).trans
        (Adj.reachable (by decide : errataSameForGraph.Adj 2 0))
    · exact (Adj.reachable (by decide : errataSameForGraph.Adj 4 3)).trans
        ((Adj.reachable (by decide : errataSameForGraph.Adj 3 2)).trans
          (Adj.reachable (by decide : errataSameForGraph.Adj 2 0)))
    · exact (Adj.reachable (by decide : errataSameForGraph.Adj 5 2)).trans
        (Adj.reachable (by decide : errataSameForGraph.Adj 2 0))
    · exact (Adj.reachable (by decide : errataSameForGraph.Adj 6 5)).trans
        ((Adj.reachable (by decide : errataSameForGraph.Adj 5 2)).trans
          (Adj.reachable (by decide : errataSameForGraph.Adj 2 0)))
  exact (hto0 u).trans (hto0 v).symm

private lemma errataSameForGraph_isBridge_23 : errataSameForGraph.IsBridge s(2, 3) := by
  rw [isBridge_iff]
  intro ⟨p⟩
  have hstay : ∀ {x y : Fin 7}, (errataSameForGraph.deleteEdges {s(2, 3)}).Walk x y →
      (x ∈ ({3, 4} : Finset (Fin 7)) ↔ y ∈ ({3, 4} : Finset (Fin 7))) := fun q ↦ by
    induction q with
    | nil => exact Iff.rfl
    | @cons a b _ hab _ ih =>
      have hstep : ∀ u v : Fin 7, (errataSameForGraph.deleteEdges {s(2, 3)}).Adj u v →
          (u ∈ ({3, 4} : Finset (Fin 7)) ↔ v ∈ ({3, 4} : Finset (Fin 7))) := by
        intro u v huv
        rw [deleteEdges_adj] at huv
        revert u v
        decide
      exact (hstep a b hab).trans ih
  exact absurd ((hstay p).mpr (by decide)) (by decide)

private lemma errataSameForGraph_isBridge_34 : errataSameForGraph.IsBridge s(3, 4) := by
  rw [isBridge_iff]
  intro ⟨p⟩
  have hstay : ∀ {x y : Fin 7}, (errataSameForGraph.deleteEdges {s(3, 4)}).Walk x y →
      y = 4 → x = 4 := fun q ↦ by
    induction q with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro hy
      have hb4 : b = 4 := ih hy
      subst hb4
      have hno : ∀ u : Fin 7, ¬ (errataSameForGraph.deleteEdges {s(3, 4)}).Adj u 4 := by
        intro u hu
        rw [deleteEdges_adj] at hu
        revert u
        decide
      exact absurd hab (hno a)
  exact absurd (hstay p rfl) (by decide)

private lemma errataSameForGraph_isBridge_25 : errataSameForGraph.IsBridge s(2, 5) := by
  rw [isBridge_iff]
  intro ⟨p⟩
  have hstay : ∀ {x y : Fin 7}, (errataSameForGraph.deleteEdges {s(2, 5)}).Walk x y →
      (x ∈ ({5, 6} : Finset (Fin 7)) ↔ y ∈ ({5, 6} : Finset (Fin 7))) := fun q ↦ by
    induction q with
    | nil => exact Iff.rfl
    | @cons a b _ hab _ ih =>
      have hstep : ∀ u v : Fin 7, (errataSameForGraph.deleteEdges {s(2, 5)}).Adj u v →
          (u ∈ ({5, 6} : Finset (Fin 7)) ↔ v ∈ ({5, 6} : Finset (Fin 7))) := by
        intro u v huv
        rw [deleteEdges_adj] at huv
        revert u v
        decide
      exact (hstep a b hab).trans ih
  exact absurd ((hstay p).mpr (by decide)) (by decide)

private lemma errataSameForGraph_isBridge_56 : errataSameForGraph.IsBridge s(5, 6) := by
  rw [isBridge_iff]
  intro ⟨p⟩
  have hstay : ∀ {x y : Fin 7}, (errataSameForGraph.deleteEdges {s(5, 6)}).Walk x y →
      y = 6 → x = 6 := fun q ↦ by
    induction q with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro hy
      have hb6 : b = 6 := ih hy
      subst hb6
      have hno : ∀ u : Fin 7, ¬ (errataSameForGraph.deleteEdges {s(5, 6)}).Adj u 6 := by
        intro u hu
        rw [deleteEdges_adj] at hu
        revert u
        decide
      exact absurd hab (hno a)
  exact absurd (hstay p rfl) (by decide)

private lemma errataSameForGraph_3_not_mem_cycleVerts :
    (3 : Fin 7) ∉ cycleVerts errataSameForGraph := by
  classical
  intro h3
  obtain ⟨u, c, hc, hv⟩ := (mem_cycleVerts errataSameForGraph 3).mp h3
  have hc' : (c.rotate 3 hv).IsCycle := hc.rotate hv
  cases hrot : c.rotate 3 hv with
  | nil => exact absurd (hrot ▸ hc'.three_le_length) (by decide)
  | @cons _ w _ hadj rest =>
    have hc_cons : (Walk.cons hadj rest).IsCycle := hrot ▸ hc'
    have hnot : ¬ errataSameForGraph.IsBridge s(3, w) := fun hbr ↦
      hbr.notMem_edges_of_isCycle hc_cons (by simp)
    have hw : w = 2 ∨ w = 4 := by
      fin_cases w <;> first | exact absurd hadj (by decide) | simp
    rcases hw with rfl | rfl
    · exact hnot (by simpa [Sym2.eq_swap] using errataSameForGraph_isBridge_23)
    · exact hnot errataSameForGraph_isBridge_34

private lemma errataSameForGraph_5_not_mem_cycleVerts :
    (5 : Fin 7) ∉ cycleVerts errataSameForGraph := by
  classical
  intro h5
  obtain ⟨u, c, hc, hv⟩ := (mem_cycleVerts errataSameForGraph 5).mp h5
  have hc' : (c.rotate 5 hv).IsCycle := hc.rotate hv
  cases hrot : c.rotate 5 hv with
  | nil => exact absurd (hrot ▸ hc'.three_le_length) (by decide)
  | @cons _ w _ hadj rest =>
    have hc_cons : (Walk.cons hadj rest).IsCycle := hrot ▸ hc'
    have hnot : ¬ errataSameForGraph.IsBridge s(5, w) := fun hbr ↦
      hbr.notMem_edges_of_isCycle hc_cons (by simp)
    have hw : w = 2 ∨ w = 6 := by
      fin_cases w <;> first | exact absurd hadj (by decide) | simp
    rcases hw with rfl | rfl
    · exact hnot (by simpa [Sym2.eq_swap] using errataSameForGraph_isBridge_25)
    · exact hnot errataSameForGraph_isBridge_56

/-- Counterexample to `\label{pswitchcaract}` (3) (Section 5, L684 of `arXiv:2603.07439v3`) on
`Fin 7`: `errataSameForGraph` is a connected unicyclic pseudoforest, and
`errataSameForSwitch = ⟨3, 4, 5, 6⟩` is a valid 2-switch removing two edges in the same component
of `forestSubgraph errataSameForGraph` (`3 - 2 - 5`), yet `errataSameForSwitch.apply
errataSameForGraph` contains both triangles `{0, 1, 2}` and `{2, 3, 5}` (6 edges on `{0, 1, 2, 3,
5}`), so `¬ IsPSwitch errataSameForSwitch errataSameForGraph`. -/
theorem errata_pswitchcaract_part3_same_for_component :
    errataSameForGraph.IsPseudoforest ∧
      (by classical exact errataSameForGraph.IsUnicyclic) ∧
      errataSameForSwitch.IsValid errataSameForGraph ∧
      s(errataSameForSwitch.a, errataSameForSwitch.b) ∈
        (forestSubgraph errataSameForGraph).edgeSet ∧
      s(errataSameForSwitch.c, errataSameForSwitch.d) ∈
        (forestSubgraph errataSameForGraph).edgeSet ∧
      (forestSubgraph errataSameForGraph).connectedComponentMk errataSameForSwitch.a =
        (forestSubgraph errataSameForGraph).connectedComponentMk errataSameForSwitch.c ∧
      ¬ IsPSwitch errataSameForSwitch errataSameForGraph := by
  have hval : errataSameForSwitch.IsValid errataSameForGraph := by
    rw [TwoSwitch.isValid_iff]
    decide
  have hfor34 : s(errataSameForSwitch.a, errataSameForSwitch.b) ∈
      (forestSubgraph errataSameForGraph).edgeSet :=
    (forestSubgraph_adj _ _ _).mpr ⟨by decide, fun h ↦ errataSameForGraph_3_not_mem_cycleVerts h.1⟩
  have hfor56 : s(errataSameForSwitch.c, errataSameForSwitch.d) ∈
      (forestSubgraph errataSameForGraph).edgeSet :=
    (forestSubgraph_adj _ _ _).mpr ⟨by decide, fun h ↦ errataSameForGraph_5_not_mem_cycleVerts h.1⟩
  have h32 : (forestSubgraph errataSameForGraph).Adj 3 2 :=
    (forestSubgraph_adj _ _ _).mpr ⟨by decide, fun h ↦ errataSameForGraph_3_not_mem_cycleVerts h.1⟩
  have h25 : (forestSubgraph errataSameForGraph).Adj 2 5 :=
    (forestSubgraph_adj _ _ _).mpr ⟨by decide, fun h ↦ errataSameForGraph_5_not_mem_cycleVerts h.2⟩
  have hsame : (forestSubgraph errataSameForGraph).connectedComponentMk errataSameForSwitch.a =
      (forestSubgraph errataSameForGraph).connectedComponentMk errataSameForSwitch.c :=
    ConnectedComponent.sound (h32.reachable.trans h25.reachable)
  refine ⟨errataSameForGraph_isPseudoforest, ?_, hval, hfor34, hfor56, hsame, ?_⟩
  · have hu := errataSameForGraph_isUnicyclic
    rw [isUnicyclic_iff, ← Set.ncard_coe_finset, coe_edgeFinset] at hu
    rw [@isUnicyclic_iff (Fin 7) _ errataSameForGraph
      (fun a b ↦ Classical.propDecidable (errataSameForGraph.Adj a b)),
      ← Set.ncard_coe_finset, coe_edgeFinset]
    exact hu
  intro hp
  have hpf := ((isPSwitch_iff _ _).mp hp).2.2
  have happly : errataSameForSwitch.apply errataSameForGraph = errataSameForResult := by
    ext u v
    rw [errataSameForSwitch.adj_apply_of_isValid hval]
    revert u v
    decide
  rw [happly, isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le] at hpf
  have h5 := hpf {0, 1, 2, 3, 5}
  classical
  rw [← (errataSameForResult.induce ({0, 1, 2, 3, 5} : Finset (Fin 7))).coe_edgeFinset,
    Set.ncard_coe_finset] at h5
  have h6 : (errataSameForResult.induce (({0, 1, 2, 3, 5} : Finset (Fin 7)) :
      Set (Fin 7))).edgeFinset.card = 6 := by decide
  have hcard5 : ({0, 1, 2, 3, 5} : Finset (Fin 7)).card = 5 := by decide
  omega

end Papers.arxiv_2603_07439
