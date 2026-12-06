module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs
public import Papers.arxiv_2604_25829.EdgeAmalgam
public import Papers.arxiv_2604_25829.Triangulations
public import PaperLib.Computability.Complexity.PlanarThreeColoring.Templates

/-!
# Eight-Vertex $P_5^{\mathrm{ind}}$-Free Planar Triangulations (`Figure \ref{fig:8trnoP5}`)

Formalizes the six $8$-vertex $P_5^{\mathrm{ind}}$-free planar triangulations drawn in
`Figure \ref{fig:8trnoP5}` (`main.tex:844-976`) under standard Lean axioms:
* Parametric straight-line planar drawing verifier `isPlanarDrawing_graphOfDirEdges` and boolean
  $P_5^{\mathrm{ind}}$-freeness certificate `isInducedSubgraphFree_pathFive_of_noPathFiveB`.
* Explicit $8$-vertex graphs `triangulation8A` through `triangulation8F` (`18` edges each), their
  straight-line planar drawings from scaled TikZ coordinates, topological planarity, and
  $P_5^{\mathrm{ind}}$-freeness.
* Graph isomorphism `triangulation8BIsoA : triangulation8B ≃g triangulation8A` (noting that panels
  2 and 1 in Figure 4 are isomorphic) and pairwise non-isomorphism of the five isomorphism classes
  `{triangulation8A, triangulation8C, triangulation8D, triangulation8E, triangulation8F}`.
* Petal presentation `triangulation8APetal : SimpleGraph (Fin 2 ⊕ Fin 6)` of `triangulation8A`,
  induced petal embeddings `joinK2PathEmbedTriangulation8APetal`, and $P_5^{\mathrm{ind}}$-freeness
  of `binaryPetalAmalgam triangulation8APetal (joinK2Path 4)` for `Theorem \ref{P_5}`.

## Main declarations

* `dirEdgesAdjB`, `graphOfDirEdges`, `noPathFiveB`,
  `isInducedSubgraphFree_pathFive_of_noPathFiveB`, `isTopologicallyPlanar_graphOfDirEdges`.
* `triangulation8A`, `triangulation8B`, `triangulation8C`, `triangulation8D`, `triangulation8E`,
  `triangulation8F`, `triangulation8BIsoA`, `fig4Triangulation`,
  `nonempty_iso_fig4Triangulation_iff`.
* `triangulation8APetal`, `triangulation8APetalIso`, `joinK2PathEmbedTriangulation8APetal`,
  `isInducedSubgraphFree_pathFive_binaryAJoinK2PathFour`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 844–976 (`Figure \ref{fig:8trnoP5}`): `triangulation8A`–`triangulation8F`,
  `isTopologicallyPlanar_fig4Triangulation`, `isInducedSubgraphFree_pathFive_fig4Triangulation`,
  `triangulation8BIsoA`, `nonempty_iso_fig4Triangulation_iff`.
* Lines 1204–1208 (extremal $P_5^{\mathrm{ind}}$-free family petals): `triangulation8APetal`,
  `isInducedSubgraphFree_pathFive_binaryAJoinK2PathFour`.

## Formalization notes

None (note that the 2nd panel `triangulation8B` in `Figure \ref{fig:8trnoP5}` is isomorphic to the
1st panel `triangulation8A` via `triangulation8BIsoA`, giving `5` distinct isomorphism classes on
`8` vertices; neither Lemma 4.2 nor Theorem 1.4 asserts `6` non-isomorphic classes).
-/

public section

open Complex SimpleGraph
open Computability (intPointToComplex intPointToComplex_injective vertexAvoidsOpenEdge
  not_mem_segment_Ioo_of_vertexAvoidsOpenEdge edgesDisjointOpenInteriors
  disjoint_segment_Ioo_of_edgesDisjointOpenInteriors segment_image_Ioo_symm)

namespace Papers.arxiv_2604_25829

/-! ### 1. Parametric Finite Straight-Line Planarity and $P_5^{\mathrm{ind}}$-Freeness Helpers -/

section ParametricHelpers

/-- Symmetric boolean adjacency predicate induced by a list of directed pairs on `Fin n`. -/
@[expose] def dirEdgesAdjB {n : ℕ} (dirEdges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  dirEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- `SimpleGraph (Fin n)` built from a loop-free list of directed edges. -/
@[expose] def graphOfDirEdges {n : ℕ} (dirEdges : List (Fin n × Fin n))
    (hirrefl : ((List.finRange n).all fun v ↦ !dirEdgesAdjB dirEdges v v) = true) :
    SimpleGraph (Fin n) where
  Adj u v := dirEdgesAdjB dirEdges u v = true
  symm := ⟨fun _ _ h ↦ by simpa only [dirEdgesAdjB, Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    have hu := (List.all_eq_true.mp hirrefl) u (List.mem_finRange u)
    rw [Bool.not_eq_true'] at hu
    rw [hu] at h
    cases h⟩

instance instDecidableRelGraphOfDirEdgesAdj {n : ℕ} (dirEdges : List (Fin n × Fin n))
    (hirrefl : ((List.finRange n).all fun v ↦ !dirEdgesAdjB dirEdges v v) = true) :
    DecidableRel (graphOfDirEdges dirEdges hirrefl).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges u v = true))

private lemma graphOfDirEdges_adj_iff {n : ℕ} {dirEdges : List (Fin n × Fin n)}
    {hirrefl : ((List.finRange n).all fun v ↦ !dirEdgesAdjB dirEdges v v) = true}
    (u v : Fin n) :
    (graphOfDirEdges dirEdges hirrefl).Adj u v ↔
      (u, v) ∈ dirEdges ∨ (v, u) ∈ dirEdges := by
  change dirEdgesAdjB dirEdges u v = true ↔ _
  simp only [dirEdgesAdjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨a, b⟩, hab, h⟩ ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ Or.inl hab)
      (fun ⟨rfl, rfl⟩ ↦ Or.inr hab),
    fun h ↦ h.elim (fun hu ↦ ⟨(u, v), hu, Or.inl ⟨rfl, rfl⟩⟩)
      (fun hv ↦ ⟨(v, u), hv, Or.inr ⟨rfl, rfl⟩⟩)⟩

/-- Lexicographic strict order on `Fin n × Fin n` for unordered pair checking. -/
def finPairLt {n : ℕ} (p₁ p₂ : Fin n × Fin n) : Bool :=
  decide (p₁.1.1 < p₂.1.1) || (p₁.1 == p₂.1 && decide (p₁.2.1 < p₂.2.1))

/-- Combined boolean certificate that `pos : Fin n → ℤ × ℤ` defines a valid straight-line planar
drawing of `dirEdges`. -/
def validStraightLineDrawingB {n : ℕ} (dirEdges : List (Fin n × Fin n))
    (pos : Fin n → ℤ × ℤ) : Bool :=
  (dirEdges.all fun p ↦ decide (p.1.1 < p.2.1)) &&
  ((List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    !(pos u == pos v && u != v)) &&
  (dirEdges.all fun p ↦ (List.finRange n).all fun w ↦
    vertexAvoidsOpenEdge (pos p.1) (pos p.2) (pos w)) &&
  (dirEdges.all fun p₁ ↦ dirEdges.all fun p₂ ↦
    !finPairLt p₁ p₂ || edgesDisjointOpenInteriors (pos p₁.1) (pos p₁.2) (pos p₂.1) (pos p₂.2))

/-- Straight-line `IsPlanarDrawing` on `ℂ` from `validStraightLineDrawingB`. -/
theorem isPlanarDrawing_graphOfDirEdges {n : ℕ} (dirEdges : List (Fin n × Fin n))
    (hirrefl : ((List.finRange n).all fun v ↦ !dirEdgesAdjB dirEdges v v) = true)
    (pos : Fin n → ℤ × ℤ) (hcert : validStraightLineDrawingB dirEdges pos = true) :
    (graphOfDirEdges dirEdges hirrefl).IsPlanarDrawing
      (fun u ↦ intPointToComplex (pos u))
      (fun u v _ ↦ _root_.Path.segment (intPointToComplex (pos u))
        (intPointToComplex (pos v))) := by
  simp only [validStraightLineDrawingB, Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨hlt_all, hinj_all⟩, hav_all⟩, hdisj_all⟩
  have hpos_inj : Function.Injective pos := by
    intro u v huv; by_contra hne
    have h1 := (List.all_eq_true.mp hinj_all) u (List.mem_finRange u)
    have h2 := (List.all_eq_true.mp h1) v (List.mem_finRange v)
    simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false, beq_eq_false_iff_ne,
      bne_eq_false_iff_eq] at h2
    exact h2.elim (· huv) hne
  have hν : Function.Injective (fun u ↦ intPointToComplex (pos u)) :=
    intPointToComplex_injective.comp hpos_inj
  refine isPlanarDrawing_iff.mpr ⟨hν,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne),
    fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
  · intro u v huv w
    have haux : ∀ {a b : Fin n}, (a, b) ∈ dirEdges →
        intPointToComplex (pos w) ∉
          _root_.Path.segment (intPointToComplex (pos a))
            (intPointToComplex (pos b)) '' Set.Ioo (0 : unitInterval) 1 := fun {a b} hab ↦ by
      have hlt : a ≠ b := Fin.ne_of_lt (of_decide_eq_true
        ((List.all_eq_true.mp hlt_all) (a, b) hab))
      have hav := (List.all_eq_true.mp ((List.all_eq_true.mp hav_all) (a, b) hab))
        w (List.mem_finRange w)
      exact not_mem_segment_Ioo_of_vertexAvoidsOpenEdge (hpos_inj.ne hlt) hav
    rcases (graphOfDirEdges_adj_iff u v).mp huv with h | h
    · exact haux h
    · exact fun hw ↦ haux h ((segment_image_Ioo_symm _ _).ge hw)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hdir_disj : ∀ {a₁ b₁ a₂ b₂ : Fin n}, (a₁, b₁) ∈ dirEdges →
        (a₂, b₂) ∈ dirEdges → (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint
          (_root_.Path.segment (intPointToComplex (pos a₁))
            (intPointToComplex (pos b₁)) '' Set.Ioo (0 : unitInterval) 1)
          (_root_.Path.segment (intPointToComplex (pos a₂))
            (intPointToComplex (pos b₂)) '' Set.Ioo (0 : unitInterval) 1) := by
      intro a₁ b₁ a₂ b₂ hp₁ hp₂ hpne
      have hlt_or : finPairLt (a₁, b₁) (a₂, b₂) = true ∨
          finPairLt (a₂, b₂) (a₁, b₁) = true := by
        simp only [finPairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        by_cases h1 : a₁ = a₂
        · have h2 : b₁.1 ≠ b₂.1 := fun heq ↦ hpne (Prod.ext h1 (Fin.ext heq))
          rcases lt_or_gt_of_ne h2 with hl | hg
          · exact Or.inl (Or.inr ⟨h1, hl⟩)
          · exact Or.inr (Or.inr ⟨h1.symm, hg⟩)
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hl | hg
          · exact Or.inl (Or.inl hl)
          · exact Or.inr (Or.inl hg)
      have hstep : ∀ {c₁ d₁ c₂ d₂ : Fin n}, (c₁, d₁) ∈ dirEdges →
          (c₂, d₂) ∈ dirEdges → finPairLt (c₁, d₁) (c₂, d₂) = true →
          Disjoint
            (_root_.Path.segment (intPointToComplex (pos c₁))
              (intPointToComplex (pos d₁)) '' Set.Ioo (0 : unitInterval) 1)
            (_root_.Path.segment (intPointToComplex (pos c₂))
              (intPointToComplex (pos d₂)) '' Set.Ioo (0 : unitInterval) 1) := by
        intro c₁ d₁ c₂ d₂ hq₁ hq₂ hlt
        have hne1 : c₁ ≠ d₁ := Fin.ne_of_lt (of_decide_eq_true
          ((List.all_eq_true.mp hlt_all) (c₁, d₁) hq₁))
        have hd := (List.all_eq_true.mp ((List.all_eq_true.mp hdisj_all) (c₁, d₁) hq₁))
          (c₂, d₂) hq₂
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hd
        exact disjoint_segment_Ioo_of_edgesDisjointOpenInteriors (hpos_inj.ne hne1)
          (hd.resolve_left (by simp [hlt]))
      exact hlt_or.elim (hstep hp₁ hp₂) fun h ↦ (hstep hp₂ hp₁ h).symm
    rcases (graphOfDirEdges_adj_iff u₁ v₁).mp h₁ with hd₁ | hd₁ <;>
      rcases (graphOfDirEdges_adj_iff u₂ v₂).mp h₂ with hd₂ | hd₂
    · exact hdir_disj hd₁ hd₂ fun hp ↦ hne (by cases hp; rfl)
    · exact Disjoint.mono_right (segment_image_Ioo_symm _ _).ge
        (hdir_disj hd₁ hd₂ fun hp ↦ hne (by cases hp; exact Sym2.eq_swap))
    · exact Disjoint.mono_left (segment_image_Ioo_symm _ _).ge
        (hdir_disj hd₁ hd₂ fun hp ↦ hne (by cases hp; exact Sym2.eq_swap))
    · exact Disjoint.mono (segment_image_Ioo_symm _ _).ge (segment_image_Ioo_symm _ _).ge
        (hdir_disj hd₁ hd₂ fun hp ↦ hne (by cases hp; rfl))

/-- Topological planarity of `graphOfDirEdges` from `validStraightLineDrawingB`. -/
theorem isTopologicallyPlanar_graphOfDirEdges {n : ℕ} (dirEdges : List (Fin n × Fin n))
    (hirrefl : ((List.finRange n).all fun v ↦ !dirEdgesAdjB dirEdges v v) = true)
    (pos : Fin n → ℤ × ℤ) (hcert : validStraightLineDrawingB dirEdges pos = true) :
    (graphOfDirEdges dirEdges hirrefl).IsTopologicallyPlanar :=
  (isPlanarDrawing_graphOfDirEdges dirEdges hirrefl pos hcert).isTopologicallyPlanar

/-- Fast neighbor-list boolean test certifying absence of induced $P_5$ on `Fin n`. -/
@[expose] def noPathFiveB {n : ℕ} (adjB : Fin n → Fin n → Bool) : Bool :=
  let nbrs (u : Fin n) : List (Fin n) := (List.finRange n).filter fun v ↦ adjB u v
  (List.finRange n).all fun v₀ ↦
    (nbrs v₀).all fun v₁ ↦
      ((nbrs v₁).filter fun v₂ ↦ v₂ != v₀ && !adjB v₀ v₂).all fun v₂ ↦
        ((nbrs v₂).filter fun v₃ ↦
          v₃ != v₀ && v₃ != v₁ && !adjB v₀ v₃ && !adjB v₁ v₃).all fun v₃ ↦
          ((nbrs v₃).filter fun v₄ ↦
            v₄ != v₀ && v₄ != v₁ && v₄ != v₂ &&
            !adjB v₀ v₄ && !adjB v₁ v₄ && !adjB v₂ v₄).isEmpty

/-- Soundness of `noPathFiveB`: if `noPathFiveB (fun u v ↦ decide (G.Adj u v)) = true` for
`G : SimpleGraph (Fin n)`, then `G.IsInducedSubgraphFree (pathGraph 5)`. -/
theorem isInducedSubgraphFree_pathFive_of_noPathFiveB {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hcert : noPathFiveB (fun u v ↦ decide (G.Adj u v)) = true) :
    G.IsInducedSubgraphFree (pathGraph 5) := by
  rintro ⟨f⟩
  let adjB (u v : Fin n) : Bool := decide (G.Adj u v)
  let nbrs (u : Fin n) : List (Fin n) := (List.finRange n).filter fun v ↦ adjB u v
  have hmem_nbrs : ∀ (i j : Fin 5), (pathGraph 5).Adj i j → f j ∈ nbrs (f i) := fun i j hij ↦ by
    simp only [nbrs, List.mem_filter, List.mem_finRange, true_and, adjB, decide_eq_true_eq]
    exact f.map_rel_iff.mpr hij
  have hn : ∀ (i j : Fin 5), ¬ (pathGraph 5).Adj i j → adjB (f i) (f j) = false := fun i j hij ↦
    decide_eq_false (mt f.map_rel_iff.mp hij)
  have hne : ∀ (i j : Fin 5), i ≠ j → (f j != f i) = true := fun i j hij ↦
    bne_iff_ne.mpr (f.injective.ne hij.symm)
  have h0 := (List.all_eq_true.mp hcert) (f 0) (List.mem_finRange _)
  have h1 := (List.all_eq_true.mp h0) (f 1) (hmem_nbrs 0 1 (by decide))
  have hm2 : f 2 ∈ (nbrs (f 1)).filter (fun v₂ ↦ v₂ != f 0 && !adjB (f 0) v₂) := by
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hmem_nbrs 1 2 (by decide), hne 0 2 (by decide), hn 0 2 (by decide)⟩
  have h2 := (List.all_eq_true.mp h1) (f 2) hm2
  have hm3 : f 3 ∈ (nbrs (f 2)).filter (fun v₃ ↦
      v₃ != f 0 && v₃ != f 1 && !adjB (f 0) v₃ && !adjB (f 1) v₃) := by
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hmem_nbrs 2 3 (by decide),
      ⟨⟨⟨hne 0 3 (by decide), hne 1 3 (by decide)⟩, hn 0 3 (by decide)⟩, hn 1 3 (by decide)⟩⟩
  have h3 := (List.all_eq_true.mp h2) (f 3) hm3
  have hm4 : f 4 ∈ (nbrs (f 3)).filter (fun v₄ ↦
      v₄ != f 0 && v₄ != f 1 && v₄ != f 2 &&
      !adjB (f 0) v₄ && !adjB (f 1) v₄ && !adjB (f 2) v₄) := by
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hmem_nbrs 3 4 (by decide),
      ⟨⟨⟨⟨⟨hne 0 4 (by decide), hne 1 4 (by decide)⟩, hne 2 4 (by decide)⟩,
        hn 0 4 (by decide)⟩, hn 1 4 (by decide)⟩, hn 2 4 (by decide)⟩⟩
  exact List.not_mem_nil (List.isEmpty_iff.mp h3 ▸ hm4)

end ParametricHelpers

/-! ### 2. The Six Triangulations of `Figure \ref{fig:8trnoP5}` (`main.tex:844-976`) -/

section FigureFourGraphs

/-- Directed edges of the 1st panel of Figure 4 (`main.tex:847-868`). -/
@[expose] def dirEdges8A : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7),
   (2, 3), (3, 4), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)]

/-- Directed edges of the 2nd panel of Figure 4 (`main.tex:870-891`). -/
@[expose] def dirEdges8B : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7),
   (2, 3), (3, 4), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6)]

/-- Directed edges of the 3rd panel of Figure 4 (`main.tex:893-914`). -/
@[expose] def dirEdges8C : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7),
   (2, 3), (2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (5, 6)]

/-- Directed edges of the 4th panel of Figure 4 (`main.tex:916-937`). -/
@[expose] def dirEdges8D : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7),
   (2, 3), (3, 4), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)]

/-- Directed edges of the 5th panel of Figure 4 (`main.tex:939-957`). -/
@[expose] def dirEdges8E : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 5), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7),
   (3, 4), (3, 6), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)]

/-- Directed edges of the 6th panel of Figure 4 (`main.tex:959-975`). -/
@[expose] def dirEdges8F : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 5), (0, 7), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (3, 6),
   (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

/-- 1st panel of `Figure \ref{fig:8trnoP5}` (`main.tex:847-868`). -/
@[expose] def triangulation8A : SimpleGraph (Fin 8) := graphOfDirEdges dirEdges8A (by decide)

instance instDecidableRelTriangulation8AAdj : DecidableRel triangulation8A.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges8A u v = true))

/-- 2nd panel of `Figure \ref{fig:8trnoP5}` (`main.tex:870-891`). -/
@[expose] def triangulation8B : SimpleGraph (Fin 8) := graphOfDirEdges dirEdges8B (by decide)

instance instDecidableRelTriangulation8BAdj : DecidableRel triangulation8B.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges8B u v = true))

/-- 3rd panel of `Figure \ref{fig:8trnoP5}` (`main.tex:893-914`). -/
@[expose] def triangulation8C : SimpleGraph (Fin 8) := graphOfDirEdges dirEdges8C (by decide)

instance instDecidableRelTriangulation8CAdj : DecidableRel triangulation8C.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges8C u v = true))

/-- 4th panel of `Figure \ref{fig:8trnoP5}` (`main.tex:916-937`). -/
@[expose] def triangulation8D : SimpleGraph (Fin 8) := graphOfDirEdges dirEdges8D (by decide)

instance instDecidableRelTriangulation8DAdj : DecidableRel triangulation8D.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges8D u v = true))

/-- 5th panel of `Figure \ref{fig:8trnoP5}` (`main.tex:939-957`). -/
@[expose] def triangulation8E : SimpleGraph (Fin 8) := graphOfDirEdges dirEdges8E (by decide)

instance instDecidableRelTriangulation8EAdj : DecidableRel triangulation8E.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges8E u v = true))

/-- 6th panel of `Figure \ref{fig:8trnoP5}` (`main.tex:959-975`). -/
@[expose] def triangulation8F : SimpleGraph (Fin 8) := graphOfDirEdges dirEdges8F (by decide)

instance instDecidableRelTriangulation8FAdj : DecidableRel triangulation8F.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dirEdgesAdjB dirEdges8F u v = true))

/-- Scaled TikZ integer coordinates (`× 100`) for `triangulation8A`. -/
def pos8A : Fin 8 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (400, 0) | 2 => (200, 70) | 3 => (200, 130)
  | 4 => (200, 180) | 5 => (200, 300) | 6 => (165, 200) | _ => (235, 200)

/-- Scaled TikZ integer coordinates (`× 100`) for `triangulation8B`. -/
def pos8B : Fin 8 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (400, 0) | 2 => (200, 60) | 3 => (200, 110)
  | 4 => (200, 190) | 5 => (200, 300) | 6 => (165, 200) | _ => (235, 125)

/-- Scaled TikZ integer coordinates (`× 100`) for `triangulation8C`. -/
def pos8C : Fin 8 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (400, 0) | 2 => (200, 60) | 3 => (200, 140)
  | 4 => (200, 190) | 5 => (200, 300) | 6 => (165, 200) | _ => (235, 80)

/-- Scaled TikZ integer coordinates (`× 100`) for `triangulation8D`. -/
def pos8D : Fin 8 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (400, 0) | 2 => (200, 60) | 3 => (200, 110)
  | 4 => (200, 190) | 5 => (200, 250) | 6 => (165, 125) | _ => (235, 125)

/-- Scaled TikZ integer coordinates (`× 100`) for `triangulation8E`. -/
def pos8E : Fin 8 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (400, 0) | 2 => (200, 60) | 3 => (250, 90)
  | 4 => (250, 150) | 5 => (200, 300) | 6 => (200, 190) | _ => (135, 125)

/-- Scaled TikZ integer coordinates (`× 100`) for `triangulation8F`. -/
def pos8F : Fin 8 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (400, 0) | 2 => (200, 50) | 3 => (200, 100)
  | 4 => (200, 200) | 5 => (200, 300) | 6 => (255, 150) | _ => (145, 150)

/-- Enumeration of the `5` distinct isomorphism classes `{A, C, D, E, F}` of $8$-vertex
$P_5^{\mathrm{ind}}$-free planar triangulations. -/
@[expose] def fig4Triangulation : Fin 5 → SimpleGraph (Fin 8)
  | ⟨0, _⟩ => triangulation8A
  | ⟨1, _⟩ => triangulation8C
  | ⟨2, _⟩ => triangulation8D
  | ⟨3, _⟩ => triangulation8E
  | ⟨_ + 4, _⟩ => triangulation8F

instance instDecidableRelFig4TriangulationAdj :
    (i : Fin 5) → DecidableRel (fig4Triangulation i).Adj
  | ⟨0, _⟩ => instDecidableRelTriangulation8AAdj
  | ⟨1, _⟩ => instDecidableRelTriangulation8CAdj
  | ⟨2, _⟩ => instDecidableRelTriangulation8DAdj
  | ⟨3, _⟩ => instDecidableRelTriangulation8EAdj
  | ⟨_ + 4, _⟩ => instDecidableRelTriangulation8FAdj

/-- `triangulation8A` is topologically planar. -/
theorem isTopologicallyPlanar_triangulation8A : triangulation8A.IsTopologicallyPlanar :=
  isTopologicallyPlanar_graphOfDirEdges dirEdges8A (by decide) pos8A (by decide)

/-- `triangulation8B` is topologically planar. -/
theorem isTopologicallyPlanar_triangulation8B : triangulation8B.IsTopologicallyPlanar :=
  isTopologicallyPlanar_graphOfDirEdges dirEdges8B (by decide) pos8B (by decide)

/-- Every `fig4Triangulation i` (`i : Fin 5`) is topologically planar. -/
theorem isTopologicallyPlanar_fig4Triangulation (i : Fin 5) :
    (fig4Triangulation i).IsTopologicallyPlanar := by
  fin_cases i
  · exact isTopologicallyPlanar_triangulation8A
  · exact isTopologicallyPlanar_graphOfDirEdges dirEdges8C (by decide) pos8C (by decide)
  · exact isTopologicallyPlanar_graphOfDirEdges dirEdges8D (by decide) pos8D (by decide)
  · exact isTopologicallyPlanar_graphOfDirEdges dirEdges8E (by decide) pos8E (by decide)
  · exact isTopologicallyPlanar_graphOfDirEdges dirEdges8F (by decide) pos8F (by decide)

/-- `triangulation8A` has `18` edges (`3 * 8 - 6`). -/
theorem triangulation8A_ncard_edgeSet : triangulation8A.edgeSet.ncard = 18 := by
  rw [← triangulation8A.coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- `triangulation8B` has `18` edges (`3 * 8 - 6`). -/
theorem triangulation8B_ncard_edgeSet : triangulation8B.edgeSet.ncard = 18 := by
  rw [← triangulation8B.coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- Every `fig4Triangulation i` has `18` edges (`3 * 8 - 6`). -/
theorem fig4Triangulation_ncard_edgeSet (i : Fin 5) :
    (fig4Triangulation i).edgeSet.ncard = 18 := by
  fin_cases i <;> · rw [← (fig4Triangulation _).coe_edgeFinset, Set.ncard_coe_finset]; decide

/-- `triangulation8A` is $P_5^{\mathrm{ind}}$-free. -/
theorem isInducedSubgraphFree_pathFive_triangulation8A :
    triangulation8A.IsInducedSubgraphFree (pathGraph 5) :=
  isInducedSubgraphFree_pathFive_of_noPathFiveB triangulation8A (by decide)

/-- `triangulation8B` is $P_5^{\mathrm{ind}}$-free. -/
theorem isInducedSubgraphFree_pathFive_triangulation8B :
    triangulation8B.IsInducedSubgraphFree (pathGraph 5) :=
  isInducedSubgraphFree_pathFive_of_noPathFiveB triangulation8B (by decide)

/-- Every `fig4Triangulation i` (`i : Fin 5`) is $P_5^{\mathrm{ind}}$-free. -/
theorem isInducedSubgraphFree_pathFive_fig4Triangulation (i : Fin 5) :
    (fig4Triangulation i).IsInducedSubgraphFree (pathGraph 5) := by
  fin_cases i <;> exact isInducedSubgraphFree_pathFive_of_noPathFiveB _ (by decide)

private def permBToAFun : Fin 8 → Fin 8
  | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 5 | 4 => 1 | 5 => 3 | 6 => 2 | _ => 7

private def permAToBFun : Fin 8 → Fin 8
  | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 5 | 4 => 1 | 5 => 3 | 6 => 2 | _ => 7

/-- Explicit graph isomorphism `triangulation8B ≃g triangulation8A` (`[0, 4, 6, 5, 1, 3, 2, 7]`). -/
def triangulation8BIsoA : triangulation8B ≃g triangulation8A where
  toFun := permBToAFun
  invFun := permAToBFun
  left_inv u := by fin_cases u <;> rfl
  right_inv u := by fin_cases u <;> rfl
  map_rel_iff' := @fun u v ↦ by fin_cases u <;> fin_cases v <;> decide

private def degCount (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (d : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin 8 ↦ G.degree u = d).card

private lemma degCount_eq_of_iso {G₁ G₂ : SimpleGraph (Fin 8)} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (d : ℕ) :
    degCount G₁ d = degCount G₂ d := by
  refine Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hu.2, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ ↦ e w) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro w hw
      exact (G₂.mem_neighborFinset _ _).mpr (e.map_rel_iff.mpr ((G₁.mem_neighborFinset _ _).mp hw))
    · intro w hw
      exact ⟨e.symm w, (G₁.mem_neighborFinset _ _).mpr
        (e.map_rel_iff.mp (by simpa using (G₂.mem_neighborFinset _ _).mp hw)), e.apply_symm_apply w⟩
  · intro _ _ _ _ h; exact e.injective h
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩
    rw [← hv.2, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ e w) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro w hw
      have hadj : G₂.Adj (e (e.symm v)) (e w) :=
        e.map_rel_iff.mpr ((G₁.mem_neighborFinset _ _).mp hw)
      rw [e.apply_symm_apply] at hadj
      exact (G₂.mem_neighborFinset _ _).mpr hadj
    · intro w hw
      refine ⟨e.symm w, (G₁.mem_neighborFinset _ _).mpr ?_, e.apply_symm_apply w⟩
      exact e.map_rel_iff.mp (by
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact (G₂.mem_neighborFinset _ _).mp hw)

/-- The five graphs `fig4Triangulation i` (`A, C, D, E, F`) are pairwise non-isomorphic. -/
theorem nonempty_iso_fig4Triangulation_iff (i j : Fin 5) :
    Nonempty (fig4Triangulation i ≃g fig4Triangulation j) ↔ i = j := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Iso.refl⟩⟩
  have h3 := degCount_eq_of_iso e 3
  have h4 := degCount_eq_of_iso e 4
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; revert h3 h4; decide)

end FigureFourGraphs

/-! ### 3. Petal Presentation of `triangulation8A` for `Theorem \ref{P_5}` -/

section Triangulation8APetal

/-- Equivalence `Fin 2 ⊕ Fin 6 ≃ Fin 8` identifying `.inl 0, .inl 1` with `0, 1`. -/
def triangulation8APetalEquiv : Fin 2 ⊕ Fin 6 ≃ Fin 8 where
  toFun
    | .inl a => ⟨a.1, by omega⟩
    | .inr j => ⟨j.1 + 2, by omega⟩
  invFun u := if h : u.1 < 2 then .inl ⟨u.1, h⟩ else .inr ⟨u.1 - 2, by omega⟩
  left_inv := by
    rintro (a | j)
    · simp [a.isLt]
    · have hnot : ¬ (j.1 + 2 < 2) := by omega
      simp [hnot]
  right_inv u := by
    by_cases h : u.1 < 2
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

/-- `triangulation8A` presented as a petal graph on `Fin 2 ⊕ Fin 6` along shared spine `Fin 2`. -/
@[expose] def triangulation8APetal : SimpleGraph (Fin 2 ⊕ Fin 6) where
  Adj u v := triangulation8A.Adj (triangulation8APetalEquiv u) (triangulation8APetalEquiv v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ triangulation8A.loopless.irrefl _ h⟩

instance instDecidableRelTriangulation8APetalAdj : DecidableRel triangulation8APetal.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (triangulation8A.Adj (triangulation8APetalEquiv u) (triangulation8APetalEquiv v)))

/-- Graph isomorphism `triangulation8APetal ≃g triangulation8A`. -/
def triangulation8APetalIso : triangulation8APetal ≃g triangulation8A where
  toEquiv := triangulation8APetalEquiv
  map_rel_iff' := Iff.rfl

/-- `triangulation8APetal` contains the spine edge `(.inl 0) - (.inl 1)`. -/
theorem triangulation8APetal_adj_spine : triangulation8APetal.Adj (.inl 0) (.inl 1) := by decide

/-- Induced embedding of `joinK2Path k` (`k ≤ 4`) into `joinK2Path 4` preserving `Fin 2`. -/
def joinK2PathCastLE {k : ℕ} (hk : k ≤ 4) : Fin k ↪ Fin 4 :=
  ⟨Fin.castLE hk, Fin.castLE_injective hk⟩

/-- `Sum.map id (joinK2PathCastLE hk)` preserves and reflects adjacency into `joinK2Path 4`. -/
theorem joinK2PathCastLE_adj {k : ℕ} (hk : k ≤ 4) (x y : Fin 2 ⊕ Fin k) :
    (joinK2Path 4).Adj (Sum.map id (joinK2PathCastLE hk) x)
      (Sum.map id (joinK2PathCastLE hk) y) ↔ (joinK2Path k).Adj x y := by
  rcases x with a | i <;> rcases y with b | j
  · rfl
  · rfl
  · rfl
  · simp only [Sum.map_inr, joinK2Path_adj_inr, pathGraph_adj, joinK2PathCastLE,
      Function.Embedding.coeFn_mk, Fin.val_castLE]

/-- Embedding `Fin 4 ↪ Fin 6` mapping `joinK2Path 4`'s path `{0..3}` to `{2..5}` of
`triangulation8A`. -/
def finFourToSix : Fin 4 ↪ Fin 6 :=
  ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩

/-- `Sum.map id finFourToSix` embeds `joinK2Path 4` as an induced subgraph of
`triangulation8APetal`. -/
theorem finFourToSix_adj (x y : Fin 2 ⊕ Fin 4) :
    triangulation8APetal.Adj (Sum.map id finFourToSix x) (Sum.map id finFourToSix y) ↔
      (joinK2Path 4).Adj x y := by
  fin_cases x <;> fin_cases y <;> decide

/-- Induced embedding `joinK2Path k ↪g triangulation8APetal` for any `k ≤ 4`. -/
def joinK2PathEmbedTriangulation8APetal {k : ℕ} (hk : k ≤ 4) :
    joinK2Path k ↪g triangulation8APetal where
  toFun := Sum.map id ((joinK2PathCastLE hk).trans finFourToSix)
  inj' := Sum.map_injective.mpr ⟨Function.injective_id,
    ((joinK2PathCastLE hk).trans finFourToSix).injective⟩
  map_rel_iff' := @fun x y ↦ by
    have hcomp : ∀ z : Fin 2 ⊕ Fin k,
        Sum.map id ((joinK2PathCastLE hk).trans finFourToSix) z =
          Sum.map id finFourToSix (Sum.map id (joinK2PathCastLE hk) z) := by
      rintro (a | i) <;> rfl
    change triangulation8APetal.Adj
      (Sum.map id ((joinK2PathCastLE hk).trans finFourToSix) x)
      (Sum.map id ((joinK2PathCastLE hk).trans finFourToSix) y) ↔ _
    rw [hcomp x, hcomp y, finFourToSix_adj, joinK2PathCastLE_adj]

private def amalgam12Equiv : Fin 12 ≃ Fin 2 ⊕ Fin 6 ⊕ Fin 4 where
  toFun u :=
    if h0 : u.1 < 2 then .inl ⟨u.1, h0⟩
    else if h1 : u.1 < 8 then .inr (.inl ⟨u.1 - 2, by omega⟩)
    else .inr (.inr ⟨u.1 - 8, by omega⟩)
  invFun
    | .inl a => ⟨a.1, by omega⟩
    | .inr (.inl j) => ⟨j.1 + 2, by omega⟩
    | .inr (.inr j) => ⟨j.1 + 8, by omega⟩
  left_inv u := by
    by_cases h0 : u.1 < 2
    · simp [h0]
    · by_cases h1 : u.1 < 8
      · simp only [h0, h1, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      · simp only [h0, h1, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
  right_inv := by
    rintro (a | j | j)
    · simp [a.isLt]
    · have h0 : ¬ (j.1 + 2 < 2) := by omega
      have h1 : j.1 + 2 < 8 := by omega
      simp [h0, h1]
    · have h0 : ¬ (j.1 + 8 < 2) := by omega
      have h1 : ¬ (j.1 + 8 < 8) := by omega
      simp [h0, h1]

private def amalgam12AdjB (u v : Fin 12) : Bool :=
  match amalgam12Equiv u, amalgam12Equiv v with
  | .inl a, .inl b => a != b
  | .inl a, .inr (.inl w) => dirEdgesAdjB dirEdges8A (triangulation8APetalEquiv (.inl a))
      (triangulation8APetalEquiv (.inr w))
  | .inr (.inl w), .inl b => dirEdgesAdjB dirEdges8A (triangulation8APetalEquiv (.inr w))
      (triangulation8APetalEquiv (.inl b))
  | .inl _, .inr (.inr _) => true
  | .inr (.inr _), .inl _ => true
  | .inr (.inl w₁), .inr (.inl w₂) =>
    dirEdgesAdjB dirEdges8A (triangulation8APetalEquiv (.inr w₁))
      (triangulation8APetalEquiv (.inr w₂))
  | .inr (.inr w₁), .inr (.inr w₂) =>
    decide (w₁.1 + 1 = w₂.1 ∨ w₂.1 + 1 = w₁.1)
  | _, _ => false

private lemma amalgam12AdjB_iff (u v : Fin 12) :
    amalgam12AdjB u v = true ↔
      (binaryPetalAmalgam triangulation8APetal (joinK2Path 4)).Adj
        (amalgam12Equiv u) (amalgam12Equiv v) := by
  dsimp only [amalgam12AdjB]
  rcases amalgam12Equiv u with a | (w₁ | w₁) <;>
    rcases amalgam12Equiv v with b | (w₂ | w₂)
  · rw [binaryPetalAmalgam_adj_inl_inl, bne_iff_ne]
  · rw [binaryPetalAmalgam_adj_inl_inr_inl]; rfl
  · rw [binaryPetalAmalgam_adj_inl_inr_inr]
    exact iff_of_true rfl (joinK2Path_adj_inl_inr a w₂)
  · rw [binaryPetalAmalgam_adj_inr_inl_inl]; rfl
  · rw [binaryPetalAmalgam_adj_inr_inl_inr_inl]; rfl
  · exact iff_of_false Bool.false_ne_true
      (binaryPetalAmalgam_not_adj_inr_inl_inr_inr triangulation8APetal (joinK2Path 4) w₁ w₂)
  · rw [binaryPetalAmalgam_adj_inr_inr_inl]
    exact iff_of_true rfl (joinK2Path_adj_inr_inl w₁ b)
  · exact iff_of_false Bool.false_ne_true
      (binaryPetalAmalgam_not_adj_inr_inr_inr_inl triangulation8APetal (joinK2Path 4) w₁ w₂)
  · rw [binaryPetalAmalgam_adj_inr_inr_inr_inr, joinK2Path_adj_inr, pathGraph_adj,
      decide_eq_true_eq]

private def amalgam12Graph : SimpleGraph (Fin 12) where
  Adj u v := amalgam12AdjB u v = true
  symm := ⟨fun u v h ↦ (amalgam12AdjB_iff v u).mpr ((amalgam12AdjB_iff u v).mp h).symm⟩
  loopless := ⟨fun u h ↦ (binaryPetalAmalgam _ _).loopless.irrefl _ ((amalgam12AdjB_iff u u).mp h)⟩

private instance instDecidableRelAmalgam12GraphAdj : DecidableRel amalgam12Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (amalgam12AdjB u v = true))

/-- Gluing `triangulation8APetal` and `joinK2Path 4` along the shared spine edge produces a
$12$-vertex $P_5^{\mathrm{ind}}$-free graph (`main.tex:1204-1208`). -/
theorem isInducedSubgraphFree_pathFive_binaryAJoinK2PathFour :
    (binaryPetalAmalgam triangulation8APetal (joinK2Path 4)).IsInducedSubgraphFree
      (pathGraph 5) := by
  have h12 : amalgam12Graph.IsInducedSubgraphFree (pathGraph 5) :=
    isInducedSubgraphFree_pathFive_of_noPathFiveB amalgam12Graph (by decide)
  let iso : amalgam12Graph ≃g binaryPetalAmalgam triangulation8APetal (joinK2Path 4) :=
    { toEquiv := amalgam12Equiv, map_rel_iff' := @fun u v ↦ (amalgam12AdjB_iff u v).symm }
  exact (iso.isInducedSubgraphFree_iff_left (pathGraph 5)).mp h12

end Triangulation8APetal

end Papers.arxiv_2604_25829
