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
public import PaperLib.Computability.Complexity.PlanarThreeColoring.Templates

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 5 Conjecture 5.1 ($P_6^{\mathrm{ind}}$), Figure 5 ($19$-Vertex Triangulation), and Bounds

Formalizes `Conjecture \ref{P_6}` and `Figure \ref{fig:9trnoP6}` (`main.tex:1247-1299`) under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):
* `g19Graph`: the $19$-vertex, $51$-edge $P_6^{\mathrm{ind}}$-free planar triangulation of Figure 5,
  ordered in reverse degree-$3$ peeling order (`0 = a`, `1 = b`), with straight-line planar drawing
  `isPlanarDrawing_g19Graph`, topological planarity `isTopologicallyPlanar_g19Graph`, and
  $P_6^{\mathrm{ind}}$-freeness `isInducedSubgraphFree_pathSix_g19Graph`.
* `p6ExtremalGraph`: the shared-edge amalgamation of `(n - 2) / 17` copies of `g19Graph` and the
  peeled prefix on `2 + (n - 2) % 17` vertices (`main.tex:1257`), with `p6ExtremalGraph_natCard`,
  `p6ExtremalGraph_ncard_edgeSet`, `isTopologicallyPlanar_p6ExtremalGraph`, and
  `isInducedSubgraphFree_pathSix_p6ExtremalGraph`.
* Unconditional exact values `inducedPlanarExtremalNumber_pathSix_of_le_nineteen` for `3 ≤ n ≤ 19`,
  unconditional lower bound `le_inducedPlanarExtremalNumber_pathSix` for all `2 ≤ n`, and the
  equivalence `inducedPathSixPlanarTuranConjecture_iff_upper_bound` reducing
  `SimpleGraph.InducedPathSixPlanarTuranConjecture` to the upper bound for `20 ≤ n`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 5):
* Lines 1248–1255 (`Conjecture \ref{P_6}`): `SimpleGraph.InducedPathSixPlanarTuranConjecture`,
  `inducedPlanarExtremalNumber_pathSix_of_le_nineteen`,
  `le_inducedPlanarExtremalNumber_pathSix`,
  `inducedPathSixPlanarTuranConjecture_iff_upper_bound`.
* Lines 1257–1299 (`Figure \ref{fig:9trnoP6}` and extremal family): `g19Graph`,
  `isTopologicallyPlanar_g19Graph`, `isInducedSubgraphFree_pathSix_g19Graph`, `p6ExtremalGraph`,
  `isTopologicallyPlanar_p6ExtremalGraph`, `isInducedSubgraphFree_pathSix_p6ExtremalGraph`.
-/

public section

open Complex SimpleGraph
open Computability (intPointToComplex intPointToComplex_injective vertexAvoidsOpenEdge
  not_mem_segment_Ioo_of_vertexAvoidsOpenEdge edgesDisjointOpenInteriors
  disjoint_segment_Ioo_of_edgesDisjointOpenInteriors segment_image_Ioo_symm)

namespace Papers.arxiv_2604_25829

/-! ### 1. The $19$-Vertex $P_6^{\mathrm{ind}}$-Free Triangulation (`Figure \ref{fig:9trnoP6}`) -/

section G19Triangulation

/-- Directed edge list `(u, v)` (`u < v`) of the 19-vertex triangulation in Figure 5, indexed in
reverse degree-3 peeling order:
`[a1, b1, d1, c1, h4, j4, e1, h3, j3, f1, h2, j2, g1, h1, j1, i4, i3, i2, i1]`. -/
def g19DirEdges : List (Fin 19 × Fin 19) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (0, 9), (0, 10), (0, 12), (0, 13),
   (1, 2), (1, 3), (1, 6), (1, 9), (1, 12), (1, 15), (1, 16), (1, 17), (1, 18),
   (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 15), (2, 16),
   (3, 4), (3, 5), (3, 15), (4, 5),
   (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 16), (6, 17), (7, 8),
   (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 17), (9, 18), (10, 11),
   (12, 13), (12, 14), (12, 18), (13, 14)]

/-- Boolean adjacency predicate of `g19Graph`. -/
def g19AdjB (u v : Fin 19) : Bool :=
  g19DirEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

private lemma g19DirEdges_lt : (g19DirEdges.all fun p ↦ decide (p.1.1 < p.2.1)) = true := by decide

private lemma g19AdjB_self (u : Fin 19) : g19AdjB u u = false := by
  have hc : ((List.finRange 19).all fun v ↦ !g19AdjB v v) = true := by decide
  have h := (List.all_eq_true.mp hc) u (List.mem_finRange u)
  simpa using h

/-- The $19$-vertex triangulation of `Figure \ref{fig:9trnoP6}` (`main.tex:1259-1299`). -/
@[expose] def g19Graph : SimpleGraph (Fin 19) where
  Adj u v := g19AdjB u v = true
  symm := ⟨fun _ _ h ↦ by simpa only [g19AdjB, Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by rw [g19AdjB_self u] at h; cases h⟩

instance instDecidableRelG19GraphAdj : DecidableRel g19Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (g19AdjB u v = true))

private lemma g19Graph_adj_iff_dir (u v : Fin 19) :
    g19Graph.Adj u v ↔ (u, v) ∈ g19DirEdges ∨ (v, u) ∈ g19DirEdges := by
  change g19AdjB u v = true ↔ _
  simp only [g19AdjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨⟨a, b⟩, hab, h⟩ ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ Or.inl hab)
      (fun ⟨rfl, rfl⟩ ↦ Or.inr hab),
    fun h ↦ h.elim (fun hu ↦ ⟨(u, v), hu, Or.inl ⟨rfl, rfl⟩⟩)
      (fun hv ↦ ⟨(v, u), hv, Or.inr ⟨rfl, rfl⟩⟩)⟩

/-- `g19Graph` has `51` edges (`3 * 19 - 6`). -/
theorem g19Graph_card_edgeFinset : g19Graph.edgeFinset.card = 51 := by decide

/-- `ncard` edge count of `g19Graph` (`51` edges). -/
theorem g19Graph_ncard_edgeSet : g19Graph.edgeSet.ncard = 51 := by
  rw [← g19Graph.coe_edgeFinset, Set.ncard_coe_finset, g19Graph_card_edgeFinset]

/-- Scaled integer TikZ coordinates (`× 100`) of Figure 5 (`main.tex:1264-1284`). -/
def g19Pos : Fin 19 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (800, 0) | 2 => (400, 180) | 3 => (400, 80)
  | 4 => (340, 120) | 5 => (380, 120) | 6 => (400, 280) | 7 => (340, 200)
  | 8 => (380, 210) | 9 => (400, 380) | 10 => (340, 285) | 11 => (380, 305)
  | 12 => (400, 480) | 13 => (340, 370) | 14 => (380, 410) | 15 => (440, 120)
  | 16 => (440, 200) | 17 => (440, 285) | _ => (440, 370)

private lemma g19Pos_inj_check :
    ((List.finRange 19).all fun u ↦ (List.finRange 19).all fun v ↦
      !(g19Pos u == g19Pos v && u != v)) = true := by decide

private lemma g19Pos_injective : Function.Injective g19Pos := by
  intro u v huv; by_contra hne
  have h1 := (List.all_eq_true.mp g19Pos_inj_check) u (List.mem_finRange u)
  have h2 := (List.all_eq_true.mp h1) v (List.mem_finRange v)
  simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false, beq_eq_false_iff_ne,
    bne_eq_false_iff_eq] at h2
  exact h2.elim (· huv) hne

private lemma g19_avoids_check :
    (g19DirEdges.all fun p ↦ (List.finRange 19).all fun w ↦
      vertexAvoidsOpenEdge (g19Pos p.1) (g19Pos p.2) (g19Pos w)) = true := by decide

private def g19PairLt (p₁ p₂ : Fin 19 × Fin 19) : Bool :=
  decide (p₁.1.1 < p₂.1.1) || (p₁.1 == p₂.1 && decide (p₁.2.1 < p₂.2.1))

private lemma g19_disj_check :
    (g19DirEdges.all fun p₁ ↦ g19DirEdges.all fun p₂ ↦
      !g19PairLt p₁ p₂ ||
        edgesDisjointOpenInteriors (g19Pos p₁.1) (g19Pos p₁.2) (g19Pos p₂.1) (g19Pos p₂.2)) =
      true := by decide

/-- Explicit straight-line planar drawing of `g19Graph` in `ℂ`. -/
theorem isPlanarDrawing_g19Graph :
    g19Graph.IsPlanarDrawing (fun u ↦ intPointToComplex (g19Pos u))
      (fun u v _ ↦ _root_.Path.segment (intPointToComplex (g19Pos u))
        (intPointToComplex (g19Pos v))) := by
  have hν : Function.Injective (fun u ↦ intPointToComplex (g19Pos u)) :=
    intPointToComplex_injective.comp g19Pos_injective
  refine isPlanarDrawing_iff.mpr ⟨hν,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne),
    fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
  · intro u v huv w
    have haux : ∀ {a b : Fin 19}, (a, b) ∈ g19DirEdges →
        intPointToComplex (g19Pos w) ∉
          _root_.Path.segment (intPointToComplex (g19Pos a))
            (intPointToComplex (g19Pos b)) '' Set.Ioo (0 : unitInterval) 1 := fun {a b} hab ↦ by
      have hlt : a ≠ b := Fin.ne_of_lt (of_decide_eq_true
        ((List.all_eq_true.mp g19DirEdges_lt) (a, b) hab))
      have hav := (List.all_eq_true.mp ((List.all_eq_true.mp g19_avoids_check) (a, b) hab))
        w (List.mem_finRange w)
      exact not_mem_segment_Ioo_of_vertexAvoidsOpenEdge (g19Pos_injective.ne hlt) hav
    rcases (g19Graph_adj_iff_dir u v).mp huv with h | h
    · exact haux h
    · exact fun hw ↦ haux h ((segment_image_Ioo_symm _ _).ge hw)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hdir_disj : ∀ {a₁ b₁ a₂ b₂ : Fin 19}, (a₁, b₁) ∈ g19DirEdges →
        (a₂, b₂) ∈ g19DirEdges → (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint
          (_root_.Path.segment (intPointToComplex (g19Pos a₁))
            (intPointToComplex (g19Pos b₁)) '' Set.Ioo (0 : unitInterval) 1)
          (_root_.Path.segment (intPointToComplex (g19Pos a₂))
            (intPointToComplex (g19Pos b₂)) '' Set.Ioo (0 : unitInterval) 1) := by
      intro a₁ b₁ a₂ b₂ hp₁ hp₂ hpne
      have hlt_or : g19PairLt (a₁, b₁) (a₂, b₂) = true ∨
          g19PairLt (a₂, b₂) (a₁, b₁) = true := by
        simp only [g19PairLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        by_cases h1 : a₁ = a₂
        · have h2 : b₁.1 ≠ b₂.1 := fun heq ↦ hpne (Prod.ext h1 (Fin.ext heq))
          rcases lt_or_gt_of_ne h2 with hl | hg
          · exact Or.inl (Or.inr ⟨h1, hl⟩)
          · exact Or.inr (Or.inr ⟨h1.symm, hg⟩)
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hl | hg
          · exact Or.inl (Or.inl hl)
          · exact Or.inr (Or.inl hg)
      have hstep : ∀ {c₁ d₁ c₂ d₂ : Fin 19}, (c₁, d₁) ∈ g19DirEdges →
          (c₂, d₂) ∈ g19DirEdges → g19PairLt (c₁, d₁) (c₂, d₂) = true →
          Disjoint
            (_root_.Path.segment (intPointToComplex (g19Pos c₁))
              (intPointToComplex (g19Pos d₁)) '' Set.Ioo (0 : unitInterval) 1)
            (_root_.Path.segment (intPointToComplex (g19Pos c₂))
              (intPointToComplex (g19Pos d₂)) '' Set.Ioo (0 : unitInterval) 1) := by
        intro c₁ d₁ c₂ d₂ hq₁ hq₂ hlt
        have hne1 : c₁ ≠ d₁ := Fin.ne_of_lt (of_decide_eq_true
          ((List.all_eq_true.mp g19DirEdges_lt) (c₁, d₁) hq₁))
        have hd := (List.all_eq_true.mp ((List.all_eq_true.mp g19_disj_check) (c₁, d₁) hq₁))
          (c₂, d₂) hq₂
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hd
        exact disjoint_segment_Ioo_of_edgesDisjointOpenInteriors (g19Pos_injective.ne hne1)
          (hd.resolve_left (by simp [hlt]))
      exact hlt_or.elim (hstep hp₁ hp₂) fun h ↦ (hstep hp₂ hp₁ h).symm
    rcases (g19Graph_adj_iff_dir u₁ v₁).mp h₁ with hd₁ | hd₁ <;>
      rcases (g19Graph_adj_iff_dir u₂ v₂).mp h₂ with hd₂ | hd₂
    · exact hdir_disj hd₁ hd₂ fun hp ↦ hne (by cases hp; rfl)
    · exact Disjoint.mono_right (segment_image_Ioo_symm _ _).ge
        (hdir_disj hd₁ hd₂ fun hp ↦ hne (by cases hp; exact Sym2.eq_swap))
    · exact Disjoint.mono_left (segment_image_Ioo_symm _ _).ge
        (hdir_disj hd₁ hd₂ fun hp ↦ hne (by cases hp; exact Sym2.eq_swap))
    · exact Disjoint.mono (segment_image_Ioo_symm _ _).ge (segment_image_Ioo_symm _ _).ge
        (hdir_disj hd₁ hd₂ fun hp ↦ hne (by cases hp; rfl))

/-- `g19Graph` is topologically planar (`main.tex:1257`). -/
theorem isTopologicallyPlanar_g19Graph : g19Graph.IsTopologicallyPlanar :=
  isPlanarDrawing_g19Graph.isTopologicallyPlanar

end G19Triangulation

/-! ### 2. $P_6^{\mathrm{ind}}$-Freeness of `g19Graph` and Its Two-Petal Amalgam -/

section G19PathSixFreeness

/-- Equivalence `Fin 2 ⊕ Fin 17 ≃ Fin 19` identifying `.inl 0, .inl 1` with `0, 1` (`a, b`). -/
def g19PetalEquiv : Fin 2 ⊕ Fin 17 ≃ Fin 19 where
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

/-- `g19Graph` viewed on `Fin 2 ⊕ Fin 17` with shared spine edge `Fin 2`. -/
@[expose] def g19Petal : SimpleGraph (Fin 2 ⊕ Fin 17) :=
  g19Graph.comap g19PetalEquiv

instance instDecidableRelG19PetalAdj : DecidableRel g19Petal.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (g19Graph.Adj (g19PetalEquiv u) (g19PetalEquiv v)))

/-- Graph isomorphism `g19Petal ≃g g19Graph`. -/
def g19PetalIso : g19Petal ≃g g19Graph where
  toEquiv := g19PetalEquiv
  map_rel_iff' := Iff.rfl

private def g19DoubleEquiv : Fin 36 ≃ Fin 2 ⊕ Fin 17 ⊕ Fin 17 where
  toFun u :=
    if h0 : u.1 < 2 then .inl ⟨u.1, h0⟩
    else if h1 : u.1 < 19 then .inr (.inl ⟨u.1 - 2, by omega⟩)
    else .inr (.inr ⟨u.1 - 19, by omega⟩)
  invFun
    | .inl a => ⟨a.1, by omega⟩
    | .inr (.inl j) => ⟨j.1 + 2, by omega⟩
    | .inr (.inr j) => ⟨j.1 + 19, by omega⟩
  left_inv u := by
    by_cases h0 : u.1 < 2
    · simp [h0]
    · by_cases h1 : u.1 < 19
      · simp only [h0, h1, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      · simp only [h0, h1, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
  right_inv := by
    rintro (a | j | j)
    · simp [a.isLt]
    · have h0 : ¬ (j.1 + 2 < 2) := by omega
      have h1 : j.1 + 2 < 19 := by omega
      simp [h0, h1]
    · have h0 : ¬ (j.1 + 19 < 2) := by omega
      have h1 : ¬ (j.1 + 19 < 19) := by omega
      simp [h0, h1]

private def g19DoubleAdjB (u v : Fin 36) : Bool :=
  decide ((binaryPetalAmalgam g19Petal g19Petal).Adj (g19DoubleEquiv u) (g19DoubleEquiv v))

private def g19DoubleNbrs (u : Fin 36) : List (Fin 36) :=
  (List.finRange 36).filter fun v ↦ g19DoubleAdjB u v

private lemma mem_g19DoubleNbrs_iff (u v : Fin 36) :
    v ∈ g19DoubleNbrs u ↔
      (binaryPetalAmalgam g19Petal g19Petal).Adj (g19DoubleEquiv u) (g19DoubleEquiv v) := by
  simp [g19DoubleNbrs, g19DoubleAdjB]

private lemma g19Double_no_pathSix_check :
    ((List.finRange 36).all fun v₀ ↦
      (g19DoubleNbrs v₀).all fun v₁ ↦
        ((g19DoubleNbrs v₁).filter fun v₂ ↦ v₂ != v₀ && !g19DoubleAdjB v₀ v₂).all fun v₂ ↦
          ((g19DoubleNbrs v₂).filter fun v₃ ↦
            v₃ != v₀ && v₃ != v₁ && !g19DoubleAdjB v₀ v₃ && !g19DoubleAdjB v₁ v₃).all fun v₃ ↦
            ((g19DoubleNbrs v₃).filter fun v₄ ↦
              v₄ != v₀ && v₄ != v₁ && v₄ != v₂ && !g19DoubleAdjB v₀ v₄ &&
              !g19DoubleAdjB v₁ v₄ && !g19DoubleAdjB v₂ v₄).all fun v₄ ↦
              ((g19DoubleNbrs v₄).filter fun v₅ ↦
                v₅ != v₀ && v₅ != v₁ && v₅ != v₂ && v₅ != v₃ &&
                !g19DoubleAdjB v₀ v₅ && !g19DoubleAdjB v₁ v₅ &&
                !g19DoubleAdjB v₂ v₅ && !g19DoubleAdjB v₃ v₅).isEmpty) = true := by decide

/-- Two copies of `g19Petal` glued along `.inl 0 - .inl 1` contain no induced $P_6$. -/
theorem isInducedSubgraphFree_pathSix_binaryG19Petal :
    (binaryPetalAmalgam g19Petal g19Petal).IsInducedSubgraphFree (pathGraph 6) := by
  rintro ⟨f⟩
  let g : Fin 6 → Fin 36 := fun i ↦ g19DoubleEquiv.symm (f i)
  have hginj : Function.Injective g := g19DoubleEquiv.symm.injective.comp f.injective
  have hadj : ∀ i j : Fin 6,
      (binaryPetalAmalgam g19Petal g19Petal).Adj
        (g19DoubleEquiv (g i)) (g19DoubleEquiv (g j)) ↔ (pathGraph 6).Adj i j := by
    intro i j
    simp [g]
  have he : ∀ (i j : Fin 6), (pathGraph 6).Adj i j → g j ∈ g19DoubleNbrs (g i) :=
    fun i j h ↦ (mem_g19DoubleNbrs_iff (g i) (g j)).mpr ((hadj i j).mpr h)
  have hn : ∀ (i j : Fin 6), ¬ (pathGraph 6).Adj i j → g19DoubleAdjB (g i) (g j) = false :=
    fun i j h ↦ decide_eq_false (mt (hadj i j).mp h)
  have hne : ∀ (i j : Fin 6), i ≠ j → (g j != g i) = true :=
    fun i j h ↦ bne_iff_ne.mpr (hginj.ne h.symm)
  have h0 := (List.all_eq_true.mp g19Double_no_pathSix_check) (g 0) (List.mem_finRange _)
  have h1 := (List.all_eq_true.mp h0) (g 1) (he 0 1 (by decide))
  have h2 := (List.all_eq_true.mp h1) (g 2) (List.mem_filter.mpr
    ⟨he 1 2 (by decide), by simp [hne 0 2 (by decide), hn 0 2 (by decide)]⟩)
  have h3 := (List.all_eq_true.mp h2) (g 3) (List.mem_filter.mpr
    ⟨he 2 3 (by decide), by
      simp [hne 0 3 (by decide), hne 1 3 (by decide), hn 0 3 (by decide), hn 1 3 (by decide)]⟩)
  have h4 := (List.all_eq_true.mp h3) (g 4) (List.mem_filter.mpr
    ⟨he 3 4 (by decide), by
      simp [hne 0 4 (by decide), hne 1 4 (by decide), hne 2 4 (by decide),
        hn 0 4 (by decide), hn 1 4 (by decide), hn 2 4 (by decide)]⟩)
  rw [List.isEmpty_iff] at h4
  have hv5 : g 5 ∈ (g19DoubleNbrs (g 4)).filter (fun v₅ ↦
      v₅ != g 0 && v₅ != g 1 && v₅ != g 2 && v₅ != g 3 &&
      !g19DoubleAdjB (g 0) v₅ && !g19DoubleAdjB (g 1) v₅ &&
      !g19DoubleAdjB (g 2) v₅ && !g19DoubleAdjB (g 3) v₅) := List.mem_filter.mpr
    ⟨he 4 5 (by decide), by
      simp [hne 0 5 (by decide), hne 1 5 (by decide), hne 2 5 (by decide), hne 3 5 (by decide),
        hn 0 5 (by decide), hn 1 5 (by decide), hn 2 5 (by decide), hn 3 5 (by decide)]⟩
  rw [h4] at hv5
  exact List.not_mem_nil hv5

/-- `g19Petal` is $P_6^{\mathrm{ind}}$-free. -/
theorem isInducedSubgraphFree_pathSix_g19Petal :
    g19Petal.IsInducedSubgraphFree (pathGraph 6) := by
  let emb : g19Petal ↪g binaryPetalAmalgam g19Petal g19Petal :=
    { toFun := fun | .inl a => .inl a | .inr w => .inr (.inl w)
      inj' := by
        rintro (a | w₁) (b | w₂) h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
      map_rel_iff' := by
        rintro (a | w₁) (b | w₂)
        · exact (binaryPetalAmalgam_adj_inl_inl g19Petal g19Petal a b).trans
            (by fin_cases a <;> fin_cases b <;> decide)
        · exact binaryPetalAmalgam_adj_inl_inr_inl g19Petal g19Petal a w₂
        · exact binaryPetalAmalgam_adj_inr_inl_inl g19Petal g19Petal w₁ b
        · exact binaryPetalAmalgam_adj_inr_inl_inr_inl g19Petal g19Petal w₁ w₂ }
  exact fun ⟨f⟩ ↦ isInducedSubgraphFree_pathSix_binaryG19Petal ⟨f.trans emb⟩

/-- `g19Graph` is $P_6^{\mathrm{ind}}$-free (`main.tex:1257`, `Figure \ref{fig:9trnoP6}`). -/
theorem isInducedSubgraphFree_pathSix_g19Graph :
    g19Graph.IsInducedSubgraphFree (pathGraph 6) :=
  (g19PetalIso.isInducedSubgraphFree_iff_left (pathGraph 6)).mp
    isInducedSubgraphFree_pathSix_g19Petal

end G19PathSixFreeness

/-! ### 3. Extremal Family `p6ExtremalGraph` and Conjecture 5.1 (`main.tex:1248-1257`) -/

section P6ExtremalFamily

/-- Prefix petal on `2 + r` vertices (`r ≤ 17`) obtained by keeping the first `2 + r` vertices of
`g19Graph` in reverse degree-$3$ peeling order. -/
@[expose] def g19PrefixPetal (r : ℕ) (hr : r ≤ 17) : SimpleGraph (Fin 2 ⊕ Fin r) :=
  g19Petal.comap (Sum.map id (Fin.castLE hr))

instance instDecidableRelG19PrefixPetalAdj (r : ℕ) (hr : r ≤ 17) :
    DecidableRel (g19PrefixPetal r hr).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (g19Petal.Adj (Sum.map id (Fin.castLE hr) u) (Sum.map id (Fin.castLE hr) v)))

private def g19PrefixPetalEmbed (r : ℕ) (hr : r ≤ 17) :
    g19PrefixPetal r hr ↪g g19Petal where
  toFun := Sum.map id (Fin.castLE hr)
  inj' := Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective hr⟩
  map_rel_iff' := Iff.rfl

private lemma g19PrefixPetal_ncard_edgeSet {r : ℕ} (hr : r ≤ 17) :
    (g19PrefixPetal r hr).edgeSet.ncard = if r = 0 then 1 else 3 * r := by
  have hc : ((List.finRange 18).all fun k : Fin 18 ↦
      (g19PrefixPetal k.1 (Nat.le_of_lt_succ k.2)).edgeFinset.card ==
        if k.1 == 0 then 1 else 3 * k.1) = true := by decide
  let k : Fin 18 := ⟨r, Nat.lt_succ_of_le hr⟩
  have hk := (List.all_eq_true.mp hc) k (List.mem_finRange k)
  simp only [beq_iff_eq] at hk
  rw [← (g19PrefixPetal r hr).coe_edgeFinset, Set.ncard_coe_finset]
  simpa [k] using hk

/-- Petal index type for `p6ExtremalGraph n`: `(n - 2) / 17` full copies of `g19Petal` plus one
remainder prefix petal on `(n - 2) % 17` internal vertices. -/
abbrev P6PetalIdx (n : ℕ) : Type := Fin ((n - 2) / 17) ⊕ Unit

/-- Internal vertex type of petal `i : P6PetalIdx n`. -/
@[expose] def P6PetalVert (n : ℕ) : P6PetalIdx n → Type
  | .inl _ => Fin 17
  | .inr () => Fin ((n - 2) % 17)

instance instFintypeP6PetalVert (n : ℕ) (i : P6PetalIdx n) : Fintype (P6PetalVert n i) := by
  cases i with
  | inl _ => exact inferInstanceAs (Fintype (Fin 17))
  | inr _ => exact inferInstanceAs (Fintype (Fin ((n - 2) % 17)))

instance instDecidableEqP6PetalVert (n : ℕ) (i : P6PetalIdx n) :
    DecidableEq (P6PetalVert n i) := by
  cases i with
  | inl _ => exact inferInstanceAs (DecidableEq (Fin 17))
  | inr _ => exact inferInstanceAs (DecidableEq (Fin ((n - 2) % 17)))

/-- Individual petal graph for `i : P6PetalIdx n`. -/
@[expose] def p6Petal (n : ℕ) : (i : P6PetalIdx n) → SimpleGraph (Fin 2 ⊕ P6PetalVert n i)
  | .inl _ => g19Petal
  | .inr () => g19PrefixPetal ((n - 2) % 17) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

/-- Extremal planar $P_6^{\mathrm{ind}}$-free construction (`main.tex:1257`) gluing `(n - 2) / 17`
copies of `g19Graph` and the peeled remainder triangulation along shared edge `a - b`. -/
@[expose] def p6ExtremalGraph (n : ℕ) :
    SimpleGraph (Fin 2 ⊕ Σ i : P6PetalIdx n, P6PetalVert n i) :=
  petalAmalgam (P6PetalVert n) (p6Petal n)

/-- Vertex count of `p6ExtremalGraph n` (`2 ≤ n`). -/
theorem p6ExtremalGraph_natCard {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Fin 2 ⊕ Σ i : P6PetalIdx n, P6PetalVert n i) = n := by
  rw [petalAmalgam_natCard]
  simp only [P6PetalIdx, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  change 2 + ((∑ _ : Fin ((n - 2) / 17), Fintype.card (Fin 17)) +
    Fintype.card (Fin ((n - 2) % 17))) = n
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

private lemma p6Petal_adj_spine (n : ℕ) (i : P6PetalIdx n) :
    (p6Petal n i).Adj (.inl 0) (.inl 1) := by
  cases i with
  | inl _ => change g19Petal.Adj (.inl 0) (.inl 1); decide
  | inr u => cases u; change g19Petal.Adj (.inl 0) (.inl 1); decide

/-- Exact edge count of `p6ExtremalGraph n`: `50 * (n - 2) / 17 + 1` for every `n : ℕ` (which also
equals `3 * n - 6` whenever `3 ≤ n ≤ 19`). -/
theorem p6ExtremalGraph_ncard_edgeSet (n : ℕ) :
    (p6ExtremalGraph n).edgeSet.ncard = 50 * (n - 2) / 17 + 1 := by
  rw [p6ExtremalGraph, petalAmalgam_ncard_edgeSet _ _ (p6Petal_adj_spine n)]
  simp only [P6PetalIdx, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have h19 : g19Petal.edgeSet.ncard = 51 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr g19PetalIso.mapEdgeSet, Nat.card_coe_set_eq,
      g19Graph_ncard_edgeSet]
  let r := (n - 2) % 17
  have hr_lt : r < 17 := Nat.mod_lt _ (by decide)
  have hpref := g19PrefixPetal_ncard_edgeSet (r := r) (Nat.le_of_lt hr_lt)
  change 1 + ((∑ _ : Fin ((n - 2) / 17), (g19Petal.edgeSet.ncard - 1)) +
    ((g19PrefixPetal r (Nat.le_of_lt hr_lt)).edgeSet.ncard - 1)) = 50 * (n - 2) / 17 + 1
  rw [h19, hpref]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdiv : 17 * ((n - 2) / 17) + r = n - 2 := by dsimp [r]; omega
  rw [← hdiv]
  interval_cases r <;> · simp; omega

/-- Every graph `p6ExtremalGraph n` is topologically planar (`main.tex:1257`). -/
theorem isTopologicallyPlanar_p6ExtremalGraph (n : ℕ) :
    (p6ExtremalGraph n).IsTopologicallyPlanar := by
  refine isTopologicallyPlanar_petalAmalgam _ _ (p6Petal_adj_spine n) ?_
  have hpl19 : g19Petal.IsTopologicallyPlanar :=
    g19PetalIso.isTopologicallyPlanar_iff.mpr isTopologicallyPlanar_g19Graph
  rintro (i | ⟨⟩)
  · exact hpl19
  · exact Copy.isTopologicallyPlanar (g19PrefixPetalEmbed _ _).toCopy hpl19

private def p6PetalToG19 (n : ℕ) : (i : P6PetalIdx n) → P6PetalVert n i ↪ Fin 17
  | .inl _ => Function.Embedding.refl _
  | .inr () =>
    ⟨Fin.castLE (Nat.le_of_lt (Nat.mod_lt _ (by decide))),
      Fin.castLE_injective _⟩

private lemma p6PetalToG19_adj (n : ℕ) (i : P6PetalIdx n)
    (x y : Fin 2 ⊕ P6PetalVert n i) :
    g19Petal.Adj (Sum.map id (p6PetalToG19 n i) x) (Sum.map id (p6PetalToG19 n i) y) ↔
      (p6Petal n i).Adj x y := by
  cases i with
  | inl _ => rcases x with _ | _ <;> rcases y with _ | _ <;> rfl
  | inr u => cases u; rfl

/-- Every graph `p6ExtremalGraph n` is $P_6^{\mathrm{ind}}$-free (`main.tex:1257`). -/
theorem isInducedSubgraphFree_pathSix_p6ExtremalGraph (n : ℕ) :
    (p6ExtremalGraph n).IsInducedSubgraphFree (pathGraph 6) := by
  refine isInducedSubgraphFree_pathGraph_petalAmalgam _ _ (p6Petal_adj_spine n) (by decide) ?_ ?_
  · rintro (i | ⟨⟩)
    · exact isInducedSubgraphFree_pathSix_g19Petal
    · exact fun ⟨f⟩ ↦ isInducedSubgraphFree_pathSix_g19Petal ⟨f.trans (g19PrefixPetalEmbed _ _)⟩
  · intro i₁ i₂ _ ⟨f⟩
    exact isInducedSubgraphFree_pathSix_binaryG19Petal
      ⟨f.trans (binaryPetalAmalgamMap (p6PetalToG19 n i₁) (p6PetalToG19_adj n i₁)
        (p6PetalToG19 n i₂) (p6PetalToG19_adj n i₂))⟩

/-- Unconditional lower bound matching `Conjecture \ref{P_6}` for every `2 ≤ n` (`main.tex:1257`):
`50 * (n - 2) / 17 + 1 ≤ inducedPlanarExtremalNumber n (pathGraph 6)`. -/
theorem le_inducedPlanarExtremalNumber_pathSix {n : ℕ} (hn : 2 ≤ n) :
    50 * (n - 2) / 17 + 1 ≤ inducedPlanarExtremalNumber n (pathGraph 6) :=
  le_inducedPlanarExtremalNumber_of_exists (p6ExtremalGraph_natCard hn)
    (isTopologicallyPlanar_p6ExtremalGraph n)
    (isInducedSubgraphFree_pathSix_p6ExtremalGraph n)
    (p6ExtremalGraph_ncard_edgeSet n).ge

/-- **Unconditional exact values for `3 ≤ n ≤ 19` (`Conjecture \ref{P_6}`, `main.tex:1252, 1257`)**:
$\mathrm{ex}_{\mathcal{P}}(n, P_6^{\mathrm{ind}}) = 3n - 6$ for every `3 ≤ n ≤ 19`. -/
theorem inducedPlanarExtremalNumber_pathSix_of_le_nineteen {n : ℕ} (hn3 : 3 ≤ n) (hn19 : n ≤ 19) :
    inducedPlanarExtremalNumber n (pathGraph 6) = 3 * n - 6 := by
  refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six hn3 _) ?_
  have hlo := le_inducedPlanarExtremalNumber_pathSix (n := n) (by omega)
  have heq : 50 * (n - 2) / 17 + 1 = 3 * n - 6 := by interval_cases n <;> decide
  rwa [heq] at hlo

/-- Equivalence reducing `SimpleGraph.InducedPathSixPlanarTuranConjecture` (`Conjecture \ref{P_6}`,
`main.tex:1248-1255`) to the upper bound for `20 ≤ n`. -/
theorem inducedPathSixPlanarTuranConjecture_iff_upper_bound :
    InducedPathSixPlanarTuranConjecture ↔
      ∀ n : ℕ, 20 ≤ n →
        inducedPlanarExtremalNumber n (pathGraph 6) ≤ 50 * (n - 2) / 17 + 1 := by
  rw [inducedPathSixPlanarTuranConjecture_iff]
  constructor
  · intro hconj n hn20
    have h := hconj n (by omega)
    have hnot : ¬ n ≤ 19 := by omega
    simp only [hnot, ↓reduceIte] at h
    exact h.le
  · intro hup n hn3
    by_cases hn19 : n ≤ 19
    · simp only [hn19, ↓reduceIte]
      exact inducedPlanarExtremalNumber_pathSix_of_le_nineteen hn3 hn19
    · simp only [hn19, ↓reduceIte]
      exact le_antisymm (hup n (by omega)) (le_inducedPlanarExtremalNumber_pathSix (by omega))

end P6ExtremalFamily

end Papers.arxiv_2604_25829
