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
public import Papers.arxiv_2604_25829.SuffConditions

import PaperLib.Computability.Complexity.PlanarThreeColoring.Templates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 $\Theta_k$ Remark and $68k + 36$ Construction for $C_{5,2}^{\mathrm{ind}}$

Formalizes the $\Theta_k$ ($k \ge 5$) remark and the $68k + 36$ planar $C_{5,2}^{\mathrm{ind}}$-free
construction from Section 5 (`main.tex:1244-1245`) under strictly
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):
* `triangulatedPentagonGraph_ncard_edgeSet` and `thetaGraph_ge_five_three_mul_sub_six` ($\Theta_k$
  for $k \ge 5$).
* The $68k + 36$ planar $C_{5,2}^{\mathrm{ind}}$-free family `c52ExtremalGraph k` (`192 * k + 96`
  edges), its $C_{5,2}^{\mathrm{ind}}$-freeness, straight-line drawing, and unconditional lower
  bounds (`le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp` and
  `le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp_mod_68`).

## Main declarations

* `triangulatedPentagonGraph_ncard_edgeSet`, `thetaGraph_ge_five_three_mul_sub_six`: edge count of
  $C_{5,2}$ and the $3n - 6$ result for $\Theta_k$ (`5 ≤ k`).
* `c52ExtremalGraph`, `c52ExtremalGraph_ncard_edgeSet`,
  `isInducedSubgraphFree_triangulatedPentagon_c52ExtremalGraph`,
  `isPlanarDrawing_c52ExtremalGraph`, `isTopologicallyPlanar_c52ExtremalGraph`: the recursive
  $68k + 36$ family and its planarity and $C_{5,2}^{\mathrm{ind}}$-freeness.
* `le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp`,
  `le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp_mod_68`: unconditional lower bounds on
  `inducedPlanarExtremalNumber (68 * k + 36) triangulatedPentagonGraph`.

## Formalization notes

Both prose conjectures in Section 1 (`main.tex:257`) and Section 5 (`main.tex:1245`) —
`Papers.arxiv_2604_25829.InducedPlanarTuranThreeMulSubSixConjecture` and
`Papers.arxiv_2604_25829.TriangulatedPentagonPlanarTuranConjecture` — are false. Their disproofs and
explicit counterexamples (`not_inducedPlanarTuranThreeMulSubSixConjecture`,
`not_triangulatedPentagonPlanarTuranConjecture`, and related results) live in
`ConjecturesDisproofs.lean`, while this module keeps the sound $\Theta_k$ remark and the
unconditional $68k + 36$ lower-bound construction.
-/

public section

open Complex Equiv SimpleGraph
open Computability (intPointToComplex intPointToComplex_injective intPointToComplex_re
  intPointToComplex_im vertexAvoidsOpenEdge not_mem_segment_Ioo_of_vertexAvoidsOpenEdge
  edgesDisjointOpenInteriors disjoint_segment_Ioo_of_edgesDisjointOpenInteriors
  segment_image_Ioo_symm)

namespace Papers.arxiv_2604_25829

section Conjectures

/-- Edge count of the triangulated pentagon $C_{5,2}$ (`main.tex:1245`). -/
theorem triangulatedPentagonGraph_ncard_edgeSet : triangulatedPentagonGraph.edgeSet.ncard = 7 := by
  classical
  rw [← triangulatedPentagonGraph.coe_edgeFinset, Set.ncard_coe_finset,
    triangulatedPentagonGraph_card_edgeFinset]

/-- For `5 ≤ k` and `3 ≤ n`, every member of $\Theta_k$ has induced planar Turán number `3 * n - 6`
(`main.tex:1245`). -/
theorem thetaGraph_ge_five_three_mul_sub_six {k n : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n)
    {W : Type*} {H : SimpleGraph W} (hH : IsThetaGraph k H) :
    inducedPlanarExtremalNumber n H = 3 * n - 6 :=
  inducedPlanarExtremalNumber_thetaGraph_ge_five hk hn hH

end Conjectures

section C52ShellConstruction

/-- Vertex alias for the 72-vertex shell replacing each $K_4$ block of `shell40Graph` with
$\overline{K}_2 + C_4$. -/
abbrev C52ShellVert : Type := Fin 68 ⊕ Fin 4

/-- Outer triangle `(q, r, s)` of octahedron block `b : Fin 16`. -/
def c52BlockTri (b : Fin 16) : C52ShellVert × C52ShellVert × C52ShellVert :=
  match b.1 with
  | 0 => (.inl 0, .inl 1, .inl 8) | 1 => (.inl 4, .inl 5, .inl 8)
  | 2 => (.inl 1, .inl 2, .inl 9) | 3 => (.inl 5, .inl 6, .inl 9)
  | 4 => (.inl 2, .inl 3, .inl 10) | 5 => (.inl 6, .inl 7, .inl 10)
  | 6 => (.inl 0, .inl 3, .inl 11) | 7 => (.inl 4, .inl 7, .inl 11)
  | 8 => (.inl 4, .inl 36, .inl 37) | 9 => (.inl 5, .inl 38, .inl 39)
  | 10 => (.inl 6, .inl 40, .inl 41) | 11 => (.inl 7, .inl 42, .inl 43)
  | 12 => (.inr 0, .inl 36, .inl 38) | 13 => (.inr 1, .inl 39, .inl 41)
  | 14 => (.inr 2, .inl 40, .inl 42) | _ => (.inr 3, .inl 37, .inl 43)

/-- Private triangle vertices `(t₀, t₁, t₂)` of octahedron block `b : Fin 16`. -/
def c52PrivVert (b : Fin 16) (t : Fin 3) : C52ShellVert :=
  if h : b.1 < 8 then .inl ⟨12 + 3 * b.1 + t.1, by omega⟩
  else .inl ⟨44 + 3 * (b.1 - 8) + t.1, by omega⟩

/-- Twelve directed edge pairs of $\overline{K}_2 + C_4$ on `{q, r, s, t₀, t₁, t₂}`. -/
def c52OctaPairs (q r s t₀ t₁ t₂ : C52ShellVert) : List (C52ShellVert × C52ShellVert) :=
  [(q, r), (r, s), (s, q), (t₀, t₁), (t₁, t₂), (t₂, t₀),
   (q, t₁), (q, t₂), (r, t₀), (r, t₂), (s, t₀), (s, t₁)]

/-- Directed edges of octahedron block `b : Fin 16` (`12` edges). -/
def c52BlockDirEdges (b : Fin 16) : List (C52ShellVert × C52ShellVert) :=
  let (q, r, s) := c52BlockTri b
  c52OctaPairs q r s (c52PrivVert b 0) (c52PrivVert b 1) (c52PrivVert b 2)

/-- Edge groups (`0..15` octahedron blocks, `16` inner 4-cycle) partitioning `c52ShellGraph`. -/
def c52ShellGroupEdges (g : Fin 17) : List (C52ShellVert × C52ShellVert) :=
  if h : g.1 < 16 then c52BlockDirEdges ⟨g.1, h⟩
  else [(.inr 0, .inr 1), (.inr 1, .inr 2), (.inr 2, .inr 3), (.inr 3, .inr 0)]

/-- Boolean adjacency predicate on `C52ShellVert`. -/
def c52ShellAdjB (u v : C52ShellVert) : Bool :=
  (List.finRange 17).any fun g ↦
    (c52ShellGroupEdges g).any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

private lemma c52ShellGroupEdges_irrefl :
    (List.finRange 17).all (fun g ↦ (c52ShellGroupEdges g).all fun p ↦ p.1 != p.2) = true := by
  decide

private lemma c52ShellAdjB_self (u : C52ShellVert) : c52ShellAdjB u u = false := by
  rw [Bool.eq_false_iff]; intro h
  simp only [c52ShellAdjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨g, hg, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
  · have hirr := List.all_eq_true.mp ((List.all_eq_true.mp c52ShellGroupEdges_irrefl) g hg) p hp
    simp only [bne_iff_ne, ne_eq] at hirr; exact hirr (h1.trans h2.symm)

/-- The 72-vertex building shell graph for the $C_{5,2}^{\mathrm{ind}}$-free family. -/
def c52ShellGraph : SimpleGraph C52ShellVert where
  Adj u v := c52ShellAdjB u v = true
  symm := ⟨fun _ _ h ↦ by simpa only [c52ShellAdjB, Bool.or_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp [c52ShellAdjB_self] at h⟩

instance instDecidableRelC52ShellGraphAdj : DecidableRel c52ShellGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (c52ShellAdjB u v = true))

private lemma c52ShellGraph_adj_iff (u v : C52ShellVert) :
    c52ShellGraph.Adj u v ↔
      ∃ g : Fin 17, (u, v) ∈ c52ShellGroupEdges g ∨ (v, u) ∈ c52ShellGroupEdges g := by
  change c52ShellAdjB u v = true ↔ _
  simp only [c52ShellAdjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨g, _, ⟨a, b⟩, hab, h⟩ ↦ ⟨g, h.elim (fun ⟨r1, r2⟩ ↦ Or.inl (r1 ▸ r2 ▸ hab))
      (fun ⟨r1, r2⟩ ↦ Or.inr (r1 ▸ r2 ▸ hab))⟩,
    fun ⟨g, h⟩ ↦ ⟨g, List.mem_finRange g, h.elim (fun hu ↦ ⟨(u, v), hu, Or.inl ⟨rfl, rfl⟩⟩)
      (fun hv ↦ ⟨(v, u), hv, Or.inr ⟨rfl, rfl⟩⟩)⟩⟩

/-- The 36-vertex base graph (`96` edges). -/
@[expose] def c52G0Graph : SimpleGraph (Fin 36) where
  Adj u v :=
    c52ShellGraph.Adj (.inl (Fin.castLE (by decide) u)) (.inl (Fin.castLE (by decide) v))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ c52ShellGraph.loopless.irrefl _ h⟩

instance instDecidableRelC52G0GraphAdj : DecidableRel c52G0Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (c52ShellGraph.Adj (.inl (Fin.castLE (by decide) u)) (.inl (Fin.castLE (by decide) v))))

@[simp] theorem c52G0Graph_adj (u v : Fin 36) :
    c52G0Graph.Adj u v ↔
      c52ShellGraph.Adj (.inl (Fin.castLE (by decide) u)) (.inl (Fin.castLE (by decide) v)) :=
  Iff.rfl

/-- Recursive vertex type `C52Vert k` of size `68 * k + 36`. -/
@[expose] def C52Vert : ℕ → Type | 0 => Fin 36 | k + 1 => Fin 68 ⊕ C52Vert k

instance instFintypeC52Vert (k : ℕ) : Fintype (C52Vert k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (Fin 36))
  | succ _ ih => let _ := ih; exact inferInstanceAs (Fintype (Fin 68 ⊕ C52Vert _))

instance instDecidableEqC52Vert (k : ℕ) : DecidableEq (C52Vert k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq (Fin 36))
  | succ _ ih => let _ := ih; exact inferInstanceAs (DecidableEq (Fin 68 ⊕ C52Vert _))

theorem card_c52Vert (k : ℕ) : Fintype.card (C52Vert k) = 68 * k + 36 := by
  induction k with
  | zero => change Fintype.card (Fin 36) = 36; simp
  | succ k ih =>
    change Fintype.card (Fin 68 ⊕ C52Vert k) = 68 * (k + 1) + 36
    rw [Fintype.card_sum, Fintype.card_fin, ih]; omega

theorem natCard_c52Vert (k : ℕ) : Nat.card (C52Vert k) = 68 * k + 36 := by
  rw [Nat.card_eq_fintype_card, card_c52Vert]

/-- The four outer corner vertices `{A, B, C, D}` of `C52Vert k`. -/
@[expose] def c52OuterCorner : (k : ℕ) → Fin 4 → C52Vert k
  | 0, j => Fin.castLE (by decide) j
  | _ + 1, j => .inl (Fin.castLE (by decide) j)

theorem c52OuterCorner_injective (k : ℕ) : Function.Injective (c52OuterCorner k) := by
  cases k with
  | zero => exact fun _ _ h ↦ Fin.castLE_injective (by decide) h
  | succ _ => exact fun _ _ h ↦ Fin.castLE_injective (by decide) (Sum.inl_injective h)

/-- Recursive $C_{5,2}^{\mathrm{ind}}$-free planar family `c52ExtremalGraph k` (`68 * k + 36`
vertices, `192 * k + 96` edges, `main.tex:1245`). -/
@[expose] def c52ExtremalGraph : (k : ℕ) → SimpleGraph (C52Vert k)
  | 0 => c52G0Graph
  | k + 1 =>
    { Adj := fun u v ↦ match u, v with
        | .inl u', .inl v' => c52ShellGraph.Adj (.inl u') (.inl v')
        | .inl u', .inr y =>
          ∃ j : Fin 4, y = c52OuterCorner k j ∧ c52ShellGraph.Adj (.inl u') (.inr j)
        | .inr x, .inl v' =>
          ∃ j : Fin 4, x = c52OuterCorner k j ∧ c52ShellGraph.Adj (.inr j) (.inl v')
        | .inr x, .inr y => (c52ExtremalGraph k).Adj x y
      symm := ⟨by
        rintro (u | x) (v | y) h
        · exact h.symm
        · rcases h with ⟨j, hy, ha⟩; exact ⟨j, hy, ha.symm⟩
        · rcases h with ⟨j, hx, ha⟩; exact ⟨j, hx, ha.symm⟩
        · exact h.symm⟩
      loopless := ⟨by
        rintro (u | x) h
        · exact c52ShellGraph.loopless.irrefl (.inl u) h
        · exact (c52ExtremalGraph k).loopless.irrefl x h⟩ }

@[simp] theorem c52ExtremalGraph_succ_adj_inl_inl (k : ℕ) (u v : Fin 68) :
    (c52ExtremalGraph (k + 1)).Adj (.inl u) (.inl v) ↔
      c52ShellGraph.Adj (.inl u) (.inl v) := Iff.rfl

@[simp] theorem c52ExtremalGraph_succ_adj_inl_inr (k : ℕ) (u : Fin 68) (y : C52Vert k) :
    (c52ExtremalGraph (k + 1)).Adj (.inl u) (.inr y) ↔
      ∃ j : Fin 4, y = c52OuterCorner k j ∧ c52ShellGraph.Adj (.inl u) (.inr j) := Iff.rfl

@[simp] theorem c52ExtremalGraph_succ_adj_inr_inl (k : ℕ) (x : C52Vert k) (v : Fin 68) :
    (c52ExtremalGraph (k + 1)).Adj (.inr x) (.inl v) ↔
      ∃ j : Fin 4, x = c52OuterCorner k j ∧ c52ShellGraph.Adj (.inr j) (.inl v) := Iff.rfl

@[simp] theorem c52ExtremalGraph_succ_adj_inr_inr (k : ℕ) (x y : C52Vert k) :
    (c52ExtremalGraph (k + 1)).Adj (.inr x) (.inr y) ↔
      (c52ExtremalGraph k).Adj x y := Iff.rfl

private lemma c52OuterCorner_adj_iff (k : ℕ) (i j : Fin 4) :
    (c52ExtremalGraph k).Adj (c52OuterCorner k i) (c52OuterCorner k j) ↔
      (cycleGraph 4).Adj i j := by
  cases k with
  | zero =>
    change c52G0Graph.Adj (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) ↔
      (cycleGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;> decide
  | succ k =>
    change c52ShellGraph.Adj (.inl (Fin.castLE (by decide) i))
        (.inl (Fin.castLE (by decide) j)) ↔ (cycleGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;> decide

/-- Induced subgraph embedding of `c52ShellGraph` into `c52ExtremalGraph (k + 1)`. -/
def c52ShellEmbedding (k : ℕ) : c52ShellGraph ↪g c52ExtremalGraph (k + 1) where
  toFun | .inl u => .inl u | .inr j => .inr (c52OuterCorner k j)
  inj' := by
    rintro (u | i) (v | j) h
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (c52OuterCorner_injective k (Sum.inr_injective h))
  map_rel_iff' := by
    rintro (u | i) (v | j)
    · exact c52ExtremalGraph_succ_adj_inl_inl k u v
    · change (c52ExtremalGraph (k + 1)).Adj (.inl u) (.inr (c52OuterCorner k j)) ↔ _
      rw [c52ExtremalGraph_succ_adj_inl_inr]
      exact ⟨fun ⟨j', hj', ha⟩ ↦ by rwa [c52OuterCorner_injective k hj'], fun h ↦ ⟨j, rfl, h⟩⟩
    · change (c52ExtremalGraph (k + 1)).Adj (.inr (c52OuterCorner k i)) (.inl v) ↔ _
      rw [c52ExtremalGraph_succ_adj_inr_inl]
      exact ⟨fun ⟨i', hi', ha⟩ ↦ by rwa [c52OuterCorner_injective k hi'], fun h ↦ ⟨i, rfl, h⟩⟩
    · change (c52ExtremalGraph (k + 1)).Adj (.inr (c52OuterCorner k i))
          (.inr (c52OuterCorner k j)) ↔ c52ShellGraph.Adj (.inr i) (.inr j)
      rw [c52ExtremalGraph_succ_adj_inr_inr, c52OuterCorner_adj_iff]
      fin_cases i <;> fin_cases j <;> decide

@[simp] theorem c52ShellEmbedding_inl (k : ℕ) (u : Fin 68) :
    c52ShellEmbedding k (.inl u) = .inl u := by
  unfold c52ShellEmbedding
  rfl

@[simp] theorem c52ShellEmbedding_inr (k : ℕ) (j : Fin 4) :
    c52ShellEmbedding k (.inr j) = .inr (c52OuterCorner k j) := by
  unfold c52ShellEmbedding
  rfl

private def allC52ShellVerts : List C52ShellVert :=
  (List.finRange 68).map Sum.inl ++ (List.finRange 4).map Sum.inr

private lemma mem_allC52ShellVerts (u : C52ShellVert) : u ∈ allC52ShellVerts := by
  rcases u with u | j
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

private def c52ShellNeighbors (v : C52ShellVert) : List C52ShellVert :=
  (List.finRange 17).flatMap fun g ↦
    (c52ShellGroupEdges g).filterMap fun (x, y) ↦
      if x == v then some y else if y == v then some x else none

private lemma mem_c52ShellNeighbors_iff (u v : C52ShellVert) :
    v ∈ c52ShellNeighbors u ↔ c52ShellGraph.Adj u v := by
  rw [c52ShellGraph_adj_iff, c52ShellNeighbors, List.mem_flatMap]
  refine ⟨fun ⟨g, _, hmem⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨g, List.mem_finRange g, ?_⟩⟩
  · rw [List.mem_filterMap] at hmem; rcases hmem with ⟨⟨x, y⟩, hxy, hres⟩
    rcases eq_or_ne x u with rfl | hxu
    · simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hres
      subst hres; exact ⟨g, Or.inl hxy⟩
    · rcases eq_or_ne y u with rfl | hyu
      · simp only [beq_iff_eq, hxu, ite_false, beq_self_eq_true, ite_true,
          Option.some.injEq] at hres; subst hres; exact ⟨g, Or.inr hxy⟩
      · simp [beq_iff_eq, hxu, hyu] at hres
  · rw [List.mem_filterMap]
    rcases hg with hu | hv
    · exact ⟨(u, v), hu, by simp⟩
    · exact ⟨(v, u), hv, by rcases eq_or_ne v u with rfl | hvu <;> simp [beq_iff_eq, *]⟩

end C52ShellConstruction

section EdgeCount

private def vertCode : C52ShellVert → ℕ | .inl u => u.1 | .inr j => 68 + j.1

private lemma vertCode_injective : Function.Injective vertCode := by
  rintro (u | i) (v | j) h <;> dsimp only [vertCode] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private lemma c52ShellNeighbors_nodup_check :
    (allC52ShellVerts.all fun v ↦ ((c52ShellNeighbors v).map vertCode).Nodup) = true := by decide

private lemma c52ShellNeighbors_nodup (v : C52ShellVert) : (c52ShellNeighbors v).Nodup :=
  List.Nodup.of_map vertCode
    (by simpa using (List.all_eq_true.mp c52ShellNeighbors_nodup_check) v (mem_allC52ShellVerts v))

private lemma nodup_filterMap_of_inj {α β : Type*} (f : α → Option β)
    (hinj : ∀ x y b, f x = some b → f y = some b → x = y) {l : List α} (hl : l.Nodup) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hl
    cases ha : f a with
    | none => simpa [ha] using ih hl.2
    | some b =>
      simp only [List.filterMap_cons, ha, List.nodup_cons, List.mem_filterMap]
      exact ⟨fun ⟨y, hy, hyb⟩ ↦ hl.1 (hinj a y b ha hyb ▸ hy), ih hl.2⟩

private lemma sum_fin_eq_list_sum {n : ℕ} (f : Fin n → ℕ) :
    ∑ u : Fin n, f u = ((List.finRange n).map f).sum := by
  rw [show (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset by ext x; simp,
    List.sum_toFinset _ (List.nodup_finRange n)]

private def g0NbrList (u : Fin 36) : List (Fin 36) :=
  (c52ShellNeighbors (.inl (Fin.castLE (by decide) u))).filterMap fun
    | .inl i => if h : i.1 < 36 then some ⟨i.1, h⟩ else none
    | .inr _ => none

private def s68NbrList (u : Fin 68) : List (Fin 68) :=
  (c52ShellNeighbors (.inl u)).filterMap fun | .inl i => some i | .inr _ => none

private def inrNbrList (j : Fin 4) : List (Fin 68) :=
  (c52ShellNeighbors (.inr j)).filterMap fun | .inl i => some i | .inr _ => none

private lemma c52G0_card_edgeFinset : c52G0Graph.edgeFinset.card = 96 := by
  classical
  have hsum := c52G0Graph.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : Fin 36, c52G0Graph.degree u = (g0NbrList u).length := fun u ↦ by
    have hnd : (g0NbrList u).Nodup := nodup_filterMap_of_inj _ (by
      rintro (a | _) (b | _) c ha hb <;> simp only [reduceCtorEq] at ha hb
      split_ifs at ha hb; simp only [Option.some.injEq] at ha hb
      subst ha; exact congrArg Sum.inl (Fin.ext (congrArg Fin.val hb).symm))
      (c52ShellNeighbors_nodup _)
    have hfin : c52G0Graph.neighborFinset u = (g0NbrList u).toFinset := by
      ext v; simp only [mem_neighborFinset, c52G0Graph_adj, List.mem_toFinset, g0NbrList,
        List.mem_filterMap, mem_c52ShellNeighbors_iff]
      refine ⟨fun h ↦ ⟨.inl (Fin.castLE (by decide) v), h, by simp [v.isLt]⟩, ?_⟩
      rintro ⟨a | _, ha, hm⟩
      · dsimp only at hm
        by_cases hlt : a.1 < 36
        · simp only [hlt, dite_true, Option.some.injEq] at hm
          have hv : v.1 = a.1 := (congrArg Fin.val hm).symm
          exact (show Fin.castLE (by decide) v = a from Fin.ext hv) ▸ ha
        · simp only [hlt, dite_false, reduceCtorEq] at hm
      · simp only [reduceCtorEq] at hm
    rw [← card_neighborFinset_eq_degree, hfin, List.toFinset_card_of_nodup hnd]
  have h192 : ((List.finRange 36).map fun u ↦ (g0NbrList u).length).sum = 192 := by decide
  simp_rw [hdeg, sum_fin_eq_list_sum, h192] at hsum; omega

private lemma c52Shell68_card_edgeFinset :
    (c52ShellGraph.comap (Sum.inl : Fin 68 → C52ShellVert)).edgeFinset.card = 176 := by
  classical
  have hsum :=
    (c52ShellGraph.comap (Sum.inl : Fin 68 → C52ShellVert)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : Fin 68, (c52ShellGraph.comap .inl).degree u = (s68NbrList u).length :=
    fun u ↦ by
    have hnd : (s68NbrList u).Nodup := nodup_filterMap_of_inj _ (by
      rintro (a | _) (b | _) c ha hb
      · simp only [Option.some.injEq] at ha hb
        exact congrArg Sum.inl (ha.trans hb.symm)
      · simp only [reduceCtorEq] at hb
      · simp only [reduceCtorEq] at ha
      · simp only [reduceCtorEq] at ha)
      (c52ShellNeighbors_nodup _)
    have hfin : (c52ShellGraph.comap .inl).neighborFinset u = (s68NbrList u).toFinset := by
      ext v; simp only [mem_neighborFinset, comap_adj,
        List.mem_toFinset, s68NbrList, List.mem_filterMap, mem_c52ShellNeighbors_iff]
      refine ⟨fun h ↦ ⟨.inl v, h, rfl⟩, fun ⟨x, hx, hm⟩ ↦ ?_⟩
      rcases x with a | _
      · simp only [Option.some.injEq] at hm
        exact hm ▸ hx
      · simp only [reduceCtorEq] at hm
    rw [← card_neighborFinset_eq_degree, hfin, List.toFinset_card_of_nodup hnd]
  have h352 : ((List.finRange 68).map fun u ↦ (s68NbrList u).length).sum = 352 := by decide
  simp_rw [hdeg, sum_fin_eq_list_sum, h352] at hsum; omega

private lemma c52Shell_cross_card :
    ((Finset.univ : Finset (Fin 68 × Fin 4)).filter
      fun p ↦ c52ShellGraph.Adj (.inl p.1) (.inr p.2)).card = 16 := by
  let g : Fin 4 → Finset (Fin 68 × Fin 4) := fun j ↦
    (inrNbrList j).toFinset.map ⟨fun u ↦ (u, j), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hpart : ((Finset.univ : Finset (Fin 68 × Fin 4)).filter
      fun p ↦ c52ShellGraph.Adj (.inl p.1) (.inr p.2)) = Finset.univ.biUnion g := by
    ext ⟨u, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, List.mem_toFinset, inrNbrList,
      List.mem_filterMap, mem_c52ShellNeighbors_iff, g]
    refine ⟨fun h ↦ ⟨j, u, ⟨.inl u, h.symm, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, _, ⟨x | _, hx, hm⟩, hp⟩
    · simp only [Option.some.injEq] at hm; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
      exact (hm ▸ hx).symm
    · simp only [reduceCtorEq] at hm
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) g := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun p hi hj ↦ by
      simp only [g, Finset.mem_map] at hi hj
      rcases hi with ⟨_, _, rfl⟩; rcases hj with ⟨_, _, heq⟩
      exact hij (Prod.ext_iff.mp heq).2.symm
  have hnd : ∀ j : Fin 4, (inrNbrList j).Nodup := fun j ↦ nodup_filterMap_of_inj _ (by
    rintro (a | _) (b | _) c ha hb
    · simp only [Option.some.injEq] at ha hb
      exact congrArg Sum.inl (ha.trans hb.symm)
    · simp only [reduceCtorEq] at hb
    · simp only [reduceCtorEq] at ha
    · simp only [reduceCtorEq] at ha)
    (c52ShellNeighbors_nodup _)
  rw [hpart, Finset.card_biUnion hdisj]
  dsimp only [g]
  simp_rw [Finset.card_map, List.toFinset_card_of_nodup (hnd _)]
  decide

private def c52Inl (k : ℕ) (u : Fin 68) : C52Vert (k + 1) := Sum.inl u

private def c52Inr (k : ℕ) (x : C52Vert k) : C52Vert (k + 1) := Sum.inr x

private lemma c52Inl_inj (k : ℕ) : Function.Injective (c52Inl k) := Sum.inl_injective

private lemma c52Inr_inj (k : ℕ) : Function.Injective (c52Inr k) := Sum.inr_injective

private lemma c52Inl_ne_inr {k : ℕ} {u : Fin 68} {x : C52Vert k} :
    c52Inl k u ≠ c52Inr k x := Sum.inl_ne_inr

private lemma c52Vert_succ_cases (k : ℕ) (a : C52Vert (k + 1)) :
    (∃ u : Fin 68, a = c52Inl k u) ∨ (∃ x : C52Vert k, a = c52Inr k x) := by
  change (∃ u : Fin 68, a = (Sum.inl u : Fin 68 ⊕ C52Vert k)) ∨
    (∃ x : C52Vert k, a = (Sum.inr x : Fin 68 ⊕ C52Vert k))
  rcases a with u | x
  · exact Or.inl ⟨u, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

private noncomputable def c52SuccF1 (k : ℕ) : Sym2 (Fin 68) ↪ Sym2 (C52Vert (k + 1)) :=
  ⟨Sym2.map (c52Inl k), Sym2.map.injective (c52Inl_inj k)⟩

private noncomputable def c52SuccF2 (k : ℕ) : Fin 68 × Fin 4 ↪ Sym2 (C52Vert (k + 1)) :=
  ⟨fun p ↦ s(c52Inl k p.1, c52Inr k (c52OuterCorner k p.2)), by
    rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (c52Inl_inj k h1) (c52OuterCorner_injective k (c52Inr_inj k h2))
    · exact absurd h1 c52Inl_ne_inr⟩

private noncomputable def c52SuccF3 (k : ℕ) : Sym2 (C52Vert k) ↪ Sym2 (C52Vert (k + 1)) :=
  ⟨Sym2.map (c52Inr k), Sym2.map.injective (c52Inr_inj k)⟩

private noncomputable def c52SuccS1 (k : ℕ) : Set (Sym2 (C52Vert (k + 1))) :=
  c52SuccF1 k '' (c52ShellGraph.comap (Sum.inl : Fin 68 → C52ShellVert)).edgeSet

private noncomputable def c52SuccS2 (k : ℕ) : Set (Sym2 (C52Vert (k + 1))) :=
  c52SuccF2 k '' {p : Fin 68 × Fin 4 | c52ShellGraph.Adj (.inl p.1) (.inr p.2)}

private noncomputable def c52SuccS3 (k : ℕ) : Set (Sym2 (C52Vert (k + 1))) :=
  c52SuccF3 k '' (c52ExtremalGraph k).edgeSet

private lemma mem_c52SuccS1 (k : ℕ) (a b : C52Vert (k + 1)) :
    s(a, b) ∈ c52SuccS1 k ↔
      ∃ u v : Fin 68, a = c52Inl k u ∧ b = c52Inl k v ∧ c52ShellGraph.Adj (.inl u) (.inl v) := by
  simp only [c52SuccS1, Set.mem_image, c52SuccF1, Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, hee⟩
    induction e using Sym2.ind with | _ u v =>
    change Sym2.map (c52Inl k) s(u, v) = s(a, b) at hee
    rw [Sym2.map_mk, Sym2.eq_iff] at hee
    exact hee.elim (fun ⟨h1, h2⟩ ↦ ⟨u, v, h1.symm, h2.symm, he⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨v, u, h2.symm, h1.symm, he.symm⟩)
  · rintro ⟨u, v, rfl, rfl, h⟩; exact ⟨s(u, v), h, rfl⟩

private lemma mem_c52SuccS2 (k : ℕ) (a b : C52Vert (k + 1)) :
    s(a, b) ∈ c52SuccS2 k ↔
      (∃ u j, a = c52Inl k u ∧ b = c52Inr k (c52OuterCorner k j) ∧
        c52ShellGraph.Adj (.inl u) (.inr j)) ∨
      (∃ u j, a = c52Inr k (c52OuterCorner k j) ∧ b = c52Inl k u ∧
        c52ShellGraph.Adj (.inl u) (.inr j)) := by
  simp only [c52SuccS2, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, j⟩, hp, hpe⟩
    change s(c52Inl k u, c52Inr k (c52OuterCorner k j)) = s(a, b) at hpe
    rw [Sym2.eq_iff] at hpe
    exact hpe.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨u, j, h1.symm, h2.symm, hp⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨u, j, h2.symm, h1.symm, hp⟩)
  · rintro (⟨u, j, rfl, rfl, h⟩ | ⟨u, j, rfl, rfl, h⟩)
    · exact ⟨(u, j), h, rfl⟩
    · exact ⟨(u, j), h, Sym2.eq_swap⟩

private lemma mem_c52SuccS3 (k : ℕ) (a b : C52Vert (k + 1)) :
    s(a, b) ∈ c52SuccS3 k ↔
      ∃ x y : C52Vert k, a = c52Inr k x ∧ b = c52Inr k y ∧ (c52ExtremalGraph k).Adj x y := by
  simp only [c52SuccS3, Set.mem_image, c52SuccF3, Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, hee⟩
    induction e using Sym2.ind with | _ x y =>
    change Sym2.map (c52Inr k) s(x, y) = s(a, b) at hee
    rw [Sym2.map_mk, Sym2.eq_iff] at hee
    exact hee.elim (fun ⟨h1, h2⟩ ↦ ⟨x, y, h1.symm, h2.symm, he⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨y, x, h2.symm, h1.symm, he.symm⟩)
  · rintro ⟨x, y, rfl, rfl, h⟩; exact ⟨s(x, y), h, rfl⟩

private lemma c52Succ_adj_inl_inr_iff (k : ℕ) (u : Fin 68) (y : C52Vert k) :
    (c52ExtremalGraph (k + 1)).Adj (c52Inl k u) (c52Inr k y) ↔
      ∃ j : Fin 4, y = c52OuterCorner k j ∧ c52ShellGraph.Adj (.inl u) (.inr j) := Iff.rfl

private lemma c52Succ_adj_inr_inl_iff (k : ℕ) (x : C52Vert k) (v : Fin 68) :
    (c52ExtremalGraph (k + 1)).Adj (c52Inr k x) (c52Inl k v) ↔
      ∃ j : Fin 4, x = c52OuterCorner k j ∧ c52ShellGraph.Adj (.inr j) (.inl v) := Iff.rfl

private lemma c52Succ_adj_iff_cases (k : ℕ) (a b : C52Vert (k + 1)) :
    (c52ExtremalGraph (k + 1)).Adj a b ↔
      s(a, b) ∈ c52SuccS1 k ∨ s(a, b) ∈ c52SuccS2 k ∨ s(a, b) ∈ c52SuccS3 k := by
  rw [mem_c52SuccS1, mem_c52SuccS2, mem_c52SuccS3]
  rcases c52Vert_succ_cases k a with ⟨u, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases c52Vert_succ_cases k b with ⟨v, rfl⟩ | ⟨y, rfl⟩
  · constructor
    · intro h; exact Or.inl ⟨u, v, rfl, rfl, h⟩
    · rintro (⟨_, _, h1, h2, h⟩ | (⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩) | ⟨_, _, h, _, _⟩)
      · exact c52Inl_inj k h1 ▸ c52Inl_inj k h2 ▸ h
      · exact absurd h c52Inl_ne_inr
      · exact absurd h c52Inl_ne_inr
      · exact absurd h c52Inl_ne_inr
  · constructor
    · intro h; rw [c52Succ_adj_inl_inr_iff] at h
      rcases h with ⟨j, rfl, hj⟩; exact Or.inr (Or.inl (Or.inl ⟨u, j, rfl, rfl, hj⟩))
    · rintro (⟨_, _, _, h, _⟩ | (⟨_, j, h1, h2, h⟩ | ⟨_, _, h, _, _⟩) | ⟨_, _, h, _, _⟩)
      · exact absurd h c52Inl_ne_inr.symm
      · exact c52Inl_inj k h1 ▸ c52Inr_inj k h2 ▸ ⟨j, rfl, h⟩
      · exact absurd h c52Inl_ne_inr
      · exact absurd h c52Inl_ne_inr
  · constructor
    · intro h; rw [c52Succ_adj_inr_inl_iff] at h
      rcases h with ⟨j, rfl, hj⟩; exact Or.inr (Or.inl (Or.inr ⟨v, j, rfl, rfl, hj.symm⟩))
    · rintro (⟨_, _, h, _, _⟩ | (⟨_, _, h, _, _⟩ | ⟨_, j, h1, h2, h⟩) | ⟨_, _, _, h, _⟩)
      · exact absurd h c52Inl_ne_inr.symm
      · exact absurd h c52Inl_ne_inr.symm
      · exact c52Inr_inj k h1 ▸ c52Inl_inj k h2 ▸ ⟨j, rfl, h.symm⟩
      · exact absurd h c52Inl_ne_inr
  · constructor
    · intro h; exact Or.inr (Or.inr ⟨x, y, rfl, rfl, h⟩)
    · rintro (⟨_, _, h, _, _⟩ | (⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩) | ⟨_, _, h1, h2, h⟩)
      · exact absurd h c52Inl_ne_inr.symm
      · exact absurd h c52Inl_ne_inr.symm
      · exact absurd h c52Inl_ne_inr.symm
      · exact c52Inr_inj k h1 ▸ c52Inr_inj k h2 ▸ h

private lemma card_c52SuccS1 (k : ℕ) : (c52SuccS1 k).ncard = 176 := by
  classical
  rw [c52SuccS1, Set.ncard_image_of_injective _ (c52SuccF1 k).injective,
    ← (c52ShellGraph.comap (Sum.inl : Fin 68 → C52ShellVert)).coe_edgeFinset,
    Set.ncard_coe_finset, c52Shell68_card_edgeFinset]

private lemma card_c52SuccS2 (k : ℕ) : (c52SuccS2 k).ncard = 16 := by
  rw [c52SuccS2, Set.ncard_image_of_injective _ (c52SuccF2 k).injective]
  have heq : {p : Fin 68 × Fin 4 | c52ShellGraph.Adj (.inl p.1) (.inr p.2)} =
      ↑((Finset.univ : Finset (Fin 68 × Fin 4)).filter
        fun p ↦ c52ShellGraph.Adj (.inl p.1) (.inr p.2)) := by
    ext p; simp
  rw [heq, Set.ncard_coe_finset, c52Shell_cross_card]

private lemma card_c52SuccS3 (k : ℕ) :
    (c52SuccS3 k).ncard = (c52ExtremalGraph k).edgeSet.ncard := by
  rw [c52SuccS3, Set.ncard_image_of_injective _ (c52SuccF3 k).injective]

private lemma forall_mem_c52SuccS1 {k : ℕ} {e : Sym2 (C52Vert (k + 1))} (h : e ∈ c52SuccS1 k) :
    ∀ z ∈ e, ∃ u : Fin 68, z = c52Inl k u := by
  simp only [c52SuccS1, Set.mem_image, c52SuccF1, Function.Embedding.coeFn_mk] at h
  rcases h with ⟨e₀, _, he₀⟩
  intro z hz
  rw [← he₀] at hz
  obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hz
  exact ⟨u, rfl⟩

private lemma exists_mem_c52SuccS2 {k : ℕ} {e : Sym2 (C52Vert (k + 1))} (h : e ∈ c52SuccS2 k) :
    (∃ u : Fin 68, c52Inl k u ∈ e) ∧ (∃ x : C52Vert k, c52Inr k x ∈ e) := by
  simp only [c52SuccS2, Set.mem_image] at h
  rcases h with ⟨⟨u, j⟩, _, hp⟩
  change s(c52Inl k u, c52Inr k (c52OuterCorner k j)) = e at hp
  rw [← hp]
  exact ⟨⟨u, Sym2.mem_mk_left _ _⟩, ⟨c52OuterCorner k j, Sym2.mem_mk_right _ _⟩⟩

private lemma forall_mem_c52SuccS3 {k : ℕ} {e : Sym2 (C52Vert (k + 1))} (h : e ∈ c52SuccS3 k) :
    ∀ z ∈ e, ∃ x : C52Vert k, z = c52Inr k x := by
  simp only [c52SuccS3, Set.mem_image, c52SuccF3, Function.Embedding.coeFn_mk] at h
  rcases h with ⟨e₀, _, he₀⟩
  intro z hz
  rw [← he₀] at hz
  obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hz
  exact ⟨x, rfl⟩

private lemma c52Succ_disjoint_12 (k : ℕ) : Disjoint (c52SuccS1 k) (c52SuccS2 k) := by
  rw [Set.disjoint_left]
  intro e h1 h2
  obtain ⟨x, hx⟩ := (exists_mem_c52SuccS2 h2).2
  obtain ⟨u, hu⟩ := forall_mem_c52SuccS1 h1 _ hx
  exact c52Inl_ne_inr hu.symm

private lemma c52Succ_disjoint_13 (k : ℕ) : Disjoint (c52SuccS1 k) (c52SuccS3 k) := by
  rw [Set.disjoint_left]
  intro e h1 h3
  simp only [c52SuccS1, Set.mem_image, c52SuccF1, Function.Embedding.coeFn_mk] at h1
  rcases h1 with ⟨e₀, _, he₀⟩
  induction e₀ using Sym2.ind with | _ a b =>
  have ha' : c52Inl k a ∈ e := he₀ ▸ Sym2.mem_map.mpr ⟨a, Sym2.mem_mk_left a b, rfl⟩
  obtain ⟨x, hx⟩ := forall_mem_c52SuccS3 h3 _ ha'
  exact c52Inl_ne_inr hx

private lemma c52Succ_disjoint_23 (k : ℕ) : Disjoint (c52SuccS2 k) (c52SuccS3 k) := by
  rw [Set.disjoint_left]
  intro e h2 h3
  obtain ⟨u, hu⟩ := (exists_mem_c52SuccS2 h2).1
  obtain ⟨x, hx⟩ := forall_mem_c52SuccS3 h3 _ hu
  exact c52Inl_ne_inr hx

private lemma c52Succ_disjoint_123 (k : ℕ) : Disjoint (c52SuccS1 k ∪ c52SuccS2 k) (c52SuccS3 k) :=
  disjoint_sup_left.mpr ⟨c52Succ_disjoint_13 k, c52Succ_disjoint_23 k⟩

private lemma c52Succ_edgeSet_eq (k : ℕ) :
    (c52ExtremalGraph (k + 1)).edgeSet = c52SuccS1 k ∪ c52SuccS2 k ∪ c52SuccS3 k := by
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeSet, Set.mem_union, or_assoc]
  exact c52Succ_adj_iff_cases k a b

private lemma c52ExtremalGraph_succ_ncard_edgeSet (k : ℕ) :
    (c52ExtremalGraph (k + 1)).edgeSet.ncard = 192 + (c52ExtremalGraph k).edgeSet.ncard := by
  rw [c52Succ_edgeSet_eq,
    Set.ncard_union_eq (c52Succ_disjoint_123 k) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq (c52Succ_disjoint_12 k) (Set.toFinite _) (Set.toFinite _),
    card_c52SuccS1, card_c52SuccS2, card_c52SuccS3]

/-- Exact edge count of `c52ExtremalGraph k`: `192 * k + 96` (`main.tex:1245`). -/
theorem c52ExtremalGraph_ncard_edgeSet (k : ℕ) :
    (c52ExtremalGraph k).edgeSet.ncard = 192 * k + 96 := by
  induction k with
  | zero =>
    change c52G0Graph.edgeSet.ncard = 96; classical
    rw [← c52G0Graph.coe_edgeFinset, Set.ncard_coe_finset, c52G0_card_edgeFinset]
  | succ k ih =>
    rw [c52ExtremalGraph_succ_ncard_edgeSet, ih]; omega

end EdgeCount

section C52Freeness

private lemma isInducedSubgraphFree_triangulatedPentagon_iff {V : Type*} {G : SimpleGraph V} :
    G.IsInducedSubgraphFree triangulatedPentagonGraph ↔
      ∀ v₀ v₁ v₂ v₃ v₄ : V,
        G.Adj v₀ v₁ → G.Adj v₀ v₂ → G.Adj v₀ v₃ → G.Adj v₀ v₄ →
        G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₃ v₄ →
        ¬ G.Adj v₁ v₃ → ¬ G.Adj v₁ v₄ → ¬ G.Adj v₂ v₄ →
        v₁ ≠ v₃ → v₁ ≠ v₄ → v₂ ≠ v₄ → False := by
  constructor
  · intro hfree v₀ v₁ v₂ v₃ v₄ e01 e02 e03 e04 e12 e23 e34 n13 n14 n24 ne13 ne14 ne24
    let toFun : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
    have hinj : Function.Injective toFun := by
      intro i j hij
      have h01 := e01.ne; have h02 := e02.ne; have h03 := e03.ne; have h04 := e04.ne
      have h12 := e12.ne; have h23 := e23.ne; have h34 := e34.ne
      fin_cases i <;> fin_cases j <;> simp only [toFun] at hij <;>
        first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
    have hadj : ∀ i j : Fin 5, G.Adj (toFun i) (toFun j) ↔ triangulatedPentagonGraph.Adj i j := by
      intro i j; fin_cases i <;> fin_cases j <;> dsimp [toFun]
      all_goals first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_true e01 (by decide) | exact iff_of_true e01.symm (by decide)
        | exact iff_of_true e02 (by decide) | exact iff_of_true e02.symm (by decide)
        | exact iff_of_true e03 (by decide) | exact iff_of_true e03.symm (by decide)
        | exact iff_of_true e04 (by decide) | exact iff_of_true e04.symm (by decide)
        | exact iff_of_true e12 (by decide) | exact iff_of_true e12.symm (by decide)
        | exact iff_of_true e23 (by decide) | exact iff_of_true e23.symm (by decide)
        | exact iff_of_true e34 (by decide) | exact iff_of_true e34.symm (by decide)
        | exact iff_of_false n13 (by decide) | exact iff_of_false (fun h ↦ n13 h.symm) (by decide)
        | exact iff_of_false n14 (by decide) | exact iff_of_false (fun h ↦ n14 h.symm) (by decide)
        | exact iff_of_false n24 (by decide) | exact iff_of_false (fun h ↦ n24 h.symm) (by decide)
    exact hfree ⟨⟨⟨toFun, hinj⟩, @hadj⟩⟩
  · intro hall ⟨f⟩
    exact hall (f 0) (f 1) (f 2) (f 3) (f 4)
      (f.map_adj_iff.mpr (by decide)) (f.map_adj_iff.mpr (by decide))
      (f.map_adj_iff.mpr (by decide)) (f.map_adj_iff.mpr (by decide))
      (f.map_adj_iff.mpr (by decide)) (f.map_adj_iff.mpr (by decide))
      (f.map_adj_iff.mpr (by decide))
      (fun h ↦ absurd (f.map_adj_iff.mp h) (by decide))
      (fun h ↦ absurd (f.map_adj_iff.mp h) (by decide))
      (fun h ↦ absurd (f.map_adj_iff.mp h) (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))

private lemma c52Shell_no_c52_check :
    (allC52ShellVerts.all fun v₀ ↦
      let n0 := c52ShellNeighbors v₀
      n0.all fun v₁ ↦
        let n1 := c52ShellNeighbors v₁
        (n0.filter (· ∈ n1)).all fun v₂ ↦
          let n2 := c52ShellNeighbors v₂
          (n0.filter fun w ↦ w ∈ n2 && w != v₁ && !(w ∈ n1)).all fun v₃ ↦
            let n3 := c52ShellNeighbors v₃
            (n0.filter fun w ↦ w ∈ n3 && w != v₁ && w != v₂ &&
              !(w ∈ n1) && !(w ∈ n2)).isEmpty) = true := by decide

private lemma c52ShellGraph_isInducedSubgraphFree_c52 :
    c52ShellGraph.IsInducedSubgraphFree triangulatedPentagonGraph := by
  rw [isInducedSubgraphFree_triangulatedPentagon_iff]
  intro v₀ v₁ v₂ v₃ v₄ e01 e02 e03 e04 e12 e23 e34 n13 n14 n24 ne13 ne14 ne24
  have h0 := (List.all_eq_true.mp c52Shell_no_c52_check) v₀ (mem_allC52ShellVerts v₀)
  have h1 := (List.all_eq_true.mp h0) v₁ ((mem_c52ShellNeighbors_iff v₀ v₁).mpr e01)
  have h2 := (List.all_eq_true.mp h1) v₂ (by
    simp only [List.mem_filter, decide_eq_true_eq, mem_c52ShellNeighbors_iff]; exact ⟨e02, e12⟩)
  have h3 := (List.all_eq_true.mp h2) v₃ (by
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true',
      decide_eq_false_iff_not, mem_c52ShellNeighbors_iff]
    exact ⟨e03, ⟨⟨e23, ne13.symm⟩, n13⟩⟩)
  rw [List.isEmpty_iff] at h3
  have hv4 : v₄ ∈ (c52ShellNeighbors v₀).filter (fun w ↦
      w ∈ c52ShellNeighbors v₃ && w != v₁ && w != v₂ &&
      !(w ∈ c52ShellNeighbors v₁) && !(w ∈ c52ShellNeighbors v₂)) := by
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true',
      decide_eq_false_iff_not, mem_c52ShellNeighbors_iff]
    exact ⟨e04, ⟨⟨⟨⟨e34, ne14.symm⟩, ne24.symm⟩, n14⟩, n24⟩⟩
  rw [h3] at hv4; exact List.not_mem_nil hv4

private lemma c52Shell_unique_inr_check :
    ((List.finRange 68).all fun u ↦
      let ns := c52ShellNeighbors (.inl u)
      (List.finRange 4).all fun j₁ ↦ (List.finRange 4).all fun j₂ ↦
        !(Sum.inr j₁ ∈ ns && Sum.inr j₂ ∈ ns && j₁ != j₂)) = true := by decide

private lemma c52Shell_unique_inr_neighbor {u : Fin 68} {j₁ j₂ : Fin 4}
    (h₁ : c52ShellGraph.Adj (.inl u) (.inr j₁)) (h₂ : c52ShellGraph.Adj (.inl u) (.inr j₂)) :
    j₁ = j₂ := by
  by_contra hne
  have h1 := (List.all_eq_true.mp c52Shell_unique_inr_check) u (List.mem_finRange u)
  have h2 := (List.all_eq_true.mp h1) j₁ (List.mem_finRange j₁)
  have h3 := (List.all_eq_true.mp h2) j₂ (List.mem_finRange j₂)
  simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
    decide_eq_false_iff_not, bne_eq_false_iff_eq, mem_c52ShellNeighbors_iff] at h3
  rcases h3 with (h | h) | h <;> first | exact h h₁ | exact h h₂ | exact hne h

/-- Every graph `c52ExtremalGraph k` is $C_{5,2}^{\mathrm{ind}}$-free (`main.tex:1245`). -/
theorem isInducedSubgraphFree_triangulatedPentagon_c52ExtremalGraph (k : ℕ) :
    (c52ExtremalGraph k).IsInducedSubgraphFree triangulatedPentagonGraph := by
  induction k with
  | zero =>
    let f : c52G0Graph ↪g c52ShellGraph :=
      { toFun := fun u ↦ .inl (Fin.castLE (by decide) u)
        inj' := fun _ _ h ↦ Fin.castLE_injective (by decide) (Sum.inl_injective h)
        map_rel_iff' := Iff.rfl }
    exact fun ⟨e⟩ ↦ c52ShellGraph_isInducedSubgraphFree_c52 ⟨e.trans f⟩
  | succ k ih =>
    let G := c52ExtremalGraph (k + 1)
    intro ⟨f⟩
    have h_shell : (∀ i : Fin 5, ∃ z : C52ShellVert, c52ShellEmbedding k z = f i) → False := by
      intro hall; choose g hg using hall
      exact c52ShellGraph_isInducedSubgraphFree_c52 ⟨⟨⟨g, fun i j hij ↦
        f.injective (by rw [← hg i, ← hg j, hij])⟩, fun {i j} ↦ by
        change c52ShellGraph.Adj (g i) (g j) ↔ triangulatedPentagonGraph.Adj i j
        rw [← (c52ShellEmbedding k).map_rel_iff, hg i, hg j]; exact f.map_adj_iff⟩⟩
    have h_gk : (∀ i : Fin 5, ∃ x : C52Vert k, f i = .inr x) → False := by
      intro hall; choose g hg using hall
      exact ih ⟨⟨⟨g, fun i j hij ↦ f.injective (by rw [hg i, hg j, hij])⟩, fun {i j} ↦ by
        change (c52ExtremalGraph k).Adj (g i) (g j) ↔ triangulatedPentagonGraph.Adj i j
        rw [← c52ExtremalGraph_succ_adj_inr_inr k, ← hg i, ← hg j]; exact f.map_adj_iff⟩⟩
    have h0_nb : ∀ i : Fin 5, i ≠ 0 → G.Adj (f 0) (f i) := fun i hi ↦
      f.map_adj_iff.mpr (by fin_cases i <;> simp_all [triangulatedPentagonGraph_adj])
    rcases hx0 : f 0 with u₀ | x₀
    · refine h_shell fun i ↦ ?_
      rcases eq_or_ne i 0 with rfl | hi
      · exact ⟨.inl u₀, hx0.symm⟩
      · have hadj := hx0 ▸ h0_nb i hi
        rcases hfi : f i with v | y
        · exact ⟨.inl v, rfl⟩
        · rw [hfi, c52ExtremalGraph_succ_adj_inl_inr] at hadj
          rcases hadj with ⟨j, rfl, _⟩; exact ⟨.inr j, rfl⟩
    · have hno_cross : ∀ {u : Fin 68} {y : C52Vert k},
          G.Adj (f 0) (.inl u) → G.Adj (f 0) (.inr y) → ¬ G.Adj (.inl u) (.inr y) := by
        intro u y h1 h2 h12
        rw [hx0, c52ExtremalGraph_succ_adj_inr_inl] at h1
        rw [hx0, c52ExtremalGraph_succ_adj_inr_inr] at h2
        rw [c52ExtremalGraph_succ_adj_inl_inr] at h12
        rcases h1 with ⟨j₁, rfl, hj₁⟩; rcases h12 with ⟨j₂, hj₂_eq, hj₂⟩
        obtain rfl := c52Shell_unique_inr_neighbor hj₁.symm hj₂
        rw [← hj₂_eq] at h2; exact (c52ExtremalGraph k).loopless.irrefl y h2
      have hstep : ∀ {a b : Fin 5}, a ≠ 0 → b ≠ 0 → (pathGraph 5).Adj a b →
          ((f a).isLeft ↔ (f b).isLeft) := by
        intro a b ha hb hab
        have hadj : G.Adj (f a) (f b) := f.map_adj_iff.mpr (by
          fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj])
        rcases ha_eq : f a with u | x <;> rcases hb_eq : f b with v | y <;> simp only [Sum.isLeft]
        · exact absurd (ha_eq ▸ hb_eq ▸ hadj) (hno_cross (ha_eq ▸ h0_nb a ha) (hb_eq ▸ h0_nb b hb))
        · exact absurd (hb_eq ▸ ha_eq ▸ hadj.symm)
            (hno_cross (hb_eq ▸ h0_nb b hb) (ha_eq ▸ h0_nb a ha))
      have h12 := hstep (by decide) (by decide) (by decide : (pathGraph 5).Adj 1 2)
      have h23 := hstep (by decide) (by decide) (by decide : (pathGraph 5).Adj 2 3)
      have h34 := hstep (by decide) (by decide) (by decide : (pathGraph 5).Adj 3 4)
      have hsame : ∀ i : Fin 5, i ≠ 0 → ((f i).isLeft ↔ (f 1).isLeft) := fun i hi ↦ by
        fin_cases i <;> simp_all
      rcases f1_eq : f 1 with u₁ | x₁
      · have h01 := h0_nb 1 (by decide); rw [hx0, f1_eq, c52ExtremalGraph_succ_adj_inr_inl] at h01
        rcases h01 with ⟨j₀, rfl, _⟩
        refine h_shell fun i ↦ ?_
        rcases eq_or_ne i 0 with rfl | hi
        · exact ⟨.inr j₀, hx0.symm⟩
        · have hl := (hsame i hi).mpr (by simp [f1_eq])
          rcases hfi : f i with u | y
          · exact ⟨.inl u, rfl⟩
          · simp [hfi] at hl
      · refine h_gk fun i ↦ ?_
        rcases eq_or_ne i 0 with rfl | hi
        · exact ⟨x₀, hx0⟩
        · have hl := (hsame i hi).mp
          rcases hfi : f i with u | y
          · simp [f1_eq, hfi] at hl
          · exact ⟨y, rfl⟩

end C52Freeness

section PlanarDrawing

/-- Explicit integer coordinates in `[-900, 900]^2` for `c52ShellGraph`. -/
def c52ShellPos : C52ShellVert → ℤ × ℤ
  | .inl u => match u.1 with
    | 0 => (-900, 900) | 1 => (900, 900) | 2 => (900, -900) | 3 => (-900, -900)
    | 4 => (-540, 540) | 5 => (540, 540) | 6 => (540, -540) | 7 => (-540, -540)
    | 8 => (0, 720) | 9 => (720, 0) | 10 => (0, -720) | 11 => (-720, 0)
    | 12 => (300, 820) | 13 => (-300, 820) | 14 => (0, 880) | 15 => (180, 620)
    | 16 => (-180, 620) | 17 => (0, 560) | 18 => (820, -300) | 19 => (820, 300)
    | 20 => (880, 0) | 21 => (620, -180) | 22 => (620, 180) | 23 => (560, 0)
    | 24 => (-300, -820) | 25 => (300, -820) | 26 => (0, -880) | 27 => (-180, -620)
    | 28 => (180, -620) | 29 => (0, -560) | 30 => (-820, -300) | 31 => (-820, 300)
    | 32 => (-880, 0) | 33 => (-620, -180) | 34 => (-620, 180) | 35 => (-560, 0)
    | 36 => (-108, 324) | 37 => (-324, 108) | 38 => (108, 324) | 39 => (324, 108)
    | 40 => (108, -324) | 41 => (324, -108) | 42 => (-108, -324) | 43 => (-324, -108)
    | 44 => (-252, 252) | 45 => (-396, 324) | 46 => (-324, 396) | 47 => (252, 252)
    | 48 => (396, 324) | 49 => (324, 396) | 50 => (252, -252) | 51 => (396, -324)
    | 52 => (324, -396) | 53 => (-252, -252) | 54 => (-396, -324) | 55 => (-324, -396)
    | 56 => (0, 308) | 57 => (36, 260) | 58 => (-36, 260) | 59 => (308, 0)
    | 60 => (260, -36) | 61 => (260, 36) | 62 => (0, -308) | 63 => (-36, -260)
    | 64 => (36, -260) | 65 => (-308, 0) | 66 => (-260, -36) | _ => (-260, 36)
  | .inr j => match j.1 with
    | 0 => (0, 180) | 1 => (180, 0) | 2 => (0, -180) | _ => (-180, 0)

private lemma c52ShellPos_inj_check :
    (allC52ShellVerts.all fun u ↦ allC52ShellVerts.all fun v ↦
      !(c52ShellPos u == c52ShellPos v && u != v)) = true := by decide

private lemma c52ShellPos_injective : Function.Injective c52ShellPos := by
  intro u v huv; by_contra hne
  have h1 := (List.all_eq_true.mp c52ShellPos_inj_check) u (mem_allC52ShellVerts u)
  have h2 := (List.all_eq_true.mp h1) v (mem_allC52ShellVerts v)
  simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false, beq_eq_false_iff_ne,
    bne_eq_false_iff_eq] at h2
  exact h2.elim (· huv) hne

private def canonEdge (u v : C52ShellVert) : ℕ × ℕ :=
  if vertCode u ≤ vertCode v then (vertCode u, vertCode v) else (vertCode v, vertCode u)

private lemma sym2_eq_iff_canonEdge_eq (u₁ v₁ u₂ v₂ : C52ShellVert) :
    s(u₁, v₁) = s(u₂, v₂) ↔ canonEdge u₁ v₁ = canonEdge u₂ v₂ := by
  have hmap : s(u₁, v₁) = s(u₂, v₂) ↔
      s(vertCode u₁, vertCode v₁) = s(vertCode u₂, vertCode v₂) :=
    ⟨fun h ↦ by simpa only [Sym2.map_mk] using congrArg (Sym2.map vertCode) h,
      fun h ↦ (Sym2.map.injective vertCode_injective) (by simpa only [Sym2.map_mk] using h)⟩
  rw [hmap]; simp only [Sym2.eq_iff, canonEdge]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private def canonLt (c₁ c₂ : ℕ × ℕ) : Bool :=
  decide (c₁.1 < c₂.1) || (c₁.1 == c₂.1 && decide (c₁.2 < c₂.2))

private lemma canonLt_or_symm {c₁ c₂ : ℕ × ℕ} (hne : c₁ ≠ c₂) :
    canonLt c₁ c₂ = true ∨ canonLt c₂ c₁ = true := by
  rcases c₁ with ⟨a₁, b₁⟩; rcases c₂ with ⟨a₂, b₂⟩
  simp only [canonLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hne' : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  omega

private def segGroup (g : Fin 17) : List ((ℕ × ℕ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (c52ShellGroupEdges g).map fun (u, v) ↦ (canonEdge u v, c52ShellPos u, c52ShellPos v)

private def avoidsGroup (g : Fin 17) : Bool :=
  (segGroup g).all fun s ↦ allC52ShellVerts.all fun w ↦
    vertexAvoidsOpenEdge s.2.1 s.2.2 (c52ShellPos w)

private lemma c52Shell_avoids_a :
    (List.finRange 9).all (fun i ↦ avoidsGroup ⟨i.1, by omega⟩) = true := by decide
private lemma c52Shell_avoids_b :
    (List.finRange 8).all (fun i ↦ avoidsGroup ⟨i.1 + 9, by omega⟩) = true := by decide

private lemma c52Shell_avoids_all (g : Fin 17) : avoidsGroup g = true := by
  by_cases hg : g.1 < 9
  · exact (List.all_eq_true.mp c52Shell_avoids_a) ⟨g.1, hg⟩ (List.mem_finRange _)
  · have h : (⟨g.1 - 9 + 9, by omega⟩ : Fin 17) = g := Fin.ext (by dsimp; omega)
    rw [← h]
    exact (List.all_eq_true.mp c52Shell_avoids_b) ⟨g.1 - 9, by omega⟩ (List.mem_finRange _)

private lemma c52Shell_vertex_notMem_Ioo {u v w : C52ShellVert} (h : c52ShellGraph.Adj u v) :
    intPointToComplex (c52ShellPos w) ∉
      _root_.Path.segment (intPointToComplex (c52ShellPos u))
          (intPointToComplex (c52ShellPos v)) '' Set.Ioo (0 : unitInterval) 1 := by
  have haux : ∀ {g : Fin 17} {a b : C52ShellVert}, (a, b) ∈ c52ShellGroupEdges g → a ≠ b →
      intPointToComplex (c52ShellPos w) ∉
        _root_.Path.segment (intPointToComplex (c52ShellPos a))
            (intPointToComplex (c52ShellPos b)) '' Set.Ioo (0 : unitInterval) 1 := by
    intro g a b hab hne'
    have h1 := List.all_eq_true.mp (c52Shell_avoids_all g) _ (List.mem_map_of_mem hab)
    exact not_mem_segment_Ioo_of_vertexAvoidsOpenEdge (c52ShellPos_injective.ne hne')
      (List.all_eq_true.mp h1 w (mem_allC52ShellVerts w))
  have hne := h.ne; rw [c52ShellGraph_adj_iff] at h
  rcases h with ⟨g, huv | hvu⟩
  · exact haux huv hne
  · rw [← segment_image_Ioo_symm]; exact haux hvu hne.symm

private def disjGroup (g₁ : Fin 17) : Bool :=
  (List.finRange 17).all fun g₂ ↦
    (segGroup g₁).all fun s₁ ↦ (segGroup g₂).all fun s₂ ↦
      !(canonLt s₁.1 s₂.1) || edgesDisjointOpenInteriors s₁.2.1 s₁.2.2 s₂.2.1 s₂.2.2

private lemma c52Shell_disj_a :
    (List.finRange 5).all (fun i ↦ disjGroup ⟨i.1, by omega⟩) = true := by decide
private lemma c52Shell_disj_b :
    (List.finRange 4).all (fun i ↦ disjGroup ⟨i.1 + 5, by omega⟩) = true := by decide
private lemma c52Shell_disj_c :
    (List.finRange 4).all (fun i ↦ disjGroup ⟨i.1 + 9, by omega⟩) = true := by decide
private lemma c52Shell_disj_d :
    (List.finRange 4).all (fun i ↦ disjGroup ⟨i.1 + 13, by omega⟩) = true := by decide

private lemma c52Shell_disj_all (g : Fin 17) : disjGroup g = true := by
  by_cases h1 : g.1 < 5
  · exact (List.all_eq_true.mp c52Shell_disj_a) ⟨g.1, h1⟩ (List.mem_finRange _)
  · by_cases h2 : g.1 < 9
    · have h : (⟨g.1 - 5 + 5, by omega⟩ : Fin 17) = g := Fin.ext (by dsimp; omega)
      rw [← h]
      exact (List.all_eq_true.mp c52Shell_disj_b) ⟨g.1 - 5, by omega⟩ (List.mem_finRange _)
    · by_cases h3 : g.1 < 13
      · have h : (⟨g.1 - 9 + 9, by omega⟩ : Fin 17) = g := Fin.ext (by dsimp; omega)
        rw [← h]
        exact (List.all_eq_true.mp c52Shell_disj_c) ⟨g.1 - 9, by omega⟩ (List.mem_finRange _)
      · have h : (⟨g.1 - 13 + 13, by omega⟩ : Fin 17) = g := Fin.ext (by dsimp; omega)
        rw [← h]
        exact (List.all_eq_true.mp c52Shell_disj_d) ⟨g.1 - 13, by omega⟩ (List.mem_finRange _)

private lemma c52Shell_edges_disjoint_Ioo {u₁ v₁ u₂ v₂ : C52ShellVert}
    (h₁ : c52ShellGraph.Adj u₁ v₁) (h₂ : c52ShellGraph.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint
      (_root_.Path.segment (intPointToComplex (c52ShellPos u₁))
          (intPointToComplex (c52ShellPos v₁)) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intPointToComplex (c52ShellPos u₂))
          (intPointToComplex (c52ShellPos v₂)) '' Set.Ioo (0 : unitInterval) 1) := by
  have hlt_aux : ∀ {g₁ g₂ : Fin 17} {a₁ b₁ a₂ b₂ : C52ShellVert},
      (a₁, b₁) ∈ c52ShellGroupEdges g₁ → (a₂, b₂) ∈ c52ShellGroupEdges g₂ → a₁ ≠ b₁ →
      canonLt (canonEdge a₁ b₁) (canonEdge a₂ b₂) = true →
      Disjoint
        (_root_.Path.segment (intPointToComplex (c52ShellPos a₁))
            (intPointToComplex (c52ShellPos b₁)) '' Set.Ioo (0 : unitInterval) 1)
        (_root_.Path.segment (intPointToComplex (c52ShellPos a₂))
            (intPointToComplex (c52ShellPos b₂)) '' Set.Ioo (0 : unitInterval) 1) := by
    intro g₁ g₂ a₁ b₁ a₂ b₂ ha1 ha2 hne1 hlt
    have hg := List.all_eq_true.mp (c52Shell_disj_all g₁) g₂ (List.mem_finRange _)
    have hdis := List.all_eq_true.mp (List.all_eq_true.mp hg _ (List.mem_map_of_mem ha1))
      _ (List.mem_map_of_mem ha2)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hdis
    exact disjoint_segment_Ioo_of_edgesDisjointOpenInteriors (c52ShellPos_injective.ne hne1)
      (hdis.resolve_left (by simp [hlt]))
  have haux : ∀ {g₁ g₂ : Fin 17} {a₁ b₁ a₂ b₂ : C52ShellVert},
      (a₁, b₁) ∈ c52ShellGroupEdges g₁ → (a₂, b₂) ∈ c52ShellGroupEdges g₂ →
      a₁ ≠ b₁ → a₂ ≠ b₂ → s(a₁, b₁) ≠ s(a₂, b₂) →
      Disjoint
        (_root_.Path.segment (intPointToComplex (c52ShellPos a₁))
            (intPointToComplex (c52ShellPos b₁)) '' Set.Ioo (0 : unitInterval) 1)
        (_root_.Path.segment (intPointToComplex (c52ShellPos a₂))
            (intPointToComplex (c52ShellPos b₂)) '' Set.Ioo (0 : unitInterval) 1) := by
    intro g₁ g₂ a₁ b₁ a₂ b₂ ha1 ha2 hne1 hne2 hne'
    rcases canonLt_or_symm (mt (sym2_eq_iff_canonEdge_eq a₁ b₁ a₂ b₂).mpr hne') with hlt | hlt
    · exact hlt_aux ha1 ha2 hne1 hlt
    · exact (hlt_aux ha2 ha1 hne2 hlt).symm
  have hne1 := h₁.ne; have hne2 := h₂.ne; rw [c52ShellGraph_adj_iff] at h₁ h₂
  rcases h₁ with ⟨g₁, h1 | h1⟩ <;> rcases h₂ with ⟨g₂, h2 | h2⟩
  · exact haux h1 h2 hne1 hne2 hne
  · rw [← segment_image_Ioo_symm (intPointToComplex (c52ShellPos u₂))
      (intPointToComplex (c52ShellPos v₂))]
    exact haux h1 h2 hne1 hne2.symm (by rwa [Sym2.eq_swap (a := v₂)])
  · rw [← segment_image_Ioo_symm (intPointToComplex (c52ShellPos u₁))
      (intPointToComplex (c52ShellPos v₁))]
    exact haux h1 h2 hne1.symm hne2 (by rwa [Sym2.eq_swap (a := v₁)])
  · rw [← segment_image_Ioo_symm (intPointToComplex (c52ShellPos u₁))
        (intPointToComplex (c52ShellPos v₁)),
      ← segment_image_Ioo_symm (intPointToComplex (c52ShellPos u₂))
        (intPointToComplex (c52ShellPos v₂))]
    exact haux h1 h2 hne1.symm hne2.symm (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)])

private def sepDirs : List (ℤ × ℤ) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

private lemma c52Shell68_pos_l1_gt_180 (u : Fin 68) :
    (180 : ℝ) < |((c52ShellPos (.inl u)).1 : ℝ)| + |((c52ShellPos (.inl u)).2 : ℝ)| ∧
      |((c52ShellPos (.inl u)).1 : ℝ)| ≤ 900 ∧ |((c52ShellPos (.inl u)).2 : ℝ)| ≤ 900 := by
  have hc : ((List.finRange 68).all fun u ↦ let p := c52ShellPos (.inl u)
      decide (180 < |p.1| + |p.2| ∧ |p.1| ≤ 900 ∧ |p.2| ≤ 900)) = true := by decide
  have h := (List.all_eq_true.mp hc) u (List.mem_finRange u)
  simp only [decide_eq_true_eq] at h; exact_mod_cast h

private lemma c52BlockDirEdges_sep_check :
    ((List.finRange 16).all fun b ↦ (c52BlockDirEdges b).all fun (u, v) ↦
      sepDirs.any fun (sx, sy) ↦
        decide (180 ≤ sx * (c52ShellPos u).1 + sy * (c52ShellPos u).2) &&
        decide (180 ≤ sx * (c52ShellPos v).1 + sy * (c52ShellPos v).2) &&
        decide (360 < (sx * (c52ShellPos u).1 + sy * (c52ShellPos u).2) +
          (sx * (c52ShellPos v).1 + sy * (c52ShellPos v).2))) = true := by decide

private lemma mem_c52BlockDirEdges_of_adj_inl {u v : C52ShellVert}
    (h : c52ShellGraph.Adj u v) (hor : (∃ a, u = .inl a) ∨ (∃ b, v = .inl b)) :
    ∃ b : Fin 16, (u, v) ∈ c52BlockDirEdges b ∨ (v, u) ∈ c52BlockDirEdges b := by
  rw [c52ShellGraph_adj_iff] at h; rcases h with ⟨g, hg⟩
  have hg16 : g.1 < 16 := by
    by_contra hnot; have h16 : g = 16 := Fin.ext (by omega)
    subst h16; simp only [c52ShellGroupEdges] at hg
    rcases hor with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp at hg
  refine ⟨⟨g.1, hg16⟩, ?_⟩; simpa only [c52ShellGroupEdges, hg16, ↓reduceDIte] using hg

private lemma c52Block_segment_Ioo_l1_gt_180 {b : Fin 16} {u v : C52ShellVert}
    (hmem : (u, v) ∈ c52BlockDirEdges b ∨ (v, u) ∈ c52BlockDirEdges b)
    {z : ℂ} (hz : z ∈ _root_.Path.segment (intPointToComplex (c52ShellPos u))
      (intPointToComplex (c52ShellPos v)) '' Set.Ioo (0 : unitInterval) 1) :
    180 < |z.re| + |z.im| := by
  have haux : ∀ {a c : C52ShellVert} {z' : ℂ}, (a, c) ∈ c52BlockDirEdges b →
      z' ∈ _root_.Path.segment (intPointToComplex (c52ShellPos a))
        (intPointToComplex (c52ShellPos c)) '' Set.Ioo (0 : unitInterval) 1 →
      180 < |z'.re| + |z'.im| := by
    intro a c z' hab ⟨t, ⟨ht0, ht1⟩, htz⟩
    have hchk := (List.all_eq_true.mp ((List.all_eq_true.mp c52BlockDirEdges_sep_check)
      b (List.mem_finRange b))) (a, c) hab
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.exists] at hchk
    rcases hchk with ⟨sx, sy, hsdir, ⟨ha180, hb180⟩, hsum360⟩
    have ⟨hsx, hsy⟩ : |sx| ≤ 1 ∧ |sy| ≤ 1 := by
      simp only [sepDirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsdir
      rcases hsdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have haR : (180 : ℝ) ≤ sx * (c52ShellPos a).1 + sy * (c52ShellPos a).2 := by
      exact_mod_cast ha180
    have hbR : (180 : ℝ) ≤ sx * (c52ShellPos c).1 + sy * (c52ShellPos c).2 := by
      exact_mod_cast hb180
    have hsumR : (360 : ℝ) < (sx * (c52ShellPos a).1 + sy * (c52ShellPos a).2) +
        (sx * (c52ShellPos c).1 + sy * (c52ShellPos c).2) := by exact_mod_cast hsum360
    have hlin : z' = (1 - (t : ℝ)) • intPointToComplex (c52ShellPos a) +
        (t : ℝ) • intPointToComplex (c52ShellPos c) := by
      rw [← htz, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hdot : (sx : ℝ) * z'.re + (sy : ℝ) * z'.im =
        (1 - (t : ℝ)) * (sx * (c52ShellPos a).1 + sy * (c52ShellPos a).2) +
        (t : ℝ) * (sx * (c52ShellPos c).1 + sy * (c52ShellPos c).2) := by
      rw [hlin]; simp; ring
    have ht0' : (0 : ℝ) < t := ht0; have ht1' : (0 : ℝ) < 1 - t := sub_pos.mpr ht1
    have hdot_gt : 180 < (sx : ℝ) * z'.re + (sy : ℝ) * z'.im := by
      rw [hdot]; by_cases hA : (180 : ℝ) < sx * (c52ShellPos a).1 + sy * (c52ShellPos a).2 <;>
        nlinarith
    have hmul : ∀ s x : ℝ, |s| ≤ 1 → s * x ≤ |x| := fun s x hs ↦
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
    linarith [hmul (sx : ℝ) z'.re (by exact_mod_cast hsx),
      hmul (sy : ℝ) z'.im (by exact_mod_cast hsy)]
  rcases hmem with h | h
  · exact haux h hz
  · rw [← segment_image_Ioo_symm] at hz; exact haux h hz

private noncomputable def shrinkMap (z : ℂ) : ℂ := ((1 - Complex.I) / 10 : ℂ) * z

private lemma shrinkMap_re_im (z : ℂ) :
    (shrinkMap z).re = (z.re + z.im) / 10 ∧ (shrinkMap z).im = (z.im - z.re) / 10 := by
  simp only [shrinkMap, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

private lemma shrinkMap_injective : Function.Injective shrinkMap :=
  mul_right_injective₀ fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero,
      Complex.zero_re] at hre
    norm_num at hre

private lemma shrinkMap_segment (a b : ℂ) (t : unitInterval) :
    _root_.Path.segment (shrinkMap a) (shrinkMap b) t = shrinkMap (_root_.Path.segment a b t) := by
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
    AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  simp only [shrinkMap, Complex.real_smul]; ring

private lemma shrinkMap_l1_le_180 {z : ℂ} (hre : |z.re| ≤ 900) (him : |z.im| ≤ 900) :
    |(shrinkMap z).re| + |(shrinkMap z).im| ≤ 180 := by
  obtain ⟨hr, hi⟩ := shrinkMap_re_im z
  rw [hr, hi, abs_div, abs_div, show |(10 : ℝ)| = 10 by norm_num]
  have hrx := abs_le.mp hre; have hiy := abs_le.mp him
  have h1 : |z.re + z.im| + |z.im - z.re| ≤ 1800 := by
    rcases abs_cases (z.re + z.im) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (z.im - z.re) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  linarith

private lemma segment_l1_le_180 {a b : ℂ} (ha : |a.re| + |a.im| ≤ 180)
    (hb : |b.re| + |b.im| ≤ 180) (t : unitInterval) :
    |(_root_.Path.segment a b t).re| + |(_root_.Path.segment a b t).im| ≤ 180 := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  have hre : ((1 - (t : ℝ)) • a + (t : ℝ) • b).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by simp
  have him : ((1 - (t : ℝ)) • a + (t : ℝ) • b).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by simp
  rw [hre, him]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h1 :
      |(1 - (t : ℝ)) * a.re + (t : ℝ) * b.re| ≤ (1 - (t : ℝ)) * |a.re| + (t : ℝ) * |b.re| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0])
  have h2 :
      |(1 - (t : ℝ)) * a.im + (t : ℝ) * b.im| ≤ (1 - (t : ℝ)) * |a.im| + (t : ℝ) * |b.im| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0])
  nlinarith

private lemma shrinkMap_corner (j : Fin 4) :
    shrinkMap (intPointToComplex (c52ShellPos (.inl (Fin.castLE (by decide) j)))) =
      intPointToComplex (c52ShellPos (.inr j)) := by
  fin_cases j <;>
  · apply Complex.ext
    · rw [(shrinkMap_re_im _).1, intPointToComplex_re, intPointToComplex_im, intPointToComplex_re]
      dsimp only [c52ShellPos, Fin.castLE]; norm_num
    · rw [(shrinkMap_re_im _).2, intPointToComplex_re, intPointToComplex_im, intPointToComplex_im]
      dsimp only [c52ShellPos, Fin.castLE]; norm_num

/-- Explicit recursive straight-line complex vertex placement for `c52ExtremalGraph k`. -/
noncomputable def c52PlanarVert : (k : ℕ) → C52Vert k → ℂ
  | 0, u => intPointToComplex (c52ShellPos (.inl (Fin.castLE (by decide) u)))
  | _ + 1, .inl u => intPointToComplex (c52ShellPos (.inl u))
  | k + 1, .inr x => shrinkMap (c52PlanarVert k x)

private lemma c52PlanarVert_box (k : ℕ) (u : C52Vert k) :
    |(c52PlanarVert k u).re| ≤ 900 ∧ |(c52PlanarVert k u).im| ≤ 900 := by
  induction k with
  | zero =>
    simpa [c52PlanarVert, intPointToComplex_re, intPointToComplex_im] using
      (c52Shell68_pos_l1_gt_180 (Fin.castLE (by decide) u)).2
  | succ k ih =>
    rcases u with u' | x
    · simpa [c52PlanarVert, intPointToComplex_re, intPointToComplex_im] using
        (c52Shell68_pos_l1_gt_180 u').2
    · obtain ⟨hx1, hx2⟩ := ih x
      have hl1 := shrinkMap_l1_le_180 hx1 hx2
      have ha1 := abs_nonneg (shrinkMap (c52PlanarVert k x)).re
      have ha2 := abs_nonneg (shrinkMap (c52PlanarVert k x)).im
      change |(shrinkMap (c52PlanarVert k x)).re| ≤ 900 ∧
        |(shrinkMap (c52PlanarVert k x)).im| ≤ 900
      constructor <;> linarith

private lemma c52PlanarVert_l1_inr (k : ℕ) (x : C52Vert k) :
    |(c52PlanarVert (k + 1) (.inr x)).re| + |(c52PlanarVert (k + 1) (.inr x)).im| ≤ 180 :=
  shrinkMap_l1_le_180 (c52PlanarVert_box k x).1 (c52PlanarVert_box k x).2

private lemma c52PlanarVert_inl_l1_gt_180 (k : ℕ) (u : Fin 68) :
    180 < |(c52PlanarVert (k + 1) (.inl u)).re| + |(c52PlanarVert (k + 1) (.inl u)).im| := by
  simpa [c52PlanarVert, intPointToComplex_re, intPointToComplex_im] using
    (c52Shell68_pos_l1_gt_180 u).1

private lemma c52PlanarVert_shellEmbedding (k : ℕ) (z : C52ShellVert) :
    c52PlanarVert (k + 1) (c52ShellEmbedding k z) = intPointToComplex (c52ShellPos z) := by
  rcases z with u | j
  · simp [c52ShellEmbedding_inl, c52PlanarVert]
  · simp only [c52ShellEmbedding_inr, c52PlanarVert]
    have hoc : c52PlanarVert k (c52OuterCorner k j) =
        intPointToComplex (c52ShellPos (.inl (Fin.castLE (by decide) j))) := by cases k <;> rfl
    rw [hoc, shrinkMap_corner]

private lemma c52ShellEmbedding_adj_to_shell {k : ℕ}
    {u v : Fin 68 ⊕ C52Vert k} (h : (c52ExtremalGraph (k + 1)).Adj u v)
    (hor : (∃ a, u = .inl a) ∨ (∃ b, v = .inl b)) : ∃ (u₀ v₀ : C52ShellVert) (b : Fin 16),
      c52ShellEmbedding k u₀ = u ∧ c52ShellEmbedding k v₀ = v ∧
      c52ShellGraph.Adj u₀ v₀ ∧
        ((u₀, v₀) ∈ c52BlockDirEdges b ∨ (v₀, u₀) ∈ c52BlockDirEdges b) := by
  rcases u with a | x <;> rcases v with b' | y
  · obtain ⟨blk, hblk⟩ := mem_c52BlockDirEdges_of_adj_inl h (Or.inl ⟨a, rfl⟩)
    exact ⟨.inl a, .inl b', blk, rfl, rfl, h, hblk⟩
  · simp only [c52ExtremalGraph_succ_adj_inl_inr] at h; rcases h with ⟨j, rfl, hadj⟩
    obtain ⟨blk, hblk⟩ := mem_c52BlockDirEdges_of_adj_inl hadj (Or.inl ⟨a, rfl⟩)
    exact ⟨.inl a, .inr j, blk, rfl, rfl, hadj, hblk⟩
  · simp only [c52ExtremalGraph_succ_adj_inr_inl] at h; rcases h with ⟨j, rfl, hadj⟩
    obtain ⟨blk, hblk⟩ := mem_c52BlockDirEdges_of_adj_inl hadj (Or.inr ⟨b', rfl⟩)
    exact ⟨.inr j, .inl b', blk, rfl, rfl, hadj, hblk⟩
  · exfalso; rcases hor with ⟨_, h1⟩ | ⟨_, h2⟩ <;> first | simp at h1 | simp at h2

/-- Explicit straight-line planar drawing in `ℂ` for `c52ExtremalGraph k`. -/
theorem isPlanarDrawing_c52ExtremalGraph (k : ℕ) :
    (c52ExtremalGraph k).IsPlanarDrawing (c52PlanarVert k)
      (fun u v _ ↦ _root_.Path.segment (c52PlanarVert k u) (c52PlanarVert k v)) := by
  induction k with
  | zero =>
    let f : c52G0Graph ↪g c52ShellGraph :=
      { toFun := fun u ↦ .inl (Fin.castLE (by decide) u)
        inj' := fun _ _ h ↦ Fin.castLE_injective (by decide) (Sum.inl_injective h)
        map_rel_iff' := Iff.rfl }
    have hν : Function.Injective (c52PlanarVert 0) := fun u v huv ↦
      f.injective (c52ShellPos_injective (intPointToComplex_injective huv))
    refine isPlanarDrawing_iff.mpr ⟨hν,
      fun u v h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne),
      fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
      fun u v h w ↦ c52Shell_vertex_notMem_Ioo (f.map_rel_iff.mpr h),
      fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ c52Shell_edges_disjoint_Ioo (f.map_rel_iff.mpr h₁)
        (f.map_rel_iff.mpr h₂) fun heq ↦ hne ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [f.injective h1, f.injective h2]
    · rw [f.injective h1, f.injective h2, Sym2.eq_swap]
  | succ k ih =>
    have hν : Function.Injective (c52PlanarVert (k + 1)) := by
      rintro (u | x) (v | y) huv
      · exact congrArg Sum.inl (Sum.inl_injective
          (c52ShellPos_injective (intPointToComplex_injective huv)))
      · exfalso; have hu := c52PlanarVert_inl_l1_gt_180 k u; have hy := c52PlanarVert_l1_inr k y
        change c52PlanarVert (k + 1) (.inl u) = c52PlanarVert (k + 1) (.inr y) at huv
        rw [huv] at hu; linarith
      · exfalso; have hv := c52PlanarVert_inl_l1_gt_180 k v; have hx := c52PlanarVert_l1_inr k x
        change c52PlanarVert (k + 1) (.inr x) = c52PlanarVert (k + 1) (.inl v) at huv
        rw [← huv] at hv; linarith
      · exact congrArg Sum.inr (ih.injective_vertex (shrinkMap_injective huv))
    refine isPlanarDrawing_iff.mpr ⟨hν,
      fun u v h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne),
      fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
    · intro u v h w
      have hshell : ∀ {a b : Fin 68 ⊕ C52Vert k}, (c52ExtremalGraph (k + 1)).Adj a b →
          ((∃ u', a = .inl u') ∨ (∃ v', b = .inl v')) → c52PlanarVert (k + 1) w ∉
            _root_.Path.segment (c52PlanarVert (k + 1) a)
              (c52PlanarVert (k + 1) b) '' Set.Ioo (0 : unitInterval) 1 := by
        intro a b hab hor
        obtain ⟨u₀, v₀, _, hu₀, hv₀, hadj, hblk⟩ := c52ShellEmbedding_adj_to_shell hab hor
        rcases w with c | z
        · have hw0 : c52ShellEmbedding k (.inl c) = .inl c := rfl
          rw [← hu₀, ← hv₀, ← hw0, c52PlanarVert_shellEmbedding,
            c52PlanarVert_shellEmbedding, c52PlanarVert_shellEmbedding]
          exact c52Shell_vertex_notMem_Ioo hadj
        · intro hmem
          rw [← hu₀, ← hv₀, c52PlanarVert_shellEmbedding, c52PlanarVert_shellEmbedding] at hmem
          linarith [c52Block_segment_Ioo_l1_gt_180 hblk hmem, c52PlanarVert_l1_inr k z]
      rcases u with a | x <;> rcases v with b | y
      · exact hshell h (Or.inl ⟨a, rfl⟩)
      · exact hshell h (Or.inl ⟨a, rfl⟩)
      · exact hshell h (Or.inr ⟨b, rfl⟩)
      · rcases w with c | z
        · rintro ⟨t, _, htz⟩
          have hle :=
            segment_l1_le_180 (c52PlanarVert_l1_inr k x) (c52PlanarVert_l1_inr k y) t
          have hgt := c52PlanarVert_inl_l1_gt_180 k c; rw [← htz] at hgt; linarith
        · rintro ⟨t, ht, htz⟩
          change _root_.Path.segment (shrinkMap (c52PlanarVert k x))
            (shrinkMap (c52PlanarVert k y)) t = shrinkMap (c52PlanarVert k z) at htz
          rw [shrinkMap_segment] at htz
          exact ih.vertex_notMem_image_Ioo h z ⟨t, ht, shrinkMap_injective htz⟩
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
      have hsplit : ∀ a b : Fin 68 ⊕ C52Vert k,
          ((∃ u, a = .inl u) ∨ (∃ v, b = .inl v)) ∨ ∃ x y, a = .inr x ∧ b = .inr y := by
        rintro (a | x) (b | y)
        exacts [Or.inl (Or.inl ⟨a, rfl⟩), Or.inl (Or.inl ⟨a, rfl⟩),
          Or.inl (Or.inr ⟨b, rfl⟩), Or.inr ⟨x, y, rfl, rfl⟩]
      have hsi : ∀ {a₁ b₁ : Fin 68 ⊕ C52Vert k} {x₂ y₂ : C52Vert k},
          (c52ExtremalGraph (k + 1)).Adj a₁ b₁ →
          ((∃ u, a₁ = .inl u) ∨ (∃ v, b₁ = .inl v)) →
          Disjoint (_root_.Path.segment (c52PlanarVert (k + 1) a₁)
              (c52PlanarVert (k + 1) b₁) '' Set.Ioo (0 : unitInterval) 1)
            (_root_.Path.segment (c52PlanarVert (k + 1) (.inr x₂))
              (c52PlanarVert (k + 1) (.inr y₂)) '' Set.Ioo (0 : unitInterval) 1) := by
        intro a₁ b₁ x₂ y₂ ha1 hor1
        obtain ⟨u₀, v₀, _, hu₀, hv₀, _, hblk⟩ := c52ShellEmbedding_adj_to_shell ha1 hor1
        refine Set.disjoint_left.mpr fun z hz1 ⟨t₂, _, htz2⟩ ↦ ?_
        rw [← hu₀, ← hv₀, c52PlanarVert_shellEmbedding, c52PlanarVert_shellEmbedding] at hz1
        have hgt := c52Block_segment_Ioo_l1_gt_180 hblk hz1
        have hle := segment_l1_le_180 (c52PlanarVert_l1_inr k x₂) (c52PlanarVert_l1_inr k y₂) t₂
        rw [htz2] at hle; linarith
      rcases hsplit u₁ v₁ with hor1 | ⟨x₁, y₁, rfl, rfl⟩ <;>
      rcases hsplit u₂ v₂ with hor2 | ⟨x₂, y₂, rfl, rfl⟩
      · obtain ⟨u₀, v₀, _, hu₀, hv₀, hadj1, _⟩ := c52ShellEmbedding_adj_to_shell h₁ hor1
        obtain ⟨u₀', v₀', _, hu₀', hv₀', hadj2, _⟩ := c52ShellEmbedding_adj_to_shell h₂ hor2
        have hne0 : s(u₀, v₀) ≠ s(u₀', v₀') := fun heq ↦ hne (by
          rcases Sym2.eq_iff.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · rw [hu₀.symm.trans ((congrArg (c52ShellEmbedding k) hA).trans hu₀'),
              hv₀.symm.trans ((congrArg (c52ShellEmbedding k) hB).trans hv₀')]
          · rw [hu₀.symm.trans ((congrArg (c52ShellEmbedding k) hA).trans hv₀'),
              hv₀.symm.trans ((congrArg (c52ShellEmbedding k) hB).trans hu₀'), Sym2.eq_swap])
        rw [← hu₀, ← hv₀, ← hu₀', ← hv₀', c52PlanarVert_shellEmbedding,
          c52PlanarVert_shellEmbedding, c52PlanarVert_shellEmbedding,
          c52PlanarVert_shellEmbedding]
        exact c52Shell_edges_disjoint_Ioo hadj1 hadj2 hne0
      · exact hsi h₁ hor1
      · exact (hsi h₂ hor2).symm
      · refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, htz1⟩ ⟨t₂, ht₂, htz2⟩ ↦ ?_
        change _root_.Path.segment (shrinkMap (c52PlanarVert k x₁))
          (shrinkMap (c52PlanarVert k y₁)) t₁ = z at htz1
        change _root_.Path.segment (shrinkMap (c52PlanarVert k x₂))
          (shrinkMap (c52PlanarVert k y₂)) t₂ = z at htz2
        rw [shrinkMap_segment] at htz1 htz2
        have hne' : s(x₁, y₁) ≠ s(x₂, y₂) := fun heq ↦ hne (by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [rfl, Sym2.eq_swap])
        exact Set.disjoint_left.mp (ih.disjoint_image_Ioo h₁ h₂ hne') ⟨t₁, ht₁, rfl⟩
          ⟨t₂, ht₂, shrinkMap_injective (htz2.trans htz1.symm)⟩

/-- Every graph `c52ExtremalGraph k` is topologically planar (`main.tex:1245`). -/
theorem isTopologicallyPlanar_c52ExtremalGraph (k : ℕ) :
    (c52ExtremalGraph k).IsTopologicallyPlanar :=
  (isPlanarDrawing_c52ExtremalGraph k).isTopologicallyPlanar

/-- Lower bound for `TriangulatedPentagonPlanarTuranConjecture` (`main.tex:1245`):
`192 * k + 96 ≤ inducedPlanarExtremalNumber (68 * k + 36) triangulatedPentagonGraph`. -/
theorem le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp (k : ℕ) :
    192 * k + 96 ≤ inducedPlanarExtremalNumber (68 * k + 36) triangulatedPentagonGraph :=
  le_inducedPlanarExtremalNumber_of_exists (natCard_c52Vert k)
    (isTopologicallyPlanar_c52ExtremalGraph k)
    (isInducedSubgraphFree_triangulatedPentagon_c52ExtremalGraph k)
    (c52ExtremalGraph_ncard_edgeSet k).ge

/-- Residue-class lower-bound formulation matching `main.tex:1245`: for `n % 68 = 36`,
`48 * (n - 2) ≤ 17 * inducedPlanarExtremalNumber n triangulatedPentagonGraph`. -/
theorem le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp_mod_68 {n : ℕ}
    (hmod : n % 68 = 36) :
    48 * (n - 2) ≤ 17 * inducedPlanarExtremalNumber n triangulatedPentagonGraph := by
  have hn_eq : n = 68 * (n / 68) + 36 := by have := Nat.div_add_mod n 68; omega
  have hsharp := le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp (n / 68)
  rw [← hn_eq] at hsharp; omega

end PlanarDrawing

end Papers.arxiv_2604_25829
