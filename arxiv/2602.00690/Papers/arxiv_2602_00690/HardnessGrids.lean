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

public import Papers.arxiv_2602_00690.HardnessCommon

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2602_00690.Equivalence
import Papers.arxiv_2602_00690.HardnessGridsNP
import Papers.arxiv_2602_00690.HardnessSCS

/-!
# `NP`-Completeness of Miniature Painting on 3-Color Grid Graphs (`arXiv:2602.00690v1`)

This module proves the 3-color grid case of Corollary 7 (`cor:painting_hardness`) of Rosenke and
Scheibner (`arXiv:2602.00690v1`): **Miniature Painting** restricted to grid graphs (induced
subgraphs of `ℤ × ℤ`) with at most `3` template colors is `NP`-complete.

The `NP`-hardness reduction tiles `(x.bound + 1)` concentric-square copies of each word of a
3-symbol no-repeat Shortest Common Supersequence instance (`HardnessSCS.noRepeatThreeSCS_npHard`)
side-by-side in a `(2L + 1) × (M (k + 1) (2L + 1))` rectangular grid, analyzed via `Equivalence`
(Theorem 6) and the Shell Flooding Lemma (`HardnessCommon.shell_subseq_of_flooding`,
`HardnessCommon.flooding_of_common_superseq`).

## Main results

* `npComplete_miniaturePainting_grids_threeColors`: **Corollary 7 (grids, 3 colors)** —
  **Miniature Painting** on grid graphs with at most `3` template colors is `NP`-complete.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section GridHardness

/-- Chebyshev distance from `(r, c)` to the tile center `(L, L)`. -/
private def chebDist (L r c : ℕ) : ℕ :=
  let dr := if decide (r ≤ L) then L - r else r - L
  let dc := if decide (c ≤ L) then L - c else c - L
  if decide (dr ≤ dc) then dc else dr

/-- Template color of cell `(r, c_loc)` in a concentric-square tile encoding `w`. -/
private def gridCellColor (L r c_loc : ℕ) (w : List ℕ) : ℕ :=
  let d := chebDist L r c_loc
  if decide (w.length ≤ d) then 2 else w.getD (w.length - 1 - d) 2

/-- Vertex list `0, ..., s * W - 1` of the `s × W` grid. -/
private def buildGridVerts (s W : ℕ) : List ℕ :=
  List.range (s * W)

/-- Horizontal and vertical edge list of the `s × W` grid. -/
private def buildGridEdges (s W : ℕ) : List (ℕ × ℕ) :=
  ((List.range s).flatMap fun r ↦
      (List.range (W - 1)).map fun c ↦ (r * W + c, r * W + c + 1)) ++
    ((List.range (s - 1)).flatMap fun r ↦
      (List.range W).map fun c ↦ (r * W + c, (r + 1) * W + c))

/-- Row-major template color list for the concentric-square tiled grid. -/
private def buildGridColors (L C : ℕ) (words : List (List ℕ)) : List ℕ :=
  (List.range (2 * L + 1)).flatMap fun r ↦
    words.flatMap fun w ↦
      (List.range C).flatMap fun _ ↦
        (List.range (2 * L + 1)).map fun c_loc ↦ gridCellColor L r c_loc w

/-- Concentric-square grid painting instance for a nonempty valid 3-symbol SCS instance. -/
private def buildGridPainting (x : NoRepeatThreeSCSInstance) : PaintingDecisionInstance :=
  let C := x.bound + 1
  let L := x.words.flatten.length
  let s := 2 * L + 1
  let W := x.words.length * C * s
  ⟨⟨⟨buildGridVerts s W, buildGridEdges s W⟩, buildGridColors L C x.words⟩, C⟩

/-- Polynomial-time reduction from `NoRepeatThreeSCSLang` to 3-color grid **Miniature Painting**. -/
private def scsToGridPainting (x : NoRepeatThreeSCSInstance) : PaintingDecisionInstance :=
  if !isValidNoRepeatThreeSCS x then ⟨⟨⟨[0], []⟩, [0]⟩, 0⟩
  else if x.words.isEmpty then ⟨⟨⟨[0], []⟩, [0]⟩, 1⟩
  else buildGridPainting x

private theorem computableInPolyTime_chebDist_comp {γ : Type} {enc : γ ↪ List Bool}
    {fL fr fc : γ → ℕ}
    (hL : ComputableInPolyTime fL enc encUnary)
    (hr : ComputableInPolyTime fr enc encUnary)
    (hc : ComputableInPolyTime fc enc encUnary) :
    ComputableInPolyTime (fun x ↦ chebDist (fL x) (fr x) (fc x)) enc encUnary := by
  unfold chebDist
  have hdr := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hr hL)
    (ComputableInPolyTime.unary_sub' hL hr) (ComputableInPolyTime.unary_sub' hr hL)
  have hdc := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc hL)
    (ComputableInPolyTime.unary_sub' hL hc) (ComputableInPolyTime.unary_sub' hc hL)
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hdr hdc) hdc hdr

private theorem computableInPolyTime_gridSide :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦ 2 * x.words.flatten.length + 1)
      encNoRepeatThreeSCS encUnary := by
  have hw := encNoRepeatThreeSCS_words_polyTime ComputableInPolyTime.id'
  have hL := (ComputableInPolyTime.length_list encUnary).comp
    ((ComputableInPolyTime.flatten encUnary).comp hw)
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hL)
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_gridWidth :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        x.words.length * (x.bound + 1) * (2 * x.words.flatten.length + 1))
      encNoRepeatThreeSCS encUnary := by
  have hw := encNoRepeatThreeSCS_words_polyTime ComputableInPolyTime.id'
  have hb := encNoRepeatThreeSCS_bound_polyTime ComputableInPolyTime.id'
  have hC := ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1)
  have hM := (ComputableInPolyTime.length_list encUnaryWord).comp hw
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hM hC)
    computableInPolyTime_gridSide

private theorem computableInPolyTime_buildGridVerts :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        let C := x.bound + 1
        let L := x.words.flatten.length
        let s := 2 * L + 1
        let W := x.words.length * C * s
        buildGridVerts s W)
      encNoRepeatThreeSCS (encList encNat) := by
  unfold buildGridVerts
  have hrng := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_mul' computableInPolyTime_gridSide computableInPolyTime_gridWidth)
  have hconv : ComputableInPolyTime (fun l : List ℕ ↦ l) (encList encUnary) (encList encNat) := by
    have h := ComputableInPolyTime.mapWithInput (encA := encUnary)
      (f := fun (_ : List ℕ) (a : ℕ) ↦ a)
      (ComputableInPolyTime.id' (encIn := encList encUnary))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encList encUnary) encUnary))
    simpa [List.map_id] using h
  exact hconv.comp hrng

private theorem computableInPolyTime_buildGridEdges :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        let C := x.bound + 1
        let L := x.words.flatten.length
        let s := 2 * L + 1
        let W := x.words.length * C * s
        buildGridEdges s W)
      encNoRepeatThreeSCS (encList (encPair encNat encNat)) := by
  unfold buildGridEdges
  have hs := computableInPolyTime_gridSide
  have hW := computableInPolyTime_gridWidth
  set e1 := encPair encNoRepeatThreeSCS encUnary
  set e2 := encPair e1 encUnary
  have hhoriz : ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        let s := 2 * x.words.flatten.length + 1
        let W := x.words.length * (x.bound + 1) * s
        (List.range s).flatMap fun r ↦
          (List.range (W - 1)).map fun c ↦ (r * W + c, r * W + c + 1))
      encNoRepeatThreeSCS (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hs) ?_
    have hx1 : ComputableInPolyTime (fun p : NoRepeatThreeSCSInstance × ℕ ↦ p.1)
        e1 encNoRepeatThreeSCS := ComputableInPolyTime.fst _ _
    have hW1 := hW.comp hx1
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub' hW1 (ComputableInPolyTime.const 1))) ?_
    have hp2 : ComputableInPolyTime (fun q : (NoRepeatThreeSCSInstance × ℕ) × ℕ ↦ q.1) e2 e1 :=
      ComputableInPolyTime.fst _ _
    have hW2 := hW1.comp hp2
    have hr2 : ComputableInPolyTime (fun q : (NoRepeatThreeSCSInstance × ℕ) × ℕ ↦ q.1.2)
        e2 encUnary := (ComputableInPolyTime.snd encNoRepeatThreeSCS encUnary).comp hp2
    have hc2 : ComputableInPolyTime (fun q : (NoRepeatThreeSCSInstance × ℕ) × ℕ ↦ q.2)
        e2 encUnary := ComputableInPolyTime.snd _ _
    have hu := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr2 hW2) hc2
    have hv := ComputableInPolyTime.unary_add' hu (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.pair (enc := encPair encNat encNat)
      (ComputableInPolyTime.unary_to_binary.comp hu)
      (ComputableInPolyTime.unary_to_binary.comp hv)
  have hvert : ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        let s := 2 * x.words.flatten.length + 1
        let W := x.words.length * (x.bound + 1) * s
        (List.range (s - 1)).flatMap fun r ↦
          (List.range W).map fun c ↦ (r * W + c, (r + 1) * W + c))
      encNoRepeatThreeSCS (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub' hs (ComputableInPolyTime.const 1))) ?_
    have hx1 : ComputableInPolyTime (fun p : NoRepeatThreeSCSInstance × ℕ ↦ p.1)
        e1 encNoRepeatThreeSCS := ComputableInPolyTime.fst _ _
    have hW1 := hW.comp hx1
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hW1) ?_
    have hp2 : ComputableInPolyTime (fun q : (NoRepeatThreeSCSInstance × ℕ) × ℕ ↦ q.1) e2 e1 :=
      ComputableInPolyTime.fst _ _
    have hW2 := hW1.comp hp2
    have hr2 : ComputableInPolyTime (fun q : (NoRepeatThreeSCSInstance × ℕ) × ℕ ↦ q.1.2)
        e2 encUnary := (ComputableInPolyTime.snd encNoRepeatThreeSCS encUnary).comp hp2
    have hc2 : ComputableInPolyTime (fun q : (NoRepeatThreeSCSInstance × ℕ) × ℕ ↦ q.2)
        e2 encUnary := ComputableInPolyTime.snd _ _
    have hu := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr2 hW2) hc2
    have hv := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' hr2 (ComputableInPolyTime.const 1)) hW2) hc2
    exact ComputableInPolyTime.pair (enc := encPair encNat encNat)
      (ComputableInPolyTime.unary_to_binary.comp hu)
      (ComputableInPolyTime.unary_to_binary.comp hv)
  exact ComputableInPolyTime.listAppend' hhoriz hvert

private theorem computableInPolyTime_buildGridColors :
    ComputableInPolyTime
      (fun x : NoRepeatThreeSCSInstance ↦
        buildGridColors x.words.flatten.length (x.bound + 1) x.words)
      encNoRepeatThreeSCS (encList encNat) := by
  unfold buildGridColors gridCellColor
  have hw := encNoRepeatThreeSCS_words_polyTime ComputableInPolyTime.id'
  have hb := encNoRepeatThreeSCS_bound_polyTime ComputableInPolyTime.id'
  have hC := ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1)
  have hL := (ComputableInPolyTime.length_list encUnary).comp
    ((ComputableInPolyTime.flatten encUnary).comp hw)
  have hs := computableInPolyTime_gridSide
  set e1 := encPair encNoRepeatThreeSCS encUnary
  set e2 := encPair e1 encUnaryWord
  set e3 := encPair e2 encUnary
  set e4 := encPair e3 encUnary
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hs) ?_
  have hx1 : ComputableInPolyTime (fun p : NoRepeatThreeSCSInstance × ℕ ↦ p.1)
      e1 encNoRepeatThreeSCS := ComputableInPolyTime.fst _ _
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnaryWord) (hw.comp hx1) ?_
  have hp2 : ComputableInPolyTime (fun q : (NoRepeatThreeSCSInstance × ℕ) × List ℕ ↦ q.1) e2 e1 :=
    ComputableInPolyTime.fst _ _
  have hx2 := hx1.comp hp2
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (hC.comp hx2)) ?_
  have hq3 : ComputableInPolyTime
      (fun u : ((NoRepeatThreeSCSInstance × ℕ) × List ℕ) × ℕ ↦ u.1) e3 e2 :=
    ComputableInPolyTime.fst _ _
  have hx3 := hx2.comp hq3
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (hs.comp hx3)) ?_
  have hu4 : ComputableInPolyTime
      (fun v : (((NoRepeatThreeSCSInstance × ℕ) × List ℕ) × ℕ) × ℕ ↦ v.1) e4 e3 :=
    ComputableInPolyTime.fst _ _
  have hq4 := hq3.comp hu4
  have hp4 := hp2.comp hq4
  have hx4 := hx1.comp hp4
  have hr4 : ComputableInPolyTime
      (fun v : (((NoRepeatThreeSCSInstance × ℕ) × List ℕ) × ℕ) × ℕ ↦ v.1.1.1.2) e4 encUnary :=
    (ComputableInPolyTime.snd encNoRepeatThreeSCS encUnary).comp hp4
  have hw4 : ComputableInPolyTime
      (fun v : (((NoRepeatThreeSCSInstance × ℕ) × List ℕ) × ℕ) × ℕ ↦ v.1.1.2) e4 encUnaryWord :=
    (ComputableInPolyTime.snd e1 encUnaryWord).comp hq4
  have hc4 : ComputableInPolyTime
      (fun v : (((NoRepeatThreeSCSInstance × ℕ) × List ℕ) × ℕ) × ℕ ↦ v.2) e4 encUnary :=
    ComputableInPolyTime.snd _ _
  have hd4 := computableInPolyTime_chebDist_comp (hL.comp hx4) hr4 hc4
  have hwlen4 := (ComputableInPolyTime.length_list encUnary).comp hw4
  have hidx4 := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' hwlen4 (ComputableInPolyTime.const 1)) hd4
  have hget4 : ComputableInPolyTime
      (fun v : (((NoRepeatThreeSCSInstance × ℕ) × List ℕ) × ℕ) × ℕ ↦
        v.1.1.2.getD (v.1.1.2.length - 1 - chebDist v.1.1.1.1.words.flatten.length v.1.1.1.2 v.2)
          2)
      e4 encUnary :=
    (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 2).comp
      (hw4.prod hidx4)
  have hcol_u := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hwlen4 hd4)
    (ComputableInPolyTime.const 2) hget4
  exact ComputableInPolyTime.unary_to_binary.comp hcol_u

private theorem computableInPolyTime_scsToGridPainting :
    ComputableInPolyTime scsToGridPainting encNoRepeatThreeSCS encPaintingDecisionInstance := by
  unfold scsToGridPainting
  have hval := ComputableInPolyTime.bool_not.comp computableInPolyTime_isValidNoRepeatThreeSCS
  have hemp : ComputableInPolyTime (fun x : NoRepeatThreeSCSInstance ↦ x.words.isEmpty)
      encNoRepeatThreeSCS encBool :=
    (ComputableInPolyTime.listIsEmpty' encUnaryWord).comp
      (encNoRepeatThreeSCS_words_polyTime ComputableInPolyTime.id')
  have hbuild : ComputableInPolyTime buildGridPainting encNoRepeatThreeSCS
      encPaintingDecisionInstance := by
    unfold buildGridPainting
    have hb := encNoRepeatThreeSCS_bound_polyTime ComputableInPolyTime.id'
    have hC := ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const 1)
    have hgraph := encGraph_mk_polyTime computableInPolyTime_buildGridVerts
      computableInPolyTime_buildGridEdges
    have hinst := encPaintingInstance_mk_polyTime hgraph computableInPolyTime_buildGridColors
    exact encPaintingDecisionInstance_mk_polyTime hinst
      (ComputableInPolyTime.unary_to_binary.comp hC)
  exact ComputableInPolyTime.ite' hval
    (ComputableInPolyTime.const (⟨⟨⟨[0], []⟩, [0]⟩, 0⟩ : PaintingDecisionInstance))
    (ComputableInPolyTime.ite' hemp
      (ComputableInPolyTime.const (⟨⟨⟨[0], []⟩, [0]⟩, 1⟩ : PaintingDecisionInstance))
      hbuild)

/-! ### Chebyshev-distance geometry helpers -/

private theorem chebDist_eq_max (L r c : ℕ) :
    chebDist L r c = max (if r ≤ L then L - r else r - L) (if c ≤ L then L - c else c - L) := by
  unfold chebDist
  dsimp only
  by_cases hr : r ≤ L <;> by_cases hc : c ≤ L <;>
    simp only [hr, hc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega

private theorem chebDist_step_le {L r₁ c₁ r₂ c₂ : ℕ}
    (hstep : (r₁ = r₂ ∧ (c₁ + 1 = c₂ ∨ c₂ + 1 = c₁)) ∨
      (c₁ = c₂ ∧ (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁))) :
    chebDist L r₂ c₂ ≤ chebDist L r₁ c₁ + 1 ∧ chebDist L r₁ c₁ ≤ chebDist L r₂ c₂ + 1 := by
  rw [chebDist_eq_max, chebDist_eq_max]
  rcases hstep with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> split_ifs <;> omega

private theorem chebDist_lt_imp_interior {L r c : ℕ} (hlt : chebDist L r c < L) :
    0 < r ∧ r < 2 * L ∧ 0 < c ∧ c < 2 * L := by
  rw [chebDist_eq_max] at hlt
  split_ifs at hlt <;> omega

private theorem chebDist_le_L {L r c : ℕ} (hr : r ≤ 2 * L) (hc : c ≤ 2 * L) :
    chebDist L r c ≤ L := by
  rw [chebDist_eq_max]
  split_ifs <;> omega

private theorem chebDist_border_top {L c : ℕ} (hc : c ≤ 2 * L) : chebDist L 0 c = L := by
  rw [chebDist_eq_max]
  split_ifs <;> omega

private theorem chebDist_border_bot {L c : ℕ} (hc : c ≤ 2 * L) : chebDist L (2 * L) c = L := by
  rw [chebDist_eq_max]
  split_ifs <;> omega

private theorem chebDist_border_left {L r : ℕ} (hr : r ≤ 2 * L) : chebDist L r 0 = L := by
  rw [chebDist_eq_max]
  split_ifs <;> omega

private theorem chebDist_border_right {L r : ℕ} (hr : r ≤ 2 * L) : chebDist L r (2 * L) = L := by
  rw [chebDist_eq_max]
  split_ifs <;> omega

private theorem chebDist_eq_L_iff {L r c : ℕ} (hr : r ≤ 2 * L) (hc : c ≤ 2 * L) :
    chebDist L r c = L ↔ r = 0 ∨ r = 2 * L ∨ c = 0 ∨ c = 2 * L := by
  rw [chebDist_eq_max]
  split_ifs <;> omega

private theorem exists_outer_step {L r c : ℕ} (hlt : chebDist L r c < L) :
    ∃ r' c' : ℕ, r' ≤ 2 * L ∧ c' ≤ 2 * L ∧
      ((r' = r ∧ (c' + 1 = c ∨ c + 1 = c')) ∨ (c' = c ∧ (r' + 1 = r ∨ r + 1 = r'))) ∧
      chebDist L r' c' = chebDist L r c + 1 := by
  have ⟨hr0, hr2, hc0, hc2⟩ := chebDist_lt_imp_interior hlt
  rw [chebDist_eq_max] at hlt
  by_cases hdr : (if c ≤ L then L - c else c - L) ≤ (if r ≤ L then L - r else r - L)
  · by_cases hrL : r ≤ L
    · refine ⟨r - 1, c, by omega, by omega, Or.inr ⟨rfl, Or.inl (by omega)⟩, ?_⟩
      rw [chebDist_eq_max, chebDist_eq_max]; split_ifs at hdr ⊢ <;> omega
    · refine ⟨r + 1, c, by omega, by omega, Or.inr ⟨rfl, Or.inr rfl⟩, ?_⟩
      rw [chebDist_eq_max, chebDist_eq_max]; split_ifs at hdr ⊢ <;> omega
  · by_cases hcL : c ≤ L
    · refine ⟨r, c - 1, by omega, by omega, Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
      rw [chebDist_eq_max, chebDist_eq_max]; split_ifs at hdr ⊢ <;> omega
    · refine ⟨r, c + 1, by omega, by omega, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
      rw [chebDist_eq_max, chebDist_eq_max]; split_ifs at hdr ⊢ <;> omega

private theorem getD_flatMap_const_len {α β : Type*} (l : List α) (f : α → List β)
    (k : ℕ) (hlen : ∀ a ∈ l, (f a).length = k) (d : β) (a b : ℕ)
    (ha : a < l.length) (hb : b < k) :
    (l.flatMap f).getD (a * k + b) d = (f (l[a]'ha)).getD b d := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    have hx : (f x).length = k := hlen x List.mem_cons_self
    cases a with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    | succ a' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (a' + 1) * k + b = k + (a' * k + b) by ring,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hx,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) a' (by simpa using ha)

private theorem length_le_flatten_grid {words : List (List ℕ)} {w : List ℕ} (hw : w ∈ words) :
    w.length ≤ words.flatten.length := by
  induction words with
  | nil => cases hw
  | cons a as ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hw with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem isGridGraph_singleton : IsGridGraph (⟨[0], []⟩ : Graph).induced := by
  refine isGridGraph_of_iso_gridGraph (m := 1) (n := 1) ⟨{
    toFun := fun _ ↦ (0, 0)
    invFun := fun _ ↦ ⟨0, List.mem_cons_self⟩
    left_inv := fun v ↦ Subtype.ext (List.mem_singleton.mp v.2).symm
    right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  }, ?_⟩
  intro u v
  simp only [gridGraph_adj]
  constructor
  · intro h
    rcases h with ⟨h1 | h1, _⟩ | ⟨h1 | h1, _⟩ <;> simp at h1
  · intro h
    rcases h.2 with h1 | h1 <;> cases h1

private theorem mem_scsToGridPainting_iff (x : NoRepeatThreeSCSInstance) :
    scsToGridPainting x ∈
        MiniaturePaintingLang (fun inst ↦ IsGridGraph inst.graph.induced ∧ AtMostThreeColors inst) ↔
      x ∈ NoRepeatThreeSCSLang := by
  unfold scsToGridPainting
  by_cases hval : isValidNoRepeatThreeSCS x = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwords_valid : ∀ w ∈ x.words, IsValidNoRepeatThreeWord w :=
      (isValidNoRepeatThreeSCS_eq_true_iff x).mp hval
    by_cases hemp : x.words.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : x.words = [] := List.isEmpty_iff.mp hemp
      rw [mem_miniaturePaintingLang_iff, mem_noRepeatThreeSCSLang_iff]
      constructor
      · intro _
        exact ⟨hwords_valid, [], Nat.zero_le _, by simp, fun w hw ↦ by rw [hnil] at hw; cases hw⟩
      · intro _
        refine ⟨⟨isGridGraph_singleton, ?_⟩, ?_⟩
        · rw [atMostThreeColors_iff_usedColorsSorted,
            ← List.toFinset_card_of_nodup (nodup_usedColorsSorted _)]
          have hsub : (usedColorsSorted ⟨⟨[0], []⟩, [0]⟩).toFinset ⊆ ({0} : Finset ℕ) := by
            intro c hc
            obtain ⟨v, rfl⟩ := (mem_usedColorsSorted_iff _ c).mp (List.mem_toFinset.mp hc)
            have hv0 : v = ⟨0, List.mem_cons_self⟩ := Subtype.ext (List.mem_singleton.mp v.2)
            rw [hv0]; decide
          exact (Finset.card_le_card hsub).trans (by decide)
        · refine canPaintInLe_iff.mpr ⟨[⟨Set.univ, 0⟩], isPaintingPlan_iff.mpr ⟨by simp, ?_, ?_⟩,
            le_rfl⟩
          · intro σ hσ
            rw [List.mem_singleton.mp hσ]
            have : Nonempty {v // v ∈ ({ vertices := [0], edges := [] } : Graph).vertices} :=
              ⟨⟨0, List.mem_cons_self⟩⟩
            refine isPaintingArea_univ ⟨fun u v ↦ ?_⟩
            have : u = v := Subtype.ext ((List.mem_singleton.mp u.2).trans
              (List.mem_singleton.mp v.2).symm)
            subst this; exact SimpleGraph.Reachable.refl _
          · funext v
            have hv0 : v = ⟨0, List.mem_cons_self⟩ := Subtype.ext (List.mem_singleton.mp v.2)
            rw [hv0, applyPlan_cons, applyPlan_nil, applyStroke_of_mem (Set.mem_univ _),
              totalPainting_apply]
            rfl
    · have hemp_f : x.words.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
      have hM_pos : 0 < x.words.length :=
        List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp hemp_f)
      set C := x.bound + 1
      set L := x.words.flatten.length
      set s := 2 * L + 1
      set M := x.words.length
      set W := M * C * s
      have hC_pos : 0 < C := Nat.succ_pos _
      have hs_pos : 0 < s := Nat.succ_pos _
      have hW_pos : 0 < W := Nat.mul_pos (Nat.mul_pos hM_pos hC_pos) hs_pos
      have hsW_pos : 0 < s * W := Nat.mul_pos hs_pos hW_pos
      set d := buildGridPainting x
      set inst := d.inst
      set G := inst.graph
      have hG_verts : G.vertices = List.range (s * W) := rfl
      have hndV : G.vertices.Nodup := by rw [hG_verts]; exact List.nodup_range
      have hdist : G.distinctVertices = List.range (s * W) := by
        rw [distinctVertices_eq_of_nodup G hndV, hG_verts]
      have hcell_mem : ∀ r < s, ∀ c < W, r * W + c ∈ G.vertices := by
        intro r hr c hc
        rw [hG_verts, List.mem_range]
        have := Nat.mul_le_mul_right W (Nat.lt_iff_add_one_le.mp hr)
        rw [Nat.add_mul, one_mul] at this
        omega
      let cell (r : ℕ) (hr : r < s) (c : ℕ) (hc : c < W) : {v // v ∈ G.vertices} :=
        ⟨r * W + c, hcell_mem r hr c hc⟩
      let anchor : {v // v ∈ G.vertices} := cell 0 hs_pos 0 hW_pos
      -- Explicit grid isomorphism `G.induced ≃g gridGraph s W`.
      have hmem_edge_iff : ∀ a b : ℕ, (a, b) ∈ G.edges ↔
          (∃ r < s, ∃ c < W - 1, a = r * W + c ∧ b = r * W + c + 1) ∨
          (∃ r < s - 1, ∃ c < W, a = r * W + c ∧ b = (r + 1) * W + c) := by
        intro a b
        change (a, b) ∈ buildGridEdges s W ↔ _
        unfold buildGridEdges
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
        constructor
        · rintro (⟨r, hr, c, hc, ha, hb⟩ | ⟨r, hr, c, hc, ha, hb⟩)
          · exact Or.inl ⟨r, hr, c, hc, ha.symm, hb.symm⟩
          · exact Or.inr ⟨r, hr, c, hc, ha.symm, hb.symm⟩
        · rintro (⟨r, hr, c, hc, rfl, rfl⟩ | ⟨r, hr, c, hc, rfl, rfl⟩)
          · exact Or.inl ⟨r, hr, c, hc, rfl, rfl⟩
          · exact Or.inr ⟨r, hr, c, hc, rfl, rfl⟩
      have hcoord : ∀ v : {w // w ∈ G.vertices},
          v.1 / W < s ∧ v.1 % W < W ∧ (v.1 / W) * W + v.1 % W = v.1 := by
        intro v
        have hlt : v.1 < s * W := List.mem_range.mp (hG_verts ▸ v.2)
        refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt), Nat.mod_lt _ hW_pos, ?_⟩
        rw [mul_comm]; exact Nat.div_add_mod v.1 W
      have hcell_div : ∀ r c, c < W → (r * W + c) / W = r := fun r c hc ↦ by
        rw [mul_comm r W, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hc, add_zero]
      have hcell_mod : ∀ r c, c < W → (r * W + c) % W = c := fun r c hc ↦ by
        rw [mul_comm r W, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hdiv_s : ∀ q c, c < s → (q * s + c) / s = q := fun q c hc ↦ by
        rw [mul_comm q s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hc, add_zero]
      have hmod_s : ∀ q c, c < s → (q * s + c) % s = c := fun q c hc ↦ by
        rw [mul_comm q s, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hdiv_C : ∀ i t, t < C → (i * C + t) / C = i := fun i t ht ↦ by
        rw [mul_comm i C, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt ht, add_zero]
      have hadj_iff : ∀ u v : {w // w ∈ G.vertices},
          G.induced.Adj u v ↔
            ((u.1 / W = v.1 / W ∧ (u.1 % W + 1 = v.1 % W ∨ v.1 % W + 1 = u.1 % W)) ∨
             (u.1 % W = v.1 % W ∧ (u.1 / W + 1 = v.1 / W ∨ v.1 / W + 1 = u.1 / W))) := by
        intro u v
        have ⟨hur, huc, huEq⟩ := hcoord u
        have ⟨hvr, hvc, hvEq⟩ := hcoord v
        constructor
        · intro hadj
          rcases hadj.2 with huv | hvu
          · rcases (hmem_edge_iff u.1 v.1).mp huv with
              ⟨r, hr, c, hc, hu', hv'⟩ | ⟨r, hr, c, hc, hu', hv'⟩
            · rw [hu', hv', hcell_div r c (by omega), hcell_mod r c (by omega),
                show r * W + c + 1 = r * W + (c + 1) by omega,
                hcell_div r (c + 1) (by omega), hcell_mod r (c + 1) (by omega)]
              exact Or.inl ⟨rfl, Or.inl rfl⟩
            · rw [hu', hv', hcell_div r c hc, hcell_mod r c hc,
                hcell_div (r + 1) c hc, hcell_mod (r + 1) c hc]
              exact Or.inr ⟨rfl, Or.inl rfl⟩
          · rcases (hmem_edge_iff v.1 u.1).mp hvu with
              ⟨r, hr, c, hc, hv', hu'⟩ | ⟨r, hr, c, hc, hv', hu'⟩
            · rw [hu', hv', hcell_div r c (by omega), hcell_mod r c (by omega),
                show r * W + c + 1 = r * W + (c + 1) by omega,
                hcell_div r (c + 1) (by omega), hcell_mod r (c + 1) (by omega)]
              exact Or.inl ⟨rfl, Or.inr rfl⟩
            · rw [hu', hv', hcell_div r c hc, hcell_mod r c hc,
                hcell_div (r + 1) c hc, hcell_mod (r + 1) c hc]
              exact Or.inr ⟨rfl, Or.inr rfl⟩
        · intro h
          refine ⟨fun hEq ↦ by dsimp at hEq; rw [hEq] at h; omega, ?_⟩
          rcases h with ⟨hrEq, hc1 | hc2⟩ | ⟨hcEq, hr1 | hr2⟩
          · left
            exact (hmem_edge_iff u.1 v.1).mpr
              (Or.inl ⟨u.1 / W, hur, u.1 % W, by omega, huEq.symm,
                by rw [← hvEq, ← hrEq, ← hc1]; omega⟩)
          · right
            exact (hmem_edge_iff v.1 u.1).mpr
              (Or.inl ⟨v.1 / W, hvr, v.1 % W, by omega, hvEq.symm,
                by rw [← huEq, hrEq, ← hc2]; omega⟩)
          · left
            exact (hmem_edge_iff u.1 v.1).mpr
              (Or.inr ⟨u.1 / W, by omega, u.1 % W, huc, huEq.symm, by rw [← hvEq, ← hcEq, ← hr1]⟩)
          · right
            exact (hmem_edge_iff v.1 u.1).mpr
              (Or.inr ⟨v.1 / W, by omega, v.1 % W, hvc, hvEq.symm, by rw [← huEq, hcEq, ← hr2]⟩)
      have hgrid : IsGridGraph G.induced := by
        refine isGridGraph_of_iso_gridGraph (m := s) (n := W) ⟨{
          toFun := fun v ↦ (⟨v.1 / W, (hcoord v).1⟩, ⟨v.1 % W, (hcoord v).2.1⟩)
          invFun := fun p ↦ cell p.1.1 p.1.2 p.2.1 p.2.2
          left_inv := fun v ↦ Subtype.ext (hcoord v).2.2
          right_inv := fun p ↦ Prod.ext (Fin.ext (hcell_div p.1.1 p.2.1 p.2.2))
            (Fin.ext (hcell_mod p.1.1 p.2.1 p.2.2))
        }, ?_⟩
        intro u v
        rw [gridGraph_adj, hadj_iff u v]
        simp only [Fin.ext_iff]
        tauto
      have hconn : G.induced.Connected := by
        have : Nonempty {v // v ∈ G.vertices} := ⟨anchor⟩
        have hreach_row0 : ∀ (c : ℕ) (hc : c < W),
            G.induced.Reachable anchor (cell 0 hs_pos c hc) := by
          intro c
          induction c with
          | zero => intro _; exact SimpleGraph.Reachable.refl _
          | succ c' ih =>
            intro hc
            have hstep :
                G.induced.Adj (cell 0 hs_pos c' (by omega)) (cell 0 hs_pos (c' + 1) hc) := by
              rw [hadj_iff]
              dsimp only [cell]
              rw [hcell_div 0 c' (by omega), hcell_mod 0 c' (by omega),
                hcell_div 0 (c' + 1) hc, hcell_mod 0 (c' + 1) hc]
              exact Or.inl ⟨rfl, Or.inl rfl⟩
            exact (ih (by omega)).trans hstep.reachable
        have hreach_col : ∀ (c : ℕ) (hc : c < W) (r : ℕ) (hr : r < s),
            G.induced.Reachable (cell 0 hs_pos c hc) (cell r hr c hc) := by
          intro c hc r
          induction r with
          | zero => intro _; exact SimpleGraph.Reachable.refl _
          | succ r' ih =>
            intro hr
            have hstep : G.induced.Adj (cell r' (by omega) c hc) (cell (r' + 1) hr c hc) := by
              rw [hadj_iff]
              dsimp only [cell]
              rw [hcell_div r' c hc, hcell_mod r' c hc,
                hcell_div (r' + 1) c hc, hcell_mod (r' + 1) c hc]
              exact Or.inr ⟨rfl, Or.inl rfl⟩
            exact (ih (by omega)).trans hstep.reachable
        refine ⟨fun u v ↦ ?_⟩
        have hu : G.induced.Reachable anchor u := by
          have ⟨hur, huc, huEq⟩ := hcoord u
          have : u = cell (u.1 / W) hur (u.1 % W) huc := Subtype.ext huEq.symm
          rw [this]; exact (hreach_row0 _ huc).trans (hreach_col _ huc _ hur)
        have hv : G.induced.Reachable anchor v := by
          have ⟨hvr, hvc, hvEq⟩ := hcoord v
          have : v = cell (v.1 / W) hvr (v.1 % W) hvc := Subtype.ext hvEq.symm
          rw [this]; exact (hreach_row0 _ hvc).trans (hreach_col _ hvc _ hvr)
        exact hu.symm.trans hv
      -- Template color on every cell `(r, (i * C + t) * s + c_loc)`.
      have htmpl_cell : ∀ (r : ℕ) (hr : r < s) (i : ℕ) (hi : i < M) (t : ℕ) (ht : t < C)
          (c_loc : ℕ) (hcl : c_loc < s),
          have hcW : (i * C + t) * s + c_loc < W := by
            have h1 : i * C + t < M * C := by
              have := Nat.mul_le_mul_right C (Nat.lt_iff_add_one_le.mp hi)
              rw [Nat.add_mul, one_mul] at this; omega
            have h2 := Nat.mul_le_mul_right s (Nat.lt_iff_add_one_le.mp h1)
            rw [Nat.add_mul, one_mul] at h2; omega
          inst.template (cell r hr ((i * C + t) * s + c_loc) hcW) =
            gridCellColor L r c_loc (x.words[i]'hi) := by
        intro r hr i hi t ht c_loc hcl hcW
        change (buildGridColors L C x.words).getD
          (G.distinctVertices.idxOf (r * W + ((i * C + t) * s + c_loc))) 0 = _
        have hlt_sW : r * W + ((i * C + t) * s + c_loc) < s * W :=
          List.mem_range.mp (hG_verts ▸ (cell r hr _ hcW).2)
        have hidx : G.distinctVertices.idxOf (r * W + ((i * C + t) * s + c_loc)) =
            r * W + ((i * C + t) * s + c_loc) := by
          rw [hdist]
          have hlt' : r * W + ((i * C + t) * s + c_loc) < (List.range (s * W)).length := by
            rw [List.length_range]; exact hlt_sW
          have hget := List.Nodup.idxOf_getElem List.nodup_range
            (r * W + ((i * C + t) * s + c_loc)) hlt'
          rwa [List.getElem_range] at hget
        rw [hidx]
        unfold buildGridColors
        have hlen_t : ∀ _t ∈ List.range C,
            ((List.range s).map fun c_loc ↦ gridCellColor L r c_loc (x.words[i]'hi)).length = s :=
          fun _ _ ↦ by simp
        have hlen_w : ∀ w ∈ x.words,
            ((List.range C).flatMap fun _ ↦
              (List.range s).map fun c_loc ↦ gridCellColor L r c_loc w).length = C * s := by
          intro w _
          simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
            List.sum_replicate, smul_eq_mul]
        have hlen_r : ∀ r' ∈ List.range s,
            (x.words.flatMap fun w ↦
              (List.range C).flatMap fun _ ↦
                (List.range s).map fun c_loc ↦ gridCellColor L r' c_loc w).length = W := by
          intro r' _
          simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
            List.sum_replicate, smul_eq_mul, W, M, mul_assoc]
        have h1 := getD_flatMap_const_len (List.range s)
          (fun r' ↦ x.words.flatMap fun w ↦ (List.range C).flatMap fun _ ↦
            (List.range s).map fun c_loc ↦ gridCellColor L r' c_loc w)
          W hlen_r 0 r ((i * C + t) * s + c_loc) (by simpa using hr) hcW
        simp only [List.getElem_range] at h1
        rw [h1, show (i * C + t) * s + c_loc = i * (C * s) + (t * s + c_loc) by ring]
        have htc_lt : t * s + c_loc < C * s := by
          have := Nat.mul_le_mul_right s (Nat.lt_iff_add_one_le.mp ht)
          rw [Nat.add_mul, one_mul] at this; omega
        have h2 := getD_flatMap_const_len x.words
          (fun w ↦ (List.range C).flatMap fun _ ↦
            (List.range s).map fun c_loc ↦ gridCellColor L r c_loc w)
          (C * s) hlen_w 0 i (t * s + c_loc) hi htc_lt
        rw [h2]
        have h3 := getD_flatMap_const_len (List.range C)
          (fun _ ↦ (List.range s).map fun c_loc ↦ gridCellColor L r c_loc (x.words[i]'hi))
          s hlen_t 0 t c_loc (by simpa using ht) hcl
        rw [h3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hcl]),
          Option.getD_some]
        simp
      -- Helper decomposing any column `c < W` into `(i, t, c_loc)`.
      have hcol_decomp : ∀ c < W,
          let q := c / s
          let c_loc := c % s
          let i := q / C
          let t := q % C
          i < M ∧ t < C ∧ c_loc < s ∧ (i * C + t) * s + c_loc = c := by
        intro c hc
        dsimp only
        have hq : c / s < M * C := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
        have hi : (c / s) / C < M := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)
        have ht : (c / s) % C < C := Nat.mod_lt _ hC_pos
        have hcl : c % s < s := Nat.mod_lt _ hs_pos
        refine ⟨hi, ht, hcl, ?_⟩
        have h1 : ((c / s) / C) * C + (c / s) % C = c / s := by
          rw [mul_comm]; exact Nat.div_add_mod (c / s) C
        rw [h1, mul_comm]; exact Nat.div_add_mod c s
      -- Template color at any vertex `v` in terms of its `(r, i, t, c_loc)` coordinates.
      have htmpl_any : ∀ (v : {w // w ∈ G.vertices}) (hi : (v.1 % W / s) / C < M),
          inst.template v = gridCellColor L (v.1 / W) (v.1 % W % s)
            (x.words[(v.1 % W / s) / C]'hi) := by
        intro v hi
        have ⟨hr, hc, hvEq⟩ := hcoord v
        have ⟨_, ht, hcl, hcEq⟩ := hcol_decomp (v.1 % W) hc
        have hv_cell : v = cell (v.1 / W) hr (((v.1 % W / s) / C * C + (v.1 % W / s) % C) * s +
            v.1 % W % s) (by rw [hcEq]; exact hc) :=
          Subtype.ext (by dsimp [cell]; rw [hcEq, hvEq])
        have hres := htmpl_cell (v.1 / W) hr _ hi _ ht _ hcl
        exact (congrArg inst.template hv_cell).trans hres
      -- At most 3 colors.
      have h3col : AtMostThreeColors inst := by
        rw [atMostThreeColors_iff_usedColorsSorted,
          ← List.toFinset_card_of_nodup (nodup_usedColorsSorted inst)]
        have hsub : (usedColorsSorted inst).toFinset ⊆ ({0, 1, 2} : Finset ℕ) := by
          intro col hcol
          obtain ⟨v, rfl⟩ := (mem_usedColorsSorted_iff inst col).mp (List.mem_toFinset.mp hcol)
          have hc : v.1 % W < W := (hcoord v).2.1
          have hi : (v.1 % W / s) / C < M := (hcol_decomp (v.1 % W) hc).1
          rw [htmpl_any v hi]
          unfold gridCellColor
          dsimp only
          split_ifs with hge
          · decide
          · simp only [decide_eq_true_eq] at hge
            have hidx_lt : (x.words[(v.1 % W / s) / C]'hi).length - 1 -
                chebDist L (v.1 / W) (v.1 % W % s) <
                (x.words[(v.1 % W / s) / C]'hi).length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            have hlt3 := ((isValidNoRepeatThreeWord_iff _).mp
              (hwords_valid _ (List.getElem_mem hi))).1 _ (List.getElem_mem hidx_lt)
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        exact (Finset.card_le_card hsub).trans (by decide)
      -- Shared color-2 frame `gridFrame` (outer shell `S 0` for every tile).
      let gridFrame : Set {v // v ∈ G.vertices} :=
        {v | (x.words.getD ((v.1 % W / s) / C) []).length ≤ chebDist L (v.1 / W) (v.1 % W % s)}
      have hanchor_frame : anchor ∈ gridFrame := by
        change (x.words.getD (((0 * W + 0) % W / s) / C) []).length ≤
          chebDist L ((0 * W + 0) / W) ((0 * W + 0) % W % s)
        simp only [zero_mul, add_zero, Nat.zero_mod, Nat.zero_div, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hM_pos, Option.getD_some]
        rw [chebDist_border_top (Nat.zero_le _)]
        exact length_le_flatten_grid (List.getElem_mem hM_pos)
      have hframe_col : ∀ v ∈ gridFrame, inst.template v = 2 := by
        intro v hv
        have ⟨_, hc, _⟩ := hcoord v
        have ⟨hi, _, _, _⟩ := hcol_decomp (v.1 % W) hc
        rw [htmpl_any v hi]
        unfold gridCellColor
        have hv' : (x.words[v.1 % W / s / C]'hi).length ≤ chebDist L (v.1 / W) (v.1 % W % s) := by
          simpa [gridFrame, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hv
        simp [hv']
      have hanchor_col : inst.template anchor = 2 := hframe_col anchor hanchor_frame
      -- Every border cell (`chebDist = L`) lies in `gridFrame`.
      have hborder_frame : ∀ (r : ℕ) (hr : r < s) (c : ℕ) (hc : c < W),
          chebDist L r (c % s) = L → cell r hr c hc ∈ gridFrame := by
        intro r hr c hc hd
        have ⟨hi, _, _, _⟩ := hcol_decomp c hc
        change (x.words.getD (((r * W + c) % W / s) / C) []).length ≤
          chebDist L ((r * W + c) / W) ((r * W + c) % W % s)
        rw [hcell_div r c hc, hcell_mod r c hc, hd, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some]
        exact length_le_flatten_grid (List.getElem_mem hi)
      -- Connectedness of `gridFrame` via straight border walks + `exists_outer_step`.
      have hframe_preconn : (G.induced.induce gridFrame).Preconnected := by
        have hrow0 : ∀ (c : ℕ) (hc : c < W),
            (G.induced.induce gridFrame).Reachable ⟨anchor, hanchor_frame⟩
              ⟨cell 0 hs_pos c hc,
                hborder_frame 0 hs_pos c hc
                  (chebDist_border_top (by have := Nat.mod_lt c hs_pos; omega))⟩ := by
          intro c
          induction c with
          | zero => intro _; exact SimpleGraph.Reachable.refl _
          | succ c' ih =>
            intro hc
            have hstep : (G.induced.induce gridFrame).Adj
                ⟨cell 0 hs_pos c' (by omega),
                  hborder_frame 0 hs_pos c' (by omega)
                    (chebDist_border_top (by have := Nat.mod_lt c' hs_pos; omega))⟩
                ⟨cell 0 hs_pos (c' + 1) hc,
                  hborder_frame 0 hs_pos (c' + 1) hc
                    (chebDist_border_top (by have := Nat.mod_lt (c' + 1) hs_pos; omega))⟩ := by
              change G.induced.Adj (cell 0 hs_pos c' (by omega)) (cell 0 hs_pos (c' + 1) hc)
              rw [hadj_iff]
              dsimp only [cell]
              rw [hcell_div 0 c' (by omega), hcell_mod 0 c' (by omega),
                hcell_div 0 (c' + 1) hc, hcell_mod 0 (c' + 1) hc]
              exact Or.inl ⟨rfl, Or.inl rfl⟩
            exact (ih (by omega)).trans hstep.reachable
        have hcol_border : ∀ (c : ℕ) (hc : c < W) (hcb : c % s = 0 ∨ c % s = 2 * L)
            (r : ℕ) (hr : r < s),
            (G.induced.induce gridFrame).Reachable ⟨anchor, hanchor_frame⟩
              ⟨cell r hr c hc, hborder_frame r hr c hc (by
                rcases hcb with h0 | h2L
                · rw [h0]; exact chebDist_border_left (by omega)
                · rw [h2L]; exact chebDist_border_right (by omega))⟩ := by
          intro c hc hcb r
          induction r with
          | zero => intro _; exact hrow0 c hc
          | succ r' ih =>
            intro hr
            have hstep : (G.induced.induce gridFrame).Adj
                ⟨cell r' (by omega) c hc, hborder_frame r' (by omega) c hc (by
                  rcases hcb with h0 | h2L
                  · rw [h0]; exact chebDist_border_left (by omega)
                  · rw [h2L]; exact chebDist_border_right (by omega))⟩
                ⟨cell (r' + 1) hr c hc, hborder_frame (r' + 1) hr c hc (by
                  rcases hcb with h0 | h2L
                  · rw [h0]; exact chebDist_border_left (by omega)
                  · rw [h2L]; exact chebDist_border_right (by omega))⟩ := by
              change G.induced.Adj (cell r' (by omega) c hc) (cell (r' + 1) hr c hc)
              rw [hadj_iff]
              dsimp only [cell]
              rw [hcell_div r' c hc, hcell_mod r' c hc,
                hcell_div (r' + 1) c hc, hcell_mod (r' + 1) c hc]
              exact Or.inr ⟨rfl, Or.inl rfl⟩
            exact (ih (by omega)).trans hstep.reachable
        have hbot_row : ∀ (q : ℕ) (hq : q < M * C) (c_loc : ℕ) (hcl : c_loc < s),
            have hc : q * s + c_loc < W := by
              have := Nat.mul_le_mul_right s (Nat.lt_iff_add_one_le.mp hq)
              rw [Nat.add_mul, one_mul] at this; omega
            (G.induced.induce gridFrame).Reachable ⟨anchor, hanchor_frame⟩
              ⟨cell (2 * L) (by omega) (q * s + c_loc) hc,
                hborder_frame (2 * L) (by omega) (q * s + c_loc) hc
                  (chebDist_border_bot (by have := Nat.mod_lt (q * s + c_loc) hs_pos; omega))⟩ := by
          intro q hq c_loc
          induction c_loc with
          | zero =>
            intro hcl hc
            exact hcol_border (q * s + 0) hc (Or.inl (by simp)) (2 * L) (by omega)
          | succ c' ih =>
            intro hcl hc
            have hc' : q * s + c' < W := by omega
            have hstep : (G.induced.induce gridFrame).Adj
                ⟨cell (2 * L) (by omega) (q * s + c') hc',
                  hborder_frame (2 * L) (by omega) (q * s + c') hc'
                    (chebDist_border_bot (by have := Nat.mod_lt (q * s + c') hs_pos; omega))⟩
                ⟨cell (2 * L) (by omega) (q * s + (c' + 1)) hc,
                  hborder_frame (2 * L) (by omega) (q * s + (c' + 1)) hc
                    (chebDist_border_bot
                      (by have := Nat.mod_lt (q * s + (c' + 1)) hs_pos; omega))⟩ := by
              change G.induced.Adj (cell (2 * L) (by omega) (q * s + c') hc')
                (cell (2 * L) (by omega) (q * s + (c' + 1)) hc)
              rw [hadj_iff]
              dsimp only [cell]
              rw [hcell_div (2 * L) (q * s + c') hc', hcell_mod (2 * L) (q * s + c') hc',
                hcell_div (2 * L) (q * s + (c' + 1)) hc, hcell_mod (2 * L) (q * s + (c' + 1)) hc]
              exact Or.inl ⟨rfl, Or.inl (by omega)⟩
            exact (ih (by omega)).trans hstep.reachable
        have hreach_frame : ∀ (k : ℕ) (v : {w // w ∈ G.vertices}) (hv : v ∈ gridFrame),
            L - chebDist L (v.1 / W) (v.1 % W % s) ≤ k →
            (G.induced.induce gridFrame).Reachable ⟨anchor, hanchor_frame⟩ ⟨v, hv⟩ := by
          intro k
          induction k with
          | zero =>
            intro v hv hk
            have ⟨hr, hc, hvEq⟩ := hcoord v
            have hcl : v.1 % W % s < s := Nat.mod_lt _ hs_pos
            have hleL : chebDist L (v.1 / W) (v.1 % W % s) ≤ L :=
              chebDist_le_L (by omega) (by omega)
            have heqL : chebDist L (v.1 / W) (v.1 % W % s) = L := by omega
            have hbd := (chebDist_eq_L_iff (by omega) (by omega)).mp heqL
            have hv_cell : v = cell (v.1 / W) hr (v.1 % W) hc := Subtype.ext hvEq.symm
            rcases hbd with hr0 | hr2L | hc0 | hc2L
            · have hEq : (⟨v, hv⟩ : {w // w ∈ gridFrame}) =
                  ⟨cell 0 hs_pos (v.1 % W) hc, hborder_frame 0 hs_pos (v.1 % W) hc
                    (chebDist_border_top (by omega))⟩ :=
                Subtype.ext (Subtype.ext (by
                  change v.1 = 0 * W + v.1 % W
                  calc v.1 = v.1 / W * W + v.1 % W := hvEq.symm
                    _ = 0 * W + v.1 % W := by rw [hr0]))
              rw [hEq]; exact hrow0 (v.1 % W) hc
            · have hq : v.1 % W / s < M * C := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
              have hcEq : (v.1 % W / s) * s + v.1 % W % s = v.1 % W := by
                rw [mul_comm]; exact Nat.div_add_mod (v.1 % W) s
              have hEq : (⟨v, hv⟩ : {w // w ∈ gridFrame}) =
                  ⟨cell (2 * L) (by omega) ((v.1 % W / s) * s + v.1 % W % s)
                      (by rw [hcEq]; exact hc),
                    hborder_frame (2 * L) (by omega) _ (by rw [hcEq]; exact hc)
                      (chebDist_border_bot (by rw [hcEq]; omega))⟩ :=
                Subtype.ext (Subtype.ext (by
                  change v.1 = 2 * L * W + ((v.1 % W / s) * s + v.1 % W % s)
                  calc v.1 = v.1 / W * W + v.1 % W := hvEq.symm
                    _ = 2 * L * W + ((v.1 % W / s) * s + v.1 % W % s) := by rw [hr2L, hcEq]))
              rw [hEq]; exact hbot_row (v.1 % W / s) hq (v.1 % W % s) hcl
            · have hEq : (⟨v, hv⟩ : {w // w ∈ gridFrame}) =
                  ⟨cell (v.1 / W) hr (v.1 % W) hc, hborder_frame (v.1 / W) hr (v.1 % W) hc
                    (by rw [hc0]; exact chebDist_border_left (by omega))⟩ :=
                Subtype.ext hv_cell
              rw [hEq]; exact hcol_border (v.1 % W) hc (Or.inl hc0) (v.1 / W) hr
            · have hEq : (⟨v, hv⟩ : {w // w ∈ gridFrame}) =
                  ⟨cell (v.1 / W) hr (v.1 % W) hc, hborder_frame (v.1 / W) hr (v.1 % W) hc
                    (by rw [hc2L]; exact chebDist_border_right (by omega))⟩ :=
                Subtype.ext hv_cell
              rw [hEq]; exact hcol_border (v.1 % W) hc (Or.inr hc2L) (v.1 / W) hr
          | succ k' ih =>
            intro v hv hk
            have ⟨hr, hc, hvEq⟩ := hcoord v
            by_cases hlt : chebDist L (v.1 / W) (v.1 % W % s) < L
            · obtain ⟨r', c_loc', hr', hc_loc', hstep, hd'⟩ := exists_outer_step hlt
              set qv := v.1 % W / s
              set clv := v.1 % W % s
              have hq : qv < M * C := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc)
              have hcEq : qv * s + clv = v.1 % W := by
                rw [mul_comm]; exact Nat.div_add_mod (v.1 % W) s
              have hc'_lt : qv * s + c_loc' < W := by
                have := Nat.mul_le_mul_right s (Nat.lt_iff_add_one_le.mp hq)
                rw [Nat.add_mul, one_mul] at this; omega
              let u := cell r' (by omega) (qv * s + c_loc') hc'_lt
              have hu_r : u.1 / W = r' := hcell_div r' _ hc'_lt
              have hu_c : u.1 % W = qv * s + c_loc' := hcell_mod r' _ hc'_lt
              have hu_q : u.1 % W / s = qv := by
                rw [hu_c]; exact hdiv_s qv c_loc' (by omega)
              have hu_cl : u.1 % W % s = c_loc' := by
                rw [hu_c]; exact hmod_s qv c_loc' (by omega)
              have hu_frame : u ∈ gridFrame := by
                change (x.words.getD ((u.1 % W / s) / C) []).length ≤
                  chebDist L (u.1 / W) (u.1 % W % s)
                rw [hu_q, hu_r, hu_cl, hd']
                have : (x.words.getD (qv / C) []).length ≤ chebDist L (v.1 / W) clv := hv
                omega
              have hadj_uv : (G.induced.induce gridFrame).Adj ⟨u, hu_frame⟩ ⟨v, hv⟩ := by
                change G.induced.Adj u v
                rw [hadj_iff, hu_r, hu_c, ← hcEq]
                rcases hstep with ⟨rfl, h1 | h1⟩ | ⟨hEqc, h1 | h1⟩
                · exact Or.inl ⟨rfl, Or.inl (by omega)⟩
                · exact Or.inl ⟨rfl, Or.inr (by omega)⟩
                · exact Or.inr ⟨by rw [hEqc], Or.inl h1⟩
                · exact Or.inr ⟨by rw [hEqc], Or.inr h1⟩
              exact (ih u hu_frame (by rw [hu_r, hu_cl, hd']; omega)).trans hadj_uv.reachable
            · exact ih v hv (by omega)
        intro a b
        exact (hreach_frame L a.1 a.2 (Nat.sub_le _ _)).symm.trans
          (hreach_frame L b.1 b.2 (Nat.sub_le _ _))
      -- Concentric shell family `gridShell i hi t ht` for tile `q = i * C + t`.
      let gridShell (i : ℕ) (hi : i < M) (t : ℕ) (_ht : t < C) :
          ℕ → Set {v // v ∈ G.vertices}
        | 0 => gridFrame
        | k + 1 =>
          if k < (x.words[i]'hi).length then
            {v | v.1 % W / s = i * C + t ∧
              chebDist L (v.1 / W) (v.1 % W % s) = (x.words[i]'hi).length - 1 - k}
          else ∅
      have hshell_ok : ∀ (i : ℕ) (hi : i < M) (t : ℕ) (ht : t < C),
          let S := gridShell i hi t ht
          let w := x.words[i]'hi
          anchor ∈ S 0 ∧
          (G.induced.induce (S 0)).Preconnected ∧
          (∀ v ∈ S 0, inst.template v = inst.template anchor) ∧
          (∀ r (hr : r < w.length), ∀ v ∈ S (r + 1), inst.template v = w[r]) ∧
          (∀ r, r < w.length → (S (r + 1)).Nonempty) ∧
          (∀ r, r < w.length → ∀ v ∈ S (r + 1), ∃ u ∈ S r, G.induced.Adj u v) ∧
          (∀ r (hr : r < w.length), ∀ v ∈ S (r + 1), ∀ u, G.induced.Adj v u →
            u ∈ S r ∨ u ∈ S (r + 1) ∨ (r + 1 < w.length ∧ u ∈ S (r + 2))) := by
        intro i hi t ht
        have hwL : (x.words[i]'hi).length ≤ L := length_le_flatten_grid (List.getElem_mem hi)
        have hq_lt : i * C + t < M * C := by
          have := Nat.mul_le_mul_right C (Nat.lt_iff_add_one_le.mp hi)
          rw [Nat.add_mul, one_mul] at this; omega
        refine ⟨hanchor_frame, hframe_preconn, fun v hv ↦ (hframe_col v hv).trans hanchor_col.symm,
          ?_, ?_, ?_, ?_⟩
        · intro k hk v hv
          simp only [gridShell, hk, ↓reduceIte, Set.mem_ofPred_eq] at hv
          have ⟨hqEq, hdEq⟩ := hv
          have hiEq : (v.1 % W / s) / C = i := by rw [hqEq]; exact hdiv_C i t ht
          have hv_tmpl := htmpl_any v (by rw [hiEq]; exact hi)
          simp only [hiEq] at hv_tmpl
          rw [hv_tmpl]
          unfold gridCellColor
          rw [hdEq]
          have hnot : ¬ (x.words[i]'hi).length ≤ (x.words[i]'hi).length - 1 - k := by omega
          simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hidx : (x.words[i]'hi).length - 1 - ((x.words[i]'hi).length - 1 - k) = k := by omega
          rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        · intro k hk
          set dist := (x.words[i]'hi).length - 1 - k
          have hc_lt : (i * C + t) * s + L < W := by
            have := Nat.mul_le_mul_right s (Nat.lt_iff_add_one_le.mp hq_lt)
            rw [Nat.add_mul, one_mul] at this; omega
          refine ⟨cell (L - dist) (by omega) ((i * C + t) * s + L) hc_lt, ?_⟩
          simp only [gridShell, hk, ↓reduceIte, Set.mem_ofPred_eq, cell,
            hcell_div _ _ hc_lt, hcell_mod _ _ hc_lt]
          refine ⟨hdiv_s (i * C + t) L (by omega), ?_⟩
          rw [hmod_s (i * C + t) L (by omega), chebDist_eq_max]
          split_ifs <;> omega
        · intro k hk v hv
          simp only [gridShell, hk, ↓reduceIte, Set.mem_ofPred_eq] at hv
          have ⟨hqEq, hdEq⟩ := hv
          have ⟨hr, hc, _⟩ := hcoord v
          set clv := v.1 % W % s
          have hcEq : (i * C + t) * s + clv = v.1 % W := by
            rw [← hqEq, mul_comm]; exact Nat.div_add_mod (v.1 % W) s
          have hltL : chebDist L (v.1 / W) clv < L := by omega
          obtain ⟨r', c_loc', hr', hc_loc', hstep, hd'⟩ := exists_outer_step hltL
          have hc'_lt : (i * C + t) * s + c_loc' < W := by
            have := Nat.mul_le_mul_right s (Nat.lt_iff_add_one_le.mp hq_lt)
            rw [Nat.add_mul, one_mul] at this; omega
          let u := cell r' (by omega) ((i * C + t) * s + c_loc') hc'_lt
          have hu_r : u.1 / W = r' := hcell_div r' _ hc'_lt
          have hu_c : u.1 % W = (i * C + t) * s + c_loc' := hcell_mod r' _ hc'_lt
          have hu_q : u.1 % W / s = i * C + t := by
            rw [hu_c]; exact hdiv_s (i * C + t) c_loc' (by omega)
          have hu_cl : u.1 % W % s = c_loc' := by
            rw [hu_c]; exact hmod_s (i * C + t) c_loc' (by omega)
          have hadj_uv : G.induced.Adj u v := by
            rw [hadj_iff, hu_r, hu_c, ← hcEq]
            rcases hstep with ⟨rfl, h1 | h1⟩ | ⟨hEqc, h1 | h1⟩
            · exact Or.inl ⟨rfl, Or.inl (by omega)⟩
            · exact Or.inl ⟨rfl, Or.inr (by omega)⟩
            · exact Or.inr ⟨by rw [hEqc], Or.inl h1⟩
            · exact Or.inr ⟨by rw [hEqc], Or.inr h1⟩
          refine ⟨u, ?_, hadj_uv⟩
          cases k with
          | zero =>
            change (x.words.getD ((u.1 % W / s) / C) []).length ≤
              chebDist L (u.1 / W) (u.1 % W % s)
            have hiEq : (u.1 % W / s) / C = i := by rw [hu_q]; exact hdiv_C i t ht
            rw [hiEq, hu_r, hu_cl, hd', hdEq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi, Option.getD_some]
            omega
          | succ k' =>
            simp only [gridShell, show k' < (x.words[i]'hi).length by omega, ↓reduceIte,
              Set.mem_ofPred_eq, hu_q, hu_r, hu_cl, hd', hdEq]
            exact ⟨trivial, by omega⟩
        · intro k hk v hv u hadj
          simp only [gridShell, hk, ↓reduceIte, Set.mem_ofPred_eq] at hv
          have ⟨hqEq, hdEq⟩ := hv
          set clv := v.1 % W % s
          have hltL : chebDist L (v.1 / W) clv < L := by omega
          have ⟨_, _, hcl_pos, hcl_lt⟩ := chebDist_lt_imp_interior hltL
          have hcEq : (i * C + t) * s + clv = v.1 % W := by
            rw [← hqEq, mul_comm]; exact Nat.div_add_mod (v.1 % W) s
          have hstep_g := (hadj_iff v u).mp hadj
          have hu_same_q : u.1 % W / s = i * C + t ∧
              ((v.1 / W = u.1 / W ∧
                  (clv + 1 = u.1 % W % s ∨ u.1 % W % s + 1 = clv)) ∨
               (clv = u.1 % W % s ∧
                  (v.1 / W + 1 = u.1 / W ∨ u.1 / W + 1 = v.1 / W))) := by
            rcases hstep_g with ⟨hrEq, hc1 | hc2⟩ | ⟨hcEq', hr1 | hr2⟩
            · have hu_c : u.1 % W = (i * C + t) * s + (clv + 1) := by
                rw [← hc1, ← hcEq]; omega
              have hu_q : u.1 % W / s = i * C + t := by
                rw [hu_c]; exact hdiv_s (i * C + t) _ (by omega)
              have hu_cl : u.1 % W % s = clv + 1 := by
                rw [hu_c]; exact hmod_s (i * C + t) _ (by omega)
              exact ⟨hu_q, Or.inl ⟨hrEq, Or.inl hu_cl.symm⟩⟩
            · have hu_c : u.1 % W = (i * C + t) * s + (clv - 1) := by
                rw [← hcEq] at hc2; omega
              have hu_q : u.1 % W / s = i * C + t := by
                rw [hu_c]; exact hdiv_s (i * C + t) _ (by omega)
              have hu_cl : u.1 % W % s = clv - 1 := by
                rw [hu_c]; exact hmod_s (i * C + t) _ (by omega)
              exact ⟨hu_q, Or.inl ⟨hrEq, Or.inr (by omega)⟩⟩
            · exact ⟨by rw [← hcEq', hqEq], Or.inr ⟨by dsimp [clv]; rw [hcEq'], Or.inl hr1⟩⟩
            · exact ⟨by rw [← hcEq', hqEq], Or.inr ⟨by dsimp [clv]; rw [hcEq'], Or.inr hr2⟩⟩
          have ⟨hdu_le, hdv_le⟩ := chebDist_step_le (L := L) hu_same_q.2
          set du := chebDist L (u.1 / W) (u.1 % W % s)
          set dv := chebDist L (v.1 / W) (v.1 % W % s)
          by_cases h1 : du = dv + 1
          · left
            cases k with
            | zero =>
              change (x.words.getD ((u.1 % W / s) / C) []).length ≤ du
              have hiEq : (u.1 % W / s) / C = i := by rw [hu_same_q.1]; exact hdiv_C i t ht
              rw [hiEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              omega
            | succ k' =>
              simp only [gridShell, show k' < (x.words[i]'hi).length by omega, ↓reduceIte,
                Set.mem_ofPred_eq]
              exact ⟨hu_same_q.1, by omega⟩
          · by_cases h2 : du = dv
            · right; left
              simp only [gridShell, hk, ↓reduceIte, Set.mem_ofPred_eq]
              exact ⟨hu_same_q.1, by omega⟩
            · right; right
              have h3 : du + 1 = dv := by omega
              have hk1 : k + 1 < (x.words[i]'hi).length := by omega
              refine ⟨hk1, ?_⟩
              simp only [gridShell, hk1, ↓reduceIte, Set.mem_ofPred_eq]
              exact ⟨hu_same_q.1, by omega⟩
      -- Main equivalence via Theorem 6 + Shell Flooding Lemma.
      rw [mem_miniaturePaintingLang_iff, mem_noRepeatThreeSCSLang_iff]
      change (IsGridGraph G.induced ∧ AtMostThreeColors inst) ∧
          CanPaintInLe G.induced inst.template (x.bound + 1) ↔ _
      rw [canPaintInLe_succ_iff_canFloodInLe hconn inst.template x.bound]
      constructor
      · rintro ⟨_, hflood⟩
        refine ⟨hwords_valid, ?_⟩
        obtain ⟨F, hF_const, hF_len⟩ := canFloodInLe_iff.mp hflood
        rw [isFloodingSeq_iff] at hF_const
        set raw := rootFloodColors G.induced inst.template F anchor
        refine ⟨raw.filter fun c ↦ decide (c < 3), ?_, ?_, ?_⟩
        · exact (List.length_filter_le _ _).trans
            ((length_rootFloodColors_le G.induced inst.template F anchor).trans hF_len)
        · intro c hc
          exact of_decide_eq_true (List.mem_filter.mp hc).2
        · intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          have hex_copy : ∃ (t : ℕ) (ht : t < C), ∀ m ∈ F, ∀ r < (x.words[i]'hi).length,
              m.pivot ∉ gridShell i hi t ht (r + 1) := by
            classical
            let hit : Finset ℕ := (Finset.range C).filter fun t ↦
              ∃ ht : t < C, ∃ m ∈ F, ∃ r < (x.words[i]'hi).length,
                m.pivot ∈ gridShell i hi t ht (r + 1)
            have hhit_le : hit.card ≤ F.length := by
              let pick : ℕ → ℕ := fun t ↦
                if h : ∃ ht : t < C, ∃ m ∈ F, ∃ r < (x.words[i]'hi).length,
                    m.pivot ∈ gridShell i hi t ht (r + 1) then
                  F.idxOf h.choose_spec.choose
                else 0
              have hmaps : Set.MapsTo pick hit (Finset.range F.length) := by
                intro t ht
                have h := (Finset.mem_filter.mp ht).2
                simp only [pick, h, ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
                exact List.idxOf_lt_length_iff.mpr h.choose_spec.choose_spec.1
              have hinj : Set.InjOn pick hit := by
                intro t₁ ht₁ t₂ ht₂ hEq
                have h1 := (Finset.mem_filter.mp ht₁).2
                have h2 := (Finset.mem_filter.mp ht₂).2
                simp only [pick, h1, h2, ↓reduceDIte] at hEq
                have hm1 := h1.choose_spec.choose_spec
                have hm2 := h2.choose_spec.choose_spec
                have hidx1 : F.idxOf h1.choose_spec.choose < F.length :=
                  List.idxOf_lt_length_iff.mpr hm1.1
                have hidx2 : F.idxOf h2.choose_spec.choose < F.length :=
                  List.idxOf_lt_length_iff.mpr hm2.1
                have hmEq : h1.choose_spec.choose = h2.choose_spec.choose := by
                  have hopt : F[F.idxOf h1.choose_spec.choose]? =
                      F[F.idxOf h2.choose_spec.choose]? := congrArg (fun k ↦ F[k]?) hEq
                  rw [List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2,
                    List.getElem_idxOf hidx1, List.getElem_idxOf hidx2] at hopt
                  exact Option.some.inj hopt
                obtain ⟨r₁, hr₁, hmem₁⟩ := hm1.2
                obtain ⟨r₂, hr₂, hmem₂⟩ := hm2.2
                simp only [gridShell, hr₁, hr₂, ↓reduceIte, Set.mem_ofPred_eq] at hmem₁ hmem₂
                rw [hmEq] at hmem₁
                have hqEq : i * C + t₁ = i * C + t₂ := hmem₁.1.symm.trans hmem₂.1
                omega
              have hle := Finset.card_le_card_of_injOn pick hmaps hinj
              simpa [Finset.card_range] using hle
            have hlt_card : hit.card < (Finset.range C).card := by
              rw [Finset.card_range]; omega
            have hss : hit ⊂ Finset.range C := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.filter_subset _ _, fun hEq ↦ by
                rw [hEq] at hlt_card; exact lt_irrefl _ hlt_card⟩
            obtain ⟨t, htR, htnot⟩ := Finset.exists_of_ssubset hss
            have ht : t < C := Finset.mem_range.mp htR
            refine ⟨t, ht, fun m hm r hr hmem ↦ htnot ?_⟩
            exact Finset.mem_filter.mpr ⟨htR, ht, m, hm, r, hr, hmem⟩
          obtain ⟨t, ht, hnopiv⟩ := hex_copy
          obtain ⟨hS0_a, hS0_c, hS0_col, hSr_col, hSr_ne, hSr_c, hSr_adj⟩ := hshell_ok i hi t ht
          have hvalid_i :=
            (isValidNoRepeatThreeWord_iff _).mp (hwords_valid _ (List.getElem_mem hi))
          have hsub_raw : (x.words[i]'hi).Sublist raw :=
            shell_subseq_of_flooding G.induced inst.template anchor (x.words[i]'hi)
              (gridShell i hi t ht) hS0_a hS0_c hS0_col hSr_col hSr_ne hSr_c hSr_adj
              (fun h0 ↦ by rw [hanchor_col]; exact hvalid_i.2.2 h0)
              hvalid_i.2.1 F hF_const hnopiv
          have hfilt_self : (x.words[i]'hi).filter (fun c ↦ decide (c < 3)) = x.words[i]'hi :=
            List.filter_eq_self.mpr fun c hc ↦ decide_eq_true (hvalid_i.1 c hc)
          rw [← hfilt_self]
          exact hsub_raw.filter _
      · rintro ⟨_, seq, hseq_len, _, hseq_sub⟩
        refine ⟨⟨hgrid, h3col⟩, canFloodInLe_iff.mpr ?_⟩
        refine ⟨seq.map (FloodMove.mk anchor), ?_, by simpa using hseq_len⟩
        rw [isFloodingSeq_iff, isConstantPainting_iff]
        have hall_cc : ∀ v : {w // w ∈ G.vertices},
            v ∈ colorComponent G.induced
              (totalPainting (applyFloodSeq G.induced inst.template
                (seq.map (FloodMove.mk anchor))))
              anchor := by
          intro v
          have ⟨_, hc, _⟩ := hcoord v
          have ⟨hi, ht, _, _⟩ := hcol_decomp (v.1 % W) hc
          set i := (v.1 % W / s) / C
          set t := (v.1 % W / s) % C
          obtain ⟨hS0_a, hS0_c, hS0_col, hSr_col, _, hSr_c, _⟩ := hshell_ok i hi t ht
          have hflood := flooding_of_common_superseq G.induced inst.template anchor (x.words[i]'hi)
            seq (gridShell i hi t ht) hS0_a hS0_c hS0_col hSr_col hSr_c
            (hseq_sub _ (List.getElem_mem hi))
          by_cases hfr : (x.words[i]'hi).length ≤ chebDist L (v.1 / W) (v.1 % W % s)
          · refine hflood 0 (Nat.zero_le _) v ?_
            change (x.words.getD ((v.1 % W / s) / C) []).length ≤
              chebDist L (v.1 / W) (v.1 % W % s)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hfr
          · set k := (x.words[i]'hi).length - 1 - chebDist L (v.1 / W) (v.1 % W % s)
            have hk : k < (x.words[i]'hi).length := by omega
            refine hflood (k + 1) hk v ?_
            simp only [gridShell, hk, ↓reduceIte, Set.mem_ofPred_eq]
            refine ⟨?_, by omega⟩
            have h1 : i * C + t = v.1 % W / s := by rw [mul_comm]; exact Nat.div_add_mod _ C
            exact h1.symm
        intro u v
        have hu := painting_eq_of_mem_colorComponent (hall_cc u)
        have hv := painting_eq_of_mem_colorComponent (hall_cc v)
        exact (Option.some.inj hu).trans (Option.some.inj hv).symm
  · have hval_f : isValidNoRepeatThreeSCS x = false := Bool.eq_false_iff.mpr hval
    simp only [hval_f, Bool.not_false, ↓reduceIte]
    rw [mem_miniaturePaintingLang_iff, mem_noRepeatThreeSCSLang_iff]
    constructor
    · rintro ⟨_, hpaint⟩
      exact (not_canPaintInLe_zero _ _ hpaint).elim
    · rintro ⟨hvalid, _⟩
      have htrue : isValidNoRepeatThreeSCS x = true :=
        (isValidNoRepeatThreeSCS_eq_true_iff x).mpr hvalid
      rw [htrue] at hval_f; cases hval_f

/-- **Corollary 7 (grids, 3 colors)**: **Miniature Painting** restricted to grid graphs
with at most `3` template colors is `NP`-complete. -/
theorem npComplete_miniaturePainting_grids_threeColors :
    NPComplete encPaintingDecisionInstance
      (MiniaturePaintingLang (fun inst ↦ IsGridGraph inst.graph.induced ∧
        AtMostThreeColors inst)) := by
  refine ⟨miniaturePainting_grid_threeColors_mem_NP, ?_⟩
  exact noRepeatThreeSCS_npHard.trans
    ⟨scsToGridPainting, computableInPolyTime_scsToGridPainting,
      fun x ↦ (mem_scsToGridPainting_iff x).symm⟩

end GridHardness

end Papers.arxiv_2602_00690
