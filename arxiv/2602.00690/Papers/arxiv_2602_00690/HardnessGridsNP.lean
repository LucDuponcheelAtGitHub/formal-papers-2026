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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Sort

/-!
# `NP` Membership of Miniature Painting on 3-Color Grid Graphs (`arXiv:2602.00690v1`)

This module proves that `MiniaturePaintingLang` restricted to grid graphs (induced subgraphs of
`ℤ × ℤ`) with at most `3` template colors belongs to
`Cslib.Complexity.NP encPaintingDecisionInstance`.

Given a painting instance `inst` with `n = |V(G)|`, a certificate of length `4 * n ^ 2` encodes
compressed integer lattice coordinates `(r_i, c_i) ∈ [0, 2n) × [0, 2n)` of each vertex in unary
slices of length `2 * n`.

## Main results

* `miniaturePainting_grid_threeColors_mem_NP`: `MiniaturePaintingLang (fun inst ↦ IsGridGraph
  inst.graph.induced ∧ AtMostThreeColors inst) ∈ Cslib.Complexity.NP encPaintingDecisionInstance`.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

private def gridAdjBool (r₁ c₁ r₂ c₂ : ℕ) : Bool :=
  (decide (r₁ = r₂) && (decide (c₁ + 1 = c₂) || decide (c₂ + 1 = c₁))) ||
    (decide (c₁ = c₂) && (decide (r₁ + 1 = r₂) || decide (r₂ + 1 = r₁)))

private def gridRowOf (w : List Bool) (n i : ℕ) : ℕ :=
  ((w.drop (2 * i * (2 * n))).take (2 * n)).countP id

private def gridColOf (w : List Bool) (n i : ℕ) : ℕ :=
  ((w.drop ((2 * i + 1) * (2 * n))).take (2 * n)).countP id

private def checkGridThreeColors (p : PaintingInstance × List Bool) : Bool :=
  let V := p.1.graph.distinctVertices
  let n := V.length
  decide ((usedColorsSorted p.1).length ≤ 3) &&
  ((List.range n).all fun i ↦
    (List.range n).all fun j ↦
      if decide (i = j) then true
      else !decide (gridRowOf p.2 n i = gridRowOf p.2 n j) ||
        !decide (gridColOf p.2 n i = gridColOf p.2 n j)) &&
  ((List.range n).all fun i ↦
    (List.range n).all fun j ↦
      let lhs := p.1.graph.adjBool (V.getD i 0) (V.getD j 0)
      let rhs := gridAdjBool (gridRowOf p.2 n i) (gridColOf p.2 n i)
        (gridRowOf p.2 n j) (gridColOf p.2 n j)
      if lhs then rhs else !rhs)

private theorem computableInPolyTime_gridAdjBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {r₁ c₁ r₂ c₂ : γ → ℕ}
    (hr₁ : ComputableInPolyTime r₁ enc encUnary) (hc₁ : ComputableInPolyTime c₁ enc encUnary)
    (hr₂ : ComputableInPolyTime r₂ enc encUnary) (hc₂ : ComputableInPolyTime c₂ enc encUnary) :
    ComputableInPolyTime (fun x ↦ gridAdjBool (r₁ x) (c₁ x) (r₂ x) (c₂ x)) enc encBool := by
  unfold gridAdjBool
  have h1 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_eq' hr₁ hr₂)
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.unary_add' hc₁ (ComputableInPolyTime.const 1)) hc₂)
      (ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.unary_add' hc₂ (ComputableInPolyTime.const 1)) hc₁))
  have h2 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_eq' hc₁ hc₂)
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.unary_add' hr₁ (ComputableInPolyTime.const 1)) hr₂)
      (ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.unary_add' hr₂ (ComputableInPolyTime.const 1)) hr₁))
  exact ComputableInPolyTime.bool_or' h1 h2

private theorem computableInPolyTime_countP_bits {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x ↦ (f x).countP id) enc encUnary :=
  ComputableInPolyTime.countPWithInput
    ((bits_encList_polyTime encBool).1.comp hf) (ComputableInPolyTime.snd _ encBool)

private theorem computableInPolyTime_gridRowOf_comp {γ : Type} {enc : γ ↪ List Bool}
    {fw : γ → List Bool} {fn fi : γ → ℕ}
    (hw : ComputableInPolyTime fw enc encBits)
    (hn : ComputableInPolyTime fn enc encUnary)
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun x ↦ gridRowOf (fw x) (fn x) (fi x)) enc encUnary := by
  unfold gridRowOf
  have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
  have hoff := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hi) h2n
  exact computableInPolyTime_countP_bits
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw hoff) h2n)

private theorem computableInPolyTime_gridColOf_comp {γ : Type} {enc : γ ↪ List Bool}
    {fw : γ → List Bool} {fn fi : γ → ℕ}
    (hw : ComputableInPolyTime fw enc encBits)
    (hn : ComputableInPolyTime fn enc encUnary)
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun x ↦ gridColOf (fw x) (fn x) (fi x)) enc encUnary := by
  unfold gridColOf
  have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
  have hoff := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hi)
      (ComputableInPolyTime.const 1))
    h2n
  exact computableInPolyTime_countP_bits
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw hoff) h2n)

private theorem computableInPolyTime_checkGridThreeColors :
    ComputableInPolyTime checkGridThreeColors (encPair encPaintingInstance encBits) encBool := by
  unfold checkGridThreeColors
  set e0 := encPair encPaintingInstance encBits
  set e1 := encPair e0 encUnary
  set e2 := encPair e1 encUnary
  have hinst0 : ComputableInPolyTime (fun p : PaintingInstance × List Bool ↦ p.1)
      e0 encPaintingInstance := ComputableInPolyTime.fst _ _
  have hw0 : ComputableInPolyTime (fun p : PaintingInstance × List Bool ↦ p.2) e0 encBits :=
    ComputableInPolyTime.snd _ _
  have hG0 := encPaintingInstance_graph_polyTime hinst0
  have hV0 := Graph.computableInPolyTime_distinctVertices.comp hG0
  have hn0 := (ComputableInPolyTime.length_list encNat).comp hV0
  have hcol := ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_usedColorsSorted.comp hinst0))
    (ComputableInPolyTime.const 3)
  have hrng0 := ComputableInPolyTime.range.comp hn0
  have hinj : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (List.range p.1.graph.distinctVertices.length).all fun i ↦
          (List.range p.1.graph.distinctVertices.length).all fun j ↦
            if decide (i = j) then true
            else !decide (gridRowOf p.2 p.1.graph.distinctVertices.length i =
                gridRowOf p.2 p.1.graph.distinctVertices.length j) ||
              !decide (gridColOf p.2 p.1.graph.distinctVertices.length i =
                gridColOf p.2 p.1.graph.distinctVertices.length j))
      e0 encBool := by
    refine ComputableInPolyTime.allWithInput hrng0 ?_
    have hp1 : ComputableInPolyTime (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.1) e1 e0 :=
      ComputableInPolyTime.fst _ _
    refine ComputableInPolyTime.allWithInput (hrng0.comp hp1) ?_
    have hq2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.1) e2 e1 :=
      ComputableInPolyTime.fst _ _
    have hp2 := hp1.comp hq2
    have hi2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.1.2) e2 encUnary :=
      (ComputableInPolyTime.snd e0 encUnary).comp hq2
    have hj2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.2) e2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hri := computableInPolyTime_gridRowOf_comp (hw0.comp hp2) (hn0.comp hp2) hi2
    have hrj := computableInPolyTime_gridRowOf_comp (hw0.comp hp2) (hn0.comp hp2) hj2
    have hci := computableInPolyTime_gridColOf_comp (hw0.comp hp2) (hn0.comp hp2) hi2
    have hcj := computableInPolyTime_gridColOf_comp (hw0.comp hp2) (hn0.comp hp2) hj2
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_eq' hi2 hj2)
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hri hrj))
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hci hcj)))
  have hadj : ComputableInPolyTime
      (fun p : PaintingInstance × List Bool ↦
        (List.range p.1.graph.distinctVertices.length).all fun i ↦
          (List.range p.1.graph.distinctVertices.length).all fun j ↦
            let lhs := p.1.graph.adjBool (p.1.graph.distinctVertices.getD i 0)
              (p.1.graph.distinctVertices.getD j 0)
            let rhs := gridAdjBool
              (gridRowOf p.2 p.1.graph.distinctVertices.length i)
              (gridColOf p.2 p.1.graph.distinctVertices.length i)
              (gridRowOf p.2 p.1.graph.distinctVertices.length j)
              (gridColOf p.2 p.1.graph.distinctVertices.length j)
            if lhs then rhs else !rhs)
      e0 encBool := by
    refine ComputableInPolyTime.allWithInput hrng0 ?_
    have hp1 : ComputableInPolyTime (fun q : (PaintingInstance × List Bool) × ℕ ↦ q.1) e1 e0 :=
      ComputableInPolyTime.fst _ _
    refine ComputableInPolyTime.allWithInput (hrng0.comp hp1) ?_
    have hq2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.1) e2 e1 :=
      ComputableInPolyTime.fst _ _
    have hp2 := hp1.comp hq2
    have hi2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.1.2) e2 encUnary :=
      (ComputableInPolyTime.snd e0 encUnary).comp hq2
    have hj2 : ComputableInPolyTime
        (fun s : ((PaintingInstance × List Bool) × ℕ) × ℕ ↦ s.2) e2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hV2 := hV0.comp hp2
    have hvi := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      (hV2.prod hi2)
    have hvj := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      (hV2.prod hj2)
    have hlhs := Graph.computableInPolyTime_adjBool_comp (hG0.comp hp2) hvi hvj
    have hri := computableInPolyTime_gridRowOf_comp (hw0.comp hp2) (hn0.comp hp2) hi2
    have hrj := computableInPolyTime_gridRowOf_comp (hw0.comp hp2) (hn0.comp hp2) hj2
    have hci := computableInPolyTime_gridColOf_comp (hw0.comp hp2) (hn0.comp hp2) hi2
    have hcj := computableInPolyTime_gridColOf_comp (hw0.comp hp2) (hn0.comp hp2) hj2
    have hrhs := computableInPolyTime_gridAdjBool_comp hri hci hrj hcj
    exact ComputableInPolyTime.ite' hlhs hrhs (ComputableInPolyTime.bool_not.comp hrhs)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hcol hinj) hadj

private theorem gridAdjBool_eq_true_iff_lattice (r₁ c₁ r₂ c₂ : ℕ) :
    gridAdjBool r₁ c₁ r₂ c₂ = true ↔
      gridLatticeGraph.Adj ((r₁ : ℤ), (c₁ : ℤ)) ((r₂ : ℤ), (c₂ : ℤ)) := by
  rw [gridLatticeGraph_adj]
  unfold gridAdjBool
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem checkGridThreeColors_sound (inst : PaintingInstance) (w : List Bool)
    (h : checkGridThreeColors (inst, w) = true) :
    IsGridGraph inst.graph.induced ∧ AtMostThreeColors inst := by
  classical
  unfold checkGridThreeColors at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hcol, hinj⟩, hadj⟩ := h
  refine ⟨?_, (atMostThreeColors_iff_usedColorsSorted inst).mpr hcol⟩
  set V := inst.graph.distinctVertices
  set n := V.length
  rw [isGridGraph_iff]
  have hidx_lt : ∀ v : {x // x ∈ inst.graph.vertices}, V.idxOf v.1 < n :=
    fun v ↦ List.idxOf_lt_length_iff.mpr (inst.graph.mem_distinctVertices.mpr v.2)
  let f : {x // x ∈ inst.graph.vertices} → ℤ × ℤ := fun v ↦
    ((gridRowOf w n (V.idxOf v.1) : ℤ), (gridColOf w n (V.idxOf v.1) : ℤ))
  have hf_inj : Function.Injective f := by
    intro u v hEq
    have hr : gridRowOf w n (V.idxOf u.1) = gridRowOf w n (V.idxOf v.1) :=
      Int.ofNat.inj (congrArg Prod.fst hEq)
    have hc : gridColOf w n (V.idxOf u.1) = gridColOf w n (V.idxOf v.1) :=
      Int.ofNat.inj (congrArg Prod.snd hEq)
    have hchk := hinj (V.idxOf u.1) (hidx_lt u) (V.idxOf v.1) (hidx_lt v)
    by_cases hiu : V.idxOf u.1 = V.idxOf v.1
    · have hopt : V[V.idxOf u.1]? = V[V.idxOf v.1]? := congrArg (fun k ↦ V[k]?) hiu
      rw [List.getElem?_eq_getElem (hidx_lt u), List.getElem?_eq_getElem (hidx_lt v),
        List.getElem_idxOf (hidx_lt u), List.getElem_idxOf (hidx_lt v)] at hopt
      exact Subtype.ext (Option.some.inj hopt)
    · simp only [hiu, ↓reduceIte, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hchk
      rcases hchk with hne | hne
      · exact (hne hr).elim
      · exact (hne hc).elim
  refine ⟨⟨⟨f, hf_inj⟩, ?_⟩⟩
  intro u v
  have hchk := hadj (V.idxOf u.1) (hidx_lt u) (V.idxOf v.1) (hidx_lt v)
  have hgu : V.getD (V.idxOf u.1) 0 = u.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx_lt u), Option.getD_some,
      List.getElem_idxOf (hidx_lt u)]
  have hgv : V.getD (V.idxOf v.1) 0 = v.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx_lt v), Option.getD_some,
      List.getElem_idxOf (hidx_lt v)]
  rw [hgu, hgv] at hchk
  have hiff_bool :
      inst.graph.adjBool u.1 v.1 =
        gridAdjBool (gridRowOf w n (V.idxOf u.1)) (gridColOf w n (V.idxOf u.1))
          (gridRowOf w n (V.idxOf v.1)) (gridColOf w n (V.idxOf v.1)) := by
    cases hl : inst.graph.adjBool u.1 v.1 <;>
      cases hr : gridAdjBool (gridRowOf w n (V.idxOf u.1)) (gridColOf w n (V.idxOf u.1))
        (gridRowOf w n (V.idxOf v.1)) (gridColOf w n (V.idxOf v.1)) <;>
      simp [hl, hr] at hchk ⊢
  change gridLatticeGraph.Adj (f u) (f v) ↔ inst.graph.toSimpleGraph.Adj u.1 v.1
  rw [← gridAdjBool_eq_true_iff_lattice, ← inst.graph.adjBool_eq_true_iff]
  exact ⟨fun h1 ↦ hiff_bool.trans h1, fun h1 ↦ hiff_bool.symm.trans h1⟩

private theorem slice_countP_block (n : ℕ) (blocks : List (List Bool))
    (hlen : ∀ blk ∈ blocks, blk.length = n) (j : ℕ) (hj : j < blocks.length) (k : ℕ) :
    (((blocks.flatten ++ List.replicate k false).drop (j * n)).take n) = blocks[j]'hj := by
  induction blocks generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    have hb : b.length = n := hlen b List.mem_cons_self
    cases j with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.append_assoc,
        List.getElem_cons_zero]
      exact List.take_left' hb
    | succ j' =>
      simp only [List.flatten_cons, List.append_assoc, List.getElem_cons_succ]
      rw [show (j' + 1) * n = n + j' * n by ring, List.drop_append,
        List.drop_eq_nil_of_le (by omega), List.nil_append, hb, Nat.add_sub_cancel_left]
      exact ih (fun x hx ↦ hlen x (List.mem_cons_of_mem b hx)) j' (by simpa using hj)

/-- Monotone coordinate compression along a strictly sorted integer list, preserving equality and
unit gaps (`+ 1`) while bounding outputs by `2 * i`. -/
private def compressCoord (xs : List ℤ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => compressCoord xs i + if xs.getD (i + 1) 0 = xs.getD i 0 + 1 then 1 else 2

private theorem compressCoord_le_two_mul (xs : List ℤ) (i : ℕ) :
    compressCoord xs i ≤ 2 * i := by
  induction i with
  | zero => simp [compressCoord]
  | succ i ih =>
    dsimp only [compressCoord]
    split_ifs <;> omega

private theorem compressCoord_mono {xs : List ℤ} {i j : ℕ} (hij : i < j) :
    compressCoord xs i < compressCoord xs j := by
  induction j with
  | zero => omega
  | succ j ih =>
    dsimp only [compressCoord]
    have hstep : 1 ≤ if xs.getD (j + 1) 0 = xs.getD j 0 + 1 then 1 else 2 := by
      split_ifs <;> omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact Nat.lt_of_lt_of_le (ih hlt) (by omega)
    · omega

private theorem compressCoord_eq_iff {xs : List ℤ} {i j : ℕ} :
    compressCoord xs i = compressCoord xs j ↔ i = j := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (Nat.ne_of_lt (compressCoord_mono hlt) h).elim
    · rfl
    · exact (Nat.ne_of_gt (compressCoord_mono hgt) h).elim
  · rintro rfl; rfl

private theorem compressCoord_add_one_iff {xs : List ℤ} (hxs : xs.Pairwise (· < ·))
    {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) :
    compressCoord xs i + 1 = compressCoord xs j ↔ xs[i] + 1 = xs[j] := by
  have hpw := List.pairwise_iff_getElem.mp hxs
  rcases Nat.lt_trichotomy (i + 1) j with hgt | rfl | hlt
  · have hc : compressCoord xs i + 2 ≤ compressCoord xs j := by
      have h1 : compressCoord xs i < compressCoord xs (i + 1) := compressCoord_mono (by omega)
      have h2 : compressCoord xs (i + 1) < compressCoord xs j := compressCoord_mono hgt
      omega
    have hx : xs[i] + 2 ≤ xs[j] := by
      have h1 : xs[i] < xs[i + 1] := hpw i (i + 1) hi (by omega) (by omega)
      have h2 : xs[i + 1] < xs[j] := hpw (i + 1) j (by omega) hj hgt
      omega
    constructor <;> intro h <;> omega
  · dsimp only [compressCoord]
    have hgi : xs.getD i 0 = xs[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hgi1 : xs.getD (i + 1) 0 = xs[i + 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hgi, hgi1]
    split_ifs with heq <;> constructor <;> intro h <;> omega
  · have hle : j ≤ i := by omega
    have hc : compressCoord xs j ≤ compressCoord xs i := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_rfl
      · exact Nat.le_of_lt (compressCoord_mono hlt')
    have hx : xs[j] ≤ xs[i] := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_rfl
      · exact le_of_lt (hpw j i hj hi hlt')
    constructor <;> intro h <;> omega

private theorem pairwise_lt_sort_finset (S : Finset ℤ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (S.sort (· ≤ ·))[i]'hi ≠ (S.sort (· ≤ ·))[j]'hj := by
    intro hEq
    have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq
    exact absurd (congrArg Fin.val this) (Nat.ne_of_lt hij)
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

private theorem checkGridThreeColors_complete (inst : PaintingInstance)
    (h : IsGridGraph inst.graph.induced ∧ AtMostThreeColors inst) :
    ∃ w : List Bool,
      w.length ≤ (4 * Polynomial.X ^ 2 : Polynomial ℕ).eval
        inst.graph.distinctVertices.length ∧
      ∀ k : ℕ, checkGridThreeColors (inst, w ++ List.replicate k false) = true := by
  classical
  obtain ⟨hgrid, h3col⟩ := h
  obtain ⟨e⟩ := isGridGraph_iff.mp hgrid
  set V := inst.graph.distinctVertices
  set n := V.length
  have hcardV : Fintype.card {x // x ∈ inst.graph.vertices} = n := by
    dsimp only [n, V]
    rw [← List.toFinset_card_of_nodup inst.graph.nodup_distinctVertices]
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v _; exact List.mem_toFinset.mpr (inst.graph.mem_distinctVertices.mpr v.2)
    · intro _ _ _ _ hEq; exact Subtype.ext hEq
    · intro u hu
      exact ⟨⟨u, inst.graph.mem_distinctVertices.mp (List.mem_toFinset.mp hu)⟩,
        Finset.mem_univ _, rfl⟩
  by_cases hn0 : n = 0
  · refine ⟨[], by simp, fun k ↦ ?_⟩
    unfold checkGridThreeColors
    simp only [V, n] at *
    simp [hn0, (atMostThreeColors_iff_usedColorsSorted inst).mp h3col]
  · let xs : List ℤ :=
      ((Finset.univ : Finset {x // x ∈ inst.graph.vertices}).image fun v ↦ (e v).1).sort (· ≤ ·)
    let ys : List ℤ :=
      ((Finset.univ : Finset {x // x ∈ inst.graph.vertices}).image fun v ↦ (e v).2).sort (· ≤ ·)
    have hxs_pw : xs.Pairwise (· < ·) := pairwise_lt_sort_finset _
    have hys_pw : ys.Pairwise (· < ·) := pairwise_lt_sort_finset _
    have hxs_len : xs.length ≤ n := by
      dsimp only [xs]
      rw [Finset.length_sort, ← hcardV]
      exact Finset.card_image_le.trans (by simp)
    have hys_len : ys.length ≤ n := by
      dsimp only [ys]
      rw [Finset.length_sort, ← hcardV]
      exact Finset.card_image_le.trans (by simp)
    have hx_mem : ∀ v : {x // x ∈ inst.graph.vertices}, (e v).1 ∈ xs := fun v ↦
      (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    have hy_mem : ∀ v : {x // x ∈ inst.graph.vertices}, (e v).2 ∈ ys := fun v ↦
      (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    let rx (v : {x // x ∈ inst.graph.vertices}) : ℕ := compressCoord xs (xs.idxOf (e v).1)
    let ry (v : {x // x ∈ inst.graph.vertices}) : ℕ := compressCoord ys (ys.idxOf (e v).2)
    have hrx_lt : ∀ v, rx v < 2 * n := fun v ↦ by
      have hidx : xs.idxOf (e v).1 < xs.length := List.idxOf_lt_length_iff.mpr (hx_mem v)
      have hle := compressCoord_le_two_mul xs (xs.idxOf (e v).1)
      dsimp only [rx]
      omega
    have hry_lt : ∀ v, ry v < 2 * n := fun v ↦ by
      have hidx : ys.idxOf (e v).2 < ys.length := List.idxOf_lt_length_iff.mpr (hy_mem v)
      have hle := compressCoord_le_two_mul ys (ys.idxOf (e v).2)
      dsimp only [ry]
      omega
    have hrx_eq : ∀ u v, rx u = rx v ↔ (e u).1 = (e v).1 := fun u v ↦ by
      have hu : xs.idxOf (e u).1 < xs.length := List.idxOf_lt_length_iff.mpr (hx_mem u)
      have hv : xs.idxOf (e v).1 < xs.length := List.idxOf_lt_length_iff.mpr (hx_mem v)
      rw [show (rx u = rx v) ↔ xs.idxOf (e u).1 = xs.idxOf (e v).1 from compressCoord_eq_iff]
      constructor
      · intro hidx
        have := congrArg (fun k ↦ xs[k]?) hidx
        rw [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv,
          List.getElem_idxOf hu, List.getElem_idxOf hv] at this
        exact Option.some.inj this
      · intro hEq; rw [hEq]
    have hry_eq : ∀ u v, ry u = ry v ↔ (e u).2 = (e v).2 := fun u v ↦ by
      have hu : ys.idxOf (e u).2 < ys.length := List.idxOf_lt_length_iff.mpr (hy_mem u)
      have hv : ys.idxOf (e v).2 < ys.length := List.idxOf_lt_length_iff.mpr (hy_mem v)
      rw [show (ry u = ry v) ↔ ys.idxOf (e u).2 = ys.idxOf (e v).2 from compressCoord_eq_iff]
      constructor
      · intro hidx
        have := congrArg (fun k ↦ ys[k]?) hidx
        rw [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv,
          List.getElem_idxOf hu, List.getElem_idxOf hv] at this
        exact Option.some.inj this
      · intro hEq; rw [hEq]
    have hrx_succ : ∀ u v, rx u + 1 = rx v ↔ (e u).1 + 1 = (e v).1 := fun u v ↦ by
      have hu : xs.idxOf (e u).1 < xs.length := List.idxOf_lt_length_iff.mpr (hx_mem u)
      have hv : xs.idxOf (e v).1 < xs.length := List.idxOf_lt_length_iff.mpr (hx_mem v)
      have h1 := compressCoord_add_one_iff hxs_pw hu hv
      rwa [List.getElem_idxOf hu, List.getElem_idxOf hv] at h1
    have hry_succ : ∀ u v, ry u + 1 = ry v ↔ (e u).2 + 1 = (e v).2 := fun u v ↦ by
      have hu : ys.idxOf (e u).2 < ys.length := List.idxOf_lt_length_iff.mpr (hy_mem u)
      have hv : ys.idxOf (e v).2 < ys.length := List.idxOf_lt_length_iff.mpr (hy_mem v)
      have h1 := compressCoord_add_one_iff hys_pw hu hv
      rwa [List.getElem_idxOf hu, List.getElem_idxOf hv] at h1
    have hcomp_adj : ∀ u v,
        gridAdjBool (rx u) (ry u) (rx v) (ry v) = true ↔ gridLatticeGraph.Adj (e u) (e v) := by
      intro u v
      rw [gridAdjBool_eq_true_iff_lattice, gridLatticeGraph_adj, gridLatticeGraph_adj]
      have hx1 : ((rx u : ℤ) + 1 = (rx v : ℤ)) ↔ (e u).1 + 1 = (e v).1 :=
        (by omega : ((rx u : ℤ) + 1 = (rx v : ℤ)) ↔ rx u + 1 = rx v).trans (hrx_succ u v)
      have hx2 : ((rx v : ℤ) + 1 = (rx u : ℤ)) ↔ (e v).1 + 1 = (e u).1 :=
        (by omega : ((rx v : ℤ) + 1 = (rx u : ℤ)) ↔ rx v + 1 = rx u).trans (hrx_succ v u)
      have hy1 : ((ry u : ℤ) + 1 = (ry v : ℤ)) ↔ (e u).2 + 1 = (e v).2 :=
        (by omega : ((ry u : ℤ) + 1 = (ry v : ℤ)) ↔ ry u + 1 = ry v).trans (hry_succ u v)
      have hy2 : ((ry v : ℤ) + 1 = (ry u : ℤ)) ↔ (e v).2 + 1 = (e u).2 :=
        (by omega : ((ry v : ℤ) + 1 = (ry u : ℤ)) ↔ ry v + 1 = ry u).trans (hry_succ v u)
      have hxe : ((rx u : ℤ) = (rx v : ℤ)) ↔ (e u).1 = (e v).1 :=
        (by omega : ((rx u : ℤ) = (rx v : ℤ)) ↔ rx u = rx v).trans (hrx_eq u v)
      have hye : ((ry u : ℤ) = (ry v : ℤ)) ↔ (e u).2 = (e v).2 :=
        (by omega : ((ry u : ℤ) = (ry v : ℤ)) ↔ ry u = ry v).trans (hry_eq u v)
      simp only [hx1, hx2, hy1, hy2, hxe, hye]
    let mkBlock (m : ℕ) : List Bool := List.replicate m true ++ List.replicate (2 * n - m) false
    have hmkLen : ∀ m ≤ 2 * n, (mkBlock m).length = 2 * n := fun m hm ↦ by simp [mkBlock]; omega
    have hmkCnt : ∀ m ≤ 2 * n, (mkBlock m).countP id = m := fun m _ ↦ by
      simp [mkBlock, List.countP_append, List.countP_replicate]
    let vtxOf (i : ℕ) : {x // x ∈ inst.graph.vertices} :=
      if hi : i < n then ⟨V[i]'hi, inst.graph.mem_distinctVertices.mp (List.getElem_mem hi)⟩
      else ⟨V[0]'(Nat.pos_of_ne_zero hn0),
        inst.graph.mem_distinctVertices.mp (List.getElem_mem (Nat.pos_of_ne_zero hn0))⟩
    let blocks : List (List Bool) :=
      (List.range n).flatMap fun i ↦ [mkBlock (rx (vtxOf i)), mkBlock (ry (vtxOf i))]
    have hblocks_len : blocks.length = 2 * n := by
      simp only [blocks, List.length_flatMap, List.map_const', List.length_cons, List.length_nil,
        List.sum_replicate, List.length_range, smul_eq_mul]
      omega
    have hblocks_each : ∀ blk ∈ blocks, blk.length = 2 * n := by
      intro blk hblk
      obtain ⟨i, _, hmem⟩ := List.mem_flatMap.mp hblk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hmkLen _ (le_of_lt (hrx_lt (vtxOf i)))
      · exact hmkLen _ (le_of_lt (hry_lt (vtxOf i)))
    have hblocks_get_rc : ∀ (i : ℕ) (hi : i < n),
        blocks[2 * i]'(by omega) = mkBlock (rx (vtxOf i)) ∧
        blocks[2 * i + 1]'(by omega) = mkBlock (ry (vtxOf i)) := by
      intro i hi
      have hflat : ∀ (l : List ℕ) (f g : ℕ → List Bool) (j : ℕ) (hj : j < l.length),
          (l.flatMap fun x ↦ [f x, g x])[2 * j]'(by
            simp [List.length_flatMap]; omega) = f (l[j]'hj) ∧
          (l.flatMap fun x ↦ [f x, g x])[2 * j + 1]'(by
            simp [List.length_flatMap]; omega) = g (l[j]'hj) := by
        intro l f g
        induction l with
        | nil => intro j hj; simp at hj
        | cons x xs ih =>
          intro j hj
          cases j with
          | zero => simp
          | succ j' =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              show 2 * (j' + 1) = (2 * j') + 2 by omega,
              List.getElem_cons_succ]
            exact ih j' (by simpa using hj)
      have hr := hflat (List.range n) (fun i ↦ mkBlock (rx (vtxOf i)))
        (fun i ↦ mkBlock (ry (vtxOf i))) i (by simpa using hi)
      simp only [List.getElem_range] at hr
      exact hr
    refine ⟨blocks.flatten, ?_, fun k ↦ ?_⟩
    · have hflen : blocks.flatten.length = (2 * n) * (2 * n) := by
        rw [List.length_flatten]
        have hmap : blocks.map List.length = List.replicate blocks.length (2 * n) :=
          List.eq_replicate_iff.mpr ⟨by simp, fun l hl ↦ by
            obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hl; exact hblocks_each blk hblk⟩
        rw [hmap, List.sum_replicate, smul_eq_mul, hblocks_len]
      rw [hflen]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith
    · have hrow_val : ∀ (i : ℕ) (hi : i < n),
          gridRowOf (blocks.flatten ++ List.replicate k false) n i = rx (vtxOf i) := by
        intro i hi
        unfold gridRowOf
        have hs := slice_countP_block (2 * n) blocks hblocks_each (2 * i) (by omega) k
        rw [hs, (hblocks_get_rc i hi).1, hmkCnt _ (le_of_lt (hrx_lt (vtxOf i)))]
      have hcol_val : ∀ (i : ℕ) (hi : i < n),
          gridColOf (blocks.flatten ++ List.replicate k false) n i = ry (vtxOf i) := by
        intro i hi
        unfold gridColOf
        have hs := slice_countP_block (2 * n) blocks hblocks_each (2 * i + 1) (by omega) k
        rw [hs, (hblocks_get_rc i hi).2, hmkCnt _ (le_of_lt (hry_lt (vtxOf i)))]
      unfold checkGridThreeColors
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨(atMostThreeColors_iff_usedColorsSorted inst).mp h3col, ?_⟩, ?_⟩
      · intro i hi j hj
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          rw [hrow_val i hi, hrow_val j hj, hcol_val i hi, hcol_val j hj]
          by_contra hnot
          push Not at hnot
          have hxEq := (hrx_eq (vtxOf i) (vtxOf j)).mp hnot.1
          have hyEq := (hry_eq (vtxOf i) (vtxOf j)).mp hnot.2
          have heq : e (vtxOf i) = e (vtxOf j) := Prod.ext hxEq hyEq
          have hveq : vtxOf i = vtxOf j := e.injective heq
          have hval : V[i]'hi = V[j]'hj := by
            have hi' : i < n := hi
            have hj' : j < n := hj
            have hsub := congrArg Subtype.val hveq
            simp only [vtxOf, hi', hj', ↓reduceDIte] at hsub
            exact hsub
          have hfin := List.nodup_iff_injective_getElem.mp inst.graph.nodup_distinctVertices
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hval
          exact hij (congrArg Fin.val hfin)
      · intro i hi j hj
        have hi' : i < n := hi
        have hj' : j < n := hj
        rw [hrow_val i hi', hrow_val j hj', hcol_val i hi', hcol_val j hj']
        have hgi : V.getD i 0 = (vtxOf i).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          simp only [vtxOf, hi', ↓reduceDIte]; rfl
        have hgj : V.getD j 0 = (vtxOf j).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          simp only [vtxOf, hj', ↓reduceDIte]; rfl
        rw [hgi, hgj]
        have hiff : inst.graph.adjBool (vtxOf i).1 (vtxOf j).1 = true ↔
            gridAdjBool (rx (vtxOf i)) (ry (vtxOf i)) (rx (vtxOf j)) (ry (vtxOf j)) = true := by
          rw [inst.graph.adjBool_eq_true_iff (vtxOf i).1 (vtxOf j).1, hcomp_adj]
          exact e.map_rel_iff'.symm
        cases hl : inst.graph.adjBool (vtxOf i).1 (vtxOf j).1 <;>
          cases hr : gridAdjBool (rx (vtxOf i)) (ry (vtxOf i)) (rx (vtxOf j)) (ry (vtxOf j)) <;>
          simp_all

/-- `MiniaturePaintingLang` restricted to 3-color grid graphs lies in `NP`. -/
theorem miniaturePainting_grid_threeColors_mem_NP :
    MiniaturePaintingLang (fun inst ↦ IsGridGraph inst.graph.induced ∧ AtMostThreeColors inst) ∈
      Cslib.Complexity.NP encPaintingDecisionInstance :=
  miniaturePainting_mem_NP_of_npPred
    (4 * Polynomial.X ^ 2)
    checkGridThreeColors
    computableInPolyTime_checkGridThreeColors
    checkGridThreeColors_sound
    checkGridThreeColors_complete

end Papers.arxiv_2602_00690
