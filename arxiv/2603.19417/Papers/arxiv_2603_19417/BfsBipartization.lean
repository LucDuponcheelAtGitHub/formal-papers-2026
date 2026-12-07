module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2603_19417.BipartiteADMM
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# BFS-Based Bipartization Algorithm and Cycle-Parity Characterization

This module formalizes Algorithm 2 (`main.tex` lines 631--663)
from Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin, *Automating Reformulation for Parallel ADMM*
(`arXiv:2603.19417v1`), together with its soundness, zero-subdivision characterization on bipartite
graphs (`main.tex` line 1234), odd-cycle edge-subdivision property, and concrete test instances.

## Main declarations

- `Papers.«arxiv-2603.19417».BfsState`: partial 2-coloring (`Option Bool`) and edge-subdivision
  map (`G.edgeSet → Bool × Bool`) maintained by Algorithm 2.
- `Papers.«arxiv-2603.19417».bfsBipartize`, `Papers.«arxiv-2603.19417».bfsColor`,
  `Papers.«arxiv-2603.19417».bfsEdgeMap`: executable FIFO BFS-based bipartization procedure over
  arbitrary vertex orderings and neighbor lists.
- `Papers.«arxiv-2603.19417».bfsBipartize_isSome`,
  `Papers.«arxiv-2603.19417».isEdgeBipartization_bfs`,
  `Papers.«arxiv-2603.19417».isBipartiteWith_bfs`,
  `Papers.«arxiv-2603.19417».isFullBipartition_bfs`: total vertex assignment and bipartition
  soundness of Algorithm 2.
- `Papers.«arxiv-2603.19417».bfsEdgeMap_eq_false_of_isBipartite`,
  `Papers.«arxiv-2603.19417».isBipartite_iff_bfsEdgeMap_eq_false`: Algorithm 2 subdivides zero
  edges if and only if the input graph is bipartite (`main.tex` line 1234).
- `Papers.«arxiv-2603.19417».exists_mem_edges_bfsEdgeMap_of_odd_walk`: every odd closed walk
  contains at least one edge subdivided by Algorithm 2.

## Source correspondence

- `main.tex` Algorithm 2 (lines 631--663):
  `BfsState`, `bfsVisitStep`, `bfsVisitNeighbors`, `bfsQueueLoop`, `bfsOuterLoop`, `bfsBipartize`,
  `isEdgeBipartization_bfs`, `isBipartiteWith_bfs`, `isFullBipartition_bfs`.
- `main.tex` Section 3.4 (line 1234) and Section 2.3 (line 518):
  `bfsEdgeMap_eq_false_of_isBipartite`, `isBipartite_iff_bfsEdgeMap_eq_false`,
  `exists_mem_edges_bfsEdgeMap_of_odd_walk`.
-/

public section

namespace Papers.arxiv_2603_19417

/-! ### Algorithm 2: Executable FIFO BFS Bipartization State and Procedures -/

section BfsDefinition

/-- Mutable state of Algorithm 2 (`main.tex` line 640):
`color v = none` corresponds to `-1` (unvisited), `some false` to `0` (`L`), `some true` to `1`
(`R`), and `edgeMap e` records `(subdivide?, side)`. -/
@[ext]
structure BfsState {V : Type*} (G : SimpleGraph V) where
  /-- Node partition `none` (-1), `some false` (0 / left), or `some true` (1 / right). -/
  color : V → Option Bool
  /-- Edge decision `(subdivide?, subdivisionSide?)` (`(false, false)` initially). -/
  edgeMap : G.edgeSet → Bool × Bool

/-- Initial uncolored state `c(v) = -1`, `σ(e) = (0, 0)` (`main.tex` line 640). -/
def BfsState.init {V : Type*} (G : SimpleGraph V) : BfsState G where
  color := fun _ ↦ none
  edgeMap := fun _ ↦ (false, false)

@[simp]
theorem BfsState.init_color {V : Type*} (G : SimpleGraph V) (v : V) :
    (BfsState.init G).color v = none := by rfl

@[simp]
theorem BfsState.init_edgeMap {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (BfsState.init G).edgeMap e = (false, false) := by rfl

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Single neighbor-inspection step (`main.tex` lines 650--655) from popped vertex `u` of color
`p` to candidate neighbor `w`. -/
def bfsVisitStep (u : V) (p : Bool) (w : V) (st : BfsState G) (acc : List V) :
    BfsState G × List V :=
  if hadj : G.Adj u w then
    match st.color w with
    | none => ({ st with color := Function.update st.color w (some (!p)) }, acc ++ [w])
    | some cw =>
        let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
        if cw = p ∧ st.edgeMap e = (false, false) then
          ({ st with edgeMap := Function.update st.edgeMap e (true, !p) }, acc)
        else (st, acc)
  else (st, acc)

/-- Inner neighbor scan of Algorithm 2 (`main.tex` lines 649--656) from popped vertex `u` with
color `p`, visiting neighbor list `ws` in order and returning `(st', appendedQueue)`. -/
def bfsVisitNeighbors (u : V) (p : Bool) :
    List V → BfsState G → List V → BfsState G × List V
  | [], st, acc => (st, acc)
  | w :: ws, st, acc =>
      let res := bfsVisitStep u p w st acc
      bfsVisitNeighbors u p ws res.1 res.2

private theorem bfsVisitStep_color_isSome {u : V} {p : Bool} {w : V} {st : BfsState G}
    {acc : List V} {v : V} (hv : (st.color v).isSome = true) :
    (bfsVisitStep u p w st acc).1.color v = st.color v ∧
      ((bfsVisitStep u p w st acc).1.color v).isSome = true := by
  dsimp [bfsVisitStep]
  split_ifs with hadj
  · cases hcw : st.color w with
    | none =>
      have hne : v ≠ w := fun hvw ↦ by subst hvw; simp [hcw] at hv
      simp [Function.update_of_ne hne, hv]
    | some cw =>
      dsimp only
      split_ifs <;> simp [hv]
  · simp [hv]

private theorem bfsVisitNeighbors_color_isSome {u : V} {p : Bool} {ws : List V}
    {st : BfsState G} {acc : List V} {v : V} (hv : (st.color v).isSome = true) :
    (bfsVisitNeighbors u p ws st acc).1.color v = st.color v ∧
      ((bfsVisitNeighbors u p ws st acc).1.color v).isSome = true := by
  induction ws generalizing st acc with
  | nil => exact ⟨rfl, hv⟩
  | cons w ws ih =>
    dsimp [bfsVisitNeighbors]
    obtain ⟨h1, h2⟩ := bfsVisitStep_color_isSome (u := u) (p := p) (w := w) (acc := acc) hv
    obtain ⟨ih1, ih2⟩ := ih h2
    exact ⟨ih1.trans h1, ih2⟩

private theorem bfsVisitStep_uncolored_sub {u : V} {p : Bool} {w : V} {st : BfsState G}
    {acc : List V} [Fintype V] :
    Finset.univ.filter (fun v : V ↦ ((bfsVisitStep u p w st acc).1.color v).isNone) ⊆
      Finset.univ.filter (fun v : V ↦ (st.color v).isNone) := by
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none] at hv ⊢
  by_contra hsome
  have hst : (st.color v).isSome = true := by cases h : st.color v <;> simp_all
  have heq := (bfsVisitStep_color_isSome (u := u) (p := p) (w := w) (acc := acc) hst).1
  rw [hv] at heq; rw [heq] at hsome; exact hsome rfl

private theorem bfsVisitNeighbors_uncolored_sub {u : V} {p : Bool} {ws : List V}
    {st : BfsState G} {acc : List V} [Fintype V] :
    Finset.univ.filter (fun v : V ↦ ((bfsVisitNeighbors u p ws st acc).1.color v).isNone) ⊆
      Finset.univ.filter (fun v : V ↦ (st.color v).isNone) := by
  induction ws generalizing st acc with
  | nil => exact Finset.Subset.rfl
  | cons w ws ih =>
    exact ih.trans bfsVisitStep_uncolored_sub

private theorem bfsVisitStep_acc_mem_or {u : V} {p : Bool} {w : V} {st : BfsState G}
    {acc : List V} {x : V} (hx : x ∈ (bfsVisitStep u p w st acc).2) :
    x ∈ acc ∨ (x = w ∧ st.color w = none ∧ ((bfsVisitStep u p w st acc).1.color x).isSome) := by
  dsimp [bfsVisitStep] at hx ⊢
  split_ifs at hx with hadj
  · cases hcw : st.color w with
    | none =>
      rw [hcw] at hx
      rcases List.mem_append.mp hx with hacc | hw
      · exact Or.inl hacc
      · simp only [List.mem_singleton] at hw
        subst hw
        exact Or.inr ⟨rfl, rfl, by simp [hadj]⟩
    | some _ =>
      rw [hcw] at hx
      dsimp only at hx; split_ifs at hx <;> exact Or.inl hx
  · exact Or.inl hx

private theorem bfsVisitNeighbors_acc_mem_or {u : V} {p : Bool} {ws : List V}
    {st : BfsState G} {acc : List V} {x : V}
    (hx : x ∈ (bfsVisitNeighbors u p ws st acc).2) :
    x ∈ acc ∨ (x ∈ ws ∧ st.color x = none ∧
      ((bfsVisitNeighbors u p ws st acc).1.color x).isSome = true) := by
  induction ws generalizing st acc with
  | nil => exact Or.inl hx
  | cons w ws ih =>
    dsimp [bfsVisitNeighbors] at hx
    rcases ih hx with hstep | ⟨hxws, hnone, hsome⟩
    · rcases bfsVisitStep_acc_mem_or hstep with hacc | ⟨rfl, hcw, hsome1⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨List.mem_cons_self, hcw,
          (bfsVisitNeighbors_color_isSome (u := u) (p := p) (ws := ws) hsome1).2⟩
    · have hnone0 : st.color x = none := by
        by_contra hne
        have hst : (st.color x).isSome = true := by cases hc : st.color x <;> simp_all
        have heq := (bfsVisitStep_color_isSome (u := u) (p := p) (w := w) (acc := acc) hst).1
        rw [hnone] at heq; rw [heq] at hne; exact hne rfl
      exact Or.inr ⟨List.mem_cons_of_mem _ hxws, hnone0, hsome⟩

private theorem bfsVisitNeighbors_measure_lt [Fintype V] {u : V} {p : Bool} {ws : List V}
    {st : BfsState G} {q : List V} :
    Prod.Lex (· < ·) (· < ·)
      ((Finset.univ.filter (fun v : V ↦
          ((bfsVisitNeighbors u p ws st []).1.color v).isNone)).card,
        (q ++ (bfsVisitNeighbors u p ws st []).2).length)
      ((Finset.univ.filter (fun v : V ↦ (st.color v).isNone)).card, (u :: q).length) := by
  have hsub := bfsVisitNeighbors_uncolored_sub (u := u) (p := p) (ws := ws) (st := st) (acc := [])
  cases hlist : (bfsVisitNeighbors u p ws st []).2 with
  | nil =>
    rcases lt_or_eq_of_le (Finset.card_le_card hsub) with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; refine Prod.Lex.right _ (by simp)
  | cons x _ =>
    have hx : x ∈ (bfsVisitNeighbors u p ws st []).2 := by simp [hlist]
    rcases bfsVisitNeighbors_acc_mem_or hx with hnil | ⟨_, hnone, hsome⟩
    · simp at hnil
    · have hssub : Finset.univ.filter
          (fun v : V ↦ ((bfsVisitNeighbors u p ws st []).1.color v).isNone) ⊂
          Finset.univ.filter (fun v : V ↦ (st.color v).isNone) := by
        refine ⟨hsub, fun hback ↦ ?_⟩
        have hx2 := hback (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hnone]⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none] at hx2
        rw [hx2] at hsome; simp at hsome
      exact Prod.Lex.left _ _ (Finset.card_lt_card hssub)

/-- Inner BFS `while` loop (`main.tex` lines 646--657) processing FIFO queue `q` with neighbor lists
`nbrs`. -/
def bfsQueueLoop [Fintype V] (nbrs : V → List V) (q : List V) (st : BfsState G) : BfsState G :=
  match q with
  | [] => st
  | u :: qrest =>
      let p := (st.color u).getD false
      let res := bfsVisitNeighbors u p (nbrs u) st []
      bfsQueueLoop nbrs (qrest ++ res.2) res.1
termination_by ((Finset.univ.filter (fun v : V ↦ (st.color v).isNone)).card, q.length)
decreasing_by
  exact bfsVisitNeighbors_measure_lt

/-- Outer connected-component loop (`main.tex` lines 642--660) scanning `verts` and alternating
the component root color `s`. -/
def bfsOuterLoop [Fintype V] (nbrs : V → List V) : List V → Bool → BfsState G → BfsState G
  | [], _, st => st
  | v :: vs, s, st =>
      match st.color v with
      | none =>
          let st0 : BfsState G := { st with color := Function.update st.color v (some s) }
          let st1 := bfsQueueLoop nbrs [v] st0
          bfsOuterLoop nbrs vs (!s) st1
      | some _ => bfsOuterLoop nbrs vs s st

end BfsDefinition

section BfsEntryPoints

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Algorithm 2 (`main.tex` lines 635--663) on finite graph `G`
with vertex traversal order `verts` and neighbor-list oracle `nbrs`. -/
def bfsBipartize (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (nbrs : V → List V) : BfsState G :=
  bfsOuterLoop nbrs verts false (BfsState.init G)

/-- Decoded vertex color assignment $V \to \mathrm{Bool}$ produced by Algorithm 2. -/
def bfsColor (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (nbrs : V → List V) (v : V) : Bool :=
  ((bfsBipartize G verts nbrs).color v).getD false

/-- Decoded edge-subdivision map $E \to \mathrm{Bool} \times \mathrm{Bool}$ produced by
Algorithm 2. -/
def bfsEdgeMap (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (nbrs : V → List V) : G.edgeSet → Bool × Bool :=
  (bfsBipartize G verts nbrs).edgeMap

end BfsEntryPoints

section BfsAPI

theorem bfsVisitStep_of_adj_none {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u w : V} {p : Bool} {st : BfsState G} {acc : List V}
    (hadj : G.Adj u w) (hc : st.color w = none) :
    bfsVisitStep u p w st acc =
      ({ st with color := Function.update st.color w (some (!p)) }, acc ++ [w]) := by
  dsimp [bfsVisitStep]
  simp [hadj, hc]

theorem bfsVisitNeighbors_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (u : V) (p : Bool) (st : BfsState G) (acc : List V) :
    bfsVisitNeighbors u p [] st acc = (st, acc) := by rfl

theorem bfsVisitNeighbors_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (u : V) (p : Bool) (w : V) (ws : List V) (st : BfsState G) (acc : List V) :
    bfsVisitNeighbors u p (w :: ws) st acc =
      bfsVisitNeighbors u p ws
        (bfsVisitStep u p w st acc).1 (bfsVisitStep u p w st acc).2 := by rfl

theorem bfsQueueLoop_nil {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (nbrs : V → List V) (st : BfsState G) :
    bfsQueueLoop nbrs [] st = st := by
  refine @bfsQueueLoop.induct_unfolding V _ G _ _ nbrs (fun q st0 res ↦ q = [] → res = st0)
    (fun _ _ ↦ rfl) (fun _ _ _ _ h ↦ by cases h) [] st rfl

theorem bfsQueueLoop_cons {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (nbrs : V → List V) (u : V) (qrest : List V) (st : BfsState G) :
    bfsQueueLoop nbrs (u :: qrest) st =
      bfsQueueLoop nbrs
        (qrest ++ (bfsVisitNeighbors u ((st.color u).getD false) (nbrs u) st []).2)
        (bfsVisitNeighbors u ((st.color u).getD false) (nbrs u) st []).1 := by
  refine @bfsQueueLoop.induct_unfolding V _ G _ _ nbrs
    (fun q st0 res ↦ ∀ u' qr', q = u' :: qr' → res = bfsQueueLoop nbrs
      (qr' ++ (bfsVisitNeighbors u' ((st0.color u').getD false) (nbrs u') st0 []).2)
      (bfsVisitNeighbors u' ((st0.color u').getD false) (nbrs u') st0 []).1)
    (fun _ _ _ h ↦ by cases h) (fun _ _ _ _ u' qr' h ↦ by cases h; rfl)
    (u :: qrest) st u qrest rfl

theorem bfsOuterLoop_nil {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (nbrs : V → List V) (s : Bool) (st : BfsState G) :
    bfsOuterLoop nbrs [] s st = st := by rfl

theorem bfsOuterLoop_cons {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (nbrs : V → List V) (v : V) (vs : List V) (s : Bool) (st : BfsState G) :
    bfsOuterLoop nbrs (v :: vs) s st =
      match st.color v with
      | none =>
          bfsOuterLoop nbrs vs (!s)
            (bfsQueueLoop nbrs [v] { st with color := Function.update st.color v (some s) })
      | some _ => bfsOuterLoop nbrs vs s st := by rfl

theorem bfsBipartize_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (nbrs : V → List V) :
    bfsBipartize G verts nbrs = bfsOuterLoop nbrs verts false (BfsState.init G) := by rfl

theorem bfsColor_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (verts : List V) (nbrs : V → List V) (v : V) :
    bfsColor G verts nbrs v = ((bfsBipartize G verts nbrs).color v).getD false := by rfl

private theorem bfsVisitNeighbors_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : V) (p : Bool) (ws : List V) (st : BfsState G) (st' : BfsState H)
    (acc : List V) (acc' : List W)
    (hcol : ∀ v, st.color v = st'.color (e v))
    (hedg : ∀ ed : G.edgeSet, st.edgeMap ed = st'.edgeMap ⟨Sym2.map e ed.1, by
      rcases ed with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
        simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr (G.mem_edgeSet.mp hs)⟩)
    (hacc : acc' = acc.map e) :
    let rG := bfsVisitNeighbors u p ws st acc
    let rH := bfsVisitNeighbors (e u) p (ws.map e) st' acc'
    (∀ v, rG.1.color v = rH.1.color (e v)) ∧
      (∀ ed : G.edgeSet, rG.1.edgeMap ed = rH.1.edgeMap ⟨Sym2.map e ed.1, by
        rcases ed with ⟨s, hs⟩
        induction s using Sym2.ind with | _ a b =>
          simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr (G.mem_edgeSet.mp hs)⟩) ∧
      rH.2 = rG.2.map e := by
  induction ws generalizing st st' acc acc' with
  | nil =>
    change (∀ v, st.color v = st'.color (e v)) ∧
      (∀ ed : G.edgeSet, st.edgeMap ed = st'.edgeMap _) ∧ acc' = acc.map e
    exact ⟨hcol, hedg, hacc⟩
  | cons w ws ih =>
    change let resG := bfsVisitStep u p w st acc
      let resH := bfsVisitStep (e u) p (e w) st' acc'
      let rG := bfsVisitNeighbors u p ws resG.1 resG.2
      let rH := bfsVisitNeighbors (e u) p (ws.map e) resH.1 resH.2
      (∀ v, rG.1.color v = rH.1.color (e v)) ∧
        (∀ ed : G.edgeSet, rG.1.edgeMap ed = rH.1.edgeMap _) ∧ rH.2 = rG.2.map e
    have hstep :
        let sG := bfsVisitStep u p w st acc
        let sH := bfsVisitStep (e u) p (e w) st' acc'
        (∀ v, sG.1.color v = sH.1.color (e v)) ∧
          (∀ ed : G.edgeSet, sG.1.edgeMap ed = sH.1.edgeMap ⟨Sym2.map e ed.1, by
            rcases ed with ⟨s, hs⟩
            induction s using Sym2.ind with | _ a b =>
              simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr (G.mem_edgeSet.mp hs)⟩) ∧
          sH.2 = sG.2.map e := by
      have hG_def : bfsVisitStep u p w st acc =
          if hadj : G.Adj u w then
            match st.color w with
            | none => ({ st with color := Function.update st.color w (some (!p)) }, acc ++ [w])
            | some cw =>
                let e₀ : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
                if cw = p ∧ st.edgeMap e₀ = (false, false) then
                  ({ st with edgeMap := Function.update st.edgeMap e₀ (true, !p) }, acc)
                else (st, acc)
          else (st, acc) := rfl
      have hH_def : bfsVisitStep (e u) p (e w) st' acc' =
          if hadj : H.Adj (e u) (e w) then
            match st'.color (e w) with
            | none =>
                ({ st' with color := Function.update st'.color (e w) (some (!p)) },
                  acc' ++ [e w])
            | some cw =>
                let e₀ : H.edgeSet := ⟨s(e u, e w), H.mem_edgeSet.mpr hadj⟩
                if cw = p ∧ st'.edgeMap e₀ = (false, false) then
                  ({ st' with edgeMap := Function.update st'.edgeMap e₀ (true, !p) }, acc')
                else (st', acc')
          else (st', acc') := rfl
      rw [hG_def, hH_def]
      by_cases hadj : G.Adj u w
      · have hadj' : H.Adj (e u) (e w) := e.map_rel_iff.mpr hadj
        simp only [hadj, hadj', ↓reduceDIte]
        rw [← hcol w]
        cases hcw : st.color w with
        | none =>
          refine ⟨fun v ↦ ?_, fun ed ↦ hedg ed, by subst hacc; simp⟩
          by_cases hvw : v = w
          · subst hvw; simp
          · have hevw : e v ≠ e w := fun h ↦ hvw (e.injective h)
            simp [Function.update_of_ne hvw, Function.update_of_ne hevw, hcol v]
        | some cw =>
          dsimp only
          let ed₀ : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
          let ed₀' : H.edgeSet := ⟨s(e u, e w), H.mem_edgeSet.mpr hadj'⟩
          have hed_eq : st.edgeMap ed₀ = st'.edgeMap ed₀' := hedg ed₀
          rw [hed_eq]
          split_ifs with hcond
          · refine ⟨hcol, fun ed ↦ ?_, hacc⟩
            by_cases he : ed = ed₀
            · subst he; simp [ed₀]
            · have he' : (⟨Sym2.map e ed.1, by
                  rcases ed with ⟨s, hs⟩
                  induction s using Sym2.ind with | _ a b =>
                    simpa [SimpleGraph.mem_edgeSet] using
                      e.map_rel_iff.mpr (G.mem_edgeSet.mp hs)⟩ : H.edgeSet) ≠ ed₀' := by
                intro h
                apply he
                ext1
                have hmap := congrArg Subtype.val h
                change Sym2.map e ed.1 = s(e u, e w) at hmap
                rw [show s(e u, e w) = Sym2.map e s(u, w) from rfl] at hmap
                exact (Sym2.map.injective e.injective) hmap
              change Function.update st.edgeMap ed₀ (true, !p) ed =
                Function.update st'.edgeMap ed₀' (true, !p) _
              rw [Function.update_of_ne he, Function.update_of_ne he', hedg ed]
          · exact ⟨hcol, hedg, hacc⟩
      · have hadj' : ¬ H.Adj (e u) (e w) := fun h ↦ hadj (e.map_rel_iff.mp h)
        simp only [hadj, hadj', ↓reduceDIte]
        exact ⟨hcol, hedg, hacc⟩
    exact ih _ _ _ _ hstep.1 hstep.2.1 hstep.2.2

private theorem bfsQueueLoop_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (nbrsG : V → List V) (nbrsH : W → List W)
    (hnbr : ∀ u, nbrsH (e u) = (nbrsG u).map e) :
    ∀ (q : List V) (st : BfsState G) (st' : BfsState H),
      (∀ v, st.color v = st'.color (e v)) →
      (∀ ed : G.edgeSet, st.edgeMap ed = st'.edgeMap ⟨Sym2.map e ed.1, by
        rcases ed with ⟨s, hs⟩
        induction s using Sym2.ind with | _ a b =>
          simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr (G.mem_edgeSet.mp hs)⟩) →
      (∀ v, (bfsQueueLoop nbrsG q st).color v = (bfsQueueLoop nbrsH (q.map e) st').color (e v)) ∧
        (∀ ed : G.edgeSet, (bfsQueueLoop nbrsG q st).edgeMap ed =
          (bfsQueueLoop nbrsH (q.map e) st').edgeMap ⟨Sym2.map e ed.1, by
            rcases ed with ⟨s, hs⟩
            induction s using Sym2.ind with | _ a b =>
              simpa [SimpleGraph.mem_edgeSet] using
                e.map_rel_iff.mpr (G.mem_edgeSet.mp hs)⟩) := by
  intro q st st' hcol hedg
  fun_induction bfsQueueLoop nbrsG q st generalizing st' with
  | case1 st =>
    rw [List.map_nil, bfsQueueLoop_nil]
    exact ⟨hcol, hedg⟩
  | case2 st u qrest p res ih =>
    rw [List.map_cons, bfsQueueLoop_cons]
    have hpu : p = (st'.color (e u)).getD false := by simp only [p]; rw [← hcol u]
    have hvisit := bfsVisitNeighbors_map e u p (nbrsG u) st st' [] [] hcol hedg rfl
    rw [← hnbr u] at hvisit
    have ih' := ih (bfsVisitNeighbors (e u) p (nbrsH (e u)) st' []).1 hvisit.1 hvisit.2.1
    rw [List.map_append, ← hvisit.2.2] at ih'
    simpa [← hpu] using ih'

private theorem bfsOuterLoop_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (nbrsG : V → List V) (nbrsH : W → List W)
    (hnbr : ∀ u, nbrsH (e u) = (nbrsG u).map e) :
    ∀ (vs : List V) (s : Bool) (st : BfsState G) (st' : BfsState H),
      (∀ v, st.color v = st'.color (e v)) →
      (∀ ed : G.edgeSet, st.edgeMap ed = st'.edgeMap ⟨Sym2.map e ed.1, by
        rcases ed with ⟨s0, hs0⟩
        induction s0 using Sym2.ind with | _ a b =>
          simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr (G.mem_edgeSet.mp hs0)⟩) →
      (∀ v, (bfsOuterLoop nbrsG vs s st).color v =
        (bfsOuterLoop nbrsH (vs.map e) s st').color (e v)) := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hcol _ v; exact hcol v
  | cons v₀ vs ih =>
    intro s st st' hcol hedg v
    change (match st.color v₀ with
      | none => bfsOuterLoop nbrsG vs (!s)
          (bfsQueueLoop nbrsG [v₀] { st with color := Function.update st.color v₀ (some s) })
      | some _ => bfsOuterLoop nbrsG vs s st).color v =
      (match st'.color (e v₀) with
      | none => bfsOuterLoop nbrsH (vs.map e) (!s)
          (bfsQueueLoop nbrsH [e v₀]
            { st' with color := Function.update st'.color (e v₀) (some s) })
      | some _ => bfsOuterLoop nbrsH (vs.map e) s st').color (e v)
    rw [← hcol v₀]
    cases hc : st.color v₀ with
    | none =>
      let st1 : BfsState G := { st with color := Function.update st.color v₀ (some s) }
      let st1' : BfsState H :=
        { st' with color := Function.update st'.color (e v₀) (some s) }
      have hcol1 : ∀ w, st1.color w = st1'.color (e w) := fun w ↦ by
        by_cases hw : w = v₀
        · subst hw; simp [st1, st1']
        · simp [st1, st1', Function.update_of_ne hw,
            Function.update_of_ne (fun h ↦ hw (e.injective h)), hcol w]
      have hq := bfsQueueLoop_map e nbrsG nbrsH hnbr [v₀] st1 st1' hcol1 hedg
      exact ih (!s) (bfsQueueLoop nbrsG [v₀] st1) (bfsQueueLoop nbrsH [e v₀] st1')
        hq.1 hq.2 v
    | some _ => exact ih s st st' hcol hedg v

theorem bfsColor_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (vertsG : List V) (vertsH : List W) (nbrsG : V → List V) (nbrsH : W → List W)
    (hverts : vertsH = vertsG.map e) (hnbr : ∀ u, nbrsH (e u) = (nbrsG u).map e) (v : V) :
    bfsColor G vertsG nbrsG v = bfsColor H vertsH nbrsH (e v) := by
  subst hverts
  exact congrArg (fun x ↦ Option.getD x false)
    (bfsOuterLoop_map e nbrsG nbrsH hnbr vertsG false (BfsState.init G) (BfsState.init H)
      (fun _ ↦ rfl) (fun _ ↦ rfl) v)

end BfsAPI

/-! ### Invariants, Bipartition Soundness, and Zero-Subdivision Characterization -/

section BfsProofs

private structure BfsInv {V : Type*} (G : SimpleGraph V) (q : List V) (st : BfsState G) : Prop where
  q_colored : ∀ v ∈ q, (st.color v).isSome = true
  q_nodup : q.Nodup
  finished_nbrs : ∀ u, (st.color u).isSome = true → u ∉ q → ∀ w, G.Adj u w →
    (st.color w).isSome = true
  edge_inv : ∀ (e : G.edgeSet) (u w : V), (e : Sym2 V) = s(u, w) →
    ∀ bu bw : Bool, st.color u = some bu → st.color w = some bw →
      (bu ≠ bw ∧ st.edgeMap e = (false, false)) ∨
        (bu = bw ∧ (st.edgeMap e = (true, !bu) ∨
          (u ∈ q ∧ w ∈ q ∧ st.edgeMap e = (false, false))))
  uncolored_edge : ∀ (e : G.edgeSet) (u w : V), (e : Sym2 V) = s(u, w) →
    (st.color u).isNone = true ∨ (st.color w).isNone = true →
      st.edgeMap e = (false, false)

private structure BfsStepInv {V : Type*} (G : SimpleGraph V) (u : V) (p : Bool)
    (q acc ws : List V) (st : BfsState G) : Prop where
  u_color : st.color u = some p
  qa_nodup : (q ++ acc).Nodup
  u_not_mem : u ∉ q ++ acc
  qa_colored : ∀ v ∈ q ++ acc, (st.color v).isSome = true
  other_finished : ∀ z, (st.color z).isSome = true → z ≠ u → z ∉ q ++ acc →
    ∀ w, G.Adj z w → (st.color w).isSome = true
  u_processed_nbrs : ∀ w, G.Adj u w → w ∉ ws → (st.color w).isSome = true
  step_edge : ∀ (e : G.edgeSet) (a b : V), (e : Sym2 V) = s(a, b) →
    ∀ ba bb : Bool, st.color a = some ba → st.color b = some bb →
      (ba ≠ bb ∧ st.edgeMap e = (false, false)) ∨
        (ba = bb ∧ (st.edgeMap e = (true, !ba) ∨
          (st.edgeMap e = (false, false) ∧
            ((a ∈ q ++ acc ∧ b ∈ q ++ acc) ∨
              (a = u ∧ b ∈ ws) ∨ (b = u ∧ a ∈ ws)))))
  uncolored_edge : ∀ (e : G.edgeSet) (a b : V), (e : Sym2 V) = s(a, b) →
    (st.color a).isNone = true ∨ (st.color b).isNone = true →
      st.edgeMap e = (false, false)

private lemma bfsStepInv_init {V : Type*} {G : SimpleGraph V} {u : V} {q : List V}
    {st : BfsState G} (hinv : BfsInv G (u :: q) st)
    {nbrs_u : List V} (hnbr : ∀ w, w ∈ nbrs_u ↔ G.Adj u w) :
    BfsStepInv G u ((st.color u).getD false) q [] nbrs_u st := by
  have hu_some : (st.color u).isSome = true := hinv.q_colored u List.mem_cons_self
  have hu_eq : st.color u = some ((st.color u).getD false) := by
    cases h : st.color u <;> simp_all
  have hnd := List.nodup_cons.mp hinv.q_nodup
  refine ⟨hu_eq, by simpa using hnd.2, by simpa using hnd.1, ?_, ?_, ?_, ?_, hinv.uncolored_edge⟩
  · intro v hv; simp only [List.append_nil] at hv
    exact hinv.q_colored v (List.mem_cons_of_mem u hv)
  · intro z hz hzu hzq w hadj
    have hnot : z ∉ u :: q := by simp only [List.append_nil] at hzq; simp [hzu, hzq]
    exact hinv.finished_nbrs z hz hnot w hadj
  · intro w hadj hnot; exact absurd ((hnbr w).mpr hadj) hnot
  · intro e a b he ba bb ha hb
    rcases hinv.edge_inv e a b he ba bb ha hb with hdiff | ⟨heq, hsplit | ⟨haq, hbq, h0⟩⟩
    · exact Or.inl hdiff
    · exact Or.inr ⟨heq, Or.inl hsplit⟩
    · refine Or.inr ⟨heq, Or.inr ⟨h0, ?_⟩⟩
      simp only [List.append_nil]
      rcases List.mem_cons.mp haq with rfl | ha' <;> rcases List.mem_cons.mp hbq with rfl | hb'
      · exact False.elim ((G.mem_edgeSet.mp (he ▸ e.2)).ne rfl)
      · exact Or.inr (Or.inl ⟨rfl, (hnbr b).mpr (G.mem_edgeSet.mp (he ▸ e.2))⟩)
      · exact Or.inr (Or.inr ⟨rfl, (hnbr a).mpr (G.mem_edgeSet.mp (he ▸ e.2)).symm⟩)
      · exact Or.inl ⟨ha', hb'⟩

private lemma bfsStepInv_cons_color_none {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {p : Bool} {q acc : List V} {w : V} {ws : List V} {st : BfsState G}
    (h : BfsStepInv G u p q acc (w :: ws) st) (_hadj : G.Adj u w) (hcw : st.color w = none) :
    let st' : BfsState G := { st with color := Function.update st.color w (some (!p)) }
    BfsStepInv G u p q (acc ++ [w]) ws st' := by
  have hw_not_qa : w ∉ q ++ acc := fun hm ↦ by have hs := h.qa_colored w hm; simp [hcw] at hs
  have hwu : w ≠ u := fun hEq ↦ by subst hEq; simp [h.u_color] at hcw
  have hnone_step : ∀ (b : V) (e : G.edgeSet), (e : Sym2 V) = s(w, b) →
      ∀ ba bb : Bool, Function.update st.color w (some (!p)) w = some ba →
        Function.update st.color w (some (!p)) b = some bb →
        (ba ≠ bb ∧ st.edgeMap e = (false, false)) ∨
          (ba = bb ∧ (st.edgeMap e = (true, !ba) ∨
            (st.edgeMap e = (false, false) ∧
              ((w ∈ q ++ (acc ++ [w]) ∧ b ∈ q ++ (acc ++ [w])) ∨
                (w = u ∧ b ∈ ws) ∨ (b = u ∧ w ∈ ws))))) := by
    intro b e he ba bb ha hb
    have hbw : b ≠ w := (G.mem_edgeSet.mp (he ▸ e.2)).ne.symm
    have hba : ba = !p := by rw [Function.update_self, Option.some.injEq] at ha; exact ha.symm
    have hst_b : st.color b = some bb := by rwa [Function.update_of_ne hbw] at hb
    have hb_not_fin : b = u ∨ b ∈ q ++ acc := by
      by_contra hnot; push Not at hnot
      have hs := h.other_finished b (by simp [hst_b]) hnot.1 hnot.2 w
        (G.mem_edgeSet.mp (he ▸ e.2)).symm
      simp [hcw] at hs
    have h0 : st.edgeMap e = (false, false) := h.uncolored_edge e w b he (Or.inl (by simp [hcw]))
    rcases hb_not_fin with rfl | hbqa
    · have hbb : bb = p := by rw [h.u_color] at hst_b; exact Option.some.inj hst_b.symm
      refine Or.inl ⟨?_, h0⟩; rw [hba, hbb]; cases p <;> decide
    · by_cases hEq : ba = bb
      · refine Or.inr ⟨hEq, Or.inr ⟨h0, Or.inl ⟨?_, ?_⟩⟩⟩
        · rw [← List.append_assoc]; simp
        · rw [← List.append_assoc]; exact List.mem_append_left [w] hbqa
      · exact Or.inl ⟨hEq, h0⟩
  let st' : BfsState G := { st with color := Function.update st.color w (some (!p)) }
  refine ⟨by simpa [st', Function.update_of_ne hwu.symm] using h.u_color,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.append_assoc]
    exact List.nodup_append'.mpr ⟨h.qa_nodup, List.nodup_singleton w,
      fun x hx hx' ↦ by simp only [List.mem_singleton] at hx'; subst hx'; exact hw_not_qa hx⟩
  · rw [← List.append_assoc, List.mem_append, List.mem_singleton, not_or]
    exact ⟨h.u_not_mem, hwu.symm⟩
  · intro v hv
    rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hv
    rcases hv with hvqa | rfl
    · have hne : v ≠ w := fun hEq ↦ hw_not_qa (hEq ▸ hvqa)
      simpa [st', Function.update_of_ne hne] using h.qa_colored v hvqa
    · simp [Function.update_self]
  · intro z hz hzu hzqa y hyz
    rw [← List.append_assoc, List.mem_append, List.mem_singleton, not_or] at hzqa
    have hz_st : (st.color z).isSome = true := by
      simpa [st', Function.update_of_ne hzqa.2] using hz
    have hy_st := h.other_finished z hz_st hzu hzqa.1 y hyz
    by_cases hyw : y = w
    · subst hyw; simp [Function.update_self]
    · simpa [st', Function.update_of_ne hyw] using hy_st
  · intro y hyu hyws
    by_cases hyw : y = w
    · subst hyw; simp [Function.update_self]
    · simpa [st', Function.update_of_ne hyw] using h.u_processed_nbrs y hyu (by simp [hyw, hyws])
  · intro e a b he ba bb ha hb
    by_cases haw : a = w
    · subst haw; exact hnone_step b e he ba bb ha hb
    · by_cases hbw : b = w
      · subst hbw
        rcases hnone_step a e (he.trans Sym2.eq_swap) bb ba hb ha with
          ⟨hdiff, h0⟩ | ⟨hEq, hsp | ⟨h0, hcases⟩⟩
        · exact Or.inl ⟨hdiff.symm, h0⟩
        · exact Or.inr ⟨hEq.symm, Or.inl (by rwa [← hEq])⟩
        · refine Or.inr ⟨hEq.symm, Or.inr ⟨h0, ?_⟩⟩
          rcases hcases with ⟨hbqa, haqa⟩ | ⟨rfl, haws⟩ | ⟨rfl, hbws⟩
          · exact Or.inl ⟨haqa, hbqa⟩
          · exact Or.inr (Or.inr ⟨rfl, haws⟩)
          · exact Or.inr (Or.inl ⟨rfl, hbws⟩)
      · have ha0 : st.color a = some ba := by simpa [st', Function.update_of_ne haw] using ha
        have hb0 : st.color b = some bb := by simpa [st', Function.update_of_ne hbw] using hb
        rcases h.step_edge e a b he ba bb ha0 hb0 with hdiff | ⟨hEq, hsp | ⟨h0, hcases⟩⟩
        · exact Or.inl hdiff
        · exact Or.inr ⟨hEq, Or.inl hsp⟩
        · refine Or.inr ⟨hEq, Or.inr ⟨h0, ?_⟩⟩
          rcases hcases with ⟨haqa, hbqa⟩ | ⟨rfl, hbws⟩ | ⟨rfl, haws⟩
          · exact Or.inl ⟨by rw [← List.append_assoc]; exact List.mem_append_left _ haqa,
              by rw [← List.append_assoc]; exact List.mem_append_left _ hbqa⟩
          · rcases List.mem_cons.mp hbws with rfl | hbws'
            · exact absurd rfl hbw
            · exact Or.inr (Or.inl ⟨rfl, hbws'⟩)
          · rcases List.mem_cons.mp haws with rfl | haws'
            · exact absurd rfl haw
            · exact Or.inr (Or.inr ⟨rfl, haws'⟩)
  · intro e a b he hor
    have hst_none : (st.color a).isNone = true ∨ (st.color b).isNone = true := by
      rcases hor with ha | hb
      · by_cases haw : a = w
        · subst haw; simp [Function.update_self] at ha
        · left; simpa [st', Function.update_of_ne haw] using ha
      · by_cases hbw : b = w
        · subst hbw; simp [Function.update_self] at hb
        · right; simpa [st', Function.update_of_ne hbw] using hb
    exact h.uncolored_edge e a b he hst_none

private lemma bfsStepInv_bfsVisitStep {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {p : Bool} {q acc : List V} {w : V} {ws : List V}
    {st : BfsState G} (h : BfsStepInv G u p q acc (w :: ws) st) :
    BfsStepInv G u p q (bfsVisitStep u p w st acc).2 ws (bfsVisitStep u p w st acc).1 := by
  dsimp [bfsVisitStep]
  by_cases hadj : G.Adj u w
  · simp only [hadj, ↓reduceDIte]
    cases hcw : st.color w with
    | none =>
      dsimp only
      exact bfsStepInv_cons_color_none h hadj hcw
    | some cw =>
      dsimp only
      let e₀ : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
      split_ifs with hcond
      · refine ⟨h.u_color, h.qa_nodup, h.u_not_mem, h.qa_colored, h.other_finished, ?_, ?_, ?_⟩
        · intro y hyu hyws
          by_cases hyw : y = w
          · subst hyw; simp [hcw]
          · exact h.u_processed_nbrs y hyu (by simp [hyw, hyws])
        · intro e a b he ba bb ha hb
          by_cases hee₀ : e = e₀
          · subst hee₀
            have hpair : (a = u ∧ b = w) ∨ (a = w ∧ b = u) :=
              Sym2.eq_iff.mp (he.symm : s(a, b) = s(u, w))
            have hba : ba = p := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [h.u_color] at ha; exact Option.some.inj ha.symm
              · rw [hcw, hcond.1] at ha; exact Option.some.inj ha.symm
            have hbb : bb = p := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hcw, hcond.1] at hb; exact Option.some.inj hb.symm
              · rw [h.u_color] at hb; exact Option.some.inj hb.symm
            refine Or.inr ⟨hba.trans hbb.symm, Or.inl ?_⟩
            change Function.update st.edgeMap e₀ (true, !p) e₀ = (true, !ba)
            rw [Function.update_self, hba]
          · rcases h.step_edge e a b he ba bb ha hb with hdiff | ⟨hEq, hsp | ⟨h0, hcases⟩⟩
            · refine Or.inl ⟨hdiff.1, ?_⟩
              change Function.update st.edgeMap e₀ (true, !p) e = (false, false)
              rw [Function.update_of_ne hee₀]; exact hdiff.2
            · exact Or.inr ⟨hEq, Or.inl (by
                change Function.update st.edgeMap e₀ (true, !p) e = (true, !ba)
                rwa [Function.update_of_ne hee₀])⟩
            · have h0' : Function.update st.edgeMap e₀ (true, !p) e = (false, false) := by
                rwa [Function.update_of_ne hee₀]
              rcases hcases with ⟨haqa, hbqa⟩ | ⟨rfl, hbws⟩ | ⟨rfl, haws⟩
              · exact Or.inr ⟨hEq, Or.inr ⟨h0', Or.inl ⟨haqa, hbqa⟩⟩⟩
              · rcases List.mem_cons.mp hbws with rfl | hbws'
                · exact absurd (Subtype.ext he) hee₀
                · exact Or.inr ⟨hEq, Or.inr ⟨h0', Or.inr (Or.inl ⟨rfl, hbws'⟩)⟩⟩
              · rcases List.mem_cons.mp haws with rfl | haws'
                · exact absurd (Subtype.ext (he.trans Sym2.eq_swap)) hee₀
                · exact Or.inr ⟨hEq, Or.inr ⟨h0', Or.inr (Or.inr ⟨rfl, haws'⟩)⟩⟩
        · intro e a b he hor
          have hee₀ : e ≠ e₀ := fun hEq ↦ by
            rw [hEq] at he
            have hpair : (a = u ∧ b = w) ∨ (a = w ∧ b = u) :=
              Sym2.eq_iff.mp (he.symm : s(a, b) = s(u, w))
            rcases hor with ha | hb <;> rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [h.u_color] at ha
            · simp [hcw] at ha
            · simp [hcw] at hb
            · simp [h.u_color] at hb
          change Function.update st.edgeMap e₀ (true, !p) e = (false, false)
          rw [Function.update_of_ne hee₀]
          exact h.uncolored_edge e a b he hor
      · refine ⟨h.u_color, h.qa_nodup, h.u_not_mem, h.qa_colored, h.other_finished, ?_, ?_,
          h.uncolored_edge⟩
        · intro y hyu hyws
          by_cases hyw : y = w
          · subst hyw; simp [hcw]
          · exact h.u_processed_nbrs y hyu (by simp [hyw, hyws])
        · intro e a b he ba bb ha hb
          rcases h.step_edge e a b he ba bb ha hb with hdiff | ⟨hEq, hsp | ⟨h0, hcases⟩⟩
          · exact Or.inl hdiff
          · exact Or.inr ⟨hEq, Or.inl hsp⟩
          · rcases hcases with ⟨haqa, hbqa⟩ | ⟨rfl, hbws⟩ | ⟨rfl, haws⟩
            · exact Or.inr ⟨hEq, Or.inr ⟨h0, Or.inl ⟨haqa, hbqa⟩⟩⟩
            · rcases List.mem_cons.mp hbws with rfl | hbws'
              · have hba : ba = p := by rw [h.u_color] at ha; exact Option.some.inj ha.symm
                have hbb : bb = cw := by rw [hcw] at hb; exact Option.some.inj hb.symm
                have h0_eq : st.edgeMap e₀ = (false, false) := by
                  rw [show e₀ = e from Subtype.ext he.symm]; exact h0
                exact absurd ⟨hbb.symm.trans (hEq.symm.trans hba), h0_eq⟩ hcond
              · exact Or.inr ⟨hEq, Or.inr ⟨h0, Or.inr (Or.inl ⟨rfl, hbws'⟩)⟩⟩
            · rcases List.mem_cons.mp haws with rfl | haws'
              · have hba : ba = cw := by rw [hcw] at ha; exact Option.some.inj ha.symm
                have hbb : bb = p := by rw [h.u_color] at hb; exact Option.some.inj hb.symm
                have h0_eq : st.edgeMap e₀ = (false, false) := by
                  rw [show e₀ = e from Subtype.ext (he.trans Sym2.eq_swap).symm]; exact h0
                exact absurd ⟨hba.symm.trans (hEq.trans hbb), h0_eq⟩ hcond
              · exact Or.inr ⟨hEq, Or.inr ⟨h0, Or.inr (Or.inr ⟨rfl, haws'⟩)⟩⟩
  · simp only [hadj, ↓reduceDIte]
    refine ⟨h.u_color, h.qa_nodup, h.u_not_mem, h.qa_colored, h.other_finished, ?_, ?_,
      h.uncolored_edge⟩
    · intro y hyu hyws
      by_cases hyw : y = w
      · subst hyw; exact absurd hyu hadj
      · exact h.u_processed_nbrs y hyu (by simp [hyw, hyws])
    · intro e a b he ba bb ha hb
      rcases h.step_edge e a b he ba bb ha hb with hdiff | ⟨hEq, hsp | ⟨h0, hcases⟩⟩
      · exact Or.inl hdiff
      · exact Or.inr ⟨hEq, Or.inl hsp⟩
      · rcases hcases with ⟨haqa, hbqa⟩ | ⟨rfl, hbws⟩ | ⟨rfl, haws⟩
        · exact Or.inr ⟨hEq, Or.inr ⟨h0, Or.inl ⟨haqa, hbqa⟩⟩⟩
        · rcases List.mem_cons.mp hbws with rfl | hbws'
          · exact absurd (G.mem_edgeSet.mp (he ▸ e.2)) hadj
          · exact Or.inr ⟨hEq, Or.inr ⟨h0, Or.inr (Or.inl ⟨rfl, hbws'⟩)⟩⟩
        · rcases List.mem_cons.mp haws with rfl | haws'
          · exact absurd (G.mem_edgeSet.mp (he ▸ e.2)).symm hadj
          · exact Or.inr ⟨hEq, Or.inr ⟨h0, Or.inr (Or.inr ⟨rfl, haws'⟩)⟩⟩

private theorem bfsStepInv_run {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {p : Bool} {q acc ws : List V} {st : BfsState G}
    (h : BfsStepInv G u p q acc ws st) :
    let res := bfsVisitNeighbors u p ws st acc
    BfsStepInv G u p q res.2 [] res.1 := by
  induction ws generalizing st acc with
  | nil => exact h
  | cons w ws ih => dsimp [bfsVisitNeighbors]; exact ih (bfsStepInv_bfsVisitStep h)

private theorem bfsStepInv_nil_to_bfsInv {V : Type*} {G : SimpleGraph V}
    {u : V} {p : Bool} {q acc : List V} {st : BfsState G}
    (h : BfsStepInv G u p q acc [] st) : BfsInv G (q ++ acc) st := by
  refine ⟨h.qa_colored, h.qa_nodup, ?_, ?_, h.uncolored_edge⟩
  · intro z hz hznot w hadj
    by_cases hzu : z = u
    · subst hzu; exact h.u_processed_nbrs w hadj List.not_mem_nil
    · exact h.other_finished z hz hzu hznot w hadj
  · intro e a b he ba bb ha hb
    rcases h.step_edge e a b he ba bb ha hb with hdiff | ⟨hEq, hsp | ⟨h0, hcases⟩⟩
    · exact Or.inl hdiff
    · exact Or.inr ⟨hEq, Or.inl hsp⟩
    · rcases hcases with ⟨haqa, hbqa⟩ | ⟨_, hb0⟩ | ⟨_, ha0⟩
      · exact Or.inr ⟨hEq, Or.inr ⟨haqa, hbqa, h0⟩⟩
      · exact absurd hb0 List.not_mem_nil
      · exact absurd ha0 List.not_mem_nil

theorem bfsQueueLoop_color_isSome {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (nbrs : V → List V) (v : V) :
    ∀ (q : List V) (st : BfsState G), (st.color v).isSome = true →
      ((bfsQueueLoop nbrs q st).color v).isSome = true ∧
        (bfsQueueLoop nbrs q st).color v = st.color v
  | [], st, hv => by rw [bfsQueueLoop]; exact ⟨hv, rfl⟩
  | u :: qrest, st, hv => by
      rw [bfsQueueLoop]
      have res_mono := bfsVisitNeighbors_color_isSome
        (u := u) (p := (st.color u).getD false) (ws := nbrs u) (acc := []) hv
      have ih := bfsQueueLoop_color_isSome nbrs v
        (qrest ++ (bfsVisitNeighbors u ((st.color u).getD false) (nbrs u) st []).2)
        (bfsVisitNeighbors u ((st.color u).getD false) (nbrs u) st []).1 res_mono.2
      exact ⟨ih.1, ih.2.trans res_mono.1⟩
termination_by q st => ((Finset.univ.filter (fun w : V ↦ (st.color w).isNone)).card, q.length)
decreasing_by exact bfsVisitNeighbors_measure_lt

private theorem bfsQueueLoop_bfsInv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nbrs : V → List V}
    (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) :
    ∀ (q : List V) (st : BfsState G), BfsInv G q st → BfsInv G [] (bfsQueueLoop nbrs q st)
  | [], st, hinv => by rw [bfsQueueLoop]; exact hinv
  | u :: qrest, st, hinv => by
      rw [bfsQueueLoop]
      exact bfsQueueLoop_bfsInv hnbr
        (qrest ++ (bfsVisitNeighbors u ((st.color u).getD false) (nbrs u) st []).2)
        (bfsVisitNeighbors u ((st.color u).getD false) (nbrs u) st []).1
        (bfsStepInv_nil_to_bfsInv (bfsStepInv_run (bfsStepInv_init hinv (hnbr u))))
termination_by q st => ((Finset.univ.filter (fun w : V ↦ (st.color w).isNone)).card, q.length)
decreasing_by exact bfsVisitNeighbors_measure_lt

private theorem bfsInv_insert_root {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {st : BfsState G} (hinv : BfsInv G [] st) {v : V} (hv : st.color v = none) (s : Bool) :
    BfsInv G [v] { st with color := Function.update st.color v (some s) } := by
  let st0 : BfsState G := { st with color := Function.update st.color v (some s) }
  refine ⟨fun x hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx; simp [Function.update_self],
    List.nodup_singleton v, ?_, ?_, ?_⟩
  · intro u hu hnot w hadj
    have huv : u ≠ v := by simpa using hnot
    have hw_st := hinv.finished_nbrs u
      (by
        rwa [show st0.color u = st.color u from Function.update_of_ne huv (some s) st.color] at hu)
      List.not_mem_nil w hadj
    by_cases hwv : w = v
    · subst hwv; simp [Function.update_self]
    · rwa [show st0.color w = st.color w from Function.update_of_ne hwv (some s) st.color]
  · intro e a b he ba bb ha hb
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := (G.mem_edgeSet.mp (he ▸ e.2)).ne.symm
      have hb_st : st.color b = some bb := by
        rwa [show st0.color b = st.color b from Function.update_of_ne hbv (some s) st.color] at hb
      have ha_st := hinv.finished_nbrs b (by simp [hb_st]) List.not_mem_nil a
        (G.mem_edgeSet.mp (he ▸ e.2)).symm
      simp [hv] at ha_st
    · by_cases hbv : b = v
      · subst hbv
        have ha_st : st.color a = some ba := by
          rwa [show st0.color a = st.color a from Function.update_of_ne hav (some s) st.color] at ha
        have hb_st := hinv.finished_nbrs a (by simp [ha_st]) List.not_mem_nil b
          (G.mem_edgeSet.mp (he ▸ e.2))
        simp [hv] at hb_st
      · have ha0 : st.color a = some ba := by
          rwa [show st0.color a = st.color a from Function.update_of_ne hav (some s) st.color] at ha
        have hb0 : st.color b = some bb := by
          rwa [show st0.color b = st.color b from Function.update_of_ne hbv (some s) st.color] at hb
        rcases hinv.edge_inv e a b he ba bb ha0 hb0 with hdiff | ⟨hEq, hsp | ⟨ha0', _⟩⟩
        · exact Or.inl hdiff
        · exact Or.inr ⟨hEq, Or.inl hsp⟩
        · exact absurd ha0' List.not_mem_nil
  · intro e a b he hor
    have hst_none : (st.color a).isNone = true ∨ (st.color b).isNone = true := by
      rcases hor with ha | hb
      · by_cases hav : a = v
        · subst hav; simp [Function.update_self] at ha
        · left
          rwa [show st0.color a = st.color a from
            Function.update_of_ne hav (some s) st.color] at ha
      · by_cases hbv : b = v
        · subst hbv; simp [Function.update_self] at hb
        · right
          rwa [show st0.color b = st.color b from
            Function.update_of_ne hbv (some s) st.color] at hb
    exact hinv.uncolored_edge e a b he hst_none

theorem bfsOuterLoop_color_isSome {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nbrs : V → List V} {vs : List V} {s : Bool}
    {st : BfsState G} {v : V} (hv : (st.color v).isSome = true) :
    ((bfsOuterLoop nbrs vs s st).color v).isSome = true ∧
      (bfsOuterLoop nbrs vs s st).color v = st.color v := by
  induction vs generalizing s st with
  | nil => exact ⟨hv, rfl⟩
  | cons u vs ih =>
    dsimp [bfsOuterLoop]
    cases hcu : st.color u with
    | none =>
      have hne : v ≠ u := fun hvu ↦ by subst hvu; simp [hcu] at hv
      let st0 : BfsState G := { st with color := Function.update st.color u (some s) }
      have hv0 : (st0.color v).isSome = true := by
        rwa [show st0.color v = st.color v from Function.update_of_ne hne (some s) st.color]
      have hq := bfsQueueLoop_color_isSome nbrs v [u] st0 hv0
      have hout := ih (s := !s) (st := bfsQueueLoop nbrs [u] st0) hq.1
      exact ⟨hout.1, hout.2.trans (hq.2.trans (Function.update_of_ne hne (some s) st.color))⟩
    | some _ => exact ih hv

private theorem bfsOuterLoop_invariant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nbrs : V → List V}
    (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) {vs : List V} {s : Bool} {st : BfsState G}
    (hinv : BfsInv G [] st) :
    BfsInv G [] (bfsOuterLoop nbrs vs s st) ∧
      ∀ v ∈ vs, ((bfsOuterLoop nbrs vs s st).color v).isSome = true := by
  induction vs generalizing s st with
  | nil => exact ⟨hinv, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons u vs ih =>
    dsimp [bfsOuterLoop]
    cases hcu : st.color u with
    | none =>
      let st0 : BfsState G := { st with color := Function.update st.color u (some s) }
      have hinv1 := bfsQueueLoop_bfsInv hnbr [u] st0 (bfsInv_insert_root hinv hcu s)
      obtain ⟨hinv2, hcov⟩ := ih hinv1 (s := !s)
      refine ⟨hinv2, fun v hv ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact (bfsOuterLoop_color_isSome
          (bfsQueueLoop_color_isSome nbrs v [v] st0 (by simp [st0])).1).1
      · exact hcov v hv'
    | some _ =>
      obtain ⟨hinv2, hcov⟩ := ih hinv (s := s)
      refine ⟨hinv2, fun v hv ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact (bfsOuterLoop_color_isSome (by simp [hcu])).1
      · exact hcov v hv'

private theorem bfsInv_init {V : Type*} (G : SimpleGraph V) : BfsInv G [] (BfsState.init G) := by
  refine ⟨fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, ?_, ?_, ?_⟩
  · intro u hu; simp at hu
  · intro _ _ _ _ _ _ ha; simp at ha
  · intro _ _ _ _ _; rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `verts` covers `V`, Algorithm 2 colors every vertex (`color v ≠ none`). -/
theorem bfsBipartize_isSome (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (nbrs : V → List V) (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) (v : V) :
    ((bfsBipartize G verts nbrs).color v).isSome = true :=
  (bfsOuterLoop_invariant hnbr (bfsInv_init G)).2 v (hverts v)

/-- Soundness of Algorithm 2 (`main.tex` lines 635--663):
whenever `verts` covers `V` and `nbrs` enumerates `G.Adj`, `(bfsColor, bfsEdgeMap)` is a valid
`IsEdgeBipartization` of `G`. -/
theorem isEdgeBipartization_bfs (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (nbrs : V → List V) (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) :
    IsEdgeBipartization G (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs) := by
  have hinv := (bfsOuterLoop_invariant (vs := verts) (s := false) hnbr (bfsInv_init G)).1
  rw [isEdgeBipartization_def]
  intro e u w he
  obtain ⟨bu, hbu⟩ := Option.isSome_iff_exists.mp (bfsBipartize_isSome G verts hverts nbrs hnbr u)
  obtain ⟨bw, hbw⟩ := Option.isSome_iff_exists.mp (bfsBipartize_isSome G verts hverts nbrs hnbr w)
  have hcu : bfsColor G verts nbrs u = bu := by simp [bfsColor, hbu]
  have hcw : bfsColor G verts nbrs w = bw := by simp [bfsColor, hbw]
  rcases hinv.edge_inv e u w he bu bw hbu hbw with ⟨hdiff, h0⟩ | ⟨heq, hsplit | ⟨hau, _⟩⟩
  · refine ⟨fun _ ↦ by rwa [hcu, hcw], fun htrue ↦ ?_⟩
    change bfsEdgeMap G verts nbrs e = (false, false) at h0
    rw [h0] at htrue; exact False.elim (Bool.false_ne_true htrue)
  · refine ⟨fun hfalse ↦ ?_, fun _ ↦ ⟨by rw [hcu, hcw, heq], ?_⟩⟩
    · change bfsEdgeMap G verts nbrs e = (true, !bu) at hsplit
      rw [hsplit] at hfalse; exact False.elim (Bool.false_ne_true hfalse.symm)
    · change bfsEdgeMap G verts nbrs e = (true, !bu) at hsplit
      rw [hsplit, hcu]
  · exact absurd hau List.not_mem_nil

/-- `(leftPart, rightPart)` of Algorithm 2's output forms a valid `SimpleGraph.IsBipartiteWith` of
`bipartiteConstructedGraph G (bfsEdgeMap ...)`. -/
theorem isBipartiteWith_bfs (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (nbrs : V → List V) (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) :
    (bipartiteConstructedGraph G (bfsEdgeMap G verts nbrs)).IsBipartiteWith
      (leftPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs))
      (rightPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs)) :=
  (isBipartiteWith_bipartiteConstructedGraph_iff G _ _).mpr
    (isEdgeBipartization_bfs G verts hverts nbrs hnbr)

/-- `(leftPart, rightPart)` of Algorithm 2's output forms a valid `SimpleGraph.IsFullBipartition`
of `bipartiteConstructedGraph G (bfsEdgeMap ...)`. -/
theorem isFullBipartition_bfs (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (nbrs : V → List V) (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) :
    (bipartiteConstructedGraph G (bfsEdgeMap G verts nbrs)).IsFullBipartition
      (leftPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs))
      (rightPart (bfsColor G verts nbrs) (bfsEdgeMap G verts nbrs)) :=
  (isFullBipartition_bipartiteConstructedGraph_iff G _ _).mpr
    (isEdgeBipartization_bfs G verts hverts nbrs hnbr)

/-! ### Bipartite Zero-Subdivision Theorem and Odd-Cycle Subdivision -/

omit [Fintype V] [DecidableEq V] in
private theorem reachable_color_isSome {G : SimpleGraph V} {st : BfsState G} (hinv : BfsInv G [] st)
    {u v : V} (hreach : G.Reachable u v) (hu : (st.color u).isSome = true) :
    (st.color v).isSome = true := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hinv.finished_nbrs _ hu List.not_mem_nil _ hadj)

omit [Fintype V] in
private theorem bfsVisitStep_bipartite {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V}
    {χ : V → Bool} (hχ : ∀ ⦃a b : V⦄, G.Adj a b → χ a ≠ χ b)
    {u : V} {p : Bool} {q acc : List V} {w : V} {st : BfsState G}
    (hreach_u : G.Reachable v₀ u) (hu : st.color u = some p) (hpu : p = χ u)
    (hqr : ∀ v ∈ q ++ acc, G.Reachable v₀ v)
    (hcomp : ∀ v, G.Reachable v₀ v → st.color v = none ∨ st.color v = some (χ v)) :
    let res := bfsVisitStep u p w st acc
    (∀ v ∈ q ++ res.2, G.Reachable v₀ v) ∧
      (∀ v, G.Reachable v₀ v → res.1.color v = none ∨ res.1.color v = some (χ v)) ∧
      (∀ v, ¬ G.Reachable v₀ v → res.1.color v = st.color v) ∧
      res.1.edgeMap = st.edgeMap := by
  dsimp [bfsVisitStep]
  by_cases hadj : G.Adj u w
  · simp only [hadj, ↓reduceDIte]
    have hreach_w : G.Reachable v₀ w := hreach_u.trans hadj.reachable
    have hχ_w : (!p) = χ w := by
      have hne : p ≠ χ w := hpu ▸ hχ hadj
      revert hne; cases p <;> cases χ w <;> decide
    cases hcw : st.color w with
    | none =>
      dsimp only
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, rfl⟩
      · rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hv
        exact hv.elim (fun hm ↦ hqr _ hm) (fun hEq ↦ hEq ▸ hreach_w)
      · by_cases hvw : v = w
        · subst hvw; right; rw [Function.update_self, hχ_w]
        · rw [Function.update_of_ne hvw]; exact hcomp v hv
      · have hvw : v ≠ w := fun hEq ↦ hv (hEq ▸ hreach_w)
        exact Function.update_of_ne hvw _ _
    | some cw =>
      dsimp only
      have hcw_eq : cw = χ w := by
        rcases hcomp w hreach_w with hnone | hsome
        · simp [hcw] at hnone
        · rw [hcw] at hsome; exact Option.some.inj hsome
      have hcw_ne : cw ≠ p := by rw [hcw_eq, hpu]; exact (hχ hadj).symm
      split_ifs with hcond
      · exact absurd hcond.1 hcw_ne
      · exact ⟨hqr, hcomp, fun _ _ ↦ rfl, rfl⟩
  · split_ifs
    exact ⟨hqr, hcomp, fun _ _ ↦ rfl, rfl⟩

omit [Fintype V] in
private theorem bfsVisitNeighbors_bipartite_step {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V}
    {χ : V → Bool} (hχ : ∀ ⦃a b : V⦄, G.Adj a b → χ a ≠ χ b)
    {u : V} {p : Bool} {q acc ws : List V} {st : BfsState G}
    (hreach_u : G.Reachable v₀ u) (hu : st.color u = some p) (hpu : p = χ u)
    (hqr : ∀ v ∈ q ++ acc, G.Reachable v₀ v)
    (hcomp : ∀ v, G.Reachable v₀ v → st.color v = none ∨ st.color v = some (χ v)) :
    let res := bfsVisitNeighbors u p ws st acc
    (∀ v ∈ q ++ res.2, G.Reachable v₀ v) ∧
      (∀ v, G.Reachable v₀ v → res.1.color v = none ∨ res.1.color v = some (χ v)) ∧
      (∀ v, ¬ G.Reachable v₀ v → res.1.color v = st.color v) ∧
      res.1.edgeMap = st.edgeMap := by
  induction ws generalizing st acc with
  | nil => exact ⟨hqr, hcomp, fun _ _ ↦ rfl, rfl⟩
  | cons w ws ih =>
    dsimp [bfsVisitNeighbors]
    obtain ⟨h1, h2, h3, h4⟩ := bfsVisitStep_bipartite hχ hreach_u hu hpu hqr hcomp (w := w)
    have hu' : (bfsVisitStep u p w st acc).1.color u = some p := by
      have hsame := (bfsVisitStep_color_isSome (u := u) (p := p) (w := w) (acc := acc)
        (by rw [hu]; rfl)).1
      rwa [hu] at hsame
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hu' h1 h2
    exact ⟨ih1, ih2, fun v hv ↦ (ih3 v hv).trans (h3 v hv), ih4.trans h4⟩

private theorem bfsQueueLoop_bipartite_aux {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V}
    {χ : V → Bool} (hχ : ∀ ⦃a b : V⦄, G.Adj a b → χ a ≠ χ b) (nbrs : V → List V) :
    ∀ (q : List V) (st : BfsState G),
      (∀ v ∈ q, G.Reachable v₀ v) →
      (∀ v ∈ q, st.color v = some (χ v)) →
      (∀ v, G.Reachable v₀ v → st.color v = none ∨ st.color v = some (χ v)) →
      (∀ v, ¬ G.Reachable v₀ v → (bfsQueueLoop nbrs q st).color v = st.color v) ∧
        (bfsQueueLoop nbrs q st).edgeMap = st.edgeMap
  | [], st, _, _, _ => by rw [bfsQueueLoop]; exact ⟨fun _ _ ↦ rfl, rfl⟩
  | u :: qrest, st, hq_reach, hq_col, hcomp => by
      rw [bfsQueueLoop]
      have hu_col : st.color u = some (χ u) := hq_col u List.mem_cons_self
      let p : Bool := (st.color u).getD false
      have hp_eq : p = χ u := by simp [p, hu_col]
      have hu_p : st.color u = some p := by rw [hu_col, hp_eq]
      have hstep := bfsVisitNeighbors_bipartite_step hχ (p := p) (q := qrest) (acc := [])
        (ws := nbrs u) (hq_reach u List.mem_cons_self) hu_p hp_eq
        (fun v hv ↦ hq_reach v (List.mem_cons_of_mem u (by simpa using hv))) hcomp
      have hq_col' : ∀ v ∈ qrest ++ (bfsVisitNeighbors u p (nbrs u) st []).2,
          (bfsVisitNeighbors u p (nbrs u) st []).1.color v = some (χ v) := fun v hv ↦ by
        rcases List.mem_append.mp hv with hvq | hva
        · have hvc := hq_col v (List.mem_cons_of_mem u hvq)
          have hmono := bfsVisitNeighbors_color_isSome (u := u)
            (p := p) (ws := nbrs u) (acc := []) (by rw [hvc]; rfl)
          exact hmono.1.trans hvc
        · rcases bfsVisitNeighbors_acc_mem_or hva with hnil | ⟨_, _, hsome⟩
          · exact absurd hnil List.not_mem_nil
          · rcases hstep.2.1 v (hstep.1 v hv) with hnone | hsome_eq
            · rw [hnone] at hsome; simp at hsome
            · exact hsome_eq
      have ih := bfsQueueLoop_bipartite_aux hχ nbrs
        (qrest ++ (bfsVisitNeighbors u p (nbrs u) st []).2)
        (bfsVisitNeighbors u p (nbrs u) st []).1
        hstep.1 hq_col' hstep.2.1
      exact ⟨fun v hv ↦ (ih.1 v hv).trans (hstep.2.2.1 v hv), ih.2.trans hstep.2.2.2⟩
termination_by q st => ((Finset.univ.filter (fun w : V ↦ (st.color w).isNone)).card, q.length)
decreasing_by exact bfsVisitNeighbors_measure_lt

/-- On any bipartite graph, Algorithm 2 leaves `edgeMap` identically equal to `(false, false)`
(no edges subdivided, `main.tex` line 1234). -/
theorem bfsEdgeMap_eq_false_of_isBipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (nbrs : V → List V) (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w)
    (hBip : G.IsBipartite) :
    ∀ e : G.edgeSet, bfsEdgeMap G verts nbrs e = (false, false) := by
  classical
  obtain ⟨L, R, hLR⟩ := hBip.exists_isBipartiteWith
  let χ : V → Bool := fun v ↦ decide (v ∈ R)
  have hχ : ∀ ⦃a b : V⦄, G.Adj a b → χ a ≠ χ b := fun a b hadj ↦ by
    rcases hLR.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have haR : a ∉ R := Set.disjoint_left.mp hLR.disjoint ha
      simp [χ, haR, hb]
    · have hbR : b ∉ R := Set.disjoint_left.mp hLR.disjoint hb
      simp [χ, ha, hbR]
  have houter : ∀ (vs : List V) (s : Bool) (st : BfsState G),
      BfsInv G [] st → (bfsOuterLoop nbrs vs s st).edgeMap = st.edgeMap := by
    intro vs
    induction vs with
    | nil => intro _ _ _; rfl
    | cons v₀ vs ih =>
      intro s st hinv
      dsimp [bfsOuterLoop]
      cases hcv : st.color v₀ with
      | none =>
        let flip : Bool := Bool.xor s (χ v₀)
        let χ' : V → Bool := fun w ↦ Bool.xor (χ w) flip
        have hχ' : ∀ ⦃a b : V⦄, G.Adj a b → χ' a ≠ χ' b := fun a b hadj ↦ by
          have hne := hχ hadj
          dsimp [χ']
          cases ha : χ a <;> cases hb : χ b <;> cases hfl : flip <;> simp_all
        have hχ'_v₀ : χ' v₀ = s := by
          dsimp [χ', flip]; cases χ v₀ <;> cases s <;> decide
        have hreach_none : ∀ w, G.Reachable v₀ w → st.color w = none := fun w hw ↦ by
          by_contra hsome
          have hst_w : (st.color w).isSome = true := by cases hc : st.color w <;> simp_all
          have hv_some := reachable_color_isSome hinv hw.symm hst_w
          simp [hcv] at hv_some
        let st0 : BfsState G := { st with color := Function.update st.color v₀ (some s) }
        have hst1 := bfsQueueLoop_bipartite_aux hχ' nbrs (q := [v₀]) (st := st0)
          (fun v hv ↦ by
            simp only [List.mem_singleton] at hv; subst hv; exact SimpleGraph.Reachable.refl v)
          (fun v hv ↦ by simp only [List.mem_singleton] at hv; subst hv; simp [st0, hχ'_v₀])
          (fun v hv ↦ by
            by_cases hvv : v = v₀
            · subst hvv; right; simp [st0, hχ'_v₀]
            · left; simp [st0, Function.update_of_ne hvv, hreach_none v hv])
        have hinv1 := bfsQueueLoop_bfsInv hnbr [v₀] st0 (bfsInv_insert_root hinv hcv s)
        exact (ih (!s) (bfsQueueLoop nbrs [v₀] st0) hinv1).trans hst1.2
      | some _ => exact ih s st hinv
  intro e
  change (bfsOuterLoop nbrs verts false (BfsState.init G)).edgeMap e = (false, false)
  rw [houter verts false (BfsState.init G) (bfsInv_init G)]
  rfl

/-- Characterization: `G` is bipartite if and only if Algorithm 2 subdivides zero edges
(`main.tex` line 1234). -/
theorem isBipartite_iff_bfsEdgeMap_eq_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (nbrs : V → List V) (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) :
    G.IsBipartite ↔ ∀ e : G.edgeSet, bfsEdgeMap G verts nbrs e = (false, false) := by
  refine ⟨bfsEdgeMap_eq_false_of_isBipartite G verts nbrs hnbr, fun hno ↦ ?_⟩
  have hEB := isEdgeBipartization_bfs G verts hverts nbrs hnbr
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if bfsColor G verts nbrs v then (1 : Fin 2) else 0) ?_⟩
  intro u v huv
  have h1 := ((isEdgeBipartization_def G _ _ ▸ hEB)
    ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ u v rfl).1
      (by simp [hno ⟨s(u, v), G.mem_edgeSet.mpr huv⟩])
  cases hcu : bfsColor G verts nbrs u <;> cases hcv : bfsColor G verts nbrs v <;> simp_all

/-- Every odd closed walk in `G` contains at least one edge subdivided by Algorithm 2
(`main.tex` lines 518, 1234). -/
theorem exists_mem_edges_bfsEdgeMap_of_odd_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (nbrs : V → List V) (hnbr : ∀ u w, w ∈ nbrs u ↔ G.Adj u w)
    {u : V} (w : G.Walk u u) (hodd : Odd w.length) :
    ∃ e ∈ w.edges, ∃ h : e ∈ G.edgeSet, (bfsEdgeMap G verts nbrs ⟨e, h⟩).1 = true := by
  by_contra hnone
  push Not at hnone
  have hpar : ∀ ⦃x y : V⦄ (p : G.Walk x y),
      (∀ e ∈ p.edges, ∀ h : e ∈ G.edgeSet, (bfsEdgeMap G verts nbrs ⟨e, h⟩).1 ≠ true) →
      (Even p.length → bfsColor G verts nbrs x = bfsColor G verts nbrs y) ∧
        (Odd p.length → bfsColor G verts nbrs x ≠ bfsColor G verts nbrs y) := by
    intro x y p hp
    induction p with
    | nil => simp
    | @cons a b c hadj p ih =>
      have h_ab_false :
          (bfsEdgeMap G verts nbrs ⟨s(a, b), G.mem_edgeSet.mpr hadj⟩).1 = false := by
        have hm : s(a, b) ∈ (SimpleGraph.Walk.cons hadj p).edges := by simp
        exact Bool.eq_false_iff.mpr (hp s(a, b) hm (G.mem_edgeSet.mpr hadj))
      have hdiff_ab : bfsColor G verts nbrs a ≠ bfsColor G verts nbrs b :=
        ((isEdgeBipartization_def G _ _ ▸ isEdgeBipartization_bfs G verts hverts nbrs hnbr)
          ⟨s(a, b), G.mem_edgeSet.mpr hadj⟩ a b rfl).1 h_ab_false
      obtain ⟨ihe, iho⟩ := ih fun e he hmem ↦ hp e (by simp [he]) hmem
      rw [SimpleGraph.Walk.length_cons]
      refine ⟨fun heven ↦ ?_, fun hodd_step ↦ ?_⟩
      · have hodd_p : Odd p.length := Nat.not_even_iff_odd.mp fun hep ↦ by
          rw [Nat.even_add_one] at heven; exact heven hep
        have hdiff_bc := iho hodd_p
        cases ha : bfsColor G verts nbrs a <;> cases hb : bfsColor G verts nbrs b <;>
          cases hc : bfsColor G verts nbrs c <;> simp_all
      · have heven_p : Even p.length := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd_step)
        rw [ihe heven_p] at hdiff_ab; exact hdiff_ab
  exact ((hpar w hnone).2 hodd) rfl

end BfsProofs

/-! ### Concrete Verification on Non-Bipartite and Bipartite Graphs -/

section BfsExamples

/-- Bipartite 4-cycle graph $C_4$ on `Fin 4`. -/
def c4Graph : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

instance instDecidableAdjC4Graph : DecidableRel c4Graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.cycleGraph 4).Adj)

/-- Verified concrete executions of Algorithm 2:
(1) on $K_3$, Algorithm 2 outputs a valid `IsEdgeBipartization` subdividing at least one edge;
(2) on Example 3's 4-vertex graph `example3CouplingGraph`, Algorithm 2 produces a valid
`SimpleGraph.IsFullBipartition` on `bipartiteConstructedGraph` and subdivides an edge of its
3-cycle;
(3) on $C_4$, Algorithm 2 subdivides zero edges (`∀ e, bfsEdgeMap ... e = (false, false)`). -/
theorem bfsBipartize_concrete_witnesses :
    let K3 := SimpleGraph.completeGraph (Fin 3)
    let verts3 := List.finRange 3
    let nbrs3 := fun u : Fin 3 ↦ verts3.filter (fun w ↦ decide (K3.Adj u w))
    let verts4 := List.finRange 4
    let nbrsEx3 :=
      fun u : Fin 4 ↦ verts4.filter (fun w ↦ decide (example3CouplingGraph.Adj u w))
    let nbrsC4 := fun u : Fin 4 ↦ verts4.filter (fun w ↦ decide (c4Graph.Adj u w))
    IsEdgeBipartization K3 (bfsColor K3 verts3 nbrs3) (bfsEdgeMap K3 verts3 nbrs3) ∧
      (∃ e : K3.edgeSet, (bfsEdgeMap K3 verts3 nbrs3 e).1 = true) ∧
      (bipartiteConstructedGraph example3CouplingGraph
          (bfsEdgeMap example3CouplingGraph verts4 nbrsEx3)).IsFullBipartition
        (leftPart (bfsColor example3CouplingGraph verts4 nbrsEx3)
          (bfsEdgeMap example3CouplingGraph verts4 nbrsEx3))
        (rightPart (bfsColor example3CouplingGraph verts4 nbrsEx3)
          (bfsEdgeMap example3CouplingGraph verts4 nbrsEx3)) ∧
      (∃ e : example3CouplingGraph.edgeSet,
        (bfsEdgeMap example3CouplingGraph verts4 nbrsEx3 e).1 = true) ∧
      (∀ e : c4Graph.edgeSet, bfsEdgeMap c4Graph verts4 nbrsC4 e = (false, false)) := by
  intro K3 verts3 nbrs3 verts4 nbrsEx3 nbrsC4
  have hv3 : ∀ v : Fin 3, v ∈ verts3 := fun v ↦ List.mem_finRange v
  have hn3 : ∀ u w : Fin 3, w ∈ nbrs3 u ↔ K3.Adj u w := fun u w ↦ by simp [nbrs3, verts3]
  have hv4 : ∀ v : Fin 4, v ∈ verts4 := fun v ↦ List.mem_finRange v
  have hnEx3 : ∀ u w : Fin 4, w ∈ nbrsEx3 u ↔ example3CouplingGraph.Adj u w := fun u w ↦ by
    simp [nbrsEx3, verts4]
  have hnC4 : ∀ u w : Fin 4, w ∈ nbrsC4 u ↔ c4Graph.Adj u w := fun u w ↦ by simp [nbrsC4, verts4]
  let wK3 : K3.Walk 0 0 :=
    SimpleGraph.Walk.cons (by decide : K3.Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : K3.Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : K3.Adj 2 0) SimpleGraph.Walk.nil))
  let wEx3 : example3CouplingGraph.Walk 0 0 :=
    SimpleGraph.Walk.cons (by decide : example3CouplingGraph.Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : example3CouplingGraph.Adj 1 3)
        (SimpleGraph.Walk.cons (by decide : example3CouplingGraph.Adj 3 0) SimpleGraph.Walk.nil))
  have hc4Bip : c4Graph.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  refine ⟨isEdgeBipartization_bfs K3 verts3 hv3 nbrs3 hn3, ?_,
    isFullBipartition_bfs example3CouplingGraph verts4 hv4 nbrsEx3 hnEx3, ?_,
    bfsEdgeMap_eq_false_of_isBipartite c4Graph verts4 nbrsC4 hnC4 hc4Bip⟩
  · obtain ⟨e, _, he, hsub⟩ :=
      exists_mem_edges_bfsEdgeMap_of_odd_walk K3 verts3 hv3 nbrs3 hn3 wK3 (by decide)
    exact ⟨⟨e, he⟩, hsub⟩
  · obtain ⟨e, _, he, hsub⟩ := exists_mem_edges_bfsEdgeMap_of_odd_walk
      example3CouplingGraph verts4 hv4 nbrsEx3 hnEx3 wEx3 (by decide)
    exact ⟨⟨e, he⟩, hsub⟩

end BfsExamples

end Papers.arxiv_2603_19417
