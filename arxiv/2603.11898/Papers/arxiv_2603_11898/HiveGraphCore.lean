module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.WallTree
public import Papers.arxiv_2603_11898.Bozanis

import Mathlib.Tactic.Linarith

/-!
# Chazelle's Hive Graph Core Structure and Downward Walk

Defines `HiveNode`, `HiveGraph`, downward pointer traversal (`walkDown`, `queryFromEntry`,
`query`), full-trace invariants (`traceFull`, `HiveNodesValid`), and bottom-interval pairing
(`pairBottomIntervals`) for Chazelle's (1986) hive graph (`lem:1d_dominance_fc`).

## Main definitions

* `HiveNode`, `HiveGraph`, `HiveGraph.size`, `HiveNode.nextAt`.
* `HiveGraph.walkDown`, `HiveGraph.queryFromEntry`, `HiveGraph.query`.
* `pairBottomIntervals`, `wallListLookup`, `HiveGraph.traceFull`, `HiveNodesValid`.

## Main results

* `walkDown_eq_of_traceFull_sorted`, `pairBottomIntervals_bounds`, `pairBottomIntervals_spec`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Part 3: Chazelle's (1986) Hive Graph for rightward horizontal rays -/

/-- A node (top sub-interval cell) in Chazelle's hive graph for rightward horizontal rays. -/
public structure HiveNode (α β : Type*) where
  /-- Index of the ray in the `yVal`-sorted ray array (`0 ≤ rayIdx < m`). -/
  rayIdx : ℕ
  /-- Height `yVal` of the ray. -/
  yVal : WithTop α
  /-- Payload of the ray. -/
  payload : β
  /-- Optional single terminated vertical wall splitting the bottom of this cell into two
  sub-intervals (`< s` goes to `leftNext`, `≥ s` goes to `rightNext`). -/
  splitX : Option α
  /-- Next hive node directly below the left bottom sub-interval (or the whole cell if
  `splitX = none`). -/
  leftNext : Option ℕ
  /-- Next hive node directly below the right bottom sub-interval (when `splitX = some _`). -/
  rightNext : Option ℕ

/-- Chazelle's hive graph over a list of rightward horizontal rays, storing the node array,
the top-ceiling wall catalog (for fractional cascading in Lemma 2), and a balanced BST on the
top-ceiling catalog (for standalone 1D queries in Lemma 1). -/
public structure HiveGraph (α β : Type*) where
  /-- Array of hive nodes created during the bottom-to-top sweep. -/
  nodes : Array (HiveNode α β)
  /-- Strictly increasing top-ceiling catalog `(wallX, entryNodePtr)`. -/
  topCatalog : List (α × Option ℕ)
  /-- Balanced BST indexing `topCatalog` for `O(log m)` standalone entry lookup. -/
  topBST : BalancedBST α (Option ℕ)

/-- Structural size (total number of hive nodes + top catalog entries + BST nodes) of a
`HiveGraph`. -/
@[expose] public def HiveGraph.size {α β : Type*} (hg : HiveGraph α β) : ℕ :=
  hg.nodes.size + hg.topCatalog.length + hg.topBST.size + 1

/-- Expansion formula for `HiveGraph.size`. -/
public theorem HiveGraph.size_eq_add {α β : Type*} (hg : HiveGraph α β) :
    hg.size = hg.nodes.size + hg.topCatalog.length + hg.topBST.size + 1 := rfl

/-- Follow one downward pointer step from `node` at query coordinate `q`. -/
@[expose] public def HiveNode.nextAt {α β : Type*} [LinearOrder α]
    (nd : HiveNode α β) (q : α) : Option ℕ :=
  match nd.splitX with
  | none => nd.leftNext
  | some s => if s ≤ q then nd.rightNext else nd.leftNext

/-- Walk downward through a `HiveGraph` from `entry` at query `(q, y0)`, reporting every ray
payload strictly above `y0` until hitting `yVal ≤ y0` or `none`, bounded by `fuel` for
structural termination (always invoked with `fuel = hg.nodes.size`). -/
public def HiveGraph.walkDown {α β : Type*} [LinearOrder α] (hg : HiveGraph α β)
    (q : α) (y0 : WithTop α) : ℕ → Option ℕ → Timed (List β)
  | 0, _ => ⟨[], 1⟩
  | _, none => ⟨[], 1⟩
  | fuel + 1, some idx =>
    match hg.nodes[idx]? with
    | none => ⟨[], 1⟩
    | some nd =>
      if y0 < nd.yVal then
        let r := hg.walkDown q y0 fuel (nd.nextAt q)
        ⟨nd.payload :: r.val, r.steps + 1⟩
      else
        ⟨[], 1⟩

/-- Query a `HiveGraph` from a pre-located top-ceiling entry pointer (used directly by
fractional cascading in Lemma 2). -/
public def HiveGraph.queryFromEntry {α β : Type*} [LinearOrder α] (hg : HiveGraph α β)
    (entry : Option ℕ) (q : α) (y0 : WithTop α) : Timed (List β) :=
  hg.walkDown q y0 hg.nodes.size entry

/-- Standalone query on a `HiveGraph`: one binary search in `topBST` followed by `queryFromEntry`.
-/
public def HiveGraph.query {α β : Type*} [LinearOrder α] (hg : HiveGraph α β)
    (q : α) (y0 : WithTop α) : Timed (List β) :=
  let rPred := hg.topBST.predSearch q
  let entry : Option ℕ := rPred.val.bind Prod.snd
  let rWalk := hg.queryFromEntry entry q y0
  ⟨rWalk.val, rPred.steps + rWalk.steps⟩

/-- Pair up consecutive bottom intervals `[(r₀, x₀, p₀), (r₁, x₁, p₁), ...]` into hive nodes and
promoted active walls for ray `rayIdx`. -/
public def pairBottomIntervals {α β : Type*} (rayIdx : ℕ) (yVal : WithTop α) (payload : β)
    (nodes : Array (HiveNode α β)) :
    List (ActiveWall α) → Timed (Array (HiveNode α β) × List (ActiveWall α))
  | [] => ⟨(nodes, []), 1⟩
  | [w] =>
    let nid := nodes.size
    let nd : HiveNode α β := ⟨rayIdx, yVal, payload, none, w.ptr, none⟩
    ⟨(nodes.push nd, [⟨w.rank, w.x, some nid⟩]), 1⟩
  | w₁ :: w₂ :: rest =>
    let nid := nodes.size
    let nd : HiveNode α β := ⟨rayIdx, yVal, payload, some w₂.x, w₁.ptr, w₂.ptr⟩
    let r := pairBottomIntervals rayIdx yVal payload (nodes.push nd) rest
    ⟨(r.val.1, ⟨w₁.rank, w₁.x, some nid⟩ :: r.val.2), r.steps + 1⟩

/-- Exact size, node-append, and step bounds of `pairBottomIntervals`. -/
public theorem pairBottomIntervals_bounds {α β : Type*} (rayIdx : ℕ) (yVal : WithTop α)
    (payload : β) (nodes : Array (HiveNode α β)) (ws : List (ActiveWall α)) :
    let r := pairBottomIntervals rayIdx yVal payload nodes ws
    r.val.1.size = nodes.size + r.val.2.length ∧
      2 * r.val.2.length ≤ ws.length + 1 ∧
      r.steps ≤ ws.length + 1 ∧
      (∀ i < nodes.size, r.val.1[i]? = nodes[i]?) ∧
      (∀ w ∈ r.val.2, ∃ u ∈ ws, w.rank = u.rank ∧ w.x = u.x) := by
  induction hn : ws.length using Nat.strong_induction_on generalizing ws nodes with
  | _ n ih =>
    match ws with
    | [] =>
      simp [pairBottomIntervals]
    | [w] =>
      simp only [List.length_singleton] at hn
      simp only [pairBottomIntervals, List.length_singleton, Array.size_push, List.mem_singleton]
      refine ⟨trivial, by omega, by omega, fun i hi ↦ ?_, fun w' hw' ↦ ?_⟩
      · rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
      · subst hw'; exact ⟨w, rfl, rfl, rfl⟩
    | w₁ :: w₂ :: rest =>
      simp only [List.length_cons] at hn
      have hlt : rest.length < n := by omega
      obtain ⟨hsz, h2, hst, hpres, hmem⟩ :=
        ih rest.length hlt (nodes.push ⟨rayIdx, yVal, payload, some w₂.x, w₁.ptr, w₂.ptr⟩) rest rfl
      simp only [pairBottomIntervals, List.length_cons, Array.size_push] at hsz h2 hst hpres hmem ⊢
      refine ⟨by omega, by omega, by omega, fun i hi ↦ ?_, fun w' hw' ↦ ?_⟩
      · rw [hpres i (by simp; omega), Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
      · rcases List.mem_cons.mp hw' with rfl | htl
        · exact ⟨w₁, by simp, rfl, rfl⟩
        · obtain ⟨u, hu, hrk, hx⟩ := hmem w' htl
          exact ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu), hrk, hx⟩

/-- Look up the pointer for query `q` in a strictly increasing list of active walls:
returns `none` if `q` is strictly left of the first wall, else `w.ptr` for the rightmost wall
with `w.x ≤ q`. -/
@[expose] public def wallListLookup {α : Type*} [LinearOrder α]
    (ws : List (ActiveWall α)) (q : α) : Option ℕ :=
  (ws.filter fun w ↦ decide (w.x ≤ q)).getLast?.bind ActiveWall.ptr

/-- Filter-last characterization of `wallListLookup`. -/
public theorem wallListLookup_eq_getLast {α : Type*} [LinearOrder α]
    (ws : List (ActiveWall α)) (q : α) :
    wallListLookup ws q = (ws.filter fun w ↦ decide (w.x ≤ q)).getLast?.bind ActiveWall.ptr := rfl

/-- Wall-list lookup on the empty list is `none`. -/
@[simp] public theorem wallListLookup_nil {α : Type*} [LinearOrder α] (q : α) :
    wallListLookup ([] : List (ActiveWall α)) q = none := rfl

/-- Exact downward-walk specification on a hive node array: starting from `ptr` at query `q`,
the sequence of visited `(rayIdx, yVal, payload)` nodes up to `y0` (or all visited rays when
`y0 = none`). To keep the invariant completely clean, we state the invariant for full walks
collecting `(rayIdx, yVal, payload)` down to `none`! -/
public def HiveGraph.traceFull {α β : Type*} [LinearOrder α] (nodes : Array (HiveNode α β))
    (q : α) : ℕ → Option ℕ → List (ℕ × WithTop α × β)
  | 0, _ => []
  | _, none => []
  | fuel + 1, some idx =>
    match nodes[idx]? with
    | none => []
    | some nd => (nd.rayIdx, nd.yVal, nd.payload) :: traceFull nodes q fuel (nd.nextAt q)

/-- All nodes in `nodes` have `rayIdx < bound` and every downward pointer points to a strictly
smaller array index `< i`. -/
public def HiveNodesValid {α β : Type*} (nodes : Array (HiveNode α β)) : Prop :=
  ∀ i (nd : HiveNode α β), nodes[i]? = some nd →
    (∀ j, nd.leftNext = some j → j < i) ∧
    (∀ j, nd.rightNext = some j → j < i)

/-- The empty array of hive nodes is trivially valid. -/
public theorem HiveNodesValid.empty {α β : Type*} :
    HiveNodesValid (#[] : Array (HiveNode α β)) := fun _ _ h ↦ by simp at h

/-- Under `HiveNodesValid`, `traceFull` starting at `some idx` (`idx < fuel`) only depends on
indices `≤ idx` and is invariant under pushing new nodes onto `nodes`. -/
public theorem traceFull_congr {α β : Type*} [LinearOrder α]
    {nodes₁ nodes₂ : Array (HiveNode α β)} (hv : HiveNodesValid nodes₁)
    (hagree : ∀ i < nodes₁.size, nodes₂[i]? = nodes₁[i]?) (q : α) :
    ∀ (fuel : ℕ) (ptr : Option ℕ),
      (∀ idx, ptr = some idx → idx < nodes₁.size ∧ idx < fuel) →
      HiveGraph.traceFull nodes₂ q fuel ptr = HiveGraph.traceFull nodes₁ q fuel ptr := by
  intro fuel
  induction fuel with
  | zero => intro ptr _; simp [HiveGraph.traceFull]
  | succ fuel ih =>
    intro ptr hbound
    cases ptr with
    | none => rfl
    | some idx =>
      obtain ⟨hsz, hlt⟩ := hbound idx rfl
      simp only [HiveGraph.traceFull, hagree idx hsz]
      cases hnd : nodes₁[idx]? with
      | none => rfl
      | some nd =>
        dsimp only
        congr 1
        apply ih
        intro j hj
        obtain ⟨hl, hr⟩ := hv idx nd hnd
        have hjlt : j < idx := by
          unfold HiveNode.nextAt at hj
          cases hsp : nd.splitX with
          | none => rw [hsp] at hj; exact hl j hj
          | some s =>
            rw [hsp] at hj
            dsimp only at hj
            split_ifs at hj
            · exact hr j hj
            · exact hl j hj
        exact ⟨lt_trans hjlt hsz, by omega⟩

/-- Under `HiveNodesValid`, `traceFull` is independent of `fuel` once `idx < fuel`. -/
public theorem traceFull_fuel_irrel {α β : Type*} [LinearOrder α]
    {nodes : Array (HiveNode α β)} (hv : HiveNodesValid nodes) (q : α) :
    ∀ (f₁ f₂ : ℕ) (ptr : Option ℕ),
      (∀ idx, ptr = some idx → idx < f₁ ∧ idx < f₂) →
      HiveGraph.traceFull nodes q f₁ ptr = HiveGraph.traceFull nodes q f₂ ptr := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ ptr h
    cases ptr with
    | none => cases f₂ <;> rfl
    | some idx => exact absurd (h idx rfl).1 (Nat.not_lt_zero _)
  | succ f₁ ih =>
    intro f₂ ptr h
    cases f₂ with
    | zero =>
      cases ptr with
      | none => rfl
      | some idx => exact absurd (h idx rfl).2 (Nat.not_lt_zero _)
    | succ f₂ =>
      cases ptr with
      | none => rfl
      | some idx =>
        simp only [HiveGraph.traceFull]
        cases hnd : nodes[idx]? with
        | none => rfl
        | some nd =>
          dsimp only
          congr 1
          apply ih
          intro j hj
          obtain ⟨hl, hr⟩ := hv idx nd hnd
          have hjlt : j < idx := by
            unfold HiveNode.nextAt at hj
            cases hsp : nd.splitX with
            | none => rw [hsp] at hj; exact hl j hj
            | some s =>
              rw [hsp] at hj
              dsimp only at hj
              split_ifs at hj
              · exact hr j hj
              · exact hl j hj
          obtain ⟨h1, h2⟩ := h idx rfl
          exact ⟨by omega, by omega⟩

/-- Key relation between `walkDown` and `traceFull`: when `traceFull` has non-increasing `yVal`,
`walkDown` returns exactly `(traceFull.filter (y0 < ·.2.1)).map (·.2.2)` in
`result.length + 1` steps! -/
public theorem walkDown_eq_of_traceFull_sorted {α β : Type*} [LinearOrder α]
    (hg : HiveGraph α β) (q : α) (y0 : WithTop α) :
    ∀ (fuel : ℕ) (ptr : Option ℕ),
      (HiveGraph.traceFull hg.nodes q fuel ptr).Pairwise (fun a b ↦ b.2.1 ≤ a.2.1) →
      (hg.walkDown q y0 fuel ptr).val =
        ((HiveGraph.traceFull hg.nodes q fuel ptr).filter
          fun t ↦ decide (y0 < t.2.1)).map (fun t ↦ t.2.2) ∧
        (hg.walkDown q y0 fuel ptr).steps = (hg.walkDown q y0 fuel ptr).val.length + 1 := by
  intro fuel
  induction fuel with
  | zero => intro ptr _; simp [HiveGraph.walkDown, HiveGraph.traceFull]
  | succ fuel ih =>
    intro ptr hpw
    cases ptr with
    | none => simp [HiveGraph.walkDown, HiveGraph.traceFull]
    | some idx =>
      simp only [HiveGraph.walkDown, HiveGraph.traceFull] at hpw ⊢
      cases hnd : hg.nodes[idx]? with
      | none => simp
      | some nd =>
        rw [hnd] at hpw
        dsimp only at hpw ⊢
        rw [List.pairwise_cons] at hpw
        split_ifs with hgt
        · obtain ⟨hval, hst⟩ := ih (nd.nextAt q) hpw.2
          refine ⟨by simp [hgt, hval], ?_⟩
          simp [hst]
        · have hnil :
              ((HiveGraph.traceFull hg.nodes q fuel (nd.nextAt q)).filter
                fun t ↦ decide (y0 < t.2.1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro t ht
            have hle := hpw.1 t ht
            simp [not_lt.mpr (le_trans hle (le_of_not_gt hgt))]
          simp [hgt, hnil]

/-- Key correctness lemma for `pairBottomIntervals`:
given strictly increasing `ws` whose pointers are `< nodes.size`, the newly emitted walls
`r.val.2` are strictly increasing, every pointer in `r.val.2` is `< r.val.1.size`, `HiveNodesValid`
is preserved, AND for every `q ≥ ws[0].x`, looking up `q` in `r.val.2` gives a hive node whose
`rayIdx, yVal, payload` is the current ray and whose `nextAt q` equals `wallListLookup ws q`!! -/
public theorem pairBottomIntervals_spec {α β : Type*} [LinearOrder α]
    (rayIdx : ℕ) (yVal : WithTop α) (payload : β) :
    ∀ (ws : List (ActiveWall α)) (nodes : Array (HiveNode α β)),
      HiveNodesValid nodes →
      ws.Pairwise (fun a b ↦ a.x < b.x) →
      (∀ w ∈ ws, ∀ j, w.ptr = some j → j < nodes.size) →
      let r := pairBottomIntervals rayIdx yVal payload nodes ws
      HiveNodesValid r.val.1 ∧
        r.val.2.Pairwise (fun a b ↦ a.x < b.x) ∧
        (∀ w ∈ r.val.2, ∀ j, w.ptr = some j → j < r.val.1.size) ∧
        (ws ≠ [] → r.val.2 ≠ [] ∧ (r.val.2.head?.map ActiveWall.x) = (ws.head?.map ActiveWall.x)) ∧
        ∀ q : α, (∃ w ∈ ws, w.x ≤ q) →
          ∃ idx nd,
            wallListLookup r.val.2 q = some idx ∧
            r.val.1[idx]? = some nd ∧
            nd.rayIdx = rayIdx ∧ nd.yVal = yVal ∧ nd.payload = payload ∧
            nd.nextAt q = wallListLookup ws q := by
  intro ws
  induction hn : ws.length using Nat.strong_induction_on generalizing ws with
  | _ n ih =>
    intro nodes hv hpw hptr
    match ws with
    | [] =>
      refine ⟨hv, List.Pairwise.nil, by simp [pairBottomIntervals], fun h ↦ absurd rfl h, ?_⟩
      intro q hex; rcases hex with ⟨_, hm, _⟩; simp at hm
    | [w] =>
      set nd : HiveNode α β := ⟨rayIdx, yVal, payload, none, w.ptr, none⟩
      have hv' : HiveNodesValid (nodes.push nd) := by
        intro i nd' hget
        by_cases hi : i < nodes.size
        · rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi] at hget
          exact hv i nd' hget
        · have heq : i = nodes.size := by
            have hlt : i < (nodes.push nd).size :=
              (Array.getElem?_eq_some_iff.mp hget).1
            simp at hlt; omega
          subst heq
          rw [Array.getElem?_push_size] at hget
          injection hget with hnd
          subst hnd
          exact ⟨fun j hj ↦ hptr w (by simp) j hj, fun _ h ↦ by cases h⟩
      refine ⟨hv', by simp [pairBottomIntervals], ?_, ?_, ?_⟩
      · intro w' hw' j hj
        simp only [pairBottomIntervals, List.mem_singleton] at hw'
        subst hw'
        injection hj with hj'
        subst hj'
        simp [pairBottomIntervals]
      · intro _
        simp [pairBottomIntervals]
      · intro q hex
        rcases hex with ⟨w', hw', hle⟩
        simp only [List.mem_singleton] at hw'
        subst hw'
        refine ⟨nodes.size, nd, ?_, Array.getElem?_push_size, rfl, rfl, rfl, ?_⟩
        · simp [pairBottomIntervals, wallListLookup, hle]
        · simp [nd, HiveNode.nextAt, wallListLookup, hle]
    | w₁ :: w₂ :: rest =>
      have hlt_len : rest.length < n := by simp at hn; omega
      rw [List.pairwise_cons] at hpw
      have hw₁_lt_w₂ : w₁.x < w₂.x := hpw.1 w₂ (by simp)
      have hpw_rest : rest.Pairwise (fun a b ↦ a.x < b.x) := (List.pairwise_cons.mp hpw.2).2
      set nd : HiveNode α β := ⟨rayIdx, yVal, payload, some w₂.x, w₁.ptr, w₂.ptr⟩
      have hv1 : HiveNodesValid (nodes.push nd) := by
        intro i nd' hget
        by_cases hi : i < nodes.size
        · rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi] at hget
          exact hv i nd' hget
        · have heq : i = nodes.size := by
            have hlt : i < (nodes.push nd).size :=
              (Array.getElem?_eq_some_iff.mp hget).1
            simp at hlt; omega
          subst heq
          rw [Array.getElem?_push_size] at hget
          injection hget with hnd
          subst hnd
          exact ⟨fun j hj ↦ hptr w₁ (by simp) j hj, fun j hj ↦ hptr w₂ (by simp) j hj⟩
      have hptr1 : ∀ w ∈ rest, ∀ j, w.ptr = some j → j < (nodes.push nd).size := by
        intro w hw j hj
        have := hptr w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) j hj
        simp; omega
      obtain ⟨hv2, hpw2, hptr2, hhead2, hq2⟩ :=
        ih rest.length hlt_len rest rfl (nodes.push nd) hv1 hpw_rest hptr1
      obtain ⟨_, _, _, hpres2, hmem2⟩ :=
        pairBottomIntervals_bounds rayIdx yVal payload (nodes.push nd) rest
      set rRest := pairBottomIntervals rayIdx yVal payload (nodes.push nd) rest
      have hw₁_lt_rest : ∀ u ∈ rRest.val.2, w₁.x < u.x := by
        intro u hu
        obtain ⟨v, hv_mem, _, hux⟩ := hmem2 u hu
        rw [hux]
        exact hpw.1 v (List.mem_cons_of_mem _ hv_mem)
      have hw₂_lt_rest : ∀ u ∈ rRest.val.2, w₂.x < u.x := by
        intro u hu
        obtain ⟨v, hv_mem, _, hux⟩ := hmem2 u hu
        rw [hux]
        exact (List.pairwise_cons.mp hpw.2).1 v hv_mem
      refine ⟨hv2, ?_, ?_, ?_, ?_⟩
      · simp only [pairBottomIntervals, List.pairwise_cons]
        exact ⟨hw₁_lt_rest, hpw2⟩
      · intro w hw j hj
        simp only [pairBottomIntervals, List.mem_cons] at hw
        rcases hw with rfl | htl
        · injection hj with hj'
          subst hj'
          have hsz : rRest.val.1.size = nodes.size + 1 + rRest.val.2.length := by
            simpa [rRest] using
              (pairBottomIntervals_bounds rayIdx yVal payload (nodes.push nd) rest).1
          change nodes.size < rRest.val.1.size
          omega
        · exact hptr2 w htl j hj
      · intro _
        simp [pairBottomIntervals]
      · intro q hex
        -- Check whether `rest` contains a wall `≤ q`
        by_cases hex_rest : ∃ w ∈ rest, w.x ≤ q
        · obtain ⟨idx, nd', hlu, hget, hri, hyv, hpl, hnxt⟩ := hq2 q hex_rest
          have hne_filt : (rRest.val.2.filter fun u ↦ decide (u.x ≤ q)) ≠ [] := by
            intro hnil
            simp [wallListLookup, hnil] at hlu
          have hne_rest_filt : (rest.filter fun u ↦ decide (u.x ≤ q)) ≠ [] := by
            rcases hex_rest with ⟨w, hw, hwx⟩
            intro hnil
            have hmemf : w ∈ rest.filter (fun u ↦ decide (u.x ≤ q)) :=
              List.mem_filter.mpr ⟨hw, decide_eq_true hwx⟩
            rw [hnil] at hmemf
            simp at hmemf
          have hlu_cons :
              wallListLookup (⟨w₁.rank, w₁.x, some nodes.size⟩ :: rRest.val.2) q =
                wallListLookup rRest.val.2 q := by
            unfold wallListLookup
            simp only [List.filter_cons]
            split_ifs
            · rw [List.getLast?_cons_of_ne_nil hne_filt]
            · rfl
          have hlu_ws :
              wallListLookup (w₁ :: w₂ :: rest) q = wallListLookup rest q := by
            unfold wallListLookup
            simp only [List.filter_cons]
            split_ifs <;> simp [List.getLast?_cons_of_ne_nil hne_rest_filt]
          refine ⟨idx, nd', ?_, hget, hri, hyv, hpl, ?_⟩
          · simp only [pairBottomIntervals]
            rw [hlu_cons, hlu]
          · rw [hnxt, hlu_ws]
        · -- No wall in `rest` has `x ≤ q`, so `q` lands in `w₁` or `w₂`!
          have hw₁_le : w₁.x ≤ q := by
            rcases hex with ⟨w, hw, hwx⟩
            rcases List.mem_cons.mp hw with rfl | h1
            · exact hwx
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact le_trans (le_of_lt hw₁_lt_w₂) hwx
              · exact absurd ⟨w, h2, hwx⟩ hex_rest
          have hr_nil : (rRest.val.2.filter fun u ↦ decide (u.x ≤ q)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro u hu
            obtain ⟨v, hv_mem, _, hux⟩ := hmem2 u hu
            rw [hux]
            simp only [decide_eq_true_eq, not_le]
            exact lt_of_not_ge fun hle ↦ hex_rest ⟨v, hv_mem, hle⟩
          have hrest_nil : (rest.filter fun u ↦ decide (u.x ≤ q)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv_mem
            simp only [decide_eq_true_eq, not_le]
            exact lt_of_not_ge fun hle ↦ hex_rest ⟨v, hv_mem, hle⟩
          refine ⟨nodes.size, nd, ?_, ?_, rfl, rfl, rfl, ?_⟩
          · change wallListLookup (⟨w₁.rank, w₁.x, some nodes.size⟩ :: rRest.val.2) q =
              some nodes.size
            simp [wallListLookup, hw₁_le, hr_nil]
          · change rRest.val.1[nodes.size]? = some nd
            rw [hpres2 nodes.size (by simp), Array.getElem?_push_size]
          · unfold HiveNode.nextAt wallListLookup
            by_cases hw₂_le : w₂.x ≤ q <;>
              simp [nd, hw₁_le, hw₂_le, hrest_nil]

/-- `pairBottomIntervals` preserves strict monotonicity of wall ranks. -/
public theorem pairBottomIntervals_pairwise_rank {α β : Type*} (rayIdx : ℕ) (yVal : WithTop α)
    (payload : β) :
    ∀ (ws : List (ActiveWall α)) (nodes : Array (HiveNode α β)),
      ws.Pairwise (fun a b ↦ a.rank < b.rank) →
      (pairBottomIntervals rayIdx yVal payload nodes ws).val.2.Pairwise
        (fun a b ↦ a.rank < b.rank) := by
  intro ws
  induction hn : ws.length using Nat.strong_induction_on generalizing ws with
  | _ n ih =>
    intro nodes hpw
    match ws with
    | [] => simp [pairBottomIntervals]
    | [_] => simp [pairBottomIntervals]
    | w₁ :: w₂ :: rest =>
      simp only [List.length_cons] at hn
      rw [List.pairwise_cons] at hpw
      have hpw_r := (List.pairwise_cons.mp hpw.2).2
      have hsub := ih rest.length (by omega) rest rfl
        (nodes.push ⟨rayIdx, yVal, payload, some w₂.x, w₁.ptr, w₂.ptr⟩) hpw_r
      simp only [pairBottomIntervals, List.pairwise_cons]
      refine ⟨?_, hsub⟩
      intro u hu
      obtain ⟨v, hv_m, hrk_eq, _⟩ :=
        (pairBottomIntervals_bounds rayIdx yVal payload
          (nodes.push ⟨rayIdx, yVal, payload, some w₂.x, w₁.ptr, w₂.ptr⟩) rest).2.2.2.2 u hu
      rw [hrk_eq]
      exact hpw.1 v (List.mem_cons_of_mem _ hv_m)

/-- Full trace from `none` is empty. -/
public theorem traceFull_none {α β : Type*} [LinearOrder α] (nodes : Array (HiveNode α β))
    (q : α) (fuel : ℕ) : HiveGraph.traceFull nodes q fuel none = [] := by
  cases fuel <;> rfl

/-- One unfolding step of `HiveGraph.traceFull` at `some idx` when `nodes[idx]? = some nd`. -/
public theorem traceFull_succ_some {α β : Type*} [LinearOrder α] (nodes : Array (HiveNode α β))
    (q : α) (fuel idx : ℕ) {nd : HiveNode α β} (hget : nodes[idx]? = some nd) :
    HiveGraph.traceFull nodes q (fuel + 1) (some idx) =
      (nd.rayIdx, nd.yVal, nd.payload) :: HiveGraph.traceFull nodes q fuel (nd.nextAt q) := by
  simp [HiveGraph.traceFull, hget]

/-- Unfolding equation for `HiveGraph.queryFromEntry`. -/
public theorem queryFromEntry_eq {α β : Type*} [LinearOrder α] (hg : HiveGraph α β)
    (entry : Option ℕ) (q : α) (y0 : WithTop α) :
    hg.queryFromEntry entry q y0 = hg.walkDown q y0 hg.nodes.size entry := by rfl

/-- Unfolding equation for `HiveGraph.query`. -/
public theorem query_eq {α β : Type*} [LinearOrder α] (hg : HiveGraph α β)
    (q : α) (y0 : WithTop α) :
    hg.query q y0 =
      let rPred := hg.topBST.predSearch q
      let rWalk := hg.queryFromEntry (rPred.val.bind Prod.snd) q y0
      ⟨rWalk.val, rPred.steps + rWalk.steps⟩ := by
  rfl

end Papers.arxiv_2603_11898
