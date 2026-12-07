module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekai Wu, Jiabao Jin, Peng Cheng, Wangze
   Ni, Haoyang Li, Lei Chen, Junjie Yao, Jingkuan Song, Heng Tao Shen, "MERIT: Efficient
   In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes",
   arXiv:2607.29173, https://arxiv.org/abs/2607.29173. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29173.AnnsSearch
public import Papers.arxiv_2607_29173.Defs
public import Papers.arxiv_2607_29173.LocalRepair
public import Papers.arxiv_2607_29173.VersionedEdges

import Mathlib.Tactic.NormNum

/-!
# Degree-Bounded `InsertAndPrune` and Full Algorithm 3 (`meritRepair`)

This module formalizes the degree-capped RNG-based `InsertAndPrune(G, u, w, M)` primitive and
the complete Algorithm 3 (`meritRepair`) composed with Algorithm 2 (`MERIT-Delete`) from Sections
4.1–4.3 of Zekai Wu et al., *"MERIT: Efficient In-Place Deletion for Dynamic Graph-Based
Approximate Nearest Neighbor Indexes"* (`arXiv:2607.29173`, `main.tex:525-544, 615-655, 672`).

## Main definitions

* `Papers.arxiv_2607_29173.insertAndPruneCandidates`,
  `Papers.arxiv_2607_29173.rngFilterCandidates`,
  `Papers.arxiv_2607_29173.insertAndPruneTargets`,
  `Papers.arxiv_2607_29173.insertAndPrune`: degree-capped (`≤ M = idx.maxDeg`), open-lune
  RNG-pruned, version-stamped, stale-compacting neighbor insertion (`InsertAndPrune(G, u, w, M)`).
* `Papers.arxiv_2607_29173.applyInsertAndPruneEdges`: sequential execution of a list of directed
  `InsertAndPrune` operations.
* `Papers.arxiv_2607_29173.meritRepair`: full Algorithm 3 (`MeritRepair`, `main.tex:627-652`)
  combining `knnSearchFiltered`, `repairCandidateSet`, `krMstDirectedEdges`, and
  `applyInsertAndPruneEdges`.

## Main results

* `Papers.arxiv_2607_29173.insertAndPrune_degreeBounded`,
  `Papers.arxiv_2607_29173.insertAndPrune_all_edgeValid`: `insertAndPrune` preserves
  `DegreeBounded`, `invalid`, and `version`, and ensures every entry in the rewritten adjacency
  list is `EdgeValid` (`main.tex:672`).
* `Papers.arxiv_2607_29173.mem_validOutNeighbors_insertAndPrune_of_unoccluded`: sharp survival
  criterion showing when an edge survives RNG pruning and degree truncation.
* `Papers.arxiv_2607_29173.meritRepair_preservesMeta`,
  `Papers.arxiv_2607_29173.meritRepair_degreeBounded`: `meritRepair` preserves index metadata
  and `DegreeBounded`.
* `Papers.arxiv_2607_29173.meritRepair_validDigraph_reachable`,
  `Papers.arxiv_2607_29173.meritDelete_meritRepair_spec`: under the sharp boundary conditions
  (degree headroom on `C` and no external RNG occlusion of MST backbone edges), full
  `meritDelete (meritRepair ...)` isolates `vd`, preserves `DegreeBounded`, and preserves mutual
  reachability on `C` in `toValidDigraph` (`main.tex:619, 644-647`).
* `Papers.arxiv_2607_29173.meritRepair_nonvacuity_witness`: unconditional 4-point witness in
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace Papers.arxiv_2607_29173

section InsertAndPrune

variable {V : Type*} {bVer : ℕ}

/-- Filtered candidate neighbors for `InsertAndPrune(G, u, w, M)`: all currently valid
outgoing neighbors of `u` together with `w` (if `w` is valid and `w ≠ u`), discarding stale,
invalid, and self-loop entries (`main.tex:645-646, 672`). -/
def insertAndPruneCandidates [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (u w : V) : Finset V :=
  (insert w (idx.validOutNeighbors u)).filter fun v ↦ idx.invalid v = false ∧ v ≠ u

/-- Membership characterization for `insertAndPruneCandidates`. -/
theorem mem_insertAndPruneCandidates_iff [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (u w v : V) :
    v ∈ insertAndPruneCandidates idx u w ↔
      (v = w ∨ v ∈ idx.validOutNeighbors u) ∧ idx.invalid v = false ∧ v ≠ u := by
  rw [show insertAndPruneCandidates idx u w =
      (insert w (idx.validOutNeighbors u)).filter fun v ↦ idx.invalid v = false ∧ v ≠ u from rfl]
  simp [Finset.mem_insert]

/-- Open-lune RNG pruning filter on candidate set `cand` from anchor `u` (`main.tex:619`). -/
noncomputable def rngFilterCandidates (δ : V → V → ℝ) (u : V) (cand : Finset V) :
    Finset V := by
  classical
  exact cand.filter fun v ↦ ∀ z ∈ cand, ¬ (δ u z < δ u v ∧ δ v z < δ u v)

/-- Membership characterization for `rngFilterCandidates`. -/
theorem mem_rngFilterCandidates_iff (δ : V → V → ℝ) (u : V) (cand : Finset V) (v : V) :
    v ∈ rngFilterCandidates δ u cand ↔
      v ∈ cand ∧ ∀ z ∈ cand, ¬ (δ u z < δ u v ∧ δ v z < δ u v) := by
  simp [rngFilterCandidates]

/-- Target vertices selected by `InsertAndPrune(G, u, w, M)`: RNG-pruned candidates sorted by
nondecreasing distance `δ u ·` and truncated to `M = idx.maxDeg` (`main.tex:645-646, 654`). -/
noncomputable def insertAndPruneTargets [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (u w : V) : Finset V := by
  classical
  let rngSurv := rngFilterCandidates δ u (insertAndPruneCandidates idx u w)
  exact ((rngSurv.toList.mergeSort
    (fun a b ↦ decide (δ u a ≤ δ u b))).take idx.maxDeg).toFinset

/-- `InsertAndPrune(G, u, w, M)` on a `DynamicGraphIndex` (Algorithm 3, Lines 13–14,
`main.tex:645-646, 654, 672`): omits stale entries in `u`'s list, inserts `w` if valid and
distinct from `u`, applies open-lune RNG pruning, enforces degree cap `idx.maxDeg`, and stamps
each surviving target with its current version. -/
noncomputable def insertAndPrune [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w : V) : DynamicGraphIndex V bVer where
  outAdj x :=
    if x = u then
      (insertAndPruneTargets idx δ u w).image idx.stampEdge
    else
      idx.outAdj x
  invalid := idx.invalid
  version := idx.version
  maxDeg := idx.maxDeg

/-- `insertAndPrune` preserves the logical invalidation bitmap. -/
@[simp] theorem insertAndPrune_invalid [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w x : V) :
    (insertAndPrune idx δ u w).invalid x = idx.invalid x := by rfl

/-- `insertAndPrune` preserves the global version table. -/
@[simp] theorem insertAndPrune_version [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w x : V) :
    (insertAndPrune idx δ u w).version x = idx.version x := by rfl

/-- `insertAndPrune` preserves `maxDeg`. -/
@[simp] theorem insertAndPrune_maxDeg [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w : V) :
    (insertAndPrune idx δ u w).maxDeg = idx.maxDeg := by rfl

/-- Updated adjacency list at `u` after `insertAndPrune`. -/
@[simp] theorem insertAndPrune_outAdj_self [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w : V) :
    (insertAndPrune idx δ u w).outAdj u =
      (insertAndPruneTargets idx δ u w).image idx.stampEdge := by
  change (if u = u then (insertAndPruneTargets idx δ u w).image idx.stampEdge else idx.outAdj u) = _
  simp

/-- `insertAndPrune` leaves all other vertices' adjacency lists unchanged. -/
theorem insertAndPrune_outAdj_ne [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) {u w x : V} (hx : x ≠ u) :
    (insertAndPrune idx δ u w).outAdj x = idx.outAdj x := by
  change (if x = u then (insertAndPruneTargets idx δ u w).image idx.stampEdge else idx.outAdj x) =
    idx.outAdj x
  simp [hx]

/-- `insertAndPrune` preserves `EdgeValid` pointwise. -/
theorem insertAndPrune_edgeValid_iff [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w : V) (e : VersionedEdge V bVer) :
    (insertAndPrune idx δ u w).EdgeValid e ↔ idx.EdgeValid e := by
  rw [DynamicGraphIndex.edgeValid_iff, DynamicGraphIndex.edgeValid_iff,
    insertAndPrune_version, insertAndPrune_invalid]

/-- `insertAndPrune` leaves `validOutNeighbors x` unchanged for `x ≠ u`. -/
theorem insertAndPrune_validOutNeighbors_ne [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) {u w x : V} (hx : x ≠ u) :
    (insertAndPrune idx δ u w).validOutNeighbors x = idx.validOutNeighbors x := by
  ext v
  simp only [DynamicGraphIndex.mem_validOutNeighbors_iff, insertAndPrune_outAdj_ne idx δ hx,
    insertAndPrune_edgeValid_iff]

/-- Every target selected by `insertAndPruneTargets` belongs to `insertAndPruneCandidates`. -/
theorem insertAndPruneTargets_subset_candidates [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (u w : V) :
    insertAndPruneTargets idx δ u w ⊆ insertAndPruneCandidates idx u w := by
  intro v hv
  unfold insertAndPruneTargets at hv
  dsimp only at hv
  have hmemTake := List.mem_toFinset.mp hv
  have hmemSort := List.mem_of_mem_take hmemTake
  have hmemList := (List.mergeSort_perm _ _).subset hmemSort
  exact ((mem_rngFilterCandidates_iff δ u (insertAndPruneCandidates idx u w) v).mp
    (Finset.mem_toList.mp hmemList)).left

/-- **Degree bound on `u`'s rewritten adjacency list**: `insertAndPrune` always produces an
adjacency list of size `≤ idx.maxDeg` (`main.tex:645-646, 654`). -/
theorem insertAndPrune_card_le_maxDeg [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w : V) :
    ((insertAndPrune idx δ u w).outAdj u).card ≤ idx.maxDeg := by
  rw [insertAndPrune_outAdj_self]
  refine Finset.card_image_le.trans ?_
  unfold insertAndPruneTargets
  dsimp only
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- `insertAndPrune` preserves `DegreeBounded` (`main.tex:654`). -/
theorem insertAndPrune_degreeBounded [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w : V) (hdeg : idx.DegreeBounded) :
    (insertAndPrune idx δ u w).DegreeBounded := by
  rw [DynamicGraphIndex.degreeBounded_iff] at hdeg ⊢
  intro x
  rw [insertAndPrune_maxDeg]
  by_cases hx : x = u
  · subst hx
    exact insertAndPrune_card_le_maxDeg idx δ x w
  · rw [insertAndPrune_outAdj_ne idx δ hx]
    exact hdeg x

/-- Every entry in `u`'s rewritten adjacency list after `insertAndPrune` is `EdgeValid`
(`main.tex:672`). -/
theorem insertAndPrune_all_edgeValid [DecidableEq V] (idx : DynamicGraphIndex V bVer)
    (δ : V → V → ℝ) (u w : V) {e : VersionedEdge V bVer}
    (he : e ∈ (insertAndPrune idx δ u w).outAdj u) :
    (insertAndPrune idx δ u w).EdgeValid e := by
  rw [insertAndPrune_outAdj_self, Finset.mem_image] at he
  rcases he with ⟨v, hv, rfl⟩
  have hcand := insertAndPruneTargets_subset_candidates idx δ u w hv
  have hvalid := ((mem_insertAndPruneCandidates_iff idx u w v).mp hcand).right.left
  rw [insertAndPrune_edgeValid_iff, DynamicGraphIndex.edgeValid_iff,
    DynamicGraphIndex.stampEdge_target, DynamicGraphIndex.stampEdge_version]
  exact ⟨rfl, hvalid⟩

/-- `validOutNeighbors u` after `insertAndPrune` is a subset of `insertAndPruneCandidates`. -/
theorem insertAndPrune_validOutNeighbors_subset [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (u w : V) :
    (insertAndPrune idx δ u w).validOutNeighbors u ⊆ insertAndPruneCandidates idx u w := by
  intro v hv
  rw [DynamicGraphIndex.mem_validOutNeighbors_iff, insertAndPrune_outAdj_self] at hv
  rcases hv with ⟨e, he, _, rfl⟩
  rw [Finset.mem_image] at he
  rcases he with ⟨t, ht, rfl⟩
  rw [DynamicGraphIndex.stampEdge_target]
  exact insertAndPruneTargets_subset_candidates idx δ u w ht

/-- **Survival criterion for `InsertAndPrune`**: a valid non-self candidate
`v ∈ insert w (idx.validOutNeighbors u)` remains in
`(insertAndPrune idx δ u w).validOutNeighbors u`
whenever no vertex in `insertAndPruneCandidates idx u w` open-lune occludes `(u, v)` and the
RNG-surviving set fits within `idx.maxDeg`. -/
theorem mem_validOutNeighbors_insertAndPrune_of_unoccluded [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (u w v : V)
    (hvMem : v ∈ insert w (idx.validOutNeighbors u))
    (hvValid : idx.invalid v = false) (hvNe : v ≠ u)
    (hnoOcc : ∀ z ∈ insertAndPruneCandidates idx u w, ¬ (δ u z < δ u v ∧ δ v z < δ u v))
    (hdegCap : (rngFilterCandidates δ u (insertAndPruneCandidates idx u w)).card ≤ idx.maxDeg) :
    v ∈ (insertAndPrune idx δ u w).validOutNeighbors u := by
  have hvCand : v ∈ insertAndPruneCandidates idx u w := by
    rw [mem_insertAndPruneCandidates_iff]
    exact ⟨Finset.mem_insert.mp hvMem, hvValid, hvNe⟩
  have hvRng : v ∈ rngFilterCandidates δ u (insertAndPruneCandidates idx u w) :=
    (mem_rngFilterCandidates_iff δ u (insertAndPruneCandidates idx u w) v).mpr ⟨hvCand, hnoOcc⟩
  have hvTarget : v ∈ insertAndPruneTargets idx δ u w := by
    unfold insertAndPruneTargets
    dsimp only
    set rngSurv := rngFilterCandidates δ u (insertAndPruneCandidates idx u w)
    have hlen :
        (rngSurv.toList.mergeSort (fun a b ↦ decide (δ u a ≤ δ u b))).length ≤
          idx.maxDeg := by
      have hperm :
          (rngSurv.toList.mergeSort (fun a b ↦ decide (δ u a ≤ δ u b))).Perm rngSurv.toList :=
        List.mergeSort_perm _ _
      rw [hperm.length_eq, Finset.length_toList]
      exact hdegCap
    rw [List.take_of_length_le hlen, List.mem_toFinset]
    exact (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr hvRng)
  rw [DynamicGraphIndex.mem_validOutNeighbors_iff]
  refine ⟨idx.stampEdge v, ?_, ?_, DynamicGraphIndex.stampEdge_target idx v⟩
  · rw [insertAndPrune_outAdj_self]
    exact Finset.mem_image.mpr ⟨v, hvTarget, rfl⟩
  · rw [insertAndPrune_edgeValid_iff, DynamicGraphIndex.edgeValid_iff,
      DynamicGraphIndex.stampEdge_target, DynamicGraphIndex.stampEdge_version]
    exact ⟨rfl, hvValid⟩

/-- Sequentially apply `insertAndPrune` over a list of directed edges `(u, w)` (`main.tex:644-647`).
-/
noncomputable def applyInsertAndPruneEdges [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (edges : List (V × V)) :
    DynamicGraphIndex V bVer :=
  edges.foldl (fun acc e ↦ insertAndPrune acc δ e.fst e.snd) idx

/-- `applyInsertAndPruneEdges` preserves `invalid`, `version`, and `maxDeg`. -/
theorem applyInsertAndPruneEdges_preserves_meta [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (edges : List (V × V)) :
    (applyInsertAndPruneEdges idx δ edges).invalid = idx.invalid ∧
      (applyInsertAndPruneEdges idx δ edges).version = idx.version ∧
      (applyInsertAndPruneEdges idx δ edges).maxDeg = idx.maxDeg := by
  induction edges generalizing idx with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨hInv, hVer, hDeg⟩ := ih (insertAndPrune idx δ e.fst e.snd)
    exact ⟨hInv, hVer, hDeg⟩

/-- `applyInsertAndPruneEdges` preserves `DegreeBounded` (`main.tex:654`). -/
theorem applyInsertAndPruneEdges_degreeBounded [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (edges : List (V × V))
    (hdeg : idx.DegreeBounded) :
    (applyInsertAndPruneEdges idx δ edges).DegreeBounded := by
  induction edges generalizing idx with
  | nil => exact hdeg
  | cons e rest ih =>
    exact ih (insertAndPrune idx δ e.fst e.snd)
      (insertAndPrune_degreeBounded idx δ e.fst e.snd hdeg)

/-- Vertices not appearing as the source of any edge in `edges` keep their original adjacency
list under `applyInsertAndPruneEdges`. -/
theorem applyInsertAndPruneEdges_outAdj_unchanged [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (edges : List (V × V)) {x : V}
    (hx : ∀ e ∈ edges, e.fst ≠ x) :
    (applyInsertAndPruneEdges idx δ edges).outAdj x = idx.outAdj x := by
  induction edges generalizing idx with
  | nil => rfl
  | cons e rest ih =>
    have hrest : ∀ e' ∈ rest, e'.fst ≠ x := fun e' he' ↦ hx e' (List.mem_cons_of_mem e he')
    have hne : x ≠ e.fst := (hx e (List.mem_cons_self ..)).symm
    calc
      (applyInsertAndPruneEdges idx δ (e :: rest)).outAdj x
          = (applyInsertAndPruneEdges (insertAndPrune idx δ e.fst e.snd) δ rest).outAdj x := rfl
      _ = (insertAndPrune idx δ e.fst e.snd).outAdj x :=
        ih (insertAndPrune idx δ e.fst e.snd) hrest
      _ = idx.outAdj x := insertAndPrune_outAdj_ne idx δ hne

private theorem applyInsertAndPruneEdges_preserves_set [DecidableEq V] (δ : V → V → ℝ)
    (allowed : V → Finset V) (S : List (V × V)) :
    ∀ (L : List (V × V)) (idx : DynamicGraphIndex V bVer),
      (∀ q ∈ S, (allowed q.fst).card ≤ idx.maxDeg) →
      (∀ q ∈ S, idx.validOutNeighbors q.fst ∪
        ((L.filter fun e ↦ e.fst = q.fst).map Prod.snd).toFinset ⊆ allowed q.fst) →
      (∀ p ∈ S, idx.invalid p.snd = false ∧ p.fst ≠ p.snd ∧
        (∀ z ∈ allowed p.fst, ¬ (δ p.fst z < δ p.fst p.snd ∧ δ p.snd z < δ p.fst p.snd)) ∧
        (p ∈ L ∨ p.snd ∈ idx.validOutNeighbors p.fst)) →
      ∀ p ∈ S, p.snd ∈ (applyInsertAndPruneEdges idx δ L).validOutNeighbors p.fst := by
  intro L
  induction L with
  | nil =>
    intro idx _ _ hS p hpS
    obtain ⟨_, _, _, hmem | hnbr⟩ := hS p hpS
    · cases hmem
    · exact hnbr
  | cons e rest ih =>
    intro idx hcap hall hS p hpS
    set idx₁ := insertAndPrune idx δ e.fst e.snd
    have hcap₁ : ∀ q ∈ S, (allowed q.fst).card ≤ idx₁.maxDeg := fun q hq ↦ hcap q hq
    have hall₁ : ∀ q ∈ S, idx₁.validOutNeighbors q.fst ∪
        ((rest.filter fun e' ↦ e'.fst = q.fst).map Prod.snd).toFinset ⊆ allowed q.fst := by
      intro q hqS v hv
      rw [Finset.mem_union] at hv
      have hTargetSub :
          ((rest.filter fun e' ↦ e'.fst = q.fst).map Prod.snd).toFinset ⊆
            (((e :: rest).filter fun e' ↦ e'.fst = q.fst).map Prod.snd).toFinset := by
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx ⊢
        rcases hx with ⟨r, hr, rfl⟩
        rw [List.mem_filter] at hr
        exact ⟨r, List.mem_filter.mpr ⟨List.mem_cons_of_mem e hr.left, hr.right⟩, rfl⟩
      rcases hv with hvNbr | hvRest
      · by_cases hqe : q.fst = e.fst
        · have hvNbr' : v ∈ idx₁.validOutNeighbors e.fst := hqe ▸ hvNbr
          have hcand := insertAndPrune_validOutNeighbors_subset idx δ e.fst e.snd hvNbr'
          have hmemIns := (mem_insertAndPruneCandidates_iff idx e.fst e.snd v).mp hcand
          rcases hmemIns.left with rfl | hvOld
          · apply hall q hqS
            rw [Finset.mem_union]
            right
            rw [List.mem_toFinset, List.mem_map]
            exact ⟨e, List.mem_filter.mpr
              ⟨List.mem_cons_self .., decide_eq_true hqe.symm⟩, rfl⟩
          · exact hall q hqS (Finset.mem_union.mpr (Or.inl (hqe ▸ hvOld)))
        · rw [insertAndPrune_validOutNeighbors_ne idx δ hqe] at hvNbr
          exact hall q hqS (Finset.mem_union.mpr (Or.inl hvNbr))
      · exact hall q hqS (Finset.mem_union.mpr (Or.inr (hTargetSub hvRest)))
    have hS₁ : ∀ q ∈ S, idx₁.invalid q.snd = false ∧ q.fst ≠ q.snd ∧
        (∀ z ∈ allowed q.fst, ¬ (δ q.fst z < δ q.fst q.snd ∧ δ q.snd z < δ q.fst q.snd)) ∧
        (q ∈ rest ∨ q.snd ∈ idx₁.validOutNeighbors q.fst) := by
      intro q hqS
      obtain ⟨hqVal, hqNe, hqNoOcc, hqMem⟩ := hS q hqS
      refine ⟨hqVal, hqNe, hqNoOcc, ?_⟩
      rcases hqMem with hqList | hqOld
      · rw [List.mem_cons] at hqList
        rcases hqList with rfl | hqRest
        · right
          have hcandSub : insertAndPruneCandidates idx q.fst q.snd ⊆ allowed q.fst := by
            intro z hz
            have hmem := (mem_insertAndPruneCandidates_iff idx q.fst q.snd z).mp hz
            rcases hmem.left with rfl | hzOld
            · apply hall q hqS
              rw [Finset.mem_union]
              right
              rw [List.mem_toFinset, List.mem_map]
              exact ⟨q, List.mem_filter.mpr ⟨List.mem_cons_self .., decide_eq_true rfl⟩, rfl⟩
            · exact hall q hqS (Finset.mem_union.mpr (Or.inl hzOld))
          refine mem_validOutNeighbors_insertAndPrune_of_unoccluded idx δ q.fst q.snd q.snd
            (Finset.mem_insert_self _ _) hqVal hqNe.symm ?_ ?_
          · intro z hz
            exact hqNoOcc z (hcandSub hz)
          · have hfilterSub :
                rngFilterCandidates δ q.fst (insertAndPruneCandidates idx q.fst q.snd) ⊆
                  insertAndPruneCandidates idx q.fst q.snd :=
              fun z hz ↦ ((mem_rngFilterCandidates_iff _ _ _ _).mp hz).left
            exact (Finset.card_le_card (hfilterSub.trans hcandSub)).trans (hcap q hqS)
        · exact Or.inl hqRest
      · by_cases hqe : q.fst = e.fst
        · right
          have hcandSub : insertAndPruneCandidates idx e.fst e.snd ⊆ allowed q.fst := by
            intro z hz
            have hmem := (mem_insertAndPruneCandidates_iff idx e.fst e.snd z).mp hz
            rcases hmem.left with rfl | hzOld
            · apply hall q hqS
              rw [Finset.mem_union]
              right
              rw [List.mem_toFinset, List.mem_map]
              exact ⟨e, List.mem_filter.mpr
                ⟨List.mem_cons_self .., decide_eq_true hqe.symm⟩, rfl⟩
            · exact hall q hqS (Finset.mem_union.mpr (Or.inl (hqe ▸ hzOld)))
          have hqOld' : q.snd ∈ idx.validOutNeighbors e.fst := hqe ▸ hqOld
          have hqNe' : q.snd ≠ e.fst := (hqe ▸ hqNe).symm
          have hqNoOcc' : ∀ z ∈ insertAndPruneCandidates idx e.fst e.snd,
              ¬ (δ e.fst z < δ e.fst q.snd ∧ δ q.snd z < δ e.fst q.snd) := by
            intro z hz
            exact hqe ▸ hqNoOcc z (hcandSub hz)
          have hdegCap' :
              (rngFilterCandidates δ e.fst (insertAndPruneCandidates idx e.fst e.snd)).card ≤
                idx.maxDeg := by
            have hfilterSub :
                rngFilterCandidates δ e.fst (insertAndPruneCandidates idx e.fst e.snd) ⊆
                  insertAndPruneCandidates idx e.fst e.snd :=
              fun z hz ↦ ((mem_rngFilterCandidates_iff _ _ _ _).mp hz).left
            exact (Finset.card_le_card (hfilterSub.trans hcandSub)).trans (hcap q hqS)
          have hmem := mem_validOutNeighbors_insertAndPrune_of_unoccluded idx δ e.fst e.snd q.snd
            (Finset.mem_insert_of_mem hqOld') hqVal hqNe' hqNoOcc' hdegCap'
          exact hqe ▸ hmem
        · right
          rwa [insertAndPrune_validOutNeighbors_ne idx δ hqe]
    exact ih idx₁ hcap₁ hall₁ hS₁ p hpS

/-- **Connectivity preservation for degree-capped global `InsertAndPrune`**: when every
candidate in `C` is valid, `edges` inserts directed edges inside `C` containing both directions
of an MST `T` of `C`, each vertex `u ∈ C` has degree headroom for `idx.validOutNeighbors u`
together with its `edges`-targets within `idx.maxDeg`, and no external valid neighbor `z ∉ C`
open-lune occludes any `T`-edge, `applyInsertAndPruneEdges idx δ edges` preserves all MST
edges and makes every pair `x, y ∈ C` mutually reachable in `toValidDigraph`
(`main.tex:619, 644-647`). -/
theorem applyInsertAndPruneEdges_validDigraph_reachable [DecidableEq V]
    (idx : DynamicGraphIndex V bVer) (δ : V → V → ℝ) (hSymm : ∀ x y, δ x y = δ y x)
    (C : Finset V) (edges : List (V × V)) (T : SimpleGraph C)
    (hvalidC : ∀ u ∈ C, idx.invalid u = false)
    (hedgesC : ∀ e ∈ edges, e.snd ∈ C)
    (hT_mst : IsMST (fun x y : C ↦ δ x.val y.val) (fun x y ↦ hSymm x.val y.val) T)
    (hT_edges : ∀ a b : C, T.Adj a b → (a.val, b.val) ∈ edges)
    (hdegCap : ∀ u ∈ C,
      (idx.validOutNeighbors u ∪
        ((edges.filter fun e ↦ e.fst = u).map Prod.snd).toFinset).card ≤ idx.maxDeg)
    (hnoExt : ∀ a b : C, T.Adj a b →
      ∀ z ∈ idx.validOutNeighbors a.val, z ∉ C →
        ¬ (δ a.val z < δ a.val b.val ∧ δ b.val z < δ a.val b.val))
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    DynamicGraphIndex.DigraphReachable
      (applyInsertAndPruneEdges idx δ edges).toValidDigraph x y := by
  classical
  let δC : C → C → ℝ := fun a b ↦ δ a.val b.val
  let hSymmC : ∀ a b : C, δC a b = δC b a := fun a b ↦ hSymm a.val b.val
  have hTRNG : T ≤ relativeNeighborhoodGraph δC hSymmC :=
    isMST_le_relativeNeighborhoodGraph δC hSymmC hT_mst
  let allowed : V → Finset V := fun u ↦
    idx.validOutNeighbors u ∪ ((edges.filter fun e ↦ e.fst = u).map Prod.snd).toFinset
  let S : List (V × V) :=
    (C.attach.product C.attach).toList.filterMap fun p ↦
      if T.Adj p.fst p.snd then some (p.fst.val, p.snd.val) else none
  have hS_pres : ∀ p ∈ S,
      p.snd ∈ (applyInsertAndPruneEdges idx δ edges).validOutNeighbors p.fst := by
    refine applyInsertAndPruneEdges_preserves_set δ allowed S edges idx ?_ ?_ ?_
    · intro q hqS
      rw [List.mem_filterMap] at hqS
      rcases hqS with ⟨⟨a, b⟩, _, hsome⟩
      split_ifs at hsome with hadj
      cases hsome
      exact hdegCap a.val a.property
    · intro q _
      exact subset_rfl
    · intro p hpS
      rw [List.mem_filterMap] at hpS
      rcases hpS with ⟨⟨a, b⟩, _, hsome⟩
      split_ifs at hsome with hadj
      cases hsome
      have habNe : a.val ≠ b.val := fun h ↦ hadj.ne (Subtype.ext h)
      refine ⟨hvalidC b.val b.property, habNe, ?_, Or.inl (hT_edges a b hadj)⟩
      intro z hzAllow
      rw [Finset.mem_union] at hzAllow
      by_cases hzC : z ∈ C
      · exact ((relativeNeighborhoodGraph_adj_iff δC hSymmC a b).mp (hTRNG hadj)).right ⟨z, hzC⟩
      · rcases hzAllow with hzNbr | hzEdge
        · exact hnoExt a b hadj z hzNbr hzC
        · rw [List.mem_toFinset, List.mem_map] at hzEdge
          rcases hzEdge with ⟨e, he, rfl⟩
          exact False.elim (hzC (hedgesC e (List.mem_filter.mp he).left))
  have hT_adj : ∀ a b : C, T.Adj a b →
      (applyInsertAndPruneEdges idx δ edges).toValidDigraph.Adj a.val b.val := by
    intro a b hadj
    rw [DynamicGraphIndex.toValidDigraph_adj_iff_mem]
    refine hS_pres (a.val, b.val) ?_
    rw [List.mem_filterMap]
    refine ⟨(a, b), Finset.mem_toList.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_attach C a, Finset.mem_attach C b⟩), ?_⟩
    simp [hadj]
  have hreach : ∀ a b : C, T.Reachable a b →
      DynamicGraphIndex.DigraphReachable
        (applyInsertAndPruneEdges idx δ edges).toValidDigraph a.val b.val := by
    intro a b hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact DynamicGraphIndex.digraphReachable_refl _ _
    | @cons p q r hpq _ ih =>
      exact DynamicGraphIndex.digraphReachable_trans
        (DynamicGraphIndex.digraphReachable_of_adj (hT_adj p q hpq)) ih
  have hTconn : T.Connected := ((isMST_iff δC hSymmC T).mp hT_mst).left.connected
  exact hreach ⟨x, hx⟩ ⟨y, hy⟩ (hTconn ⟨x, hx⟩ ⟨y, hy⟩)

/-! ### Full Algorithm 3 (`meritRepair`) and end-to-end `meritDelete` (`main.tex:525-655`) -/

/-- Full Algorithm 3 (`MeritRepair`, `main.tex:627-652`):
1. Runs bounded filtered search `R ← KnnSearchFiltered(idx, δ(vd, ·), ef'_c, ef'_c, ep)`
   (Line 1).
2. Builds `C = repairCandidateSet idx vd snap R` (Lines 2–3).
3. If `C` is nonempty, runs `k_r`-MST (`krMstDirectedEdges`) starting from
   `argmin_{u ∈ C} δ(u, ep)` and applies degree-capped RNG `insertAndPrune` for both `(u, w)` and
   `(w, u)` (Lines 4–17). -/
noncomputable def meritRepair [Fintype V] [DecidableEq V] (δ : V → V → ℝ) (ep : V)
    (efC kr : ℕ) (idx : DynamicGraphIndex V bVer) (vd : V) (snap : Finset V) :
    DynamicGraphIndex V bVer := by
  classical
  let R := (knnSearchFiltered idx (δ vd) efC efC ep).toFinset
  let C := repairCandidateSet idx vd snap R
  exact if hC : C.Nonempty then
    let δC : C → C → ℝ := fun x y ↦ δ x.val y.val
    let δep : C → ℝ := fun x ↦ δ x.val ep
    let edges := (@krMstDirectedEdges C _ ⟨⟨hC.choose, hC.choose_spec⟩⟩ _ δC δep kr).map
      fun p ↦ (p.fst.val, p.snd.val)
    applyInsertAndPruneEdges idx δ edges
  else
    idx

/-- `meritRepair` preserves the logical invalidation bitmap and global version table
(`DynamicGraphIndex.PreservesMeta`, `main.tex:519, 537`). -/
theorem meritRepair_preservesMeta [Fintype V] [DecidableEq V] (δ : V → V → ℝ) (ep : V)
    (efC kr : ℕ) :
    DynamicGraphIndex.PreservesMeta (meritRepair (V := V) (bVer := bVer) δ ep efC kr) := by
  classical
  rw [DynamicGraphIndex.preservesMeta_iff]
  intro idx vd snap u
  unfold meritRepair
  dsimp only
  split_ifs with hC
  · obtain ⟨hInv, hVer, _⟩ := applyInsertAndPruneEdges_preserves_meta idx δ _
    exact ⟨congrFun hInv u, congrFun hVer u⟩
  · exact ⟨rfl, rfl⟩

/-- `meritRepair` preserves `DegreeBounded` (`main.tex:654`). -/
theorem meritRepair_degreeBounded [Fintype V] [DecidableEq V] (δ : V → V → ℝ) (ep : V)
    (efC kr : ℕ) (idx : DynamicGraphIndex V bVer) (vd : V) (snap : Finset V)
    (hdeg : idx.DegreeBounded) :
    (meritRepair δ ep efC kr idx vd snap).DegreeBounded := by
  classical
  unfold meritRepair
  dsimp only
  split_ifs with hC
  · exact applyInsertAndPruneEdges_degreeBounded idx δ _ hdeg
  · exact hdeg

/-- **Algorithm 3 connectivity preservation for degree-capped `meritRepair`**:
when the candidate set `C` is nonempty, `kr ≥ 1`, every vertex in `C` has degree headroom for its
pre-existing valid out-neighbors and `krMstRepairGraph` repair neighbors within `idx.maxDeg`, and
no external valid neighbor `z ∉ C` open-lune occludes any `primBackbone` edge, `meritRepair`
preserves `DegreeBounded` and makes all `x, y ∈ C` mutually reachable in `toValidDigraph`
(`main.tex:619, 627-655`). -/
theorem meritRepair_validDigraph_reachable [Fintype V] [DecidableEq V] (δ : V → V → ℝ)
    (hSymm : ∀ x y, δ x y = δ y x) (ep : V) (efC : ℕ) {kr : ℕ} (hkr : 1 ≤ kr)
    (idx : DynamicGraphIndex V bVer) (vd : V) (snap : Finset V)
    (hC : (repairCandidateSet idx vd snap
      (knnSearchFiltered idx (δ vd) efC efC ep).toFinset).Nonempty)
    (hdegCap :
      let R := (knnSearchFiltered idx (δ vd) efC efC ep).toFinset
      let C := repairCandidateSet idx vd snap R
      let H := @krMstRepairGraph C _ ⟨⟨hC.choose, hC.choose_spec⟩⟩ _
        (fun x y : C ↦ δ x.val y.val) (fun x : C ↦ δ x.val ep) kr
      ∀ u : C, ((idx.validOutNeighbors u.val : Set V) ∪
        Subtype.val '' H.neighborSet u).ncard ≤ idx.maxDeg)
    (hnoExt :
      let R := (knnSearchFiltered idx (δ vd) efC efC ep).toFinset
      let C := repairCandidateSet idx vd snap R
      let T := @primBackbone C _ ⟨⟨hC.choose, hC.choose_spec⟩⟩ _
        (fun x y : C ↦ δ x.val y.val) (fun x : C ↦ δ x.val ep) kr
      ∀ a b : C, T.Adj a b → ∀ z ∈ idx.validOutNeighbors a.val, z ∉ C →
        ¬ (δ a.val z < δ a.val b.val ∧ δ b.val z < δ a.val b.val))
    {x y : V}
    (hx : x ∈ repairCandidateSet idx vd snap
      (knnSearchFiltered idx (δ vd) efC efC ep).toFinset)
    (hy : y ∈ repairCandidateSet idx vd snap
      (knnSearchFiltered idx (δ vd) efC efC ep).toFinset) :
    DynamicGraphIndex.DigraphReachable
      (meritRepair δ ep efC kr idx vd snap).toValidDigraph x y := by
  classical
  let R := (knnSearchFiltered idx (δ vd) efC efC ep).toFinset
  let C := repairCandidateSet idx vd snap R
  let _instC : Nonempty C := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  let δC : C → C → ℝ := fun a b ↦ δ a.val b.val
  let hSymmC : ∀ a b : C, δC a b = δC b a := fun a b ↦ hSymm a.val b.val
  let δep : C → ℝ := fun a ↦ δ a.val ep
  let edges := (krMstDirectedEdges δC δep kr).map fun p ↦ (p.fst.val, p.snd.val)
  have hEq : meritRepair δ ep efC kr idx vd snap = applyInsertAndPruneEdges idx δ edges := by
    unfold meritRepair
    dsimp only
    split_ifs
    rfl
  rw [hEq]
  refine applyInsertAndPruneEdges_validDigraph_reachable idx δ hSymm C edges
    (primBackbone δC δep kr) ?_ ?_ (primBackbone_isMST δC hSymmC δep kr) ?_ ?_ hnoExt hx hy
  · intro u hu
    exact mem_repairCandidateSet_valid idx vd snap R hu
  · intro e he
    rw [List.mem_map] at he
    rcases he with ⟨p, _, rfl⟩
    exact p.snd.property
  · intro a b hab
    rw [List.mem_map]
    exact ⟨(a, b), primBackbone_adj_mem_krMstDirectedEdges δC δep hkr hab, rfl⟩
  · intro u hu
    have hsub :
        ((idx.validOutNeighbors u ∪ ((edges.filter fun e ↦ e.fst = u).map Prod.snd).toFinset :
          Finset V) : Set V) ⊆
          (idx.validOutNeighbors u : Set V) ∪
            Subtype.val '' (krMstRepairGraph δC δep kr).neighborSet ⟨u, hu⟩ := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_union] at hz
      rcases hz with hzOld | hzEdge
      · exact Or.inl hzOld
      · right
        rw [List.mem_toFinset, List.mem_map] at hzEdge
        rcases hzEdge with ⟨e, he, rfl⟩
        rw [List.mem_filter] at he
        have he1 : e.fst = u := of_decide_eq_true he.right
        have heMem : e ∈ edges := he.left
        rw [List.mem_map] at heMem
        rcases heMem with ⟨p, hp, rfl⟩
        have hpAdj := (krMstDirectedEdges_mem_repairGraph δC δep kr hp).left
        have hp1 : p.fst = ⟨u, hu⟩ := Subtype.ext he1
        rw [hp1] at hpAdj
        exact ⟨p.snd, hpAdj, rfl⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hdegCap ⟨u, hu⟩)

/-- **End-to-end Algorithm 2 + Algorithm 3 specification**: executing
`meritDelete (meritRepair δ ep efC kr) idx vd` on a valid vertex `vd` isolates `vd` in
`toValidDigraph`, preserves `DegreeBounded`, and preserves mutual reachability of every pair
`x, y ∈ C` in the final post-deletion graph `toValidDigraph` (`main.tex:525-544, 619, 627-655`).
-/
theorem meritDelete_meritRepair_spec [Fintype V] [DecidableEq V] (δ : V → V → ℝ)
    (hSymm : ∀ x y, δ x y = δ y x) (ep : V) (efC : ℕ) {kr : ℕ} (hkr : 1 ≤ kr)
    (idx : DynamicGraphIndex V bVer) {vd : V} (hvalid : idx.invalid vd = false)
    (hdeg : idx.DegreeBounded)
    (hC :
      let idx1 := idx.markInvalid vd
      let snap := idx1.snapshotOutNeighbors vd
      let R := (knnSearchFiltered idx1 (δ vd) efC efC ep).toFinset
      (repairCandidateSet idx1 vd snap R).Nonempty)
    (hdegCap :
      let idx1 := idx.markInvalid vd
      let snap := idx1.snapshotOutNeighbors vd
      let R := (knnSearchFiltered idx1 (δ vd) efC efC ep).toFinset
      let C := repairCandidateSet idx1 vd snap R
      let H := @krMstRepairGraph C _ ⟨⟨hC.choose, hC.choose_spec⟩⟩ _
        (fun x y : C ↦ δ x.val y.val) (fun x : C ↦ δ x.val ep) kr
      ∀ u : C, ((idx1.validOutNeighbors u.val : Set V) ∪
        Subtype.val '' H.neighborSet u).ncard ≤ idx1.maxDeg)
    (hnoExt :
      let idx1 := idx.markInvalid vd
      let snap := idx1.snapshotOutNeighbors vd
      let R := (knnSearchFiltered idx1 (δ vd) efC efC ep).toFinset
      let C := repairCandidateSet idx1 vd snap R
      let T := @primBackbone C _ ⟨⟨hC.choose, hC.choose_spec⟩⟩ _
        (fun x y : C ↦ δ x.val y.val) (fun x : C ↦ δ x.val ep) kr
      ∀ a b : C, T.Adj a b → ∀ z ∈ idx1.validOutNeighbors a.val, z ∉ C →
        ¬ (δ a.val z < δ a.val b.val ∧ δ b.val z < δ a.val b.val)) :
    let idx1 := idx.markInvalid vd
    let snap := idx1.snapshotOutNeighbors vd
    let C := repairCandidateSet idx1 vd snap (knnSearchFiltered idx1 (δ vd) efC efC ep).toFinset
    let idx' := DynamicGraphIndex.meritDelete (meritRepair δ ep efC kr) idx vd
    idx'.invalid vd = true ∧
      idx'.version vd = idx.version vd + 1 ∧
      idx'.outAdj vd = ∅ ∧
      (∀ u, ¬ idx'.toValidDigraph.Adj u vd) ∧
      (∀ w, ¬ idx'.toValidDigraph.Adj vd w) ∧
      idx'.DegreeBounded ∧
      (∀ x ∈ C, ∀ y ∈ C, DynamicGraphIndex.DigraphReachable idx'.toValidDigraph x y) := by
  intro idx1 snap C idx'
  obtain ⟨hInv, hVer, hOut, hNoIn, hNoOut⟩ :=
    DynamicGraphIndex.meritDelete_isolated_in_validDigraph
      (meritRepair_preservesMeta δ ep efC kr) idx hvalid
  let idx2 := meritRepair δ ep efC kr idx1 vd snap
  have hdef : idx' = (idx2.bumpVersion vd).clearOutEdges vd :=
    DynamicGraphIndex.meritDelete_of_invalid_false (meritRepair δ ep efC kr) idx hvalid
  have hdeg1 : idx1.DegreeBounded := by
    rw [DynamicGraphIndex.degreeBounded_iff] at hdeg ⊢
    intro u
    rw [DynamicGraphIndex.markInvalid_outAdj, DynamicGraphIndex.markInvalid_maxDeg]
    exact hdeg u
  have hdeg2 : idx2.DegreeBounded :=
    meritRepair_degreeBounded δ ep efC kr idx1 vd snap hdeg1
  have hdeg' : idx'.DegreeBounded := by
    rw [DynamicGraphIndex.degreeBounded_iff] at hdeg2 ⊢
    intro u
    rw [hdef, DynamicGraphIndex.clearOutEdges_maxDeg, DynamicGraphIndex.bumpVersion_maxDeg]
    by_cases hu : u = vd
    · subst hu
      simp
    · rw [DynamicGraphIndex.clearOutEdges_outAdj_ne _ hu, DynamicGraphIndex.bumpVersion_outAdj]
      exact hdeg2 u
  have hidx2Inv : idx2.invalid vd = true := by
    rw [((DynamicGraphIndex.preservesMeta_iff _).mp
      (meritRepair_preservesMeta δ ep efC kr) idx1 vd snap vd).left]
    exact DynamicGraphIndex.markInvalid_invalid_self idx vd
  have hreachLift : ∀ a b : V, a ≠ vd →
      DynamicGraphIndex.DigraphReachable idx2.toValidDigraph a b →
      DynamicGraphIndex.DigraphReachable idx'.toValidDigraph a b := by
    intro a b ha hr
    rw [DynamicGraphIndex.digraphReachable_iff] at hr ⊢
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q hrp hpq ih =>
      have hpNe : p ≠ vd := by
        cases hrp with
        | refl => exact ha
        | tail _ hrstep =>
          rw [DynamicGraphIndex.toValidDigraph_adj_iff] at hrstep
          rcases hrstep with ⟨e, _, hev, ht⟩
          intro hEq
          subst hEq
          rw [DynamicGraphIndex.edgeValid_iff, ht, hidx2Inv] at hev
          exact Bool.noConfusion hev.right
      have hqNe : q ≠ vd := by
        rw [DynamicGraphIndex.toValidDigraph_adj_iff] at hpq
        rcases hpq with ⟨e, _, hev, ht⟩
        intro hEq
        subst hEq
        rw [DynamicGraphIndex.edgeValid_iff, ht, hidx2Inv] at hev
        exact Bool.noConfusion hev.right
      refine ih.tail ?_
      rw [DynamicGraphIndex.toValidDigraph_adj_iff] at hpq ⊢
      rcases hpq with ⟨e, he, hev, ht⟩
      refine ⟨e, ?_, ?_, ht⟩
      · rw [hdef, DynamicGraphIndex.clearOutEdges_outAdj_ne _ hpNe,
          DynamicGraphIndex.bumpVersion_outAdj]
        exact he
      · rw [DynamicGraphIndex.edgeValid_iff, hdef, DynamicGraphIndex.clearOutEdges_version,
          DynamicGraphIndex.clearOutEdges_invalid,
          DynamicGraphIndex.bumpVersion_version_ne _ (ht ▸ hqNe),
          DynamicGraphIndex.bumpVersion_invalid]
        rw [DynamicGraphIndex.edgeValid_iff] at hev
        exact hev
  refine ⟨hInv, hVer, hOut, hNoIn, hNoOut, hdeg', fun x hx y hy ↦ ?_⟩
  have hxNe : x ≠ vd := by
    intro hEq
    subst hEq
    exact vd_notMem_repairCandidateSet idx1 (DynamicGraphIndex.markInvalid_invalid_self idx x)
      snap _ hx
  exact hreachLift x y hxNe
    (meritRepair_validDigraph_reachable δ hSymm ep efC hkr idx1 vd snap hC hdegCap hnoExt hx hy)

/-- Concrete non-degenerate 4-point witness in `EuclideanSpace ℝ (Fin 2)` for end-to-end
`meritDelete (meritRepair δ ep 2 2) idx 0`: deleting vertex `0` isolates `0`, preserves
`DegreeBounded` (`maxDeg = 3`), and leaves all candidates in `C` mutually reachable in
`toValidDigraph`. -/
theorem meritRepair_nonvacuity_witness :
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![2, 1]]
    let δ : Fin 4 → Fin 4 → ℝ := fun i j ↦ dist (pts i) (pts j)
    let idx : DynamicGraphIndex (Fin 4) meritVerBits :=
      { outAdj := fun u ↦
          if u = 0 then {⟨1, 0#16⟩, ⟨2, 0#16⟩, ⟨3, 0#16⟩}
          else if u = 1 then {⟨0, 0#16⟩}
          else ∅
        invalid := fun _ ↦ false
        version := fun _ ↦ 0#16
        maxDeg := 3 }
    let idx1 := idx.markInvalid 0
    let snap := idx1.snapshotOutNeighbors 0
    let C := repairCandidateSet idx1 0 snap (knnSearchFiltered idx1 (δ 0) 2 2 1).toFinset
    let idx' := DynamicGraphIndex.meritDelete (meritRepair δ 1 2 2) idx 0
    idx'.invalid 0 = true ∧
      idx'.outAdj 0 = ∅ ∧
      idx'.DegreeBounded ∧
      1 ∈ C ∧ 2 ∈ C ∧ 3 ∈ C ∧
      (∀ x ∈ C, ∀ y ∈ C, DynamicGraphIndex.DigraphReachable idx'.toValidDigraph x y) := by
  intro pts δ idx idx1 snap C idx'
  have hSymm : ∀ x y : Fin 4, δ x y = δ y x := fun x y ↦ dist_comm (pts x) (pts y)
  have hvalid0 : idx.invalid 0 = false := rfl
  have hdeg : idx.DegreeBounded := by
    rw [DynamicGraphIndex.degreeBounded_iff]
    intro u
    fin_cases u
    · dsimp [idx]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    · simp [idx]
    · simp [idx]
    · simp [idx]
  have hsnap : snap = {1, 2, 3} := by
    dsimp only [snap]
    rw [DynamicGraphIndex.snapshotOutNeighbors_eq]
    ext u
    rw [DynamicGraphIndex.mem_rawOutNeighbors_iff]
    fin_cases u <;> simp [idx, idx1]
  have hCsub : C = {1, 2, 3} := by
    ext u
    rw [mem_repairCandidateSet_iff, hsnap]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hu, _⟩ | ⟨_, huVal, _⟩)
      · exact hu
      · fin_cases u
        · simp [idx1, DynamicGraphIndex.markInvalid_invalid_self] at huVal
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · intro hu
      left
      refine ⟨hu, ?_⟩
      rcases hu with rfl | rfl | rfl <;>
        exact DynamicGraphIndex.markInvalid_invalid_ne idx (by decide)
  have h1C : (1 : Fin 4) ∈ C := by rw [hCsub]; decide
  have h2C : (2 : Fin 4) ∈ C := by rw [hCsub]; decide
  have h3C : (3 : Fin 4) ∈ C := by rw [hCsub]; decide
  have hCne : C.Nonempty := ⟨1, h1C⟩
  have hdegCap :
      let R := (knnSearchFiltered idx1 (δ 0) 2 2 1).toFinset
      let C' := repairCandidateSet idx1 0 snap R
      let H := @krMstRepairGraph C' _ ⟨⟨hCne.choose, hCne.choose_spec⟩⟩ _
        (fun x y : C' ↦ δ x.val y.val) (fun x : C' ↦ δ x.val 1) 2
      ∀ u : C', ((idx1.validOutNeighbors u.val : Set (Fin 4)) ∪
        Subtype.val '' H.neighborSet u).ncard ≤ idx1.maxDeg := by
    dsimp only
    intro u
    have hsub : (idx1.validOutNeighbors u.val : Set (Fin 4)) ∪
        Subtype.val '' (@krMstRepairGraph C _ ⟨⟨hCne.choose, hCne.choose_spec⟩⟩ _
          (fun x y : C ↦ δ x.val y.val) (fun x : C ↦ δ x.val 1) 2).neighborSet u ⊆
        (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro z hz
      rcases hz with hzNbr | ⟨w, _, rfl⟩
      · have hzVal : idx1.invalid z = false :=
          idx1.invalid_eq_false_of_mem_validOutNeighbors (Finset.mem_coe.mp hzNbr)
        rw [Finset.mem_coe]
        fin_cases z
        · simp [idx1, DynamicGraphIndex.markInvalid_invalid_self] at hzVal
        · decide
        · decide
        · decide
      · rcases w with ⟨wv, hwp⟩
        have hwVal : idx1.invalid wv = false := mem_repairCandidateSet_valid _ _ _ _ hwp
        rw [Finset.mem_coe]
        fin_cases wv
        · simp [idx1, DynamicGraphIndex.markInvalid_invalid_self] at hwVal
        · simp
        · simp
        · simp
    calc
      ((idx1.validOutNeighbors u.val : Set (Fin 4)) ∪
          Subtype.val '' (@krMstRepairGraph C _ ⟨⟨hCne.choose, hCne.choose_spec⟩⟩ _
            (fun x y : C ↦ δ x.val y.val) (fun x : C ↦ δ x.val 1) 2).neighborSet u).ncard
          ≤ (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = ({1, 2, 3} : Finset (Fin 4)).card := Set.ncard_coe_finset _
      _ = 3 := by decide
      _ = idx1.maxDeg := by rw [DynamicGraphIndex.markInvalid_maxDeg]
  have hnoExt :
      let R := (knnSearchFiltered idx1 (δ 0) 2 2 1).toFinset
      let C' := repairCandidateSet idx1 0 snap R
      let T := @primBackbone C' _ ⟨⟨hCne.choose, hCne.choose_spec⟩⟩ _
        (fun x y : C' ↦ δ x.val y.val) (fun x : C' ↦ δ x.val 1) 2
      ∀ a b : C', T.Adj a b → ∀ z ∈ idx1.validOutNeighbors a.val, z ∉ C' →
        ¬ (δ a.val z < δ a.val b.val ∧ δ b.val z < δ a.val b.val) := by
    dsimp only
    intro a b _ z hzNbr hzNotC
    have hzVal : idx1.invalid z = false := idx1.invalid_eq_false_of_mem_validOutNeighbors hzNbr
    have hzC : z ∈ C := by
      rw [hCsub]
      fin_cases z
      · simp [idx1, DynamicGraphIndex.markInvalid_invalid_self] at hzVal
      · decide
      · decide
      · decide
    exact (hzNotC hzC).elim
  obtain ⟨hInv, _, hOut, _, _, hDegB, hReach⟩ :=
    meritDelete_meritRepair_spec δ hSymm 1 2 (by norm_num) idx hvalid0 hdeg hCne hdegCap hnoExt
  exact ⟨hInv, hOut, hDegB, h1C, h2C, h3C, hReach⟩

end InsertAndPrune

end Papers.arxiv_2607_29173
