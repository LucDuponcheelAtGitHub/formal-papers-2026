module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thieu Khang Nguyen, Thu Huong Dang,
   Truong-Son Hy, "A Hybrid Matheuristic Framework for the Chinese Postman Problem with
   Load-Dependent Costs", arXiv:2607.22542v1, https://arxiv.org/abs/2607.22542. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22542.Defs
public import Papers.arxiv_2607_22542.TourDecomposition
public import Papers.arxiv_2607_22542.Witnesses
public import Papers.arxiv_2607_22542.DynamicProgramming
public import Papers.arxiv_2607_22542.Metaheuristics
public import Papers.arxiv_2607_22542.MilpFormulation
public import Papers.arxiv_2607_22542.MilpEquivalence
public import Papers.arxiv_2607_22542.AntColony

import Mathlib.Data.List.Permutation

/-!
# Chinese Postman Problem with Load-Dependent Costs: MaLD Matheuristic Framework

Formalization of the MaLD hybrid matheuristic (Algorithm 1, `main.tex:282-303`), the general
shift local search (Algorithm 2, `main.tex:314-332`), the deadhead-prefix edge reordering procedure
(Algorithm 3, `main.tex:471-495`), the reduced-window MILP intensification bridge (Section 3.5,
Eqs. (17)–(19), `main.tex:503-507`), and end-to-end invariant and cost bounds for
the Chinese Postman Problem with load-dependent costs (CPP-LC), corresponding to Section 3
(`main.tex:262-546`) of Thieu Khang Nguyen, Thu Huong Dang, and Truong-Son Hy,
*"A Hybrid Matheuristic Framework for the Chinese Postman Problem with Load-Dependent Costs"*
(`arXiv:2607.22542v1`, `main.tex`).

## Main declarations

- **General shift local search (Algorithm 2)**:
  - `Papers.arxiv_2607_22542.extractByIndices`,
    `Papers.arxiv_2607_22542.extractByIndices_perm`,
    `Papers.arxiv_2607_22542.generalShiftCand`,
    `Papers.arxiv_2607_22542.generalShiftCand_perm`,
    `Papers.arxiv_2607_22542.generalShiftStep`,
    `Papers.arxiv_2607_22542.generalShiftSearch`,
    `Papers.arxiv_2607_22542.generalShiftSearch_perm`,
    `Papers.arxiv_2607_22542.dpCost_generalShiftSearch_le`.
- **Reordering procedure (Algorithm 3)**:
  - `Papers.arxiv_2607_22542.reorderingSingleMove`,
    `Papers.arxiv_2607_22542.reorderingSingleMove_perm`,
    `Papers.arxiv_2607_22542.reorderingSingleMove_none_iff`,
    `Papers.arxiv_2607_22542.reorderingLoop`,
    `Papers.arxiv_2607_22542.reorderingProcedure`,
    `Papers.arxiv_2607_22542.reorderingProcedure_perm`,
    `Papers.arxiv_2607_22542.reorderingProcedure_fixed_point_precedence`.
- **Reduced-window MILP intensification and MaLD outer loop (Algorithm 1)**:
  - `Papers.arxiv_2607_22542.reducedMilpCandidateSeq`,
    `Papers.arxiv_2607_22542.reducedMilpCandidateSeq_perm_edges`,
    `Papers.arxiv_2607_22542.dpCost_reducedMilpCandidateSeq_le`,
    `Papers.arxiv_2607_22542.tourOptVal_le_reducedMilpOptVal_of_segmentedTour`,
    `Papers.arxiv_2607_22542.maldIntensificationLoop`,
    `Papers.arxiv_2607_22542.maldIntensificationLoop_early_break`,
    `Papers.arxiv_2607_22542.maldOuterStep`,
    `Papers.arxiv_2607_22542.maldRun`,
    `Papers.arxiv_2607_22542.maldRun_perm_edges`,
    `Papers.arxiv_2607_22542.maldRun_cost_le_gch`,
    `Papers.arxiv_2607_22542.tourOptVal_le_dpCost_maldRun`.
- **Concrete MaLD witness evaluations (`fiveVertexInstance`, `triangleInstance`)**:
  - `Papers.arxiv_2607_22542.fiveVertexReorderingWitness`,
    `Papers.arxiv_2607_22542.maldRun_fiveVertexInstance`,
    `Papers.arxiv_2607_22542.maldRun_triangleInstance`.

## Source correspondence

Anchored to `main.tex`, Section 3 (`main.tex:262-546`):
- Section 3.2 (Algorithm 1, `main.tex:282-303`): `maldOuterStep`, `maldRun`,
  `maldRun_perm_edges`, `maldRun_cost_le_gch`, `tourOptVal_le_dpCost_maldRun`.
- Section 3.3 (Algorithm 2, `main.tex:305-390`): `extractByIndices`,
  `generalShiftCand`, `generalShiftStep`, `generalShiftSearch`, `dpCost_generalShiftSearch_le`.
- Section 3.4 (Algorithm 3, Figure 2, `main.tex:392-495`):
  `reorderingSingleMove`, `reorderingProcedure`, `reorderingSingleMove_none_iff`,
  `fiveVertexReorderingWitness`.
- Section 3.5 (Eqs. (17)–(19), `main.tex:497-546`):
  `reducedMilpCandidateSeq`, `maldIntensificationLoop`, `maldIntensificationLoop_early_break`.

## Formalization Notes

- `generalShiftCand` models the unguarded inner general shift move of Algorithm 2 (`main.tex`,
  lines 324–330), whereas `generalShiftStep` guards updates with strict improvement
  `dpCost I D cand < dpCost I D L` (not written explicitly in Algorithm 2's pseudocode) so that
  `generalShiftSearch` and `maldRun` remain cost-monotone even when `θ ≥ 2`.
- Because Lean 4 definitions are pure, `maldRun` and `maldOuterStep` accept the precomputed
  deadheading edges, local-search removal schedules, and reduced-MILP candidate sequences as
  explicit parameters (bridged from `IsReducedMilpFeasible` via `reducedMilpCandidateSeq`).
See `README.md#formalization-notes` for full details across Sections 2–4.
-/

public section

namespace Papers.arxiv_2607_22542

section GeneralShiftLocalSearch

/-- Shift `0`-based indices down by one step, dropping `0`. -/
def shiftIndicesDown (idxs : List ℕ) : List ℕ :=
  idxs.filterMap fun k ↦ match k with
    | 0 => none
    | n + 1 => some n

/-- Partition `L` into `(removed, remaining)` according to the index set `idxs` (`0`-indexed). -/
@[expose]
def extractByIndices {α : Type*} : List α → List ℕ → List α × List α
  | [], _ => ([], [])
  | x :: xs, idxs =>
    let sub := extractByIndices xs (shiftIndicesDown idxs)
    if 0 ∈ idxs then (x :: sub.1, sub.2) else (sub.1, x :: sub.2)

lemma extractByIndices_nil {α : Type*} (idxs : List ℕ) :
    extractByIndices ([] : List α) idxs = ([], []) := rfl

lemma extractByIndices_cons {α : Type*} (x : α) (xs : List α) (idxs : List ℕ) :
    extractByIndices (x :: xs) idxs =
      let sub := extractByIndices xs (shiftIndicesDown idxs)
      if 0 ∈ idxs then (x :: sub.1, sub.2) else (sub.1, x :: sub.2) := rfl

/-- Concatenating the removed and remaining sublists from `extractByIndices L idxs` is always a
permutation of `L`. -/
theorem extractByIndices_perm {α : Type*} :
    ∀ (L : List α) (idxs : List ℕ),
      ((extractByIndices L idxs).1 ++ (extractByIndices L idxs).2).Perm L
  | [], _ => List.Perm.refl []
  | x :: xs, idxs => by
    rw [extractByIndices_cons]
    dsimp only
    split_ifs with h0
    · exact (extractByIndices_perm xs (shiftIndicesDown idxs)).cons x
    · exact List.perm_middle.trans ((extractByIndices_perm xs (shiftIndicesDown idxs)).cons x)

variable {V : Type*} {G : SimpleGraph V}

private lemma foldl_bestInsertion_perm_gen (I : CppLcInstance G) (D : V → V → ℝ) :
    ∀ (ds acc : List G.Dart), (ds.foldl (fun a d ↦ bestInsertion I D d a) acc).Perm (acc ++ ds)
  | [], acc => by simp
  | d :: ds, acc => by
    simp only [List.foldl_cons]
    exact (foldl_bestInsertion_perm_gen I D ds _).trans
      (((bestInsertion_perm I D d acc).append_right ds).trans List.perm_middle.symm)

/-- Candidate sequence produced by one general shift move (`Algorithm 2`, lines 324–330):
remove the darts at indices `idxs` from `L` and reinsert each removed dart sequentially at its
minimum-DP-cost position via `bestInsertion`. -/
@[expose]
noncomputable def generalShiftCand (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (idxs : List ℕ) : List G.Dart :=
  let sub := extractByIndices L idxs
  sub.1.foldl (fun acc d ↦ bestInsertion I D d acc) sub.2

lemma generalShiftCand_def (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (idxs : List ℕ) :
    generalShiftCand I D L idxs =
      let sub := extractByIndices L idxs
      sub.1.foldl (fun acc d ↦ bestInsertion I D d acc) sub.2 := rfl

/-- Every general shift candidate sequence is a permutation of `L`. -/
theorem generalShiftCand_perm (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (idxs : List ℕ) :
    (generalShiftCand I D L idxs).Perm L := by
  rw [generalShiftCand_def]
  exact (foldl_bestInsertion_perm_gen I D _ _).trans
    (List.perm_append_comm.trans (extractByIndices_perm L idxs))

/-- One general shift step accepting `generalShiftCand I D L idxs` iff it strictly reduces
`dpCost I D`. -/
@[expose]
noncomputable def generalShiftStep (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (idxs : List ℕ) : List G.Dart := by
  classical
  exact let cand := generalShiftCand I D L idxs
    if dpCost I D cand < dpCost I D L then cand else L

lemma generalShiftStep_def (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (idxs : List ℕ) :
    generalShiftStep I D L idxs =
      (by classical
        exact let cand := generalShiftCand I D L idxs
          if dpCost I D cand < dpCost I D L then cand else L) := rfl

/-- `generalShiftStep` preserves `List.Perm`. -/
theorem generalShiftStep_perm (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (idxs : List ℕ) :
    (generalShiftStep I D L idxs).Perm L := by
  classical
  rw [generalShiftStep_def]; dsimp only
  split_ifs
  · exact generalShiftCand_perm I D L idxs
  · exact List.Perm.refl L

/-- `generalShiftStep` never increases `dpCost I D`. -/
theorem dpCost_generalShiftStep_le (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (idxs : List ℕ) :
    dpCost I D (generalShiftStep I D L idxs) ≤ dpCost I D L := by
  classical
  rw [generalShiftStep_def I]; dsimp only
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- Iterated general shift local search (`Algorithm 2`, lines 322–331): applies `k_max^3` general
shift attempts from `schedule` in sequence. -/
@[expose]
noncomputable def generalShiftSearch (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (schedule : List (List ℕ)) : List G.Dart :=
  schedule.foldl (generalShiftStep I D) L

lemma generalShiftSearch_def (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (schedule : List (List ℕ)) :
    generalShiftSearch I D L schedule = schedule.foldl (generalShiftStep I D) L := rfl

/-- `generalShiftSearch` preserves `List.Perm` across any schedule of removal sets. -/
theorem generalShiftSearch_perm (I : CppLcInstance G) (D : V → V → ℝ) :
    ∀ (schedule : List (List ℕ)) (L : List G.Dart),
      (generalShiftSearch I D L schedule).Perm L := by
  intro schedule
  induction schedule with
  | nil =>
    intro L
    rw [generalShiftSearch_def I]
    exact List.Perm.refl L
  | cons idxs rest ih =>
    intro L
    rw [generalShiftSearch_def I, List.foldl_cons]
    exact (ih (generalShiftStep I D L idxs)).trans (generalShiftStep_perm I D L idxs)

/-- `generalShiftSearch` monotonically improves or maintains `dpCost I D`. -/
theorem dpCost_generalShiftSearch_le (I : CppLcInstance G) (D : V → V → ℝ) :
    ∀ (schedule : List (List ℕ)) (L : List G.Dart),
      dpCost I D (generalShiftSearch I D L schedule) ≤ dpCost I D L := by
  intro schedule
  induction schedule with
  | nil =>
    intro L
    rw [generalShiftSearch_def I]
    exact le_rfl
  | cons idxs rest ih =>
    intro L
    rw [generalShiftSearch_def I, List.foldl_cons]
    exact (ih (generalShiftStep I D L idxs)).trans (dpCost_generalShiftStep_le I D L idxs)

end GeneralShiftLocalSearch

section ReorderingProcedure

variable {V : Type*} {G : SimpleGraph V}

/-- Find the earliest pair `(i, pos)` with `i + 1 < pos < L.length` such that `L[pos].edge`
appears in `deadheadEdges L[i] L[i + 1]`, and relocate `L[pos]` to position `i + 1`
(`Algorithm 3`, lines 481–494). Returns `none` when every deadheaded edge in each inter-segment
gap `i` is already serviced at or before segment `i + 1`. -/
def reorderingSingleMove [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) (L : List G.Dart) : Option (List G.Dart) :=
  ((List.range L.length).findSome? fun i ↦
    if hi : i + 1 < L.length then
      let dh := deadheadEdges L[i] L[i + 1]
      ((List.range L.length).findSome? fun pos ↦
        if hpos : i + 1 < pos ∧ pos < L.length then
          if L[pos].edge ∈ dh then some (oneOptMove pos (i + 1) L) else none
        else none)
    else none)

/-- Any sequence produced by `reorderingSingleMove` is a permutation of `L`. -/
theorem reorderingSingleMove_perm [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    {L L' : List G.Dart} (h : reorderingSingleMove deadheadEdges L = some L') :
    L'.Perm L := by
  unfold reorderingSingleMove at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨_, i, _, _, hinner, _⟩ := h
  split_ifs at hinner with hi
  rw [List.findSome?_eq_some_iff] at hinner
  obtain ⟨_, pos, _, _, hcell, _⟩ := hinner
  split_ifs at hcell with hpos hedge
  cases hcell
  exact oneOptMove_perm pos (i + 1) L

/-- `reorderingSingleMove deadheadEdges L = none` holds if and only if no edge deadheaded between
consecutive darts `L[i]` and `L[i + 1]` is scheduled at a strictly later position `pos > i + 1`
(the MILP Constraint Eq. (10) prefix-deadheading property). -/
theorem reorderingSingleMove_none_iff [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) (L : List G.Dart) :
    reorderingSingleMove deadheadEdges L = none ↔
      ∀ (i pos : ℕ) (hi : i + 1 < L.length) (hpos : pos < L.length),
        L[pos].edge ∈ deadheadEdges L[i] L[i + 1] → pos ≤ i + 1 := by
  unfold reorderingSingleMove
  rw [List.findSome?_eq_none_iff]
  refine ⟨fun h i pos hi hpos hmem ↦ ?_, fun h i _ ↦ ?_⟩
  · by_contra hgt
    have h1 := h i (List.mem_range.mpr (by omega))
    simp only [hi, ↓reduceDIte, List.findSome?_eq_none_iff] at h1
    have h2 := h1 pos (List.mem_range.mpr hpos)
    have hcond : i + 1 < pos ∧ pos < L.length := ⟨by omega, hpos⟩
    simp [hcond, hmem] at h2
  · split_ifs with hi
    · rw [List.findSome?_eq_none_iff]
      intro pos _
      split_ifs with hcond hmem
      · have hle := h i pos hi hcond.2 hmem
        omega
      · rfl
      · rfl
    · rfl

/-- Fuel-bounded fixed-point iteration of `reorderingSingleMove`. -/
@[expose]
def reorderingLoop [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) : ℕ → List G.Dart → List G.Dart
  | 0, L => L
  | fuel + 1, L =>
    match reorderingSingleMove deadheadEdges L with
    | none => L
    | some L' => reorderingLoop deadheadEdges fuel L'

lemma reorderingLoop_zero [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) (L : List G.Dart) :
    reorderingLoop deadheadEdges 0 L = L := rfl

lemma reorderingLoop_succ [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) (fuel : ℕ) (L : List G.Dart) :
    reorderingLoop deadheadEdges (fuel + 1) L =
      match reorderingSingleMove deadheadEdges L with
      | none => L
      | some L' => reorderingLoop deadheadEdges fuel L' := rfl

/-- Deadhead-prefix edge reordering procedure (`Algorithm 3`, lines 477–495), running up to
`L.length ^ 2` relocation steps. -/
@[expose]
def reorderingProcedure [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) (L : List G.Dart) : List G.Dart :=
  reorderingLoop deadheadEdges (L.length * L.length) L

lemma reorderingProcedure_def [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) (L : List G.Dart) :
    reorderingProcedure deadheadEdges L =
      reorderingLoop deadheadEdges (L.length * L.length) L := rfl

private lemma reorderingLoop_perm [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) :
    ∀ (fuel : ℕ) (L : List G.Dart), (reorderingLoop deadheadEdges fuel L).Perm L
  | 0, L => List.Perm.refl L
  | fuel + 1, L => by
    rw [reorderingLoop_succ]
    cases h : reorderingSingleMove deadheadEdges L with
    | none => exact List.Perm.refl L
    | some L' =>
      exact (reorderingLoop_perm deadheadEdges fuel L').trans
        (reorderingSingleMove_perm deadheadEdges h)

/-- `reorderingProcedure` always returns a permutation of the input sequence `L`. -/
theorem reorderingProcedure_perm [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) (L : List G.Dart) :
    (reorderingProcedure deadheadEdges L).Perm L :=
  reorderingLoop_perm deadheadEdges (L.length * L.length) L

/-- Whenever `reorderingProcedure` reaches a fixed point (`reorderingSingleMove = none`), every
edge deadheaded between consecutive service darts `L'[i]` and `L'[i + 1]` is serviced at or before
index `i + 1`. -/
theorem reorderingProcedure_fixed_point_precedence [DecidableEq V]
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) (L : List G.Dart)
    (hfp : reorderingSingleMove deadheadEdges (reorderingProcedure deadheadEdges L) = none) :
    ∀ (i pos : ℕ) (hi : i + 1 < (reorderingProcedure deadheadEdges L).length)
      (hpos : pos < (reorderingProcedure deadheadEdges L).length),
      (reorderingProcedure deadheadEdges L)[pos].edge ∈
        deadheadEdges (reorderingProcedure deadheadEdges L)[i]
          (reorderingProcedure deadheadEdges L)[i + 1] →
      pos ≤ i + 1 :=
  (reorderingSingleMove_none_iff deadheadEdges (reorderingProcedure deadheadEdges L)).mp hfp

end ReorderingProcedure

section ReducedMilpIntensificationAndMaLD

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- Extract the reconstructed covering dart sequence
`(exists_segmentedTour_of_milpVars ...).choose.dartList` from any reduced-window MILP solution `M`
(`IsReducedMilpFeasible I hm S.toMilpVars windowStart windowLen M`). -/
noncomputable def reducedMilpCandidateSeq [Fintype V] [DecidableRel G.Adj]
    {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    {S : SegmentedTour I hm} {windowStart windowLen : ℕ}
    {M : MilpVars G G.edgeFinset.card}
    (hM : IsReducedMilpFeasible I hm S.toMilpVars windowStart windowLen M) : List G.Dart :=
  (exists_segmentedTour_of_milpVars hm hM.toIsMilpFeasible).choose.dartList

/-- Every candidate sequence reconstructed from a reduced-window MILP solution covers all edges of
`G` up to permutation. -/
theorem reducedMilpCandidateSeq_perm_edges [Fintype V] [DecidableRel G.Adj]
    {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    {S : SegmentedTour I hm} {windowStart windowLen : ℕ}
    {M : MilpVars G G.edgeFinset.card}
    (hM : IsReducedMilpFeasible I hm S.toMilpVars windowStart windowLen M) :
    ((reducedMilpCandidateSeq hM).map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList :=
  (exists_segmentedTour_of_milpVars hm hM.toIsMilpFeasible).choose.dartList_map_edge_perm

/-- The DP cost of `reducedMilpCandidateSeq hM` under `I.shortestDist` is bounded above by the
reduced-window MILP objective `milpObjective I M`. -/
theorem dpCost_reducedMilpCandidateSeq_le [Fintype V] [DecidableRel G.Adj]
    {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    {S : SegmentedTour I hm} {windowStart windowLen : ℕ}
    {M : MilpVars G G.edgeFinset.card}
    (hM : IsReducedMilpFeasible I hm S.toMilpVars windowStart windowLen M) :
    dpCost I I.shortestDist (reducedMilpCandidateSeq hM) ≤ milpObjective I M :=
  (dpCost_le_segmentedTourCost _).trans
    (exists_segmentedTour_of_milpVars hm hM.toIsMilpFeasible).choose_spec

/-- Sandwich bound for the reduced-window MILP optimum (`Section 3.5`, `Eqs. (17)–(19)`) around
any `SegmentedTour S` with simple deadheading walks:
`I.tourOptVal ≤ reducedMilpOptVal I hm S.toMilpVars windowStart windowLen ≤ S.segmentedTourCost`. -/
theorem tourOptVal_le_reducedMilpOptVal_of_segmentedTour [Fintype V] [DecidableRel G.Adj]
    {I : CppLcInstance G} {hm : 0 < G.edgeFinset.card}
    (S : SegmentedTour I hm) (hpath : ∀ k : Fin G.edgeFinset.card, (S.deadheadWalk k).IsPath)
    (windowStart windowLen : ℕ) :
    I.tourOptVal ≤ reducedMilpOptVal I hm S.toMilpVars windowStart windowLen ∧
      reducedMilpOptVal I hm S.toMilpVars windowStart windowLen ≤ S.segmentedTourCost := by
  have hM₀ := isMilpFeasible_toMilpVars S hpath
  refine ⟨tourOptVal_le_reducedMilpOptVal hM₀ windowStart windowLen, ?_⟩
  exact (reducedMilpOptVal_le_self hM₀ windowStart windowLen).trans
    (milpObjective_toMilpVars_eq S hpath).le

/-- Intensification inner loop (`Algorithm 1`, lines 295–301): tests up to `k_max^2`
reduced-window candidate sequences in order and breaks immediately upon finding the first valid
permutation with strictly lower `dpCost I D`. -/
@[expose]
noncomputable def maldIntensificationLoop (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) : List (List G.Dart) → List G.Dart
  | [] => L
  | cand :: rest => by
    classical
    exact if (cand.map SimpleGraph.Dart.edge).Perm (L.map SimpleGraph.Dart.edge) ∧
        dpCost I D cand < dpCost I D L then
      cand
    else
      maldIntensificationLoop I D L rest

lemma maldIntensificationLoop_nil (I : CppLcInstance G) (D : V → V → ℝ) (L : List G.Dart) :
    maldIntensificationLoop I D L [] = L := rfl

private lemma maldIntensificationLoop_cons (I : CppLcInstance G) (D : V → V → ℝ)
    (L cand : List G.Dart) (rest : List (List G.Dart)) :
    maldIntensificationLoop I D L (cand :: rest) =
      (by classical
        exact if (cand.map SimpleGraph.Dart.edge).Perm (L.map SimpleGraph.Dart.edge) ∧
            dpCost I D cand < dpCost I D L then
          cand
        else
          maldIntensificationLoop I D L rest) := rfl

/-- Early-break property (`Algorithm 1`, lines 297–300): as soon as the first candidate `cand`
preserves the edge multiset and strictly improves `dpCost I D L`, `maldIntensificationLoop` accepts
`cand` immediately without examining `rest`. -/
theorem maldIntensificationLoop_early_break (I : CppLcInstance G) (D : V → V → ℝ)
    (L cand : List G.Dart) (rest : List (List G.Dart))
    (hperm : (cand.map SimpleGraph.Dart.edge).Perm (L.map SimpleGraph.Dart.edge))
    (hlt : dpCost I D cand < dpCost I D L) :
    maldIntensificationLoop I D L (cand :: rest) = cand := by
  classical
  rw [maldIntensificationLoop_cons I]
  simp [hperm, hlt]

/-- `maldIntensificationLoop` always preserves the edge multiset up to permutation. -/
theorem maldIntensificationLoop_perm_edges (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) :
    ∀ cands : List (List G.Dart),
      ((maldIntensificationLoop I D L cands).map SimpleGraph.Dart.edge).Perm
        (L.map SimpleGraph.Dart.edge) := by
  intro cands
  induction cands with
  | nil => rw [maldIntensificationLoop_nil I]
  | cons cand rest ih =>
    classical
    rw [maldIntensificationLoop_cons I]
    split_ifs with h
    · exact h.1
    · exact ih

/-- `maldIntensificationLoop` never increases `dpCost I D`. -/
theorem dpCost_maldIntensificationLoop_le (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) :
    ∀ cands : List (List G.Dart),
      dpCost I D (maldIntensificationLoop I D L cands) ≤ dpCost I D L := by
  intro cands
  induction cands with
  | nil => rw [maldIntensificationLoop_nil I]
  | cons cand rest ih =>
    classical
    rw [maldIntensificationLoop_cons I]
    split_ifs with h
    · exact h.2.le
    · exact ih

/-- One outer iteration of the MaLD scheme (`Algorithm 1`, lines 291–302):
1. Apply general shift local search (`generalShiftSearch`, `Algorithm 2`),
2. Apply deadhead-prefix edge reordering (`reorderingProcedure`, `Algorithm 3`),
3. Apply reduced-window MILP intensification with early break (`maldIntensificationLoop`). -/
@[expose]
noncomputable def maldOuterStep (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (L : List G.Dart) (roundData : List (List ℕ) × List (List G.Dart)) : List G.Dart :=
  let L₁ := generalShiftSearch I D L roundData.1
  let L₂ := reorderingProcedure deadheadEdges L₁
  maldIntensificationLoop I D L₂ roundData.2

lemma maldOuterStep_def (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (L : List G.Dart) (roundData : List (List ℕ) × List (List G.Dart)) :
    maldOuterStep I D deadheadEdges L roundData =
      maldIntensificationLoop I D
        (reorderingProcedure deadheadEdges (generalShiftSearch I D L roundData.1))
        roundData.2 := rfl

/-- `maldOuterStep` preserves the edge multiset up to permutation. -/
theorem maldOuterStep_perm_edges (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (L : List G.Dart) (roundData : List (List ℕ) × List (List G.Dart)) :
    ((maldOuterStep I D deadheadEdges L roundData).map SimpleGraph.Dart.edge).Perm
      (L.map SimpleGraph.Dart.edge) := by
  rw [maldOuterStep_def]
  exact (maldIntensificationLoop_perm_edges I D _ roundData.2).trans
    (((reorderingProcedure_perm deadheadEdges _).trans
      (generalShiftSearch_perm I D roundData.1 L)).map SimpleGraph.Dart.edge)

/-- `maldOuterStep` never increases `dpCost I D` relative to the post-reordering sequence. -/
theorem dpCost_maldOuterStep_le_reordered (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (L : List G.Dart) (roundData : List (List ℕ) × List (List G.Dart)) :
    dpCost I D (maldOuterStep I D deadheadEdges L roundData) ≤
      dpCost I D (reorderingProcedure deadheadEdges (generalShiftSearch I D L roundData.1)) :=
  dpCost_maldIntensificationLoop_le I D _ roundData.2

/-- Whenever the reordering step does not increase `dpCost I D` (as in Section 3.4, `Figure 2`),
the entire `maldOuterStep` monotonically improves or maintains `dpCost I D L`. -/
theorem dpCost_maldOuterStep_le_of_reordering_le (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (L : List G.Dart) (roundData : List (List ℕ) × List (List G.Dart))
    (hreord : dpCost I D
        (reorderingProcedure deadheadEdges (generalShiftSearch I D L roundData.1)) ≤
      dpCost I D (generalShiftSearch I D L roundData.1)) :
    dpCost I D (maldOuterStep I D deadheadEdges L roundData) ≤ dpCost I D L :=
  (dpCost_maldOuterStep_le_reordered I D deadheadEdges L roundData).trans
    (hreord.trans (dpCost_generalShiftSearch_le I D roundData.1 L))

/-- Complete MaLD matheuristic (`Algorithm 1`, lines 290–302): initializes `S` via the Greedy
Constructive Heuristic `gchSequence I D` and executes `k_max^1` outer iterations of
`maldOuterStep`. -/
@[expose]
noncomputable def maldRun [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (rounds : List (List (List ℕ) × List (List G.Dart))) : List G.Dart :=
  rounds.foldl (maldOuterStep I D deadheadEdges) (gchSequence I D)

lemma maldRun_def [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (rounds : List (List (List ℕ) × List (List G.Dart))) :
    maldRun I D deadheadEdges rounds =
      rounds.foldl (maldOuterStep I D deadheadEdges) (gchSequence I D) := rfl

private lemma foldl_maldOuterStep_perm_edges (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V)) :
    ∀ (rs : List (List (List ℕ) × List (List G.Dart))) (acc : List G.Dart),
      ((rs.foldl (maldOuterStep I D deadheadEdges) acc).map SimpleGraph.Dart.edge).Perm
        (acc.map SimpleGraph.Dart.edge)
  | [], _ => List.Perm.refl _
  | r :: rs, acc => by
    rw [List.foldl_cons]
    exact (foldl_maldOuterStep_perm_edges I D deadheadEdges rs _).trans
      (maldOuterStep_perm_edges I D deadheadEdges acc r)

/-- The sequence produced by `maldRun` visits every required edge of `G` once up to permutation. -/
theorem maldRun_perm_edges [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (rounds : List (List (List ℕ) × List (List G.Dart))) :
    ((maldRun I D deadheadEdges rounds).map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList := by
  rw [maldRun_def]
  exact (foldl_maldOuterStep_perm_edges I D deadheadEdges rounds (gchSequence I D)).trans
    (gchSequence_perm_edges I D)

private lemma foldl_maldOuterStep_cost_le (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (hreord : ∀ (r : List (List ℕ) × List (List G.Dart)) (L : List G.Dart),
      dpCost I D (reorderingProcedure deadheadEdges (generalShiftSearch I D L r.1)) ≤
        dpCost I D (generalShiftSearch I D L r.1)) :
    ∀ (rs : List (List (List ℕ) × List (List G.Dart))) (acc : List G.Dart),
      dpCost I D (rs.foldl (maldOuterStep I D deadheadEdges) acc) ≤ dpCost I D acc
  | [], _ => le_rfl
  | r :: rs, acc => by
    rw [List.foldl_cons]
    exact (foldl_maldOuterStep_cost_le I D deadheadEdges hreord rs _).trans
      (dpCost_maldOuterStep_le_of_reordering_le I D deadheadEdges acc r (hreord r acc))

/-- Whenever `reorderingProcedure` does not increase `dpCost I D` in each outer round, `maldRun`
produces a sequence at least as cheap as `gchSequence I D`. -/
theorem maldRun_cost_le_gch [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ)
    (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (rounds : List (List (List ℕ) × List (List G.Dart)))
    (hreord : ∀ (r : List (List ℕ) × List (List G.Dart)) (L : List G.Dart),
      dpCost I D (reorderingProcedure deadheadEdges (generalShiftSearch I D L r.1)) ≤
        dpCost I D (generalShiftSearch I D L r.1)) :
    dpCost I D (maldRun I D deadheadEdges rounds) ≤ dpCost I D (gchSequence I D) := by
  rw [maldRun_def]
  exact foldl_maldOuterStep_cost_le I D deadheadEdges hreord rounds (gchSequence I D)

/-- On any finite connected graph with at least one edge, the sequence returned by `maldRun` under
`I.shortestDist` has DP cost bounded below by `I.tourOptVal`. -/
theorem tourOptVal_le_dpCost_maldRun [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (hm : 0 < G.edgeFinset.card)
    (hG : G.Connected) (deadheadEdges : G.Dart → G.Dart → List (Sym2 V))
    (rounds : List (List (List ℕ) × List (List G.Dart))) :
    I.tourOptVal ≤ dpCost I I.shortestDist (maldRun I I.shortestDist deadheadEdges rounds) := by
  have hperm := maldRun_perm_edges I I.shortestDist deadheadEdges rounds
  cases hL : maldRun I I.shortestDist deadheadEdges rounds with
  | nil => have hlen := hperm.length_eq; rw [hL] at hlen; simp at hlen; omega
  | cons d L'' => exact tourOptVal_le_dpCost_of_perm_edges I hG (hL ▸ hperm)

end ReducedMilpIntensificationAndMaLD

section ConcreteMaLDWitnesses

/-- Dart `(0, 1)` in `fiveVertexGraph` (`{1, 2}` in 1-based numbering). -/
def fvD01 : fiveVertexGraph.Dart := ⟨(0, 1), by decide⟩
/-- Dart `(1, 3)` in `fiveVertexGraph` (`{2, 4}` in 1-based numbering). -/
def fvD13 : fiveVertexGraph.Dart := ⟨(1, 3), by decide⟩
/-- Dart `(2, 1)` in `fiveVertexGraph` (`{3, 2}` in 1-based numbering). -/
def fvD21 : fiveVertexGraph.Dart := ⟨(2, 1), by decide⟩
/-- Dart `(0, 4)` in `fiveVertexGraph` (`{1, 5}` in 1-based numbering). -/
def fvD04 : fiveVertexGraph.Dart := ⟨(0, 4), by decide⟩
/-- Dart `(4, 3)` in `fiveVertexGraph` (`{5, 4}` in 1-based numbering). -/
def fvD43 : fiveVertexGraph.Dart := ⟨(4, 3), by decide⟩
/-- Dart `(2, 3)` in `fiveVertexGraph` (`{3, 4}` in 1-based numbering). -/
def fvD23 : fiveVertexGraph.Dart := ⟨(2, 3), by decide⟩

/-- Concrete Section 3.4 reordering witness (`Figure 2`, lines 408–438): on `fiveVertexGraph`,
given sequence `({1,2}, {2,4}, {3,2}, {1,5}, {5,4}, {3,4})` (`0`-indexed
`[fvD01, fvD13, fvD21, fvD04, fvD43, fvD23]`) where `s(2, 3)` (`{3, 4}`) is deadheaded between
`{2, 4}` and `{3, 2}` while scheduled at position `5`, `reorderingProcedure` relocates `fvD23` to
position `2`, yielding `({1,2}, {2,4}, {3,4}, {3,2}, {1,5}, {5,4})` with zero remaining premature
deadheads. -/
theorem fiveVertexReorderingWitness :
    let L₀ : List fiveVertexGraph.Dart := [fvD01, fvD13, fvD21, fvD04, fvD43, fvD23]
    let dh : fiveVertexGraph.Dart → fiveVertexGraph.Dart → List (Sym2 (Fin 5)) :=
      fun d₁ d₂ ↦ if d₁ = fvD13 ∧ d₂ = fvD21 then [s(2, 3)] else []
    let L₁ := reorderingProcedure dh L₀
    L₁ = [fvD01, fvD13, fvD23, fvD21, fvD04, fvD43] ∧
      reorderingSingleMove dh L₁ = none ∧
      (L₁.map SimpleGraph.Dart.edge).Perm fiveVertexGraph.edgeFinset.toList := by
  intro L₀ dh L₁
  have hstep : reorderingSingleMove dh L₀ =
      some [fvD01, fvD13, fvD23, fvD21, fvD04, fvD43] := by
    decide
  have hdone : reorderingSingleMove dh [fvD01, fvD13, fvD23, fvD21, fvD04, fvD43] = none := by
    decide
  have hL₁ : L₁ = [fvD01, fvD13, fvD23, fvD21, fvD04, fvD43] := by
    change reorderingLoop dh (L₀.length * L₀.length) L₀ = _
    have hlen : L₀.length * L₀.length = 36 := rfl
    rw [hlen, reorderingLoop_succ, hstep]
    dsimp only
    rw [reorderingLoop_succ, hdone]
  have hperm : ([fvD01, fvD13, fvD23, fvD21, fvD04, fvD43].map SimpleGraph.Dart.edge).Perm
      fiveVertexGraph.edgeFinset.toList := by
    rw [List.perm_ext_iff_of_nodup (by decide) (Finset.nodup_toList _)]
    intro e; rw [Finset.mem_toList]; decide +revert
  exact ⟨hL₁, hL₁ ▸ hdone, hL₁ ▸ hperm⟩

/-- End-to-end execution of `maldRun` on `triangleInstance`: one outer MaLD round with general shift
schedule `[[0, 2]]` and reduced-MILP intensification candidate `triangleCounterSeq` produces a valid
covering permutation of `triangleGraph.edgeFinset.toList` with DP cost at most `111 / 2` and at
least `triangleInstance.tourOptVal`. -/
theorem maldRun_triangleInstance :
    let out := maldRun triangleInstance triangleInstance.shortestDist (fun _ _ ↦ [])
      [([[0, 2]], [triangleCounterSeq])]
    (out.map SimpleGraph.Dart.edge).Perm triangleGraph.edgeFinset.toList ∧
      triangleInstance.tourOptVal ≤ dpCost triangleInstance triangleInstance.shortestDist out ∧
      dpCost triangleInstance triangleInstance.shortestDist out ≤ 111 / 2 := by
  intro out
  have hm : 0 < triangleGraph.edgeFinset.card := by decide
  refine ⟨maldRun_perm_edges _ _ _ _,
    tourOptVal_le_dpCost_maldRun triangleInstance hm triangleGraph_connected _ _, ?_⟩
  have htri_perm :
      (triangleCounterSeq.map SimpleGraph.Dart.edge).Perm triangleGraph.edgeFinset.toList := by
    rw [List.perm_ext_iff_of_nodup (by decide) (Finset.nodup_toList _)]
    intro e; rw [Finset.mem_toList]; decide +revert
  have hperm_tri :
      (triangleCounterSeq.map SimpleGraph.Dart.edge).Perm
        ((reorderingProcedure (fun _ _ ↦ [])
          (generalShiftSearch triangleInstance triangleInstance.shortestDist
            (gchSequence triangleInstance triangleInstance.shortestDist) [[0, 2]])).map
          SimpleGraph.Dart.edge) :=
    htri_perm.trans ((((reorderingProcedure_perm _ _).trans
      (generalShiftSearch_perm _ _ _ _)).map SimpleGraph.Dart.edge).trans
      (gchSequence_perm_edges _ _)).symm
  have hle_loop :
      dpCost triangleInstance triangleInstance.shortestDist out ≤
        dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq := by
    change dpCost triangleInstance triangleInstance.shortestDist
      (maldIntensificationLoop triangleInstance triangleInstance.shortestDist _
        [triangleCounterSeq]) ≤ _
    rw [maldIntensificationLoop]
    split_ifs with h
    · exact le_rfl
    · have hnot : ¬ dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq <
          dpCost triangleInstance triangleInstance.shortestDist _ := fun hlt ↦ h ⟨hperm_tri, hlt⟩
      exact le_of_not_gt hnot
  exact hle_loop.trans dpCost_triangleCounterSeq.le

/-- End-to-end execution of `maldRun` on `fiveVertexInstance`: one outer MaLD round produces a
valid covering permutation of `fiveVertexGraph.edgeFinset.toList` whose DP cost is bounded below
by `fiveVertexInstance.tourOptVal`. -/
theorem maldRun_fiveVertexInstance :
    let out := maldRun fiveVertexInstance fiveVertexInstance.shortestDist (fun _ _ ↦ [])
      [([[1, 3]], [])]
    (out.map SimpleGraph.Dart.edge).Perm fiveVertexGraph.edgeFinset.toList ∧
      fiveVertexInstance.tourOptVal ≤
        dpCost fiveVertexInstance fiveVertexInstance.shortestDist out := by
  intro out
  have hm : 0 < fiveVertexGraph.edgeFinset.card := by decide
  exact ⟨maldRun_perm_edges _ _ _ _,
    tourOptVal_le_dpCost_maldRun fiveVertexInstance hm fiveVertexGraph_connected _ _⟩

end ConcreteMaLDWitnesses

attribute [nolint defsWithUnderscore]
  shiftIndicesDown extractByIndices generalShiftCand generalShiftStep generalShiftSearch
  reorderingSingleMove reorderingLoop reorderingProcedure reducedMilpCandidateSeq
  maldIntensificationLoop maldOuterStep maldRun fvD01 fvD13 fvD21 fvD04 fvD43 fvD23

end Papers.arxiv_2607_22542
