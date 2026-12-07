module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Mullhaupt, "An A-B-C Coordinate
   Encoding for Exact Boundary-Cycle Extraction on Hexagonal Lattices", arXiv:2610.25451,
   https://arxiv.org/abs/2610.25451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25451.IndexedAlgebraic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indexed Boundary-Cycle Extraction Algorithm and Complexity

Formalization of the four-stage indexed boundary-cycle extraction algorithm and its exact
termination, ordered simple-cycle enumeration (up to cyclic rotation and reversal), and expected
linear time and worst-case linear space bounds $O(n + b) = O(n)$ for $n = |R|$ selected cells
and $b = |E_\partial(R)| \le 6n$ surviving boundary records.

## Main declarations

- `toggleRecord`, `toggleCellRecords`, `indexedDictionaryStage`, `indexedDictionaryWithTrace`,
  `indexedDictionaryStage_eq_boundaryRecords`, `card_indexedDictionaryStage_le`,
  `indexedDictionaryWithTrace_ops`, `indexedDictionaryWithTrace_peak`: algebraic Stages 1--2
  specification.
- `endpointIncidenceIndex`, `insertEdgeIncidence`, `buildEndpointIndex`,
  `endpointIndexEntries`, `otherIncidentEdge`, `otherIncidentEdgeFromTable`: algebraic Stage 3
  specification and unique continuation edge lookup (building on `activeEndpoints`,
  `otherEndpoint` from `HashExtraction`).
- `stepBoundaryEdgeFromTable`, `traceLoopWithTable`, `traceIndexedCycle`,
  `extractIndexedCycles`, `runIndexedExtraction`, `extractCyclesFromTable`: ordered Stage 4
  cycle traversal outputting each cycle as an ordered `List EdgeRecord` forming an `IsCycle` walk
  in `boundaryGraph R`, in exact bijection up to cyclic rotation and reversal (`CyclicRevEquiv`)
  with `boundaryCycleDecomposition R`.
- `runIndexedExtractionPipeline`, `indexedDictionaryOps`, `indexedIncidenceOps`,
  `indexedTraversalOps`, `indexedTotalOperations`, `indexedPeakSpace`: computable 4-stage
  hash-bucket pipeline tracking primitive operations and simultaneous live memory across all
  stages.
- `runIndexedExtractionPipeline_cycles_eq`, `indexedDictionaryOps_eq`, `indexedIncidenceOps_eq`,
  `indexedTraversalOps_eq`, `indexedTotalOperations_eq`, `indexedTotalOperations_le_linear`,
  `runIndexedExtractionPipeline_correct`, `indexedPeakSpace_le_linear`,
  `indexedTotalOperations_expected_le_linear`, `exists_universalHashFamilies`,
  `extractIndexedCycles_terminates_and_exact`: Theorem 8.1 establishing termination, ordered
  cycle bijection up to cyclic rotation and reversal, exact collision-free and deterministic $O(n)$
  space/operation bounds, and expected $O(n + b) = O(n)$ execution time under any universal hash
  family (with an explicit Carter--Wegman instantiation).

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Indexed extraction and complexity"
  (Theorem 8.1): all declarations above.
-/

public section

namespace Papers.arxiv_2610_25451

section DictionaryCancellationStage

/-- Stage 2 dictionary symmetric-difference update: insert an absent record or delete an existing
one. -/
def toggleRecord (S : Finset EdgeRecord) (e : EdgeRecord) : Finset EdgeRecord :=
  if e ∈ S then S.erase e else insert e S

theorem toggleRecord_def (S : Finset EdgeRecord) (e : EdgeRecord) :
    toggleRecord S e = if e ∈ S then S.erase e else insert e S := by rfl

@[simp] theorem mem_toggleRecord_iff (S : Finset EdgeRecord) (e x : EdgeRecord) :
    x ∈ toggleRecord S e ↔ (x ∈ S ↔ x ≠ e) := by
  rw [toggleRecord_def]
  split_ifs with he
  · rw [Finset.mem_erase, and_comm]
    refine ⟨fun ⟨hxS, hne⟩ ↦ ⟨fun _ ↦ hne, fun _ ↦ hxS⟩, fun h ↦ ?_⟩
    by_cases hxe : x = e
    · subst hxe; exact absurd rfl (h.1 he)
    · exact ⟨h.2 hxe, hxe⟩
  · rw [Finset.mem_insert]
    by_cases hxe : x = e
    · subst hxe; simp [he]
    · simp [hxe]

theorem card_toggleRecord_le (S : Finset EdgeRecord) (e : EdgeRecord) :
    (toggleRecord S e).card ≤ S.card + 1 := by
  rw [toggleRecord_def]
  split_ifs with he
  · exact (Finset.card_erase_le).trans (Nat.le_succ _)
  · exact (Finset.card_insert_le e S).trans (by omega)

/-- Stage 1--2 processing of a single cell $(x, y)$: generate its six ordered records and toggle
each in the symmetric-difference dictionary. -/
def toggleCellRecords (S : Finset EdgeRecord) (c : ℤ × ℤ) : Finset EdgeRecord :=
  (List.finRange 6).foldl (fun acc i ↦ toggleRecord acc (cellRecord c.1 c.2 i)) S

private lemma foldl_toggleRecord_of_nodup {L : List EdgeRecord} (hnd : L.Nodup)
    (S : Finset EdgeRecord) (x : EdgeRecord) :
    x ∈ L.foldl toggleRecord S ↔ (x ∈ S ↔ x ∉ L) := by
  induction L generalizing S with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2, mem_toggleRecord_iff, List.mem_cons, not_or]
    by_cases hxa : x = a
    · subst hxa; simp [hnd.1]
    · simp [hxa]

/-- Toggling all six records of cell `c` flips membership for `cellRecordsFinset c.1 c.2`. -/
@[simp] theorem mem_toggleCellRecords_iff (S : Finset EdgeRecord) (c : ℤ × ℤ) (x : EdgeRecord) :
    x ∈ toggleCellRecords S c ↔ (x ∈ S ↔ x ∉ cellRecordsFinset c.1 c.2) := by
  rw [toggleCellRecords]
  have hmap : (List.finRange 6).foldl (fun acc i ↦ toggleRecord acc (cellRecord c.1 c.2 i)) S =
      ((List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleRecord S := by
    rw [List.foldl_map]
  have hnd : ((List.finRange 6).map (cellRecord c.1 c.2)).Nodup :=
    (List.nodup_finRange 6).map (cellRecord_injective_side c.1 c.2)
  rw [hmap, foldl_toggleRecord_of_nodup hnd]
  simp [mem_cellRecordsFinset_iff (e := x)]

theorem card_toggleCellRecords_le (S : Finset EdgeRecord) (c : ℤ × ℤ) :
    (toggleCellRecords S c).card ≤ S.card + 6 := by
  rw [toggleCellRecords]
  have hstep : ∀ (L : List (Fin 6)) (T : Finset EdgeRecord),
      (L.foldl (fun acc i ↦ toggleRecord acc (cellRecord c.1 c.2 i)) T).card ≤
        T.card + L.length := by
    intro L
    induction L with
    | nil => intro T; simp
    | cons i t ih =>
      intro T
      rw [List.foldl_cons, List.length_cons]
      have h1 := ih (toggleRecord T (cellRecord c.1 c.2 i))
      have h2 := card_toggleRecord_le T (cellRecord c.1 c.2 i)
      omega
  exact hstep (List.finRange 6) S

/-- Full Stages 1--2 dictionary fold over a list of selected cells. -/
def indexedDictionaryStage (cells : List (ℤ × ℤ)) : Finset EdgeRecord :=
  cells.foldl toggleCellRecords ∅

private lemma prop_toggle_true {A B P : Prop} (hP : P) :
    ((A ↔ ¬P) ↔ B) ↔ (A ↔ ¬B) := by tauto

private lemma prop_toggle_false {A B P : Prop} (hP : ¬P) :
    ((A ↔ ¬P) ↔ B) ↔ (A ↔ B) := by tauto

private lemma foldl_toggleCellRecords_of_nodup {L : List (ℤ × ℤ)} (hnd : L.Nodup)
    (S : Finset EdgeRecord) (x : EdgeRecord) :
    x ∈ L.foldl toggleCellRecords S ↔
      (x ∈ S ↔ Even (L.countP fun c ↦ decide (x ∈ cellRecordsFinset c.1 c.2))) := by
  induction L generalizing S with
  | nil => simp
  | cons c t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2, mem_toggleCellRecords_iff, List.countP_cons]
    split_ifs with hp
    · rw [Nat.even_add_one]
      exact prop_toggle_true (of_decide_eq_true hp)
    · rw [Nat.add_zero]
      exact prop_toggle_false fun hm ↦ hp (decide_eq_true hm)

/-- On any duplicate-free list of selected cells, `indexedDictionaryStage` computes the exact
surviving boundary record set `boundaryRecords cells.toFinset`. -/
theorem indexedDictionaryStage_eq_boundaryRecords {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedDictionaryStage cells = boundaryRecords cells.toFinset := by
  ext x
  rw [indexedDictionaryStage, foldl_toggleCellRecords_of_nodup hnd,
    mem_boundaryRecords_iff_count_odd, count_cellRecordMultiset_eq_card]
  have hcount : (cells.filter fun c ↦ decide (x ∈ cellRecordsFinset c.1 c.2)).toFinset =
      cells.toFinset.filter fun c ↦ x ∈ cellRecordsFinset c.1 c.2 := by
    ext c; simp
  have hnodup_filt : (cells.filter fun c ↦ decide (x ∈ cellRecordsFinset c.1 c.2)).Nodup :=
    hnd.filter _
  rw [← hcount, List.toFinset_card_of_nodup hnodup_filt, List.countP_eq_length_filter]
  simp only [Finset.notMem_empty, false_iff, Nat.not_even_iff_odd, Nat.odd_iff]

theorem card_indexedDictionaryStage_le (cells : List (ℤ × ℤ)) :
    (indexedDictionaryStage cells).card ≤ 6 * cells.length := by
  rw [indexedDictionaryStage]
  have hstep : ∀ (L : List (ℤ × ℤ)) (T : Finset EdgeRecord),
      (L.foldl toggleCellRecords T).card ≤ T.card + 6 * L.length := by
    intro L
    induction L with
    | nil => intro T; simp
    | cons c t ih =>
      intro T
      rw [List.foldl_cons, List.length_cons]
      have h1 := ih (toggleCellRecords T c)
      have h2 := card_toggleCellRecords_le T c
      omega
  simpa using hstep cells ∅

/-- Instrumented Stage 2 toggle step recording `(dictionary, stepOps + 1, maxPeak)`. -/
def toggleRecordStep (st : Finset EdgeRecord × ℕ × ℕ) (e : EdgeRecord) :
    Finset EdgeRecord × ℕ × ℕ :=
  let S' := toggleRecord st.1 e
  (S', st.2.1 + 1, max st.2.2 S'.card)

/-- Instrumented Stage 1--2 cell processing recording executed toggle steps and peak dictionary
cardinality. -/
def toggleCellRecordsStep (st : Finset EdgeRecord × ℕ × ℕ) (c : ℤ × ℤ) :
    Finset EdgeRecord × ℕ × ℕ :=
  (List.finRange 6).foldl (fun acc i ↦ toggleRecordStep acc (cellRecord c.1 c.2 i)) st

/-- Instrumented Stages 1--2 fold returning `(dictionary, executedOps, peakLiveRecords)`. -/
def indexedDictionaryWithTrace (cells : List (ℤ × ℤ)) : Finset EdgeRecord × ℕ × ℕ :=
  cells.foldl toggleCellRecordsStep (∅, 0, 0)

private lemma foldl_toggleRecordStep_spec (L : List EdgeRecord)
    (S : Finset EdgeRecord) (k p : ℕ) :
    (L.foldl toggleRecordStep (S, k, p)).1 = L.foldl toggleRecord S ∧
    (L.foldl toggleRecordStep (S, k, p)).2.1 = k + L.length ∧
    (L.foldl toggleRecordStep (S, k, p)).2.2 ≤ max p (S.card + L.length) := by
  induction L generalizing S k p with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons, toggleRecordStep]
    obtain ⟨h1, h2, h3⟩ := ih (toggleRecord S a) (k + 1) (max p (toggleRecord S a).card)
    have hc := card_toggleRecord_le S a
    refine ⟨h1, by omega, h3.trans ?_⟩
    omega

private lemma foldl_toggleCellRecordsStep_spec (L : List (ℤ × ℤ))
    (S : Finset EdgeRecord) (k p : ℕ) :
    (L.foldl toggleCellRecordsStep (S, k, p)).1 = L.foldl toggleCellRecords S ∧
    (L.foldl toggleCellRecordsStep (S, k, p)).2.1 = k + 6 * L.length ∧
    (L.foldl toggleCellRecordsStep (S, k, p)).2.2 ≤ max p (S.card + 6 * L.length) := by
  induction L generalizing S k p with
  | nil => simp
  | cons c t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hcell : toggleCellRecordsStep (S, k, p) c =
        (((List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleRecordStep (S, k, p)) := by
      rw [toggleCellRecordsStep, List.foldl_map]
    have hcell1 : (toggleCellRecordsStep (S, k, p) c).1 = toggleCellRecords S c := by
      rw [hcell, (foldl_toggleRecordStep_spec _ S k p).1, toggleCellRecords, List.foldl_map]
    have hcell2 : (toggleCellRecordsStep (S, k, p) c).2.1 = k + 6 := by
      rw [hcell, (foldl_toggleRecordStep_spec _ S k p).2.1, List.length_map,
        List.length_finRange]
    have hcell3 : (toggleCellRecordsStep (S, k, p) c).2.2 ≤ max p (S.card + 6) := by
      have hlen : ((List.finRange 6).map (cellRecord c.1 c.2)).length = 6 := by simp
      rw [hcell]
      have h22 :=
        (foldl_toggleRecordStep_spec ((List.finRange 6).map (cellRecord c.1 c.2)) S k p).2.2
      rwa [hlen] at h22
    have hcard : (toggleCellRecords S c).card ≤ S.card + 6 := card_toggleCellRecords_le S c
    rcases heq : toggleCellRecordsStep (S, k, p) c with ⟨S', k', p'⟩
    rw [heq] at hcell1 hcell2 hcell3
    dsimp only at hcell1 hcell2 hcell3
    subst hcell1 hcell2
    obtain ⟨h1, h2, h3⟩ := ih (toggleCellRecords S c) (k + 6) p'
    refine ⟨h1, by omega, h3.trans ?_⟩
    omega

theorem indexedDictionaryWithTrace_fst (cells : List (ℤ × ℤ)) :
    (indexedDictionaryWithTrace cells).1 = indexedDictionaryStage cells := by
  simpa [indexedDictionaryWithTrace, indexedDictionaryStage] using
    (foldl_toggleCellRecordsStep_spec cells ∅ 0 0).1

theorem indexedDictionaryWithTrace_ops (cells : List (ℤ × ℤ)) :
    (indexedDictionaryWithTrace cells).2.1 = 6 * cells.length := by
  simpa [indexedDictionaryWithTrace] using
    (foldl_toggleCellRecordsStep_spec cells ∅ 0 0).2.1

theorem indexedDictionaryWithTrace_peak (cells : List (ℤ × ℤ)) :
    (indexedDictionaryWithTrace cells).2.2 ≤ 6 * cells.length := by
  simpa [indexedDictionaryWithTrace] using
    (foldl_toggleCellRecordsStep_spec cells ∅ 0 0).2.2

end DictionaryCancellationStage

section ExecutablePipelineAndTheorem81

/-- Unified end-to-end computable 4-stage indexed extraction pipeline using hash functions
`hEdge` and `hVtx`, returning `(cycles, dictionaryOps, incidenceOps, traversalOps, peakSpace)`
where `cycles : List (List EdgeRecord)` is the ordered list of traced cycles and `peakSpace`
bounds simultaneous live entries across all active data structures in every stage. -/
@[expose]
def runIndexedExtractionPipeline (cells : List (ℤ × ℤ))
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) :
    List (List EdgeRecord) × ℕ × ℕ × ℕ × ℕ :=
  if cells.isEmpty then ([], 0, 0, 0, 0)
  else
    let dictRes := dictStageHash hEdge cells
    let idxRes := buildEndpointIndexHash hVtx dictRes.1
    let cycRes := extractCyclesHash hEdge hVtx idxRes.1 dictRes.1
    let peakSpace := max dictRes.2.2 (max idxRes.2.2 cycRes.2.2)
    (cycRes.1, dictRes.2.1, idxRes.2.1, cycRes.2.1, peakSpace)

/-- Stage 1--2 executed dictionary operation count from `runIndexedExtractionPipeline`. -/
@[expose]
def indexedDictionaryOps (cells : List (ℤ × ℤ))
    (hEdge : EdgeRecord → Fin (hashBucketCount cells)) : ℕ :=
  if cells.isEmpty then 0 else (dictStageHash hEdge cells).2.1

/-- Stage 3 executed endpoint-incidence insertion count from `runIndexedExtractionPipeline`. -/
@[expose]
def indexedIncidenceOps (cells : List (ℤ × ℤ))
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) : ℕ :=
  if cells.isEmpty then 0 else (buildEndpointIndexHash hVtx (dictStageHash hEdge cells).1).2.1

/-- Stage 4 executed boundary-cycle traversal and edge-marking count from
`runIndexedExtractionPipeline`. -/
@[expose]
def indexedTraversalOps (cells : List (ℤ × ℤ))
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) : ℕ :=
  if cells.isEmpty then 0
  else
    let surviving := (dictStageHash hEdge cells).1
    let idxTbl := (buildEndpointIndexHash hVtx surviving).1
    (extractCyclesHash hEdge hVtx idxTbl surviving).2.1

/-- Total executed primitive operations across Stages 1--4 of `runIndexedExtractionPipeline`. -/
@[expose]
def indexedTotalOperations (cells : List (ℤ × ℤ))
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) : ℕ :=
  indexedDictionaryOps cells hEdge + indexedIncidenceOps cells hEdge hVtx +
    indexedTraversalOps cells hEdge hVtx

/-- Peak simultaneous live space across Stages 1--4 of `runIndexedExtractionPipeline`. -/
@[expose]
def indexedPeakSpace (cells : List (ℤ × ℤ))
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) : ℕ :=
  (runIndexedExtractionPipeline cells hEdge hVtx).2.2.2.2

private lemma stepBoundaryEdge_invariant {R : Finset (ℤ × ℤ)} {w : RoleVertex} {e : EdgeRecord}
    (he : e ∈ boundaryRecords R) (hw : w ∈ edgeRecordSym2 e) :
    (stepBoundaryEdge R w e).1 = otherEndpoint e w ∧
    (stepBoundaryEdge R w e).2 ∈ boundaryRecords R ∧
    otherEndpoint e w ∈ edgeRecordSym2 (stepBoundaryEdge R w e).2 ∧
    (stepBoundaryEdge R w e).2 ≠ e := by
  have hw' := (otherEndpoint_mem_edgeRecordSym2 hw).1
  obtain ⟨h1, h2, h3, _⟩ := otherIncidentEdge_spec he hw'
  rw [stepBoundaryEdge_fst, stepBoundaryEdge_snd]
  exact ⟨rfl, h1, h2, h3⟩

private lemma extractCyclesHash_correct_and_bounds {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    (hne : cells ≠ [])
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) :
    let R := cells.toFinset
    let B := boundaryRecords R
    let V₀ := activeEndpoints B
    let surviving := (dictStageHash hEdge cells).1
    let idxRes := buildEndpointIndexHash hVtx surviving
    let cycRes := extractCyclesHash hEdge hVtx idxRes.1 surviving
    (∀ C ∈ cycRes.1, ∃ e₀ ∈ B, C = traceIndexedCycle R e₀) ∧
    (cycRes.1.map List.toFinset).Pairwise Disjoint ∧
    (∀ x ∈ B, ∃! C ∈ cycRes.1, x ∈ C) ∧
    cycRes.2.1 ≤ ∑ e ∈ B,
      (2 * (B.filter fun e' ↦ hEdge e' = hEdge e).card +
       (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
       (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 9) ∧
    cycRes.2.2 ≤ 54 * cells.length := by
  classical
  let R := cells.toFinset
  let B := boundaryRecords R
  let V₀ := activeEndpoints B
  let surviving := (dictStageHash hEdge cells).1
  let idxRes := buildEndpointIndexHash hVtx surviving
  have hsurv_nd : surviving.Nodup := dictStageHash_surviving_nodup hEdge cells
  have hsurv_fin : surviving.toFinset = B := dictStageHash_surviving_toFinset hEdge hnd
  have hsurv_len : surviving.length = B.card := dictStageHash_surviving_length hEdge hnd
  have hidx_wf : idxRes.1.WellFormed hVtx := buildEndpointIndexHash_wellFormed hVtx hsurv_nd
  have hidx_sub : idxRes.1.keyFinset ⊆ V₀ := by
    rw [buildEndpointIndexHash_keyFinset hVtx hsurv_nd hsurv_fin]
    exact Finset.Subset.rfl
  have hidx_look : ∀ w, ((idxRes.1.lookupCost hVtx w).1.getD []).Nodup ∧
      ((idxRes.1.lookupCost hVtx w).1.getD []).toFinset = B.filter fun e ↦ w ∈ edgeRecordSym2 e :=
    buildEndpointIndexHash_lookup hVtx hsurv_nd hsurv_fin
  have hloop_fn : ∀ e₀ ∈ B,
      (traceLoopHash hVtx idxRes.1 (pointVertex e₀.point) surviving.length
          (pointVertex e₀.point, e₀)).1 = traceIndexedCycle R e₀ ∧
      (traceLoopHash hVtx idxRes.1 (pointVertex e₀.point) surviving.length
          (pointVertex e₀.point, e₀)).2 ≤
        ((traceIndexedCycle R e₀).map fun x ↦
          (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex x.point)).card +
          (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex x.tail)).card + 5).sum := by
    intro e₀ he₀
    have hspec := traceLoopHash_eq_and_cost_le hVtx R V₀ idxRes.1 hidx_wf hidx_sub hidx_look
      (stepBoundaryEdge R) stepBoundaryEdge_invariant
      (traceLoopAux R) (traceLoopAux_zero R) (traceLoopAux_succ R)
      (pointVertex e₀.point) surviving.length (pointVertex e₀.point) e₀ he₀ (by simp)
    have hcyc_eq : traceLoopAux R (pointVertex e₀.point) surviving.length
        (pointVertex e₀.point, e₀) = traceIndexedCycle R e₀ := by
      rw [traceIndexedCycle_eq_traceLoopAux he₀, hsurv_len]
    simpa [hcyc_eq] using hspec
  have hspec := extractCyclesHashAux_spec hEdge hVtx R V₀ idxRes.1
    surviving.length (hashBucketCount cells + idxRes.1.entryCount + idxRes.1.totalListSize)
    surviving.length (traceIndexedCycle R)
    (fun e₀ he₀ ↦ (hloop_fn e₀ he₀).1) (fun e₀ he₀ ↦ (hloop_fn e₀ he₀).2)
    (fun e₀ _ ↦ traceIndexedCycle_nodup R e₀)
    (fun e₀ he₀ ↦ mem_traceIndexedCycle_self he₀)
    (fun e₀ he₀ ↦ traceIndexedCycleEdges_def R e₀ ▸ traceIndexedCycleEdges_subset he₀)
    (fun e₀ he₀ e₁ he₁ ↦ by
      rw [← traceIndexedCycleEdges_def R e₁, ← traceIndexedCycleEdges_def R e₀]
      exact traceIndexedCycleEdges_eq_of_mem he₀
        (traceIndexedCycleEdges_def R e₀ ▸ List.mem_toFinset.mpr he₁))
    surviving (BucketMap.empty (hashBucketCount cells)) 0 hsurv_nd
    (fun x hx ↦ by
      have hxb : x ∈ B := by rw [← hsurv_fin, List.mem_toFinset]; exact hx
      exact hxb)
    (BucketMap.wellFormed_empty hEdge) (by simp [BucketMap.keyFinset_empty])
    (by simp [BucketMap.keyFinset_empty]) (by simp [BucketMap.keyFinset_empty])
    (fun x hx ↦ Or.inr ⟨x, List.mem_toFinset.mp (hsurv_fin ▸ hx),
      List.mem_toFinset.mpr (mem_traceIndexedCycle_self hx)⟩)
  have hm_eq : hashBucketCount cells = 6 * cells.length := hashBucketCount_eq_of_ne_nil hne
  have hB_card : B.card ≤ 6 * cells.length :=
    (card_boundaryRecords_le R).trans (Nat.mul_le_mul_left 6 (List.toFinset_card_le cells))
  have hidx_pk : surviving.length +
      (hashBucketCount cells + idxRes.1.entryCount + idxRes.1.totalListSize) ≤
      hashBucketCount cells + 5 * surviving.length :=
    buildEndpointIndexHash_peak_le hVtx hsurv_nd
  refine ⟨?_, hspec.2.2.1, ?_, ?_, ?_⟩
  · intro C hC; obtain ⟨e₀, he₀, rfl⟩ := hspec.1 C hC; exact ⟨e₀, (Finset.mem_sdiff.mp he₀).1, rfl⟩
  · intro x hx
    exact hspec.2.2.2.1 x (by rw [BucketMap.keyFinset_empty, Finset.sdiff_empty]; exact hx)
  · refine hspec.2.2.2.2.1.trans ?_
    rw [hsurv_fin, BucketMap.keyFinset_empty, Finset.sdiff_empty, ← Finset.sum_add_distrib]
    dsimp only [B, R, V₀]
    refine Finset.sum_le_sum fun e _ ↦ by omega
  · have hcyc_pk := hspec.2.2.2.2.2
    rw [extractCyclesHash_peak_eq] at hcyc_pk
    dsimp only [B, R, surviving, idxRes] at hsurv_len hB_card hidx_pk hcyc_pk
    exact hcyc_pk.trans (by omega)

/-- **Pipeline correctness and deterministic $O(n)$ simultaneous live space**: for every
duplicate-free `cells` and arbitrary hash functions `hEdge, hVtx`, `runIndexedExtractionPipeline`
computes `boundaryRecords cells.toFinset`, outputs ordered duplicate-free `IsCycle` walks in
`boundaryGraph cells.toFinset` in 1-to-1 correspondence modulo cyclic rotation and reversal with
`boundaryCycleDecomposition cells.toFinset`, and uses at most `54 * cells.length` simultaneous
live entries across all active data structures. -/
theorem runIndexedExtractionPipeline_correct {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) :
    (dictStageHash hEdge cells).1.toFinset = boundaryRecords cells.toFinset ∧
    (∀ C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
      C.Nodup ∧ ∃ (w : RoleVertex) (p : (boundaryGraph cells.toFinset).Walk w w),
        p.IsCycle ∧ p.edges = C.map edgeRecordSym2) ∧
    (∀ C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
      ∃! c ∈ boundaryCycleDecomposition cells.toFinset,
        CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges) ∧
    (∀ c ∈ boundaryCycleDecomposition cells.toFinset,
      ∃! C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
        CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges) ∧
    (runIndexedExtractionPipeline cells hEdge hVtx).1.length =
      (boundaryCycleDecomposition cells.toFinset).length ∧
    indexedPeakSpace cells hEdge hVtx ≤ 54 * cells.length := by
  classical
  have hdict : (dictStageHash hEdge cells).1.toFinset = boundaryRecords cells.toFinset :=
    dictStageHash_surviving_toFinset hEdge hnd
  refine ⟨hdict, ?_⟩
  by_cases hem : cells = []
  · subst hem
    simp only [List.toFinset_nil]
    have hb : boundaryCycleDecomposition (∅ : Finset (ℤ × ℤ)) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro c hc
      obtain ⟨s, hs⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle _ c hc)
      have hsg := c.2.edges_subset_edgeSet hs
      rw [boundaryGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hsg
      rcases hsg.1 with ⟨e, he, _⟩
      rw [Finset.mem_coe, mem_boundaryRecords_iff_count_odd] at he
      have hcard : (cellRecordMultiset (∅ : Finset (ℤ × ℤ))).card = 0 := by
        simp [card_cellRecordMultiset]
      rw [Multiset.card_eq_zero.mp hcard] at he
      simp at he
    simp only [runIndexedExtractionPipeline, List.isEmpty_nil, ↓reduceIte, indexedPeakSpace, hb]
    exact ⟨fun _ hC ↦ absurd hC List.not_mem_nil,
      fun _ hC ↦ absurd hC List.not_mem_nil,
      fun _ hc ↦ absurd hc List.not_mem_nil,
      rfl, Nat.zero_le _⟩
  · have hisEm : cells.isEmpty = false := by
      cases cells with | nil => exact absurd rfl hem | cons _ _ => rfl
    obtain ⟨hC_orb, hC_disj, hC_part, _, hcyc_pk⟩ :=
      extractCyclesHash_correct_and_bounds hnd hem hEdge hVtx
    have hpipe_cyc : (runIndexedExtractionPipeline cells hEdge hVtx).1 =
        (extractCyclesHash hEdge hVtx (buildEndpointIndexHash hVtx (dictStageHash hEdge cells).1).1
          (dictStageHash hEdge cells).1).1 := by
      simp [runIndexedExtractionPipeline, hisEm]
    have hfirst : ∀ C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
        ∃! c ∈ boundaryCycleDecomposition cells.toFinset,
          CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges := by
      intro C hC
      rw [hpipe_cyc] at hC
      exact bdryCycle_cyclicRevEquiv_of_mem_edgeSet C (hC_orb C hC)
    have hwalks : ∀ C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
        C.Nodup ∧ ∃ (w : RoleVertex) (p : (boundaryGraph cells.toFinset).Walk w w),
          p.IsCycle ∧ p.edges = C.map edgeRecordSym2 := by
      intro C hC
      rw [hpipe_cyc] at hC
      obtain ⟨e₀, he₀, rfl⟩ := hC_orb C hC
      exact ⟨traceIndexedCycle_nodup _ e₀, traceIndexedCycle_isCycle_walk he₀⟩
    have hsecond : ∀ c ∈ boundaryCycleDecomposition cells.toFinset,
        ∃! C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
          CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges := by
      intro c hc
      obtain ⟨s, hs_mem⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle _ c hc)
      have hs_edgeSet : s ∈ c.2.edgeSet := SimpleGraph.Walk.mem_edgeSet.mpr hs_mem
      have hs_graph : s ∈ (boundaryGraph cells.toFinset).edgeSet := c.2.edges_subset_edgeSet hs_mem
      rw [boundaryGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hs_graph
      rcases hs_graph.1 with ⟨e₀, he₀R, rfl⟩
      obtain ⟨C₀, ⟨hC₀_mem, he₀C₀⟩, hC₀_uniq⟩ := hC_part e₀ he₀R
      rw [← hpipe_cyc] at hC₀_mem
      obtain ⟨c', ⟨hc'mem, hC₀_c'⟩, _⟩ := hfirst C₀ hC₀_mem
      have he₀_c' : edgeRecordSym2 e₀ ∈ c'.2.edgeSet := by
        rw [SimpleGraph.Walk.mem_edgeSet, ← hC₀_c'.mem_iff, List.mem_map]
        exact ⟨e₀, he₀C₀, rfl⟩
      have hceq : c' = c := (existsUnique_cycle_mem_edgeSet _
        (c.2.edges_subset_edgeSet hs_mem)).unique ⟨hc'mem, he₀_c'⟩ ⟨hc, hs_edgeSet⟩
      subst hceq
      refine ⟨C₀, ⟨hC₀_mem, hC₀_c'⟩, ?_⟩
      rintro C ⟨hC_mem, hC_c⟩
      have he₀C : e₀ ∈ C := by
        have hm : edgeRecordSym2 e₀ ∈ C.map edgeRecordSym2 := hC_c.mem_iff.mpr hs_mem
        rw [List.mem_map] at hm
        rcases hm with ⟨e', he', heq⟩
        exact (edgeRecordSym2_injective heq) ▸ he'
      rw [hpipe_cyc] at hC_mem
      exact hC₀_uniq C ⟨hC_mem, he₀C⟩
    have hlen : (runIndexedExtractionPipeline cells hEdge hVtx).1.length =
        (boundaryCycleDecomposition cells.toFinset).length := by
      have hnd_run : (runIndexedExtractionPipeline cells hEdge hVtx).1.Nodup := by
        rw [hpipe_cyc]
        refine (List.Pairwise.of_map List.toFinset (fun _ _ h ↦ h) hC_disj).imp_of_mem
          fun hC₁ _ hdisj heq ↦ ?_
        subst heq
        obtain ⟨e₀, he₀, hC₁eq⟩ := hC_orb _ hC₁
        have he₀_mem : e₀ ∈ _ := hC₁eq ▸ mem_traceIndexedCycle_self he₀
        exact Finset.disjoint_left.mp hdisj
          (List.mem_toFinset.mpr he₀_mem) (List.mem_toFinset.mpr he₀_mem)
      have hnd_cyc : (boundaryCycleDecomposition cells.toFinset).Nodup := by
        refine (boundaryCycleDecomposition_pairwise_disjoint_edges _).imp_of_mem
          fun hc₁ _ hdisj heq ↦ ?_
        subst heq
        obtain ⟨s, hs⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle _ _ hc₁)
        exact Set.disjoint_left.mp hdisj (SimpleGraph.Walk.mem_edgeSet.mpr hs)
          (SimpleGraph.Walk.mem_edgeSet.mpr hs)
      have hle1 : (runIndexedExtractionPipeline cells hEdge hVtx).1.length ≤
          (boundaryCycleDecomposition cells.toFinset).length := by
        rw [← List.toFinset_card_of_nodup hnd_run, ← List.toFinset_card_of_nodup hnd_cyc]
        refine Finset.card_le_card_of_injOn (fun C ↦
          if h : C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1 then
            (hfirst C h).choose else ⟨pointVertex (0, 0), .nil⟩) ?_ ?_
        · intro C hC
          have hC' : C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1 :=
            List.mem_toFinset.mp (Finset.mem_coe.mp hC)
          simp only [hC', ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
          exact (hfirst C hC').choose_spec.1.1
        · intro C₁ hC₁ C₂ hC₂ heq
          have hC₁' : C₁ ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1 :=
            List.mem_toFinset.mp (Finset.mem_coe.mp hC₁)
          have hC₂' : C₂ ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1 :=
            List.mem_toFinset.mp (Finset.mem_coe.mp hC₂)
          simp only [hC₁', hC₂', ↓reduceDIte] at heq
          have h1 := (hfirst C₁ hC₁').choose_spec.1.2
          have h2 := (hfirst C₂ hC₂').choose_spec.1.2
          rw [heq] at h1
          have hsym := (h1.trans h2.symm).toFinset_eq
          have hC₁'' : C₁ ∈ _ := hpipe_cyc ▸ hC₁'
          have hC₂'' : C₂ ∈ _ := hpipe_cyc ▸ hC₂'
          obtain ⟨e₀, he₀, hC₁eq⟩ := hC_orb C₁ hC₁''
          have he₀₁ : e₀ ∈ C₁ := hC₁eq ▸ mem_traceIndexedCycle_self he₀
          have hm : edgeRecordSym2 e₀ ∈ (C₂.map edgeRecordSym2).toFinset :=
            hsym ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨e₀, he₀₁, rfl⟩)
          rw [List.mem_toFinset, List.mem_map] at hm
          rcases hm with ⟨e', he', heq'⟩
          have he₀₂ : e₀ ∈ C₂ := (edgeRecordSym2_injective heq') ▸ he'
          exact hC_part e₀ he₀ |>.unique ⟨hC₁'', he₀₁⟩ ⟨hC₂'', he₀₂⟩
      have hle2 : (boundaryCycleDecomposition cells.toFinset).length ≤
          (runIndexedExtractionPipeline cells hEdge hVtx).1.length := by
        rw [← List.toFinset_card_of_nodup hnd_cyc, ← List.toFinset_card_of_nodup hnd_run]
        refine Finset.card_le_card_of_injOn (fun c ↦
          if h : c ∈ boundaryCycleDecomposition cells.toFinset then
            (hsecond c h).choose else []) ?_ ?_
        · intro c hc
          have hc' : c ∈ boundaryCycleDecomposition cells.toFinset :=
            List.mem_toFinset.mp (Finset.mem_coe.mp hc)
          simp only [hc', ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
          exact (hsecond c hc').choose_spec.1.1
        · intro c₁ hc₁ c₂ hc₂ heq
          have hc₁' : c₁ ∈ boundaryCycleDecomposition cells.toFinset :=
            List.mem_toFinset.mp (Finset.mem_coe.mp hc₁)
          have hc₂' : c₂ ∈ boundaryCycleDecomposition cells.toFinset :=
            List.mem_toFinset.mp (Finset.mem_coe.mp hc₂)
          simp only [hc₁', hc₂', ↓reduceDIte] at heq
          have h1 := (hsecond c₁ hc₁').choose_spec.1.2
          have h2 := (hsecond c₂ hc₂').choose_spec.1.2
          have hcyc : CyclicRevEquiv c₁.2.edges c₂.2.edges :=
            h1.symm.trans (by rw [heq]; exact h2)
          obtain ⟨s, hs⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle _ c₁ hc₁')
          exact (existsUnique_cycle_mem_edgeSet _ (c₁.2.edges_subset_edgeSet hs)).unique
            ⟨hc₁', SimpleGraph.Walk.mem_edgeSet.mpr hs⟩
            ⟨hc₂', SimpleGraph.Walk.mem_edgeSet.mpr (hcyc.mem_iff.mp hs)⟩
      exact le_antisymm hle1 hle2
    have hpk : indexedPeakSpace cells hEdge hVtx ≤ 54 * cells.length := by
      have hm_eq : hashBucketCount cells = 6 * cells.length := hashBucketCount_eq_of_ne_nil hem
      have hdict_pk := dictStageHash_peak_le hEdge cells
      have hidx_pk :=
        buildEndpointIndexHash_peak_le hVtx (dictStageHash_surviving_nodup hEdge cells)
      have hsurv_len := dictStageHash_surviving_length hEdge hnd
      have hb_le : (boundaryRecords cells.toFinset).card ≤ 6 * cells.length :=
        (card_boundaryRecords_le _).trans (Nat.mul_le_mul_left 6 (List.toFinset_card_le cells))
      simp only [indexedPeakSpace, runIndexedExtractionPipeline, hisEm, Bool.false_eq_true,
        ↓reduceIte]
      omega
    exact ⟨hwalks, hfirst, hsecond, hlen, hpk⟩

private lemma card_boundaryRecords_empty :
    (boundaryRecords (∅ : Finset (ℤ × ℤ))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_boundaryRecords_iff_count_odd] at he
  have h0 : (cellRecordMultiset (∅ : Finset (ℤ × ℤ))).card = 0 := by
    simp [card_cellRecordMultiset]
  rw [Multiset.card_eq_zero.mp h0] at he
  simp at he

/-- The ordered cycles output by `runIndexedExtractionPipeline` are in exact 1-to-1 bijection
modulo cyclic rotation and reversal (`CyclicRevEquiv`) with the algebraic specification
`runIndexedExtraction cells.toFinset`, have equal cycle count, and induce the exact same set of
cycle edge-sets. -/
theorem runIndexedExtractionPipeline_cycles_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) :
    (∀ C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
      ∃! C' ∈ runIndexedExtraction cells.toFinset, CyclicRevEquiv C C') ∧
    (∀ C' ∈ runIndexedExtraction cells.toFinset,
      ∃! C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1, CyclicRevEquiv C C') ∧
    (runIndexedExtractionPipeline cells hEdge hVtx).1.length =
      (runIndexedExtraction cells.toFinset).length ∧
    ((runIndexedExtractionPipeline cells hEdge hVtx).1.map List.toFinset).toFinset =
      ((runIndexedExtraction cells.toFinset).map List.toFinset).toFinset := by
  classical
  set R := cells.toFinset
  have hpipe := (runIndexedExtractionPipeline_correct hnd hEdge hVtx).2
  have hwalks := hpipe.1
  have hlen_pipe := hpipe.2.2.2.1
  obtain ⟨halg_mem, _, halg_part⟩ := runIndexedExtraction_partition R
  have hbij1 : ∀ C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
      ∃! C' ∈ runIndexedExtraction R, CyclicRevEquiv C C' := by
    intro C hC
    by_cases hem : cells = []
    · subst hem; simp [runIndexedExtractionPipeline] at hC
    · have hisEm : cells.isEmpty = false := by
        cases cells with | nil => exact absurd rfl hem | cons _ _ => rfl
      have hspec := extractCyclesHash_correct_and_bounds hnd hem hEdge hVtx
      have hpipe_cyc : (runIndexedExtractionPipeline cells hEdge hVtx).1 =
          (extractCyclesHash hEdge hVtx
            (buildEndpointIndexHash hVtx (dictStageHash hEdge cells).1).1
            (dictStageHash hEdge cells).1).1 := by
        simp [runIndexedExtractionPipeline, hisEm]
      obtain ⟨e₀, he₀R, hCeq⟩ := hspec.1 C (hpipe_cyc ▸ hC)
      have he₀C : e₀ ∈ C := hCeq ▸ mem_traceIndexedCycle_self he₀R
      obtain ⟨C', ⟨hC'mem, he₀C'⟩, hC'uniq⟩ := halg_part e₀ he₀R
      obtain ⟨_, _, _, e₁, he₁C', hC'eq, _⟩ := halg_mem C' hC'mem
      have he₁R : e₁ ∈ boundaryRecords R :=
        (halg_mem C' hC'mem).1 (List.mem_toFinset.mpr he₁C')
      have hC_C' : CyclicRevEquiv C C' := by
        rw [hCeq, hC'eq]
        exact traceIndexedCycle_cyclicRevEquiv_of_mem he₁R (hC'eq ▸ he₀C')
      refine ⟨C', ⟨hC'mem, hC_C'⟩, ?_⟩
      rintro C'' ⟨hC''mem, hC_C''⟩
      exact hC'uniq C'' ⟨hC''mem, hC_C''.mem_iff.mp he₀C⟩
  have hbij2 : ∀ C' ∈ runIndexedExtraction R,
      ∃! C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1, CyclicRevEquiv C C' := by
    intro C' hC'
    obtain ⟨_, _, _, e₀, he₀C', hC'eq, _⟩ := halg_mem C' hC'
    have he₀R : e₀ ∈ boundaryRecords R := (halg_mem C' hC').1 (List.mem_toFinset.mpr he₀C')
    by_cases hem : cells = []
    · subst hem
      have hmem := he₀R
      dsimp only [R] at hmem
      rw [List.toFinset_nil, mem_boundaryRecords_iff_count_odd] at hmem
      have h0 : (cellRecordMultiset (∅ : Finset (ℤ × ℤ))).card = 0 := by
        simp [card_cellRecordMultiset]
      rw [Multiset.card_eq_zero.mp h0] at hmem
      simp at hmem
    · have hisEm : cells.isEmpty = false := by
        cases cells with | nil => exact absurd rfl hem | cons _ _ => rfl
      have hspec := extractCyclesHash_correct_and_bounds hnd hem hEdge hVtx
      have hpipe_cyc : (runIndexedExtractionPipeline cells hEdge hVtx).1 =
          (extractCyclesHash hEdge hVtx
            (buildEndpointIndexHash hVtx (dictStageHash hEdge cells).1).1
            (dictStageHash hEdge cells).1).1 := by
        simp [runIndexedExtractionPipeline, hisEm]
      obtain ⟨C, ⟨hCmem, he₀C⟩, hCuniq⟩ := hspec.2.2.1 e₀ he₀R
      obtain ⟨e₁, he₁R, hCeq⟩ := hspec.1 C hCmem
      have hC_C' : CyclicRevEquiv C C' := by
        rw [hCeq, hC'eq]
        exact (traceIndexedCycle_cyclicRevEquiv_of_mem he₁R (hCeq ▸ he₀C)).symm
      refine ⟨C, ⟨hpipe_cyc ▸ hCmem, hC_C'⟩, ?_⟩
      rintro C₁ ⟨hC₁mem, hC₁_C'⟩
      exact hCuniq C₁ ⟨hpipe_cyc ▸ hC₁mem, hC₁_C'.mem_iff.mpr he₀C'⟩
  have hlen : (runIndexedExtractionPipeline cells hEdge hVtx).1.length =
      (runIndexedExtraction R).length :=
    hlen_pipe.trans (runIndexedExtraction_length_eq R).symm
  have hsets : ((runIndexedExtractionPipeline cells hEdge hVtx).1.map List.toFinset).toFinset =
      ((runIndexedExtraction R).map List.toFinset).toFinset := by
    ext S
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨C', ⟨hC', hCC'⟩, _⟩ := hbij1 C hC
      exact ⟨C', hC', hCC'.toFinset_eq.symm⟩
    · rintro ⟨C', hC', rfl⟩
      obtain ⟨C, ⟨hC, hCC'⟩, _⟩ := hbij2 C' hC'
      exact ⟨C, hC, hCC'.toFinset_eq⟩
  exact ⟨hbij1, hbij2, hlen, hsets⟩

private lemma foldl_toggleRecordHash_ops_eq_of_injOn {m : ℕ}
    (hEdge : EdgeRecord → Fin m) (S : Finset EdgeRecord) (hinj : Set.InjOn hEdge S)
    (rs : List EdgeRecord) (hrs : ∀ e ∈ rs, e ∈ S)
    (tbl : BucketMap EdgeRecord Unit m) (ops peak : ℕ)
    (hwf : tbl.WellFormed hEdge) (hsub : tbl.keyFinset ⊆ S) :
    let res := rs.foldl (toggleRecordHash hEdge) (tbl, ops, peak)
    res.1.WellFormed hEdge ∧ res.1.keyFinset ⊆ S ∧ res.2.1 = ops + 2 * rs.length := by
  induction rs generalizing tbl ops peak with
  | nil => exact ⟨hwf, hsub, by simp⟩
  | cons e rest ih =>
    have heS : e ∈ S := hrs e List.mem_cons_self
    have hcost : (tbl.toggleCost hEdge e).2 = 2 :=
      BucketMap.toggleCost_eq_two_of_injOn hwf hsub hinj heS
    have hwf' : (tbl.toggleCost hEdge e).1.WellFormed hEdge :=
      BucketMap.toggleCost_wellFormed hEdge hwf e
    have hsub' : (tbl.toggleCost hEdge e).1.keyFinset ⊆ S := by
      rw [BucketMap.toggleCost_keyFinset hEdge hwf e]
      split_ifs
      · exact Finset.Subset.trans (Finset.erase_subset _ _) hsub
      · exact Finset.insert_subset_iff.mpr ⟨heS, hsub⟩
    have hih := ih (fun x hx ↦ hrs x (List.mem_cons_of_mem _ hx))
      (tbl.toggleCost hEdge e).1 (ops + (tbl.toggleCost hEdge e).2)
      (max peak (m + (tbl.toggleCost hEdge e).1.entryCount)) hwf' hsub'
    rw [List.foldl_cons, List.length_cons, toggleRecordHash_eq]
    refine ⟨hih.1, hih.2.1, ?_⟩
    rw [hih.2.2, hcost]
    omega

private lemma foldl_toggleCellRecordsHash_ops_eq_of_injOn {m : ℕ}
    (hEdge : EdgeRecord → Fin m) (cells : List (ℤ × ℤ))
    (hinj : Set.InjOn hEdge (candidateEdgeRecords cells))
    (L : List (ℤ × ℤ)) (hL : ∀ c ∈ L, c ∈ cells)
    (tbl : BucketMap EdgeRecord Unit m) (ops peak : ℕ)
    (hwf : tbl.WellFormed hEdge) (hsub : tbl.keyFinset ⊆ candidateEdgeRecords cells) :
    let res := L.foldl (toggleCellRecordsHash hEdge) (tbl, ops, peak)
    res.1.WellFormed hEdge ∧ res.1.keyFinset ⊆ candidateEdgeRecords cells ∧
      res.2.1 = ops + 12 * L.length := by
  induction L generalizing tbl ops peak with
  | nil => exact ⟨hwf, hsub, by simp⟩
  | cons c rest ih =>
    have hc : c ∈ cells := hL c List.mem_cons_self
    have hcell_eq : toggleCellRecordsHash hEdge (tbl, ops, peak) c =
        ((List.finRange 6).map (cellRecord c.1 c.2)).foldl (toggleRecordHash hEdge)
          (tbl, ops, peak) :=
      toggleCellRecordsHash_eq hEdge (tbl, ops, peak) c
    have hrs : ∀ e ∈ (List.finRange 6).map (cellRecord c.1 c.2),
        e ∈ candidateEdgeRecords cells := by
      intro e he
      rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      rw [mem_candidateEdgeRecords_iff]
      refine ⟨c, hc, ?_⟩
      rw [mem_cellRecordsFinset_iff]
      exact ⟨i, rfl⟩
    have hcell := foldl_toggleRecordHash_ops_eq_of_injOn hEdge (candidateEdgeRecords cells) hinj
      ((List.finRange 6).map (cellRecord c.1 c.2)) hrs tbl ops peak hwf hsub
    rw [← hcell_eq] at hcell
    have hlen6 : ((List.finRange 6).map (cellRecord c.1 c.2)).length = 6 := by simp
    rcases heq : toggleCellRecordsHash hEdge (tbl, ops, peak) c with ⟨tbl', ops', peak'⟩
    rw [heq] at hcell
    have hres := ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) tbl' ops' peak'
      hcell.1 hcell.2.1
    rw [List.foldl_cons, heq, List.length_cons]
    refine ⟨hres.1, hres.2.1, ?_⟩
    dsimp only at hcell hres ⊢
    rw [hres.2.2, hcell.2.2, hlen6]
    omega

/-- Exact Stages 1--2 operation count under collision-free edge hashing on
`candidateEdgeRecords cells`: `18 * cells.length + (boundaryRecords cells.toFinset).card`. -/
theorem indexedDictionaryOps_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    {hEdge : EdgeRecord → Fin (hashBucketCount cells)}
    (hinjE : Set.InjOn hEdge (candidateEdgeRecords cells)) :
    indexedDictionaryOps cells hEdge =
      18 * cells.length + (boundaryRecords cells.toFinset).card := by
  by_cases hem : cells = []
  · subst hem
    simp [indexedDictionaryOps, card_boundaryRecords_empty]
  · have hisEm : cells.isEmpty = false := by
      cases cells with | nil => exact absurd rfl hem | cons _ _ => rfl
    have hspec := foldl_toggleCellRecordsHash_ops_eq_of_injOn hEdge cells hinjE cells
      (fun _ hc ↦ hc) (BucketMap.empty (hashBucketCount cells)) 0 (hashBucketCount cells)
      (BucketMap.wellFormed_empty hEdge) (by simp [BucketMap.keyFinset_empty])
    have hm_eq : hashBucketCount cells = 6 * cells.length := hashBucketCount_eq_of_ne_nil hem
    have hsurv_len : (dictStageHash hEdge cells).1.length = (boundaryRecords cells.toFinset).card :=
      dictStageHash_surviving_length hEdge hnd
    simp only [indexedDictionaryOps, hisEm, Bool.false_eq_true, ↓reduceIte, dictStageHash_ops_eq]
    dsimp only at hspec
    rw [hspec.2.2, hsurv_len, hm_eq]
    omega

private lemma foldl_insertEdgeIncidenceHash_ops_eq_of_injOn {m : ℕ}
    (hVtx : RoleVertex → Fin m) (V₀ : Finset RoleVertex) (hinj : Set.InjOn hVtx V₀)
    (es : List EdgeRecord)
    (hes : ∀ e ∈ es, pointVertex e.point ∈ V₀ ∧ tailVertex e.tail ∈ V₀)
    (tbl : BucketMap RoleVertex (List EdgeRecord) m) (ops : ℕ)
    (hwf : tbl.WellFormed hVtx) (hsub : tbl.keyFinset ⊆ V₀) :
    let res := es.foldl (insertEdgeIncidenceHash hVtx) (tbl, ops)
    res.1.WellFormed hVtx ∧ res.1.keyFinset ⊆ V₀ ∧ res.2 = ops + 4 * es.length := by
  induction es generalizing tbl ops with
  | nil => exact ⟨hwf, hsub, by simp⟩
  | cons e rest ih =>
    have he := hes e List.mem_cons_self
    have hc1 : (tbl.pushListCost hVtx (pointVertex e.point) e).2 = 2 :=
      BucketMap.pushListCost_eq_two_of_injOn hwf hsub hinj he.1 e
    have hwf1 : (tbl.pushListCost hVtx (pointVertex e.point) e).1.WellFormed hVtx :=
      BucketMap.pushListCost_wellFormed hVtx hwf (pointVertex e.point) e
    have hsub1 : (tbl.pushListCost hVtx (pointVertex e.point) e).1.keyFinset ⊆ V₀ := by
      rw [BucketMap.pushListCost_keyFinset hVtx hwf (pointVertex e.point) e]
      exact Finset.insert_subset_iff.mpr ⟨he.1, hsub⟩
    have hc2 :
        ((tbl.pushListCost hVtx (pointVertex e.point) e).1.pushListCost hVtx
          (tailVertex e.tail) e).2 = 2 :=
      BucketMap.pushListCost_eq_two_of_injOn hwf1 hsub1 hinj he.2 e
    have hwf2 :
        ((tbl.pushListCost hVtx (pointVertex e.point) e).1.pushListCost hVtx
          (tailVertex e.tail) e).1.WellFormed hVtx :=
      BucketMap.pushListCost_wellFormed hVtx hwf1 (tailVertex e.tail) e
    have hsub2 :
        ((tbl.pushListCost hVtx (pointVertex e.point) e).1.pushListCost hVtx
          (tailVertex e.tail) e).1.keyFinset ⊆ V₀ := by
      rw [BucketMap.pushListCost_keyFinset hVtx hwf1 (tailVertex e.tail) e]
      exact Finset.insert_subset_iff.mpr ⟨he.2, hsub1⟩
    have hih := ih (fun x hx ↦ hes x (List.mem_cons_of_mem _ hx))
      ((tbl.pushListCost hVtx (pointVertex e.point) e).1.pushListCost hVtx
        (tailVertex e.tail) e).1
      (ops + (tbl.pushListCost hVtx (pointVertex e.point) e).2 +
        ((tbl.pushListCost hVtx (pointVertex e.point) e).1.pushListCost hVtx
          (tailVertex e.tail) e).2)
      hwf2 hsub2
    rw [List.foldl_cons, List.length_cons, insertEdgeIncidenceHash_eq]
    refine ⟨hih.1, hih.2.1, ?_⟩
    dsimp only
    rw [hih.2.2, hc1, hc2]
    omega

/-- Exact Stage 3 endpoint-incidence operation count under collision-free vertex hashing on
`activeEndpoints (boundaryRecords cells.toFinset)`: `4 * (boundaryRecords cells.toFinset).card`. -/
theorem indexedIncidenceOps_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    {hVtx : RoleVertex → Fin (hashBucketCount cells)}
    (hinjV : Set.InjOn hVtx (activeEndpoints (boundaryRecords cells.toFinset))) :
    indexedIncidenceOps cells hEdge hVtx = 4 * (boundaryRecords cells.toFinset).card := by
  by_cases hem : cells = []
  · subst hem
    simp [indexedIncidenceOps, card_boundaryRecords_empty]
  · have hisEm : cells.isEmpty = false := by
      cases cells with | nil => exact absurd rfl hem | cons _ _ => rfl
    have hsurv_fin := dictStageHash_surviving_toFinset hEdge hnd
    have hsurv_len := dictStageHash_surviving_length hEdge hnd
    have hes : ∀ e ∈ (dictStageHash hEdge cells).1,
        pointVertex e.point ∈ activeEndpoints (boundaryRecords cells.toFinset) ∧
        tailVertex e.tail ∈ activeEndpoints (boundaryRecords cells.toFinset) := by
      intro e he
      have heB : e ∈ boundaryRecords cells.toFinset := hsurv_fin ▸ List.mem_toFinset.mpr he
      exact ⟨(mem_activeEndpoints_iff _ _).mpr
          ⟨e, heB, (pointVertex_mem_edgeRecordSym2_iff _ _).mpr rfl⟩,
        (mem_activeEndpoints_iff _ _).mpr
          ⟨e, heB, (tailVertex_mem_edgeRecordSym2_iff _ _).mpr rfl⟩⟩
    have hspec := foldl_insertEdgeIncidenceHash_ops_eq_of_injOn hVtx
      (activeEndpoints (boundaryRecords cells.toFinset)) hinjV (dictStageHash hEdge cells).1 hes
      (BucketMap.empty (hashBucketCount cells)) 0 (BucketMap.wellFormed_empty hVtx)
      (by simp [BucketMap.keyFinset_empty])
    simp only [indexedIncidenceOps, hisEm, Bool.false_eq_true, ↓reduceIte,
      buildEndpointIndexHash_ops_eq]
    dsimp only at hspec
    rw [hspec.2.2, hsurv_len]
    omega

private lemma foldl_insertUnitCost_ops_eq_of_injOn {m : ℕ}
    (hEdge : EdgeRecord → Fin m) (S : Finset EdgeRecord) (hinj : Set.InjOn hEdge S)
    (L : List EdgeRecord) (hL : ∀ e ∈ L, e ∈ S)
    (tbl : BucketMap EdgeRecord Unit m) (ops : ℕ)
    (hwf : tbl.WellFormed hEdge) (hsub : tbl.keyFinset ⊆ S) :
    let res := L.foldl (fun (st : BucketMap EdgeRecord Unit m × ℕ) (e : EdgeRecord) ↦
      let r := st.1.insertUnitCost hEdge e; (r.1, st.2 + r.2)) (tbl, ops)
    res.1.WellFormed hEdge ∧ res.1.keyFinset = tbl.keyFinset ∪ L.toFinset ∧
      res.2 = ops + 2 * L.length := by
  induction L generalizing tbl ops with
  | nil => exact ⟨hwf, by simp, by simp⟩
  | cons e rest ih =>
    have heS : e ∈ S := hL e List.mem_cons_self
    have hcost : (tbl.insertUnitCost hEdge e).2 = 2 :=
      BucketMap.insertUnitCost_eq_two_of_injOn hwf hsub hinj heS
    have hwf' : (tbl.insertUnitCost hEdge e).1.WellFormed hEdge :=
      BucketMap.insertUnitCost_wellFormed hEdge hwf e
    have hkey' : (tbl.insertUnitCost hEdge e).1.keyFinset = insert e tbl.keyFinset :=
      BucketMap.insertUnitCost_keyFinset hEdge hwf e
    have hsub' : (tbl.insertUnitCost hEdge e).1.keyFinset ⊆ S := by
      rw [hkey']
      exact Finset.insert_subset_iff.mpr ⟨heS, hsub⟩
    have ih_res := ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
      (tbl.insertUnitCost hEdge e).1 (ops + (tbl.insertUnitCost hEdge e).2) hwf' hsub'
    rw [List.foldl_cons, List.length_cons, List.toFinset_cons]
    refine ⟨ih_res.1, ?_, ?_⟩
    · dsimp only at ih_res ⊢
      rw [ih_res.2.1, hkey']
      ext x
      simp [Finset.mem_insert, Finset.mem_union, or_comm]
    · dsimp only at ih_res ⊢
      rw [ih_res.2.2, hcost]
      omega

private lemma extractCyclesHashAux_ops_eq_of_injOn {m : ℕ}
    (hEdge : EdgeRecord → Fin m) (hVtx : RoleVertex → Fin m)
    (R : Finset (ℤ × ℤ)) (S : Finset EdgeRecord) (hinjE : Set.InjOn hEdge S)
    (hBS : boundaryRecords R ⊆ S)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (survivingLen idxSpace maxFuel : ℕ)
    (hfuel : ∀ e ∈ boundaryRecords R, 1 ≤ maxFuel)
    (hcyc_eq : ∀ e₀ ∈ boundaryRecords R,
      (traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel (pointVertex e₀.point, e₀)).1 =
        traceIndexedCycle R e₀)
    (rem : List EdgeRecord) (used : BucketMap EdgeRecord Unit m) (outLen : ℕ)
    (hrem_sub : ∀ x ∈ rem, x ∈ boundaryRecords R)
    (hused_wf : used.WellFormed hEdge)
    (hused_sub : used.keyFinset ⊆ boundaryRecords R)
    (hused_closed : ∀ x ∈ used.keyFinset, (traceIndexedCycle R x).toFinset ⊆ used.keyFinset)
    (hcov : ∀ x ∈ boundaryRecords R,
      x ∈ used.keyFinset ∨ ∃ y ∈ rem, x ∈ (traceIndexedCycle R y).toFinset) :
    let res := extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel
      rem used outLen
    res.2.1 = 2 * rem.length + 2 * (boundaryRecords R \ used.keyFinset).card +
      (res.1.map fun C ↦
        match C with
        | [] => 0
        | e₀ :: _ =>
          (traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel
            (pointVertex e₀.point, e₀)).2).sum := by
  induction rem generalizing used outLen with
  | nil =>
    have hempty : boundaryRecords R \ used.keyFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases hcov x hx.1 with hxU | ⟨y, hy, _⟩
      · exact hx.2 hxU
      · exact absurd hy List.not_mem_nil
    rw [extractCyclesHashAux_nil]
    simp [hempty]
  | cons e₀ rest ih =>
    have he₀B : e₀ ∈ boundaryRecords R := hrem_sub e₀ List.mem_cons_self
    have he₀S : e₀ ∈ S := hBS he₀B
    have hmem_cost : (used.memCost hEdge e₀).2 = 2 :=
      BucketMap.memCost_eq_two_of_injOn hused_wf (hused_sub.trans hBS) hinjE he₀S
    have hmem_iff : (used.memCost hEdge e₀).1 = true ↔ e₀ ∈ used.keyFinset :=
      used.memCost_fst_iff hEdge hused_wf e₀
    rw [extractCyclesHashAux_cons]
    dsimp only
    split_ifs with hmem
    · have he₀U : e₀ ∈ used.keyFinset := hmem_iff.mp hmem
      have hcov' : ∀ x ∈ boundaryRecords R,
          x ∈ used.keyFinset ∨ ∃ y ∈ rest, x ∈ (traceIndexedCycle R y).toFinset := by
        intro x hxB
        rcases hcov x hxB with hxU | ⟨y, hy, hxy⟩
        · exact Or.inl hxU
        · rcases List.mem_cons.mp hy with hy_eq | hy'
          · exact Or.inl (hused_closed e₀ he₀U (hy_eq ▸ hxy))
          · exact Or.inr ⟨y, hy', hxy⟩
      have htail := ih used outLen (fun x hx ↦ hrem_sub x (List.mem_cons_of_mem _ hx))
        hused_wf hused_sub hused_closed hcov'
      simp only [List.length_cons, hmem_cost]
      rw [htail]
      omega
    · have he₀U : e₀ ∉ used.keyFinset := fun h ↦ hmem (hmem_iff.mpr h)
      set cycRes := traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel
        (pointVertex e₀.point, e₀)
      have hcyc_1 : cycRes.1 = traceIndexedCycle R e₀ := hcyc_eq e₀ he₀B
      have hcyc_nd : cycRes.1.Nodup := hcyc_1 ▸ traceIndexedCycle_nodup R e₀
      have hcyc_sub : cycRes.1.toFinset ⊆ boundaryRecords R :=
        hcyc_1 ▸ (traceIndexedCycleEdges_def R e₀ ▸ traceIndexedCycleEdges_subset he₀B)
      have hcyc_head : ∃ tl, cycRes.1 = e₀ :: tl := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hfuel e₀ he₀B))
        dsimp only [cycRes]
        rw [hk]
        exact traceLoopHash_succ_head hVtx idxTbl (pointVertex e₀.point) k (pointVertex e₀.point) e₀
      have hcyc_disj : Disjoint cycRes.1.toFinset used.keyFinset := by
        rw [Finset.disjoint_left]
        intro x hxC hxU
        have hx_cyc : x ∈ traceIndexedCycle R e₀ := hcyc_1 ▸ List.mem_toFinset.mp hxC
        have heq_edges : traceIndexedCycleEdges R x = traceIndexedCycleEdges R e₀ :=
          traceIndexedCycleEdges_eq_of_mem he₀B
            (traceIndexedCycleEdges_def R e₀ ▸ List.mem_toFinset.mpr hx_cyc)
        have he₀_in_x : e₀ ∈ (traceIndexedCycle R x).toFinset := by
          rw [← traceIndexedCycleEdges_def R x, heq_edges, traceIndexedCycleEdges_def R e₀,
            List.mem_toFinset]
          exact mem_traceIndexedCycle_self he₀B
        exact he₀U (hused_closed x hxU he₀_in_x)
      have hmark := foldl_insertUnitCost_ops_eq_of_injOn hEdge S hinjE cycRes.1
        (fun x hx ↦ hBS (hcyc_sub (List.mem_toFinset.mpr hx))) used 0 hused_wf
        (hused_sub.trans hBS)
      set markRes := cycRes.1.foldl (fun (st : BucketMap EdgeRecord Unit m × ℕ) (e : EdgeRecord) ↦
        let r := st.1.insertUnitCost hEdge e; (r.1, st.2 + r.2)) (used, 0)
      have hmark_sub : markRes.1.keyFinset ⊆ boundaryRecords R := by
        rw [hmark.2.1]
        exact Finset.union_subset hused_sub hcyc_sub
      have hmark_closed : ∀ x ∈ markRes.1.keyFinset,
          (traceIndexedCycle R x).toFinset ⊆ markRes.1.keyFinset := by
        intro x hx y hy
        rw [hmark.2.1, Finset.mem_union] at hx ⊢
        rcases hx with hxU | hxC
        · exact Or.inl (hused_closed x hxU hy)
        · have hx_cyc : x ∈ traceIndexedCycle R e₀ := hcyc_1 ▸ List.mem_toFinset.mp hxC
          have heq_edges : traceIndexedCycleEdges R x = traceIndexedCycleEdges R e₀ :=
            traceIndexedCycleEdges_eq_of_mem he₀B
              (traceIndexedCycleEdges_def R e₀ ▸ List.mem_toFinset.mpr hx_cyc)
          have hyC : y ∈ cycRes.1.toFinset := by
            rw [hcyc_1, ← traceIndexedCycleEdges_def R e₀, ← heq_edges,
              traceIndexedCycleEdges_def R x]
            exact hy
          exact Or.inr hyC
      have hcov' : ∀ x ∈ boundaryRecords R,
          x ∈ markRes.1.keyFinset ∨ ∃ y ∈ rest, x ∈ (traceIndexedCycle R y).toFinset := by
        intro x hxB
        rcases hcov x hxB with hxU | ⟨y, hy, hxy⟩
        · exact Or.inl (hmark.2.1 ▸ Finset.mem_union_left _ hxU)
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inl (hmark.2.1 ▸ Finset.mem_union_right _ (hcyc_1 ▸ hxy))
          · exact Or.inr ⟨y, hy', hxy⟩
      have htail := ih markRes.1 (outLen + cycRes.1.length)
        (fun x hx ↦ hrem_sub x (List.mem_cons_of_mem _ hx))
        hmark.1 hmark_sub hmark_closed hcov'
      have hcard_split :
          (boundaryRecords R \ markRes.1.keyFinset).card + cycRes.1.length =
            (boundaryRecords R \ used.keyFinset).card := by
        rw [← List.toFinset_card_of_nodup hcyc_nd, hmark.2.1]
        have hdisj_sdiff : Disjoint (boundaryRecords R \ (used.keyFinset ∪ cycRes.1.toFinset))
            cycRes.1.toFinset :=
          Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
            (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_right _ hx2)
        have hunion : (boundaryRecords R \ (used.keyFinset ∪ cycRes.1.toFinset)) ∪
            cycRes.1.toFinset = boundaryRecords R \ used.keyFinset := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨hxB, hxnot⟩ | hxC)
            · exact ⟨hxB, fun hxU ↦ hxnot (Or.inl hxU)⟩
            · exact ⟨hcyc_sub hxC, Finset.disjoint_left.mp hcyc_disj hxC⟩
          · rintro ⟨hxB, hxU⟩
            by_cases hxC : x ∈ cycRes.1.toFinset
            · exact Or.inr hxC
            · exact Or.inl ⟨hxB, fun h ↦ h.elim hxU hxC⟩
        rw [← Finset.card_union_of_disjoint hdisj_sdiff, hunion]
      rcases hcyc_head with ⟨tl, htl⟩
      have hmatch :
          (match cycRes.1 with
          | [] => 0
          | e₁ :: _ =>
            (traceLoopHash hVtx idxTbl (pointVertex e₁.point) maxFuel
              (pointVertex e₁.point, e₁)).2) = cycRes.2 := by
        rw [htl]
      simp only [List.length_cons, List.map_cons, List.sum_cons, hmem_cost, hmark.2.2, hmatch]
      rw [htail]
      omega

/-- Exact Stage 4 boundary-cycle traversal and marking operation count under collision-free edge
hashing on `candidateEdgeRecords cells`: `4 * (boundaryRecords cells.toFinset).card` (for membership
tests and edge marking) plus the executed `traceLoopHash` traversal steps across all extracted
cycles. -/
theorem indexedTraversalOps_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    {hEdge : EdgeRecord → Fin (hashBucketCount cells)}
    (hVtx : RoleVertex → Fin (hashBucketCount cells))
    (hinjE : Set.InjOn hEdge (candidateEdgeRecords cells)) :
    indexedTraversalOps cells hEdge hVtx =
      4 * (boundaryRecords cells.toFinset).card +
        ((runIndexedExtractionPipeline cells hEdge hVtx).1.map fun C ↦
          match C with
          | [] => 0
          | e₀ :: _ =>
            (traceLoopHash hVtx
              (buildEndpointIndexHash hVtx (dictStageHash hEdge cells).1).1
              (pointVertex e₀.point) (dictStageHash hEdge cells).1.length
              (pointVertex e₀.point, e₀)).2).sum := by
  by_cases hem : cells = []
  · subst hem
    simp [indexedTraversalOps, runIndexedExtractionPipeline, card_boundaryRecords_empty]
  · have hisEm : cells.isEmpty = false := by
      cases cells with | nil => exact absurd rfl hem | cons _ _ => rfl
    set R := cells.toFinset
    set B := boundaryRecords R
    set surviving := (dictStageHash hEdge cells).1
    set idxTbl := (buildEndpointIndexHash hVtx surviving).1
    have hsurv_nd : surviving.Nodup := dictStageHash_surviving_nodup hEdge cells
    have hsurv_fin : surviving.toFinset = B := dictStageHash_surviving_toFinset hEdge hnd
    have hsurv_len : surviving.length = B.card := dictStageHash_surviving_length hEdge hnd
    have hidx_wf : idxTbl.WellFormed hVtx := buildEndpointIndexHash_wellFormed hVtx hsurv_nd
    have hidx_sub : idxTbl.keyFinset ⊆ activeEndpoints B := by
      rw [buildEndpointIndexHash_keyFinset hVtx hsurv_nd hsurv_fin]
      exact Finset.Subset.rfl
    have hidx_look : ∀ w, ((idxTbl.lookupCost hVtx w).1.getD []).Nodup ∧
        ((idxTbl.lookupCost hVtx w).1.getD []).toFinset =
          B.filter fun e ↦ w ∈ edgeRecordSym2 e :=
      buildEndpointIndexHash_lookup hVtx hsurv_nd hsurv_fin
    have hcyc_eq : ∀ e₀ ∈ B,
        (traceLoopHash hVtx idxTbl (pointVertex e₀.point) surviving.length
            (pointVertex e₀.point, e₀)).1 = traceIndexedCycle R e₀ := by
      intro e₀ he₀
      have hspec := traceLoopHash_eq_and_cost_le hVtx R (activeEndpoints B) idxTbl hidx_wf
        hidx_sub hidx_look (stepBoundaryEdge R) stepBoundaryEdge_invariant
        (traceLoopAux R) (traceLoopAux_zero R) (traceLoopAux_succ R)
        (pointVertex e₀.point) surviving.length (pointVertex e₀.point) e₀ he₀
        ((pointVertex_mem_edgeRecordSym2_iff _ _).mpr rfl)
      rw [hspec.1, traceIndexedCycle_eq_traceLoopAux he₀, hsurv_len]
    have hfuel : ∀ e ∈ B, 1 ≤ surviving.length := by
      intro e he
      rw [hsurv_len]
      exact Finset.card_pos.mpr ⟨e, he⟩
    have haux := extractCyclesHashAux_ops_eq_of_injOn hEdge hVtx R (candidateEdgeRecords cells)
      hinjE (boundaryRecords_subset_candidateEdgeRecords cells) idxTbl surviving.length
      (hashBucketCount cells + idxTbl.entryCount + idxTbl.totalListSize) surviving.length
      hfuel hcyc_eq surviving (BucketMap.empty (hashBucketCount cells)) 0
      (fun x hx ↦ by
        have hx' : x ∈ surviving.toFinset := List.mem_toFinset.mpr hx
        have hx'' : x ∈ B := hsurv_fin ▸ hx'
        exact hx'')
      (BucketMap.wellFormed_empty hEdge) (by simp [BucketMap.keyFinset_empty])
      (by simp [BucketMap.keyFinset_empty])
      (fun x hx ↦ Or.inr ⟨x, List.mem_toFinset.mp (hsurv_fin ▸ hx),
        List.mem_toFinset.mpr (mem_traceIndexedCycle_self hx)⟩)
    simp only [indexedTraversalOps, runIndexedExtractionPipeline, hisEm, Bool.false_eq_true,
      ↓reduceIte, extractCyclesHash_eq] at haux ⊢
    rw [BucketMap.keyFinset_empty, Finset.sdiff_empty] at haux
    dsimp only [B, R, surviving, idxTbl] at haux hsurv_len ⊢
    rw [haux, show 2 * (dictStageHash hEdge cells).1.length +
      2 * (boundaryRecords cells.toFinset).card =
      4 * (boundaryRecords cells.toFinset).card by omega]
    rfl

/-- Exact total Stages 1--4 operation count under collision-free edge and vertex hashing. -/
theorem indexedTotalOperations_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    {hEdge : EdgeRecord → Fin (hashBucketCount cells)}
    {hVtx : RoleVertex → Fin (hashBucketCount cells)}
    (hinjE : Set.InjOn hEdge (candidateEdgeRecords cells))
    (hinjV : Set.InjOn hVtx (activeEndpoints (boundaryRecords cells.toFinset))) :
    indexedTotalOperations cells hEdge hVtx =
      18 * cells.length + 9 * (boundaryRecords cells.toFinset).card +
        ((runIndexedExtractionPipeline cells hEdge hVtx).1.map fun C ↦
          match C with
          | [] => 0
          | e₀ :: _ =>
            (traceLoopHash hVtx
              (buildEndpointIndexHash hVtx (dictStageHash hEdge cells).1).1
              (pointVertex e₀.point) (dictStageHash hEdge cells).1.length
              (pointVertex e₀.point, e₀)).2).sum := by
  rw [indexedTotalOperations, indexedDictionaryOps_eq hnd hinjE,
    indexedIncidenceOps_eq hnd hEdge hinjV, indexedTraversalOps_eq hnd hVtx hinjE]
  omega

private lemma sum_length_eq_card_of_disjoint_partition {α : Type*} [DecidableEq α]
    (L : List (List α)) (B : Finset α)
    (hnd : ∀ C ∈ L, C.Nodup) (hdisj : (L.map List.toFinset).Pairwise Disjoint)
    (hsub : ∀ C ∈ L, C.toFinset ⊆ B) (hcov : ∀ x ∈ B, ∃ C ∈ L, x ∈ C) :
    (L.map List.length).sum = B.card := by
  have hlen : ∀ (M : List (List α)), (∀ C ∈ M, C.Nodup) →
      (M.map List.toFinset).Pairwise Disjoint →
      (M.foldr (fun C (s : Finset α) ↦ C.toFinset ∪ s) (∅ : Finset α)).card =
        (M.map List.length).sum := by
    intro M
    induction M with
    | nil => intro _ _; simp
    | cons C rest ih =>
      intro hndM hdisjM
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [List.map_cons, List.pairwise_cons] at hdisjM
      have hdisj_u :
          Disjoint C.toFinset (rest.foldr (fun C' (s : Finset α) ↦ C'.toFinset ∪ s) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxC hxU
        have hx_ex : ∃ C' ∈ rest, x ∈ C'.toFinset := by
          clear hdisjM ih hndM hsub hcov
          induction rest with
          | nil => simp at hxU
          | cons C' rest' ih' =>
            rw [List.foldr_cons, Finset.mem_union] at hxU
            rcases hxU with hxC' | hxR'
            · exact ⟨C', List.mem_cons_self, hxC'⟩
            · obtain ⟨C'', hC'', hx''⟩ := ih' hxR'
              exact ⟨C'', List.mem_cons_of_mem _ hC'', hx''⟩
        rcases hx_ex with ⟨C', hC', hxC'⟩
        exact Finset.disjoint_left.mp (hdisjM.1 C'.toFinset (List.mem_map.mpr ⟨C', hC', rfl⟩))
          hxC hxC'
      rw [Finset.card_union_of_disjoint hdisj_u,
        List.toFinset_card_of_nodup (hndM C List.mem_cons_self),
        ih (fun C' hC' ↦ hndM C' (List.mem_cons_of_mem _ hC')) hdisjM.2]
  have hunion : L.foldr (fun C (s : Finset α) ↦ C.toFinset ∪ s) ∅ = B := by
    ext x
    constructor
    · intro hx
      clear hcov hlen
      induction L with
      | nil => simp at hx
      | cons C rest ih =>
        rw [List.foldr_cons, Finset.mem_union] at hx
        rcases hx with hxC | hxR
        · exact hsub C List.mem_cons_self hxC
        · exact ih (fun C' hC' ↦ hnd C' (List.mem_cons_of_mem _ hC'))
            (List.pairwise_cons.mp hdisj).2 (fun C' hC' ↦ hsub C' (List.mem_cons_of_mem _ hC'))
            hxR
    · intro hxB
      obtain ⟨C, hC, hxC⟩ := hcov x hxB
      clear hnd hdisj hsub hcov hlen
      induction L with
      | nil => exact absurd hC List.not_mem_nil
      | cons C' rest ih =>
        rw [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact Or.inl (List.mem_toFinset.mpr hxC)
        · exact Or.inr (ih hC')
  rw [← hlen L hnd hdisj, hunion]

/-- Deterministic linear $O(n + b) = O(n)$ operation bound under collision-free edge and vertex
hashing (`≤ 18 * n + 14 * b ≤ 102 * n`). -/
theorem indexedTotalOperations_le_linear {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    {hEdge : EdgeRecord → Fin (hashBucketCount cells)}
    {hVtx : RoleVertex → Fin (hashBucketCount cells)}
    (hinjE : Set.InjOn hEdge (candidateEdgeRecords cells))
    (hinjV : Set.InjOn hVtx (activeEndpoints (boundaryRecords cells.toFinset))) :
    indexedTotalOperations cells hEdge hVtx ≤ 102 * cells.length := by
  rw [indexedTotalOperations_eq hnd hinjE hinjV]
  by_cases hem : cells = []
  · subst hem
    simp [runIndexedExtractionPipeline, card_boundaryRecords_empty]
  · have hisEm : cells.isEmpty = false := by
      cases cells with | nil => exact absurd rfl hem | cons _ _ => rfl
    set R := cells.toFinset
    set B := boundaryRecords R
    set surviving := (dictStageHash hEdge cells).1
    set idxTbl := (buildEndpointIndexHash hVtx surviving).1
    have hsurv_nd : surviving.Nodup := dictStageHash_surviving_nodup hEdge cells
    have hsurv_fin : surviving.toFinset = B := dictStageHash_surviving_toFinset hEdge hnd
    have hsurv_len : surviving.length = B.card := dictStageHash_surviving_length hEdge hnd
    have hidx_wf : idxTbl.WellFormed hVtx := buildEndpointIndexHash_wellFormed hVtx hsurv_nd
    have hidx_sub : idxTbl.keyFinset ⊆ activeEndpoints B := by
      rw [buildEndpointIndexHash_keyFinset hVtx hsurv_nd hsurv_fin]
      exact Finset.Subset.rfl
    have hidx_look : ∀ w, ((idxTbl.lookupCost hVtx w).1.getD []).Nodup ∧
        ((idxTbl.lookupCost hVtx w).1.getD []).toFinset =
          B.filter fun e ↦ w ∈ edgeRecordSym2 e :=
      buildEndpointIndexHash_lookup hVtx hsurv_nd hsurv_fin
    have hspec := extractCyclesHash_correct_and_bounds hnd hem hEdge hVtx
    have hpipe_cyc : (runIndexedExtractionPipeline cells hEdge hVtx).1 =
        (extractCyclesHash hEdge hVtx idxTbl surviving).1 := by
      simp [runIndexedExtractionPipeline, hisEm]
      rfl
    have hcyc_le :
        ((runIndexedExtractionPipeline cells hEdge hVtx).1.map fun C ↦
          match C with
          | [] => 0
          | e₀ :: _ =>
            (traceLoopHash hVtx idxTbl (pointVertex e₀.point) surviving.length
              (pointVertex e₀.point, e₀)).2).sum ≤
          5 * ((runIndexedExtractionPipeline cells hEdge hVtx).1.map List.length).sum := by
      rw [← List.sum_map_mul_left]
      refine List.Forall₂.sum_le_sum ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr ?_
      intro C hC
      obtain ⟨e₀, he₀, hCeq⟩ := hspec.1 C (hpipe_cyc ▸ hC)
      have hloop1 :
          (traceLoopHash hVtx idxTbl (pointVertex e₀.point) surviving.length
            (pointVertex e₀.point, e₀)).1 = C := by
        have ht := traceLoopHash_eq_and_cost_le hVtx R (activeEndpoints B) idxTbl hidx_wf
          hidx_sub hidx_look (stepBoundaryEdge R) stepBoundaryEdge_invariant
          (traceLoopAux R) (traceLoopAux_zero R) (traceLoopAux_succ R)
          (pointVertex e₀.point) surviving.length (pointVertex e₀.point) e₀ he₀
          ((pointVertex_mem_edgeRecordSym2_iff _ _).mpr rfl)
        dsimp only [R] at ht
        rw [ht.1, hsurv_len, ← traceIndexedCycle_eq_traceLoopAux he₀, ← hCeq]
      have hpos : 0 < surviving.length := by
        rw [hsurv_len]; exact Finset.card_pos.mpr ⟨e₀, he₀⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      have hC_head : ∃ tl, C = e₀ :: tl := by
        rw [← hloop1, hk]
        exact traceLoopHash_succ_head hVtx idxTbl (pointVertex e₀.point) k (pointVertex e₀.point) e₀
      rcases hC_head with ⟨tl, rfl⟩
      have hV₀_cov : ∀ e ∈ B, ∀ w ∈ edgeRecordSym2 e, w ∈ activeEndpoints B := fun e he w hw ↦
        (mem_activeEndpoints_iff B w).mpr ⟨e, he, hw⟩
      have hbound := traceLoopHash_cost_le_five_mul hVtx R (activeEndpoints B) idxTbl
        hidx_wf hidx_sub hinjV hV₀_cov hidx_look (stepBoundaryEdge R) stepBoundaryEdge_invariant
        (pointVertex e₀.point) surviving.length (pointVertex e₀.point) e₀ he₀
        ((pointVertex_mem_edgeRecordSym2_iff _ _).mpr rfl)
      rw [hloop1] at hbound
      exact hbound
    have hsum_len :
        ((runIndexedExtractionPipeline cells hEdge hVtx).1.map List.length).sum = B.card := by
      refine sum_length_eq_card_of_disjoint_partition _ B ?_ (hpipe_cyc ▸ hspec.2.1) ?_ ?_
      · intro C hC
        obtain ⟨e₀, _, rfl⟩ := hspec.1 C (hpipe_cyc ▸ hC)
        exact traceIndexedCycle_nodup R e₀
      · intro C hC
        obtain ⟨e₀, he₀, rfl⟩ := hspec.1 C (hpipe_cyc ▸ hC)
        exact traceIndexedCycleEdges_def R e₀ ▸ traceIndexedCycleEdges_subset he₀
      · intro x hxB
        obtain ⟨C, ⟨hC, hxC⟩, _⟩ := hspec.2.2.1 x hxB
        exact ⟨C, hpipe_cyc ▸ hC, hxC⟩
    have hb_le : B.card ≤ 6 * cells.length :=
      (card_boundaryRecords_le R).trans (Nat.mul_le_mul_left 6 (List.toFinset_card_le cells))
    rw [hsum_len] at hcyc_le
    dsimp only [B, R, surviving, idxTbl] at hcyc_le hb_le ⊢
    change 18 * cells.length + 9 * (boundaryRecords cells.toFinset).card +
      ((runIndexedExtractionPipeline cells hEdge hVtx).1.map fun C ↦
        match C with
        | [] => 0
        | e₀ :: _ =>
          (traceLoopHash hVtx (buildEndpointIndexHash hVtx (dictStageHash hEdge cells).1).1
            (pointVertex e₀.point) (dictStageHash hEdge cells).1.length
            (pointVertex e₀.point, e₀)).2).sum ≤ 102 * cells.length
    omega

theorem indexedPeakSpace_le_linear {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    (hEdge : EdgeRecord → Fin (hashBucketCount cells))
    (hVtx : RoleVertex → Fin (hashBucketCount cells)) :
    indexedPeakSpace cells hEdge hVtx ≤ 54 * cells.length :=
  (runIndexedExtractionPipeline_correct hnd hEdge hVtx).2.2.2.2.2

/-- **Expected linear time**: for every duplicate-free `cells` and any independent universal hash
families `hEdge` and `hVtx`, `runIndexedExtractionPipeline` executes in expected
$O(n + b) = O(n)$ primitive operations (`≤ 30 * n + 30 * b ≤ 210 * n`). -/
theorem indexedTotalOperations_expected_le_linear {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {cells : List (ℤ × ℤ)} (hnd : cells.Nodup)
    {hEdge : Ω₁ → EdgeRecord → Fin (hashBucketCount cells)}
    {hVtx : Ω₂ → RoleVertex → Fin (hashBucketCount cells)}
    (hunivE : IsUniversalOn (candidateEdgeRecords cells) (hashBucketCount cells) hEdge)
    (hunivV : IsUniversalOn (candidateRoleVertices cells) (hashBucketCount cells) hVtx) :
    expectedNat (fun ω : Ω₁ × Ω₂ ↦ indexedTotalOperations cells (hEdge ω.1) (hVtx ω.2)) ≤
      30 * (cells.length : ℝ) + 30 * ((boundaryRecords cells.toFinset).card : ℝ) ∧
    expectedNat (fun ω : Ω₁ × Ω₂ ↦ indexedTotalOperations cells (hEdge ω.1) (hVtx ω.2)) ≤
      210 * (cells.length : ℝ) := by
  have hΩ₁ := hunivE.nonempty
  have hΩ₂ := hunivV.nonempty
  by_cases hem : cells = []
  · subst hem
    have hzero : (fun ω : Ω₁ × Ω₂ ↦ indexedTotalOperations [] (hEdge ω.1) (hVtx ω.2)) =
        (fun _ ↦ 0) := by
      funext ω; simp [indexedTotalOperations, indexedDictionaryOps, indexedIncidenceOps,
        indexedTraversalOps]
    rw [hzero, expectedNat_const]
    simp
  · have hisEm : cells.isEmpty = false := by
      cases cells with | nil => exact absurd rfl hem | cons _ _ => rfl
    have h1 := dictStageHash_expected_ops_le hnd hem hunivE
    have h2 := buildEndpointIndexHash_expected_ops_le (hEdge := hEdge) hnd hem hΩ₁ hunivV
    have h3 := extractCyclesHash_expected_ops_le hem hunivE hunivV
      (fun ω : Ω₁ × Ω₂ ↦ indexedTraversalOps cells (hEdge ω.1) (hVtx ω.2))
      (fun ω ↦ by
        simp only [indexedTraversalOps, hisEm, Bool.false_eq_true, ↓reduceIte]
        exact (extractCyclesHash_correct_and_bounds hnd hem (hEdge ω.1) (hVtx ω.2)).2.2.2.1)
    have hdict_eq : (fun ω : Ω₁ × Ω₂ ↦ indexedDictionaryOps cells (hEdge ω.1)) =
        (fun ω : Ω₁ × Ω₂ ↦ (dictStageHash (hEdge ω.1) cells).2.1) := by
      funext ω; simp [indexedDictionaryOps, hisEm]
    have hinc_eq : (fun ω : Ω₁ × Ω₂ ↦ indexedIncidenceOps cells (hEdge ω.1) (hVtx ω.2)) =
        (fun ω : Ω₁ × Ω₂ ↦
          (buildEndpointIndexHash (hVtx ω.2) (dictStageHash (hEdge ω.1) cells).1).2.1) := by
      funext ω; simp [indexedIncidenceOps, hisEm]
    have hsum :
        expectedNat (fun ω : Ω₁ × Ω₂ ↦ indexedTotalOperations cells (hEdge ω.1) (hVtx ω.2)) ≤
          30 * (cells.length : ℝ) + 30 * ((boundaryRecords cells.toFinset).card : ℝ) := by
      simp only [indexedTotalOperations]
      rw [expectedNat_add, expectedNat_add, hdict_eq,
        expectedNat_prod_left (fun ω₁ ↦ (dictStageHash (hEdge ω₁) cells).2.1), hinc_eq]
      linarith
    refine ⟨hsum, hsum.trans ?_⟩
    have hb_le : ((boundaryRecords cells.toFinset).card : ℝ) ≤ 6 * (cells.length : ℝ) := by
      exact_mod_cast (card_boundaryRecords_le cells.toFinset).trans
        (Nat.mul_le_mul_left 6 (List.toFinset_card_le cells))
    linarith

/-- Explicit Carter--Wegman universal hash family construction over prime fields for both the
edge dictionary and endpoint incidence index on `cells`. -/
theorem exists_universalHashFamilies (cells : List (ℤ × ℤ)) :
    ∃ (p₁ p₂ : ℕ) (_hp₁ : Nat.Prime p₁) (_hp₂ : Nat.Prime p₂),
      IsUniversalOn (candidateEdgeRecords cells) (hashBucketCount cells)
        (fun ω : CWSeed p₁ ↦ fun e ↦ cwHash p₁ (hashBucketCount cells)
          (hashBucketCount_pos cells) ω (edgeRecordCode e)) ∧
      IsUniversalOn (candidateRoleVertices cells) (hashBucketCount cells)
        (fun ω : CWSeed p₂ ↦ fun v ↦ cwHash p₂ (hashBucketCount cells)
          (hashBucketCount_pos cells) ω (roleVertexCode v)) := by
  obtain ⟨p₁, hp₁, hU₁⟩ := exists_cwHash_isUniversalOn (candidateEdgeRecords cells)
    edgeRecordCode (fun _ _ _ _ h ↦ edgeRecordCode_injective h) (hashBucketCount_pos cells)
  obtain ⟨p₂, hp₂, hU₂⟩ := exists_cwHash_isUniversalOn (candidateRoleVertices cells)
    roleVertexCode (fun _ _ _ _ h ↦ roleVertexCode_injective h) (hashBucketCount_pos cells)
  exact ⟨p₁, p₂, hp₁, hp₂, hU₁, hU₂⟩

/-- **Theorem 8.1 (Indexed extraction correctness and complexity)**: for every duplicate-free list
of selected cells `cells` (`R = cells.toFinset`):
1. Algebraic specification (`runIndexedExtraction R`) and executable hash-table pipeline
   (`runIndexedExtractionPipeline cells hEdge hVtx`) compute `boundaryRecords R` exactly and
   output each boundary cycle in `boundaryCycleDecomposition R` as an ordered duplicate-free
   `IsCycle` edge sequence, in exact 1-to-1 bijection up to cyclic rotation and reversal
   (`CyclicRevEquiv`).
2. For all hash functions `hEdge, hVtx`, simultaneous live space across all active data structures
   is deterministically $O(n)$ (`≤ 54 * cells.length`).
3. There exist explicit computable Carter--Wegman universal hash families (and for any universal
   hash families `hEdge, hVtx`), expected total operations across Stages 1--4 are $O(n + b) = O(n)$
   (`≤ 30 * n + 30 * b ≤ 210 * n`). -/
theorem extractIndexedCycles_terminates_and_exact {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedDictionaryStage cells = boundaryRecords cells.toFinset ∧
    (∀ C ∈ runIndexedExtraction cells.toFinset,
      ∃! c ∈ boundaryCycleDecomposition cells.toFinset,
        CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges) ∧
    (∀ c ∈ boundaryCycleDecomposition cells.toFinset,
      ∃! C ∈ runIndexedExtraction cells.toFinset,
        CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges) ∧
    (runIndexedExtraction cells.toFinset).length =
      (boundaryCycleDecomposition cells.toFinset).length ∧
    (∀ (hEdge : EdgeRecord → Fin (hashBucketCount cells))
        (hVtx : RoleVertex → Fin (hashBucketCount cells)),
      (∀ C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
        C.Nodup ∧ ∃ (w : RoleVertex) (p : (boundaryGraph cells.toFinset).Walk w w),
          p.IsCycle ∧ p.edges = C.map edgeRecordSym2) ∧
      (∀ C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
        ∃! c ∈ boundaryCycleDecomposition cells.toFinset,
          CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges) ∧
      (∀ c ∈ boundaryCycleDecomposition cells.toFinset,
        ∃! C ∈ (runIndexedExtractionPipeline cells hEdge hVtx).1,
          CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges) ∧
      (runIndexedExtractionPipeline cells hEdge hVtx).1.length =
        (boundaryCycleDecomposition cells.toFinset).length ∧
      indexedPeakSpace cells hEdge hVtx ≤ 54 * cells.length) ∧
    ∃ (p₁ p₂ : ℕ) (_ : Nat.Prime p₁) (_ : Nat.Prime p₂),
      let hEdge : CWSeed p₁ → EdgeRecord → Fin (hashBucketCount cells) :=
        fun ω e ↦ cwHash p₁ (hashBucketCount cells) (hashBucketCount_pos cells) ω
          (edgeRecordCode e)
      let hVtx : CWSeed p₂ → RoleVertex → Fin (hashBucketCount cells) :=
        fun ω v ↦ cwHash p₂ (hashBucketCount cells) (hashBucketCount_pos cells) ω
          (roleVertexCode v)
      expectedNat (fun ω : CWSeed p₁ × CWSeed p₂ ↦
          indexedTotalOperations cells (hEdge ω.1) (hVtx ω.2)) ≤
        30 * (cells.length : ℝ) + 30 * ((boundaryRecords cells.toFinset).card : ℝ) ∧
      expectedNat (fun ω : CWSeed p₁ × CWSeed p₂ ↦
          indexedTotalOperations cells (hEdge ω.1) (hVtx ω.2)) ≤
        210 * (cells.length : ℝ) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hU₁, hU₂⟩ := exists_universalHashFamilies cells
  have hexp := indexedTotalOperations_expected_le_linear hnd hU₁ hU₂
  exact ⟨indexedDictionaryStage_eq_boundaryRecords hnd,
    (runIndexedExtraction_bijection_boundaryCycleDecomposition cells.toFinset).1,
    (runIndexedExtraction_bijection_boundaryCycleDecomposition cells.toFinset).2,
    runIndexedExtraction_length_eq cells.toFinset,
    fun hEdge hVtx ↦ (runIndexedExtractionPipeline_correct hnd hEdge hVtx).2,
    p₁, p₂, hp₁, hp₂, hexp.1, hexp.2⟩

end ExecutablePipelineAndTheorem81

end Papers.arxiv_2610_25451

