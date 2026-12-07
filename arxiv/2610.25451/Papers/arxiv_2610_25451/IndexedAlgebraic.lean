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

public import Papers.arxiv_2610_25451.HashExtraction

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Stages 3--4 Specification and Ordered Cycle Bijection

Algebraic specification of Stage 3 (role-qualified endpoint incidence index and unique continuation
edge lookup) and ordered Stage 4 (cycle traversal outputting each traced cycle as an ordered
`List EdgeRecord` forming an `IsCycle` walk in `boundaryGraph R`, in exact bijection modulo cyclic
rotation and reversal `CyclicRevEquiv` with `boundaryCycleDecomposition R`).

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Indexed extraction and complexity"
  (Steps 3--4 and Theorem "Indexed extraction").
-/

public section

namespace Papers.arxiv_2610_25451

section IncidenceIndexAndTraversal

/-- Stage 3 role-qualified endpoint incidence index mapping each role-qualified vertex $w$ to
its incident surviving boundary records. -/
def endpointIncidenceIndex (E : Finset EdgeRecord) (w : RoleVertex) : Finset EdgeRecord :=
  E.filter fun e ↦ w ∈ edgeRecordSym2 e

theorem endpointIncidenceIndex_def (E : Finset EdgeRecord) (w : RoleVertex) :
    endpointIncidenceIndex E w = E.filter fun e ↦ w ∈ edgeRecordSym2 e := by rfl

/-- Single Stage 3 incidence-list insertion of edge `e` at endpoint `u`, incrementing executed
insertions by `1`. -/
def insertEndpointEntry (u : RoleVertex) (e : EdgeRecord)
    (st : (RoleVertex → Finset EdgeRecord) × ℕ) : (RoleVertex → Finset EdgeRecord) × ℕ :=
  (fun w ↦ if w = u then insert e (st.1 w) else st.1 w, st.2 + 1)

/-- Insert surviving edge `e` into the incidence lists of both its point and tail vertices. -/
def insertEdgeIncidence (e : EdgeRecord)
    (st : (RoleVertex → Finset EdgeRecord) × ℕ) : (RoleVertex → Finset EdgeRecord) × ℕ :=
  insertEndpointEntry (pointVertex e.point) e (insertEndpointEntry (tailVertex e.tail) e st)

private lemma insertEdgeIncidence_fst_apply (e : EdgeRecord)
    (st : (RoleVertex → Finset EdgeRecord) × ℕ) (w : RoleVertex) :
    (insertEdgeIncidence e st).1 w =
      if w ∈ edgeRecordSym2 e then insert e (st.1 w) else st.1 w := by
  simp only [insertEdgeIncidence, insertEndpointEntry, mem_edgeRecordSym2_iff]
  by_cases hp : w = pointVertex e.point <;> by_cases ht : w = tailVertex e.tail
  · exfalso; exact pointVertex_ne_tailVertex e.point e.tail (hp.symm.trans ht)
  · simp [hp]
  · simp [ht]
  · simp [hp, ht]

/-- Left-commutativity of `insertEdgeIncidence` for `Multiset.foldr` over surviving edges. -/
theorem insertEdgeIncidence_leftComm : LeftCommutative insertEdgeIncidence :=
  ⟨fun e₁ e₂ st ↦ by
    apply Prod.ext
    · funext w
      simp only [insertEdgeIncidence_fst_apply]
      split_ifs with h1 h2 h2
      · exact Finset.insert_comm e₁ e₂ (st.1 w)
      · rfl
      · rfl
      · rfl
    · simp only [insertEdgeIncidence, insertEndpointEntry]⟩

/-- Stage 3 construction: fold over surviving records `E`, inserting each record into its two
role-qualified endpoint lists and returning `(incidenceTable, executedInsertions)`. -/
def buildEndpointIndex (E : Finset EdgeRecord) : (RoleVertex → Finset EdgeRecord) × ℕ :=
  let _ := insertEdgeIncidence_leftComm
  E.val.foldr insertEdgeIncidence (fun _ ↦ ∅, 0)

theorem buildEndpointIndex_apply (E : Finset EdgeRecord) (w : RoleVertex) :
    (buildEndpointIndex E).1 w = endpointIncidenceIndex E w := by
  induction E using Finset.induction_on with
  | empty => simp [buildEndpointIndex, endpointIncidenceIndex]
  | @insert e E he ih =>
    let _ := insertEdgeIncidence_leftComm
    rw [buildEndpointIndex, Finset.insert_val_of_notMem he, Multiset.foldr_cons,
      insertEdgeIncidence_fst_apply]
    change (if w ∈ edgeRecordSym2 e then insert e ((buildEndpointIndex E).1 w)
      else (buildEndpointIndex E).1 w) = endpointIncidenceIndex (insert e E) w
    rw [ih, endpointIncidenceIndex_def, endpointIncidenceIndex_def]
    ext x
    by_cases hw : w ∈ edgeRecordSym2 e
    · simp only [hw, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
      exact ⟨by rintro (rfl | h); exacts [⟨Or.inl rfl, hw⟩, ⟨Or.inr h.1, h.2⟩],
        by rintro ⟨rfl | h1, h2⟩; exacts [Or.inl rfl, Or.inr ⟨h1, h2⟩]⟩
    · simp only [hw, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩, fun ⟨h1, h2⟩ ↦
        h1.elim (fun heq ↦ absurd (heq ▸ h2) hw) (fun hE ↦ ⟨hE, h2⟩)⟩

theorem buildEndpointIndex_ops (E : Finset EdgeRecord) :
    (buildEndpointIndex E).2 = 2 * E.card := by
  induction E using Finset.induction_on with
  | empty => simp [buildEndpointIndex]
  | @insert e E he ih =>
    let _ := insertEdgeIncidence_leftComm
    rw [buildEndpointIndex, Finset.insert_val_of_notMem he, Multiset.foldr_cons]
    have hstep : ∀ st : (RoleVertex → Finset EdgeRecord) × ℕ,
        (insertEdgeIncidence e st).2 = st.2 + 2 := fun st ↦ by
      simp [insertEdgeIncidence, insertEndpointEntry]
    change (insertEdgeIncidence e (buildEndpointIndex E)).2 = 2 * (insert e E).card
    rw [hstep, ih, Finset.card_insert_of_notMem he]
    omega

/-- Total number of stored entries across all active endpoint incidence lists of `E`. -/
def endpointIndexEntries (E : Finset EdgeRecord) (tbl : RoleVertex → Finset EdgeRecord) : ℕ :=
  ∑ w ∈ activeEndpoints E, (tbl w).card

/-- Double counting proves the Stage 3 incidence table stores exact size `2 * E.card`. -/
theorem endpointIndexEntries_buildEndpointIndex (E : Finset EdgeRecord) :
    endpointIndexEntries E (buildEndpointIndex E).1 = 2 * E.card := by
  classical
  rw [endpointIndexEntries]
  have hsum : ∑ w ∈ activeEndpoints E, ((buildEndpointIndex E).1 w).card =
      ∑ w ∈ activeEndpoints E, ∑ e ∈ E, (if w ∈ edgeRecordSym2 e then 1 else 0) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [buildEndpointIndex_apply, endpointIncidenceIndex_def, Finset.card_filter]
  rw [hsum, Finset.sum_comm]
  have hinner : ∀ e ∈ E,
      (∑ w ∈ activeEndpoints E, if w ∈ edgeRecordSym2 e then 1 else 0) = 2 := by
    intro e he
    have hsub : ({pointVertex e.point, tailVertex e.tail} : Finset RoleVertex) ⊆
        activeEndpoints E := by
      intro w hw
      rw [mem_activeEndpoints_iff]
      exact ⟨e, he, (mem_edgeRecordSym2_iff w e).mpr (by simpa using hw)⟩
    have hflt : (activeEndpoints E).filter (fun w ↦ w ∈ edgeRecordSym2 e) =
        {pointVertex e.point, tailVertex e.tail} := by
      ext w
      rw [Finset.mem_filter, mem_edgeRecordSym2_iff]
      constructor
      · exact fun h ↦ by simpa using h.2
      · intro hw
        exact ⟨hsub hw, by simpa using hw⟩
    rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_pair (pointVertex_ne_tailVertex e.point e.tail)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-- On $E = E_\partial(R)$, `endpointIncidenceIndex` coincides with `boundaryIncidentRecords R`. -/
theorem endpointIncidenceIndex_eq_boundaryIncidentRecords (R : Finset (ℤ × ℤ)) (w : RoleVertex) :
    endpointIncidenceIndex (boundaryRecords R) w = boundaryIncidentRecords R w := by
  ext e
  rw [endpointIncidenceIndex_def, Finset.mem_filter, mem_boundaryIncidentRecords_iff R w]

/-- Every vertex has either `0` or `2` entries in `endpointIncidenceIndex (boundaryRecords R)`. -/
theorem card_endpointIncidenceIndex_zero_or_two (R : Finset (ℤ × ℤ)) (w : RoleVertex) :
    (endpointIncidenceIndex (boundaryRecords R) w).card = 0 ∨
      (endpointIncidenceIndex (boundaryRecords R) w).card = 2 := by
  rw [endpointIncidenceIndex_eq_boundaryIncidentRecords,
    ← boundaryGraph_degree_eq_card_incidentRecords]
  exact boundaryGraph_degree_zero_or_two R w

/-- Query a prebuilt endpoint incidence table `tbl` for the other boundary record at vertex `w`
distinct from `e`. -/
noncomputable def otherIncidentEdgeFromTable (tbl : RoleVertex → Finset EdgeRecord)
    (w : RoleVertex) (e : EdgeRecord) : EdgeRecord := by
  classical
  exact if h : ((tbl w).erase e).Nonempty then h.choose else e

/-- The unique other incident boundary record at vertex `w` distinct from `e`. -/
noncomputable def otherIncidentEdge (R : Finset (ℤ × ℤ)) (w : RoleVertex) (e : EdgeRecord) :
    EdgeRecord :=
  otherIncidentEdgeFromTable (endpointIncidenceIndex (boundaryRecords R)) w e

theorem otherIncidentEdgeFromTable_buildEndpointIndex (R : Finset (ℤ × ℤ)) (w : RoleVertex)
    (e : EdgeRecord) :
    otherIncidentEdgeFromTable (buildEndpointIndex (boundaryRecords R)).1 w e =
      otherIncidentEdge R w e := by
  have hfun : (buildEndpointIndex (boundaryRecords R)).1 =
      endpointIncidenceIndex (boundaryRecords R) :=
    funext (buildEndpointIndex_apply (boundaryRecords R))
  exact congrArg (fun tbl ↦ otherIncidentEdgeFromTable tbl w e) hfun

/-- At any boundary vertex `w` incident to `e ∈ boundaryRecords R`, `otherIncidentEdge R w e` is
the unique other boundary record incident to `w`. -/
theorem otherIncidentEdge_spec {R : Finset (ℤ × ℤ)} {w : RoleVertex} {e : EdgeRecord}
    (he : e ∈ boundaryRecords R) (hw : w ∈ edgeRecordSym2 e) :
    otherIncidentEdge R w e ∈ boundaryRecords R ∧
    w ∈ edgeRecordSym2 (otherIncidentEdge R w e) ∧
    otherIncidentEdge R w e ≠ e ∧
    ∀ e' ∈ boundaryRecords R, w ∈ edgeRecordSym2 e' → e' ≠ e →
      e' = otherIncidentEdge R w e := by
  classical
  have hmem_idx : e ∈ endpointIncidenceIndex (boundaryRecords R) w := by
    rw [endpointIncidenceIndex_def, Finset.mem_filter]; exact ⟨he, hw⟩
  have hcard2 : (endpointIncidenceIndex (boundaryRecords R) w).card = 2 := by
    rcases card_endpointIncidenceIndex_zero_or_two R w with h0 | h2
    · exact absurd h0 (Finset.card_ne_zero.mpr ⟨e, hmem_idx⟩)
    · exact h2
  have herase_card : ((endpointIncidenceIndex (boundaryRecords R) w).erase e).card = 1 := by
    rw [Finset.card_erase_of_mem hmem_idx, hcard2]
  have hne : ((endpointIncidenceIndex (boundaryRecords R) w).erase e).Nonempty :=
    Finset.card_pos.mp (by omega)
  simp only [otherIncidentEdge, otherIncidentEdgeFromTable, hne, ↓reduceDIte]
  have hch_mem : hne.choose ∈ endpointIncidenceIndex (boundaryRecords R) w :=
    (Finset.mem_erase.mp hne.choose_spec).2
  have hch_ne : hne.choose ≠ e := (Finset.mem_erase.mp hne.choose_spec).1
  have hch_filt := Finset.mem_filter.mp hch_mem
  refine ⟨hch_filt.1, hch_filt.2, hch_ne, fun e' he' hw' hne' ↦ ?_⟩
  rw [Finset.card_eq_one] at herase_card
  obtain ⟨u, hu⟩ := herase_card
  have h1 : hne.choose ∈ ({u} : Finset EdgeRecord) := hu ▸ hne.choose_spec
  have h2 : e' ∈ ({u} : Finset EdgeRecord) := by
    rw [← hu, Finset.mem_erase, endpointIncidenceIndex_def, Finset.mem_filter]
    exact ⟨hne', he', hw'⟩
  rw [Finset.mem_singleton] at h1 h2
  exact h2.trans h1.symm

/-- Single directed boundary step querying a prebuilt endpoint table `tbl`. -/
noncomputable def stepBoundaryEdgeFromTable (tbl : RoleVertex → Finset EdgeRecord)
    (w : RoleVertex) (e : EdgeRecord) : RoleVertex × EdgeRecord :=
  let w' := otherEndpoint e w
  (w', otherIncidentEdgeFromTable tbl w' e)

/-- Single directed boundary step in Stage 4: advance across edge `e` from vertex `w` to
`w' = otherEndpoint e w`, then select `otherIncidentEdge R w' e`. -/
noncomputable def stepBoundaryEdge (R : Finset (ℤ × ℤ)) (w : RoleVertex) (e : EdgeRecord) :
    RoleVertex × EdgeRecord :=
  stepBoundaryEdgeFromTable (endpointIncidenceIndex (boundaryRecords R)) w e

theorem stepBoundaryEdge_fst (R : Finset (ℤ × ℤ)) (w : RoleVertex) (e : EdgeRecord) :
    (stepBoundaryEdge R w e).1 = otherEndpoint e w := by rfl

theorem stepBoundaryEdge_snd (R : Finset (ℤ × ℤ)) (w : RoleVertex) (e : EdgeRecord) :
    (stepBoundaryEdge R w e).2 = otherIncidentEdge R (otherEndpoint e w) e := by rfl

theorem stepBoundaryEdgeFromTable_buildEndpointIndex (R : Finset (ℤ × ℤ)) (w : RoleVertex)
    (e : EdgeRecord) :
    stepBoundaryEdgeFromTable (buildEndpointIndex (boundaryRecords R)).1 w e =
      stepBoundaryEdge R w e := by
  exact congrArg (fun x ↦ (otherEndpoint e w, x))
    (otherIncidentEdgeFromTable_buildEndpointIndex R (otherEndpoint e w) e)

/-- Relationship between `stepBoundaryEdge` and `ProbabilityTheory.bdryNext` on dual boundary
edges. -/
theorem stepBoundaryEdge_eq_bdryNext_or_bdryPrev {R : Finset (ℤ × ℤ)}
    {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) :
    stepBoundaryEdge R (roleVertexToHexVertexEquiv.symm d.1) (hexDirEdgeToBoundaryRecord d) =
      (roleVertexToHexVertexEquiv.symm
          (ProbabilityTheory.bdryNext (R.image staggeredToTri) d).1,
        hexDirEdgeToBoundaryRecord
          (ProbabilityTheory.bdryNext (R.image staggeredToTri) d)) := by
  set D := R.image staggeredToTri
  set e := hexDirEdgeToBoundaryRecord d
  have heR : e ∈ boundaryRecords R := hexDirEdgeToBoundaryRecord_mem_boundaryRecords hd
  have hsym := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd
  have hw0 : roleVertexToHexVertexEquiv.symm d.1 ∈ edgeRecordSym2 e := by
    rw [hsym]; exact Sym2.mem_mk_left _ _
  have hw1 : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ∈
      edgeRecordSym2 e := by
    rw [hsym]; exact Sym2.mem_mk_right _ _
  have hw_ne : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ≠
      roleVertexToHexVertexEquiv.symm d.1 := by
    intro heq
    have h1 := roleVertexToHexVertexEquiv.symm.injective heq
    rw [ProbabilityTheory.hexTarget_def] at h1
    exact ProbabilityTheory.hexGraph.loopless.irrefl d.1 ⟨d.2, h1⟩
  have hother_w : otherEndpoint e (roleVertexToHexVertexEquiv.symm d.1) =
      roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) := by
    obtain ⟨_, hseq⟩ := otherEndpoint_mem_edgeRecordSym2 hw0
    rw [hsym, Sym2.eq_iff] at hseq
    rcases hseq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 hw_ne.symm
  set d' := ProbabilityTheory.bdryNext D d
  have hd' : d' ∈ ProbabilityTheory.bdryEdges D := ProbabilityTheory.bdryNext_mem hd
  have he'R : hexDirEdgeToBoundaryRecord d' ∈ boundaryRecords R :=
    hexDirEdgeToBoundaryRecord_mem_boundaryRecords hd'
  have hsym' := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd'
  have hw1' : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ∈
      edgeRecordSym2 (hexDirEdgeToBoundaryRecord d') := by
    rw [hsym', ← ProbabilityTheory.bdryNext_source D d]
    exact Sym2.mem_mk_left _ _
  have he'_ne : hexDirEdgeToBoundaryRecord d' ≠ e := by
    intro heq
    have hbij : (boundaryRecordEquivBdryEdges R).symm ⟨d', hd'⟩ =
        (boundaryRecordEquivBdryEdges R).symm ⟨d, hd⟩ := Subtype.ext (by simp [e, heq])
    have hd_eq : d' = d :=
      congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).symm.injective hbij)
    have hsrc : (ProbabilityTheory.bdryNext D d).1 = d.1 := congrArg Prod.fst hd_eq
    rw [ProbabilityTheory.bdryNext_source] at hsrc
    exact hw_ne (congrArg roleVertexToHexVertexEquiv.symm hsrc)
  obtain ⟨_, _, _, huniq⟩ := otherIncidentEdge_spec heR hw1
  have h2 := huniq (hexDirEdgeToBoundaryRecord d') he'R hw1' he'_ne
  rw [← ProbabilityTheory.bdryNext_source D d] at h2
  rw [stepBoundaryEdge]
  dsimp only [stepBoundaryEdgeFromTable]
  rw [hother_w, ← ProbabilityTheory.bdryNext_source D d]
  exact Prod.ext rfl h2.symm

/-- Iterating `stepBoundaryEdge` for `k` steps starting at `d` follows `(bdryNext D)^[k] d`. -/
theorem stepBoundaryEdge_iterate {R : Finset (ℤ × ℤ)} {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) (k : ℕ) :
    (fun p : RoleVertex × EdgeRecord ↦ stepBoundaryEdge R p.1 p.2)^[k]
        (roleVertexToHexVertexEquiv.symm d.1, hexDirEdgeToBoundaryRecord d) =
      (roleVertexToHexVertexEquiv.symm
          ((ProbabilityTheory.bdryNext (R.image staggeredToTri))^[k] d).1,
        hexDirEdgeToBoundaryRecord
          ((ProbabilityTheory.bdryNext (R.image staggeredToTri))^[k] d)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact stepBoundaryEdge_eq_bdryNext_or_bdryPrev (ProbabilityTheory.bdryNext_iterate_mem hd k)

/-- Instrumented Stage 4 cycle trace querying prebuilt endpoint table `tbl`, returning
`(tracedCycleEdges, executedStepCount)` as an ordered `List EdgeRecord` around the cycle. -/
noncomputable def traceLoopWithTable (tbl : RoleVertex → Finset EdgeRecord) (w₀ : RoleVertex) :
    ℕ → RoleVertex × EdgeRecord → List EdgeRecord × ℕ
  | 0, _ => ([], 0)
  | fuel + 1, (w, e) =>
    let next := stepBoundaryEdgeFromTable tbl w e
    if next.1 = w₀ then ([e], 1)
    else
      let rest := traceLoopWithTable tbl w₀ fuel next
      (e :: rest.1, rest.2 + 1)

/-- Auxiliary loop tracing an ordered Stage 4 boundary cycle starting from `(w₀, e₀)` via
repeated `stepBoundaryEdge` steps until the starting vertex `w₀` is reached again. -/
noncomputable def traceLoopAux (R : Finset (ℤ × ℤ)) (w₀ : RoleVertex) (fuel : ℕ)
    (p : RoleVertex × EdgeRecord) : List EdgeRecord :=
  (traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R)) w₀ fuel p).1

theorem traceLoopAux_zero (R : Finset (ℤ × ℤ)) (w₀ : RoleVertex) (p : RoleVertex × EdgeRecord) :
    traceLoopAux R w₀ 0 p = [] := by rfl

theorem traceLoopAux_succ (R : Finset (ℤ × ℤ)) (w₀ : RoleVertex) (fuel : ℕ)
    (w : RoleVertex) (e : EdgeRecord) :
    traceLoopAux R w₀ (fuel + 1) (w, e) =
      let next := stepBoundaryEdge R w e
      if next.1 = w₀ then [e] else e :: traceLoopAux R w₀ fuel next := by
  dsimp only [traceLoopAux, traceLoopWithTable, stepBoundaryEdge]
  split_ifs <;> rfl

/-- Ordered sequence of surviving edge records traversed by one Stage 4 cycle trace from `e₀` by
iterating `stepBoundaryEdge` from `(pointVertex e₀.point, e₀)` until returning to
`pointVertex e₀.point`. -/
noncomputable def traceIndexedCycle (R : Finset (ℤ × ℤ)) (e₀ : EdgeRecord) : List EdgeRecord := by
  classical
  exact if e₀ ∈ boundaryRecords R then
    traceLoopAux R (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀)
  else
    []

/-- Surviving edge-record set of the ordered Stage 4 cycle trace from `e₀`. -/
noncomputable def traceIndexedCycleEdges (R : Finset (ℤ × ℤ)) (e₀ : EdgeRecord) :
    Finset EdgeRecord :=
  (traceIndexedCycle R e₀).toFinset

theorem traceIndexedCycleEdges_def (R : Finset (ℤ × ℤ)) (e₀ : EdgeRecord) :
    traceIndexedCycleEdges R e₀ = (traceIndexedCycle R e₀).toFinset := by rfl

private lemma stepBoundaryEdge_eq_bdryPrev_rev {R : Finset (ℤ × ℤ)}
    {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) :
    stepBoundaryEdge R
        (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d))
        (hexDirEdgeToBoundaryRecord d) =
      (roleVertexToHexVertexEquiv.symm
          (ProbabilityTheory.hexTarget
            (ProbabilityTheory.bdryPrev (R.image staggeredToTri) d)),
        hexDirEdgeToBoundaryRecord
          (ProbabilityTheory.bdryPrev (R.image staggeredToTri) d)) := by
  set D := R.image staggeredToTri
  set e := hexDirEdgeToBoundaryRecord d
  have heR : e ∈ boundaryRecords R := hexDirEdgeToBoundaryRecord_mem_boundaryRecords hd
  have hsym := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd
  have hw_tgt : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ∈
      edgeRecordSym2 e := by
    rw [hsym]; exact Sym2.mem_mk_right _ _
  have hw_src : roleVertexToHexVertexEquiv.symm d.1 ∈ edgeRecordSym2 e := by
    rw [hsym]; exact Sym2.mem_mk_left _ _
  have hw_ne : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ≠
      roleVertexToHexVertexEquiv.symm d.1 := by
    intro heq
    have h1 := roleVertexToHexVertexEquiv.symm.injective heq
    rw [ProbabilityTheory.hexTarget_def] at h1
    exact ProbabilityTheory.hexGraph.loopless.irrefl d.1 ⟨d.2, h1⟩
  have hother_w : otherEndpoint e
      (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d)) =
      roleVertexToHexVertexEquiv.symm d.1 := by
    obtain ⟨_, hseq⟩ := otherEndpoint_mem_edgeRecordSym2 hw_tgt
    rw [hsym, Sym2.eq_iff] at hseq
    rcases hseq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hw_ne
    · exact h2
  set d' := ProbabilityTheory.bdryPrev D d
  have hd' : d' ∈ ProbabilityTheory.bdryEdges D := ProbabilityTheory.bdryPrev_mem hd
  have he'R : hexDirEdgeToBoundaryRecord d' ∈ boundaryRecords R :=
    hexDirEdgeToBoundaryRecord_mem_boundaryRecords hd'
  have hsym' := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd'
  have hnext_d' : ProbabilityTheory.bdryNext D d' = d :=
    ProbabilityTheory.bdryNext_bdryPrev hd
  have htgt_d' : ProbabilityTheory.hexTarget d' = d.1 := by
    rw [← ProbabilityTheory.bdryNext_source D d', hnext_d']
  have hw_src' : roleVertexToHexVertexEquiv.symm d.1 ∈
      edgeRecordSym2 (hexDirEdgeToBoundaryRecord d') := by
    rw [hsym', ← htgt_d']
    exact Sym2.mem_mk_right _ _
  have he'_ne : hexDirEdgeToBoundaryRecord d' ≠ e := by
    intro heq
    have hbij : (boundaryRecordEquivBdryEdges R).symm ⟨d', hd'⟩ =
        (boundaryRecordEquivBdryEdges R).symm ⟨d, hd⟩ := Subtype.ext (by simp [e, heq])
    have hd_eq : d' = d :=
      congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).symm.injective hbij)
    have hsrc : d'.1 = d.1 := congrArg Prod.fst hd_eq
    rw [← htgt_d'] at hsrc
    exact ProbabilityTheory.hexGraph.loopless.irrefl d'.1
      ⟨d'.2, by rw [← ProbabilityTheory.hexTarget_def]; exact hsrc.symm⟩
  obtain ⟨_, _, _, huniq⟩ := otherIncidentEdge_spec heR hw_src
  have h2 := huniq (hexDirEdgeToBoundaryRecord d') he'R hw_src' he'_ne
  rw [stepBoundaryEdge]
  dsimp only [stepBoundaryEdgeFromTable]
  rw [hother_w]
  refine Prod.ext ?_ h2.symm
  rw [htgt_d']

/-- Ordered list of `EdgeRecord`s traversed along the dual boundary orbit of `d` in `D`. -/
noncomputable def bdryOrbitList (D : Finset (ℤ × ℤ))
    (d : ProbabilityTheory.HexDirEdge) : List EdgeRecord :=
  (List.range (ProbabilityTheory.bdryOrbitLen D d)).map fun j ↦
    hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[j] d)

private lemma bdryOrbitLen_eq_card {D : Finset (ℤ × ℤ)} {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges D) :
    ProbabilityTheory.bdryOrbitLen D d = (bdryOrbitFinset D d).card := by
  rw [bdryOrbitFinset_def, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact ProbabilityTheory.bdryOrbit_injOn hd hi hj heq

private lemma bdryNext_iterate_mod {D : Finset (ℤ × ℤ)} {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges D) (n : ℕ) :
    (ProbabilityTheory.bdryNext D)^[n] d =
      (ProbabilityTheory.bdryNext D)^[n % ProbabilityTheory.bdryOrbitLen D d] d := by
  set N := ProbabilityTheory.bdryOrbitLen D d
  have hcyc : (ProbabilityTheory.bdryNext D)^[N] d = d :=
    (ProbabilityTheory.bdryOrbitLen_spec hd).2.1
  have hmul : ∀ q : ℕ, (ProbabilityTheory.bdryNext D)^[N * q] d = d := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hcyc]
  conv_lhs => rw [← Nat.div_add_mod n N]
  rw [add_comm, Function.iterate_add_apply, hmul]

private lemma bdryOrbitList_toFinset {D : Finset (ℤ × ℤ)} (d : ProbabilityTheory.HexDirEdge) :
    (bdryOrbitList D d).toFinset = (bdryOrbitFinset D d).image hexDirEdgeToBoundaryRecord := by
  ext e
  simp [bdryOrbitList, bdryOrbitFinset_def]

private lemma bdryOrbitList_nodup {R : Finset (ℤ × ℤ)} {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) :
    (bdryOrbitList (R.image staggeredToTri) d).Nodup := by
  rw [bdryOrbitList, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have hi' := ProbabilityTheory.bdryNext_iterate_mem hd i
  have hj' := ProbabilityTheory.bdryNext_iterate_mem hd j
  have hbij : (boundaryRecordEquivBdryEdges R).symm
      ⟨(ProbabilityTheory.bdryNext (R.image staggeredToTri))^[i] d, hi'⟩ =
      (boundaryRecordEquivBdryEdges R).symm
        ⟨(ProbabilityTheory.bdryNext (R.image staggeredToTri))^[j] d, hj'⟩ :=
    Subtype.ext (by simp [heq])
  have hdeq : (ProbabilityTheory.bdryNext (R.image staggeredToTri))^[i] d =
      (ProbabilityTheory.bdryNext (R.image staggeredToTri))^[j] d :=
    congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).symm.injective hbij)
  exact ProbabilityTheory.bdryOrbit_injOn hd hi hj hdeq

private lemma bdryOrbitList_iterate_eq_rotate {D : Finset (ℤ × ℤ)}
    {d : ProbabilityTheory.HexDirEdge} (hd : d ∈ ProbabilityTheory.bdryEdges D) (k : ℕ) :
    bdryOrbitList D ((ProbabilityTheory.bdryNext D)^[k] d) = (bdryOrbitList D d).rotate k := by
  let N := ProbabilityTheory.bdryOrbitLen D d
  have hdk_orb : (ProbabilityTheory.bdryNext D)^[k] d ∈ bdryOrbitFinset D d := by
    rw [bdryNext_iterate_mod hd k, mem_bdryOrbitFinset_iff]
    exact ⟨k % N, Nat.mod_lt _ (ProbabilityTheory.bdryOrbitLen_spec hd).1, rfl⟩
  have hdk_mem : (ProbabilityTheory.bdryNext D)^[k] d ∈ ProbabilityTheory.bdryEdges D :=
    ProbabilityTheory.bdryNext_iterate_mem hd k
  have hlen : ProbabilityTheory.bdryOrbitLen D ((ProbabilityTheory.bdryNext D)^[k] d) = N := by
    rw [bdryOrbitLen_eq_card hdk_mem, bdryOrbitFinset_eq_of_mem hd hdk_orb,
      ← bdryOrbitLen_eq_card hd]
  refine List.ext_getElem (by simp [bdryOrbitList, hlen]; rfl) fun j hj1 hj2 ↦ ?_
  have hjN : j < N := by simpa [bdryOrbitList, hlen] using hj1
  simp only [bdryOrbitList, List.getElem_rotate, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  congr 1
  rw [← Function.iterate_add_apply, bdryNext_iterate_mod hd (j + k)]

private lemma traceLoopWithTable_fuel_ge {R : Finset (ℤ × ℤ)} {d₀ : ProbabilityTheory.HexDirEdge}
    (hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri))
    {k : ℕ} (hk : ProbabilityTheory.bdryOrbitLen (R.image staggeredToTri) d₀ ≤ k) :
    let D := R.image staggeredToTri
    traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
        (roleVertexToHexVertexEquiv.symm d₀.1) k
        (roleVertexToHexVertexEquiv.symm d₀.1, hexDirEdgeToBoundaryRecord d₀) =
      (bdryOrbitList D d₀, ProbabilityTheory.bdryOrbitLen D d₀) := by
  intro D
  set N := ProbabilityTheory.bdryOrbitLen D d₀
  have hNpos : 0 < N := (ProbabilityTheory.bdryOrbitLen_spec hd₀).1
  have hres : ∀ f : ℕ, ∀ m < N, N - m ≤ f →
      traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
          (roleVertexToHexVertexEquiv.symm d₀.1) f
          (roleVertexToHexVertexEquiv.symm ((ProbabilityTheory.bdryNext D)^[m] d₀).1,
            hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[m] d₀)) =
        (((List.range (N - m)).map fun j ↦
            hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[m + j] d₀)),
          N - m) := by
    intro f
    induction f with
    | zero => intro m hm hle; omega
    | succ f ihf =>
      intro m hm hle
      dsimp only [traceLoopWithTable]
      have hdm : (ProbabilityTheory.bdryNext D)^[m] d₀ ∈ ProbabilityTheory.bdryEdges D :=
        ProbabilityTheory.bdryNext_iterate_mem hd₀ m
      rw [show stepBoundaryEdgeFromTable (endpointIncidenceIndex (boundaryRecords R))
            (roleVertexToHexVertexEquiv.symm ((ProbabilityTheory.bdryNext D)^[m] d₀).1)
            (hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[m] d₀)) =
          stepBoundaryEdge R
            (roleVertexToHexVertexEquiv.symm ((ProbabilityTheory.bdryNext D)^[m] d₀).1)
            (hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[m] d₀)) from rfl,
        stepBoundaryEdge_eq_bdryNext_or_bdryPrev hdm]
      have hstep : ProbabilityTheory.bdryNext D ((ProbabilityTheory.bdryNext D)^[m] d₀) =
          (ProbabilityTheory.bdryNext D)^[m + 1] d₀ :=
        (Function.iterate_succ_apply' (ProbabilityTheory.bdryNext D) m d₀).symm
      rw [hstep]
      by_cases hm1 : m + 1 = N
      · have hend : ((ProbabilityTheory.bdryNext D)^[N] d₀).1 = d₀.1 := by
          rw [(ProbabilityTheory.bdryOrbitLen_spec hd₀).2.1]
        rw [hm1, hend]
        simp only [↓reduceIte, Prod.mk.injEq]
        have hsub : N - m = 1 := by omega
        rw [hsub]
        simp
      · have hm1_lt : m + 1 < N := by omega
        have hne : roleVertexToHexVertexEquiv.symm
            ((ProbabilityTheory.bdryNext D)^[m + 1] d₀).1 ≠
            roleVertexToHexVertexEquiv.symm d₀.1 := by
          intro heq
          have hsrc := roleVertexToHexVertexEquiv.symm.injective heq
          have hdir := ProbabilityTheory.bdryEdges_source_inj
            (ProbabilityTheory.bdryNext_iterate_mem hd₀ (m + 1)) hd₀ hsrc
          have heq_idx : m + 1 = 0 := ProbabilityTheory.bdryOrbit_injOn hd₀
            hm1_lt (Set.mem_Iio.mpr hNpos) (by simpa using hdir)
          omega
        simp only [hne, ↓reduceIte]
        rw [ihf (m + 1) hm1_lt (by omega)]
        refine Prod.ext ?_ (by omega)
        obtain ⟨t, ht⟩ : ∃ t, N - m = t + 1 := ⟨N - m - 1, by omega⟩
        have ht' : N - (m + 1) = t := by omega
        rw [ht, ht', List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        rw [show m + 1 + j = m + (j + 1) by omega]
  have hfin := hres k 0 hNpos (by omega)
  simpa [bdryOrbitList] using hfin

private lemma traceLoopWithTable_fuel_ge_rev {R : Finset (ℤ × ℤ)}
    {d₀ : ProbabilityTheory.HexDirEdge}
    (hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri))
    {k : ℕ} (hk : ProbabilityTheory.bdryOrbitLen (R.image staggeredToTri) d₀ ≤ k) :
    let D := R.image staggeredToTri
    traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
        (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀)) k
        (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀),
          hexDirEdgeToBoundaryRecord d₀) =
      ((bdryOrbitList D (ProbabilityTheory.bdryNext D d₀)).reverse,
        ProbabilityTheory.bdryOrbitLen D d₀) := by
  intro D
  set N := ProbabilityTheory.bdryOrbitLen D d₀
  have hNpos : 0 < N := (ProbabilityTheory.bdryOrbitLen_spec hd₀).1
  have hNcyc : (ProbabilityTheory.bdryNext D)^[N] d₀ = d₀ :=
    (ProbabilityTheory.bdryOrbitLen_spec hd₀).2.1
  have hprev_mem : ∀ j : ℕ,
      (ProbabilityTheory.bdryPrev D)^[j] d₀ ∈ ProbabilityTheory.bdryEdges D := by
    intro j
    induction j with
    | zero => exact hd₀
    | succ j ih => rw [Function.iterate_succ_apply']; exact ProbabilityTheory.bdryPrev_mem ih
  have hprev_next : ∀ j ≤ N,
      (ProbabilityTheory.bdryPrev D)^[j] d₀ = (ProbabilityTheory.bdryNext D)^[N - j] d₀ := by
    intro j hj
    induction j with
    | zero => simp [hNcyc]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
      have hsucc : N - j = (N - (j + 1)) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply', ProbabilityTheory.bdryPrev_bdryNext
        (ProbabilityTheory.bdryNext_iterate_mem hd₀ (N - (j + 1)))]
  have hres : ∀ f : ℕ, ∀ m < N, N - m ≤ f →
      traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
          (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀)) f
          (roleVertexToHexVertexEquiv.symm
              (ProbabilityTheory.hexTarget ((ProbabilityTheory.bdryPrev D)^[m] d₀)),
            hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryPrev D)^[m] d₀)) =
        (((List.range (N - m)).map fun j ↦
            hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryPrev D)^[m + j] d₀)),
          N - m) := by
    intro f
    induction f with
    | zero => intro m hm hle; omega
    | succ f ihf =>
      intro m hm hle
      dsimp only [traceLoopWithTable]
      rw [show stepBoundaryEdgeFromTable (endpointIncidenceIndex (boundaryRecords R))
            (roleVertexToHexVertexEquiv.symm
              (ProbabilityTheory.hexTarget ((ProbabilityTheory.bdryPrev D)^[m] d₀)))
            (hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryPrev D)^[m] d₀)) =
          stepBoundaryEdge R
            (roleVertexToHexVertexEquiv.symm
              (ProbabilityTheory.hexTarget ((ProbabilityTheory.bdryPrev D)^[m] d₀)))
            (hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryPrev D)^[m] d₀)) from rfl,
        stepBoundaryEdge_eq_bdryPrev_rev (hprev_mem m)]
      have hstep : ProbabilityTheory.bdryPrev D ((ProbabilityTheory.bdryPrev D)^[m] d₀) =
          (ProbabilityTheory.bdryPrev D)^[m + 1] d₀ :=
        (Function.iterate_succ_apply' (ProbabilityTheory.bdryPrev D) m d₀).symm
      rw [hstep]
      by_cases hm1 : m + 1 = N
      · have hprevN : (ProbabilityTheory.bdryPrev D)^[N] d₀ = d₀ := by
          simpa using hprev_next N le_rfl
        rw [hm1, hprevN]
        simp only [↓reduceIte, Prod.mk.injEq]
        have hsub : N - m = 1 := by omega
        rw [hsub]
        simp
      · have hm1_lt : m + 1 < N := by omega
        have hne : roleVertexToHexVertexEquiv.symm
            (ProbabilityTheory.hexTarget ((ProbabilityTheory.bdryPrev D)^[m + 1] d₀)) ≠
            roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀) := by
          intro heq
          have htgt := roleVertexToHexVertexEquiv.symm.injective heq
          have hdm1 := hprev_mem (m + 1)
          have hnext_eq :
              (ProbabilityTheory.bdryNext D ((ProbabilityTheory.bdryPrev D)^[m + 1] d₀)).1 =
                (ProbabilityTheory.bdryNext D d₀).1 := by
            rw [ProbabilityTheory.bdryNext_source, ProbabilityTheory.bdryNext_source, htgt]
          have hdir := ProbabilityTheory.bdryEdges_source_inj
            (ProbabilityTheory.bdryNext_mem hdm1) (ProbabilityTheory.bdryNext_mem hd₀) hnext_eq
          have hdir' : (ProbabilityTheory.bdryPrev D)^[m + 1] d₀ = d₀ := by
            have h1 := congrArg (ProbabilityTheory.bdryPrev D) hdir
            rwa [ProbabilityTheory.bdryPrev_bdryNext hdm1,
              ProbabilityTheory.bdryPrev_bdryNext hd₀] at h1
          rw [hprev_next (m + 1) (le_of_lt hm1_lt)] at hdir'
          have h0 := (ProbabilityTheory.bdryOrbitLen_spec hd₀).1
          have heq_idx : N - (m + 1) = 0 := ProbabilityTheory.bdryOrbit_injOn hd₀
            (by omega : N - (m + 1) < N) (Set.mem_Iio.mpr h0) (by simpa using hdir')
          omega
        simp only [hne, ↓reduceIte]
        rw [ihf (m + 1) hm1_lt (by omega)]
        refine Prod.ext ?_ (by omega)
        obtain ⟨t, ht⟩ : ∃ t, N - m = t + 1 := ⟨N - m - 1, by omega⟩
        have ht' : N - (m + 1) = t := by omega
        rw [ht, ht', List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        rw [show m + 1 + j = m + (j + 1) by omega]
  have hfin := hres k 0 hNpos (by omega)
  simp only [Function.iterate_zero_apply, Nat.sub_zero, Nat.zero_add] at hfin
  rw [hfin]
  refine Prod.ext ?_ rfl
  have hd1_orb : ProbabilityTheory.bdryNext D d₀ ∈ bdryOrbitFinset D d₀ :=
    bdryNext_mem_bdryOrbitFinset hd₀ (mem_bdryOrbitFinset_self hd₀)
  have hd1_mem : ProbabilityTheory.bdryNext D d₀ ∈ ProbabilityTheory.bdryEdges D :=
    ProbabilityTheory.bdryNext_mem hd₀
  have hN1 : ProbabilityTheory.bdryOrbitLen D (ProbabilityTheory.bdryNext D d₀) = N := by
    rw [bdryOrbitLen_eq_card hd1_mem, bdryOrbitFinset_eq_of_mem hd₀ hd1_orb,
      ← bdryOrbitLen_eq_card hd₀]
  refine List.ext_getElem (by simp [bdryOrbitList, hN1]) fun j hj1 hj2 ↦ ?_
  have hjN : j < N := by simpa using hj1
  rw [List.getElem_reverse]
  simp only [bdryOrbitList, List.length_map, List.length_range, hN1, List.getElem_map,
    List.getElem_range]
  rw [hprev_next j (le_of_lt hjN), ← Function.iterate_succ_apply (ProbabilityTheory.bdryNext D)]
  congr 2
  omega

private lemma traceLoopWithTable_point_eq {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    let D := R.image staggeredToTri
    let d₀ := boundaryRecordToHexDirEdge R e₀
    traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
        (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀) =
      (bdryOrbitList D d₀, ProbabilityTheory.bdryOrbitLen D d₀) ∨
    traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
        (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀) =
      ((bdryOrbitList D (ProbabilityTheory.bdryNext D d₀)).reverse,
        ProbabilityTheory.bdryOrbitLen D d₀) := by
  classical
  set D := R.image staggeredToTri
  set d₀ := boundaryRecordToHexDirEdge R e₀
  have hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges D := boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  have hsub : bdryOrbitFinset D d₀ ⊆ ProbabilityTheory.bdryEdges D :=
    bdryOrbitFinset_subset_bdryEdges hd₀
  have hcard_le : ProbabilityTheory.bdryOrbitLen D d₀ ≤ (boundaryRecords R).card := by
    rw [bdryOrbitLen_eq_card hd₀]
    calc (bdryOrbitFinset D d₀).card ≤ (ProbabilityTheory.bdryEdges D).card :=
          Finset.card_le_card hsub
      _ = (boundaryRecords R).card := (Fintype.card_coe _ ▸ Fintype.card_coe _ ▸
          Fintype.card_congr (boundaryRecordEquivBdryEdges R).symm)
  have he₀_eq : hexDirEdgeToBoundaryRecord d₀ = e₀ := by
    have h := congrArg Subtype.val
      (Equiv.symm_apply_apply (boundaryRecordEquivBdryEdges R) ⟨e₀, he₀⟩)
    simpa only [boundaryRecordEquivBdryEdges_symm_apply, boundaryRecordEquivBdryEdges_apply] using h
  have hsym := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd₀
  rw [he₀_eq] at hsym
  have hpt : pointVertex e₀.point = roleVertexToHexVertexEquiv.symm d₀.1 ∨
      pointVertex e₀.point = roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀) := by
    have hmem : pointVertex e₀.point ∈ edgeRecordSym2 e₀ := by simp
    rw [hsym, Sym2.mem_iff] at hmem
    exact hmem
  rcases hpt with hp | hp
  · left; rw [hp, ← he₀_eq]; exact traceLoopWithTable_fuel_ge hd₀ hcard_le
  · right; rw [hp, ← he₀_eq]; exact traceLoopWithTable_fuel_ge_rev hd₀ hcard_le

theorem traceIndexedCycle_cyclicRevEquiv_orbitList {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    CyclicRevEquiv (traceIndexedCycle R e₀)
      (bdryOrbitList (R.image staggeredToTri) (boundaryRecordToHexDirEdge R e₀)) := by
  classical
  let D := R.image staggeredToTri
  let d₀ := boundaryRecordToHexDirEdge R e₀
  have hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges D := boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  rcases traceLoopWithTable_point_eq he₀ with h | h
  · have hcyc : traceIndexedCycle R e₀ = bdryOrbitList D d₀ := by
      simp only [traceIndexedCycle, he₀, ↓reduceIte, traceLoopAux, h]; rfl
    rw [hcyc]
    exact CyclicRevEquiv.refl _
  · have hcyc : traceIndexedCycle R e₀ =
        (bdryOrbitList D (ProbabilityTheory.bdryNext D d₀)).reverse := by
      simp only [traceIndexedCycle, he₀, ↓reduceIte, traceLoopAux, h]; rfl
    rw [hcyc]
    refine Or.inr ?_
    rw [List.reverse_reverse, ← Function.iterate_one (ProbabilityTheory.bdryNext D),
      bdryOrbitList_iterate_eq_rotate hd₀ 1]
    exact List.IsRotated.forall _ 1

theorem traceIndexedCycleEdges_eq_orbit {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    traceIndexedCycleEdges R e₀ =
      (bdryOrbitFinset (R.image staggeredToTri) (boundaryRecordToHexDirEdge R e₀)).image
        hexDirEdgeToBoundaryRecord := by
  rw [traceIndexedCycleEdges, (traceIndexedCycle_cyclicRevEquiv_orbitList he₀).toFinset_eq,
    bdryOrbitList_toFinset]

theorem traceIndexedCycle_nodup (R : Finset (ℤ × ℤ)) (e₀ : EdgeRecord) :
    (traceIndexedCycle R e₀).Nodup := by
  classical
  by_cases he₀ : e₀ ∈ boundaryRecords R
  · rw [(traceIndexedCycle_cyclicRevEquiv_orbitList he₀).nodup_iff]
    exact bdryOrbitList_nodup (boundaryRecordToHexDirEdge_mem_bdryEdges he₀)
  · simp [traceIndexedCycle, he₀]

private lemma traceLoopWithTable_eq_orbit_and_length {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    traceLoopWithTable (buildEndpointIndex (boundaryRecords R)).1
        (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀) =
      (traceIndexedCycle R e₀, (traceIndexedCycle R e₀).length) := by
  classical
  have hfun : (buildEndpointIndex (boundaryRecords R)).1 =
      endpointIncidenceIndex (boundaryRecords R) :=
    funext (buildEndpointIndex_apply (boundaryRecords R))
  have hcyc_def : traceIndexedCycle R e₀ =
      (traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
        (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀)).1 := by
    simp [traceIndexedCycle, he₀, traceLoopAux]
  have hlen : (traceIndexedCycle R e₀).length =
      ProbabilityTheory.bdryOrbitLen (R.image staggeredToTri)
        (boundaryRecordToHexDirEdge R e₀) := by
    rw [(traceIndexedCycle_cyclicRevEquiv_orbitList he₀).length_eq]
    simp [bdryOrbitList]
  rcases traceLoopWithTable_point_eq he₀ with h | h <;> rw [hfun, hcyc_def, h] <;>
    exact Prod.ext rfl (by simpa [hcyc_def, h] using hlen.symm)

theorem mem_traceIndexedCycle_self {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    e₀ ∈ traceIndexedCycle R e₀ := by
  rw [← List.mem_toFinset]
  change e₀ ∈ traceIndexedCycleEdges R e₀
  rw [traceIndexedCycleEdges_eq_orbit he₀, Finset.mem_image]
  refine ⟨boundaryRecordToHexDirEdge R e₀,
    mem_bdryOrbitFinset_self (boundaryRecordToHexDirEdge_mem_bdryEdges he₀), ?_⟩
  have h := congrArg Subtype.val
    (Equiv.symm_apply_apply (boundaryRecordEquivBdryEdges R) ⟨e₀, he₀⟩)
  simpa only [boundaryRecordEquivBdryEdges_symm_apply, boundaryRecordEquivBdryEdges_apply] using h

theorem mem_traceIndexedCycleEdges_self {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    e₀ ∈ traceIndexedCycleEdges R e₀ :=
  List.mem_toFinset.mpr (mem_traceIndexedCycle_self he₀)

theorem traceIndexedCycleEdges_subset {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    traceIndexedCycleEdges R e₀ ⊆ boundaryRecords R := by
  rw [traceIndexedCycleEdges_eq_orbit he₀]
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨d, hd_orb, rfl⟩ := he
  exact hexDirEdgeToBoundaryRecord_mem_boundaryRecords
    (bdryOrbitFinset_subset_bdryEdges (boundaryRecordToHexDirEdge_mem_bdryEdges he₀) hd_orb)

theorem traceIndexedCycle_eq_traceLoopAux {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    traceIndexedCycle R e₀ =
      traceLoopAux R (pointVertex e₀.point) (boundaryRecords R).card
        (pointVertex e₀.point, e₀) := by
  classical
  simp [traceIndexedCycle, he₀]

theorem boundaryWalkFromDirEdge_edges_eq_orbitList (R : Finset (ℤ × ℤ))
    (d : ProbabilityTheory.HexDirEdge)
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) :
    (boundaryWalkFromDirEdge R d hd).edges =
      (bdryOrbitList (R.image staggeredToTri) d).map edgeRecordSym2 := by
  rw [boundaryWalkFromDirEdge_edges, bdryOrbitList, List.map_map]
  rfl

/-- Every Stage 4 ordered trace `traceIndexedCycle R e₀` realizes an exact `IsCycle` walk in
`boundaryGraph R` whose `.edges` sequence equals `(traceIndexedCycle R e₀).map edgeRecordSym2`. -/
theorem traceIndexedCycle_isCycle_walk {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    ∃ (w : RoleVertex) (p : (boundaryGraph R).Walk w w),
      p.IsCycle ∧ p.edges = (traceIndexedCycle R e₀).map edgeRecordSym2 := by
  classical
  let D := R.image staggeredToTri
  let d₀ := boundaryRecordToHexDirEdge R e₀
  have hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges D := boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  rcases traceLoopWithTable_point_eq he₀ with h | h
  · have hcyc : traceIndexedCycle R e₀ = bdryOrbitList D d₀ := by
      simp only [traceIndexedCycle, he₀, ↓reduceIte, traceLoopAux, h]; rfl
    refine ⟨roleVertexToHexVertexEquiv.symm d₀.1, boundaryWalkFromDirEdge R d₀ hd₀,
      boundaryWalkFromDirEdge_isCycle R d₀ hd₀, ?_⟩
    rw [hcyc, boundaryWalkFromDirEdge_edges_eq_orbitList]
  · have hcyc : traceIndexedCycle R e₀ =
        (bdryOrbitList D (ProbabilityTheory.bdryNext D d₀)).reverse := by
      simp only [traceIndexedCycle, he₀, ↓reduceIte, traceLoopAux, h]; rfl
    let d₁ := ProbabilityTheory.bdryNext D d₀
    have hd₁ : d₁ ∈ ProbabilityTheory.bdryEdges D := ProbabilityTheory.bdryNext_mem hd₀
    refine ⟨roleVertexToHexVertexEquiv.symm d₁.1, (boundaryWalkFromDirEdge R d₁ hd₁).reverse,
      (boundaryWalkFromDirEdge_isCycle R d₁ hd₁).reverse, ?_⟩
    rw [hcyc, SimpleGraph.Walk.edges_reverse, boundaryWalkFromDirEdge_edges_eq_orbitList,
      List.map_reverse]

/-- Stage 4 outer loop: repeatedly select an unused boundary record, trace its ordered simple cycle,
mark all edges of that cycle used, and collect the traced ordered cycles. -/
noncomputable def extractIndexedCycles (R : Finset (ℤ × ℤ)) :
    (U : Finset EdgeRecord) → U ⊆ boundaryRecords R → List (List EdgeRecord)
  | U, hsub =>
    if hU : U.Nonempty then
      have he₀ : hU.choose ∈ boundaryRecords R := hsub hU.choose_spec
      have _hlt : (U \ traceIndexedCycleEdges R hU.choose).card < U.card :=
        Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun h ↦
            (Finset.mem_sdiff.mp (h hU.choose_spec)).2 (mem_traceIndexedCycleEdges_self he₀)⟩
      traceIndexedCycle R hU.choose ::
        extractIndexedCycles R (U \ traceIndexedCycleEdges R hU.choose)
          (Finset.sdiff_subset.trans hsub)
    else
      []
termination_by U => U.card

/-- Complete Stage 4 cycle extraction starting from all surviving boundary records
$E_\partial(R)$, outputting each cycle as an ordered `List EdgeRecord`. -/
noncomputable def runIndexedExtraction (R : Finset (ℤ × ℤ)) : List (List EdgeRecord) :=
  extractIndexedCycles R (boundaryRecords R) Finset.Subset.rfl

private lemma boundaryRecordToHexDirEdge_hexDirEdgeToBoundaryRecord {R : Finset (ℤ × ℤ)}
    {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) :
    boundaryRecordToHexDirEdge R (hexDirEdgeToBoundaryRecord d) = d := by
  have h := congrArg Subtype.val
    (Equiv.apply_symm_apply (boundaryRecordEquivBdryEdges R) ⟨d, hd⟩)
  simpa only [boundaryRecordEquivBdryEdges_apply, boundaryRecordEquivBdryEdges_symm_apply] using h

theorem traceIndexedCycle_cyclicRevEquiv_of_mem {R : Finset (ℤ × ℤ)} {e₀ e₁ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) (he₁ : e₁ ∈ traceIndexedCycle R e₀) :
    CyclicRevEquiv (traceIndexedCycle R e₁) (traceIndexedCycle R e₀) := by
  have he₁E : e₁ ∈ traceIndexedCycleEdges R e₀ := List.mem_toFinset.mpr he₁
  have he₁R : e₁ ∈ boundaryRecords R := traceIndexedCycleEdges_subset he₀ he₁E
  rw [traceIndexedCycleEdges_eq_orbit he₀, Finset.mem_image] at he₁E
  obtain ⟨d₁, hd₁_orb, rfl⟩ := he₁E
  set D := R.image staggeredToTri
  set d₀ := boundaryRecordToHexDirEdge R e₀
  have hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges D := boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  have hd₁ : d₁ ∈ ProbabilityTheory.bdryEdges D := bdryOrbitFinset_subset_bdryEdges hd₀ hd₁_orb
  rw [mem_bdryOrbitFinset_iff] at hd₁_orb
  obtain ⟨k, _, rfl⟩ := hd₁_orb
  have hrot : CyclicRevEquiv (bdryOrbitList D ((ProbabilityTheory.bdryNext D)^[k] d₀))
      (bdryOrbitList D d₀) := by
    rw [bdryOrbitList_iterate_eq_rotate hd₀ k]
    exact Or.inl (List.IsRotated.forall _ k)
  have h1 := traceIndexedCycle_cyclicRevEquiv_orbitList he₁R
  rw [boundaryRecordToHexDirEdge_hexDirEdgeToBoundaryRecord hd₁] at h1
  exact (h1.trans hrot).trans (traceIndexedCycle_cyclicRevEquiv_orbitList he₀).symm

theorem traceIndexedCycleEdges_eq_of_mem {R : Finset (ℤ × ℤ)} {e₀ e₁ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) (he₁ : e₁ ∈ traceIndexedCycleEdges R e₀) :
    traceIndexedCycleEdges R e₁ = traceIndexedCycleEdges R e₀ :=
  (traceIndexedCycle_cyclicRevEquiv_of_mem he₀ (List.mem_toFinset.mp he₁)).toFinset_eq

theorem traceIndexedCycleEdges_disjoint_of_notMem {R : Finset (ℤ × ℤ)} {e₀ e₁ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) (he₁ : e₁ ∈ boundaryRecords R)
    (hnot : e₁ ∉ traceIndexedCycleEdges R e₀) :
    Disjoint (traceIndexedCycleEdges R e₀) (traceIndexedCycleEdges R e₁) := by
  rw [Finset.disjoint_left]
  intro x hx₀ hx₁
  have h0 := traceIndexedCycleEdges_eq_of_mem he₀ hx₀
  have h1 := traceIndexedCycleEdges_eq_of_mem he₁ hx₁
  have heq : traceIndexedCycleEdges R e₁ = traceIndexedCycleEdges R e₀ := h1.symm.trans h0
  exact hnot (heq ▸ mem_traceIndexedCycleEdges_self he₁)

private lemma extractIndexedCycles_spec (R : Finset (ℤ × ℤ))
    (U : Finset EdgeRecord) (hsub : U ⊆ boundaryRecords R)
    (hinv : ∀ e ∈ U, traceIndexedCycleEdges R e ⊆ U) :
    (∀ C ∈ extractIndexedCycles R U hsub, C.toFinset ⊆ U ∧ C.Nodup ∧ C ≠ [] ∧
      ∃ e ∈ C, C = traceIndexedCycle R e ∧
      ∀ e' ∈ C, C.toFinset = traceIndexedCycleEdges R e') ∧
    ((extractIndexedCycles R U hsub).map List.toFinset).Pairwise Disjoint ∧
    ∀ e ∈ U, ∃! C ∈ extractIndexedCycles R U hsub, e ∈ C := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    unfold extractIndexedCycles
    split_ifs with hU
    · set e₀ := hU.choose
      have he₀U : e₀ ∈ U := hU.choose_spec
      have he₀R : e₀ ∈ boundaryRecords R := hsub he₀U
      set C₀ := traceIndexedCycle R e₀
      have hC₀U : C₀.toFinset ⊆ U := hinv e₀ he₀U
      have he₀C₀ : e₀ ∈ C₀ := mem_traceIndexedCycle_self he₀R
      have hC₀_ne : C₀ ≠ [] := List.ne_nil_of_mem he₀C₀
      set U' := U \ C₀.toFinset
      have hsub' : U' ⊆ boundaryRecords R := Finset.sdiff_subset.trans hsub
      have hlt : U'.card < m := by
        rw [← hn]
        exact Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun h ↦
            (Finset.mem_sdiff.mp (h he₀U)).2 (List.mem_toFinset.mpr he₀C₀)⟩
      have hinv' : ∀ x ∈ U', traceIndexedCycleEdges R x ⊆ U' := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        intro y hy
        rw [Finset.mem_sdiff]
        refine ⟨hinv x hx.1 hy, fun hyC₀ ↦ ?_⟩
        exact Finset.disjoint_left.mp
          (traceIndexedCycleEdges_disjoint_of_notMem he₀R (hsub hx.1) hx.2) hyC₀ hy
      obtain ⟨h1, h2, h3⟩ := ih U'.card hlt U' hsub' hinv' rfl
      refine ⟨?_, ?_, ?_⟩
      · intro C hC
        rw [List.mem_cons] at hC
        rcases hC with rfl | hC'
        · exact ⟨hC₀U, traceIndexedCycle_nodup R e₀, hC₀_ne, e₀, he₀C₀, rfl,
            fun e he ↦ (traceIndexedCycleEdges_eq_of_mem he₀R (List.mem_toFinset.mpr he)).symm⟩
        · obtain ⟨hsubC, hndC, hneC, e, heC, rfl, horbC⟩ := h1 C hC'
          exact ⟨hsubC.trans Finset.sdiff_subset, hndC, hneC, e, heC, rfl, horbC⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun S hS ↦ ?_, h2⟩
        rw [List.mem_map] at hS
        rcases hS with ⟨C, hCmem, rfl⟩
        exact Finset.disjoint_left.mpr fun x hx₀ hxC ↦
          (Finset.mem_sdiff.mp ((h1 C hCmem).1 hxC)).2 hx₀
      · intro e heU
        by_cases heC₀ : e ∈ C₀
        · refine ⟨C₀, ⟨List.mem_cons_self, heC₀⟩, ?_⟩
          rintro C ⟨hC, heC⟩
          rw [List.mem_cons] at hC
          rcases hC with rfl | hC'
          · rfl
          · exact absurd (List.mem_toFinset.mpr heC₀)
              (Finset.mem_sdiff.mp ((h1 C hC').1 (List.mem_toFinset.mpr heC))).2
        · have heU' : e ∈ U' := Finset.mem_sdiff.mpr ⟨heU, by simpa using heC₀⟩
          obtain ⟨C', ⟨hC'mem, heC'⟩, hC'uniq⟩ := h3 e heU'
          refine ⟨C', ⟨List.mem_cons_of_mem _ hC'mem, heC'⟩, ?_⟩
          rintro C ⟨hC, heC⟩
          rw [List.mem_cons] at hC
          rcases hC with rfl | hC''
          · exact absurd heC heC₀
          · exact hC'uniq C ⟨hC'', heC⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      simp

/-- **Stage 4 exact ordered cycle partition**: `runIndexedExtraction R` terminates and partitions
`boundaryRecords R` into nonempty, duplicate-free, pairwise-disjoint ordered edge lists. -/
theorem runIndexedExtraction_partition (R : Finset (ℤ × ℤ)) :
    (∀ C ∈ runIndexedExtraction R, C.toFinset ⊆ boundaryRecords R ∧ C.Nodup ∧ C ≠ [] ∧
      ∃ e ∈ C, C = traceIndexedCycle R e ∧
      ∀ e' ∈ C, C.toFinset = traceIndexedCycleEdges R e') ∧
    ((runIndexedExtraction R).map List.toFinset).Pairwise Disjoint ∧
    ∀ e ∈ boundaryRecords R, ∃! C ∈ runIndexedExtraction R, e ∈ C :=
  extractIndexedCycles_spec R (boundaryRecords R) Finset.Subset.rfl
    (fun _ he ↦ traceIndexedCycleEdges_subset he)

theorem exists_edge_mem_cycle {R : Finset (ℤ × ℤ)}
    {c : Σ w : RoleVertex, (boundaryGraph R).Walk w w} (hc : c.2.IsCycle) :
    ∃ s, s ∈ c.2.edges := by
  have hpos := hc.three_le_length
  rw [← SimpleGraph.Walk.length_edges] at hpos
  cases he : c.2.edges with
  | nil => rw [he] at hpos; simp at hpos
  | cons s _ => exact ⟨s, by simp⟩

theorem bdryCycle_cyclicRevEquiv_of_mem_edgeSet {R : Finset (ℤ × ℤ)}
    (C : List EdgeRecord) (hC : ∃ e₀ ∈ boundaryRecords R, C = traceIndexedCycle R e₀) :
    ∃! c ∈ boundaryCycleDecomposition R,
      CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges := by
  classical
  rcases hC with ⟨e₀, he₀, rfl⟩
  let D := R.image staggeredToTri
  let d₀ := boundaryRecordToHexDirEdge R e₀
  have hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges D := boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  obtain ⟨rep, ⟨hrep_mem, hd₀_orb⟩, _⟩ := existsUnique_bdryOrbitRep_mem D hd₀
  have hrep_bdry := bdryOrbitReps_mem_bdryEdges D hrep_mem
  let c₀ : Σ w : RoleVertex, (boundaryGraph R).Walk w w :=
    ⟨roleVertexToHexVertexEquiv.symm rep.1, boundaryWalkFromDirEdge R rep hrep_bdry⟩
  have hc₀_mem : c₀ ∈ boundaryCycleDecomposition R := by
    rw [boundaryCycleDecomposition_def, List.mem_map]
    exact ⟨⟨rep, hrep_mem⟩, List.mem_attach _ _, rfl⟩
  have hequiv : CyclicRevEquiv ((traceIndexedCycle R e₀).map edgeRecordSym2) c₀.2.edges := by
    have h1 := (traceIndexedCycle_cyclicRevEquiv_orbitList he₀).map edgeRecordSym2
    rw [mem_bdryOrbitFinset_iff] at hd₀_orb
    obtain ⟨k, _, hk⟩ := hd₀_orb
    have hrot : CyclicRevEquiv (bdryOrbitList D d₀) (bdryOrbitList D rep) := by
      rw [← hk, bdryOrbitList_iterate_eq_rotate hrep_bdry k]
      exact Or.inl (List.IsRotated.forall _ k)
    have h2 := hrot.map edgeRecordSym2
    dsimp only [c₀]
    rw [boundaryWalkFromDirEdge_edges_eq_orbitList R rep hrep_bdry]
    exact h1.trans h2
  refine ⟨c₀, ⟨hc₀_mem, hequiv⟩, ?_⟩
  rintro c ⟨hc_mem, hc_eq⟩
  have hs0 : edgeRecordSym2 e₀ ∈ c₀.2.edgeSet := by
    rw [SimpleGraph.Walk.mem_edgeSet, ← hequiv.mem_iff, List.mem_map]
    exact ⟨e₀, mem_traceIndexedCycle_self he₀, rfl⟩
  have hs : edgeRecordSym2 e₀ ∈ c.2.edgeSet := by
    rw [SimpleGraph.Walk.mem_edgeSet, ← hc_eq.mem_iff, List.mem_map]
    exact ⟨e₀, mem_traceIndexedCycle_self he₀, rfl⟩
  have hs_g : edgeRecordSym2 e₀ ∈ (boundaryGraph R).edgeSet := by
    rw [boundaryGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨e₀, he₀, rfl⟩, not_isDiag_edgeRecordSym2 e₀⟩
  exact (existsUnique_cycle_mem_edgeSet R hs_g).unique ⟨hc_mem, hs⟩ ⟨hc₀_mem, hs0⟩

/-- **Ordered cycle bijection**: every ordered cycle in `runIndexedExtraction R` corresponds
uniquely up to cyclic rotation and reversal (`CyclicRevEquiv`) to a simple cycle in
`boundaryCycleDecomposition R`, and conversely. -/
theorem runIndexedExtraction_bijection_boundaryCycleDecomposition (R : Finset (ℤ × ℤ)) :
    (∀ C ∈ runIndexedExtraction R, ∃! c ∈ boundaryCycleDecomposition R,
      CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges) ∧
    (∀ c ∈ boundaryCycleDecomposition R, ∃! C ∈ runIndexedExtraction R,
      CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges) := by
  classical
  obtain ⟨hpart_sub, _, hpart_uniq⟩ := runIndexedExtraction_partition R
  have hfirst : ∀ C ∈ runIndexedExtraction R, ∃! c ∈ boundaryCycleDecomposition R,
      CyclicRevEquiv (C.map edgeRecordSym2) c.2.edges := by
    intro C hC
    obtain ⟨hC_sub, _, _, e₀, he₀C, rfl, _⟩ := hpart_sub C hC
    exact bdryCycle_cyclicRevEquiv_of_mem_edgeSet _ ⟨e₀, hC_sub (List.mem_toFinset.mpr he₀C), rfl⟩
  refine ⟨hfirst, ?_⟩
  intro c hc
  obtain ⟨s, hs_mem⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle R c hc)
  have hs_edgeSet : s ∈ c.2.edgeSet := SimpleGraph.Walk.mem_edgeSet.mpr hs_mem
  have hs_graph : s ∈ (boundaryGraph R).edgeSet := c.2.edges_subset_edgeSet hs_mem
  rw [boundaryGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hs_graph
  rcases hs_graph.1 with ⟨e₀, he₀R, rfl⟩
  obtain ⟨C₀, ⟨hC₀_mem, he₀C₀⟩, hC₀_uniq⟩ := hpart_uniq e₀ he₀R
  obtain ⟨c', ⟨hc'mem, hC₀_c'⟩, _⟩ := hfirst C₀ hC₀_mem
  have he₀_c' : edgeRecordSym2 e₀ ∈ c'.2.edgeSet := by
    rw [SimpleGraph.Walk.mem_edgeSet, ← hC₀_c'.mem_iff, List.mem_map]
    exact ⟨e₀, he₀C₀, rfl⟩
  have hceq : c' = c := (existsUnique_cycle_mem_edgeSet R
    (c.2.edges_subset_edgeSet hs_mem)).unique ⟨hc'mem, he₀_c'⟩ ⟨hc, hs_edgeSet⟩
  subst hceq
  refine ⟨C₀, ⟨hC₀_mem, hC₀_c'⟩, ?_⟩
  rintro C ⟨hC_mem, hC_c⟩
  have he₀C : e₀ ∈ C := by
    have hm : edgeRecordSym2 e₀ ∈ C.map edgeRecordSym2 := hC_c.mem_iff.mpr hs_mem
    rw [List.mem_map] at hm
    rcases hm with ⟨e', he', heq⟩
    exact (edgeRecordSym2_injective heq) ▸ he'
  exact hC₀_uniq C ⟨hC_mem, he₀C⟩

/-- The number of ordered cycles extracted by `runIndexedExtraction R` equals
`(boundaryCycleDecomposition R).length`. -/
theorem runIndexedExtraction_length_eq (R : Finset (ℤ × ℤ)) :
    (runIndexedExtraction R).length = (boundaryCycleDecomposition R).length := by
  classical
  obtain ⟨hpart_sub, hpart_disj, _⟩ := runIndexedExtraction_partition R
  obtain ⟨hfirst, hsecond⟩ := runIndexedExtraction_bijection_boundaryCycleDecomposition R
  have hnd_run : (runIndexedExtraction R).Nodup := by
    refine (List.Pairwise.of_map List.toFinset (fun _ _ h ↦ h) hpart_disj).imp_of_mem
      fun hC₁ _ hdisj heq ↦ ?_
    subst heq
    have hne := (hpart_sub _ hC₁).2.2.1
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr he)
  have hnd_cyc : (boundaryCycleDecomposition R).Nodup := by
    refine (boundaryCycleDecomposition_pairwise_disjoint_edges R).imp_of_mem
      fun hc₁ _ hdisj heq ↦ ?_
    subst heq
    obtain ⟨s, hs⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle R _ hc₁)
    exact Set.disjoint_left.mp hdisj (SimpleGraph.Walk.mem_edgeSet.mpr hs)
      (SimpleGraph.Walk.mem_edgeSet.mpr hs)
  have hle1 : (runIndexedExtraction R).length ≤ (boundaryCycleDecomposition R).length := by
    rw [← List.toFinset_card_of_nodup hnd_run, ← List.toFinset_card_of_nodup hnd_cyc]
    refine Finset.card_le_card_of_injOn (fun C ↦ if h : C ∈ runIndexedExtraction R then
      (hfirst C h).choose else ⟨pointVertex (0, 0), .nil⟩) ?_ ?_
    · intro C hC
      have hC' : C ∈ runIndexedExtraction R := List.mem_toFinset.mp (Finset.mem_coe.mp hC)
      simp only [hC', ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
      exact (hfirst C hC').choose_spec.1.1
    · intro C₁ hC₁ C₂ hC₂ heq
      have hC₁' : C₁ ∈ runIndexedExtraction R := List.mem_toFinset.mp (Finset.mem_coe.mp hC₁)
      have hC₂' : C₂ ∈ runIndexedExtraction R := List.mem_toFinset.mp (Finset.mem_coe.mp hC₂)
      simp only [hC₁', hC₂', ↓reduceDIte] at heq
      have h1 := (hfirst C₁ hC₁').choose_spec.1.2
      have h2 := (hfirst C₂ hC₂').choose_spec.1.2
      rw [heq] at h1
      have heq_set : C₁.toFinset = C₂.toFinset := by
        have hsym := (h1.trans h2.symm).toFinset_eq
        ext e
        have hm : edgeRecordSym2 e ∈ (C₁.map edgeRecordSym2).toFinset ↔
            edgeRecordSym2 e ∈ (C₂.map edgeRecordSym2).toFinset := by rw [hsym]
        simp only [List.mem_toFinset, List.mem_map] at hm ⊢
        exact ⟨fun h ↦ let ⟨e', he', heq'⟩ := hm.mp ⟨e, h, rfl⟩
          (edgeRecordSym2_injective heq') ▸ he',
          fun h ↦ let ⟨e', he', heq'⟩ := hm.mpr ⟨e, h, rfl⟩
          (edgeRecordSym2_injective heq') ▸ he'⟩
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (hpart_sub C₁ hC₁').2.2.1
      have he₂ : e ∈ C₂ := by rw [← List.mem_toFinset, ← heq_set, List.mem_toFinset]; exact he
      exact (runIndexedExtraction_partition R).2.2 e
        ((hpart_sub C₁ hC₁').1 (List.mem_toFinset.mpr he))
        |>.unique ⟨hC₁', he⟩ ⟨hC₂', he₂⟩
  have hle2 : (boundaryCycleDecomposition R).length ≤ (runIndexedExtraction R).length := by
    rw [← List.toFinset_card_of_nodup hnd_cyc, ← List.toFinset_card_of_nodup hnd_run]
    refine Finset.card_le_card_of_injOn (fun c ↦ if h : c ∈ boundaryCycleDecomposition R then
      (hsecond c h).choose else []) ?_ ?_
    · intro c hc
      have hc' : c ∈ boundaryCycleDecomposition R := List.mem_toFinset.mp (Finset.mem_coe.mp hc)
      simp only [hc', ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
      exact (hsecond c hc').choose_spec.1.1
    · intro c₁ hc₁ c₂ hc₂ heq
      have hc₁' : c₁ ∈ boundaryCycleDecomposition R :=
        List.mem_toFinset.mp (Finset.mem_coe.mp hc₁)
      have hc₂' : c₂ ∈ boundaryCycleDecomposition R :=
        List.mem_toFinset.mp (Finset.mem_coe.mp hc₂)
      simp only [hc₁', hc₂', ↓reduceDIte] at heq
      have h1 := (hsecond c₁ hc₁').choose_spec.1.2
      have h2 := (hsecond c₂ hc₂').choose_spec.1.2
      have hcyc : CyclicRevEquiv c₁.2.edges c₂.2.edges :=
        h1.symm.trans (by rw [heq]; exact h2)
      obtain ⟨s, hs⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle R c₁ hc₁')
      have hs₂ : s ∈ c₂.2.edges := hcyc.mem_iff.mp hs
      exact (existsUnique_cycle_mem_edgeSet R (c₁.2.edges_subset_edgeSet hs)).unique
        ⟨hc₁', SimpleGraph.Walk.mem_edgeSet.mpr hs⟩
        ⟨hc₂', SimpleGraph.Walk.mem_edgeSet.mpr hs₂⟩
  exact le_antisymm hle1 hle2

/-- Algebraic Stage 4 outer loop querying prebuilt endpoint table `tbl`, returning ordered cycles
`(extractedCycles, executedTraversalAndMarkingOps)`. -/
noncomputable def extractCyclesFromTable (tbl : RoleVertex → Finset EdgeRecord)
    (maxFuel : ℕ) (U : Finset EdgeRecord) : List (List EdgeRecord) × ℕ :=
  if hU : U.Nonempty then
    let e₀ := hU.choose
    let res := traceLoopWithTable tbl (pointVertex e₀.point) maxFuel (pointVertex e₀.point, e₀)
    let stepOps := res.2 + res.1.length
    let U' := if e₀ ∈ res.1 then U \ res.1.toFinset else U.erase e₀
    have _hlt : U'.card < U.card := by
      dsimp only [U']
      split_ifs with hmem
      · exact Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun h ↦
            (Finset.mem_sdiff.mp (h hU.choose_spec)).2 (List.mem_toFinset.mpr hmem)⟩
      · exact Finset.card_erase_lt_of_mem hU.choose_spec
    let tail := extractCyclesFromTable tbl maxFuel U'
    (res.1 :: tail.1, stepOps + tail.2)
  else
    ([], 0)
termination_by U.card

private lemma extractCyclesFromTable_spec (R : Finset (ℤ × ℤ))
    (U : Finset EdgeRecord) (hsub : U ⊆ boundaryRecords R)
    (hinv : ∀ e ∈ U, traceIndexedCycleEdges R e ⊆ U) :
    (extractCyclesFromTable (buildEndpointIndex (boundaryRecords R)).1
        (boundaryRecords R).card U).1 = extractIndexedCycles R U hsub ∧
    (extractCyclesFromTable (buildEndpointIndex (boundaryRecords R)).1
        (boundaryRecords R).card U).2 = 2 * U.card ∧
    ((extractCyclesFromTable (buildEndpointIndex (boundaryRecords R)).1
        (boundaryRecords R).card U).1.map List.length).sum = U.card := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    unfold extractCyclesFromTable extractIndexedCycles
    split_ifs with hU
    · set e₀ := hU.choose
      have he₀U : e₀ ∈ U := hU.choose_spec
      have he₀R : e₀ ∈ boundaryRecords R := hsub he₀U
      set C₀ := traceIndexedCycle R e₀
      have hloop := traceLoopWithTable_eq_orbit_and_length he₀R
      have hmem : e₀ ∈ C₀ := mem_traceIndexedCycle_self he₀R
      have hC₀U : C₀.toFinset ⊆ U := hinv e₀ he₀U
      set U' := U \ C₀.toFinset
      have hsub' : U' ⊆ boundaryRecords R := Finset.sdiff_subset.trans hsub
      have hlt : U'.card < m := by
        rw [← hn]
        exact Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun h ↦
            (Finset.mem_sdiff.mp (h he₀U)).2 (List.mem_toFinset.mpr hmem)⟩
      have hinv' : ∀ x ∈ U', traceIndexedCycleEdges R x ⊆ U' := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        intro y hy
        rw [Finset.mem_sdiff]
        refine ⟨hinv x hx.1 hy, fun hyC₀ ↦ ?_⟩
        exact Finset.disjoint_left.mp
          (traceIndexedCycleEdges_disjoint_of_notMem he₀R (hsub hx.1) hx.2) hyC₀ hy
      have htail := ih U'.card hlt U' hsub' hinv' rfl
      have hcard_split : U'.card + C₀.toFinset.card = U.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
          Finset.sdiff_union_of_subset hC₀U]
      have hlen_C₀ : C₀.length = C₀.toFinset.card :=
        (List.toFinset_card_of_nodup (traceIndexedCycle_nodup R e₀)).symm
      change traceLoopWithTable (buildEndpointIndex (boundaryRecords R)).1
          (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀) =
        (C₀, C₀.length) at hloop
      have hU'_eq : (if e₀ ∈
          (traceLoopWithTable (buildEndpointIndex (boundaryRecords R)).1
            (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀)).1 then
          U \ (traceLoopWithTable (buildEndpointIndex (boundaryRecords R)).1
            (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀)).1.toFinset
          else U.erase e₀) = U' := by
        rw [hloop]
        simp only [hmem, ↓reduceIte]
        rfl
      dsimp only
      rw [hU'_eq, hloop]
      dsimp only
      refine ⟨congrArg (C₀ :: ·) htail.1, ?_, ?_⟩
      · rw [htail.2.1]; omega
      · simp only [List.map_cons, List.sum_cons, htail.2.2]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      simp only [Finset.card_empty] at hn
      subst hn
      simp
end IncidenceIndexAndTraversal

end Papers.arxiv_2610_25451
