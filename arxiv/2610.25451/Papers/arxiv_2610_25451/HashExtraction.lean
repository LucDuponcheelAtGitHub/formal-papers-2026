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

public import Papers.arxiv_2610_25451.HashPipeline
public import Mathlib.Data.List.Rotate

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable Hash-Table Stage 4 Cycle Extraction and Expected-Time Analysis

Computable hash-bucket realization of Stage 4 of the indexed boundary-cycle extraction algorithm,
together with cyclic equivalence modulo rotation and reversal (`CyclicRevEquiv`) and universal
hashing expected-time and worst-case simultaneous live-space bounds.

## Main declarations

- `CyclicRevEquiv`: equivalence relation on ordered lists modulo cyclic rotation and reversal.
- `otherEndpoint`, `otherEndpoint_point`, `otherEndpoint_tail`, `otherEndpoint_mem_edgeRecordSym2`:
  opposite role-qualified endpoint of an `EdgeRecord`.
- `findOtherEdgeCost`, `otherIncidentHash`, `stepBoundaryHash`, `traceLoopHash`,
  `extractCyclesHashAux`, `extractCyclesHash`: computable Stage 4 cycle traversal and marked-edge
  hash dictionary tracking primitive operation counts and simultaneous live space.
- `traceLoopHash_eq_and_cost_le`, `extractCyclesHash_spec`,
  `extractCyclesHash_expected_ops_le`: exact ordered cycle equivalence, simultaneous live space,
  and expected $O(b)$ traversal time under universal hashing.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Indexed extraction and complexity"
  (Step 4 and Theorem "Indexed extraction").
-/

public section

namespace Papers.arxiv_2610_25451

section CyclicEquivalenceAndEndpoints

/-- Equivalence of ordered cyclic lists up to cyclic rotation and reversal. -/
@[expose]
def CyclicRevEquiv {α : Type*} (l₁ l₂ : List α) : Prop :=
  List.IsRotated l₁ l₂ ∨ List.IsRotated l₁.reverse l₂

theorem CyclicRevEquiv.refl {α : Type*} (l : List α) : CyclicRevEquiv l l :=
  Or.inl (List.IsRotated.refl l)

theorem CyclicRevEquiv.symm {α : Type*} {l₁ l₂ : List α} (h : CyclicRevEquiv l₁ l₂) :
    CyclicRevEquiv l₂ l₁ := by
  rcases h with hr | hr
  · exact Or.inl hr.symm
  · exact Or.inr (List.isRotated_reverse_comm_iff.mp hr).symm

theorem CyclicRevEquiv.trans {α : Type*} {l₁ l₂ l₃ : List α}
    (h₁ : CyclicRevEquiv l₁ l₂) (h₂ : CyclicRevEquiv l₂ l₃) : CyclicRevEquiv l₁ l₃ := by
  rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.reverse.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inl (by simpa using h1.reverse.trans h2)

theorem CyclicRevEquiv.map {α β : Type*} (f : α → β) {l₁ l₂ : List α}
    (h : CyclicRevEquiv l₁ l₂) : CyclicRevEquiv (l₁.map f) (l₂.map f) := by
  rcases h with hr | hr
  · exact Or.inl (hr.map f)
  · exact Or.inr (by simpa [List.map_reverse] using hr.map f)

theorem CyclicRevEquiv.mem_iff {α : Type*} {l₁ l₂ : List α}
    (h : CyclicRevEquiv l₁ l₂) {x : α} : x ∈ l₁ ↔ x ∈ l₂ := by
  rcases h with hr | hr
  · exact hr.mem_iff
  · simpa using hr.mem_iff

theorem CyclicRevEquiv.toFinset_eq {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : CyclicRevEquiv l₁ l₂) : l₁.toFinset = l₂.toFinset := by
  ext x
  simpa using h.mem_iff

theorem CyclicRevEquiv.length_eq {α : Type*} {l₁ l₂ : List α}
    (h : CyclicRevEquiv l₁ l₂) : l₁.length = l₂.length := by
  rcases h with hr | hr
  · exact hr.perm.length_eq
  · simpa using hr.perm.length_eq

theorem CyclicRevEquiv.nodup_iff {α : Type*} {l₁ l₂ : List α}
    (h : CyclicRevEquiv l₁ l₂) : l₁.Nodup ↔ l₂.Nodup := by
  rcases h with hr | hr
  · exact hr.nodup_iff
  · simpa using hr.nodup_iff

/-- The opposite role-qualified endpoint of an `EdgeRecord` from vertex `w`. -/
@[expose]
def otherEndpoint (e : EdgeRecord) (w : RoleVertex) : RoleVertex :=
  if w = pointVertex e.point then tailVertex e.tail else pointVertex e.point

theorem otherEndpoint_point (e : EdgeRecord) :
    otherEndpoint e (pointVertex e.point) = tailVertex e.tail := by
  simp [otherEndpoint]

theorem otherEndpoint_tail (e : EdgeRecord) :
    otherEndpoint e (tailVertex e.tail) = pointVertex e.point := by
  simp [otherEndpoint, Ne.symm (pointVertex_ne_tailVertex e.point e.tail)]

theorem otherEndpoint_mem_edgeRecordSym2 {e : EdgeRecord} {w : RoleVertex}
    (hw : w ∈ edgeRecordSym2 e) :
    otherEndpoint e w ∈ edgeRecordSym2 e ∧
      s(w, otherEndpoint e w) = edgeRecordSym2 e := by
  rw [mem_edgeRecordSym2_iff] at hw
  rcases hw with rfl | rfl
  · rw [otherEndpoint_point]
    exact ⟨by simp, rfl⟩
  · rw [otherEndpoint_tail]
    exact ⟨by simp, by rw [edgeRecordSym2_def, Sym2.eq_swap]⟩

/-- Active role-qualified endpoints appearing on at least one record in `E`. -/
@[expose]
def activeEndpoints (E : Finset EdgeRecord) : Finset RoleVertex :=
  E.biUnion fun e ↦ {pointVertex e.point, tailVertex e.tail}

theorem mem_activeEndpoints_iff (E : Finset EdgeRecord) (w : RoleVertex) :
    w ∈ activeEndpoints E ↔ ∃ e ∈ E, w ∈ edgeRecordSym2 e := by
  simp only [activeEndpoints, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    mem_edgeRecordSym2_iff w]

end CyclicEquivalenceAndEndpoints

section HashStage4

/-- Computable scan of a degree-2 vertex incidence list for the unique edge distinct from `e`,
returning `(otherEdge, scanSteps)`. -/
@[expose]
def findOtherEdgeCost (e : EdgeRecord) : List EdgeRecord → EdgeRecord × ℕ
  | [] => (e, 1)
  | x :: xs =>
    if x = e then
      let res := findOtherEdgeCost e xs
      (res.1, res.2 + 1)
    else (x, 1)

/-- Query the executable endpoint incidence hash table `idxTbl` for the unique other edge incident
to vertex `w` distinct from `e`, returning `(otherEdge, stepOps)`. -/
@[expose]
def otherIncidentHash {m : ℕ} (hVtx : RoleVertex → Fin m)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (w : RoleVertex) (e : EdgeRecord) : EdgeRecord × ℕ :=
  let res := idxTbl.lookupCost hVtx w
  let inc := res.1.getD []
  let f := findOtherEdgeCost e inc
  (f.1, res.2 + f.2)

/-- Single executable Stage 4 step advancing across `e` from `w` to `w' = otherEndpoint e w` and
looking up the other incident edge at `w'`, returning `(w', e', stepOps)`. -/
@[expose]
def stepBoundaryHash {m : ℕ} (hVtx : RoleVertex → Fin m)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (w : RoleVertex) (e : EdgeRecord) : RoleVertex × EdgeRecord × ℕ :=
  let w' := otherEndpoint e w
  let nxt := otherIncidentHash hVtx idxTbl w' e
  (w', nxt.1, nxt.2 + 1)

/-- Executable Stage 4 cycle trace starting from `(w, e)` until returning to `w₀` (bounded by
`fuel`), returning `(orderedCycleEdges, traversalOps)`. -/
@[expose]
def traceLoopHash {m : ℕ} (hVtx : RoleVertex → Fin m)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m) (w₀ : RoleVertex) :
    ℕ → RoleVertex × EdgeRecord → List EdgeRecord × ℕ
  | 0, _ => ([], 0)
  | fuel + 1, (w, e) =>
    let next := stepBoundaryHash hVtx idxTbl w e
    if next.1 = w₀ then ([e], next.2.2)
    else
      let rest := traceLoopHash hVtx idxTbl w₀ fuel (next.1, next.2.1)
      (e :: rest.1, next.2.2 + rest.2)

/-- Executable Stage 4 outer loop scanning surviving records `rem`, skipping marked edges in
`used`, tracing each unseen component into an ordered cycle, and marking its edges used, while
tracking `(cycles, ops, peakSimultaneousLiveSpace)`. -/
@[expose]
def extractCyclesHashAux {m : ℕ} (hEdge : EdgeRecord → Fin m) (hVtx : RoleVertex → Fin m)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m) (survivingLen idxSpace maxFuel : ℕ) :
    List EdgeRecord → BucketMap EdgeRecord Unit m → ℕ →
      List (List EdgeRecord) × ℕ × ℕ
  | [], _, outLen => ([], 0, survivingLen + idxSpace + m + outLen)
  | e₀ :: rest, used, outLen =>
    let memRes := used.memCost hEdge e₀
    if memRes.1 then
      let tail := extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel
        rest used outLen
      (tail.1, memRes.2 + tail.2.1, tail.2.2)
    else
      let cycRes := traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel
        (pointVertex e₀.point, e₀)
      let markRes := cycRes.1.foldl
        (fun (st : BucketMap EdgeRecord Unit m × ℕ) (e : EdgeRecord) ↦
          let r := st.1.insertUnitCost hEdge e
          (r.1, st.2 + r.2))
        (used, 0)
      let outLen' := outLen + cycRes.1.length
      let stepSpace := survivingLen + idxSpace + (m + markRes.1.entryCount) + outLen'
      let tail := extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel
        rest markRes.1 outLen'
      (cycRes.1 :: tail.1, memRes.2 + cycRes.2 + markRes.2 + tail.2.1, max stepSpace tail.2.2)

/-- Complete executable Stage 4 hash-table cycle extraction from prebuilt endpoint index
`idxTbl` and surviving boundary list `surviving`. -/
@[expose]
def extractCyclesHash {m : ℕ} (hEdge : EdgeRecord → Fin m) (hVtx : RoleVertex → Fin m)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m) (surviving : List EdgeRecord) :
    List (List EdgeRecord) × ℕ × ℕ :=
  let idxSpace := m + idxTbl.entryCount + idxTbl.totalListSize
  extractCyclesHashAux hEdge hVtx idxTbl surviving.length idxSpace surviving.length
    surviving (BucketMap.empty m) 0

theorem traceLoopHash_succ_head {m : ℕ} (hVtx : RoleVertex → Fin m)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m) (w₀ : RoleVertex)
    (k : ℕ) (w : RoleVertex) (e : EdgeRecord) :
    ∃ tl, (traceLoopHash hVtx idxTbl w₀ (k + 1) (w, e)).1 = e :: tl := by
  rw [traceLoopHash]
  split_ifs <;> exact ⟨_, rfl⟩

theorem extractCyclesHashAux_nil {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (hVtx : RoleVertex → Fin m) (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (survivingLen idxSpace maxFuel : ℕ) (used : BucketMap EdgeRecord Unit m) (outLen : ℕ) :
    extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel [] used outLen =
      ([], 0, survivingLen + idxSpace + m + outLen) := rfl

theorem extractCyclesHashAux_cons {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (hVtx : RoleVertex → Fin m) (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (survivingLen idxSpace maxFuel : ℕ) (e₀ : EdgeRecord) (rest : List EdgeRecord)
    (used : BucketMap EdgeRecord Unit m) (outLen : ℕ) :
    extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel
        (e₀ :: rest) used outLen =
      let memRes := used.memCost hEdge e₀
      if memRes.1 then
        let tail := extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel
          rest used outLen
        (tail.1, memRes.2 + tail.2.1, tail.2.2)
      else
        let cycRes := traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel
          (pointVertex e₀.point, e₀)
        let markRes := cycRes.1.foldl
          (fun (st : BucketMap EdgeRecord Unit m × ℕ) (e : EdgeRecord) ↦
            let r := st.1.insertUnitCost hEdge e
            (r.1, st.2 + r.2))
          (used, 0)
        let outLen' := outLen + cycRes.1.length
        let stepSpace := survivingLen + idxSpace + (m + markRes.1.entryCount) + outLen'
        let tail := extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel
          rest markRes.1 outLen'
        (cycRes.1 :: tail.1, memRes.2 + cycRes.2 + markRes.2 + tail.2.1,
          max stepSpace tail.2.2) := rfl

theorem extractCyclesHash_eq {m : ℕ} (hEdge : EdgeRecord → Fin m) (hVtx : RoleVertex → Fin m)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m) (surviving : List EdgeRecord) :
    extractCyclesHash hEdge hVtx idxTbl surviving =
      extractCyclesHashAux hEdge hVtx idxTbl surviving.length
        (m + idxTbl.entryCount + idxTbl.totalListSize) surviving.length
        surviving (BucketMap.empty m) 0 := rfl

private lemma findOtherEdgeCost_spec {e : EdgeRecord} {xs : List EdgeRecord}
    (hnd : xs.Nodup) (he : e ∈ xs) (hcard : xs.toFinset.card = 2) :
    (findOtherEdgeCost e xs).1 ∈ xs ∧ (findOtherEdgeCost e xs).1 ≠ e ∧
      (findOtherEdgeCost e xs).2 ≤ 2 := by
  have hlen : xs.length = 2 := by rw [← List.toFinset_card_of_nodup hnd, hcard]
  rcases xs with _ | ⟨x, _ | ⟨y, _ | zs⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [List.nodup_cons, List.mem_singleton] at hnd
    rw [List.mem_cons, List.mem_singleton] at he
    dsimp only [findOtherEdgeCost]
    by_cases hxe : x = e
    · subst hxe
      have hye : y ≠ x := Ne.symm hnd.1
      simp [hye]
    · simp [hxe]
  · simp at hlen

private lemma stepBoundaryHash_spec {m : ℕ} (hVtx : RoleVertex → Fin m)
    (R : Finset (ℤ × ℤ)) (V₀ : Finset RoleVertex)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (hwf : idxTbl.WellFormed hVtx) (hsub : idxTbl.keyFinset ⊆ V₀)
    (hlook : ∀ w, ((idxTbl.lookupCost hVtx w).1.getD []).Nodup ∧
      ((idxTbl.lookupCost hVtx w).1.getD []).toFinset =
        (boundaryRecords R).filter fun e ↦ w ∈ edgeRecordSym2 e)
    {w : RoleVertex} {e : EdgeRecord} (he : e ∈ boundaryRecords R) (hw : w ∈ edgeRecordSym2 e)
    {stepFn : RoleVertex → EdgeRecord → RoleVertex × EdgeRecord}
    (hstep_spec : ∀ {w₁ : RoleVertex} {e₁ : EdgeRecord},
      e₁ ∈ boundaryRecords R → w₁ ∈ edgeRecordSym2 e₁ →
      (stepFn w₁ e₁).1 = otherEndpoint e₁ w₁ ∧
      (stepFn w₁ e₁).2 ∈ boundaryRecords R ∧
      otherEndpoint e₁ w₁ ∈ edgeRecordSym2 (stepFn w₁ e₁).2 ∧
      (stepFn w₁ e₁).2 ≠ e₁) :
    (stepBoundaryHash hVtx idxTbl w e).1 = (stepFn w e).1 ∧
    (stepBoundaryHash hVtx idxTbl w e).2.1 = (stepFn w e).2 ∧
    (stepBoundaryHash hVtx idxTbl w e).2.2 ≤
      (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
      (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 5 := by
  set w' := otherEndpoint e w
  have hw'_mem : w' ∈ edgeRecordSym2 e := (otherEndpoint_mem_edgeRecordSym2 hw).1
  obtain ⟨hnd_inc, hfin_inc⟩ := hlook w'
  set inc := (idxTbl.lookupCost hVtx w').1.getD []
  have he_inc : e ∈ inc := by
    rw [← List.mem_toFinset, hfin_inc, Finset.mem_filter]
    exact ⟨he, hw'_mem⟩
  have hdeg2 : inc.toFinset.card = 2 := by
    have hfilt : inc.toFinset = boundaryIncidentRecords R w' := by
      rw [hfin_inc]
      ext x
      simp [mem_boundaryIncidentRecords_iff]
    rw [hfilt, ← boundaryGraph_degree_eq_card_incidentRecords]
    rcases boundaryGraph_degree_zero_or_two R w' with h0 | h2
    · exfalso
      rw [boundaryGraph_degree_eq_card_incidentRecords] at h0
      have hne0 : (boundaryIncidentRecords R w').card ≠ 0 := Finset.card_ne_zero.mpr ⟨e, by
        rw [mem_boundaryIncidentRecords_iff]; exact ⟨he, hw'_mem⟩⟩
      exact hne0 h0
    · exact h2
  have hinc_len : inc.length = 2 := by rw [← List.toFinset_card_of_nodup hnd_inc, hdeg2]
  obtain ⟨he'_in, he'_ne, hfcost⟩ := findOtherEdgeCost_spec hnd_inc he_inc hdeg2
  have he'_filt : (findOtherEdgeCost e inc).1 ∈ boundaryRecords R ∧
      w' ∈ edgeRecordSym2 (findOtherEdgeCost e inc).1 := by
    rw [← List.mem_toFinset, hfin_inc, Finset.mem_filter] at he'_in
    exact he'_in
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hstep_spec he hw
  have huniq : (findOtherEdgeCost e inc).1 = (stepFn w e).2 := by
    by_contra hne
    have hsub3 : ({e, (stepFn w e).2, (findOtherEdgeCost e inc).1} : Finset EdgeRecord) ⊆
        inc.toFinset := by
      intro x hx
      rw [hfin_inc, Finset.mem_filter]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨he, hw'_mem⟩
      · exact ⟨hs2, hs3⟩
      · exact he'_filt
    have hcard3 : ({e, (stepFn w e).2, (findOtherEdgeCost e inc).1} : Finset EdgeRecord).card =
        3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm hne]
      · simp [hs4.symm, he'_ne.symm]
    have hle := Finset.card_le_card hsub3
    omega
  have hlcost : (idxTbl.lookupCost hVtx w').2 ≤
      (V₀.filter fun v' ↦ hVtx v' = hVtx w').card + 2 := by
    refine (idxTbl.lookupCost_le hVtx w').trans ?_
    rw [BucketMap.bucket_length_eq_filter_card hwf]
    exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) 2
  have hw'_cost : (V₀.filter fun v' ↦ hVtx v' = hVtx w').card ≤
      (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
      (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card := by
    rcases (mem_edgeRecordSym2_iff w' e).mp hw'_mem with hp | ht
    · rw [hp]; exact Nat.le_add_right _ _
    · rw [ht]; exact Nat.le_add_left _ _
  refine ⟨hs1.symm, ?_, ?_⟩
  · simpa [stepBoundaryHash, otherIncidentHash, w'] using huniq
  · change (idxTbl.lookupCost hVtx w').2 + (findOtherEdgeCost e inc).2 + 1 ≤ _
    omega

theorem traceLoopHash_eq_and_cost_le {m : ℕ} (hVtx : RoleVertex → Fin m)
    (R : Finset (ℤ × ℤ)) (V₀ : Finset RoleVertex)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (hwf : idxTbl.WellFormed hVtx) (hsub : idxTbl.keyFinset ⊆ V₀)
    (hlook : ∀ w, ((idxTbl.lookupCost hVtx w).1.getD []).Nodup ∧
      ((idxTbl.lookupCost hVtx w).1.getD []).toFinset =
        (boundaryRecords R).filter fun e ↦ w ∈ edgeRecordSym2 e)
    (stepFn : RoleVertex → EdgeRecord → RoleVertex × EdgeRecord)
    (hstep_spec : ∀ {w₁ : RoleVertex} {e₁ : EdgeRecord},
      e₁ ∈ boundaryRecords R → w₁ ∈ edgeRecordSym2 e₁ →
      (stepFn w₁ e₁).1 = otherEndpoint e₁ w₁ ∧
      (stepFn w₁ e₁).2 ∈ boundaryRecords R ∧
      otherEndpoint e₁ w₁ ∈ edgeRecordSym2 (stepFn w₁ e₁).2 ∧
      (stepFn w₁ e₁).2 ≠ e₁)
    (traceAux : RoleVertex → ℕ → RoleVertex × EdgeRecord → List EdgeRecord)
    (htrace_zero : ∀ w₀ p, traceAux w₀ 0 p = [])
    (htrace_succ : ∀ w₀ fuel w e,
      traceAux w₀ (fuel + 1) (w, e) =
        let next := stepFn w e
        if next.1 = w₀ then [e] else e :: traceAux w₀ fuel next)
    (w₀ : RoleVertex) :
    ∀ fuel w e, e ∈ boundaryRecords R → w ∈ edgeRecordSym2 e →
      (traceLoopHash hVtx idxTbl w₀ fuel (w, e)).1 = traceAux w₀ fuel (w, e) ∧
      (traceLoopHash hVtx idxTbl w₀ fuel (w, e)).2 ≤
        ((traceAux w₀ fuel (w, e)).map fun x ↦
          (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex x.point)).card +
          (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex x.tail)).card + 5).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro w e _ _
    simp [traceLoopHash, htrace_zero]
  | succ fuel ih =>
    intro w e he hw
    obtain ⟨hs1, hs2, hscost⟩ := stepBoundaryHash_spec hVtx R V₀ idxTbl hwf hsub hlook he hw
      hstep_spec
    obtain ⟨hn1, hn2, hn3, _⟩ := hstep_spec he hw
    dsimp only [traceLoopHash]
    rw [htrace_succ, hs1, hs2]
    dsimp only
    split_ifs with hstop
    · refine ⟨rfl, ?_⟩
      simpa using hscost
    · have hnext_mem : (stepFn w e).1 ∈ edgeRecordSym2 (stepFn w e).2 := by
        rw [hn1]; exact hn3
      obtain ⟨ih1, ih2⟩ := ih (stepFn w e).1 (stepFn w e).2 hn2 hnext_mem
      rw [Prod.mk.eta] at ih1 ih2 ⊢
      refine ⟨congrArg (e :: ·) ih1, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma stepBoundaryHash_cost_le_five_of_injOn {m : ℕ} (hVtx : RoleVertex → Fin m)
    (R : Finset (ℤ × ℤ)) (V₀ : Finset RoleVertex)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (hwf : idxTbl.WellFormed hVtx) (hsub : idxTbl.keyFinset ⊆ V₀)
    (hinjV : Set.InjOn hVtx V₀)
    (hlook : ∀ w, ((idxTbl.lookupCost hVtx w).1.getD []).Nodup ∧
      ((idxTbl.lookupCost hVtx w).1.getD []).toFinset =
        (boundaryRecords R).filter fun e ↦ w ∈ edgeRecordSym2 e)
    {w : RoleVertex} {e : EdgeRecord} (he : e ∈ boundaryRecords R) (hw : w ∈ edgeRecordSym2 e)
    (hw' : otherEndpoint e w ∈ V₀) :
    (stepBoundaryHash hVtx idxTbl w e).2.2 ≤ 5 := by
  set w' := otherEndpoint e w
  have hw'_mem : w' ∈ edgeRecordSym2 e := (otherEndpoint_mem_edgeRecordSym2 hw).1
  obtain ⟨hnd_inc, hfin_inc⟩ := hlook w'
  set inc := (idxTbl.lookupCost hVtx w').1.getD []
  have he_inc : e ∈ inc := by
    rw [← List.mem_toFinset, hfin_inc, Finset.mem_filter]
    exact ⟨he, hw'_mem⟩
  have hdeg2 : inc.toFinset.card = 2 := by
    have hfilt : inc.toFinset = boundaryIncidentRecords R w' := by
      rw [hfin_inc]; ext x; simp [mem_boundaryIncidentRecords_iff]
    rw [hfilt, ← boundaryGraph_degree_eq_card_incidentRecords]
    rcases boundaryGraph_degree_zero_or_two R w' with h0 | h2
    · exfalso
      rw [boundaryGraph_degree_eq_card_incidentRecords] at h0
      have hne0 : (boundaryIncidentRecords R w').card ≠ 0 := Finset.card_ne_zero.mpr ⟨e, by
        rw [mem_boundaryIncidentRecords_iff]; exact ⟨he, hw'_mem⟩⟩
      exact hne0 h0
    · exact h2
  have hfcost := (findOtherEdgeCost_spec hnd_inc he_inc hdeg2).2.2
  have hlcost : (idxTbl.lookupCost hVtx w').2 = 2 :=
    BucketMap.lookupCost_eq_two_of_injOn hwf hsub hinjV hw'
  change (idxTbl.lookupCost hVtx w').2 + (findOtherEdgeCost e inc).2 + 1 ≤ 5
  omega

theorem traceLoopHash_cost_le_five_mul {m : ℕ} (hVtx : RoleVertex → Fin m)
    (R : Finset (ℤ × ℤ)) (V₀ : Finset RoleVertex)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (hwf : idxTbl.WellFormed hVtx) (hsub : idxTbl.keyFinset ⊆ V₀)
    (hinjV : Set.InjOn hVtx V₀)
    (hV₀ : ∀ e ∈ boundaryRecords R, ∀ w ∈ edgeRecordSym2 e, w ∈ V₀)
    (hlook : ∀ w, ((idxTbl.lookupCost hVtx w).1.getD []).Nodup ∧
      ((idxTbl.lookupCost hVtx w).1.getD []).toFinset =
        (boundaryRecords R).filter fun e ↦ w ∈ edgeRecordSym2 e)
    (stepFn : RoleVertex → EdgeRecord → RoleVertex × EdgeRecord)
    (hstep_spec : ∀ {w₁ : RoleVertex} {e₁ : EdgeRecord},
      e₁ ∈ boundaryRecords R → w₁ ∈ edgeRecordSym2 e₁ →
      (stepFn w₁ e₁).1 = otherEndpoint e₁ w₁ ∧
      (stepFn w₁ e₁).2 ∈ boundaryRecords R ∧
      otherEndpoint e₁ w₁ ∈ edgeRecordSym2 (stepFn w₁ e₁).2 ∧
      (stepFn w₁ e₁).2 ≠ e₁)
    (w₀ : RoleVertex) :
    ∀ fuel w e, e ∈ boundaryRecords R → w ∈ edgeRecordSym2 e →
      (traceLoopHash hVtx idxTbl w₀ fuel (w, e)).2 ≤
        5 * (traceLoopHash hVtx idxTbl w₀ fuel (w, e)).1.length := by
  intro fuel
  induction fuel with
  | zero => intro w e _ _; simp [traceLoopHash]
  | succ fuel ih =>
    intro w e he hw
    obtain ⟨hs1, hs2, _⟩ := stepBoundaryHash_spec hVtx R V₀ idxTbl hwf hsub hlook he hw
      hstep_spec
    obtain ⟨hn1, hn2, hn3, _⟩ := hstep_spec he hw
    have hw' : otherEndpoint e w ∈ V₀ := hV₀ e he _ (otherEndpoint_mem_edgeRecordSym2 hw).1
    have hscost : (stepBoundaryHash hVtx idxTbl w e).2.2 ≤ 5 :=
      stepBoundaryHash_cost_le_five_of_injOn hVtx R V₀ idxTbl hwf hsub hinjV hlook he hw hw'
    dsimp only [traceLoopHash]
    split_ifs with hstop
    · simp only [List.length_singleton]; omega
    · have hnext_mem : (stepBoundaryHash hVtx idxTbl w e).1 ∈
          edgeRecordSym2 (stepBoundaryHash hVtx idxTbl w e).2.1 := by
        rw [hs1, hs2, hn1]; exact hn3
      have hnext_B : (stepBoundaryHash hVtx idxTbl w e).2.1 ∈ boundaryRecords R := by
        rw [hs2]; exact hn2
      have hih := ih (stepBoundaryHash hVtx idxTbl w e).1
        (stepBoundaryHash hVtx idxTbl w e).2.1 hnext_B hnext_mem
      simp only [List.length_cons]
      omega

private lemma list_map_sum_eq_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (g : α → ℕ) :
    (l.map g).sum = ∑ i ∈ l.toFinset, g i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private lemma foldl_insertUnitCost_spec {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (B : Finset EdgeRecord) (L : List EdgeRecord) (hnd : L.Nodup) (hLB : ∀ x ∈ L, x ∈ B)
    (tbl : BucketMap EdgeRecord Unit m) (ops : ℕ)
    (hwf : tbl.WellFormed hEdge) (hsub : tbl.keyFinset ⊆ B) :
    let res := L.foldl (fun (st : BucketMap EdgeRecord Unit m × ℕ) (e : EdgeRecord) ↦
      let r := st.1.insertUnitCost hEdge e; (r.1, st.2 + r.2)) (tbl, ops)
    res.1.WellFormed hEdge ∧
    res.1.keyFinset = tbl.keyFinset ∪ L.toFinset ∧
    res.2 ≤ ops + ∑ x ∈ L.toFinset, ((B.filter fun e' ↦ hEdge e' = hEdge x).card + 2) := by
  induction L generalizing tbl ops with
  | nil => simp [hwf]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxB : x ∈ B := hLB x List.mem_cons_self
    have hxsB : ∀ y ∈ xs, y ∈ B := fun y hy ↦ hLB y (List.mem_cons_of_mem _ hy)
    have hwf1 : (tbl.insertUnitCost hEdge x).1.WellFormed hEdge :=
      tbl.insertUnitCost_wellFormed hEdge hwf x
    have hkey1 : (tbl.insertUnitCost hEdge x).1.keyFinset = insert x tbl.keyFinset :=
      tbl.insertUnitCost_keyFinset hEdge hwf x
    have hsub1 : (tbl.insertUnitCost hEdge x).1.keyFinset ⊆ B := by
      rw [hkey1]; exact Finset.insert_subset_iff.mpr ⟨hxB, hsub⟩
    have hcost1 : (tbl.insertUnitCost hEdge x).2 ≤
        (B.filter fun e' ↦ hEdge e' = hEdge x).card + 2 := by
      refine (tbl.insertUnitCost_le hEdge x).trans ?_
      rw [BucketMap.bucket_length_eq_filter_card hwf]
      exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) 2
    obtain ⟨ih_wf, ih_key, ih_cost⟩ :=
      ih hnd.2 hxsB (tbl.insertUnitCost hEdge x).1 (ops + (tbl.insertUnitCost hEdge x).2)
        hwf1 hsub1
    simp only [List.foldl_cons, List.toFinset_cons]
    refine ⟨ih_wf, ?_, ?_⟩
    · rw [ih_key, hkey1]
      ext z; simp
    · rw [Finset.sum_insert (by simpa using hnd.1)]
      dsimp only at ih_cost ⊢
      omega

theorem extractCyclesHashAux_spec {m : ℕ} (hEdge : EdgeRecord → Fin m) (hVtx : RoleVertex → Fin m)
    (R : Finset (ℤ × ℤ)) (V₀ : Finset RoleVertex)
    (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (survivingLen idxSpace maxFuel : ℕ)
    (cycFn : EdgeRecord → List EdgeRecord)
    (hcyc_eq : ∀ e₀ ∈ boundaryRecords R,
      (traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel (pointVertex e₀.point, e₀)).1 =
        cycFn e₀)
    (hcyc_cost : ∀ e₀ ∈ boundaryRecords R,
      (traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel (pointVertex e₀.point, e₀)).2 ≤
        ((cycFn e₀).map fun x ↦
          (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex x.point)).card +
          (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex x.tail)).card + 5).sum)
    (hcyc_nd : ∀ e₀ ∈ boundaryRecords R, (cycFn e₀).Nodup)
    (hcyc_self : ∀ e₀ ∈ boundaryRecords R, e₀ ∈ cycFn e₀)
    (hcyc_sub : ∀ e₀ ∈ boundaryRecords R, (cycFn e₀).toFinset ⊆ boundaryRecords R)
    (hcyc_same : ∀ e₀ ∈ boundaryRecords R, ∀ e₁ ∈ cycFn e₀,
      (cycFn e₁).toFinset = (cycFn e₀).toFinset)
    (rem : List EdgeRecord) (used : BucketMap EdgeRecord Unit m) (outLen : ℕ)
    (hrem_nd : rem.Nodup)
    (hrem_sub : ∀ x ∈ rem, x ∈ boundaryRecords R)
    (hused_wf : used.WellFormed hEdge)
    (hused_sub : used.keyFinset ⊆ boundaryRecords R)
    (hused_closed : ∀ x ∈ used.keyFinset, (cycFn x).toFinset ⊆ used.keyFinset)
    (houtLen : outLen = used.keyFinset.card)
    (hcov : ∀ x ∈ boundaryRecords R,
      x ∈ used.keyFinset ∨ ∃ y ∈ rem, x ∈ (cycFn y).toFinset) :
    let res := extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel
      rem used outLen
    (∀ C ∈ res.1, ∃ e₀ ∈ boundaryRecords R \ used.keyFinset, C = cycFn e₀) ∧
    (∀ C ∈ res.1, C.toFinset ⊆ boundaryRecords R \ used.keyFinset) ∧
    (res.1.map List.toFinset).Pairwise Disjoint ∧
    (∀ x ∈ boundaryRecords R \ used.keyFinset, ∃! C ∈ res.1, x ∈ C) ∧
    res.2.1 ≤
      (∑ e ∈ rem.toFinset, (((boundaryRecords R).filter fun e' ↦ hEdge e' = hEdge e).card + 2)) +
      (∑ e ∈ boundaryRecords R \ used.keyFinset,
        (((boundaryRecords R).filter fun e' ↦ hEdge e' = hEdge e).card +
         (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
         (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 7)) ∧
    res.2.2 ≤ survivingLen + idxSpace + m + 2 * (boundaryRecords R).card := by
  induction rem generalizing used outLen with
  | nil =>
    simp only [extractCyclesHashAux, List.toFinset_nil, Finset.sum_empty, zero_add]
    have hall : ∀ x ∈ boundaryRecords R, x ∈ used.keyFinset := by
      intro x hx
      rcases hcov x hx with h | ⟨y, hy, _⟩
      · exact h
      · exact False.elim (by simp at hy)
    have hempty : boundaryRecords R \ used.keyFinset = ∅ := by
      ext x; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
      exact fun hx ↦ not_not.mpr (hall x hx)
    have hused_le : outLen ≤ (boundaryRecords R).card := by
      rw [houtLen]; exact Finset.card_le_card hused_sub
    refine ⟨by simp, by simp, by simp, ?_, Nat.zero_le _, by omega⟩
    intro x hx
    rw [hempty] at hx
    simp at hx
  | cons e₀ rest ih =>
    rw [List.nodup_cons] at hrem_nd
    have he₀B : e₀ ∈ boundaryRecords R := hrem_sub e₀ List.mem_cons_self
    have hrest_sub : ∀ x ∈ rest, x ∈ boundaryRecords R :=
      fun x hx ↦ hrem_sub x (List.mem_cons_of_mem _ hx)
    have hmem_cost : (used.memCost hEdge e₀).2 ≤
        ((boundaryRecords R).filter fun e' ↦ hEdge e' = hEdge e₀).card + 2 := by
      refine (used.memCost_le hEdge e₀).trans ?_
      rw [BucketMap.bucket_length_eq_filter_card hused_wf]
      exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset_filter _ hused_sub)) 2
    dsimp only [extractCyclesHashAux]
    by_cases he₀_used : e₀ ∈ used.keyFinset
    · have hmem_true : (used.memCost hEdge e₀).1 = true :=
        (BucketMap.memCost_fst_iff hEdge hused_wf e₀).mpr he₀_used
      simp only [hmem_true, ↓reduceIte]
      have hcov' : ∀ x ∈ boundaryRecords R,
          x ∈ used.keyFinset ∨ ∃ y ∈ rest, x ∈ (cycFn y).toFinset := by
        intro x hx
        rcases hcov x hx with h | ⟨y, hy, hxy⟩
        · exact Or.inl h
        · rw [List.mem_cons] at hy
          rcases hy with hy0 | hy'
          · rw [hy0] at hxy
            exact Or.inl (hused_closed e₀ he₀_used hxy)
          · exact Or.inr ⟨y, hy', hxy⟩
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ :=
        ih used outLen hrem_nd.2 hrest_sub hused_wf hused_sub hused_closed houtLen hcov'
      refine ⟨ih1, ih2, ih3, ih4, ?_, ih6⟩
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hrem_nd.1)]
      omega
    · have hmem_false : (used.memCost hEdge e₀).1 = false := by
        rw [← Bool.not_eq_true, BucketMap.memCost_fst_iff hEdge hused_wf e₀]
        exact he₀_used
      simp only [hmem_false, Bool.false_eq_true, ↓reduceIte]
      set C₀ := cycFn e₀
      have hC₀_eq : (traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel
          (pointVertex e₀.point, e₀)).1 = C₀ := hcyc_eq e₀ he₀B
      have hC₀_nd : C₀.Nodup := hcyc_nd e₀ he₀B
      have hC₀_sub : C₀.toFinset ⊆ boundaryRecords R := hcyc_sub e₀ he₀B
      have hC₀_disj : Disjoint C₀.toFinset used.keyFinset := by
        rw [Finset.disjoint_left]
        intro z hzC hzU
        have heq_z : (cycFn z).toFinset = C₀.toFinset :=
          hcyc_same e₀ he₀B z (List.mem_toFinset.mp hzC)
        have he₀_z : e₀ ∈ (cycFn z).toFinset := by
          rw [heq_z, List.mem_toFinset]; exact hcyc_self e₀ he₀B
        exact he₀_used (hused_closed z hzU he₀_z)
      have hC₀_sdiff : C₀.toFinset ⊆ boundaryRecords R \ used.keyFinset :=
        Finset.subset_sdiff.mpr ⟨hC₀_sub, hC₀_disj⟩
      set markRes := C₀.foldl
        (fun (st : BucketMap EdgeRecord Unit m × ℕ) (e : EdgeRecord) ↦
          let r := st.1.insertUnitCost hEdge e
          (r.1, st.2 + r.2))
        (used, 0)
      have hmark := foldl_insertUnitCost_spec hEdge (boundaryRecords R) C₀ hC₀_nd
        (fun x hx ↦ hC₀_sub (List.mem_toFinset.mpr hx)) used 0 hused_wf hused_sub
      have hused'_wf : markRes.1.WellFormed hEdge := hmark.1
      have hused'_key : markRes.1.keyFinset = used.keyFinset ∪ C₀.toFinset := hmark.2.1
      have hused'_sub : markRes.1.keyFinset ⊆ boundaryRecords R := by
        rw [hused'_key]; exact Finset.union_subset hused_sub hC₀_sub
      have hused'_closed : ∀ x ∈ markRes.1.keyFinset, (cycFn x).toFinset ⊆ markRes.1.keyFinset := by
        intro x hx
        rw [hused'_key, Finset.mem_union] at hx
        rw [hused'_key]
        rcases hx with hxU | hxC
        · exact (hused_closed x hxU).trans Finset.subset_union_left
        · rw [hcyc_same e₀ he₀B x (List.mem_toFinset.mp hxC)]
          exact Finset.subset_union_right
      have houtLen' : outLen + C₀.length = markRes.1.keyFinset.card := by
        rw [houtLen, ← List.toFinset_card_of_nodup hC₀_nd, hused'_key,
          Finset.card_union_of_disjoint hC₀_disj.symm]
      have hcov' : ∀ x ∈ boundaryRecords R,
          x ∈ markRes.1.keyFinset ∨ ∃ y ∈ rest, x ∈ (cycFn y).toFinset := by
        intro x hx
        rcases hcov x hx with hxU | ⟨y, hy, hxy⟩
        · exact Or.inl (by rw [hused'_key]; exact Finset.mem_union_left _ hxU)
        · rw [List.mem_cons] at hy
          rcases hy with hy0 | hy'
          · rw [hy0] at hxy
            exact Or.inl (by rw [hused'_key]; exact Finset.mem_union_right _ hxy)
          · exact Or.inr ⟨y, hy', hxy⟩
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ :=
        ih markRes.1 (outLen + C₀.length) hrem_nd.2 hrest_sub
          hused'_wf hused'_sub hused'_closed houtLen' hcov'
      have hsdiff_eq : boundaryRecords R \ markRes.1.keyFinset =
          (boundaryRecords R \ used.keyFinset) \ C₀.toFinset := by
        rw [hused'_key]; ext x; simp; tauto
      have hsdiff_sub : boundaryRecords R \ markRes.1.keyFinset ⊆
          boundaryRecords R \ used.keyFinset := by
        rw [hsdiff_eq]; exact Finset.sdiff_subset
      have htrace_cost : (traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel
          (pointVertex e₀.point, e₀)).2 ≤
          ∑ x ∈ C₀.toFinset,
            ((V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex x.point)).card +
             (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex x.tail)).card + 5) := by
        rw [← list_map_sum_eq_toFinset hC₀_nd]
        exact hcyc_cost e₀ he₀B
      have hsum_cyc :
          (traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel
            (pointVertex e₀.point, e₀)).2 + markRes.2 ≤
          ∑ e ∈ C₀.toFinset,
            (((boundaryRecords R).filter fun e' ↦ hEdge e' = hEdge e).card +
             (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
             (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 7) := by
        have hsum_add :
            (∑ x ∈ C₀.toFinset,
              ((V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex x.point)).card +
               (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex x.tail)).card + 5)) +
            (∑ x ∈ C₀.toFinset,
              (((boundaryRecords R).filter fun e' ↦ hEdge e' = hEdge x).card + 2)) =
            ∑ e ∈ C₀.toFinset,
              (((boundaryRecords R).filter fun e' ↦ hEdge e' = hEdge e).card +
               (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
               (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 7) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ by omega
        have hmark_le : markRes.2 ≤ ∑ x ∈ C₀.toFinset,
            (((boundaryRecords R).filter fun e' ↦ hEdge e' = hEdge x).card + 2) := by
          simpa [zero_add] using hmark.2.2
        omega
      have hsum_split := Finset.sum_sdiff hC₀_sdiff
        (f := fun e : EdgeRecord ↦
          ((boundaryRecords R).filter fun e' ↦ hEdge e' = hEdge e).card +
          (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
          (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 7)
      have hmark_space :
          survivingLen + idxSpace + (m + markRes.1.entryCount) + (outLen + C₀.length) ≤
            survivingLen + idxSpace + m + 2 * (boundaryRecords R).card := by
        rw [BucketMap.entryCount_eq_keyFinset_card hused'_wf, houtLen']
        have hle := Finset.card_le_card hused'_sub
        omega
      simp only [hC₀_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro C hC
        rw [List.mem_cons] at hC
        rcases hC with rfl | hC'
        · exact ⟨e₀, Finset.mem_sdiff.mpr ⟨he₀B, he₀_used⟩, rfl⟩
        · obtain ⟨e₁, he₁, hCeq⟩ := ih1 C hC'
          exact ⟨e₁, hsdiff_sub he₁, hCeq⟩
      · intro C hC
        rw [List.mem_cons] at hC
        rcases hC with rfl | hC'
        · exact hC₀_sdiff
        · exact (ih2 C hC').trans hsdiff_sub
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun S hS ↦ ?_, ih3⟩
        rw [List.mem_map] at hS
        rcases hS with ⟨C', hC'mem, rfl⟩
        rw [Finset.disjoint_left]
        intro z hz₀ hz'
        have hz_sdiff : z ∈ boundaryRecords R \ markRes.1.keyFinset := ih2 C' hC'mem hz'
        rw [Finset.mem_sdiff, hused'_key, Finset.mem_union] at hz_sdiff
        exact hz_sdiff.2 (Or.inr hz₀)
      · intro x hx
        by_cases hxC₀ : x ∈ C₀
        · refine ⟨cycFn e₀, ⟨List.mem_cons_self, hxC₀⟩, ?_⟩
          rintro C ⟨hCmem, hxC⟩
          rw [List.mem_cons] at hCmem
          rcases hCmem with rfl | hC'
          · exact rfl
          · exfalso
            have hx_sdiff := ih2 C hC' (List.mem_toFinset.mpr hxC)
            rw [Finset.mem_sdiff, hused'_key, Finset.mem_union, List.mem_toFinset] at hx_sdiff
            exact hx_sdiff.2 (Or.inr hxC₀)
        · have hx_sdiff' : x ∈ boundaryRecords R \ markRes.1.keyFinset := by
            rw [hsdiff_eq, Finset.mem_sdiff, List.mem_toFinset]
            exact ⟨hx, hxC₀⟩
          obtain ⟨C', ⟨hC'mem, hxC'⟩, hC'uniq⟩ := ih4 x hx_sdiff'
          refine ⟨C', ⟨List.mem_cons_of_mem _ hC'mem, hxC'⟩, ?_⟩
          rintro C ⟨hCmem, hxC⟩
          rw [List.mem_cons] at hCmem
          rcases hCmem with rfl | hC''
          · exact absurd hxC hxC₀
          · exact hC'uniq C ⟨hC'', hxC⟩
      · rw [List.toFinset_cons, Finset.sum_insert (by simpa using hrem_nd.1), ← hsum_split]
        rw [hsdiff_eq] at ih5
        change (used.memCost hEdge e₀).2 +
          (traceLoopHash hVtx idxTbl (pointVertex e₀.point) maxFuel
            (pointVertex e₀.point, e₀)).2 +
          markRes.2 +
          (extractCyclesHashAux hEdge hVtx idxTbl survivingLen idxSpace maxFuel rest
            markRes.1 (outLen + C₀.length)).2.1 ≤ _
        omega
      · exact max_le hmark_space ih6

theorem extractCyclesHash_peak_eq {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (hVtx : RoleVertex → Fin m) (idxTbl : BucketMap RoleVertex (List EdgeRecord) m)
    (surviving : List EdgeRecord) :
    (extractCyclesHashAux hEdge hVtx idxTbl surviving.length
      (m + idxTbl.entryCount + idxTbl.totalListSize) surviving.length
      surviving (BucketMap.empty m) 0).2.2 =
      (extractCyclesHash hEdge hVtx idxTbl surviving).2.2 := rfl

theorem extractCyclesHash_expected_ops_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {cells : List (ℤ × ℤ)} (hne : cells ≠ [])
    {hEdge : Ω₁ → EdgeRecord → Fin (hashBucketCount cells)}
    {hVtx : Ω₂ → RoleVertex → Fin (hashBucketCount cells)}
    (hunivE : IsUniversalOn (candidateEdgeRecords cells) (hashBucketCount cells) hEdge)
    (hunivV : IsUniversalOn (candidateRoleVertices cells) (hashBucketCount cells) hVtx)
    (ops : Ω₁ × Ω₂ → ℕ)
    (hops : ∀ ω : Ω₁ × Ω₂,
      let B := boundaryRecords cells.toFinset
      let V₀ := activeEndpoints B
      ops ω ≤ ∑ e ∈ B,
        (2 * (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
         (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
         (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 9)) :
    expectedNat ops ≤ 19 * ((boundaryRecords cells.toFinset).card : ℝ) := by
  have hΩ₁ := hunivE.nonempty
  have hΩ₂ := hunivV.nonempty
  let m := hashBucketCount cells
  have hm : 0 < m := hashBucketCount_pos cells
  have hm_eq : m = 6 * cells.length := hashBucketCount_eq_of_ne_nil hne
  let B := boundaryRecords cells.toFinset
  let V₀ := activeEndpoints B
  have hB_sub : B ⊆ candidateEdgeRecords cells := boundaryRecords_subset_candidateEdgeRecords cells
  have hV₀_sub : V₀ ⊆ candidateRoleVertices cells := by
    intro v hv
    rw [mem_activeEndpoints_iff] at hv
    rcases hv with ⟨e, he, hve⟩
    have heC := hB_sub he
    rw [mem_edgeRecordSym2_iff] at hve
    rcases hve with rfl | rfl
    · exact (endpoints_mem_candidateRoleVertices heC).1
    · exact (endpoints_mem_candidateRoleVertices heC).2
  have hB_card : B.card ≤ 6 * cells.length :=
    (Finset.card_le_card hB_sub).trans (card_candidateEdgeRecords_le cells)
  have hV₀_card : V₀.card ≤ 12 * cells.length :=
    (Finset.card_le_card hV₀_sub).trans (card_candidateRoleVertices_le cells)
  have hterm : ∀ e ∈ B,
      expectedNat (fun ω : Ω₁ × Ω₂ ↦
        2 * (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
        (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
        (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 9) ≤ 19 := by
    intro e he
    have heC := hB_sub he
    have hpC := (endpoints_mem_candidateRoleVertices heC).1
    have htC := (endpoints_mem_candidateRoleVertices heC).2
    have hE_exp : expectedNat (fun ω₁ : Ω₁ ↦
        (B.filter fun e' ↦ hEdge ω₁ e' = hEdge ω₁ e).card) ≤ 2 := by
      refine (expected_filter_hash_card_le hm hunivE hB_sub heC).trans ?_
      have hlen : (0 : ℝ) < cells.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
      have hmR : (m : ℝ) = 6 * cells.length := by exact_mod_cast hm_eq
      have hBR : (B.card : ℝ) ≤ 6 * cells.length := by exact_mod_cast hB_card
      rw [hmR]
      linarith [div_le_one_of_le₀ hBR (by positivity)]
    have hp_exp : expectedNat (fun ω₂ : Ω₂ ↦
        (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card) ≤ 3 := by
      refine (expected_filter_hash_card_le hm hunivV hV₀_sub hpC).trans ?_
      have hlen : (0 : ℝ) < cells.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
      have hmR : (m : ℝ) = 6 * cells.length := by exact_mod_cast hm_eq
      have hVR : (V₀.card : ℝ) ≤ 12 * cells.length := by exact_mod_cast hV₀_card
      have hdiv : (V₀.card : ℝ) / (6 * (cells.length : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [hmR]
      linarith
    have ht_exp : expectedNat (fun ω₂ : Ω₂ ↦
        (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card) ≤ 3 := by
      refine (expected_filter_hash_card_le hm hunivV hV₀_sub htC).trans ?_
      have hlen : (0 : ℝ) < cells.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
      have hmR : (m : ℝ) = 6 * cells.length := by exact_mod_cast hm_eq
      have hVR : (V₀.card : ℝ) ≤ 12 * cells.length := by exact_mod_cast hV₀_card
      have hdiv : (V₀.card : ℝ) / (6 * (cells.length : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [hmR]
      linarith
    have hE2 : (fun ω : Ω₁ × Ω₂ ↦
        2 * (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
        (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
        (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 9) =
      (fun ω : Ω₁ × Ω₂ ↦
        (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
        (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
        (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
        (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 9) := by
      funext ω; omega
    rw [hE2, expectedNat_add, expectedNat_add, expectedNat_add, expectedNat_add,
      expectedNat_const,
      expectedNat_prod_left (fun ω₁ : Ω₁ ↦
        (B.filter fun e' ↦ hEdge ω₁ e' = hEdge ω₁ e).card),
      expectedNat_prod_right (fun ω₂ : Ω₂ ↦
        (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card),
      expectedNat_prod_right (fun ω₂ : Ω₂ ↦
        (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card)]
    push_cast
    linarith
  have hsum_comm :
      expectedNat (fun ω : Ω₁ × Ω₂ ↦ ∑ e ∈ B,
        (2 * (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
         (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
         (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 9)) =
        ∑ e ∈ B, expectedNat (fun ω : Ω₁ × Ω₂ ↦
          2 * (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
          (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
          (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 9) := by
    rw [expectedNat_sum]
  calc
    expectedNat ops
      ≤ expectedNat (fun ω : Ω₁ × Ω₂ ↦ ∑ e ∈ B,
          (2 * (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
           (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
           (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 9)) :=
        expectedNat_mono hops
    _ = ∑ e ∈ B, expectedNat (fun ω : Ω₁ × Ω₂ ↦
          2 * (B.filter fun e' ↦ hEdge ω.1 e' = hEdge ω.1 e).card +
          (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
          (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 9) :=
        hsum_comm
    _ ≤ ∑ _e ∈ B, (19 : ℝ) := Finset.sum_le_sum hterm
    _ = 19 * (B.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

end HashStage4

end Papers.arxiv_2610_25451

