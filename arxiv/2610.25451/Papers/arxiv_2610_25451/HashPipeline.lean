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

public import Papers.arxiv_2610_25451.BoundaryCycles
public import Papers.arxiv_2610_25451.HashDictionary

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable Hash-Table Stages 1--3 and Candidate Coordinate Encodings

Computable hash-bucket realization of Stages 1--3 of the indexed boundary extraction algorithm:
- `intToNatZigZag`, `edgeRecordCode`, `roleVertexCode`: $O(1)$ injective integer encodings for
  Carter--Wegman universal hashing of `EdgeRecord` and `RoleVertex`.
- `hashBucketCount`, `candidateEdgeRecords`, `candidateRoleVertices`: deterministic table sizing
  and key universes for `cells : List (ℤ × ℤ)`.
- `dictStageHash`: executable Stages 1--2 hash-table symmetric-difference cancellation and bucket
  flattening, with exact correctness (`boundaryRecords cells.toFinset`), live space, and expected
  operation bounds under any universal hash family.
- `buildEndpointIndexHash`: executable Stage 3 role-qualified endpoint incidence hash table with
  simultaneous live-boundary-edge space accounting and expected $O(b)$ construction time.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Indexed extraction and complexity"
  (Steps 1--3 and Theorem "Indexed extraction").
-/

public section

namespace Papers.arxiv_2610_25451

section CoordinateEncodingsAndUniverses

/-- Computable zigzag bijection `ℤ → ℕ` for $O(1)$ arithmetic key encoding. -/
@[expose]
def intToNatZigZag (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem intToNatZigZag_injective : Function.Injective intToNatZigZag := by
  intro a b hab
  unfold intToNatZigZag at hab
  split_ifs at hab with ha hb hb
  · omega
  · have hpos : 0 < (-b).toNat := by omega
    omega
  · have hpos : 0 < (-a).toNat := by omega
    omega
  · have ha1 : 0 < (-a).toNat := by omega
    have hb1 : 0 < (-b).toNat := by omega
    omega

/-- Computable $O(1)$ injective `ℕ`-encoding of an `EdgeRecord`. -/
@[expose]
def edgeRecordCode (e : EdgeRecord) : ℕ :=
  Nat.pair
    (Nat.pair (intToNatZigZag e.point.1) (intToNatZigZag e.point.2))
    (Nat.pair (intToNatZigZag e.tail.1) (intToNatZigZag e.tail.2))

theorem edgeRecordCode_injective : Function.Injective edgeRecordCode := by
  intro e₁ e₂ h
  unfold edgeRecordCode at h
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair, Nat.pair_eq_pair] at h
  rcases h with ⟨⟨hp1, hp2⟩, ⟨ht1, ht2⟩⟩
  ext
  · exact intToNatZigZag_injective hp1
  · exact intToNatZigZag_injective hp2
  · exact intToNatZigZag_injective ht1
  · exact intToNatZigZag_injective ht2

/-- Computable $O(1)$ injective `ℕ`-encoding of a `RoleVertex`. -/
@[expose]
def roleVertexCode (w : RoleVertex) : ℕ :=
  Nat.pair
    (match w.role with | .point => 0 | .tail => 1)
    (Nat.pair (intToNatZigZag w.coord.1) (intToNatZigZag w.coord.2))

theorem roleVertexCode_injective : Function.Injective roleVertexCode := by
  intro w₁ w₂ h
  unfold roleVertexCode at h
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h
  rcases h with ⟨hr, hc1, hc2⟩
  have hrole : w₁.role = w₂.role := by
    cases h1 : w₁.role <;> cases h2 : w₂.role <;> simp_all
  ext
  · exact hrole
  · exact intToNatZigZag_injective hc1
  · exact intToNatZigZag_injective hc2

/-- Bucket count `m = max 1 (6 * cells.length)` for hash tables on `cells`. -/
@[expose]
def hashBucketCount (cells : List (ℤ × ℤ)) : ℕ :=
  max 1 (6 * cells.length)

theorem hashBucketCount_pos (cells : List (ℤ × ℤ)) : 0 < hashBucketCount cells := by
  simp [hashBucketCount]

theorem hashBucketCount_eq_of_ne_nil {cells : List (ℤ × ℤ)} (hne : cells ≠ []) :
    hashBucketCount cells = 6 * cells.length := by
  have hlen : 0 < cells.length := List.length_pos_of_ne_nil hne
  simp only [hashBucketCount]
  omega

/-- Finite universe of all candidate `EdgeRecord`s generated from `cells`. -/
def candidateEdgeRecords (cells : List (ℤ × ℤ)) : Finset EdgeRecord :=
  cells.toFinset.biUnion fun c ↦ cellRecordsFinset c.1 c.2

theorem mem_candidateEdgeRecords_iff (cells : List (ℤ × ℤ)) (e : EdgeRecord) :
    e ∈ candidateEdgeRecords cells ↔ ∃ c ∈ cells, e ∈ cellRecordsFinset c.1 c.2 := by
  rw [candidateEdgeRecords, Finset.mem_biUnion (b := e)]
  simp only [List.mem_toFinset]

theorem card_candidateEdgeRecords_le (cells : List (ℤ × ℤ)) :
    (candidateEdgeRecords cells).card ≤ 6 * cells.length := by
  calc
    (candidateEdgeRecords cells).card
      ≤ ∑ _c ∈ cells.toFinset, 6 := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦ ?_)
          exact (cellRecordsFinset_card c.1 c.2).le
    _ = 6 * cells.toFinset.card := by simp [mul_comm]
    _ ≤ 6 * cells.length := Nat.mul_le_mul_left 6 (List.toFinset_card_le cells)

theorem boundaryRecords_subset_candidateEdgeRecords (cells : List (ℤ × ℤ)) :
    boundaryRecords cells.toFinset ⊆ candidateEdgeRecords cells := by
  intro e he
  rw [boundaryRecords_def, Finset.mem_filter] at he
  exact he.1

/-- Finite universe of all candidate `RoleVertex` endpoints from `cells`. -/
def candidateRoleVertices (cells : List (ℤ × ℤ)) : Finset RoleVertex :=
  (candidateEdgeRecords cells).biUnion fun e ↦ {pointVertex e.point, tailVertex e.tail}

theorem card_candidateRoleVertices_le (cells : List (ℤ × ℤ)) :
    (candidateRoleVertices cells).card ≤ 12 * cells.length := by
  calc
    (candidateRoleVertices cells).card
      ≤ ∑ e ∈ candidateEdgeRecords cells, ({pointVertex e.point, tailVertex e.tail} :
          Finset RoleVertex).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ candidateEdgeRecords cells, 2 :=
        Finset.sum_le_sum fun e _ ↦ Finset.card_le_two
    _ = 2 * (candidateEdgeRecords cells).card := by simp [mul_comm]
    _ ≤ 2 * (6 * cells.length) := Nat.mul_le_mul_left 2 (card_candidateEdgeRecords_le cells)
    _ = 12 * cells.length := by ring

theorem endpoints_mem_candidateRoleVertices {cells : List (ℤ × ℤ)} {e : EdgeRecord}
    (he : e ∈ candidateEdgeRecords cells) :
    pointVertex e.point ∈ candidateRoleVertices cells ∧
      tailVertex e.tail ∈ candidateRoleVertices cells := by
  simp only [candidateRoleVertices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩⟩

end CoordinateEncodingsAndUniverses

section HashStage12

private def toggleSet (S : Finset EdgeRecord) (e : EdgeRecord) : Finset EdgeRecord :=
  if e ∈ S then S.erase e else insert e S

private lemma mem_toggleSet_iff (S : Finset EdgeRecord) (e x : EdgeRecord) :
    x ∈ toggleSet S e ↔ (x ∈ S ↔ x ≠ e) := by
  unfold toggleSet
  split_ifs with he
  · rw [Finset.mem_erase, and_comm]
    constructor
    · rintro ⟨hx, hne⟩; exact ⟨fun _ ↦ hne, fun _ ↦ hx⟩
    · intro h
      refine ⟨?_, fun hxeq ↦ ?_⟩
      · by_cases hxeq : x = e
        · subst hxeq; exact he
        · exact h.2 hxeq
      · subst hxeq; exact (h.1 he) rfl
  · rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact ⟨fun h ↦ absurd h he, fun h ↦ absurd rfl h⟩
      · have hne : x ≠ e := fun h ↦ by subst h; exact he hx
        exact ⟨fun _ ↦ hne, fun _ ↦ hx⟩
    · intro h
      by_cases hxeq : x = e
      · exact Or.inl hxeq
      · exact Or.inr (h.2 hxeq)

private lemma foldl_toggleSet_of_nodup {L : List EdgeRecord} (hnd : L.Nodup)
    (S : Finset EdgeRecord) (x : EdgeRecord) :
    x ∈ L.foldl toggleSet S ↔ (x ∈ S ↔ x ∉ L) := by
  induction L generalizing S with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2, mem_toggleSet_iff]
    by_cases hxa : x = a
    · subst hxa; simp [hnd.1]
    · simp [hxa]

private lemma foldl_toggleCellSet_of_nodup {L : List (ℤ × ℤ)} (hnd : L.Nodup)
    (S : Finset EdgeRecord) (x : EdgeRecord) :
    x ∈ L.foldl (fun acc c ↦
      ((List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleSet acc) S ↔
      (x ∈ S ↔ Even (L.countP fun c ↦ decide (x ∈ cellRecordsFinset c.1 c.2))) := by
  induction L generalizing S with
  | nil => simp
  | cons c t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2]
    have hnd_cell : ((List.finRange 6).map (cellRecord c.1 c.2)).Nodup :=
      (List.nodup_finRange 6).map (cellRecord_injective_side c.1 c.2)
    rw [foldl_toggleSet_of_nodup hnd_cell]
    have hmem_cell : x ∈ (List.finRange 6).map (cellRecord c.1 c.2) ↔
        x ∈ cellRecordsFinset c.1 c.2 := by
      simp [cellRecordsFinset_def]
    rw [hmem_cell]
    by_cases hx : x ∈ cellRecordsFinset c.1 c.2
    · simp only [hx, decide_true, List.countP_cons_of_pos, Nat.even_add_one, not_true_eq_false,
        iff_false]
      exact not_iff_comm.trans iff_comm
    · simp only [hx, decide_false, Bool.false_eq_true, not_false_eq_true, List.countP_cons_of_neg,
        iff_true]

private lemma foldl_toggleCellSet_eq_boundaryRecords {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    cells.foldl (fun acc c ↦
      ((List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleSet acc) ∅ =
      boundaryRecords cells.toFinset := by
  ext x
  rw [foldl_toggleCellSet_of_nodup hnd]
  simp only [Finset.notMem_empty, false_iff]
  rw [mem_boundaryRecords_iff_count_odd]
  have hcount :
      (cells.countP fun c ↦ decide (x ∈ cellRecordsFinset c.1 c.2)) =
        Multiset.count x (cellRecordMultiset cells.toFinset) := by
    rw [count_cellRecordMultiset_eq_card, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
    simp only [decide_eq_true_eq]
  rw [hcount, Nat.even_iff]
  omega

/-- Single executable Stage 2 hash-dictionary toggle step updating `(table, ops, peakSpace)`. -/
@[expose]
def toggleRecordHash {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (st : BucketMap EdgeRecord Unit m × ℕ × ℕ) (e : EdgeRecord) :
    BucketMap EdgeRecord Unit m × ℕ × ℕ :=
  let res := st.1.toggleCost hEdge e
  let space := m + res.1.entryCount
  (res.1, st.2.1 + res.2, max st.2.2 space)

/-- Executable Stages 1--2 processing of one cell `(x, y)` into the hash dictionary. -/
@[expose]
def toggleCellRecordsHash {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (st : BucketMap EdgeRecord Unit m × ℕ × ℕ) (c : ℤ × ℤ) :
    BucketMap EdgeRecord Unit m × ℕ × ℕ :=
  (List.finRange 6).foldl (fun acc i ↦ toggleRecordHash hEdge acc (cellRecord c.1 c.2 i)) st

/-- Executable Stages 1--2 returning `(survivingBoundaryRecords, dictOps, peakSpace)`. -/
@[expose]
def dictStageHash {m : ℕ} (hEdge : EdgeRecord → Fin m) (cells : List (ℤ × ℤ)) :
    List EdgeRecord × ℕ × ℕ :=
  let st := cells.foldl (toggleCellRecordsHash hEdge) (BucketMap.empty m, 0, m)
  let surviving := st.1.entries.map Prod.fst
  let ops := st.2.1 + (m + surviving.length)
  (surviving, ops, st.2.2)

theorem toggleRecordHash_eq {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (st : BucketMap EdgeRecord Unit m × ℕ × ℕ) (e : EdgeRecord) :
    toggleRecordHash hEdge st e =
      ((st.1.toggleCost hEdge e).1, st.2.1 + (st.1.toggleCost hEdge e).2,
        max st.2.2 (m + (st.1.toggleCost hEdge e).1.entryCount)) := rfl

theorem toggleCellRecordsHash_eq {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (st : BucketMap EdgeRecord Unit m × ℕ × ℕ) (c : ℤ × ℤ) :
    toggleCellRecordsHash hEdge st c =
      ((List.finRange 6).map (cellRecord c.1 c.2)).foldl (toggleRecordHash hEdge) st := by
  rw [toggleCellRecordsHash, List.foldl_map (g := toggleRecordHash hEdge)]

theorem dictStageHash_ops_eq {m : ℕ} (hEdge : EdgeRecord → Fin m) (cells : List (ℤ × ℤ)) :
    (dictStageHash hEdge cells).2.1 =
      (cells.foldl (toggleCellRecordsHash hEdge) (BucketMap.empty m, 0, m)).2.1 +
        (m + (dictStageHash hEdge cells).1.length) := rfl

private lemma foldl_toggleRecordHash_spec {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (rs : List EdgeRecord) (tbl : BucketMap EdgeRecord Unit m) (ops peak : ℕ)
    (hwf : tbl.WellFormed hEdge) (M : ℕ) (hM : tbl.keyFinset.card + rs.length ≤ M) :
    let res := rs.foldl (toggleRecordHash hEdge) (tbl, ops, peak)
    res.1.WellFormed hEdge ∧
    res.1.keyFinset = rs.foldl toggleSet tbl.keyFinset ∧
    res.2.2 ≤ max peak (m + M) := by
  induction rs generalizing tbl ops peak with
  | nil =>
    simp only [List.foldl_nil]
    exact ⟨hwf, trivial, le_max_left _ _⟩
  | cons e rest ih =>
    simp only [List.foldl_cons, List.length_cons] at hM ⊢
    dsimp only [toggleRecordHash]
    have hwf' := tbl.toggleCost_wellFormed hEdge hwf e
    have hkey' := tbl.toggleCost_keyFinset hEdge hwf e
    have hcard' : (tbl.toggleCost hEdge e).1.keyFinset.card ≤ tbl.keyFinset.card + 1 := by
      rw [hkey']
      split_ifs
      · exact Finset.card_erase_le.trans (Nat.le_succ _)
      · exact Finset.card_insert_le _ _
    have hM' : (tbl.toggleCost hEdge e).1.keyFinset.card + rest.length ≤ M := by omega
    have hent : (tbl.toggleCost hEdge e).1.entryCount ≤ M := by
      rw [BucketMap.entryCount_eq_keyFinset_card hwf']
      omega
    obtain ⟨hwf_fin, hkey_fin, hpeak_fin⟩ :=
      ih (tbl.toggleCost hEdge e).1 (ops + (tbl.toggleCost hEdge e).2)
        (max peak (m + (tbl.toggleCost hEdge e).1.entryCount)) hwf' hM'
    refine ⟨hwf_fin, ?_, ?_⟩
    · rw [hkey_fin, hkey']
      rfl
    · refine hpeak_fin.trans (max_le (max_le (le_max_left _ _) ?_) (le_max_right _ _))
      exact le_max_of_le_right (Nat.add_le_add_left hent m)

private lemma foldl_toggleCellRecords_eq_flatMap {α : Type*} (cells : List (ℤ × ℤ))
    (f : α → EdgeRecord → α) (init : α) :
    cells.foldl (fun st c ↦ (List.finRange 6).foldl (fun acc i ↦ f acc (cellRecord c.1 c.2 i)) st)
        init =
      (cells.flatMap fun c ↦ (List.finRange 6).map (cellRecord c.1 c.2)).foldl f init := by
  induction cells generalizing init with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, List.foldl_map]
    exact ih _

private lemma flatMap_cellRecords_length (cells : List (ℤ × ℤ)) :
    (cells.flatMap fun c ↦ (List.finRange 6).map (cellRecord c.1 c.2)).length =
      6 * cells.length := by
  induction cells with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
      List.length_cons]
    ring

private lemma flatMap_cellRecords_mem_candidate {cells : List (ℤ × ℤ)} {e : EdgeRecord}
    (he : e ∈ cells.flatMap fun c ↦ (List.finRange 6).map (cellRecord c.1 c.2)) :
    e ∈ candidateEdgeRecords cells := by
  rw [List.mem_flatMap] at he
  rcases he with ⟨c, hc, hec⟩
  rw [List.mem_map] at hec
  rcases hec with ⟨i, _, rfl⟩
  rw [candidateEdgeRecords, Finset.mem_biUnion]
  exact ⟨c, List.mem_toFinset.mpr hc, (mem_cellRecordsFinset_iff c.1 c.2 _).mpr ⟨i, rfl⟩⟩

private lemma dictStageHash_spec_aux {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (cells : List (ℤ × ℤ)) :
    let st := cells.foldl (toggleCellRecordsHash hEdge) (BucketMap.empty m, 0, m)
    st.1.WellFormed hEdge ∧
    st.1.keyFinset =
      (cells.flatMap fun c ↦ (List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleSet
        (BucketMap.empty (K := EdgeRecord) (V := Unit) m).keyFinset ∧
    st.2.2 ≤ max m (m + 6 * cells.length) := by
  have hst : cells.foldl (toggleCellRecordsHash hEdge) (BucketMap.empty m, 0, m) =
      (cells.flatMap fun c ↦ (List.finRange 6).map (cellRecord c.1 c.2)).foldl
        (toggleRecordHash hEdge) (BucketMap.empty m, 0, m) :=
    foldl_toggleCellRecords_eq_flatMap cells (toggleRecordHash hEdge) (BucketMap.empty m, 0, m)
  dsimp only
  rw [hst]
  exact foldl_toggleRecordHash_spec hEdge
    (cells.flatMap fun c ↦ (List.finRange 6).map (cellRecord c.1 c.2))
    (BucketMap.empty m) 0 m (BucketMap.wellFormed_empty hEdge) (6 * cells.length)
    (by simp only [BucketMap.keyFinset_empty, Finset.card_empty, zero_add,
      flatMap_cellRecords_length, le_refl])

theorem dictStageHash_surviving_nodup {m : ℕ} (hEdge : EdgeRecord → Fin m)
    (cells : List (ℤ × ℤ)) : (dictStageHash hEdge cells).1.Nodup :=
  BucketMap.entries_keys_nodup (dictStageHash_spec_aux hEdge cells).1

theorem dictStageHash_surviving_toFinset {m : ℕ} (hEdge : EdgeRecord → Fin m)
    {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    (dictStageHash hEdge cells).1.toFinset = boundaryRecords cells.toFinset := by
  have hspec := dictStageHash_spec_aux hEdge cells
  have hfold :
      (cells.flatMap fun c ↦ (List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleSet
        (BucketMap.empty (K := EdgeRecord) (V := Unit) m).keyFinset =
        boundaryRecords cells.toFinset := by
    rw [BucketMap.keyFinset_empty, ← foldl_toggleCellRecords_eq_flatMap (f := toggleSet)]
    have hinner : (fun (st : Finset EdgeRecord) (c : ℤ × ℤ) ↦
        (List.finRange 6).foldl (fun acc i ↦ toggleSet acc (cellRecord c.1 c.2 i)) st) =
        (fun (acc : Finset EdgeRecord) (c : ℤ × ℤ) ↦
          ((List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleSet acc) := by
      funext st c
      simp [List.foldl_map]
    rw [hinner]
    exact foldl_toggleCellSet_eq_boundaryRecords hnd
  rw [dictStageHash]
  dsimp only
  rw [← BucketMap.keyFinset_def]
  exact hspec.2.1.trans hfold

theorem dictStageHash_surviving_length {m : ℕ} (hEdge : EdgeRecord → Fin m)
    {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    (dictStageHash hEdge cells).1.length = (boundaryRecords cells.toFinset).card := by
  rw [← List.toFinset_card_of_nodup (dictStageHash_surviving_nodup hEdge cells),
    dictStageHash_surviving_toFinset hEdge hnd]

theorem dictStageHash_peak_le {m : ℕ} (hEdge : EdgeRecord → Fin m) (cells : List (ℤ × ℤ)) :
    (dictStageHash hEdge cells).2.2 ≤ m + 6 * cells.length := by
  have hspec := dictStageHash_spec_aux hEdge cells
  have hle : m ≤ m + 6 * cells.length := Nat.le_add_right _ _
  exact hspec.2.2.trans (max_le hle le_rfl)

private lemma expected_foldl_toggleRecordHash_le {Ω : Type*} [Fintype Ω] {m : ℕ} (hm : 0 < m)
    {U : Finset EdgeRecord} {h : Ω → EdgeRecord → Fin m} (huniv : IsUniversalOn U m h)
    (rs : List EdgeRecord) (hrs : ∀ e ∈ rs, e ∈ U)
    (tbl : Ω → BucketMap EdgeRecord Unit m) (S₀ : Finset EdgeRecord) (hS₀ : S₀ ⊆ U)
    (hwf : ∀ ω, (tbl ω).WellFormed (h ω)) (hkey : ∀ ω, (tbl ω).keyFinset = S₀)
    (M : ℕ) (hM : S₀.card + rs.length ≤ M) (ops₀ peak₀ : Ω → ℕ) :
    expectedNat (fun ω ↦
      (rs.foldl (fun st e ↦ toggleRecordHash (h ω) st e) (tbl ω, ops₀ ω, peak₀ ω)).2.1) ≤
      expectedNat ops₀ + (rs.length : ℝ) * (3 + (M : ℝ) / m) := by
  have hΩ := huniv.nonempty
  induction rs generalizing tbl S₀ ops₀ peak₀ with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | cons e rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hM ⊢
    have heU : e ∈ U := hrs e List.mem_cons_self
    have hrestU : ∀ x ∈ rest, x ∈ U := fun x hx ↦ hrs x (List.mem_cons_of_mem _ hx)
    have hwf' : ∀ ω, ((tbl ω).toggleCost (h ω) e).1.WellFormed (h ω) :=
      fun ω ↦ (tbl ω).toggleCost_wellFormed (h ω) (hwf ω) e
    let S' : Finset EdgeRecord := toggleSet S₀ e
    have hS' : S' ⊆ U := by
      intro x hx
      rw [mem_toggleSet_iff] at hx
      by_cases hxe : x = e
      · exact hxe ▸ heU
      · exact hS₀ (hx.2 hxe)
    have hkey' : ∀ ω, ((tbl ω).toggleCost (h ω) e).1.keyFinset = S' := by
      intro ω
      rw [(tbl ω).toggleCost_keyFinset (h ω) (hwf ω) e, hkey ω]
      rfl
    have hcard' : S'.card ≤ S₀.card + 1 := by
      dsimp only [S', toggleSet]
      split_ifs
      · exact Finset.card_erase_le.trans (Nat.le_succ _)
      · exact Finset.card_insert_le _ _
    have hM' : S'.card + rest.length ≤ M := by omega
    have hih := ih hrestU (fun ω ↦ ((tbl ω).toggleCost (h ω) e).1) S' hS' hwf' hkey' hM'
      (fun ω ↦ ops₀ ω + ((tbl ω).toggleCost (h ω) e).2)
      (fun ω ↦ max (peak₀ ω) (m + ((tbl ω).toggleCost (h ω) e).1.entryCount))
    have hstep : expectedNat (fun ω ↦ ((tbl ω).toggleCost (h ω) e).2) ≤ 3 + (M : ℝ) / m := by
      have hcost_le : ∀ ω, ((tbl ω).toggleCost (h ω) e).2 ≤
          (S₀.filter fun k' ↦ h ω k' = h ω e).card + 2 := by
        intro ω
        have h1 := (tbl ω).toggleCost_le (h ω) e
        rw [BucketMap.bucket_length_eq_filter_card (hwf ω) (h ω e), hkey ω] at h1
        exact h1
      have hexp1 : expectedNat (fun ω ↦ (S₀.filter fun k' ↦ h ω k' = h ω e).card + 2) ≤
          (1 + (S₀.card : ℝ) / m) + 2 := by
        rw [expectedNat_add, expectedNat_const]
        push_cast
        gcongr
        exact expected_filter_hash_card_le hm huniv hS₀ heU
      have hS₀M : (S₀.card : ℝ) ≤ M := by exact_mod_cast (by omega : S₀.card ≤ M)
      have hmpos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      calc
        expectedNat (fun ω ↦ ((tbl ω).toggleCost (h ω) e).2)
          ≤ expectedNat (fun ω ↦ (S₀.filter fun k' ↦ h ω k' = h ω e).card + 2) :=
            expectedNat_mono hcost_le
        _ ≤ (1 + (S₀.card : ℝ) / m) + 2 := hexp1
        _ ≤ 3 + (M : ℝ) / m := by
            have hdiv : (S₀.card : ℝ) / m ≤ (M : ℝ) / m := div_le_div_of_nonneg_right hS₀M hmpos
            linarith
    calc
      expectedNat (fun ω ↦ (rest.foldl (fun st x ↦ toggleRecordHash (h ω) st x)
          (toggleRecordHash (h ω) (tbl ω, ops₀ ω, peak₀ ω) e)).2.1)
        ≤ expectedNat (fun ω ↦ ops₀ ω + ((tbl ω).toggleCost (h ω) e).2) +
            (rest.length : ℝ) * (3 + (M : ℝ) / m) := hih
      _ = expectedNat ops₀ + expectedNat (fun ω ↦ ((tbl ω).toggleCost (h ω) e).2) +
            (rest.length : ℝ) * (3 + (M : ℝ) / m) := by rw [expectedNat_add]
      _ ≤ expectedNat ops₀ + (3 + (M : ℝ) / m) + (rest.length : ℝ) * (3 + (M : ℝ) / m) := by
          gcongr
      _ = expectedNat ops₀ + ((rest.length : ℝ) + 1) * (3 + (M : ℝ) / m) := by ring

theorem dictStageHash_expected_ops_le {Ω₁ : Type*} [Fintype Ω₁] {cells : List (ℤ × ℤ)}
    (hnd : cells.Nodup) (hne : cells ≠ [])
    {hEdge : Ω₁ → EdgeRecord → Fin (hashBucketCount cells)}
    (huniv : IsUniversalOn (candidateEdgeRecords cells) (hashBucketCount cells) hEdge) :
    expectedNat (fun ω ↦ (dictStageHash (hEdge ω) cells).2.1) ≤
      30 * (cells.length : ℝ) + ((boundaryRecords cells.toFinset).card : ℝ) := by
  have hΩ := huniv.nonempty
  let m := hashBucketCount cells
  have hm : 0 < m := hashBucketCount_pos cells
  have hm_eq : m = 6 * cells.length := hashBucketCount_eq_of_ne_nil hne
  have hlen : 0 < cells.length := List.length_pos_of_ne_nil hne
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let rs := cells.flatMap fun c ↦ (List.finRange 6).map (cellRecord c.1 c.2)
  have hfold_exp := expected_foldl_toggleRecordHash_le hm huniv rs
    (fun e he ↦ flatMap_cellRecords_mem_candidate he)
    (fun _ ↦ BucketMap.empty m) ∅ (Finset.empty_subset _)
    (fun _ ↦ BucketMap.wellFormed_empty _) (fun _ ↦ BucketMap.keyFinset_empty _)
    (6 * cells.length)
    (by simp only [Finset.card_empty, zero_add, rs, flatMap_cellRecords_length, le_refl])
    (fun _ ↦ 0) (fun _ ↦ m)
  have hfold_bound :
      expectedNat (fun ω ↦
        (cells.foldl (toggleCellRecordsHash (hEdge ω)) (BucketMap.empty m, 0, m)).2.1) ≤
        24 * (cells.length : ℝ) := by
    have hcongr : (fun ω ↦
        (cells.foldl (toggleCellRecordsHash (hEdge ω)) (BucketMap.empty m, 0, m)).2.1) =
        (fun ω ↦ (rs.foldl (toggleRecordHash (hEdge ω)) (BucketMap.empty m, 0, m)).2.1) := by
      funext ω
      exact congrArg (fun p ↦ p.2.1)
        (foldl_toggleCellRecords_eq_flatMap cells (toggleRecordHash (hEdge ω))
          (BucketMap.empty m, 0, m))
    rw [hcongr]
    refine hfold_exp.trans ?_
    rw [expectedNat_const, flatMap_cellRecords_length]
    have hmR : (m : ℝ) = 6 * (cells.length : ℝ) := by exact_mod_cast hm_eq
    rw [hmR]
    push_cast
    rw [show (6 * (cells.length : ℝ)) / (6 * (cells.length : ℝ)) = 1 by
      exact div_self (by positivity)]
    linarith
  have hsurv : ∀ ω, (dictStageHash (hEdge ω) cells).2.1 =
      (cells.foldl (toggleCellRecordsHash (hEdge ω)) (BucketMap.empty m, 0, m)).2.1 +
        (m + (boundaryRecords cells.toFinset).card) := by
    intro ω
    have hsl := dictStageHash_surviving_length (hEdge ω) hnd
    rw [dictStageHash] at hsl ⊢
    dsimp only at hsl ⊢
    rw [hsl]
  simp_rw [hsurv]
  rw [expectedNat_add, expectedNat_const]
  have hmcast : (m : ℝ) = 6 * (cells.length : ℝ) := by exact_mod_cast hm_eq
  push_cast
  linarith

end HashStage12

section HashStage3

/-- Executable Stage 3 insertion of surviving edge `e` into both role-qualified endpoint
incidence lists. -/
@[expose]
def insertEdgeIncidenceHash {m : ℕ} (hVtx : RoleVertex → Fin m)
    (st : BucketMap RoleVertex (List EdgeRecord) m × ℕ) (e : EdgeRecord) :
    BucketMap RoleVertex (List EdgeRecord) m × ℕ :=
  let r1 := st.1.pushListCost hVtx (pointVertex e.point) e
  let r2 := r1.1.pushListCost hVtx (tailVertex e.tail) e
  (r2.1, st.2 + r1.2 + r2.2)

/-- Executable Stage 3 returning `(incidenceHashTable, executedOps, peakSpace)` where `peakSpace`
accounts simultaneously for the live surviving boundary edges and the endpoint incidence table. -/
@[expose]
def buildEndpointIndexHash {m : ℕ} (hVtx : RoleVertex → Fin m) (surviving : List EdgeRecord) :
    BucketMap RoleVertex (List EdgeRecord) m × ℕ × ℕ :=
  let res := surviving.foldl (insertEdgeIncidenceHash hVtx) (BucketMap.empty m, 0)
  let peak := surviving.length + (m + res.1.entryCount + res.1.totalListSize)
  (res.1, res.2, peak)

theorem insertEdgeIncidenceHash_eq {m : ℕ} (hVtx : RoleVertex → Fin m)
    (st : BucketMap RoleVertex (List EdgeRecord) m × ℕ) (e : EdgeRecord) :
    insertEdgeIncidenceHash hVtx st e =
      let r1 := st.1.pushListCost hVtx (pointVertex e.point) e
      let r2 := r1.1.pushListCost hVtx (tailVertex e.tail) e
      (r2.1, st.2 + r1.2 + r2.2) := rfl

theorem buildEndpointIndexHash_ops_eq {m : ℕ} (hVtx : RoleVertex → Fin m)
    (surviving : List EdgeRecord) :
    (buildEndpointIndexHash hVtx surviving).2.1 =
      (surviving.foldl (insertEdgeIncidenceHash hVtx) (BucketMap.empty m, 0)).2 := rfl

private lemma foldl_insertEdgeIncidenceHash_spec {m : ℕ} (hVtx : RoleVertex → Fin m)
    (es : List EdgeRecord) (hnd : es.Nodup)
    (tbl : BucketMap RoleVertex (List EdgeRecord) m) (ops : ℕ)
    (hwf : tbl.WellFormed hVtx)
    (hnd_tbl : ∀ w, ((tbl.lookupCost hVtx w).1.getD []).Nodup)
    (hdisj : ∀ w e, e ∈ es → e ∉ (tbl.lookupCost hVtx w).1.getD []) :
    let res := es.foldl (insertEdgeIncidenceHash hVtx) (tbl, ops)
    res.1.WellFormed hVtx ∧
    res.1.keyFinset = tbl.keyFinset ∪
      (es.toFinset.biUnion fun e ↦ {pointVertex e.point, tailVertex e.tail}) ∧
    res.1.totalListSize = tbl.totalListSize + 2 * es.length ∧
    ∀ w : RoleVertex,
      ((res.1.lookupCost hVtx w).1.getD []).Nodup ∧
      ((res.1.lookupCost hVtx w).1.getD []).toFinset =
        ((tbl.lookupCost hVtx w).1.getD []).toFinset ∪
          (es.toFinset.filter fun e ↦ w ∈ edgeRecordSym2 e) := by
  induction es generalizing tbl ops with
  | nil =>
    simp only [List.foldl_nil, List.toFinset_nil, Finset.biUnion_empty, Finset.union_empty,
      List.length_nil, mul_zero, add_zero, Finset.filter_empty]
    exact ⟨hwf, trivial, trivial, fun w ↦ ⟨hnd_tbl w, trivial⟩⟩
  | cons e rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.length_cons]
    dsimp only [insertEdgeIncidenceHash]
    set p := pointVertex e.point
    set t := tailVertex e.tail
    have hpt : p ≠ t := pointVertex_ne_tailVertex e.point e.tail
    set r1 := tbl.pushListCost hVtx p e
    set r2 := r1.1.pushListCost hVtx t e
    have hwf1 : r1.1.WellFormed hVtx := tbl.pushListCost_wellFormed hVtx hwf p e
    have hwf2 : r2.1.WellFormed hVtx := r1.1.pushListCost_wellFormed hVtx hwf1 t e
    have hkey1 : r1.1.keyFinset = insert p tbl.keyFinset :=
      tbl.pushListCost_keyFinset hVtx hwf p e
    have hkey2 : r2.1.keyFinset = insert t r1.1.keyFinset :=
      r1.1.pushListCost_keyFinset hVtx hwf1 t e
    have hsz1 : r1.1.totalListSize = tbl.totalListSize + 1 :=
      tbl.pushListCost_totalListSize hVtx p e
    have hsz2 : r2.1.totalListSize = r1.1.totalListSize + 1 :=
      r1.1.pushListCost_totalListSize hVtx t e
    have hlook_p : (r2.1.lookupCost hVtx p).1 =
        some (e :: ((tbl.lookupCost hVtx p).1.getD [])) := by
      dsimp [r2]
      rw [BucketMap.lookupCost_pushList_ne hVtx r1.1 hpt e]
      exact tbl.lookupCost_pushList_self hVtx hwf p e
    have hlook_t : (r2.1.lookupCost hVtx t).1 =
        some (e :: ((tbl.lookupCost hVtx t).1.getD [])) := by
      dsimp [r2]
      rw [r1.1.lookupCost_pushList_self hVtx hwf1 t e]
      rw [BucketMap.lookupCost_pushList_ne hVtx tbl hpt.symm e]
    have hlook_ne : ∀ w, w ≠ p → w ≠ t →
        (r2.1.lookupCost hVtx w).1 = (tbl.lookupCost hVtx w).1 := by
      intro w hwp hwt
      dsimp [r2, r1]
      rw [BucketMap.lookupCost_pushList_ne hVtx _ hwt e,
        BucketMap.lookupCost_pushList_ne hVtx tbl hwp e]
    have hnd2 : ∀ w, ((r2.1.lookupCost hVtx w).1.getD []).Nodup := by
      intro w
      by_cases hwp : w = p
      · subst hwp
        rw [hlook_p, Option.getD_some, List.nodup_cons]
        exact ⟨hdisj _ e List.mem_cons_self, hnd_tbl _⟩
      · by_cases hwt : w = t
        · subst hwt
          rw [hlook_t, Option.getD_some, List.nodup_cons]
          exact ⟨hdisj _ e List.mem_cons_self, hnd_tbl _⟩
        · rw [hlook_ne w hwp hwt]
          exact hnd_tbl w
    have hdisj2 : ∀ w e', e' ∈ rest → e' ∉ (r2.1.lookupCost hVtx w).1.getD [] := by
      intro w e' he'
      have he'_ne : e' ≠ e := fun heq ↦ hnd.1 (heq ▸ he')
      have he'_old : e' ∉ (tbl.lookupCost hVtx w).1.getD [] :=
        hdisj w e' (List.mem_cons_of_mem _ he')
      by_cases hwp : w = p
      · subst hwp
        rw [hlook_p, Option.getD_some, List.mem_cons]
        exact not_or.mpr ⟨he'_ne, he'_old⟩
      · by_cases hwt : w = t
        · subst hwt
          rw [hlook_t, Option.getD_some, List.mem_cons]
          exact not_or.mpr ⟨he'_ne, he'_old⟩
        · rw [hlook_ne w hwp hwt]
          exact he'_old
    obtain ⟨hwf_fin, hkey_fin, hsz_fin, hlook_fin⟩ :=
      ih hnd.2 r2.1 (ops + (tbl.pushListCost hVtx p e).2 + (r1.1.pushListCost hVtx t e).2)
        hwf2 hnd2 hdisj2
    refine ⟨hwf_fin, ?_, ?_, ?_⟩
    · rw [hkey_fin, hkey2, hkey1, List.toFinset_cons, Finset.biUnion_insert]
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
        List.mem_toFinset]
      dsimp only [p, t]
      constructor
      · rintro ((hwt | hwp | hwK) | hrest)
        · exact Or.inr (Or.inl (Or.inr hwt))
        · exact Or.inr (Or.inl (Or.inl hwp))
        · exact Or.inl hwK
        · exact Or.inr (Or.inr hrest)
      · rintro (hwK | (hwp | hwt) | hrest)
        · exact Or.inl (Or.inr (Or.inr hwK))
        · exact Or.inl (Or.inr (Or.inl hwp))
        · exact Or.inl (Or.inl hwt)
        · exact Or.inr hrest
    · rw [hsz_fin, hsz2, hsz1]
      omega
    · intro w
      obtain ⟨hl_nd, hl_fin⟩ := hlook_fin w
      refine ⟨hl_nd, ?_⟩
      rw [hl_fin]
      have hloc : ((r2.1.lookupCost hVtx w).1.getD []).toFinset =
          ((tbl.lookupCost hVtx w).1.getD []).toFinset ∪
            (if w ∈ edgeRecordSym2 e then {e} else ∅) := by
        by_cases hwp : w = p
        · subst hwp
          rw [hlook_p, Option.getD_some, List.toFinset_cons]
          have hp_mem : p ∈ edgeRecordSym2 e := by simp [p]
          simp only [hp_mem, ↓reduceIte]
          ext x
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          exact or_comm
        · by_cases hwt : w = t
          · subst hwt
            rw [hlook_t, Option.getD_some, List.toFinset_cons]
            have ht_mem : t ∈ edgeRecordSym2 e := by simp [t]
            simp only [ht_mem, ↓reduceIte]
            ext x
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
            exact or_comm
          · rw [hlook_ne w hwp hwt]
            have hnot : w ∉ edgeRecordSym2 e := by
              simp [edgeRecordSym2_def, p, t, hwp, hwt]
            simp only [hnot, ↓reduceIte, Finset.union_empty]
      rw [hloc, List.toFinset_cons, Finset.filter_insert]
      by_cases hw : w ∈ edgeRecordSym2 e
      · simp only [hw, ↓reduceIte]
        rw [Finset.union_assoc, Finset.singleton_union]
      · simp only [hw, ↓reduceIte, Finset.union_empty]

private lemma buildEndpointIndexHash_spec_aux {m : ℕ} (hVtx : RoleVertex → Fin m)
    {surviving : List EdgeRecord} (hnd : surviving.Nodup) :
    let res := surviving.foldl (insertEdgeIncidenceHash hVtx) (BucketMap.empty m, 0)
    res.1.WellFormed hVtx ∧
    res.1.keyFinset =
      surviving.toFinset.biUnion (fun e ↦ {pointVertex e.point, tailVertex e.tail}) ∧
    res.1.totalListSize = 2 * surviving.length ∧
    ∀ w : RoleVertex,
      ((res.1.lookupCost hVtx w).1.getD []).Nodup ∧
      ((res.1.lookupCost hVtx w).1.getD []).toFinset =
        surviving.toFinset.filter fun e ↦ w ∈ edgeRecordSym2 e := by
  have hspec := foldl_insertEdgeIncidenceHash_spec hVtx surviving hnd (BucketMap.empty m) 0
    (BucketMap.wellFormed_empty hVtx)
    (fun w ↦ by simp [BucketMap.lookupCost_empty])
    (fun w e _ ↦ by simp [BucketMap.lookupCost_empty])
  refine ⟨hspec.1, ?_, ?_, ?_⟩
  · rw [hspec.2.1, BucketMap.keyFinset_empty, Finset.empty_union]
  · rw [hspec.2.2.1, BucketMap.totalListSize_empty, zero_add]
  · intro w
    obtain ⟨hl_nd, hl_fin⟩ := hspec.2.2.2 w
    refine ⟨hl_nd, ?_⟩
    rw [hl_fin]
    simp [BucketMap.lookupCost_empty]

theorem buildEndpointIndexHash_wellFormed {m : ℕ} (hVtx : RoleVertex → Fin m)
    {surviving : List EdgeRecord} (hnd : surviving.Nodup) :
    (buildEndpointIndexHash hVtx surviving).1.WellFormed hVtx :=
  (buildEndpointIndexHash_spec_aux hVtx hnd).1

theorem buildEndpointIndexHash_lookup {m : ℕ} (hVtx : RoleVertex → Fin m)
    {surviving : List EdgeRecord} (hnd : surviving.Nodup) {R : Finset (ℤ × ℤ)}
    (hsurv : surviving.toFinset = boundaryRecords R) (w : RoleVertex) :
    (((buildEndpointIndexHash hVtx surviving).1.lookupCost hVtx w).1.getD []).Nodup ∧
    (((buildEndpointIndexHash hVtx surviving).1.lookupCost hVtx w).1.getD []).toFinset =
      (boundaryRecords R).filter fun e ↦ w ∈ edgeRecordSym2 e := by
  obtain ⟨hl_nd, hl_fin⟩ := (buildEndpointIndexHash_spec_aux hVtx hnd).2.2.2 w
  exact ⟨hl_nd, hl_fin.trans (by rw [hsurv])⟩

theorem buildEndpointIndexHash_keyFinset {m : ℕ} (hVtx : RoleVertex → Fin m)
    {surviving : List EdgeRecord} (hnd : surviving.Nodup) {R : Finset (ℤ × ℤ)}
    (hsurv : surviving.toFinset = boundaryRecords R) :
    (buildEndpointIndexHash hVtx surviving).1.keyFinset =
      (boundaryRecords R).biUnion fun e ↦ {pointVertex e.point, tailVertex e.tail} := by
  rw [buildEndpointIndexHash]
  dsimp only
  rw [(buildEndpointIndexHash_spec_aux hVtx hnd).2.1, hsurv]

theorem buildEndpointIndexHash_peak_le {m : ℕ} (hVtx : RoleVertex → Fin m)
    {surviving : List EdgeRecord} (hnd : surviving.Nodup) :
    (buildEndpointIndexHash hVtx surviving).2.2 ≤ m + 5 * surviving.length := by
  have haux := buildEndpointIndexHash_spec_aux hVtx hnd
  have hent : (surviving.foldl (insertEdgeIncidenceHash hVtx)
      (BucketMap.empty m, 0)).1.entryCount ≤ 2 * surviving.length := by
    rw [BucketMap.entryCount_eq_keyFinset_card haux.1, haux.2.1]
    calc
      (surviving.toFinset.biUnion fun e ↦ ({pointVertex e.point, tailVertex e.tail} :
          Finset RoleVertex)).card
        ≤ ∑ _e ∈ surviving.toFinset, 2 :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two)
      _ = 2 * surviving.toFinset.card := by simp [mul_comm]
      _ ≤ 2 * surviving.length := Nat.mul_le_mul_left 2 (List.toFinset_card_le surviving)
  have hsz : (surviving.foldl (insertEdgeIncidenceHash hVtx)
      (BucketMap.empty m, 0)).1.totalListSize = 2 * surviving.length := haux.2.2.1
  dsimp only [buildEndpointIndexHash]
  omega

private lemma foldl_insertEdgeIncidenceHash_ops_le {m : ℕ} (hVtx : RoleVertex → Fin m)
    (V₀ : Finset RoleVertex) (es : List EdgeRecord) (hnd : es.Nodup)
    (hes : ∀ e ∈ es, pointVertex e.point ∈ V₀ ∧ tailVertex e.tail ∈ V₀)
    (tbl : BucketMap RoleVertex (List EdgeRecord) m) (ops : ℕ)
    (hwf : tbl.WellFormed hVtx) (hsub : tbl.keyFinset ⊆ V₀) :
    (es.foldl (insertEdgeIncidenceHash hVtx) (tbl, ops)).2 ≤
      ops + ∑ e ∈ es.toFinset,
        ((V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
          (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 4) := by
  induction es generalizing tbl ops with
  | nil => simp
  | cons e rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.toFinset_cons]
    dsimp only [insertEdgeIncidenceHash]
    have heV : pointVertex e.point ∈ V₀ ∧ tailVertex e.tail ∈ V₀ := hes e List.mem_cons_self
    have hrestV : ∀ x ∈ rest, pointVertex x.point ∈ V₀ ∧ tailVertex x.tail ∈ V₀ :=
      fun x hx ↦ hes x (List.mem_cons_of_mem _ hx)
    set r1 := tbl.pushListCost hVtx (pointVertex e.point) e
    set r2 := r1.1.pushListCost hVtx (tailVertex e.tail) e
    have hwf1 : r1.1.WellFormed hVtx := tbl.pushListCost_wellFormed hVtx hwf (pointVertex e.point) e
    have hwf2 : r2.1.WellFormed hVtx := r1.1.pushListCost_wellFormed hVtx hwf1 (tailVertex e.tail) e
    have hsub1 : r1.1.keyFinset ⊆ V₀ := by
      rw [tbl.pushListCost_keyFinset hVtx hwf]
      exact Finset.insert_subset_iff.mpr ⟨heV.1, hsub⟩
    have hsub2 : r2.1.keyFinset ⊆ V₀ := by
      rw [r1.1.pushListCost_keyFinset hVtx hwf1]
      exact Finset.insert_subset_iff.mpr ⟨heV.2, hsub1⟩
    have hc1 : r1.2 ≤ (V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card + 2 := by
      refine (tbl.pushListCost_le hVtx (pointVertex e.point) e).trans ?_
      rw [BucketMap.bucket_length_eq_filter_card hwf]
      exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) 2
    have hc2 : r2.2 ≤ (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 2 := by
      refine (r1.1.pushListCost_le hVtx (tailVertex e.tail) e).trans ?_
      rw [BucketMap.bucket_length_eq_filter_card hwf1]
      exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset_filter _ hsub1)) 2
    have hih := ih hnd.2 hrestV r2.1 (ops + r1.2 + r2.2) hwf2 hsub2
    rw [Finset.sum_insert (by simpa using hnd.1)]
    omega

theorem buildEndpointIndexHash_ops_det_le {m : ℕ} (hVtx : RoleVertex → Fin m)
    {cells : List (ℤ × ℤ)} {surviving : List EdgeRecord} (hnd : surviving.Nodup)
    (hsurv : surviving.toFinset = boundaryRecords cells.toFinset) :
    let V₀ := (boundaryRecords cells.toFinset).biUnion fun e ↦
      {pointVertex e.point, tailVertex e.tail}
    (buildEndpointIndexHash hVtx surviving).2.1 ≤
      ∑ e ∈ boundaryRecords cells.toFinset,
        ((V₀.filter fun v' ↦ hVtx v' = hVtx (pointVertex e.point)).card +
          (V₀.filter fun v' ↦ hVtx v' = hVtx (tailVertex e.tail)).card + 4) := by
  intro V₀
  unfold buildEndpointIndexHash
  have hes : ∀ e ∈ surviving, pointVertex e.point ∈ V₀ ∧ tailVertex e.tail ∈ V₀ := by
    intro e he
    have heB : e ∈ boundaryRecords cells.toFinset := hsurv ▸ List.mem_toFinset.mpr he
    simp only [V₀, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨⟨e, heB, Or.inl rfl⟩, ⟨e, heB, Or.inr rfl⟩⟩
  have hle := foldl_insertEdgeIncidenceHash_ops_le hVtx V₀ surviving hnd hes
    (BucketMap.empty m) 0 (BucketMap.wellFormed_empty hVtx)
    (by simp [BucketMap.keyFinset_empty])
  simpa [hsurv] using hle

theorem buildEndpointIndexHash_expected_ops_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) (hne : cells ≠ [])
    {hEdge : Ω₁ → EdgeRecord → Fin (hashBucketCount cells)}
    {hVtx : Ω₂ → RoleVertex → Fin (hashBucketCount cells)}
    (hΩ₁ : Nonempty Ω₁)
    (hunivV : IsUniversalOn (candidateRoleVertices cells) (hashBucketCount cells) hVtx) :
    expectedNat (fun ω : Ω₁ × Ω₂ ↦
        (buildEndpointIndexHash (hVtx ω.2) (dictStageHash (hEdge ω.1) cells).1).2.1) ≤
      10 * ((boundaryRecords cells.toFinset).card : ℝ) := by
  have hΩ₂ := hunivV.nonempty
  let m := hashBucketCount cells
  have hm : 0 < m := hashBucketCount_pos cells
  have hm_eq : m = 6 * cells.length := hashBucketCount_eq_of_ne_nil hne
  let V₀ := (boundaryRecords cells.toFinset).biUnion fun e ↦
    {pointVertex e.point, tailVertex e.tail}
  have hV₀_sub : V₀ ⊆ candidateRoleVertices cells := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    rcases hv with ⟨e, he, hv_e⟩
    have heC := boundaryRecords_subset_candidateEdgeRecords cells he
    rw [candidateRoleVertices, Finset.mem_biUnion]
    exact ⟨e, heC, hv_e⟩
  have hV₀_card : V₀.card ≤ 12 * cells.length :=
    (Finset.card_le_card hV₀_sub).trans (card_candidateRoleVertices_le cells)
  have hdet : ∀ ω : Ω₁ × Ω₂,
      (buildEndpointIndexHash (hVtx ω.2) (dictStageHash (hEdge ω.1) cells).1).2.1 ≤
        ∑ e ∈ boundaryRecords cells.toFinset,
          ((V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
            (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 4) := by
    intro ω
    exact buildEndpointIndexHash_ops_det_le (hVtx ω.2)
      (dictStageHash_surviving_nodup (hEdge ω.1) cells)
      (dictStageHash_surviving_toFinset (hEdge ω.1) hnd)
  have hsum_exp :
      expectedNat (fun ω₂ : Ω₂ ↦ ∑ e ∈ boundaryRecords cells.toFinset,
          ((V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card +
            (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card + 4)) ≤
        10 * ((boundaryRecords cells.toFinset).card : ℝ) := by
    have hΩ₂pos : (0 : ℝ) < Fintype.card Ω₂ := Nat.cast_pos.mpr Fintype.card_pos
    have hterm : ∀ e ∈ boundaryRecords cells.toFinset,
        expectedNat (fun ω₂ : Ω₂ ↦
          (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card +
            (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card + 4) ≤ 10 := by
      intro e he
      have heC := boundaryRecords_subset_candidateEdgeRecords cells he
      have hp_mem := (endpoints_mem_candidateRoleVertices heC).1
      have ht_mem := (endpoints_mem_candidateRoleVertices heC).2
      have hp_exp := expected_filter_hash_card_le hm hunivV hV₀_sub hp_mem
      have ht_exp := expected_filter_hash_card_le hm hunivV hV₀_sub ht_mem
      have hdiv : (V₀.card : ℝ) / m ≤ 2 := by
        have hlen : (0 : ℝ) < cells.length :=
          Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
        have hV₀R : (V₀.card : ℝ) ≤ 12 * cells.length := by exact_mod_cast hV₀_card
        have hmR : (m : ℝ) = 6 * cells.length := by exact_mod_cast hm_eq
        rw [hmR, div_le_iff₀ (by positivity)]
        linarith
      rw [expectedNat_add, expectedNat_add, expectedNat_const]
      push_cast
      linarith
    have hsum_comm :
        expectedNat (fun ω₂ : Ω₂ ↦ ∑ e ∈ boundaryRecords cells.toFinset,
          ((V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card +
            (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card + 4)) =
          ∑ e ∈ boundaryRecords cells.toFinset, expectedNat (fun ω₂ : Ω₂ ↦
            (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card +
              (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card + 4) := by
      rw [expectedNat_sum]
    rw [hsum_comm]
    calc
      ∑ e ∈ boundaryRecords cells.toFinset, expectedNat (fun ω₂ : Ω₂ ↦
          (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card +
            (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card + 4)
        ≤ ∑ _e ∈ boundaryRecords cells.toFinset, (10 : ℝ) := Finset.sum_le_sum hterm
      _ = 10 * ((boundaryRecords cells.toFinset).card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    expectedNat (fun ω : Ω₁ × Ω₂ ↦
        (buildEndpointIndexHash (hVtx ω.2) (dictStageHash (hEdge ω.1) cells).1).2.1)
      ≤ expectedNat (fun ω : Ω₁ × Ω₂ ↦ ∑ e ∈ boundaryRecords cells.toFinset,
          ((V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (pointVertex e.point)).card +
            (V₀.filter fun v' ↦ hVtx ω.2 v' = hVtx ω.2 (tailVertex e.tail)).card + 4)) :=
          expectedNat_mono hdet
    _ = expectedNat (fun ω₂ : Ω₂ ↦ ∑ e ∈ boundaryRecords cells.toFinset,
          ((V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card +
            (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card + 4)) :=
          expectedNat_prod_right (fun ω₂ : Ω₂ ↦ ∑ e ∈ boundaryRecords cells.toFinset,
            ((V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (pointVertex e.point)).card +
              (V₀.filter fun v' ↦ hVtx ω₂ v' = hVtx ω₂ (tailVertex e.tail)).card + 4))
    _ ≤ 10 * ((boundaryRecords cells.toFinset).card : ℝ) := hsum_exp

end HashStage3

end Papers.arxiv_2610_25451
