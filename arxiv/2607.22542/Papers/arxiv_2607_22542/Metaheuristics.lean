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

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import Papers.arxiv_2607_22542.Defs
public import Papers.arxiv_2607_22542.TourDecomposition
public import Papers.arxiv_2607_22542.Witnesses
public import Papers.arxiv_2607_22542.DynamicProgramming

import Mathlib.Data.List.Permutation

/-!
# Chinese Postman Problem with Load-Dependent Costs: Metaheuristics

Formalization of the Greedy Constructive Heuristic (GCH), list neighborhood operators (`1-Opt`,
`2-Opt`, `2-Exchange`), iterated edge-exchange perturbations, simultaneous Iterated Local Search
(ILS), and ordered Variable Neighborhood Descent / Search (VND/GVNS) finite convergence for CPP-LC,
corresponding to Section 2.3 (`main.tex:255-258`) of Thieu Khang Nguyen,
Thu Huong Dang, and Truong-Son Hy, *"A Hybrid Matheuristic Framework for the Chinese Postman
Problem with Load-Dependent Costs"* (`arXiv:2607.22542v1`, `main.tex`).

## Main declarations

- **List neighborhood moves and perturbations**: `Papers.arxiv_2607_22542.argminStep`,
  `Papers.arxiv_2607_22542.insertAt`, `Papers.arxiv_2607_22542.oneOptMove`,
  `Papers.arxiv_2607_22542.twoOptMove`, `Papers.arxiv_2607_22542.twoExchangeMove`,
  `Papers.arxiv_2607_22542.iteratedExchangeMove`,
  `Papers.arxiv_2607_22542.iteratedExchangeMove_perm`.
- **Greedy Constructive Heuristic (GCH)**: `Papers.arxiv_2607_22542.bestInsertion`,
  `Papers.arxiv_2607_22542.edgeToDart`, `Papers.arxiv_2607_22542.gchSortedEdges`,
  `Papers.arxiv_2607_22542.gchSortedDarts`, `Papers.arxiv_2607_22542.gchSequence`,
  `Papers.arxiv_2607_22542.gchSequence_perm_edges`,
  `Papers.arxiv_2607_22542.gchSequence_map_edge_nodup`,
  `Papers.arxiv_2607_22542.gchSequence_length`.
- **VNS/ILS neighborhoods and finite convergence**: `Papers.arxiv_2607_22542.bestNeighbor`,
  `Papers.arxiv_2607_22542.twoExchangeMoves`, `Papers.arxiv_2607_22542.oneOptMoves`,
  `Papers.arxiv_2607_22542.twoOptMoves`, `Papers.arxiv_2607_22542.cppLcVnsOperators`,
  `Papers.arxiv_2607_22542.cppLcIlsOperator`,
  `Papers.arxiv_2607_22542.isLocalMinimum_cppLcVnsOperators_iff`,
  `Papers.arxiv_2607_22542.isLocalMinimum_cppLcIls_iff`,
  `Papers.arxiv_2607_22542.acceptIfBetter_cppLcIls_perm_and_le`,
  `Papers.arxiv_2607_22542.vndSweep_cppLcVns_spec`,
  `Papers.arxiv_2607_22542.finite_dpCost_image_perm`,
  `Papers.arxiv_2607_22542.exists_vndLoop_cppLcVns_converged`,
  `Papers.arxiv_2607_22542.gch_vndLoop_converged`,
  `Papers.arxiv_2607_22542.gvnsRun_cppLc_converged`,
  `Papers.arxiv_2607_22542.gch_gvnsRun_iteratedExchange_converged`,
  `Papers.arxiv_2607_22542.not_isLocalMinimum_triangleCounterSeq`,
  `Papers.arxiv_2607_22542.gvnsRun_triangleCounterSeq_iteratedExchange_converged`,
  `Papers.arxiv_2607_22542.gvnsRun_fiveVertex_iteratedExchange_converged`.

## Source correspondence

Anchored to `main.tex`, Section 2.3 (`main.tex:255-258`): GCH sorting and insertion
(`gchSortedEdges`, `bestInsertion`, `gchSequence`), neighborhood moves (`oneOptMove`, `twoOptMove`,
`twoExchangeMove`, `iteratedExchangeMove`), and ILS/VNS local search and finite convergence
(`cppLcVnsOperators`, `cppLcIlsOperator`, `exists_vndLoop_cppLcVns_converged`,
`gch_vndLoop_converged`, `gvnsRun_cppLc_converged`).

## Formalization Notes

None in the GCH/VNS/ILS specification; see `README.md#formalization-notes` for compiled source
discrepancies in Sections 2.2–2.3.
-/

public section

namespace Papers.arxiv_2607_22542

open PaperLib

section GCHAndLocalSearch

/-- Single-step minimization update keeping `cand b` if `cost (cand b) < cost best` and `best`
otherwise. -/
@[expose]
noncomputable def argminStep {α β : Type*} (cost : α → ℝ) (cand : β → α)
    (best : α) (b : β) : α := by
  classical exact if cost (cand b) < cost best then cand b else best

lemma argminStep_def {α β : Type*} (cost : α → ℝ) (cand : β → α) (best : α) (b : β) :
    argminStep cost cand best b =
      (by classical exact if cost (cand b) < cost best then cand b else best) := rfl

private lemma foldl_argmin_spec {α β : Type*} (cost : α → ℝ) (cand : β → α) :
    ∀ (xs : List β) (acc : α),
      let out := xs.foldl (argminStep cost cand) acc
      (out = acc ∨ ∃ b ∈ xs, out = cand b) ∧
        cost out ≤ cost acc ∧ ∀ b ∈ xs, cost out ≤ cost (cand b)
  | [], acc => ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | x :: xs, acc => by
    classical
    by_cases hlt : cost (cand x) < cost acc
    · have hstep : argminStep cost cand acc x = cand x := by simp [argminStep, hlt]
      obtain ⟨hmem, hle_acc, hle_xs⟩ := foldl_argmin_spec cost cand xs (cand x)
      rw [List.foldl_cons, hstep]
      refine ⟨hmem.elim (fun h ↦ Or.inr ⟨x, List.mem_cons_self, h⟩)
        (fun ⟨b, hb, h⟩ ↦ Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩), hle_acc.trans hlt.le,
        fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ hle_acc) (hle_xs b)⟩
    · have hstep : argminStep cost cand acc x = acc := by simp [argminStep, hlt]
      obtain ⟨hmem, hle_acc, hle_xs⟩ := foldl_argmin_spec cost cand xs acc
      rw [List.foldl_cons, hstep]
      refine ⟨hmem.elim Or.inl (fun ⟨b, hb, h⟩ ↦ Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩),
        hle_acc, fun b hb ↦ (List.mem_cons.mp hb).elim
          (· ▸ hle_acc.trans (le_of_not_gt hlt)) (hle_xs b)⟩

section ListMoves

variable {α : Type*}

/-- Insert `x` into `L` at position `pos` (appending at the end when `L.length ≤ pos`). -/
@[expose]
def insertAt (pos : ℕ) (x : α) (L : List α) : List α := L.take pos ++ x :: L.drop pos

lemma insertAt_def (pos : ℕ) (x : α) (L : List α) :
    insertAt pos x L = L.take pos ++ x :: L.drop pos := rfl
@[simp, grind =] lemma insertAt_zero (x : α) (L : List α) : insertAt 0 x L = x :: L := by
  simp [insertAt_def]
@[simp, grind =] lemma insertAt_nil (pos : ℕ) (x : α) : insertAt pos x ([] : List α) = [x] := by
  simp [insertAt_def]
lemma insertAt_eq_insertAt_length (pos : ℕ) (x : α) {L : List α} (h : L.length ≤ pos) :
    insertAt pos x L = insertAt L.length x L := by
  rw [insertAt_def, insertAt_def, List.take_of_length_le h, List.drop_of_length_le h,
    List.take_length, List.drop_length]
/-- Inserting `x` at any position produces a permutation of `x :: L`. -/
theorem insertAt_perm (pos : ℕ) (x : α) (L : List α) : (insertAt pos x L).Perm (x :: L) := by
  rw [insertAt_def]; exact List.perm_middle.trans (by rw [List.take_append_drop])
/-- Length of `insertAt pos x L` is `L.length + 1`. -/
@[simp, grind =] theorem length_insertAt (pos : ℕ) (x : α) (L : List α) :
    (insertAt pos x L).length = L.length + 1 := (insertAt_perm pos x L).length_eq
/-- Relocate (`1-Opt`) move: remove the element at index `s` and reinsert it at position `t`
(leaving `L` unchanged when `L.length ≤ s`). -/
@[expose]
def oneOptMove (s t : ℕ) (L : List α) : List α :=
  if hs : s < L.length then insertAt t L[s] (L.eraseIdx s) else L
lemma oneOptMove_def (s t : ℕ) (L : List α) :
    oneOptMove s t L = if hs : s < L.length then insertAt t L[s] (L.eraseIdx s) else L := rfl
/-- `oneOptMove` preserves list elements up to permutation. -/
theorem oneOptMove_perm (s t : ℕ) (L : List α) : (oneOptMove s t L).Perm L := by
  rw [oneOptMove_def]; split_ifs with hs
  · exact (insertAt_perm t L[s] (L.eraseIdx s)).trans (List.getElem_cons_eraseIdx_perm hs)
  · exact List.Perm.refl L
/-- `oneOptMove` preserves list length. -/
@[simp, grind =] theorem length_oneOptMove (s t : ℕ) (L : List α) :
    (oneOptMove s t L).length = L.length := (oneOptMove_perm s t L).length_eq
private lemma drop_eraseIdx_self : ∀ (L : List α) (s : ℕ), (L.eraseIdx s).drop s = L.drop (s + 1)
  | [], _ => by simp | _ :: _, 0 => by simp | _ :: L, s + 1 => by simp [drop_eraseIdx_self L s]
/-- Relocating index `s` back to position `s` leaves `L` unchanged. -/
@[simp, grind =] theorem oneOptMove_self (s : ℕ) (L : List α) : oneOptMove s s L = L := by
  rw [oneOptMove_def]; split_ifs with hs
  · rw [insertAt_def, List.take_eraseIdx_eq_take_of_le L s s le_rfl, drop_eraseIdx_self,
      ← List.drop_eq_getElem_cons hs, List.take_append_drop]
  · rfl
/-- Reversal (`2-Opt`) move: reverse the contiguous sublist `[s..t]` (leaving `L` unchanged when
`t < s`). -/
@[expose]
def twoOptMove (s t : ℕ) (L : List α) : List α :=
  if s ≤ t then L.take s ++ ((L.take (t + 1)).drop s).reverse ++ L.drop (t + 1) else L
lemma twoOptMove_def (s t : ℕ) (L : List α) : twoOptMove s t L =
    if s ≤ t then L.take s ++ ((L.take (t + 1)).drop s).reverse ++ L.drop (t + 1) else L := rfl
/-- `twoOptMove` preserves list elements up to permutation. -/
theorem twoOptMove_perm (s t : ℕ) (L : List α) : (twoOptMove s t L).Perm L := by
  rw [twoOptMove_def]; split_ifs with hst
  · have hsplit : L.take s ++ (L.take (t + 1)).drop s ++ L.drop (t + 1) = L := by
      have h1 : (L.take (t + 1)).take s = L.take s := by rw [List.take_take, min_eq_left (by omega)]
      rw [← h1, List.take_append_drop, List.take_append_drop]
    exact (((List.reverse_perm _).append_left _).append_right _).trans (by rw [hsplit])
  · exact List.Perm.refl L
/-- `twoOptMove` preserves list length. -/
@[simp, grind =] theorem length_twoOptMove (s t : ℕ) (L : List α) :
    (twoOptMove s t L).length = L.length := (twoOptMove_perm s t L).length_eq
/-- Reversing the singleton slice `[s..s]` leaves `L` unchanged. -/
@[simp, grind =] theorem twoOptMove_self (s : ℕ) (L : List α) : twoOptMove s s L = L := by
  simp only [twoOptMove_def, le_refl, ↓reduceIte]
  have hsub : ((L.take (s + 1)).drop s).length ≤ 1 := by simp
  have hrev : ((L.take (s + 1)).drop s).reverse = (L.take (s + 1)).drop s := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsub with h0 | h1
    · rw [List.length_eq_zero_iff.mp h0, List.reverse_nil]
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1; rw [hx, List.reverse_singleton]
  have htake : (L.take (s + 1)).take s = L.take s := by rw [List.take_take, min_eq_left (by omega)]
  rw [hrev, ← htake, List.take_append_drop, List.take_append_drop]
/-- Pairwise swap (`2-Exchange`) move: swap elements at indices `s` and `t` (leaving `L` unchanged
when either index is out of bounds). -/
@[expose]
def twoExchangeMove (s t : ℕ) (L : List α) : List α :=
  if hs : s < L.length then if ht : t < L.length then (L.set s L[t]).set t L[s] else L else L
lemma twoExchangeMove_def (s t : ℕ) (L : List α) : twoExchangeMove s t L =
    if hs : s < L.length then if ht : t < L.length then (L.set s L[t]).set t L[s] else L else L :=
  rfl
private lemma count_set_eq [DecidableEq α] (L : List α) (i : ℕ) (v x : α) (hi : i < L.length) :
    (L.set i v).count x + (if L[i] = x then 1 else 0) = L.count x + (if v = x then 1 else 0) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih => cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons, beq_iff_eq]
      split_ifs <;> omega
    | succ i =>
      have hih := ih i (by simpa using hi)
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons, beq_iff_eq] at hih ⊢
      split_ifs at hih ⊢ <;> omega
/-- `twoExchangeMove` preserves list elements up to permutation. -/
theorem twoExchangeMove_perm (s t : ℕ) (L : List α) : (twoExchangeMove s t L).Perm L := by
  classical
  rw [twoExchangeMove_def]; split_ifs with hs ht
  · by_cases hst : s = t
    · subst hst; rw [List.set_getElem_self, List.set_getElem_self]
    · rw [List.perm_iff_count]; intro x
      have h1 := count_set_eq (L.set s L[t]) t L[s] x (by simpa using ht)
      have h2 := count_set_eq L s L[t] x hs
      have hget : (L.set s L[t])[t]'(by simpa using ht) = L[t] :=
        List.getElem_set_ne hst (by simpa using ht)
      rw [hget] at h1; omega
  · exact List.Perm.refl L
  · exact List.Perm.refl L
/-- `twoExchangeMove` preserves list length. -/
@[simp, grind =] theorem length_twoExchangeMove (s t : ℕ) (L : List α) :
    (twoExchangeMove s t L).length = L.length := (twoExchangeMove_perm s t L).length_eq
/-- Swapping index `s` with itself leaves `L` unchanged. -/
@[simp, grind =] theorem twoExchangeMove_self (s : ℕ) (L : List α) :
    twoExchangeMove s s L = L := by
  rw [twoExchangeMove_def]; split_ifs with hs
  · rw [List.set_getElem_self, List.set_getElem_self]
  · rfl

end ListMoves

section GCH

variable {V : Type*} {G : SimpleGraph V}

/-- Insert dart `d` into `L` at a position `pos ≤ L.length` minimizing
`dpCost I D (insertAt pos d L)`. -/
@[expose]
noncomputable def bestInsertion (I : CppLcInstance G) (D : V → V → ℝ)
    (d : G.Dart) (L : List G.Dart) : List G.Dart :=
  (List.range (L.length + 1)).foldl (argminStep (dpCost I D) (fun pos ↦ insertAt pos d L))
    (insertAt 0 d L)

lemma bestInsertion_def (I : CppLcInstance G) (D : V → V → ℝ) (d : G.Dart) (L : List G.Dart) :
    bestInsertion I D d L = (List.range (L.length + 1)).foldl
      (argminStep (dpCost I D) (fun pos ↦ insertAt pos d L)) (insertAt 0 d L) := rfl

/-- `bestInsertion` produces a permutation of `d :: L`. -/
theorem bestInsertion_perm (I : CppLcInstance G) (D : V → V → ℝ)
    (d : G.Dart) (L : List G.Dart) : (bestInsertion I D d L).Perm (d :: L) := by
  rw [bestInsertion_def]
  rcases (foldl_argmin_spec (dpCost I D) (fun pos ↦ insertAt pos d L)
      (List.range (L.length + 1)) (insertAt 0 d L)).1 with heq | ⟨pos, -, heq⟩
  · rw [heq]; exact insertAt_perm 0 d L
  · rw [heq]; exact insertAt_perm pos d L

/-- `bestInsertion` increases list length by `1`. -/
@[simp, grind =] theorem length_bestInsertion (I : CppLcInstance G) (D : V → V → ℝ)
    (d : G.Dart) (L : List G.Dart) : (bestInsertion I D d L).length = L.length + 1 :=
  (bestInsertion_perm I D d L).length_eq

/-- `bestInsertion I D d L` attains the minimum `dpCost` over all insertion positions `pos`. -/
theorem dpCost_bestInsertion_le (I : CppLcInstance G) (D : V → V → ℝ)
    (d : G.Dart) (L : List G.Dart) (pos : ℕ) :
    dpCost I D (bestInsertion I D d L) ≤ dpCost I D (insertAt pos d L) := by
  have hmin := (foldl_argmin_spec (dpCost I D) (fun p ↦ insertAt p d L)
    (List.range (L.length + 1)) (insertAt 0 d L)).2.2
  rw [bestInsertion_def]; by_cases hlt : pos < L.length + 1
  · exact hmin pos (List.mem_range.mpr hlt)
  · rw [insertAt_eq_insertAt_length pos d (by omega)]
    exact hmin L.length (List.mem_range.mpr (Nat.lt_succ_self L.length))

/-- Canonical orientation of an edge `e ∈ G.edgeSet` as a dart of `G` via `Quot.out`. -/
noncomputable def edgeToDart (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) : G.Dart :=
  ⟨e.out, show G.Adj e.out.1 e.out.2 by
    have hout : s(e.out.1, e.out.2) = e := e.out_eq; rwa [← SimpleGraph.mem_edgeSet, hout]⟩

@[simp, grind =] lemma edgeToDart_edge (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (edgeToDart G e he).edge = e := by change s(e.out.1, e.out.2) = e; exact e.out_eq

/-- Edges of `G` sorted in non-increasing order of `I.len e * I.demand e`. -/
noncomputable def gchSortedEdges [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) : List (Sym2 V) := by
  classical
  exact G.edgeFinset.toList.insertionSort
    (fun e₁ e₂ ↦ I.len e₂ * I.demand e₂ ≤ I.len e₁ * I.demand e₁)

/-- `gchSortedEdges I` is a permutation of `G.edgeFinset.toList`. -/
theorem gchSortedEdges_perm [Fintype V] [DecidableRel G.Adj] (I : CppLcInstance G) :
    (gchSortedEdges I).Perm G.edgeFinset.toList := by
  classical
  change (G.edgeFinset.toList.insertionSort
    (fun e₁ e₂ ↦ I.len e₂ * I.demand e₂ ≤ I.len e₁ * I.demand e₁)).Perm G.edgeFinset.toList
  exact List.perm_insertionSort _ G.edgeFinset.toList

/-- `gchSortedEdges I` is sorted non-increasingly by `I.len e * I.demand e`. -/
theorem gchSortedEdges_pairwise [Fintype V] [DecidableRel G.Adj] (I : CppLcInstance G) :
    (gchSortedEdges I).Pairwise (fun e₁ e₂ ↦ I.len e₂ * I.demand e₂ ≤ I.len e₁ * I.demand e₁) := by
  classical
  let r : Sym2 V → Sym2 V → Prop := fun e₁ e₂ ↦ I.len e₂ * I.demand e₂ ≤ I.len e₁ * I.demand e₁
  have htot : Std.Total r := ⟨fun a b ↦ le_total (I.len b * I.demand b) (I.len a * I.demand a)⟩
  have htrans : IsTrans (Sym2 V) r := ⟨fun _ _ _ hab hbc ↦ le_trans hbc hab⟩
  exact List.pairwise_insertionSort r G.edgeFinset.toList

/-- Canonical dart sequence corresponding to `gchSortedEdges I`. -/
noncomputable def gchSortedDarts [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) : List G.Dart :=
  (gchSortedEdges I).attach.map fun ⟨e, he⟩ ↦
    edgeToDart G e (SimpleGraph.mem_edgeFinset.mp
      (Finset.mem_toList.mp ((gchSortedEdges_perm I).mem_iff.mp he)))

lemma gchSortedDarts_map_edge [Fintype V] [DecidableRel G.Adj] (I : CppLcInstance G) :
    (gchSortedDarts I).map SimpleGraph.Dart.edge = gchSortedEdges I := by
  change ((gchSortedEdges I).attach.map _).map SimpleGraph.Dart.edge = gchSortedEdges I
  rw [List.map_map]; simp [Function.comp_def]

/-- Greedy Constructive Heuristic (GCH) dart sequence: inserts the darts of `gchSortedDarts I`
sequentially into an initially empty list using `bestInsertion` under `dpCost I D`. -/
@[expose]
noncomputable def gchSequence [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ) : List G.Dart :=
  (gchSortedDarts I).foldl (fun acc d ↦ bestInsertion I D d acc) []

lemma gchSequence_def [Fintype V] [DecidableRel G.Adj] (I : CppLcInstance G) (D : V → V → ℝ) :
    gchSequence I D = (gchSortedDarts I).foldl (fun acc d ↦ bestInsertion I D d acc) [] := rfl

private lemma foldl_bestInsertion_perm (I : CppLcInstance G) (D : V → V → ℝ) :
    ∀ (ds acc : List G.Dart), (ds.foldl (fun a d ↦ bestInsertion I D d a) acc).Perm (acc ++ ds)
  | [], acc => by simp
  | d :: ds, acc => by
    simp only [List.foldl_cons]
    exact (foldl_bestInsertion_perm I D ds _).trans
      (((bestInsertion_perm I D d acc).append_right ds).trans List.perm_middle.symm)

/-- The edges of `gchSequence I D` are a permutation of `G.edgeFinset.toList`. -/
theorem gchSequence_perm_edges [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ) :
    ((gchSequence I D).map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList := by
  have hperm : (gchSequence I D).Perm (gchSortedDarts I) := by
    simpa [gchSequence_def] using foldl_bestInsertion_perm I D (gchSortedDarts I) []
  exact ((hperm.map SimpleGraph.Dart.edge).trans (by rw [gchSortedDarts_map_edge])).trans
    (gchSortedEdges_perm I)

/-- The edge sequence of `gchSequence I D` has no duplicates. -/
theorem gchSequence_map_edge_nodup [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ) :
    ((gchSequence I D).map SimpleGraph.Dart.edge).Nodup :=
  (gchSequence_perm_edges I D).nodup_iff.mpr (Finset.nodup_toList G.edgeFinset)

/-- The length of `gchSequence I D` equals `G.edgeFinset.card`. -/
@[simp, grind =] theorem gchSequence_length [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ) : (gchSequence I D).length = G.edgeFinset.card := by
  simpa using (gchSequence_perm_edges I D).length_eq

end GCH

section VNSBridge

variable {V : Type*} {G : SimpleGraph V}

/-- Select a neighbor of `L` from a finite operator family `ops : Fin k → List G.Dart → List G.Dart`
minimizing `dpCost I D (ops i L)` (returning `L` when `k = 0`). -/
@[expose]
noncomputable def bestNeighbor (I : CppLcInstance G) (D : V → V → ℝ) {k : ℕ}
    (ops : Fin k → List G.Dart → List G.Dart) (L : List G.Dart) : List G.Dart :=
  match k with
  | 0 => L
  | n + 1 => (List.finRange (n + 1)).foldl (argminStep (dpCost I D) (fun i ↦ ops i L)) (ops 0 L)

lemma bestNeighbor_zero (I : CppLcInstance G) (D : V → V → ℝ)
    (ops : Fin 0 → List G.Dart → List G.Dart) (L : List G.Dart) :
    bestNeighbor I D ops L = L := rfl
lemma bestNeighbor_succ (I : CppLcInstance G) (D : V → V → ℝ) {n : ℕ}
    (ops : Fin (n + 1) → List G.Dart → List G.Dart) (L : List G.Dart) :
    bestNeighbor I D ops L =
      (List.finRange (n + 1)).foldl (argminStep (dpCost I D) (fun i ↦ ops i L)) (ops 0 L) := rfl
/-- `bestNeighbor` preserves `List.Perm` whenever every operator in `ops` does. -/
theorem bestNeighbor_perm (I : CppLcInstance G) (D : V → V → ℝ) {k : ℕ}
    {ops : Fin k → List G.Dart → List G.Dart}
    (hops : ∀ (i : Fin k) (L : List G.Dart), (ops i L).Perm L) (L : List G.Dart) :
    (bestNeighbor I D ops L).Perm L := by
  cases k with
  | zero => rw [bestNeighbor_zero]
  | succ n =>
    rw [bestNeighbor_succ]
    rcases (foldl_argmin_spec (dpCost I D) (fun i : Fin (n + 1) ↦ ops i L)
        (List.finRange (n + 1)) (ops 0 L)).1 with heq | ⟨i, -, heq⟩
    · rw [heq]; exact hops 0 L
    · rw [heq]; exact hops i L
/-- `bestNeighbor I D ops L` attains `dpCost` at most that of every candidate `ops i L`. -/
theorem dpCost_bestNeighbor_le (I : CppLcInstance G) (D : V → V → ℝ) {k : ℕ}
    (ops : Fin k → List G.Dart → List G.Dart) (L : List G.Dart) (i : Fin k) :
    dpCost I D (bestNeighbor I D ops L) ≤ dpCost I D (ops i L) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [bestNeighbor_succ]
    exact (foldl_argmin_spec (dpCost I D) (fun j : Fin (n + 1) ↦ ops j L)
      (List.finRange (n + 1)) (ops 0 L)).2.2 i (List.mem_finRange i)
/-- `L` is at least as cheap as `bestNeighbor I D ops L` if and only if no `ops i L` strictly
improves `dpCost I D L`. -/
theorem le_dpCost_bestNeighbor_iff (I : CppLcInstance G) (D : V → V → ℝ) {k : ℕ}
    (ops : Fin k → List G.Dart → List G.Dart) (L : List G.Dart) :
    dpCost I D L ≤ dpCost I D (bestNeighbor I D ops L) ↔
      ∀ i : Fin k, dpCost I D L ≤ dpCost I D (ops i L) := by
  refine ⟨fun h i ↦ le_trans h (dpCost_bestNeighbor_le I D ops L i), fun h ↦ ?_⟩
  cases k with
  | zero => rw [bestNeighbor_zero]
  | succ n =>
    rw [bestNeighbor_succ]
    rcases (foldl_argmin_spec (dpCost I D) (fun i : Fin (n + 1) ↦ ops i L)
        (List.finRange (n + 1)) (ops 0 L)).1 with heq | ⟨i, -, heq⟩
    · rw [heq]; exact h 0
    · rw [heq]; exact h i
/-- Indexed family of `2-Exchange` moves over pairs `(s, t) : Fin m × Fin m`. -/
def twoExchangeMoves (m : ℕ) (idx : Fin (m * m)) (L : List G.Dart) : List G.Dart :=
  let st := finProdFinEquiv.symm idx; twoExchangeMove st.1.val st.2.val L
/-- Indexed family of `1-Opt` moves over pairs `(s, t) : Fin m × Fin m`. -/
def oneOptMoves (m : ℕ) (idx : Fin (m * m)) (L : List G.Dart) : List G.Dart :=
  let st := finProdFinEquiv.symm idx; oneOptMove st.1.val st.2.val L
/-- Indexed family of `2-Opt` moves over pairs `(s, t) : Fin m × Fin m`. -/
def twoOptMoves (m : ℕ) (idx : Fin (m * m)) (L : List G.Dart) : List G.Dart :=
  let st := finProdFinEquiv.symm idx; twoOptMove st.1.val st.2.val L
/-- Iterated pairwise edge-exchange perturbation applying a sequence of index pairs `(s, t)` in
order via `twoExchangeMove`, modeling the `m / 5` random edge exchanges in ILS and VNS. -/
@[expose]
def iteratedExchangeMove (pairs : List (ℕ × ℕ)) (L : List G.Dart) : List G.Dart :=
  pairs.foldl (fun acc st ↦ twoExchangeMove st.1 st.2 acc) L
lemma iteratedExchangeMove_def (pairs : List (ℕ × ℕ)) (L : List G.Dart) :
    iteratedExchangeMove pairs L =
      pairs.foldl (fun acc st ↦ twoExchangeMove st.1 st.2 acc) L := rfl
@[simp, grind =] lemma iteratedExchangeMove_nil (L : List G.Dart) :
    iteratedExchangeMove [] L = L := rfl
@[simp, grind =] lemma iteratedExchangeMove_cons (st : ℕ × ℕ) (pairs : List (ℕ × ℕ))
    (L : List G.Dart) :
    iteratedExchangeMove (st :: pairs) L =
      iteratedExchangeMove pairs (twoExchangeMove st.1 st.2 L) := rfl
lemma iteratedExchangeMove_append (pairs₁ pairs₂ : List (ℕ × ℕ)) (L : List G.Dart) :
    iteratedExchangeMove (pairs₁ ++ pairs₂) L =
      iteratedExchangeMove pairs₂ (iteratedExchangeMove pairs₁ L) := by
  simp [iteratedExchangeMove_def, List.foldl_append]
/-- `iteratedExchangeMove` preserves list elements up to permutation. -/
theorem iteratedExchangeMove_perm (pairs : List (ℕ × ℕ)) (L : List G.Dart) :
    (iteratedExchangeMove pairs L).Perm L := by
  induction pairs generalizing L with
  | nil => exact List.Perm.refl L
  | cons st pairs ih =>
    rw [iteratedExchangeMove_cons]; exact (ih _).trans (twoExchangeMove_perm st.1 st.2 L)
/-- `iteratedExchangeMove` preserves list length. -/
@[simp, grind =] theorem length_iteratedExchangeMove (pairs : List (ℕ × ℕ)) (L : List G.Dart) :
    (iteratedExchangeMove pairs L).length = L.length :=
  (iteratedExchangeMove_perm pairs L).length_eq
/-- Ordered VNS neighborhood tuple for CPP-LC: `2-Exchange` (`0`), `1-Opt` (`1`), and `2-Opt`
(`2`), matching the neighborhood ordering in the paper's VNS specification. -/
noncomputable def cppLcVnsOperators (I : CppLcInstance G) (D : V → V → ℝ) (m : ℕ) :
    Fin 3 → List G.Dart → List G.Dart
  | 0 => bestNeighbor I D (twoExchangeMoves m)
  | 1 => bestNeighbor I D (oneOptMoves m)
  | 2 => bestNeighbor I D (twoOptMoves m)
/-- Simultaneous-best ILS local search operator evaluating `2-Exchange`, `1-Opt`, and `2-Opt`
and applying the best move. -/
noncomputable def cppLcIlsOperator (I : CppLcInstance G) (D : V → V → ℝ) (m : ℕ)
    (L : List G.Dart) : List G.Dart := bestNeighbor I D (cppLcVnsOperators I D m) L
lemma cppLcVnsOperators_perm (I : CppLcInstance G) (D : V → V → ℝ) (m : ℕ)
    (k : Fin 3) (L : List G.Dart) : (cppLcVnsOperators I D m k L).Perm L := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact bestNeighbor_perm I D (fun _ L' ↦ twoExchangeMove_perm _ _ L') L
  · exact bestNeighbor_perm I D (fun _ L' ↦ oneOptMove_perm _ _ L') L
  · exact bestNeighbor_perm I D (fun _ L' ↦ twoOptMove_perm _ _ L') L
  · omega
lemma cppLcIlsOperator_perm (I : CppLcInstance G) (D : V → V → ℝ) (m : ℕ) (L : List G.Dart) :
    (cppLcIlsOperator I D m L).Perm L := bestNeighbor_perm I D (cppLcVnsOperators_perm I D m) L

/-- Characterization of VNS local optimality for `cppLcVnsOperators`: a dart sequence `L` is a
local minimum for `cppLcVnsOperators I D m` if and only if no `2-Exchange`, `1-Opt`, or `2-Opt`
move with indices `< m` strictly improves `dpCost I D L`. -/
theorem isLocalMinimum_cppLcVnsOperators_iff (I : CppLcInstance G) (D : V → V → ℝ)
    (m : ℕ) (L : List G.Dart) :
    Optimization.IsLocalMinimum (dpCost I D) (cppLcVnsOperators I D m) L ↔
      (∀ s t : Fin m, dpCost I D L ≤ dpCost I D (twoExchangeMove s.val t.val L)) ∧
      (∀ s t : Fin m, dpCost I D L ≤ dpCost I D (oneOptMove s.val t.val L)) ∧
      (∀ s t : Fin m, dpCost I D L ≤ dpCost I D (twoOptMove s.val t.val L)) := by
  rw [Optimization.isLocalMinimum_iff]; constructor
  · intro h; refine ⟨fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
    · simpa [twoExchangeMoves] using
        (le_dpCost_bestNeighbor_iff I D (twoExchangeMoves m) L).mp (h 0) (finProdFinEquiv (s, t))
    · simpa [oneOptMoves] using
        (le_dpCost_bestNeighbor_iff I D (oneOptMoves m) L).mp (h 1) (finProdFinEquiv (s, t))
    · simpa [twoOptMoves] using
        (le_dpCost_bestNeighbor_iff I D (twoOptMoves m) L).mp (h 2) (finProdFinEquiv (s, t))
  · rintro ⟨hEx, h1Opt, h2Opt⟩ ⟨_ | _ | _ | k, hk⟩
    · exact (le_dpCost_bestNeighbor_iff I D (twoExchangeMoves m) L).mpr fun _ ↦ hEx _ _
    · exact (le_dpCost_bestNeighbor_iff I D (oneOptMoves m) L).mpr fun _ ↦ h1Opt _ _
    · exact (le_dpCost_bestNeighbor_iff I D (twoOptMoves m) L).mpr fun _ ↦ h2Opt _ _
    · omega

/-- ILS simultaneous local optimality is equivalent to VNS local optimality over
`2-Exchange`, `1-Opt`, and `2-Opt`. -/
theorem isLocalMinimum_cppLcIls_iff (I : CppLcInstance G) (D : V → V → ℝ)
    (m : ℕ) (L : List G.Dart) :
    Optimization.IsLocalMinimum (dpCost I D) (fun _ : Fin 1 ↦ cppLcIlsOperator I D m) L ↔
      Optimization.IsLocalMinimum (dpCost I D) (cppLcVnsOperators I D m) L := by
  rw [Optimization.isLocalMinimum_iff, Optimization.isLocalMinimum_iff]
  exact ⟨fun h ↦ (le_dpCost_bestNeighbor_iff I D (cppLcVnsOperators I D m) L).mp (h 0),
    fun h _ ↦ (le_dpCost_bestNeighbor_iff I D (cppLcVnsOperators I D m) L).mpr h⟩

/-- Monotone acceptance of an ILS step preserves `List.Perm` and never increases `dpCost`. -/
theorem acceptIfBetter_cppLcIls_perm_and_le (I : CppLcInstance G) (D : V → V → ℝ)
    (m : ℕ) (L : List G.Dart) :
    (Optimization.acceptIfBetter (dpCost I D) (cppLcIlsOperator I D m) L).2.Perm L ∧
      dpCost I D (Optimization.acceptIfBetter (dpCost I D) (cppLcIlsOperator I D m) L).2 ≤
        dpCost I D L :=
  ⟨Optimization.acceptIfBetter_preserves (Feas := fun y : List G.Dart ↦ y.Perm L)
      (List.Perm.refl L) (cppLcIlsOperator_perm I D m L),
   Optimization.acceptIfBetter_snd_le (dpCost I D) (cppLcIlsOperator I D m) L⟩

/-- A single VND sweep over `cppLcVnsOperators` preserves `List.Perm`, never increases `dpCost`,
and returns `false` if and only if `L` is a local minimum over all three neighborhoods. -/
theorem vndSweep_cppLcVns_spec (I : CppLcInstance G) (D : V → V → ℝ)
    (m : ℕ) (L : List G.Dart) :
    (Optimization.vndSweep (dpCost I D) (cppLcVnsOperators I D m) L).2.Perm L ∧
      dpCost I D (Optimization.vndSweep (dpCost I D) (cppLcVnsOperators I D m) L).2 ≤
        dpCost I D L ∧
      ((Optimization.vndSweep (dpCost I D) (cppLcVnsOperators I D m) L).1 = false ↔
        Optimization.IsLocalMinimum (dpCost I D) (cppLcVnsOperators I D m) L) :=
  ⟨Optimization.vndSweep_preserves (Feas := fun y : List G.Dart ↦ y.Perm L)
      (List.Perm.refl L) (fun k ↦ cppLcVnsOperators_perm I D m k L),
   Optimization.vndSweep_snd_le (dpCost I D) (cppLcVnsOperators I D m) L,
   Optimization.vndSweep_fst_eq_false_iff_isLocalMinimum⟩

/-- The set of `dpCost` values attained by permutations of a given dart list `L₀` is finite. -/
theorem finite_dpCost_image_perm (I : CppLcInstance G) (D : V → V → ℝ) (L₀ : List G.Dart) :
    (dpCost I D '' {L : List G.Dart | L.Perm L₀}).Finite :=
  ((List.finite_toSet L₀.permutations).subset fun _ hL ↦ List.mem_permutations.mpr hL).image
    (dpCost I D)

/-- Explicit factorial upper bound on the cardinality of distinct `dpCost` values across all
permutations of `L₀`. -/
theorem ncard_dpCost_image_perm_le (I : CppLcInstance G) (D : V → V → ℝ) (L₀ : List G.Dart) :
    (dpCost I D '' {L : List G.Dart | L.Perm L₀}).ncard ≤ L₀.length.factorial := by
  classical
  have hsub : {L : List G.Dart | L.Perm L₀} ⊆ (L₀.permutations.toFinset : Set (List G.Dart)) :=
    fun L hL ↦ by simpa [List.mem_permutations] using hL
  calc (dpCost I D '' {L : List G.Dart | L.Perm L₀}).ncard
      ≤ ({L : List G.Dart | L.Perm L₀}).ncard :=
        Set.ncard_image_le (L₀.permutations.toFinset.finite_toSet.subset hsub)
    _ ≤ (L₀.permutations.toFinset : Set (List G.Dart)).ncard :=
        Set.ncard_le_ncard hsub L₀.permutations.toFinset.finite_toSet
    _ = L₀.permutations.toFinset.card := Set.ncard_coe_finset _
    _ ≤ L₀.permutations.length := List.toFinset_card_le _
    _ = L₀.length.factorial := List.length_permutations L₀

/-- Finite-image VND convergence theorem for CPP-LC: starting from any dart sequence `L₀`,
`Optimization.vndLoop` over `2-Exchange`, `1-Opt`, and `2-Opt` converges in at most
`(dpCost I D '' {L | L.Perm L₀}).ncard` steps to a permutation of `L₀` that is locally optimal
with respect to all three neighborhoods and has cost at most `dpCost I D L₀`. -/
theorem exists_vndLoop_cppLcVns_converged (I : CppLcInstance G) (D : V → V → ℝ)
    (m : ℕ) (L₀ : List G.Dart) :
    ∃ fuel ≤ (dpCost I D '' {L : List G.Dart | L.Perm L₀}).ncard,
      (Optimization.vndLoop (dpCost I D) (cppLcVnsOperators I D m) fuel L₀).1 = true ∧
      (Optimization.vndLoop (dpCost I D) (cppLcVnsOperators I D m) fuel L₀).2.Perm L₀ ∧
      dpCost I D (Optimization.vndLoop (dpCost I D) (cppLcVnsOperators I D m) fuel L₀).2 ≤
        dpCost I D L₀ ∧
      Optimization.IsLocalMinimum (dpCost I D) (cppLcVnsOperators I D m)
        (Optimization.vndLoop (dpCost I D) (cppLcVnsOperators I D m) fuel L₀).2 :=
  Optimization.exists_vndLoop_converged_of_finite (Feas := fun y : List G.Dart ↦ y.Perm L₀)
    (finite_dpCost_image_perm I D L₀)
    (fun k _ hL ↦ (cppLcVnsOperators_perm I D m k _).trans hL) (List.Perm.refl L₀)

/-- Initializing VND at the Greedy Constructive Heuristic sequence `gchSequence I D` converges
in finitely many steps to a valid covering edge permutation that improves upon `gchSequence I D`
and is locally optimal under `2-Exchange`, `1-Opt`, and `2-Opt`. -/
theorem gch_vndLoop_converged [Fintype V] [DecidableRel G.Adj]
    (I : CppLcInstance G) (D : V → V → ℝ) :
    let L₀ := gchSequence I D
    let m := G.edgeFinset.card
    ∃ fuel ≤ (dpCost I D '' {L : List G.Dart | L.Perm L₀}).ncard,
      (Optimization.vndLoop (dpCost I D) (cppLcVnsOperators I D m) fuel L₀).1 = true ∧
      (((Optimization.vndLoop (dpCost I D) (cppLcVnsOperators I D m) fuel L₀).2).map
          SimpleGraph.Dart.edge).Perm G.edgeFinset.toList ∧
      dpCost I D (Optimization.vndLoop (dpCost I D) (cppLcVnsOperators I D m) fuel L₀).2 ≤
        dpCost I D L₀ ∧
      Optimization.IsLocalMinimum (dpCost I D) (cppLcVnsOperators I D m)
        (Optimization.vndLoop (dpCost I D) (cppLcVnsOperators I D m) fuel L₀).2 := by
  intro L₀ m
  obtain ⟨fuel, hfuel, hconv, hperm, hle, hmin⟩ := exists_vndLoop_cppLcVns_converged I D m L₀
  exact ⟨fuel, hfuel, hconv, (hperm.map SimpleGraph.Dart.edge).trans (gchSequence_perm_edges I D),
    hle, hmin⟩

/-- General VNS runner convergence and dual-bound sandwich corollary over any `List.Perm`-preserving
perturbation family `shake : Fin r → List G.Dart → List G.Dart`. -/
theorem gvnsRun_cppLc_converged {r : ℕ} (I : CppLcInstance G) (D : V → V → ℝ) (m : ℕ)
    (shake : Fin r → List G.Dart → List G.Dart)
    (hShake : ∀ j : Fin r, ∀ L : List G.Dart, (shake j L).Perm L)
    {vndFuel maxRounds : ℕ} {L₀ : List G.Dart} (_hr : 0 < r) (_hRounds : 0 < maxRounds)
    (hFuel : (dpCost I D '' {L : List G.Dart | L.Perm L₀}).ncard ≤ vndFuel)
    (hD : ∀ u v, 0 ≤ D u v) :
    let out := Optimization.gvnsRun (dpCost I D) shake (cppLcVnsOperators I D m)
      vndFuel maxRounds L₀
    out.Perm L₀ ∧ 0 ≤ dpCost I D out ∧ dpCost I D out ≤ dpCost I D L₀ ∧
      Optimization.IsLocalMinimum (dpCost I D) (cppLcVnsOperators I D m) out :=
  ⟨Optimization.gvnsRun_preserves (Feas := fun y : List G.Dart ↦ y.Perm L₀)
      (fun j _ hL ↦ (hShake j _).trans hL)
      (fun k _ hL ↦ (cppLcVnsOperators_perm I D m k _).trans hL) (List.Perm.refl L₀),
   (Optimization.gvnsRun_sandwich (Feas := fun y : List G.Dart ↦ y.Perm L₀)
      (f := dpCost I D) (shake := shake) (vnd := cppLcVnsOperators I D m)
      (vndFuel := vndFuel) (maxRounds := maxRounds)
      (fun j _ hL ↦ (hShake j _).trans hL)
      (fun k _ hL ↦ (cppLcVnsOperators_perm I D m k _).trans hL)
      (fun _ _ ↦ dpCost_nonneg I hD _) (List.Perm.refl L₀)).1,
   Optimization.gvnsRun_obj_le (dpCost I D) shake (cppLcVnsOperators I D m) vndFuel maxRounds L₀,
   Optimization.gvnsRun_isLocalMinimum_of_finite (Feas := fun y : List G.Dart ↦ y.Perm L₀)
      (finite_dpCost_image_perm I D L₀) (fun j _ hL ↦ (hShake j _).trans hL)
      (fun k _ hL ↦ (cppLcVnsOperators_perm I D m k _).trans hL) hFuel
      (List.Perm.refl L₀)⟩

/-- Concrete GVNS convergence instantiation combining GCH initialization (`gchSequence I D`) with
iterated edge-exchange perturbations (`iteratedExchangeMove (schedule j)`): outputs a valid
edge-covering permutation with nonnegative, non-increasing `dpCost` that is locally optimal under
`2-Exchange`, `1-Opt`, and `2-Opt`. -/
theorem gch_gvnsRun_iteratedExchange_converged [Fintype V] [DecidableRel G.Adj] {r : ℕ}
    (I : CppLcInstance G) (D : V → V → ℝ) (schedule : Fin r → List (ℕ × ℕ))
    {vndFuel maxRounds : ℕ} (hr : 0 < r) (hRounds : 0 < maxRounds)
    (hFuel : (dpCost I D '' {L : List G.Dart | L.Perm (gchSequence I D)}).ncard ≤ vndFuel)
    (hD : ∀ u v, 0 ≤ D u v) :
    let L₀ := gchSequence I D
    let m := G.edgeFinset.card
    let shake : Fin r → List G.Dart → List G.Dart := fun j ↦ iteratedExchangeMove (schedule j)
    let out := Optimization.gvnsRun (dpCost I D) shake (cppLcVnsOperators I D m)
      vndFuel maxRounds L₀
    out.Perm L₀ ∧ (out.map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList ∧
      0 ≤ dpCost I D out ∧ dpCost I D out ≤ dpCost I D L₀ ∧
      Optimization.IsLocalMinimum (dpCost I D) (cppLcVnsOperators I D m) out := by
  intro L₀ m shake out
  obtain ⟨hperm, hnonneg, hle, hmin⟩ := gvnsRun_cppLc_converged I D m shake
    (fun j L ↦ iteratedExchangeMove_perm (schedule j) L) hr hRounds hFuel hD
  exact ⟨hperm, (hperm.map SimpleGraph.Dart.edge).trans (gchSequence_perm_edges I D),
    hnonneg, hle, hmin⟩

end VNSBridge

end GCHAndLocalSearch

section MetaheuristicWitnesses

private lemma dpCost_triangleSwappedSeq :
    dpCost triangleInstance triangleInstance.shortestDist
      [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩] = 83 / 2 := by
  have h12 : (s((1 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have h02a : (s((0 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have h02b : (s((0 : Fin 3), 2) = s(1, 2)) = False := eq_false (by decide)
  have hl01 : triangleInstance.len s(0, 1) = 2 := by
    change (if s((0 : Fin 3), 1) = s(0, 1) then (2 : ℝ) else if s((0 : Fin 3), 1) = s(1, 2)
      then 3 else if s((0 : Fin 3), 1) = s(0, 2) then 10 else 0) = 2; simp only [↓reduceIte]
  have hl12 : triangleInstance.len s(1, 2) = 3 := by
    change (if s((1 : Fin 3), 2) = s(0, 1) then (2 : ℝ) else if s((1 : Fin 3), 2) = s(1, 2)
      then 3 else if s((1 : Fin 3), 2) = s(0, 2) then 10 else 0) = 3; simp only [h12, ↓reduceIte]
  have hl02 : triangleInstance.len s(0, 2) = 10 := by
    change (if s((0 : Fin 3), 2) = s(0, 1) then (2 : ℝ) else if s((0 : Fin 3), 2) = s(1, 2)
      then 3 else if s((0 : Fin 3), 2) = s(0, 2) then 10 else 0) = 10
    simp only [h02a, h02b, ↓reduceIte]
  have hd01 : triangleInstance.demand s(0, 1) = 3 := by
    change (if s((0 : Fin 3), 1) = s(0, 1) then (3 : ℝ) else if s((0 : Fin 3), 1) = s(1, 2)
      then 1 else if s((0 : Fin 3), 1) = s(0, 2) then 2 else 0) = 3; simp only [↓reduceIte]
  have hd12 : triangleInstance.demand s(1, 2) = 1 := by
    change (if s((1 : Fin 3), 2) = s(0, 1) then (3 : ℝ) else if s((1 : Fin 3), 2) = s(1, 2)
      then 1 else if s((1 : Fin 3), 2) = s(0, 2) then 2 else 0) = 1; simp only [h12, ↓reduceIte]
  have hd02 : triangleInstance.demand s(0, 2) = 2 := by
    change (if s((0 : Fin 3), 2) = s(0, 1) then (3 : ℝ) else if s((0 : Fin 3), 2) = s(1, 2)
      then 1 else if s((0 : Fin 3), 2) = s(0, 2) then 2 else 0) = 2
    simp only [h02a, h02b, ↓reduceIte]
  have hdepot : triangleInstance.depot = 0 := rfl
  have hW : triangleInstance.curbWeight = 1 := rfl
  have h00 := triangleInstance.shortestDist_self 0
  have h11 := triangleInstance.shortestDist_self 1
  have h22 := triangleInstance.shortestDist_self 2
  have h01 := triangleInstance_shortestDist_zero_one
  have h10 := (triangleInstance.shortestDist_symm 1 0).trans h01
  have h12' := triangleInstance_shortestDist_one_two
  have h02 := triangleInstance_shortestDist_zero_two
  have h20 := (triangleInstance.shortestDist_symm 2 0).trans h02
  simp only [dpCost_cons, dpTailCost_cons_cons, dpTailCost_singleton, suffixDemand_cons,
    suffixDemand_nil, SimpleGraph.Dart.edge_mk, CppLcInstance.serviceCost_def, hdepot, hW,
    hl01, hl12, hl02, hd01, hd12, hd02, h00, h11, h22, h01, h10, h12', h02, h20]
  norm_num

/-- Non-vacuity check for VNS operators on `triangleCounterSeq`: swapping indices `1` and `2`
strictly lowers `dpCost` from `111 / 2` to `83 / 2`, so `triangleCounterSeq` is not a local
minimum for `cppLcVnsOperators`. -/
theorem not_isLocalMinimum_triangleCounterSeq :
    ¬ Optimization.IsLocalMinimum (dpCost triangleInstance triangleInstance.shortestDist)
      (cppLcVnsOperators triangleInstance triangleInstance.shortestDist 3) triangleCounterSeq := by
  rw [isLocalMinimum_cppLcVnsOperators_iff]; rintro ⟨hEx, -, -⟩
  have hswap := hEx 1 2
  have htri : triangleCounterSeq =
      [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩] := rfl
  have hL' : twoExchangeMove (1 : Fin 3).val (2 : Fin 3).val triangleCounterSeq =
      [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩] := by
    rw [htri]; simp [twoExchangeMove_def]
  rw [dpCost_triangleCounterSeq, hL', dpCost_triangleSwappedSeq] at hswap
  norm_num at hswap

/-- Concrete instantiation of `gvnsRun_cppLc_converged` on `triangleInstance` using the
iterated edge-exchange perturbation `iteratedExchangeMove [(1, 2)]` starting from
`triangleCounterSeq`: converges in `1` outer round (`vndFuel = 6`) to a covering VNS local
minimum with strictly lower cost (`≤ 83 / 2 < 111 / 2`). -/
theorem gvnsRun_triangleCounterSeq_iteratedExchange_converged :
    let shake : Fin 1 → List triangleGraph.Dart → List triangleGraph.Dart :=
      fun _ ↦ iteratedExchangeMove [(1, 2)]
    let out := Optimization.gvnsRun (dpCost triangleInstance triangleInstance.shortestDist)
      shake (cppLcVnsOperators triangleInstance triangleInstance.shortestDist 3) 6 1
      triangleCounterSeq
    out.Perm triangleCounterSeq ∧
      (out.map SimpleGraph.Dart.edge).Perm triangleGraph.edgeFinset.toList ∧
      0 ≤ dpCost triangleInstance triangleInstance.shortestDist out ∧
      dpCost triangleInstance triangleInstance.shortestDist out ≤ 83 / 2 ∧
      dpCost triangleInstance triangleInstance.shortestDist out <
        dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq ∧
      Optimization.IsLocalMinimum (dpCost triangleInstance triangleInstance.shortestDist)
        (cppLcVnsOperators triangleInstance triangleInstance.shortestDist 3) out := by
  intro shake out
  have htri : triangleCounterSeq =
      [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩] := rfl
  have hlen : triangleCounterSeq.length = 3 := rfl
  have hfuel : (dpCost triangleInstance triangleInstance.shortestDist ''
      {L : List triangleGraph.Dart | L.Perm triangleCounterSeq}).ncard ≤ 6 :=
    (ncard_dpCost_image_perm_le triangleInstance triangleInstance.shortestDist
      triangleCounterSeq).trans (by rw [hlen]; decide)
  obtain ⟨hperm, hnonneg, -, hmin⟩ := gvnsRun_cppLc_converged triangleInstance
    triangleInstance.shortestDist 3 shake (fun _ L ↦ iteratedExchangeMove_perm [(1, 2)] L)
    Nat.zero_lt_one Nat.zero_lt_one hfuel triangleInstance.shortestDist_nonneg
  let f := dpCost triangleInstance triangleInstance.shortestDist
  let N := cppLcVnsOperators triangleInstance triangleInstance.shortestDist 3
  have h0 : f (N 0 triangleCounterSeq) ≤ 83 / 2 := by
    have hsw : twoExchangeMoves 3 (finProdFinEquiv ((1 : Fin 3), (2 : Fin 3))) triangleCounterSeq =
        [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩] := by
      simp [twoExchangeMoves, htri, twoExchangeMove_def]
    calc f (N 0 triangleCounterSeq)
        ≤ f (twoExchangeMoves 3 (finProdFinEquiv ((1 : Fin 3), (2 : Fin 3)))
            triangleCounterSeq) :=
          dpCost_bestNeighbor_le triangleInstance triangleInstance.shortestDist
            (twoExchangeMoves 3) triangleCounterSeq _
      _ = 83 / 2 := by rw [hsw]; dsimp only [f]; exact dpCost_triangleSwappedSeq
  have hlt : f (N 0 triangleCounterSeq) < f triangleCounterSeq := by
    change dpCost triangleInstance triangleInstance.shortestDist (N 0 triangleCounterSeq) <
      dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq
    rw [dpCost_triangleCounterSeq]; linarith
  have hacc : Optimization.acceptIfBetter f (N 0) triangleCounterSeq =
      (true, N 0 triangleCounterSeq) := by
    classical rw [Optimization.acceptIfBetter_def]; simp [hlt]
  have hvnd_sweep : Optimization.vndSweep f N triangleCounterSeq =
      (true, N 0 triangleCounterSeq) := by
    rw [Optimization.vndSweep_def, Optimization.vndSweepFrom_of_lt f N (by omega : 0 < 3)]
    change (let r := Optimization.acceptIfBetter f (N 0) triangleCounterSeq
      if r.1 then r else Optimization.vndSweepFrom f N 1 triangleCounterSeq) = _
    rw [hacc]; rfl
  have hvnd_loop : f (Optimization.vndLoop f N 6 triangleCounterSeq).2 ≤ 83 / 2 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, Optimization.vndLoop_succ, hvnd_sweep]
    dsimp only; simp only [↓reduceIte]
    exact (Optimization.vndLoop_snd_le f N 5 _).trans h0
  have hle83 : f out ≤ 83 / 2 := by
    change f (Optimization.gvnsRun f shake N 6 1 triangleCounterSeq) ≤ 83 / 2
    rw [Optimization.gvnsRun_def]
    exact (Optimization.gvnsLoop_snd_le f shake N 6 1 0 _).trans hvnd_loop
  exact ⟨hperm, (hperm.map SimpleGraph.Dart.edge).trans triangleCounterSeq_map_edge_perm,
    hnonneg, hle83, by rw [dpCost_triangleCounterSeq]; linarith, hmin⟩

/-- Concrete instantiation of `gvnsRun_cppLc_converged` on `fiveVertexInstance` (`m = 6` edges),
perturbing `fiveVertexSegmentedTour.dartList` with `m / 5 = 1` edge exchange
`iteratedExchangeMove [(0, 1)]` and `vndFuel = 720` (`6!`). -/
theorem gvnsRun_fiveVertex_iteratedExchange_converged {maxRounds : ℕ} (hRounds : 0 < maxRounds) :
    let L₀ := fiveVertexSegmentedTour.dartList
    let shake : Fin 1 → List fiveVertexGraph.Dart → List fiveVertexGraph.Dart :=
      fun _ ↦ iteratedExchangeMove [(0, 1)]
    let out := Optimization.gvnsRun (dpCost fiveVertexInstance fiveVertexInstance.shortestDist)
      shake (cppLcVnsOperators fiveVertexInstance fiveVertexInstance.shortestDist 6)
      720 maxRounds L₀
    out.Perm L₀ ∧
      (out.map SimpleGraph.Dart.edge).Perm fiveVertexGraph.edgeFinset.toList ∧
      0 ≤ dpCost fiveVertexInstance fiveVertexInstance.shortestDist out ∧
      dpCost fiveVertexInstance fiveVertexInstance.shortestDist out ≤
        dpCost fiveVertexInstance fiveVertexInstance.shortestDist L₀ ∧
      Optimization.IsLocalMinimum (dpCost fiveVertexInstance fiveVertexInstance.shortestDist)
        (cppLcVnsOperators fiveVertexInstance fiveVertexInstance.shortestDist 6) out := by
  intro L₀ shake out
  have hlen : L₀.length = 6 := by
    rw [SegmentedTour.length_dartList, fiveVertexGraph_edgeFinset_card]
  have hfuel : (dpCost fiveVertexInstance fiveVertexInstance.shortestDist ''
      {L : List fiveVertexGraph.Dart | L.Perm L₀}).ncard ≤ 720 :=
    (ncard_dpCost_image_perm_le fiveVertexInstance fiveVertexInstance.shortestDist L₀).trans
      (by rw [hlen]; decide)
  obtain ⟨hperm, hnonneg, hle, hmin⟩ := gvnsRun_cppLc_converged fiveVertexInstance
    fiveVertexInstance.shortestDist 6 shake (fun _ L ↦ iteratedExchangeMove_perm [(0, 1)] L)
    Nat.zero_lt_one hRounds hfuel fiveVertexInstance.shortestDist_nonneg
  exact ⟨hperm,
    (hperm.map SimpleGraph.Dart.edge).trans fiveVertexSegmentedTour.dartList_map_edge_perm,
    hnonneg, hle, hmin⟩

end MetaheuristicWitnesses

attribute [nolint defsWithUnderscore]
  argminStep insertAt oneOptMove oneOptMoves twoOptMove twoOptMoves twoExchangeMove
  twoExchangeMoves bestNeighbor edgeToDart gchSortedEdges gchSortedDarts bestInsertion
  gchSequence iteratedExchangeMove cppLcVnsOperators cppLcIlsOperator

end Papers.arxiv_2607_22542
