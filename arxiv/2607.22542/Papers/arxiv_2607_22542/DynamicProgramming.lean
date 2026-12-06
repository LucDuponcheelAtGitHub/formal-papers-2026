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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Permutation

/-!
# Chinese Postman Problem with Load-Dependent Costs: Dynamic Programming

Formalization of the linear-time dynamic programming route evaluation, exact equivalence with the
`2^m` orientation search, cost bridge to `SegmentedTour` and covering closed walks, and the
Section 2.3 dynamic programming boundary counterexample for the Chinese Postman Problem with
load-dependent costs (CPP-LC), corresponding to Section 2.3 of
Thieu Khang Nguyen, Thu Huong Dang, and Truong-Son Hy, *"A Hybrid Matheuristic Framework for the
Chinese Postman Problem with Load-Dependent Costs"* (`arXiv:2607.22542v1`,
`main.tex`).

## Main declarations

- **Directed sequence evaluation and exact `O(m)` dynamic programming**:
  - `Papers.arxiv_2607_22542.orientedDart`,
    `Papers.arxiv_2607_22542.suffixDemand`,
    `Papers.arxiv_2607_22542.orientedTailCost`,
    `Papers.arxiv_2607_22542.orientedSeqCost`,
    `Papers.arxiv_2607_22542.dpTailCost`,
    `Papers.arxiv_2607_22542.dpCost`,
    `Papers.arxiv_2607_22542.dpCost_eq_inf'_orientedSeqCost`,
    `Papers.arxiv_2607_22542.dpCost_le_orientedSeqCost`,
    `Papers.arxiv_2607_22542.exists_dir_orientedSeqCost_eq_dpCost`,
    `Papers.arxiv_2607_22542.dpCost_nonneg`,
    `Papers.arxiv_2607_22542.dpCost_symm_invariant`.
- **Bridge to `SegmentedTour` and covering walks**:
  - `Papers.arxiv_2607_22542.SegmentedTour.dartList`,
    `Papers.arxiv_2607_22542.dpCost_le_segmentedTourCost`,
    `Papers.arxiv_2607_22542.dpCost_le_segmentedTourCost_of_edge_eq`,
    `Papers.arxiv_2607_22542.exists_dartList_dpCost_le_walkCost`,
    `Papers.arxiv_2607_22542.exists_dartList_dpCost_le_tourOptVal`,
    `Papers.arxiv_2607_22542.exists_segmentedTour_cost_eq_dpCost`.
- **Section 2.3 DP boundary counterexample**:
  - `Papers.arxiv_2607_22542.literalDpTailCost`,
    `Papers.arxiv_2607_22542.literalDpCost`,
    `Papers.arxiv_2607_22542.literalDpCost_eq_dpCost_add`,
    `Papers.arxiv_2607_22542.triangleCounterSeq`,
    `Papers.arxiv_2607_22542.dpCost_triangleCounterSeq`,
    `Papers.arxiv_2607_22542.literalDpCost_triangleCounterSeq_eq_dpCost_add_two`,
    `Papers.arxiv_2607_22542.dpCost_triangleCounterSeq_lt_literalDpCost`,
    `Papers.arxiv_2607_22542.orientedSeqCost_triangleCounterSeq_min`.

## Source correspondence

Anchored to `main.tex`, Section 2.3 (unnumbered DP recurrence display,
`main.tex:233-258`): `orientedSeqCost`, `dpTailCost`, `dpCost`,
`dpCost_eq_inf'_orientedSeqCost`, `dpCost_le_segmentedTourCost`,
`exists_dartList_dpCost_le_tourOptVal`, `exists_segmentedTour_cost_eq_dpCost`,
`literalDpCost_eq_dpCost_add`, and `dpCost_triangleCounterSeq_lt_literalDpCost`.

## Formalization Notes

In Section 2.3 (`main.tex:237-253`), the dynamic programming
boundary initializes `z_1(S_{m+1}) = W * D_{j_m, 0}` and `z_2(S_{m+1}) = W * D_{i_m, 0}` while
defining a dummy edge `e_{m+1} = {0, 0}` with `f_{m+1} = 0` inside the `1 ≤ k ≤ m` recurrence.
Evaluating `k = m` adds `D_{j_m, 0}(W + 0)` (or `D_{i_m, 0}(W + 0)`)
twice, inflating the sequence cost by `min (W * D j_m depot) (W * D i_m depot)`
(`literalDpCost_eq_dpCost_add`). `main.tex:178,253` also denote the depot by `1` in `D_{1, i_1}`,
whereas `main.tex:237,253` write `0` in `e_{m+1}` and `D_{j_m, 0}`. Repaired `dpTailCost`/`dpCost`
uses zero terminal value at `m + 1`, and `dpCost_triangleCounterSeq_lt_literalDpCost` proves
`literalDpCost = dpCost + 2` on `triangleInstance`.
-/

public section

namespace Papers.arxiv_2607_22542

section DirectedSequences

variable {V : Type*} {G : SimpleGraph V}

/-- Orient dart `d` forward when `rev = false` and backward (`d.symm`) when `rev = true`. -/
@[expose]
def orientedDart (d : G.Dart) (rev : Bool) : G.Dart := if rev then d.symm else d

lemma orientedDart_def (d : G.Dart) (rev : Bool) :
    orientedDart d rev = if rev then d.symm else d := rfl

@[simp, grind =] lemma orientedDart_false (d : G.Dart) : orientedDart d false = d := rfl
@[simp, grind =] lemma orientedDart_true (d : G.Dart) : orientedDart d true = d.symm := rfl
@[simp, grind =] lemma orientedDart_edge (d : G.Dart) (rev : Bool) :
    (orientedDart d rev).edge = d.edge := by cases rev <;> simp [orientedDart_def]
@[simp, grind =] lemma orientedDart_symm (d : G.Dart) (rev : Bool) :
    orientedDart d.symm rev = orientedDart d (!rev) := by cases rev <;> simp [orientedDart_def]

/-- Total remaining demand of a dart list `L`, equal to the vehicle payload immediately before
servicing the first dart of `L`. -/
@[expose]
noncomputable def suffixDemand (I : CppLcInstance G) : List G.Dart → ℝ
  | [] => 0
  | d :: L' => I.demand d.edge + suffixDemand I L'

@[simp, grind =] lemma suffixDemand_nil (I : CppLcInstance G) : suffixDemand I [] = 0 := rfl
@[simp, grind =] lemma suffixDemand_cons (I : CppLcInstance G) (d : G.Dart) (L' : List G.Dart) :
    suffixDemand I (d :: L') = I.demand d.edge + suffixDemand I L' := rfl

/-- Remaining suffix demand along any list of darts is nonnegative. -/
theorem suffixDemand_nonneg (I : CppLcInstance G) : ∀ L : List G.Dart, 0 ≤ suffixDemand I L := by
  intro L
  induction L with
  | nil => exact le_rfl
  | cons d L' ih => exact add_nonneg (I.demand_nonneg d.edge d.edge_mem) ih

lemma suffixDemand_eq_of_map_edge (I : CppLcInstance G) {L₁ L₂ : List G.Dart}
    (h : L₁.map SimpleGraph.Dart.edge = L₂.map SimpleGraph.Dart.edge) :
    suffixDemand I L₁ = suffixDemand I L₂ := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ with | nil => rfl | cons _ _ => simp at h
  | cons d₁ L₁ ih => cases L₂ with
    | nil => simp at h
    | cons d₂ L₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [suffixDemand_cons I, suffixDemand_cons I, h.1, ih h.2]

private lemma demand_le_suffixDemand_drop (I : CppLcInstance G) (L : List G.Dart) {k : ℕ}
    (hk : k < L.length) : I.demand L[k].edge ≤ suffixDemand I (L.drop k) := by
  rw [List.drop_eq_getElem_cons hk, suffixDemand_cons]
  exact le_add_of_nonneg_right (suffixDemand_nonneg I _)

private lemma suffixDemand_drop_ofFn (I : CppLcInstance G) {n : ℕ} (f : Fin n → G.Dart) :
    ∀ (r k : ℕ), n - k = r →
      suffixDemand I ((List.ofFn f).drop k) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ k ≤ l.val), I.demand (f l).edge := by
  intro r; induction r with
  | zero =>
    intro k hk; have hle : n ≤ k := by omega
    rw [List.drop_of_length_le (by simpa using hle), suffixDemand_nil]
    have hfilt : Finset.univ.filter (fun l : Fin n ↦ k ≤ l.val) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact l.isLt.trans_le hle
    rw [hfilt, Finset.sum_empty]
  | succ r ih =>
    intro k hk; have hkn : k < n := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hkn), suffixDemand_cons, List.getElem_ofFn,
      ih (k + 1) (by omega)]
    have hfilt : Finset.univ.filter (fun l : Fin n ↦ k ≤ l.val) =
        insert ⟨k, hkn⟩ (Finset.univ.filter (fun l : Fin n ↦ k + 1 ≤ l.val)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]

/-- Suffix service and inter-segment deadheading cost of traversing `L` under orientation
`dir : Fin L.length → Bool`, starting just before servicing `L[0]` and ending upon return to
`I.depot` after `L[L.length - 1]`. -/
@[expose]
noncomputable def orientedTailCost (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (dir : Fin L.length → Bool) : ℝ :=
  ∑ k : Fin L.length,
    let dk := orientedDart L[k] (dir k)
    let nextV := if hk : k.val + 1 < L.length then
      (orientedDart L[k.val + 1] (dir ⟨k.val + 1, hk⟩)).fst else I.depot
    I.serviceCost dk.edge (suffixDemand I (L.drop k)) +
      D dk.snd nextV * (I.curbWeight + suffixDemand I (L.drop (k.val + 1)))

lemma orientedTailCost_def (I : CppLcInstance G) (D : V → V → ℝ) (L : List G.Dart)
    (dir : Fin L.length → Bool) : orientedTailCost I D L dir = ∑ k : Fin L.length,
      let dk := orientedDart L[k] (dir k)
      let nextV := if hk : k.val + 1 < L.length then
        (orientedDart L[k.val + 1] (dir ⟨k.val + 1, hk⟩)).fst else I.depot
      I.serviceCost dk.edge (suffixDemand I (L.drop k)) +
        D dk.snd nextV * (I.curbWeight + suffixDemand I (L.drop (k.val + 1))) := rfl

/-- Total load-dependent route cost of traversing a sequence of reference darts `L` under
orientations `dir : Fin L.length → Bool`, including the initial deadhead from `I.depot` to the
first dart, servicing all edges of `L`, deadheading via `D`, and returning to `I.depot` (`0` when
`L = []`). -/
@[expose]
noncomputable def orientedSeqCost (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (dir : Fin L.length → Bool) : ℝ :=
  if h : 0 < L.length then
    D I.depot (orientedDart L[0] (dir ⟨0, h⟩)).fst * (I.curbWeight + suffixDemand I L) +
      orientedTailCost I D L dir
  else 0

lemma orientedSeqCost_def (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (dir : Fin L.length → Bool) :
    orientedSeqCost I D L dir = if h : 0 < L.length then
      D I.depot (orientedDart L[0] (dir ⟨0, h⟩)).fst * (I.curbWeight + suffixDemand I L) +
        orientedTailCost I D L dir else 0 := rfl

@[simp, grind =] lemma orientedSeqCost_nil (I : CppLcInstance G) (D : V → V → ℝ)
    (dir : Fin 0 → Bool) : orientedSeqCost I D [] dir = 0 := by simp [orientedSeqCost_def]

lemma orientedSeqCost_cons (I : CppLcInstance G) (D : V → V → ℝ)
    (d : G.Dart) (L' : List G.Dart) (dir : Fin (d :: L').length → Bool) :
    orientedSeqCost I D (d :: L') dir =
      D I.depot (orientedDart d (dir 0)).fst * (I.curbWeight + suffixDemand I (d :: L')) +
        orientedTailCost I D (d :: L') dir := by
  rw [orientedSeqCost_def I]
  simp

private lemma orientedTailCost_singleton (I : CppLcInstance G) (D : V → V → ℝ)
    (d : G.Dart) (dir : Fin 1 → Bool) :
    orientedTailCost I D [d] dir =
      I.serviceCost d.edge (I.demand d.edge) +
        I.curbWeight * D (orientedDart d (dir 0)).snd I.depot := by
  simp only [orientedTailCost_def, List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Fin.val_zero, Finset.sum_singleton, Fin.getElem_fin, List.getElem_cons_zero,
    orientedDart_edge, List.drop_zero, suffixDemand_cons, suffixDemand_nil, add_zero, zero_add,
    lt_self_iff_false, ↓reduceDIte, List.drop_one, List.tail_cons]; ring

private lemma orientedTailCost_cons_cons (I : CppLcInstance G) (D : V → V → ℝ)
    (d₁ d₂ : G.Dart) (L'' : List G.Dart) (dir : Fin (d₁ :: d₂ :: L'').length → Bool) :
    orientedTailCost I D (d₁ :: d₂ :: L'') dir =
      I.serviceCost d₁.edge (suffixDemand I (d₁ :: d₂ :: L'')) +
        D (orientedDart d₁ (dir 0)).snd (orientedDart d₂ (dir 1)).fst *
          (I.curbWeight + suffixDemand I (d₂ :: L'')) +
        orientedTailCost I D (d₂ :: L'') (fun k ↦ dir k.succ) := by
  rw [orientedTailCost_def]; dsimp only [List.length_cons]
  rw [Fin.sum_univ_succ, orientedTailCost_def]; congr 1
  · simp [add_assoc]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_succ, orientedDart_edge, Fin.getElem_fin]
    have hd1 : (d₁ :: d₂ :: L'')[k.val + 1]'(Nat.succ_lt_succ k.isLt) =
        (d₂ :: L'')[k.val]'k.isLt := rfl
    simp_rw [hd1, show (d₁ :: d₂ :: L'').drop (k.val + 1) = (d₂ :: L'').drop k.val from rfl,
      show (d₁ :: d₂ :: L'').drop (k.val + 1 + 1) = (d₂ :: L'').drop (k.val + 1) from rfl]
    split_ifs with h1 h2
    · rfl
    · exact absurd (Nat.lt_of_succ_lt_succ h1) h2
    · next h2' => exact absurd (Nat.succ_lt_succ h2') h1
    · rfl

/-- Directed sequence evaluation cost is nonnegative whenever `D` is nonnegative everywhere. -/
theorem orientedSeqCost_nonneg (I : CppLcInstance G) {D : V → V → ℝ}
    (hD : ∀ u v, 0 ≤ D u v) (L : List G.Dart) (dir : Fin L.length → Bool) :
    0 ≤ orientedSeqCost I D L dir := by
  rw [orientedSeqCost_def]; split_ifs with h
  · refine add_nonneg
      (mul_nonneg (hD _ _) (add_nonneg I.curbWeight_nonneg (suffixDemand_nonneg I L))) ?_
    rw [orientedTailCost_def]; refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
    · rw [orientedDart_edge]
      exact I.serviceCost_nonneg L[k].edge_mem (demand_le_suffixDemand_drop I L k.isLt)
    · exact mul_nonneg (hD _ _) (add_nonneg I.curbWeight_nonneg (suffixDemand_nonneg I _))
  · exact le_rfl

/-- Repaired backward dynamic programming recurrence computing `(z₁(S_k), z₂(S_k))` from the
singleton base case at the final edge (equivalent to zero terminal value at `m + 1` with dummy
vertex `I.depot`). -/
@[expose]
noncomputable def dpTailCost (I : CppLcInstance G) (D : V → V → ℝ) : List G.Dart → ℝ × ℝ
  | [] => (0, 0)
  | [d] =>
    (I.serviceCost d.edge (I.demand d.edge) + I.curbWeight * D d.snd I.depot,
     I.serviceCost d.edge (I.demand d.edge) + I.curbWeight * D d.fst I.depot)
  | d₁ :: d₂ :: L' =>
    let tail := dpTailCost I D (d₂ :: L')
    let svc := I.serviceCost d₁.edge (suffixDemand I (d₁ :: d₂ :: L'))
    let w := I.curbWeight + suffixDemand I (d₂ :: L')
    (svc + min (D d₁.snd d₂.fst * w + tail.1) (D d₁.snd d₂.snd * w + tail.2),
     svc + min (D d₁.fst d₂.fst * w + tail.1) (D d₁.fst d₂.snd * w + tail.2))

@[simp, grind =] lemma dpTailCost_nil (I : CppLcInstance G) (D : V → V → ℝ) :
    dpTailCost I D [] = (0, 0) := rfl

lemma dpTailCost_singleton (I : CppLcInstance G) (D : V → V → ℝ) (d : G.Dart) :
    dpTailCost I D [d] = (I.serviceCost d.edge (I.demand d.edge) + I.curbWeight * D d.snd I.depot,
      I.serviceCost d.edge (I.demand d.edge) + I.curbWeight * D d.fst I.depot) := rfl

lemma dpTailCost_cons_cons (I : CppLcInstance G) (D : V → V → ℝ) (d₁ d₂ : G.Dart)
    (L' : List G.Dart) : dpTailCost I D (d₁ :: d₂ :: L') =
      let tail := dpTailCost I D (d₂ :: L')
      let svc := I.serviceCost d₁.edge (suffixDemand I (d₁ :: d₂ :: L'))
      let w := I.curbWeight + suffixDemand I (d₂ :: L')
      (svc + min (D d₁.snd d₂.fst * w + tail.1) (D d₁.snd d₂.snd * w + tail.2),
       svc + min (D d₁.fst d₂.fst * w + tail.1) (D d₁.fst d₂.snd * w + tail.2)) := rfl

/-- Minimum load-dependent sequence cost `z(S)` over all `2^m` edge orientations, computed in
`O(m)` time by `dpTailCost`. -/
@[expose]
noncomputable def dpCost (I : CppLcInstance G) (D : V → V → ℝ) : List G.Dart → ℝ
  | [] => 0
  | d :: L' =>
    let tail := dpTailCost I D (d :: L')
    let w := I.curbWeight + suffixDemand I (d :: L')
    min (D I.depot d.fst * w + tail.1) (D I.depot d.snd * w + tail.2)

@[simp, grind =] lemma dpCost_nil (I : CppLcInstance G) (D : V → V → ℝ) : dpCost I D [] = 0 := rfl

lemma dpCost_cons (I : CppLcInstance G) (D : V → V → ℝ) (d : G.Dart) (L' : List G.Dart) :
    dpCost I D (d :: L') = let tail := dpTailCost I D (d :: L')
      let w := I.curbWeight + suffixDemand I (d :: L')
      min (D I.depot d.fst * w + tail.1) (D I.depot d.snd * w + tail.2) := rfl

private lemma inf'_univ_congr {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ}
    (h : ∀ i, f i = g i) :
    Finset.univ.inf' Finset.univ_nonempty f = Finset.univ.inf' Finset.univ_nonempty g := by
  congr 1; exact funext h

private lemma inf'_add_left {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ℝ) (f : ι → ℝ) :
    s.inf' hs (fun i ↦ c + f i) = c + s.inf' hs f := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun i hi ↦ add_le_add_right (Finset.inf'_le f hi) c)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  exact hmin ▸ Finset.inf'_le (fun j ↦ c + f j) hi

private lemma inf'_pi_succ {n : ℕ} (f : Bool → (Fin n → Bool) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun dir : Fin (n + 1) → Bool ↦ f (dir 0) (fun k ↦ dir k.succ)) =
      min (Finset.univ.inf' Finset.univ_nonempty (fun t : Fin n → Bool ↦ f false t))
        (Finset.univ.inf' Finset.univ_nonempty (fun t : Fin n → Bool ↦ f true t)) := by
  refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' Finset.univ_nonempty _ fun dir _ ↦ ?_)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun t _ ↦ ?_
    simpa only [Fin.cons_zero, Fin.cons_succ] using Finset.inf'_le
      (fun dir : Fin (n + 1) → Bool ↦ f (dir 0) (fun k ↦ dir k.succ))
      (Finset.mem_univ (Fin.cons false t))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun t _ ↦ ?_
    simpa only [Fin.cons_zero, Fin.cons_succ] using Finset.inf'_le
      (fun dir : Fin (n + 1) → Bool ↦ f (dir 0) (fun k ↦ dir k.succ))
      (Finset.mem_univ (Fin.cons true t))
  · cases h0 : dir 0
    · exact min_le_of_left_le (Finset.inf'_le (fun t : Fin n → Bool ↦ f false t)
        (Finset.mem_univ (fun k ↦ dir k.succ)))
    · exact min_le_of_right_le (Finset.inf'_le (fun t : Fin n → Bool ↦ f true t)
        (Finset.mem_univ (fun k ↦ dir k.succ)))

private lemma fin_cons_succ_eq {α : Type*} {n : ℕ} (dir : Fin (n + 1) → α) :
    Fin.cons (dir 0) (fun k ↦ dir k.succ) = dir := by ext i; cases i using Fin.cases <;> rfl

private lemma orientedTailCost_cons_eq (I : CppLcInstance G) (D : V → V → ℝ) (d : G.Dart)
    (L : List G.Dart) (t : Fin (L.length + 1) → Bool) :
    orientedTailCost I D (d :: L) t =
      orientedTailCost I D (d :: L) (Fin.cons (t 0) (fun k ↦ t k.succ)) :=
  congrArg _ (fin_cons_succ_eq t).symm

private lemma dpTailCost_eq_inf'_orientedTailCost (I : CppLcInstance G) (D : V → V → ℝ) :
    ∀ (L' : List G.Dart) (d : G.Dart),
      (dpTailCost I D (d :: L')).1 = Finset.univ.inf' Finset.univ_nonempty
        (fun t : Fin L'.length → Bool ↦ orientedTailCost I D (d :: L') (Fin.cons false t)) ∧
      (dpTailCost I D (d :: L')).2 = Finset.univ.inf' Finset.univ_nonempty
        (fun t : Fin L'.length → Bool ↦ orientedTailCost I D (d :: L') (Fin.cons true t))
  | [], d => by
    rw [dpTailCost_singleton]
    have hf : ∀ t : Fin ([] : List G.Dart).length → Bool,
        orientedTailCost I D [d] (Fin.cons false t) =
        I.serviceCost d.edge (I.demand d.edge) + I.curbWeight * D d.snd I.depot := fun t ↦ by
      rw [orientedTailCost_singleton, Fin.cons_zero, orientedDart_false]
    have ht : ∀ t : Fin ([] : List G.Dart).length → Bool,
        orientedTailCost I D [d] (Fin.cons true t) =
        I.serviceCost d.edge (I.demand d.edge) + I.curbWeight * D d.fst I.depot := fun t ↦ by
      rw [orientedTailCost_singleton, Fin.cons_zero, orientedDart_true]; rfl
    exact ⟨((inf'_univ_congr hf).trans (Finset.inf'_const _ _)).symm,
      ((inf'_univ_congr ht).trans (Finset.inf'_const _ _)).symm⟩
  | d₂ :: L'', d₁ => by
    obtain ⟨ih1, ih2⟩ := dpTailCost_eq_inf'_orientedTailCost I D L'' d₂
    rw [dpTailCost_cons_cons]
    have hbranch : ∀ b₀ : Bool, Finset.univ.inf' Finset.univ_nonempty
          (fun t : Fin (L''.length + 1) → Bool ↦
            orientedTailCost I D (d₁ :: d₂ :: L'') (Fin.cons b₀ t)) =
        I.serviceCost d₁.edge (suffixDemand I (d₁ :: d₂ :: L'')) +
          min (D (orientedDart d₁ b₀).snd d₂.fst * (I.curbWeight + suffixDemand I (d₂ :: L'')) +
              (dpTailCost I D (d₂ :: L'')).1)
            (D (orientedDart d₁ b₀).snd d₂.snd * (I.curbWeight + suffixDemand I (d₂ :: L'')) +
              (dpTailCost I D (d₂ :: L'')).2) := by
      intro b₀
      have hsub : ∀ t : Fin (L''.length + 1) → Bool,
          orientedTailCost I D (d₁ :: d₂ :: L'') (Fin.cons b₀ t) =
            I.serviceCost d₁.edge (suffixDemand I (d₁ :: d₂ :: L'')) +
              (D (orientedDart d₁ b₀).snd (orientedDart d₂ (t 0)).fst *
                  (I.curbWeight + suffixDemand I (d₂ :: L'')) +
                orientedTailCost I D (d₂ :: L'') (Fin.cons (t 0) (fun k ↦ t k.succ))) := by
        intro t
        have h1 : (Fin.cons b₀ t : Fin (L''.length + 2) → Bool) 1 = t 0 := by
          rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
        rw [orientedTailCost_cons_cons, Fin.cons_zero, h1, add_assoc]
        congr 2
        have hfun : (fun k : Fin (d₂ :: L'').length ↦
            Fin.cons (α := fun _ ↦ Bool) b₀ t k.succ) = t := by
          funext k; simp
        rw [hfun, orientedTailCost_cons_eq I D d₂ L'' t]
      rw [inf'_univ_congr hsub, inf'_add_left]; congr 1
      refine (inf'_pi_succ (fun b₁ s ↦
        D (orientedDart d₁ b₀).snd (orientedDart d₂ b₁).fst *
            (I.curbWeight + suffixDemand I (d₂ :: L'')) +
          orientedTailCost I D (d₂ :: L'') (Fin.cons b₁ s))).trans ?_
      rw [inf'_add_left, inf'_add_left, orientedDart_false, orientedDart_true,
        SimpleGraph.Dart.fst_symm, ih1, ih2]
    exact ⟨(hbranch false).symm, (hbranch true).symm⟩

/-- Exact dynamic programming optimality: `dpCost I D L` equals the minimum of
`orientedSeqCost I D L dir` over all `2^(L.length)` orientation vectors `dir`. -/
theorem dpCost_eq_inf'_orientedSeqCost (I : CppLcInstance G) (D : V → V → ℝ) (L : List G.Dart) :
    dpCost I D L = Finset.univ.inf' Finset.univ_nonempty
      (fun dir : Fin L.length → Bool ↦ orientedSeqCost I D L dir) := by
  cases L with
  | nil =>
    rw [dpCost_nil, inf'_univ_congr (fun dir ↦ orientedSeqCost_nil I D dir), Finset.inf'_const]
  | cons d L' =>
    obtain ⟨h1, h2⟩ := dpTailCost_eq_inf'_orientedTailCost I D L' d
    have hsplit : ∀ dir : Fin (d :: L').length → Bool,
        orientedSeqCost I D (d :: L') dir =
          D I.depot (orientedDart d (dir 0)).fst * (I.curbWeight + suffixDemand I (d :: L')) +
            orientedTailCost I D (d :: L') (Fin.cons (dir 0) (fun k ↦ dir k.succ)) :=
      fun dir ↦ by rw [orientedSeqCost_cons, fin_cons_succ_eq]
    rw [dpCost_cons, inf'_univ_congr hsplit]; symm
    refine (inf'_pi_succ (fun b₀ t ↦
      D I.depot (orientedDart d b₀).fst * (I.curbWeight + suffixDemand I (d :: L')) +
        orientedTailCost I D (d :: L') (Fin.cons b₀ t))).trans ?_
    rw [inf'_add_left, inf'_add_left, orientedDart_false, orientedDart_true,
      SimpleGraph.Dart.fst_symm, ← h1, ← h2]

/-- The dynamic programming value `dpCost I D L` is a lower bound on `orientedSeqCost I D L dir`
for every orientation vector `dir`. -/
theorem dpCost_le_orientedSeqCost (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) (dir : Fin L.length → Bool) :
    dpCost I D L ≤ orientedSeqCost I D L dir :=
  (dpCost_eq_inf'_orientedSeqCost I D L).symm ▸
    Finset.inf'_le (fun dir' ↦ orientedSeqCost I D L dir') (Finset.mem_univ dir)

/-- For any dart sequence `L`, there exists an orientation vector `dir : Fin L.length → Bool`
attaining `dpCost I D L`. -/
theorem exists_dir_orientedSeqCost_eq_dpCost (I : CppLcInstance G) (D : V → V → ℝ)
    (L : List G.Dart) :
    ∃ dir : Fin L.length → Bool, orientedSeqCost I D L dir = dpCost I D L := by
  obtain ⟨dir, -, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun dir : Fin L.length → Bool ↦ orientedSeqCost I D L dir)
  exact ⟨dir, by rw [dpCost_eq_inf'_orientedSeqCost, hmin]⟩

/-- The dynamic programming cost `dpCost I D L` is nonnegative whenever `D` is everywhere
nonnegative. -/
theorem dpCost_nonneg (I : CppLcInstance G) {D : V → V → ℝ}
    (hD : ∀ u v, 0 ≤ D u v) (L : List G.Dart) : 0 ≤ dpCost I D L := by
  obtain ⟨dir, hdir⟩ := exists_dir_orientedSeqCost_eq_dpCost I D L
  exact hdir ▸ orientedSeqCost_nonneg I hD L dir

private lemma dpCost_le_of_map_edge_eq (I : CppLcInstance G) (D : V → V → ℝ)
    {L₁ L₂ : List G.Dart} (h : L₁.map SimpleGraph.Dart.edge = L₂.map SimpleGraph.Dart.edge) :
    dpCost I D L₂ ≤ dpCost I D L₁ := by
  classical
  have hlen : L₁.length = L₂.length := by simpa using congrArg List.length h
  obtain ⟨dir₁, hdir₁⟩ := exists_dir_orientedSeqCost_eq_dpCost I D L₁
  let dir₂ : Fin L₂.length → Bool := fun k ↦
    if L₂[k.val] = L₁[k.val]'(Nat.lt_of_lt_of_eq k.isLt hlen.symm) then
      dir₁ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hlen.symm⟩
    else !(dir₁ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hlen.symm⟩)
  have hdart : ∀ (k : Fin L₂.length), orientedDart L₂[k.val] (dir₂ k) =
      orientedDart (L₁[k.val]'(Nat.lt_of_lt_of_eq k.isLt hlen.symm))
        (dir₁ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hlen.symm⟩) := by
    intro k; have hlt1 : k.val < L₁.length := Nat.lt_of_lt_of_eq k.isLt hlen.symm
    have hedge : L₂[k.val].edge = L₁[k.val].edge := by
      have hk := congrArg (fun l : List (Sym2 V) ↦ l[k.val]?) h
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hlt1,
        List.getElem?_eq_getElem k.isLt] at hk; simpa using hk.symm
    rcases (SimpleGraph.dart_edge_eq_iff L₂[k.val] L₁[k.val]).mp hedge with heq | hsymm
    · simp only [dir₂, heq, ↓reduceIte]
    · have hne : L₁[k.val].symm ≠ L₁[k.val] := SimpleGraph.Dart.symm_ne _
      simp only [dir₂, hsymm, hne, ↓reduceIte, orientedDart_symm, Bool.not_not]
  have hseq : orientedSeqCost I D L₂ dir₂ = orientedSeqCost I D L₁ dir₁ := by
    rw [orientedSeqCost_def, orientedSeqCost_def]; split_ifs with h2 h1
    · rw [hdart ⟨0, h2⟩, suffixDemand_eq_of_map_edge I h.symm]; congr 1
      rw [orientedTailCost_def, orientedTailCost_def]
      refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun k ↦ ?_
      have hs1 := suffixDemand_eq_of_map_edge I (by rw [List.map_drop, List.map_drop, h] :
        (L₁.drop k.val).map _ = (L₂.drop k.val).map _)
      have hs2 := suffixDemand_eq_of_map_edge I (by rw [List.map_drop, List.map_drop, h] :
        (L₁.drop (k.val + 1)).map _ = (L₂.drop (k.val + 1)).map _)
      simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, ← hs1, ← hs2, hdart k]
      congr 2; split_ifs with hk2 hk1
      · exact congrArg (D _) (congrArg (fun d : G.Dart ↦ d.fst) (hdart ⟨k.val + 1, hk2⟩))
      · omega
      · omega
      · rfl
    · omega
    · omega
    · rfl
  exact (dpCost_le_orientedSeqCost I D L₂ dir₂).trans_eq (hseq.trans hdir₁)

/-- Invariance of `dpCost` under replacing any subset of reference darts by their reversals
`d.symm` (equivalently, `dpCost` depends only on the underlying edge sequence
`L.map SimpleGraph.Dart.edge`). -/
theorem dpCost_symm_invariant (I : CppLcInstance G) (D : V → V → ℝ) {L₁ L₂ : List G.Dart}
    (h : L₁.map SimpleGraph.Dart.edge = L₂.map SimpleGraph.Dart.edge) :
    dpCost I D L₁ = dpCost I D L₂ :=
  le_antisymm (dpCost_le_of_map_edge_eq I D h.symm) (dpCost_le_of_map_edge_eq I D h)

/-- Flipping a single dart at index `k` in `L` leaves `dpCost` unchanged. -/
theorem dpCost_set_symm (I : CppLcInstance G) (D : V → V → ℝ) (L : List G.Dart)
    {k : ℕ} (hk : k < L.length) : dpCost I D (L.set k L[k].symm) = dpCost I D L := by
  refine dpCost_symm_invariant I D ?_
  rw [List.map_set, SimpleGraph.Dart.edge_symm,
    ← List.getElem_map (f := SimpleGraph.Dart.edge) (h := by simpa using hk)]
  exact List.set_getElem_self (by simpa using hk)

end DirectedSequences

section SegmentedTourBridge

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {I : CppLcInstance G}

/-- The ordered list of serviced darts `S.serviceDart` of a `SegmentedTour`. -/
@[expose]
def SegmentedTour.dartList {hm : 0 < G.edgeFinset.card} (S : SegmentedTour I hm) : List G.Dart :=
  List.ofFn S.serviceDart

lemma SegmentedTour.dartList_def {hm : 0 < G.edgeFinset.card} (S : SegmentedTour I hm) :
    S.dartList = List.ofFn S.serviceDart := rfl

@[simp, grind =] lemma SegmentedTour.length_dartList {hm : 0 < G.edgeFinset.card}
    (S : SegmentedTour I hm) : S.dartList.length = G.edgeFinset.card := by
  rw [SegmentedTour.dartList_def, List.length_ofFn]

/-- The edge sequence of `S.dartList` is a permutation of `G.edgeFinset.toList`. -/
theorem SegmentedTour.dartList_map_edge_perm {hm : 0 < G.edgeFinset.card}
    (S : SegmentedTour I hm) :
    (S.dartList.map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList := by
  classical
  have hnodup : (S.dartList.map SimpleGraph.Dart.edge).Nodup := by
    rw [SegmentedTour.dartList_def, List.map_ofFn]
    exact List.nodup_ofFn.mpr fun _ _ h ↦ S.edge_injective h
  refine (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr fun e ↦ ?_
  simp only [SegmentedTour.dartList_def, List.map_ofFn, List.mem_ofFn, Function.comp_apply,
    Finset.mem_toList, SimpleGraph.mem_edgeFinset]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (S.serviceDart k).edge_mem, S.mem_image_serviceDart_edge⟩

private lemma suffixDemand_drop_dartList_eq_loadBefore {hm : 0 < G.edgeFinset.card}
    (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    suffixDemand I (S.dartList.drop k.val) = S.loadBefore k := by
  rw [SegmentedTour.dartList_def, suffixDemand_drop_ofFn I S.serviceDart
    (G.edgeFinset.card - k.val) k.val rfl, SegmentedTour.loadBefore_def, ← S.sum_demand_serviceDart]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin G.edgeFinset.card))
    (fun l ↦ l < k) (fun l ↦ I.demand (S.serviceDart l).edge)
  have hnot : Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ ¬l < k) =
      Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ k.val ≤ l.val) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, not_lt]
  rw [hnot] at hpart; linarith

private lemma suffixDemand_drop_succ_dartList_eq_loadAfter {hm : 0 < G.edgeFinset.card}
    (S : SegmentedTour I hm) (k : Fin G.edgeFinset.card) :
    suffixDemand I (S.dartList.drop (k.val + 1)) = S.loadAfter k := by
  rw [SegmentedTour.dartList_def, suffixDemand_drop_ofFn I S.serviceDart
    (G.edgeFinset.card - (k.val + 1)) (k.val + 1) rfl, SegmentedTour.loadAfter_def,
    ← S.sum_demand_serviceDart]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin G.edgeFinset.card))
    (fun l ↦ l ≤ k) (fun l ↦ I.demand (S.serviceDart l).edge)
  have hnot : Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ ¬l ≤ k) =
      Finset.univ.filter (fun l : Fin G.edgeFinset.card ↦ k.val + 1 ≤ l.val) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le,
      Nat.lt_iff_add_one_le]
  rw [hnot] at hpart; linarith

/-- For any `SegmentedTour S`, the DP cost of `S.dartList` with shortest-path distances
`I.shortestDist` is at most `S.segmentedTourCost`. -/
theorem dpCost_le_segmentedTourCost {hm : 0 < G.edgeFinset.card} (S : SegmentedTour I hm) :
    dpCost I I.shortestDist S.dartList ≤ S.segmentedTourCost := by
  refine (dpCost_le_orientedSeqCost I I.shortestDist S.dartList (fun _ ↦ false)).trans ?_
  rw [orientedSeqCost_def]
  have hlen_pos : 0 < S.dartList.length := by rw [S.length_dartList]; exact hm
  simp only [hlen_pos, ↓reduceDIte]
  have hinit : I.shortestDist I.depot (orientedDart S.dartList[0] false).fst = 0 := by
    simp only [orientedDart_false, SegmentedTour.dartList_def, List.getElem_ofFn, S.fst_zero,
      I.shortestDist_self]
  rw [hinit, zero_mul, zero_add, orientedTailCost_def, SegmentedTour.segmentedTourCost_def]
  have heq_sum :
      (∑ k : Fin S.dartList.length,
        let dk := orientedDart S.dartList[k] false
        let nextV := if hk : k.val + 1 < S.dartList.length then
            (orientedDart S.dartList[k.val + 1] false).fst else I.depot
        I.serviceCost dk.edge (suffixDemand I (S.dartList.drop k)) +
          I.shortestDist dk.snd nextV *
            (I.curbWeight + suffixDemand I (S.dartList.drop (k.val + 1)))) =
      ∑ k : Fin G.edgeFinset.card,
        (I.serviceCost (S.serviceDart k).edge (S.loadBefore k) +
          I.shortestDist (S.serviceDart k).snd (S.nextStart k) *
            (I.curbWeight + S.loadAfter k)) := by
    refine Fintype.sum_equiv (finCongr S.length_dartList) _ _ fun k ↦ ?_
    have hk_get : S.dartList[k.val] = S.serviceDart (k.cast S.length_dartList) := by
      simp only [SegmentedTour.dartList_def, List.getElem_ofFn]; exact congrArg S.serviceDart rfl
    have hnext : (if hk : k.val + 1 < S.dartList.length then
        (orientedDart S.dartList[k.val + 1] false).fst else I.depot) =
        S.nextStart (k.cast S.length_dartList) := by
      rw [SegmentedTour.nextStart_def]; have hlen := S.length_dartList
      simp only [Fin.val_cast]; split_ifs with h1 h2
      · simp only [orientedDart_false, SegmentedTour.dartList_def, List.getElem_ofFn]
      · omega
      · omega
      · rfl
    simp only [orientedDart_false, Fin.getElem_fin, finCongr_apply]
    rw [hk_get, ← suffixDemand_drop_dartList_eq_loadBefore S (k.cast S.length_dartList),
      ← suffixDemand_drop_succ_dartList_eq_loadAfter S (k.cast S.length_dartList)]
    change I.serviceCost _ _ + I.shortestDist _ (if hk : k.val + 1 < S.dartList.length then
        (orientedDart S.dartList[k.val + 1] false).fst else I.depot) * _ = _
    rw [hnext]; rfl
  rw [heq_sum]
  refine Finset.sum_le_sum fun k _ ↦ add_le_add le_rfl ?_
  exact mul_le_mul_of_nonneg_right (I.shortestDist_le_walk_weight (S.deadheadWalk k))
    (add_nonneg I.curbWeight_nonneg (S.loadAfter_nonneg k))

/-- Any reference dart list `L` having the same underlying edge sequence as `S.dartList` has
`dpCost I I.shortestDist L ≤ S.segmentedTourCost`. -/
theorem dpCost_le_segmentedTourCost_of_edge_eq {hm : 0 < G.edgeFinset.card}
    (S : SegmentedTour I hm) {L : List G.Dart}
    (hL : L.map SimpleGraph.Dart.edge = S.dartList.map SimpleGraph.Dart.edge) :
    dpCost I I.shortestDist L ≤ S.segmentedTourCost :=
  (dpCost_symm_invariant I I.shortestDist hL).symm ▸ dpCost_le_segmentedTourCost S

/-- Every covering closed walk `w` at `I.depot` admits a covering dart sequence `S.dartList` whose
`dpCost` under `I.shortestDist` is at most `I.walkCost w`. -/
theorem exists_dartList_dpCost_le_walkCost [DecidableEq V] (hm : 0 < G.edgeFinset.card)
    {w : G.Walk I.depot I.depot} (hw : IsCoveringTour G I.depot w) :
    ∃ S : SegmentedTour I hm, dpCost I I.shortestDist S.dartList ≤ I.walkCost w := by
  obtain ⟨S, -, hle⟩ := exists_simple_segmentedTour_of_isCoveringTour I hm hw
  exact ⟨S, (dpCost_le_segmentedTourCost S).trans hle⟩

/-- On any finite connected graph with at least one edge, there exists a covering dart sequence `L`
whose edges permute `G.edgeFinset.toList` and whose DP cost is at most `I.tourOptVal`. -/
theorem exists_dartList_dpCost_le_tourOptVal [DecidableEq V] (hm : 0 < G.edgeFinset.card)
    (hG : G.Connected) :
    ∃ L : List G.Dart, (L.map SimpleGraph.Dart.edge).Perm G.edgeFinset.toList ∧
      dpCost I I.shortestDist L ≤ I.tourOptVal := by
  obtain ⟨w, hw, hopt⟩ := I.exists_optimal_coveringTour hG
  obtain ⟨S, hle⟩ := exists_dartList_dpCost_le_walkCost hm hw
  exact ⟨S.dartList, S.dartList_map_edge_perm, hopt ▸ hle⟩

private lemma walk_weight_copy {V' : Type*} {G' : SimpleGraph V'} (w : V' → V' → ℝ)
    {u v u' v' : V'} (p : G'.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).weight w = p.weight w := by subst hu; subst hv; rfl

/-- Realizability bridge: if a covering dart sequence `L` of length `G.edgeFinset.card` with
distinct edges and orientation `dir` starts at `I.depot` and admits deadheading walks attaining
`I.shortestDist` using only edges from earlier segments, then those data assemble into a
`SegmentedTour` whose `segmentedTourCost` equals `orientedSeqCost I I.shortestDist L dir`. -/
theorem exists_segmentedTour_cost_eq_dpCost (hm : 0 < G.edgeFinset.card)
    (L : List G.Dart) (dir : Fin L.length → Bool) (hlen : L.length = G.edgeFinset.card)
    (hinj : Function.Injective (fun k : Fin L.length ↦ L[k].edge))
    (hstart : (orientedDart L[0] (dir ⟨0, hlen ▸ hm⟩)).fst = I.depot)
    (hwalks : ∀ k : Fin L.length,
      ∃ p : G.Walk (orientedDart L[k] (dir k)).snd
        (if hk : k.val + 1 < L.length then (orientedDart L[k.val + 1] (dir ⟨k.val + 1, hk⟩)).fst
        else I.depot),
        p.weight I.adjLen =
          I.shortestDist (orientedDart L[k] (dir k)).snd
            (if hk : k.val + 1 < L.length then (orientedDart L[k.val + 1] (dir ⟨k.val + 1, hk⟩)).fst
            else I.depot) ∧
          ∀ e ∈ p.edges, ∃ l ≤ k, e = L[l].edge) :
    ∃ S : SegmentedTour I hm,
      S.dartList.map SimpleGraph.Dart.edge = L.map SimpleGraph.Dart.edge ∧
      S.segmentedTourCost = orientedSeqCost I I.shortestDist L dir := by
  classical
  let dFun : Fin G.edgeFinset.card → G.Dart := fun k ↦
    orientedDart L[k.cast hlen.symm] (dir (k.cast hlen.symm))
  have hinj' : Function.Injective (fun k ↦ (dFun k).edge) := fun a b hab ↦ by
    simp only [dFun, orientedDart_edge] at hab; exact (Fin.cast_injective hlen.symm) (hinj hab)
  let walkFun : ∀ k : Fin G.edgeFinset.card,
      G.Walk (dFun k).snd
        (if h : k.val + 1 < G.edgeFinset.card then (dFun ⟨k.val + 1, h⟩).fst else I.depot) :=
    fun k ↦ (hwalks (k.cast hlen.symm)).choose.copy rfl (by
      simp only [Fin.val_cast]; split_ifs with h1 h2 <;> [rfl; omega; omega; rfl])
  let S : SegmentedTour I hm :=
    { serviceDart := dFun, edge_injective := hinj', fst_zero := by simpa [dFun] using hstart,
      deadheadWalk := walkFun, deadhead_mem_prefix := fun k e he ↦ by
        simp only [walkFun, SimpleGraph.Walk.edges_copy] at he
        obtain ⟨l, hl_le, hl_eq⟩ := (hwalks (k.cast hlen.symm)).choose_spec.2 e he
        exact ⟨l.cast hlen, hl_le, by simp [dFun, hl_eq]⟩ }
  have hmap : S.dartList.map SimpleGraph.Dart.edge = L.map SimpleGraph.Dart.edge :=
    List.ext_getElem (by simp [S, hlen]) fun i hi1 hi2 ↦ by
      simp [S, SegmentedTour.dartList_def, dFun]
  refine ⟨S, hmap, ?_⟩
  have hsuf : ∀ k : Fin G.edgeFinset.card,
      S.loadBefore k = suffixDemand I (L.drop k.val) ∧
      S.loadAfter k = suffixDemand I (L.drop (k.val + 1)) := fun k ↦
    ⟨(suffixDemand_drop_dartList_eq_loadBefore S k).symm.trans (suffixDemand_eq_of_map_edge I
        (by rw [List.map_drop, List.map_drop, hmap])),
     (suffixDemand_drop_succ_dartList_eq_loadAfter S k).symm.trans (suffixDemand_eq_of_map_edge I
        (by rw [List.map_drop, List.map_drop, hmap]))⟩
  rw [S.segmentedTourCost_def, orientedSeqCost_def]
  have hlen_pos : 0 < L.length := hlen ▸ hm
  have hinit : I.shortestDist I.depot (orientedDart L[0] (dir ⟨0, hlen_pos⟩)).fst = 0 := by
    rw [hstart, I.shortestDist_self]
  simp only [hlen_pos, ↓reduceDIte, hinit, zero_mul, zero_add, orientedTailCost_def]
  refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun k ↦ ?_
  have hwt : (S.deadheadWalk k).weight I.adjLen =
      I.shortestDist (orientedDart L[k.val] (dir (k.cast hlen.symm))).snd
        (if hk : k.val + 1 < L.length then (orientedDart L[k.val + 1] (dir ⟨k.val + 1, hk⟩)).fst
        else I.depot) := by
    change (walkFun k).weight I.adjLen = _
    rw [walk_weight_copy, (hwalks (k.cast hlen.symm)).choose_spec.1]
    simp only [Fin.getElem_fin, Fin.val_cast]
  obtain ⟨hlb, hla⟩ := hsuf k
  rw [hlb, hla, hwt]
  simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, S, dFun, orientedDart_edge]

end SegmentedTourBridge

section BoundaryDiscrepancyCounterexample

/-- Literal Section 2.3 DP tail recurrence (lines 243–253 of `main.tex`), applying the `k = m`
step to the dummy terminal edge `{I.depot, I.depot}` with `f_{m+1} = 0` alongside
`z₁(S_{m+1}) = I.curbWeight * D d.snd I.depot` and
`z₂(S_{m+1}) = I.curbWeight * D d.fst I.depot`. -/
noncomputable def literalDpTailCost {V : Type*} {G : SimpleGraph V}
    (I : CppLcInstance G) (D : V → V → ℝ) : List G.Dart → ℝ × ℝ
  | [] => (0, 0)
  | [d] =>
    let z1Next := I.curbWeight * D d.snd I.depot
    let z2Next := I.curbWeight * D d.fst I.depot
    let svc := I.serviceCost d.edge (I.demand d.edge)
    let w := I.curbWeight + 0
    (svc + min (D d.snd I.depot * w + z1Next) (D d.snd I.depot * w + z2Next),
     svc + min (D d.fst I.depot * w + z1Next) (D d.fst I.depot * w + z2Next))
  | d₁ :: d₂ :: L' =>
    let tail := literalDpTailCost I D (d₂ :: L')
    let svc := I.serviceCost d₁.edge (suffixDemand I (d₁ :: d₂ :: L'))
    let w := I.curbWeight + suffixDemand I (d₂ :: L')
    (svc + min (D d₁.snd d₂.fst * w + tail.1) (D d₁.snd d₂.snd * w + tail.2),
     svc + min (D d₁.fst d₂.fst * w + tail.1) (D d₁.fst d₂.snd * w + tail.2))

/-- Literal Section 2.3 DP sequence cost `z(S)` induced by `literalDpTailCost`. -/
@[expose]
noncomputable def literalDpCost {V : Type*} {G : SimpleGraph V}
    (I : CppLcInstance G) (D : V → V → ℝ) : List G.Dart → ℝ
  | [] => 0
  | d :: L' =>
    let tail := literalDpTailCost I D (d :: L')
    let w := I.curbWeight + suffixDemand I (d :: L')
    min (D I.depot d.fst * w + tail.1) (D I.depot d.snd * w + tail.2)

@[simp, grind =] lemma literalDpCost_nil {V : Type*} {G : SimpleGraph V}
    (I : CppLcInstance G) (D : V → V → ℝ) : literalDpCost I D [] = 0 := rfl

lemma literalDpCost_cons {V : Type*} {G : SimpleGraph V}
    (I : CppLcInstance G) (D : V → V → ℝ) (d : G.Dart) (L' : List G.Dart) :
    literalDpCost I D (d :: L') = let tail := literalDpTailCost I D (d :: L')
      let w := I.curbWeight + suffixDemand I (d :: L')
      min (D I.depot d.fst * w + tail.1) (D I.depot d.snd * w + tail.2) := rfl

private lemma literalDpTailCost_eq_dpTailCost_add {V : Type*} {G : SimpleGraph V}
    (I : CppLcInstance G) (D : V → V → ℝ) :
    ∀ (L' : List G.Dart) (d : G.Dart),
      let last := (d :: L').getLast (List.cons_ne_nil d L')
      let extra := min (I.curbWeight * D last.snd I.depot) (I.curbWeight * D last.fst I.depot)
      (literalDpTailCost I D (d :: L')).1 = (dpTailCost I D (d :: L')).1 + extra ∧
      (literalDpTailCost I D (d :: L')).2 = (dpTailCost I D (d :: L')).2 + extra
  | [], d => by
    simp only [List.getLast_singleton, literalDpTailCost, dpTailCost_singleton, add_zero]
    exact ⟨by rw [mul_comm (D d.snd I.depot) I.curbWeight, min_add_add_left, add_assoc],
      by rw [mul_comm (D d.fst I.depot) I.curbWeight, min_add_add_left, add_assoc]⟩
  | d₂ :: L'', d₁ => by
    obtain ⟨ih1, ih2⟩ := literalDpTailCost_eq_dpTailCost_add I D L'' d₂
    have hlast : (d₁ :: d₂ :: L'').getLast (List.cons_ne_nil d₁ _) =
        (d₂ :: L'').getLast (List.cons_ne_nil d₂ L'') := rfl
    dsimp only at ih1 ih2 ⊢; rw [hlast]
    simp only [literalDpTailCost, dpTailCost_cons_cons, ih1, ih2]
    exact ⟨by simp only [← add_assoc, min_add_add_right],
      by simp only [← add_assoc, min_add_add_right]⟩

/-- The literal Section 2.3 DP recurrence double-counts the minimum return-to-depot cost at the
final edge `last = L.getLast hL`. -/
theorem literalDpCost_eq_dpCost_add {V : Type*} {G : SimpleGraph V}
    (I : CppLcInstance G) (D : V → V → ℝ) {L : List G.Dart} (hL : L ≠ []) :
    let last := L.getLast hL
    literalDpCost I D L = dpCost I D L +
      min (I.curbWeight * D last.snd I.depot) (I.curbWeight * D last.fst I.depot) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons d L' =>
    obtain ⟨h1, h2⟩ := literalDpTailCost_eq_dpTailCost_add I D L' d
    rw [literalDpCost_cons, dpCost_cons]; dsimp only at h1 h2 ⊢; rw [h1, h2]
    simp only [← add_assoc, min_add_add_right]

/-- Three-edge reference sequence `[(0, 1), (0, 2), (1, 2)]` on `triangleGraph` (`K_3`). -/
@[expose]
def triangleCounterSeq : List triangleGraph.Dart :=
  [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]

/-- `triangleCounterSeq` covers all `3` edges of `triangleGraph` without duplicates. -/
theorem triangleCounterSeq_map_edge_perm :
    (triangleCounterSeq.map SimpleGraph.Dart.edge).Perm triangleGraph.edgeFinset.toList := by
  have hnodup : (triangleCounterSeq.map SimpleGraph.Dart.edge).Nodup := by simp [triangleCounterSeq]
  refine (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr fun e ↦ ?_
  simp only [triangleCounterSeq, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, SimpleGraph.Dart.edge_mk, Finset.mem_toList, SimpleGraph.mem_edgeFinset]
  rw [triangleGraph_def]; induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.eq_iff]
    rcases u with ⟨_ | _ | _ | u, hu⟩ <;> rcases v with ⟨_ | _ | _ | v, hv⟩ <;> simp <;> omega

private lemma triangleInstance_len_eval :
    triangleInstance.len s(0, 1) = 2 ∧ triangleInstance.len s(1, 2) = 3 ∧
    triangleInstance.len s(0, 2) = 10 := by
  have hf12 : (s((1 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have hf02a : (s((0 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have hf02b : (s((0 : Fin 3), 2) = s(1, 2)) = False := eq_false (by decide)
  refine ⟨?_, ?_, ?_⟩
  · change (if s((0 : Fin 3), 1) = s(0, 1) then (2 : ℝ) else if s((0 : Fin 3), 1) = s(1, 2)
      then 3 else if s((0 : Fin 3), 1) = s(0, 2) then 10 else 0) = 2
    simp only [↓reduceIte]
  · change (if s((1 : Fin 3), 2) = s(0, 1) then (2 : ℝ) else if s((1 : Fin 3), 2) = s(1, 2)
      then 3 else if s((1 : Fin 3), 2) = s(0, 2) then 10 else 0) = 3
    simp only [hf12, ↓reduceIte]
  · change (if s((0 : Fin 3), 2) = s(0, 1) then (2 : ℝ) else if s((0 : Fin 3), 2) = s(1, 2)
      then 3 else if s((0 : Fin 3), 2) = s(0, 2) then 10 else 0) = 10
    simp only [hf02a, hf02b, ↓reduceIte]

private lemma triangleInstance_demand_eval :
    triangleInstance.demand s(0, 1) = 3 ∧ triangleInstance.demand s(1, 2) = 1 ∧
    triangleInstance.demand s(0, 2) = 2 := by
  have hf12 : (s((1 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have hf02a : (s((0 : Fin 3), 2) = s(0, 1)) = False := eq_false (by decide)
  have hf02b : (s((0 : Fin 3), 2) = s(1, 2)) = False := eq_false (by decide)
  refine ⟨?_, ?_, ?_⟩
  · change (if s((0 : Fin 3), 1) = s(0, 1) then (3 : ℝ) else if s((0 : Fin 3), 1) = s(1, 2)
      then 1 else if s((0 : Fin 3), 1) = s(0, 2) then 2 else 0) = 3
    simp only [↓reduceIte]
  · change (if s((1 : Fin 3), 2) = s(0, 1) then (3 : ℝ) else if s((1 : Fin 3), 2) = s(1, 2)
      then 1 else if s((1 : Fin 3), 2) = s(0, 2) then 2 else 0) = 1
    simp only [hf12, ↓reduceIte]
  · change (if s((0 : Fin 3), 2) = s(0, 1) then (3 : ℝ) else if s((0 : Fin 3), 2) = s(1, 2)
      then 1 else if s((0 : Fin 3), 2) = s(0, 2) then 2 else 0) = 2
    simp only [hf02a, hf02b, ↓reduceIte]

/-- Shortest-path distance between vertices `0` and `1` on `triangleInstance` is `2`. -/
theorem triangleInstance_shortestDist_zero_one : triangleInstance.shortestDist 0 1 = 2 := by
  have h01 : triangleInstance.adjLen 0 1 = 2 :=
    (triangleInstance.adjLen_of_adj (by decide : triangleGraph.Adj 0 1)).trans
      triangleInstance_len_eval.1
  have h02 : triangleInstance.adjLen 0 2 = 10 :=
    (triangleInstance.adjLen_of_adj (by decide : triangleGraph.Adj 0 2)).trans
      triangleInstance_len_eval.2.2
  let p : triangleGraph.Walk 0 1 := .cons (by decide : triangleGraph.Adj 0 1) .nil
  have hp : p.weight triangleInstance.adjLen = 2 := by
    rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, h01, add_zero]
  refine le_antisymm ((triangleInstance.shortestDist_le_walk_weight p).trans_eq hp) ?_
  rw [CppLcInstance.shortestDist_def, SimpleGraph.weightedDist_def]
  refine le_csInf ⟨2, p, hp⟩ ?_; rintro _ ⟨q, rfl⟩
  cases q with | @cons _ b _ hab q' =>
    rw [SimpleGraph.Walk.weight_cons]
    have hnonneg : 0 ≤ q'.weight triangleInstance.adjLen :=
      q'.weight_nonneg fun _ _ _ ↦ triangleInstance.adjLen_nonneg _ _
    have hne : b ≠ 0 := hab.ne.symm
    have hstep : 2 ≤ triangleInstance.adjLen 0 b := by
      rcases b with ⟨_ | _ | _ | b, hb⟩
      · exact absurd rfl hne
      · change 2 ≤ triangleInstance.adjLen 0 1; rw [h01]
      · change 2 ≤ triangleInstance.adjLen 0 2; rw [h02]; norm_num
      · omega
    linarith

/-- Shortest-path distance between vertices `1` and `2` on `triangleInstance` is `3`. -/
theorem triangleInstance_shortestDist_one_two : triangleInstance.shortestDist 1 2 = 3 := by
  have h01 : triangleInstance.adjLen 0 1 = 2 :=
    (triangleInstance.adjLen_of_adj (by decide : triangleGraph.Adj 0 1)).trans
      triangleInstance_len_eval.1
  have h12 : triangleInstance.adjLen 1 2 = 3 :=
    (triangleInstance.adjLen_of_adj (by decide : triangleGraph.Adj 1 2)).trans
      triangleInstance_len_eval.2.1
  have h02 : triangleInstance.adjLen 0 2 = 10 :=
    (triangleInstance.adjLen_of_adj (by decide : triangleGraph.Adj 0 2)).trans
      triangleInstance_len_eval.2.2
  let p : triangleGraph.Walk 1 2 := .cons (by decide : triangleGraph.Adj 1 2) .nil
  have hp : p.weight triangleInstance.adjLen = 3 := by
    rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, h12, add_zero]
  refine le_antisymm ((triangleInstance.shortestDist_le_walk_weight p).trans_eq hp) ?_
  rw [CppLcInstance.shortestDist_def, SimpleGraph.weightedDist_def]
  refine le_csInf ⟨3, p, hp⟩ ?_; rintro _ ⟨q, rfl⟩
  cases q with | @cons _ b _ hab q' =>
    rw [SimpleGraph.Walk.weight_cons]; have hne : b ≠ 1 := hab.ne.symm
    rcases b with ⟨_ | _ | _ | b, hb⟩
    · cases q' with | @cons _ c _ hbc q'' =>
        rw [SimpleGraph.Walk.weight_cons]
        have h10 : triangleInstance.adjLen 1 ⟨0, hb⟩ = 2 := by
          change triangleInstance.adjLen 1 0 = 2; rw [triangleInstance.adjLen_symm, h01]
        have hnonneg : 0 ≤ q''.weight triangleInstance.adjLen :=
          q''.weight_nonneg fun _ _ _ ↦ triangleInstance.adjLen_nonneg _ _
        have hne' : c ≠ 0 := hbc.ne.symm
        have hstep : 2 ≤ triangleInstance.adjLen ⟨0, hb⟩ c := by
          rcases c with ⟨_ | _ | _ | c, hc⟩
          · exact absurd rfl hne'
          · change 2 ≤ triangleInstance.adjLen 0 1; rw [h01]
          · change 2 ≤ triangleInstance.adjLen 0 2; rw [h02]; norm_num
          · omega
        linarith
    · exact absurd rfl hne
    · have hnonneg : 0 ≤ q'.weight triangleInstance.adjLen :=
        q'.weight_nonneg fun _ _ _ ↦ triangleInstance.adjLen_nonneg _ _
      have h12' : triangleInstance.adjLen 1 ⟨0 + 1 + 1, hb⟩ = 3 := h12
      linarith
    · omega

private lemma triangleInstance_dist_table :
    triangleInstance.shortestDist 0 0 = 0 ∧ triangleInstance.shortestDist 1 1 = 0 ∧
    triangleInstance.shortestDist 2 2 = 0 ∧ triangleInstance.shortestDist 0 1 = 2 ∧
    triangleInstance.shortestDist 1 0 = 2 ∧ triangleInstance.shortestDist 1 2 = 3 ∧
    triangleInstance.shortestDist 2 1 = 3 ∧ triangleInstance.shortestDist 0 2 = 5 ∧
    triangleInstance.shortestDist 2 0 = 5 :=
  ⟨triangleInstance.shortestDist_self 0, triangleInstance.shortestDist_self 1,
   triangleInstance.shortestDist_self 2, triangleInstance_shortestDist_zero_one,
   (triangleInstance.shortestDist_symm 1 0).trans triangleInstance_shortestDist_zero_one,
   triangleInstance_shortestDist_one_two,
   (triangleInstance.shortestDist_symm 2 1).trans triangleInstance_shortestDist_one_two,
   triangleInstance_shortestDist_zero_two,
   (triangleInstance.shortestDist_symm 2 0).trans triangleInstance_shortestDist_zero_two⟩

/-- Exact repaired dynamic programming cost of `triangleCounterSeq` on `triangleInstance` is
`111 / 2` (`55.5`). -/
theorem dpCost_triangleCounterSeq :
    dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq = 111 / 2 := by
  have hdepot : triangleInstance.depot = 0 := rfl
  have hW : triangleInstance.curbWeight = 1 := rfl
  obtain ⟨hl01, hl12, hl02⟩ := triangleInstance_len_eval
  obtain ⟨hd01, hd12, hd02⟩ := triangleInstance_demand_eval
  obtain ⟨h00, _, h22, h01, h10, h12, h21, h02, h20⟩ := triangleInstance_dist_table
  simp only [triangleCounterSeq, dpCost_cons, dpTailCost_cons_cons, dpTailCost_singleton,
    suffixDemand_cons, suffixDemand_nil, SimpleGraph.Dart.edge_mk, CppLcInstance.serviceCost_def,
    hdepot, hW, hl01, hl12, hl02, hd01, hd12, hd02, h00, h22, h01, h10, h12, h21, h02, h20]
  norm_num

/-- On `triangleCounterSeq`, the literal Section 2.3 recurrence evaluates to `dpCost + 2 = 115 / 2`.
-/
theorem literalDpCost_triangleCounterSeq_eq_dpCost_add_two :
    literalDpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq =
      dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq + 2 := by
  have hlit := literalDpCost_eq_dpCost_add triangleInstance triangleInstance.shortestDist
    (by simp [triangleCounterSeq] : triangleCounterSeq ≠ [])
  have hdepot : triangleInstance.depot = 0 := rfl
  have hW : triangleInstance.curbWeight = 1 := rfl
  have hlast : triangleCounterSeq.getLast (by simp [triangleCounterSeq]) =
      ⟨(1, 2), by decide⟩ := rfl
  obtain ⟨_, _, _, _, h10, _, _, _, h20⟩ := triangleInstance_dist_table
  rw [hlit, hlast, hdepot, hW, h20, h10]; norm_num

/-- Strict inequality demonstrating the Section 2.3 boundary double-counting discrepancy on
`triangleInstance`: `dpCost < literalDpCost`. -/
theorem dpCost_triangleCounterSeq_lt_literalDpCost :
    dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq <
      literalDpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq := by
  rw [literalDpCost_triangleCounterSeq_eq_dpCost_add_two]; linarith

/-- Explicit orientation attaining `dpCost = 111 / 2` on `triangleCounterSeq`, certifying exact
agreement with the minimum over all `2^3 = 8` orientations. -/
theorem orientedSeqCost_triangleCounterSeq_min :
    let dirOpt : Fin triangleCounterSeq.length → Bool := fun k ↦ k.val == 2
    orientedSeqCost triangleInstance triangleInstance.shortestDist triangleCounterSeq dirOpt =
      dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq ∧
    dpCost triangleInstance triangleInstance.shortestDist triangleCounterSeq =
      Finset.univ.inf' Finset.univ_nonempty
        (fun dir : Fin triangleCounterSeq.length → Bool ↦
          orientedSeqCost triangleInstance triangleInstance.shortestDist
            triangleCounterSeq dir) := by
  refine ⟨?_, dpCost_eq_inf'_orientedSeqCost _ _ _⟩
  rw [dpCost_triangleCounterSeq, orientedSeqCost_def]
  have hdepot : triangleInstance.depot = 0 := rfl
  have hW : triangleInstance.curbWeight = 1 := rfl
  obtain ⟨hl01, hl12, hl02⟩ := triangleInstance_len_eval
  obtain ⟨hd01, hd12, hd02⟩ := triangleInstance_demand_eval
  obtain ⟨_, _, _, _, h10, _, _, _, _⟩ := triangleInstance_dist_table
  simp only [triangleCounterSeq, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.ofNat_pos,
    ↓reduceDIte, orientedTailCost_cons_cons, orientedTailCost_singleton, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_succ, List.getElem_cons_zero, SimpleGraph.Dart.edge_mk, suffixDemand_cons,
    suffixDemand_nil, CppLcInstance.serviceCost_def, hdepot, hW, hl01, hl12, hl02, hd01, hd12,
    hd02]
  norm_num [orientedDart_def]
  rw [h10]
  norm_num

end BoundaryDiscrepancyCounterexample

attribute [nolint defsWithUnderscore]
  orientedDart suffixDemand orientedTailCost orientedSeqCost dpTailCost dpCost
  SegmentedTour.dartList literalDpTailCost literalDpCost triangleCounterSeq

end Papers.arxiv_2607_22542
