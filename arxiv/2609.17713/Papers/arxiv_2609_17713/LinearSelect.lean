module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17713.StepModel

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Selection (BFPRT Median-of-Medians)

This module implements deterministic $O(n)$ order-statistic selection (`bfprtSelectTimed`) via
Blum–Floyd–Pratt–Rivest–Tarjan (1973) median-of-medians over any `[LinearOrder β]` key function,
charging explicit elementary steps in `Timed` and proving rank correctness and a linear step bound
`≤ 1000 * l.length + 1`.

## Main declarations

- `insertionSortKeyTimed`: $O(|l|^2)$ insertion sort by key `key : α → β` for `[LinearOrder β]`.
- `bfprtSelectTimed`: $O(|l|)$ deterministic selection of the `k`-th smallest element by `key`.
- `bfprtSelectTimed_mem`, `bfprtSelectTimed_rank`, `bfprtSelectTimed_steps_le`.
-/

public section

namespace Papers.arxiv_2609_17713

/-! ### Step-Counted Insertion Sort by LinearOrder Key -/

/-- Insert `x` into a key-sorted list `ys`, charging `≤ ys.length + 1` steps. -/
@[expose] def insertKeyTimed {α β : Type*} [LinearOrder β] (key : α → β) (x : α) :
    List α → Timed (List α)
  | [] => (Timed.pure [x]).tick 1
  | y :: ys =>
      if key x ≤ key y then
        (Timed.pure (x :: y :: ys)).tick 1
      else
        ((insertKeyTimed key x ys).map fun r ↦ y :: r).tick 1

theorem insertKeyTimed_perm {α β : Type*} [LinearOrder β] (key : α → β) (x : α) :
    ∀ l : List α, (insertKeyTimed key x l).val.Perm (x :: l)
  | [] => by simp [insertKeyTimed]
  | y :: ys => by
      unfold insertKeyTimed
      split_ifs
      · exact List.Perm.refl _
      · simp only [Timed.tick_val, Timed.map_val]
        exact ((insertKeyTimed_perm key x ys).cons y).trans (List.Perm.swap x y ys)

theorem insertKeyTimed_pairwise {α β : Type*} [LinearOrder β] (key : α → β) (x : α) :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ key a ≤ key b) →
      (insertKeyTimed key x l).val.Pairwise (fun a b ↦ key a ≤ key b)
  | [], _ => by simp [insertKeyTimed]
  | y :: ys, hpair => by
      unfold insertKeyTimed
      split_ifs with hle
      · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact hle
          · exact le_trans hle ((List.pairwise_cons.mp hpair).1 z hmem), hpair⟩
      · simp only [Timed.tick_val, Timed.map_val]
        have hys := (List.pairwise_cons.mp hpair).2
        have hrec := insertKeyTimed_pairwise key x hys
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hrec⟩
        have hz' := (insertKeyTimed_perm key x ys).subset hz
        rcases List.mem_cons.mp hz' with rfl | hmem
        · exact le_of_not_ge hle
        · exact (List.pairwise_cons.mp hpair).1 z hmem

theorem insertKeyTimed_steps_le {α β : Type*} [LinearOrder β] (key : α → β) (x : α) :
    ∀ l : List α, (insertKeyTimed key x l).steps ≤ l.length + 1
  | [] => by simp [insertKeyTimed]
  | y :: ys => by
      unfold insertKeyTimed
      split_ifs
      · simp
      · simp only [Timed.tick_steps, Timed.map_steps, List.length_cons]
        have := insertKeyTimed_steps_le key x ys
        omega

/-- Sort `l` by nondecreasing `key`, returning a `List.Perm` and charging
`≤ l.length * (l.length + 1)` steps. -/
@[expose] def insertionSortKeyTimed {α β : Type*} [LinearOrder β] (key : α → β) :
    List α → Timed (List α)
  | [] => Timed.pure []
  | x :: xs => (insertionSortKeyTimed key xs).bind (insertKeyTimed key x)

theorem insertionSortKeyTimed_perm {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ l : List α, (insertionSortKeyTimed key l).val.Perm l
  | [] => by simp [insertionSortKeyTimed]
  | x :: xs => by
      simp only [insertionSortKeyTimed, Timed.bind_val]
      exact (insertKeyTimed_perm key x _).trans ((insertionSortKeyTimed_perm key xs).cons x)

theorem insertionSortKeyTimed_pairwise {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ l : List α, (insertionSortKeyTimed key l).val.Pairwise (fun a b ↦ key a ≤ key b)
  | [] => by simp [insertionSortKeyTimed]
  | x :: xs => by
      simp only [insertionSortKeyTimed, Timed.bind_val]
      exact insertKeyTimed_pairwise key x (insertionSortKeyTimed_pairwise key xs)

theorem insertionSortKeyTimed_steps_le {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ l : List α, (insertionSortKeyTimed key l).steps ≤ l.length * (l.length + 1)
  | [] => by simp [insertionSortKeyTimed]
  | x :: xs => by
      simp only [insertionSortKeyTimed, Timed.bind_steps, List.length_cons]
      have h1 := insertionSortKeyTimed_steps_le key xs
      have h2 := insertKeyTimed_steps_le key x (insertionSortKeyTimed key xs).val
      have hlen : (insertionSortKeyTimed key xs).val.length = xs.length :=
        (insertionSortKeyTimed_perm key xs).length_eq
      rw [hlen] at h2
      nlinarith

/-! ### Pairwise-Sorted List Rank Helpers -/

private lemma pairwise_getElem_le {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ key a ≤ key b) →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j →
        key l[i] ≤ key l[j]
  | [], _, i, _, hi, _, _ => by simp at hi
  | x :: xs, hpair, 0, 0, _, _, _ => le_rfl
  | x :: xs, hpair, 0, j + 1, _, hj, _ => by
      have hj' : j < xs.length := Nat.lt_of_succ_lt_succ (by simpa using hj)
      have hmem : xs[j]'hj' ∈ xs := List.getElem_mem hj'
      exact (List.pairwise_cons.mp hpair).1 (xs[j]'hj') hmem
  | x :: xs, hpair, i + 1, j + 1, hi, hj, hij =>
      pairwise_getElem_le key (List.pairwise_cons.mp hpair).2
        (by simpa using hi) (by simpa using hj) (by omega)

private lemma countP_lt_le_of_pairwise {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ {l : List α} {k : ℕ} (hk : k < l.length),
      l.Pairwise (fun a b ↦ key a ≤ key b) →
      l.countP (fun x ↦ decide (key x < key l[k])) ≤ k := by
  intro l k hk hpair
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      have has := (List.pairwise_cons.mp hpair).2
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero, List.countP_cons, lt_self_iff_false, decide_false,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have h0 : as.countP (fun x ↦ decide (key x < key a)) = 0 := by
            rw [List.countP_eq_zero]
            intro x hx
            simp only [decide_eq_true_eq, not_lt]
            exact (List.pairwise_cons.mp hpair).1 x hx
          omega
      | succ k' =>
          have hk' : k' < as.length := by simpa using hk
          have ih' := ih hk' has
          simp only [List.getElem_cons_succ, List.countP_cons]
          split_ifs <;> omega

private lemma lt_countP_le_of_pairwise {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ {l : List α} {k : ℕ} (hk : k < l.length),
      l.Pairwise (fun a b ↦ key a ≤ key b) →
      k < l.countP (fun x ↦ decide (key x ≤ key l[k])) := by
  intro l k hk hpair
  induction l generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      have has := (List.pairwise_cons.mp hpair).2
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero, List.countP_cons, le_refl, decide_true, ↓reduceIte]
          omega
      | succ k' =>
          have hk' : k' < as.length := by simpa using hk
          have ih' := ih hk' has
          have ha : key a ≤ key as[k'] :=
            (List.pairwise_cons.mp hpair).1 as[k'] (List.getElem_mem hk')
          simp only [List.getElem_cons_succ, List.countP_cons, ha, decide_true, ↓reduceIte]
          omega

/-! ### Chunks of 5, Chunk Medians, and 3-Way Partition -/

/-- Split a list into chunks of size 5 (with at most one trailing chunk of size `< 5`). -/
@[expose] def chunks5Timed {α : Type*} : List α → Timed (List (List α))
  | a :: b :: c :: d :: e :: rest =>
      ((chunks5Timed rest).map fun cs ↦ [a, b, c, d, e] :: cs).tick 1
  | [] => (Timed.pure []).tick 1
  | l => (Timed.pure [l]).tick 1

theorem chunks5Timed_flatten {α : Type*} (l : List α) :
    (chunks5Timed l).val.flatten = l := by
  match l with
  | [] => simp [chunks5Timed]
  | [a] => simp [chunks5Timed]
  | [a, b] => simp [chunks5Timed]
  | [a, b, c] => simp [chunks5Timed]
  | [a, b, c, d] => simp [chunks5Timed]
  | a :: b :: c :: d :: e :: rest =>
      simp only [chunks5Timed, Timed.tick_val, Timed.map_val, List.flatten_cons,
        chunks5Timed_flatten rest]
      rfl
termination_by l.length

theorem chunks5Timed_props {α : Type*} (l : List α) :
    (∀ c ∈ (chunks5Timed l).val, 1 ≤ c.length ∧ c.length ≤ 5) ∧
    ((chunks5Timed l).val.countP (fun c ↦ decide (c.length < 5))) ≤ 1 ∧
    (chunks5Timed l).val.length = (l.length + 4) / 5 ∧
    (chunks5Timed l).steps ≤ l.length / 5 + 1 := by
  match l with
  | [] =>
      simp [chunks5Timed]
  | [a] =>
      simp [chunks5Timed]
  | [a, b] =>
      simp [chunks5Timed]
  | [a, b, c] =>
      simp [chunks5Timed]
  | [a, b, c, d] =>
      simp [chunks5Timed]
  | a :: b :: c :: d :: e :: rest =>
      have ih := chunks5Timed_props rest
      simp only [chunks5Timed, Timed.tick_val, Timed.map_val, Timed.tick_steps, Timed.map_steps,
        List.length_cons, List.mem_cons, List.countP_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ch hch
        rcases hch with rfl | hch
        · simp
        · exact ih.1 ch hch
      · simp [ih.2.1]
      · rw [ih.2.2.1]; omega
      · have := ih.2.2.2; omega
termination_by l.length

/-- Compute the median of each chunk in `cs` by sorting each chunk with `insertionSortKeyTimed`. -/
@[expose] def chunkMediansTimed {α β : Type*} [LinearOrder β] (key : α → β) :
    List (List α) → Timed (List α)
  | [] => Timed.pure []
  | c :: cs =>
      (insertionSortKeyTimed key c).bind fun sc ↦
        match sc[sc.length / 2]? with
        | none => (chunkMediansTimed key cs).tick 1
        | some m => ((chunkMediansTimed key cs).map fun ms ↦ m :: ms).tick 1

theorem chunkMediansTimed_steps_le {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ (cs : List (List α)), (∀ c ∈ cs, c.length ≤ 5) →
      (chunkMediansTimed key cs).steps ≤ 31 * cs.length
  | [], _ => by simp [chunkMediansTimed]
  | c :: cs, hlen => by
      have hc : c.length ≤ 5 := hlen c (by simp)
      have hcs : ∀ c' ∈ cs, c'.length ≤ 5 := fun c' hc' ↦ hlen c' (by simp [hc'])
      have ih := chunkMediansTimed_steps_le key cs hcs
      have hsort := insertionSortKeyTimed_steps_le key c
      have hsort_le : (insertionSortKeyTimed key c).steps ≤ 30 := by
        have : c.length * (c.length + 1) ≤ 5 * 6 := by nlinarith
        omega
      unfold chunkMediansTimed
      simp only [Timed.bind_steps, List.length_cons]
      split <;> simp only [Timed.tick_steps, Timed.map_steps] <;> omega

private lemma chunkMediansTimed_cons {α β : Type*} [LinearOrder β] (key : α → β)
    (c : List α) (cs : List (List α)) (hc : 1 ≤ c.length) :
    let sc := (insertionSortKeyTimed key c).val
    ∃ hidx : sc.length / 2 < sc.length,
      (chunkMediansTimed key (c :: cs)).val =
        sc[sc.length / 2]'hidx :: (chunkMediansTimed key cs).val := by
  have hperm := insertionSortKeyTimed_perm key c
  have hlen : (insertionSortKeyTimed key c).val.length = c.length := hperm.length_eq
  have hidx : (insertionSortKeyTimed key c).val.length / 2 <
      (insertionSortKeyTimed key c).val.length := by
    rw [hlen]; omega
  refine ⟨hidx, ?_⟩
  have hget : (insertionSortKeyTimed key c).val[(insertionSortKeyTimed key c).val.length / 2]? =
      some ((insertionSortKeyTimed key c).val[(insertionSortKeyTimed key c).val.length / 2]) :=
    List.getElem?_eq_getElem hidx
  conv_lhs => unfold chunkMediansTimed
  simp only [Timed.bind_val]
  rw [hget]
  simp only [Timed.tick_val, Timed.map_val]

private theorem chunkMediansTimed_spec {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ (cs : List (List α)), (∀ c ∈ cs, 1 ≤ c.length) →
      (chunkMediansTimed key cs).val.length = cs.length ∧
      (∀ m ∈ (chunkMediansTimed key cs).val, ∃ c ∈ cs, m ∈ c) := by
  intro cs hne
  induction cs with
  | nil => simp [chunkMediansTimed]
  | cons c cs ih =>
      have hc : 1 ≤ c.length := hne c (by simp)
      have hcs : ∀ c' ∈ cs, 1 ≤ c'.length := fun c' hc' ↦ hne c' (by simp [hc'])
      have ih' := ih hcs
      have hperm := insertionSortKeyTimed_perm key c
      obtain ⟨hidx, hval⟩ := chunkMediansTimed_cons key c cs hc
      rw [hval]
      simp only [List.length_cons]
      refine ⟨by omega, ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨c, by simp, hperm.subset (List.getElem_mem hidx)⟩
      · obtain ⟨c', hc', hmc'⟩ := ih'.2 m hm'
        exact ⟨c', by simp [hc'], hmc'⟩

private theorem countP_chunks_bound_le {α β : Type*} [LinearOrder β] (key : α → β) (piv : β) :
    ∀ (cs : List (List α)), (∀ c ∈ cs, 1 ≤ c.length) →
      3 * ((chunkMediansTimed key cs).val.countP (fun m ↦ decide (key m ≤ piv)) -
        cs.countP (fun c ↦ decide (c.length < 5))) ≤
      (cs.map (fun c ↦ c.countP (fun x ↦ decide (key x ≤ piv)))).sum := by
  intro cs hne
  induction cs with
  | nil => simp [chunkMediansTimed]
  | cons c cs ih =>
      have hc : 1 ≤ c.length := hne c (by simp)
      have hcs : ∀ c' ∈ cs, 1 ≤ c'.length := fun c' hc' ↦ hne c' (by simp [hc'])
      have ih' := ih hcs
      have hperm := insertionSortKeyTimed_perm key c
      have hpair := insertionSortKeyTimed_pairwise key c
      have hlen : (insertionSortKeyTimed key c).val.length = c.length := hperm.length_eq
      obtain ⟨hidx, hval⟩ := chunkMediansTimed_cons key c cs hc
      rw [hval]
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      set m := (insertionSortKeyTimed key c).val[(insertionSortKeyTimed key c).val.length / 2]
      by_cases hc5 : c.length < 5
      · simp only [hc5, decide_true]
        split_ifs <;> omega
      · have hc_ge5 : 5 ≤ c.length := by omega
        have hcnt3 : 3 ≤ c.countP (fun x ↦ decide (key x ≤ piv)) ∨ piv < key m := by
          by_cases hm : key m ≤ piv
          · left
            rw [← hperm.countP_eq]
            have hidx_ge2 : 2 ≤ (insertionSortKeyTimed key c).val.length / 2 := by
              rw [hlen]; omega
            have h0 : 0 < (insertionSortKeyTimed key c).val.length := by rw [hlen]; omega
            have h1 : 1 < (insertionSortKeyTimed key c).val.length := by rw [hlen]; omega
            have h2 : 2 < (insertionSortKeyTimed key c).val.length := by rw [hlen]; omega
            have hle0 : key (insertionSortKeyTimed key c).val[0] ≤ piv :=
              le_trans (pairwise_getElem_le key hpair h0 hidx (by omega)) hm
            have hle1 : key (insertionSortKeyTimed key c).val[1] ≤ piv :=
              le_trans (pairwise_getElem_le key hpair h1 hidx (by omega)) hm
            have hle2 : key (insertionSortKeyTimed key c).val[2] ≤ piv :=
              le_trans (pairwise_getElem_le key hpair h2 hidx hidx_ge2) hm
            match hsc : (insertionSortKeyTimed key c).val with
            | [] => rw [hsc] at h0; simp at h0
            | [a] => rw [hsc] at h1; simp at h1
            | [a, b] => rw [hsc] at h2; simp at h2
            | a :: b :: d :: rest =>
                simp only [hsc, List.getElem_cons_zero, List.getElem_cons_succ]
                  at hle0 hle1 hle2
                simp [hle0, hle1, hle2]
          · right; exact lt_of_not_ge hm
        simp only [hc5, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs with hm
        · rcases hcnt3 with h3 | hlt
          · omega
          · exact absurd (of_decide_eq_true hm) (not_le_of_gt hlt)
        · omega

private theorem countP_chunks_bound_ge {α β : Type*} [LinearOrder β] (key : α → β) (piv : β) :
    ∀ (cs : List (List α)), (∀ c ∈ cs, 1 ≤ c.length ∧ c.length ≤ 5) →
      3 * ((chunkMediansTimed key cs).val.countP (fun m ↦ decide (piv ≤ key m)) -
        cs.countP (fun c ↦ decide (c.length < 5))) ≤
      (cs.map (fun c ↦ c.countP (fun x ↦ decide (piv ≤ key x)))).sum := by
  intro cs hne
  induction cs with
  | nil => simp [chunkMediansTimed]
  | cons c cs ih =>
      have hc := hne c (by simp)
      have hcs : ∀ c' ∈ cs, 1 ≤ c'.length ∧ c'.length ≤ 5 := fun c' hc' ↦ hne c' (by simp [hc'])
      have ih' := ih hcs
      have hperm := insertionSortKeyTimed_perm key c
      have hpair := insertionSortKeyTimed_pairwise key c
      have hlen : (insertionSortKeyTimed key c).val.length = c.length := hperm.length_eq
      obtain ⟨hidx, hval⟩ := chunkMediansTimed_cons key c cs hc.1
      rw [hval]
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      set m := (insertionSortKeyTimed key c).val[(insertionSortKeyTimed key c).val.length / 2]
      by_cases hc5 : c.length < 5
      · simp only [hc5, decide_true]
        split_ifs <;> omega
      · have hc_eq5 : c.length = 5 := by omega
        have hcnt3 : 3 ≤ c.countP (fun x ↦ decide (piv ≤ key x)) ∨ key m < piv := by
          by_cases hm : piv ≤ key m
          · left
            rw [← hperm.countP_eq]
            have hlen5 : (insertionSortKeyTimed key c).val.length = 5 := by rw [hlen, hc_eq5]
            have hidx2 : (insertionSortKeyTimed key c).val.length / 2 = 2 := by rw [hlen5]
            have h2 : 2 < (insertionSortKeyTimed key c).val.length := by rw [hlen5]; omega
            have h3 : 3 < (insertionSortKeyTimed key c).val.length := by rw [hlen5]; omega
            have h4 : 4 < (insertionSortKeyTimed key c).val.length := by rw [hlen5]; omega
            have hge2 : piv ≤ key (insertionSortKeyTimed key c).val[2] :=
              le_trans hm (pairwise_getElem_le key hpair hidx h2 (by omega))
            have hge3 : piv ≤ key (insertionSortKeyTimed key c).val[3] :=
              le_trans hm (pairwise_getElem_le key hpair hidx h3 (by omega))
            have hge4 : piv ≤ key (insertionSortKeyTimed key c).val[4] :=
              le_trans hm (pairwise_getElem_le key hpair hidx h4 (by omega))
            match hsc : (insertionSortKeyTimed key c).val with
            | [] => rw [hsc] at hlen5; simp at hlen5
            | [_] => rw [hsc] at hlen5; simp at hlen5
            | [_, _] => rw [hsc] at hlen5; simp at hlen5
            | [_, _, _] => rw [hsc] at hlen5; simp at hlen5
            | [_, _, _, _] => rw [hsc] at hlen5; simp at hlen5
            | [a, b, d, e, f] =>
                simp only [hsc, List.getElem_cons_zero, List.getElem_cons_succ]
                  at hge2 hge3 hge4
                simp only [List.countP_cons, List.countP_nil, hge2, hge3, hge4, decide_true,
                  ↓reduceIte]
                omega
            | _ :: _ :: _ :: _ :: _ :: _ :: _ => rw [hsc] at hlen5; simp at hlen5
          · right; exact lt_of_not_ge hm
        simp only [hc5, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs with hm
        · rcases hcnt3 with h3 | hlt
          · omega
          · exact absurd (of_decide_eq_true hm) (not_le_of_gt hlt)
        · simp only [Nat.add_zero]; omega

/-- Three-way partition of `l` around `piv` in `l.length` steps. -/
@[expose] def partition3Timed {α β : Type*} [LinearOrder β] (key : α → β) (piv : β) :
    List α → Timed (List α × List α × List α)
  | [] => Timed.pure ([], [], [])
  | x :: xs =>
      (partition3Timed key piv xs).bind fun (ltL, eqL, gtL) ↦
        if key x < piv then (Timed.pure (x :: ltL, eqL, gtL)).tick 1
        else if piv < key x then (Timed.pure (ltL, eqL, x :: gtL)).tick 1
        else (Timed.pure (ltL, x :: eqL, gtL)).tick 1

theorem partition3Timed_steps {α β : Type*} [LinearOrder β] (key : α → β) (piv : β) :
    ∀ l : List α, (partition3Timed key piv l).steps = l.length
  | [] => by simp [partition3Timed]
  | x :: xs => by
      have ih := partition3Timed_steps key piv xs
      unfold partition3Timed
      simp only [Timed.bind_steps, List.length_cons]
      split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;> omega

theorem partition3Timed_spec {α β : Type*} [LinearOrder β] (key : α → β) (piv : β) :
    ∀ l : List α,
      let (ltL, eqL, gtL) := (partition3Timed key piv l).val
      (ltL ++ eqL ++ gtL).Perm l ∧
      ltL.length = l.countP (fun x ↦ decide (key x < piv)) ∧
      eqL.length = l.countP (fun x ↦ decide (key x = piv)) ∧
      gtL.length = l.countP (fun x ↦ decide (piv < key x)) ∧
      (∀ x ∈ ltL, key x < piv) ∧
      (∀ x ∈ eqL, key x = piv) ∧
      (∀ x ∈ gtL, piv < key x) := by
  intro l
  induction l with
  | nil => simp [partition3Timed]
  | cons x xs ih =>
      unfold partition3Timed
      simp only [Timed.bind_val, List.countP_cons]
      rcases hpart : (partition3Timed key piv xs).val with ⟨ltL, eqL, gtL⟩
      rw [hpart] at ih
      rcases ih with ⟨hperm, hlt, heq, hgt, hall_lt, hall_eq, hall_gt⟩
      by_cases h1 : key x < piv
      · have hne1 : key x ≠ piv := ne_of_lt h1
        have hgt1 : ¬ piv < key x := not_lt_of_gt h1
        simp only [h1, ↓reduceIte, Timed.tick_val, Timed.pure_val, List.cons_append,
          List.length_cons, decide_true, hne1, decide_false, Bool.false_eq_true, hgt1,
          Nat.add_zero, List.mem_cons]
        refine ⟨hperm.cons x, by omega, heq, hgt, ?_, hall_eq, hall_gt⟩
        intro y hy
        rcases hy with rfl | hy
        · exact h1
        · exact hall_lt y hy
      · by_cases h2 : piv < key x
        · have hne1 : key x ≠ piv := ne_of_gt h2
          simp only [h1, h2, ↓reduceIte, Timed.tick_val, Timed.pure_val, List.length_cons,
            decide_false, Bool.false_eq_true, Nat.add_zero, decide_true, hne1, List.mem_cons]
          have hp : (ltL ++ eqL ++ x :: gtL).Perm (x :: (ltL ++ eqL ++ gtL)) := by
            simpa [List.append_assoc] using
              (List.perm_middle (a := x) (l₁ := ltL ++ eqL) (l₂ := gtL))
          refine ⟨hp.trans (hperm.cons x), hlt, heq, by omega, hall_lt, hall_eq, ?_⟩
          intro y hy
          rcases hy with rfl | hy
          · exact h2
          · exact hall_gt y hy
        · have heqx : key x = piv := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
          simp only [↓reduceIte, Timed.tick_val, Timed.pure_val, List.length_cons,
            decide_false, Bool.false_eq_true, Nat.add_zero, heqx, lt_self_iff_false, decide_true,
            List.mem_cons]
          have hp : (ltL ++ x :: eqL ++ gtL).Perm (x :: (ltL ++ eqL ++ gtL)) := by
            have h1p : (ltL ++ x :: eqL).Perm (x :: (ltL ++ eqL)) :=
              List.perm_middle (a := x) (l₁ := ltL) (l₂ := eqL)
            simp [List.append_assoc, List.cons_append]
          refine ⟨hp.trans (hperm.cons x), hlt, by omega, hgt, hall_lt, ?_, hall_gt⟩
          intro y hy
          rcases hy with rfl | hy
          · exact heqx
          · exact hall_eq y hy

/-! ### BFPRT Linear-Time Selection Algorithm -/

theorem chunkMediansTimed_length_le {α β : Type*} [LinearOrder β] (key : α → β) :
    ∀ (cs : List (List α)), (chunkMediansTimed key cs).val.length ≤ cs.length
  | [] => by simp [chunkMediansTimed]
  | c :: cs => by
      have ih := chunkMediansTimed_length_le key cs
      unfold chunkMediansTimed
      simp only [Timed.bind_val, List.length_cons]
      split <;> simp only [Timed.tick_val, Timed.map_val, List.length_cons] <;> omega

/-- Deterministic $O(|l|)$ selection of the `k`-th smallest element of `l` under `key : α → β`
using Blum–Floyd–Pratt–Rivest–Tarjan (1973) median-of-medians. Returns `dflt` if `l` is empty or
`k ≥ l.length`. -/
@[expose] def bfprtSelectTimed {α β : Type*} [LinearOrder β] (key : α → β) (dflt : α)
    (l : List α) (k : ℕ) : Timed α :=
  if _hsmall : l.length < 50 then
    (insertionSortKeyTimed key l).map fun sorted ↦ sorted.getD k dflt
  else
    (chunks5Timed l).bind fun cs ↦
      (chunkMediansTimed key cs).bind fun medians ↦
        if _hmed : medians.length < l.length then
          (bfprtSelectTimed key dflt medians (medians.length / 2)).bind fun pivot ↦
            (partition3Timed key (key pivot) l).bind fun (ltL, eqL, gtL) ↦
              if _hk1 : k < ltL.length then
                if _hlt : ltL.length < l.length then
                  bfprtSelectTimed key dflt ltL k
                else Timed.pure dflt
              else if _hk2 : k < ltL.length + eqL.length then
                (Timed.pure (eqL.getD (k - ltL.length) pivot)).tick 1
              else
                if _hgt : gtL.length < l.length then
                  bfprtSelectTimed key dflt gtL (k - ltL.length - eqL.length)
                else Timed.pure dflt
        else Timed.pure dflt
termination_by l.length

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (k : ℕ) (dflt : α)
    (hk : k < l.length) : l.getD k dflt = l[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private lemma countP_flatten {α : Type*} (p : α → Bool) :
    ∀ cs : List (List α), cs.flatten.countP p = (cs.map (fun c ↦ c.countP p)).sum
  | [] => by simp
  | c :: cs => by simp [List.flatten_cons, List.countP_append, countP_flatten p cs]

private lemma countP_le_sub_of_le_and_lt {α β : Type*} [LinearOrder β] (key : α → β) (piv : β)
    (l : List α) :
    l.countP (fun x ↦ decide (key x < piv)) + l.countP (fun x ↦ decide (piv ≤ key x)) =
      l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      by_cases h : key x < piv
      · have hnot : ¬ piv ≤ key x := not_le_of_gt h
        simp only [h, decide_true, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hle : piv ≤ key x := le_of_not_gt h
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hle, decide_true]
        omega

private lemma countP_gt_add_le {α β : Type*} [LinearOrder β] (key : α → β) (piv : β)
    (l : List α) :
    l.countP (fun x ↦ decide (piv < key x)) + l.countP (fun x ↦ decide (key x ≤ piv)) =
      l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      by_cases h : piv < key x
      · have hnot : ¬ key x ≤ piv := not_le_of_gt h
        simp only [h, decide_true, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hle : key x ≤ piv := le_of_not_gt h
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hle, decide_true]
        omega

private lemma countP_perm_eq {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (p : α → Bool) :
    l₁.countP p = l₂.countP p := hp.countP_eq p

/-- Correctness and linear step bound of `bfprtSelectTimed`: for every `k < l.length`, the
returned element `p` belongs to `l`, has `count(< key p) ≤ k < count(≤ key p)`, and the
computation executes in at most `1000 * l.length + 1` steps. -/
theorem bfprtSelectTimed_spec {α β : Type*} [LinearOrder β] (key : α → β) (dflt : α) :
    ∀ (n : ℕ) (l : List α), l.length = n →
      (∀ k : ℕ, (bfprtSelectTimed key dflt l k).steps ≤ 1000 * l.length + 1) ∧
      (∀ k : ℕ, k < l.length →
        let p := (bfprtSelectTimed key dflt l k).val
        p ∈ l ∧
        l.countP (fun x ↦ decide (key x < key p)) ≤ k ∧
        k < l.countP (fun x ↦ decide (key x ≤ key p))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen
    subst hlen
    by_cases hsmall : l.length < 50
    · constructor
      · intro k
        rw [bfprtSelectTimed]
        simp only [hsmall, ↓reduceDIte, Timed.map_steps]
        have hs := insertionSortKeyTimed_steps_le key l
        have hsq : l.length * (l.length + 1) ≤ 50 * l.length := by nlinarith
        omega
      · intro k hk
        rw [bfprtSelectTimed]
        simp only [hsmall, ↓reduceDIte, Timed.map_val]
        have hperm := insertionSortKeyTimed_perm key l
        have hpair := insertionSortKeyTimed_pairwise key l
        set s := (insertionSortKeyTimed key l).val
        have hks : k < s.length := by rw [hperm.length_eq]; exact hk
        rw [list_getD_eq_getElem s k dflt hks]
        refine ⟨hperm.subset (List.getElem_mem hks), ?_, ?_⟩
        · rw [← hperm.countP_eq]
          exact countP_lt_le_of_pairwise key hks hpair
        · rw [← hperm.countP_eq]
          exact lt_countP_le_of_pairwise key hks hpair
    · have hge50 : 50 ≤ l.length := by omega
      have hcprops := chunks5Timed_props l
      set cs := (chunks5Timed l).val
      have hcs_len : cs.length = (l.length + 4) / 5 := hcprops.2.2.1
      have hcs_ne : ∀ c ∈ cs, 1 ≤ c.length := fun c hc ↦ (hcprops.1 c hc).1
      have hcs_le5 : ∀ c ∈ cs, c.length ≤ 5 := fun c hc ↦ (hcprops.1 c hc).2
      have hmed_spec := chunkMediansTimed_spec key cs hcs_ne
      set medians := (chunkMediansTimed key cs).val
      have hmed_len : medians.length = (l.length + 4) / 5 := by
        rw [hmed_spec.1, hcs_len]
      have hmed_lt : medians.length < l.length := by rw [hmed_len]; omega
      have hmed_pos : 0 < medians.length := by rw [hmed_len]; omega
      have hmed_half : medians.length / 2 < medians.length := Nat.div_lt_self hmed_pos (by decide)
      have ih_med := ih medians.length hmed_lt medians rfl
      set pivTimed := bfprtSelectTimed key dflt medians (medians.length / 2)
      set pivot := pivTimed.val
      have hpiv_spec := ih_med.2 (medians.length / 2) hmed_half
      change pivot ∈ medians ∧
        medians.countP (fun x ↦ decide (key x < key pivot)) ≤ medians.length / 2 ∧
        medians.length / 2 < medians.countP (fun x ↦ decide (key x ≤ key pivot)) at hpiv_spec
      have hpiv_in_l : pivot ∈ l := by
        obtain ⟨c, hc, hpc⟩ := hmed_spec.2 pivot hpiv_spec.1
        rw [← chunks5Timed_flatten l]
        exact List.mem_flatten.mpr ⟨c, hc, hpc⟩
      set part := partition3Timed key (key pivot) l
      set ltL := part.val.1
      set eqL := part.val.2.1
      set gtL := part.val.2.2
      have hpart_spec := partition3Timed_spec key (key pivot) l
      change (ltL ++ eqL ++ gtL).Perm l ∧
        ltL.length = l.countP (fun x ↦ decide (key x < key pivot)) ∧
        eqL.length = l.countP (fun x ↦ decide (key x = key pivot)) ∧
        gtL.length = l.countP (fun x ↦ decide (key pivot < key x)) ∧
        (∀ x ∈ ltL, key x < key pivot) ∧
        (∀ x ∈ eqL, key x = key pivot) ∧
        (∀ x ∈ gtL, key pivot < key x) at hpart_spec
      rcases hpart_spec with ⟨hperm_p, hlt_len, heq_len, hgt_len, hall_lt, hall_eq, hall_gt⟩
      have hpiv_in_eq : pivot ∈ eqL := by
        have hmem_perm := hperm_p.symm.subset hpiv_in_l
        simp only [List.mem_append] at hmem_perm
        rcases hmem_perm with (h | h) | h
        · exact absurd (hall_lt pivot h) (lt_irrefl _)
        · exact h
        · exact absurd (hall_gt pivot h) (lt_irrefl _)
      have heq_pos : 1 ≤ eqL.length := List.length_pos_of_mem hpiv_in_eq
      have hsum_len : ltL.length + eqL.length + gtL.length = l.length := by
        have := hperm_p.length_eq
        simp only [List.length_append] at this
        omega
      have hlt_lt : ltL.length < l.length := by omega
      have hgt_lt : gtL.length < l.length := by omega
      -- Now bound `ltL.length` and `gtL.length` via median-of-medians!
      have hbad_le1 : cs.countP (fun c ↦ decide (c.length < 5)) ≤ 1 := hcprops.2.1
      have hcnt_med_le : medians.length / 2 + 1 ≤
          medians.countP (fun m ↦ decide (key m ≤ key pivot)) := by
        have := hpiv_spec.2.2
        omega
      have hcnt_med_ge : medians.length - medians.length / 2 ≤
          medians.countP (fun m ↦ decide (key pivot ≤ key m)) := by
        have h1 := hpiv_spec.2.1
        have h2 := countP_le_sub_of_le_and_lt key (key pivot) medians
        omega
      have hbound_le := countP_chunks_bound_le key (key pivot) cs hcs_ne
      have hbound_ge := countP_chunks_bound_ge key (key pivot) cs hcprops.1
      have hflat_le : l.countP (fun x ↦ decide (key x ≤ key pivot)) =
          (cs.map (fun c ↦ c.countP (fun x ↦ decide (key x ≤ key pivot)))).sum := by
        conv_lhs => rw [← chunks5Timed_flatten l]
        exact countP_flatten _ cs
      have hflat_ge : l.countP (fun x ↦ decide (key pivot ≤ key x)) =
          (cs.map (fun c ↦ c.countP (fun x ↦ decide (key pivot ≤ key x)))).sum := by
        conv_lhs => rw [← chunks5Timed_flatten l]
        exact countP_flatten _ cs
      have hgt_bound : gtL.length + 3 * (medians.length / 2) ≤ l.length := by
        have h1 := countP_gt_add_le key (key pivot) l
        rw [hflat_le] at h1
        change 3 * (medians.countP (fun m ↦ decide (key m ≤ key pivot)) -
          cs.countP (fun c ↦ decide (c.length < 5))) ≤ _ at hbound_le
        omega
      have hlt_bound : ltL.length + 3 * ((medians.length - 1) / 2) ≤ l.length := by
        have h1 := countP_le_sub_of_le_and_lt key (key pivot) l
        rw [hflat_ge] at h1
        change 3 * (medians.countP (fun m ↦ decide (key pivot ≤ key m)) -
          cs.countP (fun c ↦ decide (c.length < 5))) ≤ _ at hbound_ge
        omega
      have hcomb_lt : 10 * (medians.length + ltL.length) ≤ 9 * l.length + 38 := by
        omega
      have hcomb_gt : 10 * (medians.length + gtL.length) ≤ 9 * l.length + 38 := by
        omega
      have hsteps_chunks : (chunks5Timed l).steps ≤ l.length / 5 + 1 := hcprops.2.2.2
      have hsteps_meds : (chunkMediansTimed key cs).steps ≤ 31 * cs.length :=
        chunkMediansTimed_steps_le key cs hcs_le5
      have hsteps_piv : pivTimed.steps ≤ 1000 * medians.length + 1 := ih_med.1 (medians.length / 2)
      have hsteps_part : part.steps = l.length := partition3Timed_steps key (key pivot) l
      have ih_lt := ih ltL.length hlt_lt ltL rfl
      have ih_gt := ih gtL.length hgt_lt gtL rfl
      have hmed_lt' : (chunkMediansTimed key (chunks5Timed l).val).val.length < l.length := hmed_lt
      have hlt_lt' :
          (partition3Timed key (key (bfprtSelectTimed key dflt
            (chunkMediansTimed key (chunks5Timed l).val).val
            ((chunkMediansTimed key (chunks5Timed l).val).val.length / 2)).val) l).val.1.length <
            l.length := hlt_lt
      have hgt_lt' :
          (partition3Timed key (key (bfprtSelectTimed key dflt
            (chunkMediansTimed key (chunks5Timed l).val).val
            ((chunkMediansTimed key (chunks5Timed l).val).val.length / 2)).val) l).val.2.2.length <
            l.length := hgt_lt
      constructor
      · intro k
        rw [bfprtSelectTimed]
        simp only [hsmall, ↓reduceDIte, Timed.bind_steps, hmed_lt', hlt_lt', hgt_lt']
        split_ifs with hk1 hk2
        · have hsub := ih_lt.1 k
          change (bfprtSelectTimed key dflt
            (partition3Timed key (key (bfprtSelectTimed key dflt
              (chunkMediansTimed key (chunks5Timed l).val).val
              ((chunkMediansTimed key (chunks5Timed l).val).val.length / 2)).val) l).val.1
            k).steps ≤ 1000 * ltL.length + 1 at hsub
          change (chunks5Timed l).steps + ((chunkMediansTimed key cs).steps +
            (pivTimed.steps + (part.steps + _))) ≤ 1000 * l.length + 1
          omega
        · simp only [Timed.tick_steps, Timed.pure_steps]
          change (chunks5Timed l).steps + ((chunkMediansTimed key cs).steps +
            (pivTimed.steps + (part.steps + (_ + 1)))) ≤ 1000 * l.length + 1
          omega
        · have hsub := ih_gt.1 (k - ltL.length - eqL.length)
          change (chunks5Timed l).steps + ((chunkMediansTimed key cs).steps +
            (pivTimed.steps + (part.steps +
              (bfprtSelectTimed key dflt gtL (k - ltL.length - eqL.length)).steps))) ≤
            1000 * l.length + 1
          change _ ≤ 1000 * gtL.length + 1 at hsub
          omega
      · intro k hk
        have hval_eq :
            (bfprtSelectTimed key dflt l k).val =
              (if hk1 : k < ltL.length then
                (bfprtSelectTimed key dflt ltL k).val
              else if hk2 : k < ltL.length + eqL.length then
                eqL.getD (k - ltL.length) pivot
              else
                (bfprtSelectTimed key dflt gtL (k - ltL.length - eqL.length)).val) := by
          conv_lhs => rw [bfprtSelectTimed]
          simp only [hsmall, ↓reduceDIte, Timed.bind_val, hmed_lt', hlt_lt', hgt_lt']
          split_ifs with hk1 hk2 <;> (try simp only [Timed.tick_val, Timed.pure_val]) <;> rfl
        rw [hval_eq]
        split_ifs with hk1 hk2
        · obtain ⟨hmem_lt, hcnt1, hcnt2⟩ := ih_lt.2 k hk1
          set p := (bfprtSelectTimed key dflt ltL k).val
          have hmem_l : p ∈ l := hperm_p.subset (by simp [hmem_lt])
          have hp_lt : key p < key pivot := hall_lt p hmem_lt
          have hcount_lt : l.countP (fun x ↦ decide (key x < key p)) =
              ltL.countP (fun x ↦ decide (key x < key p)) := by
            rw [← hperm_p.countP_eq, List.countP_append, List.countP_append]
            have h1 : eqL.countP (fun x ↦ decide (key x < key p)) = 0 := by
              rw [List.countP_eq_zero]
              intro x hx
              simp only [decide_eq_true_eq, not_lt]
              rw [hall_eq x hx]
              exact le_of_lt hp_lt
            have h2 : gtL.countP (fun x ↦ decide (key x < key p)) = 0 := by
              rw [List.countP_eq_zero]
              intro x hx
              simp only [decide_eq_true_eq, not_lt]
              exact le_of_lt (lt_trans hp_lt (hall_gt x hx))
            omega
          have hcount_le : l.countP (fun x ↦ decide (key x ≤ key p)) =
              ltL.countP (fun x ↦ decide (key x ≤ key p)) := by
            rw [← hperm_p.countP_eq, List.countP_append, List.countP_append]
            have h1 : eqL.countP (fun x ↦ decide (key x ≤ key p)) = 0 := by
              rw [List.countP_eq_zero]
              intro x hx
              simp only [decide_eq_true_eq, not_le]
              rw [hall_eq x hx]
              exact hp_lt
            have h2 : gtL.countP (fun x ↦ decide (key x ≤ key p)) = 0 := by
              rw [List.countP_eq_zero]
              intro x hx
              simp only [decide_eq_true_eq, not_le]
              exact lt_trans hp_lt (hall_gt x hx)
            omega
          exact ⟨hmem_l, by rw [hcount_lt]; exact hcnt1, by rw [hcount_le]; exact hcnt2⟩
        · have hk_eq : k - ltL.length < eqL.length := by omega
          rw [list_getD_eq_getElem eqL (k - ltL.length) pivot hk_eq]
          set p := eqL[k - ltL.length]
          have hp_mem_eq : p ∈ eqL := List.getElem_mem hk_eq
          have hp_mem_l : p ∈ l := hperm_p.subset (by simp [hp_mem_eq])
          have hp_key : key p = key pivot := hall_eq p hp_mem_eq
          refine ⟨hp_mem_l, ?_, ?_⟩
          · rw [hp_key, ← hlt_len]; omega
          · have hle_eq : ltL.length + eqL.length ≤
                l.countP (fun x ↦ decide (key x ≤ key pivot)) := by
              rw [← hperm_p.countP_eq, List.countP_append, List.countP_append]
              have h1 : ltL.countP (fun x ↦ decide (key x ≤ key pivot)) = ltL.length := by
                rw [List.countP_eq_length]
                intro x hx
                simp [le_of_lt (hall_lt x hx)]
              have h2 : eqL.countP (fun x ↦ decide (key x ≤ key pivot)) = eqL.length := by
                rw [List.countP_eq_length]
                intro x hx
                simp [hall_eq x hx]
              omega
            rw [hp_key]; omega
        · have hk_gt : k - ltL.length - eqL.length < gtL.length := by omega
          obtain ⟨hmem_gt, hcnt1, hcnt2⟩ := ih_gt.2 (k - ltL.length - eqL.length) hk_gt
          set p := (bfprtSelectTimed key dflt gtL (k - ltL.length - eqL.length)).val
          have hmem_l : p ∈ l := hperm_p.subset (by simp [hmem_gt])
          have hp_gt : key pivot < key p := hall_gt p hmem_gt
          have hcount_lt : l.countP (fun x ↦ decide (key x < key p)) =
              ltL.length + eqL.length + gtL.countP (fun x ↦ decide (key x < key p)) := by
            rw [← hperm_p.countP_eq, List.countP_append, List.countP_append]
            have h1 : ltL.countP (fun x ↦ decide (key x < key p)) = ltL.length := by
              rw [List.countP_eq_length]
              intro x hx
              simp [lt_trans (hall_lt x hx) hp_gt]
            have h2 : eqL.countP (fun x ↦ decide (key x < key p)) = eqL.length := by
              rw [List.countP_eq_length]
              intro x hx
              simp [hall_eq x hx, hp_gt]
            omega
          have hcount_le : l.countP (fun x ↦ decide (key x ≤ key p)) =
              ltL.length + eqL.length + gtL.countP (fun x ↦ decide (key x ≤ key p)) := by
            rw [← hperm_p.countP_eq, List.countP_append, List.countP_append]
            have h1 : ltL.countP (fun x ↦ decide (key x ≤ key p)) = ltL.length := by
              rw [List.countP_eq_length]
              intro x hx
              simp [le_of_lt (lt_trans (hall_lt x hx) hp_gt)]
            have h2 : eqL.countP (fun x ↦ decide (key x ≤ key p)) = eqL.length := by
              rw [List.countP_eq_length]
              intro x hx
              simp [hall_eq x hx, le_of_lt hp_gt]
            omega
          exact ⟨hmem_l, by rw [hcount_lt]; omega, by rw [hcount_le]; omega⟩

theorem bfprtSelectTimed_steps_le {α β : Type*} [LinearOrder β] (key : α → β) (dflt : α)
    (l : List α) (k : ℕ) :
    (bfprtSelectTimed key dflt l k).steps ≤ 1000 * l.length + 1 :=
  (bfprtSelectTimed_spec key dflt l.length l rfl).1 k

theorem bfprtSelectTimed_mem {α β : Type*} [LinearOrder β] (key : α → β) (dflt : α)
    {l : List α} {k : ℕ} (hk : k < l.length) :
    (bfprtSelectTimed key dflt l k).val ∈ l :=
  ((bfprtSelectTimed_spec key dflt l.length l rfl).2 k hk).1

theorem bfprtSelectTimed_rank {α β : Type*} [LinearOrder β] (key : α → β) (dflt : α)
    {l : List α} {k : ℕ} (hk : k < l.length) :
    let p := (bfprtSelectTimed key dflt l k).val
    l.countP (fun x ↦ decide (key x < key p)) ≤ k ∧
    k < l.countP (fun x ↦ decide (key x ≤ key p)) :=
  ((bfprtSelectTimed_spec key dflt l.length l rfl).2 k hk).2

end Papers.arxiv_2609_17713
