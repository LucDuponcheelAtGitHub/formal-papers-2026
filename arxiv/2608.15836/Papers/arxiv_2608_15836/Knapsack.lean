module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous knapsack greedy optimality and two-pointer sweep (Section 4 helper)

Provides the verified continuous knapsack greedy algorithm, `O(|rems| + |pieces|)` two-pointer
prefix-sum sweep, and `O(L^2)` `TimeM ℕ` sorting/minimum-update combinators over an arbitrary
linearly ordered field `K`, used in Section 4 (`main.tex:384--396`) of `arXiv:2608.15836`.
-/

public section

namespace Papers.arxiv_2608_15836

open Cslib.Algorithms.Lean

section KnapsackCore

variable {K : Type*} [Field K] [LinearOrder K]

/-- A single divisible item `(cost, cap)` in a continuous knapsack problem. -/
@[ext]
structure KnapsackPiece (K : Type*) where
  /-- Per-unit cost. -/
  cost : K
  /-- Maximum available capacity. -/
  cap : K

/-- Indexed knapsack piece belonging to item `idx` (`isHigh = false` for baseline `yLow`,
`isHigh = true` for excess `yHigh`). -/
@[ext]
structure IndexedPiece (K : Type*) (m : ℕ) where
  /-- Item index inside a group. -/
  idx : Fin m
  /-- `false` for baseline `yLow` (cap `β`), `true` for excess `yHigh` (cap `1 - β`). -/
  isHigh : Bool
  /-- Underlying `(cost, cap)` piece. -/
  piece : KnapsackPiece K

/-- Greedy continuous knapsack allocation on a list of pieces for target mass `rem`. -/
def greedyAlloc : List (KnapsackPiece K) → K → List K
  | [], _ => []
  | p :: ps, rem =>
    let a := min rem p.cap
    a :: greedyAlloc ps (rem - a)

/-- Greedy continuous knapsack total cost on a list of pieces for target mass `rem`. -/
def greedyCost : List (KnapsackPiece K) → K → K
  | [], _ => 0
  | p :: ps, rem =>
    let a := min rem p.cap
    p.cost * a + greedyCost ps (rem - a)

/-- `greedyCost` on the empty piece list is `0`. -/
@[simp]
theorem greedyCost_nil (rem : K) : greedyCost ([] : List (KnapsackPiece K)) rem = 0 := by
  unfold greedyCost; rfl

/-- `greedyCost` step equation on a cons piece list. -/
@[simp]
theorem greedyCost_cons (p : KnapsackPiece K) (ps : List (KnapsackPiece K)) (rem : K) :
    greedyCost (p :: ps) rem =
      p.cost * min rem p.cap + greedyCost ps (rem - min rem p.cap) := by rfl

/-- Linear objective of an allocation `w` on `pieces`. -/
def pieceListCost : List (KnapsackPiece K) → List K → K
  | [], _ => 0
  | _, [] => 0
  | p :: ps, w :: ws => p.cost * w + pieceListCost ps ws

/-- Length of `greedyAlloc`. -/
theorem greedyAlloc_length (pieces : List (KnapsackPiece K)) (rem : K) :
    (greedyAlloc pieces rem).length = pieces.length := by
  induction pieces generalizing rem with
  | nil => rfl
  | cons p ps ih => simp [greedyAlloc, ih]

omit [LinearOrder K] in
/-- `pieceListCost` equals the sum of `List.zipWith (fun q w ↦ q.cost * w)`. -/
theorem pieceListCost_eq_zipWith_sum (qs : List (KnapsackPiece K)) (ws : List K)
    (hlen : ws.length = qs.length) :
    (List.zipWith (fun q w ↦ q.cost * w) qs ws).sum = pieceListCost qs ws := by
  induction qs generalizing ws with
  | nil => cases ws <;> simp [pieceListCost] at hlen ⊢
  | cons q qs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [pieceListCost, ih ws hlen]

/-- Greedy cost at `rem = 0` is `0` when all capacities are nonnegative. -/
theorem greedyCost_zero {pieces : List (KnapsackPiece K)}
    (hcap : ∀ p ∈ pieces, 0 ≤ p.cap) :
    greedyCost pieces 0 = 0 := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
    have hp : 0 ≤ p.cap := hcap p List.mem_cons_self
    have hps : ∀ q ∈ ps, 0 ≤ q.cap := fun q hq ↦ hcap q (List.mem_cons_of_mem p hq)
    simp [greedyCost, min_eq_left hp, ih hps]

omit [LinearOrder K] in
/-- Sum of a `flatMap` equals the sum of inner sums. -/
theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List K) :
    (l.flatMap f).sum = (l.map (fun x ↦ (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Linear scan evaluating `greedyCost` for a single target mass in `O(|pieces|)` time. -/
def greedyCostTime (pieces : List (KnapsackPiece K)) (rem : K) : TimeM ℕ K :=
  match pieces with
  | [] => ⟨0, 1⟩
  | p :: ps =>
    let a := min rem p.cap
    do
      let rest ← greedyCostTime ps (rem - a)
      ⟨p.cost * a + rest, 1⟩

theorem greedyCostTime_ret (pieces : List (KnapsackPiece K)) (rem : K) :
    (greedyCostTime pieces rem).ret = greedyCost pieces rem := by
  induction pieces generalizing rem with
  | nil => rfl
  | cons p ps ih => simp [greedyCostTime, greedyCost, ih]

theorem greedyCostTime_time_le (pieces : List (KnapsackPiece K)) (rem : K) :
    (greedyCostTime pieces rem).time ≤ pieces.length + 1 := by
  induction pieces generalizing rem with
  | nil => simp [greedyCostTime]
  | cons p ps ih =>
    simp only [greedyCostTime, TimeM.time_bind, List.length_cons]
    have := ih (rem - min rem p.cap)
    omega

/-- Two-pointer prefix-sum sweep computing `prefCost + greedyCost pieces (r - prefCap)` for a
non-decreasing list of target capacities `rems` in `O(|rems| + |pieces|)` time (`main.tex:395`). -/
def sweepTwoPointerTime (rems : List K) (pieces : List (KnapsackPiece K))
    (prefCap prefCost : K) : TimeM ℕ (List K) :=
  match rems with
  | [] => ⟨[], 1⟩
  | r :: rs =>
    match pieces with
    | [] =>
      do
        let rest ← sweepTwoPointerTime rs [] prefCap prefCost
        ⟨prefCost :: rest, 1⟩
    | p :: ps =>
      if prefCap + p.cap ≤ r then
        do
          let res ← sweepTwoPointerTime (r :: rs) ps
            (prefCap + p.cap) (prefCost + p.cost * p.cap)
          ⟨res, 1⟩
      else
        do
          let rest ← sweepTwoPointerTime rs (p :: ps) prefCap prefCost
          ⟨(prefCost + p.cost * (r - prefCap)) :: rest, 1⟩
termination_by rems.length + pieces.length

/-- Output length of `sweepTwoPointerTime` equals `rems.length`. -/
theorem sweepTwoPointerTime_length (rems : List K) (pieces : List (KnapsackPiece K))
    (prefCap prefCost : K) :
    (sweepTwoPointerTime rems pieces prefCap prefCost).ret.length = rems.length := by
  induction hlen : rems.length + pieces.length using Nat.strong_induction_on
    generalizing rems pieces prefCap prefCost with
  | _ n ih =>
    cases rems with
    | nil => simp [sweepTwoPointerTime]
    | cons r rs =>
      cases pieces with
      | nil =>
        rw [sweepTwoPointerTime]
        simp only [TimeM.ret_bind, List.length_cons]
        rw [ih (rs.length + 0) (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega)
          rs [] prefCap prefCost rfl]
      | cons p ps =>
        rw [sweepTwoPointerTime]
        split_ifs
        · simp only [TimeM.ret_bind]
          exact ih ((r :: rs).length + ps.length)
            (by simp only [List.length_cons] at hlen ⊢; omega) (r :: rs) ps _ _ rfl
        · simp only [TimeM.ret_bind, List.length_cons]
          rw [ih (rs.length + (p :: ps).length)
            (by simp only [List.length_cons] at hlen ⊢; omega) rs (p :: ps) prefCap prefCost rfl]

/-- Linear time bound `≤ |rems| + |pieces| + 1` for `sweepTwoPointerTime`. -/
theorem sweepTwoPointerTime_time_le (rems : List K) (pieces : List (KnapsackPiece K))
    (prefCap prefCost : K) :
    (sweepTwoPointerTime rems pieces prefCap prefCost).time ≤
      rems.length + pieces.length + 1 := by
  induction hlen : rems.length + pieces.length using Nat.strong_induction_on
    generalizing rems pieces prefCap prefCost with
  | _ n ih =>
    cases rems with
    | nil => rw [sweepTwoPointerTime]; simp
    | cons r rs =>
      cases pieces with
      | nil =>
        rw [sweepTwoPointerTime]
        simp only [TimeM.time_bind]
        have hih := ih (rs.length + 0)
          (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega)
          rs [] prefCap prefCost rfl
        simp only [List.length_cons, List.length_nil] at hlen ⊢
        omega
      | cons p ps =>
        rw [sweepTwoPointerTime]
        split_ifs
        · simp only [TimeM.time_bind]
          have hih := ih ((r :: rs).length + ps.length)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (r :: rs) ps (prefCap + p.cap) (prefCost + p.cost * p.cap) rfl
          simp only [List.length_cons] at hlen hih ⊢
          omega
        · simp only [TimeM.time_bind]
          have hih := ih (rs.length + (p :: ps).length)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            rs (p :: ps) prefCap prefCost rfl
          simp only [List.length_cons] at hlen hih ⊢
          omega

end KnapsackCore

section KnapsackOptimality

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Feasibility and cost identity of `greedyAlloc`. -/
theorem greedyAlloc_feasible {pieces : List (KnapsackPiece K)} {rem : K}
    (hcap : ∀ p ∈ pieces, 0 ≤ p.cap) (hrem0 : 0 ≤ rem)
    (hrem_le : rem ≤ (pieces.map (·.cap)).sum) :
    (∀ (k : ℕ) (hk : k < pieces.length),
      0 ≤ (greedyAlloc pieces rem)[k]'(by rw [greedyAlloc_length]; exact hk) ∧
      (greedyAlloc pieces rem)[k]'(by rw [greedyAlloc_length]; exact hk) ≤ pieces[k].cap) ∧
    (greedyAlloc pieces rem).sum = rem ∧
    pieceListCost pieces (greedyAlloc pieces rem) = greedyCost pieces rem := by
  induction pieces generalizing rem with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hrem_le
    refine ⟨fun k hk ↦ by simp at hk, ?_, rfl⟩
    simp only [greedyAlloc, List.sum_nil]
    linarith
  | cons p ps ih =>
    have hp : 0 ≤ p.cap := hcap p List.mem_cons_self
    have hps : ∀ q ∈ ps, 0 ≤ q.cap := fun q hq ↦ hcap q (List.mem_cons_of_mem p hq)
    have hrem_le' : rem ≤ p.cap + (ps.map (·.cap)).sum := by simpa using hrem_le
    set a := min rem p.cap
    have ha0 : 0 ≤ a := le_min hrem0 hp
    have ha_cap : a ≤ p.cap := min_le_right _ _
    have hrem'_0 : 0 ≤ rem - a := sub_nonneg.mpr (min_le_left _ _)
    have hrem'_le : rem - a ≤ (ps.map (·.cap)).sum := by
      rcases le_total rem p.cap with h | h
      · have : a = rem := min_eq_left h
        have hsum0 : 0 ≤ (ps.map (·.cap)).sum :=
          List.sum_nonneg (by intro x hx; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hps q hq)
        linarith
      · have : a = p.cap := min_eq_right h
        linarith
    obtain ⟨hbnd, hsum, hcost⟩ := ih hps hrem'_0 hrem'_le
    refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
    · cases k with
      | zero => exact ⟨ha0, ha_cap⟩
      | succ k' => exact hbnd k' (Nat.lt_of_succ_lt_succ hk)
    · simp only [greedyAlloc, List.sum_cons]
      have ha_eq : min rem p.cap = a := rfl
      rw [ha_eq, hsum]; ring
    · simp only [greedyAlloc, pieceListCost, greedyCost]
      have ha_eq : min rem p.cap = a := rfl
      rw [ha_eq, hcost]

private theorem exists_sublist_sub_sum {ws : List K} {δ : K}
    (hws : ∀ w ∈ ws, 0 ≤ w) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ ws.sum) :
    ∃ (ws' : List K) (hlen : ws'.length = ws.length),
      (∀ (k : ℕ) (hk : k < ws.length),
        0 ≤ ws'[k]'(hlen ▸ hk) ∧ ws'[k]'(hlen ▸ hk) ≤ ws[k]) ∧
      ws'.sum = ws.sum - δ := by
  induction ws generalizing δ with
  | nil =>
    simp only [List.sum_nil] at hδ_le
    exact ⟨[], rfl, fun k hk ↦ by simp at hk, by simp; linarith⟩
  | cons w ws ih =>
    have hw0 : 0 ≤ w := hws w List.mem_cons_self
    have hws' : ∀ x ∈ ws, 0 ≤ x := fun x hx ↦ hws x (List.mem_cons_of_mem w hx)
    set d := min δ w
    have hd0 : 0 ≤ d := le_min hδ0 hw0
    have hdw : d ≤ w := min_le_right _ _
    have hδ'0 : 0 ≤ δ - d := sub_nonneg.mpr (min_le_left _ _)
    have hδ'_le : δ - d ≤ ws.sum := by
      rcases le_total δ w with h | h
      · have : d = δ := min_eq_left h
        have hs0 : 0 ≤ ws.sum := List.sum_nonneg hws'
        linarith
      · have : d = w := min_eq_right h
        simp only [List.sum_cons] at hδ_le
        linarith
    obtain ⟨ws', hlen, hbnd, hsum⟩ := ih hws' hδ'0 hδ'_le
    refine ⟨(w - d) :: ws', by simp [hlen], fun k hk ↦ ?_, ?_⟩
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact ⟨sub_nonneg.mpr hdw, by linarith⟩
      | succ k' => exact hbnd k' (Nat.lt_of_succ_lt_succ hk)
    · simp only [List.sum_cons, hsum]; ring

private theorem pieceListCost_sub_ge {ps : List (KnapsackPiece K)} {ws ws' : List K} {c₀ : K}
    (hlen1 : ws.length = ps.length) (hlen2 : ws'.length = ps.length)
    (hc : ∀ q ∈ ps, c₀ ≤ q.cost)
    (hle : ∀ (k : ℕ) (hk : k < ps.length),
      ws'[k]'(hlen2 ▸ hk) ≤ ws[k]'(hlen1 ▸ hk)) :
    c₀ * (ws.sum - ws'.sum) ≤ pieceListCost ps ws - pieceListCost ps ws' := by
  induction ps generalizing ws ws' with
  | nil =>
    cases ws with
    | nil => cases ws' with
      | nil => simp [pieceListCost]
      | cons _ _ => simp at hlen2
    | cons _ _ => simp at hlen1
  | cons p ps ih =>
    cases ws with
    | nil => simp at hlen1
    | cons w ws =>
      cases ws' with
      | nil => simp at hlen2
      | cons w' ws' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
        have hih := ih hlen1 hlen2 (fun q hq ↦ hc q (List.mem_cons_of_mem p hq))
          (fun k hk ↦ hle (k + 1) (Nat.succ_lt_succ hk))
        have hp : c₀ ≤ p.cost := hc p List.mem_cons_self
        have hw : w' ≤ w := hle 0 (Nat.zero_lt_succ _)
        have hmul : c₀ * (w - w') ≤ p.cost * (w - w') :=
          mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hw)
        simp only [List.sum_cons, pieceListCost]
        linarith

/-- Optimality of `greedyCost` for any cost-sorted list of nonnegative-capacity pieces. -/
theorem greedyCost_le {pieces : List (KnapsackPiece K)} {w : List K}
    (hsort : pieces.Pairwise (fun a b ↦ a.cost ≤ b.cost))
    (hcap : ∀ p ∈ pieces, 0 ≤ p.cap)
    (hlen : w.length = pieces.length)
    (hbnd : ∀ (k : ℕ) (hk : k < pieces.length),
      0 ≤ w[k]'(hlen ▸ hk) ∧ w[k]'(hlen ▸ hk) ≤ pieces[k].cap) :
    greedyCost pieces w.sum ≤ pieceListCost pieces w := by
  induction pieces generalizing w with
  | nil =>
    cases w with
    | nil => simp [greedyCost, pieceListCost]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases w with
    | nil => simp at hlen
    | cons w₀ ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hsort
      obtain ⟨hp_le, hps_sort⟩ := hsort
      have hps_cap : ∀ q ∈ ps, 0 ≤ q.cap := fun q hq ↦ hcap q (List.mem_cons_of_mem p hq)
      have hw₀ : 0 ≤ w₀ ∧ w₀ ≤ p.cap := hbnd 0 (Nat.zero_lt_succ _)
      have hws_bnd : ∀ (k : ℕ) (hk : k < ps.length),
          0 ≤ ws[k]'(hlen ▸ hk) ∧ ws[k]'(hlen ▸ hk) ≤ ps[k].cap :=
        fun k hk ↦ hbnd (k + 1) (Nat.succ_lt_succ hk)
      have hws_nn : ∀ x ∈ ws, 0 ≤ x := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        exact (hws_bnd k (by omega)).1
      have hws_sum_nn : 0 ≤ ws.sum := List.sum_nonneg hws_nn
      set rem := w₀ + ws.sum
      set a := min rem p.cap
      have hw₀_le_a : w₀ ≤ a := le_min (by linarith) hw₀.2
      set δ := a - w₀
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr hw₀_le_a
      have hδ_le : δ ≤ ws.sum := by
        have : a ≤ rem := min_le_left _ _
        linarith
      obtain ⟨ws', hlen', hws'_le, hsum'⟩ := exists_sublist_sub_sum hws_nn hδ0 hδ_le
      have hws'_len : ws'.length = ps.length := hlen'.trans hlen
      have hws'_bnd : ∀ (k : ℕ) (hk : k < ps.length),
          0 ≤ ws'[k]'(hws'_len ▸ hk) ∧ ws'[k]'(hws'_len ▸ hk) ≤ ps[k].cap := by
        intro k hk
        have h1 := hws'_le k (hlen ▸ hk)
        have h2 := hws_bnd k hk
        exact ⟨h1.1, h1.2.trans h2.2⟩
      have hih := ih hps_sort hps_cap hws'_len hws'_bnd
      have hdiff := pieceListCost_sub_ge hlen hws'_len hp_le
        (fun k hk ↦ (hws'_le k (hlen ▸ hk)).2)
      have hrem_eq : rem - a = ws'.sum := by linarith
      simp only [List.sum_cons, greedyCost, pieceListCost]
      have hsum_diff : ws.sum - ws'.sum = a - w₀ := by linarith
      rw [hsum_diff] at hdiff
      have hrem_a : w₀ + ws.sum - min (w₀ + ws.sum) p.cap = ws'.sum := hrem_eq
      rw [hrem_a]
      have hpa : p.cost * min (w₀ + ws.sum) p.cap = p.cost * w₀ + p.cost * (a - w₀) := by
        dsimp only [a]; ring
      linarith

/-- Exact correctness of `sweepTwoPointerTime`. -/
theorem sweepTwoPointerTime_ret (rems : List K) (pieces : List (KnapsackPiece K))
    (prefCap prefCost : K)
    (hsort : rems.Pairwise (· ≤ ·))
    (hge : ∀ r ∈ rems, prefCap ≤ r)
    (hcap : ∀ p ∈ pieces, 0 ≤ p.cap) :
    (sweepTwoPointerTime rems pieces prefCap prefCost).ret =
      rems.map (fun r ↦ prefCost + greedyCost pieces (r - prefCap)) := by
  induction hlen : rems.length + pieces.length using Nat.strong_induction_on
    generalizing rems pieces prefCap prefCost with
  | _ n ih =>
    cases rems with
    | nil => simp [sweepTwoPointerTime]
    | cons r rs =>
      rw [List.pairwise_cons] at hsort
      obtain ⟨hr_le, hrs_sort⟩ := hsort
      have hr_ge : prefCap ≤ r := hge r List.mem_cons_self
      have hrs_ge : ∀ r' ∈ rs, prefCap ≤ r' := fun r' hr' ↦ hge r' (List.mem_cons_of_mem r hr')
      cases pieces with
      | nil =>
        rw [sweepTwoPointerTime]
        simp only [TimeM.ret_bind]
        have hih := ih (rs.length + 0)
          (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega)
          rs [] prefCap prefCost hrs_sort hrs_ge (fun _ h ↦ by simp at h) rfl
        simp [hih, greedyCost]
      | cons p ps =>
        rw [sweepTwoPointerTime]
        have hp : 0 ≤ p.cap := hcap p List.mem_cons_self
        have hps : ∀ q ∈ ps, 0 ≤ q.cap := fun q hq ↦ hcap q (List.mem_cons_of_mem p hq)
        split_ifs with hle
        · simp only [TimeM.ret_bind]
          have hge' : ∀ r' ∈ r :: rs, prefCap + p.cap ≤ r' := by
            intro r' hr'
            rcases List.mem_cons.mp hr' with rfl | hr''
            · exact hle
            · exact hle.trans (hr_le r' hr'')
          have hih := ih ((r :: rs).length + ps.length)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (r :: rs) ps (prefCap + p.cap) (prefCost + p.cost * p.cap)
            (List.pairwise_cons.mpr ⟨hr_le, hrs_sort⟩) hge' hps rfl
          rw [hih]
          refine List.map_congr_left fun r' hr' ↦ ?_
          have hr'_ge : prefCap + p.cap ≤ r' := hge' r' hr'
          have hmin : min (r' - prefCap) p.cap = p.cap := min_eq_right (by linarith)
          have hsub : r' - prefCap - p.cap = r' - (prefCap + p.cap) := by ring
          simp only [greedyCost, hmin, hsub]
          ring
        · simp only [TimeM.ret_bind]
          have hih := ih (rs.length + (p :: ps).length)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            rs (p :: ps) prefCap prefCost hrs_sort hrs_ge hcap rfl
          rw [hih]
          simp only [List.map_cons, List.cons.injEq, and_true]
          have hlt : r - prefCap < p.cap := by linarith [not_le.mp hle]
          have hmin : min (r - prefCap) p.cap = r - prefCap := min_eq_left hlt.le
          simp only [greedyCost, hmin, sub_self, greedyCost_zero hps, add_zero]

end KnapsackOptimality

section SortAndListCombinators

variable {K : Type*} [LinearOrder K]

/-- Insertion of one indexed piece into a cost-sorted list in `TimeM ℕ`. -/
def insertPieceTime {m : ℕ} (e : IndexedPiece K m) :
    List (IndexedPiece K m) → TimeM ℕ (List (IndexedPiece K m))
  | [] => ⟨[e], 1⟩
  | x :: xs =>
    if e.piece.cost ≤ x.piece.cost then
      ⟨e :: x :: xs, 1⟩
    else
      do
        let rest ← insertPieceTime e xs
        ⟨x :: rest, 1⟩

/-- Insertion sort on indexed pieces in `O(L^2)` `TimeM ℕ` operations. -/
def sortPiecesTime {m : ℕ} : List (IndexedPiece K m) → TimeM ℕ (List (IndexedPiece K m))
  | [] => ⟨[], 1⟩
  | e :: es =>
    do
      let sorted ← sortPiecesTime es
      insertPieceTime e sorted

private theorem insertPieceTime_perm {m : ℕ} (e : IndexedPiece K m)
    (l : List (IndexedPiece K m)) :
    (insertPieceTime e l).ret.Perm (e :: l) := by
  induction l with
  | nil => simp [insertPieceTime]
  | cons x xs ih =>
    rw [insertPieceTime]
    split_ifs
    · exact List.Perm.refl _
    · simp only [TimeM.ret_bind]
      exact (ih.cons x).trans (List.Perm.swap e x xs)

private theorem insertPieceTime_sorted {m : ℕ} (e : IndexedPiece K m)
    {l : List (IndexedPiece K m)}
    (hl : l.Pairwise (fun a b ↦ a.piece.cost ≤ b.piece.cost)) :
    (insertPieceTime e l).ret.Pairwise (fun a b ↦ a.piece.cost ≤ b.piece.cost) := by
  induction l with
  | nil => simp [insertPieceTime]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    rw [insertPieceTime]
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hle
      · exact hle.trans (hl.1 y hy')
    · simp only [TimeM.ret_bind]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro y hy
      have hy' := (insertPieceTime_perm e xs).subset hy
      rcases List.mem_cons.mp hy' with rfl | hy''
      · exact le_of_lt (not_le.mp hle)
      · exact hl.1 y hy''

private theorem insertPieceTime_time_le {m : ℕ} (e : IndexedPiece K m)
    (l : List (IndexedPiece K m)) :
    (insertPieceTime e l).time ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertPieceTime]
  | cons x xs ih =>
    rw [insertPieceTime]
    split_ifs
    · simp
    · simp only [TimeM.time_bind, List.length_cons]
      omega

/-- `sortPiecesTime` returns a permutation of its input. -/
theorem sortPiecesTime_perm {m : ℕ} (l : List (IndexedPiece K m)) :
    (sortPiecesTime l).ret.Perm l := by
  induction l with
  | nil => simp [sortPiecesTime]
  | cons e es ih =>
    simp only [sortPiecesTime, TimeM.ret_bind]
    exact (insertPieceTime_perm e _).trans (ih.cons e)

/-- `sortPiecesTime` returns a cost-sorted list. -/
theorem sortPiecesTime_sorted {m : ℕ} (l : List (IndexedPiece K m)) :
    (sortPiecesTime l).ret.Pairwise (fun a b ↦ a.piece.cost ≤ b.piece.cost) := by
  induction l with
  | nil => simp [sortPiecesTime]
  | cons e es ih =>
    simp only [sortPiecesTime, TimeM.ret_bind]
    exact insertPieceTime_sorted e ih

/-- Quadratic time bound `(sortPiecesTime l).time ≤ (l.length + 1) ^ 2`. -/
theorem sortPiecesTime_time_le {m : ℕ} (l : List (IndexedPiece K m)) :
    (sortPiecesTime l).time ≤ (l.length + 1) ^ 2 := by
  induction l with
  | nil => simp [sortPiecesTime]
  | cons e es ih =>
    simp only [sortPiecesTime, TimeM.time_bind]
    have hins := insertPieceTime_time_le e (sortPiecesTime es).ret
    have hlen : (sortPiecesTime es).ret.length = es.length := (sortPiecesTime_perm es).length_eq
    rw [hlen] at hins
    simp only [List.length_cons]
    nlinarith

/-- Running-argmin fold specification over a linear order `K`. -/
theorem foldl_min_spec {α : Type*} (f : α → K) (l : List α) (a₀ : α) :
    let res := l.foldl (fun (best : K × α) a ↦ if f a < best.1 then (f a, a) else best) (f a₀, a₀)
    res.1 = f res.2 ∧ res.1 ≤ f a₀ ∧ ∀ a ∈ l, res.1 ≤ f a := by
  induction l generalizing a₀ with
  | nil => exact ⟨rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨h1, h2, h3⟩ := ih a
      refine ⟨h1, h2.trans hlt.le, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h2
      · exact h3 x hx'
    · obtain ⟨h1, h2, h3⟩ := ih a₀
      refine ⟨h1, h2, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h2.trans (not_lt.mp hlt)
      · exact h3 x hx'

/-- First component of running-argmin fold agrees with `min`-fold. -/
theorem foldl_min_eq_fst {α : Type*} (f : α → K) (l : List α) (a₀ : α) :
    l.foldl (fun best a ↦ min best (f a)) (f a₀) =
      (l.foldl (fun (best : K × α) a ↦ if f a < best.1 then (f a, a) else best) (f a₀, a₀)).1 := by
  suffices h : ∀ (b : K × α), l.foldl (fun best a ↦ min best (f a)) b.1 =
      (l.foldl (fun (best : K × α) a ↦ if f a < best.1 then (f a, a) else best) b).1 from
    h (f a₀, a₀)
  induction l with
  | nil => intro _; rfl
  | cons a as ih =>
    intro b
    simp only [List.foldl_cons]
    split_ifs with hlt
    · rw [min_eq_right hlt.le]; exact ih (f a, a)
    · rw [min_eq_left (not_lt.mp hlt)]; exact ih b

/-- Pointwise minimum update of a `(cost, argmin)` list against a candidate list of costs for
item `p`, in `O(|cur|)` `TimeM ℕ` operations. -/
def updateMinListTime {m_i : ℕ} (p : Fin m_i) :
    List (K × Fin m_i) → List K → TimeM ℕ (List (K × Fin m_i))
  | [], _ => ⟨[], 1⟩
  | cur, [] => ⟨cur, 1⟩
  | b :: bs, v :: vs =>
    do
      let rest ← updateMinListTime p bs vs
      ⟨(if v < b.1 then (v, p) else b) :: rest, 1⟩

theorem updateMinListTime_length {m_i : ℕ} (p : Fin m_i)
    (cur : List (K × Fin m_i)) (vals : List K) :
    (updateMinListTime p cur vals).ret.length = cur.length := by
  induction cur generalizing vals with
  | nil => simp [updateMinListTime]
  | cons b bs ih =>
    cases vals with
    | nil => simp [updateMinListTime]
    | cons v vs => simp [updateMinListTime, ih]

theorem updateMinListTime_getElem {m_i : ℕ} (p : Fin m_i)
    (cur : List (K × Fin m_i)) (vals : List K) (hlen : vals.length = cur.length)
    (k : ℕ) (hk : k < cur.length) :
    (updateMinListTime p cur vals).ret[k]'(by rw [updateMinListTime_length]; exact hk) =
      if vals[k]'(hlen ▸ hk) < cur[k].1 then (vals[k]'(hlen ▸ hk), p) else cur[k] := by
  induction cur generalizing vals k with
  | nil => simp at hk
  | cons b bs ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases k with
      | zero => simp [updateMinListTime]
      | succ k' =>
        simp only [updateMinListTime, TimeM.ret_bind, List.getElem_cons_succ]
        exact ih vs hlen k' (Nat.lt_of_succ_lt_succ hk)

theorem updateMinListTime_time_le {m_i : ℕ} (p : Fin m_i)
    (cur : List (K × Fin m_i)) (vals : List K) :
    (updateMinListTime p cur vals).time ≤ cur.length + 1 := by
  induction cur generalizing vals with
  | nil => simp [updateMinListTime]
  | cons b bs ih =>
    cases vals with
    | nil => simp [updateMinListTime]
    | cons v vs =>
      simp only [updateMinListTime, TimeM.time_bind, List.length_cons]
      have := ih vs
      omega

end SortAndListCombinators

section PureListHelpers

variable {K : Type*}

/-- Filter sorted pieces excluding `p` in `O(|S|)` `TimeM ℕ` operations. -/
def filterOtherPiecesTime {m_i : ℕ} (p : Fin m_i) :
    List (IndexedPiece K m_i) → TimeM ℕ (List (KnapsackPiece K))
  | [] => ⟨[], 1⟩
  | e :: es =>
    do
      let rest ← filterOtherPiecesTime p es
      if e.idx ≠ p then ⟨e.piece :: rest, 1⟩ else ⟨rest, 1⟩

theorem filterOtherPiecesTime_ret {m_i : ℕ} (p : Fin m_i)
    (S : List (IndexedPiece K m_i)) :
    (filterOtherPiecesTime p S).ret =
      (S.filter (fun e ↦ decide (e.idx ≠ p))).map (·.piece) := by
  induction S with
  | nil => simp [filterOtherPiecesTime]
  | cons e es ih =>
    simp only [filterOtherPiecesTime, TimeM.ret_bind]
    by_cases h : e.idx ≠ p
    · simp [h, ih]
    · simp [h, ih]

theorem filterOtherPiecesTime_time_le {m_i : ℕ} (p : Fin m_i)
    (S : List (IndexedPiece K m_i)) :
    (filterOtherPiecesTime p S).time ≤ S.length + 1 := by
  induction S with
  | nil => simp [filterOtherPiecesTime]
  | cons e es ih =>
    simp only [filterOtherPiecesTime, TimeM.time_bind]
    split_ifs <;> (simp only [List.length_cons]; omega)

/-- Recover a coordinate value from a piece-list allocation `a` (defaulting to `0`). -/
def allocLookup [Zero K] {m : ℕ} : List (IndexedPiece K m) → List K → Fin m → Bool → K
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | e :: es, w :: ws, j, h => if e.idx = j ∧ e.isHigh = h then w else allocLookup es ws j h

theorem allocLookup_getElem [Zero K] {m : ℕ} {S : List (IndexedPiece K m)} {a : List K}
    (hnodup : (S.map (fun e ↦ (e.idx, e.isHigh))).Nodup) (hlen : a.length = S.length)
    (k : ℕ) (hk : k < S.length) :
    allocLookup S a S[k].idx S[k].isHigh = a[k]'(hlen ▸ hk) := by
  induction S generalizing a k with
  | nil => simp at hk
  | cons e es ih =>
    cases a with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.map_cons, List.nodup_cons] at hnodup
      cases k with
      | zero => simp [allocLookup]
      | succ k' =>
        have hk' : k' < es.length := Nat.lt_of_succ_lt_succ hk
        have hne : ¬ (e.idx = es[k'].idx ∧ e.isHigh = es[k'].isHigh) := by
          rintro ⟨h1, h2⟩
          apply hnodup.1
          exact List.mem_map.mpr ⟨es[k'], List.getElem_mem hk', Prod.ext h1.symm h2.symm⟩
        simp only [List.getElem_cons_succ, allocLookup, hne, ↓reduceIte]
        exact ih hnodup.2 hlen k' hk'

end PureListHelpers

end Papers.arxiv_2608_15836
