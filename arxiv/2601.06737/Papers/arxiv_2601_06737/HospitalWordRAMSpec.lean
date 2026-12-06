module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Sinhal, Arpana Sinhal, Amit Sinhal,
   Amit Hirawat, "Algorithmic Reductions: Network Flow and NP-Completeness in Real-World
   Scheduling Problems", arXiv:2601.06737, https://arxiv.org/abs/2601.06737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import Papers.arxiv_2601_06737.HospitalWordRAMRealize
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CSR Correctness and König Optimality for `hbMain` / `hbProg`

Proves that on `encodeBipartiteInput G` (`G : Fin n × Fin m → Bool`, initialized via
`hbInit_mem_one` and `hbInit_mem_two`), `hbMain` constructs the exact compressed sparse row (CSR)
`G`, preserves graph-edge validity across every augmentation phase, and terminates with a
maximum-cardinality matching `M` and minimum König vertex cover `cov` satisfying
`res = M.card = cov.size`.
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.EdmondsKarp
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section HospitalWordRAMSpec

local macro "hb_omega" : tactic => `(tactic| (
  try simp only [hbWorkspace_def, hbScratch_def, hbQueueBase_def, hbVisBBase_def,
    hbPredPBase_def, hbVisPBase_def, hbMatchRBase_def, hbMatchLBase_def,
    hbAdjLBase_def, hbOffLBase_def, hbBase_def] at *
  first | omega | nlinarith))

local macro "hb_addr" : tactic => `(tactic| (
  try simp only [hbWorkspace_def, hbScratch_def, hbQueueBase_def, hbVisBBase_def,
    hbPredPBase_def, hbVisPBase_def, hbMatchRBase_def, hbMatchLBase_def,
    hbAdjLBase_def, hbOffLBase_def, hbBase_def]
  omega))

private theorem clientState_bind_read {α : Type} (a : ℕ) (f : ℕ → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (Memory.read a >>= f) =
      (Memory.spec 0).clientState s (f (s.mem a)) := by
  rw [clientState_bind, clientResult_read, clientState_read]

private theorem clientResult_bind_read {α : Type} (a : ℕ) (f : ℕ → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (Memory.read a >>= f) =
      (Memory.spec 0).clientResult s (f (s.mem a)) := by
  rw [clientResult_bind, clientResult_read, clientState_read]

private theorem clientState_bind_write {α : Type} (a v : ℕ) (f : Unit → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (Memory.write a v >>= f) =
      (Memory.spec 0).clientState ⟨Function.update s.mem a v, s.frontier⟩ (f ()) := by
  rw [clientState_bind, clientResult_write, clientState_write]

private theorem clientResult_bind_write {α : Type} (a v : ℕ) (f : Unit → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (Memory.write a v >>= f) =
      (Memory.spec 0).clientResult ⟨Function.update s.mem a v, s.frontier⟩ (f ()) := by
  rw [clientResult_bind, clientResult_write, clientState_write]

private theorem hb_clientState_alloc (w : ℕ) (s : Memory.State) (k : ℕ) :
    (Memory.spec w).clientState s (Memory.alloc k) =
      ⟨clear s.mem s.frontier k, s.frontier + k⟩ := rfl

/-! ### Input Encoding and Degree/Edge Counts -/

/-- Number of compatible right neighbors of left vertex `u` in `G`. -/
@[expose]
def hbDegL {n m : ℕ} (G : Fin n × Fin m → Bool) (u : Fin n) : ℕ :=
  (Finset.univ.filter fun b : Fin m => G (u, b) = true).card

/-- Total number of edges in the bipartite graph `G : Fin n × Fin m → Bool`. -/
@[expose]
def hbEdgeCard {n m : ℕ} (G : Fin n × Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin m => G e = true).card

theorem sum_hbDegL_eq_hbEdgeCard {n m : ℕ} (G : Fin n × Fin m → Bool) :
    (∑ u : Fin n, hbDegL G u) = hbEdgeCard G := by
  simp only [hbDegL, hbEdgeCard, Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem hbEdgeCard_le {n m : ℕ} (G : Fin n × Fin m → Bool) : hbEdgeCard G ≤ n * m := by
  calc hbEdgeCard G ≤ (Finset.univ : Finset (Fin n × Fin m)).card := Finset.card_filter_le _ _
    _ = n * m := by simp [Fintype.card_prod]

private theorem length_encodeBipartiteMatrix_hb {n m : ℕ} (G : Fin n × Fin m → Bool) :
    (encodeBipartiteMatrix G).length = n * m := by
  simp [encodeBipartiteMatrix, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem getElem_encodeBipartiteMatrix_hb {n m : ℕ} (G : Fin n × Fin m → Bool)
    (u : Fin n) (v : Fin m) :
    (encodeBipartiteMatrix G)[u.1 * m + v.1]'(by
      rw [length_encodeBipartiteMatrix_hb]
      exact Nat.mul_comm m u.1 ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.2 v.2) =
      if G (u, v) then 1 else 0 := by
  have hlen : ∀ x ∈ List.finRange n,
      ((List.finRange m).map fun w => if G (x, w) then 1 else 0).length = m := fun _ _ => by simp
  have hq := List.getElem?_flatMap_mul_add (List.finRange n)
    (fun x => (List.finRange m).map fun w => if G (x, w) then 1 else 0) m hlen
    (i := u.1) (j := v.1) (by simp [u.2]) v.2
  have hlt : u.1 * m + v.1 < (encodeBipartiteMatrix G).length := by
    rw [length_encodeBipartiteMatrix_hb]
    exact Nat.mul_comm m u.1 ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.2 v.2
  have h1 : (encodeBipartiteMatrix G)[u.1 * m + v.1]? = some (if G (u, v) then 1 else 0) := by
    simpa [encodeBipartiteMatrix] using hq
  rw [List.getElem?_eq_getElem hlt] at h1
  exact Option.some.inj h1

theorem hbInit_frontier {n m : ℕ} (G : Fin n × Fin m → Bool) :
    (Memory.State.init (encodeBipartiteInput G)).frontier = hbBase n m := by
  simp only [Memory.State.init, encodeBipartiteInput, List.length_cons,
    length_encodeBipartiteMatrix_hb, hbBase_def]
  omega

theorem hbInit_mem_one {n m : ℕ} (G : Fin n × Fin m → Bool) :
    (Memory.State.init (encodeBipartiteInput G)).mem 1 = n := by
  simp [Memory.State.init, encodeBipartiteInput]

theorem hbInit_mem_two {n m : ℕ} (G : Fin n × Fin m → Bool) :
    (Memory.State.init (encodeBipartiteInput G)).mem 2 = m := by
  simp [Memory.State.init, encodeBipartiteInput]

theorem hbInit_mem_edge {n m : ℕ} (G : Fin n × Fin m → Bool) (u : Fin n) (v : Fin m) :
    (Memory.State.init (encodeBipartiteInput G)).mem (3 + u.1 * m + v.1) =
      if G (u, v) then 1 else 0 := by
  have hlt : u.1 * m + v.1 < (encodeBipartiteMatrix G).length := by
    rw [length_encodeBipartiteMatrix_hb]
    exact Nat.mul_comm m u.1 ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.2 v.2
  change (if 3 + u.1 * m + v.1 = 0 then (encodeBipartiteInput G).length
    else (encodeBipartiteInput G).getD (3 + u.1 * m + v.1 - 1) 0) = _
  rw [ite_eq_right (by omega), show 3 + u.1 * m + v.1 - 1 = (u.1 * m + v.1) + 2 by omega]
  change (encodeBipartiteMatrix G).getD (u.1 * m + v.1) 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact getElem_encodeBipartiteMatrix_hb G u v

theorem inputFits_encodeBipartiteInput_hb {n m w : ℕ} (G : Fin n × Fin m → Bool)
    (hw : Fits w (hbWorkspace n m)) : InputFits w (encodeBipartiteInput G) := by
  refine ⟨hw.of_le ?_, fun x hx => ?_⟩
  · simp only [encodeBipartiteInput, List.length_cons, length_encodeBipartiteMatrix_hb]
    hb_omega
  · simp only [encodeBipartiteInput, encodeBipartiteMatrix, List.mem_cons,
      List.mem_flatMap, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, _, _, rfl⟩
    · exact hw.of_le (by hb_omega)
    · exact hw.of_le (by hb_omega)
    · split_ifs <;> exact hw.of_le (by hb_omega)

/-! ### CSR Construction Specification -/

private theorem hbBuildRowInner_csr {n m u : ℕ} (hu : u < n) (G : Fin n × Fin m → Bool) :
    ∀ k v cnt (t0 : Memory.State),
      v + k ≤ m → cnt ≤ u * m + v →
      (∀ b : Fin m, t0.mem (3 + u * m + b.1) = if G (⟨u, hu⟩, b) then 1 else 0) →
      let prog := iterate hbBuildRowInner ((n, m), u) k (v, cnt)
      let res := (Memory.spec 0).clientResult t0 prog
      let t' := (Memory.spec 0).clientState t0 prog
      res.1 = v + k ∧
        res.2 = cnt + (Finset.univ.filter fun b : Fin m =>
          v ≤ b.1 ∧ b.1 < v + k ∧ G (⟨u, hu⟩, b) = true).card ∧
        (∀ a < hbAdjLBase n m, t'.mem a = t0.mem a) ∧
        (∀ j < cnt, t'.mem (hbAdjLBase n m + j) = t0.mem (hbAdjLBase n m + j)) ∧
        (∀ b : Fin m, v ≤ b.1 → b.1 < v + k →
          (G (⟨u, hu⟩, b) = true ↔
            ∃ j, cnt ≤ j ∧ j < res.2 ∧ t'.mem (hbAdjLBase n m + j) = b.1)) ∧
        (∀ j, cnt ≤ j → j < res.2 →
          ∃ b : Fin m, v ≤ b.1 ∧ b.1 < v + k ∧ G (⟨u, hu⟩, b) = true ∧
            t'.mem (hbAdjLBase n m + j) = b.1) ∧
        (∀ a, hbMatchLBase n m ≤ a → t'.mem a = t0.mem a) := by
  intro k
  induction k with
  | zero =>
    intro v cnt t0 _ _ _
    dsimp only
    rw [iterate, clientResult_pure, clientState_pure, Nat.add_zero]
    refine ⟨rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun b h1 h2 => by omega,
      fun j h1 h2 => by omega, fun _ _ => rfl⟩
    symm; simp only [Nat.add_eq_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ ⟨h1, h2, _⟩; omega
  | succ k ih =>
    intro v cnt t0 hvk hcnt ht0_g
    have hvm : v < m := by omega
    let bv : Fin m := ⟨v, hvm⟩
    have hlt_cell : 3 + u * m + v < hbAdjLBase n m := by
      have := hb_mul_add_lt hu hvm; hb_addr
    have hg : t0.mem (3 + u * m + v) = if G (⟨u, hu⟩, bv) then 1 else 0 := ht0_g bv
    have hlt_nm : cnt < n * m := by
      have := Nat.mul_le_mul_right m hu
      have := hb_mul_add_lt hu hvm
      omega
    dsimp only
    rw [iterate, clientResult_bind, clientState_bind]
    have hstep_r : ((Memory.spec 0).clientResult t0 (hbBuildRowInner (((n, m), u), (v, cnt)))) =
        (v + 1, if G (⟨u, hu⟩, bv) then cnt + 1 else cnt) := by
      rw [hbBuildRowInner_def]; dsimp only
      rw [clientResult_bind_read, hg]
      by_cases hG : G (⟨u, hu⟩, bv) = true
      · rw [ite_eq_left hG, ite_eq_right (by omega : ¬(1 = 0)),
          clientResult_bind_write, clientResult_pure]
        simp [hG]
      · rw [ite_eq_right hG, ite_eq_left (rfl : (0 : ℕ) = 0),
          clientResult_pure]
        simp [hG]
    let t1 := (Memory.spec 0).clientState t0 (hbBuildRowInner (((n, m), u), (v, cnt)))
    have ht1_lt : ∀ a < hbAdjLBase n m, t1.mem a = t0.mem a := by
      intro a ha
      dsimp only [t1]
      rw [hbBuildRowInner_def]; dsimp only
      rw [clientState_bind_read, hg]
      by_cases hG : G (⟨u, hu⟩, bv) = true
      · rw [ite_eq_left hG, ite_eq_right (by omega : ¬(1 = 0)),
          clientState_bind_write, clientState_pure]
        exact Function.update_of_ne (by omega) _ _
      · rw [ite_eq_right hG, ite_eq_left (rfl : (0 : ℕ) = 0),
          clientState_pure]
    have ht1_g : ∀ b : Fin m, t1.mem (3 + u * m + b.1) = if G (⟨u, hu⟩, b) then 1 else 0 := by
      intro b
      rw [ht1_lt _ (by have := hb_mul_add_lt hu b.isLt; hb_addr)]
      exact ht0_g b
    have ht1_ge : ∀ a, hbMatchLBase n m ≤ a → t1.mem a = t0.mem a := by
      intro a ha
      dsimp only [t1]
      rw [hbBuildRowInner_def]; dsimp only
      rw [clientState_bind_read, hg]
      by_cases hG : G (⟨u, hu⟩, bv) = true
      · rw [ite_eq_left hG, ite_eq_right (by omega : ¬(1 = 0)),
          clientState_bind_write, clientState_pure]
        exact Function.update_of_ne (by hb_omega) _ _
      · rw [ite_eq_right hG, ite_eq_left (rfl : (0 : ℕ) = 0),
          clientState_pure]
    have ht1_j : ∀ j < cnt, t1.mem (hbAdjLBase n m + j) = t0.mem (hbAdjLBase n m + j) := by
      intro j hj
      dsimp only [t1]
      rw [hbBuildRowInner_def]; dsimp only
      rw [clientState_bind_read, hg]
      by_cases hG : G (⟨u, hu⟩, bv) = true
      · rw [ite_eq_left hG, ite_eq_right (by omega : ¬(1 = 0)),
          clientState_bind_write, clientState_pure]
        exact Function.update_of_ne (by omega) _ _
      · rw [ite_eq_right hG, ite_eq_left (rfl : (0 : ℕ) = 0),
          clientState_pure]
    have ht1_cnt : G (⟨u, hu⟩, bv) = true → t1.mem (hbAdjLBase n m + cnt) = v := by
      intro hG
      dsimp only [t1]
      rw [hbBuildRowInner_def]; dsimp only
      rw [clientState_bind_read, hg, ite_eq_left hG,
        ite_eq_right (by omega : ¬(1 = 0)), clientState_bind_write, clientState_pure]
      exact Function.update_self _ _ _
    rw [hstep_r]
    have hcnt' : (if G (⟨u, hu⟩, bv) then cnt + 1 else cnt) ≤ u * m + (v + 1) := by
      split_ifs <;> omega
    have hih := ih (v + 1) (if G (⟨u, hu⟩, bv) then cnt + 1 else cnt) t1 (by omega) hcnt' ht1_g
    rcases hih with ⟨hr1, hr2, hlt_ih, hj_ih, hiff_ih, hback_ih, hge_ih⟩
    set cnt1 := if G (⟨u, hu⟩, bv) then cnt + 1 else cnt
    set prog1 := iterate hbBuildRowInner ((n, m), u) k (v + 1, cnt1)
    set res1 := (Memory.spec 0).clientResult t1 prog1
    set t2 := (Memory.spec 0).clientState t1 prog1
    have hcard_split :
        (Finset.univ.filter fun b : Fin m =>
          v ≤ b.1 ∧ b.1 < v + (k + 1) ∧ G (⟨u, hu⟩, b) = true).card =
        (if G (⟨u, hu⟩, bv) then 1 else 0) +
          (Finset.univ.filter fun b : Fin m =>
            v + 1 ≤ b.1 ∧ b.1 < v + 1 + k ∧ G (⟨u, hu⟩, b) = true).card := by
      have hunion : (Finset.univ.filter fun b : Fin m =>
          v ≤ b.1 ∧ b.1 < v + (k + 1) ∧ G (⟨u, hu⟩, b) = true) =
          (if G (⟨u, hu⟩, bv) then {bv} else ∅) ∪
          (Finset.univ.filter fun b : Fin m =>
            v + 1 ≤ b.1 ∧ b.1 < v + 1 + k ∧ G (⟨u, hu⟩, b) = true) := by
        ext b
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hGb : G (⟨u, hu⟩, bv) = true
        · simp only [hGb, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2, h3⟩
            by_cases hbv : b = bv
            · exact Or.inl hbv
            · have hb_ne : b.1 ≠ v := fun h => hbv (Fin.ext h)
              exact Or.inr ⟨by omega, by omega, h3⟩
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · exact ⟨by dsimp [bv]; omega, by dsimp [bv]; omega, hGb⟩
            · exact ⟨by omega, by omega, h3⟩
        · have hGb' : G (⟨u, hu⟩, bv) = false := Bool.eq_false_iff.mpr hGb
          simp only [hGb', Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_or]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hne : b.1 ≠ v := by
              intro heq
              have hbeq : b = bv := Fin.ext heq
              rw [hbeq, hGb'] at h3; cases h3
            exact ⟨by omega, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨by omega, by omega, h3⟩
      rw [hunion, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro b hb1 hb2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb2
        split_ifs at hb1 with hGb
        · rw [Finset.mem_singleton] at hb1; subst hb1; dsimp [bv] at hb2; omega
        · simp at hb1
    refine ⟨by omega, ?_, fun a ha => (hlt_ih a ha).trans (ht1_lt a ha),
      fun j hj => ?_, fun b h1 h2 => ?_, fun j hj1 hj2 => ?_,
      fun a ha => (hge_ih a ha).trans (ht1_ge a ha)⟩
    · rw [hr2, hcard_split]
      dsimp only [cnt1]; split_ifs <;> omega
    · have hj1 : j < cnt1 := by dsimp only [cnt1]; split_ifs <;> omega
      exact (hj_ih j hj1).trans (ht1_j j hj)
    · by_cases hbv : b.1 = v
      · have hbeq : b = bv := Fin.ext hbv
        subst hbeq
        constructor
        · intro hGb
          refine ⟨cnt, le_rfl, ?_, ?_⟩
          · rw [hr2]; simp only [cnt1, hGb, ↓reduceIte]; omega
          · rw [hj_ih cnt (by simp only [cnt1, hGb, ↓reduceIte]; omega), ht1_cnt hGb]
        · rintro ⟨j, hj1, hj2, hmem⟩
          by_cases hjc : j = cnt
          · by_cases hGb : G (⟨u, hu⟩, bv) = true
            · exact hGb
            · have hGb' : cnt1 = cnt := by dsimp only [cnt1]; simp [hGb]
              rw [hGb'] at hback_ih
              obtain ⟨b', hb'1, _, _, hb'm⟩ := hback_ih cnt le_rfl (by omega)
              rw [hjc] at hmem
              dsimp [bv] at hmem
              omega
          · obtain ⟨b', hb'1, _, hGb', hb'm⟩ := hback_ih j (by
              have hjgt : cnt < j := Nat.lt_of_le_of_ne hj1 (Ne.symm hjc)
              dsimp only [cnt1]; split_ifs <;> omega) hj2
            dsimp [bv] at hmem
            omega
      · have hv1 : v + 1 ≤ b.1 := by omega
        have hlt1 : b.1 < v + 1 + k := by omega
        rw [hiff_ih b hv1 hlt1]
        constructor
        · rintro ⟨j, hj1, hj2, hmem⟩
          exact ⟨j, by dsimp only [cnt1] at hj1; split_ifs at hj1 <;> omega, hj2, hmem⟩
        · rintro ⟨j, hj1, hj2, hmem⟩
          by_cases hjc : j = cnt
          · by_cases hGb : G (⟨u, hu⟩, bv) = true
            · have heq := (hj_ih cnt (by simp only [cnt1, hGb, ↓reduceIte]; omega)).trans
                (ht1_cnt hGb)
              rw [hjc] at hmem
              omega
            · have hGb' : cnt1 = cnt := by dsimp only [cnt1]; simp [hGb]
              exact ⟨cnt, by omega, by omega, by rwa [← hjc]⟩
          · exact ⟨j, by dsimp only [cnt1]; split_ifs <;> omega, hj2, hmem⟩
    · by_cases hjc : j = cnt
      · by_cases hGb : G (⟨u, hu⟩, bv) = true
        · refine ⟨bv, by dsimp [bv]; omega, by dsimp [bv]; omega, hGb, ?_⟩
          rw [hjc, hj_ih cnt (by simp only [cnt1, hGb, ↓reduceIte]; omega), ht1_cnt hGb]
        · have hGb' : cnt1 = cnt := by dsimp only [cnt1]; simp [hGb]
          rw [hGb'] at hback_ih
          obtain ⟨b', hb'1, hb'2, hGb', hb'm⟩ := hback_ih cnt le_rfl (by omega)
          exact ⟨b', by omega, by omega, hGb', by rwa [hjc]⟩
      · obtain ⟨b', hb'1, hb'2, hGb', hb'm⟩ := hback_ih j (by
          have hjgt : cnt < j := Nat.lt_of_le_of_ne hj1 (Ne.symm hjc)
          dsimp only [cnt1]; split_ifs <;> omega) hj2
        exact ⟨b', by omega, by omega, hGb', hb'm⟩

private theorem hbBuildRowOuter_csr {n m : ℕ} (G : Fin n × Fin m → Bool) :
    ∀ k u cnt (t0 : Memory.State),
      ∀ (huk : u + k ≤ n), cnt ≤ u * m →
      (∀ u' : Fin n, ∀ b : Fin m,
        t0.mem (3 + u'.1 * m + b.1) = if G (u', b) then 1 else 0) →
      (∀ i < u, ∀ j, t0.mem (hbOffLBase n m + i) ≤ j →
        j < (if i + 1 < u then t0.mem (hbOffLBase n m + (i + 1)) else cnt) →
        t0.mem (hbAdjLBase n m + j) < m) →
      (∀ i (hi : i < u), ∀ b : Fin m, G (⟨i, by omega⟩, b) = true ↔
        ∃ j, t0.mem (hbOffLBase n m + i) ≤ j ∧
          j < (if i + 1 < u then t0.mem (hbOffLBase n m + (i + 1)) else cnt) ∧
          t0.mem (hbAdjLBase n m + j) = b.1) →
      (∀ i (hi : i < u),
        (if i + 1 < u then t0.mem (hbOffLBase n m + (i + 1)) else cnt) -
          t0.mem (hbOffLBase n m + i) = hbDegL G ⟨i, by omega⟩) →
      (∀ i < u, t0.mem (hbOffLBase n m + i) ≤ cnt) →
      let prog := iterate hbBuildRowOuter (n, m) k (u, cnt)
      let res := (Memory.spec 0).clientResult t0 prog
      let t' := (Memory.spec 0).clientState t0 prog
      res.1 = u + k ∧ res.2 ≤ (u + k) * m ∧ cnt ≤ res.2 ∧
        (∀ i (hi : i < u + k), ∀ b : Fin m, G (⟨i, by omega⟩, b) = true ↔
          ∃ j, t'.mem (hbOffLBase n m + i) ≤ j ∧
            j < (if i + 1 < u + k then t'.mem (hbOffLBase n m + (i + 1)) else res.2) ∧
            t'.mem (hbAdjLBase n m + j) = b.1) ∧
        (∀ i (hi : i < u + k),
          (if i + 1 < u + k then t'.mem (hbOffLBase n m + (i + 1)) else res.2) -
            t'.mem (hbOffLBase n m + i) = hbDegL G ⟨i, by omega⟩) ∧
        res.2 = cnt + ∑ p ∈ Finset.univ.filter (fun p : Fin n => u ≤ p.1 ∧ p.1 < u + k),
          hbDegL G p ∧
        (∀ a < hbOffLBase n m, t'.mem a = t0.mem a) ∧
        (∀ a, hbMatchLBase n m ≤ a → t'.mem a = t0.mem a) := by
  intro k
  induction k with
  | zero =>
    intro u cnt t0 huk hcnt _ _ hiff hdeg _
    dsimp only
    rw [iterate, clientResult_pure, clientState_pure]
    refine ⟨rfl, by simpa only [Nat.add_zero] using hcnt, le_rfl, ?_, ?_, ?_,
      fun _ _ => rfl, fun _ _ => rfl⟩
    · intro i hi b; simp only [Nat.add_zero] at hi ⊢; exact hiff i hi b
    · intro i hi; simp only [Nat.add_zero] at hi ⊢; exact hdeg i hi
    · symm; simp only [Nat.add_eq_left, Finset.sum_eq_zero_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro p ⟨h1, h2⟩; omega
  | succ k ih =>
    intro u cnt t0 huk hcnt ht0_g hadj hiff hdeg hoff_le
    have hun : u < n := by omega
    dsimp only
    rw [iterate, clientResult_bind, clientState_bind]
    let t_w : Memory.State := ⟨Function.update t0.mem (hbOffLBase n m + u) cnt, t0.frontier⟩
    have htw_g : ∀ b : Fin m, t_w.mem (3 + u * m + b.1) = if G (⟨u, hun⟩, b) then 1 else 0 := by
      intro b
      dsimp only [t_w]
      rw [Function.update_of_ne (by have := hb_mul_add_lt hun b.isLt; hb_addr)]
      exact ht0_g ⟨u, hun⟩ b
    have hinner := hbBuildRowInner_csr hun G m 0 cnt t_w (Nat.zero_add m).le (by omega) htw_g
    dsimp only at hinner
    rcases hinner with ⟨_, hcnt_end, hlt_adj, hj_in, hiff_in, hback_in, hge_ml⟩
    have houter_res : (Memory.spec 0).clientResult t0 (hbBuildRowOuter ((n, m), (u, cnt))) =
        (u + 1, ((Memory.spec 0).clientResult t_w
          (iterate hbBuildRowInner ((n, m), u) m (0, cnt))).2) := by
      rw [hbBuildRowOuter_def]; dsimp only
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind, clientResult_pure]
    have houter_st : (Memory.spec 0).clientState t0 (hbBuildRowOuter ((n, m), (u, cnt))) =
        (Memory.spec 0).clientState t_w (iterate hbBuildRowInner ((n, m), u) m (0, cnt)) := by
      rw [hbBuildRowOuter_def]; dsimp only
      rw [clientState_bind_read, clientState_bind_write, clientState_bind, clientState_pure]
    rw [houter_res, houter_st]
    set res_in := (Memory.spec 0).clientResult t_w (iterate hbBuildRowInner ((n, m), u) m (0, cnt))
    set t1 := (Memory.spec 0).clientState t_w (iterate hbBuildRowInner ((n, m), u) m (0, cnt))
    have hdeg_u : res_in.2 - cnt = hbDegL G ⟨u, hun⟩ := by
      rw [hcnt_end, Nat.add_sub_cancel_left]
      congr 1; ext b; simp
    have hcnt1_le : res_in.2 ≤ (u + 1) * m := by
      have hdm : hbDegL G ⟨u, hun⟩ ≤ m := by
        calc hbDegL G ⟨u, hun⟩ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := Fintype.card_fin m
      rw [Nat.add_mul, Nat.one_mul]; omega
    have ht1_g : ∀ u' : Fin n, ∀ b : Fin m,
        t1.mem (3 + u'.1 * m + b.1) = if G (u', b) then 1 else 0 := by
      intro u' b
      rw [hlt_adj _ (by have := hb_mul_add_lt u'.isLt b.isLt; hb_addr)]
      dsimp only [t_w]
      rw [Function.update_of_ne (by have := hb_mul_add_lt u'.isLt b.isLt; hb_addr)]
      exact ht0_g u' b
    have ht1_off : ∀ i < u + 1, t1.mem (hbOffLBase n m + i) =
        if i < u then t0.mem (hbOffLBase n m + i) else cnt := by
      intro i hi
      rw [hlt_adj _ (by hb_addr)]
      dsimp only [t_w]
      split_ifs with hiu
      · rw [Function.update_of_ne (by omega)]
      · have hieq : i = u := by omega
        rw [hieq, Function.update_self]
    have ht1_adj_old : ∀ j < cnt, t1.mem (hbAdjLBase n m + j) = t0.mem (hbAdjLBase n m + j) := by
      intro j hj
      rw [hj_in j hj]
      dsimp only [t_w]
      exact Function.update_of_ne (by hb_addr) _ _
    have ht1_adj_bnd : ∀ i < u + 1, ∀ j, t1.mem (hbOffLBase n m + i) ≤ j →
        j < (if i + 1 < u + 1 then t1.mem (hbOffLBase n m + (i + 1)) else res_in.2) →
        t1.mem (hbAdjLBase n m + j) < m := by
      intro i hi j hj1 hj2
      rw [ht1_off i hi] at hj1
      by_cases hiu : i < u
      · rw [ite_eq_left hiu] at hj1
        have hiu1 : i + 1 < u + 1 := by omega
        rw [ite_eq_left hiu1, ht1_off (i + 1) hiu1] at hj2
        have hjlt : j < cnt := by
          by_cases hiu_next : i + 1 < u
          · rw [ite_eq_left hiu_next] at hj2
            exact hj2.trans_le (hoff_le (i + 1) hiu_next)
          · rwa [ite_eq_right hiu_next] at hj2
        rw [ht1_adj_old j hjlt]
        exact hadj i hiu j hj1 hj2
      · have hieq : i = u := by omega
        rw [ite_eq_right hiu] at hj1
        rw [ite_eq_right (by omega : ¬(i + 1 < u + 1))] at hj2
        obtain ⟨b, _, _, _, hbm⟩ := hback_in j hj1 hj2
        rw [hbm]; exact b.isLt
    have ht1_iff : ∀ i (hi : i < u + 1), ∀ b : Fin m, G (⟨i, by omega⟩, b) = true ↔
        ∃ j, t1.mem (hbOffLBase n m + i) ≤ j ∧
          j < (if i + 1 < u + 1 then t1.mem (hbOffLBase n m + (i + 1)) else res_in.2) ∧
          t1.mem (hbAdjLBase n m + j) = b.1 := by
      intro i hi b
      by_cases hiu : i < u
      · rw [ht1_off i hi, ite_eq_left hiu]
        have hiu1 : i + 1 < u + 1 := by omega
        have hif_eq : (if i + 1 < u + 1 then t1.mem (hbOffLBase n m + (i + 1)) else res_in.2) =
            (if i + 1 < u then t0.mem (hbOffLBase n m + (i + 1)) else cnt) := by
          rw [ite_eq_left hiu1, ht1_off (i + 1) hiu1]
        rw [hif_eq, hiff i hiu b]
        constructor
        · rintro ⟨j, hj1, hj2, hjm⟩
          have hjcnt : j < cnt := by
            split_ifs at hj2 with h1
            · exact hj2.trans_le (hoff_le (i + 1) h1)
            · exact hj2
          exact ⟨j, hj1, hj2, (ht1_adj_old j hjcnt).trans hjm⟩
        · rintro ⟨j, hj1, hj2, hjm⟩
          have hjcnt : j < cnt := by
            split_ifs at hj2 with h1
            · exact hj2.trans_le (hoff_le (i + 1) h1)
            · exact hj2
          exact ⟨j, hj1, hj2, (ht1_adj_old j hjcnt).symm.trans hjm⟩
      · have hieq : i = u := by omega
        rw [ht1_off i hi, ite_eq_right hiu, ite_eq_right (by omega : ¬(i + 1 < u + 1))]
        rw [show (⟨i, by omega⟩ : Fin n) = ⟨u, hun⟩ from Fin.ext hieq]
        exact hiff_in b (Nat.zero_le _) (by simp)
    have ht1_deg : ∀ i (hi : i < u + 1),
        (if i + 1 < u + 1 then t1.mem (hbOffLBase n m + (i + 1)) else res_in.2) -
          t1.mem (hbOffLBase n m + i) = hbDegL G ⟨i, by omega⟩ := by
      intro i hi
      by_cases hiu : i < u
      · rw [ht1_off i hi, ite_eq_left hiu]
        have hiu1 : i + 1 < u + 1 := by omega
        have hif_eq : (if i + 1 < u + 1 then t1.mem (hbOffLBase n m + (i + 1)) else res_in.2) =
            (if i + 1 < u then t0.mem (hbOffLBase n m + (i + 1)) else cnt) := by
          rw [ite_eq_left hiu1, ht1_off (i + 1) hiu1]
        rw [hif_eq]
        exact hdeg i hiu
      · have hieq : i = u := by omega
        rw [ht1_off i hi, ite_eq_right hiu, ite_eq_right (by omega : ¬(i + 1 < u + 1))]
        rw [show (⟨i, by omega⟩ : Fin n) = ⟨u, hun⟩ from Fin.ext hieq]
        exact hdeg_u
    have ht1_off_le : ∀ i < u + 1, t1.mem (hbOffLBase n m + i) ≤ res_in.2 := by
      intro i hi
      rw [ht1_off i hi]
      split_ifs with hiu
      · exact (hoff_le i hiu).trans (by omega)
      · omega
    have hih := ih (u + 1) res_in.2 t1 (by omega) hcnt1_le ht1_g ht1_adj_bnd ht1_iff ht1_deg
      ht1_off_le
    rcases hih with ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
    refine ⟨by omega, ?_, by omega, ?_, ?_, ?_, fun a ha0 => ?_, fun a ha0 => ?_⟩
    · rwa [show u + (k + 1) = u + 1 + k by omega]
    · intro i hi b
      have hd' := hd i (by omega) b
      simpa only [show u + 1 + k = u + (k + 1) by omega] using hd'
    · intro i hi
      have he' := he i (by omega)
      simpa only [show u + 1 + k = u + (k + 1) by omega] using he'
    · rw [hf, hcnt_end]
      have hdeg_f : (Finset.univ.filter fun b : Fin m =>
          0 ≤ b.1 ∧ b.1 < 0 + m ∧ G (⟨u, hun⟩, b) = true).card = hbDegL G ⟨u, hun⟩ := by
        congr 1; ext b; simp
      rw [hdeg_f, Nat.add_assoc]
      congr 1
      have hdisj : (Finset.univ.filter fun p : Fin n => u ≤ p.1 ∧ p.1 < u + (k + 1)) =
          insert ⟨u, hun⟩ (Finset.univ.filter fun p : Fin n =>
            u + 1 ≤ p.1 ∧ p.1 < u + 1 + k) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hpu : p.1 = u
          · exact Or.inl (Fin.ext hpu)
          · exact Or.inr ⟨by omega, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨le_rfl, by dsimp only; omega⟩
          · exact ⟨by omega, by omega⟩
      have hnot : (⟨u, hun⟩ : Fin n) ∉ Finset.univ.filter
          (fun p : Fin n => u + 1 ≤ p.1 ∧ p.1 < u + 1 + k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hdisj, Finset.sum_insert hnot]
    · have ha_adj : a < hbAdjLBase n m := by simp only [hbOffLBase_def] at ha0; hb_addr
      exact (hg a ha0).trans ((hlt_adj a ha_adj).trans
        (Function.update_of_ne (by simp only [hbOffLBase_def] at ha0; hb_addr) _ _))
    · exact (hh a ha0).trans ((hge_ml a ha0).trans
        (Function.update_of_ne (by simp only [hbMatchLBase_def] at ha0; hb_addr) _ _))

/-! ### Graph Matching Invariant and König Certificate -/

/-- Bipartite matching extracted from the `matchL` array in Word-RAM state `t`. -/
@[expose]
def hbMemMatching (n m : ℕ) (t : Memory.State) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun e => t.mem (hbMatchLBase n m + e.1.val) = e.2.val

theorem hbMemMatching_def (n m : ℕ) (t : Memory.State) :
    hbMemMatching n m t =
      Finset.univ.filter fun e => t.mem (hbMatchLBase n m + e.1.val) = e.2.val :=
  rfl

/-- Graph-specific CSR and edge-validity invariant maintained throughout `hbMain`. -/
@[expose]
def HbGraphMatchingInv {n m : ℕ} (G : Fin n × Fin m → Bool) (t : Memory.State) : Prop :=
  (∀ u : Fin n, t.mem (hbOffLBase n m + u.val + 1) - t.mem (hbOffLBase n m + u.val) =
      hbDegL G u) ∧
    (∀ u : Fin n, ∀ b : Fin m,
      G (u, b) = true ↔ ∃ j, t.mem (hbOffLBase n m + u.val) ≤ j ∧
        j < t.mem (hbOffLBase n m + u.val + 1) ∧ t.mem (hbAdjLBase n m + j) = b.val) ∧
    (∀ p : Fin n, ∀ hml : t.mem (hbMatchLBase n m + p.val) < m,
      G (p, ⟨t.mem (hbMatchLBase n m + p.val), hml⟩) = true)

theorem HbGraphMatchingInv_def {n m : ℕ} (G : Fin n × Fin m → Bool) (t : Memory.State) :
    HbGraphMatchingInv G t ↔
      (∀ u : Fin n, t.mem (hbOffLBase n m + u.val + 1) - t.mem (hbOffLBase n m + u.val) =
        hbDegL G u) ∧
      (∀ u : Fin n, ∀ b : Fin m,
        G (u, b) = true ↔ ∃ j, t.mem (hbOffLBase n m + u.val) ≤ j ∧
          j < t.mem (hbOffLBase n m + u.val + 1) ∧ t.mem (hbAdjLBase n m + j) = b.val) ∧
      (∀ p : Fin n, ∀ hml : t.mem (hbMatchLBase n m + p.val) < m,
        G (p, ⟨t.mem (hbMatchLBase n m + p.val), hml⟩) = true) :=
  Iff.rfl

private theorem hbOffL_le_mul {n m dB : ℕ} {t : Memory.State} (hm : HbMatchExcept n m dB t) :
    ∀ k ≤ n, t.mem (hbOffLBase n m + k) ≤ n * m := by
  rw [HbMatchExcept_def] at hm
  rcases hm with ⟨hmono, hoff, _⟩
  have hdiff : ∀ d k, k + d = n → t.mem (hbOffLBase n m + k) ≤ n * m := by
    intro d
    induction d with
    | zero => intro k hk; rw [show k = n by omega]; exact hoff
    | succ d ih =>
      intro k hk
      have h1 := hmono k (by omega)
      have h2 := ih (k + 1) (by omega)
      rw [show hbOffLBase n m + (k + 1) = hbOffLBase n m + k + 1 by omega] at h2
      omega
  intro k hk
  exact hdiff (n - k) k (by omega)

private theorem hbGraphInv_of_eq_lt_visP {n m dB : ℕ} {G : Fin n × Fin m → Bool}
    {t t' : Memory.State} (hm : HbMatchExcept n m dB t)
    (hinv : HbGraphMatchingInv G t)
    (hpres : ∀ a < hbVisPBase n m, t'.mem a = t.mem a) :
    HbGraphMatchingInv G t' := by
  rw [HbGraphMatchingInv_def] at hinv ⊢
  rcases hinv with ⟨hdeg, hiff, hml⟩
  refine ⟨fun u => ?_, fun u b => ?_, fun p hlt => ?_⟩
  · rw [hpres _ (by have := u.isLt; hb_addr), hpres _ (by have := u.isLt; hb_addr)]
    exact hdeg u
  · rw [hpres _ (by have := u.isLt; hb_addr), hpres _ (by have := u.isLt; hb_addr)]
    have hstop_le : t.mem (hbOffLBase n m + u.1 + 1) ≤ n * m := by
      have := hbOffL_le_mul hm (u.1 + 1) u.isLt
      rwa [show hbOffLBase n m + (u.1 + 1) = hbOffLBase n m + u.1 + 1 by omega] at this
    rw [hiff u b]
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj2 => by
      have hj : j < n * m := hj2.trans_le hstop_le
      rw [hpres _ (by hb_addr)]
  · have hlt' : t.mem (hbMatchLBase n m + p.1) < m := by
      rwa [← hpres _ (by have := p.isLt; hb_addr)]
    have hG := hml p hlt'
    have heq : t'.mem (hbMatchLBase n m + p.1) = t.mem (hbMatchLBase n m + p.1) :=
      hpres _ (by have := p.isLt; hb_addr)
    rw [show (⟨t'.mem (hbMatchLBase n m + p.1), hlt⟩ : Fin m) =
      ⟨t.mem (hbMatchLBase n m + p.1), hlt'⟩ from Fin.ext heq]
    exact hG

theorem hbInit_graphSpec {n m : ℕ} (G : Fin n × Fin m → Bool) :
    let st := Memory.State.init (encodeBipartiteInput G)
    let prog := do
      let _ ← Memory.alloc (hbScratch n m)
      let csr ← iterate hbBuildRowOuter (n, m) n (0, 0)
      Memory.write (hbOffLBase n m + n) csr.2
      fillRange ((hbMatchLBase n m, m), n)
      fillRange ((hbMatchRBase n m, n), m)
      fillRange ((hbVisPBase n m, 0), n)
      fillRange ((hbPredPBase n m, n), n)
      fillRange ((hbVisBBase n m, 0), m)
    let t' := (Memory.spec 0).clientState st prog
    HbPhaseStateInv n m 0 t' ∧ hbMatchedL n m t' = 0 ∧
      HbGraphMatchingInv G t' ∧ (∀ a < hbBase n m, t'.mem a = st.mem a) := by
  have hfr := hbInit_frontier G
  obtain ⟨hpsi, hmat0, hpres_base⟩ := hbInit_phaseState (n := n) (m := m) hfr
  refine ⟨hpsi, hmat0, ?_, hpres_base⟩
  set st := Memory.State.init (encodeBipartiteInput G)
  rw [clientState_bind, hb_clientState_alloc]
  set s1 : Memory.State := ⟨clear st.mem st.frontier (hbScratch n m), st.frontier + hbScratch n m⟩
  have hs1_g : ∀ u' : Fin n, ∀ b : Fin m,
      s1.mem (3 + u'.1 * m + b.1) = if G (u', b) then 1 else 0 := fun u' b => by
    have hlt : 3 + u'.1 * m + b.1 < st.frontier := by
      rw [hfr]; have := hb_mul_add_lt u'.isLt b.isLt; hb_addr
    dsimp only [s1]
    rw [clear_of_not_owns fun hown => by
      have h1 := hown.1; dsimp only at h1; omega]
    exact hbInit_mem_edge G u' b
  have hcsr := hbBuildRowOuter_csr G n 0 0 s1 (Nat.zero_add n).le (Nat.zero_le _) hs1_g
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))
  dsimp only at hcsr
  rcases hcsr with ⟨_, hcsr_le, _, hiff_csr, hdeg_csr, _, _, _⟩
  rw [clientState_bind]
  set csr := (Memory.spec 0).clientResult s1 (iterate hbBuildRowOuter (n, m) n (0, 0))
  set s2 := (Memory.spec 0).clientState s1 (iterate hbBuildRowOuter (n, m) n (0, 0))
  rw [clientState_bind, clientState_write]
  set s3 : Memory.State := ⟨Function.update s2.mem (hbOffLBase n m + n) csr.2, s2.frontier⟩
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind]
  set s4 := (Memory.spec 0).clientState s3 (fillRange ((hbMatchLBase n m, m), n))
  set s5 := (Memory.spec 0).clientState s4 (fillRange ((hbMatchRBase n m, n), m))
  set s6 := (Memory.spec 0).clientState s5 (fillRange ((hbVisPBase n m, 0), n))
  set s7 := (Memory.spec 0).clientState s6 (fillRange ((hbPredPBase n m, n), n))
  set s8 := (Memory.spec 0).clientState s7 (fillRange ((hbVisBBase n m, 0), m))
  have hs4 := fillRange_spec (hbMatchLBase n m) m n s3
  have hs5 := fillRange_spec (hbMatchRBase n m) n m s4
  have hs6 := fillRange_spec (hbVisPBase n m) 0 n s5
  have hs7 := fillRange_spec (hbPredPBase n m) n n s6
  have hs8 := fillRange_spec (hbVisBBase n m) 0 m s7
  have hlt_ml : ∀ a < hbMatchLBase n m, s8.mem a = s3.mem a := fun a ha => by
    rw [hs8.2 a (Or.inl (by simp only [hbMatchLBase_def] at ha; hb_addr)),
      hs7.2 a (Or.inl (by simp only [hbMatchLBase_def] at ha; hb_addr)),
      hs6.2 a (Or.inl (by simp only [hbMatchLBase_def] at ha; hb_addr)),
      hs5.2 a (Or.inl (by simp only [hbMatchLBase_def] at ha; hb_addr)),
      hs4.2 a (Or.inl ha)]
  have hml_end : ∀ p < n, s8.mem (hbMatchLBase n m + p) = m := fun p hp => by
    rw [hs8.2 _ (Or.inl (by hb_addr)), hs7.2 _ (Or.inl (by hb_addr)),
      hs6.2 _ (Or.inl (by hb_addr)), hs5.2 _ (Or.inl (by hb_addr)), hs4.1 p hp]
  rw [HbGraphMatchingInv_def]
  refine ⟨fun u => ?_, fun u b => ?_, fun p hlt => ?_⟩
  · have hu1 : u.1 + 1 ≤ n := u.isLt
    rw [hlt_ml _ (by hb_addr), hlt_ml _ (by hb_addr)]
    dsimp only [s3]
    rw [Function.update_of_ne (by omega : hbOffLBase n m + u.1 ≠ hbOffLBase n m + n)]
    have hdeg_u := hdeg_csr u.1 (by omega)
    by_cases hun : u.1 + 1 < n
    · rw [Function.update_of_ne (by omega : hbOffLBase n m + u.1 + 1 ≠ hbOffLBase n m + n)]
      rw [ite_eq_left (by omega : u.1 + 1 < 0 + n)] at hdeg_u
      exact hdeg_u
    · have hueq : u.1 + 1 = n := by omega
      rw [show hbOffLBase n m + u.1 + 1 = hbOffLBase n m + n by omega, Function.update_self]
      rw [ite_eq_right (by omega : ¬(u.1 + 1 < 0 + n))] at hdeg_u
      exact hdeg_u
  · rw [hlt_ml _ (by hb_addr), hlt_ml _ (by hb_addr)]
    have hiff_u := hiff_csr u.1 (by omega) b
    have hstop_s8 : (if u.1 + 1 < 0 + n then s2.mem (hbOffLBase n m + (u.1 + 1)) else csr.2) =
        s3.mem (hbOffLBase n m + u.1 + 1) := by
      dsimp only [s3]
      by_cases hun : u.1 + 1 < n
      · rw [ite_eq_left (by omega : u.1 + 1 < 0 + n),
          show hbOffLBase n m + u.1 + 1 = hbOffLBase n m + (u.1 + 1) by omega,
          Function.update_of_ne (by omega : hbOffLBase n m + (u.1 + 1) ≠ hbOffLBase n m + n)]
      · have hueq : u.1 + 1 = n := by omega
        rw [ite_eq_right (by omega : ¬(u.1 + 1 < 0 + n)),
          show hbOffLBase n m + u.1 + 1 = hbOffLBase n m + n by omega, Function.update_self]
    have hoff_eq : s3.mem (hbOffLBase n m + u.1) = s2.mem (hbOffLBase n m + u.1) := by
      dsimp only [s3]; exact Function.update_of_ne (by have := u.isLt; omega) _ _
    rw [hiff_u, hoff_eq, hstop_s8]
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj2 => by
      have hj_nm : j < n * m := by
        refine hj2.trans_le ?_
        dsimp only [s3]
        by_cases hun : u.1 + 1 < n
        · rw [show hbOffLBase n m + u.1 + 1 = hbOffLBase n m + (u.1 + 1) by omega,
            Function.update_of_ne (by omega : hbOffLBase n m + (u.1 + 1) ≠ hbOffLBase n m + n)]
          have hps := hpsi
          rw [HbPhaseStateInv_def] at hps
          have hle_m := hbOffL_le_mul hps.1 (u.1 + 1) u.isLt
          rw [clientState_bind, hb_clientState_alloc, clientState_bind, clientState_bind,
            clientState_write, clientState_bind, clientState_bind, clientState_bind,
            clientState_bind] at hle_m
          have heq_m : s8.mem (hbOffLBase n m + (u.1 + 1)) =
              s2.mem (hbOffLBase n m + (u.1 + 1)) := by
            rw [hlt_ml _ (by have := u.isLt; hb_addr)]
            dsimp only [s3]
            exact Function.update_of_ne
              (by omega : hbOffLBase n m + (u.1 + 1) ≠ hbOffLBase n m + n) _ _
          change s8.mem (hbOffLBase n m + (u.1 + 1)) ≤ n * m at hle_m
          omega
        · rw [show hbOffLBase n m + u.1 + 1 = hbOffLBase n m + n by omega, Function.update_self]
          simpa only [Nat.zero_add] using hcsr_le
      rw [hlt_ml _ (by hb_addr)]
      dsimp only [s3]; rw [Function.update_of_ne (by hb_addr)]
  · exfalso; rw [hml_end p.1 p.isLt] at hlt; exact Nat.lt_irrefl _ hlt

theorem hbMemMatching_spec {n m : ℕ} {G : Fin n × Fin m → Bool} {t : Memory.State}
    (hm : HbMatchExcept n m m t) (hg : HbGraphMatchingInv G t) :
    IsMatching G (hbMemMatching n m t) ∧ (hbMemMatching n m t).card = hbMatchedL n m t := by
  rw [HbMatchExcept_def] at hm
  rw [HbGraphMatchingInv_def] at hg
  rcases hm with ⟨_, _, _, hml, hmr, hbij⟩
  rcases hg with ⟨_, _, hml_G⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro ⟨u, v⟩ he
    simp only [hbMemMatching_def, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hlt : t.mem (hbMatchLBase n m + u.1) < m := by rw [he]; exact v.isLt
    have hG := hml_G u hlt
    rw [show (⟨t.mem (hbMatchLBase n m + u.1), hlt⟩ : Fin m) = v from Fin.ext he] at hG
    exact hG
  · intro u v₁ v₂ h1 h2
    simp only [hbMemMatching_def, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Fin.ext (h1.symm.trans h2)
  · intro u₁ u₂ v h1 h2
    simp only [hbMemMatching_def, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have h1' := ((hbij u₁.1 u₁.isLt v.1 v.isLt).mp h1).1
    have h2' := ((hbij u₂.1 u₂.isLt v.1 v.isLt).mp h2).1
    exact Fin.ext (h1'.symm.trans h2')
  · rw [hbMemMatching_def, hbMatchedL_def]
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hfst => ?_)
      (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [he]; exact e.2.isLt
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      ext
      · exact congrArg Fin.val hfst
      · rw [← he₁, ← he₂, hfst]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p, ⟨t.mem (hbMatchLBase n m + p.1), hp⟩), by simp, rfl⟩

/-! ### Graph Invariant Preservation Under Augmentation and König Optimality -/

private theorem hbAugStep_pres_graph {n m phase qTail : ℕ} {G : Fin n × Fin m → Bool}
    {origT t : Memory.State} {st : ℕ × ℕ}
    (hinv : HbAugInv n m phase qTail origT st t)
    (hg_orig : HbGraphMatchingInv G origT)
    (hg_t : ∀ p : Fin n, ∀ hml : t.mem (hbMatchLBase n m + p.1) < m,
      G (p, ⟨t.mem (hbMatchLBase n m + p.1), hml⟩) = true)
    (hlt : st.1 < n)
    (hcur_edge : ∀ hcp : st.1 < n, ∃ hcb : st.2 < m, G (⟨st.1, hcp⟩, ⟨st.2, hcb⟩) = true) :
    let res := (Memory.spec 0).clientResult t (hbAugStep ((n, m), st))
    let t' := (Memory.spec 0).clientState t (hbAugStep ((n, m), st))
    (∀ p : Fin n, ∀ hml : t'.mem (hbMatchLBase n m + p.1) < m,
      G (p, ⟨t'.mem (hbMatchLBase n m + p.1), hml⟩) = true) ∧
      (∀ hnp : res.1 < n, ∃ hnb : res.2 < m, G (⟨res.1, hnp⟩, ⟨res.2, hnb⟩) = true) := by
  have hinv_c := hinv
  rw [HbAugInv_def] at hinv
  rcases hinv with ⟨hm_orig, hqi_orig, hpres_orig, _, hlt_case, _⟩
  rcases hlt_case hlt with ⟨hcb, _, ⟨curIdx, hcurIdx_lt, hcur_eq, hmatch_cur⟩, _⟩
  rw [HbQueueInv_def] at hqi_orig
  have hpred_case := hqi_orig.2.2.2.2.2.2 curIdx hcurIdx_lt
  dsimp only at hpred_case
  rw [hcur_eq] at hpred_case
  have hml_eq : t.mem (hbMatchLBase n m + st.1) = origT.mem (hbMatchLBase n m + st.1) := by
    have := hmatch_cur curIdx le_rfl; rwa [hcur_eq] at this
  have hpp_eq : t.mem (hbPredPBase n m + st.1) = origT.mem (hbPredPBase n m + st.1) :=
    hpres_orig _ (Or.inr (by hb_addr))
  have hres_eq : (Memory.spec 0).clientResult t (hbAugStep ((n, m), st)) =
      (origT.mem (hbPredPBase n m + st.1), origT.mem (hbMatchLBase n m + st.1)) := by
    rw [hbAugStep_def]; dsimp only
    rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_read, clientResult_pure]
    dsimp only
    rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr), hml_eq, hpp_eq]
  have hst_mem : ∀ p : Fin n, ((Memory.spec 0).clientState t (hbAugStep ((n, m), st))).mem
      (hbMatchLBase n m + p.1) =
      if p.1 = st.1 then st.2 else t.mem (hbMatchLBase n m + p.1) := by
    intro p
    rw [hbAugStep_def]; dsimp only
    rw [clientState_bind_read, clientState_bind_write, clientState_bind_write,
      clientState_bind_read, clientState_pure]
    dsimp only
    rw [Function.update_of_ne (by hb_addr)]
    by_cases hps : p.1 = st.1
    · rw [ite_eq_left hps, hps, Function.update_self]
    · rw [ite_eq_right hps, Function.update_of_ne (by omega)]
  refine ⟨fun p hml' => ?_, fun hnp => ?_⟩
  · generalize hval : ((Memory.spec 0).clientState t (hbAugStep ((n, m), st))).mem
      (hbMatchLBase n m + p.1) = v at hml' ⊢
    rw [hst_mem p] at hval
    subst hval
    split_ifs with hps
    · obtain ⟨_, hG⟩ := hcur_edge hlt
      have hp_eq : p = ⟨st.1, hlt⟩ := Fin.ext hps
      simpa only [hp_eq] using hG
    · rw [ite_eq_right hps] at hml'
      exact hg_t p hml'
  · generalize hrv : (Memory.spec 0).clientResult t (hbAugStep ((n, m), st)) = rv at hnp ⊢
    rw [hres_eq] at hrv
    subst hrv
    dsimp only at hnp ⊢
    rcases hpred_case with ⟨h1, _⟩ | ⟨_, hmb_lt, _, j, hj1, hj2, hadj⟩
    · exact absurd h1 hnp.ne
    · refine ⟨hmb_lt, ?_⟩
      rw [HbGraphMatchingInv_def] at hg_orig
      exact (hg_orig.2.1 ⟨origT.mem (hbPredPBase n m + st.1), hnp⟩
        ⟨origT.mem (hbMatchLBase n m + st.1), hmb_lt⟩).mpr ⟨j, hj1, hj2, hadj⟩

private theorem hbAugWhile_pres_graph {n m phase qTail : ℕ} {G : Fin n × Fin m → Bool}
    {origT : Memory.State} (hg_orig : HbGraphMatchingInv G origT) :
    ∀ fuel st (t : Memory.State),
      HbAugInv n m phase qTail origT st t →
      hbAugAgreeCard n m origT t ≤ fuel →
      (∀ p : Fin n, ∀ hml : t.mem (hbMatchLBase n m + p.1) < m,
        G (p, ⟨t.mem (hbMatchLBase n m + p.1), hml⟩) = true) →
      (∀ hcp : st.1 < n, ∃ hcb : st.2 < m, G (⟨st.1, hcp⟩, ⟨st.2, hcb⟩) = true) →
      let prog := boundedWhile (fun d st => st.1 < d.1) hbAugStep (n, m) fuel st
      let t' := (Memory.spec 0).clientState t prog
      HbGraphMatchingInv G t' := by
  intro fuel
  induction fuel with
  | zero =>
    intro st t hinv hle hg_t _
    have hagree_z : hbAugAgreeCard n m origT t = 0 := by omega
    have hnot_lt : ¬ st.1 < n := by
      intro hlt
      have hinv_c := hinv
      rw [HbAugInv_def] at hinv_c
      obtain ⟨_, _, ⟨idx, _, heq, hmatch⟩, _⟩ := hinv_c.2.2.2.2.1 hlt
      have hm_cur : t.mem (hbMatchLBase n m + st.1) = origT.mem (hbMatchLBase n m + st.1) := by
        have := hmatch idx le_rfl; rwa [heq] at this
      have hpos : 0 < hbAugAgreeCard n m origT t := Finset.card_pos.mpr ⟨⟨st.1, hlt⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm_cur⟩
      omega
    dsimp only [boundedWhile]
    rw [clientState_pure]
    have hinv_c := hinv
    rw [HbAugInv_def] at hinv_c
    have hst_n : st.1 = n := by have := hinv_c.2.2.2.1; omega
    obtain ⟨hm_t, _⟩ := hinv_c.2.2.2.2.2 hst_n
    rw [HbGraphMatchingInv_def] at hg_orig ⊢
    refine ⟨fun u => ?_, fun u b => ?_, hg_t⟩
    · rw [hinv_c.2.2.1 _ (Or.inl (by hb_addr)), hinv_c.2.2.1 _ (Or.inl (by hb_addr))]
      exact hg_orig.1 u
    · rw [hinv_c.2.2.1 _ (Or.inl (by hb_addr)), hinv_c.2.2.1 _ (Or.inl (by hb_addr))]
      have hstop_le : origT.mem (hbOffLBase n m + u.1 + 1) ≤ n * m := by
        have := hbOffL_le_mul hinv_c.1 (u.1 + 1) u.isLt
        rwa [show hbOffLBase n m + (u.1 + 1) = hbOffLBase n m + u.1 + 1 by omega] at this
      rw [hg_orig.2.1 u b]
      exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj2 => by
        rw [hinv_c.2.2.1 _ (Or.inl (by have := hj2.trans_le hstop_le; hb_addr))]
  | succ fuel ih =>
    intro st t hinv hle hg_t hcur
    dsimp only [boundedWhile]
    split_ifs with hg
    · rw [clientState_bind]
      obtain ⟨hinv1, _, _, hagree1⟩ := hbAugStep_pres hinv hg
      obtain ⟨hg_t1, hcur1⟩ := hbAugStep_pres_graph hinv hg_orig hg_t hg hcur
      exact ih _ _ hinv1 (by omega) hg_t1 hcur1
    · rw [clientState_pure]
      have hinv_c := hinv
      rw [HbAugInv_def] at hinv_c
      have hst_n : st.1 = n := by have := hinv_c.2.2.2.1; omega
      rw [HbGraphMatchingInv_def] at hg_orig ⊢
      refine ⟨fun u => ?_, fun u b => ?_, hg_t⟩
      · rw [hinv_c.2.2.1 _ (Or.inl (by hb_addr)), hinv_c.2.2.1 _ (Or.inl (by hb_addr))]
        exact hg_orig.1 u
      · rw [hinv_c.2.2.1 _ (Or.inl (by hb_addr)), hinv_c.2.2.1 _ (Or.inl (by hb_addr))]
        have hstop_le : origT.mem (hbOffLBase n m + u.1 + 1) ≤ n * m := by
          have := hbOffL_le_mul hinv_c.1 (u.1 + 1) u.isLt
          rwa [show hbOffLBase n m + (u.1 + 1) = hbOffLBase n m + u.1 + 1 by omega] at this
        rw [hg_orig.2.1 u b]
        exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj2 => by
          rw [hinv_c.2.2.1 _ (Or.inl (by have := hj2.trans_le hstop_le; hb_addr))]

private theorem hbNoAug_koenig {n m round : ℕ} {G : Fin n × Fin m → Bool}
    {t_seed bfsT : Memory.State} {bfsRes : (ℕ × ℕ) × (ℕ × ℕ)}
    (hpres_bfs : ∀ a < hbVisPBase n m, bfsT.mem a = t_seed.mem a)
    (hseeded : ∀ q < n, t_seed.mem (hbMatchLBase n m + q) = m →
      t_seed.mem (hbVisPBase n m + q) = round + 1)
    (hbfs_done : bfsRes.1.1 = bfsRes.1.2)
    (hbfs_inv : HbBfsLoopInv n m (round + 1) bfsRes bfsT)
    (hvp_bfs : ∀ q < n, t_seed.mem (hbVisPBase n m + q) = round + 1 →
      bfsT.mem (hbVisPBase n m + q) = round + 1)
    (hnot_aug : ¬ bfsRes.2.1 < m)
    (hg_bfs : HbGraphMatchingInv G bfsT) :
    let M := hbMemMatching n m bfsT
    ∃ cov : VertexCover (Fin n) (Fin m),
      IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size := by
  have hinv_c := hbfs_inv
  rw [HbBfsLoopInv_def] at hbfs_inv
  rcases hbfs_inv with ⟨_, hfb_le, _, _, _, hm_bfs, hqi_bfs, hadj_bfs, hvisB_matched,
    hvisB_visP, _, _, _⟩
  have hfb_eq : bfsRes.2.1 = m := by omega
  have hq_done : ∀ idx < bfsRes.1.2, ∀ j,
      bfsT.mem (hbOffLBase n m + bfsT.mem (hbQueueBase n m + idx)) ≤ j →
      j < bfsT.mem (hbOffLBase n m + bfsT.mem (hbQueueBase n m + idx) + 1) →
      bfsT.mem (hbVisBBase n m + bfsT.mem (hbAdjLBase n m + j)) = round + 1 :=
    hbfs_done ▸ hadj_bfs hfb_eq
  obtain ⟨hM_match, _⟩ := hbMemMatching_spec hm_bfs hg_bfs
  let cov : VertexCover (Fin n) (Fin m) :=
    ⟨Finset.univ.filter fun p : Fin n => bfsT.mem (hbVisPBase n m + p.1) ≠ round + 1,
     Finset.univ.filter fun b : Fin m => bfsT.mem (hbVisBBase n m + b.1) = round + 1⟩
  have hcov : IsVertexCover G cov := by
    intro p b hG
    by_cases hp : bfsT.mem (hbVisPBase n m + p.1) = round + 1
    · right
      simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and]
      have hqi_c := hqi_bfs
      rw [HbQueueInv_def] at hqi_c
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := hqi_c.2.2.2.2.2.1 p.1 p.isLt hp
      rw [HbGraphMatchingInv_def] at hg_bfs
      obtain ⟨j, hj1, hj2, hadj⟩ := (hg_bfs.2.1 p b).mp hG
      have hvb := hq_done idx hidx_lt j (by rwa [hidx_eq]) (by rwa [hidx_eq])
      rwa [hadj] at hvb
    · left; simpa [cov] using hp
  have hcard_eq : (hbMemMatching n m bfsT).card = cov.size := by
    have hsplit := (Finset.card_filter_add_card_filter_not
      (fun e : Fin n × Fin m => bfsT.mem (hbVisPBase n m + e.1.1) ≠ round + 1)
      (s := hbMemMatching n m bfsT)).symm
    have hL : (Finset.filter (fun e : Fin n × Fin m =>
        bfsT.mem (hbVisPBase n m + e.1.1) ≠ round + 1) (hbMemMatching n m bfsT)).card =
        cov.left.card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hfst => ?_)
        (fun p hp => ?_)
      · simp only [Finset.mem_filter, hbMemMatching_def, Finset.mem_univ, true_and] at he
        simpa [cov] using he.2
      · simp only [Finset.mem_filter, hbMemMatching_def, Finset.mem_univ, true_and] at he₁ he₂
        ext
        · exact congrArg Fin.val hfst
        · rw [← he₁.1, ← he₂.1, hfst]
      · simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hm_c := hm_bfs
        rw [HbMatchExcept_def] at hm_c
        have hle_m := hm_c.2.2.2.1 p.1 p.isLt
        have hlt_m : bfsT.mem (hbMatchLBase n m + p.1) < m := by
          by_contra hge
          have heq_m : t_seed.mem (hbMatchLBase n m + p.1) = m := by
            rw [← hpres_bfs _ (by have := p.isLt; hb_addr)]
            omega
          exact hp (hvp_bfs p.1 p.isLt (hseeded p.1 p.isLt heq_m))
        exact ⟨(p, ⟨bfsT.mem (hbMatchLBase n m + p.1), hlt_m⟩), by
          simp [hbMemMatching_def, hp], rfl⟩
    have hR : (Finset.filter (fun e : Fin n × Fin m =>
        ¬ bfsT.mem (hbVisPBase n m + e.1.1) ≠ round + 1) (hbMemMatching n m bfsT)).card =
        cov.right.card := by
      refine Finset.card_bij (fun e _ => e.2) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hsnd => ?_)
        (fun b hb => ?_)
      · simp only [Finset.mem_filter, hbMemMatching_def, Finset.mem_univ, true_and,
          not_not] at he
        simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and]
        have hG : G e = true := hM_match.1 e (by simpa [hbMemMatching_def] using he.1)
        have hqi_c := hqi_bfs
        rw [HbQueueInv_def] at hqi_c
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := hqi_c.2.2.2.2.2.1 e.1.1 e.1.isLt he.2
        rw [HbGraphMatchingInv_def] at hg_bfs
        obtain ⟨j, hj1, hj2, hadj⟩ := (hg_bfs.2.1 e.1 e.2).mp hG
        have hvb := hq_done idx hidx_lt j (by rwa [hidx_eq]) (by rwa [hidx_eq])
        rwa [hadj] at hvb
      · simp only [Finset.mem_filter, hbMemMatching_def, Finset.mem_univ, true_and] at he₁ he₂
        have hm_c := hm_bfs
        rw [HbMatchExcept_def] at hm_c
        have h1 := ((hm_c.2.2.2.2.2 e₁.1.1 e₁.1.isLt e₁.2.1 e₁.2.isLt).mp he₁.1).1
        have h2 := ((hm_c.2.2.2.2.2 e₂.1.1 e₂.1.isLt e₂.2.1 e₂.2.isLt).mp he₂.1).1
        ext
        · rw [hsnd] at h1; exact h1.symm.trans h2
        · exact congrArg Fin.val hsnd
      · simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hp_lt := hvisB_matched hfb_eq b.1 b.isLt hb
        have hp_vis := hvisB_visP b.1 b.isLt hb hp_lt
        have hm_c := hm_bfs
        rw [HbMatchExcept_def] at hm_c
        have hml_eq := (hm_c.2.2.2.2.2 _ hp_lt b.1 b.isLt).mpr ⟨rfl, b.isLt.ne⟩
        exact ⟨(⟨bfsT.mem (hbMatchRBase n m + b.1), hp_lt⟩, b), by
          simp [hbMemMatching_def, hml_eq, hp_vis], rfl⟩
    rw [hsplit, hL, hR]; rfl
  refine ⟨cov, ⟨hM_match, fun M' hM' => ?_⟩, ⟨hcov, fun C' hC' => ?_⟩, hcard_eq⟩
  · exact (card_le_size_of_matching_vertexCover hM' hcov).trans_eq hcard_eq.symm
  · exact hcard_eq.symm.trans_le (card_le_size_of_matching_vertexCover hM_match hC')

theorem hbPhaseStep_pres_graph {n m : ℕ} {G : Fin n × Fin m → Bool}
    {d_st : ℕ × (ℕ × ℕ)} {t : Memory.State}
    (hpsi : HbPhaseStateInv n m d_st.2.1 t) (hcard : d_st.2.2 = hbMatchedL n m t)
    (hg : HbGraphMatchingInv G t) :
    let res := (Memory.spec 0).clientResult t (hbPhaseStep ((n, m), d_st))
    let t' := (Memory.spec 0).clientState t (hbPhaseStep ((n, m), d_st))
    HbGraphMatchingInv G t' ∧
      (res.1 = 0 →
        let M := hbMemMatching n m t'
        ∃ cov : VertexCover (Fin n) (Fin m),
          IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ res.2.2 = M.card) := by
  have hpsi_c := hpsi
  rw [HbPhaseStateInv_def] at hpsi_c
  rw [hbPhaseStep_def]; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind, clientState_bind,
    clientResult_bind, clientState_bind]
  have hseed := hbSeedInit_bfsInv hpsi
  dsimp only at hseed
  revert hseed
  generalize (Memory.spec 0).clientResult t (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0)) =
    seedRes
  generalize (Memory.spec 0).clientState t (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0)) =
    seedT
  intro hseed
  rcases hseed with ⟨_, _, hbfs0, hseeded, hpres_seed⟩
  have hbfs := hbBfsWhile_pres (n + 1) ((0, seedRes.2), (m, n)) seedT hbfs0 (by omega)
  dsimp only at hbfs
  revert hbfs
  generalize (Memory.spec 0).clientResult seedT (boundedWhile (fun _ st => st.1.1 < st.1.2)
    hbBfsStep ((n, m), d_st.2.1 + 1) (n + 1) ((0, seedRes.2), (m, n))) = bfsRes
  generalize (Memory.spec 0).clientState seedT (boundedWhile (fun _ st => st.1.1 < st.1.2)
    hbBfsStep ((n, m), d_st.2.1 + 1) (n + 1) ((0, seedRes.2), (m, n))) = bfsT
  intro hbfs
  rcases hbfs with ⟨hbfs_done, hbfs_inv, hpres_bfs, hvp_bfs⟩
  have hg_bfs : HbGraphMatchingInv G bfsT :=
    hbGraphInv_of_eq_lt_visP hpsi_c.1 hg fun a ha => (hpres_bfs a ha).trans (hpres_seed a ha)
  have hbfs_inv_c := hbfs_inv
  rw [HbBfsLoopInv_def] at hbfs_inv_c
  split_ifs with haug
  · rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
    dsimp only
    have haugi := hbAugInit_inv hbfs_inv haug
    have hagree_le : hbAugAgreeCard n m bfsT bfsT ≤ n := by
      rw [hbAugAgreeCard_def]; exact (Finset.card_filter_le _ _).trans (by simp)
    have hcur_edge : ∀ hcp : bfsRes.2.2 < n,
        ∃ hcb : bfsRes.2.1 < m, G (⟨bfsRes.2.2, hcp⟩, ⟨bfsRes.2.1, hcb⟩) = true := fun hcp => by
      obtain ⟨_, j0, hj01, hj02, hadj0⟩ := hbfs_inv_c.2.2.2.2.2.2.2.2.2.2.1 haug
      have hg_bfs_c := hg_bfs
      rw [HbGraphMatchingInv_def] at hg_bfs_c
      exact ⟨haug, (hg_bfs_c.2.1 ⟨bfsRes.2.2, hcp⟩ ⟨bfsRes.2.1, haug⟩).mpr
        ⟨j0, hj01, hj02, hadj0⟩⟩
    have hg_bfs_c := hg_bfs
    rw [HbGraphMatchingInv_def] at hg_bfs_c
    refine ⟨hbAugWhile_pres_graph hg_bfs n (bfsRes.2.2, bfsRes.2.1) bfsT haugi hagree_le
      hg_bfs_c.2.2 hcur_edge, fun h0 => absurd h0 (by omega)⟩
  · rw [clientResult_pure, clientState_pure]
    dsimp only
    refine ⟨hg_bfs, fun _ => ?_⟩
    obtain ⟨cov, hM_max, hcov_min, hMC⟩ :=
      hbNoAug_koenig hpres_bfs hseeded hbfs_done hbfs_inv hvp_bfs haug hg_bfs
    obtain ⟨_, hcard_eq⟩ := hbMemMatching_spec hbfs_inv_c.2.2.2.2.2.1 hg_bfs
    have hmatched_eq : hbMatchedL n m bfsT = hbMatchedL n m t := by
      rw [hbMatchedL_def, hbMatchedL_def]
      congr 1; ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpres_bfs _ (by hb_addr), hpres_seed _ (by hb_addr)]
    exact ⟨cov, hM_max, hcov_min, hMC, by rw [hcard, ← hmatched_eq, hcard_eq]⟩

theorem hbMain_spec {n m : ℕ} (G : Fin n × Fin m → Bool) :
    let st := Memory.State.init (encodeBipartiteInput G)
    let st' := (Memory.spec 0).clientState st (hbMain (n, m))
    let res := (Memory.spec 0).clientResult st (hbMain (n, m))
    ∃ (M : Finset (Fin n × Fin m)) (cov : VertexCover (Fin n) (Fin m)),
      M = hbMemMatching n m st' ∧
      IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ res = M.card ∧
      (∀ u : Fin n, st'.mem (hbOffLBase n m + u.1 + 1) - st'.mem (hbOffLBase n m + u.1) =
        hbDegL G u) := by
  dsimp only
  rw [hbMain_def]; dsimp only
  have hinit := hbInit_graphSpec G
  dsimp only at hinit
  rcases hinit with ⟨hpsi0, hmat0, hg0, _⟩
  set s0 := (Memory.spec 0).clientState (Memory.State.init (encodeBipartiteInput G)) (do
    let _ ← Memory.alloc (hbScratch n m)
    let csr ← iterate hbBuildRowOuter (n, m) n (0, 0)
    Memory.write (hbOffLBase n m + n) csr.2
    fillRange ((hbMatchLBase n m, m), n)
    fillRange ((hbMatchRBase n m, n), m)
    fillRange ((hbVisPBase n m, 0), n)
    fillRange ((hbPredPBase n m, n), n)
    fillRange ((hbVisBBase n m, 0), m))
  have hs0_eq : (Memory.spec 0).clientState (Memory.State.init (encodeBipartiteInput G)) (do
      let _ ← Memory.alloc (hbScratch n m)
      let csr ← iterate hbBuildRowOuter (n, m) n (0, 0)
      Memory.write (hbOffLBase n m + n) csr.2
      fillRange ((hbMatchLBase n m, m), n)
      fillRange ((hbMatchRBase n m, n), m)
      fillRange ((hbVisPBase n m, 0), n)
      fillRange ((hbPredPBase n m, n), n)
      fillRange ((hbVisBBase n m, 0), m)
      let res ← boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) (n + 1) (1, (0, 0))
      pure res.2.2) =
      (Memory.spec 0).clientState s0
        (boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) (n + 1) (1, (0, 0))) := by
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_pure]
    dsimp only [s0]
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind]
  have hres0_eq : (Memory.spec 0).clientResult (Memory.State.init (encodeBipartiteInput G)) (do
      let _ ← Memory.alloc (hbScratch n m)
      let csr ← iterate hbBuildRowOuter (n, m) n (0, 0)
      Memory.write (hbOffLBase n m + n) csr.2
      fillRange ((hbMatchLBase n m, m), n)
      fillRange ((hbMatchRBase n m, n), m)
      fillRange ((hbVisPBase n m, 0), n)
      fillRange ((hbPredPBase n m, n), n)
      fillRange ((hbVisBBase n m, 0), m)
      let res ← boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) (n + 1) (1, (0, 0))
      pure res.2.2) =
      ((Memory.spec 0).clientResult s0
        (boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) (n + 1) (1, (0, 0)))).2.2 := by
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_pure]
    dsimp only [s0]
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind]
  have hloop : ∀ k st t,
      HbPhaseStateInv n m st.2.1 t →
      st.2.2 = hbMatchedL n m t →
      HbGraphMatchingInv G t →
      (st.1 = 0 → ∃ cov : VertexCover (Fin n) (Fin m),
        let M := hbMemMatching n m t
        IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ st.2.2 = M.card) →
      (st.1 = 0 ∨ n + 1 - st.2.2 ≤ k) →
      let prog := boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) k st
      let res := (Memory.spec 0).clientResult t prog
      let t' := (Memory.spec 0).clientState t prog
      HbGraphMatchingInv G t' ∧
        ∃ cov : VertexCover (Fin n) (Fin m),
          let M := hbMemMatching n m t'
          IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ res.2.2 = M.card := by
    intro k
    induction k with
    | zero =>
      intro st t hpsi hcard hg hdone hterm
      have hle_n : st.2.2 ≤ n := hcard ▸ hbMatchedL_le n m t
      have h0 : st.1 = 0 := by
        rcases hterm with h | h
        · exact h
        · omega
      dsimp only [boundedWhile]
      rw [clientResult_pure, clientState_pure]
      exact ⟨hg, hdone h0⟩
    | succ k ih =>
      intro st t hpsi hcard hg hdone hterm
      dsimp only [boundedWhile]
      split_ifs with hne
      · rw [clientResult_bind, clientState_bind]
        have hstep_p := hbPhaseStep_pres hpsi hcard
        have hstep_g := hbPhaseStep_pres_graph hpsi hcard hg
        dsimp only at hstep_p hstep_g
        rcases hstep_p with ⟨_, hpsi', hcard', hcase, _⟩
        rcases hstep_g with ⟨hg', hdone'⟩
        refine ih _ _ hpsi' hcard' hg' hdone' ?_
        rcases hcase with h0 | ⟨h1, hinc, hlt_n, _⟩
        · exact Or.inl h0
        · right; omega
      · rw [clientResult_pure, clientState_pure]
        have h0 : st.1 = 0 := by omega
        exact ⟨hg, hdone h0⟩
  have hres := hloop (n + 1) (1, (0, 0)) s0 hpsi0 hmat0.symm hg0
    (fun h => absurd h (by omega)) (Or.inr (by omega))
  dsimp only at hres
  rcases hres with ⟨hg_end, cov, hM_max, hcov_min, hMC, hres_eq⟩
  rw [HbGraphMatchingInv_def] at hg_end
  refine ⟨hbMemMatching n m _, cov, ?_, hM_max, hcov_min, hMC, ?_, fun u => ?_⟩
  · rw [hs0_eq]
  · rw [hres0_eq, hres_eq]
  · rw [hs0_eq]; exact hg_end.1 u

end HospitalWordRAMSpec

end Papers.arxiv_2601_06737
