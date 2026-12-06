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

public import Papers.arxiv_2601_06737.DSaturProgram
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM O(n² + m) Realization of Algorithm 3 (DSatur)

Implements **Algorithm 3 (DSatur)** (`main.tex:365-393`) as a uniform exact-basis Word-RAM
program (`dsProg : Cslib.WordRAM.Program .exact R`) operating on `encodeSimpleGraphCSR G`
in `O(n² + m)` Word-RAM instructions (`steps + 1 ≤ C * (n ^ 2 + G.edgeFinset.card + 1)`),
computing `dsaturColoring G` pointwise at `gcColBase n (2 * G.edgeFinset.card) + v.val`.
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.WordRAM.EdmondsKarp (fillRange fillRange_spec memoryCost_fillRange_le)
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section DSaturWordRAM

local macro "ds_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [greedyColoringWordBound, gcWorkspace2, dsScratch, dsHasColBase,
    dsSatBase, gcUsedBase, gcColBase, gcAdjBase, gcOffBase] at *
  first | omega | nlinarith))

/-! ### Functional Agreement and `O(n² + m)` Instruction-Count Bound -/

private noncomputable def uncoloredList {n : ℕ} (col : Fin n → Option ℕ) : List (Fin n) :=
  (List.finRange n).filter fun u => decide (col u = none)

private theorem uncoloredList_nodup {n : ℕ} (col : Fin n → Option ℕ) :
    (uncoloredList col).Nodup :=
  (List.nodup_finRange n).filter _

private theorem mem_uncoloredList_iff {n : ℕ} (col : Fin n → Option ℕ) (u : Fin n) :
    u ∈ uncoloredList col ↔ col u = none := by
  simp [uncoloredList]

private theorem uncoloredList_update_some {n : ℕ} (col : Fin n → Option ℕ) (v : Fin n) (c : ℕ) :
    uncoloredList (Function.update col v (some c)) = (uncoloredList col).erase v := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      (l.filter fun u => decide (Function.update col v (some c) u = none)) =
        (l.filter fun u => decide (col u = none)).erase v := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.filter_cons]
      by_cases hxv : x = v
      · subst hxv
        simp only [Function.update_self, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hxc : col x = none
        · simp only [hxc, decide_true, ↓reduceIte, List.erase_cons_head]
          have hnot : x ∉ xs.filter (fun u => decide (col u = none)) := by
            simp [List.mem_filter, hl.1]
          rw [ih hl.2, List.erase_of_not_mem hnot]
        · simp only [hxc, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hnot : x ∉ xs.filter (fun u => decide (col u = none)) := by
            simp [List.mem_filter, hl.1]
          rw [ih hl.2, List.erase_of_not_mem hnot]
      · simp only [Function.update_of_ne hxv]
        by_cases hxc : col x = none
        · simp only [hxc, decide_true, ↓reduceIte, List.erase_cons, beq_iff_eq, hxv]
          rw [ih hl.2]
        · simp only [hxc, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih hl.2
  exact hgen (List.finRange n) (List.nodup_finRange n)

private theorem dsaturPick_append_singleton {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sat : Fin n → ℕ) (u : Fin n) :
    ∀ (b : Fin n) (us : List (Fin n)),
      dsaturPick G sat b (us ++ [u]) =
        if dsaturBetter G sat u (dsaturPick G sat b us) then u else dsaturPick G sat b us
  | _, [] => rfl
  | b, w :: ws => by
    simp only [List.cons_append, dsaturPick]
    by_cases h : dsaturBetter G sat w b
    · simp only [h, ↓reduceIte, dsaturPick_append_singleton G sat u w ws]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, dsaturPick_append_singleton G sat u b ws]

private theorem dsPick_spec {n m2 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Option ℕ) (sat : Fin n → ℕ) {t : Memory.State}
    (hoff : ∀ u ≤ n, t.mem (gcOffBase + u) = graphOffset G u)
    (hcol : ∀ w : Fin n, t.mem (gcColBase n m2 + w.val) = (col w).getD 0)
    (hcol_pos : ∀ w c, col w = some c → 1 ≤ c)
    (hsat : ∀ w : Fin n, col w = none → t.mem (dsSatBase n m2 + w.val) = sat w)
    (u₀ : Fin n) (us : List (Fin n)) (hu : uncoloredList col = u₀ :: us) :
    ((Memory.spec 0).clientResult t (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1 =
      (dsaturPick G sat u₀ us).val := by
  have hinv : ∀ k (hk : k ≤ n),
      let pref := ((List.finRange n).take k).filter fun u => decide (col u = none)
      let res := (Memory.spec 0).clientResult t
        (iterate dsPickStep (n, m2) k ((0, 0), (0, 0, 0)))
      res.1.1 = k ∧
        ((pref = [] ∧ res.1.2 = 0) ∨
          ∃ (a : Fin n) (as : List (Fin n)),
            pref = a :: as ∧ res.1.2 = 1 ∧
              res.2.1 = (dsaturPick G sat a as).val ∧
              res.2.2.1 = sat (dsaturPick G sat a as) ∧
              res.2.2.2 = G.degree (dsaturPick G sat a as)) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      simp only [iterate, clientResult_pure, List.take_zero, List.filter_nil]
      exact ⟨trivial, Or.inl ⟨trivial, trivial⟩⟩
    | succ k ih =>
      obtain ⟨hu_eq, hcase⟩ := ih (by omega)
      rw [iterate_add_ds _ _ k 1, clientResult_bind,
        clientState_iterate_eq_of _ _ (fun _ s => dsPickStep_state _ s)]
      dsimp only [iterate]
      rw [clientResult_bind, clientResult_pure]
      set p := (Memory.spec 0).clientResult t
        (iterate dsPickStep (n, m2) k ((0, 0), (0, 0, 0)))
      have hk_lt : k < (List.finRange n).length := by simpa using hk
      have htake : ((List.finRange n).take (k + 1)).filter (fun u => decide (col u = none)) =
          ((List.finRange n).take k).filter (fun u => decide (col u = none)) ++
            ([⟨k, hk⟩].filter fun u => decide (col u = none)) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]
        simp [List.filter_append]
      have hcu : t.mem (gcColBase n m2 + p.1.1) = (col ⟨k, hk⟩).getD 0 := by
        rw [hu_eq]; exact hcol ⟨k, hk⟩
      rw [dsPickStep_def]; dsimp only
      rw [clientResult_bind_read, hcu]
      cases hck : col ⟨k, hk⟩ with
      | some c =>
        have hc1 := hcol_pos ⟨k, hk⟩ c hck
        simp only [Option.getD_some, show ¬(c = 0) by omega, ↓reduceIte, clientResult_pure]
        rw [htake, show [⟨k, hk⟩].filter (fun u => decide (col u = none)) = [] by simp [hck],
          List.append_nil]
        exact ⟨by omega, hcase⟩
      | none =>
        have hsu : t.mem (dsSatBase n m2 + p.1.1) = sat ⟨k, hk⟩ := by
          rw [hu_eq]; exact hsat ⟨k, hk⟩ hck
        have hoff0 : t.mem (gcOffBase + p.1.1) = graphOffset G k := by
          rw [hu_eq]; exact hoff k (by omega)
        have hoff1 : t.mem (gcOffBase + p.1.1 + 1) = graphOffset G k + G.degree ⟨k, hk⟩ := by
          rw [hu_eq, show gcOffBase + k + 1 = gcOffBase + (k + 1) by omega,
            hoff (k + 1) hk, graphOffset_succ G hk]
        simp only [Option.getD_none, ↓reduceIte]
        rw [clientResult_bind_read, hsu, clientResult_bind_read, hoff0,
          clientResult_bind_read, hoff1, Nat.add_sub_cancel_left]
        have hfilt : [⟨k, hk⟩].filter (fun u => decide (col u = none)) = [⟨k, hk⟩] := by
          simp [hck]
        rcases hcase with ⟨hpref0, hf0⟩ | ⟨a, as, hpref, hf1, hbu, hbs, hbd⟩
        · have hcond : p.1.2 = 0 ∨ p.2.2.1 < sat ⟨k, hk⟩ ∨
              (p.2.2.1 = sat ⟨k, hk⟩ ∧ p.2.2.2 < G.degree ⟨k, hk⟩) := Or.inl hf0
          simp only [hcond, ↓reduceIte, clientResult_pure]
          refine ⟨by omega, Or.inr ⟨⟨k, hk⟩, [], by rw [htake, hpref0, hfilt]; rfl, trivial,
            ?_, rfl, rfl⟩⟩
          rw [dsaturPick_nil]; exact hu_eq
        · have hcond : (p.1.2 = 0 ∨ p.2.2.1 < sat ⟨k, hk⟩ ∨
              (p.2.2.1 = sat ⟨k, hk⟩ ∧ p.2.2.2 < G.degree ⟨k, hk⟩)) ↔
              dsaturBetter G sat ⟨k, hk⟩ (dsaturPick G sat a as) = true := by
            simp only [hf1, hbs, hbd, dsaturBetter_def, decide_eq_true_eq]
            omega
          by_cases hbet : dsaturBetter G sat ⟨k, hk⟩ (dsaturPick G sat a as) = true
          · have htc : p.1.2 = 0 ∨ p.2.2.1 < sat ⟨k, hk⟩ ∨
                (p.2.2.1 = sat ⟨k, hk⟩ ∧ p.2.2.2 < G.degree ⟨k, hk⟩) := hcond.mpr hbet
            simp only [htc, ↓reduceIte, clientResult_pure]
            refine ⟨by omega, Or.inr ⟨a, as ++ [⟨k, hk⟩], by rw [htake, hpref, hfilt]; rfl,
              trivial, ?_⟩⟩
            rw [dsaturPick_append_singleton, hbet]
            simp [hu_eq]
          · have htc : ¬(p.1.2 = 0 ∨ p.2.2.1 < sat ⟨k, hk⟩ ∨
                (p.2.2.1 = sat ⟨k, hk⟩ ∧ p.2.2.2 < G.degree ⟨k, hk⟩)) :=
              fun h => hbet (hcond.mp h)
            simp only [htc, ↓reduceIte, clientResult_pure]
            refine ⟨by omega, Or.inr ⟨a, as ++ [⟨k, hk⟩], by rw [htake, hpref, hfilt]; rfl,
              hf1, ?_⟩⟩
            rw [dsaturPick_append_singleton, ite_eq_right (fun h => absurd h hbet)]
            exact ⟨hbu, hbs, hbd⟩
  obtain ⟨_, hcase⟩ := hinv n le_rfl
  have hfull : ((List.finRange n).take n).filter (fun u => decide (col u = none)) = u₀ :: us := by
    rw [List.take_of_length_le (by simp)]; exact hu
  rw [hfull] at hcase
  rcases hcase with ⟨habs, _⟩ | ⟨a, as, heq, _, hbu, _⟩
  · cases habs
  · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    exact hbu

private theorem dsMark_spec {n m2 stamp : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm2 : 2 * G.edgeFinset.card ≤ m2) (v : Fin n) (col : Fin n → Option ℕ)
    {t : Memory.State}
    (hadj : ∀ j (hj : j < (graphAdjList G v).length),
      t.mem (gcAdjBase n + (graphOffset G v.val + j)) = ((graphAdjList G v)[j]'hj).val)
    (hcol : ∀ w : Fin n, t.mem (gcColBase n m2 + w.val) = (col w).getD 0)
    (hcol_le : ∀ w c, col w = some c → 1 ≤ c ∧ c ≤ n)
    (hused0 : ∀ c ≤ n, t.mem (gcUsedBase n m2 + c) < stamp) :
    let t' := (Memory.spec 0).clientState t
      (iterate gcMarkStep ((n, m2), stamp) (G.degree v) (graphOffset G v.val))
    (∀ c, 1 ≤ c → c ≤ n → (t'.mem (gcUsedBase n m2 + c) = stamp ↔ c ∈ neighborColors G col v)) ∧
    (∀ a, (a < gcUsedBase n m2 ∨ gcUsedBase n m2 + (n + 1) ≤ a) → t'.mem a = t.mem a) := by
  have hinv : ∀ k (hk : k ≤ G.degree v),
      let tk := (Memory.spec 0).clientState t
        (iterate gcMarkStep ((n, m2), stamp) k (graphOffset G v.val))
      ((Memory.spec 0).clientResult t
        (iterate gcMarkStep ((n, m2), stamp) k (graphOffset G v.val)) = graphOffset G v.val + k) ∧
      (∀ c, 1 ≤ c → c ≤ n →
        (tk.mem (gcUsedBase n m2 + c) = stamp ↔
          ∃ (j : ℕ) (hj : j < k), col ((graphAdjList G v)[j]'(by
            rw [length_graphAdjList]; exact hj.trans_le hk)) = some c)) ∧
      (∀ c ≤ n, tk.mem (gcUsedBase n m2 + c) ≤ stamp) ∧
      (∀ a, (a < gcUsedBase n m2 ∨ gcUsedBase n m2 + (n + 1) ≤ a) → tk.mem a = t.mem a) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only; simp only [iterate, clientResult_pure]
      refine ⟨rfl, fun c _ hc2 => ⟨fun h => by
        rw [clientState_pure] at h; have := hused0 c hc2; omega,
        fun ⟨j, hj, _⟩ => by omega⟩, fun c hc => (hused0 c hc).le, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨hres, hmem, hle, hpres⟩ := ih (by omega)
      rw [iterate_add_ds _ _ k 1, clientState_bind, clientResult_bind, hres]
      dsimp only [iterate]
      rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure]
      set tk := (Memory.spec 0).clientState t
        (iterate gcMarkStep ((n, m2), stamp) k (graphOffset G v.val))
      have hjk : k < (graphAdjList G v).length := by rw [length_graphAdjList]; omega
      set u := (graphAdjList G v)[k]'hjk
      have hlt_m2 : graphOffset G v.val + k < m2 := (graphOffset_add_lt G v hjk).trans_le hm2
      have hu_mem : tk.mem (gcAdjBase n + (graphOffset G v.val + k)) = u.val := by
        rw [hpres _ (Or.inl (by ds_omega))]; exact hadj k hjk
      have hcu_mem : tk.mem (gcColBase n m2 + u.val) = (col u).getD 0 := by
        rw [hpres _ (Or.inl (by ds_omega))]; exact hcol u
      have hcu_le : tk.mem
          (gcColBase n m2 + tk.mem (gcAdjBase n + (graphOffset G v.val + k))) ≤ n := by
        rw [hu_mem, hcu_mem]
        cases hcu : col u with
        | none => simp
        | some c => exact (hcol_le u c hcu).2
      refine ⟨by rw [clientResult_gcMarkStep]; omega,
        fun c hc1 hc2 => ?_, fun c hc => ?_, fun a ha => ?_⟩
      · rw [gcMarkStep_def]; dsimp only
        rw [clientState_bind_read, clientState_bind_read, hu_mem, hcu_mem]
        cases hcu : col u with
        | none =>
          simp only [Option.getD_none, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [clientState_pure, hmem c hc1 hc2]
          exact ⟨fun ⟨j, hj, hcj⟩ => ⟨j, by omega, hcj⟩, fun ⟨j, hj, hcj⟩ => by
            by_cases hjk' : j = k
            · subst hjk'; simp [u, hcu] at hcj
            · exact ⟨j, by omega, hcj⟩⟩
        | some cu =>
          have ⟨hcu1, hcu2⟩ := hcol_le u cu hcu
          simp only [Option.getD_some, ne_eq, show ¬(cu = 0) by omega,
            not_false_eq_true, ↓reduceIte]
          rw [clientState_bind_write, clientState_pure]; dsimp only
          by_cases heqc : c = cu
          · subst heqc; rw [Function.update_self]
            exact ⟨fun _ => ⟨k, by omega, by simp [u, hcu]⟩, fun _ => rfl⟩
          · rw [Function.update_of_ne (by ds_omega), hmem c hc1 hc2]
            exact ⟨fun ⟨j, hj, hcj⟩ => ⟨j, by omega, hcj⟩, fun ⟨j, hj, hcj⟩ => by
              by_cases hjk' : j = k
              · subst hjk'; simp only [u, hcu, Option.some.injEq] at hcj
                exact absurd hcj (Ne.symm heqc)
              · exact ⟨j, by omega, hcj⟩⟩
      · rw [gcMarkStep_def]; dsimp only
        rw [clientState_bind_read, clientState_bind_read, hu_mem, hcu_mem]
        split_ifs
        · rw [clientState_bind_write, clientState_pure]; dsimp only
          by_cases heq : gcUsedBase n m2 + c = gcUsedBase n m2 + (col u).getD 0
          · rw [heq, Function.update_self]
          · rw [Function.update_of_ne heq]; exact hle c hc
        · rw [clientState_pure]; exact hle c hc
      · rw [preservesAt_gcMarkStep _ tk ha hcu_le]; exact hpres a ha
  obtain ⟨_, hmem, _, hpres⟩ := hinv (G.degree v) le_rfl
  refine ⟨fun c hc1 hc2 => ?_, hpres⟩
  rw [hmem c hc1 hc2, mem_neighborColors_iff]
  constructor
  · rintro ⟨j, hj, hcolj⟩
    have hj' : j < (graphAdjList G v).length := by rw [length_graphAdjList]; exact hj
    exact ⟨(graphAdjList G v)[j]'hj', (mem_graphAdjList_iff G v _).mp (List.getElem_mem hj'), hcolj⟩
  · rintro ⟨u, huv, hcolu⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_graphAdjList_iff G v u).mpr huv)
    exact ⟨j, by rwa [← length_graphAdjList G v], hcolu⟩

private theorem dsMex_spec {n m2 stamp : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (col : Fin n → Option ℕ) {t : Memory.State}
    (hused : ∀ c, 1 ≤ c → c ≤ n →
      (t.mem (gcUsedBase n m2 + c) = stamp ↔ c ∈ neighborColors G col v)) :
    (Memory.spec 0).clientResult t
      (iterate gcMexStep ((n, m2), stamp) (G.degree v + 1) (1, 0)) =
      (mexPos (neighborColors G col v), mexPos (neighborColors G col v)) := by
  set ans := mexPos (neighborColors G col v)
  have h1 : 1 ≤ ans := one_le_mexPos _
  have hle_deg : ans ≤ G.degree v + 1 :=
    (mexPos_le_card_add_one _).trans
      (Nat.add_le_add_right (card_neighborColors_le_degree G col v) 1)
  have hlt_n : G.degree v < n := by simpa using G.degree_lt_card_verts v
  have hans_le_n : ans ≤ n := hle_deg.trans hlt_n
  have hphase1 : ∀ k ≤ ans - 1,
      (Memory.spec 0).clientResult t (iterate gcMexStep ((n, m2), stamp) k (1, 0)) =
        (1 + k, 0) := by
    intro k hk
    induction k with
    | zero => simp [iterate, clientResult_pure]
    | succ k ih =>
      rw [iterate_add_ds _ _ k 1, clientResult_bind, ih (by omega), clientState_iterate_eq_of _ _
        (fun _ s => gcMexStep_state _ s)]
      dsimp only [iterate]
      rw [clientResult_bind, clientResult_pure]
      have hc_lt : 1 + k < ans := by omega
      have hmem := (hused (1 + k) (by omega) (by omega)).mpr (mem_of_lt_mexPos (by omega) hc_lt)
      rw [gcMexStep_def]; dsimp only
      rw [clientResult_bind_read]
      simp only [↓reduceIte]
      rw [clientResult_bind_read]
      simp only [hmem, show 1 + k < n by omega, and_self, ↓reduceIte, clientResult_pure]
      rw [Nat.add_assoc]
  have hstep_stop : (Memory.spec 0).clientResult t (gcMexStep (((n, m2), stamp), (ans, 0))) =
      (ans, ans) := by
    rw [gcMexStep_def]; dsimp only
    rw [clientResult_bind_read]
    simp only [↓reduceIte]
    rw [clientResult_bind_read]
    split_ifs with hcond
    · exact absurd ((hused ans h1 hans_le_n).mp hcond.1) (mexPos_notMem _)
    · rw [clientResult_pure]
  rw [show G.degree v + 1 = (ans - 1) + (1 + (G.degree v + 1 - ans)) by omega,
    iterate_add_ds, clientResult_bind, hphase1 (ans - 1) le_rfl,
    clientState_iterate_eq_of _ _ (fun _ s => gcMexStep_state _ s),
    show 1 + (ans - 1) = ans by omega, iterate_add_ds, clientResult_bind]
  dsimp only [iterate]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure,
    gcMexStep_state, hstep_stop]
  induction (G.degree v + 1 - ans) with
  | zero => simp [iterate, clientResult_pure]
  | succ r ih =>
    rw [iterate_add_ds _ _ r 1, clientResult_bind, ih,
      clientState_iterate_eq_of _ _ (fun _ s => gcMexStep_state _ s)]
    dsimp only [iterate]
    rw [clientResult_bind, clientResult_pure]
    rw [gcMexStep_def]; dsimp only
    rw [clientResult_bind_read]
    split_ifs with hcond
    · have : 1 ≤ ans := h1; omega
    · rw [clientResult_pure]

private theorem dsHasCol_idx_lt {n : ℕ} (u : Fin n) {x : ℕ} (hx : x ≤ n) :
    u.val * (n + 1) + x < n * (n + 1) := by
  have := Nat.mul_le_mul_right (n + 1) u.isLt
  nlinarith

private theorem dsUpdateSat_spec {n m2 c : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm2 : 2 * G.edgeFinset.card ≤ m2) (v : Fin n) (col : Fin n → Option ℕ)
    (hv_none : col v = none) (hc1 : 1 ≤ c) (hc2 : c ≤ n) {t : Memory.State}
    (hadj : ∀ j (hj : j < (graphAdjList G v).length),
      t.mem (gcAdjBase n + (graphOffset G v.val + j)) = ((graphAdjList G v)[j]'hj).val)
    (hcol : ∀ w : Fin n, t.mem (gcColBase n m2 + w.val) = (Function.update col v (some c) w).getD 0)
    (hcol_pos : ∀ w x, Function.update col v (some c) w = some x → 1 ≤ x)
    (hsat : ∀ u : Fin n, Function.update col v (some c) u = none →
      t.mem (dsSatBase n m2 + u.val) = (neighborColors G col u).card)
    (hhas : ∀ u : Fin n, Function.update col v (some c) u = none →
      ∀ x, 1 ≤ x → x ≤ n →
        (t.mem (dsHasColBase n m2 + u.val * (n + 1) + x) = 0 ↔ x ∉ neighborColors G col u)) :
    let col' := Function.update col v (some c)
    let t' := (Memory.spec 0).clientState t
      (iterate dsUpdateSatStep ((n, m2), c) (G.degree v) (graphOffset G v.val))
    (∀ u : Fin n, col' u = none →
      t'.mem (dsSatBase n m2 + u.val) = (neighborColors G col' u).card) ∧
    (∀ u : Fin n, col' u = none → ∀ x, 1 ≤ x → x ≤ n →
      (t'.mem (dsHasColBase n m2 + u.val * (n + 1) + x) = 0 ↔ x ∉ neighborColors G col' u)) ∧
    (∀ a, (a < dsSatBase n m2 ∨ gcColBase n m2 + dsScratch n ≤ a) → t'.mem a = t.mem a) := by
  set col' := Function.update col v (some c)
  have hinv : ∀ k (hk : k ≤ G.degree v),
      let tk := (Memory.spec 0).clientState t
        (iterate dsUpdateSatStep ((n, m2), c) k (graphOffset G v.val))
      ((Memory.spec 0).clientResult t
        (iterate dsUpdateSatStep ((n, m2), c) k (graphOffset G v.val)) = graphOffset G v.val + k) ∧
      (∀ u : Fin n, col' u = none →
        let target := if (∃ j, ∃ (hj : j < k), (graphAdjList G v)[j]'(by
            rw [length_graphAdjList]; exact hj.trans_le hk) = u)
          then insert c (neighborColors G col u) else neighborColors G col u
        tk.mem (dsSatBase n m2 + u.val) = target.card ∧
        (∀ x, 1 ≤ x → x ≤ n →
          (tk.mem (dsHasColBase n m2 + u.val * (n + 1) + x) = 0 ↔ x ∉ target))) ∧
      (∀ a, (a < dsSatBase n m2 ∨ gcColBase n m2 + dsScratch n ≤ a) → tk.mem a = t.mem a) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only; simp only [iterate, clientResult_pure]
      refine ⟨rfl, fun u hu => ?_, fun _ _ => rfl⟩
      have hne : ¬(∃ (j : ℕ) (_ : j < 0), (graphAdjList G v)[j]'(by
          rw [length_graphAdjList]; omega) = u) := fun ⟨_, hj, _⟩ => by omega
      rw [ite_eq_right (fun h => absurd h hne)]
      exact ⟨hsat u hu, hhas u hu⟩
    | succ k ih =>
      obtain ⟨hres, hu_inv, hpres⟩ := ih (by omega)
      rw [iterate_add_ds _ _ k 1, clientState_bind, clientResult_bind, hres]
      dsimp only [iterate]
      rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure]
      set tk := (Memory.spec 0).clientState t
        (iterate dsUpdateSatStep ((n, m2), c) k (graphOffset G v.val))
      have hjk : k < (graphAdjList G v).length := by rw [length_graphAdjList]; omega
      set uk := (graphAdjList G v)[k]'hjk
      have hlt_m2 : graphOffset G v.val + k < m2 := (graphOffset_add_lt G v hjk).trans_le hm2
      have huk_mem : tk.mem (gcAdjBase n + (graphOffset G v.val + k)) = uk.val := by
        rw [hpres _ (Or.inl (by ds_omega))]; exact hadj k hjk
      have hcuk_mem : tk.mem (gcColBase n m2 + uk.val) = (col' uk).getD 0 := by
        rw [hpres _ (Or.inl (by ds_omega))]; exact hcol uk
      have hpres_step : ∀ a, (a < dsSatBase n m2 ∨ gcColBase n m2 + dsScratch n ≤ a) →
          ((Memory.spec 0).clientState tk
            (dsUpdateSatStep (((n, m2), c), graphOffset G v.val + k))).mem a = tk.mem a :=
        fun a ha => preservesAt_dsUpdateSatStep _ tk ha (by rw [huk_mem]; exact uk.isLt) hc2
      refine ⟨by rw [clientResult_dsUpdateSatStep]; omega, fun u hu => ?_, fun a ha => ?_⟩
      · have hnodup : ¬(∃ j, ∃ (hj : j < k), (graphAdjList G v)[j]'(by
            rw [length_graphAdjList]; exact hj.trans_le (by omega)) = uk) := by
          rintro ⟨j, hj, heq⟩
          have hj' : j < (graphAdjList G v).length := by rw [length_graphAdjList]; omega
          have := (List.nodup_iff_injective_getElem.mp (graphAdjList_nodup G v))
            (a₁ := ⟨j, hj'⟩) (a₂ := ⟨k, hjk⟩) heq
          simp only [Fin.mk.injEq] at this
          omega
        rw [dsUpdateSatStep_def]; dsimp only
        rw [clientState_bind_read, clientState_bind_read, huk_mem, hcuk_mem]
        cases hcuk : col' uk with
        | some cu =>
          have hcu1 := hcol_pos uk cu hcuk
          simp only [Option.getD_some, show ¬(cu = 0) by omega, ↓reduceIte]
          rw [clientState_pure]
          have hne_u : u ≠ uk := fun h => by subst h; rw [hu] at hcuk; cases hcuk
          have heq_ex : (∃ j, ∃ (_ : j < k + 1), (graphAdjList G v)[j]'(by
                rw [length_graphAdjList]; omega) = u) ↔
              (∃ j, ∃ (hj : j < k), (graphAdjList G v)[j]'(by
                rw [length_graphAdjList]; exact hj.trans_le (by omega)) = u) :=
            ⟨fun ⟨j, hj, heq⟩ => by
              by_cases hjk' : j = k
              · subst hjk'; exact absurd heq.symm hne_u
              · exact ⟨j, by omega, heq⟩,
             fun ⟨j, hj, heq⟩ => ⟨j, by omega, heq⟩⟩
          simp only [heq_ex]
          exact hu_inv u hu
        | none =>
          simp only [Option.getD_none, ↓reduceIte]
          rw [clientState_bind_read]
          by_cases hu_eq : u = uk
          · subst hu_eq
            have hhex : (∃ j, ∃ (_ : j < k + 1), (graphAdjList G v)[j]'(by
                rw [length_graphAdjList]; omega) = uk) := ⟨k, by omega, rfl⟩
            obtain ⟨hs_u, hh_u⟩ := by simpa [hnodup] using hu_inv uk hu
            have hh_c := hh_u c hc1 hc2
            simp only [hhex, ↓reduceIte]
            by_cases hseen : tk.mem (dsHasColBase n m2 + uk.val * (n + 1) + c) = 0
            · have hc_notMem : c ∉ neighborColors G col uk := hh_c.mp hseen
              have hcard_lt : (neighborColors G col uk).card < n :=
                (card_neighborColors_le_degree G col uk).trans_lt
                  (by simpa using G.degree_lt_card_verts uk)
              have hs0_lt : tk.mem (dsSatBase n m2 + uk.val) < n := by rw [hs_u]; exact hcard_lt
              have hlt_c := dsHasCol_idx_lt uk hc2
              simp only [hseen, ↓reduceIte]
              rw [clientState_bind_write, clientState_bind_read]
              dsimp only
              have hne_s : dsSatBase n m2 + uk.val ≠ dsHasColBase n m2 + uk.val * (n + 1) + c := by
                ds_omega
              have heq_s : Function.update tk.mem (dsHasColBase n m2 + uk.val * (n + 1) + c) 1
                  (dsSatBase n m2 + uk.val) = tk.mem (dsSatBase n m2 + uk.val) :=
                Function.update_of_ne hne_s 1 tk.mem
              simp only [heq_s, hs_u, hcard_lt, ↓reduceIte]
              rw [clientState_bind_write, clientState_pure]
              dsimp only
              refine ⟨by rw [Function.update_self, Finset.card_insert_of_notMem hc_notMem],
                fun x hx1 hx2 => ?_⟩
              have hlt_x := dsHasCol_idx_lt uk hx2
              rw [Function.update_of_ne (by ds_omega)]
              by_cases hxc : x = c
              · subst hxc; rw [Function.update_self]; simp
              · rw [Function.update_of_ne (by
                  intro h; apply hxc; omega), Finset.mem_insert, not_or]
                rw [hh_u x hx1 hx2]
                exact ⟨fun hx => ⟨hxc, hx⟩, fun ⟨_, hx⟩ => hx⟩
            · simp only [hseen, ↓reduceIte]
              rw [clientState_pure]
              have hc_mem : c ∈ neighborColors G col uk := by
                by_contra hnm; exact hseen (hh_c.mpr hnm)
              rw [Finset.insert_eq_of_mem hc_mem]
              exact ⟨hs_u, hh_u⟩
          · have heq_ex : (∃ j, ∃ (_ : j < k + 1), (graphAdjList G v)[j]'(by
                  rw [length_graphAdjList]; omega) = u) ↔
                (∃ j, ∃ (hj : j < k), (graphAdjList G v)[j]'(by
                  rw [length_graphAdjList]; exact hj.trans_le (by omega)) = u) :=
              ⟨fun ⟨j, hj, heq⟩ => by
                by_cases hjk' : j = k
                · subst hjk'; exact absurd heq.symm hu_eq
                · exact ⟨j, by omega, heq⟩,
               fun ⟨j, hj, heq⟩ => ⟨j, by omega, heq⟩⟩
            have hu_k := hu_inv u hu
            simp only [heq_ex]
            have hneq_has : ∀ x, x ≤ n → dsHasColBase n m2 + u.val * (n + 1) + x ≠
                dsHasColBase n m2 + uk.val * (n + 1) + c := fun x hx h => by
              have h1 : u.val * (n + 1) + x = uk.val * (n + 1) + c := by omega
              rcases lt_trichotomy u.val uk.val with hlt | heq | hgt
              · have := Nat.mul_le_mul_right (n + 1) (show u.val + 1 ≤ uk.val by omega); nlinarith
              · exact hu_eq (Fin.ext heq)
              · have := Nat.mul_le_mul_right (n + 1) (show uk.val + 1 ≤ u.val by omega); nlinarith
            have hlt_c := dsHasCol_idx_lt uk hc2
            by_cases hseen : tk.mem (dsHasColBase n m2 + uk.val * (n + 1) + c) = 0
            · simp only [hseen, ↓reduceIte]
              rw [clientState_bind_write, clientState_bind_read]
              dsimp only
              by_cases hs0 : Function.update tk.mem (dsHasColBase n m2 + uk.val * (n + 1) + c) 1
                  (dsSatBase n m2 + uk.val) < n
              · simp only [hs0, ↓reduceIte]
                rw [clientState_bind_write, clientState_pure]; dsimp only
                rw [Function.update_of_ne (by intro h; apply hu_eq; exact Fin.ext (by omega)),
                  Function.update_of_ne (by ds_omega)]
                refine ⟨hu_k.1, fun x hx1 hx2 => ?_⟩
                have hlt_x := dsHasCol_idx_lt u hx2
                rw [Function.update_of_ne (by ds_omega), Function.update_of_ne (hneq_has x hx2)]
                exact hu_k.2 x hx1 hx2
              · simp only [hs0, ↓reduceIte]
                rw [clientState_pure]; dsimp only
                refine ⟨by rw [Function.update_of_ne (by ds_omega)]; exact hu_k.1,
                  fun x hx1 hx2 => by
                    rw [Function.update_of_ne (hneq_has x hx2)]; exact hu_k.2 x hx1 hx2⟩
            · simp only [hseen, ↓reduceIte]; rw [clientState_pure]; exact hu_k
      · rw [hpres_step a ha, hpres a ha]
  obtain ⟨_, hmain, hpres⟩ := hinv (G.degree v) le_rfl
  refine ⟨fun u hu => ?_, fun u hu x hx1 hx2 => ?_, hpres⟩
  · have heq : (if ∃ j, ∃ (hj : j < G.degree v), (graphAdjList G v)[j]'(by
        rw [length_graphAdjList]; exact hj) = u
        then insert c (neighborColors G col u) else neighborColors G col u) =
        neighborColors G col' u := by
      have hadj_iff : (∃ j, ∃ (hj : j < G.degree v), (graphAdjList G v)[j]'(by
          rw [length_graphAdjList]; exact hj) = u) ↔ G.Adj v u := by
        rw [← mem_graphAdjList_iff G v u]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact List.getElem_mem _
        · intro hm
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
          exact ⟨j, by rwa [← length_graphAdjList G v], rfl⟩
      by_cases huv_adj : G.Adj v u
      · simp only [hadj_iff.mpr huv_adj, ↓reduceIte]
        ext y
        simp only [Finset.mem_insert, mem_neighborColors_iff]
        constructor
        · rintro (rfl | ⟨w, huw, hw⟩)
          · exact ⟨v, huv_adj.symm, Function.update_self v (some y) col⟩
          · by_cases hwv : w = v
            · subst hwv; rw [hv_none] at hw; cases hw
            · exact ⟨w, huw, by dsimp [col']; rw [Function.update_of_ne hwv]; exact hw⟩
        · rintro ⟨w, huw, hw⟩
          by_cases hwv : w = v
          · subst hwv; dsimp [col'] at hw; rw [Function.update_self] at hw
            exact Or.inl (Option.some.inj hw).symm
          · dsimp [col'] at hw; rw [Function.update_of_ne hwv] at hw
            exact Or.inr ⟨w, huw, hw⟩
      · simp only [hadj_iff.not.mpr huv_adj, ↓reduceIte]
        ext y
        simp only [mem_neighborColors_iff]
        constructor
        · rintro ⟨w, huw, hw⟩
          by_cases hwv : w = v
          · subst hwv; exact absurd huw.symm huv_adj
          · exact ⟨w, huw, by dsimp [col']; rw [Function.update_of_ne hwv]; exact hw⟩
        · rintro ⟨w, huw, hw⟩
          by_cases hwv : w = v
          · subst hwv; exact absurd huw.symm huv_adj
          · dsimp [col'] at hw; rw [Function.update_of_ne hwv] at hw
            exact ⟨w, huw, hw⟩
    rw [← heq]
    exact (hmain u hu).1
  · have hadj_iff : (∃ j, ∃ (hj : j < G.degree v), (graphAdjList G v)[j]'(by
        rw [length_graphAdjList]; exact hj) = u) ↔ G.Adj v u := by
      rw [← mem_graphAdjList_iff G v u]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact List.getElem_mem _
      · intro hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        exact ⟨j, by rwa [← length_graphAdjList G v], rfl⟩
    have heq : (if ∃ j, ∃ (hj : j < G.degree v), (graphAdjList G v)[j]'(by
        rw [length_graphAdjList]; exact hj) = u
        then insert c (neighborColors G col u) else neighborColors G col u) =
        neighborColors G col' u := by
      by_cases huv_adj : G.Adj v u
      · simp only [hadj_iff.mpr huv_adj, ↓reduceIte]
        ext y; simp only [Finset.mem_insert, mem_neighborColors_iff]
        constructor
        · rintro (rfl | ⟨w, huw, hw⟩)
          · exact ⟨v, huv_adj.symm, Function.update_self v (some y) col⟩
          · by_cases hwv : w = v
            · subst hwv; rw [hv_none] at hw; cases hw
            · exact ⟨w, huw, by dsimp [col']; rw [Function.update_of_ne hwv]; exact hw⟩
        · rintro ⟨w, huw, hw⟩
          by_cases hwv : w = v
          · subst hwv; dsimp [col'] at hw; rw [Function.update_self] at hw
            exact Or.inl (Option.some.inj hw).symm
          · dsimp [col'] at hw; rw [Function.update_of_ne hwv] at hw
            exact Or.inr ⟨w, huw, hw⟩
      · simp only [hadj_iff.not.mpr huv_adj, ↓reduceIte]
        ext y; simp only [mem_neighborColors_iff]
        constructor
        · rintro ⟨w, huw, hw⟩
          by_cases hwv : w = v
          · subst hwv; exact absurd huw.symm huv_adj
          · exact ⟨w, huw, by dsimp [col']; rw [Function.update_of_ne hwv]; exact hw⟩
        · rintro ⟨w, huw, hw⟩
          by_cases hwv : w = v
          · subst hwv; exact absurd huw.symm huv_adj
          · dsimp [col'] at hw; rw [Function.update_of_ne hwv] at hw
            exact ⟨w, huw, hw⟩
    rw [← heq]
    exact (hmain u hu).2 x hx1 hx2

private theorem dsRoundLoop_spec {n m2 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm2 : 2 * G.edgeFinset.card ≤ m2) :
    ∀ k i col satColors steps t,
      i + k = n →
      (uncoloredList col).length = k →
      (∀ u c, col u = some c → 1 ≤ c ∧ c ≤ n) →
      (∀ u, col u = none → satColors u = neighborColors G col u) →
      (∀ u ≤ n, t.mem (gcOffBase + u) = graphOffset G u) →
      (∀ u : Fin n, ∀ j (hj : j < (graphAdjList G u).length),
        t.mem (gcAdjBase n + (graphOffset G u.val + j)) = ((graphAdjList G u)[j]'hj).val) →
      (∀ w : Fin n, t.mem (gcColBase n m2 + w.val) = (col w).getD 0) →
      (∀ c ≤ n, t.mem (gcUsedBase n m2 + c) ≤ i) →
      (∀ u : Fin n, col u = none → t.mem (dsSatBase n m2 + u.val) = (satColors u).card) →
      (∀ u : Fin n, col u = none → ∀ x, 1 ≤ x → x ≤ n →
        (t.mem (dsHasColBase n m2 + u.val * (n + 1) + x) = 0 ↔ x ∉ satColors u)) →
      ∀ w : Fin n,
        ((Memory.spec 0).clientState t (iterate dsRoundStep (n, m2) k i)).mem
          (gcColBase n m2 + w.val) =
        (dsaturLoop G k (uncoloredList col) col satColors steps).coloring w := by
  intro k
  induction k with
  | zero =>
    intro i col satColors steps t _ hlen _ _ _ _ hcol_t _ _ _ w
    have hnil : uncoloredList col = [] := List.eq_nil_of_length_eq_zero hlen
    rw [iterate, clientState_pure, hnil, dsaturLoop_zero, hcol_t w]
  | succ k ih =>
    intro i col satColors steps t hik hlen hcol_le hsat_eq hoff_t hadj_t hcol_t hused_t
      hsat_t hhas_t w
    cases hu : uncoloredList col with
    | nil => simp [hu] at hlen
    | cons u₀ us =>
      set v := dsaturPick G (fun u => (satColors u).card) u₀ us
      have hv_mem : v ∈ u₀ :: us := dsaturPick_mem G (fun u => (satColors u).card) u₀ us
      have hv_none : col v = none := (mem_uncoloredList_iff col v).mp (hu ▸ hv_mem)
      set c_v := mexPos (neighborColors G col v)
      have hc_pos : 1 ≤ c_v := one_le_mexPos _
      have hc_le : c_v ≤ n :=
        ((mexPos_le_card_add_one _).trans (Nat.add_le_add_right
          (card_neighborColors_le_degree G col v) 1)).trans
            (by simpa using G.degree_lt_card_verts v)
      set col' := Function.update col v (some c_v)
      set rem := (u₀ :: us).erase v
      set satColors' := fun u =>
        if u ∈ rem ∧ G.Adj v u then insert c_v (satColors u) else satColors u
      have hrem_eq : uncoloredList col' = rem := by
        rw [uncoloredList_update_some, hu]
      have hrem_len : rem.length = k := by
        rw [show rem = (u₀ :: us).erase v from rfl, List.length_erase_of_mem hv_mem, ← hu, hlen]
        simp
      have hcol'_le : ∀ u c, col' u = some c → 1 ≤ c ∧ c ≤ n := fun u c h => by
        by_cases huv : u = v
        · subst huv; dsimp [col'] at h; rw [Function.update_self] at h
          obtain rfl := Option.some.inj h; exact ⟨hc_pos, hc_le⟩
        · dsimp [col'] at h; rw [Function.update_of_ne huv] at h; exact hcol_le u c h
      have hsat'_eq : ∀ u, col' u = none → satColors' u = neighborColors G col' u := fun u h => by
        have hu_rem : u ∈ rem := hrem_eq ▸ (mem_uncoloredList_iff col' u).mpr h
        have hu_orig : u ∈ u₀ :: us := (List.mem_of_mem_erase hu_rem)
        have hu_none : col u = none := (mem_uncoloredList_iff col u).mp (hu ▸ hu_orig)
        have hsu := hsat_eq u hu_none
        ext y
        by_cases hadj : G.Adj v u
        · simp only [satColors', hu_rem, hadj, and_self, ↓reduceIte, Finset.mem_insert, hsu,
            mem_neighborColors_iff]
          constructor
          · rintro (rfl | ⟨x, hux, hx⟩)
            · exact ⟨v, hadj.symm, Function.update_self v (some c_v) col⟩
            · by_cases hxv : x = v
              · subst hxv; rw [hv_none] at hx; cases hx
              · exact ⟨x, hux, by dsimp [col']; rw [Function.update_of_ne hxv]; exact hx⟩
          · rintro ⟨x, hux, hx⟩
            by_cases hxv : x = v
            · subst hxv; dsimp [col'] at hx; rw [Function.update_self] at hx
              exact Or.inl (Option.some.inj hx).symm
            · dsimp [col'] at hx; rw [Function.update_of_ne hxv] at hx
              exact Or.inr ⟨x, hux, hx⟩
        · simp only [satColors', hu_rem, hadj, and_false, ↓reduceIte, hsu, mem_neighborColors_iff]
          constructor
          · rintro ⟨x, hux, hx⟩
            by_cases hxv : x = v
            · subst hxv; exact absurd hux.symm hadj
            · exact ⟨x, hux, by dsimp [col']; rw [Function.update_of_ne hxv]; exact hx⟩
          · rintro ⟨x, hux, hx⟩
            by_cases hxv : x = v
            · subst hxv; exact absurd hux.symm hadj
            · dsimp [col'] at hx; rw [Function.update_of_ne hxv] at hx
              exact ⟨x, hux, hx⟩
      have hpick := dsPick_spec G col (fun u => (satColors u).card) hoff_t hcol_t
        (fun w c hw => (hcol_le w c hw).1)
        (fun w hw => by rw [hsat_t w hw]) u₀ us hu
      have hmark := dsMark_spec (stamp := i + 1) G hm2 v col (hadj_t v) hcol_t hcol_le
        (fun c hc => by have := hused_t c hc; omega)
      set t1 := (Memory.spec 0).clientState t
        (iterate gcMarkStep ((n, m2), i + 1) (G.degree v) (graphOffset G v.val))
      have hmex := dsMex_spec (stamp := i + 1) G v col hmark.1
      set t2 : Memory.State := ⟨Function.update t1.mem (gcColBase n m2 + v.val) c_v, t1.frontier⟩
      have ht2_adj : ∀ j (hj : j < (graphAdjList G v).length),
          t2.mem (gcAdjBase n + (graphOffset G v.val + j)) = ((graphAdjList G v)[j]'hj).val :=
        fun j hj => by
          have := (graphOffset_add_lt G v hj).trans_le hm2
          dsimp [t2]; rw [Function.update_of_ne (by ds_omega), hmark.2 _ (Or.inl (by ds_omega))]
          exact hadj_t v j hj
      have ht2_col : ∀ u : Fin n, t2.mem (gcColBase n m2 + u.val) = (col' u).getD 0 := fun u => by
        dsimp [t2]
        by_cases huv : u = v
        · subst huv; rw [Function.update_self]; simp [col']
        · rw [Function.update_of_ne (by intro h; apply huv; exact Fin.ext (by omega)),
            hmark.2 _ (Or.inl (by ds_omega)), hcol_t u]
          simp [col', Function.update_of_ne huv]
      have ht2_sat : ∀ u : Fin n, col' u = none →
          t2.mem (dsSatBase n m2 + u.val) = (neighborColors G col u).card := fun u hu' => by
        have hu_none : col u = none := by
          by_cases huv : u = v
          · subst huv; simp [col'] at hu'
          · simpa [col', Function.update_of_ne huv] using hu'
        dsimp [t2]
        rw [Function.update_of_ne (by ds_omega), hmark.2 _ (Or.inr (by ds_omega)),
          hsat_t u hu_none, hsat_eq u hu_none]
      have ht2_has : ∀ u : Fin n, col' u = none → ∀ x, 1 ≤ x → x ≤ n →
          (t2.mem (dsHasColBase n m2 + u.val * (n + 1) + x) = 0 ↔ x ∉ neighborColors G col u) :=
        fun u hu' x hx1 hx2 => by
          have hu_none : col u = none := by
            by_cases huv : u = v
            · subst huv; simp [col'] at hu'
            · simpa [col', Function.update_of_ne huv] using hu'
          have hlt_x := dsHasCol_idx_lt u hx2
          dsimp [t2]
          rw [Function.update_of_ne (by ds_omega), hmark.2 _ (Or.inr (by ds_omega)),
            hhas_t u hu_none x hx1 hx2, hsat_eq u hu_none]
      have hupd := dsUpdateSat_spec G hm2 v col hv_none hc_pos hc_le ht2_adj ht2_col
        (fun w x hx => (hcol'_le w x hx).1) ht2_sat ht2_has
      have hstep_eq : (Memory.spec 0).clientState t (dsRoundStep ((n, m2), i)) =
          (Memory.spec 0).clientState t2
            (iterate dsUpdateSatStep ((n, m2), c_v) (G.degree v) (graphOffset G v.val)) := by
        rw [dsRoundStep_def]; dsimp only
        rw [clientState_bind_read, clientState_bind,
          clientState_iterate_eq_of _ _ (fun _ s' => dsPickStep_state _ s'),
          hpick, clientState_bind_read, hoff_t _ (Nat.le_of_lt v.isLt),
          clientState_bind_read, show gcOffBase + v.val + 1 = gcOffBase + (v.val + 1) by omega,
          hoff_t _ (by have := v.isLt; omega), graphOffset_succ G v.isLt,
          Nat.add_sub_cancel_left, clientState_bind]
        rw [clientState_bind, clientState_iterate_eq_of _ _ (fun _ s' => gcMexStep_state _ s'),
          hmex, clientState_bind_write]
        simp only [Fin.eta]
        rw [clientState_bind, clientState_pure]
      rw [iterate, clientState_bind, clientResult_dsRoundStep]
      change ((Memory.spec 0).clientState ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i)))
          (iterate dsRoundStep (n, m2) k (i + 1))).mem (gcColBase n m2 + w.val) =
        (dsaturLoop G (k + 1) (u₀ :: us) col satColors steps).coloring w
      rw [dsaturLoop_succ_cons]; dsimp only
      change ((Memory.spec 0).clientState ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i)))
          (iterate dsRoundStep (n, m2) k (i + 1))).mem (gcColBase n m2 + w.val) =
        (dsaturLoop G k rem col' satColors' _).coloring w
      rw [← hrem_eq]
      refine ih (i + 1) col' satColors'
        (steps + ((u₀ :: us).length + G.degree v + c_v + G.degree v))
        ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i)))
        (by omega) (by rw [hrem_eq]; exact hrem_len) hcol'_le hsat'_eq ?_ ?_ ?_ ?_ ?_ ?_ w
      · intro u hu'
        rw [hstep_eq, hupd.2.2 _ (Or.inl (by ds_omega))]
        dsimp [t2]; rw [Function.update_of_ne (by ds_omega), hmark.2 _ (Or.inl (by ds_omega))]
        exact hoff_t u hu'
      · intro u j hj
        have := (graphOffset_add_lt G u hj).trans_le hm2
        rw [hstep_eq, hupd.2.2 _ (Or.inl (by ds_omega))]
        dsimp [t2]; rw [Function.update_of_ne (by ds_omega), hmark.2 _ (Or.inl (by ds_omega))]
        exact hadj_t u j hj
      · intro u
        rw [hstep_eq, hupd.2.2 _ (Or.inl (by ds_omega))]
        exact ht2_col u
      · intro c hc
        rw [hstep_eq, hupd.2.2 _ (Or.inl (by ds_omega))]
        dsimp [t2]; rw [Function.update_of_ne (by ds_omega)]
        by_cases hc1 : 1 ≤ c
        · by_cases hmem : c ∈ neighborColors G col v
          · rw [(hmark.1 c hc1 hc).mpr hmem]
          · have := hused_t c hc
            by_cases heqs : t1.mem (gcUsedBase n m2 + c) = i + 1
            · exact absurd ((hmark.1 c hc1 hc).mp heqs) hmem
            · have : t1.mem (gcUsedBase n m2 + c) ≤ i + 1 :=
                iterate_inv gcMarkStep ((n, m2), i + 1)
                  (fun _ s' => s'.mem (gcUsedBase n m2 + c) ≤ i + 1)
                  (fun idx s' hs' => by
                    rw [gcMarkStep_def]; dsimp only
                    rw [clientState_bind_read, clientState_bind_read]
                    split_ifs
                    · rw [clientState_bind_write, clientState_pure]; dsimp only
                      by_cases he : gcUsedBase n m2 + c = gcUsedBase n m2 +
                          s'.mem (gcColBase n m2 + s'.mem (gcAdjBase n + idx))
                      · rw [he, Function.update_self]
                      · rw [Function.update_of_ne he]; exact hs'
                    · exact hs')
                  (G.degree v) (graphOffset G v.val) t (by omega)
              omega
        · have hc0 : c = 0 := by omega
          subst hc0
          have h0 : t1.mem (gcUsedBase n m2 + 0) = t.mem (gcUsedBase n m2 + 0) :=
            iterate_inv gcMarkStep ((n, m2), i + 1)
              (fun _ s' => s'.mem (gcUsedBase n m2 + 0) = t.mem (gcUsedBase n m2 + 0))
              (fun idx s' hs' => by
                rw [gcMarkStep_def]; dsimp only; rw [clientState_bind_read, clientState_bind_read]
                split_ifs with hne
                · rw [clientState_bind_write, clientState_pure]
                  dsimp only at hne ⊢
                  rw [Function.update_of_ne (by omega)]
                  exact hs'
                · exact hs')
              (G.degree v) (graphOffset G v.val) t rfl
          rw [h0]; exact (hused_t 0 hc).trans (by omega)
      · intro u hu'; rw [hsat'_eq u hu', hstep_eq]; exact hupd.1 u hu'
      · intro u hu' x hx1 hx2; rw [hsat'_eq u hu', hstep_eq]; exact hupd.2.1 u hu' x hx1 hx2

theorem dsMain_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {st : Memory.State} (hfr : st.frontier = gcColBase n (2 * G.edgeFinset.card))
    (hoff : ∀ u ≤ n, st.mem (gcOffBase + u) = graphOffset G u)
    (hadj : ∀ u : Fin n, ∀ j (hj : j < (graphAdjList G u).length),
      st.mem (gcAdjBase n + (graphOffset G u.val + j)) = ((graphAdjList G u)[j]'hj).val) :
    ∀ w : Fin n, ((Memory.spec 0).clientState st (dsMain (n, 2 * G.edgeFinset.card))).mem
      (gcColBase n (2 * G.edgeFinset.card) + w.val) = dsaturColoring G w := by
  set m2 := 2 * G.edgeFinset.card
  rw [dsMain_def]
  dsimp only
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
    clientState_bind, clientState_bind, clientState_pure]
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (dsScratch n))
  have hf1 := fillRange_spec (gcColBase n m2) 0 n s1
  set s2 := (Memory.spec 0).clientState s1 (fillRange ((gcColBase n m2, 0), n))
  have hf2 := fillRange_spec (gcUsedBase n m2) 0 (n + 1) s2
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((gcUsedBase n m2, 0), n + 1))
  have hf3 := fillRange_spec (dsSatBase n m2) 0 n s3
  set s4 := (Memory.spec 0).clientState s3 (fillRange ((dsSatBase n m2, 0), n))
  have hf4 := fillRange_spec (dsHasColBase n m2) 0 (n * (n + 1)) s4
  set s5 := (Memory.spec 0).clientState s4 (fillRange ((dsHasColBase n m2, 0), n * (n + 1)))
  have hs1_pres : ∀ a < gcColBase n m2, s1.mem a = st.mem a := fun a ha => by
    dsimp only [s1]
    exact clear_of_not_owns fun hown => by have : st.frontier ≤ a := hown.1; omega
  have hs5_pres : ∀ a < gcColBase n m2, s5.mem a = st.mem a := fun a ha => by
    rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.2 _ (Or.inl (by ds_omega)),
      hf2.2 _ (Or.inl (by ds_omega)), hf1.2 _ (Or.inl (by ds_omega)), hs1_pres a ha]
  have hcol5 : ∀ u : Fin n, s5.mem (gcColBase n m2 + u.val) = 0 := fun u => by
    rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.2 _ (Or.inl (by ds_omega)),
      hf2.2 _ (Or.inl (by ds_omega)), hf1.1 u.val u.isLt]
  have hused5 : ∀ c ≤ n, s5.mem (gcUsedBase n m2 + c) ≤ 0 := fun c hc => by
    rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.2 _ (Or.inl (by ds_omega)), hf2.1 c (by omega)]
  have hsat5 : ∀ u : Fin n, s5.mem (dsSatBase n m2 + u.val) = 0 := fun u => by
    rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.1 u.val u.isLt]
  have hhas5 : ∀ u : Fin n, ∀ x, 1 ≤ x → x ≤ n →
      s5.mem (dsHasColBase n m2 + u.val * (n + 1) + x) = 0 := fun u x hx1 hx2 => by
    rw [Nat.add_assoc]
    exact hf4.1 (u.val * (n + 1) + x) (dsHasCol_idx_lt u hx2)
  have hres := dsRoundLoop_spec G (m2 := m2) le_rfl n 0 (fun _ => none) (fun _ => ∅) 0 s5
    (Nat.zero_add n) (by simp [uncoloredList]) (fun _ _ h => by cases h)
    (fun u _ => by ext x; simp [neighborColors_def])
    (fun u hu => by rw [hs5_pres _ (by ds_omega)]; exact hoff u hu)
    (fun u j hj => by
      rw [hs5_pres _ (by have := graphOffset_add_lt G u hj; ds_omega)]; exact hadj u j hj)
    (fun u => by simpa using hcol5 u) hused5
    (fun u _ => by simpa using hsat5 u)
    (fun u _ x hx1 hx2 => by simp [hhas5 u x hx1 hx2])
  intro w
  rw [hres w]
  simp [dsaturColoring_def, dsatur_def, uncoloredList]

private theorem memoryCost_read_bind_eq_ds {α : Type} (a : ℕ) (q : ℕ → Memory.Prog α)
    (s : Memory.State) :
    memoryCost (Memory.read a >>= q) s = 1 + memoryCost (q (s.mem a)) s := by
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]

private theorem memoryCost_dsPickStep_le (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ)))
    (s : Memory.State) :
    memoryCost (dsPickStep d) s ≤ 4 := by
  rw [dsPickStep_def]; dsimp only
  refine (memoryCost_read_bind_le (k := 3) fun _ _ =>
    memoryCost_ite_le
      (memoryCost_read_bind_le (k := 2) fun _ _ =>
        memoryCost_read_bind_le (k := 1) fun _ _ =>
          memoryCost_read_bind_le (k := 0) fun _ _ =>
            memoryCost_ite_le (by simp) (by simp))
      (by simp)).trans (by omega)

private theorem memoryCost_dsUpdateSatStep_le (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (dsUpdateSatStep d) s ≤ 6 := by
  rw [dsUpdateSatStep_def]
  refine (memoryCost_read_bind_le (k := 5) fun _ _ =>
    (memoryCost_read_bind_le (k := 4) fun _ _ =>
      memoryCost_ite_le
        ((memoryCost_read_bind_le (k := 3) fun _ _ =>
          memoryCost_ite_le
            (memoryCost_write_bind_le (k := 2) fun _ _ =>
              memoryCost_read_bind_le (k := 1) fun _ _ =>
                memoryCost_ite_le (memoryCost_write_bind_le (k := 0) fun _ _ => by simp) (by simp))
            (by simp)).trans (by omega))
        (by simp)).trans (by omega)).trans (by omega)

private theorem dsPick_found_zero {n m2 : ℕ} (s : Memory.State)
    (hex : ∃ u < n, s.mem (gcColBase n m2 + u) = 0) :
    let res := (Memory.spec 0).clientResult s (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))
    res.2.1 < n ∧ s.mem (gcColBase n m2 + res.2.1) = 0 := by
  have hinv : ∀ k (hk : k ≤ n),
      let res := (Memory.spec 0).clientResult s
        (iterate dsPickStep (n, m2) k ((0, 0), (0, 0, 0)))
      res.1.1 = k ∧
        ((res.1.2 = 0 → ∀ u < k, s.mem (gcColBase n m2 + u) ≠ 0) ∧
          (res.1.2 ≠ 0 → res.2.1 < n ∧ s.mem (gcColBase n m2 + res.2.1) = 0)) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only; simp only [iterate, clientResult_pure]
      exact ⟨trivial, fun _ _ hu => absurd hu (Nat.not_lt_zero _), fun h => absurd rfl h⟩
    | succ k ih =>
      obtain ⟨hu_eq, h0, h1⟩ := ih (by omega)
      rw [iterate_add_ds _ _ k 1, clientResult_bind,
        clientState_iterate_eq_of _ _ (fun _ s' => dsPickStep_state _ s')]
      dsimp only [iterate]; rw [clientResult_bind, clientResult_pure]
      set p := (Memory.spec 0).clientResult s
        (iterate dsPickStep (n, m2) k ((0, 0), (0, 0, 0)))
      rw [dsPickStep_def]; dsimp only; rw [hu_eq, clientResult_bind_read]
      split_ifs with hcz
      · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
        split_ifs with hcond <;> simp only [clientResult_pure]
        · refine ⟨trivial, fun h => absurd h (by decide), fun _ => ⟨by omega, hcz⟩⟩
        · have hnz : p.1.2 ≠ 0 := fun h => hcond (Or.inl h)
          exact ⟨trivial, fun h => absurd h hnz, fun _ => h1 hnz⟩
      · simp only [clientResult_pure]
        refine ⟨trivial, fun hf u hu => ?_, fun hf => h1 hf⟩
        by_cases huk : u = k
        · subst huk; exact hcz
        · exact h0 hf u (by omega)
  obtain ⟨_, h0, h1⟩ := hinv n le_rfl
  obtain ⟨u, hu, hzu⟩ := hex
  by_cases hf : ((Memory.spec 0).clientResult s
      (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).1.2 = 0
  · exact absurd hzu (h0 hf u hu)
  · exact h1 hf

private theorem gcMex_pos_ds {n m2 stamp : ℕ} :
    ∀ rem p t, 1 ≤ p.1 →
      (1 ≤ p.2 ∨ ∃ k < rem, t.mem (gcUsedBase n m2 + (p.1 + k)) ≠ stamp) →
      1 ≤ ((Memory.spec 0).clientResult t (iterate gcMexStep ((n, m2), stamp) rem p)).2
  | 0, p, _, _, hp2 => by
    rcases hp2 with h1 | ⟨k, hk, _⟩
    · exact h1
    · omega
  | rem + 1, p, t, hp1, hp2 => by
    rw [iterate, clientResult_bind, gcMexStep_state]
    refine gcMex_pos_ds rem _ t ?_ ?_
    · rw [gcMexStep_def]; dsimp only; rw [clientResult_bind_read]; split_ifs
      · rw [clientResult_bind_read]; split_ifs <;> simp only [clientResult_pure] <;> omega
      · simp only [clientResult_pure]; exact hp1
    · rw [gcMexStep_def]; dsimp only; rw [clientResult_bind_read]; split_ifs with hpz
      · rw [clientResult_bind_read]; split_ifs with hcond <;> simp only [clientResult_pure]
        · right
          rcases hp2 with h1 | ⟨k, hk, hne⟩
          · omega
          · have hk0 : k ≠ 0 := fun h => by subst h; exact hne hcond.1
            refine ⟨k - 1, by omega, ?_⟩
            rw [show p.1 + 1 + (k - 1) = p.1 + k by omega]; exact hne
        · left; exact hp1
      · simp only [clientResult_pure]
        left; exact Nat.pos_of_ne_zero hpz

private theorem gcMark_used_card_le {n m2 stamp : ℕ} (t : Memory.State)
    (hinit : ∀ c ≤ n, t.mem (gcUsedBase n m2 + c) < stamp) :
    ∀ k a, (Finset.univ.filter fun c : Fin (n + 1) =>
        ((Memory.spec 0).clientState t
          (iterate gcMarkStep ((n, m2), stamp) k a)).mem (gcUsedBase n m2 + c.val) = stamp).card ≤ k
  | 0, a => by
    rw [iterate, clientState_pure]
    have hempty : (Finset.univ.filter fun c : Fin (n + 1) =>
        t.mem (gcUsedBase n m2 + c.val) = stamp) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _ h; exact absurd h (Nat.ne_of_lt (hinit c.val (by omega)))
    rw [hempty, Finset.card_empty]
  | k + 1, a => by
    rw [iterate_add_ds _ _ k 1, clientState_bind]
    have h1_eq : ∀ b, iterate gcMarkStep ((n, m2), stamp) 1 b =
        gcMarkStep (((n, m2), stamp), b) := fun b => by
      rw [iterate, show iterate gcMarkStep ((n, m2), stamp) 0 = pure from rfl, bind_pure]
    simp only [h1_eq]
    set tk := (Memory.spec 0).clientState t (iterate gcMarkStep ((n, m2), stamp) k a)
    set b := (Memory.spec 0).clientResult t (iterate gcMarkStep ((n, m2), stamp) k a)
    have ih := gcMark_used_card_le t hinit k a
    rw [gcMarkStep_def]; dsimp only
    rw [clientState_bind_read, clientState_bind_read]
    split_ifs with hne
    · rw [clientState_bind_write, clientState_pure]; dsimp only
      set cu := tk.mem (gcColBase n m2 + tk.mem (gcAdjBase n + b))
      by_cases hcu : cu ≤ n
      · let cFin : Fin (n + 1) := ⟨cu, by omega⟩
        have hsub : (Finset.univ.filter fun c : Fin (n + 1) =>
              Function.update tk.mem (gcUsedBase n m2 + cu) stamp
                (gcUsedBase n m2 + c.val) = stamp) ⊆
            insert cFin (Finset.univ.filter fun c : Fin (n + 1) =>
              tk.mem (gcUsedBase n m2 + c.val) = stamp) := fun c hc => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hc ⊢
          by_cases hcc : c = cFin
          · exact Or.inl hcc
          · right
            have hne' : gcUsedBase n m2 + c.val ≠ gcUsedBase n m2 + cu := by
              intro h; apply hcc; apply Fin.ext; dsimp [cFin]; omega
            rwa [Function.update_of_ne hne'] at hc
        calc _ ≤ (insert cFin (Finset.univ.filter fun c : Fin (n + 1) =>
                tk.mem (gcUsedBase n m2 + c.val) = stamp)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun c : Fin (n + 1) =>
                tk.mem (gcUsedBase n m2 + c.val) = stamp).card + 1 := Finset.card_insert_le _ _
          _ ≤ k + 1 := Nat.add_le_add_right ih 1
      · have heq : (Finset.univ.filter fun c : Fin (n + 1) =>
            Function.update tk.mem (gcUsedBase n m2 + cu) stamp
              (gcUsedBase n m2 + c.val) = stamp) =
            Finset.univ.filter fun c : Fin (n + 1) =>
              tk.mem (gcUsedBase n m2 + c.val) = stamp := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Function.update_of_ne (by omega)]
        rw [heq]; exact ih.trans (Nat.le_succ k)
    · rw [clientState_pure]; exact ih.trans (Nat.le_succ k)

private theorem memoryCost_dsRoundLoop_le {n m2 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm2 : 2 * G.edgeFinset.card ≤ m2) :
    ∀ rem i (col : Fin n → Option ℕ) t,
      i + rem = n →
      (∀ u ≤ n, t.mem (gcOffBase + u) = graphOffset G u) →
      (∀ idx < m2, t.mem (gcAdjBase n + idx) < n) →
      (∀ w : Fin n, t.mem (gcColBase n m2 + w.val) = (col w).getD 0) →
      (∀ w c, col w = some c → 1 ≤ c ∧ c ≤ n) →
      (∀ c ≤ n, t.mem (gcUsedBase n m2 + c) ≤ i) →
      (Finset.univ.filter fun u : Fin n => col u = none).card = rem →
      memoryCost (iterate dsRoundStep (n, m2) rem i) t ≤
        (4 * n + 6) * rem +
          11 * ∑ u ∈ (Finset.univ.filter fun u : Fin n => col u = none), G.degree u := by
  intro rem
  induction rem with
  | zero => intro i col t _ _ _ _ _ _ _; simp [iterate]
  | succ rem ih =>
    intro i col t hik hoff_t hadj_t hcol_t hcol_le hused_t hcard
    have hne : (Finset.univ.filter fun u : Fin n => col u = none).Nonempty :=
      Finset.card_pos.mp (by rw [hcard]; omega)
    obtain ⟨u_wit, hu_wit⟩ := hne
    rw [Finset.mem_filter] at hu_wit
    have hpick_zero := dsPick_found_zero (m2 := m2) t
      ⟨u_wit.val, u_wit.isLt, by rw [hcol_t u_wit, hu_wit.2]; rfl⟩
    set v_raw := ((Memory.spec 0).clientResult t
      (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1
    set v : Fin n := ⟨v_raw, hpick_zero.1⟩
    have hv_none : col v = none := by
      have hz : t.mem (gcColBase n m2 + v.val) = 0 := hpick_zero.2
      rw [hcol_t v] at hz
      cases hcv : col v with
      | none => rfl
      | some c => have := (hcol_le v c hcv).1; simp [hcv] at hz; omega
    have hstart : t.mem (gcOffBase + v.val) = graphOffset G v.val := hoff_t _ (Nat.le_of_lt v.isLt)
    have hstop : t.mem (gcOffBase + v.val + 1) = graphOffset G v.val + G.degree v := by
      rw [show gcOffBase + v.val + 1 = gcOffBase + (v.val + 1) by omega,
        hoff_t _ (by have := v.isLt; omega), graphOffset_succ G v.isLt]
    have hstep_cost : memoryCost (dsRoundStep ((n, m2), i)) t ≤ 4 * n + 6 + 11 * G.degree v := by
      rw [dsRoundStep_def]; dsimp only
      rw [memoryCost_read_bind_eq_ds, memoryCost_bind',
        clientState_iterate_eq_of _ _ (fun _ s' => dsPickStep_state _ s')]
      change 1 + (memoryCost (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0))) t +
        memoryCost (do
          let start ← Memory.read (gcOffBase + v_raw)
          let stop ← Memory.read (gcOffBase + v_raw + 1)
          let _ ← iterate gcMarkStep ((n, m2), i + 1) (stop - start) start
          let mex ← iterate gcMexStep ((n, m2), i + 1) (stop - start + 1) (1, 0)
          Memory.write (gcColBase n m2 + v_raw) mex.2
          let _ ← iterate dsUpdateSatStep ((n, m2), mex.2) (stop - start) start
          pure (i + 1)) t) ≤ 4 * n + 6 + 11 * G.degree v
      rw [memoryCost_read_bind_eq_ds, hstart, memoryCost_read_bind_eq_ds, hstop,
        show graphOffset G v.val + G.degree v - graphOffset G v.val = G.degree v by omega]
      have hpick_cost : memoryCost (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0))) t ≤ 4 * n :=
        (memoryCost_iterate_le_of dsPickStep 4 (n, m2) (fun a s => memoryCost_dsPickStep_le _ s)
          n ((0, 0), (0, 0, 0)) t).trans (by omega)
      have htail_cost : memoryCost (do
          let _ ← iterate gcMarkStep ((n, m2), i + 1) (G.degree v) (graphOffset G v.val)
          let mex ← iterate gcMexStep ((n, m2), i + 1) (G.degree v + 1) (1, 0)
          Memory.write (gcColBase n m2 + v_raw) mex.2
          let _ ← iterate dsUpdateSatStep ((n, m2), mex.2) (G.degree v) (graphOffset G v.val)
          pure (i + 1)) t ≤ 3 * G.degree v + (2 * (G.degree v + 1) + (1 + 6 * G.degree v)) :=
        memoryCost_bind_le
          (memoryCost_iterate_le_of gcMarkStep 3 ((n, m2), i + 1)
            (fun a s => memoryCost_gcMarkStep_le _ s) _ _ _)
          fun _ _ => memoryCost_bind_le
            (memoryCost_iterate_le_of gcMexStep 2 ((n, m2), i + 1)
              (fun a s => memoryCost_gcMexStep_le _ s) _ _ _)
            fun _ _ => (memoryCost_write_bind_le fun _ _ =>
              memoryCost_bind_le
                (memoryCost_iterate_le_of dsUpdateSatStep 6 _
                  (fun a s => memoryCost_dsUpdateSatStep_le _ s) _ _ _)
                fun _ _ => le_of_eq (memoryCost_pure _ _)).trans (by omega)
      omega
    have hmono_t : ∀ u < n, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1) := fun u hu => by
      rw [hoff_t u (by omega), show gcOffBase + u + 1 = gcOffBase + (u + 1) by omega,
        hoff_t (u + 1) (by omega)]
      exact graphOffset_mono G (by omega)
    have hoff_n : t.mem (gcOffBase + n) ≤ m2 := by
      rw [hoff_t n le_rfl, graphOffset_n]; exact hm2
    have hstop_m2 : t.mem (gcOffBase + v.val + 1) ≤ m2 := by
      rw [show gcOffBase + v.val + 1 = gcOffBase + (v.val + 1) by omega]
      exact off_le_of_mono hmono_t hoff_n _ (by omega)
    have hcol_le_n : ∀ u < n, t.mem (gcColBase n m2 + u) ≤ n := fun u hu => by
      rw [hcol_t ⟨u, hu⟩]
      cases hcu : col ⟨u, hu⟩ with
      | none => simp
      | some c => exact (hcol_le ⟨u, hu⟩ c hcu).2
    have hpres_lt : ∀ a < gcColBase n m2,
        ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i))).mem a = t.mem a := fun a ha =>
      preservesAt_dsRoundStep ha hpick_zero.1 hmono_t hoff_n hadj_t hcol_le_n
    set t1 := (Memory.spec 0).clientState t
      (iterate gcMarkStep ((n, m2), i + 1) (G.degree v) (graphOffset G v.val))
    set c_v := ((Memory.spec 0).clientResult t1
      (iterate gcMexStep ((n, m2), i + 1) (G.degree v + 1) (1, 0))).2
    have hdeg_lt : G.degree v < n := by simpa using G.degree_lt_card_verts v
    have hc_pos : 1 ≤ c_v := by
      refine gcMex_pos_ds (G.degree v + 1) (1, 0) t1 le_rfl (Or.inr ?_)
      have hcard_le := gcMark_used_card_le (n := n) (m2 := m2) (stamp := i + 1) t
        (fun c hc => by have := hused_t c hc; omega) (G.degree v) (graphOffset G v.val)
      let rangeS := Finset.univ.filter fun c : Fin (n + 1) => 1 ≤ c.val ∧ c.val ≤ G.degree v + 1
      have hrcard : rangeS.card = G.degree v + 1 := by
        have hbij : rangeS.card = (Finset.Icc 1 (G.degree v + 1)).card :=
          Finset.card_bij (fun c _ => c.val)
            (fun c hc => by rw [Finset.mem_filter] at hc; exact Finset.mem_Icc.mpr hc.2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => by
              rw [Finset.mem_Icc] at hk
              exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
        rw [hbij, Nat.card_Icc]; omega
      have hex_not : ∃ c ∈ rangeS, t1.mem (gcUsedBase n m2 + c.val) ≠ i + 1 := by
        by_contra hall
        push Not at hall
        have hsub : rangeS ⊆ Finset.univ.filter fun c : Fin (n + 1) =>
            t1.mem (gcUsedBase n m2 + c.val) = i + 1 := fun c hc =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall c hc⟩
        have := (Finset.card_le_card hsub).trans hcard_le
        omega
      obtain ⟨c, hc_mem, hc_ne⟩ := hex_not
      rw [Finset.mem_filter] at hc_mem
      exact ⟨c.val - 1, by omega, by rw [show 1 + (c.val - 1) = c.val by omega]; exact hc_ne⟩
    have hc_le : c_v ≤ n := gcMex_snd_le_ds _ (1, 0) t1 (by omega) (by omega)
    set col' := Function.update col v (some c_v)
    have hmark := iterate_invariant_of gcMarkStep ((n, m2), i + 1)
      (fun r idx s' => idx + r ≤ t.mem (gcOffBase + v.val + 1) ∧
        (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) ∧
        (∀ w' < n, s'.mem (gcColBase n m2 + w') ≤ n) ∧
        (∀ w' : Fin n, s'.mem (gcColBase n m2 + w'.val) = (col w').getD 0) ∧
        (∀ c ≤ n, s'.mem (gcUsedBase n m2 + c) ≤ i + 1))
      (fun r idx s' ⟨hs', ha', hc', hcw', hu'⟩ => by
        have hidx_lt : idx < m2 := by omega
        have hu_lt := ha' idx hidx_lt
        rw [clientResult_gcMarkStep]
        refine ⟨by omega,
          fun idx' hidx' => by
            rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
            exact ha' idx' hidx',
          fun w' hw' => by
            rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
            exact hc' w' hw',
          fun w' => by
            rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
            exact hcw' w',
          fun c hc => by
            rw [gcMarkStep_def]; dsimp only
            rw [clientState_bind_read, clientState_bind_read]
            split_ifs
            · rw [clientState_bind_write, clientState_pure]; dsimp only
              by_cases he : gcUsedBase n m2 + c = gcUsedBase n m2 +
                  s'.mem (gcColBase n m2 + s'.mem (gcAdjBase n + idx))
              · rw [he, Function.update_self]
              · rw [Function.update_of_ne he]; exact hu' c hc
            · rw [clientState_pure]; exact hu' c hc⟩)
      (s := t) (n := G.degree v) (a := graphOffset G v.val)
      ⟨by omega, hadj_t, hcol_le_n, hcol_t, fun c hc => (hused_t c hc).trans (by omega)⟩
    have hst_eq : ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i))) =
        (Memory.spec 0).clientState
          ⟨Function.update t1.mem (gcColBase n m2 + v.val) c_v, t1.frontier⟩
          (iterate dsUpdateSatStep ((n, m2), c_v) (G.degree v) (graphOffset G v.val)) := by
      rw [dsRoundStep_def]; dsimp only
      rw [clientState_bind_read, clientState_bind,
        clientState_iterate_eq_of _ _ (fun _ s' => dsPickStep_state _ s'),
        clientState_bind_read, hstart, clientState_bind_read, hstop,
        Nat.add_sub_cancel_left, clientState_bind, clientState_bind,
        clientState_iterate_eq_of _ _ (fun _ s' => gcMexStep_state _ s'), clientState_bind_write,
        clientState_bind, clientState_pure]
    set t2 : Memory.State := ⟨Function.update t1.mem (gcColBase n m2 + v.val) c_v, t1.frontier⟩
    have ht2_adj : ∀ idx' < m2, t2.mem (gcAdjBase n + idx') < n := fun idx' hidx' => by
      dsimp only [t2]; rw [Function.update_of_ne (by ds_omega)]; exact hmark.2.1 idx' hidx'
    have ht2_col : ∀ w' : Fin n, t2.mem (gcColBase n m2 + w'.val) = (col' w').getD 0 := fun w' => by
      dsimp only [t2, col']
      by_cases hwv : w' = v
      · subst hwv; rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne (by intro h; apply hwv; exact Fin.ext (by omega)),
          Function.update_of_ne hwv]
        exact hmark.2.2.2.1 w'
    have ht2_used : ∀ c ≤ n, t2.mem (gcUsedBase n m2 + c) ≤ i + 1 := fun c hc => by
      dsimp only [t2]; rw [Function.update_of_ne (by ds_omega)]; exact hmark.2.2.2.2 c hc
    have hupd_inv := iterate_invariant_of dsUpdateSatStep ((n, m2), c_v)
      (fun r idx s' => idx + r ≤ t.mem (gcOffBase + v.val + 1) ∧
        (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) ∧
        (∀ w' : Fin n, s'.mem (gcColBase n m2 + w'.val) = (col' w').getD 0) ∧
        (∀ c ≤ n, s'.mem (gcUsedBase n m2 + c) ≤ i + 1))
      (fun r idx s' ⟨hs', ha', hcw', hu'⟩ => by
        have hidx_lt : idx < m2 := by omega
        have hu_lt := ha' idx hidx_lt
        rw [clientResult_dsUpdateSatStep]
        exact ⟨by omega,
          fun idx' hidx' => by
            rw [preservesAt_dsUpdateSatStep (((n, m2), c_v), idx) s' (Or.inl (by ds_omega))
              hu_lt hc_le]
            exact ha' idx' hidx',
          fun w' => by
            rw [preservesAt_dsUpdateSatStep (((n, m2), c_v), idx) s' (Or.inl (by ds_omega))
              hu_lt hc_le]
            exact hcw' w',
          fun c hc => by
            rw [preservesAt_dsUpdateSatStep (((n, m2), c_v), idx) s' (Or.inl (by ds_omega))
              hu_lt hc_le]
            exact hu' c hc⟩)
      (s := t2) (n := G.degree v) (a := graphOffset G v.val)
      ⟨by omega, ht2_adj, ht2_col, ht2_used⟩
    have hadj_next : ∀ idx < m2,
        ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i))).mem (gcAdjBase n + idx) < n := by
      intro idx hidx; rw [hst_eq]; exact hupd_inv.2.1 idx hidx
    have hcol_next : ∀ w : Fin n,
        ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i))).mem (gcColBase n m2 + w.val) =
          (col' w).getD 0 := by
      intro w; rw [hst_eq]; exact hupd_inv.2.2.1 w
    have hused_next : ∀ c ≤ n,
        ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i))).mem (gcUsedBase n m2 + c) ≤
          i + 1 := fun c hc => by rw [hst_eq]; exact hupd_inv.2.2.2 c hc
    have hcol'_le : ∀ w c, col' w = some c → 1 ≤ c ∧ c ≤ n := fun w c h => by
      dsimp only [col'] at h
      by_cases hwv : w = v
      · subst hwv; rw [Function.update_self] at h
        obtain rfl := Option.some.inj h; exact ⟨hc_pos, hc_le⟩
      · rw [Function.update_of_ne hwv] at h; exact hcol_le w c h
    have hfilt_eq : (Finset.univ.filter fun u : Fin n => col' u = none) =
        (Finset.univ.filter fun u : Fin n => col u = none).erase v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, col']
      by_cases huv : u = v
      · subst huv; simp [Function.update_self]
      · simp [huv]
    have hv_filt : v ∈ Finset.univ.filter fun u : Fin n => col u = none :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_none⟩
    have hcard_next : (Finset.univ.filter fun u : Fin n => col' u = none).card = rem := by
      rw [hfilt_eq, Finset.card_erase_of_mem hv_filt, hcard]; omega
    have hih := ih (i + 1) col' ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i)))
      (by omega)
      (fun u hu => by rw [hpres_lt _ (by ds_omega)]; exact hoff_t u hu)
      hadj_next hcol_next hcol'_le hused_next hcard_next
    have hsum_eq : ∑ u ∈ (Finset.univ.filter fun u : Fin n => col u = none), G.degree u =
        G.degree v + ∑ u ∈ (Finset.univ.filter fun u : Fin n => col' u = none), G.degree u := by
      rw [hfilt_eq]
      exact (Finset.add_sum_erase _ (fun u => G.degree u) hv_filt).symm
    rw [iterate, memoryCost_bind', clientResult_dsRoundStep]
    calc memoryCost (dsRoundStep ((n, m2), i)) t +
          memoryCost (iterate dsRoundStep (n, m2) rem (i + 1))
            ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i)))
        ≤ (4 * n + 6 + 11 * G.degree v) +
            ((4 * n + 6) * rem +
              11 * ∑ u ∈ (Finset.univ.filter fun u : Fin n => col' u = none), G.degree u) :=
          Nat.add_le_add hstep_cost hih
      _ = (4 * n + 6) * (rem + 1) +
            11 * ∑ u ∈ (Finset.univ.filter fun u : Fin n => col u = none), G.degree u := by
          rw [hsum_eq]; ring

private theorem memoryCost_dsProg_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let st := Memory.State.init (encodeSimpleGraphCSR G)
    memoryCost (dsProg ()) st ≤ 22 * (n ^ 2 + G.edgeFinset.card + 1) := by
  dsimp only
  set st := Memory.State.init (encodeSimpleGraphCSR G)
  set m2 := 2 * G.edgeFinset.card
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeSimpleGraphCSR_def]
  have h2 : st.mem 2 = m2 := by simp [st, Memory.State.init, encodeSimpleGraphCSR_def, m2]
  have hfr : st.frontier = gcColBase n m2 := by
    simp [st, Memory.State.init, length_encodeSimpleGraphCSR, gcColBase_def, m2]
  rw [dsProg_def]
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h1,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h2]
  rw [dsMain_def]
  dsimp only
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (dsScratch n))
  set s2 := (Memory.spec 0).clientState s1 (fillRange ((gcColBase n m2, 0), n))
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((gcUsedBase n m2, 0), n + 1))
  set s4 := (Memory.spec 0).clientState s3 (fillRange ((dsSatBase n m2, 0), n))
  set s5 := (Memory.spec 0).clientState s4 (fillRange ((dsHasColBase n m2, 0), n * (n + 1)))
  have hf1 := fillRange_spec (gcColBase n m2) 0 n s1
  have hf2 := fillRange_spec (gcUsedBase n m2) 0 (n + 1) s2
  have hf3 := fillRange_spec (dsSatBase n m2) 0 n s3
  have hf4 := fillRange_spec (dsHasColBase n m2) 0 (n * (n + 1)) s4
  have hs1_pres : ∀ a < gcColBase n m2, s1.mem a = st.mem a := fun a ha => by
    dsimp only [s1]
    exact clear_of_not_owns fun hown => by have : st.frontier ≤ a := hown.1; omega
  have hs5_pres : ∀ a < gcColBase n m2, s5.mem a = st.mem a := fun a ha => by
    rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.2 _ (Or.inl (by ds_omega)),
      hf2.2 _ (Or.inl (by ds_omega)), hf1.2 _ (Or.inl (by ds_omega)), hs1_pres a ha]
  have hs5_off : ∀ u ≤ n, s5.mem (gcOffBase + u) = graphOffset G u := fun u hu => by
    rw [hs5_pres _ (by ds_omega)]; exact gcInit_mem_off G hu
  have hs5_adj : ∀ idx < m2, s5.mem (gcAdjBase n + idx) < n := fun idx hidx => by
    have hidx' : idx < (graphFlatAdj G).length := by rw [length_graphFlatAdj]; exact hidx
    rw [hs5_pres _ (by ds_omega)]
    change (if gcAdjBase n + idx = 0 then (encodeSimpleGraphCSR G).length
      else (encodeSimpleGraphCSR G).getD (gcAdjBase n + idx - 1) 0) < n
    rw [ite_eq_right (by ds_omega), encodeSimpleGraphCSR_def]
    have hpre : (n :: (2 * G.edgeFinset.card) :: (List.range (n + 1)).map (graphOffset G)).length =
        n + 3 := by simp
    have hget : (n :: (2 * G.edgeFinset.card) ::
        (List.range (n + 1)).map (graphOffset G) ++ graphFlatAdj G).getD (gcAdjBase n + idx - 1) 0 =
        (graphFlatAdj G).getD idx 0 := by
      have hsub : gcAdjBase n + idx - 1 = (n + 3) + idx := by ds_omega
      rw [hsub, ← hpre, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
    simp only [graphFlatAdj_def] at hidx' ⊢
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp (List.getElem_mem hidx')
    obtain ⟨v, _, hv_eq⟩ := List.mem_map.mp hu
    rw [← hv_eq]
    exact v.isLt
  have hs5_col : ∀ w : Fin n,
      s5.mem (gcColBase n m2 + w.val) = ((fun _ : Fin n => none) w).getD 0 := fun w => by
      rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.2 _ (Or.inl (by ds_omega)),
        hf2.2 _ (Or.inl (by ds_omega)), hf1.1 w.val w.isLt]
      rfl
  have hs5_used : ∀ c ≤ n, s5.mem (gcUsedBase n m2 + c) ≤ 0 := fun c hc => by
    rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.2 _ (Or.inl (by ds_omega)), hf2.1 c (by omega)]
  have hc_loop := memoryCost_dsRoundLoop_le G (m2 := m2) le_rfl n 0 (fun _ => none) s5
    (Nat.zero_add n) hs5_off hs5_adj hs5_col (fun _ _ h => by cases h) hs5_used (by simp)
  have hsum_deg : ∑ u ∈ (Finset.univ.filter fun u : Fin n => (none : Option ℕ) = none),
      G.degree u = m2 := by
    simp [m2, G.sum_degrees_eq_twice_card_edges]
  rw [hsum_deg] at hc_loop
  rw [memoryCost_bind', memoryCost_alloc]
  rw [memoryCost_bind']
  have hc_f1 := memoryCost_fillRange_le (gcColBase n m2) 0 n s1
  rw [memoryCost_bind']
  have hc_f2 := memoryCost_fillRange_le (gcUsedBase n m2) 0 (n + 1) s2
  rw [memoryCost_bind']
  have hc_f3 := memoryCost_fillRange_le (dsSatBase n m2) 0 n s3
  rw [memoryCost_bind']
  have hc_f4 := memoryCost_fillRange_le (dsHasColBase n m2) 0 (n * (n + 1)) s4
  rw [memoryCost_bind']
  have hc_pure : memoryCost (pure 0 : Memory.Prog ℕ)
      ((Memory.spec 0).clientState s5 (iterate dsRoundStep (n, m2) n 0)) = 0 := by simp
  have hn_sq : n ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self n
  dsimp only [m2] at *
  nlinarith

/-- **Uniform `O(n² + m)` Word-RAM realization of Algorithm 3 (DSatur)** (`main.tex:365-393`):
a single uniform flat program over `Basis.exact` that, on the CSR adjacency-list encoding
`encodeSimpleGraphCSR G` of any `G : SimpleGraph (Fin n)`, halts within
`C * (n ^ 2 + G.edgeFinset.card + 1)` instructions at every word width fitting
`greedyColoringWordBound n G.edgeFinset.card`, storing the exact `dsaturColoring G` in
memory at `gcColBase n (2 * G.edgeFinset.card) + v.val`. -/
theorem exists_dsatur_wordRAM_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        Fits w (greedyColoringWordBound n G.edgeFinset.card) →
        ∃ (y : Data R) (steps res : ℕ),
          Runs w prog (State.init (encodeSimpleGraphCSR G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n ^ 2 + G.edgeFinset.card + 1) ∧
          ∀ v : Fin n,
            y.mem (gcColBase n (2 * G.edgeFinset.card) + v.val) = dsaturColoring G v := by
  obtain ⟨R, C₀, pc, prog, frontier, _, hprog⟩ :=
    dsProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 23 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n w G _ hw
  set st := Memory.State.init (encodeSimpleGraphCSR G)
  set m2 := 2 * G.edgeFinset.card
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeSimpleGraphCSR_def]
  have h2 : st.mem 2 = m2 := by simp [st, Memory.State.init, encodeSimpleGraphCSR_def, m2]
  have hfr : st.frontier = gcColBase n m2 := by
    simp [st, Memory.State.init, length_encodeSimpleGraphCSR, gcColBase_def, m2]
  have hlen : (encodeSimpleGraphCSR G).length + 1 ≤
      greedyColoringWordBound n G.edgeFinset.card := by
    rw [length_encodeSimpleGraphCSR]; ds_omega
  have hw2 : Fits w (gcWorkspace2 n m2) := hw.of_le (by dsimp [m2]; ds_omega)
  have hwf : Memory.WellFormed w st :=
    Memory.wellFormed_init (inputFits_encodeSimpleGraphCSR G hw) (hw.of_le hlen)
  have hmono : ∀ u < n, st.mem (gcOffBase + u) ≤ st.mem (gcOffBase + u + 1) := fun u hu => by
    rw [gcInit_mem_off G (by omega), show gcOffBase + u + 1 = gcOffBase + (u + 1) by omega,
      gcInit_mem_off G (by omega)]
    exact graphOffset_mono G (by omega)
  have hoff : st.mem (gcOffBase + n) ≤ m2 := by
    rw [gcInit_mem_off G le_rfl, graphOffset_n]
  have hadj : ∀ idx < m2, st.mem (gcAdjBase n + idx) < n := fun idx hidx => by
    have hidx' : idx < (graphFlatAdj G).length := by rw [length_graphFlatAdj]; exact hidx
    change (if gcAdjBase n + idx = 0 then (encodeSimpleGraphCSR G).length
      else (encodeSimpleGraphCSR G).getD (gcAdjBase n + idx - 1) 0) < n
    rw [ite_eq_right (by ds_omega), encodeSimpleGraphCSR_def]
    have hpre : (n :: (2 * G.edgeFinset.card) :: (List.range (n + 1)).map (graphOffset G)).length =
        n + 3 := by simp
    have hget : (n :: (2 * G.edgeFinset.card) ::
        (List.range (n + 1)).map (graphOffset G) ++ graphFlatAdj G).getD (gcAdjBase n + idx - 1) 0 =
        (graphFlatAdj G).getD idx 0 := by
      have hsub : gcAdjBase n + idx - 1 = (n + 3) + idx := by ds_omega
      rw [hsub, ← hpre, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
    simp only [graphFlatAdj_def] at hidx' ⊢
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp (List.getElem_mem hidx')
    obtain ⟨v, _, hv_eq⟩ := List.mem_map.mp hu
    rw [← hv_eq]
    exact v.isLt
  have hvh : (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (dsProg ())) := by
    rw [dsProg_def]
    refine validHistory_read_bind (by rw [hfr]; ds_omega) ?_
    refine validHistory_read_bind (by rw [hfr]; ds_omega) ?_
    rw [h1, h2]
    exact validHistory_dsMain hwf hfr hw2 hmono hoff hadj
  have hsafe : Fits w (gcWorkspace2 (st.mem 1) (st.mem 2)) ∧
      Fits w (st.frontier + dsScratch (st.mem 1)) ∧
      gcColBase (st.mem 1) (st.mem 2) ≤ st.frontier ∧
      (∀ u < st.mem 1, st.mem (gcOffBase + u) ≤ st.mem (gcOffBase + u + 1)) ∧
      st.mem (gcOffBase + st.mem 1) ≤ st.mem 2 ∧
      (∀ idx < st.mem 2, st.mem (gcAdjBase (st.mem 1) + idx) < st.mem 1) := by
    rw [h1, h2, hfr]
    exact ⟨hw2, hw2.of_le (by ds_omega), le_rfl, hmono, hoff, hadj⟩
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeSimpleGraphCSR G) (fun j => Fin.elim0 j) (Nat.zero_le _)
      (hw.of_le hlen) (inputFits_encodeSimpleGraphCSR G hw) hsafe hvh
  rw [clientState_width w (dsProg ())] at hmem
  rw [clientResult_width w (dsProg ())] at hhalt
  have hst_eq : (Memory.spec 0).clientState st (dsProg ()) =
      (Memory.spec 0).clientState st (dsMain (n, m2)) := by
    rw [dsProg_def]; dsimp only; rw [clientState_bind_read, clientState_bind_read, h1, h2]
  have hymem : y.mem = ((Memory.spec 0).clientState st (dsMain (n, m2))).mem := by
    rw [← hst_eq]; exact congrArg Memory.State.mem hmem
  have hmc : memoryCost (dsProg ()) (Memory.State.init (encodeSimpleGraphCSR G)) ≤
      22 * (n ^ 2 + G.edgeFinset.card + 1) := memoryCost_dsProg_le G
  refine ⟨y, steps, _, hruns, hhalt, ?_, fun v => ?_⟩
  · calc steps + 1
        ≤ C₀ * (memoryCost (dsProg ()) (Memory.State.init (encodeSimpleGraphCSR G)) + 0 + 1) + 1 :=
          hbound
      _ ≤ C₀ * (22 * (n ^ 2 + G.edgeFinset.card + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
      _ ≤ (23 * C₀ + 2) * (n ^ 2 + G.edgeFinset.card + 1) := by nlinarith
  · rw [hymem]
    exact dsMain_spec G hfr (fun u hu => gcInit_mem_off G hu) (fun u j hj => gcInit_mem_adj G u hj)
      v

end DSaturWordRAM

end Papers.arxiv_2601_06737

