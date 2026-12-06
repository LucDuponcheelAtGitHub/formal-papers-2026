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

public import Papers.arxiv_2601_06737.GreedyColoringWordRAM
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM O(n² + m) Correctness and Complexity for Welsh–Powell

Proves exact functional agreement (`wpMain_spec`) and `O(n² + m)` Word-RAM instruction-count
complexity (`exists_welshPowell_wordRAM_program`) for the Welsh–Powell Word-RAM program `wpProg`
defined in `Papers.arxiv_2601_06737.GreedyColoringWordRAM` against `welshPowellColoring G`
(`main.tex:346-363`).
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.WordRAM.EdmondsKarp (fillRange fillRange_spec memoryCost_fillRange_le)
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section WelshPowellSpec

local macro "wp_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [greedyColoringWordBound, gcWorkspace2, wpScratch, wpOrderBase,
    gcUsedBase, gcColBase, gcAdjBase, gcOffBase] at *
  first | omega | nlinarith))

private theorem iterate_add {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ) :
    ∀ (a b : ℕ) (x : σ),
      iterate body d (a + b) x = iterate body d a x >>= fun y => iterate body d b y
  | 0, _, _ => by simp [iterate]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, iterate, iterate, bind_assoc]
    congr 1
    funext y
    exact iterate_add body d a b y

private theorem wpInsert_perm {V : Type*} (deg : V → ℕ) (x : V) (ys : List V) :
    (wpInsert deg x ys).1.Perm (x :: ys) := by
  induction ys with
  | nil => simp [wpInsert_nil]
  | cons y ys ih =>
    rw [wpInsert_cons]; dsimp only
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private theorem wpSortAux_perm_local {V : Type*} (deg : V → ℕ) :
    ∀ (xs : List V) (acc : List V × ℕ), (wpSortAux deg xs acc).1.Perm (xs ++ acc.1)
  | [], acc => by simp [wpSortAux_nil]
  | x :: xs, acc =>
    (wpSortAux_perm_local deg xs _).trans
      ((List.Perm.append_left xs (wpInsert_perm deg x acc.1)).trans
        (by simp [List.cons_append]))

private theorem wpInsert_pairwise_local {V : Type*} (deg : V → ℕ) (x : V) (ys : List V)
    (hys : ys.Pairwise (fun u v => deg v ≤ deg u)) :
    (wpInsert deg x ys).1.Pairwise (fun u v => deg v ≤ deg u) := by
  induction ys with
  | nil => simp [wpInsert_nil]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hys
    rw [wpInsert_cons]; dsimp only
    split_ifs with hlt
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hys⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hlt.le
      · exact (hys.1 z hmem).trans hlt.le
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hys.2⟩
      rcases List.mem_cons.mp ((wpInsert_perm deg x ys).mem_iff.mp hz) with rfl | hmem
      · omega
      · exact hys.1 z hmem

private theorem wpSortAux_pairwise_local {V : Type*} (deg : V → ℕ) :
    ∀ (xs : List V) (acc : List V × ℕ),
      acc.1.Pairwise (fun u v => deg v ≤ deg u) →
      (wpSortAux deg xs acc).1.Pairwise (fun u v => deg v ≤ deg u)
  | [], _, h => h
  | x :: xs, acc, h => wpSortAux_pairwise_local deg xs _ (wpInsert_pairwise_local deg x acc.1 h)

private theorem wpInsert_split {V : Type*} (deg : V → ℕ) (x : V) (ys : List V)
    (hys : ys.Pairwise (fun u v => deg v ≤ deg u)) :
    ∃ (p : ℕ), ∃ (hp : p ≤ ys.length),
      (∀ u (hu : u < p), deg x ≤ deg (ys[u]'(Nat.lt_of_lt_of_le hu hp))) ∧
      (∀ u (_hpu : p ≤ u) (hu : u < ys.length), deg (ys[u]'hu) < deg x) ∧
      (wpInsert deg x ys).1 = ys.take p ++ x :: ys.drop p := by
  induction ys with
  | nil => exact ⟨0, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), by simp [wpInsert_nil]⟩
  | cons y ys ih =>
    rw [List.pairwise_cons] at hys
    rw [wpInsert_cons]; dsimp only
    by_cases hlt : deg y < deg x
    · simp only [hlt, ↓reduceIte]
      refine ⟨0, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun u _ hu => ?_, rfl⟩
      cases u with
      | zero => simpa using hlt
      | succ u' =>
        have hm : ys[u']'(by simpa using hu) ∈ ys := List.getElem_mem _
        exact (hys.1 _ hm).trans_lt hlt
    · simp only [hlt, ↓reduceIte]
      obtain ⟨p, hp_le, hleft, hright, heq⟩ := ih hys.2
      refine ⟨p + 1, by simp [hp_le], fun u hu => ?_, fun u hpu hu => ?_, ?_⟩
      · cases u with
        | zero => simp only [List.getElem_cons_zero]; omega
        | succ u' => simpa using hleft u' (by omega)
      · cases u with
        | zero => omega
        | succ u' => simpa using hright u' (by omega) (by simpa using hu)
      · simp [heq]

private theorem wpSortAux_append {V : Type*} (deg : V → ℕ) :
    ∀ (xs ys : List V) (acc : List V × ℕ),
      (wpSortAux deg (xs ++ ys) acc).1 = (wpSortAux deg ys (wpSortAux deg xs acc)).1
  | [], _, _ => rfl
  | _ :: xs, ys, _acc => wpSortAux_append deg xs ys _

private noncomputable def wpPrefix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : ℕ) : List (Fin n) :=
  (wpSortAux (fun v => G.degree v) ((List.finRange n).take i) ([], 0)).1

private theorem wpPrefix_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    wpPrefix G 0 = [] := by
  simp [wpPrefix, wpSortAux_nil]

private theorem wpPrefix_n {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    wpPrefix G n = welshPowellOrder G := by
  simp [wpPrefix, welshPowellOrder_def, welshPowellSort_def, List.take_of_length_le]

private theorem wpPrefix_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {i : ℕ}
    (hi : i ≤ n) : (wpPrefix G i).length = i := by
  have hp : (wpPrefix G i).Perm ((List.finRange n).take i ++ []) :=
    wpSortAux_perm_local (fun v => G.degree v) ((List.finRange n).take i) ([], 0)
  simpa [hp.length_eq, List.length_take] using min_eq_left hi

private theorem wpPrefix_pairwise {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : ℕ) : (wpPrefix G i).Pairwise (fun u v => G.degree v ≤ G.degree u) :=
  wpSortAux_pairwise_local (fun v => G.degree v) ((List.finRange n).take i) ([], 0)
    List.Pairwise.nil

private theorem wpPrefix_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {i : ℕ}
    (hi : i < n) :
    wpPrefix G (i + 1) = (wpInsert (fun v => G.degree v) ⟨i, hi⟩ (wpPrefix G i)).1 := by
  have hl : i < (List.finRange n).length := by simpa using hi
  have htake : (List.finRange n).take (i + 1) = (List.finRange n).take i ++ [⟨i, hi⟩] := by
    simp [List.take_add_one, List.getElem?_eq_getElem hl]
  dsimp only [wpPrefix]
  rw [htake, wpSortAux_append]
  rfl

private theorem wpInitOrder_spec {n m2 : ℕ} (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (iterate wpInitOrderStep (n, m2) n 0)
    (∀ u < n, s'.mem (wpOrderBase n m2 + u) = u) ∧
      (∀ a < wpOrderBase n m2, s'.mem a = s.mem a) := by
  have hinv := iterate_invariant_of wpInitOrderStep (n, m2)
    (fun rem idx t => idx + rem = n ∧
      (∀ u < idx, t.mem (wpOrderBase n m2 + u) = u) ∧
      (∀ a < wpOrderBase n m2, t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hu, ha⟩ => by
      rw [clientResult_wpInitOrderStep]
      refine ⟨by omega, fun u hu' => ?_, fun a ha' => ?_⟩
      · by_cases hue : u = idx
        · subst hue; rw [wpInitOrderStep_def]; dsimp only
          rw [clientState_bind_write, clientState_pure]
          dsimp only; rw [Function.update_self]
        · rw [preservesAt_wpInitOrderStep _ t (by wp_omega)]; exact hu u (by omega)
      · rw [preservesAt_wpInitOrderStep _ t (by wp_omega)]; exact ha a ha')
    (s := s) (n := n) (a := 0) ⟨Nat.zero_add n, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  exact ⟨fun u hu => hinv.2.1 u (by omega), hinv.2.2⟩

private theorem wpShiftStep_eq_shift {n m2 key j : ℕ} {t : Memory.State} (hj : 0 < j)
    (hlt : t.mem (gcOffBase + t.mem (wpOrderBase n m2 + (j - 1)) + 1) -
        t.mem (gcOffBase + t.mem (wpOrderBase n m2 + (j - 1))) <
      t.mem (gcOffBase + key + 1) - t.mem (gcOffBase + key)) :
    (Memory.spec 0).clientResult t (wpShiftStep (((n, m2), key), (0, j))) = (0, j - 1) ∧
    (Memory.spec 0).clientState t (wpShiftStep (((n, m2), key), (0, j))) =
      ⟨Function.update t.mem (wpOrderBase n m2 + j) (t.mem (wpOrderBase n m2 + (j - 1))),
        t.frontier⟩ := by
  rw [wpShiftStep_def]; dsimp only
  refine ⟨?_, ?_⟩
  · rw [clientResult_bind_read]; simp only [hj, and_self, ↓reduceIte]
    rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, clientResult_bind_read]
    simp only [hlt, ↓reduceIte, clientResult_bind_write, clientResult_pure]
  · rw [clientState_bind_read]; simp only [hj, and_self, ↓reduceIte]
    rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read]
    simp only [hlt, ↓reduceIte]
    rw [clientState_bind_write, clientState_pure]

private theorem wpShiftStep_eq_stop {n m2 key j : ℕ} {t : Memory.State} (hj : 0 < j)
    (hle : ¬(t.mem (gcOffBase + t.mem (wpOrderBase n m2 + (j - 1)) + 1) -
        t.mem (gcOffBase + t.mem (wpOrderBase n m2 + (j - 1))) <
      t.mem (gcOffBase + key + 1) - t.mem (gcOffBase + key))) :
    (Memory.spec 0).clientResult t (wpShiftStep (((n, m2), key), (0, j))) = (1, j) ∧
    (Memory.spec 0).clientState t (wpShiftStep (((n, m2), key), (0, j))) = t := by
  rw [wpShiftStep_def]; dsimp only
  refine ⟨?_, ?_⟩
  · rw [clientResult_bind_read]; simp only [hj, and_self, ↓reduceIte]
    rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, clientResult_bind_read]
    simp only [hle, ↓reduceIte, clientResult_pure]
  · rw [clientState_bind_read]; simp only [hj, and_self, ↓reduceIte]
    rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read]
    simp only [hle, ↓reduceIte]
    rw [clientState_pure]

private theorem wpShiftStep_eq_done {n m2 key done j : ℕ} {t : Memory.State}
    (hnd : ¬(done = 0 ∧ 0 < j)) :
    (Memory.spec 0).clientResult t (wpShiftStep (((n, m2), key), (done, j))) = (done, j) ∧
    (Memory.spec 0).clientState t (wpShiftStep (((n, m2), key), (done, j))) = t := by
  rw [wpShiftStep_def]; dsimp only
  exact ⟨by rw [clientResult_bind_read]; simp only [hnd, ↓reduceIte, clientResult_pure],
    by rw [clientState_bind_read]; simp only [hnd, ↓reduceIte]; rw [clientState_pure]⟩

private theorem wpShift_phase1 {n m2 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (key : Fin n) (pref : List (Fin n)) {i p : ℕ} (hp_le : p ≤ i) (hlen : pref.length = i)
    (hright : ∀ u (_hpu : p ≤ u) (hu : u < i), G.degree (pref[u]'(hlen ▸ hu)) < G.degree key)
    {s : Memory.State}
    (hoff : ∀ u ≤ n, s.mem (gcOffBase + u) = graphOffset G u)
    (harr : ∀ u (hu : u < i), s.mem (wpOrderBase n m2 + u) = (pref[u]'(hlen ▸ hu)).val) :
    ∀ k (_hk : k ≤ i - p),
      let st := (Memory.spec 0).clientState s (iterate wpShiftStep ((n, m2), key.val) k (0, i))
      let res := (Memory.spec 0).clientResult s (iterate wpShiftStep ((n, m2), key.val) k (0, i))
      res = (0, i - k) ∧
        (∀ u (hu : u < i - k), st.mem (wpOrderBase n m2 + u) = (pref[u]'(by omega)).val) ∧
        (∀ u (h1 : i - k < u) (h2 : u ≤ i),
          st.mem (wpOrderBase n m2 + u) = (pref[u - 1]'(by omega)).val) ∧
        (∀ a ≤ gcOffBase + n, st.mem a = s.mem a) := by
  intro k hk
  induction k with
  | zero =>
    dsimp only
    rw [iterate, clientState_pure, clientResult_pure]
    refine ⟨rfl, fun u hu => harr u (by omega), fun u h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨hres, hl, hr, hpres⟩ := ih (by omega)
    rw [iterate_add _ _ k 1, clientState_bind, clientResult_bind, hres]
    dsimp only [iterate]
    rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure]
    set t := (Memory.spec 0).clientState s (iterate wpShiftStep ((n, m2), key.val) k (0, i))
    have hgt : 0 < i - k := by omega
    have hprev_lt : i - k - 1 < i := by omega
    have hprev_mem : t.mem (wpOrderBase n m2 + (i - k - 1)) =
        (pref[i - k - 1]'(hlen ▸ hprev_lt)).val := hl _ (by omega)
    have hdeg_lt : t.mem (gcOffBase + t.mem (wpOrderBase n m2 + (i - k - 1)) + 1) -
        t.mem (gcOffBase + t.mem (wpOrderBase n m2 + (i - k - 1))) <
        t.mem (gcOffBase + key.val + 1) - t.mem (gcOffBase + key.val) := by
      set hpv := pref[i - k - 1]'(hlen ▸ hprev_lt)
      rw [hprev_mem,
        hpres _ (by have := hpv.isLt; wp_omega), hpres _ (by have := hpv.isLt; wp_omega),
        hpres _ (by have := key.isLt; wp_omega), hpres _ (by have := key.isLt; wp_omega),
        show gcOffBase + hpv.val + 1 = gcOffBase + (hpv.val + 1) by omega,
        show gcOffBase + key.val + 1 = gcOffBase + (key.val + 1) by omega,
        hoff _ hpv.isLt.le, hoff _ (Nat.succ_le_of_lt hpv.isLt),
        hoff _ key.isLt.le, hoff _ (Nat.succ_le_of_lt key.isLt),
        graphOffset_succ G hpv.isLt, graphOffset_succ G key.isLt]
      simpa only [Nat.add_sub_cancel_left] using hright (i - k - 1) (by omega) hprev_lt
    have hst1 := wpShiftStep_eq_shift (n := n) (m2 := m2) (key := key.val) (t := t) hgt hdeg_lt
    rw [hst1.1, hst1.2]
    dsimp only
    refine ⟨Prod.ext rfl (by omega), fun u hu => ?_, fun u h1 h2 => ?_, fun a ha => ?_⟩
    · rw [Function.update_of_ne (by wp_omega)]; exact hl u (by omega)
    · by_cases hue : u = i - k
      · subst hue; rw [Function.update_self]; exact hprev_mem
      · rw [Function.update_of_ne (by wp_omega)]; exact hr u (by omega) h2
    · rw [Function.update_of_ne (by wp_omega)]; exact hpres a ha

private theorem wpShift_phase2 {n m2 key p : ℕ} (hp : 0 < p) (s : Memory.State)
    (hle : ¬(s.mem (gcOffBase + s.mem (wpOrderBase n m2 + (p - 1)) + 1) -
        s.mem (gcOffBase + s.mem (wpOrderBase n m2 + (p - 1))) <
      s.mem (gcOffBase + key + 1) - s.mem (gcOffBase + key))) :
    ∀ k ≥ 1,
      (Memory.spec 0).clientResult s (iterate wpShiftStep ((n, m2), key) k (0, p)) = (1, p) ∧
      (Memory.spec 0).clientState s (iterate wpShiftStep ((n, m2), key) k (0, p)) = s := by
  intro k hk
  obtain ⟨r, rfl⟩ : ∃ r, k = 1 + r := ⟨k - 1, by omega⟩
  rw [iterate_add, clientResult_bind, clientState_bind]
  dsimp only [iterate]
  rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  have h1 := wpShiftStep_eq_stop (n := n) (m2 := m2) (key := key) (t := s) hp hle
  rw [h1.1, h1.2]
  induction r with
  | zero => rw [iterate, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [iterate_add _ _ r 1, clientResult_bind, clientState_bind, (ih (by omega)).1,
      (ih (by omega)).2]
    dsimp only [iterate]
    rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
    exact wpShiftStep_eq_done (by omega)

private theorem wpInsertOuter_loop_spec {n m2 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : Memory.State} (hoff : ∀ u ≤ n, s.mem (gcOffBase + u) = graphOffset G u)
    (hinit : ∀ u < n, s.mem (wpOrderBase n m2 + u) = u) :
    ∀ k i t, (hik : i + k = n) →
      (∀ u ≤ n, t.mem (gcOffBase + u) = graphOffset G u) →
      (∀ u (hu : u < i), t.mem (wpOrderBase n m2 + u) = ((wpPrefix G i)[u]'(by
        rw [wpPrefix_length G (by omega)]; exact hu)).val) →
      (∀ u, i ≤ u → u < n → t.mem (wpOrderBase n m2 + u) = u) →
      ∀ u (hu : u < n), ((Memory.spec 0).clientState t (iterate wpInsertOuter (n, m2) k i)).mem
        (wpOrderBase n m2 + u) = ((welshPowellOrder G)[u]'(by
          rw [length_welshPowellOrder]; exact hu)).val := by
  intro k
  induction k with
  | zero =>
    intro i t hik _ hpref _ u hu
    obtain rfl : i = n := by omega
    rw [iterate, clientState_pure]
    simpa only [wpPrefix_n] using hpref u hu
  | succ k ih =>
    intro i t hik hoff_t hpref htail u hu
    have hi : i < n := by omega
    rw [iterate, clientState_bind, clientResult_wpInsertOuter]
    refine ih (i + 1) _ (by omega) ?_ ?_ ?_ u hu
    · intro v hv
      rw [preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))]
      exact hoff_t v hv
    · have hlen := wpPrefix_length G (by omega : i ≤ n)
      obtain ⟨p, hp_le, hleft, hright, heq⟩ :=
        wpInsert_split (fun v => G.degree v) ⟨i, hi⟩ (wpPrefix G i) (wpPrefix_pairwise G i)
      have hp_le' : p ≤ i := by omega
      have hsh1 := wpShift_phase1 G ⟨i, hi⟩ (wpPrefix G i) (i := i) (p := p) hp_le' hlen
        (fun u hpu hu => hright u hpu (by omega)) hoff_t hpref (i - p) le_rfl
      have hsub : i - (i - p) = p := by omega
      have hsh1_res : (Memory.spec 0).clientResult t
          (iterate wpShiftStep ((n, m2), i) (i - p) (0, i)) = (0, p) := by
        simpa [hsub] using hsh1.1
      set s1 := (Memory.spec 0).clientState t
        (iterate wpShiftStep ((n, m2), i) (i - p) (0, i))
      have hsh1_left : ∀ u (hu : u < p), s1.mem (wpOrderBase n m2 + u) =
          ((wpPrefix G i)[u]'(by rw [hlen]; exact Nat.lt_of_lt_of_le hu hp_le')).val :=
        fun u hu => hsh1.2.1 u (by omega)
      have hsh1_right : ∀ u (h1 : p < u) (h2 : u ≤ i),
          s1.mem (wpOrderBase n m2 + u) =
            ((wpPrefix G i)[u - 1]'(by
              rw [hlen]; exact Nat.lt_of_lt_of_le
                (Nat.sub_lt (Nat.zero_lt_of_lt h1) Nat.zero_lt_one) h2)).val :=
        fun u h1 h2 => hsh1.2.2.1 u (by omega) h2
      have hsh1_pres : ∀ a ≤ gcOffBase + n, s1.mem a = t.mem a := hsh1.2.2.2
      have hk_mem : t.mem (wpOrderBase n m2 + i) = i := htail i le_rfl hi
      have hp_res : ((Memory.spec 0).clientResult t
          (iterate wpShiftStep ((n, m2), i) i (0, i))).2 = p ∧
          (Memory.spec 0).clientState t (iterate wpShiftStep ((n, m2), i) i (0, i)) = s1 := by
        by_cases hp0 : p = 0
        · subst hp0
          have hi0 : i - 0 = i := Nat.sub_zero i
          dsimp only [s1]
          rw [hi0] at hsh1_res ⊢
          exact ⟨by rw [hsh1_res], rfl⟩
        · have hit : iterate wpShiftStep ((n, m2), i) i (0, i) =
              iterate wpShiftStep ((n, m2), i) (i - p) (0, i) >>= fun st =>
                iterate wpShiftStep ((n, m2), i) p st := by
            nth_rw 2 [show i = (i - p) + p by omega]
            exact iterate_add wpShiftStep ((n, m2), i) (i - p) p (0, i)
          rw [hit, clientResult_bind, clientState_bind, hsh1_res]
          dsimp only [s1]
          have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
          have hpm1 : s1.mem (wpOrderBase n m2 + (p - 1)) =
              ((wpPrefix G i)[p - 1]'(by omega)).val := hsh1_left _ (by omega)
          have hle_deg : ¬(s1.mem (gcOffBase + s1.mem (wpOrderBase n m2 + (p - 1)) + 1) -
              s1.mem (gcOffBase + s1.mem (wpOrderBase n m2 + (p - 1))) <
              s1.mem (gcOffBase + i + 1) - s1.mem (gcOffBase + i)) := by
            set hpv := (wpPrefix G i)[p - 1]'(by omega)
            rw [hpm1,
              hsh1_pres _ (by have := hpv.isLt; wp_omega),
              hsh1_pres _ (by have := hpv.isLt; wp_omega),
              hsh1_pres _ (by wp_omega), hsh1_pres _ (by wp_omega),
              show gcOffBase + hpv.val + 1 = gcOffBase + (hpv.val + 1) by omega,
              show gcOffBase + i + 1 = gcOffBase + (i + 1) by omega,
              hoff_t _ hpv.isLt.le, hoff_t _ (Nat.succ_le_of_lt hpv.isLt),
              hoff_t _ hi.le, hoff_t _ (Nat.succ_le_of_lt hi),
              graphOffset_succ G hpv.isLt, graphOffset_succ G hi]
            simp only [Nat.add_sub_cancel_left, not_lt]
            exact hleft (p - 1) (by omega)
          have hsh2 := wpShift_phase2 hp_pos s1 hle_deg p hp_pos
          exact ⟨by rw [hsh2.1], hsh2.2⟩
      intro w hw
      rw [wpInsertOuter_def]; dsimp only
      rw [clientState_bind_read, hk_mem, clientState_bind, hp_res.2, clientState_bind_write,
        clientState_pure, hp_res.1]
      dsimp only
      have hsucc := wpPrefix_succ G hi
      rw [heq] at hsucc
      have htake_len : (List.take p (wpPrefix G i)).length = p := by simp [hlen, hp_le']
      have hget_p : (List.take p (wpPrefix G i) ++ ⟨i, hi⟩ :: List.drop p (wpPrefix G i))[p]'(by
          simp [hlen, hp_le']) = ⟨i, hi⟩ := by
        rw [List.getElem_append_right (by omega)]; simp [htake_len]
      by_cases hwp : w < p
      · rw [Function.update_of_ne (by wp_omega), hsh1_left w hwp]
        congr 1; simp [hsucc, List.getElem_append_left, hlen, hp_le', hwp]
      · by_cases hwe : w = p
        · subst hwe; rw [Function.update_self]
          have hget_w : (wpPrefix G (i + 1))[w]'(by
              rw [wpPrefix_length G (by omega)]; exact hw) = ⟨i, hi⟩ := by
            simpa [hsucc] using hget_p
          rw [hget_w]
        · rw [Function.update_of_ne (by wp_omega), hsh1_right w (by omega) (by omega)]
          congr 1
          have hge : p ≤ w := by omega
          obtain ⟨d, hd⟩ : ∃ d, w - p = d + 1 := ⟨w - p - 1, by omega⟩
          simp only [hsucc, List.getElem_append_right, htake_len, hge, hd,
            List.getElem_cons_succ, List.getElem_drop]
          congr 1
          omega
    · intro w hw1 hw2
      rw [preservesAt_wpInsertOuter _ t (Or.inr (by wp_omega))]
      exact htail w (by omega) hw2

private theorem gcMark_spec {n m2 stamp : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm2 : 2 * G.edgeFinset.card ≤ m2) (v : Fin n) (col : Fin n → Option ℕ)
    {t : Memory.State}
    (hadj : ∀ j (hj : j < (graphAdjList G v).length),
      t.mem (gcAdjBase n + (graphOffset G v.val + j)) = ((graphAdjList G v)[j]'hj).val)
    (hcol : ∀ w : Fin n, t.mem (gcColBase n m2 + w.val) = (col w).getD 0)
    (hcol_le : ∀ w c, col w = some c → 1 ≤ c ∧ c ≤ n)
    (hused0 : ∀ c ≤ n, t.mem (gcUsedBase n m2 + c) < stamp) (_hst : 0 < stamp) :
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
      dsimp only
      rw [iterate, clientResult_pure, clientState_pure]
      refine ⟨rfl, fun c hc1 hc2 => ⟨fun h => by have := hused0 c hc2; omega,
          fun ⟨j, hj, _⟩ => by omega⟩,
        fun c hc => (hused0 c hc).le, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨hres, hmem, hle, hpres⟩ := ih (by omega)
      rw [iterate_add _ _ k 1, clientState_bind, clientResult_bind, hres]
      dsimp only [iterate]
      rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure]
      set tk := (Memory.spec 0).clientState t
        (iterate gcMarkStep ((n, m2), stamp) k (graphOffset G v.val))
      have hjk : k < (graphAdjList G v).length := by rw [length_graphAdjList]; omega
      set u := (graphAdjList G v)[k]'hjk
      have hlt_m2 : graphOffset G v.val + k < m2 :=
        (graphOffset_add_lt G v hjk).trans_le hm2
      have hu_mem : tk.mem (gcAdjBase n + (graphOffset G v.val + k)) = u.val := by
        rw [hpres _ (Or.inl (by wp_omega))]; exact hadj k hjk
      have hcu_mem : tk.mem (gcColBase n m2 + u.val) = (col u).getD 0 := by
        rw [hpres _ (Or.inl (by wp_omega))]; exact hcol u
      have hcu_le :
          tk.mem (gcColBase n m2 + tk.mem (gcAdjBase n + (graphOffset G v.val + k))) ≤ n := by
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
          constructor
          · rintro ⟨j, hj, hcj⟩; exact ⟨j, by omega, hcj⟩
          · rintro ⟨j, hj, hcj⟩
            by_cases hjk' : j = k
            · subst hjk'; simp [u, hcu] at hcj
            · exact ⟨j, by omega, hcj⟩
        | some cu =>
          have ⟨hcu1, hcu2⟩ := hcol_le u cu hcu
          simp only [Option.getD_some, ne_eq, show ¬(cu = 0) by omega,
            not_false_eq_true, ↓reduceIte]
          rw [clientState_bind_write, clientState_pure]
          dsimp only
          by_cases heqc : c = cu
          · subst heqc; rw [Function.update_self]
            exact ⟨fun _ => ⟨k, by omega, by simp [u, hcu]⟩, fun _ => rfl⟩
          · rw [Function.update_of_ne (by wp_omega), hmem c hc1 hc2]
            constructor
            · rintro ⟨j, hj, hcj⟩; exact ⟨j, by omega, hcj⟩
            · rintro ⟨j, hj, hcj⟩
              by_cases hjk' : j = k
              · subst hjk'
                simp only [u, hcu, Option.some.injEq] at hcj
                exact absurd hcj (Ne.symm heqc)
              · exact ⟨j, by omega, hcj⟩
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

private theorem gcMex_spec {n m2 stamp : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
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
      rw [iterate_add _ _ k 1, clientResult_bind, ih (by omega), clientState_iterate_eq_of _ _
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
      simp [Nat.add_assoc]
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
    iterate_add, clientResult_bind, hphase1 (ans - 1) le_rfl,
    clientState_iterate_eq_of _ _ (fun _ s => gcMexStep_state _ s),
    show 1 + (ans - 1) = ans by omega, iterate_add, clientResult_bind]
  dsimp only [iterate]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure,
    gcMexStep_state, hstep_stop]
  induction (G.degree v + 1 - ans) with
  | zero => simp [iterate, clientResult_pure]
  | succ r ih =>
    rw [iterate_add _ _ r 1, clientResult_bind, ih,
      clientState_iterate_eq_of _ _ (fun _ s => gcMexStep_state _ s)]
    dsimp only [iterate]
    rw [clientResult_bind, clientResult_pure]
    rw [gcMexStep_def]; dsimp only
    rw [clientResult_bind_read]
    split_ifs with hcond
    · omega
    · rw [clientResult_pure]

private theorem wpColorLoop_spec {n m2 : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm2 : 2 * G.edgeFinset.card ≤ m2) {s : Memory.State}
    (hoff : ∀ u ≤ n, s.mem (gcOffBase + u) = graphOffset G u)
    (hadj : ∀ u : Fin n, ∀ j (hj : j < (graphAdjList G u).length),
      s.mem (gcAdjBase n + (graphOffset G u.val + j)) = ((graphAdjList G u)[j]'hj).val)
    (hord : ∀ u (hu : u < n), s.mem (wpOrderBase n m2 + u) = ((welshPowellOrder G)[u]'(by
      rw [length_welshPowellOrder]; exact hu)).val)
    (hcol0 : ∀ u < n, s.mem (gcColBase n m2 + u) = 0)
    (hused0 : ∀ c ≤ n, s.mem (gcUsedBase n m2 + c) = 0) :
    ∀ k i t, i + k = n →
      (∀ u ≤ n, t.mem (gcOffBase + u) = graphOffset G u) →
      (∀ u : Fin n, ∀ j (hj : j < (graphAdjList G u).length),
        t.mem (gcAdjBase n + (graphOffset G u.val + j)) = ((graphAdjList G u)[j]'hj).val) →
      (∀ u (hu : u < n), t.mem (wpOrderBase n m2 + u) = ((welshPowellOrder G)[u]'(by
        rw [length_welshPowellOrder]; exact hu)).val) →
      (∀ w : Fin n, t.mem (gcColBase n m2 + w.val) =
        ((greedyLoop G ((welshPowellOrder G).take i) (fun _ => none)
          (welshPowellSort G).2).1 w).getD 0) →
      (∀ w c, (greedyLoop G ((welshPowellOrder G).take i) (fun _ => none)
        (welshPowellSort G).2).1 w = some c → 1 ≤ c ∧ c ≤ n) →
      (∀ c ≤ n, t.mem (gcUsedBase n m2 + c) ≤ i) →
      ∀ w : Fin n, ((Memory.spec 0).clientState t (iterate wpColorStep (n, m2) k i)).mem
        (gcColBase n m2 + w.val) = welshPowellColoring G w := by
  intro k
  induction k with
  | zero =>
    intro i t hik _ _ _ hcol_t _ _ w
    obtain rfl : i = n := by omega
    rw [iterate, clientState_pure, hcol_t w,
      List.take_of_length_le (by rw [length_welshPowellOrder])]
    rfl
  | succ k ih =>
    intro i t hik hoff_t hadj_t hord_t hcol_t hle_t hused_t w
    have hi : i < n := by omega
    have hlo : i < (welshPowellOrder G).length := by rw [length_welshPowellOrder]; exact hi
    set v := (welshPowellOrder G)[i]'hlo
    set col_i := (greedyLoop G ((welshPowellOrder G).take i) (fun _ => none)
      (welshPowellSort G).2).1
    have hmark := gcMark_spec (stamp := i + 1) G hm2 v col_i (hadj_t v) hcol_t hle_t
      (fun c hc => by have := hused_t c hc; omega) (by omega)
    set t1 := (Memory.spec 0).clientState t
      (iterate gcMarkStep ((n, m2), i + 1) (G.degree v) (graphOffset G v.val))
    have hmex := gcMex_spec (stamp := i + 1) G v col_i hmark.1
    set c_v := mexPos (neighborColors G col_i v)
    have htake : (welshPowellOrder G).take (i + 1) = (welshPowellOrder G).take i ++ [v] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlo]; rfl
    have hg_append : ∀ (l₁ l₂ : List (Fin n)) (f : Fin n → Option ℕ) (st : ℕ),
        (greedyLoop G (l₁ ++ l₂) f st).1 =
          (greedyLoop G l₂ (greedyLoop G l₁ f st).1 (greedyLoop G l₁ f st).2).1 := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ f st; rfl
      | cons x xs ih₁ => intro l₂ f st; exact ih₁ l₂ _ _
    have hstep_eq : ((Memory.spec 0).clientState t (wpColorStep ((n, m2), i))) =
        ⟨Function.update t1.mem (gcColBase n m2 + v.val) c_v, t1.frontier⟩ := by
      rw [wpColorStep_def]; dsimp only
      rw [clientState_bind_read, hord_t i hi, clientState_bind_read,
        hoff_t _ (Nat.le_of_lt v.isLt), clientState_bind_read,
        show gcOffBase + v.val + 1 = gcOffBase + (v.val + 1) by omega,
        hoff_t _ (by have := v.isLt; omega), graphOffset_succ G v.isLt,
        show graphOffset G v.val + G.degree v - graphOffset G v.val = G.degree v by omega,
        clientState_bind]
      dsimp only [t1]
      rw [clientState_bind, clientState_iterate_eq_of _ _ (fun _ s => gcMexStep_state _ s),
        hmex, clientState_bind_write, clientState_pure]
    have hcol_le_n : ∀ u c, Function.update col_i v (some c_v) u = some c → 1 ≤ c ∧ c ≤ n := by
      intro u c hu
      by_cases huv : u = v
      · subst huv; rw [Function.update_self] at hu; obtain rfl := Option.some.inj hu
        have hlt_n : G.degree v < n := by simpa using G.degree_lt_card_verts v
        have hc1 := one_le_mexPos (neighborColors G col_i v)
        have hc2 := (mexPos_le_card_add_one _).trans
          (Nat.add_le_add_right (card_neighborColors_le_degree G col_i v) 1)
        exact ⟨hc1, by omega⟩
      · rw [Function.update_of_ne huv] at hu; exact hle_t u c hu
    rw [iterate, clientState_bind, clientResult_wpColorStep]
    refine ih (i + 1) _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ w
    · intro u hu; rw [hstep_eq]; dsimp only
      rw [Function.update_of_ne (by wp_omega), hmark.2 _ (Or.inl (by wp_omega))]; exact hoff_t u hu
    · intro u j hj; rw [hstep_eq]; dsimp only
      have hlt_m2 : graphOffset G u.val + j < m2 := (graphOffset_add_lt G u hj).trans_le hm2
      rw [Function.update_of_ne (by wp_omega), hmark.2 _ (Or.inl (by wp_omega))]
      exact hadj_t u j hj
    · intro u hu; rw [hstep_eq]; dsimp only
      rw [Function.update_of_ne (by wp_omega), hmark.2 _ (Or.inr (by wp_omega))]
      exact hord_t u hu
    · intro u; rw [hstep_eq, htake, hg_append, greedyLoop_cons, greedyLoop_nil]; dsimp only
      change Function.update t1.mem (gcColBase n m2 + v.val) c_v (gcColBase n m2 + u.val) =
        (Function.update col_i v (some c_v) u).getD 0
      by_cases huv : u = v
      · subst huv; rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne (by intro h; apply huv; exact Fin.ext (by omega)),
          Function.update_of_ne huv, hmark.2 _ (Or.inl (by wp_omega)), hcol_t u]
    · rw [htake, hg_append, greedyLoop_cons, greedyLoop_nil]; dsimp only; exact hcol_le_n
    · intro c hc; rw [hstep_eq]; dsimp only
      rw [Function.update_of_ne (by wp_omega)]
      by_cases hc1 : 1 ≤ c
      · by_cases hmem : c ∈ neighborColors G col_i v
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
              rw [gcMarkStep_def]; dsimp only
              rw [clientState_bind_read, clientState_bind_read]
              split_ifs with hne
              · rw [clientState_bind_write, clientState_pure]
                dsimp only at hne ⊢
                rw [Function.update_of_ne (by omega)]
                exact hs'
              · exact hs')
            (G.degree v) (graphOffset G v.val) t rfl
        rw [h0]; exact (hused_t 0 hc).trans (by omega)

theorem wpMain_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {st : Memory.State} (hfr : st.frontier = gcColBase n (2 * G.edgeFinset.card))
    (hoff : ∀ u ≤ n, st.mem (gcOffBase + u) = graphOffset G u)
    (hadj : ∀ u : Fin n, ∀ j (hj : j < (graphAdjList G u).length),
      st.mem (gcAdjBase n + (graphOffset G u.val + j)) = ((graphAdjList G u)[j]'hj).val) :
    ∀ w : Fin n, ((Memory.spec 0).clientState st (wpMain (n, 2 * G.edgeFinset.card))).mem
      (gcColBase n (2 * G.edgeFinset.card) + w.val) = welshPowellColoring G w := by
  set m2 := 2 * G.edgeFinset.card
  rw [wpMain_def]
  dsimp only
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
    clientState_bind, clientState_bind, clientState_pure]
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (wpScratch n))
  have hf1 := fillRange_spec (gcColBase n m2) 0 n s1
  set s2 := (Memory.spec 0).clientState s1 (fillRange ((gcColBase n m2, 0), n))
  have hf2 := fillRange_spec (gcUsedBase n m2) 0 (n + 1) s2
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((gcUsedBase n m2, 0), n + 1))
  have hs1_pres : ∀ a < gcColBase n m2, s1.mem a = st.mem a := fun a ha => by
    dsimp only [s1]
    exact clear_of_not_owns fun hown => by have : st.frontier ≤ a := hown.1; omega
  have hs3_pres : ∀ a < gcColBase n m2, s3.mem a = st.mem a := fun a ha => by
    rw [hf2.2 _ (Or.inl (by wp_omega)), hf1.2 _ (Or.inl (by wp_omega)), hs1_pres a ha]
  have hinit := wpInitOrder_spec (n := n) (m2 := m2) s3
  set s4 := (Memory.spec 0).clientState s3 (iterate wpInitOrderStep (n, m2) n 0)
  have hord5 := wpInsertOuter_loop_spec G
    (fun u hu => by rw [hinit.2 _ (by wp_omega), hs3_pres _ (by wp_omega)]; exact hoff u hu)
    hinit.1 n 0 s4 (Nat.zero_add n)
    (fun u hu => by rw [hinit.2 _ (by wp_omega), hs3_pres _ (by wp_omega)]; exact hoff u hu)
    (fun u hu => by omega) (fun u _ hu => hinit.1 u hu)
  set s5 := (Memory.spec 0).clientState s4 (iterate wpInsertOuter (n, m2) n 0)
  have hs5_pres : ∀ a < gcColBase n m2, s5.mem a = st.mem a := fun a ha => by
    rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) a
      (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
      hinit.2 _ (by wp_omega), hs3_pres a ha]
  refine wpColorLoop_spec G (m2 := m2) le_rfl
    (fun u hu => by rw [hs5_pres _ (by wp_omega)]; exact hoff u hu)
    (fun u j hj => by
      rw [hs5_pres _ (by have := graphOffset_add_lt G u hj; wp_omega)]; exact hadj u j hj)
    hord5
    (fun u hu => by
      rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) (gcColBase n m2 + u)
        (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
        hinit.2 _ (by wp_omega), hf2.2 _ (Or.inl (by wp_omega)), hf1.1 u hu])
    (fun c hc => by
      rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) (gcUsedBase n m2 + c)
        (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
        hinit.2 _ (by wp_omega), hf2.1 c (by omega)])
    n 0 s5 (Nat.zero_add n)
    (fun u hu => by rw [hs5_pres _ (by wp_omega)]; exact hoff u hu)
    (fun u j hj => by
      rw [hs5_pres _ (by have := graphOffset_add_lt G u hj; wp_omega)]; exact hadj u j hj)
    hord5
    (fun w => by
      rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) (gcColBase n m2 + w.val)
        (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
        hinit.2 _ (by wp_omega), hf2.2 _ (Or.inl (by wp_omega)), hf1.1 w.val w.isLt]; rfl)
    (fun _ _ h => by cases h)
    (fun c hc => by
      rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) (gcUsedBase n m2 + c)
        (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
        hinit.2 _ (by wp_omega), hf2.1 c (by omega)])

private theorem memoryCost_wpShiftStep_le (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (wpShiftStep d) s ≤ 7 := by
  rw [wpShiftStep_def]
  refine (memoryCost_read_bind_le (k := 6) fun _ _ =>
    memoryCost_ite_le
      ((memoryCost_read_bind_le (k := 5) fun _ _ =>
        (memoryCost_read_bind_le (k := 4) fun _ _ =>
          (memoryCost_read_bind_le (k := 3) fun _ _ =>
            (memoryCost_read_bind_le (k := 2) fun _ _ =>
              (memoryCost_read_bind_le (k := 1) fun _ _ =>
                memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => by simp) (by simp)).trans
              (by omega)).trans (by omega)).trans (by omega)).trans (by omega)).trans
        (by omega))
      (by simp)).trans (by omega)

private theorem memoryCost_wpInsertLoop_le (n m2 : ℕ) :
    ∀ rem i t, i + rem ≤ n →
      memoryCost (iterate wpInsertOuter (n, m2) rem i) t ≤ (7 * n + 2) * rem := by
  intro rem
  induction rem with
  | zero => intro i t _; simp [iterate]
  | succ rem ih =>
    intro i t hik
    rw [iterate, memoryCost_bind', clientResult_wpInsertOuter]
    dsimp only
    have hstep : memoryCost (wpInsertOuter ((n, m2), i)) t ≤ 7 * n + 2 := by
      rw [wpInsertOuter_def]; dsimp only
      refine (memoryCost_read_bind_le (k := 7 * n + 1) fun key _ =>
        (memoryCost_bind_le (k₁ := 7 * n) (k₂ := 1)
          ((memoryCost_iterate_le_of wpShiftStep 7 ((n, m2), key)
            (fun a s => memoryCost_wpShiftStep_le _ s) _ _ _).trans
            (Nat.mul_le_mul_left 7 (by omega)))
          (fun _ _ => memoryCost_write_bind_le (k := 0) fun _ _ => by simp)).trans
        (by omega)).trans (by omega)
    exact (Nat.add_le_add hstep (ih (i + 1) _ (by omega))).trans (by ring_nf; omega)

private theorem memoryCost_read_bind_eq {α : Type} (a : ℕ) (q : ℕ → Memory.Prog α)
    (s : Memory.State) :
    memoryCost (Memory.read a >>= q) s = 1 + memoryCost (q (s.mem a)) s := by
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]

private theorem gcMex_snd_le {n m2 stamp : ℕ} :
    ∀ rem p t, p.1 ≤ n → p.2 ≤ n →
      ((Memory.spec 0).clientResult t (iterate gcMexStep ((n, m2), stamp) rem p)).2 ≤ n
  | 0, p, _, _, hp2 => hp2
  | rem + 1, p, t, hp1, hp2 => by
    rw [iterate, clientResult_bind, gcMexStep_state]
    refine gcMex_snd_le rem _ t ?_ ?_ <;>
    · rw [gcMexStep_def]; dsimp only; rw [clientResult_bind_read]; split_ifs
      · rw [clientResult_bind_read]; split_ifs with hlt <;> simp only [clientResult_pure]
        · omega
        · exact hp1
      · simp only [clientResult_pure]; first | exact hp1 | exact hp2

private theorem memoryCost_wpColorLoop_le {n m2 : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hm2 : m2 = 2 * G.edgeFinset.card) :
    ∀ rem i t, i + rem = n →
      (∀ u ≤ n, t.mem (gcOffBase + u) = graphOffset G u) →
      (∀ idx < m2, t.mem (gcAdjBase n + idx) < n) →
      (∀ u (hu : u < n), t.mem (wpOrderBase n m2 + u) = ((welshPowellOrder G)[u]'(by
        rw [length_welshPowellOrder]; exact hu)).val) →
      (∀ u < n, t.mem (gcColBase n m2 + u) ≤ n) →
      memoryCost (iterate wpColorStep (n, m2) rem i) t ≤
        6 * rem + 5 * (((welshPowellOrder G).drop i).map fun v => G.degree v).sum := by
  intro rem
  induction rem with
  | zero => intro i t _ _ _ _ _; simp [iterate]
  | succ rem ih =>
    intro i t hik hoff_t hadj_t hord_t hcol_t
    have hi : i < n := by omega
    have hlo : i < (welshPowellOrder G).length := by rw [length_welshPowellOrder]; exact hi
    set v := (welshPowellOrder G)[i]'hlo
    have hdrop : (welshPowellOrder G).drop i = v :: (welshPowellOrder G).drop (i + 1) :=
      List.drop_eq_getElem_cons hlo
    rw [hdrop, List.map_cons, List.sum_cons]
    have hv_mem : t.mem (wpOrderBase n m2 + i) = v.val := hord_t i hi
    have hstart : t.mem (gcOffBase + v.val) = graphOffset G v.val := hoff_t _ (Nat.le_of_lt v.isLt)
    have hstop : t.mem (gcOffBase + v.val + 1) = graphOffset G v.val + G.degree v := by
      rw [show gcOffBase + v.val + 1 = gcOffBase + (v.val + 1) by omega,
        hoff_t _ (by have := v.isLt; omega), graphOffset_succ G v.isLt]
    have hstep_cost : memoryCost (wpColorStep ((n, m2), i)) t ≤ 6 + 5 * G.degree v := by
      rw [wpColorStep_def]; dsimp only
      rw [memoryCost_read_bind_eq, hv_mem, memoryCost_read_bind_eq, hstart,
        memoryCost_read_bind_eq, hstop,
        show graphOffset G v.val + G.degree v - graphOffset G v.val = G.degree v by omega]
      change 1 + (1 + (1 + memoryCost (do
          let _ ← iterate gcMarkStep ((n, m2), i + 1) (G.degree v) (graphOffset G v.val)
          let mex ← iterate gcMexStep ((n, m2), i + 1) (G.degree v + 1) (1, 0)
          Memory.write (gcColBase n m2 + v.val) mex.2
          pure (i + 1)) t)) ≤ 6 + 5 * G.degree v
      have hb : memoryCost (do
          let _ ← iterate gcMarkStep ((n, m2), i + 1) (G.degree v) (graphOffset G v.val)
          let mex ← iterate gcMexStep ((n, m2), i + 1) (G.degree v + 1) (1, 0)
          Memory.write (gcColBase n m2 + v.val) mex.2
          pure (i + 1)) t ≤ 3 * G.degree v + (2 * (G.degree v + 1) + 1) :=
        memoryCost_bind_le
          (memoryCost_iterate_le_of gcMarkStep 3 ((n, m2), i + 1)
            (fun a s => memoryCost_gcMarkStep_le _ s) _ _ _)
          fun _ _ => memoryCost_bind_le
            (memoryCost_iterate_le_of gcMexStep 2 ((n, m2), i + 1)
              (fun a s => memoryCost_gcMexStep_le _ s) _ _ _)
            fun _ _ => memoryCost_write_bind_le (k := 0) fun _ _ => by simp
      omega
    have hmono_t : ∀ u < n, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1) := fun u hu => by
      rw [hoff_t u (by omega), show gcOffBase + u + 1 = gcOffBase + (u + 1) by omega,
        hoff_t (u + 1) (by omega)]
      exact graphOffset_mono G (by omega)
    have hoff_n : t.mem (gcOffBase + n) ≤ m2 := by
      rw [hoff_t n le_rfl, graphOffset_n, hm2]
    have hv_lt : t.mem (wpOrderBase n m2 + i) < n := by rw [hv_mem]; exact v.isLt
    have hle_off : t.mem (gcOffBase + t.mem (wpOrderBase n m2 + i)) ≤
        t.mem (gcOffBase + t.mem (wpOrderBase n m2 + i) + 1) := hmono_t _ hv_lt
    have hstop_le : t.mem (gcOffBase + t.mem (wpOrderBase n m2 + i) + 1) ≤ m2 := by
      rw [hv_mem, hstop, ← graphOffset_succ G v.isLt, hm2]; exact graphOffset_le G _
    have hpres_lt : ∀ a < gcColBase n m2,
        ((Memory.spec 0).clientState t (wpColorStep ((n, m2), i))).mem a = t.mem a := fun a ha =>
      preservesAt_wpColorStep _ t (Or.inl ha) hv_lt hle_off hstop_le hadj_t hcol_t
    have hcol_next : ∀ u < n, ((Memory.spec 0).clientState t (wpColorStep ((n, m2), i))).mem
        (gcColBase n m2 + u) ≤ n := fun u hu => by
      rw [wpColorStep_def]; dsimp only
      rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind, clientState_bind,
        clientState_iterate_eq_of _ _ (fun _ s => gcMexStep_state _ s),
        clientState_bind_write, clientState_pure]
      dsimp only
      by_cases huv : u = t.mem (wpOrderBase n m2 + i)
      · rw [← huv, Function.update_self]
        exact gcMex_snd_le _ (1, 0) _ (by omega) (by omega)
      · rw [Function.update_of_ne (by wp_omega)]
        have hmark_inv : ∀ rem idx s',
            idx + rem ≤ t.mem (gcOffBase + t.mem (wpOrderBase n m2 + i) + 1) →
            (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) →
            (∀ w < n, s'.mem (gcColBase n m2 + w) ≤ n) →
            ((Memory.spec 0).clientState s' (iterate gcMarkStep ((n, m2), i + 1) rem idx)).mem
              (gcColBase n m2 + u) ≤ n := by
          intro r
          induction r with
          | zero => intro idx s' _ _ hc'; exact hc' u hu
          | succ r ih_r =>
            intro idx s' hsum ha' hc'
            rw [iterate, clientState_bind, clientResult_gcMarkStep]
            have hidx_lt : idx < m2 := by omega
            have hu_lt := ha' idx hidx_lt
            exact ih_r (idx + 1) _ (by omega)
              (fun idx' hidx' => by
                rw [preservesAt_gcMarkStep _ s' (Or.inl (by wp_omega)) (hc' _ hu_lt)]
                exact ha' idx' hidx')
              (fun w hw => by
                rw [preservesAt_gcMarkStep _ s' (Or.inl (by wp_omega)) (hc' _ hu_lt)]
                exact hc' w hw)
        exact hmark_inv _ _ t (by omega) hadj_t hcol_t
    rw [iterate, memoryCost_bind', clientResult_wpColorStep]
    dsimp only
    have hih := ih (i + 1) ((Memory.spec 0).clientState t (wpColorStep ((n, m2), i))) (by omega)
      (fun u hu => by rw [hpres_lt _ (by wp_omega)]; exact hoff_t u hu)
      (fun idx hidx => by rw [hpres_lt _ (by wp_omega)]; exact hadj_t idx hidx)
      (fun u hu => by
        rw [preservesAt_wpColorStep _ t (Or.inr (Or.inr (by wp_omega))) hv_lt hle_off
          hstop_le hadj_t hcol_t]
        exact hord_t u hu)
      hcol_next
    omega

private theorem memoryCost_wpInitOrder_le (n m2 : ℕ) (k i : ℕ) (t : Memory.State) :
    memoryCost (iterate wpInitOrderStep (n, m2) k i) t ≤ k := by
  refine (memoryCost_iterate_le_of wpInitOrderStep 1 (n, m2) (fun _ _ => ?_) k i t).trans
    (by omega)
  rw [wpInitOrderStep_def]; dsimp only
  exact memoryCost_write_bind_le (k := 0) fun _ _ => by simp

private theorem memoryCost_wpProg_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let st := Memory.State.init (encodeSimpleGraphCSR G)
    memoryCost (wpProg ()) st ≤ 21 * (n ^ 2 + G.edgeFinset.card + 1) := by
  dsimp only
  set st := Memory.State.init (encodeSimpleGraphCSR G)
  set m2 := 2 * G.edgeFinset.card
  have h1 : st.mem 1 = n := by
    simp [st, Memory.State.init, encodeSimpleGraphCSR_def]
  have h2 : st.mem 2 = m2 := by
    simp [st, Memory.State.init, encodeSimpleGraphCSR_def, m2]
  have hfr : st.frontier = gcColBase n m2 := by
    simp [st, Memory.State.init, length_encodeSimpleGraphCSR, gcColBase_def, m2]
  rw [wpProg_def]
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h1,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h2]
  rw [wpMain_def]
  dsimp only
  rw [memoryCost_bind', memoryCost_alloc]
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (wpScratch n))
  rw [memoryCost_bind']
  set s2 := (Memory.spec 0).clientState s1 (fillRange ((gcColBase n m2, 0), n))
  rw [memoryCost_bind']
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((gcUsedBase n m2, 0), n + 1))
  rw [memoryCost_bind']
  set s4 := (Memory.spec 0).clientState s3 (iterate wpInitOrderStep (n, m2) n 0)
  rw [memoryCost_bind']
  set s5 := (Memory.spec 0).clientState s4 (iterate wpInsertOuter (n, m2) n 0)
  rw [memoryCost_bind']
  have hf1 := fillRange_spec (gcColBase n m2) 0 n s1
  have hf2 := fillRange_spec (gcUsedBase n m2) 0 (n + 1) s2
  have hs1_pres : ∀ a < gcColBase n m2, s1.mem a = st.mem a := fun a ha => by
    dsimp only [s1]
    exact clear_of_not_owns fun hown => by have : st.frontier ≤ a := hown.1; omega
  have hs3_pres : ∀ a < gcColBase n m2, s3.mem a = st.mem a := fun a ha => by
    rw [hf2.2 _ (Or.inl (by wp_omega)), hf1.2 _ (Or.inl (by wp_omega)), hs1_pres a ha]
  have hinit := wpInitOrder_spec (n := n) (m2 := m2) s3
  have hs4_off : ∀ u ≤ n, s4.mem (gcOffBase + u) = graphOffset G u := fun u hu => by
    rw [hinit.2 _ (by wp_omega), hs3_pres _ (by wp_omega)]
    exact gcInit_mem_off G hu
  have hord5 := wpInsertOuter_loop_spec G hs4_off hinit.1 n 0 s4 (Nat.zero_add n) hs4_off
    (fun u hu => by omega) (fun u _ hu => hinit.1 u hu)
  have hs5_pres : ∀ a < gcColBase n m2, s5.mem a = st.mem a := fun a ha => by
    rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) a
      (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
      hinit.2 _ (by wp_omega), hs3_pres a ha]
  have hs5_off : ∀ u ≤ n, s5.mem (gcOffBase + u) = graphOffset G u := fun u hu => by
    rw [hs5_pres _ (by wp_omega)]; exact gcInit_mem_off G hu
  have hs5_adj : ∀ idx < m2, s5.mem (gcAdjBase n + idx) < n := fun idx hidx => by
    rw [hs5_pres _ (by wp_omega)]
    have hidx' : idx < (graphFlatAdj G).length := by rw [length_graphFlatAdj]; exact hidx
    change (if gcAdjBase n + idx = 0 then (encodeSimpleGraphCSR G).length
      else (encodeSimpleGraphCSR G).getD (gcAdjBase n + idx - 1) 0) < n
    rw [ite_eq_right (by wp_omega), encodeSimpleGraphCSR_def]
    have hpre : (n :: (2 * G.edgeFinset.card) :: (List.range (n + 1)).map (graphOffset G)).length =
        n + 3 := by simp
    have hget : (n :: (2 * G.edgeFinset.card) ::
        (List.range (n + 1)).map (graphOffset G) ++ graphFlatAdj G).getD (gcAdjBase n + idx - 1) 0 =
        (graphFlatAdj G).getD idx 0 := by
      have hsub : gcAdjBase n + idx - 1 = (n + 3) + idx := by wp_omega
      rw [hsub, ← hpre, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
    simp only [graphFlatAdj_def] at hidx' ⊢
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp (List.getElem_mem hidx')
    obtain ⟨v, _, hv_eq⟩ := List.mem_map.mp hu
    rw [← hv_eq]
    exact v.isLt
  have hs5_col : ∀ u < n, s5.mem (gcColBase n m2 + u) ≤ n := fun u hu => by
    rw [iterate_stepInv_mem_eq wpInsertOuter (n, m2) (gcColBase n m2 + u)
      (fun _ t => preservesAt_wpInsertOuter _ t (Or.inl (by wp_omega))),
      hinit.2 _ (by wp_omega), hf2.2 _ (Or.inl (by wp_omega)), hf1.1 u hu]
    exact Nat.zero_le _
  have hc_color := memoryCost_wpColorLoop_le G (m2 := m2) rfl n 0 s5 (Nat.zero_add n)
    hs5_off hs5_adj hord5 hs5_col
  have hsum_deg : (((welshPowellOrder G).drop 0).map fun v => G.degree v).sum = m2 := by
    rw [List.drop_zero, ((welshPowellOrder_perm G).map _).sum_eq, ← Fin.sum_univ_def,
      G.sum_degrees_eq_twice_card_edges]
  rw [hsum_deg] at hc_color
  have hc_f1 := memoryCost_fillRange_le (gcColBase n m2) 0 n s1
  have hc_f2 := memoryCost_fillRange_le (gcUsedBase n m2) 0 (n + 1) s2
  have hc_init := memoryCost_wpInitOrder_le n m2 n 0 s3
  have hc_ins := memoryCost_wpInsertLoop_le n m2 n 0 s4 (Nat.zero_add n).le
  have hc_pure : memoryCost (pure 0 : Memory.Prog ℕ)
      ((Memory.spec 0).clientState s5 (iterate wpColorStep (n, m2) n 0)) = 0 := by simp
  have hn_sq : n ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self n
  simp only [wpScratch_def] at *; dsimp only [m2] at *
  nlinarith

/-- **Uniform `O(n² + m)` Word-RAM realization of Algorithm 2 (Welsh–Powell)** (`main.tex:346-363`):
a single uniform flat program over `Basis.exact` that, on the CSR adjacency-list encoding
`encodeSimpleGraphCSR G` of any `G : SimpleGraph (Fin n)`, halts within
`C * (n ^ 2 + G.edgeFinset.card + 1)` instructions at every word width fitting
`greedyColoringWordBound n G.edgeFinset.card`, storing the exact `welshPowellColoring G` in
memory at `gcColBase n (2 * G.edgeFinset.card) + v.val`. -/
theorem exists_welshPowell_wordRAM_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        Fits w (greedyColoringWordBound n G.edgeFinset.card) →
        ∃ (y : Data R) (steps res : ℕ),
          Runs w prog (State.init (encodeSimpleGraphCSR G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n ^ 2 + G.edgeFinset.card + 1) ∧
          ∀ v : Fin n,
            y.mem (gcColBase n (2 * G.edgeFinset.card) + v.val) = welshPowellColoring G v := by
  obtain ⟨R, C₀, pc, prog, frontier, _, hprog⟩ :=
    wpProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 22 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n w G _ hw
  set st := Memory.State.init (encodeSimpleGraphCSR G)
  set m2 := 2 * G.edgeFinset.card
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeSimpleGraphCSR_def]
  have h2 : st.mem 2 = m2 := by simp [st, Memory.State.init, encodeSimpleGraphCSR_def, m2]
  have hfr : st.frontier = gcColBase n m2 := by
    simp [st, Memory.State.init, length_encodeSimpleGraphCSR, gcColBase_def, m2]
  have hlen : (encodeSimpleGraphCSR G).length + 1 ≤
      greedyColoringWordBound n G.edgeFinset.card := by
    rw [length_encodeSimpleGraphCSR]; wp_omega
  have hw2 : Fits w (gcWorkspace2 n m2) := hw.of_le (by dsimp [m2]; wp_omega)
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
    rw [ite_eq_right (by wp_omega), encodeSimpleGraphCSR_def]
    have hpre : (n :: (2 * G.edgeFinset.card) :: (List.range (n + 1)).map (graphOffset G)).length =
        n + 3 := by simp
    have hget : (n :: (2 * G.edgeFinset.card) ::
        (List.range (n + 1)).map (graphOffset G) ++ graphFlatAdj G).getD (gcAdjBase n + idx - 1) 0 =
        (graphFlatAdj G).getD idx 0 := by
      have hsub : gcAdjBase n + idx - 1 = (n + 3) + idx := by wp_omega
      rw [hsub, ← hpre, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
    simp only [graphFlatAdj_def] at hidx' ⊢
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp (List.getElem_mem hidx')
    obtain ⟨v, _, hv_eq⟩ := List.mem_map.mp hu
    rw [← hv_eq]
    exact v.isLt
  have hvh : (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (wpProg ())) := by
    rw [wpProg_def]
    refine validHistory_read_bind (by rw [hfr]; wp_omega) ?_
    refine validHistory_read_bind (by rw [hfr]; wp_omega) ?_
    rw [h1, h2]
    exact validHistory_wpMain hwf hfr hw2 hmono hoff hadj
  have hsafe : Fits w (gcWorkspace2 (st.mem 1) (st.mem 2)) ∧
      Fits w (st.frontier + wpScratch (st.mem 1)) ∧
      gcColBase (st.mem 1) (st.mem 2) ≤ st.frontier ∧
      (∀ u < st.mem 1, st.mem (gcOffBase + u) ≤ st.mem (gcOffBase + u + 1)) ∧
      st.mem (gcOffBase + st.mem 1) ≤ st.mem 2 ∧
      (∀ idx < st.mem 2, st.mem (gcAdjBase (st.mem 1) + idx) < st.mem 1) := by
    rw [h1, h2, hfr]
    exact ⟨hw2, hw2.of_le (by wp_omega), le_rfl, hmono, hoff, hadj⟩
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeSimpleGraphCSR G) (fun j => Fin.elim0 j) (Nat.zero_le _)
      (hw.of_le hlen) (inputFits_encodeSimpleGraphCSR G hw) hsafe hvh
  rw [clientState_width w (wpProg ())] at hmem
  rw [clientResult_width w (wpProg ())] at hhalt
  have hst_eq : (Memory.spec 0).clientState st (wpProg ()) =
      (Memory.spec 0).clientState st (wpMain (n, m2)) := by
    rw [wpProg_def]; dsimp only; rw [clientState_bind_read, clientState_bind_read, h1, h2]
  have hymem : y.mem = ((Memory.spec 0).clientState st (wpMain (n, m2))).mem := by
    rw [← hst_eq]; exact congrArg Memory.State.mem hmem
  have hmc : memoryCost (wpProg ()) (Memory.State.init (encodeSimpleGraphCSR G)) ≤
      21 * (n ^ 2 + G.edgeFinset.card + 1) := memoryCost_wpProg_le G
  refine ⟨y, steps, _, hruns, hhalt, ?_, fun v => ?_⟩
  · calc steps + 1
        ≤ C₀ * (memoryCost (wpProg ()) (Memory.State.init (encodeSimpleGraphCSR G)) + 0 + 1) + 1 :=
          hbound
      _ ≤ C₀ * (21 * (n ^ 2 + G.edgeFinset.card + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
      _ ≤ (22 * C₀ + 2) * (n ^ 2 + G.edgeFinset.card + 1) := by nlinarith
  · rw [hymem]
    exact wpMain_spec G hfr (fun u hu => gcInit_mem_off G hu) (fun u j hj => gcInit_mem_adj G u hj)
      v

end WelshPowellSpec

end Papers.arxiv_2601_06737


