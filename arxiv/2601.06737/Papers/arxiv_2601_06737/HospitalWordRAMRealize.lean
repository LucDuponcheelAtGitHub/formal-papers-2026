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

public import Papers.arxiv_2601_06737.HospitalWordRAMBfs
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loop Invariants, Realization, and History Validity for `O(VE)` Bipartite Matching

Proves loop invariants for seeding (`hbSeedLoop_pres`), BFS (`hbBfsWhile_pres`), and
augmenting-path reversal (`HbAugInv`, `hbAugWhile_pres`), compiles `hbPhaseStep`, `hbMain`, and
`hbProg` to `Basis.exact` (`hbProg_realizes`), and establishes memory-history validity
(`validHistory_hbMain`).
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.WordRAM.EdmondsKarp (ekBound fillRange fillRange_realizes fillRange_spec
  validHistory_fillRange)
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section HospitalWordRAMRealize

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

private theorem hb_clientResult_alloc (w : ℕ) (s : Memory.State) (k : ℕ) :
    (Memory.spec w).clientResult s (Memory.alloc k) = s.frontier := rfl

private theorem hb_clientState_alloc (w : ℕ) (s : Memory.State) (k : ℕ) :
    (Memory.spec w).clientState s (Memory.alloc k) =
      ⟨clear s.mem s.frontier k, s.frontier + k⟩ := rfl

/-- Number of left vertices currently matched in `t`. -/
@[expose]
def hbMatchedL (n m : ℕ) (t : Memory.State) : ℕ :=
  (Finset.univ.filter fun q : Fin n => t.mem (hbMatchLBase n m + q.val) < m).card

theorem hbMatchedL_def (n m : ℕ) (t : Memory.State) :
    hbMatchedL n m t =
      (Finset.univ.filter fun q : Fin n => t.mem (hbMatchLBase n m + q.val) < m).card := rfl

theorem hbMatchedL_le (n m : ℕ) (t : Memory.State) : hbMatchedL n m t ≤ n := by
  rw [hbMatchedL_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-! ### Seed Loop Invariant -/

theorem hbSeedStep_vis_extra {n m phase p qTail : ℕ} {t : Memory.State} (hp : p < n) :
    let t' := (Memory.spec 0).clientState t (hbSeedStep (((n, m), phase), (p, qTail)))
    (∀ b < m, t'.mem (hbVisBBase n m + b) = t.mem (hbVisBBase n m + b)) ∧
      (∀ q < n, t'.mem (hbVisPBase n m + q) =
        if q = p ∧ t.mem (hbMatchLBase n m + p) = m then phase
        else t.mem (hbVisPBase n m + q)) := by
  dsimp only
  rw [hbSeedStep_def]; dsimp only
  rw [clientState_bind_read]
  split_ifs with hmp
  · rw [clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]
    dsimp only
    refine ⟨fun b hb => by
        rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr),
          Function.update_of_ne (by hb_addr)],
      fun q hq => ?_⟩
    rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr)]
    by_cases hqp : q = p
    · subst hqp; simp [hmp, Function.update_self]
    · rw [Function.update_of_ne (by omega)]; simp [hqp]
  · rw [clientState_pure]
    exact ⟨fun _ _ => rfl, fun q _ => by simp [hmp]⟩

theorem hbSeedLoop_pres {n m round : ℕ} :
    ∀ k p qTail (t0 : Memory.State),
      p + k ≤ n →
      HbMatchExcept n m m t0 →
      (∀ q < n, t0.mem (hbVisPBase n m + q) ≤ round) ∨
        (∀ q < n, t0.mem (hbVisPBase n m + q) ≤ round + 1) →
      (∀ q < n, t0.mem (hbVisPBase n m + q) = round + 1 → q < p) →
      (∀ b < m, t0.mem (hbVisBBase n m + b) ≤ round) →
      HbQueueInv n m (round + 1) qTail t0 →
      (∀ idx < qTail, t0.mem (hbQueueBase n m + idx) < p) →
      (∀ q < p, t0.mem (hbMatchLBase n m + q) = m →
        t0.mem (hbVisPBase n m + q) = round + 1) →
      let prog := iterate hbSeedStep ((n, m), round + 1) k (p, qTail)
      let res := (Memory.spec 0).clientResult t0 prog
      let t' := (Memory.spec 0).clientState t0 prog
      res.1 = p + k ∧ res.2 ≤ p + k ∧
        HbMatchExcept n m m t' ∧
        HbQueueInv n m (round + 1) res.2 t' ∧
        (∀ q < n, t'.mem (hbVisPBase n m + q) ≤ round + 1) ∧
        (∀ b < m, t'.mem (hbVisBBase n m + b) ≤ round) ∧
        (∀ q < p + k, t'.mem (hbMatchLBase n m + q) = m →
          t'.mem (hbVisPBase n m + q) = round + 1) ∧
        (∀ a < hbVisPBase n m, t'.mem a = t0.mem a) := by
  intro k
  induction k with
  | zero =>
    intro p qTail t0 _ hm hvp_le hvis hvb_le hqi hqlt hseeded
    dsimp only; simp only [iterate, clientResult_pure]
    have hvp1 : ∀ q < n, t0.mem (hbVisPBase n m + q) ≤ round + 1 := by
      rcases hvp_le with h | h
      · exact fun q hq => (h q hq).trans (Nat.le_succ _)
      · exact h
    have hqt_le : qTail ≤ p := by
      have hsub : (Finset.univ.filter fun q : Fin n =>
          t0.mem (hbVisPBase n m + q.val) = round + 1) ⊆
          Finset.univ.filter fun q : Fin n => q.val < p := fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hvis q.val q.isLt hq
      have hfin : (Finset.univ.filter fun q : Fin n => q.val < p).card ≤ p := by
        calc (Finset.univ.filter fun q : Fin n => q.val < p).card
            = ((Finset.univ.filter fun q : Fin n => q.val < p).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range p).card := Finset.card_le_card (fun x hx => by
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
              rw [Finset.mem_filter] at hq; exact Finset.mem_range.mpr hq.2)
          _ = p := Finset.card_range p
      rw [HbQueueInv_def] at hqi
      have hcard := hqi.2.1
      have hcard_le := Finset.card_le_card hsub
      omega
    exact ⟨rfl, hqt_le, hm, hqi, hvp1, hvb_le, hseeded, fun _ _ => rfl⟩
  | succ k ih =>
    intro p qTail t0 hpk hm hvp_le hvis hvb_le hqi hqlt hseeded
    dsimp only
    rw [Nat.add_comm k 1, iterate_add, iterate_one, clientResult_bind, clientState_bind]
    have hp_lt : p < n := by omega
    have hstep := hbSeedStep_pres (phase := round + 1) hp_lt hm hvis hqi hqlt
    have hextra := hbSeedStep_vis_extra (m := m) (qTail := qTail)
      (phase := round + 1) (t := t0) hp_lt
    dsimp only at hstep hextra
    revert hstep hextra
    generalize (Memory.spec 0).clientResult t0 (hbSeedStep (((n, m), round + 1), (p, qTail))) =
      res1
    generalize (Memory.spec 0).clientState t0 (hbSeedStep (((n, m), round + 1), (p, qTail))) =
      t1
    intro hstep hextra
    rcases hstep with ⟨hr1, hr2, hm1, hvis1, hqi1, hqlt1, hpres1⟩
    rcases hextra with ⟨hvb1_eq, hvp1_eq⟩
    have hvp1_le : ∀ q < n, t1.mem (hbVisPBase n m + q) ≤ round + 1 := by
      intro q hq
      rw [hvp1_eq q hq]
      split_ifs
      · exact le_rfl
      · rcases hvp_le with h | h
        · exact (h q hq).trans (Nat.le_succ _)
        · exact h q hq
    have hvb1_le : ∀ b < m, t1.mem (hbVisBBase n m + b) ≤ round := fun b hb => by
      rw [hvb1_eq b hb]; exact hvb_le b hb
    have hseeded1 : ∀ q < p + 1, t1.mem (hbMatchLBase n m + q) = m →
        t1.mem (hbVisPBase n m + q) = round + 1 := by
      intro q hq hml
      have hml0 : t0.mem (hbMatchLBase n m + q) = m := by
        rw [← hpres1 _ (by hb_addr)]; exact hml
      rw [hvp1_eq q (by omega)]
      by_cases hqp : q = p
      · subst hqp; simp [hml0]
      · simp only [hqp, false_and, ↓reduceIte]
        exact hseeded q (by omega) hml0
    have hih := ih (p + 1) res1.2 t1 (by omega) hm1 (Or.inr hvp1_le)
      hvis1 hvb1_le hqi1 hqlt1 hseeded1
    have heq : (p + 1, res1.2) = res1 := Prod.ext hr1.symm rfl
    rw [heq] at hih
    rcases hih with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨by omega, by omega, h3, h4, h5, h6, by simpa only [Nat.add_assoc] using h7,
      fun a ha => (h8 a ha).trans (hpres1 a ha)⟩

theorem hbSeedInit_bfsInv {n m round : ℕ} {t : Memory.State}
    (hpsi : HbPhaseStateInv n m round t) :
    let seed := iterate hbSeedStep ((n, m), round + 1) n (0, 0)
    let res := (Memory.spec 0).clientResult t seed
    let t' := (Memory.spec 0).clientState t seed
    res.1 = n ∧ res.2 ≤ n ∧
      HbBfsLoopInv n m (round + 1) ((0, res.2), (m, n)) t' ∧
      (∀ q < n, t'.mem (hbMatchLBase n m + q) = m →
        t'.mem (hbVisPBase n m + q) = round + 1) ∧
      (∀ a < hbVisPBase n m, t'.mem a = t.mem a) := by
  rw [HbPhaseStateInv_def] at hpsi
  rcases hpsi with ⟨hm, hvp, hvb⟩
  have hqi0 : HbQueueInv n m (round + 1) 0 t := by
    rw [HbQueueInv_def]
    refine ⟨Nat.zero_le _, ?_, fun idx h => by omega, fun i1 h => by omega,
      fun idx h => by omega, fun p hp h => by have := hvp p hp; omega,
      fun idx h => by omega⟩
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    have := hvp q.val q.isLt
    omega
  have hloop := hbSeedLoop_pres n 0 0 t (by omega) hm (Or.inl hvp)
    (fun q hq hvq => by have := hvp q hq; omega) hvb hqi0 (fun idx h => by omega)
    (fun q h => by omega)
  dsimp only at hloop
  rcases hloop with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [Nat.zero_add] at h1 h2 h7
  refine ⟨h1, h2, ?_, h7, h8⟩
  rw [HbBfsLoopInv_def]
  exact ⟨Nat.zero_le _, le_rfl, Or.inr rfl, fun h => absurd h (Nat.lt_irrefl _),
    fun h => absurd h (Nat.lt_irrefl _), h3, h4, fun _ idx h _ _ _ => absurd h (Nat.not_lt_zero _),
    fun _ b hb hvb' => absurd hvb' (by have := h6 b hb; omega),
    fun b hb hvb' _ => absurd hvb' (by have := h6 b hb; omega),
    fun h => absurd h (Nat.lt_irrefl _), h5, fun b hb => (h6 b hb).trans (Nat.le_succ _)⟩

/-! ### BFS Loop Invariant and Safety -/

theorem hbBfsStep_fst_gt {n m phase : ℕ} {st : (ℕ × ℕ) × (ℕ × ℕ)} {t : Memory.State}
    (hqt : st.1.2 ≤ ((Memory.spec 0).clientResult t (hbBfsStep (((n, m), phase), st))).1.2)
    (hlt : st.1.1 < st.1.2) :
    st.1.1 < ((Memory.spec 0).clientResult t (hbBfsStep (((n, m), phase), st))).1.1 := by
  rw [hbBfsStep_def] at hqt ⊢
  dsimp only at hqt ⊢
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read, clientResult_bind]
    at hqt ⊢
  split_ifs at hqt ⊢ <;> rw [clientResult_pure] at hqt ⊢ <;> dsimp only at hqt ⊢ <;> omega

private theorem hbBfsNbrStep_pres_fp_le {n m phase p : ℕ} {st : (ℕ × ℕ) × (ℕ × ℕ)}
    {t : Memory.State} (hp : p < n) (hfp : st.2.2 ≤ n) :
    ((Memory.spec 0).clientResult t (hbBfsNbrStep ((((n, m), phase), p), st))).2.2 ≤ n := by
  rw [hbBfsNbrStep_def]; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read]
  by_cases hvb : t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + st.1.1)) = phase
  · simp only [hvb, ↓reduceIte, clientResult_pure]; exact hfp
  · simp only [hvb, ↓reduceIte]
    rw [clientResult_bind_write, clientResult_bind_read]; dsimp only
    by_cases hmb : (Function.update t.mem (hbVisBBase n m +
        t.mem (hbAdjLBase n m + st.1.1)) phase)
        (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1)) = n
    · simp only [hmb, ↓reduceIte]
      by_cases hfb : st.2.1 = m
      · simp only [hfb, ↓reduceIte, clientResult_pure]; exact hp.le
      · simp only [hfb, ↓reduceIte, clientResult_pure]; exact hfp
    · simp only [hmb, ↓reduceIte]
      rw [clientResult_bind_read]; dsimp only
      split_ifs
      · rw [clientResult_pure]; exact hfp
      · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]; exact hfp

private theorem hbBfsStep_pres_fp_le {n m phase : ℕ} {st : (ℕ × ℕ) × (ℕ × ℕ)}
    {t : Memory.State} (hinv : HbBfsLoopInv n m phase st t) (hlt : st.1.1 < st.1.2)
    (hfp : st.2.2 ≤ n) :
    ((Memory.spec 0).clientResult t (hbBfsStep (((n, m), phase), st))).2.2 ≤ n := by
  rw [HbBfsLoopInv_def, HbQueueInv_def] at hinv
  have hp : t.mem (hbQueueBase n m + st.1.1) < n := hinv.2.2.2.2.2.2.1.2.2.1 st.1.1 hlt
  rw [hbBfsStep_def]; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read, clientResult_bind]
  have hloop := iterate_invariant_of hbBfsNbrStep
    (((n, m), phase), t.mem (hbQueueBase n m + st.1.1))
    (fun _ q _ => q.2.2 ≤ n)
    (fun _ q s hq => hbBfsNbrStep_pres_fp_le hp hq)
    (a := ((t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)), st.1.2),
      (st.2.1, st.2.2)))
    (s := t)
    (n := t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) -
      t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)))
    hfp
  split_ifs <;> rw [clientResult_pure] <;> exact hloop

theorem hbBfsWhile_pres {n m phase : ℕ} :
    ∀ fuel st (t : Memory.State),
      HbBfsLoopInv n m phase st t →
      n - st.1.1 ≤ fuel →
      let prog := boundedWhile (fun _ st => st.1.1 < st.1.2) hbBfsStep ((n, m), phase) fuel st
      let res := (Memory.spec 0).clientResult t prog
      let t' := (Memory.spec 0).clientState t prog
      res.1.1 = res.1.2 ∧
        HbBfsLoopInv n m phase res t' ∧
        (∀ a < hbVisPBase n m, t'.mem a = t.mem a) ∧
        (∀ q < n, t.mem (hbVisPBase n m + q) = phase → t'.mem (hbVisPBase n m + q) = phase) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st t hinv hle
    have hinv_c := hinv
    rw [HbBfsLoopInv_def] at hinv
    have hqt_n : st.1.2 ≤ n := by rw [HbQueueInv_def] at hinv; exact hinv.2.2.2.2.2.2.1.1
    have heq : st.1.1 = st.1.2 := by have := hinv.1; omega
    dsimp only [boundedWhile]
    rw [clientResult_pure, clientState_pure]
    exact ⟨heq, hinv_c, fun _ _ => rfl, fun _ _ h => h⟩
  | succ fuel ih =>
    intro st t hinv hle
    dsimp only [boundedWhile]
    split_ifs with hg
    · rw [clientResult_bind, clientState_bind]
      have hinv_c := hinv
      rw [HbBfsLoopInv_def] at hinv_c
      have hqt_n : st.1.2 ≤ n := by rw [HbQueueInv_def] at hinv_c; exact hinv_c.2.2.2.2.2.2.1.1
      have hstep := hbBfsStep_pres_inv hinv hg
      dsimp only at hstep
      have hgt0 := hbBfsStep_fst_gt hstep.1 hg
      revert hstep hgt0
      generalize (Memory.spec 0).clientResult t (hbBfsStep (((n, m), phase), st)) = res1
      generalize (Memory.spec 0).clientState t (hbBfsStep (((n, m), phase), st)) = t1
      intro hstep hgt0
      rcases hstep with ⟨hqt1, hinv1, hpres1, hvp1⟩
      have hih := ih res1 t1 hinv1 (by omega)
      rcases hih with ⟨heq, hinv', hpres', hvp'⟩
      exact ⟨heq, hinv', fun a ha => (hpres' a ha).trans (hpres1 a ha),
        fun q hq hqp => hvp' q hq (hvp1 q hq hqp)⟩
    · have hinv_c := hinv
      rw [HbBfsLoopInv_def] at hinv_c
      rw [clientResult_pure, clientState_pure]
      exact ⟨by have := hinv_c.1; omega, hinv, fun _ _ => rfl, fun _ _ h => h⟩

theorem hbBfsWhile_safe {w n m phase fuel : ℕ} {st : (ℕ × ℕ) × (ℕ × ℕ)} {t : Memory.State}
    {safe' : ℕ → ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.State → Prop}
    (hw : Fits w (hbWorkspace n m)) (hph : phase ≤ n + 1)
    (hinv : HbBfsLoopInv n m phase st t) (hfp_init : st.2.2 ≤ n) (hle : n - st.1.1 ≤ fuel)
    (hsafe : ∀ st' s,
      Fits w phase → Fits w (hbWorkspace n m) → phase ≤ n + 1 →
      st'.1.1 < st'.1.2 → st'.1.2 ≤ n → st'.2.1 = m → st'.2.2 ≤ n →
      s.mem (hbQueueBase n m + st'.1.1) < n →
      (∀ u < n, s.mem (hbOffLBase n m + u) ≤ s.mem (hbOffLBase n m + u + 1)) →
      s.mem (hbOffLBase n m + n) ≤ n * m →
      (∀ idx < n * m, s.mem (hbAdjLBase n m + idx) < m) →
      (∀ b < m, s.mem (hbMatchRBase n m + b) ≤ n) →
      st'.1.2 = (Finset.univ.filter fun q : Fin n =>
        s.mem (hbVisPBase n m + q.val) = phase).card →
      safe' w (((n, m), phase), st') s)
    (hv : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
      (boundedWhile (fun _ st => st.1.1 < st.1.2) hbBfsStep ((n, m), phase) fuel st))) :
    whileSafe (fun _ st => st.1.1 < st.1.2) hbBfsStep safe' w ((n, m), phase) fuel st t := by
  refine whileSafe_of_measure _ _ _ w ((n, m), phase)
    (fun st s => HbBfsLoopInv n m phase st s ∧ st.2.2 ≤ n) (fun st _ => n - st.1.1)
    (fun st s ⟨hi, _⟩ hzero => by
      rw [HbBfsLoopInv_def] at hi
      have hqt : st.1.2 ≤ n := by rw [HbQueueInv_def] at hi; exact hi.2.2.2.2.2.2.1.1
      omega)
    (fun st s ⟨hi, hfp_le⟩ hg _ => ?_) ⟨hinv, hfp_init⟩ hle hv
  have hstep := hbBfsStep_pres_inv hi hg
  have hfp_next := hbBfsStep_pres_fp_le hi hg hfp_le
  dsimp only at hstep hfp_next
  have hgt := hbBfsStep_fst_gt hstep.1 hg
  rw [HbBfsLoopInv_def] at hi
  rcases hi with ⟨_, hfb, hfp, _, hfb_lt, hm, hqi, _, _, _, _, _, _⟩
  have hfb_eq : st.2.1 = m := by by_contra hne; exact absurd (hfb_lt (by omega)) (by omega)
  rw [HbMatchExcept_def] at hm
  rw [HbQueueInv_def] at hqi
  rcases hm with ⟨hmono, hoff, hadj, _, hmr, _⟩
  rcases hqi with ⟨hqt_n, hcard, hq_lt, _, _, _, _⟩
  refine ⟨hsafe st s (hw.of_le (by hb_omega)) hw hph hg hqt_n hfb_eq hfp_le
    (hq_lt st.1.1 hg) hmono hoff hadj hmr hcard, ⟨hstep.2.1, hfp_next⟩, by omega⟩

/-! ### Augmentation Loop Invariant and Safety -/

/-- State invariant during augmenting-path reversal starting from `origT`. -/
@[expose]
def HbAugInv (n m phase qTail : ℕ) (origT : Memory.State)
    (st : ℕ × ℕ) (t : Memory.State) : Prop :=
  HbMatchExcept n m m origT ∧
  HbQueueInv n m phase qTail origT ∧
  (∀ a, a < hbMatchLBase n m ∨ hbVisPBase n m ≤ a → t.mem a = origT.mem a) ∧
  st.1 ≤ n ∧
  (st.1 < n →
    st.2 < m ∧
    HbMatchExcept n m st.2 t ∧
    (∃ curIdx < qTail, origT.mem (hbQueueBase n m + curIdx) = st.1 ∧
      ∀ idx' ≤ curIdx, t.mem (hbMatchLBase n m + origT.mem (hbQueueBase n m + idx')) =
        origT.mem (hbMatchLBase n m + origT.mem (hbQueueBase n m + idx'))) ∧
    hbMatchedL n m t = hbMatchedL n m origT) ∧
  (st.1 = n →
    HbMatchExcept n m m t ∧
    hbMatchedL n m t = hbMatchedL n m origT + 1)

theorem HbAugInv_def (n m phase qTail : ℕ) (origT : Memory.State)
    (st : ℕ × ℕ) (t : Memory.State) :
    HbAugInv n m phase qTail origT st t ↔
      HbMatchExcept n m m origT ∧
      HbQueueInv n m phase qTail origT ∧
      (∀ a, a < hbMatchLBase n m ∨ hbVisPBase n m ≤ a → t.mem a = origT.mem a) ∧
      st.1 ≤ n ∧
      (st.1 < n →
        st.2 < m ∧
        HbMatchExcept n m st.2 t ∧
        (∃ curIdx < qTail, origT.mem (hbQueueBase n m + curIdx) = st.1 ∧
          ∀ idx' ≤ curIdx, t.mem (hbMatchLBase n m + origT.mem (hbQueueBase n m + idx')) =
            origT.mem (hbMatchLBase n m + origT.mem (hbQueueBase n m + idx'))) ∧
        hbMatchedL n m t = hbMatchedL n m origT) ∧
      (st.1 = n →
        HbMatchExcept n m m t ∧
        hbMatchedL n m t = hbMatchedL n m origT + 1) := Iff.rfl

/-- Number of left vertices whose match still agrees with `origT` during path augmentation. -/
@[expose]
def hbAugAgreeCard (n m : ℕ) (origT t : Memory.State) : ℕ :=
  (Finset.univ.filter fun q : Fin n =>
    t.mem (hbMatchLBase n m + q.val) = origT.mem (hbMatchLBase n m + q.val)).card

theorem hbAugAgreeCard_def (n m : ℕ) (origT t : Memory.State) :
    hbAugAgreeCard n m origT t = (Finset.univ.filter fun q : Fin n =>
      t.mem (hbMatchLBase n m + q.val) = origT.mem (hbMatchLBase n m + q.val)).card := rfl

theorem hbAugStep_pres {n m phase qTail : ℕ} {origT t : Memory.State}
    {st : ℕ × ℕ} (hinv : HbAugInv n m phase qTail origT st t) (hlt : st.1 < n) :
    let res := (Memory.spec 0).clientResult t (hbAugStep ((n, m), st))
    let t' := (Memory.spec 0).clientState t (hbAugStep ((n, m), st))
    HbAugInv n m phase qTail origT res t' ∧
      t.mem (hbMatchLBase n m + st.1) ≤ m ∧
      t.mem (hbPredPBase n m + st.1) ≤ n ∧
      hbAugAgreeCard n m origT t' < hbAugAgreeCard n m origT t := by
  rw [HbAugInv_def] at hinv
  rcases hinv with ⟨hm_orig, hqi_orig, hpres_orig, _, hlt_inv, _⟩
  obtain ⟨hcb, hm_cur, ⟨curIdx, hcurIdx_lt, hcur_eq, hmatch_cur⟩, hcard_cur⟩ := hlt_inv hlt
  have hm_orig_c := hm_orig
  have hqi_orig_c := hqi_orig
  have hm_cur_c := hm_cur
  rw [HbMatchExcept_def] at hm_cur
  rcases hm_cur with ⟨hmono, hoff, hadj, hml, hmr, hbij⟩
  rw [HbQueueInv_def] at hqi_orig
  rcases hqi_orig with ⟨hqt_n, _, hq_lt, hq_inj, _, _, hpred⟩
  let curP := st.1
  let curB := st.2
  let oldB := t.mem (hbMatchLBase n m + curP)
  let nextP := origT.mem (hbPredPBase n m + curP)
  have hml_curP : oldB = origT.mem (hbMatchLBase n m + curP) := by
    have := hmatch_cur curIdx le_rfl; rwa [hcur_eq] at this
  have hpp_curP : t.mem (hbPredPBase n m + curP) = nextP := hpres_orig _ (Or.inr (by hb_addr))
  have hml_le_m : oldB ≤ m := hml curP hlt
  have hpred_case := hpred curIdx hcurIdx_lt
  dsimp only at hpred_case
  rw [hcur_eq] at hpred_case
  have hnext_le : nextP ≤ n := by
    dsimp only [nextP, curP]
    rcases hpred_case with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact (by omega : origT.mem (hbPredPBase n m + st.1) ≤ n)
  rw [hbAugStep_def]; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
    clientState_bind_write, clientResult_bind_write, clientState_bind_write,
    clientResult_bind_read, clientState_bind_read, clientResult_pure, clientState_pure]
  dsimp only
  let mem' := Function.update (Function.update t.mem (hbMatchLBase n m + curP) curB)
    (hbMatchRBase n m + curB) curP
  have hnext_upd : Function.update (Function.update t.mem (hbMatchLBase n m + st.1) st.2)
      (hbMatchRBase n m + st.2) st.1 (hbPredPBase n m + st.1) = nextP := by
    rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr)]
    exact hpp_curP
  rw [hnext_upd]
  change HbAugInv n m phase qTail origT (nextP, oldB) ⟨mem', t.frontier⟩ ∧
      t.mem (hbMatchLBase n m + curP) ≤ m ∧
      t.mem (hbPredPBase n m + curP) ≤ n ∧
      hbAugAgreeCard n m origT ⟨mem', t.frontier⟩ < hbAugAgreeCard n m origT t
  have hmem'_lt_ml : ∀ a < hbMatchLBase n m, mem' a = t.mem a := fun a ha => by
    have ha' : a < hbMatchLBase n m := ha
    simp only [hbMatchLBase_def] at ha'
    dsimp only [mem']; rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr)]
  have hmem'_ge_vp : ∀ a, hbVisPBase n m ≤ a → mem' a = t.mem a := fun a ha => by
    have ha' : hbVisPBase n m ≤ a := ha
    simp only [hbVisPBase_def] at ha'
    dsimp only [mem']; rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr)]
  have hmem'_ml : ∀ q < n, mem' (hbMatchLBase n m + q) =
      if q = curP then curB else t.mem (hbMatchLBase n m + q) := fun q hq => by
    dsimp only [mem']
    rw [Function.update_of_ne (by hb_addr)]
    by_cases hqp : q = curP
    · subst hqp; simp [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; simp [hqp]
  have hmem'_mr : ∀ b < m, mem' (hbMatchRBase n m + b) =
      if b = curB then curP else t.mem (hbMatchRBase n m + b) := fun b hb => by
    dsimp only [mem']
    by_cases hbb : b = curB
    · subst hbb; simp [Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_addr)]; simp [hbb]
  have hpres' : ∀ a, a < hbMatchLBase n m ∨ hbVisPBase n m ≤ a → mem' a = origT.mem a := by
    intro a ha
    rcases ha with ha | ha
    · exact (hmem'_lt_ml a ha).trans (hpres_orig a (Or.inl ha))
    · exact (hmem'_ge_vp a ha).trans (hpres_orig a (Or.inr ha))
  have holdB_ne : oldB ≠ curB := by
    intro heq
    have := (hbij curP hlt curB hcb).mp heq
    exact this.2 rfl
  have hagree : hbAugAgreeCard n m origT ⟨mem', t.frontier⟩ < hbAugAgreeCard n m origT t := by
    rw [hbAugAgreeCard, hbAugAgreeCard]
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq => ?_, fun heq => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [hmem'_ml q.val q.isLt] at hq
      split_ifs at hq with hqp
      · have hq' : origT.mem (hbMatchLBase n m + curP) = curB := by
          rw [← hqp]; exact hq.symm
        exact absurd (hml_curP.trans hq') holdB_ne
      · exact hq
    · have hmem1 : (⟨curP, hlt⟩ : Fin n) ∈ Finset.univ.filter fun q : Fin n =>
          t.mem (hbMatchLBase n m + q.val) = origT.mem (hbMatchLBase n m + q.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hml_curP
      rw [← heq] at hmem1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem1
      rw [hmem'_ml curP hlt] at hmem1
      simp only [↓reduceIte] at hmem1
      exact holdB_ne (hml_curP.trans hmem1.symm)
  refine ⟨?_, hml_le_m, by rw [hpp_curP]; exact hnext_le, hagree⟩
  rw [HbAugInv_def]
  refine ⟨hm_orig_c, hqi_orig_c, hpres', hnext_le, fun hnext_lt => ?_, fun hnext_eq => ?_⟩
  · rcases hpred_case with ⟨h1, _⟩ | ⟨_, holdB_lt, ⟨idx', hidx'_lt, hidx'_eq⟩, _⟩
    · dsimp only [nextP, curP] at hnext_lt; exact absurd hnext_lt (by omega)
    · rw [← hml_curP] at holdB_lt
      have hm_next : HbMatchExcept n m oldB ⟨mem', t.frontier⟩ := by
        rw [HbMatchExcept_def]
        refine ⟨fun u hu => by dsimp only; rw [hmem'_lt_ml _ (by hb_addr),
              hmem'_lt_ml _ (by hb_addr)]; exact hmono u hu,
          by dsimp only; rw [hmem'_lt_ml _ (by hb_addr)]; exact hoff,
          fun idx hidx => by dsimp only; rw [hmem'_lt_ml _ (by hb_addr)]; exact hadj idx hidx,
          fun q hq => by
            dsimp only; rw [hmem'_ml q hq]; split_ifs
            · exact hcb.le
            · exact hml q hq,
          fun b hb => by
            dsimp only; rw [hmem'_mr b hb]; split_ifs
            · exact hlt.le
            · exact hmr b hb,
          fun q hq b hb => ?_⟩
        dsimp only
        rw [hmem'_ml q hq, hmem'_mr b hb]
        by_cases hqp : q = curP <;> by_cases hbb : b = curB
        · subst hqp; subst hbb
          simp only [↓reduceIte, true_iff]; exact ⟨trivial, holdB_ne.symm⟩
        · subst hqp
          simp only [↓reduceIte, hbb]
          constructor
          · intro h; exact absurd h.symm hbb
          · rintro ⟨hmr_eq, hne_old⟩
            have hcontra := (hbij curP hlt b hb).mpr ⟨hmr_eq, hbb⟩
            exact absurd hcontra.symm hne_old
        · subst hbb
          simp only [hqp, ↓reduceIte]
          constructor
          · intro h; exact absurd ((hbij q hq curB hcb).mp h).2 (fun h => h rfl)
          · rintro ⟨heq, _⟩; exact absurd heq.symm hqp
        · simp only [hqp, ↓reduceIte, hbb]
          by_cases hbo : b = oldB
          · subst hbo
            constructor
            · intro h
              have hq1 := ((hbij q hq oldB holdB_lt).mp h).1
              have hq2 := ((hbij curP hlt oldB holdB_lt).mp rfl).1
              exact absurd (hq1.symm.trans hq2) hqp
            · rintro ⟨_, hne⟩; exact absurd rfl hne
          · constructor
            · intro h; exact ⟨((hbij q hq b hb).mp h).1, hbo⟩
            · rintro ⟨hmr_eq, _⟩; exact (hbij q hq b hb).mpr ⟨hmr_eq, hbb⟩
      have hcard_eq : hbMatchedL n m ⟨mem', t.frontier⟩ = hbMatchedL n m origT := by
        rw [← hcard_cur, hbMatchedL_def, hbMatchedL_def]
        congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hmem'_ml q.val q.isLt]
        split_ifs with hqp
        · exact iff_of_true hcb (by rw [hqp]; exact holdB_lt)
        · rfl
      refine ⟨holdB_lt, hm_next, ⟨idx', hidx'_lt.trans hcurIdx_lt, hidx'_eq, fun j hj => ?_⟩,
        hcard_eq⟩
      have hne_cur : origT.mem (hbQueueBase n m + j) ≠ curP := by
        change origT.mem (hbQueueBase n m + j) ≠ st.1
        rw [← hcur_eq]
        intro heq
        have := hq_inj j (by omega) curIdx hcurIdx_lt heq
        omega
      have hj_lt_n : origT.mem (hbQueueBase n m + j) < n := hq_lt j (by omega)
      change mem' (hbMatchLBase n m + origT.mem (hbQueueBase n m + j)) =
        origT.mem (hbMatchLBase n m + origT.mem (hbQueueBase n m + j))
      rw [hmem'_ml _ hj_lt_n, ite_eq_right_iff.mpr (fun h => absurd h hne_cur)]
      exact hmatch_cur j (by omega)
  · rcases hpred_case with ⟨_, holdB_m⟩ | ⟨h1, _⟩
    · rw [← hml_curP] at holdB_m
      have hm_done : HbMatchExcept n m m ⟨mem', t.frontier⟩ := by
        rw [HbMatchExcept_def]
        refine ⟨fun u hu => by dsimp only; rw [hmem'_lt_ml _ (by hb_addr),
              hmem'_lt_ml _ (by hb_addr)]; exact hmono u hu,
          by dsimp only; rw [hmem'_lt_ml _ (by hb_addr)]; exact hoff,
          fun idx hidx => by dsimp only; rw [hmem'_lt_ml _ (by hb_addr)]; exact hadj idx hidx,
          fun q hq => by
            dsimp only; rw [hmem'_ml q hq]; split_ifs
            · exact hcb.le
            · exact hml q hq,
          fun b hb => by
            dsimp only; rw [hmem'_mr b hb]; split_ifs
            · exact hlt.le
            · exact hmr b hb,
          fun q hq b hb => ?_⟩
        dsimp only
        rw [hmem'_ml q hq, hmem'_mr b hb]
        by_cases hqp : q = curP <;> by_cases hbb : b = curB
        · subst hqp; subst hbb
          simp only [↓reduceIte, true_iff]; exact ⟨trivial, hb.ne⟩
        · subst hqp
          simp only [↓reduceIte, hbb]
          constructor
          · intro h; exact absurd h.symm hbb
          · rintro ⟨hmr_eq, _⟩
            have hmb := (hbij curP hlt b hb).mpr ⟨hmr_eq, hbb⟩
            omega
        · subst hbb
          simp only [hqp, ↓reduceIte]
          constructor
          · intro h; exact absurd ((hbij q hq curB hcb).mp h).2 (fun h => h rfl)
          · rintro ⟨heq, _⟩; exact absurd heq.symm hqp
        · simp only [hqp, ↓reduceIte, hbb]
          constructor
          · intro h; exact ⟨((hbij q hq b hb).mp h).1, hb.ne⟩
          · rintro ⟨hmr_eq, _⟩; exact (hbij q hq b hb).mpr ⟨hmr_eq, hbb⟩
      have hnot : (⟨curP, hlt⟩ : Fin n) ∉ Finset.univ.filter fun q : Fin n =>
          t.mem (hbMatchLBase n m + q.val) < m := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hins : (Finset.univ.filter fun q : Fin n =>
          mem' (hbMatchLBase n m + q.val) < m) =
          insert ⟨curP, hlt⟩ (Finset.univ.filter fun q : Fin n =>
            t.mem (hbMatchLBase n m + q.val) < m) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [hmem'_ml q.val q.isLt]
        by_cases hqp : q = ⟨curP, hlt⟩
        · subst hqp; simp only [↓reduceIte, true_or, iff_true]; exact hcb
        · have hne : q.val ≠ curP := fun h => hqp (Fin.ext h)
          simp [hne, hqp]
      refine ⟨hm_done, ?_⟩
      rw [hbMatchedL_def, hins, Finset.card_insert_of_notMem hnot, ← hbMatchedL_def, hcard_cur]
    · dsimp only [nextP, curP] at hnext_eq; omega

theorem hbAugWhile_pres {n m phase qTail : ℕ} {origT : Memory.State} :
    ∀ fuel st (t : Memory.State),
      HbAugInv n m phase qTail origT st t →
      hbAugAgreeCard n m origT t ≤ fuel →
      let prog := boundedWhile (fun d st => st.1 < d.1) hbAugStep (n, m) fuel st
      let res := (Memory.spec 0).clientResult t prog
      let t' := (Memory.spec 0).clientState t prog
      res.1 = n ∧ HbMatchExcept n m m t' ∧
        (∀ a, a < hbMatchLBase n m ∨ hbVisPBase n m ≤ a → t'.mem a = origT.mem a) ∧
        hbMatchedL n m t' = hbMatchedL n m origT + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st t hinv hle
    have hagree_z : hbAugAgreeCard n m origT t = 0 := by omega
    have hnot_lt : ¬ (st.1 < n) := by
      intro hlt
      have hm_cur : t.mem (hbMatchLBase n m + st.1) = origT.mem (hbMatchLBase n m + st.1) := by
        rw [HbAugInv_def] at hinv
        obtain ⟨_, _, ⟨idx, _, heq, hmatch⟩, _⟩ := hinv.2.2.2.2.1 hlt
        have := hmatch idx le_rfl; rwa [heq] at this
      have hpos : 0 < hbAugAgreeCard n m origT t := Finset.card_pos.mpr ⟨⟨st.1, hlt⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm_cur⟩
      omega
    rw [HbAugInv_def] at hinv
    have hst_eq : st.1 = n := by have := hinv.2.2.2.1; omega
    obtain ⟨hm', hcard'⟩ := hinv.2.2.2.2.2 hst_eq
    dsimp only [boundedWhile]; rw [clientResult_pure, clientState_pure]
    exact ⟨hst_eq, hm', hinv.2.2.1, hcard'⟩
  | succ fuel ih =>
    intro st t hinv hle
    dsimp only [boundedWhile]
    split_ifs with hg
    · rw [clientResult_bind, clientState_bind]
      obtain ⟨hinv1, _, _, hagree1⟩ := hbAugStep_pres hinv hg
      exact ih _ _ hinv1 (by omega)
    · rw [HbAugInv_def] at hinv
      have hst_eq : st.1 = n := by have := hinv.2.2.2.1; omega
      obtain ⟨hm', hcard'⟩ := hinv.2.2.2.2.2 hst_eq
      rw [clientResult_pure, clientState_pure]
      exact ⟨hst_eq, hm', hinv.2.2.1, hcard'⟩

private theorem hbAugWhile_safe {w n m phase qTail fuel : ℕ} {origT t : Memory.State}
    {st : ℕ × ℕ} {safe' : ℕ → (ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop}
    (hw : Fits w (hbWorkspace n m)) (hinv : HbAugInv n m phase qTail origT st t)
    (hle : hbAugAgreeCard n m origT t ≤ fuel)
    (hsafe : ∀ st' s', Fits w (hbWorkspace n m) → st'.1 < n → st'.2 < m →
      s'.mem (hbMatchLBase n m + st'.1) ≤ m → s'.mem (hbPredPBase n m + st'.1) ≤ n →
      safe' w ((n, m), st') s')
    (hv : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
      (boundedWhile (fun d st => st.1 < d.1) hbAugStep (n, m) fuel st))) :
    whileSafe (fun d st => st.1 < d.1) hbAugStep safe' w (n, m) fuel st t := by
  refine whileSafe_of_measure _ _ _ w (n, m)
    (fun st s => HbAugInv n m phase qTail origT st s) (fun _ s => hbAugAgreeCard n m origT s)
    (fun st s hi hzero => by
      intro hlt
      rw [HbAugInv_def] at hi
      obtain ⟨_, _, ⟨idx, _, heq, hmatch⟩, _⟩ := hi.2.2.2.2.1 hlt
      have hm_cur : s.mem (hbMatchLBase n m + st.1) = origT.mem (hbMatchLBase n m + st.1) := by
        have := hmatch idx le_rfl; rwa [heq] at this
      have hpos : 0 < hbAugAgreeCard n m origT s := Finset.card_pos.mpr ⟨⟨st.1, hlt⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm_cur⟩
      omega)
    (fun st s hi hg _ => ?_) hinv hle hv
  obtain ⟨hinv1, hml, hpp, hagree1⟩ := hbAugStep_pres hi hg
  have hcb : st.2 < m := by
    rw [HbAugInv_def] at hi
    exact (hi.2.2.2.2.1 hg).1
  exact ⟨hsafe st s hw hg hcb hml hpp, hinv1, hagree1⟩

/-! ### Phase and Main Realizations -/

theorem hbBuildRowOuter_query (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (hbBuildRowOuter x) s := by
  rw [hbBuildRowOuter_def]
  rw [memoryCost_bind', memoryCost_read]
  omega

theorem hbBfsStep_query (x : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (hbBfsStep x) s := by
  rw [hbBfsStep_def]
  rw [memoryCost_bind', memoryCost_read]
  omega

theorem hbAugStep_query (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (hbAugStep x) s := by
  rw [hbAugStep_def]
  rw [memoryCost_bind', memoryCost_read]
  omega

theorem hbPhaseStep_query (x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (hbPhaseStep x) s := by
  rw [hbPhaseStep_def]
  rw [memoryCost_bind', memoryCost_read]
  omega

theorem hbAugInit_inv {n m round : ℕ} {t_bfs : Memory.State} {bfsRes : (ℕ × ℕ) × (ℕ × ℕ)}
    (hinv : HbBfsLoopInv n m (round + 1) bfsRes t_bfs) (hfb : bfsRes.2.1 < m) :
    HbAugInv n m (round + 1) bfsRes.1.2 t_bfs (bfsRes.2.2, bfsRes.2.1) t_bfs := by
  rw [HbBfsLoopInv_def] at hinv
  rcases hinv with ⟨_, _, hfp, hfp_vis, _, hm, hqi, _, _, _, hfb_sp, _, _⟩
  have hfp_lt : bfsRes.2.2 < n := by omega
  have hm_copy := hm
  have hqi_copy := hqi
  rw [HbMatchExcept_def] at hm
  rcases hm with ⟨hmono, hoff, hadj, hml, hmr, hbij⟩
  rw [HbQueueInv_def] at hqi
  rcases hqi with ⟨hqt_n, hcard, hq_lt, hq_inj, hq_vis, hvis_q, hpred⟩
  obtain ⟨hfree_mr, _⟩ := hfb_sp hfb
  obtain ⟨curIdx, hcurIdx_lt, hcur_eq⟩ := hvis_q bfsRes.2.2 hfp_lt (hfp_vis hfb)
  rw [HbAugInv_def]
  refine ⟨hm_copy, hqi_copy, fun _ _ => rfl, hfp_lt.le, fun _ => ?_, fun h => absurd h hfp_lt.ne⟩
  refine ⟨hfb, ?_, ⟨curIdx, hcurIdx_lt, hcur_eq, fun _ _ => rfl⟩, rfl⟩
  rw [HbMatchExcept_def]
  refine ⟨hmono, hoff, hadj, hml, hmr, fun q hq b hb => ?_⟩
  by_cases hbb : b = bfsRes.2.1
  · subst hbb
    constructor
    · intro heq; have := ((hbij q hq _ hfb).mp heq).1; omega
    · rintro ⟨_, hne⟩; exact absurd rfl hne
  · exact ⟨fun h => ⟨((hbij q hq b hb).mp h).1, hbb⟩,
      fun ⟨h1, _⟩ => (hbij q hq b hb).mpr ⟨h1, hb.ne⟩⟩

theorem hbPhaseStep_pres {n m : ℕ} {d_st : ℕ × (ℕ × ℕ)} {t : Memory.State}
    (hpsi : HbPhaseStateInv n m d_st.2.1 t) (hcard : d_st.2.2 = hbMatchedL n m t) :
    let res := (Memory.spec 0).clientResult t (hbPhaseStep ((n, m), d_st))
    let t' := (Memory.spec 0).clientState t (hbPhaseStep ((n, m), d_st))
    res.2.1 = d_st.2.1 + 1 ∧
      HbPhaseStateInv n m res.2.1 t' ∧
      res.2.2 = hbMatchedL n m t' ∧
      (res.1 = 0 ∨ (res.1 = 1 ∧ res.2.2 = d_st.2.2 + 1 ∧
        hbMatchedL n m t < n ∧ d_st.2.2 < n)) ∧
      (∀ a < hbMatchLBase n m, t'.mem a = t.mem a) := by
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
  rcases hseed with ⟨_, hseed_le, hbfs0, hseeded, hpres_seed⟩
  have hbfs := hbBfsWhile_pres (n + 1) ((0, seedRes.2), (m, n)) seedT hbfs0 (by omega)
  dsimp only at hbfs
  revert hbfs
  generalize (Memory.spec 0).clientResult seedT (boundedWhile (fun _ st => st.1.1 < st.1.2)
    hbBfsStep ((n, m), d_st.2.1 + 1) (n + 1) ((0, seedRes.2), (m, n))) = bfsRes
  generalize (Memory.spec 0).clientState seedT (boundedWhile (fun _ st => st.1.1 < st.1.2)
    hbBfsStep ((n, m), d_st.2.1 + 1) (n + 1) ((0, seedRes.2), (m, n))) = bfsT
  intro hbfs
  rcases hbfs with ⟨hbfs_done, hbfs_inv, hpres_bfs, hvp_bfs⟩
  have hmatched_bfs : hbMatchedL n m bfsT = hbMatchedL n m t := by
    rw [hbMatchedL_def, hbMatchedL_def]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpres_bfs _ (by hb_addr), hpres_seed _ (by hb_addr)]
  split_ifs with haug
  · rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
    dsimp only
    have hlt_n : hbMatchedL n m t < n := by
      rw [← hmatched_bfs]
      have hlt_card : hbMatchedL n m bfsT < n := by
        have hinv_c := hbfs_inv
        rw [HbBfsLoopInv_def] at hinv_c
        rcases hinv_c with ⟨_, _, _, hfp_vis, _, _, hqi_c, _, _, _, _, _, _⟩
        have hfp : bfsRes.2.2 < n := by
          have := hbfs_inv; rw [HbBfsLoopInv_def] at this; omega
        have hvp_cur : bfsT.mem (hbVisPBase n m + bfsRes.2.2) = d_st.2.1 + 1 :=
          hfp_vis haug
        rw [HbQueueInv_def] at hqi_c
        rcases hqi_c with ⟨_, _, hq_lt_q, _, _, hvis_q_c, hpred_q_c⟩
        obtain ⟨idx0, hidx0_lt, hidx0_eq⟩ := hvis_q_c bfsRes.2.2 hfp hvp_cur
        have hq_0 := hpred_q_c 0 (Nat.zero_lt_of_ne_zero (by omega))
        dsimp only at hq_0
        have hq0_ml : bfsT.mem (hbMatchLBase n m + bfsT.mem (hbQueueBase n m + 0)) = m := by
          rcases hq_0 with ⟨_, h⟩ | ⟨_, _, ⟨idx', h', _⟩, _⟩
          · exact h
          · omega
        have hq0_lt : bfsT.mem (hbQueueBase n m + 0) < n :=
          hq_lt_q 0 (Nat.zero_lt_of_ne_zero (by omega))
        rw [hbMatchedL_def]
        calc (Finset.univ.filter fun q : Fin n => bfsT.mem (hbMatchLBase n m + q.val) < m).card
            < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
                have hm0 : ⟨bfsT.mem (hbQueueBase n m + 0), hq0_lt⟩ ∈ Finset.univ.filter
                    fun q : Fin n => bfsT.mem (hbMatchLBase n m + q.val) < m := by
                  rw [heq]; exact Finset.mem_univ _
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm0
                omega⟩)
          _ = n := Finset.card_fin n
      exact hlt_card
    have haugi := hbAugInit_inv hbfs_inv haug
    have hagree_le : hbAugAgreeCard n m bfsT bfsT ≤ n := by
      rw [hbAugAgreeCard]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have haugw := hbAugWhile_pres n (bfsRes.2.2, bfsRes.2.1) bfsT haugi hagree_le
    dsimp only at haugw
    rcases haugw with ⟨_, hm_end, hpres_aug, hcard_end⟩
    refine ⟨rfl, ?_, ?_, Or.inr ⟨rfl, rfl, hlt_n, by omega⟩, fun a ha => ?_⟩
    · rw [HbPhaseStateInv_def]
      rw [HbBfsLoopInv_def] at hbfs_inv
      refine ⟨hm_end, fun q hq => ?_, fun b hb => ?_⟩
      · rw [hpres_aug _ (Or.inr (by hb_addr))]; exact hbfs_inv.2.2.2.2.2.2.2.2.2.2.2.1 q hq
      · rw [hpres_aug _ (Or.inr (by hb_addr))]; exact hbfs_inv.2.2.2.2.2.2.2.2.2.2.2.2 b hb
    · rw [hcard_end, hmatched_bfs, hcard]
    · have ha_vp : a < hbVisPBase n m := by
        simp only [hbMatchLBase_def] at ha; hb_addr
      exact (hpres_aug a (Or.inl ha)).trans
        ((hpres_bfs a ha_vp).trans (hpres_seed a ha_vp))
  · rw [clientResult_pure, clientState_pure]
    dsimp only
    rw [HbBfsLoopInv_def] at hbfs_inv
    refine ⟨rfl, ?_, by rw [hmatched_bfs, hcard], Or.inl rfl, fun a ha => ?_⟩
    · rw [HbPhaseStateInv_def]
      exact ⟨hbfs_inv.2.2.2.2.2.1, hbfs_inv.2.2.2.2.2.2.2.2.2.2.2.1,
        hbfs_inv.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · have ha_vp : a < hbVisPBase n m := by
        simp only [hbMatchLBase_def] at ha; hb_addr
      exact (hpres_bfs a ha_vp).trans (hpres_seed a ha_vp)

theorem hbPhaseStep_realizes :
    Realizes .exact hbPhaseStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s => Fits w (hbWorkspace d.1.1 d.1.2) ∧
        d.2.2.1 ≤ d.1.1 ∧ d.2.2.2 ≤ d.1.1 ∧ HbPhaseStateInv d.1.1 d.1.2 d.2.2.1 s)
      (fun _ _ => 0) := by
  refine Realizes.congr ?_ (fun d => (hbPhaseStep_def d).symm)
  realize [hbSeedStep_realizes, hbBfsStep_realizes, hbAugStep_realizes]
  all_goals try (obtain ⟨hw, hround, hmat, hpsi⟩ := h; exact hw.of_le (by hb_omega))
  · obtain ⟨hw, hround, hmat, hpsi⟩ := h
    rw [HbPhaseStateInv_def] at hpsi
    rcases hpsi with ⟨hm, hvp, hvb⟩
    refine iterationSafe_of_stepInv _ _ w _ (fun rem st t =>
      st.1 + rem = d.1.1 ∧ st.2 ≤ st.1 ∧ HbMatchExcept d.1.1 d.1.2 d.1.2 t ∧
      (∀ q < d.1.1, t.mem (hbVisPBase d.1.1 d.1.2 + q) = d.2.2.1 + 1 → q < st.1) ∧
      HbQueueInv d.1.1 d.1.2 (d.2.2.1 + 1) st.2 t ∧
      (∀ idx < st.2, t.mem (hbQueueBase d.1.1 d.1.2 + idx) < st.1)) ?_ (a := (0, 0)) ?_
    · intro rem st t ⟨hsum, hst2, hmt, hvist, hqit, hqlt⟩
      rcases st with ⟨p, qTail⟩
      dsimp only at hsum hst2 hmt hvist hqit hqlt ⊢
      have hlt : p < d.1.1 := by omega
      have hstep := hbSeedStep_pres (phase := d.2.2.1 + 1) hlt hmt hvist hqit hqlt
      have hr1 : ((Memory.spec 0).clientResult t (hbSeedStep (((d.1.1, d.1.2), d.2.2.1 + 1),
          (p, qTail)))).1 = p + 1 := hstep.1
      exact ⟨⟨hw.of_le (by hb_omega), hw, by omega, hlt, hst2⟩,
        ⟨by rw [hr1]; omega, hr1 ▸ hstep.2.1, hstep.2.2.1, hr1 ▸ hstep.2.2.2.1,
          hstep.2.2.2.2.1, hr1 ▸ hstep.2.2.2.2.2.1⟩⟩
    · refine ⟨Nat.zero_add _, le_rfl, hm, fun q hq hvq => by have := hvp q hq; omega,
        ?_, fun _ h => by omega⟩
      rw [HbQueueInv_def]
      refine ⟨Nat.zero_le _, ?_, fun _ h => by omega, fun _ h => by omega,
        fun _ h => by omega, fun q hq hvq => by have := hvp q hq; omega, fun _ h => by omega⟩
      symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq; have := hvp q.val q.isLt; omega
  · intro hv_bfs
    obtain ⟨hw, hround, hmat, hpsi⟩ := h
    exact hbBfsWhile_safe hw (by omega) (hbSeedInit_bfsInv hpsi).2.2.1 le_rfl (by omega)
      (fun st s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩) hv_bfs
  · intro hv_aug
    obtain ⟨hw, _, _, hpsi⟩ := h
    have hseed := hbSeedInit_bfsInv hpsi
    set seedT := (Memory.spec 0).clientState s
      (iterate hbSeedStep ((d.1.1, d.1.2), d.2.2.1 + 1) d.1.1 (0, 0))
    set seedRes := (Memory.spec 0).clientResult s
      (iterate hbSeedStep ((d.1.1, d.1.2), d.2.2.1 + 1) d.1.1 (0, 0))
    have hbfs := hbBfsWhile_pres (d.1.1 + 1) ((0, seedRes.2), (d.1.2, d.1.1))
      seedT hseed.2.2.1 (by omega)
    set bfsT := (Memory.spec 0).clientState seedT
      (boundedWhile (fun _ st => st.1.1 < st.1.2) hbBfsStep
        ((d.1.1, d.1.2), d.2.2.1 + 1) (d.1.1 + 1) ((0, seedRes.2), (d.1.2, d.1.1)))
    have haugi := hbAugInit_inv hbfs.2.1 ‹_›
    have hagree_le : hbAugAgreeCard d.1.1 d.1.2 bfsT bfsT ≤ d.1.1 := by
      rw [hbAugAgreeCard]; exact (Finset.card_filter_le _ _).trans (by simp)
    exact hbAugWhile_safe hw haugi hagree_le
      (fun _ _ h1 h2 h3 h4 h5 => ⟨h1, h2, h3, h4, h5⟩) hv_aug

/-! ### CSR Build Loop, Main Program Realization, and History Validity -/

private theorem iterate_inv {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop)
    (hstep : ∀ a s, I a s →
      I ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))))
    (m : ℕ) (a : σ) (s : Memory.State) (hi : I a s) :
    I ((Memory.spec 0).clientResult s (iterate body d m a))
      ((Memory.spec 0).clientState s (iterate body d m a)) :=
  iterate_invariant_of body d (fun _ => I) (fun _ a t h => hstep a t h) hi

theorem hbBuildRowInner_pres {n m u : ℕ} :
    ∀ k v cnt (t0 : Memory.State),
      u < n → v + k ≤ m → cnt ≤ u * m + v →
      (∀ idx < n * m, t0.mem (hbAdjLBase n m + idx) < m) →
      let prog := iterate hbBuildRowInner ((n, m), u) k (v, cnt)
      let res := (Memory.spec 0).clientResult t0 prog
      let t' := (Memory.spec 0).clientState t0 prog
      res.1 = v + k ∧ res.2 ≤ u * m + v + k ∧ cnt ≤ res.2 ∧
        (∀ idx < n * m, t'.mem (hbAdjLBase n m + idx) < m) ∧
        (∀ a < hbAdjLBase n m, t'.mem a = t0.mem a) ∧
        (∀ a, hbMatchLBase n m ≤ a → t'.mem a = t0.mem a) := by
  intro k
  induction k with
  | zero =>
    intro v cnt t0 hu hvk hcnt hadj
    dsimp only; simp only [iterate, clientResult_pure]
    exact ⟨rfl, by omega, le_rfl, hadj, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro v cnt t0 hu hvk hcnt hadj
    rw [Nat.add_comm k 1, iterate_add, iterate_one]; dsimp only
    rw [clientResult_bind, clientState_bind]
    have hv_lt : v < m := by omega
    have hcnt_lt : cnt < n * m := by
      have h0 : u * m + v < n * m := hb_mul_add_lt hu hv_lt
      omega
    have hstep_res : (Memory.spec 0).clientResult t0 (hbBuildRowInner (((n, m), u), (v, cnt))) =
        (v + 1, if t0.mem (3 + u * m + v) = 0 then cnt else cnt + 1) :=
      clientResult_hbBuildRowInner _ t0
    have hstep_st : (Memory.spec 0).clientState t0 (hbBuildRowInner (((n, m), u), (v, cnt))) =
        if t0.mem (3 + u * m + v) = 0 then t0
        else ⟨Function.update t0.mem (hbAdjLBase n m + cnt) v, t0.frontier⟩ := by
      rw [hbBuildRowInner_def]; dsimp only
      rw [clientState_bind_read]
      split_ifs
      · rw [clientState_pure]
      · rw [clientState_bind_write, clientState_pure]
    set res1 := (Memory.spec 0).clientResult t0 (hbBuildRowInner (((n, m), u), (v, cnt)))
    set t1 := (Memory.spec 0).clientState t0 (hbBuildRowInner (((n, m), u), (v, cnt)))
    have h1 : res1.1 = v + 1 ∧ res1.2 ≤ u * m + v + 1 ∧ cnt ≤ res1.2 ∧
        (∀ idx < n * m, t1.mem (hbAdjLBase n m + idx) < m) ∧
        (∀ a < hbAdjLBase n m, t1.mem a = t0.mem a) ∧
        (∀ a, hbMatchLBase n m ≤ a → t1.mem a = t0.mem a) := by
      rw [show res1 = _ from rfl, hstep_res, show t1 = _ from rfl, hstep_st]
      split_ifs with hg
      · exact ⟨rfl, by omega, le_rfl, hadj, fun _ _ => rfl, fun _ _ => rfl⟩
      · refine ⟨rfl, by omega, by omega, fun idx hidx => ?_,
          fun a ha => Function.update_of_ne (by simp only [hbAdjLBase_def] at ha; hb_addr) _ _,
          fun a ha => Function.update_of_ne (by simp only [hbMatchLBase_def] at ha; hb_addr) _ _⟩
        dsimp only
        by_cases hci : idx = cnt
        · subst hci; simp [Function.update_self, hv_lt]
        · rw [Function.update_of_ne (by omega)]; exact hadj idx hidx
    rcases h1 with ⟨hr1, hr2, hcnt1, hadj1, hpres1_lt, hpres1_gt⟩
    have hih := ih (v + 1) res1.2 t1 hu (by omega) (by omega) hadj1
    have heq : (res1.1, res1.2) = res1 := rfl
    rw [← hr1, heq] at hih
    rcases hih with ⟨ha, hb, hc, hd, he, hf⟩
    exact ⟨by omega, by omega, by omega, hd,
      fun a ha0 => (he a ha0).trans (hpres1_lt a ha0),
      fun a ha0 => (hf a ha0).trans (hpres1_gt a ha0)⟩

theorem hbBuildRowOuter_pres {n m : ℕ} :
    ∀ k u cnt (t0 : Memory.State),
      u + k ≤ n → cnt ≤ u * m →
      (∀ idx < n * m, t0.mem (hbAdjLBase n m + idx) < m) →
      (∀ i, i + 1 < u → t0.mem (hbOffLBase n m + i) ≤ t0.mem (hbOffLBase n m + i + 1)) →
      (0 < u → t0.mem (hbOffLBase n m + (u - 1)) ≤ cnt) →
      let prog := iterate hbBuildRowOuter (n, m) k (u, cnt)
      let res := (Memory.spec 0).clientResult t0 prog
      let t' := (Memory.spec 0).clientState t0 prog
      res.1 = u + k ∧ res.2 ≤ (u + k) * m ∧ cnt ≤ res.2 ∧
        (∀ idx < n * m, t'.mem (hbAdjLBase n m + idx) < m) ∧
        (∀ i, i + 1 < u + k → t'.mem (hbOffLBase n m + i) ≤ t'.mem (hbOffLBase n m + i + 1)) ∧
        (0 < u + k → t'.mem (hbOffLBase n m + (u + k - 1)) ≤ res.2) ∧
        (∀ a < hbOffLBase n m, t'.mem a = t0.mem a) ∧
        (∀ a, hbMatchLBase n m ≤ a → t'.mem a = t0.mem a) := by
  intro k
  induction k with
  | zero =>
    intro u cnt t0 huk hcnt hadj hmono hprev
    dsimp only; simp only [iterate, clientResult_pure]
    exact ⟨rfl, by omega, le_rfl, hadj, fun i hi => hmono i hi, hprev,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro u cnt t0 huk hcnt hadj hmono hprev
    rw [Nat.add_comm k 1, iterate_add, iterate_one]; dsimp only
    rw [clientResult_bind, clientState_bind]
    have hu_lt : u < n := by omega
    rw [hbBuildRowOuter_def]; dsimp only
    rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
      clientState_bind_write, clientResult_bind, clientState_bind,
      clientResult_pure, clientState_pure]
    set t_w : Memory.State := ⟨Function.update t0.mem (hbOffLBase n m + u) cnt, t0.frontier⟩
    have hinner := hbBuildRowInner_pres (n := n) (m := m) (u := u) m 0 cnt t_w
      hu_lt (by omega) (by omega)
      (fun idx hidx => by
        dsimp only [t_w]; rw [Function.update_of_ne (by hb_addr)]; exact hadj idx hidx)
    dsimp only at hinner
    rcases hinner with ⟨_, hin_le, hin_ge, hin_adj, hin_pres_lt, hin_pres_gt⟩
    set res_in := (Memory.spec 0).clientResult t_w
      (iterate hbBuildRowInner ((n, m), u) m (0, cnt))
    set t1 := (Memory.spec 0).clientState t_w
      (iterate hbBuildRowInner ((n, m), u) m (0, cnt))
    have hin_le' : res_in.2 ≤ (u + 1) * m := by
      have : (u + 1) * m = u * m + m := by ring
      omega
    have hmono1 : ∀ i, i + 1 < u + 1 →
        t1.mem (hbOffLBase n m + i) ≤ t1.mem (hbOffLBase n m + i + 1) := by
      intro i hi
      rw [hin_pres_lt _ (by hb_addr), hin_pres_lt _ (by hb_addr)]
      dsimp only [t_w]
      by_cases hiu : i + 1 < u
      · rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr)]
        exact hmono i hiu
      · have hieq : i = u - 1 := by omega
        subst hieq
        rw [show hbOffLBase n m + (u - 1) + 1 = hbOffLBase n m + u by omega]
        rw [Function.update_of_ne (by omega), Function.update_self]
        exact hprev (by omega)
    have hprev1 : 0 < u + 1 → t1.mem (hbOffLBase n m + (u + 1 - 1)) ≤ res_in.2 := fun _ => by
      rw [show u + 1 - 1 = u by omega, hin_pres_lt _ (by hb_addr)]
      dsimp only [t_w]; rw [Function.update_self]
      exact hin_ge
    have hih := ih (u + 1) res_in.2 t1 (by omega) hin_le' hin_adj hmono1 hprev1
    rcases hih with ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
    have hassoc : u + 1 + k = u + (1 + k) := by omega
    rw [hassoc] at hb he hf
    refine ⟨by omega, hb, hin_ge.trans hc, hd, he, hf,
      fun a ha0 => by
        have ha_adj : a < hbAdjLBase n m := by simp only [hbOffLBase_def] at ha0; hb_addr
        exact (hg a ha0).trans ((hin_pres_lt a ha_adj).trans
          (Function.update_of_ne (by simp only [hbOffLBase_def] at ha0; hb_addr) _ _)),
      fun a ha0 => (hh a ha0).trans ((hin_pres_gt a ha0).trans
        (Function.update_of_ne (by simp only [hbMatchLBase_def] at ha0; hb_addr) _ _))⟩

theorem hbInit_phaseState {n m : ℕ} {s : Memory.State} (hfr : s.frontier = hbBase n m) :
    let prog := do
      let _ ← Memory.alloc (hbScratch n m)
      let csr ← iterate hbBuildRowOuter (n, m) n (0, 0)
      Memory.write (hbOffLBase n m + n) csr.2
      fillRange ((hbMatchLBase n m, m), n)
      fillRange ((hbMatchRBase n m, n), m)
      fillRange ((hbVisPBase n m, 0), n)
      fillRange ((hbPredPBase n m, n), n)
      fillRange ((hbVisBBase n m, 0), m)
    let t' := (Memory.spec 0).clientState s prog
    HbPhaseStateInv n m 0 t' ∧ hbMatchedL n m t' = 0 ∧
      (∀ a < hbBase n m, t'.mem a = s.mem a) := by
  dsimp only
  rw [clientState_bind, hb_clientState_alloc]
  set s1 : Memory.State := ⟨clear s.mem s.frontier (hbScratch n m), s.frontier + hbScratch n m⟩
  have hadj1 : ∀ idx < n * m, s1.mem (hbAdjLBase n m + idx) < m := by
    intro idx hidx
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm => by rw [hm, Nat.mul_zero] at hidx; omega)
    have hclr : s1.mem (hbAdjLBase n m + idx) = 0 :=
      clear_of_owns ⟨by hb_omega, by hb_omega⟩
    omega
  rw [clientState_bind]
  have houter := hbBuildRowOuter_pres n 0 0 s1 (by omega) (by omega) hadj1
    (fun _ h => by omega) (fun h => by omega)
  dsimp only at houter
  rcases houter with ⟨_, hcsr_le, _, hadj2, hmono2, hprev2, hpres2_lt, _⟩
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
    have ha_mr : a < hbMatchRBase n m := by simp only [hbMatchLBase_def] at ha; hb_addr
    have ha_vp : a < hbVisPBase n m := by simp only [hbMatchLBase_def] at ha; hb_addr
    have ha_pp : a < hbPredPBase n m := by simp only [hbMatchLBase_def] at ha; hb_addr
    have ha_vb : a < hbVisBBase n m := by simp only [hbMatchLBase_def] at ha; hb_addr
    rw [hs8.2 a (Or.inl ha_vb), hs7.2 a (Or.inl ha_pp),
      hs6.2 a (Or.inl ha_vp), hs5.2 a (Or.inl ha_mr),
      hs4.2 a (Or.inl ha)]
  have hml_end : ∀ p < n, s8.mem (hbMatchLBase n m + p) = m := fun p hp => by
    rw [hs8.2 _ (Or.inl (by hb_addr)), hs7.2 _ (Or.inl (by hb_addr)),
      hs6.2 _ (Or.inl (by hb_addr)), hs5.2 _ (Or.inl (by hb_addr)), hs4.1 p hp]
  have hmr_end : ∀ b < m, s8.mem (hbMatchRBase n m + b) = n := fun b hb => by
    rw [hs8.2 _ (Or.inl (by hb_addr)), hs7.2 _ (Or.inl (by hb_addr)),
      hs6.2 _ (Or.inl (by hb_addr)), hs5.1 b hb]
  have hvp_end : ∀ p < n, s8.mem (hbVisPBase n m + p) = 0 := fun p hp => by
    rw [hs8.2 _ (Or.inl (by hb_addr)), hs7.2 _ (Or.inl (by hb_addr)), hs6.1 p hp]
  have hvb_end : ∀ b < m, s8.mem (hbVisBBase n m + b) = 0 := fun b hb => hs8.1 b hb
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · rw [HbPhaseStateInv_def, HbMatchExcept_def]
    refine ⟨⟨fun u hu => ?_, ?_, fun idx hidx => ?_,
        fun p hp => (hml_end p hp).le, fun b hb => (hmr_end b hb).le, fun p hp b hb => ?_⟩,
      fun p hp => by rw [hvp_end p hp], fun b hb => by rw [hvb_end b hb]⟩
    · rw [hlt_ml _ (by hb_addr), hlt_ml _ (by hb_addr)]
      dsimp only [s3]
      by_cases hun : u + 1 < n
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hmono2 u (by omega)
      · have hueq : u = n - 1 := by omega
        rw [hueq, show hbOffLBase n m + (n - 1) + 1 = hbOffLBase n m + n by omega]
        rw [Function.update_of_ne (by omega), Function.update_self]
        have hp2 := hprev2 (by omega)
        simpa only [Nat.zero_add] using hp2
    · rw [hlt_ml _ (by hb_addr)]
      dsimp only [s3]; rw [Function.update_self]
      simpa only [Nat.zero_add] using hcsr_le
    · rw [hlt_ml _ (by hb_addr)]
      dsimp only [s3]; rw [Function.update_of_ne (by hb_addr)]
      exact hadj2 idx hidx
    · rw [hml_end p hp, hmr_end b hb]
      exact ⟨fun h => absurd h hb.ne.symm, fun ⟨h, _⟩ => absurd h hp.ne.symm⟩
  · rw [hbMatchedL_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    rw [hml_end q.val q.isLt] at hq
    exact Nat.lt_irrefl _ hq
  · have ha_ml : a < hbMatchLBase n m := by simp only [hbBase_def] at ha; hb_addr
    have ha_off : a < hbOffLBase n m := by simp only [hbBase_def] at ha; hb_addr
    rw [hlt_ml a ha_ml]
    dsimp only [s3]
    rw [Function.update_of_ne (by simp only [hbBase_def] at ha; hb_addr), hpres2_lt a ha_off]
    exact clear_of_not_owns (fun hown => by
      dsimp only [Block.Owns] at hown; rw [hfr] at hown; omega)

theorem hbMain_realizes :
    Realizes .exact hbMain (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d s => Fits w (hbWorkspace d.1 d.2) ∧ s.frontier = hbBase d.1 d.2)
      (fun _ _ => 0) := by
  refine Realizes.congr ?_ (fun d => (hbMain_def d).symm)
  realize [hbBuildRowOuter_realizes, fillRange_realizes, hbPhaseStep_realizes]
  all_goals try (obtain ⟨hw, hfr⟩ := h; (try rw [hfr]); exact hw.of_le (by hb_omega))
  · obtain ⟨hw, hfr⟩ := h
    refine iterationSafe_of_stepInv _ _ w _ (fun rem st t =>
      st.1 + rem = d.1 ∧ st.2 ≤ st.1 * d.2) ?_ (a := (0, 0)) ⟨Nat.zero_add _, by omega⟩
    intro rem st t ⟨hsum, hle⟩
    dsimp only at hsum hle ⊢
    refine ⟨⟨hw, by omega, hle⟩, ?_⟩
    rw [clientResult_hbBuildRowOuter]; dsimp only
    have hinner : ((Memory.spec 0).clientResult t (hbBuildRowOuter ((d.1, d.2), st))).2 ≤
        (st.1 + 1) * d.2 := by
      rw [hbBuildRowOuter_def]; dsimp only
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind, clientResult_pure]
      dsimp only
      have hm := iterate_invariant_of hbBuildRowInner ((d.1, d.2), st.1)
        (fun rem' p _ => p.1 + rem' = d.2 ∧ p.2 ≤ st.1 * d.2 + p.1)
        (fun rem' p s ⟨hs', hp⟩ => by
          rw [clientResult_hbBuildRowInner]; dsimp only
          split_ifs <;> refine ⟨by omega, by omega⟩)
        (s := ⟨Function.update t.mem (hbOffLBase d.1 d.2 + st.1) st.2, t.frontier⟩)
        (n := d.2) (a := (0, st.2)) ⟨Nat.zero_add _, by omega⟩
      have hm_fst : ((Memory.spec 0).clientResult
          ⟨Function.update t.mem (hbOffLBase d.1 d.2 + st.1) st.2, t.frontier⟩
          (iterate hbBuildRowInner ((d.1, d.2), st.1) d.2 (0, st.2))).1 = d.2 := by
        have := hm.1; omega
      have hm_snd := hm.2
      rw [hm_fst] at hm_snd
      have : (st.1 + 1) * d.2 = st.1 * d.2 + d.2 := by ring
      omega
    exact ⟨by omega, hinner⟩
  · intro hv_while
    obtain ⟨hw, hfr⟩ := h
    have hinit := hbInit_phaseState hfr
    dsimp only at hinit
    rw [clientState_bind, hb_clientState_alloc, clientState_bind, clientState_bind,
      clientState_write, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind] at hinit
    refine whileSafe_of_measure (fun _ st => st.1 ≠ 0) hbPhaseStep _ w (d.1, d.2)
      (fun st t => (st.1 ≠ 0 → st.2.1 = st.2.2 ∧ st.2.2 ≤ d.1) ∧
        HbPhaseStateInv d.1 d.2 st.2.1 t ∧ st.2.2 = hbMatchedL d.1 d.2 t)
      (fun st _ => if st.1 = 0 then 0 else d.1 + 1 - st.2.2)
      (fun st t ⟨_, _, hcard⟩ hzero => by
        have hle_n : st.2.2 ≤ d.1 := hcard ▸ hbMatchedL_le d.1 d.2 t
        by_contra hne
        simp only [hne, ↓reduceIte] at hzero
        omega)
      (fun st t ⟨hflag, hpsi, hcard⟩ hg _ => ?_)
      ⟨fun _ => ⟨rfl, Nat.zero_le _⟩, hinit.1, hinit.2.1.symm⟩ (by simp) hv_while
    obtain ⟨hround_eq, hmat_le⟩ := hflag hg
    have hround_le : st.2.1 ≤ d.1 := hround_eq ▸ hmat_le
    have hstep := hbPhaseStep_pres hpsi hcard
    dsimp only at hstep
    rcases hstep with ⟨hround', hpsi', hcard', hcase, _⟩
    refine ⟨⟨hw.of_le (by hb_omega), hround_le, hmat_le, hpsi⟩,
      ⟨fun hne' => ?_, hpsi', hcard'⟩, ?_⟩
    · rcases hcase with h0 | ⟨_, hinc, _, hlt⟩
      · exact absurd h0 hne'
      · exact ⟨by omega, by omega⟩
    · have hle_n : st.2.2 ≤ d.1 := hcard ▸ hbMatchedL_le d.1 d.2 t
      rcases hcase with h0 | ⟨h1, hinc, _, hlt⟩
      · simp [h0, hg]; omega
      · simp [h1, hg, hinc]; omega

theorem hbProg_realizes :
    Realizes .exact hbProg (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (hbWorkspace (st.mem 1) (st.mem 2)) ∧
        st.frontier = hbBase (st.mem 1) (st.mem 2))
      (fun _ _ => 0) := by
  refine Realizes.congr ?_ (fun u => (hbProg_def u).symm)
  realize [hbMain_realizes]
  all_goals
    obtain ⟨hw, hfr⟩ := h
    first
    | exact hfr
    | exact hw.of_le (by hb_omega)

end HospitalWordRAMRealize

end Papers.arxiv_2601_06737
