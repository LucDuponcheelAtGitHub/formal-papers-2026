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

public import Papers.arxiv_2601_06737.HospitalWordRAMProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BFS Step Invariants for `O(VE)` Bipartite Matching

Proves single-neighbor and queue-pop BFS invariants (`hbBfsNbrStep_pres_inv`,
`hbBfsNbrStep_pres_vb`, `HbBfsLoopInv`, `hbBfsStep_pres_inv`) for `hbProg`.
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section HospitalWordRAMBfs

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

private theorem hbMatchExcept_of_eq_lt {n m dB : ℕ} {t : Memory.State} {mem' : ℕ → ℕ}
    {fr : ℕ} (hpres : ∀ a < hbVisPBase n m, mem' a = t.mem a)
    (hm : HbMatchExcept n m dB t) :
    HbMatchExcept n m dB ⟨mem', fr⟩ := by
  rw [HbMatchExcept_def] at hm ⊢
  rcases hm with ⟨hmono, hoff, hadj, hml, hmr, hbij⟩
  refine ⟨fun u hu => by
      dsimp only; rw [hpres _ (by hb_omega), hpres _ (by hb_omega)]; exact hmono u hu,
    by dsimp only; rw [hpres _ (by hb_omega)]; exact hoff,
    fun idx hidx => by dsimp only; rw [hpres _ (by hb_omega)]; exact hadj idx hidx,
    fun q hq => by dsimp only; rw [hpres _ (by hb_omega)]; exact hml q hq,
    fun b' hb' => by dsimp only; rw [hpres _ (by hb_omega)]; exact hmr b' hb',
    fun q hq b' hb' => by
      dsimp only; rw [hpres _ (by hb_omega), hpres _ (by hb_omega)]; exact hbij q hq b' hb'⟩

private theorem hbQueueInv_update_visB {n m phase qTail b : ℕ} {t : Memory.State}
    (hb : b < m) (hm : HbMatchExcept n m m t) (hqi : HbQueueInv n m phase qTail t) :
    HbQueueInv n m phase qTail
      ⟨Function.update t.mem (hbVisBBase n m + b) phase, t.frontier⟩ := by
  rw [HbMatchExcept_def] at hm
  rcases hm with ⟨hmono, hoff, _, _, _, _⟩
  rw [HbQueueInv_def] at hqi ⊢
  rcases hqi with ⟨hqt_n, hcard, hq_lt, hq_inj, hq_vis, hvis_q, hpred⟩
  have hlt_b : ∀ a < hbVisBBase n m,
      Function.update t.mem (hbVisBBase n m + b) phase a = t.mem a := fun a ha =>
    Function.update_of_ne (by hb_omega) _ _
  have hgt_b : ∀ a, hbQueueBase n m ≤ a →
      Function.update t.mem (hbVisBBase n m + b) phase a = t.mem a := fun a ha =>
    Function.update_of_ne (by hb_omega) _ _
  refine ⟨hqt_n, ?_, fun idx hidx => by
      dsimp only; rw [hgt_b _ (by hb_omega)]; exact hq_lt idx hidx,
    fun i1 h1 i2 h2 heq => by
      dsimp only at heq
      rw [hgt_b _ (by hb_omega), hgt_b _ (by hb_omega)] at heq
      exact hq_inj i1 h1 i2 h2 heq,
    fun idx hidx => by
      have hq_lt_idx := hq_lt idx hidx
      have hq_eq : Function.update t.mem (hbVisBBase n m + b) phase (hbQueueBase n m + idx) =
          t.mem (hbQueueBase n m + idx) := hgt_b _ (by hb_omega)
      dsimp only
      rw [hq_eq, hlt_b _ (by hb_omega)]
      exact hq_vis idx hidx,
    fun q hq hvq => by
      dsimp only at hvq ⊢
      rw [hlt_b _ (by hb_omega)] at hvq
      obtain ⟨idx, hi, heq⟩ := hvis_q q hq hvq
      exact ⟨idx, hi, by rw [hgt_b _ (by hb_omega)]; exact heq⟩,
    fun idx hidx => by
      have hq_lt_idx := hq_lt idx hidx
      have hq_eq : Function.update t.mem (hbVisBBase n m + b) phase (hbQueueBase n m + idx) =
          t.mem (hbQueueBase n m + idx) := hgt_b _ (by hb_omega)
      have hpp_eq : Function.update t.mem (hbVisBBase n m + b) phase
          (hbPredPBase n m + t.mem (hbQueueBase n m + idx)) =
          t.mem (hbPredPBase n m + t.mem (hbQueueBase n m + idx)) := hlt_b _ (by hb_omega)
      have hml_eq : Function.update t.mem (hbVisBBase n m + b) phase
          (hbMatchLBase n m + t.mem (hbQueueBase n m + idx)) =
          t.mem (hbMatchLBase n m + t.mem (hbQueueBase n m + idx)) := hlt_b _ (by hb_omega)
      dsimp only
      rw [hq_eq, hpp_eq, hml_eq]
      rcases hpred idx hidx with
          hl | ⟨hp1, hp2, ⟨idx', hi', heq'⟩, ⟨j0, hj0_1, hj0_2, hj0_e⟩⟩
      · exact Or.inl hl
      · have hj0_nm : j0 < n * m := by
          have h0 := hb_off_le_of_mono hmono hoff
            (t.mem (hbPredPBase n m + t.mem (hbQueueBase n m + idx)) + 1) (by omega)
          rw [← add_assoc] at h0; omega
        exact Or.inr ⟨hp1, hp2,
          ⟨idx', hi', by rw [hgt_b _ (by hb_omega)]; exact heq'⟩,
          ⟨j0, by rw [hlt_b _ (by hb_omega)]; exact hj0_1,
            by rw [hlt_b _ (by hb_omega)]; exact hj0_2,
            by rw [hlt_b _ (by hb_omega)]; exact hj0_e⟩⟩⟩
  dsimp only
  rw [hcard]; congr 1; ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hlt_b _ (by hb_omega)]

private theorem hbFreeB_preserve {n m freeB freeP j0 : ℕ} {t : Memory.State} {mem' : ℕ → ℕ}
    (hm : HbMatchExcept n m m t) (hfp : freeP < n ∨ freeB = m) (hf : freeB < m)
    (hpres : ∀ a < hbVisPBase n m, mem' a = t.mem a)
    (hfree_m : t.mem (hbMatchRBase n m + freeB) = n)
    (hj01 : t.mem (hbOffLBase n m + freeP) ≤ j0)
    (hj02 : j0 < t.mem (hbOffLBase n m + freeP + 1))
    (hj0e : t.mem (hbAdjLBase n m + j0) = freeB) :
    mem' (hbMatchRBase n m + freeB) = n ∧
      ∃ j1, mem' (hbOffLBase n m + freeP) ≤ j1 ∧ j1 < mem' (hbOffLBase n m + freeP + 1) ∧
        mem' (hbAdjLBase n m + j1) = freeB := by
  rw [HbMatchExcept_def] at hm
  rcases hm with ⟨hmono, hoff, _, _, _, _⟩
  have hfp_lt : freeP < n := by rcases hfp with h | h <;> first | exact h | omega
  have hj0_nm : j0 < n * m := by
    have h0 := hb_off_le_of_mono hmono hoff (freeP + 1) (by omega)
    rw [← add_assoc] at h0; omega
  refine ⟨by rw [hpres _ (by hb_omega)]; exact hfree_m,
    j0, by rw [hpres _ (by hb_omega)]; exact hj01,
    by rw [hpres _ (by hb_omega)]; exact hj02,
    by rw [hpres _ (by hb_omega)]; exact hj0e⟩

theorem hbBfsNbrStep_pres_inv {n m phase p j qTail freeB freeP : ℕ} {t : Memory.State}
    (hp_lt : p < n) (hp_idx : ∃ idxp < qTail, t.mem (hbQueueBase n m + idxp) = p)
    (hj : j < n * m) (hge : t.mem (hbOffLBase n m + p) ≤ j)
    (hlt : j < t.mem (hbOffLBase n m + p + 1)) (hfb : freeB ≤ m)
    (hfp : freeP < n ∨ freeB = m)
    (hfp_vis : freeB < m → t.mem (hbVisPBase n m + freeP) = phase)
    (hm : HbMatchExcept n m m t) (hqi : HbQueueInv n m phase qTail t) :
    let d := (((n, m), phase), p)
    let st := ((j, qTail), (freeB, freeP))
    let res := (Memory.spec 0).clientResult t (hbBfsNbrStep (d, st))
    let t' := (Memory.spec 0).clientState t (hbBfsNbrStep (d, st))
    res.1.1 = j + 1 ∧ res.2.1 ≤ m ∧
      (res.2.2 < n ∨ res.2.1 = m) ∧
      (res.2.1 < m → t'.mem (hbVisPBase n m + res.2.2) = phase) ∧
      HbMatchExcept n m m t' ∧ HbQueueInv n m phase res.1.2 t' ∧
      (∀ a, a < hbVisPBase n m → t'.mem a = t.mem a) := by
  obtain ⟨idxp, hidxp_lt, hidxp_eq⟩ := hp_idx
  have hm_copy := hm
  have hqi_copy := hqi
  rw [HbMatchExcept_def] at hm
  rcases hm with ⟨hmono, hoff, hadj, hml, hmr, hbij⟩
  rw [HbQueueInv_def] at hqi
  rcases hqi with ⟨hqt_n, hcard, hq_lt, hq_inj, hq_vis, hvis_q, hpred⟩
  have hb_lt := hadj j hj
  set b := t.mem (hbAdjLBase n m + j)
  have hmb_le := hmr b hb_lt
  dsimp only
  rw [hbBfsNbrStep_def]
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read, clientState_bind_read]
  by_cases hvb : t.mem (hbVisBBase n m + b) = phase
  · simp only [b, hvb, ↓reduceIte]
    rw [clientResult_pure, clientState_pure]
    dsimp only
    exact ⟨rfl, hfb, hfp, hfp_vis, hm_copy, hqi_copy, fun _ _ => rfl⟩
  · simp only [b, hvb, ↓reduceIte]
    rw [clientResult_bind_write, clientState_bind_write, clientResult_bind_read,
      clientState_bind_read]
    dsimp only
    simp (disch := hb_omega) only [Function.update_of_ne]
    have hpres : ∀ a, a < hbVisPBase n m →
        Function.update t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) phase a =
          t.mem a := fun a ha => Function.update_of_ne (by hb_omega) _ _
    by_cases hmb : t.mem (hbMatchRBase n m + b) = n
    · simp only [b, hmb, ↓reduceIte]
      by_cases hfb0 : freeB = m
      · simp only [hfb0, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨rfl, hb_lt.le, Or.inl hp_lt, fun _ => ?_,
          hbMatchExcept_of_eq_lt hpres hm_copy,
          hbQueueInv_update_visB hb_lt hm_copy hqi_copy, hpres⟩
        rw [Function.update_of_ne (by hb_omega), ← hidxp_eq]
        exact hq_vis idxp hidxp_lt
      · simp only [hfb0, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨rfl, hfb, hfp, fun hf => ?_,
          hbMatchExcept_of_eq_lt hpres hm_copy,
          hbQueueInv_update_visB hb_lt hm_copy hqi_copy, hpres⟩
        rw [Function.update_of_ne (by hb_omega)]; exact hfp_vis hf
    · simp only [b, hmb, ↓reduceIte]
      rw [clientResult_bind_read, clientState_bind_read]
      dsimp only
      simp (disch := hb_omega) only [Function.update_of_ne]
      by_cases hvp : t.mem (hbVisPBase n m + t.mem (hbMatchRBase n m + b)) = phase
      · simp only [b, hvp, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨rfl, hfb, hfp, fun hf => ?_,
          hbMatchExcept_of_eq_lt hpres hm_copy,
          hbQueueInv_update_visB hb_lt hm_copy hqi_copy, hpres⟩
        rw [Function.update_of_ne (by hb_omega)]; exact hfp_vis hf
      · simp only [b, hvp, ↓reduceIte]
        rw [clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
          clientState_bind_write, clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        dsimp only
        set mb := t.mem (hbMatchRBase n m + b)
        have hmb_lt : mb < n := by omega
        have hml_mb : t.mem (hbMatchLBase n m + mb) = b :=
          (hbij mb hmb_lt b hb_lt).mpr ⟨rfl, hb_lt.ne⟩
        let mbFin : Fin n := ⟨mb, hmb_lt⟩
        have hnot : mbFin ∉
            Finset.univ.filter (fun q : Fin n => t.mem (hbVisPBase n m + q.val) = phase) := by
          simp [mbFin, hvp]
        have hssub : (Finset.univ.filter fun q : Fin n =>
            t.mem (hbVisPBase n m + q.val) = phase) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          exact ⟨mbFin, Finset.mem_univ _, fun hm' => hnot hm'⟩
        have hqt_lt : qTail < n := by
          have hclt : (Finset.univ.filter fun q : Fin n =>
              t.mem (hbVisPBase n m + q.val) = phase).card < n := by
            simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hssub
          omega
        set mem' := Function.update (Function.update (Function.update
          (Function.update t.mem (hbVisBBase n m + b) phase)
          (hbVisPBase n m + mb) phase) (hbPredPBase n m + mb) p)
          (hbQueueBase n m + qTail) mb
        have ht'_lt : ∀ a < hbVisPBase n m, mem' a = t.mem a := fun a ha => by
          dsimp only [mem']
          rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega),
            Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]
        have ht'_vp : ∀ q < n, mem' (hbVisPBase n m + q) =
            if q = mb then phase else t.mem (hbVisPBase n m + q) := fun q hq => by
          dsimp only [mem']
          rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]
          by_cases hqm : q = mb
          · subst hqm; simp [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega)]; simp [hqm]
        have ht'_pp : ∀ q < n, mem' (hbPredPBase n m + q) =
            if q = mb then p else t.mem (hbPredPBase n m + q) := fun q hq => by
          dsimp only [mem']
          rw [Function.update_of_ne (by hb_omega)]
          by_cases hqm : q = mb
          · subst hqm; simp [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
              Function.update_of_ne (by hb_omega)]; simp [hqm]
        have ht'_q : ∀ idx ≤ qTail, mem' (hbQueueBase n m + idx) =
            if idx = qTail then mb else t.mem (hbQueueBase n m + idx) := fun idx hidx => by
          dsimp only [mem']
          by_cases hi : idx = qTail
          · subst hi; simp [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
              Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]
            simp [hi]
        have hins : (Finset.univ.filter fun q : Fin n =>
            mem' (hbVisPBase n m + q.val) = phase) =
            insert mbFin (Finset.univ.filter fun q : Fin n =>
              t.mem (hbVisPBase n m + q.val) = phase) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          rw [ht'_vp q.1 q.2]
          by_cases hqm : q = mbFin
          · subst hqm; simp [mbFin]
          · have hne : q.val ≠ mb := fun h => hqm (Fin.ext h)
            simp [hqm, hne]
        refine ⟨rfl, hfb, hfp, fun hf => ?_,
          hbMatchExcept_of_eq_lt ht'_lt hm_copy, ?_, ht'_lt⟩
        · have hfp_lt : freeP < n := by rcases hfp with h | h <;> first | exact h | omega
          rw [ht'_vp freeP hfp_lt]
          split_ifs
          · rfl
          · exact hfp_vis hf
        · rw [HbQueueInv_def]
          refine ⟨by omega, by dsimp only; rw [hins, Finset.card_insert_of_notMem hnot, hcard],
            fun idx hidx => ?_, fun i1 h1 i2 h2 heq => ?_,
            fun idx hidx => ?_, fun q hq hvq => ?_, fun idx hidx => ?_⟩
          · dsimp only
            rw [ht'_q idx (by omega)]
            split_ifs
            · exact hmb_lt
            · exact hq_lt idx (by omega)
          · have hnot_in : ∀ idx < qTail, t.mem (hbQueueBase n m + idx) ≠ mb := fun idx hi he =>
              hvp (he ▸ hq_vis idx hi)
            dsimp only at heq
            rw [ht'_q i1 (by omega), ht'_q i2 (by omega)] at heq
            by_cases h1e : i1 = qTail <;> by_cases h2e : i2 = qTail
            · omega
            · simp only [h1e, ↓reduceIte, h2e] at heq
              exact absurd heq.symm (hnot_in i2 (by omega))
            · simp only [h1e, ↓reduceIte, h2e] at heq
              exact absurd heq (hnot_in i1 (by omega))
            · simp only [h1e, ↓reduceIte, h2e] at heq
              exact hq_inj i1 (by omega) i2 (by omega) heq
          · dsimp only
            rw [ht'_q idx (by omega)]
            split_ifs with hi
            · rw [ht'_vp _ hmb_lt]; simp
            · have hq_lt_idx := hq_lt idx (by omega)
              rw [ht'_vp _ hq_lt_idx]
              split_ifs
              · rfl
              · exact hq_vis idx (by omega)
          · dsimp only at hvq ⊢
            rw [ht'_vp q hq] at hvq
            by_cases hqm : q = mb
            · subst hqm
              exact ⟨qTail, Nat.lt_succ_self _, by rw [ht'_q qTail le_rfl]; simp⟩
            · simp only [hqm, ↓reduceIte] at hvq
              obtain ⟨idx, hi, heq⟩ := hvis_q q hq hvq
              exact ⟨idx, by omega, by
                rw [ht'_q idx (by omega)]; simp [show idx ≠ qTail by omega, heq]⟩
          · dsimp only
            by_cases hi : idx = qTail
            · rw [hi, ht'_q qTail le_rfl]
              simp only [↓reduceIte]
              rw [ht'_pp mb hmb_lt, ht'_lt _ (by hb_omega)]
              simp only [↓reduceIte]
              exact Or.inr ⟨hp_lt, by omega,
                ⟨idxp, hidxp_lt,
                  by rw [ht'_q idxp (by omega)]; simp [show idxp ≠ qTail by omega, hidxp_eq]⟩,
                ⟨j, by rw [ht'_lt _ (by hb_omega)]; exact hge,
                  by rw [ht'_lt _ (by hb_omega)]; exact hlt,
                  by rw [ht'_lt _ (by hb_omega)]; exact hml_mb.symm⟩⟩
            · have hq_lt_idx := hq_lt idx (by omega)
              have hne : t.mem (hbQueueBase n m + idx) ≠ mb := fun he =>
                hvp (he ▸ hq_vis idx (by omega))
              rw [ht'_q idx (by omega)]
              simp only [hi, ↓reduceIte]
              rw [ht'_pp _ hq_lt_idx, ht'_lt _ (by hb_omega)]
              simp only [hne, ↓reduceIte]
              rcases hpred idx (by omega) with
                  hl | ⟨hp1, hp2, ⟨idx', hi', heq'⟩, ⟨j0, hj0_1, hj0_2, hj0_e⟩⟩
              · exact Or.inl hl
              · have hj0_nm : j0 < n * m := by
                  have h0 := hb_off_le_of_mono hmono hoff
                    (t.mem (hbPredPBase n m + t.mem (hbQueueBase n m + idx)) + 1) (by omega)
                  rw [← add_assoc] at h0; omega
                exact Or.inr ⟨hp1, hp2,
                  ⟨idx', by omega, by
                    rw [ht'_q idx' (by omega)]; simp [show idx' ≠ qTail by omega, heq']⟩,
                  ⟨j0, by rw [ht'_lt _ (by hb_omega)]; exact hj0_1,
                    by rw [ht'_lt _ (by hb_omega)]; exact hj0_2,
                    by rw [ht'_lt _ (by hb_omega)]; exact hj0_e⟩⟩

theorem hbBfsNbrStep_pres_vb {n m phase p j qTail freeB freeP : ℕ} {t : Memory.State}
    (hp_lt : p < n) (hj : j < n * m) (hge : t.mem (hbOffLBase n m + p) ≤ j)
    (hlt : j < t.mem (hbOffLBase n m + p + 1)) (hfb : freeB ≤ m)
    (hfp : freeP < n ∨ freeB = m) (hm : HbMatchExcept n m m t)
    (hvb_matched : freeB = m → ∀ b' < m,
      t.mem (hbVisBBase n m + b') = phase → t.mem (hbMatchRBase n m + b') < n)
    (hvb_visP : ∀ b' < m, t.mem (hbVisBBase n m + b') = phase →
      t.mem (hbMatchRBase n m + b') < n →
      t.mem (hbVisPBase n m + t.mem (hbMatchRBase n m + b')) = phase)
    (hfb_spec : freeB < m → t.mem (hbMatchRBase n m + freeB) = n ∧
      ∃ j0, t.mem (hbOffLBase n m + freeP) ≤ j0 ∧
        j0 < t.mem (hbOffLBase n m + freeP + 1) ∧
        t.mem (hbAdjLBase n m + j0) = freeB)
    (hvp_le : ∀ q < n, t.mem (hbVisPBase n m + q) ≤ phase)
    (hvb_le : ∀ b' < m, t.mem (hbVisBBase n m + b') ≤ phase) :
    let d := (((n, m), phase), p)
    let st := ((j, qTail), (freeB, freeP))
    let res := (Memory.spec 0).clientResult t (hbBfsNbrStep (d, st))
    let t' := (Memory.spec 0).clientState t (hbBfsNbrStep (d, st))
    qTail ≤ res.1.2 ∧
      (∀ idx < qTail, t'.mem (hbQueueBase n m + idx) = t.mem (hbQueueBase n m + idx)) ∧
      (∀ b' < m, t.mem (hbVisBBase n m + b') = phase → t'.mem (hbVisBBase n m + b') = phase) ∧
      (∀ q < n, t.mem (hbVisPBase n m + q) = phase → t'.mem (hbVisPBase n m + q) = phase) ∧
      t'.mem (hbVisBBase n m + t'.mem (hbAdjLBase n m + j)) = phase ∧
      (res.2.1 = m → ∀ b' < m,
        t'.mem (hbVisBBase n m + b') = phase → t'.mem (hbMatchRBase n m + b') < n) ∧
      (∀ b' < m, t'.mem (hbVisBBase n m + b') = phase →
        t'.mem (hbMatchRBase n m + b') < n →
        t'.mem (hbVisPBase n m + t'.mem (hbMatchRBase n m + b')) = phase) ∧
      (res.2.1 < m → t'.mem (hbMatchRBase n m + res.2.1) = n ∧
        ∃ j0, t'.mem (hbOffLBase n m + res.2.2) ≤ j0 ∧
          j0 < t'.mem (hbOffLBase n m + res.2.2 + 1) ∧
          t'.mem (hbAdjLBase n m + j0) = res.2.1) ∧
      (∀ q < n, t'.mem (hbVisPBase n m + q) ≤ phase) ∧
      (∀ b' < m, t'.mem (hbVisBBase n m + b') ≤ phase) := by
  have hm_copy := hm
  rw [HbMatchExcept_def] at hm
  rcases hm with ⟨hmono, hoff, hadj, hml, hmr, hbij⟩
  have hb_lt := hadj j hj
  set b := t.mem (hbAdjLBase n m + j)
  have hmb_le := hmr b hb_lt
  dsimp only
  rw [hbBfsNbrStep_def]
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read, clientState_bind_read]
  by_cases hvb : t.mem (hbVisBBase n m + b) = phase
  · simp only [b, hvb, ↓reduceIte]
    rw [clientResult_pure, clientState_pure]
    dsimp only
    exact ⟨le_rfl, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h, hvb, hvb_matched,
      hvb_visP, hfb_spec, hvp_le, hvb_le⟩
  · simp only [b, hvb, ↓reduceIte]
    rw [clientResult_bind_write, clientState_bind_write, clientResult_bind_read,
      clientState_bind_read]
    dsimp only
    simp (disch := hb_omega) only [Function.update_of_ne]
    by_cases hmb : t.mem (hbMatchRBase n m + b) = n
    · simp only [b, hmb, ↓reduceIte]
      by_cases hfb0 : freeB = m
      · simp only [hfb0, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨le_rfl, fun _ _ => by rw [Function.update_of_ne (by hb_omega)],
          fun b' _ h => by by_cases hbb : b' = b <;> simp [hbb, b, h],
          fun _ _ h => by rwa [Function.update_of_ne (by hb_omega)],
          by
            have hadj_j :
                Function.update t.mem (hbVisBBase n m + b) phase (hbAdjLBase n m + j) = b :=
              Function.update_of_ne (by hb_omega) _ _
            rw [hadj_j, Function.update_self],
          fun hm' => by omega,
          fun b' hb' hvb' hlt' => ?_,
          fun _ => ⟨by rw [Function.update_of_ne (by hb_omega)]; exact hmb,
            ⟨j, by rw [Function.update_of_ne (by hb_omega)]; exact hge,
              by rw [Function.update_of_ne (by hb_omega)]; exact hlt,
              by rw [Function.update_of_ne (by hb_omega)]⟩⟩,
          fun q hq => by rw [Function.update_of_ne (by hb_omega)]; exact hvp_le q hq,
          fun b' hb' => by
            by_cases hbb : b' = b
            · subst hbb; rw [Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact hvb_le b' hb'⟩
        have hmr_eq : Function.update t.mem (hbVisBBase n m + b) phase (hbMatchRBase n m + b') =
            t.mem (hbMatchRBase n m + b') := Function.update_of_ne (by hb_omega) _ _
        rw [hmr_eq] at hlt' ⊢
        by_cases hbb : b' = b
        · subst hbb; omega
        · rw [Function.update_of_ne (by omega)] at hvb'
          rw [Function.update_of_ne (by hb_omega)]; exact hvb_visP b' hb' hvb' hlt'
      · simp only [hfb0, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨le_rfl, fun _ _ => by rw [Function.update_of_ne (by hb_omega)],
          fun b' _ h => by by_cases hbb : b' = b <;> simp [hbb, b, h],
          fun _ _ h => by rwa [Function.update_of_ne (by hb_omega)],
          by
            have hadj_j :
                Function.update t.mem (hbVisBBase n m + b) phase (hbAdjLBase n m + j) = b :=
              Function.update_of_ne (by hb_omega) _ _
            rw [hadj_j, Function.update_self],
          fun hm' => absurd hm' hfb0,
          fun b' hb' hvb' hlt' => ?_,
          fun hf => ?_,
          fun q hq => by rw [Function.update_of_ne (by hb_omega)]; exact hvp_le q hq,
          fun b' hb' => by
            by_cases hbb : b' = b
            · subst hbb; rw [Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact hvb_le b' hb'⟩
        · have hmr_eq : Function.update t.mem (hbVisBBase n m + b) phase (hbMatchRBase n m + b') =
              t.mem (hbMatchRBase n m + b') := Function.update_of_ne (by hb_omega) _ _
          rw [hmr_eq] at hlt' ⊢
          by_cases hbb : b' = b
          · subst hbb; omega
          · rw [Function.update_of_ne (by omega)] at hvb'
            rw [Function.update_of_ne (by hb_omega)]; exact hvb_visP b' hb' hvb' hlt'
        · obtain ⟨hfree_m, j0, hj01, hj02, hj0e⟩ := hfb_spec hf
          exact hbFreeB_preserve hm_copy hfp hf
            (fun a ha => Function.update_of_ne (by hb_omega) _ _) hfree_m hj01 hj02 hj0e
    · simp only [b, hmb, ↓reduceIte]
      rw [clientResult_bind_read, clientState_bind_read]
      dsimp only
      simp (disch := hb_omega) only [Function.update_of_ne]
      by_cases hvp : t.mem (hbVisPBase n m + t.mem (hbMatchRBase n m + b)) = phase
      · simp only [b, hvp, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨le_rfl, fun _ _ => by rw [Function.update_of_ne (by hb_omega)],
          fun b' _ h => by by_cases hbb : b' = b <;> simp [hbb, b, h],
          fun _ _ h => by rwa [Function.update_of_ne (by hb_omega)],
          by
            have hadj_j :
                Function.update t.mem (hbVisBBase n m + b) phase (hbAdjLBase n m + j) = b :=
              Function.update_of_ne (by hb_omega) _ _
            rw [hadj_j, Function.update_self],
          fun hm' b' hb' hvb' => ?_,
          fun b' hb' hvb' hlt' => ?_,
          fun hf => ?_,
          fun q hq => by rw [Function.update_of_ne (by hb_omega)]; exact hvp_le q hq,
          fun b' hb' => by
            by_cases hbb : b' = b
            · subst hbb; rw [Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact hvb_le b' hb'⟩
        · rw [Function.update_of_ne (by hb_omega)]
          by_cases hbb : b' = b
          · subst hbb; omega
          · rw [Function.update_of_ne (by omega)] at hvb'
            exact hvb_matched hm' b' hb' hvb'
        · have hmr_eq : Function.update t.mem (hbVisBBase n m + b) phase (hbMatchRBase n m + b') =
              t.mem (hbMatchRBase n m + b') := Function.update_of_ne (by hb_omega) _ _
          rw [hmr_eq] at hlt' ⊢
          rw [Function.update_of_ne (by hb_omega)]
          by_cases hbb : b' = b
          · subst hbb; exact hvp
          · rw [Function.update_of_ne (by omega)] at hvb'
            exact hvb_visP b' hb' hvb' hlt'
        · obtain ⟨hfree_m, j0, hj01, hj02, hj0e⟩ := hfb_spec hf
          exact hbFreeB_preserve hm_copy hfp hf
            (fun a ha => Function.update_of_ne (by hb_omega) _ _) hfree_m hj01 hj02 hj0e
      · simp only [b, hvp, ↓reduceIte]
        rw [clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
          clientState_bind_write, clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        dsimp only
        set mb := t.mem (hbMatchRBase n m + b)
        have hmb_lt : mb < n := by omega
        set mem' := Function.update (Function.update (Function.update
          (Function.update t.mem (hbVisBBase n m + b) phase)
          (hbVisPBase n m + mb) phase) (hbPredPBase n m + mb) p)
          (hbQueueBase n m + qTail) mb
        have ht'_lt : ∀ a < hbVisPBase n m, mem' a = t.mem a := fun a ha => by
          dsimp only [mem']
          simp only [hbVisPBase_def] at ha
          rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr),
            Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr)]
        have ht'_vb : ∀ b' < m, mem' (hbVisBBase n m + b') =
            if b' = b then phase else t.mem (hbVisBBase n m + b') := fun b' hb' => by
          dsimp only [mem']
          rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr),
            Function.update_of_ne (by hb_addr)]
          by_cases hbb : b' = b
          · subst hbb; simp [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; simp [hbb]
        have ht'_vp : ∀ q < n, mem' (hbVisPBase n m + q) =
            if q = mb then phase else t.mem (hbVisPBase n m + q) := fun q hq => by
          dsimp only [mem']
          rw [Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr)]
          by_cases hqm : q = mb
          · subst hqm; simp [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_addr)]; simp [hqm]
        have hvp_mono : ∀ q < n, t.mem (hbVisPBase n m + q) = phase →
            mem' (hbVisPBase n m + q) = phase := fun q hq hqp => by
          rw [ht'_vp q hq]
          split_ifs
          · rfl
          · exact hqp
        refine ⟨Nat.le_succ _,
          fun idx hidx => by
            dsimp only [mem']
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_addr),
              Function.update_of_ne (by hb_addr), Function.update_of_ne (by hb_addr)],
          fun b' hb' hvb' => by
            rw [ht'_vb b' hb']; split_ifs <;> first | exact hvb' | rfl,
          fun q hq hqp => hvp_mono q hq hqp,
          by
            have hadj_j : mem' (hbAdjLBase n m + j) = b := ht'_lt _ (by hb_omega)
            rw [hadj_j, ht'_vb b hb_lt]; simp,
          fun hm' b' hb' hvb' => ?_,
          fun b' hb' hvb' hlt' => ?_,
          fun hf => ?_,
          fun q hq => by
            rw [ht'_vp q hq]; split_ifs <;> first | exact le_rfl | exact hvp_le q hq,
          fun b' hb' => by
            rw [ht'_vb b' hb']
            split_ifs <;> first | exact le_rfl | exact hvb_le b' hb'⟩
        · rw [ht'_lt _ (by hb_omega)]
          rw [ht'_vb b' hb'] at hvb'
          by_cases hbb : b' = b
          · subst hbb; omega
          · simp only [hbb, ↓reduceIte] at hvb'
            exact hvb_matched hm' b' hb' hvb'
        · have hmr_eq : mem' (hbMatchRBase n m + b') = t.mem (hbMatchRBase n m + b') :=
            ht'_lt _ (by hb_omega)
          rw [hmr_eq] at hlt' ⊢
          rw [ht'_vb b' hb'] at hvb'
          by_cases hbb : b' = b
          · subst hbb; rw [ht'_vp _ hlt']; simp [mb]
          · simp only [hbb, ↓reduceIte] at hvb'
            exact hvp_mono _ hlt' (hvb_visP b' hb' hvb' hlt')
        · obtain ⟨hfree_m, j0, hj01, hj02, hj0e⟩ := hfb_spec hf
          exact hbFreeB_preserve hm_copy hfp hf ht'_lt hfree_m hj01 hj02 hj0e

/-- Full BFS loop invariant inside a single Edmonds–Karp phase. -/
@[expose]
def HbBfsLoopInv (n m phase : ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ)) (t : Memory.State) : Prop :=
  st.1.1 ≤ st.1.2 ∧
  st.2.1 ≤ m ∧
  (st.2.2 < n ∨ st.2.1 = m) ∧
  (st.2.1 < m → t.mem (hbVisPBase n m + st.2.2) = phase) ∧
  (st.2.1 < m → st.1.1 = st.1.2) ∧
  HbMatchExcept n m m t ∧
  HbQueueInv n m phase st.1.2 t ∧
  (st.2.1 = m → ∀ idx < st.1.1, ∀ j,
    t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + idx)) ≤ j →
    j < t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + idx) + 1) →
    t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) = phase) ∧
  (st.2.1 = m → ∀ b < m, t.mem (hbVisBBase n m + b) = phase → t.mem (hbMatchRBase n m + b) < n) ∧
  (∀ b < m, t.mem (hbVisBBase n m + b) = phase →
    t.mem (hbMatchRBase n m + b) < n →
    t.mem (hbVisPBase n m + t.mem (hbMatchRBase n m + b)) = phase) ∧
  (st.2.1 < m → t.mem (hbMatchRBase n m + st.2.1) = n ∧
    ∃ j0, t.mem (hbOffLBase n m + st.2.2) ≤ j0 ∧
      j0 < t.mem (hbOffLBase n m + st.2.2 + 1) ∧
      t.mem (hbAdjLBase n m + j0) = st.2.1) ∧
  (∀ q < n, t.mem (hbVisPBase n m + q) ≤ phase) ∧
  (∀ b < m, t.mem (hbVisBBase n m + b) ≤ phase)

theorem HbBfsLoopInv_def (n m phase : ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ)) (t : Memory.State) :
    HbBfsLoopInv n m phase st t ↔
      st.1.1 ≤ st.1.2 ∧
      st.2.1 ≤ m ∧
      (st.2.2 < n ∨ st.2.1 = m) ∧
      (st.2.1 < m → t.mem (hbVisPBase n m + st.2.2) = phase) ∧
      (st.2.1 < m → st.1.1 = st.1.2) ∧
      HbMatchExcept n m m t ∧
      HbQueueInv n m phase st.1.2 t ∧
      (st.2.1 = m → ∀ idx < st.1.1, ∀ j,
        t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + idx)) ≤ j →
        j < t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + idx) + 1) →
        t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) = phase) ∧
      (st.2.1 = m → ∀ b < m, t.mem (hbVisBBase n m + b) = phase →
        t.mem (hbMatchRBase n m + b) < n) ∧
      (∀ b < m, t.mem (hbVisBBase n m + b) = phase →
        t.mem (hbMatchRBase n m + b) < n →
        t.mem (hbVisPBase n m + t.mem (hbMatchRBase n m + b)) = phase) ∧
      (st.2.1 < m → t.mem (hbMatchRBase n m + st.2.1) = n ∧
        ∃ j0, t.mem (hbOffLBase n m + st.2.2) ≤ j0 ∧
          j0 < t.mem (hbOffLBase n m + st.2.2 + 1) ∧
          t.mem (hbAdjLBase n m + j0) = st.2.1) ∧
      (∀ q < n, t.mem (hbVisPBase n m + q) ≤ phase) ∧
      (∀ b < m, t.mem (hbVisBBase n m + b) ≤ phase) := Iff.rfl

private theorem hbBfsNbrLoop_pres {n m phase p qHead start stop : ℕ}
    (hp_lt : p < n) (hstop : stop ≤ n * m) :
    ∀ rem j qTail freeB freeP (t0 : Memory.State),
      start ≤ j → j + rem = stop →
      t0.mem (hbOffLBase n m + p) = start →
      t0.mem (hbOffLBase n m + p + 1) = stop →
      qHead < qTail →
      (∃ idxp < qTail, t0.mem (hbQueueBase n m + idxp) = p) →
      freeB ≤ m → (freeP < n ∨ freeB = m) →
      (freeB < m → t0.mem (hbVisPBase n m + freeP) = phase) →
      HbMatchExcept n m m t0 → HbQueueInv n m phase qTail t0 →
      (freeB = m → ∀ b' < m,
        t0.mem (hbVisBBase n m + b') = phase → t0.mem (hbMatchRBase n m + b') < n) →
      (∀ b' < m, t0.mem (hbVisBBase n m + b') = phase →
        t0.mem (hbMatchRBase n m + b') < n →
        t0.mem (hbVisPBase n m + t0.mem (hbMatchRBase n m + b')) = phase) →
      (freeB < m → t0.mem (hbMatchRBase n m + freeB) = n ∧
        ∃ j0, t0.mem (hbOffLBase n m + freeP) ≤ j0 ∧
          j0 < t0.mem (hbOffLBase n m + freeP + 1) ∧
          t0.mem (hbAdjLBase n m + j0) = freeB) →
      (∀ q < n, t0.mem (hbVisPBase n m + q) ≤ phase) →
      (∀ b' < m, t0.mem (hbVisBBase n m + b') ≤ phase) →
      (∀ idx < qHead, ∀ jj,
        t0.mem (hbOffLBase n m + t0.mem (hbQueueBase n m + idx)) ≤ jj →
        jj < t0.mem (hbOffLBase n m + t0.mem (hbQueueBase n m + idx) + 1) →
        t0.mem (hbVisBBase n m + t0.mem (hbAdjLBase n m + jj)) = phase) →
      (∀ jj, start ≤ jj → jj < j →
        t0.mem (hbVisBBase n m + t0.mem (hbAdjLBase n m + jj)) = phase) →
      let prog := iterate hbBfsNbrStep (((n, m), phase), p) rem ((j, qTail), (freeB, freeP))
      let res := (Memory.spec 0).clientResult t0 prog
      let t' := (Memory.spec 0).clientState t0 prog
      qTail ≤ res.1.2 ∧ res.2.1 ≤ m ∧ (res.2.2 < n ∨ res.2.1 = m) ∧
        (res.2.1 < m → t'.mem (hbVisPBase n m + res.2.2) = phase) ∧
        HbMatchExcept n m m t' ∧ HbQueueInv n m phase res.1.2 t' ∧
        (∀ idx < qTail, t'.mem (hbQueueBase n m + idx) = t0.mem (hbQueueBase n m + idx)) ∧
        (res.2.1 = m → ∀ b' < m,
          t'.mem (hbVisBBase n m + b') = phase → t'.mem (hbMatchRBase n m + b') < n) ∧
        (∀ b' < m, t'.mem (hbVisBBase n m + b') = phase →
          t'.mem (hbMatchRBase n m + b') < n →
          t'.mem (hbVisPBase n m + t'.mem (hbMatchRBase n m + b')) = phase) ∧
        (res.2.1 < m → t'.mem (hbMatchRBase n m + res.2.1) = n ∧
          ∃ j0, t'.mem (hbOffLBase n m + res.2.2) ≤ j0 ∧
            j0 < t'.mem (hbOffLBase n m + res.2.2 + 1) ∧
            t'.mem (hbAdjLBase n m + j0) = res.2.1) ∧
        (∀ q < n, t'.mem (hbVisPBase n m + q) ≤ phase) ∧
        (∀ b' < m, t'.mem (hbVisBBase n m + b') ≤ phase) ∧
        (∀ a < hbVisPBase n m, t'.mem a = t0.mem a) ∧
        (∀ idx < qHead, ∀ jj,
          t'.mem (hbOffLBase n m + t'.mem (hbQueueBase n m + idx)) ≤ jj →
          jj < t'.mem (hbOffLBase n m + t'.mem (hbQueueBase n m + idx) + 1) →
          t'.mem (hbVisBBase n m + t'.mem (hbAdjLBase n m + jj)) = phase) ∧
        (∀ jj, start ≤ jj → jj < stop →
          t'.mem (hbVisBBase n m + t'.mem (hbAdjLBase n m + jj)) = phase) ∧
        (∀ q < n, t0.mem (hbVisPBase n m + q) = phase → t'.mem (hbVisPBase n m + q) = phase) := by
  intro rem
  induction rem with
  | zero =>
    intro j qTail freeB freeP t0 hstart hj_eq _ _ hqh hp_idx hfb hfp hfp_vis hm hqi
      hvb_m hvb_vp hfb_sp hvp_le hvb_le hprev hcur
    have hjs : j = stop := by omega
    subst hjs
    dsimp only
    simp only [iterate, clientResult_pure]
    exact ⟨le_rfl, hfb, hfp, hfp_vis, hm, hqi, fun _ _ => rfl, hvb_m, hvb_vp, hfb_sp,
      hvp_le, hvb_le, fun _ _ => rfl, hprev, hcur, fun _ _ h => h⟩
  | succ rem ih =>
    intro j qTail freeB freeP t0 hstart hj_eq hstart_eq hstop_eq hqh hp_idx hfb hfp hfp_vis hm
      hqi hvb_m hvb_vp hfb_sp hvp_le hvb_le hprev hcur
    dsimp only
    rw [Nat.add_comm rem 1, iterate_add, iterate_one, clientResult_bind, clientState_bind]
    have hm_copy := hm
    have hqi_copy := hqi
    rw [HbMatchExcept_def] at hm
    rcases hm with ⟨hmono, hoff, hadj, _, _, _⟩
    rw [HbQueueInv_def] at hqi
    rcases hqi with ⟨_, _, hq_lt, _, _, _, _⟩
    have hj_lt : j < n * m := by omega
    have hge_j : t0.mem (hbOffLBase n m + p) ≤ j := by omega
    have hlt_j : j < t0.mem (hbOffLBase n m + p + 1) := by omega
    have hinv1 := hbBfsNbrStep_pres_inv hp_lt hp_idx hj_lt hge_j hlt_j hfb hfp hfp_vis
      hm_copy hqi_copy
    have hvb1 := hbBfsNbrStep_pres_vb (qTail := qTail) hp_lt hj_lt hge_j hlt_j hfb hfp hm_copy
      hvb_m hvb_vp hfb_sp hvp_le hvb_le
    dsimp only at hinv1 hvb1
    revert hinv1 hvb1
    generalize (Memory.spec 0).clientResult t0
      (hbBfsNbrStep ((((n, m), phase), p), ((j, qTail), (freeB, freeP)))) = res1
    generalize (Memory.spec 0).clientState t0
      (hbBfsNbrStep ((((n, m), phase), p), ((j, qTail), (freeB, freeP)))) = t1
    intro hinv1 hvb1
    rcases hinv1 with ⟨hres1_j, hres1_fb, hres1_fp, hres1_fpvis, hm1, hqi1, hpres1⟩
    rcases hvb1 with ⟨hqt1_le, hq1_eq, hvb1_mono, hvp1_mono, hvb1_j, hvb1_m, hvb1_vp, hfb1_sp,
      hvp1_le, hvb1_le⟩
    obtain ⟨idxp, hidxp_lt, hidxp_eq⟩ := hp_idx
    have hp_idx1 : ∃ idxp < res1.1.2, t1.mem (hbQueueBase n m + idxp) = p :=
      ⟨idxp, Nat.lt_of_lt_of_le hidxp_lt hqt1_le, by rw [hq1_eq idxp hidxp_lt, hidxp_eq]⟩
    have hprev1 : ∀ idx < qHead, ∀ jj,
        t1.mem (hbOffLBase n m + t1.mem (hbQueueBase n m + idx)) ≤ jj →
        jj < t1.mem (hbOffLBase n m + t1.mem (hbQueueBase n m + idx) + 1) →
        t1.mem (hbVisBBase n m + t1.mem (hbAdjLBase n m + jj)) = phase := by
      intro idx hidx jj hjj1 hjj2
      have hidx_qt : idx < qTail := hidx.trans hqh
      have hq_eq_idx := hq1_eq idx hidx_qt
      have hq_lt_idx := hq_lt idx hidx_qt
      rw [hq_eq_idx] at hjj1 hjj2
      rw [hpres1 _ (by hb_omega)] at hjj1
      rw [hpres1 _ (by hb_omega)] at hjj2
      have hjj_nm : jj < n * m := by
        have h0 := hb_off_le_of_mono hmono hoff (t0.mem (hbQueueBase n m + idx) + 1) (by omega)
        rw [← add_assoc] at h0; omega
      have hadj_jj : t1.mem (hbAdjLBase n m + jj) = t0.mem (hbAdjLBase n m + jj) :=
        hpres1 _ (by hb_omega)
      rw [hadj_jj]
      exact hvb1_mono _ (hadj jj hjj_nm) (hprev idx hidx jj hjj1 hjj2)
    have hcur1 : ∀ jj, start ≤ jj → jj < res1.1.1 →
        t1.mem (hbVisBBase n m + t1.mem (hbAdjLBase n m + jj)) = phase := by
      intro jj hjj1 hjj2
      by_cases hj_eq_jj : jj = j
      · subst hj_eq_jj; exact hvb1_j
      · have hjj_lt_j : jj < j := by omega
        have hjj_nm : jj < n * m := by omega
        have hadj_jj : t1.mem (hbAdjLBase n m + jj) = t0.mem (hbAdjLBase n m + jj) :=
          hpres1 _ (by hb_omega)
        rw [hadj_jj]
        exact hvb1_mono _ (hadj jj hjj_nm) (hcur jj hjj1 hjj_lt_j)
    have hstart_eq1 : t1.mem (hbOffLBase n m + p) = start := by
      rw [hpres1 _ (by hb_omega), hstart_eq]
    have hstop_eq1 : t1.mem (hbOffLBase n m + p + 1) = stop := by
      rw [hpres1 _ (by hb_omega), hstop_eq]
    have hrem_spec := ih res1.1.1 res1.1.2 res1.2.1 res1.2.2 t1
      (by omega) (by omega) hstart_eq1 hstop_eq1 (hqh.trans_le hqt1_le) hp_idx1
      hres1_fb hres1_fp hres1_fpvis hm1 hqi1 hvb1_m hvb1_vp hfb1_sp hvp1_le hvb1_le hprev1 hcur1
    have heq_st : ((res1.1.1, res1.1.2), (res1.2.1, res1.2.2)) = res1 := rfl
    rw [heq_st] at hrem_spec
    rcases hrem_spec with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    exact ⟨hqt1_le.trans h1, h2, h3, h4, h5, h6,
      fun idx hidx => (h7 idx (hidx.trans_le hqt1_le)).trans (hq1_eq idx hidx),
      h8, h9, h10, h11, h12,
      fun a ha => (h13 a ha).trans (hpres1 a ha), h14, h15,
      fun q hq hqp => h16 q hq (hvp1_mono q hq hqp)⟩

theorem hbBfsStep_pres_inv {n m phase : ℕ} {st : (ℕ × ℕ) × (ℕ × ℕ)} {t : Memory.State}
    (hinv : HbBfsLoopInv n m phase st t) (hlt : st.1.1 < st.1.2) :
    let res := (Memory.spec 0).clientResult t (hbBfsStep (((n, m), phase), st))
    let t' := (Memory.spec 0).clientState t (hbBfsStep (((n, m), phase), st))
    st.1.2 ≤ res.1.2 ∧ HbBfsLoopInv n m phase res t' ∧
      (∀ a < hbVisPBase n m, t'.mem a = t.mem a) ∧
      (∀ q < n, t.mem (hbVisPBase n m + q) = phase → t'.mem (hbVisPBase n m + q) = phase) := by
  rw [HbBfsLoopInv_def] at hinv
  rcases hinv with ⟨hle_q, hfb, hfp, hfp_vis, hfb_lt, hm, hqi, hprev, hvb_m, hvb_vp,
    hfb_sp, hvp_le, hvb_le⟩
  have hfb_eq : st.2.1 = m := by
    by_contra hne
    exact absurd (hfb_lt (by omega)) (by omega)
  have hm_copy := hm
  have hqi_copy := hqi
  rw [HbMatchExcept_def] at hm
  rcases hm with ⟨hmono, hoff, hadj, _, _, _⟩
  rw [HbQueueInv_def] at hqi
  rcases hqi with ⟨_, _, hq_lt, _, _, _, _⟩
  let p := t.mem (hbQueueBase n m + st.1.1)
  have hp_lt : p < n := hq_lt st.1.1 hlt
  let start := t.mem (hbOffLBase n m + p)
  let stop := t.mem (hbOffLBase n m + p + 1)
  have hstart_stop : start ≤ stop := hmono p hp_lt
  have hstop_nm : stop ≤ n * m := by
    have h0 := hb_off_le_of_mono hmono hoff (p + 1) hp_lt
    rw [← add_assoc] at h0; exact h0
  rw [hbBfsStep_def]; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, clientResult_bind, clientState_bind]
  have hloop := hbBfsNbrLoop_pres hp_lt hstop_nm (stop - start) start st.1.2 st.2.1 st.2.2 t
    le_rfl (by omega) rfl rfl hlt ⟨st.1.1, hlt, rfl⟩ hfb hfp hfp_vis hm_copy hqi_copy
    (fun _ => hvb_m hfb_eq) hvb_vp hfb_sp hvp_le hvb_le (hprev hfb_eq)
    (fun jj hj1 hj2 => absurd hj2 (Nat.not_lt.mpr hj1))
  dsimp only [p, start, stop] at hloop
  revert hloop
  generalize (Memory.spec 0).clientResult t (iterate hbBfsNbrStep
    (((n, m), phase), t.mem (hbQueueBase n m + st.1.1))
    (t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) -
      t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)))
    ((t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)), st.1.2),
      (st.2.1, st.2.2))) = nbrRes
  generalize (Memory.spec 0).clientState t (iterate hbBfsNbrStep
    (((n, m), phase), t.mem (hbQueueBase n m + st.1.1))
    (t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) -
      t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)))
    ((t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)), st.1.2),
      (st.2.1, st.2.2))) = nbrSt
  intro hloop
  rcases hloop with ⟨hqt_le, hfb', hfp', hfp_vis', hm', hqi', hq_eq', hvb_m', hvb_vp', hfb_sp',
    hvp_le', hvb_le', hpres', hprev', hcur', hvp_mono'⟩
  split_ifs with hnbr
  · rw [clientResult_pure, clientState_pure]
    dsimp only
    refine ⟨hqt_le, ?_, hpres', hvp_mono'⟩
    rw [HbBfsLoopInv_def]; dsimp only
    exact ⟨le_rfl, hfb', hfp', hfp_vis', fun _ => rfl, hm', hqi',
      fun hm' => absurd hm' (by omega), hvb_m', hvb_vp', hfb_sp', hvp_le', hvb_le'⟩
  · rw [clientResult_pure, clientState_pure]
    dsimp only
    refine ⟨hqt_le, ?_, hpres', hvp_mono'⟩
    rw [HbBfsLoopInv_def]; dsimp only
    refine ⟨by omega, hfb', hfp', hfp_vis', fun h => absurd h hnbr, hm', hqi',
      fun _ idx hidx => ?_, hvb_m', hvb_vp', hfb_sp', hvp_le', hvb_le'⟩
    intro jj hj1 hj2
    by_cases hi : idx = st.1.1
    · rw [hi, hq_eq' st.1.1 hlt] at hj1 hj2
      rw [hpres' _ (by hb_omega)] at hj1
      rw [hpres' _ (by hb_omega)] at hj2
      exact hcur' jj hj1 hj2
    · exact hprev' idx (by omega) jj hj1 hj2

end HospitalWordRAMBfs

end Papers.arxiv_2601_06737

