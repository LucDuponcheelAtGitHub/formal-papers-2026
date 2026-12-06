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
public import Papers.arxiv_2601_06737.HospitalWordRAMSpec
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform `O(VE)` and `O(n³)` Word-RAM Complexity for Bipartite Matching

Proves history admissibility (`validHistory_hbProg`), amortized `O((min n m + 1) * (n + m + |E|))`
memory-operation complexity (`memoryCost_hbProg_le`), and uniform `Basis.exact` Word-RAM realization
theorems (`exists_hb_bipartiteMatching_wordRAM`, `exists_hb_bipartiteMatching_wordRAM_VE`,
`exists_hb_bipartiteMatching_wordRAM_cubic`) for Algorithm 1 (`main.tex:245-268`).
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.EdmondsKarp
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section HospitalWordRAM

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

private theorem hbOffL_le_mul_local {n m dB : ℕ} {t : Memory.State}
    (hm : HbMatchExcept n m dB t) :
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

private theorem hbGraphInv_of_eq_lt_visP_local {n m dB : ℕ} {G : Fin n × Fin m → Bool}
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
      have := hbOffL_le_mul_local hm (u.1 + 1) u.isLt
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

/-! ### Matching Cardinality Bound `≤ min n m` -/

theorem hbMatchedL_le_min {n m : ℕ} {t : Memory.State} (hm : HbMatchExcept n m m t) :
    hbMatchedL n m t ≤ min n m := by
  refine le_min (hbMatchedL_le n m t) ?_
  rw [hbMatchedL_def]
  rw [HbMatchExcept_def] at hm
  rcases hm with ⟨_, _, _, _, _, hbij⟩
  set s := Finset.univ.filter fun q : Fin n => t.mem (hbMatchLBase n m + q.1) < m
  let f : Fin n → ℕ := fun q => t.mem (hbMatchLBase n m + q.1)
  have hinj : Set.InjOn f s := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ,
      true_and] at hq₁ hq₂
    have h1 := ((hbij q₁.1 q₁.isLt (f q₁) hq₁).mp rfl).1
    have h2 := ((hbij q₂.1 q₂.isLt (f q₁) hq₁).mp heq.symm).1
    exact Fin.ext (h1.symm.trans h2)
  have hsub : s.image f ⊆ Finset.range m := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨q, hq, rfl⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact Finset.mem_range.mpr hq
  calc s.card = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

/-! ### Queue Prefix Frame and History Validity -/

private abbrev HbReady (w n m : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ hbQueueBase n m + n ≤ s.frontier

private theorem validHistory_hbBuildRowInner {w n m u : ℕ} (hw : Fits w (hbWorkspace n m))
    (hu : u < n) :
    ∀ k v cnt (t : Memory.State),
      v + k ≤ m → cnt ≤ u * m + v → HbReady w n m t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate hbBuildRowInner ((n, m), u) k (v, cnt))) := by
  intro k
  induction k with
  | zero =>
    intro v cnt t _ _ _
    rw [iterate]
    exact validHistory_pure w t (v, cnt)
  | succ k ih =>
    intro v cnt t hvk hcnt ht
    have hvm : v < m := by omega
    have hcnt_lt : cnt < n * m := by
      have := hb_mul_add_lt hu hvm
      omega
    have hstep : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (hbBuildRowInner (((n, m), u), (v, cnt)))) := by
      rw [hbBuildRowInner_def]; dsimp only
      refine validHistory_read_bind (by have := ht.2; have := hb_mul_add_lt hu hvm; hb_omega) ?_
      refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => ?_)
      exact validHistory_write_bind (by have := ht.2; hb_omega)
        (hw.of_le (by hb_omega)) (validHistory_pure _ _ _)
    rw [iterate]
    refine validHistory_bind_step hstep ?_
    have hres_eq : ((Memory.spec 0).clientResult t
        (hbBuildRowInner (((n, m), u), (v, cnt)))) =
        (v + 1, if t.mem (3 + u * m + v) = 0 then cnt else cnt + 1) := by
      rw [hbBuildRowInner_def]; dsimp only
      rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_pure]
      · rw [clientResult_bind_write, clientResult_pure]
    rw [hres_eq]
    refine ih (v + 1) _ _ (by omega) ?_ (MonotoneMemInv.pres ht hstep)
    split_ifs <;> omega

private theorem validHistory_hbBuildRowOuter {w n m : ℕ} (hw : Fits w (hbWorkspace n m)) :
    ∀ k u cnt (t : Memory.State),
      u + k ≤ n → cnt ≤ u * m →
      (∀ idx < n * m, t.mem (hbAdjLBase n m + idx) < m) →
      HbReady w n m t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate hbBuildRowOuter (n, m) k (u, cnt))) := by
  intro k
  induction k with
  | zero =>
    intro u cnt t _ _ _ _
    rw [iterate]
    exact validHistory_pure w t (u, cnt)
  | succ k ih =>
    intro u cnt t huk hcnt hadj ht
    have hun : u < n := by omega
    have hcnt_le_nm : cnt ≤ n * m := by
      have := Nat.mul_le_mul_right m hun.le
      omega
    have hstep : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (hbBuildRowOuter ((n, m), (u, cnt)))) := by
      rw [hbBuildRowOuter_def]; dsimp only
      refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
      refine validHistory_write_bind (by have := ht.2; hb_omega)
        (hw.of_le (by hb_omega)) ?_
      set t_w : Memory.State := ⟨Function.update t.mem (hbOffLBase n m + u) cnt, t.frontier⟩
      have htw : HbReady w n m t_w := by
        refine ⟨⟨ht.1.frontier_fits, fun a => ?_⟩, ht.2⟩
        dsimp only [t_w]
        by_cases ha : a = hbOffLBase n m + u
        · rw [ha, Function.update_self]; exact hw.of_le (by hb_omega)
        · rw [Function.update_of_ne ha]; exact ht.1.mem_fits a
      have hin := validHistory_hbBuildRowInner hw hun m 0 cnt t_w
        (Nat.zero_add m).le (by omega) htw
      exact validHistory_bind_step hin (validHistory_pure _ _ _)
    rw [iterate]
    refine validHistory_bind_step hstep ?_
    have hadj_w : ∀ idx < n * m, (Function.update t.mem (hbOffLBase n m + u) cnt)
        (hbAdjLBase n m + idx) < m := fun idx hidx => by
      rw [Function.update_of_ne (by hb_omega)]; exact hadj idx hidx
    have hin_pres := hbBuildRowInner_pres (n := n) (m := m) (u := u) m 0 cnt
      ⟨Function.update t.mem (hbOffLBase n m + u) cnt, t.frontier⟩
      hun (Nat.zero_add m).le (by omega) hadj_w
    dsimp only at hin_pres
    have hres_eq : (Memory.spec 0).clientResult t (hbBuildRowOuter ((n, m), (u, cnt))) =
        (u + 1, ((Memory.spec 0).clientResult
          ⟨Function.update t.mem (hbOffLBase n m + u) cnt, t.frontier⟩
          (iterate hbBuildRowInner ((n, m), u) m (0, cnt))).2) := by
      rw [hbBuildRowOuter_def]; dsimp only
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind, clientResult_pure]
    have hst_eq : (Memory.spec 0).clientState t (hbBuildRowOuter ((n, m), (u, cnt))) =
        (Memory.spec 0).clientState
          ⟨Function.update t.mem (hbOffLBase n m + u) cnt, t.frontier⟩
          (iterate hbBuildRowInner ((n, m), u) m (0, cnt)) := by
      rw [hbBuildRowOuter_def]; dsimp only
      rw [clientState_bind_read, clientState_bind_write, clientState_bind, clientState_pure]
    rw [hres_eq, hst_eq]
    refine ih (u + 1) _ _ (by omega) ?_ hin_pres.2.2.2.1 ?_
    · rw [Nat.add_mul, Nat.one_mul]; have := hin_pres.2.1; omega
    · rw [← hst_eq]; exact MonotoneMemInv.pres ht hstep

private theorem validHistory_hbSeedLoop {w n m phase : ℕ} (hw : Fits w (hbWorkspace n m))
    (hph : phase ≤ n + 1) :
    ∀ k p qTail (t : Memory.State),
      p + k ≤ n → qTail ≤ p → HbReady w n m t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate hbSeedStep ((n, m), phase) k (p, qTail))) := by
  intro k
  induction k with
  | zero =>
    intro p qTail t _ _ _
    rw [iterate]
    exact validHistory_pure w t (p, qTail)
  | succ k ih =>
    intro p qTail t hpk hqp ht
    have hpn : p < n := by omega
    have hqn : qTail < n := by omega
    have hstep : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (hbSeedStep (((n, m), phase), (p, qTail)))) := by
      rw [hbSeedStep_def]; dsimp only
      refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_write_bind (by have := ht.2; hb_omega) (hw.of_le (by hb_omega)) ?_
      refine validHistory_write_bind (by have := ht.2; hb_omega) (hw.of_le (by hb_omega)) ?_
      exact validHistory_write_bind (by have := ht.2; hb_omega)
        (hw.of_le (by hb_omega)) (validHistory_pure _ _ _)
    rw [iterate]
    refine validHistory_bind_step hstep ?_
    have hres_eq : (Memory.spec 0).clientResult t
        (hbSeedStep (((n, m), phase), (p, qTail))) =
        (p + 1, if t.mem (hbMatchLBase n m + p) = m then qTail + 1 else qTail) := by
      rw [hbSeedStep_def]; dsimp only
      rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      · rw [clientResult_pure]
    rw [hres_eq]
    refine ih (p + 1) _ _ (by omega) ?_ (MonotoneMemInv.pres ht hstep)
    split_ifs <;> omega

private theorem hbBfsNbrStep_pres_queue_lt {n m phase p j qTail freeB freeP idx : ℕ}
    {t : Memory.State} (hidx : idx < qTail)
    (hb_lt : t.mem (hbAdjLBase n m + j) < m)
    (hmb_le : t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + j)) ≤ n) :
    let d := (((n, m), phase), p)
    let st := ((j, qTail), (freeB, freeP))
    qTail ≤ ((Memory.spec 0).clientResult t (hbBfsNbrStep (d, st))).1.2 ∧
      ((Memory.spec 0).clientState t (hbBfsNbrStep (d, st))).mem (hbQueueBase n m + idx) =
        t.mem (hbQueueBase n m + idx) ∧
      (∀ a < hbVisPBase n m,
        ((Memory.spec 0).clientState t (hbBfsNbrStep (d, st))).mem a = t.mem a) := by
  dsimp only
  rw [hbBfsNbrStep_def]; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read]
  by_cases hvb : t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) = phase
  · rw [ite_eq_left hvb]
    exact ⟨le_rfl, rfl, fun _ _ => rfl⟩
  · rw [ite_eq_right hvb, clientResult_bind_write, clientState_bind_write,
      clientResult_bind_read, clientState_bind_read]
    by_cases hmb : (Function.update t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) phase)
        (hbMatchRBase n m + t.mem (hbAdjLBase n m + j)) = n
    · rw [ite_eq_left hmb]
      by_cases hfb : freeB = m
      · rw [ite_eq_left hfb, clientResult_pure, clientState_pure]
        exact ⟨le_rfl, Function.update_of_ne (by hb_omega) _ _,
          fun a ha => Function.update_of_ne (by hb_omega) _ _⟩
      · rw [ite_eq_right hfb, clientResult_pure, clientState_pure]
        exact ⟨le_rfl, Function.update_of_ne (by hb_omega) _ _,
          fun a ha => Function.update_of_ne (by hb_omega) _ _⟩
    · rw [ite_eq_right hmb, clientResult_bind_read, clientState_bind_read]
      have hmb_lt : (Function.update t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) phase)
          (hbMatchRBase n m + t.mem (hbAdjLBase n m + j)) < n := by
        rw [Function.update_of_ne (by hb_omega)] at hmb ⊢
        omega
      by_cases hvp : (Function.update t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) phase)
          (hbVisPBase n m + (Function.update t.mem
            (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) phase)
            (hbMatchRBase n m + t.mem (hbAdjLBase n m + j))) = phase
      · rw [ite_eq_left hvp, clientResult_pure, clientState_pure]
        exact ⟨le_rfl, Function.update_of_ne (by hb_omega) _ _,
          fun a ha => Function.update_of_ne (by hb_omega) _ _⟩
      · rw [ite_eq_right hvp, clientResult_bind_write, clientState_bind_write,
          clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
          clientState_bind_write, clientResult_pure, clientState_pure]
        refine ⟨Nat.le_succ _, ?_, fun a ha => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega),
            Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]
        · dsimp only
          rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega),
            Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]

private theorem hbBfsNbrLoop_pres_queue_lt {n m phase p : ℕ} :
    ∀ k j qTail freeB freeP (t : Memory.State) idx,
      j + k ≤ n * m → idx < qTail →
      (∀ idx' < n * m, t.mem (hbAdjLBase n m + idx') < m) →
      (∀ b < m, t.mem (hbMatchRBase n m + b) ≤ n) →
      let prog := iterate hbBfsNbrStep (((n, m), phase), p) k ((j, qTail), (freeB, freeP))
      qTail ≤ ((Memory.spec 0).clientResult t prog).1.2 ∧
        ((Memory.spec 0).clientState t prog).mem (hbQueueBase n m + idx) =
          t.mem (hbQueueBase n m + idx) := by
  intro k
  induction k with
  | zero =>
    intro j qTail freeB freeP t idx _ _ _ _
    dsimp only
    rw [iterate, clientResult_pure, clientState_pure]
    exact ⟨le_rfl, rfl⟩
  | succ k ih =>
    intro j qTail freeB freeP t idx hjk hidx hadj hmr
    dsimp only
    rw [iterate, clientResult_bind, clientState_bind]
    have hb_lt : t.mem (hbAdjLBase n m + j) < m := hadj j (by omega)
    have hmb_le : t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + j)) ≤ n := hmr _ hb_lt
    have hstep := hbBfsNbrStep_pres_queue_lt (n := n) (m := m) (phase := phase) (p := p)
      (j := j) (qTail := qTail) (freeB := freeB) (freeP := freeP) (t := t) hidx hb_lt hmb_le
    dsimp only at hstep
    set res := (Memory.spec 0).clientResult t
      (hbBfsNbrStep ((((n, m), phase), p), ((j, qTail), (freeB, freeP))))
    set t' := (Memory.spec 0).clientState t
      (hbBfsNbrStep ((((n, m), phase), p), ((j, qTail), (freeB, freeP))))
    have hres_fst : res.1.1 = j + 1 := by
      dsimp only [res]
      rw [hbBfsNbrStep_def]; dsimp only
      rw [clientResult_bind_read, clientResult_bind_read]
      by_cases hvb : t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) = phase
      · rw [ite_eq_left hvb, clientResult_pure]
      · rw [ite_eq_right hvb, clientResult_bind_write, clientResult_bind_read]
        by_cases hmb : (Function.update t.mem
            (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) phase)
            (hbMatchRBase n m + t.mem (hbAdjLBase n m + j)) = n
        · rw [ite_eq_left hmb]
          by_cases hfb : freeB = m
          · rw [ite_eq_left hfb, clientResult_pure]
          · rw [ite_eq_right hfb, clientResult_pure]
        · rw [ite_eq_right hmb, clientResult_bind_read]
          by_cases hvp : (Function.update t.mem
              (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) phase)
              (hbVisPBase n m + (Function.update t.mem
                (hbVisBBase n m + t.mem (hbAdjLBase n m + j)) phase)
                (hbMatchRBase n m + t.mem (hbAdjLBase n m + j))) = phase
          · rw [ite_eq_left hvp, clientResult_pure]
          · rw [ite_eq_right hvp, clientResult_bind_write, clientResult_bind_write,
              clientResult_bind_write, clientResult_pure]
    have hadj' : ∀ idx' < n * m, t'.mem (hbAdjLBase n m + idx') < m := fun idx' hidx' => by
      rw [hstep.2.2 _ (by hb_omega)]; exact hadj idx' hidx'
    have hmr' : ∀ b < m, t'.mem (hbMatchRBase n m + b) ≤ n := fun b hb => by
      rw [hstep.2.2 _ (by hb_omega)]; exact hmr b hb
    have htail := ih res.1.1 res.1.2 res.2.1 res.2.2 t' idx (by rw [hres_fst]; omega)
      (hidx.trans_le hstep.1) hadj' hmr'
    dsimp only at htail
    exact ⟨hstep.1.trans htail.1, htail.2.trans hstep.2.1⟩

private theorem hbBfsStep_pres_queue_lt {n m phase : ℕ} {st : (ℕ × ℕ) × (ℕ × ℕ)}
    {t : Memory.State} {idx : ℕ} (hidx : idx < st.1.2)
    (hm : HbMatchExcept n m m t)
    (hp_lt : t.mem (hbQueueBase n m + st.1.1) < n) :
    let t' := (Memory.spec 0).clientState t (hbBfsStep (((n, m), phase), st))
    t'.mem (hbQueueBase n m + idx) = t.mem (hbQueueBase n m + idx) := by
  have hm_c := hm
  rw [HbMatchExcept_def] at hm_c
  have hmono_p : t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)) ≤
      t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) :=
    hm_c.1 _ hp_lt
  have hstop : t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) ≤ n * m := by
    have := hbOffL_le_mul_local hm (t.mem (hbQueueBase n m + st.1.1) + 1) hp_lt
    rwa [show hbOffLBase n m + (t.mem (hbQueueBase n m + st.1.1) + 1) =
      hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1 by omega] at this
  rw [hbBfsStep_def]; dsimp only
  rw [clientState_bind_read, clientState_bind_read, clientState_bind_read, clientState_bind]
  set nbr := (Memory.spec 0).clientResult t
    (iterate hbBfsNbrStep (((n, m), phase), t.mem (hbQueueBase n m + st.1.1))
      (t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) -
        t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)))
      ((t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)), st.1.2), st.2))
  set t1 := (Memory.spec 0).clientState t
    (iterate hbBfsNbrStep (((n, m), phase), t.mem (hbQueueBase n m + st.1.1))
      (t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) -
        t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)))
      ((t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)), st.1.2), st.2))
  have ht1 : t1.mem (hbQueueBase n m + idx) = t.mem (hbQueueBase n m + idx) :=
    (hbBfsNbrLoop_pres_queue_lt _ _ _ _ _ t idx (by omega) hidx hm_c.2.2.1 hm_c.2.2.2.2.1).2
  split_ifs <;> rw [clientState_pure] <;> exact ht1

private theorem validHistory_hbBfsNbrStep {w n m phase p j qTail freeB freeP : ℕ}
    {t : Memory.State} (hw : Fits w (hbWorkspace n m)) (hph : phase ≤ n + 1)
    (ht : HbReady w n m t) (hp : p < n) (hj : j < n * m)
    (hm : HbMatchExcept n m m t) (hqi : HbQueueInv n m phase qTail t) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (hbBfsNbrStep ((((n, m), phase), p),
        ((j, qTail), (freeB, freeP))))) := by
  have hm_c := hm
  rw [HbMatchExcept_def] at hm_c
  have hqi_c := hqi
  rw [HbQueueInv_def] at hqi_c
  have hb_lt : t.mem (hbAdjLBase n m + j) < m := hm_c.2.2.1 j hj
  rw [hbBfsNbrStep_def]; dsimp only
  refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
  refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => ?_)
  refine validHistory_write_bind (by have := ht.2; hb_omega) (hw.of_le (by hb_omega)) ?_
  set b := t.mem (hbAdjLBase n m + j)
  set mb := (Function.update t.mem (hbVisBBase n m + b) phase) (hbMatchRBase n m + b)
  have hmb_le : mb ≤ n := by
    dsimp only [mb]
    rw [Function.update_of_ne (by hb_omega)]
    exact hm_c.2.2.2.2.1 b hb_lt
  refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
  refine validHistory_ite (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun _ => validHistory_pure _ _ _)) (fun hmb_ne => ?_)
  have hmb_ne' : mb ≠ n := hmb_ne
  have hmb_lt : mb < n := by omega
  refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun hvp_ne => ?_)
  have hvp_ne' : t.mem (hbVisPBase n m + mb) ≠ phase := by
    intro heq
    apply hvp_ne
    dsimp only [mb] at heq ⊢
    rw [Function.update_of_ne (by hb_omega)]
    exact heq
  have hqt_lt : qTail < n := by
    rw [hqi_c.2.1]
    set flt := Finset.univ.filter fun q : Fin n => t.mem (hbVisPBase n m + q.1) = phase
    have hlt_card : flt.card < (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h => ?_⟩)
      have hmem : (⟨mb, hmb_lt⟩ : Fin n) ∈ flt := by
        rw [h]; exact Finset.mem_univ _
      simp only [flt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hvp_ne' hmem
    simpa [Fintype.card_fin] using hlt_card
  refine validHistory_write_bind (by have := ht.2; hb_omega) (hw.of_le (by hb_omega)) ?_
  refine validHistory_write_bind (by have := ht.2; hb_omega) (hw.of_le (by hb_omega)) ?_
  exact validHistory_write_bind (by have := ht.2; hb_omega)
    (hw.of_le (by hb_omega)) (validHistory_pure _ _ _)

private theorem validHistory_hbBfsNbrLoop {w n m phase p stop : ℕ}
    (hw : Fits w (hbWorkspace n m)) (hph : phase ≤ n + 1) (hp : p < n) (hstop : stop ≤ n * m) :
    ∀ rem j qTail freeB freeP (t : Memory.State),
      j + rem = stop →
      t.mem (hbOffLBase n m + p) ≤ j →
      t.mem (hbOffLBase n m + p + 1) = stop →
      (∃ idxp < qTail, t.mem (hbQueueBase n m + idxp) = p) →
      freeB ≤ m → (freeP < n ∨ freeB = m) →
      (freeB < m → t.mem (hbVisPBase n m + freeP) = phase) →
      HbMatchExcept n m m t → HbQueueInv n m phase qTail t → HbReady w n m t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (iterate hbBfsNbrStep (((n, m), phase), p) rem ((j, qTail), (freeB, freeP)))) := by
  intro rem
  induction rem with
  | zero =>
    intro j qTail freeB freeP t _ _ _ _ _ _ _ _ _ _
    rw [iterate]
    exact validHistory_pure w t ((j, qTail), (freeB, freeP))
  | succ rem ih =>
    intro j qTail freeB freeP t hsum hge hstop_eq hp_idx hfb hfp hfp_vis hm hqi ht
    have hlt_j : j < t.mem (hbOffLBase n m + p + 1) := by omega
    have hj_nm : j < n * m := by omega
    have hstep := validHistory_hbBfsNbrStep (freeB := freeB) (freeP := freeP)
      hw hph ht hp hj_nm hm hqi
    rw [iterate]
    refine validHistory_bind_step hstep ?_
    have hpres := hbBfsNbrStep_pres_inv (freeB := freeB) (freeP := freeP) hp hp_idx hj_nm
      hge hlt_j hfb hfp hfp_vis hm hqi
    dsimp only at hpres
    rcases hp_idx with ⟨idxp, hidxp_lt, hidxp_eq⟩
    have hm_c := hm
    rw [HbMatchExcept_def] at hm_c
    have hq_lt := hbBfsNbrStep_pres_queue_lt (n := n) (m := m) (phase := phase) (p := p)
      (j := j) (qTail := qTail) (freeB := freeB) (freeP := freeP) (t := t) hidxp_lt
      (hm_c.2.2.1 j hj_nm) (hm_c.2.2.2.2.1 _ (hm_c.2.2.1 j hj_nm))
    dsimp only at hq_lt
    set res := (Memory.spec 0).clientResult t
      (hbBfsNbrStep ((((n, m), phase), p), ((j, qTail), (freeB, freeP))))
    set t' := (Memory.spec 0).clientState t
      (hbBfsNbrStep ((((n, m), phase), p), ((j, qTail), (freeB, freeP))))
    have ht'_ge : t'.mem (hbOffLBase n m + p) ≤ res.1.1 := by
      rw [hpres.1, hpres.2.2.2.2.2.2 _ (by hb_addr)]; omega
    have ht'_stop : t'.mem (hbOffLBase n m + p + 1) = stop := by
      rw [hpres.2.2.2.2.2.2 _ (by hb_addr), hstop_eq]
    have hp_idx' : ∃ idxp < res.1.2, t'.mem (hbQueueBase n m + idxp) = p :=
      ⟨idxp, hidxp_lt.trans_le hq_lt.1, hq_lt.2.1.trans hidxp_eq⟩
    refine ih res.1.1 res.1.2 res.2.1 res.2.2 t' (by rw [hpres.1]; omega) ht'_ge ht'_stop
      hp_idx' hpres.2.1 hpres.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.1 hpres.2.2.2.2.2.1
      (MonotoneMemInv.pres ht hstep)

private theorem validHistory_hbBfsStep {w n m phase : ℕ} (hw : Fits w (hbWorkspace n m))
    (hph : phase ≤ n + 1) {st : (ℕ × ℕ) × (ℕ × ℕ)} {t : Memory.State}
    (ht : HbReady w n m t) (hinv : HbBfsLoopInv n m phase st t) (hlt : st.1.1 < st.1.2) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (hbBfsStep (((n, m), phase), st))) := by
  have hinv_c := hinv
  rw [HbBfsLoopInv_def] at hinv_c
  rcases hinv_c with ⟨_, hfb, hfp, hfp_vis, _, hm, hqi, _, _, _, _, _, _⟩
  have hqi_c := hqi
  rw [HbQueueInv_def] at hqi_c
  have hm_c := hm
  rw [HbMatchExcept_def] at hm_c
  have hp_lt : t.mem (hbQueueBase n m + st.1.1) < n := hqi_c.2.2.1 st.1.1 hlt
  have hstop_le : t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) ≤ n * m := by
    have := hbOffL_le_mul_local hm (t.mem (hbQueueBase n m + st.1.1) + 1) hp_lt
    rwa [show hbOffLBase n m + (t.mem (hbQueueBase n m + st.1.1) + 1) =
      hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1 by omega] at this
  have hmono_p : t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)) ≤
      t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) :=
    hm_c.1 _ hp_lt
  rw [hbBfsStep_def]; dsimp only
  refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
  refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
  refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
  have hloop := validHistory_hbBfsNbrLoop hw hph hp_lt hstop_le
    (t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) -
      t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)))
    (t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)))
    st.1.2 st.2.1 st.2.2 t (by omega) le_rfl rfl ⟨st.1.1, hlt, rfl⟩
    hfb hfp (fun h => hfp_vis h) hm hqi ht
  exact validHistory_bind_step hloop (validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun _ => validHistory_pure _ _ _))

private theorem validHistory_hbBfsWhile {w n m phase : ℕ} (hw : Fits w (hbWorkspace n m))
    (hph : phase ≤ n + 1) :
    ∀ fuel st (t : Memory.State),
      HbBfsLoopInv n m phase st t → HbReady w n m t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (boundedWhile (fun _ st => st.1.1 < st.1.2) hbBfsStep ((n, m), phase) fuel st)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st t _ _
    dsimp only [boundedWhile]
    exact validHistory_pure w t st
  | succ fuel ih =>
    intro st t hinv ht
    dsimp only [boundedWhile]
    split_ifs with hlt
    · have hstep := validHistory_hbBfsStep hw hph ht hinv hlt
      refine validHistory_bind_step hstep ?_
      exact ih _ _ (hbBfsStep_pres_inv hinv hlt).2.1 (MonotoneMemInv.pres ht hstep)
    · exact validHistory_pure w t st

private theorem validHistory_hbAugWhile {w n m phase qTail : ℕ} (hw : Fits w (hbWorkspace n m))
    (origT : Memory.State) :
    ∀ fuel st (t : Memory.State),
      HbAugInv n m phase qTail origT st t → HbReady w n m t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (boundedWhile (fun d st => st.1 < d.1) hbAugStep (n, m) fuel st)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st t _ _
    dsimp only [boundedWhile]
    exact validHistory_pure w t st
  | succ fuel ih =>
    intro st t hinv ht
    dsimp only [boundedWhile]
    split_ifs with hlt
    · have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (hbAugStep ((n, m), st))) := by
        have hinv_c := hinv
        rw [HbAugInv_def] at hinv_c
        have hst2 := (hinv_c.2.2.2.2.1 hlt).1
        rw [hbAugStep_def]; dsimp only
        refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
        refine validHistory_write_bind (by have := ht.2; hb_omega) (hw.of_le (by hb_omega)) ?_
        refine validHistory_write_bind (by have := ht.2; hb_omega) (hw.of_le (by hb_omega)) ?_
        exact validHistory_read_bind (by have := ht.2; hb_omega) (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep ?_
      exact ih _ _ (hbAugStep_pres hinv hlt).1 (MonotoneMemInv.pres ht hstep)
    · exact validHistory_pure w t st

private theorem validHistory_hbPhaseStep {w n m : ℕ} (hw : Fits w (hbWorkspace n m))
    {d_st : ℕ × (ℕ × ℕ)} {t : Memory.State} (hrd : d_st.2.1 < n + 1)
    (hpsi : HbPhaseStateInv n m d_st.2.1 t) (ht : HbReady w n m t) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (hbPhaseStep ((n, m), d_st))) := by
  rw [hbPhaseStep_def]; dsimp only
  refine validHistory_read_bind (by have := ht.2; hb_omega) ?_
  have hseed_vh := validHistory_hbSeedLoop (phase := d_st.2.1 + 1) hw (by omega) n 0 0 t
    (Nat.zero_add n).le (le_refl 0) ht
  refine validHistory_bind_step hseed_vh ?_
  have hseed_inv := hbSeedInit_bfsInv hpsi
  dsimp only at hseed_inv
  have ht_seed : HbReady w n m
      ((Memory.spec 0).clientState t (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0))) :=
    MonotoneMemInv.pres ht hseed_vh
  have hbfs_vh := validHistory_hbBfsWhile hw (by omega) (n + 1)
    ((0, ((Memory.spec 0).clientResult t (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0))).2),
      (m, n)) _ hseed_inv.2.2.1 ht_seed
  refine validHistory_bind_step hbfs_vh ?_
  have hbfs_pres := hbBfsWhile_pres (n + 1)
    ((0, ((Memory.spec 0).clientResult t (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0))).2),
      (m, n))
    ((Memory.spec 0).clientState t (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0)))
    hseed_inv.2.2.1 (by omega)
  dsimp only at hbfs_pres
  have ht_bfs : HbReady w n m _ := MonotoneMemInv.pres ht_seed hbfs_vh
  refine validHistory_ite (fun haug => ?_) (fun _ => validHistory_pure _ _ _)
  have haugi := hbAugInit_inv hbfs_pres.2.1 haug
  have haug_vh := validHistory_hbAugWhile hw _ n _ _ haugi ht_bfs
  exact validHistory_bind_step haug_vh (validHistory_pure _ _ _)

private theorem validHistory_hbPhaseWhile {w n m : ℕ} (hw : Fits w (hbWorkspace n m)) :
    ∀ fuel st (t : Memory.State),
      st.2.1 + fuel ≤ n + 1 →
      HbPhaseStateInv n m st.2.1 t → st.2.2 = hbMatchedL n m t → HbReady w n m t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) fuel st)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st t _ _ _ _
    dsimp only [boundedWhile]
    exact validHistory_pure w t st
  | succ fuel ih =>
    intro st t hle hpsi hcard ht
    dsimp only [boundedWhile]
    split_ifs with hne
    · have hstep := validHistory_hbPhaseStep hw (by omega) hpsi ht
      refine validHistory_bind_step hstep ?_
      have hp := hbPhaseStep_pres hpsi hcard
      dsimp only at hp
      exact ih _ _ (by rw [hp.1]; omega) hp.2.1 hp.2.2.1 (MonotoneMemInv.pres ht hstep)
    · exact validHistory_pure w t st

private theorem validHistory_hbProg {n m w : ℕ} (G : Fin n × Fin m → Bool)
    (hw : Fits w (hbWorkspace n m)) :
    let st := Memory.State.init (encodeBipartiteInput G)
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (hbProg ())) := by
  dsimp only
  set st := Memory.State.init (encodeBipartiteInput G)
  have hfr := hbInit_frontier G
  have hlen : Fits w ((encodeBipartiteInput G).length + 1) := hw.of_le (by
    change st.frontier ≤ hbWorkspace n m; rw [hfr]; hb_omega)
  have hwf : Memory.WellFormed w st :=
    Memory.wellFormed_init (inputFits_encodeBipartiteInput_hb G hw) hlen
  rw [hbProg_def]
  refine validHistory_read_bind (by rw [hfr]; hb_omega) ?_
  refine validHistory_read_bind (by rw [hfr]; hb_omega) ?_
  rw [hbInit_mem_one G, hbInit_mem_two G]
  rw [hbMain_def]; dsimp only
  have halloc : (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (Memory.alloc (hbScratch n m))) :=
    validHistory_alloc (by rw [hfr]; exact hw.of_le (by hb_omega))
  refine validHistory_bind_step halloc ?_
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (hbScratch n m))
  have hs1 : HbReady w n m s1 :=
    ⟨wellFormed_clientState hwf halloc, by
      change hbQueueBase n m + n ≤ st.frontier + hbScratch n m; rw [hfr]; hb_omega⟩
  have hadj1 : ∀ idx < n * m, s1.mem (hbAdjLBase n m + idx) < m := fun idx hidx => by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm => by simp [hm] at hidx
    change (clear st.mem st.frontier (hbScratch n m)) (hbAdjLBase n m + idx) < m
    rw [clear_of_owns ⟨by rw [hfr]; hb_omega, by dsimp only; rw [hfr]; hb_omega⟩]
    exact hm_pos
  have hcsr_vh := validHistory_hbBuildRowOuter hw n 0 0 s1 (Nat.zero_add n).le (Nat.zero_le _)
    hadj1 hs1
  refine validHistory_bind_step hcsr_vh ?_
  set csr := (Memory.spec 0).clientResult s1 (iterate hbBuildRowOuter (n, m) n (0, 0))
  set s2 := (Memory.spec 0).clientState s1 (iterate hbBuildRowOuter (n, m) n (0, 0))
  have hs2 : HbReady w n m s2 := MonotoneMemInv.pres hs1 hcsr_vh
  have hcsr_pres := hbBuildRowOuter_pres (n := n) (m := m) n 0 0 s1
    (Nat.zero_add n).le (Nat.zero_le _) hadj1
    (fun _ h => absurd h (by omega)) (fun h => absurd h (Nat.not_lt_zero _))
  dsimp only at hcsr_pres
  have hwr_vh : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2 (Memory.write (hbOffLBase n m + n) csr.2)) :=
    validHistory_write (by have := hs2.2; hb_omega)
      (hw.of_le (by have := hcsr_pres.2.1; hb_omega))
  refine validHistory_bind_step hwr_vh ?_
  set s3 := (Memory.spec 0).clientState s2 (Memory.write (hbOffLBase n m + n) csr.2)
  have hs3 : HbReady w n m s3 := MonotoneMemInv.pres hs2 hwr_vh
  have hf1 := validHistory_fillRange (base := hbMatchLBase n m) (val := m) (len := n)
    hs3.1 (by have := hs3.2; hb_omega) (hw.of_le (by hb_omega))
  refine validHistory_bind_step hf1 ?_
  set s4 := (Memory.spec 0).clientState s3 (fillRange ((hbMatchLBase n m, m), n))
  have hs4 : HbReady w n m s4 := MonotoneMemInv.pres hs3 hf1
  have hf2 := validHistory_fillRange (base := hbMatchRBase n m) (val := n) (len := m)
    hs4.1 (by have := hs4.2; hb_omega) (hw.of_le (by hb_omega))
  refine validHistory_bind_step hf2 ?_
  set s5 := (Memory.spec 0).clientState s4 (fillRange ((hbMatchRBase n m, n), m))
  have hs5 : HbReady w n m s5 := MonotoneMemInv.pres hs4 hf2
  have hf3 := validHistory_fillRange (base := hbVisPBase n m) (val := 0) (len := n)
    hs5.1 (by have := hs5.2; hb_omega) (fits_zero w)
  refine validHistory_bind_step hf3 ?_
  set s6 := (Memory.spec 0).clientState s5 (fillRange ((hbVisPBase n m, 0), n))
  have hs6 : HbReady w n m s6 := MonotoneMemInv.pres hs5 hf3
  have hf4 := validHistory_fillRange (base := hbPredPBase n m) (val := n) (len := n)
    hs6.1 (by have := hs6.2; hb_omega) (hw.of_le (by hb_omega))
  refine validHistory_bind_step hf4 ?_
  set s7 := (Memory.spec 0).clientState s6 (fillRange ((hbPredPBase n m, n), n))
  have hs7 : HbReady w n m s7 := MonotoneMemInv.pres hs6 hf4
  have hf5 := validHistory_fillRange (base := hbVisBBase n m) (val := 0) (len := m)
    hs7.1 (by have := hs7.2; hb_omega) (fits_zero w)
  refine validHistory_bind_step hf5 ?_
  set s0 := (Memory.spec 0).clientState s7 (fillRange ((hbVisBBase n m, 0), m))
  have hs0 : HbReady w n m s0 := MonotoneMemInv.pres hs7 hf5
  have hinit := hbInit_phaseState (n := n) (m := m) hfr
  dsimp only at hinit
  have hinit_st : (Memory.spec 0).clientState st (do
      let _ ← Memory.alloc (hbScratch n m)
      let csr ← iterate hbBuildRowOuter (n, m) n (0, 0)
      Memory.write (hbOffLBase n m + n) csr.2
      fillRange ((hbMatchLBase n m, m), n)
      fillRange ((hbMatchRBase n m, n), m)
      fillRange ((hbVisPBase n m, 0), n)
      fillRange ((hbPredPBase n m, n), n)
      fillRange ((hbVisBBase n m, 0), m)) = s0 := by
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind]
  rw [hinit_st] at hinit
  have hphase_vh := validHistory_hbPhaseWhile hw (n + 1) (1, (0, 0)) s0
    (Nat.zero_add (n + 1)).le hinit.1 hinit.2.1.symm hs0
  exact validHistory_bind_step hphase_vh (validHistory_pure _ _ _)

/-! ### Amortized `O(VE)` Memory-Operation Cost -/

private theorem memoryCost_hbBuildRowInner_le (n m u v cnt : ℕ) (t : Memory.State) :
    memoryCost (hbBuildRowInner (((n, m), u), (v, cnt))) t ≤ 2 := by
  rw [hbBuildRowInner_def]; dsimp only
  refine memoryCost_read_bind_le fun g _ => ?_
  exact memoryCost_ite_le (by simp) (memoryCost_write_bind_le fun _ _ => by simp)

private theorem memoryCost_hbBuildRowOuter_le (n m u cnt : ℕ) (t : Memory.State) :
    memoryCost (hbBuildRowOuter ((n, m), (u, cnt))) t ≤ 2 * m + 2 := by
  rw [hbBuildRowOuter_def]; dsimp only
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine memoryCost_write_bind_le fun _ s1 => ?_
  refine (memoryCost_bind_le (k₁ := 2 * m) (k₂ := 0) ?_ (fun _ _ => by simp)).trans_eq
    (Nat.add_zero _)
  simpa [Nat.mul_comm] using
    memoryCost_iterate_le_of hbBuildRowInner 2 ((n, m), u)
      (fun a s => memoryCost_hbBuildRowInner_le n m u a.1 a.2 s) m (0, cnt) s1

private theorem memoryCost_hbSeedStep_le (n m phase p qTail : ℕ) (t : Memory.State) :
    memoryCost (hbSeedStep (((n, m), phase), (p, qTail))) t ≤ 4 := by
  rw [hbSeedStep_def]; dsimp only
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine memoryCost_ite_le ?_ (by simp)
  refine memoryCost_write_bind_le fun _ _ => ?_
  refine memoryCost_write_bind_le fun _ _ => ?_
  exact memoryCost_write_bind_le fun _ _ => by simp

private theorem memoryCost_hbBfsNbrStep_le (n m phase p j qTail freeB freeP : ℕ)
    (t : Memory.State) :
    memoryCost (hbBfsNbrStep ((((n, m), phase), p), ((j, qTail), (freeB, freeP)))) t ≤ 8 := by
  rw [hbBfsNbrStep_def]; dsimp only
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine memoryCost_ite_le (by simp) ?_
  refine memoryCost_write_bind_le fun _ _ => ?_
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine memoryCost_ite_le (memoryCost_ite_le (by simp) (by simp)) ?_
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine memoryCost_ite_le (by simp) ?_
  refine memoryCost_write_bind_le fun _ _ => ?_
  refine memoryCost_write_bind_le fun _ _ => ?_
  exact memoryCost_write_bind_le fun _ _ => by simp

private theorem memoryCost_hbBfsStep_le (n m phase : ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ))
    (t : Memory.State) :
    let p := t.mem (hbQueueBase n m + st.1.1)
    memoryCost (hbBfsStep (((n, m), phase), st)) t ≤
      3 + 8 * (t.mem (hbOffLBase n m + p + 1) - t.mem (hbOffLBase n m + p)) := by
  rw [hbBfsStep_def]; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  have hinner : memoryCost
      (iterate hbBfsNbrStep (((n, m), phase), t.mem (hbQueueBase n m + st.1.1))
        (t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) -
          t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)))
        ((t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1)), st.1.2), (st.2.1, st.2.2)) >>=
      fun nbr => if nbr.2.1 < m then pure ((nbr.1.2, nbr.1.2), nbr.2)
        else pure ((st.1.1 + 1, nbr.1.2), nbr.2)) t ≤
      8 * (t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1) + 1) -
        t.mem (hbOffLBase n m + t.mem (hbQueueBase n m + st.1.1))) := by
    refine (memoryCost_bind_le (k₁ := 8 * _) (k₂ := 0) ?_ (fun _ _ => by
      rw [memoryCost_ite]; split_ifs <;> simp)).trans_eq (Nat.add_zero _)
    exact memoryCost_iterate_le_of hbBfsNbrStep 8
      (((n, m), phase), t.mem (hbQueueBase n m + st.1.1))
      (fun a s => memoryCost_hbBfsNbrStep_le n m phase _ a.1.1 a.1.2 a.2.1 a.2.2 s) _ _ t
  omega

/-- Remaining unpopped left-vertex degree sum used as potential for `O(V + E)` BFS work. -/
private def hbRemDegSum {n : ℕ} (m : ℕ) (G : Fin n × Fin m → Bool) (qHead : ℕ)
    (t : Memory.State) : ℕ :=
  ∑ p : Fin n, if (∃ idx < qHead, t.mem (hbQueueBase n m + idx) = p.1) then 0 else hbDegL G p

private theorem hbRemDegSum_zero {n m : ℕ} (G : Fin n × Fin m → Bool) (t : Memory.State) :
    hbRemDegSum m G 0 t = hbEdgeCard G := by
  simp only [hbRemDegSum, Nat.not_lt_zero, false_and, exists_false, ↓reduceIte]
  exact sum_hbDegL_eq_hbEdgeCard G

private theorem memoryCost_hbBfsWhile_le {n m phase : ℕ} (G : Fin n × Fin m → Bool) :
    ∀ fuel st (t : Memory.State),
      HbBfsLoopInv n m phase st t → HbGraphMatchingInv G t →
      memoryCost (boundedWhile (fun _ st => st.1.1 < st.1.2) hbBfsStep ((n, m), phase) fuel st)
        t ≤ 3 * (n - st.1.1) + 8 * hbRemDegSum m G st.1.1 t := by
  intro fuel
  induction fuel with
  | zero =>
    intro st t _ _
    dsimp only [boundedWhile]
    simp
  | succ fuel ih =>
    intro st t hinv hg
    dsimp only [boundedWhile]
    split_ifs with hlt
    · rw [memoryCost_bind']
      set res := (Memory.spec 0).clientResult t (hbBfsStep (((n, m), phase), st))
      set t' := (Memory.spec 0).clientState t (hbBfsStep (((n, m), phase), st))
      have hstep := hbBfsStep_pres_inv hinv hlt
      dsimp only at hstep
      rcases hstep with ⟨hqt_le, hinv', hpres, _⟩
      have hg' : HbGraphMatchingInv G t' :=
        hbGraphInv_of_eq_lt_visP_local hinv.2.2.2.2.2.1 hg hpres
      have hih := ih res t' hinv' hg'
      have hinv_c := hinv
      rw [HbBfsLoopInv_def] at hinv_c
      have hqi_c := hinv_c.2.2.2.2.2.2.1
      rw [HbQueueInv_def] at hqi_c
      set p := t.mem (hbQueueBase n m + st.1.1)
      have hp_lt : p < n := hqi_c.2.2.1 st.1.1 hlt
      let pFin : Fin n := ⟨p, hp_lt⟩
      have hcost_step := memoryCost_hbBfsStep_le n m phase st t
      dsimp only at hcost_step
      have hdeg_p : t.mem (hbOffLBase n m + p + 1) - t.mem (hbOffLBase n m + p) =
          hbDegL G pFin := hg.1 pFin
      rw [hdeg_p] at hcost_step
      have hfst_gt : st.1.1 < res.1.1 := hbBfsStep_fst_gt hqt_le hlt
      have hres_le_n : res.1.1 ≤ n := by
        have hinv'_c := hinv'
        rw [HbBfsLoopInv_def] at hinv'_c
        have hqi'_c := hinv'_c.2.2.2.2.2.2.1
        rw [HbQueueInv_def] at hqi'_c
        exact hinv'_c.1.trans hqi'_c.1
      have hnot_pop : ¬ (∃ idx < st.1.1, t.mem (hbQueueBase n m + idx) = pFin.1) := by
        rintro ⟨idx, hidx1, hidx2⟩
        have heq := hqi_c.2.2.2.1 idx (hidx1.trans hlt) st.1.1 hlt hidx2
        omega
      have hpop_t' : t'.mem (hbQueueBase n m + st.1.1) = pFin.1 :=
        hbBfsStep_pres_queue_lt (n := n) (m := m) (phase := phase) (st := st) (t := t)
          hlt hinv_c.2.2.2.2.2.1 hp_lt
      have hsum_drop : hbRemDegSum m G res.1.1 t' + hbDegL G pFin ≤ hbRemDegSum m G st.1.1 t := by
        have hsplit1 : hbRemDegSum m G res.1.1 t' =
            (if (∃ idx < res.1.1, t'.mem (hbQueueBase n m + idx) = pFin.1) then 0
              else hbDegL G pFin) +
            ∑ q ∈ Finset.univ.erase pFin,
              (if (∃ idx < res.1.1, t'.mem (hbQueueBase n m + idx) = q.1) then 0
                else hbDegL G q) := by
          rw [hbRemDegSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pFin)]
        have hsplit2 : hbRemDegSum m G st.1.1 t =
            (if (∃ idx < st.1.1, t.mem (hbQueueBase n m + idx) = pFin.1) then 0
              else hbDegL G pFin) +
            ∑ q ∈ Finset.univ.erase pFin,
              (if (∃ idx < st.1.1, t.mem (hbQueueBase n m + idx) = q.1) then 0
                else hbDegL G q) := by
          rw [hbRemDegSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pFin)]
        rw [hsplit1, hsplit2, ite_eq_left (⟨st.1.1, hfst_gt, hpop_t'⟩ :
          ∃ idx < res.1.1, t'.mem (hbQueueBase n m + idx) = pFin.1), ite_eq_right hnot_pop,
          Nat.zero_add]
        have hrest : ∑ q ∈ Finset.univ.erase pFin,
            (if (∃ idx < res.1.1, t'.mem (hbQueueBase n m + idx) = q.1) then 0
              else hbDegL G q) ≤
            ∑ q ∈ Finset.univ.erase pFin,
              (if (∃ idx < st.1.1, t.mem (hbQueueBase n m + idx) = q.1) then 0
                else hbDegL G q) := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hq : ∃ idx < st.1.1, t.mem (hbQueueBase n m + idx) = q.1
          · rcases hq with ⟨idx, hidx1, hidx2⟩
            have hq_t' : ∃ idx < res.1.1, t'.mem (hbQueueBase n m + idx) = q.1 := by
              refine ⟨idx, hidx1.trans hfst_gt, ?_⟩
              rw [hbBfsStep_pres_queue_lt (n := n) (m := m) (phase := phase) (st := st) (t := t)
                (hidx1.trans hlt) hinv_c.2.2.2.2.2.1 hp_lt, hidx2]
            rw [ite_eq_left hq_t', ite_eq_left ⟨idx, hidx1, hidx2⟩]
          · rw [ite_eq_right hq]
            split_ifs
            · exact Nat.zero_le _
            · exact le_rfl
        omega
      calc memoryCost (hbBfsStep (((n, m), phase), st)) t +
            memoryCost (boundedWhile (fun _ st => st.1.1 < st.1.2) hbBfsStep
              ((n, m), phase) fuel res) t'
          ≤ (3 + 8 * hbDegL G pFin) + (3 * (n - res.1.1) + 8 * hbRemDegSum m G res.1.1 t') :=
            Nat.add_le_add hcost_step hih
        _ = 3 * (1 + (n - res.1.1)) + 8 * (hbRemDegSum m G res.1.1 t' + hbDegL G pFin) := by ring
        _ ≤ 3 * (n - st.1.1) + 8 * hbRemDegSum m G st.1.1 t := by
            have h1 : 1 + (n - res.1.1) ≤ n - st.1.1 := by
              linarith only [hfst_gt, hres_le_n, Nat.sub_add_cancel hres_le_n,
                Nat.sub_add_cancel (hfst_gt.le.trans hres_le_n)]
            exact Nat.add_le_add (Nat.mul_le_mul_left 3 h1) (Nat.mul_le_mul_left 8 hsum_drop)
    · simp

private theorem memoryCost_hbAugStep_le (n m : ℕ) (st : ℕ × ℕ) (t : Memory.State) :
    memoryCost (hbAugStep ((n, m), st)) t ≤ 4 := by
  rw [hbAugStep_def]; dsimp only
  refine memoryCost_read_bind_le fun _ _ => ?_
  refine memoryCost_write_bind_le fun _ _ => ?_
  refine memoryCost_write_bind_le fun _ _ => ?_
  exact memoryCost_read_bind_le fun _ _ => by simp

private theorem memoryCost_hbAugWhile_le (n m : ℕ) :
    ∀ fuel st (t : Memory.State),
      memoryCost (boundedWhile (fun d st => st.1 < d.1) hbAugStep (n, m) fuel st) t ≤ 4 * fuel := by
  intro fuel
  induction fuel with
  | zero => intro st t; dsimp only [boundedWhile]; simp
  | succ fuel ih =>
    intro st t
    dsimp only [boundedWhile]
    split_ifs
    · rw [memoryCost_bind']
      have h1 := memoryCost_hbAugStep_le n m st t
      have h2 := ih ((Memory.spec 0).clientResult t (hbAugStep ((n, m), st)))
        ((Memory.spec 0).clientState t (hbAugStep ((n, m), st)))
      omega
    · simp

private theorem memoryCost_hbPhaseStep_le {n m : ℕ} (G : Fin n × Fin m → Bool)
    {d_st : ℕ × (ℕ × ℕ)} {t : Memory.State}
    (hpsi : HbPhaseStateInv n m d_st.2.1 t) (hg : HbGraphMatchingInv G t) :
    memoryCost (hbPhaseStep ((n, m), d_st)) t ≤ 11 * n + 8 * hbEdgeCard G + 1 := by
  rw [hbPhaseStep_def]; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientState_read]
  rw [memoryCost_bind']
  have hc_seed : memoryCost (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0)) t ≤ 4 * n :=
    memoryCost_iterate_le_of hbSeedStep 4 ((n, m), d_st.2.1 + 1)
      (fun a s => memoryCost_hbSeedStep_le n m (d_st.2.1 + 1) a.1 a.2 s) n (0, 0) t
  have hseed := hbSeedInit_bfsInv hpsi
  dsimp only at hseed
  set seedRes := (Memory.spec 0).clientResult t
    (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0))
  set seedT := (Memory.spec 0).clientState t
    (iterate hbSeedStep ((n, m), d_st.2.1 + 1) n (0, 0))
  have hg_seed : HbGraphMatchingInv G seedT :=
    hbGraphInv_of_eq_lt_visP_local hpsi.1 hg hseed.2.2.2.2
  rw [memoryCost_bind']
  have hc_bfs := memoryCost_hbBfsWhile_le G (n + 1) ((0, seedRes.2), (m, n)) seedT
    hseed.2.2.1 hg_seed
  rw [hbRemDegSum_zero, Nat.sub_zero] at hc_bfs
  have hc_tail : memoryCost
      (if ((Memory.spec 0).clientResult seedT (boundedWhile (fun _ st => st.1.1 < st.1.2)
          hbBfsStep ((n, m), d_st.2.1 + 1) (n + 1) ((0, seedRes.2), (m, n)))).2.1 < m then
        boundedWhile (fun d st => st.1 < d.1) hbAugStep (n, m) n
          (((Memory.spec 0).clientResult seedT (boundedWhile (fun _ st => st.1.1 < st.1.2)
            hbBfsStep ((n, m), d_st.2.1 + 1) (n + 1) ((0, seedRes.2), (m, n)))).2.2,
           ((Memory.spec 0).clientResult seedT (boundedWhile (fun _ st => st.1.1 < st.1.2)
            hbBfsStep ((n, m), d_st.2.1 + 1) (n + 1) ((0, seedRes.2), (m, n)))).2.1) >>=
          fun _ => pure (1, (d_st.2.1 + 1, d_st.2.2 + 1))
      else pure (0, (d_st.2.1 + 1, d_st.2.2)))
      ((Memory.spec 0).clientState seedT (boundedWhile (fun _ st => st.1.1 < st.1.2)
        hbBfsStep ((n, m), d_st.2.1 + 1) (n + 1) ((0, seedRes.2), (m, n)))) ≤ 4 * n := by
    rw [memoryCost_ite]
    split_ifs
    · refine (memoryCost_bind_le (k₁ := 4 * n) (k₂ := 0)
        (memoryCost_hbAugWhile_le n m n _ _) (fun _ _ => by simp)).trans_eq (Nat.add_zero _)
    · simp
  omega

private theorem memoryCost_hbPhaseWhile_le {n m : ℕ} (G : Fin n × Fin m → Bool) :
    ∀ fuel st (t : Memory.State),
      HbPhaseStateInv n m st.2.1 t → st.2.2 = hbMatchedL n m t → HbGraphMatchingInv G t →
      memoryCost (boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) fuel st) t ≤
        (if st.1 = 0 then 0 else min n m + 1 - st.2.2) * (11 * n + 8 * hbEdgeCard G + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st t _ _ _
    dsimp only [boundedWhile]
    simp
  | succ fuel ih =>
    intro st t hpsi hcard hg
    dsimp only [boundedWhile]
    by_cases hne : st.1 ≠ 0
    · rw [ite_eq_left hne, memoryCost_bind']
      have hst_le : st.2.2 ≤ min n m := hcard ▸ hbMatchedL_le_min hpsi.1
      have hc_step := memoryCost_hbPhaseStep_le G (d_st := st) hpsi hg
      have hp := hbPhaseStep_pres hpsi hcard
      have hg_p := hbPhaseStep_pres_graph hpsi hcard hg
      dsimp only at hp hg_p
      rcases hp with ⟨_, hpsi', hcard', hcase, _⟩
      have hih := ih _ _ hpsi' hcard' hg_p.1
      rw [ite_eq_right hne]
      rcases hcase with h0 | ⟨h1, hinc, _, _⟩
      · rw [ite_eq_left h0, Nat.zero_mul] at hih
        have h1le : 1 ≤ min n m + 1 - st.2.2 := by omega
        calc memoryCost (hbPhaseStep ((n, m), st)) t + memoryCost _ _
            ≤ (11 * n + 8 * hbEdgeCard G + 1) + 0 := Nat.add_le_add hc_step hih
          _ = 1 * (11 * n + 8 * hbEdgeCard G + 1) := by ring
          _ ≤ (min n m + 1 - st.2.2) * (11 * n + 8 * hbEdgeCard G + 1) :=
              Nat.mul_le_mul_right _ h1le
      · rw [ite_eq_right (by omega : ¬((Memory.spec 0).clientResult t
            (hbPhaseStep ((n, m), st))).1 = 0), hinc] at hih
        have hsplit : min n m + 1 - st.2.2 = 1 + (min n m + 1 - (st.2.2 + 1)) := by omega
        calc memoryCost (hbPhaseStep ((n, m), st)) t + memoryCost _ _
            ≤ (11 * n + 8 * hbEdgeCard G + 1) +
                (min n m + 1 - (st.2.2 + 1)) * (11 * n + 8 * hbEdgeCard G + 1) :=
              Nat.add_le_add hc_step hih
          _ = (1 + (min n m + 1 - (st.2.2 + 1))) * (11 * n + 8 * hbEdgeCard G + 1) := by ring
          _ = (min n m + 1 - st.2.2) * (11 * n + 8 * hbEdgeCard G + 1) := by rw [← hsplit]
    · have h0 : st.1 = 0 := by omega
      rw [ite_eq_right hne, ite_eq_left h0]
      simp

theorem memoryCost_hbProg_le {n m : ℕ} (G : Fin n × Fin m → Bool) :
    let st := Memory.State.init (encodeBipartiteInput G)
    memoryCost (hbProg ()) st ≤ 22 * ((min n m + 1) * (n + m + hbEdgeCard G + 1) + n * m) := by
  dsimp only
  set st := Memory.State.init (encodeBipartiteInput G)
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (hbScratch n m))
  set csr := (Memory.spec 0).clientResult s1 (iterate hbBuildRowOuter (n, m) n (0, 0))
  set s2 := (Memory.spec 0).clientState s1 (iterate hbBuildRowOuter (n, m) n (0, 0))
  set s3 := (Memory.spec 0).clientState s2 (Memory.write (hbOffLBase n m + n) csr.2)
  set s4 := (Memory.spec 0).clientState s3 (fillRange ((hbMatchLBase n m, m), n))
  set s5 := (Memory.spec 0).clientState s4 (fillRange ((hbMatchRBase n m, n), m))
  set s6 := (Memory.spec 0).clientState s5 (fillRange ((hbVisPBase n m, 0), n))
  set s7 := (Memory.spec 0).clientState s6 (fillRange ((hbPredPBase n m, n), n))
  set s0 := (Memory.spec 0).clientState s7 (fillRange ((hbVisBBase n m, 0), m))
  rw [hbProg_def]
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hbInit_mem_one G]
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hbInit_mem_two G]
  rw [hbMain_def]; dsimp only
  rw [memoryCost_bind', memoryCost_alloc]
  rw [memoryCost_bind']
  have hc_csr : memoryCost (iterate hbBuildRowOuter (n, m) n (0, 0)) s1 ≤ (2 * m + 2) * n :=
    memoryCost_iterate_le_of hbBuildRowOuter (2 * m + 2) (n, m)
      (fun a s => memoryCost_hbBuildRowOuter_le n m a.1 a.2 s) n (0, 0) s1
  rw [memoryCost_bind', memoryCost_write]
  rw [memoryCost_bind']
  have hc_f1 := memoryCost_fillRange_le (hbMatchLBase n m) m n s3
  rw [memoryCost_bind']
  have hc_f2 := memoryCost_fillRange_le (hbMatchRBase n m) n m s4
  rw [memoryCost_bind']
  have hc_f3 := memoryCost_fillRange_le (hbVisPBase n m) 0 n s5
  rw [memoryCost_bind']
  have hc_f4 := memoryCost_fillRange_le (hbPredPBase n m) n n s6
  rw [memoryCost_bind']
  have hc_f5 := memoryCost_fillRange_le (hbVisBBase n m) 0 m s7
  rw [memoryCost_bind']
  have hinit := hbInit_graphSpec G
  dsimp only at hinit
  have hs0_eq : (Memory.spec 0).clientState st (do
      let _ ← Memory.alloc (hbScratch n m)
      let csr ← iterate hbBuildRowOuter (n, m) n (0, 0)
      Memory.write (hbOffLBase n m + n) csr.2
      fillRange ((hbMatchLBase n m, m), n)
      fillRange ((hbMatchRBase n m, n), m)
      fillRange ((hbVisPBase n m, 0), n)
      fillRange ((hbPredPBase n m, n), n)
      fillRange ((hbVisBBase n m, 0), m)) = s0 := by
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind]
  rw [hs0_eq] at hinit
  have hc_phases := memoryCost_hbPhaseWhile_le G (n + 1) (1, (0, 0)) s0
    hinit.1 hinit.2.1.symm hinit.2.2.1
  rw [ite_eq_right (by omega : ¬(1 = 0)), Nat.sub_zero] at hc_phases
  set s8 := (Memory.spec 0).clientState s0
    (boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) (n + 1) (1, (0, 0)))
  set r8 := ((Memory.spec 0).clientResult s0
    (boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) (n + 1) (1, (0, 0)))).2.2
  have hc_pure : memoryCost (pure r8 : Memory.Prog ℕ) s8 = 0 := by simp
  have hinit_le : 2 + (hbScratch n m + 1) + (2 * m + 2) * n + 1 + (n + m + n + n + m) ≤
      10 * (n + m + hbEdgeCard G + 1) + 3 * (n * m) := by
    rw [hbScratch_def]
    have hmn : m * n = n * m := Nat.mul_comm m n
    nlinarith
  have hphase_bound : (min n m + 1) * (11 * n + 8 * hbEdgeCard G + 1) ≤
      11 * ((min n m + 1) * (n + m + hbEdgeCard G + 1)) := by
    have h1 : 11 * n + 8 * hbEdgeCard G + 1 ≤ 11 * (n + m + hbEdgeCard G + 1) := by omega
    calc (min n m + 1) * (11 * n + 8 * hbEdgeCard G + 1)
        ≤ (min n m + 1) * (11 * (n + m + hbEdgeCard G + 1)) := Nat.mul_le_mul_left _ h1
      _ = 11 * ((min n m + 1) * (n + m + hbEdgeCard G + 1)) := by ring
  have h10_le : 10 * (n + m + hbEdgeCard G + 1) ≤
      10 * ((min n m + 1) * (n + m + hbEdgeCard G + 1)) := by
    exact Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  change 1 + (1 + (hbScratch n m + 1 + (memoryCost (iterate hbBuildRowOuter (n, m) n (0, 0)) s1 +
    (1 + (memoryCost (fillRange ((hbMatchLBase n m, m), n)) s3 +
    (memoryCost (fillRange ((hbMatchRBase n m, n), m)) s4 +
    (memoryCost (fillRange ((hbVisPBase n m, 0), n)) s5 +
    (memoryCost (fillRange ((hbPredPBase n m, n), n)) s6 +
    (memoryCost (fillRange ((hbVisBBase n m, 0), m)) s7 +
    (memoryCost (boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) (n + 1) (1, (0, 0))) s0 +
    memoryCost (pure r8 : Memory.Prog ℕ) s8)))))))))) ≤ _
  omega

/-! ### Uniform `O(VE)` and `O(n³)` Word-RAM Realizations -/

/-- **Uniform `O((min n m + 1) * (n + m + |E(G)| + 1) + n * m)` Word-RAM bipartite matching**
(`main.tex:245-268`): one uniform flat `Basis.exact` program solves maximum bipartite matching
on `encodeBipartiteInput G` using CSR + single-pass BFS phases in true `O(VE)` time. -/
theorem exists_hb_bipartiteMatching_wordRAM :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n m w : ℕ} (G : Fin n × Fin m → Bool),
        Fits w (ekBound (2 + (n + m)) 1) →
        ∃ (y : Data R) (steps res : ℕ) (M : Finset (Fin n × Fin m))
          (cov : VertexCover (Fin n) (Fin m)),
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * ((min n m + 1) * (n + m + hbEdgeCard G + 1) + n * m) ∧
          IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ res = M.card := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    hbProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 23 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n m w G hwB
  have hw : Fits w (hbWorkspace n m) := hwB.of_le (hbWorkspace_le_ekBound n m)
  set st := Memory.State.init (encodeBipartiteInput G)
  have hfr := hbInit_frontier G
  have hlen : Fits w ((encodeBipartiteInput G).length + 1) := hw.of_le (by
    change st.frontier ≤ hbWorkspace n m; rw [hfr]; hb_omega)
  have hvh := validHistory_hbProg G hw
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeBipartiteInput G) (fun j => Fin.elim0 j) (Nat.zero_le _) hlen
      (inputFits_encodeBipartiteInput_hb G hw) ⟨by
        rw [hbInit_mem_one G, hbInit_mem_two G]; exact hw,
        by rw [hbInit_mem_one G, hbInit_mem_two G]; exact hfr⟩
      hvh
  rw [clientState_width w (hbProg ())] at hmem
  rw [clientResult_width w (hbProg ())] at hhalt
  have hst_eq : (Memory.spec 0).clientState st (hbProg ()) =
      (Memory.spec 0).clientState st (hbMain (n, m)) := by
    rw [hbProg_def]; dsimp only
    rw [clientState_bind_read, clientState_bind_read, hbInit_mem_one G, hbInit_mem_two G]
  have hres_eq : (Memory.spec 0).clientResult st (hbProg ()) =
      (Memory.spec 0).clientResult st (hbMain (n, m)) := by
    rw [hbProg_def]
    rw [clientResult_bind_read, clientResult_bind_read, hbInit_mem_one G, hbInit_mem_two G]
  obtain ⟨M, cov, _, hM, hC, hMC, hres, _⟩ := hbMain_spec G
  have hmc := memoryCost_hbProg_le G
  dsimp only at hmc
  have h1p' : 1 ≤ (min n m + 1) * (n + m + hbEdgeCard G + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h1p : 1 ≤ (min n m + 1) * (n + m + hbEdgeCard G + 1) + n * m := by omega
  have hst_mc : memoryCost (hbProg ()) st ≤
      22 * ((min n m + 1) * (n + m + hbEdgeCard G + 1) + n * m) := hmc
  refine ⟨y, steps, _, M, cov, hruns, hhalt, ?_, hM, hC, hMC, hres_eq.trans hres⟩
  calc steps + 1
      ≤ C₀ * (memoryCost (hbProg ()) st + 0 + 1) + 1 := hbound
    _ ≤ C₀ * (22 * ((min n m + 1) * (n + m + hbEdgeCard G + 1) + n * m) + 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
    _ ≤ (23 * C₀ + 2) * ((min n m + 1) * (n + m + hbEdgeCard G + 1) + n * m) := by nlinarith

/-- **Uniform `O(VE) = O((min n m + 1) * (n + m + n * m + 1))` Word-RAM bipartite matching**
(`main.tex:267`): specializes `exists_hb_bipartiteMatching_wordRAM` using `hbEdgeCard G ≤ n * m`. -/
theorem exists_hb_bipartiteMatching_wordRAM_VE :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n m w : ℕ} (G : Fin n × Fin m → Bool),
        Fits w (ekBound (2 + (n + m)) 1) →
        ∃ (y : Data R) (steps res : ℕ) (M : Finset (Fin n × Fin m))
          (cov : VertexCover (Fin n) (Fin m)),
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * ((min n m + 1) * (n + m + n * m + 1)) ∧
          IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ res = M.card := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_hb_bipartiteMatching_wordRAM
  refine ⟨R, 2 * C, pc, by omega, prog, fun {n m w} G hw => ?_⟩
  obtain ⟨y, steps, res, M, cov, hruns, hhalt, hsteps, hM, hCmin, hMC, hres⟩ := hprog G hw
  refine ⟨y, steps, res, M, cov, hruns, hhalt, ?_, hM, hCmin, hMC, hres⟩
  have he := hbEdgeCard_le G
  have h1 : (min n m + 1) * (n + m + hbEdgeCard G + 1) ≤
      (min n m + 1) * (n + m + n * m + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : n * m ≤ (min n m + 1) * (n + m + n * m + 1) := by
    calc n * m ≤ n + m + n * m + 1 := by omega
      _ ≤ (min n m + 1) * (n + m + n * m + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  nlinarith

/-- **Cubic specialization `O((n + 1) ^ 3)` on balanced instances `|P| = |B| = n`**
(`main.tex:267`). -/
theorem exists_hb_bipartiteMatching_wordRAM_cubic :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : Fin n × Fin n → Bool),
        Fits w (ekBound (2 + (n + n)) 1) →
        ∃ (y : Data R) (steps res : ℕ) (M : Finset (Fin n × Fin n))
          (cov : VertexCover (Fin n) (Fin n)),
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 3 ∧
          IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ res = M.card := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_hb_bipartiteMatching_wordRAM_VE
  refine ⟨R, C, pc, hC, prog, fun {n w} G hw => ?_⟩
  obtain ⟨y, steps, res, M, cov, hruns, hhalt, hsteps, hM, hCmin, hMC, hres⟩ := hprog G hw
  refine ⟨y, steps, res, M, cov, hruns, hhalt, ?_, hM, hCmin, hMC, hres⟩
  have heq : (min n n + 1) * (n + n + n * n + 1) = (n + 1) ^ 3 := by
    simp only [min_self]
    ring
  rwa [heq] at hsteps

end HospitalWordRAM

end Papers.arxiv_2601_06737
