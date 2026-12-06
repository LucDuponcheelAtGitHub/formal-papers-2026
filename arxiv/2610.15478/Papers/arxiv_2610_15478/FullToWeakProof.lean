module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2610_15478.FullToWeak
public import Papers.arxiv_2610_15478.FullToWeakLift
public import Papers.arxiv_2610_15478.InterReducibility
public import Papers.arxiv_2610_15478.TimedAutomata
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Correctness of the Full-to-Weak ET-Opacity Reduction (Proposition 1)

This module completes Proposition 1 (`prop:weak-full`, `ET-opacity.tex:1202-1284`):

* `project_run_fullToWeak` — projects any accepting run `ρ'` of `fullToWeakTARaw A` back to a run
  `ρ` of `A` matching its branch privacy, duration shift, and `unscaleStrategy` compatibility.
* `fullToWeakTARaw_durations_under` and `fullToWeakTARaw_durations` — exact duration-set identities
  for `fullToWeakTARaw A`.
* `polyTimeReducible_controlledFull_controlledWeak` — controlled full ET-opacity reduces in
  polynomial time to controlled weak ET-opacity.
* `polyTimeReducible_full_weak` — uncontrolled full ET-opacity reduces in polynomial time to
  uncontrolled weak ET-opacity.
-/

open scoped NNReal BigOperators
open Cslib.Complexity

public section

namespace Papers.arxiv_2610_15478

/-! ### Projecting runs from `fullToWeakTARaw A` back to `A` -/

/-- Branch-level prefix projection for configurations `1 ≤ k ≤ ρ'.len` staying inside blocks
`0..5` (`loc < 6 * L`). -/
private theorem project_prefix_fullToWeak {A : ConcreteTA} (hw : A.WellFormed)
    (ρ' : Run ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw))) :
    ∀ (k : ℕ) (hk : k ≤ ρ'.len),
      1 ≤ k →
      (∀ m (hm : m ≤ k), 1 ≤ m → (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans hk)⟩).loc.val <
        6 * A.numLocs) →
      let q := (ρ'.configs ⟨k, Nat.lt_succ_of_le hk⟩).loc.val
      let v := (ρ'.configs ⟨k, Nat.lt_succ_of_le hk⟩).val
      let xClk := ftwXClk A
      let zClk := ftwZClk A
      (∃ r : ℕ, ρ'.timeAt ⟨k, Nat.lt_succ_of_le hk⟩ = ((2 * r : ℕ) : ℝ≥0) + v xClk) ∧
      v xClk ≤ 2 ∧
      (v zClk = 0 → 1 ≤ v xClk ∧ v xClk < 2) ∧
      ∃ (ρ : OpenRun (A.toTA hw)) (lastReset : Fin A.numClocks → ℝ≥0),
        (ρ.configs (Fin.last ρ.len)).loc.val = q % A.numLocs ∧
        (∀ j : Fin ρ.len, (ρ.configs j.castSucc).loc ∉ (A.toTA hw).final) ∧
        timeSlice ρ.duration ≤ ρ'.timeAt ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        (v zClk = 0 → timeSlice ρ.duration = ρ'.timeAt ⟨k, Nat.lt_succ_of_le hk⟩) ∧
        (∀ c : Fin A.numClocks, lastReset c ≤ ρ.duration ∧
          (ρ.configs (Fin.last ρ.len)).val c = ρ.duration - lastReset c ∧
          v (ftwEmbedClk A c) =
            ρ'.timeAt ⟨k, Nat.lt_succ_of_le hk⟩ - timeSlice (lastReset c)) ∧
        (q / A.numLocs = 1 ∨ q / A.numLocs = 4 → ρ.isPrivate) ∧
        (q / A.numLocs = 2 ∨ q / A.numLocs = 5 → ¬ρ.isPrivate) ∧
        ((∃ (m : ℕ) (hm : m ≤ k),
            (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans hk)⟩).loc ∈
              ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)).priv) ↔
          q / A.numLocs < 3) ∧
        (∀ (j : Fin ρ.len) (act : Fin A.numActions),
          (ρ.edges j).action = some act →
          ∃ i' : Fin ρ'.len, i'.val < k ∧ (ρ'.edges i').action = some act ∧
            ρ'.transitionTime i' = timeSlice (ρ.transitionTime j)) := by
  classical
  have hL_pos : 0 < A.numLocs := by
    have h := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    omega
  have hinit_lt : A.initLoc < A.numLocs := (A.toTA hw).init.isLt
  let A' := (fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)
  let xClk := ftwXClk A
  let zClk := ftwZClk A
  intro k hk hk1 hblk
  induction k with
  | zero => omega
  | succ k ih =>
    let i : Fin ρ'.len := ⟨k, hk⟩
    rcases ρ'.steps i with ⟨cMid, hdel, hdisc⟩
    obtain ⟨ce, hce_mem, hce_eq⟩ := hdisc.1
    obtain ⟨hce_src, hce_dst, hce_grd, hce_rst, hce_none, hce_some⟩ :=
      ConcreteEdge.toEdge?_eq_some hce_eq
    have hsrc_eq : ce.src = (ρ'.configs i.castSucc).loc.val := by
      have : (ρ'.edges i).src = (ρ'.configs i.castSucc).loc := hdisc.2.1.trans hdel.1
      rw [← this, hce_src]
    have hdst_eq : ce.dst = (ρ'.configs i.succ).loc.val := by
      have : (ρ'.edges i).dst = (ρ'.configs i.succ).loc := hdisc.2.2.1
      rw [← this, hce_dst]
    by_cases hk0 : k = 0
    · -- Base case `k + 1 = 1`: step 0 leaves `initLoc = 6L` via an entry edge
      subst hk0
      have h0_loc : (ρ'.configs i.castSucc).loc.val = 6 * A.numLocs := by
        have h0 : i.castSucc = (0 : Fin (ρ'.len + 1)) := rfl
        rw [h0, ρ'.init_eq]; rfl
      have h0_val : (ρ'.configs i.castSucc).val = zeroVal := by
        have h0 : i.castSucc = (0 : Fin (ρ'.len + 1)) := rfl
        rw [h0, ρ'.init_eq]; rfl
      have hce_src6 : ce.src = 6 * A.numLocs := hsrc_eq.trans h0_loc
      have hentry : ce ∈ fullToWeakEntryEdges A := by
        simp only [fullToWeakTARaw_def, List.mem_append] at hce_mem
        rcases hce_mem with ((h1 | h2) | h3) | h4
        · exact h1
        · simp only [fullToWeakSelfLoops_def, List.mem_map, List.mem_range] at h2
          rcases h2 with ⟨q, hq, rfl⟩; dsimp at hce_src6; omega
        · simp only [fullToWeakOrigEdges_def, List.mem_flatMap, List.mem_filter,
            fullToWeakExpandEdge_def,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with ⟨e0, ⟨he0, _⟩, hsub⟩
          have he0_lt : e0.src < A.numLocs := by
            have h := hw
            simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
              List.all_eq_true, ConcreteEdge.wellFormedBool_def, decide_eq_true_eq] at h
            exact (h.1.2 e0 he0).1.1.1.1
          rcases hsub with (rfl | rfl | rfl | rfl) | hpub
          · dsimp at hce_src6; omega
          · dsimp at hce_src6; omega
          · dsimp at hce_src6; omega
          · dsimp at hce_src6; omega
          · split_ifs at hpub
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
              rcases hpub with rfl | rfl <;> (dsimp at hce_src6; omega)
            · simp at hpub
        · simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
            List.mem_singleton] at h4
          have hfin_lt : ∀ l ∈ A.finalLocs, l < A.numLocs := by
            have h := hw
            simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
              List.all_eq_true, decide_eq_true_eq] at h
            exact h.1.1.1.2
          rcases h4 with ((((⟨l, hl, rfl⟩ | ⟨l, ⟨hl, _⟩, rfl⟩) | ⟨l, ⟨hl, _⟩, rfl⟩) |
              ⟨l, hl, rfl⟩) | rfl)
          · have := hfin_lt l hl; dsimp at hce_src6; omega
          · have := hfin_lt l hl; dsimp at hce_src6; omega
          · have := hfin_lt l hl; dsimp at hce_src6; omega
          · have := hfin_lt l hl; dsimp at hce_src6; omega
          · dsimp at hce_src6; omega
      have hguard_x1 : ce.guard = [⟨A.numClocks, .eq, 1⟩] ∧
          ce.reset = (A.numClocks + 1) :: List.range A.numClocks ∧
          (ce.dst % A.numLocs = A.initLoc ∧
            (ce.dst / A.numLocs = 1 ∨ ce.dst / A.numLocs = 4 → A.initLoc ∈ A.privLocs) ∧
            (ce.dst / A.numLocs = 2 ∨ ce.dst / A.numLocs = 5 → A.initLoc ∉ A.privLocs)) := by
        simp only [fullToWeakEntryEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hentry
        have hdiv : ∀ b, (b * A.numLocs + A.initLoc) / A.numLocs = b := fun b ↦ by
          rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hinit_lt, add_zero]
        have hmod : ∀ b, (b * A.numLocs + A.initLoc) % A.numLocs = A.initLoc := fun b ↦ by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hinit_lt]
        rcases hentry with (rfl | rfl) | hpub
        · refine ⟨rfl, rfl, ?_, ?_, ?_⟩
          · split_ifs
            · simpa [one_mul] using hmod 1
            · simpa [zero_mul] using hmod 0
          · intro hd; split_ifs at hd with hp
            · exact List.contains_iff_mem.mp hp
            · simp [Nat.div_eq_of_lt hinit_lt] at hd
          · intro hd; split_ifs at hd
            · have := hdiv 1; dsimp only at hd; simp only [one_mul] at this; omega
            · dsimp only at hd; simp [Nat.div_eq_of_lt hinit_lt] at hd
        · refine ⟨rfl, rfl, ?_, ?_, ?_⟩
          · split_ifs
            · exact hmod 4
            · exact hmod 3
          · intro hd; split_ifs at hd with hp
            · exact List.contains_iff_mem.mp hp
            · have := hdiv 3; dsimp only at hd; omega
          · intro hd; split_ifs at hd
            · have := hdiv 4; dsimp only at hd; omega
            · have := hdiv 3; dsimp only at hd; omega
        · split_ifs at hpub with hnp
          · have hnotp : A.initLoc ∉ A.privLocs := by
              simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hnp
              exact hnp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
            rcases hpub with rfl | rfl
            · refine ⟨rfl, rfl, hmod 2, fun hd ↦ by have := hdiv 2; dsimp only at hd; omega,
                fun _ ↦ hnotp⟩
            · refine ⟨rfl, rfl, hmod 5, fun hd ↦ by have := hdiv 5; dsimp only at hd; omega,
                fun _ ↦ hnotp⟩
          · simp at hpub
      obtain ⟨hgrd1, hrst1, hmod1, hpriv1, hpub1⟩ := hguard_x1
      have hd0 : ρ'.delays i = 1 := by
        have hx_in : (⟨xClk, .eq, 1⟩ : AtomicConstraint (Fin (fullToWeakTARaw A).numClocks)) ∈
            (ρ'.edges i).guard := by
          rw [hce_grd, hgrd1, mem_toConstraint_iff]
          exact ⟨⟨A.numClocks, .eq, 1⟩, List.mem_singleton_self _, rfl, rfl, rfl⟩
        have hsat := hdisc.2.2.2.1 _ hx_in
        have hv : cMid.val xClk = ρ'.delays i := by
          have := congrFun hdel.2.1 xClk
          rw [this, shiftVal_apply, h0_val, zeroVal_apply, zero_add]
        simpa [CompOp.eval_def, hv] using hsat
      have ht1 : ρ'.timeAt ⟨1, Nat.lt_succ_of_le hk⟩ = 1 := by
        change ρ'.timeAt i.succ = 1
        rw [Run.timeAt_succ, show i.castSucc = 0 from rfl, Run.timeAt_zero, zero_add, hd0]
      have hvx1 : (ρ'.configs ⟨1, Nat.lt_succ_of_le hk⟩).val (ftwXClk A) = 1 := by
        have hnr : xClk ∉ (ρ'.edges i).reset := by
          rw [hce_rst, hrst1]; simp [xClk, ftwXClk_val, List.mem_range]
        have := hdisc.2.2.2.2.2 xClk hnr
        have hv : cMid.val xClk = 1 := by
          have := congrFun hdel.2.1 xClk
          rw [this, shiftVal_apply, h0_val, zeroVal_apply, zero_add, hd0]
        exact this.trans hv
      have hvc1 : ∀ c : Fin A.numClocks,
          (ρ'.configs ⟨1, Nat.lt_succ_of_le hk⟩).val (ftwEmbedClk A c) = 0 := by
        intro c
        have hr : ftwEmbedClk A c ∈ (ρ'.edges i).reset := by
          rw [hce_rst, hrst1]; simp [ftwEmbedClk_val, List.mem_range, c.isLt]
        exact hdisc.2.2.2.2.1 _ hr
      have hi1 : i.succ = ⟨1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [hi1] at hdst_eq
      refine ⟨⟨0, by simp [ht1, hvx1]⟩, by rw [hvx1]; norm_num,
        fun _ ↦ ⟨by rw [hvx1], by rw [hvx1]; norm_num⟩,
        OpenRun.nil (A.toTA hw), fun _ ↦ 0, ?_, fun j ↦ j.elim0, ?_, ?_, ?_, ?_, ?_, ?_,
        fun j ↦ j.elim0⟩
      · simpa [OpenRun.nil_len, OpenRun.nil_configs, TimedAutomaton.initConfig_def,
          ConcreteTA.toTA_def, ← hdst_eq] using hmod1.symm
      · simp [OpenRun.nil_duration, timeSlice_def, ht1]
      · intro _; simp [OpenRun.nil_duration, timeSlice_def, ht1]
      · intro c
        refine ⟨le_rfl, ?_, ?_⟩
        · rw [OpenRun.nil_duration];
            simp [OpenRun.nil_len, OpenRun.nil_configs, TimedAutomaton.initConfig_def, zeroVal_def]
        · simp [hvc1 c, ht1, timeSlice_def]
      · intro hd
        have hp := hpriv1 (hdst_eq.symm ▸ hd)
        exact ⟨0, hp⟩
      · intro hd
        have hnp := hpub1 (hdst_eq.symm ▸ hd)
        rintro ⟨j, hj⟩
        exact hnp hj
      · have h0_np : (ρ'.configs ⟨0, Nat.lt_succ_of_le (Nat.zero_le _ |>.trans hk)⟩).loc ∉
            A'.priv := by
          change (ρ'.configs 0).loc ∉ A'.priv
          rw [ρ'.init_eq]
          change 6 * A.numLocs ∉ List.range (3 * A.numLocs); rw [List.mem_range]; omega
        constructor
        · rintro ⟨m, hm, hmp⟩
          have hm1 : m = 1 := by
            rcases Nat.eq_zero_or_pos m with rfl | hmp'
            · exact (h0_np hmp).elim
            · omega
          subst hm1
          change (ρ'.configs ⟨1, Nat.lt_succ_of_le hk⟩).loc.val ∈ List.range (3 * A.numLocs) at hmp
          rw [List.mem_range] at hmp
          exact (Nat.div_lt_iff_lt_mul hL_pos).mpr (by omega)
        · intro hlt3
          refine ⟨1, le_rfl, ?_⟩
          change (ρ'.configs ⟨1, Nat.lt_succ_of_le hk⟩).loc.val ∈ List.range (3 * A.numLocs)
          rw [List.mem_range]
          have hlt := (Nat.div_lt_iff_lt_mul hL_pos).mp hlt3
          omega
    · -- Inductive step `k ≥ 1`: transition `k → k + 1` stays in blocks `0..5`
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_le : k ≤ ρ'.len := Nat.le_of_succ_le hk
      have hblk_prev : ∀ m (hm : m ≤ k), 1 ≤ m →
          (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans hk_le)⟩).loc.val < 6 * A.numLocs :=
        fun m hm hm1 ↦ hblk m (hm.trans (Nat.le_succ k)) hm1
      obtain ⟨⟨r, htr⟩, hxk_le, hzk_imp, ρ, lastReset, hloc_k, hnonfin_k, hts_le_k, hz_eq_k,
        hclk_k, hpriv_k, hpub_k, hpriv_iff_k, hact_k⟩ := ih hk_le hk_pos hblk_prev
      have hsrc_lt6 : ce.src < 6 * A.numLocs := hsrc_eq ▸ hblk k (Nat.le_succ k) hk_pos
      have hdst_lt6 : ce.dst < 6 * A.numLocs := hdst_eq ▸ hblk (k + 1) le_rfl (by omega)
      have hce_cases : ce ∈ fullToWeakSelfLoops A ∨ ce ∈ fullToWeakOrigEdges A := by
        simp only [fullToWeakTARaw_def, List.mem_append] at hce_mem
        rcases hce_mem with ((h1 | h2) | h3) | h4
        · exfalso
          simp only [fullToWeakEntryEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at h1
          rcases h1 with (rfl | rfl) | hpub
          · dsimp at hsrc_lt6; omega
          · dsimp at hsrc_lt6; omega
          · split_ifs at hpub
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
              rcases hpub with rfl | rfl <;> (dsimp at hsrc_lt6; omega)
            · simp at hpub
        · exact Or.inl h2
        · exact Or.inr h3
        · exfalso
          simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
            List.mem_singleton] at h4
          rcases h4 with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl) <;>
            (dsimp at hdst_lt6; omega)
      have htime_succ : ρ'.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
          ρ'.timeAt ⟨k, Nat.lt_succ_of_le hk_le⟩ + ρ'.delays i :=
        ρ'.timeAt_succ i
      rcases hce_cases with hsl | horig
      · -- Case 1: self-loop `(q, x = 2, none, {x}, q)`
        simp only [fullToWeakSelfLoops_def, List.mem_map, List.mem_range] at hsl
        rcases hsl with ⟨q0, hq0, rfl⟩
        have hloc_eq : (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).loc =
            (ρ'.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).loc := by
          ext; exact hdst_eq.symm.trans hsrc_eq
        have hx_mid : (ρ'.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val xClk + ρ'.delays i = 2 := by
          have hx_in : (⟨xClk, .eq, 2⟩ : AtomicConstraint (Fin (fullToWeakTARaw A).numClocks)) ∈
              (ρ'.edges i).guard := by
            rw [hce_grd, mem_toConstraint_iff]
            exact ⟨⟨A.numClocks, .eq, 2⟩, List.mem_singleton_self _, rfl, rfl, rfl⟩
          have hsat := hdisc.2.2.2.1 _ hx_in
          have hv : cMid.val xClk = (ρ'.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val xClk +
              ρ'.delays i := congrFun hdel.2.1 xClk
          simpa [CompOp.eval_def, hv] using hsat
        have hvx_next : (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val xClk = 0 := by
          have hr : xClk ∈ (ρ'.edges i).reset := by rw [hce_rst]; simp [xClk, ftwXClk_val]
          exact hdisc.2.2.2.2.1 xClk hr
        have hvz_next : (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val zClk =
            (ρ'.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val zClk + ρ'.delays i := by
          have hnr : zClk ∉ (ρ'.edges i).reset := by rw [hce_rst]; simp [zClk, ftwZClk_val]
          exact (hdisc.2.2.2.2.2 zClk hnr).trans (congrFun hdel.2.1 zClk)
        have hz_pos : (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val zClk ≠ 0 := by
          intro hz0
          rw [hvz_next, add_eq_zero] at hz0
          have hx_lt2 := (hzk_imp hz0.1).2
          rw [hz0.2, add_zero] at hx_mid
          exact ne_of_lt hx_lt2 hx_mid
        have hvc_next : ∀ c : Fin A.numClocks,
            (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val (ftwEmbedClk A c) =
              (ρ'.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val (ftwEmbedClk A c) + ρ'.delays i := by
          intro c
          have hnr : ftwEmbedClk A c ∉ (ρ'.edges i).reset := by
            rw [hce_rst]; simp only [ftwEmbedClk_val, Set.mem_ofPred_eq, List.mem_singleton]; omega
          exact (hdisc.2.2.2.2.2 _ hnr).trans (congrFun hdel.2.1 _)
        refine ⟨⟨r + 1, ?_⟩, by rw [hvx_next]; norm_num, fun hz0 ↦ (hz_pos hz0).elim,
          ρ, lastReset, ?_, hnonfin_k, ?_, fun hz0 ↦ (hz_pos hz0).elim, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htime_succ, htr, hvx_next, add_zero, add_assoc, hx_mid]; push_cast; ring
        · rw [hloc_eq]; exact hloc_k
        · exact hts_le_k.trans (by rw [htime_succ]; exact le_self_add)
        · intro c
          obtain ⟨hle_c, hval_c, hvc_k⟩ := hclk_k c
          refine ⟨hle_c, hval_c, ?_⟩
          rw [hvc_next c, hvc_k, htime_succ]
          have hts_c : timeSlice (lastReset c) ≤ ρ'.timeAt ⟨k, Nat.lt_succ_of_le hk_le⟩ :=
            (timeSlice_strictMono.monotone hle_c).trans hts_le_k
          exact tsub_add_eq_add_tsub hts_c
        · rw [hloc_eq]; exact hpriv_k
        · rw [hloc_eq]; exact hpub_k
        · rw [hloc_eq, ← hpriv_iff_k]
          constructor
          · rintro ⟨m, hm, hmp⟩
            by_cases hmk : m ≤ k
            · exact ⟨m, hmk, hmp⟩
            · have hm_eq : m = k + 1 := by omega
              subst hm_eq
              exact ⟨k, le_rfl, hloc_eq ▸ hmp⟩
          · rintro ⟨m, hm, hmp⟩
            exact ⟨m, hm.trans (Nat.le_succ k), hmp⟩
        · intro j act hact_j
          obtain ⟨i', hi', hact_i', ht_i'⟩ := hact_k j act hact_j
          exact ⟨i', Nat.lt_succ_of_lt hi', hact_i', ht_i'⟩
      · -- Case 2: lifted original edge `e0 ∈ A.edges` with `e0.src ∉ A.finalLocs`
        simp only [fullToWeakOrigEdges_def, List.mem_flatMap, List.mem_filter] at horig
        rcases horig with ⟨e0, ⟨he0_mem, he0_nonfin⟩, hce_sub⟩
        have he0_wf : e0.wellFormedBool A.numActions A.numLocs A.numClocks = true := by
          have h := hw
          simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
            List.all_eq_true] at h
          exact h.1.2 e0 he0_mem
        have he0_bounds := he0_wf
        simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, ConcreteAtom.wellFormedBool_def] at he0_bounds
        obtain ⟨⟨⟨⟨he0_src_lt, he0_dst_lt⟩, he0_grd_wf⟩, he0_act_wf⟩, he0_rst_wf⟩ := he0_bounds
        have hce_struct :
            ce.guard = ⟨A.numClocks, .ge, 1⟩ :: ⟨A.numClocks, .lt, 2⟩ ::
              doubleConstraint e0.guard ∧
            ce.action = e0.action ∧
            ce.reset = (A.numClocks + 1) :: e0.reset ∧
            ce.src % A.numLocs = e0.src ∧
            ce.dst % A.numLocs = e0.dst ∧
            (ce.dst / A.numLocs < 3 ↔ ce.src / A.numLocs < 3) ∧
            (ce.dst / A.numLocs = 1 ∨ ce.dst / A.numLocs = 4 →
              ce.src / A.numLocs = 1 ∨ ce.src / A.numLocs = 4 ∨ e0.dst ∈ A.privLocs) ∧
            (ce.dst / A.numLocs = 2 ∨ ce.dst / A.numLocs = 5 →
              (ce.src / A.numLocs = 2 ∨ ce.src / A.numLocs = 5) ∧ e0.dst ∉ A.privLocs) := by
          have hdiv : ∀ (b x : ℕ), x < A.numLocs → (b * A.numLocs + x) / A.numLocs = b :=
            fun b x hx ↦ by
              rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hx, add_zero]
          have hmod : ∀ (b x : ℕ), x < A.numLocs → (b * A.numLocs + x) % A.numLocs = x :=
            fun b x hx ↦ by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
          simp only [fullToWeakExpandEdge_def, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hce_sub
          rcases hce_sub with (rfl | rfl | rfl | rfl) | hpub
          · refine ⟨rfl, rfl, rfl, Nat.mod_eq_of_lt he0_src_lt, ?_, ?_, ?_, ?_⟩
            · split_ifs
              · simpa [one_mul] using hmod 1 e0.dst he0_dst_lt
              · simpa [zero_mul] using hmod 0 e0.dst he0_dst_lt
            · dsimp only
              rw [Nat.div_eq_of_lt he0_src_lt]
              split_ifs
              · have := hdiv 1 e0.dst he0_dst_lt; simp only [one_mul] at this; omega
              · simp [Nat.div_eq_of_lt he0_dst_lt]
            · intro hd; dsimp only at hd; split_ifs at hd with hp
              · exact Or.inr (Or.inr (List.contains_iff_mem.mp hp))
              · simp [Nat.div_eq_of_lt he0_dst_lt] at hd
            · intro hd; dsimp only at hd; split_ifs at hd
              · have := hdiv 1 e0.dst he0_dst_lt; simp only [one_mul] at this; omega
              · simp [Nat.div_eq_of_lt he0_dst_lt] at hd
          · have hs1 := hdiv 1 e0.src he0_src_lt; simp only [one_mul] at hs1
            have hd1 := hdiv 1 e0.dst he0_dst_lt; simp only [one_mul] at hd1
            refine ⟨rfl, rfl, rfl, by simpa [one_mul] using hmod 1 e0.src he0_src_lt,
              by simpa [one_mul] using hmod 1 e0.dst he0_dst_lt, by dsimp only; omega,
              fun _ ↦ Or.inl hs1, fun h ↦ by dsimp only at h; omega⟩
          · have hs3 := hdiv 3 e0.src he0_src_lt
            refine ⟨rfl, rfl, rfl, hmod 3 e0.src he0_src_lt, ?_, ?_, ?_, ?_⟩
            · split_ifs
              · exact hmod 4 e0.dst he0_dst_lt
              · exact hmod 3 e0.dst he0_dst_lt
            · dsimp only; split_ifs
              · have := hdiv 4 e0.dst he0_dst_lt; omega
              · have := hdiv 3 e0.dst he0_dst_lt; omega
            · intro hd; dsimp only at hd; split_ifs at hd with hp
              · exact Or.inr (Or.inr (List.contains_iff_mem.mp hp))
              · have := hdiv 3 e0.dst he0_dst_lt; omega
            · intro hd; dsimp only at hd; split_ifs at hd
              · have := hdiv 4 e0.dst he0_dst_lt; omega
              · have := hdiv 3 e0.dst he0_dst_lt; omega
          · have hs4 := hdiv 4 e0.src he0_src_lt
            have hd4 := hdiv 4 e0.dst he0_dst_lt
            refine ⟨rfl, rfl, rfl, hmod 4 e0.src he0_src_lt, hmod 4 e0.dst he0_dst_lt,
              by dsimp only; omega, fun _ ↦ Or.inr (Or.inl hs4), fun h ↦ by dsimp only at h; omega⟩
          · split_ifs at hpub with hnp
            · have hnd : e0.dst ∉ A.privLocs := by
                simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                  List.contains_iff_mem] at hnp
                exact hnp.2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
              rcases hpub with rfl | rfl
              · have hs2 := hdiv 2 e0.src he0_src_lt
                have hd2 := hdiv 2 e0.dst he0_dst_lt
                refine ⟨rfl, rfl, rfl, hmod 2 e0.src he0_src_lt, hmod 2 e0.dst he0_dst_lt,
                  by dsimp only; omega, fun h ↦ by dsimp only at h; omega,
                  fun _ ↦ ⟨Or.inl hs2, hnd⟩⟩
              · have hs5 := hdiv 5 e0.src he0_src_lt
                have hd5 := hdiv 5 e0.dst he0_dst_lt
                refine ⟨rfl, rfl, rfl, hmod 5 e0.src he0_src_lt, hmod 5 e0.dst he0_dst_lt,
                  by dsimp only; omega, fun h ↦ by dsimp only at h; omega,
                  fun _ ↦ ⟨Or.inr hs5, hnd⟩⟩
            · simp at hpub
        obtain ⟨hgrd_c, hact_c, hrst_c, hsrc_mod, hdst_mod, hdiv_lt3, hdiv14, hdiv25⟩ := hce_struct
        have hi_cs : i.castSucc = ⟨k, Nat.lt_succ_of_le hk_le⟩ := rfl
        have hi_s : i.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
        have hx_mid_ge1 : (1 : ℝ≥0) ≤ cMid.val xClk := by
          have hm : (⟨xClk, .ge, 1⟩ : AtomicConstraint (Fin (fullToWeakTARaw A).numClocks)) ∈
              (ρ'.edges i).guard := by
            rw [hce_grd, hgrd_c, mem_toConstraint_iff]
            exact ⟨⟨A.numClocks, .ge, 1⟩, List.mem_cons_self .., rfl, rfl, rfl⟩
          simpa [CompOp.eval_def] using hdisc.2.2.2.1 _ hm
        have hx_mid_lt2 : cMid.val xClk < 2 := by
          have hm : (⟨xClk, .lt, 2⟩ : AtomicConstraint (Fin (fullToWeakTARaw A).numClocks)) ∈
              (ρ'.edges i).guard := by
            rw [hce_grd, hgrd_c, mem_toConstraint_iff]
            exact ⟨⟨A.numClocks, .lt, 2⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..),
              rfl, rfl, rfl⟩
          simpa [CompOp.eval_def] using hdisc.2.2.2.1 _ hm
        have hx_not_rst : xClk ∉ (ρ'.edges i).reset := by
          rw [hce_rst, hrst_c]
          simp only [xClk, ftwXClk_val, Set.mem_ofPred_eq, List.mem_cons, not_or]
          exact ⟨by omega, fun hm ↦ by have := he0_rst_wf A.numClocks hm; omega⟩
        have hvx_next : (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val xClk = cMid.val xClk :=
          hdisc.2.2.2.2.2 xClk hx_not_rst
        have htr_next : ρ'.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
            ((2 * r : ℕ) : ℝ≥0) + (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val xClk := by
          rw [htime_succ, htr, hvx_next, congrFun hdel.2.1 xClk, shiftVal_apply, add_assoc, hi_cs]
        have hfl_odd : Nat.floor (ρ'.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩) % 2 = 1 := by
          have hfl_eq : Nat.floor (ρ'.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩) = 2 * r + 1 := by
            rw [Nat.floor_eq_iff zero_le, htr_next, hvx_next]
            constructor
            · have : ((2 * r + 1 : ℕ) : ℝ≥0) = ((2 * r : ℕ) : ℝ≥0) + 1 := by push_cast; ring
              rw [this]; exact add_le_add_right hx_mid_ge1 _
            · have : ((2 * r + 1 : ℕ) : ℝ≥0) + 1 = ((2 * r : ℕ) : ℝ≥0) + 2 := by push_cast; ring
              rw [this]; exact add_lt_add_right hx_mid_lt2 _
          rw [hfl_eq]; omega
        let t_new : ℝ≥0 := timeUnslice (ρ'.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        have hts_new : timeSlice t_new = ρ'.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
          timeSlice_timeUnslice hfl_odd
        have hdur_le_tnew : ρ.duration ≤ t_new := by
          rw [← timeSlice_strictMono.le_iff_le, hts_new, htime_succ]
          exact hts_le_k.trans le_self_add
        obtain ⟨e0_sem, he0_to⟩ : ∃ e0_sem,
            e0.toEdge? A.numActions A.numLocs A.numClocks = some e0_sem := by
          simp only [ConcreteEdge.toEdge?_def, he0_src_lt, he0_dst_lt, dite_true]
          cases ha : e0.action with
          | none => exact ⟨_, rfl⟩
          | some a =>
            have ha_lt : a < A.numActions := by simpa [ha] using he0_act_wf
            simp only [ha_lt, dite_true]
            exact ⟨_, rfl⟩
        have he0_sem_mem : e0_sem ∈ (A.toTA hw).edges := ⟨e0, he0_mem, he0_to⟩
        obtain ⟨he0_src_v, he0_dst_v, he0_grd_v, he0_rst_v, he0_none, he0_some⟩ :=
          ConcreteEdge.toEdge?_eq_some he0_to
        let d_A : ℝ≥0 := t_new - ρ.duration
        have hd_A_add : ρ.duration + d_A = t_new := add_tsub_cancel_of_le hdur_le_tnew
        have hval_cMid' : ∀ c : Fin A.numClocks,
            cMid.val (ftwEmbedClk A c) = timeSlice t_new - timeSlice (lastReset c) := by
          intro c
          obtain ⟨hle_c, _, hvc_k⟩ := hclk_k c
          have h1 := congrFun hdel.2.1 (ftwEmbedClk A c)
          rw [h1, shiftVal_apply, hi_cs, hvc_k, hts_new, htime_succ]
          have hts_c : timeSlice (lastReset c) ≤ ρ'.timeAt ⟨k, Nat.lt_succ_of_le hk_le⟩ :=
            (timeSlice_strictMono.monotone hle_c).trans hts_le_k
          exact tsub_add_eq_add_tsub hts_c
        have hval_shiftA : ∀ c : Fin A.numClocks,
            shiftVal (ρ.configs (Fin.last ρ.len)).val d_A c = t_new - lastReset c := by
          intro c
          obtain ⟨hle_c, hval_c, _⟩ := hclk_k c
          dsimp only [shiftVal_def]
          rw [hval_c, tsub_add_eq_add_tsub hle_c, hd_A_add]
        have hcMidA_inv : satisfies (shiftVal (ρ.configs (Fin.last ρ.len)).val d_A)
            ((A.toTA hw).invariant (ρ.configs (Fin.last ρ.len)).loc) := by
          intro a ha
          have hle_a : lastReset a.clock ≤ t_new := (hclk_k a.clock).1.trans hdur_le_tnew
          have hinv_mid : satisfies cMid.val (A'.invariant (ρ'.configs i.castSucc).loc) := by
            have := hdel.2.2 (ρ'.delays i) le_rfl
            rwa [← hdel.2.1] at this
          let bk := (ρ'.configs i.castSucc).loc.val / A.numLocs
          have hbk_lt : bk < 6 :=
            (Nat.div_lt_iff_lt_mul hL_pos).mpr (by have := hsrc_eq ▸ hsrc_lt6; omega)
          have hloc_decomp : (ρ'.configs i.castSucc).loc =
              ftwBlockLoc A bk hbk_lt (ρ.configs (Fin.last ρ.len)).loc := by
            ext; dsimp only [bk, ftwBlockLoc_val]
            rw [hloc_k, hi_cs, Nat.mul_comm]
            exact (Nat.div_add_mod _ _).symm
          rw [hloc_decomp] at hinv_mid
          have hsat_dbl := ((satisfies_block_inv_iff hw bk hbk_lt _ _).mp hinv_mid).2 a ha
          rw [show (⟨a.clock.val, by omega⟩ : Fin (A.numClocks + 2)) =
            ftwEmbedClk A a.clock from rfl, hval_cMid' a.clock] at hsat_dbl
          rw [hval_shiftA a.clock]
          exact (timeSlice_eval_sub_iff a.op a.bound hle_a).mp hsat_dbl
        let cMidA : Config (A.toTA hw) :=
          ⟨(ρ.configs (Fin.last ρ.len)).loc,
            shiftVal (ρ.configs (Fin.last ρ.len)).val d_A, hcMidA_inv⟩
        let vNextA : Fin A.numClocks → ℝ≥0 :=
          fun c ↦ if c.val ∈ e0.reset then 0 else cMidA.val c
        have hcNextA_inv : satisfies vNextA ((A.toTA hw).invariant e0_sem.dst) := by
          intro a ha
          let bn := (ρ'.configs i.succ).loc.val / A.numLocs
          have hbn_lt : bn < 6 :=
            (Nat.div_lt_iff_lt_mul hL_pos).mpr (by have := hdst_eq ▸ hdst_lt6; omega)
          have hdst_loc : (ρ'.configs i.succ).loc = ftwBlockLoc A bn hbn_lt e0_sem.dst := by
            ext; dsimp only [bn, ftwBlockLoc_val]
            rw [he0_dst_v, ← hdst_mod, hdst_eq, Nat.mul_comm]
            exact (Nat.div_add_mod _ _).symm
          have hinv_next := (ρ'.configs i.succ).inv
          rw [hdst_loc] at hinv_next
          have hdbl := ((satisfies_block_inv_iff hw bn hbn_lt _ _).mp hinv_next).2 a ha
          rw [show (⟨a.clock.val, by omega⟩ : Fin (A.numClocks + 2)) =
            ftwEmbedClk A a.clock from rfl] at hdbl
          by_cases hr : a.clock.val ∈ e0.reset
          · have hr' : ftwEmbedClk A a.clock ∈ (ρ'.edges i).reset := by
              rw [hce_rst, hrst_c]; simp [ftwEmbedClk_val, hr]
            have hv0' : (ρ'.configs i.succ).val (ftwEmbedClk A a.clock) = 0 :=
              hdisc.2.2.2.2.1 _ hr'
            rw [hv0'] at hdbl
            have hv0 : vNextA a.clock = 0 := by simp [vNextA, hr]
            rw [hv0]
            have hts0 := timeSlice_eval_sub_iff a.op a.bound (le_refl (0 : ℝ≥0))
            simpa [tsub_self] using hts0.mp (by simpa [tsub_self] using hdbl)
          · have hnr' : ftwEmbedClk A a.clock ∉ (ρ'.edges i).reset := by
              rw [hce_rst, hrst_c]
              simp only [ftwEmbedClk_val, Set.mem_ofPred_eq, List.mem_cons, not_or]
              exact ⟨by omega, hr⟩
            have hvn' : (ρ'.configs i.succ).val (ftwEmbedClk A a.clock) =
                timeSlice t_new - timeSlice (lastReset a.clock) :=
              (hdisc.2.2.2.2.2 _ hnr').trans (hval_cMid' a.clock)
            rw [hvn'] at hdbl
            have hvn : vNextA a.clock = t_new - lastReset a.clock := by
              simp [vNextA, hr, cMidA, hval_shiftA a.clock]
            rw [hvn]
            have hle_a : lastReset a.clock ≤ t_new := (hclk_k a.clock).1.trans hdur_le_tnew
            exact (timeSlice_eval_sub_iff a.op a.bound hle_a).mp hdbl
        let cNextA : Config (A.toTA hw) := ⟨e0_sem.dst, vNextA, hcNextA_inv⟩
        have hstepA : Step (A.toTA hw) (ρ.configs (Fin.last ρ.len)) d_A e0_sem cNextA := by
          refine ⟨cMidA, (delayStep_iff).mpr ⟨rfl, rfl⟩, he0_sem_mem, ?_, rfl, ?_, ?_, ?_⟩
          · ext; rw [he0_src_v, ← hsrc_mod, hsrc_eq, hi_cs, ← hloc_k]
          · intro a ha
            have hle_a : lastReset a.clock ≤ t_new := (hclk_k a.clock).1.trans hdur_le_tnew
            have ha_c : a ∈ toConstraint A.numClocks e0.guard := he0_grd_v ▸ ha
            have hgrd_sat : satisfies cMid.val
                (toConstraint (fullToWeakTARaw A).numClocks (doubleConstraint e0.guard)) := by
              intro b hb
              have hb_in : b ∈ (ρ'.edges i).guard := by
                rw [hce_grd, hgrd_c, mem_toConstraint_iff]
                rw [mem_toConstraint_iff] at hb
                obtain ⟨ca, hca_mem, hca_clk, hca_op, hca_bnd⟩ := hb
                exact ⟨ca, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hca_mem),
                  hca_clk, hca_op, hca_bnd⟩
              exact hdisc.2.2.2.1 b hb_in
            have hdbl := (satisfies_doubleConstraint_iff he0_grd_wf).mp hgrd_sat a ha_c
            rw [show (⟨a.clock.val, by omega⟩ : Fin (A.numClocks + 2)) =
              ftwEmbedClk A a.clock from rfl, hval_cMid' a.clock] at hdbl
            change a.op.eval (shiftVal (ρ.configs (Fin.last ρ.len)).val d_A a.clock) a.bound
            rw [hval_shiftA a.clock]
            exact (timeSlice_eval_sub_iff a.op a.bound hle_a).mp hdbl
          · intro c hc
            have hcm : c.val ∈ e0.reset := by rw [he0_rst_v] at hc; exact hc
            simp [cNextA, vNextA, hcm]
          · intro c hc
            have hcm : c.val ∉ e0.reset := by rw [he0_rst_v] at hc; exact hc
            simp [cNextA, vNextA, hcm]
        let ρ_new := ρ.snoc d_A e0_sem cNextA hstepA
        let lastReset_new : Fin A.numClocks → ℝ≥0 :=
          fun c ↦ if c.val ∈ e0.reset then t_new else lastReset c
        refine ⟨⟨r, htr_next⟩, hvx_next ▸ hx_mid_lt2.le,
          fun _ ↦ ⟨hvx_next ▸ hx_mid_ge1, hvx_next ▸ hx_mid_lt2⟩,
          ρ_new, lastReset_new, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [ρ_new, OpenRun.snoc_last_config, cNextA, he0_dst_v, ← hdst_mod, hdst_eq, hi_s]
        · intro j
          refine Fin.lastCases ?_ (fun m ↦ by simpa [ρ_new, OpenRun.snoc_len, OpenRun.snoc_configs,
            OpenRun.snoc_delays, OpenRun.snoc_edges] using hnonfin_k m) j
          simp only [ρ_new, OpenRun.snoc_len, OpenRun.snoc_configs, Fin.snoc_castSucc]
          have hnf : e0.src ∉ A.finalLocs := by
            simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
              List.contains_iff_mem] at he0_nonfin
            exact he0_nonfin
          change (ρ.configs (Fin.last ρ.len)).loc.val ∉ A.finalLocs
          rw [hloc_k, ← hi_cs, ← hsrc_eq, hsrc_mod]; exact hnf
        · rw [OpenRun.snoc_duration, hd_A_add, hts_new]
        · intro _; rw [OpenRun.snoc_duration, hd_A_add, hts_new]
        · intro c
          rw [OpenRun.snoc_duration, hd_A_add]
          by_cases hr : c.val ∈ e0.reset
          · have hr' : ftwEmbedClk A c ∈ (ρ'.edges i).reset := by
              rw [hce_rst, hrst_c]; simp [ftwEmbedClk_val, hr]
            refine ⟨by simp [lastReset_new, hr],
              by simp [ρ_new, OpenRun.snoc_last_config, cNextA, vNextA, lastReset_new, hr], ?_⟩
            rw [← hi_s, hdisc.2.2.2.2.1 _ hr']
            simp [lastReset_new, hr, hts_new, hi_s]
          · have hnr' : ftwEmbedClk A c ∉ (ρ'.edges i).reset := by
              rw [hce_rst, hrst_c]
              simp only [ftwEmbedClk_val, Set.mem_ofPred_eq, List.mem_cons, not_or]
              exact ⟨by omega, hr⟩
            have hle_c : lastReset c ≤ t_new := (hclk_k c).1.trans hdur_le_tnew
            refine ⟨by simp [lastReset_new, hr, hle_c],
              by simp [ρ_new, OpenRun.snoc_last_config, cNextA, vNextA, cMidA, lastReset_new,
                hr, hval_shiftA c], ?_⟩
            rw [← hi_s, hdisc.2.2.2.2.2 _ hnr', hval_cMid' c, hts_new]
            simp [lastReset_new, hr, hi_s]
        · intro hd14
          rw [OpenRun.snoc_isPrivate_iff]
          rcases hdiv14 (hdst_eq.symm ▸ hi_s ▸ hd14) with h1 | h4 | hp
          · exact Or.inl (hpriv_k (Or.inl (hi_cs ▸ hsrc_eq ▸ h1)))
          · exact Or.inl (hpriv_k (Or.inr (hi_cs ▸ hsrc_eq ▸ h4)))
          · exact Or.inr (by simpa [cNextA, ConcreteTA.toTA_def, he0_dst_v] using hp)
        · intro hd25
          rw [OpenRun.snoc_isPrivate_iff, not_or]
          obtain ⟨h25, hnd⟩ := hdiv25 (hdst_eq.symm ▸ hi_s ▸ hd25)
          refine ⟨hpub_k (hi_cs ▸ hsrc_eq ▸ h25), ?_⟩
          simpa [cNextA, ConcreteTA.toTA_def, he0_dst_v] using hnd
        · have hdiv_eq : ((ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).loc.val / A.numLocs < 3) ↔
              ((ρ'.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).loc.val / A.numLocs < 3) := by
            simpa [hdst_eq, hsrc_eq, hi_s, hi_cs] using hdiv_lt3
          rw [hdiv_eq, ← hpriv_iff_k]
          constructor
          · rintro ⟨m, hm, hmp⟩
            by_cases hmk : m ≤ k
            · exact ⟨m, hmk, hmp⟩
            · have hm_eq : m = k + 1 := by omega
              subst hm_eq
              change (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).loc.val ∈
                List.range (3 * A.numLocs) at hmp
              rw [List.mem_range] at hmp
              have hlt3_next : (ρ'.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).loc.val / A.numLocs < 3 :=
                (Nat.div_lt_iff_lt_mul hL_pos).mpr (by omega)
              exact hpriv_iff_k.mpr (hdiv_eq.mp hlt3_next)
          · rintro ⟨m, hm, hmp⟩
            exact ⟨m, hm.trans (Nat.le_succ k), hmp⟩
        · intro j act hact_j
          refine Fin.lastCases ?_ ?_ j hact_j
          · intro hlast
            have hact_e0 : e0_sem.action = some act := by
              simpa [ρ_new, OpenRun.snoc_len, OpenRun.snoc_configs, OpenRun.snoc_delays,
                OpenRun.snoc_edges] using hlast
            have hact_i : (ρ'.edges i).action = some act := by
              cases hce_a : e0.action with
              | none =>
                rw [he0_none hce_a] at hact_e0; cases hact_e0
              | some a =>
                obtain ⟨_, h2⟩ := he0_some a hce_a
                rw [h2, Option.some.injEq] at hact_e0
                obtain ⟨_, hc2⟩ := hce_some a (hact_c.trans hce_a)
                rw [hc2, ← hact_e0]
                rfl
            refine ⟨i, by dsimp [i]; omega, hact_i, ?_⟩
            rw [OpenRun.snoc_transitionTime_last, hd_A_add, hts_new,
              Run.transitionTime_eq_timeAt_succ, hi_s]
          · intro j' hj'
            obtain ⟨i', hi', hact_i', ht_i'⟩ :=
              hact_k j' act (by simpa [ρ_new, OpenRun.snoc_len, OpenRun.snoc_configs,
                OpenRun.snoc_delays, OpenRun.snoc_edges] using hj')
            refine ⟨i', Nat.lt_succ_of_lt hi', hact_i', ?_⟩
            rw [OpenRun.snoc_transitionTime_castSucc, ht_i']

/-- Project any accepting run `ρ'` of `fullToWeakTARaw A` back to a run `ρ` of `A`, preserving
strategy compatibility via `unscaleStrategy` and determining its `(privacy, duration)` pair. -/
private theorem project_run_fullToWeak {A : ConcreteTA} (hw : A.WellFormed)
    (ρ' : Run ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw))) :
    ∃ ρ : Run (A.toTA hw),
      ((ρ'.isPrivate →
          (ρ.isPrivate ∧ ρ'.duration = timeSlice ρ.duration + 1) ∨
          (¬ρ.isPrivate ∧ ρ'.duration = timeSlice ρ.duration)) ∧
       (¬ρ'.isPrivate →
          (ρ.isPrivate ∧ ρ'.duration = timeSlice ρ.duration) ∨
          (¬ρ.isPrivate ∧ ρ'.duration = timeSlice ρ.duration + 1))) ∧
      (∀ (j : Fin ρ.len) (act : Fin A.numActions),
        (ρ.edges j).action = some act →
        ∃ i' : Fin ρ'.len, (ρ'.edges i').action = some act ∧
          ρ'.transitionTime i' = timeSlice (ρ.transitionTime j)) := by
  classical
  have hL_pos : 0 < A.numLocs := by
    have h := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    omega
  have hfin_lt : ∀ l ∈ A.finalLocs, l < A.numLocs := by
    have h := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  have hinit_lt : A.initLoc < A.numLocs := (A.toTA hw).init.isLt
  let A' := (fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)
  let zClk := ftwZClk A
  have hfin_cases : (ρ'.configs (Fin.last ρ'.len)).loc.val = 6 * A.numLocs + 2 ∨
      (ρ'.configs (Fin.last ρ'.len)).loc.val = 6 * A.numLocs + 3 := by
    have hf := ρ'.final_last
    change (ρ'.configs (Fin.last ρ'.len)).loc.val ∈ [6 * A.numLocs + 2, 6 * A.numLocs + 3] at hf
    simpa using hf
  have hnonfin_lt2 : ∀ (j : Fin ρ'.len), (ρ'.configs j.castSucc).loc.val < 6 * A.numLocs + 2 := by
    intro j
    have hnf := ρ'.nonfinal_init j
    have hlt : (ρ'.configs j.castSucc).loc.val < 6 * A.numLocs + 4 :=
      (ρ'.configs j.castSucc).loc.isLt
    change (ρ'.configs j.castSucc).loc.val ∉ [6 * A.numLocs + 2, 6 * A.numLocs + 3] at hnf
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnf
    omega
  have hno_in_init : ∀ (j : Fin ρ'.len), (ρ'.configs j.succ).loc.val ≠ 6 * A.numLocs := by
    intro j
    rcases ρ'.steps j with ⟨_, _, hdisc⟩
    obtain ⟨ce, hce_mem, hce_eq⟩ := hdisc.1
    obtain ⟨_, hce_dst, _, _, _, _⟩ := ConcreteEdge.toEdge?_eq_some hce_eq
    have hdst : ce.dst = (ρ'.configs j.succ).loc.val :=
      hce_dst.symm.trans (congrArg Fin.val hdisc.2.2.1)
    rw [← hdst]
    simp only [fullToWeakTARaw_def, List.mem_append] at hce_mem
    rcases hce_mem with ((h1 | h2) | h3) | h4
    · simp only [fullToWeakEntryEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at h1
      rcases h1 with (rfl | rfl) | hpub
      · dsimp; split_ifs <;> omega
      · dsimp; split_ifs <;> omega
      · split_ifs at hpub
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
          rcases hpub with rfl | rfl <;> (dsimp; omega)
        · simp at hpub
    · simp only [fullToWeakSelfLoops_def, List.mem_map, List.mem_range] at h2
      rcases h2 with ⟨q, hq, rfl⟩; dsimp; omega
    · simp only [fullToWeakOrigEdges_def, List.mem_flatMap, List.mem_filter,
        fullToWeakExpandEdge_def,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with ⟨e0, ⟨he0, _⟩, hsub⟩
      have hd0 : e0.dst < A.numLocs := by
        have h := hw
        simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
          List.all_eq_true, ConcreteEdge.wellFormedBool_def, decide_eq_true_eq] at h
        exact (h.1.2 e0 he0).1.1.1.2
      rcases hsub with (rfl | rfl | rfl | rfl) | hpub
      · dsimp; split_ifs <;> omega
      · dsimp; omega
      · dsimp; split_ifs <;> omega
      · dsimp; omega
      · split_ifs at hpub
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
          rcases hpub with rfl | rfl <;> (dsimp; omega)
        · simp at hpub
    · simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_singleton] at h4
      rcases h4 with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl) <;>
        (dsimp; omega)
  have hwait_next : ∀ (j : Fin ρ'.len),
      (ρ'.configs j.castSucc).loc.val = 6 * A.numLocs + 1 →
      (ρ'.configs j.succ).loc.val = 6 * A.numLocs + 2 ∧
      (ρ'.configs j.castSucc).val zClk + ρ'.delays j = 1 := by
    intro j hj
    rcases ρ'.steps j with ⟨cMid, hdel, hdisc⟩
    obtain ⟨ce, hce_mem, hce_eq⟩ := hdisc.1
    obtain ⟨hce_src, hce_dst, hce_grd, _, _, _⟩ := ConcreteEdge.toEdge?_eq_some hce_eq
    have hsrc : ce.src = 6 * A.numLocs + 1 :=
      (hce_src.symm.trans (congrArg Fin.val (hdisc.2.1.trans hdel.1))).trans hj
    have hce_eq_wait : ce = ⟨6 * A.numLocs + 1, [⟨A.numClocks + 1, .eq, 1⟩], none, [],
        6 * A.numLocs + 2⟩ := by
      simp only [fullToWeakTARaw_def, List.mem_append] at hce_mem
      rcases hce_mem with ((h1 | h2) | h3) | h4
      · simp only [fullToWeakEntryEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at h1
        rcases h1 with (rfl | rfl) | hpub
        · dsimp at hsrc; omega
        · dsimp at hsrc; omega
        · split_ifs at hpub
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
            rcases hpub with rfl | rfl <;> (dsimp at hsrc; omega)
          · simp at hpub
      · simp only [fullToWeakSelfLoops_def, List.mem_map, List.mem_range] at h2
        rcases h2 with ⟨q, hq, rfl⟩; dsimp at hsrc; omega
      · simp only [fullToWeakOrigEdges_def, List.mem_flatMap, List.mem_filter,
          fullToWeakExpandEdge_def,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with ⟨e0, ⟨he0, _⟩, hsub⟩
        have hs0 : e0.src < A.numLocs := by
          have h := hw
          simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
            List.all_eq_true, ConcreteEdge.wellFormedBool_def, decide_eq_true_eq] at h
          exact (h.1.2 e0 he0).1.1.1.1
        rcases hsub with (rfl | rfl | rfl | rfl) | hpub
        · dsimp at hsrc; omega
        · dsimp at hsrc; omega
        · dsimp at hsrc; omega
        · dsimp at hsrc; omega
        · split_ifs at hpub
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
            rcases hpub with rfl | rfl <;> (dsimp at hsrc; omega)
          · simp at hpub
      · simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
          List.mem_singleton] at h4
        rcases h4 with ((((⟨l, hl, rfl⟩ | ⟨l, ⟨hl, _⟩, rfl⟩) | ⟨l, ⟨hl, _⟩, rfl⟩) |
            ⟨l, hl, rfl⟩) | rfl)
        · have := hfin_lt l hl; dsimp at hsrc; omega
        · have := hfin_lt l hl; dsimp at hsrc; omega
        · have := hfin_lt l hl; dsimp at hsrc; omega
        · have := hfin_lt l hl; dsimp at hsrc; omega
        · rfl
    subst hce_eq_wait
    refine ⟨(congrArg Fin.val hdisc.2.2.1).symm.trans hce_dst, ?_⟩
    have hz_in : (⟨zClk, .eq, 1⟩ : AtomicConstraint (Fin (fullToWeakTARaw A).numClocks)) ∈
        (ρ'.edges j).guard := by
      rw [hce_grd, mem_toConstraint_iff]
      exact ⟨⟨A.numClocks + 1, .eq, 1⟩, List.mem_singleton_self _, rfl, rfl, rfl⟩
    have hsat := hdisc.2.2.2.1 _ hz_in
    have hv := congrFun hdel.2.1 zClk
    simpa [CompOp.eval_def, hv, shiftVal_def] using hsat
  -- Hence `loc_m = 6L + 1` can only happen at `m = ρ'.len - 1`
  have hwait_only_penult : ∀ (j : Fin ρ'.len),
      (ρ'.configs j.castSucc).loc.val = 6 * A.numLocs + 1 → j.val + 1 = ρ'.len := by
    intro j hj
    have hnext2 := (hwait_next j hj).1
    by_contra hne
    have hj1 : j.val + 1 < ρ'.len := by omega
    have hlt := hnonfin_lt2 ⟨j.val + 1, hj1⟩
    have heq : (⟨j.val + 1, hj1⟩ : Fin ρ'.len).castSucc = j.succ := Fin.ext rfl
    rw [heq] at hlt
    omega
  -- Helper: any edge entering `6L + 1`, `6L + 2`, or `6L + 3` must be in `fullToWeakWaitEdges`
  have hwait_in : ∀ (j : Fin ρ'.len) (t : ℕ), 6 * A.numLocs < t →
      (ρ'.configs j.succ).loc.val = t →
      ∃ ce ∈ fullToWeakWaitEdges A,
        ce.toEdge? (fullToWeakTARaw A).numActions (fullToWeakTARaw A).numLocs
          (fullToWeakTARaw A).numClocks = some (ρ'.edges j) ∧
        ce.src = (ρ'.configs j.castSucc).loc.val ∧ ce.dst = t := by
    intro j t ht hdst_t
    rcases ρ'.steps j with ⟨_, hdel, hdisc⟩
    obtain ⟨ce, hce_mem, hce_eq⟩ := hdisc.1
    obtain ⟨hce_src, hce_dst, _, _, _, _⟩ := ConcreteEdge.toEdge?_eq_some hce_eq
    have hsrc : ce.src = (ρ'.configs j.castSucc).loc.val :=
      hce_src.symm.trans (congrArg Fin.val (hdisc.2.1.trans hdel.1))
    have hdst : ce.dst = t :=
      (hce_dst.symm.trans (congrArg Fin.val hdisc.2.2.1)).trans hdst_t
    refine ⟨ce, ?_, hce_eq, hsrc, hdst⟩
    simp only [fullToWeakTARaw_def, List.mem_append] at hce_mem
    rcases hce_mem with ((h1 | h2) | h3) | h4
    · exfalso
      simp only [fullToWeakEntryEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at h1
      rcases h1 with (rfl | rfl) | hpub
      · dsimp at hdst; split_ifs at hdst <;> omega
      · dsimp at hdst; split_ifs at hdst <;> omega
      · split_ifs at hpub
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
          rcases hpub with rfl | rfl <;> (dsimp at hdst; omega)
        · simp at hpub
    · exfalso
      simp only [fullToWeakSelfLoops_def, List.mem_map, List.mem_range] at h2
      rcases h2 with ⟨q, hq, rfl⟩; dsimp at hdst; omega
    · exfalso
      simp only [fullToWeakOrigEdges_def, List.mem_flatMap, List.mem_filter,
        fullToWeakExpandEdge_def,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with ⟨e0, ⟨he0, _⟩, hsub⟩
      have hd0 : e0.dst < A.numLocs := by
        have h := hw
        simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
          List.all_eq_true, ConcreteEdge.wellFormedBool_def, decide_eq_true_eq] at h
        exact (h.1.2 e0 he0).1.1.1.2
      rcases hsub with (rfl | rfl | rfl | rfl) | hpub
      · dsimp at hdst; split_ifs at hdst <;> omega
      · dsimp at hdst; omega
      · dsimp at hdst; split_ifs at hdst <;> omega
      · dsimp at hdst; omega
      · split_ifs at hpub
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpub
          rcases hpub with rfl | rfl <;> (dsimp at hdst; omega)
        · simp at hpub
    · exact h4
  -- `ρ'.len ≥ 2` since `0` is at `6L` and `last` is at `6L + 2` or `6L + 3`
  have hlen_ge1 : 1 ≤ ρ'.len := by
    by_contra h0
    have hl0 : ρ'.len = 0 := by omega
    have h0eq : (Fin.last ρ'.len : Fin (ρ'.len + 1)) = 0 := Fin.ext (by simp [hl0])
    rw [h0eq, ρ'.init_eq] at hfin_cases
    change 6 * A.numLocs = 6 * A.numLocs + 2 ∨ 6 * A.numLocs = 6 * A.numLocs + 3 at hfin_cases
    omega
  have hlen_ge2 : 2 ≤ ρ'.len := by
    by_contra hlt2
    have hl1 : ρ'.len = 1 := by omega
    let i0 : Fin ρ'.len := ⟨0, by omega⟩
    have hi0_succ : i0.succ = Fin.last ρ'.len := Fin.ext (by dsimp [i0]; omega)
    rcases hfin_cases with hf2 | hf3
    · obtain ⟨ce, hce, _, hsrc, _⟩ := hwait_in i0 (6 * A.numLocs + 2) (by omega) (hi0_succ ▸ hf2)
      have hsrc0 : ce.src = 6 * A.numLocs := hsrc.trans (by
        have h0 : i0.castSucc = 0 := rfl; rw [h0, ρ'.init_eq]; rfl)
      simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_singleton] at hce
      rcases hce with ((((⟨l, hl, rfl⟩ | ⟨l, ⟨hl, _⟩, rfl⟩) | ⟨l, ⟨hl, _⟩, rfl⟩) |
          ⟨l, hl, rfl⟩) | rfl) <;> (try have := hfin_lt l hl) <;> (dsimp at hsrc0; omega)
    · obtain ⟨ce, hce, _, hsrc, _⟩ := hwait_in i0 (6 * A.numLocs + 3) (by omega) (hi0_succ ▸ hf3)
      have hsrc0 : ce.src = 6 * A.numLocs := hsrc.trans (by
        have h0 : i0.castSucc = 0 := rfl; rw [h0, ρ'.init_eq]; rfl)
      simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_singleton] at hce
      rcases hce with ((((⟨l, hl, rfl⟩ | ⟨l, ⟨hl, _⟩, rfl⟩) | ⟨l, ⟨hl, _⟩, rfl⟩) |
          ⟨l, hl, rfl⟩) | rfl) <;> (try have := hfin_lt l hl) <;> (dsimp at hsrc0; omega)
  have hdiv : ∀ (b x : ℕ), x < A.numLocs → (b * A.numLocs + x) / A.numLocs = b :=
    fun b x hx ↦ by rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hx, add_zero]
  have hmod : ∀ (b x : ℕ), x < A.numLocs → (b * A.numLocs + x) % A.numLocs = x :=
    fun b x hx ↦ by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  rcases hfin_cases with hf2 | hf3
  · -- Case B: ends at `6L + 2` (`finalSink1`), via `6L + 1` (`waitLoc`), from block `1` or `5`
    let iLast : Fin ρ'.len := ⟨ρ'.len - 1, by omega⟩
    have hiLast_succ : iLast.succ = Fin.last ρ'.len := Fin.ext (by dsimp [iLast]; omega)
    obtain ⟨ceL, hceL_mem, hceL_eq, hceL_src, hceL_dst⟩ :=
      hwait_in iLast (6 * A.numLocs + 2) (by omega) (hiLast_succ ▸ hf2)
    have hpenult_wait : (ρ'.configs iLast.castSucc).loc.val = 6 * A.numLocs + 1 := by
      simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_singleton] at hceL_mem
      rcases hceL_mem with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl)
      · dsimp at hceL_dst; omega
      · dsimp at hceL_dst; omega
      · dsimp at hceL_dst; omega
      · dsimp at hceL_dst; omega
      · exact hceL_src.symm
    have hwait_delay := (hwait_next iLast hpenult_wait).2
    have hlen_ge3 : 3 ≤ ρ'.len := by
      by_contra hlt3
      have hl2 : ρ'.len = 2 := by omega
      let i0 : Fin ρ'.len := ⟨0, by omega⟩
      have hi0_succ : i0.succ = iLast.castSucc := Fin.ext (by dsimp [i0, iLast]; omega)
      obtain ⟨ce0, hce0, _, hsrc0, _⟩ :=
        hwait_in i0 (6 * A.numLocs + 1) (by omega) (hi0_succ ▸ hpenult_wait)
      have hsrc0' : ce0.src = 6 * A.numLocs := hsrc0.trans (by
        have h0 : i0.castSucc = 0 := rfl; rw [h0, ρ'.init_eq]; rfl)
      simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_singleton] at hce0
      rcases hce0 with ((((⟨l, hl, rfl⟩ | ⟨l, ⟨hl, _⟩, rfl⟩) | ⟨l, ⟨hl, _⟩, rfl⟩) |
          ⟨l, hl, rfl⟩) | rfl) <;> (try have := hfin_lt l hl) <;> (dsimp at hsrc0'; omega)
    let iPen : Fin ρ'.len := ⟨ρ'.len - 2, by omega⟩
    have hiPen_succ : iPen.succ = iLast.castSucc := Fin.ext (by dsimp [iPen, iLast]; omega)
    obtain ⟨ceP, hceP_mem, hceP_eq, hceP_src, hceP_dst⟩ :=
      hwait_in iPen (6 * A.numLocs + 1) (by omega) (hiPen_succ ▸ hpenult_wait)
    have hceP_info : ceP.guard = [⟨A.numClocks + 1, .eq, 0⟩] ∧ ceP.reset = [] ∧
        ∃ l ∈ A.finalLocs, ceP.src = A.numLocs + l ∨ ceP.src = 5 * A.numLocs + l := by
      simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_singleton] at hceP_mem
      rcases hceP_mem with
        ((((⟨l, hl, rfl⟩ | ⟨l, ⟨hl, _⟩, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl)
      · exact ⟨rfl, rfl, l, hl, Or.inl rfl⟩
      · exact ⟨rfl, rfl, l, hl, Or.inr rfl⟩
      · dsimp at hceP_dst; omega
      · dsimp at hceP_dst; omega
      · dsimp at hceP_dst; omega
    obtain ⟨hceP_grd, hceP_rst, l_f, hl_f_fin, hceP_br⟩ := hceP_info
    have hblk_pen : ∀ m (hm : m ≤ ρ'.len - 2), 1 ≤ m →
        (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩).loc.val < 6 * A.numLocs := by
      intro m hm hm1
      have hlt2 := hnonfin_lt2 ⟨m, by omega⟩
      have hne0 := hno_in_init ⟨m - 1, by omega⟩
      have hsucc_m : (⟨m - 1, by omega⟩ : Fin ρ'.len).succ =
          ⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩ := Fin.ext (by dsimp; omega)
      rw [hsucc_m] at hne0
      have hne1 : (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩).loc.val ≠
          6 * A.numLocs + 1 := fun h1 ↦ by
        have := hwait_only_penult ⟨m, by omega⟩ h1; dsimp at this; omega
      change (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩).loc.val < 6 * A.numLocs + 2
        at hlt2
      omega
    obtain ⟨_, _, _, ρ, _, hloc_p, hnonfin_p, _, hz_eq_p, _, hpriv_p, hpub_p, hpriv_iff_p,
      hact_p⟩ := project_prefix_fullToWeak hw ρ' (ρ'.len - 2) (by omega) (by omega) hblk_pen
    rcases ρ'.steps iPen with ⟨cMidP, hdelP, hdiscP⟩
    obtain ⟨_, _, hgrdP, hrstP, _, _⟩ := ConcreteEdge.toEdge?_eq_some hceP_eq
    have hz_pen : (ρ'.configs iPen.castSucc).val zClk = 0 ∧ ρ'.delays iPen = 0 := by
      have hz_in : (⟨zClk, .eq, 0⟩ : AtomicConstraint (Fin (fullToWeakTARaw A).numClocks)) ∈
          (ρ'.edges iPen).guard := by
        rw [hgrdP, hceP_grd, mem_toConstraint_iff]
        exact ⟨⟨A.numClocks + 1, .eq, 0⟩, List.mem_singleton_self _, rfl, rfl, rfl⟩
      have hsat := hdiscP.2.2.2.1 _ hz_in
      have hv : cMidP.val zClk = (ρ'.configs iPen.castSucc).val zClk + ρ'.delays iPen :=
        congrFun hdelP.2.1 zClk
      rw [CompOp.eval_def, hv, Nat.cast_zero, add_eq_zero] at hsat
      exact hsat
    have hz_wait : (ρ'.configs iLast.castSucc).val zClk = 0 := by
      have hnr : zClk ∉ (ρ'.edges iPen).reset := by rw [hrstP, hceP_rst]; simp
      have h1 := hdiscP.2.2.2.2.2 zClk hnr
      have h2 := congrFun hdelP.2.1 zClk
      rw [← hiPen_succ, h1, h2, shiftVal_apply, hz_pen.1, hz_pen.2, add_zero]
    have hd_last : ρ'.delays iLast = 1 := by
      rw [hz_wait, zero_add] at hwait_delay; exact hwait_delay
    have hiPen_cs : iPen.castSucc = ⟨ρ'.len - 2, Nat.lt_succ_of_le (by omega)⟩ := rfl
    have hdur_eq : ρ'.duration = timeSlice ρ.duration + 1 := by
      rw [← Run.timeAt_last, ← hiLast_succ, Run.timeAt_succ, ← hiPen_succ, Run.timeAt_succ,
        hz_pen.2, add_zero, hd_last, hiPen_cs, ← hz_eq_p (hiPen_cs ▸ hz_pen.1)]
    have hl_f_lt : l_f < A.numLocs := hfin_lt l_f hl_f_fin
    have hfin_ρ : (ρ.configs (Fin.last ρ.len)).loc ∈ (A.toTA hw).final := by
      change (ρ.configs (Fin.last ρ.len)).loc.val ∈ A.finalLocs
      rw [hloc_p]
      change (ρ'.configs iPen.castSucc).loc.val % A.numLocs ∈ A.finalLocs
      rw [← hceP_src]
      rcases hceP_br with h1 | h5
      · rw [h1, show A.numLocs + l_f = 1 * A.numLocs + l_f by omega, hmod 1 l_f hl_f_lt]
        exact hl_f_fin
      · rw [h5, hmod 5 l_f hl_f_lt]; exact hl_f_fin
    have hpriv_all : ρ'.isPrivate ↔ (ρ'.configs iPen.castSucc).loc.val / A.numLocs < 3 := by
      rw [hiPen_cs, ← hpriv_iff_p]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hle : j.val ≤ ρ'.len - 2
        · exact ⟨j.val, hle, hj⟩
        · exfalso
          have hcase : j = iLast.castSucc ∨ j = Fin.last ρ'.len := by
            have hjlt := j.isLt
            by_cases h1 : j.val = ρ'.len - 1
            · exact Or.inl (Fin.ext (by simp only [Fin.val_castSucc, iLast]; exact h1))
            · exact Or.inr (Fin.ext (by simp only [Fin.val_last]; omega))
          rcases hcase with rfl | rfl
          · change (ρ'.configs iLast.castSucc).loc.val ∈ List.range (3 * A.numLocs) at hj
            rw [hpenult_wait, List.mem_range] at hj; omega
          · change (ρ'.configs (Fin.last ρ'.len)).loc.val ∈ List.range (3 * A.numLocs) at hj
            rw [hf2, List.mem_range] at hj; omega
      · rintro ⟨m, hm, hmp⟩; exact ⟨⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩, hmp⟩
    refine ⟨ρ.toRun hfin_ρ hnonfin_p, ⟨?_, ?_⟩, ?_⟩
    · intro hp'
      left
      refine ⟨?_, hdur_eq⟩
      have hlt3 := hpriv_all.mp hp'
      have hdiv_eq : (ρ'.configs iPen.castSucc).loc.val / A.numLocs = 1 := by
        rw [← hceP_src] at hlt3 ⊢
        rcases hceP_br with h1 | h5
        · rw [h1, show A.numLocs + l_f = 1 * A.numLocs + l_f by omega, hdiv 1 l_f hl_f_lt]
        · rw [h5, hdiv 5 l_f hl_f_lt] at hlt3; omega
      exact hpriv_p (Or.inl hdiv_eq)
    · intro hnp'
      right
      refine ⟨?_, hdur_eq⟩
      have hge3 : ¬ (ρ'.configs iPen.castSucc).loc.val / A.numLocs < 3 :=
        fun h ↦ hnp' (hpriv_all.mpr h)
      have hdiv_eq : (ρ'.configs iPen.castSucc).loc.val / A.numLocs = 5 := by
        rw [← hceP_src] at hge3 ⊢
        rcases hceP_br with h1 | h5
        · rw [h1, show A.numLocs + l_f = 1 * A.numLocs + l_f by omega, hdiv 1 l_f hl_f_lt] at hge3
          omega
        · rw [h5, hdiv 5 l_f hl_f_lt]
      exact hpub_p (Or.inr hdiv_eq)
    · intro j act hact
      obtain ⟨i', _, hact_i', ht_i'⟩ := hact_p j act hact
      exact ⟨i', hact_i', ht_i'⟩
  · -- Case A: ends at `6L + 3` (`finalSink0`), preceded by block `2` or `4` at `z = 0`
    let iLast : Fin ρ'.len := ⟨ρ'.len - 1, by omega⟩
    have hiLast_succ : iLast.succ = Fin.last ρ'.len := Fin.ext (by dsimp [iLast]; omega)
    obtain ⟨ceL, hceL_mem, hceL_eq, hceL_src, hceL_dst⟩ :=
      hwait_in iLast (6 * A.numLocs + 3) (by omega) (hiLast_succ ▸ hf3)
    have hceL_info : ceL.guard = [⟨A.numClocks + 1, .eq, 0⟩] ∧
        ∃ l ∈ A.finalLocs, ceL.src = 2 * A.numLocs + l ∨ ceL.src = 4 * A.numLocs + l := by
      simp only [fullToWeakWaitEdges_def, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_singleton] at hceL_mem
      rcases hceL_mem with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨l, ⟨hl, _⟩, rfl⟩) |
          ⟨l, hl, rfl⟩) | rfl)
      · dsimp at hceL_dst; omega
      · dsimp at hceL_dst; omega
      · exact ⟨rfl, l, hl, Or.inl rfl⟩
      · exact ⟨rfl, l, hl, Or.inr rfl⟩
      · dsimp at hceL_dst; omega
    obtain ⟨hceL_grd, l_f, hl_f_fin, hceL_br⟩ := hceL_info
    have hblk_pen : ∀ m (hm : m ≤ ρ'.len - 1), 1 ≤ m →
        (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩).loc.val < 6 * A.numLocs := by
      intro m hm hm1
      have hlt2 := hnonfin_lt2 ⟨m, by omega⟩
      have hne0 := hno_in_init ⟨m - 1, by omega⟩
      have hsucc_m : (⟨m - 1, by omega⟩ : Fin ρ'.len).succ =
          ⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩ := Fin.ext (by dsimp; omega)
      rw [hsucc_m] at hne0
      have hne1 : (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩).loc.val ≠
          6 * A.numLocs + 1 := fun h1 ↦ by
        have hlast_eq : m + 1 = ρ'.len := hwait_only_penult ⟨m, by omega⟩ h1
        have h2 := (hwait_next ⟨m, by omega⟩ h1).1
        have hsucc_last : (⟨m, by omega⟩ : Fin ρ'.len).succ = Fin.last ρ'.len :=
          Fin.ext (by dsimp; omega)
        rw [hsucc_last] at h2
        omega
      change (ρ'.configs ⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩).loc.val < 6 * A.numLocs + 2
        at hlt2
      omega
    obtain ⟨_, _, _, ρ, _, hloc_p, hnonfin_p, _, hz_eq_p, _, hpriv_p, hpub_p, hpriv_iff_p,
      hact_p⟩ := project_prefix_fullToWeak hw ρ' (ρ'.len - 1) (by omega) (by omega) hblk_pen
    rcases ρ'.steps iLast with ⟨cMidL, hdelL, hdiscL⟩
    obtain ⟨_, _, hgrdL, _, _, _⟩ := ConcreteEdge.toEdge?_eq_some hceL_eq
    have hz_last : (ρ'.configs iLast.castSucc).val zClk = 0 ∧ ρ'.delays iLast = 0 := by
      have hz_in : (⟨zClk, .eq, 0⟩ : AtomicConstraint (Fin (fullToWeakTARaw A).numClocks)) ∈
          (ρ'.edges iLast).guard := by
        rw [hgrdL, hceL_grd, mem_toConstraint_iff]
        exact ⟨⟨A.numClocks + 1, .eq, 0⟩, List.mem_singleton_self _, rfl, rfl, rfl⟩
      have hsat := hdiscL.2.2.2.1 _ hz_in
      have hv : cMidL.val zClk = (ρ'.configs iLast.castSucc).val zClk + ρ'.delays iLast :=
        congrFun hdelL.2.1 zClk
      rw [CompOp.eval_def, hv, Nat.cast_zero, add_eq_zero] at hsat
      exact hsat
    have hiLast_cs : iLast.castSucc = ⟨ρ'.len - 1, Nat.lt_succ_of_le (by omega)⟩ := rfl
    have hdur_eq : ρ'.duration = timeSlice ρ.duration := by
      rw [← Run.timeAt_last, ← hiLast_succ, Run.timeAt_succ, hz_last.2, add_zero,
        hiLast_cs, ← hz_eq_p (hiLast_cs ▸ hz_last.1)]
    have hl_f_lt : l_f < A.numLocs := hfin_lt l_f hl_f_fin
    have hfin_ρ : (ρ.configs (Fin.last ρ.len)).loc ∈ (A.toTA hw).final := by
      change (ρ.configs (Fin.last ρ.len)).loc.val ∈ A.finalLocs
      rw [hloc_p]
      change (ρ'.configs iLast.castSucc).loc.val % A.numLocs ∈ A.finalLocs
      rw [← hceL_src]
      rcases hceL_br with h2 | h4
      · rw [h2, hmod 2 l_f hl_f_lt]; exact hl_f_fin
      · rw [h4, hmod 4 l_f hl_f_lt]; exact hl_f_fin
    have hpriv_all : ρ'.isPrivate ↔ (ρ'.configs iLast.castSucc).loc.val / A.numLocs < 3 := by
      rw [hiLast_cs, ← hpriv_iff_p]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hle : j.val ≤ ρ'.len - 1
        · exact ⟨j.val, hle, hj⟩
        · exfalso
          have hlast : j = Fin.last ρ'.len :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          subst hlast
          change (ρ'.configs (Fin.last ρ'.len)).loc.val ∈ List.range (3 * A.numLocs) at hj
          rw [hf3, List.mem_range] at hj; omega
      · rintro ⟨m, hm, hmp⟩; exact ⟨⟨m, Nat.lt_succ_of_le (hm.trans (by omega))⟩, hmp⟩
    refine ⟨ρ.toRun hfin_ρ hnonfin_p, ⟨?_, ?_⟩, ?_⟩
    · intro hp'
      right
      refine ⟨?_, hdur_eq⟩
      have hlt3 := hpriv_all.mp hp'
      have hdiv_eq : (ρ'.configs iLast.castSucc).loc.val / A.numLocs = 2 := by
        rw [← hceL_src] at hlt3 ⊢
        rcases hceL_br with h2 | h4
        · rw [h2, hdiv 2 l_f hl_f_lt]
        · rw [h4, hdiv 4 l_f hl_f_lt] at hlt3; omega
      exact hpub_p (Or.inl hdiv_eq)
    · intro hnp'
      left
      refine ⟨?_, hdur_eq⟩
      have hge3 : ¬ (ρ'.configs iLast.castSucc).loc.val / A.numLocs < 3 :=
        fun h ↦ hnp' (hpriv_all.mpr h)
      have hdiv_eq : (ρ'.configs iLast.castSucc).loc.val / A.numLocs = 4 := by
        rw [← hceL_src] at hge3 ⊢
        rcases hceL_br with h2 | h4
        · rw [h2, hdiv 2 l_f hl_f_lt] at hge3; omega
        · rw [h4, hdiv 4 l_f hl_f_lt]
      exact hpriv_p (Or.inr hdiv_eq)
    · intro j act hact
      obtain ⟨i', _, hact_i', ht_i'⟩ := hact_p j act hact
      exact ⟨i', hact_i', ht_i'⟩

/-! ### Duration identities and Proposition 1 (full → weak) -/

/-- Exact private and public duration sets of `fullToWeakTARaw A` under any sequential strategy
`σ'`, expressed in terms of `σ = unscaleStrategy σ'`. -/
theorem fullToWeakTARaw_durations_under {A : ConcreteTA} (hw : A.WellFormed)
    (σ' : SequentialStrategy (Fin A.numActions)) :
    privDurationsUnder ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)) σ' =
      ((fun d ↦ timeSlice d + 1) '' privDurationsUnder (A.toTA hw) (unscaleStrategy σ')) ∪
      (timeSlice '' pubDurationsUnder (A.toTA hw) (unscaleStrategy σ')) ∧
    pubDurationsUnder ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)) σ' =
      (timeSlice '' privDurationsUnder (A.toTA hw) (unscaleStrategy σ')) ∪
      ((fun d ↦ timeSlice d + 1) '' pubDurationsUnder (A.toTA hw) (unscaleStrategy σ')) := by
  constructor
  · ext d
    constructor
    · rintro ⟨ρ', hcompat', hpriv', rfl⟩
      obtain ⟨ρ, ⟨hp, _⟩, hmap⟩ := project_run_fullToWeak hw ρ'
      have hcompat := isCompatible_unscale_of_timeSlice_map hmap hcompat'
      rcases hp hpriv' with ⟨hρp, hdur⟩ | ⟨hρnp, hdur⟩
      · exact Or.inl ⟨ρ.duration, ⟨ρ, hcompat, hρp, rfl⟩, hdur.symm⟩
      · exact Or.inr ⟨ρ.duration, ⟨ρ, hcompat, hρnp, rfl⟩, hdur.symm⟩
    · rintro (⟨t, ⟨ρ, hcompat, hρp, rfl⟩, rfl⟩ | ⟨t, ⟨ρ, hcompat, hρnp, rfl⟩, rfl⟩)
      · obtain ⟨ρ', hdur', hpriv', hmap⟩ :=
          lift_run_fullToWeak hw ρ 0 ⟨fun _ ↦ hρp, fun h ↦ by simp at h⟩
        refine ⟨ρ', isCompatible_of_timeSlice_map hmap hcompat, hpriv'.mpr (Or.inl rfl), ?_⟩
        simpa using hdur'
      · obtain ⟨ρ', hdur', hpriv', hmap⟩ :=
          lift_run_fullToWeak hw ρ 1 ⟨fun h ↦ by simp at h, fun _ ↦ hρnp⟩
        refine ⟨ρ', isCompatible_of_timeSlice_map hmap hcompat, hpriv'.mpr (Or.inr rfl), ?_⟩
        simpa using hdur'
  · ext d
    constructor
    · rintro ⟨ρ', hcompat', hnp', rfl⟩
      obtain ⟨ρ, ⟨_, hnp⟩, hmap⟩ := project_run_fullToWeak hw ρ'
      have hcompat := isCompatible_unscale_of_timeSlice_map hmap hcompat'
      rcases hnp hnp' with ⟨hρp, hdur⟩ | ⟨hρnp, hdur⟩
      · exact Or.inl ⟨ρ.duration, ⟨ρ, hcompat, hρp, rfl⟩, hdur.symm⟩
      · exact Or.inr ⟨ρ.duration, ⟨ρ, hcompat, hρnp, rfl⟩, hdur.symm⟩
    · rintro (⟨t, ⟨ρ, hcompat, hρp, rfl⟩, rfl⟩ | ⟨t, ⟨ρ, hcompat, hρnp, rfl⟩, rfl⟩)
      · obtain ⟨ρ', hdur', hpriv', hmap⟩ :=
          lift_run_fullToWeak hw ρ 2 ⟨fun _ ↦ hρp, fun h ↦ by simp at h⟩
        refine ⟨ρ', isCompatible_of_timeSlice_map hmap hcompat, fun hp ↦ by
          have := hpriv'.mp hp; simp at this, ?_⟩
        simpa using hdur'
      · obtain ⟨ρ', hdur', hpriv', hmap⟩ :=
          lift_run_fullToWeak hw ρ 3 ⟨fun h ↦ by simp at h, fun _ ↦ hρnp⟩
        refine ⟨ρ', isCompatible_of_timeSlice_map hmap hcompat, fun hp ↦ by
          have := hpriv'.mp hp; simp at this, ?_⟩
        simpa using hdur'

/-- Uncontrolled private and public duration sets of `fullToWeakTARaw A`. -/
theorem fullToWeakTARaw_durations {A : ConcreteTA} (hw : A.WellFormed) :
    privDurations ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)) =
      ((fun d ↦ timeSlice d + 1) '' privDurations (A.toTA hw)) ∪
      (timeSlice '' pubDurations (A.toTA hw)) ∧
    pubDurations ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)) =
      (timeSlice '' privDurations (A.toTA hw)) ∪
      ((fun d ↦ timeSlice d + 1) '' pubDurations (A.toTA hw)) := by
  constructor
  · ext d
    constructor
    · rintro ⟨ρ', hpriv', rfl⟩
      obtain ⟨ρ, ⟨hp, _⟩, _⟩ := project_run_fullToWeak hw ρ'
      rcases hp hpriv' with ⟨hρp, hdur⟩ | ⟨hρnp, hdur⟩
      · exact Or.inl ⟨ρ.duration, ⟨ρ, hρp, rfl⟩, hdur.symm⟩
      · exact Or.inr ⟨ρ.duration, ⟨ρ, hρnp, rfl⟩, hdur.symm⟩
    · rintro (⟨t, ⟨ρ, hρp, rfl⟩, rfl⟩ | ⟨t, ⟨ρ, hρnp, rfl⟩, rfl⟩)
      · obtain ⟨ρ', hdur', hpriv', _⟩ :=
          lift_run_fullToWeak hw ρ 0 ⟨fun _ ↦ hρp, fun h ↦ by simp at h⟩
        exact ⟨ρ', hpriv'.mpr (Or.inl rfl), by simpa using hdur'⟩
      · obtain ⟨ρ', hdur', hpriv', _⟩ :=
          lift_run_fullToWeak hw ρ 1 ⟨fun h ↦ by simp at h, fun _ ↦ hρnp⟩
        exact ⟨ρ', hpriv'.mpr (Or.inr rfl), by simpa using hdur'⟩
  · ext d
    constructor
    · rintro ⟨ρ', hnp', rfl⟩
      obtain ⟨ρ, ⟨_, hnp⟩, _⟩ := project_run_fullToWeak hw ρ'
      rcases hnp hnp' with ⟨hρp, hdur⟩ | ⟨hρnp, hdur⟩
      · exact Or.inl ⟨ρ.duration, ⟨ρ, hρp, rfl⟩, hdur.symm⟩
      · exact Or.inr ⟨ρ.duration, ⟨ρ, hρnp, rfl⟩, hdur.symm⟩
    · rintro (⟨t, ⟨ρ, hρp, rfl⟩, rfl⟩ | ⟨t, ⟨ρ, hρnp, rfl⟩, rfl⟩)
      · obtain ⟨ρ', hdur', hpriv', _⟩ :=
          lift_run_fullToWeak hw ρ 2 ⟨fun _ ↦ hρp, fun h ↦ by simp at h⟩
        exact ⟨ρ', fun hp ↦ by have := hpriv'.mp hp; simp at this, by simpa using hdur'⟩
      · obtain ⟨ρ', hdur', hpriv', _⟩ :=
          lift_run_fullToWeak hw ρ 3 ⟨fun h ↦ by simp at h, fun _ ↦ hρnp⟩
        exact ⟨ρ', fun hp ↦ by have := hpriv'.mp hp; simp at this, by simpa using hdur'⟩

/-- Set-algebra characterization: `(S₁ + 1) ∪ S₂ ⊆ S₁ ∪ (S₂ + 1)` on `timeSlice` images holds iff
the underlying sets are equal. -/
private theorem timeSlice_swap_subset_iff (D₁ D₂ : Set ℝ≥0) :
    (((fun d ↦ timeSlice d + 1) '' D₁) ∪ (timeSlice '' D₂) ⊆
      (timeSlice '' D₁) ∪ ((fun d ↦ timeSlice d + 1) '' D₂)) ↔ D₁ = D₂ := by
  constructor
  · intro hsub
    ext t
    constructor
    · intro ht1
      rcases hsub (Or.inl ⟨t, ht1, rfl⟩) with ⟨t', _, heq⟩ | ⟨t', ht2, heq⟩
      · exact (timeSlice_ne_add_one t' t heq).elim
      · have hts : timeSlice t' = timeSlice t := add_right_cancel heq
        exact (timeSlice_injective hts) ▸ ht2
    · intro ht2
      rcases hsub (Or.inr ⟨t, ht2, rfl⟩) with ⟨t', ht1, heq⟩ | ⟨t', _, heq⟩
      · exact (timeSlice_injective heq) ▸ ht1
      · exact (timeSlice_ne_add_one t t' heq.symm).elim
  · rintro rfl
    exact Set.union_comm _ _ |>.subset

/-- Correctness of `fullToWeakTA` for controlled ET-opacity. -/
theorem mem_controlledWeak_fullToWeakTA_iff (A : ConcreteTA) :
    fullToWeakTA A ∈ ControlledWeakETOpacity ↔ A ∈ ControlledFullETOpacity := by
  by_cases hw : A.WellFormed
  · have heq : fullToWeakTA A = fullToWeakTARaw A := by
      have hwB : A.wellFormedBool = true := hw
      simp only [fullToWeakTA_def, hwB, ↓reduceIte]
    rw [heq]
    constructor
    · rintro ⟨_, σ', hweak⟩
      refine ⟨hw, unscaleStrategy σ', ?_⟩
      obtain ⟨hpriv, hpub⟩ := fullToWeakTARaw_durations_under hw σ'
      dsimp only [WeaklyETOpaqueUnder_def] at hweak
      rw [hpriv, hpub] at hweak
      exact (timeSlice_swap_subset_iff _ _).mp hweak
    · rintro ⟨_, σ, hfull⟩
      refine ⟨fullToWeakTARaw_wellFormed hw, rescaleStrategy σ, ?_⟩
      obtain ⟨hpriv, hpub⟩ := fullToWeakTARaw_durations_under hw (rescaleStrategy σ)
      dsimp only [WeaklyETOpaqueUnder_def]
      erw [hpriv, hpub]
      have hsub := (timeSlice_swap_subset_iff (privDurationsUnder (A.toTA hw) σ)
        (pubDurationsUnder (A.toTA hw) σ)).mpr hfull
      simpa [unscaleStrategy_rescaleStrategy] using hsub
  · constructor
    · rintro ⟨hw', _⟩
      exact (hw ((fullToWeakTA_wellFormed_iff A).mp hw')).elim
    · rintro ⟨hw', _⟩
      exact (hw hw').elim

/-- Correctness of `fullToWeakTA` for uncontrolled ET-opacity. -/
theorem mem_weak_fullToWeakTA_iff (A : ConcreteTA) :
    fullToWeakTA A ∈ WeakETOpacityTA ↔ A ∈ FullETOpacityTA := by
  by_cases hw : A.WellFormed
  · have heq : fullToWeakTA A = fullToWeakTARaw A := by
      have hwB : A.wellFormedBool = true := hw
      simp only [fullToWeakTA_def, hwB, ↓reduceIte]
    rw [heq]
    constructor
    · rintro ⟨_, hweak⟩
      refine ⟨hw, ?_⟩
      obtain ⟨hpriv, hpub⟩ := fullToWeakTARaw_durations hw
      dsimp only [WeaklyETOpaque_def] at hweak
      rw [hpriv, hpub] at hweak
      exact (timeSlice_swap_subset_iff _ _).mp hweak
    · rintro ⟨_, hfull⟩
      refine ⟨fullToWeakTARaw_wellFormed hw, ?_⟩
      obtain ⟨hpriv, hpub⟩ := fullToWeakTARaw_durations hw
      dsimp only [WeaklyETOpaque_def]
      rw [hpriv, hpub]
      exact (timeSlice_swap_subset_iff _ _).mpr hfull
  · constructor
    · rintro ⟨hw', _⟩
      exact (hw ((fullToWeakTA_wellFormed_iff A).mp hw')).elim
    · rintro ⟨hw', _⟩
      exact (hw hw').elim

/-- Proposition 1 (full → weak, controlled): `ControlledFullETOpacity` reduces in polynomial time
to `ControlledWeakETOpacity` (`ET-opacity.tex:1202-1284`). -/
theorem polyTimeReducible_controlledFull_controlledWeak :
    PolyTimeReducible encConcreteTA encConcreteTA
      ControlledFullETOpacity ControlledWeakETOpacity :=
  ⟨fullToWeakTA, computableInPolyTime_fullToWeakTA,
    fun A ↦ (mem_controlledWeak_fullToWeakTA_iff A).symm⟩

/-- Proposition 1 (full → weak, uncontrolled): `FullETOpacityTA` reduces in polynomial time to
`WeakETOpacityTA`. -/
theorem polyTimeReducible_full_weak :
    PolyTimeReducible encConcreteTA encConcreteTA FullETOpacityTA WeakETOpacityTA :=
  ⟨fullToWeakTA, computableInPolyTime_fullToWeakTA,
    fun A ↦ (mem_weak_fullToWeakTA_iff A).symm⟩

end Papers.arxiv_2610_15478
