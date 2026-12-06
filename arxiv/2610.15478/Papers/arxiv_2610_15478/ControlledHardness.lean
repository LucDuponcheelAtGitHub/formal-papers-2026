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

public import Papers.arxiv_2610_15478.ControlledHardnessB2
public import Papers.arxiv_2610_15478.RegExpHardness
public import Papers.arxiv_2610_15478.UpperBoundsControlled
public import Papers.arxiv_2610_15478.InterReducibility
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EXPSPACE-Completeness of Controlled Execution-Time Opacity (Theorem 2)

This module proves **Theorem 2** of Dépernet & Lefaucheux (`ET-opacity.tex:1653-1895`):
both controlled weak ET-opacity (`ControlledWeakETOpacity`) and controlled full ET-opacity
(`ControlledFullETOpacity`) are `EXPSPACE`-complete.

## Main results

* `diffTA_mem_controlledWeakETOpacity_iff`: `diffTA e ∈ ControlledWeakETOpacity ↔
  e ∈ RegExpDNFNonUniversal`.
* `controlledWeakETOpacity_EXPSPACEHard`: `EXPSPACEHard encConcreteTA ControlledWeakETOpacity`.
* `controlledWeakETOpacity_EXPSPACEComplete`: **Theorem 2 (weak)** —
  `EXPSPACEComplete encConcreteTA ControlledWeakETOpacity`.
* `controlledFullETOpacity_EXPSPACEComplete`: **Theorem 2 (full)** —
  `EXPSPACEComplete encConcreteTA ControlledFullETOpacity`.
-/

open scoped NNReal
open Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 6: Word Strategy `wordStrat` and Soundness of `B_0` & `B^2` -/

/-- Canonical strategy `σ_w` encoding a word `w` over `{0, ..., A - 1}`: enables `{w[i]}` at even
integer `2(i + 1)` (`i < |w|`), `{♯}` at `2(|w| + 1)`, and `∅` everywhere else. -/
private def wordStrat (A : ℕ) (w : List ℕ) : SequentialStrategy (Fin (A + 1)) where
  atNat n :=
    if n % 2 = 0 ∧ 1 ≤ n / 2 then
      if h : n / 2 - 1 < w.length then {a : Fin (A + 1) | a.val = w[n / 2 - 1]}
      else if n / 2 = w.length + 1 then {⟨A, by omega⟩}
      else ∅
    else ∅
  atOpen _ := [∅]
  atOpen_nonempty _ := List.cons_ne_nil _ _

private lemma wordStrat_validB1 {A : ℕ} {w : List ℕ} (hw : ∀ b ∈ w, b < A) :
    ValidB1Prefix A (wordStrat A w) (w.length + 1) := by
  refine ⟨by omega, fun i hi ↦ ?_, ?_⟩
  · have hi_lt : i < w.length := by omega
    refine ⟨w[i], hw _ (List.getElem_mem hi_lt), ?_⟩
    simp [wordStrat, hi_lt]
  · simp [wordStrat]

/-- Any controllable action enabled by `wordStrat A w` in a compatible run fires at an even integer
`2 * (p + 1)` (`p ≤ w.length`), with `a = w[p]` for `p < w.length` and `a = A` at `w.length`. -/
private lemma wordStrat_action_eq {e : RegExpDNF} {w : List ℕ}
    {ρ : Run (diffTA' e)} (hcomp : ρ.IsCompatible (wordStrat e.numChars w))
    {i : Fin ρ.len} {a : Fin (e.numChars + 1)} (hact : (ρ.edges i).action = some a) :
    ∃ p ≤ w.length,
      ρ.transitionTime i = ((2 * (p + 1) : ℕ) : ℝ≥0) ∧
      (∀ hp : p < w.length, a.val = w[p]) ∧
      (p = w.length → a.val = e.numChars) := by
  obtain ⟨hnat, hopen⟩ := (Run.isCompatible_iff_exists_monotone (wordStrat e.numChars w) ρ).mp hcomp
  let t := ρ.transitionTime i
  let n := Nat.floor t
  have hnt_le : (n : ℝ≥0) ≤ t := Nat.floor_le (by exact bot_le)
  have ht_lt : t < ((n + 1 : ℕ) : ℝ≥0) := by
    have h1 := Nat.lt_floor_add_one t
    simpa [n] using h1
  have ht_eq : t = (n : ℝ≥0) := by
    by_contra hne
    have hlt : (n : ℝ≥0) < t := lt_of_le_of_ne hnt_le (Ne.symm hne)
    obtain ⟨idx, _, hmem⟩ := hopen n
    have := hmem ⟨i, hlt, ht_lt⟩ a hact
    have h0 : (idx ⟨i, hlt, ht_lt⟩).val = 0 := by
      have hlt' := (idx ⟨i, hlt, ht_lt⟩).isLt
      simp only [wordStrat, List.length_singleton] at hlt'; omega
    have hmem0 : a ∈ ((wordStrat e.numChars w).atOpen n)[0]'(by simp [wordStrat]) := by
      simpa [h0] using this
    simp [wordStrat] at hmem0
  have hmem := hnat i a n hact ht_eq
  dsimp only [wordStrat] at hmem
  split_ifs at hmem with h1 h2 h3
  · refine ⟨n / 2 - 1, by omega, ?_, fun _ ↦ hmem, fun hp ↦ by omega⟩
    change t = _; rw [ht_eq]; exact_mod_cast (by omega : n = 2 * (n / 2 - 1 + 1))
  · simp only [Set.mem_singleton_iff] at hmem
    refine ⟨w.length, le_rfl, ?_, fun hp ↦ by omega, fun _ ↦ congrArg Fin.val hmem⟩
    change t = _; rw [ht_eq]; exact_mod_cast (by omega : n = 2 * (w.length + 1))
  · exact hmem.elim
  · exact hmem.elim

/-- Under `wordStrat e.numChars w`, NO run of `diffTA' e` can enter `B_0`. -/
private lemma b0_no_run_wordStrat {e : RegExpDNF} {w : List ℕ}
    (ρ : Run (diffTA' e)) (hcomp : ρ.IsCompatible (wordStrat e.numChars w))
    (hlen : 1 ≤ ρ.len) (hd0 : ρ.delays ⟨0, hlen⟩ = 0)
    (hval1 : (ρ.configs ⟨1, by omega⟩).val = zeroVal)
    (hloc1 : (ρ.configs ⟨1, by omega⟩).loc.val = 1) : False := by
  have htime_step : ∀ (j : ℕ) (hj : j + 1 < ρ.len),
      ρ.transitionTime ⟨j + 1, hj⟩ = ρ.transitionTime ⟨j, by omega⟩ + ρ.delays ⟨j + 1, hj⟩ := by
    intro j hj
    simp only [Run.transitionTime_def]
    have hsingle : ρ.delays ⟨j + 1, hj⟩ =
        ∑ k : Fin ρ.len, if ⟨j + 1, hj⟩ = k then ρ.delays k else 0 := by
      rw [Finset.sum_ite_eq Finset.univ ⟨j + 1, hj⟩ (fun k ↦ ρ.delays k)]; simp
    conv_rhs => rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : k.val ≤ j
    · have h3 : (⟨j + 1, hj⟩ : Fin ρ.len) ≠ k := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, show k.val ≤ j + 1 by omega, h3]
    · by_cases h2 : k.val = j + 1
      · have h3 : (⟨j + 1, hj⟩ : Fin ρ.len) = k := Fin.ext h2.symm
        simp [h1, show k.val ≤ j + 1 by omega, h3]
      · have h4 : (⟨j + 1, hj⟩ : Fin ρ.len) ≠ k := fun h ↦ h2 (congrArg Fin.val h).symm
        simp [h1, show ¬ k.val ≤ j + 1 by omega, h4]
  have ht0 : ρ.transitionTime ⟨0, hlen⟩ = 0 := by
    simp only [Run.transitionTime_def]
    have hfun : ∀ m : Fin ρ.len, (if m.val ≤ 0 then ρ.delays m else 0) =
        if ⟨0, hlen⟩ = m then ρ.delays m else 0 := by
      intro m; by_cases hm : m.val = 0
      · have hm_eq : (⟨0, hlen⟩ : Fin ρ.len) = m := Fin.ext hm.symm; simp [hm, hm_eq]
      · have hm_ne : (⟨0, hlen⟩ : Fin ρ.len) ≠ m := fun h ↦ hm (congrArg Fin.val h).symm
        simp [show ¬ m.val ≤ 0 by omega, hm_ne]
    rw [Finset.sum_congr rfl fun m _ ↦ hfun m, Finset.sum_ite_eq]; simp [hd0]
  -- Every config `k ≥ 1` stays in `B_0`, and never reaches `2` or `3`.
  have hinv : ∀ (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ ρ.len),
      ((ρ.configs ⟨k, by omega⟩).loc.val = 1 ∧
        (ρ.configs ⟨k, by omega⟩).val ⟨0, by omega⟩ = 0 ∧
        ∃ m : ℕ, ρ.transitionTime ⟨k - 1, by omega⟩ = ((2 * m : ℕ) : ℝ≥0)) ∨
      (∃ a ≤ e.numChars, (ρ.configs ⟨k, by omega⟩).loc.val = 4 + a ∧
        (ρ.configs ⟨k, by omega⟩).val ⟨0, by omega⟩ = 0 ∧
        ∃ p ≤ w.length,
          ρ.transitionTime ⟨k - 1, by omega⟩ = ((2 * (p + 1) : ℕ) : ℝ≥0) ∧
          (∀ hp : p < w.length, a = w[p]) ∧ (p = w.length → a = e.numChars)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0
        exact Or.inl ⟨hloc1, by rw [hval1]; rfl, ⟨0, by simpa using ht0⟩⟩
      · have hprev := ih (by omega) (by omega)
        obtain ⟨cMid, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, hguard, hres⟩⟩ := ρ.steps ⟨j, by omega⟩
        have hf := toEdge?_fields hto
        rcases hprev with ⟨hloc_j, hx0_j, m, ht_j⟩ |
          ⟨a, ha, hloc_j, hx0_j, p, hp, ht_j, ha_lt, ha_eq⟩
        · have hsrc_eq : ce.src = 1 := by rw [← hf.1, hsrc, hdel.1]; exact hloc_j
          have hb0 := (diff_edge_from_b0 hce (by omega) (by omega)).1
          simp only [b0Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hb0
          rcases hb0 with (rfl | rfl | rfl) | ⟨a', ha', (rfl | rfl) | ⟨_, _, rfl⟩⟩
          · dsimp only at hsrc_eq; omega
          · -- `1 → 1` (`x_0 = 2`, `none`, reset `0`)
            have hd_j : ρ.delays ⟨j, by omega⟩ = 2 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨j, by omega⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨j, by omega⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0_j
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have hx0' : (ρ.configs ⟨j + 1, by omega⟩).val ⟨0, by omega⟩ = 0 :=
              hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
            have ht' : ρ.transitionTime ⟨j, by omega⟩ = ((2 * (m + 1) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (j - 1) (by omega)
              have hidx : (⟨j - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨j, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1
              rw [h1, ht_j, hd_j]; push_cast; ring
            have hloc' : (ρ.configs ⟨j + 1, by omega⟩).loc.val = 1 := by
              have hidx : (⟨j + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨j, by omega⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]
            exact Or.inl ⟨hloc', hx0', ⟨m + 1, ht'⟩⟩
          · dsimp only at hsrc_eq; omega
          · -- `1 → 4 + a'` (`some a'`, reset `0`)
            rcases hf.2.2.2.2.2 a' rfl with ⟨ha'', hact_eq⟩
            obtain ⟨p', hp', ht', h1', h2'⟩ := wordStrat_action_eq hcomp hact_eq
            have hx0' : (ρ.configs ⟨j + 1, by omega⟩).val ⟨0, by omega⟩ = 0 :=
              hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
            have hloc' : (ρ.configs ⟨j + 1, by omega⟩).loc.val = 4 + a' := by
              have hidx : (⟨j + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨j, by omega⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]
            exact Or.inr ⟨a', by omega, hloc', hx0', p', hp', ht', h1', h2'⟩
          · -- `1 → 2` (`0 < x_0 < 2`, `some a'`): impossible!
            exfalso
            have hd_gt : (0 : ℝ≥0) < ρ.delays ⟨j, by omega⟩ := by
              have ha0 : (⟨⟨0, by omega⟩, .gt, 0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨j, by omega⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨j, by omega⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0_j
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_zero] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have hd_lt : ρ.delays ⟨j, by omega⟩ < 2 := by
              have ha0 : (⟨⟨0, by omega⟩, .lt, 2⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨j, by omega⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨j, by omega⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0_j
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            rcases hf.2.2.2.2.2 a' rfl with ⟨_, hact_eq⟩
            obtain ⟨p', _, ht', _, _⟩ := wordStrat_action_eq hcomp hact_eq
            have h1 := htime_step (j - 1) (by omega)
            have hidx : (⟨j - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at h1
            rw [ht_j, ht'] at h1
            have hgt : ((2 * m : ℕ) : ℝ≥0) < ((2 * (p' + 1) : ℕ) : ℝ≥0) := by
              rw [h1]; exact lt_add_of_pos_right _ hd_gt
            have hlt : ((2 * (p' + 1) : ℕ) : ℝ≥0) < ((2 * m + 2 : ℕ) : ℝ≥0) := by
              rw [h1]; push_cast; exact add_lt_add_right hd_lt _
            have hgt_n : 2 * m < 2 * (p' + 1) := by exact_mod_cast hgt
            have hlt_n : 2 * (p' + 1) < 2 * m + 2 := by exact_mod_cast hlt
            omega
          · dsimp only at hsrc_eq; omega
        · -- Currently at `4 + a`, `x_0 = 0`, `t = 2(p+1)`: the only outgoing edges are `some b`
          -- (`b ≠ a`, `x_0 = 0`), forcing `b = a` at the same timestamp `2(p+1)`, contradiction!
          exfalso
          have hsrc_eq : ce.src = 4 + a := by rw [← hf.1, hsrc, hdel.1]; exact hloc_j
          have hb0 := (diff_edge_from_b0 hce (by omega) (by omega)).1
          simp only [b0Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at hb0
          rcases hb0 with (rfl | rfl | rfl) | ⟨a', ha', (rfl | rfl) | ⟨b, ⟨hb, hba⟩, rfl⟩⟩
          · dsimp only at hsrc_eq; omega
          · dsimp only at hsrc_eq; omega
          · dsimp only at hsrc_eq; omega
          · dsimp only at hsrc_eq; omega
          · dsimp only at hsrc_eq; omega
          · have ha_eq' : a' = a := by dsimp only at hsrc_eq; omega
            subst ha_eq'
            have hd_j : ρ.delays ⟨j, by omega⟩ = 0 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨j, by omega⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨j, by omega⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0_j
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_zero] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            rcases hf.2.2.2.2.2 b rfl with ⟨_, hact_eq⟩
            obtain ⟨p', _, ht', hb_lt, hb_eq⟩ := wordStrat_action_eq hcomp hact_eq
            have h1 := htime_step (j - 1) (by omega)
            have hidx : (⟨j - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at h1
            rw [ht_j, hd_j, add_zero, ht'] at h1
            have hp_eq : p' = p := by
              have : 2 * (p' + 1) = 2 * (p + 1) := by exact_mod_cast h1
              omega
            subst p'
            by_cases hlt : p < w.length
            · exact hba ((hb_lt hlt).trans (ha_lt hlt).symm)
            · have hpeq : p = w.length := by omega
              exact hba ((hb_eq hpeq).trans (ha_eq hpeq).symm)
  have hlast := hinv ρ.len hlen le_rfl
  have hfin := (diff_final_iff e _).mp ρ.final_last
  rcases hlast with ⟨h1, _, _⟩ | ⟨a, ha, h4, _, _⟩ <;>
    (change _ at hfin; simp only [Fin.last] at hfin; omega)

/-- Soundness of `B^2` under `wordStrat e.numChars w`: any `wordStrat`-compatible run entering `B^2`
at branch `bIdx` implies `e.matches w`. -/
private lemma b2_run_wordStrat_matches {e : RegExpDNF} {w : List ℕ}
    (hw : ∀ b ∈ w, b < e.numChars)
    (ρ : Run (diffTA' e)) (hcomp : ρ.IsCompatible (wordStrat e.numChars w))
    (hlen : 1 ≤ ρ.len) (hd0 : ρ.delays ⟨0, hlen⟩ = 0)
    (hval1 : (ρ.configs ⟨1, by omega⟩).val = zeroVal)
    {bIdx : ℕ} (hb : bIdx < e.branches.length)
    (hloc1 : (ρ.configs ⟨1, by omega⟩).loc.val = branchBase e bIdx) :
    e.matches w := by
  let B := e.branches[bIdx]
  have hBmem : B ∈ e.branches := List.getElem_mem hb
  have hBlen : B.length ≤ (e.branches.map List.length).sum := branch_length_le_sum' hBmem
  have htime_step : ∀ (j : ℕ) (hj : j + 1 < ρ.len),
      ρ.transitionTime ⟨j + 1, hj⟩ = ρ.transitionTime ⟨j, by omega⟩ + ρ.delays ⟨j + 1, hj⟩ := by
    intro j hj
    simp only [Run.transitionTime_def]
    have hsingle : ρ.delays ⟨j + 1, hj⟩ =
        ∑ k : Fin ρ.len, if ⟨j + 1, hj⟩ = k then ρ.delays k else 0 := by
      rw [Finset.sum_ite_eq Finset.univ ⟨j + 1, hj⟩ (fun k ↦ ρ.delays k)]; simp
    conv_rhs => rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : k.val ≤ j
    · have h3 : (⟨j + 1, hj⟩ : Fin ρ.len) ≠ k := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, show k.val ≤ j + 1 by omega, h3]
    · by_cases h2 : k.val = j + 1
      · have h3 : (⟨j + 1, hj⟩ : Fin ρ.len) = k := Fin.ext h2.symm
        simp [h1, show k.val ≤ j + 1 by omega, h3]
      · have h4 : (⟨j + 1, hj⟩ : Fin ρ.len) ≠ k := fun h ↦ h2 (congrArg Fin.val h).symm
        simp [h1, show ¬ k.val ≤ j + 1 by omega, h4]
  have ht0 : ρ.transitionTime ⟨0, hlen⟩ = 0 := by
    simp only [Run.transitionTime_def]
    have hfun : ∀ m : Fin ρ.len, (if m.val ≤ 0 then ρ.delays m else 0) =
        if ⟨0, hlen⟩ = m then ρ.delays m else 0 := by
      intro m; by_cases hm : m.val = 0
      · have hm_eq : (⟨0, hlen⟩ : Fin ρ.len) = m := Fin.ext hm.symm; simp [hm, hm_eq]
      · have hm_ne : (⟨0, hlen⟩ : Fin ρ.len) ≠ m := fun h ↦ hm (congrArg Fin.val h).symm
        simp [show ¬ m.val ≤ 0 by omega, hm_ne]
    rw [Finset.sum_congr rfl fun m _ ↦ hfun m, Finset.sum_ite_eq]; simp [hd0]
  -- Helper: classify edges leaving `branchBase e bIdx + off` (`off ≤ 2 * B.length`).
  have hedge_branch : ∀ {ce : ConcreteEdge} (hce : ce ∈ (diffTA e).edges) {off : ℕ}
      (hoff : off ≤ 2 * B.length) (hsrc : ce.src = branchBase e bIdx + off),
      (off = 2 * B.length ∧ ce = ⟨branchBase e bIdx + 2 * B.length, [⟨0, .eq, 2⟩],
        some e.numChars, [0], e.numChars + 14⟩) ∨
      (∃ (i : ℕ) (hi : i < B.length),
        (off = 2 * i ∨ off = 2 * i + 1) ∧
        ce ∈ termEdges e.numChars (branchBase e bIdx + 2 * i)
          (branchBase e bIdx + 2 * i + 1) (branchBase e bIdx + 2 * i + 2) B[i]) := by
    intro ce hce off hoff hsrc
    have hge : e.numChars + 14 ≤ ce.src := by simp only [branchBase_def] at hsrc; omega
    have hb2 := (diff_edge_from_b2 hce hge).1
    simp only [b2Edges_def, List.mem_cons, List.mem_flatMap] at hb2
    rcases hb2 with rfl | ⟨⟨B', bIdx'⟩, hmem', hce'⟩
    · dsimp only at hsrc; simp only [branchBase_def] at hsrc; omega
    · rcases List.mem_iff_getElem.mp hmem' with ⟨j', hj', heq'⟩
      simp only [List.length_zipIdx] at hj'
      simp only [List.getElem_zipIdx, Prod.mk.injEq, Nat.zero_add] at heq'
      have hB'len : B'.length ≤ (e.branches.map List.length).sum :=
        branch_length_le_sum' (heq'.1 ▸ List.getElem_mem hj')
      simp only [branchEdges_def, List.mem_cons, List.mem_flatMap] at hce'
      rcases hce' with rfl | rfl | ⟨⟨t, i⟩, hti, hce'⟩
      · dsimp only at hsrc; simp only [branchBase_def] at hsrc; omega
      · dsimp only at hsrc
        have hdisj := branchBase_disjoint
          (off₁ := 2 * B'.length) (off₂ := off)
          (by simp only [branchStride_def]; omega) (by simp only [branchStride_def]; omega) hsrc
        have hbEq : bIdx' = bIdx := hdisj.1
        have hBeq : B' = B := by rw [← heq'.1]; congr 1; omega
        subst hBeq; subst hbEq
        exact Or.inl ⟨hdisj.2.symm, rfl⟩
      · rcases List.mem_iff_getElem.mp hti with ⟨i', hi', htieq⟩
        simp only [List.length_zipIdx] at hi'
        simp only [List.getElem_zipIdx, Prod.mk.injEq, Nat.zero_add] at htieq
        have hsd := (termEdges_src_dst hce').1
        rcases hsd with hs1 | hs2
        · have hdisj := branchBase_disjoint (off₁ := 2 * i) (off₂ := off)
            (by simp only [branchStride_def]; omega)
            (by simp only [branchStride_def]; omega)
            (hs1.symm.trans hsrc)
          have hbEq : bIdx' = bIdx := hdisj.1
          have hBeq : B' = B := by rw [← heq'.1]; congr 1; omega
          subst hBeq; subst hbEq
          refine Or.inr ⟨i, by omega, Or.inl hdisj.2.symm, ?_⟩
          have hteq : B[i]'(by omega) = t := by
            have : i' = i := htieq.2; subst this; exact htieq.1
          rw [hteq]; exact hce'
        · have hs2' : branchBase e bIdx' + (2 * i + 1) = branchBase e bIdx + off := by omega
          have hdisj := branchBase_disjoint (off₁ := 2 * i + 1) (off₂ := off)
            (by simp only [branchStride_def]; omega) (by simp only [branchStride_def]; omega) hs2'
          have hbEq : bIdx' = bIdx := hdisj.1
          have hBeq : B' = B := by rw [← heq'.1]; congr 1; omega
          subst hBeq; subst hbEq
          refine Or.inr ⟨i, by omega, Or.inr hdisj.2.symm, ?_⟩
          have hteq : B[i]'(by omega) = t := by
            have : i' = i := htieq.2; subst this; exact htieq.1
          rw [hteq]; exact hce'
  -- Helper: from `A + 14` or `A + 15`, no edge returns to branch `bIdx`, so any step in branch
  -- `bIdx` has `k < ρ.len` (since `branchBase e bIdx + off ≥ A + 16 > A + 15` is non-final).
  have hnonfin_branch : ∀ {k : ℕ} (hk : k ≤ ρ.len) {off : ℕ},
      (ρ.configs ⟨k, by omega⟩).loc.val = branchBase e bIdx + off → k < ρ.len := by
    intro k hk off hloc
    by_contra hge
    have hlast : (⟨k, by omega⟩ : Fin (ρ.len + 1)) = Fin.last ρ.len :=
      Fin.ext (by dsimp [Fin.last]; omega)
    have hfin := (diff_final_iff e _).mp ρ.final_last
    rw [← hlast, hloc] at hfin; simp only [branchBase_def] at hfin; omega
  -- Helper for `u_i` loops in `.anyPow k0` / `.anyLt k0`:
  have hu_loop : ∀ (rem : ℕ) (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ ρ.len) (i : ℕ) (hi : i < B.length)
      (m pos : ℕ) (hrem : ρ.len - k = rem)
      (hloc : (ρ.configs ⟨k, by omega⟩).loc.val = branchBase e bIdx + 2 * i + 1)
      (hx0 : (ρ.configs ⟨k, by omega⟩).val ⟨0, by omega⟩ = 0)
      (hx1 : (ρ.configs ⟨k, by omega⟩).val ⟨1, by omega⟩ = ((2 * m : ℕ) : ℝ≥0))
      (ht : ρ.transitionTime ⟨k - 1, by omega⟩ = ((2 * (pos + m) : ℕ) : ℝ≥0))
      (hposm : pos + m ≤ w.length),
      (∀ k0, B[i] = .anyPow k0 → ∃ (k' m' : ℕ) (_ : k < k') (_ : k' ≤ ρ.len),
        m ≤ m' ∧ m' = k0 ∧ pos + m' ≤ w.length ∧
        (ρ.configs ⟨k', by omega⟩).loc.val = branchBase e bIdx + 2 * (i + 1) ∧
        (ρ.configs ⟨k', by omega⟩).val ⟨0, by omega⟩ = 0 ∧
        ρ.transitionTime ⟨k' - 1, by omega⟩ = ((2 * (pos + m') : ℕ) : ℝ≥0)) ∧
      (∀ k0, B[i] = .anyLt k0 → ∃ (k' m' : ℕ) (_ : k < k') (_ : k' ≤ ρ.len),
        m ≤ m' ∧ m' < k0 ∧ pos + m' ≤ w.length ∧
        (ρ.configs ⟨k', by omega⟩).loc.val = branchBase e bIdx + 2 * (i + 1) ∧
        (ρ.configs ⟨k', by omega⟩).val ⟨0, by omega⟩ = 0 ∧
        ρ.transitionTime ⟨k' - 1, by omega⟩ = ((2 * (pos + m') : ℕ) : ℝ≥0)) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk hk2 i hi m pos hrem hloc
      have := hnonfin_branch hk2 (off := 2 * i + 1) (by omega); omega
    | succ rem ih =>
      intro k hk hk2 i hi m pos hrem hloc hx0 hx1 ht hposm
      have hk_lt : k < ρ.len := hnonfin_branch hk2 (off := 2 * i + 1) (by omega)
      obtain ⟨cMid, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, hguard, hres⟩⟩ := ρ.steps ⟨k, hk_lt⟩
      have hf := toEdge?_fields hto
      have hsrc_eq : ce.src = branchBase e bIdx + (2 * i + 1) := by
        rw [← hf.1, hsrc, hdel.1]
        change (ρ.configs ⟨k, by omega⟩).loc.val = _; omega
      rcases hedge_branch hce (off := 2 * i + 1) (by omega) hsrc_eq with
        ⟨heq, _⟩ | ⟨i', hi', hoff, hte⟩
      · omega
      · have hi_eq : i' = i := by omega
        subst i'
        constructor
        · intro k0 hBi
          rw [hBi] at hte
          simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range] at hte
          rcases hte with rfl | rfl | ⟨b, hb_lt, rfl⟩
          · dsimp only at hsrc_eq; omega
          · -- Exit `u_i → v_{i+1}` with `x_0 = 0, x_1 = 2k0`.
            have hd0' : ρ.delays ⟨k, hk_lt⟩ = 0 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_zero] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have hm_eq : m = k0 := by
              have ha1 : (⟨⟨1, by omega⟩, .eq, k0 + k0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha1
              have hx1_cs : (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨1, by omega⟩ =
                  ((2 * m : ℕ) : ℝ≥0) := hx1
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, hd0', add_zero] at hsat
              rw [hx1_cs] at hsat
              have hnat : 2 * m = k0 + k0 := by exact_mod_cast hsat
              omega
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, hres.2 _ (by rw [hf.2.2.2.1]; simp [diffTA_def]), hdel.2.1, hd0']
              simpa [shiftVal_def] using hx0
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + m) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd0', add_zero]
            refine ⟨k + 1, m, by omega, by omega, le_rfl, hm_eq, hposm, ?_, hx0', ht'⟩
            have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
            rw [hidx, ← hdst, hf.2.1]; dsimp only; omega
          · -- Self-loop `u_i → u_i` on `some b` (`b < A`, `x_0 = 2`).
            have hd2 : ρ.delays ⟨k, hk_lt⟩ = 2 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + (m + 1)) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd2]; push_cast; ring
            rcases hf.2.2.2.2.2 b rfl with ⟨_, hact_eq⟩
            obtain ⟨p', hp', htp', _, hpeq⟩ := wordStrat_action_eq hcomp hact_eq
            have hpm_eq : pos + m = p' := by
              have hnat : 2 * (pos + (m + 1)) = 2 * (p' + 1) := by
                exact_mod_cast ht'.symm.trans htp'
              omega
            have hposm' : pos + (m + 1) ≤ w.length := by
              by_contra hgt
              have : p' = w.length := by omega
              have hbe := hpeq this; dsimp only at hbe; omega
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 :=
              hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
            have hx1' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨1, by omega⟩ =
                ((2 * (m + 1) : ℕ) : ℝ≥0) := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              have hx1_cs : (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨1, by omega⟩ =
                  ((2 * m : ℕ) : ℝ≥0) := hx1
              rw [hidx, hres.2 _ (by rw [hf.2.2.2.1]; simp [diffTA_def]), hdel.2.1, hd2]
              simp only [shiftVal_def]; rw [hx1_cs]; push_cast; ring
            have hloc' : (ρ.configs ⟨k + 1, by omega⟩).loc.val = branchBase e bIdx + 2 * i + 1 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]
            obtain ⟨k', m', hk', hk'2, hmm', hm'k0, hpm', hloc'', hx0'', ht''⟩ :=
              (ih (k + 1) (by omega) (by omega) i hi (m + 1) pos (by omega)
                hloc' hx0' hx1' ht' hposm').1 k0 hBi
            exact ⟨k', m', by omega, hk'2, by omega, hm'k0, hpm', hloc'', hx0'', ht''⟩
        · intro k0 hBi
          rw [hBi] at hte
          simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range] at hte
          rcases hte with rfl | rfl | ⟨b, hb_lt, rfl⟩
          · dsimp only at hsrc_eq; omega
          · have hd0' : ρ.delays ⟨k, hk_lt⟩ = 0 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_zero] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have hm_lt : m < k0 := by
              have ha1 : (⟨⟨1, by omega⟩, .lt, k0 + k0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha1
              have hx1_cs : (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨1, by omega⟩ =
                  ((2 * m : ℕ) : ℝ≥0) := hx1
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, hd0', add_zero] at hsat
              rw [hx1_cs] at hsat
              have hnat : 2 * m < k0 + k0 := by exact_mod_cast hsat
              omega
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, hres.2 _ (by rw [hf.2.2.2.1]; simp [diffTA_def]), hdel.2.1, hd0']
              simpa [shiftVal_def] using hx0
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + m) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd0', add_zero]
            refine ⟨k + 1, m, by omega, by omega, le_rfl, hm_lt, hposm, ?_, hx0', ht'⟩
            have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
            rw [hidx, ← hdst, hf.2.1]; dsimp only; omega
          · have hd2 : ρ.delays ⟨k, hk_lt⟩ = 2 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + (m + 1)) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd2]; push_cast; ring
            rcases hf.2.2.2.2.2 b rfl with ⟨_, hact_eq⟩
            obtain ⟨p', hp', htp', _, hpeq⟩ := wordStrat_action_eq hcomp hact_eq
            have hpm_eq : pos + m = p' := by
              have hnat : 2 * (pos + (m + 1)) = 2 * (p' + 1) := by
                exact_mod_cast ht'.symm.trans htp'
              omega
            have hposm' : pos + (m + 1) ≤ w.length := by
              by_contra hgt
              have : p' = w.length := by omega
              have hbe := hpeq this; dsimp only at hbe; omega
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 :=
              hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
            have hx1' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨1, by omega⟩ =
                ((2 * (m + 1) : ℕ) : ℝ≥0) := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              have hx1_cs : (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨1, by omega⟩ =
                  ((2 * m : ℕ) : ℝ≥0) := hx1
              rw [hidx, hres.2 _ (by rw [hf.2.2.2.1]; simp [diffTA_def]), hdel.2.1, hd2]
              simp only [shiftVal_def]; rw [hx1_cs]; push_cast; ring
            have hloc' : (ρ.configs ⟨k + 1, by omega⟩).loc.val = branchBase e bIdx + 2 * i + 1 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]
            obtain ⟨k', m', hk', hk'2, hmm', hm'k0, hpm', hloc'', hx0'', ht''⟩ :=
              (ih (k + 1) (by omega) (by omega) i hi (m + 1) pos (by omega)
                hloc' hx0' hx1' ht' hposm').2 k0 hBi
            exact ⟨k', m', by omega, hk'2, by omega, hm'k0, hpm', hloc'', hx0'', ht''⟩
  -- Main backward induction on remaining steps `ρ.len - k` from any `v_i` (`i ≤ B.length`).
  have hmain : ∀ (rem : ℕ) (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ ρ.len) (i pos : ℕ)
      (hi : i ≤ B.length) (hpos : pos ≤ w.length) (hrem : ρ.len - k = rem),
      (ρ.configs ⟨k, by omega⟩).loc.val = branchBase e bIdx + 2 * i →
      (ρ.configs ⟨k, by omega⟩).val ⟨0, by omega⟩ = 0 →
      ρ.transitionTime ⟨k - 1, by omega⟩ = ((2 * pos : ℕ) : ℝ≥0) →
      branchMatches e.numChars (B.drop i) (w.drop pos) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro k hk hk2 i pos hi hpos hrem hloc hx0 ht
      have hk_lt : k < ρ.len := hnonfin_branch hk2 (off := 2 * i) hloc
      obtain ⟨cMid, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, hguard, hres⟩⟩ := ρ.steps ⟨k, hk_lt⟩
      have hf := toEdge?_fields hto
      have hsrc_eq : ce.src = branchBase e bIdx + 2 * i := by
        rw [← hf.1, hsrc, hdel.1]; exact hloc
      rcases hedge_branch hce (off := 2 * i) (by omega) hsrc_eq with
        ⟨hi_end, rfl⟩ | ⟨i', hi', hoff, hte⟩
      · -- Exit `v_{|B|} → A + 14` on `some A` (`x_0 = 2`), forcing `pos = w.length`!
        have hiB : i = B.length := by omega
        subst hiB
        have hd2 : ρ.delays ⟨k, hk_lt⟩ = 2 := by
          have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
              (ρ.edges ⟨k, hk_lt⟩).guard := by rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
          have hsat := hguard _ ha0
          have hx0_cs :
              (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
          simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
          rw [hx0_cs, zero_add] at hsat; exact hsat
        have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + 1) : ℕ) : ℝ≥0) := by
          have h1 := htime_step (k - 1) (by omega)
          have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
          rw [hidx] at h1; rw [h1, ht, hd2]; push_cast; ring
        rcases hf.2.2.2.2.2 e.numChars rfl with ⟨_, hact_eq⟩
        obtain ⟨p', hp', htp', hplt, _⟩ := wordStrat_action_eq hcomp hact_eq
        have hp_eq : pos = p' := by
          have hnat : 2 * (pos + 1) = 2 * (p' + 1) := by exact_mod_cast ht'.symm.trans htp'
          omega
        have hpos_eq : pos = w.length := by
          by_contra hne
          have hlt : p' < w.length := by omega
          have h1 := hplt hlt; dsimp only at h1
          have h2 := hw _ (List.getElem_mem hlt)
          omega
        subst hpos_eq
        simp [branchMatches_def]
      · have hi_eq : i' = i := by omega
        subst i'
        rw [List.drop_eq_getElem_cons hi']
        cases hBi : B[i] with
        | char a =>
          rw [hBi] at hte
          simp only [termEdges_def] at hte
          split_ifs at hte with ha
          · simp only [List.mem_singleton] at hte; subst hte
            have hd2 : ρ.delays ⟨k, hk_lt⟩ = 2 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + 1) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd2]; push_cast; ring
            rcases hf.2.2.2.2.2 a rfl with ⟨_, hact_eq⟩
            obtain ⟨p', hp', htp', hplt, hpeq⟩ := wordStrat_action_eq hcomp hact_eq
            have hp_eq : pos = p' := by
              have hnat : 2 * (pos + 1) = 2 * (p' + 1) := by exact_mod_cast ht'.symm.trans htp'
              omega
            have hpos_lt : pos < w.length := by
              by_contra hge
              have : p' = w.length := by omega
              have hbe := hpeq this; dsimp only at hbe; omega
            have hwa : w[pos] = a := by
              have h1 := hplt (by omega); subst hp_eq; simpa using h1.symm
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 :=
              hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
            have hloc' : (ρ.configs ⟨k + 1, by omega⟩).loc.val =
                branchBase e bIdx + 2 * (i + 1) := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]; dsimp only; omega
            have htail := ih (ρ.len - (k + 1)) (by omega) (k + 1) (by omega) (by omega)
              (i + 1) (pos + 1) (by omega) (by omega) rfl hloc' hx0' ht'
            refine ⟨[a], w.drop (pos + 1), ?_, ⟨ha, rfl⟩, htail⟩
            rw [List.drop_eq_getElem_cons hpos_lt, hwa]; rfl
          · simp at hte
        | notChar a =>
          rw [hBi] at hte
          simp only [termEdges_def, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at hte
          rcases hte with ⟨b, ⟨hb_lt, hb_ne⟩, rfl⟩
          have hd2 : ρ.delays ⟨k, hk_lt⟩ = 2 := by
            have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
                (ρ.edges ⟨k, hk_lt⟩).guard := by rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
            have hsat := hguard _ ha0
            have hx0_cs :
                (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
            simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
            rw [hx0_cs, zero_add] at hsat; exact hsat
          have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + 1) : ℕ) : ℝ≥0) := by
            have h1 := htime_step (k - 1) (by omega)
            have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
            rw [hidx] at h1; rw [h1, ht, hd2]; push_cast; ring
          rcases hf.2.2.2.2.2 b rfl with ⟨_, hact_eq⟩
          obtain ⟨p', hp', htp', hplt, hpeq⟩ := wordStrat_action_eq hcomp hact_eq
          have hp_eq : pos = p' := by
            have hnat : 2 * (pos + 1) = 2 * (p' + 1) := by exact_mod_cast ht'.symm.trans htp'
            omega
          have hpos_lt : pos < w.length := by
            by_contra hge
            have : p' = w.length := by omega
            have hbe := hpeq this; dsimp only at hbe; omega
          have hwb : w[pos] = b := by
            have h1 := hplt (by omega); subst hp_eq; simpa using h1.symm
          have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 :=
            hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
          have hloc' : (ρ.configs ⟨k + 1, by omega⟩).loc.val =
              branchBase e bIdx + 2 * (i + 1) := by
            have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
            rw [hidx, ← hdst, hf.2.1]; dsimp only; omega
          have htail := ih (ρ.len - (k + 1)) (by omega) (k + 1) (by omega) (by omega)
            (i + 1) (pos + 1) (by omega) (by omega) rfl hloc' hx0' ht'
          refine ⟨[b], w.drop (pos + 1), ?_, ⟨b, hb_lt, hb_ne, rfl⟩, htail⟩
          rw [List.drop_eq_getElem_cons hpos_lt, hwb]; rfl
        | anyStar =>
          rw [hBi] at hte
          simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range] at hte
          rcases hte with rfl | ⟨b, hb_lt, rfl⟩
          · -- Zero-delay exit `v_i → v_{i+1}`: empty match `[]` for `.anyStar`.
            have hd0' : ρ.delays ⟨k, hk_lt⟩ = 0 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_zero] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, hres.2 _ (by rw [hf.2.2.2.1]; simp [diffTA_def]), hdel.2.1, hd0']
              simpa [shiftVal_def] using hx0
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * pos : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd0', add_zero]
            have hloc' : (ρ.configs ⟨k + 1, by omega⟩).loc.val =
                branchBase e bIdx + 2 * (i + 1) := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]; dsimp only; omega
            have htail := ih (ρ.len - (k + 1)) (by omega) (k + 1) (by omega) (by omega)
              (i + 1) pos (by omega) hpos rfl hloc' hx0' ht'
            exact ⟨[], w.drop pos, rfl, fun _ h ↦ (by cases h), htail⟩
          · -- Self-loop `v_i → v_i` on `some b`: consume `w[pos]` and recurse!
            have hd2 : ρ.delays ⟨k, hk_lt⟩ = 2 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + 1) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd2]; push_cast; ring
            rcases hf.2.2.2.2.2 b rfl with ⟨_, hact_eq⟩
            obtain ⟨p', hp', htp', hplt, hpeq⟩ := wordStrat_action_eq hcomp hact_eq
            have hp_eq : pos = p' := by
              have hnat : 2 * (pos + 1) = 2 * (p' + 1) := by exact_mod_cast ht'.symm.trans htp'
              omega
            have hpos_lt : pos < w.length := by
              by_contra hge
              have : p' = w.length := by omega
              have hbe := hpeq this; dsimp only at hbe; omega
            have hwb : w[pos] = b := by
              have h1 := hplt (by omega); subst hp_eq; simpa using h1.symm
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 :=
              hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
            have hloc' : (ρ.configs ⟨k + 1, by omega⟩).loc.val = branchBase e bIdx + 2 * i := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]
            have hrec := ih (ρ.len - (k + 1)) (by omega) (k + 1) (by omega) (by omega)
              i (pos + 1) hi (by omega) rfl hloc' hx0' ht'
            rw [List.drop_eq_getElem_cons hi', hBi] at hrec
            rcases hrec with ⟨u, v, huv, hu_m, hv_m⟩
            refine ⟨b :: u, v, ?_, ?_, hv_m⟩
            · rw [List.drop_eq_getElem_cons hpos_lt, hwb, huv]; rfl
            · intro c hc; rcases List.mem_cons.mp hc with rfl | hcu
              · exact hb_lt
              · exact hu_m c hcu
        | anyPow k0 =>
          rw [hBi] at hte
          simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range] at hte
          rcases hte with rfl | rfl | ⟨_, _, rfl⟩
          · -- Enter `u_i` with `x_0 = 0`, resetting clock `1`.
            have hd0' : ρ.delays ⟨k, hk_lt⟩ = 0 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_zero] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, hres.2 _ (by rw [hf.2.2.2.1]; simp [diffTA_def]), hdel.2.1, hd0']
              simpa [shiftVal_def] using hx0
            have hx1' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨1, by omega⟩ = 0 :=
              hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + 0) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd0', add_zero]; simp
            have hloc' : (ρ.configs ⟨k + 1, by omega⟩).loc.val = branchBase e bIdx + 2 * i + 1 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]
            obtain ⟨k', m', hk', hk'2, _, hm'k0, hpm', hloc'', hx0'', ht''⟩ :=
              (hu_loop (ρ.len - (k + 1)) (k + 1) (by omega) (by omega) i hi' 0 pos rfl
                hloc' hx0' (by simpa using hx1') ht' (by omega)).1 k0 hBi
            have htail := ih (ρ.len - k') (by omega) k' (by omega) hk'2
              (i + 1) (pos + m') (by omega) hpm' rfl hloc'' hx0'' ht''
            let sub := (w.drop pos).take m'
            refine ⟨sub, w.drop (pos + m'), ?_, ⟨?_, ?_⟩, htail⟩
            · dsimp only [sub]
              rw [← List.drop_drop, List.take_append_drop]
            · simp [sub]; omega
            · intro c hc
              exact hw c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
          · dsimp only at hsrc_eq; omega
          · dsimp only at hsrc_eq; omega
        | anyLt k0 =>
          rw [hBi] at hte
          simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range] at hte
          rcases hte with rfl | rfl | ⟨_, _, rfl⟩
          · have hd0' : ρ.delays ⟨k, hk_lt⟩ = 0 := by
              have ha0 : (⟨⟨0, by omega⟩, .eq, 0⟩ : AtomicConstraint (Fin 3)) ∈
                  (ρ.edges ⟨k, hk_lt⟩).guard := by
                rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
              have hsat := hguard _ ha0
              have hx0_cs :
                  (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
              simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_zero] at hsat
              rw [hx0_cs, zero_add] at hsat; exact hsat
            have hx0' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, hres.2 _ (by rw [hf.2.2.2.1]; simp [diffTA_def]), hdel.2.1, hd0']
              simpa [shiftVal_def] using hx0
            have hx1' : (ρ.configs ⟨k + 1, by omega⟩).val ⟨1, by omega⟩ = 0 :=
              hres.1 _ (by rw [hf.2.2.2.1]; simp [diffTA_def])
            have ht' : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * (pos + 0) : ℕ) : ℝ≥0) := by
              have h1 := htime_step (k - 1) (by omega)
              have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h1; rw [h1, ht, hd0', add_zero]; simp
            have hloc' : (ρ.configs ⟨k + 1, by omega⟩).loc.val = branchBase e bIdx + 2 * i + 1 := by
              have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) =
                  (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
              rw [hidx, ← hdst, hf.2.1]
            obtain ⟨k', m', hk', hk'2, _, hm'k0, hpm', hloc'', hx0'', ht''⟩ :=
              (hu_loop (ρ.len - (k + 1)) (k + 1) (by omega) (by omega) i hi' 0 pos rfl
                hloc' hx0' (by simpa using hx1') ht' (by omega)).2 k0 hBi
            have htail := ih (ρ.len - k') (by omega) k' (by omega) hk'2
              (i + 1) (pos + m') (by omega) hpm' rfl hloc'' hx0'' ht''
            let sub := (w.drop pos).take m'
            refine ⟨sub, w.drop (pos + m'), ?_, ⟨?_, ?_⟩, htail⟩
            · dsimp only [sub]
              rw [← List.drop_drop, List.take_append_drop]
            · simp [sub]; omega
            · intro c hc
              exact hw c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
          · dsimp only at hsrc_eq; omega
          · dsimp only at hsrc_eq; omega
  have hbm := hmain (ρ.len - 1) 1 le_rfl hlen 0 0 (Nat.zero_le _) (Nat.zero_le _) rfl
    (by simpa using hloc1) (by rw [hval1]; rfl) (by simpa using ht0)
  exact ⟨B, hBmem, by simpa using hbm⟩

/-! ### Part 7: Arithmetic Bound, Main Reduction Equivalence, and Theorem 2 -/

/-- Any non-member word of length `< 2 ^ (2 ^ expBound e)` finishes well before
`lcmRange (diffN e - 1) * diffN e`. -/
private lemma word_finish_le_lcm_mul_diffN {e : RegExpDNF} {len : ℕ}
    (hlen : len < 2 ^ (2 ^ expBound e)) :
    2 * len + 4 ≤ lcmRange (diffN e - 1) * diffN e := by
  have hsub : diffN e - 1 = 2 * 2 ^ (expBound e + 2) := by
    simp only [diffN_def]; rw [Nat.add_sub_cancel]; ring
  have hpos : 1 ≤ 2 ^ (expBound e + 2) := Nat.one_le_two_pow
  have hlcm : 2 ^ (2 ^ (expBound e + 2)) ≤ lcmRange (diffN e - 1) := by
    rw [hsub]; exact two_pow_le_lcmRange hpos
  have hexp_ge : 2 ^ expBound e + 3 ≤ 2 ^ (expBound e + 2) := by
    have h1 : 1 ≤ 2 ^ expBound e := Nat.one_le_two_pow
    have h4 : 2 ^ (expBound e + 2) = 4 * 2 ^ expBound e := by ring
    omega
  have hpow_ge : 8 * 2 ^ (2 ^ expBound e) ≤ 2 ^ (2 ^ (expBound e + 2)) := by
    have h1 : 2 ^ (2 ^ expBound e + 3) ≤ 2 ^ (2 ^ (expBound e + 2)) :=
      Nat.pow_le_pow_right (by omega) hexp_ge
    have h2 : 2 ^ (2 ^ expBound e + 3) = 8 * 2 ^ (2 ^ expBound e) := by ring
    omega
  have h2pow : 2 ≤ 2 ^ (2 ^ expBound e) := by
    have h1 : 1 ≤ 2 ^ expBound e := Nat.one_le_two_pow
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1)
  have hdiffN_ge1 : 1 ≤ diffN e := by have := diffN_ge_two e; omega
  have hmul_le : lcmRange (diffN e - 1) ≤ lcmRange (diffN e - 1) * diffN e :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Main reduction equivalence (`ET-opacity.tex:1653-1870`): `diffTA e` admits a weak
ET-opacity-enforcing sequential strategy iff `e` is non-universal. -/
theorem diffTA_mem_controlledWeakETOpacity_iff (e : RegExpDNF) :
    diffTA e ∈ ControlledWeakETOpacity ↔ e ∈ RegExpDNFNonUniversal := by
  classical
  constructor
  · -- (→) If `diffTA' e` is weakly ET-opaque under `σ`, then `e` cannot be universal.
    rintro ⟨hwf, σ, hop⟩
    have hop' : WeaklyETOpaqueUnder (diffTA' e) σ := hop
    by_contra hnu
    have huniv : ∀ w : List ℕ, (∀ b ∈ w, b < e.numChars) → e.matches w := by
      intro w hw
      by_contra hnm
      exact hnu ⟨w, hw, hnm⟩
    have hN := diffN_ge_two e
    let Tsharp : ℕ := lcmRange (diffN e - 1) * diffN e
    -- Step 1: `σ` must admit some `ValidB1Prefix e.numChars σ k` (else `Tsharp` in `B_♯` has no
    -- public match under `σ`).
    have hex_k : ∃ k, ValidB1Prefix e.numChars σ k := by
      have hcd := countdownTA_not_opaque_at_lcm hN
      rcases hcd.1 with ⟨ρ₀, hpriv₀, hdur₀⟩
      obtain ⟨ρ_priv, hcomp_p, hdur_p, hpriv_p⟩ := lift_countdown_run e σ ρ₀
      have hT_priv : (Tsharp : ℝ≥0) ∈ privDurationsUnder (diffTA' e) σ :=
        ⟨ρ_priv, hcomp_p, hpriv_p.mpr hpriv₀, hdur_p.trans hdur₀⟩
      obtain ⟨ρ_pub, hcomp_pub, hnpub, hdur_pub⟩ := hop' hT_priv
      obtain ⟨hlen, hd0, _, hval1, hcases⟩ := diff_run_step0 ρ_pub
      rcases hcases with h1 | h5 | h8 | ⟨bIdx, _, hbase⟩
      · exact (hnpub ⟨⟨1, by omega⟩, (diff_priv_iff e _).mpr (Or.inl h1)⟩).elim
      · obtain ⟨k, hk, _⟩ := b1_run_sound ρ_pub hcomp_pub hlen hd0 hval1 h5
        exact ⟨k, hk⟩
      · obtain ⟨ρ₀', hdur₀', hpriv₀'⟩ := project_bSharp_run ρ_pub hlen hd0 hval1 h8
        exact (hcd.2 ⟨ρ₀', fun hp ↦ hnpub (hpriv₀'.mp hp), hdur₀'.trans hdur_pub⟩).elim
      · have hge : e.numChars + 14 ≤ (ρ_pub.configs ⟨1, by omega⟩).loc.val := by
          rw [hbase]; simp only [branchBase_def]; omega
        exact (hnpub (diff_run_b2_isPrivate ρ_pub hlen hge)).elim
    -- Step 2: Take minimal `k` with `ValidB1Prefix e.numChars σ k`, extract a witness word `w` of
    -- length `k - 1`, match it via universality to get a private `B^2` run at `2k + 3/2`.
    let k := Nat.find hex_k
    have hk : ValidB1Prefix e.numChars σ k := Nat.find_spec hex_k
    have hchoose : ∀ i : Fin (k - 1),
        ∃ (a : ℕ) (ha : a < e.numChars),
          (⟨a, by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (i.val + 1)) :=
      fun i ↦ hk.2.1 i.val i.isLt
    let w : List ℕ := List.ofFn fun i : Fin (k - 1) ↦ (hchoose i).choose
    have hw_len : w.length = k - 1 := by simp [w]
    have hw_al : ∀ b ∈ w, b < e.numChars := by
      intro b hb
      simp only [w, List.mem_ofFn] at hb
      rcases hb with ⟨i, rfl⟩
      exact (hchoose i).choose_spec.1
    have hmatch : e.matches w := huniv w hw_al
    have hσw : ∀ (i : ℕ) (hi : i < w.length),
        ∃ hlt : w[i] < e.numChars,
          (⟨w[i], by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (i + 1)) := by
      intro i hi
      have hi' : i < k - 1 := by omega
      have hget : w[i] = (hchoose ⟨i, hi'⟩).choose := by simp [w]
      refine ⟨hget ▸ (hchoose ⟨i, hi'⟩).choose_spec.1, ?_⟩
      simpa [hget] using (hchoose ⟨i, hi'⟩).choose_spec.2
    have hσA : (⟨e.numChars, by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (w.length + 1)) := by
      have hk1 := hk.1
      have hk2 : (⟨e.numChars, by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * k) := hk.2.2
      simpa [hw_len, show k - 1 + 1 = k by omega] using hk2
    have hpriv_d := b2_privDuration_of_matches hmatch hσw hσA
    have hk1 := hk.1
    have hw_k : w.length + 1 = k := by omega
    rw [hw_k] at hpriv_d
    obtain ⟨ρ_pub, hcomp_pub, hnpub, hdur_pub⟩ := hop' hpriv_d
    -- Step 3: No public run of `diffTA' e` under `σ` can have duration `2k + 3/2`:
    -- not `B_0` or `B^2` (private), not `B_♯` (integer durations only), not `B^1` (all `≥ 2k + 2`).
    obtain ⟨hlen, hd0, _, hval1, hcases⟩ := diff_run_step0 ρ_pub
    rcases hcases with h1 | h5 | h8 | ⟨bIdx, _, hbase⟩
    · exact hnpub ⟨⟨1, by omega⟩, (diff_priv_iff e _).mpr (Or.inl h1)⟩
    · obtain ⟨k', hk', hdur_ge⟩ := b1_run_sound ρ_pub hcomp_pub hlen hd0 hval1 h5
      have hk_le : k ≤ k' := Nat.find_min' hex_k hk'
      rw [hdur_pub] at hdur_ge
      have hge1 : ((2 * k + 2 : ℕ) : ℝ≥0) ≤ ((2 * k : ℕ) : ℝ≥0) + 3 / 2 :=
        le_trans (by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * k' + 2)) hdur_ge
      have hgeR : ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) + 3 / 2 := by exact_mod_cast hge1
      push_cast at hgeR; linarith
    · obtain ⟨ρ₀', hdur₀', hpriv₀'⟩ := project_bSharp_run ρ_pub hlen hd0 hval1 h8
      have hpub₀ : ((2 * k : ℕ) : ℝ≥0) + 3 / 2 ∈ pubDurations (countdownTA' (diffN e)) :=
        ⟨ρ₀', fun hp ↦ hnpub (hpriv₀'.mp hp), hdur₀'.trans hdur_pub⟩
      rw [pubDurations_countdownTA hN] at hpub₀
      rcases hpub₀ with ⟨d, _, _, heq⟩
      have heqR : ((2 * k : ℕ) : ℝ) + 3 / 2 = ((d * diffN e : ℕ) : ℝ) := by
        have h := congrArg NNReal.toReal heq; simpa using h
      have hlt1 : ((2 * k + 1 : ℕ) : ℝ) < ((d * diffN e : ℕ) : ℝ) := by
        rw [← heqR]; push_cast; linarith
      have hlt2 : ((d * diffN e : ℕ) : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by
        rw [← heqR]; push_cast; linarith
      have hn1 : 2 * k + 1 < d * diffN e := by exact_mod_cast hlt1
      have hn2 : d * diffN e < 2 * k + 2 := by exact_mod_cast hlt2
      omega
    · have hge : e.numChars + 14 ≤ (ρ_pub.configs ⟨1, by omega⟩).loc.val := by
        rw [hbase]; simp only [branchBase_def]; omega
      exact hnpub (diff_run_b2_isPrivate ρ_pub hlen hge)
  · -- (←) If `e` is non-universal, take a short non-member `w` and use `wordStrat e.numChars w`.
    intro hnu
    obtain ⟨w, hw_al, hw_nm, hw_len⟩ := exists_short_nonmember_of_nonUniversal hnu
    refine ⟨diffTA_wellFormed e, wordStrat e.numChars w, ?_⟩
    intro t ⟨ρ, hcomp, hpriv, hdur⟩
    obtain ⟨hlen, hd0, _, hval1, hcases⟩ := diff_run_step0 ρ
    rcases hcases with h1 | h5 | h8 | ⟨bIdx, hb, hbase⟩
    · exact (b0_no_run_wordStrat ρ hcomp hlen hd0 hval1 h1).elim
    · -- `B^1` has no private locations (`0, A+5, A+6, A+7` are all non-private)!
      exfalso
      have hstay : ∀ (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ ρ.len),
          e.numChars + 5 ≤ (ρ.configs ⟨k, by omega⟩).loc.val ∧
          (ρ.configs ⟨k, by omega⟩).loc.val ≤ e.numChars + 7 := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          intro hm
          by_cases hm0 : m = 0
          · subst hm0
            have h5' : (ρ.configs ⟨0 + 1, by omega⟩).loc.val = e.numChars + 5 := h5
            omega
          · have hp := ih (by omega) (by omega)
            obtain ⟨_, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, _, _⟩⟩ := ρ.steps ⟨m, by omega⟩
            have hf := toEdge?_fields hto
            have hsrc_eq : ce.src = (ρ.configs ⟨m, by omega⟩).loc.val := by
              rw [← hf.1, hsrc, hdel.1]; rfl
            have hdst_b := (diff_edge_from_b1 hce (by omega) (by omega)).2
            have hdst_eq : (ρ.configs ⟨m + 1, by omega⟩).loc.val = ce.dst := by
              rw [← hf.2.1, hdst]; rfl
            omega
      rcases hpriv with ⟨i, hi⟩
      have hi' : (ρ.configs i).loc.val = 1 ∨ (ρ.configs i).loc.val = e.numChars + 12 ∨
          (ρ.configs i).loc.val = e.numChars + 14 := (diff_priv_iff e (ρ.configs i).loc).mp hi
      by_cases hi0 : i.val = 0
      · have h0 : i = 0 := Fin.ext hi0
        rw [h0, ρ.init_eq, TimedAutomaton.initConfig_def] at hi'
        dsimp only at hi'
        rw [ConcreteTA.toTA_init] at hi'
        simp [diffTA_def] at hi'
      · have hst := hstay i.val (by omega) (by omega)
        have hieq : (⟨i.val, by omega⟩ : Fin (ρ.len + 1)) = i := Fin.ext rfl
        rw [hieq] at hst; omega
    · -- `B_♯`: `t = d * N` for `d ≥ 1`. Either `d < lcmRange (N - 1)` (public in `B_♯`) or
      -- `d ≥ lcmRange (N - 1)` (so `t ≥ 2|w| + 4`, public in `B^1`!).
      obtain ⟨ρ₀, hdur₀, hpriv₀⟩ := project_bSharp_run ρ hlen hd0 hval1 h8
      have hN := diffN_ge_two e
      have ht_priv : t ∈ privDurations (countdownTA' (diffN e)) :=
        ⟨ρ₀, hpriv₀.mpr hpriv, hdur₀.trans hdur⟩
      rw [privDurations_countdownTA hN] at ht_priv
      rcases ht_priv with ⟨d, hd_pos, rfl⟩
      by_cases hd_lt : d < lcmRange (diffN e - 1)
      · have hndvd : ¬ lcmRange (diffN e - 1) ∣ d := fun hdvd ↦ by
          have := Nat.le_of_dvd hd_pos hdvd; omega
        have ht_pub : ((d * diffN e : ℕ) : ℝ≥0) ∈ pubDurations (countdownTA' (diffN e)) := by
          rw [pubDurations_countdownTA hN]; exact ⟨d, hd_pos, hndvd, rfl⟩
        rcases ht_pub with ⟨ρ₀', hnp₀', hdur₀'⟩
        obtain ⟨ρ', hcomp', hdur', hpriv'⟩ := lift_countdown_run e (wordStrat e.numChars w) ρ₀'
        exact ⟨ρ', hcomp', fun hp ↦ hnp₀' (hpriv'.mp hp), hdur'.trans hdur₀'⟩
      · have hge_lcm : lcmRange (diffN e - 1) * diffN e ≤ d * diffN e :=
          Nat.mul_le_mul_right _ (by omega)
        have hge_w : 2 * (w.length + 1) + 2 ≤ d * diffN e := by
          have := word_finish_le_lcm_mul_diffN hw_len; omega
        exact b1_pubDurations_complete (wordStrat_validB1 hw_al) (by exact_mod_cast hge_w)
    · exact (hw_nm (b2_run_wordStrat_matches hw_al ρ hcomp hlen hd0 hval1 hb hbase)).elim

/-- `ControlledWeakETOpacity` is `EXPSPACE`-hard (`ET-opacity.tex:1653-1895`). -/
theorem controlledWeakETOpacity_EXPSPACEHard :
    EXPSPACEHard encConcreteTA ControlledWeakETOpacity :=
  EXPSPACEHard_trans regExpDNFNonUniversal_EXPSPACEHard
    ⟨diffTA, computableInPolyTime_diffTA, fun e ↦ (diffTA_mem_controlledWeakETOpacity_iff e).symm⟩

/-- **Theorem 2 (weak)** (`ET-opacity.tex:1653`): weak execution-time opacity for controllable
timed automata is `EXPSPACE`-complete. -/
theorem controlledWeakETOpacity_EXPSPACEComplete :
    EXPSPACEComplete encConcreteTA ControlledWeakETOpacity :=
  ⟨controlledWeakETOpacity_mem_EXPSPACE, controlledWeakETOpacity_EXPSPACEHard⟩

/-- **Theorem 2 (full)** (`ET-opacity.tex:1653`): full execution-time opacity for controllable
timed automata is `EXPSPACE`-complete. -/
theorem controlledFullETOpacity_EXPSPACEComplete :
    EXPSPACEComplete encConcreteTA ControlledFullETOpacity :=
  ⟨controlledFullETOpacity_mem_EXPSPACE,
    EXPSPACEHard_trans controlledWeakETOpacity_EXPSPACEHard
      polyTimeReducible_controlledWeak_controlledFull⟩

end Papers.arxiv_2610_15478
