module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v2,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.Realization
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen

/-!
# Main Construction, Diagonalization, Theorem `main`, and Corollary `cor:random_set`

This module completes the formalization of `arXiv:2605.16261` (§1 & §3.2–3.3):

1. **Level-`l` Inductive Game Invariant and Stabilization**: fixes the universal shift parameter
   `dMain := max dKey (max dRes dReal)` and proves that at every eligible level `l`, after its
   final reset at `t₀ = lastPairStep (levelN l)`:
   - the local game maintains `AliceWins` and `goalEval = true` across every subsequent `V`-event;
   - the remaining-cost vector `rem_t` decreases monotonically and stabilizes at a limit `rem_∞`;
   - the virtual oracle `gameOracle d t₀ dirs₀ (levelSlots d l) (unlocked rem_∞)` agrees
     identically with the true cumulative oracle `cumulativeOracle (fighterU d)` on all queries of
     length `< levelQ d l`;
   - the true simple-string count `countSimple (fighterU d) (levelM d l)` equals
     `if flip₀ then target₀ + 1 else target₀`, diagonalizing against `enumOracleDesc l`.
2. **Main Theorem (`main`)** (`exists_universal_emptyHaltingProblem_notMem_PWithOracle_cumulative`):
   there exists a universal plain decompressor `U` such that `H ∉ P^{F_{C_U}}`.
3. **Reduction and Corollary (`cor:random_set`)** (`randomStrings_mem_PWithOracle_cumulative`,
   `exists_universal_emptyHaltingProblem_notMem_PWithOracle_randomSet`):
   `R_{C_U} ∈ P^{F_{C_U}}` for every `U`, hence `H ∉ P^{R_{C_U}}` for the constructed universal
   decompressor `U`.
4. **Non-vacuity witnesses** (`exists_randomString_of_length`,
   `exists_nonempty_cumulativeOracle_and_randomStrings`): joint non-degeneracy of the constructed
   universal machine `U`, `cumulativeOracle U`, and `randomStrings U` at every string length.

## Main definitions

* `Papers.«arxiv-2605.16261».dMain`: universal shift parameter `max dKey (max dRes dReal)`.

## Main results

* `Papers.«arxiv-2605.16261».not_computableInPolyTimeWithOracle_countSimple_fighterU`:
  `m ↦ countSimple (fighterU d) m` is not in `FP^{F_{C_{U_d}}}` for `d ≥ dMain`.
* `Papers.«arxiv-2605.16261».exists_universal_emptyHaltingProblem_notMem_PWithOracle_cumulative`:
  Theorem `main` (`∃ U, IsUniversalBits U ∧ H ∉ P^{F_{C_U}}`).
* `Papers.«arxiv-2605.16261».randomStrings_mem_PWithOracle_cumulative`: `R_{C_U} ∈ P^{F_{C_U}}`.
* `Papers.«arxiv-2605.16261».exists_universal_emptyHaltingProblem_notMem_PWithOracle_randomSet`:
  Corollary `cor:random_set` (`∃ U, IsUniversalBits U ∧ H ∉ P^{R_{C_U}}`).
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib.Complexity Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Turing Turing.MultiTapeTM

/-! ### Universal shift constant and post-`lastPairStep` `V`-event counting -/

/-- Master shift parameter `dMain` combining the Key Lemma, Resource Accounting, and Realization
Lemma thresholds. -/
@[expose] noncomputable def dMain : ℕ :=
  max dKey (max dRes dReal)

private theorem countPairsLeBefore_succ_of_none' {u t : ℕ} (h : baseVTableNew t = Option.none) :
    countPairsLeBefore u (t + 1) = countPairsLeBefore u t := by
  rw [countPairsLeBefore_eq_ncard, countPairsLeBefore_eq_ncard, baseVTable_succ_eq_of_none h]

private theorem countPairsLeBefore_succ_of_some' {u t : ℕ} {y : List Bool} {k : ℕ}
    (h : baseVTableNew t = some (y, k)) :
    countPairsLeBefore u (t + 1) = countPairsLeBefore u t + if k ≤ u then 1 else 0 := by
  rw [countPairsLeBefore_eq_ncard, countPairsLeBefore_eq_ncard, baseVTable_succ_eq_append h]
  have hnd := nodup_baseVTable (t + 1)
  rw [baseVTable_succ_eq_append h, List.nodup_append] at hnd
  have hnotmem : (y, k) ∉ baseVTable t :=
    fun hm ↦ hnd.2.2 (y, k) hm (y, k) List.mem_cons_self rfl
  have hfin : {p : List Bool × ℕ | p ∈ baseVTable t ∧ p.2 ≤ u}.Finite :=
    (baseVTable t).finite_toSet.subset fun _ hp ↦ hp.1
  by_cases hku : k ≤ u
  · have hset : {p : List Bool × ℕ | p ∈ baseVTable t ++ [(y, k)] ∧ p.2 ≤ u} =
        insert (y, k) {p : List Bool × ℕ | p ∈ baseVTable t ∧ p.2 ≤ u} := by
      ext p; simp only [List.mem_append, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inr ⟨h, h2⟩) Or.inl,
        fun h ↦ h.elim (fun h ↦ ⟨Or.inr h, h ▸ hku⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩)⟩
    have hnm : (y, k) ∉ ({p : List Bool × ℕ | p ∈ baseVTable t ∧ p.2 ≤ u} : Set _) :=
      fun hm ↦ hnotmem hm.1
    rw [hset, Set.ncard_insert_of_notMem hnm hfin]; simp [hku]
  · have hset : {p : List Bool × ℕ | p ∈ baseVTable t ++ [(y, k)] ∧ p.2 ≤ u} =
        {p : List Bool × ℕ | p ∈ baseVTable t ∧ p.2 ≤ u} := by
      ext p; simp only [List.mem_append, List.mem_singleton, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_right fun h ↦ hku (by subst h; exact h2), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩⟩
    rw [hset]; simp [hku]

private theorem countPairsLeBefore_mono {u t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    countPairsLeBefore u t₁ ≤ countPairsLeBefore u t₂ := by
  rw [countPairsLeBefore_eq_ncard, countPairsLeBefore_eq_ncard]
  refine Set.ncard_le_ncard (fun p ⟨hp, hu⟩ ↦ ⟨(baseVTable_prefix ht).subset hp, hu⟩)
    ((baseVTable t₂).finite_toSet.subset fun _ h ↦ h.1)

private noncomputable def vEventsAfter (n t : ℕ) : ℕ :=
  countPairsLeBefore (2 ^ n) t - countPairsLeBefore (2 ^ n) (lastPairStep n + 1)

private theorem vEventsAfter_le_restCount (n t : ℕ) : vEventsAfter n t ≤ restCount n (2 ^ n) := by
  have hle_last : countPairsLeBefore (2 ^ n) t ≤
      countPairsLeBefore (2 ^ n) (lastPairStep (2 ^ n) + 1) := by
    rw [countPairsLeBefore_eq_ncard, countPairsLeBefore_eq_ncard]
    refine Set.ncard_le_ncard
      (fun p ⟨hp, hu⟩ ↦ ⟨mem_baseVTable_lastPairStep_of_mem hu hp, hu⟩)
      ((baseVTable (lastPairStep (2 ^ n) + 1)).finite_toSet.subset fun _ h ↦ h.1)
  have hsum1 := countPairsLeBefore_add_restCount (2 ^ n) (2 ^ n)
  have hsum2 := countPairsLeBefore_add_restCount n (2 ^ n)
  dsimp only [vEventsAfter]
  omega

private theorem vEventsAfter_succ_of_none {n t : ℕ} (h : baseVTableNew t = Option.none) :
    vEventsAfter n (t + 1) = vEventsAfter n t := by
  dsimp only [vEventsAfter]; rw [countPairsLeBefore_succ_of_none' h]

private theorem vEventsAfter_succ_of_some {n t : ℕ} {y : List Bool} {k : ℕ}
    (ht : lastPairStep n + 1 ≤ t) (h : baseVTableNew t = some (y, k)) :
    vEventsAfter n (t + 1) = vEventsAfter n t + if k ≤ 2 ^ n then 1 else 0 := by
  have hmono : countPairsLeBefore (2 ^ n) (lastPairStep n + 1) ≤ countPairsLeBefore (2 ^ n) t :=
    countPairsLeBefore_mono ht
  dsimp only [vEventsAfter]
  rw [countPairsLeBefore_succ_of_some' h]
  omega

/-! ### Step-level isolation lemmas for `processLevelStep` -/

private theorem lookupGame_processLevelStep_of_ne {d t l l' : ℕ} {y : List Bool} {k : ℕ}
    {st : FighterState} (hne : l' ≠ l) :
    lookupGame (processLevelStep d t l' y k st).1 l = lookupGame st.1 l := by
  cases hel : levelEligible d l' with
  | false => rw [processLevelStep_of_not_eligible hel]
  | true =>
    by_cases hkn : k ≤ levelN l'
    · rw [processLevelStep_of_le_levelN hel hkn, resetLevelGame_eq]
      exact lookupGame_updateGame_of_ne st.1 hne.symm _
    · by_cases h2n : k ≤ 2 ^ levelN l'
      · rw [processLevelStep_of_gt_le_two_pow hel (Nat.lt_of_not_le hkn) h2n]
        cases hlu : lookupGame st.1 l' with
        | none => rw [updateLevelGame_of_none hlu]
        | some gRec =>
          rw [updateLevelGame_of_some hlu]
          exact lookupGame_updateGame_of_ne st.1 hne.symm _
      · rw [processLevelStep_of_gt_two_pow (Nat.lt_of_not_le h2n)]

private theorem dirs_processLevelStep_mem {d t l' : ℕ} {y : List Bool} {k : ℕ}
    {st : FighterState} {e : DirEntry}
    (he : e ∈ (processLevelStep d t l' y k st).2) :
    e ∈ st.2 ∨ e.1.2 = l' := by
  cases hel : levelEligible d l' with
  | false => rw [processLevelStep_of_not_eligible hel] at he; exact Or.inl he
  | true =>
    by_cases hkn : k ≤ levelN l'
    · rw [processLevelStep_of_le_levelN hel hkn, resetLevelGame_eq] at he
      dsimp only at he
      rcases applySafetyChecks_mem_unlocked he with h1 | ⟨h3, _⟩
      · rw [List.mem_append] at h1
        rcases h1 with h1a | h1b
        · split_ifs at h1a
          · exact Or.inl h1a
          · rw [List.mem_append, List.mem_singleton] at h1a
            rcases h1a with hst | rfl
            · exact Or.inl hst
            · exact Or.inr rfl
        · have hres := (mem_aliceRespond_dirs h1b).1
          rw [Prod.mk.injEq] at hres
          exact Or.inr hres.2
      · rw [Prod.mk.injEq] at h3
        exact Or.inr h3.2
    · by_cases h2n : k ≤ 2 ^ levelN l'
      · rw [processLevelStep_of_gt_le_two_pow hel (Nat.lt_of_not_le hkn) h2n] at he
        cases hlu : lookupGame st.1 l' with
        | none => rw [updateLevelGame_of_none hlu] at he; exact Or.inl he
        | some gRec =>
          rw [updateLevelGame_of_some hlu] at he
          dsimp only at he
          rcases applySafetyChecks_mem_unlocked he with h1 | ⟨h3, _⟩
          · rw [List.mem_append] at h1
            rcases h1 with hst | hresp
            · exact Or.inl hst
            · have hres := (mem_aliceRespond_dirs hresp).1
              rw [Prod.mk.injEq] at hres
              exact Or.inr hres.2
          · rw [Prod.mk.injEq] at h3
            exact Or.inr h3.2
      · rw [processLevelStep_of_gt_two_pow (Nat.lt_of_not_le h2n)] at he; exact Or.inl he

private theorem processLevelStep_dirs_prefix (d t l' : ℕ) (y : List Bool) (k : ℕ)
    (st : FighterState) : st.2 <+: (processLevelStep d t l' y k st).2 := by
  cases hel : levelEligible d l' with
  | false => rw [processLevelStep_of_not_eligible hel]
  | true =>
    by_cases hkn : k ≤ levelN l'
    · rw [processLevelStep_of_le_levelN hel hkn, resetLevelGame_eq]
      dsimp only
      obtain ⟨newP, hsc_eq, _, _, _⟩ := applySafetyChecks_spec d l' t _ _
      rw [hsc_eq]
      split_ifs
      · exact (List.prefix_append _ _).trans (List.prefix_append _ _)
      · exact (List.prefix_append _ _).trans
          ((List.prefix_append _ _).trans (List.prefix_append _ _))
    · by_cases h2n : k ≤ 2 ^ levelN l'
      · rw [processLevelStep_of_gt_le_two_pow hel (Nat.lt_of_not_le hkn) h2n]
        cases hlu : lookupGame st.1 l' with
        | none => rw [updateLevelGame_of_none hlu]
        | some gRec =>
          rw [updateLevelGame_of_some hlu]
          dsimp only
          obtain ⟨newP, hsc_eq, _, _, _⟩ := applySafetyChecks_spec d l' t _ _
          rw [hsc_eq]
          exact (List.prefix_append _ _).trans (List.prefix_append _ _)
      · rw [processLevelStep_of_gt_two_pow (Nat.lt_of_not_le h2n)]

private theorem foldl_processLevelStep_gt {d t l : ℕ} {y : List Bool} {k : ℕ}
    (L : List ℕ) (st : FighterState) (hgt : ∀ l' ∈ L, l < l') :
    lookupGame (L.foldl (fun acc l' ↦ processLevelStep d t l' y k acc) st).1 l =
      lookupGame st.1 l ∧
    st.2 <+: (L.foldl (fun acc l' ↦ processLevelStep d t l' y k acc) st).2 ∧
    (∀ e ∈ (L.foldl (fun acc l' ↦ processLevelStep d t l' y k acc) st).2,
      e ∈ st.2 ∨ l < e.1.2) := by
  induction L generalizing st with
  | nil => exact ⟨rfl, List.prefix_refl _, fun _ h ↦ Or.inl h⟩
  | cons a tl ih =>
    rw [List.foldl_cons]
    have ha : l < a := hgt a List.mem_cons_self
    have hne : a ≠ l := by omega
    obtain ⟨hlu, hpref, hmem⟩ := ih (processLevelStep d t a y k st)
      (fun l' hl' ↦ hgt l' (List.mem_cons_of_mem _ hl'))
    refine ⟨hlu.trans (lookupGame_processLevelStep_of_ne hne),
      (processLevelStep_dirs_prefix d t a y k st).trans hpref, fun e he ↦ ?_⟩
    rcases hmem e he with h1 | h2
    · rcases dirs_processLevelStep_mem h1 with hst | heq
      · exact Or.inl hst
      · exact Or.inr (heq ▸ ha)
    · exact Or.inr h2

private theorem foldl_processLevelStep_lt_after {d l t : ℕ} {y : List Bool} {k : ℕ}
    (hel : levelEligible d l = true) (ht : lastPairStep (levelN l) < t)
    (hnew : baseVTableNew t = some (y, k)) (L : List ℕ) (st : FighterState)
    (hlt : ∀ l' ∈ L, l' < l) :
    L.foldl (fun acc l' ↦ processLevelStep d t l' y k acc) st = st := by
  induction L generalizing st with
  | nil => rfl
  | cons a tl ih =>
    rw [List.foldl_cons,
      processLevelStep_eq_self_of_lt_after_lastPairStep hel (hlt a List.mem_cons_self) ht hnew]
    exact ih st fun l' hl' ↦ hlt l' (List.mem_cons_of_mem _ hl')

private theorem range_split_at {l T : ℕ} (hl : l ≤ T) :
    List.range (T + 1) = List.range l ++ l :: (List.range (T - l)).map (l + 1 + ·) := by
  have h1 : T + 1 = l + (1 + (T - l)) := by omega
  conv_lhs => rw [h1, List.range_add]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro i hi₁ hi₂
  cases i with
  | zero => simp
  | succ i => simp; omega

/-! ### Level-`l` pre-reset snapshot and inductive game invariant -/

private noncomputable def stPre (d l : ℕ) : FighterState :=
  let t₀ := lastPairStep (levelN l)
  let lp := lastPair (levelN l)
  (List.range l).foldl (fun acc l' ↦ processLevelStep d t₀ l' lp.1 lp.2 acc) (fighterState d t₀)

private theorem stPre_dirs_prefix_succ {d l : ℕ} (hel : levelEligible d l = true) :
    (stPre d l).2 <+: fighterDirs d (lastPairStep (levelN l) + 1) := by
  set t₀ := lastPairStep (levelN l)
  set lp := lastPair (levelN l)
  have hlp := baseVTableNew_lastPairStep (levelN l)
  have hl_le : l ≤ t₀ := level_le_lastPairStep_levelN hel
  rw [fighterDirs_eq, fighterState_succ, fighterStep_of_some hlp.1, range_split_at hl_le,
    List.foldl_append, List.foldl_cons]
  have hpref1 : (stPre d l).2 <+: (processLevelStep d t₀ l lp.1 lp.2 (stPre d l)).2 :=
    processLevelStep_dirs_prefix d t₀ l lp.1 lp.2 (stPre d l)
  have hpref2 := (foldl_processLevelStep_gt (d := d) (t := t₀) (l := l) (y := lp.1) (k := lp.2)
    ((List.range (t₀ - l)).map (l + 1 + ·)) (processLevelStep d t₀ l lp.1 lp.2 (stPre d l))
    (fun l' hl' ↦ by
      simp only [List.mem_map, List.mem_range] at hl'
      obtain ⟨i, _, rfl⟩ := hl'; omega)).2.1
  exact hpref1.trans hpref2

private def vecSum (v : List ℕ) : ℕ := v.sum

private theorem list_range_getD_eq (L : List ℕ) :
    ((List.range L.length).map fun i ↦ L[i]?.getD 0) = L := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < L.length := by simpa using hi
  simp [hi']

private theorem vecSum_le_of_vecLe {a b : List ℕ} (h : vecLe a b) : vecSum a ≤ vecSum b := by
  have hlen := h.1
  have hcomp := h.2
  have hsum : ∀ n ≤ a.length,
      ((List.range n).map fun i ↦ a[i]?.getD 0).sum ≤
      ((List.range n).map fun i ↦ b[i]?.getD 0).sum := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have := hcomp n; have := ih (by omega); omega
  have h1 := hsum a.length le_rfl
  rw [list_range_getD_eq a, hlen, list_range_getD_eq b] at h1
  exact h1

private theorem eq_of_vecLe_of_vecSum_eq {a b : List ℕ} (hle : vecLe a b)
    (heq : vecSum a = vecSum b) : a = b := by
  have hcost : vecCost b a = 0 := by
    have hsum : ∀ n ≤ b.length,
        ((List.range n).map fun i ↦ b[i]?.getD 0 - a[i]?.getD 0).sum +
        ((List.range n).map fun i ↦ a[i]?.getD 0).sum =
        ((List.range n).map fun i ↦ b[i]?.getD 0).sum := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have := hle.2 n; have := ih (by omega); omega
    have h1 := hsum b.length le_rfl
    have h2 : ((List.range b.length).map fun i ↦ a[i]?.getD 0) = a := by
      rw [← hle.1]; exact list_range_getD_eq a
    rw [list_range_getD_eq b, h2] at h1
    change vecCost b a + vecSum a = vecSum b at h1
    omega
  exact eq_of_vecLe_of_vecCost_eq_zero hle hcost

private noncomputable abbrev lvlEvalTbl₀ (d l : ℕ) : List (List Bool × ℕ) :=
  buildGameEvalTbl d l (lastPairStep (levelN l)) (stPre d l).2

private noncomputable abbrev lvlTarget₀ (d l : ℕ) : ℕ :=
  (initSimpleMList d l (lastPairStep (levelN l)) (stPre d l).2).length

private noncomputable abbrev lvlSeenS₀ (d l : ℕ) : List (List (List Bool)) :=
  (levelSlots d l).map fun xq ↦
    initSeenSForSlot d l (lastPairStep (levelN l)) (stPre d l).2 (wPair (levelN l)) xq

private noncomputable abbrev lvlRem₀ (d l : ℕ) : List ℕ :=
  initRemVec d l (lastPairStep (levelN l)) (stPre d l).2 (lvlSeenS₀ d l)

private noncomputable abbrev lvlFlip₀ (d l : ℕ) : Bool :=
  !decideWins (lvlEvalTbl₀ d l) (lvlTarget₀ d l) false (lvlRem₀ d l) (levelR l) (levelR l)

private noncomputable abbrev lvlGMeta₀ (d l : ℕ) : GameMeta :=
  ((wPair (levelN l), lvlTarget₀ d l), (lvlFlip₀ d l, lvlEvalTbl₀ d l))

/-- Complete post-reset invariant for level `l` at step `t ≥ lastPairStep (levelN l) + 1`. -/
private def LevelInv (d l t : ℕ) : Prop :=
  let n := levelN l
  let m := levelM d l
  let R := levelR l
  let slots := levelSlots d l
  let t₀ := lastPairStep n
  let dirs₀ := (stPre d l).2
  let evalTbl₀ := buildGameEvalTbl d l t₀ dirs₀
  let target₀ := (initSimpleMList d l t₀ dirs₀).length
  let seenS₀ := slots.map fun xq ↦ initSeenSForSlot d l t₀ dirs₀ (wPair n) xq
  let rem₀ := initRemVec d l t₀ dirs₀ seenS₀
  let aliceInit₀ := decideWins evalTbl₀ target₀ false rem₀ R R
  let flip₀ := !aliceInit₀
  let dummy₀ := pickDummy d l t₀ dirs₀
  let gMeta₀ : GameMeta := ((wPair n, target₀), (flip₀, evalTbl₀))
  ∃ (rem : List ℕ) (bA bB : ℕ) (seenS : List (List (List Bool))),
    lookupGame (fighterState d t).1 l = some (gMeta₀, ((rem₀, rem), ((bA, bB), seenS))) ∧
    vecLe rem rem₀ ∧
    goalEval target₀ flip₀ (evalFromTbl evalTbl₀ (unlocked rem)) = true ∧
    AliceWins (evalFromTbl evalTbl₀) target₀ flip₀ rem bA bB ∧
    bB ≤ R ∧ R - bB ≤ vEventsAfter n t ∧
    seenS.length = slots.length ∧
    (∀ j (hj : j < slots.length),
      let xq := slots[j]
      let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) (wPair n)
      (seenS[j]?.getD []).Nodup ∧
      rem[j]?.getD 0 = (if initSimpleAt d t₀ dirs₀ xq.1 xq.2 = true then 0
        else algAStep n t₀ xq.1 (xq.2 - d) - (seenS[j]?.getD []).length) ∧
      (∀ s ∈ seenS[j]?.getD [], (fighterU d).complexity (bitPair pfx s) ≤ 2 ^ n + d) ∧
      (∀ s k, k ≤ 2 ^ n → (bitPair pfx s, k) ∈ baseVTable t → s ∈ seenS[j]?.getD [])) ∧
    (∀ e ∈ fighterDirs d t,
      e ∈ dirs₀ ∨ l < e.1.2 ∨
      (e.1 = (1, l) ∧ e.2 = (dummy₀, m) ∧ flip₀ = true) ∨
      (e.1 = (2, l) ∧ e.2.2 = 2 ^ n + d) ∨
      (e.1 = (3, l) ∧ ∃ j' < slots.length, slots[j']? = some e.2 ∧ rem[j']?.getD 1 = 0)) ∧
    (flip₀ = true → ((1, l), (dummy₀, m)) ∈ fighterDirs d t) ∧
    (∀ j (hj : j < slots.length), rem[j]?.getD 1 = 0 →
      (∃ k ≤ slots[j].2 - d / 2, (slots[j].1, k) ∈ baseVTable t) →
      ∃ e ∈ fighterDirs d t, e.1.1 = 3 ∧ e.2 = slots[j])

private theorem aliceRespond_step_preserve {d l t : ℕ}
    (hd : dRes ≤ d)
    (gMeta₀ : GameMeta) (rem₀ remCur : List ℕ) (bA bB : ℕ)
    (seenS : List (List (List Bool))) (dirsCur : List DirEntry)
    (hdirs_sub : ∀ e ∈ dirsCur ++ (aliceRespond d l gMeta₀ rem₀ remCur bA bB seenS).2.2.2,
      e ∈ fighterDirs d (t + 1))
    (hw_eq : gMeta₀.1.1 = wPair (levelN l))
    (hle₀ : vecLe remCur rem₀)
    (hrem₀_len : rem₀.length = (levelSlots d l).length)
    (hwin : AliceWins (evalFromTbl gMeta₀.2.2) gMeta₀.1.2 gMeta₀.2.1 remCur bA bB)
    (hss_len : seenS.length = (levelSlots d l).length)
    (hslots_inv : ∀ j (hj : j < (levelSlots d l).length),
      let xq := (levelSlots d l)[j]
      let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) (wPair (levelN l))
      (seenS[j]?.getD []).Nodup ∧
      remCur[j]?.getD 0 =
        (if initSimpleAt d (lastPairStep (levelN l)) (stPre d l).2 xq.1 xq.2 = true
        then 0 else algAStep (levelN l) (lastPairStep (levelN l)) xq.1 (xq.2 - d) -
          (seenS[j]?.getD []).length) ∧
      (∀ s ∈ seenS[j]?.getD [],
        (fighterU d).complexity (bitPair pfx s) ≤ 2 ^ levelN l + d) ∧
      (∀ s k, k ≤ 2 ^ levelN l → (bitPair pfx s, k) ∈ baseVTable (t + 1) →
        s ∈ seenS[j]?.getD [])) :
    let r := aliceRespond d l gMeta₀ rem₀ remCur bA bB seenS
    vecLe r.1 remCur ∧
    vecLe r.1 rem₀ ∧
    goalEval gMeta₀.1.2 gMeta₀.2.1 (evalFromTbl gMeta₀.2.2 (unlocked r.1)) = true ∧
    AliceWins (evalFromTbl gMeta₀.2.2) gMeta₀.1.2 gMeta₀.2.1 r.1 r.2.1 bB ∧
    r.2.2.1.length = (levelSlots d l).length ∧
    (∀ e ∈ r.2.2.2, e.1 = (2, l) ∧ e.2.2 = 2 ^ levelN l + d) ∧
    (∀ j (hj : j < (levelSlots d l).length),
      let xq := (levelSlots d l)[j]
      let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) (wPair (levelN l))
      (r.2.2.1[j]?.getD []).Nodup ∧
      r.1[j]?.getD 0 = (if initSimpleAt d (lastPairStep (levelN l)) (stPre d l).2 xq.1 xq.2 = true
        then 0 else algAStep (levelN l) (lastPairStep (levelN l)) xq.1 (xq.2 - d) -
          (r.2.2.1[j]?.getD []).length) ∧
      (∀ s ∈ r.2.2.1[j]?.getD [],
        (fighterU d).complexity (bitPair pfx s) ≤ 2 ^ levelN l + d) ∧
      (∀ s k, k ≤ 2 ^ levelN l → (bitPair pfx s, k) ∈ baseVTable (t + 1) →
        s ∈ r.2.2.1[j]?.getD [])) := by
  have hcur_len : remCur.length = (levelSlots d l).length := hle₀.1.trans hrem₀_len
  cases hsat : goalEval gMeta₀.1.2 gMeta₀.2.1 (evalFromTbl gMeta₀.2.2 (unlocked remCur)) with
  | true =>
    dsimp only
    rw [aliceRespond_of_satisfied hsat]
    exact ⟨vecLe_refl remCur, hle₀, hsat, hwin, hss_len, (fun _ h ↦ by cases h), hslots_inv⟩
  | false =>
    obtain ⟨remNext, hresp_eq, hle', _, _, hsat', hwin'⟩ :=
      aliceRespond_of_unsatisfied_aliceWins (d := d) (l := l) (seenS := seenS) hle₀ hsat hwin
    dsimp only
    rw [hresp_eq]
    have hfuel := applyAliceFuel_spec (d := d) (l := l) (w := gMeta₀.1.1)
      (remOld := remCur) (remNew := remNext) (seenS := seenS) hcur_len
    refine ⟨hle', vecLe_trans hle' hle₀, hsat', hwin', hfuel.1, hfuel.2.2.2.1, fun j hj ↦ ?_⟩
    obtain ⟨hnd_j, hrem_j, hcomp_j, hmem_j⟩ := hslots_inv j hj
    have hss_j := hfuel.2.1 j hj
    set cur := seenS[j]?.getD []
    set delta := remCur[j]?.getD 0 - remNext[j]?.getD 0
    have hfr := freshNatBits_spec cur delta
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hss_j, List.nodup_append]
      exact ⟨hnd_j, hfr.2.1, fun a ha b hb heq ↦ hfr.2.2 b hb (heq ▸ ha)⟩
    · dsimp only
      rw [hss_j, List.length_append, hfr.1]
      have hle_j : remNext[j]?.getD 0 ≤ remCur[j]?.getD 0 := hle'.2 j
      dsimp only [cur, delta] at hrem_j ⊢
      split_ifs at hrem_j ⊢ <;> omega
    · intro s hs
      dsimp only at hs
      rw [hss_j, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact hcomp_j s h1
      · have hdir := hfuel.2.2.2.2 j hj s h2
        have hmem_f : ((2, l), (bitPair (bitPair3 (levelSlots d l)[j].1
            (natBits ((levelSlots d l)[j].2 - d)) gMeta₀.1.1) s, 2 ^ levelN l + d)) ∈
            fighterDirs d (t + 1) := by
          apply hdirs_sub
          rw [hresp_eq, List.mem_append]
          exact Or.inr hdir
        rw [hw_eq] at hmem_f
        exact complexity_fighterU_le_of_mem_fighterDirs hd hmem_f
    · intro s k hk hmemV
      dsimp only
      rw [hss_j, List.mem_append]
      exact Or.inl (hmem_j s k hk hmemV)

private theorem levelInv_base {d l : ℕ} (hd : dRes ≤ d) (hel : levelEligible d l = true) :
    LevelInv d l (lastPairStep (levelN l) + 1) := by
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 5) (le_trans (le_max_left _ _) hd)
  set n := levelN l
  set m := levelM d l
  set R := levelR l
  set slots := levelSlots d l
  set t₀ := lastPairStep n
  set lp := lastPair n
  have hlp := baseVTableNew_lastPairStep n
  have hl_le : l ≤ t₀ := level_le_lastPairStep_levelN hel
  set dirs₀ := (stPre d l).2
  set evalTbl₀ := buildGameEvalTbl d l t₀ dirs₀
  set target₀ := (initSimpleMList d l t₀ dirs₀).length
  set seenS₀ := slots.map fun xq ↦ initSeenSForSlot d l t₀ dirs₀ (wPair n) xq
  set rem₀ := initRemVec d l t₀ dirs₀ seenS₀
  set aliceInit₀ := decideWins evalTbl₀ target₀ false rem₀ R R
  set flip₀ := !aliceInit₀
  set dummy₀ := pickDummy d l t₀ dirs₀
  set gMeta₀ : GameMeta := ((wPair n, target₀), (flip₀, evalTbl₀))
  set stAfterL := resetLevelGame d t₀ l lp.1 lp.2 (stPre d l)
  have hst_eq : fighterState d (t₀ + 1) =
      ((List.range (t₀ - l)).map (l + 1 + ·)).foldl
        (fun acc l' ↦ processLevelStep d t₀ l' lp.1 lp.2 acc) stAfterL := by
    rw [fighterState_succ, fighterStep_of_some hlp.1, range_split_at hl_le, List.foldl_append,
      List.foldl_cons]
    have hpre : (List.range l).foldl (fun acc l' ↦ processLevelStep d t₀ l' lp.1 lp.2 acc)
        (fighterState d t₀) = stPre d l := rfl
    have hstepL : processLevelStep d t₀ l lp.1 lp.2 (stPre d l) = stAfterL :=
      processLevelStep_of_le_levelN hel hlp.2
    rw [hpre, hstepL]
  obtain ⟨hlu_tail, hpref_tail, hmem_tail⟩ := foldl_processLevelStep_gt (l := l)
    ((List.range (t₀ - l)).map (l + 1 + ·)) stAfterL
    (fun l' hl' ↦ by
      simp only [List.mem_map, List.mem_range] at hl'
      obtain ⟨i, _, rfl⟩ := hl'; omega)
  have hstAfter_eq : stAfterL =
      let dirs₁ := if aliceInit₀ then dirs₀ else dirs₀ ++ [((1, l), (dummy₀, m))]
      let resp := aliceRespond d l gMeta₀ rem₀ rem₀ R R seenS₀
      let dirs₃ := applySafetyChecks d l t₀ resp.1 (dirs₁ ++ resp.2.2.2)
      let gRec : GameRecord := (gMeta₀, ((rem₀, resp.1), ((resp.2.1, R), resp.2.2.1)))
      (updateGame (stPre d l).1 l gRec, dirs₃) := by
    dsimp only [stAfterL]; rw [resetLevelGame_eq]
    have hw : bitPair lp.1 (natBits lp.2) = wPair n := (wPair_eq n).symm
    dsimp only; rw [hw]
  set dirs₁ := if aliceInit₀ then dirs₀ else dirs₀ ++ [((1, l), (dummy₀, m))]
  set resp := aliceRespond d l gMeta₀ rem₀ rem₀ R R seenS₀
  obtain ⟨newP, hsc_eq, _, _, hnewP_trig⟩ :=
    applySafetyChecks_spec d l t₀ resp.1 (dirs₁ ++ resp.2.2.2)
  have hdirs_sub : ∀ e ∈ dirs₁ ++ resp.2.2.2, e ∈ fighterDirs d (t₀ + 1) := by
    intro e he
    rw [fighterDirs_eq, hst_eq]
    apply hpref_tail.subset
    rw [hstAfter_eq]; dsimp only; rw [hsc_eq, List.mem_append]; exact Or.inl he
  have hwin₀ : AliceWins (evalFromTbl evalTbl₀) target₀ flip₀ rem₀ R R := by
    cases ha : aliceInit₀ with
    | true =>
      have : flip₀ = false := by simp [flip₀, ha]
      rw [this]
      exact (decideWins_eq_true_iff evalTbl₀ target₀ false rem₀ R R).mp ha
    | false =>
      have : flip₀ = true := by simp [flip₀, ha]
      rw [this]
      have hnw : ¬ AliceWins (evalFromTbl evalTbl₀) target₀ false rem₀ R R := fun hw ↦ by
        have h1 := (decideWins_eq_true_iff evalTbl₀ target₀ false rem₀ R R).mpr hw
        change decideWins evalTbl₀ target₀ false rem₀ R R = false at ha
        rw [h1] at ha; cases ha
      exact (strategy_stealing (evalFromTbl evalTbl₀) target₀ rem₀ R).resolve_left hnw
  have hdirs₀_sub : ∀ e ∈ dirs₀, e ∈ fighterDirs d (t₀ + 1) :=
    fun e he ↦ (stPre_dirs_prefix_succ hel).subset he
  have hseenS₀_inv : ∀ j (hj : j < slots.length),
      let xq := slots[j]
      let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) (wPair n)
      (seenS₀[j]?.getD []).Nodup ∧
      rem₀[j]?.getD 0 = (if initSimpleAt d t₀ dirs₀ xq.1 xq.2 = true then 0
        else algAStep n t₀ xq.1 (xq.2 - d) - (seenS₀[j]?.getD []).length) ∧
      (∀ s ∈ seenS₀[j]?.getD [], (fighterU d).complexity (bitPair pfx s) ≤ 2 ^ n + d) ∧
      (∀ s k, k ≤ 2 ^ n → (bitPair pfx s, k) ∈ baseVTable (t₀ + 1) → s ∈ seenS₀[j]?.getD []) := by
    intro j hj
    have hssj : seenS₀[j]?.getD [] = initSeenSForSlot d l t₀ dirs₀ (wPair n) slots[j] := by
      simp [seenS₀, hj]
    refine ⟨by rw [hssj]; exact nodup_initSeenSForSlot _ _ _ _ _ _,
      (initRemVec_spec d l t₀ dirs₀ seenS₀).2 j hj, ?_, ?_⟩
    · intro s hs
      rw [hssj, mem_initSeenSForSlot_iff] at hs
      rcases hs with ⟨k, hk, hmemV⟩ | ⟨e, he, hle, hstr⟩
      · have hcv := (complexity_le_of_mem_baseVTable hmemV).trans hk
        exact (complexity_universalMachineStructure_le_iff hd1 (ecomplexity_baseV_ne_top _)).mpr
          (Or.inl (by dsimp only [n] at hcv ⊢; omega))
      · rcases e with ⟨⟨dType, l'⟩, ⟨z', q'⟩⟩
        dsimp only at hle hstr; rw [← hstr]
        exact (complexity_fighterU_le_of_mem_fighterDirs hd (hdirs₀_sub _ he)).trans hle
    · intro s k hk hmemV
      rw [hssj, mem_initSeenSForSlot_iff]; exact Or.inl ⟨k, hk, hmemV⟩
  have hresp_pres := aliceRespond_step_preserve hd gMeta₀ rem₀ rem₀ R R seenS₀ dirs₁ hdirs_sub
    rfl (vecLe_refl rem₀) (initRemVec_spec d l t₀ dirs₀ seenS₀).1 hwin₀
    (by simp [seenS₀, slots]) hseenS₀_inv
  refine ⟨resp.1, resp.2.1, R, resp.2.2.1, ?_, hresp_pres.2.1, hresp_pres.2.2.1,
    hresp_pres.2.2.2.1, le_rfl, by simp [vEventsAfter, R], hresp_pres.2.2.2.2.1,
    hresp_pres.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · rw [hst_eq, hlu_tail, hstAfter_eq]
    exact lookupGame_updateGame_self _ _ _
  · intro e he
    rw [fighterDirs_eq, hst_eq] at he
    rcases hmem_tail e he with h1 | h2
    · rw [hstAfter_eq] at h1
      dsimp only at h1
      rcases applySafetyChecks_mem_unlocked h1 with h1a | ⟨h3, j', hj', hslot', hrem0'⟩
      · rw [List.mem_append] at h1a
        rcases h1a with hd1' | hrf
        · dsimp only [dirs₁] at hd1'
          cases ha : aliceInit₀ with
          | true => simp only [ha, ↓reduceIte] at hd1'; exact Or.inl hd1'
          | false =>
            simp only [ha, Bool.false_eq_true, ↓reduceIte, List.mem_append,
              List.mem_singleton] at hd1'
            rcases hd1' with h0 | rfl
            · exact Or.inl h0
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by change flip₀ = true; simp [flip₀, ha]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hresp_pres.2.2.2.2.2.1 e hrf))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, j', hj', hslot', hrem0'⟩)))
    · exact Or.inr (Or.inl h2)
  · intro hfl
    have ha : aliceInit₀ = false := by
      cases h : aliceInit₀
      · rfl
      · exfalso; change (!aliceInit₀) = true at hfl; rw [h] at hfl; cases hfl
    apply hdirs_sub; rw [List.mem_append]; left
    dsimp only [dirs₁]; simp only [ha, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ List.mem_cons_self
  · intro j hj hrem0 hV
    rcases hnewP_trig j hj hrem0 hV with ⟨e', he', h3, he2⟩ | hmemP
    · exact ⟨e', hdirs_sub e' he', h3, he2⟩
    · refine ⟨((3, l), slots[j]), ?_, rfl, rfl⟩
      rw [fighterDirs_eq, hst_eq]
      apply hpref_tail.subset
      rw [hstAfter_eq]; dsimp only; rw [hsc_eq, List.mem_append]; exact Or.inr hmemP

private theorem levelInv_step {d l t : ℕ} (hd : dRes ≤ d) (hel : levelEligible d l = true)
    (ht : lastPairStep (levelN l) + 1 ≤ t) (hinv : LevelInv d l t) :
    LevelInv d l (t + 1) ∧
    ∀ gRec gRec', lookupGame (fighterState d t).1 l = some gRec →
      lookupGame (fighterState d (t + 1)).1 l = some gRec' →
      vecLe gRec'.2.1.2 gRec.2.1.2 := by
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 5) (le_trans (le_max_left _ _) hd)
  set n := levelN l
  set R := levelR l
  set slots := levelSlots d l
  set t₀ := lastPairStep n
  set dirs₀ := (stPre d l).2
  set evalTbl₀ := lvlEvalTbl₀ d l
  set target₀ := lvlTarget₀ d l
  set seenS₀ := lvlSeenS₀ d l
  set rem₀ := lvlRem₀ d l
  set flip₀ := lvlFlip₀ d l
  set gMeta₀ := lvlGMeta₀ d l
  obtain ⟨rem, bA, bB, seenS, hlu, hle₀, hsat, hwin, hbB_le, hbB_sub, hss_len, hslots_inv,
    hdirs_class, hdummy_in, hsafety_inv⟩ := hinv
  have hrem₀_len : rem₀.length = slots.length := (initRemVec_spec d l t₀ dirs₀ seenS₀).1
  have hrem_len : rem.length = slots.length := hle₀.1.trans hrem₀_len
  have ht_n : lastPairStep n + 1 ≤ t := ht
  have hl_le_t : l ≤ t := le_trans (level_le_lastPairStep_levelN hel) (by
    dsimp only [n] at ht_n; omega)
  cases hnew : baseVTableNew t with
  | none =>
    have hst_eq : fighterState d (t + 1) = fighterState d t := by
      rw [fighterState_succ, fighterStep_of_none hnew]
    have hvt_eq : baseVTable (t + 1) = baseVTable t := baseVTable_succ_eq_of_none hnew
    refine ⟨⟨rem, bA, bB, seenS, ?_, hle₀, hsat, hwin, hbB_le, ?_, hss_len, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hst_eq]; exact hlu
    · rw [vEventsAfter_succ_of_none hnew]; exact hbB_sub
    · intro j hj
      obtain ⟨h1, h2, h3, h4⟩ := hslots_inv j hj
      exact ⟨h1, h2, h3, fun s k hk hm ↦ h4 s k hk (by rwa [hvt_eq] at hm)⟩
    · intro e he; rw [fighterDirs_eq, hst_eq] at he; exact hdirs_class e he
    · intro hfl; rw [fighterDirs_eq, hst_eq]; exact hdummy_in hfl
    · intro j hj hr0 hV
      rw [fighterDirs_eq, hst_eq]; rw [hvt_eq] at hV; exact hsafety_inv j hj hr0 hV
    · intro gRec gRec' h1 h2
      rw [hst_eq, h1] at h2; cases h2; exact vecLe_refl _
  | some yk =>
    rcases yk with ⟨y_new, k_new⟩
    have hk_gt_n : n < k_new := by
      by_contra hle
      exact no_new_pair_le_after_lastPairStep (n := n) (by omega) (by omega) hnew
    have hlt_fold : (List.range l).foldl
        (fun acc l' ↦ processLevelStep d t l' y_new k_new acc) (fighterState d t) =
        fighterState d t :=
      foldl_processLevelStep_lt_after hel (by dsimp only [n] at ht_n; omega) hnew (List.range l)
        (fighterState d t) (fun l' hl' ↦ List.mem_range.mp hl')
    have hst_split : fighterState d (t + 1) =
        ((List.range (t - l)).map (l + 1 + ·)).foldl
          (fun acc l' ↦ processLevelStep d t l' y_new k_new acc)
          (processLevelStep d t l y_new k_new (fighterState d t)) := by
      rw [fighterState_succ, fighterStep_of_some hnew, range_split_at hl_le_t, List.foldl_append,
        List.foldl_cons, hlt_fold]
    by_cases h2n : k_new ≤ 2 ^ n
    · -- Active `updateLevelGame` branch (`n < k_new ≤ 2^n`)
      set stAfterL := updateLevelGame d t l y_new (fighterState d t)
      have hstepL : processLevelStep d t l y_new k_new (fighterState d t) = stAfterL :=
        processLevelStep_of_gt_le_two_pow hel hk_gt_n h2n
      rw [hstepL] at hst_split
      obtain ⟨hlu_tail, hpref_tail, hmem_tail⟩ := foldl_processLevelStep_gt (l := l)
        ((List.range (t - l)).map (l + 1 + ·)) stAfterL
        (fun l' hl' ↦ by
          simp only [List.mem_map, List.mem_range] at hl'
          obtain ⟨i, _, rfl⟩ := hl'; omega)
      set bob := applyBobEvent d l (wPair n) y_new rem bB seenS
      set resp := aliceRespond d l gMeta₀ rem₀ bob.1 bA bob.2.1 bob.2.2
      have hstAfter_eq : stAfterL =
          (updateGame (fighterState d t).1 l
            (gMeta₀, ((rem₀, resp.1), ((resp.2.1, bob.2.1), resp.2.2.1))),
           applySafetyChecks d l t resp.1 ((fighterState d t).2 ++ resp.2.2.2)) := by
        dsimp only [stAfterL]
        rw [updateLevelGame_of_some hlu]
      obtain ⟨hbob_len, hbob_ss_len, hbob_le, hbob_bB, hbob_cost1, hbob_comp⟩ :=
        applyBobEvent_spec (d := d) (l := l) (w := wPair n) (y_new := y_new)
          (rem := rem) (bB := bB) (seenS := seenS) hrem_len
      have hv_succ : vEventsAfter n (t + 1) = vEventsAfter n t + 1 := by
        rw [vEventsAfter_succ_of_some ht_n hnew, ite_eq_left h2n]
      have hv_le_R : vEventsAfter n (t + 1) ≤ R :=
        (vEventsAfter_le_restCount n (t + 1)).trans (restCount_two_pow_le_cExp n)
      have hbB_sub' : R - bB ≤ vEventsAfter n t := hbB_sub
      have hbB_pos : 1 ≤ bB := by omega
      have hcost_le_bB : vecCost rem bob.1 ≤ bB := hbob_cost1.trans hbB_pos
      have hwin_bob : AliceWins (evalFromTbl evalTbl₀) target₀ flip₀ bob.1 bA bob.2.1 := by
        rw [hbob_bB]
        exact aliceWins_mono_bob_step hwin hsat hbob_le hcost_le_bB
      obtain ⟨newP, hsc_eq, _, _, hnewP_trig⟩ :=
        applySafetyChecks_spec d l t resp.1 ((fighterState d t).2 ++ resp.2.2.2)
      have hdirs_sub : ∀ e ∈ (fighterState d t).2 ++ resp.2.2.2, e ∈ fighterDirs d (t + 1) := by
        intro e he
        rw [fighterDirs_eq, hst_split]
        apply hpref_tail.subset
        rw [hstAfter_eq]; dsimp only; rw [hsc_eq, List.mem_append]; exact Or.inl he
      have hbob_slots_inv : ∀ j (hj : j < slots.length),
          let xq := slots[j]
          let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) (wPair n)
          (bob.2.2[j]?.getD []).Nodup ∧
          bob.1[j]?.getD 0 = (if initSimpleAt d t₀ dirs₀ xq.1 xq.2 = true then 0
            else algAStep n t₀ xq.1 (xq.2 - d) - (bob.2.2[j]?.getD []).length) ∧
          (∀ s ∈ bob.2.2[j]?.getD [], (fighterU d).complexity (bitPair pfx s) ≤ 2 ^ n + d) ∧
          (∀ s k, k ≤ 2 ^ n → (bitPair pfx s, k) ∈ baseVTable (t + 1) →
            s ∈ bob.2.2[j]?.getD []) := by
        intro j hj
        obtain ⟨hnd_j, hrem_j, hcomp_j, hmem_j⟩ := hslots_inv j hj
        obtain ⟨hb1, hb2⟩ := hbob_comp j hj
        set xq := slots[j]
        set pfx := bitPair3 xq.1 (natBits (xq.2 - d)) (wPair n)
        set s_new := bitSnd y_new
        set cur := seenS[j]?.getD []
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hb2]; split_ifs with hc
          · rw [List.nodup_append]
            exact ⟨hnd_j, List.nodup_singleton _, fun a ha b hb heq ↦ by
              rw [List.mem_singleton.mp hb] at heq; exact hc.2 (heq ▸ ha)⟩
          · exact hnd_j
        · rw [hb1, hb2]
          change rem[j]?.getD 0 = (if initSimpleAt d t₀ dirs₀ xq.1 xq.2 = true then 0
            else algAStep n t₀ xq.1 (xq.2 - d) - cur.length) at hrem_j
          by_cases hc : bitPair pfx s_new = y_new ∧ s_new ∉ cur
          · rw [ite_eq_left hc, ite_eq_left hc, List.length_append, List.length_singleton]
            split_ifs at hrem_j ⊢ <;> omega
          · rw [ite_eq_right hc, ite_eq_right hc]
            split_ifs at hrem_j ⊢ <;> omega
        · intro s hs
          rw [hb2] at hs
          split_ifs at hs with hc
          · rw [List.mem_append, List.mem_singleton] at hs
            rcases hs with h1 | rfl
            · exact hcomp_j s h1
            · rw [hc.1]
              have hmemV : (y_new, k_new) ∈ baseVTable (t + 1) := by
                rw [baseVTable_succ_eq_append hnew]; simp
              have hcv := (complexity_le_of_mem_baseVTable hmemV).trans h2n
              exact (complexity_universalMachineStructure_le_iff hd1
                (ecomplexity_baseV_ne_top _)).mpr (Or.inl (by omega))
          · exact hcomp_j s hs
        · intro s k hk hmemV
          rw [baseVTable_succ_eq_append hnew, List.mem_append, List.mem_singleton] at hmemV
          rw [hb2]
          rcases hmemV with hprev | heq
          · split_ifs
            · exact List.mem_append_left _ (hmem_j s k hk hprev)
            · exact hmem_j s k hk hprev
          · rw [Prod.mk.injEq] at heq
            have hs_eq : s = s_new := by
              have := congrArg bitSnd heq.1
              simpa [bitSnd_bitPair, s_new] using this
            subst hs_eq
            by_cases hsin : s_new ∈ cur
            · split_ifs
              · exact List.mem_append_left _ hsin
              · exact hsin
            · have hc : bitPair pfx s_new = y_new ∧ s_new ∉ cur := ⟨heq.1, hsin⟩
              rw [ite_eq_left hc]
              exact List.mem_append_right _ List.mem_cons_self
      have hresp_pres := aliceRespond_step_preserve hd gMeta₀ rem₀ bob.1 bA bob.2.1 bob.2.2
        (fighterState d t).2 hdirs_sub rfl (vecLe_trans hbob_le hle₀) hrem₀_len hwin_bob
        hbob_ss_len hbob_slots_inv
      have hrem_drop : vecLe resp.1 rem := vecLe_trans hresp_pres.1 hbob_le
      have hlu_next : lookupGame (fighterState d (t + 1)).1 l =
          some (gMeta₀, ((rem₀, resp.1), ((resp.2.1, bob.2.1), resp.2.2.1))) := by
        rw [hst_split, hlu_tail, hstAfter_eq]
        exact lookupGame_updateGame_self _ _ _
      have hbob_bB' : bob.2.1 = bB - vecCost rem bob.1 := hbob_bB
      have hbob_cost1' : vecCost rem bob.1 ≤ 1 := hbob_cost1
      have hbB_next_le : bob.2.1 ≤ R := by omega
      have hbB_next_sub : R - bob.2.1 ≤ vEventsAfter n (t + 1) := by omega
      refine ⟨⟨resp.1, resp.2.1, bob.2.1, resp.2.2.1, hlu_next, hresp_pres.2.1,
        hresp_pres.2.2.1, hresp_pres.2.2.2.1, hbB_next_le, hbB_next_sub, hresp_pres.2.2.2.2.1,
        hresp_pres.2.2.2.2.2.2, ?_, ?_, ?_⟩, ?_⟩
      · intro e he
        rw [fighterDirs_eq, hst_split] at he
        rcases hmem_tail e he with h1 | h2
        · rw [hstAfter_eq] at h1
          dsimp only at h1
          rcases applySafetyChecks_mem_unlocked h1 with h1a | ⟨h3, j', hj', hslot', hrem0'⟩
          · rw [List.mem_append] at h1a
            rcases h1a with hprev | hrf
            · rcases hdirs_class e hprev with c0 | cgt | c1 | c2 | ⟨c3, j', hj', hslot', hr0⟩
              · exact Or.inl c0
              · exact Or.inr (Or.inl cgt)
              · exact Or.inr (Or.inr (Or.inl c1))
              · exact Or.inr (Or.inr (Or.inr (Or.inl c2)))
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨c3, j', hj', hslot', ?_⟩)))
                have hj_lt_rem : j' < rem.length := by rw [hrem_len]; exact hj'
                have hj_lt_resp : j' < resp.1.length := by rw [hrem_drop.1]; exact hj_lt_rem
                have hle_j := hrem_drop.2 j'
                rw [List.getElem?_eq_getElem hj_lt_rem, Option.getD_some] at hr0 hle_j
                rw [List.getElem?_eq_getElem hj_lt_resp, Option.getD_some] at hle_j ⊢
                omega
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hresp_pres.2.2.2.2.2.1 e hrf))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, j', hj', hslot', hrem0'⟩)))
        · exact Or.inr (Or.inl h2)
      · intro hfl; exact (fighterDirs_prefix_step d t).subset (hdummy_in hfl)
      · intro j hj hrem0 hV
        rcases hnewP_trig j hj hrem0 hV with ⟨e', he', h3, he2⟩ | hmemP
        · exact ⟨e', hdirs_sub e' he', h3, he2⟩
        · refine ⟨((3, l), slots[j]), ?_, rfl, rfl⟩
          rw [fighterDirs_eq, hst_split]
          apply hpref_tail.subset
          rw [hstAfter_eq]; dsimp only; rw [hsc_eq, List.mem_append]; exact Or.inr hmemP
      · intro gRec gRec' h1 h2
        rw [hlu] at h1; cases h1
        rw [hlu_next] at h2; cases h2
        exact hrem_drop
    · -- High-complexity event (`k_new > 2^n`): level `l` does nothing!
      have hgt2n : 2 ^ n < k_new := Nat.lt_of_not_le h2n
      rw [processLevelStep_of_gt_two_pow hgt2n] at hst_split
      obtain ⟨hlu_tail, hpref_tail, hmem_tail⟩ := foldl_processLevelStep_gt (l := l)
        ((List.range (t - l)).map (l + 1 + ·)) (fighterState d t)
        (fun l' hl' ↦ by
          simp only [List.mem_map, List.mem_range] at hl'
          obtain ⟨i, _, rfl⟩ := hl'; omega)
      have hlu_next : lookupGame (fighterState d (t + 1)).1 l =
          some (gMeta₀, ((rem₀, rem), ((bA, bB), seenS))) := by
        rw [hst_split, hlu_tail, hlu]
      have hv_eq : vEventsAfter n (t + 1) = vEventsAfter n t := by
        rw [vEventsAfter_succ_of_some ht_n hnew, ite_eq_right h2n, add_zero]
      refine ⟨⟨rem, bA, bB, seenS, hlu_next, hle₀, hsat, hwin, hbB_le, by rw [hv_eq]; exact hbB_sub,
        hss_len, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro j hj
        obtain ⟨h1, h2, h3, h4⟩ := hslots_inv j hj
        refine ⟨h1, h2, h3, fun s k hk hmemV ↦ ?_⟩
        rw [baseVTable_succ_eq_append hnew, List.mem_append, List.mem_singleton] at hmemV
        rcases hmemV with hprev | heq
        · exact h4 s k hk hprev
        · rw [Prod.mk.injEq] at heq
          dsimp only [n] at hgt2n; omega
      · intro e he
        rw [fighterDirs_eq, hst_split] at he
        rcases hmem_tail e he with hprev | hgt
        · exact hdirs_class e hprev
        · exact Or.inr (Or.inl hgt)
      · intro hfl; exact (fighterDirs_prefix_step d t).subset (hdummy_in hfl)
      · intro j hj hr0 ⟨k, hk, hmemV⟩
        rw [baseVTable_succ_eq_append hnew, List.mem_append, List.mem_singleton] at hmemV
        rcases hmemV with hprev | heq
        · obtain ⟨e, he, h3, he2⟩ := hsafety_inv j hj hr0 ⟨k, hk, hprev⟩
          exact ⟨e, (fighterDirs_prefix_step d t).subset he, h3, he2⟩
        · rw [Prod.mk.injEq] at heq
          have hms := mem_levelSlots_iff.mp (List.getElem_mem hj)
          have hs := levelEligible_spec hel
          rw [levelMaxQ_eq] at hs
          dsimp only [n] at hgt2n
          have hslot_lt : (levelSlots d l)[j].2 < (levelSlots d l)[j].1.length + cLenV + d :=
            hms.2.2
          have hlen_le : (levelSlots d l)[j].1.length ≤ levelQ d l := hms.1
          omega
      · intro gRec gRec' h1 h2
        rw [hlu] at h1; cases h1
        rw [hlu_next] at h2; cases h2
        exact vecLe_refl _

private theorem levelInv_all {d l : ℕ} (hd : dRes ≤ d) (hel : levelEligible d l = true) :
    ∀ t, lastPairStep (levelN l) + 1 ≤ t → LevelInv d l t := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact levelInv_base hd hel
  | succ k ih =>
    rw [show lastPairStep (levelN l) + 1 + (k + 1) = (lastPairStep (levelN l) + 1 + k) + 1 by omega]
    exact (levelInv_step hd hel (Nat.le_add_right _ _) ih).1

private theorem rem_mono_of_ge {d l : ℕ} (hd : dRes ≤ d) (hel : levelEligible d l = true)
    {t₁ t₂ : ℕ} (h₁ : lastPairStep (levelN l) + 1 ≤ t₁) (h12 : t₁ ≤ t₂)
    {gRec₁ gRec₂ : GameRecord}
    (hlu₁ : lookupGame (fighterState d t₁).1 l = some gRec₁)
    (hlu₂ : lookupGame (fighterState d t₂).1 l = some gRec₂) :
    vecLe gRec₂.2.1.2 gRec₁.2.1.2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction k generalizing gRec₂ with
  | zero => rw [add_zero, hlu₁] at hlu₂; cases hlu₂; exact vecLe_refl _
  | succ k ih =>
    have hinv_k := levelInv_all hd hel (t₁ + k) (by omega)
    obtain ⟨rem_k, bA_k, bB_k, seenS_k, hlu_k, _⟩ := hinv_k
    have hstep := (levelInv_step hd hel (by omega)
      (levelInv_all hd hel (t₁ + k) (by omega))).2 _ _ hlu_k hlu₂
    exact vecLe_trans hstep (ih hlu_k)

/-! ### Stabilization, exact limit oracle agreement, and diagonalization -/

private theorem not_computableInPolyTimeWithOracle_countSimple_fighterU {d : ℕ} (hd : dMain ≤ d) :
    ¬ ComputableInPolyTimeWithOracle (cumulativeOracle (fighterU d))
        (countSimple (fighterU d)) encUnary encNat := by
  classical
  have hdKey : dKey ≤ d := le_trans (le_max_left _ _) hd
  have hdRes : dRes ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hdReal : dReal ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 5) (le_trans (le_max_left _ _) hdRes)
  intro hcomp
  obtain ⟨desc, _, hdesc_eval⟩ := exists_enumOracleDesc_of_computableInPolyTimeWithOracle hcomp
  obtain ⟨l, hl_desc, hel⟩ := exists_eligible_level_of_desc d desc
  have hs_el := levelEligible_spec hel
  set n := levelN l
  set m := levelM d l
  set Q := levelQ d l
  set slots := levelSlots d l
  set t₀ := lastPairStep n
  set dirs₀ := (stPre d l).2
  set evalTbl₀ := lvlEvalTbl₀ d l
  set target₀ := lvlTarget₀ d l
  set seenS₀ := lvlSeenS₀ d l
  set flip₀ := lvlFlip₀ d l
  set dummy₀ := pickDummy d l t₀ dirs₀
  -- Helper extracting `rem` at any step `t ≥ t₀ + 1`:
  let remAt : ℕ → List ℕ := fun t ↦
    match lookupGame (fighterState d t).1 l with
    | Option.none => []
    | some gRec => gRec.2.1.2
  have hremAt_eq : ∀ t (ht : t₀ + 1 ≤ t) gRec,
      lookupGame (fighterState d t).1 l = some gRec → remAt t = gRec.2.1.2 := by
    intro t _ gRec hlu; simp [remAt, hlu]
  -- Stabilization of `remAt`: find minimum sum achieved for `t ≥ t₀ + 1`.
  have hex_sum : ∃ s : ℕ, ∃ k : ℕ, vecSum (remAt (t₀ + 1 + k)) = s := ⟨_, 0, rfl⟩
  let sMin := Nat.find hex_sum
  obtain ⟨kStab, hkStab⟩ := Nat.find_spec hex_sum
  set TStab := t₀ + 1 + kStab
  have hTStab_ge : t₀ + 1 ≤ TStab := Nat.le_add_right _ _
  have hinv_stab := levelInv_all hdRes hel TStab hTStab_ge
  obtain ⟨remInf, bAInf, bBInf, seenSInf, hlu_stab, hle0_stab, hsat_stab, _, _, _, _,
    hslots_stab, _, hdummy_stab, _⟩ := hinv_stab
  have hrem_stab : ∀ t ≥ TStab, ∀ gRec,
      lookupGame (fighterState d t).1 l = some gRec → gRec.2.1.2 = remInf := by
    intro t ht gRec hlu_t
    have hle := rem_mono_of_ge hdRes hel hTStab_ge ht hlu_stab hlu_t
    have h2 : remAt TStab = remInf := hremAt_eq TStab hTStab_ge _ hlu_stab
    have hsum_le : vecSum gRec.2.1.2 ≤ sMin := by
      have h1 := vecSum_le_of_vecLe hle
      dsimp only at h1
      rw [h2] at hkStab
      dsimp only [sMin]
      omega
    have hsum_ge : sMin ≤ vecSum gRec.2.1.2 := by
      by_contra hlt
      have hk' : ∃ k', vecSum (remAt (t₀ + 1 + k')) = vecSum gRec.2.1.2 :=
        ⟨t - (t₀ + 1), by
          rw [show t₀ + 1 + (t - (t₀ + 1)) = t by omega, hremAt_eq t (by omega) gRec hlu_t]⟩
      exact Nat.find_min hex_sum
        (show vecSum gRec.2.1.2 < Nat.find hex_sum by dsimp only [sMin] at hlt; omega) hk'
    have hsum_eq : vecSum gRec.2.1.2 = vecSum remInf := by
      rw [h2] at hkStab
      dsimp only [sMin] at hsum_le hsum_ge
      omega
    exact eq_of_vecLe_of_vecSum_eq hle hsum_eq
  -- Helper: any directive in `fighterDirs d t` (for any `t`) obeys the post-reset classification at
  -- `T' = max t TStab` with `rem = remInf`:
  have hdirs_global : ∀ t (e : DirEntry), e ∈ fighterDirs d t →
      e ∈ dirs₀ ∨ l < e.1.2 ∨
      (e.1 = (1, l) ∧ e.2 = (dummy₀, m) ∧ flip₀ = true) ∨
      (e.1 = (2, l) ∧ e.2.2 = 2 ^ n + d) ∨
      (e.1 = (3, l) ∧ ∃ j' < slots.length, slots[j']? = some e.2 ∧ remInf[j']?.getD 1 = 0) := by
    intro t e he
    set T' := max t TStab
    have hT'_ge : TStab ≤ T' := Nat.le_max_right _ _
    have he' : e ∈ fighterDirs d T' := (fighterDirs_prefix (Nat.le_max_left t TStab)).subset he
    have hinv' := levelInv_all hdRes hel T' (le_trans hTStab_ge hT'_ge)
    obtain ⟨rem', _, _, _, hlu', _, _, _, _, _, _, _, hclass', _, _⟩ := hinv'
    have hreq : rem' = remInf := hrem_stab T' hT'_ge _ hlu'
    rw [hreq] at hclass'
    exact hclass' e he'
  -- Helper: any directive with `l < e.1.2` has `2 ^ n + d < e.2.2`:
  have hgt_len : ∀ t (e : DirEntry), e ∈ fighterDirs d t → l < e.1.2 → 2 ^ n + d < e.2.2 := by
    intro t e he hgt
    obtain ⟨hel', hbr⟩ := mem_fighterDirs_spec he
    have hs' := levelEligible_spec hel'
    have hbot : levelM d e.1.2 ≤ e.2.2 := by
      rcases hbr with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, hlo, _, _⟩
      · omega
      · rw [hq, levelM_eq]; have := Nat.lt_two_pow_self (n := levelN e.1.2); omega
      · omega
    have htow : 2 ^ n ≤ tower (2 * e.1.2 - 1) := by
      rw [show n = levelN l from rfl, levelN_eq, ← tower_succ]
      exact tower_strictMono.monotone (by omega)
    rw [levelM_eq] at hbot
    omega
  have h1le_n : 4 ≤ n := by
    calc 4 = tower 2 := by rw [tower_succ, tower_succ, tower_zero]; decide
      _ ≤ tower (2 * l) := tower_strictMono.monotone (by omega)
  have hn_le_log : n ≤ n ^ Nat.log 2 n := by
    have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
    calc n = n ^ 1 := (pow_one _).symm
      _ ≤ n ^ Nat.log 2 n := Nat.pow_le_pow_right (by omega) hlog1
  have hm_lt_2n : m < 2 ^ n := by dsimp only [m]; rw [levelM_eq]; omega
  -- **Step 1: Exact value of `countSimple (fighterU d) m`**:
  have hsimpleM_eq : simpleStrings (fighterU d) m =
      if flip₀ = true then insert dummy₀ (↑(initSimpleMList d l t₀ dirs₀).toFinset)
      else ↑(initSimpleMList d l t₀ dirs₀).toFinset := by
    ext x
    have hx_simp : x ∈ simpleStrings (fighterU d) m ↔ (fighterU d).complexity x ≤ m := by
      change (fighterU d).ecomplexity x ≤ (m : ℕ) ↔ _
      rw [fighterU_eq, ← natCast_complexity (ecomplexity_universalMachineStructure_ne_top hd1
        (ecomplexity_baseV_ne_top x)), Nat.cast_le]
    rw [hx_simp, fighterU_eq,
      complexity_universalMachineStructure_le_iff hd1 (ecomplexity_baseV_ne_top x)]
    have hmd : m - d = n := by dsimp only [m]; rw [levelM_eq]; omega
    constructor
    · intro h
      have hcase : x ∈ initSimpleMList d l t₀ dirs₀ ∨ (x = dummy₀ ∧ flip₀ = true) := by
        rcases h with hV | ⟨_, p, hplen, hprod⟩
        · left
          rw [hmd] at hV
          obtain ⟨k, hk, hmemV⟩ := mem_baseVTable_lastPairStep_of_complexity_le hV.2
          exact mem_initSimpleMList_iff.mpr (Or.inl ⟨k, hk, hmemV⟩)
        · obtain ⟨t, dType, l', hdir⟩ := exists_mem_fighterDirs_of_fighterG_produces hprod
          have hq_le : p.length + 1 ≤ m := by omega
          rcases hdirs_global t _ hdir with
            h0 | hgt | ⟨_, h2, hfl⟩ | ⟨_, h2n⟩ | ⟨_, j', hj', hslot', _⟩
          · exact Or.inl (mem_initSimpleMList_iff.mpr (Or.inr ⟨_, h0, rfl, hq_le⟩))
          · have := hgt_len t _ hdir hgt; dsimp only at this; omega
          · rw [Prod.mk.injEq] at h2; exact Or.inr ⟨h2.1, hfl⟩
          · dsimp only at h2n; omega
          · rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hslot'
            have hms := mem_levelSlots_iff.mp (List.getElem_mem hj')
            have : m + 1 ≤ p.length + 1 := by
              have hq' : slots[j'].2 = p.length + 1 := congrArg Prod.snd hslot'
              rw [← hq']; exact hms.2.1
            omega
      by_cases hfl : flip₀ = true
      · rw [ite_eq_left hfl, Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset]
        rcases hcase with h1 | ⟨rfl, _⟩
        · exact Or.inr h1
        · exact Or.inl rfl
      · rw [ite_eq_right hfl, Finset.mem_coe, List.mem_toFinset]
        rcases hcase with h1 | ⟨_, htr⟩
        · exact h1
        · exact absurd htr hfl
    · intro hx
      have hmem_or : x ∈ initSimpleMList d l t₀ dirs₀ ∨ (x = dummy₀ ∧ flip₀ = true) := by
        by_cases hfl : flip₀ = true
        · rw [ite_eq_left hfl, Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset] at hx
          rcases hx with rfl | h1
          · exact Or.inr ⟨rfl, hfl⟩
          · exact Or.inl h1
        · rw [ite_eq_right hfl, Finset.mem_coe, List.mem_toFinset] at hx
          exact Or.inl hx
      rcases hmem_or with hinit | ⟨rfl, hfl⟩
      · rw [mem_initSimpleMList_iff] at hinit
        rcases hinit with ⟨k, hk, hmemV⟩ | ⟨e, he, rfl, hle⟩
        · left; have := (complexity_le_of_mem_baseVTable hmemV).trans hk; omega
        · rcases e with ⟨⟨dType, l'⟩, ⟨x', q'⟩⟩
          dsimp only at hle ⊢
          have hmem_f : ((dType, l'), (x', q')) ∈ fighterDirs d (t₀ + 1) :=
            (stPre_dirs_prefix_succ hel).subset he
          have hcu := (complexity_fighterU_le_of_mem_fighterDirs hdRes hmem_f).trans hle
          exact (complexity_universalMachineStructure_le_iff hd1
            (ecomplexity_baseV_ne_top x')).mp hcu
      · have hcu := complexity_fighterU_le_of_mem_fighterDirs hdRes (hdummy_stab hfl)
        exact (complexity_universalMachineStructure_le_iff hd1
          (ecomplexity_baseV_ne_top dummy₀)).mp hcu
  have hcountM : countSimple (fighterU d) m = if flip₀ = true then target₀ + 1 else target₀ := by
    rw [countSimple_eq, hsimpleM_eq]
    have hnd := nodup_initSimpleMList d l t₀ dirs₀
    have hnot : dummy₀ ∉ initSimpleMList d l t₀ dirs₀ := (pickDummy_spec d l t₀ dirs₀).1
    by_cases hfl : flip₀ = true
    · rw [ite_eq_left hfl, ite_eq_left hfl,
        Set.ncard_insert_of_notMem (by simp [hnot]) (Finset.finite_toSet _),
        Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
    · rw [ite_eq_right hfl, ite_eq_right hfl, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  -- **Step 2: Agreement between `gameOracle ... (unlocked remInf)` and `cumulativeOracle U`**:
  have horacle_agree : ∀ w : List Bool, w.length < Q →
      gameOracle d t₀ dirs₀ slots (unlocked remInf) w =
        decide (w ∈ cumulativeOracle (fighterU d)) := by
    intro w hw_lt
    rw [Bool.eq_iff_iff, decide_eq_true_eq, gameOracle_eq_true_iff,
      mem_cumulativeOracle_iff_decodeOracleQuery]
    cases hdq : decodeOracleQuery w with
    | none => simp
    | some xq =>
      rcases xq with ⟨x, q⟩
      simp only [Option.some.injEq, Prod.mk.injEq]
      have hiff_l : ∀ P : List Bool → ℕ → Prop,
          (∃ x' q', (x = x' ∧ q = q') ∧ P x' q') ↔ P x q := by
        intro P; constructor
        · rintro ⟨x', q', ⟨rfl, rfl⟩, hP⟩; exact hP
        · intro hP; exact ⟨x, q, ⟨rfl, rfl⟩, hP⟩
      rw [hiff_l, hiff_l]
      have hw_enc : w = encPair encBits encNat (x, q) := decodeOracleQuery_eq_some_iff.mp hdq
      have hx_le_w : x.length ≤ w.length := by
        have hlen_w : w.length = 2 * x.length + 1 + q.bits.length := by
          rw [hw_enc]; enc_len [encBits_apply, encNat_apply]
        omega
      have hx_lt_Q : x.length < Q := lt_of_le_of_lt hx_le_w hw_lt
      have hne_dummy : x ≠ dummy₀ := by
        have hdm : Q < dummy₀.length := (pickDummy_spec d l t₀ dirs₀).2.1
        intro heq; subst heq; omega
      have hU_iff : (fighterU d).ecomplexity x ≤ q ↔ (fighterU d).complexity x ≤ q := by
        rw [fighterU_eq, ← natCast_complexity (ecomplexity_universalMachineStructure_ne_top hd1
          (ecomplexity_baseV_ne_top x)), Nat.cast_le]
      rw [hU_iff]
      constructor
      · -- (→) Virtual oracle says `true` ⇒ `(fighterU d).complexity x ≤ q`:
        rintro (htriv | hinit | ⟨j, hj, hx_j, hq_j, hu_j⟩)
        · have hcv := complexity_baseV_le_length_add_cLenV x
          exact (complexity_universalMachineStructure_le_iff hd1 (ecomplexity_baseV_ne_top x)).mpr
            (Or.inl (by omega))
        · rw [initSimpleAt_eq_true_iff] at hinit
          rcases hinit with ⟨p, hp, rfl, hpd⟩ | ⟨e, he, rfl, hle⟩
          · have hcv := complexity_le_of_mem_baseVTable hp
            exact (complexity_universalMachineStructure_le_iff hd1
              (ecomplexity_baseV_ne_top p.1)).mpr (Or.inl (by omega))
          · rcases e with ⟨⟨dType, l'⟩, ⟨x', q'⟩⟩
            dsimp only at hle ⊢
            exact (complexity_fighterU_le_of_mem_fighterDirs hdRes
              ((stPre_dirs_prefix_succ hel).subset he)).trans hle
        · rw [List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hx_j
          rw [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at hq_j
          set q' := slots[j].2
          have hslot_eq : slots[j] = (x, q') := Prod.ext hx_j rfl
          have hremInf_len : remInf.length = slots.length :=
            hle0_stab.1.trans (initRemVec_spec d l t₀ dirs₀ seenS₀).1
          have hremInf_0 : remInf[j]?.getD 1 = 0 := by
            have hj_r : j < remInf.length := by omega
            have hu_eq : (unlocked remInf)[j]? = some (decide (remInf[j] = 0)) := by
              simp [unlocked_eq, List.getElem?_map, List.getElem?_eq_getElem hj_r]
            rw [hu_eq, Option.getD_some, decide_eq_true_eq] at hu_j
            rw [List.getElem?_eq_getElem hj_r, Option.getD_some]; exact hu_j
          by_cases hinit' : initSimpleAt d t₀ dirs₀ x q' = true
          · rw [initSimpleAt_eq_true_iff] at hinit'
            rcases hinit' with ⟨p, hp, rfl, hpd⟩ | ⟨e, he, rfl, hle⟩
            · have hcv := complexity_le_of_mem_baseVTable hp
              exact (complexity_universalMachineStructure_le_iff hd1
                (ecomplexity_baseV_ne_top p.1)).mpr (Or.inl (by omega))
            · rcases e with ⟨⟨dType, l'⟩, ⟨x', q''⟩⟩
              dsimp only at hle ⊢
              exact (complexity_fighterU_le_of_mem_fighterDirs hdRes
                ((stPre_dirs_prefix_succ hel).subset he)).trans (hle.trans hq_j)
          · obtain ⟨hnd_j, hrem_j, hcomp_j, _⟩ := hslots_stab j hj
            rw [hslot_eq] at hrem_j hcomp_j
            dsimp only at hrem_j hcomp_j
            rw [ite_eq_right hinit'] at hrem_j
            have hremInf_0' : remInf[j]?.getD 0 = 0 := by
              have hj_r : j < remInf.length := by omega
              rw [List.getElem?_eq_getElem hj_r, Option.getD_some] at hremInf_0 ⊢; exact hremInf_0
            change remInf[j]?.getD 0 =
              algAStep n t₀ x (q' - d) - (seenSInf[j]?.getD []).length at hrem_j
            have hB_le : algAStep n t₀ x (q' - d) ≤ (seenSInf[j]?.getD []).length := by omega
            have hsub_ext : (↑(seenSInf[j]?.getD []).toFinset : Set (List Bool)) ⊆
                {s | (fighterU d).complexity
                  (bitPair (bitPair3 x (natBits (q' - d)) (wPair n)) s) ≤ 2 ^ n + d} := by
              intro s hs
              exact hcomp_j s (List.mem_toFinset.mp (Finset.mem_coe.mp hs))
            have hfin_ext : {s : List Bool | (fighterU d).complexity
                (bitPair (bitPair3 x (natBits (q' - d)) (wPair n)) s) ≤ 2 ^ n + d}.Finite := by
              have hvol := (ncard_fighterU_le_two_pow_add hdRes hel).1
              have hinj : Function.Injective
                  (fun s : List Bool ↦ bitPair (bitPair3 x (natBits (q' - d)) (wPair n)) s) :=
                fun s₁ s₂ h ↦ (Prod.mk.inj (bitPair_injective h)).2
              exact hvol.preimage hinj.injOn
            have hnc_ge : algAStep n t₀ x (q' - d) ≤
                ({s | (fighterU d).complexity
                  (bitPair (bitPair3 x (natBits (q' - d)) (wPair n)) s) ≤ 2 ^ n + d}).ncard := by
              have h1 := Set.ncard_le_ncard hsub_ext hfin_ext
              rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd_j] at h1
              exact hB_le.trans h1
            have hslot_mem : (x, q') ∈ slots := hslot_eq ▸ List.getElem_mem hj
            have hcv_x : baseV.complexity x ≤ q' - d / 2 :=
              realization_lemma hdKey hdRes hdReal hel hslot_mem hnc_ge
            obtain ⟨Tv, kv, hkv, hmemV⟩ := exists_mem_baseVTable_of_complexity_le hcv_x
            set T' := max Tv TStab
            have hinv' := levelInv_all hdRes hel T' (le_trans hTStab_ge (Nat.le_max_right _ _))
            obtain ⟨rem', _, _, _, hlu', _, _, _, _, _, _, _, _, _, hsafety'⟩ := hinv'
            have hreq : rem' = remInf := hrem_stab T' (Nat.le_max_right _ _) _ hlu'
            rw [hreq] at hsafety'
            have hmemV' : (x, kv) ∈ baseVTable T' :=
              (baseVTable_prefix (Nat.le_max_left _ _)).subset hmemV
            obtain ⟨e, he_dir, _, he2⟩ := hsafety' j hj hremInf_0
              ⟨kv, by rw [hslot_eq]; exact hkv, by rw [hslot_eq]; exact hmemV'⟩
            rcases e with ⟨⟨dType, l'⟩, ⟨x', q''⟩⟩
            rw [hslot_eq] at he2
            dsimp only at he2; rw [Prod.mk.injEq] at he2
            obtain ⟨rfl, rfl⟩ := he2
            exact (complexity_fighterU_le_of_mem_fighterDirs hdRes he_dir).trans hq_j
      · -- (←) `(fighterU d).complexity x ≤ q` ⇒ virtual oracle says `true`:
        intro hcu
        by_cases htriv : x.length + cLenV + d ≤ q
        · exact Or.inl htriv
        · by_cases hinit : initSimpleAt d t₀ dirs₀ x q = true
          · exact Or.inr (Or.inl hinit)
          · have hq_gt_m : m + 1 ≤ q := by
              by_contra hle_m
              have hqm : q ≤ m := by omega
              have hle_u := (complexity_universalMachineStructure_le_iff hd1
                (ecomplexity_baseV_ne_top x)).mp hcu
              rcases hle_u with hV | ⟨_, p, hplen, hprod⟩
              · obtain ⟨Tx, k, hk, hmemT⟩ :=
                  exists_mem_baseVTable_of_complexity_le (show baseV.complexity x ≤ q - d by omega)
                have hkn : k ≤ n := by dsimp only [m] at hqm; rw [levelM_eq] at hqm; omega
                have hmemV : (x, k) ∈ baseVTable (t₀ + 1) :=
                  mem_baseVTable_lastPairStep_of_mem hkn hmemT
                have htr : initSimpleAt d t₀ dirs₀ x q = true :=
                  initSimpleAt_eq_true_iff.mpr (Or.inl ⟨(x, k), hmemV, rfl, by omega⟩)
                exact hinit htr
              · obtain ⟨t, dType, l', hdir⟩ := exists_mem_fighterDirs_of_fighterG_produces hprod
                rcases hdirs_global t _ hdir with
                  h0 | hgt | ⟨_, h2, _⟩ | ⟨_, h2n⟩ | ⟨_, j', hj', hslot', _⟩
                · exact hinit (initSimpleAt_eq_true_iff.mpr
                    (Or.inr ⟨_, h0, rfl, by dsimp only; omega⟩))
                · have := hgt_len t _ hdir hgt; dsimp only at this; omega
                · rw [Prod.mk.injEq] at h2; exact hne_dummy h2.1
                · dsimp only at h2n; omega
                · rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hslot'
                  have hms := mem_levelSlots_iff.mp (List.getElem_mem hj')
                  have : m + 1 ≤ p.length + 1 := by
                    have hq' : slots[j'].2 = p.length + 1 := congrArg Prod.snd hslot'
                    rw [← hq']; exact hms.2.1
                  omega
            have hslot_mem : (x, q) ∈ slots :=
              mem_levelSlots_iff.mpr ⟨le_of_lt hx_lt_Q, hq_gt_m, Nat.lt_of_not_le htriv⟩
            obtain ⟨j, hj, hslot_j⟩ := List.getElem_of_mem hslot_mem
            have hle_u := (complexity_universalMachineStructure_le_iff hd1
              (ecomplexity_baseV_ne_top x)).mp hcu
            rcases hle_u with hV | ⟨_, p, hplen, hprod⟩
            · -- `baseV.complexity x ≤ q - d`: Key Lemma Property 1 forces `remInf[j] = 0`!
              have hnq : n ≤ q - d := by dsimp only [m] at hq_gt_m; rw [levelM_eq] at hq_gt_m; omega
              have hqlt : q - d < n ^ Nat.log 2 n := by rw [levelMaxQ_eq] at hs_el; omega
              have hxlen : x.length ≤ n ^ Nat.log 2 n := by rw [levelMaxQ_eq] at hs_el; omega
              have hkey1 : algAStep n t₀ x (q - d) ≤
                  (extSet n (bitPair3 x (natBits (q - d)) (wPair n))).ncard :=
                (key_lemma_at_params (2 * l) (q - d) d x hs_el.2.1 hdKey hnq hqlt hxlen).1 hV.2
              set pfx := bitPair3 x (natBits (q - d)) (wPair n)
              have hfinE := finite_extSet n pfx
              have hch : ∀ s ∈ hfinE.toFinset,
                  ∃ T k, k ≤ 2 ^ n ∧ (bitPair pfx s, k) ∈ baseVTable T := by
                intro s hs
                have hcs : baseV.complexity (bitPair pfx s) ≤ 2 ^ n :=
                  mem_extSet.mp (hfinE.mem_toFinset.mp hs)
                exact exists_mem_baseVTable_of_complexity_le hcs
              choose Tof hTof using hch
              let Tmax := max TStab
                (hfinE.toFinset.sup fun s ↦ if hs : s ∈ hfinE.toFinset then Tof s hs else 0)
              have hinv_max :=
                levelInv_all hdRes hel Tmax (le_trans hTStab_ge (Nat.le_max_left _ _))
              obtain ⟨remM, _, _, seenSM, hluM, _, _, _, _, _, _, hslotsM, _, _, _⟩ := hinv_max
              have hreq : remM = remInf := hrem_stab Tmax (Nat.le_max_left _ _) _ hluM
              rw [hreq] at hslotsM
              obtain ⟨_, hrem_j, _, hmem_j⟩ := hslotsM j hj
              rw [hslot_j] at hrem_j hmem_j
              dsimp only at hrem_j hmem_j
              rw [ite_eq_right hinit] at hrem_j
              have hsub_seen : extSet n pfx ⊆ ↑(seenSM[j]?.getD []).toFinset := by
                intro s hs
                have hms : s ∈ hfinE.toFinset := hfinE.mem_toFinset.mpr hs
                obtain ⟨k, hk, hmemV⟩ := hTof s hms
                have hleT : Tof s hms ≤ Tmax := by
                  have hsup := Finset.le_sup
                    (f := fun s ↦ if hs : s ∈ hfinE.toFinset then Tof s hs else 0) hms
                  have h1 : Tof s hms ≤ hfinE.toFinset.sup
                      (fun s ↦ if hs : s ∈ hfinE.toFinset then Tof s hs else 0) := by
                    simpa only [hms, ↓reduceDIte] using hsup
                  exact le_trans h1 (Nat.le_max_right _ _)
                rw [Finset.mem_coe, List.mem_toFinset]
                exact hmem_j s k hk ((baseVTable_prefix hleT).subset hmemV)
              have hcard_le : (extSet n pfx).ncard ≤ (seenSM[j]?.getD []).length := by
                calc (extSet n pfx).ncard
                    ≤ (↑(seenSM[j]?.getD []).toFinset : Set (List Bool)).ncard :=
                      Set.ncard_le_ncard hsub_seen (Finset.finite_toSet _)
                  _ = (seenSM[j]?.getD []).toFinset.card := Set.ncard_coe_finset _
                  _ ≤ (seenSM[j]?.getD []).length := List.toFinset_card_le _
              change remInf[j]?.getD 0 =
                algAStep n t₀ x (q - d) - (seenSM[j]?.getD []).length at hrem_j
              have hremInf_0 : remInf[j]?.getD 0 = 0 := by omega
              have hremInf_len : remInf.length = slots.length :=
                hle0_stab.1.trans (initRemVec_spec d l t₀ dirs₀ seenS₀).1
              have hj_r : j < remInf.length := by omega
              refine Or.inr (Or.inr ⟨j, hj, by simp [List.getElem?_eq_getElem hj, hslot_j],
                by simp [List.getElem?_eq_getElem hj, hslot_j], ?_⟩)
              rw [List.getElem?_eq_getElem hj_r, Option.getD_some] at hremInf_0
              simp [unlocked_eq, List.getElem?_map, List.getElem?_eq_getElem hj_r, hremInf_0]
            · -- `(fighterG d).Produces p x` with `p.length + 1 ≤ q`:
              obtain ⟨t, dType, l', hdir⟩ := exists_mem_fighterDirs_of_fighterG_produces hprod
              rcases hdirs_global t _ hdir with
                h0 | hgt | ⟨_, h2, _⟩ | ⟨_, h2n⟩ | ⟨_, j', hj', hslot', hr0⟩
              · exact Or.inr (Or.inl (initSimpleAt_eq_true_iff.mpr
                  (Or.inr ⟨_, h0, rfl, by dsimp only; omega⟩)))
              · have := hgt_len t _ hdir hgt; dsimp only at this
                rw [levelMaxQ_eq] at hs_el; omega
              · rw [Prod.mk.injEq] at h2; exact absurd h2.1 hne_dummy
              · dsimp only at h2n; rw [levelMaxQ_eq] at hs_el; omega
              · have hremInf_len : remInf.length = slots.length :=
                  hle0_stab.1.trans (initRemVec_spec d l t₀ dirs₀ seenS₀).1
                have hj'_r : j' < remInf.length := by omega
                rw [List.getElem?_eq_getElem hj'_r, Option.getD_some] at hr0
                refine Or.inr (Or.inr ⟨j', hj', ?_, ?_, ?_⟩)
                · rw [hslot']; rfl
                · rw [hslot']; simp only [Option.map_some, Option.getD_some]; omega
                · simp [unlocked_eq, List.getElem?_map, List.getElem?_eq_getElem hj'_r, hr0]
  -- **Step 3: Contradict `hdesc_eval m`**:
  have hremInf_len : remInf.length = slots.length :=
    hle0_stab.1.trans (initRemVec_spec d l t₀ dirs₀ seenS₀).1
  have hu_len : (unlocked remInf).length = slots.length := by simp [unlocked_eq, hremInf_len]
  have heval_tbl : evalFromTbl evalTbl₀ (unlocked remInf) =
      evalGameOut d l t₀ dirs₀ (unlocked remInf) :=
    evalFromTbl_buildEvalTbl hu_len
  have hrun_eq : evalGameOut d l t₀ dirs₀ (unlocked remInf) =
      bitsToNat (runOracleDesc desc (encUnary m)
        (fun w ↦ by classical exact decide (w ∈ cumulativeOracle (fighterU d)))) := by
    rw [evalGameOut_eq, hl_desc]
    congr 1
    apply runOracleDesc_congr_oracle
    intro w hw
    have hw_lt : w.length < Q := by
      have hen : (encUnary m).length = m := by simp [encUnary_apply]
      rw [hen] at hw
      dsimp only [Q, m] at hw ⊢
      rw [levelQ_eq, hl_desc]
      omega
    exact horacle_agree w hw_lt
  change goalEval target₀ flip₀ (evalFromTbl evalTbl₀ (unlocked remInf)) = true at hsat_stab
  rw [heval_tbl, hrun_eq, hdesc_eval m, hcountM] at hsat_stab
  cases hfl : flip₀ with
  | true => simp [goalEval_eq, hfl] at hsat_stab
  | false => simp [goalEval_eq, hfl] at hsat_stab

/-! ### Main Theorem (`main`) and Corollary (`cor:random_set`) -/

/-- **Theorem `main`** (`arXiv:2605.16261`, §1):
there exists a universal plain decompressor `U` on binary strings such that the empty-input
halting problem `H` (`emptyHaltingProblem`) does not lie in `P^{F_{C_U}}`. -/
theorem exists_universal_emptyHaltingProblem_notMem_PWithOracle_cumulative :
    ∃ U : DescriptionMethod (List Bool),
      IsUniversalBits U ∧
      emptyHaltingProblem ∉ PWithOracle (cumulativeOracle U) encBits := by
  have hdRes : dRes ≤ dMain := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd1 : 1 ≤ dMain := le_trans (by decide : 1 ≤ 5) (le_trans (le_max_left _ _) hdRes)
  refine ⟨fighterU dMain, isUniversalBits_fighterU hd1, fun hH ↦ ?_⟩
  have hU_partrec : IsPartrecBits (fighterU dMain) :=
    (isUniversalBits_iff.mp (isUniversalBits_fighterU hd1)).1
  have hcomp := exists_countSimple_computableInPolyTimeWithOracle_of_halting_mem_PWithOracle
    hU_partrec hH
  exact not_computableInPolyTimeWithOracle_countSimple_fighterU le_rfl hcomp

/-- **Reduction from `R_{C_U}` to `F_{C_U}`** (`arXiv:2605.16261`, §1):
for every description method `U`, the set of `C_U`-random strings `R_{C_U}` lies in
`P^{F_{C_U}}`. -/
theorem randomStrings_mem_PWithOracle_cumulative (U : DescriptionMethod (List Bool)) :
    randomStrings U ∈ PWithOracle (cumulativeOracle U) encBits := by
  classical
  let req : List Bool → List Bool := fun x ↦ encPair encBits encNat (x, x.length - 1)
  have hlen1 : ComputableInPolyTime (fun x : List Bool ↦ x.length - 1) encBits encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.length_bits)
      (ComputableInPolyTime.const 1)
  have hreq : ComputableInPolyTime req encBits encBits :=
    (ComputableInPolyTime.prod (ComputableInPolyTime.id' (encIn := encBits)) hlen1).of_enc_eq
      (fun _ ↦ rfl)
  have hq : ComputableInPolyTimeWithOracle (cumulativeOracle U)
      (fun x : List Bool ↦ decide (req x ∈ cumulativeOracle U)) encBits encBool :=
    (computableInPolyTimeWithOracle_mem (cumulativeOracle U)).preprocess hreq
  have hpost : ComputableInPolyTime
      (fun p : List Bool × Bool ↦ decide (p.1.length = 0) || !p.2)
      (encPair encBits encBool) encBool := by fun_prop
  refine ⟨fun x ↦ decide (x.length = 0) || !decide (req x ∈ cumulativeOracle U),
    hq.map_with (g := fun x b ↦ decide (x.length = 0) || !b) hpost, fun x ↦ ?_⟩
  simp only [mem_randomStrings_iff, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_cumulativeOracle_iff]
  constructor
  · intro hx
    by_cases h0 : x.length = 0
    · exact Or.inl h0
    · right
      rintro ⟨x', k', heq, hle⟩
      have hpair := (encPair encBits encNat).injective heq
      rw [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have hlt : ((x.length - 1 : ℕ) : ℕ∞) < (x.length : ℕ∞) := by
        exact_mod_cast (show x.length - 1 < x.length by omega)
      exact not_lt_of_ge (hx.trans hle) hlt
  · rintro (h0 | hnot)
    · rw [h0]; exact bot_le
    · by_contra hlt
      push Not at hlt
      have hne : U.ecomplexity x ≠ ⊤ := ne_top_of_lt hlt
      have hnat : U.complexity x < x.length := by
        rw [← natCast_complexity hne] at hlt
        exact_mod_cast hlt
      apply hnot
      refine ⟨x, x.length - 1, rfl, ?_⟩
      rw [← natCast_complexity hne]
      exact_mod_cast (show U.complexity x ≤ x.length - 1 by omega)

/-- **Corollary `cor:random_set`** (`arXiv:2605.16261`, §1):
there exists a universal plain decompressor `U` on binary strings such that the empty-input
halting problem `H` (`emptyHaltingProblem`) does not lie in `P^{R_{C_U}}`. -/
theorem exists_universal_emptyHaltingProblem_notMem_PWithOracle_randomSet :
    ∃ U : DescriptionMethod (List Bool),
      IsUniversalBits U ∧
      emptyHaltingProblem ∉ PWithOracle (randomStrings U) encBits := by
  obtain ⟨U, hU, hnot⟩ := exists_universal_emptyHaltingProblem_notMem_PWithOracle_cumulative
  exact ⟨U, hU, fun hmem ↦
    hnot (PWithOracle_subset_of_mem_PWithOracle (randomStrings_mem_PWithOracle_cumulative U)
      encBits hmem)⟩

/-! ### Non-vacuity and non-degeneracy witnesses -/

/-- For every decompressor `U` and every length `n : ℕ`, there exists a `C_U`-random string of
length `n`. -/
theorem exists_randomString_of_length (U : DescriptionMethod (List Bool)) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ x ∈ randomStrings U := by
  cases n with
  | zero => exact ⟨[], rfl, mem_randomStrings_iff.mpr bot_le⟩
  | succ n =>
    by_contra hall
    push Not at hall
    have hsub : (↑(allBoolLists (n + 1)).toFinset : Set (List Bool)) ⊆ simpleStrings U n := by
      intro x hx
      have hlen : x.length = n + 1 :=
        mem_allBoolLists_iff.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hx))
      have hnot := hall x hlen
      rw [mem_randomStrings_iff, hlen, not_le] at hnot
      have hne : U.ecomplexity x ≠ ⊤ := ne_top_of_lt hnot
      rw [← natCast_complexity hne] at hnot
      have hlt : U.complexity x < n + 1 := by exact_mod_cast hnot
      change U.ecomplexity x ≤ (n : ℕ)
      rw [← natCast_complexity hne]
      exact_mod_cast (show U.complexity x ≤ n by omega)
    have hfin := finite_and_ncard_simpleStrings_lt U n
    have hnd := nodup_and_length_allBoolLists (n + 1)
    have hcard := (Set.ncard_le_ncard hsub hfin.1).trans_lt hfin.2
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd.1, hnd.2] at hcard
    exact lt_irrefl _ hcard

/-- Joint non-vacuity witness for the constructed universal machine `fighterU dMain`:
`fighterU dMain` is universal, `cumulativeOracle (fighterU dMain)` is nonempty, `randomStrings
(fighterU dMain)` contains strings of every positive length, and `emptyHaltingProblem` is nonempty
yet outside both `P^{F_{C_U}}` and `P^{R_{C_U}}`. -/
theorem exists_nonempty_cumulativeOracle_and_randomStrings :
    let U := fighterU dMain
    IsUniversalBits U ∧
    (cumulativeOracle U).Nonempty ∧
    (∀ n : ℕ, ∃ x : List Bool, x.length = n ∧ x ∈ randomStrings U) ∧
    emptyHaltingProblem.Nonempty ∧
    emptyHaltingProblem ∉ PWithOracle (cumulativeOracle U) encBits ∧
    emptyHaltingProblem ∉ PWithOracle (randomStrings U) encBits := by
  have hdRes : dRes ≤ dMain := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd1 : 1 ≤ dMain := le_trans (by decide : 1 ≤ 5) (le_trans (le_max_left _ _) hdRes)
  have hU : IsUniversalBits (fighterU dMain) := isUniversalBits_fighterU hd1
  have hnotF : emptyHaltingProblem ∉ PWithOracle (cumulativeOracle (fighterU dMain)) encBits :=
    fun hH ↦ not_computableInPolyTimeWithOracle_countSimple_fighterU le_rfl
      (exists_countSimple_computableInPolyTimeWithOracle_of_halting_mem_PWithOracle
        (isUniversalBits_iff.mp hU).1 hH)
  have hnotR : emptyHaltingProblem ∉ PWithOracle (randomStrings (fighterU dMain)) encBits :=
    fun hH ↦ hnotF (PWithOracle_subset_of_mem_PWithOracle
      (randomStrings_mem_PWithOracle_cumulative (fighterU dMain)) encBits hH)
  have hneF : (cumulativeOracle (fighterU dMain)).Nonempty := by
    refine ⟨encPair encBits encNat ([], (fighterU dMain).complexity []),
      mem_cumulativeOracle_iff.mpr ⟨[], (fighterU dMain).complexity [], rfl, ?_⟩⟩
    rw [fighterU_eq, natCast_complexity (ecomplexity_universalMachineStructure_ne_top hd1
      (ecomplexity_baseV_ne_top []))]
  have hneH : emptyHaltingProblem.Nonempty := by
    obtain ⟨red, _, hred⟩ :=
      exists_polyTime_reduction_emptyHaltingProblem_of_rePred (rePred_le_countSimple
        (isUniversalBits_iff.mp hU).1)
    exact ⟨red (0, 0), (hred (0, 0)).mpr (Nat.zero_le _)⟩
  exact ⟨hU, hneF, exists_randomString_of_length (fighterU dMain), hneH, hnotF, hnotR⟩

end Papers.arxiv_2605_16261
