module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v1,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.Fighter

/-!
# Resource Accounting for Algorithm `F` and Constructed Universal Machine `U_d`

This module proves the complete Resource Accounting analysis (`arXiv:2605.16261`, §3.2) for
Algorithm `F` (`fighterState`, `fighterDirs`) and the constructed universal decompressor
`fighterU d`:

1. **Structural inductive invariant** (`DirWellFormed`, `DirNodup3`, `FighterResInv`): every
   emitted directive belongs to an eligible level `l` and falls in one of the three pairwise
   disjoint complexity-length intervals (Type-1 strategy-stealing dummy at `m = n + d`, Type-2
   fuel extension at `2^n + d`, or Type-3 payoff simplification in `[m + 1, Q + cLenV + d)` with
   a `baseVTable`-witnessed complexity bound `≤ q - d / 2` and no duplicates at the same `(x, q)`).
2. **Capacity bound** (`length_dirsOfLen_le`): for `d ≥ dRes`, every target length `q` receives at
   most `2 ^ (q - 1)` directives across all steps `t`.
3. **Directive realization** (`complexity_fighterU_le_of_mem_fighterDirs`): for `d ≥ dRes`, every
   emitted directive `((dType, l), (z, q))` satisfies `(fighterU d).complexity z ≤ q`.

## Main definitions

* `Papers.«arxiv-2605.16261».dRes`: resource-accounting shift threshold.

## Main results

* `Papers.«arxiv-2605.16261».mem_fighterDirs_spec`: structural metadata of every directive.
* `Papers.«arxiv-2605.16261».tag_eq_of_mem_fighterDirs_same_len`: disjointness across types and
  levels.
* `Papers.«arxiv-2605.16261».length_filter_fuel_le`: Type-2 fuel directive count bound.
* `Papers.«arxiv-2605.16261».length_dirsOfLen_le`: global `2 ^ (q - 1)` capacity bound.
* `Papers.«arxiv-2605.16261».complexity_fighterU_le_of_mem_fighterDirs`: directive realization.
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod

private def DirWellFormed (d t : ℕ) (e : DirEntry) : Prop :=
  levelEligible d e.1.2 = true ∧
    ((e.1.1 = 1 ∧ e.2.2 = levelM d e.1.2) ∨
     (e.1.1 = 2 ∧ e.2.2 = 2 ^ levelN e.1.2 + d) ∨
     (e.1.1 = 3 ∧ levelM d e.1.2 + 1 ≤ e.2.2 ∧ e.2.2 < levelMaxQ d e.1.2 ∧
       ∃ k ≤ e.2.2 - d / 2, (e.2.1, k) ∈ baseVTable t))

private def DirNodup3 (dirs : List DirEntry) : Prop :=
  ∀ q, ((dirs.filter fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = q)).map fun e ↦ e.2.1).Nodup

private def FighterResInv (d t : ℕ) : Prop :=
  let st := fighterState d t
  (∀ e ∈ st.2, DirWellFormed d t e) ∧
  DirNodup3 st.2 ∧
  (∀ l, (st.2.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l)).length ≤
    countPairsLeBefore (levelN l) t) ∧
  (∀ l, (st.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length +
    (match lookupGame st.1 l with | Option.none => 0 | some gRec => gRec.2.2.1.1) ≤
    countPairsLeBefore (levelN l) t * levelR l) ∧
  (∀ l gRec, lookupGame st.1 l = some gRec →
    gRec.2.1.2.length = (levelSlots d l).length ∧ gRec.2.2.1.1 ≤ levelR l)

private theorem length_filter_eq_zero_of_forall {α : Type*} (L : List α) (p : α → Bool)
    (h : ∀ x ∈ L, p x = false) : (L.filter p).length = 0 := by
  have : L.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [h x hx]
  simp [this]

private theorem countPairsLeBefore_succ_of_none {u t : ℕ} (h : baseVTableNew t = Option.none) :
    countPairsLeBefore u (t + 1) = countPairsLeBefore u t := by
  rw [countPairsLeBefore_eq_ncard, countPairsLeBefore_eq_ncard, baseVTable_succ_eq_of_none h]

private theorem countPairsLeBefore_succ_of_some {u t : ℕ} {y : List Bool} {k : ℕ}
    (h : baseVTableNew t = some (y, k)) :
    countPairsLeBefore u (t + 1) = countPairsLeBefore u t + if k ≤ u then 1 else 0 := by
  rw [countPairsLeBefore_eq_ncard, countPairsLeBefore_eq_ncard, baseVTable_succ_eq_append h]
  have hnd := nodup_baseVTable (t + 1)
  rw [baseVTable_succ_eq_append h, List.nodup_append] at hnd
  have hnotmem : (y, k) ∉ baseVTable t := fun hm ↦ hnd.2.2 (y, k) hm (y, k) List.mem_cons_self rfl
  have hfin : {p : List Bool × ℕ | p ∈ baseVTable t ∧ p.2 ≤ u}.Finite :=
    (baseVTable t).finite_toSet.subset fun _ hp ↦ hp.1
  by_cases hku : k ≤ u
  · have hset : {p : List Bool × ℕ | p ∈ baseVTable t ++ [(y, k)] ∧ p.2 ≤ u} =
        insert (y, k) {p : List Bool × ℕ | p ∈ baseVTable t ∧ p.2 ≤ u} := by
      ext p
      simp only [List.mem_append, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨h1 | rfl, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inr rfl, hku⟩
        · exact ⟨Or.inl h1, h2⟩
    have hnm : (y, k) ∉ ({p : List Bool × ℕ | p ∈ baseVTable t ∧ p.2 ≤ u} : Set _) :=
      fun hm ↦ hnotmem hm.1
    rw [hset, Set.ncard_insert_of_notMem hnm hfin]
    simp [hku]
  · have hset : {p : List Bool × ℕ | p ∈ baseVTable t ++ [(y, k)] ∧ p.2 ≤ u} =
        {p : List Bool × ℕ | p ∈ baseVTable t ∧ p.2 ≤ u} := by
      ext p
      simp only [List.mem_append, List.mem_singleton, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1 | rfl, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd h2 hku
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl h1, h2⟩
    rw [hset]; simp [hku]

/-- `countPairsLeBefore n t < 2 ^ (n + 1)` for every `n` and `t`. -/
theorem countPairsLeBefore_lt_two_pow (n t : ℕ) : countPairsLeBefore n t < 2 ^ (n + 1) := by
  have hle : countPairsLeBefore n t ≤ countPairsLeBefore n (lastPairStep n + 1) := by
    rw [countPairsLeBefore_eq_ncard, countPairsLeBefore_eq_ncard]
    refine Set.ncard_le_ncard ?_
      ((baseVTable (lastPairStep n + 1)).finite_toSet.subset fun _ h ↦ h.1)
    rintro ⟨x, k⟩ ⟨hx, hk⟩
    exact ⟨mem_baseVTable_lastPairStep_of_mem hk hx, hk⟩
  have hsum := countPairsLeBefore_add_restCount n n
  have htot := (finite_and_ncard_enumeratedPairsLe_lt n).2
  omega

private theorem fighterResInv_step_of_level {d t l : ℕ} {y_new : List Bool} {k_new : ℕ}
    {st : FighterState}
    (hwell : ∀ e ∈ st.2, DirWellFormed d (t + 1) e)
    (hnd3 : DirNodup3 st.2)
    (hb1 : ∀ l', (st.2.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length ≤
      countPairsLeBefore (levelN l') t +
        if l' < l ∧ k_new ≤ levelN l' then 1 else 0)
    (hb2 : ∀ l', (st.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length +
      (match lookupGame st.1 l' with | Option.none => 0 | some gRec => gRec.2.2.1.1) ≤
      (countPairsLeBefore (levelN l') t +
        if l' < l ∧ k_new ≤ levelN l' then 1 else 0) * levelR l')
    (hrec_inv : ∀ l' gRec, lookupGame st.1 l' = some gRec →
      gRec.2.1.2.length = (levelSlots d l').length ∧ gRec.2.2.1.1 ≤ levelR l') :
    let st' := processLevelStep d t l y_new k_new st
    (∀ e ∈ st'.2, DirWellFormed d (t + 1) e) ∧
    DirNodup3 st'.2 ∧
    (∀ l', (st'.2.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length ≤
      countPairsLeBefore (levelN l') t +
        if l' < l + 1 ∧ k_new ≤ levelN l' then 1 else 0) ∧
    (∀ l', (st'.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length +
      (match lookupGame st'.1 l' with | Option.none => 0 | some gRec => gRec.2.2.1.1) ≤
      (countPairsLeBefore (levelN l') t +
        if l' < l + 1 ∧ k_new ≤ levelN l' then 1 else 0) * levelR l') ∧
    (∀ l' gRec, lookupGame st'.1 l' = some gRec →
      gRec.2.1.2.length = (levelSlots d l').length ∧ gRec.2.2.1.1 ≤ levelR l') := by
  have hsafety_props : ∀ (hel : levelEligible d l = true) (rem : List ℕ) (dirs : List DirEntry),
      (∀ e ∈ dirs, DirWellFormed d (t + 1) e) →
      DirNodup3 dirs →
      let dirs' := applySafetyChecks d l t rem dirs
      (∀ e ∈ dirs', DirWellFormed d (t + 1) e) ∧
      DirNodup3 dirs' ∧
      (∀ l', (dirs'.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length =
        (dirs.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length) ∧
      (∀ l', (dirs'.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length =
        (dirs.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length) := by
    intro hel rem dirs hdw hdn
    obtain ⟨newP, heq, hnew_nodup, hnew_mem, _⟩ := applySafetyChecks_spec d l t rem dirs
    dsimp only
    rw [heq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hdw e h1
      · obtain ⟨h1, hslot, hk, _⟩ := hnew_mem e h2
        have hms : e.2.1.length ≤ levelQ d l ∧ levelM d l + 1 ≤ e.2.2 ∧
            e.2.2 < e.2.1.length + cLenV + d := mem_levelSlots_iff.mp hslot
        have hmax : e.2.2 < levelMaxQ d l := by rw [levelMaxQ_eq]; omega
        rw [Prod.mk.injEq] at h1
        exact ⟨h1.2 ▸ hel, Or.inr (Or.inr ⟨h1.1, h1.2 ▸ hms.2.1, h1.2 ▸ hmax, hk⟩)⟩
    · intro q
      rw [List.filter_append, List.map_append, List.nodup_append]
      refine ⟨hdn q, ?_, ?_⟩
      · have hfilt_sub : (newP.filter fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = q)).Sublist newP :=
          List.filter_sublist
        have hnd_e2 :
            ((newP.filter fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = q)).map fun e ↦ e.2).Nodup :=
          hnew_nodup.sublist (hfilt_sub.map _)
        rw [List.nodup_iff_injective_getElem] at hnd_e2 ⊢
        intro i j hij
        have hi_lt : i.val < (newP.filter fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = q)).length := by
          simpa using i.isLt
        have hj_lt : j.val < (newP.filter fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = q)).length := by
          simpa using j.isLt
        have hi := List.mem_filter.mp (List.getElem_mem hi_lt)
        have hj := List.mem_filter.mp (List.getElem_mem hj_lt)
        simp only [decide_eq_true_eq] at hi hj
        simp only [List.getElem_map] at hij
        have heq2 := @hnd_e2 ⟨i.val, by simpa using hi_lt⟩ ⟨j.val, by simpa using hj_lt⟩ (by
          simp only [List.getElem_map]
          exact Prod.ext hij (hi.2.2.trans hj.2.2.symm))
        exact Fin.ext (Fin.mk.inj heq2)
      · intro x hx₁ y hx₂ hxy
        subst hxy
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx₁ hx₂
        obtain ⟨e₁, ⟨he₁, h3₁, hq₁⟩, rfl⟩ := hx₁
        obtain ⟨e₂, ⟨he₂, h3₂, hq₂⟩, hxeq⟩ := hx₂
        obtain ⟨_, _, _, hnot⟩ := hnew_mem e₂ he₂
        exact hnot ⟨e₁, he₁, h3₁, Prod.ext hxeq.symm (hq₁.trans hq₂.symm)⟩
    · intro l'
      rw [List.filter_append, List.length_append]
      have h0 : (newP.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length = 0 :=
        length_filter_eq_zero_of_forall _ _ fun e he ↦ by
          have h1 := (hnew_mem e he).1; rw [Prod.mk.injEq] at h1; simp [h1.1]
      omega
    · intro l'
      rw [List.filter_append, List.length_append]
      have h0 : (newP.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length = 0 :=
        length_filter_eq_zero_of_forall _ _ fun e he ↦ by
          have h1 := (hnew_mem e he).1; rw [Prod.mk.injEq] at h1; simp [h1.1]
      omega
  cases hel : levelEligible d l with
  | false =>
    dsimp only
    rw [processLevelStep_of_not_eligible hel]
    refine ⟨hwell, hnd3, fun l' ↦ (hb1 l').trans ?_, fun l' ↦ (hb2 l').trans ?_, hrec_inv⟩
    · split_ifs <;> omega
    · exact Nat.mul_le_mul_right _ (by split_ifs <;> omega)
  | true =>
    by_cases hkn : k_new ≤ levelN l
    · dsimp only
      rw [processLevelStep_of_le_levelN hel hkn, resetLevelGame_eq]
      set w := bitPair y_new (natBits k_new)
      set evalTbl := buildGameEvalTbl d l t st.2
      set target := (initSimpleMList d l t st.2).length
      set seenS₀ := (levelSlots d l).map fun xq ↦ initSeenSForSlot d l t st.2 w xq
      set rem₀ := initRemVec d l t st.2 seenS₀
      set aliceInit := decideWins evalTbl target false rem₀ (levelR l) (levelR l)
      set dirs₁ := if aliceInit then st.2
        else st.2 ++ [((1, l), (pickDummy d l t st.2, levelM d l))]
      set gMeta : GameMeta := ((w, target), (!aliceInit, evalTbl))
      set resp := aliceRespond d l gMeta rem₀ rem₀ (levelR l) (levelR l) seenS₀
      have hrem₀_len : rem₀.length = (levelSlots d l).length :=
        (initRemVec_spec d l t st.2 seenS₀).1
      obtain ⟨hresp_len, hresp_bA, hresp_sum, hresp_dirs⟩ :=
        aliceRespond_res_spec (d := d) (l := l) (gMeta := gMeta) (rem₀ := rem₀) (remCur := rem₀)
          (bA := levelR l) (bB := levelR l) (seenS := seenS₀) hrem₀_len
      have hdirs₁_well : ∀ e ∈ dirs₁, DirWellFormed d (t + 1) e := by
        intro e he
        dsimp only [dirs₁] at he
        split_ifs at he
        · exact hwell e he
        · rcases List.mem_append.mp he with h1 | h2
          · exact hwell e h1
          · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hel, Or.inl ⟨rfl, rfl⟩⟩
      have hdirs₂_well : ∀ e ∈ dirs₁ ++ resp.2.2.2, DirWellFormed d (t + 1) e := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hdirs₁_well e h1
        · obtain ⟨h1, h2'⟩ := hresp_dirs e h2
          rw [Prod.mk.injEq] at h1
          exact ⟨h1.2 ▸ hel, Or.inr (Or.inl ⟨h1.1, h1.2 ▸ h2'⟩)⟩
      have hdirs₂_nd3 : DirNodup3 (dirs₁ ++ resp.2.2.2) := by
        intro q
        rw [List.filter_append]
        have h0r : resp.2.2.2.filter (fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = q)) = [] :=
          List.filter_eq_nil_iff.mpr fun e he ↦ by
            have := (hresp_dirs e he).1; rw [Prod.mk.injEq] at this; simp [this.1]
        rw [h0r, List.append_nil]
        dsimp only [dirs₁]
        split_ifs
        · exact hnd3 q
        · rw [List.filter_append]
          have hnil : ([((1, l), (pickDummy d l t st.2, levelM d l))].filter
              fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = q)) = [] := by
            simp
          rw [hnil, List.append_nil]
          exact hnd3 q
      obtain ⟨hs_well, hs_nd3, hs_b1, hs_b2⟩ :=
        hsafety_props hel resp.1 (dirs₁ ++ resp.2.2.2) hdirs₂_well hdirs₂_nd3
      refine ⟨hs_well, hs_nd3, ?_, ?_, ?_⟩
      · intro l'
        rw [hs_b1 l', List.filter_append, List.length_append]
        have h0r : (resp.2.2.2.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length = 0 :=
          length_filter_eq_zero_of_forall _ _ fun e he ↦ by
            have := (hresp_dirs e he).1; rw [Prod.mk.injEq] at this; simp [this.1]
        rw [h0r, add_zero]
        have h1 := hb1 l'
        have hdirs₁_1 : (dirs₁.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length ≤
            (st.2.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length +
              if l' = l then 1 else 0 := by
          dsimp only [dirs₁]
          by_cases ha : aliceInit = true
          · rw [ite_eq_left ha]; omega
          · rw [ite_eq_right ha, List.filter_append, List.length_append]
            by_cases hll : l' = l
            · rw [ite_eq_left hll]
              exact Nat.add_le_add_left (List.length_filter_le _ _) _
            · rw [ite_eq_right hll, add_zero]
              have h0 : ([((1, l), (pickDummy d l t st.2, levelM d l))].filter
                  fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length = 0 :=
                length_filter_eq_zero_of_forall _ _ fun e he ↦ by
                  simp only [List.mem_singleton] at he; subst he; simp [Ne.symm hll]
              rw [h0, add_zero]
        by_cases hll : l' = l
        · subst l'
          have hprev_lt : ¬ (l < l ∧ k_new ≤ levelN l) := by omega
          have hcur_lt : l < l + 1 ∧ k_new ≤ levelN l := ⟨by omega, hkn⟩
          rw [ite_eq_right hprev_lt, add_zero] at h1
          rw [ite_eq_left rfl] at hdirs₁_1
          rw [ite_eq_left hcur_lt]
          omega
        · rw [ite_eq_right hll, add_zero] at hdirs₁_1
          have hstep_le : (if l' < l ∧ k_new ≤ levelN l' then 1 else 0) ≤
              if l' < l + 1 ∧ k_new ≤ levelN l' then 1 else 0 := by split_ifs <;> omega
          omega
      · intro l'
        rw [hs_b2 l', List.filter_append, List.length_append]
        have hdirs₁_2 : (dirs₁.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length =
            (st.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length := by
          dsimp only [dirs₁]; split_ifs <;> simp [List.filter_append]
        rw [hdirs₁_2]
        by_cases hll : l' = l
        · subst l'
          rw [lookupGame_updateGame_self]
          have h2 := hb2 l
          have hle_rf : (resp.2.2.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length ≤
              resp.2.2.2.length := List.length_filter_le _ _
          have hresp_sum' : resp.2.2.2.length + resp.2.1 = levelR l := hresp_sum
          have hprev_lt : ¬ (l < l ∧ k_new ≤ levelN l) := by omega
          have hcur_lt : l < l + 1 ∧ k_new ≤ levelN l := ⟨by omega, hkn⟩
          rw [ite_eq_right hprev_lt, add_zero] at h2
          rw [ite_eq_left hcur_lt, add_mul, one_mul]
          change (st.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length +
              (resp.2.2.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length + resp.2.1 ≤ _
          omega
        · rw [lookupGame_updateGame_of_ne st.1 hll]
          have h0r : (resp.2.2.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length = 0 :=
            length_filter_eq_zero_of_forall _ _ fun e he ↦ by
              have := (hresp_dirs e he).1; rw [Prod.mk.injEq] at this
              simp [Ne.symm hll, this.2]
          rw [h0r, add_zero]
          exact (hb2 l').trans (Nat.mul_le_mul_right _ (by split_ifs <;> omega))
      · intro l' gRec hlu
        by_cases hll : l' = l
        · subst l'
          rw [lookupGame_updateGame_self] at hlu
          cases hlu
          exact ⟨hresp_len, hresp_bA⟩
        · rw [lookupGame_updateGame_of_ne st.1 hll] at hlu
          exact hrec_inv l' gRec hlu
    · by_cases h2n : k_new ≤ 2 ^ levelN l
      · dsimp only
        rw [processLevelStep_of_gt_le_two_pow hel (Nat.lt_of_not_le hkn) h2n]
        cases hlu0 : lookupGame st.1 l with
        | none =>
          rw [updateLevelGame_of_none hlu0]
          refine ⟨hwell, hnd3, fun l' ↦ (hb1 l').trans ?_, fun l' ↦ (hb2 l').trans ?_, hrec_inv⟩
          · split_ifs <;> omega
          · exact Nat.mul_le_mul_right _ (by split_ifs <;> omega)
        | some gRec =>
          rw [updateLevelGame_of_some hlu0]
          obtain ⟨hrec_len, hrec_bA⟩ := hrec_inv l gRec hlu0
          set bob := applyBobEvent d l gRec.1.1.1 y_new gRec.2.1.2 gRec.2.2.1.2 gRec.2.2.2
          have hbob_len : bob.1.length = (levelSlots d l).length :=
            (applyBobEvent_spec hrec_len).1
          set resp := aliceRespond d l gRec.1 gRec.2.1.1 bob.1 gRec.2.2.1.1 bob.2.1 bob.2.2
          obtain ⟨hresp_len, hresp_bA, hresp_sum, hresp_dirs⟩ :=
            aliceRespond_res_spec (d := d) (l := l) (gMeta := gRec.1) (rem₀ := gRec.2.1.1)
              (remCur := bob.1) (bA := gRec.2.2.1.1) (bB := bob.2.1) (seenS := bob.2.2) hbob_len
          have hdirs₁_well : ∀ e ∈ st.2 ++ resp.2.2.2, DirWellFormed d (t + 1) e := by
            intro e he
            rcases List.mem_append.mp he with h1 | h2
            · exact hwell e h1
            · obtain ⟨h1, h2'⟩ := hresp_dirs e h2
              rw [Prod.mk.injEq] at h1
              exact ⟨h1.2 ▸ hel, Or.inr (Or.inl ⟨h1.1, h1.2 ▸ h2'⟩)⟩
          have hdirs₁_nd3 : DirNodup3 (st.2 ++ resp.2.2.2) := by
            intro q
            rw [List.filter_append]
            have h0r : resp.2.2.2.filter (fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = q)) = [] :=
              List.filter_eq_nil_iff.mpr fun e he ↦ by
                have := (hresp_dirs e he).1; rw [Prod.mk.injEq] at this; simp [this.1]
            rw [h0r, List.append_nil]; exact hnd3 q
          obtain ⟨hs_well, hs_nd3, hs_b1, hs_b2⟩ :=
            hsafety_props hel resp.1 (st.2 ++ resp.2.2.2) hdirs₁_well hdirs₁_nd3
          refine ⟨hs_well, hs_nd3, ?_, ?_, ?_⟩
          · intro l'
            rw [hs_b1 l', List.filter_append, List.length_append]
            have h0r : (resp.2.2.2.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length = 0 :=
              length_filter_eq_zero_of_forall _ _ fun e he ↦ by
                have := (hresp_dirs e he).1; rw [Prod.mk.injEq] at this; simp [this.1]
            rw [h0r, add_zero]
            exact (hb1 l').trans (by split_ifs <;> omega)
          · intro l'
            rw [hs_b2 l', List.filter_append, List.length_append]
            by_cases hll : l' = l
            · subst l'
              rw [lookupGame_updateGame_self]
              have h2 := hb2 l
              rw [hlu0] at h2
              dsimp only at h2
              have hle_rf : (resp.2.2.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length ≤
                  resp.2.2.2.length := List.length_filter_le _ _
              have hresp_sum' : resp.2.2.2.length + resp.2.1 = gRec.2.2.1.1 := hresp_sum
              have hnot_kn : ¬ (l < l + 1 ∧ k_new ≤ levelN l) := by omega
              have hnot_lt : ¬ (l < l ∧ k_new ≤ levelN l) := by omega
              rw [ite_eq_right hnot_lt, add_zero] at h2
              rw [ite_eq_right hnot_kn, add_zero]
              change (st.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length +
                  (resp.2.2.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length + resp.2.1 ≤ _
              omega
            · rw [lookupGame_updateGame_of_ne st.1 hll]
              have h0r : (resp.2.2.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length = 0 :=
                length_filter_eq_zero_of_forall _ _ fun e he ↦ by
                  have := (hresp_dirs e he).1; rw [Prod.mk.injEq] at this
                  simp [Ne.symm hll, this.2]
              rw [h0r, add_zero]
              exact (hb2 l').trans (Nat.mul_le_mul_right _ (by split_ifs <;> omega))
          · intro l' gRec' hlu'
            by_cases hll : l' = l
            · subst l'
              rw [lookupGame_updateGame_self] at hlu'
              cases hlu'
              exact ⟨hresp_len, hresp_bA.trans hrec_bA⟩
            · rw [lookupGame_updateGame_of_ne st.1 hll] at hlu'
              exact hrec_inv l' gRec' hlu'
      · dsimp only
        rw [processLevelStep_of_gt_two_pow (Nat.lt_of_not_le h2n)]
        refine ⟨hwell, hnd3, fun l' ↦ (hb1 l').trans ?_, fun l' ↦ (hb2 l').trans ?_, hrec_inv⟩
        · split_ifs <;> omega
        · exact Nat.mul_le_mul_right _ (by split_ifs <;> omega)

private theorem fighterResInv_holds (d t : ℕ) : FighterResInv d t := by
  induction t with
  | zero =>
    refine ⟨fun _ h ↦ by simp [fighterState_zero] at h,
      fun _ ↦ by simp [fighterState_zero],
      fun _ ↦ by simp [fighterState_zero],
      fun _ ↦ by simp [fighterState_zero, lookupGame_nil],
      fun _ _ h ↦ by simp [fighterState_zero, lookupGame_nil] at h⟩
  | succ t ih =>
    obtain ⟨hwell, hnd3, hb1, hb2, hrec⟩ := ih
    have hwell' : ∀ e ∈ (fighterState d t).2, DirWellFormed d (t + 1) e := by
      intro e he
      obtain ⟨hel, hbr⟩ := hwell e he
      refine ⟨hel, ?_⟩
      rcases hbr with h1 | h2 | ⟨h3, hlo, hhi, k, hk, hmem⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h3, hlo, hhi, k, hk, (baseVTable_prefix t.le_succ).subset hmem⟩)
    rw [FighterResInv, fighterState_succ]
    cases hnew : baseVTableNew t with
    | none =>
      rw [fighterStep_of_none hnew]
      refine ⟨hwell', hnd3,
        fun l ↦ by rw [countPairsLeBefore_succ_of_none hnew]; exact hb1 l,
        fun l ↦ by rw [countPairsLeBefore_succ_of_none hnew]; exact hb2 l, hrec⟩
    | some yk =>
      rcases yk with ⟨y_new, k_new⟩
      rw [fighterStep_of_some hnew]
      have hfold : ∀ K : ℕ,
          let stK := (List.range K).foldl
            (fun acc l ↦ processLevelStep d t l y_new k_new acc) (fighterState d t)
          (∀ e ∈ stK.2, DirWellFormed d (t + 1) e) ∧
          DirNodup3 stK.2 ∧
          (∀ l', (stK.2.filter fun e ↦ decide (e.1.1 = 1 ∧ e.1.2 = l')).length ≤
            countPairsLeBefore (levelN l') t + if l' < K ∧ k_new ≤ levelN l' then 1 else 0) ∧
          (∀ l', (stK.2.filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l')).length +
            (match lookupGame stK.1 l' with | Option.none => 0 | some gRec => gRec.2.2.1.1) ≤
            (countPairsLeBefore (levelN l') t +
              if l' < K ∧ k_new ≤ levelN l' then 1 else 0) * levelR l') ∧
          (∀ l' gRec, lookupGame stK.1 l' = some gRec →
            gRec.2.1.2.length = (levelSlots d l').length ∧ gRec.2.2.1.1 ≤ levelR l') := by
        intro K
        induction K with
        | zero =>
          exact ⟨hwell', hnd3,
            fun l' ↦ by simpa using hb1 l',
            fun l' ↦ by simpa using hb2 l', hrec⟩
        | succ K ihK =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact fighterResInv_step_of_level ihK.1 ihK.2.1 ihK.2.2.1 ihK.2.2.2.1 ihK.2.2.2.2
      have hfin := hfold (t + 1)
      refine ⟨hfin.1, hfin.2.1, fun l' ↦ (hfin.2.2.1 l').trans ?_,
        fun l' ↦ (hfin.2.2.2.1 l').trans ?_, hfin.2.2.2.2⟩
      · rw [countPairsLeBefore_succ_of_some hnew]; split_ifs <;> omega
      · rw [countPairsLeBefore_succ_of_some hnew]
        exact Nat.mul_le_mul_right _ (by split_ifs <;> omega)

/-- Structural metadata guaranteed for every directive in `fighterDirs d t`. -/
theorem mem_fighterDirs_spec {d t : ℕ} {e : DirEntry} (he : e ∈ fighterDirs d t) :
    levelEligible d e.1.2 = true ∧
    ((e.1.1 = 1 ∧ e.2.2 = levelM d e.1.2) ∨
     (e.1.1 = 2 ∧ e.2.2 = 2 ^ levelN e.1.2 + d) ∨
     (e.1.1 = 3 ∧ levelM d e.1.2 + 1 ≤ e.2.2 ∧ e.2.2 < levelMaxQ d e.1.2 ∧
       ∃ k ≤ e.2.2 - d / 2, (e.2.1, k) ∈ baseVTable t)) :=
  (fighterResInv_holds d t).1 e he

/-- Any two directives in `fighterDirs d t` sharing the same complexity length `q` must have the
exact same `(dType, level)` tag. -/
theorem tag_eq_of_mem_fighterDirs_same_len {d t : ℕ} {e₁ e₂ : DirEntry}
    (h₁ : e₁ ∈ fighterDirs d t) (h₂ : e₂ ∈ fighterDirs d t) (hq : e₁.2.2 = e₂.2.2) :
    e₁.1 = e₂.1 := by
  obtain ⟨hel₁, hbr₁⟩ := mem_fighterDirs_spec h₁
  obtain ⟨hel₂, hbr₂⟩ := mem_fighterDirs_spec h₂
  have hs₁ := levelEligible_spec hel₁
  have hs₂ := levelEligible_spec hel₂
  have hbounds : ∀ e : DirEntry, levelEligible d e.1.2 = true →
      ((e.1.1 = 1 ∧ e.2.2 = levelM d e.1.2) ∨
       (e.1.1 = 2 ∧ e.2.2 = 2 ^ levelN e.1.2 + d) ∨
       (e.1.1 = 3 ∧ levelM d e.1.2 + 1 ≤ e.2.2 ∧ e.2.2 < levelMaxQ d e.1.2 ∧
         ∃ k ≤ e.2.2 - d / 2, (e.2.1, k) ∈ baseVTable t)) →
      levelM d e.1.2 ≤ e.2.2 ∧ e.2.2 ≤ 2 ^ levelN e.1.2 + d := by
    intro e hel hbr
    have hs := levelEligible_spec hel
    rcases hbr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, hlo, hhi, _⟩
    · exact ⟨le_of_eq h.symm,
        by rw [h, levelM_eq]; have := Nat.lt_two_pow_self (n := levelN e.1.2); omega⟩
    · exact ⟨by rw [h, levelM_eq]; have := Nat.lt_two_pow_self (n := levelN e.1.2); omega,
        le_of_eq h⟩
    · exact ⟨by omega, by omega⟩
  have hb₁ := hbounds e₁ hel₁ hbr₁
  have hb₂ := hbounds e₂ hel₂ hbr₂
  have hl_eq : e₁.1.2 = e₂.1.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htow : 2 ^ levelN e₁.1.2 ≤ tower (2 * e₂.1.2 - 1) := by
        rw [levelN_eq, ← tower_succ]
        exact tower_strictMono.monotone (by omega)
      have : levelM d e₂.1.2 > 2 ^ levelN e₁.1.2 + d := by rw [levelM_eq]; omega
      omega
    · have htow : 2 ^ levelN e₂.1.2 ≤ tower (2 * e₁.1.2 - 1) := by
        rw [levelN_eq, ← tower_succ]
        exact tower_strictMono.monotone (by omega)
      have : levelM d e₁.1.2 > 2 ^ levelN e₂.1.2 + d := by rw [levelM_eq]; omega
      omega
  have htp_eq : e₁.1.1 = e₂.1.1 := by
    rcases hbr₁ with ⟨h1, hq1⟩ | ⟨h1, hq1⟩ | ⟨h1, hlo1, hhi1, _⟩ <;>
    rcases hbr₂ with ⟨h2, hq2⟩ | ⟨h2, hq2⟩ | ⟨h2, hlo2, hhi2, _⟩ <;>
    rw [hl_eq] at *
    · omega
    · have := Nat.lt_two_pow_self (n := levelN e₂.1.2); rw [levelM_eq] at hq1; omega
    · omega
    · have := Nat.lt_two_pow_self (n := levelN e₂.1.2); rw [levelM_eq] at hq2; omega
    · omega
    · omega
    · omega
    · omega
    · omega
  exact Prod.ext htp_eq hl_eq

/-- Upper bound on Type-2 Fuel directives emitted at level `l`:
`≤ 2 * cExp * 2 ^ (2 ^ levelN l)`. -/
theorem length_filter_fuel_le (d t l : ℕ) :
    ((fighterDirs d t).filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length ≤
      2 * cExp * 2 ^ (2 ^ levelN l) := by
  have hinv := fighterResInv_holds d t
  have hle2 : ((fighterDirs d t).filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length ≤
      countPairsLeBefore (levelN l) t * levelR l := by
    have := hinv.2.2.2.1 l
    rw [fighterDirs_eq]
    omega
  have hlt := countPairsLeBefore_lt_two_pow (levelN l) t
  set n := levelN l
  calc ((fighterDirs d t).filter fun e ↦ decide (e.1.1 = 2 ∧ e.1.2 = l)).length
      ≤ countPairsLeBefore n t * levelR l := hle2
    _ ≤ 2 ^ (n + 1) * (cExp * 2 ^ (2 ^ n - n)) := Nat.mul_le_mul_right _ (le_of_lt hlt)
    _ = 2 * cExp * (2 ^ n * 2 ^ (2 ^ n - n)) := by rw [pow_succ]; ring
    _ = 2 * cExp * 2 ^ (2 ^ n) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt Nat.lt_two_pow_self)]

/-- Resource-accounting shift threshold `dRes`: for every `d ≥ dRes`, all three directive classes
stay strictly inside the `2 ^ (q - 1)` available program capacity. -/
@[expose] noncomputable def dRes : ℕ :=
  max 5 ((2 * cExp).size + 2)

/-- **Resource Accounting Capacity Bound (`arXiv:2605.16261`, §3.2)**:
for every `d ≥ dRes`, step `t`, and complexity length `q`, the number of directives of length `q`
emitted by Algorithm `F` up to step `t` is at most `2 ^ (q - 1)`. -/
theorem length_dirsOfLen_le {d : ℕ} (hd : dRes ≤ d) (t q : ℕ) :
    (dirsOfLen (fighterDirs d t) q).length ≤ 2 ^ (q - 1) := by
  have hd5 : 5 ≤ d := le_trans (le_max_left _ _) hd
  have hdc : (2 * cExp).size + 2 ≤ d := le_trans (le_max_right _ _) hd
  have hlen_eq : (dirsOfLen (fighterDirs d t) q).length =
      ((fighterDirs d t).filter fun e ↦ decide (e.2.2 = q)).length := by
    rw [dirsOfLen_eq]
    induction fighterDirs d t with
    | nil => rfl
    | cons hd' tl ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      by_cases h : hd'.2.2 = q <;> simp [h, ih]
  rw [hlen_eq]
  cases hfilt : (fighterDirs d t).filter (fun e ↦ decide (e.2.2 = q)) with
  | nil => simp
  | cons e₀ rest =>
    have hmem0 : e₀ ∈ (fighterDirs d t).filter (fun e ↦ decide (e.2.2 = q)) := by
      rw [hfilt]; exact List.mem_cons_self
    have he₀ : e₀ ∈ fighterDirs d t := (List.mem_filter.mp hmem0).1
    have hq₀ : e₀.2.2 = q := decide_eq_true_eq.mp (List.mem_filter.mp hmem0).2
    subst hq₀
    have hinv := fighterResInv_holds d t
    obtain ⟨hel, hbr⟩ := hinv.1 e₀ he₀
    have hsub_tag : ∀ t' l', e₀.1 = (t', l') →
        ((fighterDirs d t).filter fun e ↦ decide (e.2.2 = e₀.2.2)).length ≤
        ((fighterDirs d t).filter fun e ↦ decide (e.1.1 = t' ∧ e.1.2 = l')).length := by
      intro t' l' htag
      have : ∀ L : List DirEntry, (∀ e ∈ L, e ∈ fighterDirs d t) →
          (L.filter fun e ↦ decide (e.2.2 = e₀.2.2)).length ≤
          (L.filter fun e ↦ decide (e.1.1 = t' ∧ e.1.2 = l')).length := by
        intro L hL
        induction L with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filter_cons]
          by_cases ha : a.2.2 = e₀.2.2
          · have htag_a := tag_eq_of_mem_fighterDirs_same_len (hL a List.mem_cons_self) he₀ ha
            rw [htag, Prod.mk.injEq] at htag_a
            simp only [ha, decide_true, htag_a.1, htag_a.2, and_self]
            exact Nat.succ_le_succ (ih fun e he ↦ hL e (List.mem_cons_of_mem _ he))
          · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
            have htl := ih fun e he ↦ hL e (List.mem_cons_of_mem _ he)
            by_cases hc : a.1.1 = t' ∧ a.1.2 = l'
            · simp only [decide_eq_true hc, ↓reduceIte, List.length_cons]; omega
            · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]; exact htl
      exact this (fighterDirs d t) fun _ h ↦ h
    rw [← hfilt]
    rcases hbr with ⟨h1, hq1⟩ | ⟨h2, hq2⟩ | ⟨h3, hlo, hhi, _⟩
    · have hle1 := (hsub_tag 1 e₀.1.2 (Prod.ext h1 rfl)).trans (hinv.2.2.1 e₀.1.2)
      have hlt := countPairsLeBefore_lt_two_pow (levelN e₀.1.2) t
      have hexp : levelN e₀.1.2 + 1 ≤ e₀.2.2 - 1 := by rw [hq1, levelM_eq]; omega
      exact (le_of_lt (lt_of_le_of_lt hle1 hlt)).trans (Nat.pow_le_pow_right (by decide) hexp)
    · have hsub2 := (hsub_tag 2 e₀.1.2 (Prod.ext h2 rfl)).trans (length_filter_fuel_le d t e₀.1.2)
      have h2c : 2 * cExp ≤ 2 ^ (d - 1) :=
        (le_of_lt (Nat.lt_size_self (2 * cExp))).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hexp : d - 1 + 2 ^ levelN e₀.1.2 = e₀.2.2 - 1 := by
        rw [hq2, Nat.add_comm (2 ^ levelN e₀.1.2) d]
        exact (Nat.sub_add_comm (by omega)).symm
      calc ((fighterDirs d t).filter fun e ↦ decide (e.2.2 = e₀.2.2)).length
          ≤ 2 * cExp * 2 ^ (2 ^ levelN e₀.1.2) := hsub2
        _ ≤ 2 ^ (d - 1) * 2 ^ (2 ^ levelN e₀.1.2) := Nat.mul_le_mul_right _ h2c
        _ = 2 ^ (e₀.2.2 - 1) := by rw [← pow_add, hexp]
    · have hfilt_eq : (fighterDirs d t).filter (fun e ↦ decide (e.2.2 = e₀.2.2)) =
          (fighterDirs d t).filter (fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = e₀.2.2)) := by
        have : ∀ L : List DirEntry, (∀ e ∈ L, e ∈ fighterDirs d t) →
            L.filter (fun e ↦ decide (e.2.2 = e₀.2.2)) =
            L.filter (fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = e₀.2.2)) := by
          intro L hL
          induction L with
          | nil => rfl
          | cons a tl ih =>
            simp only [List.filter_cons]
            by_cases ha : a.2.2 = e₀.2.2
            · have htag_a := tag_eq_of_mem_fighterDirs_same_len (hL a List.mem_cons_self) he₀ ha
              have ha3 : a.1.1 = 3 := by rw [Prod.mk.injEq] at htag_a; rw [htag_a.1, h3]
              simp [ha, ha3, ih fun e he ↦ hL e (List.mem_cons_of_mem _ he)]
            · simp [ha, ih fun e he ↦ hL e (List.mem_cons_of_mem _ he)]
        exact this (fighterDirs d t) fun _ h ↦ h
      rw [hfilt_eq]
      set L3 := ((fighterDirs d t).filter fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = e₀.2.2)).map
        fun e ↦ e.2.1
      have hndL3 : L3.Nodup := hinv.2.1 e₀.2.2
      have hsub_V : (↑L3.toFinset : Set (List Bool)) ⊆ simpleStrings baseV (e₀.2.2 - d / 2) := by
        intro z hz
        simp only [Finset.mem_coe, List.mem_toFinset, L3, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hz
        obtain ⟨e, ⟨he, he3, heq⟩, rfl⟩ := hz
        obtain ⟨_, hbre⟩ := hinv.1 e he
        rcases hbre with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, _, k, hk, hmem⟩
        · omega
        · omega
        · rw [heq] at hk
          have hcv := complexity_le_of_mem_baseVTable hmem
          have hle : baseV.complexity e.2.1 ≤ e₀.2.2 - d / 2 := hcv.trans hk
          change baseV.ecomplexity e.2.1 ≤ (e₀.2.2 - d / 2 : ℕ)
          rw [← natCast_complexity_baseV]
          exact_mod_cast hle
      have hVlt := finite_and_ncard_simpleStrings_lt baseV (e₀.2.2 - d / 2)
      have hnc := (Set.ncard_le_ncard hsub_V hVlt.1).trans_lt hVlt.2
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hndL3] at hnc
      have hL3len : L3.length =
          ((fighterDirs d t).filter fun e ↦ decide (e.1.1 = 3 ∧ e.2.2 = e₀.2.2)).length :=
        List.length_map _
      rw [← hL3len]
      have hq_ge : d ≤ e₀.2.2 := by rw [levelM_eq] at hlo; omega
      exact (le_of_lt hnc).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- **Directive Realization Theorem**: for `d ≥ dRes`, every directive `((dType, l), (z, q))`
emitted by Algorithm `F` at any step `t` satisfies `(fighterU d).complexity z ≤ q`. -/
theorem complexity_fighterU_le_of_mem_fighterDirs {d t dType l q : ℕ} {z : List Bool}
    (hd : dRes ≤ d) (hmem : ((dType, l), (z, q)) ∈ fighterDirs d t) :
    (fighterU d).complexity z ≤ q := by
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 5) (le_trans (le_max_left _ _) hd)
  obtain ⟨hel, hbr⟩ := mem_fighterDirs_spec hmem
  dsimp only at hbr
  have hq1 : 1 ≤ q := by
    rcases hbr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, hlo, _, _⟩
    · rw [h, levelM_eq]; omega
    · rw [h]; have := Nat.one_le_two_pow (n := levelN l); omega
    · omega
  obtain ⟨p, hplen, hprod⟩ := exists_fighterG_produces_of_mem_fighterDirs hq1 hmem
    (length_dirsOfLen_le hd t q)
  exact (complexity_universalMachineStructure_le_iff hd1 (ecomplexity_baseV_ne_top z)).mpr
    (Or.inr ⟨hq1, p, le_of_eq hplen, hprod⟩)

end Papers.arxiv_2605_16261
