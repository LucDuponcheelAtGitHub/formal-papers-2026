module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityTwDPMasks

import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic

/-!
# Child-to-Parent Bag Table Projection and Lifting (`arXiv:2604.15274`)

This module implements the three-phase streaming operation `bvProjectAndLift k Bc Bt tab` used to
project a child bag's `k ^ |Bc|` coloring table onto `Bc ∩ Bt`, lift it to `Bt`, and align the
coordinates to `Bt`, and proves its exact semantic specification and unconditional state-size bounds
under standard Lean axioms. The `ComputableInO` complexity certificates live in
`TractabilityTwDPJoinTime`.

## Main definitions

* `Papers.«arxiv-2604.15274».MatchesOn`: agreement of base-`k` coloring indices on shared bag
  vertices.
* `Papers.«arxiv-2604.15274».bvProjectAndLift`: three-phase project/lift/align operator on
  bag-coloring bitvectors.

## Main results

* `Papers.«arxiv-2604.15274».baseKDigit_ext`, `exists_idx_of_fn`: base-`k` encoding bijection.
* `Papers.«arxiv-2604.15274».bvProjectAndLift_length`, `bvProjectAndLift_getElem_iff`: exact
  semantic specification on deduplicated bags.
* `Papers.«arxiv-2604.15274».bvProjectAndLift_length_le`: unconditional output-length bound.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Base-`k` Digit Utilities and `MatchesOn` -/

theorem baseKDigit_mod_pow {k p m idx : ℕ} (hp : p < m) :
    baseKDigit k p (idx % k ^ m) = baseKDigit k p idx := by
  rw [baseKDigit_eq, baseKDigit_eq]
  have hmul : k ^ m = (k ^ (m - p - 1) * k) * k ^ p := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hmul, Nat.mod_mul_left_div_self idx (k ^ p) (k ^ (m - p - 1) * k),
    Nat.mod_mod_of_dvd _ (dvd_mul_left k _)]

theorem baseKDigit_last_eq_div {k len idx : ℕ} (hlen : 0 < len) (hidx : idx < k ^ len) :
    baseKDigit k (len - 1) idx = idx / k ^ (len - 1) := by
  rw [baseKDigit_eq]
  apply Nat.mod_eq_of_lt
  have hk : 0 < k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    subst hk0; rw [zero_pow (by omega)] at hidx; omega
  exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr (by
    rw [← pow_succ', Nat.sub_add_cancel hlen]; exact hidx)

theorem baseKDigit_ext {k len idx₁ idx₂ : ℕ} (h1 : idx₁ < k ^ len) (h2 : idx₂ < k ^ len)
    (h : ∀ p < len, baseKDigit k p idx₁ = baseKDigit k p idx₂) : idx₁ = idx₂ := by
  induction len generalizing idx₁ idx₂ with
  | zero => simp at h1 h2; omega
  | succ len ih =>
    have hk : 0 < k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      subst hk0; rw [zero_pow (Nat.succ_ne_zero _)] at h1; omega
    have h0 : idx₁ % k = idx₂ % k := by
      have := h 0 (Nat.succ_pos len); simpa [baseKDigit_eq] using this
    have hdiv1 : idx₁ / k < k ^ len :=
      (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm, ← pow_succ']; exact h1)
    have hdiv2 : idx₂ / k < k ^ len :=
      (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm, ← pow_succ']; exact h2)
    have hdiv_eq : idx₁ / k = idx₂ / k := ih hdiv1 hdiv2 fun p hp ↦ by
      have := h (p + 1) (Nat.succ_lt_succ hp)
      simp only [baseKDigit_eq] at this ⊢
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have hdm1 := Nat.div_add_mod idx₁ k
    have hdm2 := Nat.div_add_mod idx₂ k
    rw [hdiv_eq] at hdm1
    omega

theorem exists_idx_of_fn {k len : ℕ} (_hk : 0 < k) (f : Fin len → ℕ) (hf : ∀ p, f p < k) :
    ∃ idx < k ^ len, ∀ p : Fin len, baseKDigit k p.1 idx = f p := by
  induction len with
  | zero => exact ⟨0, by simp, fun p ↦ Fin.elim0 p⟩
  | succ len ih =>
    obtain ⟨j, hj, hfj⟩ := ih (fun p ↦ f p.succ) fun p ↦ hf p.succ
    refine ⟨insertBaseKDigit k 0 (f ⟨0, Nat.succ_pos _⟩) j,
      insertBaseKDigit_lt (Nat.succ_pos _) (hf ⟨0, Nat.succ_pos _⟩) hj, fun p ↦ ?_⟩
    cases p using Fin.cases with
    | zero => exact baseKDigit_insert_eq (hf ⟨0, Nat.succ_pos _⟩)
    | succ q =>
      rw [Fin.val_succ, baseKDigit_insert_gt (hf ⟨0, Nat.succ_pos _⟩) (Nat.succ_pos q.1)]
      exact hfj q

/-- Agreement of two base-`k` bag-coloring indices on all shared vertices of `B₁` and `B₂`. -/
@[expose] def MatchesOn (k : ℕ) (B₁ : List ℕ) (idx₁ : ℕ) (B₂ : List ℕ) (idx₂ : ℕ) : Prop :=
  ∀ (i : Fin B₁.length) (j : Fin B₂.length), B₁[i.1] = B₂[j.1] →
    baseKDigit k i.1 idx₁ = baseKDigit k j.1 idx₂

theorem MatchesOn.symm {k : ℕ} {B₁ B₂ : List ℕ} {idx₁ idx₂ : ℕ}
    (h : MatchesOn k B₁ idx₁ B₂ idx₂) : MatchesOn k B₂ idx₂ B₁ idx₁ :=
  fun i j heq ↦ (h j i heq.symm).symm

/-! ### 2. Three-Phase `bvProjectAndLift` Definitions -/

/-- Phase 1 step: rotate coordinate `0` to the end if `curB[0] ∈ Bt`, else forget coordinate `0`. -/
@[expose] def bvProjectStep (k : ℕ) (Bt : List ℕ) (s : List ℕ × List Bool) : List ℕ × List Bool :=
  if s.1.isEmpty then s
  else
    let v := s.1.headD 0
    if decide (v ∈ Bt) then
      (s.1.tail ++ [v], bvMoveToEndSafe k s.1.length 0 s.2)
    else
      (s.1.tail, bvForgetSafe k s.1.length 0 s.2)

/-- Phase 1: project `Bc` onto `Bc ∩ Bt` by iterating `bvProjectStep` `Bc.length` times. -/
@[expose] def bvProjectPhase (k : ℕ) (Bc Bt : List ℕ) (tab : List Bool) : List ℕ × List Bool :=
  (List.range Bc.length).foldl (fun s _ ↦ bvProjectStep k Bt s) (Bc, bvClamp tab (k ^ Bc.length))

/-- Phase 2 step: append missing vertex `v ∈ Bt \ curB` and repeat the table `k` times. -/
@[expose] def bvLiftStep (k : ℕ) (Bt : List ℕ) (s : List ℕ × List Bool) (v : ℕ)
  : List ℕ × List Bool :=
  if decide (v ∈ s.1) || decide (Bt.length ≤ s.1.length) then s
  else (s.1 ++ [v], bvClamp (bvRepeat s.2 k) (k ^ (s.1.length + 1)))

/-- Phase 2: lift all vertices of `Bt \ curB` onto the table. -/
@[expose] def bvLiftPhase (k : ℕ) (Bt : List ℕ) (s : List ℕ × List Bool) : List ℕ × List Bool :=
  Bt.foldl (bvLiftStep k Bt) s

/-- Phase 3 step: move `v` from its current index `p` to the end of `curB`. -/
@[expose] def bvAlignStep (k : ℕ) (s : List ℕ × List Bool) (v : ℕ) : List ℕ × List Bool :=
  let p := s.1.idxOf v
  if decide (p < s.1.length) then
    (s.1.take p ++ s.1.drop (p + 1) ++ [v], bvMoveToEndSafe k s.1.length p s.2)
  else s

/-- Phase 3: align coordinates of `curB` to match `Bt` verbatim. -/
@[expose] def bvAlignPhase (k : ℕ) (Bt : List ℕ) (s : List ℕ × List Bool) : List ℕ × List Bool :=
  Bt.foldl (bvAlignStep k) s

/-- Projects a `k ^ |Bc|` table for bag `Bc` onto `Bc ∩ Bt`, lifts it to `Bt`, and aligns the
coordinates to `Bt`. -/
@[expose] def bvProjectAndLift (k : ℕ) (Bc Bt : List ℕ) (tab : List Bool) : List Bool :=
  (bvAlignPhase k Bt (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab))).2

/-! ### 3. Semantic Correctness of the Three Phases -/

private theorem perm_moveToEnd {B : List ℕ} {p : ℕ} (hp : p < B.length) :
    (B.take p ++ B.drop (p + 1) ++ [B[p]]).Perm B := by
  have hsplit : B = B.take p ++ (B[p] :: B.drop (p + 1)) := by
    conv_lhs => rw [← List.take_append_drop p B]
    congr 1
    rw [List.drop_eq_getElem_cons hp]
  conv_rhs => rw [hsplit]
  rw [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_singleton B[p] (B.drop (p + 1)))

private theorem bvMoveToEndSafe_matches {k p : ℕ} (hk : 0 < k) {B : List ℕ} (hnd : B.Nodup)
    (hp : p < B.length) {tab : List Bool} (hlen : tab.length = k ^ B.length) :
    let B' := B.take p ++ B.drop (p + 1) ++ [B[p]]
    let tab' := bvMoveToEndSafe k B.length p tab
    ∃ hlen' : tab'.length = k ^ B'.length,
      B'.length = B.length ∧ B'.Nodup ∧
      ∀ (idx' : ℕ) (hidx' : idx' < k ^ B'.length),
        tab'[idx']'(hlen' ▸ hidx') = true ↔
          ∃ (idx : ℕ) (hidx : idx < k ^ B.length),
            tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k B idx B' idx' := by
  intro B' tab'
  have hperm : B'.Perm B := perm_moveToEnd hp
  have hB'_len : B'.length = B.length := hperm.length_eq
  have hB'_nd : B'.Nodup := hperm.nodup_iff.mpr hnd
  have htab'_eq : tab' = bvMoveToEndAt k B.length p tab := bvMoveToEndSafe_eq hk hp hlen
  have hlen' : tab'.length = k ^ B'.length := by
    rw [htab'_eq, bvMoveToEndAt_length hk hp hlen, hB'_len]
  refine ⟨hlen', hB'_len, hB'_nd, fun idx' hidx' ↦ ?_⟩
  have hidx'_B : idx' < k ^ B.length := hB'_len ▸ hidx'
  have hBpos : 0 < B.length := by omega
  have hkp : 0 < k ^ (B.length - 1) := Nat.pow_pos hk
  have hr_lt : idx' / k ^ (B.length - 1) < k :=
    (Nat.div_lt_iff_lt_mul hkp).mpr (by rw [← pow_succ', Nat.sub_add_cancel hBpos]; exact hidx'_B)
  have hj_lt : idx' % k ^ (B.length - 1) < k ^ (B.length - 1) := Nat.mod_lt idx' hkp
  set idx0 := insertBaseKDigit k p (idx' / k ^ (B.length - 1)) (idx' % k ^ (B.length - 1))
  have hidx0_lt : idx0 < k ^ B.length := insertBaseKDigit_lt hp hr_lt hj_lt
  have hget : tab'[idx']'(hlen' ▸ hidx') = tab[idx0]'(hlen ▸ hidx0_lt) := by
    simp only [htab'_eq]; exact bvMoveToEndAt_getElem hk hp hlen hidx'_B
  have hdigit_eq : ∀ q : Fin B.length,
      (q.1 < p → baseKDigit k q.1 idx0 = baseKDigit k q.1 idx') ∧
      (q.1 = p → baseKDigit k q.1 idx0 = baseKDigit k (B.length - 1) idx') ∧
      (p < q.1 → baseKDigit k q.1 idx0 = baseKDigit k (q.1 - 1) idx') := fun q ↦ by
    refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
    · rw [baseKDigit_insert_lt hk hlt, baseKDigit_mod_pow (by omega)]
    · rw [heq, baseKDigit_insert_eq hr_lt, baseKDigit_last_eq_div hBpos hidx'_B]
    · rw [baseKDigit_insert_gt hr_lt hgt, baseKDigit_mod_pow (by omega)]
  have hB'_get : ∀ j : Fin B'.length,
      (∀ hj : j.1 < p, B'[j.1] = B[j.1]'(by omega)) ∧
      (∀ hj : p ≤ j.1 ∧ j.1 < B.length - 1, B'[j.1] = B[j.1 + 1]'(by omega)) ∧
      (j.1 = B.length - 1 → B'[j.1] = B[p]) := fun j ↦ by
    have hlt1 : (B.take p ++ B.drop (p + 1)).length = B.length - 1 := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have hlt_take : (B.take p).length = p := by rw [List.length_take]; omega
    refine ⟨fun hj ↦ ?_, fun ⟨hge, hlt⟩ ↦ ?_, fun heq ↦ ?_⟩
    · simp only [B']
      rw [List.getElem_append_left (by rw [hlt1]; omega),
        List.getElem_append_left (by rw [hlt_take]; exact hj), List.getElem_take]
    · simp only [B']
      rw [List.getElem_append_left (by rw [hlt1]; exact hlt),
        List.getElem_append_right (by rw [hlt_take]; exact hge), List.getElem_drop]
      simp only [hlt_take]; congr 1; omega
    · simp only [B']
      rw [List.getElem_append_right (by rw [hlt1]; omega)]
      simp only [hlt1, heq, Nat.sub_self, List.getElem_singleton]
  have hB_in_B' : ∀ q : Fin B.length, ∃ j : Fin B'.length,
      B[q.1] = B'[j.1] ∧ baseKDigit k q.1 idx0 = baseKDigit k j.1 idx' := fun q ↦ by
    rcases lt_trichotomy q.1 p with hlt | heq | hgt
    · refine ⟨⟨q.1, by omega⟩, ((hB'_get ⟨q.1, by omega⟩).1 hlt).symm, (hdigit_eq q).1 hlt⟩
    · refine ⟨⟨B.length - 1, by omega⟩, ?_, (hdigit_eq q).2.1 heq⟩
      rw [(hB'_get ⟨B.length - 1, by omega⟩).2.2 rfl]; congr 1
    · refine ⟨⟨q.1 - 1, by omega⟩, ?_, (hdigit_eq q).2.2 hgt⟩
      have h1 := (hB'_get ⟨q.1 - 1, by omega⟩).2.1 ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [h1]; congr 1; dsimp only; omega
  rw [hget]
  constructor
  · intro ht
    refine ⟨idx0, hidx0_lt, ht, fun i j hij ↦ ?_⟩
    obtain ⟨j0, hj0_eq, hj0_dig⟩ := hB_in_B' i
    have hjj : j0 = j := Fin.ext ((List.Nodup.getElem_inj_iff hB'_nd).mp (hj0_eq.symm.trans hij))
    rw [hj0_dig, hjj]
  · rintro ⟨idx, hidx, ht, hmatch⟩
    have heq_idx : idx = idx0 := baseKDigit_ext hidx hidx0_lt fun q hq ↦ by
      obtain ⟨j0, hj0_eq, hj0_dig⟩ := hB_in_B' ⟨q, hq⟩
      exact (hmatch ⟨q, hq⟩ j0 hj0_eq).trans hj0_dig.symm
    subst heq_idx
    exact ht

private theorem bvForgetSafe_zero_matches {k : ℕ} (hk : 0 < k) {v : ℕ} {B : List ℕ}
    (hnd : (v :: B).Nodup) {tab : List Bool} (hlen : tab.length = k ^ (v :: B).length) :
    let tab' := bvForgetSafe k (v :: B).length 0 tab
    ∃ hlen' : tab'.length = k ^ B.length,
      ∀ (j : ℕ) (hj : j < k ^ B.length),
        tab'[j]'(hlen' ▸ hj) = true ↔
          ∃ (idx : ℕ) (hidx : idx < k ^ (v :: B).length),
            tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k (v :: B) idx B j := by
  intro tab'
  have hp : 0 < (v :: B).length := Nat.succ_pos _
  have htab'_eq : tab' = bvForgetAt k (v :: B).length 0 tab := bvForgetSafe_eq hk hp hlen
  have hlen' : tab'.length = k ^ B.length := by
    rw [htab'_eq, bvForgetAt_length hk hp hlen]; simp
  obtain ⟨hv_notMem, hB_nd⟩ := List.nodup_cons.mp hnd
  refine ⟨hlen', fun j hj ↦ ?_⟩
  have hget := bvForgetAt_getElem hk hp hlen (j := j) (by simpa using hj)
  simp only [htab'_eq]
  rw [hget]
  constructor
  · rintro ⟨r, hr, ht⟩
    refine ⟨insertBaseKDigit k 0 r j, insertBaseKDigit_lt hp hr (by simpa using hj), ht, ?_⟩
    intro i j' hij
    cases hi : i.1 with
    | zero =>
      simp only [hi, List.getElem_cons_zero] at hij
      exact (hv_notMem (hij ▸ List.getElem_mem j'.2)).elim
    | succ q =>
      simp only [hi, List.getElem_cons_succ] at hij
      have hqj : q = j'.1 := (List.Nodup.getElem_inj_iff hB_nd).mp hij
      rw [baseKDigit_insert_gt hr (Nat.succ_pos q), Nat.succ_sub_one, hqj]
  · rintro ⟨idx, hidx, ht, hmatch⟩
    refine ⟨baseKDigit k 0 idx, baseKDigit_lt hk, ?_⟩
    have heq : insertBaseKDigit k 0 (baseKDigit k 0 idx) j = idx :=
      baseKDigit_ext (insertBaseKDigit_lt hp (baseKDigit_lt hk) (by simpa using hj)) hidx
        fun q hq ↦ by
        cases q with
        | zero => exact baseKDigit_insert_eq (baseKDigit_lt hk)
        | succ q =>
          rw [baseKDigit_insert_gt (baseKDigit_lt hk) (Nat.succ_pos q), Nat.succ_sub_one]
          exact (hmatch ⟨q + 1, hq⟩ ⟨q, Nat.lt_of_succ_lt_succ hq⟩ rfl).symm
    simpa only [heq] using ht

private theorem matchesOn_trans_subset {k : ℕ} {B₁ B₂ B₃ : List ℕ} {idx₁ idx₂ idx₃ : ℕ}
    (h12 : MatchesOn k B₁ idx₁ B₂ idx₂) (h23 : MatchesOn k B₂ idx₂ B₃ idx₃)
    (hsub : ∀ v, v ∈ B₁ → v ∈ B₃ → v ∈ B₂) : MatchesOn k B₁ idx₁ B₃ idx₃ := by
  intro i l hil
  have hmem2 : B₁[i.1] ∈ B₂ := hsub _ (List.getElem_mem i.2) (hil ▸ List.getElem_mem l.2)
  obtain ⟨j, hj, hBj⟩ := List.getElem_of_mem hmem2
  exact (h12 i ⟨j, hj⟩ hBj.symm).trans (h23 ⟨j, hj⟩ l (hBj.trans hil))

private theorem bvProjectPhase_spec {k : ℕ} (hk : 0 < k) {Bc Bt : List ℕ} (hBc : Bc.Nodup)
    {tab : List Bool} (hlen : tab.length = k ^ Bc.length) :
    let res := bvProjectPhase k Bc Bt tab
    res.1 = Bc.filter (fun v ↦ decide (v ∈ Bt)) ∧ res.1.Nodup ∧
      ∃ hres_len : res.2.length = k ^ res.1.length,
        ∀ (idx' : ℕ) (hidx' : idx' < k ^ res.1.length),
          res.2[idx']'(hres_len ▸ hidx') = true ↔
            ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
              tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx res.1 idx' := by
  have hpref : ∀ r ≤ Bc.length,
      let s := (List.range r).foldl (fun s _ ↦ bvProjectStep k Bt s)
        (Bc, bvClamp tab (k ^ Bc.length))
      s.1 = Bc.drop r ++ (Bc.take r).filter (fun v ↦ decide (v ∈ Bt)) ∧ s.1.Nodup ∧
        ∃ hsl : s.2.length = k ^ s.1.length,
          ∀ (idx' : ℕ) (hidx' : idx' < k ^ s.1.length),
            s.2[idx']'(hsl ▸ hidx') = true ↔
              ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
                tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx s.1 idx' := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.drop_zero, List.take_zero, List.filter_nil,
        List.append_nil, bvClamp_eq_self hlen.le]
      refine ⟨trivial, hBc, hlen, fun idx' hidx' ↦ ?_⟩
      constructor
      · intro ht
        exact ⟨idx', hidx', ht, fun i j hij ↦ by
          have : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hBc).mp hij)
          rw [this]⟩
      · rintro ⟨idx, hidx, ht, hm⟩
        have heq : idx = idx' := baseKDigit_ext hidx hidx' fun p hp ↦ hm ⟨p, hp⟩ ⟨p, hp⟩ rfl
        subst heq; exact ht
    | succ r ih =>
      obtain ⟨hs1, hnd, hsl, hspec⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set s := (List.range r).foldl (fun s _ ↦ bvProjectStep k Bt s)
        (Bc, bvClamp tab (k ^ Bc.length))
      have hdrop : Bc.drop r = Bc[r]'(by omega) :: Bc.drop (r + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hs1_cons : s.1 = Bc[r]'(by omega) ::
          (Bc.drop (r + 1) ++ (Bc.take r).filter (fun v ↦ decide (v ∈ Bt))) := by
        rw [hs1, hdrop, List.cons_append]
      have htake_succ : Bc.take (r + 1) = Bc.take r ++ [Bc[r]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hne : s.1.isEmpty = false := by rw [hs1_cons]; rfl
      have hhead : s.1.headD 0 = Bc[r]'(by omega) := by rw [hs1_cons]; rfl
      have htail : s.1.tail = Bc.drop (r + 1) ++ (Bc.take r).filter (fun v ↦ decide (v ∈ Bt)) := by
        rw [hs1_cons]; rfl
      unfold bvProjectStep
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hhead]
      by_cases hv : Bc[r]'(by omega) ∈ Bt
      · simp only [decide_eq_true hv, ↓reduceIte]
        have hstep_B : s.1.tail ++ [Bc[r]'(by omega)] =
            Bc.drop (r + 1) ++ (Bc.take (r + 1)).filter (fun v ↦ decide (v ∈ Bt)) := by
          simp only [htail, htake_succ, List.filter_append, List.filter_cons, decide_eq_true hv,
            ↓reduceIte, List.filter_nil, List.append_assoc]
        have hstep_B0 : s.1.take 0 ++ s.1.drop 1 ++ [s.1[0]'(by rw [hs1_cons]; simp)] =
            s.1.tail ++ [Bc[r]'(by omega)] := by
          simp only [hs1_cons, List.take_zero, List.nil_append, List.drop_succ_cons,
            List.drop_zero, List.getElem_cons_zero, List.tail_cons]
        obtain ⟨hlen', _, hnd', hmove⟩ := bvMoveToEndSafe_matches hk hnd
          (p := 0) (by rw [hs1_cons]; simp) hsl
        simp only [hstep_B0] at hlen' hnd' hmove
        refine ⟨hstep_B, hnd', hlen', fun idx' hidx' ↦ ?_⟩
        rw [hmove idx' hidx']
        constructor
        · rintro ⟨idx1, hidx1, ht1, hm1⟩
          obtain ⟨idx, hidx, ht, hm⟩ := (hspec idx1 hidx1).mp ht1
          refine ⟨idx, hidx, ht, matchesOn_trans_subset hm hm1 fun w _ hw2 ↦ ?_⟩
          have hp0 := perm_moveToEnd (B := s.1) (p := 0) (by rw [hs1_cons]; simp)
          rw [hstep_B0] at hp0
          exact hp0.mem_iff.mp hw2
        · rintro ⟨idx, hidx, ht, hm⟩
          have hp0 := perm_moveToEnd (B := s.1) (p := 0) (by rw [hs1_cons]; simp)
          rw [hstep_B0] at hp0
          have hm_s1 : MatchesOn k Bc idx s.1
              (insertBaseKDigit k 0 (idx' / k ^ (s.1.length - 1))
                (idx' % k ^ (s.1.length - 1))) := by
            intro i j hij
            have hw : s.1[j.1] ∈ s.1.tail ++ [Bc[r]'(by omega)] :=
              hp0.mem_iff.mpr (List.getElem_mem j.2)
            obtain ⟨l, hl, hBl⟩ := List.getElem_of_mem hw
            have hidx_lt : idx' < k ^ s.1.length := by
              rw [← hp0.length_eq]; exact hidx'
            have hBpos : 0 < s.1.length := by rw [hs1_cons]; simp
            have hkp : 0 < k ^ (s.1.length - 1) := Nat.pow_pos hk
            have hr_lt : idx' / k ^ (s.1.length - 1) < k := by
              apply (Nat.div_lt_iff_lt_mul hkp).mpr
              rw [← pow_succ', Nat.sub_add_cancel hBpos]
              exact hidx_lt
            have hidx1_lt : insertBaseKDigit k 0 (idx' / k ^ (s.1.length - 1))
                (idx' % k ^ (s.1.length - 1)) < k ^ s.1.length :=
              insertBaseKDigit_lt hBpos hr_lt (Nat.mod_lt _ hkp)
            have h1 := hm i ⟨l, hl⟩ (hij.trans hBl.symm)
            dsimp only at h1
            -- Compare digit `j.1` of `insertBaseKDigit` with digit `l` of `idx'`:
            cases hj0 : j.1 with
            | zero =>
              have hBl' : (s.1.tail ++ [Bc[r]'(by omega)])[l] = Bc[r]'(by omega) := by
                rw [hBl]; simp [hj0, hs1_cons]
              have hlast : (s.1.tail ++ [Bc[r]'(by omega)])[s.1.length - 1]'(by
                rw [hp0.length_eq]; omega) = Bc[r]'(by omega) := by
                have htl : s.1.tail.length = s.1.length - 1 := List.length_tail
                rw [List.getElem_append_right (by omega)]
                simp [htl]
              have hl_eq : l = s.1.length - 1 :=
                (List.Nodup.getElem_inj_iff hnd').mp (hBl'.trans hlast.symm)
              rw [h1, hl_eq, baseKDigit_insert_eq hr_lt, baseKDigit_last_eq_div hBpos hidx_lt]
            | succ q =>
              have htl : s.1.tail.length = s.1.length - 1 := List.length_tail
              have hq_lt : q < s.1.tail.length := by omega
              have hBl' : (s.1.tail ++ [Bc[r]'(by omega)])[l] = s.1.tail[q] := by
                rw [hBl]; simp [hj0, List.getElem_tail]
              have hq_get : (s.1.tail ++ [Bc[r]'(by omega)])[q]'(by
                rw [List.length_append]; omega) = s.1.tail[q] :=
                List.getElem_append_left hq_lt
              have hl_eq : l = q := (List.Nodup.getElem_inj_iff hnd').mp (hBl'.trans hq_get.symm)
              rw [h1, hl_eq, baseKDigit_insert_gt hr_lt (Nat.succ_pos q), Nat.succ_sub_one,
                baseKDigit_mod_pow (by omega)]
          have hBpos : 0 < s.1.length := by rw [hs1_cons]; simp
          have hidx_lt : idx' < k ^ s.1.length := by
            have hp0 := perm_moveToEnd (B := s.1) (p := 0) (by rw [hs1_cons]; simp)
            rw [hstep_B0] at hp0; rw [← hp0.length_eq]; exact hidx'
          have hkp : 0 < k ^ (s.1.length - 1) := Nat.pow_pos hk
          have hr_lt : idx' / k ^ (s.1.length - 1) < k := by
            apply (Nat.div_lt_iff_lt_mul hkp).mpr
            rw [← pow_succ', Nat.sub_add_cancel hBpos]
            exact hidx_lt
          set idx1 := insertBaseKDigit k 0 (idx' / k ^ (s.1.length - 1))
            (idx' % k ^ (s.1.length - 1))
          have hidx1_lt : idx1 < k ^ s.1.length :=
            insertBaseKDigit_lt hBpos hr_lt (Nat.mod_lt _ hkp)
          have ht1 : s.2[idx1]'(hsl ▸ hidx1_lt) = true :=
            (hspec idx1 hidx1_lt).mpr ⟨idx, hidx, ht, hm_s1⟩
          refine ⟨idx1, hidx1_lt, ht1, fun i j hij ↦ ?_⟩
          -- `s.1[i] = (s.1.tail ++ [Bc[r]])[j]`
          cases hi0 : i.1 with
          | zero =>
            have hlast : (s.1.tail ++ [Bc[r]'(by omega)])[s.1.length - 1]'(by
              rw [List.length_append, List.length_tail, List.length_singleton]; omega) =
                Bc[r]'(by omega) := by
              rw [List.getElem_append_right (by simp)]
              simp
            have hij' : (s.1.tail ++ [Bc[r]'(by omega)])[j.1] = Bc[r]'(by omega) := by
              rw [← hij]; simp [hi0, hs1_cons]
            have hj_eq : j.1 = s.1.length - 1 :=
              (List.Nodup.getElem_inj_iff hnd').mp (hij'.trans hlast.symm)
            rw [hj_eq, baseKDigit_insert_eq hr_lt, baseKDigit_last_eq_div hBpos hidx_lt]
          | succ q =>
            have hq_lt : q < s.1.tail.length := by rw [List.length_tail]; omega
            have hq_get : (s.1.tail ++ [Bc[r]'(by omega)])[q]'(by
              rw [List.length_append]; omega) = s.1.tail[q] := List.getElem_append_left hq_lt
            have hij' : (s.1.tail ++ [Bc[r]'(by omega)])[j.1] = s.1.tail[q] := by
              rw [← hij]; simp [hi0, List.getElem_tail]
            have hj_eq : j.1 = q := (List.Nodup.getElem_inj_iff hnd').mp (hij'.trans hq_get.symm)
            rw [hj_eq, baseKDigit_insert_gt hr_lt (Nat.succ_pos q), Nat.succ_sub_one,
              baseKDigit_mod_pow (by omega)]
      · simp only [decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
        have hstep_B : s.1.tail =
            Bc.drop (r + 1) ++ (Bc.take (r + 1)).filter (fun v ↦ decide (v ∈ Bt)) := by
          simp only [htail, htake_succ, List.filter_append, List.filter_cons, decide_eq_false hv,
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
        have hs1_eq : Bc[r]'(by omega) :: s.1.tail = s.1 := by rw [htail, ← hs1_cons]
        have hnd_cons : (Bc[r]'(by omega) :: s.1.tail).Nodup := by rw [hs1_eq]; exact hnd
        have hsl_cons : s.2.length = k ^ (Bc[r]'(by omega) :: s.1.tail).length := by
          rw [hs1_eq]; exact hsl
        obtain ⟨hlen', hforg⟩ := bvForgetSafe_zero_matches hk hnd_cons hsl_cons
        have hlen_eq : s.1.length = (Bc[r]'(by omega) :: s.1.tail).length := by rw [hs1_eq]
        simp only [← hlen_eq] at hlen' hforg
        refine ⟨hstep_B, (List.nodup_cons.mp hnd_cons).2, hlen', fun idx' hidx' ↦ ?_⟩
        rw [hforg idx' hidx']
        constructor
        · rintro ⟨idx1, hidx1, ht1, hm1⟩
          have hidx1' : idx1 < k ^ s.1.length := hidx1
          obtain ⟨idx, hidx, ht, hm⟩ := (hspec idx1 hidx1').mp ht1
          refine ⟨idx, hidx, ht, ?_⟩
          intro i j hij
          have hm' : MatchesOn k s.1 idx1 s.1.tail idx' := by
            intro a b hab
            exact hm1 ⟨a.1, by rw [← hlen_eq]; exact a.2⟩ b (by
              have heq : (Bc[r]'(by omega) :: s.1.tail)[a.1]'(by rw [← hlen_eq]; exact a.2) =
                  s.1[a.1] := by simp only [hs1_eq]
              rw [heq]; exact hab)
          exact matchesOn_trans_subset hm hm' (fun w _ hw2 ↦ by
            rw [hs1_cons]; exact List.mem_cons_of_mem _ (htail ▸ hw2)) i j hij
        · rintro ⟨idx, hidx, ht, hm⟩
          -- Pick the unique `idx1 < k ^ s.1.length` whose digit at `0` is `baseKDigit k r idx`
          -- and whose remaining digits match `idx'`:
          have hidx_r_lt : baseKDigit k r idx < k := baseKDigit_lt hk
          set idx1 := insertBaseKDigit k 0 (baseKDigit k r idx) idx'
          have hidx1_lt : idx1 < k ^ s.1.length := by
            have hlen_s : s.1.length = s.1.tail.length + 1 := by rw [hs1_cons]; rfl
            apply insertBaseKDigit_lt (by omega) hidx_r_lt
            rw [hlen_s, Nat.add_sub_cancel]
            exact hidx'
          have hm_s1 : MatchesOn k Bc idx s.1 idx1 := by
            intro i j hij
            cases hj0 : j.1 with
            | zero =>
              have hBj : s.1[j.1] = Bc[r]'(by omega) := by simp [hj0, hs1_cons]
              have hir : i.1 = r := (List.Nodup.getElem_inj_iff hBc).mp (hij.trans hBj)
              rw [hir, baseKDigit_insert_eq hidx_r_lt]
            | succ q =>
              have hq_lt : q < s.1.tail.length := by rw [List.length_tail]; omega
              have hBj : s.1[j.1] = s.1.tail[q] := by simp [hj0, List.getElem_tail]
              rw [baseKDigit_insert_gt hidx_r_lt (Nat.succ_pos q), Nat.succ_sub_one]
              exact hm i ⟨q, hq_lt⟩ (hij.trans hBj)
          have ht1 : s.2[idx1]'(hsl ▸ hidx1_lt) = true :=
            (hspec idx1 hidx1_lt).mpr ⟨idx, hidx, ht, hm_s1⟩
          refine ⟨idx1, hidx1_lt, ht1, fun i j hij ↦ ?_⟩
          cases hi0 : i.1 with
          | zero =>
            have hnotMem := (List.nodup_cons.mp hnd_cons).1
            simp only [hi0, List.getElem_cons_zero] at hij
            exact (hnotMem (hij ▸ List.getElem_mem j.2)).elim
          | succ q =>
            simp only [hi0, List.getElem_cons_succ] at hij
            have hqj : q = j.1 :=
              (List.Nodup.getElem_inj_iff (List.nodup_cons.mp hnd_cons).2).mp hij
            rw [baseKDigit_insert_gt hidx_r_lt (Nat.succ_pos q), Nat.succ_sub_one, hqj]
  have hfull := hpref Bc.length le_rfl
  simpa [bvProjectPhase] using hfull

private theorem bvLiftPhase_spec {k : ℕ} (hk : 0 < k) {Bc Bt : List ℕ} (hBt : Bt.Nodup)
    {tab : List Bool} (hlen : tab.length = k ^ Bc.length)
    (l : List ℕ) (hl_sub : ∀ v ∈ l, v ∈ Bt)
    (s : List ℕ × List Bool) (hs_nd : s.1.Nodup) (hs_sub : ∀ v ∈ s.1, v ∈ Bt)
    (hs_inter : ∀ v, v ∈ Bc → v ∈ Bt → v ∈ s.1)
    (hs_len : s.2.length = k ^ s.1.length)
    (hs_spec : ∀ (idx' : ℕ) (hidx' : idx' < k ^ s.1.length),
      s.2[idx']'(hs_len ▸ hidx') = true ↔
        ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
          tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx s.1 idx') :
    let res := l.foldl (bvLiftStep k Bt) s
    res.1.Nodup ∧ (∀ v, v ∈ res.1 ↔ v ∈ s.1 ∨ v ∈ l) ∧
      ∃ hres_len : res.2.length = k ^ res.1.length,
        ∀ (idx' : ℕ) (hidx' : idx' < k ^ res.1.length),
          res.2[idx']'(hres_len ▸ hidx') = true ↔
            ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
              tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx res.1 idx' := by
  induction l generalizing s with
  | nil =>
    exact ⟨hs_nd, fun _ ↦ by simp, hs_len, hs_spec⟩
  | cons v l ih =>
    simp only [List.foldl_cons]
    have hvBt : v ∈ Bt := hl_sub v List.mem_cons_self
    have hl_sub' : ∀ w ∈ l, w ∈ Bt := fun w hw ↦ hl_sub w (List.mem_cons_of_mem v hw)
    by_cases hv : v ∈ s.1
    · have hstep : bvLiftStep k Bt s v = s := by unfold bvLiftStep; simp [hv]
      simp only [hstep]
      obtain ⟨h1, h2, h3, h4⟩ := ih hl_sub' s hs_nd hs_sub hs_inter hs_len hs_spec
      exact ⟨h1, fun w ↦ by rw [h2]; simp only [List.mem_cons]; exact ⟨fun h ↦ by tauto,
        fun h ↦ by rcases h with h | rfl | h <;> tauto⟩, h3, h4⟩
    · have hlen_lt : s.1.length < Bt.length := by
        have hss : s.1.toFinset ⊂ Bt.toFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw ↦ List.mem_toFinset.mpr (hs_sub w (List.mem_toFinset.mp hw)),
            fun heq ↦ ?_⟩
          have : v ∈ s.1.toFinset := heq ▸ List.mem_toFinset.mpr hvBt
          exact hv (List.mem_toFinset.mp this)
        have hcard := Finset.card_lt_card hss
        rwa [List.toFinset_card_of_nodup hs_nd, List.toFinset_card_of_nodup hBt] at hcard
      have hstep : bvLiftStep k Bt s v =
          (s.1 ++ [v], bvClamp (bvRepeat s.2 k) (k ^ (s.1.length + 1))) := by
        unfold bvLiftStep
        have hnotle : ¬ Bt.length ≤ s.1.length := by omega
        simp [hv, hnotle]
      simp only [hstep]
      have hrep_len : (bvRepeat s.2 k).length = k ^ (s.1.length + 1) := by
        rw [bvRepeat_length, hs_len, pow_succ']
      have hclamp_eq : bvClamp (bvRepeat s.2 k) (k ^ (s.1.length + 1)) = bvRepeat s.2 k :=
        bvClamp_eq_self hrep_len.le
      have hnd' : (s.1 ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hs_nd, List.nodup_singleton v, fun w hw1 _ hw2 ↦ by
          simp only [List.mem_singleton] at hw2; subst hw2; exact fun h ↦ hv (h ▸ hw1)⟩
      have hsub' : ∀ w ∈ s.1 ++ [v], w ∈ Bt := fun w hw ↦ by
        rcases List.mem_append.mp hw with h1 | h2
        · exact hs_sub w h1
        · rw [List.mem_singleton.mp h2]; exact hvBt
      have hinter' : ∀ w, w ∈ Bc → w ∈ Bt → w ∈ s.1 ++ [v] := fun w h1 h2 ↦
        List.mem_append_left _ (hs_inter w h1 h2)
      have hlen' : (bvClamp (bvRepeat s.2 k) (k ^ (s.1.length + 1))).length =
          k ^ (s.1 ++ [v]).length := by
        rw [hclamp_eq, hrep_len, List.length_append, List.length_singleton]
      have hv_not_Bc : v ∉ Bc := fun hmem ↦ hv (hs_inter v hmem hvBt)
      have hspec' : ∀ (idx' : ℕ) (hidx' : idx' < k ^ (s.1 ++ [v]).length),
          (bvClamp (bvRepeat s.2 k) (k ^ (s.1.length + 1)))[idx']'(hlen' ▸ hidx') = true ↔
            ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
              tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx (s.1 ++ [v]) idx' := by
        intro idx' hidx'
        simp only [hclamp_eq]
        rw [bvRepeat_getElem (by rw [hrep_len]; simpa [List.length_append] using hidx')]
        have hmod_lt : idx' % k ^ s.1.length < k ^ s.1.length := Nat.mod_lt _ (Nat.pow_pos hk)
        have hget_eq : s.2[idx' % s.2.length]'(Nat.mod_lt _
              (by rw [hs_len]; exact Nat.pow_pos hk)) =
            s.2[idx' % k ^ s.1.length]'(hs_len ▸ hmod_lt) := by congr 1; rw [hs_len]
        rw [hget_eq, hs_spec (idx' % k ^ s.1.length) hmod_lt]
        refine exists_congr fun idx ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
        constructor
        · intro hm i j hij
          have hj_lt : j.1 < s.1.length := by
            by_contra hge
            have hjeq : j.1 = s.1.length := by
              have hjl : (s.1 ++ [v]).length = s.1.length + 1 := by simp
              have hj2 : j.1 < (s.1 ++ [v]).length := j.2
              omega
            have hgetv : (s.1 ++ [v])[j.1] = v := by
              rw [List.getElem_append_right (by omega)]
              simp [hjeq]
            exact hv_not_Bc (hij.trans hgetv ▸ List.getElem_mem i.2)
          have hget_l : (s.1 ++ [v])[j.1] = s.1[j.1] := List.getElem_append_left hj_lt
          rw [← baseKDigit_mod_pow hj_lt]
          exact hm i ⟨j.1, hj_lt⟩ (hij.trans hget_l)
        · intro hm i j hij
          have hj_lt : j.1 < (s.1 ++ [v]).length := by rw [List.length_append]; omega
          have hget_l : (s.1 ++ [v])[j.1]'hj_lt = s.1[j.1] := List.getElem_append_left j.2
          rw [baseKDigit_mod_pow j.2]
          exact hm i ⟨j.1, hj_lt⟩ (hij.trans hget_l.symm)
      obtain ⟨h1, h2, h3, h4⟩ := ih hl_sub'
        (s.1 ++ [v], bvClamp (bvRepeat s.2 k) (k ^ (s.1.length + 1)))
        hnd' hsub' hinter' hlen' hspec'
      refine ⟨h1, fun w ↦ ?_, h3, h4⟩
      rw [h2]
      simp only [List.mem_append, List.mem_cons]
      tauto

private theorem bvAlignPhase_spec {k : ℕ} (hk : 0 < k) {Bc Bt : List ℕ} (hBt : Bt.Nodup)
    {tab : List Bool} (hlen : tab.length = k ^ Bc.length)
    (s : List ℕ × List Bool) (hs_nd : s.1.Nodup) (hs_mem : ∀ v, v ∈ s.1 ↔ v ∈ Bt)
    (hs_len : s.2.length = k ^ s.1.length)
    (hs_spec : ∀ (idx' : ℕ) (hidx' : idx' < k ^ s.1.length),
      s.2[idx']'(hs_len ▸ hidx') = true ↔
        ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
          tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx s.1 idx') :
    let res := bvAlignPhase k Bt s
    res.1 = Bt ∧
      ∃ hres_len : res.2.length = k ^ Bt.length,
        ∀ (idx' : ℕ) (hidx' : idx' < k ^ Bt.length),
          res.2[idx']'(hres_len ▸ hidx') = true ↔
            ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
              tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx Bt idx' := by
  have hlen_eq_of_mem : ∀ {A : List ℕ}, A.Nodup → (∀ v, v ∈ A ↔ v ∈ Bt) → A.length = Bt.length := by
    intro A hA hm
    have hfs : A.toFinset = Bt.toFinset := by ext w; simp [hm]
    rw [← List.toFinset_card_of_nodup hA, ← List.toFinset_card_of_nodup hBt, hfs]
  have hpref : ∀ r ≤ Bt.length,
      let t := (Bt.take r).foldl (bvAlignStep k) s
      t.1.Nodup ∧ (∀ v, v ∈ t.1 ↔ v ∈ Bt) ∧ t.1.drop (Bt.length - r) = Bt.take r ∧
        ∃ htl : t.2.length = k ^ t.1.length,
          ∀ (idx' : ℕ) (hidx' : idx' < k ^ t.1.length),
            t.2[idx']'(htl ▸ hidx') = true ↔
              ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
                tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx t.1 idx' := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Nat.sub_zero]
      refine ⟨hs_nd, hs_mem, ?_, hs_len, hs_spec⟩
      rw [List.drop_eq_nil_iff, hlen_eq_of_mem hs_nd hs_mem]
    | succ r ih =>
      obtain ⟨ht_nd, ht_mem, ht_drop, htl, ht_spec⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      set t := (Bt.take r).foldl (bvAlignStep k) s
      set v := Bt[r]'(by omega)
      have hv_in : v ∈ t.1 := (ht_mem v).mpr (List.getElem_mem (by omega))
      set p := t.1.idxOf v
      have hp_lt : p < t.1.length := List.idxOf_lt_length_iff.mpr hv_in
      have ht_len : t.1.length = Bt.length := hlen_eq_of_mem ht_nd ht_mem
      have hget_p : t.1[p]'hp_lt = v := List.getElem_idxOf hp_lt
      have hstep : bvAlignStep k t v =
          (t.1.take p ++ t.1.drop (p + 1) ++ [v], bvMoveToEndSafe k t.1.length p t.2) := by
        unfold bvAlignStep; simp [p, hp_lt]
      rw [hstep]
      have hp_lt_sub : p < Bt.length - r := by
        by_contra hge
        have hmem_drop : v ∈ t.1.drop (Bt.length - r) := by
          rw [← hget_p]
          have h1 : t.1[p]'hp_lt = (t.1.drop (Bt.length - r))[p - (Bt.length - r)]'(by
            rw [List.length_drop, ht_len]; omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [h1]; exact List.getElem_mem _
        rw [ht_drop] at hmem_drop
        obtain ⟨j, hj, hBj⟩ := List.getElem_of_mem hmem_drop
        rw [List.length_take] at hj
        rw [List.getElem_take] at hBj
        have : j = r := (List.Nodup.getElem_inj_iff hBt).mp hBj
        omega
      have hperm := perm_moveToEnd hp_lt
      rw [hget_p] at hperm
      have hdrop_new : (t.1.take p ++ t.1.drop (p + 1) ++ [v]).drop (Bt.length - (r + 1)) =
          Bt.take r ++ [v] := by
        have hlen_prefix : (t.1.take p ++ t.1.drop (p + 1)).length = Bt.length - 1 := by
          simp only [List.length_append, List.length_take, List.length_drop, ht_len]; omega
        rw [List.drop_append]
        have hsub0 : Bt.length - (r + 1) - (t.1.take p ++ t.1.drop (p + 1)).length = 0 := by omega
        rw [hsub0, List.drop_zero, List.drop_append]
        have htake_len : (t.1.take p).length = p := by rw [List.length_take]; omega
        have hdrop_take : (t.1.take p).drop (Bt.length - (r + 1)) = [] := by
          rw [List.drop_eq_nil_iff, htake_len]; omega
        rw [hdrop_take, List.nil_append, List.drop_drop, htake_len,
          show p + 1 + (Bt.length - (r + 1) - p) = Bt.length - r by omega, ht_drop]
      obtain ⟨hlen', _, hnd', hmove⟩ := bvMoveToEndSafe_matches hk ht_nd hp_lt htl
      simp only [hget_p] at hlen' hnd' hmove
      refine ⟨hnd', fun w ↦ hperm.mem_iff.trans (ht_mem w), hdrop_new, hlen', fun idx' hidx' ↦ ?_⟩
      rw [hmove idx' hidx']
      constructor
      · rintro ⟨idx1, hidx1, ht1, hm1⟩
        obtain ⟨idx, hidx, ht, hm⟩ := (ht_spec idx1 hidx1).mp ht1
        exact ⟨idx, hidx, ht, matchesOn_trans_subset hm hm1 fun w _ hw2 ↦ hperm.mem_iff.mp hw2⟩
      · rintro ⟨idx, hidx, ht, hm⟩
        have hBpos : 0 < t.1.length := by omega
        have hidx_lt : idx' < k ^ t.1.length := by rw [← hperm.length_eq]; exact hidx'
        have hkp : 0 < k ^ (t.1.length - 1) := Nat.pow_pos hk
        have hr_lt : idx' / k ^ (t.1.length - 1) < k := by
          apply (Nat.div_lt_iff_lt_mul hkp).mpr
          rw [← pow_succ', Nat.sub_add_cancel hBpos]
          exact hidx_lt
        set idx1 := insertBaseKDigit k p (idx' / k ^ (t.1.length - 1)) (idx' % k ^ (t.1.length - 1))
        have hidx1_lt : idx1 < k ^ t.1.length := insertBaseKDigit_lt hp_lt hr_lt (Nat.mod_lt _ hkp)
        set B' := t.1.take p ++ t.1.drop (p + 1) ++ [v]
        have hB'_get : ∀ j : Fin t.1.length, ∃ l : Fin B'.length,
            t.1[j.1] = B'[l.1] ∧ baseKDigit k j.1 idx1 = baseKDigit k l.1 idx' := fun j ↦ by
          have hlt1 : (t.1.take p ++ t.1.drop (p + 1)).length = t.1.length - 1 := by
            simp only [List.length_append, List.length_take, List.length_drop]; omega
          have hlt_take : (t.1.take p).length = p := by rw [List.length_take]; omega
          rcases lt_trichotomy j.1 p with hlt | heq | hgt
          · refine ⟨⟨j.1, by rw [hperm.length_eq]; exact j.2⟩, ?_, ?_⟩
            · simp only [B']
              rw [List.getElem_append_left (by rw [hlt1]; omega),
                List.getElem_append_left (by rw [hlt_take]; exact hlt), List.getElem_take]
            · rw [baseKDigit_insert_lt hk hlt, baseKDigit_mod_pow (by omega)]
          · refine ⟨⟨t.1.length - 1, by rw [hperm.length_eq]; omega⟩, ?_, ?_⟩
            · simp only [B']
              rw [List.getElem_append_right (by rw [hlt1])]
              simp only [hlt1, Nat.sub_self, List.getElem_singleton, heq, hget_p]
            · rw [heq, baseKDigit_insert_eq hr_lt, baseKDigit_last_eq_div hBpos hidx_lt]
          · refine ⟨⟨j.1 - 1, by rw [hperm.length_eq]; omega⟩, ?_, ?_⟩
            · simp only [B']
              rw [List.getElem_append_left (by rw [hlt1]; omega),
                List.getElem_append_right (by rw [hlt_take]; omega), List.getElem_drop]
              simp only [hlt_take]; congr 1; omega
            · rw [baseKDigit_insert_gt hr_lt hgt, baseKDigit_mod_pow (by omega)]
        have hm_t1 : MatchesOn k Bc idx t.1 idx1 := fun i j hij ↦ by
          obtain ⟨l, hl_eq, hl_dig⟩ := hB'_get j
          exact (hm i l (hij.trans hl_eq)).trans hl_dig.symm
        have ht1 : t.2[idx1]'(htl ▸ hidx1_lt) = true :=
          (ht_spec idx1 hidx1_lt).mpr ⟨idx, hidx, ht, hm_t1⟩
        refine ⟨idx1, hidx1_lt, ht1, fun i j hij ↦ ?_⟩
        obtain ⟨l, hl_eq, hl_dig⟩ := hB'_get i
        have hlj : l = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd').mp (hl_eq.symm.trans hij))
        rw [hl_dig, hlj]
  have hfull := hpref Bt.length le_rfl
  simp only [List.take_length, Nat.sub_self, List.drop_zero] at hfull
  obtain ⟨_, _, heq, hlen', hget'⟩ := hfull
  dsimp only [bvAlignPhase]
  have hlen'' : (Bt.foldl (bvAlignStep k) s).2.length = k ^ Bt.length := by rw [hlen', heq]
  refine ⟨heq, hlen'', fun idx' hidx' ↦ ?_⟩
  have hidx'' : idx' < k ^ (Bt.foldl (bvAlignStep k) s).1.length := by rw [heq]; exact hidx'
  simpa only [heq] using hget' idx' hidx''

theorem bvProjectAndLift_length {k : ℕ} (hk : 0 < k) {Bc Bt : List ℕ} (hBc : Bc.Nodup)
    (hBt : Bt.Nodup) {tab : List Bool} (hlen : tab.length = k ^ Bc.length) :
    (bvProjectAndLift k Bc Bt tab).length = k ^ Bt.length := by
  obtain ⟨h1B, h1nd, h1len, h1spec⟩ := bvProjectPhase_spec hk hBc hlen (Bt := Bt)
  have h1sub : ∀ v ∈ (bvProjectPhase k Bc Bt tab).1, v ∈ Bt := fun v hv ↦ by
    rw [h1B, List.mem_filter] at hv; exact of_decide_eq_true hv.2
  have h1inter : ∀ v, v ∈ Bc → v ∈ Bt → v ∈ (bvProjectPhase k Bc Bt tab).1 := fun v h1 h2 ↦ by
    rw [h1B, List.mem_filter]; exact ⟨h1, decide_eq_true h2⟩
  obtain ⟨h2nd, h2mem, h2len, h2spec⟩ :=
    bvLiftPhase_spec hk hBt hlen Bt (fun _ hv ↦ hv) _ h1nd h1sub h1inter h1len h1spec
  have h2mem' : ∀ v, v ∈ (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1 ↔ v ∈ Bt := fun v ↦ by
    dsimp only [bvLiftPhase]; rw [h2mem]; exact ⟨fun h ↦ h.elim (h1sub v) id, Or.inr⟩
  obtain ⟨_, h3len, _⟩ := bvAlignPhase_spec hk hBt hlen _ h2nd h2mem' h2len h2spec
  exact h3len

theorem bvProjectAndLift_getElem_iff {k : ℕ} (hk : 0 < k) {Bc Bt : List ℕ} (hBc : Bc.Nodup)
    (hBt : Bt.Nodup) {tab : List Bool} (hlen : tab.length = k ^ Bc.length)
    {idx' : ℕ} (hidx' : idx' < k ^ Bt.length) :
    (bvProjectAndLift k Bc Bt tab)[idx']'(bvProjectAndLift_length hk hBc hBt hlen ▸ hidx') = true ↔
      ∃ (idx : ℕ) (hidx : idx < k ^ Bc.length),
        tab[idx]'(hlen ▸ hidx) = true ∧ MatchesOn k Bc idx Bt idx' := by
  obtain ⟨h1B, h1nd, h1len, h1spec⟩ := bvProjectPhase_spec hk hBc hlen (Bt := Bt)
  have h1sub : ∀ v ∈ (bvProjectPhase k Bc Bt tab).1, v ∈ Bt := fun v hv ↦ by
    rw [h1B, List.mem_filter] at hv; exact of_decide_eq_true hv.2
  have h1inter : ∀ v, v ∈ Bc → v ∈ Bt → v ∈ (bvProjectPhase k Bc Bt tab).1 := fun v h1 h2 ↦ by
    rw [h1B, List.mem_filter]; exact ⟨h1, decide_eq_true h2⟩
  obtain ⟨h2nd, h2mem, h2len, h2spec⟩ :=
    bvLiftPhase_spec hk hBt hlen Bt (fun _ hv ↦ hv) _ h1nd h1sub h1inter h1len h1spec
  have h2mem' : ∀ v, v ∈ (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1 ↔ v ∈ Bt := fun v ↦ by
    dsimp only [bvLiftPhase]; rw [h2mem]; exact ⟨fun h ↦ h.elim (h1sub v) id, Or.inr⟩
  obtain ⟨_, _, h3get⟩ := bvAlignPhase_spec hk hBt hlen _ h2nd h2mem' h2len h2spec
  exact h3get idx' hidx'

/-! ### 4. Unconditional State Size Bounds -/

theorem pow_le_pow_add_one (k a b : ℕ) (hab : a ≤ b) : k ^ a ≤ k ^ b + 1 := by
  by_cases hk : k = 0
  · subst hk; cases a <;> simp
  · exact (Nat.pow_le_pow_right (by omega) hab).trans (Nat.le_succ _)

private theorem encList_tail_snoc_le (l : List ℕ) (hne : l.isEmpty = false) :
    (encList encNat (l.tail ++ [l.headD 0])).length = (encList encNat l).length := by
  cases l with
  | nil => simp at hne
  | cons a rest =>
    simp only [List.tail_cons, List.headD_cons, encList_append, encList_cons, encList_nil,
      List.append_nil, List.length_append]
    omega

private theorem encList_tail_le (l : List ℕ) :
    (encList encNat l.tail).length ≤ (encList encNat l).length := by
  cases l with
  | nil => simp
  | cons a rest => simp only [List.tail_cons, encList_cons, List.length_append]; omega

private theorem encList_moveToEnd_eq (l : List ℕ) (v : ℕ) (hp : l.idxOf v < l.length) :
    (encList encNat (l.take (l.idxOf v) ++ l.drop (l.idxOf v + 1) ++ [v])).length =
      (encList encNat l).length := by
  have hget : l[l.idxOf v]'hp = v := List.getElem_idxOf hp
  have hsplit : l = l.take (l.idxOf v) ++ (v :: l.drop (l.idxOf v + 1)) := by
    conv_lhs => rw [← List.take_append_drop (l.idxOf v) l]
    congr 1; rw [List.drop_eq_getElem_cons hp, hget]
  conv_rhs => rw [hsplit]
  simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]
  omega

private theorem bvProjectStep_bounds (k : ℕ) (Bt : List ℕ) (s : List ℕ × List Bool)
    {M : ℕ} (hbl : s.1.length ≤ M) (hbt : s.2.length ≤ k ^ M + 1) :
    let s' := bvProjectStep k Bt s
    s'.1.length ≤ M ∧ (encList encNat s'.1).length ≤ (encList encNat s.1).length ∧
      s'.2.length ≤ k ^ M + 1 := by
  unfold bvProjectStep
  by_cases he : s.1.isEmpty = true
  · simp only [he, ↓reduceIte]; exact ⟨hbl, le_rfl, hbt⟩
  · have hef : s.1.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < s.1.length := by cases h : s.1 <;> simp_all
    split_ifs
    · refine ⟨by rw [List.length_append, List.length_tail, List.length_singleton]; omega,
        (encList_tail_snoc_le s.1 hef).le,
        (bvMoveToEndSafe_length_le _ _ _ _).trans (pow_le_pow_add_one k s.1.length M hbl)⟩
    · refine ⟨by rw [List.length_tail]; omega, encList_tail_le s.1,
        (bvForgetSafe_length_le _ _ _ _).trans
          (pow_le_pow_add_one k (s.1.length - 1) M (by omega))⟩

theorem encList_take_le (l : List ℕ) (n : ℕ) :
    (encList encNat (l.take n)).length ≤ (encList encNat l).length := by
  have h := congrArg (fun x ↦ (encList encNat x).length) (List.take_append_drop n l)
  rw [encList_append, List.length_append] at h; omega

theorem encNat_getElem_le_encList (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (encNat l[i]).length ≤ (encList encNat l).length := by
  have h : l = l.take i ++ (l[i] :: l.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i l]
    congr 1; exact List.drop_eq_getElem_cons hi
  have hl := congrArg (fun x ↦ (encList encNat x).length) h
  rw [encList_append, encList_cons, List.length_append, List.length_append, length_frame] at hl
  omega

private theorem bvLiftStep_bounds (k : ℕ) (Bt : List ℕ) (s : List ℕ × List Bool) (v : ℕ)
    {M1 Mtab : ℕ} (hbl : s.1.length ≤ max M1 Bt.length)
    (hbt : s.2.length ≤ Mtab) (hMtab : k ^ Bt.length + 1 ≤ Mtab) :
    let s' := bvLiftStep k Bt s v
    s'.1.length ≤ max M1 Bt.length ∧
      (encList encNat s'.1).length ≤ (encList encNat s.1).length + (frame (encNat v)).length ∧
      s'.2.length ≤ Mtab := by
  unfold bvLiftStep
  split_ifs with h
  · exact ⟨hbl, Nat.le_add_right _ _, hbt⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h
    have h1 : s.1.length + 1 ≤ Bt.length := h.2
    refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
    · rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]
    · dsimp only
      have hcl := bvClamp_length_le (bvRepeat s.2 k) (k ^ (s.1.length + 1))
      have hpow := pow_le_pow_add_one k (s.1.length + 1) Bt.length h1
      omega

private theorem bvAlignStep_bounds (k : ℕ) (s : List ℕ × List Bool) (v : ℕ)
    {M1 Mtab : ℕ} (hbl : s.1.length ≤ M1)
    (hbt : s.2.length ≤ Mtab) (hMtab : k ^ M1 + 1 ≤ Mtab) :
    let s' := bvAlignStep k s v
    s'.1.length ≤ M1 ∧ (encList encNat s'.1).length ≤ (encList encNat s.1).length ∧
      s'.2.length ≤ Mtab := by
  dsimp only [bvAlignStep]
  split_ifs with hp
  · simp only [decide_eq_true_eq] at hp
    refine ⟨by simp only [List.length_append, List.length_take, List.length_drop,
        List.length_singleton]; omega,
      (encList_moveToEnd_eq s.1 v hp).le, ?_⟩
    dsimp only
    have hcl := bvMoveToEndSafe_length_le k s.1.length (s.1.idxOf v) s.2
    have hpow := pow_le_pow_add_one k s.1.length M1 hbl
    omega
  · exact ⟨hbl, le_rfl, hbt⟩

theorem bvProjectPhase_fold_bounds (k : ℕ) (Bc Bt : List ℕ) (tab : List Bool) (l : List ℕ) :
    let s := l.foldl (fun s _ ↦ bvProjectStep k Bt s) (Bc, bvClamp tab (k ^ Bc.length))
    s.1.length ≤ Bc.length ∧ (encList encNat s.1).length ≤ (encList encNat Bc).length ∧
      s.2.length ≤ k ^ Bc.length + 1 := by
  have hgen : ∀ s : List ℕ × List Bool,
      s.1.length ≤ Bc.length → (encList encNat s.1).length ≤ (encList encNat Bc).length →
      s.2.length ≤ k ^ Bc.length + 1 →
      let r := l.foldl (fun s _ ↦ bvProjectStep k Bt s) s
      r.1.length ≤ Bc.length ∧ (encList encNat r.1).length ≤ (encList encNat Bc).length ∧
        r.2.length ≤ k ^ Bc.length + 1 := by
    induction l with
    | nil => intro s h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons _ xs ih =>
      intro s h1 h2 h3
      simp only [List.foldl_cons]
      obtain ⟨b1, b2, b3⟩ := bvProjectStep_bounds k Bt s h1 h3
      exact ih _ b1 (b2.trans h2) b3
  exact hgen _ le_rfl le_rfl ((bvClamp_length_le tab _).trans (Nat.le_succ _))

theorem bvLiftPhase_fold_bounds (k : ℕ) (Bt : List ℕ) (l : List ℕ) (s : List ℕ × List Bool)
    {M1 Mtab : ℕ} (hbl : s.1.length ≤ max M1 Bt.length)
    (hbt : s.2.length ≤ Mtab) (hMtab : k ^ Bt.length + 1 ≤ Mtab) :
    let r := l.foldl (bvLiftStep k Bt) s
    r.1.length ≤ max M1 Bt.length ∧
      (encList encNat r.1).length ≤ (encList encNat s.1).length + (encList encNat l).length ∧
      r.2.length ≤ Mtab := by
  induction l generalizing s with
  | nil => exact ⟨hbl, by simp, hbt⟩
  | cons v xs ih =>
    simp only [List.foldl_cons, encList_cons, List.length_append]
    obtain ⟨b1, b2, b3⟩ := bvLiftStep_bounds k Bt s v hbl hbt hMtab
    obtain ⟨r1, r2, r3⟩ := ih _ b1 b3
    exact ⟨r1, by omega, r3⟩

theorem bvAlignPhase_fold_bounds (k : ℕ) (l : List ℕ) (s : List ℕ × List Bool)
    {M1 Mtab : ℕ} (hbl : s.1.length ≤ M1)
    (hbt : s.2.length ≤ Mtab) (hMtab : k ^ M1 + 1 ≤ Mtab) :
    let r := l.foldl (bvAlignStep k) s
    r.1.length ≤ M1 ∧ (encList encNat r.1).length ≤ (encList encNat s.1).length ∧
      r.2.length ≤ Mtab := by
  induction l generalizing s with
  | nil => exact ⟨hbl, le_rfl, hbt⟩
  | cons v xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨b1, b2, b3⟩ := bvAlignStep_bounds k s v hbl hbt hMtab
    obtain ⟨r1, r2, r3⟩ := ih _ b1 b3
    exact ⟨r1, r2.trans b2, r3⟩

theorem bvProjectAndLift_length_le (k : ℕ) (Bc Bt : List ℕ) (tab : List Bool) :
    (bvProjectAndLift k Bc Bt tab).length ≤ k ^ Bc.length + k ^ Bt.length + 1 := by
  obtain ⟨h1l, _, h1t⟩ := bvProjectPhase_fold_bounds k Bc Bt tab (List.range Bc.length)
  have h1l' : (bvProjectPhase k Bc Bt tab).1.length ≤ Bc.length := h1l
  have h1t' : (bvProjectPhase k Bc Bt tab).2.length ≤ k ^ Bc.length + 1 := h1t
  obtain ⟨h2l, _, h2t⟩ := bvLiftPhase_fold_bounds k Bt Bt (bvProjectPhase k Bc Bt tab)
    (M1 := Bc.length) (Mtab := k ^ Bc.length + k ^ Bt.length + 1)
    (h1l'.trans (le_max_left _ _)) (by omega) (by omega)
  have hpow : k ^ max Bc.length Bt.length + 1 ≤ k ^ Bc.length + k ^ Bt.length + 1 := by
    rcases le_total Bc.length Bt.length with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  obtain ⟨_, _, h3t⟩ := bvAlignPhase_fold_bounds k Bt
    (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab))
    (M1 := max Bc.length Bt.length) (Mtab := k ^ Bc.length + k ^ Bt.length + 1) h2l h2t hpow
  exact h3t

end Papers.arxiv_2604_15274
