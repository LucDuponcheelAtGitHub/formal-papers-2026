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

public import Papers.arxiv_2605_16261.FighterCore
import Mathlib.Computability.Primrec.List

/-!
# Algorithm `F` (The Fighter) and Constructed Decompressors `G_d`, `U_d`

This module defines the level-transition engine of Algorithm `F` and the constructed auxiliary
and universal decompressors `G_d` and `U_d` (`arXiv:2605.16261`, §3.1):

1. **Level-transition engine**: `applyAliceFuel`, `applySafetyChecks`, `applyBobEvent`,
   `lookupGame`, `updateGame`, `aliceRespond`, `initRemVec`, `resetLevelGame`,
   `updateLevelGame`, `processLevelStep`, `fighterStep`, `fighterState`, and `fighterDirs`,
   together with complete `Primrec` proofs and semantic step characterizations.
2. **Constructed decompressors `fighterG d` and `fighterU d`**: monotone clocked evaluation
   `fighterRunFor`, partial recursiveness `isPartrecBits_fighterG`, universality
   `isUniversalBits_fighterU`, and bidirectional directive-production characterizations.

## Main definitions

* `Papers.«arxiv-2605.16261».fighterState`, `fighterDirs`, `dirsOfLen`: Algorithm `F`.
* `Papers.«arxiv-2605.16261».fighterG`, `fighterU`: constructed auxiliary and universal
  decompressors `G_d` and `U_d`.

## Main results

* `Papers.«arxiv-2605.16261».primrec₂_fighterState`, `primrec₂_fighterDirs`.
* `Papers.«arxiv-2605.16261».isPartrecBits_fighterG`, `isUniversalBits_fighterU`.
* `Papers.«arxiv-2605.16261».exists_mem_fighterDirs_of_fighterG_produces`,
  `Papers.«arxiv-2605.16261».exists_fighterG_produces_of_mem_fighterDirs`.
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Encodable Denumerable Nat.Partrec

private theorem foldr_or_bool_iff' {α : Type*} (L : List α) (p : α → Bool) :
    L.foldr (fun x acc ↦ p x || acc) false = true ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-! ### Algorithm `F` transition steps -/

/-- Execute Alice's move from `remOld` down to `remNew` at level `l`: returns updated `seenS` and
the list of newly emitted Type-2 Fuel directives (of length `2 ^ levelN l + d`). -/
noncomputable def applyAliceFuel (d l : ℕ) (w : List Bool) (remOld remNew : List ℕ)
    (seenS : List (List (List Bool))) : List (List (List Bool)) × List DirEntry :=
  let slots := levelSlots d l
  let n := levelN l
  let newSeen := (List.range slots.length).map fun j ↦
    let delta := remOld[j]?.getD 0 - remNew[j]?.getD 0
    let cur := seenS[j]?.getD []
    cur ++ freshNatBits cur delta
  let newDirs := (List.range slots.length).flatMap fun j ↦
    let delta := remOld[j]?.getD 0 - remNew[j]?.getD 0
    let cur := seenS[j]?.getD []
    let xq := slots[j]?.getD ([], 0)
    let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) w
    (freshNatBits cur delta).map fun s ↦ ((2, l), (bitPair pfx s, 2 ^ n + d))
  (newSeen, newDirs)

/-- Exact specification of `applyAliceFuel`: updated `seenS` length and entries, total directive
count equal to `vecCost remOld remNew`, and exact membership of emitted Type-2 Fuel directives. -/
theorem applyAliceFuel_spec {d l : ℕ} {w : List Bool} {remOld remNew : List ℕ}
    {seenS : List (List (List Bool))} (hlen : remOld.length = (levelSlots d l).length) :
    let res := applyAliceFuel d l w remOld remNew seenS
    res.1.length = (levelSlots d l).length ∧
    (∀ j < (levelSlots d l).length,
      res.1[j]?.getD [] = seenS[j]?.getD [] ++
        freshNatBits (seenS[j]?.getD []) (remOld[j]?.getD 0 - remNew[j]?.getD 0)) ∧
    res.2.length = vecCost remOld remNew ∧
    (∀ e ∈ res.2, e.1 = (2, l) ∧ e.2.2 = 2 ^ levelN l + d) ∧
    (∀ j (hj : j < (levelSlots d l).length) s,
      s ∈ freshNatBits (seenS[j]?.getD []) (remOld[j]?.getD 0 - remNew[j]?.getD 0) →
      let xq := (levelSlots d l)[j]
      ((2, l), (bitPair (bitPair3 xq.1 (natBits (xq.2 - d)) w) s, 2 ^ levelN l + d)) ∈ res.2) := by
  refine ⟨by simp [applyAliceFuel], ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [applyAliceFuel, hj]
  · simp only [applyAliceFuel, vecCost_eq, hlen, List.length_flatMap, List.length_map]
    congr 1
    apply List.map_congr_left
    intro j _
    exact (freshNatBits_spec _ _).1
  · intro e he
    simp only [applyAliceFuel, List.mem_flatMap, List.mem_range, List.mem_map] at he
    obtain ⟨j, _, s, _, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  · intro j hj s hs
    simp only [applyAliceFuel, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨j, hj, s, hs, by simp [List.getElem?_eq_getElem hj]⟩

/-- `applyAliceFuel` is primitive recursive. -/
theorem primrec_applyAliceFuel :
    Primrec fun arg : ((ℕ × ℕ) × List Bool) × ((List ℕ × List ℕ) × List (List (List Bool))) ↦
      applyAliceFuel arg.1.1.1 arg.1.1.2 arg.1.2 arg.2.1.1 arg.2.1.2 arg.2.2 := by
  let A := ((ℕ × ℕ) × List Bool) × ((List ℕ × List ℕ) × List (List (List Bool)))
  have hd : Primrec fun a : A ↦ a.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun a : A ↦ a.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hw : Primrec fun a : A ↦ a.1.2 := Primrec.snd.comp Primrec.fst
  have hro : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hrn : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hss : Primrec fun a : A ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  have hslots : Primrec fun a : A ↦ levelSlots a.1.1.1 a.1.1.2 := primrec₂_levelSlots.comp hd hl
  have hrange : Primrec fun a : A ↦ List.range (levelSlots a.1.1.1 a.1.1.2).length :=
    Primrec.list_range.comp (Primrec.list_length.comp hslots)
  have hdelta : Primrec fun z : A × ℕ ↦
      z.1.2.1.1[z.2]?.getD 0 - z.1.2.1.2[z.2]?.getD 0 :=
    Primrec.nat_sub.comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hro.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hrn.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))
  have hcur : Primrec fun z : A × ℕ ↦ z.1.2.2[z.2]?.getD [] :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (hss.comp Primrec.fst) Primrec.snd)
      (Primrec.const [])
  have hfresh : Primrec fun z : A × ℕ ↦
      freshNatBits (z.1.2.2[z.2]?.getD []) (z.1.2.1.1[z.2]?.getD 0 - z.1.2.1.2[z.2]?.getD 0) :=
    primrec₂_freshNatBits.comp hcur hdelta
  have hseen : Primrec fun a : A ↦ (applyAliceFuel a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2).1 :=
    Primrec.list_map hrange (Primrec₂.mk <| Primrec.list_append.comp hcur hfresh)
  have hxq : Primrec fun z : A × ℕ ↦ (levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (hslots.comp Primrec.fst) Primrec.snd)
      (Primrec.const ([], 0))
  have hpfx : Primrec fun z : A × ℕ ↦
      let xq := (levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)
      bitPair3 xq.1 (natBits (xq.2 - z.1.1.1.1)) z.1.1.2 :=
    primrec_bitPair3.comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp hxq)
        (primrec_natBits.comp (Primrec.nat_sub.comp (Primrec.snd.comp hxq) (hd.comp Primrec.fst))))
      (hw.comp Primrec.fst))
  have hdirs : Primrec fun a : A ↦ (applyAliceFuel a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2).2 :=
    Primrec.list_flatMap hrange
      (Primrec₂.mk <| Primrec.list_map hfresh
        (Primrec₂.mk <| Primrec.pair
          (Primrec.pair (Primrec.const 2) (hl.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair
            (primrec₂_bitPair.comp (hpfx.comp Primrec.fst) Primrec.snd)
            (Primrec.nat_add.comp
              (primrec_two_pow.comp (primrec_levelN.comp (hl.comp (Primrec.fst.comp Primrec.fst))))
              (hd.comp (Primrec.fst.comp Primrec.fst))))))
  exact Primrec.pair hseen hdirs

private def safetyPassV (d t : ℕ) (xq : List Bool × ℕ) : Bool :=
  (baseVTable (t + 1)).foldr (fun p acc ↦ decide (p.1 = xq.1 ∧ p.2 ≤ xq.2 - d / 2) || acc) false

private def safetyAlready (dirs : List DirEntry) (xq : List Bool × ℕ) : Bool :=
  dirs.foldr (fun e acc ↦ decide (e.1.1 = 3 ∧ e.2 = xq) || acc) false

private theorem primrec_safetyPassV :
    Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ safetyPassV arg.1.1 arg.1.2 arg.2 := by
  let A := (ℕ × ℕ) × (List Bool × ℕ)
  have hstep : Primrec₂ fun (a : A) (pAcc : (List Bool × ℕ) × Bool) ↦
      decide (pAcc.1.1 = a.2.1 ∧ pAcc.1.2 ≤ a.2.2 - a.1.1 / 2) || pAcc.2 :=
    Primrec₂.mk <| Primrec.or.comp
      (primrec_decide_of_pred (PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.const 2))))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr
    (primrec_baseVTable.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.const false) hstep

private theorem primrec₂_safetyAlready : Primrec₂ safetyAlready := by
  let A := List DirEntry × (List Bool × ℕ)
  have hstep : Primrec₂ fun (a : A) (eAcc : DirEntry × Bool) ↦
      decide (eAcc.1.1.1 = 3 ∧ eAcc.1.2 = a.2) || eAcc.2 :=
    Primrec₂.mk <| Primrec.or.comp
      (primrec_decide_of_pred (PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.const 3))
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.mk <| Primrec.list_foldr Primrec.fst (Primrec.const false) hstep

/-- Safety Check pass at level `l`, step `t`: for every unlocked slot `j = (x, q)` (`rem[j] = 0`)
satisfying `∃ k ≤ q - d / 2, (x, k) ∈ baseVTable (t + 1)` and not yet emitted as a Type-3
directive, append `((3, l), (x, q))` to `dirs`. -/
noncomputable def applySafetyChecks (d l t : ℕ) (rem : List ℕ) (dirs : List DirEntry) :
    List DirEntry :=
  let slots := levelSlots d l
  let newPayoffs := (List.range slots.length).flatMap fun j ↦
    let xq := slots[j]?.getD ([], 0)
    if decide (rem[j]?.getD 1 = 0) && safetyPassV d t xq && !safetyAlready dirs xq
    then [((3, l), xq)] else []
  dirs ++ newPayoffs

/-- Exact specification of `applySafetyChecks`: appends a duplicate-free list `newP` of new Type-3
level-`l` payoff directives corresponding exactly to unlocked slots passing the `V`-safety check
that were not already emitted as Type-3 directives in `dirs`. -/
theorem applySafetyChecks_spec (d l t : ℕ) (rem : List ℕ) (dirs : List DirEntry) :
    ∃ newP : List DirEntry,
      applySafetyChecks d l t rem dirs = dirs ++ newP ∧
      (newP.map fun e ↦ e.2).Nodup ∧
      (∀ e ∈ newP, e.1 = (3, l) ∧ e.2 ∈ levelSlots d l ∧
        (∃ k ≤ e.2.2 - d / 2, (e.2.1, k) ∈ baseVTable (t + 1)) ∧
        ¬ ∃ e' ∈ dirs, e'.1.1 = 3 ∧ e'.2 = e.2) ∧
      (∀ j (hj : j < (levelSlots d l).length),
        rem[j]?.getD 1 = 0 →
        (∃ k ≤ (levelSlots d l)[j].2 - d / 2, ((levelSlots d l)[j].1, k) ∈ baseVTable (t + 1)) →
        (∃ e' ∈ dirs, e'.1.1 = 3 ∧ e'.2 = (levelSlots d l)[j]) ∨
        ((3, l), (levelSlots d l)[j]) ∈ newP) := by
  set newP := (List.range (levelSlots d l).length).flatMap fun j ↦
    let xq := (levelSlots d l)[j]?.getD ([], 0)
    if decide (rem[j]?.getD 1 = 0) && safetyPassV d t xq && !safetyAlready dirs xq
    then [((3, l), xq)] else []
  refine ⟨newP, rfl, ?_, ?_, ?_⟩
  · have hnd_slots := nodup_levelSlots d l
    have hsub : newP.Sublist ((levelSlots d l).map fun xq ↦ ((3, l), xq)) := by
      have hrange_eq : (levelSlots d l).map (fun xq ↦ ((3, l), xq)) =
          (List.range (levelSlots d l).length).flatMap fun j ↦
            [((3, l), (levelSlots d l)[j]?.getD ([], 0))] := by
        have hfm : ∀ L : List ℕ,
            (L.flatMap fun j ↦ [((3, l), (levelSlots d l)[j]?.getD ([], 0))]) =
            L.map fun j ↦ ((3, l), (levelSlots d l)[j]?.getD ([], 0)) := by
          intro L; induction L with | nil => rfl | cons a tl ih => simp [ih]
        rw [hfm]
        apply List.ext_getElem (by simp)
        intro i hi₁ _
        have hi : i < (levelSlots d l).length := by simpa using hi₁
        simp [List.getElem?_eq_getElem hi]
      rw [hrange_eq]
      have hflat : ∀ (L : List ℕ) (f g : ℕ → List DirEntry),
          (∀ j ∈ L, (f j).Sublist (g j)) → (L.flatMap f).Sublist (L.flatMap g) := by
        intro L f g hfg
        induction L with
        | nil => exact List.Sublist.slnil
        | cons a tl ih =>
          simp only [List.flatMap_cons]
          exact (hfg a List.mem_cons_self).append
            (ih fun j hj ↦ hfg j (List.mem_cons_of_mem _ hj))
      exact hflat _ _ _ fun j _ ↦ by dsimp only; split_ifs <;> simp
    have hmap_nd : (((levelSlots d l).map fun xq ↦ ((3, l), xq)).map fun e ↦ e.2).Nodup := by
      simpa [List.map_map] using hnd_slots
    exact hmap_nd.sublist (hsub.map fun e : DirEntry ↦ e.2)
  · intro e he
    simp only [newP, List.mem_flatMap, List.mem_range] at he
    obtain ⟨j, hj, hmem⟩ := he
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton] at hmem
      subst hmem
      simp only [List.getElem?_eq_getElem hj, Option.getD_some, Bool.and_eq_true,
        Bool.not_eq_true', safetyPassV, safetyAlready, foldr_or_bool_iff',
        decide_eq_true_eq] at hcond ⊢
      have hslot : (levelSlots d l)[j] ∈ levelSlots d l := List.getElem_mem hj
      obtain ⟨⟨_, ⟨p, hp, hp1, hp2⟩⟩, hnalr⟩ := hcond
      refine ⟨trivial, hslot, ⟨p.2, hp2, by rwa [← hp1]⟩, ?_⟩
      intro ⟨e', he', h3, heq⟩
      have htr : dirs.foldr (fun e acc ↦ decide (e.1.1 = 3 ∧ e.2 = (levelSlots d l)[j]) || acc)
          false = true := (foldr_or_bool_iff' _ _).mpr ⟨e', he', by simp [h3, heq]⟩
      rw [htr] at hnalr; cases hnalr
    · simp at hmem
  · intro j hj hrem ⟨k, hk, hmem⟩
    by_cases halr : ∃ e' ∈ dirs, e'.1.1 = 3 ∧ e'.2 = (levelSlots d l)[j]
    · exact Or.inl halr
    · refine Or.inr ?_
      simp only [newP, List.mem_flatMap, List.mem_range]
      refine ⟨j, hj, ?_⟩
      have hpass : safetyPassV d t (levelSlots d l)[j] = true := by
        rw [safetyPassV, foldr_or_bool_iff']
        exact ⟨((levelSlots d l)[j].1, k), hmem, by simp [hk]⟩
      have hna : safetyAlready dirs (levelSlots d l)[j] = false := by
        cases h : safetyAlready dirs (levelSlots d l)[j] with
        | false => rfl
        | true =>
          rw [safetyAlready, foldr_or_bool_iff'] at h
          obtain ⟨e', he', hcond⟩ := h
          simp only [decide_eq_true_eq] at hcond
          exact absurd ⟨e', he', hcond.1, hcond.2⟩ halr
      simp [List.getElem?_eq_getElem hj, hrem, hpass, hna]

/-- Every directive newly added by `applySafetyChecks d l t rem dirs` comes from an unlocked slot
`j < (levelSlots d l).length` with `rem[j]?.getD 1 = 0`. -/
theorem applySafetyChecks_mem_unlocked {d l t : ℕ} {rem : List ℕ} {dirs : List DirEntry}
    {e : DirEntry} (he : e ∈ applySafetyChecks d l t rem dirs) :
    e ∈ dirs ∨ (e.1 = (3, l) ∧ ∃ j < (levelSlots d l).length,
      (levelSlots d l)[j]? = some e.2 ∧ rem[j]?.getD 1 = 0) := by
  dsimp only [applySafetyChecks] at he
  rcases List.mem_append.mp he with h1 | h2
  · exact Or.inl h1
  · right
    simp only [List.mem_flatMap, List.mem_range] at h2
    obtain ⟨j, hj, hmem⟩ := h2
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton] at hmem
      subst hmem
      simp only [List.getElem?_eq_getElem hj, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq] at hcond
      exact ⟨rfl, j, hj, by simp [List.getElem?_eq_getElem hj], hcond.1.1⟩
    · simp at hmem

/-- `applySafetyChecks` is primitive recursive. -/
theorem primrec_applySafetyChecks :
    Primrec fun arg : ((ℕ × ℕ) × ℕ) × (List ℕ × List DirEntry) ↦
      applySafetyChecks arg.1.1.1 arg.1.1.2 arg.1.2 arg.2.1 arg.2.2 := by
  let A := ((ℕ × ℕ) × ℕ) × (List ℕ × List DirEntry)
  have hd : Primrec fun a : A ↦ a.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun a : A ↦ a.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec fun a : A ↦ a.1.2 := Primrec.snd.comp Primrec.fst
  have hrem : Primrec fun a : A ↦ a.2.1 := Primrec.fst.comp Primrec.snd
  have hdirs : Primrec fun a : A ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  have hslots : Primrec fun a : A ↦ levelSlots a.1.1.1 a.1.1.2 := primrec₂_levelSlots.comp hd hl
  have hxq : Primrec fun z : A × ℕ ↦ (levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (hslots.comp Primrec.fst) Primrec.snd)
      (Primrec.const ([], 0))
  have hzero : Primrec fun z : A × ℕ ↦ decide (z.1.2.1[z.2]?.getD 1 = 0) :=
    primrec_decide_of_pred (Primrec.eq.comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hrem.comp Primrec.fst) Primrec.snd)
        (Primrec.const 1))
      (Primrec.const 0))
  have hpassV : Primrec fun z : A × ℕ ↦
      safetyPassV z.1.1.1.1 z.1.1.2 ((levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)) :=
    primrec_safetyPassV.comp (Primrec.pair
      (Primrec.pair (hd.comp Primrec.fst) (ht.comp Primrec.fst)) hxq)
  have halr : Primrec fun z : A × ℕ ↦
      safetyAlready z.1.2.2 ((levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)) :=
    primrec₂_safetyAlready.comp (hdirs.comp Primrec.fst) hxq
  have hcond : PrimrecPred fun z : A × ℕ ↦
      (decide (z.1.2.1[z.2]?.getD 1 = 0) &&
        safetyPassV z.1.1.1.1 z.1.1.2 ((levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)) &&
        !safetyAlready z.1.2.2 ((levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0))) = true :=
    Primrec.eq.comp (Primrec.and.comp (Primrec.and.comp hzero hpassV) (Primrec.not.comp halr))
      (Primrec.const true)
  exact Primrec.list_append.comp hdirs
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hslots))
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.pair (Primrec.const 3) (hl.comp Primrec.fst)) hxq)
          (Primrec.const []))
        (Primrec.const [])))

/-- Bob's counter update upon observing a new `V`-string `y_new` at level `l` (with `k_new ≤ 2^n`):
updates any slot whose extension prefix matches `y_new` with a fresh suffix `s ∉ seenS[j]`. -/
noncomputable def applyBobEvent (d l : ℕ) (w y_new : List Bool) (rem : List ℕ) (bB : ℕ)
    (seenS : List (List (List Bool))) : List ℕ × ℕ × List (List (List Bool)) :=
  let slots := levelSlots d l
  let s := bitSnd y_new
  let rem' := (List.range slots.length).map fun j ↦
    let xq := slots[j]?.getD ([], 0)
    let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) w
    let cur := seenS[j]?.getD []
    if bitPair pfx s = y_new ∧ s ∉ cur then rem[j]?.getD 0 - 1 else rem[j]?.getD 0
  let seenS' := (List.range slots.length).map fun j ↦
    let xq := slots[j]?.getD ([], 0)
    let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) w
    let cur := seenS[j]?.getD []
    if bitPair pfx s = y_new ∧ s ∉ cur then cur ++ [s] else cur
  (rem', bB - vecCost rem rem', seenS')

/-- Exact specification of `applyBobEvent`: length preservation, componentwise update of `rem'`
and `seenS'`, `vecLe rem' rem`, `bB' = bB - vecCost rem rem'`, and cost bound `vecCost rem rem' ≤ 1`
(since distinct slots have distinct prefixes `bitPair3 x (natBits (q - d)) w`). -/
theorem applyBobEvent_spec {d l : ℕ} {w y_new : List Bool} {rem : List ℕ} {bB : ℕ}
    {seenS : List (List (List Bool))} (hlen : rem.length = (levelSlots d l).length) :
    let bob := applyBobEvent d l w y_new rem bB seenS
    bob.1.length = (levelSlots d l).length ∧
    bob.2.2.length = (levelSlots d l).length ∧
    vecLe bob.1 rem ∧
    bob.2.1 = bB - vecCost rem bob.1 ∧
    vecCost rem bob.1 ≤ 1 ∧
    (∀ j (hj : j < (levelSlots d l).length),
      let xq := (levelSlots d l)[j]
      let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) w
      let s := bitSnd y_new
      let cur := seenS[j]?.getD []
      bob.1[j]?.getD 0 = (if bitPair pfx s = y_new ∧ s ∉ cur
        then rem[j]?.getD 0 - 1 else rem[j]?.getD 0) ∧
      bob.2.2[j]?.getD [] = (if bitPair pfx s = y_new ∧ s ∉ cur
        then cur ++ [s] else cur)) := by
  have hlen1 : (applyBobEvent d l w y_new rem bB seenS).1.length = (levelSlots d l).length := by
    simp [applyBobEvent]
  have hlen2 : (applyBobEvent d l w y_new rem bB seenS).2.2.length = (levelSlots d l).length := by
    simp [applyBobEvent]
  have hcomp : ∀ j (hj : j < (levelSlots d l).length),
      let xq := (levelSlots d l)[j]
      let pfx := bitPair3 xq.1 (natBits (xq.2 - d)) w
      let s := bitSnd y_new
      let cur := seenS[j]?.getD []
      (applyBobEvent d l w y_new rem bB seenS).1[j]?.getD 0 =
        (if bitPair pfx s = y_new ∧ s ∉ cur then rem[j]?.getD 0 - 1 else rem[j]?.getD 0) ∧
      (applyBobEvent d l w y_new rem bB seenS).2.2[j]?.getD [] =
        (if bitPair pfx s = y_new ∧ s ∉ cur then cur ++ [s] else cur) := by
    intro j hj
    simp [applyBobEvent, hj]
  have hle : vecLe (applyBobEvent d l w y_new rem bB seenS).1 rem := by
    refine ⟨hlen1.trans hlen.symm, fun j ↦ ?_⟩
    by_cases hj : j < (levelSlots d l).length
    · rw [(hcomp j hj).1]; split_ifs <;> omega
    · have h1 : ¬ j < (applyBobEvent d l w y_new rem bB seenS).1.length := by omega
      have h2 : ¬ j < rem.length := by omega
      simp [List.getElem?_eq_none (not_lt.mp h1), List.getElem?_eq_none (not_lt.mp h2)]
  have hcost1 : vecCost rem (applyBobEvent d l w y_new rem bB seenS).1 ≤ 1 := by
    let pfxOf : ℕ → List Bool := fun j ↦
      let xq := (levelSlots d l)[j]?.getD ([], 0)
      bitPair3 xq.1 (natBits (xq.2 - d)) w
    have hinj : ∀ i j, i < (levelSlots d l).length → j < (levelSlots d l).length →
        bitPair (pfxOf i) (bitSnd y_new) = y_new →
        bitPair (pfxOf j) (bitSnd y_new) = y_new → i = j := by
      intro i j hi hj hpi hpj
      have hpair : bitPair (pfxOf i) (bitSnd y_new) = bitPair (pfxOf j) (bitSnd y_new) :=
        hpi.trans hpj.symm
      have hpfx_eq : pfxOf i = pfxOf j := by
        have := congrArg bitFst hpair
        simpa [bitFst_bitPair] using this
      dsimp only [pfxOf] at hpfx_eq
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
        Option.getD_some, bitPair3_eq, bitPair3_eq] at hpfx_eq
      have hx_eq : (levelSlots d l)[i].1 = (levelSlots d l)[j].1 := by
        simpa [bitFst_bitPair] using congrArg bitFst hpfx_eq
      have hmid_eq := congrArg bitSnd hpfx_eq
      simp only [bitSnd_bitPair] at hmid_eq
      have hq_bits : natBits ((levelSlots d l)[i].2 - d) = natBits ((levelSlots d l)[j].2 - d) := by
        simpa [bitFst_bitPair] using congrArg bitFst hmid_eq
      have hq_i : levelM d l + 1 ≤ (levelSlots d l)[i].2 :=
        (mem_levelSlots_iff.mp (List.getElem_mem hi)).2.1
      have hq_j : levelM d l + 1 ≤ (levelSlots d l)[j].2 :=
        (mem_levelSlots_iff.mp (List.getElem_mem hj)).2.1
      have hsub_eq : (levelSlots d l)[i].2 - d = (levelSlots d l)[j].2 - d := by
        have := congrArg bitsToNat hq_bits
        simpa [bitsToNat_natBits] using this
      have hq_eq : (levelSlots d l)[i].2 = (levelSlots d l)[j].2 := by
        rw [levelM_eq] at hq_i hq_j; omega
      have hslot_eq : (levelSlots d l)[i] = (levelSlots d l)[j] := Prod.ext hx_eq hq_eq
      have hnd := List.nodup_iff_injective_getElem.mp (nodup_levelSlots d l)
      exact congrArg Fin.val (@hnd ⟨i, hi⟩ ⟨j, hj⟩ hslot_eq)
    have hsum_le : ∀ n ≤ (levelSlots d l).length,
        ((List.range n).map fun j ↦
          rem[j]?.getD 0 - (applyBobEvent d l w y_new rem bB seenS).1[j]?.getD 0).sum ≤
        if ∃ j < n, bitPair (pfxOf j) (bitSnd y_new) = y_new then 1 else 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hnlt : n < (levelSlots d l).length := by omega
        have hstep := (hcomp n hnlt).1
        have hpfx_n : pfxOf n = bitPair3 (levelSlots d l)[n].1
            (natBits ((levelSlots d l)[n].2 - d)) w := by
          simp [pfxOf, List.getElem?_eq_getElem hnlt]
        have hih := ih (by omega)
        by_cases hhit : bitPair (pfxOf n) (bitSnd y_new) = y_new
        · have hno : ¬ ∃ j < n, bitPair (pfxOf j) (bitSnd y_new) = y_new := by
            rintro ⟨j, hj, hjp⟩
            have := hinj j n (by omega) hnlt hjp hhit
            omega
          simp only [hno, ↓reduceIte] at hih
          have hex : ∃ j < n + 1, bitPair (pfxOf j) (bitSnd y_new) = y_new := ⟨n, by omega, hhit⟩
          simp only [hex, ↓reduceIte]
          rw [hstep]; split_ifs <;> omega
        · have hterm : rem[n]?.getD 0 -
              (applyBobEvent d l w y_new rem bB seenS).1[n]?.getD 0 = 0 := by
            rw [hstep, ← hpfx_n]; simp [hhit]
          rw [hterm, add_zero]
          refine hih.trans ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; obtain ⟨j, hj, hjp⟩ := h1; exact h2 ⟨j, by omega, hjp⟩
          · omega
          · exact le_rfl
    have := hsum_le (levelSlots d l).length le_rfl
    rw [vecCost_eq, hlen]
    split_ifs at this <;> omega
  exact ⟨hlen1, hlen2, hle, rfl, hcost1, hcomp⟩

/-- `applyBobEvent` is primitive recursive. -/
theorem primrec_applyBobEvent :
    Primrec fun arg : ((ℕ × ℕ) × (List Bool × List Bool)) ×
        ((List ℕ × ℕ) × List (List (List Bool))) ↦
      applyBobEvent arg.1.1.1 arg.1.1.2 arg.1.2.1 arg.1.2.2 arg.2.1.1 arg.2.1.2 arg.2.2 := by
  let A := ((ℕ × ℕ) × (List Bool × List Bool)) × ((List ℕ × ℕ) × List (List (List Bool)))
  have hd : Primrec fun a : A ↦ a.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun a : A ↦ a.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hw : Primrec fun a : A ↦ a.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hy : Primrec fun a : A ↦ a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hrem : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hbB : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hss : Primrec fun a : A ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  have hslots : Primrec fun a : A ↦ levelSlots a.1.1.1 a.1.1.2 := primrec₂_levelSlots.comp hd hl
  have hrange : Primrec fun a : A ↦ List.range (levelSlots a.1.1.1 a.1.1.2).length :=
    Primrec.list_range.comp (Primrec.list_length.comp hslots)
  have hs : Primrec fun z : A × ℕ ↦ bitSnd z.1.1.2.2 := primrec_bitSnd.comp (hy.comp Primrec.fst)
  have hcur : Primrec fun z : A × ℕ ↦ z.1.2.2[z.2]?.getD [] :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (hss.comp Primrec.fst) Primrec.snd)
      (Primrec.const [])
  have hxq : Primrec fun z : A × ℕ ↦ (levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (hslots.comp Primrec.fst) Primrec.snd)
      (Primrec.const ([], 0))
  have hpfx : Primrec fun z : A × ℕ ↦
      let xq := (levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)
      bitPair3 xq.1 (natBits (xq.2 - z.1.1.1.1)) z.1.1.2.1 :=
    primrec_bitPair3.comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp hxq)
        (primrec_natBits.comp (Primrec.nat_sub.comp (Primrec.snd.comp hxq) (hd.comp Primrec.fst))))
      (hw.comp Primrec.fst))
  have hcond : PrimrecPred fun z : A × ℕ ↦
      let xq := (levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)
      bitPair (bitPair3 xq.1 (natBits (xq.2 - z.1.1.1.1)) z.1.1.2.1) (bitSnd z.1.1.2.2) =
        z.1.1.2.2 ∧ bitSnd z.1.1.2.2 ∉ z.1.2.2[z.2]?.getD [] :=
    PrimrecPred.and
      (Primrec.eq.comp (primrec₂_bitPair.comp hpfx hs) (hy.comp Primrec.fst))
      (PrimrecPred.not (primrecRel_list_mem.comp hs hcur))
  have hrj : Primrec fun z : A × ℕ ↦ z.1.2.1.1[z.2]?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (hrem.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)
  have hrem' : Primrec fun a : A ↦
      (applyBobEvent a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1.1 a.2.1.2 a.2.2).1 :=
    Primrec.list_map hrange (Primrec₂.mk <| Primrec.ite hcond (Primrec.pred.comp hrj) hrj)
  have hss' : Primrec fun a : A ↦
      (applyBobEvent a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1.1 a.2.1.2 a.2.2).2.2 :=
    Primrec.list_map hrange
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_append.comp hcur (Primrec.list_cons.comp hs (Primrec.const []))) hcur)
  have hcost : Primrec fun a : A ↦
      vecCost a.2.1.1 (applyBobEvent a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2.1.1 a.2.1.2 a.2.2).1 :=
    primrec₂_vecCost.comp hrem hrem'
  exact Primrec.pair hrem' (Primrec.pair (Primrec.nat_sub.comp hbB hcost) hss')

/-- Lookup an active game record for level `l`. -/
def lookupGame (games : List (ℕ × GameRecord)) (l : ℕ) : Option GameRecord :=
  games.foldr (fun kv acc ↦ if kv.1 = l then some kv.2 else acc) Option.none

/-- Insert or replace level `l`'s game record in `games`. -/
def updateGame (games : List (ℕ × GameRecord)) (l : ℕ) (gRec : GameRecord) :
    List (ℕ × GameRecord) :=
  (l, gRec) :: games.flatMap fun kv ↦ if kv.1 = l then [] else [kv]

/-- `lookupGame [] l = none`. -/
theorem lookupGame_nil (l : ℕ) : lookupGame [] l = Option.none := by rfl

/-- `lookupGame (updateGame games l gRec) l = some gRec`. -/
theorem lookupGame_updateGame_self (games : List (ℕ × GameRecord)) (l : ℕ) (gRec : GameRecord) :
    lookupGame (updateGame games l gRec) l = some gRec := by
  simp [lookupGame, updateGame]

/-- `lookupGame (updateGame games l gRec) l' = lookupGame games l'` when `l' ≠ l`. -/
theorem lookupGame_updateGame_of_ne (games : List (ℕ × GameRecord)) {l l' : ℕ} (hne : l' ≠ l)
    (gRec : GameRecord) :
    lookupGame (updateGame games l gRec) l' = lookupGame games l' := by
  have hneq : l ≠ l' := hne.symm
  simp only [lookupGame, updateGame, List.foldr_cons, hneq, ↓reduceIte]
  induction games with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.foldr_cons]
    by_cases h1 : hd.1 = l
    · simp [h1, hneq, ih]
    · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, List.foldr_cons]
      by_cases h2 : hd.1 = l' <;> simp [h2, ih]

private theorem primrec₂_lookupGame : Primrec₂ lookupGame := by
  let A := List (ℕ × GameRecord) × ℕ
  have hstep : Primrec₂ fun (a : A) (kvAcc : (ℕ × GameRecord) × Option GameRecord) ↦
      if kvAcc.1.1 = a.2 then some kvAcc.1.2 else kvAcc.2 :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.mk <| Primrec.list_foldr Primrec.fst (Primrec.const Option.none) hstep

private theorem primrec_updateGame :
    Primrec fun arg : (List (ℕ × GameRecord) × ℕ) × GameRecord ↦
      updateGame arg.1.1 arg.1.2 arg.2 :=
  Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec₂.mk <| Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const [])
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))

private noncomputable def aliceRespondSome (d l : ℕ) (w : List Bool) (remCur : List ℕ) (bA : ℕ)
    (seenS : List (List (List Bool))) (remNext : List ℕ) :
    List ℕ × ℕ × List (List (List Bool)) × List DirEntry :=
  if vecLeB remNext remCur && decide (vecCost remCur remNext ≤ bA) then
    let res := applyAliceFuel d l w remCur remNext seenS
    (remNext, bA - vecCost remCur remNext, res.1, res.2)
  else
    (remCur, bA, seenS, [])

private theorem primrec_aliceRespondSome :
    Primrec fun arg : (((ℕ × ℕ) × List Bool) × ((List ℕ × ℕ) × List (List (List Bool)))) ×
        List ℕ ↦
      aliceRespondSome arg.1.1.1.1 arg.1.1.1.2 arg.1.1.2 arg.1.2.1.1 arg.1.2.1.2 arg.1.2.2
        arg.2 := by
  let B := (((ℕ × ℕ) × List Bool) × ((List ℕ × ℕ) × List (List (List Bool)))) × List ℕ
  have hd : Primrec fun z : B ↦ z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hl : Primrec fun z : B ↦ z.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hw : Primrec fun z : B ↦ z.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hrem : Primrec fun z : B ↦ z.1.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hbA : Primrec fun z : B ↦ z.1.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hss : Primrec fun z : B ↦ z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hnext : Primrec fun z : B ↦ z.2 := Primrec.snd
  have hcost : Primrec fun z : B ↦ vecCost z.1.2.1.1 z.2 := primrec₂_vecCost.comp hrem hnext
  have hres : Primrec fun z : B ↦
      applyAliceFuel z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2.1.1 z.2 z.1.2.2 :=
    primrec_applyAliceFuel.comp (Primrec.pair
      (Primrec.pair (Primrec.pair hd hl) hw)
      (Primrec.pair (Primrec.pair hrem hnext) hss))
  have hcond : PrimrecPred fun z : B ↦
      (vecLeB z.2 z.1.2.1.1 && decide (vecCost z.1.2.1.1 z.2 ≤ z.1.2.1.2)) = true :=
    Primrec.eq.comp (Primrec.and.comp (primrec₂_vecLeB.comp hnext hrem)
      (primrec_decide_of_pred (Primrec.nat_le.comp hcost hbA))) (Primrec.const true)
  exact Primrec.ite hcond
    (Primrec.pair hnext (Primrec.pair (Primrec.nat_sub.comp hbA hcost)
      (Primrec.pair (Primrec.fst.comp hres) (Primrec.snd.comp hres))))
    (Primrec.pair hrem (Primrec.pair hbA (Primrec.pair hss (Primrec.const []))))

/-- Defensive Alice response step: if unsatisfied (`goalEval = false`) and `winningMove` yields a
legal budget-respecting move `remNext ≤ᵥ remCur`, executes it via `applyAliceFuel`. -/
noncomputable def aliceRespond (d l : ℕ) (gMeta : GameMeta) (rem₀ remCur : List ℕ) (bA bB : ℕ)
    (seenS : List (List (List Bool))) : List ℕ × ℕ × List (List (List Bool)) × List DirEntry :=
  let w := gMeta.1.1
  let target := gMeta.1.2
  let flip := gMeta.2.1
  let evalTbl := gMeta.2.2
  if goalEval target flip (evalFromTbl evalTbl (unlocked remCur)) = true then
    (remCur, bA, seenS, [])
  else
    match winningMove evalTbl target flip rem₀ remCur bA bB with
    | Option.none => (remCur, bA, seenS, [])
    | some remNext => aliceRespondSome d l w remCur bA seenS remNext

/-- Resource-accounting invariants guaranteed unconditionally by `aliceRespond` whenever
`remCur.length = (levelSlots d l).length`. -/
theorem aliceRespond_res_spec {d l : ℕ} {gMeta : GameMeta} {rem₀ remCur : List ℕ} {bA bB : ℕ}
    {seenS : List (List (List Bool))} (hlen : remCur.length = (levelSlots d l).length) :
    let r := aliceRespond d l gMeta rem₀ remCur bA bB seenS
    r.1.length = (levelSlots d l).length ∧
    r.2.1 ≤ bA ∧
    r.2.2.2.length + r.2.1 = bA ∧
    ∀ e ∈ r.2.2.2, e.1 = (2, l) ∧ e.2.2 = 2 ^ levelN l + d := by
  dsimp only [aliceRespond]
  split_ifs with hsat
  · exact ⟨hlen, le_rfl, by simp, fun _ h ↦ by cases h⟩
  · cases hwm : winningMove gMeta.2.2 gMeta.1.2 gMeta.2.1 rem₀ remCur bA bB with
    | none => exact ⟨hlen, le_rfl, by simp, fun _ h ↦ by cases h⟩
    | some remNext =>
      dsimp only [aliceRespondSome]
      split_ifs with hguard
      · simp only [Bool.and_eq_true, vecLeB_eq_true_iff, decide_eq_true_eq] at hguard
        have hspec := applyAliceFuel_spec (d := d) (l := l) (w := gMeta.1.1)
          (remOld := remCur) (remNew := remNext) (seenS := seenS) hlen
        refine ⟨hguard.1.1.trans hlen, Nat.sub_le _ _, by dsimp only; omega, hspec.2.2.2.1⟩
      · exact ⟨hlen, le_rfl, by simp, fun _ h ↦ by cases h⟩

/-- Unconditionally, every directive emitted by `aliceRespond` has tag `(2, l)` and complexity
length `2 ^ levelN l + d`. -/
theorem mem_aliceRespond_dirs {d l : ℕ} {gMeta : GameMeta} {rem₀ remCur : List ℕ} {bA bB : ℕ}
    {seenS : List (List (List Bool))} {e : DirEntry}
    (he : e ∈ (aliceRespond d l gMeta rem₀ remCur bA bB seenS).2.2.2) :
    e.1 = (2, l) ∧ e.2.2 = 2 ^ levelN l + d := by
  dsimp only [aliceRespond] at he
  split_ifs at he
  · cases he
  · cases hwm : winningMove gMeta.2.2 gMeta.1.2 gMeta.2.1 rem₀ remCur bA bB with
    | none => rw [hwm] at he; cases he
    | some remNext =>
      rw [hwm] at he
      dsimp only [aliceRespondSome] at he
      split_ifs at he
      · simp only [applyAliceFuel, List.mem_flatMap, List.mem_range, List.mem_map] at he
        obtain ⟨j, _, s, _, rfl⟩ := he
        exact ⟨rfl, rfl⟩
      · cases he

/-- Game-theoretic specification of `aliceRespond`: when `goalEval = true` it is a no-op; when
`goalEval = false` and `AliceWins` holds on `remCur ≤ᵥ rem₀`, it executes a legal winning move
`remNext ≤ᵥ remCur` via `applyAliceFuel`. -/
theorem aliceRespond_of_satisfied {d l : ℕ} {gMeta : GameMeta} {rem₀ remCur : List ℕ} {bA bB : ℕ}
    {seenS : List (List (List Bool))}
    (hsat : goalEval gMeta.1.2 gMeta.2.1 (evalFromTbl gMeta.2.2 (unlocked remCur)) = true) :
    aliceRespond d l gMeta rem₀ remCur bA bB seenS = (remCur, bA, seenS, []) := by
  simp [aliceRespond, hsat]

/-- When Alice is unsatisfied at a winning position `remCur ≤ᵥ rem₀`, `aliceRespond` finds and
executes a winning move `remNext` via `applyAliceFuel`, preserving `AliceWins` and making
`goalEval = true`. -/
theorem aliceRespond_of_unsatisfied_aliceWins {d l : ℕ} {gMeta : GameMeta} {rem₀ remCur : List ℕ}
    {bA bB : ℕ} {seenS : List (List (List Bool))}
    (hle : vecLe remCur rem₀)
    (hunsat : goalEval gMeta.1.2 gMeta.2.1 (evalFromTbl gMeta.2.2 (unlocked remCur)) = false)
    (hwin : AliceWins (evalFromTbl gMeta.2.2) gMeta.1.2 gMeta.2.1 remCur bA bB) :
    ∃ remNext : List ℕ,
      let res := applyAliceFuel d l gMeta.1.1 remCur remNext seenS
      aliceRespond d l gMeta rem₀ remCur bA bB seenS =
        (remNext, bA - vecCost remCur remNext, res.1, res.2) ∧
      vecLe remNext remCur ∧ 0 < vecCost remCur remNext ∧ vecCost remCur remNext ≤ bA ∧
      goalEval gMeta.1.2 gMeta.2.1 (evalFromTbl gMeta.2.2 (unlocked remNext)) = true ∧
      AliceWins (evalFromTbl gMeta.2.2) gMeta.1.2 gMeta.2.1
        remNext (bA - vecCost remCur remNext) bB := by
  obtain ⟨remNext, hwm, hle', hpos, hcost, hsat', hwin'⟩ := winningMove_spec hle hunsat hwin
  refine ⟨remNext, ?_, hle', hpos, hcost, hsat', hwin'⟩
  have hguard : (vecLeB remNext remCur && decide (vecCost remCur remNext ≤ bA)) = true := by
    simp [vecLeB_eq_true_iff.mpr hle', hcost]
  simp [aliceRespond, aliceRespondSome, hunsat, hwm, hguard]

private theorem primrec_aliceRespond :
    Primrec fun arg : ((ℕ × ℕ) × GameMeta) × ((List ℕ × List ℕ) ×
        ((ℕ × ℕ) × List (List (List Bool)))) ↦
      aliceRespond arg.1.1.1 arg.1.1.2 arg.1.2 arg.2.1.1 arg.2.1.2
        arg.2.2.1.1 arg.2.2.1.2 arg.2.2.2 := by
  let A := ((ℕ × ℕ) × GameMeta) × ((List ℕ × List ℕ) × ((ℕ × ℕ) × List (List (List Bool))))
  have hd : Primrec fun a : A ↦ a.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun a : A ↦ a.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hw : Primrec fun a : A ↦ a.1.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have htarg : Primrec fun a : A ↦ a.1.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hflip : Primrec fun a : A ↦ a.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have heval : Primrec fun a : A ↦ a.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hrem₀ : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hrem : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hbA : Primrec fun a : A ↦ a.2.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hbB : Primrec fun a : A ↦ a.2.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hss : Primrec fun a : A ↦ a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hnoop : Primrec fun a : A ↦ (a.2.1.2, a.2.2.1.1, a.2.2.2, ([] : List DirEntry)) :=
    Primrec.pair hrem (Primrec.pair hbA (Primrec.pair hss (Primrec.const [])))
  have hsat : PrimrecPred fun a : A ↦
      goalEval a.1.2.1.2 a.1.2.2.1 (evalFromTbl a.1.2.2.2 (unlocked a.2.1.2)) = true :=
    Primrec.eq.comp
      (primrec_goalEval.comp (Primrec.pair (Primrec.pair htarg hflip)
        (primrec₂_evalFromTbl.comp heval (primrec_unlocked.comp hrem))))
      (Primrec.const true)
  have hwm : Primrec fun a : A ↦
      winningMove a.1.2.2.2 a.1.2.1.2 a.1.2.2.1 a.2.1.1 a.2.1.2 a.2.2.1.1 a.2.2.1.2 :=
    primrec_winningMove.comp (Primrec.pair
      (Primrec.pair (Primrec.pair heval (Primrec.pair htarg hflip)) (Primrec.pair hrem₀ hrem))
      (Primrec.pair hbA hbB))
  have hsome : Primrec fun a : A ↦
      aliceRespondSome a.1.1.1 a.1.1.2 a.1.2.1.1 a.2.1.2 a.2.2.1.1 a.2.2.2
        ((winningMove a.1.2.2.2 a.1.2.1.2 a.1.2.2.1 a.2.1.1 a.2.1.2 a.2.2.1.1 a.2.2.1.2).getD []) :=
    primrec_aliceRespondSome.comp (Primrec.pair
      (Primrec.pair (Primrec.pair (Primrec.pair hd hl) hw)
        (Primrec.pair (Primrec.pair hrem hbA) hss))
      (Primrec.option_getD.comp hwm (Primrec.const [])))
  have hisSome : PrimrecPred fun a : A ↦
      (winningMove a.1.2.2.2 a.1.2.1.2 a.1.2.2.1 a.2.1.1 a.2.1.2 a.2.2.1.1 a.2.2.1.2).isSome =
        true :=
    Primrec.eq.comp (Primrec.option_isSome.comp hwm) (Primrec.const true)
  exact (Primrec.ite hsat hnoop (Primrec.ite hisSome hsome hnoop)).of_eq fun a ↦ by
    dsimp only [aliceRespond]
    by_cases h1 : goalEval a.1.2.1.2 a.1.2.2.1 (evalFromTbl a.1.2.2.2 (unlocked a.2.1.2)) = true
    · simp [h1]
    · simp only [h1]
      cases winningMove a.1.2.2.2 a.1.2.1.2 a.1.2.2.1 a.2.1.1 a.2.1.2 a.2.2.1.1 a.2.2.1.2 <;> simp

/-- Initial per-slot remaining costs `rem₀` computed during `resetLevelGame`. -/
noncomputable def initRemVec (d l t : ℕ) (dirs : List DirEntry)
    (seenS₀ : List (List (List Bool))) : List ℕ :=
  let slots := levelSlots d l
  (List.range slots.length).map fun j ↦
    let xq := slots[j]?.getD ([], 0)
    if initSimpleAt d t dirs xq.1 xq.2 = true then 0
    else algAStep (levelN l) t xq.1 (xq.2 - d) - (seenS₀[j]?.getD []).length

/-- Length and per-slot formula for `initRemVec`. -/
theorem initRemVec_spec (d l t : ℕ) (dirs : List DirEntry) (seenS₀ : List (List (List Bool))) :
    (initRemVec d l t dirs seenS₀).length = (levelSlots d l).length ∧
    ∀ j (hj : j < (levelSlots d l).length),
      (initRemVec d l t dirs seenS₀)[j]?.getD 0 =
        let xq := (levelSlots d l)[j]
        if initSimpleAt d t dirs xq.1 xq.2 = true then 0
        else algAStep (levelN l) t xq.1 (xq.2 - d) - (seenS₀[j]?.getD []).length := by
  refine ⟨by simp [initRemVec], fun j hj ↦ ?_⟩
  simp [initRemVec, hj]

private theorem primrec_initRemVec :
    Primrec fun arg : ((ℕ × ℕ) × (ℕ × List DirEntry)) × List (List (List Bool)) ↦
      initRemVec arg.1.1.1 arg.1.1.2 arg.1.2.1 arg.1.2.2 arg.2 := by
  let A := ((ℕ × ℕ) × (ℕ × List DirEntry)) × List (List (List Bool))
  have hd : Primrec fun a : A ↦ a.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun a : A ↦ a.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec fun a : A ↦ a.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hdirs : Primrec fun a : A ↦ a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hss : Primrec fun a : A ↦ a.2 := Primrec.snd
  have hslots : Primrec fun a : A ↦ levelSlots a.1.1.1 a.1.1.2 := primrec₂_levelSlots.comp hd hl
  have hxq : Primrec fun z : A × ℕ ↦ (levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (hslots.comp Primrec.fst) Primrec.snd)
      (Primrec.const ([], 0))
  have hcond : PrimrecPred fun z : A × ℕ ↦
      initSimpleAt z.1.1.1.1 z.1.1.2.1 z.1.1.2.2
        ((levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)).1
        ((levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)).2 = true :=
    Primrec.eq.comp
      (primrec_initSimpleAt.comp (Primrec.pair
        (Primrec.pair (Primrec.pair (hd.comp Primrec.fst) (ht.comp Primrec.fst))
          (hdirs.comp Primrec.fst))
        hxq))
      (Primrec.const true)
  have hB : Primrec fun z : A × ℕ ↦
      algAStep (levelN z.1.1.1.2) z.1.1.2.1
        ((levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)).1
        (((levelSlots z.1.1.1.1 z.1.1.1.2)[z.2]?.getD ([], 0)).2 - z.1.1.1.1) :=
    primrec_algAStep.comp (Primrec.pair
      (Primrec.pair (primrec_levelN.comp (hl.comp Primrec.fst)) (ht.comp Primrec.fst))
      (Primrec.pair (Primrec.fst.comp hxq)
        (Primrec.nat_sub.comp (Primrec.snd.comp hxq) (hd.comp Primrec.fst))))
  have hslen : Primrec fun z : A × ℕ ↦ (z.1.2[z.2]?.getD []).length :=
    Primrec.list_length.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (hss.comp Primrec.fst) Primrec.snd) (Primrec.const []))
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hslots))
    (Primrec₂.mk <| Primrec.ite hcond (Primrec.const 0) (Primrec.nat_sub.comp hB hslen))

/-- Initialize (reset) level `l`'s local game at step `t` upon new candidate `(y_new, k_new)`. -/
noncomputable def resetLevelGame (d t l : ℕ) (y_new : List Bool) (k_new : ℕ)
    (st : FighterState) : FighterState :=
  let w := bitPair y_new (natBits k_new)
  let m := levelM d l
  let R := levelR l
  let slots := levelSlots d l
  let evalTbl := buildGameEvalTbl d l t st.2
  let target := (initSimpleMList d l t st.2).length
  let seenS₀ := slots.map fun xq ↦ initSeenSForSlot d l t st.2 w xq
  let rem₀ := initRemVec d l t st.2 seenS₀
  let aliceWinsInit := decideWins evalTbl target false rem₀ R R
  let flip := !aliceWinsInit
  let dirs₁ := if aliceWinsInit then st.2 else st.2 ++ [((1, l), (pickDummy d l t st.2, m))]
  let gMeta : GameMeta := ((w, target), (flip, evalTbl))
  let resp := aliceRespond d l gMeta rem₀ rem₀ R R seenS₀
  let dirs₂ := dirs₁ ++ resp.2.2.2
  let dirs₃ := applySafetyChecks d l t resp.1 dirs₂
  let gRec : GameRecord := (gMeta, ((rem₀, resp.1), ((resp.2.1, R), resp.2.2.1)))
  (updateGame st.1 l gRec, dirs₃)

/-- Step characterization of `resetLevelGame`. -/
theorem resetLevelGame_eq (d t l : ℕ) (y_new : List Bool) (k_new : ℕ) (st : FighterState) :
    resetLevelGame d t l y_new k_new st =
      let w := bitPair y_new (natBits k_new)
      let evalTbl := buildGameEvalTbl d l t st.2
      let target := (initSimpleMList d l t st.2).length
      let seenS₀ := (levelSlots d l).map fun xq ↦ initSeenSForSlot d l t st.2 w xq
      let rem₀ := initRemVec d l t st.2 seenS₀
      let aliceWinsInit := decideWins evalTbl target false rem₀ (levelR l) (levelR l)
      let dirs₁ := if aliceWinsInit then st.2
        else st.2 ++ [((1, l), (pickDummy d l t st.2, levelM d l))]
      let gMeta : GameMeta := ((w, target), (!aliceWinsInit, evalTbl))
      let resp := aliceRespond d l gMeta rem₀ rem₀ (levelR l) (levelR l) seenS₀
      let dirs₃ := applySafetyChecks d l t resp.1 (dirs₁ ++ resp.2.2.2)
      let gRec : GameRecord := (gMeta, ((rem₀, resp.1), ((resp.2.1, levelR l), resp.2.2.1)))
      (updateGame st.1 l gRec, dirs₃) := by
  rfl

/-- Update an active level `l` upon a non-candidate `V`-event `(y_new, k_new)`
(`n < k_new ≤ 2^n`). -/
noncomputable def updateLevelGame (d t l : ℕ) (y_new : List Bool) (st : FighterState) :
    FighterState :=
  match lookupGame st.1 l with
  | Option.none => st
  | some gRec =>
    let gMeta := gRec.1
    let rem₀ := gRec.2.1.1
    let rem := gRec.2.1.2
    let bA := gRec.2.2.1.1
    let bB := gRec.2.2.1.2
    let seenS := gRec.2.2.2
    let bob := applyBobEvent d l gMeta.1.1 y_new rem bB seenS
    let resp := aliceRespond d l gMeta rem₀ bob.1 bA bob.2.1 bob.2.2
    let dirs₁ := st.2 ++ resp.2.2.2
    let dirs₂ := applySafetyChecks d l t resp.1 dirs₁
    let gRec' : GameRecord := (gMeta, ((rem₀, resp.1), ((resp.2.1, bob.2.1), resp.2.2.1)))
    (updateGame st.1 l gRec', dirs₂)

/-- `updateLevelGame` is a no-op when level `l` has no active game record. -/
theorem updateLevelGame_of_none {d t l : ℕ} {y_new : List Bool} {st : FighterState}
    (h : lookupGame st.1 l = Option.none) :
    updateLevelGame d t l y_new st = st := by
  simp [updateLevelGame, h]

/-- Step characterization of `updateLevelGame` when level `l` has active record `gRec`. -/
theorem updateLevelGame_of_some {d t l : ℕ} {y_new : List Bool} {st : FighterState}
    {gRec : GameRecord} (h : lookupGame st.1 l = some gRec) :
    updateLevelGame d t l y_new st =
      let gMeta := gRec.1
      let bob := applyBobEvent d l gMeta.1.1 y_new gRec.2.1.2 gRec.2.2.1.2 gRec.2.2.2
      let resp := aliceRespond d l gMeta gRec.2.1.1 bob.1 gRec.2.2.1.1 bob.2.1 bob.2.2
      let dirs₂ := applySafetyChecks d l t resp.1 (st.2 ++ resp.2.2.2)
      let gRec' : GameRecord :=
        (gMeta, ((gRec.2.1.1, resp.1), ((resp.2.1, bob.2.1), resp.2.2.1)))
      (updateGame st.1 l gRec', dirs₂) := by
  simp [updateLevelGame, h]

/-- Process one level `l` at step `t` for event `(y_new, k_new)`. -/
noncomputable def processLevelStep (d t l : ℕ) (y_new : List Bool) (k_new : ℕ)
    (st : FighterState) : FighterState :=
  if levelEligible d l = false then st
  else if k_new ≤ levelN l then resetLevelGame d t l y_new k_new st
  else if k_new ≤ 2 ^ levelN l then updateLevelGame d t l y_new st
  else st

/-- `processLevelStep` leaves `st` unchanged when `levelEligible d l = false`. -/
theorem processLevelStep_of_not_eligible {d t l : ℕ} {y_new : List Bool} {k_new : ℕ}
    {st : FighterState} (h : levelEligible d l = false) :
    processLevelStep d t l y_new k_new st = st := by
  simp [processLevelStep, h]

/-- `processLevelStep` resets level `l` when eligible and `k_new ≤ levelN l`. -/
theorem processLevelStep_of_le_levelN {d t l : ℕ} {y_new : List Bool} {k_new : ℕ}
    {st : FighterState} (hel : levelEligible d l = true) (hk : k_new ≤ levelN l) :
    processLevelStep d t l y_new k_new st = resetLevelGame d t l y_new k_new st := by
  simp [processLevelStep, hel, hk]

/-- `processLevelStep` updates level `l` when eligible and `levelN l < k_new ≤ 2 ^ levelN l`. -/
theorem processLevelStep_of_gt_le_two_pow {d t l : ℕ} {y_new : List Bool} {k_new : ℕ}
    {st : FighterState} (hel : levelEligible d l = true) (hgt : levelN l < k_new)
    (hle : k_new ≤ 2 ^ levelN l) :
    processLevelStep d t l y_new k_new st = updateLevelGame d t l y_new st := by
  simp [processLevelStep, hel, Nat.not_le.mpr hgt, hle]

/-- `processLevelStep` leaves `st` unchanged when `2 ^ levelN l < k_new`. -/
theorem processLevelStep_of_gt_two_pow {d t l : ℕ} {y_new : List Bool} {k_new : ℕ}
    {st : FighterState} (hgt : 2 ^ levelN l < k_new) :
    processLevelStep d t l y_new k_new st = st := by
  have h1 : ¬ k_new ≤ levelN l := by have := Nat.lt_two_pow_self (n := levelN l); omega
  have h2 : ¬ k_new ≤ 2 ^ levelN l := Nat.not_le.mpr hgt
  unfold processLevelStep
  split_ifs <;> simp_all

/-- One step of Algorithm `F` (`arXiv:2605.16261`, §3.1): reads `baseVTableNew t` and processes
all levels `0 ≤ l ≤ t` in increasing order. -/
noncomputable def fighterStep (d t : ℕ) (st : FighterState) : FighterState :=
  match baseVTableNew t with
  | Option.none => st
  | some yk =>
    (List.range (t + 1)).foldl (fun acc l ↦ processLevelStep d t l yk.1 yk.2 acc) st

/-- `fighterStep` is a no-op when `baseVTableNew t = none`. -/
theorem fighterStep_of_none {d t : ℕ} {st : FighterState} (h : baseVTableNew t = Option.none) :
    fighterStep d t st = st := by
  simp [fighterStep, h]

/-- `fighterStep` folds `processLevelStep` across `List.range (t + 1)` when `baseVTableNew t =
some (y, k)`. -/
theorem fighterStep_of_some {d t : ℕ} {st : FighterState} {y : List Bool} {k : ℕ}
    (h : baseVTableNew t = some (y, k)) :
    fighterStep d t st =
      (List.range (t + 1)).foldl (fun acc l ↦ processLevelStep d t l y k acc) st := by
  simp [fighterStep, h]

/-- State of Algorithm `F` after `t` steps (`baseVTable t` processed). -/
noncomputable def fighterState (d : ℕ) : ℕ → FighterState
  | 0 => ([], [])
  | t + 1 => fighterStep d t (fighterState d t)

/-- Initial state of Algorithm `F` is `([], [])`. -/
theorem fighterState_zero (d : ℕ) : fighterState d 0 = ([], []) := by rfl

/-- Recursive step equation for `fighterState`. -/
theorem fighterState_succ (d t : ℕ) :
    fighterState d (t + 1) = fighterStep d t (fighterState d t) := by rfl

/-- Directive log emitted by Algorithm `F` up to step `t`. -/
@[expose] noncomputable def fighterDirs (d t : ℕ) : List DirEntry :=
  (fighterState d t).2

/-- Equation lemma for `fighterDirs`. -/
theorem fighterDirs_eq (d t : ℕ) : fighterDirs d t = (fighterState d t).2 := by rfl

private theorem primrec_resetLevelGame :
    Primrec fun arg : ((ℕ × ℕ) × ℕ) × ((List Bool × ℕ) × FighterState) ↦
      resetLevelGame arg.1.1.1 arg.1.1.2 arg.1.2 arg.2.1.1 arg.2.1.2 arg.2.2 := by
  let A := ((ℕ × ℕ) × ℕ) × ((List Bool × ℕ) × FighterState)
  have hd : Primrec fun a : A ↦ a.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec fun a : A ↦ a.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun a : A ↦ a.1.2 := Primrec.snd.comp Primrec.fst
  have hy : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hst : Primrec fun a : A ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  have hgames : Primrec fun a : A ↦ a.2.2.1 := Primrec.fst.comp hst
  have hdirs : Primrec fun a : A ↦ a.2.2.2 := Primrec.snd.comp hst
  have hw : Primrec fun a : A ↦ bitPair a.2.1.1 (natBits a.2.1.2) :=
    primrec₂_bitPair.comp hy (primrec_natBits.comp hk)
  have hm : Primrec fun a : A ↦ levelM a.1.1.1 a.1.2 := primrec₂_levelM.comp hd hl
  have hR : Primrec fun a : A ↦ levelR a.1.2 := primrec_levelR.comp hl
  have hslots : Primrec fun a : A ↦ levelSlots a.1.1.1 a.1.2 := primrec₂_levelSlots.comp hd hl
  have hevalTbl : Primrec fun a : A ↦ buildGameEvalTbl a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 :=
    primrec_buildGameEvalTbl.comp (Primrec.pair (Primrec.pair hd hl) (Primrec.pair ht hdirs))
  have htarg : Primrec fun a : A ↦ (initSimpleMList a.1.1.1 a.1.2 a.1.1.2 a.2.2.2).length :=
    Primrec.list_length.comp
      (primrec_initSimpleMList.comp (Primrec.pair (Primrec.pair hd hl) (Primrec.pair ht hdirs)))
  have hseenS₀ : Primrec fun a : A ↦
      (levelSlots a.1.1.1 a.1.2).map fun xq ↦
        initSeenSForSlot a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 (bitPair a.2.1.1 (natBits a.2.1.2)) xq :=
    Primrec.list_map hslots (Primrec₂.mk <| primrec_initSeenSForSlot.comp
      (Primrec.pair
        (Primrec.pair (Primrec.pair (hd.comp Primrec.fst) (hl.comp Primrec.fst))
          (Primrec.pair (ht.comp Primrec.fst) (hdirs.comp Primrec.fst)))
        (Primrec.pair (hw.comp Primrec.fst) Primrec.snd)))
  have hrem₀ : Primrec fun a : A ↦
      initRemVec a.1.1.1 a.1.2 a.1.1.2 a.2.2.2
        ((levelSlots a.1.1.1 a.1.2).map fun xq ↦
          initSeenSForSlot a.1.1.1 a.1.2 a.1.1.2 a.2.2.2
            (bitPair a.2.1.1 (natBits a.2.1.2)) xq) :=
    primrec_initRemVec.comp (Primrec.pair
      (Primrec.pair (Primrec.pair hd hl) (Primrec.pair ht hdirs)) hseenS₀)
  let getAlice : A → Bool := fun a ↦
    let seenS₀ := (levelSlots a.1.1.1 a.1.2).map fun xq ↦
      initSeenSForSlot a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 (bitPair a.2.1.1 (natBits a.2.1.2)) xq
    decideWins (buildGameEvalTbl a.1.1.1 a.1.2 a.1.1.2 a.2.2.2)
      (initSimpleMList a.1.1.1 a.1.2 a.1.1.2 a.2.2.2).length false
      (initRemVec a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 seenS₀) (levelR a.1.2) (levelR a.1.2)
  have halice : Primrec getAlice :=
    primrec_decideWins.comp (Primrec.pair
      (Primrec.pair (Primrec.pair hevalTbl (Primrec.pair htarg (Primrec.const false))) hrem₀)
      (Primrec.pair hR hR))
  have hflip : Primrec fun a : A ↦ !getAlice a := Primrec.not.comp halice
  have hpick : Primrec fun a : A ↦ pickDummy a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 :=
    primrec_pickDummy.comp (Primrec.pair (Primrec.pair hd hl) (Primrec.pair ht hdirs))
  have hdirs₁ : Primrec fun a : A ↦
      if getAlice a then a.2.2.2
      else a.2.2.2 ++
        [((1, a.1.2), (pickDummy a.1.1.1 a.1.2 a.1.1.2 a.2.2.2, levelM a.1.1.1 a.1.2))] :=
    Primrec.ite (Primrec.eq.comp halice (Primrec.const true)) hdirs
      (Primrec.list_append.comp hdirs
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.pair (Primrec.const 1) hl) (Primrec.pair hpick hm))
          (Primrec.const [])))
  let getMeta : A → GameMeta := fun a ↦
    ((bitPair a.2.1.1 (natBits a.2.1.2), (initSimpleMList a.1.1.1 a.1.2 a.1.1.2 a.2.2.2).length),
      (!getAlice a, buildGameEvalTbl a.1.1.1 a.1.2 a.1.1.2 a.2.2.2))
  have hmeta : Primrec getMeta :=
    Primrec.pair (Primrec.pair hw htarg) (Primrec.pair hflip hevalTbl)
  let getResp : A → List ℕ × ℕ × List (List (List Bool)) × List DirEntry := fun a ↦
    let seenS₀ := (levelSlots a.1.1.1 a.1.2).map fun xq ↦
      initSeenSForSlot a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 (bitPair a.2.1.1 (natBits a.2.1.2)) xq
    let rem₀ := initRemVec a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 seenS₀
    aliceRespond a.1.1.1 a.1.2 (getMeta a) rem₀ rem₀ (levelR a.1.2) (levelR a.1.2) seenS₀
  have hresp : Primrec getResp :=
    primrec_aliceRespond.comp (Primrec.pair
      (Primrec.pair (Primrec.pair hd hl) hmeta)
      (Primrec.pair (Primrec.pair hrem₀ hrem₀) (Primrec.pair (Primrec.pair hR hR) hseenS₀)))
  have hdirs₃ : Primrec fun a : A ↦
      applySafetyChecks a.1.1.1 a.1.2 a.1.1.2 (getResp a).1
        ((if getAlice a then a.2.2.2 else a.2.2.2 ++
          [((1, a.1.2), (pickDummy a.1.1.1 a.1.2 a.1.1.2 a.2.2.2, levelM a.1.1.1 a.1.2))]) ++
          (getResp a).2.2.2) :=
    primrec_applySafetyChecks.comp (Primrec.pair
      (Primrec.pair (Primrec.pair hd hl) ht)
      (Primrec.pair (Primrec.fst.comp hresp)
        (Primrec.list_append.comp hdirs₁
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hresp))))))
  have hrec : Primrec fun a : A ↦
      let seenS₀ := (levelSlots a.1.1.1 a.1.2).map fun xq ↦
        initSeenSForSlot a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 (bitPair a.2.1.1 (natBits a.2.1.2)) xq
      let rem₀ := initRemVec a.1.1.1 a.1.2 a.1.1.2 a.2.2.2 seenS₀
      ((getMeta a, ((rem₀, (getResp a).1), (((getResp a).2.1, levelR a.1.2), (getResp a).2.2.1))) :
        GameRecord) :=
    Primrec.pair hmeta (Primrec.pair (Primrec.pair hrem₀ (Primrec.fst.comp hresp))
      (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hresp)) hR)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hresp)))))
  exact (Primrec.pair (primrec_updateGame.comp (Primrec.pair (Primrec.pair hgames hl) hrec))
    hdirs₃).of_eq fun _ ↦ rfl

private noncomputable def updateLevelGameSome (d t l : ℕ) (y_new : List Bool)
    (st : FighterState) (gRec : GameRecord) : FighterState :=
  let gMeta := gRec.1
  let bob := applyBobEvent d l gMeta.1.1 y_new gRec.2.1.2 gRec.2.2.1.2 gRec.2.2.2
  let resp := aliceRespond d l gMeta gRec.2.1.1 bob.1 gRec.2.2.1.1 bob.2.1 bob.2.2
  let dirs₂ := applySafetyChecks d l t resp.1 (st.2 ++ resp.2.2.2)
  let gRec' : GameRecord := (gMeta, ((gRec.2.1.1, resp.1), ((resp.2.1, bob.2.1), resp.2.2.1)))
  (updateGame st.1 l gRec', dirs₂)

private theorem primrec_updateLevelGameSome :
    Primrec fun z : (((ℕ × ℕ) × ℕ) × (List Bool × FighterState)) × GameRecord ↦
      updateLevelGameSome z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2.1 z.1.2.2 z.2 := by
  let Z := (((ℕ × ℕ) × ℕ) × (List Bool × FighterState)) × GameRecord
  have hd : Primrec fun z : Z ↦ z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ht : Primrec fun z : Z ↦ z.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hl : Primrec fun z : Z ↦ z.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hy : Primrec fun z : Z ↦ z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hst : Primrec fun z : Z ↦ z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hmeta : Primrec fun z : Z ↦ z.2.1 := Primrec.fst.comp Primrec.snd
  have hrem₀ : Primrec fun z : Z ↦ z.2.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hrem : Primrec fun z : Z ↦ z.2.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hbA : Primrec fun z : Z ↦ z.2.2.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hbB : Primrec fun z : Z ↦ z.2.2.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hss : Primrec fun z : Z ↦ z.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let getBob : Z → List ℕ × ℕ × List (List (List Bool)) := fun z ↦
    applyBobEvent z.1.1.1.1 z.1.1.2 z.2.1.1.1 z.1.2.1 z.2.2.1.2 z.2.2.2.1.2 z.2.2.2.2
  have hbob : Primrec getBob :=
    primrec_applyBobEvent.comp (Primrec.pair
      (Primrec.pair (Primrec.pair hd hl)
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp hmeta)) hy))
      (Primrec.pair (Primrec.pair hrem hbB) hss))
  let getResp : Z → List ℕ × ℕ × List (List (List Bool)) × List DirEntry := fun z ↦
    aliceRespond z.1.1.1.1 z.1.1.2 z.2.1 z.2.2.1.1 (getBob z).1 z.2.2.2.1.1
      (getBob z).2.1 (getBob z).2.2
  have hresp : Primrec getResp :=
    primrec_aliceRespond.comp (Primrec.pair
      (Primrec.pair (Primrec.pair hd hl) hmeta)
      (Primrec.pair (Primrec.pair hrem₀ (Primrec.fst.comp hbob))
        (Primrec.pair (Primrec.pair hbA (Primrec.fst.comp (Primrec.snd.comp hbob)))
          (Primrec.snd.comp (Primrec.snd.comp hbob)))))
  have hdirs₂ : Primrec fun z : Z ↦
      applySafetyChecks z.1.1.1.1 z.1.1.2 z.1.1.1.2 (getResp z).1
        (z.1.2.2.2 ++ (getResp z).2.2.2) :=
    primrec_applySafetyChecks.comp (Primrec.pair
      (Primrec.pair (Primrec.pair hd hl) ht)
      (Primrec.pair (Primrec.fst.comp hresp)
        (Primrec.list_append.comp (Primrec.snd.comp hst)
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hresp))))))
  have hrec' : Primrec fun z : Z ↦
      ((z.2.1, ((z.2.2.1.1, (getResp z).1),
        (((getResp z).2.1, (getBob z).2.1), (getResp z).2.2.1))) : GameRecord) :=
    Primrec.pair hmeta (Primrec.pair (Primrec.pair hrem₀ (Primrec.fst.comp hresp))
      (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hresp))
          (Primrec.fst.comp (Primrec.snd.comp hbob)))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hresp)))))
  exact (Primrec.pair
    (primrec_updateGame.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp hst) hl) hrec'))
    hdirs₂).of_eq fun _ ↦ rfl

private theorem primrec_updateLevelGame :
    Primrec fun arg : ((ℕ × ℕ) × ℕ) × (List Bool × FighterState) ↦
      updateLevelGame arg.1.1.1 arg.1.1.2 arg.1.2 arg.2.1 arg.2.2 := by
  let A := ((ℕ × ℕ) × ℕ) × (List Bool × FighterState)
  let defRec : GameRecord := ((([], 0), (false, [])), (([], []), ((0, 0), [])))
  have hlu : Primrec fun a : A ↦ lookupGame a.2.2.1 a.1.2 :=
    primrec₂_lookupGame.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  have hisSome : PrimrecPred fun a : A ↦ (lookupGame a.2.2.1 a.1.2).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp hlu) (Primrec.const true)
  have hsome : Primrec fun a : A ↦
      updateLevelGameSome a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2
        ((lookupGame a.2.2.1 a.1.2).getD defRec) :=
    primrec_updateLevelGameSome.comp (Primrec.pair Primrec.id
      (Primrec.option_getD.comp hlu (Primrec.const defRec)))
  exact (Primrec.ite hisSome hsome (Primrec.snd.comp Primrec.snd)).of_eq fun a ↦ by
    dsimp only [updateLevelGame]
    cases lookupGame a.2.2.1 a.1.2 <;> simp [updateLevelGameSome]

private theorem primrec_processLevelStep :
    Primrec fun arg : ((ℕ × ℕ) × ℕ) × ((List Bool × ℕ) × FighterState) ↦
      processLevelStep arg.1.1.1 arg.1.1.2 arg.1.2 arg.2.1.1 arg.2.1.2 arg.2.2 := by
  let A := ((ℕ × ℕ) × ℕ) × ((List Bool × ℕ) × FighterState)
  have hd : Primrec fun a : A ↦ a.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec fun a : A ↦ a.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun a : A ↦ a.1.2 := Primrec.snd.comp Primrec.fst
  have hy : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hst : Primrec fun a : A ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.ite
    (Primrec.eq.comp (primrec₂_levelEligible.comp hd hl) (Primrec.const false))
    hst
    (Primrec.ite (Primrec.nat_le.comp hk (primrec_levelN.comp hl))
      primrec_resetLevelGame
      (Primrec.ite (Primrec.nat_le.comp hk (primrec_two_pow.comp (primrec_levelN.comp hl)))
        (primrec_updateLevelGame.comp (Primrec.pair
          (Primrec.pair (Primrec.pair hd ht) hl) (Primrec.pair hy hst)))
        hst))

private theorem primrec_fighterStep_inner :
    Primrec fun z : (((ℕ × ℕ) × FighterState) × (List Bool × ℕ)) × (ℕ × FighterState) ↦
      processLevelStep z.1.1.1.1 z.1.1.1.2 z.2.1 z.1.2.1 z.1.2.2 z.2.2 :=
  primrec_processLevelStep.comp (Primrec.pair
    (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd))
    (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

private theorem primrec_fighterFold :
    Primrec fun p : ((ℕ × ℕ) × FighterState) × (List Bool × ℕ) ↦
      (List.range (p.1.1.2 + 1)).foldl
        (fun acc l ↦ processLevelStep p.1.1.1 p.1.1.2 l p.2.1 p.2.2 acc) p.1.2 := by
  let P := ((ℕ × ℕ) × FighterState) × (List Bool × ℕ)
  have hinit : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hstep : Primrec₂ fun (p : P) (lSt : ℕ × FighterState) ↦
      processLevelStep p.1.1.1 p.1.1.2 lSt.1 p.2.1 p.2.2 lSt.2 :=
    Primrec₂.mk primrec_fighterStep_inner
  have hrec : Primrec₂ fun (p : P) (K : ℕ) ↦
      (List.range K).foldl
        (fun acc l ↦ processLevelStep p.1.1.1 p.1.1.2 l p.2.1 p.2.2 acc) p.1.2 :=
    (Primrec.nat_rec hinit hstep).of_eq fun p K ↦ by
      induction K with
      | zero => rfl
      | succ K ih =>
        change processLevelStep p.1.1.1 p.1.1.2 K p.2.1 p.2.2 _ = _
        rw [ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact hrec.comp Primrec.id
    (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))

private theorem primrec_fighterStep :
    Primrec fun arg : (ℕ × ℕ) × FighterState ↦ fighterStep arg.1.1 arg.1.2 arg.2 := by
  let A := (ℕ × ℕ) × FighterState
  have hnew : Primrec fun a : A ↦ baseVTableNew a.1.2 :=
    primrec_baseVTableNew.comp (Primrec.snd.comp Primrec.fst)
  have hisSome : PrimrecPred fun a : A ↦ (baseVTableNew a.1.2).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp hnew) (Primrec.const true)
  have hsome : Primrec fun a : A ↦
      let yk := (baseVTableNew a.1.2).getD ([], 0)
      (List.range (a.1.2 + 1)).foldl
        (fun acc l ↦ processLevelStep a.1.1 a.1.2 l yk.1 yk.2 acc) a.2 :=
    primrec_fighterFold.comp
      (Primrec.pair Primrec.id (Primrec.option_getD.comp hnew (Primrec.const ([], 0))))
  exact (Primrec.ite hisSome hsome Primrec.snd).of_eq fun a ↦ by
    dsimp only [fighterStep]
    cases baseVTableNew a.1.2 with
    | none => simp
    | some yk => simp

/-- `fighterState` is primitive recursive in `(d, t)`. -/
theorem primrec₂_fighterState : Primrec₂ fighterState := by
  have hstep : Primrec₂ fun (d : ℕ) (tSt : ℕ × FighterState) ↦ fighterStep d tSt.1 tSt.2 :=
    Primrec₂.mk <| primrec_fighterStep.comp (Primrec.pair
      (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk <| ((Primrec.nat_rec (Primrec.const (([], []) : FighterState)) hstep).comp
    Primrec.fst Primrec.snd).of_eq fun dt ↦ by
    rcases dt with ⟨d, t⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      change fighterStep d t _ = fighterState d (t + 1)
      rw [ih, fighterState_succ]

/-- `fighterDirs` is primitive recursive in `(d, t)`. -/
theorem primrec₂_fighterDirs : Primrec₂ fighterDirs :=
  Primrec₂.mk <| Primrec.snd.comp (primrec₂_fighterState.comp Primrec.fst Primrec.snd)

/-! ### Constructed decompressors `fighterG d` and `fighterU d` -/

/-- All target strings emitted at complexity length `q` in directive list `dirs`. -/
@[expose] def dirsOfLen (dirs : List DirEntry) (q : ℕ) : List (List Bool) :=
  dirs.flatMap fun e ↦ if e.2.2 = q then [e.2.1] else []

/-- Equation lemma for `dirsOfLen`. -/
theorem dirsOfLen_eq (dirs : List DirEntry) (q : ℕ) :
    dirsOfLen dirs q = dirs.flatMap fun e ↦ if e.2.2 = q then [e.2.1] else [] := by rfl

/-- `dirsOfLen` preserves list prefixes. -/
theorem dirsOfLen_prefix {dirs₁ dirs₂ : List DirEntry} (h : dirs₁ <+: dirs₂) (q : ℕ) :
    dirsOfLen dirs₁ q <+: dirsOfLen dirs₂ q := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨dirsOfLen rest q, by simp [dirsOfLen]⟩

/-- `fighterDirs d t` grows monotonically by prefix at every step. -/
theorem fighterDirs_prefix_step (d t : ℕ) : fighterDirs d t <+: fighterDirs d (t + 1) := by
  have hproc : ∀ l y_new k_new st, st.2 <+: (processLevelStep d t l y_new k_new st).2 := by
    intro l y_new k_new st
    unfold processLevelStep
    split_ifs
    · exact List.prefix_refl _
    · dsimp only [resetLevelGame, applySafetyChecks]
      split_ifs
      · exact (List.prefix_append _ _).trans (List.prefix_append _ _)
      · exact (List.prefix_append _ _).trans
          ((List.prefix_append _ _).trans (List.prefix_append _ _))
    · unfold updateLevelGame
      cases lookupGame st.1 l with
      | none => exact List.prefix_refl _
      | some gRec =>
        dsimp only [applySafetyChecks]
        exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    · exact List.prefix_refl _
  rw [fighterDirs, fighterDirs, fighterState_succ, fighterStep]
  cases baseVTableNew t with
  | none => exact List.prefix_refl _
  | some yk =>
    suffices h : ∀ (L : List ℕ) (st : FighterState),
        st.2 <+: (L.foldl (fun acc l ↦ processLevelStep d t l yk.1 yk.2 acc) st).2 from
      h (List.range (t + 1)) (fighterState d t)
    intro L
    induction L with
    | nil => intro st; exact List.prefix_refl _
    | cons l tl ih =>
      intro st
      simp only [List.foldl_cons]
      exact (hproc l yk.1 yk.2 st).trans (ih _)

/-- `fighterDirs d t₁ <+: fighterDirs d t₂` whenever `t₁ ≤ t₂`. -/
theorem fighterDirs_prefix {d t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    fighterDirs d t₁ <+: fighterDirs d t₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih => exact ih.trans (fighterDirs_prefix_step d (t₁ + k))

/-- Clocked evaluation of constructed decompressor `G_d` on program `p` at step `t`:
returns the `(allBoolLists p.length).idxOf p`-th directive of target length `p.length + 1`. -/
noncomputable def fighterRunFor (d : ℕ) (p : List Bool) (t : ℕ) : Option (List Bool) :=
  (dirsOfLen (fighterDirs d t) (p.length + 1))[(allBoolLists p.length).idxOf p]?

private theorem fighterRunFor_mono {d : ℕ} {p z : List Bool} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : fighterRunFor d p t₁ = some z) : fighterRunFor d p t₂ = some z := by
  obtain ⟨rest, hrest⟩ := dirsOfLen_prefix (fighterDirs_prefix ht) (p.length + 1)
  dsimp only [fighterRunFor] at h ⊢
  have hlt : (allBoolLists p.length).idxOf p <
      (dirsOfLen (fighterDirs d t₁) (p.length + 1)).length := by
    by_contra hge
    rw [List.getElem?_eq_none (not_lt.mp hge)] at h; cases h
  rw [← hrest, List.getElem?_append_left hlt, h]

/-- Auxiliary decompressor `G_d` (`arXiv:2605.16261`, §3.1) built from `fighterDirs d`. -/
noncomputable def fighterG (d : ℕ) : DescriptionMethod (List Bool) where
  run p := ⟨fun t ↦ fighterRunFor d p t, fun n _ h ↦ fighterRunFor_mono n.le_succ h⟩

/-- `fighterG d` is partial recursive for every `d`. -/
theorem isPartrecBits_fighterG (d : ℕ) : IsPartrecBits (fighterG d) := by
  have hdirsOfLen : Primrec₂ dirsOfLen :=
    Primrec₂.mk <| Primrec.list_flatMap Primrec.fst
      (Primrec₂.mk <| Primrec.ite
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const []))
        (Primrec.const []))
  have hidxOf : Primrec₂ (fun (L : List (List Bool)) (p : List Bool) ↦ L.idxOf p) := by
    have hstep : Primrec₂ fun (Lp : List (List Bool) × List Bool) (xAcc : List Bool × ℕ) ↦
        if xAcc.1 = Lp.2 then 0 else xAcc.2 + 1 :=
      Primrec₂.mk <| Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
        (Primrec.const 0) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec₂.mk <| (Primrec.list_foldr Primrec.fst (Primrec.const 0) hstep).of_eq fun Lp ↦ by
      rcases Lp with ⟨L, p⟩
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.foldr_cons, List.idxOf_cons]
        by_cases h : hd = p
        · simp [h]
        · have hne : (hd == p) = false := beq_false_of_ne h
          simp [h, hne, ih]
  have hrunFor : Primrec₂ fun (p : List Bool) (t : ℕ) ↦ fighterRunFor d p t :=
    Primrec₂.mk <| Primrec.list_getElem?.comp
      (hdirsOfLen.comp (primrec₂_fighterDirs.comp (Primrec.const d) Primrec.snd)
        (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)))
      (hidxOf.comp (primrec_allBoolLists.comp (Primrec.list_length.comp Primrec.fst)) Primrec.fst)
  let f : List Bool →. List Bool := fun p ↦
    (Nat.rfind fun t ↦ Part.some (fighterRunFor d p t).isSome).bind fun t ↦
      ((fighterRunFor d p t : Option (List Bool)) : Part (List Bool))
  have hf : Partrec f :=
    Partrec.bind (Partrec.rfind (Primrec.option_isSome.comp hrunFor).to_comp)
      (Computable.ofOption (hrunFor.comp Primrec.fst Primrec.snd).to_comp)
  refine isPartrecBits_iff.mpr ⟨f, hf, fun p x ↦ ?_⟩
  change x ∈ (fighterG d).run p ↔ x ∈ f p
  rw [Computation.mem_iff_exists_mem_runFor]
  have hrun_eq : ∀ t, ((fighterG d).run p).runFor t = fighterRunFor d p t := fun _ ↦ rfl
  simp only [hrun_eq, f, Part.mem_bind_iff, Part.mem_coe, Option.mem_def]
  constructor
  · rintro ⟨t, ht⟩
    have ht' : fighterRunFor d p t = some x := ht
    have hex : ∃ s, (fighterRunFor d p s).isSome = true := ⟨t, by simp [ht']⟩
    classical
    refine ⟨Nat.find hex, ?_, ?_⟩
    · refine (Nat.mem_rfind (p := fun s ↦ Part.some (fighterRunFor d p s).isSome)
        (n := Nat.find hex)).mpr ⟨by simp [Nat.find_spec hex], fun {j} hj ↦ ?_⟩
      have hmin := Nat.find_min hex hj
      rw [Part.mem_some_iff, eq_comm]
      cases h : fighterRunFor d p j <;> simp_all
    · have hsp := Nat.find_spec hex
      cases h : fighterRunFor d p (Nat.find hex) with
      | none => simp [h] at hsp
      | some y =>
        have h1 := fighterRunFor_mono (Nat.le_max_left (Nat.find hex) t) h
        have h2 := fighterRunFor_mono (Nat.le_max_right (Nat.find hex) t) ht'
        rw [h1] at h2; cases h2; rfl
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

/-- Constructed universal decompressor `U_d = universalMachineStructure baseV (fighterG d) d`. -/
@[expose] noncomputable def fighterU (d : ℕ) : DescriptionMethod (List Bool) :=
  universalMachineStructure baseV (fighterG d) d

/-- Equation lemma for `fighterU`. -/
theorem fighterU_eq (d : ℕ) :
    fighterU d = universalMachineStructure baseV (fighterG d) d := by rfl

/-- `fighterU d` is universal whenever `d ≥ 1`. -/
theorem isUniversalBits_fighterU {d : ℕ} (hd : 1 ≤ d) : IsUniversalBits (fighterU d) :=
  isUniversalBits_universalMachineStructure hd isUniversalBits_baseV (isPartrecBits_fighterG d)

/-- If `(fighterG d).Produces p z`, then `z` appears as a directive of length `p.length + 1` in
`fighterDirs d t` for some `t`. -/
theorem exists_mem_fighterDirs_of_fighterG_produces {d : ℕ} {p z : List Bool}
    (hp : (fighterG d).Produces p z) :
    ∃ t dType l, ((dType, l), (z, p.length + 1)) ∈ fighterDirs d t := by
  obtain ⟨t, ht⟩ := Computation.mem_iff_exists_mem_runFor.mp hp
  have hmem : z ∈ dirsOfLen (fighterDirs d t) (p.length + 1) := List.mem_of_getElem? ht
  simp only [dirsOfLen, List.mem_flatMap] at hmem
  obtain ⟨⟨⟨dType, l⟩, ⟨z', q'⟩⟩, hdir, hq⟩ := hmem
  split_ifs at hq with heq
  · simp only [List.mem_singleton] at hq
    subst heq; subst hq
    exact ⟨t, dType, l, hdir⟩
  · simp at hq

private theorem idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {L : List α}
    (hnd : L.Nodup) : ∀ (i : ℕ) (hi : i < L.length), L.idxOf L[i] = i := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < tl.length := by simpa using hi
      have hne : hd ≠ tl[i] := fun heq ↦ hnd.1 (heq ▸ List.getElem_mem hi')
      have hbeq : (hd == tl[i]) = false := beq_false_of_ne hne
      simp [List.idxOf_cons, hbeq, ih hnd.2 i hi']

/-- If a directive `((dType, l), (z, q))` appears in `fighterDirs d t` with `1 ≤ q` and total
consumption `(dirsOfLen (fighterDirs d t) q).length ≤ 2 ^ (q - 1)`, then `G_d` produces `z` via
a program of length `q - 1`. -/
theorem exists_fighterG_produces_of_mem_fighterDirs {d t dType l q : ℕ} {z : List Bool}
    (hq : 1 ≤ q) (hmem : ((dType, l), (z, q)) ∈ fighterDirs d t)
    (hcap : (dirsOfLen (fighterDirs d t) q).length ≤ 2 ^ (q - 1)) :
    ∃ p : List Bool, p.length = q - 1 ∧ (fighterG d).Produces p z := by
  have hz : z ∈ dirsOfLen (fighterDirs d t) q := by
    simp only [dirsOfLen, List.mem_flatMap]
    exact ⟨((dType, l), (z, q)), hmem, by simp⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hz
  have hnd_len := nodup_and_length_allBoolLists (q - 1)
  have hidx_all : idx < (allBoolLists (q - 1)).length := by omega
  let p := (allBoolLists (q - 1))[idx]'hidx_all
  have hp_len : p.length = q - 1 := mem_allBoolLists_iff.mp (List.getElem_mem hidx_all)
  have hidx_of : (allBoolLists p.length).idxOf p = idx := by
    rw [hp_len]
    exact idxOf_getElem_of_nodup hnd_len.1 idx hidx_all
  refine ⟨p, hp_len, Computation.mem_iff_exists_mem_runFor.mpr ⟨t, ?_⟩⟩
  change fighterRunFor d p t = some z
  rw [fighterRunFor, hidx_of, show p.length + 1 = q by omega, List.getElem?_eq_getElem hidx_lt,
    hidx_eq]

end Papers.arxiv_2605_16261
